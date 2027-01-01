"""Minesweeper Blitz: the covered cells that are mines in every placement, for a file of boards.

Boards of one width stand one below another in long whole numbers, one bit a cell, with a blank row
between two boards. The rule of one digit and the rule of two digits run on all of them at once.
Then every digit that any filling of its shared cells can satisfy is taken out, again on all boards
at once: it says nothing about the others. What is left on a board is mostly small. Its shared cells
get numbers 0, 1, 2, ...; a whole number with one bit for each way to fill them holds the ways that
still fit, and each digit strikes out the rest with one AND.
"""
import os
from itertools import accumulate, chain, compress

SIZE = 11                     # cells in one table of fillings
PRIVATE = 1 << SIZE           # a key: cells of the table + PRIVATE * private cells + WANT * wanted mines
WANT = PRIVATE << 4
ANY = WANT - PRIVATE           # a key with private cells
WANTS = {'000': 0, '100': WANT, '010': 2 * WANT, '110': 3 * WANT, '001': 4 * WANT, '101': 5 * WANT,
         '011': 6 * WANT, '111': 7 * WANT}
PLACES = [1 << i for i in range(SIZE)] * 80
ALL = (1 << (1 << SIZE)) - 1  # every filling
ON = []                       # ON[i]: the fillings in which cell i is a mine
for i in range(SIZE):
    step = 1 << i
    ON.append(ALL // ((1 << 2 * step) - 1) * (((1 << step) - 1) << step))
OFF = [ALL ^ x for x in ON]
BACK = [(1 << i, x) for i, x in enumerate(OFF)] * 80  # to give a place back: its step, the fillings without it


class Ways(dict):
    """By a set of cells: the fillings with exactly 0, 1, 2, ... mines among them, made when first asked
    for from the list of the set without its last cell. A table there does not depend on that cell, so
    a ^ (a ^ b) & on takes a where the cell is free and b where it is a mine."""

    def __missing__(self, cells):
        i = cells.bit_length() - 1
        less = self[cells ^ 1 << i]
        on = ON[i]
        a = less[0]
        got = [a & OFF[i]]
        for b in less[1:]:
            got.append(b ^ (a ^ b) & on)
            a = b
        got.append(a & on)
        self[cells] = got
        return got


WAYS = Ways()
WAYS[0] = [ALL]


class Fit(dict):
    """The fillings that one digit allows, by its key; worked out when first asked for. NONE holds,
    by the same key, those in which the shared cells alone meet the want: no private cell is a mine."""

    def __missing__(self, key):
        ways = WAYS[key % PRIVATE]
        want = key // WANT
        private = key // PRIVATE & 15
        got = ways[want] if want < len(ways) else 0
        if private:
            NONE[key] = got
            for x in ways[max(want - private, 0):want]:
                got |= x
        self[key] = got
        return got


NONE = {}
FIT = Fit()


def count(x, w):
    """For every place, how many of the nine places round it are in x: four bits. In long whole numbers
    | and ^ take a third of the time of &. So here and below: a carry is a & b | x & (a ^ b) =
    (a | b) ^ (x | a ^ b) ^ x, and a without b is (a | b) ^ b."""
    a = x << 1; b = x >> 1; s = a ^ b; c = (a | b) ^ (x | s) ^ x; s ^= x
    u = s << w; v = s >> w; q = u ^ v; k = (u | v) ^ (s | q) ^ s; q ^= s
    u = c << w; v = c >> w; z = u ^ v; y = (u | v) ^ (c | z) ^ c; z ^= c
    t = z ^ k; e = (z | k) ^ t; z = y ^ e
    return q, t, z, (y | e) ^ z


def spread(x, w):
    """x and the eight neighbours of every place in it."""
    x |= x << 1 | x >> 1
    return x | x << w | x >> w


def one(w, may, mine, digit, full, turns):
    """Rule of one digit, at most `turns` times. may: cells that can be mines; mine: cells that are.
    Each half runs again only when what it counts has changed. Also returns both counts."""
    d0, d1, d2, d3 = digit
    known = count(mine, w)
    room = 0
    while 1:
        a, b, c, d = known
        x = spread(((a ^ d0) | (b ^ d1) | (c ^ d2) | (d ^ d3)) ^ full, w) & (may ^ mine)
        if x or not room:
            may ^= x
            room = a, b, c, d = count(may, w)
            x = spread(((a ^ d0) | (b ^ d1) | (c ^ d2) | (d ^ d3)) ^ full, w) & (may ^ mine)
            if x:
                mine |= x
                known = count(mine, w)
                turns -= 1
                if turns:
                    continue
        return may, mine, known, room


def wants(known, room, digit, full):
    """Digits with open cells round them, the mines they still want, and the broken digits."""
    d0, d1, d2, d3 = digit
    a, b, c, d = known
    e, f, g, h = room
    w0 = a ^ d0; k = (a | d0) ^ d0               # digit - known mines, and what is borrowed
    s = b ^ k; w1 = s ^ d1; k = (b | k) ^ (s | d1) ^ w1
    s = c ^ k; w2 = s ^ d2; k = (c | k) ^ (s | d2) ^ w2
    s = d ^ k; k = (d | k) ^ (s | d3) ^ s ^ d3
    x = (d0 | e) ^ e                             # the same for cells that can be mines - digit
    s = d1 ^ x; x = (d1 | x) ^ (s | f) ^ s ^ f
    s = d2 ^ x; x = (d2 | x) ^ (s | g) ^ s ^ g
    s = d3 ^ x; x = (d3 | x) ^ (s | h) ^ s ^ h
    other = d3 & d2                              # no digit there
    bad = (k | x | other) ^ other
    other |= bad                                 # a broken digit must not speak to the next board
    live = (a ^ e | b ^ f | c ^ g | d ^ h | other) ^ other
    other = live ^ full
    return live, (w0 | other) ^ other, (w1 | other) ^ other, (w2 | other) ^ other, bad


def two(w, cells, live, w0, w1, w2, full, last):
    """Rule of two digits, one or two places apart in a row or a column. Returns new mines, new safe
    cells, and digits that repeat an earlier one (looked for in the last round only)."""
    mines = safes = again = 0
    for v, h in (1, w), (w, 1):
        a = cells << h; b = cells >> h; s = a ^ b; c = (a | b) ^ (cells | s) ^ cells; s ^= cells   # three across
        # one apart: each digit has three cells of its own, p on this side and q on the other
        p0 = s >> v; p1 = c >> v; q0 = s << 2 * v; q1 = c << 2 * v
        x0 = w0 << v; x1 = w1 << v; x2 = w2 << v; both = live & live << v
        # x + p against w: r is the sum's last bit, g and k are carries, y a carry out of the third bit
        r = x0 ^ p0; g = (x0 | p0) ^ r; t = x1 ^ p1; k = (x1 | p1) ^ (g | t) ^ g; y = x2 ^ k
        no = r ^ w0 | t ^ g ^ w1 | y ^ w2 | (x2 | k) ^ y
        e1 = (both | no) ^ no
        r = w0 ^ q0; g = (w0 | q0) ^ r; t = w1 ^ q1; k = (w1 | q1) ^ (g | t) ^ g; y = w2 ^ k
        no = r ^ x0 | t ^ g ^ x1 | y ^ x2 | (w2 | k) ^ y
        o1 = (both | no) ^ no
        if last:
            no = p0 | p1 | q0 | q1 | w0 ^ x0 | w1 ^ x1 | w2 ^ x2
            again |= ((both | no) ^ no) >> v
        # two apart: six cells of its own
        r = p0 ^ s; g = (p0 | s) ^ r; p0 = r; t = p1 ^ c; p2 = (p1 | c) ^ (g | t) ^ g; p1 = t ^ g
        q0 = p0 << 3 * v; q1 = p1 << 3 * v; q2 = p2 << 3 * v
        x0 <<= v; x1 <<= v; x2 <<= v; both = live & live << 2 * v
        r = x0 ^ p0; g = (x0 | p0) ^ r; t = x1 ^ p1; k = (x1 | p1) ^ (g | t) ^ g; y = x2 ^ p2
        no = r ^ w0 | t ^ g ^ w1 | y ^ k ^ w2 | (x2 | p2) ^ (k | y) ^ k
        e = (both | no) ^ no
        r = w0 ^ q0; g = (w0 | q0) ^ r; t = w1 ^ q1; k = (w1 | q1) ^ (g | t) ^ g; y = w2 ^ q2
        no = r ^ x0 | t ^ g ^ x1 | y ^ k ^ x2 | (w2 | q2) ^ (k | y) ^ k
        o = (both | no) ^ no
        if last:
            no = p0 | p1 | p2 | q0 | q1 | q2 | w0 ^ x0 | w1 ^ x1 | w2 ^ x2
            again |= ((both | no) ^ no) >> 2 * v
        g = e | o >> 3 * v; m = g | (g | e1) << v | o1 >> 2 * v
        g = o | e >> 3 * v; f = g | (g | o1) << v | e1 >> 2 * v
        mines |= m | m << h | m >> h
        safes |= f | f << h | f >> h
    return mines & cells, safes & cells, again


def peel(w, cells, live, w0, w1, w2, full, turns):
    """Make the open boards small, all at once.

    Twins: cells side by side with the same open digits round them, one of which wants a single mine
    (looked for before any digit is taken out: that digit still needs both later). At
    most one of the two is a mine, and it does not matter which: the right or lower one is left out,
    as if it were safe. When the other then comes out a mine, that holds for neither.

    Digits that say nothing: want <= private cells and shared cells <= want. Any filling of the shared
    cells can be made up for, so the digit is taken out.

    Returns the digits left, the shared cells, the private cells, and the twins left out: a list of
    (cells left out, step to the cell that stands for them)."""
    tall = live << w | live >> w | live; flat = live << 1 | live >> 1 | live
    x = live & w0 & ((w1 | w2) ^ full)
    x |= x << 1 | x >> 1; x |= x << w | x >> w
    x &= cells
    gone = (x & x << 1 & ((tall >> 1 | tall << 2) ^ full)) >> 1
    down = (x & x << w & ((flat >> w | flat << 2 * w) ^ full)) >> w
    twins = (gone, 1), (down, w)
    cells &= (gone | down) ^ full
    while 1:
        a = live << 1; b = live >> 1; o = a | b; t = o ^ (live | a ^ b) ^ live; o |= live
        a = o << w; b = o >> w; t |= t << w | t >> w; v = a | b; t |= v ^ (o | a ^ b) ^ o
        shared = cells & t; private = cells & (v | o) ^ shared
        if not turns:
            return live, shared, private, twins
        turns -= 1
        a, b, c, d = count(private, w)
        x = (w0 | a) ^ a                          # want > private cells: borrows, as in wants()
        s = w1 ^ x; x = (w1 | x) ^ (s | b) ^ s ^ b
        s = w2 ^ x; x = (w2 | x) ^ (s | c) ^ s ^ c
        keep = (x | d) ^ d
        a, b, c, d = count(shared, w)
        x = (a | w0) ^ w0
        s = b ^ x; x = (b | x) ^ (s | w1) ^ s ^ w1
        s = c ^ x; x = (c | x) ^ (s | w2) ^ s ^ w2
        live &= keep | x | d


def all_mines(key, private):
    """The fillings that leave a mine for every private cell of a digit."""
    ways = WAYS[key % PRIVATE]
    k = key // WANT - private
    return ways[k] if k < len(ways) else 0


SWAP = []


def flip(x):
    """Every eight bytes of x are a square of 8 x 8 bits; turns all of them over its diagonal."""
    a, b, c = SWAP
    t = (x ^ x >> 7) & a; x ^= t ^ t << 7
    t = (x ^ x >> 14) & b; x ^= t ^ t << 14
    t = (x ^ x >> 28) & c; return x ^ t ^ t << 28


def every(text):
    """Places of the ones in a text."""
    out = []
    find = text.find
    q = find('1')
    while q >= 0:
        out.append(q)
        q = find('1', q + 1)
    return out


def left(w, numbers, ends_at, live, shared, private, w0, w1, w2, size):
    """Settle what the rules left, board by board. Returns new mines and safe cells, and the boards
    that nothing fits."""
    mines = bytearray(b'0') * size
    safes = bytearray(b'0') * size
    broken = []
    top = 1 << size
    digits = every(bin(live | top)[3:])
    cells = every(bin(shared | top)[3:])
    mark = [0] * (size + w)
    for q in every(bin(private | top)[3:]):
        mark[q] = PRIVATE
    t0 = bin(w0 | top)[3:]; t1 = bin(w1 | top)[3:]; t2 = bin(w2 | top)[3:]
    digits.append(size + size)
    cells.append(size + size)
    j = c = 0
    p = digits[0]
    a0 = w + 1; a2 = w - 1
    for number, end in zip(numbers, ends_at):
        if p >= end:
            continue
        j0 = j
        while p < end:
            j += 1
            p = digits[j]
        mine = digits[j0:j]
        c0 = c
        while cells[c] < end:
            c += 1
        here = cells[c0:c]
        for q, bit in zip(here, PLACES):
            mark[q] = bit
        keys = [mark[q - a0] + mark[q - w] + mark[q - a2] + mark[q - 1] + mark[q + 1]
                + mark[q + a2] + mark[q + w] + mark[q + a0] + WANTS[t0[q] + t1[q] + t2[q]] for q in mine]
        if c - c0 <= SIZE:
            fits = (1 << (1 << c - c0)) - 1
            for key in keys:
                fits &= FIT[key]
            if not fits:
                broken.append(number)
                continue
            parts = (fits, 0, here, mine, keys),
        else:
            parts = table(mine, keys, here, w)
            if parts is None:
                parts = groups(mine, keys, here, w, mark, mines, safes)
            if not parts:
                broken.append(number)
                continue
        for fits, i, here, mine, keys in parts:
            low = (fits & -fits).bit_length() - 1     # two fillings that fit: a cell in which
            high = fits.bit_length() - 1              # they differ can be either
            same = (low ^ high ^ PRIVATE - 1) & (PRIVATE - 1 if i else (1 << len(here)) - 1)
            while same:
                k = same.bit_length() - 1
                same ^= 1 << k
                if low >> k & 1:
                    if fits & OFF[k]:
                        continue
                    known = mines
                elif fits & ON[k]:
                    continue
                else:
                    known = safes
                k = (k - i) % SIZE
                if k < len(here):
                    known[here[k]] = 49
            for q, key in zip(mine, keys):
                if key & ANY:
                    private = key // PRIVATE & 15
                    x = fits & NONE[key]
                    if x == fits:
                        known = safes
                    elif not x and (private == 1 or key // WANT >= private and
                                    not fits & ~all_mines(key, private)):
                        known = mines
                    else:
                        continue
                    for a in q - a0, q - w, q - a2, q - 1, q + 1, q + a2, q + w, q + a0:
                        if mark[a] == PRIVATE:
                            known[a] = 49
    return int(mines, 2), int(safes, 2), broken


def table(digits, keys, cells, w):
    """A board with more shared cells than the table has places. Cells stand in reading order and take
    the places in turn, so cell i + SIZE needs the place of cell i. Digits go in reading order too:
    before the first digit that touches a cell without a place, the cells that no later digit touches
    give theirs back. A second walk, from the end, tells what the later digits leave.
    Returns [(fillings, place of the first cell, cells, digits, keys)] with every cell and digit once,
    the list empty when nothing fits, or None when the places do not suffice."""
    fits = ALL
    parts = []
    total = len(cells)
    ends = [c + w + 1 for c in cells]
    old = 0                      # cells whose place was given back
    seen = SIZE                  # cells that have or had a place
    j0 = 0
    for j, q in enumerate(digits):
        if seen < total and cells[seen] <= q + w + 1:
            new = old
            while ends[new] < q:
                new += 1
            if new == old or new + SIZE < total and cells[new + SIZE] <= q + w + 1:
                return None
            parts.append((fits, old, new, seen, j0, j))
            for step, without in BACK[old:new]:
                fits = (fits | fits >> step) & without
                fits |= fits << step
            old = new
            seen = new + SIZE
            j0 = j
        fits &= FIT[keys[j]]
    if not fits:
        return ()
    parts.append((fits, old, total, total, j0, len(digits)))
    after = ALL
    out = []
    for n in range(len(parts) - 1, -1, -1):
        fits, old, new, seen, j0, j1 = parts[n]
        fits &= after
        after = fits
        if n:
            for step, without in BACK[parts[n - 1][3]:seen]:
                after = (after | after >> step) & without
                after |= after << step
        out.append((fits, old % SIZE, cells[old:new], digits[j0:j1], keys[j0:j1]))
    return out


def groups(digits, keys, cells, w, mark, mines, safes):
    """The same for a board with too many cells open at once: group by group, a group that is wider
    than high column by column. Returns the parts of all groups together, or an empty list when one of
    them does not fit."""
    around = -w - 1, -w, 1 - w, -1, 1, w - 1, w, w + 1
    cells = set(cells)
    todo = [(q, key // WANT * WANT, {q + a for a in around} & cells) for q, key in zip(digits, keys)]
    parts = []
    while todo:
        have = set()
        more = todo[0][2]
        while more - have:
            have |= more
            more = set().union(*[z[2] for z in todo if z[2] & have])
        group = [z for z in todo if z[2] <= have]
        todo = [z for z in todo if not z[2] <= have]
        columns = [q % w for q in have]
        step = w
        if columns and (max(have) - min(have)) // w < max(columns) - min(columns):
            step = 32                 # places as if rows and columns had changed roles
            top = min(have) // w - 1
            group.sort(key=lambda z: (z[0] % w, z[0]))
            back = {q % w * 32 + q // w - top: q for q in have}
            back.update([(q % w * 32 + q // w - top, q) for q, want, near in group])
            here = sorted([q % w * 32 + q // w - top for q in have])
            for q, bit in zip(here, PLACES):
                mark[back[q]] = bit
            mine = [q % w * 32 + q // w - top for q, want, near in group]
        else:
            here = sorted(have)
            for q, bit in zip(here, PLACES):
                mark[q] = bit
            mine = [z[0] for z in group]
        keys = [sum([mark[q + a] for a in around]) + want for q, want, near in group]
        got = table(mine, keys, here, step)
        if got and step != w:
            got = [(fits, i, [back[q] for q in here], [back[q] for q in mine], keys)
                   for fits, i, here, mine, keys in got]
        if got is None:
            if 'sweep' not in globals():
                exec(SWEEP, globals())
            got = sweep(group, around, w, mark, mines, safes)
        elif not got:
            return ()
        else:
            parts += got
            continue
        if not got:
            return ()
    return parts or [(1, 0, (), (), ())]


# For the rare group that has more cells open at once than the table has places, whichever way it is
# read. It stands here as text because most files do not need it: compiling costs time in every run.
SWEEP = '''
def sweep(group, around, w, mark, mines, safes):
    """Digit by digit along the longer side of the group. A state holds, for the digits that share open
    cells, which of those cells are mines. Marks what is known; returns False when nothing fits."""
    cells = set().union(*[z[2] for z in group])
    rows = [q // w for q in cells]
    columns = [q % w for q in cells]
    if max(rows) - min(rows) < max(columns) - min(columns):
        group = sorted(group, key=lambda z: (z[0] % w, z[0]))
    digits = [(near, [q + a for a in around if mark[q + a] == PRIVATE], want // WANT) for q, want, near in group]
    first = {}
    last = {}
    for j, (near, own, want) in enumerate(digits):
        for c in near:
            first.setdefault(c, j)
            last[c] = j
    bit = {c: 1 << i for i, c in enumerate(sorted(cells, key=first.get))}
    steps = []
    states = {0}
    for j, (near, own, want) in enumerate(digits):
        for c in near:
            if first[c] == j:
                states |= {s | bit[c] for s in states}
        here = sum([bit[c] for c in near])
        states = {s for s in states if want - len(own) <= (s & here).bit_count() <= want}
        gone = ~sum([bit[c] for c in near if last[c] == j])
        steps.append((states, here, gone))
        states = {s & gone for s in states}
    if not states:
        return False
    for j in range(len(digits) - 1, -1, -1):
        near, own, want = digits[j]
        good, here, gone = steps[j]
        good = {s for s in good if s & gone in states}
        for c in near:
            seen = {s & bit[c] for s in good}
            if len(seen) == 1:
                (safes if 0 in seen else mines)[c] = 49
        if own:
            seen = {want - (s & here).bit_count() for s in good}
            if seen == {len(own)} or seen == {0}:
                for c in own:
                    (safes if 0 in seen else mines)[c] = 49
        new = ~sum([bit[c] for c in near if first[c] == j])
        states = {s & new for s in good}
    return True
'''


BITS = bytes.maketrans(b'01', b'\0\1')
LINE = [5, 5, 5, 5] + list(range(5, 12)) + [x | 1 for x in range(12, 32)]


def solve(data):
    at = data.index(b'\n') + 1
    total = int(data[:at])
    # Boards of like width go together: (board numbers, rows, texts) by the length of a line, blanks
    # at its end included. At least five: the nine places round two digits two apart stay distinct.
    widths = {}
    sizes = {b'%d' % i: i for i in range(1, 31)}
    for number in range(total):
        end = data.index(b'\n', at) + 1
        rows, columns = data[at:end].split()
        rows = sizes[rows]
        columns = sizes[columns]
        at = end + rows * (columns + 1)
        w = LINE[columns]
        if w not in widths:
            widths[w] = [], [], []
        numbers, heights, texts = widths[w]
        numbers.append(number)
        heights.append(rows)
        texts.append(data[end:at] if w == columns + 1 else data[end:at].replace(b'\n', b'\n' * (w - columns)))
    signs = b'012345678.F\n!'                    # digits as they are; the rest are codes from 12 to 15
    codes = bytes.maketrans(signs, bytes([0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 13, 12, 14]))
    whole = int.from_bytes
    size = max([sum(map(len, z[2])) + w * (len(z[2]) + 2) for w, z in widths.items()]) // 8 + 1
    SWAP[:] = whole(b'\0\xaa' * 4 * size), whole(b'\0\0\xcc\xcc' * 2 * size), whole(b'\0\0\0\0\xf0\xf0\xf0\xf0' * size)
    answer = [''] * total
    names = [['%d,%d ' % (r, c) for c in range(30)] for r in range(30)]
    for w, (numbers, heights, texts) in widths.items():
        # two blank rows first: bits shifted past the end stay clear of the cells
        blank = b'!' + b'\n' * (w - 1)
        text = b'\n' * 2 * w + blank.join(texts) + blank
        ends_at = list(accumulate([x * w + w for x in heights], initial=2 * w))
        del ends_at[0]
        size = len(text)
        full = (1 << size) - 1
        # eight codes are a square of 8 x 8 bits; turned over, each of its bytes is eight places of one plane
        x = whole(text.translate(codes))
        x = flip(x).to_bytes((size + 7) // 8 * 8)
        digit = d0, d1, d2, d3 = [whole(x[k::8]) for k in (7, 6, 5, 4)]
        other = d3 & d2
        may = other & d0
        flags = may & (d1 ^ full)
        ends = other & d1 & (d0 ^ full)
        may, mine, *counts = one(w, may, flags, digit, full, 2)
        live, w0, w1, w2, bad = wants(*counts, digit, full)
        for turn in range(2):
            m, f, again = two(w, may ^ mine, live, w0, w1, w2, full, turn)
            if not m | f:
                break
            mine |= m
            may ^= f & ~m
            may, mine, *counts = one(w, may, mine, digit, full, 1)
            live, w0, w1, w2, bad = wants(*counts, digit, full)
        broken = []
        if bad:
            gone = 0
            where = bin(bad | full + 1)[3:]
            p = where.find('1')
            start = 2 * w
            for number, end in zip(numbers, ends_at):
                if p < end:
                    broken.append(number)
                    gone |= (1 << end - start) - 1 << size - end
                    p = where.find('1', end)
                    if p < 0:
                        break
                start = end
            live &= ~gone
        live, shared, private, twins = peel(w, may ^ mine, live & ~again, w0, w1, w2, full, 2)
        out = 0
        for x, step in twins:             # from here on a twin that was left out counts as safe
            out |= x
        may &= ~out
        if live:
            m, f, more = left(w, numbers, ends_at, live, shared, private, w0, w1, w2, size)
            broken += more
            mine |= m
            may &= ~f
        # to the end: the rule was cut short above, and digits that were taken out speak up again here
        may, mine, *counts = one(w, may, mine, digit, full, 99)
        for x, step in twins:
            mine &= ~(x << step)
        base = []
        for row in names:
            base += row[:w - 1]
            base.append('')
        pieces = {}
        tail = ['\n'] + [''] * (w - 1)
        labels = [[''] * 2 * w]
        for rows in heights:
            labels.append(pieces.get(rows) or pieces.setdefault(rows, base[:rows * w] + tail))
        marks = bin(mine ^ flags | ends | full + 1).encode().translate(BITS)
        found = ''.join(compress(chain.from_iterable(labels), marks[3:])).split('\n')
        for number, line in zip(numbers, found):
            answer[number] = line
        for number in broken:
            answer[number] = 'IMPOSSIBLE'
    return '\n'.join(answer) + '\n'


def main():
    source = os.environ.get('MAKEFUN_INPUT_DIR', '/input')
    target = os.environ.get('MAKEFUN_OUTPUT_DIR', '/output')
    for name in os.listdir(source):
        if name.endswith('.in'):
            with open(os.path.join(source, name), 'rb') as f:
                data = f.read()
            with open(os.path.join(target, name[:-3] + '.out'), 'wb') as f:
                f.write(solve(data).encode())


if __name__ == '__main__':
    main()
    os._exit(0)
