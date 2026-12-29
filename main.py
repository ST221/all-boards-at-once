"""Minesweeper Blitz: the covered cells that are mines in every placement, for a file of boards.

Boards of one width stand one below another in long whole numbers, one bit a cell, with a blank row
between two boards. The rule of one digit and the rule of two digits run on all of them at once.
Then every digit that any filling of its shared cells can satisfy is taken out, again on all boards
at once: it says nothing about the others. What is left on a board is mostly small. Its shared cells
get numbers 0, 1, 2, ...; a whole number with one bit for each way to fill them holds the ways that
still fit, and each digit strikes out the rest with one AND.
"""
import os
from itertools import compress

SIZE = 12                     # cells in one table of fillings
PRIVATE = 1 << SIZE           # a key: cells of the table + PRIVATE * private cells + WANT * wanted mines
WANT = PRIVATE << 4
ALL = (1 << (1 << SIZE)) - 1  # every filling
ON = []                       # ON[i]: the fillings in which cell i is a mine
for i in range(SIZE):
    step = 1 << i
    ON.append(ALL // ((1 << 2 * step) - 1) * (((1 << step) - 1) << step))
OFF = [ALL ^ x for x in ON]
EXACT = {}                    # (cells, k): the fillings with exactly k mines among the cells


def exact(cells, k):
    """Fillings with exactly k mines among the cells of a mask."""
    if k < 0 or k > cells.bit_count():
        return 0
    if not cells:
        return ALL
    got = EXACT.get((cells, k))
    if got is None:
        i = cells.bit_length() - 1
        rest = cells ^ 1 << i
        got = EXACT[cells, k] = exact(rest, k) & OFF[i] | exact(rest, k - 1) & ON[i]
    return got


class Fit(dict):
    """The fillings that one digit allows, by its key; worked out when first asked for."""

    def __missing__(self, key):
        cells = key % PRIVATE
        want = key // WANT
        got = 0
        for k in range(max(0, want - key // PRIVATE % 16), want + 1):
            got |= exact(cells, k)
        self[key] = got
        return got


FIT = Fit()


def count(x, w):
    """For every place, how many of the nine places round it are in x: four bits."""
    a = x << 1; b = x >> 1; s = a ^ b; c = a & b | x & s; s ^= x
    u = s << w; v = s >> w; q = u ^ v; k = u & v | s & q; q ^= s
    u = c << w; v = c >> w; z = u ^ v; y = u & v | c & z; z ^= c
    e = z & k
    return q, z ^ k, y ^ e, y & e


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
    isdigit = (d3 & d2) ^ full
    a, b, c, d = known
    e, f, g, h = room
    k = a & (d0 ^ full); w0 = a ^ d0             # digit - known mines
    x = b ^ d1; w1 = x ^ k; k = (d1 ^ full) & (b | k) | b & k
    x = c ^ d2; w2 = x ^ k; k = (d2 ^ full) & (c | k) | c & k
    k = (d3 ^ full) & (d | k) | d & k
    x = d0 & (e ^ full)                          # digit > cells that can be mines
    x = d1 & (f ^ full) | x & (d1 | f ^ full)
    x = d2 & (g ^ full) | x & (d2 | g ^ full)
    x = d3 & (h ^ full) | x & (d3 | h ^ full)
    bad = (k | x) & isdigit
    live = (a ^ e | b ^ f | c ^ g | d ^ h) & (isdigit ^ bad)   # a broken digit must not speak to the next board
    return live, w0 & live, w1 & live, w2 & live, bad


def two(w, cells, live, w0, w1, w2, full):
    """Rule of two digits, one or two places apart in a row or a column. Returns new mines, new safe
    cells, and digits that repeat an earlier one."""
    mines = safes = again = 0
    for v, h in (1, w), (w, 1):
        a = cells << h; b = cells >> h; s = a ^ b; c = a & b | cells & s; s ^= cells
        m = f = 0
        x = s >> v; y = c >> v
        near = v, x, y, 0, s << 2 * v, c << 2 * v, 0
        g = x & s; t = y ^ c
        p = x ^ s; q = t ^ g; r = y & c | t & g
        far = 2 * v, p, q, r, p << 3 * v, q << 3 * v, r << 3 * v
        for d, p0, p1, p2, q0, q1, q2 in near, far:
            x0 = w0 << d; x1 = w1 << d; x2 = w2 << d; both = live & live << d
            g = x0 & p0; t = x1 ^ p1; k = x1 & p1 | t & g; y = x2 ^ p2
            e = both & (((x0 ^ p0 ^ w0) | (t ^ g ^ w1) | (y ^ k ^ w2) | x2 & p2 | y & k) ^ full)
            g = w0 & q0; t = w1 ^ q1; k = w1 & q1 | t & g; y = w2 ^ q2
            o = both & (((w0 ^ q0 ^ x0) | (t ^ g ^ x1) | (y ^ k ^ x2) | w2 & q2 | y & k) ^ full)
            again |= (both & ((p0 | p1 | p2 | q0 | q1 | q2 | (w0 ^ x0) | (w1 ^ x1) | (w2 ^ x2)) ^ full)) >> d
            if d == v:
                m |= e << v | o >> 2 * v; f |= e >> 2 * v | o << v
            else:
                m |= e << v | e | o >> 2 * v | o >> 3 * v; f |= e >> 2 * v | e >> 3 * v | o << v | o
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
        a = live << 1; b = live >> 1; o = a | b; t = a & b | live & o; o |= live
        a = o << w; b = o >> w; t |= t << w | t >> w; v = a | b; t |= a & b | o & v
        shared = cells & t; private = cells & (v | o) ^ shared
        if not turns:
            return live, shared, private, twins
        turns -= 1
        a, b, c, d = count(private, w)
        x = w0 & (a ^ full)
        x = w1 & (b ^ full) | x & (w1 | b ^ full)
        x = w2 & (c ^ full) | x & (w2 | c ^ full)
        keep = x & (d ^ full)
        a, b, c, d = count(shared, w)
        x = a & (w0 ^ full)
        x = b & (w1 ^ full) | x & (b | w1 ^ full)
        x = c & (w2 ^ full) | x & (c | w2 ^ full)
        live &= keep | x | d


def sweep(digits):
    """A group with too many shared cells for one table. digits: (shared cells, private, want), in an
    order that keeps few cells in hand. A state is what the begun digits still want.
    Returns None when nothing fits, else ({cell: 1 mine, 0 safe}, [digits' private: 1, 0 or None])."""
    first = {}
    last = {}
    for j, (cells, p, want) in enumerate(digits):
        for c in cells:
            first.setdefault(c, j)
            last[c] = j
    steps = []                # states: a frozenset of mines in hand
    states = {frozenset()}
    for j, (cells, p, want) in enumerate(digits):
        for c in cells:
            if first[c] == j:
                states |= {s | {c} for s in states}
        here = set(cells)
        states = {s for s in states if want - p <= len(s & here) <= want}
        steps.append(states)
        gone = {c for c in cells if last[c] == j}
        if gone:
            states = {s - gone for s in states}
    if not states:
        return None
    known = {}
    private = [None] * len(digits)
    after = None              # what fits from the right, over the cells in hand
    for j in range(len(digits) - 1, -1, -1):
        cells, p, want = digits[j]
        here = set(cells)
        gone = {c for c in cells if last[c] == j}
        good = steps[j] if after is None else {s for s in steps[j] if s - gone in after}
        for c in cells:
            seen = {c in s for s in good}
            if len(seen) == 1:
                known[c] = 1 if True in seen else 0
        if p:
            seen = {want - len(s & here) for s in good}
            if seen == {p}:
                private[j] = 1
            elif seen == {0}:
                private[j] = 0
        new = {c for c in cells if first[c] == j}
        after = {s - new for s in good}
    return known, private


def every(text):
    """Places of the ones in a text."""
    out = []
    find = text.find
    q = find('1')
    while q >= 0:
        out.append(q)
        q = find('1', q + 1)
    return out


def left(w, boards, live, shared, private, w0, w1, w2, size):
    """Settle what the rules left, board by board. Returns new mines and safe cells, and the boards
    that nothing fits."""
    mines = bytearray(b'0') * size
    safes = bytearray(b'0') * size
    broken = []
    top = 1 << size
    digits = every(bin(live | top)[3:])
    cells = every(bin(shared | top)[3:])
    mark = [0] * (size + w)
    want = mark[:]
    for q in every(bin(private | top)[3:]):
        mark[q] = PRIVATE
    for q in digits:
        want[q] = WANT
    for x in w1 | w2, w2 | w1 & w0, w2, w2 & (w0 | w1), w2 & w1, w2 & w1 & w0:
        if not x:
            break
        for q in every(bin(x | top)[3:]):
            want[q] += WANT
    digits.append(size + size)
    cells.append(size + size)
    j = c = 0
    p = digits[0]
    a0 = w + 1; a2 = w - 1
    end = 2 * w
    for number, rows, line in boards:
        end += (rows + 1) * w
        if p >= end:
            continue
        j0 = j
        while p < end:
            j += 1
            p = digits[j]
        c0 = c
        q = cells[c]
        bit = 1
        while q < end:
            mark[q] = bit
            bit += bit
            c += 1
            q = cells[c]
        mine = digits[j0:j]
        if c - c0 > SIZE:
            got = table(mine, cells[c0:c], w, mark, want, mines, safes)
            if got < 0:
                got = groups(mine, cells[c0:c], w, mark, want, mines, safes)
            if not got:
                broken.append(number)
            continue
        keys = [mark[q - a0] + mark[q - w] + mark[q - a2] + mark[q - 1] + mark[q + 1]
                + mark[q + a2] + mark[q + w] + mark[q + a0] + want[q] for q in mine]
        fits = (1 << bit) - 1
        for key in keys:
            fits &= FIT[key]
        if not fits:
            broken.append(number)
            continue
        for q, on, off in zip(cells[c0:c], ON, OFF):
            if not fits & off:
                mines[q] = 49
            elif not fits & on:
                safes[q] = 49
        for q, key in zip(mine, keys):
            if key % WANT >= PRIVATE:
                loose(q, key, fits, w, mark, mines, safes)
    return int(mines, 2), int(safes, 2), broken


def loose(q, key, fits, w, mark, mines, safes):
    """The private cells of a digit: all mines, or all safe, or neither."""
    k = key // WANT
    out = fits ^ ALL
    if exact(key % PRIVATE, k - key // PRIVATE % 16) | out == ALL:
        known = mines
    elif exact(key % PRIVATE, k) | out == ALL:
        known = safes
    else:
        return
    for a in q - w - 1, q - w, q - w + 1, q - 1, q + 1, q + w - 1, q + w, q + w + 1:
        if mark[a] == PRIVATE:
            known[a] = 49


def table(digits, cells, w, mark, want, mines, safes):
    """A board with more cells than the table has places. Digits go in reading order and cells take
    places in turn; when the places run out, cells that no later digit touches give theirs back, and
    a second walk from the end tells what they can be.
    Returns 1, or 0 when nothing fits, or -1 when too many cells are open at once."""
    fits = ALL
    parts = []
    keys = []
    held = []                    # (cell, place)
    fresh = []                   # places given out in this part
    free = list(range(SIZE))[::-1]
    for q in cells:
        mark[q] = 0
    todo = iter(cells)
    c = next(todo)
    for q in digits:
        while c <= q + w + 1:
            if not free:
                gone = [z for z in held if z[0] + w + 1 < q]
                if not gone:
                    return -1
                parts.append((fits, gone, fresh, keys))
                held = [z for z in held if z[0] + w + 1 >= q]
                for x, i in gone:
                    fits = (fits | fits >> (1 << i)) & OFF[i]
                    fits |= fits << (1 << i)
                    free.append(i)
                free.sort(reverse=True)
                fresh = []
                keys = []
            i = free.pop()
            mark[c] = 1 << i
            held.append((c, i))
            fresh.append(i)
            c = next(todo, 1 << 30)
        key = (mark[q - w - 1] + mark[q - w] + mark[q - w + 1] + mark[q - 1] + mark[q + 1]
               + mark[q + w - 1] + mark[q + w] + mark[q + w + 1] + want[q])
        fits &= FIT[key]
        if key % WANT >= PRIVATE:
            keys.append((q, key))
    if not fits:
        return 0
    parts.append((fits, held, fresh, keys))
    after = ALL
    for fits, gone, fresh, keys in reversed(parts):
        fits &= after
        for q, i in gone:
            if not fits & OFF[i]:
                mines[q] = 49
            elif not fits & ON[i]:
                safes[q] = 49
        for q, key in keys:
            loose(q, key, fits, w, mark, mines, safes)
        after = fits
        for i in fresh:
            after = (after | after >> (1 << i)) & OFF[i]
            after |= after << (1 << i)
    return 1


def groups(digits, cells, w, mark, want, mines, safes):
    """The same for a board that is too wide for the table, one group at a time. 0: nothing fits."""
    around = -w - 1, -w, 1 - w, -1, 1, w - 1, w, w + 1
    cells = set(cells)
    found = []
    for q in digits:
        mine = {q + a for a in around} & cells
        mates = [g for g in found if g[0] & mine]
        joined = (set(mine), [(q, mine)])
        for g in mates:
            joined[0].update(g[0])
            joined[1].extend(g[1])
            found.remove(g)
        found.append(joined)
    for cells, group in found:
        if not cells:
            continue
        ys = [q // w for q in cells]
        xs = [q % w for q in cells]
        if max(ys) - min(ys) > max(xs) - min(xs):
            group.sort()
        else:
            group.sort(key=lambda g: (g[0] % w, g[0]))
        work = []
        for q, mine in group:
            own = [q + a for a in around if mark[q + a] == PRIVATE]
            work.append((mine, len(own), want[q] // WANT, own))
        got = sweep([z[:3] for z in work])
        if got is None:
            return 0
        for q, x in got[0].items():
            (mines if x else safes)[q] = 49
        for z, x in zip(work, got[1]):
            if x is not None:
                for q in z[3]:
                    (mines if x else safes)[q] = 49
    return 1


BITS = bytes.maketrans(b'01', b'\0\1')


def solve(data):
    lines = data.split(b'\n')
    total = int(lines[0])
    widths = {}
    at = 1
    for number in range(total):
        rows, columns = lines[at].split()
        rows = int(rows)
        at += 1
        widths.setdefault(columns, []).append((number, rows, at))
        at += rows
    signs = b'012345678.F\n!'                    # digits as they are; the rest are codes from 12 to 15
    planes = [bytes.maketrans(signs, z) for z in
              (b'0101010101100', b'0011001101001', b'0000111101111', b'0000000011111')]
    answer = [''] * total
    names = [['%d,%d ' % (r, c) for c in range(30)] for r in range(30)]
    for columns, boards in widths.items():
        wide = int(columns)
        w = max(5, wide + 1)              # five: the nine places round two digits two apart stay distinct
        gap = b'\n' * (w - wide)
        blank = b'!' + b'\n' * (wide - 1)
        text = [b'\n' * (w + wide)]       # two blank rows: bits shifted past the end stay clear of the cells
        for number, rows, at in boards:
            text += lines[at:at + rows]
            text.append(blank)
        text = gap.join(text) + gap
        size = len(text)
        full = (1 << size) - 1
        digit = d0, d1, d2, d3 = [int(text.translate(z), 2) for z in planes]
        other = d3 & d2
        may = other & d0
        flags = may & (d1 ^ full)
        ends = other & d1 & (d0 ^ full)
        may, mine, *counts = one(w, may, flags, digit, full, 99)
        for turn in range(2):
            live, w0, w1, w2, bad = wants(*counts, digit, full)
            m, f, again = two(w, may ^ mine, live, w0, w1, w2, full)
            if not m | f:
                break
            mine |= m
            may ^= f & ~m
            may, mine, *counts = one(w, may, mine, digit, full, 99)
            live, w0, w1, w2, bad = wants(*counts, digit, full)
        broken = []
        if bad:
            where = bin(bad | full + 1)[3:]
            p = where.find('1')
            end = 2 * w
            for number, rows, at in boards:
                start = end
                end += (rows + 1) * w
                if p < end:
                    broken.append(number)
                    live &= ~((1 << size - start) - (1 << size - end))
                    p = where.find('1', end)
                    if p < 0:
                        break
        live, shared, private, twins = peel(w, may ^ mine, live & ~again, w0, w1, w2, full, 4)
        out = 0
        for x, step in twins:             # from here on a twin that was left out counts as safe
            out |= x
        may &= ~out
        m = f = 0
        if live:
            m, f, more = left(w, boards, live, shared, private, w0, w1, w2, size)
            broken += more
            mine |= m
            may &= ~f
        if m | f | out:
            may, mine, *counts = one(w, may, mine, digit, full, 99)
        for x, step in twins:
            mine &= ~(x << step)
        base = []
        for row in names:
            base += row[:wide] + [''] * (w - wide)
        tail = ['\n'] + [''] * (w - 1)
        labels = [''] * 2 * w
        for number, rows, at in boards:
            labels += base[:rows * w]
            labels += tail
        marks = bin(mine ^ flags | ends | full + 1).encode().translate(BITS)
        found = ''.join(compress(labels, marks[3:])).split('\n')
        for (number, rows, at), line in zip(boards, found):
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
