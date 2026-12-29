"""Minesweeper Blitz: the covered cells that are mines in every placement, for a file of boards.

Boards of one width stand one below another in long whole numbers, one bit a cell, with a blank row
between two boards. The rule of one digit and the rule of two digits run on all of them at once.
Then every digit that any filling of its shared cells can satisfy is taken out, again on all boards
at once: it says nothing about the others. What is left on a board is mostly small. Its shared cells
get numbers 0, 1, 2, ...; a whole number with one bit for each way to fill them holds the ways that
still fit, and each digit strikes out the rest with one AND.
"""
import os

SIZE = 12                     # cells in one table of fillings
ALL = (1 << (1 << SIZE)) - 1  # every filling
ON = []                       # ON[i]: the fillings in which cell i is a mine
for i in range(SIZE):
    step = 1 << i
    ON.append(ALL // ((1 << 2 * step) - 1) * (((1 << step) - 1) << step))
OFF = [ALL ^ x for x in ON]
EXACT = {}                    # (cells, k): the fillings with exactly k mines among the cells
FIT = {}                      # (cells + private cells, wanted): the fillings a digit allows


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
    """Rule of one digit, at most `turns` times. may: cells that can be mines; mine: cells that are."""
    d0, d1, d2, d3 = digit
    while turns:
        turns -= 1
        before = may, mine
        a, b, c, d = count(mine, w)
        may ^= spread(((a ^ d0) | (b ^ d1) | (c ^ d2) | (d ^ d3)) ^ full, w) & (may ^ mine)
        a, b, c, d = count(may, w)
        mine |= spread(((a ^ d0) | (b ^ d1) | (c ^ d2) | (d ^ d3)) ^ full, w) & may
        if before == (may, mine):
            break
    return may, mine


def wants(w, may, mine, digit, full):
    """Digits with open cells round them, the mines they still want, and the broken digits."""
    d0, d1, d2, d3 = digit
    isdigit = (d3 & d0) ^ full
    a, b, c, d = count(mine, w)
    k = a & (d0 ^ full); w0 = a ^ d0
    x = b ^ d1; w1 = x ^ k; k = (d1 ^ full) & (b | k) | b & k
    x = c ^ d2; w2 = x ^ k; k = (d2 ^ full) & (c | k) | c & k
    x = d ^ d3; w3 = x ^ k; k = (d3 ^ full) & (d | k) | d & k
    a, b, c, d = count(may ^ mine, w)
    live = a | b | c | d
    x = w0 & (a ^ full)                          # wants more than there are open cells
    x = w1 & (b ^ full) | x & (w1 | b ^ full)
    x = w2 & (c ^ full) | x & (w2 | c ^ full)
    x = w3 & (d ^ full) | x & (w3 | d ^ full)
    bad = (k | x) & isdigit
    live &= isdigit ^ bad       # a broken digit must not speak to the board above or below its own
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
    """Take out digits with want <= private cells and shared cells <= want: any filling of the shared
    cells can be made up for. Returns the digits left, the shared and the private cells."""
    while 1:
        a = live << 1; b = live >> 1; o = a | b; t = a & b | live & o; o |= live
        a = o << w; b = o >> w; t |= t << w | t >> w; v = a | b; t |= a & b | o & v
        shared = cells & t; private = cells & (v | o) ^ shared
        if not turns:
            return live, shared, private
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


def left(w, boards, live, shared, private, w0, w1, w2, size, turned):
    """Settle what the rules left, board by board. Marks new mines (1) and safe cells (0) in two
    texts; returns them and the boards that nothing fits."""
    mines = bytearray(b'0') * size
    safes = bytearray(b'0') * size
    broken = []
    top = 1 << size
    dt = bin(live | top)[3:]; st = bin(shared | top)[3:]; pt = bin(private | top)[3:]
    t0 = bin(w0 | top)[3:]; t1 = bin(w1 | top)[3:]; t2 = bin(w2 | top)[3:]
    want = {'000': 0, '100': 1, '010': 2, '110': 3, '001': 4, '101': 5, '011': 6, '111': 7}
    mark = [0] * size
    around = -w - 1, -w, 1 - w, -1, 1, w - 1, w, w + 1
    find = dt.find
    p = find('1')
    end = 2 * w
    for number, rows, line in boards:
        start = end
        end += (rows + 1) * w
        if p >= end:
            continue
        if p < 0:
            break
        digits = []
        while -1 < p < end:
            digits.append(p)
            p = find('1', p + 1)
        cells = []
        q = st.find('1', start, end)
        while q >= 0:
            cells.append(q)
            q = st.find('1', q + 1, end)
        if len(cells) <= SIZE:
            bit = 1
            for q in cells:
                mark[q] = bit
                bit += bit
            q = pt.find('1', start, end)
            while q >= 0:
                mark[q] = 4096
                q = pt.find('1', q + 1, end)
            fits = (1 << (1 << len(cells))) - 1
            loose = []
            for q in digits:
                key = (mark[q - w - 1] + mark[q - w] + mark[q - w + 1] + mark[q - 1] + mark[q + 1]
                       + mark[q + w - 1] + mark[q + w] + mark[q + w + 1])
                n = want[t0[q] + t1[q] + t2[q]]
                got = FIT.get((key, n))
                if got is None:
                    got = 0
                    for k in range(max(0, n - (key >> 12)), n + 1):
                        got |= exact(key & 4095, k)
                    FIT[key, n] = got
                fits &= got
                if key > 4095:
                    loose.append((q, key, n))
            if not fits:
                broken.append(number)
            else:
                for i, q in enumerate(cells):
                    if not fits & OFF[i]:
                        mines[q] = 49
                    elif not fits & ON[i]:
                        safes[q] = 49
                for q, key, n in loose:
                    k = n - (key >> 12)
                    if k >= 0 and not fits & ~exact(key & 4095, k):
                        for a in around:
                            if mark[q + a] == 4096:
                                mines[q + a] = 49
                    elif not fits & ~exact(key & 4095, n):
                        for a in around:
                            if mark[q + a] == 4096:
                                safes[q + a] = 49
            for a in range(start, end):
                mark[a] = 0
            continue
        # many cells: group by group
        groups = []
        for q in digits:
            mine = {q + a for a in around if st[q + a] == '1'}
            mates = [g for g in groups if g[0] & mine]
            joined = (set(mine), [(q, mine)])
            for g in mates:
                joined[0].update(g[0])
                joined[1].extend(g[1])
                groups.remove(g)
            groups.append(joined)
        for cells, group in groups:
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
                own = [q + a for a in around if pt[q + a] == '1']
                work.append((mine, len(own), want[t0[q] + t1[q] + t2[q]], own))
            got = sweep([z[:3] for z in work])
            if got is None:
                broken.append(number)
                break
            for q, x in got[0].items():
                if x:
                    mines[q] = 49
                else:
                    safes[q] = 49
            for z, x in zip(work, got[1]):
                if x is not None:
                    for q in z[3]:
                        if x:
                            mines[q] = 49
                        else:
                            safes[q] = 49
    return int(mines, 2), int(safes, 2), broken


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
    signs = b'012345678.F\n!'
    planes = [bytes.maketrans(signs, z) for z in (b'0000000001100', b'0000000000100', b'0101010101111',
              b'0011001101111', b'0000111101111', b'0000000011111', b'0000000000001')]
    answer = [''] * total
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
        may, flags, *digit, ends = [int(text.translate(z), 2) for z in planes]
        may, mine = one(w, may, flags, digit, full, 99)
        for turn in range(2):
            live, w0, w1, w2, bad = wants(w, may, mine, digit, full)
            m, f, again = two(w, may ^ mine, live, w0, w1, w2, full)
            if not m | f:
                break
            mine |= m
            may ^= f & ~m
            may, mine = one(w, may, mine, digit, full, 99)
            live, w0, w1, w2, bad = wants(w, may, mine, digit, full)
        broken = []
        if bad:
            where = bin(bad | full + 1)[3:]
            end = 2 * w
            for number, rows, at in boards:
                start = end
                end += (rows + 1) * w
                if where.find('1', start, end) >= 0:
                    broken.append(number)
                    live &= ~((1 << size - start) - (1 << size - end))
        live, shared, private = peel(w, may ^ mine, live & ~again, w0, w1, w2, full, 4)
        if live:
            m, f, more = left(w, boards, live, shared, private, w0, w1, w2, size, 0)
            broken += more
            if m | f:
                mine |= m
                may &= ~f
                may, mine = one(w, may, mine, digit, full, 99)
        labels = []
        base = [x for r in range(30) for x in ['%d,%d ' % (r, c) for c in range(wide)] + [''] * (w - wide)]
        tail = ['\n'] + [''] * (w - 1)
        labels += [''] * 2 * w
        for number, rows, at in boards:
            labels += base[:rows * w]
            labels += tail
        marks = bin(mine ^ flags | ends | full + 1)[3:]
        found = ''.join([x for x, y in zip(labels, marks) if y == '1']).split('\n')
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
