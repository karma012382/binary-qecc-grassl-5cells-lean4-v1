#!/usr/bin/env python3
"""integer_check.py -- independent exact-integer checks for the five cells [[34,25]] ... [[38,29]].

  python check/integer_check.py                all rows; ends with BAD=0 and EXIT=0
  python check/integer_check.py --plant NAME   repeat with one planted fault; EXIT=1 when it is caught

Rows
  A  Krawtchouk numbers K_j(i; n) for n = 34..38 and j <= 4, computed in two ways
  B  the enumerator identities on small stabilizer codes, by listing all Pauli vectors
  C  the three-position moment identity on the pure code [[6,0,4]], by listing its stabilizer
  D  data/certificates.json equals the integer lists in the Lean certificate modules
  E  the ten branches (n, t): every step of every certificate, with its own formula code
  F  every cell has both branches and every branch ends in a contradiction

Meaning of a branch.  Let S be the stabilizer of an [[n, n-9]] code with distance >= 4, |S| = 512, A_i the
number of elements of weight i, B_j the same for the symplectic dual, S_j for the shadow.  A global step
combines the rows
  0..3  512 (B_j - A_j) = 0      4  512 (S_0 - t A_0) = 0      5..7  512 S_j >= 0  (j = 1, 2, 3)
  8     512 (B_4 - A_4) >= 0     9  512 (floor(n/2) A_0 - S_2) >= 0  (after purity)     10  A_i - A_0 >= 0
into a form with negative constant term and no positive coefficient at a weight that is still possible.
A local step fixes an element a of weight i and uses the numbers of b in S with x positions b = 0,
z positions b = a and w other positions inside supp(a), and y nonzero positions outside it.
"""
import itertools
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
M = 512
BRANCHES = [(34, 0, 21), (34, 1, 13), (35, 0, 24), (35, 1, 31), (36, 0, 26), (36, 1, 32), (37, 0, 30), (37, 1, 1),
            (38, 0, 31), (38, 1, 15)]


def binom(n, k):
    if k < 0 or k > n:
        return 0
    num = den = 1
    for t in range(k):
        num, den = num * (n - t), den * (t + 1)
    q, r = divmod(num, den)
    assert r == 0
    return q


def kraw(n, j, i):
    """K_j(i) for the alphabet of size 4."""
    return sum((-1) ** r * binom(i, r) * binom(n - i, j - r) * 3 ** (j - r) for r in range(j + 1))


def kraw_product(n, j, i):
    """The coefficient of u^j in (1 + 3u)^(n-i) (1 - u)^i."""
    c = [1]
    for f in [3] * (n - i) + [-1] * i:
        c = [(c[t] if t < len(c) else 0) + f * (c[t - 1] if t else 0) for t in range(len(c) + 1)]
    return c[j] if j < len(c) else 0


# ---------------------------------------------------------------- stabilizer codes by listing

LETTER = {'I': (0, 0), 'X': (1, 0), 'Z': (0, 1), 'Y': (1, 1)}


def vector(word):
    return tuple(LETTER[c] for c in word)


def add(u, v):
    return tuple((a ^ c, b ^ d) for (a, b), (c, d) in zip(u, v))


def anticommute(u, v):
    return sum(a * d + b * c for (a, b), (c, d) in zip(u, v)) % 2


def weight(u):
    return sum(1 for p in u if p != (0, 0))


def span(gens, n):
    out = {tuple([(0, 0)] * n)}
    for g in gens:
        out |= {add(g, v) for v in out}
    return out


CODES = [('[[4,2,2]]', ['XXXX', 'ZZZZ'], 2), ('[[5,1,3]]', ['XZZXI', 'IXZZX', 'XIXZZ', 'ZXIXZ'], 3),
         ('[[6,0,4]]', ['XIIZYY', 'ZIIYXX', 'IXIYZY', 'IZIXYX', 'IIXYYZ', 'IIZXXY'], 4),
         ('[[6,4,2]]', ['XXXXXX', 'ZZZZZZ'], 2), ('[[5,2,1]]', ['XXIII', 'ZZIII', 'IIXZI'], 1)]


def small_code(name, words, fault=None):
    """Number of comparisons and list of failures for one code."""
    n = len(words[0])
    gens = [vector(w) for w in words]
    S = span(gens, n)
    bad = []
    if any(anticommute(u, v) for u in S for v in S):
        bad.append('%s: not isotropic' % name)
    size = len(S)
    A, B, Sh = [0] * (n + 1), [0] * (n + 1), [0] * (n + 1)
    low = n + 1
    for e in itertools.product(((0, 0), (1, 0), (0, 1), (1, 1)), repeat=n):
        w = weight(e)
        if e in S:
            A[w] += 1
        if all(not anticommute(g, e) for g in gens):
            B[w] += 1
            if e not in S:
                low = min(low, w)
        if all(anticommute(g, e) == weight(g) % 2 for g in gens):
            Sh[w] += 1
    count = 0
    for j in range(n + 1):
        b = sum(kraw(n, j, i) * A[i] for i in range(n + 1))
        s = sum((-1) ** i * kraw(n, j, i) * A[i] for i in range(n + 1))
        if fault == 'shadow' and j == 1:
            s += 1
        if b != size * B[j] or s != size * Sh[j]:
            bad.append('%s: identity fails at weight %d' % (name, j))
        count += 2
    d = low if low <= n else min(i for i in range(1, n + 1) if A[i])
    return count + 1, bad, S, d, A


def moments(S, n, bad, fault=None):
    """Three-position moments for every element a of the stabilizer of a code with pure distance >= 4."""
    count, size = 0, len(S)
    for a in S:
        i = weight(a)
        if i == 0:
            continue
        rows = {}
        for b in S:
            x = z = w = y = 0
            for p, q in zip(a, b):
                if p == (0, 0):
                    y += q != (0, 0)
                elif q == (0, 0):
                    x += 1
                elif q == p:
                    z += 1
                else:
                    w += 1
            if w % 2 or weight(b) != z + w + y or weight(add(a, b)) != x + w + y:
                bad.append('weights of b and a + b')
            rows[(x, z, y)] = rows.get((x, z, y), 0) + 1
        for r, s, l in itertools.product(range(4), repeat=3):
            if r + s + l > 3:
                continue
            left = sum(c * binom(x, r) * binom(z, s) * binom(y, l) for (x, z, y), c in rows.items())
            right = size * binom(i, r) * binom(i - r, s) * binom(n - i, l) * 3 ** l
            if fault == 'moment':
                right += 1
            if left * 4 ** (r + s + l) != right:
                bad.append('moment (%d,%d,%d) at weight %d' % (r, s, l, i))
            count += 1
    return count


# ---------------------------------------------------------------- certificates

def base_rows(n, t, pair_row):
    rows = []
    for j in range(4):
        rows.append([kraw(n, j, i) - (M if i == j else 0) for i in range(n + 1)])
    rows.append([(-1) ** i * kraw(n, 0, i) - (M * t if i == 0 else 0) for i in range(n + 1)])
    for j in (1, 2, 3):
        rows.append([(-1) ** i * kraw(n, j, i) for i in range(n + 1)])
    rows.append([kraw(n, 4, i) - (M if i == 4 else 0) for i in range(n + 1)])
    if pair_row:
        rows.append([(M * (n >> 1) if i == 0 else 0) - (-1) ** i * kraw(n, 2, i) for i in range(n + 1)])
    else:
        rows.append(None)
    return rows


def triples(n, i):
    return [(r, s, l) for r in range(4) for s in range(4) for l in range(4)
            if r + s + l <= 3 and s <= r and r + s <= i and l <= n - i]


def form(c, tr, x, z, y):
    return sum(ck * binom(x, r) * binom(z, s) * binom(y, l) for ck, (r, s, l) in zip(c, tr))


SCALE = [512, 128, 32, 8]                   # 512 divided by 4^h for h = 0..3
PAIR_COUNT = {18: 2, 20: 4, 22: 3}          # assumed lower bounds for the number of pairs, refuted by the steps
PAIR_FORM = {18: 36, 20: 72, 22: 24, 34: -104}
PAIR_CONST = 1936


def global_step(n, t, pair_row, J, i, m):
    rows = base_rows(n, t, pair_row)
    rows.append([(1 if k == i else 0) - (1 if k == 0 else 0) for k in range(n + 1)] if i is not None else None)
    if len(m) != len(rows):
        return ['length of the multiplier list']
    bad = []
    for a, row in enumerate(rows):
        if a >= 5 and m[a] < 0:
            bad.append('negative multiplier of the inequality %d' % a)
        if row is None and m[a] != 0:
            bad.append('multiplier of an absent row %d' % a)
    total = [sum(m[a] * row[k] for a, row in enumerate(rows) if row is not None) for k in range(n + 1)]
    if total[0] >= 0:
        bad.append('constant term %d' % total[0])
    bad += ['coefficient %d at weight %d' % (total[k], k) for k in J if total[k] > 0]
    return bad


def local_step(n, J, i, c, extra=None):
    """extra = (mu, kappa, column) adds the inequality of a pair-count step."""
    tr = triples(n, i)
    if len(c) != len(tr):
        return ['length of the coefficient list'], 0
    bad = []
    gap = sum(ck * SCALE[r + s + l] * binom(i, r) * binom(i - r, s) * binom(n - i, l) * 3 ** l
              for ck, (r, s, l) in zip(c, tr)) - form(c, tr, i, 0, 0) - form(c, tr, 0, i, 0)
    mu, kappa, column = extra or (0, 0, lambda x, z, w, y: 0)
    if mu < 0:
        bad.append('negative multiplier of the pair count')
    if gap - mu * kappa <= 0:
        bad.append('constant %d' % (gap - mu * kappa))
    alive, count = set(J), 0
    for x in range(i + 1):
        for z in range(i - x + 1):
            w = i - x - z
            if w % 2:
                continue
            for y in range(n - i + 1):
                if z + w + y in alive and x + w + y in alive:
                    count += 1
                    q = form(c, tr, x, z, y) + form(c, tr, z, x, y) + mu * column(x, z, w, y)
                    if q > 0:
                        bad.append('value %d at (%d,%d,%d,%d)' % (q, x, z, w, y))
    return bad, count


def branch(b, const=PAIR_CONST):
    """Check one branch; returns (failures, number of integer conditions, ended)."""
    n, t = b['n'], b['t']
    bad, count, ended = [], 0, False
    J = [k for k in range(1, n + 1) if k not in b['removed_at_start']]
    if b['removed_at_start'] and (t != 1 or any(k % 2 == 0 for k in b['removed_at_start'])):
        bad.append('only odd weights may be removed at the start, and only for t = 1')
    extra_order = []
    for pos, st in enumerate(b['steps'], 1):
        kind, i, m = st['kind'], st.get('weight'), st['multipliers']
        tag = '(%d,%d) step %d' % (n, t, pos)
        pure = all(k not in J for k in (1, 2, 3))
        if ended:
            bad.append(tag + ': step after the end')
        if kind != 'end' and i not in J:
            bad.append(tag + ': weight %s is already excluded' % i)
        if kind == 'global':
            got = global_step(n, t, b['pair_row'] and pure, J, i, m)
            count += len(J) + 1
        elif kind == 'end':
            got = global_step(n, t, b['pair_row'] and pure, J, None, m)
            count += len(J) + 1
            ended = True
        elif not pure:
            got = ['weights 1, 2, 3 must be excluded first']
        elif kind == 'local':
            got, c = local_step(n, J, i, m)
            count += c + 1
        elif kind == 'pairs':
            ok = (n, t) == (34, 1) and i in PAIR_COUNT
            got, c = local_step(n, J, i, m, (st['pair_multiplier'], -PAIR_COUNT.get(i, 0),
                                             lambda x, z, w, y: int(x == 0 and z == 0 and y == n - i)))
            got += [] if ok else ['pair-count step outside the branch (34,1)']
            extra_order.append(i)
            count += c + 1
        else:
            g = PAIR_FORM.get
            ok = kind == 'removal' and extra_order == [18, 20, 22] and i == 34 and (n, t) == (34, 1) \
                and J == [18, 20, 22, 24, 26, 28, 30, 32, 34]
            got, c = local_step(n, J, i, m, (st['pair_multiplier'], const + g(0, 0) + g(i, 0),
                                             lambda x, z, w, y: g(z + w + y, 0) + g(x + w + y, 0)))
            got += [] if ok else ['removal step needs the three pair-count steps']
            count += c + 1
        bad += ['%s: %s' % (tag, x) for x in got[:3]]
        if kind in ('global', 'local', 'removal') and i in J:
            J.remove(i)
    return bad, count, ended


def lean_branches():
    """The same data read from the Lean certificate modules."""
    folder = os.path.join(HERE, '..', 'src', 'BinaryQECC', 'Certificates')
    text = ''
    for f in ('Cells34to36.lean', 'Cells37to38.lean', 'Cell34Even.lean'):
        with open(os.path.join(folder, f), encoding='utf-8') as h:
            text += h.read().replace('\r\n', '\n')
    num = lambda s: [int(v) for v in s.replace(' ', '').split(',') if v]
    lists = dict(re.findall(r'^def (\w+) : List Step := \[(.*?)\n  \]', text, re.S | re.M))
    removed = {k: num(v) for k, v in re.findall(r'^def (\w+) : List Nat := \[(.*?)\]', text, re.S | re.M)}
    flag = {(int(n), int(t)): f == 'true' for n, t, f in
            re.findall(r'^theorem s(\d\d)_(\d)_1 : stepOK \d+ \d \d+ (true|false) ', text, re.M)}
    flag[(34, 1)] = re.search(r'^theorem s34e_1 : stepOK 34 1 17 (true|false) ', text, re.M).group(1) == 'true'

    def steps(body):
        out = []
        for kind, i, m in re.findall(r'Step\.([gle])(?: (\d+))? \[(.*?)\]', body, re.S):
            m = num(m)
            out.append({'kind': 'global', 'weight': int(i), 'multipliers': m} if kind == 'g' else
                       {'kind': 'local', 'weight': int(i), 'multipliers': m} if kind == 'l' else
                       {'kind': 'end', 'multipliers': m})
        return out
    out = []
    for n, t, _ in BRANCHES:
        if (n, t) == (34, 1):
            st = steps(lists['pre34_1'])
            for name, i in (('c34_18', 18), ('c34_20', 20), ('c34_22', 22), ('p34_34', 34)):
                m = re.search(r'^theorem %s : lchkX 34 (\d+) \(.*?\) \[(.*?)\] (\d+) ' % name, text, re.M)
                assert int(m.group(1)) == i
                st.append({'kind': 'pairs' if i < 34 else 'removal', 'weight': i, 'multipliers': num(m.group(2)),
                           'pair_multiplier': int(m.group(3))})
            m = re.search(r'^theorem e34_1 : gok 34 1 17 0 .*? \[(-?\d[-\d, ]*)\] = true', text, re.M)
            st.append({'kind': 'end', 'multipliers': num(m.group(1))})
        else:
            st = steps(lists['br%d_%d' % (n, t)])
        out.append({'n': n, 't': t, 'pair_row': flag[(n, t)], 'removed_at_start': removed.get('rem%d_%d' % (n, t), []),
                    'steps': st})
    return out


# ---------------------------------------------------------------- rows

PLANTS = ('krawtchouk', 'shadow', 'moment', 'transcription', 'global', 'local', 'pairs', 'missing-end')


def main(argv):
    plant = None
    if argv:
        if len(argv) != 2 or argv[0] != '--plant' or argv[1] not in PLANTS:
            print(__doc__)
            print('plants: ' + ' '.join(PLANTS))
            return 2
        plant = argv[1]
    total = failures = 0

    def row(letter, text, count, bad):
        nonlocal total, failures
        total += count
        failures += len(bad)
        print('%s %-62s %7d %s' % (letter, text, count, 'ok' if not bad else 'BAD %d: %s' % (len(bad), bad[0])))

    bad, count = [], 0
    for n in range(34, 39):
        for j in range(5):
            for i in range(n + 1):
                other = kraw_product(n, j, i) + (1 if plant == 'krawtchouk' and (n, j, i) == (36, 3, 14) else 0)
                bad += [] if kraw(n, j, i) == other else ['K_%d(%d; %d)' % (j, i, n)]
                count += 1
    row('A', 'Krawtchouk numbers, two formulas', count, bad)

    bad, count, hexacode = [], 0, None
    for name, words, d in CODES:
        c, b, S, got, _ = small_code(name, words, plant)
        bad += b + ([] if got == d else ['%s: distance %d' % (name, got)])
        count += c + 1
        if name == '[[6,0,4]]':
            hexacode = S
    row('B', 'dual and shadow enumerators of %d small codes' % len(CODES), count, bad)

    bad = []
    row('C', 'three-position moments of [[6,0,4]]', moments(hexacode, 6, bad, plant), bad)

    with open(os.path.join(HERE, '..', 'data', 'certificates.json'), encoding='utf-8') as f:
        cert = json.load(f)['branches']
    if plant == 'transcription':
        cert[4]['steps'][0]['multipliers'][0] += 1
    lean = lean_branches()
    bad = ['branch %d differs' % k for k, (a, b) in enumerate(zip(cert, lean), 1) if a != b]
    bad += [] if len(cert) == len(lean) == len(BRANCHES) else ['number of branches']
    count = sum(len(s['multipliers']) for b in lean for s in b['steps'])
    row('D', 'certificate integers equal to the Lean lists', count, bad)

    find = lambda kind: next(s for b in cert for s in b['steps'] if s['kind'] == kind)
    if plant == 'global':
        find('global')['multipliers'][5] = -1
    if plant == 'local':
        find('local')['multipliers'][0] += 10 ** 9
    if plant == 'pairs':
        find('pairs')['pair_multiplier'] = -1
    if plant == 'missing-end':
        cert[8]['steps'].pop()
    bad, count, ended, steps = [], 0, [], 0
    for b in cert:
        got, c, e = branch(b)
        bad += got
        count += c
        ended.append(e)
        steps += len(b['steps'])
    row('E', '%d steps in %d branches' % (steps, len(cert)), count, bad)

    want = {(n, t): s for n, t, s in BRANCHES}
    bad = [] if [(b['n'], b['t']) for b in cert] == [(n, t) for n, t, _ in BRANCHES] else ['list of branches']
    bad += ['(%d,%d): %d steps' % (b['n'], b['t'], len(b['steps'])) for b in cert
            if len(b['steps']) != want.get((b['n'], b['t']))]
    bad += ['(%d,%d) does not end' % (b['n'], b['t']) for b, e in zip(cert, ended) if not e]
    row('F', 'both branches of each cell end in a contradiction', 3 * len(cert), bad)

    code = 0 if failures == 0 else 1
    print('CHECKS=%d' % total)
    print('BAD=%d' % failures)
    print('FloatOps=0')
    print('EXIT=%d' % code)
    return code


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
