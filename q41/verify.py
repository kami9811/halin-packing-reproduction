"""Independent finite certificate checker for the degree-five Halin theorem (Python 3)."""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

A, B, X, Y = range(4)
PAIRS = tuple(permutations(range(4), 2))
STATES = tuple((u, v, debt) for debt in range(4) for u, v in PAIRS)
INDEX = {s: i for i, s in enumerate(STATES)}
N = len(STATES)
IDENTITY = tuple(1 << i for i in range(N))


def swap(c):
    return (B, A, X, Y)[c]


def rows_to_int(rows):
    return int.from_bytes(b''.join(row.to_bytes(6, 'little') for row in rows), 'little')


@lru_cache(maxsize=500000)
def image(targets, relation):
    result = 0
    while targets:
        bit = targets & -targets
        result |= relation[bit.bit_length() - 1]
        targets -= bit
    return result


@lru_cache(maxsize=55000)
def concat(left, right):
    return tuple(image(row, right) for row in left)


def walk(start, word):
    u, v = start
    for c in word:
        if c == v or (c in (X, Y) and c == u):
            return None
        u, v = v, c
    return u, v


def eligible(word, marked):
    direct = word if marked is None else word[:marked] + word[marked+1:]
    return A not in direct and direct.count(X) <= 1 and direct.count(Y) <= 1


def terminal(n):
    rows = [0] * N
    for word in product(range(4), repeat=n):
        allowed_marks = [m for m in [None, *range(n)] if eligible(word, m)]
        if not allowed_marks:
            continue
        for i, (u, v, debt) in enumerate(STATES):
            end = walk((u,v), word)
            if end is None:
                continue
            for mark in allowed_marks:
                if mark is None:
                    out = max(0, debt-n)
                else:
                    if debt > min(2, mark):
                        continue
                    out = 3-min(2, n-1-mark)
                rows[i] |= 1 << INDEX[end + (out,)]
    return tuple(rows)


def one(c):
    rows = []
    for u,v,d in STATES:
        dest = walk((u,v), (c,))
        rows.append(0 if dest is None else 1 << INDEX[dest + (max(0,d-1),)])
    return tuple(rows)


LETTERS = {c: one(c) for c in (B,X,Y)}


def flipped(m):
    perm = [INDEX[swap(u),swap(v),d] for u,v,d in STATES]
    return tuple(sum(1<<j for j in range(N) if m[perm[i]] & (1<<perm[j])) for i in range(N))


def minimal(relations):
    # Sorting by cardinality allows a single pass without deleting earlier entries.
    items = sorted(set(relations), key=lambda m: sum(bin(row).count('1') for row in m))
    keep = []
    bounds = []
    for m in items:
        v = rows_to_int(m)
        if not any(b & v == b for b in bounds):
            keep.append(m)
            bounds.append(v)
    return keep


def load():
    lines = Path(__file__).with_name('guard.txt').read_text().splitlines()
    data = [tuple(map(int, line.split())) for line in lines]
    if not data or len(set(data)) != len(data) or any(len(m)!=N or any(x<0 or x>=1<<N for x in m) for m in data):
        raise ValueError('malformed certificate')
    return data


def group(mask):
    runs = []
    for item in mask:
        if item and runs and runs[-1]:
            runs[-1] += 1
        else:
            runs.append(item)
    return tuple(runs)


@lru_cache(None)
def templates(pattern):
    leaves = pattern.count(0)
    return [tuple(symbols) for symbols in product((B,X,Y), repeat=leaves)
            if symbols.count(X)<=1 and symbols.count(Y)<=1]


def mixed(pattern, blocks):
    # Split the word once per direct-leaf assignment. Matrices of entire consecutive
    # internal-child runs have already been computed; associations are immaterial.
    combined = 0
    for seq in templates(pattern):
        colors, children = iter(seq), iter(blocks)
        terms = [next(children) if p else LETTERS[next(colors)] for p in pattern]
        rel = terms[0]
        for part in terms[1:]:
            rel = concat(rel, part)
        combined |= rows_to_int(rel)
    return combined


def main():
    cert = load()
    bounds = [rows_to_int(m) for m in cert]
    def covered(v):
        if not any((v & b) == b for b in bounds):
            raise AssertionError('subtree closure failed')
    runs = {1: [flipped(m) for m in cert]}
    for n in range(2,5):
        pairs = len(runs[n-1])*len(runs[1])
        runs[n] = minimal(concat(x,y) for x in runs[n-1] for y in runs[1])
        print(f'Run length {n}: {pairs} products, {len(runs[n])} minimal',flush=True)
    cases = []
    for n in (2,3,4):
        covered(rows_to_int(terminal(n)))
        count=1
        for mask in product((0,1), repeat=n):
            if not any(mask):
                continue
            pattern = group(mask)
            for blocks in product(*(runs[k] for k in pattern if k)):
                covered(mixed(pattern,blocks))
                count += 1
        cases.append(count)
        print(f'Arity {n}: {count} verified cases',flush=True)
    roots = 0
    for n in (2,3,4):
        fan = terminal(n)
        for child in runs[1]:
            if not any(row & (1<<i) for i,row in enumerate(concat(child,fan))):
                raise AssertionError('root has no circular run')
            roots += 1
    print(f'PASS {len(cert)} certificate relations, {sum(cases)} grouped branch cases, {roots} root cases',flush=True)


if __name__=='__main__':
    main()
