"""Check the history certificate by pulling target states backwards through branches.

Also compare independently generated first/last profiles with the input certificate.
Uses Python's standard library. No search routine or C++ module is imported.
"""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

BASE = Path(__file__).resolve().parent
PAIRS = tuple(permutations(range(4), 2))  # A, B, X, Y; old to recent
N = len(PAIRS)
LEAF = -1


def load(name, delimiter=None):
    values = []
    for line in (BASE / name).read_text().splitlines():
        row = tuple(map(int, line.split(delimiter)))
        if len(row) != N or any(x < 0 or x >= 1 << N for x in row):
            raise ValueError(f'invalid entry in {name}')
        values.append(row)
    if not values or len(set(values)) != len(values):
        raise ValueError(f'empty or duplicate profiles in {name}')
    return values


def union(parts):
    out = 0
    for part in parts:
        out |= part
    return out


def packed(masks):
    return sum(mask << (N*i) for i, mask in enumerate(masks))


def projection(profile):
    # A first pair (c,d) can follow history (a,b) iff the four letters pass
    # exactly the three tests straddling the boundary.
    return tuple(union(profile[i] for i, (c,d) in enumerate(PAIRS)
                       if c != b and (a != c or c < 2) and (b != d or d < 2))
                 for a,b in PAIRS)


def predecessors(rows):
    # table[goals] = all histories leading to at least one state in 'goals'.
    columns = [sum(1 << i for i in range(N) if rows[i] & (1 << j))
               for j in range(N)]
    table = [0]
    for col in columns:
        table += [x | col for x in table]
    return table


def direct(c):
    # Obtain the predecessor table by specifying source and target explicitly.
    return predecessors([sum(1 << j for j,(b2,c2) in enumerate(PAIRS)
                             if b == b2 and c == c2 and (a != c or c < 2))
                         for a,b in PAIRS])


def verify_history(rows):
    perm = [PAIRS.index(tuple((1,0,2,3)[x] for x in pair)) for pair in PAIRS]
    branches = [predecessors([sum(1 << j for j in range(N)
                                 if mat[perm[i]] & (1 << perm[j]))
                             for i in range(N)]) for mat in rows]
    letters = {c: direct(c) for c in (1,2,3)}
    # Columns, rather than rows, encode bounds in the final comparisons.
    bounds = [packed([sum(1 << i for i in range(N) if mat[i] & (1 << j))
                      for j in range(N)]) for mat in rows]

    def rewind(parts, goal, spent):
        if not goal or not parts:
            return goal
        last = parts[-1]
        if last != LEAF:
            return previous(parts[:-1], branches[last][goal], spent)
        incoming = 0
        for c in (1,2,3):
            flag = 0 if c == 1 else 1 << c
            if spent & flag == 0:
                incoming |= previous(parts[:-1], letters[c][goal], spent | flag)
        return incoming

    previous = lru_cache(maxsize=200_000)(rewind)
    types = range(LEAF, len(rows))
    counts = []
    for n in (2,3):
        count = 0
        for parts in product(types, repeat=n):
            rel = packed(rewind(parts, 1 << j, 0) for j in range(N))
            if not any((bound & rel) == bound for bound in bounds):
                raise ValueError(f'closure failed at {parts}')
            count += 1
        counts.append(count)
    roots = 0
    for degree in (3,4):
        for last in types:
            parts = (LEAF,) * (degree-1) + (last,)
            if not any(rewind(parts, 1 << j, 0) & (1 << j) for j in range(N)):
                raise ValueError(f'root failed at {parts}')
            roots += 1
    print(f'PASS backward history check: {len(rows)} relations, '
          f'{counts[0]} + {counts[1]} branch tuples, {roots} root tuples')


def main():
    history = load('history.csv', ',')
    # The closure and root check do not use the endpoint certificate.
    verify_history(history)
    profiles = load('endpoint.cert')
    projected = {packed(projection(profile)) for profile in profiles}
    minimal = {r for r in projected if not any(s != r and (s & r) == s for s in projected)}
    if minimal != set(map(packed, history)):
        raise ValueError('projected minimal profiles differ from the supplied certificate')
    print(f'PASS projection: {len(profiles)} endpoint profiles, {len(projected)} images, '
          f'{len(minimal)} minimal images, exactly history.csv')


if __name__ == '__main__':
    main()
