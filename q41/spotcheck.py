"""Enumerate plane trees by vertex count with a distinguished leaf, run unrestricted SAT,
and check each five-color witness using an independently implemented walk test."""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import subprocess

RADIUS = [1, 1, 2, 2, 3]


@lru_cache(None)
def branches(n):
    if n == 1:
        return ((),)
    result = []
    def fill(budget, parts):
        if not budget:
            if 2 <= len(parts) <= 4:
                result.extend(tuple(children) for children in product(*(branches(i) for i in parts)))
            return
        if len(parts) < 4:
            for i in range(1, budget + 1):
                if i != 2:
                    fill(budget-i, parts+(i,))
    fill(n-1, ())
    return tuple(result)


def make_graph(branch):
    edges = []
    leaves = [0]
    count = 1
    def visit(tree, parent):
        nonlocal count
        v = count
        count += 1
        edges.append((parent, v))
        if not tree:
            leaves.append(v)
        for child in tree:
            visit(child, v)
    visit(branch, 0)
    edges.extend(zip(leaves, leaves[1:] + leaves[:1]))
    return count, edges


def solve(graph, solver, folder):
    n, edges = graph
    adj = [set() for _ in range(n)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    def literal(v, c):
        return 5 * v + c + 1
    clauses = [[literal(v,c) for c in range(5)] for v in range(n)]
    for v in range(n):
        clauses.extend([-literal(v,c), -literal(v,d)] for c,d in combinations(range(5),2))
        dist = {v: 0}
        queue = deque([v])
        while queue:
            u = queue.popleft()
            if dist[u] == 3:
                continue
            for w in adj[u]:
                if w not in dist:
                    dist[w] = dist[u] + 1
                    queue.append(w)
        for w, d in dist.items():
            if w > v:
                clauses.extend([-literal(v,c), -literal(w,c)] for c in range(5) if d <= RADIUS[c])
    cnf = folder / 'graph.cnf'
    cnf.write_text(f'p cnf {n*5} {len(clauses)}\n' +
                   ''.join(' '.join(map(str, clause))+' 0\n' for clause in clauses))
    run = subprocess.run([solver, '-q', str(cnf)], capture_output=True, text=True)
    if run.returncode != 10:
        raise ValueError((graph,run.returncode,run.stderr))
    true = {int(x) for line in run.stdout.splitlines() if line.startswith('v ') for x in line.split()[1:] if int(x)>0}
    answer = [next(c for c in range(5) if literal(v,c) in true) for v in range(n)]
    # Independent from the encoding: enumerate walks of the three forbidden lengths.
    for start, color in enumerate(answer):
        reached = {start}
        for _ in range(RADIUS[color]):
            reached = {y for x,y in edges if x in reached} | {x for x,y in edges if y in reached}
            if any(v!=start and answer[v]==color for v in reached):
                raise AssertionError((start, color, answer))
    return max(map(len,adj))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('solver')
    ap.add_argument('limit', type=int)
    args=ap.parse_args()
    counts=Counter()
    with TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        for n in range(4,args.limit+1):
            line=Counter()
            for branch in branches(n-1):
                degree = solve(make_graph(branch), args.solver, Path(tmp))
                line[degree]+=1
            counts.update(line)
            print(n, sorted(line.items()),flush=True)
    print('PASS unrestricted SAT and witness check, distinguished-leaf plane trees', sorted(counts.items()),flush=True)

if __name__=='__main__':
    main()
