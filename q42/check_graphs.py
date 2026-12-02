"""Small embedded-tree audit against adjacency-list distances; no boundary DP."""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(1, n-k+2):
        for tail in compositions(n-i, k-1):
            yield (i,) + tail


@lru_cache(None)
def planted(n):
    if n == 1:
        return ((),)
    return tuple(t for k in range(2, n+1) for parts in compositions(n,k)
                 for t in product(*(planted(i) for i in parts)))


def expand(t):
    graph, rim, parent, level = [], [], [], []

    def visit(tree, up):
        v = len(graph)
        graph.append(set())
        level.append(0 if up is None else level[up]+1)
        if up is not None:
            graph[up].add(v)
            graph[v].add(up)
        if not tree:
            parent.append(up)
            rim.append(v)
        for sub in tree:
            visit(sub, v)

    visit(t, None)
    for u,v in zip(rim,rim[1:]+rim[:1]):
        graph[u].add(v)
        graph[v].add(u)
    return graph,rim,parent,level


def distances(graph, source):
    d = {source: 0}
    queue = deque([source])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in d:
                d[v] = d[u]+1
                queue.append(v)
    return d


def try_coloring(graph, rim, parent, level, d, k, residual=None):
    # Direct assignment to vertices, using only distances in the actual graph.
    colors = {v: level[v]%2 for v in range(len(graph)) if v not in rim}

    def extend(i):
        if i == len(rim):
            return True
        v = rim[i]
        allowed = [1-colors[parent[i]], *range(2,k+2)]
        if residual is not None:
            allowed = allowed[1:] if i in residual else allowed[:1]
        for c in allowed:
            if all(cc != c or d[i][u] > (1 if c < 2 else 2) for u,cc in colors.items()):
                colors[v] = c
                if extend(i+1):
                    return True
                del colors[v]
        return False

    if not extend(0):
        raise ValueError(f'no actual graph coloring: {graph}, rim {rim}, residual {residual}')
    for u,v in combinations(range(len(graph)),2):
        if colors[u] == colors[v]:
            if u in rim:
                dist = d[rim.index(u)][v]
            elif v in rim:
                dist = d[rim.index(v)][u]
            else:
                dist = 1 if v in graph[u] else 2  # internal vertices are all ordinary
            if dist <= (1 if colors[u] < 2 else 2):
                raise ValueError('invalid full coloring')


def audit(tree, counts):
    graph,rim,parent,level = expand(tree)
    n = len(rim)
    d = [distances(graph,v) for v in rim]
    deg = max(map(len, graph))
    k = (deg+1)//2
    counts['trees'] += 1
    for i,j in combinations(range(n),2):
        pred = (parent[i] == parent[j] or min(j-i,n+i-j) <= 2)
        if pred != (d[i][rim[j]] <= 2):
            raise ValueError('leaf distance model failed')
    if len(set(parent)) == 1:
        counts['wheels'] += 1
        try_coloring(graph,rim,parent,level,d,k)
        return
    if deg <= 4:
        try_coloring(graph,rim,parent,level,d,k)
        counts['small_degree'] += 1
    # Test every cut permitted by the proof, even when degree 3 or 4.
    tested = 0
    for first in range(n):
        if n%2 and parent[first-1] == parent[first]:
            continue
        residual = {(first+i)%n for i in range(0,n,2)}
        positions = sorted(residual)
        size = len(positions)
        if any(2*r > len(graph[p]) for p,r in Counter(parent[i] for i in positions).items()):
            raise ValueError('parent capacity failed')
        for a,b in combinations(range(size),2):
            i,j = positions[a],positions[b]
            if d[i][rim[j]] <= 2 and parent[i] != parent[j] and min(b-a,size+a-b) > 1:
                raise ValueError('nonlocal conflict')
        for a,b,c,e in combinations(positions,4):
            if parent[a] == parent[c] and parent[b] == parent[e] and parent[a] != parent[b]:
                raise ValueError('crossing partition')
        if deg >= 5:
            try_coloring(graph,rim,parent,level,d,k,residual)
            counts['large_degree_cuts_colored'] += 1
        tested += 1
    if tested == 0:
        raise ValueError('no legitimate cut')
    counts['cuts'] += tested


def main():
    counts = Counter()
    for n in range(3,9):
        for t in planted(n):
            if len(t) >= 3:
                audit(t,counts)
    print('PASS graph-distance audit (3 through 8 leaves):',
          ', '.join(f'{key}={counts[key]}' for key in sorted(counts)))


if __name__ == '__main__':
    main()
