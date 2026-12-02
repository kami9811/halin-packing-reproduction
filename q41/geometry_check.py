"""Independently compare two marked fans with graph distances on explicit plane trees."""
from collections import deque
from itertools import combinations
from spotcheck import branches, make_graph


def check(branch):
    n, edges = make_graph(branch)
    tree = edges[:n-1]
    rim = [a for a,b in edges[n-1:]]
    leaves = set(rim)
    adj = [set() for _ in range(n)]
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    hubs = set(range(n))-leaves
    if len(hubs)<3:
        return 0
    tips = {h for h in hubs if len(adj[h] & hubs)==1}
    parent = {v:(adj[v]&hubs).pop() for v in rim}
    def towards(x, y, direction):
        pos = rim.index(x)
        arc = []
        while rim[pos]!=y:
            arc.append(rim[pos])
            pos = (pos+direction)%len(rim)
        arc.append(y)
        left = 0
        while parent[arc[left+1]]==parent[x]:
            left+=1
        right = 0
        while parent[arc[-right-2]]==parent[y]:
            right+=1
        gap = len(arc)-left-right-2
        return min(left,2)+gap+1+min(right,2)
    count=0
    candidates = [v for v in rim if parent[v] in tips]
    for x in candidates:
        distance = {x:0}
        q = deque([x])
        while q:
            z=q.popleft()
            for w in adj[z]:
                if w not in distance:
                    distance[w]=distance[z]+1
                    q.append(w)
        for y in candidates:
            if x>=y or parent[x]==parent[y]:
                continue
            predicted = min(towards(x,y,1),towards(x,y,-1))>=4
            if predicted != (distance[y]>=4):
                raise AssertionError((branch,x,y,distance[y],predicted))
            count+=1
    return count


if __name__=='__main__':
    import argparse
    arg=argparse.ArgumentParser()
    arg.add_argument('limit', type=int,nargs='?',default=16)
    limit=arg.parse_args().limit
    total=trees=0
    for n in range(4,limit+1):
        arr = branches(n-1)
        total+=sum(check(t) for t in arr)
        trees+=len(arr)
    print(f'PASS distances in {trees} distinguished-leaf plane trees, {total} distinct-tip pairs, at most {limit} vertices')
