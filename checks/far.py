# Gue's Fill-and-Rotate (Algorithm 1, 2005 preprint, Appendix A). grid with n-long side at bottom. returns number of aisle cells, checks validity
import sys
from collections import deque
def far(m,n,k):
    # represent unmarked region as rectangle [r0,r1)x[c0,c1); r=0 bottom. rotate ccw: right side becomes ... bottom = left or right; symmetric choice
    g=[[None]*n for _ in range(m)]
    R=[0,m,0,n]
    # orientation d: 0 bottom=low rows,1: bottom=low columns, 2: bottom=high rows, 3: high columns
    def rem(d): return (R[1]-R[0]) if d%2==0 else (R[3]-R[2])
    def put(d,cnt,val):
        cnt=min(cnt,rem(d))
        for _ in range(cnt):
            if d==0:
                for c in range(R[2],R[3]): g[R[0]][c]=val
                R[0]+=1
            elif d==2:
                for c in range(R[2],R[3]): g[R[1]-1][c]=val
                R[1]-=1
            elif d==1:
                for r in range(R[0],R[1]): g[r][R[2]]=val
                R[2]+=1
            else:
                for r in range(R[0],R[1]): g[r][R[3]-1]=val
                R[3]-=1
    put(0,k,1);put(0,1,0)
    put(1,k,1);put(1,1,0);l1=n-(k+1)
    while l1>=2*k+1: put(1,2*k,1);put(1,1,0);l1-=2*k+1
    if l1<=k: put(1,l1,1)
    else:
        d=2; l2=m-(k+1)          # rotate further: opposite (top) side is now the bottom
        put(d,k,1);l2-=k
        while l2>2*k+1: put(d,1,0);put(d,2*k,1);l2-=2*k+1
        if l2>k: put(d,1,0);put(d,l2-1,1)
        else:
            # rotate clockwise: back to orientation 1 side
            d=1
            put(d,k,1);put(d,1,0)
            if True:
                put(d,rem(d),1) if False else None
            # step 6: rotate clockwise, fill l2-1 rows, aisle in the last row
            put(0,l2-1,1) if False else None
            d=0
            while rem(0)>1: 
                put(0,1,1)
            put(0,1,0)
    return g
def check(g,k):
    m=len(g);n=len(g[0]);S=[(i,j) for i in range(m) for j in range(n) if g[i][j]==0]
    if any(g[i][j] is None for i in range(m) for j in range(n)): return None
    if not any(i in(0,m-1) or j in(0,n-1) for i,j in S): return None   # no door
    D={s:0 for s in S};q=deque(S)
    while q:
        i,j=q.popleft()
        for a,b in((i+1,j),(i-1,j),(i,j+1),(i,j-1)):
            if 0<=a<m and 0<=b<n and (a,b) not in D: D[a,b]=D[i,j]+1;q.append((a,b))
    if max(D.values())>k: return None
    seen={S[0]};q=[S[0]];SS=set(S)
    while q:
        i,j=q.pop()
        for p in((i+1,j),(i-1,j),(i,j+1),(i,j-1)):
            if p in SS and p not in seen: seen.add(p);q.append(p)
    return len(S) if len(seen)==len(S) else None
if __name__=="__main__":
    k=int(sys.argv[1]);t={}
    for l in open(sys.argv[2]).read().split('\n'):
        if l.strip(): t[len(t)+1]=list(map(int,l.split()))
    for m in t:
        if m<2*k+2: continue
        out=[]
        for n in range(max(m,2*k+2),len(t[m])+1):
            a=check(far(m,n,k),k);b=check(far(n,m,k),k)
            c=min(x for x in(a,b,10**6) if x)
            out.append((n,t[m][n-1],a,b,c-t[m][n-1]))
        print(m,out)
