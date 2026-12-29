from far import far,check
rows="""4 4 9 9 9;4 5 11 11 11;4 6 14 14 14;4 7 16 16 16;4 8 18 18 18;4 9 21 21 21;5 5 14 14 14;5 6 18 18 17;5 7 20 20 20;5 8 23 23 23;5 9 27 27 26;6 6 22 22 22;6 7 26 25 26;6 8 30 28 30;6 9 34 33 34;7 7 29 29 29;7 8 33 33 33;7 9 39 39 38;8 8 38 38 38;8 9 45 45 43;9 9 51 51 51;10 10 61 61 61"""
for l in rows.split(';'):
    m,n,o,a,b=map(int,l.split()); x,y=m*n-check(far(m,n,1),1),m*n-check(far(n,m,1),1)
    if (x,y)!=(a,b): print('differs',m,n,(a,b),(x,y))
def gk(m,n):
    a=(m%3)*(n%3); r={0:0,1:1,2:2,4:3}[a]; M,N=m//3,n//3
    c=min(M,N) if m%3==0==n%3 else M if m%3==0 else N if n%3==0 else M+N-1
    return (m*n-a)//3+r+c
bad=[(m,n) for m in range(4,121) for n in range(m,121) if min(check(far(m,n,1),1) or 10**9,check(far(n,m,1),1) or 10**9)!=gk(m,n)]
print('k=1 FR vs GK, 4..120: differ',len(bad),bad[:5])
