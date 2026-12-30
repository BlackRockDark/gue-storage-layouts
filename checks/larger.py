# Longer and wider floors: the layouts of Proposition 3.1 for every length, Fill-and-Rotate on them (Theorem 1.2),
# the layouts of Theorem 1.5, the example of Remark 7.5, and Theorem 1.5 against the exact values in dp-output.txt.
# usage: larger.py [kmax] (default 12)
import os,sys; H0=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H0)
from far import far,check
def grid(S,H,W): return [[0 if (r,c) in S else 1 for c in range(1,W+1)] for r in range(1,H+1)]
def lay(k,H):                        # H rows, 2k+2 columns
    K=2*k+1; B=H
    while B>4*k+2: B-=K
    h=-(-B//2); t=h-k; b=2*h-k
    S={(t,c) for c in range(k+2-t,k+2+t)}|{(r,k+1) for r in range(t+1,H+1)}|{(b,c) for c in range(k+2,2*k+3)}
    while B<H: S|={(B+k+1,c) for c in range(k+2,2*k+3)}; B+=K
    return grid(S,H,2*k+2)
def comb(k,q,m):                     # q(2k+1) rows, m columns
    K=2*k+1; n=q*K
    return grid({(r,k+1) for r in range(1,n+1)}|{(k+1+i*K,c) for i in range(q) for c in range(k+2,m+1)},n,m)
def example(k,q):                    # Remark 7.5
    m,n=4*k+4,2*k*q
    S={(r,c) for r in range(1,n+1) for c in (k+1,3*k+4)}|{(k+1,c) for c in range(k+1,3*k+5)}
    for i in range(1,q): S|={(k+1+2*k*i,c) for c in (range(k+2,2*k+3) if i%2 else range(2*k+3,3*k+4))}
    V={sum((r,c) in S and (r+1,c) in S for c in range(1,m+1)) for r in range(1,n)}
    return m,n,grid(S,n,m),V
if __name__=="__main__":
    kmax=int(sys.argv[1]) if len(sys.argv)>1 else 12; n1=n2=n3=0
    for k in range(1,kmax+1):
        K=2*k+1; worst=0
        for H in range(2*k+2,2*k+2+4*K):
            q,r=(H-1)//K,(H-1)%K+1; assert H==q*K+r and q>=1
            a=check(lay(k,H),k); assert a==-(-(3*k+2)*H//K),(k,H,a)
            d=(r-1)//2 if r<=k else (K-r)//2
            assert check(far(H,2*k+2,k),k)==a+d==check(far(2*k+2,H,k),k),(k,H)
            assert (d==0)==(r in (1,2,2*k,2*k+1)); worst=max(worst,d); n1+=1
        assert worst==k//2
        for q in (2,3):
            for m in range(2*k+2,6*k+5):
                a=check(comb(k,q,m),k); assert a==q*(m+k)==check(far(m,q*K,k),k),(k,q,m); n2+=1
        if k>=2:
            q=K*(k+1)//(k-1)+1; m,n,g,V=example(k,q); a=check(g,k); n3+=1
            assert a==2*n+(q+1)*(k+1) and V=={2} and 2*K<m and K*a<(m+k)*n and K*a>=m*n+k*min(m,n),(k,a)
    v={}
    for l in open(next(p for p in (H0+'/dp-output.txt',H0+'/../data/dp-output.txt') if os.path.exists(p))):
        k,W,H,a=map(int,l.split()[:4])
        if min(W,H)>=2*k+2: v[k,min(W,H),max(W,H)]=a
    ex=0
    for (k,m,n),a in v.items():      # m <= n
        K=2*k+1; e=set()
        assert K*a>=m*n+k*m
        if m==2*k+2: e.add(-(-(3*k+2)*n//K))
        if m<=3*k+2: assert K*a>=(m+k)*n
        if m<=3*k+2 and n%K==0: e.add((m+k)*n//K)
        if m==4*k+2: e.add(2*n+2*k)
        if n==4*k+2: e.add(2*m+2*k)
        assert e<= {a},(k,m,n,a,e); ex+=bool(e)
    print('ok: %d floors with a side 2k+2, %d layouts with a side q(2k+1), %d examples of Remark 7.5; %d exact values, %d of them given by the theorems'%(n1,n2,n3,len(v),ex))
