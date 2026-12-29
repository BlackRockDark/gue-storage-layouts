# Theorem 1.1: floor with W = 2k+2 columns and H rows, 2k+2 <= H <= 4k+2. Checks the layouts and the counts of Fill-and-Rotate, k <= 40.
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from far import far,check
def lay(k,H):
    h=-(-H//2); t=h-k; b=2*h-k
    S=[(t,c) for c in range(k+2-t,k+2+t)]+[(r,k+1) for r in range(t+1,H+1)]+[(b,c) for c in range(k+2,2*k+3)]
    assert len(S)==len(set(S))==H+h+1 and (H,k+1) in S
    return [[0 if (r,c) in set(S) else 1 for c in range(1,2*k+3)] for r in range(1,H+1)]
if __name__=="__main__":
    K=int(sys.argv[1]) if len(sys.argv)>1 else 40
    for k in range(1,K+1):
        for H in range(2*k+2,4*k+3):
            a=check(lay(k,H),k); assert a==H+(H+1)//2+1
            f=2*H-k if H<=3*k+1 else H+2*k+2
            assert check(far(H,2*k+2,k),k)==f==check(far(2*k+2,H,k),k),(k,H)
            assert f-a==(H//2-k-1 if H<=3*k+1 else 2*k+1-(H+1)//2)
        assert 5*k+4==check(far(3*k+2,2*k+2,k),k)==check(lay(k,3*k+2),k)+k//2
    print('Theorem 1.1 and Fill-and-Rotate on the same floors: ok for k <=',K)
