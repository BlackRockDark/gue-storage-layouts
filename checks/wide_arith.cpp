// Exact integer checks for Section A.7: Lemma A.9 for 2e <= k, and the inequality at the end of the section for every e up to k. usage: wide_arith kmin kmax
// The search is finite: if alpha grows by 1, K alpha grows by K and M falls by at most k+1. For s >= 2k+G+2, if s grows by 2, the least alpha
// grows by 1; at this least alpha the bounds for the rows stay the same and K alpha - e s grows by K-2e > 0. That the inequality still holds for some e > k/2 is a statement about these numbers only, not about Theorem 1.6.
// The estimates used are (F5), (F7), (F8), (F9) and ex(C) >= (k+1) min(k,Y)/2. "largest e" is the largest e up to which they are enough.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; ll pos(ll x){return max(0LL,x);} ll ce2(ll x){return x<=0?0:(x+1)/2;}
int main(int c,char**v){ for(int k=atoi(v[1]);k<=atoi(v[2]);k++){ ll K=2*k+1; int emax=0; bool okrange=true;
 for(int e=1;e<=k;e++){ // psi[l] = least value of K alpha + M - e s over all G, s, alpha with M = sum over rows of max(new cells, e+G-alpha)
  vector<ll> psi(2*k+1,LLONG_MAX);
  for(int l=0;l<=2*k;l++) for(int G=0;G<=k;G++) for(int s=0;s<=3*k+G+8;s++){ if(s==0&&G)continue; ll lo=(s>=k+G+2)?e+G+ce2(s-2*k-G-2):0;
    for(ll al=lo;al<=max(lo,(ll)e+G);al+= (s>=k+G+2? 1:max(1,e+G))) { ll M=0; for(int i=0;i<=k;i++){ ll g=(i&&l)?min(2*i,l+1):0; ll t=(s>0&&i>G-s)?pos(e+G-al+ce2(s+i-2*k-1-G)):0; M+=max(g,t);} psi[l]=min(psi[l],K*al+M-e*(ll)s);} }
  bool claim=true; if(2*e<=k) for(int l=0;l<=2*k;l++){ ll S=l?(ll)k*(l+1)-(ll)l*l/4:0; ll b=max(S-e*(ll)(k+1),0LL); if(4*psi[l]<4*b) claim=false; if(l&&l+1<=2*e&&l+1>=e&&4*psi[l]<(ll)(l+1-e)*(l+1-e)) claim=false; }
  if(!claim){printf("CLAIM FAILS k=%d e=%d\n",k,e);}
  // closing: E(C)>=(k+1)min(k,Y)/2
  bool ok=true; ll worst=LLONG_MAX; for(int Y=0;Y<=k;Y++)for(int a=0;a<=2*k;a++)for(int b=a;b<=2*k;b++){ if(!(Y==k||b==2*k||Y+a+b>=K+e))continue; ll x=(ll)(k+1)*Y+2*psi[a]+2*psi[b]-2*e*(ll)k; worst=min(worst,x); if(x<0)ok=false; }
  if(ok&&okrange)emax=e; else okrange=false;
 }
 printf("k=%d largest e for the strip case: %d (k/2=%d)\n",k,emax,k/2);fflush(stdout);} }
