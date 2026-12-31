// random connected covers of an m x n floor (columns 0..m-1, rows 0..n-1) with at most 2 vertical adjacencies at every row cut
// usage: wide_covers k m n seconds seed ; prints covers as "k m n x0 y0 x1 y1 ..."
#include <bits/stdc++.h>
using namespace std; typedef vector<int> vi; int k,m,n; mt19937_64 R; vector<char> in; vi cov,V; int unc,sz; vector<vi> ball;
int id(int x,int y){return x*n+y;}
bool conn(int c){static vi st; vector<char> s(m*n,0); int a=-1; for(int i=0;i<m*n;i++)if(in[i]&&i!=c){a=i;break;} if(a<0)return false; st={a};s[a]=1;int cnt=0; while(!st.empty()){int u=st.back();st.pop_back();cnt++;int x=u/n,y=u%n; int nb[4]={x?u-n:-1,x<m-1?u+n:-1,y?u-1:-1,y<n-1?u+1:-1}; for(int v:nb)if(v>=0&&in[v]&&v!=c&&!s[v]){s[v]=1;st.push_back(v);}} return cnt==sz-1;}
int main(int c,char**v){k=atoi(v[1]);m=atoi(v[2]);n=atoi(v[3]);double T=atof(v[4]);R.seed(atoi(v[5]));int N=m*n; ball.resize(N);
 for(int x=0;x<m;x++)for(int y=0;y<n;y++)for(int a=max(0,x-k);a<=min(m-1,x+k);a++)for(int b=max(0,y-k);b<=min(n-1,y+k);b++)if(abs(a-x)+abs(b-y)<=k)ball[id(x,y)].push_back(id(a,b));
 auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el()<T){ in.assign(N,0);cov.assign(N,0);V.assign(n,0);unc=N;sz=0;
  auto add=[&](int i){in[i]=1;sz++;int y=i%n;if(y<n-1&&in[i+1])V[y]++;if(y&&in[i-1])V[y-1]++;for(int j:ball[i])if(cov[j]++==0)unc--;};
  auto rem=[&](int i){in[i]=0;sz--;int y=i%n;if(y<n-1&&in[i+1])V[y]--;if(y&&in[i-1])V[y-1]--;for(int j:ball[i])if(--cov[j]==0)unc++;};
  auto pen=[&]{int p=0;for(int y=0;y<n-1;y++)p+=max(0,V[y]-2);return p;};
  add(id(m/2,n/2)); double lam=0.5+ (R()%100)/100.0, mu=1.5; int cur=pen(); long steps=60000+R()%200000; double Te=1.2, Tf=0.1+(R()%30)/100.0; vector<char> best; int bs=1e9;
  for(long it=0;it<steps;it++){double tt=Te*pow(Tf/Te,(double)it/steps); int x=R()%m,y=R()%n,i=id(x,y); double u=(R()>>11)*(1.0/9007199254740992.0);
   if(in[i]){ if(sz<2)continue; int d=0;for(int j:ball[i])d+=cov[j]==1; double dE=-1+lam*d; if(!(dE<=1.0||1))continue; rem(i); int p=pen(); dE+=mu*(p-cur); bool ok=(dE<=0||u<exp(-dE/tt)); if(ok){ in[i]=1; sz++; ok=conn(i); in[i]=0; sz--; } if(!ok)add(i); else cur=p; }
   else { bool a=(x&&in[i-n])||(x<m-1&&in[i+n])||(y&&in[i-1])||(y<n-1&&in[i+1]); if(!a)continue; int g=0;for(int j:ball[i])g+=cov[j]==0; add(i); int p=pen(); double dE=1-lam*g+mu*(p-cur); if(dE<=0||u<exp(-dE/tt))cur=p; else rem(i);}
   if(unc==0&&cur==0&&(sz<bs||R()%4000==0)){ if(sz<bs)bs=sz; best=in; if(R()%6==0&&it>steps/2){printf("%d %d %d",k,m,n);for(int j=0;j<N;j++)if(in[j])printf(" %d %d",j/n,j%n);puts("");} } }
  if(!best.empty()){printf("%d %d %d",k,m,n);for(int j=0;j<N;j++)if(best[j])printf(" %d %d",j/n,j%n);puts("");}
 } }
