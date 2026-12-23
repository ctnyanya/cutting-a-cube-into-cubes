// Independent certificate checker. It uses no optimization software, only integer arithmetic.
// Build: g++ -O2 -o check_cert check_cert.cpp    Usage: ./check_cert FILE
// Checks each lemma "a pushed cutting that contains the cubes in F has at least UB cubes" in turn. The last lemma has an empty F.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<int,4> Tile; // s,x,y,z
int n; ll UB;
Tile act(const Tile&t,int g){ static const int P[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  Tile r; r[0]=t[0]; for(int a=0;a<3;a++){int v=t[1+P[g/8][a]]; r[1+a]=(g>>a&1)?n-t[0]-v:v;} return r; }
bool disj(const Tile&a,const Tile&b){ for(int i=1;i<4;i++) if(a[i]+a[0]<=b[i]||b[i]+b[0]<=a[i]) return true; return false; }
bool okpos(const Tile&t){ if(t[0]==1||t[0]==n-1) return true; for(int i=1;i<4;i++) if(t[i]==1||n-t[0]-t[i]==1) return false; return true; }
int main(int c,char**v){ ifstream f(v[1]); int m; f>>n>>UB>>m; vector<int> ps; for(int p=2;p<n;p++){ if(n%p) continue; bool pr=true; for(int q=2;q<p;q++) if(p%q==0) pr=false; if(pr) ps.push_back(p);} 
  ll N=(ll)n*n*n, lim=N-UB+1; vector<Tile> T; for(int s=1;s<n;s++)for(int x=0;x<=n-s;x++)for(int y=0;y<=n-s;y++)for(int z=0;z<=n-s;z++){Tile t={s,x,y,z}; if(okpos(t)) T.push_back(t);} 
  set<vector<Tile>> done; size_t maxF=0; ll excl=0,maxD=0; bool fin=false;
  for(int k=0;k<m;k++){ int nf; f>>nf; vector<Tile> F(nf); for(auto&t:F) f>>t[0]>>t[1]>>t[2]>>t[3]; ll D; f>>D; vector<ll> mu(ps.size()); for(auto&a:mu) f>>a; int nw; f>>nw; vector<ll> P((n+1)*(n+1)*(n+1),0),w(N,0); 
    for(int i=0;i<nw;i++){ll a,b; f>>a>>b; if(a<0||a>=N){puts("bad cell");return 1;} w[a]=b;} if(!f||D<=0){puts("bad format");return 1;}
    maxF=max(maxF,F.size()); maxD=max(maxD,D);
    for(auto&t:F){ if(!okpos(t)||t[0]<1||t[0]>=n){puts("F is not admissible");return 1;} for(int i=1;i<4;i++) if(t[i]<0||t[i]+t[0]>n){puts("F is outside the box");return 1;} }
    for(size_t i=0;i<F.size();i++)for(size_t j=0;j<i;j++) if(!disj(F[i],F[j])){puts("cubes in F overlap");return 1;}
    auto K=[&](const Tile&t,int p){ll s=t[0]; return s*s*s-(s%p?1:0);};
    for(ll a:mu) if(a<0){puts("mu<0");return 1;}
    ll tot=0; for(auto&t:F) tot+=D*((ll)t[0]*t[0]*t[0]-1);
    for(size_t i=0;i<ps.size();i++){ ll b=N-8; for(auto&t:F) b-=K(t,ps[i]); tot+=mu[i]*b; }
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)for(int z=0;z<n;z++){ Tile u={1,x,y,z}; bool in=false; for(auto&t:F) if(!disj(u,t)) in=true; if(!in) tot+=w[(x*n+y)*n+z]; }
    if(!(tot<D*lim)){printf("lemma %d: total weight too large, %lld >= %lld\n",k,tot,D*lim);return 1;}
    auto id=[&](int x,int y,int z){return (x*(n+1)+y)*(n+1)+z;};
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)for(int z=0;z<n;z++) P[id(x+1,y+1,z+1)]=w[(x*n+y)*n+z]+P[id(x,y+1,z+1)]+P[id(x+1,y,z+1)]+P[id(x+1,y+1,z)]-P[id(x,y,z+1)]-P[id(x,y+1,z)]-P[id(x+1,y,z)]+P[id(x,y,z)];
    for(auto&t:T){ bool d=true; for(auto&u:F) if(!disj(t,u)){d=false;break;} if(!d) continue; int s=t[0],x=t[1],y=t[2],z=t[3];
      ll q=P[id(x+s,y+s,z+s)]-P[id(x,y+s,z+s)]-P[id(x+s,y,z+s)]-P[id(x+s,y+s,z)]+P[id(x,y,z+s)]+P[id(x,y+s,z)]+P[id(x+s,y,z)]-P[id(x,y,z)];
      for(size_t i=0;i<ps.size();i++) q+=mu[i]*K(t,ps[i]);
      if(q>=D*((ll)s*s*s-1)) continue;
      // not enough weight: the cube must be excluded by an earlier lemma
      vector<Tile> A=F; A.push_back(t); bool ex=false; int a=A.size();
      for(int g=0;g<48&&!ex;g++){ vector<Tile> B; for(auto&u:A) B.push_back(act(u,g));
        for(int M=1;M<(1<<a)&&!ex;M++){ vector<Tile> C; for(int i=0;i<a;i++) if(M>>i&1) C.push_back(B[i]); sort(C.begin(),C.end()); if(done.count(C)) ex=true; } }
      if(!ex){printf("lemma %d: cube %d@(%d,%d,%d) has too little weight and is not excluded\n",k,s,x,y,z);return 1;} excl++; }
    sort(F.begin(),F.end()); done.insert(F); if(F.empty()) fin=true; }
  if(!fin){puts("the final lemma is missing");return 1;}
  printf("side %2d: OK, at least %lld cubes (lemmas: %d, cubes fixed at once: up to %zu, largest denominator: %lld)\n",n,UB,m,maxF,maxD); }
