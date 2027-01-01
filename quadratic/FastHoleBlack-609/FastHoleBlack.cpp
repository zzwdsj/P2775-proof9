// P2775. See AF_PROOF.md. The entrance below is from U.cpp.
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
namespace holeblack {
using V=vector<int>;
using ll=long long;
constexpr int INF=1000000000, LOW=32, LOOK=6, GAP=4;
constexpr ll SLOPE=1LL<<40;
template<class T> int sz(const T& x){return int(x.size());}
int tri(int x){return x*(x+1)/2;}
struct State{int a,l,b,c; int k()const{return a+l;}};
using List=vector<State>;
struct Stats{
    ll blocks=0,segments=0,items=0,rows=0,virtuals=0,shifts=0,positive=0;
    ll ordinary=0,ignored=0,emitted=0,queries=0,park=0,scheduled=0,peak=0;
};

// Totally monotone row minima, breaking ties to the left.
template<class F>
V minima(int rows,int cols,const F& value){
    V ans(rows),all(cols);
    iota(all.begin(),all.end(),0);
    auto visit=[&](auto&& self,int step,const V& js)->void{
        // Active rows are step-1,2*step-1,...
        int nr=rows/step;
        V st;
        for(int j:js){
            while(!st.empty()){
                int i=step*sz(st)-1;
                if(value(i,st.back())<=value(i,j))break;
                st.pop_back();
            }
            if(sz(st)<nr)st.push_back(j);
        }
        if(nr>1)self(self,2*step,st);
        int p=0;
        for(int i=step-1;i<rows;i+=2*step){
            int end=i+step<rows?ans[i+step]:st.back();
            int w=st[p];
            while(st[p]!=end){
                ++p;
                if(value(i,st[p])<value(i,w))w=st[p];
            }
            ans[i]=w;
        }
    };
    if(rows)visit(visit,1,all);
    return ans;
}

// For each row report the highest priority witness at budgets 0..3.
// Repeated witnesses need only be emitted once.
template<class F,class Priority,class Emit>
void selectRows(int n,int m,const F& cost,Priority priority,bool four,Emit emit){
    if(!n || !m)return;
    if(m<=3 || n<=2){
        for(int i=0;i<n;i++){
            ll lo=LLONG_MAX;
            for(int j=0;j<m;j++)lo=min(lo,cost(i,j));
            int prev=-1;
            for(int d=0;d<(four?GAP:1);d++){
                int w=-1;
                for(int j=0;j<m;j++)if(cost(i,j)<=lo+d && (w<0||priority(j)>priority(w)))w=j;
                if(w!=prev)emit(i,w);
                prev=w;
            }
        }
        return;
    }
    V arg=minima(n,m,cost);
    if(!four){
        for(int i=0;i<n;i++)emit(i,arg[i]);
        return;
    }
    vector<ll> lo(n);
    for(int i=0;i<n;i++)lo[i]=cost(i,arg[i]);
    auto diff=[&](int j,int i){return cost(i,j)-lo[i];};
    V bottom=minima(m,n,diff),groups[GAP];
    for(int j=0;j<m;j++){
        ll h=diff(j,bottom[j]);
        assert(h>=0);
        if(h<GAP)groups[h].push_back(j);
    }
    V prev(n,-1),win(n),q(m),right(m);
    for(int d=0;d<GAP;d++){
        fill(win.begin(),win.end(),-1);
        for(int h=0;h<=d;h++)if(!groups[h].empty()){
            int l=0,r=-1,head=0,tail=0,at=0;
            auto paint=[&](int end){
                for(;at<end;at++){
                    while(head<tail && right[q[head]]<at)head++;
                    if(head<tail && (win[at]<0 || priority(q[head])>priority(win[at])))win[at]=q[head];
                }
            };
            for(int j:groups[h]){
                while(l<n && diff(j,l)>d)++l;
                assert(l<n);
                paint(l);
                r=max(r,l);
                while(r+1<n && diff(j,r+1)<=d)++r;
                right[j]=r;
                while(head<tail && priority(q[tail-1])<=priority(j))tail--;
                q[tail++]=j;
            }
            paint(n);
        }
        for(int i=0;i<n;i++){
            assert(win[i]>=0);
            if(win[i]!=prev[i])emit(i,win[i]);
        }
        prev.swap(win);
    }
}

V merged(const V& a,const V& b){
    V z(sz(a)+sz(b));
    merge(a.begin(),a.end(),b.begin(),b.end(),z.begin());
    return z;
}
ll price(const V& prefix,int t){
    int r=clamp(t,0,sz(prefix)-1);
    return prefix[r]+SLOPE*abs(t-r);
}
struct Split{ll cost;int back;};
struct Row{
    int d=0,H=0,F=0;
    V G{0},W{0},U{0},cnt{0};
    // The two input lists use global positions and are already sorted.
    void build(const V& past,const V& next,int origin){
        int p=0,q=0;
        while(p<sz(past)||q<sz(next)){
            int x;
            if(q==sz(next)||(p<sz(past)&&past[p]<=next[q])){
                x=past[p++]-origin;G.push_back(G.back()+x);
            }else{
                x=next[q++]-origin;W.push_back(W.back()+x);
            }
            U.push_back(U.back()+x);cnt.push_back(q);
        }
    }
    // s = entry debt - mandatory centres - LOW.
    Split project(int s,int v)const{
        int r=cnt[clamp(s,0,sz(cnt)-1)];
        if(r>=v)return {price(G,s-v),0};
        return {price(U,s)-W[v],v-r};
    }
    // Only the realised prefix is charged, with its actual debt.
    bool recover(State in,int u,int back,State& out)const{
        int b=u-back,m=in.b-H-b;
        if(m<0 || m>=sz(G))return false;
        out={in.a,in.l,b,in.c+d*(in.k()+b)+F+G[m]};
        return true;
    }
};

struct Parking{
    int k;
    vector<V> seq;
    V need,last;
    // cuts[0]=0. Each gap is strictly smaller than k-3.
    Parking(int k,const V& cuts):k(k),seq(k),need(sz(cuts)),last(cuts.back()){
        int D=cuts.back(),i=0;
        for(int u=0;u<D;u++){
            if(cuts[i+1]==u)++i;
            last[u]=cuts[i];
        }
        for(int a=2;a<k;a++){
            int u=a-2;
            for(;;){
                int p=last[min(D-1,u)];
                seq[a].push_back(p);
                if(p==last.back())break;
                u=p+k-3;
            }
        }
        int q=0,reach=k-1;
        for(int i=1;i<sz(cuts);i++){
            while(reach<cuts[i])reach=seq[k-1][q++]+k-1;
            need[i]=q;
        }
    }
    template<class Emit>
    void options(int i,int d,int a,Emit emit)const{
        int end=last[d-1];
        for(int r=need[i];r<=need[i]+3;r++){
            if(r>sz(seq[a]) || (r>1 && seq[a][r-2]>=end))break;
            int avail=r?k-1-d+min(end,seq[a][r-1]):a-d;
            if(avail>=0)emit(avail,4*r);
        }
    }
};

// Quadratic entrance, U.cpp.
vector<V> g;
V p,h; int s,t;

void root(int u,int f) {
  p[u]=f;
  if (f>=0) g[u].erase(find(g[u].begin(),g[u].end(),f));
  for (int v:g[u]) root(v,u);
}

// Counting sort. Use only the occupied range, including negative depths.
void order(V &a) {
  if (a.size()<2) return;
  auto [lo,hi]=minmax_element(a.begin(),a.end());
  int base=*lo;
  V count(*hi-base+1);
  for (int x:a) count[x-base]++;
  int j=0;
  for (int i=0;i<count.size();i++)
    while (count[i]--) a[j++]=base+i;
}

void visit(int u,int d,V &a) {
  a.push_back(h[u] ? -d : d);
  for (int v:g[u]) visit(v,d+1,a);
}

V side(int u,int skip=-1) {
  V a;
  for (int v:g[u]) if (v!=skip) visit(v,1,a);
  order(a);
  return a;
}

int freeIn(const V &a) {
  int i=0;
  while (i<int(a.size()) && a[i]<0) ++i;
  return i;
}

V take(V a,int m,int d,int &cost) {
  for (int i=0;i<a.size();i++) {
    if ((i<m)!=(a[i]<0)) cost+=abs(a[i]);
    a[i]=d+abs(a[i]);
  }
  a.resize(m);
  order(a);
  return a;
}

V prices(V a,int base=0) {
  order(a);
  V sum{base};
  for (int x:a) sum.push_back(sum.back()+x);
  return sum;
}

// Rows indexed by locked count, then available count, then debt.
// Columns 3..5 hold T until the descending pass.
using Cell=array<int,6>;
vector<vector<Cell>> E;
void relax(int &x,int y) { x=min(x,y); }


void enter(int u,int d,int walls,int chain,V other) {
  int unused=0;
  V fixed=take(other,freeIn(other),0,unused);
  for (int y:g[u]) {
    V arm=side(y),peer=side(u,y);
    int start=freeIn(arm)+h[y], H=start+freeIn(peer)-walls;
    int L=max(1,H-int(peer.size())), R=min(H,int(arm.size())+1);
    if (!d && p[s]==t) L=max(L,start), R=min(R,start);
    vector<V> A(arm.size()+2), Y(A.size());
    for (int m=L;m<=R;m++) {
      bool probe=!d && m!=start;
      int c=chain+2*(d+1+probe)+abs(m-start);
      V pool[]={{},take(peer,H-m,d,c),fixed,take(arm,m-1,d+1,c)};
      pool[3].insert(pool[3].begin(),d+1);
      int U[]={0,1-d,d+3,5-d,d+3}, S[]={0,3,1,3,3};
      for (int r=0;r<=4;r++)
        for (int z=0;z<=(other.empty()?0:4);z++) {
          if ((r==3 && !d) || (z==3 && !r)) continue;
          int fee=c+U[r]+S[z];
          V a;
          bool ok=true;
          for (int j=1;j<=3;j++) {
            int need=(r==j)+(z==j);
            for (int x:pool[j])
              if (need) { fee+=x; need--; }
              else if (j!=3 || r || z) a.push_back(x);
            if (need) ok=false;
          }
          if (!ok) continue;
          int len=d+1+(r!=0);
          if (z) {
            for (int k=1;k<len;k++) a.push_back(k);
            len=2;
          }
          int b=(r==4)+(z==4), q=probe && !b && !h[p[s]];
          V pre=prices(a,fee);
          for (int i=0;i<pre.size();i++)
            relax(E[len][i+q][3+b+q],pre[i]+i+b);
          if (!r && !z) {
            A[m]=move(pre);
            Y[m]=prices(pool[3]);
          }
        }
    }

    // A[m][i]+Y[m][v] includes preparation and the constant probe fee.
    while (L<=R) {
      int end=d ? R : min(R,L<start ? start-1 : L==start ? start : R);
      int q=!d && L!=start && !h[p[s]];
      for (int v=1;v<=end;v++) {
        int lo=max(L,v),m=end;
        for (int i=0;i<A[lo].size();i++) {
          auto f=[&](int x) { return A[x][i]+Y[x][v]; };
          while (m>lo && (i>=A[m].size() || f(m-1)<=f(m))) m--;
          relax(E[d+1+v][i+q][q],tri(d+1)+i+v+f(m));
        }
      }
      L=end+1;
    }
  }
}

void entries() {
  V rear{0};
  for (int x:side(s)) if (x<0) rear.push_back(-x);
  int n=rear.size()+3;
  E.resize(n);
  Cell empty;
  empty.fill(INF);
  for (int j=0;j<n;j++) E[j].assign(n-j,empty);
  V sum=prices(rear);
  for (int j=0;j<sum.size();j++) E[j][0][0]=sum[j]+j;
  if (g[s].size()>1) enter(s,0,0,0,{});
  for (int v:g[s]) {
    int u=v,d=1,b=0,c=0;
    while (g[u].size()==1) {
      b+=!h[u];
      c+=b;
      d++;
      u=g[u][0];
    }
    if (g[u].size()) enter(u,d,b+!h[u],c,side(s,v));
  }
  for (int a=0;a<n;a++)
    for (int b=0;b<=2;b++) {
      int best=INF;
      for (int j=n-1-a;j>=0;j--) {
        relax(best,E[j][a][3+b]);
        relax(E[j][a][b],best+tri(j));
      }
    }
}

// Budget-truncated exact entrance.  Signed pools are selected before taking
// their cheapest M+2 absolute depths.  The prep bill includes all omitted
// initial holes and all newly selected black vertices; not just retained top.
// Static labelled depth columns. All queried complement rank windows are
// prepared offline once per excluded arm; no order-statistics tree.
struct Column{
    V val{0},tag{-2};vector<V> at;vector<ll> sum{0};
    Column(const vector<V>& f,bool hole):at(f.size()){
        int mx=0,count=0;
        for(auto&a:f)for(int x:a)if((x<0)==hole)mx=max(mx,abs(x)),count++;
        V ptr(mx+2);
        for(auto&a:f)for(int x:a)if((x<0)==hole)ptr[abs(x)+1]++;
        partial_sum(ptr.begin(),ptr.end(),ptr.begin());
        val.resize(count+1);tag.resize(count+1);sum.resize(count+1);
        for(int i=0;i<sz(f);i++)for(int x:f[i])if((x<0)==hole){
            int d=abs(x),j=++ptr[d];val[j]=d;tag[j]=i;
        }
        for(int j=1;j<=count;j++)at[tag[j]].push_back(j),sum[j]=sum[j-1]+val[j];
    }
    int size(int skip)const{return sz(val)-1-(skip<0?0:sz(at[skip]));}
};
struct RankWindow{
    int lo=0;vector<ll> f;
    RankWindow()=default;
    RankWindow(const Column&C,int skip,int L,int R):lo(L){
        assert(0<=L&&L<=R&&R<=C.size(skip));
        int j=L,r=L;ll s=C.sum[j];
        if(skip>=0)for(int p:C.at[skip]){if(p>j)break;r--;s-=C.val[p];}
        if(r==L)f.push_back(s);
        while(r<R){
            ++j;assert(j<sz(C.val));
            if(C.tag[j]==skip)continue;
            ++r;s+=C.val[j];if(r>=L)f.push_back(s);
        }
        assert(sz(f)==R-L+1);
    }
    ll prefix(int k)const{assert(k>=lo&&k-lo<sz(f));return f[k-lo];}
    int item(int k)const{return int(prefix(k)-prefix(k-1));}
};
struct PoolColumns{
    Column H,W;
    explicit PoolColumns(const vector<V>&f):H(f,true),W(f,false){}
};
struct ExcludedPool{
    int nh,nw,cap;
    RankWindow H,W,Wtop;
    ExcludedPool(const PoolColumns&C,int skip,int mlo,int mhi,int cap):
      nh(C.H.size(skip)),nw(C.W.size(skip)),cap(cap){
        assert(0<=mlo&&mlo<=mhi&&mhi<=nh+nw);
        int lo=max(0,nh-mhi),hi=max(0,nh-mlo),bl=max(0,mlo-nh),br=max(0,mhi-nh);
        H=RankWindow(C.H,skip,lo,min(nh,hi+cap));
        W=RankWindow(C.W,skip,bl,br);
        Wtop=RankWindow(C.W,skip,0,min(cap,br));
    }
    int free()const{return nh;}
    int size()const{return nh+nw;}
    V takeTop(int m,int shift,int lim,int&bill)const{
        assert(lim<=cap&&0<=m&&m<=size());
        int a=min(m,nh),b=max(0,m-nh),skip=nh-a;
        ll p=H.prefix(skip)+W.prefix(b);assert(p<INF);bill+=p;
        V x,y;for(int j=1;j<=min(a,lim);j++)x.push_back(H.item(skip+j)+shift);
        for(int j=1;j<=min(b,lim);j++)y.push_back(Wtop.item(j)+shift);
        V out=merged(x,y);if(sz(out)>lim)out.resize(lim);return out;
    }
};
struct StaticPool{
    V H,W,SH{0},SW{0};
    explicit StaticPool(const V& a){for(int x:a)(x<0?H:W).push_back(abs(x));order(H);order(W);for(int x:H)SH.push_back(SH.back()+x);for(int x:W)SW.push_back(SW.back()+x);}
    int free()const{return sz(H);}
    int size()const{return sz(H)+sz(W);}
    V takeTop(int m,int shift,int cap,int&bill)const{
        assert(m>=0&&m<=size());int a=min(m,sz(H)),b=max(0,m-sz(H));bill+=SH[sz(H)-a]+SW[b];
        V x,y;for(int i=0;i<min(a,cap);i++)x.push_back(H[sz(H)-a+i]+shift);
        for(int i=0;i<min(b,cap);i++)y.push_back(W[i]+shift);
        V out=merged(x,y);if(sz(out)>cap)out.resize(cap);return out;
    }
};
// Get exact subtree lists of all child arms once. Their total size is the
// original side subtree size; depths measured from current u.
vector<V> arms(int u){
    vector<V> f;for(int y:g[u]){V a;visit(y,1,a);f.push_back(move(a));}return f;
}
int maxDepth(const vector<V>& f){int d=1;for(auto&a:f)for(int x:a)d=max(d,abs(x));return d;}
V shortPrices(V a,int base,int cap){
    assert(is_sorted(a.begin(),a.end()));if(sz(a)>cap)a.resize(cap);
    V r{base};for(int x:a)r.push_back(r.back()+x);return r;
}
void enterBound(int u,int d,int walls,int chain,const V&fixed,bool hasOther,int lim){
    int cap=lim+2;
    auto f=arms(u); PoolColumns columns(f);
    for(int yi=0;yi<sz(f);yi++){
        int y=g[u][yi];auto&full=f[yi];
        V inner;for(int x:full)if(abs(x)>1)inner.push_back(x+(x<0?1:-1));
        // unique child y has depth1, all strict descendants have >=2.
        StaticPool arm(inner);
        int nh=columns.H.size(yi),nw=columns.W.size(yi);
        int start=arm.free()+h[y],H=start+nh-walls;
        int L=max(1,H-nh-nw),R=min(H,arm.size()+1);
        if(!d&&p[s]==t)L=max(L,start),R=min(R,start);
        if(L>R)continue;
        ExcludedPool peer(columns,yi,H-R,H-L,cap);
        vector<V>A(arm.size()+2),Y(A.size());
        for(int m=L;m<=R;m++){
            bool probe=!d&&m!=start;int c=chain+2*(d+1+probe)+abs(m-start);
            V pool[4];pool[1]=peer.takeTop(H-m,d,cap,c);pool[2]=fixed;pool[3]=arm.takeTop(m-1,d+1,cap,c);pool[3].insert(pool[3].begin(),d+1);
            int U[]={0,1-d,d+3,5-d,d+3},S[]={0,3,1,3,3};
            for(int r=0;r<=4;r++)for(int z=0;z<=(hasOther?4:0);z++){
                if((r==3&&!d)||(z==3&&!r))continue;
                int fee=c+U[r]+S[z];V a;bool ok=true;
                for(int j=1;j<=3;j++){
                    int need=(r==j)+(z==j);
                    if(need>sz(pool[j])){ok=false;break;}
                    for(int q=0;q<need;q++)fee+=pool[j][q];
                    if(j!=3||r||z){V x(pool[j].begin()+need,pool[j].end());a=merged(a,x);}
                }
                if(!ok)continue;
                int len=d+1+(r!=0);
                if(z){V x;for(int k=1;k<len&&k<=cap;k++)x.push_back(k);a=merged(a,x);len=2;}
                int b=(r==4)+(z==4),q=probe&&!b&&!h[p[s]];
                V pre=shortPrices(move(a),fee,lim);
                for(int i=0;i<sz(pre)&&i+q<=lim;i++){
                    // T entries permit fewer locked releases, so clipping the
                    // maximum lock count must preserve this entire downward range.
                    int j=min(len,lim-i-q);
                    relax(E[j][i+q][3+b+q],pre[i]+i+b);
                }
                if(!r&&!z){A[m]=move(pre);Y[m]=shortPrices(pool[3],0,lim);}
            }
        }
        while(L<=R){
            int end=d?R:min(R,L<start?start-1:L==start?start:R);
            int q=!d&&L!=start&&!h[p[s]];
            for(int v=1;v<=min(end,lim-d-1);v++){
                int lo=max(L,v),m=end;
                for(int i=0;i<sz(A[lo])&&d+1+v+i+q<=lim;i++){
                    auto func=[&](int x){return A[x][i]+Y[x][v];};
                    while(m>lo&&(i>=sz(A[m])||func(m-1)<=func(m)))m--;
                    relax(E[d+1+v][i+q][q],tri(d+1)+i+v+func(m));
                }
            }
            L=end+1;
        }
    }
}
void entriesBound(int M){
    auto f=arms(s);PoolColumns columns(f);int nh=columns.H.size(-1);
    int lim=min(M,nh+3),cap=lim+2;
    ExcludedPool all(columns,-1,nh,nh,cap);E.assign(lim+1,{});Cell empty;empty.fill(INF);
    for(int l=0;l<=lim;l++)E[l].assign(lim-l+1,empty);
    // The old rear includes one synthetic zero-price locked release.
    int unused=0;auto rear=all.takeTop(all.free(),0,lim,unused);rear.insert(rear.begin(),0);
    V sum=shortPrices(move(rear),0,lim);
    for(int j=0;j<sz(sum)&&j<=lim;j++)E[j][0][0]=sum[j]+j;
    if(sz(g[s])>1)enterBound(s,0,0,0,{},false,lim);
    for(int i=0;i<sz(g[s]);i++){
        int v=g[s][i],u=v,d=1,b=0,c=0;
        while(sz(g[u])==1)b+=!h[u],c+=b,d++,u=g[u][0];
        if(!g[u].empty()){
            int nh=columns.H.size(i);ExcludedPool other(columns,i,nh,nh,cap);
            int dummy=0;V fixed=other.takeTop(nh,0,cap,dummy);
            assert(!dummy);enterBound(u,d,b+!h[u],c,fixed,other.size()>0,lim);
        }
    }
    for(int a=0;a<=lim;a++)for(int b=0;b<=2;b++){
        int best=INF;for(int j=lim-a;j>=0;j--){relax(best,E[j][a][3+b]);relax(E[j][a][b],best+tri(j));}
    }
}

struct Board {int n,s,t;V h;vector<V> g;};
Board readBoard(istream& in){
    Board r{};
    in>>r.n>>r.s>>r.t;
    r.h.resize(r.n);r.g.resize(r.n);
    for(int i=0,m;i<r.n;i++){
        in>>r.h[i]>>m;r.g[i].resize(m);
        for(int& v:r.g[i])in>>v;
    }
    return r;
}


int category(int a,int l){return a<=1?a:l<=2?2+l:5;}

// Sparse rows in a direct-address directory. Clear only touched cells.
struct Directory{
    int stride,M,U;
    V id;
    vector<array<int,9>> slots;
    List data;
    Directory(int m,int u):stride(m+3),M(m),U(u),id(size_t(stride)*stride){}
    void add(State v){
        int k=v.k(),b=v.b;
        if(k>M||b>M||v.c>U)return;
        assert(v.a>=0 && v.l>=0 && k<stride && b>=0 && b<stride && v.c>=0 && v.c<INF);
        int& r=id[size_t(k)*stride+b];
        if(!r){slots.push_back({});r=sz(slots);}
        int q=category(v.a,v.l);
        if(q==5)q+=v.c%4;
        int& z=slots[r-1][q];
        if(!z){data.push_back(v);z=sz(data);return;}
        auto& old=data[z-1];
        if(v.c<old.c||(v.c==old.c&&v.a>old.a))old=v;
    }
    List take(){
        for(auto v:data)id[size_t(v.k())*stride+v.b]=0;
        slots.clear();
        List res;res.swap(data);return res;
    }
};

struct Curve{int group,shift,base,priority;};
using Curves=vector<Curve>;
template<class Key>
void radix(Curves& f,Curves& tmp,Key key){
    int lo=key(f[0]),hi=lo;
    for(auto& x:f){lo=min(lo,key(x));hi=max(hi,key(x));}
    V ptr(hi-lo+1);
    for(auto& x:f)++ptr[key(x)-lo];
    int n=0;
    for(int& p:ptr){int w=p;p=n;n+=w;}
    for(auto& x:f)tmp[ptr[key(x)-lo]++]=x;
    f.swap(tmp);
}
struct Heights{
    V sum,upto;
    Heights(const V& a):sum(sz(a)),upto(sz(a)){
        for(int i=1;i<sz(a);i++)sum[i]=sum[i-1]+a[i];
        for(int x=0,j=0;x<sz(a);x++){
            while(j+1<sz(a)&&a[j+1]<=x)j++;
            upto[x]=j;
        }
    }
    int area(int l,int r,int x)const{
        if(l>r)return 0;
        int m=clamp(x<0?0:upto[min(x,sz(upto)-1)],l-1,r);
        return (m-l+1)*x-sum[m]+sum[l-1]+sum[r]-sum[m]-(r-m)*x;
    }
};
struct Unit{
    int pos=0,w=0,T=0,H=0,F=0;
    V side,window;
};
struct Block{int lo,hi,end;};
struct Solver{
    int n,D,count,M,U;
    V line,tasks,holes,scale;
    vector<V> depth,ends;
    vector<Unit> units;
    vector<vector<Block>> plan;
    vector<List> inbox;
    Directory dir;
    Stats st;
    int direct=7;
    bool prune=true;

    static int cap(const Board&a){
      V par(a.n,-2),q{a.s};par[a.s]=-1;
      for(int j=0;j<sz(q);j++){int u=q[j];for(int v:a.g[u])if(par[v]==-2)par[v]=u,q.push_back(v);}
      int B=0;for(int v=a.t;v!=a.s;v=par[v])B+=!a.h[v];
      int H=0;for(int i=0;i<a.n;i++)if(i!=a.s)H+=a.h[i];bool leaf=a.g[a.s].size()<=1;return min({a.n,2*B+(leaf?0:4),H+(leaf?1:3)});
    }
    explicit Solver(const Board& a):n(a.n),M(cap(a)),U(INF-1),dir(M,U){
        s=a.s;t=a.t;g=a.g;h=a.h;p.resize(n);
        root(t,-1);
        for(int u=s;u!=-1;u=p[u])line.push_back(u);
        D=sz(line)-1;
        tasks.resize(D+2);holes.resize(D+2);depth.resize(D+1);
        for(int i=1;i<=D;i++){
            int u=line[i];
            if(i<D && sz(g[u])>=2)units.push_back({i});
            V v;
            for(int x:side(u,line[i-1]))if(x<0)v.push_back(-x);
            depth[i]=prices(move(v));
        }
        count=sz(units);
        units.push_back({D});
        for(int i=D;i>0;i--){
            tasks[i]=tasks[i+1]+1+(i<D && sz(g[line[i]])>=2);
            holes[i]=holes[i+1]+white(i)+sz(depth[i])-1;
        }
        for(int i=1;i<=D;i++){tasks[i]=min(tasks[i],M);holes[i]=min(holes[i],M);}
        for(int i=0;i<count;i++){
            auto& a=units[i];
            int u=a.pos,e=units[i+1].pos;
            for(int m=1;m<sz(depth[u]);m++)a.side.push_back(u+depth[u][m]-depth[u][m-1]);
            a.w=e-u+sz(a.side);
            V centres;
            for(int j=u;j<e;j++)if(white(j)){
                a.H++;a.F+=j;centres.push_back(j);
            }
            V both=merged(centres,a.side);
            for(int j=max(0,i-LOOK+1);j<=i;j++)units[j].window=merged(units[j].window,both);
            int sum=1;
            for(int j=max(0,i-8);j<=i;j++)sum+=units[j].w;
            a.T=i<8?n:8*sum;
        }
    }
    int white(int i)const{return h[line[i]];}
    List entrance(){
        if(g[s].empty()){List f{{0,0,0,0}};if(M>=1&&U>=1&&tasks[1]>=1)f.push_back({0,1,0,1});return f;}
        entriesBound(min(M,tasks[1]));
        List f;
        for(int l=0;l<sz(E)&&l<=tasks[1];l++)for(int a=0;a<sz(E[l])&&a+l<=tasks[1];a++)for(int b=0;b<=min(2,holes[1]);b++)
            if(E[l][a][b]<=U&&E[l][a][b]<INF)f.push_back({a,l,b,E[l][a][b]});
        E.clear();return f;
    }
    void store(int end,State v){
        if(v.k()<=tasks[end] && v.b<=holes[end])dir.add(v);
    }
    // Common convex kernels. key = 9*fixed coordinate + category.
    enum Mode{Debt,Surplus,Release};
    void batch(Curves& f,const V& prefix,Mode mode,int end){
        if(f.empty())return;
        Curves tmp(sz(f));
        radix(f,tmp,[](const Curve& x){return x.shift;});
        radix(f,tmp,[](const Curve& x){return x.group;});
        int B=sz(prefix)-1;
        for(int l=0,r;l<sz(f);l=r){
            r=l+1;
            while(r<sz(f)&&f[l].group==f[r].group)r++;
            int fixed=f[l].group/9,tag=f[l].group%9;
            int A=mode==Release?max(0,tag-5):1;
            int low=mode==Debt?-holes[end]:mode==Surplus?fixed+2:0;
            int high=mode==Debt?0:tasks[end];
            int L=max(low,f[l].shift+A),R=min(high,f[r-1].shift+B);
            if(L>R)continue;
            st.queries+=R-L+1;
            auto value=[&](int i,int j)->ll{
                auto v=f[l+j];
                int m=L+i-v.shift,z=clamp(m,A,B);
                return v.base+prefix[z]+SLOPE*abs(z-m);
            };
            auto send=[&](int i,int j){
                auto v=f[l+j];
                int x=L+i,m=x-v.shift;
                if(m<A||m>B)return;
                int c=v.base+prefix[m],a=v.priority;
                if(mode==Debt)dir.add({a,fixed-a,-x,c+fixed-x});
                if(mode==Surplus)dir.add({x+a,-a,0,c+x});
                if(mode==Release)dir.add({a,x-a,fixed,c});
            };
            selectRows(R-L+1,r-l,value,[&](int j){return f[l+j].priority;},tag>=5,send);
        }
    }
    List station(const List& f,int i){
        int h0=white(i),end=i+1;
        const auto& pref=depth[i];
        int J=sz(pref)-1;
        Curves debt,extra;
        for(auto in:f)for(int z=0;z<=1;z++){
            int a=in.a,l=in.l,b=in.b,c=in.c;
            int N=1+z;
            for(int y=0;y<=N;y++){
                int L=(1-z)*l+y,fee=c+3*z+(y==2);
                auto exact=[&](int m){
                    if(m<0 || m>J)return;
                    int x=min(a,N-(z && m && h0+m>b));
                    int B=b+N-x-h0-m,A=a-x+z*l+max(0,-B);
                    B=max(B,0);
                    store(end,{A,L,B,fee+pref[m]-2*(z&&m&&x<2)+A+L+B});
                };
                exact(0);
                if(J<=direct){
                    for(int m=1;m<=J;m++)exact(m);
                    continue;
                }
                int x=min(a,N),A=a-x+z*l,K=A+L,R=b+N-x-h0;
                if(R>=1&&R-J<=holes[end]&&K<=tasks[end])
                    debt.push_back({9*K+category(A,L),-R,fee-2*(z&&x<2),A});
                if(z&&a>=2){
                    ++K;++R;x=1;
                    if(R>=1)exact(R);
                }
                if(R>=0)exact(R+1);
                if(R+2<=J && K+2<=tasks[end])
                    extra.push_back({9*K+min(5,2+L),K-R,fee-2*(z&&x<2),-L});
            }
        }
        batch(debt,pref,Debt,end);
        batch(extra,pref,Surplus,end);
        return dir.take();
    }
    List chain(const List& f,int start,int end){
        int r=end-start;
        V H(r+1),black(r+1),cost(r+1);
        for(int j=1;j<=r;j++){
            H[j]=H[j-1]+white(start+j-1);
            black[j]=j-H[j];cost[j]=tri(j);
        }
        Heights wh(H),bl(black);
        Curves choices;
        for(auto [a,l,b,c]:f){
            int d=min(r,a),B=b+r-d-H[r];
            c+=r*l+d*a-tri(d)+wh.area(1,d,b)+bl.area(d+1,r,a-b);
            a=a-d+max(0,-B);b=max(0,B);
            if(b>holes[end]||a+l>tasks[end])continue;
            int first=r<=direct?r+1:a<2?0:max(0,3-l);
            for(int y=0;y<first&&y<=r&&a+l+y<=tasks[end];y++)dir.add({a,l+y,b,c+cost[y]});
            if(first<=r&&a+l+first<=tasks[end])
                choices.push_back({9*b+(a<2?a:5+first),a+l,c,a});
        }
        batch(choices,cost,Release,end);
        return dir.take();
    }
    List ordinary(const List& f,int i){
        st.ordinary+=sz(f);
        int p=units[i].pos,e=units[i+1].pos;
        List v=station(f,p);
        if(p+1<e)v=chain(v,p+1,e);
        return v;
    }
    int finish(const List& f)const{
        int best=INF;
        for(auto [a,l,b,c]:f)if(l==0&&a<=1){
            int m=b+1-a-white(D);
            if(m>=0&&m<sz(depth[D]))best=min(best,c+depth[D][m]);
        }
        return best==INF||best>U?-1:best+D;
    }

    // Shared boundaries. A natural cut is paid for by the weight of a
    // nine-unit neighbourhood. Artificial cuts have budget ceil(sqrt(n*K)).
    void schedule(){
        plan.resize(count);
        scale.resize(M+1);
        for(int K=1;K<=M;){
            int next=K==1?3:2*K,B=1,hi=min(M,next-1);
            while(ll(B)*B<ll(M)*K)B++;
            for(int k=K;k<=hi;k++)scale[k]=sz(ends);
            ends.emplace_back(count);
            int start=0,weight=0;
            auto cut=[&](int e){
                if(start==e)return;
                ends.back()[start]=e;
                plan[start].push_back({K,hi,e});
                st.scheduled+=hi-K+1;
                weight=0;start=e;
            };
            for(int i=0;i<count;i++){
                auto& a=units[i];
                if(a.T+3*a.w>=K){
                    cut(i);cut(i+1);
                }else{
                    if(weight+a.w>B)cut(i);
                    weight+=a.w;
                }
            }
            cut(count);K=next;
        }
    }
    void trim(List& f){
        if(!prune || f.empty())return;
        vector<pair<int,int>> best(2*M+1,{INF,INF});
        for(auto v:f)if(v.l==0){
            auto& z=best[M+v.k()-v.b];
            z=min(z,{v.c,v.b});
        }
        int at=0;
        for(auto v:f){
            auto x=best[M+v.k()-v.b];
            if(x.first>=v.c || x.second>v.b)f[at++]=v;
        }
        f.resize(at);
    }
    vector<Row> makeRows(int l,int r){
        vector<Row> rows(r-l+1);
        int H=0,F=0,origin=units[l].pos;
        V side;
        for(int i=l;i<=r;i++){
            auto& a=units[i];
            auto& z=rows[i-l];
            z.d=a.pos-origin;z.H=H;z.F=F;
            z.build(side,i==r?units[count].window:a.window,origin);
            st.items+=sz(z.U);
            if(i<r){
                side=merged(side,a.side);
                H+=a.H;F+=a.F-origin*a.H;
            }
        }
        ++st.blocks;
        return rows;
    }
    struct Request{int i,u;};
    void segment(int l,const vector<Row>& rows,int k,const List& input){
        int R=sz(rows)-1;
        ++st.segments;
        V cuts;
        for(auto& row:rows)cuts.push_back(row.d);
        Parking park(k,cuts);
        V pos(M+1);
        for(auto v:input)pos[v.b]++;
        partial_sum(pos.begin(),pos.end(),pos.begin());
        List f(sz(input));
        for(auto v:input)f[--pos[v.b]]=v;
        int m=sz(f);
        auto batchRows=[&](const vector<Request>& ask,bool project){
            if(ask.empty())return;
            st.rows+=sz(ask);
            if(project)st.virtuals+=sz(ask);
            auto value=[&](int q,int j)->ll{
                auto [i,u]=ask[q];
                auto& row=rows[i];
                int t=f[j].b-row.H;
                return f[j].c+(project?row.project(t-LOW,u-LOW).cost:price(row.G,t-u));
            };
            auto send=[&](int q,int j){
                int i=ask[q].i,u=ask[q].u;
                auto& row=rows[i];
                int back=project?row.project(f[j].b-row.H-LOW,u-LOW).back:0;
                State v;
                if(!row.recover(f[j],u,back,v))return;
                int p=units[l+i].pos;
                if(v.b>holes[p] || k>tasks[p])return;
                st.shifts+=back>0;
                st.positive+=project;
                park.options(i,row.d,v.a,[&](int a,int fee){
                    ++st.park;
                    if(v.b<=M&&k<=M&&v.c+fee<=U){inbox[l+i].push_back({a,k-a,v.b,v.c+fee});
                    ++st.emitted;}
                });
            };
            selectRows(sz(ask),m,value,[&](int j){return f[j].a;},true,send);
        };
        vector<Request> ask;
        // Exact prices at the right boundary, in increasing debt order.
        int top=min(holes[units[l+R].pos],f.back().b-rows[R].H);
        for(int u=1;u<=top;u++)ask.push_back({R,u});
        batchRows(ask,false);
        // At an interior cut only low positive debt is needed exactly.
        for(int u=1;u<=LOW;u++){
            ask.clear();
            for(int i=1;i<R;i++){
                int t=rows[i].H+u;
                if(t<=f.back().b&&t+sz(rows[i].G)>f.front().b)ask.push_back({i,u});
            }
            batchRows(ask,false);
        }
        // The queries at i lie between anchors i and i+LOOK. Colour by
        // i modulo LOOK, then each concatenation is a single Monge matrix.
        for(int mod=1;mod<=LOOK;mod++){
            ask.clear();
            for(int i=mod;i<R;i+=LOOK){
                int t=rows[i].H+LOW;
                int first=max(1,f.front().b-t-sz(rows[i].G)+1);
                int last=min(sz(rows[i].W)-1,f.back().b-t);
                for(int v=first;v<=last;v++)ask.push_back({i,LOW+v});
            }
            batchRows(ask,true);
        }
    }
    void propagate(int i,const vector<List>& input){
        for(auto block:plan[i]){
            int end=block.end;
            if(end==i+1)continue;
            vector<Row> rows;
            for(int k=block.lo;k<=block.hi;k++)if(!input[k].empty()){
                if(rows.empty())rows=makeRows(i,end);
                segment(i,rows,k,input[k]);
            }
        }
    }
    int run(){
        if(!D)return 0;
        List f=entrance();
        if(units.front().pos>1)f=chain(f,1,units.front().pos);
        if(!count)return finish(f);
        schedule();
        inbox.resize(count+1);
        for(int i=0;i<count;i++){
            if(i){
                for(auto v:inbox[i])dir.add(v);
                List().swap(inbox[i]);
                for(auto v:f)dir.add(v);
                f=dir.take();
                trim(f);
            }
            st.peak=max(st.peak,ll(sz(f)));
            vector<List> input(M+1);
            int keep=0;
            for(auto v:f){
                int k=v.k();
                bool small=k<=units[i].T;
                int end=small?0:ends[scale[k]][i];
                if(end>i+1 && v.b>LOW && v.a>=2 && v.l>0)input[k].push_back(v);
                // Short continuations share an explicit band, without an age.
                if(small || end || v.b<=LOW+sz(units[i].window))f[keep++]=v;
                else ++st.ignored;
            }
            f.resize(keep);
            propagate(i,input);
            f=ordinary(f,i);
        }
        for(auto v:inbox[count])f.push_back(v);
        return finish(f);
    }
};
} // namespace holeblack
#ifndef STATICBLACK_TEST
int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    holeblack::Board a=holeblack::readBoard(cin);
    holeblack::Solver solver(a);int answer=solver.run();
    cerr<<"M="<<solver.M<<" ordinary="<<solver.st.ordinary<<" query="<<solver.st.queries<<" segments="<<solver.st.segments<<" scheduled="<<solver.st.scheduled<<" rows="<<solver.st.rows<<" items="<<solver.st.items<<" peak="<<solver.st.peak<<"\n";
    if(answer<0)cout<<"No solution!\n";
    else cout<<answer<<'\n';
}
#endif

