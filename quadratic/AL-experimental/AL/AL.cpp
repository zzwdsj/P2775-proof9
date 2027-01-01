// P2775. AL. See AL_PROOF.md. One board at a time.
// Fixed-inventory segments from AF.cpp. Entrance from U.cpp via AD.cpp.
// Ordinary kernels, signed relaxation and lower bounds adapted from AD.cpp.
// Sorted translates of one convex integer array. No per-column truncation.
// No ownership of input columns. For each valid row emit actual column ids.
#include <bits/stdc++.h>
#include <cassert>
namespace al_monge {
using namespace std;
using I64=long long;
using Vec=vector<int>;
struct Curve { int row,tag,s,c,p; };
struct Counts {
    I64 batches=0,cols=0,queries=0,valid=0,evals=0,groups=0;
};
// Rows are first, first+step, ... . Strict comparison keeps the leftmost tie.
template<class Value>
void smawk(int first,int step,int nr,const Vec& cols,Vec& ans,Value& value){
    if(!nr)return;
    static Vec stack[32];
    Vec& keep=stack[__builtin_ctz((unsigned)step)];
    keep.clear();
    keep.reserve(min(nr,int(cols.size())));
    for(int j:cols){
        while(!keep.empty()){
            int i=first+step*(int(keep.size())-1);
            if(value(i,j)>=value(i,keep.back()))break;
            keep.pop_back();
        }
        if(int(keep.size())<nr)keep.push_back(j);
    }
    smawk(first+step,step*2,nr/2,keep,ans,value);
    int r=0;
    for(int t=0;t<nr;t+=2){
        int i=first+t*step,l=r;
        if(t+1==nr)r=int(keep.size())-1;
        else while(keep[r]!=ans[i+step])++r;
        int win=keep[l];
        for(int j=l+1;j<=r;j++)
            if(value(i,keep[j])<value(i,win))win=keep[j];
        ans[i]=win;
    }
}
template<class Value>
void minima(int n,int m,Value& value,Vec& ans){
    static Vec order;
    int k=order.size();
    if(k<m){
        order.resize(m);
        iota(order.begin()+k,order.end(),k);
    }else order.resize(m);
    ans.resize(n);
    smawk(0,1,n,order,ans,value);
}

// P[A..B], f[0..F), nondecreasing x and shifts. P2775 uses coordinates
// of magnitude <= 2*n+4, n<=1000. Extended values never leave this routine.
template<class Emit>
void solve(const Curve* f,int F,const Vec& P,int A,int B,int first,int width,
           bool priority,Counts& stats,Emit emit){
    ++stats.batches; stats.cols+=F; stats.queries+=width;
    static Vec rows;
    rows.clear();
    int j=0;
    for(int i=0;i<width;++i){
        while(j<F && f[j].s+B<(first+i))++j;
        if(j<F && f[j].s+A<=(first+i))rows.push_back(i);
    }
    int Q=int(rows.size());
    stats.valid+=Q;
    if(!Q)return;
    auto value=[&](int i,int col)->I64{
        ++stats.evals;
        constexpr I64 R=1LL<<40;
        int z=first+rows[i]-f[col].s;
        I64 c=f[col].c;
        if(z<A)return c+P[A]+R*(A-z);
        if(z>B)return c+P[B]+R*(z-B);
        return c+P[z];
    };
    static Vec arg,low,bucket[4],dq,win,previous;
    minima(Q,F,value,arg);
    if(!priority){
        for(int i=0;i<Q;i++)emit(rows[i],0,arg[i]);
        return;
    }
    static vector<I64> best;
    best.resize(Q);
    for(int i=0;i<Q;i++)best[i]=value(i,arg[i]);
    auto rem=[&](int col,int i){return value(i,col)-best[i];};
    minima(F,Q,rem,low);
    for(auto& u:bucket)u.clear();
    for(int col=0;col<F;col++){
        I64 h=rem(col,low[col]);
        assert(h>=0);
        if(h<=3)bucket[h].push_back(col);
    }
    struct Range { int l,u,col; };
    static vector<Range> seg;
    seg.resize(F);dq.resize(F);win.resize(Q);previous.resize(Q);
    for(int d=0;d<=3;d++){
        fill(win.begin(),win.end(),-1);
        for(int h=0;h<=d;h++)if(!bucket[h].empty()){
            ++stats.groups;
            int l=0,u=-1,m=0;
            for(int col:bucket[h]){
                while(l<Q && rem(col,l)>d)++l;
                assert(l<Q);
                u=max(u,l);
                while(u+1<Q && rem(col,u+1)<=d)++u;
                seg[m++]={l,u,col};
            }
            int head=0,tail=0,k=0;
            for(int i=0;i<Q;i++){
                while(k<m && seg[k].l<=i){
                    while(head<tail && f[seg[dq[tail-1]].col].p<=f[seg[k].col].p)--tail;
                    dq[tail++]=k++;
                }
                while(head<tail && seg[dq[head]].u<i)++head;
                if(head<tail){
                    int col=seg[dq[head]].col;
                    if(win[i]<0 || f[col].p>f[win[i]].p)win[i]=col;
                }
            }
        }
        for(int i=0;i<Q;i++){
            assert(win[i]>=0);
            if(!d || previous[i]!=win[i])emit(rows[i],d,win[i]);
            previous[i]=win[i];
        }
    }
}
}

namespace al {
using namespace std;
using V = vector<int>;
using ll=long long;
constexpr int LOW=32,LOOK=6,GAP=4;
constexpr ll SLOPE=1LL<<40;
template<class T> int sz(const T& x){return int(x.size());}
const int N = 1001, INF = 1000000000;
V g[N];
int p[N], h[N], s,t;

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
  if(*hi==base)return;
  static int count[2*N+10];
  int span=*hi-base+1;
  fill_n(count,span,0);
  for (int x:a) count[x-base]++;
  int j=0;
  for (int i=0;i<span;i++)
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
  return lower_bound(a.begin(),a.end(),0)-a.begin();
}

// Input is ordered by signed depth. The selected negative part is reversed.
V take(const V& a,int m,int d,int &cost) {
  int f=freeIn(a),i=min(m,f),j=f;
  for(int k=i;k<max(f,m);k++)cost+=abs(a[k]);
  V v(m);
  for(int k=0;k<m;k++){
    if(i && (j>=m || -a[i-1]<=a[j]))v[k]=d-a[--i];
    else v[k]=d+a[j++];
  }
  return v;
}

V prices(V a,int base=0) {
  order(a);
  a.insert(a.begin(),base);
  for(int i=1;i<int(a.size());i++)a[i]+=a[i-1];
  return a;
}

// Rows indexed by locked count, then available count, then debt.
// Columns 3..5 hold T until the descending pass.
using Cell=array<int,6>;
vector<vector<Cell>> E;
void relax(int &x,int y) { x=min(x,y); }
int tri(int j) { return j*(j+1)/2; }

void enter(int u,int d,int walls,int chain,V other,int cap,int locks) {
  int unused=0;
  V fixed=take(other,freeIn(other),0,unused);
  V prev;
  int color=-1;
  for (int y:g[u]) {
    V arm=side(y);
    if(h[y]==color && arm==prev)continue;
    color=h[y];prev=arm;
    V peer=side(u,y);
    int start=freeIn(arm)+h[y], H=start+freeIn(peer)-walls;
    int L=max(1,H-int(peer.size())), R=min(H,int(arm.size())+1);
    if (!d && p[s]==t) L=max(L,start), R=min(R,start);
    if(L>R)continue;
    vector<V> A(R+1), Y(R+1);
    for (int m=L;m<=R;m++) {
      bool probe=!d && m!=start;
      int c=chain+2*(d+1+probe)+abs(m-start);
      V near=take(peer,H-m,d,c),far=take(arm,m-1,d+1,c);
      far.insert(far.begin(),d+1);
      const V* pool[]={nullptr,&near,&fixed,&far};
      int U[]={0,1-d,d+3,5-d,d+3}, S[]={0,3,1,3,3};
      // The two charged items are removed at known ranks. Between ranks
      // all remaining prefixes come from a single shifted prefix array.
      V prefix;
      int rank[4][2];
      for(int group=0;group<4;group++){
        bool Rstop=group&1,Sstop=group&2;
        if(Sstop && other.empty())continue;
        int span=d+1+Rstop,len=Sstop?2:span;
        int pos[4]={},lim[4]={0,int(near.size()),int(fixed.size()),group?int(far.size()):0};
        prefix.clear();
        prefix.push_back(0);
        for(int k=1;;){
          int val=Sstop && k<span?k:INF,who=0;
          for(int j=1;j<=3;j++)if(pos[j]<lim[j] && (*pool[j])[pos[j]]<val)
            val=(*pool[j])[pos[j]],who=j;
          if(val==INF)break;
          if(who){
            if(pos[who]<2)rank[who][pos[who]]=int(prefix.size())-1;
            ++pos[who];
          }else ++k;
          prefix.push_back(prefix.back()+val);
        }
        if(!group && d+2<=locks){
          A[m]=prefix;
          for(int& x:A[m])x+=c;
          Y[m].resize(far.size()+1);
          partial_sum(far.begin(),far.end(),Y[m].begin()+1);
        }
        for(int r=Rstop;r<=(Rstop?4:0);r++)
          for(int z=Sstop;z<=(Sstop?4:0);z++){
            if((r==3 && !d) || (z==3 && !r))continue;
            int num=0,idx[2];bool ok=true;
            for(int j=1;j<=3;j++){
              int need=(r==j)+(z==j);
              if(need>lim[j]){ok=false;break;}
              for(int t=0;t<need;t++)idx[num++]=rank[j][t];
            }
            if(!ok)continue;
            if(num==2 && idx[1]<idx[0])swap(idx[0],idx[1]);
            int b=(r==4)+(z==4),q=probe && !b && !h[p[s]];
            int base=c+U[r]+S[z]+b;
            for(int j=0;j<num;j++)base+=prefix[idx[j]+1]-prefix[idx[j]];
            int high=min(cap-q,int(prefix.size())-1-num);
            for(int j=0,i=0;j<=num;j++){
              int up=j==num?high:min(high,idx[j]-j);
              for(;i<=up;i++)
                relax(E[min({len,locks,cap-i-q})][i+q][3+b+q],base+prefix[i+j]+i);
              if(j<num)base-=prefix[idx[j]+1]-prefix[idx[j]];
            }
          }
      }
    }

    // A[m][i]+Y[m][v] includes preparation and the constant probe fee.
    while (L<=R) {
      int end=d ? R : min(R,L<start ? start-1 : L==start ? start : R);
      int q=!d && L!=start && !h[p[s]];
      for (int v=1;v<=end && d+1+v<=locks && d+1+v+q<=cap;v++) {
        int lo=max(L,v),m=end;
        for (int i=0;i<A[lo].size() && d+1+v+q+i<=cap;i++) {
          auto f=[&](int x) { return A[x][i]+Y[x][v]; };
          while (m>lo && (i>=A[m].size() || f(m-1)<=f(m))) m--;
          relax(E[d+1+v][i+q][q],tri(d+1)+i+v+f(m));
        }
      }
      L=end+1;
    }
  }
}

void entries(int cap,int locks) {
  V rear{0};
  for (int x:side(s)) if (x<0) rear.push_back(-x);
  int n=min(int(rear.size())+3,cap+1);
  cap=n-1;locks=min(locks,cap);
  E.resize(locks+1);
  Cell empty;
  empty.fill(INF);
  for (int j=0;j<=locks;j++) E[j].assign(n-j,empty);
  V sum=prices(rear);
  for (int j=0;j<sum.size() && j<=locks;j++) E[j][0][0]=sum[j]+j;
  if (g[s].size()>1) enter(s,0,0,0,{},cap,locks);
  for (int v:g[s]) {
    int u=v,d=1,b=0,c=0;
    while (g[u].size()==1) {
      b+=!h[u];
      c+=b;
      d++;
      u=g[u][0];
    }
    if (g[u].size()) enter(u,d,b+!h[u],c,side(s,v),cap,locks);
  }
  for(int j=locks;j>=0;j--)for(int a=0;a<n-j;a++){
    auto& row=E[j][a];
    for(int b=0;b<3;b++){
      if(j<locks && j+a+1<n)relax(row[b+3],E[j+1][a][b+3]);
      relax(row[b],row[b+3]+tri(j));
    }
  }
}

struct State {int a,l,b,c; int k()const{return a+l;}};
using List=vector<State>;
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

using al_monge::Curve;
using Curves=vector<Curve>;
int len(const V& v){return int(v.size());}
int kind(int a,int l){return a<2?a:l<3?l+2:5;}
struct Stats:al_monge::Counts {
    ll blocks=0,segments=0,items=0,rows=0,virtuals=0,shifts=0,lowRows=0;
    ll ordinary=0,ignored=0,emitted=0,park=0,scheduled=0;

    long long curves=0,pruned=0,maxLayer=0;
};

// At both types of cuts, k and b are each at most (n+3)/2.
constexpr int Width=N/2+4;
using Grid=int[Width][Width][9];
Grid directory;
struct Table {
    Grid& id;
    List data;
    explicit Table(Grid& g):id(g){}
    static int slot(int a,int l,int c){
        return a<2?a:l<3?2+l:5+(c&3);
    }
    void put(int a,int l,int b,int c){
        int &q=id[a+l][b][slot(a,l,c)];
        if(!q){
            data.push_back({a,l,b,c});
            q=int(data.size());
        }else{
            auto& v=data[q-1];
            if(c<v.c || (c==v.c && a>v.a))v={a,l,b,c};
        }
    }
    void reset(){
        for(auto [a,l,b,c]:data)id[a+l][b][slot(a,l,c)]=0;
    }
    void flush(List& dst){
        reset();dst.swap(data);data.clear();
    }
};

// For each row report the highest priority witness at budgets 0..3.
// Repeated witnesses need only be emitted once.
template<class F,class Priority,class Emit>
void selectRows(int n,int m,const F& cost,Priority priority,bool four,Emit emit){
    if(!n || !m)return;
    if(m==1){for(int i=0;i<n;i++)emit(i,0);return;}
    if(four){
        four=false;
        for(int j=1;j<m;j++)if(priority(j)!=priority(0)){four=true;break;}
    }
    if(m<=4 || n<=2){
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
    static V arg,bottom;
    al_monge::minima(n,m,cost,arg);
    if(!four){
        for(int i=0;i<n;i++)emit(i,arg[i]);
        return;
    }
    vector<ll> lo(n);
    for(int i=0;i<n;i++)lo[i]=cost(i,arg[i]);
    auto diff=[&](int j,int i){return cost(i,j)-lo[i];};
    al_monge::minima(m,n,diff,bottom);
    V groups[GAP];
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
        G.reserve(past.size()+1);W.reserve(next.size()+1);
        U.reserve(past.size()+next.size()+1);cnt.reserve(past.size()+next.size()+1);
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
    V seq,offset;
    V need,last;
    // cuts[0]=0. Each gap is strictly smaller than k-3.
    Parking(int k,const V& cuts,const List& inputs):k(k),offset(k+1),need(sz(cuts)),last(cuts.back()){
        int D=cuts.back(),i=0;
        for(int u=0;u<D;u++){
            if(cuts[i+1]==u)++i;
            last[u]=cuts[i];
        }
        for(auto v:inputs)offset[v.a]=1;
        offset[k-1]=1;
        for(int a=2;a<k;a++){
            bool used=offset[a];
            offset[a]=sz(seq);
            if(!used)continue;
            int u=a-2;
            for(;;){
                int p=last[min(D-1,u)];
                seq.push_back(p);
                if(p==last.back())break;
                u=p+k-3;
            }
        }
        offset[k]=sz(seq);int q=0,reach=k-1;
        for(int i=1;i<sz(cuts);i++){
            while(reach<cuts[i])reach=seq[offset[k-1]+q++]+k-1;
            need[i]=q;
        }
    }
    template<class Emit>
    void options(int i,int d,int a,Emit emit)const{
        int end=last[d-1];
        for(int r=need[i];r<=need[i]+3;r++){
            if(r>offset[a+1]-offset[a] || (r>1 && seq[offset[a]+r-2]>=end))break;
            int avail=r?k-1-d+min(end,seq[offset[a]+r-1]):a-d;
            if(avail>=0)emit(avail,4*r);
        }
    }
};

struct Unit{
    int pos=0,w=0,T=0,H=0,F=0;
    V side,window;
};
struct Block{int lo,hi,end;};
struct Solver {
    int n,D,direct=8,trivial=-1;
    bool prune=true,screen=true;
    // The prefix cost already includes the current cut. Values exclude D.
    vector<V> lower;
    int upper=INF;

    long long screened=0;

    struct Bound {V stock,debt,cross;int lockedCap=0;};
    vector<Bound> need;
    V taskPos,holePos,sortedCost;
    void extend(int i){
        for(int t=0;t<=stop(i);t++)taskPos.push_back(i);
        auto append=[&](int d){
            holePos.push_back(i);
            int j=len(sortedCost);
            sortedCost.push_back(d);
            while(j && sortedCost[j-1]<d){
                sortedCost[j]=sortedCost[j-1];--j;
            }
            sortedCost[j]=d;
        };
        if(H(i))append(i);
        for(int m=1;m<len(w[i]);m++)append(i+w[i][m]-w[i][m-1]);
    }
    void obligations(int i){
        auto& [a,b,res,lockedCap]=need[i];
        int x=task[i],y=hole[i],cap=min(x,y);
        res.resize(cap+1);a.resize(x+1);b.resize(y+1);
        for(int j=1;j<=x;j++)a[j]=a[j-1]+taskPos[x-j]-i;
        for(int j=1;j<=y;j++)b[j]=b[j-1]+sortedCost[y-j]-i;
        for(int j=1;j<=cap;j++)res[j]=res[j-1]+2*(min(taskPos[x-j],holePos[y-j])-i);
    }
    V line,task,hole,unit;
    vector<V> w;
    Table out;
    int count=0;
    V scale;
    vector<V> ends;
    vector<Unit> units;
    vector<vector<Block>> plan;
    vector<List> inbox;
    vector<List> input;
    Curves curves,second,tmp;
    V counts;
    Stats st;
    explicit Solver(const Board& in):n(in.n),out(directory){
        // The scratch tables are shared. Do not interleave solvers.
        s=in.s;t=in.t;
        for(int i=0;i<n;i++){h[i]=in.h[i];g[i]=in.g[i];}
        root(t,-1);
        for(int v=s;v!=-1;v=p[v])line.push_back(v);
        D=len(line)-1;
        int blocked=0,where=0;
        for(int i=1;i<=D;i++)if(!h[line[i]]){++blocked;where=i;}
        if(!blocked){trivial=D;return;}
        if(blocked==1)for(int v:g[line[where]])
            if(v!=line[where-1] && h[v]){trivial=D+1;return;}
        w.resize(D+1);
        task.resize(D+2);hole.resize(D+2);
        for(int i=D;i;i--){
            V v;
            for(int x:side(line[i],line[i-1]))if(x<0)v.push_back(-x);
            w[i]=prices(move(v));
            task[i]=task[i+1]+1+stop(i);
            hole[i]=hole[i+1]+H(i)+len(w[i])-1;
        }
        for(int i=1;i<D;i++)if(stop(i))unit.push_back(i);
        unit.push_back(D);
        count=len(unit)-1;
    }
    void buildUnits(){
        units.resize(count+1);
        for(int i=0;i<=count;i++)units[i].pos=unit[i];
        for(int i=0;i<count;i++){
            auto& a=units[i];
            int u=a.pos,e=units[i+1].pos;
            for(int m=1;m<sz(w[u]);m++)a.side.push_back(u+w[u][m]-w[u][m-1]);
            a.w=e-u+sz(a.side);
            V centres;
            for(int j=u;j<e;j++)if(H(j)){
                a.H++;a.F+=j;centres.push_back(j);
            }
            V both=merged(centres,a.side);
            for(int j=max(0,i-LOOK+1);j<=i;j++)units[j].window=merged(units[j].window,both);
            int sum=1;
            for(int j=max(0,i-8);j<=i;j++)sum+=units[j].w;
            a.T=i<8?n:8*sum;
        }
    }
    bool stop(int i)const{return i<D && g[line[i]].size()>1;}
    int H(int i)const{return h[line[i]];}
    List start(){
        entries(task[1],unit[0]==D?0:task[unit[0]+1]);
        List in;
        for(int l=0;l<int(E.size()) && l<=task[1];l++)
            for(int a=0;a<int(E[l].size()) && a+l<=task[1];a++)
                for(int b=0;b<=min(2,hole[1]);b++)
                    if(E[l][a][b]<INF)in.push_back({a,l,b,E[l][a][b]});
        E.clear();
        return in;
    }
    void put(int next,int a,int l,int b,int c){
        if(a+l<=task[next] && b<=hole[next])out.put(a,l,b,c);
    }
    void flush(List& dst){
        st.maxLayer=max(st.maxLayer,(long long)out.data.size());
        out.flush(dst);
    }

    // Global stable radix passes. row and tag are combined only with each
    // other (9 tags), never with a second unbounded coordinate.
    template<class Key>
    void pass(Curves& f,Curves& tmp,Key key){
        int lo=key(f[0]),hi=lo;
        for(auto& r:f)lo=min(lo,key(r)),hi=max(hi,key(r));
        if(lo==hi)return;
        counts.assign(hi-lo+1,0);
        V& count=counts;
        for(auto& r:f)++count[key(r)-lo];
        int j=0;
        for(int& x:count){int k=x;x=j;j+=k;}
        for(auto& r:f)tmp[count[key(r)-lo]++]=r;
        f.swap(tmp);
    }
    enum Axis {Release,Debt,Extra};
    // For Release, tag 5..8 encodes the COMMON lower endpoint 0..3
    // once the first few boundary points have been peeled off.
    template<class Send>
    void batch(Curves& f,const V& P,int A,int B,int lo,int hi,Axis axis,Send send){
        if(f.empty())return;
        st.curves+=f.size();
        auto key=[](const Curve& r){return r.row*9+r.tag;};
        tmp.resize(f.size());
        pass(f,tmp,[](const Curve& r){return r.s;});
        pass(f,tmp,key);
        for(int i=0,j;i<int(f.size());i=j){
            j=i+1;
            while(j<int(f.size()) && key(f[j])==key(f[i]))++j;
            int tag=f[i].tag;
            int a=axis==Release?max(0,tag-5):A;
            int L=max(lo,f[i].s+a),R=min(hi,f[j-1].s+B);
            if(axis==Extra)L=max(L,f[i].row+2);
            if(L>R)continue;
            if(direct && (B-a<direct || j-i<=5)){
                for(int k=i;k<j;k++)
                    for(int x=max(L,f[k].s+a);x<=min(R,f[k].s+B);x++)
                        send(f[k],x,f[k].c+P[x-f[k].s]);
                continue;
            }
            bool priority=false;
            if(tag>=5)for(int u=i+1;u<j;u++)if(f[u].p!=f[i].p){priority=true;break;}
            al_monge::solve(f.data()+i,j-i,P,a,B,L,R-L+1,priority,st,
                [&](int q,int,int z){
                    const Curve& r=f[i+z];
                    int x=L+q,c=r.c+P[x-r.s];
                    send(r,x,c);
                });
        }
    }
    // C includes all cuts. The priority along the inventory axis is a.
    void release(Curves& f,Table& table,int maxK,int maxB,int a,int l,int b,int c,int r){
        if(a+l>maxK || b>maxB)return;
        int v=0;
        if(direct && r<20){
            for(;v<=r && a+l+v<=maxK;v++)table.put(a,l+v,b,c+tri(v));
            return;
        }
        if(a>=2)while(v<=r && l+v<3){
            if(a+l+v<=maxK)table.put(a,l+v,b,c+tri(v));
            ++v;
        }
        if(v<=r && a+l+v<=maxK)f.push_back({b,a<2?a:5+v,a+l,c,a});
    }
    void sendRelease(Curves& f,Table& table,int maxK,int r){
        if(f.empty())return;
        V P(r+1);for(int j=1;j<=r;j++)P[j]=tri(j);
        batch(f,P,0,r,0,maxK,Release,[&](const Curve& z,int k,int c){
            table.put(z.p,k-z.p,z.row,c);
        });
    }

    struct Levels {
        V sum,last;
        explicit Levels(const V& v):sum(v.size()),last(v.size()){
            for(int i=1;i<len(v);i++)sum[i]=sum[i-1]+v[i];
            int j=0;
            for(int x=0;x<len(v);x++){
                while(j+1<len(v) && v[j+1]<=x)++j;
                last[x]=j;
            }
        }
        int dist(int l,int r,int x)const{
            if(l>r)return 0;
            int k=x<0?0:x>=len(last)?len(last)-1:last[x];
            k=clamp(k,l-1,r);
            return x*(k-l+1)-sum[k]+sum[l-1]+sum[r]-sum[k]-x*(r-k);
        }
    };
    void corridor(List& in,int i,int end){
        int r=end-i;
        assert(r>0);
        V white(r+1),black(r+1);
        for(int j=1;j<=r;j++){
            white[j]=white[j-1]+H(i+j-1);
            black[j]=j-white[j];
        }
        Levels wh(white),bl(black);
        Curves& f=curves;f.clear();
        for(auto [a,l,b,c]:in){
            int d=min(a,r);
            c+=r*l+d*a-tri(d)+wh.dist(1,d,b)+bl.dist(d+1,r,a-b);
            int B=b+r-d-white[r],A=a-d+max(0,-B);
            B=max(0,B);
            if(A+l>task[end] || B>hole[end])continue;
            if(end==D){
                if(!l && A<=1)out.put(A,0,B,c);
                continue;
            }
            // Reprice this corridor exactly before adding the new locks.
            // The overlap term starts at the exit, never at both boundaries.
            if(screen && r>=4){
                int e=a+l-b;
                int rest=lower[i][hole[i]+e]-bl.dist(1,r,e);
                const auto& bd=need[end];
                if(c+rest+bd.cross[min(A+l,B)]>=upper ||
                   c+bd.stock[A+l]+bd.debt[B]>=upper)continue;
            }
            release(f,out,task[end],hole[end],A,l,B,c,r);
        }
        sendRelease(f,out,task[end],r);
        flush(in);
    }

    void station(List& in,int i){
        const V& P=w[i];
        int J=len(P)-1,end=i+1,H0=H(i);
        if(J<direct || !J){
            int cap=task[end],hcap=hole[end];
            for(auto [a,l,b,c]:in)for(int m=0;m<=J;m++){
                int f=m+H0-b,price=c+P[m];
                for(int z=0;z<=1;z++){
                    int x=min(a,1+z-(z && m && f>0)),diff=1+z-x-f;
                    int B=max(diff,0),A=a-x+z*l+max(-diff,0),L=z?0:l;
                    int room=cap-A-L;
                    if(B>hcap || room<0)continue;
                    int fee=price+3*z-2*(z && m && x<2)+A+L+B;
                    out.put(A,L,B,fee);
                    if(room)out.put(A,L+1,B,fee+1);
                    if(z && room>=2)out.put(A,2,B,fee+3);
                }
            }
            flush(in);return;
        }
        Curves& debt=curves; Curves& extra=second;
        debt.clear();extra.clear();
        for(State state:in)for(int z=0;z<=1;z++){
            const int a=state.a,l=state.l,b=state.b,c=state.c;
            int N=1+z;
            for(int y=0;y<=N;y++){
                int L=(1-z)*l+y,base=c+3*z+(y==2);
                auto point=[&](int m,int x){
                    if(m<0 || m>J)return;
                    int B=b+N-x-H0-m,A=a-x+z*l+max(0,-B);
                    B=max(B,0);
                    put(end,A,L,B,base+P[m]-2*(z && m && x<2)+A+L+B);
                };
                int x=min(a,N);
                point(0,x);
                int R=b+N-x-H0,A=a-x+z*l,K=A+L;
                if(R>=1 && R-J<=hole[end] && K<=task[end])
                    debt.push_back({K,kind(A,L),-R,base-2*(z && x<2),A});
                // For z=1,a>=2 the other greedy value x=1 has
                // exactly one possible debt point: b'=0, m=b+1-h.
                if(z && a>=2){
                    x=1;++R;++A;++K;
                    if(R>=1)point(R,x);
                }
                if(R>=0)point(R+1,x);
                if(R+2<=J && K+2<=task[end])
                    extra.push_back({K,L<3?2+L:5,K-R,base-2*(z && x<2),-L});
            }
        }
        batch(debt,P,1,J,-hole[end],0,Debt,[&](const Curve& z,int x,int c){
            out.put(z.p,z.row-z.p,-x,c+z.row-x);
        });
        batch(extra,P,1,J,0,task[end],Extra,[&](const Curve& z,int k,int c){
            out.put(k+z.p,-z.p,0,c+k);
        });
        flush(in);
    }
    // Equal balance and strictly lower cost. At a station a spare stop
    // also covers a larger lock count under the condition below.
    void trim(List& in,bool stationCut=false){
        if(!prune || in.size()<2)return;
        // Both witnesses are actual records on this completed cut.
        struct Witness{int c,b,l;};
        static Witness freeBest[2*N+5],anyBest[2*N+5];
        auto improve=[](Witness& w,State v){
            if(tie(v.c,v.b,v.l)<tie(w.c,w.b,w.l))w={v.c,v.b,v.l};
        };
        for(auto v:in){
            int k=n+v.a+v.l-v.b;
            freeBest[k]=anyBest[k]={INF,INF,INF};
        }
        for(auto v:in){
            int k=n+v.a+v.l-v.b;
            improve(anyBest[k],v);
            if(!v.l)improve(freeBest[k],v);
        }
        int j=0;
        for(auto v:in){
            int k=n+v.a+v.l-v.b;
            auto dominates=[&](Witness w){
                return w.b<=v.b && ((w.l<=v.l && w.c<v.c) ||
                    (stationCut && v.l && w.l<=v.k()-2 && w.c+4<v.c));
            };
            if(!dominates(anyBest[k]) && !dominates(freeBest[k]))in[j++]=v;
        }
        st.pruned+=in.size()-j;
        in.resize(j);
    }
    int finish(const List& in)const{
        int ans=INF;
        for(auto [a,l,b,c]:in)if(!l && a<=1){
            int m=b+1-a-H(D);
            if(0<=m && m<len(w[D]))ans=min(ans,c+w[D][m]);
        }
        return ans==INF?-1:ans+D;
    }

    // Relax only the obligations at the left boundary, to one signed balance.
    // Releases made in the current segment still cross every remaining cut.
    void prepare(){
        lower.resize(D+1);need.resize(D+1);
        int allowed=0;
        for(int i=D;i>=1;){
            int end=i+1;
            if(i<D && !stop(i))while(i>1 && !stop(i-1))--i;
            for(int j=end-1;j>=i;j--)extend(j);
            if(stop(i))allowed=task[i+1];
            need[i].lockedCap=allowed;
            obligations(i);
            V& f=lower[i];
            f.assign(task[i]+hole[i]+1,INF);
            int* row=f.data()+hole[i];
            if(i==D){
                for(int m=0;m<len(w[D]);m++)row[1-H(D)-m]=w[D][m];
            }else{
                const int* next=lower[end].data()+hole[end];
                int hi=task[end],lo=-hole[end];
                if(stop(i)){
                    // For a fixed signed balance before newly locked releases,
                    // the minimization over y does not depend on m.
                    static int cost[2][2*N+8];
                    int* no=cost[0]+hole[end]+2;
                    int* yes=cost[1]+hole[end]+2;
                    bool unlock=i<unit[len(unit)-2];
                    for(int u=lo-2;u<=hi;u++){
                        int base=u>=lo?next[u]:INF;
                        if(unlock && lo<=u+1 && u+1<=hi)base=min(base,next[u+1]+1);
                        no[u]=base+abs(u);
                        if(unlock && u+2<=hi)base=min(base,next[u+2]+3);
                        yes[u]=base+abs(u);
                    }
                    for(int e=-hole[i];e<=task[i];e++){
                        int best=INF;
                        for(int m=max(0,lo-e-H(i));m<len(w[i]);m++){
                            int u=e+H(i)+m-1;
                            if(u>hi+1)break;
                            int x=u<=hi?no[u]:INF;
                            best=min(best,w[i][m]+min(x,yes[u-1]+(m?1:3)));
                        }
                        row[e]=best;
                    }
                }else{
                    int r=end-i;
                    V black(r+1);
                    for(int j=1;j<=r;j++)black[j]=black[j-1]+1-H(i+j-1);
                    Levels bl(black);
                    int width=end==D?0:r,first=-hole[i];
                    int nr=task[i]-first+1;
                    static V opt;
                    auto value=[&](int q,int col)->long long{
                        int t=lo+col,y=t-(first+q-black[r]),p=clamp(y,0,width);
                        return next[t]+tri(p)+SLOPE*abs(y-p);
                    };
                    if(width>12)al_monge::minima(nr,hi-lo+1,value,opt);
                    for(int e=first;e<=task[i];e++){
                        int u=e-black[r],best=INF;
                        if(width>12){
                            int y=lo+opt[e-first]-u;
                            if(y>=0 && y<=width)best=tri(y)+next[u+y];
                        }else{
                            for(int y=max(0,lo-u);y<=min(width,hi-u);y++)
                                best=min(best,tri(y)+next[u+y]);
                        }
                        if(best<INF)row[e]=best+bl.dist(1,r,e);
                    }
                }
            }
            --i;
        }
    }
    // Only fully priced, real cuts reach this screen.
    void select(List& in,int i){
        if(!screen || in.empty())return;
        const int* f=lower[i].data()+hole[i];
        const auto& [stock,debt,cross,lockedCap]=need[i];

        int cnt=0;
        for(auto v:in){
            if(v.l>lockedCap)continue;
            int k=v.a+v.l,b=v.b,limit=upper-v.c;
            if(f[k-b]+cross[min(k,b)]<limit && stock[k]+debt[b]<limit)
                in[cnt++]=v;
        }
        screened+=in.size()-cnt;
        in.resize(cnt);
    }
    // Shared boundaries. A natural cut is paid for by the weight of a
    // nine-unit neighbourhood. Artificial cuts have budget ceil(sqrt(n*K)).
    void schedule(){
        plan.resize(count);
        scale.resize(n+1);
        for(int K=1;K<=n;){
            int next=K==1?3:2*K,B=1,hi=min(n,next-1);
            while(ll(B)*B<ll(n)*K)B++;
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
        V cuts;cuts.reserve(R+1);
        for(auto& row:rows)cuts.push_back(row.d);
        Parking park(k,cuts,input);
        V pos(n+1);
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
                if(v.b>hole[p] || k>task[p])return;
                st.shifts+=back>0;
                st.lowRows+=!project && i<R && u<=LOW;
                park.options(i,row.d,v.a,[&](int a,int fee){
                    ++st.park;
                    inbox[l+i].push_back({a,k-a,v.b,v.c+fee});
                    ++st.emitted;
                });
            };
            selectRows(sz(ask),m,value,[&](int j){return f[j].a;},true,send);
        };
        vector<Request> ask;
        // Exact prices at the right boundary, in increasing debt order.
        int top=min(hole[units[l+R].pos],f.back().b-rows[R].H);
        for(int u=max(1,f.front().b-rows[R].H-sz(rows[R].G)+1);u<=top;u++)ask.push_back({R,u});
        batchRows(ask,false);
        // At an interior cut only low positive debt is needed exactly.
        for(int u=max(1,f.front().b-rows[R].H-sz(rows[R].G)+1);u<=min(LOW,f.back().b);u++){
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
    void propagate(int i){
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
    void atom(List& f,int j){
        int i=unit[j],e=unit[j+1];
        st.ordinary+=sz(f);
        station(f,i);
        select(f,i+1);
        if(i+1<e && !f.empty()){
            trim(f);corridor(f,i+1,e);select(f,e);
        }
    }
    // A sparse, entirely scalar search. Its ranking never reaches the exact DP.

    void trial(const List& start,int width){
        struct Slot{State v;int score;};
        static Slot pool[8*N+24];
        static int keys[8*N+24];
        List cur;
        auto step=[&](int i,int e,bool init){
            int num=0;
            auto& stock=need[e].stock;auto& debt=need[e].debt;auto& cross=need[e].cross;
            int top=task[e],cap=hole[e];
            bool last=e>unit[count-1];
            const int* lb=lower[e].data()+cap;
            auto send=[&](int a,int l,int b,int c){
                if(l>need[e].lockedCap||a+l>top||b>cap)return;
                int k=a+l,net=k-b;
                if(lb[net]>=INF)return;
                int tag=!l?0:a==0?1:l<=2?2:3;
                int key=4*(n+net)+tag;
                auto& z=pool[key];
                int cost=c+stock[k]+debt[b]+l;
                if(!z.score)keys[num++]=key;
                else if(cost>z.score-1 || (cost==z.score-1 && l>=z.v.l))return;
                z={{a,l,b,c},cost+1};
            };
            if(init){
                for(auto v:start)send(v.a,v.l,v.b,v.c);
            }else if(stop(i)){
                int h0=H(i);
                for(auto [a,l,b,c]:cur)for(int m=0;m<len(w[i]);m++){
                    int f=m+h0-b,price=c+w[i][m];
                    for(int z=0;z<=1;z++){
                        int x=min(a,1+z-(z&&m&&f>0)),diff=1+z-x-f;
                        int B=max(diff,0),A=a-x+z*l+max(-diff,0),L=z?0:l;
                        int fee=price+3*z-2*(z&&m&&x<2)+A+L+B;
                        send(A,L,B,fee);
                        if(!last){send(A,L+1,B,fee+1);if(z)send(A,2,B,fee+3);}
                    }
                }
            }else{
                for(auto [a,l,b,c]:cur){
                    for(int j=i;j<e;j++){
                        int x=a!=0,d=b+1-H(j)-x;
                        a=a-x+max(0,-d);b=max(0,d);c+=a+l+b;
                    }
                    int r=min({e-i,top-a-l,need[e].lockedCap-l});
                    for(int y=0;y<=r;y++)send(a,l+y,b,c+tri(y));
                }
            }
            int center=0,best=INF;
            if(num>2*width+1)for(int j=0;j<num;j++){
                auto v=pool[keys[j]].v;
                int k=v.k(),b=v.b,net=k-b;
                int rank=v.c+max(lb[net]+cross[min(k,b)],stock[k]+debt[b]);

                if(rank<best)best=rank,center=net;
            }
            cur.clear();
            for(int j=0;j<num;j++){
                auto& z=pool[keys[j]];
                if(num<=2*width+1 || abs(z.v.k()-z.v.b-center)<=width)cur.push_back(z.v);
                z.score=0;
            }
        };
        step(1,1,true);
        if(unit[0]>1)step(1,unit[0],false);
        for(int j=0;j<count && !cur.empty();j++){
            int i=unit[j],e=unit[j+1];
            step(i,i+1,false);
            if(i+1<e)step(i+1,e,false);
        }
        int ans=finish(cur);
        if(ans>=0)upper=min(upper,ans-D);
    }
    int run(){
        if(trivial>=0)return trivial;
        if(!count){
            // No future release can be unlocked. Even the untruncated
            // entrance triangle has a+l <= white(rear, including s)+2.
            int white=0;
            for(int j=0;j<n;j++)white+=h[j];
            if(D>white+2)return -1;
        }
        List f=start();
        if(!count){
            if(D>1)corridor(f,1,D);
            return finish(f);
        }
        if(screen){
            prepare();
            // Width only affects the feasible incumbent. Failed trials
            // leave the subsequent, complete search unrestricted.
            int radius=count<100?60:8;
            trial(f,radius);
            if(upper==INF && n>radius)trial(f,2*n+1);

            select(f,1);
        }
        if(!f.empty() && unit[0]>1){
            corridor(f,1,unit[0]);select(f,unit[0]);
        }
        if(!f.empty()){
            inbox.resize(count+1);
            int right=0;
            for(int i=0;i<count;i++){
                if(!inbox[i].empty()){
                    select(inbox[i],unit[i]);
                    if(!inbox[i].empty()){
                        for(auto v:f)out.put(v.a,v.l,v.b,v.c);
                        for(auto v:inbox[i])out.put(v.a,v.l,v.b,v.c);
                        flush(f);
                    }
                    List().swap(inbox[i]);
                }
                if(f.empty()){if(i>=right)break;continue;}
                if(i)trim(f,true);
                // Every non-exceptional threshold is at least 80. Delay all
                // segment tables until a nontrivial input becomes possible.
                if(units.empty()){
                    bool candidate=false;
                    if(i>=8)for(auto v:f)if(v.k()>80 && v.b>LOW){candidate=true;break;}
                    if(!candidate){atom(f,i);continue;}
                    buildUnits();schedule();input.resize(n+1);
                }
                int keep=0;bool work=false;
                for(auto v:f){
                    int k=v.k();
                    bool small=k<=units[i].T;
                    int end=small?0:ends[scale[k]][i];
                    if(end>i+1 && v.b>LOW && v.a>=2 && v.l>0){
                        input[k].push_back(v);work=true;right=max(right,end);
                    }
                    if(small || end || v.b<=LOW+sz(units[i].window))f[keep++]=v;
                    else ++st.ignored;
                }
                f.resize(keep);
                if(work){
                    propagate(i);
                    for(auto block:plan[i])if(block.end>i+1)
                        for(int k=block.lo;k<=block.hi;k++)input[k].clear();
                }
                if(!f.empty())atom(f,i);
            }
            for(auto v:inbox[count])f.push_back(v);
        }
        int ans=finish(f);
        if(upper<INF && (ans<0 || upper+D<ans))return upper+D;
        return ans;
    }
};
} // namespace al
#ifndef AL_TEST
int main(){
    using namespace std;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    al::Board b=al::readBoard(cin);
    int ans=al::Solver(b).run();
    if(ans<0)cout<<"No solution!\n";
    else cout<<ans<<'\n';
}
#endif
