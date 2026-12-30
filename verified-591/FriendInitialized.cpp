#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <set>
#include <tuple>
using namespace std;

namespace robot {
using V = vector<int>;
using Graph = vector<V>;
constexpr int INF = 1000000000;
int len(const V& a) { return (int)a.size(); }
V prefix(V a) {
    sort(a.begin(),a.end());
    V p(1);
    for(int x:a) p.push_back(p.back()+x);
    return p;
}
struct Branches {
    V h[2]; // occupied / free depths
    void order() { for(V& a:h) sort(a.begin(),a.end()); }
    int size() const { return len(h[0])+len(h[1]); }
    int count() const { return len(h[1]); }
    V adjust(int m,int& cost) const {
        int out=count()-m;
        if(out>=0) {
            for(int i=0;i<out;i++) cost+=h[1][i];
            return V(h[1].begin()+out,h[1].end());
        }
        V v=h[1];
        for(int i=0;i<-out;i++) cost+=h[0][i],v.push_back(h[0][i]);
        sort(v.begin(),v.end());
        return v;
    }
};
struct State { int a,l,b,need,val; };
struct Label { int a,val; };
struct Row {
    int k,b,need,sz=0;
    Label v[9]{};
#ifdef ROBOT_TEST
    vector<Label> ref;
    inline static long long discarded=0;
#endif
    Row(int K,int B,int N):k(K),b(B),need(N){}
    void add(int a,int val,bool full) {
#ifndef ROBOT_TEST
        (void)full;
#endif
#ifdef ROBOT_TEST
        if(full) {
            for(auto& z:ref) if(z.a==a) {z.val=min(z.val,val);return;}
            ref.push_back({a,val});
            return;
        }
#endif
        int pos=0;
        while(pos<sz&&v[pos].a<a) ++pos;
        if(pos<sz&&v[pos].val<=val) return;
        int m=(a>=2&&k-a>=3)?val:INF;
        int h=0;
        while(h<sz&&v[h].a<2) ++h;
        if(h<sz&&k-v[h].a>=3) m=min(m,v[h].val);
        if(a>=2&&k-a>=3&&val>=m+4) {
#ifdef ROBOT_TEST
            ++discarded;
#endif
            return;
        }
        int j=0,p2=0;
        for(int i=0;i<sz;i++) {
            auto z=v[i];
            if(z.a<=a&&z.val>=val) continue;
            if(z.a>=2&&k-z.a>=3&&z.val>=m+4) continue;
            p2+=(z.a<a);
            v[j++]=z;
        }
        assert(j<9);
        for(int i=j;i>p2;i--) v[i]=v[i-1];
        v[p2]={a,val};
        sz=j+1;
    }
};
struct Solver {
    const Graph& g;
    const V& h; // 1 = free, including the robot
    int n,s,t,D, Kmax, Hmax, stride;
    V line,where,tasks,holes;
    vector<V> taskLB,holeLB;
    vector<Branches> side;
    vector<Row> rows;
    vector<State> cur;
    int answer=INF, budget=INF;
    int lowTry=0,highTry=0,lastLow=0,lastHigh=0;
#ifdef ROBOT_TEST
    inline static long long batches=0, fallback=0;
#endif
    bool full;
    Solver(const Graph& G,const V& H,int S,int T,bool ref=false):
        g(G),h(H),n(len(H)),s(S),t(T),D(0),full(ref) {}
    bool path(int u,int p) {
        line.push_back(u);
        if(u==t) return true;
        for(int v:g[u]) if(v!=p && path(v,u)) return true;
        line.pop_back();
        return false;
    }
    void collect(Branches& r,int u,int p,int dep) {
        r.h[h[u]].push_back(dep);
        for(int v:g[u]) if(v!=p) collect(r,v,u,dep+1);
    }
    int id(int k,int b,int need) const {
        return (need*(Kmax+1)+k)*stride+b+Hmax;
    }
    int lower(int i,int k,int b) const {
        return b>=0?taskLB[i][k+b]:taskLB[i][k]+holeLB[i][-b];
    }
    void save(int i,int a,int k,int b,int need,int val) {
        if(budget<INF && val+lower(i,k,b)>budget) return;
        int& z=where[id(k,b,need)];
        if(z==-1) {
            z=(int)rows.size();
            rows.emplace_back(k,b,need);
        }
        rows[z].add(a,val+k+abs(b),full);
    }
    void advance() {
        cur.clear();
        if(cur.capacity()<rows.size()) cur.reserve(rows.size());
        for(auto& r:rows) {
            where[id(r.k,r.b,r.need)]=-1;
            #ifdef ROBOT_TEST
            if(full) {
                for(auto z:r.ref) cur.push_back({z.a,r.k-z.a,r.b,r.need,z.val});
                continue;
            }
#endif
            for(int i=0;i<r.sz;i++) {
                auto z=r.v[i];
                cur.push_back({z.a,r.k-z.a,r.b,r.need,z.val});
            }
        }
        rows.clear();
    }
    // Uncompressed special entry. d is the distance from s to the fork u.
    void entries() {
        int w=line[1], H=side[0].count()+1, M=min(H+2,tasks[1])+1;
        V init(6*M*M,INF);
        auto offer=[&](int a,int l,int c,int need,int val) {
            if(a+l>=M || max(c,need)>holes[1] || val+a+l+c>budget) return;
            int& z=init[((2*c+need)*M+a)*M+l];
            z=min(z,val+a+l+c);
        };
        V base=side[0].h[1];
        base.push_back(0);
        V p=prefix(base);
        for(int l=0;l<len(p);l++) offer(0,l,0,0,p[l]);

        enum {G,S,F,Y,NONE}; // pay a parking task from one of four sources
        auto fork=[&](int u,int parent,int root,int d,int blocked,int chainCost,bool probe) {
            Branches other;
            if(d) {
                for(int v:g[s]) if(v!=w && v!=root) collect(other,v,s,1);
                other.order();
            }
            // Only the multiset of (occupation, depth) in the chosen
            // branch matters. Equal signatures imply identical peer data.
            set<tuple<int,V,V>> seen;
            for(int y:g[u]) if(y!=parent) {
                Branches inner,peer;
                for(int v:g[y]) if(v!=u) collect(inner,v,y,1);
                inner.order();
                if(!seen.emplace(h[y],inner.h[0],inner.h[1]).second) continue;
                for(int v:g[u]) if(v!=parent && v!=y) collect(peer,v,u,1);
                peer.order();
                int y0=inner.count()+h[y];
                for(int m=1;m<=inner.size()+1;m++) {
                    int remain=y0+peer.count()-blocked-m;
                    if(remain<0 || remain>peer.size() || (!probe && !d && m!=y0)) continue;
                    int cost=2*(d+1+probe)+chainCost+abs(m-y0);
                    if(cost>budget) continue;
                    V yy=inner.adjust(m-1,cost);
                    for(int& x:yy) ++x;
                    yy.insert(yy.begin(),1);
                    V gg=peer.adjust(remain,cost);
                    const V& ss=other.h[1];
                    for(int r=0;r<=NONE;r++) for(int z=0;z<=NONE;z++) {
                        if(r!=NONE && !peer.size()) continue;
                        if(z!=NONE && (!d || !other.size())) continue;
                        if((r==Y && !d) || (z==Y && r==NONE)) continue;
                        int cg=(r==G)+(z==G), cs=(r==S)+(z==S);
                        int cy=(r==Y)+(z==Y), c=(r==F)+(z==F);
                        if(cg>len(gg) || cs>len(ss) || cy>len(yy)) continue;
                        int price=cost+2*((r!=NONE)+(z!=NONE));
                        for(int i=0;i<cg;i++) price+=gg[i];
                        for(int i=0;i<cs;i++) price+=ss[i];
                        for(int i=0;i<cy;i++) price+=yy[i];
                        int payU[]={-1,d+1,d+1,3,0};
                        int payS[]={d+1,-1,1,d+1,0};
                        price+=payU[r]+payS[z];
                        if(price+c>budget) continue;
                        V ready,locked;
                        for(int i=cg;i<len(gg);i++) ready.push_back(gg[i]+d);
                        for(int i=cs;i<len(ss);i++) ready.push_back(ss[i]);
                        for(int i=cy;i<len(yy);i++)
                            (r!=NONE || z!=NONE ? ready:locked).push_back(yy[i]+d);
                        locked.push_back(0); // s
                        for(int i=1;i<=d;i++) (z!=NONE?ready:locked).push_back(i);
                        if(r!=NONE) (z!=NONE?ready:locked).push_back(d+1);
                        if(z!=NONE) locked.push_back(1);
                        V A=prefix(ready),L=prefix(locked);
                        for(int a=0;a<len(A) && a<M && price+A[a]+a+c<=budget;a++)
                            for(int l=0;l<len(L) && a+l<M && price+A[a]+L[l]+a+l+c<=budget;l++) {
                                int val=price+A[a]+L[l];
                                if(budget<INF && val+lower(0,a+l,-c)>budget) break;
                                offer(a,l,c,probe && !h[w],val);
                            }
                    }
                }
            }
        };
        if(g[s].size()>=3) {
            fork(s,w,-1,0,0,0,false);
            if(w!=t && (h[w] || holes[1])) fork(s,w,-1,0,0,0,true);
        }
        for(int v:g[s]) if(v!=w) {
            int u=v,par=s,d=1,blocked=0,sum=0;
            while(g[u].size()==2) {
                if(!h[u]) {blocked++;sum+=d;}
                int next=g[u][0]^g[u][1]^par;
                par=u;u=next;d++;
            }
            if(g[u].size()<3) continue;
            if(!h[u]) {blocked++;sum+=d;}
            fork(u,par,v,d,blocked,blocked*d-sum,false);
        }
        for(int j=0;j<6;j++) for(int a=0;a<M;a++) for(int l=0;l<M;l++) {
            int val=init[(j*M+a)*M+l];
            if(val<INF) cur.push_back({a,l,-(j/2),j%2,val});
        }
    }
    void station(int i) {
        V p=prefix(side[i].h[1]);
        int C=len(p)-1,real=h[line[i]],canStop=(i<D && side[i].size());
        if(i==D && !full) {
            for(auto [a,l,b,need,v]:cur) {
                if(l || a>1) continue;
                int give=need,dc=give&&real,ds=give-dc;
                int own=(real||(i==1&&need))-dc;
                int m=1-a-b-own;
                if(m>=0&&m+ds<=C) {
                    int val=v+p[m+ds]+give*(i-1);
                    if(val<=budget) answer=min(answer,val);
                }
            }
            cur.clear();
            return;
        }
        for(auto [a,l,b,need,v]:cur) {
            int center=real || (i==1 && need);
            for(int give=0;give<=need;give++) {
                int dc=give && real, ds=give-dc, N=need-give;
                int available=holes[i+1]-N, T=tasks[i+1];
                if(available<0) continue;
                int v0=v+give*(i-1);
                for(int own=full?0:center-dc;own<=center-dc;own++)
                    for(int stop=0;stop<=canStop;stop++) {
                        int cnt=1+stop;
                        for(int x=0;x<=min(a,cnt);x++) {
                            int a1=a-x+stop*l,k0=a+l-x;
                            int b0=b+own-cnt+x;
                            int minm=max(0,-available-b0);
                            for(int y=0;y<=(i==D?0:cnt);y++) {
                                int K=k0+y;
                                if(K>T) break;
                                int maxm=min(C-ds,T-K-b0);
                                int extra=stop*3+(y==2);
                                int dis=(stop && x<cnt)?2:0;
                                for(int m=minm;m<=maxm;m++) {
                                    int fee=v0+p[m+ds]+extra-(m>0?dis:0);
                                    if(i==D) {if(fee<=budget) answer=min(answer,fee);}
                                    else save(i,a1,K,b0+m,N,fee);
                                }
                            }
                        }
                    }
            }
        }
        advance();
    }
    // No side edges from i through j. The next projection is a station or t.
    void corridor(int i,int j) {
#ifdef ROBOT_TEST
        ++batches;
#endif
        int first=i,r=j-i+1;
        while(first<=j && !h[line[first]]) first++;
        int sum=0;
        for(int u=i;u<=j;u++) sum+=h[line[u]];
        // Cost of the b-walk only depends on min(a,r), b, and
        // the donation mode, not on l or the incoming price.
        int stride=2*n+1;
        V cache;
        if(r>=8 && cur.size()>=64) cache.assign(3*(r+1)*stride,-1);
        for(auto [a,l,b,need,v]:cur) for(int give=0;give<=int(need && first<=j);give++) {
            int A=max(a-r,0),B=b+sum+(i==1&&need&&!h[line[i]])-give-r+min(a,r);
            int z=min(a,r-1);
            int cost=v+give*(first-1)+l*(r-1)+z*a-z*(z+1)/2;
            int slot=((need+give)*(r+1)+min(a,r))*stride+b+n;
            int w=cache.empty()?-1:cache[slot];
            if(w<0) {
                w=0;
                int q=b;
                for(int u=i;u<j;u++) {
                    int c=(h[line[u]] || (u==1 && need))-(give && u==first);
                    q+=c-1+(u-i<a);
                    w+=abs(q);
                }
                if(!cache.empty()) cache[slot]=w;
            }
            cost+=w;
            int lim=min(r,tasks[j+1]-A-l-max(0,B));
            if(max(0,-B)+need-give>holes[j+1]) continue;
            for(int y=0;y<=lim;y++) {
                int val=cost+y*(y-1)/2;
                if(budget<INF && val+lower(j,A+l+y,B)>budget) break;
                save(j,A,A+l+y,B,need-give,val);
            }
        }
        advance();
    }
    int run() {
        if(!h[s]) return -1;
        path(s,-1);
        D=len(line)-1;
        if(all_of(line.begin(),line.end(),[&](int u){return h[u];})) return D;
        side.resize(D+1);
        tasks.resize(D+2);holes.resize(D+2);
        for(int i=D;i>=0;i--) {
            for(int u:g[line[i]]) if((!i || u!=line[i-1]) && (i==D || u!=line[i+1]))
                collect(side[i],u,line[i],1);
            tasks[i]=tasks[i+1]+1+(i<D && side[i].size());
            holes[i]=holes[i+1]+h[line[i]]+side[i].count();
        }
        Kmax=tasks[1];Hmax=holes[1];stride=Kmax+Hmax+1;
        where.assign(2*(Kmax+1)*stride,-1);
        // Exact lower bounds: even all possible tasks / holes cannot
        // transport an outstanding unit faster than these suffix capacities.
        if(n>=80 && !full) {
            taskLB.assign(D+1,V(n+1));
            holeLB.assign(D+1,V(n+1));
            for(int i=D-1;i>=0;i--) {
                int T=tasks[i+1]-tasks[i+2],H=holes[i+1]-holes[i+2]+(i==0);
                for(int q=1;q<=n;q++) {
                    taskLB[i][q]=q+taskLB[i+1][max(0,q-T)];
                    holeLB[i][q]=q+holeLB[i+1][max(0,q-H)];
                }
            }
        }
        // Optional linear price limits followed by unlimited exact fallback.
        budget=(n>=80 && !full)?n:INF;
        for(;;) {
            entries();
            for(int i=1;i<=D && !cur.empty();) {
                if(i==D || side[i].size() || full) station(i++);
                else {
                    int j=i;
                    while(j+1<D && !side[j+1].size()) j++;
                    corridor(i,j);
                    if(n>=80 && !full && i==1 && j>=n/8 && !cur.empty() &&
                       ((lowTry<2 && budget==24*n)||(highTry<3 && budget==INF))) {
                        int best=INF;
                        for(auto z:cur) {
                            int k=z.a+z.l;
                            best=min(best,z.val+lower(j,k,z.b)-k-abs(z.b));
                        }
                        bool high=(budget==INF);
                        int trial=high?highTry:lowTry;
                        int delta=trial==0?n:(trial==1?3*n/2:3*n);
                        int bound=max(high?max(24*n+1,lastHigh+n/2):max(6*n+1,lastLow+n/2),best+delta);
                        if(bound<budget-n/2) {
                            if(high) {++highTry;lastHigh=bound;}
                            else {++lowTry;lastLow=bound;}
                            budget=bound;
                            int c=0;
                            for(auto z:cur) {
                                int k=z.a+z.l;
                                if(z.val+lower(j,k,z.b)-k-abs(z.b)<=budget)
                                    cur[c++]=z;
                            }
                            cur.resize(c);
                        }
                    }
                    i=j+1;
                }
            }
            if(answer<INF || budget==INF) break;
#ifdef ROBOT_TEST
            ++fallback;
#endif
            budget=(budget==n)?6*n:(budget==6*n||budget<24*n?24*n:INF);
        }
        return answer==INF?-1:answer+D;
    }
};
}
#ifndef ROBOT_TEST
int main() {
    using namespace std;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n,s,t;
    while(cin>>n>>s>>t) {
        robot::Graph g(n);
        robot::V h(n);
        for(int i=0,m;i<n;i++) {
            cin>>h[i]>>m;
            g[i].resize(m);
            for(int& v:g[i]) cin>>v;
        }
        int ans=robot::Solver(g,h,s,t).run();
        if(ans<0) cout<<"No solution!\n";
        else cout<<ans<<'\n';
    }
}
#endif
