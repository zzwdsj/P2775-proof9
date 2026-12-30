// Standalone audit for the unchanged files. Compile with g++ -std=c++17 -O2.
#define ROBOT_TEST
#define robot frozen
#include "../verified-591/FriendInitialized.cpp"
#undef robot
#include "P2775-debug-fixed.cpp"
#include <array>
#include <fstream>
#include <random>
#include <string>
using namespace robot;
using Vac = array<int,3>;

void edge(Graph& g,int u,int v) {
    g[u].push_back(v);
    g[v].push_back(u);
}
void save(ostream& os,const Graph& g,const V& h,int s,int t) {
    os<<g.size()<<' '<<s<<' '<<t<<'\n';
    for(int i=0;i<len(h);++i) {
        os<<h[i]<<' '<<g[i].size();
        for(int v:g[i]) os<<' '<<v;
        os<<'\n';
    }
}

// Three real vacancies, excluding the robot. A move exchanges one vacancy
// with a neighboring object. Every goal configuration is a reverse BFS seed.
void board(int type) {
    const int n=40,s=39,t=type==0?10:(type==1?7:5);
    Graph g(n);
    for(int i=1;i<=t;i++) edge(g,i,i==1?s:i-1);
    int u=t+1;
    edge(g,s,0);
    edge(g,s,u++);
    for(int j=1;j<t;++j) if(type!=1 || j!=4) edge(g,j,u++);
    edge(g,t,u++);
    for(;u<s;++u) {
        int v=type==0?u-t-2:(type==1?(u%4==0?0:u-1):(u%3==0?t:1));
        edge(g,u,v);
    }
    const int width=n*(n-1)*(n-2)/6;
    auto key=[](int r,Vac h) {
        sort(h.begin(),h.end());
        return r*width+h[0]+h[1]*(h[1]-1)/2+h[2]*(h[2]-1)*(h[2]-2)/6;
    };
    struct Node{int r;Vac h;};
    vector<Node> q;
    V d(n*width,-1);
    auto push=[&](int r,Vac h,int c) {
        int& z=d[key(r,h)];
        if(z==-1) {z=c;q.push_back({r,h});}
    };
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)
        if(a!=t&&b!=t&&c!=t) push(t,{a,b,c},0);
    for(size_t i=0;i<q.size();++i) {
        auto [r,h]=q[i];
        int step=d[key(r,h)]+1;
        for(int j=0;j<3;++j) for(int v:g[h[j]]) {
            if(find(h.begin(),h.end(),v)!=h.end()) continue;
            Vac nh=h;nh[j]=v;
            push(r==v?h[j]:r,nh,step);
        }
    }
    int checked=0,no=0,maxCost=0,tries=0,miss=0,better=0;
    for(int a=0;a<s;a++)for(int b=a+1;b<s;b++)for(int c=b+1;c<s;c++) {
        int goal=d[key(s,{a,b,c})];
        V h(n);h[s]=h[a]=h[b]=h[c]=1;
        Solver dp(g,h,s,t);
        int ans=dp.run(),old=frozen::Solver(g,h,s,t,true).run();
        if(ans!=goal||old!=goal) {
            cerr<<"BFS="<<goal<<" fixed="<<ans<<" full="<<old<<endl;
            save(cerr,g,h,s,t);exit(1);
        }
        if(!dp.head.empty()&&dp.tasks[1]>dp.D) {
            ++tries;
            if(ans>=0&&dp.budget==INF) ++miss;
            if(dp.budget<INF&&ans<dp.budget+1+dp.D) ++better;
        }
        ++checked;no+=ans<0;maxCost=max(maxCost,ans);
    }
    cout<<"board="<<type<<" s="<<s<<" t="<<t<<" BFS_popped="<<q.size()
        <<" checked="<<checked<<" impossible="<<no<<" max="<<maxCost
        <<" trials="<<tries<<" recovered="<<miss<<" improved="<<better<<endl;
}

// Artificial capacity test only. No claim that such a tree exists.
void capacity() {
    constexpr int n=999,K=(n+2)/2,W=(3*n+4)/4+1;
    Graph g(n);V h(n);
    Solver dp(g,h,0,1);
    dp.where.resize(2*(n+1));dp.head.assign(n+1,-1);
    dp.best.resize(4*n+2);
    dp.suffix.resize(n);
    for(int i=0;i<n;++i) dp.suffix[i].assign(2*(n-i)-1,-1);
    dp.init.assign(6*(K+1)*(K+2)/2,INF);
    dp.base=-375;
    int rows=(K+1)*(2*W-K);
    for(int pass=0;pass<3;++pass) {
        for(int k=0;k<=K;k++) for(int need=0;need<2;need++)
            for(int x=0;x<W-k;x++) {
                int b=dp.base+x+need;
                int& z=dp.index(k,b,need);
                assert(z==-1);
                z=dp.rows.used;
                dp.rows.append(k,b,need,dp.head[k]);
                dp.head[k]=z;
                Row& r=dp.rows[z];
                for(int a=0;a<min(6,k+1);++a) r.add(a,a);
                if(k>=8) for(int a=k-2;a<=k;++a) r.add(a,a);
                if(k>=8) assert(r.count==9);
            }
        assert(dp.rows.used==rows);
        dp.advance();
        assert(dp.cur.used==rows&&dp.rows.used==0);
        for(auto& strip:dp.where) for(int x:strip) assert(x==-1);
    }
    size_t strips=0;
    for(auto& z:dp.where) strips+=z.capacity();
    cout<<"synthetic Row="<<sizeof(Row)<<" vector="<<sizeof(V)
        <<" Branches="<<sizeof(Branches)<<" Best="<<sizeof(Solver::Best)
        <<" State="<<sizeof(State)<<" Choice="<<sizeof(Solver::Choice)
        <<" ptr="<<sizeof(unique_ptr<Row[]>)<<" solver="<<sizeof(Solver)<<endl;
    cout<<"K="<<K<<" W="<<W<<" rows="<<rows<<" strips="<<strips
        <<" pages="<<dp.cur.pages.size()<<"+"<<dp.rows.pages.size()
        <<" pointer_caps="<<dp.cur.pages.capacity()<<"+"<<dp.rows.pages.capacity()
        <<" init="<<dp.init.capacity()<<" reset_passes=3"<<endl;
}

// Look for the first *trial* miss at the actual width. Verify every
// result against the frozen uncompressed transitions before reporting it.
void trialCheck() {
    mt19937 gen(27751231);
    int trials=0;
    for(int i=0;i<600;++i) {
        int n=40+8*(i/100),s=0,t=n/2+i%5;
        Graph g(n);
        V h(n);h[0]=1;
        for(int j=1;j<=t;++j) edge(g,j-1,j);
        for(int j=t+1;j<n;++j) {
            int v=j-t<=2?0:(j-t<=n/6?j-2:1+gen()%t);
            edge(g,j,v);
        }
        for(int j=2;j<n;++j) h[j]=gen()%100<(j>t?70:15+i%31);
        Solver dp(g,h,s,t);
        int z=dp.run(),u=frozen::Solver(g,h,s,t,true).run();
        if(z!=u) {
            cerr<<"fixed="<<z<<" full="<<u<<endl;
            save(cerr,g,h,s,t);exit(1);
        }
        if(dp.head.empty()||dp.tasks[1]==dp.D) continue;
        ++trials;
        if(z>=0&&(dp.budget==INF||z<dp.budget+1+dp.D)) {
            int old=frozen::Solver(g,h,s,t).run();
            assert(old==u);
            cout<<"seed=27751231 checked="<<i+1<<" trials="<<trials
                <<" n="<<n<<" trial="<<(dp.budget==INF?-1:dp.budget+1+dp.D)
                <<" final="<<z<<" frozen="<<old<<" full="<<u<<endl;
            ofstream f("logs/review-trial.in");
            save(f,g,h,s,t);assert(f.good());
            return;
        }
    }
    cout<<"seed=27751231 checked=600 trials="<<trials<<" no trial miss found"<<endl;
}

int main(int argc,char** argv) {
    if(argc!=2)return 2;
    string mode=argv[1];
    if(mode=="capacity") capacity();
    else if(mode=="board") for(int i=0;i<3;i++) board(i);
    else if(mode=="trial") trialCheck();
    else return 2;
}
