#define ROBOT_TEST
#include "solver.cpp"
#include <chrono>
#include <map>
#include <random>
#include <string>
#include <queue>
using namespace robot;
mt19937 rnd(277509);
int pick(int n){return rnd()%n;}
void edge(Graph& g,int u,int v) {g[u].push_back(v);g[v].push_back(u);}
void dump(const Graph& g,const V& h,int s,int t) {
    cerr<<g.size()<<' '<<s<<' '<<t<<'\n';
    for(int i=0;i<len(h);i++){
        cerr<<h[i]<<' '<<g[i].size();
        for(int u:g[i]) cerr<<' '<<u;
        cerr<<'\n';
    }
}
string code(const Graph& g,int u,int p) {
    vector<string> parts;
    for(int v:g[u]) if(v!=p) parts.push_back(code(g,v,u));
    sort(parts.begin(),parts.end());
    string r="(";
    for(auto& part:parts) r+=part;
    return r+")";
}
map<string,Graph> nextTrees(const map<string,Graph>& all) {
    map<string,Graph> out;
    for(auto& it:all) for(int u=0;u<(int)it.second.size();u++) {
        Graph g=it.second;
        g.emplace_back();
        edge(g,u,(int)g.size()-1);
        string k="z";
        for(int r=0;r<(int)g.size();r++) k=min(k,code(g,r,-1));
        out[k]=g;
    }
    return out;
}
// Real configuration = (robot, obstacle mask). All slides are reversible.
V bfs(const Graph& g,int t,int mask=-1) {
    int n=g.size(),S=1<<n;
    V d(n*S,-1),q;
    auto put=[&](int x,int m,int cost){
        int i=x*S+m;
        if(d[i]==-1) d[i]=cost,q.push_back(i);
    };
    if(mask==-1) {
        for(int m=0;m<S;m++) if(!(m>>t&1)) put(t,m,0);
    } else put(t,mask,0);
    for(int j=0;j<len(q);j++) {
        int id=q[j],r=id/S,m=id%S,c=d[id]+1;
        for(int x=0;x<n;x++) if(x==r || (m>>x&1))
            for(int y:g[x]) if(y!=r && !(m>>y&1)) {
                if(x==r) put(y,m,c);
                else put(r,m^(1<<x)^(1<<y),c);
            }
    }
    return d;
}
long long cases=0,no=0;
void check(const Graph& g,const V& h,int s,int t,int truth=-2) {
    int a=Solver(g,h,s,t).run(),b=Solver(g,h,s,t,true).run();
    if(a!=b || (truth!=-2 && a!=truth)) {
        cerr<<"fast "<<a<<" full "<<b<<" BFS "<<truth<<"\n";
        dump(g,h,s,t); exit(1);
    }
    cases++;no+=(a<0);
}
void exhaust(int limit) {
    map<string,Graph> level={{"()",Graph(1)}};
    for(int n=1;n<=limit;n++) {
        if(n>1) level=nextTrees(level);
        for(auto& it:level) for(int t=0;t<n;t++){
            auto& g=it.second;
            V dist=bfs(g,t),h(n);
            for(int m=0;m<(1<<n);m++){
                for(int i=0;i<n;i++) h[i]=!(m>>i&1);
                for(int s=0;s<n;s++) if(h[s]) check(g,h,s,t,dist[(s<<n)+m]);
            }
        }
        cout<<"n="<<n<<" trees="<<level.size()<<" cumulative="<<cases<<" impossible="<<no<<endl;
    }
}
Graph makeTree(int n,int type,int& s,int& t) {
    Graph g(n);
    int d=1+pick(n-1);
    if(type==1) d=n/2;
    if(type==2) d=1+pick(max(1,n/3));
    if(type==3) d=n*2/3;
    if(type==4) d=n-1;
    s=0;t=d;
    for(int i=1;i<=d;i++) edge(g,i,i-1);
    for(int i=d+1;i<n;i++) {
        int p=pick(i);
        if(type==1) p=i-d-1;
        if(type==2) p=(i==d+1 || pick(3)==0)?0:d+1+pick(i-d-1);
        if(type==3) p=pick(2)?d/3:2*d/3;
        if(type==5) p=pick(3)?0:pick(i);
        if(type==6) p=pick(2)?pick(d+1):0;
        if(type==7) p=(i-1)/2;
        edge(g,i,p);
    }
    if(type==7 || type==0) s=pick(n),t=pick(n);
    return g;
}
void randomCases(int count,bool exact) {
    for(int i=0;i<count;i++) {
        int n=exact?5+pick(9):14+pick(23),s,t;
        Graph g=makeTree(n,i%8,s,t);
        V h(n);
        int m=0,prob=15+pick(70);
        for(int j=0;j<n;j++) {
            h[j]=(j==s || pick(100)<prob);
            if(exact && !h[j]) m|=1<<j;
        }
        int ans=-2;
        if(exact) {
            V dist=bfs(g,s,m);
            for(int j=0;j<1<<n;j++) {
                int q=dist[(t<<n)+j];
                if(q>=0 && (ans<0 || q<ans)) ans=q;
            }
            if(ans==-2) ans=-1;
        }
        check(g,h,s,t,ans);
    }
    cout<<"seed=277509 exact="<<exact<<" cases="<<cases<<" impossible="<<no<<endl;
}
int main(int argc,char**argv) {
    if(argc!=3) return 2;
    int count=atoi(argv[2]);
    if(string(argv[1])=="all") exhaust(count);
    else if(string(argv[1])=="fixed") {
        int n,s,t;
        while(cin>>n>>s>>t){
            Graph g(n); V h(n);
            int mask=0;
            for(int i=0;i<n;i++) {
                int m; cin>>h[i]>>m; g[i].resize(m);
                for(int& x:g[i]) cin>>x;
                if(!h[i]) mask|=1<<i;
            }
            int z=bfs(g,t)[(s<<n)+mask];
            check(g,h,s,t,z);
            cout<<"fixed "<<cases<<" answer="<<z<<endl;
        }
    } else if(string(argv[1])=="target") {
        for(int z=0;z<count;z++){
            int n=24+pick(21),d=n/2;
            Graph g(n); V h(n);
            for(int i=1;i<=d;i++) edge(g,i,i-1);
            for(int i=d+1;i<n;i++) edge(g,i,pick(3)?pick(d):0);
            for(int i=1;i<n;i++) h[i]=pick(2);
            h[0]=1;
            check(g,h,0,d);
        }
        cout<<"seed=277509 targeted="<<cases<<" impossible="<<no<<endl;
    } else randomCases(count,string(argv[1])=="random");
    cout<<"corridor calls="<<Solver::batches<<" incoming labels dropped by gap="<<Row::discarded<<endl;
}
