// Compile with C++17. Input is the first case in validation/historical.in.
// Project code is used only for Row::add and DP comparisons. BFS has its own move model.
#include <algorithm>
#include <iostream>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#define ROBOT_TEST
#include "../../verified-591/FriendInitialized.cpp"
#define robot candidate
#include "../../debug-reviewed/P2775-debug-parser-safe.cpp"
#undef robot
#undef ROBOT_TEST

using namespace std;
void check(bool ok, const string& msg) {
    if (!ok) throw runtime_error(msg);
}

void examples() {
    int net = 0;
    for (int i=1; i<=3; ++i)
        net += abs((1<=i)+(3<=i)-(2<=i)-(4<=i));
    int cross = abs(1-4)+abs(3-2), ordered = abs(1-2)+abs(3-4);
    check(net==2 && ordered==net && cross==4, "matching");
    cout << "matching crossed=" << cross << " net=" << net << " ordered=" << ordered << '\n';

    robot::Row f(5,0,0);
    candidate::Row c{};
    c.reset(5,0,0,-1);
    auto minimum = [&]() {
        int a=100,b=100;
        for (int i=0; i<f.sz; ++i)
            if (f.v[i].a==2) a=min(a,f.v[i].val); // k=5 has only one central index.
        for (int i=0; i<c.count; ++i)
            if (c.avail[i]==2) b=min(b,c.price[i]);
        check(a==b,"row minima disagree");
        return a;
    };
    f.add(2,10,false); c.add(2,10);
    int before = minimum();
    f.add(3,9,false); c.add(3,9);
    int after = minimum();
    check(before==10 && after==100 && f.sz==1 && c.count==1 &&
          f.v[0].a==3 && f.v[0].val==9 && c.avail[0]==3 && c.price[0]==9,"row");
    cout << "both Row::add k=5 cap=100 middleMin=" << before << "->" << after
         << " active=[(3,9)] historical=10\n";
}

struct Board { int r, empty; }; // empty excludes the robot
struct State { Board b; int phase; };
enum Rule { Free, NoProbe, NoReturn };
struct Tree {
    int n,s,t;
    vector<vector<int>> adj;
    Board start;
    void read() {
        check(bool(cin>>n>>s>>t) && n==13 && s==4 && t==1,"expected historical #1");
        adj.resize(n);
        start={s,0};
        for (int i=0;i<n;++i) {
            int h,k;
            check(bool(cin>>h>>k) && (h==0 || h==1) && k>=0 && k<n,"input");
            check(i!=s || h==1,"invalid start");
            if (h && i!=s) start.empty |= 1<<i;
            for (int j=0;j<k;++j) {
                int v;
                check(bool(cin>>v) && 0<=v && v<n && v!=i,"edge");
                adj[i].push_back(v);
            }
        }
        int degree=0;
        for (int i=0;i<n;++i) for (int v:adj[i]) {
            check(count(adj[v].begin(),adj[v].end(),i)==1,"asymmetric edge");
            ++degree;
        }
        int seen=1<<s;
        for (int i=0;i<n;++i) for (int u=0;u<n;++u)
            if (seen & (1<<u)) for (int v:adj[u]) seen |= 1<<v;
        check(degree==2*n-2 && seen==(1<<n)-1,"tree");
    }
    int bfs(Rule rule) const {
        // phase 0: no robot move, 1: only 4->3, 2: prefix restriction discharged.
        auto key=[&](State z){return ((z.phase*n+z.b.r)<<n) | z.b.empty;};
        queue<State> q;
        vector<int> dist((3*n)<<n,-1);
        State init{start,rule==NoProbe ? 0:2};
        q.push(init); dist[key(init)]=0;
        int popped=0;
        while (!q.empty()) {
            State z=q.front(); q.pop(); ++popped;
            int d=dist[key(z)], r=z.b.r, e=z.b.empty;
            if (r==t) {
                cout << "BFS " << (rule==Free ? "free" : rule==NoProbe ? "no-first-probe" : "no-R3>4")
                     << " distance=" << d << " dequeued=" << popped << '\n';
                return d;
            }
            // For every true vacancy v, every non-vacant neighbor u can move into v.
            for (int v=0;v<n;++v) if (e & (1<<v))
                for (int u:adj[v]) if (!(e & (1<<u))) {
                    State next=z;
                    if (u==r) {
                        if (u==3 && v==4 && (rule==NoReturn || z.phase==1)) continue;
                        next.phase=(z.phase==0 && u==4 && v==3) ? 1:2;
                        next.b.r=v;
                    }
                    next.b.empty=e^(1<<u)^(1<<v);
                    int id=key(next);
                    if (dist[id]<0) {dist[id]=d+1; q.push(next);}
                }
        }
        return -1;
    }
    // Replay from occupied source to vacant target, independently of BFS.
    Board replay(Board b, const string& moves, int expected, bool forbidReturn) const {
        istringstream in(moves);
        string token;
        int steps=0;
        while (in>>token) {
            bool isRobot=token[0]=='R';
            istringstream item(token.substr(isRobot?1:0));
            int u,v; char arrow;
            check(bool(item>>u>>arrow>>v) && item.eof() && arrow=='>' &&
                  u>=0 && v>=0 && u<n && v<n,"bad token "+token);
            check(count(adj[u].begin(),adj[u].end(),v)==1 && b.r!=t &&
                  isRobot==(b.r==u) && !(b.empty & (1<<u)) && (b.empty & (1<<v)),
                  "illegal step "+token);
            check(!(forbidReturn && isRobot && u==3 && v==4),"forbidden robot return");
            b.empty=(b.empty | (1<<u)) & ~(1<<v);
            if (isRobot) b.r=v;
            ++steps;
        }
        check(steps==expected,"step count");
        return b;
    }
};

int main() {
    examples();
    Tree g;
    g.read();
    check(g.bfs(Free)==42,"unrestricted");
    check(g.bfs(NoProbe)==44,"no initial probe");
    check(g.bfs(NoReturn)==44,"no robot return");
    vector<int> h(g.n);
    for (int i=0;i<g.n;++i) h[i]=i==g.s || (g.start.empty & (1<<i));
    int f=robot::Solver(g.adj,h,g.s,g.t).run();
    int c=candidate::Solver(g.adj,h,g.s,g.t).run();
    check(f==42 && c==42,"unrestricted DP");
    cout << "historical #1 direct cores frozen=" << f << " parser-safe=" << c << '\n';
    Board p=g.replay(g.start,"1>11 12>1 10>12 9>10 3>9 R4>3 7>4 4>5 R3>4 R4>7 9>3",11,false);
    Board q=g.replay(g.start,"1>11 12>1 R4>5 7>4 10>12 9>10 3>9 4>3 R5>4 R4>7 3>4 9>3 4>5",13,true);
    check(p.r==7 && q.r==7 && p.empty==q.empty &&
          q.empty==((1<<0)|(1<<4)|(1<<6)|(1<<8)|(1<<9)),"splice");
    cout << "prefixes 11/13 meet: R=7 empty={0,4,6,8,9}\n";
    const string tail="3>4 5>6 6>0 0>8 4>5 5>6 6>0 10>9 2>10 9>3 3>4 4>5 5>6 10>9 9>3 3>4 4>5 "
                      "R7>4 R4>3 R3>9 R9>10 R10>2 12>10 1>12 10>9 9>3 12>10 10>9 R2>10 R10>12 R12>1";
    check(g.replay(p,tail,31,false).r==g.t && g.replay(q,tail,31,true).r==g.t,"finish");
    cout << "PASS witnesses 11+31=42 and 13+31=44; no R3>4 in 44\n";

    // Local star: s=0, w=1, a=2, b=3. Check the proposed transfer step by step.
    Tree star{4,0,-1,{{1,2,3},{0},{0},{0}},{0,(1<<1)|(1<<2)}};
    Board b=star.replay(star.start,"R0>2 3>0 0>1 R2>0 R0>3 1>0 0>2 R3>0",8,false);
    check(b.r==0 && b.empty==((1<<1)|(1<<3)),"8-step transfer");
    cout << "PASS 8-step transfer R=s empty={w,a}->{w,b}\n";
}
