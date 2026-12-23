// Independent direct voxel audit of the eleven-network polycube.
// Build with g++ -std=c++17 -O3 volume.cpp -o volume && ./volume
// Uses about 810 MiB RAM. No inputs or nonstandard libraries.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Build with assertions enabled.
#endif
using namespace std;
using P = array<int,3>;
using U = uint32_t;
using W = uint64_t;
constexpr U L=726, M=2*L+6;
constexpr W N=W(L)*L*L, V=W(M)*M*M;
static_assert(V< 4294967296ULL);
struct Bits {
    vector<W> b;
    Bits(W n): b((n+63)/64) {}
    bool operator[](U i)const {return (b[i/64]>>(i%64))&1;}
    bool put(U i) { W &w=b[i/64], mask=W(1)<<(i%64); bool old=bool(w&mask); w|=mask; return old; }
    void clear(U i) { b[i/64]&=~(W(1)<<(i%64)); }
};
struct Rep { P b; char mode; P w; };
const Rep table[] = {
    {{0,0,0},'O',{-1,-1,-1}}, {{0,0,1},'x',{0,0,1}},
    {{0,0,2},'x',{0,0,1}}, {{0,1,1},'z',{0,1,1}},
    {{0,1,2},'z',{-1,-1,-1}}, {{0,1,3},'y',{0,1,-1}},
    {{0,2,2},'F',{-1,-1,-1}}, {{1,1,1},'O',{-1,-1,-1}},
    {{1,1,2},'z',{-1,-1,-1}}, {{1,2,2},'y',{-1,-1,-1}},
    {{2,2,2},'O',{-1,-1,-1}}
};
struct Rule {char mode; P w;};
Rule R[6][6][6]={};
void initialize() {
    P perm={0,1,2};
    do {
        int sig=1;
        for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(perm[i]<perm[j])sig*=-1;
        for(int a:{-1,1})for(int b:{-1,1}) {
            P signs={a,b,a*b*sig};
            for(auto r:table){
                P pos,w;
                char mode=r.mode;
                for(int i=0;i<3;i++){
                    int j=perm[i];
                    pos[i]=signs[i]==1?r.b[j]:5-r.b[j];
                    w[i]=r.w[j]*signs[i];
                    if(r.mode=='x'+j)mode='x'+i;
                }
                Rule& d=R[pos[0]][pos[1]][pos[2]];
                assert(!d.mode||(d.mode==mode&&d.w==w));
                d={mode,w};
            }
        }
    }while(next_permutation(perm.begin(),perm.end()));
}
inline U id(U x,U y,U z,U m){return (x*m+y)*m+z;}
inline U id(const P& x){return id(x[0],x[1],x[2],M);}
int main(){
    initialize();
    Bits tile(V);
    unsigned long long count=0;
    {
        Bits partition(N);
        for(int x=0;x<int(L);x++)for(int y=0;y<int(L);y++)for(int z=0;z<int(L);z++){
            auto& r=R[(x%66)/11][(y%66)/11][(z%66)/11];
            assert(r.mode);
            int t=((x/66-5)*r.w[0]+(y/66-5)*r.w[1]+(z/66-5)*r.w[2]+22)%11;
            int required;
            if(r.mode=='O')required=0;
            else if(r.mode=='F')required=5;
            else {
                int d=r.mode=='x'?x:(r.mode=='y'?y:z);
                required=d%66<33?10-(d%11):d%11;
            }
            if(t!=required)continue;
            count++;
            for(int j=0;j<11;j++)
                assert(!partition.put(id((x+66*j)%L,(y+132*j)%L,(z+264*j)%L,L)));
            for(int n=0;n<7;n++)
                assert(!tile.put(id(x+3+L*(n>>2),y+3+L*((n>>1)&1),z+3+L*(n&1),M)));
        }
        for(U k=0;k<N;k++)assert(partition[k]);
        assert(count==34787016ULL&&count*11==N);
        cout<<"Node cubes "<<count<<". Exactly one owner in all "<<N<<" period cells.\n"<<flush;
    }
    // Port table in the order -x,+x,-y,+y,-z,+z. Dashes here denote absent entries.
    const string ports[7][6]={
        {"10+-","-","1-0+","-","2+-0","-"},
        {"10--","-","1+0+","-","-","2-+0"},
        {"10++","-","-","2+0-","1--0","-"},
        {"20-+","10-+","-","1-0-","-","1++0"},
        {"-","20-+","1-0-","-","1++0","-"},
        {"-","10++","2+0-","1+0-","-","1--0"},
        {"-","10--","-","1+0+","2-+0","2-+0"}
    };
    set<U> tips;
    struct Socket{P bottom,dir;};
    vector<Socket> holes;
    U edits=0;
    for(int n=0;n<7;n++)for(int d=0;d<6;d++){
        string s=ports[n][d];
        if(s=="-") continue;
        int h=s[0]-'0';
        P dir={},m={},delta={},plus={},minus={};
        assert(h==1||h==2);
        dir[d/2]=d%2?1:-1;
        for(int i=0;i<3;i++){
            m[i]=3+726*((n>>(2-i))&1)+363*(1+dir[i]);
            delta[i]=s[i+1]=='+'?1:(s[i+1]=='-'?-1:0);
            assert((dir[i]==0)==(delta[i]!=0));
        }
        for(int j=1;j<=h;j++){
            for(int i=0;i<3;i++){
                int off=(delta[i]+dir[i]*(2*j-1)-1)/2;
                plus[i]=m[i]+off;
                minus[i]=m[i]-1-off;
            }
            assert(tile[id(minus)]&&!tile[id(plus)]);
            tile.clear(id(minus));
            assert(!tile.put(id(plus)));
            edits++;
        }
        holes.push_back({minus,dir});
        assert(tips.insert(id(plus)).second);
    }
    assert(tips.size()==24&&edits==32);
    for(auto [x,d]:holes){
        for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++)for(int k=-1;k<=1;k++){
            if(i*d[0]+j*d[1]+k*d[2]>0||(!i&&!j&&!k))continue;
            assert(tile[id(x[0]+i,x[1]+j,x[2]+k,M)]);
        }
    }
    cout<<"All 24 socket bottoms and 32 exchanges passed.\n"<<flush;
    // A grid edge incident to precisely two opposite occupied quadrants.
    U corner=id(729-694,729-716,729-698,M);
    assert(!tile[corner]&&tile[corner+M*M]&&tile[corner+M]&&!tile[corner+M*M+M]);
    cout<<"Nonmanifold boundary edge at (-693,-715,z), -698 < z < -697.\n"<<flush;
    // A one-cell vacant exterior collar ensures each index is safe.
    Bits seen(V);
    deque<U> todo;
    todo.push_back(*tips.begin());
    seen.put(todo.front());
    array<W,7> degree={};
    W reached=0;
    P lo={int(M),int(M),int(M)},hi={0,0,0};
    while(!todo.empty()){
        U k=todo.front();todo.pop_front();
        reached++;
        P coord={int(k/(M*M)),int((k/M)%M),int(k%M)};
        for(int i=0;i<3;i++){
            assert(coord[i]>=1&&coord[i]<=int(M)-2);
            lo[i]=min(lo[i],coord[i]);hi[i]=max(hi[i],coord[i]);
        }
        int h=0;
        for(U a:{k+1,k-1,k+M,k-M,k+M*M,k-M*M}){
            if(!tile[a])continue;
            h++;
            if(!seen.put(a))todo.push_back(a);
        }
        degree[h]++;
        if(h==1)assert(tips.erase(k)==1);
    }
    assert(tips.empty()&&degree[1]==24&&degree[0]==0);
    assert(reached==count*7&&seen.b==tile.b);
    for(int i=0;i<3;i++)assert(lo[i]==1&&hi[i]==int(M)-2);
    cout<<"One face component, "<<reached<<" cubes. Lower corners range from -728 to 727 in each direction.\n";
    for(int j=0;j<=6;j++)cout<<"degree "<<j<<": "<<degree[j]<<'\n';
}
