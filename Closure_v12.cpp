#include <cstdio>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <chrono>

using namespace std;
using Clock = chrono::steady_clock;

static const int N    = 12;
static const int NSQ  = N * N;
static const int MAXL = 64;
static const int INF  = 1 << 28;
static const int WINV = 1 << 24;

static const int WW[6] = {0, 1, 16, 250, 4000, 100000};

static const int DR[4] = {0, 1, 1, 1};
static const int DC[4] = {1, 0, 1, -1};

static int8_t   b[NSQ];
static int8_t   nearCnt[NSQ];
static uint64_t zk[NSQ][3];
static uint64_t hkey = 0;

static int   lineId[4][NSQ];
static uint8_t lineCells[MAXL][N];
static int8_t lineLen[MAXL];
static int   lineScore[MAXL][2];
static int   lineTotal[2];
static int   nLines = 0;
static int fourLines[MAXL], fours, occupied;

static int me = 1, opp = 2;

static Clock::time_point deadline;
static long long usedMs = 0;
static bool  aborted = false;
static long long nodes = 0;
static long long baseBudget = 1750;

static inline bool timeUp() {
    if (aborted) return true;
    if ((nodes & 255) != 0) return false;
    if (Clock::now() >= deadline) { aborted = true; return true; }
    return false;
}


// Each empty square has four 8-neighbour patterns, encoded in base 4.
// The centre is the hypothetical move. Only five-cell windows through it count.
struct Edge { int index, weight; };
static Edge edges[NSQ][32];
static int ne[NSQ], initCode[NSQ*4], code[NSQ*4];
struct Features { unsigned black, white; };
static Features feature[65536];
// Low 12 bits hold the quiet score. Each upper field counts threats
// across four directions without a carry into the next field.
static const unsigned THREE=1u<<12, FOUR=1u<<16, FIVE=1u<<20;

static unsigned classify(int us, int them) {
    us |= 16;
    int wins=0, pairs[5], np=0, merit=0;
    for(int i=0;i<5;++i){
        int w=31<<i;
        if(w&them) continue;
        int empty=w&~us;
        if(!empty) return FIVE;
        int k=__builtin_popcount((unsigned)empty);
        if(k==1) wins |= empty;
        if(k==2) pairs[np++]=empty;
        merit += k==2 ? 16 : (k==3 ? 5 : 1);
    }
    if(wins) return ((wins&(wins-1)) ? 2*FOUR : FOUR) + merit;
    // Two distinct pairs sharing a hole mean that filling it makes an open four.
    for(int i=0;i<np;++i) for(int j=0;j<i;++j)
        if(pairs[i]!=pairs[j] && (pairs[i]&pairs[j])) return THREE+merit;
    return merit;
}
static void initPatterns(){
    for(int t=0;t<65536;t++){
        int a=0,bits=0,x=t;
        for(int i=0;i<9;i++) if(i!=4){
            if(x&1) a|=1<<i;
            if(x&2) bits|=1<<i;
            x/=4;
        }
        feature[t]={classify(a,bits),classify(bits,a)};
    }
    for(int i=0;i<NSQ;i++) for(int d=0;d<4;d++){
        int wt=1;
        for(int s=-4;s<=4;s++) if(s){
            int r=i/N+s*DR[d], c=i%N+s*DC[d];
            if((unsigned)r<N && (unsigned)c<N){
                int j=r*N+c;
                edges[j][ne[j]++]={4*i+d,wt};
            } else {
                // Both colours block a window at the board edge.
                initCode[4*i+d]+=wt*3;
            }
            wt*=4;
        }
    }
}
static inline void updateCode(int m,int delta){
    for(int k=0;k<ne[m];k++){
        Edge e=edges[m][k];
        code[e.index]+=delta*e.weight;
    }
}

static inline Features at(int m){
    const int* a=code+4*m;
    Features x=feature[a[0]],y=feature[a[1]],z=feature[a[2]],w=feature[a[3]];
    return {x.black+y.black+z.black+w.black,x.white+y.white+z.white+w.white};
}
static constexpr int FORK_SCORE = 30000;
static inline int priority(unsigned f){
    int t=(f>>12)&15, h=(f>>16)&15;
    int score=f&4095;
    if(h>=2) return FORK_SCORE+score;
    if(h && t) return 8500+score;
    if(t>=2) return 4500+score;
    return score+h*950+t*210;
}

static void buildLines() {
    initPatterns();
    memset(lineId, -1, sizeof(lineId));
    nLines = 0;
    for (int d = 0; d < 4; ++d)
        for (int r = 0; r < N; ++r)
            for (int c = 0; c < N; ++c) {
                int pr = r - DR[d], pc = c - DC[d];
                if ((unsigned)pr < (unsigned)N && (unsigned)pc < (unsigned)N) continue;
                int rr = r, cc = c, k = 0;
                while ((unsigned)rr < (unsigned)N && (unsigned)cc < (unsigned)N && k < N) {
                    lineCells[nLines][k++] = (uint8_t)(rr * N + cc);
                    rr += DR[d]; cc += DC[d];
                }
                if (k >= 5) {
                    lineLen[nLines] = (int8_t)k;
                    for (int i = 0; i < k; ++i) lineId[d][(int)lineCells[nLines][i]] = nLines;
                    ++nLines;
                }
            }
}

static void initZobrist() {
    uint64_t s = 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < NSQ; ++i)
        for (int p = 0; p < 3; ++p) {
            s ^= s << 13; s ^= s >> 7; s ^= s << 17;
            zk[i][p] = s;
        }
}

static inline void calcLine(int lid) {
    const int L = lineLen[lid];
    const uint8_t* cs = lineCells[lid];
    int s1 = 0, s2 = 0, cnt = 0;
    for (int w = 0; w + 5 <= L; ++w) {
        int m1 = 0, m2 = 0;
        for (int i = 0; i < 5; ++i) {
            int8_t v = b[(int)cs[w + i]];
            if (v == 1) ++m1; else if (v == 2) ++m2;
        }
        cnt += (m1==4 && !m2) || (m2==4 && !m1);
        if (!m2) s1 += WW[m1];
        if (!m1) s2 += WW[m2];
    }
    fours += cnt-fourLines[lid];
    fourLines[lid]=cnt;
    lineScore[lid][0] = s1;
    lineScore[lid][1] = s2;
}

static inline void doPut(int idx, int p) {
    ++occupied;
    updateCode(idx,p);
    b[idx] = (int8_t)p;
    hkey ^= zk[idx][p];
    for (int d = 0; d < 4; ++d) {
        int lid = lineId[d][idx];
        if (lid < 0) continue;
        lineTotal[0] -= lineScore[lid][0];
        lineTotal[1] -= lineScore[lid][1];
        calcLine(lid);
        lineTotal[0] += lineScore[lid][0];
        lineTotal[1] += lineScore[lid][1];
    }
    int r = idx / N, c = idx - r * N;
    int r0 = r - 2 < 0 ? 0 : r - 2, r1 = r + 2 > N - 1 ? N - 1 : r + 2;
    int c0 = c - 2 < 0 ? 0 : c - 2, c1 = c + 2 > N - 1 ? N - 1 : c + 2;
    for (int rr = r0; rr <= r1; ++rr)
        for (int cc = c0; cc <= c1; ++cc) ++nearCnt[rr * N + cc];
}

static inline void doTake(int idx) {
    int p = b[idx];
    hkey ^= zk[idx][p];
    --occupied;
    updateCode(idx,-p);
    b[idx] = 0;
    for (int d = 0; d < 4; ++d) {
        int lid = lineId[d][idx];
        if (lid < 0) continue;
        lineTotal[0] -= lineScore[lid][0];
        lineTotal[1] -= lineScore[lid][1];
        calcLine(lid);
        lineTotal[0] += lineScore[lid][0];
        lineTotal[1] += lineScore[lid][1];
    }
    int r = idx / N, c = idx - r * N;
    int r0 = r - 2 < 0 ? 0 : r - 2, r1 = r + 2 > N - 1 ? N - 1 : r + 2;
    int c0 = c - 2 < 0 ? 0 : c - 2, c1 = c + 2 > N - 1 ? N - 1 : c + 2;
    for (int rr = r0; rr <= r1; ++rr)
        for (int cc = c0; cc <= c1; ++cc) --nearCnt[rr * N + cc];
}

static inline int evalFor(int p) {
    return (p == 1) ? lineTotal[0] - lineTotal[1] : lineTotal[1] - lineTotal[0];
}

struct Cand { int idx; int score; bool five; };

static inline int branchLimit(int ply) {
    if (ply <= 1) return 24;
    if (ply <= 3) return 18;
    if (ply <= 5) return 14;
    return 12;
}

static int genMoves(int p, int /*q*/, Cand* out, int cap, int ply, int ttMove) {
    Cand all[NSQ];
    int nAll = 0, fiveIdx = -1, fork=-1;
    int oppFive[8], nOppFive = 0;

    for (int i = 0; i < NSQ; ++i) {
        if (b[i] || nearCnt[i] == 0) continue;
        Features f=at(i);
        unsigned a=p==1?f.black:f.white, o=p==1?f.white:f.black;
        bool fm=a>=FIVE, fo=o>=FIVE;
        int atk=priority(a), def=priority(o);
        if (fm) fiveIdx = i;
        else if(a>=2*FOUR) fork=i;
        if (fo && nOppFive < 8) oppFive[nOppFive++] = i;
        int r = i / N, c = i - r * N;
        all[nAll].idx   = i;
        all[nAll].score = atk + def + 6 - (abs(r - 5) + abs(c - 5)) / 2;
        all[nAll].five  = fm;
        ++nAll;
    }

    if (nAll == 0) {
        for (int i = 0; i < NSQ; ++i)
            if (!b[i]) { out[0].idx = i; out[0].score = 0; out[0].five = false; return 1; }
        return 0;
    }
    if (fiveIdx >= 0) {
        out[0].idx = fiveIdx; out[0].score = 0; out[0].five = true;
        return 1;
    }
    // Two different winning squares cannot both be covered on the next turn.
    if(fork>=0 && !nOppFive){out[0]={fork,FORK_SCORE,false};return 1;}
    bool lost = false;
    if (nOppFive > 0) {
        if (nOppFive > 1) lost = true;
        else {
            out[0].idx = oppFive[0]; out[0].score = 0; out[0].five = false;
            return 1;
        }
    }

    if (ttMove >= 0)
        for (int i = 0; i < nAll; ++i)
            if (all[i].idx == ttMove) { all[i].score += 1 << 20; break; }

    int K = branchLimit(ply);
    if (K > cap) K = cap;
    if (nAll > K) {
        partial_sort(all, all + K, all + nAll,
                     [](const Cand& a, const Cand& b2) { return a.score > b2.score; });
        nAll = K;
    } else {
        sort(all, all + nAll, [](const Cand& a, const Cand& b2) { return a.score > b2.score; });
    }
    for (int i = 0; i < nAll; ++i) out[i] = all[i];
    return lost ? -1 : nAll;
}

struct TTE { uint64_t key; int32_t val; int16_t depth; uint8_t flag; uint8_t mv; };
static const int TT_BITS = 22;
static const int TT_SIZE = 1 << TT_BITS;
static const int TT_MASK = TT_SIZE - 1;
static TTE* tt = nullptr;
static inline void ttClear() { if (tt) memset(tt, 0, sizeof(TTE) * (size_t)TT_SIZE); }

static int fivePoints(int p, int* out, int cap) {
    if(!fours) return 0;
    int n = 0;
    for (int i = 0; i < NSQ && n < cap; ++i) {
        if (b[i] || nearCnt[i] == 0) continue;
        Features f=at(i);
        if ((p==1?f.black:f.white)>=FIVE) out[n++] = i;
    }
    return n;
}

static long long vcfNodes = 0, vcfLimit = 40000;

static bool vcf(int p, int depth, int& outMove) {
    if (depth <= 0) return false;
    if (++vcfNodes > vcfLimit) return false;
    if ((vcfNodes & 63) == 0 && Clock::now() >= deadline) { vcfLimit=0; return false; }

    int q = 3 - p;
    int myFP[24], opFP[24];
    if (fivePoints(p, myFP, 24) > 0) { outMove = myFP[0]; return true; }
    if (fivePoints(q, opFP, 24) > 0) return false;

    Cand all[NSQ];
    int nAll = 0;
    for (int i = 0; i < NSQ; ++i) {
        if (b[i] || nearCnt[i] == 0) continue;
        Features f=at(i);
        unsigned a=p==1?f.black:f.white;
        if(a<FOUR || a>=FIVE) continue;
        int v=priority(a);
        all[nAll].idx = i; all[nAll].score = v; all[nAll].five = false;
        ++nAll;
    }
    sort(all, all + nAll, [](const Cand& a, const Cand& b2) { return a.score > b2.score; });
    if (nAll > 12) nAll = 12;

    for (int i = 0; i < nAll; ++i) {
        int mv = all[i].idx;
        doPut(mv, p);
        int fp[24];
        int k = fivePoints(p, fp, 24);
        if (k == 0) { doTake(mv); continue; }
        if (k >= 2) { doTake(mv); outMove = mv; return true; }
        int blk = fp[0];
        int op[8];
        if (fivePoints(q, op, 8) > 0) { doTake(mv); continue; }
        doPut(blk, q);
        int sub;
        bool ok = vcf(p, depth - 1, sub);
        doTake(blk);
        doTake(mv);
        if (ok) { outMove = mv; return true; }
    }
    return false;
}

static int killer1[128], killer2[128];

static int search(int depth, int alpha, int beta, int p, int ply) {
    ++nodes;
    if (timeUp()) return 0;
    int q = 3 - p;
    if (depth <= 0) {
        if(occupied==NSQ) return 0;
        // Resolve immediate wins and forced blocks before static evaluation.
        int forced=-1, count=0;
        bool fork=false;
        int ourBest=0, theirBest=0;
        for(int i=0;i<NSQ;i++) if(!b[i] && nearCnt[i]){
            Features f=at(i);
            unsigned a=p==1?f.black:f.white, o=p==1?f.white:f.black;
            if(a>=FIVE) return WINV-ply;
            if(o>=FIVE){forced=i; ++count;}
            if(a>=2*FOUR) fork=true;
            if(a>=THREE) ourBest=max(ourBest,priority(a));
            if(o>=THREE) theirBest=max(theirBest,priority(o));
        }
        if(count>1) return -WINV+ply+1;
        if(!count && fork) return WINV-ply-2;
        if(!count) return evalFor(p) + min(ourBest,4000)/2 - min(theirBest,4000)/4;
        if(ply>=50) return evalFor(p);
        doPut(forced,p);
        int v=-search(0,-beta,-alpha,q,ply+1);
        doTake(forced);
        return v;
    }

    uint64_t key = hkey ^ (uint64_t)(p * 0x9E3779B97F4A7C15ULL);
    TTE& e = tt[key & TT_MASK];
    int ttMove = -1;
    if (e.key == key) {
        ttMove = e.mv;
        if (e.depth >= depth) {
            if (e.flag == 0) return e.val;
            if (e.flag == 1 && e.val > alpha) alpha = e.val;
            if (e.flag == 2 && e.val < beta)  beta  = e.val;
            if (alpha >= beta) return e.val;
        }
    }
    int a0 = alpha, b0 = beta;

    Cand mv[NSQ];
    int n = genMoves(p, q, mv, branchLimit(ply), ply, ttMove);
    if (n < 0) return -WINV + ply + 1;
    if (n == 0) return 0;

    if (n > 2) {
        int k1 = killer1[ply], k2 = killer2[ply];
        for (int i = 1; i < n; ++i)
            if (mv[i].idx == k1) { Cand t = mv[i]; for (int j = i; j > 0; --j) mv[j] = mv[j - 1]; mv[0] = t; break; }
        for (int i = 2; i < n; ++i)
            if (mv[i].idx == k2) { Cand t = mv[i]; for (int j = i; j > 1; --j) mv[j] = mv[j - 1]; mv[1] = t; break; }
    }

    int nextDepth = depth - 1;
    if(n==1 && mv[0].score==FORK_SCORE) return WINV-ply-2;
    if (n == 1 && ply < 40) nextDepth = depth;

    int best = -INF, bestMv = mv[0].idx;
    for (int i = 0; i < n; ++i) {
        int m = mv[i].idx;
        doPut(m, p);
        int v;
        if (mv[i].five) v = WINV - ply;
        else {
            int red = (depth >= 4 && i >= 4 && !fours && mv[i].score<950) ? 1 : 0;
            // Principal variation search: probe later moves with a narrow window.
            if(i==0) v=-search(nextDepth,-beta,-alpha,q,ply+1);
            else{
                v=-search(nextDepth-red,-alpha-1,-alpha,q,ply+1);
                if(!aborted && v>alpha && (red || v<beta))
                    v=-search(nextDepth,-beta,-alpha,q,ply+1);
            }
        }
        doTake(m);
        if (aborted) return 0;
        if (v > best) { best = v; bestMv = m; }
        if (v > alpha) alpha = v;
        if (alpha >= beta) {
            if (!mv[i].five && killer1[ply] != m) { killer2[ply] = killer1[ply]; killer1[ply] = m; }
            break;
        }
    }
    if (!aborted) {
        e.key = key; e.val = best; e.depth = (int16_t)depth;
        e.flag = (uint8_t)(best <= a0 ? 2 : (best >= b0 ? 1 : 0));
        e.mv = (uint8_t)bestMv;
    }
    return best;
}

struct BookEntry { int stones; int turn; int condIdx; int condColor; int mv; };
static const BookEntry BOOK[] = {

    {4, 1, -1, 0, 4 * N + 7},

    {5, 2, 4 * N + 4, 1, 4 * N + 5},
    {5, 2, 4 * N + 7, 1, 7 * N + 4},

    {6, 1, 7 * N + 4, 2, 3 * N + 8},
};

static int bookMove(int stones, int side) {
    // The four central stones are fixed. Match all five extra stones,
    // including colour, before using a tested defensive reply.
    if (side == 2 && stones == 7 && b[4*N+4]==1 && b[4*N+5]==2 && b[3*N+5]==1)
        return 4*N+7;
    if (side == 2 && stones == 9) {
        if (b[4*N+7]==1 && b[7*N+4]==2 && b[3*N+8]==1 &&
            b[2*N+9]==2 && b[7*N+7]==1) return 8*N+4;
        if (b[4*N+4]==1 && b[4*N+5]==2 && b[7*N+4]==1 && b[8*N+3]==2) {
            if (b[6*N+4]==1) return 5*N+4;
            if (b[5*N+3]==1) return 8*N+4;
            if (b[3*N+6]==1) return 4*N+6;
        }
    }
    for (const BookEntry& e : BOOK) {
        if (e.stones != stones || e.turn != side) continue;
        if (e.condIdx >= 0 && b[e.condIdx] != e.condColor) continue;
        if (b[e.mv] == 0) return e.mv;
    }
    return -1;
}

static int stonesOnBoard() { return occupied; }

static int chooseMove(int& outScore) {
    auto t0 = Clock::now();
    aborted = false;
    nodes = 0;
    for (int i = 0; i < 128; ++i) { killer1[i] = -1; killer2[i] = -1; }

    long long budget = baseBudget;
    if (usedMs > 80000)      budget = 220;
    else if (usedMs > 70000) budget = 450;
    else if (usedMs > 55000) budget = 900;
    // Reserve time even if the board fills. Reduce the cap only in long games.
    int turnsLeft = (NSQ - occupied + 1) / 2;
    if (turnsLeft > 0 && usedMs > 70000)
        budget = min(budget, max(15LL, (87500 - usedMs) / turnsLeft));
    deadline = t0 + chrono::milliseconds(budget);

    int stones = stonesOnBoard();
    Cand mv[NSQ];
    int n = genMoves(me, opp, mv, 24, 0, -1);

    outScore = 0;
    int best = n>0 ? mv[0].idx : -1;
    if (n < 0) {
        best = mv[0].idx;
        outScore = -WINV + 1;
    } else if (n == 1) {
        best = mv[0].idx;
        outScore = mv[0].five ? WINV : 0;
        if (mv[0].five) {
            usedMs += chrono::duration_cast<chrono::milliseconds>(Clock::now() - t0).count();
            return best;
        }
    } else {
        int bk = bookMove(stones, me);
        if (bk >= 0) {
            usedMs += chrono::duration_cast<chrono::milliseconds>(Clock::now() - t0).count();
            return bk;
        }

        vcfNodes = 0; vcfLimit = 40000;
        Clock::time_point saved = deadline;
        Clock::time_point vdl = t0 + chrono::milliseconds(budget * 3 / 10);
        if (vdl < deadline) deadline = vdl;
        int vcfMove;
        bool win = vcf(me, 10, vcfMove);
        deadline = saved;
        aborted = false;
        if (win) {
            usedMs += chrono::duration_cast<chrono::milliseconds>(Clock::now() - t0).count();
            outScore = WINV;
            return vcfMove;
        }

        int rootMoves[NSQ];
        int nRoot = n;
        for (int i = 0; i < n; ++i) rootMoves[i] = mv[i].idx;

        int prevScore = 0;
        bool havePrev = false;
        for (int d = 2; d <= 24; ++d) {
            int alpha, beta;
            if (!havePrev || d <= 3) { alpha = -INF; beta = INF; }
            else { alpha = prevScore - 350; beta = prevScore + 350; }
            int curBest = -1, curVal = -INF;
            for (int attempt = 0; attempt < 3; ++attempt) {
                int a0 = alpha, b0 = beta;
                curBest = -1; curVal = -INF;
                for (int i = 0; i < nRoot; ++i) {
                    int m = rootMoves[i];
                    doPut(m, me);
                    int v = -search(d - 1, -beta, -alpha, opp, 1);
                    doTake(m);
                    if (aborted) break;
                    if (v > curVal) { curVal = v; curBest = m; }
                    if (v > alpha) alpha = v;
                    if (alpha >= beta) break;
                }
                if (aborted || curBest < 0) break;
                if (curVal <= a0 && a0 > -INF) { alpha = -INF; beta = b0; continue; }
                if (curVal >= b0 && b0 < INF) { alpha = a0; beta = INF; continue; }
                break;
            }
            if (aborted || curBest < 0) break;
            prevScore = curVal; havePrev = true;
            best = curBest;
            outScore = curVal;
            for (int i = 0; i < nRoot; ++i)
                if (rootMoves[i] == curBest) {
                    for (int j = i; j > 0; --j) rootMoves[j] = rootMoves[j - 1];
                    rootMoves[0] = curBest;
                    break;
                }
            if (curVal >= WINV - 200 || curVal <= -WINV + 200) break;
            long long el = chrono::duration_cast<chrono::milliseconds>(Clock::now() - t0).count();
            if (el * 3 > budget) break;
        }

        if (best >= 0 && outScore < WINV - 200 && outScore > -WINV + 200) {
            long long el = chrono::duration_cast<chrono::milliseconds>(Clock::now() - t0).count();
            long long left = budget - el;
            if (left > 100) {
                Clock::time_point keep = deadline;
                deadline = Clock::now() + chrono::milliseconds(left - 20);
                vcfNodes = 0; vcfLimit = 60000;
                int vm = -1;
                bool win = vcf(me, 24, vm);
                deadline = keep;
                aborted = false;
                if (win) {
                    usedMs += chrono::duration_cast<chrono::milliseconds>(Clock::now() - t0).count();
                    outScore = WINV;
                    return vm;
                }
            }
        }
    }
    usedMs += chrono::duration_cast<chrono::milliseconds>(Clock::now() - t0).count();
    return best;
}

static void resetBoard() {
    occupied=fours=0;
    memset(fourLines,0,sizeof fourLines);
    memcpy(code,initCode,sizeof code);
    memset(b, 0, sizeof(b));
    memset(nearCnt, 0, sizeof(nearCnt));
    memset(lineScore, 0, sizeof(lineScore));
    lineTotal[0] = lineTotal[1] = 0;
    hkey = 0;
}

static void setupOpening() {
    doPut(5 * N + 5, 2);
    doPut(5 * N + 6, 1);
    doPut(6 * N + 5, 1);
    doPut(6 * N + 6, 2);
}

int main() {
    buildLines();
    initZobrist();
    tt = (TTE*)calloc((size_t)TT_SIZE, sizeof(TTE));
    if (!tt) return 1;

    char line[256];
    while (fgets(line, sizeof(line), stdin)) {
        if (!strncmp(line, "START", 5)) {
            int f = 1;
            sscanf(line + 5, "%d", &f);
            me = f; opp = 3 - f;
            usedMs = 0;
            resetBoard();
            setupOpening();
            ttClear();
            printf("OK\n"); fflush(stdout);
        } else if (!strncmp(line, "PLACE", 5)) {
            int x, y;
            if (sscanf(line + 5, "%d %d", &x, &y) == 2) {
                int idx = x * N + y;
                if ((unsigned)idx < (unsigned)NSQ && b[idx] == 0) doPut(idx, opp);
            }
        } else if (!strncmp(line, "TURN", 4)) {
            int sc = 0;
            int idx = chooseMove(sc);
            if (idx < 0 || idx >= NSQ || b[idx] != 0) {
                idx = -1;
                for (int i = 0; i < NSQ; ++i) if (!b[i]) { idx = i; break; }
            }
            if (idx < 0) { printf("0 0\n"); fflush(stdout); continue; }
            doPut(idx, me);
            printf("%d %d\n", idx / N, idx % N); fflush(stdout);
        } else if (!strncmp(line, "END", 3)) {

        }
    }
    return 0;
}
