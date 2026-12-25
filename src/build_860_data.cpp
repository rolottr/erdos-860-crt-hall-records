#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <queue>
#include <random>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

vector<int> primes_up_to(int n) {
    vector<bool> s(n + 1, true);
    for (int i = 2; i * i <= n; i++)
        if (s[i]) for (int j = i * i; j <= n; j += i) s[j] = false;
    vector<int> p;
    for (int i = 2; i <= n; i++) if (s[i]) p.push_back(i);
    return p;
}

long long extgcd(long long a, long long b, long long& x, long long& y) {
    if (b == 0) { x = 1; y = 0; return a; }
    long long x1, y1; long long g = extgcd(b, a % b, x1, y1);
    x = y1; y = x1 - (a / b) * y1; return g;
}
long long modinv(long long a, long long m) {
    long long x, y; extgcd((a % m + m) % m, m, x, y);
    return (x % m + m) % m;
}

struct Dinic {
    struct Edge { int to, cap, rev; };
    vector<vector<Edge>> g; vector<int> lvl, it;
    Dinic(int n) : g(n), lvl(n), it(n) {}
    void add_edge(int u, int v, int cap) {
        g[u].push_back({v, cap, (int)g[v].size()});
        g[v].push_back({u, 0, (int)g[u].size() - 1});
    }
    bool bfs(int s, int t) {
        fill(lvl.begin(), lvl.end(), -1);
        queue<int> q; lvl[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto& e : g[u]) if (e.cap > 0 && lvl[e.to] < 0) { lvl[e.to] = lvl[u] + 1; q.push(e.to); }
        }
        return lvl[t] >= 0;
    }
    int dfs(int u, int t, int f) {
        if (u == t) return f;
        for (int& i = it[u]; i < (int)g[u].size(); i++) {
            auto& e = g[u][i];
            if (e.cap > 0 && lvl[e.to] == lvl[u] + 1) {
                int pushed = dfs(e.to, t, min(f, e.cap));
                if (pushed > 0) { e.cap -= pushed; g[e.to][e.rev].cap += pushed; return pushed; }
            }
        }
        return 0;
    }
    int maxflow(int s, int t) {
        int flow = 0;
        while (bfs(s, t)) { fill(it.begin(), it.end(), 0); while (int p = dfs(s, t, 1e9)) flow += p; }
        return flow;
    }
};

struct Witness {
    int n = 0, W = 0, S_sz = 0, T_sz = 0;
    string tag;
    vector<pair<int,int>> pairs; // (p, r) with r in 1..p
};

Witness eval_crt(int n, int W, const vector<int>& mods, const vector<int>& ss, int p_lo, int R, const vector<int>& all_p) {
    int k = mods.size();
    long long M = 1;
    for (int d : mods) M *= d;
    if (R - M + 1 < 1 || R - M + 1 <= W - k * p_lo) return {};
    vector<long long> e(k);
    for (int i = 0; i < k; i++) {
        long long Mi = M / mods[i];
        e[i] = (Mi * modinv(Mi, mods[i])) % M;
    }
    auto it0 = lower_bound(all_p.begin(), all_p.end(), p_lo);
    auto it1 = upper_bound(all_p.begin(), all_p.end(), n);
    int P = it1 - it0;
    if (P <= 0) return {};

    vector<pair<int,int>> cand_pr; cand_pr.reserve(P);
    vector<vector<int>> p_pts; p_pts.reserve(P);
    unordered_map<int, int> pt2id; pt2id.reserve(P * 2);
    int U = 0;
    for (auto it = it0; it != it1; ++it) {
        int p = *it;
        long long val = 0;
        for (int j = 0; j < k; j++) {
            long long rhs = (ss[j] - (long long)j * p) % mods[j];
            if (rhs < 0) rhs += mods[j];
            val = (val + rhs * e[j]) % M;
        }
        long long rem = (R - val) % M; if (rem < 0) rem += M;
        long long r = R - rem;
        if (r < 1 || r > p || r + (long long)k * p <= W) continue;
        vector<int> pts;
        for (long long x = r; x <= W; x += p) {
            auto f = pt2id.find((int)x);
            int id = (f == pt2id.end()) ? (pt2id[(int)x] = U++) : f->second;
            pts.push_back(id);
        }
        cand_pr.push_back({p, (int)r});
        p_pts.push_back(move(pts));
    }
    int m = p_pts.size();
    if (m == 0) return {};
    int SRC = m + U, SNK = m + U + 1;
    Dinic din(m + U + 2);
    for (int i = 0; i < m; i++) {
        din.add_edge(SRC, i, 1);
        for (int id : p_pts[i]) din.add_edge(i, m + id, 1000000);
    }
    for (int id = 0; id < U; id++) din.add_edge(m + id, SNK, 1);
    int mf = din.maxflow(SRC, SNK);
    int surp = m - mf;
    Witness w;
    if (surp > 0) {
        w.n = n; w.W = W;
        for (int i = 0; i < m; i++) if (din.lvl[i] >= 0) { w.S_sz++; w.pairs.push_back(cand_pr[i]); }
        for (int id = 0; id < U; id++) if (din.lvl[m + id] >= 0) w.T_sz++;
    }
    return w;
}

// Fast SA for small/medium primes n <= 503!
Witness search_small_sa(int n, const vector<int>& ps, int W, int restarts, int steps, uint64_t seed) {
    int P = ps.size();
    vector<vector<int>> need(P);
    for (int i = 0; i < P; i++) {
        int p = ps[i]; need[i].assign(p, 0);
        for (int j = 0; j < W; j++) need[i][j % p]++;
    }
    vector<vector<int>> rem(W, vector<int>(P));
    for (int j = 0; j < W; j++) for (int i = 0; i < P; i++) rem[j][i] = j % ps[i];

    mt19937_64 rng(seed);
    vector<uint8_t> inT(W, 0);
    vector<vector<int>> cnt(P);
    vector<int> cov_r_cnt(P, 0);

    for (int rep = 0; rep < restarts; rep++) {
        fill(inT.begin(), inT.end(), 0);
        for (int i = 0; i < P; i++) { cnt[i].assign(ps[i], 0); cov_r_cnt[i] = 0; }
        int cur_T = 0, cur_S = 0;
        auto toggle = [&](int j) {
            int d = inT[j] ? -1 : 1;
            inT[j] ^= 1; cur_T += d;
            const auto& rj = rem[j];
            for (int i = 0; i < P; i++) {
                int r = rj[i], nd = need[i][r];
                int oldc = cnt[i][r], newc = oldc + d;
                cnt[i][r] = newc;
                if (d == 1 && newc == nd) { if (cov_r_cnt[i] == 0) cur_S++; cov_r_cnt[i]++; }
                else if (d == -1 && oldc == nd) { cov_r_cnt[i]--; if (cov_r_cnt[i] == 0) cur_S--; }
            }
        };

        int p_idx = max(0, P - 1 - (int)(rng() % min(P, 20)));
        int p0 = ps[p_idx], min_nd = W / p0;
        vector<int> good_r;
        for (int r = 0; r < p0; r++) if (need[p_idx][r] == min_nd) good_r.push_back(r);
        int r0 = good_r[rng() % good_r.size()];
        for (int j = r0; j < W; j += p0) toggle(j);

        double temp = 1.5;
        for (int st = 0; st < steps; st++) {
            if (cur_S > cur_T) {
                Witness w; w.n = n; w.W = W; w.S_sz = cur_S; w.T_sz = cur_T;
                for (int i = 0; i < P; i++) if (cov_r_cnt[i] > 0) {
                    for (int r = 0; r < ps[i]; r++) if (cnt[i][r] == need[i][r]) { w.pairs.push_back({ps[i], r+1}); break; }
                }
                return w;
            }
            if (st % 200 == 0) temp = max(0.05, 1.5 * (1.0 - (double)st / steps));
            int mv = rng() % 100;
            if (mv < 65) {
                int i = (rng() % 3 != 0) ? max(0, P - 1 - (int)(rng() % min(P, max(15, P/2)))) : (int)(rng() % P);
                if (cov_r_cnt[i] > 0) continue;
                int p = ps[i], best_add = 1e9, best_r = -1, ties = 0;
                for (int r = 0; r < p; r++) {
                    int add = need[i][r] - cnt[i][r];
                    if (add < best_add) { best_add = add; best_r = r; ties = 1; }
                    else if (add == best_add) { ties++; if ((int)(rng() % ties) == 0) best_r = r; }
                }
                if (best_add > 3 && cur_T > 0) continue;
                int old_s = cur_S - cur_T;
                vector<int> added;
                for (int j = best_r; j < W; j += p) if (!inT[j]) { toggle(j); added.push_back(j); }
                int new_s = cur_S - cur_T;
                if (new_s < old_s && (cur_T > 60 || exp((double)(new_s - old_s) / temp) <= (double)(rng() % 100000) / 100000.0)) {
                    for (int j : added) toggle(j);
                }
            } else if (cur_T > 0) {
                vector<int> tlist; tlist.reserve(cur_T);
                for (int j = 0; j < W; j++) if (inT[j]) tlist.push_back(j);
                int j = tlist[rng() % tlist.size()];
                int old_s = cur_S - cur_T;
                toggle(j);
                int new_s = cur_S - cur_T;
                if (new_s < old_s && exp((double)(new_s - old_s) / temp) <= (double)(rng() % 100000) / 100000.0) toggle(j);
            }
        }
    }
    return {};
}

int main() {
    auto all_p = primes_up_to(1010000);
    vector<Witness> out;

    // 1) Baselines (101, 103, 107, 113) + ALL 70 consecutive open primes 131 <= n <= 503!
    vector<int> small_ns;
    for (int p : all_p) if (p >= 101 && p <= 503) small_ns.push_back(p);
    int cur_W = 212;
    for (int n : small_ns) {
        vector<int> ps;
        for (int p : all_p) if (p <= n && p >= n / 3) ps.push_back(p);
        Witness best;
        // Start from cur_W, also allow jumps!
        int W = cur_W;
        while (W <= 3 * n) {
            auto w = search_small_sa(n, ps, W, 120, 5000, 1000003ULL * n + W);
            if (w.S_sz > w.T_sz) { best = w; W++; }
            else {
                auto w2 = search_small_sa(n, ps, W, 350, 8000, 9999991ULL * n + W);
                if (w2.S_sz > w2.T_sz) { best = w2; W++; }
                else break;
            }
        }
        if (best.S_sz > best.T_sz) {
            cur_W = best.W;
            best.tag = (n <= 127) ? "baseline" : "small_prime";
            out.push_back(best);
            printf("SMALL n=%3d | h>=%4d (W=%4d, h/n=%.4f) |S|=%2d |T|=%2d\n", n, best.W+2, best.W, (double)(best.W+2)/n, best.S_sz, best.T_sz);
            fflush(stdout);
        }
    }

    // 2) Fine search for smallest prime breaking h(n) > 3n (scan 3600..3967 with dense shifts!)
    vector<vector<int>> t3 = {{4,15,7}, {4,7,15}, {1,15,28}, {1,28,15}, {1,21,20}, {1,35,12}, {5,12,7}, {3,20,7}};
    Witness best_3n;
    for (int n : all_p) {
        if (n < 3500 || n > 4000) continue;
        int W = 3 * n - 1;
        for (auto& d : t3) {
            int M = d[0]*d[1]*d[2];
            int p_lo = (W + M) / 4 + 1;
            if (p_lo >= n - 5) continue;
            for (int a = 0; a < d[0]; a++) {
                for (int b = 0; b < d[1]; b++) {
                    for (int c = 0; c < d[2]; c++) {
                        auto w = eval_crt(n, W, d, {a, b, c}, p_lo, p_lo, all_p);
                        if (w.S_sz > w.T_sz) { best_3n = w; best_3n.tag = "first_gt_3n"; break; }
                    }
                    if (best_3n.S_sz > 0) break;
                }
                if (best_3n.S_sz > 0) break;
            }
            if (best_3n.S_sz > 0) break;
        }
        if (best_3n.S_sz > 0) {
            printf("MILESTONE >3n: n=%d h>=%d (ratio=%.6f) |S|=%d |T|=%d\n", best_3n.n, best_3n.W+2, (double)(best_3n.W+2)/best_3n.n, best_3n.S_sz, best_3n.T_sz);
            fflush(stdout);
            out.push_back(best_3n);
            break;
        }
    }

    // 3) Smallest prime breaking h(n) > 3.5n!
    Witness best_35n;
    for (int n : all_p) {
        if (n < 10000 || n > 16000) continue;
        int W = (7 * n) / 2 - 1;
        for (auto& d : vector<vector<int>>{{4,15,7}, {1,15,28}, {6,7,25}, {4,7,15}}) {
            int M = d[0]*d[1]*d[2];
            int p_lo = (W + M) / 4 + 1;
            if (p_lo >= n - 5) continue;
            auto w = eval_crt(n, W, d, {0,0,0}, p_lo, p_lo, all_p);
            if (w.S_sz > w.T_sz) { best_35n = w; best_35n.tag = "first_gt_3.5n"; break; }
        }
        if (best_35n.S_sz > 0) {
            printf("MILESTONE >3.5n: n=%d h>=%d (ratio=%.6f) |S|=%d |T|=%d\n", best_35n.n, best_35n.W+2, (double)(best_35n.W+2)/best_35n.n, best_35n.S_sz, best_35n.T_sz);
            fflush(stdout);
            out.push_back(best_35n);
            break;
        }
    }

    // 4) Milestone > 3.8n (around n = 100,000 -> prime 99991 or 100003)
    for (int n : {50021, 100003, 200003}) {
        int W = (int)(3.8 * n) - 1;
        for (auto& d : vector<vector<int>>{{6,11,35}, {6,13,35}, {6,17,35}, {4,15,7}, {1,15,28}, {4,21,25}, {1,28,45}}) {
            int M = d[0]*d[1]*d[2];
            int p_lo = (W + M) / 4 + 1;
            if (p_lo >= n - 10) continue;
            auto w = eval_crt(n, W, d, {0,0,0}, p_lo, p_lo, all_p);
            if (w.S_sz > w.T_sz) {
                w.tag = "gt_3.8n";
                printf("MILESTONE >3.8n: n=%d h>=%d (ratio=%.6f) |S|=%d |T|=%d\n", w.n, w.W+2, (double)(w.W+2)/w.n, w.S_sz, w.T_sz);
                fflush(stdout);
                out.push_back(w);
                goto done38;
            }
        }
    }
    done38:;

    // 5) Smallest prime breaking h(n) > 4n (scan 570,000..580,000)!
    {
        vector<int> d = {1, 28, 55, 27};
        long long M = 1LL*d[0]*d[1]*d[2]*d[3];
        for (int n : all_p) {
            if (n < 565000 || n > 585000) continue;
            if (n % 1000 > 50) continue; // sample every ~1000 first to be fast
            int W = 4 * n - 1;
            int p_lo = (W + M) / 5 + 1;
            auto w = eval_crt(n, W, d, {0,0,0,0}, p_lo, p_lo, all_p);
            if (w.S_sz > w.T_sz) {
                w.tag = "first_gt_4n";
                printf("MILESTONE >4n: n=%d h>=%d (ratio=%.6f) |S|=%d |T|=%d\n", w.n, w.W+2, (double)(w.W+2)/w.n, w.S_sz, w.T_sz);
                fflush(stdout);
                out.push_back(w);
                break;
            }
        }
    }

    // 6) Peak ratio at n = 1,000,003 (> 4.34n!)
    {
        int n = 1000003;
        vector<int> d = {1, 28, 55, 27};
        long long M = 1LL*d[0]*d[1]*d[2]*d[3];
        // Binary search max W at n = 1,000,003!
        int lo = 4300000, hi = 4400000;
        Witness best;
        while (lo <= hi) {
            int mid = (lo + hi) / 2;
            int p_lo = (mid + M) / 5 + 1;
            auto w = eval_crt(n, mid, d, {0,0,0,0}, p_lo, p_lo, all_p);
            if (w.S_sz > w.T_sz) { best = w; lo = mid + 1; }
            else hi = mid - 1;
        }
        if (best.S_sz > 0) {
            best.tag = "peak_1e6";
            printf("MILESTONE PEAK 1e6: n=%d h>=%d (ratio=%.6f) |S|=%d |T|=%d\n", best.n, best.W+2, (double)(best.W+2)/best.n, best.S_sz, best.T_sz);
            fflush(stdout);
            out.push_back(best);
        }
    }

    // Write compact JSON file!
    FILE* f = fopen("data/witnesses_860.json", "w");
    fprintf(f, "[\n");
    for (size_t i = 0; i < out.size(); i++) {
        auto& w = out[i];
        fprintf(f, "  {\"tag\":\"%s\",\"n\":%d,\"W\":%d,\"h_lb\":%d,\"S_size\":%d,\"T_size\":%d,\"pairs\":[",
                w.tag.c_str(), w.n, w.W, w.W + 2, w.S_sz, w.T_sz);
        for (size_t j = 0; j < w.pairs.size(); j++) {
            fprintf(f, "[%d,%d]%s", w.pairs[j].first, w.pairs[j].second, (j + 1 < w.pairs.size()) ? "," : "");
        }
        fprintf(f, "]}%s\n", (i + 1 < out.size()) ? "," : "");
    }
    fprintf(f, "]\n");
    fclose(f);
    printf("SAVED %zu witnesses to witnesses_860.json\n", out.size());
    return 0;
}
