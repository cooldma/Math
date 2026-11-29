// Targeted minimax local-search + SA optimizer comparing:
// (1) Prime cyclic group Z/pZ vs 2D group F_q^2 of comparable size N
// (2) Integer prefix [1, N] evaluating max_{n in [N/2, N]} |r_A(n) - c*log(n)|
// Uses targeted moves (picking elements incident to worst violated n) + random moves.

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct GroupOpt {
    int N, m;
    bool is_2d;
    int q; // if is_2d, N = q*q, element x encodes (x%q, x/q)
    double mu;
    vector<uint8_t> inA;
    vector<int> A;
    vector<int> r;

    GroupOpt(int N_, int m_, bool is_2d_ = false, int q_ = 0)
        : N(N_), m(m_), is_2d(is_2d_), q(q_), mu(double(m_) * m_ / N_), inA(N_, 0), r(N_, 0) {}

    inline int add_g(int a, int b) const {
        if (!is_2d) {
            int s = a + b;
            return (s >= N) ? (s - N) : s;
        } else {
            int x1 = a % q, y1 = a / q;
            int x2 = b % q, y2 = b / q;
            int xs = x1 + x2; if (xs >= q) xs -= q;
            int ys = y1 + y2; if (ys >= q) ys -= q;
            return xs + ys * q;
        }
    }

    inline int sub_g(int a, int b) const {
        if (!is_2d) {
            int s = a - b;
            return (s < 0) ? (s + N) : s;
        } else {
            int x1 = a % q, y1 = a / q;
            int x2 = b % q, y2 = b / q;
            int xs = x1 - x2; if (xs < 0) xs += q;
            int ys = y1 - y2; if (ys < 0) ys += q;
            return xs + ys * q;
        }
    }

    void init_random(mt19937_64& rng) {
        fill(inA.begin(), inA.end(), 0);
        A.clear();
        vector<int> perm(N);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < m; ++i) {
            inA[perm[i]] = 1;
            A.push_back(perm[i]);
        }
        recompute_r();
    }

    void recompute_r() {
        fill(r.begin(), r.end(), 0);
        for (int a : A)
            for (int b : A)
                r[add_g(a, b)]++;
    }

    double max_err() const {
        double mx = 0;
        for (int n = 0; n < N; ++n) mx = max(mx, fabs(r[n] - mu));
        return mx;
    }

    double rms_err() const {
        double s2 = 0;
        for (int n = 0; n < N; ++n) { double d = r[n] - mu; s2 += d * d; }
        return sqrt(s2 / N);
    }

    void optimize(int steps, mt19937_64& rng) {
        // Minimize sum_n |r[n] - mu|^p with increasing p (4 -> 8 -> 16 -> 24)
        // plus explicit hard minimax check.
        int maxR = max(500, int(6 * mu) + 200);
        vector<double> pen(maxR);
        double cur_p = 4.0;
        auto rebuild_pen = [&](double p_exp) {
            double scale = max(1.0, sqrt(mu));
            for (int k = 0; k < maxR; ++k) {
                double d = fabs(k - mu) / scale;
                pen[k] = pow(d, p_exp);
            }
        };
        rebuild_pen(cur_p);
        double cur_obj = 0;
        for (int n = 0; n < N; ++n) cur_obj += pen[min(r[n], maxR - 1)];

        double best_max = max_err();
        double best_rms = rms_err();
        vector<int> best_A = A;

        vector<int> touched;
        touched.reserve(4 * m + 16);
        vector<int> delta(N, 0);
        uniform_real_distribution<double> U(0.0, 1.0);

        // Cache worst high and worst low periodically
        int worst_hi = 0, worst_lo = 0;
        auto refresh_worst = [&]() {
            worst_hi = 0; worst_lo = 0;
            for (int n = 1; n < N; ++n) {
                if (r[n] > r[worst_hi]) worst_hi = n;
                if (r[n] < r[worst_lo]) worst_lo = n;
            }
        };
        refresh_worst();

        for (int step = 0; step < steps; ++step) {
            if (step > 0 && step % (steps / 8) == 0) {
                double frac = double(step) / steps;
                cur_p = 4.0 + 16.0 * frac; // 4 -> 20
                rebuild_pen(cur_p);
                cur_obj = 0;
                for (int n = 0; n < N; ++n) cur_obj += pen[min(r[n], maxR - 1)];
            }
            if ((step & 15) == 0) refresh_worst();

            int idx, u, v;
            // 50% targeted moves, 50% random moves
            if ((step & 1) == 0) {
                // Pick u involved in worst_hi if possible
                idx = -1;
                for (int tries = 0; tries < 12; ++tries) {
                    int cand = rng() % m;
                    int a = A[cand];
                    int b = sub_g(worst_hi, a);
                    if (inA[b]) { idx = cand; break; }
                }
                if (idx < 0) idx = rng() % m;
                u = A[idx];

                // Pick v that helps worst_lo
                v = -1;
                for (int tries = 0; tries < 12; ++tries) {
                    int a = A[rng() % m];
                    int cand_v = sub_g(worst_lo, a);
                    if (!inA[cand_v] && cand_v != u) { v = cand_v; break; }
                }
                if (v < 0) {
                    v = rng() % N;
                    while (inA[v]) v = rng() % N;
                }
            } else {
                idx = rng() % m;
                u = A[idx];
                v = rng() % N;
                while (inA[v]) v = rng() % N;
            }

            touched.clear();
            auto add_d = [&](int pos, int d) {
                if (delta[pos] == 0) touched.push_back(pos);
                delta[pos] += d;
            };
            for (int a : A) {
                if (a == u) continue;
                add_d(add_g(a, u), -2);
                add_d(add_g(a, v), +2);
            }
            add_d(add_g(u, u), -1);
            add_d(add_g(v, v), +1);

            double d_obj = 0;
            for (int pos : touched) {
                if (delta[pos] == 0) continue;
                int ov = r[pos], nv = ov + delta[pos];
                d_obj += pen[min(nv, maxR - 1)] - pen[min(ov, maxR - 1)];
            }

            double frac = double(step) / steps;
            double temp = (0.3 * pow(0.002, frac)) * (cur_obj / N + 1e-9);
            bool accept = (d_obj <= 0.0) || (U(rng) < exp(-d_obj / temp));

            if (accept) {
                cur_obj += d_obj;
                inA[u] = 0; inA[v] = 1;
                A[idx] = v;
                for (int pos : touched) {
                    r[pos] += delta[pos];
                    delta[pos] = 0;
                }
                if ((step & 31) == 0) {
                    double mx = max_err();
                    double rm = rms_err();
                    if (mx < best_max - 1e-9 || (fabs(mx - best_max) < 1e-9 && rm < best_rms)) {
                        best_max = mx;
                        best_rms = rm;
                        best_A = A;
                    }
                }
            } else {
                for (int pos : touched) delta[pos] = 0;
            }
        }

        fill(inA.begin(), inA.end(), 0);
        A = best_A;
        for (int x : A) inA[x] = 1;
        recompute_r();
    }
};

// Also test integer prefix [1, N] evaluating max_{n in [N/2, N]} |r_A(n) - c*log(n)|
void run_prefix_greedy_and_opt(int N, double c_param, int opt_steps, mt19937_64& rng) {
    // Expected density w_k = sqrt(c / pi) * sqrt(log(k) / k) (for ordered pairs: pi * alpha^2 = c => alpha = sqrt(c/pi))
    // Wait: sum_{k=1}^{n-1} alpha^2 * log(n)/sqrt(k(n-k)) ~ pi * alpha^2 * log(n).
    double alpha = sqrt(c_param / acos(-1.0));
    vector<uint8_t> inA(N + 1, 0);
    vector<int> A;
    vector<int> r(N + 1, 0);

    // Initialize with random set matching density w_k
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int k = 1; k <= N; ++k) {
        double p = min(0.95, alpha * sqrt(log(double(k + 2)) / double(k)));
        if (U(rng) < p) {
            inA[k] = 1;
            A.push_back(k);
        }
    }
    for (int a : A)
        for (int b : A)
            if (a + b <= N) r[a + b]++;

    int L = N / 2;
    auto eval_stats = [&](double& mx, double& mx_rel, double& rms_rel) {
        mx = 0; mx_rel = 0;
        double s2 = 0;
        for (int n = L; n <= N; ++n) {
            double targ = c_param * log(double(n));
            double d = fabs(r[n] - targ);
            mx = max(mx, d);
            mx_rel = max(mx_rel, d / log(double(n)));
            s2 += (d * d) / log(double(n));
        }
        rms_rel = sqrt(s2 / (N - L + 1));
    };

    double r_mx, r_rel, r_rms;
    eval_stats(r_mx, r_rel, r_rms);

    // Local optimization: allow flip (add or remove k in [1, N]) minimizing sum_{n in [L,N]} ((r[n]-targ)/sqrt(targ))^p
    vector<double> targ(N + 1, 0.0);
    for (int n = L; n <= N; ++n) targ[n] = c_param * log(double(n));

    double cur_p = 8.0;
    auto cell_pen = [&](int n, int val) -> double {
        double d = fabs(val - targ[n]) / sqrt(targ[n]);
        return pow(d, cur_p);
    };
    double cur_obj = 0;
    for (int n = L; n <= N; ++n) cur_obj += cell_pen(n, r[n]);

    for (int step = 0; step < opt_steps; ++step) {
        if (step > 0 && step % (opt_steps / 4) == 0) {
            cur_p += 4.0;
            cur_obj = 0;
            for (int n = L; n <= N; ++n) cur_obj += cell_pen(n, r[n]);
        }
        // Pick a random k in [1, N] to flip, or targeted
        int k = 1 + (rng() % N);
        int dir = inA[k] ? -1 : +1;
        double d_obj = 0;
        // Changes at k + a for a in A (a != k): +2*dir; and at 2k: +dir
        for (int a : A) {
            if (a == k) continue;
            int s = a + k;
            if (s >= L && s <= N) {
                d_obj += cell_pen(s, r[s] + 2 * dir) - cell_pen(s, r[s]);
            }
        }
        int s2 = 2 * k;
        if (s2 >= L && s2 <= N) {
            d_obj += cell_pen(s2, r[s2] + dir) - cell_pen(s2, r[s2]);
        }

        double frac = double(step) / opt_steps;
        double temp = (0.2 * pow(0.005, frac)) * (cur_obj / (N - L + 1) + 1e-9);
        if (d_obj <= 0.0 || U(rng) < exp(-d_obj / temp)) {
            cur_obj += d_obj;
            for (int a : A) {
                if (a == k) continue;
                int s = a + k;
                if (s <= N) r[s] += 2 * dir;
            }
            if (2 * k <= N) r[2 * k] += dir;
            if (dir == +1) {
                inA[k] = 1;
                A.push_back(k);
            } else {
                inA[k] = 0;
                auto it = find(A.begin(), A.end(), k);
                *it = A.back();
                A.pop_back();
            }
        }
    }

    double o_mx, o_rel, o_rms;
    eval_stats(o_mx, o_rel, o_rms);
    printf("Prefix [1..%5d] c=%.1f |A|=%4zu | Rand: max/log=%.3f rms/sq=%.3f | Opt: max/log=%.3f max/sq=%.3f rms/sq=%.3f\n",
           N, c_param, A.size(), r_rel, r_rms, o_rel, o_mx / sqrt(c_param * log(double(N))), o_rms / sqrt(c_param));
    fflush(stdout);
}

int main() {
    mt19937_64 rng(12345);

    printf("=== Part 1: Z/pZ vs F_q^2 under IDENTICAL targeted minimax optimizer (c = 2.0) ===\n");
    vector<pair<int,int>> pairs = {{127, 11}, {283, 17}, {523, 23}, {967, 31}, {1693, 41}, {2809, 53}};
    // Note: 2809 = 53^2, compare with prime 2803
    vector<int> primes = {127, 283, 523, 967, 1693, 2803};
    vector<int> qs     = { 11,  17,  23,  31,   41,   53};
    double c_param = 2.0;
    for (size_t i = 0; i < primes.size(); ++i) {
        int p = primes[i], q = qs[i], N2 = q * q;
        int m1 = max(2, int(round(sqrt(c_param * p * log(double(p))))));
        int m2 = max(2, int(round(sqrt(c_param * N2 * log(double(N2))))));
        int steps = (p <= 600) ? 300000 : (p <= 1700 ? 200000 : 120000);

        GroupOpt g1(p, m1, false, 0);
        g1.init_random(rng);
        g1.optimize(steps, rng);

        GroupOpt g2(N2, m2, true, q);
        g2.init_random(rng);
        g2.optimize(steps, rng);

        printf("Z/%4dZ (mu=%5.2f): max/mu=%.3f max/sq=%.2f rms/sq=%.3f | F_%2d^2 (N=%4d, mu=%5.2f): max/mu=%.3f max/sq=%.2f rms/sq=%.3f\n",
               p, g1.mu, g1.max_err()/g1.mu, g1.max_err()/sqrt(g1.mu), g1.rms_err()/sqrt(g1.mu),
               q, N2, g2.mu, g2.max_err()/g2.mu, g2.max_err()/sqrt(g2.mu), g2.rms_err()/sqrt(g2.mu));
        fflush(stdout);
    }

    printf("\n=== Part 2: Z/pZ fixed mu = 16 as p grows ===\n");
    for (int p : {101, 211, 401, 809, 1601, 3203}) {
        int m = max(2, int(round(sqrt(16.0 * p))));
        int steps = (p <= 809) ? 250000 : 120000;
        GroupOpt g(p, m, false, 0);
        g.init_random(rng);
        double rmx = g.max_err();
        g.optimize(steps, rng);
        printf("Z/%4dZ m=%3d mu=%5.2f | Rand max=%.1f | Opt: [%2d,%2d] max=%.2f (%.2f*sq) rms/sq=%.3f\n",
               p, m, g.mu, rmx,
               *min_element(g.r.begin(), g.r.end()), *max_element(g.r.begin(), g.r.end()),
               g.max_err(), g.max_err()/sqrt(g.mu), g.rms_err()/sqrt(g.mu));
        fflush(stdout);
    }

    printf("\n=== Part 3: Integer prefix [1, N] with c = 2.0 ===\n");
    for (int N : {500, 1000, 2000, 4000, 8000}) {
        run_prefix_greedy_and_opt(N, 2.0, 250000, rng);
    }
    return 0;
}
