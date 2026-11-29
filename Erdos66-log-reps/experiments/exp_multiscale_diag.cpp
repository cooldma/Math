/*
 * Fast C++17 diagnostic comparing minimax optimization of
 *   max_{n in I} |r_A(n) - c * log(n)| / (c * log(n))
 * across 4 regimes for growing N in {256, 512, 1024, 2048, 4096}:
 *   (A) Cyclic Z/NZ (target c*log(N))
 *   (B) Dyadic [N/2, N] (target c*log(n))
 *   (C) Power-width [sqrt(N), N] (target c*log(n))
 *   (D) Full prefix [16, N] (target c*log(n))
 *
 * Also computes for every best set found:
 *   - max|e|/(c*log n), RMS(e)/sqrt(c*log n)
 *   - empirical kurtosis kappa_4 = E[e^4] / (E[e^2])^2  (Gaussian = 3.0, Uniform = 1.8)
 *   - Fourier peak ratio max_{k != 0} |F(k)| / sqrt(|A|)
 *   - 4-term additive energy E(A) / E(A_rand)
 */

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

constexpr double PI = 3.14159265358979323846;

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 88172645463325252ULL) {}
    inline uint64_t next() {
        uint64_t x = s;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        return s = x;
    }
    inline double uniform() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
    inline int randint(int n) { return (int)(next() % (uint64_t)n); }
};

struct Result {
    double best_max_rel;
    double best_max_abs;
    double rms_over_sqrt_mu;
    double kurtosis;
    double fourier_peak_ratio;
    int card;
    int min_r, max_r;
};

// Optimize A subset [0, N-1] using smooth LogSumExp / L^p + direct minimax SA
Result run_sa(int N, int lo, int hi, bool cyclic, double c, int steps, uint64_t seed) {
    XorShift64 rng(seed);
    std::vector<uint8_t> inA(N, 0);
    std::vector<int> elems;
    std::vector<int> pos_in_elems(N, -1);

    // Initialize with Erdős 1956 probabilities
    double alpha = std::sqrt(c / PI);
    for (int a = 0; a < N; ++a) {
        double p;
        if (cyclic) {
            p = std::sqrt(c * std::log((double)N) / (double)N);
        } else {
            if (a < 2) p = (a == 1 ? 0.5 : 0.0);
            else p = std::min(0.95, alpha * std::sqrt(std::log((double)a) / (double)a));
        }
        if (rng.uniform() < p) {
            inA[a] = 1;
            pos_in_elems[a] = (int)elems.size();
            elems.push_back(a);
        }
    }

    int Rsz = cyclic ? N : (2 * N);
    std::vector<int> r(Rsz, 0);
    for (int x : elems) {
        for (int y : elems) {
            int s = cyclic ? ((x + y) % N) : (x + y);
            r[s]++;
        }
    }

    std::vector<double> targ(Rsz, 0.0);
    for (int n = lo; n <= hi; ++n) {
        targ[n] = cyclic ? (c * std::log((double)N)) : (c * std::log((double)n));
    }

    // Objective: sum_{n=lo}^hi exp(beta * |r[n] - targ[n]| / targ[n])
    // Use high p-norm: sum (|r[n] - targ[n]| / targ[n])^p with p = 10
    const int P = 10;
    auto term_cost = [&](int n, int rval) -> double {
        double d = std::abs((double)rval - targ[n]) / targ[n];
        double d2 = d * d;
        double d4 = d2 * d2;
        return d4 * d4 * d2; // d^10
    };

    double cur_obj = 0.0;
    double best_max_rel = 1e9;
    std::vector<uint8_t> bestA = inA;
    for (int n = lo; n <= hi; ++n) cur_obj += term_cost(n, r[n]);

    auto eval_max_rel = [&]() -> double {
        double mx = 0.0;
        for (int n = lo; n <= hi; ++n) {
            double rel = std::abs((double)r[n] - targ[n]) / targ[n];
            if (rel > mx) mx = rel;
        }
        return mx;
    };
    best_max_rel = eval_max_rel();

    // Temperature schedule relative to cur_obj
    double T0 = std::max(1e-6, cur_obj * 0.05);
    double T1 = std::max(1e-12, cur_obj * 1e-6);

    // Scratch buffer for affected sums
    std::vector<int> touched;
    touched.reserve(elems.size() + 16);

    for (int step = 0; step < steps; ++step) {
        double frac = (double)step / (double)steps;
        double T = T0 * std::pow(T1 / T0, frac);

        // Pick a candidate x to toggle (50% random in [0, N-1], 50% targeted at worst n)
        int x;
        if ((step & 1) == 0) {
            x = rng.randint(N);
        } else {
            // Find an active high-error n by sampling 16 random n in [lo, hi]
            int worst_n = lo + rng.randint(hi - lo + 1);
            double worst_err = (double)r[worst_n] - targ[worst_n];
            double worst_abs = std::abs(worst_err) / targ[worst_n];
            for (int t = 0; t < 15; ++t) {
                int cand = lo + rng.randint(hi - lo + 1);
                double e = (double)r[cand] - targ[cand];
                double a = std::abs(e) / targ[cand];
                if (a > worst_abs) {
                    worst_abs = a;
                    worst_err = e;
                    worst_n = cand;
                }
            }
            if (worst_err > 0 && !elems.empty()) {
                // Try removing a partner contributing to worst_n
                int tries = 8;
                x = elems[rng.randint((int)elems.size())];
                for (int t = 0; t < tries; ++t) {
                    int a = elems[rng.randint((int)elems.size())];
                    int b = cyclic ? ((worst_n - a + N) % N) : (worst_n - a);
                    if (b >= 0 && b < N && inA[b]) {
                        x = a;
                        break;
                    }
                }
            } else if (!elems.empty()) {
                // Try adding partner b = worst_n - a for random a in A
                int a = elems[rng.randint((int)elems.size())];
                int b = cyclic ? ((worst_n - a + N) % N) : (worst_n - a);
                if (b >= 0 && b < N && !inA[b]) x = b;
                else x = rng.randint(N);
            } else {
                x = rng.randint(N);
            }
        }

        int delta = inA[x] ? -1 : +1;
        // Compute delta_obj
        double d_obj = 0.0;
        if (delta == +1) {
            // Adding x: for each y in elems, s = x+y increases by 2; s = 2x increases by 1
            for (int y : elems) {
                int s = cyclic ? ((x + y) % N) : (x + y);
                if (s >= lo && s <= hi) {
                    d_obj += term_cost(s, r[s] + 2) - term_cost(s, r[s]);
                }
            }
            int s2 = cyclic ? ((2 * x) % N) : (2 * x);
            // Note: in cyclic mode, 2x could equal x+y if y=x, impossible since x not in elems!
            if (s2 >= lo && s2 <= hi) {
                d_obj += term_cost(s2, r[s2] + 1) - term_cost(s2, r[s2]);
            }
        } else {
            // Removing x: for each y in elems (y != x), s = x+y decreases by 2; s = 2x decreases by 1
            for (int y : elems) {
                if (y == x) continue;
                int s = cyclic ? ((x + y) % N) : (x + y);
                if (s >= lo && s <= hi) {
                    d_obj += term_cost(s, r[s] - 2) - term_cost(s, r[s]);
                }
            }
            int s2 = cyclic ? ((2 * x) % N) : (2 * x);
            if (s2 >= lo && s2 <= hi) {
                d_obj += term_cost(s2, r[s2] - 1) - term_cost(s2, r[s2]);
            }
        }

        if (d_obj <= 0.0 || rng.uniform() < std::exp(-d_obj / T)) {
            cur_obj += d_obj;
            if (delta == +1) {
                for (int y : elems) {
                    int s = cyclic ? ((x + y) % N) : (x + y);
                    r[s] += 2;
                }
                int s2 = cyclic ? ((2 * x) % N) : (2 * x);
                r[s2] += 1;
                inA[x] = 1;
                pos_in_elems[x] = (int)elems.size();
                elems.push_back(x);
            } else {
                for (int y : elems) {
                    if (y == x) continue;
                    int s = cyclic ? ((x + y) % N) : (x + y);
                    r[s] -= 2;
                }
                int s2 = cyclic ? ((2 * x) % N) : (2 * x);
                r[s2] -= 1;
                inA[x] = 0;
                int idx = pos_in_elems[x];
                int last = elems.back();
                elems[idx] = last;
                pos_in_elems[last] = idx;
                elems.pop_back();
                pos_in_elems[x] = -1;
            }

            if ((step & 255) == 0 || d_obj < 0.0) {
                double mr = eval_max_rel();
                if (mr < best_max_rel) {
                    best_max_rel = mr;
                    bestA = inA;
                }
            }
        }
    }

    // Recompute exact stats on bestA
    std::vector<int> best_elems;
    for (int a = 0; a < N; ++a) if (bestA[a]) best_elems.push_back(a);
    std::fill(r.begin(), r.end(), 0);
    for (int x : best_elems) {
        for (int y : best_elems) {
            int s = cyclic ? ((x + y) % N) : (x + y);
            r[s]++;
        }
    }

    double sum_e2 = 0.0, sum_e4 = 0.0, sum_e2_norm = 0.0;
    double max_abs = 0.0, max_rel = 0.0;
    int min_r = 1e9, max_r = -1;
    int cnt = hi - lo + 1;
    for (int n = lo; n <= hi; ++n) {
        double e = (double)r[n] - targ[n];
        double rel = std::abs(e) / targ[n];
        if (rel > max_rel) max_rel = rel;
        if (std::abs(e) > max_abs) max_abs = std::abs(e);
        if (r[n] < min_r) min_r = r[n];
        if (r[n] > max_r) max_r = r[n];
        double en = e / std::sqrt(targ[n]);
        sum_e2 += e * e;
        sum_e4 += e * e * e * e;
        sum_e2_norm += en * en;
    }
    double e2 = sum_e2 / cnt;
    double e4 = sum_e4 / cnt;
    double kurtosis = (e2 > 1e-12) ? (e4 / (e2 * e2)) : 0.0;

    // Exact DFT peak max_{1 <= k < N} |sum_{a in best_elems} e^{-2pi i k a / N}| / sqrt(|A|)
    double max_f = 0.0;
    int M = (int)best_elems.size();
    double invN = 2.0 * PI / (double)N;
    for (int k = 1; k <= N / 2; ++k) {
        double re = 0.0, im = 0.0;
        double ang = invN * k;
        for (int a : best_elems) {
            double th = ang * a;
            re += std::cos(th);
            im += std::sin(th);
        }
        double mag = std::sqrt(re * re + im * im);
        if (mag > max_f) max_f = mag;
    }
    double f_ratio = (M > 0) ? (max_f / std::sqrt((double)M)) : 0.0;

    return {max_rel, max_abs, std::sqrt(sum_e2_norm / cnt), kurtosis, f_ratio, M, min_r, max_r};
}

int main() {
    double c = 2.0;
    std::cout << std::fixed << std::setprecision(4);
    std::cout << "Multiscale Minimax SA Diagnostic (c = " << c << ")\n";
    std::cout << "Regime         |    N |  |A| | max|e|/mu | RMS/sqrt(mu) | kurt(e) | max|F|/sqrt|A| | [min_r, max_r]\n";
    std::cout << "---------------+------+------+-----------+--------------+---------+----------------+---------------\n";

    for (int N : {256, 512, 1024, 2048}) {
        int steps = (N <= 512) ? 150000 : ((N == 1024) ? 120000 : 80000);
        struct Spec { std::string name; int lo, hi; bool cyc; };
        int sqN = std::max(16, (int)std::round(std::sqrt((double)N)));
        std::vector<Spec> specs = {
            {"Cyclic Z/NZ",    0,     N - 1, true},
            {"Dyadic [N/2,N]", N / 2, N - 1, false},
            {"Power [sqN,N]",  sqN,   N - 1, false},
            {"Prefix [16,N]",  16,    N - 1, false},
        };
        for (size_t idx = 0; idx < specs.size(); ++idx) {
            auto &sp = specs[idx];
            Result best = {1e9, 0, 0, 0, 0, 0, 0, 0};
            // Run 2 restarts, keep best
            for (int r = 0; r < 2; ++r) {
                Result res = run_sa(N, sp.lo, sp.hi, sp.cyc, c, steps, 10007ULL * N + 97ULL * idx + r);
                if (res.best_max_rel < best.best_max_rel) best = res;
            }
            std::cout << std::left << std::setw(14) << sp.name << " | "
                      << std::right << std::setw(4) << N << " | "
                      << std::setw(4) << best.card << " | "
                      << std::setw(9) << best.best_max_rel << " | "
                      << std::setw(12) << best.rms_over_sqrt_mu << " | "
                      << std::setw(7) << best.kurtosis << " | "
                      << std::setw(14) << best.fourier_peak_ratio << " | ["
                      << std::setw(2) << best.min_r << ", " << std::setw(2) << best.max_r << "]\n";
        }
        std::cout << "---------------+------+------+-----------+--------------+---------+----------------+---------------\n";
    }
    return 0;
}
