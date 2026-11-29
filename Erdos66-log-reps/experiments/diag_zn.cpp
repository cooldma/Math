// Fast diagnostic for Erdős Problem #66 finite analog in Z/NZ:
// Minimize max_{n in Z/NZ} |r_A(n) - mu| where r_A(n) = (1_A * 1_A)(n),
// with |A| = m ~ sqrt(c * N * log(N)), mu = m^2 / N ~ c * log(N).
// Compares: (1) independent random, (2) greedy minimax construction,
// (3) simulated annealing / steepest-descent swap optimization.
// Also outputs empirical distribution of e(n) = r_A(n) - mu, RMS, max|e|,
// kurtosis, and Fourier spectrum flatness.

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct State {
    int N, m;
    double mu;
    vector<uint8_t> inA;
    vector<int> A;
    vector<int> r; // r[n] = |{(a,b) in A^2 : a+b == n mod N}|

    State(int N_, int m_) : N(N_), m(m_), mu(double(m_) * m_ / N_), inA(N_, 0), r(N_, 0) {}

    void init_random(mt19937_64& rng) {
        fill(inA.begin(), inA.end(), 0);
        fill(r.begin(), r.end(), 0);
        A.clear();
        vector<int> perm(N);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < m; ++i) {
            int x = perm[i];
            inA[x] = 1;
            A.push_back(x);
        }
        recompute_r();
    }

    void recompute_r() {
        fill(r.begin(), r.end(), 0);
        for (int a : A) {
            for (int b : A) {
                int s = a + b;
                if (s >= N) s -= N;
                r[s]++;
            }
        }
    }

    // Add element x (assumed not in A)
    void add_elem(int x) {
        for (int a : A) {
            int s = a + x;
            if (s >= N) s -= N;
            r[s] += 2;
        }
        int s2 = x + x;
        if (s2 >= N) s2 -= N;
        r[s2] += 1;
        inA[x] = 1;
        A.push_back(x);
    }

    // Remove element at index idx in A
    void rem_elem_idx(int idx) {
        int x = A[idx];
        A[idx] = A.back();
        A.pop_back();
        inA[x] = 0;
        for (int a : A) {
            int s = a + x;
            if (s >= N) s -= N;
            r[s] -= 2;
        }
        int s2 = x + x;
        if (s2 >= N) s2 -= N;
        r[s2] -= 1;
    }

    // Compute L_p-like smooth minimax objective: sum_n exp(beta * |r[n] - mu|)
    // or high even power sum_n (r[n] - mu)^p
    double max_err() const {
        double mx = 0.0;
        for (int n = 0; n < N; ++n) {
            double d = fabs(r[n] - mu);
            if (d > mx) mx = d;
        }
        return mx;
    }

    int min_r() const { return *min_element(r.begin(), r.end()); }
    int max_r() const { return *max_element(r.begin(), r.end()); }

    double rms_err() const {
        double s2 = 0.0;
        for (int n = 0; n < N; ++n) {
            double d = r[n] - mu;
            s2 += d * d;
        }
        return sqrt(s2 / N);
    }

    double kurtosis() const {
        double s2 = 0.0, s4 = 0.0;
        for (int n = 0; n < N; ++n) {
            double d = r[n] - mu;
            double d2 = d * d;
            s2 += d2;
            s4 += d2 * d2;
        }
        s2 /= N;
        s4 /= N;
        return s4 / (s2 * s2);
    }

    // Compute Fourier spectrum |F(xi)| stats via direct DFT (for N <= 4096)
    void fourier_stats(double& f_min, double& f_max, double& f_rms, double& f_flatness) const {
        const double PI = acos(-1.0);
        f_min = 1e18;
        f_max = 0.0;
        double sum2 = 0.0, sum4 = 0.0;
        for (int xi = 1; xi < N; ++xi) {
            double re = 0.0, im = 0.0;
            double step = -2.0 * PI * xi / N;
            for (int a : A) {
                double ang = step * a;
                re += cos(ang);
                im += sin(ang);
            }
            double mag2 = re * re + im * im;
            double mag = sqrt(mag2);
            if (mag < f_min) f_min = mag;
            if (mag > f_max) f_max = mag;
            sum2 += mag2;
            sum4 += mag2 * mag2;
        }
        f_rms = sqrt(sum2 / (N - 1));
        // Ratio of mean(|F|^4) / (mean(|F|^2))^2; 1.0 = perfectly flat (difference set)
        f_flatness = (sum4 / (N - 1)) / pow(sum2 / (N - 1), 2);
    }
};

// Optimize via local swap (remove u in A, add v not in A) minimizing high-power / exp penalty
void optimize_sa(State& st, int steps, double beta_start, double beta_end, mt19937_64& rng) {
    int N = st.N;
    double mu = st.mu;

    // Precompute exp penalty table for integer r in [0, 4*mu + 200]
    int maxR = max(500, int(6 * mu) + 200);
    vector<double> pen(maxR);
    auto build_pen = [&](double beta) {
        for (int k = 0; k < maxR; ++k) {
            double d = fabs(k - mu);
            // Smooth minimax: cosh(beta * (k - mu)) or exp(beta * d)
            pen[k] = exp(min(50.0, beta * d));
        }
    };

    double beta = beta_start;
    build_pen(beta);
    double cur_obj = 0.0;
    for (int n = 0; n < N; ++n) cur_obj += pen[min(st.r[n], maxR - 1)];

    // Track best state by max_err, tie-break by rms
    double best_max = st.max_err();
    double best_rms = st.rms_err();
    vector<int> best_A = st.A;

    vector<int> touched;
    touched.reserve(4 * st.m + 10);
    vector<int> delta(N, 0);

    for (int step = 0; step < steps; ++step) {
        if (step % 5000 == 0 && step > 0) {
            double frac = double(step) / steps;
            beta = beta_start * pow(beta_end / beta_start, frac);
            build_pen(beta);
            cur_obj = 0.0;
            for (int n = 0; n < N; ++n) cur_obj += pen[min(st.r[n], maxR - 1)];
        }

        int idx = rng() % st.m;
        int u = st.A[idx];
        int v = rng() % N;
        while (st.inA[v]) v = rng() % N;

        // Compute delta on r for swapping u -> v
        touched.clear();
        auto add_d = [&](int pos, int d) {
            if (delta[pos] == 0) touched.push_back(pos);
            delta[pos] += d;
        };

        for (int a : st.A) {
            if (a == u) continue;
            int s1 = a + u; if (s1 >= N) s1 -= N;
            int s2 = a + v; if (s2 >= N) s2 -= N;
            add_d(s1, -2);
            add_d(s2, +2);
        }
        int su2 = u + u; if (su2 >= N) su2 -= N;
        int sv2 = v + v; if (sv2 >= N) sv2 -= N;
        add_d(su2, -1);
        add_d(sv2, +1);

        double d_obj = 0.0;
        for (int pos : touched) {
            if (delta[pos] == 0) continue;
            int old_v = st.r[pos];
            int new_v = old_v + delta[pos];
            d_obj += pen[min(new_v, maxR - 1)] - pen[min(old_v, maxR - 1)];
        }

        // Greedy / low-temp acceptance
        double T = 1.0 * pow(0.001, double(step) / steps);
        bool accept = (d_obj <= 0.0);
        if (!accept) {
            double prob = exp(-d_obj / (T * cur_obj / N + 1e-12));
            uniform_real_distribution<double> U(0.0, 1.0);
            if (U(rng) < prob) accept = true;
        }

        if (accept) {
            cur_obj += d_obj;
            st.inA[u] = 0;
            st.inA[v] = 1;
            st.A[idx] = v;
            for (int pos : touched) {
                st.r[pos] += delta[pos];
                delta[pos] = 0;
            }
            if ((step & 63) == 0) {
                double mx = st.max_err();
                double rm = st.rms_err();
                if (mx < best_max - 1e-9 || (fabs(mx - best_max) < 1e-9 && rm < best_rms)) {
                    best_max = mx;
                    best_rms = rm;
                    best_A = st.A;
                }
            }
        } else {
            for (int pos : touched) delta[pos] = 0;
        }
    }

    // Restore best
    fill(st.inA.begin(), st.inA.end(), 0);
    st.A = best_A;
    for (int x : st.A) st.inA[x] = 1;
    st.recompute_r();
}

int main(int argc, char** argv) {
    double c_param = (argc > 1) ? atof(argv[1]) : 1.0;
    int steps = (argc > 2) ? atoi(argv[2]) : 100000;
    mt19937_64 rng(42);

    vector<int> Ns = {101, 211, 401, 809, 1601, 3203, 6421};
    printf("# Z/NZ Minimax Optimization: c = %.2f, steps = %d\n", c_param, steps);
    printf("%-6s %-5s %-6s | %-18s | %-28s | %-14s\n",
           "N", "m", "mu", "Random: max/mu", "Opt: [min,max] max/mu max/sqrt", "RMS/sq Kurt Flat");
    printf("-------------------------------------------------------------------------------------------------\n");

    for (int N : Ns) {
        double target_mu = c_param * log(double(N));
        int m = max(2, int(round(sqrt(target_mu * N))));
        State st(N, m);
        st.init_random(rng);
        double rand_max = st.max_err();
        double rand_rms = st.rms_err();

        // Scale steps slightly down for large N so total runtime is fast
        int cur_steps = (N <= 1601) ? steps : steps / (N / 1600);
        optimize_sa(st, cur_steps, 0.5 / sqrt(st.mu), 4.0 / sqrt(st.mu), rng);

        double opt_max = st.max_err();
        double opt_rms = st.rms_err();
        double kurt = st.kurtosis();
        double f_min = 0, f_max = 0, f_rms = 0, f_flat = 0;
        if (N <= 3300) {
            st.fourier_stats(f_min, f_max, f_rms, f_flat);
        }

        printf("%-6d %-5d %-6.2f | %5.2f (%4.2f*sq) | [%2d,%2d] %5.3f (%4.2f*sq) | %5.3f %5.2f %5.3f\n",
               N, m, st.mu,
               rand_max / st.mu, rand_max / sqrt(st.mu),
               st.min_r(), st.max_r(),
               opt_max / st.mu, opt_max / sqrt(st.mu),
               opt_rms / sqrt(st.mu), kurt, f_flat);
        fflush(stdout);
    }
    return 0;
}
