// Finite rank and Hessian certificates for How Many Numbers Must Survive?
// g++ -std=c++17 -O3 check_coordinates.cpp -o /tmp/check_coordinates
// leancap-run /tmp/check_coordinates
//
// The rows are coefficients of evaluations or logarithmic derivatives.
// Each asserted rank is certified by a nonzero minor modulo a prime.
// Kernel vectors use unit pivots so they also lift over the local ring.

#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

namespace {
using Row = std::vector<int>;
using Rows = std::vector<Row>;
constexpr int prime = 1000003;

int mul(int a, int b) {
    return static_cast<int>((1LL*a*b) % prime);
}

int power(int a, int k) {
    int result = 1;
    while (k) {
        if (k & 1) result = mul(result, a);
        a = mul(a, a);
        k >>= 1;
    }
    return result;
}

struct System {
    int n;
    int rank = 0;
    Rows pivots;

    explicit System(int width) : n(width), pivots(width) {}

    void push(Row row) {
        assert(int(row.size()) == n);
        for (int i = 0; i < n; ++i) {
            if (!row[i]) continue;
            if (pivots[i].empty()) {
                int c = power(row[i], prime-2);
                for (int j = i; j < n; ++j) row[j] = mul(row[j], c);
                assert(row[i] == 1);
                pivots[i] = std::move(row);
                ++rank;
                return;
            }
            const int c = prime-row[i];
            for (int j = i; j < n; ++j)
                row[j] = (row[j]+1LL*c*pivots[i][j]) % prime;
            assert(row[i] == 0);
        }
    }

    Row kernel() const {
        int free = 0;
        while (free < n && !pivots[free].empty()) ++free;
        assert(free < n);
        Row v(n);
        v[free] = 1;
        for (int j = n-1; j >= 0; --j) {
            if (pivots[j].empty()) continue;
            for (int k = j+1; k < n; ++k)
                v[j] = (v[j]+mul(prime-pivots[j][k], v[k])) % prime;
        }
        return v;
    }
};

struct Problem {
    std::string name;
    int base;
    bool odd, jet, constant;
};

Rows monomials(int n, const Problem& p) {
    Rows result;
    int limit = 1;
    for (int i = 0; i < n; ++i) limit *= p.base;
    for (int code = !p.constant; code < limit; ++code) {
        int k = code, total = 0;
        Row alpha;
        for (int i = 0; i < n; ++i) {
            alpha.push_back(k % p.base);
            total += alpha.back();
            k /= p.base;
        }
        if (p.base == 2 || total % 2 == p.odd) result.push_back(alpha);
    }
    return result;
}

Row values(const Rows& A, int n, int i) {
    Row v(A.size(), 1);
    for (int j = 0; j < n; ++j) {
        int x = power(2, power(i*n+j+1, 5));
        assert(x != 0);
        for (int a = 0; a < int(A.size()); ++a)
            for (int b = 0; b < A[a][j]; ++b) v[a] = mul(v[a], x);
    }
    return v;
}

void check_hessian(const Rows& A, const System& system, int n, int s) {
    const Row c = system.kernel();
    // Recompute every gradient independently on the solved coefficients.
    Rows H(n, Row(n));
    for (int i = 0; i < s; ++i) {
        auto v = values(A, n, i);
        Row gradient(n);
        for (int a = 0; a < int(A.size()); ++a) {
            int weight = mul(v[a], c[a]);
            for (int j = 0; j < n; ++j) {
                int t = weight*A[a][j];
                gradient[j] = (gradient[j]+t) % prime;
                if (i == 0)
                    for (int k = 0; k < n; ++k)
                        H[j][k] = (H[j][k]+t*A[a][k]) % prime;
            }
        }
        assert(gradient == Row(n));
    }
    System hess(n);
    for (auto& row : H) hess.push(row);
    assert(hess.rank == n);
    std::cout << "  Hessian at s=" << s << " rank " << hess.rank;
}

void verify(int n, const Problem& p) {
    Rows A = monomials(n, p);
    int N = int(A.size()), d = n+p.jet;
    int strict = (N-1)/d;
    System system(N);
    std::cout << p.name << " n=" << n << " N=" << N;
    for (int i = 0; i < (N+d-1)/d; ++i) {
        auto v = values(A, n, i);
        for (int j = 0; j < n; ++j) {
            Row row(N);
            for (int k = 0; k < N; ++k) row[k] = mul(A[k][j], v[k]);
            system.push(std::move(row));
        }
        if (p.jet) system.push(std::move(v));
        int s = i+1;
        assert(system.rank == std::min(N, s*d));
        if (s >= N/d)
            std::cout << "  s=" << s << " rank " << system.rank;
        if (!p.jet && n >= 3 && s == strict) check_hessian(A, system, n, s);
    }
    std::cout << '\n';
}
}

int main() {
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
    for (int k = 2; k*k <= prime; ++k) assert(prime%k != 0);
    const Problem tests[] = {
        {"D Boolean", 2, false, false, false},
        {"D even   ", 3, false, false, false},
        {"D odd    ", 3, true,  false, false},
        {"J even+  ", 3, false, true,  true },
        {"J odd    ", 3, true,  true,  false},
        {"J even   ", 3, false, true,  false},
    };
    for (const auto& p : tests)
        for (int n = 1; n <= (p.base == 2 ? 10 : 7); ++n) verify(n, p);
}
