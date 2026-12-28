// Exact finite exclusion for Three Strands (C++17).
// Build with -O3 -std=c++17, keep assertions.
// connected tricolored matching graphs through rank 18.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
constexpr int D = 18;
using Graph = array<unsigned char, D>;
struct Mat {
  U a[3][3];
};
Mat X[] = {{{{2, 1, 5}, {3, 2, 9}, {1, 1, 2}}},
           {{{9, 1, 9}, {1, 9, 7}, {3, 6, 4}}},
           {{{1, 7, 4}, {8, 2, 9}, {2, 6, 5}}}};
Mat extend(const Mat &a, int v, bool trans) {
  Mat c = {};
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      for (int k = 0; k < 3; k++)
        c.a[i][j] += a.a[i][k] * (trans ? X[v].a[j][k] : X[v].a[k][j]);
  return c;
}
U close(const Mat &a, const Mat &b) {
  U s = 0;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      s += a.a[i][j] * b.a[j][i];
  return s;
}
vector<U> binary[D + 1];
vector<Mat> halves[2][D / 2 + 1];
void init() {
  for (int p = 0; p < 2; p++) {
    halves[p][0].push_back({{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}});
    for (int j = 1; j <= D / 2; j++)
      for (int v = 0; v < 3; v++)
        for (auto &a : halves[p][j - 1])
          halves[p][j].push_back(extend(a, v, (p + j - 1) % 2));
  }
  vector<Mat> b = halves[0][0];
  for (int j = 1; j <= D; j++) {
    vector<Mat> c;
    for (int v = 0; v < 2; v++)
      for (auto &a : b)
        c.push_back(extend(a, v, (j - 1) % 2));
    b.swap(c);
    for (auto &a : b)
      binary[j].push_back(a.a[0][0] + a.a[1][1] + a.a[2][2]);
  }
}
int n;
int p[D], start[D], len[D], largest;
void addcycle(int a, int l) {
  for (int i = a; i < a + l; i++) {
    start[i] = a;
    len[i] = l;
  }
}
Graph pack() {
  Graph g = {};
  for (int i = 0; i < n; i++)
    g[i] = p[i] + 32 * (i == start[i]);
  return g;
}
void unpack(const Graph &g) {
  for (int i = 0; i < n; i++)
    p[i] = g[i] % 32;
  for (int i = 0, j; i < n; i = j) {
    for (j = i + 1; j < n && g[j] < 32; j++) {
    }
    addcycle(i, j - i);
  }
}
// Walk cycles starting with a given port, following r first then q.
// The code at each p encounter is (mate number, length if new).
// Count the minimizing roots if the current rooted code is least.
int canonical() {
  int aut = 0;
  for (int root = 0; root < n; root++)
    if (len[root] == largest) {
      int s[D], t[D];
      fill(t, t + n, -1);
      int m = 0;
      auto put = [&](int x) {
        int y = x - start[x], l = len[x];
        for (int j = 0; j < l; j++) {
          int z = start[x] + y;
          s[m] = z;
          t[z] = m++;
          if (x % 2) {
            if (--y < 0)
              y += l;
          } else if (++y == l)
            y = 0;
        }
      };
      put(root);
      bool larger = false;
      for (int i = 0; i < n; i++) {
        int x = p[s[i]], k = t[x], l = 0;
        if (k < 0) {
          k = m;
          l = len[x];
        }
        if (k < p[i])
          return 0;
        if (k > p[i]) {
          larger = true;
          break;
        }
        if (l) {
          if (l < len[k])
            return 0;
          if (l > len[k]) {
            larger = true;
            break;
          }
          put(x);
        }
      }
      aut += !larger;
    }
  return aut;
}
// Enumerate assignments in base r. Edges have disjoint digits.
template <int r> U value() {
  // A word stores all vertex labels in base r. The contributions
  // of different edges occupy disjoint digit positions.
  int weight[D] = {}, places[D], h[D], cnt = 0;
  for (int a = 0; a < n; a += len[a]) {
    int base = 1;
    for (int j = 0; j < len[a]; j++)
      base *= r;
    places[cnt] = a;
    h[cnt] = base;
    cnt++;
  }
  int d = 1;
  for (int j = 0; j < n; j++) {
    weight[min(j, p[j])] += d;
    d *= r;
  }
  int w[D], k = 0, tot = 1;
  for (int j = 0; j < n; j++)
    if (weight[j]) {
      w[k++] = weight[j];
      tot *= r;
    }
  int words[19683];
  words[0] = 0;
  int b = 1;
  for (int j = 0; j < k; j++) {
    for (int c = 1; c < r; c++)
      for (int a = 0; a < b; a++)
        words[b * c + a] = words[a] + c * w[j];
    b *= r;
  }
  assert(b == tot);
  U result = 0;
  for (int i = 0; i < b; i++) {
    int code = words[i];
    U term = 1;
    for (int a = 0; a < cnt; a++) {
      int l = len[places[a]], x;
      if (a + 1 < cnt) {
        x = code % h[a];
        code /= h[a];
      } else
        x = code;
      if constexpr (r == 2)
        term *= binary[l][x];
      else {
        int z = 1;
        for (int j = 0; j < l / 2; j++)
          z *= 3;
        term *= close(halves[0][l / 2][x % z], halves[l / 2 % 2][l / 2][x / z]);
      }
    }
    result += term;
  }
  return result;
}
using Record = pair<U, Graph>;
vector<Record> rows;
using Big = __uint128_t;
Big fact[D + 1], mass[D + 1];
// First m vertices already have named cycles. Discover a new
// cycle by its first p edge, with the new mate at its start.
void enumerate(int i, int m) {
  while (i < m && p[i] >= 0)
    i++;
  if (i == m) {
    if (m == n) {
      int aut = canonical();
      if (aut) {
        mass[n] += fact[n] / aut;
        rows.emplace_back(value<2>(), pack());
      }
    }
    return;
  }
  for (int j = i + 1; j < m; j++)
    if (p[j] < 0) {
      p[j] = i;
      p[i] = j;
      enumerate(i + 1, m);
      p[j] = -1;
    }
  for (int l = 2; l <= min(largest, n - m); l += 2) {
    addcycle(m, l);
    p[m] = i;
    p[i] = m;
    enumerate(i + 1, m + l);
    p[m] = -1;
  }
  p[i] = -1;
}
Big total(int m) {
  Big f = 1;
  for (int j = 1; j < m; j += 2)
    f *= j;
  return f * f * f;
}
int main() {
  init();
  fact[0] = 1;
  for (int j = 1; j <= D; j++)
    fact[j] = j * fact[j - 1];
  cout << "rank connected binary-pairs ternary-pairs" << endl;
  for (n = 2; n <= D; n += 2) {
    rows.clear();
    fill(p, p + n, -1);
    for (largest = 2; largest <= n; largest += 2) {
      addcycle(0, largest);
      enumerate(0, largest);
    }
    // Check total labelled mass by the component at vertex zero.
    Big check = 0;
    for (int j = 2; j <= n; j += 2)
      check +=
          mass[j] * total(n - j) * (fact[n - 1] / fact[j - 1] / fact[n - j]);
    assert(check == total(n));
    sort(rows.begin(), rows.end());
    U first = 0, last = 0;
    for (size_t i = 0, j; i < rows.size(); i = j) {
      for (j = i + 1; j < rows.size() && rows[j].first == rows[i].first; j++)
        ;
      if (j == i + 1)
        continue;
      first += (j - i) * (j - i - 1) / 2;
      vector<Record> candidates;
      for (auto k = i; k < j; k++) {
        auto g = rows[k].second;
        unpack(g);
        candidates.emplace_back(value<3>(), g);
      }
      sort(candidates.begin(), candidates.end());
      for (auto &x : candidates)
        for (auto &y : candidates)
          if (x.first == y.first && x.second < y.second) {
            last++;
            for (auto g : {x.second, y.second}) {
              for (int k = 0; k < n; k++)
                cout << int(g[k]) << ' ';
              cout << endl;
            }
          }
    }
    cout << n << " " << rows.size() << " " << first << " " << last << endl;
  }
}
