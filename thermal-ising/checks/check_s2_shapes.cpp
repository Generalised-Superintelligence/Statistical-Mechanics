// Enumerate the surviving shapes at the second ordinary crossing for widths two and three.
#include <algorithm>
#include <array>
#include <cassert>
#include <limits>
#include <set>
#include <cstdlib>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "Run with assertions enabled"
#endif

namespace {
constexpr int width = 9;
constexpr int rows = 1 << width;
constexpr int dweight = 450000;
constexpr int isolated_weight = 792400;
constexpr int tri3_weight = 90200;
constexpr int tri4_weight = 30300;
int pop(unsigned x) {
    return __builtin_popcount(x);
}

struct Search {
    const int w;
    const int origin;
    const int cutoff;
    const int max_mixed;
    const int max_height;
    const int horizontal_mask;
    std::vector<int> spin;
    std::vector<int> horizontal;
    std::vector<int> terminal;
    std::vector<std::vector<std::pair<int, int>>> edges;
    std::vector<int> shape;
    int rectangular_floor = std::numeric_limits<int>::max();
    std::set<std::vector<int>> survivors;

    Search(int w, int origin)
        : w(w), origin(origin), cutoff(w == 2 ? 5550000 : 4550000), max_mixed(w == 2 ? 10 : 8),
          max_height(w == 2 ? 16 : 12), horizontal_mask(((1 << (width + 2)) - 1) << 3),
          edges(rows) {
        for (int row = 0; row < rows; ++row) {
            int value = 0;
            for (int x = -4; x < width + 4; ++x) {
                int q = ((x + origin + 12) / w) & 1;
                int flip = x >= 0 && x < width && ((row >> x) & 1);
                value |= (q ^ flip) << (x + 4);
            }
            spin.push_back(value);
            horizontal.push_back(
                pop(horizontal_mask & ((value << 1) ^ value) & ((value >> 1) ^ value)));
            int cost = 0;
            for (int i = 3; i < width + 4; ++i) {
                auto g = [&](int j) {
                    if (j < 4 || j >= width + 4)
                        return 0;
                    return ((row >> (j - 4)) & 1) * ((((spin[0] >> j) & 1) == 0) ? 1 : -1);
                };
                cost += std::abs(g(i) - g(i + 1));
            }
            terminal.push_back(cost);
        }
        for (int a = 0; a < rows; ++a)
            for (int b = 0; b < rows; ++b) {
                int d = mixed(a, b);
                if (d <= max_mixed)
                    edges[a].push_back({b, d});
            }
        shape.assign(4, 0);
    }

    int mixed(int a, int b) {
        unsigned p = spin[a] & ~spin[b], n = spin[b] & ~spin[a], u = p | n;
        return pop(u ^ (u << 1)) + 4 * pop((p & (n << 1)) | (n & (p << 1)));
    }

    int v_isolated(int a, int b, int c) {
        int y = spin[b];
        return pop((spin[a] ^ y) & (spin[c] ^ y));
    }

    int triangles(int low, int inner_low, int inner_high, int high, int a, int n) {
        unsigned L = spin[low], U = spin[high], M = spin[inner_low], N = spin[inner_high];
        unsigned widthmask = (1 << (width + 8)) - 1;
        unsigned lower = widthmask >> n, upper = widthmask ^ ((1 << n) - 1);
        return pop(lower & ~((L ^ (U >> a)) | (L ^ (M >> n)))) +
               pop(upper & ~((L ^ (U << a)) | (L ^ (M << n)))) +
               pop(lower & ~((U ^ (L >> a)) | (U ^ (N >> n)))) +
               pop(upper & ~((U ^ (L << a)) | (U ^ (N << n))));
    }

    struct Stats {
        int d = 0, i = 0, m3 = 0, m4 = 0;
    };

    Stats increment(int next, Stats s) {
        int z = shape.size();
        s.d += mixed(shape[z - 1], next);
        s.i += horizontal[next] + v_isolated(shape[z - 2], shape[z - 1], next);
        s.m3 += triangles(shape[z - 3], shape[z - 2], shape[z - 1], next, 1, 3);
        s.m4 += triangles(shape[z - 4], shape[z - 2], shape[z - 2], next, 2, 4);
        return s;
    }

    bool fits(Stats s, int extra = 0) {
        return s.d + extra <= max_mixed && dweight * (s.d + extra) + isolated_weight * s.i +
                                                   tri3_weight * std::max(4, s.m3) +
                                                   tri4_weight * std::max(w == 2 ? 4 : 0, s.m4) <=
                                               cutoff;
    }

    bool compact(int mask) {
        if (!(mask & 1))
            return false;
        int upper = 0;
        while ((1 << (upper + 1)) <= mask)
            ++upper;
        for (int i = 0; i + 3 < upper; ++i)
            if (!(mask & (15 << i)))
                return false;
        return true;
    }

    void finish(Stats s, int mask) {
        if (!compact(mask))
            return;
        for (int i = 0; i < 4; ++i) {
            s = increment(0, s);
            shape.push_back(0);
        }
        if (s.d == 4) {
            const int score =
                dweight * s.d + isolated_weight * s.i + tri3_weight * s.m3 + tri4_weight * s.m4;
            rectangular_floor = std::min(rectangular_floor, score);
        }
        if (s.d >= 6 && fits(s))
            survivors.emplace(shape.begin() + 4, shape.end() - 4);
        for (int i = 0; i < 4; ++i)
            shape.pop_back();
    }

    void dfs(Stats current, int mask, int run) {
        int last = shape.back();
        if (last)
            finish(current, mask);
        if (int(shape.size()) == max_height + 4)
            return;
        for (auto [next, mixed_add] : edges[last]) {
            if (next == 0 && !mask)
                continue;
            if (next == last && run == (next ? 4 : 3))
                continue;
            if (current.d + mixed_add + terminal[next] > max_mixed)
                continue;
            auto stats = increment(next, current);
            if (!fits(stats, terminal[next]))
                continue;
            shape.push_back(next);
            dfs(stats, mask | next, next == last ? run + 1 : 1);
            shape.pop_back();
        }
    }
};
}

int main() {
    const std::set<std::vector<int>> two = {{3, 3, 12, 12}, {12, 12, 3, 3}};
    const std::set<std::vector<int>> three = {
        {1, 1, 2, 2},       {1, 1, 2, 2, 2},    {1, 1, 2, 2, 2, 2}, {1, 1, 1, 2, 2},
        {1, 1, 1, 2, 2, 2}, {1, 1, 1, 1, 2, 2}, {2, 2, 1, 1},       {2, 2, 1, 1, 1},
        {2, 2, 1, 1, 1, 1}, {2, 2, 2, 1, 1},    {2, 2, 2, 1, 1, 1}, {2, 2, 2, 2, 1, 1}};
    const std::set<std::vector<int>> empty;
    for (int w : {2, 3}) {
        int floor = std::numeric_limits<int>::max();
        for (int origin = 0; origin < w; ++origin) {
            Search search(w, origin);
            search.dfs({}, 0, 0);
            assert(search.survivors == (w == 2 && origin == 0   ? two
                                        : w == 3 && origin == 2 ? three
                                                                : empty));
            floor = std::min(floor, search.rectangular_floor);
        }
        assert(floor >= (w == 2 ? 3728000 : 2521600));
        std::cout << "Width " << w << " verified, rectangular local floor " << floor << "e-6\n";
    }
}
