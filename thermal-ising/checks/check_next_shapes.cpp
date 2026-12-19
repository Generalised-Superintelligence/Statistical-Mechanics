// Check every compressed shape whose local lower bound can compete with a diagonal pair.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions must be enabled"
#endif

namespace {
constexpr int width = 10;
constexpr int height = 10;
constexpr int rows = 1 << width;
constexpr int cutoff = 2400000;
constexpr int nearest_weight = 345000; // Applies to 2N.
constexpr int triangle_weight = 81250;
constexpr int mixed_weight = 150000;
constexpr int maximum_mixed = 12;

int bit(int row, int x) {
    return (row >> (x + 2)) & 1;
}

int flip(int row, int x) {
    return x >= 0 && x < width && ((row >> x) & 1);
}

int popcount(unsigned value) {
    return __builtin_popcount(value);
}

struct Search {
    const int stripe_width;
    const int offset;
    std::vector<int> spins;
    std::vector<std::vector<std::pair<int, int>>> transitions;
    std::vector<int> shape;
    std::set<std::vector<int>> surviving_shapes;

    Search(int h, int o) : stripe_width(h), offset(o), transitions(rows) {
        for (int row = 0; row < rows; ++row) {
            int signs = 0;
            for (int x = -2; x < width + 2; ++x) {
                const int baseline = ((x + offset + 16) / stripe_width) % 2;
                signs |= (baseline ^ flip(row, x)) << (x + 2);
            }
            spins.push_back(signs);
        }
        for (int upper = 0; upper < rows; ++upper) {
            for (int lower = 0; lower < rows; ++lower) {
                const int count = mixed(upper, lower);
                if (count <= maximum_mixed)
                    transitions[upper].emplace_back(lower, count);
            }
        }
    }

    int mixed(int upper, int lower) const {
        int count = 0;
        for (int x = -1; x < width; ++x) {
            const int value = bit(spins[upper], x) - bit(spins[upper], x + 1) -
                              bit(spins[lower], x) + bit(spins[lower], x + 1);
            count += value * value;
        }
        return count;
    }

    int nearest(int upper, int center, int lower) const {
        int count = 0;
        for (int x = -1; x < width + 1; ++x) {
            const int value = bit(spins[center], x);
            const int equal =
                (bit(spins[upper], x) == value) + (bit(spins[center], x - 1) == value) +
                (bit(spins[center], x + 1) == value) + (bit(spins[lower], x) == value);
            count += (equal - 2) * (equal - 3) / 2;
        }
        return count;
    }

    int triangles(int upper, int center, int lower) const {
        int count = 0;
        for (int x = -2; x < width + 2; ++x) {
            for (int direction : {-1, 1}) {
                const int far = x + 2 * direction;
                if (far < -2 || far >= width + 2)
                    continue;
                const int middle = x + direction;
                count += (bit(spins[upper], x) == bit(spins[lower], middle) &&
                          bit(spins[upper], x) == bit(spins[center], far));
                count += (bit(spins[lower], x) == bit(spins[upper], middle) &&
                          bit(spins[lower], x) == bit(spins[center], far));
            }
        }
        return count;
    }

    bool fits(int n, int m, int d) const {
        return d <= maximum_mixed &&
               nearest_weight * n + triangle_weight * m + mixed_weight * d <= cutoff;
    }

    bool compact_columns(int occupied) const {
        if ((occupied & 1) == 0)
            return false;
        int top = 0;
        while ((1 << (top + 1)) <= occupied)
            ++top;
        for (int x = 0; x + 1 < top; ++x) {
            if ((occupied & (3 << x)) == 0)
                return false;
        }
        return true;
    }

    void finish(int upper, int center, int n, int m, int d, int occupied) {
        if (!compact_columns(occupied))
            return;
        d += mixed(center, 0);
        if (d < 6)
            return;
        n += nearest(upper, center, 0) + nearest(center, 0, 0);
        m += triangles(upper, center, 0) + triangles(center, 0, 0);
        if (fits(n, m, d))
            surviving_shapes.insert(shape);
    }

    void visit(int upper, int center, int n, int m, int d, int occupied, int run) {
        if (center)
            finish(upper, center, n, m, d, occupied);
        if (shape.size() == height)
            return;
        for (const auto &[lower, addition] : transitions[center]) {
            if (lower == center && (!lower || run == 2))
                continue;
            const int new_mixed = d + addition;
            // Telescoping to the terminal zero row costs at least one for
            // every endpoint of an occupied interval of the current row.
            const int terminal_mixed = popcount(lower ^ (lower << 1));
            if (!fits(n, m, new_mixed + terminal_mixed))
                continue;
            const int new_nearest = n + nearest(upper, center, lower);
            const int new_triangles = m + triangles(upper, center, lower);
            if (!fits(new_nearest, new_triangles, new_mixed + terminal_mixed))
                continue;
            shape.push_back(lower);
            visit(center, lower, new_nearest, new_triangles, new_mixed, occupied | lower,
                  lower == center ? run + 1 : 1);
            shape.pop_back();
        }
    }
};
}

int main() {
    const std::set<std::vector<int>> diagonal = {{1, 1, 2}, {1, 2},    {1, 2, 2},
                                                 {2, 1},    {2, 1, 1}, {2, 2, 1}};
    Search width_one(1, 0);
    width_one.visit(0, 0, 0, 0, 0, 0, 0);
    assert(width_one.surviving_shapes == diagonal);

    Search width_two_even(2, 0);
    width_two_even.visit(0, 0, 0, 0, 0, 0, 0);
    const std::set<std::vector<int>> even = {{3, 4}, {4, 3}};
    assert(width_two_even.surviving_shapes == even);

    Search width_two_odd(2, 1);
    width_two_odd.visit(0, 0, 0, 0, 0, 0, 0);
    auto odd = diagonal;
    odd.insert({1, 6});
    odd.insert({6, 1});
    odd.insert({6, 9, 9, 6});
    assert(width_two_odd.surviving_shapes == odd);
    std::cout << "All 17 surviving compressed shapes match the listed classes.\n";
}
