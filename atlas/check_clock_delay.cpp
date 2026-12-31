// Integer lower bounds for the probability of reaching an installed rule.
// Input comes from check_clock_delay.py. No randomness or floating point.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Value = std::uint32_t;
constexpr Value scale = 30000000; // 120 * scale fits uint32_t.
static_assert(120ULL * scale <= UINT32_MAX);
constexpr int countF = 12870, kinds = 37;
using Action = std::array<int, 6>; // -1 reject, 0 adversarial, 1 accept
struct Link { int g; Action action; };
struct Row {
    int f, type;
    std::vector<int> accept;
    std::vector<Link> other;
    int hold = 0;
};
std::array<Row, countF> rows;
int bit(int x, int i) { return (x >> i) & 1; }
int ones(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }

void setup() {
    std::array<std::array<Action, kinds>, kinds> policy;
    for (auto& row : policy)
        for (Action& a : row)
            for (int& x : a) {
                std::cin >> x;
                assert(std::cin && -1 <= x && x <= 1);
            }
    std::vector<int> index(65536, -1);
    for (int i = 0; i < countF; ++i) {
        auto& r = rows[i];
        std::cin >> r.f >> r.type;
        assert(std::cin && 0 <= r.f && r.f < 65536 && ones(r.f) == 8);
        assert(index[r.f] < 0 && 0 <= r.type && r.type < kinds);
        index[r.f] = i;
    }
    for (auto& r : rows) {
        for (int i = 0; i < 16; ++i) for (int j = 0; j < i; ++j) {
            if (bit(r.f, i) == bit(r.f, j)) continue;
            int g = index[r.f ^ (1<<i) ^ (1<<j)];
            assert(g >= 0);
            Action a = policy[r.type][rows[g].type];
            if (*std::min_element(a.begin(), a.end()) == 1) r.accept.push_back(g);
            else if (*std::max_element(a.begin(), a.end()) == -1) ++r.hold;
            else r.other.push_back({g, a});
        }
        assert(r.accept.size() + r.hold + r.other.size() == 64);
    }
}

// The low four digits are the four most recent writes, newest at bit zero.
// At delay d the oldest 4-d digits not used by either input can be dropped.
template<int d> void run(int target, int steps) {
    constexpr int n = 16 << d;
    using Block = std::array<Value, n>;
    std::vector<Block> old(countF), next(countF), onesCount(countF);
    int start = -1, winners = 0;
    // Bits of the truth table in address order, low bit first.
    constexpr int taps[] = {0x5555, 0x3333, 0x0f0f, 0x00ff};
    for (int i = 0; i < countF; ++i) {
        int f = rows[i].f;
        if (f == 0xaaaa) start = i;
        bool tap = false;
        for (int k = 0; k < 4 - d; ++k)
            tap |= f == taps[k];
        bool parity = d == 0 && f == 0x9669;
        bool win = target == 0 ? (tap || parity) : (target == 1 ? tap : parity);
        winners += win;
        old[i].fill(win ? scale : 0);
        for (int x = 0; x < n; ++x)
            onesCount[i][x] = ones(x & 15) + bit(f, x >> d);
    }
    assert(start >= 0);
    assert(winners == (target == 2 ? 1 : 4-d + int(d == 0 && target == 0)));
    for (int t = 1; t <= steps; ++t) {
        for (int i = 0; i < countF; ++i) {
            const auto& r = rows[i];
            const auto& here = old[i];
            auto& s = next[i];
            for (int x = 0; x < n; ++x) {
                int y = (2*x) & (n-1);
                s[x] = 28*(here[y] + here[y+1]) + r.hold*here[x];
            }
            for (int g : r.accept)
                for (int x = 0; x < n; ++x) s[x] += old[g][x];
            for (const auto& l : r.other) {
                const auto& to = old[l.g];
                for (int x = 0; x < n; ++x) {
                    int a = l.action[onesCount[i][x]];
                    s[x] += a == 1 ? to[x] : a == -1 ? here[x] : std::min(here[x], to[x]);
                }
            }
            for (auto& v : s) v /= 120;
        }
        old.swap(next);
        if (t == 2) {
            // A direct Python recursion checks these two-step entries.
            for (int i = 0; i < countF; ++i)
                if (rows[i].f == (0x5555 ^ 3) || rows[i].f == (0x9669 ^ 3))
                    for (int x : {0, 5, n-1})
                        std::cout << d << ' ' << target << " 2 " << rows[i].f
                                  << ' ' << x << ' ' << old[i][x] << '\n';
        }
        if (t == steps) {
            Value minimum = scale;
            for (const auto& row : old)
                minimum = std::min(minimum, *std::min_element(row.begin(), row.end()));
            std::cout << d << ' ' << target << ' ' << t << ' ' << minimum << ' '
                      << *std::min_element(old[start].begin(), old[start].end()) << ' '
                      << old[start][0] << std::endl;
        }
    }
}

int main() {
    setup();
    run<0>(0, 500);
    run<0>(1, 500);
    run<0>(2, 500);
    run<1>(0, 500);
    run<2>(0, 500);
    run<3>(0, 500);
}
