// Floor a robust probability recursion. See FOUR_CONTACTS.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using V = std::uint64_t;
constexpr V scale = 1000000000000ULL;
constexpr V unit = 4*64;
constexpr int keys = 5*16;
static_assert(scale <= UINT64_MAX/(120*unit));
using Table = std::array<V, keys>;
struct Edge { int g, count; int lo[3], hi[3]; };

int main() {
    int groups, target;
    std::cin >> groups >> target;
    assert(std::cin && 0 <= target && target < groups && groups <= 12870);
    std::vector<std::vector<Edge>> edges(groups);
    for (auto& row : edges) {
        int n;
        std::cin >> n;
        assert(std::cin && n > 0 && n <= 64);
        row.resize(n);
        int count = 0;
        for (auto& e : row) {
            std::cin >> e.g >> e.count;
            assert(std::cin && 0 <= e.g && e.g < groups && 0 < e.count && e.count <= 64);
            count += e.count;
            for (int j = 0; j < 3; ++j) {
                std::cin >> e.lo[j] >> e.hi[j];
                assert(std::cin && 0 <= e.lo[j] && e.lo[j] <= e.hi[j] && e.hi[j] <= 64);
            }
        }
        assert(count == 64);
    }
    std::vector<Table> old(groups), next(groups), toggle(groups);
    old[target].fill(scale);
    std::fill_n(old[target].begin(), 64, V{0});
    for (int t = 1; t <= 1000; ++t) {
        for (int i = 0; i < groups; ++i)
            for (int k = 0; k <= 4; ++k)
                for (int w = 0; w < 16; ++w) {
                    int j = 16*k + w;
                    toggle[i][j] = (k ? k*old[i][j-16] : 0)
                                  + (k < 4 ? (4-k)*old[i][j+16] : 0);
                }
        for (int i = 0; i < groups; ++i) {
            const auto& row = old[i];
            auto& dst = next[i];
            for (int k = 0; k <= 4; ++k)
                for (int w = 0; w < 16; ++w) {
                    int y = 16*k + ((w*2) & 15);
                    dst[16*k+w] = 28*unit*(row[y]+row[y+1]);
                }
            for (const auto& e : edges[i]) {
                const auto& go = toggle[e.g];
                for (int j = 0; j < keys; ++j) {
                    int mode = j < 64 ? 2 : __builtin_parity(static_cast<unsigned>(j-64));
                    V stay = 4*row[j];
                    V a = go[j] < stay ? e.hi[mode] : e.lo[mode];
                    dst[j] += e.count * (a*go[j] + (64-a)*stay);
                }
            }
            for (auto& v : dst) {
                v /= 120*unit;
                assert(v <= scale);
            }
        }
        old.swap(next);
        if (t == 1 || t == 2 || t == 999 || t == 1000) {
            for (int i = 0; i < groups; ++i) {
                std::cout << t << ' ' << i;
                for (auto v : old[i]) std::cout << ' ' << v;
                std::cout << '\n';
            }
        }
    }
}
