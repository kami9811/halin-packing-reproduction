// Build a finite induction from the first and last two actual leaf colors.
// A profile is a set of possible pairs (first ordered pair, last ordered pair).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Row = std::uint16_t;
using Profile = std::array<Row, 12>;
using Family = std::vector<Profile>;
constexpr int B = 1, X = 2, Y = 3, leaf = -1;
std::array<std::array<int, 2>, 12> pairAt{};
int pairId[4][4]{};
std::array<Row, 12> bridge{};

bool distinctAtTwo(int a, int b) { return a != b || a < X; }
Row bit(int i) { return static_cast<Row>(1u << i); }
bool has(Row row, int i) { return (row & bit(i)) != 0; }

void initialize() {
    int i = 0;
    for (int a = 0; a < 4; ++a) for (int b = 0; b < 4; ++b) if (a != b) {
        pairId[a][b] = i;
        pairAt[i++] = {a, b};
    }
    for (int p = 0; p < 12; ++p) for (int q = 0; q < 12; ++q) {
        auto [a, b] = pairAt[p];
        auto [c, d] = pairAt[q];
        if (b != c && distinctAtTwo(a,c) && distinctAtTwo(b,d)) bridge[p] |= bit(q);
    }
}

bool contains(const Profile& sup, const Profile& sub) {
    for (int i = 0; i < 12; ++i) if (sub[i] & ~sup[i]) return false;
    return true;
}
bool covered(const Family& f, const Profile& p) {
    for (const auto& q : f) if (contains(p,q)) return true;
    return false;
}
void keepMinimal(Family& f, const Profile& p) {
    if (covered(f,p)) return;
    f.erase(std::remove_if(f.begin(), f.end(),
                          [&](const Profile& q){ return contains(q,p); }), f.end());
    f.push_back(p);
}
void unite(Profile& p, const Profile& q) {
    for (int i = 0; i < 12; ++i) p[i] |= q[i];
}
Profile changeOrdinary(const Profile& p) {
    auto flip = [](int c) { return c < X ? 1-c : c; };
    auto relabel = [&](int i) {
        auto [a,b] = pairAt[i];
        return pairId[flip(a)][flip(b)];
    };
    Profile q{};
    for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j)
        if (has(p[i],j)) q[relabel(i)] |= bit(relabel(j));
    return q;
}
// Row i now lists possible new endings after entering this long fragment
// preceded by pair i. This is obtained by testing the join of four letters.
Profile enter(const Profile& right) {
    Profile out{};
    for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j)
        if (has(bridge[i],j)) out[i] |= right[j];
    return out;
}
Profile glueLong(const Profile& left, const Profile& rightEntered) {
    Profile out{};
    for (int i = 0; i < 12; ++i) {
        unsigned row = left[i];
        while (row) {
            int j = __builtin_ctz(row);
            out[i] |= rightEntered[j];
            row &= row-1;
        }
    }
    return out;
}
Profile twoSingles(int a, int b) {
    Profile p{};
    if (a != b) { int i = pairId[a][b]; p[i] = bit(i); }
    return p;
}
Profile prepend(int a, const Profile& right) {
    Profile out{};
    for (int i = 0; i < 12; ++i) {
        auto [b,c] = pairAt[i];
        if (a != b && distinctAtTwo(a,c)) out[pairId[a][b]] |= right[i];
    }
    return out;
}
Profile append(const Profile& left, int c) {
    Profile out{};
    for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j) if (has(left[i],j)) {
        auto [a,b] = pairAt[j];
        if (b != c && distinctAtTwo(a,c)) out[i] |= bit(pairId[b][c]);
    }
    return out;
}

struct Pieces {
    Family inner, entered;
    explicit Pieces(const Family& normalized) {
        for (const Profile& p : normalized) {
            inner.push_back(changeOrdinary(p));
            entered.push_back(enter(inner.back()));
        }
    }
    // A negative index -1-c denotes a direct leaf already assigned color c.
    Profile concatenate(const std::vector<int>& parts) const {
        int u = parts[0], v = parts[1];
        Profile p{};
        if (u < 0 && v < 0) p = twoSingles(-1-u,-1-v);
        else if (u < 0) p = prepend(-1-u,inner[v]);
        else if (v < 0) p = append(inner[u],-1-v);
        else p = glueLong(inner[u],entered[v]);
        for (std::size_t pos = 2; pos < parts.size(); ++pos) {
            int w = parts[pos];
            p = w < 0 ? append(p,-1-w) : glueLong(p,entered[w]);
        }
        return p;
    }
    void assign(std::vector<int>& parts, std::size_t i, unsigned used, Profile& result) const {
        while (i < parts.size() && parts[i] != leaf) ++i;
        if (i == parts.size()) { unite(result, concatenate(parts)); return; }
        for (int c : {B,X,Y}) {
            unsigned flag = c == B ? 0u : (1u << c);
            if (used & flag) continue;
            parts[i] = -1-c;
            assign(parts, i+1, used | flag, result);
        }
        parts[i] = leaf;
    }
    Profile node(std::vector<int>& parts) const {
        if (std::find(parts.begin(), parts.end(), leaf) == parts.end()) return concatenate(parts);
        Profile result{};
        assign(parts,0,0,result);
        return result;
    }
};

bool cyclic(const Profile& p) {
    for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j)
        if (has(p[i],j) && has(bridge[j],i)) return true;
    return false;
}

template<typename Inspect>
std::uint64_t allNodes(const Family& f, Inspect inspect) {
    Pieces pieces(f);
    int n = static_cast<int>(f.size());
    std::uint64_t count = 0;
    for (int u = leaf; u < n; ++u) for (int v = leaf; v < n; ++v) {
        std::vector<int> pair{u,v}, triple{u,v,leaf};
        inspect(pieces.node(pair)); ++count;
        for (int w = leaf; w < n; ++w) {
            triple[2] = w;
            inspect(pieces.node(triple)); ++count;
        }
    }
    return count;
}

Family generate() {
    Family current;
    for (int height = 1; ; ++height) {
        Family next = current;
        auto count = allNodes(current, [&](const Profile& p){ keepMinimal(next,p); });
        std::sort(next.begin(),next.end());
        std::cerr << "height " << height << "  minimal " << next.size()
                  << "  tuples " << count << std::endl;
        if (current == next) return current;
        current = std::move(next);
    }
}

void verify(const Family& f) {
    if (f.empty()) throw std::runtime_error("empty certificate");
    auto branches = allNodes(f, [&](const Profile& p) {
        if (!covered(f,p)) throw std::runtime_error("uncovered branch");
    });
    Pieces pieces(f);
    int roots = 0;
    for (int degree : {3,4}) for (int last = leaf; last < static_cast<int>(f.size()); ++last) {
        std::vector<int> children(degree,leaf);
        children.back() = last;
        if (!cyclic(pieces.node(children))) throw std::runtime_error("nonclosing root");
        ++roots;
    }
    std::cout << "PASS endpoint profiles " << f.size() << "  branch tuples "
              << branches << "  root tuples " << roots << std::endl;
}
int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::runtime_error("usage: endpoint generate|verify FILE");
        initialize();
        std::string mode = argv[1];
        if (mode == "generate") {
            auto f = generate();
            std::ofstream out(argv[2]);
            for (const auto& p : f) { for (auto row : p) out << row << ' '; out << '\n'; }
            if (!out) throw std::runtime_error("could not write certificate");
        } else if (mode == "verify") {
            Family f;
            std::ifstream in(argv[2]);
            int first;
            while (in >> first) {
                Profile p{};
                for (int i = 0; i < 12; ++i) {
                    int value = first;
                    if (i && !(in >> value)) throw std::runtime_error("truncated profile");
                    if (value < 0 || value >= 4096) throw std::runtime_error("invalid row");
                    p[i] = static_cast<Row>(value);
                }
                f.push_back(p);
            }
            if (!in.eof() || !in.is_open()) throw std::runtime_error("could not read certificate");
            verify(f);
        } else throw std::runtime_error("unknown mode");
    } catch (const std::exception& err) {
        std::cerr << err.what() << '\n';
        return 1;
    }
}
