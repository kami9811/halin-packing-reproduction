// Optional discovery program. The proof verifier reads only guard.txt.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using Row = std::uint64_t;
constexpr int states = 48;
using Matrix = std::array<Row, states>;
using Family = std::vector<Matrix>;

int pair_index[4][4], older[12], recent[12];
Matrix proxy_letter[4], ordinary_leaf[4], identity;

Row bit(int i) { return Row{1} << i; }

void initialize() {
    int k = 0;
    for (int a = 0; a < 4; ++a) {
        for (int b = 0; b < 4; ++b) {
            if (a == b) continue;
            pair_index[a][b] = k;
            older[k] = a;
            recent[k++] = b;
        }
    }
    for (int i = 0; i < states; ++i) {
        identity[i] = bit(i);
        int a = older[i % 12], b = recent[i % 12], debt = i / 12;
        for (int c = 0; c < 4; ++c) {
            if (c == b || (c >= 2 && c == a)) continue;
            int dest = pair_index[b][c];
            proxy_letter[c][i] = bit(12 * debt + dest);
            ordinary_leaf[c][i] = bit(12 * std::max(0, debt - 1) + dest);
        }
    }
}

bool contained(const Matrix& small, const Matrix& large) {
    for (int i = 0; i < states; ++i)
        if (small[i] & ~large[i]) return false;
    return true;
}

void insert_minimal(Family& family, const Matrix& relation) {
    for (const auto& other : family)
        if (contained(other, relation)) return;
    family.erase(std::remove_if(family.begin(), family.end(),
        [&](const auto& other) { return contained(relation, other); }), family.end());
    family.push_back(relation);
}

Matrix concatenate(const Matrix& left, const Matrix& right) {
    Matrix result{};
    for (int i = 0; i < states; ++i) {
        for (Row row = left[i]; row; row &= row - 1)
            result[i] |= right[__builtin_ctzll(row)];
    }
    return result;
}

int flip_state(int i) {
    auto swap = [](int c) { return c < 2 ? 1 - c : c; };
    return 12 * (i / 12) + pair_index[swap(older[i % 12])][swap(recent[i % 12])];
}

Matrix flip(const Matrix& relation) {
    Matrix out{};
    for (int i = 0; i < states; ++i) {
        for (Row row = relation[i]; row; row &= row - 1)
            out[flip_state(i)] |= bit(flip_state(__builtin_ctzll(row)));
    }
    return out;
}

// For a fan, process proxy letters with the debt coordinate frozen.
// Move that coordinate once, after the entire word is known.
void fan(int length, int pos, int mark, int used, const Matrix& prefix, Matrix& result) {
    if (pos == length) {
        for (int i = 0; i < states; ++i) {
            int debt = i / 12;
            if (mark >= 0 && debt > std::min(2, mark)) continue;
            int next = mark < 0 ? std::max(0, debt - length)
                                : 3 - std::min(2, length - mark - 1);
            result[i] |= (prefix[i] >> (12 * debt)) << (12 * next);
        }
        return;
    }
    for (int c = 0; c < 4; ++c) {
        if (pos != mark && (c == 0 || (c >= 2 && (used & (1 << c))))) continue;
        int next_used = pos == mark ? used : used | (1 << c);
        fan(length, pos + 1, mark, next_used, concatenate(prefix, proxy_letter[c]), result);
    }
}

Matrix terminal(int size) {
    Matrix result{};
    for (int mark = -1; mark < size; ++mark) fan(size, 0, mark, 0, identity, result);
    return result;
}

struct Piece { int run_length; Matrix relation; };
using Word = std::vector<Piece>;

void assign(const Word& word, int pos, int used, const Matrix& prefix, Matrix& out) {
    if (pos == static_cast<int>(word.size())) {
        for (int i = 0; i < states; ++i) out[i] |= prefix[i];
    } else if (word[pos].run_length) {
        assign(word, pos + 1, used, concatenate(prefix, word[pos].relation), out);
    } else {
        for (int c = 1; c <= 3; ++c) {
            if (c >= 2 && (used & (1 << c))) continue;
            assign(word, pos + 1, used | (1 << c), concatenate(prefix, ordinary_leaf[c]), out);
        }
    }
}

void explore(Word& word, int pos, const std::array<Family, 5>& runs, Family& out) {
    if (pos == static_cast<int>(word.size())) {
        Matrix m{};
        assign(word, 0, 0, identity, m);
        insert_minimal(out, m);
        return;
    }
    if (word[pos].run_length == 0) {
        explore(word, pos + 1, runs, out);
        return;
    }
    for (const auto& m : runs[word[pos].run_length]) {
        word[pos].relation = m;
        explore(word, pos + 1, runs, out);
    }
}

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "Usage: discover output.txt\n"; return 2; }
    initialize();
    Family bounds;
    for (int height = 1;; ++height) {
        std::array<Family, 5> runs;
        for (const auto& m : bounds) runs[1].push_back(flip(m));
        for (int k = 2; k <= 4; ++k)
            for (const auto& left : runs[k-1])
                for (const auto& right : runs[1]) insert_minimal(runs[k], concatenate(left, right));

        Family next = bounds;
        for (int k = 2; k <= 4; ++k) {
            insert_minimal(next, terminal(k));
            for (int mask = 1; mask < (1 << k); ++mask) {
                Word word;
                for (int i = 0; i < k; ++i) {
                    if (mask & (1 << i)) {
                        if (!word.empty() && word.back().run_length) ++word.back().run_length;
                        else word.push_back({1, {}});
                    } else word.push_back({0, {}});
                }
                explore(word, 0, runs, next);
            }
        }
        std::sort(next.begin(), next.end());
        std::cerr << "Height " << height << ", minimal relations " << next.size() << '\n';
        if (next == bounds) break;
        bounds = std::move(next);
    }
    std::ofstream file(argv[1]);
    for (const auto& m : bounds) {
        for (int i = 0; i < states; ++i) file << (i ? " " : "") << m[i];
        file << '\n';
    }
    return file ? 0 : 1;
}
