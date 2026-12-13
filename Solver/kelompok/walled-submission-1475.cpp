#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Cell = std::pair<int, int>;
using Board = std::vector<Cell>;

// W == 0 (N >= 4): D4 Symmetry Canonical Orbit Search + 5-Row Projection
class EmptyBoardD4Solver {
 public:
  explicit EmptyBoardD4Solver(int size)
      : n_(size), m_(size - 1), full_((1u << size) - 1u) {}

  __attribute__((noinline)) std::vector<Board> run() {
    const size_t cap = (n_ <= 7) ? 64 : (n_ <= 10 ? 1024 : 24000);
    reps_.reserve(cap);

    cornerMode_ = true;
    col_[0] = 0;
    for (int c1 = 3; c1 < n_; ++c1) {
      c1Limit_ = c1;
      col_[1] = static_cast<uint8_t>(c1);
      for (int r = 0; r < c1; ++r) rowAllow_[r] = static_cast<uint16_t>(full_);
      const uint16_t noCol1 = static_cast<uint16_t>(full_ & ~2u);
      for (int r = c1; r < n_; ++r) rowAllow_[r] = noCol1;
      if (c1 == 3) rowAllow_[2] = 2u;
      const unsigned b1 = 1u << c1;
      search(2, 1u | b1, ((1u << 1) | b1) << 1, b1 >> 1);
    }

    cornerMode_ = false;
    c1Limit_ = -1;
    const unsigned edgeBits = 1u | (1u << m_);
    const uint16_t innerCols = static_cast<uint16_t>(full_ & ~edgeBits);
    const int maxC0 = (n_ - 2) >> 1;
    for (int topCol = 1; topCol <= maxC0; ++topCol) {
      c0_ = topCol;
      col_[0] = static_cast<uint8_t>(c0_);
      const int mc0 = m_ - c0_;
      for (int r = 1; r < m_; ++r) {
        unsigned allow = innerCols;
        if (r > c0_ && r <= mc0) allow |= 1u;
        if (r >= c0_ && r < mc0) allow |= (1u << m_);
        rowAllow_[r] = static_cast<uint16_t>(allow);
      }
      const unsigned loMask = (1u << (c0_ + 1)) - 1u;
      const unsigned hiMask = (1u << (mc0 + 1)) - 1u;
      rowAllow_[m_] = static_cast<uint16_t>(hiMask & ~loMask);
      const unsigned b0 = 1u << c0_;
      search(1, b0, b0 << 1, b0 >> 1);
    }
    return materialize();
  }

 private:
  int n_, m_;
  unsigned full_;
  int c0_ = 0;
  int c1Limit_ = -1;
  bool cornerMode_ = true;
  uint16_t rowAllow_[12] = {};
  uint8_t col_[12] = {};
  std::vector<uint8_t> reps_;

  void recordLeaf() {
    const int nn = n_, mm = m_;
    uint8_t orbit = 8;
    if (!cornerMode_) {
      const int mc0 = mm - c0_;
      const bool tie180 = (col_[mm] == mc0);
      const bool tie90 = (col_[mc0] == 0);
      const bool tie270 = (col_[c0_] == mm);
      bool sym180 = false;
      if (tie180) {
        int r = 1;
        for (; r < nn; ++r) {
          const int v = mm - col_[mm - r], cur = col_[r];
          if (v != cur) {
            if (v < cur) return;
            break;
          }
        }
        if (r == nn) sym180 = true;
      }
      uint8_t inv[12];
      if (tie90 || tie270) {
        for (int r = 0; r < nn; ++r) inv[col_[r]] = static_cast<uint8_t>(r);
      }
      bool sym90 = false;
      if (tie90) {
        int r = 1;
        for (; r < nn; ++r) {
          const int v = mm - inv[r], cur = col_[r];
          if (v != cur) {
            if (v < cur) return;
            break;
          }
        }
        if (r == nn) sym90 = true;
      }
      if (tie270 && !sym90) {
        for (int r = 1; r < nn; ++r) {
          const int v = inv[mm - r], cur = col_[r];
          if (v != cur) {
            if (v < cur) return;
            break;
          }
        }
      }
      if (sym90) orbit = 2;
      else if (sym180) orbit = 4;
    }
    for (int r = 0; r < nn; ++r) reps_.push_back(col_[r]);
    reps_.push_back(orbit);
  }

  void complete5(int base, unsigned cols, unsigned ld, unsigned rd) {
    const unsigned rem = full_ & ~cols;
    const unsigned p0 = rem & rowAllow_[base] & ~(ld | rd);
    if (!p0) return;
    const unsigned p1 = rem & rowAllow_[base + 1] & ~((ld << 1) | (rd >> 1));
    if (!p1) return;
    const unsigned p2 = rem & rowAllow_[base + 2] & ~((ld << 2) | (rd >> 2));
    if (!p2) return;
    const unsigned p3 = rem & rowAllow_[base + 3] & ~((ld << 3) | (rd >> 3));
    if (!p3) return;
    const unsigned p4 = rem & rowAllow_[base + 4] & ~((ld << 4) | (rd >> 4));
    if (!p4) return;
    if ((p0 | p1 | p2 | p3 | p4) != rem) return;

    for (unsigned a0 = p0; a0;) {
      const unsigned b0 = a0 & (0u - a0);
      a0 ^= b0;
      const unsigned r1 = rem ^ b0;
      const unsigned s1 = p1 & ~(b0 | (b0 << 1) | (b0 >> 1));
      if (!s1) continue;
      const unsigned s2 = p2 & ~(b0 | (b0 << 2) | (b0 >> 2));
      if (!s2) continue;
      const unsigned s3 = p3 & ~(b0 | (b0 << 3) | (b0 >> 3));
      if (!s3) continue;
      const unsigned s4 = p4 & ~(b0 | (b0 << 4) | (b0 >> 4));
      if (!s4) continue;
      if ((s1 | s2 | s3 | s4) != r1) continue;

      for (unsigned a1 = s1; a1;) {
        const unsigned b1 = a1 & (0u - a1);
        a1 ^= b1;
        const unsigned r2 = r1 ^ b1;
        const unsigned t2 = s2 & ~(b1 | (b1 << 1) | (b1 >> 1));
        if (!t2) continue;
        const unsigned t3 = s3 & ~(b1 | (b1 << 2) | (b1 >> 2));
        if (!t3) continue;
        const unsigned t4 = s4 & ~(b1 | (b1 << 3) | (b1 >> 3));
        if (!t4) continue;
        if ((t2 | t3 | t4) != r2) continue;

        for (unsigned a2 = t2; a2;) {
          const unsigned b2 = a2 & (0u - a2);
          a2 ^= b2;
          const unsigned r3 = r2 ^ b2;
          const unsigned x = r3 & (0u - r3);
          const unsigned y = r3 ^ x;
          if ((x << 1) == y) continue;
          const unsigned u3 = t3 & ~(b2 | (b2 << 1) | (b2 >> 1));
          const unsigned u4 = t4 & ~(b2 | (b2 << 2) | (b2 >> 2));
          const bool xy = (u3 & x) && (u4 & y);
          const bool yx = (u3 & y) && (u4 & x);
          if (!xy && !yx) continue;

          col_[base] = static_cast<uint8_t>(__builtin_ctz(b0));
          col_[base + 1] = static_cast<uint8_t>(__builtin_ctz(b1));
          col_[base + 2] = static_cast<uint8_t>(__builtin_ctz(b2));
          const uint8_t cx = static_cast<uint8_t>(__builtin_ctz(x));
          const uint8_t cy = static_cast<uint8_t>(__builtin_ctz(y));
          if (xy) {
            col_[base + 3] = cx;
            col_[base + 4] = cy;
            recordLeaf();
          }
          if (yx) {
            col_[base + 3] = cy;
            col_[base + 4] = cx;
            recordLeaf();
          }
        }
      }
    }
  }

  void search(int row, unsigned cols, unsigned ld, unsigned rd) {
    if (row == c1Limit_ && (cols & 2u) == 0u) return;
    if (row == n_) {
      recordLeaf();
      return;
    }
    if (n_ >= 7 && row == n_ - 5 && row > c1Limit_) {
      complete5(row, cols, ld, rd);
      return;
    }
    unsigned avail = rowAllow_[row] & ~(cols | ld | rd);
    while (avail) {
      const unsigned bit = avail & (0u - avail);
      avail ^= bit;
      col_[row] = static_cast<uint8_t>(__builtin_ctz(bit));
      search(row + 1, cols | bit, (ld | bit) << 1, (rd | bit) >> 1);
    }
  }

  std::vector<Board> materialize() const {
    const int nn = n_, mm = m_;
    const size_t stride = static_cast<size_t>(nn) + 1;
    size_t total = 0;
    for (size_t i = 0; i < reps_.size(); i += stride) total += reps_[i + nn];
    std::vector<Board> out;
    out.reserve(total);
    uint8_t inv[12];
    for (size_t i = 0; i < reps_.size(); i += stride) {
      const uint8_t* p = reps_.data() + i;
      const int sz = p[nn];
      for (int r = 0; r < nn; ++r) inv[p[r]] = static_cast<uint8_t>(r);
      const size_t at = out.size();
      for (int k = 0; k < sz; ++k) out.emplace_back(nn);
      Board* b = out.data() + at;
      for (int r = 0; r < nn; ++r) {
        const int c = p[r], iv = inv[r];
        b[0][r] = {r, c};
        b[1][r] = {r, mm - c};
        if (sz >= 4) {
          b[2][r] = {r, iv};
          b[3][r] = {r, mm - iv};
        }
        if (sz == 8) {
          b[4][r] = {mm - r, c};
          b[5][r] = {mm - r, mm - c};
          b[6][r] = {mm - r, iv};
          b[7][r] = {mm - r, mm - iv};
        }
      }
    }
    return out;
  }
};

// Fixed-Width 64-Bit Hardware Bitset (W = 1, 2, 3) & Output Sink
template <int W>
struct BS {
  uint64_t w[W];

  inline void clear() {
    for (int i = 0; i < W; ++i) w[i] = 0;
  }
  inline bool empty() const {
    if constexpr (W == 1) return w[0] == 0;
    if constexpr (W == 2) return (w[0] | w[1]) == 0;
    return (w[0] | w[1] | w[2]) == 0;
  }
  inline bool any() const { return !empty(); }
  inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
  inline void reset(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }

  inline int count() const {
    if constexpr (W == 1) return __builtin_popcountll(w[0]);
    if constexpr (W == 2) return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]);
    return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]);
  }

  inline bool hasAtLeast2() const {
    if constexpr (W == 1) return (w[0] & (w[0] - 1)) != 0;
    if constexpr (W == 2) return (w[0] && w[1]) || ((w[0] | w[1]) & ((w[0] | w[1]) - 1)) != 0;
    const int nz = (w[0] != 0) + (w[1] != 0) + (w[2] != 0);
    if (nz >= 2) return true;
    const uint64_t x = w[0] | w[1] | w[2];
    return (x & (x - 1)) != 0;
  }

  inline int firstBit() const {
    if constexpr (W == 1) return __builtin_ctzll(w[0]);
    if constexpr (W == 2) return w[0] ? __builtin_ctzll(w[0]) : (64 + __builtin_ctzll(w[1]));
    if (w[0]) return __builtin_ctzll(w[0]);
    if (w[1]) return 64 + __builtin_ctzll(w[1]);
    return 128 + __builtin_ctzll(w[2]);
  }

  inline int popFirst() {
    if constexpr (W == 1) {
      const int b = __builtin_ctzll(w[0]);
      w[0] &= w[0] - 1;
      return b;
    } else if constexpr (W == 2) {
      if (w[0]) {
        const int b = __builtin_ctzll(w[0]);
        w[0] &= w[0] - 1;
        return b;
      }
      const int b = __builtin_ctzll(w[1]);
      w[1] &= w[1] - 1;
      return 64 + b;
    } else {
      if (w[0]) {
        const int b = __builtin_ctzll(w[0]);
        w[0] &= w[0] - 1;
        return b;
      }
      if (w[1]) {
        const int b = __builtin_ctzll(w[1]);
        w[1] &= w[1] - 1;
        return 64 + b;
      }
      const int b = __builtin_ctzll(w[2]);
      w[2] &= w[2] - 1;
      return 128 + b;
    }
  }

  inline int popLast() {
    if constexpr (W == 1) {
      const int b = 63 - __builtin_clzll(w[0]);
      w[0] ^= 1ULL << b;
      return b;
    } else if constexpr (W == 2) {
      if (w[1]) {
        const int b = 63 - __builtin_clzll(w[1]);
        w[1] ^= 1ULL << b;
        return 64 + b;
      }
      const int b = 63 - __builtin_clzll(w[0]);
      w[0] ^= 1ULL << b;
      return b;
    } else {
      if (w[2]) {
        const int b = 63 - __builtin_clzll(w[2]);
        w[2] ^= 1ULL << b;
        return 128 + b;
      }
      if (w[1]) {
        const int b = 63 - __builtin_clzll(w[1]);
        w[1] ^= 1ULL << b;
        return 64 + b;
      }
      const int b = 63 - __builtin_clzll(w[0]);
      w[0] ^= 1ULL << b;
      return b;
    }
  }

  inline BS operator&(const BS& o) const {
    BS r;
    for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i];
    return r;
  }
  inline BS& operator&=(const BS& o) {
    for (int i = 0; i < W; ++i) w[i] &= o.w[i];
    return *this;
  }
  inline void andNot(const BS& o) {
    for (int i = 0; i < W; ++i) w[i] &= ~o.w[i];
  }
};

struct CompOut {
  int q = 0;
  size_t count = 0;
  std::vector<uint8_t> flatPacked;  // packed (r << 4) | c for multi-component mode
};

struct OutputSink {
  std::vector<Board>* directOut = nullptr;
  const uint8_t* forcedPacked = nullptr;
  int numForced = 0;
  CompOut* compOut = nullptr;

  inline void emit(int q, const uint8_t* chosen, const uint8_t* bitPacked) {
    if (directOut) {
      directOut->emplace_back(numForced + q);
      Cell* dst = directOut->back().data();
      for (int i = 0; i < numForced; ++i) {
        const uint8_t pk = forcedPacked[i];
        *dst++ = {pk >> 4, pk & 15};
      }
      for (int i = 0; i < q; ++i) {
        const uint8_t pk = bitPacked[chosen[i]];
        *dst++ = {pk >> 4, pk & 15};
      }
    } else {
      ++compOut->count;
      const size_t at = compOut->flatPacked.size();
      compOut->flatPacked.resize(at + static_cast<size_t>(q));
      uint8_t* dst = compOut->flatPacked.data() + at;
      for (int i = 0; i < q; ++i) dst[i] = bitPacked[chosen[i]];
    }
  }

  inline void emitPacked(int q, const uint8_t* packedChosen) {
    if (directOut) {
      directOut->emplace_back(numForced + q);
      Cell* dst = directOut->back().data();
      for (int i = 0; i < numForced; ++i) {
        const uint8_t pk = forcedPacked[i];
        *dst++ = {pk >> 4, pk & 15};
      }
      for (int i = 0; i < q; ++i) {
        const uint8_t pk = packedChosen[i];
        *dst++ = {pk >> 4, pk & 15};
      }
    } else {
      ++compOut->count;
      const size_t at = compOut->flatPacked.size();
      compOut->flatPacked.resize(at + static_cast<size_t>(q));
      uint8_t* dst = compOut->flatPacked.data() + at;
      for (int i = 0; i < q; ++i) dst[i] = packedChosen[i];
    }
  }
};

// Clear attacker bits from compat[bitOfId[id]] along all 4 queen axes of localAt[12][12].
template <int W, bool CountSSeg>
void sweepAttacks(
    int n,
    const int16_t localAt[12][12],
    const uint8_t* bitOfId,
    bool transpose,
    BS<W>* compat,
    BS<W>* sSeg) {
  int runB[12];
  auto clearRun = [&](int len) {
    if (len <= 1) return;
    BS<W> mk;
    mk.clear();
    for (int i = 0; i < len; ++i) mk.set(runB[i]);
    for (int i = 0; i < len; ++i) compat[runB[i]].andNot(mk);
  };

  int sIdx = 0;
  for (int r = 0; r < n; ++r) {
    int len = 0;
    for (int c = 0; c < n; ++c) {
      const int id = localAt[r][c];
      if (id >= 0) {
        runB[len++] = bitOfId[id];
      } else if (len > 0) {
        if constexpr (CountSSeg) {
          if (transpose) {
            for (int i = 0; i < len; ++i) sSeg[sIdx].set(runB[i]);
            ++sIdx;
          }
        }
        clearRun(len);
        len = 0;
      }
    }
    if (len > 0) {
      if constexpr (CountSSeg) {
        if (transpose) {
          for (int i = 0; i < len; ++i) sSeg[sIdx].set(runB[i]);
          ++sIdx;
        }
      }
      clearRun(len);
    }
  }

  for (int c = 0; c < n; ++c) {
    int len = 0;
    for (int r = 0; r < n; ++r) {
      const int id = localAt[r][c];
      if (id >= 0) {
        runB[len++] = bitOfId[id];
      } else if (len > 0) {
        if constexpr (CountSSeg) {
          if (!transpose) {
            for (int i = 0; i < len; ++i) sSeg[sIdx].set(runB[i]);
            ++sIdx;
          }
        }
        clearRun(len);
        len = 0;
      }
    }
    if (len > 0) {
      if constexpr (CountSSeg) {
        if (!transpose) {
          for (int i = 0; i < len; ++i) sSeg[sIdx].set(runB[i]);
          ++sIdx;
        }
      }
      clearRun(len);
    }
  }

  for (int d = -(n - 1); d <= n - 1; ++d) {
    int r = (d < 0) ? -d : 0;
    int c = (d < 0) ? 0 : d;
    int len = 0;
    for (; r < n && c < n; ++r, ++c) {
      const int id = localAt[r][c];
      if (id >= 0) {
        runB[len++] = bitOfId[id];
      } else if (len > 0) {
        clearRun(len);
        len = 0;
      }
    }
    if (len > 0) clearRun(len);
  }

  for (int sm = 0; sm <= 2 * (n - 1); ++sm) {
    int r = (sm < n) ? 0 : (sm - (n - 1));
    int c = sm - r;
    int len = 0;
    for (; r < n && c >= 0; ++r, --c) {
      const int id = localAt[r][c];
      if (id >= 0) {
        runB[len++] = bitOfId[id];
      } else if (len > 0) {
        clearRun(len);
        len = 0;
      }
    }
    if (len > 0) clearRun(len);
  }
}

// Sparse/Structured Engine (nPrimary <= 2*N): HybridSegmentSolver<W>
template <int W>
struct HybridSegmentSolver {
  static constexpr int MAX_B = (W == 3) ? 160 : (64 * W);
  int V = 0;
  int nP = 0;
  int nS = 0;
  int bestQ = 0;
  int rootUB = 0;
  BS<W> allMask;
  BS<W> compat[MAX_B];
  uint8_t pWord[24];
  uint64_t pMask[24];
  BS<W> sSeg[72];
  uint8_t bitPacked[MAX_B];
  uint8_t chosen[40];
  OutputSink sink;

  inline bool colorFeasible(BS<W> U, int need) const {
    int c = 0;
    while (U.any()) {
      if (++c >= need) return true;
      BS<W> Q = U;
      while (Q.any()) {
        const int v = Q.popFirst();
        U.reset(v);
        Q.andNot(compat[v]);
      }
    }
    return false;
  }

  inline int colorPeel(BS<W> U, int need, uint8_t* brV, uint8_t* brC) const {
    int color = 0;
    while (color + 1 < need && U.any()) {
      ++color;
      BS<W> Q = U;
      while (Q.any()) {
        const int v = Q.popFirst();
        U.reset(v);
        Q.andNot(compat[v]);
      }
    }
    if (U.empty()) return 0;
    int nb = 0;
    while (U.any()) {
      ++color;
      BS<W> Q = U;
      while (Q.any()) {
        const int v = Q.popFirst();
        U.reset(v);
        brV[nb] = static_cast<uint8_t>(v);
        brC[nb] = static_cast<uint8_t>(color);
        ++nb;
        Q.andNot(compat[v]);
      }
    }
    return nb;
  }

  template <bool Enum>
  inline void complete2(int depth, uint64_t m0, int w0, uint64_t m1, int w1) {
    if (__builtin_popcountll(m1) < __builtin_popcountll(m0)) {
      std::swap(m0, m1);
      std::swap(w0, w1);
    }
    const int b0 = w0 << 6, b1 = w1 << 6;
    while (m0) {
      const int v0 = b0 + __builtin_ctzll(m0);
      m0 &= m0 - 1;
      uint64_t a1 = m1 & compat[v0].w[w1];
      if (!a1) continue;
      if constexpr (!Enum) {
        if (depth + 2 > bestQ) bestQ = depth + 2;
        return;
      } else {
        chosen[depth] = static_cast<uint8_t>(v0);
        while (a1) {
          chosen[depth + 1] = static_cast<uint8_t>(b1 + __builtin_ctzll(a1));
          a1 &= a1 - 1;
          sink.emit(bestQ, chosen, bitPacked);
        }
      }
    }
  }

  template <bool Enum>
  inline void complete3(int depth, uint64_t m0, int w0, uint64_t m1, int w1, uint64_t m2, int w2) {
    int c0 = __builtin_popcountll(m0), c1 = __builtin_popcountll(m1), c2 = __builtin_popcountll(m2);
    if (c1 < c0) { std::swap(c0, c1); std::swap(m0, m1); std::swap(w0, w1); }
    if (c2 < c1) { std::swap(c1, c2); std::swap(m1, m2); std::swap(w1, w2); }
    if (c1 < c0) { std::swap(c0, c1); std::swap(m0, m1); std::swap(w0, w1); }
    const int b0 = w0 << 6, b1 = w1 << 6, b2 = w2 << 6;
    while (m0) {
      const int v0 = b0 + __builtin_ctzll(m0);
      m0 &= m0 - 1;
      uint64_t a1 = m1 & compat[v0].w[w1];
      if (!a1) continue;
      const uint64_t a2 = m2 & compat[v0].w[w2];
      if (!a2) continue;
      if constexpr (Enum) chosen[depth] = static_cast<uint8_t>(v0);
      while (a1) {
        const int v1 = b1 + __builtin_ctzll(a1);
        a1 &= a1 - 1;
        uint64_t a22 = a2 & compat[v1].w[w2];
        if (!a22) continue;
        if constexpr (!Enum) {
          if (depth + 3 > bestQ) bestQ = depth + 3;
          return;
        } else {
          chosen[depth + 1] = static_cast<uint8_t>(v1);
          while (a22) {
            chosen[depth + 2] = static_cast<uint8_t>(b2 + __builtin_ctzll(a22));
            a22 &= a22 - 1;
            sink.emit(bestQ, chosen, bitPacked);
          }
        }
      }
    }
  }

  template <bool Enum>
  inline void complete4(int depth, uint64_t* opts, uint8_t* wds, uint8_t* cnts) {
    for (int i = 1; i < 4; ++i) {
      const uint64_t om = opts[i];
      const uint8_t ow = wds[i], oc = cnts[i];
      int j = i - 1;
      while (j >= 0 && cnts[j] > oc) {
        opts[j + 1] = opts[j];
        wds[j + 1] = wds[j];
        cnts[j + 1] = cnts[j];
        --j;
      }
      opts[j + 1] = om;
      wds[j + 1] = ow;
      cnts[j + 1] = oc;
    }
    uint64_t m0 = opts[0];
    const uint64_t m1 = opts[1], m2 = opts[2], m3 = opts[3];
    const int w0 = wds[0], w1 = wds[1], w2 = wds[2], w3 = wds[3];
    const int b0 = w0 << 6, b1 = w1 << 6, b2 = w2 << 6, b3 = w3 << 6;
    while (m0) {
      const int v0 = b0 + __builtin_ctzll(m0);
      m0 &= m0 - 1;
      uint64_t a1 = m1 & compat[v0].w[w1];
      if (!a1) continue;
      const uint64_t a2 = m2 & compat[v0].w[w2];
      if (!a2) continue;
      const uint64_t a3 = m3 & compat[v0].w[w3];
      if (!a3) continue;
      if constexpr (Enum) chosen[depth] = static_cast<uint8_t>(v0);
      while (a1) {
        const int v1 = b1 + __builtin_ctzll(a1);
        a1 &= a1 - 1;
        uint64_t b2m = a2 & compat[v1].w[w2];
        if (!b2m) continue;
        const uint64_t b3m = a3 & compat[v1].w[w3];
        if (!b3m) continue;
        if constexpr (Enum) chosen[depth + 1] = static_cast<uint8_t>(v1);
        while (b2m) {
          const int v2 = b2 + __builtin_ctzll(b2m);
          b2m &= b2m - 1;
          uint64_t c3 = b3m & compat[v2].w[w3];
          if (!c3) continue;
          if constexpr (!Enum) {
            if (depth + 4 > bestQ) bestQ = depth + 4;
            return;
          } else {
            chosen[depth + 2] = static_cast<uint8_t>(v2);
            while (c3) {
              chosen[depth + 3] = static_cast<uint8_t>(b3 + __builtin_ctzll(c3));
              c3 &= c3 - 1;
              sink.emit(bestQ, chosen, bitPacked);
            }
          }
        }
      }
    }
  }

  __attribute__((noinline)) void branchColorFindMax(
      BS<W> P,
      int depth,
      int need,
      uint64_t aP0,
      uint64_t aS0,
      uint64_t aS1) {
    uint8_t brV[144], brC[144];
    const int nb = colorPeel(P, need, brV, brC);
    for (int i = nb - 1; i >= 0; --i) {
      if (bestQ >= rootUB || depth + brC[i] <= bestQ) break;
      const int v = brV[i];
      P.reset(v);
      search<false>(P & compat[v], depth + 1, aP0, aS0, aS1);
    }
  }

  template <bool Enum>
  void search(BS<W> P, int depth, uint64_t aP0, uint64_t aS0, uint64_t aS1) {
    while (true) {
      if constexpr (!Enum) {
        if (bestQ >= rootUB) return;
      }
      const int need = Enum ? (bestQ - depth) : (bestQ + 1 - depth);
      if (need <= 0) {
        if constexpr (Enum) {
          sink.emit(bestQ, chosen, bitPacked);
        } else {
          bestQ = depth;
          BS<W> ext = P;
          int d = depth;
          while (ext.any()) {
            const int v = ext.popFirst();
            ++d;
            ext &= compat[v];
          }
          if (d > bestQ) bestQ = d;
        }
        return;
      }
      if (P.empty()) return;

      if (need == 1) {
        if constexpr (Enum) {
          while (P.any()) {
            chosen[depth] = static_cast<uint8_t>(P.popFirst());
            sink.emit(bestQ, chosen, bitPacked);
          }
        } else {
          int d = depth;
          BS<W> ext = P;
          while (ext.any()) {
            const int v = ext.popFirst();
            ++d;
            ext &= compat[v];
          }
          if (d > bestQ) bestQ = d;
        }
        return;
      }

      if (P.count() < need) return;

      int actP = 0, minPC = 1000, minPId = -1;
      uint64_t opt4[4];
      uint8_t wd4[4], cnt4[4];
      uint64_t minPOpt = 0;
      uint8_t minPWd = 0;
      bool unitCascade = false;
      {
        const int liveP = __builtin_popcountll(aP0);
        if (liveP < need) return;
        const bool zeroSlack = (liveP == need);
        uint64_t m0 = aP0;
        while (m0) {
          const int i = __builtin_ctzll(m0);
          m0 &= m0 - 1;
          const uint8_t wd = pWord[i];
          const uint64_t opt = P.w[wd] & pMask[i];
          if (opt) {
            if (zeroSlack && (opt & (opt - 1)) == 0) {
              const int v = (static_cast<int>(wd) << 6) + __builtin_ctzll(opt);
              if constexpr (Enum) chosen[depth] = static_cast<uint8_t>(v);
              ++depth;
              aP0 &= ~(1ULL << i);
              P &= compat[v];
              unitCascade = true;
              break;
            }
            const int c = __builtin_popcountll(opt);
            if (actP < 4) {
              opt4[actP] = opt;
              wd4[actP] = wd;
              cnt4[actP] = static_cast<uint8_t>(c);
            }
            if (c < minPC) {
              minPC = c;
              minPId = i;
              minPOpt = opt;
              minPWd = wd;
            }
            ++actP;
          } else {
            if (zeroSlack) return;
            aP0 &= ~(1ULL << i);
          }
        }
      }
      if (unitCascade) continue;

      if (actP < need) return;
      if (actP == need) {
        if (minPC == 1) {
          const int v = (static_cast<int>(minPWd) << 6) + __builtin_ctzll(minPOpt);
          if constexpr (Enum) chosen[depth] = static_cast<uint8_t>(v);
          ++depth;
          aP0 &= ~(1ULL << minPId);
          P &= compat[v];
          continue;
        }
        if (need == 2) {
          complete2<Enum>(depth, opt4[0], wd4[0], opt4[1], wd4[1]);
          return;
        }
        if (need == 3) {
          complete3<Enum>(depth, opt4[0], wd4[0], opt4[1], wd4[1], opt4[2], wd4[2]);
          return;
        }
        if (need == 4) {
          complete4<Enum>(depth, opt4, wd4, cnt4);
          return;
        }
      }

      if (need == 2) {
        BS<W> B = P;
        {
          BS<W> Q = B;
          while (Q.any()) {
            const int u = Q.popFirst();
            B.reset(u);
            Q.andNot(compat[u]);
          }
        }
        while (B.any()) {
          if constexpr (!Enum) {
            if (bestQ >= rootUB || depth + P.count() <= bestQ) return;
          }
          const int b = B.popLast();
          P.reset(b);
          BS<W> sub = P & compat[b];
          if (sub.any()) {
            if constexpr (Enum) {
              chosen[depth] = static_cast<uint8_t>(b);
              while (sub.any()) {
                chosen[depth + 1] = static_cast<uint8_t>(sub.popFirst());
                sink.emit(bestQ, chosen, bitPacked);
              }
            } else {
              if (!sub.hasAtLeast2()) {
                if (depth + 2 > bestQ) bestQ = depth + 2;
              } else {
                search<false>(sub, depth + 1, aP0, aS0, aS1);
              }
            }
          }
        }
        return;
      }

      int actS = 0, minSC = 1000, minSId = -1;
      BS<W> minSDom;
      if ((nS <= 28 || actP - need <= 4) && !(actP == need && minPC <= 2)) {
        uint64_t m0 = aS0;
        while (m0) {
          const int j = __builtin_ctzll(m0);
          m0 &= m0 - 1;
          const BS<W> dom = P & sSeg[j];
          if (dom.any()) {
            ++actS;
            const int c = dom.count();
            if (c < minSC) {
              minSC = c;
              minSId = j;
              minSDom = dom;
            }
          } else {
            aS0 &= ~(1ULL << j);
          }
        }
        uint64_t m1 = aS1;
        while (m1) {
          const int b = __builtin_ctzll(m1);
          m1 &= m1 - 1;
          const int j = 64 + b;
          const BS<W> dom = P & sSeg[j];
          if (dom.any()) {
            ++actS;
            const int c = dom.count();
            if (c < minSC) {
              minSC = c;
              minSId = j;
              minSDom = dom;
            }
          } else {
            aS1 &= ~(1ULL << b);
          }
        }
        if (actS < need) return;
        if (actS == need && minSC == 1) {
          const int v = minSDom.firstBit();
          if constexpr (Enum) chosen[depth] = static_cast<uint8_t>(v);
          ++depth;
          if (minSId < 64) aS0 &= ~(1ULL << minSId);
          else aS1 &= ~(1ULL << (minSId - 64));
          P &= compat[v];
          continue;
        }
      } else {
        actS = 1000;
      }

      if (actP == need || actS == need) {
        if (actP == need && (actS > need || minPC <= minSC)) {
          uint64_t opt = minPOpt;
          const int base = static_cast<int>(minPWd) << 6;
          aP0 &= ~(1ULL << minPId);
          while (opt) {
            if constexpr (!Enum) {
              if (bestQ >= rootUB) return;
            }
            const int v = base + __builtin_ctzll(opt);
            opt &= opt - 1;
            if constexpr (Enum) chosen[depth] = static_cast<uint8_t>(v);
            search<Enum>(P & compat[v], depth + 1, aP0, aS0, aS1);
          }
        } else {
          BS<W> B = minSDom;
          if (minSId < 64) aS0 &= ~(1ULL << minSId);
          else aS1 &= ~(1ULL << (minSId - 64));
          while (B.any()) {
            if constexpr (!Enum) {
              if (bestQ >= rootUB) return;
            }
            const int v = B.popFirst();
            if constexpr (Enum) chosen[depth] = static_cast<uint8_t>(v);
            search<Enum>(P & compat[v], depth + 1, aP0, aS0, aS1);
          }
        }
        return;
      }

      const int slackP = actP - need;
      const int slackS = actS - need;
      const int minSlack = (slackP < slackS) ? slackP : slackS;
      if (minSlack <= 2) {
        if (minSlack >= 2 && !colorFeasible(P, need)) return;
        if (slackP < slackS || (slackP == slackS && minPC <= minSC)) {
          uint64_t opt = minPOpt;
          const int base = static_cast<int>(minPWd) << 6;
          aP0 &= ~(1ULL << minPId);
          while (opt) {
            if constexpr (!Enum) {
              if (bestQ >= rootUB) return;
            }
            const int v = base + __builtin_ctzll(opt);
            opt &= opt - 1;
            if constexpr (Enum) chosen[depth] = static_cast<uint8_t>(v);
            search<Enum>(P & compat[v], depth + 1, aP0, aS0, aS1);
          }
          P.w[minPWd] &= ~minPOpt;
          continue;
        } else {
          BS<W> B = minSDom;
          if (minSId < 64) aS0 &= ~(1ULL << minSId);
          else aS1 &= ~(1ULL << (minSId - 64));
          while (B.any()) {
            if constexpr (!Enum) {
              if (bestQ >= rootUB) return;
            }
            const int v = B.popFirst();
            if constexpr (Enum) chosen[depth] = static_cast<uint8_t>(v);
            search<Enum>(P & compat[v], depth + 1, aP0, aS0, aS1);
          }
          P.andNot(minSDom);
          continue;
        }
      } else {
        if constexpr (Enum) {
          BS<W> U = P;
          for (int k = 1; k < need && U.any(); ++k) {
            BS<W> Q = U;
            while (Q.any()) {
              const int v = Q.popFirst();
              U.reset(v);
              Q.andNot(compat[v]);
            }
          }
          while (U.any()) {
            const int v = U.popLast();
            P.reset(v);
            chosen[depth] = static_cast<uint8_t>(v);
            search<true>(P & compat[v], depth + 1, aP0, aS0, aS1);
          }
        } else {
          branchColorFindMax(P, depth, need, aP0, aS0, aS1);
        }
        return;
      }
    }
  }

  void run() {
    const int axisUB = (nP < nS) ? nP : nS;
    int bestSz = 0;
    for (int st = 0; st < 3; ++st) {
      if (st == 2 && bestSz >= axisUB) break;
      BS<W> P = allMask;
      int sz = 0;
      while (P.any()) {
        int v = -1;
        if (st == 0) {
          v = P.popLast();
        } else if (st == 1) {
          v = P.firstBit();
        } else {
          int mc = -1;
          BS<W> sc = P;
          while (sc.any()) {
            const int u = sc.popFirst();
            const int c = (P & compat[u]).count();
            if (c > mc) {
              mc = c;
              v = u;
            }
          }
        }
        ++sz;
        P &= compat[v];
      }
      if (sz > bestSz) {
        bestSz = sz;
        if (bestSz == axisUB) break;
      }
    }

    bestQ = bestSz;
    rootUB = axisUB;
    if (bestQ < rootUB) {
      BS<W> U = allMask;
      int c = 0;
      while (U.any()) {
        if (++c >= rootUB) break;
        BS<W> Q = U;
        while (Q.any()) {
          const int v = Q.popFirst();
          U.reset(v);
          Q.andNot(compat[v]);
        }
      }
      if (c < rootUB) rootUB = c;
    }

    const uint64_t aP0 = (1ULL << nP) - 1ULL;
    const uint64_t aS0 = (nS >= 64) ? ~0ULL : ((1ULL << nS) - 1ULL);
    const uint64_t aS1 = (nS > 64) ? ((1ULL << (nS - 64)) - 1ULL) : 0ULL;

    if (bestQ < rootUB) search<false>(allMask, 0, aP0, aS0, aS1);
    if (sink.compOut) sink.compOut->q = bestQ;
    search<true>(allMask, 0, aP0, aS0, aS1);
  }
};

template <int W>
__attribute__((noinline)) void dispatchHybrid(
    int n,
    int m,
    const int16_t localAt[12][12],
    bool transpose,
    int nP,
    int nS,
    OutputSink sink) {
  HybridSegmentSolver<W> s;
  s.V = m;
  s.nP = nP;
  s.nS = nS;
  s.sink = sink;
  s.allMask.clear();
  for (int j = 0; j < nS; ++j) s.sSeg[j].clear();

  struct Seg {
    uint8_t r, c0, len;
  };
  Seg segs[24];
  int sc = 0;
  for (int r = 0; r < n; ++r) {
    int c = 0;
    while (c < n) {
      const bool ok = transpose ? (localAt[c][r] >= 0) : (localAt[r][c] >= 0);
      if (!ok) {
        ++c;
        continue;
      }
      const int c0 = c;
      while (c < n && (transpose ? (localAt[c][r] >= 0) : (localAt[r][c] >= 0))) ++c;
      segs[sc++] = {static_cast<uint8_t>(r), static_cast<uint8_t>(c0), static_cast<uint8_t>(c - c0)};
    }
  }
  for (int i = 1; i < sc; ++i) {
    const Seg key = segs[i];
    int j = i - 1;
    while (j >= 0 && segs[j].len < key.len) {
      segs[j + 1] = segs[j];
      --j;
    }
    segs[j + 1] = key;
  }

  uint8_t bitOfId[144];
  int binLen[3] = {0, 0, 0};
  for (int i = 0; i < sc; ++i) {
    int bw = 0;
    while (bw < W - 1 && binLen[bw] + segs[i].len > 64) ++bw;
    const int base = (bw << 6) + binLen[bw];
    binLen[bw] += segs[i].len;
    s.pWord[i] = static_cast<uint8_t>(bw);
    uint64_t mask = 0;
    for (int k = 0; k < segs[i].len; ++k) {
      const int b = base + k;
      const int rr = transpose ? (segs[i].c0 + k) : segs[i].r;
      const int cc = transpose ? segs[i].r : (segs[i].c0 + k);
      bitOfId[localAt[rr][cc]] = static_cast<uint8_t>(b);
      s.bitPacked[b] = static_cast<uint8_t>((rr << 4) | cc);
      s.allMask.set(b);
      mask |= (1ULL << (b & 63));
    }
    s.pMask[i] = mask;
  }

  for (int i = 0; i < m; ++i) {
    const int b = bitOfId[i];
    s.compat[b] = s.allMask;
    s.compat[b].reset(b);
  }
  sweepAttacks<W, true>(n, localAt, bitOfId, transpose, s.compat, s.sSeg);
  s.run();
}

// Dense/Fragmented Engine (nPrimary > 2*N): Degeneracy-Ordered PureMCSSolver<W>
template <int W>
__attribute__((noinline)) void computeDegOrder(
    int n,
    int m,
    const int16_t localAt[12][12],
    uint8_t ord[144],
    uint8_t packedById[144]) {
  BS<W> allRaw;
  allRaw.clear();
  uint8_t idOfCell[144];
  for (int i = 0; i < m; ++i) {
    allRaw.set(i);
    idOfCell[i] = static_cast<uint8_t>(i);
  }
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      const int id = localAt[r][c];
      if (id >= 0) packedById[id] = static_cast<uint8_t>((r << 4) | c);
    }
  }
  static constexpr int MAX_B = (W == 3) ? 144 : (64 * W);
  BS<W> rawCompat[MAX_B];
  for (int i = 0; i < m; ++i) {
    rawCompat[i] = allRaw;
    rawCompat[i].reset(i);
  }
  sweepAttacks<W, false>(n, localAt, idOfCell, false, rawCompat, nullptr);

  uint8_t deg[144], alive[144];
  for (int i = 0; i < m; ++i) {
    deg[i] = static_cast<uint8_t>(rawCompat[i].count());
    alive[i] = 1;
  }
  for (int pos = m - 1; pos >= 0; --pos) {
    int pick = 0, bd = 999;
    for (int i = 0; i < m; ++i) {
      if (alive[i] && deg[i] < bd) {
        bd = deg[i];
        pick = i;
      }
    }
    alive[pick] = 0;
    ord[pos] = static_cast<uint8_t>(pick);
    BS<W> nb = rawCompat[pick];
    while (nb.any()) {
      const int j = nb.popFirst();
      if (alive[j]) --deg[j];
    }
  }
}

template <int W>
struct PureMCSSolver {
  static constexpr int MAX_B = (W == 3) ? 144 : (64 * W);
  int V = 0;
  int best = 0;
  int rootUB = 0;
  BS<W> allP;
  BS<W> compat[MAX_B];
  uint8_t bitPacked[MAX_B];
  uint8_t chosen[40];
  OutputSink sink;

  void mcsFindMax(BS<W> P, int depth) {
    if (best >= rootUB || depth + P.count() <= best) return;
    const int need = best - depth + 1;
    if (need == 2) {
      BS<W> B = P;
      {
        BS<W> Q = B;
        while (Q.any()) {
          const int u = Q.popFirst();
          B.reset(u);
          Q.andNot(compat[u]);
        }
      }
      while (B.any()) {
        if (best >= rootUB || depth + P.count() <= best) return;
        const int v = B.popLast();
        P.reset(v);
        const BS<W> sub = P & compat[v];
        if (sub.any()) {
          if (!sub.hasAtLeast2()) {
            if (depth + 2 > best) best = depth + 2;
          } else {
            mcsFindMax(sub, depth + 1);
          }
        }
      }
      return;
    }

    BS<W> U = P;
    int color = 0;
    while (color + 1 < need && U.any()) {
      ++color;
      BS<W> Q = U;
      while (Q.any()) {
        const int v = Q.popFirst();
        U.reset(v);
        Q.andNot(compat[v]);
      }
    }
    if (U.empty()) return;

    uint8_t brV[144], brC[144];
    int nb = 0;
    while (U.any()) {
      ++color;
      BS<W> Q = U;
      while (Q.any()) {
        const int v = Q.popFirst();
        U.reset(v);
        brV[nb] = static_cast<uint8_t>(v);
        brC[nb] = static_cast<uint8_t>(color);
        ++nb;
        Q.andNot(compat[v]);
      }
    }
    for (int i = nb - 1; i >= 0; --i) {
      if (best >= rootUB || depth + brC[i] <= best) break;
      const int v = brV[i];
      P.reset(v);
      const BS<W> nx = P & compat[v];
      if (nx.empty()) {
        if (depth + 1 > best) best = depth + 1;
      } else if (depth + 2 > best || nx.hasAtLeast2()) {
        mcsFindMax(nx, depth + 1);
      }
    }
  }

  void mcsEnumAll(BS<W> P, int depth) {
    const int need = best - depth;
    if (need == 0) {
      sink.emit(best, chosen, bitPacked);
      return;
    }
    if (need == 1) {
      while (P.any()) {
        chosen[depth] = static_cast<uint8_t>(P.popFirst());
        sink.emit(best, chosen, bitPacked);
      }
      return;
    }
    if (need == 2) {
      if (!P.hasAtLeast2()) return;
      BS<W> B = P;
      {
        BS<W> Q = B;
        while (Q.any()) {
          const int u = Q.popFirst();
          B.reset(u);
          Q.andNot(compat[u]);
        }
      }
      while (B.any()) {
        const int v = B.popLast();
        P.reset(v);
        BS<W> mates = P & compat[v];
        if (mates.any()) {
          chosen[depth] = static_cast<uint8_t>(v);
          while (mates.any()) {
            chosen[depth + 1] = static_cast<uint8_t>(mates.popFirst());
            sink.emit(best, chosen, bitPacked);
          }
        }
      }
      return;
    }
    if (P.count() < need) return;

    BS<W> U = P;
    for (int k = 1; k < need && U.any(); ++k) {
      BS<W> Q = U;
      while (Q.any()) {
        const int v = Q.popFirst();
        U.reset(v);
        Q.andNot(compat[v]);
      }
    }
    while (U.any()) {
      const int v = U.popLast();
      P.reset(v);
      chosen[depth] = static_cast<uint8_t>(v);
      const BS<W> nx = P & compat[v];
      if (need == 3 && !nx.hasAtLeast2()) continue;
      if (nx.any()) mcsEnumAll(nx, depth + 1);
    }
  }

  void run(int axisUB) {
    int bestSz = 0;
    BS<W> bestSet;
    bestSet.clear();
    for (int st = 0; st < 2; ++st) {
      BS<W> P = allP, cur;
      cur.clear();
      int sz = 0;
      while (P.any()) {
        const int v = (st == 0) ? P.popLast() : P.firstBit();
        cur.set(v);
        ++sz;
        P &= compat[v];
      }
      if (sz > bestSz) {
        bestSz = sz;
        bestSet = cur;
      }
    }

    BS<W> U = allP;
    int colUB = 0;
    while (U.any()) {
      ++colUB;
      if (colUB >= axisUB) break;
      BS<W> Q = U;
      while (Q.any()) {
        const int v = Q.popFirst();
        U.reset(v);
        Q.andNot(compat[v]);
      }
    }
    rootUB = (colUB < axisUB) ? colUB : axisUB;

    if (bestSz < rootUB) {
      bool imp = true;
      while (imp) {
        imp = false;
        uint8_t mem[40];
        int mc = 0;
        BS<W> tmp = bestSet;
        while (tmp.any()) mem[mc++] = static_cast<uint8_t>(tmp.popFirst());
        for (int i = 0; i < mc; ++i) {
          BS<W> al = allP;
          for (int j = 0; j < mc; ++j) {
            if (j != i) al &= compat[mem[j]];
          }
          BS<W> sc = al;
          while (sc.any()) {
            const int u = sc.popFirst();
            const BS<W> mates = sc & compat[u];
            if (mates.any()) {
              bestSet.reset(mem[i]);
              bestSet.set(u);
              bestSet.set(mates.firstBit());
              ++bestSz;
              imp = true;
              break;
            }
          }
          if (imp) break;
        }
      }
    }

    best = bestSz;
    if (best < rootUB) mcsFindMax(allP, 0);
    if (sink.compOut) sink.compOut->q = best;
    mcsEnumAll(allP, 0);
  }
};

template <int W>
__attribute__((noinline)) void dispatchPureMCS(
    int n,
    int m,
    const int16_t localAt[12][12],
    int axisUB,
    OutputSink sink) {
  uint8_t ord[144], packedById[144];
  computeDegOrder<W>(n, m, localAt, ord, packedById);

  PureMCSSolver<W> ms;
  ms.V = m;
  ms.sink = sink;
  ms.allP.clear();
  uint8_t bitOfId[144];
  for (int p = 0; p < m; ++p) {
    const int id = ord[p];
    bitOfId[id] = static_cast<uint8_t>(p);
    ms.bitPacked[p] = packedById[id];
    ms.allP.set(p);
  }
  for (int p = 0; p < m; ++p) {
    ms.compat[p] = ms.allP;
    ms.compat[p].reset(p);
  }
  sweepAttacks<W, false>(n, localAt, bitOfId, false, ms.compat, nullptr);
  ms.run(axisUB);
}

struct SmallN6Solver {
  int nSegs = 0;
  uint16_t segMask[18];
  uint16_t nextRowGrid[18];
  uint8_t segRow[18];
  uint32_t segSameRowMask = 0;
  uint8_t rowOrigPacked[6][6];
  uint8_t chosen[18];
  int maxQ = 0;
  OutputSink sink;

  void dfsFind(int s, uint16_t col, uint16_t d1, uint16_t d2, int d) {
    for (; s < nSegs; ++s) {
      if (d + (nSegs - s) <= maxQ) return;
      const uint16_t avail = segMask[s] & ~(col | d1 | d2);
      if (avail) {
        if (s + 1 == nSegs) {
          if (d + 1 > maxQ) maxQ = d + 1;
          return;
        }
        const bool sr = (segSameRowMask >> s) & 1u;
        const uint16_t ng = nextRowGrid[s];
        uint16_t a = avail;
        while (a) {
          const uint16_t b = a & static_cast<uint16_t>(-static_cast<int>(a));
          a ^= b;
          if (sr) {
            dfsFind(s + 1, col | b, d1 | b, d2 | b, d + 1);
          } else if (ng) {
            dfsFind(s + 1, (col | b) & ng, static_cast<uint16_t>(((d1 | b) << 1) & ng),
                    static_cast<uint16_t>(((d2 | b) >> 1) & ng), d + 1);
          } else {
            dfsFind(s + 1, 0, 0, 0, d + 1);
          }
        }
      }
      if (d + (nSegs - s - 1) <= maxQ) return;
      if (!((segSameRowMask >> s) & 1u)) {
        const uint16_t ng = nextRowGrid[s];
        if (ng) {
          col &= ng;
          d1 = static_cast<uint16_t>((d1 << 1) & ng);
          d2 = static_cast<uint16_t>((d2 >> 1) & ng);
        } else {
          col = 0;
          d1 = 0;
          d2 = 0;
        }
      }
    }
    if (d > maxQ) maxQ = d;
  }

  void dfsEnum(int s, uint16_t col, uint16_t d1, uint16_t d2, int d) {
    if (d == maxQ) {
      sink.emitPacked(maxQ, chosen);
      return;
    }
    for (; s < nSegs; ++s) {
      if (d + (nSegs - s) < maxQ) return;
      const uint16_t avail = segMask[s] & ~(col | d1 | d2);
      if (avail) {
        const uint8_t* rcRow = rowOrigPacked[segRow[s]];
        if (d + 1 == maxQ) {
          uint16_t a = avail;
          while (a) {
            const int c = __builtin_ctz(a);
            a &= a - 1;
            chosen[d] = rcRow[c];
            sink.emitPacked(maxQ, chosen);
          }
        } else {
          const bool sr = (segSameRowMask >> s) & 1u;
          const uint16_t ng = nextRowGrid[s];
          uint16_t a = avail;
          while (a) {
            const uint16_t b = a & static_cast<uint16_t>(-static_cast<int>(a));
            a ^= b;
            chosen[d] = rcRow[__builtin_ctz(b)];
            if (sr) {
              dfsEnum(s + 1, col | b, d1 | b, d2 | b, d + 1);
            } else if (ng) {
              dfsEnum(s + 1, (col | b) & ng, static_cast<uint16_t>(((d1 | b) << 1) & ng),
                      static_cast<uint16_t>(((d2 | b) >> 1) & ng), d + 1);
            } else {
              dfsEnum(s + 1, 0, 0, 0, d + 1);
            }
          }
        }
      }
      if (d + (nSegs - s - 1) < maxQ) return;
      if (!((segSameRowMask >> s) & 1u)) {
        const uint16_t ng = nextRowGrid[s];
        if (ng) {
          col &= ng;
          d1 = static_cast<uint16_t>((d1 << 1) & ng);
          d2 = static_cast<uint16_t>((d2 >> 1) & ng);
        } else {
          col = 0;
          d1 = 0;
          d2 = 0;
        }
      }
    }
  }
};

__attribute__((noinline)) void solveSmallN6(
    int n,
    const int16_t localAt[12][12],
    int rSeg,
    int cSeg,
    OutputSink sink) {
  SmallN6Solver s;
  s.sink = sink;
  const bool tr = (cSeg < rSeg);
  uint16_t grid[6];
  int freeTop = 0, freeBot = 0;
  for (int r = 0; r < n; ++r) {
    uint16_t m = 0;
    for (int c = 0; c < n; ++c) {
      if (tr ? (localAt[c][r] >= 0) : (localAt[r][c] >= 0)) m |= static_cast<uint16_t>(1u << c);
    }
    grid[r] = m;
    if (r < n / 2) freeTop += __builtin_popcount(m);
    else freeBot += __builtin_popcount(m);
  }
  const bool fv = (freeBot < freeTop);
  if (fv) {
    for (int r = 0; r < n / 2; ++r) std::swap(grid[r], grid[n - 1 - r]);
  }

  int nSegs = 0;
  for (int r = 0; r < n; ++r) {
    const uint16_t m = grid[r];
    const int origRBase = fv ? (n - 1 - r) : r;
    for (int c = 0; c < n; ++c) {
      const int origR = tr ? c : origRBase;
      const int origC = tr ? origRBase : c;
      s.rowOrigPacked[r][c] = static_cast<uint8_t>((origR << 4) | origC);
    }
    int c = 0;
    while (c < n) {
      if (!((m >> c) & 1u)) {
        ++c;
        continue;
      }
      uint16_t seg = 0;
      while (c < n && ((m >> c) & 1u)) {
        seg |= static_cast<uint16_t>(1u << c);
        ++c;
      }
      s.segRow[nSegs] = static_cast<uint8_t>(r);
      s.segMask[nSegs++] = seg;
    }
  }
  s.nSegs = nSegs;
  s.segSameRowMask = 0;
  for (int i = 0; i < nSegs; ++i) {
    if (i + 1 < nSegs && s.segRow[i + 1] == s.segRow[i]) {
      s.segSameRowMask |= (1u << i);
      s.nextRowGrid[i] = 0;
    } else if (i + 1 < nSegs && s.segRow[i + 1] == s.segRow[i] + 1) {
      s.nextRowGrid[i] = grid[s.segRow[i] + 1];
    } else {
      s.nextRowGrid[i] = 0;
    }
  }

  int greedyQ = 0;
  {
    uint16_t col = 0, d1 = 0, d2 = 0;
    for (int i = 0; i < nSegs; ++i) {
      const uint16_t a = s.segMask[i] & ~(col | d1 | d2);
      if (a) {
        const uint16_t b = a & static_cast<uint16_t>(-static_cast<int>(a));
        col |= b;
        d1 |= b;
        d2 |= b;
        ++greedyQ;
      }
      if (!((s.segSameRowMask >> i) & 1u)) {
        const uint16_t ng = s.nextRowGrid[i];
        col &= ng;
        d1 = static_cast<uint16_t>((d1 << 1) & ng);
        d2 = static_cast<uint16_t>((d2 >> 1) & ng);
      }
    }
  }

  s.maxQ = greedyQ;
  if (s.maxQ < nSegs) s.dfsFind(0, 0, 0, 0, 0);
  if (sink.compOut) sink.compOut->q = s.maxQ;
  s.dfsEnum(0, 0, 0, 0, 0);
}

__attribute__((noinline)) void solveComponent(
    int n,
    int m,
    const uint8_t* compPacked,
    OutputSink sink) {
  int16_t localAt[12][12];
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) localAt[r][c] = -1;
  }
  for (int i = 0; i < m; ++i) {
    const uint8_t pk = compPacked[i];
    localAt[pk >> 4][pk & 15] = static_cast<int16_t>(i);
  }

  int rSeg = 0, cSeg = 0;
  for (int r = 0; r < n; ++r) {
    bool in = false;
    for (int c = 0; c < n; ++c) {
      if (localAt[r][c] >= 0) {
        if (!in) {
          ++rSeg;
          in = true;
        }
      } else {
        in = false;
      }
    }
  }
  for (int c = 0; c < n; ++c) {
    bool in = false;
    for (int r = 0; r < n; ++r) {
      if (localAt[r][c] >= 0) {
        if (!in) {
          ++cSeg;
          in = true;
        }
      } else {
        in = false;
      }
    }
  }

  if (n <= 6) {
    solveSmallN6(n, localAt, rSeg, cSeg, sink);
    return;
  }

  const bool transpose = (cSeg < rSeg);
  const int nP = transpose ? cSeg : rSeg;
  const int nS = transpose ? rSeg : cSeg;

  if (nP > 2 * n) {
    if (m <= 64) dispatchPureMCS<1>(n, m, localAt, nP, sink);
    else if (m <= 128) dispatchPureMCS<2>(n, m, localAt, nP, sink);
    else dispatchPureMCS<3>(n, m, localAt, nP, sink);
    return;
  }

  if (m <= 64) {
    dispatchHybrid<1>(n, m, localAt, transpose, nP, nS, sink);
    return;
  }

  int segLens[24];
  int sc = 0;
  for (int r = 0; r < n; ++r) {
    int c = 0;
    while (c < n) {
      if (transpose ? (localAt[c][r] < 0) : (localAt[r][c] < 0)) {
        ++c;
        continue;
      }
      const int c0 = c;
      while (c < n && (transpose ? (localAt[c][r] >= 0) : (localAt[r][c] >= 0))) ++c;
      segLens[sc++] = c - c0;
    }
  }
  for (int i = 1; i < sc; ++i) {
    const int key = segLens[i];
    int j = i - 1;
    while (j >= 0 && segLens[j] < key) {
      segLens[j + 1] = segLens[j];
      --j;
    }
    segLens[j + 1] = key;
  }
  int b0 = 0, b1 = 0;
  bool fits2 = true;
  for (int i = 0; i < sc; ++i) {
    if (b0 + segLens[i] <= 64) b0 += segLens[i];
    else if (b1 + segLens[i] <= 64) b1 += segLens[i];
    else {
      fits2 = false;
      break;
    }
  }
  if (fits2) dispatchHybrid<2>(n, m, localAt, transpose, nP, nS, sink);
  else dispatchHybrid<3>(n, m, localAt, transpose, nP, nS, sink);
}

// Returns: 0 = K==0, 1 = K==1 (packed in forcedPacked[0]), 2 = W==0 && n>=4, 3 = decomposed.
__attribute__((noinline)) int decomposeBoard(
    int n,
    const std::vector<std::string>& grid,
    uint8_t forcedPacked[144],
    int& numForced,
    uint8_t compStart[73],
    uint8_t compCells[144],
    int& numNT) {
  int16_t idAt[12][12];
  uint8_t cellPacked[144];
  int K = 0, walls = 0;
  for (int r = 0; r < n; ++r) {
    const std::string& row = grid[r];
    for (int c = 0; c < n; ++c) {
      if (row[c] == 'W') {
        idAt[r][c] = -1;
        ++walls;
      } else {
        idAt[r][c] = static_cast<int16_t>(K);
        cellPacked[K] = static_cast<uint8_t>((r << 4) | c);
        ++K;
      }
    }
  }

  if (K == 0) return 0;
  if (K == 1) {
    forcedPacked[0] = cellPacked[0];
    return 1;
  }
  if (walls == 0 && n >= 4) return 2;

  uint8_t parent[144];
  for (int i = 0; i < K; ++i) parent[i] = static_cast<uint8_t>(i);
  auto findRoot = [&](int x) {
    int r = x;
    while (parent[r] != r) r = parent[r];
    while (parent[x] != r) {
      const int nx = parent[x];
      parent[x] = static_cast<uint8_t>(r);
      x = nx;
    }
    return r;
  };
  auto link = [&](int a, int b) {
    if (a < 0 || b < 0) return;
    const int ra = findRoot(a), rb = findRoot(b);
    if (ra != rb) parent[rb] = static_cast<uint8_t>(ra);
  };
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      const int a = idAt[r][c];
      if (a < 0) continue;
      if (c + 1 < n) link(a, idAt[r][c + 1]);
      if (r + 1 < n) {
        link(a, idAt[r + 1][c]);
        if (c + 1 < n) link(a, idAt[r + 1][c + 1]);
        if (c > 0) link(a, idAt[r + 1][c - 1]);
      }
    }
  }

  uint8_t compId[144], compCnt[144];
  for (int i = 0; i < K; ++i) compId[i] = 255;
  int numComps = 0;
  for (int i = 0; i < K; ++i) {
    const int root = findRoot(i);
    if (compId[root] == 255) {
      compCnt[numComps] = 0;
      compId[root] = static_cast<uint8_t>(numComps++);
    }
    ++compCnt[compId[root]];
  }

  numForced = 0;
  numNT = 0;
  int8_t ntOfComp[144];
  uint8_t compWrite[72];
  compStart[0] = 0;
  for (int cid = 0; cid < numComps; ++cid) {
    const int sz = compCnt[cid];
    if (sz == 1) {
      ntOfComp[cid] = -1;
    } else {
      const int t = numNT++;
      ntOfComp[cid] = static_cast<int8_t>(t);
      compWrite[t] = compStart[t];
      compStart[t + 1] = static_cast<uint8_t>(compStart[t] + sz);
    }
  }

  for (int i = 0; i < K; ++i) {
    const int cid = compId[findRoot(i)];
    const int8_t t = ntOfComp[cid];
    if (t < 0) forcedPacked[numForced++] = cellPacked[i];
    else compCells[compWrite[t]++] = cellPacked[i];
  }
  return 3;
}

}  // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  if (n <= 0) return {};

  uint8_t forcedPacked[144], compStart[73], compCells[144];
  int numForced = 0, numNT = 0;
  const int st = decomposeBoard(n, grid, forcedPacked, numForced, compStart, compCells, numNT);
  if (st == 0) return {Board()};
  if (st == 1) return {{{forcedPacked[0] >> 4, forcedPacked[0] & 15}}};
  if (st == 2) return EmptyBoardD4Solver(n).run();

  std::vector<Board> out;
  if (numNT == 0) {
    out.emplace_back(numForced);
    Cell* dst = out.back().data();
    for (int i = 0; i < numForced; ++i) dst[i] = {forcedPacked[i] >> 4, forcedPacked[i] & 15};
    return out;
  }

  // Direct-to-output zero-staging fast path for single non-trivial component
  if (numNT == 1) {
    const int sz = compStart[1] - compStart[0];
    const uint8_t* cells = compCells + compStart[0];
    if (sz == 2) {
      out.resize(2);
      for (int k = 0; k < 2; ++k) {
        out[k].resize(static_cast<size_t>(numForced) + 1);
        Cell* dst = out[k].data();
        for (int i = 0; i < numForced; ++i) *dst++ = {forcedPacked[i] >> 4, forcedPacked[i] & 15};
        *dst = {cells[k] >> 4, cells[k] & 15};
      }
    } else {
      OutputSink sink;
      sink.directOut = &out;
      sink.forcedPacked = forcedPacked;
      sink.numForced = numForced;
      solveComponent(n, sz, cells, sink);
    }
    return out;
  }

  // Multi-component Cartesian product
  std::vector<CompOut> parts(static_cast<size_t>(numNT));
  int totalQ = numForced;
  size_t totalBoards = 1;
  for (int t = 0; t < numNT; ++t) {
    const int sz = compStart[t + 1] - compStart[t];
    const uint8_t* cells = compCells + compStart[t];
    if (sz == 2) {
      parts[t].q = 1;
      parts[t].count = 2;
      parts[t].flatPacked = {cells[0], cells[1]};
    } else {
      OutputSink sink;
      sink.compOut = &parts[t];
      solveComponent(n, sz, cells, sink);
    }
    totalQ += parts[t].q;
    totalBoards *= parts[t].count;
  }

  out.reserve(totalBoards);
  size_t idx[72];
  for (int t = 0; t < numNT; ++t) idx[t] = 0;
  for (;;) {
    out.emplace_back(totalQ);
    Cell* dst = out.back().data();
    for (int f = 0; f < numForced; ++f) *dst++ = {forcedPacked[f] >> 4, forcedPacked[f] & 15};
    for (int t = 0; t < numNT; ++t) {
      const CompOut& p = parts[t];
      const uint8_t* src = p.flatPacked.data() + idx[t] * static_cast<size_t>(p.q);
      for (int k = 0; k < p.q; ++k) {
        const uint8_t pk = src[k];
        *dst++ = {pk >> 4, pk & 15};
      }
    }
    int pos = numNT - 1;
    while (pos >= 0 && ++idx[pos] == parts[pos].count) idx[pos--] = 0;
    if (pos < 0) break;
  }
  return out;
}
