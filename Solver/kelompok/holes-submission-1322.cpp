#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

template<int N>
struct UnifiedHolesSolver {
  static constexpr int M = N - 1;
  static constexpr unsigned FULL = (1u << N) - 1u;
  static constexpr int L = (N - 1) >> 1;

  bool d4Mode;
  bool allValid;
  bool transpose;
  bool mirrorOut;
  int mode;
  int qVal;
  uint16_t rowMask[N];
  const uint8_t (*cellMask)[N];
  int col[N];
  std::vector<std::vector<int>> out;

  static inline int distCenter(int r) {
    const int d = 2 * r - M;
    return d < 0 ? -d : d;
  }

  static inline unsigned pickCenterBit(unsigned mask) {
    if constexpr (N == 12) {
      unsigned m = mask & 0x00F0u;
      if (m) return m & (0u - m);
      m = mask & 0x03FCu;
      if (m) return m & (0u - m);
    } else if constexpr (N == 11) {
      unsigned m = mask & 0x0070u;
      if (m) return m & (0u - m);
      m = mask & 0x01FCu;
      if (m) return m & (0u - m);
    } else if constexpr (N == 10) {
      unsigned m = mask & 0x003Cu;
      if (m) return m & (0u - m);
    }
    return mask & (0u - mask);
  }

  inline unsigned freeIn(int r, unsigned cols, unsigned d1, unsigned d2) const {
    return rowMask[r] & ~cols & ~(d1 >> r) & ~(d2 >> (M - r));
  }

  __attribute__((noinline)) void emitDirect() {
    if (!transpose) {
      out.emplace_back(col, col + N);
      if (mirrorOut) {
        int buf[N];
        for (int r = 0; r < N; ++r) buf[r] = M - col[r];
        out.emplace_back(buf, buf + N);
      }
    } else {
      uint8_t inv[N];
      for (int r = 0; r < N; ++r) inv[col[r]] = static_cast<uint8_t>(r);
      out.emplace_back(inv, inv + N);
      if (mirrorOut) {
        int buf[N];
        for (int r = 0; r < N; ++r) buf[r] = inv[M - r];
        out.emplace_back(buf, buf + N);
      }
    }
  }

  __attribute__((noinline)) void emitD4() {
    unsigned valid = 0xFFu;
    if (!allValid) {
      if constexpr (N == 12) {
        valid = cellMask[0][col[0]] & cellMask[1][col[1]] & cellMask[2][col[2]] & cellMask[3][col[3]];
        if (!valid) return;
        valid &= cellMask[4][col[4]] & cellMask[5][col[5]] & cellMask[6][col[6]] & cellMask[7][col[7]];
        if (!valid) return;
        valid &= cellMask[8][col[8]] & cellMask[9][col[9]] & cellMask[10][col[10]] & cellMask[11][col[11]];
        if (!valid) return;
      } else {
        for (int r = 0; r < N; ++r) {
          valid &= cellMask[r][col[r]];
          if (!valid) return;
        }
      }
    }

    uint8_t inv[N];
    bool hasInv = false;

    if constexpr ((N & 1) == 0) {
      if (mode != 0) {
        constexpr int R = L + 1;
        const int q = qVal, mq = M - q;
        const bool t3 = (col[R] == mq);
        const bool t4 = (col[q] == L), t5 = (col[mq] == L);
        const bool t6 = (col[q] == R), t7 = (col[mq] == R);
        bool sym180 = false, sym90 = false;
        if (t3) {
          int r = 0;
          for (; r < N; ++r) {
            const int v = M - col[M - r], c = col[r];
            if (v != c) { if (v < c) return; break; }
          }
          if (r == N) sym180 = true;
        }
        if (t4 | t5 | t6 | t7) {
          for (int r = 0; r < N; ++r) inv[col[r]] = r;
          hasInv = true;
          if (t4) {
            for (int r = 0; r < N; ++r) {
              const int v = inv[r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
          }
          if (t5) {
            int r = 0;
            for (; r < N; ++r) {
              const int v = M - inv[r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
            if (r == N) sym90 = true;
          }
          if (t6 && !sym90) {
            int r = 0;
            for (; r < N; ++r) {
              const int v = inv[M - r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
            if (r == N) sym90 = true;
          }
          if (t7) {
            for (int r = 0; r < N; ++r) {
              const int v = M - inv[M - r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
          }
        }
        if (sym90) valid &= 0x03u;
        else if (sym180) valid &= 0x33u;
        if (!valid) return;
      }
    } else {
      constexpr int H = L;
      const int q = qVal, mq = M - q;
      if (mode == 0) {
        const bool t3 = (col[H + 1] == mq);
        const bool t4 = (col[q] == H - 1), t5 = (col[mq] == H - 1);
        const bool t6 = (col[q] == H + 1), t7 = (col[mq] == H + 1);
        bool sym180 = false, sym90 = false;
        if (t3) {
          int r = 0;
          for (; r < N; ++r) {
            const int v = M - col[M - r], c = col[r];
            if (v != c) { if (v < c) return; break; }
          }
          if (r == N) sym180 = true;
        }
        if (t4 | t5 | t6 | t7) {
          for (int r = 0; r < N; ++r) inv[col[r]] = r;
          hasInv = true;
          if (t4) {
            for (int r = 0; r < N; ++r) {
              const int v = inv[r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
          }
          if (t5) {
            int r = 0;
            for (; r < N; ++r) {
              const int v = M - inv[r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
            if (r == N) sym90 = true;
          }
          if (t6 && !sym90) {
            int r = 0;
            for (; r < N; ++r) {
              const int v = inv[M - r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
            if (r == N) sym90 = true;
          }
          if (t7) {
            for (int r = 0; r < N; ++r) {
              const int v = M - inv[M - r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
          }
        }
        if (sym90) valid &= 0x03u;
        else if (sym180) valid &= 0x33u;
        if (!valid) return;
      } else {
        const bool tL = (col[q] == H), tR = (col[mq] == H);
        if (tL | tR) {
          for (int r = 0; r < N; ++r) inv[col[r]] = r;
          hasInv = true;
          if (tL) {
            if (inv[H - 1] < inv[H + 1]) {
              for (int r = 0; r < N; ++r) {
                const int v = inv[r], c = col[r];
                if (v != c) { if (v < c) return; break; }
              }
            } else {
              for (int r = 0; r < N; ++r) {
                const int v = inv[M - r], c = col[r];
                if (v != c) { if (v < c) return; break; }
              }
            }
          }
          if (tR) {
            if (M - inv[H - 1] < M - inv[H + 1]) {
              for (int r = 0; r < N; ++r) {
                const int v = M - inv[r], c = col[r];
                if (v != c) { if (v < c) return; break; }
              }
            } else {
              for (int r = 0; r < N; ++r) {
                const int v = M - inv[M - r], c = col[r];
                if (v != c) { if (v < c) return; break; }
              }
            }
          }
        }
      }
    }

    int buf[N];
    if (valid & 0x0Fu) {
      if (valid & 1u) out.emplace_back(col, col + N);
      if (valid & 2u) { for (int r = 0; r < N; ++r) buf[r] = M - col[r]; out.emplace_back(buf, buf + N); }
      if (valid & 4u) { for (int r = 0; r < N; ++r) buf[r] = col[M - r]; out.emplace_back(buf, buf + N); }
      if (valid & 8u) { for (int r = 0; r < N; ++r) buf[r] = M - col[M - r]; out.emplace_back(buf, buf + N); }
    }
    if (valid & 0xF0u) {
      if (!hasInv) for (int r = 0; r < N; ++r) inv[col[r]] = r;
      if (valid & 16u) out.emplace_back(inv, inv + N);
      if (valid & 32u) { for (int r = 0; r < N; ++r) buf[r] = M - inv[r]; out.emplace_back(buf, buf + N); }
      if (valid & 64u) { for (int r = 0; r < N; ++r) buf[r] = inv[M - r]; out.emplace_back(buf, buf + N); }
      if (valid & 128u) { for (int r = 0; r < N; ++r) buf[r] = M - inv[M - r]; out.emplace_back(buf, buf + N); }
    }
  }

  inline void onLeaf() {
    if (d4Mode) emitD4();
    else emitDirect();
  }

  inline void finish3(int r0, int r1, int r2, unsigned a0, unsigned a1, unsigned a2, unsigned rem3) {
    if (!(a0 & (a0 - 1u))) {
    } else if (!(a1 & (a1 - 1u))) {
      int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta;
    } else if (!(a2 & (a2 - 1u))) {
      int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta;
    } else if (a0 == rem3) {
      if (a1 != rem3) { int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta; }
      else if (a2 != rem3) { int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta; }
    }
    const int d01 = r0 < r1 ? r1 - r0 : r0 - r1;
    const int d02 = r0 < r2 ? r2 - r0 : r0 - r2;
    const int d12 = r1 < r2 ? r2 - r1 : r1 - r2;
    while (a0) {
      const unsigned b0 = a0 & (0u - a0); a0 ^= b0;
      const unsigned rrem = rem3 ^ b0;
      const unsigned x = rrem & (0u - rrem);
      const unsigned y = rrem ^ x;
      if ((x << d12) == y) continue;
      const unsigned n1 = a1 & ~(b0 | (b0 << d01) | (b0 >> d01));
      const unsigned n2 = a2 & ~(b0 | (b0 << d02) | (b0 >> d02));
      const bool xy = ((n1 & x) != 0u) && ((n2 & y) != 0u);
      const bool yx = ((n1 & y) != 0u) && ((n2 & x) != 0u);
      if (!xy && !yx) continue;
      col[r0] = __builtin_ctz(b0);
      const int cx = __builtin_ctz(x), cy = __builtin_ctz(y);
      if (xy) { col[r1] = cx; col[r2] = cy; onLeaf(); }
      if (yx) { col[r1] = cy; col[r2] = cx; onLeaf(); }
    }
  }

  __attribute__((noinline)) void finish4(int r0, int r1, int r2, int r3,
                      unsigned a0, unsigned a1, unsigned a2, unsigned a3, unsigned rem4) {
    if (!(a0 & (a0 - 1u))) {
    } else if (!(a1 & (a1 - 1u))) {
      int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta;
    } else if (!(a2 & (a2 - 1u))) {
      int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta;
    } else if (!(a3 & (a3 - 1u))) {
      int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta;
    } else {
      int c0 = __builtin_popcount(a0);
      int c1 = __builtin_popcount(a1);
      int c2 = __builtin_popcount(a2);
      int c3 = __builtin_popcount(a3);
      if (c1 < c0) { int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta; c0 = c1; }
      if (c2 < c0) { int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta; c0 = c2; }
      if (c3 < c0) { int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta; }
    }
    const int d01 = r0 < r1 ? r1 - r0 : r0 - r1;
    const int d02 = r0 < r2 ? r2 - r0 : r0 - r2;
    const int d03 = r0 < r3 ? r3 - r0 : r0 - r3;
    while (a0) {
      const unsigned b0 = a0 & (0u - a0); a0 ^= b0;
      const unsigned rem3 = rem4 ^ b0;
      const unsigned n1 = a1 & ~(b0 | (b0 << d01) | (b0 >> d01)); if (!n1) continue;
      const unsigned n2 = a2 & ~(b0 | (b0 << d02) | (b0 >> d02)); if (!n2) continue;
      const unsigned n3 = a3 & ~(b0 | (b0 << d03) | (b0 >> d03)); if (!n3) continue;
      if ((n1 | n2 | n3) != rem3) continue;
      col[r0] = __builtin_ctz(b0);
      finish3(r1, r2, r3, n1, n2, n3, rem3);
    }
  }

  __attribute__((noinline)) void finish5(int r0, int r1, int r2, int r3, int r4,
               unsigned a0, unsigned a1, unsigned a2, unsigned a3, unsigned a4, unsigned rem5) {
    if (!(a0 & (a0 - 1u))) {
    } else if (!(a1 & (a1 - 1u))) {
      int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta;
    } else if (!(a2 & (a2 - 1u))) {
      int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta;
    } else if (!(a3 & (a3 - 1u))) {
      int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta;
    } else if (!(a4 & (a4 - 1u))) {
      int tr = r0; r0 = r4; r4 = tr; unsigned ta = a0; a0 = a4; a4 = ta;
    } else {
      const unsigned o01 = a0 | a1, p01 = a0 & a1, o23 = a2 | a3, p23 = a2 & a3;
      const unsigned lon = rem5 & ~(p01 | p23 | (o01 & o23) | ((o01 | o23) & a4));
      if (lon) {
        const unsigned bit = lon & (0u - lon);
        if (a1 & bit) { int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta; }
        else if (a2 & bit) { int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta; }
        else if (a3 & bit) { int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta; }
        else if (a4 & bit) { int tr = r0; r0 = r4; r4 = tr; unsigned ta = a0; a0 = a4; a4 = ta; }
        a0 = bit;
      } else {
        int c0 = __builtin_popcount(a0);
        int c1 = __builtin_popcount(a1);
        int c2 = __builtin_popcount(a2);
        int c3 = __builtin_popcount(a3);
        int c4 = __builtin_popcount(a4);
        if (c1 < c0) { int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta; c0 = c1; }
        if (c2 < c0) { int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta; c0 = c2; }
        if (c3 < c0) { int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta; c0 = c3; }
        if (c4 < c0) { int tr = r0; r0 = r4; r4 = tr; unsigned ta = a0; a0 = a4; a4 = ta; }
      }
    }
    const int d01 = r0 < r1 ? r1 - r0 : r0 - r1;
    const int d02 = r0 < r2 ? r2 - r0 : r0 - r2;
    const int d03 = r0 < r3 ? r3 - r0 : r0 - r3;
    const int d04 = r0 < r4 ? r4 - r0 : r0 - r4;
    while (a0) {
      const unsigned b0 = a0 & (0u - a0); a0 ^= b0;
      const unsigned rem4 = rem5 ^ b0;
      const unsigned n1 = a1 & ~(b0 | (b0 << d01) | (b0 >> d01)); if (!n1) continue;
      const unsigned n2 = a2 & ~(b0 | (b0 << d02) | (b0 >> d02)); if (!n2) continue;
      const unsigned n3 = a3 & ~(b0 | (b0 << d03) | (b0 >> d03)); if (!n3) continue;
      const unsigned n4 = a4 & ~(b0 | (b0 << d04) | (b0 >> d04)); if (!n4) continue;
      if ((n1 | n2 | n3 | n4) != rem4) continue;
      col[r0] = __builtin_ctz(b0);
      finish4(r1, r2, r3, r4, n1, n2, n3, n4, rem4);
    }
  }

  __attribute__((noinline)) void finish6(int r0, int r1, int r2, int r3, int r4, int r5,
               unsigned a0, unsigned a1, unsigned a2, unsigned a3, unsigned a4, unsigned a5, unsigned rem6) {
    if (!(a0 & (a0 - 1u))) {
    } else if (!(a1 & (a1 - 1u))) {
      int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta;
    } else if (!(a2 & (a2 - 1u))) {
      int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta;
    } else if (!(a3 & (a3 - 1u))) {
      int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta;
    } else if (!(a4 & (a4 - 1u))) {
      int tr = r0; r0 = r4; r4 = tr; unsigned ta = a0; a0 = a4; a4 = ta;
    } else if (!(a5 & (a5 - 1u))) {
      int tr = r0; r0 = r5; r5 = tr; unsigned ta = a0; a0 = a5; a5 = ta;
    } else {
      const unsigned o01 = a0 | a1, p01 = a0 & a1, o23 = a2 | a3, p23 = a2 & a3, o45 = a4 | a5, p45 = a4 & a5;
      const unsigned o03 = o01 | o23;
      const unsigned lon = rem6 & ~(p01 | p23 | p45 | (o01 & o23) | (o03 & o45));
      if (lon) {
        const unsigned bit = lon & (0u - lon);
        if (a1 & bit) { int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta; }
        else if (a2 & bit) { int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta; }
        else if (a3 & bit) { int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta; }
        else if (a4 & bit) { int tr = r0; r0 = r4; r4 = tr; unsigned ta = a0; a0 = a4; a4 = ta; }
        else if (a5 & bit) { int tr = r0; r0 = r5; r5 = tr; unsigned ta = a0; a0 = a5; a5 = ta; }
        a0 = bit;
      } else {
        int c0 = __builtin_popcount(a0);
        int c1 = __builtin_popcount(a1);
        int c2 = __builtin_popcount(a2);
        int c3 = __builtin_popcount(a3);
        int c4 = __builtin_popcount(a4);
        int c5 = __builtin_popcount(a5);
        if (c1 < c0) { int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta; c0 = c1; }
        if (c2 < c0) { int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta; c0 = c2; }
        if (c3 < c0) { int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta; c0 = c3; }
        if (c4 < c0) { int tr = r0; r0 = r4; r4 = tr; unsigned ta = a0; a0 = a4; a4 = ta; c0 = c4; }
        if (c5 < c0) { int tr = r0; r0 = r5; r5 = tr; unsigned ta = a0; a0 = a5; a5 = ta; }
      }
    }
    const int d01 = r0 < r1 ? r1 - r0 : r0 - r1;
    const int d02 = r0 < r2 ? r2 - r0 : r0 - r2;
    const int d03 = r0 < r3 ? r3 - r0 : r0 - r3;
    const int d04 = r0 < r4 ? r4 - r0 : r0 - r4;
    const int d05 = r0 < r5 ? r5 - r0 : r0 - r5;
    while (a0) {
      const unsigned b0 = a0 & (0u - a0); a0 ^= b0;
      const unsigned rem5 = rem6 ^ b0;
      const unsigned n1 = a1 & ~(b0 | (b0 << d01) | (b0 >> d01)); if (!n1) continue;
      const unsigned n2 = a2 & ~(b0 | (b0 << d02) | (b0 >> d02)); if (!n2) continue;
      const unsigned n3 = a3 & ~(b0 | (b0 << d03) | (b0 >> d03)); if (!n3) continue;
      const unsigned n4 = a4 & ~(b0 | (b0 << d04) | (b0 >> d04)); if (!n4) continue;
      const unsigned n5 = a5 & ~(b0 | (b0 << d05) | (b0 >> d05)); if (!n5) continue;
      if ((n1 | n2 | n3 | n4 | n5) != rem5) continue;
      col[r0] = __builtin_ctz(b0);
      finish5(r1, r2, r3, r4, r5, n1, n2, n3, n4, n5, rem5);
    }
  }

  __attribute__((noinline)) void finish7(int r0, int r1, int r2, int r3, int r4, int r5, int r6,
               unsigned a0, unsigned a1, unsigned a2, unsigned a3, unsigned a4, unsigned a5, unsigned a6, unsigned rem7) {
    if (!(a0 & (a0 - 1u))) {
    } else if (!(a1 & (a1 - 1u))) { int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta; }
    else if (!(a2 & (a2 - 1u))) { int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta; }
    else if (!(a3 & (a3 - 1u))) { int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta; }
    else if (!(a4 & (a4 - 1u))) { int tr = r0; r0 = r4; r4 = tr; unsigned ta = a0; a0 = a4; a4 = ta; }
    else if (!(a5 & (a5 - 1u))) { int tr = r0; r0 = r5; r5 = tr; unsigned ta = a0; a0 = a5; a5 = ta; }
    else if (!(a6 & (a6 - 1u))) { int tr = r0; r0 = r6; r6 = tr; unsigned ta = a0; a0 = a6; a6 = ta; }
    else {
      const unsigned o01 = a0 | a1, p01 = a0 & a1, o23 = a2 | a3, p23 = a2 & a3, o45 = a4 | a5, p45 = a4 & a5;
      const unsigned o03 = o01 | o23, o05 = o03 | o45;
      const unsigned lon = rem7 & ~(p01 | p23 | p45 | (o01 & o23) | (o03 & o45) | (o05 & a6));
      if (lon) {
        const unsigned bit = lon & (0u - lon);
        if (a1 & bit) { int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta; }
        else if (a2 & bit) { int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta; }
        else if (a3 & bit) { int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta; }
        else if (a4 & bit) { int tr = r0; r0 = r4; r4 = tr; unsigned ta = a0; a0 = a4; a4 = ta; }
        else if (a5 & bit) { int tr = r0; r0 = r5; r5 = tr; unsigned ta = a0; a0 = a5; a5 = ta; }
        else if (a6 & bit) { int tr = r0; r0 = r6; r6 = tr; unsigned ta = a0; a0 = a6; a6 = ta; }
        a0 = bit;
      } else {
        int c0 = __builtin_popcount(a0), c1 = __builtin_popcount(a1), c2 = __builtin_popcount(a2),
            c3 = __builtin_popcount(a3), c4 = __builtin_popcount(a4), c5 = __builtin_popcount(a5), c6 = __builtin_popcount(a6);
        if (c1 < c0) { int tr = r0; r0 = r1; r1 = tr; unsigned ta = a0; a0 = a1; a1 = ta; c0 = c1; }
        if (c2 < c0) { int tr = r0; r0 = r2; r2 = tr; unsigned ta = a0; a0 = a2; a2 = ta; c0 = c2; }
        if (c3 < c0) { int tr = r0; r0 = r3; r3 = tr; unsigned ta = a0; a0 = a3; a3 = ta; c0 = c3; }
        if (c4 < c0) { int tr = r0; r0 = r4; r4 = tr; unsigned ta = a0; a0 = a4; a4 = ta; c0 = c4; }
        if (c5 < c0) { int tr = r0; r0 = r5; r5 = tr; unsigned ta = a0; a0 = a5; a5 = ta; c0 = c5; }
        if (c6 < c0) { int tr = r0; r0 = r6; r6 = tr; unsigned ta = a0; a0 = a6; a6 = ta; }
      }
    }
    const int d01 = r0 < r1 ? r1 - r0 : r0 - r1;
    const int d02 = r0 < r2 ? r2 - r0 : r0 - r2;
    const int d03 = r0 < r3 ? r3 - r0 : r0 - r3;
    const int d04 = r0 < r4 ? r4 - r0 : r0 - r4;
    const int d05 = r0 < r5 ? r5 - r0 : r0 - r5;
    const int d06 = r0 < r6 ? r6 - r0 : r0 - r6;
    while (a0) {
      const unsigned b0 = a0 & (0u - a0); a0 ^= b0;
      const unsigned rem6 = rem7 ^ b0;
      const unsigned n1 = a1 & ~(b0 | (b0 << d01) | (b0 >> d01)); if (!n1) continue;
      const unsigned n2 = a2 & ~(b0 | (b0 << d02) | (b0 >> d02)); if (!n2) continue;
      const unsigned n3 = a3 & ~(b0 | (b0 << d03) | (b0 >> d03)); if (!n3) continue;
      const unsigned n4 = a4 & ~(b0 | (b0 << d04) | (b0 >> d04)); if (!n4) continue;
      const unsigned n5 = a5 & ~(b0 | (b0 << d05) | (b0 >> d05)); if (!n5) continue;
      const unsigned n6 = a6 & ~(b0 | (b0 << d06) | (b0 >> d06)); if (!n6) continue;
      if ((n1 | n2 | n3 | n4 | n5 | n6) != rem6) continue;
      col[r0] = __builtin_ctz(b0);
      finish6(r1, r2, r3, r4, r5, r6, n1, n2, n3, n4, n5, n6, rem6);
    }
  }

  void search(int rem, unsigned rows, unsigned cols, unsigned d1, unsigned d2) {
    for (;;) {
      if (rem == 7) {
        const int r0 = __builtin_ctz(rows); unsigned t = rows & (rows - 1u);
        const int r1 = __builtin_ctz(t); t &= t - 1u;
        const int r2 = __builtin_ctz(t); t &= t - 1u;
        const int r3 = __builtin_ctz(t); t &= t - 1u;
        const int r4 = __builtin_ctz(t); t &= t - 1u;
        const int r5 = __builtin_ctz(t); t &= t - 1u;
        const int r6 = __builtin_ctz(t);
        unsigned a0 = freeIn(r0, cols, d1, d2); if (!a0) return;
        unsigned a1 = freeIn(r1, cols, d1, d2); if (!a1) return;
        unsigned a2 = freeIn(r2, cols, d1, d2); if (!a2) return;
        unsigned a3 = freeIn(r3, cols, d1, d2); if (!a3) return;
        unsigned a4 = freeIn(r4, cols, d1, d2); if (!a4) return;
        unsigned a5 = freeIn(r5, cols, d1, d2); if (!a5) return;
        unsigned a6 = freeIn(r6, cols, d1, d2); if (!a6) return;
        const unsigned rem7 = FULL & ~cols;
        if ((a0 | a1 | a2 | a3 | a4 | a5 | a6) != rem7) return;
        finish7(r0, r1, r2, r3, r4, r5, r6, a0, a1, a2, a3, a4, a5, a6, rem7);
        return;
      }

      int best = 0, bestScore = 9999, forcedRow = -1;
      unsigned bestFree = 0, s1 = 0, s2 = 0, s3 = 0, forcedBit = 0;
      const unsigned notCols = ~cols;
      for (unsigned left = rows; left; left &= left - 1u) {
        const int r = __builtin_ctz(left);
        const unsigned avail = rowMask[r] & notCols & ~(d1 >> r) & ~(d2 >> (M - r));
        if (!avail) return;
        if (!(avail & (avail - 1u))) { forcedRow = r; forcedBit = avail; break; }
        const int sc = (__builtin_popcount(avail) << 4) + distCenter(r);
        if (sc < bestScore) { bestScore = sc; best = r; bestFree = avail; }
        s3 |= s2 & avail;
        s2 |= s1 & avail;
        s1 |= avail;
      }
      if (forcedRow >= 0) {
        col[forcedRow] = __builtin_ctz(forcedBit);
        rows ^= (1u << forcedRow); cols |= forcedBit;
        d1 |= (forcedBit << forcedRow); d2 |= (forcedBit << (M - forcedRow));
        --rem;
        continue;
      }
      const unsigned freeCols = FULL & notCols;
      if (s1 != freeCols) return;
      const unsigned lonely = freeCols & ~s2;
      if (lonely) {
        const unsigned bit = lonely & (0u - lonely);
        for (unsigned left = rows; left; left &= left - 1u) {
          const int r = __builtin_ctz(left);
          if (freeIn(r, cols, d1, d2) & bit) {
            col[r] = __builtin_ctz(bit);
            rows ^= (1u << r); cols |= bit;
            d1 |= (bit << r); d2 |= (bit << (M - r));
            break;
          }
        }
        --rem;
        continue;
      }
      if ((bestScore >> 4) >= 3) {
        const unsigned col2 = s2 & ~s3;
        if (col2) {
          const unsigned bit = pickCenterBit(col2);
          const int c = __builtin_ctz(bit);
          const unsigned ncols = cols | bit;
          int r1 = -1, r2 = -1;
          for (unsigned left = rows; left; left &= left - 1u) {
            const int r = __builtin_ctz(left);
            if (freeIn(r, cols, d1, d2) & bit) { if (r1 < 0) r1 = r; else { r2 = r; break; } }
          }
          col[r1] = c;
          search(rem - 1, rows ^ (1u << r1), ncols, d1 | (bit << r1), d2 | (bit << (M - r1)));
          col[r2] = c;
          rows ^= (1u << r2); cols = ncols; d1 |= (bit << r2); d2 |= (bit << (M - r2));
          --rem;
          continue;
        }
      }
      const unsigned nextRows = rows ^ (1u << best);
      --rem;
      for (unsigned avail = bestFree; avail; ) {
        const unsigned bit = avail & (0u - avail); avail ^= bit;
        col[best] = __builtin_ctz(bit);
        if (!avail) { rows = nextRows; cols |= bit; d1 |= (bit << best); d2 |= (bit << (M - best)); break; }
        search(rem, nextRows, cols | bit, d1 | (bit << best), d2 | (bit << (M - best)));
      }
    }
  }

  static bool hasPerfectMatching(const uint16_t* rm) {
    int matchCol[N];
    for (int i = 0; i < N; ++i) matchCol[i] = -1;
    for (int r = 0; r < N; ++r) {
      unsigned vis = 0;
      auto dfs = [&](auto&& self, int u) -> bool {
        unsigned cand = rm[u] & ~vis;
        while (cand) {
          const unsigned bit = cand & (0u - cand); cand ^= bit; vis |= bit;
          const int c = __builtin_ctz(bit);
          if (matchCol[c] < 0 || self(self, matchCol[c])) { matchCol[c] = u; return true; }
        }
        return false;
      };
      if (!dfs(dfs, r)) return false;
    }
    return true;
  }

  __attribute__((noinline)) void runD4(const uint16_t* rowDom) {
    d4Mode = true;
    out.reserve(N == 12 ? 14200 : (N == 11 ? 2680 : 724));
    uint8_t cm[N][N];
    uint16_t rowAny[N];
    cellMask = cm;
    if (!allValid) {
      for (int r = 0; r < N; ++r) {
        unsigned any = 0;
        const int mr = M - r;
        const uint16_t gr = rowDom[r], gmr = rowDom[mr];
        for (int c = 0; c < N; ++c) {
          const int mc = M - c;
          unsigned st = 0;
          if ((gr >> c) & 1u) st |= 1u;
          if ((gr >> mc) & 1u) st |= 2u;
          if ((gmr >> c) & 1u) st |= 4u;
          if ((gmr >> mc) & 1u) st |= 8u;
          if ((rowDom[c] >> r) & 1u) st |= 16u;
          if ((rowDom[c] >> mr) & 1u) st |= 32u;
          if ((rowDom[mc] >> r) & 1u) st |= 64u;
          if ((rowDom[mc] >> mr) & 1u) st |= 128u;
          cm[r][c] = static_cast<uint8_t>(st);
          if (st) any |= (1u << c);
        }
        rowAny[r] = static_cast<uint16_t>(any);
      }
    } else {
      for (int r = 0; r < N; ++r) rowAny[r] = rowDom[r];
    }
    auto okCell = [&](int r, int c) -> bool {
      return allValid ? ((rowDom[r] >> c) & 1u) != 0u : cm[r][c] != 0;
    };
    auto pairCell = [&](int r1, int c1, int r2, int c2) -> bool {
      return allValid ? (((rowDom[r1] >> c1) & (rowDom[r2] >> c2) & 1u) != 0u) : ((cm[r1][c1] & cm[r2][c2]) != 0u);
    };
    if constexpr ((N & 1) == 0) {
      constexpr int R = L + 1;
      const unsigned bL = 1u << L, bR = 1u << R;
      const unsigned d1L = bL << L, d2L = bL << (M - L);
      mode = 0;
      if (okCell(L, L)) {
        col[L] = L;
        for (int b = 0; b < M; ++b) {
          if (b >= L - 1 && b <= R) continue;
          if (!pairCell(L, L, R, b)) continue;
          col[R] = b;
          for (int r = 0; r <= b; ++r) rowMask[r] = static_cast<uint16_t>(rowAny[r] & ~bR);
          for (int r = b + 1; r < N; ++r) rowMask[r] = rowAny[r];
          const unsigned bb = 1u << b;
          search(N - 2, FULL ^ bL ^ bR, bL | bb, d1L | (bb << R), d2L | (bb << (M - R)));
        }
      }
      mode = 1;
      const unsigned midCols = bL | bR;
      for (int q = L - 1; q >= 0; --q) {
        if (!okCell(L, q)) continue;
        qVal = q; col[L] = q;
        const int mq = M - q;
        unsigned forbidBand = 0;
        for (int c = q + 1; c < mq; ++c) forbidBand |= (1u << c);
        for (int r = 0; r < N; ++r) rowMask[r] = rowAny[r];
        rowMask[R] = static_cast<uint16_t>(rowMask[R] & ~forbidBand);
        for (int r = q + 1; r < mq; ++r) rowMask[r] = static_cast<uint16_t>(rowMask[r] & ~midCols);
        const unsigned bq = 1u << q;
        search(N - 1, FULL ^ bL, bq, bq << L, bq << (M - L));
      }
    } else {
      constexpr int H = L;
      const unsigned bH = 1u << H;
      mode = 0;
      if (okCell(H, H)) {
        col[H] = H;
        const unsigned adjCols = (1u << (H - 1)) | (1u << (H + 1));
        for (int q = H - 2; q >= 0; --q) {
          if (!pairCell(H, H, H - 1, q)) continue;
          qVal = q; col[H - 1] = q;
          const int mq = M - q;
          unsigned forbidBand = 0;
          for (int c = q + 1; c < mq; ++c) forbidBand |= (1u << c);
          for (int r = 0; r < N; ++r) rowMask[r] = rowAny[r];
          rowMask[H + 1] = static_cast<uint16_t>(rowMask[H + 1] & ~forbidBand);
          for (int r = q + 1; r < mq; ++r) rowMask[r] = static_cast<uint16_t>(rowMask[r] & ~adjCols);
          const unsigned bq = 1u << q;
          search(N - 2, FULL ^ bH ^ (1u << (H - 1)), bH | bq,
                 (bH << H) | (bq << (H - 1)), (bH << (M - H)) | (bq << (M - (H - 1))));
        }
      }
      mode = 1;
      for (int q = H - 1; q >= 0; --q) {
        if (!okCell(H, q)) continue;
        qVal = q; col[H] = q;
        const int mq = M - q;
        const unsigned bq = 1u << q;
        for (int b = 0; b < M; ++b) {
          if (b == H || (b >= q - 1 && b <= q + 1)) continue;
          if (!pairCell(H, q, H - 1, b)) continue;
          col[H - 1] = b;
          for (int r = 0; r < N; ++r) rowMask[r] = rowAny[r];
          for (int r = q + 1; r < mq; ++r) rowMask[r] = static_cast<uint16_t>(rowMask[r] & ~bH);
          rowMask[H + 1] = static_cast<uint16_t>(rowMask[H + 1] & ~((1u << (b + 1)) - 1u));
          const unsigned bb = 1u << b;
          search(N - 2, FULL ^ bH ^ (1u << (H - 1)), bq | bb,
                 (bq << H) | (bb << (H - 1)), (bq << (M - H)) | (bb << (M - (H - 1))));
        }
      }
    }
  }

  std::vector<std::vector<int>> run(const std::vector<std::string>& grid) {
    uint16_t rowDom[N] = {}, colDom[N] = {};
    int holes = 0;
    for (int r = 0; r < N; ++r) {
      const char* s = grid[r].data();
      unsigned rm = 0;
      for (int c = 0; c < N; ++c) {
        if (s[c] == '.') { rm |= (1u << c); colDom[c] |= static_cast<uint16_t>(1u << r); }
        else ++holes;
      }
      if (!rm) return {};
      rowDom[r] = static_cast<uint16_t>(rm);
    }

    int rMin1 = 99, rMin2 = 99, cMin1 = 99, cMin2 = 99, sumR2 = 0, sumC2 = 0;
    for (int i = 0; i < N; ++i) {
      const int pr = __builtin_popcount(rowDom[i]), pc = __builtin_popcount(colDom[i]);
      if (pc == 0) return {};
      if (pr < rMin1) { rMin2 = rMin1; rMin1 = pr; } else if (pr < rMin2) rMin2 = pr;
      if (pc < cMin1) { cMin2 = cMin1; cMin1 = pc; } else if (pc < cMin2) cMin2 = pc;
      sumR2 += pr * pr; sumC2 += pc * pc;
    }

    const int minLine = rMin1 < cMin1 ? rMin1 : cMin1;
    const int top2 = (rMin1 * rMin2 < cMin1 * cMin2) ? (rMin1 * rMin2) : (cMin1 * cMin2);

    bool hSym = true, vSym = true, tSym = true;
    for (int r = 0; r < N; ++r) {
      if (rowDom[r] != rowDom[M - r]) vSym = false;
      if (rowDom[r] != colDom[r]) tSym = false;
      if (hSym) {
        unsigned orig = rowDom[r], refl = 0;
        for (unsigned x = orig; x; x &= x - 1u) refl |= (1u << (M - __builtin_ctz(x)));
        if (orig != refl) hSym = false;
      }
    }
    const bool isD4Sym = hSym && vSym && tSym;

    bool useD4 = false;
    if (holes == 0) {
      useD4 = true;
    } else if (isD4Sym) {
      useD4 = (minLine >= 2);
    } else if (minLine >= 3 && top2 * 4 > N * N) {
      if (hSym || vSym) useD4 = (holes * 10 < N * N);
      else useD4 = (holes * 6 <= N * N);
    }

    if (useD4) {
      allValid = (holes == 0) || isD4Sym;
      runD4(rowDom);
      return std::move(out);
    }

    if (holes >= 2 * N && !hasPerfectMatching(rowDom)) return {};
    d4Mode = false;
    const bool preferTranspose = (cMin1 < rMin1) || (cMin1 == rMin1 && sumC2 > sumR2);
    if (hSym && !vSym) transpose = false;
    else if (vSym && !hSym) transpose = true;
    else transpose = preferTranspose;

    for (int i = 0; i < N; ++i) rowMask[i] = transpose ? colDom[i] : rowDom[i];
    const bool lrSym = transpose ? vSym : hSym;
    out.reserve(N == 12 ? 14200 : (N == 11 ? 2680 : 724));

    if (lrSym) {
      int pick = 0, bestScore = 9999;
      for (int r = 0; r < N; ++r) {
        const int sc = (__builtin_popcount(rowMask[r]) << 4) + distCenter(r);
        if (sc < bestScore) { bestScore = sc; pick = r; }
      }
      const unsigned half = (1u << (N >> 1)) - 1u;
      const unsigned leftHalf = rowMask[pick] & half;
      const unsigned remRows = FULL ^ (1u << pick);
      mirrorOut = true;
      for (unsigned a = leftHalf; a; a &= a - 1u) {
        const unsigned bit = a & (0u - a);
        col[pick] = __builtin_ctz(bit);
        search(N - 1, remRows, bit, bit << pick, bit << (M - pick));
      }
      if constexpr (N & 1) {
        const unsigned center = 1u << (N >> 1);
        if (rowMask[pick] & center) {
          col[pick] = N >> 1;
          const int pick2 = (pick == L) ? (L - 1) : L;
          const unsigned remRows2 = remRows ^ (1u << pick2);
          const unsigned d1 = center << pick, d2 = center << (M - pick);
          const unsigned left2 = freeIn(pick2, center, d1, d2) & half;
          for (unsigned a = left2; a; a &= a - 1u) {
            const unsigned bit = a & (0u - a);
            col[pick2] = __builtin_ctz(bit);
            search(N - 2, remRows2, center | bit, d1 | (bit << pick2), d2 | (bit << (M - pick2)));
          }
        }
      }
    } else {
      mirrorOut = false;
      search(N, FULL, 0, 0, 0);
    }
    return std::move(out);
  }
};

struct TinyHolesMrv {
  int n;
  int m;
  unsigned full;
  uint8_t rm[8];
  int col[8];
  std::vector<std::vector<int>> out;

  inline unsigned freeIn(int r, unsigned cols, unsigned d1, unsigned d2) const {
    return rm[r] & ~cols & ~(d1 >> r) & ~(d2 >> (m - r));
  }

  void search(unsigned rows, unsigned cols, unsigned d1, unsigned d2) {
    for (;;) {
      if (!rows) { out.emplace_back(col, col + n); return; }
      const unsigned rA = rows & (rows - 1u);
      if (!rA) {
        const int r = __builtin_ctz(rows);
        const unsigned a = freeIn(r, cols, d1, d2);
        if (a) { col[r] = __builtin_ctz(a); out.emplace_back(col, col + n); }
        return;
      }
      const unsigned rB = rA & (rA - 1u);
      if (!rB) {
        const int r1 = __builtin_ctz(rows), r2 = __builtin_ctz(rA);
        const unsigned fc = full & ~cols, lo = fc & (0u - fc), hi = fc ^ lo;
        if ((lo << (r2 - r1)) == hi) return;
        const unsigned a1 = freeIn(r1, cols, d1, d2), a2 = freeIn(r2, cols, d1, d2);
        if ((a1 & lo) && (a2 & hi)) { col[r1] = __builtin_ctz(lo); col[r2] = __builtin_ctz(hi); out.emplace_back(col, col + n); }
        if ((a1 & hi) && (a2 & lo)) { col[r1] = __builtin_ctz(hi); col[r2] = __builtin_ctz(lo); out.emplace_back(col, col + n); }
        return;
      }
      if (!(rB & (rB - 1u))) {
        int r0 = __builtin_ctz(rows), r1 = __builtin_ctz(rA), r2 = __builtin_ctz(rB);
        unsigned a0 = freeIn(r0, cols, d1, d2); if (!a0) return;
        unsigned a1 = freeIn(r1, cols, d1, d2); if (!a1) return;
        unsigned a2 = freeIn(r2, cols, d1, d2); if (!a2) return;
        const unsigned rem = full & ~cols;
        if ((a0 | a1 | a2) != rem) return;
        if (!(a0 & (a0 - 1u))) {
        } else if (!(a1 & (a1 - 1u))) {
          int t = r0; r0 = r1; r1 = t; unsigned u = a0; a0 = a1; a1 = u;
        } else if (!(a2 & (a2 - 1u))) {
          int t = r0; r0 = r2; r2 = t; unsigned u = a0; a0 = a2; a2 = u;
        } else if (a0 == rem) {
          if (a1 != rem) { int t = r0; r0 = r1; r1 = t; unsigned u = a0; a0 = a1; a1 = u; }
          else if (a2 != rem) { int t = r0; r0 = r2; r2 = t; unsigned u = a0; a0 = a2; a2 = u; }
        }
        const int d01 = r0 < r1 ? r1 - r0 : r0 - r1;
        const int d02 = r0 < r2 ? r2 - r0 : r0 - r2;
        const int d12 = r1 < r2 ? r2 - r1 : r1 - r2;
        while (a0) {
          const unsigned b0 = a0 & (0u - a0); a0 ^= b0;
          const unsigned rr = rem ^ b0, x = rr & (0u - rr), y = rr ^ x;
          if ((x << d12) == y) continue;
          const unsigned n1 = a1 & ~(b0 | (b0 << d01) | (b0 >> d01));
          const unsigned n2 = a2 & ~(b0 | (b0 << d02) | (b0 >> d02));
          if ((n1 & x) && (n2 & y)) { col[r0] = __builtin_ctz(b0); col[r1] = __builtin_ctz(x); col[r2] = __builtin_ctz(y); out.emplace_back(col, col + n); }
          if ((n1 & y) && (n2 & x)) { col[r0] = __builtin_ctz(b0); col[r1] = __builtin_ctz(y); col[r2] = __builtin_ctz(x); out.emplace_back(col, col + n); }
        }
        return;
      }
      int best = 0, bc = 33, fr = -1;
      unsigned bf = 0, s1 = 0, s2 = 0, fb = 0;
      for (unsigned l = rows; l; l &= l - 1u) {
        const int r = __builtin_ctz(l);
        const unsigned a = freeIn(r, cols, d1, d2);
        if (!a) return;
        if (!(a & (a - 1u))) { fr = r; fb = a; break; }
        const int cnt = __builtin_popcount(a);
        if (cnt < bc) { bc = cnt; best = r; bf = a; }
        s2 |= s1 & a; s1 |= a;
      }
      if (fr >= 0) {
        col[fr] = __builtin_ctz(fb);
        rows ^= (1u << fr); cols |= fb; d1 |= (fb << fr); d2 |= (fb << (m - fr));
        continue;
      }
      const unsigned fc = full & ~cols;
      if (s1 != fc) return;
      const unsigned lon = fc & ~s2;
      if (lon) {
        const unsigned b = lon & (0u - lon);
        for (unsigned l = rows; l; l &= l - 1u) {
          const int r = __builtin_ctz(l);
          if (freeIn(r, cols, d1, d2) & b) {
            col[r] = __builtin_ctz(b);
            rows ^= (1u << r); cols |= b; d1 |= (b << r); d2 |= (b << (m - r));
            break;
          }
        }
        continue;
      }
      const unsigned nr = rows ^ (1u << best);
      for (unsigned a = bf; a; ) {
        const unsigned b = a & (0u - a); a ^= b;
        col[best] = __builtin_ctz(b);
        if (!a) { rows = nr; cols |= b; d1 |= (b << best); d2 |= (b << (m - best)); break; }
        search(nr, cols | b, d1 | (b << best), d2 | (b << (m - best)));
      }
    }
  }

  std::vector<std::vector<int>> run(int sz, const std::vector<std::string>& grid) {
    n = sz; m = sz - 1; full = (1u << sz) - 1u;
    unsigned u = 0;
    for (int r = 0; r < sz; ++r) {
      unsigned mk = 0;
      const char* s = grid[r].data();
      for (int c = 0; c < sz; ++c) if (s[c] == '.') mk |= (1u << c);
      if (!mk) return {};
      rm[r] = static_cast<uint8_t>(mk);
      u |= mk;
    }
    if (u != full) return {};
    out.reserve(128);
    search(full, 0, 0, 0);
    return std::move(out);
  }
};

struct SmallHolesMrv {
  int n;
  int m;
  unsigned full;
  bool d4;
  int mode;
  int qVal;
  uint16_t rm[9];
  const uint8_t (*cm)[9];
  int col[9];
  std::vector<std::vector<int>> out;

  inline unsigned freeIn(int r, unsigned cols, unsigned d1, unsigned d2) const {
    return rm[r] & ~cols & ~(d1 >> r) & ~(d2 >> (m - r));
  }

  __attribute__((noinline)) void emitSmallD4() {
    unsigned valid = 0xFFu;
    for (int r = 0; r < n; ++r) {
      valid &= cm[r][col[r]];
      if (!valid) return;
    }
    uint8_t inv[9];
    bool hasInv = false;
    const int l = (n - 1) >> 1;
    if ((n & 1) == 0) {
      if (mode != 0) {
        const int rLine = l + 1, q = qVal, mq = m - q;
        const bool t3 = (col[rLine] == mq);
        const bool t4 = (col[q] == l), t5 = (col[mq] == l);
        const bool t6 = (col[q] == rLine), t7 = (col[mq] == rLine);
        bool sym180 = false, sym90 = false;
        if (t3) {
          int r = 0;
          for (; r < n; ++r) {
            const int v = m - col[m - r], c = col[r];
            if (v != c) { if (v < c) return; break; }
          }
          if (r == n) sym180 = true;
        }
        if (t4 | t5 | t6 | t7) {
          for (int r = 0; r < n; ++r) inv[col[r]] = r;
          hasInv = true;
          if (t4) {
            for (int r = 0; r < n; ++r) {
              const int v = inv[r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
          }
          if (t5) {
            int r = 0;
            for (; r < n; ++r) {
              const int v = m - inv[r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
            if (r == n) sym90 = true;
          }
          if (t6 && !sym90) {
            int r = 0;
            for (; r < n; ++r) {
              const int v = inv[m - r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
            if (r == n) sym90 = true;
          }
          if (t7) {
            for (int r = 0; r < n; ++r) {
              const int v = m - inv[m - r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
          }
        }
        if (sym90) valid &= 0x03u;
        else if (sym180) valid &= 0x33u;
        if (!valid) return;
      }
    } else {
      const int h = l, q = qVal, mq = m - q;
      if (mode == 0) {
        const bool t3 = (col[h + 1] == mq);
        const bool t4 = (col[q] == h - 1), t5 = (col[mq] == h - 1);
        const bool t6 = (col[q] == h + 1), t7 = (col[mq] == h + 1);
        bool sym180 = false, sym90 = false;
        if (t3) {
          int r = 0;
          for (; r < n; ++r) {
            const int v = m - col[m - r], c = col[r];
            if (v != c) { if (v < c) return; break; }
          }
          if (r == n) sym180 = true;
        }
        if (t4 | t5 | t6 | t7) {
          for (int r = 0; r < n; ++r) inv[col[r]] = r;
          hasInv = true;
          if (t4) {
            for (int r = 0; r < n; ++r) {
              const int v = inv[r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
          }
          if (t5) {
            int r = 0;
            for (; r < n; ++r) {
              const int v = m - inv[r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
            if (r == n) sym90 = true;
          }
          if (t6 && !sym90) {
            int r = 0;
            for (; r < n; ++r) {
              const int v = inv[m - r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
            if (r == n) sym90 = true;
          }
          if (t7) {
            for (int r = 0; r < n; ++r) {
              const int v = m - inv[m - r], c = col[r];
              if (v != c) { if (v < c) return; break; }
            }
          }
        }
        if (sym90) valid &= 0x03u;
        else if (sym180) valid &= 0x33u;
        if (!valid) return;
      } else {
        const bool tL = (col[q] == h), tR = (col[mq] == h);
        if (tL | tR) {
          for (int r = 0; r < n; ++r) inv[col[r]] = r;
          hasInv = true;
          if (tL) {
            if (inv[h - 1] < inv[h + 1]) {
              for (int r = 0; r < n; ++r) {
                const int v = inv[r], c = col[r];
                if (v != c) { if (v < c) return; break; }
              }
            } else {
              for (int r = 0; r < n; ++r) {
                const int v = inv[m - r], c = col[r];
                if (v != c) { if (v < c) return; break; }
              }
            }
          }
          if (tR) {
            if (m - inv[h - 1] < m - inv[h + 1]) {
              for (int r = 0; r < n; ++r) {
                const int v = m - inv[r], c = col[r];
                if (v != c) { if (v < c) return; break; }
              }
            } else {
              for (int r = 0; r < n; ++r) {
                const int v = m - inv[m - r], c = col[r];
                if (v != c) { if (v < c) return; break; }
              }
            }
          }
        }
      }
    }
    int buf[9];
    if (valid & 0x0Fu) {
      if (valid & 1u) out.emplace_back(col, col + n);
      if (valid & 2u) { for (int r = 0; r < n; ++r) buf[r] = m - col[r]; out.emplace_back(buf, buf + n); }
      if (valid & 4u) { for (int r = 0; r < n; ++r) buf[r] = col[m - r]; out.emplace_back(buf, buf + n); }
      if (valid & 8u) { for (int r = 0; r < n; ++r) buf[r] = m - col[m - r]; out.emplace_back(buf, buf + n); }
    }
    if (valid & 0xF0u) {
      if (!hasInv) for (int r = 0; r < n; ++r) inv[col[r]] = r;
      if (valid & 16u) out.emplace_back(inv, inv + n);
      if (valid & 32u) { for (int r = 0; r < n; ++r) buf[r] = m - inv[r]; out.emplace_back(buf, buf + n); }
      if (valid & 64u) { for (int r = 0; r < n; ++r) buf[r] = inv[m - r]; out.emplace_back(buf, buf + n); }
      if (valid & 128u) { for (int r = 0; r < n; ++r) buf[r] = m - inv[m - r]; out.emplace_back(buf, buf + n); }
    }
  }

  inline void emitLeaf() {
    if (d4) emitSmallD4();
    else out.emplace_back(col, col + n);
  }

  void search(unsigned rows, unsigned cols, unsigned d1, unsigned d2) {
    for (;;) {
      if (!rows) { emitLeaf(); return; }
      const unsigned rA = rows & (rows - 1u);
      if (!rA) {
        const int r = __builtin_ctz(rows);
        const unsigned a = freeIn(r, cols, d1, d2);
        if (a) { col[r] = __builtin_ctz(a); emitLeaf(); }
        return;
      }
      const unsigned rB = rA & (rA - 1u);
      if (!rB) {
        const int r1 = __builtin_ctz(rows), r2 = __builtin_ctz(rA);
        const unsigned fc = full & ~cols, lo = fc & (0u - fc), hi = fc ^ lo;
        if ((lo << (r2 - r1)) == hi) return;
        const unsigned a1 = freeIn(r1, cols, d1, d2), a2 = freeIn(r2, cols, d1, d2);
        if ((a1 & lo) && (a2 & hi)) { col[r1] = __builtin_ctz(lo); col[r2] = __builtin_ctz(hi); emitLeaf(); }
        if ((a1 & hi) && (a2 & lo)) { col[r1] = __builtin_ctz(hi); col[r2] = __builtin_ctz(lo); emitLeaf(); }
        return;
      }
      if (!(rB & (rB - 1u))) {
        int r0 = __builtin_ctz(rows), r1 = __builtin_ctz(rA), r2 = __builtin_ctz(rB);
        unsigned a0 = freeIn(r0, cols, d1, d2); if (!a0) return;
        unsigned a1 = freeIn(r1, cols, d1, d2); if (!a1) return;
        unsigned a2 = freeIn(r2, cols, d1, d2); if (!a2) return;
        const unsigned rem = full & ~cols;
        if ((a0 | a1 | a2) != rem) return;
        if (!(a0 & (a0 - 1u))) {
        } else if (!(a1 & (a1 - 1u))) {
          int t = r0; r0 = r1; r1 = t; unsigned u = a0; a0 = a1; a1 = u;
        } else if (!(a2 & (a2 - 1u))) {
          int t = r0; r0 = r2; r2 = t; unsigned u = a0; a0 = a2; a2 = u;
        } else if (a0 == rem) {
          if (a1 != rem) { int t = r0; r0 = r1; r1 = t; unsigned u = a0; a0 = a1; a1 = u; }
          else if (a2 != rem) { int t = r0; r0 = r2; r2 = t; unsigned u = a0; a0 = a2; a2 = u; }
        }
        const int d01 = r0 < r1 ? r1 - r0 : r0 - r1;
        const int d02 = r0 < r2 ? r2 - r0 : r0 - r2;
        const int d12 = r1 < r2 ? r2 - r1 : r1 - r2;
        while (a0) {
          const unsigned b0 = a0 & (0u - a0); a0 ^= b0;
          const unsigned rr = rem ^ b0, x = rr & (0u - rr), y = rr ^ x;
          if ((x << d12) == y) continue;
          const unsigned n1 = a1 & ~(b0 | (b0 << d01) | (b0 >> d01));
          const unsigned n2 = a2 & ~(b0 | (b0 << d02) | (b0 >> d02));
          if ((n1 & x) && (n2 & y)) { col[r0] = __builtin_ctz(b0); col[r1] = __builtin_ctz(x); col[r2] = __builtin_ctz(y); emitLeaf(); }
          if ((n1 & y) && (n2 & x)) { col[r0] = __builtin_ctz(b0); col[r1] = __builtin_ctz(y); col[r2] = __builtin_ctz(x); emitLeaf(); }
        }
        return;
      }
      int best = 0, bc = 33, fr = -1;
      unsigned bf = 0, s1 = 0, s2 = 0, fb = 0;
      for (unsigned l = rows; l; l &= l - 1u) {
        const int r = __builtin_ctz(l);
        const unsigned a = freeIn(r, cols, d1, d2);
        if (!a) return;
        if (!(a & (a - 1u))) { fr = r; fb = a; break; }
        const int cnt = __builtin_popcount(a);
        if (cnt < bc) { bc = cnt; best = r; bf = a; }
        s2 |= s1 & a; s1 |= a;
      }
      if (fr >= 0) {
        col[fr] = __builtin_ctz(fb);
        rows ^= (1u << fr); cols |= fb; d1 |= (fb << fr); d2 |= (fb << (m - fr));
        continue;
      }
      const unsigned fc = full & ~cols;
      if (s1 != fc) return;
      const unsigned lon = fc & ~s2;
      if (lon) {
        const unsigned b = lon & (0u - lon);
        for (unsigned l = rows; l; l &= l - 1u) {
          const int r = __builtin_ctz(l);
          if (freeIn(r, cols, d1, d2) & b) {
            col[r] = __builtin_ctz(b);
            rows ^= (1u << r); cols |= b; d1 |= (b << r); d2 |= (b << (m - r));
            break;
          }
        }
        continue;
      }
      const unsigned nr = rows ^ (1u << best);
      for (unsigned a = bf; a; ) {
        const unsigned b = a & (0u - a); a ^= b;
        col[best] = __builtin_ctz(b);
        if (!a) { rows = nr; cols |= b; d1 |= (b << best); d2 |= (b << (m - best)); break; }
        search(nr, cols | b, d1 | (b << best), d2 | (b << (m - best)));
      }
    }
  }

  __attribute__((noinline)) void runSmallD4(const uint16_t* rowDom) {
    d4 = true;
    uint8_t cell[9][9];
    uint16_t rowAny[9];
    cm = cell;
    for (int r = 0; r < n; ++r) {
      unsigned any = 0;
      const int mr = m - r;
      const uint16_t gr = rowDom[r], gmr = rowDom[mr];
      for (int c = 0; c < n; ++c) {
        const int mc = m - c;
        unsigned st = 0;
        if ((gr >> c) & 1u) st |= 1u;
        if ((gr >> mc) & 1u) st |= 2u;
        if ((gmr >> c) & 1u) st |= 4u;
        if ((gmr >> mc) & 1u) st |= 8u;
        if ((rowDom[c] >> r) & 1u) st |= 16u;
        if ((rowDom[c] >> mr) & 1u) st |= 32u;
        if ((rowDom[mc] >> r) & 1u) st |= 64u;
        if ((rowDom[mc] >> mr) & 1u) st |= 128u;
        cell[r][c] = static_cast<uint8_t>(st);
        if (st) any |= (1u << c);
      }
      rowAny[r] = static_cast<uint16_t>(any);
    }
    const int l = (n - 1) >> 1;
    if ((n & 1) == 0) {
      const int rLine = l + 1;
      const unsigned bL = 1u << l, bR = 1u << rLine;
      const unsigned d1L = bL << l, d2L = bL << (m - l);
      mode = 0;
      const unsigned sLL = cell[l][l];
      if (sLL) {
        col[l] = l;
        for (int b = 0; b < m; ++b) {
          if (b >= l - 1 && b <= rLine) continue;
          if (!(sLL & cell[rLine][b])) continue;
          col[rLine] = b;
          for (int r = 0; r <= b; ++r) rm[r] = static_cast<uint16_t>(rowAny[r] & ~bR);
          for (int r = b + 1; r < n; ++r) rm[r] = rowAny[r];
          const unsigned bb = 1u << b;
          search(full ^ bL ^ bR, bL | bb, d1L | (bb << rLine), d2L | (bb << (m - rLine)));
        }
      }
      mode = 1;
      const unsigned midCols = bL | bR;
      for (int q = l - 1; q >= 0; --q) {
        if (!cell[l][q]) continue;
        qVal = q; col[l] = q;
        const int mq = m - q;
        unsigned forbidBand = 0;
        for (int c = q + 1; c < mq; ++c) forbidBand |= (1u << c);
        for (int r = 0; r < n; ++r) rm[r] = rowAny[r];
        rm[rLine] = static_cast<uint16_t>(rm[rLine] & ~forbidBand);
        for (int r = q + 1; r < mq; ++r) rm[r] = static_cast<uint16_t>(rm[r] & ~midCols);
        const unsigned bq = 1u << q;
        search(full ^ bL, bq, bq << l, bq << (m - l));
      }
    } else {
      const int h = l;
      const unsigned bH = 1u << h;
      mode = 0;
      const unsigned sHH = cell[h][h];
      if (sHH) {
        col[h] = h;
        const unsigned adjCols = (1u << (h - 1)) | (1u << (h + 1));
        for (int q = h - 2; q >= 0; --q) {
          if (!(sHH & cell[h - 1][q])) continue;
          qVal = q; col[h - 1] = q;
          const int mq = m - q;
          unsigned forbidBand = 0;
          for (int c = q + 1; c < mq; ++c) forbidBand |= (1u << c);
          for (int r = 0; r < n; ++r) rm[r] = rowAny[r];
          rm[h + 1] = static_cast<uint16_t>(rm[h + 1] & ~forbidBand);
          for (int r = q + 1; r < mq; ++r) rm[r] = static_cast<uint16_t>(rm[r] & ~adjCols);
          const unsigned bq = 1u << q;
          search(full ^ bH ^ (1u << (h - 1)), bH | bq,
                 (bH << h) | (bq << (h - 1)), (bH << (m - h)) | (bq << (m - (h - 1))));
        }
      }
      mode = 1;
      for (int q = h - 1; q >= 0; --q) {
        const unsigned sHq = cell[h][q];
        if (!sHq) continue;
        qVal = q; col[h] = q;
        const int mq = m - q;
        const unsigned bq = 1u << q;
        for (int b = 0; b < m; ++b) {
          if (b == h || (b >= q - 1 && b <= q + 1)) continue;
          if (!(sHq & cell[h - 1][b])) continue;
          col[h - 1] = b;
          for (int r = 0; r < n; ++r) rm[r] = rowAny[r];
          for (int r = q + 1; r < mq; ++r) rm[r] = static_cast<uint16_t>(rm[r] & ~bH);
          rm[h + 1] = static_cast<uint16_t>(rm[h + 1] & ~((1u << (b + 1)) - 1u));
          const unsigned bb = 1u << b;
          search(full ^ bH ^ (1u << (h - 1)), bq | bb,
                 (bq << h) | (bb << (h - 1)), (bq << (m - h)) | (bb << (m - (h - 1))));
        }
      }
    }
  }

  std::vector<std::vector<int>> run(int sz, const std::vector<std::string>& grid) {
    n = sz; m = sz - 1; full = (1u << sz) - 1u; d4 = false;
    unsigned u = 0;
    int holes = 0;
    for (int r = 0; r < sz; ++r) {
      unsigned mk = 0;
      const char* s = grid[r].data();
      for (int c = 0; c < sz; ++c) {
        if (s[c] == '.') mk |= (1u << c);
        else ++holes;
      }
      if (!mk) return {};
      rm[r] = static_cast<uint16_t>(mk);
      u |= mk;
    }
    if (u != full) return {};
    out.reserve(sz == 9 ? 352 : 92);
    if (holes <= sz + 2) {
      runSmallD4(rm);
      return std::move(out);
    }
    search(full, 0, 0, 0);
    return std::move(out);
  }
};

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n == 1) {
    if (!grid.empty() && !grid[0].empty() && grid[0][0] == '.') return {{0}};
    return {};
  }
  if (n == 12) return UnifiedHolesSolver<12>{}.run(grid);
  if (n == 11) return UnifiedHolesSolver<11>{}.run(grid);
  if (n == 10) return UnifiedHolesSolver<10>{}.run(grid);
  if (n == 8 || n == 9) return SmallHolesMrv{}.run(n, grid);
  if (n >= 4 && n <= 7) return TinyHolesMrv{}.run(n, grid);
  return {};
}
