#include "nqueens.h"

namespace {

const unsigned short kSolutionCounts[9] = {
    2, 10, 4, 40, 92, 352, 724, 2680, 14200};

int expectedSolutions(int n) {
  if (n == 1) return 1;
  return (n >= 4 && n <= 12) ? static_cast<int>(kSolutionCounts[n - 4]) : 0;
}

struct OrbitSolver {
  int n;
  int m;
  unsigned full;
  int c0;
  int c1Limit;
  bool cornerMode;
  int outIdx;
  unsigned short rowAllow[12];
  unsigned short col[12];
  std::vector<std::vector<int>> out;

  explicit OrbitSolver(int size)
      : n(size),
        m(size - 1),
        full((1u << size) - 1u),
        c0(0),
        c1Limit(-1),
        cornerMode(true),
        outIdx(0),
        out(static_cast<size_t>(expectedSolutions(size)),
            std::vector<int>(static_cast<size_t>(size > 0 ? size : 0))) {}

  void writeOrbit8(const unsigned short* __restrict__ inv) {
    std::vector<int>* __restrict__ rows = out.data() + outIdx;
    outIdx += 8;
    int* __restrict__ d0 = rows[0].data();
    int* __restrict__ d1 = rows[1].data();
    int* __restrict__ d2 = rows[2].data();
    int* __restrict__ d3 = rows[3].data();
    int* __restrict__ d4 = rows[4].data();
    int* __restrict__ d5 = rows[5].data();
    int* __restrict__ d6 = rows[6].data();
    int* __restrict__ d7 = rows[7].data();
    const unsigned short* __restrict__ cptr = col;

    if (n == 12) {
      for (int r = 0; r < 6; ++r) {
        const int mr = 11 - r;
        const int a = cptr[r];
        const int b = cptr[mr];
        const int ma = 11 - a;
        const int mb = 11 - b;
        const int ia = inv[r];
        const int ib = inv[mr];
        const int mia = 11 - ia;
        const int mib = 11 - ib;

        d0[r] = a;   d0[mr] = b;
        d1[r] = ma;  d1[mr] = mb;
        d2[r] = b;   d2[mr] = a;
        d3[r] = mb;  d3[mr] = ma;
        d4[r] = ia;  d4[mr] = ib;
        d5[r] = mia; d5[mr] = mib;
        d6[r] = ib;  d6[mr] = ia;
        d7[r] = mib; d7[mr] = mia;
      }
      return;
    }

    const int mm = m;
    const int half = (n + 1) >> 1;
    for (int r = 0; r < half; ++r) {
      const int mr = mm - r;
      const int a = cptr[r];
      const int b = cptr[mr];
      const int ma = mm - a;
      const int mb = mm - b;
      const int ia = inv[r];
      const int ib = inv[mr];
      const int mia = mm - ia;
      const int mib = mm - ib;

      d0[r] = a;   d0[mr] = b;
      d1[r] = ma;  d1[mr] = mb;
      d2[r] = b;   d2[mr] = a;
      d3[r] = mb;  d3[mr] = ma;
      d4[r] = ia;  d4[mr] = ib;
      d5[r] = mia; d5[mr] = mib;
      d6[r] = ib;  d6[mr] = ia;
      d7[r] = mib; d7[mr] = mia;
    }
  }

  __attribute__((noinline)) void emitLeaf() {
    const int nn = n;
    const int mm = m;
    if (cornerMode) {
      unsigned short inv[12];
      for (int r = 0; r < nn; ++r) {
        inv[col[r]] = static_cast<unsigned short>(r);
      }
      writeOrbit8(inv);
      return;
    }

    const int mc0 = mm - c0;
    const bool tie180 = (col[mm] == mc0);
    const bool tie90 = (col[mc0] == 0);
    const bool tie270 = (col[c0] == mm);

    bool sym180 = false;
    if (tie180) {
      int r = 1;
      for (; r < nn; ++r) {
        const int v = mm - col[mm - r];
        const int cur = col[r];
        if (v != cur) {
          if (v < cur) return;
          break;
        }
      }
      if (r == nn) sym180 = true;
    }

    unsigned short inv[12];
    for (int r = 0; r < nn; ++r) {
      inv[col[r]] = static_cast<unsigned short>(r);
    }

    bool sym90 = false;
    if (tie90) {
      int r = 1;
      for (; r < nn; ++r) {
        const int v = mm - inv[r];
        const int cur = col[r];
        if (v != cur) {
          if (v < cur) return;
          break;
        }
      }
      if (r == nn) sym90 = true;
    }

    if (tie270 && !sym90) {
      for (int r = 1; r < nn; ++r) {
        const int v = inv[mm - r];
        const int cur = col[r];
        if (v != cur) {
          if (v < cur) return;
          break;
        }
      }
    }

    if (sym90) {
      std::vector<int>* __restrict__ rows = out.data() + outIdx;
      outIdx += 2;
      int* __restrict__ d0 = rows[0].data();
      int* __restrict__ d1 = rows[1].data();
      const unsigned short* __restrict__ cptr = col;
      for (int r = 0; r < nn; ++r) {
        const int c = cptr[r];
        d0[r] = c;
        d1[r] = mm - c;
      }
    } else if (sym180) {
      std::vector<int>* __restrict__ rows = out.data() + outIdx;
      outIdx += 4;
      int* __restrict__ d0 = rows[0].data();
      int* __restrict__ d1 = rows[1].data();
      int* __restrict__ d2 = rows[2].data();
      int* __restrict__ d3 = rows[3].data();
      const unsigned short* __restrict__ cptr = col;
      for (int r = 0; r < nn; ++r) {
        const int c = cptr[r];
        const int iv = inv[r];
        d0[r] = c;
        d1[r] = mm - c;
        d2[r] = iv;
        d3[r] = mm - iv;
      }
    } else {
      writeOrbit8(inv);
    }
  }

  void complete7(int baseRow, unsigned cols, unsigned ld, unsigned rd) {
    const unsigned rem = full & ~cols;

    const unsigned p6 = rem & rowAllow[baseRow + 6] & ~((ld << 6) | (rd >> 6));
    if (!p6) return;
    const unsigned p0 = rem & rowAllow[baseRow] & ~(ld | rd);
    if (!p0) return;
    const unsigned p1 = rem & rowAllow[baseRow + 1] & ~((ld << 1) | (rd >> 1));
    if (!p1) return;
    const unsigned p2 = rem & rowAllow[baseRow + 2] & ~((ld << 2) | (rd >> 2));
    if (!p2) return;
    const unsigned p3 = rem & rowAllow[baseRow + 3] & ~((ld << 3) | (rd >> 3));
    if (!p3) return;
    const unsigned p4 = rem & rowAllow[baseRow + 4] & ~((ld << 4) | (rd >> 4));
    if (!p4) return;
    const unsigned p5 = rem & rowAllow[baseRow + 5] & ~((ld << 5) | (rd >> 5));
    if (!p5) return;
    if ((p0 | p1 | p2 | p3 | p4 | p5 | p6) != rem) return;

    unsigned q0 = p0;
    while (q0) {
      const unsigned g0 = q0 & (~q0 + 1u);
      q0 ^= g0;
      const unsigned rrem = rem ^ g0;

      const unsigned s5 = p6 & ~(g0 | (g0 << 6) | (g0 >> 6));
      if (!s5) continue;
      const unsigned s0 = p1 & ~(g0 | (g0 << 1) | (g0 >> 1));
      if (!s0) continue;
      const unsigned s1 = p2 & ~(g0 | (g0 << 2) | (g0 >> 2));
      if (!s1) continue;
      const unsigned s2 = p3 & ~(g0 | (g0 << 3) | (g0 >> 3));
      if (!s2) continue;
      const unsigned s3 = p4 & ~(g0 | (g0 << 4) | (g0 >> 4));
      if (!s3) continue;
      const unsigned s4 = p5 & ~(g0 | (g0 << 5) | (g0 >> 5));
      if (!s4) continue;
      if ((s0 | s1 | s2 | s3 | s4 | s5) != rrem) continue;

      unsigned a0 = s0;
      while (a0) {
        const unsigned b0 = a0 & (~a0 + 1u);
        a0 ^= b0;
        const unsigned rem1 = rrem ^ b0;

        const unsigned t5 = s5 & ~(b0 | (b0 << 5) | (b0 >> 5));
        if (!t5) continue;
        const unsigned t1 = s1 & ~(b0 | (b0 << 1) | (b0 >> 1));
        if (!t1) continue;
        const unsigned t2 = s2 & ~(b0 | (b0 << 2) | (b0 >> 2));
        if (!t2) continue;
        const unsigned t3 = s3 & ~(b0 | (b0 << 3) | (b0 >> 3));
        if (!t3) continue;
        const unsigned t4 = s4 & ~(b0 | (b0 << 4) | (b0 >> 4));
        if (!t4) continue;
        if ((t1 | t2 | t3 | t4 | t5) != rem1) continue;

        unsigned a1 = t1;
        while (a1) {
          const unsigned b1 = a1 & (~a1 + 1u);
          a1 ^= b1;
          const unsigned rem2 = rem1 ^ b1;

          const unsigned u5 = t5 & ~(b1 | (b1 << 4) | (b1 >> 4));
          if (!u5) continue;
          const unsigned u2 = t2 & ~(b1 | (b1 << 1) | (b1 >> 1));
          if (!u2) continue;
          const unsigned u3 = t3 & ~(b1 | (b1 << 2) | (b1 >> 2));
          if (!u3) continue;
          const unsigned u4 = t4 & ~(b1 | (b1 << 3) | (b1 >> 3));
          if (!u4) continue;
          if ((u2 | u3 | u4 | u5) != rem2) continue;

          unsigned a2 = u2;
          while (a2) {
            const unsigned b2 = a2 & (~a2 + 1u);
            a2 ^= b2;
            const unsigned rem3 = rem2 ^ b2;

            const unsigned v5 = u5 & ~(b2 | (b2 << 3) | (b2 >> 3));
            if (!v5) continue;
            const unsigned v3 = u3 & ~(b2 | (b2 << 1) | (b2 >> 1));
            if (!v3) continue;
            const unsigned v4 = u4 & ~(b2 | (b2 << 2) | (b2 >> 2));
            if (!v4) continue;
            if ((v3 | v4 | v5) != rem3) continue;

            unsigned a3 = v3;
            while (a3) {
              const unsigned b3 = a3 & (~a3 + 1u);
              a3 ^= b3;
              const unsigned rem4 = rem3 ^ b3;

              const unsigned x = rem4 & (~rem4 + 1u);
              const unsigned y = rem4 ^ x;
              if ((x << 1) == y) continue;

              const unsigned w4 = v4 & ~(b3 | (b3 << 1) | (b3 >> 1));
              const unsigned w5 = v5 & ~(b3 | (b3 << 2) | (b3 >> 2));

              const bool xy = ((w4 & x) != 0u) && ((w5 & y) != 0u);
              const bool yx = ((w4 & y) != 0u) && ((w5 & x) != 0u);
              if (!xy && !yx) continue;

              col[baseRow] = static_cast<unsigned short>(__builtin_ctz(g0));
              col[baseRow + 1] = static_cast<unsigned short>(__builtin_ctz(b0));
              col[baseRow + 2] = static_cast<unsigned short>(__builtin_ctz(b1));
              col[baseRow + 3] = static_cast<unsigned short>(__builtin_ctz(b2));
              col[baseRow + 4] = static_cast<unsigned short>(__builtin_ctz(b3));
              const unsigned short cx = static_cast<unsigned short>(__builtin_ctz(x));
              const unsigned short cy = static_cast<unsigned short>(__builtin_ctz(y));
              if (xy) {
                col[baseRow + 5] = cx;
                col[baseRow + 6] = cy;
                emitLeaf();
              }
              if (yx) {
                col[baseRow + 5] = cy;
                col[baseRow + 6] = cx;
                emitLeaf();
              }
            }
          }
        }
      }
    }
  }

  void step8(int baseRow, unsigned cols, unsigned ld, unsigned rd) {
    const unsigned rem = full & ~cols;
    const unsigned h7 = rem & rowAllow[baseRow + 7] & ~((ld << 7) | (rd >> 7));
    if (!h7) return;
    const unsigned h0 = rem & rowAllow[baseRow] & ~(ld | rd);
    if (!h0) return;
    const unsigned h1 = rem & rowAllow[baseRow + 1] & ~((ld << 1) | (rd >> 1));
    if (!h1) return;
    const unsigned h2 = rem & rowAllow[baseRow + 2] & ~((ld << 2) | (rd >> 2));
    if (!h2) return;
    const unsigned h3 = rem & rowAllow[baseRow + 3] & ~((ld << 3) | (rd >> 3));
    if (!h3) return;
    const unsigned h4 = rem & rowAllow[baseRow + 4] & ~((ld << 4) | (rd >> 4));
    if (!h4) return;
    const unsigned h5 = rem & rowAllow[baseRow + 5] & ~((ld << 5) | (rd >> 5));
    if (!h5) return;
    const unsigned h6 = rem & rowAllow[baseRow + 6] & ~((ld << 6) | (rd >> 6));
    if (!h6) return;
    if ((h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7) != rem) return;

    unsigned avail = h0;
    while (avail) {
      const unsigned bit = avail & (~avail + 1u);
      avail ^= bit;
      col[baseRow] = static_cast<unsigned short>(__builtin_ctz(bit));
      complete7(baseRow + 1, cols | bit, (ld | bit) << 1, (rd | bit) >> 1);
    }
  }

  void search(int row, unsigned cols, unsigned ld, unsigned rd) {
    if (row == c1Limit_ && (cols & 2u) == 0u) return;
    if (row == n) {
      emitLeaf();
      return;
    }
    if (n >= 11 && row == n - 8) {
      step8(row, cols, ld, rd);
      return;
    }
    if (n >= 9 && row == n - 7) {
      complete7(row, cols, ld, rd);
      return;
    }
    unsigned avail = rowAllow[row] & ~(cols | ld | rd);
    while (avail) {
      const unsigned bit = avail & (~avail + 1u);
      avail ^= bit;
      col[row] = static_cast<unsigned short>(__builtin_ctz(bit));
      search(row + 1, cols | bit, (ld | bit) << 1, (rd | bit) >> 1);
    }
  }

  void lockFutureQueen(int qr, int qc) {
    rowAllow[qr] = static_cast<unsigned short>(1u << qc);
    const unsigned qbit = 1u << qc;
    for (int r = 0; r < n; ++r) {
      if (r == qr) continue;
      unsigned ban = qbit;
      const int d = (r > qr) ? (r - qr) : (qr - r);
      if (qc + d < n) ban |= (1u << (qc + d));
      if (qc - d >= 0) ban |= (1u << (qc - d));
      rowAllow[r] = static_cast<unsigned short>(rowAllow[r] & ~ban);
    }
  }

  std::vector<std::vector<int>> run() {
    if (n == 1) return {{0}};
    if (n < 4) return {};

    // 1. Corner Orbits: fix (0, 0) and enforce canonical transpose tie-break inv[1] < col[1].
    cornerMode = true;
    col[0] = 0;
    for (int c1 = 3; c1 < n; ++c1) {
      c1Limit = c1;
      col[1] = static_cast<unsigned short>(c1);
      for (int r = 0; r < c1; ++r) {
        rowAllow[r] = static_cast<unsigned short>(full);
      }
      const unsigned short noCol1 = static_cast<unsigned short>(full & ~2u);
      for (int r = c1; r < n; ++r) {
        rowAllow[r] = noCol1;
      }
      if (c1 == 3) {
        rowAllow[2] = 2u;
      }
      const unsigned b1 = 1u << c1;
      const unsigned cols = 1u | b1;
      const unsigned ld = ((1u << 1) | b1) << 1;
      const unsigned rd = b1 >> 1;
      search(2, cols, ld, rd);
    }

    // 2. Non-Corner (Side) Orbits: col[0] = c0 in 1 .. (n - 2) / 2.
    cornerMode = false;
    c1Limit = -1;
    const unsigned edgeBits = 1u | (1u << m);
    const unsigned short innerCols = static_cast<unsigned short>(full & ~edgeBits);
    const int maxC0 = (n - 2) >> 1;

    for (int topCol = 1; topCol <= maxC0; ++topCol) {
      c0 = topCol;
      col[0] = static_cast<unsigned short>(c0);
      const int mc0 = m - c0;

      for (int r = 1; r < m; ++r) {
        unsigned allow = innerCols;
        if (r > c0 && r <= mc0) allow |= 1u;
        if (r >= c0 && r < mc0) allow |= (1u << m);
        rowAllow[r] = static_cast<unsigned short>(allow);
      }
      const unsigned loMask = (1u << (c0 + 1)) - 1u;
      const unsigned hiMask = (1u << (mc0 + 1)) - 1u;
      rowAllow[m] = static_cast<unsigned short>(hiMask & ~loMask);

      if (c0 + 1 == mc0) {
        lockFutureQueen(c0, m);
        lockFutureQueen(mc0, 0);
        lockFutureQueen(m, mc0);
        const unsigned b0 = 1u << c0;
        if (n == 8) {
          complete7(1, b0, b0 << 1, b0 >> 1);
        } else {
          search(1, b0, b0 << 1, b0 >> 1);
        }
      } else if (c0 == 1) {
        rowAllow[1] = static_cast<unsigned short>(rowAllow[1] & ~(1u << m));
        const unsigned b0 = 2u;
        if (n == 8) {
          complete7(1, b0, b0 << 1, b0 >> 1);
        } else {
          search(1, b0, b0 << 1, b0 >> 1);
        }

        for (int r = 2; r < m; ++r) {
          unsigned allow = innerCols;
          if (r <= mc0) allow |= 1u;
          rowAllow[r] = static_cast<unsigned short>(allow);
        }
        rowAllow[m] = static_cast<unsigned short>(hiMask & ~loMask);
        lockFutureQueen(mc0, 0);
        lockFutureQueen(m, mc0);
        col[1] = static_cast<unsigned short>(m);
        const unsigned bm = 1u << m;
        const unsigned cols2 = b0 | bm;
        const unsigned ld2 = ((b0 << 1) | bm) << 1;
        const unsigned rd2 = ((b0 >> 1) | bm) >> 1;
        search(2, cols2, ld2, rd2);
      } else {
        const unsigned b0 = 1u << c0;
        if (n == 8) {
          complete7(1, b0, b0 << 1, b0 >> 1);
        } else {
          search(1, b0, b0 << 1, b0 >> 1);
        }
      }
    }

    return std::move(out);
  }
};

}

std::vector<std::vector<int>> solveNQueens(int n) {
  return OrbitSolver(n).run();
}
