#include <cstdint>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

__attribute__((noinline))
void solveIter(int n, uint32_t rem_rows, uint32_t free_cols,
               uint32_t d1, uint32_t d2, uint8_t* board,
               std::vector<std::vector<int>>& out) {
  const int m = n - 1;
  struct Frame {
    uint32_t d1;
    uint32_t d2;
    uint16_t next_rows;
    uint16_t free_cols;
    uint16_t avail;
    uint8_t r;
  };
  Frame stk[14];
  int sp = 0;

  for (;;) {
    for (;;) {
      // Closed-form O(1) resolution for k = 0, 1, or 2 remaining rows
      const uint32_t rA = rem_rows & (rem_rows - 1u);
      if ((rA & (rA - 1u)) == 0) {
        int r0 = 0, r1 = 0, cx = 0, cy = 0;
        int mode;
        if (rA == 0) {
          if (rem_rows) {
            const int r = __builtin_ctz(rem_rows);
            if ((d1 & (free_cols << r)) | (d2 & (free_cols << (m - r)))) break;
            board[r] = static_cast<uint8_t>(__builtin_ctz(free_cols));
          }
          mode = 4;  // single solution ready in board[]
        } else {
          r0 = __builtin_ctz(rem_rows);
          r1 = __builtin_ctz(rA);
          const uint32_t x = free_cols & (0u - free_cols), y = free_cols ^ x;
          if ((x << (r1 - r0)) == y) break;  // remaining two columns share a diagonal
          const uint32_t a0 = free_cols & ~((d1 >> r0) | (d2 >> (m - r0)));
          const uint32_t a1 = free_cols & ~((d1 >> r1) | (d2 >> (m - r1)));
          mode = (((a0 & x) && (a1 & y)) ? 1 : 0) | (((a0 & y) && (a1 & x)) ? 2 : 0);
          if (!mode) break;
          cx = __builtin_ctz(x);
          cy = __builtin_ctz(y);
        }
        do {
          if (mode & 1) {
            board[r0] = static_cast<uint8_t>(cx);
            board[r1] = static_cast<uint8_t>(cy);
            mode &= ~1;
          } else if (mode & 2) {
            board[r0] = static_cast<uint8_t>(cy);
            board[r1] = static_cast<uint8_t>(cx);
            mode = 0;
          } else {
            mode = 0;
          }
          out.emplace_back(board, board + n);
        } while (mode);
        break;
      }

      // Scan remaining rows: naked-single propagation + bit-parallel column counts + MRV
      uint32_t s1 = 0, s2 = 0;
      int best_r = -1;
      uint32_t best_avail = 0;
      int best_cnt = 64;
      bool dead = false;

      for (uint32_t t = rem_rows; t; t &= t - 1u) {
        const int r = __builtin_ctz(t);
        const uint32_t avail = free_cols & ~((d1 >> r) | (d2 >> (m - r)));
        if (avail == 0) { dead = true; break; }
        if ((avail & (avail - 1u)) == 0) {
          board[r] = static_cast<uint8_t>(__builtin_ctz(avail));
          rem_rows ^= (1u << r);
          free_cols ^= avail;
          d1 |= (avail << r);
          d2 |= (avail << (m - r));
          goto next_prop;
        }
        s2 |= s1 & avail;
        s1 |= avail;
        const int cnt = __builtin_popcount(avail);
        if (cnt < best_cnt) {
          best_cnt = cnt;
          best_r = r;
          best_avail = avail;
        }
      }
      if (dead || s1 != free_cols) break;

      // Hidden-single (lonely column) propagation & collision pruning
      {
        uint32_t lonely = free_cols & ~s2;
        if (lonely) {
          for (uint32_t t = rem_rows; t; t &= t - 1u) {
            const int r = __builtin_ctz(t);
            const uint32_t hit = lonely & ~((d1 >> r) | (d2 >> (m - r)));
            if (!hit) continue;
            if (hit & (hit - 1u)) { dead = true; break; }
            board[r] = static_cast<uint8_t>(__builtin_ctz(hit));
            rem_rows ^= (1u << r);
            free_cols ^= hit;
            d1 |= (hit << r);
            d2 |= (hit << (m - r));
            lonely ^= hit;
            if (!lonely) break;
          }
          if (dead || lonely) break;
          continue;
        }
      }

      // Branch on MRV row (always has >= 2 options): push remaining choices and descend
      {
        const uint32_t next_rows = rem_rows ^ (1u << best_r);
        const uint32_t cbit = best_avail & (0u - best_avail);
        stk[sp++] = {d1, d2, static_cast<uint16_t>(next_rows),
                     static_cast<uint16_t>(free_cols),
                     static_cast<uint16_t>(best_avail ^ cbit),
                     static_cast<uint8_t>(best_r)};
        board[best_r] = static_cast<uint8_t>(__builtin_ctz(cbit));
        rem_rows = next_rows;
        free_cols ^= cbit;
        d1 |= (cbit << best_r);
        d2 |= (cbit << (m - best_r));
      }
    next_prop:;
    }

    if (sp == 0) return;
    Frame& f = stk[sp - 1];
    const uint32_t avail = f.avail;
    const uint32_t cbit = avail & (0u - avail);
    const uint32_t rem = avail ^ cbit;
    const int r = f.r;
    rem_rows = f.next_rows;
    free_cols = f.free_cols ^ cbit;
    d1 = f.d1 | (cbit << r);
    d2 = f.d2 | (cbit << (m - r));
    board[r] = static_cast<uint8_t>(__builtin_ctz(cbit));
    if (rem) f.avail = static_cast<uint16_t>(rem);
    else --sp;
  }
}

}  // namespace

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n <= 0 || n == 2 || n == 3 || n > 16) return {};

  const int m = n - 1;
  uint32_t rem_rows = (1u << n) - 1u;
  uint32_t free_cols = rem_rows;
  uint32_t d1 = 0, d2 = 0;
  uint8_t board[16];

  for (const auto& q : preplaced) {
    const int r = q.first, c = q.second;
    if (static_cast<unsigned>(r) >= static_cast<unsigned>(n) ||
        static_cast<unsigned>(c) >= static_cast<unsigned>(n)) return {};

    const uint32_t rbit = 1u << r;
    if ((rem_rows & rbit) == 0) {
      if (board[r] == c) continue;
      return {};
    }
    const uint32_t cbit = 1u << c;
    const uint32_t d1bit = 1u << (r + c), d2bit = 1u << (m - r + c);
    if (((free_cols & cbit) == 0) | ((d1 & d1bit) != 0) | ((d2 & d2bit) != 0)) return {};

    rem_rows ^= rbit;
    free_cols ^= cbit;
    d1 |= d1bit;
    d2 |= d2bit;
    board[r] = static_cast<uint8_t>(c);
  }

  std::vector<std::vector<int>> solutions;
  solutions.reserve(32);
  solveIter(n, rem_rows, free_cols, d1, d2, board, solutions);
  return solutions;
}
