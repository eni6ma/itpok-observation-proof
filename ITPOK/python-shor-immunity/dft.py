"""Exact unitary 1-D and 2-D Discrete Fourier Transforms using Python stdlib cmath."""

from __future__ import annotations
import cmath
import math
from typing import Sequence


def dft_1d(vec: Sequence[complex]) -> list[complex]:
    """Unitary 1-D DFT on Z_n: out[k] = (1/sqrt(n)) * sum_x vec[x] * exp(2*pi*i*k*x/n)."""
    n = len(vec)
    if n == 0:
        raise ValueError("empty vector")
    scale = 1.0 / math.sqrt(n)
    out: list[complex] = []
    for k in range(n):
        acc = 0j
        for x, val in enumerate(vec):
            acc += val * cmath.exp(2j * math.pi * (k * x) / n)
        out.append(acc * scale)
    return out


def dft_2d(grid: Sequence[Sequence[complex]]) -> list[list[complex]]:
    """Unitary 2-D DFT on Z_n x Z_n."""
    n = len(grid)
    if n == 0 or any(len(row) != n for row in grid):
        raise ValueError("grid must be non-empty square")
    scale = 1.0 / n
    out: list[list[complex]] = [[0j] * n for _ in range(n)]
    for k1 in range(n):
        for k2 in range(n):
            acc = 0j
            for a in range(n):
                row = grid[a]
                for b in range(n):
                    acc += row[b] * cmath.exp(2j * math.pi * (k1 * a + k2 * b) / n)
            out[k1][k2] = acc * scale
    return out


def probabilities_1d(vec: Sequence[complex]) -> list[float]:
    return [abs(z) ** 2 for z in vec]


def probabilities_2d(grid: Sequence[Sequence[complex]]) -> list[list[float]]:
    return [[abs(z) ** 2 for z in row] for row in grid]
