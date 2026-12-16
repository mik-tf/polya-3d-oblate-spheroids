# Pólya's Conjecture for Three-Dimensional Oblate Spheroids

A computer-assisted proof that every three-dimensional oblate spheroid satisfies Pólya's inequality for Dirichlet eigenvalues. The proof combines analytic pillars (Faber-Krahn, a transfer from the ball, a cylinder and pancake floor, a Hellmann-Feynman high-frequency tail) with a compact closure of 2,133,629 rectangles in twenty-eight regions, computed on a GPU and rechecked in exact rational arithmetic, and a standalone Lean 4 assembly of the case split.

Version 1.0.2, 2026-12-16. Concept DOI: https://doi.org/10.5281/zenodo.25262622.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25262622.svg)](https://doi.org/10.5281/zenodo.25262622)

## Main Result

For $\gamma \in (0, 1]$ let $E_\gamma$ be the oblate spheroid with axis ratio $\gamma$ and the volume of the unit ball.

**Main theorem.** For every $\gamma \in (0, 1]$ and every $\lambda \ge 0$,

$$N_D(\lambda; E_\gamma) \le \frac{2}{9\pi}\,\lambda^{3/2}.$$

- **Pillars (Theorem A):** the inequality holds for every $\lambda \ge 0$ when $\gamma \in (0, 1/50] \cup [99/100, 199/200] \cup \{1\}$; for every $\gamma$ when $\lambda \ge 1021^2$; and for every $\gamma$ when $\lambda \le 12.15\,\gamma^{-4/3}$.
- **Compact closure:** the twenty-eight remaining regions (three pancake regions and twenty-five strips) are closed by a cell lemma checked on a GPU (2,133,629 rectangles) and rechecked by an independent C99 verifier in exact rational arithmetic. The smallest certified margin is $1.229261 \times 10^{-3}$, on the strip $\gamma \in [17/20, 9/10]$. A 112-point parity check agrees between the GPU and CPU builds at `-O0` and `-O2` with no fused multiply-add.
- **Lean 4:** the case split, the seam cover and the table of all twenty-eight certificates, each bound to its file by a SHA-256 digest, are checked in Lean.

## Repository Contents

- `paper.md`, `polya-3d-oblate-spheroids.pdf`: the research manuscript.
- `intro/intro.md`, `intro/can-a-flattened-drum-outrun-its-volume.pdf`: a plain-language introduction.
- `figures/`, `intro/figures/`: figures of the paper and the introduction.
- `code/`: the C99 pillar programs, the high-frequency interval certificate, the GPU kernel, the seam verifier, the C99 compact verifier `verify_compact_cert.c`, the Lean row generator `gen_lean_rows.py` and the figure script `make_figures.py`.
- `results/`: the pillar certificates, the twenty-eight compact certificates with the digest table `sha256_a100_certs.json` and the seam coverage audit.
- `lean/`: a standalone Lean 4 (`v4.36.0`) development with no Mathlib (`Polya3DOblate`, 34 theorems with `#print axioms`, axioms only `propext`, `Quot.sound`, `Classical.choice`, no `sorry`, no `native_decide`). The certificate table is in `lean/Polya3DOblate/StripTable.lean` and `lean/Polya3DOblate/Strips15to26.lean`.

## Verification

Requires a C99 compiler, Python 3 with `mpmath`, and Lean 4 `v4.36.0` (via `elan`).

```bash
cc -O2 -std=c99 -ffp-contract=off -frounding-math \
   -o verify_compact_cert code/verify_compact_cert.c -lm
./verify_compact_cert results/a100_cert_*.json
python3 code/polya_3d_oblate_seam_verify.py results
cd lean && lake build
```

## License

- Research manuscripts and figures: CC BY 4.0 (`LICENSE-paper.md`).
- Code and Lean 4 sources: MIT (`LICENSE`).
