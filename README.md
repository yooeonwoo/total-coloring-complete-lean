# Total Coloring Conjecture for Complete Graphs in Lean 4

A standalone, sorry-free Lean 4 / Mathlib (`v4.35.0-rc2`) formalization proving the Total Coloring Conjecture for complete graphs (`TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph`), matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/TotalColoringConjecture.lean) verbatim:

$$\chi''(K_n) \le \Delta(K_n) + 2.$$

## Proof Outline

For any odd $m \ge n$, assigning vertex $v \in \mathrm{Fin}\,n$ color $2v \bmod m$ and edge $\{u, v\}$ color $(u + v) \bmod m$ produces a proper $m$-total coloring of $K_n$. Applying $m = n$ for odd $n \ge 1$ and $m = n + 1$ for even $n \ge 2$ yields $\chi''(K_n) \le \Delta(K_n) + 2$.

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0. See [LICENSE](LICENSE).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
