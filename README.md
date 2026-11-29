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
