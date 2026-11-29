/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A function `c` on the vertices and edges of `G` (an element of `V ⊕ G.edgeSet`) is a
**total colouring** if adjacent vertices, incident (distinct) edges, and each vertex together
with its incident edges receive different colours. -/
def IsTotalColoring {ι : Type*} (c : V ⊕ G.edgeSet → ι) : Prop :=
  (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
  (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
    c (Sum.inr e) ≠ c (Sum.inr f)) ∧
  (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))

/-- `G` is **totally `n`-colourable** if it has a total colouring with `n` colours. -/
def TotalColorable (n : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin n, G.IsTotalColoring c

/-- The **total chromatic number** `χ''(G)`: the least number of colours in a total colouring. -/
noncomputable def totalChromaticNumber : ℕ :=
  sInf {n | G.TotalColorable n}

end SimpleGraph

open SimpleGraph

namespace TotalColoringConjecture

/--
**Complete graphs.**

The total chromatic number of $K_n$ is $n$ for odd $n$ and $n + 1$ for even $n$,
so in particular the total colouring conjecture holds for complete graphs.
-/
theorem total_coloring_conjecture.variants.complete_graph (n : ℕ) :
    (completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2 := by
  sorry

end TotalColoringConjecture
