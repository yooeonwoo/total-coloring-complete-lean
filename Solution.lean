/-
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

public import TotalColoringComplete.Defs
public import TotalColoringComplete.Proof

@[expose] public section

open SimpleGraph

namespace TotalColoringConjecture

/--
**Complete graphs.**

The total chromatic number of $K_n$ is $n$ for odd $n$ and $n + 1$ for even $n$,
so in particular the total colouring conjecture holds for complete graphs.
-/
theorem total_coloring_conjecture.variants.complete_graph (n : ℕ) :
    (completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2 :=
  TotalColoringComplete.complete_graph_proof n

end TotalColoringConjecture
