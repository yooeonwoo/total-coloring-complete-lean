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

/-!
# Behzad (1965): Total coloring of complete graphs

Proves `TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph`:
for every `n : ℕ`, `(completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2`.
-/

open SimpleGraph

namespace TotalColoringComplete

private lemma add_mod_eq_ite {m x y : ℕ} (hx : x < m) (hy : y < m) :
    (x + y) % m = if x + y < m then x + y else x + y - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma eq_of_two_mul_mod_eq {m a b : ℕ} (hm : m % 2 = 1) (ha : a < m) (hb : b < m)
    (h : (2 * a) % m = (2 * b) % m) : a = b := by
  have ha' : (a + a) % m = if a + a < m then a + a else a + a - m := add_mod_eq_ite ha ha
  have hb' : (b + b) % m = if b + b < m then b + b else b + b - m := add_mod_eq_ite hb hb
  have h' : (a + a) % m = (b + b) % m := by simpa [two_mul] using h
  rw [ha', hb'] at h'
  split_ifs at h' <;> omega

private lemma eq_of_add_mod_eq {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (h : (a + b) % m = (a + c) % m) : b = c := by
  rw [add_mod_eq_ite ha hb, add_mod_eq_ite ha hc] at h
  split_ifs at h <;> omega

/-- For any odd `m ≥ n`, the complete graph `K_n` is totally `m`-colourable. -/
theorem totalColorable_completeGraph_of_le_odd {n m : ℕ} (hnm : n ≤ m) (hm : m % 2 = 1) :
    (completeGraph (Fin n)).TotalColorable m := by
  have hmpos : 0 < m := by omega
  let edgeCol : Sym2 (Fin n) → Fin m :=
    Sym2.lift ⟨fun u v => ⟨(u.val + v.val) % m, Nat.mod_lt _ hmpos⟩,
      fun u v => Fin.ext (by simp [Nat.add_comm])⟩
  let c : Fin n ⊕ (completeGraph (Fin n)).edgeSet → Fin m :=
    Sum.elim (fun v => ⟨(2 * v.val) % m, Nat.mod_lt _ hmpos⟩) (fun e => edgeCol e.1)
  refine ⟨c, ?_, ?_, ?_⟩
  · -- Adjacent vertices receive distinct colours
    intro u v huv hcol
    have hmod : (2 * u.val) % m = (2 * v.val) % m := congrArg Fin.val hcol
    have heq : u.val = v.val :=
      eq_of_two_mul_mod_eq hm (lt_of_lt_of_le u.isLt hnm) (lt_of_lt_of_le v.isLt hnm) hmod
    exact huv (Fin.ext heq)
  · -- Distinct incident edges receive distinct colours
    rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hve, hvf⟩ hcol
    induction e using Sym2.ind with | _ a b =>
    induction f using Sym2.ind with | _ d g =>
    have hmod : (a.val + b.val) % m = (d.val + g.val) % m := congrArg Fin.val hcol
    rw [Sym2.mem_iff] at hve hvf
    have hne : s(a, b) ≠ s(d, g) := fun h => hef (Subtype.ext h)
    have ha := lt_of_lt_of_le a.isLt hnm
    have hb := lt_of_lt_of_le b.isLt hnm
    have hd := lt_of_lt_of_le d.isLt hnm
    have hg := lt_of_lt_of_le g.isLt hnm
    rcases hve with rfl | rfl <;> rcases hvf with rfl | rfl
    · have h := Fin.ext (eq_of_add_mod_eq ha hb hg hmod)
      subst h; exact hne rfl
    · rw [Nat.add_comm d.val v.val] at hmod
      have h := Fin.ext (eq_of_add_mod_eq ha hb hd hmod)
      subst h; exact hne Sym2.eq_swap
    · rw [Nat.add_comm a.val v.val] at hmod
      have h := Fin.ext (eq_of_add_mod_eq hb ha hg hmod)
      subst h; exact hne Sym2.eq_swap
    · rw [Nat.add_comm a.val v.val, Nat.add_comm d.val v.val] at hmod
      have h := Fin.ext (eq_of_add_mod_eq hb ha hd hmod)
      subst h; exact hne rfl
  · -- Each vertex and its incident edges receive distinct colours
    rintro v ⟨e, he⟩ hve hcol
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := he
    have hmod : (2 * v.val) % m = (a.val + b.val) % m := congrArg Fin.val hcol
    rw [two_mul] at hmod
    rw [Sym2.mem_iff] at hve
    have ha := lt_of_lt_of_le a.isLt hnm
    have hb := lt_of_lt_of_le b.isLt hnm
    rcases hve with rfl | rfl
    · exact hab (Fin.ext (eq_of_add_mod_eq ha ha hb hmod))
    · rw [Nat.add_comm a.val v.val] at hmod
      exact hab (Fin.ext (eq_of_add_mod_eq hb hb ha hmod)).symm

/-- For `n ≥ 1`, `n - 1 ≤ (completeGraph (Fin n)).maxDegree`. -/
lemma sub_one_le_maxDegree_completeGraph {n : ℕ} (hn : 0 < n) :
    n - 1 ≤ (completeGraph (Fin n)).maxDegree := by
  let v : Fin n := ⟨0, hn⟩
  have hdeg : (completeGraph (Fin n)).degree v = n - 1 := by
    have hnf : (completeGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  rw [← hdeg]
  exact (completeGraph (Fin n)).degree_le_maxDegree v

end TotalColoringComplete

open SimpleGraph in
public theorem TotalColoringComplete.complete_graph_proof (n : ℕ) :
    (completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcol : (completeGraph (Fin 0)).TotalColorable 0 :=
      ⟨fun x => match x with
        | Sum.inl u => Fin.elim0 u
        | Sum.inr e => False.elim (Sym2.ind (fun u _ => Fin.elim0 u) e.1),
       ⟨fun u => Fin.elim0 u,
        fun e => False.elim (Sym2.ind (fun u _ => Fin.elim0 u) e.1),
        fun u => Fin.elim0 u⟩⟩
    have hle : (completeGraph (Fin 0)).totalChromaticNumber ≤ 0 := Nat.sInf_le hcol
    omega
  · have hΔ := TotalColoringComplete.sub_one_le_maxDegree_completeGraph hn
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have hcol : (completeGraph (Fin n)).TotalColorable (n + 1) :=
        TotalColoringComplete.totalColorable_completeGraph_of_le_odd (Nat.le_succ n) (by omega)
      have hle : (completeGraph (Fin n)).totalChromaticNumber ≤ n + 1 := Nat.sInf_le hcol
      omega
    · have hcol : (completeGraph (Fin n)).TotalColorable n :=
        TotalColoringComplete.totalColorable_completeGraph_of_le_odd le_rfl hodd
      have hle : (completeGraph (Fin n)).totalChromaticNumber ≤ n := Nat.sInf_le hcol
      omega
