/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Annihilation
public import PaperLib.Combinatorics.SimpleGraph.HavelHakimi
public import PaperLib.Combinatorics.SimpleGraph.Majorization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.Combinatorics.SimpleGraph.ResidueMajorization

/-!
# Favaron–Mahéo–Saclé Residue Bounds and Vertex Deletion

This module develops the theorems of Favaron, Mahéo, and Saclé (1991) relating the Havel–Hakimi
residue `SimpleGraph.residue` to the Caro–Wei sum `SimpleGraph.caroWeiSum`, the independence
number `SimpleGraph.indepNum`, and Pepper's annihilation number `SimpleGraph.annihilationNum`,
together with finite evaluations and a strict-inequality witness on $K_{2,3}$. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

* `PaperLib.SimpleGraph.listCaroWeiSum`: the Caro–Wei reciprocal sum
  $\sum_{d \in L} \frac{1}{d + 1}$ of a list `L : List ℕ`.

## Main results

* `PaperLib.SimpleGraph.listCaroWeiSum_def`, `PaperLib.SimpleGraph.listCaroWeiSum_nil`,
  `PaperLib.SimpleGraph.listCaroWeiSum_cons`, `PaperLib.SimpleGraph.listCaroWeiSum_append`,
  `PaperLib.SimpleGraph.listCaroWeiSum_nonneg`, `PaperLib.SimpleGraph.listCaroWeiSum_perm`,
  `PaperLib.SimpleGraph.listCaroWeiSum_sortDesc`,
  `PaperLib.SimpleGraph.listCaroWeiSum_replicate_zero`,
  `PaperLib.SimpleGraph.listCaroWeiSum_sortDegreesDesc`: basic algebra, permutation invariance,
  and sequence-to-list bridge for `PaperLib.SimpleGraph.listCaroWeiSum`.
* `PaperLib.SimpleGraph.listCaroWeiSum_le_hhStepList`,
  `PaperLib.SimpleGraph.IsHHValidList.listCaroWeiSum_le_hhResidueList`,
  `PaperLib.SimpleGraph.IsGraphical.seqCaroWeiSum_le_seqResidue`,
  `PaperLib.SimpleGraph.caroWeiSum_le_residue`: monotonicity of the Caro–Wei sum along valid
  Havel–Hakimi steps and the Favaron–Mahéo–Saclé lower bound `G.caroWeiSum ≤ (G.residue : ℝ)`.
* `PaperLib.SimpleGraph.majorizesDesc_hhStepList_induce_compl_of_maxDegree`,
  `PaperLib.SimpleGraph.residue_le_residue_induce_compl_of_maxDegree`: max-degree vertex
  deletion majorization and residue monotonicity `G.residue ≤ (G.induce ({v}ᶜ : Set V)).residue`.
* `PaperLib.SimpleGraph.residue_le_indepNum`,
  `PaperLib.SimpleGraph.residue_le_annihilationNum`: Favaron–Mahéo–Saclé's residue–independence
  theorem `G.residue ≤ G.indepNum` and the corollary `G.residue ≤ G.annihilationNum`.
* `PaperLib.SimpleGraph.residue_top_fin_two`, `PaperLib.SimpleGraph.residue_top_fin_four`,
  `PaperLib.SimpleGraph.residue_pathGraph_four`, `PaperLib.SimpleGraph.residue_cycleGraph_four`,
  `PaperLib.SimpleGraph.residue_cycleGraph_five`,
  `PaperLib.SimpleGraph.residue_completeBipartiteGraph_two_three`,
  `PaperLib.SimpleGraph.indepNum_completeBipartiteGraph_two_three`,
  `PaperLib.SimpleGraph.residue_lt_indepNum_completeBipartiteGraph_two_three`: finite evaluations
  and strict separation `R(K_{2,3}) = 2 < 3 = α(K_{2,3})`.

## References

* O. Favaron, M. Mahéo, and J.-F. Saclé (1991), *On the residue of a graph*, Journal of Graph
  Theory **15**, no. 1, 39–64, `doi:10.1002/jgt.3190150107`.
* S. L. Hakimi (1962), *On realizability of a set of integers as degrees of the vertices of a
  linear graph. I*, Journal of the Society for Industrial and Applied Mathematics **10**, no. 3,
  496–506, `doi:10.1137/0110037`.
* F. Jelen (1999), *$k$-Independence and the $k$-residue of a graph*, Journal of Graph Theory
  **32**, no. 3, 241–249, `doi:10.1002/(sici)1097-0118(199911)32:3<241::aid-jgt4>3.3.co;2-j`.
* R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-3-662-53622-3`.
* A. W. Marshall, I. Olkin, and B. C. Arnold (2010), *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer Series in Statistics, Springer,
  `doi:10.1007/978-0-387-68276-1`.

## Tags

simple graph, residue, Havel–Hakimi, Caro–Wei sum, independence number, annihilation number
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Finset List

/-! ### 1. List Caro–Wei Sum and the Caro–Wei–Residue Lower Bound -/

section ListCaroWei

/-- The Caro–Wei reciprocal sum $\sum_{d \in L} \frac{1}{d + 1}$ of a list `L : List ℕ`. -/
noncomputable def listCaroWeiSum (L : List ℕ) : ℝ :=
  (L.map fun d : ℕ ↦ (1 : ℝ) / ((d : ℝ) + 1)).sum

/-- Definitional unfolding of `PaperLib.SimpleGraph.listCaroWeiSum`. -/
theorem listCaroWeiSum_def (L : List ℕ) :
    listCaroWeiSum L = (L.map fun d : ℕ ↦ (1 : ℝ) / ((d : ℝ) + 1)).sum := by
  rw [listCaroWeiSum]

/-- The list Caro–Wei sum of the empty list is `0`. -/
@[simp] theorem listCaroWeiSum_nil : listCaroWeiSum [] = 0 := by
  rw [listCaroWeiSum_def]; simp

/-- Cons step formula for `PaperLib.SimpleGraph.listCaroWeiSum`. -/
@[simp] theorem listCaroWeiSum_cons (a : ℕ) (L : List ℕ) :
    listCaroWeiSum (a :: L) = (1 : ℝ) / ((a : ℝ) + 1) + listCaroWeiSum L := by
  rw [listCaroWeiSum_def, listCaroWeiSum_def, List.map_cons, List.sum_cons]

/-- Concatenation additivity for `PaperLib.SimpleGraph.listCaroWeiSum`. -/
@[simp] theorem listCaroWeiSum_append (L₁ L₂ : List ℕ) :
    listCaroWeiSum (L₁ ++ L₂) = listCaroWeiSum L₁ + listCaroWeiSum L₂ := by
  rw [listCaroWeiSum_def, listCaroWeiSum_def, listCaroWeiSum_def, List.map_append, List.sum_append]

/-- The list Caro–Wei sum is always nonnegative. -/
theorem listCaroWeiSum_nonneg (L : List ℕ) : 0 ≤ listCaroWeiSum L := by
  induction L with
  | nil => simp
  | cons a L ih => rw [listCaroWeiSum_cons]; positivity

/-- Permuted lists have equal Caro–Wei sums. -/
theorem listCaroWeiSum_perm {L₁ L₂ : List ℕ} (h : L₁ ~ L₂) :
    listCaroWeiSum L₁ = listCaroWeiSum L₂ := by
  rw [listCaroWeiSum_def, listCaroWeiSum_def]
  exact (h.map _).sum_eq

/-- Descending rearrangement preserves `PaperLib.SimpleGraph.listCaroWeiSum`. -/
@[simp] theorem listCaroWeiSum_sortDesc (L : List ℕ) :
    listCaroWeiSum (sortDesc L) = listCaroWeiSum L :=
  listCaroWeiSum_perm (sortDesc_perm L)

/-- The all-zero list of length `n` has list Caro–Wei sum `n`. -/
@[simp] theorem listCaroWeiSum_replicate_zero (n : ℕ) :
    listCaroWeiSum (List.replicate n 0) = (n : ℝ) := by
  rw [listCaroWeiSum_def, List.map_replicate, List.sum_replicate]; simp

/-- The list Caro–Wei sum of `sortDegreesDesc d` agrees with `seqCaroWeiSum d`. -/
theorem listCaroWeiSum_sortDegreesDesc {V : Type*} [Fintype V] (d : V → ℕ) :
    listCaroWeiSum (sortDegreesDesc d) = seqCaroWeiSum d := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [← seqCaroWeiSum_comp_equiv e d, ← sortDegreesDesc_comp_equiv e d,
    sortDegreesDesc_eq_sortDesc_ofFn, listCaroWeiSum_sortDesc, listCaroWeiSum_def,
    seqCaroWeiSum_def, List.map_ofFn, Fin.sum_ofFn]
  rfl

private lemma listCaroWeiSum_map_pred_sub (L : List ℕ) {k : ℕ}
    (hpos : ∀ x ∈ L, 1 ≤ x) (hle : ∀ x ∈ L, x ≤ k + 1) :
    (L.length : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
      listCaroWeiSum (L.map (· - 1)) - listCaroWeiSum L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha1 := hpos a List.mem_cons_self
    have hak : (a : ℝ) ≤ k + 1 := by exact_mod_cast hle a List.mem_cons_self
    have hih := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
      fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    have hstep : (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
        (1 : ℝ) / (((a - 1 : ℕ) : ℝ) + 1) - (1 : ℝ) / ((a : ℝ) + 1) := by
      rw [Nat.cast_sub ha1, Nat.cast_one, sub_add_cancel, show (1 : ℝ) / (a : ℝ) -
        (1 : ℝ) / ((a : ℝ) + 1) = (1 : ℝ) / ((a : ℝ) * ((a : ℝ) + 1)) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    simp only [List.map_cons, listCaroWeiSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_div]
    linarith

/-- One valid Havel–Hakimi reduction step does not decrease `listCaroWeiSum`. -/
theorem listCaroWeiSum_le_hhStepList {L rest : List ℕ} {k : ℕ}
    (hsort : sortDesc L = (k + 1) :: rest) (hk : k + 1 ≤ rest.length)
    (hpos : ∀ x ∈ rest.take (k + 1), 1 ≤ x) :
    listCaroWeiSum L ≤ listCaroWeiSum (hhStepList L) := by
  have hpw := (List.pairwise_cons.mp (hsort ▸ pairwise_ge_sortDesc L)).1
  have hgain := listCaroWeiSum_map_pred_sub (rest.take (k + 1)) hpos
    fun x hx ↦ hpw x (List.mem_of_mem_take hx)
  have hcancel : ((k : ℝ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    have : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [List.length_take, Nat.min_eq_left hk, Nat.cast_add, Nat.cast_one, hcancel] at hgain
  rw [← listCaroWeiSum_sortDesc L, hsort, listCaroWeiSum_cons, hhStepList_of_head_succ hsort,
    listCaroWeiSum_sortDesc, listCaroWeiSum_append]
  have hsplit : listCaroWeiSum rest =
      listCaroWeiSum (rest.take (k + 1)) + listCaroWeiSum (rest.drop (k + 1)) := by
    rw [← listCaroWeiSum_append, List.take_append_drop]
  linarith

/-- Every Havel–Hakimi valid list `L` satisfies `listCaroWeiSum L ≤ (hhResidueList L : ℝ)`. -/
theorem IsHHValidList.listCaroWeiSum_le_hhResidueList {L : List ℕ} (hL : IsHHValidList L) :
    listCaroWeiSum L ≤ (hhResidueList L : ℝ) := by
  suffices h : ∀ n (M : List ℕ), M.length = n → IsHHValidList M →
      listCaroWeiSum M ≤ (hhResidueList M : ℝ) from h L.length L rfl hL
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro M hM hMvalid
  cases hs : sortDesc M with
  | nil => rw [sortDesc_eq_nil_iff.mp hs]; simp
  | cons a rest =>
    cases a with
    | zero =>
      have hpw := (List.pairwise_cons.mp (hs ▸ pairwise_ge_sortDesc M)).1
      rw [← listCaroWeiSum_sortDesc M, show sortDesc M = List.replicate M.length 0 from
          List.eq_replicate_iff.mpr ⟨length_sortDesc M, fun x hx ↦ by
            rw [hs] at hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · rfl
            · have := hpw x hx'; omega⟩,
        listCaroWeiSum_replicate_zero, hhResidueList_of_head_zero hs]
    | succ k =>
      obtain ⟨hk, hpos, hstep_valid⟩ := (isHHValidList_iff_of_head_succ hs).mp hMvalid
      have hlen_M := length_sortDesc M
      rw [hs, List.length_cons] at hlen_M
      have hlen_step : (hhStepList M).length = rest.length := by
        rw [hhStepList_of_head_succ hs, length_sortDesc, List.length_append, List.length_map,
          List.length_take, List.length_drop]
        omega
      rw [hhResidueList_eq_hhStepList hs]
      exact (listCaroWeiSum_le_hhStepList hs hk hpos).trans
        (ih (hhStepList M).length (by omega) (hhStepList M) rfl hstep_valid)

/-- Every graphical degree sequence `d : V → ℕ` satisfies `seqCaroWeiSum d ≤ (seqResidue d : ℝ)`. -/
theorem IsGraphical.seqCaroWeiSum_le_seqResidue {V : Type*} [Fintype V] {d : V → ℕ}
    (hd : IsGraphical d) : seqCaroWeiSum d ≤ (seqResidue d : ℝ) := by
  rw [← listCaroWeiSum_sortDegreesDesc d, seqResidue_def]
  exact IsHHValidList.listCaroWeiSum_le_hhResidueList hd.isHHValidList_sortDegreesDesc

/-- **Favaron–Mahéo–Saclé Caro–Wei–residue lower bound**: every finite simple graph `G` satisfies
`G.caroWeiSum ≤ (G.residue : ℝ)`. -/
theorem caroWeiSum_le_residue {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.caroWeiSum ≤ (G.residue : ℝ) := by
  classical
  rw [G.caroWeiSum_eq_seqCaroWeiSum_degree, G.residue_eq_seqResidue_degree]
  exact IsGraphical.seqCaroWeiSum_le_seqResidue (isGraphical_degree G)

end ListCaroWei

/-! ### 2. Max-Degree Vertex Deletion and Favaron's Residue–Independence Bound -/

section VertexDeletion

private lemma antitone_getElem_of_pairwise_ge {L : List ℕ} (hpw : L.Pairwise (· ≥ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[j] ≤ L[i]'(by omega) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i j (by omega) hj hlt

private lemma exists_perm_getElem {L₁ L₂ : List ℕ} (hperm : L₁ ~ L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₂[e i] = L₁[i] := by
  induction hperm with
  | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | cons _ _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨⟨Fin.cases 0 (fun i ↦ (e i).succ), Fin.cases 0 (fun j ↦ (e.symm j).succ),
      Fin.cases rfl (fun _ ↦ by simp), Fin.cases rfl (fun _ ↦ by simp)⟩,
      Fin.cases rfl fun i ↦ by simpa using he i⟩
  | swap _ _ l =>
    exact ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun ⟨k, hk⟩ ↦ by
      rcases k with _ | _ | k <;> simp [Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

private def hhStepRaw (k : ℕ) (r : List ℕ) : List ℕ :=
  (r.take (k + 1)).map (· - 1) ++ r.drop (k + 1)

private lemma hhStepList_of_head_succ_raw {L r : List ℕ} {k : ℕ}
    (h : sortDesc L = (k + 1) :: r) : hhStepList L = sortDesc (hhStepRaw k r) :=
  hhStepList_of_head_succ h

@[simp] private lemma length_hhStepRaw (k : ℕ) (r : List ℕ) :
    (hhStepRaw k r).length = r.length := by
  simp only [hhStepRaw, List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

private lemma getElem_hhStepRaw {k : ℕ} {r : List ℕ} (hk : k + 1 ≤ r.length) (s : ℕ)
    (hs : s < r.length) :
    (hhStepRaw k r)[s]'(by rw [length_hhStepRaw]; exact hs) =
      if s < k + 1 then r[s] - 1 else r[s] := by
  have h1 : s < ((r.take (k + 1)).map (· - 1) ++ r.drop (k + 1)).length := by simp; omega
  change ((r.take (k + 1)).map (· - 1) ++ r.drop (k + 1))[s]'h1 = _
  have htl : ((r.take (k + 1)).map (· - 1)).length = k + 1 := by
    rw [List.length_map, List.length_take, Nat.min_eq_left hk]
  split_ifs with hlt
  · rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_take]
  · rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1
    omega

private lemma sum_hhStepRaw {k : ℕ} {r : List ℕ} (hk : k + 1 ≤ r.length)
    (hpos : ∀ x ∈ r.take (k + 1), 1 ≤ x) : (hhStepRaw k r).sum + (k + 1) = r.sum := by
  have hmap : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → (L.map (· - 1)).sum + L.length = L.sum := fun L ↦ by
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro h
      have := h a List.mem_cons_self
      have := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  dsimp only [hhStepRaw]
  rw [List.sum_append]
  have := hmap (r.take (k + 1)) hpos
  have : (r.take (k + 1)).length = k + 1 := by rw [List.length_take, Nat.min_eq_left hk]
  have : (r.take (k + 1)).sum + (r.drop (k + 1)).sum = r.sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

private lemma getElem_pos_of_take_pos {L : List ℕ} {m : ℕ} (hm : m ≤ L.length)
    (hpos : ∀ a ∈ L.take m, 1 ≤ a) (s : ℕ) (hs : s < m) : 1 ≤ L[s]'(by omega) := by
  have h1 : (L.take m)[s]'(by rw [List.length_take, Nat.min_eq_left hm]; exact hs) =
      L[s]'(by omega) := List.getElem_take
  exact hpos _ (h1 ▸ List.getElem_mem _)

private lemma card_compl_singleton_add_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
  have hsub : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - Fintype.card ({v} : Set V) :=
    Fintype.card_subtype_compl (· ∈ ({v} : Set V))
  have hsing : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

private lemma degree_induce_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (u : ({v}ᶜ : Set V)) :
    (G.induce ({v}ᶜ : Set V)).degree u = G.degree u.1 - if G.Adj v u.1 then 1 else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, Finset.card_bij
    (fun (w : ({v}ᶜ : Set V)) _ ↦ w.1)
    (fun w hw ↦ Finset.mem_erase.mpr ⟨w.2, (G.mem_neighborFinset u.1 w.1).mpr
      (((G.induce ({v}ᶜ : Set V)).mem_neighborFinset u w).mp hw)⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, ((G.induce ({v}ᶜ : Set V)).mem_neighborFinset
      u _).mpr ((G.mem_neighborFinset u.1 w).mp (Finset.mem_erase.mp hw).2), rfl⟩]
  by_cases hadj : G.Adj v u.1
  · simp [hadj, Finset.card_erase_of_mem ((G.mem_neighborFinset u.1 v).mpr hadj.symm)]
  · simp [hadj, Finset.erase_eq_of_notMem fun h ↦ hadj ((G.mem_neighborFinset u.1 v).mp h).symm]

private lemma sortDegreesDesc_eq_cons_of_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv : G.degree v = G.maxDegree) :
    sortDegreesDesc (fun w ↦ G.degree w) =
      G.degree v :: sortDegreesDesc (fun u : ({v}ᶜ : Set V) ↦ G.degree u.1) := by
  let d0 : ({v}ᶜ : Set V) → ℕ := fun u ↦ G.degree u.1
  have h2 : ((sortDegreesDesc d0 : List ℕ) : Multiset ℕ) = Finset.univ.val.map d0 := by
    rw [sortDegreesDesc_def]
    exact Multiset.sort_eq _ _
  have hperm : sortDegreesDesc (fun w ↦ G.degree w) ~ G.degree v :: sortDegreesDesc d0 := by
    rw [← Multiset.coe_eq_coe,
      show ((sortDegreesDesc (fun w ↦ G.degree w) : List ℕ) : Multiset ℕ) =
        Finset.univ.val.map fun w ↦ G.degree w from by
          rw [sortDegreesDesc_def]; exact Multiset.sort_eq _ _,
      ← Multiset.cons_coe, h2, show (Finset.univ : Finset V) = insert v
        ((Finset.univ : Finset ({v}ᶜ : Set V)).map ⟨Subtype.val, Subtype.val_injective⟩) from by
        ext w
        by_cases hw : w = v
        · simp [hw]
        · exact iff_of_true (Finset.mem_univ _)
            (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩)),
      Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.map_val,
      Multiset.map_map]
    rfl
  refine hperm.eq_of_pairwise' (pairwise_ge_sortDegreesDesc _) (List.pairwise_cons.mpr
    ⟨fun x hx ↦ ?_, pairwise_ge_sortDegreesDesc _⟩)
  obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp (h2 ▸ Multiset.mem_coe.mpr hx)
  exact hv ▸ G.degree_le_maxDegree u.1

private lemma swap_decrement_subset_bound {r : List ℕ} (hr_pw : r.Pairwise (· ≥ ·))
    {k m : ℕ} (hk_le : k + 1 ≤ r.length) {N T : Finset (Fin r.length)}
    (hN_card : #N = k + 1) (hT_card : #T = m) :
    ∃ T' : Finset (Fin r.length), #T' = m ∧ ∑ j ∈ T, r[j.1] ≤ ∑ j ∈ T', r[j.1] ∧
      #(T' ∩ N) ≤ #(T ∩ (Finset.univ.filter fun i : Fin r.length ↦ i.1 < k + 1)) := by
  let A : Finset (Fin r.length) := Finset.univ.filter fun i ↦ i.1 < k + 1
  -- Step 1: Identify an equal-sized exchange `X0 ⊆ T ∩ (N \ A)` and `Y0 ⊆ (A \ N) \ T`.
  have hA_card : #A = k + 1 := by
    rw [show A = (Finset.univ : Finset (Fin (k + 1))).map (Fin.castLEEmb hk_le) from by
        ext ⟨t, ht⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h ↦ ⟨⟨t, h⟩, rfl⟩, fun ⟨⟨_, h⟩, he⟩ ↦ by cases he; exact h⟩,
      Finset.card_map, Finset.card_fin]
  let X : Finset (Fin r.length) := T ∩ (N \ A)
  let Y : Finset (Fin r.length) := (A \ N) \ T
  obtain ⟨X0, hX0_sub, hX0_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left #X #Y)
  obtain ⟨Y0, hY0_sub, hY0_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right #X #Y)
  have hX0_T : X0 ⊆ T := hX0_sub.trans Finset.inter_subset_left
  have hY0_disj : Disjoint (T \ X0) Y0 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
    (Finset.mem_sdiff.mp (hY0_sub hj2)).2 (Finset.mem_sdiff.mp hj1).1
  refine ⟨(T \ X0) ∪ Y0, ?_, ?_, ?_⟩
  · -- Step 2: Preserve cardinality `#T' = m`.
    rw [Finset.card_union_of_disjoint hY0_disj, Finset.card_sdiff_of_subset hX0_T, hX0_card,
      hY0_card, hT_card]
    have := Finset.card_le_card hX0_T
    omega
  · -- Step 3: Swapping elements out of `Aᶜ` into `A` cannot decrease the sum along antitone `r`.
    rw [Finset.sum_union hY0_disj, show ∑ j ∈ T, r[j.1] = ∑ j ∈ T \ X0, r[j.1] + ∑ j ∈ X0, r[j.1]
      from by rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hX0_T]]
    obtain ⟨f⟩ := Fintype.card_eq.mp (by
      simpa [Fintype.card_coe] using hX0_card.trans hY0_card.symm :
        Fintype.card X0 = Fintype.card Y0)
    have hXY : ∑ j ∈ X0, r[j.1] ≤ ∑ j ∈ Y0, r[j.1] := by
      rw [← Finset.sum_coe_sort X0, ← Finset.sum_coe_sort Y0,
        ← Equiv.sum_comp f fun j : Y0 ↦ r[j.1.1]]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hjX := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hX0_sub j.2)).2).2
      have hfjY := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hY0_sub (f j).2)).1).1
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hjX hfjY
      exact antitone_getElem_of_pairwise_ge hr_pw (by omega) j.1.2
    omega
  · -- Step 4: Bound `#(T' ∩ N) ≤ #(T ∩ A)` via `#(A \ N) = #(N \ A)`.
    change #(((T \ X0) ∪ Y0) ∩ N) ≤ #(T ∩ A)
    have hAN_eq : #(A \ N) = #(N \ A) := by
      have h1 := Finset.card_sdiff_add_card_inter A N
      have h2 := Finset.card_sdiff_add_card_inter N A
      rw [Finset.inter_comm] at h2
      omega
    have hY0_N : Disjoint Y0 N := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hY0_sub hj1)).1).2 hj2
    have hX0_N : X0 ⊆ T ∩ N := fun j hj ↦
      Finset.mem_inter.mpr ⟨hX0_T hj, (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hX0_sub hj)).2).1⟩
    have hT'N_card : #(((T \ X0) ∪ Y0) ∩ N) = #(T ∩ N) - min #X #Y := by
      rw [show ((T \ X0) ∪ Y0) ∩ N = (T ∩ N) \ X0 from by
          ext j
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨h1, hjN⟩ ↦ h1.elim (fun ⟨hjT, hjX⟩ ↦ ⟨⟨hjT, hjN⟩, hjX⟩)
            (fun hjY ↦ absurd hjN (Finset.disjoint_left.mp hY0_N hjY)),
            fun ⟨⟨hjT, hjN⟩, hjX⟩ ↦ ⟨Or.inl ⟨hjT, hjX⟩, hjN⟩⟩,
        Finset.card_sdiff_of_subset hX0_N, hX0_card]
    have hsplit : ∀ U V W : Finset (Fin r.length), Disjoint U V → U ∪ V = W → #W = #U + #V :=
      fun U V W hd he ↦ by rw [← he, Finset.card_union_of_disjoint hd]
    have h2 := hsplit (T ∩ (A ∩ N)) X (T ∩ N) (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1)
      (by ext; simp only [X, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto)
    have h3 := hsplit (T ∩ (A ∩ N)) (T ∩ (A \ N)) (T ∩ A) (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2)
      (by ext; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto)
    have h4 := hsplit (T ∩ (A \ N)) Y (A \ N) (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)
      (by ext; simp only [Y, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto)
    have hX_le : #X ≤ #(N \ A) := Finset.card_le_card Finset.inter_subset_right
    omega

/-- Deleting a maximum-degree vertex `v` of positive degree yields an induced subgraph
`G.induce {v}ᶜ` whose descending degree sequence majorizes
`hhStepList (sortDegreesDesc G.degree)`. -/
theorem majorizesDesc_hhStepList_induce_compl_of_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = G.maxDegree)
    (hpos : 1 ≤ G.degree v) :
    MajorizesDesc (hhStepList (sortDegreesDesc fun w ↦ G.degree w))
      (sortDegreesDesc fun u : ({v}ᶜ : Set V) ↦ (G.induce ({v}ᶜ : Set V)).degree u) := by
  classical
  -- Step 1: Express `sortDegreesDesc G.degree` as `(k + 1) :: r` and match lengths and sums.
  obtain ⟨k, hk_eq⟩ : ∃ k, G.degree v = k + 1 := ⟨G.degree v - 1, by omega⟩
  let d0 : ({v}ᶜ : Set V) → ℕ := fun u ↦ G.degree u.1
  let d' : ({v}ᶜ : Set V) → ℕ := fun u ↦ (G.induce ({v}ᶜ : Set V)).degree u
  have hcons : sortDegreesDesc (fun w ↦ G.degree w) = (k + 1) :: sortDegreesDesc d0 := by
    simpa only [hk_eq] using sortDegreesDesc_eq_cons_of_maxDegree G v hv
  have hsort_self : sortDesc (sortDegreesDesc fun w ↦ G.degree w) =
      (k + 1) :: sortDegreesDesc d0 :=
    (sortDesc_eq_self_of_pairwise (pairwise_ge_sortDegreesDesc _)).trans hcons
  have hlen_d0 : (sortDegreesDesc d0).length = Fintype.card ({v}ᶜ : Set V) :=
    length_sortDegreesDesc _
  have hcard_compl := card_compl_singleton_add_one v
  have hk_le : k + 1 ≤ (sortDegreesDesc d0).length := by have := G.degree_lt_card_verts v; omega
  rw [hhStepList_of_head_succ_raw hsort_self, majorizesDesc_sortDesc_left]
  set r := sortDegreesDesc d0
  set u := hhStepRaw k r
  have hu_len : u.length = r.length := length_hhStepRaw k r
  obtain ⟨_, hr_pos, _⟩ := (isHHValidList_iff_of_head_succ hsort_self).mp
    (isGraphical_degree G).isHHValidList_sortDegreesDesc
  have hnbr_card : #(Finset.univ.filter fun w : ({v}ᶜ : Set V) ↦ G.Adj v w.1) = k + 1 := by
    rw [← hk_eq, ← card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun (w : ({v}ᶜ : Set V)) _ ↦ w.1)
      (fun w hw ↦ (G.mem_neighborFinset v w.1).mpr (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ⟨⟨w, ((G.mem_neighborFinset v w).mp hw).ne'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset v w).mp hw⟩, rfl⟩
  have hd0_pos_of_adj : ∀ {w : ({v}ᶜ : Set V)}, G.Adj v w.1 → 0 < d0 w := fun {w} hadj ↦ by
    simpa [d0, card_neighborFinset_eq_degree] using
      Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset w.1 v).mpr hadj.symm⟩
  have hd'_eq : ∀ w : ({v}ᶜ : Set V), d' w = d0 w - if G.Adj v w.1 then 1 else 0 :=
    degree_induce_compl_eq G v
  have hd'_sum : (sortDegreesDesc d').sum + (k + 1) = r.sum := by
    rw [sum_sortDegreesDesc, sum_sortDegreesDesc, ← hnbr_card, show
      #(Finset.univ.filter fun w : ({v}ᶜ : Set V) ↦ G.Adj v w.1) =
        ∑ w : ({v}ᶜ : Set V), if G.Adj v w.1 then 1 else 0 from by rw [Finset.sum_boole]; simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hd'_eq w]
    by_cases hadj : G.Adj v w.1
    · have := hd0_pos_of_adj hadj
      simp only [hadj, ↓reduceIte]
      omega
    · simp [hadj]
  have hu_sum : u.sum = (sortDegreesDesc d').sum := by
    have h1 : u.sum + (k + 1) = r.sum := sum_hhStepRaw hk_le hr_pos
    omega
  rw [majorizesDesc_def]
  refine ⟨by rw [length_sortDesc, length_sortDesc, hu_len, hlen_d0, length_sortDegreesDesc],
    by rw [sum_sortDesc, sum_sortDesc, hu_sum], fun m ↦ ?_⟩
  rw [sortDesc_eq_self_of_pairwise (pairwise_ge_sortDegreesDesc d')]
  -- Step 2: Compare `m`-element prefix sums via `swap_decrement_subset_bound`.
  by_cases hm : m ≤ r.length
  · obtain ⟨S, hScard, hSsum⟩ :=
      exists_finset_card_eq_and_sum_eq_take_sortDesc u (by omega : m ≤ u.length)
    rw [← hSsum]
    have heq_perm : r ~ List.ofFn (d0 ∘ (Fintype.equivFin ({v}ᶜ : Set V)).symm) := by
      have h1 : sortDegreesDesc (d0 ∘ (Fintype.equivFin ({v}ᶜ : Set V)).symm) = r :=
        sortDegreesDesc_comp_equiv _ _
      rw [← h1, sortDegreesDesc_eq_sortDesc_ofFn]
      exact sortDesc_perm _
    obtain ⟨e0, he0⟩ := exists_perm_getElem heq_perm
    let eqV : Fin r.length ≃ ({v}ᶜ : Set V) :=
      e0.trans ((finCongr List.length_ofFn).trans (Fintype.equivFin ({v}ᶜ : Set V)).symm)
    have hr_eq_d0 : ∀ i : Fin r.length, d0 (eqV i) = r[i.1] := fun i ↦ by
      have h := he0 i
      rw [Fin.getElem_fin, List.getElem_ofFn] at h
      exact h
    let N : Finset (Fin r.length) := Finset.univ.filter fun i ↦ G.Adj v (eqV i).1
    have hN_card : #N = k + 1 := by
      rw [← hnbr_card]
      exact Finset.card_bij (fun i _ ↦ eqV i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ eqV.injective h) fun w hw ↦ ⟨eqV.symm w, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, by simp⟩
    let T : Finset (Fin r.length) := S.map (finCongr hu_len).toEmbedding
    have hS_eq : ∑ i ∈ S, u[i] =
        ∑ j ∈ T, r[j.1] - #(T ∩ (Finset.univ.filter fun i : Fin r.length ↦ i.1 < k + 1)) := by
      rw [show ∑ i ∈ S, u[i] = ∑ j ∈ T, (r[j.1] - if j.1 < k + 1 then 1 else 0) from by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hg := getElem_hhStepRaw hk_le i.1 (by omega)
          change u[i.1] = r[i.1]'(by omega) - if i.1 < k + 1 then 1 else 0
          rw [hg]
          split_ifs <;> omega,
        Finset.sum_tsub_distrib T fun j _ ↦ by
          split_ifs with hlt <;> [exact getElem_pos_of_take_pos hk_le hr_pos j.1 hlt; omega],
        Finset.sum_boole]
      simp only [Nat.cast_id]
      congr 2
      ext j
      simp
    obtain ⟨T', hT'_card, hsum_r_le, hT'N_le⟩ := swap_decrement_subset_bound (r := r)
      (pairwise_ge_sortDegreesDesc d0) hk_le (T := T) hN_card (by rw [Finset.card_map, hScard])
    have hT'_d' : ∑ j ∈ T', d' (eqV j) = ∑ j ∈ T', r[j.1] - #(T' ∩ N) := by
      rw [show ∑ j ∈ T', d' (eqV j) = ∑ j ∈ T', (r[j.1] - if G.Adj v (eqV j).1 then 1 else 0)
          from Finset.sum_congr rfl fun j _ ↦ by rw [hd'_eq (eqV j), hr_eq_d0 j],
        Finset.sum_tsub_distrib T' fun j _ ↦ by
          split_ifs with hadj <;> [exact hr_eq_d0 j ▸ hd0_pos_of_adj hadj; omega],
        Finset.sum_boole]
      simp only [Nat.cast_id]
      congr 2
      ext j
      simp [N]
    refine (by omega : ∑ i ∈ S, u[i] ≤ ∑ j ∈ T', d' (eqV j)).trans ?_
    let eqD : Fin r.length ≃ Fin (List.ofFn (d' ∘ eqV)).length := finCongr (by simp)
    rw [← sortDegreesDesc_comp_equiv eqV d', sortDegreesDesc_eq_sortDesc_ofFn,
      show ∑ j ∈ T', d' (eqV j) = ∑ k ∈ T'.map eqD.toEmbedding, (List.ofFn (d' ∘ eqV))[k] from by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [eqD]]
    exact sum_getElem_le_take_sortDesc_sum _ (by rw [Finset.card_map, hT'_card])
  · rw [List.take_of_length_le (by rw [length_sortDesc, hu_len]; omega),
      List.take_of_length_le (by rw [length_sortDegreesDesc, ← hlen_d0]; omega),
      sum_sortDesc, hu_sum]

/-- Deleting a maximum-degree vertex of positive degree does not decrease the residue. -/
theorem residue_le_residue_induce_compl_of_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = G.maxDegree)
    (hpos : 1 ≤ G.degree v) : G.residue ≤ (G.induce ({v}ᶜ : Set V)).residue := by
  classical
  rw [G.residue_eq_seqResidue_degree, (G.induce ({v}ᶜ : Set V)).residue_eq_seqResidue_degree,
    seqResidue_def, seqResidue_def]
  obtain ⟨k, hk⟩ : ∃ k, G.degree v = k + 1 := ⟨G.degree v - 1, by omega⟩
  rw [hhResidueList_eq_hhStepList (by
    rw [sortDesc_eq_self_of_pairwise (pairwise_ge_sortDegreesDesc _)]
    simpa only [hk] using sortDegreesDesc_eq_cons_of_maxDegree G v hv)]
  exact hhResidueList_le_of_majorizes
    (majorizesDesc_hhStepList_induce_compl_of_maxDegree G hv hpos)
    (isGraphical_degree (G.induce ({v}ᶜ : Set V))).isHHValidList_sortDegreesDesc

/-- **Favaron–Mahéo–Saclé Theorem 3.3**: for every finite simple graph `G`,
`G.residue ≤ G.indepNum`. -/
theorem residue_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.residue ≤ G.indepNum := by
  suffices h : ∀ n (W : Type _) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.residue ≤ H.indepNum from h (Fintype.card V) V G rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro W _ H hW
  by_cases hempty : IsEmpty W
  · rw [H.residue_of_isEmpty]
    exact Nat.zero_le _
  · have : Nonempty W := not_isEmpty_iff.mp hempty
    classical
    by_cases hmax : H.maxDegree = 0
    · have hbot := H.maxDegree_eq_zero_iff.mp hmax
      subst hbot
      rw [residue_bot, indepNum_bot, Nat.card_eq_fintype_card]
    · obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
      let H' := H.induce ({v}ᶜ : Set W)
      have hcard' : Fintype.card ({v}ᶜ : Set W) < n := by
        have := card_compl_singleton_add_one v
        omega
      obtain ⟨I, hI⟩ := H'.exists_isNIndepSet_indepNum
      let J : Finset W := I.map ⟨Subtype.val, Subtype.val_injective⟩
      have hJ_ind : H.IsIndepSet (J : Set W) := fun x hx y hy hxy ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        exact hI.1 ha hb fun h ↦ hxy (congrArg Subtype.val h)
      exact (residue_le_residue_induce_compl_of_maxDegree H hv.symm (by omega)).trans
        ((ih _ hcard' _ H' rfl).trans (by simpa [J, hI.2] using hJ_ind.card_le_indepNum))

/-- For every finite simple graph `G`, `G.residue ≤ G.annihilationNum`. -/
theorem residue_le_annihilationNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.residue ≤ G.annihilationNum :=
  (residue_le_indepNum G).trans G.indepNum_le_annihilationNum

end VertexDeletion

/-! ### 3. Finite Benchmark Evaluations and Strict-Inequality Witnesses -/

section Benchmarks

/-- Benchmark on `K_2`: `(⊤ : SimpleGraph (Fin 2)).residue = 1`. -/
theorem residue_top_fin_two : (⊤ : SimpleGraph (Fin 2)).residue = 1 := residue_top_of_nonempty

/-- Benchmark on `K_4`: `(⊤ : SimpleGraph (Fin 4)).residue = 1`. -/
theorem residue_top_fin_four : (⊤ : SimpleGraph (Fin 4)).residue = 1 := residue_top_of_nonempty

/-- Benchmark on `P_4`: `(pathGraph 4).residue = 2`. -/
theorem residue_pathGraph_four : (pathGraph 4).residue = 2 := by
  rw [(pathGraph 4).residue_eq_seqResidue_degree, seqResidue_def, sortDegreesDesc_eq_sortDesc_ofFn,
    (by decide : List.ofFn (fun v ↦ (pathGraph 4).degree v) = [1, 2, 2, 1]),
    hhResidueList_eq_of_perm ((sortDesc_perm _).trans (by decide : [1, 2, 2, 1] ~ [2, 2, 1, 1]))]
  exact hhResidueList_fin4_path_witness.2

private lemma hhStepList_of_perm_pair {L M S : List ℕ} (hpw : M.Pairwise (· ≥ ·))
    (hperm : L ~ M) {k : ℕ} {r : List ℕ} (hM : M = (k + 1) :: r)
    (hs_pw : S.Pairwise (· ≥ ·)) (hstep : hhStepRaw k r ~ S) : hhStepList L = S := by
  rw [hhStepList_of_head_succ_raw ((sortDesc_eq_of_perm hperm).trans
    ((sortDesc_eq_self_of_pairwise hpw).trans hM)), sortDesc_eq_of_perm hstep,
    sortDesc_eq_self_of_pairwise hs_pw]

/-- Benchmark on `C_4`: `(cycleGraph 4).residue = 2`. -/
theorem residue_cycleGraph_four : (cycleGraph 4).residue = 2 := by
  rw [(cycleGraph 4).residue_eq_seqResidue_degree, seqResidue_def, sortDegreesDesc_eq_sortDesc_ofFn,
    (by decide : List.ofFn (fun v ↦ (cycleGraph 4).degree v) = [2, 2, 2, 2]),
    sortDesc_const (c := 2) (by decide),
    hhResidueList_eq_hhStepList (sortDesc_eq_self_of_pairwise (by decide)),
    hhStepList_of_perm_pair (by decide) .rfl rfl (by decide)
      (by decide : hhStepRaw 1 [2, 2, 2] ~ [2, 1, 1]),
    hhResidueList_eq_hhStepList (sortDesc_eq_self_of_pairwise (by decide)),
    hhStepList_of_perm_pair (by decide) .rfl rfl (by decide)
      (by decide : hhStepRaw 1 [1, 1] ~ [0, 0])]
  exact hhResidueList_replicate_zero 2

/-- Benchmark on `C_5`: `(cycleGraph 5).residue = 2`. -/
theorem residue_cycleGraph_five : (cycleGraph 5).residue = 2 := by
  rw [(cycleGraph 5).residue_eq_seqResidue_degree, seqResidue_def, sortDegreesDesc_eq_sortDesc_ofFn,
    (by decide : List.ofFn (fun v ↦ (cycleGraph 5).degree v) = [2, 2, 2, 2, 2]),
    sortDesc_const (c := 2) (by decide),
    hhResidueList_eq_hhStepList (sortDesc_eq_self_of_pairwise (by decide)),
    hhStepList_of_perm_pair (by decide) .rfl rfl (by decide)
      (by decide : hhStepRaw 1 [2, 2, 2, 2] ~ [2, 2, 1, 1])]
  exact hhResidueList_fin4_path_witness.2

/-- Benchmark on `K_{2,3}`: `(completeBipartiteGraph (Fin 2) (Fin 3)).residue = 2`. -/
theorem residue_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).residue = 2 := by
  classical
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  let e : Fin 5 ≃ Fin 2 ⊕ Fin 3 := (finSumFinEquiv (m := 2) (n := 3)).symm
  rw [G.residue_eq_seqResidue_degree, ← seqResidue_comp_equiv e fun v ↦ G.degree v,
    seqResidue_def, sortDegreesDesc_eq_sortDesc_ofFn]
  have hL : ∀ a, G.degree (.inl a) = 3 := fun a ↦ by
    rw [← card_neighborFinset_eq_degree, show G.neighborFinset (.inl a) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ from by ext x; cases x <;> simp [G]]
    simp
  have hR : ∀ b, G.degree (.inr b) = 2 := fun b ↦ by
    rw [← card_neighborFinset_eq_degree, show G.neighborFinset (.inr b) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ from by ext x; cases x <;> simp [G]]
    simp
  have hof : List.ofFn ((fun v ↦ G.degree v) ∘ e) = [3, 3, 2, 2, 2] := by
    have he0 : e 0 = .inl 0 := (Equiv.symm_apply_eq _).mpr rfl
    have he1 : e 1 = .inl 1 := (Equiv.symm_apply_eq _).mpr rfl
    have he2 : e 2 = .inr 0 := (Equiv.symm_apply_eq _).mpr rfl
    have he3 : e 3 = .inr 1 := (Equiv.symm_apply_eq _).mpr rfl
    have he4 : e 4 = .inr 2 := (Equiv.symm_apply_eq _).mpr rfl
    have hdeg : ∀ {x y : Fin 2 ⊕ Fin 3}, x = y → G.degree x = G.degree y := by
      rintro x y rfl; rfl
    simp only [List.ofFn_succ, Function.comp_apply, List.ofFn_zero, Fin.isValue,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, List.cons.injEq, and_true]
    exact ⟨(hdeg he0).trans (hL 0), (hdeg he1).trans (hL 1), (hdeg he2).trans (hR 0),
      (hdeg he3).trans (hR 1), (hdeg he4).trans (hR 2)⟩
  rw [hof, sortDesc_eq_self_of_pairwise (by decide),
    hhResidueList_eq_hhStepList (sortDesc_eq_self_of_pairwise (by decide)),
    hhStepList_of_perm_pair (by decide) .rfl rfl (by decide)
      (by decide : hhStepRaw 2 [3, 2, 2, 2] ~ [2, 2, 1, 1])]
  exact hhResidueList_fin4_path_witness.2

/-- Independence number of `K_{2,3}`: `(completeBipartiteGraph (Fin 2) (Fin 3)).indepNum = 3`. -/
theorem indepNum_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).indepNum = 3 := by
  rw [indepNum_completeBipartiteGraph]
  simp

/-- Strict-inequality witness on `K_{2,3}`: `residue = 2 < 3 = indepNum`, showing Favaron's bound
`residue_le_indepNum` can be strict. -/
theorem residue_lt_indepNum_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).residue <
      (completeBipartiteGraph (Fin 2) (Fin 3)).indepNum := by
  rw [residue_completeBipartiteGraph_two_three, indepNum_completeBipartiteGraph_two_three]
  decide

end Benchmarks

end PaperLib.SimpleGraph
