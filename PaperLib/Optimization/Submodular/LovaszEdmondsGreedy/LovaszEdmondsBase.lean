/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import PaperLib.Optimization.Combinatorial.LovaszExtension

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Lovász Extension, Edmonds' Base Polytope, and Fujishige's Support Characterization

This module develops a real-valued theory of submodular set functions on finite ground sets built
on the canonical `lovaszExtension` carrier from
`PaperLib.Optimization.Combinatorial.LovaszExtension`, covering Choquet superlevel
representations, Edmonds' base polytope and greedy optimization theorem, Fujishige's
support-function characterization, Lovász's convexity equivalence, and exact continuous relaxation
of submodular minimization over the unit hypercube, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.Submodular.IsSubmodularSetFn`,
  `PaperLib.Optimization.Submodular.IsModularSetFn`, `PaperLib.Optimization.Submodular.cutFn`:
  submodular and modular real-valued set functions and directed/undirected graph cut functions.
* `PaperLib.Optimization.Submodular.superlevelPrefix`,
  `PaperLib.Optimization.Submodular.edmondsGreedyVector`,
  `PaperLib.Optimization.Submodular.basePolytope`: superlevel prefix chains, Edmonds' greedy
  vector, and Edmonds' base polytope.
* `PaperLib.Optimization.Submodular.cutFnFinThree`,
  `PaperLib.Optimization.Submodular.uniformRankFinThree`,
  `PaperLib.Optimization.Submodular.realCardSqFinTwo`: concrete non-vacuity and sharpness
  examples on `Fin 3` and `Fin 2`.

## Main results

* `PaperLib.Optimization.Submodular.isSubmodularSetFn_iff_diminishingReturns`,
  `PaperLib.Optimization.Submodular.isSubmodularSetFn_cutFn`: diminishing marginal returns
  characterization, closure operations, and submodularity of graph cut functions.
* `PaperLib.Optimization.Submodular.lovaszExtension_eq_sum_edmondsGreedyVector`,
  `PaperLib.Optimization.Submodular.lovaszExtension_eq_sum_chain`,
  `PaperLib.Optimization.Submodular.lovaszExtension_eq_choquet_sum`,
  `PaperLib.Optimization.Submodular.lovaszExtension_eq_choquet_superlevel_sum`,
  `PaperLib.Optimization.Submodular.lovaszExtension_mono_left`: Choquet superlevel
  representations and monotonicity of the Lovász extension.
* `PaperLib.Optimization.Submodular.edmondsGreedyVector_mem_basePolytope`,
  `PaperLib.Optimization.Submodular.edmondsGreedy_maximizes_basePolytope`,
  `PaperLib.Optimization.Submodular.lovaszExtension_eq_sSup_basePolytope`,
  `PaperLib.Optimization.Submodular.mem_basePolytope_iff_forall_dot_le_lovaszExtension`:
  Edmonds' greedy optimization theorem and Fujishige's support-function characterization.
* `PaperLib.Optimization.Submodular.lovaszExtension_convex_iff_submodular`,
  `PaperLib.Optimization.Submodular.lovaszExtension_subadditive_iff_submodular`:
  Lovász's convexity equivalence.
* `PaperLib.Optimization.Submodular.exists_finset_le_lovaszExtension`,
  `PaperLib.Optimization.Submodular.submodularMin_eq_lovaszCubeMin`,
  `PaperLib.Optimization.Submodular.sum_min_zero_le_submodularMin`: exact unit-hypercube
  continuous relaxation and Fujishige–Edmonds negative-part lower bound.

## References

* J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in *Combinatorial Structures
  and Their Applications* (Calgary, 1969), reprinted in *Combinatorial Optimization — Eureka, You
  Shrink!*, Springer, 2003, DOI `10.1007/3-540-36478-1_2`.
* L. Lovász, *Submodular functions and convexity*, in *Mathematical Programming: The State of the
  Art*, Springer, 1983, DOI `10.1007/978-3-642-68874-4_10`.
* S. Fujishige, *Submodular Functions and Optimization*, 2nd edition, Annals of Discrete Mathematics
  58, Elsevier, Amsterdam, 2005, DOI `10.1016/s0167-5060(05)x8001-3`.
* G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, John Wiley & Sons,
  1988, DOI `10.1002/9781118627372`.

## Tags

submodular function, Lovász extension, Choquet integral, Edmonds base polytope, Fujishige duality
-/

public section

namespace PaperLib.Optimization.Submodular

open scoped BigOperators

/-! ### Submodular and modular set functions -/

section SubmodularSetFn

variable {α : Type*}

/-- A real-valued set function `f : Finset α → ℝ` is **submodular** if for all finite subsets
`S, T : Finset α`, `f (S ∪ T) + f (S ∩ T) ≤ f S + f T`. -/
def IsSubmodularSetFn [DecidableEq α] (f : Finset α → ℝ) : Prop :=
  ∀ S T : Finset α, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

/-- Definitional equality for `IsSubmodularSetFn`. -/
theorem isSubmodularSetFn_def [DecidableEq α] (f : Finset α → ℝ) :
    IsSubmodularSetFn f = (∀ S T : Finset α, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) := by
  rfl

/-- Logical characterization of `IsSubmodularSetFn`. -/
theorem isSubmodularSetFn_iff [DecidableEq α] {f : Finset α → ℝ} :
    IsSubmodularSetFn f ↔ ∀ S T : Finset α, f (S ∪ T) + f (S ∩ T) ≤ f S + f T := by
  rfl

/-- Applying submodularity to a pair of finite subsets `S, T`. -/
theorem IsSubmodularSetFn.apply [DecidableEq α] {f : Finset α → ℝ} (hf : IsSubmodularSetFn f)
    (S T : Finset α) : f (S ∪ T) + f (S ∩ T) ≤ f S + f T :=
  hf S T

/-- **Diminishing marginal returns characterization**: a real-valued set function is submodular
if and only if the marginal return `f (insert e S) - f S` is antitone with respect to subset
inclusion `S ⊆ T` for every `e ∉ T`. -/
theorem isSubmodularSetFn_iff_diminishingReturns [DecidableEq α] (f : Finset α → ℝ) :
    IsSubmodularSetFn f ↔
      ∀ ⦃S T : Finset α⦄, S ⊆ T → ∀ ⦃e : α⦄, e ∉ T →
        f (insert e T) - f T ≤ f (insert e S) - f S := by
  refine ⟨fun hf S T hST e he ↦ ?_, fun h A B ↦ ?_⟩
  · have hsub := hf (insert e S) T
    rw [Finset.insert_union, Finset.union_eq_right.mpr hST, Finset.insert_inter_of_notMem he,
      Finset.inter_eq_left.mpr hST] at hsub
    linarith
  · have haux : ∀ D : Finset α, Disjoint A D →
        f (A ∪ D) - f A ≤ f ((A ∩ B) ∪ D) - f (A ∩ B) := fun D ↦ by
      induction D using Finset.induction_on with
      | empty => simp
      | @insert e D' heD ih =>
        intro hdisj
        rw [Finset.disjoint_insert_right] at hdisj
        have hsub : (A ∩ B) ∪ D' ⊆ A ∪ D' :=
          Finset.union_subset_union Finset.inter_subset_left (Finset.Subset.refl D')
        have heAD : e ∉ A ∪ D' := by simp [hdisj.1, heD]
        have hstep := h hsub heAD
        have hprev := ih hdisj.2
        rw [Finset.union_insert, Finset.union_insert]
        linarith
    have hBA := haux (B \ A) Finset.disjoint_sdiff
    have hB : (A ∩ B) ∪ (B \ A) = B := by ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [Finset.union_sdiff_self_eq_union, hB] at hBA
    linarith

/-- Diminishing marginal returns for a submodular set function. -/
theorem IsSubmodularSetFn.diminishingReturns [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodularSetFn f) {S T : Finset α} (hST : S ⊆ T) {e : α} (he : e ∉ T) :
    f (insert e T) - f T ≤ f (insert e S) - f S :=
  (isSubmodularSetFn_iff_diminishingReturns f).mp hf hST he

/-- Every constant set function is submodular. -/
theorem isSubmodularSetFn_const [DecidableEq α] (c : ℝ) :
    IsSubmodularSetFn (fun _ : Finset α ↦ c) := fun _ _ ↦ le_rfl

/-- Pointwise addition of submodular set functions is submodular. -/
theorem IsSubmodularSetFn.add [DecidableEq α] {f g : Finset α → ℝ}
    (hf : IsSubmodularSetFn f) (hg : IsSubmodularSetFn g) :
    IsSubmodularSetFn (fun S ↦ f S + g S) := fun S T ↦ by
  linarith [hf S T, hg S T]

/-- Adding a constant preserves submodularity. -/
theorem IsSubmodularSetFn.add_const [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodularSetFn f) (c : ℝ) :
    IsSubmodularSetFn (fun S ↦ f S + c) :=
  hf.add (isSubmodularSetFn_const c)

/-- Nonnegative scalar multiplication preserves submodularity. -/
theorem IsSubmodularSetFn.smul [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodularSetFn f) {c : ℝ} (hc : 0 ≤ c) :
    IsSubmodularSetFn (fun S ↦ c * f S) := fun S T ↦ by
  have h := mul_le_mul_of_nonneg_left (hf S T) hc
  linarith

/-- A real-valued set function `f : Finset α → ℝ` is **modular** if for all finite subsets
`S, T : Finset α`, `f (S ∪ T) + f (S ∩ T) = f S + f T`. -/
def IsModularSetFn [DecidableEq α] (f : Finset α → ℝ) : Prop :=
  ∀ S T : Finset α, f (S ∪ T) + f (S ∩ T) = f S + f T

/-- Definitional equality for `IsModularSetFn`. -/
theorem isModularSetFn_def [DecidableEq α] (f : Finset α → ℝ) :
    IsModularSetFn f = (∀ S T : Finset α, f (S ∪ T) + f (S ∩ T) = f S + f T) := by
  rfl

/-- Logical characterization of `IsModularSetFn`. -/
theorem isModularSetFn_iff [DecidableEq α] {f : Finset α → ℝ} :
    IsModularSetFn f ↔ ∀ S T : Finset α, f (S ∪ T) + f (S ∩ T) = f S + f T := by
  rfl

/-- Every modular set function is submodular. -/
theorem IsModularSetFn.isSubmodularSetFn [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsModularSetFn f) : IsSubmodularSetFn f := fun S T ↦ (hf S T).le

/-- A set function is modular if and only if both `f` and `-f` are submodular. -/
theorem isModularSetFn_iff_submodular_and_neg [DecidableEq α] (f : Finset α → ℝ) :
    IsModularSetFn f ↔ IsSubmodularSetFn f ∧ IsSubmodularSetFn (fun S ↦ -f S) := by
  refine ⟨fun hf ↦ ⟨hf.isSubmodularSetFn, fun S T ↦ by linarith [hf S T]⟩, ?_⟩
  rintro ⟨h1, h2⟩ S T
  linarith [h1 S T, h2 S T]

/-- Every additive set function `S ↦ ∑ e ∈ S, a e` is modular. -/
theorem isModularSetFn_sum [DecidableEq α] (a : α → ℝ) :
    IsModularSetFn (fun S : Finset α ↦ ∑ e ∈ S, a e) := fun _ _ ↦
  Finset.sum_union_inter

/-- Every additive set function `S ↦ ∑ e ∈ S, a e` is submodular. -/
theorem isSubmodularSetFn_sum [DecidableEq α] (a : α → ℝ) :
    IsSubmodularSetFn (fun S : Finset α ↦ ∑ e ∈ S, a e) :=
  (isModularSetFn_sum a).isSubmodularSetFn

/-- Complementation `S ↦ f (Finset.univ \ S)` preserves submodularity on finite ground sets. -/
theorem IsSubmodularSetFn.compl [Fintype α] [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodularSetFn f) :
    IsSubmodularSetFn (fun S : Finset α ↦ f (Finset.univ \ S)) := fun S T ↦ by
  dsimp only
  have h1 : Finset.univ \ (S ∪ T) = (Finset.univ \ S) ∩ (Finset.univ \ T) := by
    ext e; simp [not_or]
  have h2 : Finset.univ \ (S ∩ T) = (Finset.univ \ S) ∪ (Finset.univ \ T) := by
    ext e; by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;> simp [hS, hT]
  rw [h1, h2, add_comm]
  exact hf (Finset.univ \ S) (Finset.univ \ T)

/-- Restricting a submodular set function to subsets of a fixed set `U` (`S ↦ f (S ∩ U)`)
preserves submodularity. -/
theorem IsSubmodularSetFn.restrict [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodularSetFn f) (U : Finset α) :
    IsSubmodularSetFn (fun S : Finset α ↦ f (S ∩ U)) := fun S T ↦ by
  dsimp only
  have h1 : (S ∪ T) ∩ U = (S ∩ U) ∪ (T ∩ U) := Finset.union_inter_distrib_right S T U
  have h2 : (S ∩ T) ∩ U = (S ∩ U) ∩ (T ∩ U) := by ext e; simp [and_left_comm, and_comm]
  rw [h1, h2]
  exact hf (S ∩ U) (T ∩ U)

/-- Pulling back a submodular set function along an injection `ι : β ↪ α` (`S ↦ f (S.map ι)`)
preserves submodularity. -/
theorem IsSubmodularSetFn.comap {β : Type*} [DecidableEq α] [DecidableEq β]
    {f : Finset α → ℝ} (hf : IsSubmodularSetFn f) (ι : β ↪ α) :
    IsSubmodularSetFn (fun S : Finset β ↦ f (S.map ι)) := fun S T ↦ by
  dsimp only
  rw [Finset.map_union, Finset.map_inter]
  exact hf (S.map ι) (T.map ι)

/-- Contracting a submodular set function by `U` (`S ↦ f (S ∪ U) - f U`) preserves
submodularity. -/
theorem IsSubmodularSetFn.contract [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodularSetFn f) (U : Finset α) :
    IsSubmodularSetFn (fun S : Finset α ↦ f (S ∪ U) - f U) := fun S T ↦ by
  dsimp only
  have h1 : (S ∪ T) ∪ U = (S ∪ U) ∪ (T ∪ U) := by
    ext e; by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;> by_cases hU : e ∈ U <;> simp [hS, hT, hU]
  have h2 : (S ∩ T) ∪ U = (S ∪ U) ∩ (T ∪ U) := Finset.inter_union_distrib_right S T U
  rw [h1, h2]
  linarith [hf (S ∪ U) (T ∪ U)]

/-- The **cut function** of a weighted directed graph `c : α → α → ℝ` on a finite vertex set `α`,
assigning to `S : Finset α` the total capacity of edges leaving `S`. -/
def cutFn [Fintype α] [DecidableEq α] (c : α → α → ℝ) (S : Finset α) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, c u v

/-- Definitional formula for `cutFn`. -/
theorem cutFn_def [Fintype α] [DecidableEq α] (c : α → α → ℝ) :
    cutFn c = fun S : Finset α ↦ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, c u v := by
  rfl

/-- Pointwise evaluation formula for `cutFn`. -/
theorem cutFn_apply [Fintype α] [DecidableEq α] (c : α → α → ℝ) (S : Finset α) :
    cutFn c S = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, c u v := by
  rfl

/-- The cut of the empty set is `0`. -/
theorem cutFn_empty [Fintype α] [DecidableEq α] (c : α → α → ℝ) :
    cutFn c ∅ = 0 := by
  simp [cutFn_apply]

/-- The cut of the full ground set is `0`. -/
theorem cutFn_univ [Fintype α] [DecidableEq α] (c : α → α → ℝ) :
    cutFn c Finset.univ = 0 := by
  simp [cutFn_apply]

private lemma cutFn_eq_sum_ite [Fintype α] [DecidableEq α] (c : α → α → ℝ) (S : Finset α) :
    cutFn c S = ∑ u : α, ∑ v : α, if u ∈ S ∧ v ∉ S then c u v else 0 := by
  rw [cutFn_apply]
  have hinner : ∀ u : α,
      (∑ v ∈ Finset.univ \ S, c u v) = ∑ v : α, if v ∉ S then c u v else 0 := fun u ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp
  simp_rw [hinner]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v _ ↦ by simp [hu]
  · intro u _ hu; simp [hu]

/-- Every graph cut function with nonnegative edge weights `c u v ≥ 0` is submodular. -/
theorem isSubmodularSetFn_cutFn [Fintype α] [DecidableEq α] {c : α → α → ℝ}
    (hc : ∀ u v : α, 0 ≤ c u v) :
    IsSubmodularSetFn (cutFn c) := fun S T ↦ by
  simp only [cutFn_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  have huv : 0 ≤ c u v := hc u v
  by_cases huS : u ∈ S <;> by_cases huT : u ∈ T <;>
    by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;>
    simp [huS, huT, hvS, hvT] <;> linarith

/-- The uniform rank-1 function `S ↦ min (S.card : ℝ) 1` is submodular on any ground set. -/
theorem isSubmodularSetFn_min_card_one [DecidableEq α] :
    IsSubmodularSetFn (fun S : Finset α ↦ min (S.card : ℝ) 1) := fun S T ↦ by
  dsimp only
  by_cases hS : S = ∅
  · subst hS; simp
  · by_cases hT : T = ∅
    · subst hT; simp
    · have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hT1 : (1 : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
      have hST1 : (1 : ℝ) ≤ ((S ∪ T).card : ℝ) := by
        have hne : (S ∪ T).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hS).mono
          Finset.subset_union_left
        exact_mod_cast Finset.one_le_card.mpr hne
      rw [min_eq_right hST1, min_eq_right hS1, min_eq_right hT1]
      linarith [min_le_right ((S ∩ T).card : ℝ) 1]

end SubmodularSetFn

/-! ### Superlevel prefix chains, Edmonds' greedy vector, and the Lovász extension -/

section PrefixAndGreedy

variable {α : Type*}

/-- The `k`-th prefix set `{σ 0, …, σ (k - 1)}` along a bijection `σ : Fin n ≃ α`. -/
def superlevelPrefix {n : ℕ} (σ : Fin n ≃ α) (k : Fin (n + 1)) : Finset α :=
  (Finset.univ.filter (fun i : Fin n ↦ i.val < k.val)).map σ.toEmbedding

/-- Definitional formula for `superlevelPrefix`. -/
theorem superlevelPrefix_def {n : ℕ} (σ : Fin n ≃ α) (k : Fin (n + 1)) :
    superlevelPrefix σ k =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < k.val)).map σ.toEmbedding := by
  rfl

/-- Membership characterization for `superlevelPrefix`. -/
@[simp]
theorem mem_superlevelPrefix_iff {n : ℕ} {σ : Fin n ≃ α} {k : Fin (n + 1)} {e : α} :
    e ∈ superlevelPrefix σ k ↔ (σ.symm e).val < k.val := by
  simp only [superlevelPrefix, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  refine ⟨?_, fun h ↦ ⟨σ.symm e, h, σ.apply_symm_apply e⟩⟩
  rintro ⟨i, hi, rfl⟩
  simpa using hi

/-- The zeroth prefix is the empty set. -/
@[simp]
theorem superlevelPrefix_zero {n : ℕ} (σ : Fin n ≃ α) :
    superlevelPrefix σ 0 = ∅ := by
  ext e
  simp

/-- The last prefix is the entire ground set. -/
@[simp]
theorem superlevelPrefix_last [Fintype α] {n : ℕ} (σ : Fin n ≃ α) :
    superlevelPrefix σ (Fin.last n) = Finset.univ := by
  ext e
  simp [(σ.symm e).isLt]

/-- Element `σ i` does not belong to the `i`-th prefix. -/
theorem notMem_superlevelPrefix_castSucc {n : ℕ} (σ : Fin n ≃ α) (i : Fin n) :
    σ i ∉ superlevelPrefix σ i.castSucc := by
  simp

/-- Step recurrence for `superlevelPrefix`. -/
theorem superlevelPrefix_succ [DecidableEq α] {n : ℕ} (σ : Fin n ≃ α) (i : Fin n) :
    superlevelPrefix σ i.succ = insert (σ i) (superlevelPrefix σ i.castSucc) := by
  ext e
  rw [mem_superlevelPrefix_iff, Finset.mem_insert, mem_superlevelPrefix_iff, Fin.val_succ,
    Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt]
  constructor
  · rintro (h | h)
    · exact Or.inl (σ.symm_apply_eq.mp (Fin.ext h))
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl (by simp)
    · exact Or.inr h

/-- Monotonicity of `superlevelPrefix σ` in the prefix index. -/
theorem superlevelPrefix_mono {n : ℕ} (σ : Fin n ≃ α) :
    Monotone (superlevelPrefix σ) := fun _ _ hkl _ he ↦
  mem_superlevelPrefix_iff.mpr ((mem_superlevelPrefix_iff.mp he).trans_le hkl)

/-- Cardinality of the `k`-th prefix equals `k.val`. -/
@[simp]
theorem card_superlevelPrefix {n : ℕ} (σ : Fin n ≃ α) (k : Fin (n + 1)) :
    (superlevelPrefix σ k).card = k.val := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    classical
    rw [superlevelPrefix_succ, Finset.card_insert_of_notMem (notMem_superlevelPrefix_castSucc σ i),
      ih, Fin.val_succ, Fin.val_castSucc]

/-- **Edmonds' greedy vector** associated to a set function `f` and an ordering `σ : Fin n ≃ α`:
at `e = σ i`, its coordinate is the marginal increment along `superlevelPrefix σ`. -/
def edmondsGreedyVector [DecidableEq α] {n : ℕ}
    (f : Finset α → ℝ) (σ : Fin n ≃ α) (e : α) : ℝ :=
  f (insert e (superlevelPrefix σ (σ.symm e).castSucc)) -
    f (superlevelPrefix σ (σ.symm e).castSucc)

/-- Definitional formula for `edmondsGreedyVector`. -/
theorem edmondsGreedyVector_def [DecidableEq α] {n : ℕ} (f : Finset α → ℝ) (σ : Fin n ≃ α) :
    edmondsGreedyVector f σ =
      fun e ↦ f (insert e (superlevelPrefix σ (σ.symm e).castSucc)) -
        f (superlevelPrefix σ (σ.symm e).castSucc) := by
  rfl

/-- Pointwise evaluation formula for `edmondsGreedyVector`. -/
theorem edmondsGreedyVector_apply [DecidableEq α] {n : ℕ}
    (f : Finset α → ℝ) (σ : Fin n ≃ α) (e : α) :
    edmondsGreedyVector f σ e =
      f (insert e (superlevelPrefix σ (σ.symm e).castSucc)) -
        f (superlevelPrefix σ (σ.symm e).castSucc) := by
  rfl

/-- Value of `edmondsGreedyVector f σ` at `σ i`. -/
theorem edmondsGreedyVector_sigma [DecidableEq α] {n : ℕ}
    (f : Finset α → ℝ) (σ : Fin n ≃ α) (i : Fin n) :
    edmondsGreedyVector f σ (σ i) =
      f (superlevelPrefix σ i.succ) - f (superlevelPrefix σ i.castSucc) := by
  simp only [edmondsGreedyVector_apply, Equiv.symm_apply_apply, ← superlevelPrefix_succ]

private lemma sum_edmondsGreedyVector_prefix_general [DecidableEq α] {n : ℕ}
    (f : Finset α → ℝ) (σ : Fin n ≃ α) (k : Fin (n + 1)) :
    ∑ e ∈ superlevelPrefix σ k, edmondsGreedyVector f σ e = f (superlevelPrefix σ k) - f ∅ := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [superlevelPrefix_succ, Finset.sum_insert (notMem_superlevelPrefix_castSucc σ i), ih,
      edmondsGreedyVector_sigma, superlevelPrefix_succ]
    ring

/-- Prefix sum of `edmondsGreedyVector f σ` telescopes to `f (superlevelPrefix σ k)` when
`f ∅ = 0`. -/
theorem sum_edmondsGreedyVector_superlevelPrefix [DecidableEq α] {n : ℕ}
    {f : Finset α → ℝ} (h0 : f ∅ = 0) (σ : Fin n ≃ α) (k : Fin (n + 1)) :
    ∑ e ∈ superlevelPrefix σ k, edmondsGreedyVector f σ e = f (superlevelPrefix σ k) := by
  rw [sum_edmondsGreedyVector_prefix_general, h0, sub_zero]

private lemma sum_edmondsGreedyVector_univ_general [Fintype α] [DecidableEq α] {n : ℕ}
    (f : Finset α → ℝ) (σ : Fin n ≃ α) :
    ∑ e : α, edmondsGreedyVector f σ e = f Finset.univ - f ∅ := by
  rw [← superlevelPrefix_last σ, sum_edmondsGreedyVector_prefix_general]

/-- Total sum of `edmondsGreedyVector f σ` equals `f Finset.univ` when `f ∅ = 0`. -/
theorem sum_edmondsGreedyVector_univ [Fintype α] [DecidableEq α] {n : ℕ}
    {f : Finset α → ℝ} (h0 : f ∅ = 0) (σ : Fin n ≃ α) :
    ∑ e : α, edmondsGreedyVector f σ e = f Finset.univ := by
  rw [sum_edmondsGreedyVector_univ_general, h0, sub_zero]

private lemma superlevelPrefix_eq_chainPrefix {n : ℕ} (σ : Fin n ≃ α) (k : Fin (n + 1)) :
    superlevelPrefix σ k = chainPrefix σ k := by
  ext e
  rw [mem_superlevelPrefix_iff, mem_chainPrefix_iff]

private lemma edmondsGreedyVector_eq_greedyVec [DecidableEq α] {n : ℕ}
    (f : Finset α → ℝ) (σ : Fin n ≃ α) (e : α) :
    edmondsGreedyVector f σ e = greedyVec f σ e := by
  rw [edmondsGreedyVector_apply, greedyVec_apply, marginalReturn_def,
    superlevelPrefix_eq_chainPrefix]

private lemma sum_mul_by_parts [Fintype α] {m : ℕ} (σ : Fin (m + 1) ≃ α) (w x : α → ℝ) :
    ∑ e : α, w e * x e =
      (∑ j : Fin m, (w (σ j.castSucc) - w (σ j.succ)) *
        ∑ e ∈ superlevelPrefix σ j.castSucc.succ, x e) +
      w (σ (Fin.last m)) * ∑ e : α, x e := by
  simpa only [superlevelPrefix_eq_chainPrefix] using sum_mul_eq_sum_sub_mul_chainPrefix σ w x

private lemma superlevelPrefix_eq_filter_of_lt [Fintype α] {m : ℕ}
    {w : α → ℝ} (σ : Fin (m + 1) ≃ α) (hwσ : Antitone (w ∘ σ)) (j : Fin m)
    (hlt : w (σ j.succ) < w (σ j.castSucc)) :
    superlevelPrefix σ j.castSucc.succ =
      Finset.univ.filter (fun e : α ↦ w (σ j.castSucc) ≤ w e) := by
  classical
  ext e
  rw [mem_superlevelPrefix_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have hle' : σ.symm e ≤ j.castSucc := Fin.le_iff_val_le_val.mpr hle
    simpa using hwσ hle'
  · by_contra hnot
    have hge' : j.succ ≤ σ.symm e :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_le hnot))
    have hle'' : w e ≤ w (σ j.succ) := by simpa using hwσ hge'
    linarith

/-- Along any antitone enumeration `σ` of `w`, `lovaszExtension f w` is the inner product of `w`
with `edmondsGreedyVector f σ`. -/
theorem lovaszExtension_eq_sum_edmondsGreedyVector [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) {w : α → ℝ} {n : ℕ} (σ : Fin n ≃ α) (hwσ : Antitone (w ∘ σ)) :
    lovaszExtension f w = ∑ e : α, w e * edmondsGreedyVector f σ e := by
  rw [lovaszExtension_eq_sum_greedyVec f hwσ]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edmondsGreedyVector_eq_greedyVec]

/-- **Chain-marginal representation**: for any antitone enumeration `σ : Fin n ≃ α` of `w`,
`lovaszExtension f w` equals the weighted sum of marginal increments along `superlevelPrefix σ`. -/
theorem lovaszExtension_eq_sum_chain [Fintype α]
    (f : Finset α → ℝ) {w : α → ℝ} {n : ℕ} (σ : Fin n ≃ α) (hwσ : Antitone (w ∘ σ)) :
    lovaszExtension f w =
      ∑ i : Fin n, w (σ i) *
        (f (superlevelPrefix σ i.succ) - f (superlevelPrefix σ i.castSucc)) := by
  classical
  rw [lovaszExtension_eq_sum_edmondsGreedyVector f σ hwσ, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edmondsGreedyVector_sigma]

/-- **Choquet sum formula along decreasing weights**: for `f ∅ = 0` and any antitone enumeration
`σ : Fin (m + 1) ≃ α` of `w`, `lovaszExtension f w` equals the Choquet sum over the chain
prefixes `superlevelPrefix σ`. -/
theorem lovaszExtension_eq_choquet_sum [Fintype α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) {w : α → ℝ} {m : ℕ} (σ : Fin (m + 1) ≃ α)
    (hwσ : Antitone (w ∘ σ)) :
    lovaszExtension f w =
      (∑ j : Fin m, (w (σ j.castSucc) - w (σ j.succ)) *
        f (superlevelPrefix σ j.castSucc.succ)) +
      w (σ (Fin.last m)) * f Finset.univ := by
  classical
  rw [lovaszExtension_eq_sum_edmondsGreedyVector f σ hwσ,
    sum_mul_by_parts σ w (edmondsGreedyVector f σ),
    sum_edmondsGreedyVector_univ h0 σ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_edmondsGreedyVector_superlevelPrefix h0 σ]

/-- **Choquet superlevel-set sum formula**: for `f ∅ = 0` and any antitone enumeration
`σ : Fin (m + 1) ≃ α` of `w`, `lovaszExtension f w` equals the Choquet sum over the explicit
superlevel sets `{e | w (σ j) ≤ w e}`. -/
theorem lovaszExtension_eq_choquet_superlevel_sum [Fintype α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) {w : α → ℝ} {m : ℕ} (σ : Fin (m + 1) ≃ α)
    (hwσ : Antitone (w ∘ σ)) :
    lovaszExtension f w =
      (∑ j : Fin m, (w (σ j.castSucc) - w (σ j.succ)) *
        f (Finset.univ.filter (fun e : α ↦ w (σ j.castSucc) ≤ w e))) +
      w (σ (Fin.last m)) * f Finset.univ := by
  rw [lovaszExtension_eq_choquet_sum h0 σ hwσ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases heq : w (σ j.castSucc) = w (σ j.succ)
  · simp [heq]
  · have hlt : w (σ j.succ) < w (σ j.castSucc) :=
      lt_of_le_of_ne (hwσ (Fin.castSucc_le_succ j)) (Ne.symm heq)
    rw [superlevelPrefix_eq_filter_of_lt σ hwσ j hlt]

/-- When `f ∅ = 0`, `lovaszExtension f` agrees with `f` on every `{0, 1}`-indicator vector. -/
theorem lovaszExtension_indicator_eq [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) (S : Finset α) :
    lovaszExtension f (fun e ↦ if e ∈ S then 1 else 0) = f S :=
  lovaszExtension_indicator_of_map_empty h0 S

/-- Linearity of `lovaszExtension` under scalar multiplication of the set function `f`. -/
@[simp]
theorem lovaszExtension_smul_left [Fintype α]
    (c : ℝ) (f : Finset α → ℝ) (w : α → ℝ) :
    lovaszExtension (fun S ↦ c * f S) w = c * lovaszExtension f w := by
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
  rw [lovaszExtension_eq_sum_chain (fun S ↦ c * f S) σ hwσ,
    lovaszExtension_eq_sum_chain f σ hwσ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Monotonicity in `f` on nonnegative weights**: if `f ∅ = g ∅` and `f S ≤ g S` for every
`S : Finset α`, then `lovaszExtension f w ≤ lovaszExtension g w` for every `w ≥ 0`. -/
theorem lovaszExtension_mono_left [Fintype α]
    {f g : Finset α → ℝ} (h0 : f ∅ = g ∅) (hfg : ∀ S : Finset α, f S ≤ g S)
    {w : α → ℝ} (hw : ∀ e : α, 0 ≤ w e) :
    lovaszExtension f w ≤ lovaszExtension g w := by
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
  generalize hn : Fintype.card α = n at σ
  cases n with
  | zero =>
    have : IsEmpty α := σ.symm.isEmpty
    have hw0 : w = 0 := funext fun e ↦ isEmptyElim e
    rw [hw0, lovaszExtension_zero, lovaszExtension_zero]
  | succ m =>
    let f₀ : Finset α → ℝ := fun S ↦ f S - f ∅
    let g₀ : Finset α → ℝ := fun S ↦ g S - g ∅
    have hf₀ : f₀ ∅ = 0 := sub_self _
    have hg₀ : g₀ ∅ = 0 := sub_self _
    have heqf : lovaszExtension f w = lovaszExtension f₀ w := by
      rw [lovaszExtension_eq_sum_chain f σ hwσ, lovaszExtension_eq_sum_chain f₀ σ hwσ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f₀]; ring
    have heqg : lovaszExtension g w = lovaszExtension g₀ w := by
      rw [lovaszExtension_eq_sum_chain g σ hwσ, lovaszExtension_eq_sum_chain g₀ σ hwσ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g₀]; ring
    rw [heqf, heqg, lovaszExtension_eq_choquet_sum hf₀ σ hwσ,
      lovaszExtension_eq_choquet_sum hg₀ σ hwσ]
    have hdiff : ∀ S : Finset α, f₀ S ≤ g₀ S := fun S ↦ by
      dsimp only [f₀, g₀]; linarith [hfg S]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hdiff Finset.univ) (hw _))
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hdiff _) ?_
    exact sub_nonneg.mpr (hwσ (Fin.castSucc_le_succ j))

end PrefixAndGreedy

/-! ### Edmonds' base polytope, greedy theorem, and Fujishige's support characterization -/

section BasePolytopeEdmondsFujishige

variable {α : Type*}

/-- The **base polytope** `B(f)` of a real-valued set function `f : Finset α → ℝ`. -/
def basePolytope [Fintype α] (f : Finset α → ℝ) : Set (α → ℝ) :=
  {x : α → ℝ | (∀ S : Finset α, ∑ e ∈ S, x e ≤ f S) ∧ ∑ e : α, x e = f Finset.univ}

/-- Definitional equality for `basePolytope`. -/
theorem basePolytope_def [Fintype α] (f : Finset α → ℝ) :
    basePolytope f =
      {x : α → ℝ | (∀ S : Finset α, ∑ e ∈ S, x e ≤ f S) ∧ ∑ e : α, x e = f Finset.univ} := by
  rfl

/-- Membership characterization for `basePolytope`. -/
theorem mem_basePolytope_iff [Fintype α] {f : Finset α → ℝ} {x : α → ℝ} :
    x ∈ basePolytope f ↔
      (∀ S : Finset α, ∑ e ∈ S, x e ≤ f S) ∧ ∑ e : α, x e = f Finset.univ := by
  rfl

private lemma basePolytope_eq_basePolyhedron [Fintype α] (f : Finset α → ℝ) :
    basePolytope f = basePolyhedron f := by
  ext x
  rw [mem_basePolytope_iff, mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]

private lemma isSubmodularSetFn_iff_tauCeti [DecidableEq α] (f : Finset α → ℝ) :
    IsSubmodularSetFn f ↔ TauCeti.IsSubmodular f := by
  rw [isSubmodularSetFn_iff, TauCeti.isSubmodular_def]

/-- For any normalized submodular function `f` (`f ∅ = 0`), every greedy vector
`edmondsGreedyVector f σ` lies in `basePolytope f`. -/
theorem edmondsGreedyVector_mem_basePolytope [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) (hf : IsSubmodularSetFn f) {n : ℕ} (σ : Fin n ≃ α) :
    edmondsGreedyVector f σ ∈ basePolytope f := by
  rw [basePolytope_eq_basePolyhedron,
    show edmondsGreedyVector f σ = greedyVec f σ from funext (edmondsGreedyVector_eq_greedyVec f σ)]
  exact greedyVec_mem_basePolyhedron h0 ((isSubmodularSetFn_iff_tauCeti f).mp hf) σ

/-- The base polytope `basePolytope f` is a convex subset of `α → ℝ`. -/
theorem convex_basePolytope [Fintype α] (f : Finset α → ℝ) :
    Convex ℝ (basePolytope f) := by
  rw [basePolytope_eq_basePolyhedron]
  exact convex_basePolyhedron f

/-- For any normalized submodular function `f`, the base polytope `basePolytope f` is nonempty. -/
theorem basePolytope_nonempty_of_submodular [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) (hf : IsSubmodularSetFn f) :
    (basePolytope f).Nonempty :=
  ⟨edmondsGreedyVector f (Fintype.equivFin α).symm,
    edmondsGreedyVector_mem_basePolytope h0 hf (Fintype.equivFin α).symm⟩

private lemma sum_mul_le_lovaszExtension_of_mem_basePolytope [Fintype α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) (w : α → ℝ) {x : α → ℝ} (hx : x ∈ basePolytope f) :
    ∑ e : α, w e * x e ≤ lovaszExtension f w :=
  sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 w
    (basePolytope_eq_basePolyhedron f ▸ hx)

/-- **Edmonds' Greedy Optimization Theorem**: for a normalized submodular function `f` and any
weight vector `w : α → ℝ`, the Lovász extension `lovaszExtension f w` is the maximum of the linear
functional `x ↦ ∑ e, w e * x e` over `basePolytope f`. -/
theorem edmondsGreedy_maximizes_basePolytope [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) (hf : IsSubmodularSetFn f) (w : α → ℝ) :
    IsGreatest {r : ℝ | ∃ x ∈ basePolytope f, r = ∑ e : α, w e * x e} (lovaszExtension f w) := by
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
  refine ⟨⟨edmondsGreedyVector f σ, edmondsGreedyVector_mem_basePolytope h0 hf σ,
    lovaszExtension_eq_sum_edmondsGreedyVector f σ hwσ⟩, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact sum_mul_le_lovaszExtension_of_mem_basePolytope h0 w hx

/-- Support-function identity: for normalized submodular `f`, `lovaszExtension f w` equals the
supremum of `∑ e, w e * x e` over `x ∈ basePolytope f`. -/
theorem lovaszExtension_eq_sSup_basePolytope [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) (hf : IsSubmodularSetFn f) (w : α → ℝ) :
    lovaszExtension f w = sSup {r : ℝ | ∃ x ∈ basePolytope f, r = ∑ e : α, w e * x e} :=
  (edmondsGreedy_maximizes_basePolytope h0 hf w).csSup_eq.symm

/-- **Fujishige's Support-Function Characterization of the Base Polytope**: for a normalized
submodular function `f`, a vector `x : α → ℝ` lies in `basePolytope f` if and only if
`∑ e, w e * x e ≤ lovaszExtension f w` for every weight vector `w : α → ℝ`. -/
theorem mem_basePolytope_iff_forall_dot_le_lovaszExtension [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) (hf : IsSubmodularSetFn f) (x : α → ℝ) :
    x ∈ basePolytope f ↔ ∀ w : α → ℝ, ∑ e : α, w e * x e ≤ lovaszExtension f w := by
  refine ⟨fun hx w ↦ (edmondsGreedy_maximizes_basePolytope h0 hf w).2 ⟨x, hx, rfl⟩, fun hdot ↦ ?_⟩
  rw [mem_basePolytope_iff]
  have hS : ∀ S : Finset α, ∑ e ∈ S, x e ≤ f S := fun S ↦ by
    let w : α → ℝ := fun e ↦ if e ∈ S then 1 else 0
    have hsum : ∑ e : α, w e * x e = ∑ e ∈ S, x e := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun e he ↦ by simp [w, he]
      · intro e _ he; simp [w, he]
    have hle := hdot w
    rw [hsum, lovaszExtension_indicator_eq h0 S] at hle
    exact hle
  refine ⟨hS, le_antisymm (hS Finset.univ) ?_⟩
  have hneg := hdot (fun _ : α ↦ (-1 : ℝ))
  have hlov : lovaszExtension f (fun _ : α ↦ (-1 : ℝ)) = -f Finset.univ := by
    have hshift := lovaszExtension_add_const f (0 : α → ℝ) (-1)
    simp only [Pi.zero_apply, zero_add, lovaszExtension_zero, h0, sub_zero] at hshift
    linarith
  have hsum_neg : (∑ e : α, (-1 : ℝ) * x e) = -∑ e : α, x e := by
    rw [← Finset.mul_sum]; ring
  linarith

end BasePolytopeEdmondsFujishige

/-! ### Lovász's convexity and subadditivity characterizations -/

section LovaszConvexity

variable {α : Type*} [Fintype α]

/-- **Subadditivity characterization**: for `f ∅ = 0`, `lovaszExtension f` is subadditive on
`α → ℝ` if and only if `f` is submodular. -/
theorem lovaszExtension_subadditive_iff_submodular [DecidableEq α] {f : Finset α → ℝ}
    (h0 : f ∅ = 0) :
    (∀ u v : α → ℝ, lovaszExtension f (u + v) ≤ lovaszExtension f u + lovaszExtension f v) ↔
      IsSubmodularSetFn f :=
  (isSubmodular_iff_lovaszExtension_subadditive h0).symm.trans
    (isSubmodularSetFn_iff_tauCeti f).symm

/-- Global convexity of `lovaszExtension f` on `α → ℝ` is equivalent to subadditivity. -/
theorem lovaszExtension_convex_iff_subadditive (f : Finset α → ℝ) :
    ConvexOn ℝ Set.univ (lovaszExtension f) ↔
      ∀ u v : α → ℝ, lovaszExtension f (u + v) ≤ lovaszExtension f u + lovaszExtension f v :=
  convexOn_lovaszExtension_iff_subadditive f

/-- **Lovász's Submodularity–Convexity Equivalence**: for `f ∅ = 0`, the Lovász extension
`lovaszExtension f` is convex on `α → ℝ` if and only if `f` is submodular. -/
theorem lovaszExtension_convex_iff_submodular [DecidableEq α] {f : Finset α → ℝ} (h0 : f ∅ = 0) :
    ConvexOn ℝ Set.univ (lovaszExtension f) ↔ IsSubmodularSetFn f :=
  (lovaszExtension_convex_iff_subadditive f).trans
    (lovaszExtension_subadditive_iff_submodular h0)

/-- For normalized submodular `f`, `lovaszExtension f` is convex on `α → ℝ`. -/
theorem IsSubmodularSetFn.convexOn_lovaszExtension [DecidableEq α] {f : Finset α → ℝ}
    (h0 : f ∅ = 0) (hf : IsSubmodularSetFn f) :
    ConvexOn ℝ Set.univ (lovaszExtension f) :=
  (lovaszExtension_convex_iff_submodular h0).mpr hf

end LovaszConvexity

/-! ### Continuous relaxation over the unit hypercube and negative-part lower bound -/

section SubmodularMinimization

variable {α : Type*}

private lemma sum_sub_telescope (m : ℕ) (a : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (a j.castSucc - a j.succ) = a 0 - a (Fin.last m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun i : Fin (k + 1) ↦ a i.castSucc)
    have hstep : ∑ j : Fin k, (a j.castSucc.castSucc - a j.succ.castSucc) =
        a 0 - a (Fin.last k).castSucc := by
      simpa using ih'
    have hcast : ∀ j : Fin k, j.castSucc.succ = j.succ.castSucc := fun j ↦ Fin.ext rfl
    have hsum_eq : ∑ j : Fin k, (a j.castSucc.castSucc - a j.castSucc.succ) =
        ∑ j : Fin k, (a j.castSucc.castSucc - a j.succ.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hcast j]
    rw [hsum_eq, hstep]
    have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [hlast_succ]
    ring

/-- **Superlevel rounding lemma**: for any normalized set function `f` (`f ∅ = 0`) and any point
`x ∈ [0, 1]^α`, there exists a subset `S : Finset α` with `f S ≤ lovaszExtension f x`, obtained
from the Choquet convex combination along an antitone ordering of `x`. -/
theorem exists_finset_le_lovaszExtension [Fintype α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) {x : α → ℝ} (hx : ∀ e : α, x e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ S : Finset α, f S ≤ lovaszExtension f x := by
  classical
  obtain ⟨S₀, _, hS₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Finset α)) f ⟨∅, Finset.mem_univ ∅⟩
  refine ⟨S₀, ?_⟩
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x
  generalize hn : Fintype.card α = n at σ
  cases n with
  | zero =>
    have : IsEmpty α := σ.symm.isEmpty
    have hx0 : x = 0 := funext fun e ↦ isEmptyElim e
    rw [hx0, lovaszExtension_zero, ← h0]
    exact hS₀ ∅ (Finset.mem_univ ∅)
  | succ m =>
    rw [lovaszExtension_eq_choquet_sum h0 σ hxσ]
    have h0_le : f S₀ ≤ 0 := by
      rw [← h0]; exact hS₀ ∅ (Finset.mem_univ ∅)
    have htop : (1 - x (σ 0)) * f S₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx (σ 0)).2) h0_le
    have hmid :
        (∑ j : Fin m, (x (σ j.castSucc) - x (σ j.succ)) * f S₀) ≤
          ∑ j : Fin m, (x (σ j.castSucc) - x (σ j.succ)) *
            f (superlevelPrefix σ j.castSucc.succ) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (hS₀ _ (Finset.mem_univ _)) (sub_nonneg.mpr (hxσ (Fin.castSucc_le_succ j)))
    have hbot : x (σ (Fin.last m)) * f S₀ ≤ x (σ (Fin.last m)) * f Finset.univ :=
      mul_le_mul_of_nonneg_left (hS₀ Finset.univ (Finset.mem_univ _)) (hx (σ (Fin.last m))).1
    have hcoeff :
        (1 - x (σ 0)) * f S₀ + (∑ j : Fin m, (x (σ j.castSucc) - x (σ j.succ)) * f S₀) +
          x (σ (Fin.last m)) * f S₀ = f S₀ := by
      rw [← Finset.sum_mul, sum_sub_telescope m (fun i ↦ x (σ i))]
      ring
    linarith

/-- Attainment of the discrete minimum of `f : Finset α → ℝ`. -/
theorem isLeast_submodularMin [Finite α] (f : Finset α → ℝ) :
    ∃ S₀ : Finset α, IsLeast {r : ℝ | ∃ S : Finset α, r = f S} (f S₀) := by
  have := Fintype.ofFinite α
  classical
  obtain ⟨S₀, _, hS₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Finset α)) f ⟨∅, Finset.mem_univ ∅⟩
  exact ⟨S₀, ⟨S₀, rfl⟩, by rintro r ⟨S, rfl⟩; exact hS₀ S (Finset.mem_univ S)⟩

/-- Attainment of the continuous minimum of `lovaszExtension f` over `[0, 1]^α` at a discrete
minimizer `S₀`. -/
theorem isLeast_lovaszCubeMin [Fintype α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) :
    ∃ S₀ : Finset α,
      IsLeast {r : ℝ | ∃ S : Finset α, r = f S} (f S₀) ∧
      IsLeast (lovaszExtension f '' {x : α → ℝ | ∀ e, x e ∈ Set.Icc (0 : ℝ) 1}) (f S₀) := by
  classical
  obtain ⟨S₀, hleast⟩ := isLeast_submodularMin f
  refine ⟨S₀, hleast, ?_⟩
  refine ⟨⟨fun e ↦ if e ∈ S₀ then 1 else 0, fun e ↦ ?_, lovaszExtension_indicator_eq h0 S₀⟩, ?_⟩
  · by_cases he : e ∈ S₀ <;> simp [he]
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨S, hS⟩ := exists_finset_le_lovaszExtension h0 hx
    exact (hleast.2 ⟨S, rfl⟩).trans hS

/-- **Exact continuous relaxation of submodular minimization**: for any normalized set function
`f` (`f ∅ = 0`), the discrete minimum of `f` over `Finset α` equals the continuous minimum of its
Lovász extension over the unit hypercube `[0, 1]^α`. -/
theorem submodularMin_eq_lovaszCubeMin [Fintype α]
    {f : Finset α → ℝ} (h0 : f ∅ = 0) :
    sInf {r : ℝ | ∃ S : Finset α, r = f S} =
      sInf (lovaszExtension f '' {x : α → ℝ | ∀ e, x e ∈ Set.Icc (0 : ℝ) 1}) := by
  obtain ⟨S₀, hdisc, hcont⟩ := isLeast_lovaszCubeMin h0
  rw [hdisc.csInf_eq, hcont.csInf_eq]

/-- **Fujishige–Edmonds negative-part lower bound**: for every point `x ∈ basePolytope f` and
every subset `S : Finset α`, `∑ e, min (x e) 0 ≤ f S`. -/
theorem sum_min_zero_le_of_mem_basePolytope [Fintype α]
    {f : Finset α → ℝ} {x : α → ℝ} (hx : x ∈ basePolytope f) (S : Finset α) :
    ∑ e : α, min (x e) 0 ≤ f S := by
  classical
  calc
    ∑ e : α, min (x e) 0
        = (∑ e ∈ Finset.univ \ S, min (x e) 0) + ∑ e ∈ S, min (x e) 0 := by
          rw [Finset.sum_sdiff (Finset.subset_univ S)]
    _ ≤ (∑ _e ∈ Finset.univ \ S, (0 : ℝ)) + ∑ e ∈ S, x e :=
          add_le_add (Finset.sum_le_sum fun e _ ↦ min_le_right (x e) 0)
            (Finset.sum_le_sum fun e _ ↦ min_le_left (x e) 0)
    _ = ∑ e ∈ S, x e := by simp
    _ ≤ f S := hx.1 S

/-- **Weak duality lower bound for submodular minimization**: for every `x ∈ basePolytope f`,
`∑ e, min (x e) 0` lower-bounds `sInf {r | ∃ S, r = f S}`. -/
theorem sum_min_zero_le_submodularMin [Fintype α]
    {f : Finset α → ℝ} {x : α → ℝ} (hx : x ∈ basePolytope f) :
    ∑ e : α, min (x e) 0 ≤ sInf {r : ℝ | ∃ S : Finset α, r = f S} :=
  le_csInf ⟨f ∅, ∅, rfl⟩ fun _ ⟨S, hS⟩ ↦ hS ▸ sum_min_zero_le_of_mem_basePolytope hx S

end SubmodularMinimization

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Complete-graph cut function on `Fin 3`, with unit weight on every ordered pair `u ≠ v`. -/
def cutFnFinThree (S : Finset (Fin 3)) : ℝ :=
  cutFn (fun u v : Fin 3 ↦ if u ≠ v then 1 else 0) S

/-- Definitional formula for `cutFnFinThree`. -/
theorem cutFnFinThree_def :
    cutFnFinThree = cutFn (fun u v : Fin 3 ↦ if u ≠ v then 1 else 0) := by
  rfl

/-- Explicit cardinality formula `cutFnFinThree S = S.card * (3 - S.card)`. -/
theorem cutFnFinThree_eq_card_mul (S : Finset (Fin 3)) :
    cutFnFinThree S = (S.card : ℝ) * (3 - (S.card : ℝ)) := by
  change ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (if u ≠ v then (1 : ℝ) else 0) = _
  have hinner : ∀ u ∈ S,
      (∑ v ∈ Finset.univ \ S, if u ≠ v then (1 : ℝ) else 0) = 3 - (S.card : ℝ) := fun u hu ↦ by
    have hcongr : (∑ v ∈ Finset.univ \ S, if u ≠ v then (1 : ℝ) else 0) =
        ∑ _v ∈ Finset.univ \ S, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : u ≠ v := fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ hu)
      simp [hne]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    rw [Nat.cast_sub hle]
    norm_num
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

/-- `cutFnFinThree ∅ = 0`. -/
@[simp]
theorem cutFnFinThree_empty : cutFnFinThree ∅ = 0 :=
  cutFn_empty _

/-- `cutFnFinThree` is submodular. -/
theorem isSubmodularSetFn_cutFnFinThree : IsSubmodularSetFn cutFnFinThree :=
  isSubmodularSetFn_cutFn fun u v ↦ by split_ifs <;> norm_num

/-- `cutFnFinThree` is non-monotone: `cutFnFinThree {0} = 2 > 0 = cutFnFinThree Finset.univ`. -/
theorem not_monotone_cutFnFinThree : ¬ Monotone cutFnFinThree := by
  intro hmono
  have hle : cutFnFinThree ({0} : Finset (Fin 3)) ≤ cutFnFinThree Finset.univ :=
    hmono (Finset.subset_univ _)
  rw [cutFnFinThree_eq_card_mul, cutFnFinThree_eq_card_mul] at hle
  norm_num at hle

/-- The greedy vector for `cutFnFinThree` along `Equiv.refl (Fin 3)` is `![2, 0, -2]`. -/
theorem edmondsGreedyVector_cutFnFinThree_refl :
    edmondsGreedyVector cutFnFinThree (Equiv.refl (Fin 3)) = ![2, 0, -2] := by
  ext i
  fin_cases i
  · change edmondsGreedyVector cutFnFinThree (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3) 0) = _
    rw [edmondsGreedyVector_sigma]
    have h1 : superlevelPrefix (Equiv.refl (Fin 3)) (0 : Fin 3).succ = {0} := by decide
    have h0 : superlevelPrefix (Equiv.refl (Fin 3)) (0 : Fin 3).castSucc = ∅ := by decide
    rw [h1, h0, cutFnFinThree_eq_card_mul, cutFnFinThree_eq_card_mul]
    norm_num
  · change edmondsGreedyVector cutFnFinThree (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3) 1) = _
    rw [edmondsGreedyVector_sigma]
    have h1 : superlevelPrefix (Equiv.refl (Fin 3)) (1 : Fin 3).succ = {0, 1} := by decide
    have h0 : superlevelPrefix (Equiv.refl (Fin 3)) (1 : Fin 3).castSucc = {0} := by decide
    rw [h1, h0, cutFnFinThree_eq_card_mul, cutFnFinThree_eq_card_mul]
    norm_num
  · change edmondsGreedyVector cutFnFinThree (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3) 2) = _
    rw [edmondsGreedyVector_sigma]
    have h1 : superlevelPrefix (Equiv.refl (Fin 3)) (2 : Fin 3).succ = {0, 1, 2} := by decide
    have h0 : superlevelPrefix (Equiv.refl (Fin 3)) (2 : Fin 3).castSucc = {0, 1} := by decide
    rw [h1, h0, cutFnFinThree_eq_card_mul, cutFnFinThree_eq_card_mul]
    norm_num

/-- Explicit signed point `![2, 0, -2]` in `basePolytope cutFnFinThree`. -/
theorem cutFnFinThree_basePoint_mem_basePolytope :
    (![2, 0, -2] : Fin 3 → ℝ) ∈ basePolytope cutFnFinThree := by
  rw [← edmondsGreedyVector_cutFnFinThree_refl]
  exact edmondsGreedyVector_mem_basePolytope cutFnFinThree_empty
    isSubmodularSetFn_cutFnFinThree (Equiv.refl (Fin 3))

/-- Explicit Lovász extension value `lovaszExtension cutFnFinThree ![3, 2, 1] = 4`. -/
theorem lovaszExtension_cutFnFinThree_eval :
    lovaszExtension cutFnFinThree ![3, 2, 1] = 4 := by
  have hanti : Antitone ((![3, 2, 1] : Fin 3 → ℝ) ∘ Equiv.refl (Fin 3)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num
  rw [lovaszExtension_eq_sum_edmondsGreedyVector cutFnFinThree (Equiv.refl (Fin 3)) hanti,
    edmondsGreedyVector_cutFnFinThree_refl, Fin.sum_univ_three]
  norm_num

/-- The discrete and continuous minimum of `cutFnFinThree` is `0`. -/
theorem submodularMin_cutFnFinThree :
    sInf {r : ℝ | ∃ S : Finset (Fin 3), r = cutFnFinThree S} = 0 := by
  have hleast : IsLeast {r : ℝ | ∃ S : Finset (Fin 3), r = cutFnFinThree S} 0 := by
    refine ⟨⟨∅, cutFnFinThree_empty.symm⟩, ?_⟩
    rintro r ⟨S, rfl⟩
    rw [cutFnFinThree_eq_card_mul]
    have hle : (S.card : ℝ) ≤ 3 := by
      have : S.card ≤ 3 := by simpa using Finset.card_le_univ S
      exact_mod_cast this
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle)
  exact hleast.csInf_eq

/-- Uniform rank-1 set function `S ↦ min (S.card : ℝ) 1` on `Fin 3`. -/
def uniformRankFinThree (S : Finset (Fin 3)) : ℝ :=
  min (S.card : ℝ) 1

/-- Definitional formula for `uniformRankFinThree`. -/
theorem uniformRankFinThree_def :
    uniformRankFinThree = fun S : Finset (Fin 3) ↦ min (S.card : ℝ) 1 := by
  rfl

/-- Pointwise evaluation formula for `uniformRankFinThree`. -/
theorem uniformRankFinThree_apply (S : Finset (Fin 3)) :
    uniformRankFinThree S = min (S.card : ℝ) 1 := by
  rfl

/-- `uniformRankFinThree ∅ = 0`. -/
theorem uniformRankFinThree_empty : uniformRankFinThree ∅ = 0 := by
  simp [uniformRankFinThree_apply]

/-- `uniformRankFinThree` is submodular. -/
theorem isSubmodularSetFn_uniformRankFinThree : IsSubmodularSetFn uniformRankFinThree :=
  isSubmodularSetFn_min_card_one

/-- The greedy vector for `uniformRankFinThree` along `Equiv.refl (Fin 3)` is `![1, 0, 0]`. -/
theorem edmondsGreedyVector_uniformRankFinThree_refl :
    edmondsGreedyVector uniformRankFinThree (Equiv.refl (Fin 3)) = ![1, 0, 0] := by
  ext i
  fin_cases i
  · change edmondsGreedyVector uniformRankFinThree (Equiv.refl (Fin 3))
      (Equiv.refl (Fin 3) 0) = _
    rw [edmondsGreedyVector_sigma]
    have h1 : superlevelPrefix (Equiv.refl (Fin 3)) (0 : Fin 3).succ = {0} := by decide
    have h0 : superlevelPrefix (Equiv.refl (Fin 3)) (0 : Fin 3).castSucc = ∅ := by decide
    rw [h1, h0]; norm_num [uniformRankFinThree_apply]
  · change edmondsGreedyVector uniformRankFinThree (Equiv.refl (Fin 3))
      (Equiv.refl (Fin 3) 1) = _
    rw [edmondsGreedyVector_sigma]
    have h1 : superlevelPrefix (Equiv.refl (Fin 3)) (1 : Fin 3).succ = {0, 1} := by decide
    have h0 : superlevelPrefix (Equiv.refl (Fin 3)) (1 : Fin 3).castSucc = {0} := by decide
    rw [h1, h0]; norm_num [uniformRankFinThree_apply]
  · change edmondsGreedyVector uniformRankFinThree (Equiv.refl (Fin 3))
      (Equiv.refl (Fin 3) 2) = _
    rw [edmondsGreedyVector_sigma]
    have h1 : superlevelPrefix (Equiv.refl (Fin 3)) (2 : Fin 3).succ = {0, 1, 2} := by decide
    have h0 : superlevelPrefix (Equiv.refl (Fin 3)) (2 : Fin 3).castSucc = {0, 1} := by decide
    rw [h1, h0]; norm_num [uniformRankFinThree_apply]

/-- Explicit vertex `![1, 0, 0]` in `basePolytope uniformRankFinThree`. -/
theorem uniformRankFinThree_basePoint_mem_basePolytope :
    (![1, 0, 0] : Fin 3 → ℝ) ∈ basePolytope uniformRankFinThree := by
  rw [← edmondsGreedyVector_uniformRankFinThree_refl]
  exact edmondsGreedyVector_mem_basePolytope uniformRankFinThree_empty
    isSubmodularSetFn_uniformRankFinThree (Equiv.refl (Fin 3))

/-- Explicit Lovász extension value `lovaszExtension uniformRankFinThree ![4, 2, 1] = 4`. -/
theorem lovaszExtension_uniformRankFinThree_eval :
    lovaszExtension uniformRankFinThree ![4, 2, 1] = 4 := by
  have hanti : Antitone ((![4, 2, 1] : Fin 3 → ℝ) ∘ Equiv.refl (Fin 3)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num
  rw [lovaszExtension_eq_sum_edmondsGreedyVector uniformRankFinThree (Equiv.refl (Fin 3)) hanti,
    edmondsGreedyVector_uniformRankFinThree_refl, Fin.sum_univ_three]
  norm_num

/-- The minimum of `uniformRankFinThree` is `0`. -/
theorem submodularMin_uniformRankFinThree :
    sInf {r : ℝ | ∃ S : Finset (Fin 3), r = uniformRankFinThree S} = 0 := by
  have hleast : IsLeast {r : ℝ | ∃ S : Finset (Fin 3), r = uniformRankFinThree S} 0 := by
    refine ⟨⟨∅, uniformRankFinThree_empty.symm⟩, ?_⟩
    rintro r ⟨S, rfl⟩
    rw [uniformRankFinThree_apply]
    exact le_min (Nat.cast_nonneg _) zero_le_one
  exact hleast.csInf_eq

/-- Real-valued supermodular counterexample `S ↦ (S.card : ℝ) ^ 2` on `Fin 2`. -/
def realCardSqFinTwo (S : Finset (Fin 2)) : ℝ :=
  (S.card : ℝ) ^ 2

/-- Definitional formula for `realCardSqFinTwo`. -/
theorem realCardSqFinTwo_def :
    realCardSqFinTwo = fun S : Finset (Fin 2) ↦ (S.card : ℝ) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `realCardSqFinTwo`. -/
theorem realCardSqFinTwo_apply (S : Finset (Fin 2)) :
    realCardSqFinTwo S = (S.card : ℝ) ^ 2 := by
  rfl

/-- `realCardSqFinTwo ∅ = 0`. -/
theorem realCardSqFinTwo_empty : realCardSqFinTwo ∅ = 0 := by
  simp [realCardSqFinTwo_apply]

/-- `realCardSqFinTwo` is not submodular (`{0} ∪ {1} = {0, 1}` violates submodularity). -/
theorem not_isSubmodularSetFn_realCardSqFinTwo : ¬ IsSubmodularSetFn realCardSqFinTwo := by
  intro hsub
  have hbad := hsub ({0} : Finset (Fin 2)) {1}
  have hu : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := by decide
  have hi : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
  rw [hu, hi] at hbad
  norm_num [realCardSqFinTwo_apply] at hbad

/-- The Lovász extension of `realCardSqFinTwo` is not convex on `Fin 2 → ℝ`. -/
theorem not_convexOn_lovaszExtension_realCardSqFinTwo :
    ¬ ConvexOn ℝ Set.univ (lovaszExtension realCardSqFinTwo) := by
  rw [lovaszExtension_convex_iff_submodular realCardSqFinTwo_empty]
  exact not_isSubmodularSetFn_realCardSqFinTwo

/-- The base polytope of `realCardSqFinTwo` is empty, showing sharpness of
`basePolytope_nonempty_of_submodular`. -/
theorem basePolytope_realCardSqFinTwo_eq_empty : basePolytope realCardSqFinTwo = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have h0 := hx.1 ({0} : Finset (Fin 2))
  have h1 := hx.1 ({1} : Finset (Fin 2))
  have hall := hx.2
  rw [Fin.sum_univ_two] at hall
  norm_num [realCardSqFinTwo_apply] at h0 h1 hall
  linarith

end Witnesses

end PaperLib.Optimization.Submodular

end
