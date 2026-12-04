/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Tropical.ValuedSubspace
public import PaperLib.Combinatorics.OrientedMatroid.SignedCircuit

/-!
# Positive Tropicalization of Real Linear Subspaces and Signed Circuits

This module develops signed circuit sets of real coordinate subspaces, positive-support circuit
elimination, and the positive tropicalization of real linear subspaces via their dot-orthogonal
complements, proved under standard Lean axioms:

1. **Signed Circuit Sets** (`Submodule.IsSignedCircuitSet`):
   associates to every subspace circuit `v` of `W ≤ ℝ^ι` its positive and negative coordinate
   supports `C : OrientedMatroid.SignedSet ι`, establishing support identification
   (`IsSignedCircuitSet.support_eq_vecSupport`), nonemptiness, sign-reversal invariance, and
   support-inclusion uniqueness up to sign (`IsSignedCircuitSet.eq_or_eq_neg_of_support_subset`).
2. **Positive-Support Circuit Elimination**
   (`Submodule.exists_nonneg_isSubspaceCircuit_subset_support`):
   every nonzero nonnegative vector `w ∈ W` on a finite index type `ι` contains the support of a
   nonnegative subspace circuit `v` of `W`.
3. **Positive Tropicalization** (`Submodule.positiveTropicalization`):
   the min-convention positive tropicalization of `U ≤ ℝ^ι`, consisting of all weight vectors
   `a : ι → ℝ` such that on every signed circuit set `C` of `U.dotOrthogonal`, the minimum of `a`
   over `C.support` is attained simultaneously in `C.pos` and in `C.neg`, together with its
   subspace-circuit equivalence, empty-locus obstruction from nonzero nonnegative orthogonal
   vectors, hyperplane characterization when `U.dotOrthogonal = span ℝ {w}`, and concrete `Fin 3`
   witnesses separating positive from unoriented tropicalizations.

## Main definitions

* `Submodule.IsSignedCircuitSet`: signed circuit sets of a real linear subspace `W ≤ ℝ^ι`.
* `Submodule.positiveTropicalization`: min-convention positive tropicalization of `U ≤ ℝ^ι`.

## Main results

* `Submodule.isSignedCircuitSet_def`, `Submodule.isSignedCircuitSet_iff`,
  `Submodule.IsSignedCircuitSet.support_eq_vecSupport`,
  `Submodule.IsSignedCircuitSet.support_nonempty`, `Submodule.not_isSignedCircuitSet_empty`,
  `Submodule.IsSignedCircuitSet.neg`, `Submodule.isSignedCircuitSet_neg_iff`,
  `Submodule.IsSignedCircuitSet.eq_or_eq_neg_of_support_subset`,
  `Submodule.IsSignedCircuitSet.exists_vec_eq_and_pos_neg`
* `Submodule.exists_nonneg_isSubspaceCircuit_subset_support`
* `Submodule.positiveTropicalization_def`, `Submodule.mem_positiveTropicalization_iff`,
  `Submodule.mem_positiveTropicalization_iff_forall_circuit`,
  `Submodule.positiveTropicalization_top`,
  `Submodule.positiveTropicalization_eq_empty_of_exists_nonneg_mem_dotOrthogonal`,
  `Submodule.mem_positiveTropicalization_iff_of_dotOrthogonal_eq_span_singleton`
* `Submodule.mem_positiveTropicalization_span_one_negOne_one_iff`,
  `Submodule.one_one_two_mem_positiveTropicalization_span_one_negOne_one`,
  `Submodule.one_two_one_notMem_positiveTropicalization_span_one_negOne_one`,
  `Submodule.positiveTropicalization_span_one_one_zero_eq_empty`

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, and G. M. Ziegler, *Oriented Matroids*,
  2nd ed., Encyclopedia of Mathematics and Its Applications, vol. 46, Cambridge University Press,
  1999, Ch. 3.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in
  Mathematics, vol. 161, American Mathematical Society, 2015, ISBN 978-0-8218-5198-2.
* D. Speyer and L. Williams, *The tropical totally positive Grassmannian*, J. Algebraic Combin.
  22 (2005), no. 2, 189–210.

## Tags

positive tropicalization, tropical linear space, oriented matroid, signed circuit
-/

public section

namespace Submodule

section SignedCircuitSets

variable {ι : Type*}

/-- A signed set `C : OrientedMatroid.SignedSet ι` is a *signed circuit set* of a real subspace
`W : Submodule ℝ (ι → ℝ)` if there is a subspace circuit `v` of `W` whose positive and negative
supports equal `C.pos` and `C.neg`. -/
def IsSignedCircuitSet (W : Submodule ℝ (ι → ℝ)) (C : OrientedMatroid.SignedSet ι) : Prop :=
  ∃ v : ι → ℝ, W.IsSubspaceCircuit v ∧ C.pos = {i | 0 < v i} ∧ C.neg = {i | v i < 0}

/-- Definitional formula for `Submodule.IsSignedCircuitSet`. -/
theorem isSignedCircuitSet_def (W : Submodule ℝ (ι → ℝ)) (C : OrientedMatroid.SignedSet ι) :
    W.IsSignedCircuitSet C =
      (∃ v : ι → ℝ, W.IsSubspaceCircuit v ∧ C.pos = {i | 0 < v i} ∧ C.neg = {i | v i < 0}) := by
  rfl

/-- Characterization of `Submodule.IsSignedCircuitSet`. -/
theorem isSignedCircuitSet_iff {W : Submodule ℝ (ι → ℝ)} {C : OrientedMatroid.SignedSet ι} :
    W.IsSignedCircuitSet C ↔
      ∃ v : ι → ℝ, W.IsSubspaceCircuit v ∧ C.pos = {i | 0 < v i} ∧ C.neg = {i | v i < 0} := by
  exact Iff.rfl

/-- If the positive and negative parts of a signed set `C` are the positive and negative supports
of `v : ι → ℝ`, then `C.support` equals `Submodule.vecSupport v`. -/
theorem IsSignedCircuitSet.support_eq_vecSupport {C : OrientedMatroid.SignedSet ι} {v : ι → ℝ}
    (hpos : C.pos = {i | 0 < v i}) (hneg : C.neg = {i | v i < 0}) :
    C.support = vecSupport v := by
  ext i
  rw [OrientedMatroid.SignedSet.mem_support_iff, hpos, hneg, mem_vecSupport_iff]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩

/-- Every signed circuit set of a real subspace has nonempty support. -/
theorem IsSignedCircuitSet.support_nonempty {W : Submodule ℝ (ι → ℝ)}
    {C : OrientedMatroid.SignedSet ι} (hC : W.IsSignedCircuitSet C) : C.support.Nonempty := by
  rcases isSignedCircuitSet_iff.mp hC with ⟨v, hv, hpos, hneg⟩
  rw [IsSignedCircuitSet.support_eq_vecSupport hpos hneg]
  exact vecSupport_nonempty_iff.mpr hv.2.1

/-- The empty signed set is never a signed circuit set of a real subspace. -/
theorem not_isSignedCircuitSet_empty (W : Submodule ℝ (ι → ℝ)) :
    ¬ W.IsSignedCircuitSet OrientedMatroid.SignedSet.empty := fun h ↦ by
  obtain ⟨i, hi⟩ := h.support_nonempty
  simp at hi

private lemma isSubspaceCircuit_neg {W : Submodule ℝ (ι → ℝ)} {v : ι → ℝ}
    (hv : W.IsSubspaceCircuit v) : W.IsSubspaceCircuit (-v) := by
  have hneg_supp : vecSupport (-v) = vecSupport v := by
    ext i
    simp [mem_vecSupport_iff]
  refine ⟨W.neg_mem hv.1, neg_ne_zero.mpr hv.2.1, fun d hd hd0 hsub ↦ ?_⟩
  rw [hneg_supp] at hsub ⊢
  exact hv.2.2 hd hd0 hsub

/-- Sign reversal of a signed circuit set of `W` is again a signed circuit set of `W`. -/
theorem IsSignedCircuitSet.neg {W : Submodule ℝ (ι → ℝ)} {C : OrientedMatroid.SignedSet ι}
    (hC : W.IsSignedCircuitSet C) : W.IsSignedCircuitSet (-C) := by
  rcases isSignedCircuitSet_iff.mp hC with ⟨v, hv, hpos, hneg⟩
  refine isSignedCircuitSet_iff.mpr ⟨-v, isSubspaceCircuit_neg hv, ?_, ?_⟩
  · ext i
    rw [OrientedMatroid.SignedSet.neg_pos, hneg]
    simp
  · ext i
    rw [OrientedMatroid.SignedSet.neg_neg_eq_pos, hpos]
    simp

/-- Negation invariance for `Submodule.IsSignedCircuitSet`. -/
@[grind =]
theorem isSignedCircuitSet_neg_iff {W : Submodule ℝ (ι → ℝ)} {C : OrientedMatroid.SignedSet ι} :
    W.IsSignedCircuitSet (-C) ↔ W.IsSignedCircuitSet C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.neg⟩
  have hneg : - -C = C := by
    ext i
    · rw [OrientedMatroid.SignedSet.neg_pos, OrientedMatroid.SignedSet.neg_neg_eq_pos]
    · rw [OrientedMatroid.SignedSet.neg_neg_eq_pos, OrientedMatroid.SignedSet.neg_pos]
  exact hneg ▸ h.neg

/-- Nested supports of two signed circuit sets of `W` imply equality up to sign reversal. -/
theorem IsSignedCircuitSet.eq_or_eq_neg_of_support_subset {W : Submodule ℝ (ι → ℝ)}
    {C₁ C₂ : OrientedMatroid.SignedSet ι} (h₁ : W.IsSignedCircuitSet C₁)
    (h₂ : W.IsSignedCircuitSet C₂) (hsub : C₁.support ⊆ C₂.support) :
    C₁ = C₂ ∨ C₁ = -C₂ := by
  rcases isSignedCircuitSet_iff.mp h₁ with ⟨v₁, hv₁, hpos₁, hneg₁⟩
  rcases isSignedCircuitSet_iff.mp h₂ with ⟨v₂, hv₂, hpos₂, hneg₂⟩
  have hsupp₁ : C₁.support = vecSupport v₁ :=
    IsSignedCircuitSet.support_eq_vecSupport hpos₁ hneg₁
  have hsupp₂ : C₂.support = vecSupport v₂ :=
    IsSignedCircuitSet.support_eq_vecSupport hpos₂ hneg₂
  have hsub_v : vecSupport v₁ ⊆ vecSupport v₂ := by
    simpa only [← hsupp₁, ← hsupp₂] using hsub
  have heq_supp : vecSupport v₁ = vecSupport v₂ := hv₂.2.2 hv₁.1 hv₁.2.1 hsub_v
  obtain ⟨a, ha0, rfl⟩ := exists_smul_eq_of_isSubspaceCircuit_eq_support hv₁ hv₂ heq_supp
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · right
    ext i
    · rw [OrientedMatroid.SignedSet.neg_pos, hpos₁, hneg₂]
      simp [Pi.smul_apply, smul_eq_mul, mul_pos_iff, ha_neg, not_lt.mpr ha_neg.le]
    · rw [OrientedMatroid.SignedSet.neg_neg_eq_pos, hneg₁, hpos₂]
      simp [Pi.smul_apply, smul_eq_mul, mul_neg_iff, ha_neg, not_lt.mpr ha_neg.le]
  · left
    ext i
    · rw [hpos₁, hpos₂]
      simp [Pi.smul_apply, smul_eq_mul, ha_pos]
    · rw [hneg₁, hneg₂]
      simp [Pi.smul_apply, smul_eq_mul, mul_neg_iff, ha_pos, not_lt.mpr ha_pos.le]

/-- Unpacks a signed circuit set `C` of `W` into an underlying subspace circuit `v` whose support,
positive part, and negative part match `C`. -/
theorem IsSignedCircuitSet.exists_vec_eq_and_pos_neg {W : Submodule ℝ (ι → ℝ)}
    {C : OrientedMatroid.SignedSet ι} (hC : W.IsSignedCircuitSet C) :
    ∃ v : ι → ℝ, W.IsSubspaceCircuit v ∧ C.support = vecSupport v ∧
      C.pos = {i | 0 < v i} ∧ C.neg = {i | v i < 0} := by
  rcases isSignedCircuitSet_iff.mp hC with ⟨v, hv, hpos, hneg⟩
  exact ⟨v, hv, IsSignedCircuitSet.support_eq_vecSupport hpos hneg, hpos, hneg⟩

private lemma isSignedCircuitSet_of_isSubspaceCircuit {W : Submodule ℝ (ι → ℝ)} {v : ι → ℝ}
    (hv : W.IsSubspaceCircuit v) :
    ∃ C : OrientedMatroid.SignedSet ι,
      W.IsSignedCircuitSet C ∧ C.pos = {i | 0 < v i} ∧ C.neg = {i | v i < 0} := by
  let C : OrientedMatroid.SignedSet ι :=
    { pos := {i | 0 < v i}
      neg := {i | v i < 0}
      disjoint := Set.disjoint_left.mpr fun i h1 h2 ↦ by
        rw [Set.mem_ofPred_eq] at h1 h2
        exact absurd (lt_trans h1 h2) (lt_irrefl 0) }
  exact ⟨C, isSignedCircuitSet_iff.mpr ⟨v, hv, rfl, rfl⟩, rfl, rfl⟩

end SignedCircuitSets

section PositiveCircuitElimination

/-- Positive-support circuit elimination: on a finite index type `ι`, every nonzero nonnegative
vector `w ∈ W` contains the support of a nonnegative subspace circuit `v` of `W`. -/
theorem exists_nonneg_isSubspaceCircuit_subset_support {ι : Type*} [Finite ι]
    {W : Submodule ℝ (ι → ℝ)} {w : ι → ℝ} (hw : w ∈ W) (hw0 : w ≠ 0)
    (hw_nn : ∀ i, 0 ≤ w i) :
    ∃ v : ι → ℝ, W.IsSubspaceCircuit v ∧ (∀ i, 0 ≤ v i) ∧ vecSupport v ⊆ vecSupport w := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let fsupp : (ι → ℝ) → Finset ι := fun u ↦ Finset.univ.filter (fun k ↦ u k ≠ 0)
  have hmem_fsupp : ∀ (u : ι → ℝ) (k : ι), k ∈ fsupp u ↔ k ∈ vecSupport u := fun u k ↦ by
    simp [fsupp]
  have hsub_fsupp : ∀ u₁ u₂ : ι → ℝ, fsupp u₁ ⊆ fsupp u₂ ↔ vecSupport u₁ ⊆ vecSupport u₂ :=
    fun u₁ u₂ ↦ by simp [Finset.subset_iff, Set.subset_def, hmem_fsupp]
  have heq_fsupp : ∀ u₁ u₂ : ι → ℝ, fsupp u₁ = fsupp u₂ ↔ vecSupport u₁ = vecSupport u₂ :=
    fun u₁ u₂ ↦
      ⟨fun h ↦ Set.Subset.antisymm ((hsub_fsupp u₁ u₂).mp h.le) ((hsub_fsupp u₂ u₁).mp h.ge),
       fun h ↦ le_antisymm ((hsub_fsupp u₁ u₂).mpr h.le) ((hsub_fsupp u₂ u₁).mpr h.ge)⟩
  suffices ∀ (n : ℕ) (w : ι → ℝ), (fsupp w).card = n → w ∈ W → w ≠ 0 → (∀ i, 0 ≤ w i) →
      ∃ v : ι → ℝ, W.IsSubspaceCircuit v ∧ (∀ i, 0 ≤ v i) ∧ vecSupport v ⊆ vecSupport w from
    this (fsupp w).card w rfl hw hw0 hw_nn
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hcard hw hw0 hw_nn
    by_cases hcirc : W.IsSubspaceCircuit w
    · exact ⟨w, hcirc, hw_nn, Set.Subset.rfl⟩
    · have hnot : ∃ s : ι → ℝ, s ∈ W ∧ s ≠ 0 ∧
          vecSupport s ⊆ vecSupport w ∧ vecSupport s ≠ vecSupport w := by
        by_contra hall
        push Not at hall
        exact hcirc ⟨hw, hw0, hall⟩
      rcases hnot with ⟨s, hs, hs0, hs_sub, hs_ne⟩
      have hex_u : ∃ u : ι → ℝ, u ∈ W ∧ vecSupport u ⊆ vecSupport w ∧
          vecSupport u ≠ vecSupport w ∧ ∃ j : ι, 0 < u j := by
        by_cases hpos : ∃ j : ι, 0 < s j
        · exact ⟨s, hs, hs_sub, hs_ne, hpos⟩
        · obtain ⟨j, hj⟩ := vecSupport_nonempty_iff.mpr hs0
          have hsj_neg : s j < 0 := lt_of_le_of_ne (not_lt.mp (fun h ↦ hpos ⟨j, h⟩)) hj
          have hsupp_neg : vecSupport (-s) = vecSupport s := by
            ext k
            simp [mem_vecSupport_iff]
          exact ⟨-s, W.neg_mem hs, hsupp_neg ▸ hs_sub, hsupp_neg ▸ hs_ne, ⟨j, neg_pos.mpr hsj_neg⟩⟩
      rcases hex_u with ⟨u, hu, hu_sub, hu_ne, ⟨j₀, hj₀⟩⟩
      let posSet : Finset ι := Finset.univ.filter (fun j ↦ 0 < u j)
      have hj₀_mem : j₀ ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
      obtain ⟨j₁, hj₁, hj₁_min⟩ := posSet.exists_min_image (fun j ↦ w j / u j) ⟨j₀, hj₀_mem⟩
      have huj₁ : 0 < u j₁ := (Finset.mem_filter.mp hj₁).2
      have hwj₁_ne : w j₁ ≠ 0 := hu_sub (ne_of_gt huj₁)
      have hwj₁_pos : 0 < w j₁ := lt_of_le_of_ne (hw_nn j₁) hwj₁_ne.symm
      let t : ℝ := w j₁ / u j₁
      have ht_pos : 0 < t := div_pos hwj₁_pos huj₁
      let w' : ι → ℝ := w - t • u
      have hw'_mem : w' ∈ W := W.sub_mem hw (W.smul_mem t hu)
      have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦ by
        simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
        by_cases hui : 0 < u i
        · have hi_mem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩
          have hle : t ≤ w i / u i := hj₁_min i hi_mem
          exact (le_div_iff₀ hui).mp hle
        · have hui_le : u i ≤ 0 := not_lt.mp hui
          have hmul : t * u i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hui_le
          exact hmul.trans (hw_nn i)
      have hw'_ne : w' ≠ 0 := fun h0 ↦ by
        have hweq : w = t • u := sub_eq_zero.mp h0
        apply hu_ne
        rw [hweq, vecSupport_smul_of_ne_zero ht_pos.ne']
      have hw'_sub : vecSupport w' ⊆ vecSupport w := fun k hk ↦ by
        rcases vecSupport_sub_subset w (t • u) hk with hkw | hku
        · exact hkw
        · rw [vecSupport_smul_of_ne_zero ht_pos.ne'] at hku
          exact hu_sub hku
      have hj₁_not : j₁ ∉ vecSupport w' := by
        rw [mem_vecSupport_iff, not_not]
        simp [w', t, div_mul_cancel₀ _ huj₁.ne']
      have hw'_ne_supp : vecSupport w' ≠ vecSupport w :=
        fun heq ↦ hj₁_not (heq ▸ hu_sub (ne_of_gt huj₁))
      have hlt : (fsupp w').card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨(hsub_fsupp w' w).mpr hw'_sub, (heq_fsupp w' w).not.mpr hw'_ne_supp⟩)
      rcases ih (fsupp w').card hlt w' rfl hw'_mem hw'_ne hw'_nn with ⟨v, hv, hv_nn, hv_sub⟩
      exact ⟨v, hv, hv_nn, hv_sub.trans hw'_sub⟩

end PositiveCircuitElimination

section PositiveTropicalization

variable {ι : Type*} [Fintype ι]

/-- The *positive tropicalization* (in the minimum convention) of a real linear subspace
`U : Submodule ℝ (ι → ℝ)` is the set of weight vectors `a : ι → ℝ` such that for every signed
circuit set `C` of `U.dotOrthogonal`, the minimum of `a` on `C.support` is attained at least once
in `C.pos` and at least once in `C.neg`. -/
def positiveTropicalization (U : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ) :=
  {a : ι → ℝ | ∀ C : OrientedMatroid.SignedSet ι, U.dotOrthogonal.IsSignedCircuitSet C →
    ∃ i ∈ C.pos, ∃ j ∈ C.neg, a i = a j ∧ ∀ k ∈ C.support, a i ≤ a k}

/-- Explicit set-builder formula for `Submodule.positiveTropicalization`. -/
theorem positiveTropicalization_def (U : Submodule ℝ (ι → ℝ)) :
    U.positiveTropicalization =
      {a : ι → ℝ | ∀ C : OrientedMatroid.SignedSet ι, U.dotOrthogonal.IsSignedCircuitSet C →
        ∃ i ∈ C.pos, ∃ j ∈ C.neg, a i = a j ∧ ∀ k ∈ C.support, a i ≤ a k} := by
  rfl

/-- Membership characterization for `Submodule.positiveTropicalization`. -/
theorem mem_positiveTropicalization_iff {U : Submodule ℝ (ι → ℝ)} {a : ι → ℝ} :
    a ∈ U.positiveTropicalization ↔
      ∀ C : OrientedMatroid.SignedSet ι, U.dotOrthogonal.IsSignedCircuitSet C →
        ∃ i ∈ C.pos, ∃ j ∈ C.neg, a i = a j ∧ ∀ k ∈ C.support, a i ≤ a k := by
  exact Iff.rfl

/-- Characterization of membership in `U.positiveTropicalization` directly in terms of subspace
circuits of `U.dotOrthogonal`. -/
theorem mem_positiveTropicalization_iff_forall_circuit {U : Submodule ℝ (ι → ℝ)} {a : ι → ℝ} :
    a ∈ U.positiveTropicalization ↔
      ∀ v : ι → ℝ, U.dotOrthogonal.IsSubspaceCircuit v →
        ∃ i j : ι, 0 < v i ∧ v j < 0 ∧ a i = a j ∧ ∀ k : ι, v k ≠ 0 → a i ≤ a k := by
  rw [mem_positiveTropicalization_iff]
  constructor
  · intro ha v hv
    rcases isSignedCircuitSet_of_isSubspaceCircuit hv with ⟨C, hC, hpos, hneg⟩
    rcases ha C hC with ⟨i, hi, j, hj, hij, hmin⟩
    have hsupp : C.support = vecSupport v :=
      IsSignedCircuitSet.support_eq_vecSupport hpos hneg
    refine ⟨i, j, ?_, ?_, hij, fun k hk ↦ hmin k (hsupp.symm ▸ (mem_vecSupport_iff.mpr hk))⟩
    · simpa [hpos] using hi
    · simpa [hneg] using hj
  · intro hv C hC
    rcases hC.exists_vec_eq_and_pos_neg with ⟨v, hcirc, hsupp, hpos, hneg⟩
    rcases hv v hcirc with ⟨i, j, hi, hj, hij, hmin⟩
    refine ⟨i, ?_, j, ?_, hij, fun k hk ↦ hmin k (mem_vecSupport_iff.mp (hsupp ▸ hk))⟩
    · simpa [hpos] using hi
    · simpa [hneg] using hj

/-- The positive tropicalization of the full space `⊤ : Submodule ℝ (ι → ℝ)` is `Set.univ`. -/
theorem positiveTropicalization_top :
    (⊤ : Submodule ℝ (ι → ℝ)).positiveTropicalization = Set.univ := by
  ext a
  simp only [mem_positiveTropicalization_iff_forall_circuit, Set.mem_univ, iff_true]
  intro v hv
  have hv_mem : v ∈ (⊤ : Submodule ℝ (ι → ℝ)).dotOrthogonal := hv.1
  rw [dotOrthogonal_top, mem_bot] at hv_mem
  exact False.elim (hv.2.1 hv_mem)

/-- If `U.dotOrthogonal` contains a nonzero nonnegative vector, then `U.positiveTropicalization`
is empty. -/
theorem positiveTropicalization_eq_empty_of_exists_nonneg_mem_dotOrthogonal
    {U : Submodule ℝ (ι → ℝ)} (h : ∃ w ∈ U.dotOrthogonal, w ≠ 0 ∧ ∀ i, 0 ≤ w i) :
    U.positiveTropicalization = ∅ := by
  rcases h with ⟨w, hw, hw0, hw_nn⟩
  obtain ⟨v, hv, hv_nn, _⟩ := exists_nonneg_isSubspaceCircuit_subset_support hw hw0 hw_nn
  rw [Set.eq_empty_iff_forall_notMem]
  intro a ha
  rcases mem_positiveTropicalization_iff_forall_circuit.mp ha v hv with ⟨_, j, _, hj, _, _⟩
  exact absurd hj (not_lt.mpr (hv_nn j))

/-- Hyperplane characterization of positive tropicalization: if `U.dotOrthogonal = span ℝ {w}` for
a nonzero vector `w : ι → ℝ`, then `a ∈ U.positiveTropicalization` holds iff the minimum of `a`
on `vecSupport w` is attained at both a positive coordinate and a negative coordinate of `w`. -/
theorem mem_positiveTropicalization_iff_of_dotOrthogonal_eq_span_singleton
    {U : Submodule ℝ (ι → ℝ)} {w : ι → ℝ} (hU : U.dotOrthogonal = span ℝ {w})
    (hw0 : w ≠ 0) {a : ι → ℝ} :
    a ∈ U.positiveTropicalization ↔
      ∃ i j : ι, 0 < w i ∧ w j < 0 ∧ a i = a j ∧ ∀ k : ι, w k ≠ 0 → a i ≤ a k := by
  have hw_circ : U.dotOrthogonal.IsSubspaceCircuit w := by
    rw [hU]
    refine ⟨subset_span (Set.mem_singleton w), hw0, fun d hd hd0 _ ↦ ?_⟩
    rcases mem_span_singleton.mp hd with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun hc ↦ hd0 (by simp [hc])
    exact vecSupport_smul_of_ne_zero hc0 w
  rw [mem_positiveTropicalization_iff_forall_circuit]
  constructor
  · intro h
    exact h w hw_circ
  · rintro ⟨i, j, hi, hj, hij, hmin⟩ v hv
    have hv_mem : v ∈ span ℝ {w} := hU ▸ hv.1
    rcases mem_span_singleton.mp hv_mem with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun hc ↦ hv.2.1 (by simp [hc])
    rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
    · refine ⟨j, i, mul_pos_of_neg_of_neg hc_neg hj, mul_neg_of_neg_of_pos hc_neg hi,
        hij.symm, fun k hk ↦ ?_⟩
      have hwk : w k ≠ 0 := fun h0 ↦ hk (by simp [h0])
      rw [hij.symm]
      exact hmin k hwk
    · refine ⟨i, j, mul_pos hc_pos hi, mul_neg_of_pos_of_neg hc_pos hj, hij, fun k hk ↦ ?_⟩
      have hwk : w k ≠ 0 := fun h0 ↦ hk (by simp [h0])
      exact hmin k hwk

end PositiveTropicalization

section ConcreteWitnesses

/-- On `ℝ³`, the positive tropicalization of the plane orthogonal to `(1, -1, 1)` is the locus
where `min (a 0) (a 2) = a 1`. -/
theorem mem_positiveTropicalization_span_one_negOne_one_iff {a : Fin 3 → ℝ} :
    a ∈ (span ℝ {(![1, -1, 1] : Fin 3 → ℝ)}).dotOrthogonal.positiveTropicalization ↔
      min (a 0) (a 2) = a 1 := by
  have hU : (span ℝ {(![1, -1, 1] : Fin 3 → ℝ)}).dotOrthogonal.dotOrthogonal =
      span ℝ {(![1, -1, 1] : Fin 3 → ℝ)} :=
    dotOrthogonal_dotOrthogonal _
  have hw0 : (![1, -1, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  rw [mem_positiveTropicalization_iff_of_dotOrthogonal_eq_span_singleton hU hw0]
  constructor
  · rintro ⟨i, j, hi, hj, hij, hmin⟩
    have hj1 : j = 1 := by
      fin_cases j
      · norm_num at hj
      · rfl
      · norm_num at hj
    subst hj1
    have h0 : a i ≤ a 0 := hmin 0 (by norm_num)
    have h2 : a i ≤ a 2 := hmin 2 (by norm_num)
    fin_cases i
    · change a 0 = a 1 at hij
      change a 0 ≤ a 2 at h2
      exact (min_eq_left h2).trans hij
    · change 0 < (![1, -1, 1] : Fin 3 → ℝ) 1 at hi
      norm_num at hi
    · change a 2 = a 1 at hij
      change a 2 ≤ a 0 at h0
      exact (min_eq_right h0).trans hij
  · intro hmin
    rcases le_total (a 0) (a 2) with h02 | h20
    · have h01 : a 0 = a 1 := by simpa [min_eq_left h02] using hmin
      refine ⟨0, 1, by norm_num, by norm_num, h01, fun k _ ↦ ?_⟩
      fin_cases k
      · exact le_rfl
      · exact h01.le
      · exact h02
    · have h21 : a 2 = a 1 := by simpa [min_eq_right h20] using hmin
      refine ⟨2, 1, by norm_num, by norm_num, h21, fun k _ ↦ ?_⟩
      fin_cases k
      · exact h20
      · exact h21.le
      · exact le_rfl

/-- Concrete positive witness: `(1, 1, 2)` lies in the positive tropicalization of the plane
orthogonal to `(1, -1, 1)`. -/
theorem one_one_two_mem_positiveTropicalization_span_one_negOne_one :
    (![1, 1, 2] : Fin 3 → ℝ) ∈
      (span ℝ {(![1, -1, 1] : Fin 3 → ℝ)}).dotOrthogonal.positiveTropicalization := by
  rw [mem_positiveTropicalization_span_one_negOne_one_iff]
  norm_num

/-- Concrete negative witness separating positive from unoriented tropicalization: `(1, 2, 1)`
attains the minimum twice at coordinates `0` and `2`, yet does not lie in the positive
tropicalization of the plane orthogonal to `(1, -1, 1)`. -/
theorem one_two_one_notMem_positiveTropicalization_span_one_negOne_one :
    (![1, 2, 1] : Fin 3 → ℝ) ∉
      (span ℝ {(![1, -1, 1] : Fin 3 → ℝ)}).dotOrthogonal.positiveTropicalization := by
  rw [mem_positiveTropicalization_span_one_negOne_one_iff]
  norm_num

/-- Concrete empty-locus witness: since `(1, 1, 0)` is nonzero and nonnegative, the positive
tropicalization of its dot-orthogonal plane in `ℝ³` is empty. -/
theorem positiveTropicalization_span_one_one_zero_eq_empty :
    (span ℝ {(![1, 1, 0] : Fin 3 → ℝ)}).dotOrthogonal.positiveTropicalization = ∅ := by
  refine positiveTropicalization_eq_empty_of_exists_nonneg_mem_dotOrthogonal
    ⟨![1, 1, 0], ?_, ?_, ?_⟩
  · rw [dotOrthogonal_dotOrthogonal]
    exact subset_span (Set.mem_singleton _)
  · exact fun h ↦ one_ne_zero (congr_fun h 0)
  · intro i
    fin_cases i <;> norm_num

end ConcreteWitnesses

end Submodule
