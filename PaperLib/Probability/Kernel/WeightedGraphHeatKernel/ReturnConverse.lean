/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Algebra.Order.Chebyshev
public import PaperLib.GroupTheory.Amenable.Growth
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.CayleyHeisenberg

/-!
# Cayley Markov Energy Identities and Upper Word-Growth Bounds

This module develops elementary `L²` energy and Dirichlet-form identities for the lazy Cayley
Markov operator `markovOp (cayleyWeight S)` on an infinite finitely generated group `G`, and
proves the upper polynomial word-growth bound `Group.wordGrowth hs_fin.toFinset N ≤ C₂ * N ^ d`
from two-sided return-probability decay `markovKernelPow (cayleyWeight S) N 1 1 ≍ N^(-d/2)`
(`d > 0`), entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Cayley energy and symmetry identities**: left-invariance and symmetry of `markovKernelPow`,
  the finite-average formula `markovOp_cayleyWeight_eq_avg`, finite-support preservation, and
  two-sided comparison between the Dirichlet energy `cayleyDirichlet` and the one-step `L²`
  variance drop `cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f)`.
* **Upper word-growth bound (`wordGrowth_upper_of_returnBounds`)**: combines the one-step variance
  bound, the discrete Cheeger Cauchy–Schwarz inequality, a finite discrete coarea inequality, and
  the Coulhon–Saloff-Coste universal isoperimetric inequality
  (`2 * |A| ≤ γ_S(r) → |A| ≤ 2 * r * |∂_S A|`) to derive a per-step return-probability drop that
  telescopes to `γ_S(N) ≤ C₂ * N ^ d`.

## Main declarations

* `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyL2Sq`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyL1Norm`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyDirichlet`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyL2Sq_eq_sum_of_subset`
* `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernelPow_cayleyWeight_symm`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernelPow_cayleyWeight_self`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovOp_cayleyWeight_eq_avg`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.finite_support_markovOp_cayleyWeight`
* `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyDirichlet_le_cayleyL2Sq_sub_markovOp`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyL2Sq_sub_markovOp_le_cayleyDirichlet`
* `PaperLib.ProbabilityTheory.WeightedGraphWalk.wordGrowth_upper_of_returnBounds`

## References

* T. Coulhon and L. Saloff-Coste, *Isopérimétrie pour les groupes et les variétés*, Rev. Mat.
  Iberoamericana **9** (1993), no. 2, 293–314, `doi:10.4171/RMI/138`.
* T. Coulhon and A. Grigor'yan, *On-diagonal lower bounds for heat kernels on non-compact manifolds
  and Markov chains*, Duke Math. J. **89** (1997), no. 1, 133–199,
  `doi:10.1215/S0012-7094-97-08908-0`.
* C. Pittet and L. Saloff-Coste, *On the stability of the behavior of random walks on groups*,
  J. Geom. Anal. **10** (2000), no. 4, 713–737, `doi:10.1007/BF02921994`.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Math. **138**,
  Cambridge Univ. Press, Cambridge, 2000, `doi:10.1017/CBO9780511470967`.
-/

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

public section

section OperatorsAndEnergy

/-- Squared `ℓ²` norm `∑' x, f x ^ 2` of a real-valued function on a group `G`. -/
noncomputable def cayleyL2Sq {G : Type*} (f : G → ℝ) : ℝ := ∑' x : G, f x ^ 2

/-- Definitional unfolding of `cayleyL2Sq`. -/
lemma cayleyL2Sq_def {G : Type*} (f : G → ℝ) : cayleyL2Sq f = ∑' x : G, f x ^ 2 := by rfl

/-- The squared `ℓ²` norm of the zero function vanishes. -/
@[simp] lemma cayleyL2Sq_zero {G : Type*} : cayleyL2Sq (0 : G → ℝ) = 0 := by
  simp [cayleyL2Sq]

/-- `ℓ¹` norm `∑' x, |f x|` of a real-valued function on a group `G`. -/
noncomputable def cayleyL1Norm {G : Type*} (f : G → ℝ) : ℝ := ∑' x : G, |f x|

/-- Definitional unfolding of `cayleyL1Norm`. -/
lemma cayleyL1Norm_def {G : Type*} (f : G → ℝ) : cayleyL1Norm f = ∑' x : G, |f x| := by rfl

/-- The `ℓ¹` norm of the zero function vanishes. -/
@[simp] lemma cayleyL1Norm_zero {G : Type*} : cayleyL1Norm (0 : G → ℝ) = 0 := by
  simp [cayleyL1Norm]

/-- Unnormalized Cayley Dirichlet energy `∑' x, ∑ s ∈ S_f, (f x - f (x * s)) ^ 2`. -/
noncomputable def cayleyDirichlet {G : Type*} [Group G] (S_f : Finset G) (f : G → ℝ) : ℝ :=
  ∑' x : G, ∑ s ∈ S_f, (f x - f (x * s)) ^ 2

/-- Definitional unfolding of `cayleyDirichlet`. -/
lemma cayleyDirichlet_def {G : Type*} [Group G] (S_f : Finset G) (f : G → ℝ) :
    cayleyDirichlet S_f f = ∑' x : G, ∑ s ∈ S_f, (f x - f (x * s)) ^ 2 := by rfl

/-- The Cayley Dirichlet energy of the zero function vanishes. -/
@[simp] lemma cayleyDirichlet_zero {G : Type*} [Group G] (S_f : Finset G) :
    cayleyDirichlet S_f (0 : G → ℝ) = 0 := by
  simp [cayleyDirichlet]

private noncomputable def cayleyL1Grad {G : Type*} [Group G] (S_f : Finset G) (g : G → ℝ) : ℝ :=
  ∑' x : G, ∑ s ∈ S_f, |g x - g (x * s)|

private lemma mem_symmUnitFinset_of_mem_toFinset {G : Type*} [Group G] [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) {g : G} :
    g ∈ Group.symmUnitFinset hs_fin.toFinset ↔ g = 1 ∨ g ∈ S := by
  rw [Group.mem_symmUnitFinset_iff, hs_fin.mem_toFinset, hs_fin.mem_toFinset]
  constructor
  · rintro (h | h | rfl)
    · exact Or.inr h
    · exact Or.inr (by simpa using hs_symm _ h)
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl h

private lemma card_toFinset_pos {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (hgen : Subgroup.closure S = ⊤) : 0 < hs_fin.toFinset.card := by
  by_contra h0
  have hemp : S = ∅ := by
    ext s
    simp [← hs_fin.mem_toFinset, Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)]
  have hbot : (⊤ : Subgroup G) = ⊥ := by rw [← hgen, hemp, Subgroup.closure_empty]
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact hx (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x))

private lemma symmUnitFinset_eq_insert {G : Type*} [Group G] [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    Group.symmUnitFinset hs_fin.toFinset = insert 1 hs_fin.toFinset := by
  ext g
  rw [mem_symmUnitFinset_of_mem_toFinset hs_fin hs_symm, Finset.mem_insert, hs_fin.mem_toFinset]

private lemma card_symmUnitFinset_eq {G : Type*} [Group G] [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    (Group.symmUnitFinset hs_fin.toFinset).card = 1 + hs_fin.toFinset.card := by
  rw [symmUnitFinset_eq_insert hs_fin hs_symm,
    Finset.card_insert_of_notMem (by simpa [hs_fin.mem_toFinset] using h1), Nat.add_comm]

private lemma markovKernel_cayleyWeight_mul_left {G : Type*} [Group G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (g x y : G) :
    markovKernel (cayleyWeight S) (g * x) (g * y) = markovKernel (cayleyWeight S) x y := by
  rw [markovKernel_def, markovKernel_def, cayleyWeight_mul_left,
    vertexWeight_cayleyWeight hs_fin h1 (g * x), vertexWeight_cayleyWeight hs_fin h1 x]

private lemma markovKernelPow_cayleyWeight_mul_left {G : Type*} [Group G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (n : ℕ) (g x y : G) :
    markovKernelPow (cayleyWeight S) n (g * x) (g * y) =
      markovKernelPow (cayleyWeight S) n x y := by
  induction n generalizing x y with
  | zero =>
    classical
    simp only [markovKernelPow_zero, mul_right_inj]
  | succ n ih =>
    rw [markovKernelPow_succ, markovKernelPow_succ, ← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun z ↦ ?_
    simp only [Equiv.coe_mulLeft, ih x z, markovKernel_cayleyWeight_mul_left hs_fin h1 g z y]

/-- Symmetry of the `n`-step lazy Cayley transition kernel `P^n(x, y) = P^n(y, x)`. -/
lemma markovKernelPow_cayleyWeight_symm {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) (n : ℕ) (x y : G) :
    markovKernelPow (cayleyWeight S) n x y = markovKernelPow (cayleyWeight S) n y x := by
  have hstd := isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen
  have hdb := markovKernelPow_detailed_balance hstd.isWeightedGraph hstd.hasControlledWeights n x y
  rw [vertexWeight_cayleyWeight hs_fin h1 x, vertexWeight_cayleyWeight hs_fin h1 y] at hdb
  exact mul_left_cancel₀ (by positivity : (1 + (hs_fin.toFinset.card : ℝ)) ≠ 0) hdb

/-- Vertex-transitivity of the diagonal `n`-step Cayley return probability `P^n(x, x) = P^n(1, 1)`.
-/
lemma markovKernelPow_cayleyWeight_self {G : Type*} [Group G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (n : ℕ) (x : G) :
    markovKernelPow (cayleyWeight S) n x x = markovKernelPow (cayleyWeight S) n 1 1 := by
  simpa using markovKernelPow_cayleyWeight_mul_left hs_fin h1 n x 1 1

/-- Exact finite-average representation of the lazy Cayley Markov operator over `{1} ∪ S`. -/
lemma markovOp_cayleyWeight_eq_avg {G : Type*} [Group G] [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) (f : G → ℝ) (x : G) :
    markovOp (cayleyWeight S) f x =
      ((Group.symmUnitFinset hs_fin.toFinset).card : ℝ)⁻¹ *
        ∑ t ∈ Group.symmUnitFinset hs_fin.toFinset, f (x * t) := by
  let T := Group.symmUnitFinset hs_fin.toFinset
  have hTcard : (T.card : ℝ) = 1 + (hs_fin.toFinset.card : ℝ) := by
    exact_mod_cast card_symmUnitFinset_eq hs_fin h1 hs_symm
  have hmem : ∀ y : G, y ∈ T.image (x * ·) ↔ x = y ∨ y⁻¹ * x ∈ S := fun y ↦ by
    simp only [Finset.mem_image, T, mem_symmUnitFinset_of_mem_toFinset hs_fin hs_symm]
    constructor
    · rintro ⟨t, rfl | ht, rfl⟩
      · exact Or.inl (mul_one x).symm
      · exact Or.inr (by simpa [mul_inv_rev] using hs_symm t ht)
    · rintro (rfl | h)
      · exact ⟨1, Or.inl rfl, mul_one x⟩
      · refine ⟨x⁻¹ * y, Or.inr ?_, mul_inv_cancel_left x y⟩
        simpa [mul_inv_rev] using hs_symm _ h
  rw [markovOp_def, tsum_eq_sum (s := T.image (x * ·))]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel hab), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hxy : x = x * t ∨ (x * t)⁻¹ * x ∈ S :=
      (hmem (x * t)).mp (Finset.mem_image_of_mem _ ht)
    have hcw : cayleyWeight S x (x * t) = 1 := by
      rw [cayleyWeight_def]; simp only [hxy, ↓reduceIte]
    rw [markovKernel_def, hcw, vertexWeight_cayleyWeight hs_fin h1 x, hTcard, one_div]
  · intro y hy
    have hnot : ¬ (x = y ∨ y⁻¹ * x ∈ S) := fun h ↦ hy ((hmem y).mpr h)
    have hcw : cayleyWeight S x y = 0 := by simp [cayleyWeight_def, hnot]
    simp [markovKernel_def, hcw]

/-- The lazy Cayley Markov operator preserves finite support. -/
lemma finite_support_markovOp_cayleyWeight {G : Type*} [Group G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {f : G → ℝ} (hf : {x : G | f x ≠ 0}.Finite) :
    {x : G | markovOp (cayleyWeight S) f x ≠ 0}.Finite := by
  classical
  let T := Group.symmUnitFinset hs_fin.toFinset
  refine (hf.toFinset.biUnion fun y ↦ T.image (fun t ↦ y * t⁻¹)).finite_toSet.subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, markovOp_cayleyWeight_eq_avg hs_fin h1 hs_symm] at hx
  have hsum_ne : ∑ t ∈ T, f (x * t) ≠ 0 := right_ne_zero_of_mul hx
  obtain ⟨t, ht, hft⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  rw [Finset.mem_coe, Finset.mem_biUnion]
  exact ⟨x * t, hf.mem_toFinset.mpr hft, Finset.mem_image.mpr ⟨t, ht, by simp⟩⟩

/-- Finite-sum evaluation of `cayleyL2Sq f` on any `Finset` containing the support of `f`. -/
lemma cayleyL2Sq_eq_sum_of_subset {G : Type*} {f : G → ℝ} {A : Finset G}
    (hA : ∀ x ∉ A, f x = 0) : cayleyL2Sq f = ∑ x ∈ A, f x ^ 2 :=
  tsum_eq_sum fun x hx ↦ by simp [hA x hx]

private lemma exists_finset_shift_zero {G : Type*} [Group G] (T : Finset G)
    {f : G → ℝ} (hf : {x : G | f x ≠ 0}.Finite) :
    ∃ A : Finset G, ∀ t ∈ T, ∀ x ∉ A, f (x * t) = 0 := by
  classical
  refine ⟨hf.toFinset.biUnion fun y ↦ T.image (fun t ↦ y * t⁻¹), fun t ht x hx ↦ ?_⟩
  by_contra hne
  exact hx (Finset.mem_biUnion.mpr ⟨x * t, hf.mem_toFinset.mpr hne,
    Finset.mem_image.mpr ⟨t, ht, by simp⟩⟩)

private lemma cayleyL2Sq_sub_markovOp_eq {G : Type*} [Group G] [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {f : G → ℝ} (hf : {x : G | f x ≠ 0}.Finite) :
    cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f) =
      (2 * ((Group.symmUnitFinset hs_fin.toFinset).card : ℝ) ^ 2)⁻¹ *
        ∑' x : G, ∑ t₁ ∈ Group.symmUnitFinset hs_fin.toFinset,
          ∑ t₂ ∈ Group.symmUnitFinset hs_fin.toFinset, (f (x * t₁) - f (x * t₂)) ^ 2 := by
  let T := Group.symmUnitFinset hs_fin.toFinset
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Group.one_mem_symmUnitFinset _⟩
  obtain ⟨A, hf_shift⟩ := exists_finset_shift_zero T hf
  have hPf_zero : ∀ x ∉ A, markovOp (cayleyWeight S) f x = 0 := fun x hx ↦ by
    rw [markovOp_cayleyWeight_eq_avg hs_fin h1 hs_symm]
    rw [Finset.sum_eq_zero fun t ht ↦ hf_shift t ht x hx, mul_zero]
  have hshift_sum : ∀ t ∈ T, ∑ x ∈ A, f (x * t) ^ 2 = cayleyL2Sq f := fun t ht ↦ by
    have hbij : ∑ x ∈ A, f (x * t) ^ 2 = ∑' x : G, f (x * t) ^ 2 :=
      (tsum_eq_sum fun x hx ↦ by simp [hf_shift t ht x hx]).symm
    rw [hbij, cayleyL2Sq, ← (Equiv.mulRight t).tsum_eq (fun y ↦ f y ^ 2)]
    rfl
  have hvar : ∀ x : G,
      (T.card : ℝ)⁻¹ * (∑ t ∈ T, f (x * t) ^ 2) - markovOp (cayleyWeight S) f x ^ 2 =
        (2 * (T.card : ℝ) ^ 2)⁻¹ *
          ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 := fun x ↦ by
    rw [markovOp_cayleyWeight_eq_avg hs_fin h1 hs_symm]
    have hexp : ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 =
        2 * (T.card : ℝ) * (∑ t ∈ T, f (x * t) ^ 2) - 2 * (∑ t ∈ T, f (x * t)) ^ 2 := by
      have hterm : ∀ t₁ t₂ : G,
          (f (x * t₁) - f (x * t₂)) ^ 2 =
            f (x * t₁) ^ 2 + f (x * t₂) ^ 2 - 2 * f (x * t₁) * f (x * t₂) := fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul]
      have hcross : ∑ t₁ ∈ T, ∑ t₂ ∈ T, 2 * f (x * t₁) * f (x * t₂) =
          2 * (∑ t ∈ T, f (x * t)) ^ 2 := by
        calc ∑ t₁ ∈ T, ∑ t₂ ∈ T, 2 * f (x * t₁) * f (x * t₂)
            = ∑ t₁ ∈ T, (2 * f (x * t₁)) * ∑ t₂ ∈ T, f (x * t₂) :=
              Finset.sum_congr rfl fun t₁ _ ↦ (Finset.mul_sum T _ _).symm
          _ = (∑ t₁ ∈ T, 2 * f (x * t₁)) * ∑ t₂ ∈ T, f (x * t₂) := (Finset.sum_mul T _ _).symm
          _ = 2 * (∑ t ∈ T, f (x * t)) ^ 2 := by rw [← Finset.mul_sum]; ring
      rw [hcross, ← Finset.mul_sum]
      ring
    rw [hexp]
    dsimp only [T] at hTpos ⊢
    field_simp [hTpos.ne']
  have hlhs_eq : cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f) =
      ∑ x ∈ A, ((T.card : ℝ)⁻¹ * (∑ t ∈ T, f (x * t) ^ 2) -
        markovOp (cayleyWeight S) f x ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl (fun t ht ↦ hshift_sum t ht), Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ hTpos.ne', cayleyL2Sq_eq_sum_of_subset hPf_zero]
  have hrhs_tsum :
      ∑' x : G, ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 =
        ∑ x ∈ A, ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 := by
    refine tsum_eq_sum fun x hx ↦ Finset.sum_eq_zero fun t₁ ht₁ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦ ?_
    simp [hf_shift t₁ ht₁ x hx, hf_shift t₂ ht₂ x hx]
  rw [hlhs_eq, hrhs_tsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ hvar x

/-- Lower bound on the one-step `L²` variance drop in terms of `cayleyDirichlet`. -/
lemma cayleyDirichlet_le_cayleyL2Sq_sub_markovOp {G : Type*} [Group G]
    {S : Set G} (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {f : G → ℝ} (hf : {x : G | f x ≠ 0}.Finite) :
    (2 * (1 + (hs_fin.toFinset.card : ℝ)) ^ 2)⁻¹ * cayleyDirichlet hs_fin.toFinset f ≤
      cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f) := by
  classical
  let T := Group.symmUnitFinset hs_fin.toFinset
  have hTcard : (T.card : ℝ) = 1 + (hs_fin.toFinset.card : ℝ) := by
    exact_mod_cast card_symmUnitFinset_eq hs_fin h1 hs_symm
  rw [cayleyL2Sq_sub_markovOp_eq hs_fin h1 hs_symm hf, hTcard, cayleyDirichlet]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨A, hf_shift⟩ := exists_finset_shift_zero T hf
  have h1T : (1 : G) ∈ T := Group.one_mem_symmUnitFinset _
  have hSsub : hs_fin.toFinset ⊆ T := Group.subset_symmUnitFinset _
  have htsum1 : ∑' x : G, ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2 =
      ∑ x ∈ A, ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2 :=
    tsum_eq_sum fun x hx ↦ Finset.sum_eq_zero fun s hs ↦ by
      have h0 := hf_shift 1 h1T x hx
      rw [mul_one] at h0
      simp [h0, hf_shift s (hSsub hs) x hx]
  have htsum2 : ∑' x : G, ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 =
      ∑ x ∈ A, ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 :=
    tsum_eq_sum fun x hx ↦ Finset.sum_eq_zero fun t₁ ht₁ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦ by
      simp [hf_shift t₁ ht₁ x hx, hf_shift t₂ ht₂ x hx]
  rw [htsum1, htsum2]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  calc ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2
      = ∑ s ∈ hs_fin.toFinset, (f (x * 1) - f (x * s)) ^ 2 := by simp
    _ ≤ ∑ t₂ ∈ T, (f (x * 1) - f (x * t₂)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 :=
        Finset.single_le_sum (f := fun t₁ ↦ ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1T

/-- Upper bound on the one-step `L²` variance drop in terms of `cayleyDirichlet`. -/
lemma cayleyL2Sq_sub_markovOp_le_cayleyDirichlet {G : Type*} [Group G]
    {S : Set G} (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {f : G → ℝ} (hf : {x : G | f x ≠ 0}.Finite) :
    cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f) ≤
      (2 / (1 + (hs_fin.toFinset.card : ℝ))) * cayleyDirichlet hs_fin.toFinset f := by
  classical
  let T := Group.symmUnitFinset hs_fin.toFinset
  have hTcard : (T.card : ℝ) = 1 + (hs_fin.toFinset.card : ℝ) := by
    exact_mod_cast card_symmUnitFinset_eq hs_fin h1 hs_symm
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by rw [hTcard]; positivity
  rw [cayleyL2Sq_sub_markovOp_eq hs_fin h1 hs_symm hf, cayleyDirichlet]
  obtain ⟨A, hf_shift⟩ := exists_finset_shift_zero T hf
  have h1T : (1 : G) ∈ T := Group.one_mem_symmUnitFinset _
  have hSsub : hs_fin.toFinset ⊆ T := Group.subset_symmUnitFinset _
  have htsum1 : ∑' x : G, ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 =
      ∑ x ∈ A, ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 :=
    tsum_eq_sum fun x hx ↦ Finset.sum_eq_zero fun t₁ ht₁ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦ by
      simp [hf_shift t₁ ht₁ x hx, hf_shift t₂ ht₂ x hx]
  have htsum2 : ∑' x : G, ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2 =
      ∑ x ∈ A, ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2 :=
    tsum_eq_sum fun x hx ↦ Finset.sum_eq_zero fun s hs ↦ by
      have h0 := hf_shift 1 h1T x hx
      rw [mul_one] at h0
      simp [h0, hf_shift s (hSsub hs) x hx]
  rw [htsum1, htsum2]
  have hpt : ∀ x : G,
      ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2 ≤
        4 * (T.card : ℝ) * ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2 := fun x ↦ by
    have hsumT : ∑ t ∈ T, (f x - f (x * t)) ^ 2 = ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2 := by
      rw [show T = insert 1 hs_fin.toFinset from symmUnitFinset_eq_insert hs_fin hs_symm,
        Finset.sum_insert (by simpa [hs_fin.mem_toFinset] using h1)]
      simp
    calc ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2
        ≤ ∑ t₁ ∈ T, ∑ t₂ ∈ T, (2 * (f x - f (x * t₁)) ^ 2 + 2 * (f x - f (x * t₂)) ^ 2) :=
          Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₂ _ ↦ by
            nlinarith [sq_nonneg ((f (x * t₁) - f x) + (f (x * t₂) - f x))]
      _ = 4 * (T.card : ℝ) * ∑ t ∈ T, (f x - f (x * t)) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ = 4 * (T.card : ℝ) * ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2 := by rw [hsumT]
  calc (2 * (T.card : ℝ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ t₁ ∈ T, ∑ t₂ ∈ T, (f (x * t₁) - f (x * t₂)) ^ 2
      ≤ (2 * (T.card : ℝ) ^ 2)⁻¹ *
          ∑ x ∈ A, (4 * (T.card : ℝ) * ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt x) (by positivity)
    _ = (2 / (1 + (hs_fin.toFinset.card : ℝ))) *
          ∑ x ∈ A, ∑ s ∈ hs_fin.toFinset, (f x - f (x * s)) ^ 2 := by
        rw [← Finset.mul_sum, ← hTcard]; field_simp [hTpos.ne']; ring

end OperatorsAndEnergy

section UpperWordGrowth

private def edgeBdryCard {G : Type*} [Group G] [DecidableEq G] (S_f A : Finset G) : ℕ :=
  ∑ s ∈ S_f, (symmDiff A (A.image (· * s⁻¹))).card

private lemma card_symmDiff_right_mul_le {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) (g₁ g₂ : G) :
    (symmDiff A (A.image (· * (g₁ * g₂)⁻¹))).card ≤
      (symmDiff A (A.image (· * g₁⁻¹))).card + (symmDiff A (A.image (· * g₂⁻¹))).card := by
  let B := A.image (· * g₁⁻¹)
  let C := A.image (· * (g₁ * g₂)⁻¹)
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rw [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_symmDiff]
    by_cases hB : x ∈ B <;> tauto
  have hBC : symmDiff B C = (symmDiff A (A.image (· * g₂⁻¹))).image (· * g₁⁻¹) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_image, B, C]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
      · refine ⟨a, Or.inl ⟨ha, fun h ↦ hnot ?_⟩, rfl⟩
        rcases h with ⟨b, hb, hba⟩
        exact ⟨b, hb, by rw [mul_inv_rev, ← mul_assoc, hba]⟩
      · refine ⟨a * g₂⁻¹, Or.inr ⟨⟨a, ha, rfl⟩, fun h ↦ hnot ⟨a * g₂⁻¹, h, ?_⟩⟩, ?_⟩
        · rw [mul_inv_rev, mul_assoc]
        · rw [mul_inv_rev, mul_assoc]
    · rintro ⟨y, ⟨hyA, hynot⟩ | ⟨⟨a, ha, rfl⟩, hynot⟩, rfl⟩
      · refine Or.inl ⟨⟨y, hyA, rfl⟩, fun h ↦ hynot ?_⟩
        rcases h with ⟨b, hb, hby⟩
        refine ⟨b, hb, mul_right_cancel (b := g₁⁻¹) ?_⟩
        simpa [mul_inv_rev, mul_assoc] using hby
      · refine Or.inr ⟨⟨a, ha, by rw [mul_inv_rev, mul_assoc]⟩, fun h ↦ hynot ?_⟩
        rcases h with ⟨b, hb, hba⟩
        have heq : b = a * g₂⁻¹ := mul_right_cancel hba
        exact heq ▸ hb
  have hinj : Function.Injective (fun x : G ↦ x * g₁⁻¹) := fun _ _ h ↦ mul_right_cancel h
  calc (symmDiff A C).card
      ≤ (symmDiff A B ∪ symmDiff B C).card := Finset.card_le_card hsub
    _ ≤ (symmDiff A B).card + (symmDiff B C).card := Finset.card_union_le _ _
    _ = (symmDiff A B).card + (symmDiff A (A.image (· * g₂⁻¹))).card := by
        rw [hBC, Finset.card_image_of_injective _ hinj]

private lemma card_symmDiff_wordBall_le {G : Type*} [Group G] [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) (A : Finset G) :
    ∀ (r : ℕ) {g : G}, g ∈ Group.wordBall hs_fin.toFinset r →
      (symmDiff A (A.image (· * g⁻¹))).card ≤ r * edgeBdryCard hs_fin.toFinset A
  | 0, g, hg => by
    rw [Group.wordBall_zero, Finset.mem_singleton] at hg
    subst hg
    simp
  | r + 1, g, hg => by
    rw [Group.wordBall_add, Group.wordBall_one] at hg
    rcases Finset.mem_mul.mp hg with ⟨u, hu, t, ht, rfl⟩
    have htri := card_symmDiff_right_mul_le A u t
    have ihu := card_symmDiff_wordBall_le hs_fin hs_symm A r hu
    have ht_le : (symmDiff A (A.image (· * t⁻¹))).card ≤ edgeBdryCard hs_fin.toFinset A := by
      rcases (mem_symmUnitFinset_of_mem_toFinset hs_fin hs_symm).mp ht with rfl | htS
      · simp
      · exact Finset.single_le_sum (f := fun s ↦ (symmDiff A (A.image (· * s⁻¹))).card)
          (fun _ _ ↦ Nat.zero_le _) (hs_fin.mem_toFinset.mpr htS)
    have hmul : (r + 1) * edgeBdryCard hs_fin.toFinset A =
        r * edgeBdryCard hs_fin.toFinset A + edgeBdryCard hs_fin.toFinset A := by ring
    omega

private lemma coulhonSaloffCoste_isoperimetric {G : Type*} [Group G] [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) (A : Finset G) (r : ℕ)
    (hvol : 2 * A.card ≤ Group.wordGrowth hs_fin.toFinset r) :
    A.card ≤ 2 * r * edgeBdryCard hs_fin.toFinset A := by
  let B := Group.wordBall hs_fin.toFinset r
  have hBcard : B.card = Group.wordGrowth hs_fin.toFinset r := Group.card_wordBall hs_fin.toFinset r
  have hBpos : 0 < B.card := hBcard ▸ Group.wordGrowth_pos hs_fin.toFinset r
  have hup : ∑ g ∈ B, (symmDiff A (A.image (· * g⁻¹))).card ≤
      B.card * (r * edgeBdryCard hs_fin.toFinset A) := by
    calc ∑ g ∈ B, (symmDiff A (A.image (· * g⁻¹))).card
        ≤ ∑ _g ∈ B, (r * edgeBdryCard hs_fin.toFinset A) :=
          Finset.sum_le_sum fun g hg ↦ card_symmDiff_wordBall_le hs_fin hs_symm A r hg
      _ = B.card * (r * edgeBdryCard hs_fin.toFinset A) := by simp [Finset.sum_const, smul_eq_mul]
  have hlo1 : ∑ g ∈ B, (A.filter (fun x ↦ x * g ∉ A)).card ≤
      ∑ g ∈ B, (symmDiff A (A.image (· * g⁻¹))).card := by
    refine Finset.sum_le_sum fun g _ ↦ Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_symmDiff]
    refine Or.inl ⟨hx.1, fun hmem ↦ hx.2 ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
    have hxy : x * g = y := by rw [← hyx, inv_mul_cancel_right]
    exact hxy ▸ hy
  have hswap : ∑ g ∈ B, (A.filter (fun x ↦ x * g ∉ A)).card =
      ∑ x ∈ A, (B.filter (fun g ↦ x * g ∉ A)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hper_x : ∀ x ∈ A, B.card ≤ 2 * (B.filter (fun g ↦ x * g ∉ A)).card := fun x _ ↦ by
    have hin : (B.filter (fun g ↦ x * g ∈ A)).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (x * ·) (fun g hg ↦ ?_)
        (fun g₁ _ g₂ _ h ↦ mul_left_cancel h)
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
    have hpart : (B.filter (fun g ↦ x * g ∈ A)).card + (B.filter (fun g ↦ x * g ∉ A)).card =
        B.card := Finset.card_filter_add_card_filter_not (fun g ↦ x * g ∈ A)
    omega
  have hlo2 : A.card * B.card ≤ 2 * ∑ x ∈ A, (B.filter (fun g ↦ x * g ∉ A)).card := by
    calc A.card * B.card
        = ∑ _x ∈ A, B.card := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ A, 2 * (B.filter (fun g ↦ x * g ∉ A)).card := Finset.sum_le_sum hper_x
      _ = 2 * ∑ x ∈ A, (B.filter (fun g ↦ x * g ∉ A)).card := (Finset.mul_sum _ _ _).symm
  have hcomb : A.card * B.card ≤ (2 * r * edgeBdryCard hs_fin.toFinset A) * B.card := by
    calc A.card * B.card
        ≤ 2 * ∑ g ∈ B, (symmDiff A (A.image (· * g⁻¹))).card := by omega
      _ ≤ 2 * (B.card * (r * edgeBdryCard hs_fin.toFinset A)) := Nat.mul_le_mul_left 2 hup
      _ = (2 * r * edgeBdryCard hs_fin.toFinset A) * B.card := by ring
  exact Nat.le_of_mul_le_mul_right hcomb hBpos

private lemma cayleyL1Grad_indicator_eq_edgeBdryCard {G : Type*} [Group G] [DecidableEq G]
    (S_f A : Finset G) :
    cayleyL1Grad S_f (fun x : G ↦ if x ∈ A then (1 : ℝ) else 0) = (edgeBdryCard S_f A : ℝ) := by
  let B : Finset G := A ∪ S_f.biUnion fun s ↦ A.image (· * s⁻¹)
  rw [cayleyL1Grad, tsum_eq_sum (s := B)]
  · rw [Finset.sum_comm, edgeBdryCard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsub : symmDiff A (A.image (· * s⁻¹)) ⊆ B := fun x hx ↦ by
      rw [Finset.mem_symmDiff] at hx
      rw [Finset.mem_union]
      rcases hx with ⟨hA, _⟩ | ⟨hIm, _⟩
      · exact Or.inl hA
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨s, hs, hIm⟩)
    have hterm : ∀ x : G,
        |(if x ∈ A then (1 : ℝ) else 0) - (if x * s ∈ A then 1 else 0)| =
          if x ∈ symmDiff A (A.image (· * s⁻¹)) then 1 else 0 := fun x ↦ by
      by_cases hx : x ∈ A <;> by_cases hxs : x * s ∈ A <;>
        simp [Finset.mem_symmDiff, hx, hxs]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  · intro x hx
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hxA : x ∉ A := fun h ↦ hx (Finset.mem_union_left _ h)
    have hxsA : x * s ∉ A := fun h ↦ hx (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨x * s, h, by simp⟩⟩))
    simp [hxA, hxsA]

private lemma coarea_ineq {G : Type*} [Group G] [DecidableEq G] (S_f F₀ : Finset G)
    (t₀ C : ℝ) (ht₀ : 0 ≤ t₀) (hC : 0 ≤ C) :
    ∀ (m : ℕ) (g : G → ℝ),
      (∀ x, 0 ≤ g x) → (∀ x ∉ F₀, g x = 0) →
      (F₀.filter (fun x ↦ t₀ < g x)).card ≤ m →
      (∀ t : ℝ, t₀ < t →
        ((F₀.filter (fun x ↦ t ≤ g x)).card : ℝ) ≤
          C * (edgeBdryCard S_f (F₀.filter (fun x ↦ t ≤ g x)) : ℝ)) →
      ∑ x ∈ F₀, max 0 (g x - t₀) ≤ C * cayleyL1Grad S_f g
  | 0, g, _, hg0, hcard, _ => by
    have hemp : F₀.filter (fun x ↦ t₀ < g x) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hlhs : ∑ x ∈ F₀, max 0 (g x - t₀) = 0 := Finset.sum_eq_zero fun x hx ↦ by
      have hnot : ¬ (t₀ < g x) := fun hlt ↦ by
        have hmem : x ∈ F₀.filter (fun x ↦ t₀ < g x) := Finset.mem_filter.mpr ⟨hx, hlt⟩
        rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty x)
      exact max_eq_left (by linarith)
    rw [hlhs]
    exact mul_nonneg hC (tsum_nonneg fun x ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg _)
  | m + 1, g, hgnn, hg0, hcard, hiso => by
    let A := F₀.filter (fun x ↦ t₀ < g x)
    by_cases hAemp : A = ∅
    · exact coarea_ineq S_f F₀ t₀ C ht₀ hC 0 g hgnn hg0 (by simp [A, hAemp]) hiso
    · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
      let t₁ : ℝ := A.inf' hAne g
      have ht₁_gt : t₀ < t₁ := (Finset.lt_inf'_iff hAne).mpr fun x hx ↦ (Finset.mem_filter.mp hx).2
      have hA_eq : A = F₀.filter (fun x ↦ t₁ ≤ g x) := by
        ext x
        simp only [A, Finset.mem_filter]
        refine ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, Finset.inf'_le g (Finset.mem_filter.mpr ⟨hx, hlt⟩)⟩,
          fun ⟨hx, hle⟩ ↦ ⟨hx, lt_of_lt_of_le ht₁_gt hle⟩⟩
      let δ : ℝ := t₁ - t₀
      have hδ : 0 < δ := sub_pos.mpr ht₁_gt
      let g' : G → ℝ := fun x ↦ if x ∈ A then g x - δ else g x
      have hg'_nn : ∀ x, 0 ≤ g' x := fun x ↦ by
        dsimp only [g']; split_ifs with hx
        · have hge : t₁ ≤ g x := Finset.inf'_le g hx
          linarith
        · exact hgnn x
      have hg'_0 : ∀ x ∉ F₀, g' x = 0 := fun x hx ↦ by
        have hxA : x ∉ A := fun h ↦ hx (Finset.mem_filter.mp h).1
        simp [g', hxA, hg0 x hx]
      have hg'_card : (F₀.filter (fun x ↦ t₀ < g' x)).card ≤ m := by
        obtain ⟨xmin, hxminA, hxmin_eq⟩ := Finset.exists_mem_eq_inf' hAne g
        have hsub : F₀.filter (fun x ↦ t₀ < g' x) ⊂ A := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · rcases Finset.mem_filter.mp hx with ⟨hxF, hlt⟩
            by_contra hxA
            simp only [g', ite_eq_right_iff.mpr fun h ↦ absurd h hxA] at hlt
            exact hxA (Finset.mem_filter.mpr ⟨hxF, hlt⟩)
          · have hmem : xmin ∈ F₀.filter (fun x ↦ t₀ < g' x) := heq.symm ▸ hxminA
            have hlt := (Finset.mem_filter.mp hmem).2
            simp only [g', δ, t₁, hxminA, ↓reduceIte, hxmin_eq] at hlt
            linarith
        have hlt := Finset.card_lt_card hsub
        have hA_le : A.card ≤ m + 1 := hcard
        omega
      have hg'_iso : ∀ t : ℝ, t₀ < t →
          ((F₀.filter (fun x ↦ t ≤ g' x)).card : ℝ) ≤
            C * (edgeBdryCard S_f (F₀.filter (fun x ↦ t ≤ g' x)) : ℝ) := fun t ht ↦ by
        have hfilt : F₀.filter (fun x ↦ t ≤ g' x) = F₀.filter (fun x ↦ t + δ ≤ g x) := by
          ext x
          simp only [Finset.mem_filter, g']
          by_cases hxA : x ∈ A
          · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hxA h]
            constructor <;> rintro ⟨hxF, hle⟩ <;> exact ⟨hxF, by linarith⟩
          · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hxA]
            constructor
            · rintro ⟨hxF, hle⟩
              exact False.elim (hxA (Finset.mem_filter.mpr ⟨hxF, lt_of_lt_of_le ht hle⟩))
            · rintro ⟨hxF, hle⟩
              exact False.elim (hxA (Finset.mem_filter.mpr ⟨hxF, by linarith⟩))
        rw [hfilt]
        exact hiso (t + δ) (by linarith)
      have hih := coarea_ineq S_f F₀ t₀ C ht₀ hC m g' hg'_nn hg'_0 hg'_card hg'_iso
      have hA_iso : (A.card : ℝ) ≤ C * (edgeBdryCard S_f A : ℝ) := by
        rw [hA_eq]; exact hiso t₁ ht₁_gt
      have hlhs_split : ∑ x ∈ F₀, max 0 (g x - t₀) =
          (∑ x ∈ F₀, max 0 (g' x - t₀)) + δ * (A.card : ℝ) := by
        have hpt : ∀ x ∈ F₀, max 0 (g x - t₀) =
            max 0 (g' x - t₀) + δ * (if x ∈ A then 1 else 0) := fun x _ ↦ by
          dsimp only [g']
          by_cases hxA : x ∈ A
          · have hge : t₁ ≤ g x := Finset.inf'_le g hxA
            simp only [ite_eq_left_iff.mpr fun h ↦ absurd hxA h, mul_one]
            rw [max_eq_right (by linarith), max_eq_right (by linarith)]
            ring
          · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hxA, mul_zero, add_zero]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ F₀)]
      have hgrad_split : cayleyL1Grad S_f g =
          cayleyL1Grad S_f g' +
            δ * cayleyL1Grad S_f (fun x : G ↦ if x ∈ A then (1 : ℝ) else 0) := by
        let B : Finset G := F₀ ∪ S_f.biUnion fun s ↦ F₀.image (· * s⁻¹)
        have hzero_out : ∀ h : G → ℝ, (∀ x ∉ F₀, h x = 0) →
            cayleyL1Grad S_f h = ∑ x ∈ B, ∑ s ∈ S_f, |h x - h (x * s)| := fun h hh0 ↦ by
          rw [cayleyL1Grad]
          refine tsum_eq_sum fun x hx ↦ Finset.sum_eq_zero fun s hs ↦ ?_
          have hxF : x ∉ F₀ := fun h' ↦ hx (Finset.mem_union_left _ h')
          have hxsF : x * s ∉ F₀ := fun h' ↦ hx (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨x * s, h', by simp⟩⟩))
          simp [hh0 x hxF, hh0 (x * s) hxsF]
        have hind0 : ∀ x ∉ F₀, (if x ∈ A then (1 : ℝ) else 0) = 0 := fun x hx ↦ by
          have hxA : x ∉ A := fun h ↦ hx (Finset.mem_filter.mp h).1
          simp [hxA]
        rw [hzero_out g hg0, hzero_out g' hg'_0, hzero_out _ hind0, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [g']
        by_cases hxA : x ∈ A <;> by_cases hxsA : x * s ∈ A
        · simp [hxA, hxsA, δ]
        · have hxge : t₁ ≤ g x := Finset.inf'_le g hxA
          have hxsle : g (x * s) ≤ t₀ := by
            by_contra hlt; push Not at hlt
            have hxsF : x * s ∈ F₀ := by
              by_contra hnot; have := hg0 (x * s) hnot; linarith
            exact hxsA (Finset.mem_filter.mpr ⟨hxsF, hlt⟩)
          simp only [hxA, hxsA, ↓reduceIte, sub_zero, abs_one, mul_one]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          ring
        · have hxsge : t₁ ≤ g (x * s) := Finset.inf'_le g hxsA
          have hxle : g x ≤ t₀ := by
            by_contra hlt; push Not at hlt
            have hxF : x ∈ F₀ := by
              by_contra hnot; have := hg0 x hnot; linarith
            exact hxA (Finset.mem_filter.mpr ⟨hxF, hlt⟩)
          simp only [hxA, hxsA, ↓reduceIte, zero_sub, abs_neg, abs_one, mul_one]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          ring
        · simp [hxA, hxsA]
      rw [hlhs_split, hgrad_split, cayleyL1Grad_indicator_eq_edgeBdryCard]
      nlinarith

private lemma cheeger_l1Grad_sq_le {G : Type*} [Group G] {S : Set G}
    (hs_fin : S.Finite) {f : G → ℝ} (hf : {x : G | f x ≠ 0}.Finite) (hf_nn : ∀ x, 0 ≤ f x) :
    (cayleyL1Grad hs_fin.toFinset (fun x ↦ f x ^ 2)) ^ 2 ≤
      4 * (hs_fin.toFinset.card : ℝ) * cayleyL2Sq f * cayleyDirichlet hs_fin.toFinset f := by
  classical
  let S_f := hs_fin.toFinset
  let A : Finset G := hf.toFinset ∪ S_f.biUnion fun s ↦ hf.toFinset.image (· * s⁻¹)
  have hf_zero : ∀ x ∉ A, f x = 0 := fun x hx ↦ by
    by_contra hne; exact hx (Finset.mem_union_left _ (hf.mem_toFinset.mpr hne))
  have hf_shift : ∀ s ∈ S_f, ∀ x ∉ A, f (x * s) = 0 := fun s hs x hx ↦ by
    by_contra hne
    exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s, hs, Finset.mem_image.mpr ⟨x * s, hf.mem_toFinset.mpr hne, by simp⟩⟩))
  have hl1_eq : cayleyL1Grad S_f (fun x ↦ f x ^ 2) =
      ∑ p ∈ A ×ˢ S_f, |f p.1 - f (p.1 * p.2)| * (f p.1 + f (p.1 * p.2)) := by
    rw [cayleyL1Grad, tsum_eq_sum (s := A), Finset.sum_product]
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show f x ^ 2 - f (x * s) ^ 2 = (f x - f (x * s)) * (f x + f (x * s)) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (hf_nn x) (hf_nn (x * s)))]
    · intro x hx; exact Finset.sum_eq_zero fun s hs ↦ by simp [hf_zero x hx, hf_shift s hs x hx]
  have hdir_eq : cayleyDirichlet S_f f = ∑ p ∈ A ×ˢ S_f, (f p.1 - f (p.1 * p.2)) ^ 2 := by
    rw [cayleyDirichlet, tsum_eq_sum (s := A), Finset.sum_product]
    intro x hx; exact Finset.sum_eq_zero fun s hs ↦ by simp [hf_zero x hx, hf_shift s hs x hx]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A ×ˢ S_f)
    (fun p : G × G ↦ |f p.1 - f (p.1 * p.2)|) (fun p : G × G ↦ f p.1 + f (p.1 * p.2))
  simp_rw [sq_abs] at hcs
  have hplus_le : ∑ p ∈ A ×ˢ S_f, (f p.1 + f (p.1 * p.2)) ^ 2 ≤
      4 * (S_f.card : ℝ) * cayleyL2Sq f := by
    rw [Finset.sum_product, Finset.sum_comm]
    have hper_s : ∀ s ∈ S_f, ∑ x ∈ A, (f x + f (x * s)) ^ 2 ≤ 4 * cayleyL2Sq f := fun s hs ↦ by
      have hshift : ∑ x ∈ A, f (x * s) ^ 2 = cayleyL2Sq f := by
        have h1 : ∑ x ∈ A, f (x * s) ^ 2 = ∑' x : G, f (x * s) ^ 2 :=
          (tsum_eq_sum fun x hx ↦ by simp [hf_shift s hs x hx]).symm
        rw [h1, cayleyL2Sq, ← (Equiv.mulRight s).tsum_eq (fun y ↦ f y ^ 2)]
        rfl
      calc ∑ x ∈ A, (f x + f (x * s)) ^ 2
          ≤ ∑ x ∈ A, (2 * f x ^ 2 + 2 * f (x * s) ^ 2) :=
            Finset.sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (f x - f (x * s))]
        _ = 2 * cayleyL2Sq f + 2 * cayleyL2Sq f := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← cayleyL2Sq_eq_sum_of_subset hf_zero, hshift]
        _ = 4 * cayleyL2Sq f := by ring
    calc ∑ s ∈ S_f, ∑ x ∈ A, (f x + f (x * s)) ^ 2
        ≤ ∑ _s ∈ S_f, (4 * cayleyL2Sq f) := Finset.sum_le_sum hper_s
      _ = 4 * (S_f.card : ℝ) * cayleyL2Sq f := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hl1_eq, hdir_eq]
  have hdir_nn : 0 ≤ ∑ p ∈ A ×ˢ S_f, (f p.1 - f (p.1 * p.2)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (∑ p ∈ A ×ˢ S_f, |f p.1 - f (p.1 * p.2)| * (f p.1 + f (p.1 * p.2))) ^ 2
      ≤ (∑ p ∈ A ×ˢ S_f, (f p.1 - f (p.1 * p.2)) ^ 2) *
          (∑ p ∈ A ×ˢ S_f, (f p.1 + f (p.1 * p.2)) ^ 2) := hcs
    _ ≤ (∑ p ∈ A ×ˢ S_f, (f p.1 - f (p.1 * p.2)) ^ 2) *
          (4 * (S_f.card : ℝ) * cayleyL2Sq f) :=
        mul_le_mul_of_nonneg_left hplus_le hdir_nn
    _ = 4 * (S_f.card : ℝ) * cayleyL2Sq f *
          ∑ p ∈ A ×ˢ S_f, (f p.1 - f (p.1 * p.2)) ^ 2 := by ring

private lemma returnProb_step_drop {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) (n r : ℕ) (hr : 1 ≤ r)
    (hvol : Nat.ceil (4 / markovKernelPow (cayleyWeight S) (2 * n) 1 1) ≤
      Group.wordGrowth hs_fin.toFinset r) :
    (128 * (hs_fin.toFinset.card : ℝ) * (1 + (hs_fin.toFinset.card : ℝ)) ^ 2)⁻¹ *
        markovKernelPow (cayleyWeight S) (2 * n) 1 1 / (r : ℝ) ^ 2 ≤
      markovKernelPow (cayleyWeight S) (2 * n) 1 1 -
        markovKernelPow (cayleyWeight S) (2 * (n + 1)) 1 1 := by
  classical
  have hstd := isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen
  have hDpos : (0 : ℝ) < (hs_fin.toFinset.card : ℝ) := by
    exact_mod_cast card_toFinset_pos hs_fin hgen
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let f : G → ℝ := fun x ↦ markovKernelPow (cayleyWeight S) n 1 x
  have hf_fin : {x : G | f x ≠ 0}.Finite :=
    finite_support_markovKernelPow hstd.isWeightedGraph hstd.hasControlledWeights n 1
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ markovKernelPow_nonneg hstd.isWeightedGraph n 1 x
  have hu_eq : cayleyL2Sq f = markovKernelPow (cayleyWeight S) (2 * n) 1 1 := by
    rw [cayleyL2Sq, show 2 * n = n + n by omega,
      markovKernelPow_add hstd.isWeightedGraph hstd.hasControlledWeights n n 1 1]
    refine tsum_congr fun x ↦ ?_
    rw [markovKernelPow_cayleyWeight_symm hs_fin h1 hs_symm hgen n x 1, sq]
  have hPf_eq : markovOp (cayleyWeight S) f =
      fun x ↦ markovKernelPow (cayleyWeight S) (n + 1) 1 x := by
    ext x
    rw [markovOp_def, markovKernelPow_cayleyWeight_symm hs_fin h1 hs_symm hgen (n + 1) 1 x,
      markovKernelPow_succ_left hstd.isWeightedGraph hstd.hasControlledWeights n x 1]
    exact tsum_congr fun y ↦ by
      rw [markovKernelPow_cayleyWeight_symm hs_fin h1 hs_symm hgen n y 1]
  have hu1_eq : cayleyL2Sq (markovOp (cayleyWeight S) f) =
      markovKernelPow (cayleyWeight S) (2 * (n + 1)) 1 1 := by
    rw [hPf_eq, cayleyL2Sq, show 2 * (n + 1) = (n + 1) + (n + 1) by omega,
      markovKernelPow_add hstd.isWeightedGraph hstd.hasControlledWeights (n + 1) (n + 1) 1 1]
    refine tsum_congr fun x ↦ ?_
    rw [markovKernelPow_cayleyWeight_symm hs_fin h1 hs_symm hgen (n + 1) x 1, sq]
  have hu_pos : 0 < cayleyL2Sq f := by
    rw [hu_eq]
    exact markovKernelPow_pos_of_dist_le hstd.isWeightedGraph hstd.hasControlledWeights
      hstd.connected hstd.isUniformlyLazy (by simp : graphDist (cayleyWeight S) 1 1 ≤ 2 * n)
  have hl1_eq : ∑ x ∈ hf_fin.toFinset, f x = 1 := by
    rw [← markovKernelPow_tsum_eq_one hstd.isWeightedGraph hstd.hasControlledWeights n 1]
    exact (tsum_eq_sum fun x hx ↦ by
      by_contra hne; exact hx (hf_fin.mem_toFinset.mpr hne)).symm
  let t₀ : ℝ := (cayleyL2Sq f) ^ 2 / 4
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have hiso : ∀ t : ℝ, t₀ < t →
      ((hf_fin.toFinset.filter (fun x ↦ t ≤ f x ^ 2)).card : ℝ) ≤
        (2 * (r : ℝ)) *
          (edgeBdryCard hs_fin.toFinset (hf_fin.toFinset.filter (fun x ↦ t ≤ f x ^ 2)) : ℝ) := by
    intro t ht
    let At := hf_fin.toFinset.filter (fun x ↦ t ≤ f x ^ 2)
    have hAt_card : 2 * At.card ≤ Group.wordGrowth hs_fin.toFinset r := by
      have hmarkov : (At.card : ℝ) * (cayleyL2Sq f / 2) ≤ 1 := by
        calc (At.card : ℝ) * (cayleyL2Sq f / 2)
            = ∑ _x ∈ At, (cayleyL2Sq f / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ At, f x := Finset.sum_le_sum fun x hx ↦ by
              have hfx2 : (cayleyL2Sq f / 2) ^ 2 ≤ f x ^ 2 := by
                have := (Finset.mem_filter.mp hx).2
                linarith [show (cayleyL2Sq f / 2) ^ 2 = t₀ by dsimp only [t₀]; ring]
              nlinarith [hf_nn x]
          _ ≤ ∑ x ∈ hf_fin.toFinset, f x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦ hf_nn x
          _ = 1 := hl1_eq
      have hreal : ((2 * At.card : ℕ) : ℝ) ≤ 4 / cayleyL2Sq f := by
        rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ hu_pos]
        linarith
      have hnat : 2 * At.card ≤ Nat.ceil (4 / cayleyL2Sq f) := by
        exact_mod_cast hreal.trans (Nat.le_ceil _)
      rw [← hu_eq] at hvol
      exact hnat.trans hvol
    have hiso_nat := coulhonSaloffCoste_isoperimetric hs_fin hs_symm At r hAt_card
    exact_mod_cast hiso_nat
  have hcoarea := coarea_ineq hs_fin.toFinset hf_fin.toFinset t₀ (2 * (r : ℝ)) ht₀_nn
    (by positivity) hf_fin.toFinset.card (fun x ↦ f x ^ 2) (fun _ ↦ sq_nonneg _)
    (fun x hx ↦ by
      have h0 : f x = 0 := by by_contra hne; exact hx (hf_fin.mem_toFinset.mpr hne)
      simp [h0])
    (Finset.card_le_card (Finset.filter_subset _ _)) hiso
  have hmax_ge : cayleyL2Sq f / 2 ≤ ∑ x ∈ hf_fin.toFinset, max 0 (f x ^ 2 - t₀) := by
    have hpt : ∀ x : G, f x ^ 2 - f x * (cayleyL2Sq f / 2) ≤ max 0 (f x ^ 2 - t₀) := fun x ↦ by
      by_cases h : f x ≤ cayleyL2Sq f / 2
      · refine le_trans ?_ (le_max_left _ _)
        nlinarith [hf_nn x]
      · refine le_trans ?_ (le_max_right _ _)
        have ht0_eq : t₀ = (cayleyL2Sq f / 2) ^ 2 := by dsimp only [t₀]; ring
        nlinarith [hf_nn x]
    have hsum_sq : ∑ x ∈ hf_fin.toFinset, f x ^ 2 = cayleyL2Sq f :=
      (cayleyL2Sq_eq_sum_of_subset fun x hx ↦ by
        by_contra hne; exact hx (hf_fin.mem_toFinset.mpr hne)).symm
    calc cayleyL2Sq f / 2
        = cayleyL2Sq f - 1 * (cayleyL2Sq f / 2) := by ring
      _ = ∑ x ∈ hf_fin.toFinset, (f x ^ 2 - f x * (cayleyL2Sq f / 2)) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_sq, hl1_eq]
      _ ≤ ∑ x ∈ hf_fin.toFinset, max 0 (f x ^ 2 - t₀) := Finset.sum_le_sum fun x _ ↦ hpt x
  have hl1grad_ge :
      cayleyL2Sq f / (4 * (r : ℝ)) ≤ cayleyL1Grad hs_fin.toFinset (fun x ↦ f x ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hmax_ge.trans hcoarea]
  have hcheeg := cheeger_l1Grad_sq_le hs_fin hf_fin hf_nn
  have hdir_ge : cayleyL2Sq f / (64 * (hs_fin.toFinset.card : ℝ) * (r : ℝ) ^ 2) ≤
      cayleyDirichlet hs_fin.toFinset f := by
    have hsq : (cayleyL2Sq f / (4 * (r : ℝ))) ^ 2 ≤
        4 * (hs_fin.toFinset.card : ℝ) * cayleyL2Sq f * cayleyDirichlet hs_fin.toFinset f :=
      (pow_le_pow_left₀ (by positivity) hl1grad_ge 2).trans hcheeg
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 16 * (r : ℝ) ^ 2)
    have h1 : 16 * (r : ℝ) ^ 2 * (cayleyL2Sq f / (4 * (r : ℝ))) ^ 2 =
        cayleyL2Sq f * cayleyL2Sq f := by
      field_simp [hr_pos.ne']; ring
    have h2 : 16 * (r : ℝ) ^ 2 *
        (4 * (hs_fin.toFinset.card : ℝ) * cayleyL2Sq f * cayleyDirichlet hs_fin.toFinset f) =
        cayleyL2Sq f * (cayleyDirichlet hs_fin.toFinset f *
          (64 * (hs_fin.toFinset.card : ℝ) * (r : ℝ) ^ 2)) := by ring
    rw [h1, h2] at hmul
    exact le_of_mul_le_mul_left hmul hu_pos
  have hstep := cayleyDirichlet_le_cayleyL2Sq_sub_markovOp hs_fin h1 hs_symm hf_fin
  rw [← hu_eq, ← hu1_eq]
  calc (128 * (hs_fin.toFinset.card : ℝ) * (1 + (hs_fin.toFinset.card : ℝ)) ^ 2)⁻¹ *
          cayleyL2Sq f / (r : ℝ) ^ 2
      = (2 * (1 + (hs_fin.toFinset.card : ℝ)) ^ 2)⁻¹ *
          (cayleyL2Sq f / (64 * (hs_fin.toFinset.card : ℝ) * (r : ℝ) ^ 2)) := by
        field_simp [hDpos.ne', hr_pos.ne']; ring
    _ ≤ (2 * (1 + (hs_fin.toFinset.card : ℝ)) ^ 2)⁻¹ * cayleyDirichlet hs_fin.toFinset f :=
        mul_le_mul_of_nonneg_left hdir_ge (by positivity)
    _ ≤ cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f) := hstep

/-- Two-sided polynomial return-probability decay `c₁ * N ^ (-d / 2) ≤ P^N(1, 1) ≤ c₂ * N ^ (-d/2)`
on a finitely generated infinite Cayley graph `(G, cayleyWeight S)` implies an upper polynomial
word-growth bound `Group.wordGrowth hs_fin.toFinset N ≤ C₂ * N ^ d`. -/
theorem wordGrowth_upper_of_returnBounds {G : Type*} [Group G] [Infinite G]
    {S : Set G} (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {d c₁ c₂ : ℝ} (hd : 0 < d) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbd : ∀ N : ℕ, 1 ≤ N →
      c₁ * (N : ℝ) ^ (-d / 2) ≤ markovKernelPow (cayleyWeight S) N 1 1 ∧
        markovKernelPow (cayleyWeight S) N 1 1 ≤ c₂ * (N : ℝ) ^ (-d / 2)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ N : ℕ, 1 ≤ N →
      (Group.wordGrowth hs_fin.toFinset N : ℝ) ≤ C₂ * (N : ℝ) ^ d := by
  classical
  have hDpos : (0 : ℝ) < (hs_fin.toFinset.card : ℝ) := by
    exact_mod_cast card_toFinset_pos hs_fin hgen
  let u : ℕ → ℝ := fun n ↦ markovKernelPow (cayleyWeight S) (2 * n) 1 1
  let c₁' : ℝ := c₁ * (2 : ℝ) ^ (-d / 2)
  let c₂' : ℝ := c₂ * (2 : ℝ) ^ (-d / 2)
  have hc₁' : 0 < c₁' := by positivity
  have hc₂' : 0 < c₂' := by positivity
  have hu_bd : ∀ n : ℕ, 1 ≤ n → c₁' * (n : ℝ) ^ (-d / 2) ≤ u n ∧ u n ≤ c₂' * (n : ℝ) ^ (-d / 2) :=
    fun n hn ↦ by
      have h2n : 1 ≤ 2 * n := by omega
      have hp := hbd (2 * n) h2n
      have hrpow : ((2 * n : ℕ) : ℝ) ^ (-d / 2) = (2 : ℝ) ^ (-d / 2) * (n : ℝ) ^ (-d / 2) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
      rw [hrpow] at hp
      exact ⟨by dsimp only [u, c₁']; linarith, by dsimp only [u, c₂']; linarith⟩
  have hc_le : c₁' ≤ c₂' := by
    have h1n := hu_bd 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1n
    linarith
  let lam : ℝ := c₁' / (2 * c₂')
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  let κ : ℝ := (128 * (hs_fin.toFinset.card : ℝ) * (1 + (hs_fin.toFinset.card : ℝ)) ^ 2)⁻¹
  have hκ_pos : 0 < κ := by positivity
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 / d) := Real.one_lt_rpow one_lt_two (by positivity)
  let c₃ : ℝ := Real.sqrt (κ * lam * ((2 : ℝ) ^ (2 / d) - 1))
  have hc₃_pos : 0 < c₃ := Real.sqrt_pos.mpr (mul_pos (mul_pos hκ_pos hlam_pos) (by linarith))
  have hinv_ge : ∀ (m r : ℕ), 1 ≤ m → (r : ℝ) < c₃ * Real.sqrt (m : ℝ) →
      Group.wordGrowth hs_fin.toFinset r < Nat.ceil (4 / (lam * u m)) := by
    intro m r hm hr_lt
    by_contra hnot
    push Not at hnot
    have hVge : Nat.ceil (4 / (lam * u m)) ≤ Group.wordGrowth hs_fin.toFinset r := hnot
    have hum_pos : 0 < u m := lt_of_lt_of_le (mul_pos hc₁' (Real.rpow_pos_of_pos
      (by exact_mod_cast hm) _)) (hu_bd m hm).1
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      subst hr_eq
      rw [Group.wordGrowth_zero] at hVge
      have hum_le1 : u m ≤ 1 := by
        have hstd := isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen
        have htsum := markovKernelPow_tsum_eq_one hstd.isWeightedGraph
          hstd.hasControlledWeights (2 * m) 1
        have hsumm : Summable (fun y ↦ markovKernelPow (cayleyWeight S) (2 * m) 1 y) :=
          summable_of_hasFiniteSupport
            (finite_support_markovKernelPow hstd.isWeightedGraph
              hstd.hasControlledWeights (2 * m) 1)
        exact le_trans (hsumm.le_tsum 1 fun y _ ↦
          markovKernelPow_nonneg hstd.isWeightedGraph (2 * m) 1 y) htsum.le
      have hgt1 : (1 : ℝ) < 4 / (lam * u m) := by
        rw [one_lt_div (mul_pos hlam_pos hum_pos)]
        nlinarith
      have hceil_ge2 : 2 ≤ Nat.ceil (4 / (lam * u m)) := by
        have h1lt : (1 : ℝ) < (Nat.ceil (4 / (lam * u m)) : ℝ) :=
          lt_of_lt_of_le hgt1 (Nat.le_ceil _)
        exact_mod_cast h1lt
      omega
    have hex_drop : ∃ k : ℕ, u (m + k) ≤ lam * u m := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((c₂' / (lam * u m)) ^ (2 / d))
      refine ⟨N₀ + 1, ?_⟩
      have hge1 : 1 ≤ m + (N₀ + 1) := by omega
      have hN₀_lt : (c₂' / (lam * u m)) ^ (2 / d) < ((m + (N₀ + 1) : ℕ) : ℝ) := by
        have h1 : (N₀ : ℝ) < ((m + (N₀ + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N₀ < m + (N₀ + 1))
        linarith
      have hpow : c₂' / (lam * u m) < ((m + (N₀ + 1) : ℕ) : ℝ) ^ (d / 2) := by
        have h1 := Real.rpow_lt_rpow (by positivity) hN₀_lt (by positivity : 0 < d / 2)
        rwa [← Real.rpow_mul (by positivity), show (2 / d) * (d / 2) = 1 by field_simp [hd.ne'],
          Real.rpow_one] at h1
      have hup := (hu_bd (m + (N₀ + 1)) hge1).2
      have hmn_pos : (0 : ℝ) < ((m + (N₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hge1
      have hneg : ((m + (N₀ + 1) : ℕ) : ℝ) ^ (-d / 2) =
          (((m + (N₀ + 1) : ℕ) : ℝ) ^ (d / 2))⁻¹ := by
        rw [show (-d / 2 : ℝ) = -(d / 2) by ring, Real.rpow_neg hmn_pos.le]
      rw [hneg] at hup
      have hmul : c₂' < ((m + (N₀ + 1) : ℕ) : ℝ) ^ (d / 2) * (lam * u m) :=
        (div_lt_iff₀ (mul_pos hlam_pos hum_pos)).mp hpow
      have hdiv : c₂' * (((m + (N₀ + 1) : ℕ) : ℝ) ^ (d / 2))⁻¹ < lam * u m := by
        rw [← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hmn_pos _)]
        linarith
      linarith
    let k₀ : ℕ := Nat.find hex_drop
    have hk₀_spec : u (m + k₀) ≤ lam * u m := Nat.find_spec hex_drop
    have hk₀_min : ∀ j < k₀, lam * u m < u (m + j) := fun j hj ↦
      not_le.mp (Nat.find_min hex_drop hj)
    have hstep_each : ∀ j < k₀, κ * (lam * u m) / (r : ℝ) ^ 2 ≤ u (m + j) - u (m + j + 1) := by
      intro j hj
      have huj_gt : lam * u m < u (m + j) := hk₀_min j hj
      have hceil_le : Nat.ceil (4 / u (m + j)) ≤ Nat.ceil (4 / (lam * u m)) :=
        Nat.ceil_mono (div_le_div_of_nonneg_left (by norm_num) (mul_pos hlam_pos hum_pos) huj_gt.le)
      have hdrop := returnProb_step_drop hs_fin h1 hs_symm hgen (m + j) r hr1
        (hceil_le.trans hVge)
      have h1 : κ * (lam * u m) / (r : ℝ) ^ 2 ≤ κ * u (m + j) / (r : ℝ) ^ 2 := by
        gcongr
      exact h1.trans hdrop
    have htel : (k₀ : ℝ) * (κ * (lam * u m) / (r : ℝ) ^ 2) ≤ u m := by
      have hsum_le : ∑ j ∈ Finset.range k₀, (κ * (lam * u m) / (r : ℝ) ^ 2) ≤
          ∑ j ∈ Finset.range k₀, (u (m + j) - u (m + j + 1)) :=
        Finset.sum_le_sum fun j hj ↦ hstep_each j (Finset.mem_range.mp hj)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      have htel_eq : ∑ j ∈ Finset.range k₀, (u (m + j) - u (m + j + 1)) = u m - u (m + k₀) := by
        have h := Finset.sum_range_sub' (fun j ↦ u (m + j)) k₀
        simpa [Nat.add_assoc] using h
      have hstd := isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen
      have hu_nn : 0 ≤ u (m + k₀) := markovKernelPow_nonneg hstd.isWeightedGraph _ 1 1
      linarith
    have hk₀_lb : ((2 : ℝ) ^ (2 / d) - 1) * (m : ℝ) ≤ (k₀ : ℝ) := by
      have hge1 : 1 ≤ m + k₀ := by omega
      have hlo := (hu_bd (m + k₀) hge1).1
      have hhi := (hu_bd m hm).2
      have hcmp : c₁' * ((m + k₀ : ℕ) : ℝ) ^ (-d / 2) ≤ (c₁' / 2) * (m : ℝ) ^ (-d / 2) := by
        have hlam_mul : lam * c₂' = c₁' / 2 := by dsimp only [lam]; field_simp [hc₂'.ne']
        calc c₁' * ((m + k₀ : ℕ) : ℝ) ^ (-d / 2)
            ≤ u (m + k₀) := hlo
          _ ≤ lam * u m := hk₀_spec
          _ ≤ lam * (c₂' * (m : ℝ) ^ (-d / 2)) := mul_le_mul_of_nonneg_left hhi hlam_pos.le
          _ = (c₁' / 2) * (m : ℝ) ^ (-d / 2) := by rw [← mul_assoc, hlam_mul]
      have hmk_pos : (0 : ℝ) < ((m + k₀ : ℕ) : ℝ) := by exact_mod_cast hge1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hneg_le : ((m + k₀ : ℕ) : ℝ) ^ (-d / 2) ≤ (1 / 2) * (m : ℝ) ^ (-d / 2) := by
        nlinarith
      rw [show (-d / 2 : ℝ) = -(d / 2) by ring, Real.rpow_neg hmk_pos.le,
        Real.rpow_neg hm_pos.le] at hneg_le
      have hpow_ge : 2 * (m : ℝ) ^ (d / 2) ≤ ((m + k₀ : ℕ) : ℝ) ^ (d / 2) := by
        have h1 := mul_le_mul_of_nonneg_left hneg_le
          (mul_pos (Real.rpow_pos_of_pos hmk_pos (d / 2))
            (Real.rpow_pos_of_pos hm_pos (d / 2))).le
        have hL : ((m + k₀ : ℕ) : ℝ) ^ (d / 2) * (m : ℝ) ^ (d / 2) *
            (((m + k₀ : ℕ) : ℝ) ^ (d / 2))⁻¹ = (m : ℝ) ^ (d / 2) := by
          field_simp [(Real.rpow_pos_of_pos hmk_pos (d / 2)).ne']
        have hR : ((m + k₀ : ℕ) : ℝ) ^ (d / 2) * (m : ℝ) ^ (d / 2) *
            (1 / 2 * ((m : ℝ) ^ (d / 2))⁻¹) = ((m + k₀ : ℕ) : ℝ) ^ (d / 2) / 2 := by
          field_simp [(Real.rpow_pos_of_pos hm_pos (d / 2)).ne']
        linarith
      have hraise := Real.rpow_le_rpow (by positivity) hpow_ge (by positivity : 0 ≤ 2 / d)
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hmk_pos.le,
        show (d / 2) * (2 / d) = 1 by field_simp [hd.ne'], Real.rpow_one, Real.rpow_one,
        Nat.cast_add] at hraise
      linarith
    have hr_sq_ge : c₃ ^ 2 * (m : ℝ) ≤ (r : ℝ) ^ 2 := by
      have h1 : κ * lam * (k₀ : ℝ) ≤ (r : ℝ) ^ 2 := by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hmul := mul_le_mul_of_nonneg_right htel (sq_nonneg (r : ℝ))
        have hL : (k₀ : ℝ) * (κ * (lam * u m) / (r : ℝ) ^ 2) * (r : ℝ) ^ 2 =
            u m * (κ * lam * (k₀ : ℝ)) := by field_simp [hr_pos.ne']
        rw [hL] at hmul
        exact le_of_mul_le_mul_left hmul hum_pos
      have hc3_sq : c₃ ^ 2 = κ * lam * ((2 : ℝ) ^ (2 / d) - 1) :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg hκ_pos.le hlam_pos.le) (by linarith))
      rw [hc3_sq]
      calc κ * lam * ((2 : ℝ) ^ (2 / d) - 1) * (m : ℝ)
          = κ * lam * (((2 : ℝ) ^ (2 / d) - 1) * (m : ℝ)) := by ring
        _ ≤ κ * lam * (k₀ : ℝ) := mul_le_mul_of_nonneg_left hk₀_lb (by positivity)
        _ ≤ (r : ℝ) ^ 2 := h1
    have hlt_sq : (r : ℝ) ^ 2 < c₃ ^ 2 * (m : ℝ) := by
      have h1 := pow_lt_pow_left₀ hr_lt (Nat.cast_nonneg r) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at h1
    linarith
  let A_const : ℝ := (2 / c₃ + 1) ^ 2
  have hA_pos : 0 < A_const := by positivity
  refine ⟨4 / (lam * c₁') * A_const ^ (d / 2) + 1, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let m : ℕ := Nat.ceil (((N + 1 : ℕ) : ℝ) / c₃) ^ 2
  have hm_ge : (((N + 1 : ℕ) : ℝ) / c₃) ^ 2 ≤ (m : ℝ) := by
    have h1 : (((N + 1 : ℕ) : ℝ) / c₃) ≤ (Nat.ceil (((N + 1 : ℕ) : ℝ) / c₃) : ℝ) := Nat.le_ceil _
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    exact_mod_cast h2
  have hm1 : 1 ≤ m := by
    have hpos : (0 : ℝ) < (((N + 1 : ℕ) : ℝ) / c₃) ^ 2 := by positivity
    have hlt : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hpos hm_ge
    exact_mod_cast hlt
  have hN_lt : (N : ℝ) < c₃ * Real.sqrt (m : ℝ) := by
    have hsq : ((N + 1 : ℕ) : ℝ) / c₃ ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ) / c₃)]
      exact Real.sqrt_le_sqrt hm_ge
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) * c₃ := (div_le_iff₀ hc₃_pos).mp hsq
    push_cast at h1
    linarith
  have hVlt : Group.wordGrowth hs_fin.toFinset N < Nat.ceil (4 / (lam * u m)) :=
    hinv_ge m N hm1 hN_lt
  have hV_real : (Group.wordGrowth hs_fin.toFinset N : ℝ) ≤ 4 / (lam * u m) + 1 := by
    have h1 : (Group.wordGrowth hs_fin.toFinset N : ℝ) ≤ (Nat.ceil (4 / (lam * u m)) : ℝ) := by
      exact_mod_cast hVlt.le
    have hum_pos : 0 < u m := lt_of_lt_of_le (mul_pos hc₁' (Real.rpow_pos_of_pos
      (by exact_mod_cast hm1) _)) (hu_bd m hm1).1
    have h2 : (Nat.ceil (4 / (lam * u m)) : ℝ) < 4 / (lam * u m) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm_le : (m : ℝ) ≤ A_const * (N : ℝ) ^ 2 := by
    have hceil_le : (Nat.ceil (((N + 1 : ℕ) : ℝ) / c₃) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / c₃ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hle1 : ((N + 1 : ℕ) : ℝ) / c₃ + 1 ≤ (2 / c₃ + 1) * (N : ℝ) := by
      have : ((N + 1 : ℕ) : ℝ) / c₃ ≤ (2 / c₃) * (N : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hN1_le hc₃_pos.le
      nlinarith
    have hsq : (m : ℝ) ≤ ((2 / c₃ + 1) * (N : ℝ)) ^ 2 := by
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hceil_le.trans hle1) 2
      exact_mod_cast h2
    simpa only [A_const, mul_pow] using hsq
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hu_inv : 4 / (lam * u m) ≤ 4 / (lam * c₁') * (m : ℝ) ^ (d / 2) := by
    have hlo := (hu_bd m hm1).1
    rw [show (-d / 2 : ℝ) = -(d / 2) by ring, Real.rpow_neg hm_pos.le] at hlo
    have hmul : lam * (c₁' * ((m : ℝ) ^ (d / 2))⁻¹) ≤ lam * u m :=
      mul_le_mul_of_nonneg_left hlo hlam_pos.le
    calc 4 / (lam * u m)
        ≤ 4 / (lam * (c₁' * ((m : ℝ) ^ (d / 2))⁻¹)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hmul
      _ = 4 / (lam * c₁') * (m : ℝ) ^ (d / 2) := by
          field_simp [hlam_pos.ne', hc₁'.ne', (Real.rpow_pos_of_pos hm_pos (d / 2)).ne']
  have h1_le_Nd : (1 : ℝ) ≤ (N : ℝ) ^ d := Real.one_le_rpow hN1 hd.le
  calc (Group.wordGrowth hs_fin.toFinset N : ℝ)
      ≤ 4 / (lam * c₁') * (m : ℝ) ^ (d / 2) + 1 := by linarith
    _ ≤ 4 / (lam * c₁') * (A_const * (N : ℝ) ^ 2) ^ (d / 2) + (N : ℝ) ^ d := by
        gcongr
    _ = (4 / (lam * c₁') * A_const ^ (d / 2) + 1) * (N : ℝ) ^ d := by
        rw [Real.mul_rpow hA_pos.le (sq_nonneg _),
          show ((N : ℝ) ^ 2) ^ (d / 2) = (N : ℝ) ^ d by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le]
            congr 1; norm_num; ring]
        ring

end UpperWordGrowth

end

end PaperLib.ProbabilityTheory.WeightedGraphWalk
