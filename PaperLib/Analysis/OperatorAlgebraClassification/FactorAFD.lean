/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFDMatrix
public import PaperLib.Analysis.OperatorAlgebraClassification.AFDStructure
public import PaperLib.Analysis.OperatorAlgebraClassification.DyadicTower
public import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.SpatialDecomposition
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Approximate Finite-Dimensionality of Injective Type $\mathrm{II}$ Factors

This module proves approximate finite-dimensionality (`VonNeumannAlgebra.IsAFD`) for separable
injective Type $\mathrm{II}_1$ and Type $\mathrm{II}_\infty$ factors:
* `VonNeumannAlgebra.IsAFD.of_isTypeII1Factor`
* `VonNeumannAlgebra.IsAFD.of_isTypeIIInftyFactor`
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section FactorIIAFD

private lemma commutant_dyadic_eq_commutant_rep
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : A →L[ℂ] K)
    (hπ_norm : ∀ a : A, ‖π a‖ ≤ ‖a‖)
    (hπ_apply : ∀ a b : A, π a (ι b) = ι (a * b))
    (hmr : ∀ a b : A, ‖ι (a * b)‖ ≤ ‖ι a‖ * ‖b‖)
    (hdense_ι : DenseRange ι)
    (E : ∀ k : ℕ, Fin (2 ^ k) → Fin (2 ^ k) → A)
    (hce : ∀ (k : ℕ) (a : A), ∃ X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
      ‖matrixUnitsMap (E k) X‖ ≤ ‖a‖ ∧
      ∀ Y : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
        ‖ι (a - matrixUnitsMap (E k) X)‖ ≤ ‖ι (a - matrixUnitsMap (E k) Y)‖)
    (hdense_E : Dense (⋃ k : ℕ, Set.range
      (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦ ι (matrixUnitsMap (E k) X)))) :
    (⋃ k : ℕ, Set.range
      (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
        π (matrixUnitsMap (E k) X))).centralizer =
      (π.range : Set (K →L[ℂ] K)).centralizer := by
  let S_dyad : Set (K →L[ℂ] K) :=
    ⋃ k : ℕ, Set.range
      (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦ π (matrixUnitsMap (E k) X))
  refine Set.Subset.antisymm ?_ (Set.centralizer_subset ?_)
  · intro T hT
    rw [Set.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    apply ContinuousLinearMap.ext
    have heq : ((π a * T : K →L[ℂ] K) : K → K) = ((T * π a : K →L[ℂ] K) : K → K) := by
      refine hdense_ι.equalizer (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) (funext fun b ↦ ?_)
      change π a (T (ι b)) = T (π a (ι b))
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      set δ' : ℝ := ε / (3 * (2 * ‖a‖ + 1))
      have hδ'_pos : 0 < δ' := div_pos hε (by positivity)
      obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp hdense_ι (T (ι b)) δ' hδ'_pos
      have hc' : ‖T (ι b) - ι c‖ < δ' := by rwa [dist_eq_norm] at hc
      set δ : ℝ := ε / (3 * (‖T‖ * ‖b‖ + ‖c‖ + 1))
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      obtain ⟨_, hY_ball, hY_mem⟩ := Metric.dense_iff.mp hdense_E (ι a) δ hδ_pos
      obtain ⟨k, Y, rfl⟩ := Set.mem_iUnion.mp hY_mem
      have hY_norm : ‖ι (a - matrixUnitsMap (E k) Y)‖ < δ := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, ← map_sub] at hY_ball
        exact hY_ball
      obtain ⟨X, hX_norm, hX_min⟩ := hce k a
      let a_k : A := matrixUnitsMap (E k) X
      have ha_k_ap : ‖ι (a - a_k)‖ < δ := (hX_min Y).trans_lt hY_norm
      have hT_comm : π a_k (T (ι b)) = T (π a_k (ι b)) := by
        have hmem : π a_k ∈ S_dyad := Set.mem_iUnion.mpr ⟨k, X, rfl⟩
        have hcomm := Set.mem_centralizer_iff.mp hT (π a_k) hmem
        exact congrArg (fun L : K →L[ℂ] K ↦ L (ι b)) hcomm
      have hsplit : π a (T (ι b)) - T (π a (ι b)) =
          π (a - a_k) (T (ι b) - ι c) + π (a - a_k) (ι c) - T (π (a - a_k) (ι b)) := by
        simp only [map_sub, sub_apply, hT_comm]
        abel
      rw [hsplit]
      have ht1 : ‖π (a - a_k) (T (ι b) - ι c)‖ ≤ ε / 3 := by
        have hna : ‖π (a - a_k)‖ ≤ 2 * ‖a‖ :=
          (hπ_norm (a - a_k)).trans ((norm_sub_le a a_k).trans (by linarith))
        calc ‖π (a - a_k) (T (ι b) - ι c)‖
            ≤ ‖π (a - a_k)‖ * ‖T (ι b) - ι c‖ := (π (a - a_k)).le_opNorm _
          _ ≤ (2 * ‖a‖) * δ' :=
              mul_le_mul hna hc'.le (norm_nonneg _) (by positivity)
          _ ≤ (2 * ‖a‖ + 1) * δ' :=
              mul_le_mul_of_nonneg_right (by linarith) hδ'_pos.le
          _ = ε / 3 := by dsimp only [δ']; field_simp
      have ht2 : ‖π (a - a_k) (ι c)‖ ≤ ε / 3 := by
        rw [hπ_apply]
        calc ‖ι ((a - a_k) * c)‖
            ≤ ‖ι (a - a_k)‖ * ‖c‖ := hmr (a - a_k) c
          _ ≤ δ * ‖c‖ := mul_le_mul_of_nonneg_right ha_k_ap.le (norm_nonneg _)
          _ ≤ δ * (‖T‖ * ‖b‖ + ‖c‖ + 1) :=
              mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg T, norm_nonneg b]) hδ_pos.le
          _ = ε / 3 := by dsimp only [δ]; field_simp
      have ht3 : ‖T (π (a - a_k) (ι b))‖ ≤ ε / 3 := by
        rw [hπ_apply]
        calc ‖T (ι ((a - a_k) * b))‖
            ≤ ‖T‖ * ‖ι ((a - a_k) * b)‖ := T.le_opNorm _
          _ ≤ ‖T‖ * (‖ι (a - a_k)‖ * ‖b‖) :=
              mul_le_mul_of_nonneg_left (hmr (a - a_k) b) (norm_nonneg _)
          _ = ‖ι (a - a_k)‖ * (‖T‖ * ‖b‖) := by ring
          _ ≤ δ * (‖T‖ * ‖b‖) :=
              mul_le_mul_of_nonneg_right ha_k_ap.le (by positivity)
          _ ≤ δ * (‖T‖ * ‖b‖ + ‖c‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg c]) hδ_pos.le
          _ = ε / 3 := by dsimp only [δ]; field_simp
      have htri1 := norm_sub_le (π (a - a_k) (T (ι b) - ι c) + π (a - a_k) (ι c))
        (T (π (a - a_k) (ι b)))
      have htri2 := norm_add_le (π (a - a_k) (T (ι b) - ι c)) (π (a - a_k) (ι c))
      linarith
    exact congrFun heq
  · intro x hx
    obtain ⟨k, X, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨matrixUnitsMap (E k) X, rfl⟩

private noncomputable def dyadicSubalg
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → A)
    (hE_star : ∀ k i j, star (E k i j) = E k j i)
    (hE_mul : ∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0)
    (hE_sum : ∀ k, ∑ i : Fin (2 ^ k), E k i i = 1) (k : ℕ) :
    StarSubalgebra ℂ (K →L[ℂ] K) where
  carrier :=
    { T | ∃ X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ, π (matrixUnitsMap (E k) X) = T }
  mul_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    refine ⟨X * Y, ?_⟩
    rw [matrixUnitsMap_mul (hE_mul k) X Y, map_mul]
  one_mem' := ⟨1, by rw [matrixUnitsMap_one (E k) (hE_sum k), map_one]⟩
  add_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    refine ⟨X + Y, ?_⟩
    rw [matrixUnitsMap_add (E k) X Y, map_add]
  zero_mem' := ⟨0, by rw [matrixUnitsMap_zero, map_zero]⟩
  algebraMap_mem' := fun c ↦ ⟨c • 1, by
    rw [matrixUnitsMap_smul, matrixUnitsMap_one (E k) (hE_sum k), map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨X, rfl⟩
    refine ⟨Xᴴ, ?_⟩
    rw [matrixUnitsMap_star (hE_star k) X, map_star]

private lemma mem_dyadicSubalg_iff
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → A)
    (hE_star : ∀ k i j, star (E k i j) = E k j i)
    (hE_mul : ∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0)
    (hE_sum : ∀ k, ∑ i : Fin (2 ^ k), E k i i = 1) (k : ℕ) (T : K →L[ℂ] K) :
    T ∈ dyadicSubalg π E hE_star hE_mul hE_sum k ↔
      ∃ X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ, π (matrixUnitsMap (E k) X) = T :=
  Iff.rfl

private lemma dyadicSubalg_mono
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → A)
    (hE_star : ∀ k i j, star (E k i j) = E k j i)
    (hE_mul : ∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0)
    (hE_sum : ∀ k, ∑ i : Fin (2 ^ k), E k i i = 1)
    (hE_compat : ∀ k X,
      matrixUnitsMap (E (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E k) X) :
    Monotone (dyadicSubalg π E hE_star hE_mul hE_sum) := by
  refine monotone_nat_of_le_succ fun k T hT ↦ ?_
  rw [mem_dyadicSubalg_iff] at hT ⊢
  obtain ⟨X, rfl⟩ := hT
  exact ⟨matrixDoubling k X, congrArg π (hE_compat k X)⟩

private lemma finiteDimensional_dyadicSubalg
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → A)
    (hE_star : ∀ k i j, star (E k i j) = E k j i)
    (hE_mul : ∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0)
    (hE_sum : ∀ k, ∑ i : Fin (2 ^ k), E k i i = 1) (k : ℕ) :
    FiniteDimensional ℂ (dyadicSubalg π E hE_star hE_mul hE_sum k) := by
  let S : Set (K →L[ℂ] K) :=
    Set.range (fun ij : Fin (2 ^ k) × Fin (2 ^ k) ↦ π (E k ij.1 ij.2))
  have _ : FiniteDimensional ℂ (Submodule.span ℂ S) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le
    (show (dyadicSubalg π E hE_star hE_mul hE_sum k).toSubalgebra.toSubmodule ≤
      Submodule.span ℂ S from ?_)
  rintro T ⟨X, rfl⟩
  rw [matrixUnitsMap_eq]
  simp only [map_sum, map_smul]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

private lemma iUnion_dyadicSubalg
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → A)
    (hE_star : ∀ k i j, star (E k i j) = E k j i)
    (hE_mul : ∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0)
    (hE_sum : ∀ k, ∑ i : Fin (2 ^ k), E k i i = 1) :
    (⋃ k : ℕ, (dyadicSubalg π E hE_star hE_mul hE_sum k : Set (K →L[ℂ] K))) =
      ⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
        π (matrixUnitsMap (E k) X)) := by
  ext T
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_dyadicSubalg_iff, Set.mem_range]

private noncomputable def gnsRangeVNA
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    VonNeumannAlgebra τ.GNS where
  toStarSubalgebra := τ.gnsStarAlgHom.range
  centralizer_centralizer' := centralizer_centralizer_gnsStarAlgHom_range hfaith happrox

private noncomputable def gnsRangeEquiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    M ≃⋆ₐ[ℂ] gnsRangeVNA hfaith happrox :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨τ.gnsStarAlgHom a, ⟨a, rfl⟩⟩
       map_one' := Subtype.ext (map_one τ.gnsStarAlgHom)
       map_mul' := fun a b ↦ Subtype.ext (map_mul τ.gnsStarAlgHom a b)
       map_zero' := Subtype.ext (map_zero τ.gnsStarAlgHom)
       map_add' := fun a b ↦ Subtype.ext (map_add τ.gnsStarAlgHom a b)
       commutes' := fun c ↦ Subtype.ext (τ.gnsStarAlgHom.commutes c)
       map_star' := fun a ↦ Subtype.ext (map_star τ.gnsStarAlgHom a) } :
      M →⋆ₐ[ℂ] gnsRangeVNA hfaith happrox)
    ⟨fun _ _ h ↦ gnsStarAlgHom_injective hfaith (congrArg Subtype.val h),
     fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

private lemma isAFD_gnsRangeVNA
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M)
    (hE_star : ∀ k i j, star (E k i j) = E k j i)
    (hE_mul : ∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0)
    (hE_sum : ∀ k, ∑ i : Fin (2 ^ k), E k i i = 1)
    (hE_compat : ∀ k X,
      matrixUnitsMap (E (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E k) X)
    (hcomm : (⋃ k : ℕ, Set.range
      (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
        τ.gnsStarAlgHom (matrixUnitsMap (E k) X))).centralizer =
      (τ.gnsStarAlgHom.range : Set (τ.GNS →L[ℂ] τ.GNS)).centralizer) :
    (gnsRangeVNA hfaith happrox).IsAFD := by
  refine ⟨dyadicSubalg τ.gnsStarAlgHom E hE_star hE_mul hE_sum,
    dyadicSubalg_mono τ.gnsStarAlgHom E hE_star hE_mul hE_sum hE_compat,
    finiteDimensional_dyadicSubalg τ.gnsStarAlgHom E hE_star hE_mul hE_sum,
    SetLike.coe_injective ?_⟩
  rw [coe_adjoin_iUnion_starSubalgebra, iUnion_dyadicSubalg, hcomm]
  exact centralizer_centralizer_gnsStarAlgHom_range hfaith happrox

/-- Every separable injective Type $\mathrm{II}_1$ factor is approximately finite-dimensional. -/
theorem IsAFD.of_isTypeII1Factor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    {D : M → ℝ≥0∞} (hT : StarProjection.IsTypeII1Factor M D) :
    M.IsAFD := by
  obtain ⟨τ, hτ, hfaith, hτ_proj, happrox⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hT
  obtain ⟨E, hE_star, hE_mul, hE_sum, hE_compat, hE_dense⟩ :=
    exists_canonical_dyadic_tower hM hT hτ hτ_proj happrox
  have _ : SeparableSpace τ.GNS := separableSpace_gns happrox
  have hcomm := commutant_dyadic_eq_commutant_rep τ.gnsStarAlgHom τ.toGNS
    (fun a ↦ (norm_gnsStarAlgHom hfaith a).le) (gnsStarAlgHom_apply_toGNS τ)
    (norm_toGNS_mul_right_vn hτ) τ.denseRange_toGNS E
    (fun k a ↦ ⟨condExpMatrixCoeff (E k) τ a,
      norm_condExpMatrix_le (by positivity) hτ (hE_star k) (hE_mul k) (hE_sum k) a,
      fun Y ↦ norm_toGNS_sub_condExp_le (by positivity) hτ.map_mul_comm hτ.map_one
        (hE_star k) (hE_mul k) (hE_sum k) a Y⟩)
    hE_dense
  exact (isAFD_gnsRangeVNA hfaith happrox E hE_star hE_mul hE_sum hE_compat hcomm).of_starAlgEquiv
    (gnsRangeEquiv hfaith happrox).symm

/-- Every separable injective Type $\mathrm{II}_\infty$ factor is approximately
finite-dimensional. -/
theorem IsAFD.of_isTypeIIInftyFactor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    {D : M → ℝ≥0∞} (hT : StarProjection.IsTypeIIInftyFactor M D) :
    M.IsAFD := by
  obtain ⟨_, proj, iso, he₀, hDe₀, hcol⟩ :=
    exists_unit_columnPartition_of_isTypeIIInftyFactor hT
  have hproj0 : IsStarProjection (proj 0) := hcol.isStarProjection_proj 0
  have hDproj0 : D (proj 0) = 1 := hcol.proj_zero.symm ▸ hDe₀
  obtain ⟨hsep, _, hinj, hII1⟩ :=
    isInjective_and_isTypeII1Factor_corner_of_dimension_eq_one hM hT hproj0 hDproj0
  have hC_afd : (cornerVonNeumannAlgebra M (proj 0).2 (isStarProjection_coe hproj0)).IsAFD :=
    IsAFD.of_isTypeII1Factor hinj hII1
  have _ : SeparableSpace (Hlp (cornerSubspace (proj 0).1)) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨φ⟩ := starAlgEquiv_lpMatrixVNA_corner M proj iso
    hcol.isStarProjection_proj (fun _ _ hij ↦ hcol.orthog_proj hij) hcol.hasSum_proj
    hcol.star_iso_mul_self hcol.iso_mul_star_self
  exact hC_afd.lpMatrixVNA.of_starAlgEquiv φ.symm

end FactorIIAFD

end VonNeumannAlgebra
