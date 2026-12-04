/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.SpherePacking.LowDimOptimality
public import PaperLib.LinearAlgebra.IntegralLattice.RootVector
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Covolume

/-!
# Center Density of Euclidean Realizations of Integral Lattices

This module bridges the abstract integral-lattice API (`TauCeti.IntegralLattice`) with Euclidean
sphere-packing center density (`ZLattice.centerDensity` from
`PaperLib.Geometry.SpherePacking.LowDimOptimality`):

1. **Euclidean scaling invariance**: `ZLattice.minNorm_smul` (`minNorm (c • L) = |c| * minNorm L`)
   and `ZLattice.centerDensity_smul_eq` (`centerDensity (c • L) = centerDensity L` for all `c ≠ 0`
   on discrete full-rank lattices `L ≤ EuclideanSpace ℝ (Fin n)`).
2. **Minimum norm and center density of realized integral lattices**: for any positive
   semidefinite nondegenerate `L : IntegralLattice V` realized in `EuclideanSpace ℝ (Fin n)` by
   `φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n)` with `⟪φ x, φ y⟫_ℝ = L.integralForm x y` and
   `span ℝ (range φ) = ⊤`:
   * `ZLattice.minNorm_range_eq_sqrt_minimum`: `minNorm (range φ) = √(L.minimum : ℝ)`,
   * `ZLattice.centerDensity_range_eq`: `centerDensity (range φ) = (√(L.minimum : ℝ) / 2) ^ n /
     √(L.discriminant : ℝ)`,
   * `ZLattice.centerDensity_range_sq_eq`: `centerDensity (range φ) ^ 2 = ((L.minimum : ℝ) / 4) ^ n
     / (L.discriminant : ℝ)`.
3. **Discriminant lower bounds from center-density bounds**:
   * `TauCeti.IntegralLattice.IsPosDef.pow_le_discriminant_mul_of_centerDensity_le` and
     `..._of_forall_centerDensity_le`: if `centerDensity ≤ δ`, then
     `((L.minimum : ℝ) / 4) ^ n ≤ δ ^ 2 * L.discriminant`.
   * `TauCeti.IntegralLattice.IsPosDef.one_le_discriminant_mul_of_not_hasRoot` and
     `TauCeti.IntegralLattice.IsPosDef.inv_sq_le_discriminant_of_not_hasRoot`: for nontrivial even
     positive definite lattices with no roots (`4 ≤ L.minimum`), `1 ≤ δ ^ 2 * L.discriminant` and
     `(1 / δ) ^ 2 ≤ L.discriminant` (for `0 < δ`).
4. **Concrete witnesses**: `unitLattice (Fin 1)` (center density `1 / 2`), `typeE₈RootLattice`
   (center density `1 / 16`), `leechLattice` (center density `1`), and the `c = 0` failure of
   `centerDensity_smul_eq`.

## Main declarations

* `ZLattice.minNorm_smul`, `ZLattice.centerDensity_smul_eq`.
* `ZLattice.minNorm_range_eq_sqrt_minimum`, `ZLattice.minNorm_range_sq_eq_minimum`,
  `ZLattice.centerDensity_range_eq`, `ZLattice.centerDensity_range_sq_eq`.
* `TauCeti.IntegralLattice.IsPosDef.pow_le_discriminant_mul_of_centerDensity_le`,
  `TauCeti.IntegralLattice.IsPosDef.pow_le_discriminant_mul_of_forall_centerDensity_le`,
  `TauCeti.IntegralLattice.IsPosDef.one_le_discriminant_mul_of_not_hasRoot`,
  `TauCeti.IntegralLattice.IsPosDef.inv_sq_le_discriminant_of_not_hasRoot`.
* `TauCeti.IntegralLattice.minimum_unitLattice_fin_one`,
  `TauCeti.IntegralLattice.centerDensity_unitLattice_fin_one`,
  `TauCeti.IntegralLattice.centerDensity_realization_typeE₈`,
  `TauCeti.IntegralLattice.centerDensity_realization_leech`,
  `ZLattice.not_centerDensity_zero_smul_eq`.
-/

public section

open Module MeasureTheory
open scoped Pointwise InnerProductSpace

namespace ZLattice

/-! ### Scaling behavior of `minNorm` and `centerDensity` -/

/-- Scaling any `ℤ`-submodule `L` of a real normed space by `c` scales `minNorm L` by `|c|`. -/
theorem minNorm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (c : ℝ) :
    minNorm (c • L) = |c| * minNorm L := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, Submodule.zero_eq_bot, minNorm_bot, abs_zero, zero_mul]
  have hcabs : 0 < |c| := abs_pos.mpr hc
  rcases ((L : Set E) \ {0}).eq_empty_or_nonempty with hEmpty | ⟨x₀, hx₀L, hx₀0⟩
  · have hL : L = ⊥ := by
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ by_contra fun hx0 ↦ Set.eq_empty_iff_forall_notMem.mp hEmpty x ⟨hx, hx0⟩,
        fun h ↦ h ▸ L.zero_mem⟩
    have hcL : c • L = ⊥ := by
      ext y
      rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_bot, hL]
      refine ⟨?_, fun hy ↦ ⟨0, Submodule.zero_mem _, by simp [hy]⟩⟩
      rintro ⟨x, hx, rfl⟩
      rw [(Submodule.mem_bot (R := ℤ)).mp hx, smul_zero]
    rw [hcL, hL, minNorm_bot, mul_zero]
  have hS_ne : ((‖·‖) '' ((L : Set E) \ {0})).Nonempty := ⟨‖x₀‖, x₀, ⟨hx₀L, hx₀0⟩, rfl⟩
  have hSc_ne : ((‖·‖) '' (((c • L : Submodule ℤ E) : Set E) \ {0})).Nonempty :=
    ⟨‖c • x₀‖, c • x₀, ⟨Submodule.smul_mem_pointwise_smul x₀ c L hx₀L, smul_ne_zero hc hx₀0⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hcabs, minNorm_def]
    refine le_csInf hS_ne ?_
    rintro _ ⟨x, ⟨hxL, hx0⟩, rfl⟩
    rw [div_le_iff₀' hcabs, ← Real.norm_eq_abs, ← norm_smul]
    exact minNorm_le_norm (Submodule.smul_mem_pointwise_smul x c L hxL) (smul_ne_zero hc hx0)
  · rw [minNorm_def]
    refine le_csInf hSc_ne ?_
    rintro _ ⟨y, ⟨hyL, hy0⟩, rfl⟩
    obtain ⟨x, hxL, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y c L).mp hyL
    have hx0 : x ≠ 0 := fun h ↦ hy0 (by simp [h])
    dsimp only
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (minNorm_le_norm hxL hx0) hcabs.le

/-- `ZLattice.centerDensity` is invariant under nonzero real scaling `c ≠ 0` on any discrete
full-rank lattice `L ≤ EuclideanSpace ℝ (Fin n)`. -/
theorem centerDensity_smul_eq {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ} (hc : c ≠ 0) :
    centerDensity (c • L) = centerDensity L := by
  have : NeZero c := ⟨hc⟩
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hpow : |c| ^ n ≠ 0 := pow_ne_zero n hcabs.ne'
  rw [centerDensity_def, centerDensity_def, minNorm_smul, covolume_smul L volume,
    finrank_euclideanSpace_fin, mul_div_assoc, mul_pow]
  exact mul_div_mul_left _ _ hpow

/-! ### Bridging `TauCeti.IntegralLattice` realizations to `minNorm` and `centerDensity` -/

section RealizationBridge

open TauCeti TauCeti.IntegralLattice

private theorem nontrivial_euclid_fin {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h
    simp at h0⟩

private theorem norm_realization_sq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} {n : ℕ} {φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y) (x : L) :
    ‖φ x‖ ^ 2 = (L.integralNorm x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, hφ x x, ← L.integralNorm_apply]

/-- A realization `φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n)` of a positive semidefinite
nondegenerate integral lattice has Euclidean minimum norm `√(L.minimum : ℝ)`. -/
theorem minNorm_range_eq_sqrt_minimum {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} (hLp : L.IsPosSemidef) [L.IsNondegenerate] {n : ℕ}
    {φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y)
    (hspan : Submodule.span ℝ (Set.range φ) = ⊤) :
    minNorm (LinearMap.range φ) = √(L.minimum : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    have hbot : LinearMap.range φ = ⊥ := Submodule.eq_bot_of_subsingleton
    have hsub : Subsingleton L :=
      Function.Injective.subsingleton (injective_of_inner_eq hφ)
    rw [hbot, minNorm_bot, minimum_eq_zero_of_subsingleton, Nat.cast_zero, Real.sqrt_zero]
  · have := nontrivial_euclid_fin hn
    have := discreteTopology_range hφ
    have : IsZLattice ℝ (LinearMap.range φ) := ⟨by rw [LinearMap.coe_range, hspan]⟩
    have hinj : Function.Injective φ := injective_of_inner_eq hφ
    obtain ⟨x₀, hx₀⟩ := minVector_mem (LinearMap.range φ)
    have hx₀_ne : x₀ ≠ 0 := fun h ↦
      minVector_ne_zero (LinearMap.range φ) (by rw [← hx₀, h, map_zero])
    have : Nontrivial L := nontrivial_of_ne x₀ 0 hx₀_ne
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx0, hxmin⟩ := hLp.exists_ne_zero_integralNorm_eq_minimum
      have hφx0 : φ x ≠ 0 := fun h ↦ hx0 (hinj (by simpa using h))
      have hsq : ‖φ x‖ ^ 2 = (L.minimum : ℝ) := by
        rw [norm_realization_sq hφ x, hxmin, Int.cast_natCast]
      have hnorm : ‖φ x‖ = √(L.minimum : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg (φ x)), hsq]
      exact (minNorm_le_norm (LinearMap.mem_range_self φ x) hφx0).trans_eq hnorm
    · refine Real.sqrt_le_iff.mpr ⟨minNorm_nonneg _, ?_⟩
      have hle : (L.minimum : ℤ) ≤ L.integralNorm x₀ := hLp.minimum_le_integralNorm hx₀_ne
      have hleR : (L.minimum : ℝ) ≤ ‖φ x₀‖ ^ 2 := by
        rw [norm_realization_sq hφ x₀]
        exact_mod_cast hle
      rwa [hx₀, norm_minVector] at hleR

/-- The squared Euclidean minimum norm of a realization `LinearMap.range φ` equals
`(L.minimum : ℝ)`. -/
theorem minNorm_range_sq_eq_minimum {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} (hLp : L.IsPosSemidef) [L.IsNondegenerate] {n : ℕ}
    {φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y)
    (hspan : Submodule.span ℝ (Set.range φ) = ⊤) :
    minNorm (LinearMap.range φ) ^ 2 = (L.minimum : ℝ) := by
  rw [minNorm_range_eq_sqrt_minimum hLp hφ hspan, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Center density of a Euclidean realization `LinearMap.range φ` of a positive semidefinite
nondegenerate integral lattice `L`: `(√(L.minimum : ℝ) / 2) ^ n / √(L.discriminant : ℝ)`. -/
theorem centerDensity_range_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} (hLp : L.IsPosSemidef) [L.IsNondegenerate] {n : ℕ}
    {φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y)
    (hspan : Submodule.span ℝ (Set.range φ) = ⊤) :
    centerDensity (LinearMap.range φ) =
      (√(L.minimum : ℝ) / 2) ^ n / √(L.discriminant : ℝ) := by
  rw [centerDensity_def, minNorm_range_eq_sqrt_minimum hLp hφ hspan,
    covolume_range_eq_sqrt_discriminant hφ hspan]

/-- Squared center density identity for a Euclidean realization `LinearMap.range φ`:
`centerDensity (range φ) ^ 2 = ((L.minimum : ℝ) / 4) ^ n / (L.discriminant : ℝ)`. -/
theorem centerDensity_range_sq_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} (hLp : L.IsPosSemidef) [L.IsNondegenerate] {n : ℕ}
    {φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y)
    (hspan : Submodule.span ℝ (Set.range φ) = ⊤) :
    centerDensity (LinearMap.range φ) ^ 2 =
      ((L.minimum : ℝ) / 4) ^ n / (L.discriminant : ℝ) := by
  rw [centerDensity_range_eq hLp hφ hspan, div_pow, ← pow_mul, mul_comm n 2, pow_mul, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

end RealizationBridge

end ZLattice

namespace TauCeti.IntegralLattice

/-! ### Discriminant lower bounds from sphere-packing center-density bounds -/

section Bounds

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- If a Euclidean realization of a positive definite lattice `L` in `ℝⁿ` has center density
at most `δ`, then `((L.minimum : ℝ) / 4) ^ n ≤ δ ^ 2 * L.discriminant`. -/
theorem IsPosDef.pow_le_discriminant_mul_of_centerDensity_le {L : IntegralLattice V}
    (hL : L.IsPosDef) {n : ℕ} {φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y)
    (hspan : Submodule.span ℝ (Set.range φ) = ⊤) {δ : ℝ}
    (hdens : ZLattice.centerDensity (LinearMap.range φ) ≤ δ) :
    ((L.minimum : ℝ) / 4) ^ n ≤ δ ^ 2 * (L.discriminant : ℝ) := by
  have : L.IsNondegenerate := ⟨(L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hL).2⟩
  have hdetPos : (0 : ℤ) < L.determinant := hL.determinant_pos
  have hdiscPos : (0 : ℝ) < (L.discriminant : ℝ) := by
    rw [discriminant_def]
    exact_mod_cast Int.natAbs_pos.mpr hdetPos.ne'
  have hsq : ZLattice.centerDensity (LinearMap.range φ) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (ZLattice.centerDensity_nonneg _) hdens 2
  rw [ZLattice.centerDensity_range_sq_eq hL.isPosSemidef hφ hspan, div_le_iff₀ hdiscPos] at hsq
  exact hsq

/-- Realization-free version: if every discrete full-rank lattice in `ℝ^(rank L)` has center
density at most `δ`, then `((L.minimum : ℝ) / 4) ^ (rank L) ≤ δ ^ 2 * L.discriminant`. -/
theorem IsPosDef.pow_le_discriminant_mul_of_forall_centerDensity_le {L : IntegralLattice V}
    (hL : L.IsPosDef) {δ : ℝ}
    (hbound : ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ L))))
      [DiscreteTopology M] [IsZLattice ℝ M], ZLattice.centerDensity M ≤ δ) :
    ((L.minimum : ℝ) / 4) ^ (Module.finrank ℤ L) ≤ δ ^ 2 * (L.discriminant : ℝ) := by
  have : L.IsNondegenerate := ⟨(L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hL).2⟩
  obtain ⟨φ, hφ, hspan⟩ := hL.exists_realization
  have := discreteTopology_range hφ
  have : IsZLattice ℝ (LinearMap.range φ) := ⟨by rw [LinearMap.coe_range, hspan]⟩
  exact hL.pow_le_discriminant_mul_of_centerDensity_le hφ hspan (hbound (LinearMap.range φ))

/-- For a nontrivial even positive definite lattice `L` with **no roots** (`4 ≤ L.minimum`), an
upper bound `δ` on center densities in dimension `rank L` forces
`1 ≤ δ ^ 2 * L.discriminant`. -/
theorem IsPosDef.one_le_discriminant_mul_of_not_hasRoot {L : IntegralLattice V}
    (hLp : L.IsPosDef) (hLe : L.IsEven) [Nontrivial L]
    (hno : ¬ PaperLib.LinearAlgebra.IntegralLattice.HasRoot L) {δ : ℝ}
    (hbound : ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ L))))
      [DiscreteTopology M] [IsZLattice ℝ M], ZLattice.centerDensity M ≤ δ) :
    1 ≤ δ ^ 2 * (L.discriminant : ℝ) := by
  have h4 : (4 : ℝ) ≤ L.minimum := by
    exact_mod_cast
      PaperLib.LinearAlgebra.IntegralLattice.IsPosDef.four_le_minimum_of_not_hasRoot hLp hLe hno
  have h1 : (1 : ℝ) ≤ (L.minimum : ℝ) / 4 := by linarith
  exact (one_le_pow₀ h1).trans (hLp.pow_le_discriminant_mul_of_forall_centerDensity_le hbound)

/-- Equivalent discriminant lower bound `(1 / δ) ^ 2 ≤ L.discriminant` when `0 < δ`. -/
theorem IsPosDef.inv_sq_le_discriminant_of_not_hasRoot {L : IntegralLattice V}
    (hLp : L.IsPosDef) (hLe : L.IsEven) [Nontrivial L]
    (hno : ¬ PaperLib.LinearAlgebra.IntegralLattice.HasRoot L)
    {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ L))))
      [DiscreteTopology M] [IsZLattice ℝ M], ZLattice.centerDensity M ≤ δ) :
    (1 / δ) ^ 2 ≤ (L.discriminant : ℝ) := by
  have h1 := hLp.one_le_discriminant_mul_of_not_hasRoot hLe hno hbound
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [one_div, inv_pow, inv_le_iff_one_le_mul₀' hδ2]
  exact h1

end Bounds

/-! ### Concrete sphere-packing density witnesses -/

section Witnesses

/-- The rank-`1` unit lattice `ℤ` has minimum `1`. -/
theorem minimum_unitLattice_fin_one : (unitLattice (Fin 1)).minimum = 1 := by
  have hmem : Pi.single (0 : Fin 1) (1 : ℚ) ∈ (unitLattice (Fin 1)).carrier :=
    single_one_mem_unitLattice_carrier (Fin 1) 0
  let e₀ : unitLattice (Fin 1) := ⟨_, hmem⟩
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : unitLattice (Fin 1) ↦ (z : Fin 1 → ℚ) 0) h0
    simp [e₀] at h
  have : Nontrivial (unitLattice (Fin 1)) := nontrivial_of_ne e₀ 0 he₀_ne
  have he₀_norm : (unitLattice (Fin 1)).integralNorm e₀ = 1 := by
    have hq : ((unitLattice (Fin 1)).integralNorm e₀ : ℚ) = 1 := by
      rw [integralNorm_cast, unitLattice_norm_apply]
      simp [e₀]
    exact_mod_cast hq
  have hpos := (isPosDef_unitLattice (Fin 1)).minimum_pos
  have hle := (isPosDef_unitLattice (Fin 1)).isPosSemidef.minimum_le_integralNorm he₀_ne
  rw [he₀_norm] at hle
  omega

/-- Any Euclidean realization of `unitLattice (Fin 1)` has center density `1 / 2`. -/
theorem centerDensity_unitLattice_fin_one {φ : unitLattice (Fin 1) →ₗ[ℤ] EuclideanSpace ℝ (Fin 1)}
    (hφ : ∀ x y : unitLattice (Fin 1), ⟪φ x, φ y⟫_ℝ = (unitLattice (Fin 1)).integralForm x y)
    (hspan : Submodule.span ℝ (Set.range φ) = ⊤) :
    ZLattice.centerDensity (LinearMap.range φ) = 1 / 2 := by
  rw [ZLattice.centerDensity_range_eq (isPosDef_unitLattice (Fin 1)).isPosSemidef hφ hspan,
    minimum_unitLattice_fin_one, unitLattice_discriminant]
  norm_num

/-- Every Euclidean realization of `typeE₈RootLattice` in `ℝ⁸` has center density `1 / 16`. -/
theorem centerDensity_realization_typeE₈
    {φ : typeE₈RootLattice →ₗ[ℤ] EuclideanSpace ℝ (Fin 8)}
    (hφ : ∀ x y : typeE₈RootLattice, ⟪φ x, φ y⟫_ℝ = typeE₈RootLattice.integralForm x y)
    (hspan : Submodule.span ℝ (Set.range φ) = ⊤) :
    ZLattice.centerDensity (LinearMap.range φ) = 1 / 16 := by
  have hsq : ZLattice.centerDensity (LinearMap.range φ) ^ 2 = (1 / 16 : ℝ) ^ 2 := by
    rw [ZLattice.centerDensity_range_sq_eq isPosDef_typeE₈RootLattice.isPosSemidef hφ hspan,
      minimum_typeE₈RootLattice, discriminant_typeE₈RootLattice]
    norm_num
  have hnn : 0 ≤ ZLattice.centerDensity (LinearMap.range φ) :=
    ZLattice.centerDensity_nonneg _
  exact (sq_eq_sq₀ hnn (by norm_num)).mp hsq

/-- Every Euclidean realization of `leechLattice` in `ℝ²⁴` has center density `1`. -/
theorem centerDensity_realization_leech
    {φ : leechLattice →ₗ[ℤ] EuclideanSpace ℝ (Fin 24)}
    (hφ : ∀ x y : leechLattice, ⟪φ x, φ y⟫_ℝ = leechLattice.integralForm x y)
    (hspan : Submodule.span ℝ (Set.range φ) = ⊤) :
    ZLattice.centerDensity (LinearMap.range φ) = 1 := by
  have hsq : ZLattice.centerDensity (LinearMap.range φ) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [ZLattice.centerDensity_range_sq_eq isPosDef_leechLattice.isPosSemidef hφ hspan,
      minimum_leechLattice, discriminant_leechLattice]
    norm_num
  have hnn : 0 ≤ ZLattice.centerDensity (LinearMap.range φ) :=
    ZLattice.centerDensity_nonneg _
  exact (sq_eq_sq₀ hnn zero_le_one).mp hsq

end Witnesses

end TauCeti.IntegralLattice

namespace ZLattice

/-- Negative sharpness witness: on `ℤ¹ ≤ ℝ¹`, scaling by `c = 0` collapses the lattice to `⊥`
with center density `0`, whereas the original lattice has positive center density (`1 / 2`). -/
theorem not_centerDensity_zero_smul_eq :
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) :=
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 1) ℝ))
    centerDensity ((0 : ℝ) • L) ≠ centerDensity L := by
  dsimp only
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) :=
    Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 1) ℝ))
  have hUni := isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin 1) ℝ)
  have : DiscreteTopology L := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hUni.span_eq_top⟩
  have hpos : 0 < centerDensity L := centerDensity_pos Nat.one_pos L
  rw [zero_smul, Submodule.zero_eq_bot, centerDensity_bot_succ]
  exact hpos.ne

end ZLattice
