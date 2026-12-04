module

public import PaperLib.Optimization.Robust.RobustCounterpart.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hybrid `ℓ₁ + ℓ∞` and Weighted-Sum `ℓ_p` Norm Balls for Robust Counterparts

Tractable Fenchel–Rockafellar dual and linear-programming reformulations for hybrid polyhedral and
weighted-sum norm uncertainty sets in `PaperLib.Optimization.RobustCounterpart`:

1. **Linearly transformed `ℓ₁ + ℓ∞` hybrid balls**
   `transformedL1LInfBall L ρ = {ξ : ι → ℝ | ‖WithLp.toLp 1 (L⁻¹ *ᵥ ξ)‖ +
     ‖WithLp.toLp ∞ (L⁻¹ *ᵥ ξ)‖ ≤ ρ}`:
   convexity, nonemptiness, zero-radius singleton collapse, compactness, linear-image pullback,
   weak duality `dotProduct_le_l1LInf_dual`, exact Fenchel–Rockafellar dual attainment
   `exists_supportFun_l1LInfUnitBall_eq_max`, and finite linear-programming reformulation
   `supportFun_transformedL1LInfBall_le_iff_exists`.
2. **Intersections of `ℓ₁ + ℓ∞` balls with axis-aligned boxes**
   `transformedL1LInfBall L ρ ∩ Set.boxSet l h`:
   exact infimal-convolution support-function split
   `exists_supportFun_inter_transformedL1LInfBall_boxSet_eq_add` (for `0 ≤ ρ` and full-dimensional
   boxes containing `0`), exact split inequality equivalence
   `supportFun_inter_transformedL1LInfBall_boxSet_le_iff_exists`, and joint finite linear
   programming reformulation `supportFun_inter_transformedL1LInfBall_boxSet_le_iff_lp`.
3. **General weighted sum of `K` norm balls**
   `transformedWeightedSumLpBall ω p L ρ =
     {ξ | ∑ k : Fin K, ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ ξ)‖ ≤ ρ}`:
   membership characterization, convexity for nonnegative weights `0 ≤ ω k` and exponents
   `1 ≤ p k`, zero-membership for `0 ≤ ρ`, and specialization
   `transformedL1LInfBall_eq_weightedSum` at `K = 2`, `ω = ![1, 1]`, `p = ![1, ∞]`.
4. **Nontrivial `Fin 2` witness**:
   `exists_supportFun_l1LInf_witness_fin2` computing the exact support value `4/3` of
   `transformedL1LInfBall 1 2` on `Fin 2 → ℝ` in direction `a = ![1, 1]`.

## Main declarations (in `PaperLib.Optimization.RobustCounterpart`)

- `transformedL1LInfBall`, `mem_transformedL1LInfBall_iff`, `convex_transformedL1LInfBall`,
  `zero_mem_transformedL1LInfBall`, `transformedL1LInfBall_zero_eq_singleton`,
  `isCompact_transformedL1LInfBall`, `transformedL1LInfBall_eq_image`,
  `dotProduct_le_l1LInf_dual`, `exists_supportFun_l1LInfUnitBall_eq_max`,
  `supportFun_transformedL1LInfBall_le_iff_exists`.
- `exists_supportFun_inter_transformedL1LInfBall_boxSet_eq_add`,
  `supportFun_inter_transformedL1LInfBall_boxSet_le_iff_exists`,
  `supportFun_inter_transformedL1LInfBall_boxSet_le_iff_lp`.
- `transformedWeightedSumLpBall`, `mem_transformedWeightedSumLpBall_iff`,
  `convex_transformedWeightedSumLpBall`, `zero_mem_transformedWeightedSumLpBall`,
  `transformedL1LInfBall_eq_weightedSum`.
- `exists_supportFun_l1LInf_witness_fin2`.
-/

public section

open Matrix Set Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Optimization.RobustCounterpart

/-! ### Sum of `ℓ₁` and `ℓ∞` Norm Balls (Hybrid Polyhedral Sets) -/

section SumL1LInfBall

section WithDecidableEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linearly transformed hybrid `ℓ₁ + ℓ∞` polyhedral ball
`{ξ : ι → ℝ | ‖WithLp.toLp 1 (L⁻¹ *ᵥ ξ)‖ + ‖WithLp.toLp ∞ (L⁻¹ *ᵥ ξ)‖ ≤ ρ}`. -/
@[expose] def transformedL1LInfBall (L : Matrix ι ι ℝ) (ρ : ℝ) : Set (ι → ℝ) :=
  {ξ : ι → ℝ | ‖WithLp.toLp 1 (L⁻¹ *ᵥ ξ)‖ + ‖WithLp.toLp ∞ (L⁻¹ *ᵥ ξ)‖ ≤ ρ}

/-- Definitional characterization of membership in `transformedL1LInfBall`. -/
@[simp, grind =] theorem mem_transformedL1LInfBall_iff {L : Matrix ι ι ℝ} {ρ : ℝ} {ξ : ι → ℝ} :
    ξ ∈ transformedL1LInfBall L ρ ↔
      ‖WithLp.toLp 1 (L⁻¹ *ᵥ ξ)‖ + ‖WithLp.toLp ∞ (L⁻¹ *ᵥ ξ)‖ ≤ ρ := Iff.rfl

/-- Convexity of `transformedL1LInfBall L ρ`. -/
theorem convex_transformedL1LInfBall (L : Matrix ι ι ℝ) (ρ : ℝ) :
    Convex ℝ (transformedL1LInfBall L ρ) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_transformedL1LInfBall_iff] at hx hy ⊢
  have hlin : L⁻¹ *ᵥ (a • x + b • y) = a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
  rw [hlin]
  have h1 : ‖WithLp.toLp 1 (a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y))‖ ≤
      a * ‖WithLp.toLp 1 (L⁻¹ *ᵥ x)‖ + b * ‖WithLp.toLp 1 (L⁻¹ *ᵥ y)‖ := by
    change ‖a • WithLp.toLp 1 (L⁻¹ *ᵥ x) + b • WithLp.toLp 1 (L⁻¹ *ᵥ y)‖ ≤ _
    calc ‖a • WithLp.toLp 1 (L⁻¹ *ᵥ x) + b • WithLp.toLp 1 (L⁻¹ *ᵥ y)‖
        ≤ ‖a • WithLp.toLp 1 (L⁻¹ *ᵥ x)‖ + ‖b • WithLp.toLp 1 (L⁻¹ *ᵥ y)‖ := norm_add_le _ _
      _ = a * ‖WithLp.toLp 1 (L⁻¹ *ᵥ x)‖ + b * ‖WithLp.toLp 1 (L⁻¹ *ᵥ y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hinf : ‖WithLp.toLp ∞ (a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y))‖ ≤
      a * ‖WithLp.toLp ∞ (L⁻¹ *ᵥ x)‖ + b * ‖WithLp.toLp ∞ (L⁻¹ *ᵥ y)‖ := by
    change ‖a • WithLp.toLp ∞ (L⁻¹ *ᵥ x) + b • WithLp.toLp ∞ (L⁻¹ *ᵥ y)‖ ≤ _
    calc ‖a • WithLp.toLp ∞ (L⁻¹ *ᵥ x) + b • WithLp.toLp ∞ (L⁻¹ *ᵥ y)‖
        ≤ ‖a • WithLp.toLp ∞ (L⁻¹ *ᵥ x)‖ + ‖b • WithLp.toLp ∞ (L⁻¹ *ᵥ y)‖ := norm_add_le _ _
      _ = a * ‖WithLp.toLp ∞ (L⁻¹ *ᵥ x)‖ + b * ‖WithLp.toLp ∞ (L⁻¹ *ᵥ y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc ‖WithLp.toLp 1 (a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y))‖ +
        ‖WithLp.toLp ∞ (a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y))‖
      ≤ (a * ‖WithLp.toLp 1 (L⁻¹ *ᵥ x)‖ + b * ‖WithLp.toLp 1 (L⁻¹ *ᵥ y)‖) +
          (a * ‖WithLp.toLp ∞ (L⁻¹ *ᵥ x)‖ + b * ‖WithLp.toLp ∞ (L⁻¹ *ᵥ y)‖) := add_le_add h1 hinf
    _ = a * (‖WithLp.toLp 1 (L⁻¹ *ᵥ x)‖ + ‖WithLp.toLp ∞ (L⁻¹ *ᵥ x)‖) +
          b * (‖WithLp.toLp 1 (L⁻¹ *ᵥ y)‖ + ‖WithLp.toLp ∞ (L⁻¹ *ᵥ y)‖) := by ring
    _ ≤ a * ρ + b * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = ρ := by rw [← add_mul, hab, one_mul]

/-- Nonemptiness of `transformedL1LInfBall L ρ` when `0 ≤ ρ` (`0` lies in the set). -/
theorem zero_mem_transformedL1LInfBall {L : Matrix ι ι ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : ι → ℝ) ∈ transformedL1LInfBall L ρ := by
  simpa [mem_transformedL1LInfBall_iff, mulVec_zero, WithLp.toLp_zero] using hρ

/-- At zero radius (`ρ = 0`), a linearly transformed `ℓ₁ + ℓ∞` ball with invertible `L` collapses
to the singleton `{0}`. -/
theorem transformedL1LInfBall_zero_eq_singleton {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    transformedL1LInfBall L 0 = {0} := by
  ext ξ
  simp only [mem_transformedL1LInfBall_iff, mem_singleton_iff]
  constructor
  · intro hξ
    have hnorm0 : ‖WithLp.toLp 1 (L⁻¹ *ᵥ ξ)‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (WithLp.toLp ∞ (L⁻¹ *ᵥ ξ))]) (norm_nonneg _)
    have hinv0 : L⁻¹ *ᵥ ξ = 0 := by
      have h0 : WithLp.toLp 1 (L⁻¹ *ᵥ ξ) = 0 := norm_eq_zero.mp hnorm0
      exact congrArg WithLp.ofLp h0
    calc ξ = L *ᵥ (L⁻¹ *ᵥ ξ) := by rw [mulVec_mulVec, mul_nonsing_inv L hL, one_mulVec]
      _ = 0 := by rw [hinv0, mulVec_zero]
  · rintro rfl
    simp [mulVec_zero, WithLp.toLp_zero]

/-- Compactness of `transformedL1LInfBall L ρ` for invertible `L`. -/
theorem isCompact_transformedL1LInfBall {L : Matrix ι ι ℝ} (hL : IsUnit L.det) (ρ : ℝ) :
    IsCompact (transformedL1LInfBall L ρ) := by
  have hsub : transformedL1LInfBall L ρ ⊆ transformedLpBall 1 L ρ := fun ξ hξ ↦ by
    simp only [mem_transformedL1LInfBall_iff] at hξ
    simp only [mem_transformedLpBall_iff]
    linarith [norm_nonneg (WithLp.toLp ∞ (L⁻¹ *ᵥ ξ))]
  have hclosed : IsClosed (transformedL1LInfBall L ρ) := by
    have hcont1 : Continuous (fun ξ : ι → ℝ ↦ ‖WithLp.toLp 1 (L⁻¹ *ᵥ ξ)‖) :=
      continuous_norm.comp
        ((PiLp.continuous_toLp 1 (fun _ : ι ↦ ℝ)).comp (continuous_mulVec L⁻¹))
    have hcont2 : Continuous (fun ξ : ι → ℝ ↦ ‖WithLp.toLp ∞ (L⁻¹ *ᵥ ξ)‖) :=
      continuous_norm.comp
        ((PiLp.continuous_toLp ∞ (fun _ : ι ↦ ℝ)).comp (continuous_mulVec L⁻¹))
    exact isClosed_le (hcont1.add hcont2) continuous_const
  exact (isCompact_transformedLpBall (p := 1) hL ρ).of_isClosed_subset hclosed hsub

/-- For invertible `L`, `transformedL1LInfBall L ρ` is the linear image of the standard
`ℓ₁ + ℓ∞` ball `{u | ‖u‖₁ + ‖u‖_∞ ≤ ρ}` under `L *ᵥ ·`. -/
theorem transformedL1LInfBall_eq_image {L : Matrix ι ι ℝ} (hL : IsUnit L.det) (ρ : ℝ) :
    transformedL1LInfBall L ρ =
      (fun u ↦ L *ᵥ u) '' {u : ι → ℝ | ‖WithLp.toLp 1 u‖ + ‖WithLp.toLp ∞ u‖ ≤ ρ} := by
  ext ξ
  simp only [mem_transformedL1LInfBall_iff, mem_image, mem_ofPred_eq]
  constructor
  · intro hξ
    refine ⟨L⁻¹ *ᵥ ξ, hξ, ?_⟩
    rw [mulVec_mulVec, mul_nonsing_inv L hL, one_mulVec]
  · rintro ⟨u, hu, rfl⟩
    rwa [mulVec_mulVec, nonsing_inv_mul L hL, one_mulVec]

end WithDecidableEq

section UnitBallDuality

variable {ι : Type*} [Fintype ι]

/-- Helper: every continuous linear functional on `ι → ℝ` is represented by dot product with a
vector `w : ι → ℝ`. -/
private lemma exists_vec_of_strongDual (φ : StrongDual ℝ (ι → ℝ)) :
    ∃ w : ι → ℝ, ∀ x : ι → ℝ, φ x = dotProduct w x := by
  classical
  refine ⟨fun i ↦ φ (Pi.single i 1), fun x ↦ ?_⟩
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp [dotProduct, mul_comm]

/-- Weak duality upper bound for the `ℓ₁ + ℓ∞` ball: for any split `b = w + (b - w)` and any
`u` with `‖u‖₁ + ‖u‖_∞ ≤ ρ`, we have
`b ⬝ᵥ u ≤ ρ * max ‖WithLp.toLp ∞ w‖ ‖WithLp.toLp 1 (b - w)‖`. -/
theorem dotProduct_le_l1LInf_dual {b w u : ι → ℝ} {ρ : ℝ}
    (hu : ‖WithLp.toLp 1 u‖ + ‖WithLp.toLp ∞ u‖ ≤ ρ) :
    dotProduct b u ≤ ρ * max ‖WithLp.toLp ∞ w‖ ‖WithLp.toLp 1 (b - w)‖ := by
  have hsplit : dotProduct b u = dotProduct w u + dotProduct (b - w) u := by
    rw [← add_dotProduct, add_sub_cancel]
  have h1 : dotProduct w u ≤ ‖WithLp.toLp 1 u‖ * ‖WithLp.toLp ∞ w‖ := by
    rw [dotProduct_comm]
    exact (le_abs_self _).trans (ChanceConstrained.abs_dotProduct_le_piLp_norm_mul 1 ∞ u w)
  have h2 : dotProduct (b - w) u ≤ ‖WithLp.toLp ∞ u‖ * ‖WithLp.toLp 1 (b - w)‖ := by
    rw [dotProduct_comm]
    exact (le_abs_self _).trans (ChanceConstrained.abs_dotProduct_le_piLp_norm_mul ∞ 1 u (b - w))
  let M := max ‖WithLp.toLp ∞ w‖ ‖WithLp.toLp 1 (b - w)‖
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have h1' : ‖WithLp.toLp 1 u‖ * ‖WithLp.toLp ∞ w‖ ≤ ‖WithLp.toLp 1 u‖ * M :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  have h2' : ‖WithLp.toLp ∞ u‖ * ‖WithLp.toLp 1 (b - w)‖ ≤ ‖WithLp.toLp ∞ u‖ * M :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
  calc dotProduct b u = dotProduct w u + dotProduct (b - w) u := hsplit
    _ ≤ ‖WithLp.toLp 1 u‖ * M + ‖WithLp.toLp ∞ u‖ * M := by linarith
    _ = (‖WithLp.toLp 1 u‖ + ‖WithLp.toLp ∞ u‖) * M := by ring
    _ ≤ ρ * M := mul_le_mul_of_nonneg_right hu hM_nonneg

/-- **Exact Dual Representation of the `ℓ₁ + ℓ∞` Unit-Ball Support Function**:
for every `b : ι → ℝ`, there exists `w : ι → ℝ` such that
`supportFun {u | ‖u‖₁ + ‖u‖_∞ ≤ 1} b = max ‖WithLp.toLp ∞ w‖ ‖WithLp.toLp 1 (b - w)‖`.
Proved via Fenchel–Rockafellar duality applied to `f(u) = t * ‖u‖₁ - b ⬝ᵥ u` and
`g(u) = t * ‖u‖_∞`. -/
theorem exists_supportFun_l1LInfUnitBall_eq_max (b : ι → ℝ) :
    ∃ w : ι → ℝ,
      supportFun {u : ι → ℝ | ‖WithLp.toLp 1 u‖ + ‖WithLp.toLp ∞ u‖ ≤ 1} b =
        max ‖WithLp.toLp ∞ w‖ ‖WithLp.toLp 1 (b - w)‖ := by
  classical
  let S : Set (ι → ℝ) := {u : ι → ℝ | ‖WithLp.toLp 1 u‖ + ‖WithLp.toLp ∞ u‖ ≤ 1}
  have h0mem : (0 : ι → ℝ) ∈ S := by
    change ‖WithLp.toLp 1 (0 : ι → ℝ)‖ + ‖WithLp.toLp ∞ (0 : ι → ℝ)‖ ≤ 1
    simp [WithLp.toLp_zero]
  have hS_ne : S.Nonempty := ⟨0, h0mem⟩
  have hS_cpt : IsCompact S := by
    have hI : IsUnit (1 : Matrix ι ι ℝ).det := by simp
    have heq : S = transformedL1LInfBall (1 : Matrix ι ι ℝ) 1 := by
      ext u; simp [S, transformedL1LInfBall]
    rw [heq]
    exact isCompact_transformedL1LInfBall hI 1
  have hbdd := bddAbove_dotProduct_image_of_isCompact hS_cpt b
  let t : ℝ := supportFun S b
  have ht_nonneg : 0 ≤ t := by
    simpa [t] using dotProduct_le_supportFun hbdd h0mem
  have hhom : ∀ u : ι → ℝ, dotProduct b u ≤ t * (‖WithLp.toLp 1 u‖ + ‖WithLp.toLp ∞ u‖) := by
    intro u
    let N : ℝ := ‖WithLp.toLp 1 u‖ + ‖WithLp.toLp ∞ u‖
    by_cases hN : N = 0
    · have h1 : ‖WithLp.toLp 1 u‖ = 0 := by
        linarith [norm_nonneg (WithLp.toLp 1 u), norm_nonneg (WithLp.toLp ∞ u)]
      have hu0 : u = 0 := by
        have h0 : WithLp.toLp 1 u = 0 := norm_eq_zero.mp h1
        exact congrArg WithLp.ofLp h0
      simp [hu0]
    · have hN_pos : 0 < N := lt_of_le_of_ne
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hN)
      let u' : ι → ℝ := N⁻¹ • u
      have hu'S : u' ∈ S := by
        change ‖WithLp.toLp 1 (N⁻¹ • u)‖ + ‖WithLp.toLp ∞ (N⁻¹ • u)‖ ≤ 1
        have h1 : WithLp.toLp 1 (N⁻¹ • u) = N⁻¹ • WithLp.toLp 1 u := rfl
        have h2 : WithLp.toLp ∞ (N⁻¹ • u) = N⁻¹ • WithLp.toLp ∞ u := rfl
        rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
          ← mul_add, inv_mul_cancel₀ hN_pos.ne']
      have hle := dotProduct_le_supportFun hbdd hu'S
      change dotProduct b (N⁻¹ • u) ≤ t at hle
      rw [dotProduct_smul, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hN_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
      linarith
  let E := ι → ℝ
  let f : E → EReal := fun u ↦ ((t * ‖WithLp.toLp 1 u‖ - dotProduct b u : ℝ) : EReal)
  let g : E → EReal := fun u ↦ ((t * ‖WithLp.toLp ∞ u‖ : ℝ) : EReal)
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ c₁ c₂ hc₁ hc₂ _
    simp only [mem_ofPred_eq, f, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    change t * ‖WithLp.toLp 1 (c₁ • p₁.1 + c₂ • p₂.1)‖ - dotProduct b (c₁ • p₁.1 + c₂ • p₂.1) ≤
      c₁ * p₁.2 + c₂ * p₂.2
    have hnorm : ‖WithLp.toLp 1 (c₁ • p₁.1 + c₂ • p₂.1)‖ ≤
        c₁ * ‖WithLp.toLp 1 p₁.1‖ + c₂ * ‖WithLp.toLp 1 p₂.1‖ := by
      change ‖c₁ • WithLp.toLp 1 p₁.1 + c₂ • WithLp.toLp 1 p₂.1‖ ≤ _
      calc ‖c₁ • WithLp.toLp 1 p₁.1 + c₂ • WithLp.toLp 1 p₂.1‖
          ≤ ‖c₁ • WithLp.toLp 1 p₁.1‖ + ‖c₂ • WithLp.toLp 1 p₂.1‖ := norm_add_le _ _
        _ = c₁ * ‖WithLp.toLp 1 p₁.1‖ + c₂ * ‖WithLp.toLp 1 p₂.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hnorm ht_nonneg]
  have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ c₁ c₂ hc₁ hc₂ _
    simp only [mem_ofPred_eq, g, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    change t * ‖WithLp.toLp ∞ (c₁ • p₁.1 + c₂ • p₂.1)‖ ≤ c₁ * p₁.2 + c₂ * p₂.2
    have hnorm : ‖WithLp.toLp ∞ (c₁ • p₁.1 + c₂ • p₂.1)‖ ≤
        c₁ * ‖WithLp.toLp ∞ p₁.1‖ + c₂ * ‖WithLp.toLp ∞ p₂.1‖ := by
      change ‖c₁ • WithLp.toLp ∞ p₁.1 + c₂ • WithLp.toLp ∞ p₂.1‖ ≤ _
      calc ‖c₁ • WithLp.toLp ∞ p₁.1 + c₂ • WithLp.toLp ∞ p₂.1‖
          ≤ ‖c₁ • WithLp.toLp ∞ p₁.1‖ + ‖c₂ • WithLp.toLp ∞ p₂.1‖ := norm_add_le _ _
        _ = c₁ * ‖WithLp.toLp ∞ p₁.1‖ + c₂ * ‖WithLp.toLp ∞ p₂.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
    nlinarith [mul_le_mul_of_nonneg_left hnorm ht_nonneg]
  have hqual : TauCeti.HasFenchelQualification f g A := by
    have hcont_g : Continuous (fun u : E ↦ t * ‖WithLp.toLp ∞ u‖) :=
      continuous_const.mul (continuous_norm.comp (PiLp.continuous_toLp ∞ (fun _ : ι ↦ ℝ)))
    refine TauCeti.hasFenchelQualification_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_bot _, 0,
        {u : E | t * ‖WithLp.toLp ∞ u‖ < 1}, 1, ?_, EReal.coe_ne_top _, fun y hy ↦ ?_⟩
    · refine (isOpen_lt hcont_g continuous_const).mem_nhds ?_
      change t * ‖WithLp.toLp ∞ (0 : E)‖ < 1
      simp [WithLp.toLp_zero]
    · exact EReal.coe_le_coe_iff.mpr hy.le
  have hprimal : TauCeti.fenchelPrimalVal f g A = 0 := by
    rw [TauCeti.fenchelPrimalVal_def]
    apply le_antisymm
    · refine (iInf_le _ (0 : E)).trans ?_
      simp [f, g, A, WithLp.toLp_zero]
    · rw [le_iInf_iff]
      intro u
      simp only [f, g, A, ContinuousLinearMap.id_apply, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by linarith [hhom u])
  have hp_bot : TauCeti.fenchelPrimalVal f g A ≠ ⊥ := by rw [hprimal]; simp
  obtain ⟨yStar, _, hdual_eq⟩ :=
    TauCeti.exists_fenchelDual_attainment hf_conv hg_conv hqual hp_bot
  obtain ⟨v, hv⟩ := exists_vec_of_strongDual yStar
  have hsum_zero : TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) +
      TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar = 0 := by
    rw [hprimal] at hdual_eq
    have hneg := congrArg Neg.neg hdual_eq
    simpa using hneg.symm
  have hf_conj_nonneg :
      0 ≤ TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_iSup_of_le (0 : E) ?_
    simp [f, WithLp.toLp_zero]
  have hg_conj_nonneg :
      0 ≤ TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_iSup_of_le (0 : E) ?_
    simp [g, WithLp.toLp_zero]
  have hf_conj_le :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) ≤ 0 := by
    have hle : TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) + 0 ≤
        TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar :=
      add_le_add le_rfl hg_conj_nonneg
    simpa [hsum_zero] using hle
  have hg_conj_le :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar ≤ 0 := by
    have hle : 0 + TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar ≤
        TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar :=
      add_le_add hf_conj_nonneg le_rfl
    simpa [hsum_zero] using hle
  have h1_bound : ‖WithLp.toLp ∞ (b - v)‖ ≤ t := by
    have hsup := supportFun_transformedLpBall_one (L := (1 : Matrix ι ι ℝ)) (by simp)
      (by norm_num : (0 : ℝ) ≤ 1) (b - v)
    simp only [one_mul, transpose_one, one_mulVec] at hsup
    rw [← hsup]
    have hne1 : (transformedLpBall 1 (1 : Matrix ι ι ℝ) 1).Nonempty :=
      ⟨0, zero_mem_transformedLpBall (p := 1) (by norm_num)⟩
    have hbdd1 := bddAbove_dotProduct_image_of_isCompact
      (isCompact_transformedLpBall (p := 1) (L := (1 : Matrix ι ι ℝ)) (by simp) 1) (b - v)
    rw [supportFun_le_iff hne1 hbdd1]
    intro u hu
    simp only [mem_transformedLpBall_iff, inv_one, one_mulVec] at hu
    have hf_le' := hf_conj_le
    rw [TauCeti.fenchelConjugate_apply] at hf_le'
    have hneg_eval : ((-yStar.comp A) u : ℝ) = -dotProduct v u := by
      simp [A, hv u]
    have hle := (le_iSup (fun z : E ↦
      ((TauCeti.strongDualPairing z (-yStar.comp A) : ℝ) : EReal) - f z) u).trans hf_le'
    simp only [TauCeti.strongDualPairing_apply, hneg_eval, f, ← EReal.coe_sub] at hle
    have hreal : -dotProduct v u - (t * ‖WithLp.toLp 1 u‖ - dotProduct b u) ≤ 0 :=
      EReal.coe_le_coe_iff.mp hle
    have hsub : dotProduct (b - v) u = dotProduct b u - dotProduct v u := by
      rw [sub_dotProduct]
    nlinarith [mul_le_mul_of_nonneg_left hu ht_nonneg]
  have h2_bound : ‖WithLp.toLp 1 v‖ ≤ t := by
    have hsup := supportFun_transformedLpBall_top (L := (1 : Matrix ι ι ℝ)) (by simp)
      (by norm_num : (0 : ℝ) ≤ 1) v
    simp only [one_mul, transpose_one, one_mulVec] at hsup
    rw [← hsup]
    have hneinf : (transformedLpBall ∞ (1 : Matrix ι ι ℝ) 1).Nonempty :=
      ⟨0, zero_mem_transformedLpBall (p := ∞) (by norm_num)⟩
    have hbddinf := bddAbove_dotProduct_image_of_isCompact
      (isCompact_transformedLpBall (p := ∞) (L := (1 : Matrix ι ι ℝ)) (by simp) 1) v
    rw [supportFun_le_iff hneinf hbddinf]
    intro u hu
    simp only [mem_transformedLpBall_iff, inv_one, one_mulVec] at hu
    have hg_le' := hg_conj_le
    rw [TauCeti.fenchelConjugate_apply] at hg_le'
    have hle := (le_iSup (fun z : E ↦
      ((TauCeti.strongDualPairing z yStar : ℝ) : EReal) - g z) u).trans hg_le'
    simp only [TauCeti.strongDualPairing_apply, hv u, g, ← EReal.coe_sub] at hle
    have hreal : dotProduct v u - t * ‖WithLp.toLp ∞ u‖ ≤ 0 :=
      EReal.coe_le_coe_iff.mp hle
    nlinarith [mul_le_mul_of_nonneg_left hu ht_nonneg]
  refine ⟨b - v, le_antisymm ?_ ?_⟩
  · rw [supportFun_le_iff hS_ne hbdd]
    intro u hu
    have hdual := dotProduct_le_l1LInf_dual (b := b) (w := b - v) hu
    rwa [one_mul] at hdual
  · have hbv : b - (b - v) = v := by abel
    rw [hbv]
    exact max_le h1_bound h2_bound

end UnitBallDuality

section TransformedReformulation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact Tractable Polyhedral Reformulation for the Transformed `ℓ₁ + ℓ∞` Ball**:
for invertible `L : Matrix ι ι ℝ` and `0 ≤ ρ`,
`supportFun (transformedL1LInfBall L ρ) a ≤ b` if and only if there exist `w : ι → ℝ` and
`t : ℝ` such that `0 ≤ t`, `‖WithLp.toLp ∞ w‖ ≤ t`, `‖WithLp.toLp 1 (Lᵀ *ᵥ a - w)‖ ≤ t`,
and `ρ * t ≤ b`. (This is a finite linear program in `(w, t)`.) -/
theorem supportFun_transformedL1LInfBall_le_iff_exists {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : ι → ℝ) (b : ℝ) :
    supportFun (transformedL1LInfBall L ρ) a ≤ b ↔
      ∃ (w : ι → ℝ) (t : ℝ), 0 ≤ t ∧
        ‖WithLp.toLp ∞ w‖ ≤ t ∧ ‖WithLp.toLp 1 (Lᵀ *ᵥ a - w)‖ ≤ t ∧ ρ * t ≤ b := by
  have hne : (transformedL1LInfBall L ρ).Nonempty := ⟨0, zero_mem_transformedL1LInfBall hρ⟩
  have hbdd := bddAbove_dotProduct_image_of_isCompact (isCompact_transformedL1LInfBall hL ρ) a
  constructor
  · intro hle
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have hb0 : 0 ≤ b := by
        have h0 := (supportFun_le_iff hne hbdd).mp hle 0 (zero_mem_transformedL1LInfBall le_rfl)
        simpa using h0
      refine ⟨0, ‖WithLp.toLp 1 (Lᵀ *ᵥ a)‖, norm_nonneg _, ?_, by simp, by simpa using hb0⟩
      simp [WithLp.toLp_zero]
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
      obtain ⟨w, hw⟩ := exists_supportFun_l1LInfUnitBall_eq_max (Lᵀ *ᵥ a)
      let S₁ : Set (ι → ℝ) := {u : ι → ℝ | ‖WithLp.toLp 1 u‖ + ‖WithLp.toLp ∞ u‖ ≤ 1}
      have hS₁_ne : S₁.Nonempty := ⟨0, by
        change ‖WithLp.toLp 1 (0 : ι → ℝ)‖ + ‖WithLp.toLp ∞ (0 : ι → ℝ)‖ ≤ 1
        simp [WithLp.toLp_zero]⟩
      have hS₁_cpt : IsCompact S₁ := by
        have heq : S₁ = transformedL1LInfBall (1 : Matrix ι ι ℝ) 1 := by
          ext u; simp [S₁, transformedL1LInfBall]
        rw [heq]; exact isCompact_transformedL1LInfBall (by simp) 1
      have hscale : {u : ι → ℝ | ‖WithLp.toLp 1 u‖ + ‖WithLp.toLp ∞ u‖ ≤ ρ} =
          (fun u ↦ ρ • u) '' S₁ := by
        ext u
        simp only [mem_ofPred_eq, mem_image, S₁]
        constructor
        · intro hu
          refine ⟨ρ⁻¹ • u, ?_, by rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]⟩
          have h1 : WithLp.toLp 1 (ρ⁻¹ • u) = ρ⁻¹ • WithLp.toLp 1 u := rfl
          have h2 : WithLp.toLp ∞ (ρ⁻¹ • u) = ρ⁻¹ • WithLp.toLp ∞ u := rfl
          rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ),
            ← mul_add, ← div_eq_inv_mul, div_le_one hρ_pos]
          exact hu
        · rintro ⟨v, hv, rfl⟩
          have h1 : WithLp.toLp 1 (ρ • v) = ρ • WithLp.toLp 1 v := rfl
          have h2 : WithLp.toLp ∞ (ρ • v) = ρ • WithLp.toLp ∞ v := rfl
          rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hρ, ← mul_add]
          nlinarith
      rw [transformedL1LInfBall_eq_image hL, supportFun_image_mulVec, hscale,
        supportFun_image_smul hS₁_ne hS₁_cpt hρ, hw] at hle
      refine ⟨w, max ‖WithLp.toLp ∞ w‖ ‖WithLp.toLp 1 (Lᵀ *ᵥ a - w)‖,
        le_trans (norm_nonneg _) (le_max_left _ _), le_max_left _ _, le_max_right _ _, hle⟩
  · rintro ⟨w, t, _, hw1, hw2, hρt⟩
    rw [supportFun_le_iff hne hbdd]
    intro ξ hξ
    simp only [mem_transformedL1LInfBall_iff] at hξ
    have hrew : dotProduct a ξ = dotProduct (Lᵀ *ᵥ a) (L⁻¹ *ᵥ ξ) := by
      calc dotProduct a ξ = dotProduct a (L *ᵥ (L⁻¹ *ᵥ ξ)) := by
              rw [mulVec_mulVec, mul_nonsing_inv L hL, one_mulVec]
        _ = dotProduct (Lᵀ *ᵥ a) (L⁻¹ *ᵥ ξ) := by
              rw [dotProduct_mulVec, mulVec_transpose]
    rw [hrew]
    calc dotProduct (Lᵀ *ᵥ a) (L⁻¹ *ᵥ ξ)
        ≤ ρ * max ‖WithLp.toLp ∞ w‖ ‖WithLp.toLp 1 (Lᵀ *ᵥ a - w)‖ :=
          dotProduct_le_l1LInf_dual hξ
      _ ≤ ρ * t := mul_le_mul_of_nonneg_left (max_le hw1 hw2) hρ
      _ ≤ b := hρt

end TransformedReformulation

end SumL1LInfBall

/-! ### Intersection of `transformedL1LInfBall` with an Axis-Aligned Box -/

section SumL1LInfBallInterBox

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact Infimal-Convolution Identity for `transformedL1LInfBall L ρ ∩ Set.boxSet l h`**:
for invertible `L`, `0 ≤ ρ`, and a full-dimensional box containing `0`
(`∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j`), there exists `w : ι → ℝ` such that
`supportFun (transformedL1LInfBall L ρ ∩ Set.boxSet l h) a =
  supportFun (transformedL1LInfBall L ρ) w + supportFun (Set.boxSet l h) (a - w)`. -/
theorem exists_supportFun_inter_transformedL1LInfBall_boxSet_eq_add
    {L : Matrix ι ι ℝ} (hL : IsUnit L.det) {ρ : ℝ} (hρ : 0 ≤ ρ) {l h : ι → ℝ}
    (hlh : ∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j) (a : ι → ℝ) :
    ∃ w : ι → ℝ,
      supportFun (transformedL1LInfBall L ρ ∩ Set.boxSet l h) a =
        supportFun (transformedL1LInfBall L ρ) w + supportFun (Set.boxSet l h) (a - w) := by
  have h0_box : (0 : ι → ℝ) ∈ Set.boxSet l h :=
    Set.mem_boxSet_iff.mpr fun j ↦ ⟨(hlh j).1, (hlh j).2.1⟩
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have hball0 : transformedL1LInfBall L 0 = {0} := transformedL1LInfBall_zero_eq_singleton hL
    have hinter0 : transformedL1LInfBall L 0 ∩ Set.boxSet l h = {0} := by
      rw [hball0]
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hx ▸ h0_box⟩⟩
    refine ⟨a, ?_⟩
    rw [hinter0, hball0, sub_self, supportFun_singleton_zero,
      supportFun_zero_dir ⟨0, h0_box⟩, add_zero]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    let c : ι → ℝ := fun j ↦ (l j + h j) / 2
    let N : ℝ := ‖WithLp.toLp 1 (L⁻¹ *ᵥ c)‖ + ‖WithLp.toLp ∞ (L⁻¹ *ᵥ c)‖
    let t : ℝ := min 1 (ρ / (N + 1))
    have hN_nonneg : 0 ≤ N := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hN1_pos : 0 < N + 1 := by linarith
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hρ_pos hN1_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ ρ / (N + 1) := min_le_right _ _
    have htc_ball : t • c ∈ transformedL1LInfBall L ρ := by
      rw [mem_transformedL1LInfBall_iff, mulVec_smul]
      have h1 : WithLp.toLp 1 (t • (L⁻¹ *ᵥ c)) = t • WithLp.toLp 1 (L⁻¹ *ᵥ c) := rfl
      have h2 : WithLp.toLp ∞ (t • (L⁻¹ *ᵥ c)) = t • WithLp.toLp ∞ (L⁻¹ *ᵥ c) := rfl
      rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, ← mul_add]
      have hmul : t * (N + 1) ≤ ρ := (le_div_iff₀ hN1_pos).mp ht_le_div
      have hle_N : t * N ≤ t * (N + 1) := by nlinarith
      exact hle_N.trans hmul
    have htc_int : t • c ∈ interior (Set.boxSet l h) := by
      rw [mem_interior_boxSet_iff]
      intro j
      obtain ⟨hl0, hh0, hlt⟩ := hlh j
      have hcj_lo : l j < c j := by dsimp [c]; linarith
      have hcj_hi : c j < h j := by dsimp [c]; linarith
      simp only [Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith
    exact exists_supportFun_inter_eq_add (convex_transformedL1LInfBall L ρ) (Set.convex_boxSet l h)
      (isCompact_transformedL1LInfBall hL ρ) (isCompact_boxSet l h) ⟨t • c, htc_ball, htc_int⟩ a

/-- Exact constraint reformulation for `transformedL1LInfBall L ρ ∩ Set.boxSet l h`:
for invertible `L`, `0 ≤ ρ`, and a full-dimensional box containing `0`,
`supportFun (transformedL1LInfBall L ρ ∩ Set.boxSet l h) a ≤ b` if and only if there exists
`w : ι → ℝ` with
`supportFun (transformedL1LInfBall L ρ) w + supportFun (Set.boxSet l h) (a - w) ≤ b`. -/
theorem supportFun_inter_transformedL1LInfBall_boxSet_le_iff_exists
    {L : Matrix ι ι ℝ} (hL : IsUnit L.det) {ρ : ℝ} (hρ : 0 ≤ ρ) {l h : ι → ℝ}
    (hlh : ∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j) (a : ι → ℝ) (b : ℝ) :
    supportFun (transformedL1LInfBall L ρ ∩ Set.boxSet l h) a ≤ b ↔
      ∃ w : ι → ℝ,
        supportFun (transformedL1LInfBall L ρ) w + supportFun (Set.boxSet l h) (a - w) ≤ b := by
  have hne : (transformedL1LInfBall L ρ ∩ Set.boxSet l h).Nonempty :=
    ⟨0, zero_mem_transformedL1LInfBall hρ, Set.mem_boxSet_iff.mpr fun j ↦ ⟨(hlh j).1, (hlh j).2.1⟩⟩
  constructor
  · intro hle
    obtain ⟨w, hw⟩ := exists_supportFun_inter_transformedL1LInfBall_boxSet_eq_add hL hρ hlh a
    exact ⟨w, hw ▸ hle⟩
  · rintro ⟨w, hw⟩
    have hbdd₁ := bddAbove_dotProduct_image_of_isCompact (isCompact_transformedL1LInfBall hL ρ) w
    have hbdd₂ := bddAbove_dotProduct_image_of_isCompact (isCompact_boxSet l h) (a - w)
    exact (supportFun_inter_le_add hne hbdd₁ hbdd₂).trans hw

/-- **Explicit Joint Finite Linear Programming Reformulation** for
`transformedL1LInfBall L ρ ∩ Set.boxSet l h`:
`supportFun (transformedL1LInfBall L ρ ∩ Set.boxSet l h) a ≤ b` holds if and only if there exist
vectors `w, z, u, v : ι → ℝ` and a scalar `t : ℝ` satisfying `0 ≤ t`, `‖w‖_∞` and `‖Lᵀ w - z‖₁`
dual bounds (written with `z` as the dual split variable for `Lᵀ *ᵥ w`), nonnegative box split
`u - v = a - w`, and total budget `ρ * t + (u ⬝ᵥ h - v ⬝ᵥ l) ≤ b`. -/
theorem supportFun_inter_transformedL1LInfBall_boxSet_le_iff_lp
    {L : Matrix ι ι ℝ} (hL : IsUnit L.det) {ρ : ℝ} (hρ : 0 ≤ ρ) {l h : ι → ℝ}
    (hlh : ∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j) (a : ι → ℝ) (b : ℝ) :
    supportFun (transformedL1LInfBall L ρ ∩ Set.boxSet l h) a ≤ b ↔
      ∃ (w z u v : ι → ℝ) (t : ℝ),
        0 ≤ t ∧
        ‖WithLp.toLp ∞ z‖ ≤ t ∧
        ‖WithLp.toLp 1 (Lᵀ *ᵥ w - z)‖ ≤ t ∧
        (∀ j, 0 ≤ u j) ∧ (∀ j, 0 ≤ v j) ∧
        (∀ j, u j - v j = (a - w) j) ∧
        ρ * t + (dotProduct u h - dotProduct v l) ≤ b := by
  have hle_lh : ∀ j, l j ≤ h j := fun j ↦ (hlh j).2.2.le
  rw [supportFun_inter_transformedL1LInfBall_boxSet_le_iff_exists hL hρ hlh a b]
  constructor
  · rintro ⟨w, hw⟩
    have h1 : supportFun (transformedL1LInfBall L ρ) w ≤
        supportFun (transformedL1LInfBall L ρ) w := le_rfl
    rw [supportFun_transformedL1LInfBall_le_iff_exists hL hρ w] at h1
    obtain ⟨z, t, ht0, hz1, hz2, hρt⟩ := h1
    have h2 : supportFun (Set.boxSet l h) (a - w) ≤
        supportFun (Set.boxSet l h) (a - w) := le_rfl
    rw [supportFun_boxSet_le_iff_exists_lp hle_lh (a - w)] at h2
    obtain ⟨u, v, hu, hv, huv, huv_val⟩ := h2
    refine ⟨w, z, u, v, t, ht0, hz1, hz2, hu, hv, huv, ?_⟩
    linarith
  · rintro ⟨w, z, u, v, t, ht0, hz1, hz2, hu, hv, huv, htot⟩
    have h1 : supportFun (transformedL1LInfBall L ρ) w ≤ ρ * t :=
      (supportFun_transformedL1LInfBall_le_iff_exists hL hρ w (ρ * t)).mpr
        ⟨z, t, ht0, hz1, hz2, le_rfl⟩
    have h2 : supportFun (Set.boxSet l h) (a - w) ≤ dotProduct u h - dotProduct v l :=
      (supportFun_boxSet_le_iff_exists_lp hle_lh (a - w) (dotProduct u h - dotProduct v l)).mpr
        ⟨u, v, hu, hv, huv, le_rfl⟩
    exact ⟨w, by linarith⟩

end SumL1LInfBallInterBox

/-! ### General Weighted Sum of `K` Transformed `ℓ_p` Norm Balls -/

section WeightedSumLpBall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- General linearly transformed weighted-sum norm ball
`{ξ : ι → ℝ | ∑ k : Fin K, ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ ξ)‖ ≤ ρ}`. -/
@[expose] def transformedWeightedSumLpBall {K : ℕ} (ω : Fin K → ℝ) (p : Fin K → ℝ≥0∞)
    (L : Matrix ι ι ℝ) (ρ : ℝ) : Set (ι → ℝ) :=
  {ξ : ι → ℝ | ∑ k : Fin K, ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ ξ)‖ ≤ ρ}

/-- Definitional characterization of membership in `transformedWeightedSumLpBall`. -/
@[simp, grind =] theorem mem_transformedWeightedSumLpBall_iff {K : ℕ} {ω : Fin K → ℝ}
    {p : Fin K → ℝ≥0∞} {L : Matrix ι ι ℝ} {ρ : ℝ} {ξ : ι → ℝ} :
    ξ ∈ transformedWeightedSumLpBall ω p L ρ ↔
      ∑ k : Fin K, ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ ξ)‖ ≤ ρ := Iff.rfl

/-- Convexity of `transformedWeightedSumLpBall ω p L ρ` whenever all weights satisfy `0 ≤ ω k` and
all exponents satisfy `1 ≤ p k`. -/
theorem convex_transformedWeightedSumLpBall {K : ℕ} {ω : Fin K → ℝ} {p : Fin K → ℝ≥0∞}
    (hω : ∀ k, 0 ≤ ω k) (hp : ∀ k, 1 ≤ p k) (L : Matrix ι ι ℝ) (ρ : ℝ) :
    Convex ℝ (transformedWeightedSumLpBall ω p L ρ) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_transformedWeightedSumLpBall_iff] at hx hy ⊢
  have hlin : L⁻¹ *ᵥ (a • x + b • y) = a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
  rw [hlin]
  have hterm : ∀ k : Fin K,
      ω k * ‖WithLp.toLp (p k) (a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y))‖ ≤
        a * (ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ x)‖) +
          b * (ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ y)‖) := by
    intro k
    let _ : Fact (1 ≤ p k) := ⟨hp k⟩
    have htri : ‖WithLp.toLp (p k) (a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y))‖ ≤
        a * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ x)‖ + b * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ y)‖ := by
      change ‖a • WithLp.toLp (p k) (L⁻¹ *ᵥ x) + b • WithLp.toLp (p k) (L⁻¹ *ᵥ y)‖ ≤ _
      calc ‖a • WithLp.toLp (p k) (L⁻¹ *ᵥ x) + b • WithLp.toLp (p k) (L⁻¹ *ᵥ y)‖
          ≤ ‖a • WithLp.toLp (p k) (L⁻¹ *ᵥ x)‖ + ‖b • WithLp.toLp (p k) (L⁻¹ *ᵥ y)‖ :=
            norm_add_le _ _
        _ = a * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ x)‖ + b * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ y)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hmul := mul_le_mul_of_nonneg_left htri (hω k)
    linarith
  calc ∑ k : Fin K, ω k * ‖WithLp.toLp (p k) (a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y))‖
      ≤ ∑ k : Fin K, (a * (ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ x)‖) +
          b * (ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ y)‖)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = a * (∑ k : Fin K, ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ x)‖) +
          b * (∑ k : Fin K, ω k * ‖WithLp.toLp (p k) (L⁻¹ *ᵥ y)‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * ρ + b * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = ρ := by rw [← add_mul, hab, one_mul]

/-- Zero belongs to `transformedWeightedSumLpBall ω p L ρ` whenever `1 ≤ p k` for all `k` and
`0 ≤ ρ`. -/
theorem zero_mem_transformedWeightedSumLpBall {K : ℕ} {ω : Fin K → ℝ} {p : Fin K → ℝ≥0∞}
    (hp : ∀ k, 1 ≤ p k) {L : Matrix ι ι ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : ι → ℝ) ∈ transformedWeightedSumLpBall ω p L ρ := by
  rw [mem_transformedWeightedSumLpBall_iff, mulVec_zero]
  have hsum0 : ∑ k : Fin K, ω k * ‖WithLp.toLp (p k) (0 : ι → ℝ)‖ = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    let _ : Fact (1 ≤ p k) := ⟨hp k⟩
    simp [WithLp.toLp_zero]
  rw [hsum0]
  exact hρ

/-- `transformedL1LInfBall L ρ` is the `K = 2`, `ω = ![1, 1]`, `p = ![1, ∞]` specialization of
`transformedWeightedSumLpBall`. -/
theorem transformedL1LInfBall_eq_weightedSum (L : Matrix ι ι ℝ) (ρ : ℝ) :
    transformedL1LInfBall L ρ =
      transformedWeightedSumLpBall (![1, 1] : Fin 2 → ℝ) (![1, ∞] : Fin 2 → ℝ≥0∞) L ρ := by
  ext ξ
  simp only [mem_transformedL1LInfBall_iff, mem_transformedWeightedSumLpBall_iff,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  rfl

end WeightedSumLpBall

/-! ### Nontrivial `Fin 2` Witness for the `ℓ₁ + ℓ∞` Hybrid Ball -/

section Witnesses

/-- Non-degenerate witness on `Fin 2 → ℝ`: for the hybrid `ℓ₁ + ℓ∞` ball of radius `2` (with
`L = I`), the support function in direction `a = ![1, 1]` equals `4 / 3`, attained at the primal
perturbation `ξ = ![2 / 3, 2 / 3]` and dual split `(w, t) = (![2 / 3, 2 / 3], 2 / 3)`. -/
theorem exists_supportFun_l1LInf_witness_fin2 :
    let S : Set (Fin 2 → ℝ) := transformedL1LInfBall (1 : Matrix (Fin 2) (Fin 2) ℝ) 2
    let a : Fin 2 → ℝ := ![1, 1]
    supportFun S a = 4 / 3 ∧
      ∃ (w : Fin 2 → ℝ) (t : ℝ), 0 ≤ t ∧
        ‖WithLp.toLp ∞ w‖ ≤ t ∧ ‖WithLp.toLp 1 (a - w)‖ ≤ t ∧ 2 * t = 4 / 3 := by
  intro S a
  have hI : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  have hmem : (![2 / 3, 2 / 3] : Fin 2 → ℝ) ∈ S := by
    simp only [S, mem_transformedL1LInfBall_iff, inv_one, one_mulVec,
      PiLp.norm_eq_of_L1, PiLp.norm_toLp, Fin.sum_univ_two, Real.norm_eq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hinf : ‖(![2 / 3, 2 / 3] : Fin 2 → ℝ)‖ ≤ 2 / 3 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      intro i; fin_cases i <;> norm_num
    norm_num at hinf ⊢
    linarith
  have hbdd := bddAbove_dotProduct_image_of_isCompact (isCompact_transformedL1LInfBall hI 2) a
  let w₀ : Fin 2 → ℝ := ![2 / 3, 2 / 3]
  have hw_inf : ‖WithLp.toLp ∞ w₀‖ ≤ 2 / 3 := by
    rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    intro i; fin_cases i <;> simp [w₀]
  have hw_l1 : ‖WithLp.toLp 1 (a - w₀)‖ ≤ 2 / 3 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [Pi.sub_apply, Real.norm_eq_abs, a, w₀,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hle : supportFun S a ≤ 4 / 3 := by
    rw [supportFun_transformedL1LInfBall_le_iff_exists hI (by norm_num : (0 : ℝ) ≤ 2) a (4 / 3)]
    refine ⟨w₀, 2 / 3, by norm_num, hw_inf, ?_, by norm_num⟩
    simpa only [transpose_one, one_mulVec] using hw_l1
  have hge : 4 / 3 ≤ supportFun S a := by
    have hdot : dotProduct a (![2 / 3, 2 / 3] : Fin 2 → ℝ) = 4 / 3 := by
      simp [dotProduct, Fin.sum_univ_two, a]; norm_num
    rw [← hdot]
    exact dotProduct_le_supportFun hbdd hmem
  refine ⟨le_antisymm hle hge, w₀, 2 / 3, by norm_num, hw_inf, hw_l1, by norm_num⟩

end Witnesses

end PaperLib.Optimization.RobustCounterpart
