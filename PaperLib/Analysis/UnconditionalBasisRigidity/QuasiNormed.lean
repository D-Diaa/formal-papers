module

public import PaperLib.Analysis.UnconditionalBasisRigidity.NonUniqueness
public import TauCeti.Analysis.Fourier.Hardy.Basic

import PaperLib.Analysis.UnconditionalBasisRigidity.ClassicalTriad
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Quasi-Normed Spaces, Unconditional Bases, Complex-to-Real Restriction, and Banach Bridges

This module develops the quasi-normed unconditional basis framework over `ℝ` or `ℂ` and links it
to the Banach-space `UnconditionalSchauderBasis` rigidity theory:
1. **Quasi-normed spaces, `p`-subadditivity, and operators**: `NormedSpace.IsQuasiNormedSpace`,
   `NormedSpace.IsPSubadditiveNorm`, `NormedSpace.HasQuasiOpBound`, the sharp `2 ^ (1 / p - 1)`
   quasi-triangle inequality, automatic boundedness of continuous linear operators, `1`-quasi-normed
   normed spaces, and binary direct sums with the sup quasi-norm.
2. **Sequence domination, equivalence, and normalization**: `NormedSpace.IsQuasiDominatedBy`,
   `NormedSpace.IsQuasiEquivalentSeq`, `NormedSpace.IsQuasiNormalizedSeq`,
   `NormedSpace.IsQuasiSeminormalizedSeq`, and closure under injective reindexing and permutations.
3. **Quasi-normed unconditional bases, UTAP, interleaving, and complex-to-real restriction**:
   `NormedSpace.IsQuasiUnconditionalBasis`, `NormedSpace.IsNormalizedQuasiUnconditionalBasis`,
   `NormedSpace.IsSeminormalizedQuasiUnconditionalBasis`,
   `NormedSpace.HasUTAPQuasiUnconditionalBasis`, finite-dimensional obstructions, canonical unit
   normalization, isomorphism invariance, `Prod.quasiInterleavedBasis`,
   `Prod.quasiInterleavedDual`, `NormedSpace.quasiRealBasis`, `NormedSpace.quasiRealDual`, and
   zero-summand reduction.
4. **Exact Banach-space bridges and witnesses under standard Lean axioms**: bidirectional
   conversion with
   `UnconditionalSchauderBasis ℕ 𝕜 X`, exact equivalence with
   `NormedSpace.HasPermutativelyUniqueUnconditionalBasis` on Banach spaces, and concrete witnesses
   on `ℓ^2(ℕ, 𝕜)`, `ℓ^1(ℕ, 𝕜)`, `C₀(ℕ, 𝕜)`, `𝕜`, `ℓ^4(ℕ, ℝ)`, and `TauCeti.HardySpace`.

## Main declarations

- `NormedSpace.IsQuasiNormedSpace`, `NormedSpace.IsPSubadditiveNorm`,
  `NormedSpace.HasQuasiOpBound`, `NormedSpace.IsQuasiNormedSpace.exists_pos_hasQuasiOpBound`,
  `NormedSpace.IsPSubadditiveNorm.norm_add_le_two_rpow`,
  `NormedSpace.IsQuasiNormedSpace.ofNormedSpace`, `NormedSpace.IsQuasiNormedSpace.prod`
- `NormedSpace.IsQuasiDominatedBy`, `NormedSpace.IsQuasiEquivalentSeq`,
  `NormedSpace.IsQuasiNormalizedSeq`, `NormedSpace.IsQuasiSeminormalizedSeq`
- `NormedSpace.IsQuasiUnconditionalBasis`, `NormedSpace.IsNormalizedQuasiUnconditionalBasis`,
  `NormedSpace.IsSeminormalizedQuasiUnconditionalBasis`,
  `NormedSpace.HasUTAPQuasiUnconditionalBasis`, `NormedSpace.quasiNormalizedBasis`,
  `NormedSpace.quasiNormalizedDual`,
  `NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_seminormalized`,
  `NormedSpace.hasUTAPQuasiUnconditionalBasis_equiv_iff`
- `Prod.quasiInterleavedBasis`, `Prod.quasiInterleavedDual`,
  `Prod.isQuasiUnconditionalBasis_interleaved`,
  `Prod.isNormalizedQuasiUnconditionalBasis_interleaved`
- `NormedSpace.quasiRealBasis`, `NormedSpace.quasiRealDual`,
  `NormedSpace.IsQuasiUnconditionalBasis.real_of_complex`,
  `NormedSpace.IsNormalizedQuasiUnconditionalBasis.real_of_complex`,
  `NormedSpace.prodSubsingletonContinuousLinearEquiv`,
  `NormedSpace.hasUTAPQuasiUnconditionalBasis_prod_subsingleton_iff`
- `UnconditionalSchauderBasis.isQuasiUnconditionalBasis`,
  `UnconditionalSchauderBasis.isNormalizedQuasiUnconditionalBasis_iff`,
  `NormedSpace.IsQuasiUnconditionalBasis.toUnconditionalSchauderBasis`,
  `UnconditionalSchauderBasis.isEquivalent_iff_isQuasiEquivalentSeq`,
  `UnconditionalSchauderBasis.isPermutativelyEquivalent_iff_exists_isQuasiEquivalentSeq`,
  `NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique`
- `lp.hasUTAPQuasiUnconditionalBasis_two`, `lp.hasUTAPQuasiUnconditionalBasis_one`,
  `ZeroAtInftyContinuousMap.hasUTAPQuasiUnconditionalBasis`,
  `NormedSpace.not_hasUTAPQuasiUnconditionalBasis_self`,
  `lp.not_hasUTAPQuasiUnconditionalBasis_four`,
  `TauCeti.hasUTAPQuasiUnconditionalBasis_hardySpace`
-/

public section

open Filter Finset Function Set
open scoped ENNReal Topology Uniformity lp ZeroAtInfty

private lemma sum_split_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (σ : Finset ℕ) :
    ∑ m ∈ σ, f m =
      (∑ k ∈ (σ.filter (fun m ↦ m % 2 = 0)).image (fun m ↦ m / 2), f (2 * k)) +
      ∑ k ∈ (σ.filter (fun m ↦ m % 2 = 1)).image (fun m ↦ m / 2), f (2 * k + 1) := by
  rw [← sum_filter_add_sum_filter_not σ (fun m ↦ m % 2 = 0)]
  congr 1
  · rw [Finset.sum_image (f := fun k ↦ f (2 * k)) (g := fun m ↦ m / 2)]
    · exact sum_congr rfl fun m hm ↦ by
        have := (mem_filter.mp hm).2; rw [show 2 * (m / 2) = m by omega]
    · intro a ha b hb hdiv
      have ha' := (mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (mem_filter.mp (Finset.mem_coe.mp hb)).2
      dsimp only at hdiv; omega
  · have hfilt : σ.filter (fun m ↦ ¬ m % 2 = 0) = σ.filter (fun m ↦ m % 2 = 1) :=
      filter_congr fun m _ ↦ by omega
    rw [hfilt, Finset.sum_image (f := fun k ↦ f (2 * k + 1)) (g := fun m ↦ m / 2)]
    · exact sum_congr rfl fun m hm ↦ by
        have := (mem_filter.mp hm).2; rw [show 2 * (m / 2) + 1 = m by omega]
    · intro a ha b hb hdiv
      have ha' := (mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (mem_filter.mp (Finset.mem_coe.mp hb)).2
      dsimp only at hdiv; omega

/-! ### Section 1: Quasi-normed spaces, `p`-subadditivity, and quasi-operator bounds -/

namespace NormedSpace

section QuasiNormDefs

/-- Predicate asserting that `(X, ‖·‖)` is a `K`-quasi-normed topological vector space over
`𝕜 ∈ {ℝ, ℂ}`: `1 ≤ K`, `‖·‖` is nonnegative, faithful, `𝕜`-homogeneous, and `K`-quasi-subadditive,
open quasi-norm entourages form a basis of `𝓤 X`, and bornological boundedness matches uniform
norm boundedness. -/
def IsQuasiNormedSpace (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    [UniformSpace X] [Bornology X] (K : ℝ) : Prop :=
  1 ≤ K ∧ (∀ x : X, 0 ≤ ‖x‖) ∧ (∀ x : X, ‖x‖ = 0 ↔ x = 0) ∧
    (∀ (c : 𝕜) (x : X), ‖c • x‖ = ‖c‖ * ‖x‖) ∧ (∀ x y : X, ‖x + y‖ ≤ K * (‖x‖ + ‖y‖)) ∧
    (𝓤 X).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {p : X × X | ‖p.1 - p.2‖ < ε}) ∧
    ∀ s : Set X, Bornology.IsBounded s ↔ ∃ R : ℝ, ∀ x ∈ s, ‖x‖ ≤ R

@[simp, grind =]
theorem isQuasiNormedSpace_iff (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    [UniformSpace X] [Bornology X] (K : ℝ) :
    IsQuasiNormedSpace 𝕜 X K ↔
      1 ≤ K ∧ (∀ x : X, 0 ≤ ‖x‖) ∧ (∀ x : X, ‖x‖ = 0 ↔ x = 0) ∧
        (∀ (c : 𝕜) (x : X), ‖c • x‖ = ‖c‖ * ‖x‖) ∧ (∀ x y : X, ‖x + y‖ ≤ K * (‖x‖ + ‖y‖)) ∧
        (𝓤 X).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {p : X × X | ‖p.1 - p.2‖ < ε}) ∧
        ∀ s : Set X, Bornology.IsBounded s ↔ ∃ R : ℝ, ∀ x ∈ s, ‖x‖ ≤ R := Iff.rfl

/-- Predicate asserting that `(X, ‖·‖)` is `p`-subadditive (`0 < p ≤ 1`): `0 < p ≤ 1`, `‖x‖ ≥ 0`,
and `‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p` for all `x, y : X`. -/
def IsPSubadditiveNorm (X : Type*) [AddCommGroup X] [Norm X] (p : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ (∀ x : X, 0 ≤ ‖x‖) ∧ ∀ x y : X, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p

@[simp, grind =]
theorem isPSubadditiveNorm_iff (X : Type*) [AddCommGroup X] [Norm X] (p : ℝ) :
    IsPSubadditiveNorm X p ↔
      0 < p ∧ p ≤ 1 ∧ (∀ x : X, 0 ≤ ‖x‖) ∧ ∀ x y : X, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p := Iff.rfl

/-- Predicate asserting that a continuous linear map `T : X →L[𝕜] Y` has quasi-operator bound
`C ≥ 0`: `0 ≤ C` and `‖T x‖ ≤ C * ‖x‖` for all `x : X`. -/
def HasQuasiOpBound {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [Norm X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [Norm Y] [TopologicalSpace Y]
    (T : X →L[𝕜] Y) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x : X, ‖T x‖ ≤ C * ‖x‖

@[simp, grind =]
theorem hasQuasiOpBound_iff {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [Norm X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [Norm Y] [TopologicalSpace Y]
    (T : X →L[𝕜] Y) (C : ℝ) :
    HasQuasiOpBound T C ↔ 0 ≤ C ∧ ∀ x : X, ‖T x‖ ≤ C * ‖x‖ := Iff.rfl

end QuasiNormDefs

section QuasiNormAccessors

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] {K : ℝ}

/-- The quasi-triangle constant satisfies `1 ≤ K`. -/
theorem IsQuasiNormedSpace.one_le (h : IsQuasiNormedSpace 𝕜 X K) : 1 ≤ K := h.1

/-- Every vector in a quasi-normed space has nonnegative quasi-norm. -/
theorem IsQuasiNormedSpace.norm_nonneg (h : IsQuasiNormedSpace 𝕜 X K) (x : X) : 0 ≤ ‖x‖ := h.2.1 x

/-- Faithfulness of a quasi-norm: `‖x‖ = 0 ↔ x = 0`. -/
theorem IsQuasiNormedSpace.norm_eq_zero (h : IsQuasiNormedSpace 𝕜 X K) (x : X) :
    ‖x‖ = 0 ↔ x = 0 := h.2.2.1 x

/-- The zero vector has quasi-norm `0`. -/
theorem IsQuasiNormedSpace.norm_zero (h : IsQuasiNormedSpace 𝕜 X K) : ‖(0 : X)‖ = 0 :=
  (h.norm_eq_zero 0).mpr rfl

/-- Scalar homogeneity of a quasi-norm: `‖c • x‖ = ‖c‖ * ‖x‖`. -/
theorem IsQuasiNormedSpace.norm_smul (h : IsQuasiNormedSpace 𝕜 X K) (c : 𝕜) (x : X) :
    ‖c • x‖ = ‖c‖ * ‖x‖ := h.2.2.2.1 c x

/-- Symmetry of a quasi-norm under negation: `‖-x‖ = ‖x‖`. -/
theorem IsQuasiNormedSpace.norm_neg (h : IsQuasiNormedSpace 𝕜 X K) (x : X) : ‖-x‖ = ‖x‖ := by
  rw [← neg_one_smul 𝕜 x, h.norm_smul, _root_.norm_neg, norm_one, one_mul]

/-- The `K`-quasi-triangle inequality `‖x + y‖ ≤ K * (‖x‖ + ‖y‖)`. -/
theorem IsQuasiNormedSpace.norm_add_le (h : IsQuasiNormedSpace 𝕜 X K) (x y : X) :
    ‖x + y‖ ≤ K * (‖x‖ + ‖y‖) := h.2.2.2.2.1 x y

/-- Open quasi-norm entourages form a basis of `𝓤 X`. -/
theorem IsQuasiNormedSpace.uniformity_hasBasis (h : IsQuasiNormedSpace 𝕜 X K) :
    (𝓤 X).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {p : X × X | ‖p.1 - p.2‖ < ε}) := h.2.2.2.2.2.1

/-- Bornological boundedness coincides with uniform norm boundedness. -/
theorem IsQuasiNormedSpace.isBounded_iff (h : IsQuasiNormedSpace 𝕜 X K) {s : Set X} :
    Bornology.IsBounded s ↔ ∃ R : ℝ, ∀ x ∈ s, ‖x‖ ≤ R := h.2.2.2.2.2.2 s

/-- Neighborhood basis of `x₀ : X` formed by open quasi-norm balls `{x | ‖x - x₀‖ < ε}`. -/
theorem IsQuasiNormedSpace.nhds_hasBasis (h : IsQuasiNormedSpace 𝕜 X K) (x₀ : X) :
    (𝓝 x₀).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {x : X | ‖x - x₀‖ < ε}) := by
  rw [nhds_eq_comap_uniformity]
  refine (h.uniformity_hasBasis.comap (fun x : X ↦ (x₀, x))).congr (fun _ ↦ Iff.rfl) fun ε _ ↦ ?_
  ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [← neg_sub x x₀, h.norm_neg]

/-- Convergence in a quasi-normed space is equivalent to convergence of `‖u i - x₀‖` to `0`. -/
theorem IsQuasiNormedSpace.tendsto_iff_norm_sub_tendsto {ι : Type*} {l : Filter ι}
    (h : IsQuasiNormedSpace 𝕜 X K) {u : ι → X} {x₀ : X} :
    Tendsto u l (𝓝 x₀) ↔ Tendsto (fun i ↦ ‖u i - x₀‖) l (𝓝 0) := by
  rw [(h.nhds_hasBasis x₀).tendsto_right_iff, Metric.tendsto_nhds]
  refine ⟨fun hu ε hε ↦ (hu ε hε).mono fun i hi ↦ ?_,
    fun hu ε hε ↦ (hu ε hε).mono fun i hi ↦ ?_⟩ <;>
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (h.norm_nonneg _)] using hi

/-- Every continuous linear map between quasi-normed spaces over `ℝ` or `ℂ` admits a strictly
positive quasi-operator bound `C > 0`. -/
theorem IsQuasiNormedSpace.exists_pos_hasQuasiOpBound {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y]
    [Norm Y] [UniformSpace Y] [Bornology Y] {KY : ℝ}
    (hX : IsQuasiNormedSpace 𝕜 X K) (hY : IsQuasiNormedSpace 𝕜 Y KY) (T : X →L[𝕜] Y) :
    ∃ C : ℝ, 0 < C ∧ HasQuasiOpBound T C := by
  have hcont : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  obtain ⟨δ, hδ, hball⟩ :=
    ((hX.nhds_hasBasis 0).tendsto_iff (hY.nhds_hasBasis 0)).mp hcont 1 zero_lt_one
  refine ⟨2 / δ, div_pos two_pos hδ, (div_pos two_pos hδ).le, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [hX.norm_zero, hY.norm_zero]
  · have hx_pos : 0 < ‖x‖ :=
      lt_of_le_of_ne (hX.norm_nonneg x) (Ne.symm (mt (hX.norm_eq_zero x).mp hx))
    let r : ℝ := δ / (2 * ‖x‖)
    have hr_pos : 0 < r := div_pos hδ (mul_pos two_pos hx_pos)
    have hnorm_smul : ‖(r : 𝕜) • x - 0‖ < δ := by
      rw [sub_zero, hX.norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
      have hhalf : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hx_pos.ne']
      linarith
    have hT_lt : ‖T ((r : 𝕜) • x) - 0‖ < 1 := hball ((r : 𝕜) • x) hnorm_smul
    rw [sub_zero, map_smul, hY.norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos] at hT_lt
    have hle : δ * ‖T x‖ ≤ 2 * ‖x‖ := by
      have hmul := mul_le_mul_of_nonneg_right hT_lt.le (mul_nonneg zero_le_two hx_pos.le)
      have hsimp : δ / (2 * ‖x‖) * ‖T x‖ * (2 * ‖x‖) = δ * ‖T x‖ := by field_simp [hx_pos.ne']
      rwa [hsimp, one_mul] at hmul
    rwa [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]

end QuasiNormAccessors

section QuasiNormConstructions

private lemma add_rpow_one_div_le_two_rpow_mul_add {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ p + b ^ p) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p - 1) * (a + b) := by
  have hconc := (Real.concaveOn_rpow hp0.le hp1).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconc
  have hsum_le : a ^ p + b ^ p ≤ (2 : ℝ) ^ (1 - p) * (a + b) ^ p := by
    have h2 := mul_le_mul_of_nonneg_left hconc zero_le_two
    rw [show 2 * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = a ^ p + b ^ p by ring,
      show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring,
      Real.div_rpow (add_nonneg ha hb) zero_le_two] at h2
    calc a ^ p + b ^ p ≤ 2 * ((a + b) ^ p / (2 : ℝ) ^ p) := h2
      _ = ((2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ p) * (a + b) ^ p := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (1 - p) * (a + b) ^ p := by rw [← Real.rpow_sub two_pos]
  have hpow := Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)) hsum_le (one_div_pos.mpr hp0).le
  rwa [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (add_nonneg ha hb) _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (add_nonneg ha hb),
    mul_one_div_cancel hp0.ne', Real.rpow_one,
    show (1 - p) * (1 / p) = 1 / p - 1 by field_simp [hp0.ne']] at hpow

/-- Every `p`-subadditive norm (`0 < p ≤ 1`) satisfies the sharp `2 ^ (1 / p - 1)` quasi-triangle
inequality `‖x + y‖ ≤ 2 ^ (1 / p - 1) * (‖x‖ + ‖y‖)`. -/
theorem IsPSubadditiveNorm.norm_add_le_two_rpow {X : Type*} [AddCommGroup X] [Norm X] {p : ℝ}
    (hp : IsPSubadditiveNorm X p) (x y : X) :
    ‖x + y‖ ≤ (2 : ℝ) ^ (1 / p - 1) * (‖x‖ + ‖y‖) := by
  rcases hp with ⟨hp0, hp1, hnn, hsub⟩
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hnn _) p) (hsub x y) (one_div_pos.mpr hp0).le
  rw [← Real.rpow_mul (hnn _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
  exact hrpow.trans (add_rpow_one_div_le_two_rpow_mul_add hp0 hp1 (hnn x) (hnn y))

/-- Sharp `2 ^ (1 / p - 1)` quasi-triangle bound on the product of two `p`-subadditive spaces. -/
theorem IsPSubadditiveNorm.norm_prod_add_le {X Y : Type*} [AddCommGroup X] [Norm X]
    [AddCommGroup Y] [Norm Y] {p : ℝ} (hX : IsPSubadditiveNorm X p)
    (hY : IsPSubadditiveNorm Y p) (u v : X × Y) :
    ‖u + v‖ ≤ (2 : ℝ) ^ (1 / p - 1) * (‖u‖ + ‖v‖) := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / p - 1) := by positivity
  simp only [Prod.norm_def, Prod.fst_add, Prod.snd_add]
  exact max_le
    ((hX.norm_add_le_two_rpow u.1 v.1).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_left _ _)) hpos))
    ((hY.norm_add_le_two_rpow u.2 v.2).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_max_right _ _) (le_max_right _ _)) hpos))

/-- Every normed space over `ℝ` or `ℂ` is a `1`-quasi-normed space. -/
theorem IsQuasiNormedSpace.ofNormedSpace (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : IsQuasiNormedSpace 𝕜 X 1 := by
  refine ⟨le_rfl, _root_.norm_nonneg, fun _ ↦ _root_.norm_eq_zero, _root_.norm_smul,
    fun x y ↦ by simpa using _root_.norm_add_le x y, ?_,
    fun s ↦ (Metric.isBounded_iff_subset_closedBall 0).trans
      ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun x hx ↦ by simpa using hR hx⟩,
        fun ⟨R, hR⟩ ↦ ⟨R, fun x hx ↦ by simpa using hR x hx⟩⟩⟩
  refine Metric.uniformity_basis_dist.congr (fun _ ↦ Iff.rfl) fun ε _ ↦ ?_
  ext ⟨x, y⟩; simp [dist_eq_norm]

/-- Every normed additive group is `1`-subadditive (`IsPSubadditiveNorm X 1`). -/
theorem isPSubadditiveNorm_one_ofNormedSpace (X : Type*) [NormedAddCommGroup X] :
    IsPSubadditiveNorm X 1 :=
  ⟨zero_lt_one, le_rfl, _root_.norm_nonneg, fun x y ↦ by simpa using _root_.norm_add_le x y⟩

/-- Negative witness: `K = 0` never satisfies `IsQuasiNormedSpace`. -/
theorem not_isQuasiNormedSpace_zero_const (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Norm X] [UniformSpace X] [Bornology X] : ¬ IsQuasiNormedSpace 𝕜 X 0 :=
  fun h ↦ by linarith [h.one_le]

/-- Positive witness: the identity continuous linear map has quasi-operator bound `1`. -/
theorem hasQuasiOpBound_id (𝕜 X : Type*) [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [Norm X]
    [TopologicalSpace X] : HasQuasiOpBound (ContinuousLinearMap.id 𝕜 X) 1 :=
  ⟨zero_le_one, fun x ↦ by simp⟩

/-- Negative witness: on a nontrivial normed additive group with a `𝕜`-module structure, the
identity continuous linear map does not have quasi-operator bound `0`. -/
theorem not_hasQuasiOpBound_id_zero_of_nontrivial (𝕜 X : Type*) [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [Nontrivial X] :
    ¬ HasQuasiOpBound (ContinuousLinearMap.id 𝕜 X) 0 := by
  rintro ⟨_, h0⟩; obtain ⟨x, hx⟩ := exists_ne (0 : X); exact hx (by simpa using h0 x)

/-- Binary direct sum of a `KX`-quasi-normed space `X` and a `KY`-quasi-normed space `Y` over
`ℝ` or `ℂ`, equipped with the sup quasi-norm `‖(x, y)‖ = max ‖x‖ ‖y‖`. -/
theorem IsQuasiNormedSpace.prod {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    [AddCommGroup Y] [Module 𝕜 Y] [Norm Y] [UniformSpace Y] [Bornology Y]
    {KX KY : ℝ} (hX : IsQuasiNormedSpace 𝕜 X KX) (hY : IsQuasiNormedSpace 𝕜 Y KY) :
    IsQuasiNormedSpace 𝕜 (X × Y) (max KX KY) := by
  have hK1 : 1 ≤ max KX KY := hX.one_le.trans (le_max_left _ _)
  refine ⟨hK1, fun p ↦ le_trans (hX.norm_nonneg p.1) (le_max_left _ _), fun p ↦ ?_,
    fun c p ↦ ?_, fun p q ↦ ?_, ?_, fun s ↦ ?_⟩
  · simp only [Prod.norm_def, max_eq_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    refine ⟨?_, fun ⟨hp1, hp2⟩ ↦ by
      rw [hp1, hp2]; exact Or.inl ⟨hX.norm_zero, hY.norm_zero.trans_le hX.norm_zero.symm.le⟩⟩
    rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact ⟨(hX.norm_eq_zero p.1).mp h1,
        (hY.norm_eq_zero p.2).mp (le_antisymm (h2.trans_eq h1) (hY.norm_nonneg p.2))⟩
    · exact ⟨(hX.norm_eq_zero p.1).mp (le_antisymm (h1.trans_eq h2) (hX.norm_nonneg p.1)),
        (hY.norm_eq_zero p.2).mp h2⟩
  · simp only [Prod.norm_def, Prod.smul_fst, Prod.smul_snd, hX.norm_smul, hY.norm_smul,
      mul_max_of_nonneg _ _ (_root_.norm_nonneg c)]
  · simp only [Prod.norm_def, Prod.fst_add, Prod.snd_add]
    exact max_le
      ((hX.norm_add_le _ _).trans
        (mul_le_mul (le_max_left _ _) (add_le_add (le_max_left _ _) (le_max_left _ _))
          (add_nonneg (hX.norm_nonneg _) (hX.norm_nonneg _)) (by linarith)))
      ((hY.norm_add_le _ _).trans
        (mul_le_mul (le_max_right _ _) (add_le_add (le_max_right _ _) (le_max_right _ _))
          (add_nonneg (hY.norm_nonneg _) (hY.norm_nonneg _)) (by linarith)))
  · rw [uniformity_prod]
    refine ((hX.uniformity_hasBasis.comap (fun p : (X × Y) × (X × Y) ↦ (p.1.1, p.2.1))).inf
      (hY.uniformity_hasBasis.comap (fun p : (X × Y) × (X × Y) ↦ (p.1.2, p.2.2)))).to_hasBasis
      (fun ⟨ε₁, ε₂⟩ ⟨h₁, h₂⟩ ↦ ⟨min ε₁ ε₂, lt_min h₁ h₂, fun p hp ↦ by
        simp only [Prod.norm_def, Set.mem_ofPred_eq, max_lt_iff] at hp
        exact ⟨hp.1.trans_le (min_le_left _ _), hp.2.trans_le (min_le_right _ _)⟩⟩)
      (fun ε hε ↦ ⟨(ε, ε), ⟨hε, hε⟩, fun p hp ↦ by simpa [Prod.norm_def, max_lt_iff] using hp⟩)
  · rw [← Bornology.isBounded_image_fst_and_snd, hX.isBounded_iff, hY.isBounded_iff]
    exact ⟨fun ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ ↦ ⟨max R₁ R₂, fun p hp ↦ max_le
        ((hR₁ p.1 (mem_image_of_mem _ hp)).trans (le_max_left _ _))
        ((hR₂ p.2 (mem_image_of_mem _ hp)).trans (le_max_right _ _))⟩,
      fun ⟨R, hR⟩ ↦ ⟨⟨R, by rintro _ ⟨p, hp, rfl⟩; exact (le_max_left _ _).trans (hR p hp)⟩,
        ⟨R, by rintro _ ⟨p, hp, rfl⟩; exact (le_max_right _ _).trans (hR p hp)⟩⟩⟩

end QuasiNormConstructions

/-! ### Section 2: Sequence domination, equivalence, and normalization -/

section SequencePredicates

variable (𝕜 : Type*) [Semiring 𝕜]
variable {X Y Z : Type*} [AddCommMonoid X] [Module 𝕜 X] [Norm X]
  [AddCommMonoid Y] [Module 𝕜 Y] [Norm Y] [AddCommMonoid Z] [Module 𝕜 Z] [Norm Z]

/-- Quasi-normed sequence domination: `v : ℕ → Y` is dominated by `u : ℕ → X` over `𝕜` if there
exists `C > 0` with `‖∑ n ∈ s, a n • v n‖ ≤ C * ‖∑ n ∈ s, a n • u n‖` for all finite `s` and
scalars `a`. -/
def IsQuasiDominatedBy (v : ℕ → Y) (u : ℕ → X) : Prop :=
  ∃ C > (0 : ℝ), ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
    ‖∑ n ∈ s, a n • v n‖ ≤ C * ‖∑ n ∈ s, a n • u n‖

/-- Quasi-normed sequence equivalence: mutual domination over `𝕜`. -/
def IsQuasiEquivalentSeq (u : ℕ → X) (v : ℕ → Y) : Prop :=
  IsQuasiDominatedBy 𝕜 u v ∧ IsQuasiDominatedBy 𝕜 v u

variable {𝕜}

@[simp, grind =]
theorem isQuasiDominatedBy_iff {v : ℕ → Y} {u : ℕ → X} :
    IsQuasiDominatedBy 𝕜 v u ↔
      ∃ C > (0 : ℝ), ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
        ‖∑ n ∈ s, a n • v n‖ ≤ C * ‖∑ n ∈ s, a n • u n‖ := Iff.rfl

@[simp, grind =]
theorem isQuasiEquivalentSeq_iff {u : ℕ → X} {v : ℕ → Y} :
    IsQuasiEquivalentSeq 𝕜 u v ↔ IsQuasiDominatedBy 𝕜 u v ∧ IsQuasiDominatedBy 𝕜 v u := Iff.rfl

/-- Sequence domination is reflexive. -/
theorem IsQuasiDominatedBy.refl (u : ℕ → X) : IsQuasiDominatedBy 𝕜 u u :=
  ⟨1, one_pos, fun _ _ ↦ by simp⟩

/-- Sequence domination is transitive. -/
theorem IsQuasiDominatedBy.trans {w : ℕ → Z} {v : ℕ → Y} {u : ℕ → X}
    (hwv : IsQuasiDominatedBy 𝕜 w v) (hvu : IsQuasiDominatedBy 𝕜 v u) :
    IsQuasiDominatedBy 𝕜 w u := by
  rcases hwv with ⟨C₁, hC₁0, hC₁⟩; rcases hvu with ⟨C₂, hC₂0, hC₂⟩
  exact ⟨C₁ * C₂, mul_pos hC₁0 hC₂0, fun s a ↦
    (hC₁ s a).trans ((mul_le_mul_of_nonneg_left (hC₂ s a) hC₁0.le).trans_eq (mul_assoc _ _ _).symm)⟩

/-- Sequence equivalence is reflexive. -/
theorem IsQuasiEquivalentSeq.refl (u : ℕ → X) : IsQuasiEquivalentSeq 𝕜 u u := ⟨.refl u, .refl u⟩

/-- Sequence equivalence is symmetric. -/
theorem IsQuasiEquivalentSeq.symm {u : ℕ → X} {v : ℕ → Y} (h : IsQuasiEquivalentSeq 𝕜 u v) :
    IsQuasiEquivalentSeq 𝕜 v u := ⟨h.2, h.1⟩

/-- Sequence equivalence is transitive. -/
theorem IsQuasiEquivalentSeq.trans {u : ℕ → X} {v : ℕ → Y} {w : ℕ → Z}
    (huv : IsQuasiEquivalentSeq 𝕜 u v) (hvw : IsQuasiEquivalentSeq 𝕜 v w) :
    IsQuasiEquivalentSeq 𝕜 u w := ⟨huv.1.trans hvw.1, hvw.2.trans huv.2⟩

/-- Invariance of `IsQuasiDominatedBy` under precomposition with an injective map `φ : ℕ → ℕ`. -/
theorem IsQuasiDominatedBy.comp_injective {v : ℕ → Y} {u : ℕ → X} (hvu : IsQuasiDominatedBy 𝕜 v u)
    {φ : ℕ → ℕ} (hφ : Injective φ) : IsQuasiDominatedBy 𝕜 (v ∘ φ) (u ∘ φ) := by
  classical
  rcases hvu with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun s a ↦ ?_⟩
  let b : ℕ → 𝕜 := fun m ↦ if h : ∃ n ∈ s, φ n = m then a (Classical.choose h) else 0
  have hb : ∀ n ∈ s, b (φ n) = a n := fun n hn ↦ by
    have h : ∃ k ∈ s, φ k = φ n := ⟨n, hn, rfl⟩
    simp only [b, h, ↓reduceDIte]; rw [hφ (Classical.choose_spec h).2]
  have hsum_v : ∑ n ∈ s, a n • v (φ n) = ∑ m ∈ s.image φ, b m • v m := by
    rw [sum_image fun _ _ _ _ h ↦ hφ h]; exact sum_congr rfl fun n hn ↦ by rw [hb n hn]
  have hsum_u : ∑ n ∈ s, a n • u (φ n) = ∑ m ∈ s.image φ, b m • u m := by
    rw [sum_image fun _ _ _ _ h ↦ hφ h]; exact sum_congr rfl fun n hn ↦ by rw [hb n hn]
  simp only [comp_apply]; rw [hsum_v, hsum_u]; exact hC (s.image φ) b

/-- Invariance of `IsQuasiEquivalentSeq` under precomposition with an injective map `φ : ℕ → ℕ`. -/
theorem IsQuasiEquivalentSeq.comp_injective {u : ℕ → X} {v : ℕ → Y}
    (huv : IsQuasiEquivalentSeq 𝕜 u v) {φ : ℕ → ℕ} (hφ : Injective φ) :
    IsQuasiEquivalentSeq 𝕜 (u ∘ φ) (v ∘ φ) :=
  ⟨huv.1.comp_injective hφ, huv.2.comp_injective hφ⟩

/-- Invariance of `IsQuasiEquivalentSeq` under precomposition with a permutation `π : ℕ ≃ ℕ`. -/
theorem IsQuasiEquivalentSeq.comp_equiv {u : ℕ → X} {v : ℕ → Y} (huv : IsQuasiEquivalentSeq 𝕜 u v)
    (π : ℕ ≃ ℕ) : IsQuasiEquivalentSeq 𝕜 (u ∘ π) (v ∘ π) :=
  huv.comp_injective π.injective

end SequencePredicates

section SequenceNormPredicates

/-- Predicate that a sequence `u : ℕ → X` is unit-normalized (`∀ n, ‖u n‖ = 1`). -/
def IsQuasiNormalizedSeq {X : Type*} [Norm X] (u : ℕ → X) : Prop := ∀ n : ℕ, ‖u n‖ = 1

@[simp, grind =]
theorem isQuasiNormalizedSeq_iff {X : Type*} [Norm X] {u : ℕ → X} :
    IsQuasiNormalizedSeq u ↔ ∀ n : ℕ, ‖u n‖ = 1 := Iff.rfl

/-- Predicate that a sequence `u : ℕ → X` is seminormalized (`0 < c ≤ ‖u k‖ ≤ C`). -/
def IsQuasiSeminormalizedSeq {X : Type*} [Norm X] (u : ℕ → X) : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ k : ℕ, c ≤ ‖u k‖ ∧ ‖u k‖ ≤ C

@[simp, grind =]
theorem isQuasiSeminormalizedSeq_iff {X : Type*} [Norm X] {u : ℕ → X} :
    IsQuasiSeminormalizedSeq u ↔ ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ k : ℕ, c ≤ ‖u k‖ ∧ ‖u k‖ ≤ C := Iff.rfl

/-- Every unit-normalized sequence is seminormalized. -/
theorem IsQuasiNormalizedSeq.isQuasiSeminormalizedSeq {X : Type*} [Norm X] {u : ℕ → X}
    (hu : IsQuasiNormalizedSeq u) : IsQuasiSeminormalizedSeq u :=
  ⟨1, one_pos, 1, fun k ↦ by simp [hu k]⟩

/-- Negative witness: the identically zero sequence fails `IsQuasiNormalizedSeq`. -/
theorem not_isQuasiNormalizedSeq_zero {X : Type*} [NormedAddCommGroup X] :
    ¬ IsQuasiNormalizedSeq (fun _ : ℕ ↦ (0 : X)) := fun h ↦ by simpa using h 0

/-- Negative witness: the identically zero sequence fails `IsQuasiSeminormalizedSeq`. -/
theorem not_isQuasiSeminormalizedSeq_zero {X : Type*} [NormedAddCommGroup X] :
    ¬ IsQuasiSeminormalizedSeq (fun _ : ℕ ↦ (0 : X)) := by
  rintro ⟨c, hc, _, hC⟩; linarith [(hC 0).1, show ‖(0 : X)‖ = 0 from norm_zero]

end SequenceNormPredicates

/-! ### Section 3: Quasi-normed unconditional bases, normalization, and UTAP -/

section UnconditionalBasisDefs

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [TopologicalSpace X]

/-- A biorthogonal pair `(u, e)` is a quasi-normed unconditional basis of `X` over `𝕜` if every
`x : X` expands unconditionally as `∑ i, e i x • u i` and the finite coordinate multiplier
operators satisfy a uniform bound `‖∑ i ∈ σ, (β i * e i x) • u i‖ ≤ K * ‖x‖` with `1 ≤ K`. -/
def IsQuasiUnconditionalBasis (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)) : Prop :=
  (∀ i j, e i (u j) = if i = j then 1 else 0) ∧
    (∀ x : X, HasSum (fun i ↦ e i x • u i) x) ∧
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : X) (σ : Finset ℕ) (β : ℕ → 𝕜),
      (∀ i ∈ σ, ‖β i‖ ≤ 1) → ‖∑ i ∈ σ, (β i * e i x) • u i‖ ≤ K * ‖x‖

@[simp, grind =]
theorem isQuasiUnconditionalBasis_iff (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)) :
    IsQuasiUnconditionalBasis u e ↔
      (∀ i j, e i (u j) = if i = j then 1 else 0) ∧
        (∀ x : X, HasSum (fun i ↦ e i x • u i) x) ∧
        ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : X) (σ : Finset ℕ) (β : ℕ → 𝕜),
          (∀ i ∈ σ, ‖β i‖ ≤ 1) → ‖∑ i ∈ σ, (β i * e i x) • u i‖ ≤ K * ‖x‖ := Iff.rfl

/-- Normalized quasi-normed unconditional basis: `IsQuasiUnconditionalBasis u e` and
`∀ n, ‖u n‖ = 1`. -/
def IsNormalizedQuasiUnconditionalBasis (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)) : Prop :=
  IsQuasiUnconditionalBasis u e ∧ ∀ n : ℕ, ‖u n‖ = 1

@[simp, grind =]
theorem isNormalizedQuasiUnconditionalBasis_iff (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)) :
    IsNormalizedQuasiUnconditionalBasis u e ↔
      IsQuasiUnconditionalBasis u e ∧ ∀ n : ℕ, ‖u n‖ = 1 := Iff.rfl

/-- Seminormalized quasi-normed unconditional basis: `IsQuasiUnconditionalBasis u e` and
`IsQuasiSeminormalizedSeq u`. -/
def IsSeminormalizedQuasiUnconditionalBasis (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)) : Prop :=
  IsQuasiUnconditionalBasis u e ∧ IsQuasiSeminormalizedSeq u

@[simp, grind =]
theorem isSeminormalizedQuasiUnconditionalBasis_iff (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)) :
    IsSeminormalizedQuasiUnconditionalBasis u e ↔
      IsQuasiUnconditionalBasis u e ∧ IsQuasiSeminormalizedSeq u := Iff.rfl

/-- Every basis vector of a quasi-normed unconditional basis is nonzero. -/
theorem IsQuasiUnconditionalBasis.basis_ne_zero {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)}
    (h : IsQuasiUnconditionalBasis u e) (n : ℕ) : u n ≠ 0 := fun h0 ↦ by
  have h1 := h.1 n n; simp [h0] at h1

/-- Evaluating `e i` on `∑ n ∈ σ, a n • u n` returns `a i` if `i ∈ σ` and `0` otherwise. -/
theorem IsQuasiUnconditionalBasis.eval_sum {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)}
    (h : IsQuasiUnconditionalBasis u e) (σ : Finset ℕ) (a : ℕ → 𝕜) (i : ℕ) :
    e i (∑ n ∈ σ, a n • u n) = if i ∈ σ then a i else 0 := by
  classical
  rw [map_sum]; simp only [map_smul, h.1, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq]

/-- Linear independence over `𝕜` of any quasi-normed unconditional basis sequence. -/
theorem IsQuasiUnconditionalBasis.linearIndependent {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)}
    (h : IsQuasiUnconditionalBasis u e) : LinearIndependent 𝕜 u := by
  rw [linearIndependent_iff']; intro s g hg i hi
  have happ := congrArg (e i) hg; rwa [h.eval_sum, ite_eq_left hi, map_zero] at happ

/-- No finitely generated `𝕜`-module admits a quasi-normed unconditional basis. -/
theorem not_exists_isQuasiUnconditionalBasis_of_moduleFinite [Module.Finite 𝕜 X] :
    ¬ ∃ (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)), IsQuasiUnconditionalBasis u e := by
  rintro ⟨u, e, hu⟩; have : Finite ℕ := hu.linearIndependent.finite; exact not_finite ℕ

/-- Every normalized quasi-normed unconditional basis is seminormalized. -/
theorem IsNormalizedQuasiUnconditionalBasis.isSeminormalizedQuasiUnconditionalBasis
    {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)} (h : IsNormalizedQuasiUnconditionalBasis u e) :
    IsSeminormalizedQuasiUnconditionalBasis u e :=
  ⟨h.1, IsQuasiNormalizedSeq.isQuasiSeminormalizedSeq h.2⟩

/-- Permutation invariance of `IsQuasiUnconditionalBasis`. -/
theorem IsQuasiUnconditionalBasis.comp_equiv {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)}
    (h : IsQuasiUnconditionalBasis u e) (π : ℕ ≃ ℕ) :
    IsQuasiUnconditionalBasis (u ∘ π) (e ∘ π) := by
  rcases h with ⟨hbio, hsum, K, hK1, hmult⟩
  refine ⟨fun i j ↦ by simp [hbio (π i) (π j), π.injective.eq_iff],
    fun x ↦ π.hasSum_iff.mpr (hsum x), K, hK1, fun x σ β hβ ↦ ?_⟩
  classical
  have hrew : (∑ i ∈ σ, (β i * e (π i) x) • u (π i)) =
      ∑ j ∈ σ.image π, (β (π.symm j) * e j x) • u j := by
    rw [sum_image fun _ _ _ _ h ↦ π.injective h]; exact sum_congr rfl fun i _ ↦ by simp
  change ‖∑ i ∈ σ, (β i * e (π i) x) • u (π i)‖ ≤ K * ‖x‖
  rw [hrew]
  refine hmult x (σ.image π) (fun j ↦ β (π.symm j)) fun j hj ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; simpa using hβ i hi

/-- Permutation invariance of `IsNormalizedQuasiUnconditionalBasis`. -/
theorem IsNormalizedQuasiUnconditionalBasis.comp_equiv {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)}
    (h : IsNormalizedQuasiUnconditionalBasis u e) (π : ℕ ≃ ℕ) :
    IsNormalizedQuasiUnconditionalBasis (u ∘ π) (e ∘ π) :=
  ⟨h.1.comp_equiv π, fun n ↦ h.2 (π n)⟩

end UnconditionalBasisDefs

section UTAPDefs

/-- Uniqueness of quasi-normed unconditional basis up to equivalence and permutation (UTAP) over
`𝕜`: `X` admits a normalized quasi-normed unconditional basis and any two normalized quasi-normed
unconditional bases of `X` are equivalent up to a permutation `π : ℕ ≃ ℕ`. -/
def HasUTAPQuasiUnconditionalBasis (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Norm X] [TopologicalSpace X] : Prop :=
  (∃ (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)), IsNormalizedQuasiUnconditionalBasis u e) ∧
    ∀ (u v : ℕ → X) (eu ev : ℕ → (X →L[𝕜] 𝕜)),
      IsNormalizedQuasiUnconditionalBasis u eu →
      IsNormalizedQuasiUnconditionalBasis v ev →
        ∃ π : ℕ ≃ ℕ, IsQuasiEquivalentSeq 𝕜 u (v ∘ π)

@[simp, grind =]
theorem hasUTAPQuasiUnconditionalBasis_iff (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [TopologicalSpace X] :
    HasUTAPQuasiUnconditionalBasis 𝕜 X ↔
      (∃ (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)), IsNormalizedQuasiUnconditionalBasis u e) ∧
        ∀ (u v : ℕ → X) (eu ev : ℕ → (X →L[𝕜] 𝕜)),
          IsNormalizedQuasiUnconditionalBasis u eu →
          IsNormalizedQuasiUnconditionalBasis v ev →
            ∃ π : ℕ ≃ ℕ, IsQuasiEquivalentSeq 𝕜 u (v ∘ π) := Iff.rfl

/-- No finitely generated `𝕜`-module satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem not_hasUTAPQuasiUnconditionalBasis_of_moduleFinite {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [TopologicalSpace X] [Module.Finite 𝕜 X] :
    ¬ HasUTAPQuasiUnconditionalBasis 𝕜 X := by
  rintro ⟨⟨u, e, hu, -⟩, -⟩
  exact not_exists_isQuasiUnconditionalBasis_of_moduleFinite ⟨u, e, hu⟩

end UTAPDefs

section RCLikeQuasiNormProps

section NormalizeDefs

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X] [Norm X]

/-- Unit-norm rescaling `n ↦ (‖u n‖ : 𝕜)⁻¹ • u n` of a sequence `u : ℕ → X` over `ℝ` or `ℂ`. -/
noncomputable def quasiNormalizedBasis (u : ℕ → X) (n : ℕ) : X :=
  ((‖u n‖ : 𝕜))⁻¹ • u n

variable {𝕜}

@[simp, grind =]
theorem quasiNormalizedBasis_apply (u : ℕ → X) (n : ℕ) :
    quasiNormalizedBasis 𝕜 u n = ((‖u n‖ : 𝕜))⁻¹ • u n := (rfl)

theorem quasiNormalizedBasis_def (u : ℕ → X) :
    quasiNormalizedBasis 𝕜 u = fun n ↦ ((‖u n‖ : 𝕜))⁻¹ • u n := (rfl)

variable [TopologicalSpace X]

/-- Rescaled coordinate functionals `n ↦ (‖u n‖ : 𝕜) • e n` paired with `quasiNormalizedBasis`. -/
noncomputable def quasiNormalizedDual (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)) (n : ℕ) : X →L[𝕜] 𝕜 :=
  (‖u n‖ : 𝕜) • e n

@[simp, grind =]
theorem quasiNormalizedDual_apply (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)) (n : ℕ) (x : X) :
    quasiNormalizedDual u e n x = (‖u n‖ : 𝕜) * e n x := (rfl)

theorem quasiNormalizedDual_def (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)) :
    quasiNormalizedDual u e = fun n ↦ (‖u n‖ : 𝕜) • e n := (rfl)

end NormalizeDefs

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
  [AddCommGroup Y] [Module 𝕜 Y] [Norm Y] [UniformSpace Y] [Bornology Y]

/-- Every basis vector of a quasi-normed unconditional basis in a quasi-normed space has strictly
positive norm. -/
theorem IsQuasiUnconditionalBasis.norm_basis_pos {KX : ℝ} (hX : IsQuasiNormedSpace 𝕜 X KX)
    {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)} (hu : IsQuasiUnconditionalBasis u e) (n : ℕ) :
    0 < ‖u n‖ :=
  lt_of_le_of_ne (hX.norm_nonneg (u n))
    (Ne.symm (mt (hX.norm_eq_zero (u n)).mp (hu.basis_ne_zero n)))

/-- Normalizing a quasi-normed unconditional basis in a quasi-normed space over `ℝ` or `ℂ` yields
a normalized quasi-normed unconditional basis. -/
theorem IsQuasiUnconditionalBasis.isNormalizedQuasiUnconditionalBasis_normalize {KX : ℝ}
    (hX : IsQuasiNormedSpace 𝕜 X KX) {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)}
    (hu : IsQuasiUnconditionalBasis u e) :
    IsNormalizedQuasiUnconditionalBasis (quasiNormalizedBasis 𝕜 u) (quasiNormalizedDual u e) := by
  have hpos : ∀ n, 0 < ‖u n‖ := hu.norm_basis_pos hX
  have hne : ∀ n, ((‖u n‖ : 𝕜)) ≠ 0 := fun n ↦ RCLike.ofReal_ne_zero.mpr (hpos n).ne'
  rcases hu with ⟨hbio, hsum, K, hK1, hmult⟩
  have hterm : ∀ (n : ℕ) (γ : 𝕜) (x : X),
      (γ * quasiNormalizedDual u e n x) • quasiNormalizedBasis 𝕜 u n = (γ * e n x) • u n := by
    intro n γ x; rw [quasiNormalizedDual_apply, quasiNormalizedBasis_apply, smul_smul]; congr 1
    calc γ * ((‖u n‖ : 𝕜) * e n x) * ((‖u n‖ : 𝕜))⁻¹
        = γ * e n x * ((‖u n‖ : 𝕜) * ((‖u n‖ : 𝕜))⁻¹) := by ring
      _ = γ * e n x := by rw [mul_inv_cancel₀ (hne n), mul_one]
  refine ⟨⟨fun i j ↦ ?_, fun x ↦ (hsum x).congr_fun fun i ↦ by simpa [one_mul] using hterm i 1 x,
    K, hK1, fun x σ β hβ ↦ by simp_rw [hterm]; exact hmult x σ β hβ⟩, fun n ↦ ?_⟩
  · rw [quasiNormalizedDual_apply, quasiNormalizedBasis_apply, map_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [hbio i i, ite_eq_left rfl, mul_one, mul_inv_cancel₀ (hne i)]
    · rw [hbio i j, ite_eq_right hij, mul_zero, mul_zero]
  · rw [quasiNormalizedBasis_apply, hX.norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos (hpos n), inv_mul_cancel₀ (hpos n).ne']

/-- Every seminormalized quasi-normed unconditional basis in a quasi-normed space over `ℝ` or `ℂ`
is equivalent to its unit-norm rescaling `quasiNormalizedBasis`. -/
theorem IsSeminormalizedQuasiUnconditionalBasis.isQuasiEquivalentSeq_normalize {KX : ℝ}
    (hX : IsQuasiNormedSpace 𝕜 X KX) {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)}
    (hu : IsSeminormalizedQuasiUnconditionalBasis u e) :
    IsQuasiEquivalentSeq 𝕜 u (quasiNormalizedBasis 𝕜 u) := by
  obtain ⟨c, hc, C, hC⟩ := hu.2
  have hCpos : 0 < C := lt_of_lt_of_le hc ((hC 0).1.trans (hC 0).2)
  have hpos : ∀ n, 0 < ‖u n‖ := hu.1.norm_basis_pos hX
  obtain ⟨K, hK1, hmult⟩ := hu.1.2.2
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  refine ⟨⟨K * C, mul_pos hKpos hCpos, fun σ a ↦ ?_⟩,
    ⟨K * c⁻¹, mul_pos hKpos (inv_pos.mpr hc), fun σ a ↦ ?_⟩⟩
  · let y : X := ∑ n ∈ σ, a n • quasiNormalizedBasis 𝕜 u n
    have hnorm := hu.1.isNormalizedQuasiUnconditionalBasis_normalize hX
    let γ : ℕ → 𝕜 := fun i ↦ (C : 𝕜)⁻¹ * (‖u i‖ : 𝕜)
    have hγ : ∀ i ∈ σ, ‖γ i‖ ≤ 1 := fun i _ ↦ by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hCpos,
        abs_of_pos (hpos i), inv_mul_le_iff₀ hCpos, mul_one]; exact (hC i).2
    have hrew : (∑ n ∈ σ, a n • u n) = (C : 𝕜) • ∑ i ∈ σ, (γ i * e i y) • u i := by
      rw [smul_sum]; refine sum_congr rfl fun i hi ↦ ?_
      have heval : quasiNormalizedDual u e i y = a i := by
        simpa [y, hi] using hnorm.1.eval_sum σ a i
      rw [quasiNormalizedDual_apply] at heval
      have hCne : (C : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hCpos.ne'
      rw [smul_smul]; congr 1
      calc a i = (C : 𝕜) * (C : 𝕜)⁻¹ * a i := by rw [mul_inv_cancel₀ hCne, one_mul]
        _ = (C : 𝕜) * (γ i * e i y) := by dsimp [γ]; rw [← heval]; ring
    rw [hrew, hX.norm_smul, RCLike.norm_ofReal, abs_of_pos hCpos]
    exact (mul_le_mul_of_nonneg_left (hmult y σ γ hγ) hCpos.le).trans_eq (by ring)
  · let x : X := ∑ n ∈ σ, a n • u n
    let γ : ℕ → 𝕜 := fun i ↦ (c : 𝕜) * ((‖u i‖ : 𝕜))⁻¹
    have hγ : ∀ i ∈ σ, ‖γ i‖ ≤ 1 := fun i _ ↦ by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hc,
        abs_of_pos (hpos i), mul_inv_le_iff₀ (hpos i), one_mul]; exact (hC i).1
    have hrew : (∑ n ∈ σ, a n • quasiNormalizedBasis 𝕜 u n) =
        (c : 𝕜)⁻¹ • ∑ i ∈ σ, (γ i * e i x) • u i := by
      rw [smul_sum]; refine sum_congr rfl fun i hi ↦ ?_
      rw [hu.1.eval_sum σ a i, ite_eq_left hi, quasiNormalizedBasis_apply, smul_smul, smul_smul]
      have hcne : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc.ne'
      dsimp only [γ]; congr 1
      calc a i * ((‖u i‖ : 𝕜))⁻¹ = ((c : 𝕜)⁻¹ * (c : 𝕜)) * (a i * ((‖u i‖ : 𝕜))⁻¹) := by
            rw [inv_mul_cancel₀ hcne, one_mul]
        _ = (c : 𝕜)⁻¹ * ((c : 𝕜) * ((‖u i‖ : 𝕜))⁻¹ * a i) := by ring
    rw [hrew, hX.norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (hmult x σ γ hγ) (inv_nonneg.mpr hc.le)).trans_eq (by ring)

/-- Seminormalized characterization of `HasUTAPQuasiUnconditionalBasis` in a quasi-normed space
over `ℝ` or `ℂ`. -/
theorem hasUTAPQuasiUnconditionalBasis_iff_seminormalized {KX : ℝ}
    (hX : IsQuasiNormedSpace 𝕜 X KX) :
    HasUTAPQuasiUnconditionalBasis 𝕜 X ↔
      (∃ (u : ℕ → X) (e : ℕ → (X →L[𝕜] 𝕜)), IsSeminormalizedQuasiUnconditionalBasis u e) ∧
        ∀ (u v : ℕ → X) (eu ev : ℕ → (X →L[𝕜] 𝕜)),
          IsSeminormalizedQuasiUnconditionalBasis u eu →
          IsSeminormalizedQuasiUnconditionalBasis v ev →
            ∃ π : ℕ ≃ ℕ, IsQuasiEquivalentSeq 𝕜 u (v ∘ π) := by
  refine ⟨fun ⟨⟨b, eb, hb⟩, huniq⟩ ↦
      ⟨⟨b, eb, hb.isSeminormalizedQuasiUnconditionalBasis⟩, fun u v eu ev hu hv ↦ ?_⟩,
    fun ⟨⟨b, eb, hb⟩, huniq⟩ ↦
      ⟨⟨_, _, hb.1.isNormalizedQuasiUnconditionalBasis_normalize hX⟩,
        fun u v eu ev hu hv ↦ huniq u v eu ev
          hu.isSeminormalizedQuasiUnconditionalBasis hv.isSeminormalizedQuasiUnconditionalBasis⟩⟩
  obtain ⟨π, hπ⟩ := huniq _ _ _ _ (hu.1.isNormalizedQuasiUnconditionalBasis_normalize hX)
    (hv.1.isNormalizedQuasiUnconditionalBasis_normalize hX)
  exact ⟨π, (hu.isQuasiEquivalentSeq_normalize hX).trans
    (hπ.trans ((hv.isQuasiEquivalentSeq_normalize hX).comp_equiv π).symm)⟩

/-- Pushing a quasi-normed unconditional basis forward along `T : X ≃L[𝕜] Y`. -/
theorem IsQuasiUnconditionalBasis.map_equiv {KX KY : ℝ} (hX : IsQuasiNormedSpace 𝕜 X KX)
    (hY : IsQuasiNormedSpace 𝕜 Y KY) (T : X ≃L[𝕜] Y) {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)}
    (hu : IsQuasiUnconditionalBasis u e) :
    IsQuasiUnconditionalBasis (T ∘ u) (fun n ↦ (e n).comp (T.symm : Y →L[𝕜] X)) := by
  rcases hu with ⟨hbio, hsum, K, hK1, hmult⟩
  obtain ⟨C₁, hC₁pos, _, hC₁⟩ := hX.exists_pos_hasQuasiOpBound hY (T : X →L[𝕜] Y)
  obtain ⟨C₂, _, _, hC₂⟩ := hY.exists_pos_hasQuasiOpBound hX (T.symm : Y →L[𝕜] X)
  let K' : ℝ := max 1 (C₁ * (K * C₂))
  refine ⟨fun i j ↦ by simp [hbio i j], fun y ↦ ?_, K', le_max_left _ _, fun y σ β hβ ↦ ?_⟩
  · simpa using (hsum (T.symm y)).mapL (T : X →L[𝕜] Y)
  · have hmap : (∑ i ∈ σ, (β i * ((e i).comp (T.symm : Y →L[𝕜] X)) y) • T (u i)) =
        T (∑ i ∈ σ, (β i * e i (T.symm y)) • u i) := by simp [map_sum]
    change ‖∑ i ∈ σ, (β i * ((e i).comp (T.symm : Y →L[𝕜] X)) y) • T (u i)‖ ≤ K' * ‖y‖
    rw [hmap]
    calc ‖T (∑ i ∈ σ, (β i * e i (T.symm y)) • u i)‖
        ≤ C₁ * ‖∑ i ∈ σ, (β i * e i (T.symm y)) • u i‖ := hC₁ _
      _ ≤ C₁ * (K * ‖T.symm y‖) := mul_le_mul_of_nonneg_left (hmult _ σ β hβ) hC₁pos.le
      _ ≤ C₁ * (K * (C₂ * ‖y‖)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hC₂ y) (zero_le_one.trans hK1)) hC₁pos.le
      _ = (C₁ * (K * C₂)) * ‖y‖ := by ring
      _ ≤ K' * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hY.norm_nonneg y)

/-- Pushing a seminormalized quasi-normed unconditional basis forward along `T : X ≃L[𝕜] Y`. -/
theorem IsSeminormalizedQuasiUnconditionalBasis.map_equiv {KX KY : ℝ}
    (hX : IsQuasiNormedSpace 𝕜 X KX) (hY : IsQuasiNormedSpace 𝕜 Y KY) (T : X ≃L[𝕜] Y)
    {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)} (hu : IsSeminormalizedQuasiUnconditionalBasis u e) :
    IsSeminormalizedQuasiUnconditionalBasis (T ∘ u) (fun n ↦ (e n).comp (T.symm : Y →L[𝕜] X)) := by
  obtain ⟨c, hc, C, hC⟩ := hu.2
  obtain ⟨C₁, hC₁pos, _, hC₁⟩ := hX.exists_pos_hasQuasiOpBound hY (T : X →L[𝕜] Y)
  obtain ⟨C₂, hC₂pos, _, hC₂⟩ := hY.exists_pos_hasQuasiOpBound hX (T.symm : Y →L[𝕜] X)
  refine ⟨hu.1.map_equiv hX hY T, c / C₂, div_pos hc hC₂pos, C₁ * C, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ hC₂pos, mul_comm]
    have hsymm : ‖u k‖ = ‖T.symm (T (u k))‖ := by rw [T.symm_apply_apply]
    exact (hC k).1.trans (hsymm.le.trans (hC₂ _))
  · exact (hC₁ (u k)).trans (mul_le_mul_of_nonneg_left (hC k).2 hC₁pos.le)

/-- Sequence equivalence is preserved under post-composition with `T : X ≃L[𝕜] Y`. -/
theorem isQuasiEquivalentSeq_comp_equiv {KX KY : ℝ}
    (hX : IsQuasiNormedSpace 𝕜 X KX) (hY : IsQuasiNormedSpace 𝕜 Y KY) (T : X ≃L[𝕜] Y)
    (u : ℕ → X) : IsQuasiEquivalentSeq 𝕜 (T ∘ u) u := by
  obtain ⟨C₁, hC₁pos, _, hC₁⟩ := hX.exists_pos_hasQuasiOpBound hY (T : X →L[𝕜] Y)
  obtain ⟨C₂, hC₂pos, _, hC₂⟩ := hY.exists_pos_hasQuasiOpBound hX (T.symm : Y →L[𝕜] X)
  refine ⟨⟨C₁, hC₁pos, fun s a ↦ ?_⟩, ⟨C₂, hC₂pos, fun s a ↦ ?_⟩⟩
  · have hmap : (∑ n ∈ s, a n • T (u n)) = T (∑ n ∈ s, a n • u n) := by simp [map_sum]
    change ‖∑ n ∈ s, a n • T (u n)‖ ≤ C₁ * ‖∑ n ∈ s, a n • u n‖
    rw [hmap]; exact hC₁ _
  · have hmap : (∑ n ∈ s, a n • u n) = T.symm (∑ n ∈ s, a n • T (u n)) := by simp [map_sum]
    rw [hmap]; exact hC₂ _

/-- Forward transfer of `HasUTAPQuasiUnconditionalBasis` along `T : X ≃L[𝕜] Y`. -/
theorem hasUTAPQuasiUnconditionalBasis_of_equiv {KX KY : ℝ}
    (hX : IsQuasiNormedSpace 𝕜 X KX) (hY : IsQuasiNormedSpace 𝕜 Y KY) (T : X ≃L[𝕜] Y)
    (hUTAP : HasUTAPQuasiUnconditionalBasis 𝕜 X) : HasUTAPQuasiUnconditionalBasis 𝕜 Y := by
  rw [hasUTAPQuasiUnconditionalBasis_iff_seminormalized hX] at hUTAP
  rw [hasUTAPQuasiUnconditionalBasis_iff_seminormalized hY]
  rcases hUTAP with ⟨⟨b, eb, hb⟩, huniq⟩
  refine ⟨⟨T ∘ b, _, hb.map_equiv hX hY T⟩, fun u v eu ev hu hv ↦ ?_⟩
  obtain ⟨π, hπ⟩ := huniq (T.symm ∘ u) (T.symm ∘ v) _ _
    (hu.map_equiv hY hX T.symm) (hv.map_equiv hY hX T.symm)
  exact ⟨π, (isQuasiEquivalentSeq_comp_equiv hY hX T.symm u).symm.trans
    (hπ.trans ((isQuasiEquivalentSeq_comp_equiv hY hX T.symm v).comp_equiv π))⟩

/-- Isomorphism invariance of `HasUTAPQuasiUnconditionalBasis` between quasi-normed spaces over
`ℝ` or `ℂ`. -/
theorem hasUTAPQuasiUnconditionalBasis_equiv_iff {KX KY : ℝ}
    (hX : IsQuasiNormedSpace 𝕜 X KX) (hY : IsQuasiNormedSpace 𝕜 Y KY) (T : X ≃L[𝕜] Y) :
    HasUTAPQuasiUnconditionalBasis 𝕜 X ↔ HasUTAPQuasiUnconditionalBasis 𝕜 Y :=
  ⟨hasUTAPQuasiUnconditionalBasis_of_equiv hX hY T,
    hasUTAPQuasiUnconditionalBasis_of_equiv hY hX T.symm⟩

end RCLikeQuasiNormProps

end NormedSpace

/-! ### Section 4: Interleaved product bases (`Prod`) -/

namespace Prod

section InterleavedDefs

variable {X Y : Type*} [Zero X] [Zero Y]

/-- Even-odd interleaved sequence on `X × Y` sending `2 * k ↦ (u k, 0)` and
`2 * k + 1 ↦ (0, v k)`. -/
def quasiInterleavedBasis (u : ℕ → X) (v : ℕ → Y) (n : ℕ) : X × Y :=
  if n % 2 = 0 then (u (n / 2), 0) else (0, v (n / 2))

@[simp, grind =]
theorem quasiInterleavedBasis_even (u : ℕ → X) (v : ℕ → Y) (k : ℕ) :
    quasiInterleavedBasis u v (2 * k) = (u k, 0) := by simp [quasiInterleavedBasis]

@[simp, grind =]
theorem quasiInterleavedBasis_odd (u : ℕ → X) (v : ℕ → Y) (k : ℕ) :
    quasiInterleavedBasis u v (2 * k + 1) = (0, v k) := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [quasiInterleavedBasis, hmod, hdiv]

theorem quasiInterleavedBasis_def (u : ℕ → X) (v : ℕ → Y) :
    quasiInterleavedBasis u v =
      fun n ↦ if n % 2 = 0 then (u (n / 2), 0) else (0, v (n / 2)) := (rfl)

end InterleavedDefs

section InterleavedDualDefs

variable {𝕜 X Y : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
  [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]

/-- Even-odd interleaved continuous linear functionals on `X × Y` paired with
`Prod.quasiInterleavedBasis`. -/
def quasiInterleavedDual (eu : ℕ → (X →L[𝕜] 𝕜)) (ev : ℕ → (Y →L[𝕜] 𝕜)) (n : ℕ) :
    (X × Y) →L[𝕜] 𝕜 :=
  if n % 2 = 0 then (eu (n / 2)).comp (ContinuousLinearMap.fst 𝕜 X Y)
  else (ev (n / 2)).comp (ContinuousLinearMap.snd 𝕜 X Y)

@[simp, grind =]
theorem quasiInterleavedDual_even (eu : ℕ → (X →L[𝕜] 𝕜)) (ev : ℕ → (Y →L[𝕜] 𝕜)) (k : ℕ)
    (p : X × Y) : quasiInterleavedDual eu ev (2 * k) p = eu k p.1 := by simp [quasiInterleavedDual]

@[simp, grind =]
theorem quasiInterleavedDual_odd (eu : ℕ → (X →L[𝕜] 𝕜)) (ev : ℕ → (Y →L[𝕜] 𝕜)) (k : ℕ)
    (p : X × Y) : quasiInterleavedDual eu ev (2 * k + 1) p = ev k p.2 := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [quasiInterleavedDual, hmod, hdiv]

theorem quasiInterleavedDual_def (eu : ℕ → (X →L[𝕜] 𝕜)) (ev : ℕ → (Y →L[𝕜] 𝕜)) :
    quasiInterleavedDual eu ev =
      fun n ↦ if n % 2 = 0 then (eu (n / 2)).comp (ContinuousLinearMap.fst 𝕜 X Y)
        else (ev (n / 2)).comp (ContinuousLinearMap.snd 𝕜 X Y) := (rfl)

end InterleavedDualDefs

private lemma sum_fst_smul_quasiInterleavedBasis {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [AddCommMonoid Y] [Module 𝕜 Y]
    (u : ℕ → X) (v : ℕ → Y) (γ : ℕ → 𝕜) (σ : Finset ℕ) :
    ∑ i ∈ σ, (γ i • quasiInterleavedBasis u v i).1 =
      ∑ k ∈ (σ.filter (fun i ↦ i % 2 = 0)).image (fun i ↦ i / 2), γ (2 * k) • u k := by
  rw [sum_split_even_odd (fun i ↦ (γ i • quasiInterleavedBasis u v i).1) σ]; simp

private lemma sum_snd_smul_quasiInterleavedBasis {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [AddCommMonoid Y] [Module 𝕜 Y]
    (u : ℕ → X) (v : ℕ → Y) (γ : ℕ → 𝕜) (σ : Finset ℕ) :
    ∑ i ∈ σ, (γ i • quasiInterleavedBasis u v i).2 =
      ∑ k ∈ (σ.filter (fun i ↦ i % 2 = 1)).image (fun i ↦ i / 2), γ (2 * k + 1) • v k := by
  rw [sum_split_even_odd (fun i ↦ (γ i • quasiInterleavedBasis u v i).2) σ]; simp

section InterleavedBases

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
  [AddCommGroup Y] [Module 𝕜 Y] [Norm Y] [UniformSpace Y] [Bornology Y]

/-- Interleaving quasi-normed unconditional bases of quasi-normed spaces `X` and `Y` produces a
quasi-normed unconditional basis of `X × Y`. -/
theorem isQuasiUnconditionalBasis_interleaved {KX KY : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX) (hY : NormedSpace.IsQuasiNormedSpace 𝕜 Y KY)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} {v : ℕ → Y} {ev : ℕ → (Y →L[𝕜] 𝕜)}
    (hu : NormedSpace.IsQuasiUnconditionalBasis u eu)
    (hv : NormedSpace.IsQuasiUnconditionalBasis v ev) :
    NormedSpace.IsQuasiUnconditionalBasis (quasiInterleavedBasis u v)
      (quasiInterleavedDual eu ev) := by
  rcases hu with ⟨hbio_u, hsum_u, Ku, hKu1, hmult_u⟩
  rcases hv with ⟨hbio_v, hsum_v, Kv, hKv1, hmult_v⟩
  let K : ℝ := max Ku Kv
  refine ⟨fun i j ↦ ?_, fun p ↦ ?_, K, hKu1.trans (le_max_left _ _), fun p σ β hβ ↦ ?_⟩
  · rcases Nat.even_or_odd' i with ⟨ki, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' j with ⟨kj, rfl | rfl⟩
    · simp [show (2 * ki = 2 * kj) ↔ ki = kj by omega, hbio_u ki kj]
    · simp [show 2 * ki ≠ 2 * kj + 1 by omega]
    · simp [show 2 * ki + 1 ≠ 2 * kj by omega]
    · simp [hbio_v ki kj]
  · refine HasSum.prodMk
      (f := fun i ↦ (quasiInterleavedDual eu ev i p • quasiInterleavedBasis u v i).1)
      (g := fun i ↦ (quasiInterleavedDual eu ev i p • quasiInterleavedBasis u v i).2) ?_ ?_
    · rw [HasSum, SummationFilter.unconditional_filter, hX.tendsto_iff_norm_sub_tendsto,
        Metric.tendsto_atTop]
      intro ε hε
      have hux := hsum_u p.1
      rw [HasSum, SummationFilter.unconditional_filter, hX.tendsto_iff_norm_sub_tendsto,
        Metric.tendsto_atTop] at hux
      obtain ⟨s₀, hs₀⟩ := hux ε hε
      refine ⟨s₀.image (fun k ↦ 2 * k), fun σ hσ ↦ ?_⟩
      rw [sum_fst_smul_quasiInterleavedBasis]; simp only [quasiInterleavedDual_even]
      exact hs₀ _ fun k hk ↦ mem_image.mpr
        ⟨2 * k, mem_filter.mpr ⟨hσ (mem_image_of_mem _ hk), by omega⟩, by omega⟩
    · rw [HasSum, SummationFilter.unconditional_filter, hY.tendsto_iff_norm_sub_tendsto,
        Metric.tendsto_atTop]
      intro ε hε
      have hvy := hsum_v p.2
      rw [HasSum, SummationFilter.unconditional_filter, hY.tendsto_iff_norm_sub_tendsto,
        Metric.tendsto_atTop] at hvy
      obtain ⟨s₀, hs₀⟩ := hvy ε hε
      refine ⟨s₀.image (fun k ↦ 2 * k + 1), fun σ hσ ↦ ?_⟩
      rw [sum_snd_smul_quasiInterleavedBasis]; simp only [quasiInterleavedDual_odd]
      exact hs₀ _ fun k hk ↦ mem_image.mpr
        ⟨2 * k + 1, mem_filter.mpr ⟨hσ (mem_image_of_mem _ hk), by omega⟩, by omega⟩
  · rw [Prod.norm_def, max_le_iff]
    constructor
    · rw [Prod.fst_sum, sum_fst_smul_quasiInterleavedBasis]; simp only [quasiInterleavedDual_even]
      refine (hmult_u p.1 _ (fun k ↦ β (2 * k)) fun k hk ↦ ?_).trans
        (mul_le_mul (le_max_left _ _) (norm_fst_le p) (hX.norm_nonneg _)
          ((zero_le_one.trans hKu1).trans (le_max_left _ _)))
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      rw [show 2 * (i / 2) = i by have := (mem_filter.mp hi).2; omega]
      exact hβ i (mem_filter.mp hi).1
    · rw [Prod.snd_sum, sum_snd_smul_quasiInterleavedBasis]; simp only [quasiInterleavedDual_odd]
      refine (hmult_v p.2 _ (fun k ↦ β (2 * k + 1)) fun k hk ↦ ?_).trans
        (mul_le_mul (le_max_right _ _) (norm_snd_le p) (hY.norm_nonneg _)
          ((zero_le_one.trans hKu1).trans (le_max_left _ _)))
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      rw [show 2 * (i / 2) + 1 = i by have := (mem_filter.mp hi).2; omega]
      exact hβ i (mem_filter.mp hi).1

/-- Interleaving normalized quasi-normed unconditional bases of quasi-normed spaces `X` and `Y`
produces a normalized quasi-normed unconditional basis of `X × Y`. -/
theorem isNormalizedQuasiUnconditionalBasis_interleaved {KX KY : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX) (hY : NormedSpace.IsQuasiNormedSpace 𝕜 Y KY)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} {v : ℕ → Y} {ev : ℕ → (Y →L[𝕜] 𝕜)}
    (hu : NormedSpace.IsNormalizedQuasiUnconditionalBasis u eu)
    (hv : NormedSpace.IsNormalizedQuasiUnconditionalBasis v ev) :
    NormedSpace.IsNormalizedQuasiUnconditionalBasis (quasiInterleavedBasis u v)
      (quasiInterleavedDual eu ev) := by
  refine ⟨isQuasiUnconditionalBasis_interleaved hX hY hu.1 hv.1, fun n ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [Prod.norm_def, hu.2 k, hY.norm_zero]
  · simp [Prod.norm_def, hv.2 k, hX.norm_zero]

end InterleavedBases

end Prod

/-! ### Section 5: Complex-to-real restriction and zero-summand reduction -/

namespace NormedSpace

section ComplexToRealDefs

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- Interleaved real basis sequence `2 * k ↦ u k`, `2 * k + 1 ↦ I • u k` associated to
`u : ℕ → X` in a complex module `X`. -/
noncomputable def quasiRealBasis (u : ℕ → X) (m : ℕ) : X :=
  if m % 2 = 0 then u (m / 2) else (Complex.I : ℂ) • u (m / 2)

@[simp, grind =]
theorem quasiRealBasis_even (u : ℕ → X) (k : ℕ) : quasiRealBasis u (2 * k) = u k := by
  simp [quasiRealBasis]

@[simp, grind =]
theorem quasiRealBasis_odd (u : ℕ → X) (k : ℕ) :
    quasiRealBasis u (2 * k + 1) = (Complex.I : ℂ) • u k := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [quasiRealBasis, hdiv]

theorem quasiRealBasis_def (u : ℕ → X) (m : ℕ) :
    quasiRealBasis u m = if m % 2 = 0 then u (m / 2) else (Complex.I : ℂ) • u (m / 2) := (rfl)

variable [Module ℝ X] [IsScalarTower ℝ ℂ X] [TopologicalSpace X]

/-- Interleaved real coordinate functionals `2 * k ↦ Re ∘ e k`, `2 * k + 1 ↦ Im ∘ e k` associated
to `e : ℕ → (X →L[ℂ] ℂ)`. -/
noncomputable def quasiRealDual (e : ℕ → (X →L[ℂ] ℂ)) (m : ℕ) : X →L[ℝ] ℝ :=
  if m % 2 = 0 then Complex.reCLM.comp ((e (m / 2)).restrictScalars ℝ)
  else Complex.imCLM.comp ((e (m / 2)).restrictScalars ℝ)

@[simp, grind =]
theorem quasiRealDual_even (e : ℕ → (X →L[ℂ] ℂ)) (k : ℕ) (x : X) :
    quasiRealDual e (2 * k) x = (e k x).re := by simp [quasiRealDual]

@[simp, grind =]
theorem quasiRealDual_odd (e : ℕ → (X →L[ℂ] ℂ)) (k : ℕ) (x : X) :
    quasiRealDual e (2 * k + 1) x = (e k x).im := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [quasiRealDual, hdiv]

theorem quasiRealDual_def (e : ℕ → (X →L[ℂ] ℂ)) (m : ℕ) :
    quasiRealDual e m =
      if m % 2 = 0 then Complex.reCLM.comp ((e (m / 2)).restrictScalars ℝ)
      else Complex.imCLM.comp ((e (m / 2)).restrictScalars ℝ) := (rfl)

end ComplexToRealDefs

section ComplexToRealTheorems

private lemma norm_sum_real_proj_smul_le {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [TopologicalSpace X] [Norm X] {K : ℝ} {u : ℕ → X}
    {e : ℕ → (X →L[ℂ] ℂ)}
    (hmult : ∀ (x : X) (σ : Finset ℕ) (β : ℕ → ℂ), (∀ i ∈ σ, ‖β i‖ ≤ 1) →
      ‖∑ i ∈ σ, (β i * e i x) • u i‖ ≤ K * ‖x‖)
    {f : ℂ → ℝ} (hf : ∀ z : ℂ, |f z| ≤ ‖z‖) (hf0 : f 0 = 0)
    (x : X) (τ : Finset ℕ) (γ : ℕ → ℝ) (hγ : ∀ k ∈ τ, ‖γ k‖ ≤ 1) :
    ‖∑ k ∈ τ, (γ k * f (e k x)) • u k‖ ≤ K * ‖x‖ := by
  classical
  let β : ℕ → ℂ := fun k ↦ if e k x = 0 then 0 else ((γ k * f (e k x) : ℝ) : ℂ) / e k x
  have hβ : ∀ k ∈ τ, ‖β k‖ ≤ 1 := fun k hk ↦ by
    dsimp only [β]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        div_le_one (norm_pos_iff.mpr h0)]
      exact (mul_le_mul (by simpa [Real.norm_eq_abs] using hγ k hk) (hf (e k x))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have heq : (∑ k ∈ τ, (γ k * f (e k x)) • u k) = ∑ k ∈ τ, (β k * e k x) • u k :=
    sum_congr rfl fun k _ ↦ by
      dsimp only [β]; by_cases h0 : e k x = 0
      · simp [h0, hf0]
      · rw [ite_eq_right h0, div_mul_cancel₀ _ h0, ← algebraMap_smul ℂ]; rfl
  rw [heq]; exact hmult x τ β hβ

private lemma norm_sum_real_im_smul_le {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [Norm X] [UniformSpace X] [Bornology X] {KX K : ℝ}
    (hX : IsQuasiNormedSpace ℂ X KX) {u : ℕ → X} {e : ℕ → (X →L[ℂ] ℂ)}
    (hmult : ∀ (x : X) (σ : Finset ℕ) (β : ℕ → ℂ), (∀ i ∈ σ, ‖β i‖ ≤ 1) →
      ‖∑ i ∈ σ, (β i * e i x) • u i‖ ≤ K * ‖x‖)
    (x : X) (τ : Finset ℕ) (γ : ℕ → ℝ) (hγ : ∀ k ∈ τ, ‖γ k‖ ≤ 1) :
    ‖∑ k ∈ τ, (γ k * (e k x).im) • ((Complex.I : ℂ) • u k)‖ ≤ K * ‖x‖ := by
  have heq : (∑ k ∈ τ, (γ k * (e k x).im) • ((Complex.I : ℂ) • u k)) =
      (Complex.I : ℂ) • ∑ k ∈ τ, (γ k * (e k x).im) • u k := by
    rw [smul_sum]; exact sum_congr rfl fun k _ ↦ by rw [smul_comm]
  rw [heq, hX.norm_smul, Complex.norm_I, one_mul]
  exact norm_sum_real_proj_smul_le hmult Complex.abs_im_le_norm Complex.zero_im x τ γ hγ

/-- **Complex-to-real restriction of quasi-normed unconditional bases**: if `(X, ‖·‖)` is a
`KX`-quasi-normed space over `ℂ` with compatible `ℝ`-scalar action and `(u, e)` is a complex
quasi-normed unconditional basis, then `(quasiRealBasis u, quasiRealDual e)` is a real
quasi-normed unconditional basis of `X`. -/
theorem IsQuasiUnconditionalBasis.real_of_complex {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : IsQuasiNormedSpace ℂ X KX) {u : ℕ → X} {e : ℕ → (X →L[ℂ] ℂ)}
    (hu : IsQuasiUnconditionalBasis u e) :
    IsQuasiUnconditionalBasis (quasiRealBasis u) (quasiRealDual e) := by
  classical
  have hX_real : IsQuasiNormedSpace ℝ X KX :=
    ⟨hX.1, hX.2.1, hX.2.2.1, fun r x ↦ by
      rw [← algebraMap_smul ℂ, hX.norm_smul]; simp, hX.2.2.2.2⟩
  rcases hu with ⟨hbio, hsum, K, hK1, hmult⟩
  have hKX1 : 1 ≤ KX := hX.one_le
  refine ⟨fun i j ↦ ?_, fun x ↦ ?_, 2 * KX * K, by nlinarith, fun x σ γ hγ ↦ ?_⟩
  · rcases Nat.even_or_odd' i with ⟨ki, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' j with ⟨kj, rfl | rfl⟩
    · simp only [quasiRealDual_even, quasiRealBasis_even, hbio ki kj]
      by_cases hk : ki = kj <;> simp [hk]
    · simp only [quasiRealDual_even, quasiRealBasis_odd, map_smul, hbio ki kj,
        ite_eq_right (by omega : 2 * ki ≠ 2 * kj + 1)]
      by_cases hk : ki = kj <;> simp [hk]
    · simp only [quasiRealDual_odd, quasiRealBasis_even, hbio ki kj,
        ite_eq_right (by omega : 2 * ki + 1 ≠ 2 * kj)]
      by_cases hk : ki = kj <;> simp [hk]
    · simp only [quasiRealDual_odd, quasiRealBasis_odd, map_smul, hbio ki kj,
        show (2 * ki + 1 = 2 * kj + 1) ↔ ki = kj by omega]
      by_cases hk : ki = kj <;> simp [hk]
  · rw [HasSum, SummationFilter.unconditional_filter, hX_real.tendsto_iff_norm_sub_tendsto,
      Metric.tendsto_atTop]
    intro ε hε
    have hx := hsum x
    rw [HasSum, SummationFilter.unconditional_filter, hX.tendsto_iff_norm_sub_tendsto,
      Metric.tendsto_atTop] at hx
    have hpos_den : 0 < KX * (1 + 4 * KX ^ 2 * K) := by positivity
    let δ : ℝ := ε / (KX * (1 + 4 * KX ^ 2 * K))
    obtain ⟨s₀, hs₀⟩ := hx δ (div_pos hε hpos_den)
    let N : ℕ := s₀.sup id + 1
    have hs₀_sub : s₀ ⊆ range N := fun k hk ↦
      mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    refine ⟨range (2 * N), fun σ hσ ↦ ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hX.norm_nonneg _)]
    let τ₀ : Finset ℕ := (σ.filter (fun m ↦ m % 2 = 0)).image (fun m ↦ m / 2)
    let τ₁ : Finset ℕ := (σ.filter (fun m ↦ m % 2 = 1)).image (fun m ↦ m / 2)
    have hrN₀ : range N ⊆ τ₀ := fun k hk ↦ mem_image.mpr ⟨2 * k,
      mem_filter.mpr ⟨hσ (mem_range.mpr (by have := mem_range.mp hk; omega)), by simp⟩, by simp⟩
    have hrN₁ : range N ⊆ τ₁ := fun k hk ↦ mem_image.mpr ⟨2 * k + 1,
      mem_filter.mpr ⟨hσ (mem_range.mpr (by have := mem_range.mp hk; omega)), by omega⟩, by omega⟩
    have hdecomp_σ : (∑ m ∈ σ, quasiRealDual e m x • quasiRealBasis u m) - x =
        ((∑ k ∈ range N, e k x • u k) - x) +
        ((∑ k ∈ τ₀ \ range N, (1 * (e k x).re) • u k) +
          ∑ k ∈ τ₁ \ range N, (1 * (e k x).im) • ((Complex.I : ℂ) • u k)) := by
      rw [sum_split_even_odd (fun m ↦ quasiRealDual e m x • quasiRealBasis u m) σ]
      simp only [quasiRealDual_even, quasiRealBasis_even, quasiRealDual_odd, quasiRealBasis_odd,
        one_mul]
      rw [← sum_sdiff hrN₀, ← sum_sdiff hrN₁]
      have hpref : (∑ k ∈ range N, (e k x).re • u k) +
          ∑ k ∈ range N, (e k x).im • ((Complex.I : ℂ) • u k) = ∑ k ∈ range N, e k x • u k := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
        rw [← algebraMap_smul ℂ ((e k x).re), ← algebraMap_smul ℂ ((e k x).im), smul_smul,
          ← add_smul]
        congr 1; simpa [mul_comm] using Complex.re_add_im (e k x)
      rw [← hpref]; abel
    have hnorm_N : ‖(∑ k ∈ range N, e k x • u k) - x‖ < δ := by
      simpa [Real.dist_0_eq_abs, abs_of_nonneg (hX.norm_nonneg _)] using hs₀ (range N) hs₀_sub
    have htail_bound : ∀ ρ : Finset ℕ, Disjoint ρ (range N) →
        ‖∑ k ∈ ρ, e k x • u k‖ ≤ 2 * KX * δ := fun ρ hdisj ↦ by
      have hu_union : ‖(∑ k ∈ range N ∪ ρ, e k x • u k) - x‖ < δ := by
        simpa [Real.dist_0_eq_abs, abs_of_nonneg (hX.norm_nonneg _)] using
          hs₀ (range N ∪ ρ) (hs₀_sub.trans subset_union_left)
      have hdiff_eq : (∑ k ∈ ρ, e k x • u k) =
          ((∑ k ∈ range N ∪ ρ, e k x • u k) - x) + -((∑ k ∈ range N, e k x • u k) - x) := by
        rw [sum_union hdisj.symm]; abel
      rw [hdiff_eq]
      have hsum_le : ‖(∑ k ∈ range N ∪ ρ, e k x • u k) - x‖ +
          ‖-((∑ k ∈ range N, e k x • u k) - x)‖ ≤ δ + δ := by
        rw [hX.norm_neg]; exact add_le_add hu_union.le hnorm_N.le
      exact (hX.norm_add_le _ _).trans
        ((mul_le_mul_of_nonneg_left hsum_le (by linarith)).trans_eq (by ring))
    have heval_sub : ∀ (ρ : Finset ℕ) (k : ℕ), k ∈ ρ →
        e k (∑ j ∈ ρ, e j x • u j) = e k x := fun ρ k hk ↦ by
      rw [map_sum, sum_eq_single k]
      · simp [hbio k k]
      · intro j _ hjk; simp [hbio k j, Ne.symm hjk]
      · exact fun hnot ↦ False.elim (hnot hk)
    have hb_τ₀ : ‖∑ k ∈ τ₀ \ range N, (1 * (e k x).re) • u k‖ ≤ K * (2 * KX * δ) := by
      let y₀ : X := ∑ k ∈ τ₀ \ range N, e k x • u k
      rw [show (∑ k ∈ τ₀ \ range N, (1 * (e k x).re) • u k) =
          ∑ k ∈ τ₀ \ range N, (1 * (e k y₀).re) • u k from
        sum_congr rfl fun k hk ↦ by rw [heval_sub _ k hk]]
      exact (norm_sum_real_proj_smul_le hmult Complex.abs_re_le_norm Complex.zero_re y₀ _
        (fun _ ↦ 1) (fun _ _ ↦ by simp)).trans
        (mul_le_mul_of_nonneg_left (htail_bound _ sdiff_disjoint) (by linarith : 0 ≤ K))
    have hb_τ₁ : ‖∑ k ∈ τ₁ \ range N, (1 * (e k x).im) • ((Complex.I : ℂ) • u k)‖ ≤
        K * (2 * KX * δ) := by
      let y₁ : X := ∑ k ∈ τ₁ \ range N, e k x • u k
      rw [show (∑ k ∈ τ₁ \ range N, (1 * (e k x).im) • ((Complex.I : ℂ) • u k)) =
          ∑ k ∈ τ₁ \ range N, (1 * (e k y₁).im) • ((Complex.I : ℂ) • u k) from
        sum_congr rfl fun k hk ↦ by rw [heval_sub _ k hk]]
      exact (norm_sum_real_im_smul_le hX hmult y₁ _ (fun _ ↦ 1) (fun _ _ ↦ by simp)).trans
        (mul_le_mul_of_nonneg_left (htail_bound _ sdiff_disjoint) (by linarith))
    rw [hdecomp_σ]
    calc ‖((∑ k ∈ range N, e k x • u k) - x) +
            ((∑ k ∈ τ₀ \ range N, (1 * (e k x).re) • u k) +
              ∑ k ∈ τ₁ \ range N, (1 * (e k x).im) • ((Complex.I : ℂ) • u k))‖
        ≤ KX * (‖(∑ k ∈ range N, e k x • u k) - x‖ +
            ‖(∑ k ∈ τ₀ \ range N, (1 * (e k x).re) • u k) +
              ∑ k ∈ τ₁ \ range N, (1 * (e k x).im) • ((Complex.I : ℂ) • u k)‖) :=
          hX.norm_add_le _ _
      _ ≤ KX * (‖(∑ k ∈ range N, e k x • u k) - x‖ +
            KX * (‖∑ k ∈ τ₀ \ range N, (1 * (e k x).re) • u k‖ +
              ‖∑ k ∈ τ₁ \ range N, (1 * (e k x).im) • ((Complex.I : ℂ) • u k)‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (hX.norm_add_le _ _) _) (by linarith)
      _ < KX * (δ + KX * (K * (2 * KX * δ) + K * (2 * KX * δ))) :=
          mul_lt_mul_of_pos_left
            (add_lt_add_of_lt_of_le hnorm_N
              (mul_le_mul_of_nonneg_left (add_le_add hb_τ₀ hb_τ₁) (by linarith))) (by linarith)
      _ = ε := by
          rw [show KX * (δ + KX * (K * (2 * KX * δ) + K * (2 * KX * δ))) =
            δ * (KX * (1 + 4 * KX ^ 2 * K)) by ring]
          exact div_mul_cancel₀ ε hpos_den.ne'
  · rw [sum_split_even_odd (fun m ↦ (γ m * quasiRealDual e m x) • quasiRealBasis u m) σ]
    simp only [quasiRealDual_even, quasiRealBasis_even, quasiRealDual_odd, quasiRealBasis_odd]
    let τ₀ : Finset ℕ := (σ.filter (fun m ↦ m % 2 = 0)).image (fun m ↦ m / 2)
    let τ₁ : Finset ℕ := (σ.filter (fun m ↦ m % 2 = 1)).image (fun m ↦ m / 2)
    have hγ₀ : ∀ k ∈ τ₀, ‖γ (2 * k)‖ ≤ 1 := fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
      rw [show 2 * (m / 2) = m by have := (mem_filter.mp hm).2; omega]
      exact hγ m (mem_filter.mp hm).1
    have hγ₁ : ∀ k ∈ τ₁, ‖γ (2 * k + 1)‖ ≤ 1 := fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
      rw [show 2 * (m / 2) + 1 = m by have := (mem_filter.mp hm).2; omega]
      exact hγ m (mem_filter.mp hm).1
    have hb₀ := norm_sum_real_proj_smul_le hmult Complex.abs_re_le_norm Complex.zero_re x τ₀
      (fun k ↦ γ (2 * k)) hγ₀
    have hb₁ := norm_sum_real_im_smul_le hX hmult x τ₁ (fun k ↦ γ (2 * k + 1)) hγ₁
    exact (hX.norm_add_le _ _).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hb₀ hb₁) (by linarith)).trans_eq (by ring))

/-- Restricting a normalized complex quasi-normed unconditional basis to `ℝ` yields a normalized
real quasi-normed unconditional basis. -/
theorem IsNormalizedQuasiUnconditionalBasis.real_of_complex {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [Norm X] [UniformSpace X] [Bornology X]
    {KX : ℝ} (hX : IsQuasiNormedSpace ℂ X KX) {u : ℕ → X} {e : ℕ → (X →L[ℂ] ℂ)}
    (hu : IsNormalizedQuasiUnconditionalBasis u e) :
    IsNormalizedQuasiUnconditionalBasis (quasiRealBasis u) (quasiRealDual e) := by
  refine ⟨hu.1.real_of_complex hX, fun m ↦ ?_⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · simp [hu.2 k]
  · simp [hX.norm_smul, hu.2 k]

end ComplexToRealTheorems

section ZeroSummand

variable (𝕜 X Z : Type*) [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup Z] [Module 𝕜 Z] [TopologicalSpace Z] [Subsingleton Z]

/-- Canonical continuous `𝕜`-linear equivalence `(X × Z) ≃L[𝕜] X` when `Z` is subsingleton. -/
def prodSubsingletonContinuousLinearEquiv : (X × Z) ≃L[𝕜] X where
  toFun p := p.1
  invFun x := (x, 0)
  left_inv p := Prod.ext rfl (Subsingleton.elim 0 p.2)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_fst
  continuous_invFun := continuous_id.prodMk continuous_const

@[simp, grind =]
theorem prodSubsingletonContinuousLinearEquiv_apply (p : X × Z) :
    prodSubsingletonContinuousLinearEquiv 𝕜 X Z p = p.1 := (rfl)

@[simp, grind =]
theorem prodSubsingletonContinuousLinearEquiv_symm_apply (x : X) :
    (prodSubsingletonContinuousLinearEquiv 𝕜 X Z).symm x = (x, 0) := (rfl)

end ZeroSummand

/-- **Zero-summand UTAP invariance**: when `Z` is a subsingleton normed space over `ℝ` or `ℂ`,
`X × Z` satisfies `HasUTAPQuasiUnconditionalBasis` if and only if `X` does. -/
theorem hasUTAPQuasiUnconditionalBasis_prod_subsingleton_iff {𝕜 X Z : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : IsQuasiNormedSpace 𝕜 X KX)
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [Subsingleton Z] :
    HasUTAPQuasiUnconditionalBasis 𝕜 (X × Z) ↔ HasUTAPQuasiUnconditionalBasis 𝕜 X :=
  hasUTAPQuasiUnconditionalBasis_equiv_iff (hX.prod (IsQuasiNormedSpace.ofNormedSpace 𝕜 Z)) hX
    (prodSubsingletonContinuousLinearEquiv 𝕜 X Z)

end NormedSpace

/-! ### Section 6: Exact bridges to `UnconditionalSchauderBasis` and Banach witnesses -/

namespace UnconditionalSchauderBasis

section BanachBridges

/-- Every `ℕ`-indexed unconditional Schauder basis of a Banach space over `ℝ` or `ℂ` satisfies
`NormedSpace.IsQuasiUnconditionalBasis`. -/
theorem isQuasiUnconditionalBasis {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    NormedSpace.IsQuasiUnconditionalBasis b b.coord := by
  refine ⟨fun i j ↦ by by_cases hij : i = j <;> simp [b.ortho, hij], b.expansion,
    max 1 (4 * (b.nnNormProjBound : ℝ)), le_max_left _ _, fun x σ β hβ ↦ ?_⟩
  rw [show (∑ i ∈ σ, (β i * b.coord i x) • b i) = ∑ i ∈ σ, β i • b.coord i x • b i from
    sum_congr rfl fun _ _ ↦ mul_smul _ _ _]
  exact (b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound σ zero_le_one hβ x).trans
    ((by ring : 4 * 1 * (b.nnNormProjBound : ℝ) * ‖x‖ =
        4 * (b.nnNormProjBound : ℝ) * ‖x‖).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)))

/-- For an `ℕ`-indexed unconditional Schauder basis of a Banach space over `ℝ` or `ℂ`,
`IsNormalizedQuasiUnconditionalBasis b b.coord` coincides with `b.IsNormalized`. -/
theorem isNormalizedQuasiUnconditionalBasis_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    NormedSpace.IsNormalizedQuasiUnconditionalBasis b b.coord ↔ b.IsNormalized :=
  ⟨fun h ↦ GeneralSchauderBasis.isNormalized_iff.mpr h.2,
    fun hb ↦ ⟨b.isQuasiUnconditionalBasis, GeneralSchauderBasis.isNormalized_iff.mp hb⟩⟩

/-- Two `ℕ`-indexed unconditional Schauder bases of Banach spaces are equivalent if and only if
their basis sequences are quasi-equivalent. -/
theorem isEquivalent_iff_isQuasiEquivalentSeq {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b₁ : UnconditionalSchauderBasis ℕ 𝕜 X) (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y) :
    b₁.IsEquivalent b₂ ↔ NormedSpace.IsQuasiEquivalentSeq 𝕜 b₁ b₂ := by
  rw [b₁.isEquivalent_iff_exists_norm_sum_bounds b₂, NormedSpace.isQuasiEquivalentSeq_iff,
    NormedSpace.isQuasiDominatedBy_iff, NormedSpace.isQuasiDominatedBy_iff]
  constructor
  · rintro ⟨c, hc, C, hC, hbounds⟩
    refine ⟨⟨c⁻¹, inv_pos.mpr hc, fun s a ↦ ?_⟩, ⟨C, hC, fun s a ↦ (hbounds s a).2⟩⟩
    rw [← inv_mul_le_iff₀ (inv_pos.mpr hc), inv_inv]; exact (hbounds s a).1
  · rintro ⟨⟨C₁, hC₁, h1⟩, ⟨C₂, hC₂, h2⟩⟩
    exact ⟨C₁⁻¹, inv_pos.mpr hC₁, C₂, hC₂, fun s a ↦ ⟨(inv_mul_le_iff₀ hC₁).mpr (h1 s a), h2 s a⟩⟩

/-- Two `ℕ`-indexed unconditional Schauder bases of Banach spaces are permutatively equivalent if
and only if `b₁` is quasi-equivalent to `b₂ ∘ π` for some permutation `π : ℕ ≃ ℕ`. -/
theorem isPermutativelyEquivalent_iff_exists_isQuasiEquivalentSeq {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b₁ : UnconditionalSchauderBasis ℕ 𝕜 X) (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y) :
    b₁.IsPermutativelyEquivalent b₂ ↔
      ∃ π : ℕ ≃ ℕ, NormedSpace.IsQuasiEquivalentSeq 𝕜 b₁ (b₂ ∘ π) := by
  rw [b₁.isPermutativelyEquivalent_def b₂]
  constructor
  · rintro ⟨π, hπ⟩
    have hcomp := (((b₁.reindex π).isEquivalent_iff_isQuasiEquivalentSeq b₂).mp hπ).comp_equiv π
    refine ⟨π, ?_⟩
    have heq : (⇑(b₁.reindex π) ∘ π) = ⇑b₁ := by ext n; simp
    rwa [heq] at hcomp
  · rintro ⟨π, hπ⟩
    refine ⟨π, ((b₁.reindex π).isEquivalent_iff_isQuasiEquivalentSeq b₂).mpr ?_⟩
    have hcomp := hπ.comp_equiv π.symm
    have heq : ((⇑b₂ ∘ π) ∘ π.symm) = ⇑b₂ := by ext n; simp
    rw [heq] at hcomp
    rwa [b₁.coe_reindex π]

end BanachBridges

end UnconditionalSchauderBasis

namespace NormedSpace

/-- Every quasi-normed unconditional basis `(u, e)` of a normed space defines an
`UnconditionalSchauderBasis ℕ 𝕜 X`. -/
def IsQuasiUnconditionalBasis.toUnconditionalSchauderBasis {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)} (h : IsQuasiUnconditionalBasis u e) :
    UnconditionalSchauderBasis ℕ 𝕜 X where
  basis := u
  coord := e
  ortho i j := by by_cases hij : i = j <;> simp [h.1, hij]
  expansion := h.2.1

@[simp, grind =]
theorem IsQuasiUnconditionalBasis.coe_toUnconditionalSchauderBasis {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)} (h : IsQuasiUnconditionalBasis u e) :
    ⇑h.toUnconditionalSchauderBasis = u := (rfl)

@[simp, grind =]
theorem IsQuasiUnconditionalBasis.toUnconditionalSchauderBasis_coord {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)} (h : IsQuasiUnconditionalBasis u e) :
    h.toUnconditionalSchauderBasis.coord = e := (rfl)

/-- On any Banach space `X` over `ℝ` or `ℂ`, `HasUTAPQuasiUnconditionalBasis 𝕜 X` is equivalent to
the conjunction of `Nonempty (UnconditionalSchauderBasis ℕ 𝕜 X)` and
`HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 X`. -/
theorem hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique (𝕜 X : Type*)
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] :
    HasUTAPQuasiUnconditionalBasis 𝕜 X ↔
      Nonempty (UnconditionalSchauderBasis ℕ 𝕜 X) ∧
        HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 X := by
  constructor
  · rintro ⟨⟨u, e, hu⟩, huniq⟩
    refine ⟨⟨hu.1.toUnconditionalSchauderBasis⟩,
      hasPermutativelyUniqueUnconditionalBasis_def.mpr fun b₁ b₂ hb₁ hb₂ ↦ ?_⟩
    exact (b₁.isPermutativelyEquivalent_iff_exists_isQuasiEquivalentSeq b₂).mpr
      (huniq b₁ b₂ b₁.coord b₂.coord
        (b₁.isNormalizedQuasiUnconditionalBasis_iff.mpr hb₁)
        (b₂.isNormalizedQuasiUnconditionalBasis_iff.mpr hb₂))
  · rintro ⟨⟨b⟩, huniq⟩
    refine ⟨⟨b.normalize, b.normalize.coord,
      (UnconditionalSchauderBasis.isNormalizedQuasiUnconditionalBasis_iff b.normalize).mpr
        b.isNormalized_normalize⟩, fun u v eu ev hu hv ↦ ?_⟩
    let b₁ := hu.1.toUnconditionalSchauderBasis
    let b₂ := hv.1.toUnconditionalSchauderBasis
    exact (b₁.isPermutativelyEquivalent_iff_exists_isQuasiEquivalentSeq b₂).mp
      (hasPermutativelyUniqueUnconditionalBasis_def.mp huniq b₁ b₂
        (GeneralSchauderBasis.isNormalized_iff.mpr hu.2)
        (GeneralSchauderBasis.isNormalized_iff.mpr hv.2))

/-- Negative witness: `𝕜` viewed over itself fails `HasUTAPQuasiUnconditionalBasis`. -/
theorem not_hasUTAPQuasiUnconditionalBasis_self (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ HasUTAPQuasiUnconditionalBasis 𝕜 𝕜 :=
  not_hasUTAPQuasiUnconditionalBasis_of_moduleFinite

end NormedSpace

section ConcreteWitnesses

namespace lp

/-- Positive witness: `ℓ^2(ℕ, 𝕜)` over `ℝ` or `ℂ` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_two (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 ℓ^2(ℕ, 𝕜) :=
  (NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique 𝕜 _).mpr
    ⟨⟨lp.unconditionalBasis ENNReal.ofNat_ne_top⟩, lp.hasPermutativelyUniqueUnconditionalBasis_two⟩

/-- Positive witness: `ℓ^1(ℕ, 𝕜)` over `ℝ` or `ℂ` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_one (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 ℓ^1(ℕ, 𝕜) :=
  (NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique 𝕜 _).mpr
    ⟨⟨lp.unconditionalBasis ENNReal.one_ne_top⟩, lp.hasPermutativelyUniqueUnconditionalBasis_one⟩

/-- Negative witness: `ℓ^4(ℕ, ℝ)` fails `HasUTAPQuasiUnconditionalBasis`. -/
theorem not_hasUTAPQuasiUnconditionalBasis_four :
    ¬ NormedSpace.HasUTAPQuasiUnconditionalBasis ℝ ℓ^4(ℕ, ℝ) := fun h ↦
  lp.not_hasPermutativelyUniqueUnconditionalBasis_lp_four
    ((NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique ℝ _).mp
      h).2

end lp

namespace ZeroAtInftyContinuousMap

/-- Positive witness: `C₀(ℕ, 𝕜)` over `ℝ` or `ℂ` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 C₀(ℕ, 𝕜) :=
  (NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique 𝕜 _).mpr
    ⟨⟨ZeroAtInftyContinuousMap.unconditionalBasis⟩,
      ZeroAtInftyContinuousMap.hasPermutativelyUniqueUnconditionalBasis⟩

end ZeroAtInftyContinuousMap

namespace TauCeti

/-- Positive witness: the complex boundary Hardy Hilbert space `TauCeti.HardySpace` (`H_2(𝕋)`)
satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_hardySpace :
    NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ TauCeti.HardySpace :=
  (NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique ℂ _).mpr
    ⟨⟨TauCeti.hardyBasis.toUnconditionalSchauderBasis⟩,
      NormedSpace.hasPermutativelyUniqueUnconditionalBasis_of_hilbert⟩

end TauCeti

end ConcreteWitnesses
