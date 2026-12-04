/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.SpectralPowers

import Mathlib.LinearAlgebra.Dimension.Constructions
import PaperLib.Analysis.UnboundedOperator.FormPerturbation

/-!
# Left-Definite Spaces and Unitary Multiplicity Invariance

This module develops the Littlejohn–Wellman Hilbert-space theory of left-definite spaces
`PaperLib.LinearPMap.LeftDefiniteSpace` associated with a strictly positive lower-semibounded
self-adjoint operator `A : H →ₗ.[ℂ] H` (`A.HasLowerBound k` with `0 < k`) on a complex Hilbert
space `H` (the left-definite operators `PaperLib.LinearPMap.leftDefiniteOperator`, spectral
stability, eigenbasis persistence, and `ℓ²(ℕ, ℂ)` witness live in
`PaperLib.Analysis.UnboundedOperator.LeftDefinite.Operators`).

## Main declarations

* **Spectral lower-bound support & inverse fractional powers:**
  `PaperLib.LinearPMap.HasLowerBound.spectralPVM_proj_Iio`,
  `PaperLib.LinearPMap.HasLowerBound.spectralPVM_ae_ge`,
  `PaperLib.LinearPMap.HasLowerBound.rpow`, `PaperLib.LinearPMap.invRpowSymbol`,
  `PaperLib.LinearPMap.invRpow`, `PaperLib.LinearPMap.isSelfAdjoint_invRpow`,
  `PaperLib.LinearPMap.invRpow_nonneg`, `PaperLib.LinearPMap.norm_invRpow_le`,
  `PaperLib.LinearPMap.invRpow_zero`, `PaperLib.LinearPMap.invRpow_mul_invRpow`,
  `PaperLib.LinearPMap.invRpow_mem_rpow_domain`, `PaperLib.LinearPMap.rpow_invRpow_apply`,
  `PaperLib.LinearPMap.invRpow_rpow_apply`,
  `PaperLib.LinearPMap.mem_rpow_domain_iff_exists_invRpow`,
  `PaperLib.LinearPMap.mem_rpow_add_domain_iff`, `PaperLib.LinearPMap.rpow_rpow_apply`,
  `PaperLib.LinearPMap.rpow_rpow_eq`, `PaperLib.LinearPMap.rpow_one_half_of_rpow`.
* **Unitary conjugation invariance of spectra and multiplicities:**
  `PaperLib.LinearPMap.eigenspaceUnitaryEquiv`,
  `PaperLib.LinearPMap.rank_ker_smulSub_unitaryConj`,
  `PaperLib.LinearPMap.finrank_ker_smulSub_unitaryConj`,
  `PaperLib.LinearPMap.resolventSet_unitaryConj`,
  `PaperLib.LinearPMap.continuousSpectrum_unitaryConj`,
  `PaperLib.LinearPMap.realPointSpectrum_unitaryConj`,
  `PaperLib.LinearPMap.realContinuousSpectrum_unitaryConj`.
* **Left-definite spaces:** `PaperLib.LinearPMap.LeftDefiniteSpace` and its `InnerProductSpace ℂ`
  structure, `PaperLib.LinearPMap.LeftDefiniteSpace.toHilbertEquiv`,
  `PaperLib.LinearPMap.LeftDefiniteSpace.completeSpace`,
  `PaperLib.LinearPMap.LeftDefiniteSpace.toAmbientCLM`,
  `PaperLib.LinearPMap.LeftDefiniteSpace.inclusionCLM`, and the five Littlejohn–Wellman space
  properties.

## References

* L. L. Littlejohn and R. Wellman, *A General Left-Definite Theory for Certain Self-Adjoint
  Operators with Applications to Differential Equations*, J. Differential Equations **181**
  (2002), 280–339.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Submodule Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal
open LinearPMap

namespace PaperLib.LinearPMap

/-! ### Section 1: Spectral Lower-Bound Support and Inverse Fractional Powers -/

section SpectralSupportAndInvRpow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma pvm_diag_proj_local (P : ProjValMeasure ℝ H) {B : Set ℝ} (hB : MeasurableSet B)
    (x : H) : P.diag (P.proj B hB x) = (P.diag x).restrict B := by
  refine Measure.ext fun C hC ↦ ?_
  rw [← P.enorm_sq_proj_apply C hC, ← mul_apply_eq_comp, P.proj_inter C B hC hB,
    P.enorm_sq_proj_apply, Measure.restrict_apply hC]

private lemma pvm_diag_integral_local (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    (x : H) :
    P.diag (P.integral f x) = (P.diag x).withDensity (fun u ↦ ENNReal.ofReal (‖f u‖ ^ 2)) :=
  P.diag_integral_apply f x

private lemma pvm_integral_nonneg_local (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    (hf : ∀ᶠ r in P.ae, ∃ c : ℝ, 0 ≤ c ∧ f r = (c : ℂ)) : 0 ≤ P.integral f := by
  have hsa : IsSelfAdjoint (P.integral f) := by
    change star (P.integral f) = P.integral f
    rw [← map_star]
    exact P.integral_congr_ae (hf.mono fun r ⟨c, _, hc⟩ ↦ by simp [hc])
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
    (show ⟪P.integral f x, x⟫_ℂ = ⟪x, P.integral f x⟫_ℂ from hsa.isSymmetric x x),
    ← P.integral_diag_eq_inner_integral f x,
    ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (Integrable.of_bound f.measurable.aestronglyMeasurable ‖f‖
        (Eventually.of_forall f.norm_coe_le_norm))]
  exact integral_nonneg_of_ae
    ((P.ae_diag_of_ae x hf).mono fun r ⟨c, hc, hfc⟩ ↦ by simpa [hfc] using hc)

/-- If a self-adjoint operator `A` has lower bound `k`, then its spectral projection-valued measure
vanishes on `(-∞, k)`. -/
theorem HasLowerBound.spectralPVM_proj_Iio {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hA_lb : A.HasLowerBound k) :
    (A.spectralPVM hA).proj (Set.Iio k) measurableSet_Iio = 0 := by
  set P := A.spectralPVM hA
  let s : ℕ → Set ℝ := fun n ↦ Set.Icc (k - (n + 1 : ℝ)) (k - 1 / (n + 1 : ℝ))
  have hs : ∀ n, MeasurableSet (s n) := fun _ ↦ measurableSet_Icc
  have hunion : (⋃ n : ℕ, s n) = Set.Iio k := by
    ext r; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Iio, s]; constructor
    · rintro ⟨n, -, hr⟩
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · intro hr
      obtain ⟨n₁, hn₁⟩ := exists_nat_ge (k - r)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((k - r)⁻¹)
      set m : ℕ := max n₁ n₂
      refine ⟨m, by have : (n₁ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_left _ _); linarith, ?_⟩
      have h2 : (n₂ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_right _ _)
      have hinv : 1 / ((m : ℝ) + 1) < k - r := by
        rw [one_div]; exact (inv_lt_comm₀ (sub_pos.mpr hr) (by positivity)).mp (by linarith)
      linarith
  rw [P.proj_congr hunion.symm measurableSet_Iio (MeasurableSet.iUnion hs)]
  refine P.proj_iUnion_eq_zero s hs fun n ↦ ?_
  ext x
  set R : ℝ := |k| + (n + 1 : ℝ)
  have hsub : s n ⊆ Set.Icc (-R) R := fun r hr ↦ by
    have hk1 : -|k| ≤ k := neg_abs_le k
    have hk2 : k ≤ |k| := le_abs_self k
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by dsimp [R]; linarith [hr.1], by dsimp [R]; linarith [hr.2]⟩
  have hdom : P.proj (s n) (hs n) x ∈ A.domain := by
    rw [show P.proj (s n) (hs n) x =
        P.proj (Set.Icc (-R) R) measurableSet_Icc (P.proj (s n) (hs n) x) by
      rw [← mul_apply_eq_comp, P.proj_mul_eq_right_of_subset hsub (hs n) measurableSet_Icc]]
    exact spectralProj_Icc_mem_domain hA R (P.proj (s n) (hs n) x)
  have hre_lb : k * ‖P.proj (s n) (hs n) x‖ ^ 2 ≤ ∫ r : ℝ, r ∂((P.diag x).restrict (s n)) := by
    have h := hA_lb ⟨P.proj (s n) (hs n) x, hdom⟩
    rw [inner_self_apply_eq_integral hA, RCLike.re_to_complex, integral_complex_ofReal,
      Complex.ofReal_re, pvm_diag_proj_local P (hs n) x] at h
    exact h
  have hle : ∫ r : ℝ, r ∂((P.diag x).restrict (s n)) ≤
      ∫ _ : ℝ, (k - 1 / (n + 1 : ℝ)) ∂((P.diag x).restrict (s n)) :=
    integral_mono_ae (continuous_id.integrableOn_Icc (μ := P.diag x)) (integrable_const _)
      ((ae_restrict_mem (hs n)).mono fun _ hr ↦ hr.2)
  rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
    ← P.norm_sq_proj_apply (s n) (hs n) x] at hle
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖P.proj (s n) (hs n) x‖]))

/-- If a self-adjoint operator `A` has lower bound `k`, then `k ≤ λ` holds `A.spectralPVM`-almost
everywhere. -/
theorem HasLowerBound.spectralPVM_ae_ge {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hA_lb : A.HasLowerBound k) : ∀ᶠ r in (A.spectralPVM hA).ae, k ≤ r := by
  have hmem := ((A.spectralPVM hA).proj_eq_zero_iff_compl_mem_ae (Set.Iio k) measurableSet_Iio).mp
    (HasLowerBound.spectralPVM_proj_Iio hA hA_lb)
  rwa [Set.compl_Iio] at hmem

/-- If `A` has lower bound `k ≥ 0` and `p ≥ 0`, then `A.rpow hA hA_nn p` has lower bound
`k ^ p`. -/
theorem HasLowerBound.rpow {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    {k : ℝ} (hk : 0 ≤ k) (hA_lb : A.HasLowerBound k) {p : ℝ} (hp : 0 ≤ p) :
    (A.rpow hA hA_nn p).HasLowerBound (k ^ p) := fun x ↦ by
  set P := A.spectralPVM hA
  have hconst : ∫ _ : ℝ, k ^ p ∂(P.diag (x : H)) = k ^ p * ‖(x : H)‖ ^ 2 := by
    rw [integral_const, smul_eq_mul, P.diag_real_univ (x : H), mul_comm]
  rw [inner_rpow_self hA hA_nn p x, RCLike.re_to_complex, integral_complex_ofReal,
    Complex.ofReal_re, ← hconst]
  refine integral_mono_ae (integrable_const (k ^ p)) ?_ ?_
  · have hx := (mem_rpow_domain_iff hA hA_nn p (x : H)).mp x.2
    refine ((integrable_const (1 : ℝ)).add hx).mono'
      (measurable_max_zero_rpow p).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right r 0) p), Pi.add_apply]
    nlinarith [sq_nonneg ((max r 0) ^ p - 1)]
  · filter_upwards [P.ae_diag_of_ae (x : H) (HasLowerBound.spectralPVM_ae_ge hA hA_lb)] with r hr
    rw [max_eq_left (hk.trans hr)]
    exact Real.rpow_le_rpow hk hr hp

/-- The bounded Borel symbol `λ ↦ ((max λ k) ^ (-p) : ℂ)` for `0 < k` and `0 ≤ p`, coinciding with
`λ ^ (-p)` on `[k, ∞)`. -/
def invRpowSymbol (k : ℝ) (hk : 0 < k) (p : ℝ) (hp : 0 ≤ p) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (((max r k) ^ (-p) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_id.max measurable_const).pow_const (-p)))
    ⟨k ^ (-p), Real.rpow_nonneg hk.le (-p), fun r ↦ by
      have hmk : 0 < max r k := lt_of_lt_of_le hk (le_max_right r k)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hmk.le (-p))]
      exact Real.rpow_le_rpow_of_nonpos hk (le_max_right r k) (neg_nonpos.mpr hp)⟩

@[simp]
theorem invRpowSymbol_apply (k : ℝ) (hk : 0 < k) (p : ℝ) (hp : 0 ≤ p) (r : ℝ) :
    invRpowSymbol k hk p hp r = (((max r k) ^ (-p) : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- The bounded **inverse fractional power** `A ^ (-p)` (`0 ≤ p`) of a self-adjoint operator `A`
with spectral cutoff parameter `k > 0`, defined by integrating `invRpowSymbol k hk p hp` against
`A.spectralPVM hA`. When `A.HasLowerBound k`, this is the genuine two-sided inverse of `A ^ p`. -/
def invRpow (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (k : ℝ) (hk : 0 < k) (p : ℝ) (hp : 0 ≤ p) :
    H →L[ℂ] H :=
  (A.spectralPVM hA).integral (invRpowSymbol k hk p hp)

/-- Explicit spectral-integral definition of `PaperLib.LinearPMap.invRpow`. -/
theorem invRpow_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (k : ℝ) (hk : 0 < k) (p : ℝ)
    (hp : 0 ≤ p) :
    invRpow A hA k hk p hp = (A.spectralPVM hA).integral (invRpowSymbol k hk p hp) := by rfl

/-- Every bounded inverse fractional power `invRpow A hA k hk p hp` is self-adjoint. -/
theorem isSelfAdjoint_invRpow {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    {p : ℝ} (hp : 0 ≤ p) : IsSelfAdjoint (invRpow A hA k hk p hp) := by
  change star ((A.spectralPVM hA).integral (invRpowSymbol k hk p hp)) = _
  rw [← map_star]; congr 1; ext r; simp

/-- Every bounded inverse fractional power `invRpow A hA k hk p hp` is a positive operator. -/
theorem invRpow_nonneg {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    {p : ℝ} (hp : 0 ≤ p) : 0 ≤ invRpow A hA k hk p hp :=
  pvm_integral_nonneg_local (A.spectralPVM hA) (invRpowSymbol k hk p hp)
    (Eventually.of_forall fun r ↦
      ⟨(max r k) ^ (-p), Real.rpow_nonneg (hk.le.trans (le_max_right r k)) (-p), by simp⟩)

/-- Operator-norm bound `‖invRpow A hA k hk p hp‖ ≤ k ^ (-p)` for `0 < k` and `0 ≤ p`. -/
theorem norm_invRpow_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    {p : ℝ} (hp : 0 ≤ p) : ‖invRpow A hA k hk p hp‖ ≤ k ^ (-p) :=
  (A.spectralPVM hA).norm_integral_le (Real.rpow_nonneg hk.le (-p)) fun r ↦ by
    have hmk : 0 < max r k := lt_of_lt_of_le hk (le_max_right r k)
    rw [invRpowSymbol_apply, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hmk.le (-p))]
    exact Real.rpow_le_rpow_of_nonpos hk (le_max_right r k) (neg_nonpos.mpr hp)

/-- At exponent `0`, `invRpow A hA k hk 0 le_rfl = 1`. -/
@[simp]
theorem invRpow_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k) :
    invRpow A hA k hk 0 le_rfl = 1 := by
  rw [invRpow_def, show invRpowSymbol k hk 0 le_rfl = 1 by ext r; simp]
  exact map_one _

/-- Semigroup law for bounded inverse fractional powers:
`A^(-p) * A^(-q) = A^(-(p + q))` for `0 ≤ p` and `0 ≤ q`. -/
theorem invRpow_mul_invRpow {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    invRpow A hA k hk p hp * invRpow A hA k hk q hq =
      invRpow A hA k hk (p + q) (add_nonneg hp hq) := by
  rw [invRpow_def, invRpow_def, invRpow_def, ← map_mul]
  congr 1; ext r
  have hmk : 0 < max r k := lt_of_lt_of_le hk (le_max_right r k)
  simp only [BoundedBorelFunction.mul_apply, invRpowSymbol_apply, ← Complex.ofReal_mul]
  rw [← Real.rpow_add hmk, neg_add]

/-- For `A.HasLowerBound k` (`0 < k`) and `0 ≤ p`, `invRpow A hA k hk p hp` maps every vector `z`
into `(A.rpow hA hA_nn p).domain`. -/
theorem invRpow_mem_rpow_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {p : ℝ} (hp : 0 ≤ p) (z : H) :
    invRpow A hA k hk p hp z ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) p).domain := by
  set P := A.spectralPVM hA
  set f := invRpowSymbol k hk p hp
  rw [mem_rpow_domain_iff, invRpow_def, pvm_diag_integral_local P f z]
  have hf_meas : Measurable fun r : ℝ ↦ ((max r 0) ^ p) ^ 2 :=
    (measurable_max_zero_rpow p).pow_const 2
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul₀
    (by fun_prop) hf_meas.eNorm.aemeasurable]
  have hae : ∀ᵐ r ∂(P.diag z),
      ENNReal.ofReal (‖f r‖ ^ 2) * ‖((max r 0) ^ p) ^ 2‖ₑ = 1 := by
    filter_upwards [P.ae_diag_of_ae z (HasLowerBound.spectralPVM_ae_ge hA hA_lb)] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le hk hr
    simp only [f, invRpowSymbol_apply, max_eq_left hr, max_eq_left hr0.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le (-p)), Real.eNorm_eq_ofReal (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [← mul_pow, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, one_pow,
      ENNReal.ofReal_one]
  dsimp only [Pi.mul_apply]
  rw [lintegral_congr_ae hae, lintegral_const, one_mul, P.diag_univ]
  exact ENNReal.pow_lt_top eNorm_lt_top

/-- Right-inverse law `A^p (A^(-p) z) = z` for `0 < k`, `A.HasLowerBound k`, and `0 ≤ p`. -/
@[simp]
theorem rpow_invRpow_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {p : ℝ} (hp : 0 ≤ p) (z : H) :
    A.rpow hA (hA_lb.isNonnegative hk.le) p
        ⟨invRpow A hA k hk p hp z, invRpow_mem_rpow_domain hA hk hA_lb hp z⟩ = z := by
  set P := A.spectralPVM hA
  set g : ℝ → ℝ := fun r ↦ (max r 0) ^ p
  have hg : Measurable g := measurable_max_zero_rpow p
  have h1 := tendsto_rpow_apply hA (hA_lb.isNonnegative hk.le) p
    ⟨invRpow A hA k hk p hp z, invRpow_mem_rpow_domain hA hk hA_lb hp z⟩
  have h2 : Tendsto (fun n : ℕ ↦
      P.integral (borelCutSymbol g hg n) (invRpow A hA k hk p hp z)) atTop (𝓝 z) := by
    have heq (n : ℕ) : P.integral (borelCutSymbol g hg n) (invRpow A hA k hk p hp z) =
        P.integral (borelCutSymbol g hg n * invRpowSymbol k hk p hp) z := by
      rw [invRpow_def, map_mul]; rfl
    simp_rw [heq]
    rw [show 𝓝 z = 𝓝 (P.integral 1 z) by simp]
    refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
      (Eventually.of_forall fun n ↦ (HasLowerBound.spectralPVM_ae_ge hA hA_lb).mono fun r hr ↦ ?_)
      ((HasLowerBound.spectralPVM_ae_ge hA hA_lb).mono fun r hr ↦ ?_) z
    · have hr0 : 0 < r := lt_of_lt_of_le hk hr
      simp only [BoundedBorelFunction.mul_apply, borelCutSymbol_apply, invRpowSymbol_apply, g,
        max_eq_left hr, max_eq_left hr0.le]
      split_ifs
      · rw [← Complex.ofReal_mul, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero,
          Complex.ofReal_one, norm_one]
      · simp
    · have hr0 : 0 < r := lt_of_lt_of_le hk hr
      obtain ⟨N, hN⟩ := exists_nat_ge |g r|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hrn : |g r| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      simp only [BoundedBorelFunction.mul_apply, borelCutSymbol_apply, hrn, ↓reduceIte,
        invRpowSymbol_apply, BoundedBorelFunction.one_apply]
      simp only [g, max_eq_left hr, max_eq_left hr0.le, ← Complex.ofReal_mul,
        ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  exact tendsto_nhds_unique h1 h2

/-- Left-inverse law `A^(-p) (A^p x) = x` for `0 < k`, `A.HasLowerBound k`, `0 ≤ p`, and
`x ∈ (A.rpow hA hA_nn p).domain`. -/
@[simp]
theorem invRpow_rpow_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {p : ℝ} (hp : 0 ≤ p)
    (x : (A.rpow hA (hA_lb.isNonnegative hk.le) p).domain) :
    invRpow A hA k hk p hp (A.rpow hA (hA_lb.isNonnegative hk.le) p x) = (x : H) := by
  set P := A.spectralPVM hA
  set g : ℝ → ℝ := fun r ↦ (max r 0) ^ p
  have hg : Measurable g := measurable_max_zero_rpow p
  have h1 := ((invRpow A hA k hk p hp).continuous.tendsto _).comp
    (tendsto_rpow_apply hA (hA_lb.isNonnegative hk.le) p x)
  have h2 : Tendsto (fun n : ℕ ↦
      invRpow A hA k hk p hp (P.integral (borelCutSymbol g hg n) (x : H)))
      atTop (𝓝 (x : H)) := by
    have heq (n : ℕ) : invRpow A hA k hk p hp (P.integral (borelCutSymbol g hg n) (x : H)) =
        P.integral (invRpowSymbol k hk p hp * borelCutSymbol g hg n) (x : H) := by
      rw [invRpow_def, map_mul]; rfl
    simp_rw [heq]
    rw [show 𝓝 (x : H) = 𝓝 (P.integral 1 (x : H)) by simp]
    refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
      (Eventually.of_forall fun n ↦ (HasLowerBound.spectralPVM_ae_ge hA hA_lb).mono fun r hr ↦ ?_)
      ((HasLowerBound.spectralPVM_ae_ge hA hA_lb).mono fun r hr ↦ ?_) (x : H)
    · have hr0 : 0 < r := lt_of_lt_of_le hk hr
      simp only [BoundedBorelFunction.mul_apply, borelCutSymbol_apply, invRpowSymbol_apply, g,
        max_eq_left hr, max_eq_left hr0.le]
      split_ifs
      · rw [← Complex.ofReal_mul, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero,
          Complex.ofReal_one, norm_one]
      · simp
    · have hr0 : 0 < r := lt_of_lt_of_le hk hr
      obtain ⟨N, hN⟩ := exists_nat_ge |g r|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hrn : |g r| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      simp only [BoundedBorelFunction.mul_apply, borelCutSymbol_apply, hrn, ↓reduceIte,
        invRpowSymbol_apply, BoundedBorelFunction.one_apply]
      simp only [g, max_eq_left hr, max_eq_left hr0.le, ← Complex.ofReal_mul,
        ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
  exact tendsto_nhds_unique h1 h2

/-- Range characterization of `(A.rpow hA hA_nn p).domain`: `x ∈ dom(A^p)` if and only if
`x = A^(-p) z` for some `z : H`. -/
theorem mem_rpow_domain_iff_exists_invRpow {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {p : ℝ} (hp : 0 ≤ p) (x : H) :
    x ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) p).domain ↔
      ∃ z : H, invRpow A hA k hk p hp z = x :=
  ⟨fun hx ↦ ⟨A.rpow hA (hA_lb.isNonnegative hk.le) p ⟨x, hx⟩,
      invRpow_rpow_apply hA hk hA_lb hp ⟨x, hx⟩⟩,
    by rintro ⟨z, rfl⟩; exact invRpow_mem_rpow_domain hA hk hA_lb hp z⟩

private lemma invRpow_add_comm_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : H) :
    invRpow A hA k hk (s + t) (add_nonneg hs ht) z =
      invRpow A hA k hk t ht (invRpow A hA k hk s hs z) := by
  have heq : invRpow A hA k hk (s + t) (add_nonneg hs ht) =
      invRpow A hA k hk (t + s) (add_nonneg ht hs) := by
    rw [invRpow_def, invRpow_def]; congr 1; ext r; simp [add_comm]
  rw [heq, ← invRpow_mul_invRpow hA hk ht hs]; rfl

/-- Domain composition law for fractional powers of a strictly positive self-adjoint operator:
for `0 ≤ s` and `0 ≤ t`, `x ∈ dom(A^(s + t))` if and only if `x ∈ dom(A^t)` and
`A^t x ∈ dom(A^s)`. -/
theorem mem_rpow_add_domain_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    x ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) (s + t)).domain ↔
      ∃ hx : x ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) t).domain,
        A.rpow hA (hA_lb.isNonnegative hk.le) t ⟨x, hx⟩ ∈
          (A.rpow hA (hA_lb.isNonnegative hk.le) s).domain := by
  constructor
  · intro hst
    obtain ⟨z, hz⟩ := (mem_rpow_domain_iff_exists_invRpow hA hk hA_lb (add_nonneg hs ht) x).mp hst
    rw [invRpow_add_comm_apply hA hk hs ht] at hz
    have hx : x ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) t).domain := by
      rw [← hz]
      exact invRpow_mem_rpow_domain hA hk hA_lb ht (invRpow A hA k hk s hs z)
    refine ⟨hx, ?_⟩
    have hAt : A.rpow hA (hA_lb.isNonnegative hk.le) t ⟨x, hx⟩ = invRpow A hA k hk s hs z := by
      have hsub : (⟨x, hx⟩ : (A.rpow hA (hA_lb.isNonnegative hk.le) t).domain) =
          ⟨invRpow A hA k hk t ht (invRpow A hA k hk s hs z),
            invRpow_mem_rpow_domain hA hk hA_lb ht _⟩ := Subtype.ext hz.symm
      rw [hsub]
      exact rpow_invRpow_apply hA hk hA_lb ht _
    rw [hAt]
    exact invRpow_mem_rpow_domain hA hk hA_lb hs z
  · rintro ⟨hx, hAx⟩
    obtain ⟨z, hz⟩ := (mem_rpow_domain_iff_exists_invRpow hA hk hA_lb hs _).mp hAx
    refine (mem_rpow_domain_iff_exists_invRpow hA hk hA_lb (add_nonneg hs ht) x).mpr ⟨z, ?_⟩
    rw [invRpow_add_comm_apply hA hk hs ht, hz, invRpow_rpow_apply hA hk hA_lb ht ⟨x, hx⟩]

/-- Action composition law `A^s (A^t x) = A^(s + t) x` for `0 < k`, `A.HasLowerBound k`,
`0 ≤ s`, and `0 ≤ t`. -/
theorem rpow_rpow_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {x : H} (hx : x ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) t).domain)
    (hAx : A.rpow hA (hA_lb.isNonnegative hk.le) t ⟨x, hx⟩ ∈
      (A.rpow hA (hA_lb.isNonnegative hk.le) s).domain) :
    A.rpow hA (hA_lb.isNonnegative hk.le) s
        ⟨A.rpow hA (hA_lb.isNonnegative hk.le) t ⟨x, hx⟩, hAx⟩ =
      A.rpow hA (hA_lb.isNonnegative hk.le) (s + t)
        ⟨x, (mem_rpow_add_domain_iff hA hk hA_lb hs ht x).mpr ⟨hx, hAx⟩⟩ := by
  set y := A.rpow hA (hA_lb.isNonnegative hk.le) s
    ⟨A.rpow hA (hA_lb.isNonnegative hk.le) t ⟨x, hx⟩, hAx⟩
  have hy : invRpow A hA k hk (s + t) (add_nonneg hs ht) y = x := by
    rw [invRpow_add_comm_apply hA hk hs ht,
      invRpow_rpow_apply hA hk hA_lb hs, invRpow_rpow_apply hA hk hA_lb ht]
  have hsub : (⟨x, (mem_rpow_add_domain_iff hA hk hA_lb hs ht x).mpr ⟨hx, hAx⟩⟩ :
      (A.rpow hA (hA_lb.isNonnegative hk.le) (s + t)).domain) =
      ⟨invRpow A hA k hk (s + t) (add_nonneg hs ht) y,
        invRpow_mem_rpow_domain hA hk hA_lb (add_nonneg hs ht) y⟩ := Subtype.ext hy.symm
  rw [hsub]
  exact (rpow_invRpow_apply hA hk hA_lb (add_nonneg hs ht) y).symm

/-- Iterated fractional-power identity `(A^r)^p = A^(r * p)` for `r : ℝ` and `p : ℝ` on any
nonnegative self-adjoint operator `A`. -/
theorem rpow_rpow_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (r p : ℝ) :
    (A.rpow hA hA_nn r).rpow (isSelfAdjoint_rpow hA hA_nn r)
        (isNonnegative_rpow hA hA_nn r) p =
      A.rpow hA hA_nn (r * p) := by
  set B := A.rpow hA hA_nn r
  have hB : IsSelfAdjoint B := isSelfAdjoint_rpow hA hA_nn r
  have hB_nn : B.IsNonnegative := isNonnegative_rpow hA hA_nn r
  set C := B.rpow hB hB_nn p
  have hC : IsSelfAdjoint C := isSelfAdjoint_rpow hB hB_nn p
  set D := A.rpow hA hA_nn (r * p)
  have hD : IsSelfAdjoint D := isSelfAdjoint_rpow hA hA_nn (r * p)
  have hI : (-I).im ≠ 0 := by simp
  have hres : C.resolvent (-I) = D.resolvent (-I) := by
    dsimp only [C, D]
    rw [rpow_def B, borelFunc_resolvent hB (measurable_max_zero_rpow p) hI,
      spectralPVM_rpow hA hA_nn r, ProjValMeasure.integral_map,
      rpow_def A, borelFunc_resolvent hA (measurable_max_zero_rpow (r * p)) hI]
    congr 1; ext t
    simp only [BoundedBorelFunction.compStarAlgHom'_apply, resolventSymbol_apply]
    have ht : 0 ≤ max t 0 := le_max_right t 0
    rw [max_eq_left (Real.rpow_nonneg ht r), ← Real.rpow_mul ht]
  have hle : C ≤ D := by
    have hdom : C.domain ≤ D.domain := fun x hx ↦ by
      have hy : D.resolvent (-I) ((-I) • x - C ⟨x, hx⟩) = x := by
        rw [← hres]
        exact C.resolvent_smul_sub_apply hC.neg_I_mem_resolventSet ⟨x, hx⟩
      exact hy ▸ resolvent_mem_domain hD.neg_I_mem_resolventSet _
    refine ⟨hdom, fun x y hxy ↦ ?_⟩
    set w : H := (-I) • (x : H) - C x
    have hw : D.resolvent (-I) w = (y : H) := by
      rw [← hxy, ← hres]
      exact C.resolvent_smul_sub_apply hC.neg_I_mem_resolventSet x
    have hsub : y = ⟨D.resolvent (-I) w, resolvent_mem_domain hD.neg_I_mem_resolventSet w⟩ :=
      Subtype.ext hw.symm
    rw [hsub, apply_resolvent hD.neg_I_mem_resolventSet w, hw, ← hxy]
    simp only [w]
    module
  exact eq_of_le_of_mem_resolventSet hle hC.neg_I_mem_resolventSet hD.neg_I_mem_resolventSet

/-- Square-root of a fractional power: `(A^r)^(1 / 2) = A^(r / 2)` for every `r : ℝ`. -/
theorem rpow_one_half_of_rpow {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (r : ℝ) :
    (A.rpow hA hA_nn r).rpow (isSelfAdjoint_rpow hA hA_nn r)
        (isNonnegative_rpow hA hA_nn r) (1 / 2) =
      A.rpow hA hA_nn (r / 2) := by
  rw [rpow_rpow_eq hA hA_nn r (1 / 2), show r * (1 / 2) = r / 2 by ring]

end SpectralSupportAndInvRpow

/-! ### Section 2: Unitary Conjugation Invariance of Multiplicities and Continuous Spectrum -/

section UnitaryInvariance

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Linear equivalence between the eigenspace `ker (z • I - T)` and the unitarily conjugated
eigenspace `ker (z • I - unitaryConj U T)` induced by a linear isometry equivalence `U`. -/
def eigenspaceUnitaryEquiv (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ) :
    LinearMap.ker (T.smulSub z) ≃ₗ[ℂ] LinearMap.ker ((unitaryConj U T).smulSub z) where
  toFun x := ⟨⟨U (x.1 : H), map_mem_unitaryConj_domain U T x.1⟩, by
    rw [LinearMap.mem_ker, smulSub_apply, unitaryConj_apply_map, ← U.map_smul, ← U.map_sub]
    have hx := LinearMap.mem_ker.mp x.2
    rw [smulSub_apply] at hx
    rw [hx, U.map_zero]⟩
  invFun y := ⟨⟨U.symm (y.1 : H'), (mem_unitaryConj_domain_iff (U := U) (A := T)).mp y.1.2⟩, by
    rw [LinearMap.mem_ker, smulSub_apply]
    have hy := LinearMap.mem_ker.mp y.2
    rw [smulSub_apply, unitaryConj_apply] at hy
    rw [← U.apply_symm_apply (z • (y.1 : H')), ← U.map_sub] at hy
    exact U.injective (by simpa using hy)⟩
  left_inv x := Subtype.ext (Subtype.ext (U.symm_apply_apply (x.1 : H)))
  right_inv y := Subtype.ext (Subtype.ext (U.apply_symm_apply (y.1 : H')))
  map_add' _ _ := Subtype.ext (Subtype.ext (U.map_add _ _))
  map_smul' _ _ := Subtype.ext (Subtype.ext (U.map_smul _ _))

@[simp]
theorem coe_eigenspaceUnitaryEquiv_apply (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ)
    (x : LinearMap.ker (T.smulSub z)) :
    (((eigenspaceUnitaryEquiv U T z x).1 : (unitaryConj U T).domain) : H') = U (x.1 : H) := by rfl

@[simp]
theorem coe_eigenspaceUnitaryEquiv_symm_apply (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ)
    (y : LinearMap.ker ((unitaryConj U T).smulSub z)) :
    (((eigenspaceUnitaryEquiv U T z).symm y).1 : H) = U.symm (y.1 : H') := by rfl

/-- Unitary conjugation preserves the cardinal eigenspace dimension `Module.rank` at every scalar
`z : ℂ` (for spaces in the same universe). -/
theorem rank_ker_smulSub_unitaryConj.{u} {H₁ H₂ : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) (z : ℂ) :
    Module.rank ℂ (LinearMap.ker ((unitaryConj U T).smulSub z)) =
      Module.rank ℂ (LinearMap.ker (T.smulSub z)) :=
  (eigenspaceUnitaryEquiv U T z).symm.rank_eq

/-- Unitary conjugation preserves the finite eigenspace multiplicity `Module.finrank` at every
scalar `z : ℂ`. -/
theorem finrank_ker_smulSub_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ) :
    Module.finrank ℂ (LinearMap.ker ((unitaryConj U T).smulSub z)) =
      Module.finrank ℂ (LinearMap.ker (T.smulSub z)) :=
  (eigenspaceUnitaryEquiv U T z).symm.finrank_eq

/-- Unitary conjugation preserves the resolvent set of a partial linear map. -/
theorem resolventSet_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (unitaryConj U T).resolventSet = T.resolventSet := by
  ext z; exact mem_resolventSet_unitaryConj_iff U T z

/-- Unitary conjugation preserves the continuous spectrum of a partial linear map. -/
@[simp]
theorem continuousSpectrum_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (unitaryConj U T).continuousSpectrum = T.continuousSpectrum := by
  ext z
  simp only [mem_continuousSpectrum_iff, spectrum_unitaryConj, pointSpectrum_unitaryConj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have himg : (((unitaryConj U T).smulSub z).range : Set H') =
      U '' ((T.smulSub z).range : Set H) := by
    ext y; simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨z • U.symm (x : H') -
        T ⟨U.symm (x : H'), (mem_unitaryConj_domain_iff (U := U) (A := T)).mp x.2⟩,
        ⟨⟨U.symm (x : H'), (mem_unitaryConj_domain_iff (U := U) (A := T)).mp x.2⟩,
          T.smulSub_apply z _⟩, ?_⟩
      rw [smulSub_apply, unitaryConj_apply, U.map_sub, U.map_smul, U.apply_symm_apply]
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      refine ⟨⟨U (x : H), map_mem_unitaryConj_domain U T x⟩, ?_⟩
      rw [smulSub_apply, smulSub_apply, unitaryConj_apply_map, U.map_sub, U.map_smul]
  rw [himg]
  exact U.toHomeomorph.isDenseEmbedding.dense_image

/-- Unitary conjugation preserves the real point spectrum of a partial linear map. -/
@[simp]
theorem realPointSpectrum_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (unitaryConj U T).realPointSpectrum = T.realPointSpectrum := by
  ext r; simp only [mem_realPointSpectrum_iff, pointSpectrum_unitaryConj]

/-- Unitary conjugation preserves the real continuous spectrum of a partial linear map. -/
@[simp]
theorem realContinuousSpectrum_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (unitaryConj U T).realContinuousSpectrum = T.realContinuousSpectrum := by
  ext r; simp only [mem_realContinuousSpectrum_iff, continuousSpectrum_unitaryConj]

end UnitaryInvariance

/-! ### Section 3: Left-Definite Spaces -/

section LeftDefiniteSpaceSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma rpow_apply_congr_exp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {p q : ℝ} (hpq : p = q) {v : H}
    (hv_p : v ∈ (A.rpow hA hA_nn p).domain) (hv_q : v ∈ (A.rpow hA hA_nn q).domain) :
    A.rpow hA hA_nn p ⟨v, hv_p⟩ = A.rpow hA hA_nn q ⟨v, hv_q⟩ := by
  subst hpq; rfl

/-- The `r`-th **left-definite space** `H_r = (V_r, ⟪·, ·⟫_r)` (`r > 0`) associated with a
self-adjoint operator `A : H →ₗ.[ℂ] H` having strictly positive lower bound `k > 0`
(`A.HasLowerBound k`), wrapping the fractional-power domain `V_r = dom(A^(r / 2))` equipped with the
Hilbert inner product `⟪x, y⟫_r = ⟪A^(r / 2) x, A^(r / 2) y⟫_ℂ`. -/
@[ext]
structure LeftDefiniteSpace (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) (r : ℝ) (_hr : 0 < r) where
  /-- Underlying domain element in `dom(A^(r / 2))`. -/
  toSubspace : (A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2)).domain

namespace LeftDefiniteSpace

section Instances

variable {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {k : ℝ} {hk : 0 < k}
  {hA_lb : A.HasLowerBound k} {r : ℝ} {hr : 0 < r}

/-- Coercion of an element of `LeftDefiniteSpace` to the ambient Hilbert space `H`. -/
instance instCoeOut : CoeOut (LeftDefiniteSpace A hA hk hA_lb r hr) H where
  coe x := (x.toSubspace : H)

/-- Underlying ambient vector `x.val = (x.toSubspace : H)`. -/
abbrev val (x : LeftDefiniteSpace A hA hk hA_lb r hr) : H := (x.toSubspace : H)

@[simp]
theorem coe_mk (u : (A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2)).domain) :
    ((⟨u⟩ : LeftDefiniteSpace A hA hk hA_lb r hr) : H) = (u : H) := rfl

theorem coe_injective :
    Function.Injective (fun x : LeftDefiniteSpace A hA hk hA_lb r hr ↦ (x : H)) := by
  intro x y hxy; exact LeftDefiniteSpace.ext (Subtype.ext hxy)

theorem mem_rpow_half_domain (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    (x : H) ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2)).domain := x.toSubspace.2

/-- Zero element of `LeftDefiniteSpace`. -/
instance instZero : Zero (LeftDefiniteSpace A hA hk hA_lb r hr) := ⟨⟨0⟩⟩

/-- Addition on `LeftDefiniteSpace`. -/
instance instAdd : Add (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  ⟨fun x y ↦ ⟨x.toSubspace + y.toSubspace⟩⟩

/-- Negation on `LeftDefiniteSpace`. -/
instance instNeg : Neg (LeftDefiniteSpace A hA hk hA_lb r hr) := ⟨fun x ↦ ⟨-x.toSubspace⟩⟩

/-- Subtraction on `LeftDefiniteSpace`. -/
instance instSub : Sub (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  ⟨fun x y ↦ ⟨x.toSubspace - y.toSubspace⟩⟩

/-- Natural-number scalar action on `LeftDefiniteSpace`. -/
instance instSMulNat : SMul ℕ (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  ⟨fun n x ↦ ⟨n • x.toSubspace⟩⟩

/-- Integer scalar action on `LeftDefiniteSpace`. -/
instance instSMulInt : SMul ℤ (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  ⟨fun n x ↦ ⟨n • x.toSubspace⟩⟩

/-- Complex scalar multiplication on `LeftDefiniteSpace`. -/
instance instSMulComplex : SMul ℂ (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  ⟨fun c x ↦ ⟨c • x.toSubspace⟩⟩

@[simp]
theorem toSubspace_zero : (0 : LeftDefiniteSpace A hA hk hA_lb r hr).toSubspace = 0 := rfl

@[simp]
theorem toSubspace_add (x y : LeftDefiniteSpace A hA hk hA_lb r hr) :
    (x + y).toSubspace = x.toSubspace + y.toSubspace := rfl

@[simp]
theorem toSubspace_neg (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    (-x).toSubspace = -x.toSubspace := rfl

@[simp]
theorem toSubspace_sub (x y : LeftDefiniteSpace A hA hk hA_lb r hr) :
    (x - y).toSubspace = x.toSubspace - y.toSubspace := rfl

@[simp]
theorem toSubspace_smul (c : ℂ) (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    (c • x).toSubspace = c • x.toSubspace := rfl

@[simp]
theorem coe_zero : ((0 : LeftDefiniteSpace A hA hk hA_lb r hr) : H) = 0 := rfl

@[simp]
theorem coe_add (x y : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ((x + y : LeftDefiniteSpace A hA hk hA_lb r hr) : H) = (x : H) + (y : H) := rfl

@[simp]
theorem coe_neg (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ((-x : LeftDefiniteSpace A hA hk hA_lb r hr) : H) = -(x : H) := rfl

@[simp]
theorem coe_sub (x y : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ((x - y : LeftDefiniteSpace A hA hk hA_lb r hr) : H) = (x : H) - (y : H) := rfl

@[simp]
theorem coe_smul (c : ℂ) (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ((c • x : LeftDefiniteSpace A hA hk hA_lb r hr) : H) = c • (x : H) := rfl

/-- Additive commutative group structure on `LeftDefiniteSpace`. -/
instance instAddCommGroup : AddCommGroup (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  Function.Injective.addCommGroup LeftDefiniteSpace.toSubspace
    (fun _ _ h ↦ LeftDefiniteSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `LeftDefiniteSpace`. -/
instance instModule : Module ℂ (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  Function.Injective.module ℂ
    (AddMonoidHom.mk' LeftDefiniteSpace.toSubspace fun _ _ ↦ rfl)
    (fun _ _ h ↦ LeftDefiniteSpace.ext h) (fun _ _ ↦ rfl)

/-- Image `A^(r / 2) x` in `H` of an element `x` of `LeftDefiniteSpace`. -/
def halfRpowApply (x : LeftDefiniteSpace A hA hk hA_lb r hr) : H :=
  A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) x.toSubspace

theorem halfRpowApply_def (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    x.halfRpowApply = A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) x.toSubspace := by rfl

@[simp]
theorem halfRpowApply_zero :
    (0 : LeftDefiniteSpace A hA hk hA_lb r hr).halfRpowApply = 0 := by
  exact LinearPMap.map_zero _

@[simp]
theorem halfRpowApply_add (x y : LeftDefiniteSpace A hA hk hA_lb r hr) :
    (x + y).halfRpowApply = x.halfRpowApply + y.halfRpowApply := by
  exact LinearPMap.map_add _ x.toSubspace y.toSubspace

@[simp]
theorem halfRpowApply_smul (c : ℂ) (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    (c • x).halfRpowApply = c • x.halfRpowApply := by
  exact LinearPMap.map_smul _ c x.toSubspace

theorem halfRpowApply_injective :
    Function.Injective (halfRpowApply (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
      (r := r) (hr := hr)) := by
  intro x y hxy
  apply coe_injective
  dsimp only
  rw [← invRpow_rpow_apply hA hk hA_lb (half_pos hr).le x.toSubspace,
    ← invRpow_rpow_apply hA hk hA_lb (half_pos hr).le y.toSubspace]
  exact congrArg (invRpow A hA k hk (r / 2) (half_pos hr).le) hxy

/-- Normed additive commutative group structure on `LeftDefiniteSpace`, induced by
`x ↦ A^(r / 2) x` into `H`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  NormedAddCommGroup.induced (LeftDefiniteSpace A hA hk hA_lb r hr) H
    (AddMonoidHom.mk' halfRpowApply halfRpowApply_add) halfRpowApply_injective

/-- Complex normed space structure on `LeftDefiniteSpace`. -/
instance instNormedSpace : NormedSpace ℂ (LeftDefiniteSpace A hA hk hA_lb r hr) where
  norm_smul_le c x := by
    change ‖(c • x).halfRpowApply‖ ≤ ‖c‖ * ‖x.halfRpowApply‖
    rw [halfRpowApply_smul, norm_smul]

/-- Inner product on `LeftDefiniteSpace`: `⟪x, y⟫_r = ⟪A^(r / 2) x, A^(r / 2) y⟫_ℂ`. -/
instance instInner : Inner ℂ (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  ⟨fun x y ↦ ⟪x.halfRpowApply, y.halfRpowApply⟫_ℂ⟩

/-- Complex inner product space structure on `LeftDefiniteSpace`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (LeftDefiniteSpace A hA hk hA_lb r hr) where
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.halfRpowApply
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm (𝕜 := ℂ) x.halfRpowApply y.halfRpowApply
  add_left x y z := by
    change ⟪(x + y).halfRpowApply, z.halfRpowApply⟫_ℂ = _
    rw [halfRpowApply_add, inner_add_left]; rfl
  smul_left x y c := by
    change ⟪(c • x).halfRpowApply, y.halfRpowApply⟫_ℂ = _
    rw [halfRpowApply_smul, inner_smul_left]; rfl

/-- Explicit formula for the inner product on `LeftDefiniteSpace`. -/
theorem inner_def (x y : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ⟪x, y⟫_ℂ =
      ⟪A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) x.toSubspace,
        A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) y.toSubspace⟫_ℂ := by rfl

/-- Explicit norm identity `‖x‖_r = ‖A^(r / 2) x‖_H` on `LeftDefiniteSpace`. -/
theorem norm_eq (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ‖x‖ = ‖A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) x.toSubspace‖ := by rfl

/-- Squared norm identity `‖x‖_r ^ 2 = ‖A^(r / 2) x‖_H ^ 2` on `LeftDefiniteSpace`. -/
theorem norm_sq_eq (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ‖x‖ ^ 2 = ‖A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) x.toSubspace‖ ^ 2 := by rfl

/-- Unitary isomorphism (linear isometric equivalence) `U_r : H_r ≃ₗᵢ[ℂ] H` sending
`x ↦ A^(r / 2) x` with inverse `z ↦ A^(-r / 2) z`. -/
def toHilbertEquiv : LeftDefiniteSpace A hA hk hA_lb r hr ≃ₗᵢ[ℂ] H where
  toFun := halfRpowApply
  invFun z := ⟨⟨invRpow A hA k hk (r / 2) (half_pos hr).le z,
    invRpow_mem_rpow_domain hA hk hA_lb (half_pos hr).le z⟩⟩
  left_inv x := LeftDefiniteSpace.ext (Subtype.ext
    (invRpow_rpow_apply hA hk hA_lb (half_pos hr).le x.toSubspace))
  right_inv z := rpow_invRpow_apply hA hk hA_lb (half_pos hr).le z
  map_add' := halfRpowApply_add
  map_smul' := halfRpowApply_smul
  norm_map' _ := rfl

@[simp]
theorem toHilbertEquiv_apply (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    toHilbertEquiv x = A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) x.toSubspace := by rfl

@[simp]
theorem coe_toHilbertEquiv_symm_apply (z : H) :
    ((toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
      (r := r) (hr := hr)).symm z : H) =
      invRpow A hA k hk (r / 2) (half_pos hr).le z := by rfl

/-- **Littlejohn–Wellman Property 1 (Hilbert completeness):** `LeftDefiniteSpace` is a complete
complex Hilbert space. -/
instance completeSpace : CompleteSpace (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  (toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
    (r := r) (hr := hr)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- **Littlejohn–Wellman Property 4 (Ambient lower-bound inequality):**
`k ^ r * ‖(x : H)‖ ^ 2 ≤ ‖x‖_r ^ 2` for every `x ∈ H_r`. -/
theorem pow_norm_sq_le_leftDefinite_norm_sq (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    k ^ r * ‖(x : H)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set P := A.spectralPVM hA
  have hconst : ∫ _ : ℝ, k ^ r ∂(P.diag (x : H)) = k ^ r * ‖(x : H)‖ ^ 2 := by
    rw [integral_const, smul_eq_mul, P.diag_real_univ (x : H), mul_comm]
  rw [norm_sq_eq, norm_sq_rpow_apply, ← hconst]
  refine integral_mono_ae (integrable_const (k ^ r))
    ((mem_rpow_domain_iff hA (hA_lb.isNonnegative hk.le) (r / 2) (x : H)).mp x.toSubspace.2) ?_
  filter_upwards [P.ae_diag_of_ae (x : H) (HasLowerBound.spectralPVM_ae_ge hA hA_lb)] with t ht
  have ht0 : 0 ≤ t := hk.le.trans ht
  rw [max_eq_left ht0, ← Real.rpow_natCast (t ^ (r / 2)) 2, ← Real.rpow_mul ht0,
    show r / 2 * (2 : ℕ) = r by push_cast; ring]
  exact Real.rpow_le_rpow hk.le ht hr.le

/-- Ambient norm bound `‖(x : H)‖ ≤ k ^ (-r / 2) * ‖x‖_r` for every `x ∈ H_r`. -/
theorem norm_coe_le (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ‖(x : H)‖ ≤ k ^ (-(r / 2)) * ‖x‖ := by
  have hx : (x : H) = invRpow A hA k hk (r / 2) (half_pos hr).le (toHilbertEquiv x) :=
    (invRpow_rpow_apply hA hk hA_lb (half_pos hr).le x.toSubspace).symm
  calc ‖(x : H)‖
      = ‖invRpow A hA k hk (r / 2) (half_pos hr).le (toHilbertEquiv x)‖ := by rw [hx]
    _ ≤ ‖invRpow A hA k hk (r / 2) (half_pos hr).le‖ * ‖toHilbertEquiv x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ k ^ (-(r / 2)) * ‖x‖ := by
        rw [toHilbertEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right (norm_invRpow_le hA hk (half_pos hr).le) (norm_nonneg x)

/-- Continuous linear embedding `H_r →L[ℂ] H` sending `x ↦ (x : H)`. -/
def toAmbientCLM : LeftDefiniteSpace A hA hk hA_lb r hr →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (x : H)
      map_add' := coe_add
      map_smul' := coe_smul }
    (k ^ (-(r / 2))) norm_coe_le

@[simp]
theorem toAmbientCLM_apply (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    toAmbientCLM x = (x : H) := by rfl

theorem toAmbientCLM_eq_comp_toHilbertEquiv :
    (toAmbientCLM : LeftDefiniteSpace A hA hk hA_lb r hr →L[ℂ] H) =
      (invRpow A hA k hk (r / 2) (half_pos hr).le).comp
        (toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
          (r := r) (hr := hr)).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext x; exact (invRpow_rpow_apply hA hk hA_lb (half_pos hr).le x.toSubspace).symm

theorem norm_toAmbientCLM_le :
    ‖(toAmbientCLM : LeftDefiniteSpace A hA hk hA_lb r hr →L[ℂ] H)‖ ≤ k ^ (-(r / 2)) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hk.le _) _

theorem toAmbientCLM_injective :
    Function.Injective (toAmbientCLM : LeftDefiniteSpace A hA hk hA_lb r hr →L[ℂ] H) :=
  coe_injective

theorem denseRange_toAmbientCLM :
    DenseRange (toAmbientCLM : LeftDefiniteSpace A hA hk hA_lb r hr →L[ℂ] H) := by
  have hrange : Set.range (toAmbientCLM : LeftDefiniteSpace A hA hk hA_lb r hr →L[ℂ] H) =
      ((A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2)).domain : Set H) := by
    ext y; exact ⟨by rintro ⟨x, rfl⟩; exact x.toSubspace.2, fun hy ↦ ⟨⟨⟨y, hy⟩⟩, rfl⟩⟩
  rw [DenseRange, hrange]
  exact (isSelfAdjoint_rpow hA (hA_lb.isNonnegative hk.le) (r / 2)).dense_domain

end Instances

section NestingAndProperties

variable {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {k : ℝ} {hk : 0 < k}
  {hA_lb : A.HasLowerBound k}

/-- Continuous scale inclusion `V_t →L[ℂ] V_s` between left-definite spaces for `0 < s ≤ t`,
with operator norm at most `k ^ ((s - t) / 2)`. -/
def inclusionCLM {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    LeftDefiniteSpace A hA hk hA_lb t ht →L[ℂ] LeftDefiniteSpace A hA hk hA_lb s hs :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨⟨(x : H),
        rpow_domain_le_of_le hA (hA_lb.isNonnegative hk.le) (half_pos hs)
          (div_le_div_of_nonneg_right hst zero_le_two) x.toSubspace.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (k ^ ((s - t) / 2)) fun x ↦ by
      set u : LeftDefiniteSpace A hA hk hA_lb s hs :=
        ⟨⟨(x : H), rpow_domain_le_of_le hA (hA_lb.isNonnegative hk.le) (half_pos hs)
          (div_le_div_of_nonneg_right hst zero_le_two) x.toSubspace.2⟩⟩
      have hdiff : 0 ≤ (t - s) / 2 := div_nonneg (sub_nonneg.mpr hst) zero_le_two
      have heq_u : toHilbertEquiv u =
          invRpow A hA k hk ((t - s) / 2) hdiff (toHilbertEquiv x) := by
        have hadd : (t - s) / 2 + s / 2 = t / 2 := by ring
        have hmem_x : (x : H) ∈ (A.rpow hA (hA_lb.isNonnegative hk.le)
            ((t - s) / 2 + s / 2)).domain := hadd.symm ▸ x.toSubspace.2
        obtain ⟨hx_s, hAx⟩ :=
          (mem_rpow_add_domain_iff hA hk hA_lb hdiff (half_pos hs).le (x : H)).mp hmem_x
        have hcomp := rpow_rpow_apply hA hk hA_lb hdiff (half_pos hs).le hx_s hAx
        have hlhs := invRpow_rpow_apply hA hk hA_lb hdiff
          ⟨A.rpow hA (hA_lb.isNonnegative hk.le) (s / 2) ⟨(x : H), hx_s⟩, hAx⟩
        dsimp only at hlhs
        rw [toHilbertEquiv_apply]
        have hu_sub : u.toSubspace = ⟨(x : H), hx_s⟩ := rfl
        rw [hu_sub, ← hlhs, hcomp, toHilbertEquiv_apply]
        exact congrArg (invRpow A hA k hk ((t - s) / 2) hdiff)
          (rpow_apply_congr_exp hA (hA_lb.isNonnegative hk.le) hadd _ x.toSubspace.2)
      calc ‖u‖ = ‖toHilbertEquiv u‖ := (toHilbertEquiv.norm_map u).symm
        _ = ‖invRpow A hA k hk ((t - s) / 2) hdiff (toHilbertEquiv x)‖ := by rw [heq_u]
        _ ≤ ‖invRpow A hA k hk ((t - s) / 2) hdiff‖ * ‖toHilbertEquiv x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ k ^ (-((t - s) / 2)) * ‖x‖ := by
            rw [toHilbertEquiv.norm_map]
            exact mul_le_mul_of_nonneg_right (norm_invRpow_le hA hk hdiff) (norm_nonneg x)
        _ = k ^ ((s - t) / 2) * ‖x‖ := by rw [show -((t - s) / 2) = (s - t) / 2 by ring]

@[simp]
theorem coe_inclusionCLM_apply {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t)
    (x : LeftDefiniteSpace A hA hk hA_lb t ht) :
    ((inclusionCLM hs ht hst x : LeftDefiniteSpace A hA hk hA_lb s hs) : H) = (x : H) := by rfl

theorem norm_inclusionCLM_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    ‖(inclusionCLM hs ht hst :
      LeftDefiniteSpace A hA hk hA_lb t ht →L[ℂ] LeftDefiniteSpace A hA hk hA_lb s hs)‖ ≤
      k ^ ((s - t) / 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hk.le _) _

theorem inclusionCLM_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    Function.Injective (inclusionCLM hs ht hst :
      LeftDefiniteSpace A hA hk hA_lb t ht →L[ℂ] LeftDefiniteSpace A hA hk hA_lb s hs) := by
  intro x y hxy
  exact coe_injective (congrArg (fun u : LeftDefiniteSpace A hA hk hA_lb s hs ↦ (u : H)) hxy)

/-- Every higher left-definite space `H_t` (`0 < s ≤ t`) embeds with **dense range** into `H_s`. -/
theorem denseRange_inclusionCLM {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    DenseRange (inclusionCLM hs ht hst :
      LeftDefiniteSpace A hA hk hA_lb t ht →L[ℂ] LeftDefiniteSpace A hA hk hA_lb s hs) := by
  have hdiff : 0 ≤ (t - s) / 2 := div_nonneg (sub_nonneg.mpr hst) zero_le_two
  let Us := toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb) (r := s) (hr := hs)
  let Ut := toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb) (r := t) (hr := ht)
  have hfac : (inclusionCLM hs ht hst :
      LeftDefiniteSpace A hA hk hA_lb t ht →L[ℂ] LeftDefiniteSpace A hA hk hA_lb s hs) =
      Us.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((invRpow A hA k hk ((t - s) / 2) hdiff).comp
          Ut.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext x
    rw [coe_inclusionCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (x : H) = invRpow A hA k hk (s / 2) (half_pos hs).le
      (invRpow A hA k hk ((t - s) / 2) hdiff (Ut x))
    rw [← invRpow_add_comm_apply hA hk hdiff (half_pos hs).le]
    have hadd : (t - s) / 2 + s / 2 = t / 2 := by ring
    have heq_inv : invRpow A hA k hk ((t - s) / 2 + s / 2) (add_nonneg hdiff (half_pos hs).le) =
        invRpow A hA k hk (t / 2) (half_pos ht).le := by
      rw [invRpow_def, invRpow_def]; congr 1; ext u; simp [hadd]
    rw [heq_inv, show Ut x = A.rpow hA (hA_lb.isNonnegative hk.le) (t / 2) x.toSubspace from rfl,
      invRpow_rpow_apply hA hk hA_lb (half_pos ht).le]
  rw [hfac]
  have hrange : Set.range (invRpow A hA k hk ((t - s) / 2) hdiff) =
      ((A.rpow hA (hA_lb.isNonnegative hk.le) ((t - s) / 2)).domain : Set H) := by
    ext y; simp only [Set.mem_range, SetLike.mem_coe,
      mem_rpow_domain_iff_exists_invRpow hA hk hA_lb hdiff]
  have hdense_inv : DenseRange (invRpow A hA k hk ((t - s) / 2) hdiff) := by
    rw [DenseRange, hrange]
    exact (isSelfAdjoint_rpow hA (hA_lb.isNonnegative hk.le) ((t - s) / 2)).dense_domain
  exact Us.symm.surjective.denseRange.comp
    (hdense_inv.comp Ut.surjective.denseRange (invRpow A hA k hk ((t - s) / 2) hdiff).continuous)
    Us.symm.continuous

end NestingAndProperties

end LeftDefiniteSpace

/-- **Littlejohn–Wellman Property 2 (Domain inclusion):** for every `r > 0`,
`dom(A^r) ≤ dom(A^(r / 2)) = V_r`. -/
theorem rpow_domain_le_leftDefiniteDomain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    (A.rpow hA (hA_lb.isNonnegative hk.le) r).domain ≤
      (A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2)).domain :=
  rpow_domain_le_of_le hA (hA_lb.isNonnegative hk.le) (half_pos hr) (half_le_self hr.le)

/-- Linear embedding of `dom(A^r)` into `LeftDefiniteSpace A hA hk hA_lb r hr` for `r > 0`. -/
def rpowDomainToLeftDefinite {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    (A.rpow hA (hA_lb.isNonnegative hk.le) r).domain →ₗ[ℂ]
      LeftDefiniteSpace A hA hk hA_lb r hr where
  toFun x := ⟨⟨(x : H), rpow_domain_le_leftDefiniteDomain hA hk hA_lb hr x.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_rpowDomainToLeftDefinite_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r)
    (x : (A.rpow hA (hA_lb.isNonnegative hk.le) r).domain) :
    ((rpowDomainToLeftDefinite hA hk hA_lb hr x : LeftDefiniteSpace A hA hk hA_lb r hr) : H) =
      (x : H) := by rfl

/-- **Littlejohn–Wellman Property 3 (Density of `dom(A^r)` in `H_r`):** for every `r > 0`,
`dom(A^r)` embeds with dense range into `LeftDefiniteSpace A hA hk hA_lb r hr`. -/
theorem denseRange_of_rpow_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    DenseRange (rpowDomainToLeftDefinite hA hk hA_lb hr) := by
  have hr2 : 0 < 2 * r := by linarith
  have hle : r ≤ 2 * r := by linarith
  have hdense := LeftDefiniteSpace.denseRange_inclusionCLM
    (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb) hr hr2 hle
  have hdom_eq : (A.rpow hA (hA_lb.isNonnegative hk.le) (2 * r / 2)).domain =
      (A.rpow hA (hA_lb.isNonnegative hk.le) r).domain := by
    rw [show 2 * r / 2 = r by ring]
  have hrange : Set.range (rpowDomainToLeftDefinite hA hk hA_lb hr) =
      Set.range (LeftDefiniteSpace.inclusionCLM (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
        hr hr2 hle) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨⟨(x : H), hdom_eq.symm ▸ x.2⟩⟩, LeftDefiniteSpace.coe_injective rfl⟩
    · rintro ⟨z, rfl⟩
      refine ⟨⟨(z : H), hdom_eq ▸ z.toSubspace.2⟩, LeftDefiniteSpace.coe_injective rfl⟩
  rwa [DenseRange, hrange]

/-- **Littlejohn–Wellman Property 5 (Left-definite inner product representation, left argument):**
for `x ∈ dom(A^r)` and `y ∈ H_r`, `⟪x, y⟫_r = ⟪A^r x, y⟫_H`. -/
theorem inner_leftDefinite_eq_inner_rpow_left {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r)
    (x : (A.rpow hA (hA_lb.isNonnegative hk.le) r).domain)
    (y : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ⟪rpowDomainToLeftDefinite hA hk hA_lb hr x, y⟫_ℂ =
      ⟪A.rpow hA (hA_lb.isNonnegative hk.le) r x, (y : H)⟫_ℂ := by
  have hhalf : r / 2 + r / 2 = r := add_halves r
  have hmem_add : (x : H) ∈
      (A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2 + r / 2)).domain := hhalf.symm ▸ x.2
  obtain ⟨hx_half, hAx_half⟩ := (mem_rpow_add_domain_iff hA hk hA_lb
    (half_pos hr).le (half_pos hr).le (x : H)).mp hmem_add
  have hsym := (isSelfAdjoint_rpow hA (hA_lb.isNonnegative hk.le) (r / 2)).isFormalAdjoint
    ⟨A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) ⟨(x : H), hx_half⟩, hAx_half⟩ y.toSubspace
  rw [LeftDefiniteSpace.inner_def]
  have hsub : (rpowDomainToLeftDefinite hA hk hA_lb hr x).toSubspace = ⟨(x : H), hx_half⟩ := rfl
  rw [hsub, ← hsym, rpow_rpow_apply hA hk hA_lb (half_pos hr).le (half_pos hr).le hx_half hAx_half]
  exact congrArg (fun v ↦ ⟪v, (y : H)⟫_ℂ)
    (rpow_apply_congr_exp hA (hA_lb.isNonnegative hk.le) hhalf _ x.2)

/-- **Littlejohn–Wellman Property 5 (Left-definite inner product representation, right argument):**
for `x ∈ dom(A^r)` and `y ∈ H_r`, `⟪y, x⟫_r = ⟪y, A^r x⟫_H`. -/
theorem inner_leftDefinite_eq_inner_rpow_right {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r)
    (x : (A.rpow hA (hA_lb.isNonnegative hk.le) r).domain)
    (y : LeftDefiniteSpace A hA hk hA_lb r hr) :
    ⟪y, rpowDomainToLeftDefinite hA hk hA_lb hr x⟫_ℂ =
      ⟪(y : H), A.rpow hA (hA_lb.isNonnegative hk.le) r x⟫_ℂ := by
  rw [← inner_conj_symm, inner_leftDefinite_eq_inner_rpow_left, inner_conj_symm]

/-- Exact identification `V_{2r} = dom(A^r)` for every `r : ℝ`. -/
theorem rpow_two_mul_half_domain_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (r : ℝ) :
    (A.rpow hA hA_nn ((2 * r) / 2)).domain = (A.rpow hA hA_nn r).domain := by
  rw [show (2 * r) / 2 = r by ring]

/-- In particular, `V_2 = dom(A)`: the second left-definite space has carrier `A.domain`. -/
theorem leftDefinite_two_domain_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) :
    (A.rpow hA hA_nn ((2 : ℝ) / 2)).domain = A.domain := by
  rw [show (2 : ℝ) / 2 = 1 by norm_num, rpow_one]

/-- Linear embedding of `A.domain` into `LeftDefiniteSpace A hA hk hA_lb r hr` when `0 < r ≤ 2`. -/
def domainToLeftDefiniteOfLeTwo {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    A.domain →ₗ[ℂ] LeftDefiniteSpace A hA hk hA_lb r hr where
  toFun x := ⟨⟨(x : H), rpow_domain_le_of_le hA (hA_lb.isNonnegative hk.le) (half_pos hr)
    (by linarith : r / 2 ≤ 1) ((rpow_one hA (hA_lb.isNonnegative hk.le)).symm ▸ x.2)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_domainToLeftDefiniteOfLeTwo_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (x : A.domain) :
    ((domainToLeftDefiniteOfLeTwo hA hk hA_lb hr hr2 x :
      LeftDefiniteSpace A hA hk hA_lb r hr) : H) = (x : H) := by rfl

/-- For `0 < r ≤ 2`, `A.domain` embeds with **dense range** into
`LeftDefiniteSpace A hA hk hA_lb r hr` (so the `‖·‖_r`-norm closure of `A.domain` is all of
`H_r`). -/
theorem denseRange_domain_of_le_two {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    DenseRange (domainToLeftDefiniteOfLeTwo hA hk hA_lb hr hr2) := by
  have hdense := LeftDefiniteSpace.denseRange_inclusionCLM
    (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb) hr two_pos hr2
  have hdom_eq : (A.rpow hA (hA_lb.isNonnegative hk.le) ((2 : ℝ) / 2)).domain = A.domain :=
    leftDefinite_two_domain_eq hA (hA_lb.isNonnegative hk.le)
  have hrange : Set.range (domainToLeftDefiniteOfLeTwo hA hk hA_lb hr hr2) =
      Set.range (LeftDefiniteSpace.inclusionCLM (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
        hr two_pos hr2) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨⟨(x : H), hdom_eq.symm ▸ x.2⟩⟩, LeftDefiniteSpace.coe_injective rfl⟩
    · rintro ⟨z, rfl⟩
      refine ⟨⟨(z : H), hdom_eq ▸ z.toSubspace.2⟩, LeftDefiniteSpace.coe_injective rfl⟩
  rwa [DenseRange, hrange]

end LeftDefiniteSpaceSection

end PaperLib.LinearPMap

end
