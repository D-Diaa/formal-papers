/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MIsometry.SpectralRadius
public import PaperLib.Analysis.SubnormalOperator.CPD
public import PaperLib.Analysis.SubnormalOperator.Lambert
public import PaperLib.Analysis.SubnormalOperator.MomentSequence

import Mathlib.Analysis.Polynomial.Basic
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Subnormality, Power Defect Measures, and $m$-Isometries for CPD Operators

This module develops three structural theorems on conditionally positive definite (`CPD`) bounded
linear operators on a complex Hilbert space `H`:

1. **Subnormality characterization via the Lévy–Khintchine triplet**: `T` is subnormal if and
   only if `T` is CPD and its canonical representing triplet `(B, C, F)` satisfies
   `(x - 1)⁻² ∈ L¹(F)` with `∫ (x - 1)⁻² dF ≤ 1`, `(x - 1)⁻¹ ∈ L¹(F)` with `B = ∫ (x - 1)⁻¹ dF`,
   and `C = 0`, in which case `F` coincides with the Agler defect semispectral measure `M` and the
   radial pushforward of the minimal-normal semispectral measure `G` satisfies
   `(G ∘ φ⁻¹)(Δ) = ∫_Δ (x - 1)⁻² dF + δ₁(Δ) (1 - ∫ (x - 1)⁻² dF)`.
2. **Power transformation law for Agler defect measures**: for every `n : ℕ` and CPD operator `T`,
   the Agler defect measure of `T ^ n` is the pushforward along `x ↦ x ^ n` of
   `(∑ j < n, x ^ j)^2 dM_T`.
3. **Reduction of `m`-isometric CPD operators to `3`-isometries**: every `3`-isometry is CPD with
   Agler defect measure `δ₁(aglerDefect 2 T)` supported in `{1}`, a CPD operator is a `3`-isometry
   if and only if its Agler defect measure is supported in `{1}`, and every `m`-isometric CPD
   operator is a `3`-isometry.

## Main declarations

- `ContinuousLinearMap.IsCPD.isSubnormal_iff`,
  `ContinuousLinearMap.isSubnormal_iff_isCPD_triplet`,
  `ContinuousLinearMap.IsSubnormal.memL1_inv_sub_one_sq_tripletF`,
  `ContinuousLinearMap.IsSubnormal.integral_inv_sub_one_sq_tripletF_le_one`,
  `ContinuousLinearMap.IsSubnormal.memL1_inv_sub_one_tripletF`,
  `ContinuousLinearMap.IsSubnormal.tripletB_eq_integral_inv_sub_one`,
  `ContinuousLinearMap.IsSubnormal.tripletC_eq_zero`,
  `ContinuousLinearMap.IsSubnormal.tripletF_eq_aglerDefectMeasure`,
  `ContinuousLinearMap.IsSubnormal.radialSemispectralMeasure_op_eq_tripletF`.
- `ContinuousLinearMap.IsCPD.aglerDefectMeasure_pow`.
- `ContinuousLinearMap.IsMIsometry.isPositive_aglerDefect_two_of_three`,
  `ContinuousLinearMap.IsMIsometry.isCPD_of_three`,
  `ContinuousLinearMap.IsMIsometry.aglerDefectMeasure_of_three`,
  `ContinuousLinearMap.IsMIsometry.isSupportedIn_aglerDefectMeasure_singleton_one`,
  `ContinuousLinearMap.IsCPD.isMIsometry_three_iff_isSupportedIn_singleton_one`,
  `ContinuousLinearMap.IsCPD.isMIsometry_three_of_isMIsometry`,
  `ContinuousLinearMap.IsCPD.isSupportedIn_aglerDefectMeasure_singleton_one_of_isMIsometry`.
-/

public section

noncomputable section

open MeasureTheory Filter Function Set Polynomial TauCeti PaperLib.MeasureTheory.SemispectralMeasure
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace ContinuousLinearMap

universe u

section Helpers

private lemma memL1_dirac {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x₀ : ℝ≥0) (A : H →L[ℂ] H) (hA : A.IsPositive)
    {f : ℝ≥0 → ℂ} (hf : Measurable f) :
    MemL1 (SemispectralMeasure.dirac x₀ A hA) f := by
  rw [memL1_iff]
  refine ⟨hf, fun ξ ↦ ?_⟩
  rw [SemispectralMeasure.dirac_diag]
  exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private lemma integral_dirac {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x₀ : ℝ≥0) (A : H →L[ℂ] H) (hA : A.IsPositive)
    {f : ℝ≥0 → ℂ} (hf : Measurable f) :
    integral (SemispectralMeasure.dirac x₀ A hA) f = f x₀ • A := by
  symm
  refine eq_integral_of_inner_self (SemispectralMeasure.dirac x₀ A hA)
    (memL1_dirac x₀ A hA hf) fun ξ ↦ ?_
  rw [smul_apply, inner_smul_right, SemispectralMeasure.dirac_diag, integral_smul_measure]
  have hnn : 0 ≤ (⟪ξ, A ξ⟫_ℂ).re := hA.re_inner_nonneg_right ξ
  have hre : ((⟪ξ, A ξ⟫_ℂ).re : ℂ) = ⟪ξ, A ξ⟫_ℂ :=
    RCLike.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans (hA.isSymmetric ξ ξ))
  rw [ENNReal.toReal_ofReal hnn, MeasureTheory.integral_dirac' f x₀ hf.stronglyMeasurable,
    Complex.real_smul, hre, mul_comm]

private lemma integral_add_semispectral {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F G : SemispectralMeasure ℝ≥0 H)
    {f : ℝ≥0 → ℂ} (hf : MemL1 F f) (hg : MemL1 G f) :
    integral (F + G) f = integral F f + integral G f := by
  have hadd : MemL1 (F + G) f :=
    (memL1_iff _ _).mpr ⟨hf.measurable, fun ξ ↦ by
      rw [SemispectralMeasure.add_diag]
      exact (hf.integrable ξ).add_measure (hg.integrable ξ)⟩
  symm
  refine eq_integral_of_inner_self (F + G) hadd fun ξ ↦ ?_
  rw [add_apply, inner_add_right, inner_integral_self F hf ξ, inner_integral_self G hg ξ,
    SemispectralMeasure.add_diag, integral_add_measure (hf.integrable ξ) (hg.integrable ξ)]

private lemma memL1_nnreal_pow {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : SemispectralMeasure ℝ≥0 H} (hsupp : M.HasCompactSupport) (n : ℕ) :
    MemL1 M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
  have hcont : Continuous (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
    (Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n
  exact memL1_of_continuous_of_hasCompactSupport hsupp hcont.measurable hcont

private lemma memL1_cpdPolyQ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : SemispectralMeasure ℝ≥0 H} (hF : F.HasCompactSupport) (n : ℕ) :
    MemL1 F (fun x : ℝ≥0 ↦ Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (x : ℝ))) := by
  have hcont : Continuous
      (fun x : ℝ≥0 ↦ Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (x : ℝ))) :=
    Complex.continuous_ofReal.comp
      ((MomentSequence.cpdPolyQ n).continuous.comp NNReal.continuous_coe)
  exact memL1_of_continuous_of_hasCompactSupport hF hcont.measurable hcont

private lemma dirac_zero_eq {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x₀ : Ω)
    (h0 : (0 : H →L[ℂ] H).IsPositive) :
    SemispectralMeasure.dirac x₀ (0 : H →L[ℂ] H) h0 = 0 := by
  refine SemispectralMeasure.ext fun Δ hΔ ↦ ?_
  classical
  by_cases hx : x₀ ∈ Δ
  · rw [SemispectralMeasure.dirac_op_of_mem h0 hΔ hx, SemispectralMeasure.zero_op]
  · rw [SemispectralMeasure.dirac_op_of_notMem h0 hΔ hx, SemispectralMeasure.zero_op]

private lemma semispectral_add_zero {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : SemispectralMeasure Ω H) :
    F + 0 = F := by
  refine SemispectralMeasure.ext fun Δ hΔ ↦ ?_
  rw [SemispectralMeasure.add_op, SemispectralMeasure.zero_op, add_zero]

private lemma measurable_inv_sub_one : Measurable (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1)) :=
  measurable_const.div
    ((Complex.continuous_ofReal.comp NNReal.continuous_coe).sub continuous_const).measurable

private lemma measurable_inv_sub_one_sq :
    Measurable (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) :=
  measurable_const.div
    (((Complex.continuous_ofReal.comp NNReal.continuous_coe).sub
      continuous_const).pow 2).measurable

private lemma coe_nnreal_sub_one_ne_zero {x : ℝ≥0} (hx : x ≠ 1) : ((x : ℂ) - 1) ≠ 0 := by
  intro h
  apply hx
  apply NNReal.coe_injective
  apply Complex.ofReal_injective
  simpa using sub_eq_zero.mp h

private lemma adjoint_pow_comp_aglerDefect_two_comp_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) :
    (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      (T.adjoint ^ (n + 2)) ∘L (T ^ (n + 2)) -
        (2 : ℂ) • ((T.adjoint ^ (n + 1)) ∘L (T ^ (n + 1))) + (T.adjoint ^ n) ∘L (T ^ n) := by
  rw [aglerDefect_two]
  simp only [← mul_def, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    one_mul]
  have h2 : T.adjoint ^ n * (T.adjoint ^ 2 * T ^ 2 * T ^ n) =
      T.adjoint ^ (n + 2) * T ^ (n + 2) := by
    calc T.adjoint ^ n * (T.adjoint ^ 2 * T ^ 2 * T ^ n)
        = (T.adjoint ^ n * T.adjoint ^ 2) * (T ^ 2 * T ^ n) := by simp only [mul_assoc]
      _ = T.adjoint ^ (n + 2) * T ^ (n + 2) := by rw [← pow_add, ← pow_add, add_comm 2 n]
  have h1 : T.adjoint ^ n * (T.adjoint * T * T ^ n) =
      T.adjoint ^ (n + 1) * T ^ (n + 1) := by
    calc T.adjoint ^ n * (T.adjoint * T * T ^ n)
        = (T.adjoint ^ n * T.adjoint) * (T * T ^ n) := by simp only [mul_assoc]
      _ = T.adjoint ^ (n + 1) * T ^ (n + 1) := by rw [← pow_succ, ← pow_succ']
  rw [h2, h1, ← Nat.cast_smul_eq_nsmul ℂ 2]
  simp only [Nat.cast_ofNat]

end Helpers

/-! ### Section 1: Subnormality Characterization via Representing Triplets -/

section SubnormalityTriplet

private noncomputable def radialMap : ℂ → ℝ≥0 := fun z ↦ ⟨‖z‖ ^ 2, sq_nonneg ‖z‖⟩

private lemma continuous_radialMap : Continuous radialMap :=
  Continuous.subtype_mk (continuous_norm.pow 2) _

private lemma measurable_radialMap : Measurable radialMap :=
  continuous_radialMap.measurable

private noncomputable def radialSemispectralMeasure {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    SemispectralMeasure ℝ≥0 H :=
  hsub.bundledSemispectralMeasure.map radialMap measurable_radialMap

private lemma radialSemispectralMeasure_hasCompactSupport {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    (radialSemispectralMeasure hsub).HasCompactSupport :=
  hsub.hasCompactSupport_bundledSemispectralMeasure.map continuous_radialMap measurable_radialMap

private lemma radialSemispectralMeasure_integral_pow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) (m : ℕ) :
    (T.adjoint ^ m) ∘L (T ^ m) =
      integral (radialSemispectralMeasure hsub) (fun x : ℝ≥0 ↦ (x : ℂ) ^ m) := by
  rw [← ContinuousLinearMap.mul_def, hsub.adjoint_pow_mul_pow_eq_integral_norm_sq m]
  rfl

private lemma radialSemispectralMeasure_op_univ {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    (radialSemispectralMeasure hsub).op Set.univ MeasurableSet.univ = 1 := by
  rw [radialSemispectralMeasure, SemispectralMeasure.map_op]
  have hpre : radialMap ⁻¹' Set.univ = Set.univ := rfl
  rw [hsub.bundledSemispectralMeasure.op_congr hpre _ MeasurableSet.univ]
  exact (SemispectralMeasure.isNormalized_iff _).mp
    hsub.isNormalized_bundledSemispectralMeasure

private noncomputable def sqSubOne (x : ℝ≥0) : ℝ := ((x : ℝ) - 1) ^ 2

private lemma sqSubOne_nonneg (x : ℝ≥0) : 0 ≤ sqSubOne x := sq_nonneg _

private lemma continuous_complex_sqSubOne :
    Continuous (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ)) :=
  Complex.continuous_ofReal.comp ((NNReal.continuous_coe.sub continuous_const).pow 2)

private lemma radialSemispectralMeasure_memL1_sqSubOne {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    MemL1 (radialSemispectralMeasure hsub) (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ)) :=
  memL1_of_continuous_of_hasCompactSupport
    (radialSemispectralMeasure_hasCompactSupport hsub)
    continuous_complex_sqSubOne.measurable continuous_complex_sqSubOne

private lemma sqSubOne_mul_inv_sq_eq :
    (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ) * ((1 : ℂ) / ((x : ℂ) - 1) ^ 2)) =
      (({1} : Set ℝ≥0)ᶜ).indicator 1 := by
  ext x
  by_cases hx : x = 1
  · simp [hx, sqSubOne]
  · have hx0 : (x : ℂ) - 1 ≠ 0 := coe_nnreal_sub_one_ne_zero hx
    rw [Set.indicator_of_mem (by simpa [Set.mem_compl_iff] using hx), Pi.one_apply]
    dsimp [sqSubOne]
    push_cast
    field_simp [hx0]

private lemma radialSemispectralMeasure_memL1_sqSubOne_mul_inv_sq {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hsub : T.IsSubnormal) :
    MemL1 (radialSemispectralMeasure hsub)
      (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ) * ((1 : ℂ) / ((x : ℂ) - 1) ^ 2)) := by
  rw [sqSubOne_mul_inv_sq_eq]
  exact MemL1.of_bdd
    (measurable_const.indicator (measurableSet_singleton 1).compl) 1
    (fun x ↦ by by_cases hx : x ∈ ({1} : Set ℝ≥0)ᶜ <;> simp [Set.indicator, hx])

private lemma triplet_aglerDefect_eq_withDensity_of_isSubnormal {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hsub : T.IsSubnormal) :
    let hT := hsub.isCPD
    hT.aglerDefectMeasure =
      withDensity (radialSemispectralMeasure hsub) sqSubOne sqSubOne_nonneg
        (radialSemispectralMeasure_memL1_sqSubOne hsub) ∧
      hT.tripletC = 0 ∧ hT.tripletF = hT.aglerDefectMeasure := by
  intro hT
  set G₀ := radialSemispectralMeasure hsub
  have hG₀_supp := radialSemispectralMeasure_hasCompactSupport hsub
  have hg₂_int := radialSemispectralMeasure_memL1_sqSubOne hsub
  let N₀ := withDensity G₀ sqSubOne sqSubOne_nonneg hg₂_int
  have hN₀_supp : N₀.HasCompactSupport :=
    withDensity_hasCompactSupport G₀ sqSubOne sqSubOne_nonneg hg₂_int hG₀_supp
  have hN₀_mom : ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      integral N₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := fun n ↦ by
    have hpow : Measurable (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
      ((Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n).measurable
    have hprod_cont : Continuous (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ) * (x : ℂ) ^ n) :=
      continuous_complex_sqSubOne.mul
        ((Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n)
    have hprod_int : MemL1 G₀ (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ) * (x : ℂ) ^ n) :=
      memL1_of_continuous_of_hasCompactSupport hG₀_supp
        hprod_cont.measurable hprod_cont
    rw [integral_withDensity G₀ sqSubOne sqSubOne_nonneg hg₂_int hpow hprod_int,
      adjoint_pow_comp_aglerDefect_two_comp_eq,
      radialSemispectralMeasure_integral_pow hsub (n + 2),
      radialSemispectralMeasure_integral_pow hsub (n + 1),
      radialSemispectralMeasure_integral_pow hsub n]
    have hp2 := memL1_nnreal_pow hG₀_supp (n + 2)
    have hp1 := memL1_nnreal_pow hG₀_supp (n + 1)
    have hp0 := memL1_nnreal_pow hG₀_supp n
    rw [← integral_smul G₀ (2 : ℂ) hp1, ← integral_sub G₀ hp2 (hp1.smul (2 : ℂ)),
      ← integral_add G₀ (hp2.sub (hp1.smul (2 : ℂ))) hp0]
    congr 1
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sqSubOne]
    push_cast
    ring
  have hM_eq : hT.aglerDefectMeasure = N₀ :=
    semispectralMeasure_aglerDefect_eq_of_moments hT.hasCompactSupport_aglerDefectMeasure
      hN₀_supp hT.adjoint_pow_comp_aglerDefect_two_comp_eq_integral hN₀_mom
  have hM1 : hT.aglerDefectMeasure.op {1} (measurableSet_singleton 1) = 0 := by
    rw [hM_eq, withDensity_op G₀ sqSubOne sqSubOne_nonneg hg₂_int {1} (measurableSet_singleton 1)]
    have hzero : ({1} : Set ℝ≥0).indicator (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ)) = 0 := by
      ext x
      by_cases hx : x = 1
      · simp [hx, sqSubOne]
      · simp [hx]
    rw [hzero, integral_zero G₀]
  have hC0 : hT.tripletC = 0 := by
    rw [hT.tripletC_eq, hM1, smul_zero]
  have hF_eq : hT.tripletF = hT.aglerDefectMeasure := by
    have hsplit := hT.aglerDefectMeasure_eq_tripletF_add_dirac
    have h2C0 : (2 : ℂ) • hT.tripletC = 0 := by rw [hC0, smul_zero]
    have hdir0 : SemispectralMeasure.dirac (1 : ℝ≥0) ((2 : ℂ) • hT.tripletC)
        (hT.isPositive_tripletC.smul_of_nonneg
          (Complex.le_def.mpr ⟨by norm_num, by norm_num⟩)) = 0 := by
      refine SemispectralMeasure.ext fun Δ hΔ ↦ ?_
      classical
      by_cases hx : (1 : ℝ≥0) ∈ Δ
      · rw [SemispectralMeasure.dirac_op_of_mem _ hΔ hx, h2C0, SemispectralMeasure.zero_op]
      · rw [SemispectralMeasure.dirac_op_of_notMem _ hΔ hx, SemispectralMeasure.zero_op]
    rw [hdir0, semispectral_add_zero] at hsplit
    exact hsplit.symm
  exact ⟨hM_eq, hC0, hF_eq⟩

/-- **Necessity of the triplet subnormality conditions** (Jabłoński–Jung–Stochel 2022,
Theorem 3.4.1): if `T` is subnormal, then `hT.tripletC = 0`. -/
theorem IsSubnormal.tripletC_eq_zero {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    hsub.isCPD.tripletC = 0 :=
  (triplet_aglerDefect_eq_withDensity_of_isSubnormal hsub).2.1

/-- **Coincidence `F = M` for subnormal operators** (Jabłoński–Jung–Stochel 2022,
Theorem 3.4.1, eq. `(2.1)` / `\eqref{feme}`): if `T` is subnormal, then `hT.tripletF` equals
`hT.aglerDefectMeasure`. -/
theorem IsSubnormal.tripletF_eq_aglerDefectMeasure {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    hsub.isCPD.tripletF = hsub.isCPD.aglerDefectMeasure :=
  (triplet_aglerDefect_eq_withDensity_of_isSubnormal hsub).2.2

/-- **Integrability of `(x - 1)⁻²` against `tripletF`** for a subnormal operator. -/
theorem IsSubnormal.memL1_inv_sub_one_sq_tripletF {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    MemL1 hsub.isCPD.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) := by
  obtain ⟨hM_eq, -, hF_eq⟩ := triplet_aglerDefect_eq_withDensity_of_isSubnormal hsub
  rw [hF_eq, hM_eq,
    memL1_withDensity_iff _ _ _ _ measurable_inv_sub_one_sq]
  exact radialSemispectralMeasure_memL1_sqSubOne_mul_inv_sq hsub

/-- **Operator bound `∫ (x - 1)⁻² dF ≤ 1`** for a subnormal operator. -/
theorem IsSubnormal.integral_inv_sub_one_sq_tripletF_le_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    integral hsub.isCPD.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) ≤ 1 := by
  obtain ⟨hM_eq, -, hF_eq⟩ := triplet_aglerDefect_eq_withDensity_of_isSubnormal hsub
  set G₀ := radialSemispectralMeasure hsub
  have hg₂_int := radialSemispectralMeasure_memL1_sqSubOne hsub
  have hind_int := radialSemispectralMeasure_memL1_sqSubOne_mul_inv_sq hsub
  have hstep : integral hsub.isCPD.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) =
      G₀.op ({1}ᶜ) (measurableSet_singleton 1).compl := by
    rw [hF_eq, hM_eq,
      integral_withDensity G₀ sqSubOne sqSubOne_nonneg hg₂_int
        measurable_inv_sub_one_sq hind_int,
      sqSubOne_mul_inv_sq_eq,
      (integral_indicator_one G₀ (measurableSet_singleton 1).compl).symm]
  rw [hstep]
  exact (G₀.op_le_univ ({1}ᶜ) (measurableSet_singleton 1).compl).trans_eq
    (radialSemispectralMeasure_op_univ hsub)

/-- **Integrability of `(x - 1)⁻¹` against `tripletF`** for a subnormal operator. -/
theorem IsSubnormal.memL1_inv_sub_one_tripletF {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    MemL1 hsub.isCPD.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1)) := by
  obtain ⟨hM_eq, -, hF_eq⟩ := triplet_aglerDefect_eq_withDensity_of_isSubnormal hsub
  rw [hF_eq, hM_eq,
    memL1_withDensity_iff _ _ _ _ measurable_inv_sub_one]
  have heq : (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ) * ((1 : ℂ) / ((x : ℂ) - 1))) =
      fun x : ℝ≥0 ↦ (x : ℂ) - 1 := by
    ext x
    by_cases hx : x = 1
    · simp [hx, sqSubOne]
    · have hx0 : (x : ℂ) - 1 ≠ 0 := coe_nnreal_sub_one_ne_zero hx
      dsimp [sqSubOne]
      push_cast
      field_simp [hx0]
  rw [heq]
  have hcont : Continuous (fun x : ℝ≥0 ↦ (x : ℂ) - 1) :=
    (Complex.continuous_ofReal.comp NNReal.continuous_coe).sub continuous_const
  exact memL1_of_continuous_of_hasCompactSupport
    (radialSemispectralMeasure_hasCompactSupport hsub) hcont.measurable hcont

/-- **Formula `B = ∫ (x - 1)⁻¹ dF`** for a subnormal operator. -/
theorem IsSubnormal.tripletB_eq_integral_inv_sub_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal) :
    hsub.isCPD.tripletB =
      integral hsub.isCPD.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1)) := by
  obtain ⟨hM_eq, hC0, hF_eq⟩ := triplet_aglerDefect_eq_withDensity_of_isSubnormal hsub
  set G₀ := radialSemispectralMeasure hsub
  have hG₀_supp := radialSemispectralMeasure_hasCompactSupport hsub
  have hg₂_int := radialSemispectralMeasure_memL1_sqSubOne hsub
  have heq : (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ) * ((1 : ℂ) / ((x : ℂ) - 1))) =
      fun x : ℝ≥0 ↦ (x : ℂ) - 1 := by
    ext x
    by_cases hx : x = 1
    · simp [hx, sqSubOne]
    · have hx0 : (x : ℂ) - 1 ≠ 0 := coe_nnreal_sub_one_ne_zero hx
      dsimp [sqSubOne]
      push_cast
      field_simp [hx0]
  have hcont : Continuous (fun x : ℝ≥0 ↦ (x : ℂ) - 1) :=
    (Complex.continuous_ofReal.comp NNReal.continuous_coe).sub continuous_const
  have hsub_int : MemL1 G₀ (fun x : ℝ≥0 ↦ (x : ℂ) - 1) :=
    memL1_of_continuous_of_hasCompactSupport hG₀_supp hcont.measurable hcont
  have hprod_int : MemL1 G₀ (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ) * ((1 : ℂ) / ((x : ℂ) - 1))) := by
    rwa [heq]
  have hint : integral hsub.isCPD.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1)) =
      integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) - 1) := by
    rw [hF_eq, hM_eq,
      integral_withDensity G₀ sqSubOne sqSubOne_nonneg hg₂_int measurable_inv_sub_one hprod_int,
      heq]
  have hG₀_sub : integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) - 1) = T.adjoint ∘L T - 1 := by
    have h1 := memL1_nnreal_pow hG₀_supp 1
    have h0 := memL1_const G₀ (1 : ℂ)
    rw [show (fun x : ℝ≥0 ↦ (x : ℂ) - 1) =
          (fun x : ℝ≥0 ↦ (x : ℂ) ^ 1) - (fun _ : ℝ≥0 ↦ (1 : ℂ)) by ext; simp,
      integral_sub G₀ h1 h0, integral_const G₀, one_smul]
    have hm1 := radialSemispectralMeasure_integral_pow hsub 1
    simp only [pow_one] at hm1 ⊢
    rw [← hm1, radialSemispectralMeasure_op_univ hsub]
  have hB : hsub.isCPD.tripletB = T.adjoint ∘L T - 1 := by
    have hBC := hsub.isCPD.tripletB_add_tripletC
    rw [hC0, add_zero] at hBC
    exact hBC
  exact hB.trans (hint.trans hG₀_sub).symm

/-- **Radial spectral measure identity** (Jabłoński–Jung–Stochel 2022, Theorem 3.4.1, eq.
`\eqref{ddwj}`): for any subnormal operator `T` with bundled semispectral measure `G` and radial
map `φ(z) = ‖z‖²`, `(G ∘ φ⁻¹)(Δ) = ∫_Δ (x - 1)⁻² dF + δ₁(Δ) (1 - ∫ (x - 1)⁻² dF)`. -/
theorem IsSubnormal.radialSemispectralMeasure_op_eq_tripletF {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hsub : T.IsSubnormal)
    (Δ : Set ℝ≥0) (hΔ : MeasurableSet Δ) :
    (hsub.bundledSemispectralMeasure.map (fun z : ℂ ↦ (⟨‖z‖ ^ 2, sq_nonneg ‖z‖⟩ : ℝ≥0))
        (Continuous.subtype_mk (continuous_norm.pow 2) _).measurable).op Δ hΔ =
      integral hsub.isCPD.tripletF
          (Δ.indicator fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) +
        Δ.indicator (fun _ ↦ 1 - integral hsub.isCPD.tripletF
          (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2)) 1 := by
  obtain ⟨hM_eq, -, hF_eq⟩ := triplet_aglerDefect_eq_withDensity_of_isSubnormal hsub
  change (radialSemispectralMeasure hsub).op Δ hΔ = _
  set G₀ := radialSemispectralMeasure hsub
  have hg₂_int := radialSemispectralMeasure_memL1_sqSubOne hsub
  have hprod_delta : (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ) *
      (Δ.indicator (fun y : ℝ≥0 ↦ (1 : ℂ) / ((y : ℂ) - 1) ^ 2) x)) =
      (Δ \ {1}).indicator 1 := by
    ext x
    by_cases hxΔ : x ∈ Δ
    · by_cases hx1 : x = 1
      · simp [hx1, sqSubOne]
      · have hx0 : (x : ℂ) - 1 ≠ 0 := coe_nnreal_sub_one_ne_zero hx1
        have hxmem : x ∈ Δ \ {1} := ⟨hxΔ, hx1⟩
        rw [Set.indicator_of_mem hxΔ, Set.indicator_of_mem hxmem, Pi.one_apply]
        dsimp [sqSubOne]
        push_cast
        field_simp [hx0]
    · have hnot : x ∉ Δ \ {1} := fun hx ↦ hxΔ hx.1
      rw [Set.indicator_of_notMem hxΔ, Set.indicator_of_notMem hnot, mul_zero]
  have hprod_delta_int : MemL1 G₀ (fun x : ℝ≥0 ↦ (sqSubOne x : ℂ) *
      (Δ.indicator (fun y : ℝ≥0 ↦ (1 : ℂ) / ((y : ℂ) - 1) ^ 2) x)) := by
    rw [hprod_delta]
    exact MemL1.of_bdd
      (measurable_const.indicator (hΔ.diff (measurableSet_singleton 1))) 1
      (fun x ↦ by by_cases hx : x ∈ Δ \ {1} <;> simp [Set.indicator, hx])
  have hF_delta : integral hsub.isCPD.tripletF
        (Δ.indicator fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) =
      G₀.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1)) := by
    rw [hF_eq, hM_eq, integral_withDensity G₀ sqSubOne sqSubOne_nonneg hg₂_int
      (measurable_inv_sub_one_sq.indicator hΔ) hprod_delta_int, hprod_delta,
      integral_indicator_one G₀ (hΔ.diff (measurableSet_singleton 1))]
  have hF_univ : 1 - integral hsub.isCPD.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) =
      G₀.op {1} (measurableSet_singleton 1) := by
    have hind_int := radialSemispectralMeasure_memL1_sqSubOne_mul_inv_sq hsub
    have hint_univ : integral hsub.isCPD.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) =
        G₀.op ({1}ᶜ) (measurableSet_singleton 1).compl := by
      rw [hF_eq, hM_eq,
        integral_withDensity G₀ sqSubOne sqSubOne_nonneg hg₂_int
          measurable_inv_sub_one_sq hind_int,
        sqSubOne_mul_inv_sq_eq,
        integral_indicator_one G₀ (measurableSet_singleton 1).compl]
    rw [hint_univ, G₀.op_compl {1} (measurableSet_singleton 1),
      radialSemispectralMeasure_op_univ hsub]
    abel
  rw [hF_delta, hF_univ]
  by_cases h1 : (1 : ℝ≥0) ∈ Δ
  · rw [Set.indicator_of_mem h1, ← G₀.op_union (hΔ.diff (measurableSet_singleton 1))
      (measurableSet_singleton 1) disjoint_sdiff_self_left]
    exact (G₀.op_congr (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr h1)) _ _).symm
  · rw [Set.indicator_of_notMem h1, add_zero]
    exact (G₀.op_congr (Set.sdiff_singleton_eq_self h1) _ _).symm

/-- **Sufficiency and equivalence of the triplet subnormality criterion** for a given CPD
operator `T` (Jabłoński–Jung–Stochel 2022, Theorem 3.4.1). -/
theorem IsCPD.isSubnormal_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    T.IsSubnormal ↔
      MemL1 hT.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) ∧
        integral hT.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) ≤ 1 ∧
        MemL1 hT.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1)) ∧
        hT.tripletB = integral hT.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1)) ∧
        hT.tripletC = 0 := by
  constructor
  · intro hsub
    exact ⟨hsub.memL1_inv_sub_one_sq_tripletF, hsub.integral_inv_sub_one_sq_tripletF_le_one,
      hsub.memL1_inv_sub_one_tripletF, hsub.tripletB_eq_integral_inv_sub_one,
      hsub.tripletC_eq_zero⟩
  · rintro ⟨hf2, hle, hf1, hB, hC⟩
    set F := hT.tripletF
    set f₂ : ℝ≥0 → ℂ := fun x ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2
    set f₁ : ℝ≥0 → ℂ := fun x ↦ (1 : ℂ) / ((x : ℂ) - 1)
    set g : ℝ≥0 → ℝ := fun x ↦ 1 / ((x : ℝ) - 1) ^ 2
    have hg_nn : ∀ x : ℝ≥0, 0 ≤ g x := fun x ↦ div_nonneg zero_le_one (sq_nonneg _)
    have hg_int : MemL1 F (fun x : ℝ≥0 ↦ (g x : ℂ)) := by
      simpa [g, f₂] using hf2
    set W := withDensity F g hg_nn hg_int
    have h1Q_pos : (1 - integral F f₂).IsPositive :=
      nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)
    set D := SemispectralMeasure.dirac (1 : ℝ≥0) (1 - integral F f₂) h1Q_pos
    set G₀ := W + D
    have hW_supp : W.HasCompactSupport :=
      withDensity_hasCompactSupport F g hg_nn hg_int hT.hasCompactSupport_tripletF
    have hG₀_supp : G₀.HasCompactSupport := by
      obtain ⟨K, hKc, hKs⟩ := (SemispectralMeasure.hasCompactSupport_iff W).mp hW_supp
      refine (SemispectralMeasure.hasCompactSupport_iff G₀).mpr
        ⟨insert (1 : ℝ≥0) K, hKc.insert 1, (G₀.isSupportedIn_iff _).mpr fun ξ ↦ ?_⟩
      rw [SemispectralMeasure.add_diag, add_apply]
      have hW0 : W.diag ξ (insert (1 : ℝ≥0) K)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_insert 1 K))
          ((W.isSupportedIn_iff K).mp hKs ξ)
      have hD0 : D.diag ξ (insert (1 : ℝ≥0) K)ᶜ = 0 := by
        rw [SemispectralMeasure.dirac_diag, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hKc.insert 1).isClosed.measurableSet.compl]
        simp [Set.mem_compl_iff, Set.mem_insert_iff]
      rw [hW0, hD0, add_zero]
    have hG₀_norm : G₀.IsNormalized := by
      rw [SemispectralMeasure.isNormalized_iff]
      rw [SemispectralMeasure.add_op, withDensity_op F g hg_nn hg_int Set.univ MeasurableSet.univ,
        SemispectralMeasure.dirac_op_of_mem h1Q_pos MeasurableSet.univ (Set.mem_univ 1)]
      have hind : Set.univ.indicator (fun x : ℝ≥0 ↦ (g x : ℂ)) = f₂ := by
        ext x
        simp [g, f₂]
      rw [hind]
      exact add_sub_cancel (integral F f₂) 1
    have hdiag_one : ∀ ξ : H, F.diag ξ {1} = 0 := fun ξ ↦ by
      have hre : (F.diag ξ).real {1} = 0 := by
        rw [← F.re_inner_op {1} (measurableSet_singleton 1) ξ, hT.op_tripletF_singleton_one,
          zero_apply, inner_zero_right, Complex.zero_re]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hre
    have hG₀_mom : ∀ n : ℕ, T.adjoint ^ n * T ^ n =
        integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := fun n ↦ by
      have hp_meas : Measurable (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
        ((Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n).measurable
      let qn : ℝ≥0 → ℂ := fun x ↦ Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (x : ℝ))
      let rhs : ℝ≥0 → ℂ := f₂ + (n : ℂ) • f₁ + qn
      have hrhs_int : MemL1 F rhs :=
        (hf2.add (hf1.smul (n : ℂ))).add (memL1_cpdPolyQ hT.hasCompactSupport_tripletF n)
      have hae : ∀ ξ : H, (fun x : ℝ≥0 ↦ (g x : ℂ) * (x : ℂ) ^ n) =ᵐ[F.diag ξ] rhs := fun ξ ↦ by
        have hne : ∀ᵐ x : ℝ≥0 ∂(F.diag ξ), x ≠ 1 :=
          ae_iff.mpr (by simpa [Set.compl_def] using hdiag_one ξ)
        filter_upwards [hne] with x hx
        have hxC : (x : ℂ) - 1 ≠ 0 := coe_nnreal_sub_one_ne_zero hx
        have hpoly := congrArg (Polynomial.eval (x : ℝ)) (MomentSequence.mul_sq_sub_one_cpdPolyQ n)
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast] at hpoly
        have hpolyC := congrArg Complex.ofReal hpoly
        push_cast at hpolyC
        have hqn : qn x = ((x : ℂ) ^ n - 1 - (n : ℂ) * ((x : ℂ) - 1)) / ((x : ℂ) - 1) ^ 2 := by
          dsimp [qn]
          rw [← hpolyC]
          field_simp [hxC]
        simp only [rhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g, f₂, f₁]
        rw [hqn]
        push_cast
        field_simp [hxC]
        ring
      have hprod_meas : Measurable (fun x : ℝ≥0 ↦ (g x : ℂ) * (x : ℂ) ^ n) :=
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_const.div
            ((NNReal.continuous_coe.sub continuous_const).pow 2).measurable)).mul
          hp_meas)
      have hprod_int : MemL1 F (fun x : ℝ≥0 ↦ (g x : ℂ) * (x : ℂ) ^ n) :=
        (memL1_iff _ _).mpr ⟨hprod_meas, fun ξ ↦
          (hrhs_int.integrable ξ).congr (hae ξ).symm⟩
      have hW_mem : MemL1 W (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
        (memL1_withDensity_iff F g hg_nn hg_int hp_meas).mpr hprod_int
      have hD_mem : MemL1 D (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
        memL1_dirac 1 (1 - integral F f₂) h1Q_pos hp_meas
      have hW_int : integral W (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) =
          integral F f₂ + (n : ℂ) • integral F f₁ + integral F qn := by
        rw [integral_withDensity F g hg_nn hg_int hp_meas hprod_int,
          integral_congr_ae F hprod_int hrhs_int.measurable hae]
        dsimp [rhs]
        rw [integral_add F (hf2.add (hf1.smul (n : ℂ)))
          (memL1_cpdPolyQ hT.hasCompactSupport_tripletF n),
          integral_add F hf2 (hf1.smul (n : ℂ)), integral_smul F (n : ℂ) hf1]
      have hD_int : integral D (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) = 1 - integral F f₂ := by
        rw [integral_dirac 1 (1 - integral F f₂) h1Q_pos hp_meas]
        simp
      rw [integral_add_semispectral W D hW_mem hD_mem, hW_int, hD_int,
        ContinuousLinearMap.mul_def, hT.triplet_moment_eq n, hB, hC, smul_zero, add_zero]
      abel
    exact isSubnormal_of_semispectralMeasure_nnreal G₀ hG₀_norm hG₀_supp hG₀_mom

/-- **Lévy–Khintchine triplet characterization of subnormal operators** (Jabłoński–Jung–Stochel
2022, Theorem 3.4.1): `T` is subnormal if and only if `T` is CPD and its canonical triplet
`(B, C, F)` satisfies `(x - 1)⁻² ∈ L¹(F)` with `∫ (x - 1)⁻² dF ≤ 1`, `(x - 1)⁻¹ ∈ L¹(F)` with
`B = ∫ (x - 1)⁻¹ dF`, and `C = 0`. -/
theorem isSubnormal_iff_isCPD_triplet {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    T.IsSubnormal ↔
      ∃ hT : T.IsCPD,
        MemL1 hT.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) ∧
        integral hT.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1) ^ 2) ≤ 1 ∧
        MemL1 hT.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1)) ∧
        hT.tripletB = integral hT.tripletF (fun x : ℝ≥0 ↦ (1 : ℂ) / ((x : ℂ) - 1)) ∧
        hT.tripletC = 0 :=
  ⟨fun hsub ↦ ⟨hsub.isCPD, hsub.isCPD.isSubnormal_iff.mp hsub⟩,
   fun ⟨hT, hcond⟩ ↦ hT.isSubnormal_iff.mpr hcond⟩

end SubnormalityTriplet

/-! ### Section 2: Power Transformation Law for Agler Defect Measures -/

section PowerDefectMeasure

private lemma sub_one_mul_geom_sum_poly (n : ℕ) :
    (X - 1 : ℝ[X]) * (∑ j ∈ Finset.range n, X ^ j) = X ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [pow_succ]
    ring

private lemma secondDiff_cpdPolyQ_mul (n k : ℕ) :
    MomentSequence.cpdPolyQ (n * (k + 2)) - 2 * MomentSequence.cpdPolyQ (n * (k + 1)) +
        MomentSequence.cpdPolyQ (n * k) =
      (∑ j ∈ Finset.range n, X ^ j) ^ 2 * X ^ (n * k) := by
  have hne : (X - 1 : ℝ[X]) ^ 2 ≠ 0 := by
    intro h
    have hev := congrArg (Polynomial.eval (0 : ℝ)) h
    simp at hev
  apply mul_left_cancel₀ hne
  have hq2 := MomentSequence.mul_sq_sub_one_cpdPolyQ (n * (k + 2))
  have hq1 := MomentSequence.mul_sq_sub_one_cpdPolyQ (n * (k + 1))
  have hq0 := MomentSequence.mul_sq_sub_one_cpdPolyQ (n * k)
  have hgeom := sub_one_mul_geom_sum_poly n
  have hleft : (X - 1 : ℝ[X]) ^ 2 * (MomentSequence.cpdPolyQ (n * (k + 2)) -
      2 * MomentSequence.cpdPolyQ (n * (k + 1)) + MomentSequence.cpdPolyQ (n * k)) =
      X ^ (n * (k + 2)) - 2 * X ^ (n * (k + 1)) + X ^ (n * k) := by
    calc (X - 1 : ℝ[X]) ^ 2 * (MomentSequence.cpdPolyQ (n * (k + 2)) -
          2 * MomentSequence.cpdPolyQ (n * (k + 1)) + MomentSequence.cpdPolyQ (n * k))
        = (X - 1) ^ 2 * MomentSequence.cpdPolyQ (n * (k + 2)) -
            2 * ((X - 1) ^ 2 * MomentSequence.cpdPolyQ (n * (k + 1))) +
            (X - 1) ^ 2 * MomentSequence.cpdPolyQ (n * k) := by ring
      _ = (X ^ (n * (k + 2)) - 1 - ((n * (k + 2) : ℕ) : ℝ[X]) * (X - 1)) -
            2 * (X ^ (n * (k + 1)) - 1 - ((n * (k + 1) : ℕ) : ℝ[X]) * (X - 1)) +
            (X ^ (n * k) - 1 - ((n * k : ℕ) : ℝ[X]) * (X - 1)) := by
          rw [hq2, hq1, hq0]
      _ = X ^ (n * (k + 2)) - 2 * X ^ (n * (k + 1)) + X ^ (n * k) := by
          push_cast; ring
  have hright : (X - 1 : ℝ[X]) ^ 2 * ((∑ j ∈ Finset.range n, X ^ j) ^ 2 * X ^ (n * k)) =
      X ^ (n * (k + 2)) - 2 * X ^ (n * (k + 1)) + X ^ (n * k) := by
    calc (X - 1 : ℝ[X]) ^ 2 * ((∑ j ∈ Finset.range n, X ^ j) ^ 2 * X ^ (n * k))
        = ((X - 1 : ℝ[X]) * ∑ j ∈ Finset.range n, X ^ j) ^ 2 * X ^ (n * k) := by ring
      _ = (X ^ n - 1 : ℝ[X]) ^ 2 * X ^ (n * k) := by rw [hgeom]
      _ = X ^ (n * k + n + n) - 2 * X ^ (n * k + n) + X ^ (n * k) := by
          have h1 : (X : ℝ[X]) ^ (n * k + n + n) = X ^ (n * k) * X ^ n * X ^ n := by
            rw [pow_add, pow_add]
          have h2 : (X : ℝ[X]) ^ (n * k + n) = X ^ (n * k) * X ^ n := pow_add X (n * k) n
          rw [h1, h2]
          ring
      _ = X ^ (n * (k + 2)) - 2 * X ^ (n * (k + 1)) + X ^ (n * k) := by
          have h1 : n * (k + 2) = n * k + n + n := by ring
          have h2 : n * (k + 1) = n * k + n := by ring
          rw [h1, h2]
  exact hleft.trans hright.symm

private lemma continuous_geom_sum (n : ℕ) :
    Continuous (fun x : ℝ≥0 ↦ ∑ j ∈ Finset.range n, (x : ℝ) ^ j) := by
  induction n with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (NNReal.continuous_coe.pow k)

/-- **Power transformation law for Agler defect measures** (Jabłoński–Jung–Stochel 2022,
Theorem 3.3.2): for every CPD operator `T` and `n : ℕ`, the Agler defect semispectral measure of
`T ^ n` equals the pushforward along `x ↦ x ^ n` of `(∑ j < n, x ^ j)^2 dM_T`. -/
theorem IsCPD.aglerDefectMeasure_pow {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) (n : ℕ) :
    have hw : MemL1 hT.aglerDefectMeasure
        (fun x : ℝ≥0 ↦ (((∑ j ∈ Finset.range n, (x : ℝ) ^ j) ^ 2 : ℝ) : ℂ)) := by
      have hcont : Continuous (fun x : ℝ≥0 ↦ ∑ j ∈ Finset.range n, (x : ℝ) ^ j) := by
        induction n with
        | zero => simp [continuous_const]
        | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (NNReal.continuous_coe.pow k)
      exact memL1_of_continuous_of_hasCompactSupport
        hT.hasCompactSupport_aglerDefectMeasure
        (Complex.continuous_ofReal.comp (hcont.pow 2)).measurable
        (Complex.continuous_ofReal.comp (hcont.pow 2))
    (hT.pow n).aglerDefectMeasure =
      (withDensity hT.aglerDefectMeasure
          (fun x : ℝ≥0 ↦ (∑ j ∈ Finset.range n, (x : ℝ) ^ j) ^ 2)
          (fun _ ↦ sq_nonneg _) hw).map
        (fun x : ℝ≥0 ↦ x ^ n) (measurable_id.pow_const n) := by
  intro hw
  set M := hT.aglerDefectMeasure
  set w : ℝ≥0 → ℝ := fun x ↦ (∑ j ∈ Finset.range n, (x : ℝ) ^ j) ^ 2
  set ψ : ℝ≥0 → ℝ≥0 := fun x ↦ x ^ n
  have hψ_cont : Continuous ψ := continuous_pow n
  have hψ_meas : Measurable ψ := measurable_id.pow_const n
  set Mt := withDensity M w (fun _ ↦ sq_nonneg _) hw
  set N := Mt.map ψ hψ_meas
  have hMt_supp : Mt.HasCompactSupport :=
    withDensity_hasCompactSupport M w (fun _ ↦ sq_nonneg _) hw
      hT.hasCompactSupport_aglerDefectMeasure
  have hN_supp : N.HasCompactSupport := hMt_supp.map hψ_cont hψ_meas
  refine semispectralMeasure_aglerDefect_eq_of_moments
    (hT.pow n).hasCompactSupport_aglerDefectMeasure hN_supp
    (hT.pow n).adjoint_pow_comp_aglerDefect_two_comp_eq_integral fun k ↦ ?_
  have hpk_meas : Measurable (fun x : ℝ≥0 ↦ (x : ℂ) ^ k) :=
    ((Complex.continuous_ofReal.comp NNReal.continuous_coe).pow k).measurable
  have hprod_cont : Continuous (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) :=
    (Complex.continuous_ofReal.comp ((continuous_geom_sum n).pow 2)).mul
      ((Complex.continuous_ofReal.comp NNReal.continuous_coe).pow (n * k))
  have hprod_int : MemL1 M (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) :=
    memL1_of_continuous_of_hasCompactSupport
      hT.hasCompactSupport_aglerDefectMeasure hprod_cont.measurable hprod_cont
  have hcomp_eq : (fun x : ℝ≥0 ↦ (w x : ℂ) * ((fun y : ℝ≥0 ↦ (y : ℂ) ^ k) ∘ ψ) x) =
      fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k) := by
    ext x
    simp [ψ, pow_mul]
  have hcomp_int : MemL1 Mt ((fun y : ℝ≥0 ↦ (y : ℂ) ^ k) ∘ ψ) := by
    rw [memL1_withDensity_iff M w (fun _ ↦ sq_nonneg _) hw (hpk_meas.comp hψ_meas), hcomp_eq]
    exact hprod_int
  have hN_int : integral N (fun y : ℝ≥0 ↦ (y : ℂ) ^ k) =
      integral M (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) := by
    rw [integral_map Mt ψ hψ_meas hpk_meas hcomp_int,
      integral_withDensity M w (fun _ ↦ sq_nonneg _) hw (hpk_meas.comp hψ_meas)
        (hcomp_eq ▸ hprod_int), hcomp_eq]
  rw [hN_int]
  have hadj_pow : ∀ m : ℕ, (T.adjoint ^ n) ^ m = T.adjoint ^ (n * m) := fun m ↦ by
    rw [← pow_mul]
  have hT_pow : ∀ m : ℕ, (T ^ n) ^ m = T ^ (n * m) := fun m ↦ by
    rw [← pow_mul]
  rw [adjoint_pow_comp_aglerDefect_two_comp_eq, adjoint_pow,
    hadj_pow (k + 2), hadj_pow (k + 1), hadj_pow k, hT_pow (k + 2), hT_pow (k + 1), hT_pow k,
    hT.triplet_moment_eq (n * (k + 2)), hT.triplet_moment_eq (n * (k + 1)),
    hT.triplet_moment_eq (n * k)]
  let q : ℕ → ℝ≥0 → ℂ := fun m x ↦ Complex.ofReal ((MomentSequence.cpdPolyQ m).eval (x : ℝ))
  have hq2 := memL1_cpdPolyQ hT.hasCompactSupport_tripletF (n * (k + 2))
  have hq1 := memL1_cpdPolyQ hT.hasCompactSupport_tripletF (n * (k + 1))
  have hq0 := memL1_cpdPolyQ hT.hasCompactSupport_tripletF (n * k)
  have h2C_pos : ((2 : ℂ) • hT.tripletC).IsPositive :=
    hT.isPositive_tripletC.smul_of_nonneg (Complex.le_def.mpr ⟨by norm_num, by norm_num⟩)
  let D := SemispectralMeasure.dirac (1 : ℝ≥0) ((2 : ℂ) • hT.tripletC) h2C_pos
  have hD_int : integral D (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) =
      ((2 * n ^ 2 : ℕ) : ℂ) • hT.tripletC := by
    rw [integral_dirac 1 ((2 : ℂ) • hT.tripletC) h2C_pos hprod_cont.measurable]
    have hw1 : (w 1 : ℂ) * ((1 : ℝ≥0) : ℂ) ^ (n * k) = ((n : ℂ) ^ 2) := by
      simp [w]
    rw [hw1, smul_smul]
    congr 1
    push_cast
    ring
  have hF_int : integral hT.tripletF (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) =
      integral hT.tripletF (q (n * (k + 2))) -
        (2 : ℂ) • integral hT.tripletF (q (n * (k + 1))) +
        integral hT.tripletF (q (n * k)) := by
    rw [← integral_smul hT.tripletF (2 : ℂ) hq1,
      ← integral_sub hT.tripletF hq2 (hq1.smul (2 : ℂ)),
      ← integral_add hT.tripletF (hq2.sub (hq1.smul (2 : ℂ))) hq0]
    congr 1
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w]
    have hpoly := congrArg (Polynomial.eval (x : ℝ)) (secondDiff_cpdPolyQ_mul n k)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X] at hpoly
    have hev : Polynomial.eval (x : ℝ) (∑ j ∈ Finset.range n, (X : ℝ[X]) ^ j) =
        ∑ j ∈ Finset.range n, (x : ℝ) ^ j := by
      change (Polynomial.evalRingHom (x : ℝ)) (∑ j ∈ Finset.range n, (X : ℝ[X]) ^ j) = _
      rw [map_sum]
      simp
    rw [hev] at hpoly
    have hpolyC := congrArg Complex.ofReal hpoly
    push_cast at hpolyC ⊢
    exact hpolyC.symm
  have hF_mem : MemL1 hT.tripletF (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) :=
    memL1_of_continuous_of_hasCompactSupport hT.hasCompactSupport_tripletF
      hprod_cont.measurable hprod_cont
  have hD_mem : MemL1 D (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) :=
    memL1_dirac 1 ((2 : ℂ) • hT.tripletC) h2C_pos hprod_cont.measurable
  have hM_split : integral M (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) =
      integral hT.tripletF (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) +
        integral D (fun x : ℝ≥0 ↦ (w x : ℂ) * (x : ℂ) ^ (n * k)) := by
    change integral hT.aglerDefectMeasure _ = _
    rw [hT.aglerDefectMeasure_eq_tripletF_add_dirac]
    exact integral_add_semispectral hT.tripletF D hF_mem hD_mem
  rw [hM_split, hF_int, hD_int]
  have hpoly_op :
      (1 + ((n * (k + 2) : ℕ) : ℂ) • hT.tripletB +
          (((n * (k + 2) : ℕ) : ℂ) ^ 2) • hT.tripletC) -
        (2 : ℂ) • (1 + ((n * (k + 1) : ℕ) : ℂ) • hT.tripletB +
          (((n * (k + 1) : ℕ) : ℂ) ^ 2) • hT.tripletC) +
        (1 + ((n * k : ℕ) : ℂ) • hT.tripletB + (((n * k : ℕ) : ℂ) ^ 2) • hT.tripletC) =
      ((2 * n ^ 2 : ℕ) : ℂ) • hT.tripletC := by
    push_cast
    module
  calc (1 + ((n * (k + 2) : ℕ) : ℂ) • hT.tripletB +
          (((n * (k + 2) : ℕ) : ℂ) ^ 2) • hT.tripletC +
          integral hT.tripletF (q (n * (k + 2)))) -
        (2 : ℂ) • (1 + ((n * (k + 1) : ℕ) : ℂ) • hT.tripletB +
          (((n * (k + 1) : ℕ) : ℂ) ^ 2) • hT.tripletC +
          integral hT.tripletF (q (n * (k + 1)))) +
        (1 + ((n * k : ℕ) : ℂ) • hT.tripletB + (((n * k : ℕ) : ℂ) ^ 2) • hT.tripletC +
          integral hT.tripletF (q (n * k)))
      = ((1 + ((n * (k + 2) : ℕ) : ℂ) • hT.tripletB +
            (((n * (k + 2) : ℕ) : ℂ) ^ 2) • hT.tripletC) -
          (2 : ℂ) • (1 + ((n * (k + 1) : ℕ) : ℂ) • hT.tripletB +
            (((n * (k + 1) : ℕ) : ℂ) ^ 2) • hT.tripletC) +
          (1 + ((n * k : ℕ) : ℂ) • hT.tripletB + (((n * k : ℕ) : ℂ) ^ 2) • hT.tripletC)) +
          (integral hT.tripletF (q (n * (k + 2))) -
            (2 : ℂ) • integral hT.tripletF (q (n * (k + 1))) +
            integral hT.tripletF (q (n * k))) := by
        simp only [smul_add]; abel
    _ = ((2 * n ^ 2 : ℕ) : ℂ) • hT.tripletC +
          (integral hT.tripletF (q (n * (k + 2))) -
            (2 : ℂ) • integral hT.tripletF (q (n * (k + 1))) +
            integral hT.tripletF (q (n * k))) := by rw [hpoly_op]
    _ = _ := by rw [add_comm]

end PowerDefectMeasure

/-! ### Section 3: `3`-Isometries and `m`-Isometric CPD Operators -/

section MIsometryCPD

private lemma finset_sum_alternating_binom_step {M : Type*} [AddCommGroup M] (f : ℕ → M) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (j + 1)) -
      (∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f j) =
      ∑ j ∈ Finset.range (k + 2),
        ((-1 : ℤ) ^ (k + 1 - j) * ((k + 1).choose j : ℤ)) • f j := by
  rw [Finset.sum_range_succ _ k, Finset.sum_range_succ' _ k, Finset.sum_range_succ _ (k + 1),
    Finset.sum_range_succ' _ k]
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self, pow_zero,
    mul_one, Nat.cast_one, one_smul]
  have hmid :
      (∑ j ∈ Finset.range k, ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (j + 1)) -
        (∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k - (j + 1)) * (k.choose (j + 1) : ℤ)) • f (j + 1)) =
        ∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : ℤ)) • f (j + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [← sub_smul]
    congr 1
    have hpow : (-1 : ℤ) ^ (k - j) = -((-1 : ℤ) ^ (k - (j + 1))) := by
      have hk : k - j = (k - (j + 1)) + 1 := by omega
      rw [hk, pow_succ]
      ring
    have hsub : k + 1 - (j + 1) = k - j := by omega
    have hch : ((k + 1).choose (j + 1) : ℤ) = (k.choose j : ℤ) + (k.choose (j + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ k j
    rw [hsub, hch, hpow]
    ring
  have h0 : (-((-1 : ℤ) ^ k • f 0)) = (-1 : ℤ) ^ (k + 1) • f 0 := by
    rw [pow_succ, mul_neg, mul_one, neg_smul]
  calc (∑ j ∈ Finset.range k, ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (j + 1)) + f (k + 1) -
        ((∑ j ∈ Finset.range k,
            ((-1 : ℤ) ^ (k - (j + 1)) * (k.choose (j + 1) : ℤ)) • f (j + 1)) +
          (-1 : ℤ) ^ k • f 0)
      = ((∑ j ∈ Finset.range k, ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (j + 1)) -
          (∑ j ∈ Finset.range k,
            ((-1 : ℤ) ^ (k - (j + 1)) * (k.choose (j + 1) : ℤ)) • f (j + 1))) +
          (-((-1 : ℤ) ^ k • f 0)) + f (k + 1) := by abel
    _ = _ := by rw [hmid, h0]

private lemma aglerDefect_add_eq_sum {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (m k : ℕ) (T : H →L[ℂ] H) :
    aglerDefect (m + k) T = ∑ j ∈ Finset.range (k + 1),
      ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) •
        ((T.adjoint ^ j) ∘L aglerDefect m T ∘L (T ^ j)) := by
  induction k generalizing m with
  | zero =>
    simp [← mul_def]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, aglerDefect_succ, ih m]
    have hadj_sum : T.adjoint ∘L (∑ j ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) •
          ((T.adjoint ^ j) ∘L aglerDefect m T ∘L (T ^ j))) ∘L T =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) •
            ((T.adjoint ^ (j + 1)) ∘L aglerDefect m T ∘L (T ^ (j + 1))) := by
      simp only [← mul_def]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm]
      congr 1
      rw [pow_succ', pow_succ]
      simp only [mul_assoc]
    rw [hadj_sum]
    exact finset_sum_alternating_binom_step
      (fun j ↦ (T.adjoint ^ j) ∘L aglerDefect m T ∘L (T ^ j)) k

private lemma aglerDefect_two_add_eq_integral {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) (k : ℕ) :
    aglerDefect (2 + k) T =
      integral hT.aglerDefectMeasure (fun x : ℝ≥0 ↦ ((x : ℂ) - 1) ^ k) := by
  rw [aglerDefect_add_eq_sum 2 k T]
  have hbinom : (fun x : ℝ≥0 ↦ ((x : ℂ) - 1) ^ k) =
      fun x : ℝ≥0 ↦ ∑ j ∈ Finset.range (k + 1),
        (((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) : ℤ) : ℂ) • (x : ℂ) ^ j := by
    ext x
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul]
    push_cast
    ring
  rw [hbinom, integral_finset_sum hT.aglerDefectMeasure (Finset.range (k + 1))
    (fun j x ↦ (((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) : ℤ) : ℂ) • (x : ℂ) ^ j)
    (fun j _ ↦ (memL1_nnreal_pow hT.hasCompactSupport_aglerDefectMeasure j).smul _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = integral hT.aglerDefectMeasure
    (((((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) : ℤ) : ℂ)) • fun x : ℝ≥0 ↦ (x : ℂ) ^ j)
  rw [integral_smul hT.aglerDefectMeasure _
    (memL1_nnreal_pow hT.hasCompactSupport_aglerDefectMeasure j),
    ← hT.adjoint_pow_comp_aglerDefect_two_comp_eq_integral j]
  norm_cast

/-- **Positivity of `aglerDefect 2 T` for a `3`-isometry** (Jabłoński–Jung–Stochel 2022,
Proposition 4.3.1). -/
theorem IsMIsometry.isPositive_aglerDefect_two_of_three {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (h3 : IsMIsometry 3 T) :
    (aglerDefect 2 T).IsPositive := by
  rw [isPositive_iff_complex]
  intro h
  have hsa := isSelfAdjoint_aglerDefect 2 T
  have hsym : ⟪aglerDefect 2 T h, h⟫_ℂ = ⟪h, aglerDefect 2 T h⟫_ℂ := by
    conv_lhs => rw [← hsa.adjoint_eq]
    exact adjoint_inner_left (aglerDefect 2 T) h h
  have him : (⟪aglerDefect 2 T h, h⟫_ℂ).im = 0 := by
    have hconj := inner_conj_symm (𝕜 := ℂ) (aglerDefect 2 T h) h
    rw [hsym, Complex.conj_eq_iff_im, ← hsym] at hconj
    exact hconj
  suffices hre : 0 ≤ (⟪aglerDefect 2 T h, h⟫_ℂ).re by
    exact ⟨Complex.ext (by simp) (by simpa using him.symm), by simpa using hre⟩
  set c := (⟪aglerDefect 2 T h, h⟫_ℂ).re
  set b := (⟪aglerDefect 1 T h, h⟫_ℂ).re
  set a := (⟪aglerDefect 0 T h, h⟫_ℂ).re
  have hnorm : ∀ k : ℕ, 0 ≤ a + (k : ℝ) * b + ((k * (k - 1) : ℕ) : ℝ) / 2 * c := fun k ↦ by
    have hsq := h3.norm_pow_apply_sq_eq_sum k h
    have hn : 0 ≤ ‖(T ^ k) h‖ ^ 2 := sq_nonneg _
    rw [hsq] at hn
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right,
      RCLike.re_to_complex] at hn
    have hc2 : (k.choose 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
      rw [Nat.choose_two_right]
      push_cast
      have hdiv : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
        · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
      rw [Nat.cast_div hdiv (by norm_num)]
      norm_num
    rw [hc2] at hn
    linarith
  have hdiv_lim : ∀ k : ℕ, 1 ≤ k →
      0 ≤ a / (k : ℝ) ^ 2 + b / (k : ℝ) + ((1 - 1 / (k : ℝ)) / 2) * c := fun k hk ↦ by
    have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
    have hkn := div_nonneg (hnorm k) (sq_nonneg (k : ℝ))
    have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hk]
      push_cast
      ring
    rw [hcast] at hkn
    have hid : (a + (k : ℝ) * b + (k : ℝ) * ((k : ℝ) - 1) / 2 * c) / (k : ℝ) ^ 2 =
        a / (k : ℝ) ^ 2 + b / (k : ℝ) + ((1 - 1 / (k : ℝ)) / 2) * c := by
      field_simp [hk0.ne']
    rwa [hid] at hkn
  have htend : Tendsto (fun k : ℕ ↦ a / (k : ℝ) ^ 2 + b / (k : ℝ) + ((1 - 1 / (k : ℝ)) / 2) * c)
      atTop (𝓝 (0 + 0 + ((1 - 0) / 2) * c)) := by
    have ht1 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using ht1.pow 2
    simpa [div_eq_mul_inv] using
      ((((tendsto_const_nhds (x := a)).mul ht2).add
        ((tendsto_const_nhds (x := b)).mul ht1)).add
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub ht1).mul
          (tendsto_const_nhds (x := (2 : ℝ)⁻¹))).mul
          (tendsto_const_nhds (x := c))))
  have hlim_nn : 0 ≤ 0 + 0 + ((1 - 0) / 2) * c :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hdiv_lim⟩)
  linarith

private lemma dirac_singleton_one_hasCompactSupport {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : A.IsPositive) :
    (SemispectralMeasure.dirac (1 : ℝ≥0) A hA).HasCompactSupport := by
  refine (SemispectralMeasure.hasCompactSupport_iff _).mpr
    ⟨{1}, isCompact_singleton, ((SemispectralMeasure.dirac (1 : ℝ≥0) A hA).isSupportedIn_iff
      {1}).mpr fun ξ ↦ ?_⟩
  rw [SemispectralMeasure.dirac_diag, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton 1).compl]
  simp

private lemma pow_comp_aglerDefect_two_eq_of_isMIsometry_three {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (h3 : IsMIsometry 3 T) (n : ℕ) :
    (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) = aglerDefect 2 T := by
  induction n with
  | zero => simp [pow_zero, ← mul_def]
  | succ k ih =>
    have h3eq : T.adjoint ∘L aglerDefect 2 T ∘L T = aglerDefect 2 T := by
      have hzero : aglerDefect 3 T = 0 := (isMIsometry_iff 3 T).mp h3
      rw [aglerDefect_succ, sub_eq_zero] at hzero
      exact hzero
    simp_rw [← mul_def] at ih h3eq ⊢
    rw [pow_succ', pow_succ]
    calc (T.adjoint * T.adjoint ^ k) * (aglerDefect 2 T * (T ^ k * T))
        = T.adjoint * (T.adjoint ^ k * (aglerDefect 2 T * T ^ k)) * T := by
          simp only [mul_assoc]
      _ = T.adjoint * (aglerDefect 2 T * T) := by rw [ih, mul_assoc]
      _ = aglerDefect 2 T := h3eq

/-- **Every `3`-isometry is CPD** (Jabłoński–Jung–Stochel 2022, Proposition 4.3.1). -/
theorem IsMIsometry.isCPD_of_three {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (h3 : IsMIsometry 3 T) : T.IsCPD := by
  have hB2_pos := h3.isPositive_aglerDefect_two_of_three
  set D := SemispectralMeasure.dirac (1 : ℝ≥0) (aglerDefect 2 T) hB2_pos
  refine (isCPD_iff_exists_semispectralMeasure_aglerDefect T).mpr
    ⟨D, dirac_singleton_one_hasCompactSupport _ hB2_pos, fun n ↦ ?_⟩
  have hp_meas : Measurable (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
    ((Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n).measurable
  rw [pow_comp_aglerDefect_two_eq_of_isMIsometry_three h3 n,
    integral_dirac 1 (aglerDefect 2 T) hB2_pos hp_meas]
  simp

/-- **Explicit Agler defect measure of a `3`-isometry** (Jabłoński–Jung–Stochel 2022,
Proposition 4.3.1): `M_T = δ₁(aglerDefect 2 T)`. -/
theorem IsMIsometry.aglerDefectMeasure_of_three {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (h3 : IsMIsometry 3 T) :
    h3.isCPD_of_three.aglerDefectMeasure =
      SemispectralMeasure.dirac 1 (aglerDefect 2 T) h3.isPositive_aglerDefect_two_of_three := by
  refine semispectralMeasure_aglerDefect_eq_of_moments
    h3.isCPD_of_three.hasCompactSupport_aglerDefectMeasure
    (dirac_singleton_one_hasCompactSupport _ h3.isPositive_aglerDefect_two_of_three)
    h3.isCPD_of_three.adjoint_pow_comp_aglerDefect_two_comp_eq_integral fun n ↦ ?_
  have hp_meas : Measurable (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
    ((Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n).measurable
  rw [pow_comp_aglerDefect_two_eq_of_isMIsometry_three h3 n,
    integral_dirac 1 (aglerDefect 2 T) h3.isPositive_aglerDefect_two_of_three hp_meas]
  simp

/-- **Support of the Agler defect measure of a `3`-isometry** (Jabłoński–Jung–Stochel 2022,
Proposition 4.3.1): `M_T` is supported in `{1}`. -/
theorem IsMIsometry.isSupportedIn_aglerDefectMeasure_singleton_one {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (h3 : IsMIsometry 3 T) :
    h3.isCPD_of_three.aglerDefectMeasure.IsSupportedIn {1} := by
  rw [h3.aglerDefectMeasure_of_three, SemispectralMeasure.isSupportedIn_iff]
  intro ξ
  rw [SemispectralMeasure.dirac_diag, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton 1).compl]
  simp

/-- **Equivalence between `3`-isometricity and `{1}`-support of `M_T` for CPD operators**
(Jabłoński–Jung–Stochel 2022, Proposition 4.3.1). -/
theorem IsCPD.isMIsometry_three_iff_isSupportedIn_singleton_one {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsCPD) :
    IsMIsometry 3 T ↔ hT.aglerDefectMeasure.IsSupportedIn {1} := by
  constructor
  · intro h3
    have huniq := semispectralMeasure_aglerDefect_eq_of_moments
      hT.hasCompactSupport_aglerDefectMeasure
      h3.isCPD_of_three.hasCompactSupport_aglerDefectMeasure
      hT.adjoint_pow_comp_aglerDefect_two_comp_eq_integral
      h3.isCPD_of_three.adjoint_pow_comp_aglerDefect_two_comp_eq_integral
    rw [huniq]
    exact h3.isSupportedIn_aglerDefectMeasure_singleton_one
  · intro hsupp
    rw [isMIsometry_iff, show (3 : ℕ) = 2 + 1 from rfl, aglerDefect_two_add_eq_integral hT 1]
    simp only [pow_one]
    have hcont : Continuous (fun x : ℝ≥0 ↦ (x : ℂ) - 1) :=
      (Complex.continuous_ofReal.comp NNReal.continuous_coe).sub continuous_const
    have hmem : MemL1 hT.aglerDefectMeasure (fun x : ℝ≥0 ↦ (x : ℂ) - 1) :=
      memL1_of_continuous_of_hasCompactSupport
        hT.hasCompactSupport_aglerDefectMeasure hcont.measurable hcont
    rw [integral_congr_of_isSupportedIn hsupp hmem (g := 0) measurable_zero
      (fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx]),
      integral_zero hT.aglerDefectMeasure]

/-- **Reduction of `m`-isometric CPD operators to `3`-isometries** (Jabłoński–Jung–Stochel 2022,
Proposition 4.3.1): if `T` is CPD and an `m`-isometry, then `hT.aglerDefectMeasure` is supported
in `{1}`. -/
theorem IsCPD.isSupportedIn_aglerDefectMeasure_singleton_one_of_isMIsometry {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsCPD) {m : ℕ} (hm : IsMIsometry m T) :
    hT.aglerDefectMeasure.IsSupportedIn {1} := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have h1 : aglerDefect 0 T = 0 := (isMIsometry_iff 0 T).mp hm
    rw [aglerDefect_zero] at h1
    rw [SemispectralMeasure.isSupportedIn_iff]
    intro ξ
    have hξ0 : ξ = 0 := by
      simpa using congrArg (fun S : H →L[ℂ] H ↦ S ξ) h1
    have h0 : hT.aglerDefectMeasure.diag ξ Set.univ = 0 := by
      have hr : (hT.aglerDefectMeasure.diag ξ).real Set.univ = 0 := by
        rw [hT.aglerDefectMeasure.diag_real_univ, hξ0, inner_zero_left, Complex.zero_re]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hr
    exact measure_mono_null (Set.subset_univ _) h0
  · have h2m2 : IsMIsometry (2 + 2 * m) T := hm.mono (by omega)
    have hint0 : integral hT.aglerDefectMeasure (fun x : ℝ≥0 ↦ ((x : ℂ) - 1) ^ (2 * m)) = 0 := by
      rw [← aglerDefect_two_add_eq_integral hT (2 * m)]
      exact (isMIsometry_iff _ _).mp h2m2
    have hcont : Continuous (fun x : ℝ≥0 ↦ ((x : ℂ) - 1) ^ (2 * m)) :=
      ((Complex.continuous_ofReal.comp NNReal.continuous_coe).sub continuous_const).pow (2 * m)
    have hmem : MemL1 hT.aglerDefectMeasure (fun x : ℝ≥0 ↦ ((x : ℂ) - 1) ^ (2 * m)) :=
      memL1_of_continuous_of_hasCompactSupport
        hT.hasCompactSupport_aglerDefectMeasure hcont.measurable hcont
    rw [SemispectralMeasure.isSupportedIn_iff]
    intro ξ
    have hre0 : ∫ x : ℝ≥0, ((x : ℝ) - 1) ^ (2 * m) ∂(hT.aglerDefectMeasure.diag ξ) = 0 := by
      have hin := inner_integral_self hT.aglerDefectMeasure hmem ξ
      rw [hint0, zero_apply, inner_zero_right] at hin
      have hcast : ∫ x : ℝ≥0, ((x : ℂ) - 1) ^ (2 * m) ∂(hT.aglerDefectMeasure.diag ξ) =
          Complex.ofReal (∫ x : ℝ≥0, ((x : ℝ) - 1) ^ (2 * m) ∂(hT.aglerDefectMeasure.diag ξ)) := by
        rw [← integral_complex_ofReal]
        congr 1
        ext x
        push_cast
        rfl
      rw [hcast] at hin
      exact Complex.ofReal_eq_zero.mp hin.symm
    have hintR : Integrable (fun x : ℝ≥0 ↦ ((x : ℝ) - 1) ^ (2 * m))
        (hT.aglerDefectMeasure.diag ξ) :=
      (hmem.integrable ξ).re.congr (ae_of_all _ fun x ↦ by dsimp; norm_cast)
    have hnn : 0 ≤ᵐ[hT.aglerDefectMeasure.diag ξ] fun x : ℝ≥0 ↦ ((x : ℝ) - 1) ^ (2 * m) :=
      ae_of_all _ fun x ↦ Even.pow_nonneg (even_two_mul m) ((x : ℝ) - 1)
    have hae : (fun x : ℝ≥0 ↦ ((x : ℝ) - 1) ^ (2 * m)) =ᵐ[hT.aglerDefectMeasure.diag ξ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hintR).mp hre0
    have hcompl : ({1} : Set ℝ≥0)ᶜ = {x : ℝ≥0 | ((x : ℝ) - 1) ^ (2 * m) ≠ 0} := by
      ext x
      simp [Nat.mul_ne_zero two_ne_zero hmpos.ne', sub_eq_zero]
    rw [hcompl]
    exact ae_iff.mp hae

/-- **Reduction of `m`-isometric CPD operators to `3`-isometries** (Jabłoński–Jung–Stochel 2022,
Proposition 4.3.1): if `T` is CPD and an `m`-isometry, then `T` is a `3`-isometry. -/
theorem IsCPD.isMIsometry_three_of_isMIsometry {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) {m : ℕ}
    (hm : IsMIsometry m T) : IsMIsometry 3 T :=
  (hT.isMIsometry_three_iff_isSupportedIn_singleton_one).mpr
    (hT.isSupportedIn_aglerDefectMeasure_singleton_one_of_isMIsometry hm)

end MIsometryCPD

end ContinuousLinearMap
