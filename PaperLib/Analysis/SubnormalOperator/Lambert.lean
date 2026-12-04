/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.SemispectralMeasure.Naimark
public import PaperLib.Analysis.SubnormalOperator.Basic
public import PaperLib.Analysis.SubnormalOperator.MomentSequence
public import PaperLib.Analysis.SubnormalOperator.Quasinormal

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral

/-!
# Embry's Subnormality Criterion and Lambert's Moment Characterization

Embry's operator-valued radial moment characterization of subnormal operators on a complex Hilbert
space `H` and Lambert's scalar positive-definiteness characterization of subnormality via the
sequences `n ↦ ‖(T ^ n) x‖ ^ 2`.

## Main declarations

- `ContinuousLinearMap.isSubnormal_of_semispectralMeasure_nnreal`,
  `ContinuousLinearMap.isSubnormal_of_exists_semispectralMeasure_nnreal`,
  `ContinuousLinearMap.isSubnormal_iff_exists_semispectralMeasure_nnreal`: Embry's criterion
  characterizing subnormality of `T : H →L[ℂ] H` by the existence of a normalized compactly
  supported semispectral measure `G₀` on `ℝ≥0` satisfying
  `∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n)`.
- `ContinuousLinearMap.semispectralMeasure_nnreal_eq_of_forall_adjoint_pow_mul_pow_eq`,
  `ContinuousLinearMap.exists_semispectralMeasure_nnreal_of_forall_isPDSeq`: construction and
  uniqueness of the compactly supported normalized radial semispectral measure `G₀` on `ℝ≥0`
  (supported in `Set.Icc 0 ⟨‖T‖ ^ 2, sq_nonneg ‖T‖⟩`) from positive definiteness of all orbit-norm
  sequences `n ↦ ‖(T ^ n) x‖ ^ 2`.
- `ContinuousLinearMap.isSubnormal_iff_forall_isPDSeq`: Lambert's theorem
  `T.IsSubnormal ↔ ∀ x : H, MomentSequence.IsPDSeq (fun n ↦ ‖(T ^ n) x‖ ^ 2)`.
-/

public section

noncomputable section

open MeasureTheory Filter Function Set Polynomial TauCeti PaperLib.MeasureTheory.SemispectralMeasure
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace ContinuousLinearMap

universe u

/-! ### Section 1: Embry's Subnormality Criterion -/

section EmbrySubnormality

private lemma inner_adjoint_pow_mul_pow_self {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) (x : H) :
    ⟪x, (T.adjoint ^ n * T ^ n) x⟫_ℂ = ((‖(T ^ n) x‖ ^ 2 : ℝ) : ℂ) := by
  have hadj : (T ^ n).adjoint = T.adjoint ^ n := by
    simp only [← star_eq_adjoint, star_pow]
  calc ⟪x, (T.adjoint ^ n * T ^ n) x⟫_ℂ
      = ⟪x, (T ^ n).adjoint ((T ^ n) x)⟫_ℂ := by rw [mul_apply_eq_comp, ← hadj]
    _ = ⟪(T ^ n) x, (T ^ n) x⟫_ℂ := adjoint_inner_right (T ^ n) x ((T ^ n) x)
    _ = ((‖(T ^ n) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl

private lemma inner_adjoint_pow_mul_pow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) (x y : H) :
    ⟪x, (T.adjoint ^ n * T ^ n) y⟫_ℂ = ⟪(T ^ n) x, (T ^ n) y⟫_ℂ := by
  have hadj : (T ^ n).adjoint = T.adjoint ^ n := by
    simp only [← star_eq_adjoint, star_pow]
  rw [mul_apply_eq_comp, ← hadj, adjoint_inner_right]

private lemma memL1_nnreal_pow {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G₀ : SemispectralMeasure ℝ≥0 H} (hsupp : G₀.HasCompactSupport) (n : ℕ) :
    MemL1 G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
  have hcont : Continuous (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
    (Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n
  exact memL1_of_continuous_of_hasCompactSupport hsupp hcont.measurable hcont

private lemma integral_diag_pow_eq_norm_pow_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} {G₀ : SemispectralMeasure ℝ≥0 H}
    (hsupp : G₀.HasCompactSupport)
    (hmom : ∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n))
    (n : ℕ) (x : H) :
    ∫ t : ℝ≥0, (t : ℝ) ^ n ∂(G₀.diag x) = ‖(T ^ n) x‖ ^ 2 := by
  have hL1 : MemL1 G₀ (fun t : ℝ≥0 ↦ (t : ℂ) ^ n) := memL1_nnreal_pow hsupp n
  have h1 : ⟪x, (T.adjoint ^ n * T ^ n) x⟫_ℂ = ∫ t : ℝ≥0, (t : ℂ) ^ n ∂(G₀.diag x) := by
    rw [hmom n, inner_integral_self G₀ hL1 x]
  have hfun : (fun t : ℝ≥0 ↦ (t : ℂ) ^ n) = fun t : ℝ≥0 ↦ (((t : ℝ) ^ n : ℝ) : ℂ) := by
    ext t; push_cast; rfl
  rw [inner_adjoint_pow_mul_pow_self, hfun, integral_complex_ofReal] at h1
  exact Complex.ofReal_injective h1.symm

private lemma diag_apply_T_singleton_zero {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} {G₀ : SemispectralMeasure ℝ≥0 H}
    {R : ℝ≥0} (hsuppR : G₀.IsSupportedIn (Set.Icc 0 R)) (hsupp : G₀.HasCompactSupport)
    (hmom : ∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n)) (x : H) :
    G₀.diag (T x) {0} = 0 := by
  let S : Set ℝ≥0 := Set.Icc 0 R
  let μ₁ : Measure ℝ≥0 := G₀.diag (T x)
  let μ₂ : Measure ℝ≥0 := (G₀.diag x).withDensity fun t : ℝ≥0 ↦ (t : ℝ≥0∞)
  have hμ₁_supp : μ₁ Sᶜ = 0 := (G₀.isSupportedIn_iff S).mp hsuppR (T x)
  have hμ₀_supp : G₀.diag x Sᶜ = 0 := (G₀.isSupportedIn_iff S).mp hsuppR x
  have hμ₂_supp : μ₂ Sᶜ = 0 := withDensity_absolutelyContinuous _ _ hμ₀_supp
  have hμ₂_fin : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have haeS : ∀ᵐ t : ℝ≥0 ∂(G₀.diag x), t ∈ S := mem_ae_iff.mpr hμ₀_supp
    have hae : ∀ᵐ t : ℝ≥0 ∂(G₀.diag x), (t : ℝ≥0∞) ≤ (R : ℝ≥0∞) := by
      filter_upwards [haeS] with t ht
      exact ENNReal.coe_le_coe.mpr ht.2
    calc ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂(G₀.diag x)
        ≤ ∫⁻ _ : ℝ≥0, (R : ℝ≥0∞) ∂(G₀.diag x) := lintegral_mono_ae hae
      _ = (R : ℝ≥0∞) * (G₀.diag x) Set.univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top (G₀.diag x) Set.univ)
  have hmom_eq : ∀ n : ℕ, ∫ t : ℝ≥0, (t : ℝ) ^ n ∂μ₁ = ∫ t : ℝ≥0, (t : ℝ) ^ n ∂μ₂ := fun n ↦ by
    have hm1 : ∫ t : ℝ≥0, (t : ℝ) ^ n ∂μ₁ = ‖(T ^ (n + 1)) x‖ ^ 2 := by
      rw [integral_diag_pow_eq_norm_pow_sq hsupp hmom n (T x), pow_succ T n, mul_apply_eq_comp]
    have hm2 : ∫ t : ℝ≥0, (t : ℝ) ^ n ∂μ₂ = ‖(T ^ (n + 1)) x‖ ^ 2 := by
      dsimp only [μ₂]
      rw [integral_withDensity_eq_integral_smul (f := fun t : ℝ≥0 ↦ t) measurable_id]
      have hsmul : (fun t : ℝ≥0 ↦ t • (t : ℝ) ^ n) = fun t : ℝ≥0 ↦ (t : ℝ) ^ (n + 1) := by
        ext t; simp [NNReal.smul_def, smul_eq_mul, pow_succ']
      rw [hsmul, integral_diag_pow_eq_norm_pow_sq hsupp hmom (n + 1) x]
    exact hm1.trans hm2.symm
  have heq : μ₁ = μ₂ :=
    MeasureTheory.Measure.ext_of_forall_integral_pow_eq_of_support_nnreal isCompact_Icc
      hμ₁_supp hμ₂_supp hmom_eq
  change μ₁ {0} = 0
  rw [heq, MeasureTheory.withDensity_apply _ (measurableSet_singleton 0)]
  have hzero : ∫⁻ t in ({0} : Set ℝ≥0), (t : ℝ≥0∞) ∂(G₀.diag x) =
      ∫⁻ _ in ({0} : Set ℝ≥0), (0 : ℝ≥0∞) ∂(G₀.diag x) :=
    setLIntegral_congr_fun (measurableSet_singleton 0) fun t ht ↦ by
      simp [Set.mem_singleton_iff.mp ht]
  rw [hzero, lintegral_zero]

private def sqrtIndBB (R : ℝ≥0) : BoundedBorelFunction ℝ≥0 :=
  BoundedBorelFunction.ofFunction
    ((Set.Icc 0 R).indicator fun x : ℝ≥0 ↦ (Real.sqrt (x : ℝ) : ℂ))
    ((Complex.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp NNReal.continuous_coe.measurable)).indicator
      measurableSet_Icc)
    ⟨Real.sqrt (R : ℝ), Real.sqrt_nonneg _, fun x ↦ by
      by_cases hx : x ∈ Set.Icc 0 R
      · simp only [hx, Set.indicator_of_mem, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr hx.2)
      · simp [hx, Real.sqrt_nonneg]⟩

private lemma sqrtIndBB_apply (R : ℝ≥0) (x : ℝ≥0) :
    sqrtIndBB R x = (Set.Icc 0 R).indicator (fun y : ℝ≥0 ↦ (Real.sqrt (y : ℝ) : ℂ)) x :=
  BoundedBorelFunction.ofFunction_apply _ _ _ x

private lemma star_sqrtIndBB (R : ℝ≥0) : star (sqrtIndBB R) = sqrtIndBB R := by
  ext x
  rw [BoundedBorelFunction.star_apply, sqrtIndBB_apply]
  by_cases hx : x ∈ Set.Icc 0 R <;> simp [hx]

private def powIndBB (R : ℝ≥0) (k : ℕ) : BoundedBorelFunction ℝ≥0 :=
  BoundedBorelFunction.indicator (Set.Icc 0 R) measurableSet_Icc 1 *
    (sqrtIndBB R * sqrtIndBB R) ^ k

private lemma powIndBB_apply (R : ℝ≥0) (k : ℕ) (x : ℝ≥0) :
    powIndBB R k x = (Set.Icc 0 R).indicator (fun y : ℝ≥0 ↦ (y : ℂ) ^ k) x := by
  change (BoundedBorelFunction.indicator (Set.Icc 0 R) measurableSet_Icc 1 x) *
    ((sqrtIndBB R * sqrtIndBB R) ^ k) x = _
  rw [BoundedBorelFunction.indicator_apply, BoundedBorelFunction.coe_pow, Pi.pow_apply,
    BoundedBorelFunction.mul_apply, sqrtIndBB_apply]
  by_cases hx : x ∈ Set.Icc 0 R
  · simp only [hx, Set.indicator_of_mem, BoundedBorelFunction.one_apply, one_mul]
    have hsq : (Real.sqrt (x : ℝ) : ℂ) * (Real.sqrt (x : ℝ) : ℂ) = (x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (NNReal.coe_nonneg x)]
    rw [hsq]
  · simp [hx]

private def polyIndBB (R : ℝ≥0) (p : ℝ[X]) : BoundedBorelFunction ℝ≥0 :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℂ) • powIndBB R k

private lemma polyIndBB_apply (R : ℝ≥0) (p : ℝ[X]) (x : ℝ≥0) :
    polyIndBB R p x = (Set.Icc 0 R).indicator (fun y : ℝ≥0 ↦ ((p.eval (y : ℝ) : ℝ) : ℂ)) x := by
  dsimp only [polyIndBB]
  have hsum : (∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℂ) • powIndBB R k) x =
      ∑ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k : ℂ) • powIndBB R k) x := by
    induction Finset.range (p.natDegree + 1) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, BoundedBorelFunction.add_apply, ih, Finset.sum_insert ha]
  rw [hsum]
  by_cases hx : x ∈ Set.Icc 0 R
  · simp only [hx, Set.indicator_of_mem, BoundedBorelFunction.smul_apply, powIndBB_apply]
    rw [Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rfl
  · rw [Set.indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [BoundedBorelFunction.smul_apply, powIndBB_apply, Set.indicator_of_notMem hx, mul_zero]

private def polyCLM {K₁ : Type u} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    (B : K₁ →L[ℂ] K₁) (p : ℝ[X]) : K₁ →L[ℂ] K₁ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℂ) • B ^ k

private lemma integral_powIndBB_eq {K₁ : Type u} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] {P : ProjValMeasure ℝ≥0 K₁} {R : ℝ≥0}
    (hPsupp : P.toSemispectralMeasure.IsSupportedIn (Set.Icc 0 R)) (k : ℕ) :
    P.integral (powIndBB R k) = P.integral (sqrtIndBB R * sqrtIndBB R) ^ k := by
  have hSc : P.proj (Set.Icc 0 R)ᶜ measurableSet_Icc.compl = 0 := by
    rw [← P.toSemispectralMeasure_op]
    exact (P.toSemispectralMeasure.isSupportedIn_iff_op_compl_eq_zero measurableSet_Icc).mp hPsupp
  have hS1 : P.proj (Set.Icc 0 R) measurableSet_Icc = 1 := by
    have hc := P.proj_compl (Set.Icc 0 R) measurableSet_Icc
    rw [hSc] at hc
    exact (sub_eq_zero.mp hc.symm).symm
  dsimp only [powIndBB]
  rw [map_mul, map_pow, P.integral_indicator measurableSet_Icc, hS1, one_mul]

private lemma integral_polyIndBB_eq {K₁ : Type u} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] {P : ProjValMeasure ℝ≥0 K₁} {R : ℝ≥0}
    (hPsupp : P.toSemispectralMeasure.IsSupportedIn (Set.Icc 0 R)) (p : ℝ[X]) :
    P.integral (polyIndBB R p) = polyCLM (P.integral (sqrtIndBB R * sqrtIndBB R)) p := by
  dsimp only [polyIndBB, polyCLM]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, integral_powIndBB_eq hPsupp k]

private lemma exists_polyCLM_norm_sub_le {K₁ : Type u} [NormedAddCommGroup K₁]
    [InnerProductSpace ℂ K₁] [CompleteSpace K₁] {P : ProjValMeasure ℝ≥0 K₁} {R : ℝ≥0}
    (hPsupp : P.toSemispectralMeasure.IsSupportedIn (Set.Icc 0 R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X],
      ‖polyCLM (P.integral (sqrtIndBB R * sqrtIndBB R)) p - P.integral (sqrtIndBB R)‖ ≤ ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (R : ℝ) Real.sqrt
    Real.continuous_sqrt.continuousOn ε hε
  refine ⟨p, ?_⟩
  rw [← integral_polyIndBB_eq hPsupp p, ← map_sub]
  refine P.norm_integral_le hε.le fun x ↦ ?_
  rw [BoundedBorelFunction.sub_apply, polyIndBB_apply, sqrtIndBB_apply]
  by_cases hx : x ∈ Set.Icc 0 R
  · simp only [hx, Set.indicator_of_mem, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hp (x : ℝ) ⟨x.2, NNReal.coe_le_coe.mpr hx.2⟩).le
  · simp [hx, hε.le]

private lemma exists_polyCLM_mul_sqrt_near_of_proj_zero {K₁ : Type u} [NormedAddCommGroup K₁]
    [InnerProductSpace ℂ K₁] [CompleteSpace K₁] {P : ProjValMeasure ℝ≥0 K₁} {R : ℝ≥0}
    (hPsupp : P.toSemispectralMeasure.IsSupportedIn (Set.Icc 0 R)) {v : K₁}
    (hv0 : P.proj {0} (measurableSet_singleton 0) v = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ[X],
      ‖P.integral (sqrtIndBB R)
        (polyCLM (P.integral (sqrtIndBB R * sqrtIndBB R)) p v) - v‖ < δ := by
  let μ : Measure ℝ≥0 := P.diag v
  have hμ0 : μ {0} = 0 := by
    have hsq := P.norm_sq_proj_apply {0} (measurableSet_singleton 0) v
    rw [hv0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact (measureReal_eq_zero_iff (measure_ne_top μ {0})).mp
      (by rw [measureReal_def]; exact hsq.symm)
  let E : ℕ → Set ℝ≥0 := fun k ↦ Set.Icc 0 (1 / ((k : ℝ≥0) + 1))
  have hE_anti : Antitone E := fun i j hij x hx ↦ by
    refine ⟨zero_le, hx.2.trans ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hE_inter : (⋂ k : ℕ, E k) = {0} := by
    ext x
    simp only [Set.mem_iInter, E, Set.mem_Icc, zero_le, true_and, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx k ↦ by simp [hx]⟩
    apply NNReal.eq
    refine le_antisymm ?_ x.2
    exact ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k ↦ by exact_mod_cast hx k)
  have htend_E : Tendsto (fun k : ℕ ↦ μ.real (E k)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ ↦ μ (E k)) atTop (𝓝 (μ (⋂ k : ℕ, E k))) :=
      tendsto_measure_iInter_atTop (fun k ↦ measurableSet_Icc.nullMeasurableSet) hE_anti
        ⟨0, measure_ne_top μ (E 0)⟩
    rw [hE_inter, hμ0] at ht0
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend_E).2 (δ ^ 2 / 8) (by positivity)).exists
  let r : ℝ := 1 / ((k : ℝ) + 1)
  have hr : 0 < r := by positivity
  let h : ℝ → ℝ := fun t ↦ Real.sqrt (max t 0) / max t r
  have hh_cont : Continuous h :=
    Continuous.div (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
      (continuous_id.max continuous_const) fun t ↦ (lt_of_lt_of_le hr (le_max_right t r)).ne'
  let M : ℝ := ((R : ℝ) + 1) * (μ.real Set.univ + 1)
  have hM : 0 < M := by
    have := NNReal.coe_nonneg R
    have := measureReal_nonneg (μ := μ) (s := Set.univ)
    positivity
  let η : ℝ := Real.sqrt (δ ^ 2 / (8 * M))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (R : ℝ) h hh_cont.continuousOn η hη
  refine ⟨p, ?_⟩
  let e_S : BoundedBorelFunction ℝ≥0 :=
    BoundedBorelFunction.indicator (Set.Icc 0 R) measurableSet_Icc 1
  have he_S_v : P.integral e_S v = v := by
    have hSc : P.proj (Set.Icc 0 R)ᶜ measurableSet_Icc.compl = 0 := by
      rw [← P.toSemispectralMeasure_op]
      exact (P.toSemispectralMeasure.isSupportedIn_iff_op_compl_eq_zero measurableSet_Icc).mp hPsupp
    have hS1 : P.proj (Set.Icc 0 R) measurableSet_Icc = 1 := by
      have hc := P.proj_compl (Set.Icc 0 R) measurableSet_Icc
      rw [hSc] at hc
      exact (sub_eq_zero.mp hc.symm).symm
    rw [P.integral_indicator measurableSet_Icc, hS1, one_apply_eq_self]
  have hvec : P.integral (sqrtIndBB R)
        (polyCLM (P.integral (sqrtIndBB R * sqrtIndBB R)) p v) - v =
      P.integral (sqrtIndBB R * polyIndBB R p - e_S) v := by
    rw [← integral_polyIndBB_eq hPsupp p, ← mul_apply_eq_comp, ← map_mul,
      map_sub, sub_apply, he_S_v]
  rw [← sq_lt_sq₀ (norm_nonneg _) hδ.le, hvec, P.norm_sq_integral_apply]
  change ∫ x : ℝ≥0, ‖(sqrtIndBB R * polyIndBB R p - e_S) x‖ ^ 2 ∂μ < δ ^ 2
  let g_dom : ℝ≥0 → ℝ := fun x ↦
    2 * (Real.sqrt (R : ℝ) * η) ^ 2 + 2 * (E k).indicator (fun _ ↦ (1 : ℝ)) x
  have hg_int : Integrable g_dom μ :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator measurableSet_Icc).const_mul 2)
  have hpt : ∀ x : ℝ≥0, ‖(sqrtIndBB R * polyIndBB R p - e_S) x‖ ^ 2 ≤ g_dom x := fun x ↦ by
    rw [BoundedBorelFunction.sub_apply, BoundedBorelFunction.mul_apply,
      sqrtIndBB_apply, polyIndBB_apply, BoundedBorelFunction.indicator_apply]
    by_cases hx : x ∈ Set.Icc 0 R
    · simp only [hx, Set.indicator_of_mem, BoundedBorelFunction.one_apply]
      have hval : ((Real.sqrt (x : ℝ) : ℂ) * ((p.eval (x : ℝ) : ℝ) : ℂ) - 1) =
          (((Real.sqrt (x : ℝ) * p.eval (x : ℝ) - 1 : ℝ)) : ℂ) := by push_cast; ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hx_real : (x : ℝ) ∈ Set.Icc 0 (R : ℝ) := ⟨x.2, NNReal.coe_le_coe.mpr hx.2⟩
      have ha : |Real.sqrt (x : ℝ) * (p.eval (x : ℝ) - h (x : ℝ))| ≤ Real.sqrt (R : ℝ) * η := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul (Real.sqrt_le_sqrt hx_real.2) (hp (x : ℝ) hx_real).le
          (abs_nonneg _) (Real.sqrt_nonneg _)
      have hsh : Real.sqrt (x : ℝ) * h (x : ℝ) = (x : ℝ) / max (x : ℝ) r := by
        dsimp only [h]
        rw [max_eq_left (NNReal.coe_nonneg x), ← mul_div_assoc,
          Real.mul_self_sqrt (NNReal.coe_nonneg x)]
      have hb : |Real.sqrt (x : ℝ) * h (x : ℝ) - 1| ≤ (E k).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [hsh]
        by_cases hxk : x ∈ E k
        · simp only [hxk, Set.indicator_of_mem]
          have hdiv0 : 0 ≤ (x : ℝ) / max (x : ℝ) r :=
            div_nonneg x.2 (lt_of_lt_of_le hr (le_max_right _ _)).le
          have hdiv1 : (x : ℝ) / max (x : ℝ) r ≤ 1 :=
            div_le_one_of_le₀ (le_max_left _ _) (lt_of_lt_of_le hr (le_max_right _ _)).le
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hgt : r < (x : ℝ) := by
            have hnot : ¬ (x ≤ 1 / ((k : ℝ≥0) + 1)) := fun hle ↦ hxk ⟨zero_le, hle⟩
            have hlt : 1 / ((k : ℝ≥0) + 1) < x := lt_of_not_ge hnot
            have hr_eq : r = ((1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
              dsimp only [r]; push_cast; rfl
            rw [hr_eq]
            exact_mod_cast hlt
          rw [max_eq_left hgt.le, div_self (hr.trans hgt).ne', sub_self, abs_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      have hsplit : Real.sqrt (x : ℝ) * p.eval (x : ℝ) - 1 =
          Real.sqrt (x : ℝ) * (p.eval (x : ℝ) - h (x : ℝ)) +
            (Real.sqrt (x : ℝ) * h (x : ℝ) - 1) := by ring
      have h2sq : ∀ u w : ℝ, (u + w) ^ 2 ≤ 2 * u ^ 2 + 2 * w ^ 2 := fun u w ↦ by
        nlinarith [sq_nonneg (u - w)]
      have hsq_a : (Real.sqrt (x : ℝ) * (p.eval (x : ℝ) - h (x : ℝ))) ^ 2 ≤
          (Real.sqrt (R : ℝ) * η) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      have hsq_b : (Real.sqrt (x : ℝ) * h (x : ℝ) - 1) ^ 2 ≤
          (E k).indicator (fun _ ↦ (1 : ℝ)) x := by
        have hind_sq : ((E k).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 =
            (E k).indicator (fun _ ↦ (1 : ℝ)) x := by
          by_cases hxk : x ∈ E k <;> simp [hxk]
        rw [← hind_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [hsplit]
      exact (h2sq _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hsq_a zero_le_two)
        (mul_le_mul_of_nonneg_left hsq_b zero_le_two))
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      norm_num
      dsimp only [g_dom]
      have := Set.indicator_nonneg (s := E k) (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) x
      positivity
  have hint_lhs : Integrable (fun x ↦ ‖(sqrtIndBB R * polyIndBB R p - e_S) x‖ ^ 2) μ := by
    have hb : ∀ x, ‖(sqrtIndBB R * polyIndBB R p - e_S) x‖ ^ 2 ≤
        ‖sqrtIndBB R * polyIndBB R p - e_S‖ ^ 2 := fun x ↦
      pow_le_pow_left₀ (norm_nonneg _) (BoundedBorelFunction.norm_coe_le_norm _ x) 2
    refine Integrable.of_bound ?_ (‖sqrtIndBB R * polyIndBB R p - e_S‖ ^ 2)
      (ae_of_all _ fun x ↦ ?_)
    · exact (((BoundedBorelFunction.measurable _).norm).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb x
  have hint_le : ∫ x, ‖(sqrtIndBB R * polyIndBB R p - e_S) x‖ ^ 2 ∂μ ≤ ∫ x, g_dom x ∂μ :=
    integral_mono hint_lhs hg_int hpt
  have hg_eval : ∫ x, g_dom x ∂μ =
      2 * ((Real.sqrt (R : ℝ) * η) ^ 2 * μ.real Set.univ) + 2 * μ.real (E k) := by
    dsimp only [g_dom]
    rw [MeasureTheory.integral_add (integrable_const _)
      (((integrable_const (1 : ℝ)).indicator measurableSet_Icc).const_mul 2),
      MeasureTheory.integral_const, smul_eq_mul,
      integral_const_mul, MeasureTheory.integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one]
    ring
  have h1 : (Real.sqrt (R : ℝ) * η) ^ 2 * μ.real Set.univ ≤ δ ^ 2 / 8 := by
    have hsqR : Real.sqrt (R : ℝ) ^ 2 = (R : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg R)
    have hsqη : η ^ 2 = δ ^ 2 / (8 * M) := Real.sq_sqrt (by positivity)
    rw [mul_pow, hsqR, hsqη]
    have hleM : (R : ℝ) * μ.real Set.univ ≤ M := by
      dsimp only [M]
      exact mul_le_mul (by linarith) (by linarith)
        measureReal_nonneg (by have := NNReal.coe_nonneg R; positivity)
    calc (R : ℝ) * (δ ^ 2 / (8 * M)) * μ.real Set.univ
        = (δ ^ 2 / (8 * M)) * ((R : ℝ) * μ.real Set.univ) := by ring
      _ ≤ (δ ^ 2 / (8 * M)) * M := mul_le_mul_of_nonneg_left hleM (by positivity)
      _ = δ ^ 2 / 8 := by field_simp [hM.ne']
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  linarith

/-- **Embry's subnormality criterion (direct form)**: if `T : H →L[ℂ] H` admits a normalized
compactly supported semispectral measure `G₀` on `ℝ≥0` satisfying
`(T†)^n T^n = ∫ x^n dG₀(x)` for every `n : ℕ`, then `T` is subnormal. -/
theorem isSubnormal_of_semispectralMeasure_nnreal {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (G₀ : SemispectralMeasure ℝ≥0 H) (hnorm : G₀.IsNormalized) (hsupp : G₀.HasCompactSupport)
    (hmom : ∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n)) :
    T.IsSubnormal := by
  obtain ⟨K₀, hK₀c, hK₀s⟩ := (SemispectralMeasure.hasCompactSupport_iff G₀).mp hsupp
  obtain ⟨R, hR⟩ := hK₀c.bddAbove
  have hK₀_sub : K₀ ⊆ Set.Icc 0 R := fun x hx ↦ ⟨zero_le, hR hx⟩
  have hsuppR : G₀.IsSupportedIn (Set.Icc 0 R) := by
    rw [SemispectralMeasure.isSupportedIn_iff] at hK₀s ⊢
    exact fun ξ ↦ measure_mono_null (Set.compl_subset_compl.mpr hK₀_sub) (hK₀s ξ)
  obtain ⟨K₁, _, _, _, j₀, P, hG₀, hPsupp⟩ :=
    naimark_dilation_isSupportedIn G₀ hnorm measurableSet_Icc hsuppR
  let A₀ : K₁ →L[ℂ] K₁ := P.integral (sqrtIndBB R)
  let B₀ : K₁ →L[ℂ] K₁ := P.integral (sqrtIndBB R * sqrtIndBB R)
  have hA₀_sq : A₀ * A₀ = B₀ := (map_mul P.integral _ _).symm
  have hA₀_sa : IsSelfAdjoint A₀ := by
    change star A₀ = A₀
    dsimp only [A₀]
    rw [← map_star, star_sqrtIndBB]
  have hB₀_sa : IsSelfAdjoint B₀ := by
    change star B₀ = B₀
    rw [← hA₀_sq, star_mul, hA₀_sa.star_eq]
  have hAB₀_comm : Commute A₀ B₀ := by
    rw [Commute, SemiconjBy, ← hA₀_sq, mul_assoc]
  have hB₀_compr : ∀ n : ℕ,
      j₀.toContinuousLinearMap.adjoint ∘L (B₀ ^ n) ∘L j₀.toContinuousLinearMap =
        T.adjoint ^ n * T ^ n := fun n ↦ by
    have hpow_int : integral P.toSemispectralMeasure (powIndBB R n) = B₀ ^ n := by
      rw [integral_toSemispectralMeasure_eq, integral_powIndBB_eq hPsupp n]
    have hmem : MemL1 P.toSemispectralMeasure (powIndBB R n) :=
      MemL1.of_bdd (BoundedBorelFunction.measurable _) _
        (BoundedBorelFunction.norm_coe_le_norm _)
    have hconj := integral_conj P.toSemispectralMeasure j₀.toContinuousLinearMap hmem
    rw [← hG₀, hpow_int] at hconj
    have hmemG : MemL1 G₀ (powIndBB R n) := hG₀ ▸ hmem.conj j₀.toContinuousLinearMap
    have hcongr : integral G₀ (powIndBB R n) = integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
      integral_congr_of_isSupportedIn hsuppR hmemG
        ((Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n).measurable
        fun x hx ↦ by rw [powIndBB_apply, Set.indicator_of_mem hx]
    rw [← hconj, hcongr, hmom n]
  have hinner_gen : ∀ (m k : ℕ) (x y : H),
      ⟪A₀ ((B₀ ^ m) (j₀ x)), A₀ ((B₀ ^ k) (j₀ y))⟫_ℂ =
        ⟪(B₀ ^ m) (j₀ (T x)), (B₀ ^ k) (j₀ (T y))⟫_ℂ := fun m k x y ↦ by
    have hpow_adj : ∀ r : ℕ, (B₀ ^ r).adjoint = B₀ ^ r := fun r ↦ by
      simp only [← star_eq_adjoint, star_pow, hB₀_sa.star_eq]
    have h1 : ⟪A₀ ((B₀ ^ m) (j₀ x)), A₀ ((B₀ ^ k) (j₀ y))⟫_ℂ =
        ⟪(T ^ (m + k + 1)) x, (T ^ (m + k + 1)) y⟫_ℂ := by
      have hop : (B₀ ^ m) * (A₀ * (A₀ * B₀ ^ k)) = B₀ ^ (m + k + 1) := by
        rw [← mul_assoc A₀ A₀, hA₀_sq, ← pow_succ', ← pow_add,
          show m + (k + 1) = m + k + 1 by omega]
      calc ⟪A₀ ((B₀ ^ m) (j₀ x)), A₀ ((B₀ ^ k) (j₀ y))⟫_ℂ
          = ⟪(B₀ ^ m) (j₀ x), A₀.adjoint (A₀ ((B₀ ^ k) (j₀ y)))⟫_ℂ :=
              (adjoint_inner_right A₀ _ _).symm
        _ = ⟪j₀ x, (B₀ ^ m).adjoint (A₀ (A₀ ((B₀ ^ k) (j₀ y))))⟫_ℂ := by
              rw [hA₀_sa.adjoint_eq, ← adjoint_inner_right (B₀ ^ m)]
        _ = ⟪j₀ x, ((B₀ ^ m) * (A₀ * (A₀ * B₀ ^ k))) (j₀ y)⟫_ℂ := by
              rw [hpow_adj]; rfl
        _ = ⟪x, (j₀.toContinuousLinearMap.adjoint ∘L (B₀ ^ (m + k + 1)) ∘L
              j₀.toContinuousLinearMap) y⟫_ℂ := by
              rw [hop, comp_apply, comp_apply, adjoint_inner_right]; rfl
        _ = ⟪(T ^ (m + k + 1)) x, (T ^ (m + k + 1)) y⟫_ℂ := by
              rw [hB₀_compr, inner_adjoint_pow_mul_pow]
    have h2 : ⟪(B₀ ^ m) (j₀ (T x)), (B₀ ^ k) (j₀ (T y))⟫_ℂ =
        ⟪(T ^ (m + k + 1)) x, (T ^ (m + k + 1)) y⟫_ℂ := by
      calc ⟪(B₀ ^ m) (j₀ (T x)), (B₀ ^ k) (j₀ (T y))⟫_ℂ
          = ⟪j₀ (T x), ((B₀ ^ m).adjoint * B₀ ^ k) (j₀ (T y))⟫_ℂ :=
              (adjoint_inner_right (B₀ ^ m) _ _).symm
        _ = ⟪T x, (j₀.toContinuousLinearMap.adjoint ∘L (B₀ ^ (m + k)) ∘L
              j₀.toContinuousLinearMap) (T y)⟫_ℂ := by
              rw [hpow_adj, ← pow_add, comp_apply, comp_apply, adjoint_inner_right]; rfl
        _ = ⟪(T ^ (m + k)) (T x), (T ^ (m + k)) (T y)⟫_ℂ := by
              rw [hB₀_compr, inner_adjoint_pow_mul_pow]
        _ = ⟪(T ^ (m + k + 1)) x, (T ^ (m + k + 1)) y⟫_ℂ := by
              rw [pow_succ T (m + k), mul_apply_eq_comp, mul_apply_eq_comp]
    exact h1.trans h2.symm
  classical
  let Φ : (ℕ →₀ H) →ₗ[ℂ] K₁ :=
    Finsupp.lsum ℂ fun m : ℕ ↦ ((A₀ * B₀ ^ m).comp j₀.toContinuousLinearMap).toLinearMap
  let Ψ : (ℕ →₀ H) →ₗ[ℂ] K₁ :=
    Finsupp.lsum ℂ fun m : ℕ ↦ (((B₀ ^ m).comp j₀.toContinuousLinearMap).comp T).toLinearMap
  have hΦ_single : ∀ (m : ℕ) (x : H), Φ (Finsupp.single m x) = A₀ ((B₀ ^ m) (j₀ x)) :=
    fun m x ↦ by
      change (Finsupp.lsum ℂ fun k : ℕ ↦
        ((A₀ * B₀ ^ k).comp j₀.toContinuousLinearMap).toLinearMap) (Finsupp.single m x) = _
      rw [Finsupp.lsum_single]; rfl
  have hΨ_single : ∀ (m : ℕ) (x : H), Ψ (Finsupp.single m x) = (B₀ ^ m) (j₀ (T x)) :=
    fun m x ↦ by
      change (Finsupp.lsum ℂ fun k : ℕ ↦
        (((B₀ ^ k).comp j₀.toContinuousLinearMap).comp T).toLinearMap) (Finsupp.single m x) = _
      rw [Finsupp.lsum_single]; rfl
  have hinner_ΦΨ : ∀ f g : ℕ →₀ H, ⟪Φ f, Φ g⟫_ℂ = ⟪Ψ f, Ψ g⟫_ℂ := fun f g ↦ by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add, map_add, inner_add_left, inner_add_left, ih₁, ih₂]
    | single m x =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        rw [map_add, map_add, inner_add_right, inner_add_right, ih₁, ih₂]
      | single k y =>
        rw [hΦ_single, hΦ_single, hΨ_single, hΨ_single]
        exact hinner_gen m k x y
  have hnorm_ΦΨ : ∀ f : ℕ →₀ H, ‖Ψ f‖ = ‖Φ f‖ := fun f ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner_ΦΨ]
  let D₀ : Submodule ℂ K₁ := LinearMap.range Φ
  let M₁ : Submodule ℂ K₁ := D₀.topologicalClosure
  have hM₁_closed : IsClosed (M₁ : Set K₁) := D₀.isClosed_topologicalClosure
  have : CompleteSpace M₁ := hM₁_closed.completeSpace_coe
  have hB₀_D₀ : ∀ v ∈ D₀, B₀ v ∈ D₀ := by
    rintro _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add, map_add]
      exact D₀.add_mem ih₁ ih₂
    | single m x =>
      rw [hΦ_single]
      refine ⟨Finsupp.single (m + 1) x, ?_⟩
      rw [hΦ_single, pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp B₀ A₀,
        hAB₀_comm.symm.eq, mul_apply_eq_comp]
  have hB₀_M₁ : ∀ v ∈ M₁, B₀ v ∈ M₁ := fun v hv ↦ by
    change v ∈ (M₁ : Set K₁) at hv
    change B₀ v ∈ (M₁ : Set K₁)
    rw [show (M₁ : Set K₁) = closure (D₀ : Set K₁) from D₀.topologicalClosure_coe] at hv ⊢
    exact closure_mono (fun _ h ↦ by obtain ⟨w, hw, rfl⟩ := h; exact hB₀_D₀ w hw)
      (image_closure_subset_closure_image B₀.continuous ⟨v, hv, rfl⟩)
  have hB₀_pow_M₁ : ∀ (k : ℕ), ∀ v ∈ M₁, (B₀ ^ k) v ∈ M₁ := fun k ↦ by
    induction k with
    | zero => intro v hv; simpa using hv
    | succ k ih => intro v hv; rw [pow_succ', mul_apply_eq_comp]; exact hB₀_M₁ _ (ih v hv)
  have hpoly_M₁ : ∀ (p : ℝ[X]), ∀ v ∈ M₁, polyCLM B₀ p v ∈ M₁ := fun p v hv ↦ by
    dsimp only [polyCLM]
    rw [sum_apply]
    exact M₁.sum_mem fun k _ ↦ by
      rw [smul_apply]
      exact M₁.smul_mem _ (hB₀_pow_M₁ k v hv)
  have hA₀_M₁ : ∀ v ∈ M₁, A₀ v ∈ M₁ := fun v hv ↦ by
    rw [← SetLike.mem_coe, ← hM₁_closed.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    let ε : ℝ := δ / (2 * (‖v‖ + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨p, hp⟩ := exists_polyCLM_norm_sub_le hPsupp hε
    refine ⟨polyCLM B₀ p v, hpoly_M₁ p v hv, ?_⟩
    rw [dist_comm, dist_eq_norm, ← sub_apply]
    have hpos : 0 < ‖v‖ + 1 := by positivity
    calc ‖(polyCLM B₀ p - A₀) v‖
        ≤ ‖polyCLM B₀ p - A₀‖ * ‖v‖ := (polyCLM B₀ p - A₀).le_opNorm v
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg v)
      _ ≤ ε * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = δ / 2 := by dsimp only [ε]; field_simp [hpos.ne']
      _ < δ := half_lt_self hδ
  have hjT_mem : ∀ x : H, j₀ (T x) ∈ M₁ := fun x ↦ by
    have hP0 : P.proj {0} (measurableSet_singleton 0) (j₀ (T x)) = 0 := by
      have hsq := P.norm_sq_proj_apply {0} (measurableSet_singleton 0) (j₀ (T x))
      have hdiag : P.diag (j₀ (T x)) = G₀.diag (T x) := by
        rw [hG₀, SemispectralMeasure.conj_diag, ProjValMeasure.toSemispectralMeasure_diag]
        rfl
      rw [hdiag, diag_apply_T_singleton_zero hsuppR hsupp hmom x, ENNReal.toReal_zero] at hsq
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
    rw [← SetLike.mem_coe, ← hM₁_closed.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨p, hp⟩ := exists_polyCLM_mul_sqrt_near_of_proj_zero hPsupp hP0 hδ
    have hmem_D₀ : A₀ (polyCLM B₀ p (j₀ (T x))) ∈ M₁ := by
      dsimp only [polyCLM]
      rw [sum_apply, map_sum]
      refine M₁.sum_mem fun k _ ↦ ?_
      rw [smul_apply, map_smul]
      exact M₁.smul_mem _
        (Submodule.le_topologicalClosure D₀ ⟨Finsupp.single k (T x), hΦ_single k (T x)⟩)
    refine ⟨A₀ (polyCLM B₀ p (j₀ (T x))), hmem_D₀, ?_⟩
    rwa [dist_comm, dist_eq_norm]
  have hΨ_mem : ∀ f : ℕ →₀ H, Ψ f ∈ M₁ := fun f ↦ by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact M₁.add_mem ih₁ ih₂
    | single m x => rw [hΨ_single]; exact hB₀_pow_M₁ m _ (hjT_mem x)
  let e_map : (ℕ →₀ H) →ₗ[ℂ] M₁ := Φ.codRestrict M₁ fun f ↦
    Submodule.le_topologicalClosure D₀ ⟨f, rfl⟩
  let ψ_map : (ℕ →₀ H) →ₗ[ℂ] M₁ := Ψ.codRestrict M₁ hΨ_mem
  have he_dense : DenseRange e_map := by
    intro ⟨y, hy⟩
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    change y ∈ (M₁ : Set K₁) at hy
    rw [show (M₁ : Set K₁) = closure (D₀ : Set K₁) from D₀.topologicalClosure_coe,
      Metric.mem_closure_iff] at hy
    obtain ⟨z, ⟨f, rfl⟩, hdist⟩ := hy ε hε
    exact ⟨f, hdist⟩
  have hnorm_map : ∀ f : ℕ →₀ H, ‖ψ_map f‖ = ‖e_map f‖ := fun f ↦ hnorm_ΦΨ f
  let W_li : M₁ →ₗᵢ[ℂ] M₁ := ψ_map.extendOfIsometry he_dense hnorm_map
  let W : M₁ →L[ℂ] M₁ := W_li.toContinuousLinearMap
  have hW_eq : ∀ f : ℕ →₀ H, W (e_map f) = ψ_map f := fun f ↦
    LinearMap.extendOfIsometry_eq ψ_map he_dense hnorm_map f
  let B₁ : M₁ →L[ℂ] M₁ := B₀.restrict hB₀_M₁
  let A₁ : M₁ →L[ℂ] M₁ := A₀.restrict hA₀_M₁
  have hWB₁_comm : Commute W B₁ := by
    rw [Commute, SemiconjBy]
    ext v
    have hcl : (W * B₁ : M₁ →L[ℂ] M₁) = B₁ * W := by
      apply DFunLike.coe_injective
      refine DenseRange.equalizer he_dense (W * B₁).continuous (B₁ * W).continuous ?_
      funext f
      change W (B₁ (e_map f)) = B₁ (W (e_map f))
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
      | single m x =>
        have he1 : B₁ (e_map (Finsupp.single m x)) = e_map (Finsupp.single (m + 1) x) := by
          apply Subtype.ext
          change B₀ (Φ (Finsupp.single m x)) = Φ (Finsupp.single (m + 1) x)
          rw [hΦ_single, hΦ_single, pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp B₀ A₀,
            hAB₀_comm.symm.eq, mul_apply_eq_comp]
        have hψ1 : B₁ (ψ_map (Finsupp.single m x)) = ψ_map (Finsupp.single (m + 1) x) := by
          apply Subtype.ext
          change B₀ (Ψ (Finsupp.single m x)) = Ψ (Finsupp.single (m + 1) x)
          rw [hΨ_single, hΨ_single, pow_succ', mul_apply_eq_comp]
        rw [he1, hW_eq, hW_eq, hψ1]
    exact congrArg Subtype.val (DFunLike.congr_fun hcl v)
  have hWA₁_comm : Commute W A₁ := by
    rw [Commute, SemiconjBy]
    ext v
    refine congrArg Subtype.val (sub_eq_zero.mp (norm_eq_zero.mp ?_))
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    let C : ℝ := (‖W‖ + 1) * (‖v‖ + ‖W v‖ + 1)
    have hC : 0 < C := by positivity
    obtain ⟨p, hp⟩ := exists_polyCLM_norm_sub_le hPsupp (show 0 < δ / C by positivity)
    have hWBp : W (polyCLM B₁ p v) = polyCLM B₁ p (W v) := by
      dsimp only [polyCLM]
      rw [sum_apply, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply, map_smul, smul_apply]
      congr 1
      exact DFunLike.congr_fun (hWB₁_comm.pow_right k).eq v
    have hcoe_pow : ∀ (k : ℕ) (u : M₁), ((B₁ ^ k) u : K₁) = (B₀ ^ k) (u : K₁) := fun k u ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change B₀ ↑((B₁ ^ k) u) = B₀ ((B₀ ^ k) ↑u)
        rw [ih]
    have hcoe_poly : ∀ u : M₁, ((polyCLM B₁ p u : M₁) : K₁) = polyCLM B₀ p (u : K₁) := fun u ↦ by
      dsimp only [polyCLM]
      rw [sum_apply, sum_apply]
      change M₁.subtypeL (∑ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k : ℂ) • B₁ ^ k) u) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((p.coeff k : ℂ) • ((B₁ ^ k) u : K₁)) = (p.coeff k : ℂ) • (B₀ ^ k) (u : K₁)
      rw [hcoe_pow k u]
    have hdiff_u : ∀ u : M₁, ‖polyCLM B₁ p u - A₁ u‖ ≤ (δ / C) * ‖u‖ := fun u ↦ by
      have hnorm_sub : ‖polyCLM B₁ p u - A₁ u‖ = ‖(polyCLM B₀ p - A₀) (u : K₁)‖ := by
        change ‖((polyCLM B₁ p u : M₁) : K₁) - A₀ (u : K₁)‖ = _
        rw [hcoe_poly, sub_apply]
      rw [hnorm_sub]
      exact ((polyCLM B₀ p - A₀).le_opNorm (u : K₁)).trans
        (mul_le_mul_of_nonneg_right hp (norm_nonneg u))
    have hsplit : (W * A₁) v - (A₁ * W) v =
        W (A₁ v - polyCLM B₁ p v) + (polyCLM B₁ p (W v) - A₁ (W v)) := by
      change W (A₁ v) - A₁ (W v) = _
      rw [map_sub, hWBp]
      abel
    have hW_bnd : ‖W (A₁ v - polyCLM B₁ p v)‖ ≤ ‖W‖ * ‖polyCLM B₁ p v - A₁ v‖ := by
      rw [norm_sub_rev (polyCLM B₁ p v) (A₁ v)]
      exact W.le_opNorm _
    calc ‖(W * A₁) v - (A₁ * W) v‖
        ≤ ‖W (A₁ v - polyCLM B₁ p v)‖ + ‖polyCLM B₁ p (W v) - A₁ (W v)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖W‖ * ‖polyCLM B₁ p v - A₁ v‖ + ‖polyCLM B₁ p (W v) - A₁ (W v)‖ :=
          add_le_add hW_bnd le_rfl
      _ ≤ ‖W‖ * ((δ / C) * ‖v‖) + (δ / C) * ‖W v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hdiff_u v) (norm_nonneg W)) (hdiff_u (W v))
      _ = (δ / C) * (‖W‖ * ‖v‖ + ‖W v‖) := by ring
      _ ≤ (δ / C) * C := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp only [C]
          nlinarith [norm_nonneg W, norm_nonneg v, norm_nonneg (W v)]
      _ = δ := div_mul_cancel₀ δ hC.ne'
  let ι₁ : M₁ →L[ℂ] K₁ := M₁.subtypeL
  let π₁ : K₁ →L[ℂ] M₁ := M₁.orthogonalProjectionOnto
  let Q₁ : K₁ →L[ℂ] K₁ := M₁.starProjection
  let V_ext : K₁ →L[ℂ] K₁ := (ι₁ ∘L W ∘L π₁) + (1 - Q₁)
  have hV_iso : Isometry V_ext := by
    refine AddMonoidHomClass.isometry_of_norm V_ext fun z ↦ ?_
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let u₁ : K₁ := ι₁ (W (π₁ z))
    let u₂ : K₁ := z - Q₁ z
    have hV_z : V_ext z = u₁ + u₂ := by
      dsimp only [V_ext, u₁, u₂]
      simp [sub_apply]
    have hu₁_mem : u₁ ∈ M₁ := (W (π₁ z)).2
    have hu₂_orth : u₂ ∈ M₁ᗮ := M₁.sub_starProjection_mem_orthogonal z
    have horth2 : ⟪u₂, u₁⟫_ℂ = 0 := (M₁.mem_orthogonal' u₂).mp hu₂_orth u₁ hu₁_mem
    have horth1 : ⟪u₁, u₂⟫_ℂ = 0 := by rw [← inner_conj_symm, horth2, map_zero]
    have hQ_orth2 : ⟪u₂, Q₁ z⟫_ℂ = 0 :=
      (M₁.mem_orthogonal' u₂).mp hu₂_orth (Q₁ z) (M₁.starProjection_apply_mem z)
    have hQ_orth1 : ⟪Q₁ z, u₂⟫_ℂ = 0 := by rw [← inner_conj_symm, hQ_orth2, map_zero]
    have hu₁_norm : ‖u₁‖ = ‖Q₁ z‖ := by
      change ‖W_li (π₁ z)‖ = ‖Q₁ z‖
      rw [W_li.norm_map]
      rfl
    have hz_decomp : z = Q₁ z + u₂ := by dsimp only [u₂]; abel
    rw [hV_z, norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
      horth1, horth2, add_zero, zero_add, map_add, ← norm_sq_eq_re_inner (𝕜 := ℂ),
      ← norm_sq_eq_re_inner (𝕜 := ℂ), hu₁_norm]
    conv_rhs => rw [hz_decomp, norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right,
      inner_add_right, hQ_orth1, hQ_orth2, add_zero, zero_add, map_add,
      ← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hQA₀_comm : ∀ z : K₁, Q₁ (A₀ z) = A₀ (Q₁ z) :=
    hA₀_sa.isSymmetric.starProjection_apply_comm hA₀_M₁
  have hπA₀ : ∀ z : K₁, π₁ (A₀ z) = A₁ (π₁ z) := fun z ↦
    Subtype.ext (hQA₀_comm z)
  have hVA₀_comm : Commute V_ext A₀ := by
    rw [Commute, SemiconjBy]
    ext z
    have hW_step : W (A₁ (π₁ z)) = A₁ (W (π₁ z)) := DFunLike.congr_fun hWA₁_comm.eq (π₁ z)
    change ι₁ (W (π₁ (A₀ z))) + (A₀ z - Q₁ (A₀ z)) =
      A₀ (ι₁ (W (π₁ z)) + (z - Q₁ z))
    rw [hπA₀ z, hW_step, hQA₀_comm z, map_add, map_sub]
    rfl
  have hVA₀_j₀ : ∀ x : H, V_ext (A₀ (j₀ x)) = j₀ (T x) := fun x ↦ by
    have hmem : A₀ (j₀ x) ∈ M₁ :=
      Submodule.le_topologicalClosure D₀ ⟨Finsupp.single 0 x, by simp [hΦ_single]⟩
    have hQ_eq : Q₁ (A₀ (j₀ x)) = A₀ (j₀ x) :=
      M₁.eq_starProjection_of_mem_orthogonal' hmem M₁ᗮ.zero_mem (add_zero _).symm
    have hπ_eq : π₁ (A₀ (j₀ x)) = e_map (Finsupp.single 0 x) := by
      apply Subtype.ext
      change Q₁ (A₀ (j₀ x)) = Φ (Finsupp.single 0 x)
      rw [hQ_eq, hΦ_single, pow_zero, one_apply_eq_self]
    change ι₁ (W (π₁ (A₀ (j₀ x)))) + (A₀ (j₀ x) - Q₁ (A₀ (j₀ x))) = j₀ (T x)
    rw [hQ_eq, sub_self, add_zero, hπ_eq, hW_eq]
    change Ψ (Finsupp.single 0 x) = j₀ (T x)
    rw [hΨ_single, pow_zero, one_apply_eq_self]
  obtain ⟨K₂, _, _, _, j₁, U, A_ext, hU, hA_ext_sa, hUA_comm, hUj₁, hAj₁⟩ :=
    unitary_comm_extension_of_isometry_comm_selfAdjoint hV_iso hA₀_sa hVA₀_comm
  let N : K₂ →L[ℂ] K₂ := U * A_ext
  have hN_norm : IsStarNormal N := by
    refine ⟨?_⟩
    rw [Commute, SemiconjBy]
    have hstarN : star N = A_ext * star U := by
      change star (U * A_ext) = A_ext * star U
      rw [star_mul, hA_ext_sa.star_eq]
    rw [hstarN]
    calc (A_ext * star U) * (U * A_ext)
        = A_ext * ((star U * U) * A_ext) := by simp only [mul_assoc]
      _ = A_ext * A_ext := by rw [(Unitary.mem_iff.mp hU).1, one_mul]
      _ = A_ext * (A_ext * (U * star U)) := by rw [(Unitary.mem_iff.mp hU).2, mul_one]
      _ = (U * A_ext) * (A_ext * star U) := by
          calc A_ext * (A_ext * (U * star U))
              = A_ext * ((A_ext * U) * star U) := by rw [mul_assoc]
            _ = A_ext * ((U * A_ext) * star U) := by rw [hUA_comm.symm.eq]
            _ = (A_ext * U) * (A_ext * star U) := by simp only [mul_assoc]
            _ = (U * A_ext) * (A_ext * star U) := by rw [hUA_comm.symm.eq]
  let j : H →ₗᵢ[ℂ] K₂ := j₁.comp j₀
  have hinter : N.comp j.toContinuousLinearMap = j.toContinuousLinearMap.comp T := by
    ext x
    change U (A_ext (j₁ (j₀ x))) = j₁ (j₀ (T x))
    have h1 := DFunLike.congr_fun hAj₁ (j₀ x)
    change A_ext (j₁ (j₀ x)) = j₁ (A₀ (j₀ x)) at h1
    have h2 := DFunLike.congr_fun hUj₁ (A₀ (j₀ x))
    change U (j₁ (A₀ (j₀ x))) = j₁ (V_ext (A₀ (j₀ x))) at h2
    rw [h1, h2, hVA₀_j₀ x]
  exact ContinuousLinearMap.IsSubnormal.of_isNormalExtension
    ⟨hN_norm, fun x ↦ DFunLike.congr_fun hinter x⟩

/-- **Embry's subnormality criterion (existential form)**: if there exists a normalized compactly
supported semispectral measure `G₀` on `ℝ≥0` satisfying
`(T†)^n T^n = ∫ x^n dG₀(x)` for every `n : ℕ`, then `T` is subnormal. -/
theorem isSubnormal_of_exists_semispectralMeasure_nnreal {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (h : ∃ G₀ : SemispectralMeasure ℝ≥0 H, G₀.IsNormalized ∧ G₀.HasCompactSupport ∧
      ∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n)) :
    T.IsSubnormal := by
  obtain ⟨G₀, hnorm, hsupp, hmom⟩ := h
  exact isSubnormal_of_semispectralMeasure_nnreal G₀ hnorm hsupp hmom

/-- **Embry's subnormality characterization**: a bounded operator `T : H →L[ℂ] H` is subnormal if
and only if there exists a normalized compactly supported semispectral measure `G₀` on `ℝ≥0` such
that `(T†)^n T^n = ∫ x^n dG₀(x)` for all `n : ℕ`. -/
theorem isSubnormal_iff_exists_semispectralMeasure_nnreal {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    T.IsSubnormal ↔ ∃ G₀ : SemispectralMeasure ℝ≥0 H, G₀.IsNormalized ∧ G₀.HasCompactSupport ∧
      ∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
  refine ⟨fun hT ↦ ?_, isSubnormal_of_exists_semispectralMeasure_nnreal⟩
  let φ : ℂ → ℝ≥0 := fun z ↦ ⟨‖z‖ ^ 2, sq_nonneg ‖z‖⟩
  have hφ_cont : Continuous φ := (continuous_norm.pow 2).subtype_mk fun z ↦ sq_nonneg ‖z‖
  refine ⟨hT.bundledSemispectralMeasure.map φ hφ_cont.measurable, ?_, ?_, fun n ↦ ?_⟩
  · rw [SemispectralMeasure.isNormalized_iff, SemispectralMeasure.map_op,
      hT.bundledSemispectralMeasure.op_congr Set.preimage_univ _ MeasurableSet.univ]
    exact (SemispectralMeasure.isNormalized_iff _).mp hT.isNormalized_bundledSemispectralMeasure
  · exact hT.hasCompactSupport_bundledSemispectralMeasure.map hφ_cont hφ_cont.measurable
  · exact hT.adjoint_pow_mul_pow_eq_integral_norm_sq n

end EmbrySubnormality

/-! ### Section 2: Operator-Valued Stieltjes Moment Construction and Uniqueness -/

section StieltjesOperatorMeasure

/-- **Moment uniqueness of the radial semispectral measure on `ℝ≥0`**: any two compactly supported
semispectral measures `G₁, G₂` on `ℝ≥0` representing `(T†)^n T^n = ∫ x^n dG_i(x)` for all `n : ℕ`
coincide. -/
theorem semispectralMeasure_nnreal_eq_of_forall_adjoint_pow_mul_pow_eq {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    {G₁ G₂ : SemispectralMeasure ℝ≥0 H} (h₁ : G₁.HasCompactSupport) (h₂ : G₂.HasCompactSupport)
    (hm₁ : ∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₁ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n))
    (hm₂ : ∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₂ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n)) :
    G₁ = G₂ := by
  refine SemispectralMeasure.ext_of_diag fun ξ ↦ ?_
  obtain ⟨K₁, hK₁c, hK₁s⟩ := (SemispectralMeasure.hasCompactSupport_iff G₁).mp h₁
  obtain ⟨K₂, hK₂c, hK₂s⟩ := (SemispectralMeasure.hasCompactSupport_iff G₂).mp h₂
  let K : Set ℝ≥0 := K₁ ∪ K₂
  have hKc : IsCompact K := hK₁c.union hK₂c
  have hμ₁ : G₁.diag ξ Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left)
      ((G₁.isSupportedIn_iff K₁).mp hK₁s ξ)
  have hμ₂ : G₂.diag ξ Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right)
      ((G₂.isSupportedIn_iff K₂).mp hK₂s ξ)
  refine MeasureTheory.Measure.ext_of_forall_integral_pow_eq_of_support_nnreal
    hKc hμ₁ hμ₂ fun n ↦ ?_
  rw [integral_diag_pow_eq_norm_pow_sq h₁ hm₁ n ξ, integral_diag_pow_eq_norm_pow_sq h₂ hm₂ n ξ]

private def quadPolarReal {H : Type u} [AddCommGroup H] (q : H → ℝ) (u v : H) : ℝ :=
  (q (u + v) - q (u - v)) / 4

private lemma quadPolarReal_properties {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : H → ℝ} (hq_nn : ∀ x, 0 ≤ q x) (hq_le : ∀ x, q x ≤ ‖x‖ ^ 2)
    (hq_para : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (hq_smul : ∀ (c : ℂ) (x : H), q (c • x) = ‖c‖ ^ 2 * q x) :
    (∀ u, quadPolarReal q u u = q u) ∧
    (∀ u v, quadPolarReal q u v = quadPolarReal q v u) ∧
    (∀ u₁ u₂ v, quadPolarReal q (u₁ + u₂) v = quadPolarReal q u₁ v + quadPolarReal q u₂ v) ∧
    (∀ (r : ℝ) (u v : H), quadPolarReal q (r • u) v = r * quadPolarReal q u v) ∧
    (∀ u v, quadPolarReal q (Complex.I • u) v = -quadPolarReal q u (Complex.I • v)) ∧
    (∀ u, quadPolarReal q u (Complex.I • u) = 0) ∧
    (∀ u v, |quadPolarReal q u v| ≤ ‖u‖ * ‖v‖) := by
  let s := quadPolarReal q
  have hq0 : q 0 = 0 := by
    have h := hq_smul 0 0
    simpa only [zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] using h
  have hq_neg : ∀ x, q (-x) = q x := fun x ↦ by
    have h := hq_smul (-1) x
    simpa using h
  have hq_I : ∀ x, q (Complex.I • x) = q x := fun x ↦ by
    have h := hq_smul Complex.I x
    simpa using h
  have hs_self : ∀ u, s u u = q u := fun u ↦ by
    dsimp only [s, quadPolarReal]
    have h2 : u + u = (2 : ℂ) • u := (two_smul ℂ u).symm
    have h2q := hq_smul 2 u
    norm_num at h2q
    rw [sub_self, hq0, h2, h2q]
    ring
  have hs_symm : ∀ u v, s u v = s v u := fun u v ↦ by
    dsimp only [s, quadPolarReal]
    rw [add_comm u v, ← neg_sub v u, hq_neg]
  have hs_zero_left : ∀ v, s 0 v = 0 := fun v ↦ by
    dsimp only [s, quadPolarReal]
    rw [zero_add, zero_sub, hq_neg, sub_self, zero_div]
  have hs_mid : ∀ u₁ u₂ v, s (u₁ + u₂) v + s (u₁ - u₂) v = 2 * s u₁ v := fun u₁ u₂ v ↦ by
    dsimp only [s, quadPolarReal]
    have hp1 := hq_para (u₁ + v) u₂
    have hp2 := hq_para (u₁ - v) u₂
    have ha1 : u₁ + v + u₂ = u₁ + u₂ + v := by abel
    have ha2 : u₁ + v - u₂ = u₁ - u₂ + v := by abel
    have hb1 : u₁ - v + u₂ = u₁ + u₂ - v := by abel
    have hb2 : u₁ - v - u₂ = u₁ - u₂ - v := by abel
    rw [ha1, ha2] at hp1
    rw [hb1, hb2] at hp2
    linarith
  have hs_neg_left : ∀ u v, s (-u) v = -s u v := fun u v ↦ by
    have hm := hs_mid 0 u v
    rw [zero_add, zero_sub, hs_zero_left, mul_zero] at hm
    linarith
  have hs_add_left : ∀ x y v, s (x + y) v = s x v + s y v := fun x y v ↦ by
    have h1 := hs_mid x y v
    have h2 := hs_mid y x v
    have hsub : y - x = -(x - y) := by abel
    rw [add_comm y x, hsub, hs_neg_left] at h2
    linarith
  have hs_quad_bnd : ∀ u v, |s u v| ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := fun u v ↦ by
    have hp := hq_para u v
    have h1 := hq_nn (u + v)
    have h2 := hq_nn (u - v)
    have h3 := hq_le u
    have h4 := hq_le v
    dsimp only [s, quadPolarReal]
    rw [abs_le]
    constructor <;> linarith
  have hs_nsmul : ∀ (n : ℕ) (u v : H), s (n • u) v = (n : ℝ) * s u v := fun n u v ↦ by
    induction n with
    | zero => simp [hs_zero_left]
    | succ n ih =>
      rw [succ_nsmul, hs_add_left, ih]
      push_cast
      ring
  have hs_cont_left : ∀ v : H, Continuous (fun u : H ↦ s u v) := fun v ↦ by
    let f : H →+ ℝ :=
      { toFun := fun u ↦ s u v
        map_zero' := hs_zero_left v
        map_add' := fun x y ↦ hs_add_left x y v }
    change Continuous f
    refine continuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ ^ 2 / ε)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hv_small : ‖v‖ ^ 2 / (2 * ((n : ℝ) + 1)) < ε / 2 := by
      have hlt : ‖v‖ ^ 2 < ((n : ℝ) + 1) * ε := by
        have hlt1 : ‖v‖ ^ 2 / ε < (n : ℝ) + 1 := hn.trans (by linarith)
        rwa [div_lt_iff₀ hε] at hlt1
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    let δ : ℝ := Real.sqrt (ε / ((n : ℝ) + 1))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    rw [dist_zero_right] at hu
    rw [Real.dist_eq, sub_zero]
    have hbnd := hs_quad_bnd ((n + 1) • u) v
    have hnorm_n : ‖(n + 1) • u‖ = ((n : ℝ) + 1) * ‖u‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ (n + 1) u, norm_smul, Real.norm_eq_abs, Nat.cast_add,
        Nat.cast_one, abs_of_pos hn_pos]
    rw [hs_nsmul (n + 1) u v, abs_mul, Nat.cast_add, Nat.cast_one,
      abs_of_pos hn_pos, hnorm_n] at hbnd
    have hdiv : |f u| ≤ (((n : ℝ) + 1) * ‖u‖ ^ 2 + ‖v‖ ^ 2 / ((n : ℝ) + 1)) / 2 := by
      have hmul : ((n : ℝ) + 1) * |f u| ≤
          (((n : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
        simpa [f, mul_pow] using hbnd
      rw [le_div_iff₀ (by positivity)]
      have hmul' : 2 * (((n : ℝ) + 1) * |f u|) ≤ ((n : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        linarith
      have hrew : ((n : ℝ) + 1) * (((n : ℝ) + 1) * ‖u‖ ^ 2 + ‖v‖ ^ 2 / ((n : ℝ) + 1)) =
          ((n : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        field_simp [hn_pos.ne']
      exact le_of_mul_le_mul_left (by linarith) hn_pos
    have hu_sq : ‖u‖ ^ 2 < δ ^ 2 := (sq_lt_sq₀ (norm_nonneg u) hδ.le).mpr hu
    have hu_small : ((n : ℝ) + 1) * ‖u‖ ^ 2 / 2 < ε / 2 := by
      have hδ2 : δ ^ 2 = ε / ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
      have h1 : ((n : ℝ) + 1) * ‖u‖ ^ 2 < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left (hu_sq.trans_eq hδ2) hn_pos
      rw [mul_div_cancel₀ _ hn_pos.ne'] at h1
      linarith
    have hdiv_split : (((n : ℝ) + 1) * ‖u‖ ^ 2 + ‖v‖ ^ 2 / ((n : ℝ) + 1)) / 2 =
        ((n : ℝ) + 1) * ‖u‖ ^ 2 / 2 + ‖v‖ ^ 2 / (2 * ((n : ℝ) + 1)) := by
      field_simp [hn_pos.ne']
    linarith
  have hs_rsmul : ∀ (r : ℝ) (u v : H), s (r • u) v = r * s u v := fun r u v ↦ by
    let f : H →+ ℝ :=
      { toFun := fun w ↦ s w v
        map_zero' := hs_zero_left v
        map_add' := fun x y ↦ hs_add_left x y v }
    simpa [f] using map_real_smul f (hs_cont_left v) r u
  have hs_II : ∀ u v, s (Complex.I • u) (Complex.I • v) = s u v := fun u v ↦ by
    dsimp only [s, quadPolarReal]
    rw [← smul_add, ← smul_sub, hq_I, hq_I]
  have hs_I_skew : ∀ u v, s (Complex.I • u) v = -s u (Complex.I • v) := fun u v ↦ by
    have h := hs_II (Complex.I • u) v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, hs_neg_left] at h
    linarith
  have hs_I_self : ∀ u, s u (Complex.I • u) = 0 := fun u ↦ by
    have h1 := hs_I_skew u u
    rw [hs_symm (Complex.I • u) u] at h1
    linarith
  have hs_norm : ∀ u v, |s u v| ≤ ‖u‖ * ‖v‖ := fun u v ↦ by
    by_cases hu : u = 0
    · subst hu; simp [hs_zero_left]
    by_cases hv : v = 0
    · subst hv; rw [hs_symm, hs_zero_left, abs_zero, norm_zero, mul_zero]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u' : H := ‖u‖⁻¹ • u
    let v' : H := ‖v‖⁻¹ • v
    have hu'_norm : ‖u'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv'_norm : ‖v'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hb := hs_quad_bnd u' v'
    rw [hu'_norm, hv'_norm] at hb
    norm_num at hb
    have hscale : s u' v' = ‖u‖⁻¹ * (‖v‖⁻¹ * s u v) := by
      dsimp only [u', v']
      rw [hs_rsmul, hs_symm u v', hs_rsmul, hs_symm v u]
    rw [hscale, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
      abs_of_pos (inv_pos.mpr hv_pos), ← mul_assoc] at hb
    have hprod_pos : 0 < ‖u‖ * ‖v‖ := mul_pos hu_pos hv_pos
    have hb' := mul_le_mul_of_nonneg_left hb hprod_pos.le
    have hinv : (‖u‖ * ‖v‖) * (‖u‖⁻¹ * ‖v‖⁻¹ * |s u v|) = |s u v| := by
      field_simp [hu_pos.ne', hv_pos.ne']
    simpa [hinv] using hb'
  exact ⟨hs_self, hs_symm, hs_add_left, hs_rsmul, hs_I_skew, hs_I_self, hs_norm⟩

private def clmOfBoundedQuad {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : H → ℝ) (hq_nn : ∀ x, 0 ≤ q x) (hq_le : ∀ x, q x ≤ ‖x‖ ^ 2)
    (hq_para : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (hq_smul : ∀ (c : ℂ) (x : H), q (c • x) = ‖c‖ ^ 2 * q x) : H →L[ℂ] H :=
  have hs := quadPolarReal_properties hq_nn hq_le hq_para hq_smul
  have hs_symm := hs.2.1
  have hs_add_l := hs.2.2.1
  have hs_rsmul_l := hs.2.2.2.1
  have hs_I_skew := hs.2.2.2.2.1
  have hs_norm := hs.2.2.2.2.2.2
  have hs_add_r : ∀ u v₁ v₂, quadPolarReal q u (v₁ + v₂) =
      quadPolarReal q u v₁ + quadPolarReal q u v₂ := fun u v₁ v₂ ↦ by
    rw [hs_symm, hs_add_l, hs_symm v₁ u, hs_symm v₂ u]
  have hs_rsmul_r : ∀ (r : ℝ) (u v : H), quadPolarReal q u (r • v) = r * quadPolarReal q u v :=
    fun r u v ↦ by rw [hs_symm, hs_rsmul_l, hs_symm v u]
  have hc_decomp : ∀ (c : ℂ) (w : H), c • w = c.re • w + c.im • (Complex.I • w) := fun c w ↦ by
    calc c • w = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • w := by rw [Complex.re_add_im]
      _ = (c.re : ℂ) • w + ((c.im : ℂ) * Complex.I) • w := add_smul _ _ w
      _ = c.re • w + c.im • (Complex.I • w) := by
          rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
  let b : H → H → ℂ := fun ψ ξ ↦
    (quadPolarReal q ξ ψ : ℂ) + Complex.I * (quadPolarReal q ξ (Complex.I • ψ) : ℂ)
  have hb_add_l : ∀ ψ₁ ψ₂ ξ, b (ψ₁ + ψ₂) ξ = b ψ₁ ξ + b ψ₂ ξ := fun ψ₁ ψ₂ ξ ↦ by
    dsimp only [b]
    rw [smul_add, hs_add_r, hs_add_r]
    push_cast
    ring
  have hb_add_r : ∀ ψ ξ₁ ξ₂, b ψ (ξ₁ + ξ₂) = b ψ ξ₁ + b ψ ξ₂ := fun ψ ξ₁ ξ₂ ↦ by
    dsimp only [b]
    rw [hs_add_l, hs_add_l]
    push_cast
    ring
  have hb_smul_l : ∀ (c : ℂ) (ψ ξ : H), b (c • ψ) ξ = starRingEnd ℂ c * b ψ ξ := fun c ψ ξ ↦ by
    dsimp only [b]
    have hI2 : Complex.I • (c • ψ) =
        (-c.im) • ψ + c.re • (Complex.I • ψ) := by
      rw [hc_decomp c ψ, smul_add, smul_comm Complex.I c.re ψ, smul_comm Complex.I c.im,
        smul_smul Complex.I Complex.I ψ, Complex.I_mul_I, neg_one_smul, smul_neg, ← neg_smul]
      abel
    rw [hI2, hc_decomp c ψ, hs_add_r, hs_rsmul_r, hs_rsmul_r, hs_add_r, hs_rsmul_r, hs_rsmul_r]
    apply Complex.ext <;> simp; ring
  have hb_smul_r : ∀ (c : ℂ) (ψ ξ : H), b ψ (c • ξ) = c * b ψ ξ := fun c ψ ξ ↦ by
    dsimp only [b]
    have hs1 : quadPolarReal q (Complex.I • ξ) ψ = -quadPolarReal q ξ (Complex.I • ψ) :=
      hs_I_skew ξ ψ
    have hs2 : quadPolarReal q (Complex.I • ξ) (Complex.I • ψ) = quadPolarReal q ξ ψ := by
      rw [hs_I_skew, smul_smul, Complex.I_mul_I, neg_one_smul, ← neg_one_smul ℝ ψ, hs_rsmul_r]
      ring
    rw [hc_decomp c ξ, hs_add_l, hs_rsmul_l, hs_rsmul_l, hs_add_l, hs_rsmul_l, hs_rsmul_l,
      hs1, hs2]
    apply Complex.ext <;> simp; ring
  have hb_norm : ∀ ψ ξ, ‖b ψ ξ‖ ≤ 2 * ‖ψ‖ * ‖ξ‖ := fun ψ ξ ↦ by
    dsimp only [b]
    have h1 : ‖(quadPolarReal q ξ ψ : ℂ)‖ ≤ ‖ξ‖ * ‖ψ‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hs_norm ξ ψ
    have h2 : ‖Complex.I * (quadPolarReal q ξ (Complex.I • ψ) : ℂ)‖ ≤ ‖ξ‖ * ‖ψ‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h := hs_norm ξ (Complex.I • ψ)
      rwa [norm_smul, Complex.norm_I, one_mul] at h
    calc ‖(quadPolarReal q ξ ψ : ℂ) + Complex.I * (quadPolarReal q ξ (Complex.I • ψ) : ℂ)‖
        ≤ ‖(quadPolarReal q ξ ψ : ℂ)‖ +
            ‖Complex.I * (quadPolarReal q ξ (Complex.I • ψ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖ξ‖ * ‖ψ‖ + ‖ξ‖ * ‖ψ‖ := add_le_add h1 h2
      _ = 2 * ‖ψ‖ * ‖ξ‖ := by ring
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ :=
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) b hb_add_l hb_smul_l hb_add_r
      (fun c ψ ξ ↦ by rw [hb_smul_r, RingHom.id_apply, smul_eq_mul])).mkContinuous₂ 2 hb_norm
  (InnerProductSpace.continuousLinearMapOfBilin B).adjoint

private lemma inner_clmOfBoundedQuad_self {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : H → ℝ) (hq_nn : ∀ x, 0 ≤ q x)
    (hq_le : ∀ x, q x ≤ ‖x‖ ^ 2)
    (hq_para : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (hq_smul : ∀ (c : ℂ) (x : H), q (c • x) = ‖c‖ ^ 2 * q x) (ξ : H) :
    ⟪ξ, clmOfBoundedQuad q hq_nn hq_le hq_para hq_smul ξ⟫_ℂ = (q ξ : ℂ) := by
  dsimp only [clmOfBoundedQuad]
  rw [adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]
  have hs := quadPolarReal_properties hq_nn hq_le hq_para hq_smul
  change (quadPolarReal q ξ ξ : ℂ) + Complex.I * (quadPolarReal q ξ (Complex.I • ξ) : ℂ) = (q ξ : ℂ)
  rw [hs.1 ξ, hs.2.2.2.2.2.1 ξ, Complex.ofReal_zero, mul_zero, add_zero]

/-- **Operator-valued Stieltjes moment measure construction**: if `n ↦ ‖(T ^ n) x‖ ^ 2` is positive
definite for every `x : H`, then there exists a unique normalized compactly supported semispectral
measure `G₀` on `ℝ≥0` (supported in `Set.Icc 0 ⟨‖T‖ ^ 2, sq_nonneg ‖T‖⟩`) representing all radial
moments `(T†)^n T^n = ∫ x^n dG₀(x)`. -/
theorem exists_semispectralMeasure_nnreal_of_forall_isPDSeq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hpd : ∀ x : H, MomentSequence.IsPDSeq (fun n ↦ ‖(T ^ n) x‖ ^ 2)) :
    ∃! G₀ : SemispectralMeasure ℝ≥0 H,
      G₀.IsNormalized ∧
      G₀.IsSupportedIn (Set.Icc 0 ⟨‖T‖ ^ 2, sq_nonneg ‖T‖⟩) ∧
      G₀.HasCompactSupport ∧
      ∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
  have hstieltjes : ∀ x : H, MomentSequence.IsStieltjesMomentSeq (fun n ↦ ‖(T ^ n) x‖ ^ 2) :=
    fun x ↦ by
      rw [MomentSequence.isStieltjesMomentSeq_iff_isPDSeq]
      refine ⟨hpd x, ?_⟩
      have hshift : (fun n : ℕ ↦ ‖(T ^ (n + 1)) x‖ ^ 2) = fun n : ℕ ↦ ‖(T ^ n) (T x)‖ ^ 2 := by
        ext n; rw [pow_succ T n, mul_apply_eq_comp]
      rw [hshift]
      exact hpd (T x)
  choose μ hμ_fin hμ_mom using fun x ↦ (MomentSequence.isStieltjesMomentSeq_iff _).mp (hstieltjes x)
  let R_T : ℝ≥0 := ⟨‖T‖ ^ 2, sq_nonneg ‖T‖⟩
  let S_T : Set ℝ≥0 := Set.Icc 0 R_T
  have hμ_supp : ∀ x : H, μ x S_Tᶜ = 0 := fun x ↦ by
    let _ := hμ_fin x
    refine MomentSequence.measure_Icc_compl_eq_zero_of_integral_pow_le (C := ‖x‖ ^ 2) (R := R_T)
      fun n ↦ ⟨(hμ_mom x n).1, ?_⟩
    rw [(hμ_mom x n).2]
    have hle : ‖(T ^ n) x‖ ≤ ‖T‖ ^ n * ‖x‖ := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
        exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg T))
    calc ‖(T ^ n) x‖ ^ 2
        ≤ (‖T‖ ^ n * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖x‖ ^ 2 * (R_T : ℝ) ^ n := by
          change _ = ‖x‖ ^ 2 * (‖T‖ ^ 2) ^ n
          ring
  have hμ_univ : ∀ x : H, (μ x).real Set.univ = ‖x‖ ^ 2 := fun x ↦ by
    let _ := hμ_fin x
    have h0 := (hμ_mom x 0).2
    simpa [MeasureTheory.integral_const] using h0
  have hμ_para : ∀ x y : H, μ (x + y) + μ (x - y) = (μ x + μ x) + (μ y + μ y) := fun x y ↦ by
    let _ := hμ_fin (x + y)
    let _ := hμ_fin (x - y)
    let _ := hμ_fin x
    let _ := hμ_fin y
    have hs1 : (μ (x + y) + μ (x - y)) S_Tᶜ = 0 := by simp [hμ_supp]
    have hs2 : ((μ x + μ x) + (μ y + μ y)) S_Tᶜ = 0 := by simp [hμ_supp]
    refine MeasureTheory.Measure.ext_of_forall_integral_pow_eq_of_support_nnreal isCompact_Icc
      hs1 hs2 fun n ↦ ?_
    rw [integral_add_measure (hμ_mom (x + y) n).1 (hμ_mom (x - y) n).1,
      integral_add_measure ((hμ_mom x n).1.add_measure (hμ_mom x n).1)
        ((hμ_mom y n).1.add_measure (hμ_mom y n).1),
      integral_add_measure (hμ_mom x n).1 (hμ_mom x n).1,
      integral_add_measure (hμ_mom y n).1 (hμ_mom y n).1,
      (hμ_mom (x + y) n).2, (hμ_mom (x - y) n).2, (hμ_mom x n).2, (hμ_mom y n).2,
      map_add, map_sub]
    have hpar := parallelogram_law_with_norm ℂ ((T ^ n) x) ((T ^ n) y)
    linarith
  have hμ_smul : ∀ (c : ℂ) (x : H), μ (c • x) = (Real.toNNReal (‖c‖ ^ 2) : ℝ≥0) • μ x :=
    fun c x ↦ by
      let _ := hμ_fin (c • x)
      let _ := hμ_fin x
      let a : ℝ≥0 := Real.toNNReal (‖c‖ ^ 2)
      have hs1 : μ (c • x) S_Tᶜ = 0 := hμ_supp (c • x)
      have hs2 : (a • μ x) S_Tᶜ = 0 := by simp [hμ_supp x]
      refine MeasureTheory.Measure.ext_of_forall_integral_pow_eq_of_support_nnreal isCompact_Icc
        hs1 hs2 fun n ↦ ?_
      rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        (hμ_mom (c • x) n).2, (hμ_mom x n).2, map_smul, norm_smul, mul_pow,
        Real.coe_toNNReal _ (sq_nonneg ‖c‖)]
  let q : Set ℝ≥0 → H → ℝ := fun Δ x ↦ (μ x).real Δ
  have hq_nn : ∀ Δ x, 0 ≤ q Δ x := fun _ _ ↦ measureReal_nonneg
  have hq_le : ∀ Δ x, q Δ x ≤ ‖x‖ ^ 2 := fun Δ x ↦ by
    let _ := hμ_fin x
    exact (measureReal_mono (Set.subset_univ Δ)).trans_eq (hμ_univ x)
  have hq_para : ∀ Δ x y, q Δ (x + y) + q Δ (x - y) = 2 * q Δ x + 2 * q Δ y := fun Δ x y ↦ by
    let _ := hμ_fin (x + y)
    let _ := hμ_fin (x - y)
    let _ := hμ_fin x
    let _ := hμ_fin y
    have heq := congrArg (fun ν : Measure ℝ≥0 ↦ ν.real Δ) (hμ_para x y)
    dsimp only [q] at heq ⊢
    simp only [measureReal_def, FunLike.coe_add, Pi.add_apply] at heq ⊢
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at heq
    linarith
  have hq_smul : ∀ Δ (c : ℂ) (x : H), q Δ (c • x) = ‖c‖ ^ 2 * q Δ x := fun Δ c x ↦ by
    let _ := hμ_fin x
    have heq := congrArg (fun ν : Measure ℝ≥0 ↦ ν.real Δ) (hμ_smul c x)
    dsimp only [q] at heq ⊢
    rw [heq, measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (sq_nonneg ‖c‖)]
  let G₀ : SemispectralMeasure ℝ≥0 H :=
    { op := fun Δ _ ↦ clmOfBoundedQuad (q Δ) (hq_nn Δ) (hq_le Δ) (hq_para Δ) (hq_smul Δ)
      diag := μ
      diag_finite := hμ_fin
      inner_op := fun Δ _ ξ ↦ by
        rw [inner_clmOfBoundedQuad_self]
        rfl }
  have hG₀_supp_Icc : G₀.IsSupportedIn S_T := (G₀.isSupportedIn_iff S_T).mpr hμ_supp
  have hG₀_comp : G₀.HasCompactSupport :=
    (G₀.hasCompactSupport_iff).mpr ⟨S_T, isCompact_Icc, hG₀_supp_Icc⟩
  have hG₀_mom : ∀ n : ℕ, T.adjoint ^ n * T ^ n = integral G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
    fun n ↦ by
      have hL1 : MemL1 G₀ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := memL1_nnreal_pow hG₀_comp n
      refine eq_integral_of_inner_self G₀ hL1 fun ξ ↦ ?_
      rw [inner_adjoint_pow_mul_pow_self]
      have hfun : (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) = fun x : ℝ≥0 ↦ (((x : ℝ) ^ n : ℝ) : ℂ) := by
        ext x; push_cast; rfl
      rw [hfun, integral_complex_ofReal]
      exact congrArg Complex.ofReal ((hμ_mom ξ n).2.symm)
  have hG₀_norm : G₀.IsNormalized := by
    rw [SemispectralMeasure.isNormalized_iff, ← integral_one G₀]
    simpa using (hG₀_mom 0).symm
  refine ⟨G₀, ⟨hG₀_norm, hG₀_supp_Icc, hG₀_comp, hG₀_mom⟩, ?_⟩
  rintro G' ⟨_, _, hG'_comp, hG'_mom⟩
  exact semispectralMeasure_nnreal_eq_of_forall_adjoint_pow_mul_pow_eq
    hG'_comp hG₀_comp hG'_mom hG₀_mom

end StieltjesOperatorMeasure

/-! ### Section 3: Lambert's Theorem -/

section LambertTheorem

/-- **Lambert's subnormality theorem**: a bounded operator `T : H →L[ℂ] H` on a complex Hilbert
space is subnormal if and only if the sequence `n ↦ ‖(T ^ n) x‖ ^ 2` is positive definite for every
`x : H`. -/
theorem isSubnormal_iff_forall_isPDSeq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    T.IsSubnormal ↔ ∀ x : H, MomentSequence.IsPDSeq (fun n ↦ ‖(T ^ n) x‖ ^ 2) := by
  constructor
  · intro hT x
    obtain ⟨G₀, _, hsupp, hmom⟩ := (isSubnormal_iff_exists_semispectralMeasure_nnreal T).mp hT
    have hst : MomentSequence.IsStieltjesMomentSeq (fun n ↦ ‖(T ^ n) x‖ ^ 2) := by
      rw [MomentSequence.isStieltjesMomentSeq_iff]
      refine ⟨G₀.diag x, inferInstance, fun n ↦ ⟨?_, ?_⟩⟩
      · have hL1 := (memL1_nnreal_pow hsupp n).integrable x
        have hre := hL1.re
        refine hre.congr (ae_of_all _ fun t ↦ ?_)
        change (((t : ℂ) ^ n).re) = (t : ℝ) ^ n
        have ht : ((t : ℂ) ^ n) = (((t : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
        rw [ht, Complex.ofReal_re]
      · exact integral_diag_pow_eq_norm_pow_sq hsupp hmom n x
    exact ((MomentSequence.isStieltjesMomentSeq_iff_isPDSeq _).mp hst).1
  · intro hpd
    obtain ⟨G₀, ⟨hnorm, _, hsupp, hmom⟩, _⟩ :=
      exists_semispectralMeasure_nnreal_of_forall_isPDSeq hpd
    exact isSubnormal_of_semispectralMeasure_nnreal G₀ hnorm hsupp hmom

end LambertTheorem

end ContinuousLinearMap
