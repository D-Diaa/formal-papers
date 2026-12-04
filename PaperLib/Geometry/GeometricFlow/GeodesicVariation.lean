/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowComparison
public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import PaperLib.Geometry.GeometricFlowsMinMax.BonnetMyers
import TauCeti.Geometry.Manifold.Riemannian.ArcLength

/-!
# Geodesic Second-Variation Index Inequality and Curvature Norm Bounds

This module provides textbook Riemannian geometry estimates along minimizing geodesics and
pointwise Ricci-to-Riemann curvature norm comparisons on compact boundaryless manifolds under
standard Lean axioms:

1. **Curvature norm comparisons**:
   - `metricRicciCLM_eq_zero_of_finrank_le_one`: vanishing of the Ricci tensor in dimension `≤ 1`.
   - `metricRicciNormSq_le_finrank_mul_metricRmNormSq`: `|Ric|² ≤ n |Rm|²`.
   - `abs_metricRicciCLM_le_sqrt_finrank_mul_metricRmNorm`:
     pointwise `|Ric(v, v)| ≤ √n |Rm| g(v, v)`.
2. **Smooth cutoff functions**:
   - `smoothTransitionDerivBound`: global bound on `|deriv Real.smoothTransition|`.
   - `smoothCutoff`: smooth cutoff vanishing at `0, 1` and equal to `1` on `[α, 1 - α]`, with
     `∫_0^1 (φ')² ≤ 2 M₀² / α` (`integral_sq_deriv_smoothCutoff_le`).
3. **Second-variation index inequality along minimizing geodesics**:
   - `ricciTensor_integral_sq_le_of_minimizing`: for any smooth `φ` with `φ 0 = φ 1 = 0`,
     `∫_0^1 φ(t)² Ric(γ'(t), γ'(t)) dt ≤ (n - 1) ∫_0^1 φ'(t)² dt` along a minimizing geodesic.
   - `ricciTensor_integral_cutoff_le_of_minimizing`: specialization to `smoothCutoff α`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace PaperLib.Geometry.GeometricFlow.GeodesicVariation

/-! ### 1. Ricci-to-Riemann Curvature Norm Comparisons -/

section CurvatureBounds

/-- On any smooth manifold of dimension `≤ 1`, the Ricci tensor of any smooth Riemannian metric
vanishes identically. -/
theorem metricRicciCLM_eq_zero_of_finrank_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E ≤ 1)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    metricRicciCLM g x v w = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
  · have hsub : Subsingleton (TangentSpace I x) :=
      Module.finrank_zero_iff.mp (by rw [finrank_tangentSpace]; exact h0)
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv, map_zero, LinearMap.zero_apply]
  · let b' := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (by rw [finrank_tangentSpace, h1]))
    have hcurv : ∀ a b c : TangentSpace I x,
        (leviCivitaConnection I M).curvatureTensor x a b c = 0 := by
      intro a b c
      have ha : a = ⟪b' 0, a⟫_ℝ • b' 0 := by
        simpa [Fin.sum_univ_one] using (b'.sum_repr' a).symm
      have hb : b = ⟪b' 0, b⟫_ℝ • b' 0 := by
        simpa [Fin.sum_univ_one] using (b'.sum_repr' b).symm
      rw [ha, hb, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        curvatureTensor_self]
      simp
    rw [(leviCivitaConnection I M).ricciTensor_eq_zero_of_curvatureTensor_eq_zero x
      (by ext a b c; exact hcurv a b c)]
    rfl

/-- Pointwise squared Frobenius norm comparison `|Ric_g|² ≤ n |Rm_g|²`. -/
theorem metricRicciNormSq_le_finrank_mul_metricRmNormSq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (z : M) :
    metricRicciNormSq g z ≤ (Module.finrank ℝ E : ℝ) * metricRmNormSq g z := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let b := stdOrthonormalBasis ℝ (TangentSpace I z)
  have hric_norm : metricRicciNormSq g z =
      ∑ j, ∑ k, (metricRicciCLM g z (b j) (b k)) ^ 2 := by
    rw [metricRicciNormSq_eq_bilinTensorNormSq g (fun _ _ _ ↦ rfl) z,
      bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) z, sq]
  have hrm_norm : metricRmNormSq g z =
      ∑ i, ∑ j, ∑ k, ∑ l,
        ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b l)) ^ 2 := by
    rw [metricRmNormSq_def, LinearMap.BilinForm.quadHilbertSchmidtNormSq_def,
      LinearMap.BilinForm.quadHilbertSchmidtInner_eq_sum _ _ b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sq]
  rw [hric_norm, hrm_norm]
  have hterm : ∀ j k, (metricRicciCLM g z (b j) (b k)) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * ∑ i,
        ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b i)) ^ 2 := by
    intro j k
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) z, ricciTensorCLM_apply,
      (leviCivitaConnection I M).ricciTensor_eq_sum_inner z b (b j) (b k)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin (Module.finrank ℝ (TangentSpace I z)) ↦ (1 : ℝ))
      (g := fun i ↦ inner ℝ (b i)
        ((leviCivitaConnection I M).curvatureTensor z (b i) (b j) (b k)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      finrank_tangentSpace, nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, ← CovariantDerivative.riemannCurvatureTensor_apply]
  have hswap :
      ∑ j, ∑ k, ∑ i,
        ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b i)) ^ 2 =
      ∑ i, ∑ j, ∑ k,
        ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b i)) ^ 2 := by
    calc ∑ j, ∑ k, ∑ i,
          ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b i)) ^ 2
        = ∑ j, ∑ i, ∑ k,
            ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b i)) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k,
            ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b i)) ^ 2 :=
          Finset.sum_comm
  calc ∑ j, ∑ k, (metricRicciCLM g z (b j) (b k)) ^ 2
      ≤ ∑ j, ∑ k, (Module.finrank ℝ E : ℝ) * ∑ i,
          ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b i)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k
    _ = (Module.finrank ℝ E : ℝ) * ∑ i, ∑ j, ∑ k,
          ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b i)) ^ 2 := by
        simp_rw [← Finset.mul_sum, hswap]
    _ ≤ (Module.finrank ℝ E : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
          ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b l)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun k _ ↦ ?_
        exact Finset.single_le_sum
          (f := fun l ↦
            ((leviCivitaConnection I M).riemannCurvatureTensor z (b i) (b j) (b k) (b l)) ^ 2)
          (fun l _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Pointwise Ricci curvature bound `|Ric_g(v, v)| ≤ √n |Rm_g| g(v, v)` via Cauchy–Schwarz. -/
theorem abs_metricRicciCLM_le_sqrt_finrank_mul_metricRmNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (z : M) (v : TangentSpace I z) :
    |metricRicciCLM g z v v| ≤
      Real.sqrt (Module.finrank ℝ E) * metricRmNorm g z * g.inner z v v := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let b := stdOrthonormalBasis ℝ (TangentSpace I z)
  have hric_norm : metricRicciNormSq g z =
      ∑ i, ∑ j, (metricRicciCLM g z (b i) (b j)) ^ 2 := by
    rw [metricRicciNormSq_eq_bilinTensorNormSq g (fun _ _ _ ↦ rfl) z,
      bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) z, sq]
  have hnorm_sq : g.inner z v v = ∑ i, ⟪b i, v⟫_ℝ ^ 2 := by
    change inner ℝ v v = _
    rw [real_inner_self_eq_norm_sq, ← b.sum_sq_inner_left v]
    simp_rw [real_inner_comm]
  have hv : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have heval : metricRicciCLM g z v v =
      ∑ p : Fin (Module.finrank ℝ (TangentSpace I z)) ×
          Fin (Module.finrank ℝ (TangentSpace I z)),
        (⟪b p.1, v⟫_ℝ * ⟪b p.2, v⟫_ℝ) * metricRicciCLM g z (b p.1) (b p.2) := by
    conv_lhs => rw [hv]
    rw [map_sum, Fintype.sum_prod_type]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun p : Fin (Module.finrank ℝ (TangentSpace I z)) ×
        Fin (Module.finrank ℝ (TangentSpace I z)) ↦ ⟪b p.1, v⟫_ℝ * ⟪b p.2, v⟫_ℝ)
    (g := fun p ↦ metricRicciCLM g z (b p.1) (b p.2))
  have hsum_v :
      ∑ p : Fin (Module.finrank ℝ (TangentSpace I z)) ×
          Fin (Module.finrank ℝ (TangentSpace I z)),
        (⟪b p.1, v⟫_ℝ * ⟪b p.2, v⟫_ℝ) ^ 2 = (g.inner z v v) ^ 2 := by
    rw [Fintype.sum_prod_type, hnorm_sq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_r :
      ∑ p : Fin (Module.finrank ℝ (TangentSpace I z)) ×
          Fin (Module.finrank ℝ (TangentSpace I z)),
        (metricRicciCLM g z (b p.1) (b p.2)) ^ 2 = metricRicciNormSq g z := by
    rw [Fintype.sum_prod_type, hric_norm]
  rw [← heval, hsum_v, hsum_r] at hcs
  have hric_nn : 0 ≤ metricRicciNormSq g z := by
    rw [hric_norm]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinner_nn : 0 ≤ g.inner z v v := real_inner_self_nonneg (x := v)
  have h1 : |metricRicciCLM g z v v| ≤ Real.sqrt (metricRicciNormSq g z) * g.inner z v v := by
    have hsq : |metricRicciCLM g z v v| ^ 2 ≤
        (Real.sqrt (metricRicciNormSq g z) * g.inner z v v) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hric_nn, mul_comm]
      exact hcs
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hinner_nn)] at hsqrt
  have h2 : Real.sqrt (metricRicciNormSq g z) ≤
      Real.sqrt (Module.finrank ℝ E) * metricRmNorm g z := by
    rw [metricRmNorm_def, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (metricRicciNormSq_le_finrank_mul_metricRmNormSq g z)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hinner_nn)

end CurvatureBounds

/-! ### 2. Smooth Cutoff Functions on `[0, 1]` -/

section SmoothCutoff

/-- Global uniform bound `M₀ = sup_{[0,1]} |(Real.smoothTransition)'|` on the derivative of
`Real.smoothTransition`. -/
def smoothTransitionDerivBound : ℝ :=
  sSup ((fun x : ℝ ↦ |deriv Real.smoothTransition x|) '' Icc 0 1)

/-- `smoothTransitionDerivBound` is nonnegative. -/
theorem smoothTransitionDerivBound_nonneg : 0 ≤ smoothTransitionDerivBound := by
  have hcont : Continuous (fun x : ℝ ↦ |deriv Real.smoothTransition x|) :=
    ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)).abs
  have hmem : |deriv Real.smoothTransition 0| ∈
      (fun x : ℝ ↦ |deriv Real.smoothTransition x|) '' Icc 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : BddAbove ((fun x : ℝ ↦ |deriv Real.smoothTransition x|) '' Icc 0 1) :=
    (isCompact_Icc.image hcont).bddAbove
  exact (abs_nonneg _).trans (le_csSup hbdd hmem)

/-- Pointwise bound `|deriv Real.smoothTransition x| ≤ smoothTransitionDerivBound` for all `x`. -/
theorem abs_deriv_smoothTransition_le (x : ℝ) :
    |deriv Real.smoothTransition x| ≤ smoothTransitionDerivBound := by
  by_cases hx0 : x < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx0) fun y hy ↦
        Real.smoothTransition.zero_of_nonpos hy.le
    rw [hev.deriv_eq, deriv_const', abs_zero]
    exact smoothTransitionDerivBound_nonneg
  · by_cases hx1 : 1 < x
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx1) fun y hy ↦
          Real.smoothTransition.one_of_one_le hy.le
      rw [hev.deriv_eq, deriv_const', abs_zero]
      exact smoothTransitionDerivBound_nonneg
    · push Not at hx0 hx1
      have hcont : Continuous (fun y : ℝ ↦ |deriv Real.smoothTransition y|) :=
        ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)).abs
      have hbdd : BddAbove ((fun y : ℝ ↦ |deriv Real.smoothTransition y|) '' Icc 0 1) :=
        (isCompact_Icc.image hcont).bddAbove
      exact le_csSup hbdd ⟨x, ⟨hx0, hx1⟩, rfl⟩

/-- Smooth cutoff function on `[0, 1]` vanishing at `0` and `1` and equal to `1` on `[α, 1 - α]`. -/
def smoothCutoff (α u : ℝ) : ℝ :=
  Real.smoothTransition (u / α) * Real.smoothTransition ((1 - u) / α)

/-- `smoothCutoff α` is `C^∞`. -/
theorem contDiff_smoothCutoff (α : ℝ) : ContDiff ℝ ∞ (smoothCutoff α) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.div_const α)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const α))

/-- `smoothCutoff α 0 = 0`. -/
@[simp]
theorem smoothCutoff_zero (α : ℝ) : smoothCutoff α 0 = 0 := by
  simp [smoothCutoff, Real.smoothTransition.zero_of_nonpos le_rfl]

/-- `smoothCutoff α 1 = 0`. -/
@[simp]
theorem smoothCutoff_one (α : ℝ) : smoothCutoff α 1 = 0 := by
  simp [smoothCutoff, Real.smoothTransition.zero_of_nonpos le_rfl]

/-- `smoothCutoff α u ∈ [0, 1]` for all `α, u : ℝ`. -/
theorem smoothCutoff_mem_Icc (α u : ℝ) : 0 ≤ smoothCutoff α u ∧ smoothCutoff α u ≤ 1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one _)

/-- `smoothCutoff α u = 1` on `[α, 1 - α]` when `0 < α`. -/
theorem smoothCutoff_eq_one_of_mem {α u : ℝ} (hα : 0 < α) (hu1 : α ≤ u)
    (hu2 : u ≤ 1 - α) : smoothCutoff α u = 1 := by
  have h1 : 1 ≤ u / α := (one_le_div hα).mpr hu1
  have h2 : 1 ≤ (1 - u) / α := (one_le_div hα).mpr (by linarith)
  simp [smoothCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

/-- `L²`-derivative energy bound `∫_0^1 (smoothCutoff α)'(u)² du ≤ 2 M₀² / α` for `0 < α < 1/2`. -/
theorem integral_sq_deriv_smoothCutoff_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∫ u in (0 : ℝ)..1, deriv (smoothCutoff α) u ^ 2 ≤
      2 * smoothTransitionDerivBound ^ 2 / α := by
  have hcont : Continuous (fun u ↦ deriv (smoothCutoff α) u ^ 2) :=
    (((contDiff_smoothCutoff α).continuous_deriv (by simp)).pow 2)
  have hα_le : α ≤ 1 - α := by linarith
  have h1α_le : 1 - α ≤ 1 := by linarith
  have hint1 : IntervalIntegrable (fun u ↦ deriv (smoothCutoff α) u ^ 2) volume 0 α :=
    hcont.intervalIntegrable 0 α
  have hint2 : IntervalIntegrable (fun u ↦ deriv (smoothCutoff α) u ^ 2) volume α (1 - α) :=
    hcont.intervalIntegrable α (1 - α)
  have hint3 : IntervalIntegrable (fun u ↦ deriv (smoothCutoff α) u ^ 2) volume (1 - α) 1 :=
    hcont.intervalIntegrable (1 - α) 1
  have hsplit : ∫ u in (0 : ℝ)..1, deriv (smoothCutoff α) u ^ 2 =
      (∫ u in (0 : ℝ)..α, deriv (smoothCutoff α) u ^ 2) +
      (∫ u in α..(1 - α), deriv (smoothCutoff α) u ^ 2) +
      (∫ u in (1 - α)..1, deriv (smoothCutoff α) u ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft_pt : ∀ u ∈ Icc (0 : ℝ) α,
      deriv (smoothCutoff α) u ^ 2 ≤ (smoothTransitionDerivBound / α) ^ 2 := by
    intro u hu
    have hev : smoothCutoff α =ᶠ[𝓝 u] fun v ↦ Real.smoothTransition (v / α) := by
      filter_upwards [gt_mem_nhds (show u < 1 - α by linarith [hu.2])] with v hv
      have hv1 : 1 ≤ (1 - v) / α := (one_le_div hα0).mpr (by linarith)
      simp [smoothCutoff, Real.smoothTransition.one_of_one_le hv1]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun v ↦ Real.smoothTransition (v / α))
        (deriv Real.smoothTransition (u / α) * α⁻¹) u := by
      have hd1 := ((Real.smoothTransition.contDiff (n := 2)).differentiable (by simp)
        (u / α)).hasDerivAt
      have hd2 : HasDerivAt (fun v : ℝ ↦ v / α) α⁻¹ u := by
        simpa using (hasDerivAt_id' u).div_const α
      exact hd1.comp u hd2
    rw [hd.deriv]
    have habs : |deriv Real.smoothTransition (u / α) * α⁻¹| ≤ smoothTransitionDerivBound / α := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hα0), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (abs_deriv_smoothTransition_le _) hα0.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hmid_pt : ∀ u ∈ Ioo α (1 - α), deriv (smoothCutoff α) u ^ 2 = 0 := by
    intro u hu
    have hev : smoothCutoff α =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      exact smoothCutoff_eq_one_of_mem hα0 hv.1.le hv.2.le
    rw [hev.deriv_eq, deriv_const', zero_pow two_ne_zero]
  have hright_pt : ∀ u ∈ Icc (1 - α) 1,
      deriv (smoothCutoff α) u ^ 2 ≤ (smoothTransitionDerivBound / α) ^ 2 := by
    intro u hu
    have hev : smoothCutoff α =ᶠ[𝓝 u] fun v ↦ Real.smoothTransition ((1 - v) / α) := by
      filter_upwards [lt_mem_nhds (show α < u by linarith [hu.1])] with v hv
      have hv1 : 1 ≤ v / α := (one_le_div hα0).mpr hv.le
      simp [smoothCutoff, Real.smoothTransition.one_of_one_le hv1]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun v ↦ Real.smoothTransition ((1 - v) / α))
        (deriv Real.smoothTransition ((1 - u) / α) * (-α⁻¹)) u := by
      have hd1 := ((Real.smoothTransition.contDiff (n := 2)).differentiable (by simp)
        ((1 - u) / α)).hasDerivAt
      have hd2 : HasDerivAt (fun v : ℝ ↦ (1 - v) / α) (-α⁻¹) u := by
        have hsub := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).div_const α
        simpa [sub_eq_add_neg, neg_div, one_div] using hsub
      exact hd1.comp u hd2
    rw [hd.deriv]
    have habs : |deriv Real.smoothTransition ((1 - u) / α) * (-α⁻¹)| ≤
        smoothTransitionDerivBound / α := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hα0), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (abs_deriv_smoothTransition_le _) hα0.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hI1 : ∫ u in (0 : ℝ)..α, deriv (smoothCutoff α) u ^ 2 ≤
      α * (smoothTransitionDerivBound / α) ^ 2 := by
    have h := intervalIntegral.integral_mono_on hα0.le hint1 intervalIntegrable_const hleft_pt
    simpa [sub_zero, smul_eq_mul] using h
  have hI2 : ∫ u in α..(1 - α), deriv (smoothCutoff α) u ^ 2 = 0 := by
    have hzero : ∀ u ∈ uIoc α (1 - α), deriv (smoothCutoff α) u ^ 2 = 0 := by
      intro u hu
      rw [uIoc_of_le hα_le] at hu
      by_cases hrt : u = 1 - α
      · have h1 : deriv (smoothCutoff α) (1 - α) = 0 := by
          have hc : Continuous (fun v ↦ deriv (smoothCutoff α) v ^ 2) := hcont
          have hl : Tendsto (fun v ↦ deriv (smoothCutoff α) v ^ 2)
              (𝓝[<] (1 - α)) (𝓝 (deriv (smoothCutoff α) (1 - α) ^ 2)) :=
            hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hl0 : Tendsto (fun v ↦ deriv (smoothCutoff α) v ^ 2) (𝓝[<] (1 - α)) (𝓝 0) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [Ioo_mem_nhdsLT (show α < 1 - α by linarith)] with v hv
              exact (hmid_pt v hv).symm)
          have hsq0 : deriv (smoothCutoff α) (1 - α) ^ 2 = 0 := tendsto_nhds_unique hl hl0
          exact sq_eq_zero_iff.mp hsq0
        rw [hrt, h1, zero_pow two_ne_zero]
      · exact hmid_pt u ⟨hu.1, lt_of_le_of_ne hu.2 hrt⟩
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hzero), intervalIntegral.integral_zero]
  have hI3 : ∫ u in (1 - α)..1, deriv (smoothCutoff α) u ^ 2 ≤
      α * (smoothTransitionDerivBound / α) ^ 2 := by
    have h := intervalIntegral.integral_mono_on h1α_le hint3 intervalIntegrable_const hright_pt
    simpa [show 1 - (1 - α) = α by ring, smul_eq_mul] using h
  rw [hsplit, hI2, add_zero]
  calc (∫ u in (0 : ℝ)..α, deriv (smoothCutoff α) u ^ 2) +
        (∫ u in (1 - α)..1, deriv (smoothCutoff α) u ^ 2)
      ≤ α * (smoothTransitionDerivBound / α) ^ 2 + α * (smoothTransitionDerivBound / α) ^ 2 :=
        add_le_add hI1 hI3
    _ = 2 * smoothTransitionDerivBound ^ 2 / α := by
        field_simp [hα0.ne']; ring

end SmoothCutoff

/-! ### 3. Second-Variation Index Inequality Along Minimizing Geodesics -/

section MinimizingSecondVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma nonneg_second_deriv_of_isLocalMin {f : ℝ → ℝ} {d₂ : ℝ}
    (hmin : ∀ᶠ s in 𝓝 (0 : ℝ), f 0 ≤ f s)
    (hdiff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s)
    (hd2 : HasDerivAt (deriv f) d₂ 0) : 0 ≤ d₂ := by
  by_contra hneg
  push Not at hneg
  have h0 : deriv f 0 = 0 := IsLocalMin.deriv_eq_zero hmin
  have hslope := hd2.tendsto_slope_zero_right
  have hlt_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (deriv f (0 + s) - deriv f 0) < 0 :=
    hslope.eventually (gt_mem_nhds hneg)
  have hderiv_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), deriv f s < 0 := by
    filter_upwards [hlt_ev, self_mem_nhdsWithin] with s hs hs_pos
    rw [zero_add, h0, sub_zero, smul_eq_mul] at hs
    have : 0 < s := hs_pos
    nlinarith [inv_pos.mpr this, mul_inv_cancel₀ this.ne']
  have hall : ∀ᶠ s in 𝓝[>] (0 : ℝ), f 0 ≤ f s ∧ DifferentiableAt ℝ f s ∧ deriv f s < 0 :=
    (hmin.filter_mono nhdsWithin_le_nhds).and
      ((hdiff.filter_mono nhdsWithin_le_nhds).and hderiv_neg)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hall
  have hε_half : 0 < ε / 2 := half_pos hε_pos
  have hmem_ball {s : ℝ} (hs1 : 0 < s) (hs2 : s ≤ ε / 2) :
      s ∈ Metric.ball (0 : ℝ) ε ∩ Ioi (0 : ℝ) :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs1]; linarith, hs1⟩
  have hcont : ContinuousOn f (Icc 0 (ε / 2)) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; exact (hdiff.self_of_nhds).continuousAt.continuousWithinAt
    · exact (hε (hmem_ball (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hs.2)).2.1.continuousAt
        |>.continuousWithinAt
  have hdiff_oo : ∀ s ∈ Ioo 0 (ε / 2), HasDerivAt f (deriv f s) s := fun s hs ↦
    (hε (hmem_ball hs.1 hs.2.le)).2.1.hasDerivAt
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hε_half hcont hdiff_oo
  have hfc_neg : deriv f c < 0 := (hε (hmem_ball hc.1 hc.2.le)).2.2
  have hf_ge : f 0 ≤ f (ε / 2) := (hε (hmem_ball hε_half le_rfl)).1
  have hslope_nn : 0 ≤ (f (ε / 2) - f 0) / (ε / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr hf_ge) (by linarith)
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private lemma half_sq_dist_le_energy {c : ℝ → M} {p q : M} {L : ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc 0 1)) (hc0 : c 0 = p) (hc1 : c 1 = q)
    (hL : 0 ≤ L) (hdist : ENNReal.ofReal L = riemannianEDist I p q) :
    L ^ 2 / 2 ≤ energy I c 0 1 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hlen : riemannianEDist I p q ≤ pathELength I c 0 1 :=
    Manifold.riemannianEDist_le_pathELength hc hc0 hc1 zero_le_one
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) := (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  rw [ContMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocityWithin hc subset_rfl,
    ← hdist] at hlen
  have hcont : ContinuousOn (fun t ↦ ‖curveVelocityWithin I c (Icc 0 1) t‖) (Icc 0 1) :=
    hc.continuousOn_norm_curveVelocityWithin hu
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hL_le : L ≤ ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖ := by
    rwa [ENNReal.ofReal_le_ofReal_iff hint_nn] at hlen
  have hcs : (∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖ ^ 2 := by
    let m := ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖
    have h1 : IntervalIntegrable (fun t ↦ ‖curveVelocityWithin I c (Icc 0 1) t‖ ^ 2)
        volume 0 1 := (hcont.pow 2).intervalIntegrable_of_Icc zero_le_one
    have h2 : IntervalIntegrable (fun t ↦ 2 * m * ‖curveVelocityWithin I c (Icc 0 1) t‖)
        volume 0 1 := (continuousOn_const.mul hcont).intervalIntegrable_of_Icc zero_le_one
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (‖curveVelocityWithin I c (Icc 0 1) t‖ - m) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hexp : ∫ t in (0 : ℝ)..1, (‖curveVelocityWithin I c (Icc 0 1) t‖ - m) ^ 2 =
        (∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖ ^ 2) -
        2 * m * (∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖) + m ^ 2 := by
      have hpt : (fun t ↦ (‖curveVelocityWithin I c (Icc 0 1) t‖ - m) ^ 2) =
          fun t ↦ (‖curveVelocityWithin I c (Icc 0 1) t‖ ^ 2 -
            2 * m * ‖curveVelocityWithin I c (Icc 0 1) t‖) + m ^ 2 := by ext t; ring
      rw [hpt, intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
        intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hexp] at hnn
    dsimp only [m] at hnn
    linarith
  have hsq : L ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖ ^ 2 :=
    le_trans (pow_le_pow_left₀ hL hL_le 2) hcs
  rw [energy_eq_integral_curveVelocityWithin c (by rw [uIcc_of_le zero_le_one])]
  linarith

private lemma intervalIntegral_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
      have hs_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
        rw [show (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, f j by ext t; simp]
        exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      rw [intervalIntegral.integral_add hi_int hs_int,
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Second-variation index inequality along a minimizing geodesic**:
for any smooth function `φ : ℝ → ℝ` with `φ 0 = 0` and `φ 1 = 0`, along a minimizing geodesic
`γ(t) = maximalGeodesic I M p v t` (`v ≠ 0`) on a compact boundaryless manifold of dimension
`n ≥ 2`, `∫_0^1 φ(t)² Ric(γ'(t), γ'(t)) dt ≤ (n - 1) ∫_0^1 φ'(t)² dt`. -/
theorem ricciTensor_integral_sq_le_of_minimizing
    (hdim : 2 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p}
    (hv : v ≠ 0) (hmin : ‖v‖ₑ = riemannianEDist I p (riemannianExp I M p v))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    let γ := maximalGeodesic I M p v
    ∫ u in (0 : ℝ)..1, φ u ^ 2 *
      (leviCivitaConnection I M).ricciTensor (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
      ((Module.finrank ℝ E : ℝ) - 1) * ∫ u in (0 : ℝ)..1, deriv φ u ^ 2 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let γ := maximalGeodesic I M p v
  have hgeo_int : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p, preimage_univ]
  have hgeo : IsGeodesicCurveOnFrom I γ univ p v :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace p v
  have hγ_mdiff (t : ℝ) : MDiffAt γ t :=
    (hgeo.isGeodesicCurveOn.contMDiffOn.contMDiffAt univ_mem).mdifferentiableAt (by norm_num)
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  have hne_fin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty :=
    ⟨i₀, Finset.mem_univ i₀⟩
  have he0_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hcard : Module.finrank ℝ (TangentSpace I p) = Fintype.card (Fin (Module.finrank ℝ E)) := by
    rw [Fintype.card_fin, finrank_tangentSpace]
  have hortho_single :
      Orthonormal ℝ (({i₀} : Set (Fin (Module.finrank ℝ E))).domRestrict
        (fun _ : Fin (Module.finrank ℝ E) ↦ ‖v‖⁻¹ • v)) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : (⟨a, ha⟩ : ({i₀} : Set (Fin (Module.finrank ℝ E)))) = ⟨b, hb⟩ :=
      Subtype.ext ((show a = i₀ from ha).trans (show b = i₀ from hb).symm)
    simp only [hab, ↓reduceIte, Set.domRestrict_apply, real_inner_self_eq_norm_sq, he0_norm,
      one_pow]
  obtain ⟨b₀, hb₀⟩ := hortho_single.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb₀0 : b₀ i₀ = ‖v‖⁻¹ • v := hb₀ i₀ rfl
  have hex (i : Fin (Module.finrank ℝ E)) := exists_parallel_along_maximalGeodesic p v (b₀ i)
  choose δ hδ_pos U hU_sm hU_par hU0 using hex
  let δ₀ : ℝ := Finset.univ.inf' hne_fin δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hδ_pos i
  have hU_sm' (i : Fin (Module.finrank ℝ E)) (t : ℝ) (ht : t ∈ Ioo (-δ₀) (1 + δ₀)) :
      ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (U i s)) t :=
    hU_sm i t ⟨by linarith [Finset.inf'_le δ (Finset.mem_univ i), ht.1],
      by linarith [Finset.inf'_le δ (Finset.mem_univ i), ht.2]⟩
  have hU_par' (i : Fin (Module.finrank ℝ E)) (t : ℝ) (ht : t ∈ Ioo (-δ₀) (1 + δ₀)) :
      alongCurve (leviCivitaConnection I M) γ (U i) t = 0 :=
    hU_par i t ⟨by linarith [Finset.inf'_le δ (Finset.mem_univ i), ht.1],
      by linarith [Finset.inf'_le δ (Finset.mem_univ i), ht.2]⟩
  have hU_inner (i j : Fin (Module.finrank ℝ E)) (t : ℝ) (ht : t ∈ Ioo (-δ₀) (1 + δ₀)) :
      inner ℝ (U i t) (U j t) = if i = j then 1 else 0 := by
    have h0mem : (0 : ℝ) ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith, by linarith⟩
    have hconst := (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
      isPreconnected_Ioo (fun s _ ↦ (hγ_mdiff s).mdifferentiableWithinAt)
      (fun s hs ↦ (differentiableAt_sectionCoord γ (U i)
        ((hU_sm' i s hs).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s hs ↦ (differentiableAt_sectionCoord γ (U j)
        ((hU_sm' j s hs).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s hs ↦ by
        rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_Ioo.mem_nhds hs)]; exact hU_par' i s hs)
      (fun s hs ↦ by
        rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_Ioo.mem_nhds hs)]; exact hU_par' j s hs)
      ht h0mem
    rw [hconst]
    have hinner_mk : ∀ {x y : M} {a₁ a₂ : TangentSpace I x} {b₁ b₂ : TangentSpace I y},
        TotalSpace.mk' E x a₁ = TotalSpace.mk' E y b₁ →
        TotalSpace.mk' E x a₂ = TotalSpace.mk' E y b₂ →
        inner ℝ a₁ a₂ = inner ℝ b₁ b₂ := by
      intro x y a₁ a₂ b₁ b₂ h1 h2
      have hxy : x = y := congrArg TotalSpace.proj h1
      subst hxy
      rw [TotalSpace.mk_inj.mp h1, TotalSpace.mk_inj.mp h2]
    rw [hinner_mk (hU0 i) (hU0 j)]
    exact orthonormal_iff_ite.mp b₀.orthonormal i j
  have hU_tan (t : ℝ) (ht : t ∈ Ioo (-δ₀) (1 + δ₀)) :
      U i₀ t = ‖v‖⁻¹ • curveVelocity I γ t := by
    have h0mem : (0 : ℝ) ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith, by linarith⟩
    have hvel_coord (s : ℝ) :
        DifferentiableAt ℝ
          (sectionCoord ℝ (F := E) γ (fun r ↦ ‖v‖⁻¹ • curveVelocity I γ r) (γ s)) s := by
      have h1 : sectionCoord ℝ (F := E) γ (fun r ↦ ‖v‖⁻¹ • curveVelocity I γ r) (γ s) =
          fun r ↦ ‖v‖⁻¹ • sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ s) r :=
        funext fun r ↦ by simp [sectionCoord_apply]
      rw [h1]
      exact (differentiableAt_sectionCoord_curveVelocity (γ := γ) hgeo.isGeodesicCurveOn.contMDiffOn
        isOpen_univ (mem_univ s)).const_smul _
    have hvel_par (s : ℝ) :
        alongCurve (leviCivitaConnection I M) γ (fun r ↦ ‖v‖⁻¹ • curveVelocity I γ r) s = 0 := by
      rw [← alongCurveWithin_univ, alongCurveWithin_const_smul, alongCurveWithin_univ,
        ← acceleration_def, acceleration_maximalGeodesic_eq_zero (by rw [hgeo_int]; trivial),
        smul_zero]
    have hinit : U i₀ 0 = ‖v‖⁻¹ • curveVelocity I γ 0 := by
      have h0eq := hgeo.initial_eq
      rw [curveVelocityWithin_univ] at h0eq
      have hsmul_mk : ∀ {x y : M} {a₁ a₂ : TangentSpace I x} {b₁ b₂ : TangentSpace I y} (c : ℝ),
          TotalSpace.mk' E x a₁ = TotalSpace.mk' E y (c • b₂) →
          TotalSpace.mk' E x a₂ = TotalSpace.mk' E y b₂ →
          a₁ = c • a₂ := by
        intro x y a₁ a₂ _ b₂ c h1 h2
        have hxy : x = y := congrArg TotalSpace.proj h1
        subst hxy
        rw [TotalSpace.mk_inj.mp h1, TotalSpace.mk_inj.mp h2]
      exact hsmul_mk (b₁ := ‖v‖⁻¹ • v) (b₂ := v) ‖v‖⁻¹ (hb₀0 ▸ hU0 i₀) h0eq
    exact (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero
      isPreconnected_Ioo (fun s _ ↦ hγ_mdiff s)
      (fun s hs ↦ differentiableAt_sectionCoord γ (U i₀)
        ((hU_sm' i₀ s hs).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
      (fun s _ ↦ hvel_coord s)
      (fun s hs ↦ hU_par' i₀ s hs) (fun s _ ↦ hvel_par s) h0mem ht hinit
  have h2nd_full (i : Fin (Module.finrank ℝ E)) :
      IntervalIntegrable (fun t ↦
        deriv φ t ^ 2 - φ t ^ 2 *
          inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
            (curveVelocity I γ t) (curveVelocity I γ t))) volume 0 1 ∧
      0 ≤ ∫ t in (0 : ℝ)..1,
        (deriv φ t ^ 2 - φ t ^ 2 *
          inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
            (curveVelocity I γ t) (curveVelocity I γ t))) := by
    let Vi : ∀ t, TangentSpace I (γ t) := fun t ↦ φ t • U i t
    have hVi_sm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (Vi s)) t := by
      have ht' : t ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hφ.contMDiff.contMDiffAt).smul_totalSpace (hU_sm' i t ht')
    obtain ⟨hdiff, hint_Vi, hd2⟩ := hasDerivAt_deriv_energy_exponentialVariation_compact hVi_sm
    let F := exponentialVariation I γ Vi
    have hF_min : ∀ s : ℝ, energy I (F 0) 0 1 ≤ energy I (F s) 0 1 := fun s ↦ by
      have hF0_en : energy I (F 0) 0 1 = ‖v‖ ^ 2 / 2 := by
        dsimp only [F]
        rw [exponentialVariation_zero, energy_maximalGeodesic (by rw [hgeo_int]; trivial)
          (by rw [hgeo_int]; trivial)]
        ring
      rw [hF0_en]
      have hFs_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (F s) (Icc 0 1) := by
        intro t ht
        have hVi_1 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent (1 : ℕ∞)
            (fun r ↦ TotalSpace.mk' E (γ r) (Vi r)) t :=
          (hVi_sm t ht).of_le (by simp)
        have hFst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (1 : ℕ∞)
            (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
          contMDiffAt_exponentialVariation γ Vi hVi_1
            (by rw [expDomain_eq_univ_of_compactSpace]; trivial)
        exact (hFst.comp t
          (contDiff_prodMk_right (n := (1 : ℕ∞)) s).contMDiff.contMDiffAt).contMDiffWithinAt
      have hFs0 : F s 0 = p := by
        simp only [F, exponentialVariation_apply, Vi, hφ0, zero_smul, smul_zero, riemannianExp_zero]
        exact maximalGeodesic_zero (I := I) (M := M) p v
      have hFs1 : F s 1 = riemannianExp I M p v := by
        simp only [F, exponentialVariation_apply, Vi, hφ1, zero_smul, smul_zero, riemannianExp_zero]
        exact (riemannianExp_def p v).symm
      exact half_sq_dist_le_energy hFs_c1 hFs0 hFs1 (norm_nonneg v)
        (by rw [ofReal_norm]; exact hmin)
    have hpt (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        ‖alongCurve (leviCivitaConnection I M) γ Vi t‖ ^ 2 -
          inner ℝ (Vi t) ((leviCivitaConnection I M).curvatureTensor (γ t) (Vi t)
            (curveVelocity I γ t) (curveVelocity I γ t)) =
        deriv φ t ^ 2 - φ t ^ 2 *
          inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
            (curveVelocity I γ t) (curveVelocity I γ t)) := by
      rw [uIcc_of_le zero_le_one] at ht
      have ht' : t ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hUcoord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (U i) (γ t)) t :=
        differentiableAt_sectionCoord γ (U i) ((hU_sm' i t ht').mdifferentiableAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
      have hφ_diff : DifferentiableAt ℝ φ t := (hφ.differentiable (by simp)) t
      have hDt : alongCurve (leviCivitaConnection I M) γ Vi t = deriv φ t • U i t := by
        dsimp only [Vi]
        rw [alongCurve_smul (leviCivitaConnection I M) γ (U i) _ hφ_diff hUcoord,
          hU_par' i t ht', smul_zero, add_zero]
      have hUnorm : ‖U i t‖ = 1 := by
        have hsq : ‖U i t‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, hU_inner i i t ht']; simp
        nlinarith [norm_nonneg (U i t)]
      rw [hDt, norm_smul, Real.norm_eq_abs, hUnorm, mul_one, sq_abs]
      simp only [Vi, map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        conj_trivial]
      ring
    have h0le := nonneg_second_deriv_of_isLocalMin (Eventually.of_forall hF_min) hdiff hd2
    refine ⟨hint_Vi.congr_uIoo fun t ht ↦ by
      rw [uIoo_of_le zero_le_one] at ht
      exact hpt t (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht),
      le_trans h0le (le_of_eq (intervalIntegral.integral_congr hpt))⟩
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
      ∫ t in (0 : ℝ)..1,
        (deriv φ t ^ 2 - φ t ^ 2 *
          inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
            (curveVelocity I γ t) (curveVelocity I γ t))) :=
    Finset.sum_nonneg fun i _ ↦ (h2nd_full i).2
  rw [← intervalIntegral_sum_local _ _ fun i _ ↦ (h2nd_full i).1] at hsum_nn
  have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ Module.finrank ℝ E := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hpt_eq (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      ∑ i ∈ Finset.univ.erase i₀,
        (deriv φ t ^ 2 - φ t ^ 2 *
          inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
            (curveVelocity I γ t) (curveVelocity I γ t))) =
      ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 -
        φ t ^ 2 *
          (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
            (curveVelocity I γ t) := by
    rw [uIcc_of_le zero_le_one] at ht
    have ht' : t ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hUt_ortho : Orthonormal ℝ (fun i : Fin (Module.finrank ℝ E) ↦ U i t) :=
      orthonormal_iff_ite.mpr fun i j ↦ hU_inner i j t ht'
    let bt : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ t)) :=
      OrthonormalBasis.mk hUt_ortho
        (hUt_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
          (by rw [Fintype.card_fin, finrank_tangentSpace])).ge
    have hbt (i : Fin (Module.finrank ℝ E)) : bt i = U i t := by simp [bt, OrthonormalBasis.coe_mk]
    have hR0 : inner ℝ (U i₀ t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i₀ t)
        (curveVelocity I γ t) (curveVelocity I γ t)) = 0 := by
      have hself : (leviCivitaConnection I M).curvatureTensor (γ t) (curveVelocity I γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) = 0 := by
        have hanti := congrArg (fun L : TangentSpace I (γ t) →ₗ[ℝ] TangentSpace I (γ t) ↦
          L (curveVelocity I γ t))
          ((leviCivitaConnection I M).curvatureTensor_antisymm (γ t)
            (curveVelocity I γ t) (curveVelocity I γ t))
        simp only [LinearMap.neg_apply] at hanti
        have h2 : (2 : ℝ) • ((leviCivitaConnection I M).curvatureTensor (γ t)
            (curveVelocity I γ t) (curveVelocity I γ t) (curveVelocity I γ t)) = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hanti
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hU_tan t ht', map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hself,
        smul_zero, inner_zero_right]
    have htrace : ∑ i ∈ Finset.univ.erase i₀,
        inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
          (curveVelocity I γ t) (curveVelocity I γ t)) =
        (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) := by
      rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ t) bt,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp_rw [hbt]
      rw [hR0, zero_add]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase,
      ← Finset.mul_sum, htrace]
  rw [intervalIntegral.integral_congr hpt_eq] at hsum_nn
  have hint_deriv : IntervalIntegrable (fun t ↦
      ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2) volume 0 1 :=
    (Continuous.intervalIntegrable
      (continuous_const.mul ((hφ.continuous_deriv (by simp)).pow 2)) 0 1)
  have hint_ric : IntervalIntegrable (fun t ↦ φ t ^ 2 *
      (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
        (curveVelocity I γ t)) volume 0 1 := by
    have hsub_int : IntervalIntegrable (fun t ↦
        ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 -
          φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
            (curveVelocity I γ t) (curveVelocity I γ t)) volume 0 1 := by
      refine (IntervalIntegrable.sum (Finset.univ.erase i₀) fun i _ ↦ (h2nd_full i).1).congr_uIoo
        fun t ht ↦ ?_
      rw [Finset.sum_apply]
      rw [uIoo_of_le zero_le_one] at ht
      exact hpt_eq t (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht)
    simpa using hint_deriv.sub hsub_int
  rw [intervalIntegral.integral_sub hint_deriv hint_ric, intervalIntegral.integral_const_mul]
    at hsum_nn
  linarith

/-- Specialization of `ricciTensor_integral_sq_le_of_minimizing` to `smoothCutoff α`. -/
theorem ricciTensor_integral_cutoff_le_of_minimizing
    (hdim : 2 ≤ Module.finrank ℝ E) {p : M} {v : TangentSpace I p}
    (hv : v ≠ 0) (hmin : ‖v‖ₑ = riemannianEDist I p (riemannianExp I M p v))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    let γ := maximalGeodesic I M p v
    ∫ u in (0 : ℝ)..1, smoothCutoff α u ^ 2 *
      (leviCivitaConnection I M).ricciTensor (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
      ((Module.finrank ℝ E : ℝ) - 1) * (2 * smoothTransitionDerivBound ^ 2 / α) := by
  have h1 := ricciTensor_integral_sq_le_of_minimizing hdim hv hmin
    (contDiff_smoothCutoff α) (smoothCutoff_zero α) (smoothCutoff_one α)
  have h2 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have h2' : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left (integral_sq_deriv_smoothCutoff_le hα0 hα1) h2)

end MinimizingSecondVariation

end PaperLib.Geometry.GeometricFlow.GeodesicVariation

end
