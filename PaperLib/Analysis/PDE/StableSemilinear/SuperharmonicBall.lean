module

public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Hessian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Superharmonic Ball Gradient L¹ Estimate and Potential Cutoff Helpers

Newtonian-potential gradient `L¹` estimate on concentric Euclidean balls for `C²` superharmonic
functions (`Δ u ≤ 0`) on `EuclideanSpace ℝ (Fin n)` in all dimensions `n ≥ 1`, together with the
shared Newtonian-potential derivative and cutoff-decomposition helpers used for annular estimates:

1. For `n ≥ 3`, `fderiv ℝ u` on a region where a smooth cutoff `η` equals `1` is estimated via the
   Newtonian potential representation of `u * η` and integration by parts.
2. For `n ≥ 1`, `∫ x in ball y (t / 2), ‖fderiv ℝ u x‖ ≤ C * t⁻¹ * ∫ x in ball y t, |u x|` holds
   uniformly in `(y, t)` with `t > 0`; dimensions `n = 1, 2` follow by lifting to `n + 1` via
   `EuclideanSpace.consEquivL`.

## Main declarations

- `TauCeti.PDE.norm_fderiv_le_potential_split`: pointwise gradient bound via Newtonian-potential
  splitting for `C²` superharmonic functions with a smooth cutoff.
- `TauCeti.PDE.exists_setIntegral_norm_fderiv_ball_le_of_laplacian_nonpos`: ball gradient `L¹`
  estimate for `C²` superharmonic functions in all dimensions `n ≥ 1`.
- `TauCeti.PDE.exists_superharmonic_ball_gradient_witness`: active non-vacuity witness on
  `EuclideanSpace ℝ (Fin n)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal RealInnerProductSpace
  Topology

/-! ### 1. Shared Newtonian Potential Derivative & Integration Helpers -/

section Helpers

private lemma volume_singleton_euclideanSpace_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have h0 : volume (closedBall x 0) = 0 := by
    rw [volume.addHaar_closedBall' x le_rfl, finrank_euclideanSpace_fin, zero_pow (by omega),
      ENNReal.ofReal_zero, zero_mul]
  exact measure_mono_null (by simp) h0

private lemma integrableOn_abs_ball {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {y z : EuclideanSpace ℝ (Fin n)} {r R : ℝ} (hsub : closedBall z r ⊆ ball y R)
    (hu : ContDiffOn ℝ 2 u (ball y R)) : IntegrableOn (fun x ↦ |u x|) (ball z r) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall z r)
    (hu.continuousOn.abs.mono hsub)).mono_set ball_subset_closedBall

private lemma integrableOn_norm_fderiv_ball {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {y z : EuclideanSpace ℝ (Fin n)} {r R : ℝ} (hsub : closedBall z r ⊆ ball y R)
    (hu : ContDiffOn ℝ 2 u (ball y R)) :
    IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖) (ball z r) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall z r)
    (((hu.fderiv_of_isOpen (m := 1) isOpen_ball (by norm_num)).continuousOn.mono
      hsub).norm)).mono_set ball_subset_closedBall

private lemma setIntegral_biUnion_le_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (t : Finset ι) {s : ι → Set α} (hs : ∀ i ∈ t, MeasurableSet (s i))
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ ≤ ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.forall_mem_insert, Finset.set_biUnion_insert, Finset.sum_insert hat] at *
    have hU := integrableOn_finset_iUnion.2 hf.2
    have hUm := Finset.measurableSet_biUnion t hs.2
    have hle : ∫ x in s a ∪ ⋃ i ∈ t, s i, f x ∂μ ≤
        ∫ x in s a, f x ∂μ + ∫ x in ⋃ i ∈ t, s i, f x ∂μ := by
      rw [← integral_indicator (hs.1.union hUm), ← integral_indicator hs.1,
        ← integral_indicator hUm, ← integral_add ((integrable_indicator_iff hs.1).2 hf.1)
          ((integrable_indicator_iff hUm).2 hU)]
      refine integral_mono ((integrable_indicator_iff (hs.1.union hUm)).2 (hf.1.union hU))
        (((integrable_indicator_iff hs.1).2 hf.1).add ((integrable_indicator_iff hUm).2 hU))
        fun x ↦ ?_
      by_cases ha : x ∈ s a <;> by_cases ht : x ∈ ⋃ i ∈ t, s i <;> simp [ha, ht, hf_nn x]
    linarith [ih hs.2 hf.2]

/-- Comparison between the Bochner integral of a nonnegative function and its `ENNReal.ofReal`
Lebesgue integral, valid without assuming integrability. -/
theorem ofReal_integral_le_lintegral_ofReal_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le

/-- Tonelli-type bound for nonnegative product kernels supported in `S` in `ℝ≥0∞`. -/
theorem setLIntegral_lintegral_ofReal_mul_le {n : ℕ}
    {A S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {g B : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_m : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) (hg_S : ∀ y, y ∉ S → g y = 0)
    (hK_m : Measurable (Function.uncurry K))
    (hK_bd : ∀ y ∈ S, ∫⁻ x in A, ENNReal.ofReal (K x y) ≤ ENNReal.ofReal (B y)) :
    ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (g y * K x y) ≤ ∫⁻ y in S, ENNReal.ofReal (g y * B y) := by
  have hm_prod : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (g y * K x y)) :=
    ((hg_m.comp measurable_snd).mul hK_m).ennreal_ofReal
  calc ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (g y * K x y)
      = ∫⁻ y, ∫⁻ x in A, ENNReal.ofReal (g y * K x y) :=
        lintegral_lintegral_swap hm_prod.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (g y) * ∫⁻ x in A, ENNReal.ofReal (K x y) := lintegral_congr fun y ↦ by
        simp_rw [ENNReal.ofReal_mul (hg_nn y)]
        exact lintegral_const_mul _
          ((hK_m.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal)
    _ ≤ ∫⁻ y, S.indicator (fun y ↦ ENNReal.ofReal (g y * B y)) y := lintegral_mono fun y ↦ by
        by_cases hy : y ∈ S
        · rw [indicator_of_mem hy, ENNReal.ofReal_mul (hg_nn y)]
          exact mul_le_mul_right (hK_bd y hy) _
        · simp [hg_S y hy, hy]
    _ = ∫⁻ y in S, ENNReal.ofReal (g y * B y) := lintegral_indicator hS _

private lemma fderiv_newtonianKernel_neg (n : ℕ) (hn : n ≠ 2) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (newtonianKernel n) (-x) = -fderiv ℝ (newtonianKernel n) x := by
  rw [fderiv_newtonianKernel n hn (-x), fderiv_newtonianKernel n hn x, norm_neg, map_neg, smul_neg]

/-- Measurability of the Fréchet derivative of `newtonianKernel n` for `n ≠ 2`. -/
theorem measurable_fderiv_newtonianKernel (n : ℕ) (hn : n ≠ 2) :
    Measurable (fderiv ℝ (newtonianKernel n)) := by
  rw [show fderiv ℝ (newtonianKernel n) = fun x : EuclideanSpace ℝ (Fin n) ↦
      (-(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
        ‖x‖ ^ (-(n : ℝ))) • innerSL ℝ x from funext (fderiv_newtonianKernel n hn)]
  fun_prop

private lemma integrableOn_fderiv_newtonianKernel_sub (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Bornology.IsBounded s) :
    IntegrableOn (fun y ↦ fderiv ℝ (newtonianKernel n) (x - y)) s := by
  obtain ⟨R, hR⟩ := hs.subset_ball x
  have hpres : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) volume volume :=
    (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hpre : (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) ⁻¹' closedBall 0 R = closedBall x R := by
    ext y; simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hint := (locallyIntegrable_fderiv_newtonianKernel n).integrableOn_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
  rw [← hpres.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding, hpre] at hint
  exact hint.mono_set (hR.trans ball_subset_closedBall)

private lemma locallyIntegrable_fderiv_newtonianKernel_sub (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    LocallyIntegrable (fun y ↦ fderiv ℝ (newtonianKernel n) (x - y)) volume :=
  locallyIntegrable_iff.2 fun _ hK ↦ integrableOn_fderiv_newtonianKernel_sub n x hK.isBounded

private lemma laplacian_fderiv_apply {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ 3 w) (y v : EuclideanSpace ℝ (Fin n)) :
    Δ (fun z ↦ fderiv ℝ w z v) y = fderiv ℝ (Δ w) y v := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hw2 : ContDiff ℝ 2 (fderiv ℝ w) := hw.fderiv_right (m := 2) (by norm_num)
  have hw1 : ContDiff ℝ 1 (fderiv ℝ w) := hw2.of_le (by norm_num)
  have hΔw : Δ w = fun z ↦ ∑ i, fderiv ℝ (fun z' ↦ fderiv ℝ w z' (b i)) z (b i) :=
    funext fun z ↦ laplacian_eq_sum_fderiv_fderiv_apply b (hw1.differentiable one_ne_zero z)
  have hΔ_diff (i) : DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun z' ↦ fderiv ℝ w z' (b i)) z (b i)) y :=
    (((hw2.clm_apply contDiff_const).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).differentiable one_ne_zero y
  rw [laplacian_eq_sum_fderiv_fderiv_apply b (((hw2.clm_apply contDiff_const).fderiv_right
    (m := 1) (by norm_num)).differentiable one_ne_zero y), hΔw,
    fderiv_fun_sum (fun i _ ↦ hΔ_diff i), sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hF2 : ContDiff ℝ 2 fun z ↦ fderiv ℝ w z (b i) := hw2.clm_apply contDiff_const
  have hF1 := hF2.fderiv_right (m := 1) (by norm_num)
  have heq : (fun z ↦ fderiv ℝ (fun z' ↦ fderiv ℝ w z' v) z (b i)) =
      fun z ↦ fderiv ℝ (fun z' ↦ fderiv ℝ w z' (b i)) z v := funext fun z ↦ by
    rw [fderiv_clm_apply (hw1.differentiable one_ne_zero z) (differentiableAt_const v),
      fderiv_clm_apply (hw1.differentiable one_ne_zero z) (differentiableAt_const (b i))]
    simpa using (hw.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (b i) v
  rw [heq, fderiv_clm_apply (hF1.differentiable one_ne_zero y) (differentiableAt_const v),
    fderiv_clm_apply (hF1.differentiable one_ne_zero y) (differentiableAt_const (b i))]
  simpa using (hF2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (b i) v

private lemma fderiv_apply_eq_integral_of_contDiff_three {n : ℕ} (hn : 3 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ w x v = ∫ y, (-Δ w y) * fderiv ℝ (newtonianKernel n) (x - y) v := by
  have hrep := integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega)
    ((hw.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const)
    (hc.fderiv_apply (𝕜 := ℝ) v) x
  have hibp := integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul
    ((hw.laplacian (m := 1) (by norm_num)).comp (contDiff_id.add contDiff_const))
    (by simpa [Function.comp_def] using hc.laplacian.comp_homeomorph (Homeomorph.addRight x)) v
  have hsub1 : ∫ y, Δ (fun z ↦ fderiv ℝ w z v) y * newtonianKernel n (y - x) =
      ∫ z, fderiv ℝ (fun y ↦ Δ w (y + x)) z v * newtonianKernel n z := by
    rw [← integral_add_right_eq_self _ x]
    exact integral_congr_ae (.of_forall fun z ↦ by
      simp only [add_sub_cancel_right]
      rw [laplacian_fderiv_apply hw (z + x) v, fderiv_comp_add_right x, mul_comm])
  have hsub2 : ∫ z, fderiv ℝ (newtonianKernel n) z v * Δ w (z + x) =
      ∫ y, (-Δ w y) * fderiv ℝ (newtonianKernel n) (x - y) v := by
    rw [← integral_add_right_eq_self _ (-x)]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only
      rw [show y + -x = -(x - y) by abel, fderiv_newtonianKernel_neg n (by omega), neg_apply]
      simp [mul_comm])
  simp_rw [mul_comm (newtonianKernel n _)] at hibp
  change ∫ z, fderiv ℝ (fun y ↦ Δ w (y + x)) z v * newtonianKernel n z =
    -∫ z, fderiv ℝ (newtonianKernel n) z v * Δ w (z + x) at hibp
  change (fun z ↦ fderiv ℝ w z v) x = _; linarith

private lemma fderiv_eq_integral_neg_laplacian_smul {n : ℕ} (hn : 3 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ w x = ∫ y, (-Δ w y) • fderiv ℝ (newtonianKernel n) (x - y) := by
  let dΦ := fderiv ℝ (newtonianKernel n)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hK_int := integrableOn_fderiv_newtonianKernel_sub n x
    (s := closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) isBounded_closedBall
  have hInt : Integrable (fun y ↦ (-Δ w y) • dΦ (x - y)) :=
    (locallyIntegrable_fderiv_newtonianKernel_sub n x).integrable_smul_left_of_hasCompactSupport
      hw.continuous_laplacian.neg hc.laplacian.neg
  ext v; rw [ContinuousLinearMap.integral_apply hInt v]; simp only [smul_apply, smul_eq_mul]
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking one_pos
  have hφ0 := ContDiffBump.tendsto_rOut_shrinking one_pos (c := (0 : EuclideanSpace ℝ (Fin n)))
  let wk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] w
  have hwk_cd (k) : ContDiff ℝ 3 (wk k) :=
    (φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((φ k).contDiff_normed (n := 3)) hw.continuous.locallyIntegrable
  have hwk_cs (k) : HasCompactSupport (wk k) := (φ k).hasCompactSupport_normed.convolution _ hc
  have hwk_supp (k) : tsupport (wk k) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) :=
    (ContDiffBump.tsupport_normed_convolution_subset (φ k)).trans fun z ⟨a, ha, b, hb, hz⟩ ↦ by
      rw [← hz, mem_closedBall_zero_iff]
      have ha' : ‖a‖ ≤ 1 := (mem_closedBall_zero_iff.1 ha).trans
        (by simpa [φ] using inv_le_one_of_one_le₀ (by linarith))
      linarith [norm_add_le a b, mem_closedBall_zero_iff.1 (hR hb)]
  have hLHS : Tendsto (fun k ↦ fderiv ℝ (wk k) x v) atTop (𝓝 (fderiv ℝ w x v)) := by
    have hconv (k) : fderiv ℝ (wk k) x v =
        ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] fun z ↦ fderiv ℝ w z v) x := by
      have hloc := (φ k).integrable_normed (μ := volume) |>.locallyIntegrable
      rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hloc (hw.of_le (by norm_num)) x).fderiv,
        convolution_precompR_apply (lsmul ℝ ℝ) hloc (hc.fderiv ℝ)
          (hw.continuous_fderiv (by norm_num)) x v]
    simpa only [hconv] using ContDiffBump.convolution_tendsto_right_of_continuous hφ0
      ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const) x
  have hΔ_unif : TendstoUniformly (fun k ↦ Δ (wk k)) (Δ w) atTop := by
    have hΔwk (k) : Δ (wk k) = (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] Δ w :=
      hc.laplacian_convolution_right (lsmul ℝ ℝ) (φ k).integrable_normed.locallyIntegrable hw
    simpa only [hΔwk] using ContDiffBump.tendstoUniformly_normed_convolution hφ0
      (hc.laplacian.uniformContinuous_of_continuous hw.continuous_laplacian)
  have hRHS : Tendsto (fun k ↦ ∫ y, (-Δ (wk k) y) * dΦ (x - y) v)
      atTop (𝓝 (∫ y, (-Δ w y) * dΦ (x - y) v)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let I_K := ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1), ‖dΦ (x - y) v‖
    have hIK_nn : 0 ≤ I_K := integral_nonneg fun _ ↦ norm_nonneg _
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 hΔ_unif (ε / (I_K + 1)) (by positivity))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hi1 : Integrable (fun y ↦ (-Δ (wk k) y) * dΦ (x - y) v) :=
      (((locallyIntegrable_fderiv_newtonianKernel_sub n x).integrable_smul_left_of_hasCompactSupport
        ((hwk_cd k).of_le (by norm_num)).continuous_laplacian.neg
        (hwk_cs k).laplacian.neg).apply_continuousLinearMap v).congr (.of_forall fun _ ↦ by
          dsimp only; simp [dΦ, smul_eq_mul])
    have hi2 : Integrable (fun y ↦ (-Δ w y) * dΦ (x - y) v) :=
      (hInt.apply_continuousLinearMap v).congr (.of_forall fun _ ↦ by
        dsimp only; simp [dΦ, smul_eq_mul])
    have h_diff_eq : (∫ y, (-Δ (wk k) y) * dΦ (x - y) v) - (∫ y, (-Δ w y) * dΦ (x - y) v) =
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1),
          (Δ w y - Δ (wk k) y) * dΦ (x - y) v := by
      rw [← integral_sub hi1 hi2]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm.trans
        (setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ by ring)
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hwk_supp k (tsupport_laplacian_subset _ h)),
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (closedBall_subset_closedBall
          (by linarith) (hR (tsupport_laplacian_subset _ h)))]; simp
    rw [Real.dist_eq, h_diff_eq]
    have hmono : IntegrableOn (fun y ↦ ‖(Δ w y - Δ (wk k) y) * dΦ (x - y) v‖)
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :=
      ((hi2.sub hi1).norm.integrableOn (s := closedBall 0 (R + 1))).congr_fun (fun y _ ↦ by
        simp only [Pi.sub_apply]
        rw [show -Δ w y * dΦ (x - y) v - -Δ (wk k) y * dΦ (x - y) v =
          -((Δ w y - Δ (wk k) y) * dΦ (x - y) v) by ring, norm_neg]) measurableSet_closedBall
    calc ‖∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1),
            (Δ w y - Δ (wk k) y) * dΦ (x - y) v‖
        ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1),
            ‖(Δ w y - Δ (wk k) y) * dΦ (x - y) v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1),
            (ε / (I_K + 1)) * ‖dΦ (x - y) v‖ :=
          setIntegral_mono_on hmono ((hK_int.apply_continuousLinearMap v).norm.const_mul _)
            measurableSet_closedBall fun y _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hN k hk y).le)
                (norm_nonneg _)
      _ = (ε / (I_K + 1)) * I_K := integral_const_mul _ _
      _ < ε := by rw [mul_comm, mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  exact tendsto_nhds_unique hLHS (hRHS.congr fun k ↦
    (fderiv_apply_eq_integral_of_contDiff_three hn (hwk_cd k) (hwk_cs k) x v).symm)

/-- Comparison between the second Fréchet derivative norm and the Fréchet derivative of the
gradient of a `C²` scalar function on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_fderiv_fderiv_le_gradient {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ ‖fderiv ℝ (∇ ψ) x‖ := by
  let L := (toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap
  have hlin : fderiv ℝ ψ = L ∘ (∇ ψ) := funext fun y ↦ by simp [L, toDual_gradient]
  have hfd : fderiv ℝ (fderiv ℝ ψ) x = L.comp (fderiv ℝ (∇ ψ) x) := by
    rw [hlin]
    exact (L.hasFDerivAt.comp x
      (((hψ.gradient_right (m := 1) le_rfl).differentiable one_ne_zero) x).hasFDerivAt).fderiv
  rw [hfd]
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (opNorm_le_bound _ zero_le_one fun v ↦ by simp [L]))

private lemma norm_fderiv_fderiv_newtonianKernel_sub_le {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) (v : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fun z ↦ fderiv ℝ (newtonianKernel n) (x - z) v) y‖ ≤
      ((n : ℝ) + 1) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖x - y‖ ^ (-(n : ℝ)) * ‖v‖ := by
  have hdG : DifferentiableAt ℝ (fderiv ℝ (newtonianKernel n)) (x - y) :=
    ((contDiffAt_newtonianKernel n (sub_ne_zero.2 hxy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ (newtonianKernel n) (x - z))
      (-(fderiv ℝ (fderiv ℝ (newtonianKernel n)) (x - y))) y := by
    simpa [Function.comp_def] using (hdG.hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).congr_fderiv (by ext a b; simp)
  have hfd : HasFDerivAt (fun z ↦ fderiv ℝ (newtonianKernel n) (x - z) v)
      (-(fderiv ℝ (fderiv ℝ (newtonianKernel n)) (x - y)).flip v) y := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hcomp).congr_fderiv (by ext a; simp)
  rw [hfd.fderiv, norm_neg]
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hhess : fderiv ℝ (fderiv ℝ (newtonianKernel n)) (x - y) w v =
      iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![w, v] := by
    rw [iteratedFDeriv_two_apply]; rfl
  simp only [ContinuousLinearMap.flip_apply, hhess]
  have hle := (iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y)).le_opNorm ![w, v]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_right
    (norm_iteratedFDeriv_two_newtonianKernel_le (x - y))
    (by positivity)).trans_eq (by ring))

private lemma continuous_mul_of_continuousOn_tsupport {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {g f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgs : tsupport g ⊆ U) (hf : ContinuousOn f U) :
    Continuous (fun y ↦ g y * f y) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases hy : y ∈ U
  · exact hg.continuousAt.mul (hf.continuousAt (hU.mem_nhds hy))
  · exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) y).congr
      (Filter.Eventually.mono ((isClosed_tsupport g).isOpen_compl.mem_nhds fun h ↦ hy (hgs h))
        fun z hz ↦ (by simp [image_eq_zero_of_notMem_tsupport hz] : (0 : ℝ) = g z * f z))

private lemma continuous_inner_gradient_of_continuousOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {η u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hηs : tsupport η ⊆ U) (hu : ContDiffOn ℝ 2 u U) :
    Continuous (fun y ↦ ⟪∇ η y, ∇ u y⟫_ℝ) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases hy : y ∈ U
  · have hgu : ContinuousOn (∇ u) U :=
      (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
        (hu.fderiv_of_isOpen (m := 1) hU (by norm_num)).continuousOn
    exact (hη.continuous_gradient one_ne_zero).continuousAt.inner
      (hgu.continuousAt (hU.mem_nhds hy))
  · exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) y).congr
      (Filter.Eventually.mono
        ((isClosed_tsupport η).isOpen_compl.mem_nhds fun h ↦ hy (hηs h)) fun z hz ↦ (by
          simp [gradient, (notMem_tsupport_iff_eventuallyEq.1 hz).fderiv_eq] :
            (0 : ℝ) = ⟪∇ η z, ∇ u z⟫_ℝ))

/-- Integrability of `|u y|` against the second-order cutoff-Newtonian kernel on `S` when the
kernel is uniformly bounded on `S`. -/
theorem integrableOn_abs_mul_cutoffKernel {n : ℕ} (hn : n ≠ 2)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {η u : EuclideanSpace ℝ (Fin n) → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hu_int : IntegrableOn (fun y ↦ |u y|) S) {x : EuclideanSpace ℝ (Fin n)} {C_H C_bd : ℝ}
    (hC_H : 0 ≤ C_H)
    (hle : ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
        ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ))) ≤ C_bd) :
    IntegrableOn (fun y ↦ |u y| *
      (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
        ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ))))) S := by
  have hm1 : Measurable fun y ↦ ‖fderiv ℝ (fderiv ℝ η) y‖ :=
    ((hη_cd.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero).measurable.norm
  have hm2 : Measurable fun y ↦ ‖fderiv ℝ (newtonianKernel n) (x - y)‖ :=
    ((measurable_fderiv_newtonianKernel n hn).comp (measurable_const.sub measurable_id)).norm
  have hm3 : Measurable fun y ↦ ‖fderiv ℝ η y‖ :=
    (hη_cd.continuous_fderiv (by simp)).measurable.norm
  refine (hu_int.const_mul C_bd).mono' (hu_int.aestronglyMeasurable.mul
    (((hm1.mul hm2).add (hm3.mul (measurable_const.mul (by fun_prop)))).aestronglyMeasurable))
    ((ae_restrict_iff' hS).2 (.of_forall fun y hy ↦ ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
  exact (mul_le_mul_of_nonneg_left (hle y hy) (abs_nonneg _)).trans_eq (mul_comm _ _)

private lemma norm_integral_inner_gradient_smul_fderiv_newtonianKernel_le {n : ℕ} (hn : 3 ≤ n)
    {U S : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hS : MeasurableSet S)
    {η u : EuclideanSpace ℝ (Fin n) → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ U) (hη_S : tsupport (fderiv ℝ η) ⊆ S) (hu : ContDiffOn ℝ 2 u U)
    (hu_int : IntegrableOn (fun y ↦ |u y|) S) {x : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hd : 0 < d) (hdist : ∀ y ∈ S, d ≤ ‖x - y‖) :
    ‖∫ y, (-2 * ⟪∇ η y, ∇ u y⟫_ℝ) • fderiv ℝ (newtonianKernel n) (x - y)‖ ≤
      2 * (n : ℝ) ^ 2 * ∫ y in S, |u y| *
        (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
         ‖fderiv ℝ η y‖ * (((n : ℝ) + 1) *
           ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
           ‖x - y‖ ^ (-(n : ℝ)))) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  let dΦ := fderiv ℝ (newtonianKernel n)
  let C_H : ℝ := ((n : ℝ) + 1) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  let K : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ‖fderiv ℝ (fderiv ℝ η) y‖ * ‖dΦ (x - y)‖ + ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ)))
  let g₃ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -(2 * ⟪∇ η y, ∇ u y⟫_ℝ)
  have hg₃_cont : Continuous g₃ := (continuous_const.mul (continuous_inner_gradient_of_continuousOn
    hU (hη_cd.of_le (by simp)) hη_supp hu)).neg
  have hg₃_cs : HasCompactSupport g₃ :=
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun y hy ↦ by
      by_contra hnot
      exact hy (by simp [g₃, gradient, (notMem_tsupport_iff_eventuallyEq.1 hnot).fderiv_eq])
  have hg₃_int := (locallyIntegrable_fderiv_newtonianKernel_sub n
    x).integrable_smul_left_of_hasCompactSupport hg₃_cont hg₃_cs
  let J := ∫ y, (-2 * ⟪∇ η y, ∇ u y⟫_ℝ) • dΦ (x - y)
  have hJ_norm : ‖J‖ ≤ ∑ j, |J (b j)| :=
    opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ by
      rw [Real.norm_eq_abs, show J v = ∑ j, ⟪b j, v⟫_ℝ * J (b j) by
        conv_lhs => rw [← b.sum_repr' v, map_sum]; simp [smul_eq_mul]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [← Finset.mul_sum, mul_comm]))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm (b j) v).trans_eq (by
        simp [b.orthonormal.norm_eq_one j])) (abs_nonneg _)
  have hη_cd2 : ContDiff ℝ 2 η := hη_cd.of_le (by norm_num)
  have hη_cd1 : ContDiff ℝ 1 η := hη_cd2.of_le (by norm_num)
  have hK_int : IntegrableOn (fun y ↦ |u y| * K y) S := by
    have hcont1 : Continuous fun y ↦ ‖fderiv ℝ η y‖ :=
      (hη_cd1.continuous_fderiv one_ne_zero).norm
    have hcont2 : Continuous fun y ↦ ‖fderiv ℝ (fderiv ℝ η) y‖ :=
      ((hη_cd2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).norm
    obtain ⟨M₁, hM₁⟩ := (hη_cs.isCompact.image hcont1).bddAbove
    obtain ⟨M₂, hM₂⟩ := (hη_cs.isCompact.image hcont2).bddAbove
    have hbd1 (y) : ‖fderiv ℝ η y‖ ≤ max M₁ 0 := by
      by_cases hy : y ∈ tsupport η
      · exact (hM₁ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
      · simp [(notMem_tsupport_iff_eventuallyEq.1 hy).fderiv_eq]
    have hbd2 (y) : ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ max M₂ 0 := by
      by_cases hy : y ∈ tsupport η
      · exact (hM₂ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
      · simp [(notMem_tsupport_iff_eventuallyEq.1 hy).fderiv.fderiv_eq]
    exact integrableOn_abs_mul_cutoffKernel (by omega) hS hη_cd hu_int (by positivity) fun y hy ↦
      add_le_add (mul_le_mul (hbd2 y) (norm_fderiv_newtonianKernel_le n (by omega) hd
          (hdist y hy)) (norm_nonneg _) (le_max_right _ _))
        (mul_le_mul (hbd1 y) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd
          (hdist y hy) (neg_nonpos.2 (Nat.cast_nonneg n))) (by positivity)) (by positivity)
          (le_max_right _ _))
  have hJ_comp (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
      |J (b j)| ≤ 2 * (n : ℝ) * ∫ y in S, |u y| * K y := by
    have hJ_eq : J (b j) = ∑ i, (-2) * ∫ y, (fderiv ℝ η y (b i) * dΦ (x - y) (b j)) *
        fderiv ℝ u y (b i) := by
      rw [show J = ∫ y, g₃ y • dΦ (x - y) from integral_congr_ae (.of_forall fun y ↦ by simp [g₃]),
        ContinuousLinearMap.integral_apply hg₃_int (b j)]
      have hsumm (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) : Integrable (fun y ↦
          (-2) * (fderiv ℝ η y (b i) * dΦ (x - y) (b j) * fderiv ℝ u y (b i))) := by
        have hcont : Continuous fun y ↦ fderiv ℝ η y (b i) * fderiv ℝ u y (b i) :=
          continuous_mul_of_continuousOn_tsupport hU
            ((hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
            ((tsupport_comp_subset (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (b i))
              (by simp) (fderiv ℝ η)).trans ((tsupport_fderiv_subset ℝ).trans hη_supp))
            ((hu.fderiv_of_isOpen (m := 1) hU (by norm_num)).continuousOn.clm_apply
              continuousOn_const)
        have hsupp : HasCompactSupport fun y ↦ fderiv ℝ η y (b i) * fderiv ℝ u y (b i) :=
          ((hη_cs.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (b i))
            rfl).mul_right
        exact (((locallyIntegrable_fderiv_newtonianKernel_sub n
          x).integrable_smul_left_of_hasCompactSupport hcont hsupp).apply_continuousLinearMap
          (b j) |>.const_mul (-2)).congr (.of_forall fun y ↦ by dsimp only; simp; ring)
      have hsum_eq : (fun y ↦ (g₃ y • dΦ (x - y)) (b j)) =
          fun y ↦ ∑ i, (-2) * ((fderiv ℝ η y (b i) * dΦ (x - y) (b j)) *
            fderiv ℝ u y (b i)) := funext fun y ↦ by
        have hinner : ⟪∇ η y, ∇ u y⟫_ℝ = ∑ i, fderiv ℝ η y (b i) * fderiv ℝ u y (b i) := by
          rw [← b.sum_inner_mul_inner (∇ η y) (∇ u y)]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [inner_gradient_left, real_inner_comm (∇ u y), inner_gradient_left]
        simp only [smul_apply, smul_eq_mul, g₃, hinner, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq, integral_finsetSum _ fun i _ ↦ hsumm i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_const_mul]
    have h_term_i (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
        |∫ y, (fderiv ℝ η y (b i) * dΦ (x - y) (b j)) * fderiv ℝ u y (b i)| ≤
          ∫ y in S, |u y| * K y := by
      let ψ y := fderiv ℝ η y (b i) * dΦ (x - y) (b j)
      have hψ_cd : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.2 fun y ↦ by
        by_cases hy : y ∈ tsupport (fderiv ℝ η)
        · have hne : x - y ≠ 0 := norm_pos_iff.1 (hd.trans_le (hdist y (hη_S hy)))
          exact (((hη_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply
            contDiff_const).contDiffAt).mul ((((contDiffAt_newtonianKernel n hne).fderiv_right
              (m := 1) (by norm_num)).comp y (contDiffAt_const.sub contDiffAt_id)).clm_apply
                contDiffAt_const)
        · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.Eventually.mono
            ((isClosed_tsupport (fderiv ℝ η)).isOpen_compl.mem_nhds hy)
            fun z hz ↦ by simp [ψ, image_eq_zero_of_notMem_tsupport hz])
      have hψ_cs : HasCompactSupport ψ := ((hη_cs.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (b i)) rfl).mul_right
      have hψ_tsupp : tsupport ψ ⊆ U := tsupport_mul_subset_left.trans
        ((tsupport_comp_subset (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (b i))
          (by simp) (fderiv ℝ η)).trans ((tsupport_fderiv_subset ℝ).trans hη_supp))
      obtain ⟨L, hL⟩ := hψ_cd.lipschitzWith_of_hasCompactSupport hψ_cs one_ne_zero
      have hibp := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) hU
        (hu.of_le (by norm_num)) hL hψ_cs hψ_tsupp (b i)
      rw [show (∫ y, lineDeriv ℝ ψ y (b i) * u y) = ∫ y, fderiv ℝ ψ y (b i) * u y from
        integral_congr_ae (.of_forall fun y ↦ by
          dsimp only; rw [(hψ_cd.differentiable one_ne_zero y).lineDeriv_eq_fderiv])] at hibp
      have hibp' : ∫ y, ψ y * fderiv ℝ u y (b i) = -∫ y, fderiv ℝ ψ y (b i) * u y := by linarith
      have hψ'_bd (y : EuclideanSpace ℝ (Fin n)) :
          |fderiv ℝ ψ y (b i) * u y| ≤ S.indicator (fun z ↦ |u z| * K z) y := by
        by_cases hyS : y ∈ S
        · rw [indicator_of_mem hyS, abs_mul]
          have hxy : x ≠ y := sub_ne_zero.1 (norm_pos_iff.1 (hd.trans_le (hdist y hyS)))
          have hd1 := ((hη_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply
            (contDiff_const (c := b i))).differentiable one_ne_zero y
          have hd2 := (((contDiffAt_newtonianKernel n (sub_ne_zero.2 hxy)).fderiv_right (m := 1)
            (by norm_num)).comp y (contDiffAt_const.sub contDiffAt_id) |>.clm_apply
              (contDiffAt_const (c := b j))).differentiableAt one_ne_zero
          rw [show ψ = (fun z ↦ fderiv ℝ η z (b i)) *
                fun z ↦ (dΦ ∘ (x - ·)) z (b j) from rfl,
            (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply,
            smul_eq_mul, smul_eq_mul]
          have hb1 : |fderiv ℝ (fun z ↦ fderiv ℝ η z (b i)) y (b i)| ≤
              ‖fderiv ℝ (fderiv ℝ η) y‖ := by
            rw [fderiv_clm_apply ((hη_cd2.fderiv_right (m := 1) (by norm_num)).differentiable
              one_ne_zero y) (differentiableAt_const (b i))]
            simp only [fderiv_const_apply, comp_zero, zero_add, flip_apply]
            exact ((fderiv ℝ (fderiv ℝ η) y (b i)).le_opNorm (b i)).trans
              ((mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ η) y).le_opNorm (b i))
                (norm_nonneg (b i))).trans_eq (by simp [b.orthonormal.norm_eq_one i]))
          have hb2 : |dΦ (x - y) (b j)| ≤ ‖dΦ (x - y)‖ :=
            ((dΦ (x - y)).le_opNorm (b j)).trans_eq (by simp [b.orthonormal.norm_eq_one j])
          have hb3 : |fderiv ℝ η y (b i)| ≤ ‖fderiv ℝ η y‖ :=
            ((fderiv ℝ η y).le_opNorm (b i)).trans_eq (by simp [b.orthonormal.norm_eq_one i])
          have hb4 : |fderiv ℝ (fun z ↦ dΦ (x - z) (b j)) y (b i)| ≤
              C_H * ‖x - y‖ ^ (-(n : ℝ)) := by
            have hle := norm_fderiv_fderiv_newtonianKernel_sub_le (n := n) hxy (b j)
            rw [b.orthonormal.norm_eq_one j, mul_one] at hle
            have hstep : |fderiv ℝ (fun z ↦ dΦ (x - z) (b j)) y (b i)| ≤
                ‖fderiv ℝ (fun z ↦ dΦ (x - z) (b j)) y‖ := by
              simpa [Real.norm_eq_abs, b.orthonormal.norm_eq_one i] using
                (fderiv ℝ (fun z ↦ dΦ (x - z) (b j)) y).le_opNorm (b i)
            exact hstep.trans hle
          have h_comb : |fderiv ℝ η y (b i) * fderiv ℝ (fun z ↦ dΦ (x - z) (b j)) y (b i) +
              dΦ (x - y) (b j) * fderiv ℝ (fun z ↦ fderiv ℝ η z (b i)) y (b i)| ≤ K y := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, add_comm]
            exact add_le_add ((mul_le_mul hb2 hb1 (abs_nonneg _) (norm_nonneg _)).trans_eq
              (mul_comm _ _)) (mul_le_mul hb3 hb4 (abs_nonneg _) (norm_nonneg _))
          exact (mul_le_mul_of_nonneg_right h_comb (abs_nonneg _)).trans_eq (mul_comm _ _)
        · rw [indicator_of_notMem hyS]
          have hzero : ψ =ᶠ[𝓝 y] 0 := Filter.Eventually.mono
            ((isClosed_tsupport (fderiv ℝ η)).isOpen_compl.mem_nhds fun h ↦ hyS (hη_S h))
            fun z hz ↦ by simp [ψ, image_eq_zero_of_notMem_tsupport hz]
          simp [hzero.fderiv_eq]
      have hi_rhs := (integrable_indicator_iff hS).2 hK_int
      have hi_lhs : Integrable (fun y ↦ |fderiv ℝ ψ y (b i) * u y|) := by
        refine hi_rhs.mono' ?_ (.of_forall fun y ↦ by simpa using hψ'_bd y)
        rw [show (fun y ↦ |fderiv ℝ ψ y (b i) * u y|) =
            fun y ↦ |fderiv ℝ ψ y (b i) * U.indicator u y| from funext fun y ↦ by
          by_cases hyU : y ∈ U <;> simp [hyU]
          simp [(notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hyU (hψ_tsupp h)).fderiv_eq]]
        exact continuous_abs.comp_aestronglyMeasurable
          (((hψ_cd.continuous_fderiv one_ne_zero).clm_apply
            continuous_const).aestronglyMeasurable.mul
            ((aestronglyMeasurable_indicator_iff hU.measurableSet).2
              (hu.continuousOn.aestronglyMeasurable hU.measurableSet)))
      calc |∫ y, ψ y * fderiv ℝ u y (b i)|
          = |∫ y, fderiv ℝ ψ y (b i) * u y| := by rw [hibp', abs_neg]
        _ ≤ ∫ y, |fderiv ℝ ψ y (b i) * u y| := abs_integral_le_integral_abs
        _ ≤ ∫ y, S.indicator (fun z ↦ |u z| * K z) y := integral_mono hi_lhs hi_rhs hψ'_bd
        _ = ∫ y in S, |u y| * K y := integral_indicator hS
    rw [hJ_eq]
    calc |∑ i, (-2) * ∫ y, (fderiv ℝ η y (b i) * dΦ (x - y) (b j)) * fderiv ℝ u y (b i)|
        ≤ ∑ i, 2 * ∫ y in S, |u y| * K y := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ by
            simpa [abs_mul] using mul_le_mul_of_nonneg_left (h_term_i i) zero_le_two)
      _ = 2 * (n : ℝ) * ∫ y in S, |u y| * K y := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc ‖J‖ ≤ ∑ j, |J (b j)| := hJ_norm
    _ ≤ ∑ _j, 2 * (n : ℝ) * ∫ y in S, |u y| * K y := Finset.sum_le_sum fun j _ ↦ hJ_comp j
    _ = 2 * (n : ℝ) ^ 2 * ∫ y in S, |u y| * K y := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Pointwise Newtonian-potential gradient split for a `C²` superharmonic function `u` on `U`
multiplied by a smooth compactly supported cutoff `η` equal to `1` near `A`. -/
theorem norm_fderiv_le_potential_split {n : ℕ} (hn : 3 ≤ n)
    {U A S : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hS : MeasurableSet S)
    {η u : EuclideanSpace ℝ (Fin n) → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_cs : HasCompactSupport η) (hη_supp : tsupport η ⊆ U)
    (hη_one : ∀ x ∈ A, η =ᶠ[𝓝 x] 1) (hΔη_S : ∀ y, y ∉ S → Δ η y = 0)
    (hfdη_S : tsupport (fderiv ℝ η) ⊆ S) (hu : ContDiffOn ℝ 2 u U) (hΔu : ∀ x ∈ U, Δ u x ≤ 0)
    (hu_int_S : IntegrableOn (fun y ↦ |u y|) S) {d : ℝ} (hd : 0 < d)
    (hdist : ∀ x ∈ A, ∀ y ∈ S, d ≤ ‖x - y‖) :
    ∀ x ∈ A, ‖fderiv ℝ u x‖ ≤
      (∫ y, (η y * (-Δ u y)) * ‖fderiv ℝ (newtonianKernel n) (x - y)‖) +
      (∫ y in S, |u y| * |Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖) +
      2 * (n : ℝ) ^ 2 * ∫ y in S, |u y| *
        (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
         ‖fderiv ℝ η y‖ * (((n : ℝ) + 1) *
           ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
           ‖x - y‖ ^ (-(n : ℝ)))) := by
  let dΦ := fderiv ℝ (newtonianKernel n)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ η y * u y
  have hw_cd : ContDiff ℝ 2 w := by
    simpa [w, mul_comm] using (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right
      (hu.of_le (by simp)) (hη_cd.contDiffOn.of_le (by simp)) hU hη_supp
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ η y * (-Δ u y)
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -(u y * Δ η y)
  let g₃ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -(2 * ⟪∇ η y, ∇ u y⟫_ℝ)
  have hg₁_nn (y) : 0 ≤ g₁ y := by
    by_cases hy : y ∈ U
    · exact mul_nonneg (hη_nn y) (neg_nonneg.2 (hΔu y hy))
    · simp [g₁, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_supp h)]
  have hg₁_cont : Continuous g₁ := continuous_mul_of_continuousOn_tsupport hU hη_cd.continuous
    hη_supp (hu.continuousOn_laplacian hU).neg
  have hg₂_cont : Continuous g₂ :=
    (continuous_mul_of_continuousOn_tsupport hU (hη_cd.of_le (by simp)).continuous_laplacian
      ((tsupport_laplacian_subset η).trans hη_supp) hu.continuousOn).neg.congr fun y ↦ by
      simp [g₂, mul_comm]
  have hg₃_cont : Continuous g₃ := (continuous_const.mul
    (continuous_inner_gradient_of_continuousOn hU (hη_cd.of_le (by simp)) hη_supp hu)).neg
  have hg₃_cs : HasCompactSupport g₃ :=
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun y hy ↦ by
      by_contra hnot
      exact hy (by simp [g₃, gradient, (notMem_tsupport_iff_eventuallyEq.1 hnot).fderiv_eq])
  have h_decomp (y) : -Δ w y = g₁ y + g₂ y + g₃ y := by
    by_cases hy : y ∈ U
    · have hleib := ((hη_cd.of_le (by simp)).contDiffAt (x := y)).laplacian_fun_mul
        (hu.contDiffAt (hU.mem_nhds hy))
      change Δ w y = _ at hleib; dsimp only [g₁, g₂, g₃]; linarith
    · have hη0 : η =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hy (hη_supp h)
      have hw0 : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        hη0.mono fun z (hz : η z = 0) ↦ by simp [w, hz]
      have hΔw0 : Δ w y = 0 := by
        rw [(laplacian_congr_nhds hw0).eq_of_nhds, laplacian_const (c := (0 : ℝ)), Pi.zero_apply]
      have hΔη0 : Δ η y = 0 := by
        rw [(laplacian_congr_nhds hη0).eq_of_nhds, laplacian_const (c := (0 : ℝ)), Pi.zero_apply]
      have hgη0 : ∇ η y = 0 := by rw [gradient, hη0.fderiv_eq]; simp
      simp [g₁, g₂, g₃, hΔw0, hΔη0, hgη0, hη0.self_of_nhds]
  intro x hxA
  have hi (g : EuclideanSpace ℝ (Fin n) → ℝ) (hc : Continuous g) (hs : HasCompactSupport g) :=
    (locallyIntegrable_fderiv_newtonianKernel_sub n x).integrable_smul_left_of_hasCompactSupport
      hc hs
  have hfd_eq : fderiv ℝ u x = fderiv ℝ w x := Filter.EventuallyEq.fderiv_eq
    ((hη_one x hxA).mono fun z (hz : η z = 1) ↦ show u z = w z by simp [w, hz])
  have hsum : fderiv ℝ w x = (∫ y, g₁ y • dΦ (x - y)) +
      (∫ y, g₂ y • dΦ (x - y)) + ∫ y, g₃ y • dΦ (x - y) := by
    rw [fderiv_eq_integral_neg_laplacian_smul hn hw_cd hη_cs.mul_right x,
      show (fun y ↦ (-Δ w y) • dΦ (x - y)) = ((fun y ↦ g₁ y • dΦ (x - y)) +
        fun y ↦ g₂ y • dΦ (x - y)) + fun y ↦ g₃ y • dΦ (x - y) from
        funext fun y ↦ by simp [h_decomp, add_smul]]
    exact (integral_add ((hi g₁ hg₁_cont hη_cs.mul_right).add
      (hi g₂ hg₂_cont hη_cs.laplacian.mul_left.neg)) (hi g₃ hg₃_cont hg₃_cs)).trans
      (congrArg (· + _) (integral_add (hi g₁ hg₁_cont hη_cs.mul_right)
        (hi g₂ hg₂_cont hη_cs.laplacian.mul_left.neg)))
  have hT₁ : ‖∫ y, g₁ y • dΦ (x - y)‖ ≤ ∫ y, g₁ y * ‖dΦ (x - y)‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg₁_nn y)]))
  have hT₂ : ‖∫ y, g₂ y • dΦ (x - y)‖ ≤ ∫ y in S, |u y| * |Δ η y| * ‖dΦ (x - y)‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [g₂, hΔη_S y hy]]
    exact setIntegral_congr_fun hS fun y _ ↦ by rw [norm_smul, Real.norm_eq_abs]; simp [g₂, abs_mul]
  have hT₃ := norm_integral_inner_gradient_smul_fderiv_newtonianKernel_le hn hU hS hη_cd hη_cs
    hη_supp hfdη_S hu hu_int_S hd (hdist x hxA)
  calc ‖fderiv ℝ u x‖
      ≤ ‖∫ y, g₁ y • dΦ (x - y)‖ + ‖∫ y, g₂ y • dΦ (x - y)‖ + ‖∫ y, g₃ y • dΦ (x - y)‖ := by
        rw [hfd_eq, hsum]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hT₁ hT₂) (by simpa [g₃, neg_mul] using hT₃)

end Helpers

/-! ### 2. Superharmonic Ball Gradient L¹ Estimate -/

section BallEstimate

private lemma exists_cutoff_unitBall_bounds (n : ℕ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∃ η : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧ EqOn η 1 (closedBall 0 (3 / 4)) ∧
        HasCompactSupport η ∧ tsupport η ⊆ ball 0 1 ∧
        (∀ x, ‖fderiv ℝ η x‖ ≤ M₁) ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ M₂ := by
  obtain ⟨c, hc0, hc⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_ts, hη_grad, hη_hess⟩ :=
    hc 0 (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 7 / 8)
  refine ⟨c / (7 / 8 - 3 / 4), c / (7 / 8 - 3 / 4) ^ 2, by positivity, by positivity,
    η, hη_cd, fun x ↦ hη_rng (mem_range_self x), hη_one,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (7 / 8))
      ((subset_tsupport η).trans hη_ts),
    hη_ts.trans (closedBall_subset_ball (by norm_num)), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← norm_gradient_eq_norm_fderiv]; exact hη_grad x
  · exact (norm_fderiv_fderiv_le_gradient (hη_cd.of_le (by simp)) x).trans (hη_hess x)

private lemma exists_setIntegral_norm_fderiv_ball_half_le_unit {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 2) → (∀ x ∈ ball 0 2, Δ u x ≤ 0) →
        ∫ x in ball 0 (1 / 2), ‖fderiv ℝ u x‖ ≤ C * ∫ x in ball 0 1, |u x| := by
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, η, hη_cd, hη_rng, hη_one, hη_cs, hη_tsupp, hM₁, hM₂⟩ :=
    exists_cutoff_unitBall_bounds n
  have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    volume_real_unitBall_pos n
  let C₀ : ℝ := ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  let V_half : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
  let K₁ : ℝ := C₀ * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * 2)
  let C_T1 : ℝ := K₁ * ((n : ℝ) * M₂)
  let C_H : ℝ := ((n : ℝ) + 1) * C₀
  let c₂ : ℝ := C₀ * (1 / 4 : ℝ) ^ (1 - (n : ℝ)) * ((n : ℝ) * M₂)
  let c₃ : ℝ := M₂ * (C₀ * (1 / 4 : ℝ) ^ (1 - (n : ℝ))) + M₁ * (C_H * (1 / 4 : ℝ) ^ (-(n : ℝ)))
  let B₂₃_pt : ℝ := c₂ + 2 * (n : ℝ) ^ 2 * c₃
  let C : ℝ := C_T1 + V_half * B₂₃_pt + 1
  refine ⟨C, by positivity, fun u hu hΔu ↦ ?_⟩
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ η y * (-Δ u y)
  have hg₁_nonneg : ∀ y, 0 ≤ g₁ y := fun y ↦ by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · exact mul_nonneg (hη_rng y).1 (neg_nonneg.2 (hΔu y (ball_subset_ball (by norm_num) hy)))
    · simp [g₁, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_tsupp h)]
  have hg₁_cont : Continuous g₁ := continuous_mul_of_continuousOn_tsupport isOpen_ball
    hη_cd.continuous (hη_tsupp.trans (ball_subset_ball (by norm_num)))
    (hu.continuousOn_laplacian isOpen_ball).neg
  have hΔη_bd (y) : |Δ η y| ≤ (n : ℝ) * M₂ := by
    simpa [finrank_euclideanSpace_fin] using
      (norm_laplacian_le η y).trans (mul_le_mul_of_nonneg_left (hM₂ y) (Nat.cast_nonneg _))
  let S : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 \ ball 0 (3 / 4)
  have hS_meas : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hΔη_S : ∀ y, y ∉ S → Δ η y = 0 := fun y hy ↦ by
    by_cases hy1 : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · have hη1 : η =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds (by by_contra h; exact hy ⟨hy1, h⟩ :
          y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4))] with z hz
        exact hη_one (ball_subset_closedBall hz)
      rw [(laplacian_congr_nhds hη1).eq_of_nhds, laplacian_const]; simp
    · exact image_eq_zero_of_notMem_tsupport fun h ↦ hy1 (hη_tsupp (tsupport_laplacian_subset η h))
  have hfdη_S : tsupport (fderiv ℝ η) ⊆ S := by
    have hsub : Function.support (fderiv ℝ η) ⊆
        tsupport η ∩ (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4))ᶜ := fun y hy ↦ by
      refine ⟨tsupport_fderiv_subset ℝ (subset_tsupport _ hy), fun hy34 ↦ hy ?_⟩
      have hη1 : η =ᶠ[𝓝 y] (1 : EuclideanSpace ℝ (Fin n) → ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hy34] with z hz
        exact hη_one (ball_subset_closedBall hz)
      rw [hη1.fderiv_eq]; simp
    exact (closure_minimal hsub ((isClosed_tsupport η).inter isOpen_ball.isClosed_compl)).trans
      (inter_subset_inter_left _ hη_tsupp)
  have hu_int_ball : IntegrableOn (fun y ↦ |u y|) (ball 0 1) :=
    integrableOn_abs_ball (closedBall_subset_ball (by norm_num)) hu
  have hu_int_S : IntegrableOn (fun y ↦ |u y|) S := hu_int_ball.mono_set sdiff_subset
  have hu_S_le_ball : ∫ y in S, |u y| ≤ ∫ y in ball 0 1, |u y| :=
    setIntegral_mono_set hu_int_ball (.of_forall fun _ ↦ abs_nonneg _) sdiff_subset.eventuallySubset
  have hdist_S : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ∀ y ∈ S, (1 / 4 : ℝ) ≤ ‖x - y‖ := fun x hx y hy ↦ by
    have hx' : ‖x‖ < 1 / 2 := mem_ball_zero_iff.1 hx
    have hy' : 3 / 4 ≤ ‖y‖ := not_lt.1 (by simpa [mem_ball_zero_iff] using hy.2)
    linarith [norm_sub_norm_le y x, norm_sub_rev x y]
  have hsplit := norm_fderiv_le_potential_split hn isOpen_ball hS_meas hη_cd
    (fun y ↦ (hη_rng y).1) hη_cs (hη_tsupp.trans (ball_subset_ball (by norm_num)))
    (fun x hx ↦ by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
        hx)] with z hz using hη_one (ball_subset_closedBall hz))
    hΔη_S hfdη_S hu hΔu hu_int_S (by norm_num : (0 : ℝ) < 1 / 4) hdist_S
  have hg₁_bound : ∫ y, g₁ y ≤ (n : ℝ) * M₂ * ∫ y in ball 0 1, |u y| := by
    let φ : 𝓓((⟨ball 0 2, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
      ⟨η, hη_cd, hη_cs, hη_tsupp.trans (ball_subset_ball (by norm_num))⟩
    have hgreen := ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian hu (μ := volume) φ
    have h_eq : ∫ y, g₁ y = -∫ y, u y * Δ η y := by
      rw [show g₁ = fun y ↦ -(η y * Δ u y) by funext y; simp [g₁], integral_neg]
      simp_rw [smul_eq_mul] at hgreen
      change ∫ x, Δ η x * u x = ∫ x, η x * Δ u x at hgreen
      simp_rw [mul_comm (Δ η _)] at hgreen; linarith
    rw [h_eq]
    calc -∫ y, u y * Δ η y ≤ ∫ y, |u y * Δ η y| := (neg_le_abs _).trans abs_integral_le_integral_abs
      _ = ∫ y in ball 0 1, |u y * Δ η y| := (setIntegral_eq_integral_of_forall_compl_eq_zero
          fun y hy ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy
              (hη_tsupp (tsupport_laplacian_subset η h))]).symm
      _ ≤ ∫ y in ball 0 1, (n : ℝ) * M₂ * |u y| := by
          refine setIntegral_mono_on ((hu_int_ball.const_mul ((n : ℝ) * M₂)).mono' ?_ (.of_forall
            fun y ↦ ?_)) (hu_int_ball.const_mul _) measurableSet_ball fun y _ ↦ ?_
          · exact continuous_abs.comp_aestronglyMeasurable
              (((hu.continuousOn.mono (ball_subset_ball (by norm_num))).aestronglyMeasurable
                measurableSet_ball).mul (hη_cd.of_le
                (by simp)).continuous_laplacian.measurable.aestronglyMeasurable)
          · rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, mul_comm ((n : ℝ) * M₂)]
            exact mul_le_mul_of_nonneg_left (hΔη_bd y) (abs_nonneg _)
          · rw [abs_mul, mul_comm ((n : ℝ) * M₂)]
            exact mul_le_mul_of_nonneg_left (hΔη_bd y) (abs_nonneg _)
      _ = (n : ℝ) * M₂ * ∫ y in ball 0 1, |u y| := integral_const_mul _ _
  have hK₁_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      ‖fderiv ℝ (newtonianKernel n) z‖) (ball 0 2) :=
    ((locallyIntegrable_fderiv_newtonianKernel n).integrableOn_isCompact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall |>.norm
  have hK₁_val : ∫ z : EuclideanSpace ℝ (Fin n) in ball 0 2,
      ‖fderiv ℝ (newtonianKernel n) z‖ = K₁ := by
    have hpow := integral_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n)) (mu := volume)
      (s := 1 - (n : ℝ)) (by rw [finrank_euclideanSpace_fin]; linarith) (R := 2) (by norm_num)
    rw [finrank_euclideanSpace_fin] at hpow
    have h0 : ∀ᵐ z : EuclideanSpace ℝ (Fin n), z ≠ 0 :=
      ae_iff.2 (by simpa using volume_singleton_euclideanSpace_eq_zero (by omega) 0)
    rw [setIntegral_congr_ae measurableSet_ball (h0.mono fun z hz _ ↦
        norm_fderiv_newtonianKernel n (by omega) hz),
      integral_const_mul, hpow, show (n : ℝ) + (1 - (n : ℝ)) = 1 by ring, Real.rpow_one, div_one]
  let B₂₃ : ℝ := B₂₃_pt * ∫ y in ball 0 1, |u y|
  have hB₂₃_nn : 0 ≤ B₂₃ := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ abs_nonneg _)
  have h_pt_lint : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ENNReal.ofReal ‖fderiv ℝ u x‖ ≤
        (∫⁻ y, ENNReal.ofReal (g₁ y * ‖fderiv ℝ (newtonianKernel n) (x - y)‖)) +
          ENNReal.ofReal B₂₃ := fun x hx ↦ by
    have h2pt (y) (hy : y ∈ S) :
        |u y| * |Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ ≤ c₂ * |u y| := by
      have := norm_fderiv_newtonianKernel_le n (by omega) (by norm_num) (hdist_S x hx y hy)
      have := hΔη_bd y
      exact (by gcongr : |u y| * |Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ ≤
        |u y| * ((n : ℝ) * M₂) * (C₀ * (1 / 4 : ℝ) ^ (1 - (n : ℝ)))).trans_eq (by ring)
    have hT2 : ∫ y in S, |u y| * |Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ ≤
        c₂ * ∫ y in ball 0 1, |u y| := by
      have hi2 : IntegrableOn (fun y ↦ |u y| * |Δ η y| *
          ‖fderiv ℝ (newtonianKernel n) (x - y)‖) S :=
        (hu_int_S.const_mul c₂).mono' ((hu_int_S.aestronglyMeasurable.mul
          (continuous_abs.comp (hη_cd.of_le
            (by simp)).continuous_laplacian).measurable.aestronglyMeasurable).mul
            (((measurable_fderiv_newtonianKernel n (by omega)).comp
              (measurable_const.sub measurable_id)).norm.aestronglyMeasurable))
          ((ae_restrict_iff' hS_meas).2 (.of_forall fun y hy ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; exact h2pt y hy))
      exact (setIntegral_mono_on hi2 (hu_int_S.const_mul _) hS_meas h2pt).trans
        ((integral_const_mul c₂ _).le.trans
          (mul_le_mul_of_nonneg_left hu_S_le_ball (by positivity)))
    have h1 : ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
        ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ))) ≤ c₃ := fun y hy ↦ add_le_add
      (mul_le_mul (hM₂ y) (norm_fderiv_newtonianKernel_le n (by omega) (by norm_num)
        (hdist_S x hx y hy)) (norm_nonneg _) hM₂_nn)
      (mul_le_mul (hM₁ y) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by norm_num : (0 : ℝ) < 1 / 4) (hdist_S x hx y hy) (neg_nonpos.2 (Nat.cast_nonneg n)))
        (by dsimp [C_H, C₀]; positivity)) (by positivity) hM₁_nn)
    have hT3 : ∫ y in S, |u y| *
          (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
           ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ)))) ≤ c₃ * ∫ y in ball 0 1, |u y| :=
      (setIntegral_mono_on (integrableOn_abs_mul_cutoffKernel (by omega) hS_meas hη_cd hu_int_S
        (by dsimp [C_H, C₀]; positivity) h1) (hu_int_S.const_mul _) hS_meas fun y hy ↦
        (mul_le_mul_of_nonneg_left (h1 y hy) (abs_nonneg _)).trans_eq (mul_comm _ _)).trans
        ((integral_const_mul c₃ _).le.trans
          (mul_le_mul_of_nonneg_left hu_S_le_ball (by positivity)))
    have hle : ‖fderiv ℝ u x‖ ≤ (∫ y, g₁ y * ‖fderiv ℝ (newtonianKernel n) (x - y)‖) + B₂₃ := by
      have hs := hsplit x hx; dsimp only [g₁, B₂₃, B₂₃_pt, C_H, C₀] at hs ⊢; nlinarith
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_add (integral_nonneg fun y ↦ mul_nonneg (hg₁_nonneg y) (norm_nonneg _))
      hB₂₃_nn]
    exact add_le_add (ofReal_integral_le_lintegral_ofReal_of_nonneg fun y ↦
      mul_nonneg (hg₁_nonneg y) (norm_nonneg _)) le_rfl
  have hFub : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ∫⁻ y, ENNReal.ofReal (g₁ y * ‖fderiv ℝ (newtonianKernel n) (x - y)‖) ≤
      ENNReal.ofReal C_T1 * ENNReal.ofReal (∫ y in ball 0 1, |u y|) := by
    have h1 := setLIntegral_lintegral_ofReal_mul_le (A := ball 0 (1 / 2)) (S := ball 0 1)
      (K := fun x y ↦ ‖fderiv ℝ (newtonianKernel n) (x - y)‖) measurableSet_ball
      hg₁_cont.measurable hg₁_nonneg
      (fun y hy ↦ by simp [g₁, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_tsupp h)])
      (((measurable_fderiv_newtonianKernel n (by omega)).comp
        (measurable_fst.sub measurable_snd)).norm) fun y hy1 ↦ by
        calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
                ENNReal.ofReal ‖fderiv ℝ (newtonianKernel n) (x - y)‖
            ≤ ∫⁻ x, (ball 0 2).indicator
                (fun z ↦ ENNReal.ofReal ‖fderiv ℝ (newtonianKernel n) z‖) (x - y) := by
              rw [← lintegral_indicator measurableSet_ball]; refine lintegral_mono fun x ↦ ?_
              by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
              · have hxy2 : x - y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
                  rw [mem_ball_zero_iff] at hx hy1 ⊢; linarith [norm_sub_le x y]
                rw [indicator_of_mem hx, indicator_of_mem hxy2]
              · rw [indicator_of_notMem hx]; exact bot_le
          _ = ENNReal.ofReal K₁ := by
              simp_rw [sub_eq_add_neg]
              rw [lintegral_add_right_eq_self _ (-y), lintegral_indicator measurableSet_ball,
                ← ofReal_integral_eq_lintegral_ofReal hK₁_int
                  (.of_forall fun _ ↦ norm_nonneg _), hK₁_val]
    refine h1.trans ?_
    calc ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (g₁ y * K₁)
        ≤ ∫⁻ y, ENNReal.ofReal (g₁ y * K₁) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal K₁ * ENNReal.ofReal (∫ y, g₁ y) := by
          simp_rw [ENNReal.ofReal_mul (hg₁_nonneg _)]
          rw [lintegral_mul_const _ (hg₁_cont.measurable.ennreal_ofReal), mul_comm,
            ofReal_integral_eq_lintegral_ofReal
              (hg₁_cont.integrable_of_hasCompactSupport hη_cs.mul_right) (.of_forall hg₁_nonneg)]
      _ ≤ ENNReal.ofReal K₁ * ENNReal.ofReal ((n : ℝ) * M₂ * ∫ y in ball 0 1, |u y|) := by gcongr
      _ = ENNReal.ofReal C_T1 * ENNReal.ofReal (∫ y in ball 0 1, |u y|) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ K₁),
            show K₁ * ((n : ℝ) * M₂ * ∫ y in ball 0 1, |u y|) =
              C_T1 * ∫ y in ball 0 1, |u y| by dsimp only [C_T1]; ring,
            ENNReal.ofReal_mul (by positivity)]
  have hRHS_bound : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ENNReal.ofReal ‖fderiv ℝ u x‖ ≤ ENNReal.ofReal (C * ∫ y in ball 0 1, |u y|) := by
    calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ENNReal.ofReal ‖fderiv ℝ u x‖
        ≤ (∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ∫⁻ y, ENNReal.ofReal (g₁ y * ‖fderiv ℝ (newtonianKernel n) (x - y)‖)) +
            ENNReal.ofReal B₂₃ * volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) := by
          rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
          exact setLIntegral_mono' measurableSet_ball h_pt_lint
      _ ≤ ENNReal.ofReal C_T1 * ENNReal.ofReal (∫ y in ball 0 1, |u y|) +
            ENNReal.ofReal (V_half * B₂₃) := by
          gcongr
          rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n)))
            (r := 1 / 2)).ne, ← measureReal_def, ← ENNReal.ofReal_mul hB₂₃_nn, mul_comm]
      _ ≤ ENNReal.ofReal (C * ∫ y in ball 0 1, |u y|) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg measureReal_nonneg hB₂₃_nn)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hint_nn : 0 ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, |u y| :=
            setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _
          dsimp only [C, B₂₃, B₂₃_pt]; nlinarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_fderiv_ball
    (closedBall_subset_ball (by norm_num)) hu) (.of_forall fun _ ↦ norm_nonneg _)] at hRHS_bound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _))).1 hRHS_bound

private lemma exists_setIntegral_norm_fderiv_ball_le_of_unit {n : ℕ}
    (hunit : ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 2) → (∀ x ∈ ball 0 2, Δ u x ≤ 0) →
      ∫ x in ball 0 (1 / 2), ‖fderiv ℝ u x‖ ≤ C * ∫ x in ball 0 1, |u x|) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : EuclideanSpace ℝ (Fin n)) {t : ℝ}, 0 < t →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball y (2 * t)) → (∀ x ∈ ball y (2 * t), Δ u x ≤ 0) →
        ∫ x in ball y (t / 2), ‖fderiv ℝ u x‖ ≤ C * t⁻¹ * ∫ x in ball y t, |u x| := by
  obtain ⟨C, hC_pos, hC⟩ := hunit
  refine ⟨C, hC_pos, fun y t ht u hu hΔu ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ u (t • z + y)
  have hmap : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2, t • z + y ∈ ball y (2 * t) :=
    fun z hz ↦ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le]
      rw [mem_ball_zero_iff] at hz; nlinarith
  have hv_est := hC v (hu.comp ((contDiff_id.const_smul t).add contDiff_const).contDiffOn hmap)
    fun z hz ↦ by
      have h1 : Δ v = fun w ↦ t ^ 2 • Δ (fun x ↦ u (x + y)) (t • w) := by
        simpa [v] using laplacian_comp_smul_right t (fun x ↦ u (x + y))
      rw [h1, laplacian_comp_add_right u y]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (hΔu _ (hmap z hz))
  have hfd_v : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ‖fderiv ℝ v z‖ = t * ‖fderiv ℝ u (t • z + y)‖ := fun z hz ↦ by
    have hdu := (hu.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (hmap z (ball_subset_ball (by norm_num) hz)))
    rw [show fderiv ℝ v z = (fderiv ℝ u (t • z + y)).comp
        (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) from
      (hdu.hasFDerivAt.comp z (((hasFDerivAt_id z).const_smul t).add_const y)).fderiv,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
      Real.norm_of_nonneg ht.le]
  have htrans (r : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) r, f (t • z + y) =
        (t ^ n)⁻¹ * ∫ x in ball y (t * r), f x := by
    have hind : ∀ z, (ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun z ↦ f (t • z + y)) z =
        (ball y (t * r)).indicator f (t • z + y) := fun z ↦ by
      simp [Set.indicator, mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht.le,
        mul_lt_mul_iff_right₀ ht]
    rw [← integral_indicator measurableSet_ball]; simp_rw [hind]
    rw [Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun w ↦ (ball y (t * r)).indicator f (w + y)) t (hR := ht.le),
      finrank_euclideanSpace_fin, smul_eq_mul, integral_add_right_eq_self _ y,
      integral_indicator measurableSet_ball]
  have hL : ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖fderiv ℝ v z‖ =
      t * (t ^ n)⁻¹ * ∫ x in ball y (t / 2), ‖fderiv ℝ u x‖ := by
    rw [setIntegral_congr_fun measurableSet_ball hfd_v, integral_const_mul,
      htrans (1 / 2) (fun x ↦ ‖fderiv ℝ u x‖)]; ring_nf
  have hR : ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v z| =
      (t ^ n)⁻¹ * ∫ x in ball y t, |u x| := by simpa [v, mul_one] using htrans 1 (fun x ↦ |u x|)
  rw [hL, hR] at hv_est
  have htn : 0 < t ^ n := pow_pos ht n
  calc ∫ x in ball y (t / 2), ‖fderiv ℝ u x‖
      = (t⁻¹ * t ^ n) * (t * (t ^ n)⁻¹ * ∫ x in ball y (t / 2), ‖fderiv ℝ u x‖) := by field_simp
    _ ≤ (t⁻¹ * t ^ n) * (C * ((t ^ n)⁻¹ * ∫ x in ball y t, |u x|)) :=
        mul_le_mul_of_nonneg_left hv_est (by positivity)
    _ = C * t⁻¹ * ∫ x in ball y t, |u x| := by field_simp

private lemma exists_setIntegral_norm_fderiv_ball_half_le_unit_step {n : ℕ}
    (hstep : ∃ C : ℝ, 0 < C ∧ ∀ (y : EuclideanSpace ℝ (Fin (n + 1))) {t : ℝ}, 0 < t →
      ∀ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        ContDiffOn ℝ 2 v (ball y (2 * t)) → (∀ x ∈ ball y (2 * t), Δ v x ≤ 0) →
        ∫ x in ball y (t / 2), ‖fderiv ℝ v x‖ ≤ C * t⁻¹ * ∫ x in ball y t, |v x|) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 2) → (∀ x ∈ ball 0 2, Δ u x ≤ 0) →
      ∫ x in ball 0 (1 / 2), ‖fderiv ℝ u x‖ ≤ C * ∫ x in ball 0 1, |u x| := by
  obtain ⟨C, hC_pos, hC⟩ := hstep
  obtain ⟨t_fin, ht_cov⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).elim_finite_subcover
      (fun c : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ↦ ball c.1 (1 / 8))
      (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (by norm_num)⟩
  let P := EuclideanSpace.consEquivL ℝ n
  let π : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp P.symm.toContinuousLinearMap
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    P.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hπ_norm : ∀ z, ‖π z‖ ≤ ‖z‖ := fun z ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    exact le_add_of_nonneg_of_le (sq_nonneg _) (Finset.sum_le_sum fun i _ ↦ by simp [π, P])
  have hπι : ∀ x, π (ι x) = x := fun x ↦ by ext i; simp [π, ι, P]
  have hι_norm : ∀ x, ‖ι x‖ = ‖x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [ι, P]
  refine ⟨((t_fin.card : ℝ) + 1) * (4 * (2 * C)), by positivity, fun u hu hΔu ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ u (π z)
  have hfd_v : ∀ z, π z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 →
      ‖fderiv ℝ v z‖ = ‖fderiv ℝ u (π z)‖ := fun z hz ↦ by
    have hdu := (hu.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)
    rw [show fderiv ℝ v z = (fderiv ℝ u (π z)).comp π from
      (hdu.hasFDerivAt.comp z π.hasFDerivAt).fderiv]
    exact le_antisymm ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (opNorm_le_bound _ zero_le_one fun w ↦ by simpa using hπ_norm w)))
      (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
        simpa [hπι x, hι_norm x] using ((fderiv ℝ u (π z)).comp π).le_opNorm (ι x))
  have hΔ_v : ∀ z, π z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 → Δ v z = Δ u (π z) := fun z hz ↦ by
    let b₁ := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    let b₀ := EuclideanSpace.basisFun (Fin n) ℝ
    have hu1 : ContDiffAt ℝ 2 u (π z) := hu.contDiffAt (isOpen_ball.mem_nhds hz)
    have hfd_nhds : fderiv ℝ v =ᶠ[𝓝 z] fun w ↦ (fderiv ℝ u (π w)).comp π := by
      filter_upwards [(π.continuous.continuousAt).preimage_mem_nhds (isOpen_ball.mem_nhds hz)]
        with w hw
      exact ((hu.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds hw) |>.hasFDerivAt.comp w π.hasFDerivAt).fderiv
    have hdu1 := (hu1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdv1 : DifferentiableAt ℝ (fderiv ℝ v) z :=
      ((hu1.comp z π.contDiff.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
    rw [laplacian_eq_sum_fderiv_fderiv_apply b₁ hdv1,
      laplacian_eq_sum_fderiv_fderiv_apply b₀ hdu1, Fin.sum_univ_succ]
    have hπ0 : π (b₁ 0) = 0 := by ext i; simp [π, P, b₁, EuclideanSpace.basisFun_apply]
    have hπ_succ (i : Fin n) : π (b₁ i.succ) = b₀ i := by
      ext j; simp [π, P, b₁, b₀, EuclideanSpace.basisFun_apply]
    have hterm (k : Fin (n + 1)) : fderiv ℝ (fun w ↦ fderiv ℝ v w (b₁ k)) z (b₁ k) =
        fderiv ℝ (fun x ↦ fderiv ℝ u x (π (b₁ k))) (π z) (π (b₁ k)) := by
      have hev : (fun w ↦ fderiv ℝ v w (b₁ k)) =ᶠ[𝓝 z]
          (fun x ↦ fderiv ℝ u x (π (b₁ k))) ∘ π := hfd_nhds.mono fun w hw ↦ by simp [hw]
      rw [hev.fderiv_eq, fderiv_comp z (hdu1.clm_apply (differentiableAt_const _))
        π.differentiableAt, π.fderiv, comp_apply]
    simp_rw [hterm, hπ0, hπ_succ]; simp
  have hP_pres : MeasurePreserving P (volume.prod volume) volume :=
    EuclideanSpace.measurePreserving_consEquivL n
  have hP_emb : MeasurableEmbedding P := P.toHomeomorph.measurableEmbedding
  have hu_int_1 : IntegrableOn (fun x ↦ |u x|) (ball 0 1) :=
    integrableOn_abs_ball (closedBall_subset_ball (by norm_num)) hu
  have hπP (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : π (P (s, x)) = x := by ext i; simp [π, P]
  have hpiece : ∀ c : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ∫ x in ball c.1 (1 / 8), ‖fderiv ℝ u x‖ ≤ 4 * (2 * C) * ∫ x in ball 0 1, |u x| := fun c ↦ by
    have hc' : ‖c.1‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 c.2
    let yc : EuclideanSpace ℝ (Fin (n + 1)) := P (0, c.1)
    have hmap2 : ∀ z ∈ ball yc (2 * (1 / 2)), π z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 :=
      fun z hz ↦ by
        rw [mem_ball, dist_eq_norm] at hz
        have h1 : ‖π z - c.1‖ ≤ ‖z - yc‖ := by rw [← hπP 0 c.1, ← map_sub]; exact hπ_norm _
        rw [mem_ball_zero_iff]; linarith [norm_le_norm_sub_add (π z) c.1]
    have hv_cd_yc : ContDiffOn ℝ 2 v (ball yc (2 * (1 / 2))) := hu.comp π.contDiff.contDiffOn hmap2
    have hest := hC yc (by norm_num : (0 : ℝ) < 1 / 2) v hv_cd_yc fun z hz ↦ by
      rw [hΔ_v z (hmap2 z hz)]; exact hΔu _ (hmap2 z hz)
    let SL := Ioo (-1 / 8 : ℝ) (1 / 8) ×ˢ ball c.1 (1 / 8)
    let SR := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    have hL_set : P '' SL ⊆ ball yc (1 / 2 / 2) := by
      rintro z ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
      rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
        show P (s, x) - yc = P (s, x - c.1) by dsimp only [yc]; rw [← map_sub]; simp,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [P, EuclideanSpace.consEquivL_apply_zero, EuclideanSpace.consEquivL_apply_succ,
        ← EuclideanSpace.norm_sq_eq]
      have hs' : |s| < 1 / 8 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hx' : ‖x - c.1‖ < 1 / 8 := mem_ball_iff_norm.1 hx
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg s, norm_nonneg (x - c.1)]
    have hR_set : ball yc (1 / 2) ⊆ P '' SR := fun z hz ↦ by
      refine ⟨P.symm z, ⟨?_, ?_⟩, P.apply_symm_apply z⟩
      · have h0 : |((P.symm z).1)| ≤ ‖z - yc‖ := by
          rw [show (P.symm z).1 = (z - yc) 0 by simp [P, yc]]; exact PiLp.norm_apply_le (z - yc) 0
        have hlt := abs_lt.1 (h0.trans_lt (mem_ball_iff_norm.1 hz))
        exact ⟨by linarith, by linarith⟩
      · have hx : ‖(P.symm z).2 - c.1‖ ≤ ‖z - yc‖ := by simpa [π, P, yc] using hπ_norm (z - yc)
        have hz' : ‖z - yc‖ < 1 / 2 := mem_ball_iff_norm.1 hz
        rw [mem_ball_zero_iff]; linarith [norm_le_norm_sub_add (P.symm z).2 c.1]
    have hL_le : (1 / 4 : ℝ) * ∫ x in ball c.1 (1 / 8), ‖fderiv ℝ u x‖ ≤
        ∫ z in ball yc (1 / 2 / 2), ‖fderiv ℝ v z‖ := by
      have hcongr : ∫ p in SL, ‖fderiv ℝ v (P p)‖ =
          ∫ p in SL, (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ‖fderiv ℝ u p.2‖ :=
        setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_ball) fun ⟨s, x⟩ hpx ↦ by
          rw [one_mul, hfd_v (P (s, x)) (hmap2 _ (ball_subset_ball (by norm_num)
            (hL_set (mem_image_of_mem P hpx)))), hπP]
      calc (1 / 4 : ℝ) * ∫ x in ball c.1 (1 / 8), ‖fderiv ℝ u x‖
          = (∫ _ in Ioo (-1 / 8 : ℝ) (1 / 8), (1 : ℝ)) * ∫ x in ball c.1 (1 / 8),
              ‖fderiv ℝ u x‖ := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]; norm_num
        _ = ∫ p in SL, (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ‖fderiv ℝ u p.2‖ := by
            rw [Measure.volume_eq_prod]; exact (setIntegral_prod_mul _ _ _ _).symm
        _ = ∫ z in P '' SL, ‖fderiv ℝ v z‖ := by
            rw [← hcongr, hP_pres.setIntegral_image_emb hP_emb, ← Measure.volume_eq_prod]
        _ ≤ ∫ z in ball yc (1 / 2 / 2), ‖fderiv ℝ v z‖ := setIntegral_mono_set
            (integrableOn_norm_fderiv_ball (closedBall_subset_ball (by norm_num)) hv_cd_yc)
            (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hL_set)
    have hv_int_SR : IntegrableOn (fun z ↦ |v z|) (P '' SR) := by
      rw [← hP_pres.integrableOn_comp_preimage hP_emb, P.injective.preimage_image]
      have h1 : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) * |u p.2|) SR
          (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mul_prod hu_int_1
      exact h1.congr_fun (fun ⟨s, x⟩ _ ↦ by simp [v, hπP])
        (measurableSet_Ioo.prod measurableSet_ball)
    have hR_le : ∫ z in ball yc (1 / 2), |v z| ≤ ∫ x in ball 0 1, |u x| :=
      calc ∫ z in ball yc (1 / 2), |v z|
          ≤ ∫ z in P '' SR, |v z| :=
            setIntegral_mono_set hv_int_SR (.of_forall fun _ ↦ abs_nonneg _) (.of_forall hR_set)
        _ = (∫ _ in Ioo (-1 / 2 : ℝ) (1 / 2), (1 : ℝ)) * ∫ x in ball 0 1, |u x| := by
            have hcongr : ∫ p in SR, |v (P p)| = ∫ p in SR, (fun _ : ℝ ↦ (1 : ℝ)) p.1 * |u p.2| :=
              setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_ball)
                fun ⟨s, x⟩ _ ↦ by simp [v, hπP]
            rw [hP_pres.setIntegral_image_emb hP_emb, ← Measure.volume_eq_prod, hcongr,
              Measure.volume_eq_prod, setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun x ↦ |u x|)]
        _ = ∫ x in ball 0 1, |u x| := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hR_le (by positivity : 0 ≤ C * (1 / 2 : ℝ)⁻¹); linarith
  have hbi_int : ∀ c ∈ t_fin, IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖) (ball c.1 (1 / 8)) :=
    fun c _ ↦ integrableOn_norm_fderiv_ball (fun x hx ↦ by
      have hc' : ‖c.1‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 c.2
      rw [mem_closedBall, dist_eq_norm] at hx; rw [mem_ball_zero_iff]
      linarith [norm_le_norm_sub_add x c.1]) hu
  calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖fderiv ℝ u x‖
      ≤ ∫ x in ⋃ c ∈ t_fin, ball c.1 (1 / 8), ‖fderiv ℝ u x‖ :=
        setIntegral_mono_set (integrableOn_finset_iUnion.2 hbi_int)
          (.of_forall fun _ ↦ norm_nonneg _) (.of_forall (ball_subset_closedBall.trans ht_cov))
    _ ≤ ∑ c ∈ t_fin, ∫ x in ball c.1 (1 / 8), ‖fderiv ℝ u x‖ := setIntegral_biUnion_le_sum t_fin
        (fun _ _ ↦ measurableSet_ball) (fun _ ↦ norm_nonneg _) hbi_int
    _ ≤ ∑ _c ∈ t_fin, 4 * (2 * C) * ∫ x in ball 0 1, |u x| :=
        Finset.sum_le_sum fun c _ ↦ hpiece c
    _ ≤ ((t_fin.card : ℝ) + 1) * (4 * (2 * C)) * ∫ x in ball 0 1, |u x| := by
        have hint_nn : 0 ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, |u x| :=
          setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _
        rw [Finset.sum_const, nsmul_eq_mul]; nlinarith

/-- **Superharmonic ball gradient `L¹` estimate.**
For every dimension `n ≥ 1`, there exists `C > 0` such that every `C²` function `u` on
`ball y (2 * t)` (`t > 0`) with `Δ u ≤ 0` satisfies
`∫ x in ball y (t / 2), ‖fderiv ℝ u x‖ ≤ C * t⁻¹ * ∫ x in ball y t, |u x|`. -/
theorem exists_setIntegral_norm_fderiv_ball_le_of_laplacian_nonpos (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : EuclideanSpace ℝ (Fin n)) {t : ℝ}, 0 < t →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball y (2 * t)) → (∀ x ∈ ball y (2 * t), Δ u x ≤ 0) →
        ∫ x in ball y (t / 2), ‖fderiv ℝ u x‖ ≤ C * t⁻¹ * ∫ x in ball y t, |u x| := by
  have h3 (m : ℕ) (hm : 3 ≤ m) := exists_setIntegral_norm_fderiv_ball_le_of_unit
    (exists_setIntegral_norm_fderiv_ball_half_le_unit hm)
  rcases lt_or_ge n 3 with hn3 | hn3
  · have h2 := exists_setIntegral_norm_fderiv_ball_le_of_unit
      (exists_setIntegral_norm_fderiv_ball_half_le_unit_step (h3 3 (by omega)))
    interval_cases n
    · exact exists_setIntegral_norm_fderiv_ball_le_of_unit
        (exists_setIntegral_norm_fderiv_ball_half_le_unit_step h2)
    · exact h2
  · exact h3 n hn3

end BallEstimate

/-! ### 3. Non-Vacuity Witness -/

section NonVacuity

/-- Active non-vacuity witness for `exists_setIntegral_norm_fderiv_ball_le_of_laplacian_nonpos`:
for `n ≥ 1`, a unit linear functional `x ↦ ⟪e, x⟫_ℝ` is `C²` with `Δ u = 0 ≤ 0`, yet has
strictly positive gradient `L¹` norm on `ball 0 (1 / 2)`. -/
theorem exists_superharmonic_ball_gradient_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 2) ∧ (∀ x ∈ ball 0 2, Δ u x ≤ 0) ∧
        0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖fderiv ℝ u x‖ := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨0, by rw [finrank_euclideanSpace_fin]; exact hn⟩
  let e := b i₀
  refine ⟨innerSL ℝ e, (innerSL ℝ e).contDiff.contDiffOn, fun x _ ↦ ?_, ?_⟩
  · have hfd : fderiv ℝ (innerSL ℝ e) = fun _ ↦ innerSL ℝ e := funext fun _ ↦ (innerSL ℝ e).fderiv
    rw [laplacian_eq_sum_fderiv_fderiv_apply b (by rw [hfd]; exact differentiableAt_const _), hfd]
    simp
  · have hnorm (x : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ (innerSL ℝ e) x‖ = 1 := by
      rw [(innerSL ℝ e).fderiv, innerSL_apply_norm, b.orthonormal.norm_eq_one i₀]
    rw [setIntegral_congr_fun measurableSet_ball fun x _ ↦ hnorm x, setIntegral_const,
      smul_eq_mul, mul_one, volume.addHaar_real_ball_of_pos 0 (by norm_num),
      finrank_euclideanSpace_fin]
    exact mul_pos (pow_pos (by norm_num) n) (volume_real_unitBall_pos n)

end NonVacuity

end TauCeti.PDE
