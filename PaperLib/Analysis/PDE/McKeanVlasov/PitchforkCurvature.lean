module

public import PaperLib.Analysis.Bifurcation.BifurcationDirection
public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
public import PaperLib.Analysis.PDE.McKeanVlasov.Basic
public import PaperLib.Analysis.PDE.McKeanVlasov.Bifurcation
public import PaperLib.Analysis.PDE.McKeanVlasov.EvenSubspace
public import PaperLib.Analysis.PDE.McKeanVlasov.Frechet
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Pitchfork Curvature Formula for Periodic McKean–Vlasov Bifurcation Branches

This module computes the second-order parameter curvature `κ''(0)` along the Crandall–Rabinowitz
bifurcation curve of `mvEvenResidual L σ W` at a simple negative cosine mode `k ≥ 1`, proving
`κ'(0) = 0` and
`κ''(0) = (L * κ_k^* / 2) * ((W_c(k) - 2 W_c(2k)) / (W_c(k) - W_c(2k)))`,
together with supercriticality (`κ''(0) > 0` when `W_c(2k) = 0` or `W_c(k) < 2 W_c(2k)`) and
subcriticality (`κ''(0) < 0` when `W_c(k) < W_c(2k) < W_c(k) / 2 < 0`).

## Main declarations

* `PaperLib.McKeanVlasov.iteratedDeriv_two_mvEvenResidual_param_zero`
* `PaperLib.McKeanVlasov.supercritical_mv_crandallRabinowitz_branch`
* `PaperLib.McKeanVlasov.subcritical_mv_crandallRabinowitz_branch`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace PaperLib.McKeanVlasov

private lemma integrable_torus_continuous_p {L : ℝ} [Fact (0 < L)] (f : AddCircle L → ℝ)
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma periodicConv_ae_congr_p {L : ℝ} [Fact (0 < L)] {W₁ W₂ u₁ u₂ : AddCircle L → ℝ}
    (hW : W₁ =ᵐ[volume] W₂) (hu : u₁ =ᵐ[volume] u₂) (x : AddCircle L) :
    periodicConv L W₁ u₁ x = periodicConv L W₂ u₂ x := by
  rw [periodicConv_def, periodicConv_def]
  refine integral_congr_ae ?_
  have hW_sub : (fun y : AddCircle L ↦ W₁ (x - y)) =ᵐ[volume] fun y ↦ W₂ (x - y) :=
    (measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hW
  filter_upwards [hW_sub, hu] with y hyW hyu
  rw [hyW, hyu]

private def expWeightedIntegral (L : ℝ) [Fact (0 < L)] (g h : AddCircle L → ℝ) (s : ℝ) : ℝ :=
  ∫ x : AddCircle L, Real.exp (s * g x) * h x

private lemma expWeightedIntegral_zero (L : ℝ) [Fact (0 < L)] (g h : AddCircle L → ℝ) :
    expWeightedIntegral L g h 0 = ∫ x : AddCircle L, h x := by
  simp [expWeightedIntegral]

private lemma hasDerivAt_expWeightedIntegral {L : ℝ} [Fact (0 < L)] {g h : AddCircle L → ℝ}
    (hg : Continuous g) (hh : Continuous h) (s₀ : ℝ) :
    HasDerivAt (expWeightedIntegral L g h) (expWeightedIntegral L g (fun x ↦ g x * h x) s₀) s₀ := by
  let F : ℝ → AddCircle L → ℝ := fun s x ↦ Real.exp (s * g x) * h x
  let F' : ℝ → AddCircle L → ℝ := fun s x ↦ Real.exp (s * g x) * (g x * h x)
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0 (mem_univ 0))
  let B : ℝ := Real.exp ((|s₀| + 1) * Mg) * (Mg * Mh)
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s ↦
    ((Real.continuous_exp.comp (continuous_const.mul hg)).mul hh).aestronglyMeasurable
  have hF_int : Integrable (F s₀) volume :=
    integrable_torus_continuous_p (F s₀)
      ((Real.continuous_exp.comp (continuous_const.mul hg)).mul hh)
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul hg)).mul (hg.mul hh)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ Icc (s₀ - 1) (s₀ + 1), ‖F' s x‖ ≤ B :=
    Eventually.of_forall fun x s hs ↦ by
      have hs_abs : |s| ≤ |s₀| + 1 := abs_le.mpr
        ⟨by linarith [hs.1, neg_abs_le s₀], by linarith [hs.2, le_abs_self s₀]⟩
      have hgx : |g x| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg x (mem_univ x)
      have hhx : |h x| ≤ Mh := by simpa [Real.norm_eq_abs] using hMh x (mem_univ x)
      have hsg_le : s * g x ≤ (|s₀| + 1) * Mg := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul hs_abs hgx (abs_nonneg _) (by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      exact mul_le_mul (Real.exp_le_exp.mpr hsg_le)
        (mul_le_mul hgx hhx (abs_nonneg _) hMg_nn) (by positivity) (Real.exp_pos _).le
  have h_diff : ∀ᵐ x ∂volume, ∀ s ∈ Icc (s₀ - 1) (s₀ + 1), HasDerivAt (F · x) (F' s x) s :=
    Eventually.of_forall fun x s _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * g x)) (Real.exp (s * g x) * g x) s := by
        simpa using ((hasDerivAt_id s).mul_const (g x)).exp
      simpa only [F, F', mul_assoc] using hd.mul_const (h x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (integrable_const B) h_diff).2

private lemma deriv_expWeightedIntegral {L : ℝ} [Fact (0 < L)] {g h : AddCircle L → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    _root_.deriv (expWeightedIntegral L g h) = expWeightedIntegral L g (fun x ↦ g x * h x) :=
  funext fun s ↦ (hasDerivAt_expWeightedIntegral hg hh s).deriv

private lemma contDiff_expWeightedIntegral {L : ℝ} [Fact (0 < L)] {g : AddCircle L → ℝ}
    (hg : Continuous g) :
    ∀ (n : ℕ) {h : AddCircle L → ℝ}, Continuous h → ContDiff ℝ n (expWeightedIntegral L g h)
  | 0, h, hh => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_expWeightedIntegral hg hh s).continuousAt)
  | n + 1, h, hh => by
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun s ↦ (hasDerivAt_expWeightedIntegral hg hh s).differentiableAt,
        fun h0 ↦ absurd h0 (by simp), ?_⟩
    rw [deriv_expWeightedIntegral hg hh]
    exact contDiff_expWeightedIntegral hg n (hg.mul hh)

private lemma deriv_expWeightedIntegral_fn {L : ℝ} [Fact (0 < L)] {g h : AddCircle L → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    _root_.deriv (expWeightedIntegral L g h) = expWeightedIntegral L g (fun x ↦ g x * h x) :=
  deriv_expWeightedIntegral hg hh

private lemma iteratedDeriv_two_expWeightedIntegral_zero {L : ℝ} [Fact (0 < L)]
    {g h : AddCircle L → ℝ} (hg : Continuous g) (hh : Continuous h) :
    iteratedDeriv 2 (expWeightedIntegral L g h) 0 = ∫ x : AddCircle L, g x ^ 2 * h x := by
  have h1 : _root_.deriv (expWeightedIntegral L g h) =
      expWeightedIntegral L g (fun x ↦ g x * h x) :=
    deriv_expWeightedIntegral hg hh
  have h2 : _root_.deriv (expWeightedIntegral L g (fun x ↦ g x * h x)) =
      expWeightedIntegral L g (fun x ↦ g x * (g x * h x)) :=
    deriv_expWeightedIntegral hg (hg.mul hh)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2, expWeightedIntegral_zero]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private lemma iteratedDeriv_three_expWeightedIntegral_zero {L : ℝ} [Fact (0 < L)]
    {g h : AddCircle L → ℝ} (hg : Continuous g) (hh : Continuous h) :
    iteratedDeriv 3 (expWeightedIntegral L g h) 0 = ∫ x : AddCircle L, g x ^ 3 * h x := by
  have h1 : _root_.deriv (expWeightedIntegral L g h) =
      expWeightedIntegral L g (fun x ↦ g x * h x) :=
    deriv_expWeightedIntegral hg hh
  have hh' : Continuous (fun x ↦ g x * h x) := hg.mul hh
  have h2 := iteratedDeriv_two_expWeightedIntegral_zero hg hh'
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', h1, h2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private lemma expWeightedIntegral_one_pos {L : ℝ} [Fact (0 < L)] (g : AddCircle L → ℝ)
    (hg : Continuous g) (s : ℝ) :
    0 < expWeightedIntegral L g (fun _ ↦ 1) s := by
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hlow : ∀ x : AddCircle L, Real.exp (-(|s| * Mg)) ≤ Real.exp (s * g x) * 1 := fun x ↦ by
    rw [mul_one]
    refine Real.exp_le_exp.mpr ?_
    have hgx : |g x| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg x (mem_univ x)
    exact (abs_le.mp (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hgx (abs_nonneg s))).1
  have hint := integrable_torus_continuous_p (fun x : AddCircle L ↦ Real.exp (s * g x) * 1)
    ((Real.continuous_exp.comp (continuous_const.mul hg)).mul continuous_const)
  have hpos : 0 < ∫ _ : AddCircle L, Real.exp (-(|s| * Mg)) := by
    rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
    exact mul_pos Fact.out (Real.exp_pos _)
  exact hpos.trans_le (integral_mono (integrable_const _) hint hlow)

private lemma quotient_iteratedDeriv_two_three_zero {N D : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hN : ContDiff ℝ 3 N) (hD : ContDiff ℝ 3 D) (hD_ne : ∀ s : ℝ, D s ≠ 0)
    (hD0 : D 0 = L) (hdD0 : _root_.deriv D 0 = 0) (hN0 : N 0 = 0) :
    iteratedDeriv 2 (fun s ↦ N s / D s) 0 = iteratedDeriv 2 N 0 / L ∧
      iteratedDeriv 3 (fun s ↦ N s / D s) 0 =
        (iteratedDeriv 3 N 0 - 3 * (_root_.deriv N 0 / L) * iteratedDeriv 2 D 0) / L := by
  let Q : ℝ → ℝ := fun s ↦ N s / D s
  have hQ : ContDiff ℝ 3 Q := hN.div hD hD_ne
  have hQ0 : Q 0 = 0 := by simp [Q, hN0]
  have hQ_diff : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hD_diff : Differentiable ℝ D := hD.differentiable (by norm_num)
  have hdQ_c2 : ContDiff ℝ 2 (_root_.deriv Q) := by
    rw [show _root_.deriv Q = fun s ↦ fderiv ℝ Q s 1 from
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (hQ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hdD_c2 : ContDiff ℝ 2 (_root_.deriv D) := by
    rw [show _root_.deriv D = fun s ↦ fderiv ℝ D s 1 from
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (hD.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hdQ_diff : Differentiable ℝ (_root_.deriv Q) := hdQ_c2.differentiable (by norm_num)
  have hdD_diff : Differentiable ℝ (_root_.deriv D) := hdD_c2.differentiable (by norm_num)
  have hd2Q_diff : Differentiable ℝ (_root_.deriv (_root_.deriv Q)) := by
    have hc1 : ContDiff ℝ 1 (_root_.deriv (_root_.deriv Q)) := by
      rw [show _root_.deriv (_root_.deriv Q) = fun s ↦ fderiv ℝ (_root_.deriv Q) s 1 from
        funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact (hdQ_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact hc1.differentiable one_ne_zero
  have hd2D_diff : Differentiable ℝ (_root_.deriv (_root_.deriv D)) := by
    have hc1 : ContDiff ℝ 1 (_root_.deriv (_root_.deriv D)) := by
      rw [show _root_.deriv (_root_.deriv D) = fun s ↦ fderiv ℝ (_root_.deriv D) s 1 from
        funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact (hdD_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact hc1.differentiable one_ne_zero
  have hN_eq : N = Q * D := funext fun s ↦ (div_mul_cancel₀ (N s) (hD_ne s)).symm
  have hdN_eq : _root_.deriv N = _root_.deriv Q * D + Q * _root_.deriv D := by
    rw [hN_eq]
    exact funext fun s ↦ deriv_mul (hQ_diff s) (hD_diff s)
  have hdQ0 : _root_.deriv Q 0 = _root_.deriv N 0 / L := by
    have h1 := congr_fun hdN_eq 0
    simp only [Pi.add_apply, Pi.mul_apply] at h1
    rw [hD0, hQ0, hdD0, zero_mul, add_zero] at h1
    exact (eq_div_iff hL).mpr h1.symm
  have hd2N_eq : _root_.deriv (_root_.deriv N) =
      (_root_.deriv (_root_.deriv Q) * D + _root_.deriv Q * _root_.deriv D) +
        (_root_.deriv Q * _root_.deriv D + Q * _root_.deriv (_root_.deriv D)) := by
    rw [hdN_eq]
    ext s
    rw [deriv_add (hdQ_diff.mul hD_diff s) (hQ_diff.mul hdD_diff s),
      deriv_mul (hdQ_diff s) (hD_diff s), deriv_mul (hQ_diff s) (hdD_diff s)]
    rfl
  have hd2Q0 : iteratedDeriv 2 Q 0 = iteratedDeriv 2 N 0 / L := by
    have h2 := congr_fun hd2N_eq 0
    simp only [Pi.add_apply, Pi.mul_apply] at h2
    rw [hD0, hQ0, hdD0] at h2
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact (eq_div_iff hL).mpr (by linarith)
  have hd3N0 : iteratedDeriv 3 N 0 =
      iteratedDeriv 3 Q 0 * L + 3 * (_root_.deriv N 0 / L) * iteratedDeriv 2 D 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ, iteratedDeriv_one,
      hd2N_eq]
    have ha1 := (hd2Q_diff 0).mul (hD_diff 0)
    have ha2 := (hdQ_diff 0).mul (hdD_diff 0)
    have ha3 := (hQ_diff 0).mul (hd2D_diff 0)
    rw [deriv_add (ha1.add ha2) (ha2.add ha3), deriv_add ha1 ha2, deriv_add ha2 ha3,
      deriv_mul (hd2Q_diff 0) (hD_diff 0), deriv_mul (hdQ_diff 0) (hdD_diff 0),
      deriv_mul (hQ_diff 0) (hd2D_diff 0)]
    have hq3 : _root_.deriv (_root_.deriv (_root_.deriv Q)) 0 = iteratedDeriv 3 Q 0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ, iteratedDeriv_one]
    have hd2 : _root_.deriv (_root_.deriv D) 0 = iteratedDeriv 2 D 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hq3, hd2, hD0, hQ0, hdD0, hdQ0]
    ring
  exact ⟨hd2Q0, (eq_div_iff hL).mpr (by linarith)⟩

private lemma sqrt_half_mul_sqrt_two_mul {L : ℝ} (hL : 0 < L) :
    Real.sqrt (L / 2) * Real.sqrt (2 * L) = L := by
  rw [← Real.sqrt_mul (by positivity), show (L / 2) * (2 * L) = L * L by ring,
    Real.sqrt_mul_self hL.le]

private lemma torusCosMode_sq_eq (L : ℝ) (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) (x : AddCircle L) :
    torusCosMode L k x ^ 2 =
      (1 / Real.sqrt L) * torusCosMode L 0 x +
        (1 / Real.sqrt (2 * L)) * torusCosMode L (2 * k) x := by
  have hk_ne : k ≠ 0 := by omega
  have h2k_ne : 2 * k ≠ 0 := by omega
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [torusCosMode_coe_of_ne_zero hk_ne, torusCosMode_zero, torusCosMode_coe_of_ne_zero h2k_ne]
    have hsq1 : Real.sqrt (1 / L) * Real.sqrt (1 / L) = 1 / L := Real.mul_self_sqrt (by positivity)
    have hsq2 : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    have hsqrt_prod : (1 / Real.sqrt (2 * L)) * Real.sqrt (2 / L) = 1 / L := by
      have h1 : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul zero_le_two L
      have h2 : Real.sqrt (2 / L) = Real.sqrt 2 / Real.sqrt L := Real.sqrt_div zero_le_two L
      have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have hLL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
      rw [h1, h2]
      calc (1 / (Real.sqrt 2 * Real.sqrt L)) * (Real.sqrt 2 / Real.sqrt L)
          = 1 / (Real.sqrt L * Real.sqrt L) := by field_simp
        _ = 1 / L := by rw [hLL]
    have hcos2 : Real.cos (2 * Real.pi * k * t / L) ^ 2 =
        (1 + Real.cos (2 * Real.pi * ((2 * k : ℕ) : ℝ) * t / L)) / 2 := by
      have h := Real.cos_two_mul (2 * Real.pi * k * t / L)
      rw [show 2 * (2 * Real.pi * k * t / L) = 2 * Real.pi * ((2 * k : ℕ) : ℝ) * t / L by
        push_cast; ring] at h
      linarith
    have hsq' : (1 / Real.sqrt L) * (1 / Real.sqrt L) = 1 / L := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hL.le]
    have hdiv : Real.sqrt (1 / L) = 1 / Real.sqrt L := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hLHS : (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * k * t / L)) ^ 2 =
        (1 / L) + (1 / L) * Real.cos (2 * Real.pi * ((2 * k : ℕ) : ℝ) * t / L) := by
      calc (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * k * t / L)) ^ 2
          = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.cos (2 * Real.pi * k * t / L) ^ 2 := by
            ring
        _ = (2 / L) * ((1 + Real.cos (2 * Real.pi * ((2 * k : ℕ) : ℝ) * t / L)) / 2) := by
            rw [hsq2, hcos2]
        _ = (1 / L) + (1 / L) * Real.cos (2 * Real.pi * ((2 * k : ℕ) : ℝ) * t / L) := by ring
    have hRHS : (1 / Real.sqrt L) * torusCosMode L 0 (t : AddCircle L) +
        (1 / Real.sqrt (2 * L)) * torusCosMode L (2 * k) (t : AddCircle L) =
        (1 / L) + (1 / L) * Real.cos (2 * Real.pi * ((2 * k : ℕ) : ℝ) * t / L) := by
      rw [torusCosMode_coe_of_ne_zero h2k_ne, torusCosMode_zero, hdiv, hsq', ← mul_assoc,
        hsqrt_prod]
    rw [torusCosMode_coe_of_ne_zero h2k_ne, torusCosMode_zero] at hRHS
    exact hLHS.trans hRHS.symm

private lemma integral_torusCosMode_sq_mul (L : ℝ) [Fact (0 < L)] {k j : ℕ}
    (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ∫ x : AddCircle L, torusCosMode L k x ^ 2 * torusCosMode L j x =
      if j = 2 * k then 1 / Real.sqrt (2 * L) else 0 := by
  have hL : 0 < L := Fact.out
  have hrew : (fun x : AddCircle L ↦ torusCosMode L k x ^ 2 * torusCosMode L j x) =
      fun x : AddCircle L ↦
        (1 / Real.sqrt L) * (torusCosMode L 0 x * torusCosMode L j x) +
          (1 / Real.sqrt (2 * L)) * (torusCosMode L (2 * k) x * torusCosMode L j x) := by
    ext x
    rw [torusCosMode_sq_eq L hL hk x]
    ring
  have hint1 := integrable_torus_continuous_p
    (fun x : AddCircle L ↦ (1 / Real.sqrt L) * (torusCosMode L 0 x * torusCosMode L j x))
    (continuous_const.mul ((continuous_torusCosMode L 0).mul (continuous_torusCosMode L j)))
  have hint2 := integrable_torus_continuous_p
    (fun x : AddCircle L ↦
      (1 / Real.sqrt (2 * L)) * (torusCosMode L (2 * k) x * torusCosMode L j x))
    (continuous_const.mul ((continuous_torusCosMode L (2 * k)).mul (continuous_torusCosMode L j)))
  rw [hrew, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_torusCosMode_mul_eq_ite 0 j, integral_torusCosMode_mul_eq_ite (2 * k) j]
  have h0j : (0 : ℕ) ≠ j := by omega
  simp only [h0j, ↓reduceIte, mul_zero, zero_add]
  by_cases hj2k : j = 2 * k
  · subst hj2k
    simp
  · simp [hj2k, Ne.symm hj2k]

private lemma integral_torusCosMode_pow_four (L : ℝ) [Fact (0 < L)] {k : ℕ} (hk : 1 ≤ k) :
    ∫ x : AddCircle L, torusCosMode L k x ^ 4 = 3 / (2 * L) := by
  have hL : 0 < L := Fact.out
  let f1 : AddCircle L → ℝ := fun x ↦ (1 / L) * (torusCosMode L 0 x * torusCosMode L 0 x)
  let f2 : AddCircle L → ℝ := fun x ↦
    (2 / (Real.sqrt L * Real.sqrt (2 * L))) * (torusCosMode L 0 x * torusCosMode L (2 * k) x)
  let f3 : AddCircle L → ℝ := fun x ↦
    (1 / (2 * L)) * (torusCosMode L (2 * k) x * torusCosMode L (2 * k) x)
  have hrew : (fun x : AddCircle L ↦ torusCosMode L k x ^ 4) = fun x ↦ (f1 x + f2 x) + f3 x := by
    ext x
    have h2 := torusCosMode_sq_eq L hL hk x
    have hsq1 : (1 / Real.sqrt L) ^ 2 = 1 / L := by rw [div_pow, one_pow, Real.sq_sqrt hL.le]
    have hsq2 : (1 / Real.sqrt (2 * L)) ^ 2 = 1 / (2 * L) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    dsimp only [f1, f2, f3]
    calc torusCosMode L k x ^ 4
        = (torusCosMode L k x ^ 2) ^ 2 := by ring
      _ = ((1 / Real.sqrt L) * torusCosMode L 0 x +
            (1 / Real.sqrt (2 * L)) * torusCosMode L (2 * k) x) ^ 2 := by rw [h2]
      _ = (1 / Real.sqrt L) ^ 2 * (torusCosMode L 0 x * torusCosMode L 0 x) +
            (2 / (Real.sqrt L * Real.sqrt (2 * L))) *
              (torusCosMode L 0 x * torusCosMode L (2 * k) x) +
            (1 / Real.sqrt (2 * L)) ^ 2 *
              (torusCosMode L (2 * k) x * torusCosMode L (2 * k) x) := by ring
      _ = _ := by rw [hsq1, hsq2]
  have hint1 := integrable_torus_continuous_p f1
    (continuous_const.mul ((continuous_torusCosMode L 0).mul (continuous_torusCosMode L 0)))
  have hint2 := integrable_torus_continuous_p f2
    (continuous_const.mul ((continuous_torusCosMode L 0).mul (continuous_torusCosMode L (2 * k))))
  have hint3 := integrable_torus_continuous_p f3 (continuous_const.mul
    ((continuous_torusCosMode L (2 * k)).mul (continuous_torusCosMode L (2 * k))))
  rw [hrew, integral_add (f := fun x ↦ f1 x + f2 x) (hint1.add hint2) hint3,
    integral_add hint1 hint2]
  simp only [f1, f2, f3, integral_const_mul, integral_torusCosMode_mul_eq_ite 0 0,
    integral_torusCosMode_mul_eq_ite 0 (2 * k), integral_torusCosMode_mul_eq_ite (2 * k) (2 * k)]
  have h02k : (0 : ℕ) ≠ 2 * k := by omega
  simp only [↓reduceIte, h02k, mul_one, mul_zero, add_zero]
  ring

private lemma iteratedDeriv_two_line {M E : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : M → E} (hF : ContDiff ℝ 2 F) (p v : M) :
    iteratedDeriv 2 (fun s : ℝ ↦ F (p + s • v)) 0 = fderiv ℝ (fderiv ℝ F) p v v := by
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ p + t • v) v s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p
  have hd_line : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ F (p + t • v)) (fderiv ℝ F (p + s • v) v) s := fun s ↦
    (hF.differentiable (by norm_num) (p + s • v)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hderiv_eq : _root_.deriv (fun t : ℝ ↦ F (p + t • v)) =
      fun s : ℝ ↦ (ContinuousLinearMap.apply ℝ E v) (fderiv ℝ F (p + s • v)) :=
    funext fun s ↦ (hd_line s).deriv
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (p + (0 : ℝ) • v) := by
    simpa using (hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p
  have h2 : HasDerivAt (fun s : ℝ ↦ (ContinuousLinearMap.apply ℝ E v) (fderiv ℝ F (p + s • v)))
      (fderiv ℝ (fderiv ℝ F) p v v) 0 := by
    have hcomp := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp 0
      (hDF_diff.hasFDerivAt.comp 0 (hline 0).hasFDerivAt)
    have hcomp' := hcomp.hasDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using hcomp'
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, h2.deriv]

private lemma iteratedDeriv_three_line {M E : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : M → E} (hF : ContDiff ℝ 3 F) (p v : M) :
    iteratedDeriv 3 (fun s : ℝ ↦ F (p + s • v)) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) p v v v := by
  let ev : (M →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  let G₁ : M → E := fun q ↦ ev (fderiv ℝ F q)
  have hG₁_c2 : ContDiff ℝ 2 G₁ := ev.contDiff.comp (hF.fderiv_right (m := 2) (by norm_num))
  have hd_line : _root_.deriv (fun t : ℝ ↦ F (p + t • v)) = fun s : ℝ ↦ G₁ (p + s • v) := by
    ext s
    have h1 : HasDerivAt (fun t : ℝ ↦ p + t • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add p
    exact ((hF.differentiable (by norm_num) (p + s • v)).hasFDerivAt.comp_hasDerivAt s h1).deriv
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hd_line,
    iteratedDeriv_two_line hG₁_c2 p v]
  have hfderiv_G₁ : fderiv ℝ G₁ = fun q : M ↦ ev.comp (fderiv ℝ (fderiv ℝ F) q) := by
    ext q w
    have hDF_diff := (hF.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) q
    have hg : G₁ = ev ∘ fderiv ℝ F := rfl
    rw [hg, (ev.hasFDerivAt.comp q hDF_diff.hasFDerivAt).fderiv]
  let post : (M →L[ℝ] M →L[ℝ] E) →L[ℝ] (M →L[ℝ] E) := ContinuousLinearMap.postcomp M ev
  have hD2F_diff := ((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    le_rfl).differentiable one_ne_zero p
  have hcomp2 : HasFDerivAt (fderiv ℝ G₁) (post.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) p)) p := by
    rw [hfderiv_G₁]
    exact post.hasFDerivAt.comp p hD2F_diff.hasFDerivAt
  rw [hcomp2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply]
  rfl

private lemma clm_iteratedDeriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) :
    ∀ (n : ℕ) {γ : ℝ → E}, ContDiff ℝ n γ →
      iteratedDeriv n (fun s : ℝ ↦ ℓ (γ s)) 0 = ℓ (iteratedDeriv n γ 0)
  | 0, γ, _ => by simp
  | n + 1, γ, hγ => by
    have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by exact_mod_cast Nat.succ_pos n)
    have hderiv_eq : _root_.deriv (fun s : ℝ ↦ ℓ (γ s)) = fun s : ℝ ↦ ℓ (_root_.deriv γ s) :=
      funext fun s ↦ (ℓ.hasFDerivAt.comp_hasDerivAt s
        (hγ1.differentiable one_ne_zero s).hasDerivAt).deriv
    have hdγ_cn : ContDiff ℝ n (_root_.deriv γ) := by
      rw [show _root_.deriv γ = fun s ↦ fderiv ℝ γ s 1 from
        funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact ((hγ : ContDiff ℝ ((n : ℕ∞ω) + 1) γ).fderiv_right (m := n) le_rfl).clm_apply
        contDiff_const
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_eq,
      clm_iteratedDeriv_comp ℓ n hdγ_cn]

private lemma integrable_torusCosMode_sub_mul {L : ℝ} [Fact (0 < L)] {W_even : AddCircle L → ℝ}
    (hW_int : Integrable W_even volume) (x : AddCircle L) (m : ℕ) :
    Integrable (fun y : AddCircle L ↦ W_even (x - y) * torusCosMode L m y) := by
  have hW_sub : Integrable (fun y : AddCircle L ↦ W_even (x - y)) :=
    (measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding |>.mpr hW_int
  have hbdd : ∃ C : ℝ, ∀ y : AddCircle L, ‖torusCosMode L m y‖ ≤ C := by
    cases m with
    | zero =>
      exact ⟨Real.sqrt (1 / L), fun y ↦ by
        rw [torusCosMode_zero, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]⟩
    | succ n =>
      refine ⟨Real.sqrt (2 / L), fun y ↦ ?_⟩
      induction y using QuotientAddGroup.induction_on with
      | H t =>
        rw [torusCosMode_coe_succ, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  obtain ⟨C, hC⟩ := hbdd
  exact (hW_sub.bdd_mul (continuous_torusCosMode L m).aestronglyMeasurable
    (Eventually.of_forall hC)).congr (Eventually.of_forall fun y ↦ mul_comm _ _)

private lemma periodicConv_linear_combo {L : ℝ} [Fact (0 < L)] {W_even : AddCircle L → ℝ}
    (hW_int : Integrable W_even volume) (a' b' : ℝ) (k : ℕ) (x : AddCircle L) :
    periodicConv L W_even
        (fun y : AddCircle L ↦ L⁻¹ + a' * torusCosMode L k y + b' * torusCosMode L (2 * k) y) x =
      periodicConv L W_even (fun _ ↦ L⁻¹) x +
        a' * periodicConv L W_even (torusCosMode L k) x +
        b' * periodicConv L W_even (torusCosMode L (2 * k)) x := by
  have hW_sub : Integrable (fun y : AddCircle L ↦ W_even (x - y)) :=
    (measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding |>.mpr hW_int
  have hint_hom : Integrable (fun y : AddCircle L ↦ W_even (x - y) * L⁻¹) := hW_sub.mul_const L⁻¹
  have hint_k : Integrable (fun y : AddCircle L ↦ a' * (W_even (x - y) * torusCosMode L k y)) :=
    (integrable_torusCosMode_sub_mul hW_int x k).const_mul a'
  have hint_2k :
      Integrable (fun y : AddCircle L ↦ b' * (W_even (x - y) * torusCosMode L (2 * k) y)) :=
    (integrable_torusCosMode_sub_mul hW_int x (2 * k)).const_mul b'
  simp only [periodicConv_def]
  have hrew : (fun y : AddCircle L ↦
      W_even (x - y) * (L⁻¹ + a' * torusCosMode L k y + b' * torusCosMode L (2 * k) y)) =
      (fun y ↦ (W_even (x - y) * L⁻¹ + a' * (W_even (x - y) * torusCosMode L k y)) +
        b' * (W_even (x - y) * torusCosMode L (2 * k) y)) := by
    ext y; ring
  have h1 : (∫ y : AddCircle L, (W_even (x - y) * L⁻¹ +
      a' * (W_even (x - y) * torusCosMode L k y)) +
      b' * (W_even (x - y) * torusCosMode L (2 * k) y)) =
      (∫ y : AddCircle L, W_even (x - y) * L⁻¹ +
        a' * (W_even (x - y) * torusCosMode L k y)) +
      ∫ y : AddCircle L, b' * (W_even (x - y) * torusCosMode L (2 * k) y) :=
    integral_add (hint_hom.add hint_k) hint_2k
  have h2 : (∫ y : AddCircle L, W_even (x - y) * L⁻¹ +
      a' * (W_even (x - y) * torusCosMode L k y)) =
      (∫ y : AddCircle L, W_even (x - y) * L⁻¹) +
      ∫ y : AddCircle L, a' * (W_even (x - y) * torusCosMode L k y) :=
    integral_add hint_hom hint_k
  rw [hrew, h1, h2, integral_const_mul, integral_const_mul]

private lemma mvEvenResidual_basis_proj_eq (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0) (a b : ℝ) (j : ℕ) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let φ : evenL2Submodule L := a • evenCosBasis L k + b • evenCosBasis L (2 * k)
    let r : ℝ := cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) /
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let g : AddCircle L → ℝ :=
      fun x ↦ L * (a * torusCosMode L k x + b * r * torusCosMode L (2 * k) x)
    ∀ s : ℝ,
      ⟪mvEvenResidual L σ W (κ₀, s • φ), evenCosBasis L j⟫_ℝ =
        expWeightedIntegral L g (torusCosMode L j) s /
          expWeightedIntegral L g (fun _ ↦ 1) s -
          ⟪homogeneousL2 L, torusCosModeL2 L j⟫_ℝ - s * ⟪φ, evenCosBasis L j⟫_ℝ := by
  intro κ₀ φ r g s
  have hL : 0 < L := Fact.out
  have hWeven := (mem_evenL2Submodule_iff L W.1).mp W.2
  have hφ_coe : (φ.1 : AddCircle L → ℝ) =ᵐ[volume]
      fun x : AddCircle L ↦ a * torusCosMode L k x + b * torusCosMode L (2 * k) x := by
    have h1 := Lp.coeFn_add (a • (evenCosBasis L k : Lp ℝ 2 (volume : Measure (AddCircle L))))
      (b • (evenCosBasis L (2 * k) : Lp ℝ 2 (volume : Measure (AddCircle L))))
    have h2 := Lp.coeFn_smul a (evenCosBasis L k : Lp ℝ 2 (volume : Measure (AddCircle L)))
    have h3 := Lp.coeFn_smul b (evenCosBasis L (2 * k) : Lp ℝ 2 (volume : Measure (AddCircle L)))
    filter_upwards [h1, h2, h3, torusCosModeL2_ae_eq L k, torusCosModeL2_ae_eq L (2 * k)] with
      x hx1 hx2 hx3 htk ht2k
    have hsum_eq : (a • (evenCosBasis L k : Lp ℝ 2 (volume : Measure (AddCircle L))) +
        b • (evenCosBasis L (2 * k) : Lp ℝ 2 (volume : Measure (AddCircle L)))) = φ.1 := rfl
    rw [← hsum_eq, hx1, Pi.add_apply, hx2, hx3]
    simp only [Pi.smul_apply, smul_eq_mul, evenCosBasis_apply]
    rw [htk, ht2k]
  have hustate_ae : ((homogeneousL2 L + (s • φ).1 : Lp ℝ 2 (volume : Measure (AddCircle L))) :
      AddCircle L → ℝ) =ᵐ[volume]
      fun x : AddCircle L ↦
        L⁻¹ + (s * a) * torusCosMode L k x + (s * b) * torusCosMode L (2 * k) x := by
    have h1 := Lp.coeFn_add (homogeneousL2 L) (s • φ.1)
    have h2 := Lp.coeFn_smul s φ.1
    filter_upwards [h1, h2, homogeneousL2_ae_eq L, hφ_coe] with x hx1 hx2 hhom hφx
    change ((homogeneousL2 L + s • φ.1 : Lp ℝ 2 (volume : Measure (AddCircle L))) :
      AddCircle L → ℝ) x = _
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hhom, hφx]
    ring
  let W_even : AddCircle L → ℝ :=
    fun y ↦ ((W.1 : AddCircle L → ℝ) y + (W.1 : AddCircle L → ℝ) (-y)) / 2
  have hW_int : Integrable (W.1 : AddCircle L → ℝ) := (Lp.memLp W.1).integrable one_le_two
  have hWeven_int : Integrable W_even := (hW_int.add hW_int.comp_neg).div_const 2
  have hWeven_pt : ∀ y : AddCircle L, W_even (-y) = W_even y := fun y ↦ by
    dsimp only [W_even]
    rw [neg_neg, add_comm]
  have hW_ae : W_even =ᵐ[volume] (W.1 : AddCircle L → ℝ) := by
    filter_upwards [hWeven] with y hy
    dsimp only [W_even]
    rw [hy]
    ring
  have hcoeff_eq : ∀ m : ℕ,
      cosFourierCoeff L W_even m = cosFourierCoeff L (W.1 : AddCircle L → ℝ) m := fun m ↦ by
    rw [cosFourierCoeff_def, cosFourierCoeff_def]
    exact integral_congr_ae (by filter_upwards [hW_ae] with y hy; rw [hy])
  let c₀ : ℝ := (-σ⁻¹ * κ₀) * (L⁻¹ * ∫ y : AddCircle L, W_even y)
  have hconv_eq : ∀ x : AddCircle L,
      (-σ⁻¹ * κ₀) * periodicConv L W.1
        ((homogeneousL2 L + (s • φ).1 : Lp ℝ 2 (volume : Measure (AddCircle L))) :
          AddCircle L → ℝ) x = c₀ + s * g x := by
    intro x
    rw [periodicConv_ae_congr_p hW_ae.symm hustate_ae x,
      periodicConv_linear_combo hWeven_int (s * a) (s * b) k x,
      periodicConv_const_right,
      periodicConv_torusCosMode_right hWeven_int hWeven_pt hk x,
      periodicConv_torusCosMode_right hWeven_int hWeven_pt (by omega : 1 ≤ 2 * k) x,
      hcoeff_eq k, hcoeff_eq (2 * k)]
    have hprod_L : (-σ⁻¹ * κ₀) * Real.sqrt (L / 2) =
        L / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k := by
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hWk_ne : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k ≠ 0 := hWk.ne
      have hsq_ne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [κ₀]
      calc (-σ⁻¹ * (-σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k)) *
            Real.sqrt (L / 2)
          = (Real.sqrt (L / 2) * Real.sqrt (2 * L)) /
              cosFourierCoeff L (W.1 : AddCircle L → ℝ) k := by field_simp
        _ = L / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k := by
            rw [sqrt_half_mul_sqrt_two_mul hL]
    have hWk_ne : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k ≠ 0 := hWk.ne
    dsimp only [c₀, g, r]
    calc (-σ⁻¹ * κ₀) * ((L⁻¹ * ∫ y : AddCircle L, W_even y) +
          (s * a) * (Real.sqrt (L / 2) * cosFourierCoeff L (W.1 : AddCircle L → ℝ) k *
            torusCosMode L k x) +
          (s * b) * (Real.sqrt (L / 2) * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) *
            torusCosMode L (2 * k) x))
        = (-σ⁻¹ * κ₀) * (L⁻¹ * ∫ y : AddCircle L, W_even y) +
            s * a * ((-σ⁻¹ * κ₀) * Real.sqrt (L / 2)) *
              cosFourierCoeff L (W.1 : AddCircle L → ℝ) k * torusCosMode L k x +
            s * b * ((-σ⁻¹ * κ₀) * Real.sqrt (L / 2)) *
              cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) * torusCosMode L (2 * k) x := by
          ring
      _ = (-σ⁻¹ * κ₀) * (L⁻¹ * ∫ y : AddCircle L, W_even y) +
            s * (L * (a * torusCosMode L k x +
              b * (cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) /
                cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) *
                torusCosMode L (2 * k) x)) := by
          rw [hprod_L]
          field_simp
          ring
  have hcons_eq : ∀ x : AddCircle L,
      consistencyMap L σ κ₀ W.1
        ((homogeneousL2 L + (s • φ).1 : Lp ℝ 2 (volume : Measure (AddCircle L))) :
          AddCircle L → ℝ) x =
        Real.exp (s * g x) / expWeightedIntegral L g (fun _ ↦ 1) s := fun x ↦ by
    rw [consistencyMap_def, partitionFun_def]
    simp_rw [hconv_eq, Real.exp_add, integral_const_mul]
    simp only [expWeightedIntegral, mul_one]
    rw [mul_div_mul_left _ _ (Real.exp_ne_zero c₀)]
  have hres_inner : ⟪mvEvenResidual L σ W (κ₀, s • φ), evenCosBasis L j⟫_ℝ =
      ⟪consistencyL2Map L σ W.1 (κ₀, homogeneousL2 L + (s • φ).1), torusCosModeL2 L j⟫_ℝ -
        ⟪homogeneousL2 L, torusCosModeL2 L j⟫_ℝ - s * ⟪φ, evenCosBasis L j⟫_ℝ := by
    change ⟪(mvEvenResidual L σ W (κ₀, s • φ) : Lp ℝ 2 (volume : Measure (AddCircle L))),
      (evenCosBasis L j : Lp ℝ 2 (volume : Measure (AddCircle L)))⟫_ℝ = _
    rw [mvEvenResidual_def, evenCosBasis_apply, inner_sub_left, inner_add_left]
    have hsm : ⟪((s • φ : evenL2Submodule L) : Lp ℝ 2 (volume : Measure (AddCircle L))),
        torusCosModeL2 L j⟫_ℝ = s * ⟪φ, evenCosBasis L j⟫_ℝ := by
      rw [SetLike.val_smul, inner_smul_left]
      simp only [conj_trivial, ← evenCosBasis_apply]
      rfl
    rw [hsm]
    ring
  rw [hres_inner]
  congr 2
  rw [MeasureTheory.L2.inner_def]
  have hint_eq : (∫ x : AddCircle L,
      ⟪(consistencyL2Map L σ W.1 (κ₀, homogeneousL2 L + (s • φ).1) : AddCircle L → ℝ) x,
        (torusCosModeL2 L j : AddCircle L → ℝ) x⟫_ℝ) =
      ∫ x : AddCircle L,
        (Real.exp (s * g x) / expWeightedIntegral L g (fun _ ↦ 1) s) * torusCosMode L j x := by
    refine integral_congr_ae ?_
    filter_upwards [torusCosModeL2_ae_eq L j,
      consistencyL2Map_ae_eq L σ W.1 κ₀ (homogeneousL2 L + (s • φ).1)] with x htj hcx
    simp only [RCLike.inner_apply, conj_trivial]
    have hcx' : (consistencyL2Map L σ W.1 (κ₀, homogeneousL2 L + (s • φ).1) :
        AddCircle L → ℝ) x =
        consistencyMap L σ κ₀ W.1
          ((homogeneousL2 L + (s • φ).1 : Lp ℝ 2 (volume : Measure (AddCircle L))) :
            AddCircle L → ℝ) x := hcx
    rw [htj, hcx', hcons_eq x, mul_comm]
  rw [hint_eq]
  simp_rw [div_mul_eq_mul_div, integral_div, expWeightedIntegral]

private lemma mvEvenResidual_snd_fderiv_eval (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0) (a b : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let φ : evenL2Submodule L := a • evenCosBasis L k + b • evenCosBasis L (2 * k)
    let r : ℝ := cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) /
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let g : AddCircle L → ℝ :=
      fun x ↦ L * (a * torusCosMode L k x + b * r * torusCosMode L (2 * k) x)
    ⟪fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, φ) (0, φ), evenCosBasis L j⟫_ℝ =
      (1 / L) * ∫ x : AddCircle L, g x ^ 2 * torusCosMode L j x := by
  intro κ₀ φ r g
  have hL : 0 < L := Fact.out
  let F := mvEvenResidual L σ W
  let p₀ : ℝ × evenL2Submodule L := (κ₀, 0)
  let v : ℝ × evenL2Submodule L := (0, φ)
  have hF_c3 : ContDiff ℝ 3 F := (contDiff_mvEvenResidual L σ W).of_le le_top
  have hγ_c3 : ContDiff ℝ 3 (fun s : ℝ ↦ F (p₀ + s • v)) :=
    hF_c3.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hinner_d2 : ⟪fderiv ℝ (fderiv ℝ F) p₀ v v, evenCosBasis L j⟫_ℝ =
      iteratedDeriv 2 (fun s : ℝ ↦ ⟪F (κ₀, s • φ), evenCosBasis L j⟫_ℝ) 0 := by
    rw [real_inner_comm, ← iteratedDeriv_two_line (hF_c3.of_le (by norm_num)) p₀ v]
    have hcomp_d :=
      clm_iteratedDeriv_comp (innerSL ℝ (evenCosBasis L j)) 2 (hγ_c3.of_le (by norm_num))
    simp only [innerSL_apply_apply] at hcomp_d
    rw [← hcomp_d]
    congr 1
    ext s
    rw [real_inner_comm]
    simp [p₀, v]
  let N : ℝ → ℝ := expWeightedIntegral L g (torusCosMode L j)
  let D : ℝ → ℝ := expWeightedIntegral L g (fun _ ↦ 1)
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_const.mul (continuous_torusCosMode L k)).add
      (continuous_const.mul (continuous_torusCosMode L (2 * k))))
  have hN_c3 : ContDiff ℝ 3 N :=
    contDiff_expWeightedIntegral hg_cont 3 (continuous_torusCosMode L j)
  have hD_c3 : ContDiff ℝ 3 D := contDiff_expWeightedIntegral hg_cont 3 continuous_const
  have hD_ne : ∀ s : ℝ, D s ≠ 0 := fun s ↦ (expWeightedIntegral_one_pos g hg_cont s).ne'
  have hD0 : D 0 = L := by
    dsimp only [D]
    rw [expWeightedIntegral_zero, integral_const, smul_eq_mul, Measure.real_def,
      AddCircle.measure_univ, ENNReal.toReal_ofReal hL.le, mul_one]
  have hdD0 : _root_.deriv D 0 = 0 := by
    dsimp only [D]
    rw [deriv_expWeightedIntegral hg_cont continuous_const, expWeightedIntegral_zero]
    have hint_k := integrable_torus_continuous_p
      (fun x : AddCircle L ↦ (L * a) * torusCosMode L k x)
      (continuous_const.mul (continuous_torusCosMode L k))
    have hint_2k := integrable_torus_continuous_p
      (fun x : AddCircle L ↦ (L * (b * r)) * torusCosMode L (2 * k) x)
      (continuous_const.mul (continuous_torusCosMode L (2 * k)))
    have hrew : (fun x : AddCircle L ↦ g x * 1) =
        fun x : AddCircle L ↦ (L * a) * torusCosMode L k x +
          (L * (b * r)) * torusCosMode L (2 * k) x := by
      ext x
      dsimp only [g]
      ring
    rw [hrew, integral_add hint_k hint_2k, integral_const_mul, integral_const_mul,
      integral_torusCosMode_eq_zero hk, integral_torusCosMode_eq_zero (by omega : 1 ≤ 2 * k),
      mul_zero, mul_zero, add_zero]
  have hN0 : N 0 = 0 := by
    dsimp only [N]
    rw [expWeightedIntegral_zero, integral_torusCosMode_eq_zero hj]
  have hq := (quotient_iteratedDeriv_two_three_zero hL.ne' hN_c3 hD_c3 hD_ne hD0 hdD0 hN0).1
  let Q : ℝ → ℝ := fun s ↦ N s / D s
  let A : ℝ → ℝ := fun s ↦ ⟪homogeneousL2 L, torusCosModeL2 L j⟫_ℝ + s * ⟪φ, evenCosBasis L j⟫_ℝ
  have hproj : (fun s : ℝ ↦ ⟪F (κ₀, s • φ), evenCosBasis L j⟫_ℝ) = Q - A := by
    ext s
    dsimp only [Pi.sub_apply, Q, A]
    rw [mvEvenResidual_basis_proj_eq L σ hσ W hk hWk a b j s]
    ring
  have hQ_c2 : ContDiff ℝ 2 Q := (hN_c3.div hD_c3 hD_ne).of_le (by norm_num)
  have haff_c2 : ContDiff ℝ 2 A := contDiff_const.add (contDiff_id.mul contDiff_const)
  have haff_d2 : iteratedDeriv 2 A 0 = 0 := by
    have hd1 : _root_.deriv A = fun _ : ℝ ↦ ⟪φ, evenCosBasis L j⟫_ℝ :=
      funext fun s ↦ by dsimp only [A]; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const']
  rw [hinner_d2, hproj, iteratedDeriv_sub hQ_c2.contDiffAt haff_c2.contDiffAt, haff_d2, sub_zero,
    hq, iteratedDeriv_two_expWeightedIntegral_zero hg_cont (continuous_torusCosMode L j),
    div_eq_inv_mul, one_div]

private lemma mvEvenResidual_snd_fderiv_self (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, v₀) =
      Real.sqrt (L / 2) • evenCosBasis L (2 * k) := by
  intro κ₀ v₀
  have hL : 0 < L := Fact.out
  have hv₀_eq : v₀ = (1 : ℝ) • evenCosBasis L k + (0 : ℝ) • evenCosBasis L (2 * k) := by
    refine Subtype.ext ?_
    simp [v₀]
  apply (evenCosBasis L).repr.injective
  ext j
  rw [map_smul, (evenCosBasis L).repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, HilbertBasis.repr_apply_apply, real_inner_comm]
  cases j with
  | zero =>
    let r : ℝ := cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) /
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    have hline0 : (fun s : ℝ ↦ ⟪mvEvenResidual L σ W (κ₀, s • v₀), evenCosBasis L 0⟫_ℝ) =
        fun _ : ℝ ↦ 0 := by
      ext s
      rw [hv₀_eq, mvEvenResidual_basis_proj_eq L σ hσ W hk hWk 1 0 0 s]
      have hN0 : expWeightedIntegral L
          (fun x ↦ L * (1 * torusCosMode L k x + 0 * r * torusCosMode L (2 * k) x))
          (torusCosMode L 0) s =
          Real.sqrt (1 / L) * expWeightedIntegral L
            (fun x ↦ L * (1 * torusCosMode L k x + 0 * r * torusCosMode L (2 * k) x))
            (fun _ ↦ 1) s := by
        simp only [expWeightedIntegral, torusCosMode_zero, mul_one]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      have hD_ne : expWeightedIntegral L
          (fun x ↦ L * (1 * torusCosMode L k x + 0 * r * torusCosMode L (2 * k) x))
          (fun _ ↦ 1) s ≠ 0 :=
        (expWeightedIntegral_one_pos _
          (continuous_const.mul ((continuous_const.mul (continuous_torusCosMode L k)).add
            (continuous_const.mul (continuous_torusCosMode L (2 * k))))) s).ne'
      rw [hN0, mul_div_cancel_right₀ _ hD_ne]
      have hhom0 : ⟪homogeneousL2 L, torusCosModeL2 L 0⟫_ℝ = Real.sqrt (1 / L) := by
        rw [MeasureTheory.L2.inner_def]
        have hint : (∫ x : AddCircle L,
            ⟪(homogeneousL2 L : AddCircle L → ℝ) x,
              (torusCosModeL2 L 0 : AddCircle L → ℝ) x⟫_ℝ) =
            ∫ _ : AddCircle L, Real.sqrt (1 / L) * L⁻¹ := by
          refine integral_congr_ae ?_
          filter_upwards [torusCosModeL2_ae_eq L 0, homogeneousL2_ae_eq L] with x h1 h2
          simp only [RCLike.inner_apply, conj_trivial]
          rw [h1, torusCosMode_zero, h2]
        rw [hint, integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
          ENNReal.toReal_ofReal hL.le]
        have hL_ne : L ≠ 0 := hL.ne'
        field_simp
      have hφ0 : ⟪(1 : ℝ) • evenCosBasis L k + (0 : ℝ) • evenCosBasis L (2 * k),
          evenCosBasis L 0⟫_ℝ = 0 := by
        rw [one_smul, zero_smul, add_zero]
        have h := orthonormal_iff_ite.mp (evenCosBasis L).orthonormal k 0
        have hk0 : k ≠ 0 := by omega
        simpa [hk0] using h
      rw [hhom0, hφ0, mul_zero, sub_self, sub_zero]
    have hF_c3 : ContDiff ℝ 3 (mvEvenResidual L σ W) := (contDiff_mvEvenResidual L σ W).of_le le_top
    have hγ_c3 : ContDiff ℝ 3 (fun s : ℝ ↦
        mvEvenResidual L σ W ((κ₀, (0 : evenL2Submodule L)) + s • ((0 : ℝ), v₀))) :=
      hF_c3.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hinner_d2 : ⟪fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, v₀),
        evenCosBasis L 0⟫_ℝ =
        iteratedDeriv 2
          (fun s : ℝ ↦ ⟪mvEvenResidual L σ W (κ₀, s • v₀), evenCosBasis L 0⟫_ℝ) 0 := by
      rw [real_inner_comm, ← iteratedDeriv_two_line (hF_c3.of_le (by norm_num)) (κ₀, 0) (0, v₀)]
      have hcomp_d := clm_iteratedDeriv_comp (innerSL ℝ (evenCosBasis L 0)) 2
        (hγ_c3.of_le (by norm_num))
      simp only [innerSL_apply_apply] at hcomp_d
      rw [← hcomp_d]
      congr 1
      ext s
      rw [real_inner_comm]
      simp
    rw [hinner_d2, hline0]
    have h02k : (0 : ℕ) ≠ 2 * k := by omega
    simp [h02k]
  | succ m =>
    rw [hv₀_eq, mvEvenResidual_snd_fderiv_eval L σ hσ W hk hWk 1 0 (m + 1) (Nat.succ_pos m)]
    let r : ℝ := cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) /
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    have hrew : (fun x : AddCircle L ↦
        (L * (1 * torusCosMode L k x + 0 * r * torusCosMode L (2 * k) x)) ^ 2 *
          torusCosMode L (m + 1) x) =
        fun x : AddCircle L ↦ L ^ 2 * (torusCosMode L k x ^ 2 * torusCosMode L (m + 1) x) := by
      ext x
      ring
    rw [hrew, integral_const_mul, integral_torusCosMode_sq_mul L hk (Nat.succ_pos m)]
    have hsqrt_eq : (1 / L) * (L ^ 2 * (1 / Real.sqrt (2 * L))) = Real.sqrt (L / 2) := by
      have hL_ne : L ≠ 0 := hL.ne'
      have hsq_ne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hmul := sqrt_half_mul_sqrt_two_mul hL
      calc (1 / L) * (L ^ 2 * (1 / Real.sqrt (2 * L)))
          = L / Real.sqrt (2 * L) := by field_simp
        _ = (Real.sqrt (L / 2) * Real.sqrt (2 * L)) / Real.sqrt (2 * L) := by rw [hmul]
        _ = Real.sqrt (L / 2) := by rw [mul_div_cancel_right₀ _ hsq_ne]
    by_cases hm : m + 1 = 2 * k
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), hm, Pi.single_eq_same, hsqrt_eq, mul_one]
    · have hm' : 2 * k ≠ m + 1 := Ne.symm hm
      rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), Pi.single_eq_of_ne hm'.symm,
        mul_zero, mul_zero, mul_zero]

private lemma mvEvenResidual_thrd_fderiv_self (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    ⟪fderiv ℝ (fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W))) (κ₀, 0) (0, v₀) (0, v₀) (0, v₀),
      v₀⟫_ℝ = -(3 / 2) * L := by
  intro κ₀ v₀
  have hL : 0 < L := Fact.out
  let F := mvEvenResidual L σ W
  let p₀ : ℝ × evenL2Submodule L := (κ₀, 0)
  let v : ℝ × evenL2Submodule L := (0, v₀)
  have hF_c3 : ContDiff ℝ 3 F := (contDiff_mvEvenResidual L σ W).of_le le_top
  have hγ_c3 : ContDiff ℝ 3 (fun s : ℝ ↦ F (p₀ + s • v)) :=
    hF_c3.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hv₀_eq : v₀ = (1 : ℝ) • evenCosBasis L k + (0 : ℝ) • evenCosBasis L (2 * k) := by
    refine Subtype.ext ?_
    simp [v₀]
  have hv₀_basis : v₀ = evenCosBasis L k := Subtype.ext (evenCosBasis_apply L k).symm
  have hinner_d3 : ⟪fderiv ℝ (fderiv ℝ (fderiv ℝ F)) p₀ v v v, v₀⟫_ℝ =
      iteratedDeriv 3 (fun s : ℝ ↦ ⟪F (κ₀, s • v₀), evenCosBasis L k⟫_ℝ) 0 := by
    rw [real_inner_comm, ← iteratedDeriv_three_line hF_c3 p₀ v, ← hv₀_basis]
    have hcomp_d := clm_iteratedDeriv_comp (innerSL ℝ v₀) 3 hγ_c3
    simp only [innerSL_apply_apply] at hcomp_d
    rw [← hcomp_d]
    congr 1
    ext s
    rw [real_inner_comm]
    simp [p₀, v, hv₀_basis]
  let r : ℝ := cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) /
    cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
  let g : AddCircle L → ℝ :=
    fun x ↦ L * (1 * torusCosMode L k x + 0 * r * torusCosMode L (2 * k) x)
  have hg_eq : g = fun x : AddCircle L ↦ L * torusCosMode L k x := by ext x; dsimp only [g]; ring
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_const.mul (continuous_torusCosMode L k)).add
      (continuous_const.mul (continuous_torusCosMode L (2 * k))))
  let N : ℝ → ℝ := expWeightedIntegral L g (torusCosMode L k)
  let D : ℝ → ℝ := expWeightedIntegral L g (fun _ ↦ 1)
  have hN_c3 : ContDiff ℝ 3 N :=
    contDiff_expWeightedIntegral hg_cont 3 (continuous_torusCosMode L k)
  have hD_c3 : ContDiff ℝ 3 D := contDiff_expWeightedIntegral hg_cont 3 continuous_const
  have hD_ne : ∀ s : ℝ, D s ≠ 0 := fun s ↦ (expWeightedIntegral_one_pos g hg_cont s).ne'
  have hD0 : D 0 = L := by
    dsimp only [D]
    rw [expWeightedIntegral_zero, integral_const, smul_eq_mul, Measure.real_def,
      AddCircle.measure_univ, ENNReal.toReal_ofReal hL.le, mul_one]
  have hdD0 : _root_.deriv D 0 = 0 := by
    dsimp only [D]
    rw [deriv_expWeightedIntegral hg_cont continuous_const, expWeightedIntegral_zero, hg_eq]
    have hrew : (fun x : AddCircle L ↦ (L * torusCosMode L k x) * 1) =
        fun x : AddCircle L ↦ L * torusCosMode L k x := by ext x; ring
    rw [hrew, integral_const_mul, integral_torusCosMode_eq_zero hk, mul_zero]
  have hN0 : N 0 = 0 := by
    dsimp only [N]
    rw [expWeightedIntegral_zero, integral_torusCosMode_eq_zero hk]
  have hq3 := (quotient_iteratedDeriv_two_three_zero hL.ne' hN_c3 hD_c3 hD_ne hD0 hdD0 hN0).2
  let Q : ℝ → ℝ := fun s ↦ N s / D s
  let A : ℝ → ℝ := fun s ↦ ⟪homogeneousL2 L, torusCosModeL2 L k⟫_ℝ + s * ⟪v₀, evenCosBasis L k⟫_ℝ
  have hproj : (fun s : ℝ ↦ ⟪F (κ₀, s • v₀), evenCosBasis L k⟫_ℝ) = Q - A := by
    ext s
    dsimp only [Pi.sub_apply, Q, A]
    rw [hv₀_eq, mvEvenResidual_basis_proj_eq L σ hσ W hk hWk 1 0 k s]
    have hlin : ⟪(1 : ℝ) • evenCosBasis L k + (0 : ℝ) • evenCosBasis L (2 * k),
        evenCosBasis L k⟫_ℝ = ⟪v₀, evenCosBasis L k⟫_ℝ := by rw [← hv₀_eq]
    rw [hlin]
    ring
  have hQ_c3 : ContDiff ℝ 3 Q := hN_c3.div hD_c3 hD_ne
  have haff_c3 : ContDiff ℝ 3 A := contDiff_const.add (contDiff_id.mul contDiff_const)
  have haff_d3 : iteratedDeriv 3 A 0 = 0 := by
    have hd1 : _root_.deriv A = fun _ : ℝ ↦ ⟪v₀, evenCosBasis L k⟫_ℝ :=
      funext fun s ↦ by dsimp only [A]; simp
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hd1, iteratedDeriv_succ,
      iteratedDeriv_one, deriv_const', deriv_const']
  have hdN0 : _root_.deriv N 0 = L := by
    dsimp only [N]
    rw [deriv_expWeightedIntegral hg_cont (continuous_torusCosMode L k), expWeightedIntegral_zero,
      hg_eq]
    have hrew : (fun x : AddCircle L ↦ (L * torusCosMode L k x) * torusCosMode L k x) =
        fun x : AddCircle L ↦ L * (torusCosMode L k x * torusCosMode L k x) := by ext x; ring
    rw [hrew, integral_const_mul, integral_torusCosMode_mul_eq_ite k k,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
  have hd2D0 : iteratedDeriv 2 D 0 = L ^ 2 := by
    dsimp only [D]
    rw [iteratedDeriv_two_expWeightedIntegral_zero hg_cont continuous_const, hg_eq]
    have hrew : (fun x : AddCircle L ↦ (L * torusCosMode L k x) ^ 2 * 1) =
        fun x : AddCircle L ↦ L ^ 2 * (torusCosMode L k x * torusCosMode L k x) := by ext x; ring
    rw [hrew, integral_const_mul, integral_torusCosMode_mul_eq_ite k k,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
  have hd3N0 : iteratedDeriv 3 N 0 = (3 / 2) * L ^ 2 := by
    dsimp only [N]
    rw [iteratedDeriv_three_expWeightedIntegral_zero hg_cont (continuous_torusCosMode L k), hg_eq]
    have hrew : (fun x : AddCircle L ↦ (L * torusCosMode L k x) ^ 3 * torusCosMode L k x) =
        fun x : AddCircle L ↦ L ^ 3 * torusCosMode L k x ^ 4 := by ext x; ring
    rw [hrew, integral_const_mul, integral_torusCosMode_pow_four L hk]
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp
  rw [hinner_d3, hproj, iteratedDeriv_sub hQ_c3.contDiffAt haff_c3.contDiffAt,
    haff_d3, sub_zero, hq3, hd3N0, hdN0, hd2D0]
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp
  ring

private lemma mvEvenResidual_snd_fderiv_cross (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    let v₂ : evenL2Submodule L := evenCosBasis L (2 * k)
    ⟪fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, v₂), v₀⟫_ℝ =
      Real.sqrt (L / 2) *
        (cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) /
          cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) := by
  intro κ₀ v₀ v₂
  have hL : 0 < L := Fact.out
  let F := mvEvenResidual L σ W
  let D2 := fderiv ℝ (fderiv ℝ F) (κ₀, 0)
  have hv₀_basis : v₀ = evenCosBasis L k := Subtype.ext (evenCosBasis_apply L k).symm
  have hsymm : D2 (0, v₂) (0, v₀) = D2 (0, v₀) (0, v₂) :=
    (contDiff_mvEvenResidual L σ W).contDiffAt.isSymmSndFDerivAt (by simp) (0, v₂) (0, v₀)
  have hpol : D2 (0, v₀ + v₂) (0, v₀ + v₂) =
      D2 (0, v₀) (0, v₀) + (2 : ℝ) • D2 (0, v₀) (0, v₂) + D2 (0, v₂) (0, v₂) := by
    have hpair : ((0 : ℝ), v₀ + v₂) = ((0 : ℝ), v₀) + ((0 : ℝ), v₂) := by ext <;> simp
    rw [hpair, map_add]
    simp only [add_apply, map_add, hsymm, two_smul]
    abel
  have hpol_inner : 2 * ⟪D2 (0, v₀) (0, v₂), evenCosBasis L k⟫_ℝ =
      ⟪D2 (0, v₀ + v₂) (0, v₀ + v₂), evenCosBasis L k⟫_ℝ -
        ⟪D2 (0, v₀) (0, v₀), evenCosBasis L k⟫_ℝ -
        ⟪D2 (0, v₂) (0, v₂), evenCosBasis L k⟫_ℝ := by
    have h1 : ⟪D2 (0, v₀ + v₂) (0, v₀ + v₂), evenCosBasis L k⟫_ℝ =
        ⟪D2 (0, v₀) (0, v₀), evenCosBasis L k⟫_ℝ +
          2 * ⟪D2 (0, v₀) (0, v₂), evenCosBasis L k⟫_ℝ +
          ⟪D2 (0, v₂) (0, v₂), evenCosBasis L k⟫_ℝ := by
      rw [hpol, inner_add_left, inner_add_left, inner_smul_left]
      simp only [conj_trivial]
    linarith
  have h11 := mvEvenResidual_snd_fderiv_eval L σ hσ W hk hWk 1 1 k hk
  have h10 := mvEvenResidual_snd_fderiv_eval L σ hσ W hk hWk 1 0 k hk
  have h01 := mvEvenResidual_snd_fderiv_eval L σ hσ W hk hWk 0 1 k hk
  have hφ11 : (1 : ℝ) • evenCosBasis L k + (1 : ℝ) • evenCosBasis L (2 * k) = v₀ + v₂ := by
    rw [one_smul, one_smul, hv₀_basis]
  have hφ10 : (1 : ℝ) • evenCosBasis L k + (0 : ℝ) • evenCosBasis L (2 * k) = v₀ := by
    rw [one_smul, zero_smul, add_zero, hv₀_basis]
  have hφ01 : (0 : ℝ) • evenCosBasis L k + (1 : ℝ) • evenCosBasis L (2 * k) = v₂ := by
    rw [zero_smul, one_smul, zero_add]
  rw [hφ11] at h11
  rw [hφ10] at h10
  rw [hφ01] at h01
  change ⟪D2 (0, v₀ + v₂) (0, v₀ + v₂), evenCosBasis L k⟫_ℝ = _ at h11
  change ⟪D2 (0, v₀) (0, v₀), evenCosBasis L k⟫_ℝ = _ at h10
  change ⟪D2 (0, v₂) (0, v₂), evenCosBasis L k⟫_ℝ = _ at h01
  let r : ℝ := cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) /
    cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
  let f11 : AddCircle L → ℝ := fun x ↦
    (L * (1 * torusCosMode L k x + 1 * r * torusCosMode L (2 * k) x)) ^ 2 * torusCosMode L k x
  let f10 : AddCircle L → ℝ := fun x ↦
    (L * (1 * torusCosMode L k x + 0 * r * torusCosMode L (2 * k) x)) ^ 2 * torusCosMode L k x
  let f01 : AddCircle L → ℝ := fun x ↦
    (L * (0 * torusCosMode L k x + 1 * r * torusCosMode L (2 * k) x)) ^ 2 * torusCosMode L k x
  have hint : ∀ u v : ℝ, Integrable (fun x : AddCircle L ↦
      (L * (u * torusCosMode L k x + v * r * torusCosMode L (2 * k) x)) ^ 2 *
        torusCosMode L k x) := fun u v ↦ integrable_torus_continuous_p
    (fun x : AddCircle L ↦
      (L * (u * torusCosMode L k x + v * r * torusCosMode L (2 * k) x)) ^ 2 * torusCosMode L k x)
    (((continuous_const.mul ((continuous_const.mul (continuous_torusCosMode L k)).add
      (continuous_const.mul (continuous_torusCosMode L (2 * k))))).pow 2).mul
      (continuous_torusCosMode L k))
  have hdiff_int : ⟪D2 (0, v₀ + v₂) (0, v₀ + v₂), evenCosBasis L k⟫_ℝ -
      ⟪D2 (0, v₀) (0, v₀), evenCosBasis L k⟫_ℝ -
      ⟪D2 (0, v₂) (0, v₂), evenCosBasis L k⟫_ℝ =
      2 * (Real.sqrt (L / 2) * r) := by
    have h11' : ⟪D2 (0, v₀ + v₂) (0, v₀ + v₂), evenCosBasis L k⟫_ℝ = (1 / L) * ∫ x, f11 x := h11
    have h10' : ⟪D2 (0, v₀) (0, v₀), evenCosBasis L k⟫_ℝ = (1 / L) * ∫ x, f10 x := h10
    have h01' : ⟪D2 (0, v₂) (0, v₂), evenCosBasis L k⟫_ℝ = (1 / L) * ∫ x, f01 x := h01
    have hint110 : Integrable (fun x : AddCircle L ↦ f11 x - f10 x) := (hint 1 1).sub (hint 1 0)
    have hint01 : Integrable f01 := hint 0 1
    rw [h11', h10', h01', ← mul_sub, ← integral_sub (hint 1 1) (hint 1 0), ← mul_sub,
      ← integral_sub hint110 hint01]
    have hrew : (fun x : AddCircle L ↦ (f11 x - f10 x) - f01 x) = fun x : AddCircle L ↦
        (2 * L ^ 2 * r) * (torusCosMode L k x ^ 2 * torusCosMode L (2 * k) x) := by
      ext x
      dsimp only [f11, f10, f01]
      ring
    rw [hrew, integral_const_mul, integral_torusCosMode_sq_mul L hk (by omega : 1 ≤ 2 * k),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hsq_ne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnum : 2 * L ^ 2 * r * (1 / Real.sqrt (2 * L)) = 2 * L * (Real.sqrt (L / 2) * r) := by
      calc 2 * L ^ 2 * r * (1 / Real.sqrt (2 * L))
          = 2 * (L * L) * r / Real.sqrt (2 * L) := by ring
        _ = 2 * (L * (Real.sqrt (L / 2) * Real.sqrt (2 * L))) * r / Real.sqrt (2 * L) := by
              rw [sqrt_half_mul_sqrt_two_mul hL]
        _ = 2 * L * (Real.sqrt (L / 2) * r) * (Real.sqrt (2 * L) / Real.sqrt (2 * L)) := by ring
        _ = 2 * L * (Real.sqrt (L / 2) * r) := by rw [div_self hsq_ne, mul_one]
    rw [hnum]
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp
  have hfinal : ⟪D2 (0, v₀) (0, v₂), evenCosBasis L k⟫_ℝ = Real.sqrt (L / 2) * r := by linarith
  have hlhs : ⟪D2 (0, v₀) (0, v₂), v₀⟫_ℝ = ⟪D2 (0, v₀) (0, v₂), evenCosBasis L k⟫_ℝ := by
    rw [hv₀_basis]
  exact hlhs.trans hfinal

private lemma mvEvenResidual_quad0 {L σ : ℝ} [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    innerSL ℝ v₀ (fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, v₀)) = 0 := by
  intro κ₀ v₀
  rw [mvEvenResidual_snd_fderiv_self L σ hσ W hk hWk, map_smul, smul_eq_mul]
  change Real.sqrt (L / 2) * ⟪v₀, evenCosBasis L (2 * k)⟫_ℝ = 0
  have hv₀_basis : v₀ = evenCosBasis L k := Subtype.ext (evenCosBasis_apply L k).symm
  rw [hv₀_basis]
  have h := orthonormal_iff_ite.mp (evenCosBasis L).orthonormal k (2 * k)
  have hk2k : k ≠ 2 * k := by omega
  rw [ite_eq_right_iff.mpr (fun heq ↦ (hk2k heq).elim)] at h
  rw [h, mul_zero]

private lemma mvEvenResidual_ker_innerSL {L σ : ℝ} [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    LinearMap.ker (innerSL ℝ v₀ : evenL2Submodule L →ₗ[ℝ] ℝ) =
      (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).range := by
  intro κ₀ v₀
  have hv₀_basis : v₀ = evenCosBasis L k := Subtype.ext (evenCosBasis_apply L k).symm
  have hsp_rew := range_spatialFDeriv_mvEvenResidual_eq L σ hσ W hk hWk hsimple
  dsimp only at hsp_rew
  rw [hsp_rew, hv₀_basis]
  ext ψ
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal_singleton_iff_inner_left]
  change innerSL ℝ (evenCosBasis L k) ψ = 0 ↔ ⟪ψ, evenCosBasis L k⟫_ℝ = 0
  rw [innerSL_apply_apply, real_inner_comm]

private lemma mvEvenResidual_snd_fderiv_corrector_inner (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k)
    {Z : Submodule ℝ (evenL2Submodule L)} (hZ_cl : IsClosed (Z : Set (evenL2Submodule L)))
    (hZ_compl : IsCompl
      (Submodule.span ℝ {⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩}) Z) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    let hCR := isCrandallRabinowitzAt_mvEvenResidual L σ hσ W hk hWk hsimple
    let Wc_k := cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let Wc_2k := cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k)
    let hmem_range := (mvEvenResidual_ker_innerSL hσ W hk hWk hsimple).symm ▸
      (mvEvenResidual_quad0 hσ W hk hWk)
    let w₂ := Bifurcation.crandallRabinowitzCorrector hCR hZ_cl hZ_compl hmem_range
    innerSL ℝ v₀ (fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, w₂)) =
      (L / 2) * (Wc_2k / (Wc_k - Wc_2k)) := by
  intro κ₀ v₀ hCR Wc_k Wc_2k hmem_range w₂
  have hL : 0 < L := Fact.out
  have hv₀_basis : v₀ = evenCosBasis L k := Subtype.ext (evenCosBasis_apply L k).symm
  have hd2_self : fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, v₀) =
      Real.sqrt (L / 2) • evenCosBasis L (2 * k) :=
    mvEvenResidual_snd_fderiv_self L σ hσ W hk hWk
  have hquad0 :
      innerSL ℝ v₀ (fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, v₀)) = 0 :=
    mvEvenResidual_quad0 hσ W hk hWk
  have hdiff_ne : Wc_k - Wc_2k ≠ 0 :=
    sub_ne_zero.mpr (hsimple (2 * k) (by omega) (by omega)).symm
  let v₂ : evenL2Submodule L := evenCosBasis L (2 * k)
  let c₂ : ℝ := Real.sqrt (L / 2) * Wc_k / (Wc_k - Wc_2k)
  have hL₀_v₂ : spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ v₂ =
      (Wc_2k / Wc_k - 1) • v₂ := by
    obtain ⟨m2, hm2⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ 2 * k)
    have hv₂_eq : v₂ = evenCosBasis L (m2 + 1) := by dsimp only [v₂]; rw [hm2]
    rw [hv₂_eq, spatialFDeriv_mvEvenResidual_basis, mvLinEig_succ]
    have hsq_ne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hWk_ne : Wc_k ≠ 0 := hWk.ne
    have hfac :
        -κ₀ * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m2 + 1) / (σ * Real.sqrt (2 * L)) =
        Wc_2k / Wc_k := by
      rw [← hm2]
      change -κ₀ * Wc_2k / (σ * Real.sqrt (2 * L)) = Wc_2k / Wc_k
      have hκ₀_def : κ₀ = -σ * Real.sqrt (2 * L) / Wc_k := rfl
      rw [hκ₀_def]
      field_simp
    rw [hfac]
  have hL₀_c₂v₂ : spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ (c₂ • v₂) =
      -fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, v₀) := by
    rw [map_smul, hL₀_v₂, smul_smul, hd2_self, ← neg_smul]
    congr 1
    have hWk_ne : Wc_k ≠ 0 := hWk.ne
    dsimp only [c₂]
    field_simp
    ring
  have hL₀_w₂ : spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ w₂ +
      fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, v₀) = 0 :=
    Bifurcation.spatialFDeriv_crandallRabinowitzCorrector_add hCR hZ_cl hZ_compl hmem_range
  have hsub_ker : w₂ - c₂ • v₂ ∈
      (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).ker := by
    rw [LinearMap.mem_ker]
    change spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ (w₂ - c₂ • v₂) = 0
    rw [map_sub, hL₀_c₂v₂, sub_neg_eq_add, hL₀_w₂]
  rw [hCR.ker_eq, Submodule.mem_span_singleton] at hsub_ker
  obtain ⟨α, hα⟩ := hsub_ker
  have hw₂_eq : w₂ = c₂ • v₂ + α • v₀ := eq_add_of_sub_eq' hα.symm
  have hpair : ((0 : ℝ), w₂) = c₂ • ((0 : ℝ), v₂) + α • ((0 : ℝ), v₀) := by
    ext <;> simp [hw₂_eq]
  rw [hpair, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hquad0, smul_zero, add_zero]
  have hcross := mvEvenResidual_snd_fderiv_cross L σ hσ W hk hWk
  change c₂ * ⟪v₀, fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0) (0, v₀) (0, v₂)⟫_ℝ = _
  rw [real_inner_comm, hcross]
  change c₂ * (Real.sqrt (L / 2) * (Wc_2k / Wc_k)) = (L / 2) * (Wc_2k / (Wc_k - Wc_2k))
  dsimp only [c₂]
  have hsq : Real.sqrt (L / 2) * Real.sqrt (L / 2) = L / 2 := Real.mul_self_sqrt (by positivity)
  have hWk_ne : Wc_k ≠ 0 := hWk.ne
  calc (Real.sqrt (L / 2) * Wc_k / (Wc_k - Wc_2k)) * (Real.sqrt (L / 2) * (Wc_2k / Wc_k))
      = (Real.sqrt (L / 2) * Real.sqrt (L / 2)) *
          ((Wc_k * (Wc_2k / Wc_k)) / (Wc_k - Wc_2k)) := by ring
    _ = (L / 2) * (Wc_2k / (Wc_k - Wc_2k)) := by rw [hsq, mul_div_cancel₀ _ hWk_ne]

private lemma mvEvenResidual_trans_inner {L σ : ℝ} [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    innerSL ℝ v₀ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ)
      (mvEvenResidual L σ W) 0) κ₀) v₀) = κ₀⁻¹ := by
  intro κ₀ v₀
  have hL : 0 < L := Fact.out
  have hv₀_basis : v₀ = evenCosBasis L k := Subtype.ext (evenCosBasis_apply L k).symm
  have hsp_fn : spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 =
      fun κ : ℝ ↦ κ • linearizedEvenCLM L σ W - ContinuousLinearMap.id ℝ (evenL2Submodule L) :=
    funext fun κ ↦ spatialFDeriv_mvEvenResidual_zero L σ κ W
  have hd_sp : HasDerivAt (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0)
      (linearizedEvenCLM L σ W) κ₀ := by
    rw [hsp_fn]
    simpa using ((hasDerivAt_id κ₀).smul_const (linearizedEvenCLM L σ W)).sub_const
      (ContinuousLinearMap.id ℝ (evenL2Submodule L))
  rw [hd_sp.deriv]
  obtain ⟨mk, hmk⟩ := Nat.exists_eq_add_one.mpr hk
  have hv₀_succ : v₀ = evenCosBasis L (mk + 1) := by rw [hv₀_basis, hmk]
  change ⟪v₀, linearizedEvenCLM L σ W v₀⟫_ℝ = κ₀⁻¹
  rw [hv₀_succ, linearizedEvenCLM_torusCosMode_succ, inner_smul_right, ← hv₀_succ,
    real_inner_self_eq_norm_sq, show ‖v₀‖ = 1 from norm_torusCosModeL2 L k, one_pow, mul_one,
    ← hmk]
  have hκ₀_def : κ₀ = -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k := rfl
  have hsq_ne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hWk_ne : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k ≠ 0 := hWk.ne
  rw [hκ₀_def]
  field_simp

private lemma pitchfork_curvature_algebra {L k0 w1 w2 : ℝ} (hk0 : k0 ≠ 0) (hdiff : w1 - w2 ≠ 0) :
    -(-(3 / 2) * L + 3 * ((L / 2) * (w2 / (w1 - w2)))) / (3 * k0⁻¹) =
      (L * k0 / 2) * ((w1 - 2 * w2) / (w1 - w2)) := by
  field_simp
  ring

/-- Pitchfork curvature formula along the bifurcating parameter curve `κCurve` of
`mvEvenResidual L σ W` at a simple negative cosine mode `k ≥ 1`:
`_root_.deriv κCurve 0 = 0` and
`iteratedDeriv 2 κCurve 0 = (L * κ_k^* / 2) * ((W_c(k) - 2 W_c(2k)) / (W_c(k) - W_c(2k)))`. -/
theorem iteratedDeriv_two_mvEvenResidual_param_zero (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k)
    {U : Set (ℝ × evenL2Submodule L)} (hU : IsOpen U)
    (hmem : (-σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k,
      (0 : evenL2Submodule L)) ∈ U)
    {m : ℕ∞} (hm : 2 ≤ m)
    (hF : ContDiffOn ℝ (m + 1 : ℕ∞) (mvEvenResidual L σ W) U)
    {Z : Submodule ℝ (evenL2Submodule L)} (hZ_cl : IsClosed (Z : Set (evenL2Submodule L)))
    (hZ_compl : IsCompl
      (Submodule.span ℝ {⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩}) Z) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let κCurve := Bifurcation.crandallRabinowitzParam hU hmem (one_le_two.trans hm) hF
      (isCrandallRabinowitzAt_mvEvenResidual L σ hσ W hk hWk hsimple) hZ_cl hZ_compl
    _root_.deriv κCurve 0 = 0 ∧
      iteratedDeriv 2 κCurve 0 =
        (L * κ₀ / 2) *
          ((cosFourierCoeff L (W.1 : AddCircle L → ℝ) k -
              2 * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k)) /
            (cosFourierCoeff L (W.1 : AddCircle L → ℝ) k -
              cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k))) := by
  intro κ₀ κCurve
  have hL : 0 < L := Fact.out
  have hker_ℓ₀ := mvEvenResidual_ker_innerSL hσ W hk hWk hsimple
  have hquad0 := mvEvenResidual_quad0 hσ W hk hWk
  dsimp only at hker_ℓ₀ hquad0
  obtain ⟨hd1_eq, hd2_eq⟩ := Bifurcation.iteratedDeriv_two_crandallRabinowitzParam_zero
    hU hmem hm hF (isCrandallRabinowitzAt_mvEvenResidual L σ hσ W hk hWk hsimple)
    hZ_cl hZ_compl hker_ℓ₀ hquad0
  refine ⟨hd1_eq, ?_⟩
  have hdiff_ne :
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) k -
        cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) ≠ 0 :=
    sub_ne_zero.mpr (hsimple (2 * k) (by omega) (by omega)).symm
  have hcross_term :=
    mvEvenResidual_snd_fderiv_corrector_inner L σ hσ W hk hWk hsimple hZ_cl hZ_compl
  have hthrd_term :
      innerSL ℝ (⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ : evenL2Submodule L)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W))) (κ₀, 0)
          (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)
          (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)
          (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)) = -(3 / 2) * L := by
    change ⟪(⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ : evenL2Submodule L),
      fderiv ℝ (fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W))) (κ₀, 0)
        (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)
        (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)
        (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)⟫_ℝ = -(3 / 2) * L
    rw [real_inner_comm]
    exact mvEvenResidual_thrd_fderiv_self L σ hσ W hk hWk
  have htrans_term := mvEvenResidual_trans_inner hσ W hk hWk
  dsimp only at hcross_term htrans_term
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hsq_ne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hWk_ne : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k ≠ 0 := hWk.ne
  have hκ₀_ne : κ₀ ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ_ne) hsq_ne) hWk_ne
  have hA : iteratedDeriv 2 κCurve 0 = _ := hd2_eq
  have hB :
      -(innerSL ℝ (⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ :
          evenL2Submodule L)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W))) (κ₀, 0)
          (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)
          (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)
          (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)) +
        3 * innerSL ℝ (⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ :
          evenL2Submodule L)
        (fderiv ℝ (fderiv ℝ (mvEvenResidual L σ W)) (κ₀, 0)
          (0, ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)
          (0, Bifurcation.crandallRabinowitzCorrector
            (isCrandallRabinowitzAt_mvEvenResidual L σ hσ W hk hWk hsimple) hZ_cl hZ_compl
            (hker_ℓ₀ ▸ hquad0)))) /
      (3 * innerSL ℝ (⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ :
          evenL2Submodule L)
        ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0) κ₀)
          ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩)) =
      (L * κ₀ / 2) *
        ((cosFourierCoeff L (W.1 : AddCircle L → ℝ) k -
            2 * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k)) /
          (cosFourierCoeff L (W.1 : AddCircle L → ℝ) k -
            cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k))) := by
    rw [hthrd_term, hcross_term, htrans_term]
    exact pitchfork_curvature_algebra hκ₀_ne hdiff_ne
  refine hA.trans (Eq.trans ?_ hB)
  simp only [map_add, map_smul, smul_eq_mul]
  rfl

private lemma crandallRabinowitzParam_germ_unique_top (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k)
    {Z : Submodule ℝ (evenL2Submodule L)} (hZ_cl : IsClosed (Z : Set (evenL2Submodule L)))
    (hZ_compl : IsCompl
      (Submodule.span ℝ {⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩}) Z) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let hCR := isCrandallRabinowitzAt_mvEvenResidual L σ hσ W hk hWk hsimple
    let hF_top : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (mvEvenResidual L σ W) univ :=
      (contDiff_mvEvenResidual L σ W).contDiffOn.of_le le_top
    let hF_c3 : ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) (mvEvenResidual L σ W) univ :=
      (contDiff_mvEvenResidual L σ W).contDiffOn.of_le le_top
    Bifurcation.crandallRabinowitzParam isOpen_univ (mem_univ (κ₀, 0))
        (le_top : (1 : ℕ∞) ≤ ⊤) hF_top hCR hZ_cl hZ_compl =ᶠ[𝓝 0]
      Bifurcation.crandallRabinowitzParam isOpen_univ (mem_univ (κ₀, 0))
        (one_le_two.trans (le_rfl : (2 : ℕ∞) ≤ 2)) hF_c3 hCR hZ_cl hZ_compl := by
  intro κ₀ hCR hF_top hF_c3
  have hex :=
    Bifurcation.exists_crandallRabinowitz_open_nhds isOpen_univ (mem_univ (κ₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hF_top hCR hZ_cl hZ_compl
  rcases hex with
    ⟨ε, hε, W', _, _, _, hμ_cd, hz_cd, _, _, _, _, _, hbr, _⟩
  have hIoo : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩
  have hμ_cont : ContinuousAt (Bifurcation.crandallRabinowitzParam isOpen_univ (mem_univ (κ₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hF_top hCR hZ_cl hZ_compl) 0 :=
    (hμ_cd.contDiffAt hIoo).continuousAt
  have hz_cont : ContinuousAt (Bifurcation.crandallRabinowitzCompl isOpen_univ (mem_univ (κ₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hF_top hCR hZ_cl hZ_compl) 0 :=
    (hz_cd.contDiffAt hIoo).continuousAt
  have hx_def := Bifurcation.crandallRabinowitzState_def isOpen_univ (mem_univ (κ₀, 0))
    (le_top : (1 : ℕ∞) ≤ ⊤) hF_top hCR hZ_cl hZ_compl
  have hsol : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      mvEvenResidual L σ W
        (Bifurcation.crandallRabinowitzParam isOpen_univ (mem_univ (κ₀, 0))
          (le_top : (1 : ℕ∞) ≤ ⊤) hF_top hCR hZ_cl hZ_compl s,
          s • ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ +
            s • (Bifurcation.crandallRabinowitzCompl isOpen_univ (mem_univ (κ₀, 0))
              (le_top : (1 : ℕ∞) ≤ ⊤) hF_top hCR hZ_cl hZ_compl s : evenL2Submodule L)) = 0 := by
    filter_upwards [nhdsWithin_le_nhds hIoo] with s hs
    have hbrs := (hbr s hs).2
    rw [hx_def s] at hbrs
    exact hbrs
  exact (Bifurcation.eventuallyEq_of_crandallRabinowitz_branch isOpen_univ (mem_univ (κ₀, 0))
    (one_le_two.trans (le_rfl : (2 : ℕ∞) ≤ 2)) hF_c3 hCR hZ_cl hZ_compl hμ_cont hz_cont
    (Bifurcation.crandallRabinowitzParam_zero _ _ _ _ _ _ _)
    (Bifurcation.crandallRabinowitzCompl_zero _ _ _ _ _ _ _) hsol).1

/-- **Supercritical pitchfork criterion** for `mvEvenResidual L σ W`: at any simple negative
cosine mode `k ≥ 1`, the global `univ` Crandall–Rabinowitz branch satisfies `κ'(0) = 0`, and if
`(W_c(k) - 2 W_c(2k)) / (W_c(k) - W_c(2k)) > 0` (in particular whenever `W_c(2k) = 0` or
`W_c(k) < 2 W_c(2k)`), then `0 < iteratedDeriv 2 κ 0` (supercritical bifurcation). -/
theorem supercritical_mv_crandallRabinowitz_branch (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k)
    (hsuper : 0 < (cosFourierCoeff L (W.1 : AddCircle L → ℝ) k -
        2 * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k)) /
      (cosFourierCoeff L (W.1 : AddCircle L → ℝ) k -
        cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k))) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    let Z_k : Submodule ℝ (evenL2Submodule L) := (Submodule.span ℝ {v₀})ᗮ
    have hZ_cl : IsClosed (Z_k : Set (evenL2Submodule L)) := Submodule.isClosed_orthogonal _
    have _hspan_cs : CompleteSpace (Submodule.span ℝ {v₀}) :=
      (Submodule.span ℝ {v₀}).isClosed_of_finiteDimensional.completeSpace_coe
    have hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z_k :=
      (Submodule.span ℝ {v₀}).isCompl_orthogonal
    have hF_c : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (mvEvenResidual L σ W) univ :=
      (contDiff_mvEvenResidual L σ W).contDiffOn.of_le le_top
    let κ := Bifurcation.crandallRabinowitzParam isOpen_univ (mem_univ (κ₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hF_c
      (isCrandallRabinowitzAt_mvEvenResidual L σ hσ W hk hWk hsimple) hZ_cl hZ_compl
    _root_.deriv κ 0 = 0 ∧ 0 < iteratedDeriv 2 κ 0 := by
  intro κ₀ v₀ Z_k hZ_cl _hspan_cs hZ_compl hF_c κ
  have hL : 0 < L := Fact.out
  have hnum_neg : -σ * Real.sqrt (2 * L) < 0 := by
    rw [neg_mul]
    exact neg_neg_of_pos (mul_pos hσ (Real.sqrt_pos.mpr (by positivity)))
  have hκ₀_pos : 0 < κ₀ := div_pos_of_neg_of_neg hnum_neg hWk
  have hF_c3 : ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) (mvEvenResidual L σ W) univ :=
    (contDiff_mvEvenResidual L σ W).contDiffOn.of_le le_top
  obtain ⟨hd1, hd2⟩ := iteratedDeriv_two_mvEvenResidual_param_zero L σ hσ W hk hWk hsimple
    isOpen_univ (mem_univ (κ₀, 0)) le_rfl hF_c3 hZ_cl hZ_compl
  have hgerm := crandallRabinowitzParam_germ_unique_top L σ hσ W hk hWk hsimple hZ_cl hZ_compl
  dsimp only at hgerm
  refine ⟨(hgerm.deriv_eq).trans hd1, ?_⟩
  rw [hgerm.iteratedDeriv_eq 2, hd2]
  exact mul_pos (half_pos (mul_pos hL hκ₀_pos)) hsuper

/-- **Subcritical pitchfork criterion** for `mvEvenResidual L σ W`: at any simple negative cosine
mode `k ≥ 1`, the global `univ` Crandall–Rabinowitz branch satisfies `κ'(0) = 0`, and if
`W_c(k) < W_c(2k) < W_c(k) / 2 < 0`, then `iteratedDeriv 2 κ 0 < 0` (subcritical
bifurcation). -/
theorem subcritical_mv_crandallRabinowitz_branch (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k)
    (hsub_lo : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k <
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k))
    (hsub_hi : 2 * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k) <
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    let Z_k : Submodule ℝ (evenL2Submodule L) := (Submodule.span ℝ {v₀})ᗮ
    have hZ_cl : IsClosed (Z_k : Set (evenL2Submodule L)) := Submodule.isClosed_orthogonal _
    have _hspan_cs : CompleteSpace (Submodule.span ℝ {v₀}) :=
      (Submodule.span ℝ {v₀}).isClosed_of_finiteDimensional.completeSpace_coe
    have hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z_k :=
      (Submodule.span ℝ {v₀}).isCompl_orthogonal
    have hF_c : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (mvEvenResidual L σ W) univ :=
      (contDiff_mvEvenResidual L σ W).contDiffOn.of_le le_top
    let κ := Bifurcation.crandallRabinowitzParam isOpen_univ (mem_univ (κ₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hF_c
      (isCrandallRabinowitzAt_mvEvenResidual L σ hσ W hk hWk hsimple) hZ_cl hZ_compl
    _root_.deriv κ 0 = 0 ∧ iteratedDeriv 2 κ 0 < 0 := by
  intro κ₀ v₀ Z_k hZ_cl _hspan_cs hZ_compl hF_c κ
  have hL : 0 < L := Fact.out
  have hnum_neg : -σ * Real.sqrt (2 * L) < 0 := by
    rw [neg_mul]
    exact neg_neg_of_pos (mul_pos hσ (Real.sqrt_pos.mpr (by positivity)))
  have hκ₀_pos : 0 < κ₀ := div_pos_of_neg_of_neg hnum_neg hWk
  have hF_c3 : ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) (mvEvenResidual L σ W) univ :=
    (contDiff_mvEvenResidual L σ W).contDiffOn.of_le le_top
  obtain ⟨hd1, hd2⟩ := iteratedDeriv_two_mvEvenResidual_param_zero L σ hσ W hk hWk hsimple
    isOpen_univ (mem_univ (κ₀, 0)) le_rfl hF_c3 hZ_cl hZ_compl
  have hgerm := crandallRabinowitzParam_germ_unique_top L σ hσ W hk hWk hsimple hZ_cl hZ_compl
  dsimp only at hgerm
  refine ⟨(hgerm.deriv_eq).trans hd1, ?_⟩
  rw [hgerm.iteratedDeriv_eq 2, hd2]
  have hratio_neg :
      (cosFourierCoeff L (W.1 : AddCircle L → ℝ) k -
          2 * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k)) /
        (cosFourierCoeff L (W.1 : AddCircle L → ℝ) k -
          cosFourierCoeff L (W.1 : AddCircle L → ℝ) (2 * k)) < 0 :=
    div_neg_of_pos_of_neg (sub_pos.mpr hsub_hi) (sub_neg.mpr hsub_lo)
  exact mul_neg_of_pos_of_neg (half_pos (mul_pos hL hκ₀_pos)) hratio_neg

end PaperLib.McKeanVlasov

end
