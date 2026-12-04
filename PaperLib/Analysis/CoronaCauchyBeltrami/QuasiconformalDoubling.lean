module

public import PaperLib.Analysis.CoronaCauchyBeltrami.QuasiconformalArea

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Concentric Square Jacobian Doubling for Quasiconformal Homeomorphisms

This module establishes the concentric square Jacobian doubling bound for analytic
$K$-quasiconformal homeomorphisms `f : ℂ → ℂ` on open planar domains `Ω ⊆ ℂ`:

* `Complex.IsQuasiconformalHomeomorphOn.integral_complexJacobian_five_thirds_le`: for every
  `K ≥ 1`, open `Ω`, `K`-quasiconformal homeomorphism `f : Ω → Ω'`, and square `Q(z₀, 2ℓ) ⊆ Ω`
  (`ℓ > 0`),
  `∫ z in axisSquare z₀ ((5 / 3) * ℓ), complexJacobian f z ≤
    Real.exp (1296 * Real.pi * K) * ∫ z in axisSquare z₀ ℓ, complexJacobian f z`.

The proof compares `∫_{Q₁} J_f ≥ π m²` and `∫_{Q₂} J_f ≤ π M²` via the exact area formula,
constructs two planar continua in `Q₀ = Q(z₀, 2ℓ)` connecting the `m`-sublevel and `M`-superlevel
sets of `‖f · - f z₀‖` to square boundaries, integrates the Lipschitz radial-log potential
`Φ(w) = log(max m (min M ‖w - w₀‖))` along a.e. horizontal and vertical ACL slices via an L/Z-path
Fubini–Markov argument, and bounds the resulting integral by Cauchy–Schwarz, the dilatation bound,
change of variables, and polar integration over the annulus `{m ≤ ‖w - w₀‖ ≤ M}`.
-/

public section

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Real Topology

namespace Complex

open PaperLib.Complex

/-! ### 1. Radial-Log Potential, Slice FTC, Markov Selection, and Polar Annulus Integral -/

section RadialLogAndMarkov

private lemma volume_real_ball_eq (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball a r) = Real.pi * r ^ 2 := by
  rw [Measure.real_def, Complex.volume_ball, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg r),
    mul_comm, ENNReal.toReal_ofReal (by positivity)]

private lemma volume_real_closedBall_eq (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall a r) = Real.pi * r ^ 2 := by
  rw [Measure.real_def, Complex.volume_closedBall, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg r),
    mul_comm, ENNReal.toReal_ofReal (by positivity)]

private noncomputable def radialLogCut (w₀ : ℂ) (m M : ℝ) (w : ℂ) : ℝ :=
  Real.log (max m (min M ‖w - w₀‖))

private noncomputable def annulusWeight (w₀ : ℂ) (m M : ℝ) (w : ℂ) : ℝ :=
  if m < ‖w - w₀‖ ∧ ‖w - w₀‖ < M then ‖w - w₀‖⁻¹ else 0

private lemma measurable_annulusWeight (w₀ : ℂ) (m M : ℝ) :
    Measurable (annulusWeight w₀ m M) := by
  have hn : Measurable (fun w : ℂ ↦ ‖w - w₀‖) :=
    (continuous_id.sub continuous_const).norm.measurable
  have hset : MeasurableSet {w : ℂ | m < ‖w - w₀‖ ∧ ‖w - w₀‖ < M} :=
    (measurableSet_lt measurable_const hn).inter (measurableSet_lt hn measurable_const)
  exact Measurable.ite hset hn.inv measurable_const

private lemma annulusWeight_nonneg (w₀ : ℂ) (m M : ℝ) (w : ℂ) :
    0 ≤ annulusWeight w₀ m M w := by
  simp only [annulusWeight]
  split_ifs <;> positivity

private lemma annulusWeight_le_inv {w₀ : ℂ} {m M : ℝ} (hm : 0 < m) (w : ℂ) :
    annulusWeight w₀ m M w ≤ m⁻¹ := by
  simp only [annulusWeight]
  split_ifs with h
  · exact inv_anti₀ hm h.1.le
  · positivity

private lemma radialLogCut_eq_log_left {w₀ : ℂ} {m M : ℝ} {w : ℂ} (hw : ‖w - w₀‖ ≤ m) :
    radialLogCut w₀ m M w = Real.log m := by
  simp only [radialLogCut, max_eq_left ((min_le_right _ _).trans hw)]

private lemma radialLogCut_eq_log_right {w₀ : ℂ} {m M : ℝ} (hmM : m ≤ M) {w : ℂ}
    (hw : M ≤ ‖w - w₀‖) :
    radialLogCut w₀ m M w = Real.log M := by
  simp only [radialLogCut, min_eq_left hw, max_eq_right hmM]

private lemma abs_log_sub_log_le {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ m⁻¹ * |u - v| := by
  have hordered : ∀ a b : ℝ, m ≤ a → a ≤ b → Real.log b - Real.log a ≤ m⁻¹ * (b - a) := by
    intro a b ha hab
    have ha_pos : 0 < a := hm.trans_le ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    have hlog : Real.log b - Real.log a = Real.log (b / a) :=
      (Real.log_div hb_pos.ne' ha_pos.ne').symm
    rw [hlog]
    have hle := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hdiff : b / a - 1 = (b - a) / a := by field_simp [ha_pos.ne']
    rw [hdiff] at hle
    have hinv : (b - a) / a ≤ m⁻¹ * (b - a) := by
      rw [div_eq_mul_inv, mul_comm (b - a) a⁻¹]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hm ha) (sub_nonneg.mpr hab)
    exact hle.trans hinv
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hm.trans_le hu) huv)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    exact hordered u v hu huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hm.trans_le hv) hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hordered v u hv hvu

private lemma lipschitzWith_radialLogCut {w₀ : ℂ} {m M : ℝ} (hm : 0 < m) :
    LipschitzWith (m⁻¹).toNNReal (radialLogCut w₀ m M) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hm.le), Real.dist_eq, dist_eq_norm]
  have h1 := abs_log_sub_log_le hm (le_max_left m (min M ‖w₁ - w₀‖))
    (le_max_left m (min M ‖w₂ - w₀‖))
  have hmax : ∀ a b : ℝ, |max m a - max m b| ≤ |a - b| := fun a b ↦ by
    have hlab := le_abs_self (a - b)
    have hnab := neg_le_abs (a - b)
    rcases le_total m a with ha | ha <;> rcases le_total m b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_le]; constructor <;> linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_le]; constructor <;> linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ a b : ℝ, |min M a - min M b| ≤ |a - b| := fun a b ↦ by
    have hlab := le_abs_self (a - b)
    have hnab := neg_le_abs (a - b)
    rcases le_total M a with ha | ha <;> rcases le_total M b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_le]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_le]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_right hb]
  have hnorm : |‖w₁ - w₀‖ - ‖w₂ - w₀‖| ≤ ‖w₁ - w₂‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (w₁ - w₀) (w₂ - w₀)
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((hmax _ _).trans ((hmin _ _).trans hnorm)) (inv_nonneg.mpr hm.le))

private lemma abs_deriv_radialLogCut_comp_le {w₀ : ℂ} {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    {g : ℝ → ℂ} {v : ℂ} {t : ℝ} (hg : HasDerivAt g v t) :
    |deriv (fun s : ℝ ↦ radialLogCut w₀ m M (g s)) t| ≤ annulusWeight w₀ m M (g t) * ‖v‖ := by
  let ψ : ℝ → ℝ := fun s ↦ radialLogCut w₀ m M (g s)
  let u : ℝ := ‖g t - w₀‖
  by_cases hlt : u < m
  · have hev : ψ =ᶠ[𝓝 t] fun _ ↦ Real.log m := by
      have hcont : ContinuousAt (fun s ↦ ‖g s - w₀‖) t :=
        (hg.continuousAt.sub continuousAt_const).norm
      filter_upwards [hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
      exact radialLogCut_eq_log_left (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact mul_nonneg (annulusWeight_nonneg w₀ m M (g t)) (norm_nonneg v)
  by_cases hgt : M < u
  · have hev : ψ =ᶠ[𝓝 t] fun _ ↦ Real.log M := by
      have hcont : ContinuousAt (fun s ↦ ‖g s - w₀‖) t :=
        (hg.continuousAt.sub continuousAt_const).norm
      filter_upwards [hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
      exact radialLogCut_eq_log_right hmM.le (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact mul_nonneg (annulusWeight_nonneg w₀ m M (g t)) (norm_nonneg v)
  by_cases heq1 : u = m
  · have hmin : IsLocalMin ψ t := Filter.Eventually.of_forall fun s ↦ by
      change radialLogCut w₀ m M (g t) ≤ radialLogCut w₀ m M (g s)
      rw [radialLogCut_eq_log_left heq1.le]
      exact Real.log_le_log hm (le_max_left _ _)
    rw [hmin.deriv_eq_zero, abs_zero]
    exact mul_nonneg (annulusWeight_nonneg w₀ m M (g t)) (norm_nonneg v)
  by_cases heq2 : u = M
  · have hmax : IsLocalMax ψ t := Filter.Eventually.of_forall fun s ↦ by
      change radialLogCut w₀ m M (g s) ≤ radialLogCut w₀ m M (g t)
      rw [radialLogCut_eq_log_right hmM.le heq2.ge]
      have hpos : 0 < max m (min M ‖g s - w₀‖) := lt_of_lt_of_le hm (le_max_left _ _)
      exact Real.log_le_log hpos (max_le hmM.le (min_le_left _ _))
    rw [hmax.deriv_eq_zero, abs_zero]
    exact mul_nonneg (annulusWeight_nonneg w₀ m M (g t)) (norm_nonneg v)
  have hu1 : m < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq1)
  have hu2 : u < M := lt_of_le_of_ne (not_lt.mp hgt) heq2
  have hu_pos : 0 < u := hm.trans hu1
  have hev : ψ =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (g s - w₀)) := by
    have hcont : ContinuousAt (fun s ↦ ‖g s - w₀‖) t :=
      (hg.continuousAt.sub continuousAt_const).norm
    filter_upwards [hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hu1, hu2⟩)] with s hs
    simp only [ψ, radialLogCut, min_eq_right hs.2.le, max_eq_right hs.1.le,
      Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  have hsub : HasDerivAt (fun s ↦ g s - w₀) v t := hg.sub_const w₀
  have hre : HasDerivAt (fun s ↦ (g s - w₀).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsub
  have him : HasDerivAt (fun s ↦ (g s - w₀).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hsub
  have hre_sq : HasDerivAt (fun s ↦ (g s - w₀).re ^ 2) (2 * (g t - w₀).re * v.re) t := by
    convert hre.mul hre using 1
    · ext s; simp [sq]
    · ring
  have him_sq : HasDerivAt (fun s ↦ (g s - w₀).im ^ 2) (2 * (g t - w₀).im * v.im) t := by
    convert him.mul him using 1
    · ext s; simp [sq]
    · ring
  have hnsq_eq : (fun s ↦ Complex.normSq (g s - w₀)) =
      fun s ↦ (g s - w₀).re ^ 2 + (g s - w₀).im ^ 2 := by
    ext s; rw [Complex.normSq_apply, sq, sq]
  have hnsq : HasDerivAt (fun s ↦ Complex.normSq (g s - w₀))
      (2 * (g t - w₀).re * v.re + 2 * (g t - w₀).im * v.im) t := by
    rw [hnsq_eq]
    exact hre_sq.add him_sq
  have hnsq_ne : Complex.normSq (g t - w₀) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_ne_zero 2 hu_pos.ne'
  have hlog : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (g s - w₀)))
      ((1 / 2 : ℝ) * ((2 * (g t - w₀).re * v.re + 2 * (g t - w₀).im * v.im) /
        Complex.normSq (g t - w₀))) t :=
    (hnsq.log hnsq_ne).const_mul (1 / 2)
  rw [hev.deriv_eq, hlog.deriv]
  have hsimp : (1 / 2 : ℝ) * ((2 * (g t - w₀).re * v.re + 2 * (g t - w₀).im * v.im) /
      Complex.normSq (g t - w₀)) =
      ((g t - w₀).re * v.re + (g t - w₀).im * v.im) / u ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    change (1 / 2 : ℝ) * ((2 * (g t - w₀).re * v.re + 2 * (g t - w₀).im * v.im) / u ^ 2) = _
    ring
  rw [hsimp, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
  have hcs : |(g t - w₀).re * v.re + (g t - w₀).im * v.im| ≤ u * ‖v‖ := by
    have hsq : ((g t - w₀).re * v.re + (g t - w₀).im * v.im) ^ 2 ≤ (u * ‖v‖) ^ 2 := by
      have hu2_eq : u ^ 2 = (g t - w₀).re ^ 2 + (g t - w₀).im ^ 2 := by
        change ‖g t - w₀‖ ^ 2 = _
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      have hv2_eq : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [mul_pow, hu2_eq, hv2_eq]
      nlinarith [sq_nonneg ((g t - w₀).re * v.im - (g t - w₀).im * v.re)]
    have habs_sq : |(g t - w₀).re * v.re + (g t - w₀).im * v.im| ^ 2 ≤ (u * ‖v‖) ^ 2 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg ((g t - w₀).re * v.re + (g t - w₀).im * v.im),
      mul_nonneg hu_pos.le (norm_nonneg v)]
  have hwt : annulusWeight w₀ m M (g t) = u⁻¹ := by
    simp only [annulusWeight, u, hu1, hu2, and_self, ↓reduceIte]
  rw [hwt]
  calc
    |(g t - w₀).re * v.re + (g t - w₀).im * v.im| / u ^ 2
      ≤ (u * ‖v‖) / u ^ 2 := div_le_div_of_nonneg_right hcs (sq_nonneg u)
    _ = u⁻¹ * ‖v‖ := by field_simp [hu_pos.ne']

private lemma radialLogCut_slice_sub_le {w₀ : ℂ} {m M a b : ℝ} (hm : 0 < m) (hmM : m < M)
    (hab : a ≤ b) {f : ℂ → ℂ} {γ : ℝ → ℂ} {v : ℂ} (hv : ‖v‖ = 1)
    (hγ : ∀ t : ℝ, HasDerivAt γ v t)
    (hac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ f (γ t)) a b)
    (hdiff : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), DifferentiableAt ℝ f (γ t))
    (hint : IntegrableOn (fun t : ℝ ↦ annulusWeight w₀ m M (f (γ t)) * ‖fderiv ℝ f (γ t)‖)
      (Icc a b) volume)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) :
    |radialLogCut w₀ m M (f (γ s₂)) - radialLogCut w₀ m M (f (γ s₁))| ≤
      ∫ t in Icc a b, annulusWeight w₀ m M (f (γ t)) * ‖fderiv ℝ f (γ t)‖ := by
  let ψ : ℝ → ℝ := fun t ↦ radialLogCut w₀ m M (f (γ t))
  have hψ_ac : AbsolutelyContinuousOnInterval ψ a b :=
    (lipschitzWith_radialLogCut (w₀ := w₀) (M := M) hm).comp_absolutelyContinuousOnInterval hac
  have hsub : uIcc s₁ s₂ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]; exact uIcc_subset_Icc hs₁ hs₂
  have hψ_sub : AbsolutelyContinuousOnInterval ψ s₁ s₂ := hψ_ac.mono hsub
  have hftc : ∫ t in s₁..s₂, deriv ψ t = ψ s₂ - ψ s₁ := hψ_sub.integral_deriv_eq_sub
  have hle_min_max : |ψ s₂ - ψ s₁| ≤ ∫ t in Ioc (min s₁ s₂) (max s₁ s₂), |deriv ψ t| := by
    rw [← hftc]
    rcases le_total s₁ s₂ with h | h
    · rw [min_eq_left h, max_eq_right h, ← intervalIntegral.integral_of_le h]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm h (f := deriv ψ)
    · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg,
        ← intervalIntegral.integral_of_le h]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm h (f := deriv ψ)
  have hIoc_sub : Ioc (min s₁ s₂) (max s₁ s₂) ⊆ Icc a b := by
    intro t ht
    have hmem : t ∈ uIcc s₁ s₂ := ⟨ht.1.le, ht.2⟩
    have hmem' := hsub hmem
    rwa [uIcc_of_le hab] at hmem'
  have hderiv_int : IntegrableOn (fun t ↦ |deriv ψ t|) (Icc a b) volume := by
    have h1 : IntegrableOn (fun t ↦ |deriv ψ t|) (Ioc a b) volume := by
      simpa only [IntegrableOn, Real.norm_eq_abs] using (hψ_ac.intervalIntegrable_deriv.1).norm
    rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact h1
  have hmono1 : ∫ t in Ioc (min s₁ s₂) (max s₁ s₂), |deriv ψ t| ≤ ∫ t in Icc a b, |deriv ψ t| :=
    setIntegral_mono_set hderiv_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hIoc_sub)
  have hae_le : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b),
      |deriv ψ t| ≤ annulusWeight w₀ m M (f (γ t)) * ‖fderiv ℝ f (γ t)‖ := by
    filter_upwards [hdiff] with t ht
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (γ s)) (fderiv ℝ f (γ t) v) t :=
      ht.hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h1 := abs_deriv_radialLogCut_comp_le (w₀ := w₀) hm hmM hcomp
    have h2 : ‖fderiv ℝ f (γ t) v‖ ≤ ‖fderiv ℝ f (γ t)‖ := by
      simpa [hv] using (fderiv ℝ f (γ t)).le_opNorm v
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (annulusWeight_nonneg w₀ m M (f (γ t))))
  exact hle_min_max.trans (hmono1.trans (setIntegral_mono_ae_restrict hderiv_int hint hae_le))

private lemma exists_mem_Icc_and_le_div_add {a b : ℝ} (hab : a < b) {G : ℝ → ℝ}
    (hG_int : IntegrableOn G (Icc a b) volume) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Icc a b), P t) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Icc a b, P t ∧ G t ≤ (∫ s in Icc a b, G s) / (b - a) + ε := by
  by_contra h
  push Not at h
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∫ s in Icc a b, G s) / (b - a) + ε ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hP] with t ht hPt
    exact (h t ht hPt).le
  have hle := setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hG_int hae
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul] at hle
  have hcalc : (b - a) * ((∫ s in Icc a b, G s) / (b - a) + ε) =
      (∫ s in Icc a b, G s) + (b - a) * ε := by
    field_simp [(sub_pos.mpr hab).ne']
  rw [hcalc] at hle
  nlinarith

private lemma setIntegral_annulus_inv_sq (w₀ : ℂ) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∫ w in {w : ℂ | m ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ M}, (‖w - w₀‖ ^ 2)⁻¹ =
      2 * Real.pi * Real.log (M / m) := by
  let A : Set ℂ := {w : ℂ | m ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ M}
  have hcont : ContinuousOn (fun w : ℂ ↦ (‖w - w₀‖ ^ 2)⁻¹) A := by
    intro w hw
    have hpos : 0 < ‖w - w₀‖ := hm.trans_le hw.1
    exact (((continuous_id.sub continuous_const).norm.pow 2).continuousAt.inv₀
      (pow_ne_zero 2 hpos.ne')).continuousWithinAt
  rw [TauCeti.integral_annulus_eq_integral_circleMap hm.le hmM hcont]
  have hinner : ∀ r ∈ uIcc m M,
      r • ∫ θ in -Real.pi..Real.pi, (‖circleMap w₀ r θ - w₀‖ ^ 2)⁻¹ =
        (2 * Real.pi) * r⁻¹ := by
    intro r hr
    rw [uIcc_of_le hmM] at hr
    have hr_pos : 0 < r := hm.trans_le hr.1
    have hnorm : ∀ θ : ℝ, (‖circleMap w₀ r θ - w₀‖ ^ 2)⁻¹ = (r ^ 2)⁻¹ := fun θ ↦ by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr_pos]
    simp_rw [hnorm, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hr_pos.ne']
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hm (hm.trans_le hmM)]

end RadialLogAndMarkov

/-! ### 2. Planar Continua Projections and Concentric Square Jacobian Doubling -/

section JacobianDoubling

private lemma ball_subset_image_interior_axisSquare
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    {z₀ : ℂ} {ℓ m : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hQ : axisSquare z₀ ℓ ⊆ Ω)
    (hmin : ∀ z ∈ frontier (axisSquare z₀ ℓ), m ≤ ‖f z - f z₀‖) :
    ball (f z₀) m ⊆ f '' interior (axisSquare z₀ ℓ) := by
  let Q := axisSquare z₀ ℓ
  let U := f '' interior Q
  have hU_open : IsOpen U := hf.isOpen_image isOpen_interior (interior_subset.trans hQ)
  have hfr_eq : frontier U = f '' frontier Q := hf.frontier_image_interior_axisSquare hℓ hQ
  have hz₀_int : z₀ ∈ interior Q := by
    rw [interior_axisSquare_eq, mem_reProdIm, mem_Ioo, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hnot_fr : ∀ w ∈ ball (f z₀) m, w ∉ frontier U := by
    intro w hw hfr
    rw [hfr_eq] at hfr
    rcases hfr with ⟨z, hz, rfl⟩
    exact not_lt_of_ge (hmin z hz) (by simpa [mem_ball, dist_eq_norm] using hw)
  intro w hw
  by_contra hwU
  have hw_not_cl : w ∉ closure U := fun hcl ↦ hnot_fr w hw (by
    rw [frontier, hU_open.interior_eq]; exact ⟨hcl, hwU⟩)
  have hcov : ball (f z₀) m ⊆ U ∪ (closure U)ᶜ := fun x hx ↦ by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr fun hcl ↦ hnot_fr x hx (by rw [frontier, hU_open.interior_eq]; exact ⟨hcl, hxU⟩)
  obtain ⟨y, _, hyU, hycompl⟩ := (convex_ball (f z₀) m).isPreconnected U (closure U)ᶜ
    hU_open isClosed_closure.isOpen_compl hcov
    ⟨f z₀, mem_ball_self hm, z₀, hz₀_int, rfl⟩
    ⟨w, hw, hw_not_cl⟩
  exact hycompl (subset_closure hyU)

private lemma exists_inner_continuum_proj
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    {z₀ z₁ : ℂ} {ℓ m : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m)
    (hQ : axisSquare z₀ (2 * ℓ) ⊆ Ω)
    (hz₁_fr : z₁ ∈ frontier (axisSquare z₀ ℓ)) (hz₁_m : ‖f z₁ - f z₀‖ = m)
    (hball : ball (f z₀) m ⊆ f '' interior (axisSquare z₀ ℓ)) :
    (∃ p q : ℝ, p ∈ Icc (z₀.re - ℓ) (z₀.re + ℓ) ∧ q ∈ Icc (z₀.re - ℓ) (z₀.re + ℓ) ∧
        ℓ / 2 ≤ q - p ∧ ∀ x ∈ Icc p q, ∃ z ∈ axisSquare z₀ (2 * ℓ),
          z.re = x ∧ ‖f z - f z₀‖ ≤ m) ∨
    (∃ p q : ℝ, p ∈ Icc (z₀.im - ℓ) (z₀.im + ℓ) ∧ q ∈ Icc (z₀.im - ℓ) (z₀.im + ℓ) ∧
        ℓ / 2 ≤ q - p ∧ ∀ y ∈ Icc p q, ∃ z ∈ axisSquare z₀ (2 * ℓ),
          z.im = y ∧ ‖f z - f z₀‖ ≤ m) := by
  let Q₁ := axisSquare z₀ ℓ
  let Q₀ := axisSquare z₀ (2 * ℓ)
  have hQ₁_sub : Q₁ ⊆ Q₀ := axisSquare_subset_two_mul hℓ.le
  have hQ₁Ω : Q₁ ⊆ Ω := hQ₁_sub.trans hQ
  have hfr_sub : frontier Q₁ ⊆ Q₁ := by
    rw [frontier, (isClosed_axisSquare z₀ ℓ).closure_eq]; exact sdiff_subset
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  let σ : ℝ → ℂ := fun t ↦ f z₀ + (t : ℂ) * (f z₁ - f z₀)
  have hσ_mem : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ f '' Q₁ := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact ⟨z₁, hfr_sub hz₁_fr, by simp [σ]⟩
    · have hnorm : ‖σ t - f z₀‖ < m := by
        simp only [σ, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hz₁_m]
        nlinarith
      exact image_mono interior_subset (hball (by simpa [mem_ball, dist_eq_norm] using hnorm))
  have hσ_Ω' : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω' := fun t ht ↦
    hf.image_eq ▸ image_mono hQ₁Ω (hσ_mem t ht)
  let γsub : Icc (0 : ℝ) 1 → ℂ := fun t ↦ (e.symm ⟨σ t.1, hσ_Ω' t.1 t.2⟩ : ℂ)
  have hγsub_cont : Continuous γsub := by
    have hσ_cont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ (⟨σ t.1, hσ_Ω' t.1 t.2⟩ : Ω')) :=
      Continuous.subtype_mk
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
          continuous_const)) _
    exact continuous_subtype_val.comp (e.symm.continuous.comp hσ_cont)
  let γ : ℝ → ℂ := fun t ↦ γsub (Set.projIcc (0 : ℝ) 1 (by norm_num) t)
  have hγ_cont : Continuous γ := hγsub_cont.comp continuous_projIcc
  have hfγ : ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = σ t := fun t ht ↦ by
    have hproj : Set.projIcc (0 : ℝ) 1 (by norm_num) t = ⟨t, ht⟩ := Set.projIcc_of_mem _ ht
    have h1 := he (e.symm ⟨σ t, hσ_Ω' t ht⟩)
    rw [e.apply_symm_apply] at h1
    simpa only [γ, γsub, hproj] using h1.symm
  have hγ_Q₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Q₁ := fun t ht ↦ by
    obtain ⟨z, hzQ₁, hzσ⟩ := hσ_mem t ht
    have hΩγ : γ t ∈ Ω := (e.symm ⟨σ (Set.projIcc 0 1 (by norm_num) t).1,
      hσ_Ω' _ (Set.projIcc 0 1 (by norm_num) t).2⟩).2
    have hfz : f (γ t) = f z := by rw [hfγ t ht, hzσ]
    rwa [hf.injOn hΩγ (hQ₁Ω hzQ₁) hfz]
  have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (γ t) - f z₀‖ ≤ m := fun t ht ↦ by
    rw [hfγ t ht]
    simp only [σ, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1, hz₁_m]
    nlinarith [ht.2]
  have hz₀_Q₁ : z₀ ∈ Q₁ := by
    rw [mem_axisSquare_iff]
    simp only [sub_self, zero_re, zero_im, abs_zero]
    exact ⟨by positivity, by positivity⟩
  have hγ0 : γ 0 = z₀ := by
    apply hf.injOn (e.symm _).2 (hQ₁Ω hz₀_Q₁)
    rw [hfγ 0 ⟨le_rfl, zero_le_one⟩]; simp [σ]
  have hγ1 : γ 1 = z₁ := by
    apply hf.injOn (e.symm _).2 (hQ₁Ω (hfr_sub hz₁_fr))
    rw [hfγ 1 ⟨zero_le_one, le_rfl⟩]; simp [σ]
  have hz₁_coord : |(z₁ - z₀).re| = ℓ / 2 ∨ |(z₁ - z₀).im| = ℓ / 2 := by
    rw [frontier, (isClosed_axisSquare z₀ ℓ).closure_eq, interior_axisSquare_eq, Set.mem_sdiff,
      mem_axisSquare_iff, mem_reProdIm, mem_Ioo, mem_Ioo] at hz₁_fr
    obtain ⟨⟨hre, him⟩, hnot⟩ := hz₁_fr
    rw [abs_le] at hre him
    by_contra hboth
    push Not at hboth
    have hre_lt := abs_lt.mp (lt_of_le_of_ne (abs_le.mpr hre) hboth.1)
    have him_lt := abs_lt.mp (lt_of_le_of_ne (abs_le.mpr him) hboth.2)
    simp only [sub_re, sub_im] at hre_lt him_lt
    exact hnot ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hre_sub : ∀ z ∈ Q₁, z.re ∈ Icc (z₀.re - ℓ) (z₀.re + ℓ) := fun z hz ↦ by
    rw [mem_axisSquare_iff, abs_le, abs_le] at hz; simp only [sub_re] at hz
    exact ⟨by linarith, by linarith⟩
  have him_sub : ∀ z ∈ Q₁, z.im ∈ Icc (z₀.im - ℓ) (z₀.im + ℓ) := fun z hz ↦ by
    rw [mem_axisSquare_iff, abs_le, abs_le] at hz; simp only [sub_im] at hz
    exact ⟨by linarith, by linarith⟩
  rcases hz₁_coord with hre_eq | him_eq
  · left
    refine ⟨min z₀.re z₁.re, max z₀.re z₁.re, ?_, ?_, ?_, ?_⟩
    · rcases le_total z₀.re z₁.re with h | h
      · rw [min_eq_left h]; exact hre_sub z₀ hz₀_Q₁
      · rw [min_eq_right h]; exact hre_sub z₁ (hfr_sub hz₁_fr)
    · rcases le_total z₀.re z₁.re with h | h
      · rw [max_eq_right h]; exact hre_sub z₁ (hfr_sub hz₁_fr)
      · rw [max_eq_left h]; exact hre_sub z₀ hz₀_Q₁
    · rw [max_sub_min_eq_abs, ← sub_re]; exact hre_eq.ge
    · intro x hx
      have hivt := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
        (Complex.continuous_re.comp hγ_cont).continuousOn
      have hx' : x ∈ uIcc (γ 0).re (γ 1).re := by rwa [hγ0, hγ1]
      obtain ⟨t, ht, htx⟩ := hivt hx'
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨γ t, hQ₁_sub (hγ_Q₁ t ht), htx, hγ_norm t ht⟩
  · right
    refine ⟨min z₀.im z₁.im, max z₀.im z₁.im, ?_, ?_, ?_, ?_⟩
    · rcases le_total z₀.im z₁.im with h | h
      · rw [min_eq_left h]; exact him_sub z₀ hz₀_Q₁
      · rw [min_eq_right h]; exact him_sub z₁ (hfr_sub hz₁_fr)
    · rcases le_total z₀.im z₁.im with h | h
      · rw [max_eq_right h]; exact him_sub z₁ (hfr_sub hz₁_fr)
      · rw [max_eq_left h]; exact him_sub z₀ hz₀_Q₁
    · rw [max_sub_min_eq_abs, ← sub_im]; exact him_eq.ge
    · intro y hy
      have hivt := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
        (Complex.continuous_im.comp hγ_cont).continuousOn
      have hy' : y ∈ uIcc (γ 0).im (γ 1).im := by rwa [hγ0, hγ1]
      obtain ⟨t, ht, hty⟩ := hivt hy'
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨γ t, hQ₁_sub (hγ_Q₁ t ht), hty, hγ_norm t ht⟩

private lemma exists_outer_continuum_proj
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    {z₀ z₂ : ℂ} {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM : 0 < M)
    (hQ : axisSquare z₀ (2 * ℓ) ⊆ Ω)
    (hz₂_Q₂ : z₂ ∈ axisSquare z₀ ((5 / 3) * ℓ)) (hz₂_M : ‖f z₂ - f z₀‖ = M) :
    (∃ p q : ℝ, p ∈ Icc (z₀.re - ℓ) (z₀.re + ℓ) ∧ q ∈ Icc (z₀.re - ℓ) (z₀.re + ℓ) ∧
        ℓ / 6 ≤ q - p ∧ ∀ x ∈ Icc p q, ∃ z ∈ axisSquare z₀ (2 * ℓ),
          z.re = x ∧ M ≤ ‖f z - f z₀‖) ∨
    (∃ p q : ℝ, p ∈ Icc (z₀.im - ℓ) (z₀.im + ℓ) ∧ q ∈ Icc (z₀.im - ℓ) (z₀.im + ℓ) ∧
        ℓ / 6 ≤ q - p ∧ ∀ y ∈ Icc p q, ∃ z ∈ axisSquare z₀ (2 * ℓ),
          z.im = y ∧ M ≤ ‖f z - f z₀‖) := by
  let Q₀ := axisSquare z₀ (2 * ℓ)
  have hU_open : IsOpen (f '' interior Q₀) :=
    hf.isOpen_image isOpen_interior (interior_subset.trans hQ)
  have hfr_eq : frontier (f '' interior Q₀) = f '' frontier Q₀ :=
    hf.frontier_image_interior_axisSquare (by positivity : 0 < 2 * ℓ) hQ
  have hfr_sub : frontier Q₀ ⊆ Q₀ := by
    rw [frontier, (isClosed_axisSquare z₀ (2 * ℓ)).closure_eq]; exact sdiff_subset
  let σ : ℝ → ℂ := fun t ↦ f z₀ + (t : ℂ) * (f z₂ - f z₀)
  have hσ_cont : Continuous σ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let S : Set ℝ := {t : ℝ | 1 ≤ t ∧ σ t ∉ f '' interior Q₀}
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hU_open.isClosed_compl.preimage hσ_cont)
  have hS_bdd : BddBelow S := ⟨1, fun _ ht ↦ ht.1⟩
  have hS_ne : S.Nonempty := by
    have hcomp : IsCompact (f '' Q₀) :=
      (isCompact_axisSquare z₀ (2 * ℓ)).image_of_continuousOn (hf.continuousOn.mono hQ)
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_ball (f z₀)
    let T : ℝ := max 1 ((|R| + 1) / M)
    refine ⟨T, le_max_left _ _, fun hmem ↦ ?_⟩
    have hmem' : σ T ∈ f '' Q₀ := image_mono interior_subset hmem
    have hlt : ‖σ T - f z₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hR hmem'
    have hT_nn : 0 ≤ T := by positivity
    have hnorm : ‖σ T - f z₀‖ = T * M := by
      simp only [σ, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hT_nn, hz₂_M]
    have hge : |R| + 1 ≤ T * M := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 ((|R| + 1) / M)) hM.le
      rwa [div_mul_cancel₀ _ hM.ne'] at this
    linarith [le_abs_self R]
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hz₂_int : z₂ ∈ interior Q₀ :=
    axisSquare_subset_interior_axisSquare (by linarith : (5 / 3) * ℓ < 2 * ℓ) hz₂_Q₂
  have h1_notS : (1 : ℝ) ∉ S := fun h ↦ h.2 ⟨z₂, hz₂_int, by simp [σ]⟩
  have htstar_gt : 1 < tstar := lt_of_le_of_ne htstar_mem.1 fun h ↦ h1_notS (h ▸ htstar_mem)
  have hIco_mem : ∀ t ∈ Ico 1 tstar, σ t ∈ f '' interior Q₀ := by
    intro t ht
    by_contra hnot
    exact not_le_of_gt ht.2 (csInf_le hS_bdd ⟨ht.1, hnot⟩)
  have hσ_tstar_fr : σ tstar ∈ f '' frontier Q₀ := by
    rw [← hfr_eq, frontier, hU_open.interior_eq]
    refine ⟨?_, htstar_mem.2⟩
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hσ_cont.continuousAt hV)
    let t : ℝ := max 1 (tstar - δ / 2)
    have ht_lt : t < tstar := max_lt htstar_gt (by linarith)
    have ht_mem : t ∈ ball tstar δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right 1 (tstar - δ / 2)], by linarith⟩
    exact ⟨σ t, hball ht_mem, hIco_mem t ⟨le_max_left _ _, ht_lt⟩⟩
  have hσ_mem : ∀ t ∈ Icc 1 tstar, σ t ∈ f '' Q₀ := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact image_mono hfr_sub hσ_tstar_fr
    · exact image_mono interior_subset (hIco_mem t ⟨ht.1, hlt⟩)
  have hσ_Ω' : ∀ t ∈ Icc 1 tstar, σ t ∈ Ω' := fun t ht ↦
    hf.image_eq ▸ image_mono hQ (hσ_mem t ht)
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  let γsub : Icc 1 tstar → ℂ := fun t ↦ (e.symm ⟨σ t.1, hσ_Ω' t.1 t.2⟩ : ℂ)
  have hγsub_cont : Continuous γsub :=
    continuous_subtype_val.comp
      (e.symm.continuous.comp (Continuous.subtype_mk (hσ_cont.comp continuous_subtype_val) _))
  let γ : ℝ → ℂ := fun t ↦ γsub (Set.projIcc 1 tstar htstar_gt.le t)
  have hγ_cont : Continuous γ := hγsub_cont.comp continuous_projIcc
  have hfγ : ∀ t ∈ Icc 1 tstar, f (γ t) = σ t := fun t ht ↦ by
    have hproj : Set.projIcc 1 tstar htstar_gt.le t = ⟨t, ht⟩ := Set.projIcc_of_mem _ ht
    have h1 := he (e.symm ⟨σ t, hσ_Ω' t ht⟩)
    rw [e.apply_symm_apply] at h1
    simpa only [γ, γsub, hproj] using h1.symm
  have hγ_Q₀ : ∀ t ∈ Icc 1 tstar, γ t ∈ Q₀ := fun t ht ↦ by
    obtain ⟨z, hzQ₀, hzσ⟩ := hσ_mem t ht
    have hΩγ : γ t ∈ Ω := (e.symm ⟨σ (Set.projIcc 1 tstar htstar_gt.le t).1,
      hσ_Ω' _ (Set.projIcc 1 tstar htstar_gt.le t).2⟩).2
    have hfz : f (γ t) = f z := by rw [hfγ t ht, hzσ]
    rwa [hf.injOn hΩγ (hQ hzQ₀) hfz]
  have hγ_norm : ∀ t ∈ Icc 1 tstar, M ≤ ‖f (γ t) - f z₀‖ := fun t ht ↦ by
    rw [hfγ t ht]
    have ht_nn : 0 ≤ t := by linarith [ht.1]
    simp only [σ, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_nn, hz₂_M]
    nlinarith [ht.1]
  have hγ1 : γ 1 = z₂ := by
    apply hf.injOn (e.symm _).2 (hQ (interior_subset hz₂_int))
    rw [hfγ 1 ⟨le_rfl, htstar_gt.le⟩]; simp [σ]
  let z₃ : ℂ := γ tstar
  have hz₃_fr : z₃ ∈ frontier Q₀ := by
    obtain ⟨z, hzfr, hzσ⟩ := hσ_tstar_fr
    have hfz : f z₃ = f z := by rw [hfγ tstar ⟨htstar_gt.le, le_rfl⟩, hzσ]
    have hz₃_eq : z₃ = z := hf.injOn (e.symm _).2 (hQ (hfr_sub hzfr)) hfz
    rwa [hz₃_eq]
  have hz₃_coord : |(z₃ - z₀).re| = ℓ ∨ |(z₃ - z₀).im| = ℓ := by
    rw [frontier, (isClosed_axisSquare z₀ (2 * ℓ)).closure_eq, interior_axisSquare_eq,
      Set.mem_sdiff, mem_axisSquare_iff, mem_reProdIm, mem_Ioo, mem_Ioo] at hz₃_fr
    obtain ⟨⟨hre, him⟩, hnot⟩ := hz₃_fr
    have hre' : |(z₃ - z₀).re| ≤ ℓ := by linarith
    have him' : |(z₃ - z₀).im| ≤ ℓ := by linarith
    by_contra hboth
    push Not at hboth
    have hre_lt := abs_lt.mp (lt_of_le_of_ne hre' hboth.1)
    have him_lt := abs_lt.mp (lt_of_le_of_ne him' hboth.2)
    simp only [sub_re, sub_im] at hre_lt him_lt
    exact hnot ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hre_sub : ∀ z ∈ Q₀, z.re ∈ Icc (z₀.re - ℓ) (z₀.re + ℓ) := fun z hz ↦ by
    rw [mem_axisSquare_iff, abs_le, abs_le] at hz; simp only [sub_re] at hz
    exact ⟨by linarith, by linarith⟩
  have him_sub : ∀ z ∈ Q₀, z.im ∈ Icc (z₀.im - ℓ) (z₀.im + ℓ) := fun z hz ↦ by
    rw [mem_axisSquare_iff, abs_le, abs_le] at hz; simp only [sub_im] at hz
    exact ⟨by linarith, by linarith⟩
  have hz₂_b := mem_axisSquare_iff.mp hz₂_Q₂
  rcases hz₃_coord with hre_eq | him_eq
  · left
    refine ⟨min z₂.re z₃.re, max z₂.re z₃.re, ?_, ?_, ?_, ?_⟩
    · rcases le_total z₂.re z₃.re with h | h
      · rw [min_eq_left h]; exact hre_sub z₂ (interior_subset hz₂_int)
      · rw [min_eq_right h]; exact hre_sub z₃ (hfr_sub hz₃_fr)
    · rcases le_total z₂.re z₃.re with h | h
      · rw [max_eq_right h]; exact hre_sub z₃ (hfr_sub hz₃_fr)
      · rw [max_eq_left h]; exact hre_sub z₂ (interior_subset hz₂_int)
    · rw [max_sub_min_eq_abs]
      have htri := abs_sub_abs_le_abs_sub (z₃ - z₀).re (z₂ - z₀).re
      have heq : (z₃ - z₀).re - (z₂ - z₀).re = z₃.re - z₂.re := by simp [sub_re]
      rw [heq] at htri
      linarith [hz₂_b.1]
    · intro x hx
      have hivt := intermediate_value_uIcc (a := (1 : ℝ)) (b := tstar)
        (Complex.continuous_re.comp hγ_cont).continuousOn
      have hx' : x ∈ uIcc (γ 1).re (γ tstar).re := by rwa [hγ1]
      obtain ⟨t, ht, htx⟩ := hivt hx'
      rw [uIcc_of_le htstar_gt.le] at ht
      exact ⟨γ t, hγ_Q₀ t ht, htx, hγ_norm t ht⟩
  · right
    refine ⟨min z₂.im z₃.im, max z₂.im z₃.im, ?_, ?_, ?_, ?_⟩
    · rcases le_total z₂.im z₃.im with h | h
      · rw [min_eq_left h]; exact him_sub z₂ (interior_subset hz₂_int)
      · rw [min_eq_right h]; exact him_sub z₃ (hfr_sub hz₃_fr)
    · rcases le_total z₂.im z₃.im with h | h
      · rw [max_eq_right h]; exact him_sub z₃ (hfr_sub hz₃_fr)
      · rw [max_eq_left h]; exact him_sub z₂ (interior_subset hz₂_int)
    · rw [max_sub_min_eq_abs]
      have htri := abs_sub_abs_le_abs_sub (z₃ - z₀).im (z₂ - z₀).im
      have heq : (z₃ - z₀).im - (z₂ - z₀).im = z₃.im - z₂.im := by simp [sub_im]
      rw [heq] at htri
      linarith [hz₂_b.2]
    · intro y hy
      have hivt := intermediate_value_uIcc (a := (1 : ℝ)) (b := tstar)
        (Complex.continuous_im.comp hγ_cont).continuousOn
      have hy' : y ∈ uIcc (γ 1).im (γ tstar).im := by rwa [hγ1]
      obtain ⟨t, ht, hty⟩ := hivt hy'
      rw [uIcc_of_le htstar_gt.le] at ht
      exact ⟨γ t, hγ_Q₀ t ht, hty, hγ_norm t ht⟩

/-- Concentric square Jacobian doubling: for every `K`-quasiconformal homeomorphism `f` on an
open set `Ω` and every square `Q(z₀, 2ℓ) ⊆ Ω` (`ℓ > 0`),
`∫_{Q(z₀, (5/3)ℓ)} J_f ≤ exp(1296 π K) * ∫_{Q(z₀, ℓ)} J_f`. -/
theorem IsQuasiconformalHomeomorphOn.integral_complexJacobian_five_thirds_le
    {K : ℝ} (hK : 1 ≤ K) {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') (hΩ : IsOpen Ω)
    {z₀ : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hQ : axisSquare z₀ (2 * ℓ) ⊆ Ω) :
    ∫ z in axisSquare z₀ ((5 / 3) * ℓ), complexJacobian f z ≤
      Real.exp (1296 * Real.pi * K) * ∫ z in axisSquare z₀ ℓ, complexJacobian f z := by
  let Q₀ := axisSquare z₀ (2 * ℓ)
  let Q₁ := axisSquare z₀ ℓ
  let Q₂ := axisSquare z₀ ((5 / 3) * ℓ)
  let w₀ := f z₀
  have hQ₁_sub : Q₁ ⊆ Q₀ := axisSquare_subset_two_mul hℓ.le
  have hQ₂_sub : Q₂ ⊆ Q₀ := axisSquare_mono (by linarith)
  have hQ₁Ω : Q₁ ⊆ Ω := hQ₁_sub.trans hQ
  have hQ₂Ω : Q₂ ⊆ Ω := hQ₂_sub.trans hQ
  have hfr₁_sub : frontier Q₁ ⊆ Q₁ := by
    rw [frontier, (isClosed_axisSquare z₀ ℓ).closure_eq]; exact sdiff_subset
  have hfr₁_comp : IsCompact (frontier Q₁) :=
    (isCompact_axisSquare z₀ ℓ).of_isClosed_subset isClosed_frontier hfr₁_sub
  have hfr₁_ne : (frontier Q₁).Nonempty := by
    refine ⟨z₀ + ((ℓ / 2 : ℝ) : ℂ), ?_⟩
    rw [frontier, (isClosed_axisSquare z₀ ℓ).closure_eq, interior_axisSquare_eq, Set.mem_sdiff,
      mem_axisSquare_iff, mem_reProdIm, mem_Ioo]
    refine ⟨⟨by simp [abs_of_pos (half_pos hℓ)],
      by simp only [add_sub_cancel_left, ofReal_im, abs_zero]; positivity⟩, ?_⟩
    rintro ⟨⟨_, hlt⟩, _⟩
    simp only [add_re, ofReal_re] at hlt
    linarith
  have hnorm_cont_fr : ContinuousOn (fun z : ℂ ↦ ‖f z - w₀‖) (frontier Q₁) :=
    ((hf.continuousOn.mono (hfr₁_sub.trans hQ₁Ω)).sub continuousOn_const).norm
  obtain ⟨z₁, hz₁_fr, hz₁_min⟩ := hfr₁_comp.exists_isMinOn hfr₁_ne hnorm_cont_fr
  let m : ℝ := ‖f z₁ - w₀‖
  have hz₀_int₁ : z₀ ∈ interior Q₁ := by
    rw [interior_axisSquare_eq, mem_reProdIm, mem_Ioo, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hm_pos : 0 < m := by
    have hne : z₁ ≠ z₀ := fun h ↦ by
      rw [h, frontier, (isClosed_axisSquare z₀ ℓ).closure_eq] at hz₁_fr
      exact hz₁_fr.2 hz₀_int₁
    have hfne : f z₁ ≠ f z₀ := fun h ↦ hne (hf.injOn (hQ₁Ω (hfr₁_sub hz₁_fr))
      (hQ₁Ω (interior_subset hz₀_int₁)) h)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hfne)
  have hQ₂_ne : Q₂.Nonempty := by
    refine ⟨z₀, ?_⟩
    rw [mem_axisSquare_iff]
    simp only [sub_self, zero_re, zero_im, abs_zero]
    exact ⟨by positivity, by positivity⟩
  have hnorm_cont_Q₂ : ContinuousOn (fun z : ℂ ↦ ‖f z - w₀‖) Q₂ :=
    ((hf.continuousOn.mono hQ₂Ω).sub continuousOn_const).norm
  obtain ⟨z₂, hz₂_Q₂, hz₂_max⟩ := (isCompact_axisSquare z₀ ((5 / 3) * ℓ)).exists_isMaxOn hQ₂_ne
    hnorm_cont_Q₂
  let M : ℝ := ‖f z₂ - w₀‖
  have hball_m : ball w₀ m ⊆ f '' interior Q₁ :=
    ball_subset_image_interior_axisSquare hf hℓ hm_pos hQ₁Ω fun z hz ↦ hz₁_min hz
  have hJ1_ge : Real.pi * m ^ 2 ≤ ∫ z in Q₁, complexJacobian f z := by
    rw [hf.integral_complexJacobian_eq_volume_real_image hΩ (isCompact_axisSquare z₀ ℓ) hQ₁Ω,
      ← volume_real_ball_eq w₀ hm_pos.le]
    have himg_fin : volume (f '' Q₁) ≠ ∞ :=
      ((isCompact_axisSquare z₀ ℓ).image_of_continuousOn
        (hf.continuousOn.mono hQ₁Ω)).measure_lt_top.ne
    exact measureReal_mono (hball_m.trans (image_mono interior_subset)) himg_fin
  have hJ2_le : ∫ z in Q₂, complexJacobian f z ≤ Real.pi * M ^ 2 := by
    rw [hf.integral_complexJacobian_eq_volume_real_image hΩ (isCompact_axisSquare _ _) hQ₂Ω,
      ← volume_real_closedBall_eq w₀ (norm_nonneg _)]
    have hsub : f '' Q₂ ⊆ closedBall w₀ M := by
      rintro _ ⟨z, hz, rfl⟩
      simpa [mem_closedBall, dist_eq_norm] using hz₂_max hz
    have hfin : volume (closedBall w₀ M) ≠ ∞ := by
      rw [Complex.volume_closedBall]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    exact measureReal_mono hsub hfin
  by_cases hMm : M ≤ 2 * m
  · have hexp4 : (4 : ℝ) ≤ Real.exp (1296 * Real.pi * K) := by
      have h3 : (3 : ℝ) ≤ 1296 * Real.pi * K := by nlinarith [Real.two_le_pi]
      linarith [Real.add_one_le_exp (3 : ℝ), Real.exp_le_exp.mpr h3]
    calc
      ∫ z in Q₂, complexJacobian f z
        ≤ Real.pi * M ^ 2 := hJ2_le
      _ ≤ Real.pi * (2 * m) ^ 2 := by gcongr
      _ = 4 * (Real.pi * m ^ 2) := by ring
      _ ≤ Real.exp (1296 * Real.pi * K) * (Real.pi * m ^ 2) :=
          mul_le_mul_of_nonneg_right hexp4 (by positivity)
      _ ≤ Real.exp (1296 * Real.pi * K) * ∫ z in Q₁, complexJacobian f z :=
          mul_le_mul_of_nonneg_left hJ1_ge (Real.exp_pos _).le
  have h2m_lt_M : 2 * m < M := lt_of_not_ge hMm
  have hmM : m < M := by linarith
  have hM_pos : 0 < M := by linarith
  have hlog_pos : 0 < Real.log (M / m) := Real.log_pos ((one_lt_div hm_pos).mpr hmM)
  let a₁ : ℝ := z₀.re - ℓ
  let b₁ : ℝ := z₀.re + ℓ
  let a₂ : ℝ := z₀.im - ℓ
  let b₂ : ℝ := z₀.im + ℓ
  have hQ₀_rect : Q₀ = closedComplexRect a₁ b₁ a₂ b₂ := by
    simpa [Q₀, a₁, b₁, a₂, b₂] using axisSquare_eq_closedComplexRect z₀ (2 * ℓ)
  let ρ : ℂ → ℝ := annulusWeight w₀ m M
  let g : ℂ → ℝ := fun z ↦ ρ (f z) * ‖fderiv ℝ f z‖
  have hf_aem : AEMeasurable f (volume.restrict Q₀) :=
    (hf.continuousOn.mono hQ).aemeasurable (measurableSet_axisSquare _ _)
  have hρf_aem : AEMeasurable (fun z : ℂ ↦ ρ (f z)) (volume.restrict Q₀) :=
    (measurable_annulusWeight w₀ m M).comp_aemeasurable hf_aem
  have hg_int : IntegrableOn g Q₀ volume := by
    refine ((hf.integrableOn_norm_fderiv_of_isCompact (isCompact_axisSquare _ _) hQ).const_mul
      m⁻¹).mono'
      (hρf_aem.aestronglyMeasurable.mul (measurable_fderiv ℝ f).norm.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (annulusWeight_nonneg w₀ m M (f z)) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (annulusWeight_le_inv hm_pos (f z)) (norm_nonneg _)
  have hg_sq_int : IntegrableOn (fun z : ℂ ↦ g z ^ 2) Q₀ volume := by
    refine ((hf.integrableOn_norm_fderiv_sq_of_isCompact (isCompact_axisSquare _ _) hQ).const_mul
      (m⁻¹ ^ 2)).mono'
      ((hρf_aem.aestronglyMeasurable.mul (measurable_fderiv ℝ f).norm.aestronglyMeasurable).pow 2)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (ρ (f z) * ‖fderiv ℝ f z‖) ^ 2 ≤ m⁻¹ ^ 2 * ‖fderiv ℝ f z‖ ^ 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (annulusWeight_nonneg w₀ m M (f z)) (annulusWeight_le_inv hm_pos (f z)) 2)
      (sq_nonneg _)
  let Ival : ℝ := ∫ z in Q₀, g z
  have hIval_nn : 0 ≤ Ival :=
    integral_nonneg fun z ↦ mul_nonneg (annulusWeight_nonneg w₀ m M (f z)) (norm_nonneg _)
  let H : ℝ → ℝ := fun y ↦ ∫ x in Icc a₁ b₁, g ((x : ℂ) + (y : ℂ) * I)
  let V : ℝ → ℝ := fun x ↦ ∫ y in Icc a₂ b₂, g ((x : ℂ) + (y : ℂ) * I)
  have hH_nn : ∀ y : ℝ, 0 ≤ H y := fun y ↦
    integral_nonneg fun x ↦ mul_nonneg (annulusWeight_nonneg w₀ m M _) (norm_nonneg _)
  have hV_nn : ∀ x : ℝ, 0 ≤ V x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (annulusWeight_nonneg w₀ m M _) (norm_nonneg _)
  have hg_rect : IntegrableOn g (closedComplexRect a₁ b₁ a₂ b₂) volume := hQ₀_rect ▸ hg_int
  have hH_fubini : ∫ y in Icc a₂ b₂, H y = Ival := by
    simpa only [Ival, H, hQ₀_rect] using
      (setIntegral_closedComplexRect_eq_yx a₁ b₁ a₂ b₂ hg_rect).symm
  have hV_fubini : ∫ x in Icc a₁ b₁, V x = Ival := by
    simpa only [Ival, V, hQ₀_rect] using
      (setIntegral_closedComplexRect_eq_xy a₁ b₁ a₂ b₂ hg_rect).symm
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) + (p.2 : ℂ) * I))
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    have hsymm : ∀ p : ℝ × ℝ,
        Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I :=
      fun p ↦ by apply Complex.ext <;> simp
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' closedComplexRect a₁ b₁ a₂ b₂ =
        Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
      ext ⟨x, y⟩
      simp only [mem_preimage, measurableEquivRealProd_symm_apply, mem_closedComplexRect_iff,
        mem_prod, mem_Icc]
    have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm
        ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
        (volume.restrict (closedComplexRect a₁ b₁ a₂ b₂)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre]
      exact Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding _
    have h1 := (hmp.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hg_rect
    simpa only [Function.comp_def, hsymm] using h1
  have hH_int : IntegrableOn H (Icc a₂ b₂) volume := hprod_int.integral_prod_right
  have hV_int : IntegrableOn V (Icc a₁ b₁) volume := hprod_int.integral_prod_left
  have hH_slice_int : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      IntegrableOn (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) (Icc a₁ b₁) volume :=
    hprod_int.prod_left_ae
  have hV_slice_int : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      IntegrableOn (fun y : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) (Icc a₂ b₂) volume :=
    hprod_int.prod_right_ae
  have hdiff_rect : ∀ᵐ z : ℂ ∂volume.restrict (closedComplexRect a₁ b₁ a₂ b₂),
      DifferentiableAt ℝ f z :=
    ae_restrict_of_ae_restrict_of_subset (hQ₀_rect ▸ hQ) hf.ae_differentiableAt
  have hrect_sub_Ω : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω := hQ₀_rect ▸ hQ
  have hH_good : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      ∀ x₁ ∈ Icc a₁ b₁, ∀ x₂ ∈ Icc a₁ b₁,
        |radialLogCut w₀ m M (f ((x₂ : ℂ) + (y : ℂ) * I)) -
          radialLogCut w₀ m M (f ((x₁ : ℂ) + (y : ℂ) * I))| ≤ H y := by
    have hacH := (hf.isACLOn a₁ b₁ a₂ b₂ (by linarith) (by linarith) hrect_sub_Ω).1
    have hdiffH := ae_ae_horizontal_of_ae_closedComplexRect hdiff_rect
    filter_upwards [hacH, hdiffH, hH_slice_int] with y hy_ac hy_diff hy_int x₁ hx₁ x₂ hx₂
    exact radialLogCut_slice_sub_le hm_pos hmM (by linarith) (v := (1 : ℂ)) (by simp)
      (fun t ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * I))
      hy_ac hy_diff hy_int hx₁ hx₂
  have hV_good : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      ∀ y₁ ∈ Icc a₂ b₂, ∀ y₂ ∈ Icc a₂ b₂,
        |radialLogCut w₀ m M (f ((x : ℂ) + (y₂ : ℂ) * I)) -
          radialLogCut w₀ m M (f ((x : ℂ) + (y₁ : ℂ) * I))| ≤ V x := by
    have hacV := (hf.isACLOn a₁ b₁ a₂ b₂ (by linarith) (by linarith) hrect_sub_Ω).2
    have hdiffV := ae_ae_vertical_of_ae_closedComplexRect hdiff_rect
    filter_upwards [hacV, hdiffV, hV_slice_int] with x hx_ac hx_diff hx_int y₁ hy₁ y₂ hy₂
    exact radialLogCut_slice_sub_le hm_pos hmM (by linarith) (v := I) Complex.norm_I
      (fun t ↦ by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ))
      hx_ac hx_diff hx_int hy₁ hy₂
  have hlog_le : Real.log (M / m) ≤ (9 / ℓ) * Ival := by
    have hinner := exists_inner_continuum_proj hf hℓ hm_pos hQ hz₁_fr rfl hball_m
    have houter := exists_outer_continuum_proj hf hℓ hM_pos hQ hz₂_Q₂ rfl
    have hsub_V : ∀ {p q : ℝ}, p ∈ Icc a₁ b₁ → q ∈ Icc a₁ b₁ → 0 < q - p →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ x ∈ Icc p q,
            (∀ y₁ ∈ Icc a₂ b₂, ∀ y₂ ∈ Icc a₂ b₂,
              |radialLogCut w₀ m M (f ((x : ℂ) + (y₂ : ℂ) * I)) -
                radialLogCut w₀ m M (f ((x : ℂ) + (y₁ : ℂ) * I))| ≤ V x) ∧
            V x ≤ Ival / (q - p) + ε := by
      intro p q hp hq hpq ε hε
      have hsub : Icc p q ⊆ Icc a₁ b₁ := Icc_subset_Icc hp.1 hq.2
      obtain ⟨x, hx, hgood, hVx⟩ := exists_mem_Icc_and_le_div_add (by linarith)
        (hV_int.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hV_good) hε
      have hle_I : ∫ s in Icc p q, V s ≤ Ival := by
        rw [← hV_fubini]
        exact setIntegral_mono_set hV_int (Eventually.of_forall hV_nn) (Eventually.of_forall hsub)
      exact ⟨x, hx, hgood, hVx.trans (by gcongr)⟩
    have hsub_H : ∀ {p q : ℝ}, p ∈ Icc a₂ b₂ → q ∈ Icc a₂ b₂ → 0 < q - p →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ y ∈ Icc p q,
            (∀ x₁ ∈ Icc a₁ b₁, ∀ x₂ ∈ Icc a₁ b₁,
              |radialLogCut w₀ m M (f ((x₂ : ℂ) + (y : ℂ) * I)) -
                radialLogCut w₀ m M (f ((x₁ : ℂ) + (y : ℂ) * I))| ≤ H y) ∧
            H y ≤ Ival / (q - p) + ε := by
      intro p q hp hq hpq ε hε
      have hsub : Icc p q ⊆ Icc a₂ b₂ := Icc_subset_Icc hp.1 hq.2
      obtain ⟨y, hy, hgood, hHy⟩ := exists_mem_Icc_and_le_div_add (by linarith)
        (hH_int.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hH_good) hε
      have hle_I : ∫ s in Icc p q, H s ≤ Ival := by
        rw [← hH_fubini]
        exact setIntegral_mono_set hH_int (Eventually.of_forall hH_nn) (Eventually.of_forall hsub)
      exact ⟨y, hy, hgood, hHy.trans (by gcongr)⟩
    have hmem_coords : ∀ z ∈ Q₀, z.re ∈ Icc a₁ b₁ ∧ z.im ∈ Icc a₂ b₂ := fun z hz ↦ by
      rw [hQ₀_rect, mem_closedComplexRect_iff] at hz; exact hz
    have hlog_eq : ∀ z₁' z₂' : ℂ, ‖f z₁' - w₀‖ ≤ m → M ≤ ‖f z₂' - w₀‖ →
        Real.log (M / m) = radialLogCut w₀ m M (f z₂') - radialLogCut w₀ m M (f z₁') := by
      intro z₁' z₂' h1 h2
      rw [radialLogCut_eq_log_left h1, radialLogCut_eq_log_right hmM.le h2,
        Real.log_div hM_pos.ne' hm_pos.ne']
    have hdiv_half : ∀ {d : ℝ}, ℓ / 2 ≤ d → Ival / d ≤ (2 / ℓ) * Ival := fun {d} hd ↦ by
      calc
        Ival / d ≤ Ival / (ℓ / 2) := div_le_div_of_nonneg_left hIval_nn (by positivity) hd
        _ = (2 / ℓ) * Ival := by field_simp [hℓ.ne']
    have hdiv_sixth : ∀ {d : ℝ}, ℓ / 6 ≤ d → Ival / d ≤ (6 / ℓ) * Ival := fun {d} hd ↦ by
      calc
        Ival / d ≤ Ival / (ℓ / 6) := div_le_div_of_nonneg_left hIval_nn (by positivity) hd
        _ = (6 / ℓ) * Ival := by field_simp [hℓ.ne']
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε3 : 0 < ε / 3 := by positivity
    rcases hinner with ⟨p₁, q₁, hp₁, hq₁, hlen₁, hc₁⟩ | ⟨p₁, q₁, hp₁, hq₁, hlen₁, hc₁⟩ <;>
    rcases houter with ⟨p₂, q₂, hp₂, hq₂, hlen₂, hc₂⟩ | ⟨p₂, q₂, hp₂, hq₂, hlen₂, hc₂⟩
    · obtain ⟨x₁, hx₁, hVx₁_good, hVx₁⟩ := hsub_V hp₁ hq₁ (by linarith) hε3
      obtain ⟨x₂, hx₂, hVx₂_good, hVx₂⟩ := hsub_V hp₂ hq₂ (by linarith) hε3
      obtain ⟨y, hy, hHy_good, hHy⟩ := hsub_H ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
        (show 0 < b₂ - a₂ by simp only [a₂, b₂]; linarith) hε3
      obtain ⟨z₁', hz₁'Q, hz₁'re, hz₁'m⟩ := hc₁ x₁ hx₁
      obtain ⟨z₂', hz₂'Q, hz₂'re, hz₂'M⟩ := hc₂ x₂ hx₂
      have hx₁_ab : x₁ ∈ Icc a₁ b₁ := Icc_subset_Icc hp₁.1 hq₁.2 hx₁
      have hx₂_ab : x₂ ∈ Icc a₁ b₁ := Icc_subset_Icc hp₂.1 hq₂.2 hx₂
      have hz₁'eq : ((x₁ : ℂ) + (z₁'.im : ℂ) * I) = z₁' := by rw [← hz₁'re, Complex.re_add_im]
      have hz₂'eq : ((x₂ : ℂ) + (z₂'.im : ℂ) * I) = z₂' := by rw [← hz₂'re, Complex.re_add_im]
      have hs1 := hVx₁_good z₁'.im (hmem_coords z₁' hz₁'Q).2 y hy
      have hs2 := hHy_good x₁ hx₁_ab x₂ hx₂_ab
      have hs3 := hVx₂_good y hy z₂'.im (hmem_coords z₂' hz₂'Q).2
      rw [hz₁'eq] at hs1; rw [hz₂'eq] at hs3
      have htri : Real.log (M / m) ≤ V x₁ + H y + V x₂ := by
        rw [hlog_eq z₁' z₂' hz₁'m hz₂'M]
        linarith [le_abs_self (radialLogCut w₀ m M (f ((x₁ : ℂ) + (y : ℂ) * I)) -
            radialLogCut w₀ m M (f z₁')),
          le_abs_self (radialLogCut w₀ m M (f ((x₂ : ℂ) + (y : ℂ) * I)) -
            radialLogCut w₀ m M (f ((x₁ : ℂ) + (y : ℂ) * I))),
          le_abs_self (radialLogCut w₀ m M (f z₂') -
            radialLogCut w₀ m M (f ((x₂ : ℂ) + (y : ℂ) * I)))]
      have hb3 : Ival / (b₂ - a₂) = (1 / (2 * ℓ)) * Ival := by
        have : b₂ - a₂ = 2 * ℓ := by simp only [a₂, b₂]; ring
        rw [this]; field_simp [hℓ.ne']
      have hsum : (2 / ℓ) * Ival + (1 / (2 * ℓ)) * Ival + (6 / ℓ) * Ival ≤ (9 / ℓ) * Ival := by
        have hcalc : (9 / ℓ) * Ival -
            ((2 / ℓ) * Ival + (1 / (2 * ℓ)) * Ival + (6 / ℓ) * Ival) = (1 / 2) * (Ival / ℓ) := by
          field_simp [hℓ.ne']; ring
        linarith [div_nonneg hIval_nn hℓ.le]
      linarith [hdiv_half hlen₁, hdiv_sixth hlen₂]
    · obtain ⟨x₁, hx₁, hVx₁_good, hVx₁⟩ := hsub_V hp₁ hq₁ (by linarith) hε3
      obtain ⟨y₂, hy₂, hHy₂_good, hHy₂⟩ := hsub_H hp₂ hq₂ (by linarith) hε3
      obtain ⟨z₁', hz₁'Q, hz₁'re, hz₁'m⟩ := hc₁ x₁ hx₁
      obtain ⟨z₂', hz₂'Q, hz₂'im, hz₂'M⟩ := hc₂ y₂ hy₂
      have hx₁_ab : x₁ ∈ Icc a₁ b₁ := Icc_subset_Icc hp₁.1 hq₁.2 hx₁
      have hy₂_ab : y₂ ∈ Icc a₂ b₂ := Icc_subset_Icc hp₂.1 hq₂.2 hy₂
      have hz₁'eq : ((x₁ : ℂ) + (z₁'.im : ℂ) * I) = z₁' := by rw [← hz₁'re, Complex.re_add_im]
      have hz₂'eq : ((z₂'.re : ℂ) + (y₂ : ℂ) * I) = z₂' := by rw [← hz₂'im, Complex.re_add_im]
      have hs1 := hVx₁_good z₁'.im (hmem_coords z₁' hz₁'Q).2 y₂ hy₂_ab
      have hs2 := hHy₂_good x₁ hx₁_ab z₂'.re (hmem_coords z₂' hz₂'Q).1
      rw [hz₁'eq] at hs1; rw [hz₂'eq] at hs2
      have htri : Real.log (M / m) ≤ V x₁ + H y₂ := by
        rw [hlog_eq z₁' z₂' hz₁'m hz₂'M]
        linarith [le_abs_self (radialLogCut w₀ m M (f ((x₁ : ℂ) + (y₂ : ℂ) * I)) -
            radialLogCut w₀ m M (f z₁')),
          le_abs_self (radialLogCut w₀ m M (f z₂') -
            radialLogCut w₀ m M (f ((x₁ : ℂ) + (y₂ : ℂ) * I)))]
      have hsum : (2 / ℓ) * Ival + (6 / ℓ) * Ival ≤ (9 / ℓ) * Ival := by
        have hcalc : (9 / ℓ) * Ival - ((2 / ℓ) * Ival + (6 / ℓ) * Ival) = Ival / ℓ := by
          field_simp [hℓ.ne']; ring
        linarith [div_nonneg hIval_nn hℓ.le]
      linarith [hdiv_half hlen₁, hdiv_sixth hlen₂]
    · obtain ⟨y₁, hy₁, hHy₁_good, hHy₁⟩ := hsub_H hp₁ hq₁ (by linarith) hε3
      obtain ⟨x₂, hx₂, hVx₂_good, hVx₂⟩ := hsub_V hp₂ hq₂ (by linarith) hε3
      obtain ⟨z₁', hz₁'Q, hz₁'im, hz₁'m⟩ := hc₁ y₁ hy₁
      obtain ⟨z₂', hz₂'Q, hz₂'re, hz₂'M⟩ := hc₂ x₂ hx₂
      have hy₁_ab : y₁ ∈ Icc a₂ b₂ := Icc_subset_Icc hp₁.1 hq₁.2 hy₁
      have hx₂_ab : x₂ ∈ Icc a₁ b₁ := Icc_subset_Icc hp₂.1 hq₂.2 hx₂
      have hz₁'eq : ((z₁'.re : ℂ) + (y₁ : ℂ) * I) = z₁' := by rw [← hz₁'im, Complex.re_add_im]
      have hz₂'eq : ((x₂ : ℂ) + (z₂'.im : ℂ) * I) = z₂' := by rw [← hz₂'re, Complex.re_add_im]
      have hs1 := hHy₁_good z₁'.re (hmem_coords z₁' hz₁'Q).1 x₂ hx₂_ab
      have hs2 := hVx₂_good y₁ hy₁_ab z₂'.im (hmem_coords z₂' hz₂'Q).2
      rw [hz₁'eq] at hs1; rw [hz₂'eq] at hs2
      have htri : Real.log (M / m) ≤ H y₁ + V x₂ := by
        rw [hlog_eq z₁' z₂' hz₁'m hz₂'M]
        linarith [le_abs_self (radialLogCut w₀ m M (f ((x₂ : ℂ) + (y₁ : ℂ) * I)) -
            radialLogCut w₀ m M (f z₁')),
          le_abs_self (radialLogCut w₀ m M (f z₂') -
            radialLogCut w₀ m M (f ((x₂ : ℂ) + (y₁ : ℂ) * I)))]
      have hsum : (2 / ℓ) * Ival + (6 / ℓ) * Ival ≤ (9 / ℓ) * Ival := by
        have hcalc : (9 / ℓ) * Ival - ((2 / ℓ) * Ival + (6 / ℓ) * Ival) = Ival / ℓ := by
          field_simp [hℓ.ne']; ring
        linarith [div_nonneg hIval_nn hℓ.le]
      linarith [hdiv_half hlen₁, hdiv_sixth hlen₂]
    · obtain ⟨y₁, hy₁, hHy₁_good, hHy₁⟩ := hsub_H hp₁ hq₁ (by linarith) hε3
      obtain ⟨y₂, hy₂, hHy₂_good, hHy₂⟩ := hsub_H hp₂ hq₂ (by linarith) hε3
      obtain ⟨x, hx, hVx_good, hVx⟩ := hsub_V ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
        (show 0 < b₁ - a₁ by simp only [a₁, b₁]; linarith) hε3
      obtain ⟨z₁', hz₁'Q, hz₁'im, hz₁'m⟩ := hc₁ y₁ hy₁
      obtain ⟨z₂', hz₂'Q, hz₂'im, hz₂'M⟩ := hc₂ y₂ hy₂
      have hy₁_ab : y₁ ∈ Icc a₂ b₂ := Icc_subset_Icc hp₁.1 hq₁.2 hy₁
      have hy₂_ab : y₂ ∈ Icc a₂ b₂ := Icc_subset_Icc hp₂.1 hq₂.2 hy₂
      have hz₁'eq : ((z₁'.re : ℂ) + (y₁ : ℂ) * I) = z₁' := by rw [← hz₁'im, Complex.re_add_im]
      have hz₂'eq : ((z₂'.re : ℂ) + (y₂ : ℂ) * I) = z₂' := by rw [← hz₂'im, Complex.re_add_im]
      have hs1 := hHy₁_good z₁'.re (hmem_coords z₁' hz₁'Q).1 x hx
      have hs2 := hVx_good y₁ hy₁_ab y₂ hy₂_ab
      have hs3 := hHy₂_good x hx z₂'.re (hmem_coords z₂' hz₂'Q).1
      rw [hz₁'eq] at hs1; rw [hz₂'eq] at hs3
      have htri : Real.log (M / m) ≤ H y₁ + V x + H y₂ := by
        rw [hlog_eq z₁' z₂' hz₁'m hz₂'M]
        linarith [le_abs_self (radialLogCut w₀ m M (f ((x : ℂ) + (y₁ : ℂ) * I)) -
            radialLogCut w₀ m M (f z₁')),
          le_abs_self (radialLogCut w₀ m M (f ((x : ℂ) + (y₂ : ℂ) * I)) -
            radialLogCut w₀ m M (f ((x : ℂ) + (y₁ : ℂ) * I))),
          le_abs_self (radialLogCut w₀ m M (f z₂') -
            radialLogCut w₀ m M (f ((x : ℂ) + (y₂ : ℂ) * I)))]
      have hb3 : Ival / (b₁ - a₁) = (1 / (2 * ℓ)) * Ival := by
        have : b₁ - a₁ = 2 * ℓ := by simp only [a₁, b₁]; ring
        rw [this]; field_simp [hℓ.ne']
      have hsum : (2 / ℓ) * Ival + (1 / (2 * ℓ)) * Ival + (6 / ℓ) * Ival ≤ (9 / ℓ) * Ival := by
        have hcalc : (9 / ℓ) * Ival -
            ((2 / ℓ) * Ival + (1 / (2 * ℓ)) * Ival + (6 / ℓ) * Ival) = (1 / 2) * (Ival / ℓ) := by
          field_simp [hℓ.ne']; ring
        linarith [div_nonneg hIval_nn hℓ.le]
      linarith [hdiv_half hlen₁, hdiv_sixth hlen₂]
  have hIval_sq_le : Ival ^ 2 ≤ 8 * Real.pi * K * ℓ ^ 2 * Real.log (M / m) := by
    have hcs := sq_setIntegral_le_volume_real_mul_setIntegral_sq
      (isCompact_axisSquare z₀ (2 * ℓ)).measure_lt_top.ne hg_int hg_sq_int
    rw [volume_real_axisSquare, max_eq_left (by positivity : 0 ≤ 2 * ℓ)] at hcs
    have hρJ_int : IntegrableOn (fun z : ℂ ↦ ρ (f z) ^ 2 * complexJacobian f z) Q₀ volume := by
      refine ((hf.integrableOn_complexJacobian_of_isCompact
        (isCompact_axisSquare _ _) hQ).const_mul (m⁻¹ ^ 2)).mono'
        ((hρf_aem.aestronglyMeasurable.pow 2).mul
          (measurable_complexJacobian f).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ hf.ae_complexJacobian_pos] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hz.le)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (annulusWeight_nonneg w₀ m M (f z)) (annulusWeight_le_inv hm_pos (f z)) 2)
        hz.le
    have hdil_int : ∫ z in Q₀, g z ^ 2 ≤ K * ∫ z in Q₀, ρ (f z) ^ 2 * complexJacobian f z := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict hg_sq_int (hρJ_int.const_mul K) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ
        (hf.ae_norm_fderiv_sq_le_mul_complexJacobian)] with z hz
      change (ρ (f z) * ‖fderiv ℝ f z‖) ^ 2 ≤ K * (ρ (f z) ^ 2 * complexJacobian f z)
      rw [mul_pow]
      nlinarith [sq_nonneg (ρ (f z))]
    have hcov_bound : ∫ z in Q₀, ρ (f z) ^ 2 * complexJacobian f z ≤
        2 * Real.pi * Real.log (M / m) := by
      let A : Set ℂ := {w : ℂ | m ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ M}
      have hA_closed : IsClosed A :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
      have hA_comp : IsCompact A :=
        (isCompact_closedBall w₀ M).of_isClosed_subset hA_closed fun w hw ↦ by
          simpa [mem_closedBall, dist_eq_norm] using hw.2
      have hA_cont : ContinuousOn (fun w : ℂ ↦ (‖w - w₀‖ ^ 2)⁻¹) A := fun w hw ↦
        (((continuous_id.sub continuous_const).norm.pow 2).continuousAt.inv₀
          (pow_ne_zero 2 (hm_pos.trans_le hw.1).ne')).continuousWithinAt
      have hA_int : IntegrableOn (fun w : ℂ ↦ (‖w - w₀‖ ^ 2)⁻¹) A volume :=
        hA_cont.integrableOn_compact hA_comp
      have hρJ_nn : 0 ≤ᵐ[volume.restrict Q₀] fun z : ℂ ↦ ρ (f z) ^ 2 * complexJacobian f z := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ hf.ae_complexJacobian_pos] with z hz
        exact mul_nonneg (sq_nonneg _) hz.le
      have hofReal_le : ENNReal.ofReal (∫ z in Q₀, ρ (f z) ^ 2 * complexJacobian f z) ≤
          ENNReal.ofReal (2 * Real.pi * Real.log (M / m)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hρJ_int hρJ_nn,
          ← setIntegral_annulus_inv_sq w₀ hm_pos hmM.le,
          ofReal_integral_eq_lintegral_ofReal hA_int (Eventually.of_forall fun _ ↦ by positivity)]
        have hstep1 : ∫⁻ z in Q₀, ENNReal.ofReal (ρ (f z) ^ 2 * complexJacobian f z) =
            ∫⁻ z in Q₀, ENNReal.ofReal (complexJacobian f z) * ENNReal.ofReal (ρ (f z) ^ 2) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ
            hf.ae_complexJacobian_pos] with z _
          rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
        rw [hstep1]
        refine (hf.lintegral_complexJacobian_mul_le (measurableSet_axisSquare _ _) hQ
          (fun w ↦ ENNReal.ofReal (ρ w ^ 2))).trans ?_
        have hpt : ∀ w : ℂ, ENNReal.ofReal (ρ w ^ 2) ≤
            A.indicator (fun u ↦ ENNReal.ofReal ((‖u - w₀‖ ^ 2)⁻¹)) w := fun w ↦ by
          simp only [ρ, annulusWeight]
          split_ifs with h
          · have hwA : w ∈ A := ⟨h.1.le, h.2.le⟩
            rw [Set.indicator_of_mem hwA, inv_pow]
          · simp
        calc
          ∫⁻ w in f '' Q₀, ENNReal.ofReal (ρ w ^ 2)
            ≤ ∫⁻ w, ENNReal.ofReal (ρ w ^ 2) := setLIntegral_le_lintegral _ _
          _ ≤ ∫⁻ w, A.indicator (fun u ↦ ENNReal.ofReal ((‖u - w₀‖ ^ 2)⁻¹)) w :=
              lintegral_mono hpt
          _ = ∫⁻ w in A, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) :=
              lintegral_indicator hA_closed.measurableSet _
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal_le
    calc
      Ival ^ 2 ≤ (2 * ℓ) ^ 2 * ∫ z in Q₀, g z ^ 2 := hcs
      _ ≤ (2 * ℓ) ^ 2 * (K * ∫ z in Q₀, ρ (f z) ^ 2 * complexJacobian f z) :=
          mul_le_mul_of_nonneg_left hdil_int (sq_nonneg _)
      _ ≤ (2 * ℓ) ^ 2 * (K * (2 * Real.pi * Real.log (M / m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcov_bound (by linarith))
            (sq_nonneg _)
      _ = 8 * Real.pi * K * ℓ ^ 2 * Real.log (M / m) := by ring
  have hlog_bound : Real.log (M / m) ≤ 648 * Real.pi * K := by
    have hsq1 : (Real.log (M / m)) ^ 2 ≤ (9 / ℓ * Ival) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 2
    have hsq2 : ℓ ^ 2 * (Real.log (M / m)) ^ 2 ≤ 81 * Ival ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg ℓ)
      have hcalc : ℓ ^ 2 * (9 / ℓ * Ival) ^ 2 = 81 * Ival ^ 2 := by
        field_simp [hℓ.ne']; ring
      rwa [hcalc] at hmul
    have hcomb : ℓ ^ 2 * (Real.log (M / m)) ^ 2 ≤
        (648 * Real.pi * K) * (ℓ ^ 2 * Real.log (M / m)) := by
      nlinarith
    have hpos : 0 < ℓ ^ 2 * Real.log (M / m) := by positivity
    nlinarith
  have hM_le : M ≤ Real.exp (648 * Real.pi * K) * m := by
    have h1 : M / m ≤ Real.exp (648 * Real.pi * K) := by
      rw [← Real.exp_log (div_pos hM_pos hm_pos)]
      exact Real.exp_le_exp.mpr hlog_bound
    exact (div_le_iff₀ hm_pos).mp h1
  calc
    ∫ z in Q₂, complexJacobian f z
      ≤ Real.pi * M ^ 2 := hJ2_le
    _ ≤ Real.pi * (Real.exp (648 * Real.pi * K) * m) ^ 2 := by gcongr
    _ = Real.exp (1296 * Real.pi * K) * (Real.pi * m ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        push_cast
        ring_nf
    _ ≤ Real.exp (1296 * Real.pi * K) * ∫ z in Q₁, complexJacobian f z :=
        mul_le_mul_of_nonneg_left hJ1_ge (Real.exp_pos _).le

end JacobianDoubling

end Complex
