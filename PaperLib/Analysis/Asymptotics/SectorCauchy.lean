module

public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Right-Half-Plane Sector Geometry, Ray-Rotation Cauchy Identity, and Cauchy Bounds

This module develops right half-plane sector geometry for
$D_\delta = \{z \in \mathbb{C} \setminus \{0\} : |\arg z| < \pi / 2 - \delta\}
= \Sigma_{\pi / 2 - \delta}$, the Cauchy ray-rotation identity for improper integrals along rays
in an open sector, the `Asymptotics.IsSectorRapidDecay` predicate with its algebraic closure API,
and uniform Cauchy derivative estimates for exponentially decaying holomorphic functions on sectors.

## Main declarations

- **Sector geometry (`Complex`)**: `mem_openSector_pi_div_two_iff`,
  `mem_openSector_pi_div_two_sub_iff`, `sin_mul_norm_le_re_of_mem_openSector`,
  `norm_le_inv_sin_mul_re_of_mem_openSector`, `sin_mul_norm_le_re_of_mem_closedSector`,
  `mul_ofReal_mem_openSector_iff`.
- **Ray-rotation Cauchy identity (`Complex`)**: `integrableOn_Ioi_mul_of_openSector_bound`,
  `integrableOn_Ioi_of_openSector_bound`, `setIntegral_Ioi_mul_eq_inv_mul`.
- **Sectorial rapid decay & Cauchy bounds (`Asymptotics`)**: `IsSectorRapidDecay`,
  `isSectorRapidDecay_iff`, `IsSectorRapidDecay.mono`, `IsSectorRapidDecay.deriv_bound`,
  `IsSectorRapidDecay.zero`, `IsSectorRapidDecay.add`, `IsSectorRapidDecay.const_mul`,
  `IsSectorRapidDecay.neg`, `IsSectorRapidDecay.sub`,
  `isSectorRapidDecay_of_closedBall_exp_re_bound`,
  `isSectorRapidDecay_of_openSector_exp_re_bound`.
-/

@[expose] public section

open Set Metric Filter MeasureTheory intervalIntegral
open scoped Topology Nat

namespace Complex

/-! ### 1. Right-Half-Plane Sector Geometry Bridges -/

section SectorGeometry

/-- The open sector $\Sigma_{\pi / 2}$ coincides with the open right half-plane
$\{z \in \mathbb{C} : \mathrm{Re}\, z > 0\}$. -/
theorem mem_openSector_pi_div_two_iff {z : ℂ} :
    z ∈ openSector (Real.pi / 2) ↔ 0 < z.re := by
  rw [mem_openSector_iff, abs_arg_lt_pi_div_two_iff]
  constructor
  · rintro ⟨hz0, hre | rfl⟩
    · exact hre
    · exact (hz0 rfl).elim
  · intro hre
    exact ⟨fun h0 ↦ by simp [h0] at hre, Or.inl hre⟩

/-- Right positive real scaling invariance of open complex sectors: for $t > 0$,
$z \cdot t \in \Sigma_\omega \iff z \in \Sigma_\omega$. -/
theorem mul_ofReal_mem_openSector_iff {ω t : ℝ} (ht : 0 < t) {z : ℂ} :
    z * (t : ℂ) ∈ openSector ω ↔ z ∈ openSector ω := by
  rw [mul_comm, ofReal_mul_mem_openSector_iff ht]

/-- For $0 < \delta < \pi / 2$, the sector $\Sigma_{\pi / 2 - \delta}$ is characterized in
Cartesian coordinates by $\mathrm{Re}\, z > 0$ and
$|\mathrm{Im}\, z| < \cot(\delta)\,\mathrm{Re}\, z$. -/
theorem mem_openSector_pi_div_two_sub_iff {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2)
    {z : ℂ} :
    z ∈ openSector (Real.pi / 2 - δ) ↔ 0 < z.re ∧ |z.im| < Real.cot δ * z.re := by
  have hcot : Real.cot δ = Real.tan (Real.pi / 2 - δ) := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have hθ_mem : Real.pi / 2 - δ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have htan_eq : ∀ {w : ℂ}, w ≠ 0 → Real.tan |w.arg| = |w.im| / w.re := fun {w} hw0 ↦ by
    rw [Real.tan_eq_sin_div_cos, ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi w),
      Real.cos_abs, ← Complex.norm_mul_sin_arg w, ← Complex.norm_mul_cos_arg w, abs_mul,
      abs_of_nonneg (norm_nonneg w), mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hw0)]
  constructor
  · intro hz
    have hz' := mem_openSector_iff.mp hz
    have hre : 0 < z.re :=
      mem_openSector_pi_div_two_iff.mp (openSector_mono (by linarith) hz)
    refine ⟨hre, ?_⟩
    have harg_mem : |z.arg| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], by linarith [hz'.2]⟩
    have htan_lt : Real.tan |z.arg| < Real.cot δ := by
      rw [hcot]; exact Real.strictMonoOn_tan harg_mem hθ_mem hz'.2
    rwa [htan_eq hz'.1, div_lt_iff₀ hre] at htan_lt
  · rintro ⟨hre, him⟩
    have hz_half' := mem_openSector_iff.mp (mem_openSector_pi_div_two_iff.mpr hre)
    have harg_mem : |z.arg| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], hz_half'.2⟩
    have htan_lt : Real.tan |z.arg| < Real.tan (Real.pi / 2 - δ) := by
      rw [htan_eq hz_half'.1, ← hcot, div_lt_iff₀ hre]; exact him
    rw [mem_openSector_iff]
    refine ⟨hz_half'.1, ?_⟩
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (Real.strictMonoOn_tan.monotoneOn hθ_mem harg_mem hge) htan_lt

/-- Coercivity lower bound $\sin(\delta)\,\|z\| \le \mathrm{Re}\, z$ on the open sector
$\Sigma_{\pi / 2 - \delta}$ for $0 \le \delta < \pi / 2$. -/
theorem sin_mul_norm_le_re_of_mem_openSector {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ openSector (Real.pi / 2 - δ)) :
    Real.sin δ * ‖z‖ ≤ z.re := by
  have hz' := mem_openSector_iff.mp hz
  have hcos_le : Real.cos (Real.pi / 2 - δ) ≤ Real.cos z.arg := by
    rw [← Real.cos_abs z.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz'.2.le
  rw [Real.cos_pi_div_two_sub] at hcos_le
  rw [← Complex.norm_mul_cos_arg z, mul_comm]
  exact mul_le_mul_of_nonneg_left hcos_le (norm_nonneg z)

/-- Upper norm bound $\|z\| \le (\sin \delta)^{-1} \mathrm{Re}\, z$ on
$\Sigma_{\pi / 2 - \delta}$ for $0 < \delta < \pi / 2$. -/
theorem norm_le_inv_sin_mul_re_of_mem_openSector {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ openSector (Real.pi / 2 - δ)) :
    ‖z‖ ≤ (Real.sin δ)⁻¹ * z.re := by
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  rw [← div_eq_inv_mul, le_div_iff₀' hsin]
  exact sin_mul_norm_le_re_of_mem_openSector hδ0.le hδ hz

/-- Coercivity lower bound $\sin(\delta)\,\|z\| \le \mathrm{Re}\, z$ on the closed sector
$\overline{\Sigma}_{\pi / 2 - \delta}$ for $0 \le \delta < \pi / 2$. -/
theorem sin_mul_norm_le_re_of_mem_closedSector {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ closedSector (Real.pi / 2 - δ)) :
    Real.sin δ * ‖z‖ ≤ z.re := by
  rcases mem_closedSector_iff.mp hz with rfl | harg
  · simp
  · have hcos_le : Real.cos (Real.pi / 2 - δ) ≤ Real.cos z.arg := by
      rw [← Real.cos_abs z.arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
    rw [Real.cos_pi_div_two_sub] at hcos_le
    rw [← Complex.norm_mul_cos_arg z, mul_comm]
    exact mul_le_mul_of_nonneg_left hcos_le (norm_nonneg z)

end SectorGeometry

/-! ### 2. Ray-Rotation Cauchy Identity on Open Sectors -/

section RayRotation

private lemma hasDerivAt_neg_inv_mul_one_add {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ -(1 / (a * (1 + a * t)))) (1 / (1 + a * x) ^ 2) x := by
  have h1 : 0 < 1 + a * x := by nlinarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ a * (1 + a * t)) (a ^ 2) x := by
    simpa [pow_two] using
      (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul a)).congr_deriv
        (by ring)).const_mul a
  refine (hd1.inv (mul_pos ha h1).ne').neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [one_div]) |>.congr_deriv ?_
  field_simp [ha.ne', h1.ne']

private lemma tendsto_neg_inv_mul_one_add {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ -(1 / (a * (1 + a * t)))) atTop (𝓝 0) := by
  have hinf : Tendsto (fun t : ℝ ↦ a * (1 + a * t)) atTop atTop :=
    Tendsto.const_mul_atTop ha
      (tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop ha tendsto_id))
  simpa using (tendsto_inv_atTop_zero.comp hinf).neg

/-- Integrability of $x \mapsto (1 + a x)^{-2}$ on $(0, \infty)$ for $a > 0$. -/
lemma integrableOn_Ioi_one_div_one_add_mul_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ (1 : ℝ) / (1 + a * x) ^ 2) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx ↦ hasDerivAt_neg_inv_mul_one_add ha (mem_Ici.mp hx)) (fun _ _ ↦ by positivity)
    (tendsto_neg_inv_mul_one_add ha)

/-- Exact integral $\int_0^\infty (1 + a x)^{-2}\,dx = a^{-1}$ for $a > 0$. -/
lemma integral_Ioi_one_div_one_add_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), (1 : ℝ) / (1 + a * x) ^ 2 = a⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx ↦ hasDerivAt_neg_inv_mul_one_add ha (mem_Ici.mp hx))
    (integrableOn_Ioi_one_div_one_add_mul_sq ha) (tendsto_neg_inv_mul_one_add ha)]
  simp [one_div]

/-- Integrability of $x \mapsto f(z x)$ on $(0, \infty)$ for a holomorphic function $f$ on an open
sector $\Sigma_\theta$ satisfying a quadratic decay bound $\|f(w)\| \le C / (1 + \|w\|)^2$. -/
theorem integrableOn_Ioi_mul_of_openSector_bound {θ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openSector θ))
    (hbound : ∃ C : ℝ, ∀ w ∈ openSector θ, ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    {z : ℂ} (hz : z ∈ openSector θ) :
    IntegrableOn (fun x : ℝ ↦ f (z * (x : ℂ))) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hbound
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (mem_openSector_iff.mp hz).1
  have hcont : ContinuousOn (fun x : ℝ ↦ f (z * (x : ℂ))) (Ioi 0) :=
    hf.continuousOn.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
      fun x hx ↦ (mul_ofReal_mem_openSector_iff hx).mpr hz
  refine ((integrableOn_Ioi_one_div_one_add_mul_sq hzn).const_mul (max C 0)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hnx : ‖z * (x : ℂ)‖ = ‖z‖ * x := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (le_of_lt hx)]
  calc ‖f (z * (x : ℂ))‖ ≤ C / (1 + ‖z * (x : ℂ)‖) ^ 2 :=
        hC _ ((mul_ofReal_mem_openSector_iff hx).mpr hz)
    _ ≤ max C 0 * (1 / (1 + ‖z‖ * x) ^ 2) := by
        rw [hnx, ← mul_one_div]
        exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)

/-- Integrability of $x \mapsto f(x)$ on $(0, \infty)$ for a holomorphic function $f$ on an open
sector $\Sigma_\theta$ ($\theta > 0$) satisfying $\|f(w)\| \le C / (1 + \|w\|)^2$. -/
theorem integrableOn_Ioi_of_openSector_bound {θ : ℝ} (hθ0 : 0 < θ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openSector θ))
    (hbound : ∃ C : ℝ, ∀ w ∈ openSector θ, ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2) :
    IntegrableOn (fun x : ℝ ↦ f (x : ℂ)) (Ioi 0) := by
  have h1 : (1 : ℂ) ∈ openSector θ := by
    simpa only [Complex.ofReal_one] using ofReal_mem_openSector zero_lt_one hθ0
  simpa only [one_mul] using integrableOn_Ioi_mul_of_openSector_bound hf hbound h1

private lemma tendsto_intervalIntegral_of_integrableOn_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : IntegrableOn g (Ioi 0)) {a b : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ b n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (hb_lim : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ ∫ x in a n..b n, g x) atTop (𝓝 (∫ x in Ioi (0 : ℝ), g x)) := by
  have h_eq : ∀ n, ∫ x in a n..b n, g x =
      ∫ x in Ioi (0 : ℝ), (Ioc (a n) (b n)).indicator g x := fun n ↦ by
    rw [intervalIntegral.integral_of_le (hab n),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (ha_pos n).le))]
  simp_rw [h_eq]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
    (fun n ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc) hg.norm
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Ioc (a n) (b n) <;> simp [hx]) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha_lim.eventually (gt_mem_nhds hx),
    hb_lim.eventually (eventually_ge_atTop x)] with n han hbn
  rw [Set.indicator_of_mem (⟨han, hbn⟩ : x ∈ Ioc (a n) (b n))]

private lemma exp_mem_openSector_of_im_mem {θ : ℝ} {ψ : ℝ} (hψ : |ψ| < θ) {w : ℂ}
    (hw : w.im ∈ uIcc (0 : ℝ) ψ) : Complex.exp w ∈ openSector θ := by
  have him : |w.im| ≤ |ψ| := by
    rcases le_total 0 ψ with h0 | h0
    · rw [uIcc_of_le h0] at hw; rw [abs_of_nonneg hw.1, abs_of_nonneg h0]; exact hw.2
    · rw [uIcc_of_ge h0] at hw; rw [abs_of_nonpos hw.2, abs_of_nonpos h0]; linarith [hw.1]
  have hsplit : Complex.exp w =
      ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
    calc Complex.exp w = Complex.exp ((w.re : ℂ) + (w.im : ℂ) * Complex.I) := by
          rw [Complex.re_add_im]
      _ = ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
          rw [Complex.exp_add, Complex.ofReal_exp]
  rw [hsplit]
  exact (ofReal_mul_mem_openSector_iff (Real.exp_pos w.re)).mpr
    (exp_mul_I_mem_openSector (him.trans_lt hψ))

private lemma setIntegral_Ioi_mul_rect_identity {θ : ℝ} (hθ0 : 0 < θ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openSector θ)) {z : ℂ} (hz : z ∈ openSector θ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (∫ x in r..R, f (x : ℂ)) - z * (∫ u in (r / ‖z‖)..(R / ‖z‖), f (z * (u : ℂ))) =
      Complex.I • (∫ t in (0 : ℝ)..z.arg,
          Complex.exp ((Real.log r : ℂ) + (t : ℂ) * Complex.I) *
            f (Complex.exp ((Real.log r : ℂ) + (t : ℂ) * Complex.I))) -
      Complex.I • (∫ t in (0 : ℝ)..z.arg,
          Complex.exp ((Real.log R : ℂ) + (t : ℂ) * Complex.I) *
            f (Complex.exp ((Real.log R : ℂ) + (t : ℂ) * Complex.I))) := by
  have hz' := mem_openSector_iff.mp hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz'.1
  have hR : 0 < R := hr.trans_le hrR
  let a : ℝ := Real.log r
  let b : ℝ := Real.log R
  let g : ℂ → ℂ := fun w ↦ Complex.exp w * f (Complex.exp w)
  have hg_diff : DifferentiableOn ℂ g (uIcc a b ×ℂ uIcc 0 z.arg) := fun w hw ↦
    ((Complex.differentiableAt_exp).mul ((hf.differentiableAt ((isOpen_openSector θ).mem_nhds
      (exp_mem_openSector_of_im_mem hz'.2 hw.2))).comp
      w Complex.differentiableAt_exp)).differentiableWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ⟨a, 0⟩ ⟨b, z.arg⟩ (by simpa [Complex.reProdIm] using hg_diff)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hcauchy
  have hbot : ∫ s in a..b, g (s : ℂ) = ∫ x in r..R, f (x : ℂ) := by
    simp_rw [show ∀ s : ℝ, g (s : ℂ) = Real.exp s • f ((Real.exp s : ℝ) : ℂ) from
      fun s ↦ by simp [g, Complex.ofReal_exp, Complex.real_smul]]
    have hcont_f : ContinuousOn (fun x : ℝ ↦ f (x : ℂ)) (Real.exp '' uIcc a b) :=
      hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (by rintro x ⟨s, _, rfl⟩; exact ofReal_mem_openSector (Real.exp_pos s) hθ0)
    simpa [a, b, Real.exp_log hr, Real.exp_log hR] using intervalIntegral.integral_deriv_smul_comp''
      (a := a) (b := b) (f := Real.exp) (f' := Real.exp) Real.continuous_exp.continuousOn
      (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt)
      Real.continuous_exp.continuousOn hcont_f
  have htop : ∫ s in a..b, g ((s : ℂ) + (z.arg : ℂ) * Complex.I) =
      z * ∫ u in (r / ‖z‖)..(R / ‖z‖), f (z * (u : ℂ)) := by
    let e : ℂ := Complex.exp ((z.arg : ℂ) * Complex.I)
    have he_eq : e * (‖z‖ : ℂ) = z := by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I z
    simp_rw [show ∀ s : ℝ, g ((s : ℂ) + (z.arg : ℂ) * Complex.I) =
        e * (Real.exp s • f (e * ((Real.exp s : ℝ) : ℂ))) from fun s ↦ by
      simp only [g, Complex.exp_add, Complex.ofReal_exp, Complex.real_smul, e]; ring_nf]
    rw [intervalIntegral.integral_const_mul]
    have hcont_fe : ContinuousOn (fun x : ℝ ↦ f (e * (x : ℂ))) (Real.exp '' uIcc a b) :=
      hf.continuousOn.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
        (by rintro x ⟨s, _, rfl⟩; exact (mul_ofReal_mem_openSector_iff
          (Real.exp_pos s)).mpr (exp_mul_I_mem_openSector hz'.2))
    have hsub := intervalIntegral.integral_deriv_smul_comp'' (a := a) (b := b)
      (f := Real.exp) (f' := Real.exp) (g := fun x : ℝ ↦ f (e * (x : ℂ)))
      Real.continuous_exp.continuousOn (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt)
      Real.continuous_exp.continuousOn hcont_fe
    simp only [Function.comp_def, a, b, Real.exp_log hr, Real.exp_log hR] at hsub
    have hscale := intervalIntegral.smul_integral_comp_mul_left
      (f := fun x : ℝ ↦ f (e * (x : ℂ))) (a := r / ‖z‖) (b := R / ‖z‖) ‖z‖
    rw [mul_div_cancel₀ r hzn.ne', mul_div_cancel₀ R hzn.ne', Complex.real_smul] at hscale
    rw [hsub, ← hscale, ← mul_assoc, he_eq]
    congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [Complex.ofReal_mul, ← mul_assoc, he_eq]
  rw [hbot, htop] at hcauchy
  linear_combination hcauchy

/-- **Cauchy ray-rotation identity** on an open sector $\Sigma_\theta$ ($\theta > 0$):
if $f$ is holomorphic on $\Sigma_\theta$ and $\|f(w)\| \le C / (1 + \|w\|)^2$ on $\Sigma_\theta$,
then for every $z \in \Sigma_\theta$,
$\int_0^\infty f(z x)\,dx = z^{-1} \int_0^\infty f(x)\,dx$. -/
theorem setIntegral_Ioi_mul_eq_inv_mul {θ : ℝ} (hθ0 : 0 < θ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openSector θ))
    (hbound : ∃ C : ℝ, ∀ w ∈ openSector θ, ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    {z : ℂ} (hz : z ∈ openSector θ) :
    ∫ x in Ioi (0 : ℝ), f (z * (x : ℂ)) = z⁻¹ * ∫ x in Ioi (0 : ℝ), f (x : ℂ) := by
  obtain ⟨C, hC⟩ := hbound
  set M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hz' := mem_openSector_iff.mp hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz'.1
  let g : ℂ → ℂ := fun w ↦ Complex.exp w * f (Complex.exp w)
  have hvert : ∀ {s : ℝ}, 0 < s →
      ‖Complex.I • ∫ t in (0 : ℝ)..z.arg,
          g ((Real.log s : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        |z.arg| * (M * s / (1 + s) ^ 2) := fun {s} hs ↦ by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * s / (1 + s) ^ 2)
      fun t ht ↦ ?_).trans_eq (by rw [sub_zero, mul_comm])
    let w : ℂ := Complex.exp ((Real.log s : ℂ) + (t : ℂ) * Complex.I)
    have hmem : w ∈ openSector θ :=
      exp_mem_openSector_of_im_mem hz'.2 (by simpa using Set.uIoc_subset_uIcc ht)
    have hnorm_w : ‖w‖ = s := by dsimp [w]; rw [Complex.norm_exp]; simp [Real.exp_log hs]
    have hfb : ‖f w‖ ≤ M / (1 + s) ^ 2 := by
      rw [← hnorm_w]
      exact (hC w hmem).trans (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    calc ‖g ((Real.log s : ℂ) + (t : ℂ) * Complex.I)‖ = s * ‖f w‖ := by
          dsimp [g, w]; rw [norm_mul, hnorm_w]
      _ ≤ M * s / (1 + s) ^ 2 := (mul_le_mul_of_nonneg_left hfb hs.le).trans_eq (by ring)
  let rseq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  let Rseq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hr_pos : ∀ n, 0 < rseq n := fun n ↦ by positivity
  have hrR : ∀ n, rseq n ≤ Rseq n := fun n ↦ by
    dsimp [rseq, Rseq]; rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hr_lim : Tendsto rseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hR_lim : Tendsto Rseq atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlhs_lim : Tendsto
      (fun n ↦ (∫ x in rseq n..Rseq n, f (x : ℂ)) -
        z * (∫ u in (rseq n / ‖z‖)..(Rseq n / ‖z‖), f (z * (u : ℂ))))
      atTop (𝓝 ((∫ x in Ioi (0 : ℝ), f (x : ℂ)) -
        z * ∫ u in Ioi (0 : ℝ), f (z * (u : ℂ)))) :=
    (tendsto_intervalIntegral_of_integrableOn_Ioi
      (integrableOn_Ioi_of_openSector_bound hθ0 hf ⟨C, hC⟩) hr_pos hrR hr_lim hR_lim).sub
      ((tendsto_intervalIntegral_of_integrableOn_Ioi
        (integrableOn_Ioi_mul_of_openSector_bound hf ⟨C, hC⟩ hz)
        (fun n ↦ div_pos (hr_pos n) hzn) (fun n ↦ div_le_div_of_nonneg_right (hrR n) hzn.le)
        (by simpa using hr_lim.div_const ‖z‖) (Tendsto.atTop_div_const hzn hR_lim)).const_mul z)
  have hrhs_lim : Tendsto
      (fun n ↦ Complex.I •
          (∫ t in (0 : ℝ)..z.arg, g ((Real.log (rseq n) : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I •
          (∫ t in (0 : ℝ)..z.arg, g ((Real.log (Rseq n) : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Complex.I •
        ∫ t in (0 : ℝ)..z.arg,
          g ((Real.log (rseq n) : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun n ↦ |z.arg| * (M * rseq n))
        (fun n ↦ (hvert (hr_pos n)).trans (mul_le_mul_of_nonneg_left
          (div_le_self (mul_nonneg hM0 (hr_pos n).le) (by nlinarith [hr_pos n])) (abs_nonneg _)))
        (by simpa using (hr_lim.const_mul M).const_mul |z.arg|)
    have h2 : Tendsto (fun n ↦ Complex.I •
        ∫ t in (0 : ℝ)..z.arg,
          g ((Real.log (Rseq n) : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ |z.arg| * (M / (1 + Rseq n))) (fun n ↦ ?_) ?_
      · refine (hvert (by positivity : 0 < Rseq n)).trans
          (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        have hpos : 0 < 1 + Rseq n := by positivity
        calc M * Rseq n / (1 + Rseq n) ^ 2
            ≤ M * (1 + Rseq n) / (1 + Rseq n) ^ 2 := by gcongr; linarith
          _ = M / (1 + Rseq n) := by field_simp [hpos.ne']
      · have hinv : Tendsto (fun n ↦ M / (1 + Rseq n)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hR_lim)).const_mul M
        simpa using hinv.const_mul |z.arg|
    simpa using h1.sub h2
  have heq :
      (∫ x in Ioi (0 : ℝ), f (x : ℂ)) - z * ∫ u in Ioi (0 : ℝ), f (z * (u : ℂ)) = 0 :=
    tendsto_nhds_unique (hlhs_lim.congr fun n ↦
      setIntegral_Ioi_mul_rect_identity hθ0 hf hz (hr_pos n) (hrR n)) hrhs_lim
  rw [← (sub_eq_zero.mp heq).symm, inv_mul_cancel_left₀ hz'.1]

end RayRotation

end Complex

namespace Asymptotics

/-! ### 3. Sectorial Rapid Decay and Cauchy Derivative Estimates -/

section SectorRapidDecay

/-- A function $f : \mathbb{C} \to \mathbb{C}$ has *sectorial rapid decay* of margin $\delta$
if $f$ is holomorphic on an open neighborhood $U$ of $\{0\} \cup \Sigma_{\pi / 2 - \delta}$ and
every complex derivative $f^{(k)}$ ($k \in \mathbb{N}$) satisfies a quadratic decay bound
$\|f^{(k)}(w)\| \le C_k / (1 + \|w\|)^2$ on $\Sigma_{\pi / 2 - \delta}$. -/
def IsSectorRapidDecay (δ : ℝ) (f : ℂ → ℂ) : Prop :=
  (∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ Complex.openSector (Real.pi / 2 - δ) ⊆ U ∧
    DifferentiableOn ℂ f U) ∧
  ∀ k : ℕ, ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.pi / 2 - δ),
    ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2

/-- Characterization of `Asymptotics.IsSectorRapidDecay δ f`. -/
@[simp, grind =]
lemma isSectorRapidDecay_iff {δ : ℝ} {f : ℂ → ℂ} :
    IsSectorRapidDecay δ f ↔
      (∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
        Complex.openSector (Real.pi / 2 - δ) ⊆ U ∧ DifferentiableOn ℂ f U) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.pi / 2 - δ),
        ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2 := Iff.rfl

/-- Narrowing the sector (increasing $\delta$) preserves `IsSectorRapidDecay`. -/
theorem IsSectorRapidDecay.mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {f : ℂ → ℂ}
    (hf : IsSectorRapidDecay δ₁ f) : IsSectorRapidDecay δ₂ f :=
  have hsub := Complex.openSector_mono (by linarith : Real.pi / 2 - δ₂ ≤ Real.pi / 2 - δ₁)
  ⟨let ⟨U, hUo, h0U, hSU, hfU⟩ := hf.1; ⟨U, hUo, h0U, hsub.trans hSU, hfU⟩,
    fun k ↦ let ⟨C, hC⟩ := hf.2 k; ⟨C, fun w hw ↦ hC w (hsub hw)⟩⟩

/-- Extract the $k$-th derivative decay bound from `IsSectorRapidDecay`. -/
theorem IsSectorRapidDecay.deriv_bound {δ : ℝ} {f : ℂ → ℂ} (hf : IsSectorRapidDecay δ f)
    (k : ℕ) :
    ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.pi / 2 - δ),
      ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2 := hf.2 k

/-- The zero function has sectorial rapid decay for every $\delta \in \mathbb{R}$. -/
theorem IsSectorRapidDecay.zero (δ : ℝ) : IsSectorRapidDecay δ (0 : ℂ → ℂ) := by
  refine ⟨⟨univ, isOpen_univ, mem_univ _, subset_univ _, differentiableOn_const 0⟩,
    fun k ↦ ⟨0, fun w _ ↦ ?_⟩⟩
  change ‖iteratedDeriv k (fun _ : ℂ ↦ (0 : ℂ)) w‖ ≤ _
  simp

/-- Pointwise sum of two functions with sectorial rapid decay has sectorial rapid decay. -/
theorem IsSectorRapidDecay.add {δ : ℝ} {f g : ℂ → ℂ}
    (hf : IsSectorRapidDecay δ f) (hg : IsSectorRapidDecay δ g) :
    IsSectorRapidDecay δ (f + g) := by
  obtain ⟨U₁, hU₁, h0₁, hS₁, hfU₁⟩ := hf.1
  obtain ⟨U₂, hU₂, h0₂, hS₂, hgU₂⟩ := hg.1
  have hU := hU₁.inter hU₂
  have hSU := subset_inter hS₁ hS₂
  have hfU : DifferentiableOn ℂ f (U₁ ∩ U₂) := hfU₁.mono inter_subset_left
  have hgU : DifferentiableOn ℂ g (U₁ ∩ U₂) := hgU₂.mono inter_subset_right
  refine ⟨⟨U₁ ∩ U₂, hU, ⟨h0₁, h0₂⟩, hSU, hfU.add hgU⟩, fun k ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hf.2 k; obtain ⟨C₂, hC₂⟩ := hg.2 k
  refine ⟨C₁ + C₂, fun w hw ↦ ?_⟩
  rw [iteratedDeriv_add ((hfU.contDiffOn hU).contDiffAt (hU.mem_nhds (hSU hw)))
    ((hgU.contDiffOn hU).contDiffAt (hU.mem_nhds (hSU hw))), add_div]
  exact (norm_add_le _ _).trans (add_le_add (hC₁ w hw) (hC₂ w hw))

/-- Constant scalar multiple of a function with sectorial rapid decay has sectorial rapid decay. -/
theorem IsSectorRapidDecay.const_mul {δ : ℝ} {f : ℂ → ℂ} (c : ℂ)
    (hf : IsSectorRapidDecay δ f) : IsSectorRapidDecay δ (fun z ↦ c * f z) := by
  obtain ⟨U, hU, h0, hS, hfU⟩ := hf.1
  refine ⟨⟨U, hU, h0, hS, (differentiableOn_const c).mul hfU⟩, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨‖c‖ * C, fun w hw ↦ ?_⟩
  change ‖iteratedDeriv k (c • f) w‖ ≤ _
  rw [iteratedDeriv_const_smul ((hfU.contDiffOn hU).contDiffAt (hU.mem_nhds (hS hw))),
    norm_smul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC w hw) (norm_nonneg c)

/-- Pointwise negation preserves sectorial rapid decay. -/
theorem IsSectorRapidDecay.neg {δ : ℝ} {f : ℂ → ℂ} (hf : IsSectorRapidDecay δ f) :
    IsSectorRapidDecay δ (-f) := by
  simpa [Pi.neg_def] using hf.const_mul (-1 : ℂ)

/-- Pointwise difference preserves sectorial rapid decay. -/
theorem IsSectorRapidDecay.sub {δ : ℝ} {f g : ℂ → ℂ}
    (hf : IsSectorRapidDecay δ f) (hg : IsSectorRapidDecay δ g) :
    IsSectorRapidDecay δ (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private lemma one_add_sq_mul_exp_neg_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (1 + t) ^ 2 * Real.exp (-(c * t)) ≤ 2 * (1 + 2 / c ^ 2) := by
  have h1 : Real.exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : (c * t) ^ 2 / 2 ≤ Real.exp (c * t) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (c * t) (mul_nonneg hc.le ht) 2
  have ht2 : t ^ 2 * Real.exp (-(c * t)) ≤ 2 / c ^ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hc)]
    nlinarith [h2]
  calc (1 + t) ^ 2 * Real.exp (-(c * t)) ≤ 2 * (1 + t ^ 2) * Real.exp (-(c * t)) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (t - 1)]) (Real.exp_pos _).le
    _ = 2 * (Real.exp (-(c * t)) + t ^ 2 * Real.exp (-(c * t))) := by ring
    _ ≤ 2 * (1 + 2 / c ^ 2) := by linarith

/-- **Uniform-neighborhood Cauchy derivative estimate**: if $0 < \delta < \pi / 2$, $r_0 > 0$,
$V \subseteq \mathbb{C}$ is open and contains every closed ball $\overline{B}(u, r_0)$ centered at
$u \in \overline{\Sigma}_{\pi / 2 - \delta}$, $f$ is holomorphic on $V$, and
$\|f(w)\| \le M e^{-c\,\mathrm{Re}\, w}$ for all $w \in V$ with $\mathrm{Re}\, w \ge 0$
(for some $c > 0$), then $f$ satisfies `IsSectorRapidDecay δ f`. -/
theorem isSectorRapidDecay_of_closedBall_exp_re_bound {δ r₀ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (hr₀ : 0 < r₀) {V : Set ℂ} (hV : IsOpen V)
    (hsub : ∀ u ∈ Complex.closedSector (Real.pi / 2 - δ), closedBall u r₀ ⊆ V)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (hexp : ∃ M c : ℝ, 0 < c ∧
      ∀ w ∈ V, 0 ≤ w.re → ‖f w‖ ≤ M * Real.exp (-c * w.re)) :
    IsSectorRapidDecay δ f := by
  obtain ⟨M, c, hc, hM⟩ := hexp
  set M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ w ∈ V, 0 ≤ w.re → ‖f w‖ ≤ M' * Real.exp (-c * w.re) := fun w hw hre ↦
    (hM w hw hre).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.exp_pos _).le)
  have hcb0 : closedBall (0 : ℂ) r₀ ⊆ V := hsub 0 (Complex.zero_mem_closedSector _)
  refine ⟨⟨V, hV, hcb0 (mem_closedBall_self hr₀.le), fun u hu ↦
    hsub u (Complex.openSector_subset_closedSector _ hu) (mem_closedBall_self hr₀.le), hf⟩,
    fun k ↦ ?_⟩
  obtain ⟨B₀, hB₀⟩ := ((isCompact_closedBall (0 : ℂ) r₀).image_of_continuousOn
    (hf.continuousOn.mono hcb0).norm).bddAbove
  set B₁ : ℝ := max B₀ 0
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  set r₁ : ℝ := min (r₀ / 2) (Real.sin δ * r₀ / 4)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  set c' : ℝ := c * Real.sin δ / 2
  have hc' : 0 < c' := by positivity
  set C₁ : ℝ := (k.factorial : ℝ) * B₁ / (r₀ / 2) ^ k * (1 + r₀ / 2) ^ 2
  set C₂ : ℝ := ((k.factorial : ℝ) * M' / r₁ ^ k) * (2 * (1 + 2 / c' ^ 2))
  refine ⟨max C₁ C₂, fun u hu ↦ ?_⟩
  by_cases hnorm : ‖u‖ ≤ r₀ / 2
  · have hball : closedBall u (r₀ / 2) ⊆ closedBall (0 : ℂ) r₀ := fun w hw ↦ by
      rw [mem_closedBall, dist_zero_right]
      have htri : ‖w‖ ≤ ‖w - u‖ + ‖u‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - u) u
      linarith [show ‖w - u‖ ≤ r₀ / 2 by simpa [mem_closedBall, dist_eq_norm] using hw]
    have hdiff := (hf.mono (closure_ball_subset_closedBall.trans (hball.trans hcb0))).diffContOnCl
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (by positivity : 0 < r₀ / 2) (C := B₁) hdiff fun w hw ↦
      (hB₀ ⟨w, hball (sphere_subset_closedBall hw), rfl⟩).trans (le_max_left B₀ 0)
    have hC1_nn : 0 ≤ (k.factorial : ℝ) * B₁ / (r₀ / 2) ^ k :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (by positivity)
    calc ‖iteratedDeriv k f u‖ ≤ (k.factorial : ℝ) * B₁ / (r₀ / 2) ^ k := hcauchy
      _ ≤ C₁ / (1 + ‖u‖) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos (by positivity))]
          exact mul_le_mul_of_nonneg_left (by gcongr) hC1_nn
      _ ≤ max C₁ C₂ / (1 + ‖u‖) ^ 2 :=
          div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · push Not at hnorm
    have hball : closedBall u r₁ ⊆ V :=
      (closedBall_subset_closedBall ((min_le_left _ _).trans (by linarith))).trans
        (hsub u (Complex.openSector_subset_closedSector _ hu))
    have hdiff := (hf.mono (closure_ball_subset_closedBall.trans hball)).diffContOnCl
    have hre_u := Complex.sin_mul_norm_le_re_of_mem_openSector hδ0.le hδ hu
    have hsphere : ∀ w ∈ sphere u r₁, ‖f w‖ ≤ M' * Real.exp (-(c' * ‖u‖)) :=
      fun w hw ↦ by
        have hw_cb := sphere_subset_closedBall hw
        have hwu : ‖w - u‖ ≤ r₁ := by simpa [mem_closedBall, dist_eq_norm] using hw_cb
        have hre_diff : u.re - w.re ≤ r₁ := (show u.re - w.re = -(w - u).re by simp) ▸
          ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hwu))
        have hr1_le : r₁ ≤ Real.sin δ * r₀ / 4 := min_le_right _ _
        have hre_w : Real.sin δ / 2 * ‖u‖ ≤ w.re := by nlinarith
        refine (hM' w (hball hw_cb) (by nlinarith [norm_nonneg u])).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [c']; nlinarith)) hM'0)
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr₁ hdiff hsphere
    have hdecay := one_add_sq_mul_exp_neg_le hc' (norm_nonneg u)
    have hfac_nn : 0 ≤ (k.factorial : ℝ) * M' / r₁ ^ k := by positivity
    calc ‖iteratedDeriv k f u‖
        ≤ (k.factorial : ℝ) * (M' * Real.exp (-(c' * ‖u‖))) / r₁ ^ k := hcauchy
      _ ≤ C₂ / (1 + ‖u‖) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos (by positivity))]
          calc ((k.factorial : ℝ) * (M' * Real.exp (-(c' * ‖u‖))) / r₁ ^ k) *
                (1 + ‖u‖) ^ 2
              = ((k.factorial : ℝ) * M' / r₁ ^ k) *
                  ((1 + ‖u‖) ^ 2 * Real.exp (-(c' * ‖u‖))) := by ring
            _ ≤ C₂ := mul_le_mul_of_nonneg_left hdecay hfac_nn
      _ ≤ max C₁ C₂ / (1 + ‖u‖) ^ 2 :=
          div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- **Wider-sector Cauchy derivative estimate**: if $0 < \delta' < \delta < \pi / 2$, $r_0 > 0$,
$V \subseteq \mathbb{C}$ satisfies $B(0, r_0) \cup \Sigma_{\pi / 2 - \delta'} \subseteq V$,
$f$ is holomorphic on $V$, and $\|f(w)\| \le M e^{-c\,\mathrm{Re}\, w}$ on
$\Sigma_{\pi / 2 - \delta'}$ for some $c > 0$, then $f$ satisfies `IsSectorRapidDecay δ f`. -/
theorem isSectorRapidDecay_of_openSector_exp_re_bound {δ' δ r₀ : ℝ}
    (hδ'0 : 0 < δ') (hδ'δ : δ' < δ) (hδ : δ < Real.pi / 2) (hr₀ : 0 < r₀)
    {V : Set ℂ} (hsub : ball (0 : ℂ) r₀ ∪ Complex.openSector (Real.pi / 2 - δ') ⊆ V)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (hexp : ∃ M c : ℝ, 0 < c ∧
      ∀ w ∈ Complex.openSector (Real.pi / 2 - δ'), ‖f w‖ ≤ M * Real.exp (-c * w.re)) :
    IsSectorRapidDecay δ f := by
  have hδ0 : 0 < δ := hδ'0.trans hδ'δ
  have hδ' : δ' < Real.pi / 2 := hδ'δ.trans hδ
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hcot_lt : Real.cot δ < Real.cot δ' := by
    have htan_eq : ∀ x, Real.cot x = Real.tan (Real.pi / 2 - x) := fun x ↦ by
      rw [Real.cot_eq_cos_div_sin, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    rw [htan_eq, htan_eq]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have hcot'_pos : 0 < Real.cot δ' := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ'⟩)
      (Real.sin_pos_of_pos_of_lt_pi hδ'0 (by linarith [Real.pi_pos]))
  let a₁ : ℝ := Real.sin δ * (r₀ / 2) / 2
  let a₂ : ℝ :=
    (Real.cot δ' - Real.cot δ) * (Real.sin δ * (r₀ / 4)) / (2 * (Real.cot δ' + 1))
  let r₁ : ℝ := min (r₀ / 4) (min a₁ a₂)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (lt_min (by dsimp [a₁]; positivity)
    (div_pos (mul_pos (sub_pos.mpr hcot_lt) (by positivity)) (by positivity)))
  obtain ⟨M, c, hc, hM⟩ := hexp
  have hcb0 : closedBall (0 : ℂ) (r₀ / 2) ⊆ ball (0 : ℂ) r₀ :=
    closedBall_subset_ball (by linarith)
  obtain ⟨B₀, hB₀⟩ := ((isCompact_closedBall (0 : ℂ) (r₀ / 2)).image_of_continuousOn
    (hf.continuousOn.mono (hcb0.trans (subset_union_left.trans hsub))).norm).bddAbove
  have hsub2 : ball (0 : ℂ) (r₀ / 2) ∪ Complex.openSector (Real.pi / 2 - δ') ⊆ V :=
    (union_subset_union_left _ (ball_subset_ball (show r₀ / 2 ≤ r₀ by linarith))).trans hsub
  refine isSectorRapidDecay_of_closedBall_exp_re_bound hδ0 hδ
    (lt_min (by positivity) (by positivity) : 0 < min (r₁ / 2) (r₀ / 8))
    (isOpen_ball.union (Complex.isOpen_openSector _)) (fun u hu w hw ↦ ?_) (hf.mono hsub2) ?_
  · have hwu : ‖w - u‖ ≤ min (r₁ / 2) (r₀ / 8) := by
      simpa [mem_closedBall, dist_eq_norm] using hw
    by_cases hnorm : ‖u‖ < r₀ / 4
    · left; rw [mem_ball, dist_zero_right]
      have hwu' : ‖w - u‖ ≤ r₀ / 8 := hwu.trans (min_le_right _ _)
      have htri : ‖w‖ ≤ ‖w - u‖ + ‖u‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - u) u
      linarith
    · push Not at hnorm
      have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
      have hre_u_lb : Real.sin δ * (r₀ / 4) ≤ u.re :=
        (mul_le_mul_of_nonneg_left hnorm hsin.le).trans
          (Complex.sin_mul_norm_le_re_of_mem_closedSector hδ0.le hδ hu)
      have hre_u_pos : 0 < u.re := lt_of_lt_of_le (by positivity) hre_u_lb
      have him_u : |u.im| ≤ Real.cot δ * u.re := by
        have harg_le := (Complex.mem_closedSector_iff.mp hu).resolve_left hu_ne
        have htan_le : Real.tan |u.arg| ≤ Real.cot δ := by
          rw [Real.cot_eq_cos_div_sin, ← inv_div, ← Real.tan_eq_sin_div_cos,
            ← Real.tan_pi_div_two_sub]
          exact Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith [abs_nonneg u.arg, Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos], by linarith⟩ harg_le
        have htan_eq : Real.tan |u.arg| = |u.im| / u.re := by
          rw [Real.tan_eq_sin_div_cos,
            ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi u), Real.cos_abs,
            ← Complex.norm_mul_sin_arg u, ← Complex.norm_mul_cos_arg u, abs_mul,
            abs_of_nonneg (norm_nonneg u), mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hu_ne)]
        rwa [htan_eq, div_le_iff₀ hre_u_pos] at htan_le
      have hre_diff : u.re - w.re ≤ r₁ / 2 := (show u.re - w.re = -(w - u).re by simp) ▸
        ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hwu.trans (min_le_left _ _))))
      have him_diff : |w.im| - |u.im| ≤ r₁ / 2 := (abs_sub_abs_le_abs_sub w.im u.im).trans
        ((show |w.im - u.im| = |(w - u).im| by simp) ▸
          ((Complex.abs_im_le_norm _).trans (hwu.trans (min_le_left _ _))))
      have hr1_re : r₁ / 2 ≤ Real.sin δ * (r₀ / 4) / 2 := by
        have hle : r₁ ≤ a₁ := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [a₁] at hle; linarith
      have hr1_im : r₁ / 2 ≤ a₂ := by
        have hle : r₁ ≤ a₂ := (min_le_right _ _).trans (min_le_right _ _); linarith
      have h1 : (Real.cot δ' + 1) * (r₁ / 2) ≤
          (Real.cot δ' - Real.cot δ) * (Real.sin δ * (r₀ / 4)) / 2 := by
        have := mul_le_mul_of_nonneg_left hr1_im (by linarith : 0 ≤ Real.cot δ' + 1)
        have hden : (Real.cot δ' + 1 : ℝ) ≠ 0 := by linarith
        dsimp [a₂] at this; convert this using 1; field_simp [hden]
      have h2 : (Real.cot δ' - Real.cot δ) * (Real.sin δ * (r₀ / 4)) ≤
          (Real.cot δ' - Real.cot δ) * u.re :=
        mul_le_mul_of_nonneg_left hre_u_lb (sub_nonneg.mpr hcot_lt.le)
      have hpos : 0 < (Real.cot δ' - Real.cot δ) * (Real.sin δ * (r₀ / 4)) :=
        mul_pos (sub_pos.mpr hcot_lt) (by positivity)
      right
      exact (Complex.mem_openSector_pi_div_two_sub_iff hδ'0 hδ').mpr
        ⟨by linarith, by nlinarith⟩
  · refine ⟨max M (max B₀ 0 * Real.exp (c * (r₀ / 2))), c, hc, fun w hw _ ↦ ?_⟩
    rcases hw with hwb | hws
    · have hre_le : w.re ≤ r₀ / 2 :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm w).trans (mem_ball_zero_iff.mp hwb).le)
      have hfw : ‖f w‖ ≤ max B₀ 0 :=
        (hB₀ ⟨w, ball_subset_closedBall hwb, rfl⟩).trans (le_max_left _ _)
      calc ‖f w‖ ≤ max B₀ 0 := hfw
        _ = (max B₀ 0 * Real.exp (c * (r₀ / 2))) * Real.exp (-(c * (r₀ / 2))) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (max B₀ 0 * Real.exp (c * (r₀ / 2))) * Real.exp (-c * w.re) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        _ ≤ max M (max B₀ 0 * Real.exp (c * (r₀ / 2))) * Real.exp (-c * w.re) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · exact (hM w hws).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end SectorRapidDecay

end Asymptotics

