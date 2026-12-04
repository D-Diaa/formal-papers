module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polar Derivatives and Polar-Rectangle Green's Second Identity

Radial and angular derivative bounds for $\|f(r e^{i\theta})\|^2$ and the exact polar-rectangle
Green's second identity for $\|f\|^2$ against $\log(c / r)$ on $\mathbb{D}$, proved under
standard Lean axioms.

## Main declarations

- **Polar derivatives**: `Complex.deriv_norm_sq_radial_eq`, `Complex.deriv_norm_sq_angular_eq`,
  `Complex.abs_deriv_norm_sq_radial_le`, `Complex.abs_deriv_norm_sq_angular_le`,
  `Complex.intervalIntegrable_deriv_radial`, `Complex.intervalIntegrable_deriv_angular`
- **Polar Green's identity**: `Complex.green_second_identity_garnettPolarBox_log_div`,
  `Complex.green_second_identity_garnettPolarBox`
-/

public section

namespace Complex

open MeasureTheory Metric Real Set Filter Topology

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma pcirc_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    pcirc r θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pcirc hr0]; exact hr1

private lemma intervalIntegrable_norm_f_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntervalIntegrable (fun θ ↦ ‖f (pcirc r θ)‖ ^ 2) volume a b :=
  ((continuous_norm.comp_continuousOn (hf.continuousOn.comp
    (by fun_prop : Continuous fun θ : ℝ ↦ pcirc r θ).continuousOn fun θ _ ↦
      pcirc_mem_ball hr0 hr1 θ)).pow 2).intervalIntegrable

private lemma hasDerivAt_pcirc_radial (r θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ pcirc s θ) (Complex.exp ((θ : ℂ) * Complex.I)) r := by
  simpa [pcirc] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
    (Complex.exp ((θ : ℂ) * Complex.I))

private lemma hasDerivAt_pcirc_angular (r θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ pcirc r φ) (Complex.I * pcirc r θ) θ := by
  simpa [pcirc, mul_comm, mul_left_comm, mul_assoc] using
    ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp.const_mul (r : ℂ)

private lemma hasDerivAt_re_conj_mul {g h : ℝ → ℂ} {g' h' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun t : ℝ ↦ (star (g t) * h t).re) ((star g' * h x + star (g x) * h').re) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hg).mul hh)

private lemma norm_sq_eq_re_conj_mul (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma hasDerivAt_norm_sq_of_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ ‖g t‖ ^ 2) (2 * (star (g x) * g').re) x := by
  simp_rw [norm_sq_eq_re_conj_mul]; refine (hasDerivAt_re_conj_mul hg hg).congr_deriv ?_
  have : (star g' * g x).re = (star (g x) * g').re := by
    rw [← Complex.conj_re (star g' * g x), map_mul, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [Complex.add_re, this]; ring

private lemma hasDerivAt_f_comp_pcirc_radial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (pcirc s θ))
      (Complex.exp ((θ : ℂ) * Complex.I) * deriv f (pcirc r θ)) r :=
  (((hf.differentiableAt (isOpen_ball.mem_nhds
    (pcirc_mem_ball hr0 hr1 θ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r
    (hasDerivAt_pcirc_radial r θ)).congr_deriv (by simp [mul_comm])

private lemma hasDerivAt_f_comp_pcirc_angular {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ f (pcirc r φ))
      (Complex.I * pcirc r θ * deriv f (pcirc r θ)) θ :=
  (((hf.differentiableAt (isOpen_ball.mem_nhds
    (pcirc_mem_ball hr0 hr1 θ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ
    (hasDerivAt_pcirc_angular r θ)).congr_deriv (by simp [mul_comm])

lemma deriv_norm_sq_radial_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    deriv (fun s : ℝ ↦ ‖f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) r =
      2 * (star (f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        (Complex.exp ((θ : ℂ) * Complex.I) *
          deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re :=
  (hasDerivAt_norm_sq_of_hasDerivAt (hasDerivAt_f_comp_pcirc_radial hf hr0 hr1 θ)).deriv

lemma deriv_norm_sq_angular_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    deriv (fun φ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) θ =
      2 * (star (f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re :=
  (hasDerivAt_norm_sq_of_hasDerivAt (hasDerivAt_f_comp_pcirc_angular hf hr0 hr1 θ)).deriv

lemma abs_deriv_norm_sq_radial_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    |deriv (fun s : ℝ ↦ ‖f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) r| ≤
      2 * ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  rw [deriv_norm_sq_radial_eq hf hr0 hr1 θ, abs_mul, abs_of_pos zero_lt_two]
  have hre := Complex.abs_re_le_norm
    (star (f (pcirc r θ)) * (Complex.exp ((θ : ℂ) * Complex.I) * deriv f (pcirc r θ)))
  rw [norm_mul, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, one_mul] at hre
  nlinarith [hb _ (pcirc_mem_ball hr0 hr1 θ), norm_nonneg (deriv f (pcirc r θ))]

lemma abs_deriv_norm_sq_angular_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    |deriv (fun φ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) θ| ≤
      2 * r * ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  rw [deriv_norm_sq_angular_eq hf hr0 hr1 θ, abs_mul, abs_of_pos zero_lt_two]
  have hre := Complex.abs_re_le_norm
    (star (f (pcirc r θ)) * (Complex.I * pcirc r θ * deriv f (pcirc r θ)))
  rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_I, one_mul, norm_pcirc hr0] at hre
  nlinarith [hb _ (pcirc_mem_ball hr0 hr1 θ),
    mul_nonneg hr0 (norm_nonneg (deriv f (pcirc r θ)))]

private lemma hasDerivAt_radial_flux {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {c r : ℝ} (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Real.log (c / s) * s * (2 * (star (f (pcirc s θ)) *
          (Complex.exp ((θ : ℂ) * Complex.I) * deriv f (pcirc s θ))).re) + ‖f (pcirc s θ)‖ ^ 2)
      (Real.log (c / r) * (2 * r * ‖deriv f (pcirc r θ)‖ ^ 2 +
        2 * (star (f (pcirc r θ)) * Complex.exp ((θ : ℂ) * Complex.I) *
          (deriv f (pcirc r θ) + pcirc r θ * deriv (deriv f) (pcirc r θ))).re)) r := by
  set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I); set z : ℂ := pcirc r θ
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (c / s)) (-r⁻¹) r :=
    (((hasDerivAt_const r c).div (hasDerivAt_id' r) hr0.ne').log
      (div_pos hc hr0).ne').congr_deriv
      (by simp only [Pi.div_apply]; field_simp [hc.ne', hr0.ne']; ring)
  have hfr := hasDerivAt_f_comp_pcirc_radial hf hr0.le hr1 θ
  have hrp : HasDerivAt (fun s : ℝ ↦ pcirc s θ * deriv f (pcirc s θ))
      (eθ * (deriv f z + z * deriv (deriv f) z)) r := ((hasDerivAt_pcirc_radial r θ).mul
    (hasDerivAt_f_comp_pcirc_radial (hf.deriv isOpen_ball) hr0.le hr1 θ)).congr_deriv (by ring)
  rw [show (fun s : ℝ ↦ Real.log (c / s) * s * (2 * (star (f (pcirc s θ)) *
      (eθ * deriv f (pcirc s θ))).re) + ‖f (pcirc s θ)‖ ^ 2) =
      fun s : ℝ ↦ Real.log (c / s) * (2 * (star (f (pcirc s θ)) *
        (pcirc s θ * deriv f (pcirc s θ))).re) + ‖f (pcirc s θ)‖ ^ 2 from funext fun s ↦ by
    rw [show star (f (pcirc s θ)) * (pcirc s θ * deriv f (pcirc s θ)) =
      (s : ℂ) * (star (f (pcirc s θ)) * (eθ * deriv f (pcirc s θ))) by dsimp [pcirc, eθ]; ring,
      Complex.re_ofReal_mul]; ring]
  refine ((hlog.mul ((hasDerivAt_re_conj_mul hfr hrp).const_mul 2)).add
    (hasDerivAt_norm_sq_of_hasDerivAt hfr)).congr_deriv ?_
  have hre1 : (star (f z) * (z * deriv f z)).re = r * (star (f z) * (eθ * deriv f z)).re := by
    rw [show star (f z) * (z * deriv f z) = (r : ℂ) * (star (f z) * (eθ * deriv f z)) by
      dsimp [z, pcirc, eθ]; ring, Complex.re_ofReal_mul]
  have hre2 : (star (eθ * deriv f z) * (z * deriv f z)).re = r * ‖deriv f z‖ ^ 2 := by
    have heθ : star eθ * eθ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]; simp
    rw [show star (eθ * deriv f z) * (z * deriv f z) =
        (r : ℂ) * ((star eθ * eθ) * (star (deriv f z) * deriv f z)) by
      simp only [star_mul', z, pcirc, eθ]; ring, heθ, one_mul, Complex.re_ofReal_mul,
      ← norm_sq_eq_re_conj_mul]
  have hre3 : (star (f z) * (eθ * (deriv f z + z * deriv (deriv f) z))).re =
      (star (f z) * eθ * (deriv f z + z * deriv (deriv f) z)).re := by congr 1; ring
  change (-r⁻¹ * (2 * (star (f z) * (z * deriv f z)).re) + Real.log (c / r) *
    (2 * (star (eθ * deriv f z) * (z * deriv f z) +
      star (f z) * (eθ * (deriv f z + z * deriv (deriv f) z))).re)) +
    2 * (star (f z) * (eθ * deriv f z)).re = _
  rw [hre1, Complex.add_re, hre2, hre3]; field_simp [hr0.ne']; ring

private lemma hasDerivAt_angular_flux {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {c r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt
      (fun φ : ℝ ↦ (Real.log (c / r) / r) * (2 * (star (f (pcirc r φ)) *
        (Complex.I * pcirc r φ * deriv f (pcirc r φ))).re))
      (Real.log (c / r) * (2 * r * ‖deriv f (pcirc r θ)‖ ^ 2 -
        2 * (star (f (pcirc r θ)) * Complex.exp ((θ : ℂ) * Complex.I) *
          (deriv f (pcirc r θ) + pcirc r θ * deriv (deriv f) (pcirc r θ))).re)) θ := by
  set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I); set z : ℂ := pcirc r θ
  have hfθ := hasDerivAt_f_comp_pcirc_angular hf hr0.le hr1 θ
  have hprod : HasDerivAt (fun φ : ℝ ↦ Complex.I * pcirc r φ * deriv f (pcirc r φ))
      (-(z * (deriv f z + z * deriv (deriv f) z))) θ :=
    (((hasDerivAt_pcirc_angular r θ).const_mul Complex.I).mul
      (hasDerivAt_f_comp_pcirc_angular (hf.deriv isOpen_ball) hr0.le hr1 θ)).congr_deriv <| by
        calc _ = (Complex.I * Complex.I) * z * deriv f z +
              (Complex.I * Complex.I) * z * z * deriv (deriv f) z := by ring
          _ = _ := by rw [Complex.I_mul_I]; ring
  refine (((hasDerivAt_re_conj_mul hfθ hprod).const_mul 2).const_mul
    (Real.log (c / r) / r)).congr_deriv ?_
  have hre1 : (star (Complex.I * z * deriv f z) * (Complex.I * z * deriv f z)).re =
      r ^ 2 * ‖deriv f z‖ ^ 2 := by
    rw [← norm_sq_eq_re_conj_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      norm_pcirc hr0.le, mul_pow]
  have hre2 : (star (f z) * -(z * (deriv f z + z * deriv (deriv f) z))).re =
      -(r * (star (f z) * eθ * (deriv f z + z * deriv (deriv f) z)).re) := by
    rw [show star (f z) * -(z * (deriv f z + z * deriv (deriv f) z)) =
        -((r : ℂ) * (star (f z) * eθ * (deriv f z + z * deriv (deriv f) z))) by
      dsimp [z, pcirc, eθ]; ring, Complex.neg_re, Complex.re_ofReal_mul]
  rw [Complex.add_re, hre1, hre2]; field_simp [hr0.ne']; ring

private lemma integrable_prod_Ioc_of_continuousOn {G : ℝ → ℝ → ℝ} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂)) :
    Integrable (Function.uncurry G)
      ((volume.restrict (Ioc r₁ r₂)).prod (volume.restrict (Ioc θ₁ θ₂))) := by
  rw [Measure.prod_restrict]
  exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma intervalIntegrable_deriv_radial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {c r θ₁ θ₂ : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hθ₁₂ : θ₁ ≤ θ₂) :
    IntervalIntegrable (fun θ ↦ Real.log (c / r) * r *
      deriv (fun s : ℝ ↦ ‖f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) r)
      volume θ₁ θ₂ := by
  rw [show (fun θ ↦ Real.log (c / r) * r * deriv (fun s : ℝ ↦ ‖f (pcirc s θ)‖ ^ 2) r) =
      fun θ ↦ Real.log (c / r) * r * (2 * (star (f (pcirc r θ)) *
        (Complex.exp ((θ : ℂ) * Complex.I) * deriv f (pcirc r θ))).re) from
    funext fun θ ↦ by rw [deriv_norm_sq_radial_eq hf hr0.le hr1 θ]]
  exact (continuous_const.mul <| continuous_const.mul <| Complex.continuous_re.comp <|
    (Complex.conjCLE.continuous.comp (hf.continuousOn.comp_continuous (by fun_prop)
      (pcirc_mem_ball hr0.le hr1))).mul ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((θ : ℂ) * Complex.I)).mul
          ((hf.deriv isOpen_ball).continuousOn.comp_continuous
            (by fun_prop) (pcirc_mem_ball hr0.le hr1)))).continuousOn.intervalIntegrable_of_Icc
    hθ₁₂

lemma intervalIntegrable_deriv_angular {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {c r₁ r₂ θ : ℝ} (hc : 0 < c)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    IntervalIntegrable (fun r ↦ (Real.log (c / r) / r) *
      deriv (fun φ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) θ)
      volume r₁ r₂ := by
  have hmap : MapsTo (fun r : ℝ ↦ pcirc r θ) (Icc r₁ r₂) (ball (0 : ℂ) 1) := fun r hr ↦
    pcirc_mem_ball (hr₁.le.trans hr.1) (hr.2.trans_lt hr₂) θ
  have hp : ContinuousOn (fun r : ℝ ↦ pcirc r θ) (Icc r₁ r₂) :=
    (by fun_prop : Continuous fun r : ℝ ↦ pcirc r θ).continuousOn
  have hlog : ContinuousOn (fun r : ℝ ↦ Real.log (c / r) / r) (Icc r₁ r₂) :=
    (ContinuousOn.log (continuousOn_const.div continuousOn_id
      fun _ (hr : _ ∈ Icc r₁ r₂) ↦ (hr₁.trans_le hr.1).ne')
      fun _ (hr : _ ∈ Icc r₁ r₂) ↦ (div_pos hc (hr₁.trans_le hr.1)).ne').div
      continuousOn_id fun _ (hr : _ ∈ Icc r₁ r₂) ↦ (hr₁.trans_le hr.1).ne'
  have hint : IntervalIntegrable (fun r ↦ (Real.log (c / r) / r) *
      (2 * (star (f (pcirc r θ)) * (Complex.I * pcirc r θ * deriv f (pcirc r θ))).re))
      volume r₁ r₂ :=
    (hlog.mul <| continuousOn_const.mul <| Complex.continuous_re.comp_continuousOn <|
      (Complex.conjCLE.continuous.comp_continuousOn (hf.continuousOn.comp hp hmap)).mul
        ((continuousOn_const.mul hp).mul
          ((hf.deriv isOpen_ball).continuousOn.comp hp hmap))).intervalIntegrable_of_Icc hr₁₂
  refine hint.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ ?_)
  have hr' := uIcc_of_le hr₁₂ ▸ uIoc_subset_uIcc hr
  dsimp only
  rw [deriv_norm_sq_angular_eq hf (hr₁.le.trans hr'.1) (hr'.2.trans_lt hr₂) θ]

/-- **Generalized polar-rectangle Green's second identity**: for any holomorphic function
$f$ on $\mathbb{D}$, $c > 0$, $0 < r_1 \le r_2 < 1$, and $\theta_1 \le \theta_2$, integrating
$\log(c / r) \Delta(\|f\|^2) = 4 \log(c / r) \|f'\|^2$ over the polar rectangle
$[r_1, r_2] \times [\theta_1, \theta_2]$ yields the exact boundary formula. -/
theorem green_second_identity_garnettPolarBox_log_div {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {c r₁ r₂ θ₁ θ₂ : ℝ} (hc : 0 < c)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) (hθ₁₂ : θ₁ ≤ θ₂) :
    4 * ∫ r in r₁..r₂, ∫ θ in θ₁..θ₂,
        Real.log (c / r) * ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * r =
      (∫ θ in θ₁..θ₂, ‖f ((r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) -
      (∫ θ in θ₁..θ₂, ‖f ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) +
      (∫ θ in θ₁..θ₂, Real.log (c / r₂) * r₂ *
        deriv (fun s : ℝ ↦ ‖f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) r₂) -
      (∫ θ in θ₁..θ₂, Real.log (c / r₁) * r₁ *
        deriv (fun s : ℝ ↦ ‖f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) r₁) +
      (∫ r in r₁..r₂, (Real.log (c / r) / r) *
        deriv (fun φ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) θ₂) -
      (∫ r in r₁..r₂, (Real.log (c / r) / r) *
        deriv (fun φ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) θ₁) := by
  have hf1 := hf.deriv isOpen_ball; have hf2 := hf1.deriv isOpen_ball
  set box : Set (ℝ × ℝ) := Icc r₁ r₂ ×ˢ Icc θ₁ θ₂
  have hp_map : MapsTo (fun p : ℝ × ℝ ↦ pcirc p.1 p.2) box (ball (0 : ℂ) 1) := fun p hp ↦
    pcirc_mem_ball (hr₁.le.trans hp.1.1) (hp.1.2.trans_lt hr₂) p.2
  have hp_c : Continuous (fun p : ℝ × ℝ ↦ pcirc p.1 p.2) := by fun_prop
  have hlog_c : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (c / p.1)) box :=
    ContinuousOn.log
      (continuousOn_const.div continuousOn_fst fun p hp ↦ (hr₁.trans_le hp.1.1).ne')
      fun p hp ↦ (div_pos hc (hr₁.trans_le hp.1.1)).ne'
  let cross : ℝ → ℝ → ℝ := fun r θ ↦ (star (f (pcirc r θ)) * Complex.exp ((θ : ℂ) * Complex.I) *
    (deriv f (pcirc r θ) + pcirc r θ * deriv (deriv f) (pcirc r θ))).re
  let A : ℝ → ℝ → ℝ := fun r θ ↦
    Real.log (c / r) * (2 * r * ‖deriv f (pcirc r θ)‖ ^ 2 + 2 * cross r θ)
  let B : ℝ → ℝ → ℝ := fun r θ ↦
    Real.log (c / r) * (2 * r * ‖deriv f (pcirc r θ)‖ ^ 2 - 2 * cross r θ)
  have hcross_c : ContinuousOn (Function.uncurry cross) box :=
    Complex.continuous_re.comp_continuousOn <| ((Complex.conjCLE.continuous.comp_continuousOn
      (hf.continuousOn.comp hp_c.continuousOn hp_map)).mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp ((p.2 : ℂ) * Complex.I)).continuousOn).mul
      ((hf1.continuousOn.comp hp_c.continuousOn hp_map).add
        (hp_c.continuousOn.mul (hf2.continuousOn.comp hp_c.continuousOn hp_map)))
  have hterm_c : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * p.1 * ‖deriv f (pcirc p.1 p.2)‖ ^ 2) box :=
    (continuousOn_const.mul continuousOn_fst).mul
      ((continuous_norm.comp_continuousOn (hf1.continuousOn.comp hp_c.continuousOn hp_map)).pow 2)
  have hA_c : ContinuousOn (Function.uncurry A) box :=
    hlog_c.mul (hterm_c.add (continuousOn_const.mul hcross_c))
  have hB_c : ContinuousOn (Function.uncurry B) box :=
    hlog_c.mul (hterm_c.sub (continuousOn_const.mul hcross_c))
  have hA_int := integrable_prod_Ioc_of_continuousOn hA_c
  have hB_int := integrable_prod_Ioc_of_continuousOn hB_c
  have hswap : ∫ r in r₁..r₂, ∫ θ in θ₁..θ₂, A r θ = ∫ θ in θ₁..θ₂, ∫ r in r₁..r₂, A r θ := by
    simp_rw [intervalIntegral.integral_of_le hr₁₂, intervalIntegral.integral_of_le hθ₁₂]
    exact MeasureTheory.integral_integral_swap hA_int
  have hAB :
      4 * ∫ r in r₁..r₂, ∫ θ in θ₁..θ₂, Real.log (c / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r =
        (∫ θ in θ₁..θ₂, ∫ r in r₁..r₂, A r θ) + ∫ r in r₁..r₂, ∫ θ in θ₁..θ₂, B r θ := by
    have hAr : IntervalIntegrable (fun r ↦ ∫ θ in θ₁..θ₂, A r θ) volume r₁ r₂ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂]
      simp_rw [intervalIntegral.integral_of_le hθ₁₂]; exact hA_int.integral_prod_left
    have hBr : IntervalIntegrable (fun r ↦ ∫ θ in θ₁..θ₂, B r θ) volume r₁ r₂ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂]
      simp_rw [intervalIntegral.integral_of_le hθ₁₂]; exact hB_int.integral_prod_left
    rw [← intervalIntegral.integral_const_mul, ← hswap, ← intervalIntegral.integral_add hAr hBr]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_; rw [uIcc_of_le hr₁₂] at hr
    have hAθ : IntervalIntegrable (fun θ ↦ A r θ) volume θ₁ θ₂ :=
      (hA_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hθ ↦ ⟨hr, hθ⟩).intervalIntegrable_of_Icc hθ₁₂
    have hBθ : IntervalIntegrable (fun θ ↦ B r θ) volume θ₁ θ₂ :=
      (hB_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hθ ↦ ⟨hr, hθ⟩).intervalIntegrable_of_Icc hθ₁₂
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hAθ hBθ]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [A, B]; ring
  have hA_ftc : ∀ θ ∈ uIcc θ₁ θ₂, ∫ r in r₁..r₂, A r θ =
      (Real.log (c / r₂) * r₂ * deriv (fun s : ℝ ↦ ‖f (pcirc s θ)‖ ^ 2) r₂ +
        ‖f (pcirc r₂ θ)‖ ^ 2) -
      (Real.log (c / r₁) * r₁ * deriv (fun s : ℝ ↦ ‖f (pcirc s θ)‖ ^ 2) r₁ +
        ‖f (pcirc r₁ θ)‖ ^ 2) := fun θ hθ ↦ by
    rw [uIcc_of_le hθ₁₂] at hθ
    rw [deriv_norm_sq_radial_eq hf (hr₁.le.trans hr₁₂) hr₂ θ,
      deriv_norm_sq_radial_eq hf hr₁.le (hr₁₂.trans_lt hr₂) θ]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ by
      rw [uIcc_of_le hr₁₂] at hr
      exact hasDerivAt_radial_flux hf hc (hr₁.trans_le hr.1) (hr.2.trans_lt hr₂) θ)
      ((hA_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hr ↦ ⟨hr, hθ⟩).intervalIntegrable_of_Icc hr₁₂)
  have hB_ftc : ∀ r ∈ uIcc r₁ r₂, ∫ θ in θ₁..θ₂, B r θ =
      (Real.log (c / r) / r) * deriv (fun φ : ℝ ↦ ‖f (pcirc r φ)‖ ^ 2) θ₂ -
      (Real.log (c / r) / r) * deriv (fun φ : ℝ ↦ ‖f (pcirc r φ)‖ ^ 2) θ₁ := fun r hr ↦ by
    rw [uIcc_of_le hr₁₂] at hr
    have hr0' : 0 < r := hr₁.trans_le hr.1; have hr1' : r < 1 := hr.2.trans_lt hr₂
    rw [deriv_norm_sq_angular_eq hf hr0'.le hr1' θ₂, deriv_norm_sq_angular_eq hf hr0'.le hr1' θ₁]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hasDerivAt_angular_flux hf hr0' hr1' θ)
      ((hB_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hθ ↦ ⟨hr, hθ⟩).intervalIntegrable_of_Icc hθ₁₂)
  have hdr2 := intervalIntegrable_deriv_radial hf (c := c) (hr₁.trans_le hr₁₂) hr₂ hθ₁₂
  have hdr1 := intervalIntegrable_deriv_radial hf (c := c) hr₁ (hr₁₂.trans_lt hr₂) hθ₁₂
  have hu2 := intervalIntegrable_norm_f_sq hf (r := r₂) (a := θ₁) (b := θ₂)
    (hr₁.le.trans hr₁₂) hr₂
  have hu1 := intervalIntegrable_norm_f_sq hf (r := r₁) (a := θ₁) (b := θ₂) hr₁.le
    (hr₁₂.trans_lt hr₂)
  rw [hAB, intervalIntegral.integral_congr hA_ftc, intervalIntegral.integral_congr hB_ftc,
    intervalIntegral.integral_sub (hdr2.add hu2) (hdr1.add hu1),
    intervalIntegral.integral_add hdr2 hu2, intervalIntegral.integral_add hdr1 hu1,
    intervalIntegral.integral_sub (intervalIntegrable_deriv_angular hf hc hr₁ hr₁₂ hr₂)
      (intervalIntegrable_deriv_angular hf hc hr₁ hr₁₂ hr₂)]
  ring

/-- **Polar-rectangle Green's second identity** for $u(z) = \|f(z)\|^2$ and $v(r) = \log(1 / r)$
on $[r_1, r_2] \times [\theta_1, \theta_2] \subset \mathbb{D}$. -/
theorem green_second_identity_garnettPolarBox {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) (hθ₁₂ : θ₁ ≤ θ₂) :
    4 * ∫ r in r₁..r₂, ∫ θ in θ₁..θ₂,
        Real.log (1 / r) * ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * r =
      (∫ θ in θ₁..θ₂, ‖f ((r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) -
      (∫ θ in θ₁..θ₂, ‖f ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) +
      (∫ θ in θ₁..θ₂, Real.log (1 / r₂) * r₂ *
        deriv (fun s : ℝ ↦ ‖f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) r₂) -
      (∫ θ in θ₁..θ₂, Real.log (1 / r₁) * r₁ *
        deriv (fun s : ℝ ↦ ‖f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) r₁) +
      (∫ r in r₁..r₂, (Real.log (1 / r) / r) *
        deriv (fun φ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) θ₂) -
      (∫ r in r₁..r₂, (Real.log (1 / r) / r) *
        deriv (fun φ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) θ₁) :=
  green_second_identity_garnettPolarBox_log_div hf zero_lt_one hr₁ hr₁₂ hr₂ hθ₁₂

end Complex
