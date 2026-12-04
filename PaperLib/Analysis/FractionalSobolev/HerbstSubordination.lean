module

public import PaperLib.Analysis.FractionalSobolev.RieszChoquard
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Sharp Herbst–Hardy Constant and Gaussian Riesz Subordination

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E` and
fractional order `0 < s` in the subcritical regime `2 * s < N`, this module develops the sharp
constant and Gaussian-subordination kernel identities underlying Herbst's relativistic fractional
Hardy inequality (I. W. Herbst, *Comm. Math. Phys.* **53** (1977), 285--294) in Lean with standard
axioms:

1. **Sharp Herbst--Hardy constant and classical `s → 1` limit**:
   `herbstHardyConst N s = 2 ^ (2 * s) * (Γ((N + 2 * s) / 4) ^ 2 / Γ((N - 2 * s) / 4) ^ 2)`
   is strictly positive for `0 < s` and `2 * s < N`, evaluates at `(N, s) = (3, 1 / 2)` to Kato's
   relativistic critical charge `2 / π` (`herbstHardyConst_three_one_half`), and satisfies both
   `herbstHardyConst N 1 = ((N - 2) / 2) ^ 2` and
   `lim_{s → 1} herbstHardyConst N s = ((N - 2) / 2) ^ 2` for `2 < N`.
2. **One-dimensional Beta/Gamma subordination and Jacobian changes of variables**:
   using Gamma subordination on `(0, ∞)` and Tonelli's theorem, we evaluate the Beta-type lower
   Lebesgue integral `∫⁻ u in Ioi 0, ofReal (u ^ (a - 1) * (1 + u) ^ (-(a + b)))` together with
   scaling and inversion changes of variables on `Ioi 0`.
3. **Exact Riesz convolution of the Schur weight and Fourier--Riesz energy identity**:
   completing the square in `E` and integrating against the Gaussian heat/Fourier kernel yields the
   exact Schur convolution identity `rieszConst_mul_lintegral_schur_weight` for the homogeneous
   weight `‖y‖ ^ (-(N / 2 + s))` at `x ≠ 0`, as well as the subcritical Fourier--Riesz energy
   identity `lintegral_fourier_riesz_energy` for measurable nonnegative integrable profiles
   `h : E → ℝ`.

## Main declarations

* `TauCeti.RealFracSobolev.herbstHardyConst`,
  `TauCeti.RealFracSobolev.herbstHardyConst_def`,
  `TauCeti.RealFracSobolev.herbstHardyConst_pos`,
  `TauCeti.RealFracSobolev.herbstHardyConst_three_one_half`,
  `TauCeti.RealFracSobolev.herbstHardyConst_one`,
  `TauCeti.RealFracSobolev.tendsto_herbstHardyConst_one`:
  sharp Herbst--Hardy constant, positivity, relativistic Coulomb value, and classical `s → 1` limit.
* `TauCeti.RealFracSobolev.rieszConst_mul_lintegral_schur_weight`:
  exact Gaussian-subordinated Riesz convolution of the Schur weight `‖y‖ ^ (-(N / 2 + s))`.
* `TauCeti.RealFracSobolev.lintegral_fourier_riesz_energy`:
  Fourier--Riesz lower-integral energy identity for measurable nonnegative `h ∈ L¹(E; ℝ)`.
-/

public section

noncomputable section

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

/-! ### 1. Sharp Herbst–Hardy constant and classical local limit -/

section HerbstConstant

/-- The sharp Herbst--Hardy constant
`Λ_{N, s} = 2 ^ (2 * s) * (Γ((N + 2 * s) / 4) ^ 2 / Γ((N - 2 * s) / 4) ^ 2)`
for dimension `N : ℕ` and fractional order `s : ℝ` (Herbst 1977). -/
def herbstHardyConst (N : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s) *
    (Real.Gamma (((N : ℝ) + 2 * s) / 4) ^ 2 / Real.Gamma (((N : ℝ) - 2 * s) / 4) ^ 2)

/-- Definitional formula for `herbstHardyConst`. -/
theorem herbstHardyConst_def (N : ℕ) (s : ℝ) :
    herbstHardyConst N s =
      (2 : ℝ) ^ (2 * s) *
        (Real.Gamma (((N : ℝ) + 2 * s) / 4) ^ 2 / Real.Gamma (((N : ℝ) - 2 * s) / 4) ^ 2) := by
  rfl

/-- Strict positivity of `herbstHardyConst N s` in the subcritical regime `0 < s` and
`2 * s < N`. -/
theorem herbstHardyConst_pos {N : ℕ} {s : ℝ} (hs : 0 < s) (hNs : 2 * s < (N : ℝ)) :
    0 < herbstHardyConst N s := by
  rw [herbstHardyConst_def]
  have h1 : 0 < Real.Gamma (((N : ℝ) + 2 * s) / 4) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (((N : ℝ) - 2 * s) / 4) :=
    Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Kato--Herbst relativistic critical value in three dimensions at half-order:
`herbstHardyConst 3 (1 / 2) = 2 / π`. -/
theorem herbstHardyConst_three_one_half :
    herbstHardyConst 3 (1 / 2) = 2 / Real.pi := by
  rw [herbstHardyConst_def]
  have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have ha : ((3 : ℕ) + (1 : ℝ)) / 4 = 1 := by norm_num
  have hb : ((3 : ℕ) - (1 : ℝ)) / 4 = 1 / 2 := by norm_num
  rw [h2, Real.rpow_one, ha, hb, Real.Gamma_one, Real.Gamma_one_half_eq,
    Real.sq_sqrt Real.pi_pos.le]
  ring

/-- Evaluation of `herbstHardyConst N 1` at the local Sobolev endpoint `s = 1` for `2 < N`:
`herbstHardyConst N 1 = ((N - 2) / 2) ^ 2`. -/
theorem herbstHardyConst_one {N : ℕ} (hN : 2 < (N : ℝ)) :
    herbstHardyConst N 1 = (((N : ℝ) - 2) / 2) ^ 2 := by
  rw [herbstHardyConst_def]
  set a : ℝ := ((N : ℝ) - 2) / 4
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hgam : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
  have hshift : ((N : ℝ) + 2 * 1) / 4 = a + 1 := by dsimp only [a]; ring
  have hsub : ((N : ℝ) - 2 * 1) / 4 = a := by dsimp only [a]; ring
  have hpow : (2 : ℝ) ^ (2 * (1 : ℝ)) = 4 := by norm_num
  rw [hpow, hshift, hsub, Real.Gamma_add_one ha_pos.ne']
  field_simp [hgam]
  dsimp only [a]
  ring

/-- Classical local-Hardy limit as `s → 1` for `2 < N`:
`herbstHardyConst N s → ((N - 2) / 2) ^ 2`. -/
theorem tendsto_herbstHardyConst_one {N : ℕ} (hN : 2 < (N : ℝ)) :
    Filter.Tendsto (herbstHardyConst N) (nhds 1) (nhds ((((N : ℝ) - 2) / 2) ^ 2)) := by
  rw [← herbstHardyConst_one hN]
  have hb_pos : 0 < ((N : ℝ) - 2 * (1 : ℝ)) / 4 := by linarith
  have hc_pow : ContinuousAt (fun s : ℝ ↦ (2 : ℝ) ^ (2 * s)) 1 :=
    (continuous_const.rpow (continuous_const.mul continuous_id)
      fun _ ↦ Or.inl two_ne_zero).continuousAt
  have hc_ga : ContinuousAt (fun s : ℝ ↦ Real.Gamma (((N : ℝ) + 2 * s) / 4) ^ 2) 1 := by
    have hdiff : DifferentiableAt ℝ Real.Gamma (((N : ℝ) + 2 * (1 : ℝ)) / 4) :=
      Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have haff : ContinuousAt (fun s : ℝ ↦ ((N : ℝ) + 2 * s) / 4) 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ ((N : ℝ) + 2 * s) / 4).continuousAt
    exact (ContinuousAt.comp (g := Real.Gamma) (f := fun s : ℝ ↦ ((N : ℝ) + 2 * s) / 4)
      hdiff.continuousAt haff).pow 2
  have hc_gb : ContinuousAt (fun s : ℝ ↦ Real.Gamma (((N : ℝ) - 2 * s) / 4) ^ 2) 1 := by
    have hdiff : DifferentiableAt ℝ Real.Gamma (((N : ℝ) - 2 * (1 : ℝ)) / 4) :=
      Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have haff : ContinuousAt (fun s : ℝ ↦ ((N : ℝ) - 2 * s) / 4) 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ ((N : ℝ) - 2 * s) / 4).continuousAt
    exact (ContinuousAt.comp (g := Real.Gamma) (f := fun s : ℝ ↦ ((N : ℝ) - 2 * s) / 4)
      hdiff.continuousAt haff).pow 2
  have hgb_ne : Real.Gamma (((N : ℝ) - 2 * (1 : ℝ)) / 4) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.Gamma_pos_of_pos hb_pos).ne'
  exact (hc_pow.mul (hc_ga.div hc_gb hgb_ne)).tendsto

end HerbstConstant

/-! ### 2. One-dimensional Beta subordination and 1D Jacobian helpers -/

section Subordination1D

private theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  by_contra h
  have h0 : ∫ t : ℝ in Ioi 0, t ^ (a - 1) * Real.exp (-(r * t)) = 0 := integral_undef h
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hpos : 0 < (1 / r) ^ a * Real.Gamma a :=
    mul_pos (Real.rpow_pos_of_pos (div_pos zero_lt_one hr) a) (Real.Gamma_pos_of_pos ha)
  linarith

private theorem setLIntegral_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t)))) =
      ENNReal.ofReal (r ^ (-a) * Real.Gamma a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      have ht0 : 0 < t := ht; positivity),
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, Real.inv_rpow hr.le,
    Real.rpow_neg hr.le]

/-- Change of variables `τ = u * t` (`t > 0`) for lower Lebesgue integrals on `(0, ∞)`. -/
private theorem setLIntegral_Ioi_mul_right {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ≥0∞) :
    (∫⁻ τ in Ioi (0 : ℝ), g τ) = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal t * g (u * t) := by
  have himg : (fun u : ℝ ↦ u * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext τ
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos hu ht
    · intro hτ; exact ⟨τ / t, div_pos hτ ht, div_mul_cancel₀ τ ht.ne'⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ u * t) t (Ioi 0) u := fun u _ ↦ by
    simpa using ((hasDerivAt_id u).mul_const t).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u * t) (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_right_cancel₀ ht.ne' h
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi hderiv hinj g
  rw [himg, abs_of_pos ht] at hjac
  exact hjac

/-- Change of variables `t = u⁻¹` for lower Lebesgue integrals on `(0, ∞)`. -/
private theorem setLIntegral_Ioi_inv (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), g t) = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((u ^ 2)⁻¹) * g u⁻¹ := by
  have himg : Inv.inv '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact inv_pos.mpr hu
    · intro ht; exact ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt Inv.inv (-(u ^ 2)⁻¹) (Ioi 0) u := fun u hu ↦
    (hasDerivAt_inv (mem_Ioi.mp hu).ne').hasDerivWithinAt
  have hinj : InjOn (Inv.inv : ℝ → ℝ) (Ioi 0) := inv_injective.injOn
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi hderiv hinj g
  rw [himg] at hjac
  refine hjac.trans (setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_)
  have hu0 : 0 < u := hu
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0))]

/-- One-dimensional Beta-type integral on `(0, ∞)` via Gamma subordination and Tonelli's theorem:
for `0 < a` and `0 < b`,
`∫⁻ u in Ioi 0, ofReal (u ^ (a - 1) * (1 + u) ^ (-(a + b))) = ofReal (Γ(a) Γ(b) / Γ(a + b))`. -/
private theorem setLIntegral_Ioi_rpow_mul_one_add_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (a - 1) * (1 + u) ^ (-(a + b)))) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hab : 0 < a + b := add_pos ha hb
  have hgam_ab : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos hab
  have hsub : ∀ u ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (u ^ (a - 1) * (1 + u) ^ (-(a + b))) =
        ENNReal.ofReal ((Real.Gamma (a + b))⁻¹) *
          ∫⁻ w in Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (a - 1) * w ^ (a + b - 1) * Real.exp (-((1 + u) * w))) := by
    intro u hu
    have hu0 : 0 < u := hu
    have h1u : 0 < 1 + u := by linarith
    have hsplit : ∀ w : ℝ,
        ENNReal.ofReal (u ^ (a - 1) * w ^ (a + b - 1) * Real.exp (-((1 + u) * w))) =
          ENNReal.ofReal (u ^ (a - 1)) *
            ENNReal.ofReal (w ^ (a + b - 1) * Real.exp (-((1 + u) * w))) := fun w ↦ by
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
    simp_rw [hsplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_rpow_mul_exp_neg_mul_Ioi hab h1u, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hgam_ab.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hsub,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas : AEMeasurable
      (Function.uncurry fun u w : ℝ ↦
        ENNReal.ofReal (u ^ (a - 1) * w ^ (a + b - 1) * Real.exp (-((1 + u) * w))))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    exact ((measurable_fst.pow_const _).mul (measurable_snd.pow_const _)).mul
      (Real.measurable_exp.comp (((measurable_const.add measurable_fst).mul measurable_snd).neg))
  rw [lintegral_lintegral_swap hmeas]
  have hinner : ∀ w ∈ Ioi (0 : ℝ),
      (∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (a - 1) * w ^ (a + b - 1) * Real.exp (-((1 + u) * w)))) =
        ENNReal.ofReal (Real.Gamma a) *
          ENNReal.ofReal (w ^ (b - 1) * Real.exp (-(1 * w))) := by
    intro w hw
    have hw0 : 0 < w := hw
    have hfactor : ∀ u : ℝ,
        ENNReal.ofReal (u ^ (a - 1) * w ^ (a + b - 1) * Real.exp (-((1 + u) * w))) =
          ENNReal.ofReal (w ^ (a + b - 1) * Real.exp (-w)) *
            ENNReal.ofReal (u ^ (a - 1) * Real.exp (-(w * u))) := fun u ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show -((1 + u) * w) = -w + -(w * u) by ring, Real.exp_add]
      ring
    simp_rw [hfactor]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_rpow_mul_exp_neg_mul_Ioi ha hw0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hw_pow : w ^ (a + b - 1) * w ^ (-a) = w ^ (b - 1) := by
      rw [← Real.rpow_add hw0]; congr 1; ring
    rw [one_mul]
    calc w ^ (a + b - 1) * Real.exp (-w) * (w ^ (-a) * Real.Gamma a)
        = Real.Gamma a * ((w ^ (a + b - 1) * w ^ (-a)) * Real.exp (-w)) := by ring
      _ = Real.Gamma a * (w ^ (b - 1) * Real.exp (-w)) := by rw [hw_pow]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_rpow_mul_exp_neg_mul_Ioi hb zero_lt_one, Real.one_rpow, one_mul,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hgam_ab.ne']

end Subordination1D

/-! ### 3. Gaussian Riesz convolution of the Schur weight and Fourier–Riesz identity -/

section SubordinationND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem nontrivial_of_two_mul_lt_finrank {s : ℝ} (hs₀ : 0 < s)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) : Nontrivial E :=
  Module.finrank_pos_iff.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith))

private theorem integrable_rexp_neg_mul_sq_norm {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ Real.exp (-t * ‖x‖ ^ 2)) volume := by
  by_contra h
  have h0 : ∫ x : E, Real.exp (-t * ‖x‖ ^ 2) = 0 := integral_undef h
  have hval := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) ht
  have hpos : 0 < (Real.pi / t) ^ (Module.finrank ℝ E / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos ht) _
  linarith

private theorem lintegral_rexp_neg_mul_sq_norm_sub {c : ℝ} (hc : 0 < c) (v : E) :
    (∫⁻ y : E, ENNReal.ofReal (Real.exp (-c * ‖y - v‖ ^ 2))) =
      ENNReal.ofReal ((Real.pi / c) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  have hshift := lintegral_sub_right_eq_self
    (μ := (volume : Measure E)) (fun y : E ↦ ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2))) v
  rw [hshift, ← ofReal_integral_eq_lintegral_ofReal (integrable_rexp_neg_mul_sq_norm hc)
    (.of_forall fun _ ↦ (Real.exp_pos _).le),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem complete_square_norm {t τ : ℝ} (hsum : t + τ ≠ 0) (x y : E) :
    t * ‖x - y‖ ^ 2 + τ * ‖y‖ ^ 2 =
      (t + τ) * ‖y - (t / (t + τ)) • x‖ ^ 2 + (t * τ / (t + τ)) * ‖x‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_comm y x]
  field_simp [hsum]
  ring

/-- **Gaussian-subordinated Riesz convolution of the Schur weight**:
for `0 < s`, `2 * s < Module.finrank ℝ E`, and `x ≠ 0`, multiplying the lower Lebesgue integral of
`y ↦ ‖x - y‖ ^ (-(N - 2 * s)) * ‖y‖ ^ (-(N / 2 + s))` by
`TauCeti.rieszPotentialConst (Module.finrank ℝ E) (2 * s)` yields
`(herbstHardyConst (Module.finrank ℝ E) s)⁻¹ * ‖x‖ ^ (-(N / 2 - s))`. -/
theorem rieszConst_mul_lintegral_schur_weight {s : ℝ} (hs₀ : 0 < s)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) {x : E} (hx : x ≠ 0) :
    ENNReal.ofReal (TauCeti.rieszPotentialConst (Module.finrank ℝ E) (2 * s)) *
        (∫⁻ y : E,
          ENNReal.ofReal (‖x - y‖ ^ (-((Module.finrank ℝ E : ℝ) - 2 * s)) *
            ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + s)))) =
      ENNReal.ofReal ((herbstHardyConst (Module.finrank ℝ E) s)⁻¹ *
        ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 - s))) := by
  have hnt : Nontrivial E := nontrivial_of_two_mul_lt_finrank hs₀ hNs
  set n : ℕ := Module.finrank ℝ E
  set N : ℝ := (n : ℝ)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set a₁ : ℝ := (N - 2 * s) / 2
  set a₂ : ℝ := (N + 2 * s) / 4
  set b : ℝ := (N - 2 * s) / 4
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  have ha₂ : 0 < a₂ := by dsimp only [a₂]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  have hga₁ : 0 < Real.Gamma a₁ := Real.Gamma_pos_of_pos ha₁
  have hga₂ : 0 < Real.Gamma a₂ := Real.Gamma_pos_of_pos ha₂
  have hgb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hgs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs₀
  have hrc_pos : 0 < TauCeti.rieszPotentialConst n (2 * s) :=
    TauCeti.rieszPotentialConst_pos (by linarith) hNs
  have hae : ∀ᵐ y : E ∂volume, y ≠ 0 ∧ y ≠ x := by
    have h0 : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    have hx' : ∀ᵐ y : E ∂volume, y ≠ x := by rw [ae_iff]; simp
    exact h0.and hx'
  have hsub_y :
      (∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (-(N - 2 * s)) * ‖y‖ ^ (-(N / 2 + s)))) =
        ENNReal.ofReal ((Real.Gamma a₁ * Real.Gamma a₂)⁻¹) *
          ∫⁻ y : E, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ τ in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (a₁ - 1) * τ ^ (a₂ - 1) *
              Real.exp (-(t * ‖x - y‖ ^ 2 + τ * ‖y‖ ^ 2))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (hae.mono fun y ⟨hy0, hyx⟩ ↦ ?_)
    dsimp only
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hr1 : (‖x - y‖ ^ 2) ^ (-a₁) = ‖x - y‖ ^ (-(N - 2 * s)) := by
      rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hxy_pos.le]
      congr 1; dsimp only [a₁]; push_cast; ring
    have hr2 : (‖y‖ ^ 2) ^ (-a₂) = ‖y‖ ^ (-(N / 2 + s)) := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy_pos.le]
      congr 1; dsimp only [a₂]; push_cast; ring
    have hinner_τ : ∀ t ∈ Ioi (0 : ℝ),
        (∫⁻ τ in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (a₁ - 1) * τ ^ (a₂ - 1) *
              Real.exp (-(t * ‖x - y‖ ^ 2 + τ * ‖y‖ ^ 2)))) =
          ENNReal.ofReal ((‖y‖ ^ 2) ^ (-a₂) * Real.Gamma a₂) *
            ENNReal.ofReal (t ^ (a₁ - 1) * Real.exp (-(‖x - y‖ ^ 2 * t))) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hfac : ∀ τ : ℝ,
          ENNReal.ofReal (t ^ (a₁ - 1) * τ ^ (a₂ - 1) *
              Real.exp (-(t * ‖x - y‖ ^ 2 + τ * ‖y‖ ^ 2))) =
            ENNReal.ofReal (t ^ (a₁ - 1) * Real.exp (-(‖x - y‖ ^ 2 * t))) *
              ENNReal.ofReal (τ ^ (a₂ - 1) * Real.exp (-(‖y‖ ^ 2 * τ))) := fun τ ↦ by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -(t * ‖x - y‖ ^ 2 + τ * ‖y‖ ^ 2) = -(‖x - y‖ ^ 2 * t) + -(‖y‖ ^ 2 * τ) by ring,
          Real.exp_add]
        ring
      simp_rw [hfac]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_rpow_mul_exp_neg_mul_Ioi ha₂ (sq_pos_of_pos hy_pos), mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_τ,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_rpow_mul_exp_neg_mul_Ioi ha₁ (sq_pos_of_pos hxy_pos),
      hr1, hr2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hga₁.ne', hga₂.ne']
  let G : E → ℝ → ℝ → ℝ≥0∞ := fun y t τ ↦
    ENNReal.ofReal (t ^ (a₁ - 1) * τ ^ (a₂ - 1) * Real.exp (-(t * ‖x - y‖ ^ 2 + τ * ‖y‖ ^ 2)))
  have hmeas_yt : AEMeasurable
      (Function.uncurry fun (y : E) (t : ℝ) ↦ ∫⁻ τ in Ioi (0 : ℝ), G y t τ)
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hm3 : Measurable (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact ((measurable_fst.snd.pow_const _).mul (measurable_snd.pow_const _)).mul
        (Real.measurable_exp.comp
          (((measurable_fst.snd.mul
              ((measurable_const.sub measurable_fst.fst).norm.pow_const 2)).add
            (measurable_snd.mul (measurable_fst.fst.norm.pow_const 2))).neg))
    exact (hm3.lintegral_prod_right').aemeasurable
  have hswap1 :
      (∫⁻ y : E, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ τ in Ioi (0 : ℝ), G y t τ) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ y : E, G y t τ := by
    rw [lintegral_lintegral_swap hmeas_yt]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm2 : AEMeasurable (Function.uncurry fun (y : E) (τ : ℝ) ↦ G y t τ)
        (volume.prod (volume.restrict (Ioi 0))) := by
      refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
      exact ((measurable_const.mul (measurable_snd.pow_const _))).mul
        (Real.measurable_exp.comp
          (((measurable_const.mul ((measurable_const.sub measurable_fst).norm.pow_const 2)).add
            (measurable_snd.mul (measurable_fst.norm.pow_const 2))).neg))
    exact lintegral_lintegral_swap hm2
  have hinner_y : ∀ t ∈ Ioi (0 : ℝ), ∀ τ ∈ Ioi (0 : ℝ),
      (∫⁻ y : E, G y t τ) =
        ENNReal.ofReal (Real.pi ^ (N / 2)) *
          ENNReal.ofReal (t ^ (a₁ - 1) * τ ^ (a₂ - 1) * (t + τ) ^ (-(N / 2)) *
            Real.exp (-(t * τ / (t + τ) * ‖x‖ ^ 2))) := by
    intro t ht τ hτ
    have ht0 : 0 < t := ht
    have hτ0 : 0 < τ := hτ
    have hsum : 0 < t + τ := add_pos ht0 hτ0
    have hpt : ∀ y : E, G y t τ =
        ENNReal.ofReal (t ^ (a₁ - 1) * τ ^ (a₂ - 1) *
            Real.exp (-(t * τ / (t + τ) * ‖x‖ ^ 2))) *
          ENNReal.ofReal (Real.exp (-(t + τ) * ‖y - (t / (t + τ)) • x‖ ^ 2)) := fun y ↦ by
      dsimp only [G]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [complete_square_norm hsum.ne' x y,
        show -((t + τ) * ‖y - (t / (t + τ)) • x‖ ^ 2 + t * τ / (t + τ) * ‖x‖ ^ 2) =
          -(t * τ / (t + τ) * ‖x‖ ^ 2) + (-(t + τ) * ‖y - (t / (t + τ)) • x‖ ^ 2) by ring,
        Real.exp_add]
      ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_rexp_neg_mul_sq_norm_sub hsum ((t / (t + τ)) • x),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [N, n]
    rw [Real.div_rpow Real.pi_pos.le hsum.le, Real.rpow_neg hsum.le]
    ring
  have h_tu :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ y : E, G y t τ) =
        ENNReal.ofReal (Real.pi ^ (N / 2)) *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2)) *
              (t ^ (b - 1) * Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t)))) := by
    have h1 :
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ y : E, G y t τ) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.pi ^ (N / 2)) *
            ∫⁻ u in Ioi (0 : ℝ),
              ENNReal.ofReal (u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2)) *
                (t ^ (b - 1) * Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      rw [setLIntegral_congr_fun measurableSet_Ioi (hinner_y t ht),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_Ioi_mul_right ht0]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      have h1u : 0 < 1 + u := by linarith
      rw [← ENNReal.ofReal_mul ht0.le]
      congr 1
      have htau_pow : (u * t) ^ (a₂ - 1) = u ^ (a₂ - 1) * t ^ (a₂ - 1) :=
        Real.mul_rpow hu0.le ht0.le
      have hsum_pow : (t + u * t) ^ (-(N / 2)) = t ^ (-(N / 2)) * (1 + u) ^ (-(N / 2)) := by
        rw [show t + u * t = t * (1 + u) by ring, Real.mul_rpow ht0.le h1u.le]
      have ht_comb : t * (t ^ (a₁ - 1) * t ^ (a₂ - 1) * t ^ (-(N / 2))) = t ^ (b - 1) := by
        calc t * (t ^ (a₁ - 1) * t ^ (a₂ - 1) * t ^ (-(N / 2)))
            = t ^ (1 : ℝ) * t ^ (a₁ - 1 + (a₂ - 1) + -(N / 2)) := by
                rw [Real.rpow_one, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
          _ = t ^ (b - 1) := by
                rw [← Real.rpow_add ht0]; congr 1; dsimp only [a₁, a₂, b]; ring
      have hexp_eq : t * (u * t) / (t + u * t) * ‖x‖ ^ 2 = (u / (1 + u) * ‖x‖ ^ 2) * t := by
        have htu_ne : t + u * t ≠ 0 := (add_pos ht0 (mul_pos hu0 ht0)).ne'
        field_simp [htu_ne, h1u.ne']
      rw [htau_pow, hsum_pow, hexp_eq]
      calc t * (t ^ (a₁ - 1) * (u ^ (a₂ - 1) * t ^ (a₂ - 1)) *
            (t ^ (-(N / 2)) * (1 + u) ^ (-(N / 2))) *
            Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t)))
          = u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2)) *
              ((t * (t ^ (a₁ - 1) * t ^ (a₂ - 1) * t ^ (-(N / 2)))) *
                Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t))) := by ring
        _ = u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2)) *
              (t ^ (b - 1) * Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t))) := by rw [ht_comb]
    rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas_tu : AEMeasurable
      (Function.uncurry fun t u : ℝ ↦
        ENNReal.ofReal (u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2)) *
          (t ^ (b - 1) * Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t)))))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    exact ((measurable_snd.pow_const _).mul ((measurable_const.add measurable_snd).pow_const _)).mul
      ((measurable_fst.pow_const _).mul
        (Real.measurable_exp.comp
          ((((measurable_snd.div (measurable_const.add measurable_snd)).mul measurable_const).mul
            measurable_fst).neg)))
  have heval_tu :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2)) *
            (t ^ (b - 1) * Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t))))) =
        ENNReal.ofReal (Real.Gamma b * ‖x‖ ^ (-(N / 2 - s)) *
          (Real.Gamma s * Real.Gamma b / Real.Gamma (s + b))) := by
    rw [lintegral_lintegral_swap hmeas_tu]
    have hinner_t : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2)) *
               (t ^ (b - 1) * Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t))))) =
          ENNReal.ofReal (Real.Gamma b * ‖x‖ ^ (-(N / 2 - s))) *
            ENNReal.ofReal (u ^ (s - 1) * (1 + u) ^ (-(s + b))) := by
      intro u hu
      have hu0 : 0 < u := hu
      have h1u : 0 < 1 + u := by linarith
      have hr : 0 < u / (1 + u) * ‖x‖ ^ 2 := mul_pos (div_pos hu0 h1u) (sq_pos_of_pos hx_pos)
      have hfac : ∀ t : ℝ,
          ENNReal.ofReal (u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2)) *
              (t ^ (b - 1) * Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t)))) =
            ENNReal.ofReal (u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2))) *
              ENNReal.ofReal (t ^ (b - 1) * Real.exp (-((u / (1 + u) * ‖x‖ ^ 2) * t))) :=
        fun _ ↦ ENNReal.ofReal_mul (by positivity)
      simp_rw [hfac]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_rpow_mul_exp_neg_mul_Ioi hb hr,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hr_pow : (u / (1 + u) * ‖x‖ ^ 2) ^ (-b) =
          u ^ (-b) * (1 + u) ^ b * ‖x‖ ^ (-(N / 2 - s)) := by
        rw [Real.mul_rpow (div_nonneg hu0.le h1u.le) (sq_nonneg ‖x‖),
          Real.div_rpow hu0.le h1u.le, div_eq_mul_inv, ← Real.rpow_neg h1u.le, neg_neg,
          ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]
        congr 2; dsimp only [b]; push_cast; ring
      have hu_pow : u ^ (a₂ - 1) * u ^ (-b) = u ^ (s - 1) := by
        rw [← Real.rpow_add hu0]; congr 1; dsimp only [a₂, b]; ring
      have h1u_pow : (1 + u) ^ (-(N / 2)) * (1 + u) ^ b = (1 + u) ^ (-(s + b)) := by
        rw [← Real.rpow_add h1u]; congr 1; dsimp only [b]; ring
      rw [hr_pow]
      calc u ^ (a₂ - 1) * (1 + u) ^ (-(N / 2)) *
            (u ^ (-b) * (1 + u) ^ b * ‖x‖ ^ (-(N / 2 - s)) * Real.Gamma b)
          = Real.Gamma b * ‖x‖ ^ (-(N / 2 - s)) *
              ((u ^ (a₂ - 1) * u ^ (-b)) * ((1 + u) ^ (-(N / 2)) * (1 + u) ^ b)) := by ring
        _ = Real.Gamma b * ‖x‖ ^ (-(N / 2 - s)) *
              (u ^ (s - 1) * (1 + u) ^ (-(s + b))) := by rw [hu_pow, h1u_pow]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_Ioi_rpow_mul_one_add_rpow hs₀ hb,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hsub_y, hswap1, h_tu, heval_tu, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hrc_pos.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hsb : s + b = a₂ := by dsimp only [a₂, b]; ring
  rw [hsb, TauCeti.rieszPotentialConst_def, herbstHardyConst_def]
  have h2s2 : (2 * s) / 2 = s := by ring
  have hpi_pos : 0 < Real.pi ^ (N / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have htwo_pos : 0 < (2 : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos zero_lt_two _
  dsimp only [N, n] at a₁ a₂ b hga₁ hga₂ hgb hpi_pos ⊢
  rw [h2s2]
  change (Real.Gamma a₁ / (Real.Gamma s * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) * 2 ^ (2 * s))) *
      (Real.Gamma a₁ * Real.Gamma a₂)⁻¹ * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (Real.Gamma b * ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 - s)) *
        (Real.Gamma s * Real.Gamma b / Real.Gamma a₂)) =
    (2 ^ (2 * s) * (Real.Gamma a₂ ^ 2 / Real.Gamma b ^ 2))⁻¹ *
      ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 - s))
  field_simp [hga₁.ne', hga₂.ne', hgb.ne', hgs.ne', hpi_pos.ne', htwo_pos.ne']

/-- Gaussian Fourier identity in dual form: for `t > 0` and `z ∈ E`,
`∫ ξ, exp(-2π i ⟪z, ξ⟫) * ((π / t)^{N / 2} exp(-π² ‖ξ‖² / t)) = exp(-t ‖z‖²)`. -/
private theorem integral_cexp_mul_gaussian_dual {t : ℝ} (ht : 0 < t) (z : E) :
    (∫ ξ : E, Complex.exp (↑(-2 * Real.pi * ⟪z, ξ⟫_ℝ) * Complex.I) *
        ((((Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2) : ℝ)) : ℂ)) =
      ((Real.exp (-t * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  set b : ℝ := Real.pi ^ 2 / t
  have hb : 0 < b := div_pos (sq_pos_of_pos Real.pi_pos) ht
  have hfour := fourier_gaussian_innerProductSpace (V := E) (b := (b : ℂ))
    (by simpa using hb) z
  rw [Real.fourier_eq'] at hfour
  set c : ℝ := (Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hlhs :
      (∫ ξ : E, Complex.exp (↑(-2 * Real.pi * ⟪z, ξ⟫_ℝ) * Complex.I) *
          (((c * Real.exp (-b * ‖ξ‖ ^ 2) : ℝ)) : ℂ)) =
        (c : ℂ) * ∫ v : E, Complex.exp (↑(-2 * Real.pi * ⟪v, z⟫_ℝ) * Complex.I) •
          Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hcast : -(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-b * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [smul_eq_mul, hcast, ← Complex.ofReal_exp, real_inner_comm z ξ]
    push_cast
    ring
  rw [hlhs, hfour]
  have h1 : (Real.pi / (b : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) =
      (((Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (div_pos Real.pi_pos hb).le]; push_cast; rfl
  have h2 : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 / (b : ℂ)) =
      ((Real.exp (-t * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have hb_eq : -(Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 / ((Real.pi ^ 2 / t : ℝ) : ℂ) =
        ((-t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [Real.pi_ne_zero, ht.ne']
    exact hb_eq
  rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hcb : c * (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
    dsimp only [c, b]
    rw [← Real.mul_rpow (div_nonneg Real.pi_pos.le ht.le) (div_nonneg Real.pi_pos.le hb.le)]
    have hprod : Real.pi / t * (Real.pi / (Real.pi ^ 2 / t)) = 1 := by
      field_simp [Real.pi_ne_zero, ht.ne']
    rw [hprod, Real.one_rpow]
  rw [← mul_assoc, hcb, one_mul]

/-- Fixed-`t` Gaussian-weighted Plancherel convolution identity for `h ∈ L¹(E; ℝ)`:
`∫ ξ, ‖𝓕 h_ℂ ξ‖² (π / t)^{N / 2} exp(-π² ‖ξ‖² / t) = ∫ p, h p.1 h p.2 exp(-t ‖p.1 - p.2‖²)`. -/
private theorem integral_norm_fourier_sq_mul_gaussian {h : E → ℝ} (hh_int : Integrable h volume)
    {t : ℝ} (ht : 0 < t) :
    (∫ ξ : E, ‖𝓕 (fun x : E ↦ (h x : ℂ)) ξ‖ ^ 2 *
        ((Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2))) =
      ∫ p : E × E, h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2)
        ∂((volume : Measure E).prod volume) := by
  set b : ℝ := Real.pi ^ 2 / t
  have hb : 0 < b := div_pos (sq_pos_of_pos Real.pi_pos) ht
  set c : ℝ := (Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2)
  set w : E → ℝ := fun ξ ↦ c * Real.exp (-b * ‖ξ‖ ^ 2)
  have hw_nn : ∀ ξ : E, 0 ≤ w ξ := fun _ ↦ by dsimp only [w, c]; positivity
  have hw_int : Integrable w volume := (integrable_rexp_neg_mul_sq_norm hb).const_mul c
  set μP : Measure (E × E) := (volume : Measure E).prod volume
  have hhp_int : Integrable (fun p : E × E ↦ h p.1 * h p.2) μP := hh_int.mul_prod hh_int
  let F : (E × E) → E → ℂ := fun p ξ ↦
    ((h p.1 * h p.2 * w ξ : ℝ) : ℂ) * Complex.exp (↑(-2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ) * Complex.I)
  have hF_int : Integrable (Function.uncurry F) (μP.prod volume) := by
    have hdom : Integrable (fun q : (E × E) × E ↦ ‖h q.1.1 * h q.1.2‖ * w q.2) (μP.prod volume) :=
      hhp_int.norm.mul_prod hw_int
    have hmeas_F : AEStronglyMeasurable (Function.uncurry F) (μP.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun q : (E × E) × E ↦
          ((h q.1.1 * h q.1.2 * w q.2 : ℝ) : ℂ)) (μP.prod volume) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((hhp_int.aestronglyMeasurable.comp_fst).mul (hw_int.aestronglyMeasurable.comp_snd))
      have hm2 : Continuous (fun q : (E × E) × E ↦
          Complex.exp (↑(-2 * Real.pi * ⟪q.1.1 - q.1.2, q.2⟫_ℝ) * Complex.I)) := by
        fun_prop
      exact hm1.mul hm2.aestronglyMeasurable
    refine hdom.mono' hmeas_F (.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, _root_.abs_of_nonneg (hw_nn q.2), Real.norm_eq_abs]
  have hswap := integral_integral_swap hF_int
  have hlhs : (∫ p : E × E, ∫ ξ : E, F p ξ ∂volume ∂μP) =
      ∫ p : E × E, ((h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) ∂μP := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    have hpull : (fun ξ : E ↦ F p ξ) = fun ξ : E ↦
        ((h p.1 * h p.2 : ℝ) : ℂ) *
          (Complex.exp (↑(-2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ) * Complex.I) * (w ξ : ℂ)) := by
      ext ξ; dsimp only [F]; push_cast; ring
    rw [hpull, integral_const_mul, integral_cexp_mul_gaussian_dual ht (p.1 - p.2)]
    push_cast; ring
  have hrhs : (∫ ξ : E, ∫ p : E × E, F p ξ ∂μP) =
      ∫ ξ : E, ((‖𝓕 (fun x : E ↦ (h x : ℂ)) ξ‖ ^ 2 * w ξ : ℝ) : ℂ) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    let f₁ : E → ℂ := fun x ↦ Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) * (h x : ℂ)
    let f₂ : E → ℂ := fun y ↦ Complex.exp (↑(2 * Real.pi * ⟪y, ξ⟫_ℝ) * Complex.I) * (h y : ℂ)
    have hfac : (fun p : E × E ↦ F p ξ) = fun p : E × E ↦ (w ξ : ℂ) * (f₁ p.1 * f₂ p.2) := by
      ext p
      dsimp only [F, f₁, f₂]
      have hexp : Complex.exp (↑(-2 * Real.pi * ⟪p.1 - p.2, ξ⟫_ℝ) * Complex.I) =
          Complex.exp (↑(-2 * Real.pi * ⟪p.1, ξ⟫_ℝ) * Complex.I) *
            Complex.exp (↑(2 * Real.pi * ⟪p.2, ξ⟫_ℝ) * Complex.I) := by
        rw [← Complex.exp_add, inner_sub_left]
        congr 1; push_cast; ring
      rw [hexp]; push_cast; ring
    rw [hfac, integral_const_mul]
    dsimp only [μP]
    rw [integral_prod_mul f₁ f₂]
    have hf1 : (∫ x : E, f₁ x) = 𝓕 (fun x : E ↦ (h x : ℂ)) ξ := by
      rw [Real.fourier_eq']; rfl
    have hf2 : (∫ y : E, f₂ y) = starRingEnd ℂ (𝓕 (fun x : E ↦ (h x : ℂ)) ξ) := by
      rw [Real.fourier_eq', ← integral_conj]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f₂]
      rw [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hf1, hf2, Complex.mul_conj']
    push_cast; ring
  rw [hlhs, hrhs] at hswap
  have hofr1 :
      (∫ p : E × E, ((h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) ∂μP) =
        ((∫ p : E × E, h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂μP : ℝ) : ℂ) :=
    integral_ofReal
  have hofr2 :
      (∫ ξ : E, ((‖𝓕 (fun x : E ↦ (h x : ℂ)) ξ‖ ^ 2 * w ξ : ℝ) : ℂ)) =
        ((∫ ξ : E, ‖𝓕 (fun x : E ↦ (h x : ℂ)) ξ‖ ^ 2 * w ξ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofr1, hofr2] at hswap
  exact Complex.ofReal_inj.mp hswap.symm

/-- **Fourier--Riesz energy identity** for measurable nonnegative `h ∈ L¹(E; ℝ)`:
for `0 < s` and `2 * s < Module.finrank ℝ E`,
`∫⁻ ξ, ofReal ((2π‖ξ‖)^{-2s} ‖𝓕 h_ℂ ξ‖²) =`
`ofReal (rieszPotentialConst N (2s)) * ∫⁻ p, ofReal (h p.1 h p.2 / ‖p.1 - p.2‖^{N - 2s})`. -/
theorem lintegral_fourier_riesz_energy {h : E → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ x : E, 0 ≤ h x) (hh_int : Integrable h volume) {s : ℝ} (hs₀ : 0 < s)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) :
    (∫⁻ ξ : E, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (-(2 * s)) *
        ‖𝓕 (fun x : E ↦ (h x : ℂ)) ξ‖ ^ 2)) =
      ENNReal.ofReal (TauCeti.rieszPotentialConst (Module.finrank ℝ E) (2 * s)) *
        ∫⁻ p : E × E, ENNReal.ofReal (h p.1 * h p.2 /
          ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) - 2 * s))
          ∂((volume : Measure E).prod volume) := by
  have hnt : Nontrivial E := nontrivial_of_two_mul_lt_finrank hs₀ hNs
  set n : ℕ := Module.finrank ℝ E
  set N : ℝ := (n : ℝ)
  set a₁ : ℝ := (N - 2 * s) / 2
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  set μP : Measure (E × E) := (volume : Measure E).prod volume
  set Fh : E → ℂ := 𝓕 (fun x : E ↦ (h x : ℂ))
  have hFh_cont : Continuous Fh :=
    (Complex.ofRealCLM.integrable_comp hh_int).continuous_fourier
  have hstep_t : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ ξ : E, ENNReal.ofReal (t ^ (a₁ - 1) * (‖Fh ξ‖ ^ 2 *
          ((Real.pi / t) ^ (N / 2) * Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2))))) =
        ∫⁻ p : E × E, ENNReal.ofReal (t ^ (a₁ - 1) *
          (h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2))) ∂μP := by
    intro t ht
    have ht0 : 0 < t := ht
    have hb : 0 < Real.pi ^ 2 / t := div_pos (sq_pos_of_pos Real.pi_pos) ht0
    set c : ℝ := (Real.pi / t) ^ (N / 2)
    have hint1 : Integrable (fun ξ : E ↦ ‖Fh ξ‖ ^ 2 *
        (c * Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2))) volume := by
      have hbd_f : ∀ ξ : E, ‖Fh ξ‖ ≤ ∫ x : E, ‖h x‖ := fun ξ ↦ by
        dsimp only [Fh]; rw [Real.fourier_eq']
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (.of_forall fun x ↦ ?_))
        dsimp only
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      set M : ℝ := ∫ x : E, ‖h x‖
      refine (((integrable_rexp_neg_mul_sq_norm hb).const_mul c).const_mul (M ^ 2)).mono'
        ((hFh_cont.norm.pow 2).aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (by fun_prop)))
        (.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by dsimp only [c]; positivity)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hbd_f ξ) 2) (by dsimp only [c]; positivity)
    have hint2 : Integrable (fun p : E × E ↦
        h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2)) μP := by
      refine (hh_int.mul_prod hh_int).mono'
        (((hh_int.mul_prod hh_int).aestronglyMeasurable).mul
          (Continuous.aestronglyMeasurable (by fun_prop)))
        (.of_forall fun p ↦ ?_)
      have hp_nn : 0 ≤ h p.1 * h p.2 := mul_nonneg (hh_nn p.1) (hh_nn p.2)
      rw [Real.norm_of_nonneg (mul_nonneg hp_nn (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hp_nn
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le) (sq_nonneg _)))
    rw [← ofReal_integral_eq_lintegral_ofReal (hint1.const_mul _)
        (.of_forall fun _ ↦ by dsimp only [c]; positivity),
      ← ofReal_integral_eq_lintegral_ofReal (hint2.const_mul _)
        (.of_forall fun p ↦ mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (hh_nn p.1) (hh_nn p.2)) (Real.exp_pos _).le)),
      integral_const_mul, integral_const_mul,
      integral_norm_fourier_sq_mul_gaussian hh_int ht0]
  have hmeas_lhs : AEMeasurable
      (Function.uncurry fun (t : ℝ) (ξ : E) ↦
        ENNReal.ofReal (t ^ (a₁ - 1) * (‖Fh ξ‖ ^ 2 *
          ((Real.pi / t) ^ (N / 2) * Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2)))))
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    exact (measurable_fst.pow_const _).mul
      (((hFh_cont.measurable.comp measurable_snd).norm.pow_const 2).mul
        (((measurable_const.div measurable_fst).pow_const _).mul
          (Real.measurable_exp.comp
            (((measurable_const.div measurable_fst).neg).mul
              (measurable_snd.norm.pow_const 2)))))
  have hmeas_rhs : AEMeasurable
      (Function.uncurry fun (t : ℝ) (p : E × E) ↦
        ENNReal.ofReal (t ^ (a₁ - 1) *
          (h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2))))
      ((volume.restrict (Ioi 0)).prod μP) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    exact (measurable_fst.pow_const _).mul
      ((((hh_meas.comp measurable_snd.fst).mul (hh_meas.comp measurable_snd.snd))).mul
        (Real.measurable_exp.comp
          (measurable_fst.neg.mul ((measurable_snd.fst.sub measurable_snd.snd).norm.pow_const 2))))
  have heq_int := setLIntegral_congr_fun (μ := volume) measurableSet_Ioi hstep_t
  rw [lintegral_lintegral_swap hmeas_lhs, lintegral_lintegral_swap hmeas_rhs] at heq_int
  have hzero_ξ : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
  have hlhs_eval :
      (∫⁻ ξ : E, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (a₁ - 1) * (‖Fh ξ‖ ^ 2 *
            ((Real.pi / t) ^ (N / 2) * Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2))))) =
        ENNReal.ofReal (Real.Gamma s * Real.pi ^ (N / 2) * (2 : ℝ) ^ (2 * s)) *
          ∫⁻ ξ : E, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (-(2 * s)) * ‖Fh ξ‖ ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (hzero_ξ.mono fun ξ hξ ↦ ?_)
    dsimp only
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hr_ξ : 0 < Real.pi ^ 2 * ‖ξ‖ ^ 2 :=
      mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hξ_pos)
    have hpull_f : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (a₁ - 1) * (‖Fh ξ‖ ^ 2 *
            ((Real.pi / t) ^ (N / 2) * Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2)))) =
          ENNReal.ofReal (‖Fh ξ‖ ^ 2 * Real.pi ^ (N / 2)) *
            ENNReal.ofReal (t ^ (-s - 1) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) * t⁻¹)) := by
      intro t ht
      have ht0 : 0 < t := ht
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.div_rpow Real.pi_pos.le ht0.le, div_eq_mul_inv (Real.pi ^ (N / 2)),
        ← Real.rpow_neg ht0.le]
      have ht_pow : t ^ (a₁ - 1) * t ^ (-(N / 2)) = t ^ (-s - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; dsimp only [a₁]; ring
      have hexp_eq : -(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2 = -(Real.pi ^ 2 * ‖ξ‖ ^ 2) * t⁻¹ := by ring
      rw [hexp_eq]
      calc t ^ (a₁ - 1) * (‖Fh ξ‖ ^ 2 * (Real.pi ^ (N / 2) * t ^ (-(N / 2)) *
            Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) * t⁻¹)))
          = ‖Fh ξ‖ ^ 2 * Real.pi ^ (N / 2) *
              ((t ^ (a₁ - 1) * t ^ (-(N / 2))) *
                Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) * t⁻¹)) := by ring
        _ = ‖Fh ξ‖ ^ 2 * Real.pi ^ (N / 2) *
              (t ^ (-s - 1) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) * t⁻¹)) := by rw [ht_pow]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpull_f,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_Ioi_inv]
    have hinv_simp : ∀ u ∈ Ioi (0 : ℝ),
        ENNReal.ofReal ((u ^ 2)⁻¹) *
          ENNReal.ofReal ((u⁻¹) ^ (-s - 1) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) * (u⁻¹)⁻¹)) =
          ENNReal.ofReal (u ^ (s - 1) * Real.exp (-((Real.pi ^ 2 * ‖ξ‖ ^ 2) * u))) := by
      intro u hu
      have hu0 : 0 < u := hu
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [inv_inv, Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, neg_sub, sub_neg_eq_add,
        ← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, ← mul_assoc, ← Real.rpow_add hu0]
      congr 2
      · push_cast; ring
      · ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinv_simp,
      setLIntegral_rpow_mul_exp_neg_mul_Ioi hs₀ hr_ξ,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow_ξ : (Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s) =
        (2 : ℝ) ^ (2 * s) * (2 * Real.pi * ‖ξ‖) ^ (-(2 * s)) := by
      have hpξ : 0 < Real.pi * ‖ξ‖ := mul_pos Real.pi_pos hξ_pos
      have hsq : Real.pi ^ 2 * ‖ξ‖ ^ 2 = (Real.pi * ‖ξ‖) ^ (2 : ℕ) := by ring
      rw [hsq, ← Real.rpow_natCast (Real.pi * ‖ξ‖) 2, ← Real.rpow_mul hpξ.le,
        show (2 : ℕ) * (-s) = -(2 * s) by push_cast; ring,
        show 2 * Real.pi * ‖ξ‖ = 2 * (Real.pi * ‖ξ‖) by ring,
        Real.mul_rpow zero_le_two hpξ.le, ← mul_assoc, ← Real.rpow_add zero_lt_two,
        add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hpow_ξ]
    ring
  have hdiag_zero : μP {p : E × E | p.1 = p.2} = 0 := by
    change ((volume : Measure E).prod volume) (Set.diagonal E) = 0
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    simp [Set.preimage]
  have hae_diag : ∀ᵐ p : E × E ∂μP, p.1 ≠ p.2 := compl_mem_ae_iff.mpr hdiag_zero
  have hrhs_eval :
      (∫⁻ p : E × E, (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (a₁ - 1) *
            (h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2)))) ∂μP) =
        ENNReal.ofReal (Real.Gamma a₁) *
          ∫⁻ p : E × E, ENNReal.ofReal (h p.1 * h p.2 / ‖p.1 - p.2‖ ^ (N - 2 * s)) ∂μP := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (hae_diag.mono fun p hp ↦ ?_)
    dsimp only
    have hp_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hp_nn : 0 ≤ h p.1 * h p.2 := mul_nonneg (hh_nn p.1) (hh_nn p.2)
    have hfac : ∀ t : ℝ,
        ENNReal.ofReal (t ^ (a₁ - 1) * (h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2))) =
          ENNReal.ofReal (h p.1 * h p.2) *
            ENNReal.ofReal (t ^ (a₁ - 1) * Real.exp (-(‖p.1 - p.2‖ ^ 2 * t))) := fun t ↦ by
      rw [← ENNReal.ofReal_mul hp_nn]
      congr 1
      rw [show -t * ‖p.1 - p.2‖ ^ 2 = -(‖p.1 - p.2‖ ^ 2 * t) by ring]
      ring
    simp_rw [hfac]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_rpow_mul_exp_neg_mul_Ioi ha₁ (sq_pos_of_pos hp_pos),
      ← ENNReal.ofReal_mul hp_nn, ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos ha₁).le]
    congr 1
    have hr_pow : (‖p.1 - p.2‖ ^ 2) ^ (-a₁) = (‖p.1 - p.2‖ ^ (N - 2 * s))⁻¹ := by
      rw [← Real.rpow_natCast ‖p.1 - p.2‖ 2, ← Real.rpow_mul hp_pos.le,
        show (2 : ℕ) * (-a₁) = -(N - 2 * s) by dsimp only [a₁]; push_cast; ring,
        Real.rpow_neg hp_pos.le]
    rw [hr_pow, div_eq_mul_inv]
    ring
  rw [hlhs_eval, hrhs_eval] at heq_int
  set C₀ : ℝ := Real.Gamma s * Real.pi ^ (N / 2) * (2 : ℝ) ^ (2 * s)
  have hC₀_pos : 0 < C₀ :=
    mul_pos (mul_pos (Real.Gamma_pos_of_pos hs₀) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.rpow_pos_of_pos zero_lt_two _)
  have hmul := congrArg (ENNReal.ofReal C₀⁻¹ * ·) heq_int
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC₀_pos.le),
    inv_mul_cancel₀ hC₀_pos.ne', ENNReal.ofReal_one, one_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC₀_pos.le)] at hmul
  have hrc : C₀⁻¹ * Real.Gamma a₁ = TauCeti.rieszPotentialConst n (2 * s) := by
    rw [TauCeti.rieszPotentialConst_def]
    dsimp only [C₀, a₁, N]
    rw [show (2 * s) / 2 = s by ring, inv_mul_eq_div]
  rw [hrc] at hmul
  exact hmul

end SubordinationND

end TauCeti.RealFracSobolev
