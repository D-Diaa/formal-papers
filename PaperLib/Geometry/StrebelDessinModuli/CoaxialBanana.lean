module

public import PaperLib.Geometry.StrebelDessinModuli.FourPoleStrebel
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.CanonicalModels

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Coaxial Four-Pole Strebel Differential and Explicit Ring-Domain Witness

Under standard Lean axioms, explicit ring-domain witness for the coaxial two-double-zero four-pole
Strebel
differential `fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * w₀)` for `w₀ ∈ [1/2, 1)`.

Using the degree-`2` rational map `R(z) = z (z - 1) / (z - w₀)` and its inverted counterpart
`Q(u) = u (1 - w₀ u) / (1 - u)`, the four ring domains around `{0, 1, w₀, ∞}` are cut out
explicitly by `|R(z)| < 1` and `|Q(u)| < 1` together with the sign of the real part of the
explicit holomorphic branch `coaxialSqrt w₀` of `√((1 + ζ)² - 4 w₀ ζ)` on the open unit disk.

## Main declarations

* `TauCeti.RiemannSurface.coaxialTheta`, `TauCeti.RiemannSurface.coaxialAlpha`,
  `TauCeti.RiemannSurface.coaxialSqrt`: angle, branch point `e^{iθ}`, and positive-real-part
  holomorphic discriminant square root on `Metric.ball 0 1`.
* `TauCeti.RiemannSurface.coaxialR`, `TauCeti.RiemannSurface.coaxialQ`: rational coordinate maps
  pulling back `-(1/(2π))² dζ²/ζ²` to `fourPoleQuadDiff w₀ (2 - 2 w₀)`.
* `TauCeti.RiemannSurface.coaxialRingDomain`, `TauCeti.RiemannSurface.coaxialPhi`,
  `TauCeti.RiemannSurface.coaxialPsi`: explicit disjoint ring-domain biholomorphisms around
  `fourPoleSet w₀`.
* `TauCeti.RiemannSurface.isStrebelOn_coaxialFourPole`: pure-proof under standard Lean axioms of
  `(fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * w₀)).IsStrebelOn (fourPoleSet w₀) (fun _ ↦ 1)` for
  `w₀ ∈ Set.Ico (1 / 2) 1`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

private theorem pi_ne_zero_C' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private theorem coe_eq_coe_iff_eq {z w : ℂ} : ((z : OnePoint ℂ) = (w : OnePoint ℂ)) ↔ z = w :=
  ⟨fun h ↦ by injection h, fun h ↦ by rw [h]⟩

/-! ### Discriminant angle, branch points, and holomorphic square root -/

/-- Critical angle `θ(w₀) = π / 2 - arcsin (2 w₀ - 1) ∈ (0, π / 2]` for `w₀ ∈ [1/2, 1)`. -/
def coaxialTheta (w₀ : ℝ) : ℝ := Real.pi / 2 - Real.arcsin (2 * w₀ - 1)

/-- Upper-half-circle critical value `α(w₀) = exp (i θ(w₀))`. -/
def coaxialAlpha (w₀ : ℝ) : ℂ := Complex.exp (Complex.I * (coaxialTheta w₀ : ℂ))

/-- Definitional formula for `coaxialAlpha`. -/
theorem coaxialAlpha_def (w₀ : ℝ) :
    coaxialAlpha w₀ = Complex.exp (Complex.I * (coaxialTheta w₀ : ℂ)) := rfl

/-- Holomorphic square root `S(ζ) = √((1 + ζ)² - 4 w₀ ζ)` with `Re S(ζ) > 0` on `ball 0 1`. -/
def coaxialSqrt (w₀ : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp ((Complex.log (1 - coaxialAlpha w₀ * ζ) +
    Complex.log (1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ)) / 2)

/-- Rational map `R(z) = z (z - 1) / (z - w₀)`. -/
def coaxialR (w₀ : ℝ) (z : ℂ) : ℂ := z * (z - 1) / (z - (w₀ : ℂ))

/-- Definitional formula for `coaxialR`. -/
theorem coaxialR_def (w₀ : ℝ) (z : ℂ) : coaxialR w₀ z = z * (z - 1) / (z - (w₀ : ℂ)) := rfl

/-- Inverted rational map `Q(u) = u (1 - w₀ u) / (1 - u) = 1 / R(1 / u)`. -/
def coaxialQ (w₀ : ℝ) (u : ℂ) : ℂ := u * (1 - (w₀ : ℂ) * u) / (1 - u)

/-- Evaluation of `coaxialR` at `0`. -/
@[simp] theorem coaxialR_zero (w₀ : ℝ) : coaxialR w₀ 0 = 0 := by simp [coaxialR]

/-- Evaluation of `coaxialR` at `1`. -/
@[simp] theorem coaxialR_one (w₀ : ℝ) : coaxialR w₀ 1 = 0 := by simp [coaxialR]

/-- Evaluation of `coaxialQ` at `0`. -/
@[simp] theorem coaxialQ_zero (w₀ : ℝ) : coaxialQ w₀ 0 = 0 := by simp [coaxialQ]

theorem coaxialTheta_pos {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) : 0 < coaxialTheta w₀ := by
  rw [coaxialTheta]
  linarith [Real.arcsin_lt_pi_div_two.mpr (by linarith [hw.2] : 2 * w₀ - 1 < 1)]

theorem coaxialTheta_le_pi_div_two {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    coaxialTheta w₀ ≤ Real.pi / 2 := by
  rw [coaxialTheta]
  linarith [Real.arcsin_nonneg.mpr (by linarith [hw.1] : 0 ≤ 2 * w₀ - 1)]

theorem coaxialTheta_div_pi {w₀ : ℝ} :
    coaxialTheta w₀ / Real.pi = 1 / 2 - fourBananaArcOffset w₀ := by
  rw [coaxialTheta, fourBananaArcOffset_def, sub_div]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

theorem cos_coaxialTheta {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Real.cos (coaxialTheta w₀) = 2 * w₀ - 1 := by
  rw [coaxialTheta, Real.cos_pi_div_two_sub,
    Real.sin_arcsin (by linarith [hw.1]) (by linarith [hw.2])]

theorem sin_coaxialTheta (w₀ : ℝ) :
    Real.sin (coaxialTheta w₀) = 2 * Real.sqrt (w₀ * (1 - w₀)) := by
  rw [coaxialTheta, Real.sin_pi_div_two_sub, Real.cos_arcsin]
  have h1 : 1 - (2 * w₀ - 1) ^ 2 = 4 * (w₀ * (1 - w₀)) := by ring
  rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem norm_coaxialAlpha (w₀ : ℝ) : ‖coaxialAlpha w₀‖ = 1 := by
  rw [coaxialAlpha, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem coaxialAlpha_mul_conj (w₀ : ℝ) :
    coaxialAlpha w₀ * starRingEnd ℂ (coaxialAlpha w₀) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_coaxialAlpha]; norm_num

theorem coaxialAlpha_add_conj {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    coaxialAlpha w₀ + starRingEnd ℂ (coaxialAlpha w₀) = 2 * (2 * (w₀ : ℂ) - 1) := by
  rw [Complex.add_conj, coaxialAlpha, mul_comm Complex.I, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    cos_coaxialTheta hw]
  push_cast; ring

theorem coaxialAlpha_factor {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) (ζ : ℂ) :
    (1 - coaxialAlpha w₀ * ζ) * (1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ) =
      (1 + ζ) ^ 2 - 4 * (w₀ : ℂ) * ζ := by
  have hsum := coaxialAlpha_add_conj hw
  have hprod := coaxialAlpha_mul_conj w₀
  calc
    (1 - coaxialAlpha w₀ * ζ) * (1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ)
      = 1 - (coaxialAlpha w₀ + starRingEnd ℂ (coaxialAlpha w₀)) * ζ +
          (coaxialAlpha w₀ * starRingEnd ℂ (coaxialAlpha w₀)) * ζ ^ 2 := by ring
    _ = 1 - (2 * (2 * (w₀ : ℂ) - 1)) * ζ + 1 * ζ ^ 2 := by rw [hsum, hprod]
    _ = (1 + ζ) ^ 2 - 4 * (w₀ : ℂ) * ζ := by ring

private theorem one_sub_mul_re_pos {α ζ : ℂ} (hα : ‖α‖ = 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 - α * ζ).re := by
  rw [mem_ball_zero_iff] at hζ
  have hle : (α * ζ).re ≤ ‖α * ζ‖ := Complex.re_le_norm (α * ζ)
  rw [norm_mul, hα, one_mul] at hle
  simp only [Complex.sub_re, Complex.one_re]; linarith

theorem coaxialSqrt_zero (w₀ : ℝ) : coaxialSqrt w₀ 0 = 1 := by
  simp [coaxialSqrt]

theorem coaxialSqrt_sq {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    (coaxialSqrt w₀ ζ) ^ 2 = (1 + ζ) ^ 2 - 4 * (w₀ : ℂ) * ζ := by
  have h1 : 1 - coaxialAlpha w₀ * ζ ≠ 0 := by
    intro h
    have := one_sub_mul_re_pos (norm_coaxialAlpha w₀) hζ
    rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this
  have h2 : 1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ ≠ 0 := by
    intro h
    have hα : ‖starRingEnd ℂ (coaxialAlpha w₀)‖ = 1 := by
      simpa using norm_coaxialAlpha w₀
    have := one_sub_mul_re_pos hα hζ
    rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this
  rw [coaxialSqrt, ← Complex.exp_nat_mul]
  have hmul : (2 : ℕ) * ((Complex.log (1 - coaxialAlpha w₀ * ζ) +
      Complex.log (1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ)) / 2) =
      Complex.log (1 - coaxialAlpha w₀ * ζ) +
        Complex.log (1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ) := by
    push_cast; ring
  rw [hmul, Complex.exp_add, Complex.exp_log h1, Complex.exp_log h2, coaxialAlpha_factor hw]

theorem coaxialSqrt_re_pos (w₀ : ℝ) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    0 < (coaxialSqrt w₀ ζ).re := by
  have hre1 := one_sub_mul_re_pos (norm_coaxialAlpha w₀) hζ
  have hre2 := one_sub_mul_re_pos (by simpa using norm_coaxialAlpha w₀ :
    ‖starRingEnd ℂ (coaxialAlpha w₀)‖ = 1) hζ
  have harg1 : |(1 - coaxialAlpha w₀ * ζ).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)
  have harg2 : |(1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2)
  rw [coaxialSqrt, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : ((Complex.log (1 - coaxialAlpha w₀ * ζ) +
      Complex.log (1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ)) / 2).im =
      ((1 - coaxialAlpha w₀ * ζ).arg + (1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ).arg) / 2 := by
    simp [Complex.log_im]
  rw [him]
  rw [abs_lt] at harg1 harg2
  exact ⟨by linarith, by linarith⟩

theorem coaxialSqrt_ne_zero (w₀ : ℝ) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    coaxialSqrt w₀ ζ ≠ 0 := by
  intro h; have := coaxialSqrt_re_pos w₀ hζ; rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this

theorem differentiableAt_coaxialSqrt (w₀ : ℝ) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (coaxialSqrt w₀) ζ := by
  have h1 : 1 - coaxialAlpha w₀ * ζ ∈ Complex.slitPlane :=
    Or.inl (one_sub_mul_re_pos (norm_coaxialAlpha w₀) hζ)
  have h2 : 1 - starRingEnd ℂ (coaxialAlpha w₀) * ζ ∈ Complex.slitPlane :=
    Or.inl (one_sub_mul_re_pos (by simpa using norm_coaxialAlpha w₀) hζ)
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.log (1 - coaxialAlpha w₀ * z)) ζ :=
    (Complex.differentiableAt_log h1).comp ζ
      ((differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id))
  have hd2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.log (1 - starRingEnd ℂ (coaxialAlpha w₀) * z)) ζ :=
    (Complex.differentiableAt_log h2).comp ζ
      ((differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id))
  exact ((hd1.add hd2).div_const 2).cexp

/-! ### Explicit ring-domain charts around `{0, 1, w₀, ∞}` -/

/-- Open ring domain around pole `0` (`|R(z)| < 1` and `Re (2z - 1 - R(z)) < 0`). -/
def coaxialU0 (w₀ : ℝ) : Set (OnePoint ℂ) :=
  (OnePoint.some : ℂ → OnePoint ℂ) ''
    {z : ℂ | z ≠ (w₀ : ℂ) ∧ ‖coaxialR w₀ z‖ < 1 ∧ (2 * z - 1 - coaxialR w₀ z).re < 0}

/-- Open ring domain around pole `1` (`|R(z)| < 1` and `Re (2z - 1 - R(z)) > 0`). -/
def coaxialU1 (w₀ : ℝ) : Set (OnePoint ℂ) :=
  (OnePoint.some : ℂ → OnePoint ℂ) ''
    {z : ℂ | z ≠ (w₀ : ℂ) ∧ ‖coaxialR w₀ z‖ < 1 ∧ 0 < (2 * z - 1 - coaxialR w₀ z).re}

/-- Open ring domain around pole `w₀` (`|Q(u)| < 1` and `Re (2 w₀ u - 1 - Q(u)) > 0`). -/
def coaxialUW (w₀ : ℝ) : Set (OnePoint ℂ) :=
  invChart.symm ''
    {u : ℂ | u ≠ 1 ∧ ‖coaxialQ w₀ u‖ < 1 ∧ 0 < (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u).re}

/-- Open ring domain around pole `∞` (`|Q(u)| < 1` and `Re (2 w₀ u - 1 - Q(u)) < 0`). -/
def coaxialUInf (w₀ : ℝ) : Set (OnePoint ℂ) :=
  invChart.symm ''
    {u : ℂ | u ≠ 1 ∧ ‖coaxialQ w₀ u‖ < 1 ∧ (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u).re < 0}

/-- Explicit coordinate map `𝔻 → U₀` for the ring domain around pole `0`. -/
def coaxialPhi0 (w₀ : ℝ) (ζ : ℂ) : OnePoint ℂ := (((1 + ζ - coaxialSqrt w₀ ζ) / 2 : ℂ) : OnePoint ℂ)

/-- Explicit coordinate map `𝔻 → U₁` for the ring domain around pole `1`. -/
def coaxialPhi1 (w₀ : ℝ) (ζ : ℂ) : OnePoint ℂ := (((1 + ζ + coaxialSqrt w₀ ζ) / 2 : ℂ) : OnePoint ℂ)

/-- Explicit coordinate map `𝔻 → U_{w₀}` for the ring domain around pole `w₀`. -/
def coaxialPhiW (w₀ : ℝ) (ζ : ℂ) : OnePoint ℂ :=
  invChart.symm ((1 + ζ + coaxialSqrt w₀ ζ) / (2 * (w₀ : ℂ)))

/-- Explicit coordinate map `𝔻 → U_∞` for the ring domain around pole `∞`. -/
def coaxialPhiInf (w₀ : ℝ) (ζ : ℂ) : OnePoint ℂ :=
  invChart.symm ((1 + ζ - coaxialSqrt w₀ ζ) / (2 * (w₀ : ℂ)))

/-- Explicit inverse coordinate map `U_p → 𝔻` for the finite poles `0` and `1`. -/
def coaxialPsiFinite (w₀ : ℝ) (x : OnePoint ℂ) : ℂ := coaxialR w₀ (affineChart x)

/-- Definitional formula for `coaxialPsiFinite`. -/
theorem coaxialPsiFinite_def (w₀ : ℝ) (x : OnePoint ℂ) :
    coaxialPsiFinite w₀ x = coaxialR w₀ (affineChart x) := rfl

/-- Explicit inverse coordinate map `U_p → 𝔻` for the poles `w₀` and `∞`. -/
def coaxialPsiInv (w₀ : ℝ) (x : OnePoint ℂ) : ℂ := coaxialQ w₀ (invChart x)

private theorem isOpen_coaxialU0 (w₀ : ℝ) : IsOpen (coaxialU0 w₀) := by
  have hsub : IsOpen {z : ℂ | z ≠ (w₀ : ℂ) ∧ ‖coaxialR w₀ z‖ < 1 ∧
      (2 * z - 1 - coaxialR w₀ z).re < 0} := by
    have hcont : ContinuousOn (coaxialR w₀) ({(w₀ : ℂ)}ᶜ) := by
      refine (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).div
        (continuousOn_id.sub continuousOn_const) fun z hz ↦ sub_ne_zero.mpr hz
    have h1 : IsOpen ({(w₀ : ℂ)}ᶜ ∩ (fun z ↦ ‖coaxialR w₀ z‖) ⁻¹' Iio 1) :=
      (continuous_norm.comp_continuousOn hcont).isOpen_inter_preimage isOpen_ne isOpen_Iio
    have h2 : IsOpen ({(w₀ : ℂ)}ᶜ ∩ (fun z ↦ (2 * z - 1 - coaxialR w₀ z).re) ⁻¹' Iio 0) := by
      have hc2 : ContinuousOn (fun z ↦ (2 * z - 1 - coaxialR w₀ z).re) ({(w₀ : ℂ)}ᶜ) :=
        Complex.continuous_re.comp_continuousOn
          (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sub hcont)
      exact hc2.isOpen_inter_preimage isOpen_ne isOpen_Iio
    convert h1.inter h2 using 1
    ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff,
      mem_preimage, mem_Iio]; tauto
  have himg : (OnePoint.some : ℂ → OnePoint ℂ) = affineChart.symm :=
    funext fun z ↦ (OnePoint.affineChart_symm_apply z).symm
  rw [coaxialU0, himg]
  exact affineChart.symm.isOpen_image_of_subset_source hsub (by simp)

private theorem isOpen_coaxialU1 (w₀ : ℝ) : IsOpen (coaxialU1 w₀) := by
  have hsub : IsOpen {z : ℂ | z ≠ (w₀ : ℂ) ∧ ‖coaxialR w₀ z‖ < 1 ∧
      0 < (2 * z - 1 - coaxialR w₀ z).re} := by
    have hcont : ContinuousOn (coaxialR w₀) ({(w₀ : ℂ)}ᶜ) := by
      refine (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).div
        (continuousOn_id.sub continuousOn_const) fun z hz ↦ sub_ne_zero.mpr hz
    have h1 : IsOpen ({(w₀ : ℂ)}ᶜ ∩ (fun z ↦ ‖coaxialR w₀ z‖) ⁻¹' Iio 1) :=
      (continuous_norm.comp_continuousOn hcont).isOpen_inter_preimage isOpen_ne isOpen_Iio
    have h2 : IsOpen ({(w₀ : ℂ)}ᶜ ∩ (fun z ↦ (2 * z - 1 - coaxialR w₀ z).re) ⁻¹' Ioi 0) := by
      have hc2 : ContinuousOn (fun z ↦ (2 * z - 1 - coaxialR w₀ z).re) ({(w₀ : ℂ)}ᶜ) :=
        Complex.continuous_re.comp_continuousOn
          (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sub hcont)
      exact hc2.isOpen_inter_preimage isOpen_ne isOpen_Ioi
    convert h1.inter h2 using 1
    ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff,
      mem_preimage, mem_Iio, mem_Ioi]; tauto
  have himg : (OnePoint.some : ℂ → OnePoint ℂ) = affineChart.symm :=
    funext fun z ↦ (OnePoint.affineChart_symm_apply z).symm
  rw [coaxialU1, himg]
  exact affineChart.symm.isOpen_image_of_subset_source hsub (by simp)

private theorem isOpen_coaxialUW (w₀ : ℝ) : IsOpen (coaxialUW w₀) := by
  have hsub : IsOpen {u : ℂ | u ≠ 1 ∧ ‖coaxialQ w₀ u‖ < 1 ∧
      0 < (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u).re} := by
    have hcont : ContinuousOn (coaxialQ w₀) ({(1 : ℂ)}ᶜ) := by
      refine (continuousOn_id.mul (continuousOn_const.sub
        (continuousOn_const.mul continuousOn_id))).div
        (continuousOn_const.sub continuousOn_id) fun u hu ↦ sub_ne_zero.mpr (Ne.symm hu)
    have h1 : IsOpen ({(1 : ℂ)}ᶜ ∩ (fun u ↦ ‖coaxialQ w₀ u‖) ⁻¹' Iio 1) :=
      (continuous_norm.comp_continuousOn hcont).isOpen_inter_preimage isOpen_ne isOpen_Iio
    have h2 : IsOpen ({(1 : ℂ)}ᶜ ∩
        (fun u ↦ (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u).re) ⁻¹' Ioi 0) := by
      have hc2 : ContinuousOn (fun u ↦ (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u).re) ({(1 : ℂ)}ᶜ) :=
        Complex.continuous_re.comp_continuousOn
          (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sub hcont)
      exact hc2.isOpen_inter_preimage isOpen_ne isOpen_Ioi
    convert h1.inter h2 using 1
    ext u; simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff,
      mem_preimage, mem_Iio, mem_Ioi]; tauto
  exact invChart.symm.isOpen_image_of_subset_source hsub (by simp)

private theorem isOpen_coaxialUInf (w₀ : ℝ) : IsOpen (coaxialUInf w₀) := by
  have hsub : IsOpen {u : ℂ | u ≠ 1 ∧ ‖coaxialQ w₀ u‖ < 1 ∧
      (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u).re < 0} := by
    have hcont : ContinuousOn (coaxialQ w₀) ({(1 : ℂ)}ᶜ) := by
      refine (continuousOn_id.mul (continuousOn_const.sub
        (continuousOn_const.mul continuousOn_id))).div
        (continuousOn_const.sub continuousOn_id) fun u hu ↦ sub_ne_zero.mpr (Ne.symm hu)
    have h1 : IsOpen ({(1 : ℂ)}ᶜ ∩ (fun u ↦ ‖coaxialQ w₀ u‖) ⁻¹' Iio 1) :=
      (continuous_norm.comp_continuousOn hcont).isOpen_inter_preimage isOpen_ne isOpen_Iio
    have h2 : IsOpen ({(1 : ℂ)}ᶜ ∩
        (fun u ↦ (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u).re) ⁻¹' Iio 0) := by
      have hc2 : ContinuousOn (fun u ↦ (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u).re) ({(1 : ℂ)}ᶜ) :=
        Complex.continuous_re.comp_continuousOn
          (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sub hcont)
      exact hc2.isOpen_inter_preimage isOpen_ne isOpen_Iio
    convert h1.inter h2 using 1
    ext u; simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff,
      mem_preimage, mem_Iio]; tauto
  exact invChart.symm.isOpen_image_of_subset_source hsub (by simp)

private theorem coaxialR_mul_coaxialQ {w₀ : ℝ} {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hzw : z ≠ (w₀ : ℂ)) : coaxialR w₀ z * coaxialQ w₀ z⁻¹ = 1 := by
  rw [coaxialR, coaxialQ]
  have h1 : 1 - z⁻¹ ≠ 0 := fun h ↦ hz1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  field_simp [hz0, sub_ne_zero.mpr hz1, sub_ne_zero.mpr hzw, h1]

private theorem coaxialR_root_eq {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) {ζ z : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) (hz : z = (1 + ζ - coaxialSqrt w₀ ζ) / 2 ∨
      z = (1 + ζ + coaxialSqrt w₀ ζ) / 2) :
    z ≠ (w₀ : ℂ) ∧ coaxialR w₀ z = ζ := by
  have hsq : z ^ 2 - (1 + ζ) * z + (w₀ : ℂ) * ζ = 0 := by
    have hS := coaxialSqrt_sq hw hζ
    rcases hz with rfl | rfl <;> linear_combination hS / 4
  have hzw : z ≠ (w₀ : ℂ) := by
    intro h
    rw [h] at hsq
    have h0 : (w₀ : ℂ) * ((w₀ : ℂ) - 1) = 0 := by linear_combination hsq
    have hw0 : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
    have hw1 : (w₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hw.2.ne)
    exact mul_ne_zero hw0 hw1 h0
  refine ⟨hzw, ?_⟩
  rw [coaxialR, div_eq_iff (sub_ne_zero.mpr hzw)]
  linear_combination hsq

private theorem coaxialQ_root_eq {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) {ζ u : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1)
    (hu : u = (1 + ζ - coaxialSqrt w₀ ζ) / (2 * (w₀ : ℂ)) ∨
      u = (1 + ζ + coaxialSqrt w₀ ζ) / (2 * (w₀ : ℂ))) :
    u ≠ 1 ∧ coaxialQ w₀ u = ζ := by
  have hw0 : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
  have hsq : (w₀ : ℂ) * u ^ 2 - (1 + ζ) * u + ζ = 0 := by
    have hS := coaxialSqrt_sq hw hζ
    rcases hu with rfl | rfl <;> (field_simp [hw0]; linear_combination hS)
  have hu1 : u ≠ 1 := by
    intro h
    rw [h] at hsq
    have h0 : (w₀ : ℂ) - 1 = 0 := by linear_combination hsq
    exact sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hw.2.ne) h0
  refine ⟨hu1, ?_⟩
  rw [coaxialQ, div_eq_iff (sub_ne_zero.mpr (Ne.symm hu1))]
  linear_combination -hsq

private theorem coeff_coaxial_affineChart {w₀ : ℝ} {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hzw : z ≠ (w₀ : ℂ)) :
    (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).coeff affineChart z =
      -(((1 : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) *
        (deriv (coaxialR w₀) z / coaxialR w₀ z) ^ 2 := by
  have hderiv : HasDerivAt (coaxialR w₀)
      ((z ^ 2 - 2 * (w₀ : ℂ) * z + (w₀ : ℂ)) / (z - (w₀ : ℂ)) ^ 2) z := by
    have h1 : HasDerivAt (fun x : ℂ ↦ x * (x - 1)) (1 * (z - 1) + z * 1) z :=
      (hasDerivAt_id z).mul ((hasDerivAt_id z).sub_const 1)
    have h2 : HasDerivAt (fun x : ℂ ↦ x - (w₀ : ℂ)) 1 z := (hasDerivAt_id z).sub_const (w₀ : ℂ)
    have hdiv := h1.div h2 (sub_ne_zero.mpr hzw)
    have hfun : ((fun x : ℂ ↦ x * (x - 1)) / fun x : ℂ ↦ x - (w₀ : ℂ)) = coaxialR w₀ :=
      funext fun _ ↦ rfl
    rw [hfun] at hdiv
    convert hdiv using 1; ring
  rw [hderiv.deriv, coeff_fourPoleQuadDiff_affineChart, coaxialR]
  have hnum : (fourPoleNumerator (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).eval z =
      (z ^ 2 - 2 * (w₀ : ℂ) * z + (w₀ : ℂ)) ^ 2 := by
    rw [fourPoleNumerator_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_ofNat]; ring
  rw [hnum]
  field_simp [hz0, sub_ne_zero.mpr hz1, sub_ne_zero.mpr hzw, pi_ne_zero_C']
  ring

private theorem coeff_coaxial_invChart {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) {u : ℂ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (huw : 1 - (w₀ : ℂ) * u ≠ 0) :
    (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).coeff invChart u =
      -(((1 : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) *
        (deriv (coaxialQ w₀) u / coaxialQ w₀ u) ^ 2 := by
  have hderiv : HasDerivAt (coaxialQ w₀)
      ((1 - 2 * (w₀ : ℂ) * u + (w₀ : ℂ) * u ^ 2) / (1 - u) ^ 2) u := by
    have h1a : HasDerivAt (fun x : ℂ ↦ 1 - (w₀ : ℂ) * x) (-(w₀ : ℂ)) u := by
      have hmul : HasDerivAt (fun x : ℂ ↦ (w₀ : ℂ) * x) ((w₀ : ℂ) * 1) u :=
        (hasDerivAt_id u).const_mul (w₀ : ℂ)
      simpa using hmul.const_sub (1 : ℂ)
    have h1 : HasDerivAt (fun x : ℂ ↦ x * (1 - (w₀ : ℂ) * x))
        (1 * (1 - (w₀ : ℂ) * u) + u * (-(w₀ : ℂ))) u :=
      (hasDerivAt_id u).mul h1a
    have h2 : HasDerivAt (fun x : ℂ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℂ)
    have hdiv := h1.div h2 (sub_ne_zero.mpr (Ne.symm hu1))
    have hfun : ((fun x : ℂ ↦ x * (1 - (w₀ : ℂ) * x)) / fun x : ℂ ↦ 1 - x) = coaxialQ w₀ :=
      funext fun _ ↦ rfl
    rw [hfun] at hdiv
    convert hdiv using 1; ring
  rw [hderiv.deriv, coeff_invChart_of_affineChart _ hu0, coeff_fourPoleQuadDiff_affineChart,
    coaxialQ]
  have hnum : (fourPoleNumerator (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).eval u⁻¹ =
      ((u⁻¹) ^ 2 - 2 * (w₀ : ℂ) * u⁻¹ + (w₀ : ℂ)) ^ 2 := by
    rw [fourPoleNumerator_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_ofNat]; ring
  rw [hnum]
  have h1' : u⁻¹ - 1 ≠ 0 := fun h ↦ hu1 (inv_eq_one.mp (sub_eq_zero.mp h))
  have h2' : u⁻¹ - (w₀ : ℂ) ≠ 0 := fun h ↦ huw (by
    have h' := congrArg (· * u) (sub_eq_zero.mp h)
    rw [inv_mul_cancel₀ hu0] at h'
    exact sub_eq_zero.mpr h')
  have hw0 : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
  field_simp [hu0, sub_ne_zero.mpr (Ne.symm hu1), huw, h1', h2', hw0, pi_ne_zero_C']
  ring

private theorem pullback_coeff_of_coaxialR {w₀ : ℝ}
    {f : ℂ → ℂ} {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ (w₀ : ℂ) ∧ coaxialR w₀ (f z) = z) :
    ((fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).pullback
        (fun z ↦ (f z : OnePoint ℂ))).coeff (OpenPartialHomeomorph.refl ℂ) ζ =
      -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / ζ ^ 2 := by
  have hζball : ζ ∈ Metric.ball (0 : ℂ) 1 := hζ.1
  have hζ0 : ζ ≠ 0 := hζ.2
  have hfz := hf_eq ζ hζball
  have hf0 : f ζ ≠ 0 := fun h ↦ hζ0 (by rw [← hfz.2, h, coaxialR]; simp)
  have hf1 : f ζ ≠ 1 := fun h ↦ hζ0 (by rw [← hfz.2, h, coaxialR]; simp)
  have hf_da : DifferentiableAt ℂ f ζ :=
    (hf_diff ζ hζball).differentiableAt (Metric.isOpen_ball.mem_nhds hζball)
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : OnePoint ℂ)) ζ :=
    (OnePoint.contMDiff_coe.mdifferentiable (by simp) (f ζ)).comp ζ hf_da.mdifferentiableAt
  have hpb := (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).coeff_pullback
    (φ := fun z ↦ (f z : OnePoint ℂ)) (e := OpenPartialHomeomorph.refl ℂ) (d := affineChart)
    (chart_mem_maximalAtlas ζ) affineChart_mem_maxAtlas
    (mem_univ ζ) (by simp) hmd
  have hcomp : ((affineChart ∘ fun z ↦ (f z : OnePoint ℂ)) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =
      f := funext fun z ↦ OnePoint.affineChart_coe (f z)
  rw [hcomp] at hpb
  simp only [OpenPartialHomeomorph.refl_apply, id_eq, OnePoint.affineChart_coe] at hpb
  have hR_da : DifferentiableAt ℂ (coaxialR w₀) (f ζ) :=
    (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).div
      (differentiableAt_id.sub (differentiableAt_const (w₀ : ℂ))) (sub_ne_zero.mpr hfz.1)
  have hchain : deriv (coaxialR w₀) (f ζ) * deriv f ζ = 1 := by
    have hev : (coaxialR w₀ ∘ f) =ᶠ[𝓝 ζ] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hζball] with z hz
      exact (hf_eq z hz).2
    have hd := hev.deriv_eq
    rw [deriv_comp ζ hR_da hf_da, deriv_id'] at hd
    exact hd
  rw [hpb, coeff_coaxial_affineChart hf0 hf1 hfz.1, hfz.2]
  calc
    -(((1 : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) * (deriv (coaxialR w₀) (f ζ) / ζ) ^ 2 *
        deriv f ζ ^ 2
      = -(((1 : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) *
          ((deriv (coaxialR w₀) (f ζ) * deriv f ζ) ^ 2 / ζ ^ 2) := by ring
    _ = -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / ζ ^ 2 := by rw [hchain]; ring

private theorem pullback_coeff_of_coaxialQ {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1)
    {g : ℂ → ℂ} {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 1 ∧ coaxialQ w₀ (g z) = z) :
    ((fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).pullback
        (fun z ↦ invChart.symm (g z))).coeff (OpenPartialHomeomorph.refl ℂ) ζ =
      -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / ζ ^ 2 := by
  have hζball : ζ ∈ Metric.ball (0 : ℂ) 1 := hζ.1
  have hζ0 : ζ ≠ 0 := hζ.2
  have hgz := hg_eq ζ hζball
  have hg0 : g ζ ≠ 0 := fun h ↦ hζ0 (by rw [← hgz.2, h, coaxialQ]; simp)
  have hgw : 1 - (w₀ : ℂ) * g ζ ≠ 0 := fun h ↦ hζ0 (by rw [← hgz.2, coaxialQ, h]; simp)
  have hg_da : DifferentiableAt ℂ g ζ :=
    (hg_diff ζ hζball).differentiableAt (Metric.isOpen_ball.mem_nhds hζball)
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ invChart.symm (g z)) ζ :=
    (OnePoint.contMDiff_invChart_symm.mdifferentiable (by simp) (g ζ)).comp ζ
      hg_da.mdifferentiableAt
  have hpb := (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).coeff_pullback
    (φ := fun z ↦ invChart.symm (g z)) (e := OpenPartialHomeomorph.refl ℂ) (d := invChart)
    (chart_mem_maximalAtlas ζ) invChart_mem_maxAtlas
    (mem_univ ζ) (invChart.map_target (by simp)) hmd
  have hcomp : ((invChart ∘ fun z ↦ invChart.symm (g z)) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =
      g := funext fun z ↦ invChart.right_inv (by simp)
  rw [hcomp, invChart.right_inv (by simp)] at hpb
  simp only [OpenPartialHomeomorph.refl_apply, id_eq] at hpb
  have hQ_da : DifferentiableAt ℂ (coaxialQ w₀) (g ζ) :=
    (differentiableAt_id.mul ((differentiableAt_const 1).sub
      ((differentiableAt_const (w₀ : ℂ)).mul differentiableAt_id))).div
      ((differentiableAt_const 1).sub differentiableAt_id) (sub_ne_zero.mpr (Ne.symm hgz.1))
  have hchain : deriv (coaxialQ w₀) (g ζ) * deriv g ζ = 1 := by
    have hev : (coaxialQ w₀ ∘ g) =ᶠ[𝓝 ζ] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hζball] with z hz
      exact (hg_eq z hz).2
    have hd := hev.deriv_eq
    rw [deriv_comp ζ hQ_da hg_da, deriv_id'] at hd
    exact hd
  rw [hpb, coeff_coaxial_invChart hw hg0 hgz.1 hgw, hgz.2]
  calc
    -(((1 : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) * (deriv (coaxialQ w₀) (g ζ) / ζ) ^ 2 *
        deriv g ζ ^ 2
      = -(((1 : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) *
          ((deriv (coaxialQ w₀) (g ζ) * deriv g ζ) ^ 2 / ζ ^ 2) := by ring
    _ = -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / ζ ^ 2 := by rw [hchain]; ring

/-- Complement of the union of the four coaxial ring domains: the critical circle `{|R(z)| = 1}`. -/
theorem coaxial_compl_union {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (coaxialU0 w₀ ∪ coaxialU1 w₀ ∪ coaxialUW w₀ ∪ coaxialUInf w₀)ᶜ =
      (OnePoint.some : ℂ → OnePoint ℂ) '' {z : ℂ | z ≠ (w₀ : ℂ) ∧ ‖coaxialR w₀ z‖ = 1} := by
  have hw0 : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
  have hw1 : (w₀ : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hw.2.ne
  ext x
  simp only [mem_compl_iff, mem_union, mem_image, mem_ofPred_eq]
  constructor
  · intro hx
    induction x using OnePoint.rec with
    | infty =>
      exfalso; apply hx; right
      refine ⟨0, ⟨by norm_num, ?_, ?_⟩, OnePoint.invChart_symm_zero⟩
      · simp [coaxialQ]
      · simp [coaxialQ]
    | coe z =>
      have hz0 : z ≠ 0 := by
        intro h; subst h; apply hx; left; left; left
        refine ⟨0, ⟨hw0.symm, ?_, ?_⟩, rfl⟩
        · simp [coaxialR]
        · simp [coaxialR]
      have hz1 : z ≠ 1 := by
        intro h; subst h; apply hx; left; left; right
        refine ⟨1, ⟨hw1.symm, ?_, ?_⟩, rfl⟩
        · simp [coaxialR]
        · simp [coaxialR]
      have hzw : z ≠ (w₀ : ℂ) := by
        intro h; subst h; apply hx; left; right
        refine ⟨(w₀ : ℂ)⁻¹, ⟨?_, ?_, ?_⟩, ?_⟩
        · exact fun h' ↦ hw1 (inv_eq_one.mp h')
        · simp [coaxialQ, mul_inv_cancel₀ hw0]
        · rw [coaxialQ, mul_inv_cancel₀ hw0]
          simp [mul_assoc, mul_inv_cancel₀ hw0]
        · rw [OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hw0), inv_inv]
      refine ⟨z, ⟨hzw, ?_⟩, rfl⟩
      rcases lt_trichotomy ‖coaxialR w₀ z‖ 1 with hlt | heq | hgt
      · exfalso
        have hζ : coaxialR w₀ z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
        have hsq : (2 * z - 1 - coaxialR w₀ z) ^ 2 = (coaxialSqrt w₀ (coaxialR w₀ z)) ^ 2 := by
          rw [coaxialSqrt_sq hw hζ]
          have hRz : z * (z - 1) = coaxialR w₀ z * (z - (w₀ : ℂ)) := by
            rw [coaxialR, div_mul_cancel₀ _ (sub_ne_zero.mpr hzw)]
          linear_combination 4 * hRz
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · apply hx; left; left; right
          exact ⟨z, ⟨hzw, hlt, hpos ▸ coaxialSqrt_re_pos w₀ hζ⟩, rfl⟩
        · apply hx; left; left; left
          refine ⟨z, ⟨hzw, hlt, ?_⟩, rfl⟩
          rw [hneg, Complex.neg_re]; linarith [coaxialSqrt_re_pos w₀ hζ]
      · exact heq
      · exfalso
        have hu1 : z⁻¹ ≠ 1 := fun h ↦ hz1 (inv_eq_one.mp h)
        have hRQ := coaxialR_mul_coaxialQ hz0 hz1 hzw
        have hQlt : ‖coaxialQ w₀ z⁻¹‖ < 1 := by
          have hnorm := congrArg norm hRQ
          rw [norm_mul, norm_one] at hnorm
          have hpos : 0 < ‖coaxialR w₀ z‖ := by linarith
          nlinarith
        have hζ : coaxialQ w₀ z⁻¹ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hQlt
        have hsq : (2 * (w₀ : ℂ) * z⁻¹ - 1 - coaxialQ w₀ z⁻¹) ^ 2 =
            (coaxialSqrt w₀ (coaxialQ w₀ z⁻¹)) ^ 2 := by
          rw [coaxialSqrt_sq hw hζ]
          have hQu : z⁻¹ * (1 - (w₀ : ℂ) * z⁻¹) = coaxialQ w₀ z⁻¹ * (1 - z⁻¹) := by
            rw [coaxialQ, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hu1))]
          linear_combination -4 * (w₀ : ℂ) * hQu
        have hinv : invChart.symm z⁻¹ = (z : OnePoint ℂ) := by
          rw [OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hz0), inv_inv]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · apply hx; left; right
          exact ⟨z⁻¹, ⟨hu1, hQlt, hpos ▸ coaxialSqrt_re_pos w₀ hζ⟩, hinv⟩
        · apply hx; right
          refine ⟨z⁻¹, ⟨hu1, hQlt, ?_⟩, hinv⟩
          rw [hneg, Complex.neg_re]; linarith [coaxialSqrt_re_pos w₀ hζ]
  · rintro ⟨z, ⟨hzw, hnorm⟩, rfl⟩ hx
    have hz0 : z ≠ 0 := fun h ↦ by subst h; simp [coaxialR] at hnorm
    have hz1 : z ≠ 1 := fun h ↦ by subst h; simp [coaxialR] at hnorm
    rcases hx with ((⟨z', hz', hzz⟩ | ⟨z', hz', hzz⟩) | ⟨u, hu, huz⟩) | ⟨u, hu, huz⟩
    · have := coe_eq_coe_iff_eq.mp hzz; subst this; linarith [hz'.2.1]
    · have := coe_eq_coe_iff_eq.mp hzz; subst this; linarith [hz'.2.1]
    · have hu0 : u ≠ 0 := by
        intro h; subst h; rw [OnePoint.invChart_symm_zero] at huz
        exact OnePoint.infty_ne_coe z huz
      rw [OnePoint.invChart_symm_of_ne_zero hu0] at huz
      have huinv : u = z⁻¹ := by rw [← coe_eq_coe_iff_eq.mp huz, inv_inv]
      rw [huinv] at hu
      have hmul := congrArg norm (coaxialR_mul_coaxialQ hz0 hz1 hzw)
      rw [norm_mul, hnorm, one_mul, norm_one] at hmul
      linarith [hu.2.1]
    · have hu0 : u ≠ 0 := by
        intro h; subst h; rw [OnePoint.invChart_symm_zero] at huz
        exact OnePoint.infty_ne_coe z huz
      rw [OnePoint.invChart_symm_of_ne_zero hu0] at huz
      have huinv : u = z⁻¹ := by rw [← coe_eq_coe_iff_eq.mp huz, inv_inv]
      rw [huinv] at hu
      have hmul := congrArg norm (coaxialR_mul_coaxialQ hz0 hz1 hzw)
      rw [norm_mul, hnorm, one_mul, norm_one] at hmul
      linarith [hu.2.1]

private theorem dense_coaxial_union {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Dense (coaxialU0 w₀ ∪ coaxialU1 w₀ ∪ coaxialUW w₀ ∪ coaxialUInf w₀) := by
  rw [dense_iff_inter_open]
  intro V hVo hVne
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hsub : V ⊆ (coaxialU0 w₀ ∪ coaxialU1 w₀ ∪ coaxialUW w₀ ∪ coaxialUInf w₀)ᶜ :=
    Set.disjoint_iff_inter_eq_empty.mpr hdisj |>.subset_compl_right
  rw [coaxial_compl_union hw] at hsub
  obtain ⟨x₀, hx₀V⟩ := hVne
  obtain ⟨z₀, ⟨hz₀w, _⟩, rfl⟩ := hsub hx₀V
  have hpre : IsOpen ((OnePoint.some : ℂ → OnePoint ℂ) ⁻¹' V) :=
    hVo.preimage OnePoint.continuous_coe
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre z₀ hx₀V
  have hball_eq : ∀ z ∈ Metric.ball z₀ r, z ≠ (w₀ : ℂ) ∧ ‖coaxialR w₀ z‖ = 1 := fun z hz ↦ by
    obtain ⟨z', hz', hzz⟩ := hsub (hball hz)
    rwa [← coe_eq_coe_iff_eq.mp hzz]
  have hdiff : DiffContOnCl ℂ (coaxialR w₀) (Metric.ball z₀ (r / 2)) := by
    have hsub' : Metric.closedBall z₀ (r / 2) ⊆ Metric.ball z₀ r :=
      Metric.closedBall_subset_ball (by linarith)
    refine DifferentiableOn.diffContOnCl (s := Metric.ball z₀ (r / 2)) ?_
    rw [closure_ball z₀ (by linarith)]
    intro z hz
    have hzw := (hball_eq z (hsub' hz)).1
    exact (((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).div
      (differentiableAt_id.sub (differentiableAt_const (w₀ : ℂ)))
      (sub_ne_zero.mpr hzw))).differentiableWithinAt
  have hconst : EqOn (coaxialR w₀) (fun _ ↦ coaxialR w₀ z₀) (Metric.ball z₀ (r / 2)) := by
    refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball z₀ (r / 2)).isPreconnected
      Metric.isOpen_ball hdiff.differentiableOn (Metric.mem_ball_self (by linarith)) ?_
    intro z hz
    have h1 := (hball_eq z (Metric.ball_subset_ball (by linarith) hz)).2
    have h2 := (hball_eq z₀ (Metric.mem_ball_self hr)).2
    change ‖coaxialR w₀ z‖ ≤ ‖coaxialR w₀ z₀‖
    rw [h1, h2]
  let c := coaxialR w₀ z₀
  let P : Polynomial ℂ :=
    Polynomial.X * (Polynomial.X - 1) - Polynomial.C c * (Polynomial.X - Polynomial.C (w₀ : ℂ))
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff 2) h0
    have hdeg : P = Polynomial.X ^ 2 + Polynomial.C (-1 - c) * Polynomial.X +
        Polynomial.C (c * (w₀ : ℂ)) := by
      dsimp only [P]; simp only [map_sub, map_mul, map_neg, map_one]; ring
    rw [hdeg, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
    norm_num at hcoeff
  have hinf : (Metric.ball z₀ (r / 2)).Infinite := by
    have hinj : Function.Injective (fun t : ℝ ↦ z₀ + (t : ℂ)) :=
      fun _ _ h ↦ Complex.ofReal_injective (add_left_cancel h)
    refine ((Ioo_infinite (by linarith : (0 : ℝ) < r / 2)).image hinj.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hroots : Metric.ball z₀ (r / 2) ⊆ (P.roots.toFinset : Set ℂ) := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    have hzw := (hball_eq z (Metric.ball_subset_ball (by linarith) hz)).1
    have hRz : coaxialR w₀ z = c := hconst hz
    rw [coaxialR, div_eq_iff (sub_ne_zero.mpr hzw)] at hRz
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]
    linear_combination hRz
  exact hinf (P.roots.toFinset.finite_toSet.subset hroots)

/-- Indexed coaxial ring domain `U p` for `p : fourPoleSet w₀`. -/
def coaxialRingDomain (w₀ : ℝ) (p : fourPoleSet (w₀ : ℂ)) : Set (OnePoint ℂ) := by
  classical
  exact if p.1 = ((0 : ℂ) : OnePoint ℂ) then coaxialU0 w₀
    else if p.1 = ((1 : ℂ) : OnePoint ℂ) then coaxialU1 w₀
    else if p.1 = ((w₀ : ℂ) : OnePoint ℂ) then coaxialUW w₀
    else coaxialUInf w₀

/-- Indexed coaxial ring map `φ p : 𝔻 → U p` for `p : fourPoleSet w₀`. -/
def coaxialPhi (w₀ : ℝ) (p : fourPoleSet (w₀ : ℂ)) : ℂ → OnePoint ℂ := by
  classical
  exact if p.1 = ((0 : ℂ) : OnePoint ℂ) then coaxialPhi0 w₀
    else if p.1 = ((1 : ℂ) : OnePoint ℂ) then coaxialPhi1 w₀
    else if p.1 = ((w₀ : ℂ) : OnePoint ℂ) then coaxialPhiW w₀
    else coaxialPhiInf w₀

/-- Indexed coaxial inverse map `ψ p : U p → 𝔻` for `p : fourPoleSet w₀`. -/
def coaxialPsi (w₀ : ℝ) (p : fourPoleSet (w₀ : ℂ)) : OnePoint ℂ → ℂ := by
  classical
  exact if p.1 = ((0 : ℂ) : OnePoint ℂ) then coaxialPsiFinite w₀
    else if p.1 = ((1 : ℂ) : OnePoint ℂ) then coaxialPsiFinite w₀
    else coaxialPsiInv w₀

/-- At the pole `0`, `coaxialPsi` agrees with `coaxialPsiFinite`. -/
theorem coaxialPsi_of_eq_zero (w₀ : ℝ) (p : fourPoleSet (w₀ : ℂ))
    (hp : p.1 = ((0 : ℂ) : OnePoint ℂ)) : coaxialPsi w₀ p = coaxialPsiFinite w₀ := by
  classical
  simp [coaxialPsi, hp]

private theorem disjoint_coaxial_finite_inv (w₀ : ℝ)
    {S : Set (OnePoint ℂ)} {T : Set (OnePoint ℂ)}
    (hS : S ⊆ (OnePoint.some : ℂ → OnePoint ℂ) '' {z : ℂ | z ≠ (w₀ : ℂ) ∧ ‖coaxialR w₀ z‖ < 1})
    (hT : T ⊆ invChart.symm '' {u : ℂ | u ≠ 1 ∧ ‖coaxialQ w₀ u‖ < 1}) :
    Disjoint S T := by
  rw [Set.disjoint_left]
  intro x hxS hxT
  obtain ⟨z, ⟨hzw, hRlt⟩, rfl⟩ := hS hxS
  obtain ⟨u, ⟨hu1, hQlt⟩, huz⟩ := hT hxT
  have hu0 : u ≠ 0 := fun h ↦ by
    rw [h, OnePoint.invChart_symm_zero] at huz; exact OnePoint.infty_ne_coe z huz
  rw [OnePoint.invChart_symm_of_ne_zero hu0] at huz
  have hzu : u⁻¹ = z := coe_eq_coe_iff_eq.mp huz
  have hz0 : z ≠ 0 := hzu ▸ inv_ne_zero hu0
  have hz1 : z ≠ 1 := fun h ↦ hu1 (by rw [← inv_inv u, hzu, h, inv_one])
  have huinv : u = z⁻¹ := by rw [← hzu, inv_inv]
  rw [huinv] at hQlt
  have hmul := congrArg norm (coaxialR_mul_coaxialQ hz0 hz1 hzw)
  rw [norm_mul, norm_one] at hmul
  have hlt : ‖coaxialR w₀ z‖ * ‖coaxialQ w₀ z⁻¹‖ < 1 := by
    have h1 := norm_nonneg (coaxialR w₀ z)
    have h2 := norm_nonneg (coaxialQ w₀ z⁻¹)
    nlinarith
  linarith

/-- Explicit ring-domain witness properties for `coaxialRingDomain`, `coaxialPhi`, and
`coaxialPsi` on `fourPoleQuadDiff w₀ (2 - 2 w₀)` for `w₀ ∈ [1/2, 1)`. -/
theorem coaxialRingDomain_isStrebelWitness {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (∀ p, IsOpen (coaxialRingDomain w₀ p) ∧ p.1 ∈ coaxialRingDomain w₀ p) ∧
    (Pairwise fun p₁ p₂ ↦ Disjoint (coaxialRingDomain w₀ p₁) (coaxialRingDomain w₀ p₂)) ∧
    Dense (⋃ p : fourPoleSet (w₀ : ℂ), coaxialRingDomain w₀ p) ∧
    (∀ p : fourPoleSet (w₀ : ℂ),
      Set.MapsTo (coaxialPhi w₀ p) (Metric.ball 0 1) (coaxialRingDomain w₀ p) ∧
      Set.MapsTo (coaxialPsi w₀ p) (coaxialRingDomain w₀ p) (Metric.ball 0 1) ∧
      Set.LeftInvOn (coaxialPsi w₀ p) (coaxialPhi w₀ p) (Metric.ball 0 1) ∧
      Set.RightInvOn (coaxialPsi w₀ p) (coaxialPhi w₀ p) (coaxialRingDomain w₀ p) ∧
      coaxialPhi w₀ p 0 = p.1 ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (coaxialPhi w₀ p) (Metric.ball 0 1) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (coaxialPsi w₀ p) (coaxialRingDomain w₀ p) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        ((fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).pullback (coaxialPhi w₀ p)).coeff
          (OpenPartialHomeomorph.refl ℂ) z = -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2) := by
  classical
  have hw0 : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
  have hw1 : (w₀ : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hw.2.ne
  have h10 : ((1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by simp
  have hW0 : ((w₀ : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hw0]
  have hW1 : ((w₀ : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by simp [hw1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Openness and pole membership
    intro p
    have hp := (mem_fourPoleSet (w₀ : ℂ) p.1).mp p.2
    simp only [coaxialRingDomain]
    rcases hp with h0 | h1 | hW | hInf
    · rw [h0]; simp only [↓reduceIte]
      exact ⟨isOpen_coaxialU0 w₀, ⟨0, ⟨hw0.symm, by simp [coaxialR], by simp [coaxialR]⟩, rfl⟩⟩
    · rw [h1]; simp only [h10, ↓reduceIte]
      exact ⟨isOpen_coaxialU1 w₀, ⟨1, ⟨hw1.symm, by simp [coaxialR], by simp [coaxialR]⟩, rfl⟩⟩
    · rw [hW]; simp only [hW0, hW1, ↓reduceIte]
      refine ⟨isOpen_coaxialUW w₀, ⟨(w₀ : ℂ)⁻¹, ⟨fun h ↦ hw1 (inv_eq_one.mp h), ?_, ?_⟩,
        by rw [OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hw0), inv_inv]⟩⟩
      · simp [coaxialQ, mul_inv_cancel₀ hw0]
      · rw [coaxialQ, mul_inv_cancel₀ hw0]; simp [mul_assoc, mul_inv_cancel₀ hw0]
    · rw [hInf]; simp only [OnePoint.infty_ne_coe, ↓reduceIte]
      exact ⟨isOpen_coaxialUInf w₀, ⟨0, ⟨by norm_num, by simp [coaxialQ], by simp [coaxialQ]⟩,
        OnePoint.invChart_symm_zero⟩⟩
  · -- Pairwise disjointness
    have hd01 : Disjoint (coaxialU0 w₀) (coaxialU1 w₀) := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
      have := coe_eq_coe_iff_eq.mp hzz; subst this; linarith [hz.2.2, hz'.2.2]
    have hdWI : Disjoint (coaxialUW w₀) (coaxialUInf w₀) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', huu⟩
      have := invChart.symm.injOn (by simp) (by simp) huu
      subst this; linarith [hu.2.2, hu'.2.2]
    have hsub0 : coaxialU0 w₀ ⊆ (OnePoint.some : ℂ → OnePoint ℂ) ''
        {z : ℂ | z ≠ (w₀ : ℂ) ∧ ‖coaxialR w₀ z‖ < 1} :=
      image_mono fun _ h ↦ ⟨h.1, h.2.1⟩
    have hsub1 : coaxialU1 w₀ ⊆ (OnePoint.some : ℂ → OnePoint ℂ) ''
        {z : ℂ | z ≠ (w₀ : ℂ) ∧ ‖coaxialR w₀ z‖ < 1} :=
      image_mono fun _ h ↦ ⟨h.1, h.2.1⟩
    have hsubW : coaxialUW w₀ ⊆ invChart.symm '' {u : ℂ | u ≠ 1 ∧ ‖coaxialQ w₀ u‖ < 1} :=
      image_mono fun _ h ↦ ⟨h.1, h.2.1⟩
    have hsubI : coaxialUInf w₀ ⊆ invChart.symm '' {u : ℂ | u ≠ 1 ∧ ‖coaxialQ w₀ u‖ < 1} :=
      image_mono fun _ h ↦ ⟨h.1, h.2.1⟩
    intro p₁ p₂ hne
    have hval : p₁.1 ≠ p₂.1 := fun h ↦ hne (Subtype.ext h)
    have hp₁ := (mem_fourPoleSet (w₀ : ℂ) p₁.1).mp p₁.2
    have hp₂ := (mem_fourPoleSet (w₀ : ℂ) p₂.1).mp p₂.2
    simp only [coaxialRingDomain]
    rcases hp₁ with h₁ | h₁ | h₁ | h₁ <;> rcases hp₂ with h₂ | h₂ | h₂ | h₂
    all_goals try exact (hval (h₁.trans h₂.symm)).elim
    all_goals rw [h₁, h₂]; simp only [h10, hW0, hW1, OnePoint.infty_ne_coe, ↓reduceIte]
    · exact hd01
    · exact disjoint_coaxial_finite_inv w₀ hsub0 hsubW
    · exact disjoint_coaxial_finite_inv w₀ hsub0 hsubI
    · exact hd01.symm
    · exact disjoint_coaxial_finite_inv w₀ hsub1 hsubW
    · exact disjoint_coaxial_finite_inv w₀ hsub1 hsubI
    · exact (disjoint_coaxial_finite_inv w₀ hsub0 hsubW).symm
    · exact (disjoint_coaxial_finite_inv w₀ hsub1 hsubW).symm
    · exact hdWI
    · exact (disjoint_coaxial_finite_inv w₀ hsub0 hsubI).symm
    · exact (disjoint_coaxial_finite_inv w₀ hsub1 hsubI).symm
    · exact hdWI.symm
  · -- Density of union
    have hunion : (⋃ p : fourPoleSet (w₀ : ℂ), coaxialRingDomain w₀ p) =
        coaxialU0 w₀ ∪ coaxialU1 w₀ ∪ coaxialUW w₀ ∪ coaxialUInf w₀ := by
      ext x; simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨p, hp⟩
        have hmem := (mem_fourPoleSet (w₀ : ℂ) p.1).mp p.2
        simp only [coaxialRingDomain] at hp
        rcases hmem with h0 | h1 | hW | hI
        · rw [h0] at hp; simp only [↓reduceIte] at hp; exact Or.inl (Or.inl (Or.inl hp))
        · rw [h1] at hp; simp only [h10, ↓reduceIte] at hp; exact Or.inl (Or.inl (Or.inr hp))
        · rw [hW] at hp; simp only [hW0, hW1, ↓reduceIte] at hp; exact Or.inl (Or.inr hp)
        · rw [hI] at hp; simp only [OnePoint.infty_ne_coe, ↓reduceIte] at hp; exact Or.inr hp
      · rintro (((hx | hx) | hx) | hx)
        · exact ⟨⟨((0 : ℂ) : OnePoint ℂ), by simp⟩, by simp [coaxialRingDomain, hx]⟩
        · exact ⟨⟨((1 : ℂ) : OnePoint ℂ), by simp⟩, by simp [coaxialRingDomain, h10, hx]⟩
        · exact ⟨⟨((w₀ : ℂ) : OnePoint ℂ), by simp⟩, by simp [coaxialRingDomain, hW0, hW1, hx]⟩
        · exact ⟨⟨∞, by simp⟩, by simp [coaxialRingDomain, OnePoint.infty_ne_coe, hx]⟩
    rw [hunion]
    exact dense_coaxial_union hw
  · -- Chart properties on each of the four poles
    have hdiffS : DifferentiableOn ℂ (coaxialSqrt w₀) (Metric.ball 0 1) :=
      fun z hz ↦ (differentiableAt_coaxialSqrt w₀ hz).differentiableWithinAt
    have hinv_ri : ∀ u : ℂ, invChart (invChart.symm u) = u := fun u ↦ invChart.right_inv (by simp)
    have hmd_R : ∀ x : OnePoint ℂ, ∀ z : ℂ, x = (z : OnePoint ℂ) → z ≠ (w₀ : ℂ) →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coaxialPsiFinite w₀) x := fun x z hxz hzw ↦ by
      subst hxz
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart (z : OnePoint ℂ) :=
        mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas (by simp)
      have h2 : DifferentiableAt ℂ (coaxialR w₀) (affineChart (z : OnePoint ℂ)) := by
        rw [OnePoint.affineChart_coe]
        exact (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).div
          (differentiableAt_id.sub (differentiableAt_const (w₀ : ℂ))) (sub_ne_zero.mpr hzw)
      exact h2.mdifferentiableAt.comp (z : OnePoint ℂ) h1
    have hmd_Q : ∀ x : OnePoint ℂ, ∀ u : ℂ, x = invChart.symm u → u ≠ 1 →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coaxialPsiInv w₀) x := fun x u hxu hu1 ↦ by
      subst hxu
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) invChart (invChart.symm u) :=
        mdifferentiableAt_of_mem_maximalAtlas invChart_mem_maxAtlas (invChart.map_target (by simp))
      have h2 : DifferentiableAt ℂ (coaxialQ w₀) (invChart (invChart.symm u)) := by
        rw [hinv_ri u]
        exact (differentiableAt_id.mul ((differentiableAt_const 1).sub
          ((differentiableAt_const (w₀ : ℂ)).mul differentiableAt_id))).div
          ((differentiableAt_const 1).sub differentiableAt_id) (sub_ne_zero.mpr (Ne.symm hu1))
      exact h2.mdifferentiableAt.comp (invChart.symm u) h1
    intro p
    have hp := (mem_fourPoleSet (w₀ : ℂ) p.1).mp p.2
    simp only [coaxialRingDomain, coaxialPhi, coaxialPsi]
    rcases hp with h0 | h1 | hW | hI
    · -- Pole 0
      rw [h0]; simp only [↓reduceIte]
      let f0 : ℂ → ℂ := fun ζ ↦ (1 + ζ - coaxialSqrt w₀ ζ) / 2
      have hf0_diff : DifferentiableOn ℂ f0 (Metric.ball 0 1) :=
        (((differentiableOn_const 1).add differentiableOn_id).sub hdiffS).div_const 2
      have hf0_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, f0 ζ ≠ (w₀ : ℂ) ∧ coaxialR w₀ (f0 ζ) = ζ :=
        fun ζ hζ ↦ coaxialR_root_eq hw hζ (Or.inl rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ζ hζ
        obtain ⟨hzw, hRz⟩ := hf0_eq ζ hζ
        refine ⟨f0 ζ, ⟨hzw, by rw [hRz]; exact mem_ball_zero_iff.mp hζ, ?_⟩, rfl⟩
        have heq : 2 * f0 ζ - 1 - coaxialR w₀ (f0 ζ) = -coaxialSqrt w₀ ζ := by
          rw [hRz]; simp only [f0]; ring
        rw [heq, Complex.neg_re]; linarith [coaxialSqrt_re_pos w₀ hζ]
      · rintro _ ⟨z, ⟨_, hlt, _⟩, rfl⟩
        simpa [coaxialPsiFinite, mem_ball_zero_iff] using hlt
      · intro ζ hζ
        simpa [coaxialPsiFinite, coaxialPhi0] using (hf0_eq ζ hζ).2
      · rintro _ ⟨z, ⟨hzw, hlt, hre⟩, rfl⟩
        have hζ : coaxialR w₀ z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
        have hsq : (2 * z - 1 - coaxialR w₀ z) ^ 2 = (coaxialSqrt w₀ (coaxialR w₀ z)) ^ 2 := by
          rw [coaxialSqrt_sq hw hζ]
          have hRz : z * (z - 1) = coaxialR w₀ z * (z - (w₀ : ℂ)) := by
            rw [coaxialR, div_mul_cancel₀ _ (sub_ne_zero.mpr hzw)]
          linear_combination 4 * hRz
        have hneg : 2 * z - 1 - coaxialR w₀ z = -coaxialSqrt w₀ (coaxialR w₀ z) := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
          · exfalso; linarith [hpos ▸ coaxialSqrt_re_pos w₀ hζ]
          · exact hneg
        simp only [coaxialPhi0, coaxialPsiFinite, OnePoint.affineChart_coe]
        congr 1; linear_combination -hneg / 2
      · simp [coaxialPhi0, coaxialSqrt_zero]
      · exact fun ζ hζ ↦ ((OnePoint.contMDiff_coe.mdifferentiable (by simp) _).comp ζ
          ((hf0_diff ζ hζ).differentiableAt
            (Metric.isOpen_ball.mem_nhds hζ)).mdifferentiableAt).mdifferentiableWithinAt
      · rintro x ⟨z, ⟨hzw, _, _⟩, rfl⟩
        exact (hmd_R _ z rfl hzw).mdifferentiableWithinAt
      · intro ζ hζ
        have hfun : coaxialPhi0 w₀ = fun z ↦ (f0 z : OnePoint ℂ) := rfl
        rw [hfun]; exact pullback_coeff_of_coaxialR hζ hf0_diff hf0_eq
    · -- Pole 1
      rw [h1]; simp only [h10, ↓reduceIte]
      let f1 : ℂ → ℂ := fun ζ ↦ (1 + ζ + coaxialSqrt w₀ ζ) / 2
      have hf1_diff : DifferentiableOn ℂ f1 (Metric.ball 0 1) :=
        (((differentiableOn_const 1).add differentiableOn_id).add hdiffS).div_const 2
      have hf1_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, f1 ζ ≠ (w₀ : ℂ) ∧ coaxialR w₀ (f1 ζ) = ζ :=
        fun ζ hζ ↦ coaxialR_root_eq hw hζ (Or.inr rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ζ hζ
        obtain ⟨hzw, hRz⟩ := hf1_eq ζ hζ
        refine ⟨f1 ζ, ⟨hzw, by rw [hRz]; exact mem_ball_zero_iff.mp hζ, ?_⟩, rfl⟩
        have heq : 2 * f1 ζ - 1 - coaxialR w₀ (f1 ζ) = coaxialSqrt w₀ ζ := by
          rw [hRz]; simp only [f1]; ring
        rw [heq]; exact coaxialSqrt_re_pos w₀ hζ
      · rintro _ ⟨z, ⟨_, hlt, _⟩, rfl⟩
        simpa [coaxialPsiFinite, mem_ball_zero_iff] using hlt
      · intro ζ hζ
        simpa [coaxialPsiFinite, coaxialPhi1] using (hf1_eq ζ hζ).2
      · rintro _ ⟨z, ⟨hzw, hlt, hre⟩, rfl⟩
        have hζ : coaxialR w₀ z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
        have hsq : (2 * z - 1 - coaxialR w₀ z) ^ 2 = (coaxialSqrt w₀ (coaxialR w₀ z)) ^ 2 := by
          rw [coaxialSqrt_sq hw hζ]
          have hRz : z * (z - 1) = coaxialR w₀ z * (z - (w₀ : ℂ)) := by
            rw [coaxialR, div_mul_cancel₀ _ (sub_ne_zero.mpr hzw)]
          linear_combination 4 * hRz
        have hpos : 2 * z - 1 - coaxialR w₀ z = coaxialSqrt w₀ (coaxialR w₀ z) := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
          · exact hpos
          · exfalso
            have := coaxialSqrt_re_pos w₀ hζ
            have hre' : (2 * z - 1 - coaxialR w₀ z).re = -(coaxialSqrt w₀ (coaxialR w₀ z)).re := by
              rw [hneg, Complex.neg_re]
            linarith
        simp only [coaxialPhi1, coaxialPsiFinite, OnePoint.affineChart_coe]
        congr 1; linear_combination -hpos / 2
      · simp [coaxialPhi1, coaxialSqrt_zero]
      · exact fun ζ hζ ↦ ((OnePoint.contMDiff_coe.mdifferentiable (by simp) _).comp ζ
          ((hf1_diff ζ hζ).differentiableAt
            (Metric.isOpen_ball.mem_nhds hζ)).mdifferentiableAt).mdifferentiableWithinAt
      · rintro x ⟨z, ⟨hzw, _, _⟩, rfl⟩
        exact (hmd_R _ z rfl hzw).mdifferentiableWithinAt
      · intro ζ hζ
        have hfun : coaxialPhi1 w₀ = fun z ↦ (f1 z : OnePoint ℂ) := rfl
        rw [hfun]; exact pullback_coeff_of_coaxialR hζ hf1_diff hf1_eq
    · -- Pole w₀
      rw [hW]; simp only [hW0, hW1, ↓reduceIte]
      let gW : ℂ → ℂ := fun ζ ↦ (1 + ζ + coaxialSqrt w₀ ζ) / (2 * (w₀ : ℂ))
      have hgW_diff : DifferentiableOn ℂ gW (Metric.ball 0 1) :=
        (((differentiableOn_const 1).add differentiableOn_id).add hdiffS).div_const (2 * (w₀ : ℂ))
      have hgW_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, gW ζ ≠ 1 ∧ coaxialQ w₀ (gW ζ) = ζ :=
        fun ζ hζ ↦ coaxialQ_root_eq hw hζ (Or.inr rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ζ hζ
        obtain ⟨hu1, hQu⟩ := hgW_eq ζ hζ
        refine ⟨gW ζ, ⟨hu1, by rw [hQu]; exact mem_ball_zero_iff.mp hζ, ?_⟩, rfl⟩
        have heq : 2 * (w₀ : ℂ) * gW ζ - 1 - coaxialQ w₀ (gW ζ) = coaxialSqrt w₀ ζ := by
          rw [hQu]; simp only [gW]; field_simp [hw0]; ring
        rw [heq]; exact coaxialSqrt_re_pos w₀ hζ
      · rintro _ ⟨u, ⟨_, hlt, _⟩, rfl⟩
        rw [mem_ball_zero_iff, coaxialPsiInv, hinv_ri u]; exact hlt
      · intro ζ hζ
        rw [coaxialPsiInv, coaxialPhiW, hinv_ri]; exact (hgW_eq ζ hζ).2
      · rintro _ ⟨u, ⟨hu1, hlt, hre⟩, rfl⟩
        have hζ : coaxialQ w₀ u ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
        have hsq : (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u) ^ 2 =
            (coaxialSqrt w₀ (coaxialQ w₀ u)) ^ 2 := by
          rw [coaxialSqrt_sq hw hζ]
          have hQu : u * (1 - (w₀ : ℂ) * u) = coaxialQ w₀ u * (1 - u) := by
            rw [coaxialQ, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hu1))]
          linear_combination -4 * (w₀ : ℂ) * hQu
        have hpos : 2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u = coaxialSqrt w₀ (coaxialQ w₀ u) := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
          · exact hpos
          · exfalso
            have := coaxialSqrt_re_pos w₀ hζ
            have hre' : (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u).re =
                -(coaxialSqrt w₀ (coaxialQ w₀ u)).re := by rw [hneg, Complex.neg_re]
            linarith
        rw [coaxialPhiW, coaxialPsiInv, hinv_ri u]
        congr 1; field_simp [hw0]; linear_combination -hpos
      · simp only [coaxialPhiW, coaxialSqrt_zero, add_zero]
        have h2w : (1 + (1 : ℂ)) / (2 * (w₀ : ℂ)) = (w₀ : ℂ)⁻¹ := by field_simp [hw0]; ring
        rw [h2w, OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hw0), inv_inv]
      · exact fun ζ hζ ↦ ((OnePoint.contMDiff_invChart_symm.mdifferentiable (by simp) _).comp ζ
          ((hgW_diff ζ hζ).differentiableAt
            (Metric.isOpen_ball.mem_nhds hζ)).mdifferentiableAt).mdifferentiableWithinAt
      · rintro x ⟨u, ⟨hu1, _, _⟩, rfl⟩
        exact (hmd_Q _ u rfl hu1).mdifferentiableWithinAt
      · intro ζ hζ
        have hfun : coaxialPhiW w₀ = fun z ↦ invChart.symm (gW z) := rfl
        rw [hfun]; exact pullback_coeff_of_coaxialQ hw hζ hgW_diff hgW_eq
    · -- Pole ∞
      rw [hI]; simp only [OnePoint.infty_ne_coe, ↓reduceIte]
      let gI : ℂ → ℂ := fun ζ ↦ (1 + ζ - coaxialSqrt w₀ ζ) / (2 * (w₀ : ℂ))
      have hgI_diff : DifferentiableOn ℂ gI (Metric.ball 0 1) :=
        (((differentiableOn_const 1).add differentiableOn_id).sub hdiffS).div_const (2 * (w₀ : ℂ))
      have hgI_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, gI ζ ≠ 1 ∧ coaxialQ w₀ (gI ζ) = ζ :=
        fun ζ hζ ↦ coaxialQ_root_eq hw hζ (Or.inl rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ζ hζ
        obtain ⟨hu1, hQu⟩ := hgI_eq ζ hζ
        refine ⟨gI ζ, ⟨hu1, by rw [hQu]; exact mem_ball_zero_iff.mp hζ, ?_⟩, rfl⟩
        have heq : 2 * (w₀ : ℂ) * gI ζ - 1 - coaxialQ w₀ (gI ζ) = -coaxialSqrt w₀ ζ := by
          rw [hQu]; simp only [gI]; field_simp [hw0]; ring
        rw [heq, Complex.neg_re]; linarith [coaxialSqrt_re_pos w₀ hζ]
      · rintro _ ⟨u, ⟨_, hlt, _⟩, rfl⟩
        rw [mem_ball_zero_iff, coaxialPsiInv, hinv_ri u]; exact hlt
      · intro ζ hζ
        rw [coaxialPsiInv, coaxialPhiInf, hinv_ri]; exact (hgI_eq ζ hζ).2
      · rintro _ ⟨u, ⟨hu1, hlt, hre⟩, rfl⟩
        have hζ : coaxialQ w₀ u ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
        have hsq : (2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u) ^ 2 =
            (coaxialSqrt w₀ (coaxialQ w₀ u)) ^ 2 := by
          rw [coaxialSqrt_sq hw hζ]
          have hQu : u * (1 - (w₀ : ℂ) * u) = coaxialQ w₀ u * (1 - u) := by
            rw [coaxialQ, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hu1))]
          linear_combination -4 * (w₀ : ℂ) * hQu
        have hneg : 2 * (w₀ : ℂ) * u - 1 - coaxialQ w₀ u = -coaxialSqrt w₀ (coaxialQ w₀ u) := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
          · exfalso; linarith [hpos ▸ coaxialSqrt_re_pos w₀ hζ]
          · exact hneg
        rw [coaxialPhiInf, coaxialPsiInv, hinv_ri u]
        congr 1; field_simp [hw0]; linear_combination -hneg
      · simp [coaxialPhiInf, coaxialSqrt_zero]
      · exact fun ζ hζ ↦ ((OnePoint.contMDiff_invChart_symm.mdifferentiable (by simp) _).comp ζ
          ((hgI_diff ζ hζ).differentiableAt
            (Metric.isOpen_ball.mem_nhds hζ)).mdifferentiableAt).mdifferentiableWithinAt
      · rintro x ⟨u, ⟨hu1, _, _⟩, rfl⟩
        exact (hmd_Q _ u rfl hu1).mdifferentiableWithinAt
      · intro ζ hζ
        have hfun : coaxialPhiInf w₀ = fun z ↦ invChart.symm (gI z) := rfl
        rw [hfun]; exact pullback_coeff_of_coaxialQ hw hζ hgI_diff hgI_eq

/-- Pure-proof under standard Lean axioms that the coaxial two-double-zero differential
`fourPoleQuadDiff w₀ (2 - 2 w₀)`
is a unit-circumference Jenkins--Strebel differential on `fourPoleSet w₀` for every
`w₀ ∈ [1/2, 1)`. -/
theorem isStrebelOn_coaxialFourPole {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).IsStrebelOn
      (fourPoleSet (w₀ : ℂ)) (fun _ ↦ 1) := by
  have hw0 : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
  have hw1 : (w₀ : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hw.2.ne
  exact ⟨meromorphicAt_fourPoleQuadDiff _ _,
    fun _ hx ↦ holomorphicAt_fourPoleQuadDiff_of_notMem _ _ hx,
    fun _ hp ↦ isStrebelRingPole_fourPoleQuadDiff hw0 hw1 _ hp,
    fun _ hp ↦ fourPoleQuadDiff_apply_eq_zero hp,
    coaxialRingDomain w₀, coaxialPhi w₀, coaxialPsi w₀, coaxialRingDomain_isStrebelWitness hw⟩

end TauCeti.RiemannSurface
