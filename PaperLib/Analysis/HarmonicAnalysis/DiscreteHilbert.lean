module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.Semigroups.Group.Unitary

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Discrete Hilbert Transform on $\ell^2(\mathbb{Z}, \mathbb{C})$ and its Unitary Exponential Group

This module constructs the normalized discrete Hilbert transform $\widetilde{H}$ and the scaled
skew-adjoint generator $H = \pi \widetilde{H}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ via the
$2\pi$-periodic sawtooth Fourier multiplier on $L^2(\mathbb{R}/2\pi\mathbb{Z})$, establishes
Schur's norm theorem, Grafakos's strict inequality, skew-adjointness, the strongly continuous
unitary one-parameter group $e^{t H}$, and the De Carli--Samad (2016) explicit coordinate formulas.

## Main declarations

* `DiscreteHilbert.sawtoothSymbol`, `DiscreteHilbert.sawtoothSymbol_def`,
  `DiscreteHilbert.sawtoothSymbol_coe_of_Ioo_pos`, `DiscreteHilbert.sawtoothSymbol_coe_of_Ioo_neg`,
  `DiscreteHilbert.sawtoothSymbol_zero`, `DiscreteHilbert.sawtoothSymbol_pi`,
  `DiscreteHilbert.sawtoothSymbol_neg`, `DiscreteHilbert.norm_sawtoothSymbol_le_one`,
  `DiscreteHilbert.norm_sawtoothSymbol_lt_one`, `DiscreteHilbert.star_sawtoothSymbol_eq_neg`,
  `DiscreteHilbert.fourierCoeff_sawtoothSymbol`, `DiscreteHilbert.memLp_sawtoothSymbol`,
  `DiscreteHilbert.sawtoothSymbolLp`, `DiscreteHilbert.sawtoothSymbolLp_def`.
* `DiscreteHilbert.hilbertTransform`, `DiscreteHilbert.hilbertTransform_def`,
  `DiscreteHilbert.hilbertTransform_apply`,
  `DiscreteHilbert.fourierBasis_repr_symm_hilbertTransform`,
  `DiscreteHilbert.piHilbertTransform`, `DiscreteHilbert.piHilbertTransform_def`,
  `DiscreteHilbert.piHilbertTransform_apply`, `DiscreteHilbert.summable_div_sub`,
  `DiscreteHilbert.hilbertTransform_apply_coord`, `DiscreteHilbert.piHilbertTransform_apply_coord`,
  `DiscreteHilbert.hilbertTransform_single`, `DiscreteHilbert.piHilbertTransform_single`.
* `DiscreteHilbert.norm_hilbertTransform_apply_le`, `DiscreteHilbert.norm_hilbertTransform_le`,
  `DiscreteHilbert.norm_hilbertTransform_eq`, `DiscreteHilbert.norm_piHilbertTransform_eq`,
  `DiscreteHilbert.norm_hilbertTransform_apply_lt`,
  `DiscreteHilbert.norm_piHilbertTransform_apply_lt`,
  `DiscreteHilbert.adjoint_hilbertTransform`, `DiscreteHilbert.adjoint_piHilbertTransform`.
* `DiscreteHilbert.expSawtooth`, `DiscreteHilbert.expSawtooth_def`,
  `DiscreteHilbert.memLp_expSawtooth`, `DiscreteHilbert.hilbertExp`,
  `DiscreteHilbert.hilbertExp_def`, `DiscreteHilbert.hilbertExp_zero`,
  `DiscreteHilbert.hilbertExp_add`, `DiscreteHilbert.hilbertExp_add_apply`,
  `DiscreteHilbert.hilbertExp_eq_multiplier`, `DiscreteHilbert.hilbertExp_real_eq_multiplier`,
  `DiscreteHilbert.hilbertGroup`, `DiscreteHilbert.hilbertGroup_def`,
  `DiscreteHilbert.hilbertGroup_apply_apply`, `DiscreteHilbert.hilbertGroup_isUnitary`,
  `DiscreteHilbert.norm_hilbertExp_real`, `DiscreteHilbert.hilbertGroup_isComplexLinear`,
  `DiscreteHilbert.complexGenerator_hilbertGroup`.
* `DiscreteHilbert.summable_div_sub_add`, `DiscreteHilbert.hilbertExp_real_apply_coord`,
  `DiscreteHilbert.hilbertExp_int_apply_coord`, `DiscreteHilbert.norm_hilbertExp_le`.
* `DiscreteHilbert.piHilbertTransform_single_zero_one`,
  `DiscreteHilbert.norm_piHilbertTransform_single_zero_lt`,
  `DiscreteHilbert.hilbertExp_one_single_zero`, `DiscreteHilbert.hilbertExp_half_single_zero`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace DiscreteHilbert

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. The $2\pi$-Periodic Sawtooth Symbol and Its Fourier Coefficients -/

section Sawtooth

private def sawtoothRaw (θ : ℝ) : ℂ :=
  if 0 < θ ∧ θ < Real.pi then Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ)
  else if -Real.pi < θ ∧ θ < 0 then -Complex.I * ((1 + θ / Real.pi : ℝ) : ℂ)
  else 0

private lemma sawtoothRaw_of_Ioo_pos {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    sawtoothRaw θ = Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ) := by
  simp [sawtoothRaw, h0, hpi]

private lemma sawtoothRaw_of_Ioo_neg {θ : ℝ} (hpi : -Real.pi < θ) (h0 : θ < 0) :
    sawtoothRaw θ = -Complex.I * ((1 + θ / Real.pi : ℝ) : ℂ) := by
  simp [sawtoothRaw, hpi, h0, h0.not_gt]

private lemma sawtoothRaw_zero : sawtoothRaw 0 = 0 := by
  simp [sawtoothRaw]

private lemma sawtoothRaw_pi : sawtoothRaw Real.pi = 0 := by
  simp [sawtoothRaw, Real.pi_pos.not_gt]

private lemma norm_sawtoothRaw_lt_one (θ : ℝ) : ‖sawtoothRaw θ‖ < 1 := by
  dsimp only [sawtoothRaw]
  split_ifs with h1 h2
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha : 0 < 1 - θ / Real.pi := by linarith [(div_lt_one Real.pi_pos).mpr h1.2]
    have hb : 1 - θ / Real.pi < 1 := by linarith [div_pos h1.1 Real.pi_pos]
    rwa [abs_of_pos ha]
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hdiv : -1 < θ / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [h2.1])
    have ha : 0 < 1 + θ / Real.pi := by linarith
    have hb : 1 + θ / Real.pi < 1 := by linarith [div_neg_of_neg_of_pos h2.2 Real.pi_pos]
    rwa [abs_of_pos ha]
  · simp

private lemma measurable_sawtoothRaw : Measurable sawtoothRaw := by
  have hf1 : Measurable fun θ : ℝ ↦ Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ) := by fun_prop
  have hf2 : Measurable fun θ : ℝ ↦ -Complex.I * ((1 + θ / Real.pi : ℝ) : ℂ) := by fun_prop
  exact Measurable.ite measurableSet_Ioo hf1 (Measurable.ite measurableSet_Ioo hf2 measurable_const)

/-- The $2\pi$-periodic sawtooth Fourier multiplier symbol on `AddCircle (2 * Real.pi)`
taking `θ ∈ (-π, π]` to `i(1 - θ / π)` on `(0, π)`, `-i(1 + θ / π)` on `(-π, 0)`, and `0` at
`0` and `π`. -/
def sawtoothSymbol : AddCircle (2 * Real.pi) → ℂ :=
  AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun θ : ℝ ↦
    if 0 < θ ∧ θ < Real.pi then Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ)
    else if -Real.pi < θ ∧ θ < 0 then -Complex.I * ((1 + θ / Real.pi : ℝ) : ℂ)
    else 0

/-- Definitional expansion of `DiscreteHilbert.sawtoothSymbol`. -/
theorem sawtoothSymbol_def :
    sawtoothSymbol = AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun θ : ℝ ↦
      if 0 < θ ∧ θ < Real.pi then Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ)
      else if -Real.pi < θ ∧ θ < 0 then -Complex.I * ((1 + θ / Real.pi : ℝ) : ℂ)
      else 0 := by
  rfl

private lemma sawtoothSymbol_eq_liftIoc :
    sawtoothSymbol = AddCircle.liftIoc (2 * Real.pi) (-Real.pi) sawtoothRaw :=
  rfl

/-- Evaluation of `sawtoothSymbol` on `(0, π)`. -/
theorem sawtoothSymbol_coe_of_Ioo_pos {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    sawtoothSymbol (θ : AddCircle (2 * Real.pi)) =
      Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ) := by
  rw [sawtoothSymbol_eq_liftIoc, AddCircle.liftIoc_coe_apply
    ⟨by linarith [Real.pi_pos], by linarith⟩, sawtoothRaw_of_Ioo_pos h0 hpi]

/-- Evaluation of `sawtoothSymbol` on `(-π, 0)`. -/
theorem sawtoothSymbol_coe_of_Ioo_neg {θ : ℝ} (hpi : -Real.pi < θ) (h0 : θ < 0) :
    sawtoothSymbol (θ : AddCircle (2 * Real.pi)) =
      -Complex.I * ((1 + θ / Real.pi : ℝ) : ℂ) := by
  rw [sawtoothSymbol_eq_liftIoc, AddCircle.liftIoc_coe_apply
    ⟨hpi, by linarith [Real.pi_pos]⟩, sawtoothRaw_of_Ioo_neg hpi h0]

/-- `sawtoothSymbol` vanishes at `0`. -/
@[simp]
theorem sawtoothSymbol_zero : sawtoothSymbol 0 = 0 := by
  rw [sawtoothSymbol_eq_liftIoc, ← QuotientAddGroup.mk_zero,
    AddCircle.liftIoc_coe_apply ⟨neg_lt_zero.mpr Real.pi_pos, by linarith [Real.pi_pos]⟩,
    sawtoothRaw_zero]

/-- `sawtoothSymbol` vanishes at `π`. -/
@[simp]
theorem sawtoothSymbol_pi : sawtoothSymbol (Real.pi : AddCircle (2 * Real.pi)) = 0 := by
  rw [sawtoothSymbol_eq_liftIoc,
    AddCircle.liftIoc_coe_apply ⟨by linarith [Real.pi_pos], by linarith⟩, sawtoothRaw_pi]

private lemma coe_addCircle_eq_pi_or_Ioo (θ : AddCircle (2 * Real.pi)) :
    θ = 0 ∨ θ = (Real.pi : AddCircle (2 * Real.pi)) ∨
      (∃ x ∈ Ioo 0 Real.pi, (x : AddCircle (2 * Real.pi)) = θ) ∨
      (∃ x ∈ Ioo (-Real.pi) 0, (x : AddCircle (2 * Real.pi)) = θ) := by
  let x : ℝ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ).1
  have hx : x ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ).2
  have hcoe : (x : AddCircle (2 * Real.pi)) = θ := AddCircle.coe_equivIoc
  rcases lt_trichotomy x 0 with hlt | hx0 | hgt
  · exact Or.inr (Or.inr (Or.inr ⟨x, ⟨hx.1, hlt⟩, hcoe⟩))
  · left; rw [hx0, QuotientAddGroup.mk_zero] at hcoe; exact hcoe.symm
  · rcases (show x ≤ Real.pi by linarith [hx.2]).eq_or_lt with hpi | hpi
    · right; left; exact hcoe.symm.trans (congrArg ((↑) : ℝ → AddCircle (2 * Real.pi)) hpi)
    · exact Or.inr (Or.inr (Or.inl ⟨x, ⟨hgt, hpi⟩, hcoe⟩))

/-- `sawtoothSymbol` is odd on `AddCircle (2 * Real.pi)`. -/
@[simp]
theorem sawtoothSymbol_neg (θ : AddCircle (2 * Real.pi)) :
    sawtoothSymbol (-θ) = -sawtoothSymbol θ := by
  rcases coe_addCircle_eq_pi_or_Ioo θ with rfl | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · simp
  · have hpi : -(Real.pi : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
      rw [← QuotientAddGroup.mk_neg]
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        (AddCircle.coe_add_period (2 * Real.pi) (-Real.pi)).symm
    rw [hpi, sawtoothSymbol_pi, neg_zero]
  · rw [← QuotientAddGroup.mk_neg, sawtoothSymbol_coe_of_Ioo_pos hx.1 hx.2,
      sawtoothSymbol_coe_of_Ioo_neg (by linarith [hx.2]) (neg_lt_zero.mpr hx.1)]
    push_cast; ring
  · rw [← QuotientAddGroup.mk_neg, sawtoothSymbol_coe_of_Ioo_neg hx.1 hx.2,
      sawtoothSymbol_coe_of_Ioo_pos (neg_pos.mpr hx.2) (by linarith [hx.1])]
    push_cast; ring

/-- The complex conjugate of `sawtoothSymbol` is its negative (purely imaginary symbol). -/
@[simp]
theorem star_sawtoothSymbol_eq_neg (θ : AddCircle (2 * Real.pi)) :
    star (sawtoothSymbol θ) = -sawtoothSymbol θ := by
  rcases coe_addCircle_eq_pi_or_Ioo θ with rfl | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · simp
  · simp
  · rw [sawtoothSymbol_coe_of_Ioo_pos hx.1 hx.2, star_mul, RCLike.star_def,
      Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [sawtoothSymbol_coe_of_Ioo_neg hx.1 hx.2, star_mul, RCLike.star_def,
      map_neg, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Strict pointwise bound `‖sawtoothSymbol θ‖ < 1` everywhere on `AddCircle (2 * Real.pi)`
(in particular for `θ ≠ 0`). -/
theorem norm_sawtoothSymbol_lt_one (θ : AddCircle (2 * Real.pi)) :
    ‖sawtoothSymbol θ‖ < 1 := by
  have hcoe : θ = ((AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ).1 : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIoc.symm
  rw [hcoe, sawtoothSymbol_eq_liftIoc,
    AddCircle.liftIoc_coe_apply (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ).2]
  exact norm_sawtoothRaw_lt_one _

/-- Pointwise bound `‖sawtoothSymbol θ‖ ≤ 1` on `AddCircle (2 * Real.pi)`. -/
theorem norm_sawtoothSymbol_le_one (θ : AddCircle (2 * Real.pi)) :
    ‖sawtoothSymbol θ‖ ≤ 1 :=
  (norm_sawtoothSymbol_lt_one θ).le

/-- `sawtoothSymbol` belongs to `L^∞(AddCircle (2 * Real.pi))` wrt `haarAddCircle`. -/
theorem memLp_sawtoothSymbol :
    MemLp sawtoothSymbol ∞ (@AddCircle.haarAddCircle (2 * Real.pi) _) := by
  have hraw : MemLp sawtoothRaw ∞ (volume.restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) :=
    memLp_top_of_bound measurable_sawtoothRaw.aestronglyMeasurable 1
      (Eventually.of_forall fun θ ↦ (norm_sawtoothRaw_lt_one θ).le)
  exact hraw.memLp_liftIoc.haarAddCircle

/-- The `L^∞` class of `sawtoothSymbol` on `AddCircle (2 * Real.pi)`. -/
def sawtoothSymbolLp : Lp ℂ ∞ (@AddCircle.haarAddCircle (2 * Real.pi) _) :=
  memLp_sawtoothSymbol.toLp sawtoothSymbol

/-- Definitional expansion of `DiscreteHilbert.sawtoothSymbolLp`. -/
theorem sawtoothSymbolLp_def :
    sawtoothSymbolLp = memLp_sawtoothSymbol.toLp sawtoothSymbol := by
  rfl

private lemma coeFn_sawtoothSymbolLp :
    (sawtoothSymbolLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] sawtoothSymbol :=
  memLp_sawtoothSymbol.coeFn_toLp

private lemma norm_sawtoothSymbolLp_le_one : ‖sawtoothSymbolLp‖ ≤ 1 := by
  have h := Lp.norm_le_of_ae_bound (f := sawtoothSymbolLp) zero_le_one (by
    filter_upwards [coeFn_sawtoothSymbolLp] with θ hθ
    rw [hθ]; exact norm_sawtoothSymbol_le_one θ)
  simpa using h

private lemma fourier_two_pi_coe_apply (n : ℤ) (x : ℝ) :
    fourier (T := 2 * Real.pi) n (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

private lemma intervalIntegral_neg_pi_pi_eq_add {g : ℝ → ℂ} (fNeg fPos : ℝ → ℂ)
    (hNeg : EqOn g fNeg (Ioo (-Real.pi) 0)) (hPos : EqOn g fPos (Ioo 0 Real.pi))
    (hfNeg : Continuous fNeg) (hfPos : Continuous fPos) :
    ∫ x in (-Real.pi)..Real.pi, g x =
      (∫ x in (-Real.pi)..0, fNeg x) + ∫ x in 0..Real.pi, fPos x := by
  have hint_neg : IntervalIntegrable g volume (-Real.pi) 0 :=
    (hfNeg.intervalIntegrable (-Real.pi) 0).congr_uIoo
      (by rw [uIoo_of_le (neg_nonpos.mpr Real.pi_pos.le)]; exact hNeg.symm)
  have hint_pos : IntervalIntegrable g volume 0 Real.pi :=
    (hfPos.intervalIntegrable 0 Real.pi).congr_uIoo
      (by rw [uIoo_of_le Real.pi_pos.le]; exact hPos.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  congr 1
  · rw [intervalIntegral.integral_of_le (neg_nonpos.mpr Real.pi_pos.le),
      intervalIntegral.integral_of_le (neg_nonpos.mpr Real.pi_pos.le),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hNeg
  · rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hPos

private lemma integral_one_sub_div_pi_mul_sin (k : ℤ) (hk : k ≠ 0) :
    ∫ u in (0 : ℝ)..Real.pi, (1 - u / Real.pi) * Real.sin ((k : ℝ) * u) = (k : ℝ)⁻¹ := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let F : ℝ → ℝ := fun u ↦
    -(1 - u / Real.pi) * Real.cos ((k : ℝ) * u) / (k : ℝ) -
      Real.sin ((k : ℝ) * u) / (Real.pi * (k : ℝ) ^ 2)
  have hF : ∀ u ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - u / Real.pi) * Real.sin ((k : ℝ) * u)) u := fun u _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 - x / Real.pi)) (1 / Real.pi) u := by
      have h := ((hasDerivAt_id u).div_const Real.pi).const_sub 1
      convert h.neg using 1
      · funext x; simp
      · ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.cos ((k : ℝ) * x))
        (-Real.sin ((k : ℝ) * u) * (k : ℝ)) u := by
      have h := (Real.hasDerivAt_cos ((k : ℝ) * u)).comp u ((hasDerivAt_id u).const_mul (k : ℝ))
      convert h using 1
      · funext x; simp
      · ring
    have hd3 : HasDerivAt (fun x : ℝ ↦ Real.sin ((k : ℝ) * x))
        (Real.cos ((k : ℝ) * u) * (k : ℝ)) u := by
      have h := (Real.hasDerivAt_sin ((k : ℝ) * u)).comp u ((hasDerivAt_id u).const_mul (k : ℝ))
      convert h using 1
      · funext x; simp
      · ring
    convert ((hd1.mul hd2).div_const (k : ℝ)).sub (hd3.div_const (Real.pi * (k : ℝ) ^ 2)) using 1
    field_simp [hkR, Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
  simp [F, Real.sin_int_mul_pi k]
  ring

/-- Exact Fourier coefficients of `sawtoothSymbol`: `0` at frequency `0`, and `1 / (π k)` for
`k ≠ 0`. -/
theorem fourierCoeff_sawtoothSymbol (k : ℤ) :
    fourierCoeff sawtoothSymbol k =
      if k = 0 then 0 else (1 : ℂ) / (Real.pi * (k : ℂ)) := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    have hneg : fourierCoeff sawtoothSymbol 0 = -fourierCoeff sawtoothSymbol 0 := by
      calc fourierCoeff sawtoothSymbol 0
          = fourierCoeff (fun θ ↦ -sawtoothSymbol (-θ)) 0 := by
              congr 1; ext θ; rw [sawtoothSymbol_neg, neg_neg]
        _ = -fourierCoeff (fun θ ↦ sawtoothSymbol (-θ)) 0 := by
              simp only [fourierCoeff, smul_neg, integral_neg]
        _ = -fourierCoeff sawtoothSymbol 0 := by
              rw [TauCeti.fourierCoeff_comp_neg, neg_zero]
    have h2 : (2 : ℂ) * fourierCoeff sawtoothSymbol 0 = 0 := by
      rw [two_mul]; nth_rw 2 [hneg]; exact add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · simp only [hk, ↓reduceIte]
    rw [sawtoothSymbol_eq_liftIoc, fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral,
      show -Real.pi + 2 * Real.pi - -Real.pi = 2 * Real.pi by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring, one_div, Complex.real_smul]
    let fNeg : ℝ → ℂ := fun x ↦
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (-Complex.I * ((1 + x / Real.pi : ℝ) : ℂ))
    let fPos : ℝ → ℂ := fun x ↦
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * ((1 - x / Real.pi : ℝ) : ℂ))
    have hsplit := intervalIntegral_neg_pi_pi_eq_add fNeg fPos
      (g := fun x : ℝ ↦
        fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) • sawtoothRaw x)
      (fun x hx ↦ by
        dsimp only [fNeg]
        rw [smul_eq_mul, fourier_two_pi_coe_apply, sawtoothRaw_of_Ioo_neg hx.1 hx.2]; simp)
      (fun x hx ↦ by
        dsimp only [fPos]
        rw [smul_eq_mul, fourier_two_pi_coe_apply, sawtoothRaw_of_Ioo_pos hx.1 hx.2]; simp)
      (by fun_prop) (by fun_prop)
    have hcomp : ∫ x in (-Real.pi)..0, fNeg x = ∫ u in 0..Real.pi, fNeg (-u) := by
      have hc := intervalIntegral.integral_comp_neg fNeg (a := (0 : ℝ)) (b := Real.pi)
      rw [neg_zero] at hc
      exact hc.symm
    have hcomb : (∫ u in 0..Real.pi, fNeg (-u)) + ∫ u in 0..Real.pi, fPos u =
        ∫ u in 0..Real.pi, ((2 * ((1 - u / Real.pi) * Real.sin ((k : ℝ) * u)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hsin : ((Real.sin ((k : ℝ) * u) : ℝ) : ℂ) =
          (Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))) * Complex.I / 2 := by
        rw [Complex.ofReal_sin, Complex.sin,
          show -(((k : ℝ) * u : ℝ) : ℂ) * Complex.I = -Complex.I * (k : ℂ) * (u : ℂ)
            by push_cast; ring,
          show (((k : ℝ) * u : ℝ) : ℂ) * Complex.I = Complex.I * (k : ℂ) * (u : ℂ)
            by push_cast; ring]
      dsimp only [fNeg, fPos]
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_mul, hsin]
      push_cast
      rw [show -Complex.I * (k : ℂ) * -(u : ℂ) = Complex.I * (k : ℂ) * (u : ℂ) by ring]
      ring
    rw [hsplit, hcomp, hcomb, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, integral_one_sub_div_pi_mul_sin k hk]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    field_simp [hpi, hkC]

end Sawtooth

/-! ### 2. Normalized Discrete Hilbert Transform and Coordinate Series -/

section Operator

/-- The normalized discrete Hilbert transform `hilbertTransform` on `ℓ²(ℤ, ℂ)`, defined by
conjugating pointwise `L²` multiplication by `sawtoothSymbol` via `fourierBasis.repr`. -/
def hilbertTransform : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (fourierBasis (T := 2 * Real.pi)).repr.toLinearIsometry.toContinuousLinearMap.comp
    (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
      AddCircle.haarAddCircle ∞ 2 2 sawtoothSymbolLp).comp
      (fourierBasis (T := 2 * Real.pi)).repr.symm.toLinearIsometry.toContinuousLinearMap)

/-- Definitional expansion of `DiscreteHilbert.hilbertTransform`. -/
theorem hilbertTransform_def :
    hilbertTransform =
      (fourierBasis (T := 2 * Real.pi)).repr.toLinearIsometry.toContinuousLinearMap.comp
        (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
          AddCircle.haarAddCircle ∞ 2 2 sawtoothSymbolLp).comp
          (fourierBasis (T := 2 * Real.pi)).repr.symm.toLinearIsometry.toContinuousLinearMap) := by
  rfl

private lemma holderL_lsmul_eq_smul
    (φ : Lp ℂ ∞ (@AddCircle.haarAddCircle (2 * Real.pi) _))
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _)) :
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
      AddCircle.haarAddCircle ∞ 2 2 φ f = (φ • f : Lp ℂ 2 _) := by
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) φ f,
    Lp.coeFn_lpSMul (r := 2) φ f] with θ h1 h2
  simp [h1, h2]

/-- Evaluation of `hilbertTransform` via `fourierBasis.repr` and pointwise multiplication by
`sawtoothSymbolLp`. -/
theorem hilbertTransform_apply (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    hilbertTransform a =
      (fourierBasis (T := 2 * Real.pi)).repr
        (sawtoothSymbolLp • (fourierBasis (T := 2 * Real.pi)).repr.symm a : Lp ℂ 2 _) := by
  rw [hilbertTransform_def]
  dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [holderL_lsmul_eq_smul]

/-- Passing `hilbertTransform a` to `L²(AddCircle (2 * Real.pi))` via `fourierBasis.repr.symm`
turns it into pointwise multiplication by `sawtoothSymbolLp`. -/
@[simp]
theorem fourierBasis_repr_symm_hilbertTransform (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    (fourierBasis (T := 2 * Real.pi)).repr.symm (hilbertTransform a) =
      (sawtoothSymbolLp • (fourierBasis (T := 2 * Real.pi)).repr.symm a : Lp ℂ 2 _) := by
  rw [hilbertTransform_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The $\pi$-scaled discrete Hilbert transform `H = π * hilbertTransform` on `ℓ²(ℤ, ℂ)`. -/
def piHilbertTransform : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (Real.pi : ℂ) • hilbertTransform

/-- Definitional expansion of `DiscreteHilbert.piHilbertTransform`. -/
theorem piHilbertTransform_def :
    piHilbertTransform = (Real.pi : ℂ) • hilbertTransform := by
  rfl

/-- Pointwise action of `piHilbertTransform`. -/
theorem piHilbertTransform_apply (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    piHilbertTransform a = (Real.pi : ℂ) • hilbertTransform a := by
  rfl

private lemma hasSum_coord_of_repr_symm_eq
    {T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    {φ : Lp ℂ ∞ (@AddCircle.haarAddCircle (2 * Real.pi) _)}
    (hT : ∀ a, (fourierBasis (T := 2 * Real.pi)).repr.symm (T a) =
      (φ • (fourierBasis (T := 2 * Real.pi)).repr.symm a : Lp ℂ 2 _))
    (a : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℤ) :
    HasSum (fun n : ℤ ↦ a n * fourierCoeff (φ : AddCircle (2 * Real.pi) → ℂ) (m - n))
      (T a m) := by
  have hsingle : HasSum (fun n : ℤ ↦ lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (a n)) a :=
    lp.hasSum_single ENNReal.ofNat_ne_top a
  have heval := hsingle.mapL ((lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 m).comp T)
  refine heval.congr_fun fun n ↦ ?_
  have hs : lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (a n) =
      a n • lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (1 : ℂ) := by
    ext j
    simp [lp.single_apply, Pi.single_apply]
  change a n * fourierCoeff (φ : AddCircle (2 * Real.pi) → ℂ) (m - n) =
    T (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (a n)) m
  rw [hs, T.map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hcoord : T (lp.single 2 n (1 : ℂ)) m =
      (fourierBasis (T := 2 * Real.pi)).repr
        ((fourierBasis (T := 2 * Real.pi)).repr.symm (T (lp.single 2 n (1 : ℂ)))) m := by
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hcoord, hT, fourierBasis.repr_symm_single, fourierBasis_repr,
    TauCeti.fourierCoeff_smul_fourierBasis]

/-- Summability of the shifted Hilbert kernel series $\sum_n a_n / (m - n + t)$ for every
`a ∈ ℓ²(ℤ, ℂ)`, `t : ℝ`, and `m : ℤ` (by Cauchy--Schwarz in `ℤ`). -/
theorem summable_div_sub_add (t : ℝ) (a : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℤ) :
    Summable (fun n : ℤ ↦ a n / ((m : ℂ) - (n : ℂ) + (t : ℂ))) := by
  let bFun : ℤ → ℂ := fun n ↦ ((m : ℂ) - (n : ℂ) + (t : ℂ))⁻¹
  have hb_mem : Memℓp bFun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hsum : Summable (fun n : ℤ ↦ 1 / |(n : ℝ) + (-((m : ℝ) + t))| ^ (2 : ℝ)) :=
      (Real.summable_one_div_int_add_rpow (-((m : ℝ) + t)) 2).mpr one_lt_two
    refine hsum.congr fun n ↦ ?_
    have hsub : ((m : ℂ) - (n : ℂ) + (t : ℂ)) = -(((n : ℝ) + (-((m : ℝ) + t)) : ℝ) : ℂ) := by
      push_cast; ring
    simp only [bFun, ENNReal.toReal_ofNat, norm_inv, hsub, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, one_div]
    rw [Real.rpow_two, Real.rpow_two, inv_pow, sq_abs]
  let b : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨bFun, hb_mem⟩
  have hconj : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
    rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]; norm_num
  refine Summable.of_norm ((lp.summable_mul hconj a b).congr fun n ↦ ?_)
  simp only [b, bFun, div_eq_mul_inv, norm_mul]

/-- Summability of the discrete Hilbert kernel series $\sum_n a_n / (m - n)$ for every
`a ∈ ℓ²(ℤ, ℂ)` and `m : ℤ` (by Cauchy--Schwarz in `ℤ`). -/
theorem summable_div_sub (a : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℤ) :
    Summable (fun n : ℤ ↦ a n / ((m : ℂ) - (n : ℂ))) := by
  simpa using summable_div_sub_add 0 a m

/-- Exact coordinate formula for the normalized discrete Hilbert transform `hilbertTransform`. -/
theorem hilbertTransform_apply_coord (a : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℤ) :
    hilbertTransform a m =
      (Real.pi : ℂ)⁻¹ * ∑' n : ℤ, if n = m then 0 else a n / ((m : ℂ) - (n : ℂ)) := by
  have hsum := hasSum_coord_of_repr_symm_eq fourierBasis_repr_symm_hilbertTransform a m
  have hcoeff (n : ℤ) :
      fourierCoeff (sawtoothSymbolLp : AddCircle (2 * Real.pi) → ℂ) (m - n) =
        if n = m then 0 else (Real.pi : ℂ)⁻¹ * ((m : ℂ) - (n : ℂ))⁻¹ := by
    rw [fourierCoeff_congr_ae coeFn_sawtoothSymbolLp, fourierCoeff_sawtoothSymbol]
    by_cases hnm : n = m
    · subst hnm; simp
    · have hmn : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
      simp only [hnm, hmn, ↓reduceIte, Int.cast_sub, one_div, mul_inv]
  rw [← hsum.tsum_eq]
  have hterm : (fun n : ℤ ↦ a n *
      fourierCoeff (sawtoothSymbolLp : AddCircle (2 * Real.pi) → ℂ) (m - n)) =
      fun n : ℤ ↦ (Real.pi : ℂ)⁻¹ * if n = m then 0 else a n / ((m : ℂ) - (n : ℂ)) := by
    ext n; rw [hcoeff n]; split_ifs <;> simp [div_eq_mul_inv, mul_comm, mul_assoc]
  rw [hterm, tsum_mul_left]

/-- Exact coordinate formula for the $\pi$-scaled discrete Hilbert transform
`piHilbertTransform`. -/
theorem piHilbertTransform_apply_coord (a : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℤ) :
    piHilbertTransform a m =
      ∑' n : ℤ, if n = m then 0 else a n / ((m : ℂ) - (n : ℂ)) := by
  rw [piHilbertTransform_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    hilbertTransform_apply_coord, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]

/-- Action of `hilbertTransform` on a standard basis vector `lp.single 2 n c`. -/
theorem hilbertTransform_single (n m : ℤ) (c : ℂ) :
    hilbertTransform (lp.single 2 n c) m =
      if m = n then 0 else c / ((Real.pi : ℂ) * ((m : ℂ) - (n : ℂ))) := by
  rw [hilbertTransform_apply_coord]
  have hsingle : (∑' j : ℤ,
      if j = m then 0 else lp.single (E := fun _ : ℤ ↦ ℂ) 2 n c j / ((m : ℂ) - (j : ℂ))) =
      if n = m then 0 else c / ((m : ℂ) - (n : ℂ)) := by
    rw [tsum_eq_single n]
    · simp
    · intro j hj
      rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 n c hj]
      simp
  rw [hsingle]
  by_cases hmn : m = n
  · simp [hmn]
  · simp only [hmn, Ne.symm hmn, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]

/-- Action of `piHilbertTransform` on a standard basis vector `lp.single 2 n c`. -/
theorem piHilbertTransform_single (n m : ℤ) (c : ℂ) :
    piHilbertTransform (lp.single 2 n c) m =
      if m = n then 0 else c / ((m : ℂ) - (n : ℂ)) := by
  rw [piHilbertTransform_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hilbertTransform_single]
  by_cases hmn : m = n
  · simp [hmn]
  · simp only [hmn, ↓reduceIte]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-! ### 3. Schur's Norm Theorem, Grafakos's Strict Inequality, and Skew-Adjointness -/

/-- Upper bound `‖hilbertTransform a‖ ≤ ‖a‖` for all `a ∈ ℓ²(ℤ, ℂ)`. -/
theorem norm_hilbertTransform_apply_le (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖hilbertTransform a‖ ≤ ‖a‖ := by
  calc ‖hilbertTransform a‖
      = ‖(fourierBasis (T := 2 * Real.pi)).repr.symm (hilbertTransform a)‖ :=
          ((fourierBasis (T := 2 * Real.pi)).repr.symm.norm_map _).symm
    _ = ‖(sawtoothSymbolLp • (fourierBasis (T := 2 * Real.pi)).repr.symm a : Lp ℂ 2 _)‖ := by
          rw [fourierBasis_repr_symm_hilbertTransform]
    _ ≤ ‖sawtoothSymbolLp‖ * ‖(fourierBasis (T := 2 * Real.pi)).repr.symm a‖ :=
          Lp.norm_smul_le _ _
    _ ≤ 1 * ‖(fourierBasis (T := 2 * Real.pi)).repr.symm a‖ :=
          mul_le_mul_of_nonneg_right norm_sawtoothSymbolLp_le_one (norm_nonneg _)
    _ = ‖a‖ := by rw [one_mul, (fourierBasis (T := 2 * Real.pi)).repr.symm.norm_map]

/-- Schur's upper bound: `‖hilbertTransform‖ ≤ 1`. -/
theorem norm_hilbertTransform_le : ‖hilbertTransform‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    simpa only [one_mul] using norm_hilbertTransform_apply_le a

/-- Schur's norm theorem for `hilbertTransform`: `‖hilbertTransform‖ = 1`. -/
theorem norm_hilbertTransform_eq : ‖hilbertTransform‖ = 1 := by
  refine le_antisymm norm_hilbertTransform_le (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set δ : ℝ := Real.pi / ((n : ℝ) + 1)
  have hδpos : 0 < δ := by positivity
  have hδpi : δ ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  let g : ℝ → ℂ := Set.indicator (Ioo 0 δ) (1 : ℝ → ℂ)
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hg_mem : MemLp g 2 (volume.restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) := by
    have hm : Measurable g := measurable_const.indicator measurableSet_Ioo
    refine (memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ ?_))
      |>.mono_exponent le_top
    by_cases hθ : θ ∈ Ioo 0 δ <;> simp [g, hθ]
  let f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _) :=
    hg_mem.memLp_liftIoc.haarAddCircle.toLp (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) g)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hint0 : ∫ θ, f θ ∂AddCircle.haarAddCircle = 0 := by
      simp [integral_congr_ae (h0 ▸ Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle)]
    have hint_eq : ∫ θ, f θ ∂AddCircle.haarAddCircle =
        (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..(-Real.pi + 2 * Real.pi), g θ := by
      rw [integral_congr_ae hg_mem.memLp_liftIoc.haarAddCircle.coeFn_toLp,
        AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral]
    have hval : ∫ θ in (-Real.pi)..(-Real.pi + 2 * Real.pi), g θ = (δ : ℂ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Ioo_subset_Ioc_self.trans
          (Ioc_subset_Ioc (by linarith [Real.pi_pos]) (by linarith [hδpi])))]
      simp [Real.volume_real_Ioo_of_le hδpos.le]
    rw [hint0, hval, Complex.real_smul, eq_comm, mul_eq_zero] at hint_eq
    rcases hint_eq with hpi0 | hδ0
    · exact inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Complex.ofReal_eq_zero.mp hpi0)
    · exact hδpos.ne' (Complex.ofReal_eq_zero.mp hδ0)
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  set c : ℝ := 1 - 1 / ((n : ℝ) + 1)
  have hc_nn : 0 ≤ c := by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hpoint : ∀ᵐ θ ∂AddCircle.haarAddCircle,
      ‖(c • f : Lp ℂ 2 _) θ‖ ≤ ‖(sawtoothSymbolLp • f : Lp ℂ 2 _) θ‖ := by
    filter_upwards [coeFn_sawtoothSymbolLp, hg_mem.memLp_liftIoc.haarAddCircle.coeFn_toLp,
      Lp.coeFn_smul c f, Lp.coeFn_lpSMul (r := 2) sawtoothSymbolLp f]
      with θ hsym hf_eq hcf hmul
    rw [hcf, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc_nn, hmul, Pi.smul_apply',
      smul_eq_mul, hsym, norm_mul]
    let x := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ).1
    have hx : x ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ).2
    have hθx : θ = (x : AddCircle (2 * Real.pi)) := AddCircle.coe_equivIoc.symm
    by_cases hx_mem : x ∈ Ioo 0 δ
    · have hnorm_sym : c ≤ ‖sawtoothSymbol θ‖ := by
        rw [hθx, sawtoothSymbol_coe_of_Ioo_pos hx_mem.1 (hx_mem.2.trans_le hδpi),
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hx_le : x / Real.pi ≤ 1 / ((n : ℝ) + 1) := by
          rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
          calc x * ((n : ℝ) + 1) ≤ δ * ((n : ℝ) + 1) := by gcongr; exact hx_mem.2.le
            _ = 1 * Real.pi := by dsimp only [δ]; field_simp
        have hpos1 : 0 ≤ 1 - x / Real.pi := by
          linarith [(div_le_one Real.pi_pos).mpr (hx_mem.2.le.trans hδpi)]
        rw [abs_of_nonneg hpos1]; dsimp only [c]; linarith
      exact mul_le_mul_of_nonneg_right hnorm_sym (norm_nonneg _)
    · have hfx0 : f θ = 0 := by rw [hf_eq, hθx, AddCircle.liftIoc_coe_apply hx]; simp [g, hx_mem]
      simp [hfx0]
  have hnorm_le : c * ‖f‖ ≤ ‖(sawtoothSymbolLp • f : Lp ℂ 2 _)‖ := by
    have he := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable (c • f)) hpoint
    have hcf_norm : c * ‖f‖ = ‖(c • f : Lp ℂ 2 _)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc_nn]
    rw [hcf_norm, Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) he
  have hop : c * ‖f‖ ≤ ‖hilbertTransform‖ * ‖f‖ := by
    calc c * ‖f‖ ≤ ‖(sawtoothSymbolLp • f : Lp ℂ 2 _)‖ := hnorm_le
      _ = ‖hilbertTransform ((fourierBasis (T := 2 * Real.pi)).repr f)‖ := by
          rw [hilbertTransform_apply, LinearIsometryEquiv.symm_apply_apply,
            LinearIsometryEquiv.norm_map]
      _ ≤ ‖hilbertTransform‖ * ‖(fourierBasis (T := 2 * Real.pi)).repr f‖ :=
          hilbertTransform.le_opNorm _
      _ = ‖hilbertTransform‖ * ‖f‖ := by rw [(fourierBasis (T := 2 * Real.pi)).repr.norm_map]
  have hc_le : c ≤ ‖hilbertTransform‖ := le_of_mul_le_mul_right hop hf_pos
  dsimp only [c] at hc_le
  linarith

/-- Schur's norm theorem for `piHilbertTransform`: `‖piHilbertTransform‖ = Real.pi`. -/
theorem norm_piHilbertTransform_eq : ‖piHilbertTransform‖ = Real.pi := by
  rw [piHilbertTransform_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    norm_hilbertTransform_eq, mul_one]

/-- Grafakos's strict inequality: for every nonzero `a ∈ ℓ²(ℤ, ℂ)`,
`‖hilbertTransform a‖ < ‖a‖`. -/
theorem norm_hilbertTransform_apply_lt {a : lp (fun _ : ℤ ↦ ℂ) 2} (ha : a ≠ 0) :
    ‖hilbertTransform a‖ < ‖a‖ := by
  refine lt_of_not_ge fun hge ↦ ?_
  let f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _) :=
    (fourierBasis (T := 2 * Real.pi)).repr.symm a
  have hf_ne : f ≠ 0 := fun hf0 ↦
    ha ((fourierBasis (T := 2 * Real.pi)).repr.symm.injective (by simpa [f] using hf0))
  let g : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _) := sawtoothSymbolLp • f
  have hnorm_sq_eq (u : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _)) :
      ‖u‖ ^ 2 = ∫ θ, ‖u θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have h := congrArg Complex.re (L2.inner_def u u)
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq,
      ← integral_re (L2.integrable_inner u u)] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    exact inner_self_eq_norm_sq (u θ)
  have hsq_le : ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    calc ‖f‖ ^ 2 = ‖a‖ ^ 2 := by rw [(fourierBasis (T := 2 * Real.pi)).repr.symm.norm_map]
      _ ≤ ‖hilbertTransform a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg a) hge 2
      _ = ‖g‖ ^ 2 := by
          rw [hilbertTransform_apply, LinearIsometryEquiv.norm_map]
  have hint_f : Integrable (fun θ ↦ ‖f θ‖ ^ 2) AddCircle.haarAddCircle :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hint_g : Integrable (fun θ ↦ ‖g θ‖ ^ 2) AddCircle.haarAddCircle :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hdiff_ae : (fun θ ↦ ‖f θ‖ ^ 2 - ‖g θ‖ ^ 2) =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ (1 - ‖sawtoothSymbol θ‖ ^ 2) * ‖f θ‖ ^ 2 := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) sawtoothSymbolLp f, coeFn_sawtoothSymbolLp]
      with θ hg hsym
    dsimp only [g]; rw [hg, Pi.smul_apply', smul_eq_mul, hsym, norm_mul, mul_pow]; ring
  have hdiff_int : Integrable (fun θ ↦ (1 - ‖sawtoothSymbol θ‖ ^ 2) * ‖f θ‖ ^ 2)
      AddCircle.haarAddCircle := (hint_f.sub hint_g).congr hdiff_ae
  have hdiff_nonpos :
      ∫ θ, (1 - ‖sawtoothSymbol θ‖ ^ 2) * ‖f θ‖ ^ 2 ∂AddCircle.haarAddCircle ≤ 0 := by
    rw [← integral_congr_ae hdiff_ae, integral_sub hint_f hint_g, ← hnorm_sq_eq f, ← hnorm_sq_eq g]
    linarith
  have hdiff_nonneg : ∀ θ : AddCircle (2 * Real.pi),
      0 ≤ (1 - ‖sawtoothSymbol θ‖ ^ 2) * ‖f θ‖ ^ 2 := fun θ ↦ by
    have hlt := norm_sawtoothSymbol_lt_one θ
    exact mul_nonneg (by nlinarith [norm_nonneg (sawtoothSymbol θ)]) (sq_nonneg _)
  have hae_zero := (integral_eq_zero_iff_of_nonneg hdiff_nonneg hdiff_int).mp
    (le_antisymm hdiff_nonpos (integral_nonneg hdiff_nonneg))
  refine hf_ne (Lp.ext ?_)
  filter_upwards [hae_zero, Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle] with θ hθ hz
  have hlt := norm_sawtoothSymbol_lt_one θ
  have h1 : 0 < 1 - ‖sawtoothSymbol θ‖ ^ 2 := by nlinarith [norm_nonneg (sawtoothSymbol θ)]
  have hsq0 : ‖f θ‖ ^ 2 = 0 := (mul_eq_zero.mp hθ).resolve_left h1.ne'
  rw [hz, Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Grafakos's strict inequality for `piHilbertTransform`: for every nonzero `a ∈ ℓ²(ℤ, ℂ)`,
`‖piHilbertTransform a‖ < Real.pi * ‖a‖`. -/
theorem norm_piHilbertTransform_apply_lt {a : lp (fun _ : ℤ ↦ ℂ) 2} (ha : a ≠ 0) :
    ‖piHilbertTransform a‖ < Real.pi * ‖a‖ := by
  rw [piHilbertTransform_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_lt_mul_of_pos_left (norm_hilbertTransform_apply_lt ha) Real.pi_pos

/-- Skew-adjointness of `hilbertTransform`: `hilbertTransform† = -hilbertTransform`. -/
@[simp]
theorem adjoint_hilbertTransform :
    ContinuousLinearMap.adjoint hilbertTransform = -hilbertTransform := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b ↦ ?_).symm
  rw [neg_apply, inner_neg_left]
  calc -⟪hilbertTransform a, b⟫_ℂ
      = -⟪sawtoothSymbolLp • (fourierBasis (T := 2 * Real.pi)).repr.symm a,
            (fourierBasis (T := 2 * Real.pi)).repr.symm b⟫_ℂ := by
          rw [← (fourierBasis (T := 2 * Real.pi)).repr.symm.inner_map_map (hilbertTransform a) b,
            fourierBasis_repr_symm_hilbertTransform]
    _ = ⟪(fourierBasis (T := 2 * Real.pi)).repr.symm a,
            sawtoothSymbolLp • (fourierBasis (T := 2 * Real.pi)).repr.symm b⟫_ℂ := by
          rw [L2.inner_def, L2.inner_def, ← integral_neg]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_lpSMul (r := 2) sawtoothSymbolLp
              ((fourierBasis (T := 2 * Real.pi)).repr.symm a),
            Lp.coeFn_lpSMul (r := 2) sawtoothSymbolLp
              ((fourierBasis (T := 2 * Real.pi)).repr.symm b),
            coeFn_sawtoothSymbolLp] with θ h1 h2 hsym
          rw [h1, h2, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, hsym]
          simp only [RCLike.inner_apply, map_mul, ← Complex.star_def, star_sawtoothSymbol_eq_neg]
          ring
    _ = ⟪a, hilbertTransform b⟫_ℂ := by
          rw [← (fourierBasis (T := 2 * Real.pi)).repr.symm.inner_map_map a (hilbertTransform b),
            fourierBasis_repr_symm_hilbertTransform]

/-- Skew-adjointness of `piHilbertTransform`: `piHilbertTransform† = -piHilbertTransform`. -/
@[simp]
theorem adjoint_piHilbertTransform :
    ContinuousLinearMap.adjoint piHilbertTransform = -piHilbertTransform := by
  rw [piHilbertTransform_def, map_smulₛₗ, Complex.conj_ofReal, adjoint_hilbertTransform, smul_neg]

end Operator

/-! ### 4. Unitary Exponential Group and De Carli--Samad Explicit Formulas -/

section ExponentialGroup

/-- Complex exponential of `z * π * sawtoothSymbol` on `AddCircle (2 * Real.pi)`. -/
def expSawtooth (z : ℂ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  Complex.exp ((z * (Real.pi : ℂ)) * sawtoothSymbol θ)

/-- Definitional expansion of `DiscreteHilbert.expSawtooth`. -/
theorem expSawtooth_def (z : ℂ) (θ : AddCircle (2 * Real.pi)) :
    expSawtooth z θ = Complex.exp ((z * (Real.pi : ℂ)) * sawtoothSymbol θ) := by
  rfl

/-- `expSawtooth z` belongs to `L^∞(AddCircle (2 * Real.pi))` wrt `haarAddCircle`. -/
theorem memLp_expSawtooth (z : ℂ) :
    MemLp (expSawtooth z) ∞ (@AddCircle.haarAddCircle (2 * Real.pi) _) := by
  have hsaw : Measurable sawtoothSymbol :=
    (measurable_sawtoothRaw.comp measurable_subtype_coe).comp
      (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).measurable
  have hexp_meas : Measurable (expSawtooth z) :=
    Complex.continuous_exp.measurable.comp (hsaw.const_mul (z * (Real.pi : ℂ)))
  refine memLp_top_of_bound hexp_meas.aestronglyMeasurable
    (Real.exp (Real.pi * ‖z‖)) (Eventually.of_forall fun θ ↦ ?_)
  dsimp only [expSawtooth]
  rw [Complex.norm_exp, Real.exp_le_exp]
  calc ((z * (Real.pi : ℂ)) * sawtoothSymbol θ).re
      ≤ ‖(z * (Real.pi : ℂ)) * sawtoothSymbol θ‖ := Complex.re_le_norm _
    _ = ‖z‖ * Real.pi * ‖sawtoothSymbol θ‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ ‖z‖ * Real.pi * 1 :=
        mul_le_mul_of_nonneg_left (norm_sawtoothSymbol_le_one θ) (by positivity)
    _ = Real.pi * ‖z‖ := by ring

/-- The complex exponential family `e^{z H}` generated by `piHilbertTransform`. -/
def hilbertExp (z : ℂ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  NormedSpace.exp (z • piHilbertTransform)

/-- Definitional expansion of `DiscreteHilbert.hilbertExp`. -/
theorem hilbertExp_def (z : ℂ) :
    hilbertExp z = NormedSpace.exp (z • piHilbertTransform) := by
  rfl

/-- At `z = 0`, `hilbertExp 0` is the identity operator. -/
@[simp]
theorem hilbertExp_zero :
    hilbertExp 0 = ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) := by
  rw [hilbertExp_def, zero_smul ℂ piHilbertTransform, NormedSpace.exp_zero,
    ContinuousLinearMap.one_def]

/-- Multiplicative law for `hilbertExp`: `hilbertExp (w + z) = hilbertExp w ∘ hilbertExp z`. -/
@[simp]
theorem hilbertExp_add (w z : ℂ) :
    hilbertExp (w + z) = (hilbertExp w).comp (hilbertExp z) := by
  rw [hilbertExp_def, hilbertExp_def, hilbertExp_def,
    NormedSpace.exp_add_smul piHilbertTransform w z, ContinuousLinearMap.mul_def]

/-- Pointwise multiplicative law for `hilbertExp`. -/
theorem hilbertExp_add_apply (w z : ℂ) (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    hilbertExp (w + z) a = hilbertExp w (hilbertExp z a) := by
  rw [hilbertExp_add, ContinuousLinearMap.comp_apply]

private lemma fourierBasis_repr_symm_pow_smul_piHilbertTransform
    (z : ℂ) (a : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℕ) :
    (fourierBasis (T := 2 * Real.pi)).repr.symm (((z • piHilbertTransform) ^ k) a)
      =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ ((z * (Real.pi : ℂ)) * sawtoothSymbol θ) ^ k *
        ((fourierBasis (T := 2 * Real.pi)).repr.symm a) θ := by
  induction k with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, piHilbertTransform_apply, smul_smul, map_smul,
      fourierBasis_repr_symm_hilbertTransform]
    filter_upwards [Lp.coeFn_smul (z * (Real.pi : ℂ))
        (sawtoothSymbolLp • (fourierBasis (T := 2 * Real.pi)).repr.symm
          (((z • piHilbertTransform) ^ k) a) : Lp ℂ 2 _),
      Lp.coeFn_lpSMul (r := 2) sawtoothSymbolLp
        ((fourierBasis (T := 2 * Real.pi)).repr.symm (((z • piHilbertTransform) ^ k) a)),
      coeFn_sawtoothSymbolLp, ih] with θ h1 h2 hsym hk
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.smul_apply', smul_eq_mul, hsym, hk, pow_succ']
    ring

private lemma fourierBasis_repr_symm_expPartialSum
    (z : ℂ) (a : lp (fun _ : ℤ ↦ ℂ) 2) (N : ℕ) :
    ((fourierBasis (T := 2 * Real.pi)).repr.symm
      (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹ • ((z • piHilbertTransform) ^ k)) a) :
        AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ (∑ k ∈ Finset.range N,
        (k.factorial : ℂ)⁻¹ * ((z * (Real.pi : ℂ)) * sawtoothSymbol θ) ^ k) *
        ((fourierBasis (T := 2 * Real.pi)).repr.symm a) θ := by
  induction N with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle] with θ h0
    simp [Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    have hstep : (fourierBasis (T := 2 * Real.pi)).repr.symm
        (((N.factorial : ℂ)⁻¹ • ((z • piHilbertTransform) ^ N)) a) =
        (N.factorial : ℂ)⁻¹ • (fourierBasis (T := 2 * Real.pi)).repr.symm
          (((z • piHilbertTransform) ^ N) a) := by
      change (fourierBasis (T := 2 * Real.pi)).repr.symm
        ((N.factorial : ℂ)⁻¹ • (((z • piHilbertTransform) ^ N) a)) = _
      exact map_smul ((fourierBasis (T := 2 * Real.pi)).repr.symm)
        (N.factorial : ℂ)⁻¹ (((z • piHilbertTransform) ^ N) a)
    rw [Finset.sum_range_succ, map_add, hstep]
    filter_upwards
      [Lp.coeFn_add (E := ℂ) (p := 2) (μ := AddCircle.haarAddCircle) _ _,
      Lp.coeFn_smul (N.factorial : ℂ)⁻¹ ((fourierBasis (T := 2 * Real.pi)).repr.symm
        (((z • piHilbertTransform) ^ N) a)),
      fourierBasis_repr_symm_pow_smul_piHilbertTransform z a N, ih]
      with θ hadd hsmul hpow hrest
    rw [hadd, Pi.add_apply, hrest, hsmul, Pi.smul_apply, smul_eq_mul, hpow, Finset.sum_range_succ]
    ring

private lemma norm_exp_sub_partialSum_le (R : ℝ) {w : ℂ} (hw : ‖w‖ ≤ R) (N : ℕ) :
    ‖Complex.exp w - ∑ k ∈ Finset.range N, (k.factorial : ℂ)⁻¹ * w ^ k‖ ≤
      Real.exp R - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * R ^ k := by
  have hw_sum : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * w ^ k) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) w
  have hw_tail : HasSum (fun k : ℕ ↦ ((k + N).factorial : ℂ)⁻¹ * w ^ (k + N))
      (Complex.exp w - ∑ k ∈ Finset.range N, (k.factorial : ℂ)⁻¹ * w ^ k) :=
    (hasSum_nat_add_iff' N).mpr hw_sum
  have hR_sum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * R ^ k) (Real.exp R) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R
  have hR_tail : HasSum (fun k : ℕ ↦ ((k + N).factorial : ℝ)⁻¹ * R ^ (k + N))
      (Real.exp R - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * R ^ k) :=
    (hasSum_nat_add_iff' N).mpr hR_sum
  rw [← hw_tail.tsum_eq, ← hR_tail.tsum_eq]
  refine (norm_tsum_le_tsum_norm hw_tail.summable.norm).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hw_tail.summable.norm hR_tail.summable
  rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  gcongr

/-- Spectral multiplier identity for `hilbertExp z` for arbitrary `z : ℂ`. -/
theorem hilbertExp_eq_multiplier (z : ℂ) (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    hilbertExp z a =
      (fourierBasis (T := 2 * Real.pi)).repr
        ((memLp_expSawtooth z).toLp (expSawtooth z) •
          (fourierBasis (T := 2 * Real.pi)).repr.symm a : Lp ℂ 2 _) := by
  let f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _) :=
    (fourierBasis (T := 2 * Real.pi)).repr.symm a
  let target : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _) :=
    (memLp_expSawtooth z).toLp (expSawtooth z) • f
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • ((z • piHilbertTransform) ^ k)) a)
      (hilbertExp z a) := by
    rw [hilbertExp_def]
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • piHilbertTransform)).mapL
      (ContinuousLinearMap.apply ℂ (lp (fun _ : ℤ ↦ ℂ) 2) a)
    refine h0.congr_fun fun k ↦ ?_
    simp [ContinuousLinearMap.apply_apply]
  have htend_lhs : Tendsto (fun N : ℕ ↦ (fourierBasis (T := 2 * Real.pi)).repr.symm
      (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹ • ((z • piHilbertTransform) ^ k)) a))
      atTop (𝓝 ((fourierBasis (T := 2 * Real.pi)).repr.symm (hilbertExp z a))) :=
    ((fourierBasis (T := 2 * Real.pi)).repr.symm.continuous.tendsto (hilbertExp z a)).comp
      hsum.tendsto_sum_nat
  let R : ℝ := Real.pi * ‖z‖
  have htend_tail : Tendsto (fun N : ℕ ↦
      Real.exp R - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * R ^ k) atTop (𝓝 0) := by
    have hR_sum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * R ^ k) (Real.exp R) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R
    simpa [sub_self] using (tendsto_const_nhds (x := Real.exp R)).sub hR_sum.tendsto_sum_nat
  have htend_rhs : Tendsto (fun N : ℕ ↦ (fourierBasis (T := 2 * Real.pi)).repr.symm
      (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹ • ((z • piHilbertTransform) ^ k)) a))
      atTop (𝓝 target) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases eq_or_ne ‖f‖ 0 with hf0 | hf0
    · refine Eventually.of_forall fun N ↦ ?_
      have ha0 : a = 0 := (fourierBasis (T := 2 * Real.pi)).repr.symm.injective
        (by simpa [f] using norm_eq_zero.mp hf0)
      subst ha0; simpa [target, f] using hε
    have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    filter_upwards [Metric.tendsto_nhds.mp htend_tail (ε / ‖f‖) (div_pos hε hfpos)] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    let sN : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _) :=
      (fourierBasis (T := 2 * Real.pi)).repr.symm
        (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹ • ((z • piHilbertTransform) ^ k)) a)
    let gN : AddCircle (2 * Real.pi) → ℂ := fun θ ↦
      ∑ k ∈ Finset.range N, (k.factorial : ℂ)⁻¹ * ((z * (Real.pi : ℂ)) * sawtoothSymbol θ) ^ k
    have hbound (θ : AddCircle (2 * Real.pi)) :
        ‖expSawtooth z θ - gN θ‖ ≤
          Real.exp R - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * R ^ k := by
      refine norm_exp_sub_partialSum_le R ?_ N
      calc ‖(z * (Real.pi : ℂ)) * sawtoothSymbol θ‖
          = ‖z‖ * Real.pi * ‖sawtoothSymbol θ‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        _ ≤ ‖z‖ * Real.pi * 1 :=
            mul_le_mul_of_nonneg_left (norm_sawtoothSymbol_le_one θ) (by positivity)
        _ = R := by dsimp only [R]; ring
    set M : ℝ := Real.exp R - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * R ^ k
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbound 0)
    have hdiff_ae :
        ((target - sN : Lp ℂ 2 _) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun θ ↦ (expSawtooth z θ - gN θ) * f θ := by
      filter_upwards [Lp.coeFn_sub target sN,
        Lp.coeFn_lpSMul (r := 2) ((memLp_expSawtooth z).toLp (expSawtooth z)) f,
        (memLp_expSawtooth z).coeFn_toLp, fourierBasis_repr_symm_expPartialSum z a N]
        with θ hsub hmul hexp hsN
      rw [hsub, Pi.sub_apply, hmul, Pi.smul_apply', smul_eq_mul, hexp, hsN, sub_mul]
    have hnorm_diff : ‖target - sN‖ ≤ M * ‖f‖ := by
      have hmeas_diff : AEStronglyMeasurable
          (fun θ ↦ (expSawtooth z θ - gN θ) * f θ) AddCircle.haarAddCircle :=
        (Lp.aestronglyMeasurable (target - sN : Lp ℂ 2 _)).congr hdiff_ae
      have he : eLpNorm (target - sN : Lp ℂ 2 _) 2 AddCircle.haarAddCircle ≤
          ENNReal.ofReal M * eLpNorm f 2 AddCircle.haarAddCircle := by
        rw [eLpNorm_congr_ae hdiff_ae]
        calc eLpNorm (fun θ ↦ (expSawtooth z θ - gN θ) * f θ) 2 AddCircle.haarAddCircle
            ≤ eLpNorm (fun θ ↦ M * ‖f θ‖) 2 AddCircle.haarAddCircle := by
                refine eLpNorm_mono_ae hmeas_diff (Eventually.of_forall fun θ ↦ ?_)
                rw [norm_mul, norm_mul, Real.norm_of_nonneg hM_nn, norm_norm]
                exact mul_le_mul_of_nonneg_right (hbound θ) (norm_nonneg _)
          _ = ENNReal.ofReal M * eLpNorm f 2 AddCircle.haarAddCircle := by
              have h1 := eLpNorm_const_smul M (fun θ ↦ ‖f θ‖) 2 AddCircle.haarAddCircle
              rw [Real.eNorm_eq_ofReal hM_nn,
                eLpNorm_norm _ (Lp.aestronglyMeasurable f)] at h1
              exact h1
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hM_nn, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (by finiteness) he
    rw [dist_comm, dist_eq_norm]
    exact hnorm_diff.trans_lt
      ((mul_lt_mul_of_pos_right (by rwa [abs_of_nonneg hM_nn] at hN) hfpos).trans_eq
        (div_mul_cancel₀ ε hf0))
  have heq := tendsto_nhds_unique htend_lhs htend_rhs
  exact (fourierBasis (T := 2 * Real.pi)).repr.symm.injective
    (by simpa [target, LinearIsometryEquiv.symm_apply_apply] using heq)

/-- For `t : ℝ`, `hilbertExp (t : ℂ)` corresponds via `fourierBasis.repr` to multiplication by
`θ ↦ Complex.exp ((t * Real.pi : ℂ) * sawtoothSymbol θ)`. -/
theorem hilbertExp_real_eq_multiplier (t : ℝ) (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    hilbertExp (t : ℂ) a =
      (fourierBasis (T := 2 * Real.pi)).repr
        ((memLp_expSawtooth (t : ℂ)).toLp (expSawtooth (t : ℂ)) •
          (fourierBasis (T := 2 * Real.pi)).repr.symm a : Lp ℂ 2 _) :=
  hilbertExp_eq_multiplier (t : ℂ) a

/-- The strongly continuous one-parameter group `t ↦ hilbertExp (t : ℂ)` on `ℓ²(ℤ, ℂ)`. -/
def hilbertGroup :
    @TauCeti.Semigroups.StronglyContinuousGroup (lp (fun _ : ℤ ↦ ℂ) 2) _
      NormedSpace.complexToReal where
  toFun t :=
    { toFun := fun a ↦ hilbertExp (t : ℂ) a
      map_add' := (hilbertExp (t : ℂ)).map_add
      map_smul' := fun r a ↦ by
        change hilbertExp (t : ℂ) ((r : ℂ) • a) = (r : ℂ) • hilbertExp (t : ℂ) a
        exact (hilbertExp (t : ℂ)).map_smul (r : ℂ) a
      cont := (hilbertExp (t : ℂ)).continuous }
  map_zero' := by ext a; simp
  map_add' s t := by ext a; simp
  continuousAt_zero' a := by
    have hcont : Continuous fun z : ℂ ↦ NormedSpace.exp (z • piHilbertTransform) :=
      (differentiable_exp_smul_const ℂ piHilbertTransform).continuous
    exact ((hcont.comp Complex.continuous_ofReal).clm_apply continuous_const).continuousAt

/-- Definitional expansion of `DiscreteHilbert.hilbertGroup`. -/
theorem hilbertGroup_def (t : ℝ) :
    ⇑(hilbertGroup t) = ⇑(hilbertExp (t : ℂ)) := by
  rfl

/-- Pointwise evaluation of `hilbertGroup`. -/
@[simp]
theorem hilbertGroup_apply_apply (t : ℝ) (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    hilbertGroup t a = hilbertExp (t : ℂ) a := by
  rfl

/-- `hilbertGroup` is a unitary strongly continuous one-parameter group on `ℓ²(ℤ, ℂ)`. -/
theorem hilbertGroup_isUnitary : hilbertGroup.IsUnitary := by
  refine TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t a b ↦ ?_
  rw [hilbertGroup_apply_apply, hilbertGroup_apply_apply, hilbertExp_real_eq_multiplier,
    hilbertExp_real_eq_multiplier, (fourierBasis (T := 2 * Real.pi)).repr.inner_map_map,
    ← (fourierBasis (T := 2 * Real.pi)).repr.symm.inner_map_map a b, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
      ((memLp_expSawtooth (t : ℂ)).toLp (expSawtooth (t : ℂ)))
      ((fourierBasis (T := 2 * Real.pi)).repr.symm a),
    Lp.coeFn_lpSMul (r := 2) ((memLp_expSawtooth (t : ℂ)).toLp (expSawtooth (t : ℂ)))
      ((fourierBasis (T := 2 * Real.pi)).repr.symm b),
    (memLp_expSawtooth (t : ℂ)).coeFn_toLp] with θ h1 h2 hexp
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, hexp,
    RCLike.inner_apply, RCLike.inner_apply, map_mul]
  have hunit : starRingEnd ℂ (expSawtooth (t : ℂ) θ) * expSawtooth (t : ℂ) θ = 1 := by
    dsimp only [expSawtooth]
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.star_def, star_sawtoothSymbol_eq_neg]
    have hzero : (t : ℂ) * (Real.pi : ℂ) * -sawtoothSymbol θ +
        (t : ℂ) * (Real.pi : ℂ) * sawtoothSymbol θ = 0 := by ring
    rw [hzero, Complex.exp_zero]
  calc (expSawtooth (t : ℂ) θ * ((fourierBasis (T := 2 * Real.pi)).repr.symm b) θ) *
        (starRingEnd ℂ (expSawtooth (t : ℂ) θ) *
          starRingEnd ℂ (((fourierBasis (T := 2 * Real.pi)).repr.symm a) θ))
      = (starRingEnd ℂ (expSawtooth (t : ℂ) θ) * expSawtooth (t : ℂ) θ) *
          (((fourierBasis (T := 2 * Real.pi)).repr.symm b) θ *
            starRingEnd ℂ (((fourierBasis (T := 2 * Real.pi)).repr.symm a) θ)) := by ring
    _ = ((fourierBasis (T := 2 * Real.pi)).repr.symm b) θ *
          starRingEnd ℂ (((fourierBasis (T := 2 * Real.pi)).repr.symm a) θ) := by
        rw [hunit, one_mul]

/-- Every operator `hilbertExp (t : ℂ)` for `t : ℝ` is an isometry on `ℓ²(ℤ, ℂ)`. -/
theorem norm_hilbertExp_real (t : ℝ) (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖hilbertExp (t : ℂ) a‖ = ‖a‖ := by
  simpa only [hilbertGroup_apply_apply] using hilbertGroup_isUnitary.norm_map t a

/-- The forward semigroup of `hilbertGroup` is complex-linear. -/
theorem hilbertGroup_isComplexLinear : hilbertGroup.toSemigroup.IsComplexLinear :=
  hilbertGroup_isUnitary.isComplexLinear

private lemma complexGenerator_eq_of_orbit_exp
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {U : TauCeti.Semigroups.StronglyContinuousGroup X} (hU : U.IsUnitary)
    (A : X →L[ℂ] X) (happly : ∀ (t : ℝ) (x : X), U t x = NormedSpace.exp ((t : ℂ) • A) x) :
    U.complexGenerator hU = (A : X →ₗ[ℂ] X).toPMap ⊤ := by
  refine U.complexGenerator_eq_of_generator_eq_restrictScalars hU ?_
  have htend : ∀ x : X,
      Tendsto (fun t : ℝ ↦ (1 / t) • (U.toSemigroup.realOperator t x - x))
        (𝓝[>] (0 : ℝ)) (𝓝 ((A.restrictScalars ℝ : X →ₗ[ℝ] X) x)) := by
    intro x
    have hc0 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A))
        (NormedSpace.exp ((0 : ℂ) • A) * A) ((0 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_zero] using hasDerivAt_exp_smul_const A (0 : ℂ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at hc0
    have hc1 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A) x) (A x) ((0 : ℝ) : ℂ) := by
      simpa using hc0.clm_apply (hasDerivAt_const ((0 : ℝ) : ℂ) x)
    have hd : HasDerivAt (fun t : ℝ ↦ U t x) (A x) 0 := by
      refine (((hc1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ)
        Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ happly t x)
    have ht := U.tendsto_of_hasDerivAt_zero hd
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t htpos
    rw [U.toSemigroup_realOperator_of_nonneg htpos.le]
  rw [U.generator_def,
    (U.toSemigroup.generator_eq_toPMap_top_of_forall_tendsto
      (A.restrictScalars ℝ : X →ₗ[ℝ] X) htend).2]
  refine LinearPMap.ext (by ext x; rw [LinearPMap.mem_restrictScalars_domain]; simp) ?_
  intro x _ _
  rw [LinearPMap.restrictScalars_apply]
  rfl

/-- The complex infinitesimal generator of `hilbertGroup` is `piHilbertTransform` on the entire
space `ℓ²(ℤ, ℂ)`. -/
theorem complexGenerator_hilbertGroup :
    hilbertGroup.complexGenerator hilbertGroup_isUnitary =
      (piHilbertTransform : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).toPMap ⊤ :=
  complexGenerator_eq_of_orbit_exp hilbertGroup_isUnitary piHilbertTransform fun _ _ ↦ rfl

private lemma fourierCoeff_expSawtooth_of_not_int {t : ℝ} (ht : ∀ k : ℤ, t ≠ (k : ℝ))
    (j : ℤ) :
    fourierCoeff (expSawtooth (t : ℂ)) j =
      ((Real.sin (Real.pi * t) / Real.pi : ℝ) : ℂ) / ((j : ℂ) + (t : ℂ)) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, one_div, Complex.real_smul]
  have hjtC_ne : (j : ℂ) + (t : ℂ) ≠ 0 := by
    exact_mod_cast (show (j : ℝ) + t ≠ 0 from fun h ↦ ht (-j) (by push_cast; linarith))
  let c : ℂ := -Complex.I * ((j : ℂ) + (t : ℂ))
  have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hjtC_ne
  let fNeg : ℝ → ℂ := fun θ ↦
    Complex.exp (-(t : ℂ) * (Real.pi : ℂ) * Complex.I) * Complex.exp (c * (θ : ℂ))
  let fPos : ℝ → ℂ := fun θ ↦
    Complex.exp ((t : ℂ) * (Real.pi : ℂ) * Complex.I) * Complex.exp (c * (θ : ℂ))
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsplit := intervalIntegral_neg_pi_pi_eq_add fNeg fPos
    (g := fun θ : ℝ ↦ fourier (T := 2 * Real.pi) (-j) (θ : AddCircle (2 * Real.pi)) •
      expSawtooth (t : ℂ) (θ : AddCircle (2 * Real.pi)))
    (fun θ hθ ↦ by
      dsimp only [fNeg, expSawtooth, c]
      rw [smul_eq_mul, fourier_two_pi_coe_apply, sawtoothSymbol_coe_of_Ioo_neg hθ.1 hθ.2,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hpiC]; ring)
    (fun θ hθ ↦ by
      dsimp only [fPos, expSawtooth, c]
      rw [smul_eq_mul, fourier_two_pi_coe_apply, sawtoothSymbol_coe_of_Ioo_pos hθ.1 hθ.2,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hpiC]; ring)
    (by fun_prop) (by fun_prop)
  have hI_neg : ∫ θ in (-Real.pi)..0, fNeg θ =
      Complex.exp (-(t : ℂ) * (Real.pi : ℂ) * Complex.I) *
        ((1 - Complex.exp (c * ((-Real.pi : ℝ) : ℂ))) / c) := by
    simp only [fNeg, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc_ne,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hI_pos : ∫ θ in 0..Real.pi, fPos θ =
      Complex.exp ((t : ℂ) * (Real.pi : ℂ) * Complex.I) *
        ((Complex.exp (c * (Real.pi : ℂ)) - 1) / c) := by
    simp only [fPos, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc_ne,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hexp_neg_c : Complex.exp (-(t : ℂ) * (Real.pi : ℂ) * Complex.I) *
      Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [c]; push_cast; ring
  have hexp_pos_c : Complex.exp ((t : ℂ) * (Real.pi : ℂ) * Complex.I) *
      Complex.exp (c * (Real.pi : ℂ)) =
      Complex.exp (-Complex.I * (j : ℂ) * (Real.pi : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [c]; ring
  have hexp_j_eq : Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ)) =
      Complex.exp (-Complex.I * (j : ℂ) * (Real.pi : ℂ)) := by
    rw [show Complex.I * (j : ℂ) * (Real.pi : ℂ) =
      -Complex.I * (j : ℂ) * (Real.pi : ℂ) + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I j, mul_one]
  rw [hsplit, hI_neg, hI_pos, mul_div_assoc', mul_div_assoc', mul_sub, mul_one, mul_sub, mul_one,
    hexp_neg_c, hexp_pos_c, hexp_j_eq, ← add_div]
  have hnum : Complex.exp (-(t : ℂ) * (Real.pi : ℂ) * Complex.I) -
      Complex.exp (-Complex.I * (j : ℂ) * (Real.pi : ℂ)) +
      (Complex.exp (-Complex.I * (j : ℂ) * (Real.pi : ℂ)) -
      Complex.exp ((t : ℂ) * (Real.pi : ℂ) * Complex.I)) =
      Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_mul,
      show -(t : ℂ) * (Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * (t : ℂ)) * Complex.I by ring,
      show (t : ℂ) * (Real.pi : ℂ) * Complex.I = ((Real.pi : ℂ) * (t : ℂ)) * Complex.I by ring]
    ring
  have hsin : ((Real.sin (Real.pi * t) : ℝ) : ℂ) =
      (Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
  have hsin_eq : Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) =
      -2 * Complex.I * ((Real.sin (Real.pi * t) : ℝ) : ℂ) := by
    rw [hsin]
    calc Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)
        = -(Complex.I * Complex.I) * (Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)) := by
            rw [Complex.I_mul_I, neg_neg, one_mul]
      _ = -2 * Complex.I * ((Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) := by ring
  rw [hnum, hsin_eq]
  dsimp only [c]
  push_cast
  field_simp [hpiC, hjtC_ne]

/-- De Carli--Samad (2016) explicit coordinate formula for `hilbertExp (t : ℂ)` when
`t ∈ ℝ \ ℤ`. -/
theorem hilbertExp_real_apply_coord {t : ℝ} (ht : ∀ k : ℤ, t ≠ (k : ℝ))
    (a : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℤ) :
    hilbertExp (t : ℂ) a m =
      ((Real.sin (Real.pi * t) / Real.pi : ℝ) : ℂ) *
        ∑' n : ℤ, a n / ((m : ℂ) - (n : ℂ) + (t : ℂ)) := by
  have hrepr : ∀ b, (fourierBasis (T := 2 * Real.pi)).repr.symm (hilbertExp (t : ℂ) b) =
      ((memLp_expSawtooth (t : ℂ)).toLp (expSawtooth (t : ℂ)) •
        (fourierBasis (T := 2 * Real.pi)).repr.symm b : Lp ℂ 2 _) := by
    intro b
    rw [hilbertExp_real_eq_multiplier, LinearIsometryEquiv.symm_apply_apply]
  have hsum := hasSum_coord_of_repr_symm_eq hrepr a m
  rw [← hsum.tsum_eq]
  have hterm : (fun n : ℤ ↦ a n *
      fourierCoeff ((memLp_expSawtooth (t : ℂ)).toLp (expSawtooth (t : ℂ)) :
        AddCircle (2 * Real.pi) → ℂ) (m - n)) =
      fun n : ℤ ↦ ((Real.sin (Real.pi * t) / Real.pi : ℝ) : ℂ) *
        (a n / ((m : ℂ) - (n : ℂ) + (t : ℂ))) := by
    ext n
    rw [fourierCoeff_congr_ae (memLp_expSawtooth (t : ℂ)).coeFn_toLp,
      fourierCoeff_expSawtooth_of_not_int ht (m - n)]
    push_cast; ring
  rw [hterm, tsum_mul_left]

/-- De Carli--Samad (2016) explicit coordinate formula for integer times `k : ℤ`:
`hilbertExp (k : ℂ) a m = (-1 : ℂ) ^ k * a (m + k)`. -/
theorem hilbertExp_int_apply_coord (k : ℤ) (a : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℤ) :
    hilbertExp (k : ℂ) a m = (-1 : ℂ) ^ k * a (m + k) := by
  have hexp_zpow : ∀ j : ℤ, Complex.exp ((j : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ j := by
    intro j; rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoeff_k (j : ℤ) :
      fourierCoeff (expSawtooth (k : ℂ)) j = if j = -k then (-1 : ℂ) ^ k else 0 := by
    rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring, one_div, Complex.real_smul]
    let fBoth : ℝ → ℂ := fun θ ↦
      (-1 : ℂ) ^ k * (fourier (T := 2 * Real.pi) (-j) (θ : AddCircle (2 * Real.pi)) •
        fourier (T := 2 * Real.pi) (-k) (θ : AddCircle (2 * Real.pi)))
    have hsplit := intervalIntegral_neg_pi_pi_eq_add fBoth fBoth
      (g := fun θ : ℝ ↦ fourier (T := 2 * Real.pi) (-j) (θ : AddCircle (2 * Real.pi)) •
        expSawtooth (k : ℂ) (θ : AddCircle (2 * Real.pi)))
      (fun θ hθ ↦ by
        dsimp only [fBoth, expSawtooth]
        rw [smul_eq_mul, smul_eq_mul, fourier_two_pi_coe_apply, fourier_two_pi_coe_apply,
          sawtoothSymbol_coe_of_Ioo_neg hθ.1 hθ.2]
        have harg : ((k : ℂ) * (Real.pi : ℂ)) * (-Complex.I * ((1 + θ / Real.pi : ℝ) : ℂ)) =
            ((-k : ℤ) : ℂ) * (Real.pi * Complex.I) + Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ) := by
          push_cast; field_simp [hpiC]; ring
        rw [harg, Complex.exp_add, hexp_zpow (-k), zpow_neg, ← inv_zpow, inv_neg, inv_one]
        ring)
      (fun θ hθ ↦ by
        dsimp only [fBoth, expSawtooth]
        rw [smul_eq_mul, smul_eq_mul, fourier_two_pi_coe_apply, fourier_two_pi_coe_apply,
          sawtoothSymbol_coe_of_Ioo_pos hθ.1 hθ.2]
        have harg : ((k : ℂ) * (Real.pi : ℂ)) * (Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ)) =
            (k : ℂ) * (Real.pi * Complex.I) + Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ) := by
          push_cast; field_simp [hpiC]; ring
        rw [harg, Complex.exp_add, hexp_zpow k]; ring)
      (by fun_prop) (by fun_prop)
    have hsum_int : (∫ x in (-Real.pi)..0, fBoth x) + ∫ x in 0..Real.pi, fBoth x =
        ∫ x in (-Real.pi)..Real.pi, fBoth x :=
      intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hsplit, hsum_int, intervalIntegral.integral_const_mul]
    have hf : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ x in (-Real.pi)..Real.pi,
          fourier (T := 2 * Real.pi) (-j) (x : AddCircle (2 * Real.pi)) •
            fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) =
        fourierCoeff (fourier (T := 2 * Real.pi) (-k)) j := by
      rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),
        show -Real.pi + 2 * Real.pi = Real.pi by ring, one_div, Complex.real_smul]
    rw [mul_left_comm, hf, fourierCoeff_fourier, Pi.single_apply]
    split_ifs <;> simp
  have hrepr : ∀ b, (fourierBasis (T := 2 * Real.pi)).repr.symm (hilbertExp (k : ℂ) b) =
      ((memLp_expSawtooth (k : ℂ)).toLp (expSawtooth (k : ℂ)) •
        (fourierBasis (T := 2 * Real.pi)).repr.symm b : Lp ℂ 2 _) := by
    intro b
    rw [hilbertExp_eq_multiplier, LinearIsometryEquiv.symm_apply_apply]
  have hsum := hasSum_coord_of_repr_symm_eq hrepr a m
  rw [← hsum.tsum_eq]
  have hterm : (fun n : ℤ ↦ a n *
      fourierCoeff ((memLp_expSawtooth (k : ℂ)).toLp (expSawtooth (k : ℂ)) :
        AddCircle (2 * Real.pi) → ℂ) (m - n)) =
      fun n : ℤ ↦ if n = m + k then (-1 : ℂ) ^ k * a (m + k) else 0 := by
    ext n
    rw [fourierCoeff_congr_ae (memLp_expSawtooth (k : ℂ)).coeFn_toLp, hcoeff_k]
    by_cases hnk : n = m + k
    · subst hnk; simp [mul_comm]
    · have hneq : m - n ≠ -k := by omega
      simp [hnk, hneq]
  rw [hterm, tsum_ite_eq]

/-- Complex exponential norm bound `‖hilbertExp z a‖ ≤ Real.exp (Real.pi * ‖z‖) * ‖a‖`. -/
theorem norm_hilbertExp_le (z : ℂ) (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖hilbertExp z a‖ ≤ Real.exp (Real.pi * ‖z‖) * ‖a‖ := by
  have hop : ‖hilbertExp z‖ ≤ Real.exp (Real.pi * ‖z‖) := by
    rw [hilbertExp_def]
    calc ‖NormedSpace.exp (z • piHilbertTransform)‖
        ≤ Real.exp (‖piHilbertTransform‖ * ‖z‖) :=
            TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le piHilbertTransform z
      _ = Real.exp (Real.pi * ‖z‖) := by rw [norm_piHilbertTransform_eq]
  exact (hilbertExp z).le_opNorm a |>.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg a))

end ExponentialGroup

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Witness: `piHilbertTransform (lp.single 2 0 1)` evaluates to `1` at coordinate `1`. -/
theorem piHilbertTransform_single_zero_one :
    piHilbertTransform (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)) 1 = 1 := by
  rw [piHilbertTransform_single]
  simp

/-- Witness: strict inequality of Grafakos holds on `lp.single 2 0 1`. -/
theorem norm_piHilbertTransform_single_zero_lt :
    ‖piHilbertTransform (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ))‖ <
      Real.pi * ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)‖ := by
  refine norm_piHilbertTransform_apply_lt ?_
  intro h
  have h0 := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x 0) h
  simp at h0

/-- Witness: at time `t = 1`, `hilbertExp 1` sends `lp.single 2 0 1` to `-lp.single 2 (-1) 1`. -/
theorem hilbertExp_one_single_zero (m : ℤ) :
    hilbertExp (1 : ℂ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)) m =
      if m = -1 then -1 else 0 := by
  have h := hilbertExp_int_apply_coord 1 (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)) m
  rw [Int.cast_one] at h
  rw [h]
  by_cases hm : m = -1
  · subst hm; simp
  · simp [hm, Pi.single_apply]
    omega

/-- Witness: at time `t = 1 / 2`, `hilbertExp (1 / 2)` evaluates explicitly on `lp.single 2 0 1`. -/
theorem hilbertExp_half_single_zero (m : ℤ) :
    hilbertExp ((1 / 2 : ℝ) : ℂ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)) m =
      2 / ((Real.pi : ℂ) * (2 * (m : ℂ) + 1)) := by
  have hnot : ∀ k : ℤ, (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk ↦ by
    have h2 : (1 : ℤ) = 2 * k := by
      exact_mod_cast (show (1 : ℝ) = 2 * (k : ℝ) by linarith)
    omega
  rw [hilbertExp_real_apply_coord hnot]
  have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [mul_one_div, Real.sin_pi_div_two]
  have hsum : (∑' n : ℤ,
      (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ) n) /
        ((m : ℂ) - (n : ℂ) + ((1 / 2 : ℝ) : ℂ))) =
      1 / ((m : ℂ) + 1 / 2) := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro n hn
      rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ) hn, zero_div]
  rw [hsin, hsum]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm2 : (2 : ℂ) * (m : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (2 * m + 1 : ℤ) ≠ 0 by omega)
  push_cast
  field_simp [hpi, hm2]

end Witnesses

end DiscreteHilbert

end
