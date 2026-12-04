module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.VerticalStirling

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Archimedean Gamma-Ratio Derivatives, Stirling Bounds, and Strip Reciprocal Estimates

This module establishes the archimedean Gamma-ratio calculus, vertical-line polygamma bounds,
iterated-derivative Stirling estimates, critical-line unitarity identities, and uniform
vertical-strip reciprocal bounds for Deligne's archimedean Gamma factors `Complex.Gammaℝ` and
`Complex.Gammaℂ`.

## Main declarations

* `IdelicZeta.scaledGammaRatio`, `archGammaRatioRealEven`, `archGammaRatioRealOdd`,
  `archGammaRatioComplex`, `deligneRatioReal`, `deligneRatioComplex`: parametrized, archimedean,
  and Deligne-normalized Gamma ratios, with `_def`, `_conj`, and bridge identities.
* `IdelicZeta.hasDerivAt_scaledGammaRatio`, `deriv_scaledGammaRatio`,
  `deriv_archGammaRatioRealEven`, `deriv_archGammaRatioRealOdd`, `deriv_archGammaRatioComplex`:
  exact first-derivative formulas in terms of `Complex.digamma`.
* `IdelicZeta.exists_vertical_digamma_bound`, `exists_vertical_polygamma_bound`,
  `iteratedDeriv_comp_affine`: vertical-line digamma/polygamma bounds and affine chain rule.
* `IdelicZeta.exists_vertical_iteratedDeriv_scaledGammaRatio_bound` and specializations
  for `archGammaRatioRealEven`, `archGammaRatioRealOdd`, `archGammaRatioComplex`,
  `deligneRatioReal`, and `deligneRatioComplex`: `k`-th derivative vertical Stirling bounds.
* `IdelicZeta.norm_archGammaRatioRealEven_half`, `norm_archGammaRatioRealOdd_half`,
  `norm_archGammaRatioComplex_half`, `norm_deligneRatioReal_half`,
  `norm_deligneRatioComplex_half`, and `exists_critical_iteratedDeriv_*_bound`: critical-line
  unitarity and `O((log |τ|) ^ k)` derivative bounds on `Re s = 1 / 2`.
* `IdelicZeta.exists_strip_inv_Gammaℝ_bound`, `exists_strip_inv_Gammaℂ_bound`,
  `exists_strip_inv_Gammaℝ_shift_bound`, `exists_strip_inv_Gammaℂ_shift_bound`: uniform
  vertical-strip reciprocal bounds for `Gammaℝ⁻¹` and `Gammaℂ⁻¹`, with arbitrary imaginary shift.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped BigOperators ContDiff Real ComplexConjugate

namespace IdelicZeta

/-! ### 1. Definitions and Bridge Identities -/

section Definitions

/-- Unified parametrized archimedean Gamma ratio `s ↦ Γ(α * s + a) / Γ(b - α * s)`. -/
def scaledGammaRatio (α a b : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma ((α : ℂ) * s + (a : ℂ)) / Complex.Gamma ((b : ℂ) - (α : ℂ) * s)

/-- Definitional unfolding of `scaledGammaRatio`. -/
theorem scaledGammaRatio_def (α a b : ℝ) (s : ℂ) :
    scaledGammaRatio α a b s =
      Complex.Gamma ((α : ℂ) * s + (a : ℂ)) / Complex.Gamma ((b : ℂ) - (α : ℂ) * s) := by rfl

/-- Even real-place archimedean Gamma ratio `s ↦ Γ(s / 2) / Γ((1 - s) / 2)`. -/
def archGammaRatioRealEven (s : ℂ) : ℂ :=
  Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2)

/-- Definitional unfolding of `archGammaRatioRealEven`. -/
theorem archGammaRatioRealEven_def (s : ℂ) :
    archGammaRatioRealEven s = Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2) := by rfl

/-- Odd real-place archimedean Gamma ratio `s ↦ Γ((s + 1) / 2) / Γ((2 - s) / 2)`. -/
def archGammaRatioRealOdd (s : ℂ) : ℂ :=
  Complex.Gamma ((s + 1) / 2) / Complex.Gamma ((2 - s) / 2)

/-- Definitional unfolding of `archGammaRatioRealOdd`. -/
theorem archGammaRatioRealOdd_def (s : ℂ) :
    archGammaRatioRealOdd s = Complex.Gamma ((s + 1) / 2) / Complex.Gamma ((2 - s) / 2) := by rfl

/-- Complex-place archimedean Gamma ratio `s ↦ Γ(s + n / 2) / Γ(1 - s + n / 2)`. -/
def archGammaRatioComplex (n : ℕ) (s : ℂ) : ℂ :=
  Complex.Gamma (s + (n : ℂ) / 2) / Complex.Gamma (1 - s + (n : ℂ) / 2)

/-- Definitional unfolding of `archGammaRatioComplex`. -/
theorem archGammaRatioComplex_def (n : ℕ) (s : ℂ) :
    archGammaRatioComplex n s =
      Complex.Gamma (s + (n : ℂ) / 2) / Complex.Gamma (1 - s + (n : ℂ) / 2) := by rfl

/-- Deligne-normalized real-place Gamma ratio `s ↦ Γ_ℝ(s + ε) / Γ_ℝ(1 - s + ε)`. -/
def deligneRatioReal (ε : ZMod 2) (s : ℂ) : ℂ :=
  Complex.Gammaℝ (s + (ε.val : ℂ)) / Complex.Gammaℝ (1 - s + (ε.val : ℂ))

/-- Definitional unfolding of `deligneRatioReal`. -/
theorem deligneRatioReal_def (ε : ZMod 2) (s : ℂ) :
    deligneRatioReal ε s =
      Complex.Gammaℝ (s + (ε.val : ℂ)) / Complex.Gammaℝ (1 - s + (ε.val : ℂ)) := by rfl

/-- Deligne-normalized complex-place Gamma ratio
`s ↦ Γ_ℂ(s + n / 2) / Γ_ℂ(1 - s + n / 2)`. -/
def deligneRatioComplex (n : ℕ) (s : ℂ) : ℂ :=
  Complex.Gammaℂ (s + (n : ℂ) / 2) / Complex.Gammaℂ (1 - s + (n : ℂ) / 2)

/-- Definitional unfolding of `deligneRatioComplex`. -/
theorem deligneRatioComplex_def (n : ℕ) (s : ℂ) :
    deligneRatioComplex n s =
      Complex.Gammaℂ (s + (n : ℂ) / 2) / Complex.Gammaℂ (1 - s + (n : ℂ) / 2) := by rfl

/-- Bridge expressing `archGammaRatioRealEven` as `scaledGammaRatio (1 / 2) 0 (1 / 2)`. -/
theorem archGammaRatioRealEven_eq_scaledGammaRatio (s : ℂ) :
    archGammaRatioRealEven s = scaledGammaRatio (1 / 2) 0 (1 / 2) s := by
  rw [archGammaRatioRealEven_def, scaledGammaRatio_def]; push_cast; congr 2 <;> ring

/-- Bridge expressing `archGammaRatioRealOdd` as `scaledGammaRatio (1 / 2) (1 / 2) 1`. -/
theorem archGammaRatioRealOdd_eq_scaledGammaRatio (s : ℂ) :
    archGammaRatioRealOdd s = scaledGammaRatio (1 / 2) (1 / 2) 1 s := by
  rw [archGammaRatioRealOdd_def, scaledGammaRatio_def]; push_cast; congr 2 <;> ring

/-- Bridge expressing `archGammaRatioComplex n` as
`scaledGammaRatio 1 ((n : ℝ) / 2) (1 + (n : ℝ) / 2)`. -/
theorem archGammaRatioComplex_eq_scaledGammaRatio (n : ℕ) (s : ℂ) :
    archGammaRatioComplex n s = scaledGammaRatio 1 ((n : ℝ) / 2) (1 + (n : ℝ) / 2) s := by
  rw [archGammaRatioComplex_def, scaledGammaRatio_def]; push_cast; congr 2 <;> ring

/-- Even Deligne real-place ratio equals `π ^ (1 / 2 - s) * archGammaRatioRealEven s`. -/
theorem deligneRatioReal_zero_eq (s : ℂ) :
    deligneRatioReal 0 s = (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * archGammaRatioRealEven s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [deligneRatioReal_def, archGammaRatioRealEven_def, ZMod.val_zero, Nat.cast_zero,
    add_zero, add_zero, Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm,
    ← Complex.cpow_sub _ _ hpi]
  congr 2; ring

/-- Odd Deligne real-place ratio equals `π ^ (1 / 2 - s) * archGammaRatioRealOdd s`. -/
theorem deligneRatioReal_one_eq (s : ℂ) :
    deligneRatioReal 1 s = (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * archGammaRatioRealOdd s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [deligneRatioReal_def, archGammaRatioRealOdd_def, ZMod.val_one, Nat.cast_one,
    Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm, ← Complex.cpow_sub _ _ hpi]
  congr 2
  · ring
  · congr 2; ring

/-- Complex-place Deligne ratio equals `(2 * π) ^ (1 - 2 * s) * archGammaRatioComplex n s`. -/
theorem deligneRatioComplex_eq (n : ℕ) (s : ℂ) :
    deligneRatioComplex n s =
      ((2 : ℂ) * Real.pi) ^ (1 - 2 * s) * archGammaRatioComplex n s := by
  have h2pi : (2 : ℂ) * Real.pi ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [deligneRatioComplex_def, archGammaRatioComplex_def, Complex.Gammaℂ_def, Complex.Gammaℂ_def,
    mul_assoc (2 : ℂ), mul_assoc (2 : ℂ), mul_div_mul_left _ _ two_ne_zero,
    mul_div_mul_comm, ← Complex.cpow_sub _ _ h2pi]
  congr 2; ring

/-- Conjugation symmetry of `scaledGammaRatio`. -/
@[simp]
theorem scaledGammaRatio_conj (α a b : ℝ) (s : ℂ) :
    scaledGammaRatio α a b (conj s) = conj (scaledGammaRatio α a b s) := by
  rw [scaledGammaRatio_def, scaledGammaRatio_def, map_div₀, ← Complex.Gamma_conj,
    ← Complex.Gamma_conj]
  congr 2 <;> simp [map_add, map_sub, map_mul, Complex.conj_ofReal]

/-- Conjugation symmetry of `archGammaRatioRealEven`. -/
@[simp]
theorem archGammaRatioRealEven_conj (s : ℂ) :
    archGammaRatioRealEven (conj s) = conj (archGammaRatioRealEven s) := by
  rw [archGammaRatioRealEven_eq_scaledGammaRatio, archGammaRatioRealEven_eq_scaledGammaRatio,
    scaledGammaRatio_conj]

/-- Conjugation symmetry of `archGammaRatioRealOdd`. -/
@[simp]
theorem archGammaRatioRealOdd_conj (s : ℂ) :
    archGammaRatioRealOdd (conj s) = conj (archGammaRatioRealOdd s) := by
  rw [archGammaRatioRealOdd_eq_scaledGammaRatio, archGammaRatioRealOdd_eq_scaledGammaRatio,
    scaledGammaRatio_conj]

/-- Conjugation symmetry of `archGammaRatioComplex`. -/
@[simp]
theorem archGammaRatioComplex_conj (n : ℕ) (s : ℂ) :
    archGammaRatioComplex n (conj s) = conj (archGammaRatioComplex n s) := by
  rw [archGammaRatioComplex_eq_scaledGammaRatio, archGammaRatioComplex_eq_scaledGammaRatio,
    scaledGammaRatio_conj]

/-- Conjugation symmetry of `deligneRatioReal`. -/
@[simp]
theorem deligneRatioReal_conj (ε : ZMod 2) (s : ℂ) :
    deligneRatioReal ε (conj s) = conj (deligneRatioReal ε s) := by
  rw [deligneRatioReal_def, deligneRatioReal_def, map_div₀, ← Complex.Gammaℝ_conj,
    ← Complex.Gammaℝ_conj]
  congr 2
  · rw [map_add, map_natCast]
  · rw [map_add, map_sub, map_one, map_natCast]

/-- Conjugation symmetry of `deligneRatioComplex`. -/
@[simp]
theorem deligneRatioComplex_conj (n : ℕ) (s : ℂ) :
    deligneRatioComplex n (conj s) = conj (deligneRatioComplex n s) := by
  rw [deligneRatioComplex_def, deligneRatioComplex_def, map_div₀, ← Complex.Gammaℂ_conj,
    ← Complex.Gammaℂ_conj]
  congr 2
  · rw [map_add, map_div₀, map_natCast, map_ofNat]
  · rw [map_add, map_sub, map_one, map_div₀, map_natCast, map_ofNat]

end Definitions

/-! ### 2. First-Derivative Identities -/

section FirstDerivative

/-- Exact derivative of `scaledGammaRatio α a b` at every regular complex point `s` where
neither `α * s + a` nor `b - α * s` is a nonpositive integer. -/
theorem hasDerivAt_scaledGammaRatio {α a b : ℝ} {s : ℂ}
    (h1 : ∀ m : ℕ, (α : ℂ) * s + (a : ℂ) ≠ -(m : ℂ))
    (h2 : ∀ m : ℕ, (b : ℂ) - (α : ℂ) * s ≠ -(m : ℂ)) :
    HasDerivAt (scaledGammaRatio α a b)
      ((α : ℂ) * scaledGammaRatio α a b s *
        (Complex.digamma ((α : ℂ) * s + (a : ℂ)) +
          Complex.digamma ((b : ℂ) - (α : ℂ) * s))) s := by
  have hlin1 : HasDerivAt (fun z : ℂ ↦ (α : ℂ) * z + (a : ℂ)) (α : ℂ) s := by
    simpa using ((hasDerivAt_id s).const_mul (α : ℂ)).add_const (a : ℂ)
  have hlin2 : HasDerivAt (fun z : ℂ ↦ (b : ℂ) - (α : ℂ) * z) (-(α : ℂ)) s := by
    simpa using ((hasDerivAt_id s).const_mul (α : ℂ)).const_sub (b : ℂ)
  have hG1 : HasDerivAt (fun z : ℂ ↦ Complex.Gamma ((α : ℂ) * z + (a : ℂ)))
      (deriv Complex.Gamma ((α : ℂ) * s + (a : ℂ)) * (α : ℂ)) s :=
    (Complex.differentiableAt_Gamma _ h1).hasDerivAt.comp s hlin1
  have hG2 : HasDerivAt (fun z : ℂ ↦ Complex.Gamma ((b : ℂ) - (α : ℂ) * z))
      (deriv Complex.Gamma ((b : ℂ) - (α : ℂ) * s) * (-(α : ℂ))) s :=
    (Complex.differentiableAt_Gamma _ h2).hasDerivAt.comp s hlin2
  have hne1 : Complex.Gamma ((α : ℂ) * s + (a : ℂ)) ≠ 0 := Complex.Gamma_ne_zero h1
  have hne2 : Complex.Gamma ((b : ℂ) - (α : ℂ) * s) ≠ 0 := Complex.Gamma_ne_zero h2
  have hdiv := hG1.div hG2 hne2
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp [scaledGammaRatio_def])).congr_deriv ?_
  rw [scaledGammaRatio_def, Complex.digamma_def, logDeriv_apply, logDeriv_apply]
  field_simp [hne1, hne2]
  ring

/-- Derivative formula for `scaledGammaRatio α a b` in terms of `Complex.digamma`. -/
theorem deriv_scaledGammaRatio {α a b : ℝ} {s : ℂ}
    (h1 : ∀ m : ℕ, (α : ℂ) * s + (a : ℂ) ≠ -(m : ℂ))
    (h2 : ∀ m : ℕ, (b : ℂ) - (α : ℂ) * s ≠ -(m : ℂ)) :
    deriv (scaledGammaRatio α a b) s =
      (α : ℂ) * scaledGammaRatio α a b s *
        (Complex.digamma ((α : ℂ) * s + (a : ℂ)) +
          Complex.digamma ((b : ℂ) - (α : ℂ) * s)) :=
  (hasDerivAt_scaledGammaRatio h1 h2).deriv

/-- Derivative formula for the even real-place archimedean Gamma ratio. -/
theorem deriv_archGammaRatioRealEven {s : ℂ}
    (h1 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) (h2 : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ)) :
    deriv archGammaRatioRealEven s =
      (1 / 2 : ℂ) * archGammaRatioRealEven s *
        (Complex.digamma (s / 2) + Complex.digamma ((1 - s) / 2)) := by
  have ha : ((1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ) = s / 2 := by push_cast; ring
  have hb : ((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * s = (1 - s) / 2 := by push_cast; ring
  rw [funext archGammaRatioRealEven_eq_scaledGammaRatio,
    deriv_scaledGammaRatio (fun m ↦ ha ▸ h1 m) (fun m ↦ hb ▸ h2 m), ha, hb]; push_cast; rfl

/-- Derivative formula for the odd real-place archimedean Gamma ratio. -/
theorem deriv_archGammaRatioRealOdd {s : ℂ}
    (h1 : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ)) (h2 : ∀ m : ℕ, (2 - s) / 2 ≠ -(m : ℂ)) :
    deriv archGammaRatioRealOdd s =
      (1 / 2 : ℂ) * archGammaRatioRealOdd s *
        (Complex.digamma ((s + 1) / 2) + Complex.digamma ((2 - s) / 2)) := by
  have ha : ((1 / 2 : ℝ) : ℂ) * s + ((1 / 2 : ℝ) : ℂ) = (s + 1) / 2 := by push_cast; ring
  have hb : ((1 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * s = (2 - s) / 2 := by push_cast; ring
  rw [funext archGammaRatioRealOdd_eq_scaledGammaRatio,
    deriv_scaledGammaRatio (fun m ↦ ha ▸ h1 m) (fun m ↦ hb ▸ h2 m), ha, hb]; push_cast; rfl

/-- Derivative formula for the complex-place archimedean Gamma ratio. -/
theorem deriv_archGammaRatioComplex (n : ℕ) {s : ℂ}
    (h1 : ∀ m : ℕ, s + (n : ℂ) / 2 ≠ -(m : ℂ)) (h2 : ∀ m : ℕ, 1 - s + (n : ℂ) / 2 ≠ -(m : ℂ)) :
    deriv (archGammaRatioComplex n) s =
      archGammaRatioComplex n s *
        (Complex.digamma (s + (n : ℂ) / 2) + Complex.digamma (1 - s + (n : ℂ) / 2)) := by
  have ha : ((1 : ℝ) : ℂ) * s + (((n : ℝ) / 2 : ℝ) : ℂ) = s + (n : ℂ) / 2 := by push_cast; ring
  have hb : ((1 + (n : ℝ) / 2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * s = 1 - s + (n : ℂ) / 2 := by
    push_cast; ring
  rw [funext (archGammaRatioComplex_eq_scaledGammaRatio n),
    deriv_scaledGammaRatio (fun m ↦ ha ▸ h1 m) (fun m ↦ hb ▸ h2 m), ha, hb]
  push_cast; rw [one_mul]

end FirstDerivative

/-! ### 3. Vertical-Line Polygamma Bounds and Iterated-Derivative Stirling Estimates -/

section PolygammaAndIteratedDeriv

private lemma add_mul_I_add_natCast_ne_zero {c y : ℝ} (hy : y ≠ 0) (k : ℕ) :
    (c : ℂ) + (y : ℂ) * I + (k : ℂ) ≠ 0 :=
  fun h ↦ hy (by simpa using congrArg Complex.im h)

private lemma abs_arg_add_mul_I_le_three_pi_div_four {c y : ℝ} (hy : y ≠ 0) (hcy : |c| ≤ |y|) :
    |((c : ℂ) + (y : ℂ) * I).arg| ≤ Real.pi - Real.pi / 4 := by
  have hpos_case (a t : ℝ) (ht : 0 < t) (hat : |a| ≤ t) :
      |((a : ℂ) + (t : ℂ) * I).arg| ≤ Real.pi - Real.pi / 4 := by
    rw [Complex.arg_add_mul_I_of_pos ht]
    have h1 : |a / t| ≤ 1 := by rwa [abs_div, abs_of_pos ht, div_le_one ht]
    have h2 := abs_le.mp h1
    have harctan : |Real.arctan (a / t)| ≤ Real.pi / 4 := abs_le.mpr
      ⟨by rw [← Real.arctan_one, ← Real.arctan_neg]; exact Real.arctan_mono h2.1,
       by rw [← Real.arctan_one]; exact Real.arctan_mono h2.2⟩
    have h3 := abs_le.mp harctan
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos]
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have ht : 0 < -y := neg_pos.mpr hlt
    have hat : |c| ≤ -y := by rwa [abs_of_neg hlt] at hcy
    have hconj : (c : ℂ) + (y : ℂ) * I = conj ((c : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have hne_pi : ((c : ℂ) + ((-y : ℝ) : ℂ) * I).arg ≠ Real.pi := by
      have harg := Complex.arg_add_mul_I_of_pos (a := c) ht
      have harc := Real.arctan_mem_Ioo (c / -y)
      linarith [harc.1]
    rw [hconj, Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_pi), abs_neg]
    exact hpos_case c (-y) ht hat
  · exact hpos_case c y hgt (by rwa [abs_of_pos hgt] at hcy)

private lemma exists_bound_on_abs_Icc {f : ℝ → ℝ} {a R : ℝ}
    (h1 : ContinuousOn f (Icc a R)) (h2 : ContinuousOn f (Icc (-R) (-a))) :
    ∃ M ≥ 0, ∀ t : ℝ, a ≤ |t| → |t| ≤ R → f t ≤ M := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun t ha hR ↦ ?_⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · have hb := hM₁ t ⟨by rwa [abs_of_nonneg ht0] at ha, by rwa [abs_of_nonneg ht0] at hR⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · have hb := hM₂ t ⟨by linarith [abs_of_neg ht0], by linarith [abs_of_neg ht0]⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb).trans
      ((le_max_right _ _).trans (le_max_left _ _)))

/-- Vertical-line logarithmic upper bound for `Complex.digamma`: for every real `c`, there exists
`C > 0` such that `‖ψ(c + y * I)‖ ≤ C * log |y|` for all `y ∈ ℝ` with `2 ≤ |y|`. -/
theorem exists_vertical_digamma_bound (c : ℝ) :
    ∃ C > 0, ∀ y : ℝ, 2 ≤ |y| → ‖Complex.digamma ((c : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.log |y| := by
  set R : ℝ := max 2 |c|
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont_seg (a b : ℝ) (h0 : ∀ y ∈ Icc a b, y ≠ 0) :
      ContinuousOn (fun y : ℝ ↦ ‖Complex.digamma ((c : ℂ) + (y : ℂ) * I)‖) (Icc a b) := by
    refine ContinuousOn.norm fun y hy ↦ ?_
    have hd : DifferentiableAt ℂ Complex.digamma ((c : ℂ) + (y : ℂ) * I) := by
      simpa only [funext Complex.polygamma_zero] using
        Complex.differentiableAt_polygamma 0 (add_mul_I_add_natCast_ne_zero (h0 y hy))
    have hlin : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I := by fun_prop
    exact (hd.continuousAt.comp (f := fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I)
      hlin.continuousAt).continuousWithinAt
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_on_abs_Icc
    (hcont_seg 2 R fun y hy ↦ by linarith [hy.1])
    (hcont_seg (-R) (-2) fun y hy ↦ by linarith [hy.2])
  have hcos_pos : 0 < 1 - Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    linarith
  set K_tail : ℝ := (1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2) / 2 + Real.pi + 1
  set C : ℝ := max (M / Real.log 2) (K_tail / Real.log 2 + 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun y hy ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log |y| := Real.log_le_log two_pos hy
  have hlog_pos : 0 < Real.log |y| := lt_of_lt_of_le hlog2_pos hlog_ge
  rcases le_total |y| R with hleR | hgeR
  · calc ‖Complex.digamma ((c : ℂ) + (y : ℂ) * I)‖
        ≤ M := hM y hy hleR
      _ = M / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ M / Real.log 2 * Real.log |y| :=
          mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hM_nn hlog2_pos.le)
      _ ≤ C * Real.log |y| := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le
  · set z : ℂ := (c : ℂ) + (y : ℂ) * I
    have hy0 : y ≠ 0 := abs_pos.mp (by linarith)
    have hcy : |c| ≤ |y| := (le_max_right 2 |c|).trans hgeR
    have hsect := Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 4)
      (by positivity) (by linarith [Real.pi_pos]) (abs_arg_add_mul_I_le_three_pi_div_four hy0 hcy)
    have hnorm_ge : |y| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
    have hnorm_le : ‖z‖ ≤ 2 * |y| := by
      have htri := norm_add_le (c : ℂ) ((y : ℂ) * I)
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one] at htri
      linarith
    have hsect' : ‖Complex.digamma z - Complex.log z‖ ≤
        (1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2) / 2 :=
      hsect.trans (div_le_div_of_nonneg_left (by positivity) two_pos (hy.trans hnorm_ge))
    have hlog_z : ‖Complex.log z‖ ≤ Real.log |y| + Real.log 2 + Real.pi := by
      have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
      rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))] at htri
      have hre_le : Real.log ‖z‖ ≤ Real.log |y| + Real.log 2 := by
        rw [← Real.log_mul (by linarith) two_ne_zero, mul_comm]
        exact Real.log_le_log (by linarith) hnorm_le
      linarith [Complex.abs_arg_le_pi z]
    have hdig_le : ‖Complex.digamma z‖ ≤ K_tail + 2 * Real.log |y| := by
      have htri : ‖Complex.digamma z‖ ≤ ‖Complex.digamma z - Complex.log z‖ + ‖Complex.log z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (Complex.digamma z - Complex.log z)
          (Complex.log z)
      have hK_def : K_tail = (1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2) / 2 + Real.pi + 1 := rfl
      linarith [hlog_ge, hK_def]
    calc ‖Complex.digamma z‖
        ≤ K_tail + 2 * Real.log |y| := hdig_le
      _ = K_tail / Real.log 2 * Real.log 2 + 2 * Real.log |y| := by field_simp
      _ ≤ K_tail / Real.log 2 * Real.log |y| + 2 * Real.log |y| :=
          add_le_add_left (mul_le_mul_of_nonneg_left hlog_ge (by positivity)) _
      _ = (K_tail / Real.log 2 + 2) * Real.log |y| := by ring
      _ ≤ C * Real.log |y| := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_pos.le

/-- Vertical-line uniform upper bound for higher polygamma functions `ψ^{(m)}` (`m ≥ 1`):
for every `m ≥ 1` and real `c`, there exists `C > 0` such that
`‖ψ^{(m)}(c + y * I)‖ ≤ C` for all `y ∈ ℝ` with `2 ≤ |y|`. -/
theorem exists_vertical_polygamma_bound (m : ℕ) (hm : 1 ≤ m) (c : ℝ) :
    ∃ C > 0, ∀ y : ℝ, 2 ≤ |y| → ‖Complex.polygamma m ((c : ℂ) + (y : ℂ) * I)‖ ≤ C := by
  set N : ℕ := 2 * ⌈|c|⌉₊ + 2
  have hsum_pow : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (m + 1) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  let maj : ℕ → ℝ := fun k ↦
    if k < N then (m.factorial : ℝ) / (2 : ℝ) ^ (m + 1)
    else (m.factorial : ℝ) * (2 : ℝ) ^ (m + 1) / (k : ℝ) ^ (m + 1)
  have hmaj_sum : Summable maj := by
    have htail : Summable fun k : ℕ ↦
        (m.factorial : ℝ) * (2 : ℝ) ^ (m + 1) / (k : ℝ) ^ (m + 1) :=
      (hsum_pow.mul_left ((m.factorial : ℝ) * (2 : ℝ) ^ (m + 1))).congr fun k ↦ by ring
    refine htail.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_lt_nat N).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, maj] at hk ⊢
    by_contra hlt
    exact hk (by simp [hlt])
  set C : ℝ := (∑' k : ℕ, maj k) + 1
  have hmaj_nn (k : ℕ) : 0 ≤ maj k := by
    dsimp only [maj]; split_ifs <;> positivity
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑' k : ℕ, maj k := tsum_nonneg hmaj_nn
    linarith
  refine ⟨C, hC_pos, fun y hy ↦ ?_⟩
  have hy0 : y ≠ 0 := abs_pos.mp (by linarith)
  set z : ℂ := (c : ℂ) + (y : ℂ) * I
  have hz_np : ∀ k : ℕ, z + (k : ℂ) ≠ 0 := add_mul_I_add_natCast_ne_zero (c := c) hy0
  have hs := Complex.hasSum_polygamma hm hz_np
  have hnorm_le : ‖Complex.polygamma m z‖ ≤
      ∑' k : ℕ, ‖(-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) / (z + (k : ℂ)) ^ (m + 1)‖ := by
    rw [← hs.tsum_eq]
    exact norm_tsum_le_tsum_norm (Complex.summable_norm_polygamma_series hm z)
  have hterm (k : ℕ) :
      ‖(-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) / (z + (k : ℂ)) ^ (m + 1)‖ ≤ maj k := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, norm_pow]
    dsimp only [maj]
    split_ifs with hk
    · have hge2 : (2 : ℝ) ≤ ‖z + (k : ℂ)‖ := by
        have him : |y| ≤ ‖z + (k : ℂ)‖ := by
          simpa [z] using Complex.abs_im_le_norm (z + (k : ℂ))
        linarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_left₀ zero_le_two hge2 (m + 1))
    · have hkN : (2 : ℝ) * ⌈|c|⌉₊ + 2 ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ⌈|c|⌉₊]
      have hre_ge : (k : ℝ) / 2 ≤ ‖z + (k : ℂ)‖ := by
        have hre : (z + (k : ℂ)).re = c + (k : ℝ) := by simp [z]
        have hle := Complex.re_le_norm (z + (k : ℂ))
        rw [hre] at hle
        have hc_le : |c| ≤ ⌈|c|⌉₊ := Nat.le_ceil |c|
        linarith [neg_abs_le c]
      calc (m.factorial : ℝ) / ‖z + (k : ℂ)‖ ^ (m + 1)
          ≤ (m.factorial : ℝ) / ((k : ℝ) / 2) ^ (m + 1) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (pow_le_pow_left₀ (by positivity) hre_ge (m + 1))
        _ = (m.factorial : ℝ) * (2 : ℝ) ^ (m + 1) / (k : ℝ) ^ (m + 1) := by
            rw [div_pow, div_div_eq_mul_div]
  calc ‖Complex.polygamma m z‖
      ≤ ∑' k : ℕ, ‖(-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) / (z + (k : ℂ)) ^ (m + 1)‖ := hnorm_le
    _ ≤ ∑' k : ℕ, maj k :=
        (Complex.summable_norm_polygamma_series hm z).tsum_le_tsum hterm hmaj_sum
    _ ≤ C := by dsimp only [C]; linarith

private lemma contDiffAt_iteratedDeriv_of_contDiffAt_nat {f : ℂ → ℂ} {s : ℂ} :
    ∀ m n : ℕ, ContDiffAt ℂ ((m + n : ℕ) : WithTop ℕ∞) f s →
      ContDiffAt ℂ (n : WithTop ℕ∞) (iteratedDeriv m f) s
  | 0, _, hf => by simpa [iteratedDeriv_zero] using hf
  | m + 1, n, hf => by
    have h1 : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv m f) s :=
      contDiffAt_iteratedDeriv_of_contDiffAt_nat m (n + 1) (by
        convert hf using 2; ring)
    rw [iteratedDeriv_succ]
    exact h1.derivWithin (by simp)

/-- Chain rule for iterated derivatives composed with an affine map `s ↦ a * s + b` on `ℂ`:
if `f` is `C^m` at `a * s + b` (in particular, `C^∞` at `a * s + b`), then
`iteratedDeriv m (fun z ↦ f (a * z + b)) s = a ^ m * iteratedDeriv m f (a * s + b)`. -/
theorem iteratedDeriv_comp_affine {f : ℂ → ℂ} (a b s : ℂ) (m : ℕ)
    (hf : ContDiffAt ℂ (m : WithTop ℕ∞) f (a * s + b)) :
    iteratedDeriv m (fun z : ℂ ↦ f (a * z + b)) s = a ^ m * iteratedDeriv m f (a * s + b) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hf_ev : ∀ᶠ w in 𝓝 (a * s + b), ContDiffAt ℂ (m : WithTop ℕ∞) f w :=
      (hf.of_le (by exact_mod_cast Nat.le_succ m)).eventually (by simp)
    have hopen : ∀ᶠ z in 𝓝 s, ContDiffAt ℂ (m : WithTop ℕ∞) f (a * z + b) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually hf_ev
    have hev_eq : iteratedDeriv m (fun z : ℂ ↦ f (a * z + b)) =ᶠ[𝓝 s]
        fun z : ℂ ↦ a ^ m * iteratedDeriv m f (a * z + b) := by
      filter_upwards [hopen] with z hz
      exact ih z hz
    have hdiff_iter : DifferentiableAt ℂ (iteratedDeriv m f) (a * s + b) :=
      (contDiffAt_iteratedDeriv_of_contDiffAt_nat m 1 hf).differentiableAt (by simp)
    have hlin : HasDerivAt (fun z : ℂ ↦ a * z + b) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).add_const b
    have hcomp : HasDerivAt (fun z : ℂ ↦ a ^ m * iteratedDeriv m f (a * z + b))
        (a ^ m * (deriv (iteratedDeriv m f) (a * s + b) * a)) s :=
      (hdiff_iter.hasDerivAt.comp s hlin).const_mul (a ^ m)
    rw [iteratedDeriv_succ, hev_eq.deriv_eq, hcomp.deriv, pow_succ, iteratedDeriv_succ]
    ring

private lemma contDiffAt_digamma_of_nonpole {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) :
    ContDiffAt ℂ ∞ Complex.digamma z := by
  simpa only [funext Complex.polygamma_zero] using (Complex.analyticAt_polygamma 0 hz).contDiffAt

private lemma iteratedDeriv_digamma_comp_affine_pos {α a : ℝ} {s : ℂ} (m : ℕ)
    (h : ∀ k : ℕ, (α : ℂ) * s + (a : ℂ) + (k : ℂ) ≠ 0) :
    iteratedDeriv m (fun z : ℂ ↦ Complex.digamma ((α : ℂ) * z + (a : ℂ))) s =
      (α : ℂ) ^ m * Complex.polygamma m ((α : ℂ) * s + (a : ℂ)) := by
  rw [iteratedDeriv_comp_affine (α : ℂ) (a : ℂ) s m
      ((contDiffAt_digamma_of_nonpole h).of_le (by simp)),
    Complex.polygamma_def]

private lemma iteratedDeriv_digamma_comp_affine_neg {α b : ℝ} {s : ℂ} (m : ℕ)
    (h : ∀ k : ℕ, (b : ℂ) - (α : ℂ) * s + (k : ℂ) ≠ 0) :
    iteratedDeriv m (fun z : ℂ ↦ Complex.digamma ((b : ℂ) - (α : ℂ) * z)) s =
      (-(α : ℂ)) ^ m * Complex.polygamma m ((b : ℂ) - (α : ℂ) * s) := by
  have heq : (fun z : ℂ ↦ Complex.digamma ((b : ℂ) - (α : ℂ) * z)) =
      fun z : ℂ ↦ Complex.digamma ((-(α : ℂ)) * z + (b : ℂ)) := by
    ext z; congr 1; ring
  have h' : ∀ k : ℕ, (-(α : ℂ)) * s + (b : ℂ) + (k : ℂ) ≠ 0 := by
    intro k; convert h k using 1; ring
  rw [heq, iteratedDeriv_comp_affine (-(α : ℂ)) (b : ℂ) s m
      ((contDiffAt_digamma_of_nonpole h').of_le (by simp)),
    Complex.polygamma_def, show (-(α : ℂ)) * s + (b : ℂ) = (b : ℂ) - (α : ℂ) * s by ring]

private lemma nonpole_scaled_left {α a σ τ : ℝ} (hα : 0 < α) (hτ : τ ≠ 0) (k : ℕ) :
    (α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) + (a : ℂ) + (k : ℂ) ≠ 0 := fun h ↦ by
  have him : α = 0 ∨ τ = 0 := by simpa using congrArg Complex.im h
  exact him.elim hα.ne' hτ

private lemma nonpole_scaled_right {α b σ τ : ℝ} (hα : 0 < α) (hτ : τ ≠ 0) (k : ℕ) :
    (b : ℂ) - (α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) + (k : ℂ) ≠ 0 := fun h ↦ by
  have him : α = 0 ∨ τ = 0 := by simpa using congrArg Complex.im h
  exact him.elim hα.ne' hτ

private lemma nonpole_scaled_left_neg {α a σ τ : ℝ} (hα : 0 < α) (hτ : τ ≠ 0) (m : ℕ) :
    (α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) + (a : ℂ) ≠ -(m : ℂ) :=
  fun hm ↦ nonpole_scaled_left hα hτ m (by rw [hm]; ring)

private lemma nonpole_scaled_right_neg {α b σ τ : ℝ} (hα : 0 < α) (hτ : τ ≠ 0) (m : ℕ) :
    (b : ℂ) - (α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) ≠ -(m : ℂ) :=
  fun hm ↦ nonpole_scaled_right hα hτ m (by rw [hm]; ring)

private lemma contDiffAt_scaledGammaRatio {α a b : ℝ} {s : ℂ}
    (h1 : ∀ m : ℕ, (α : ℂ) * s + (a : ℂ) ≠ -(m : ℂ))
    (h2 : ∀ m : ℕ, (b : ℂ) - (α : ℂ) * s ≠ -(m : ℂ)) :
    ContDiffAt ℂ ∞ (scaledGammaRatio α a b) s := by
  have hG_an : ∀ w : ℂ, (∀ m : ℕ, w ≠ -(m : ℂ)) → AnalyticAt ℂ Complex.Gamma w := fun w hw ↦ by
    have hopen : IsOpen {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := Complex.isOpen_forall_add_natCast_ne_zero
    have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := fun z hz ↦
      (Complex.differentiableAt_Gamma z fun m hm ↦
        hz m (by rw [hm]; ring)).differentiableWithinAt
    exact (hdiff.analyticOnNhd hopen) w fun k hk ↦ hw k (by linear_combination hk)
  have h1c : ContDiffAt ℂ ∞ (fun z : ℂ ↦ Complex.Gamma ((α : ℂ) * z + (a : ℂ))) s :=
    (hG_an _ h1).contDiffAt.comp s (by fun_prop)
  have h2c : ContDiffAt ℂ ∞ (fun z : ℂ ↦ Complex.Gamma ((b : ℂ) - (α : ℂ) * z)) s :=
    (hG_an _ h2).contDiffAt.comp s (by fun_prop)
  exact h1c.div h2c (Complex.Gamma_ne_zero h2)

private lemma scaled_left_eq (α a σ τ : ℝ) :
    (α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) + (a : ℂ) =
      ((α * σ + a : ℝ) : ℂ) + ((α * τ : ℝ) : ℂ) * I := by push_cast; ring

private lemma scaled_right_eq (α b σ τ : ℝ) :
    (b : ℂ) - (α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) =
      ((b - α * σ : ℝ) : ℂ) + ((-(α * τ) : ℝ) : ℂ) * I := by push_cast; ring

private lemma le_abs_mul_of_div_le {α τ c : ℝ} (hα : 0 < α) (h : c / α ≤ |τ|) : c ≤ |α * τ| := by
  rw [abs_mul, abs_of_pos hα]
  have h1 := mul_le_mul_of_nonneg_left h hα.le
  rwa [mul_div_cancel₀ _ hα.ne'] at h1

private lemma exists_vertical_digamma_sum_zero_bound {α : ℝ} (hα : 0 < α) (a b σ : ℝ) :
    ∃ D > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖(α : ℂ) * (Complex.digamma ((α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) + (a : ℂ)) +
          Complex.digamma ((b : ℂ) - (α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)))‖ ≤ D * Real.log |τ| := by
  let g : ℂ → ℂ := fun s ↦
    (α : ℂ) * (Complex.digamma ((α : ℂ) * s + (a : ℂ)) + Complex.digamma ((b : ℂ) - (α : ℂ) * s))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set R : ℝ := max 2 (2 / α)
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_vertical_digamma_bound (α * σ + a)
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_vertical_digamma_bound (b - α * σ)
  have hcont_seg (u v : ℝ) (h0 : ∀ τ ∈ Icc u v, τ ≠ 0) :
      ContinuousOn (fun τ : ℝ ↦ ‖g ((σ : ℂ) + (τ : ℂ) * I)‖) (Icc u v) := by
    refine ContinuousOn.norm fun τ hτ ↦ ?_
    have hτ0 := h0 τ hτ
    have hd1 := (contDiffAt_digamma_of_nonpole (nonpole_scaled_left (a := a) (σ := σ) hα hτ0)
      |>.differentiableAt (by simp)).continuousAt
    have hd2 := (contDiffAt_digamma_of_nonpole (nonpole_scaled_right (b := b) (σ := σ) hα hτ0)
      |>.differentiableAt (by simp)).continuousAt
    have hlin1 : Continuous fun t : ℝ ↦ (α : ℂ) * ((σ : ℂ) + (t : ℂ) * I) + (a : ℂ) := by fun_prop
    have hlin2 : Continuous fun t : ℝ ↦ (b : ℂ) - (α : ℂ) * ((σ : ℂ) + (t : ℂ) * I) := by fun_prop
    exact (continuousAt_const.mul ((hd1.comp
      (f := fun t : ℝ ↦ (α : ℂ) * ((σ : ℂ) + (t : ℂ) * I) + (a : ℂ)) hlin1.continuousAt).add
      (hd2.comp (f := fun t : ℝ ↦ (b : ℂ) - (α : ℂ) * ((σ : ℂ) + (t : ℂ) * I))
        hlin2.continuousAt))).continuousWithinAt
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_on_abs_Icc
    (hcont_seg 2 R fun τ hτ ↦ by linarith [hτ.1])
    (hcont_seg (-R) (-2) fun τ hτ ↦ by linarith [hτ.2])
  set D_tail : ℝ := α * (C₁ + C₂) * (1 + |Real.log α| / Real.log 2)
  set D : ℝ := max (M / Real.log 2) D_tail
  refine ⟨D, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun τ hτ ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log |τ| := Real.log_le_log two_pos hτ
  have hlog_pos : 0 < Real.log |τ| := lt_of_lt_of_le hlog2_pos hlog_ge
  rcases le_total |τ| R with hleR | hgeR
  · calc ‖g ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ M := hM τ hτ hleR
      _ = M / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ M / Real.log 2 * Real.log |τ| :=
          mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hM_nn hlog2_pos.le)
      _ ≤ D * Real.log |τ| := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le
  · have hατ : 2 ≤ |α * τ| := le_abs_mul_of_div_le hα ((le_max_right 2 (2 / α)).trans hgeR)
    have h1 := hb₁ (α * τ) hατ
    have h2 := hb₂ (-(α * τ)) (by rwa [abs_neg]); rw [abs_neg] at h2
    have hlog_mul : Real.log |α * τ| ≤ (1 + |Real.log α| / Real.log 2) * Real.log |τ| := by
      rw [abs_mul, abs_of_pos hα, Real.log_mul hα.ne' (by linarith)]
      have h2' : |Real.log α| = |Real.log α| / Real.log 2 * Real.log 2 := by field_simp
      have h3' := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ |Real.log α| / Real.log 2)
      linarith [le_abs_self (Real.log α)]
    rw [scaled_left_eq, scaled_right_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hα]
    calc α * ‖Complex.digamma (((α * σ + a : ℝ) : ℂ) + ((α * τ : ℝ) : ℂ) * I) +
          Complex.digamma (((b - α * σ : ℝ) : ℂ) + ((-(α * τ) : ℝ) : ℂ) * I)‖
        ≤ α * (C₁ * Real.log |α * τ| + C₂ * Real.log |α * τ|) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hα.le
      _ = α * (C₁ + C₂) * Real.log |α * τ| := by ring
      _ ≤ D_tail * Real.log |τ| := by
          dsimp only [D_tail]
          calc α * (C₁ + C₂) * Real.log |α * τ|
              ≤ α * (C₁ + C₂) * ((1 + |Real.log α| / Real.log 2) * Real.log |τ|) :=
                mul_le_mul_of_nonneg_left hlog_mul (by positivity)
            _ = α * (C₁ + C₂) * (1 + |Real.log α| / Real.log 2) * Real.log |τ| := by ring
      _ ≤ D * Real.log |τ| := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_pos.le

private lemma exists_vertical_digamma_sum_succ_bound {α : ℝ} (hα : 0 < α) (a b σ : ℝ) (m : ℕ) :
    ∃ D > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv (m + 1) (fun s : ℂ ↦ (α : ℂ) *
          (Complex.digamma ((α : ℂ) * s + (a : ℂ)) + Complex.digamma ((b : ℂ) - (α : ℂ) * s)))
        ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ D := by
  let g : ℂ → ℂ := fun s ↦
    (α : ℂ) * (Complex.digamma ((α : ℂ) * s + (a : ℂ)) + Complex.digamma ((b : ℂ) - (α : ℂ) * s))
  set R : ℝ := max 2 (2 / α)
  have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_vertical_polygamma_bound (m + 1) hm1 (α * σ + a)
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_vertical_polygamma_bound (m + 1) hm1 (b - α * σ)
  let hfun : ℝ → ℝ := fun τ ↦
    α ^ (m + 2) *
      (‖Complex.polygamma (m + 1) ((α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) + (a : ℂ))‖ +
       ‖Complex.polygamma (m + 1) ((b : ℂ) - (α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))‖)
  have hcont_seg (u v : ℝ) (h0 : ∀ τ ∈ Icc u v, τ ≠ 0) : ContinuousOn hfun (Icc u v) := by
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · refine ContinuousOn.norm fun τ hτ ↦ ?_
      have hd := (Complex.differentiableAt_polygamma (m + 1)
        (nonpole_scaled_left (a := a) (σ := σ) hα (h0 τ hτ))).continuousAt
      have hlin : Continuous fun t : ℝ ↦ (α : ℂ) * ((σ : ℂ) + (t : ℂ) * I) + (a : ℂ) := by fun_prop
      exact (hd.comp (f := fun t : ℝ ↦ (α : ℂ) * ((σ : ℂ) + (t : ℂ) * I) + (a : ℂ))
        hlin.continuousAt).continuousWithinAt
    · refine ContinuousOn.norm fun τ hτ ↦ ?_
      have hd := (Complex.differentiableAt_polygamma (m + 1)
        (nonpole_scaled_right (b := b) (σ := σ) hα (h0 τ hτ))).continuousAt
      have hlin : Continuous fun t : ℝ ↦ (b : ℂ) - (α : ℂ) * ((σ : ℂ) + (t : ℂ) * I) := by fun_prop
      exact (hd.comp (f := fun t : ℝ ↦ (b : ℂ) - (α : ℂ) * ((σ : ℂ) + (t : ℂ) * I))
        hlin.continuousAt).continuousWithinAt
  obtain ⟨M, _, hM⟩ := exists_bound_on_abs_Icc
    (hcont_seg 2 R fun τ hτ ↦ by linarith [hτ.1])
    (hcont_seg (-R) (-2) fun τ hτ ↦ by linarith [hτ.2])
  set D : ℝ := max M (α ^ (m + 2) * (C₁ + C₂))
  refine ⟨D, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun τ hτ ↦ ?_⟩
  have hτ0 : τ ≠ 0 := abs_pos.mp (by linarith)
  have hc1 : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞)
      (fun z : ℂ ↦ Complex.digamma ((α : ℂ) * z + (a : ℂ))) ((σ : ℂ) + (τ : ℂ) * I) :=
    ((contDiffAt_digamma_of_nonpole (nonpole_scaled_left hα hτ0)).comp
      ((σ : ℂ) + (τ : ℂ) * I) (by fun_prop)).of_le (by simp)
  have hc2 : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞)
      (fun z : ℂ ↦ Complex.digamma ((b : ℂ) - (α : ℂ) * z)) ((σ : ℂ) + (τ : ℂ) * I) :=
    ((contDiffAt_digamma_of_nonpole (nonpole_scaled_right hα hτ0)).comp
      ((σ : ℂ) + (τ : ℂ) * I) (by fun_prop)).of_le (by simp)
  have hle_hfun : ‖iteratedDeriv (m + 1) g ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ hfun τ := by
    dsimp only [g]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_add hc1 hc2,
      iteratedDeriv_digamma_comp_affine_pos (m + 1) (nonpole_scaled_left hα hτ0),
      iteratedDeriv_digamma_comp_affine_neg (m + 1) (nonpole_scaled_right hα hτ0),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hα.le).trans_eq ?_
    dsimp only [hfun]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hα]; ring
  rcases le_total |τ| R with hleR | hgeR
  · exact hle_hfun.trans ((hM τ hτ hleR).trans (le_max_left _ _))
  · refine hle_hfun.trans ?_
    have hατ : 2 ≤ |α * τ| := le_abs_mul_of_div_le hα ((le_max_right 2 (2 / α)).trans hgeR)
    dsimp only [hfun]; rw [scaled_left_eq, scaled_right_eq]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hb₁ (α * τ) hατ)
      (hb₂ (-(α * τ)) (by rwa [abs_neg]))) (by positivity)).trans (le_max_right _ _)

private lemma exists_vertical_iteratedDeriv_digamma_sum_bound
    {α : ℝ} (hα : 0 < α) (a b σ : ℝ) (j : ℕ) :
    ∃ D > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j (fun s : ℂ ↦ (α : ℂ) *
          (Complex.digamma ((α : ℂ) * s + (a : ℂ)) + Complex.digamma ((b : ℂ) - (α : ℂ) * s)))
        ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ D * (if j = 0 then Real.log |τ| else 1) := by
  cases j with
  | zero => simpa [iteratedDeriv_zero] using exists_vertical_digamma_sum_zero_bound hα a b σ
  | succ m => simpa using exists_vertical_digamma_sum_succ_bound hα a b σ m

private lemma exists_vertical_scaledGammaRatio_bound {α : ℝ} (hα : 0 < α) (a b σ : ℝ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖scaledGammaRatio α a b ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ (2 * α * σ + a - b) := by
  obtain ⟨_, c₂, _, hc₂, hdiv⟩ :=
    Complex.exists_vertical_Gamma_div_sub_bounds (α * σ + a) (b - α * σ)
  set R : ℝ := max 2 (1 / α)
  have hcont_seg (u v : ℝ) (h0 : ∀ τ ∈ Icc u v, 1 ≤ |τ|) :
      ContinuousOn (fun τ : ℝ ↦ ‖scaledGammaRatio α a b ((σ : ℂ) + (τ : ℂ) * I)‖ /
        |τ| ^ (2 * α * σ + a - b)) (Icc u v) := by
    refine ContinuousOn.div ?_ ?_ (fun τ hτ ↦
      (Real.rpow_pos_of_pos (by linarith [h0 τ hτ]) _).ne')
    · refine ContinuousOn.norm fun τ hτ ↦ ?_
      have hτ0 : τ ≠ 0 := abs_pos.mp (by linarith [h0 τ hτ])
      have hd := (hasDerivAt_scaledGammaRatio (a := a) (b := b) (s := (σ : ℂ) + (τ : ℂ) * I)
        (nonpole_scaled_left_neg hα hτ0) (nonpole_scaled_right_neg hα hτ0)).continuousAt
      have hlin : Continuous fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I := by fun_prop
      exact (hd.comp (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) hlin.continuousAt).continuousWithinAt
    · exact ContinuousOn.rpow continuous_abs.continuousOn continuousOn_const
        (fun τ hτ ↦ Or.inl (by linarith [h0 τ hτ]))
  obtain ⟨M, _, hM⟩ := exists_bound_on_abs_Icc
    (hcont_seg 2 R fun τ hτ ↦ by rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1])
    (hcont_seg (-R) (-2) fun τ hτ ↦ by rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.2])
  set C_tail : ℝ := c₂ * α ^ (2 * α * σ + a - b)
  set C : ℝ := max M C_tail
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun τ hτ ↦ ?_⟩
  have hpow_pos : 0 < |τ| ^ (2 * α * σ + a - b) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_total |τ| R with hleR | hgeR
  · exact ((div_le_iff₀ hpow_pos).mp (hM τ hτ hleR)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_pos.le)
  · have hατ : 1 ≤ |α * τ| := le_abs_mul_of_div_le hα ((le_max_right 2 (1 / α)).trans hgeR)
    have hst := (hdiv (α * τ) hατ).2
    have heq2 : (b : ℂ) - (α : ℂ) * ((σ : ℂ) + (τ : ℂ) * I) =
        ((b - α * σ : ℝ) : ℂ) - ((α * τ : ℝ) : ℂ) * I := by push_cast; ring
    rw [scaledGammaRatio_def, scaled_left_eq, heq2]
    rw [show α * σ + a - (b - α * σ) = 2 * α * σ + a - b by ring, abs_mul, abs_of_pos hα,
      Real.mul_rpow hα.le (abs_nonneg τ)] at hst
    calc ‖Complex.Gamma (((α * σ + a : ℝ) : ℂ) + ((α * τ : ℝ) : ℂ) * I) /
          Complex.Gamma (((b - α * σ : ℝ) : ℂ) - ((α * τ : ℝ) : ℂ) * I)‖
        ≤ c₂ * (α ^ (2 * α * σ + a - b) * |τ| ^ (2 * α * σ + a - b)) := hst
      _ = C_tail * |τ| ^ (2 * α * σ + a - b) := by dsimp only [C_tail]; ring
      _ ≤ C * |τ| ^ (2 * α * σ + a - b) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_pos.le

private lemma log_pow_le_inv_log_two_pow_mul {τ : ℝ} (hτ : 2 ≤ |τ|) (p q : ℕ) :
    (Real.log |τ|) ^ p ≤ (Real.log 2)⁻¹ ^ q * (Real.log |τ|) ^ (p + q) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log |τ| := Real.log_le_log two_pos hτ
  have h1 : 1 ≤ ((Real.log 2)⁻¹ * Real.log |τ|) ^ q :=
    one_le_pow₀ (by rw [inv_mul_eq_div, one_le_div hlog2_pos]; exact hlog_ge)
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (lt_of_lt_of_le hlog2_pos hlog_ge).le p)
  rwa [mul_one, mul_pow, ← mul_assoc, mul_comm ((Real.log |τ|) ^ p), mul_assoc, ← pow_add] at h2

/-- Vertical-line bound for the `k`-th derivative of `scaledGammaRatio α a b`:
for all `α > 0`, real `a, b, σ`, and `k : ℕ`, there exists `C > 0` such that
`‖iteratedDeriv k (scaledGammaRatio α a b) (σ + τ * I)‖` is bounded by
`C * |τ| ^ (2 * α * σ + a - b) * (log |τ|) ^ k` for every `τ ∈ ℝ` with `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_scaledGammaRatio_bound
    {α : ℝ} (hα : 0 < α) (a b σ : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (scaledGammaRatio α a b) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ k := by
  let g : ℂ → ℂ := fun s ↦
    (α : ℂ) * (Complex.digamma ((α : ℂ) * s + (a : ℂ)) + Complex.digamma ((b : ℂ) - (α : ℂ) * s))
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simpa [iteratedDeriv_zero] using exists_vertical_scaledGammaRatio_bound hα a b σ
    | succ n =>
      choose C_ih hC_ih_pos hC_ih using fun i (hi : i < n + 1) ↦ ih i hi
      choose D_g hD_g_pos hD_g using fun j ↦
        exists_vertical_iteratedDeriv_digamma_sum_bound hα a b σ j
      let c_term : ℕ → ℝ := fun i ↦
        (n.choose i : ℝ) * (if h : i < n + 1 then C_ih i h else 0) * D_g (n - i) *
          (if n - i = 0 then 1 else (Real.log 2)⁻¹ ^ (n + 1 - i))
      set C : ℝ := (∑ i ∈ Finset.range (n + 1), c_term i) + 1
      have hC_pos : 0 < C := by
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), c_term i := by
          refine Finset.sum_nonneg fun i hi ↦ ?_
          have hlt : i < n + 1 := Finset.mem_range.mp hi
          dsimp only [c_term]; simp only [hlt, ↓reduceDIte]
          have := (hC_ih_pos i hlt).le; have := (hD_g_pos (n - i)).le
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          split_ifs <;> positivity
        linarith
      refine ⟨C, hC_pos, fun τ hτ ↦ ?_⟩
      set s : ℂ := (σ : ℂ) + (τ : ℂ) * I
      have hτ0 : τ ≠ 0 := abs_pos.mp (by linarith)
      have hlog_pos : 0 < Real.log |τ| :=
        lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log two_pos hτ)
      have hpow_pos : 0 < |τ| ^ (2 * α * σ + a - b) := Real.rpow_pos_of_pos (by linarith) _
      have hU_open : IsOpen {z : ℂ |
          (∀ m : ℕ, (α : ℂ) * z + (a : ℂ) + (m : ℂ) ≠ 0) ∧
          (∀ m : ℕ, (b : ℂ) - (α : ℂ) * z + (m : ℂ) ≠ 0)} :=
        (Complex.isOpen_forall_add_natCast_ne_zero.preimage (by fun_prop)).inter
          (Complex.isOpen_forall_add_natCast_ne_zero.preimage (by fun_prop))
      have hsU : s ∈ {z : ℂ |
          (∀ m : ℕ, (α : ℂ) * z + (a : ℂ) + (m : ℂ) ≠ 0) ∧
          (∀ m : ℕ, (b : ℂ) - (α : ℂ) * z + (m : ℂ) ≠ 0)} :=
        ⟨nonpole_scaled_left hα hτ0, nonpole_scaled_right hα hτ0⟩
      have hev_deriv : deriv (scaledGammaRatio α a b) =ᶠ[𝓝 s]
          fun z : ℂ ↦ scaledGammaRatio α a b z * g z := by
        filter_upwards [hU_open.mem_nhds hsU] with z hz
        rw [deriv_scaledGammaRatio (fun m hm ↦ hz.1 m (by rw [hm]; ring))
          (fun m hm ↦ hz.2 m (by rw [hm]; ring))]
        dsimp only [g]; ring
      have hf_cd : ContDiffAt ℂ (n : WithTop ℕ∞) (scaledGammaRatio α a b) s :=
        (contDiffAt_scaledGammaRatio (nonpole_scaled_left_neg hα hτ0)
          (nonpole_scaled_right_neg hα hτ0)).of_le (by simp)
      have hg_cd : ContDiffAt ℂ (n : WithTop ℕ∞) g s :=
        ((((contDiffAt_digamma_of_nonpole hsU.1).comp s (by fun_prop)).add
          ((contDiffAt_digamma_of_nonpole hsU.2).comp s (by fun_prop))).const_smul (α : ℂ)).of_le
          (by simp)
      rw [iteratedDeriv_succ', hev_deriv.iteratedDeriv_eq n, iteratedDeriv_fun_mul hf_cd hg_cd]
      refine (norm_sum_le _ _).trans ?_
      have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
          ‖(n.choose i : ℂ) * iteratedDeriv i (scaledGammaRatio α a b) s *
              iteratedDeriv (n - i) g s‖ ≤
            c_term i * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ (n + 1) := by
        have hlt : i < n + 1 := Finset.mem_range.mp hi
        dsimp only [c_term]; simp only [hlt, ↓reduceDIte]
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hprod : (n.choose i : ℝ) * ‖iteratedDeriv i (scaledGammaRatio α a b) s‖ *
            ‖iteratedDeriv (n - i) g s‖ ≤
            (n.choose i : ℝ) * (C_ih i hlt * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ i) *
              (D_g (n - i) * (if n - i = 0 then Real.log |τ| else 1)) := by
          have := (hC_ih_pos i hlt).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hC_ih i hlt τ hτ) (Nat.cast_nonneg _))
            (hD_g (n - i) τ hτ) (norm_nonneg _) (by positivity)
        refine hprod.trans ?_
        by_cases hni : n - i = 0
        · have hin : i = n := by omega
          subst hin; simp only [hni, ↓reduceIte, mul_one]; rw [pow_succ]; exact le_of_eq (by ring)
        · simp only [hni, ↓reduceIte, mul_one]
          have hlp := log_pow_le_inv_log_two_pow_mul hτ i (n + 1 - i)
          rw [show i + (n + 1 - i) = n + 1 by omega] at hlp
          have h1 := (hC_ih_pos i hlt).le; have h2 := (hD_g_pos (n - i)).le
          calc (n.choose i : ℝ) * (C_ih i hlt * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ i) *
                D_g (n - i)
              = ((n.choose i : ℝ) * C_ih i hlt * D_g (n - i) * |τ| ^ (2 * α * σ + a - b)) *
                  (Real.log |τ|) ^ i := by ring
            _ ≤ ((n.choose i : ℝ) * C_ih i hlt * D_g (n - i) * |τ| ^ (2 * α * σ + a - b)) *
                  ((Real.log 2)⁻¹ ^ (n + 1 - i) * (Real.log |τ|) ^ (n + 1)) :=
                mul_le_mul_of_nonneg_left hlp (by positivity)
            _ = (n.choose i : ℝ) * C_ih i hlt * D_g (n - i) * (Real.log 2)⁻¹ ^ (n + 1 - i) *
                  |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ (n + 1) := by ring
      calc ∑ i ∈ Finset.range (n + 1),
              ‖(n.choose i : ℂ) * iteratedDeriv i (scaledGammaRatio α a b) s *
                iteratedDeriv (n - i) g s‖
          ≤ ∑ i ∈ Finset.range (n + 1),
              (c_term i * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ (n + 1)) :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (n + 1), c_term i) *
              |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ (n + 1) := by simp_rw [← Finset.sum_mul]
        _ ≤ C * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hpow_pos.le)
              (pow_nonneg hlog_pos.le _)

/-- Vertical-line `k`-th derivative Stirling bound for `archGammaRatioRealEven`:
`O(|τ| ^ (σ - 1 / 2) * (log |τ|) ^ k)` on `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_archGammaRatioRealEven_bound (σ : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k archGammaRatioRealEven ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ (σ - 1 / 2) * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hb⟩ :=
    exists_vertical_iteratedDeriv_scaledGammaRatio_bound (α := 1 / 2) (by norm_num) 0 (1 / 2) σ k
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  rw [show archGammaRatioRealEven = scaledGammaRatio (1 / 2) 0 (1 / 2) from
    funext archGammaRatioRealEven_eq_scaledGammaRatio]
  have h := hb τ hτ
  rwa [show 2 * (1 / 2 : ℝ) * σ + 0 - 1 / 2 = σ - 1 / 2 by ring] at h

/-- Vertical-line `k`-th derivative Stirling bound for `archGammaRatioRealOdd`:
`O(|τ| ^ (σ - 1 / 2) * (log |τ|) ^ k)` on `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_archGammaRatioRealOdd_bound (σ : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k archGammaRatioRealOdd ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ (σ - 1 / 2) * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hb⟩ :=
    exists_vertical_iteratedDeriv_scaledGammaRatio_bound (α := 1 / 2) (by norm_num) (1 / 2) 1 σ k
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  rw [show archGammaRatioRealOdd = scaledGammaRatio (1 / 2) (1 / 2) 1 from
    funext archGammaRatioRealOdd_eq_scaledGammaRatio]
  have h := hb τ hτ
  rwa [show 2 * (1 / 2 : ℝ) * σ + 1 / 2 - 1 = σ - 1 / 2 by ring] at h

/-- Vertical-line `k`-th derivative Stirling bound for `archGammaRatioComplex n`:
`O(|τ| ^ (2 * σ - 1) * (log |τ|) ^ k)` on `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_archGammaRatioComplex_bound (n : ℕ) (σ : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (archGammaRatioComplex n) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ (2 * σ - 1) * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hb⟩ :=
    exists_vertical_iteratedDeriv_scaledGammaRatio_bound (α := 1) one_pos
      ((n : ℝ) / 2) (1 + (n : ℝ) / 2) σ k
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  rw [show archGammaRatioComplex n = scaledGammaRatio 1 ((n : ℝ) / 2) (1 + (n : ℝ) / 2) from
    funext (archGammaRatioComplex_eq_scaledGammaRatio n)]
  have h := hb τ hτ
  rwa [show 2 * (1 : ℝ) * σ + (n : ℝ) / 2 - (1 + (n : ℝ) / 2) = 2 * σ - 1 by ring] at h

private lemma iteratedDeriv_cexp (j : ℕ) (z : ℂ) :
    iteratedDeriv j Complex.exp z = Complex.exp z := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j Complex.exp = Complex.exp from funext ih,
      Complex.deriv_exp]

private lemma iteratedDeriv_cpow_affine {c : ℝ} (hc : 0 < c) (d r : ℝ) (j : ℕ) (s : ℂ) :
    iteratedDeriv j (fun z : ℂ ↦ (c : ℂ) ^ ((d : ℂ) - (r : ℂ) * z)) s =
      (-(r : ℂ) * (Real.log c : ℂ)) ^ j * (c : ℂ) ^ ((d : ℂ) - (r : ℂ) * s) := by
  have hcexp (z : ℂ) :
      (c : ℂ) ^ ((d : ℂ) - (r : ℂ) * z) =
        Complex.exp ((-(r : ℂ) * (Real.log c : ℂ)) * z + (d : ℂ) * (Real.log c : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
      ← Complex.ofReal_log hc.le]
    congr 1; ring
  have hfun : (fun z : ℂ ↦ (c : ℂ) ^ ((d : ℂ) - (r : ℂ) * z)) =
      fun z : ℂ ↦ Complex.exp ((-(r : ℂ) * (Real.log c : ℂ)) * z + (d : ℂ) * (Real.log c : ℂ)) :=
    funext hcexp
  rw [hfun, iteratedDeriv_comp_affine _ _ s j
      (Complex.contDiff_exp (n := (j : WithTop ℕ∞))).contDiffAt,
    iteratedDeriv_cexp, ← hcexp s]

private lemma exists_vertical_iteratedDeriv_cpow_mul_scaled_bound
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (d r a b σ : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun z : ℂ ↦ (c : ℂ) ^ ((d : ℂ) - (r : ℂ) * z) *
          scaledGammaRatio α a b z) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ k := by
  choose C_s hC_s_pos hC_s using fun j ↦
    exists_vertical_iteratedDeriv_scaledGammaRatio_bound hα a b σ j
  let a_term : ℕ → ℝ := fun i ↦
    (k.choose i : ℝ) * (|r * Real.log c| ^ i * c ^ (d - r * σ)) * C_s (k - i) * (Real.log 2)⁻¹ ^ i
  set C : ℝ := (∑ i ∈ Finset.range (k + 1), a_term i) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i ∈ Finset.range (k + 1), a_term i := Finset.sum_nonneg fun i _ ↦ by
      dsimp only [a_term]; have := (hC_s_pos (k - i)).le
      have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
    linarith
  refine ⟨C, hC_pos, fun τ hτ ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hτ0 : τ ≠ 0 := abs_pos.mp (by linarith)
  have hlog_pos : 0 < Real.log |τ| :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log two_pos hτ)
  have hpow_pos : 0 < |τ| ^ (2 * α * σ + a - b) := Real.rpow_pos_of_pos (by linarith) _
  have hc1 : ContDiffAt ℂ (k : WithTop ℕ∞) (fun z : ℂ ↦ (c : ℂ) ^ ((d : ℂ) - (r : ℂ) * z)) s := by
    have hfun : (fun z : ℂ ↦ (c : ℂ) ^ ((d : ℂ) - (r : ℂ) * z)) =
        fun z : ℂ ↦ Complex.exp ((Real.log c : ℂ) * ((d : ℂ) - (r : ℂ) * z)) := by
      ext z
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
        ← Complex.ofReal_log hc.le]
    rw [hfun]
    have hlin : ContDiff ℂ (k : WithTop ℕ∞)
        (fun z : ℂ ↦ (Real.log c : ℂ) * ((d : ℂ) - (r : ℂ) * z)) := by fun_prop
    exact (Complex.contDiff_exp (n := (k : WithTop ℕ∞))).comp hlin |>.contDiffAt
  have hc2 : ContDiffAt ℂ (k : WithTop ℕ∞) (scaledGammaRatio α a b) s :=
    (contDiffAt_scaledGammaRatio (nonpole_scaled_left_neg hα hτ0)
      (nonpole_scaled_right_neg hα hτ0)).of_le (by simp)
  rw [iteratedDeriv_fun_mul hc1 hc2]
  refine (norm_sum_le _ _).trans ?_
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      ‖(k.choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ (c : ℂ) ^ ((d : ℂ) - (r : ℂ) * z)) s *
          iteratedDeriv (k - i) (scaledGammaRatio α a b) s‖ ≤
        a_term i * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ k := by
    have hle_ik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnorm_fac : ‖-(r : ℂ) * (Real.log c : ℂ)‖ = |r * Real.log c| := by
      rw [show -(r : ℂ) * (Real.log c : ℂ) = -(((r * Real.log c : ℝ) : ℂ)) by push_cast; ring,
        norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, Complex.norm_natCast, iteratedDeriv_cpow_affine hc d r i s,
      norm_mul, norm_pow, hnorm_fac, Complex.norm_cpow_eq_rpow_re_of_pos hc,
      show ((d : ℂ) - (r : ℂ) * s).re = d - r * σ by simp [s]]
    have hlp := log_pow_le_inv_log_two_pow_mul hτ (k - i) i
    rw [show k - i + i = k by omega] at hlp
    have hcoef : 0 ≤ (k.choose i : ℝ) * (|r * Real.log c| ^ i * c ^ (d - r * σ)) := by positivity
    have hCs := (hC_s_pos (k - i)).le
    dsimp only [a_term]
    calc (k.choose i : ℝ) * (|r * Real.log c| ^ i * c ^ (d - r * σ)) *
          ‖iteratedDeriv (k - i) (scaledGammaRatio α a b) s‖
        ≤ (k.choose i : ℝ) * (|r * Real.log c| ^ i * c ^ (d - r * σ)) *
            (C_s (k - i) * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ (k - i)) :=
          mul_le_mul_of_nonneg_left (hC_s (k - i) τ hτ) hcoef
      _ = ((k.choose i : ℝ) * (|r * Real.log c| ^ i * c ^ (d - r * σ)) * C_s (k - i) *
            |τ| ^ (2 * α * σ + a - b)) * (Real.log |τ|) ^ (k - i) := by ring
      _ ≤ ((k.choose i : ℝ) * (|r * Real.log c| ^ i * c ^ (d - r * σ)) * C_s (k - i) *
            |τ| ^ (2 * α * σ + a - b)) * ((Real.log 2)⁻¹ ^ i * (Real.log |τ|) ^ k) :=
          mul_le_mul_of_nonneg_left hlp (by positivity)
      _ = (k.choose i : ℝ) * (|r * Real.log c| ^ i * c ^ (d - r * σ)) *
            C_s (k - i) * (Real.log 2)⁻¹ ^ i *
            |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ k := by ring
  calc ∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ (c : ℂ) ^ ((d : ℂ) - (r : ℂ) * z)) s *
            iteratedDeriv (k - i) (scaledGammaRatio α a b) s‖
      ≤ ∑ i ∈ Finset.range (k + 1),
          (a_term i * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ k) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (k + 1), a_term i) *
          |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ k := by simp_rw [← Finset.sum_mul]
    _ ≤ C * |τ| ^ (2 * α * σ + a - b) * (Real.log |τ|) ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hpow_pos.le)
          (pow_nonneg hlog_pos.le _)

private lemma zmod2_eq_zero_or_one (ε : ZMod 2) : ε = 0 ∨ ε = 1 := by
  fin_cases ε
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Vertical-line `k`-th derivative Stirling bound for `deligneRatioReal ε`:
`O(|τ| ^ (σ - 1 / 2) * (log |τ|) ^ k)` on `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_deligneRatioReal_bound (ε : ZMod 2) (σ : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (deligneRatioReal ε) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ (σ - 1 / 2) * (Real.log |τ|) ^ k := by
  rcases zmod2_eq_zero_or_one ε with rfl | rfl
  · obtain ⟨C, hC, hb⟩ :=
      exists_vertical_iteratedDeriv_cpow_mul_scaled_bound Real.pi_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) 1 0 (1 / 2) σ k
    refine ⟨C, hC, fun τ hτ ↦ ?_⟩
    have heq : deligneRatioReal 0 =
        fun z : ℂ ↦ (Real.pi : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z) *
          scaledGammaRatio (1 / 2) 0 (1 / 2) z := by
      ext z
      rw [deligneRatioReal_zero_eq, archGammaRatioRealEven_eq_scaledGammaRatio]
      push_cast; rw [one_mul]
    rw [heq]
    have h := hb τ hτ
    rwa [show 2 * (1 / 2 : ℝ) * σ + 0 - 1 / 2 = σ - 1 / 2 by ring] at h
  · obtain ⟨C, hC, hb⟩ :=
      exists_vertical_iteratedDeriv_cpow_mul_scaled_bound Real.pi_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) 1 (1 / 2) 1 σ k
    refine ⟨C, hC, fun τ hτ ↦ ?_⟩
    have heq : deligneRatioReal 1 =
        fun z : ℂ ↦ (Real.pi : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z) *
          scaledGammaRatio (1 / 2) (1 / 2) 1 z := by
      ext z
      rw [deligneRatioReal_one_eq, archGammaRatioRealOdd_eq_scaledGammaRatio]
      push_cast; rw [one_mul]
    rw [heq]
    have h := hb τ hτ
    rwa [show 2 * (1 / 2 : ℝ) * σ + 1 / 2 - 1 = σ - 1 / 2 by ring] at h

/-- Vertical-line `k`-th derivative Stirling bound for `deligneRatioComplex n`:
`O(|τ| ^ (2 * σ - 1) * (log |τ|) ^ k)` on `2 ≤ |τ|`. -/
theorem exists_vertical_iteratedDeriv_deligneRatioComplex_bound (n : ℕ) (σ : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (deligneRatioComplex n) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        C * |τ| ^ (2 * σ - 1) * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hb⟩ :=
    exists_vertical_iteratedDeriv_cpow_mul_scaled_bound (by positivity : (0 : ℝ) < 2 * Real.pi)
      one_pos 1 2 ((n : ℝ) / 2) (1 + (n : ℝ) / 2) σ k
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  have heq : deligneRatioComplex n =
      fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) - ((2 : ℝ) : ℂ) * z) *
        scaledGammaRatio 1 ((n : ℝ) / 2) (1 + (n : ℝ) / 2) z := by
    ext z
    rw [deligneRatioComplex_eq, archGammaRatioComplex_eq_scaledGammaRatio]
    push_cast; rfl
  rw [heq]
  have h := hb τ hτ
  rwa [show 2 * (1 : ℝ) * σ + (n : ℝ) / 2 - (1 + (n : ℝ) / 2) = 2 * σ - 1 by ring] at h

end PolygammaAndIteratedDeriv

/-! ### 4. Critical-Line Unitarity and Derivative Bounds -/

section CriticalLine

private lemma norm_Gamma_div_conj_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z / Complex.Gamma (conj z)‖ = 1 := by
  rw [Complex.Gamma_conj, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz))]

/-- Critical-line unitarity for `archGammaRatioRealEven`:
`‖archGammaRatioRealEven (1 / 2 + τ * I)‖ = 1` for every `τ : ℝ`. -/
theorem norm_archGammaRatioRealEven_half (τ : ℝ) :
    ‖archGammaRatioRealEven ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ = 1 := by
  rw [archGammaRatioRealEven_def]
  have hconj : (1 - ((1 / 2 : ℂ) + (τ : ℂ) * I)) / 2 = conj (((1 / 2 : ℂ) + (τ : ℂ) * I) / 2) := by
    rw [map_div₀, map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [hconj]
  exact norm_Gamma_div_conj_of_re_pos (by simp)

/-- Critical-line unitarity for `archGammaRatioRealOdd`:
`‖archGammaRatioRealOdd (1 / 2 + τ * I)‖ = 1` for every `τ : ℝ`. -/
theorem norm_archGammaRatioRealOdd_half (τ : ℝ) :
    ‖archGammaRatioRealOdd ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ = 1 := by
  rw [archGammaRatioRealOdd_def]
  have hconj : (2 - ((1 / 2 : ℂ) + (τ : ℂ) * I)) / 2 =
      conj (((1 / 2 : ℂ) + (τ : ℂ) * I + 1) / 2) := by
    rw [map_div₀, map_add, map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hre : (((1 / 2 : ℂ) + (τ : ℂ) * I + 1) / 2).re = 3 / 4 := by simp; norm_num
  rw [hconj]
  exact norm_Gamma_div_conj_of_re_pos (by rw [hre]; norm_num)

/-- Critical-line unitarity for `archGammaRatioComplex n`:
`‖archGammaRatioComplex n (1 / 2 + τ * I)‖ = 1` for every `n : ℕ` and `τ : ℝ`. -/
theorem norm_archGammaRatioComplex_half (n : ℕ) (τ : ℝ) :
    ‖archGammaRatioComplex n ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ = 1 := by
  rw [archGammaRatioComplex_def]
  have hconj : 1 - ((1 / 2 : ℂ) + (τ : ℂ) * I) + (n : ℂ) / 2 =
      conj ((1 / 2 : ℂ) + (τ : ℂ) * I + (n : ℂ) / 2) := by
    rw [map_add, map_add, map_div₀, map_div₀, map_one, map_ofNat, map_natCast, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hre : ((1 / 2 : ℂ) + (τ : ℂ) * I + (n : ℂ) / 2).re = 1 / 2 + (n : ℝ) / 2 := by simp
  rw [hconj]
  exact norm_Gamma_div_conj_of_re_pos (by rw [hre]; positivity)

/-- Critical-line unitarity for `deligneRatioReal ε`:
`‖deligneRatioReal ε (1 / 2 + τ * I)‖ = 1` for every `ε : ZMod 2` and `τ : ℝ`. -/
theorem norm_deligneRatioReal_half (ε : ZMod 2) (τ : ℝ) :
    ‖deligneRatioReal ε ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ = 1 := by
  have hpi : ‖(Real.pi : ℂ) ^ ((1 / 2 : ℂ) - ((1 / 2 : ℂ) + (τ : ℂ) * I))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    simp
  rcases zmod2_eq_zero_or_one ε with rfl | rfl
  · rw [deligneRatioReal_zero_eq, norm_mul, hpi, one_mul, norm_archGammaRatioRealEven_half]
  · rw [deligneRatioReal_one_eq, norm_mul, hpi, one_mul, norm_archGammaRatioRealOdd_half]

/-- Critical-line unitarity for `deligneRatioComplex n`:
`‖deligneRatioComplex n (1 / 2 + τ * I)‖ = 1` for every `n : ℕ` and `τ : ℝ`. -/
theorem norm_deligneRatioComplex_half (n : ℕ) (τ : ℝ) :
    ‖deligneRatioComplex n ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ = 1 := by
  have h2pi : ‖((2 : ℂ) * Real.pi) ^ (1 - 2 * ((1 / 2 : ℂ) + (τ : ℂ) * I))‖ = 1 := by
    rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre : (1 - 2 * ((1 / 2 : ℂ) + (τ : ℂ) * I)).re = 0 := by simp
    rw [hre, Real.rpow_zero]
  rw [deligneRatioComplex_eq, norm_mul, h2pi, one_mul, norm_archGammaRatioComplex_half]

/-- Critical-line `k`-th derivative bound for `archGammaRatioRealEven`: `O((log |τ|) ^ k)` on
`2 ≤ |τ|`. -/
theorem exists_critical_iteratedDeriv_archGammaRatioRealEven_bound (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k archGammaRatioRealEven ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤
        C * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hb⟩ := exists_vertical_iteratedDeriv_archGammaRatioRealEven_bound (1 / 2) k
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  have h := hb τ hτ; rw [sub_self, Real.rpow_zero, mul_one] at h; simpa using h

/-- Critical-line `k`-th derivative bound for `archGammaRatioRealOdd`: `O((log |τ|) ^ k)` on
`2 ≤ |τ|`. -/
theorem exists_critical_iteratedDeriv_archGammaRatioRealOdd_bound (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k archGammaRatioRealOdd ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤
        C * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hb⟩ := exists_vertical_iteratedDeriv_archGammaRatioRealOdd_bound (1 / 2) k
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  have h := hb τ hτ; rw [sub_self, Real.rpow_zero, mul_one] at h; simpa using h

/-- Critical-line `k`-th derivative bound for `archGammaRatioComplex n`: `O((log |τ|) ^ k)` on
`2 ≤ |τ|`. -/
theorem exists_critical_iteratedDeriv_archGammaRatioComplex_bound (n k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (archGammaRatioComplex n) ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤
        C * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hb⟩ := exists_vertical_iteratedDeriv_archGammaRatioComplex_bound n (1 / 2) k
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  have h := hb τ hτ
  rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Real.rpow_zero, mul_one] at h; simpa using h

/-- Critical-line `k`-th derivative bound for `deligneRatioReal ε`: `O((log |τ|) ^ k)` on
`2 ≤ |τ|`. -/
theorem exists_critical_iteratedDeriv_deligneRatioReal_bound (ε : ZMod 2) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (deligneRatioReal ε) ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤
        C * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hb⟩ := exists_vertical_iteratedDeriv_deligneRatioReal_bound ε (1 / 2) k
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  have h := hb τ hτ; rw [sub_self, Real.rpow_zero, mul_one] at h; simpa using h

/-- Critical-line `k`-th derivative bound for `deligneRatioComplex n`: `O((log |τ|) ^ k)` on
`2 ≤ |τ|`. -/
theorem exists_critical_iteratedDeriv_deligneRatioComplex_bound (n k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (deligneRatioComplex n) ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤
        C * (Real.log |τ|) ^ k := by
  obtain ⟨C, hC, hb⟩ := exists_vertical_iteratedDeriv_deligneRatioComplex_bound n (1 / 2) k
  refine ⟨C, hC, fun τ hτ ↦ ?_⟩
  have h := hb τ hτ
  rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Real.rpow_zero, mul_one] at h; simpa using h

end CriticalLine

/-! ### 5. Uniform Vertical-Strip Reciprocal Bounds for `Gammaℝ⁻¹` and `Gammaℂ⁻¹` -/

section StripReciprocalBounds

private lemma exists_bound_on_strip_abs_Icc {q : ℝ × ℝ → ℝ} {a₀ a₁ R : ℝ}
    (h1 : ContinuousOn q (Icc a₀ a₁ ×ˢ Icc 1 R))
    (h2 : ContinuousOn q (Icc a₀ a₁ ×ˢ Icc (-R) (-1))) :
    ∃ M ≥ 0, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ R → q (σ, t) ≤ M := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h1
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h2
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun σ hσ t ht hR ↦ ?_⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · have hb := hM₁ (σ, t) ⟨hσ, by rwa [abs_of_nonneg ht0] at ht, by rwa [abs_of_nonneg ht0] at hR⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · have hb := hM₂ (σ, t) ⟨hσ, by linarith [abs_of_neg ht0], by linarith [abs_of_neg ht0]⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb).trans
      ((le_max_right _ _).trans (le_max_left _ _)))

/-- Uniform vertical-strip upper bound for `(Complex.Gammaℝ (σ + μ + t * I))⁻¹` on
`σ ∈ [a₀, a₁]` and `1 ≤ |t|`. -/
theorem exists_strip_inv_Gammaℝ_bound (a₀ a₁ μ : ℝ) (h : a₀ ≤ a₁) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gammaℝ ((σ : ℂ) + (μ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
        C * |t| ^ (-(σ + μ - 1) / 2) * Real.exp (Real.pi * |t| / 4) := by
  obtain ⟨c₁, _, hc₁, _, hstrip⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds ((a₀ + μ) / 2) ((a₁ + μ) / 2)
  let q : ℝ × ℝ → ℝ := fun p ↦
    ‖(Complex.Gammaℝ ((p.1 : ℂ) + (μ : ℂ) + (p.2 : ℂ) * I))⁻¹‖ /
      (|p.2| ^ (-(p.1 + μ - 1) / 2) * Real.exp (Real.pi * |p.2| / 4))
  have hq_cont (K : Set (ℝ × ℝ)) (hK : ∀ p ∈ K, 1 ≤ |p.2|) : ContinuousOn q K := by
    refine ContinuousOn.div ?_ ?_ (fun p hp ↦
      mul_ne_zero (Real.rpow_pos_of_pos (by linarith [hK p hp]) _).ne' (Real.exp_pos _).ne')
    · exact (Complex.differentiable_Gammaℝ_inv.continuous.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          (p.1 : ℂ) + (μ : ℂ) + (p.2 : ℂ) * I)).norm.continuousOn
    · refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.rpow (continuous_abs.comp continuous_snd).continuousOn
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦ -(p.1 + μ - 1) / 2).continuousOn
          (fun p hp ↦ Or.inl (by linarith [hK p hp]))
      · exact (Real.continuous_exp.comp
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.pi * |p.2| / 4)).continuousOn
  obtain ⟨M, _, hM⟩ := exists_bound_on_strip_abs_Icc
    (hq_cont (Icc a₀ a₁ ×ˢ Icc 1 2) fun p hp ↦ by
      rw [abs_of_nonneg (by linarith [hp.2.1])]; exact hp.2.1)
    (hq_cont (Icc a₀ a₁ ×ˢ Icc (-2) (-1)) fun p hp ↦ by
      rw [abs_of_neg (by linarith [hp.2.2])]; linarith [hp.2.2])
  set B_pi : ℝ := max (Real.pi ^ ((a₀ + μ) / 2)) (Real.pi ^ ((a₁ + μ) / 2))
  set B_two : ℝ := max ((2 : ℝ) ^ ((a₀ + μ - 1) / 2)) ((2 : ℝ) ^ ((a₁ + μ - 1) / 2))
  have hB_pi_eq : B_pi = Real.pi ^ ((a₁ + μ) / 2) :=
    max_eq_right (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith))
  have hB_two_eq : B_two = (2 : ℝ) ^ ((a₁ + μ - 1) / 2) :=
    max_eq_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  set C_tail : ℝ := B_pi * B_two / c₁
  set C : ℝ := max M C_tail
  have hC_pos : 0 < C := lt_of_lt_of_le
    (by dsimp only [C_tail]; rw [hB_pi_eq, hB_two_eq]; positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun σ hσ t ht ↦ ?_⟩
  have hden_pos : 0 < |t| ^ (-(σ + μ - 1) / 2) * Real.exp (Real.pi * |t| / 4) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  rcases le_total |t| 2 with hle2 | hge2
  · rw [mul_assoc]
    exact ((div_le_iff₀ hden_pos).mp (hM σ hσ t ht hle2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hden_pos.le)
  · have ht2 : 1 ≤ |t / 2| := by rw [abs_div, abs_two]; linarith
    have hlow := (hstrip ((σ + μ) / 2) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (t / 2) ht2).1
    have harg_eq : ((σ : ℂ) + (μ : ℂ) + (t : ℂ) * I) / 2 =
        (((σ + μ) / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by push_cast; ring
    have hpi_norm : ‖((Real.pi : ℂ) ^ (-((σ : ℂ) + (μ : ℂ) + (t : ℂ) * I) / 2))⁻¹‖ =
        Real.pi ^ ((σ + μ) / 2) := by
      rw [← Complex.cpow_neg, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      congr 1; simp; ring
    have hpi_le : Real.pi ^ ((σ + μ) / 2) ≤ B_pi := by
      rw [hB_pi_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith [hσ.2])
    have htwo_le : (2 : ℝ) ^ ((σ + μ - 1) / 2) ≤ B_two := by
      rw [hB_two_eq]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hσ.2])
    have hinv_le : ‖(Complex.Gamma ((((σ + μ) / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I))⁻¹‖ ≤
        (2 : ℝ) ^ ((σ + μ - 1) / 2) / c₁ * |t| ^ (-(σ + μ - 1) / 2) *
          Real.exp (Real.pi * |t| / 4) := by
      rw [norm_inv]
      refine (inv_anti₀ (by positivity) hlow).trans_eq ?_
      rw [show (σ + μ) / 2 - 1 / 2 = (σ + μ - 1) / 2 by ring, abs_div, abs_two,
        Real.div_rpow (abs_nonneg t) zero_le_two,
        show -Real.pi * (|t| / 2) / 2 = -(Real.pi * |t| / 4) by ring, Real.exp_neg,
        show -(σ + μ - 1) / 2 = -((σ + μ - 1) / 2) by ring, Real.rpow_neg (abs_nonneg t)]
      field_simp
    rw [Complex.Gammaℝ_def, mul_inv, norm_mul, hpi_norm, harg_eq]
    calc Real.pi ^ ((σ + μ) / 2) *
          ‖(Complex.Gamma ((((σ + μ) / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I))⁻¹‖
        ≤ B_pi * ((2 : ℝ) ^ ((σ + μ - 1) / 2) / c₁ * |t| ^ (-(σ + μ - 1) / 2) *
            Real.exp (Real.pi * |t| / 4)) :=
          mul_le_mul hpi_le hinv_le (norm_nonneg _) (by rw [hB_pi_eq]; positivity)
      _ = (2 : ℝ) ^ ((σ + μ - 1) / 2) * (B_pi / c₁ *
            (|t| ^ (-(σ + μ - 1) / 2) * Real.exp (Real.pi * |t| / 4))) := by ring
      _ ≤ B_two * (B_pi / c₁ *
            (|t| ^ (-(σ + μ - 1) / 2) * Real.exp (Real.pi * |t| / 4))) :=
          mul_le_mul_of_nonneg_right htwo_le (by rw [hB_pi_eq]; positivity)
      _ = C_tail * (|t| ^ (-(σ + μ - 1) / 2) * Real.exp (Real.pi * |t| / 4)) := by
          dsimp only [C_tail]; ring
      _ ≤ C * (|t| ^ (-(σ + μ - 1) / 2) * Real.exp (Real.pi * |t| / 4)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hden_pos.le
      _ = C * |t| ^ (-(σ + μ - 1) / 2) * Real.exp (Real.pi * |t| / 4) := by ring

/-- Uniform vertical-strip upper bound for `(Complex.Gammaℂ (σ + ν + t * I))⁻¹` on
`σ ∈ [a₀, a₁]` and `1 ≤ |t|`. -/
theorem exists_strip_inv_Gammaℂ_bound (a₀ a₁ ν : ℝ) (h : a₀ ≤ a₁) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gammaℂ ((σ : ℂ) + (ν : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
        C * |t| ^ (-(σ + ν - 1 / 2)) * Real.exp (Real.pi * |t| / 2) := by
  obtain ⟨c₁, _, hc₁, _, hstrip⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (a₀ + ν) (a₁ + ν)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set B_2pi : ℝ := max ((2 * Real.pi) ^ (a₀ + ν)) ((2 * Real.pi) ^ (a₁ + ν))
  have hB_2pi_eq : B_2pi = (2 * Real.pi) ^ (a₁ + ν) :=
    max_eq_right (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith))
  set C : ℝ := B_2pi / (2 * c₁)
  refine ⟨C, by dsimp only [C]; rw [hB_2pi_eq]; positivity, fun σ hσ t ht ↦ ?_⟩
  have hlow := (hstrip (σ + ν) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t ht).1
  have hlo_pos : 0 < c₁ * |t| ^ (σ + ν - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := by
    have : 0 < |t| := by linarith
    positivity
  have hpow_norm : ‖(((2 : ℂ) * Real.pi) ^ (-((σ : ℂ) + (ν : ℂ) + (t : ℂ) * I)))⁻¹‖ =
      (2 * Real.pi) ^ (σ + ν) := by
    rw [← Complex.cpow_neg, neg_neg, show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos]
    simp
  have hpow_le : (2 * Real.pi) ^ (σ + ν) ≤ B_2pi := by
    rw [hB_2pi_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith [hσ.2])
  have hG_inv : ‖(Complex.Gamma (((σ + ν : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
      c₁⁻¹ * |t| ^ (-(σ + ν - 1 / 2)) * Real.exp (Real.pi * |t| / 2) := by
    rw [norm_inv]
    refine (inv_anti₀ hlo_pos hlow).trans_eq ?_
    rw [show -Real.pi * |t| / 2 = -(Real.pi * |t| / 2) by ring, Real.exp_neg,
      Real.rpow_neg (abs_nonneg t)]
    field_simp
  rw [Complex.Gammaℂ_def, mul_inv, mul_inv, norm_mul, norm_mul, norm_inv, Complex.norm_two,
    hpow_norm, show (σ : ℂ) + (ν : ℂ) + (t : ℂ) * I = ((σ + ν : ℝ) : ℂ) + (t : ℂ) * I by
      push_cast; ring]
  calc (2 : ℝ)⁻¹ * (2 * Real.pi) ^ (σ + ν) *
        ‖(Complex.Gamma (((σ + ν : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖
      ≤ (2 : ℝ)⁻¹ * B_2pi *
          (c₁⁻¹ * |t| ^ (-(σ + ν - 1 / 2)) * Real.exp (Real.pi * |t| / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hG_inv
          (norm_nonneg _) (by positivity)
    _ = C * |t| ^ (-(σ + ν - 1 / 2)) * Real.exp (Real.pi * |t| / 2) := by
        dsimp only [C]; field_simp

private lemma exists_strip_shift_of_base_bound {f : ℂ → ℝ} {a₀ a₁ c_exp : ℝ}
    (hf_cont : Continuous f) (hc_exp : 0 ≤ c_exp) (p : ℝ → ℝ)
    (hp_cont : Continuous p) (hp_bdd : ∃ E : ℝ, ∀ σ ∈ Icc a₀ a₁, |p σ| ≤ E)
    (hbase : ∃ C₀ > 0, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| →
      f ((σ : ℂ) + (t : ℂ) * I) ≤ C₀ * |t| ^ (p σ) * Real.exp (c_exp * |t|))
    (t₀ : ℝ) :
    ∃ C > 0, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| →
      f ((σ : ℂ) + ((t + t₀ : ℝ) : ℂ) * I) ≤ C * |t| ^ (p σ) * Real.exp (c_exp * |t|) := by
  obtain ⟨C₀, hC₀, hbase⟩ := hbase
  obtain ⟨E, hE⟩ := hp_bdd
  set R : ℝ := 2 * |t₀| + 2
  let q : ℝ × ℝ → ℝ := fun x ↦
    f ((x.1 : ℂ) + ((x.2 + t₀ : ℝ) : ℂ) * I) / (|x.2| ^ (p x.1) * Real.exp (c_exp * |x.2|))
  have hq_cont (K : Set (ℝ × ℝ)) (hK : ∀ x ∈ K, 1 ≤ |x.2|) : ContinuousOn q K := by
    refine ContinuousOn.div ?_ ?_ (fun x hx ↦
      mul_ne_zero (Real.rpow_pos_of_pos (by linarith [hK x hx]) _).ne' (Real.exp_pos _).ne')
    · exact (hf_cont.comp (by fun_prop : Continuous fun x : ℝ × ℝ ↦
        (x.1 : ℂ) + ((x.2 + t₀ : ℝ) : ℂ) * I)).continuousOn
    · refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.rpow (continuous_abs.comp continuous_snd).continuousOn
          (hp_cont.comp continuous_fst).continuousOn (fun x hx ↦ Or.inl (by linarith [hK x hx]))
      · exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_abs.comp continuous_snd))).continuousOn
  obtain ⟨M, _, hM⟩ := exists_bound_on_strip_abs_Icc
    (hq_cont (Icc a₀ a₁ ×ˢ Icc 1 R) fun x hx ↦ by
      rw [abs_of_nonneg (by linarith [hx.2.1])]; exact hx.2.1)
    (hq_cont (Icc a₀ a₁ ×ˢ Icc (-R) (-1)) fun x hx ↦ by
      rw [abs_of_neg (by linarith [hx.2.2])]; linarith [hx.2.2])
  set C_tail : ℝ := C₀ * (2 : ℝ) ^ E * Real.exp (c_exp * |t₀|)
  set C : ℝ := max M C_tail
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun σ hσ t ht ↦ ?_⟩
  have hden_pos : 0 < |t| ^ (p σ) * Real.exp (c_exp * |t|) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  rcases le_total |t| R with hleR | hgeR
  · rw [mul_assoc]
    exact ((div_le_iff₀ hden_pos).mp (hM σ hσ t ht hleR)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hden_pos.le)
  · have hR_def : R = 2 * |t₀| + 2 := rfl
    have ht_ge2 : 2 ≤ |t| := by linarith [abs_nonneg t₀]
    have ht_lo : |t| / 2 ≤ |t + t₀| := by
      have htri : |t| - |t₀| ≤ |t + t₀| := by
        simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub t (-t₀)
      linarith
    have ht_hi : |t + t₀| ≤ 2 * |t| := by linarith [abs_add_le t t₀]
    have hb := hbase σ hσ (t + t₀) (by linarith)
    have hα_abs : |p σ| ≤ E := hE σ hσ
    have hrpow_le : |t + t₀| ^ (p σ) ≤ (2 : ℝ) ^ E * |t| ^ (p σ) := by
      rcases le_or_gt 0 (p σ) with hα0 | hα0
      · calc |t + t₀| ^ (p σ) ≤ (2 * |t|) ^ (p σ) := Real.rpow_le_rpow (abs_nonneg _) ht_hi hα0
          _ = (2 : ℝ) ^ (p σ) * |t| ^ (p σ) := Real.mul_rpow zero_le_two (abs_nonneg t)
          _ ≤ (2 : ℝ) ^ E * |t| ^ (p σ) := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two ((le_abs_self _).trans hα_abs))
              (Real.rpow_nonneg (abs_nonneg t) _)
      · calc |t + t₀| ^ (p σ) ≤ (|t| / 2) ^ (p σ) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) ht_lo hα0.le
          _ = (2 : ℝ) ^ (-p σ) * |t| ^ (p σ) := by
              rw [Real.div_rpow (abs_nonneg t) zero_le_two, div_eq_inv_mul,
                ← Real.rpow_neg zero_le_two]
          _ ≤ (2 : ℝ) ^ E * |t| ^ (p σ) := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two ((neg_le_abs _).trans hα_abs))
              (Real.rpow_nonneg (abs_nonneg t) _)
    have hexp_le : Real.exp (c_exp * |t + t₀|) ≤
        Real.exp (c_exp * |t₀|) * Real.exp (c_exp * |t|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [abs_add_le t t₀])
    calc f ((σ : ℂ) + ((t + t₀ : ℝ) : ℂ) * I)
        ≤ C₀ * |t + t₀| ^ (p σ) * Real.exp (c_exp * |t + t₀|) := hb
      _ ≤ C₀ * ((2 : ℝ) ^ E * |t| ^ (p σ)) *
            (Real.exp (c_exp * |t₀|) * Real.exp (c_exp * |t|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hC₀.le) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ = C_tail * (|t| ^ (p σ) * Real.exp (c_exp * |t|)) := by dsimp only [C_tail]; ring
      _ ≤ C * (|t| ^ (p σ) * Real.exp (c_exp * |t|)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hden_pos.le
      _ = C * |t| ^ (p σ) * Real.exp (c_exp * |t|) := by ring

private lemma exists_abs_bound_on_Icc_of_continuous {p : ℝ → ℝ} (hp : Continuous p) (a₀ a₁ : ℝ) :
    ∃ E : ℝ, ∀ σ ∈ Icc a₀ a₁, |p σ| ≤ E := by
  obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.continuousOn
  exact ⟨E, fun σ hσ ↦ Real.norm_eq_abs _ ▸ hE σ hσ⟩

/-- Imaginary-shift uniform vertical-strip upper bound for
`(Complex.Gammaℝ (σ + μ + (t + t₀) * I))⁻¹` on `σ ∈ [a₀, a₁]` and `1 ≤ |t|`. -/
theorem exists_strip_inv_Gammaℝ_shift_bound (a₀ a₁ μ t₀ : ℝ) (h : a₀ ≤ a₁) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gammaℝ ((σ : ℂ) + (μ : ℂ) + ((t + t₀ : ℝ) : ℂ) * I))⁻¹‖ ≤
        C * |t| ^ (-(σ + μ - 1) / 2) * Real.exp (Real.pi * |t| / 4) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_strip_inv_Gammaℝ_bound a₀ a₁ μ h
  obtain ⟨C, hC, hb⟩ := exists_strip_shift_of_base_bound
    (f := fun z : ℂ ↦ ‖(Complex.Gammaℝ (z + (μ : ℂ)))⁻¹‖) (a₀ := a₀) (a₁ := a₁)
    (c_exp := Real.pi / 4)
    (Complex.differentiable_Gammaℝ_inv.continuous.comp (continuous_id.add continuous_const)).norm
    (by positivity) (fun σ ↦ -(σ + μ - 1) / 2) (by fun_prop)
    (exists_abs_bound_on_Icc_of_continuous (by fun_prop) a₀ a₁)
    ⟨C₀, hC₀, fun σ hσ t ht ↦ by
      simpa [add_right_comm, show Real.pi / 4 * |t| = Real.pi * |t| / 4 by ring] using
        hb₀ σ hσ t ht⟩
    t₀
  refine ⟨C, hC, fun σ hσ t ht ↦ ?_⟩
  simpa [add_right_comm, show Real.pi / 4 * |t| = Real.pi * |t| / 4 by ring] using hb σ hσ t ht

/-- Imaginary-shift uniform vertical-strip upper bound for
`(Complex.Gammaℂ (σ + ν + (t + t₀) * I))⁻¹` on `σ ∈ [a₀, a₁]` and `1 ≤ |t|`. -/
theorem exists_strip_inv_Gammaℂ_shift_bound (a₀ a₁ ν t₀ : ℝ) (h : a₀ ≤ a₁) :
    ∃ C > 0, ∀ σ ∈ Set.Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gammaℂ ((σ : ℂ) + (ν : ℂ) + ((t + t₀ : ℝ) : ℂ) * I))⁻¹‖ ≤
        C * |t| ^ (-(σ + ν - 1 / 2)) * Real.exp (Real.pi * |t| / 2) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_strip_inv_Gammaℂ_bound a₀ a₁ ν h
  obtain ⟨C, hC, hb⟩ := exists_strip_shift_of_base_bound
    (f := fun z : ℂ ↦ ‖(Complex.Gammaℂ (z + (ν : ℂ)))⁻¹‖) (a₀ := a₀) (a₁ := a₁)
    (c_exp := Real.pi / 2)
    (Complex.differentiable_Gammaℂ_inv.continuous.comp (continuous_id.add continuous_const)).norm
    (by positivity) (fun σ ↦ -(σ + ν - 1 / 2)) (by fun_prop)
    (exists_abs_bound_on_Icc_of_continuous (by fun_prop) a₀ a₁)
    ⟨C₀, hC₀, fun σ hσ t ht ↦ by
      simpa [add_right_comm, show Real.pi / 2 * |t| = Real.pi * |t| / 2 by ring] using
        hb₀ σ hσ t ht⟩
    t₀
  refine ⟨C, hC, fun σ hσ t ht ↦ ?_⟩
  simpa [add_right_comm, show Real.pi / 2 * |t| = Real.pi * |t| / 2 by ring] using hb σ hσ t ht

end StripReciprocalBounds

end IdelicZeta
