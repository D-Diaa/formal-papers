module

public import PaperLib.Analysis.Polynomial.PolyaFrequency.Basic
public import PaperLib.Optimization.Control.ContinuousBehavioral.ProperRational
public import PaperLib.Optimization.RobustControl.HInftyCertificate
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Positive-Real, Hurwitz-Stable, and Minimum-Phase Rational Transfer Functions

Frequency-domain control-theoretic properties of single-input single-output real rational
transfer functions `r : RatFunc ℝ`, evaluated in `ℂ` via Mathlib's `RatFunc.eval (algebraMap ℝ ℂ)`.
Covers Hurwitz and BIBO stability, minimum-phase zeros, positive-real (passive) and strictly
positive-real transfer functions, closure under addition and negative-feedback interconnection,
first-order and Chen--Smith biquadratic positive-real criteria, and exact $\mathcal{H}_\infty$-norm
formulas via `RobustControl.hInftyNorm`.

## Main declarations

- Evaluation helpers on `RatFunc`: `RatFunc.denom_neg`, `RatFunc.num_neg`, `RatFunc.eval_neg`,
  `RatFunc.eval_sub`, `RatFunc.eval_div_algebraMap`, `RatFunc.eval_inv`, `RatFunc.eval_div`,
  `RatFunc.eval_complex_eq_aeval`, `RatFunc.eval_complex_div_algebraMap`,
  `RatFunc.eval_conj_complex`, `RatFunc.norm_eval_imag_neg`, `RatFunc.continuousAt_eval_complex`.
- Stability & minimum phase: `RatFunc.IsHurwitzStable`, `RatFunc.IsBIBOStable`,
  `RatFunc.IsMinimumPhase`, `RatFunc.isHurwitzStable_div_of_isHurwitzStable`,
  `RatFunc.IsHurwitzStable.add`, `RatFunc.IsHurwitzStable.mul`,
  `RatFunc.isMinimumPhase_neg_iff`.
- Passivity & positive realness: `RatFunc.IsPositiveReal`, `RatFunc.IsStrictlyPositiveReal`,
  `RatFunc.IsStrictlyPositiveReal.isPositiveReal`, `RatFunc.IsPositiveReal.add`,
  `RatFunc.IsPositiveReal.smul_nonneg`, `RatFunc.isHurwitzStable_negFeedback`,
  `RatFunc.isPositiveReal_negFeedback`, `RatFunc.isStrictlyPositiveReal_negFeedback`,
  `RatFunc.isStrictlyPositiveReal_firstOrder`, `RatFunc.isPositiveReal_bandpass`,
  `RatFunc.isPositiveReal_biquadratic`.
- Rational $\mathcal{H}_\infty$-norm: `RatFunc.hInftyNorm`, `RatFunc.hInftyNorm_nonneg`,
  `RatFunc.norm_eval_imag_le_hInftyNorm`, `RatFunc.IsBIBOStable.bddAbove_norm_imag`,
  `RatFunc.hInftyNorm_mul_le`, `RatFunc.hInftyNorm_eq_of_tendsto_atTop_of_monotoneOn`,
  `RatFunc.hInftyNorm_inv_quadratic`.
- Non-vacuity and sharpness witnesses: `RatFunc.positiveReal_witnesses`.
-/

public section

universe u

open Filter Polynomial Topology

namespace RatFunc

/-! ### 1. Reduced-fraction and evaluation helpers -/

section EvalHelpers

variable {K L : Type u} [Field K] [Field L]

/-- The reduced denominator of `-r` equals the reduced denominator of `r`. -/
theorem denom_neg (r : RatFunc K) : (-r).denom = r.denom := by
  have hd1 : (-r).denom ∣ r.denom := by
    rw [RatFunc.denom_dvd r.denom_ne_zero]
    exact ⟨-r.num, by rw [map_neg, neg_div, RatFunc.num_div_denom]⟩
  have hd2 : r.denom ∣ (-r).denom := by
    rw [RatFunc.denom_dvd (-r).denom_ne_zero]
    exact ⟨-(-r).num, by rw [map_neg, neg_div, RatFunc.num_div_denom, neg_neg]⟩
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom (-r))
    (RatFunc.monic_denom r) (associated_of_dvd_dvd hd1 hd2)

/-- The reduced numerator of `-r` equals `-r.num`. -/
theorem num_neg (r : RatFunc K) : (-r).num = -r.num := by
  have h := RatFunc.num_denom_neg r
  rw [denom_neg] at h
  exact mul_right_cancel₀ r.denom_ne_zero h

/-- The reduced denominator of `r - s` divides `r.denom * s.denom`. -/
theorem denom_sub_dvd (r s : RatFunc K) : (r - s).denom ∣ r.denom * s.denom := by
  rw [sub_eq_add_neg, ← denom_neg s]
  exact RatFunc.denom_add_dvd r (-s)

/-- Evaluation of `-r` equals `-eval f a r` unconditionally. -/
theorem eval_neg (f : K →+* L) (a : L) (r : RatFunc K) :
    RatFunc.eval f a (-r) = -RatFunc.eval f a r := by
  rw [RatFunc.eval, RatFunc.eval, num_neg, denom_neg, Polynomial.eval₂_neg, neg_div]

/-- Evaluation of `r - s` equals `eval f a r - eval f a s` away from poles. -/
theorem eval_sub {f : K →+* L} {a : L} {r s : RatFunc K}
    (hr : r.denom.eval₂ f a ≠ 0) (hs : s.denom.eval₂ f a ≠ 0) :
    RatFunc.eval f a (r - s) = RatFunc.eval f a r - RatFunc.eval f a s := by
  rw [sub_eq_add_neg, RatFunc.eval_add f a hr (by rwa [denom_neg]), RatFunc.eval_neg,
    sub_eq_add_neg]

/-- Evaluation of a polynomial quotient `g / h` coincides with `g(a) / h(a)` whenever `h(a) ≠ 0`. -/
theorem eval_div_algebraMap {f : K →+* L} {a : L} {g h : K[X]}
    (hha : h.eval₂ f a ≠ 0) :
    RatFunc.eval f a (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h) =
      g.eval₂ f a / h.eval₂ f a := by
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hha
  set r : RatFunc K := algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h
  have hdvd : r.denom ∣ h := RatFunc.denom_div_dvd g h
  have hrden : r.denom.eval₂ f a ≠ 0 := by
    intro h0
    exact hha (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a hdvd h0)
  have hmul : r.num * h = g * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hh0).mpr rfl
  have hev := congrArg (Polynomial.eval₂ f a) hmul
  simp only [Polynomial.eval₂_mul] at hev
  rw [RatFunc.eval, div_eq_div_iff hrden hha]
  exact hev

/-- Evaluation of `r⁻¹` equals `(eval f a r)⁻¹` whenever `r.num` does not vanish at `a`. -/
theorem eval_inv {f : K →+* L} {a : L} {r : RatFunc K}
    (hnum : r.num.eval₂ f a ≠ 0) :
    RatFunc.eval f a r⁻¹ = (RatFunc.eval f a r)⁻¹ := by
  have hinv_eq : r⁻¹ = algebraMap K[X] (RatFunc K) r.denom / algebraMap K[X] (RatFunc K) r.num := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [inv_div]
  rw [hinv_eq, eval_div_algebraMap hnum, RatFunc.eval, inv_div]

/-- Evaluation of `r / s` equals `eval f a r / eval f a s` away from poles of `r` and zeros of
`s`. -/
theorem eval_div {f : K →+* L} {a : L} {r s : RatFunc K}
    (hr : r.denom.eval₂ f a ≠ 0) (hs_num : s.num.eval₂ f a ≠ 0) :
    RatFunc.eval f a (r / s) = RatFunc.eval f a r / RatFunc.eval f a s := by
  have hsinv_den : s⁻¹.denom.eval₂ f a ≠ 0 := by
    intro h0
    have hdvd := RatFunc.denom_inv_dvd s
    exact hs_num (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a hdvd h0)
  rw [div_eq_mul_inv, RatFunc.eval_mul f a hr hsinv_den, eval_inv hs_num, div_eq_mul_inv]

/-- Complex evaluation of a real rational function respects `Polynomial.aeval`. -/
theorem eval_complex_eq_aeval (r : RatFunc ℝ) (s : ℂ) :
    RatFunc.eval (algebraMap ℝ ℂ) s r = Polynomial.aeval s r.num / Polynomial.aeval s r.denom :=
  rfl

/-- Complex evaluation of a polynomial quotient `g / h` over `ℝ` coincides with
`aeval s g / aeval s h` whenever `aeval s h ≠ 0`. -/
theorem eval_complex_div_algebraMap {s : ℂ} {g h : ℝ[X]} (hha : Polynomial.aeval s h ≠ 0) :
    RatFunc.eval (algebraMap ℝ ℂ) s
        (algebraMap ℝ[X] (RatFunc ℝ) g / algebraMap ℝ[X] (RatFunc ℝ) h) =
      Polynomial.aeval s g / Polynomial.aeval s h :=
  eval_div_algebraMap (f := algebraMap ℝ ℂ) (a := s) (g := g) (h := h) hha

/-- Complex evaluation of a real rational function commutes with complex conjugation. -/
theorem eval_conj_complex (r : RatFunc ℝ) (s : ℂ) :
    RatFunc.eval (algebraMap ℝ ℂ) (starRingEnd ℂ s) r =
      starRingEnd ℂ (RatFunc.eval (algebraMap ℝ ℂ) s r) := by
  rw [eval_complex_eq_aeval, eval_complex_eq_aeval, map_div₀]
  congr 1 <;>
    · rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp

/-- Evaluation of a real rational function at `s = -I * ω` is the complex conjugate of its value at
`s = I * ω`. -/
theorem eval_neg_I_mul_real (r : RatFunc ℝ) (ω : ℝ) :
    RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * ((-ω : ℝ) : ℂ)) r =
      starRingEnd ℂ (RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r) := by
  have hconj : Complex.I * ((-ω : ℝ) : ℂ) = starRingEnd ℂ (Complex.I * (ω : ℂ)) := by
    simp
  rw [hconj, eval_conj_complex]

/-- The complex modulus of a real rational function along the imaginary axis is an even function
of frequency `ω : ℝ`. -/
theorem norm_eval_imag_neg (r : RatFunc ℝ) (ω : ℝ) :
    ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * ((-ω : ℝ) : ℂ)) r‖ =
      ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖ := by
  rw [eval_neg_I_mul_real, Complex.norm_conj]

/-- Complex evaluation of a real rational function is continuous at every point where its reduced
denominator does not vanish. -/
theorem continuousAt_eval_complex (r : RatFunc ℝ) {s : ℂ}
    (hs : Polynomial.aeval s r.denom ≠ 0) :
    ContinuousAt (fun z : ℂ ↦ RatFunc.eval (algebraMap ℝ ℂ) z r) s := by
  have hnum_eq : (fun z : ℂ ↦ Polynomial.aeval z r.num) =
      fun z : ℂ ↦ (r.num.map (algebraMap ℝ ℂ)).eval z := by
    ext z
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hden_eq : (fun z : ℂ ↦ Polynomial.aeval z r.denom) =
      fun z : ℂ ↦ (r.denom.map (algebraMap ℝ ℂ)).eval z := by
    ext z
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hnum : ContinuousAt (fun z : ℂ ↦ Polynomial.aeval z r.num) s := by
    rw [hnum_eq]
    exact (r.num.map (algebraMap ℝ ℂ)).continuous.continuousAt
  have hden : ContinuousAt (fun z : ℂ ↦ Polynomial.aeval z r.denom) s := by
    rw [hden_eq]
    exact (r.denom.map (algebraMap ℝ ℂ)).continuous.continuousAt
  exact hnum.div hden hs

end EvalHelpers

/-! ### 2. Hurwitz stability, BIBO stability, and minimum phase -/

section Stability

/-- A real rational transfer function `r : RatFunc ℝ` is **Hurwitz stable** if its reduced
denominator polynomial is Hurwitz stable (every pole lies in the open left half-plane
`Re(s) < 0`). -/
def IsHurwitzStable (r : RatFunc ℝ) : Prop :=
  PaperLib.Polynomial.IsHurwitzStable r.denom

/-- Definitional equation for `RatFunc.IsHurwitzStable`. -/
theorem isHurwitzStable_def (r : RatFunc ℝ) :
    r.IsHurwitzStable = PaperLib.Polynomial.IsHurwitzStable r.denom := by rfl

/-- Characterization of `RatFunc.IsHurwitzStable`. -/
@[simp, grind =]
theorem isHurwitzStable_iff (r : RatFunc ℝ) :
    r.IsHurwitzStable ↔ PaperLib.Polynomial.IsHurwitzStable r.denom := by rfl

/-- A real rational transfer function `r : RatFunc ℝ` is **BIBO stable** (belongs to
$\mathcal{RH}_\infty$) if it is proper and Hurwitz stable. -/
def IsBIBOStable (r : RatFunc ℝ) : Prop :=
  PaperLib.RatFunc.IsProper r ∧ r.IsHurwitzStable

/-- Definitional equation for `RatFunc.IsBIBOStable`. -/
theorem isBIBOStable_def (r : RatFunc ℝ) :
    r.IsBIBOStable = (PaperLib.RatFunc.IsProper r ∧ r.IsHurwitzStable) := by rfl

/-- Characterization of `RatFunc.IsBIBOStable`. -/
@[simp, grind =]
theorem isBIBOStable_iff (r : RatFunc ℝ) :
    r.IsBIBOStable ↔ PaperLib.RatFunc.IsProper r ∧ r.IsHurwitzStable := by rfl

/-- A real rational transfer function `r : RatFunc ℝ` is **minimum phase** if it is nonzero,
all its finite zeros lie in the open left half-plane (`PaperLib.Polynomial.IsHurwitzStable r.num`),
and it has no poles in the open right half-plane. -/
def IsMinimumPhase (r : RatFunc ℝ) : Prop :=
  r ≠ 0 ∧ PaperLib.Polynomial.IsHurwitzStable r.num ∧
    ∀ z : ℂ, Polynomial.aeval z r.denom = 0 → z.re ≤ 0

/-- Definitional equation for `RatFunc.IsMinimumPhase`. -/
theorem isMinimumPhase_def (r : RatFunc ℝ) :
    r.IsMinimumPhase =
      (r ≠ 0 ∧ PaperLib.Polynomial.IsHurwitzStable r.num ∧
        ∀ z : ℂ, Polynomial.aeval z r.denom = 0 → z.re ≤ 0) := by
  rfl

/-- Characterization of `RatFunc.IsMinimumPhase`. -/
@[simp, grind =]
theorem isMinimumPhase_iff (r : RatFunc ℝ) :
    r.IsMinimumPhase ↔
      r ≠ 0 ∧ PaperLib.Polynomial.IsHurwitzStable r.num ∧
        ∀ z : ℂ, Polynomial.aeval z r.denom = 0 → z.re ≤ 0 := by
  rfl

private theorem isHurwitzStable_of_dvd {p q : ℝ[X]}
    (hq : PaperLib.Polynomial.IsHurwitzStable q) (hdvd : p ∣ q) :
    PaperLib.Polynomial.IsHurwitzStable p := by
  refine ⟨fun hp0 ↦ hq.ne_zero (by simpa [hp0] using zero_dvd_iff.mp (hp0 ▸ hdvd)), fun z hz ↦ ?_⟩
  rcases hdvd with ⟨k, rfl⟩
  exact hq.re_neg_of_aeval_eq_zero (by simp [hz])

/-- A polynomial quotient `g / h` is Hurwitz stable whenever `h` is Hurwitz stable. -/
theorem isHurwitzStable_div_of_isHurwitzStable {g h : ℝ[X]}
    (hh : PaperLib.Polynomial.IsHurwitzStable h) :
    (algebraMap ℝ[X] (RatFunc ℝ) g / algebraMap ℝ[X] (RatFunc ℝ) h).IsHurwitzStable :=
  isHurwitzStable_of_dvd hh (RatFunc.denom_div_dvd g h)

/-- A polynomial quotient `g / h` is BIBO stable whenever `h` is Hurwitz stable and
`g.degree ≤ h.degree`. -/
theorem isBIBOStable_div_of_isHurwitzStable {g h : ℝ[X]}
    (hh : PaperLib.Polynomial.IsHurwitzStable h) (hdeg : g.degree ≤ h.degree) :
    (algebraMap ℝ[X] (RatFunc ℝ) g / algebraMap ℝ[X] (RatFunc ℝ) h).IsBIBOStable :=
  ⟨PaperLib.RatFunc.isProper_div_of_degree_le hh.ne_zero hdeg,
    isHurwitzStable_div_of_isHurwitzStable hh⟩

/-- The reduced denominator of a Hurwitz-stable transfer function never vanishes in the closed
right half-plane `Re(s) ≥ 0`. -/
theorem IsHurwitzStable.aeval_denom_ne_zero {r : RatFunc ℝ} (hr : r.IsHurwitzStable) {s : ℂ}
    (hs : 0 ≤ s.re) : Polynomial.aeval s r.denom ≠ 0 := by
  intro h0
  linarith [hr.re_neg_of_aeval_eq_zero h0]

/-- Negation preserves Hurwitz stability. -/
theorem isHurwitzStable_neg_iff (r : RatFunc ℝ) :
    (-r).IsHurwitzStable ↔ r.IsHurwitzStable := by
  rw [isHurwitzStable_iff, isHurwitzStable_iff, denom_neg]

/-- Negation preserves BIBO stability. -/
theorem isBIBOStable_neg_iff (r : RatFunc ℝ) :
    (-r).IsBIBOStable ↔ r.IsBIBOStable := by
  rw [isBIBOStable_iff, isBIBOStable_iff, isHurwitzStable_neg_iff]
  exact ⟨fun ⟨hp, hs⟩ ↦ ⟨by simpa using hp.neg, hs⟩, fun ⟨hp, hs⟩ ↦ ⟨hp.neg, hs⟩⟩

/-- Negation preserves the minimum-phase property. -/
theorem isMinimumPhase_neg_iff (r : RatFunc ℝ) :
    (-r).IsMinimumPhase ↔ r.IsMinimumPhase := by
  rw [isMinimumPhase_iff, isMinimumPhase_iff, neg_ne_zero, num_neg, denom_neg]
  have hneg : PaperLib.Polynomial.IsHurwitzStable (-r.num) ↔
      PaperLib.Polynomial.IsHurwitzStable r.num := by
    rw [PaperLib.Polynomial.isHurwitzStable_iff, PaperLib.Polynomial.isHurwitzStable_iff,
      neg_ne_zero]
    simp only [map_neg, neg_eq_zero]
  rw [hneg]

/-- Constant transfer functions are BIBO stable. -/
theorem isBIBOStable_C (a : ℝ) : (RatFunc.C a).IsBIBOStable := by
  refine ⟨PaperLib.RatFunc.isProper_C a, ?_⟩
  rw [isHurwitzStable_iff, RatFunc.denom_C, PaperLib.Polynomial.isHurwitzStable_iff]
  exact ⟨one_ne_zero, fun z hz ↦ by simp at hz⟩

/-- The sum of two Hurwitz-stable rational transfer functions is Hurwitz stable. -/
theorem IsHurwitzStable.add {r s : RatFunc ℝ} (hr : r.IsHurwitzStable) (hs : s.IsHurwitzStable) :
    (r + s).IsHurwitzStable :=
  isHurwitzStable_of_dvd (PaperLib.Polynomial.isHurwitzStable_mul hr hs)
    (RatFunc.denom_add_dvd r s)

/-- The difference of two Hurwitz-stable rational transfer functions is Hurwitz stable. -/
theorem IsHurwitzStable.sub {r s : RatFunc ℝ} (hr : r.IsHurwitzStable) (hs : s.IsHurwitzStable) :
    (r - s).IsHurwitzStable := by
  rw [sub_eq_add_neg]
  exact hr.add ((isHurwitzStable_neg_iff s).mpr hs)

/-- The product of two Hurwitz-stable rational transfer functions is Hurwitz stable. -/
theorem IsHurwitzStable.mul {r s : RatFunc ℝ} (hr : r.IsHurwitzStable) (hs : s.IsHurwitzStable) :
    (r * s).IsHurwitzStable :=
  isHurwitzStable_of_dvd (PaperLib.Polynomial.isHurwitzStable_mul hr hs)
    (RatFunc.denom_mul_dvd r s)

/-- The sum of two BIBO-stable rational transfer functions is BIBO stable. -/
theorem IsBIBOStable.add {r s : RatFunc ℝ} (hr : r.IsBIBOStable) (hs : s.IsBIBOStable) :
    (r + s).IsBIBOStable :=
  ⟨hr.1.add hs.1, hr.2.add hs.2⟩

/-- The product of two BIBO-stable rational transfer functions is BIBO stable. -/
theorem IsBIBOStable.mul {r s : RatFunc ℝ} (hr : r.IsBIBOStable) (hs : s.IsBIBOStable) :
    (r * s).IsBIBOStable :=
  ⟨hr.1.mul hs.1, hr.2.mul hs.2⟩

end Stability

/-! ### 3. Positive-real and strictly positive-real transfer functions -/

section PositiveReal

/-- A real rational transfer function `r : RatFunc ℝ` is **positive real** (passive) if it has no
poles in the open right half-plane `Re(s) > 0` and satisfies `Re(r(s)) ≥ 0` there. -/
def IsPositiveReal (r : RatFunc ℝ) : Prop :=
  ∀ s : ℂ, 0 < s.re →
    Polynomial.aeval s r.denom ≠ 0 ∧ 0 ≤ (RatFunc.eval (algebraMap ℝ ℂ) s r).re

/-- Definitional equation for `RatFunc.IsPositiveReal`. -/
theorem isPositiveReal_def (r : RatFunc ℝ) :
    r.IsPositiveReal =
      (∀ s : ℂ, 0 < s.re →
        Polynomial.aeval s r.denom ≠ 0 ∧ 0 ≤ (RatFunc.eval (algebraMap ℝ ℂ) s r).re) := by rfl

/-- Characterization of `RatFunc.IsPositiveReal`. -/
@[simp, grind =]
theorem isPositiveReal_iff (r : RatFunc ℝ) :
    r.IsPositiveReal ↔
      ∀ s : ℂ, 0 < s.re →
        Polynomial.aeval s r.denom ≠ 0 ∧ 0 ≤ (RatFunc.eval (algebraMap ℝ ℂ) s r).re := by rfl

/-- A real rational transfer function `r : RatFunc ℝ` is **strictly positive real** on the closed
right half-plane if it is Hurwitz stable and satisfies `Re(r(s)) > 0` for all `s : ℂ` with
`Re(s) ≥ 0`. -/
def IsStrictlyPositiveReal (r : RatFunc ℝ) : Prop :=
  r.IsHurwitzStable ∧ ∀ s : ℂ, 0 ≤ s.re → 0 < (RatFunc.eval (algebraMap ℝ ℂ) s r).re

/-- Definitional equation for `RatFunc.IsStrictlyPositiveReal`. -/
theorem isStrictlyPositiveReal_def (r : RatFunc ℝ) :
    r.IsStrictlyPositiveReal =
      (r.IsHurwitzStable ∧ ∀ s : ℂ, 0 ≤ s.re → 0 < (RatFunc.eval (algebraMap ℝ ℂ) s r).re) := by
  rfl

/-- Characterization of `RatFunc.IsStrictlyPositiveReal`. -/
@[simp, grind =]
theorem isStrictlyPositiveReal_iff (r : RatFunc ℝ) :
    r.IsStrictlyPositiveReal ↔
      r.IsHurwitzStable ∧ ∀ s : ℂ, 0 ≤ s.re → 0 < (RatFunc.eval (algebraMap ℝ ℂ) s r).re := by
  rfl

/-- Every strictly positive-real rational transfer function is positive real. -/
theorem IsStrictlyPositiveReal.isPositiveReal {r : RatFunc ℝ} (hr : r.IsStrictlyPositiveReal) :
    r.IsPositiveReal := fun s hs ↦
  ⟨hr.1.aeval_denom_ne_zero hs.le, (hr.2 s hs.le).le⟩

/-- On the boundary `Re(s) ≥ 0`, a positive-real transfer function has nonnegative real part at
every point where its reduced denominator does not vanish. -/
theorem IsPositiveReal.re_nonneg_of_re_nonneg {r : RatFunc ℝ} (hr : r.IsPositiveReal)
    {s : ℂ} (hs : 0 ≤ s.re) (hden : Polynomial.aeval s r.denom ≠ 0) :
    0 ≤ (RatFunc.eval (algebraMap ℝ ℂ) s r).re := by
  by_cases hpos : 0 < s.re
  · exact (hr s hpos).2
  · have hcont : ContinuousAt (fun z : ℂ ↦ (RatFunc.eval (algebraMap ℝ ℂ) z r).re) s :=
      Complex.continuous_re.continuousAt.comp (continuousAt_eval_complex r hden)
    have htend : Tendsto (fun n : ℕ ↦ s + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 s) := by
      have h0r : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h0 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0r
      simpa using tendsto_const_nhds.add h0
    have hcomp : Tendsto (fun n : ℕ ↦
        (RatFunc.eval (algebraMap ℝ ℂ) (s + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) r).re)
        atTop (𝓝 (RatFunc.eval (algebraMap ℝ ℂ) s r).re) :=
      hcont.tendsto.comp htend
    refine ge_of_tendsto hcomp (Eventually.of_forall fun n ↦ (hr _ ?_).2)
    have hinv : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    rw [Complex.add_re, Complex.ofReal_re]
    linarith

/-- The sum of two positive-real rational transfer functions is positive real. -/
theorem IsPositiveReal.add {r₁ r₂ : RatFunc ℝ} (h₁ : r₁.IsPositiveReal) (h₂ : r₂.IsPositiveReal) :
    (r₁ + r₂).IsPositiveReal := by
  intro s hs
  obtain ⟨hd₁, hre₁⟩ := h₁ s hs
  obtain ⟨hd₂, hre₂⟩ := h₂ s hs
  have hd : Polynomial.aeval s (r₁ + r₂).denom ≠ 0 := by
    intro h0
    have hmul := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℝ ℂ) s
      (RatFunc.denom_add_dvd r₁ r₂) h0
    rw [Polynomial.eval₂_mul] at hmul
    exact (mul_eq_zero.mp hmul).elim hd₁ hd₂
  refine ⟨hd, ?_⟩
  rw [RatFunc.eval_add (algebraMap ℝ ℂ) s hd₁ hd₂, Complex.add_re]
  linarith

/-- Scaling a positive-real transfer function by a nonnegative real constant preserves positive
realness. -/
theorem IsPositiveReal.smul_nonneg {c : ℝ} (hc : 0 ≤ c) {r : RatFunc ℝ} (hr : r.IsPositiveReal) :
    (RatFunc.C c * r).IsPositiveReal := by
  intro s hs
  obtain ⟨hd, hre⟩ := hr s hs
  have hdC : Polynomial.aeval s (RatFunc.C c).denom ≠ 0 := by simp
  have hd_mul : Polynomial.aeval s (RatFunc.C c * r).denom ≠ 0 := by
    intro h0
    have hmul := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℝ ℂ) s
      (RatFunc.denom_mul_dvd (RatFunc.C c) r) h0
    rw [Polynomial.eval₂_mul] at hmul
    exact (mul_eq_zero.mp hmul).elim hdC hd
  refine ⟨hd_mul, ?_⟩
  rw [RatFunc.eval_mul (algebraMap ℝ ℂ) s hdC hd, RatFunc.eval_C]
  simpa [Complex.coe_algebraMap] using mul_nonneg hc hre

private theorem re_inv_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < z⁻¹.re := by
  have hz0 : z ≠ 0 := by
    intro h0
    simp [h0] at hz
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

private theorem negFeedback_eq_div {G₁ G₂ : RatFunc ℝ}
    (hcl0 : G₁.denom * G₂.denom + G₁.num * G₂.num ≠ 0) :
    G₁ / (1 + G₁ * G₂) =
      algebraMap ℝ[X] (RatFunc ℝ) (G₁.num * G₂.denom) /
        algebraMap ℝ[X] (RatFunc ℝ) (G₁.denom * G₂.denom + G₁.num * G₂.num) := by
  set n₁ : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) G₁.num
  set d₁ : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) G₁.denom
  set n₂ : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) G₂.num
  set d₂ : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) G₂.denom
  have hd₁ : d₁ ≠ 0 := RatFunc.algebraMap_ne_zero G₁.denom_ne_zero
  have hd₂ : d₂ ≠ 0 := RatFunc.algebraMap_ne_zero G₂.denom_ne_zero
  have hcl : d₁ * d₂ + n₁ * n₂ ≠ 0 := by
    have := RatFunc.algebraMap_ne_zero hcl0
    simpa [n₁, d₁, n₂, d₂, map_add, map_mul] using this
  have hG₁ : G₁ = n₁ / d₁ := (RatFunc.num_div_denom G₁).symm
  have hG₂ : G₂ = n₂ / d₂ := (RatFunc.num_div_denom G₂).symm
  conv_lhs => rw [hG₁, hG₂]
  rw [map_mul, map_add, map_mul, map_mul]
  change (n₁ / d₁) / (1 + n₁ / d₁ * (n₂ / d₂)) = n₁ * d₂ / (d₁ * d₂ + n₁ * n₂)
  field_simp [hd₁, hd₂, hcl]

/-- The denominator polynomial `G₁.denom * G₂.denom + G₁.num * G₂.num` of the negative feedback
interconnection `G₁ / (1 + G₁ * G₂)` is Hurwitz stable whenever `G₁` is strictly positive real
and `G₂` is positive real. -/
theorem isHurwitzStable_negFeedback_denom {G₁ G₂ : RatFunc ℝ}
    (h₁ : G₁.IsStrictlyPositiveReal) (h₂ : G₂.IsPositiveReal) :
    PaperLib.Polynomial.IsHurwitzStable (G₁.denom * G₂.denom + G₁.num * G₂.num) := by
  have hno_rhp : ∀ s : ℂ, 0 ≤ s.re →
      Polynomial.aeval s (G₁.denom * G₂.denom + G₁.num * G₂.num) ≠ 0 := by
    intro s hs hzero
    have hd₁ : Polynomial.aeval s G₁.denom ≠ 0 := h₁.1.aeval_denom_ne_zero hs
    have hre₁ : 0 < (RatFunc.eval (algebraMap ℝ ℂ) s G₁).re := h₁.2 s hs
    have hn₁ : Polynomial.aeval s G₁.num ≠ 0 := by
      intro hn0
      have : RatFunc.eval (algebraMap ℝ ℂ) s G₁ = 0 := by
        rw [eval_complex_eq_aeval, hn0, zero_div]
      simp [this] at hre₁
    simp only [map_add, map_mul] at hzero
    by_cases hd₂ : Polynomial.aeval s G₂.denom = 0
    · rw [hd₂, mul_zero, zero_add] at hzero
      have hn₂ : Polynomial.aeval s G₂.num = 0 := (mul_eq_zero.mp hzero).resolve_left hn₁
      obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom G₂
      have h1 := congrArg (Polynomial.aeval s) hab
      simp [hn₂, hd₂] at h1
    · have hre₂ : 0 ≤ (RatFunc.eval (algebraMap ℝ ℂ) s G₂).re :=
        h₂.re_nonneg_of_re_nonneg hs hd₂
      have hre_inv : 0 < (RatFunc.eval (algebraMap ℝ ℂ) s G₁)⁻¹.re := re_inv_pos_of_re_pos hre₁
      have hsum0 : (RatFunc.eval (algebraMap ℝ ℂ) s G₁)⁻¹ +
          RatFunc.eval (algebraMap ℝ ℂ) s G₂ = 0 := by
        rw [eval_complex_eq_aeval, eval_complex_eq_aeval, inv_div,
          div_add_div _ _ hn₁ hd₂, div_eq_zero_iff]
        left
        linear_combination hzero
      have hre0 := congrArg Complex.re hsum0
      rw [Complex.add_re, Complex.zero_re] at hre0
      linarith
  refine ⟨fun h0 ↦ hno_rhp 1 (by simp) (by simp [h0]), fun z hz ↦ ?_⟩
  by_contra hge
  exact hno_rhp z (not_lt.mp hge) hz

/-- The negative feedback interconnection `G₁ / (1 + G₁ * G₂)` of a strictly positive-real
transfer function `G₁` and a positive-real transfer function `G₂` is Hurwitz stable. -/
theorem isHurwitzStable_negFeedback {G₁ G₂ : RatFunc ℝ}
    (h₁ : G₁.IsStrictlyPositiveReal) (h₂ : G₂.IsPositiveReal) :
    (G₁ / (1 + G₁ * G₂)).IsHurwitzStable := by
  have hden_stab := isHurwitzStable_negFeedback_denom h₁ h₂
  rw [negFeedback_eq_div hden_stab.ne_zero]
  exact isHurwitzStable_div_of_isHurwitzStable hden_stab

/-- The negative feedback interconnection `G₁ / (1 + G₁ * G₂)` of a strictly positive-real
transfer function `G₁` and a positive-real transfer function `G₂` is positive real. -/
theorem isPositiveReal_negFeedback {G₁ G₂ : RatFunc ℝ}
    (h₁ : G₁.IsStrictlyPositiveReal) (h₂ : G₂.IsPositiveReal) :
    (G₁ / (1 + G₁ * G₂)).IsPositiveReal := by
  have hstab := isHurwitzStable_negFeedback h₁ h₂
  have hden_stab := isHurwitzStable_negFeedback_denom h₁ h₂
  have heq := negFeedback_eq_div hden_stab.ne_zero
  intro s hs
  refine ⟨hstab.aeval_denom_ne_zero hs.le, ?_⟩
  have hcl_ne : Polynomial.aeval s (G₁.denom * G₂.denom + G₁.num * G₂.num) ≠ 0 := by
    intro h0
    linarith [hden_stab.re_neg_of_aeval_eq_zero h0]
  rw [heq, eval_complex_div_algebraMap hcl_ne]
  have hd₁ : Polynomial.aeval s G₁.denom ≠ 0 := h₁.1.aeval_denom_ne_zero hs.le
  obtain ⟨hd₂, hre₂⟩ := h₂ s hs
  have hre₁ : 0 < (RatFunc.eval (algebraMap ℝ ℂ) s G₁).re := h₁.2 s hs.le
  have hn₁ : Polynomial.aeval s G₁.num ≠ 0 := by
    intro hn0
    have : RatFunc.eval (algebraMap ℝ ℂ) s G₁ = 0 := by
      rw [eval_complex_eq_aeval, hn0, zero_div]
    simp [this] at hre₁
  have hsum_re : 0 < ((RatFunc.eval (algebraMap ℝ ℂ) s G₁)⁻¹ +
      RatFunc.eval (algebraMap ℝ ℂ) s G₂).re := by
    rw [Complex.add_re]
    linarith [re_inv_pos_of_re_pos hre₁]
  have hrec : Polynomial.aeval s (G₁.num * G₂.denom) /
      Polynomial.aeval s (G₁.denom * G₂.denom + G₁.num * G₂.num) =
      ((RatFunc.eval (algebraMap ℝ ℂ) s G₁)⁻¹ + RatFunc.eval (algebraMap ℝ ℂ) s G₂)⁻¹ := by
    rw [eval_complex_eq_aeval, eval_complex_eq_aeval, inv_div]
    simp only [map_add, map_mul]
    field_simp [hd₁, hd₂, hn₁, hcl_ne]
  rw [hrec]
  exact (re_inv_pos_of_re_pos hsum_re).le

/-- The negative feedback interconnection `G₁ / (1 + G₁ * G₂)` of a strictly positive-real
transfer function `G₁` and a Hurwitz-stable positive-real transfer function `G₂` is strictly
positive real on the closed right half-plane. -/
theorem isStrictlyPositiveReal_negFeedback {G₁ G₂ : RatFunc ℝ}
    (h₁ : G₁.IsStrictlyPositiveReal) (h₂ : G₂.IsPositiveReal) (h₂_stab : G₂.IsHurwitzStable) :
    (G₁ / (1 + G₁ * G₂)).IsStrictlyPositiveReal := by
  have hstab := isHurwitzStable_negFeedback h₁ h₂
  have hden_stab := isHurwitzStable_negFeedback_denom h₁ h₂
  have heq := negFeedback_eq_div hden_stab.ne_zero
  refine ⟨hstab, fun s hs ↦ ?_⟩
  have hcl_ne : Polynomial.aeval s (G₁.denom * G₂.denom + G₁.num * G₂.num) ≠ 0 := by
    intro h0
    linarith [hden_stab.re_neg_of_aeval_eq_zero h0]
  rw [heq, eval_complex_div_algebraMap hcl_ne]
  have hd₁ : Polynomial.aeval s G₁.denom ≠ 0 := h₁.1.aeval_denom_ne_zero hs
  have hd₂ : Polynomial.aeval s G₂.denom ≠ 0 := h₂_stab.aeval_denom_ne_zero hs
  have hre₂ : 0 ≤ (RatFunc.eval (algebraMap ℝ ℂ) s G₂).re :=
    h₂.re_nonneg_of_re_nonneg hs hd₂
  have hre₁ : 0 < (RatFunc.eval (algebraMap ℝ ℂ) s G₁).re := h₁.2 s hs
  have hn₁ : Polynomial.aeval s G₁.num ≠ 0 := by
    intro hn0
    have : RatFunc.eval (algebraMap ℝ ℂ) s G₁ = 0 := by
      rw [eval_complex_eq_aeval, hn0, zero_div]
    simp [this] at hre₁
  have hsum_re : 0 < ((RatFunc.eval (algebraMap ℝ ℂ) s G₁)⁻¹ +
      RatFunc.eval (algebraMap ℝ ℂ) s G₂).re := by
    rw [Complex.add_re]
    linarith [re_inv_pos_of_re_pos hre₁]
  have hrec : Polynomial.aeval s (G₁.num * G₂.denom) /
      Polynomial.aeval s (G₁.denom * G₂.denom + G₁.num * G₂.num) =
      ((RatFunc.eval (algebraMap ℝ ℂ) s G₁)⁻¹ + RatFunc.eval (algebraMap ℝ ℂ) s G₂)⁻¹ := by
    rw [eval_complex_eq_aeval, eval_complex_eq_aeval, inv_div]
    simp only [map_add, map_mul]
    field_simp [hd₁, hd₂, hn₁, hcl_ne]
  rw [hrec]
  exact re_inv_pos_of_re_pos hsum_re

/-! ### 4. First-order, bandpass, and Chen--Smith biquadratic positive-real tests -/

/-- A first-order polynomial `a X + b` with `a ≥ 0` and `b > 0` is Hurwitz stable. -/
theorem isHurwitzStable_linear_nonneg_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    PaperLib.Polynomial.IsHurwitzStable
      (Polynomial.C a * Polynomial.X + Polynomial.C b : ℝ[X]) := by
  refine ⟨fun h0 ↦ ?_, fun z hz ↦ ?_⟩
  · have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0
    simp at this
    linarith
  · simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hz
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at hre
    by_contra hge
    have : 0 ≤ a * z.re := mul_nonneg ha (not_lt.mp hge)
    linarith

/-- A quadratic polynomial `a X^2 + b X + c` with `a ≥ 0`, `b > 0`, and `c > 0` is Hurwitz
stable. -/
theorem isHurwitzStable_quadratic_nonneg_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    PaperLib.Polynomial.IsHurwitzStable
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
        Polynomial.C c : ℝ[X]) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa using isHurwitzStable_linear_nonneg_pos hb.le hc
  · refine ⟨fun h0 ↦ ?_, fun z hz ↦ ?_⟩
    · have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0
      simp at this
      linarith
    · simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap] at hz
      have hmon : z ^ 2 + ((b / a : ℝ) : ℂ) * z + ((c / a : ℝ) : ℂ) = 0 := by
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
        apply mul_left_cancel₀ haC
        push_cast
        have hcalc : (a : ℂ) * (z ^ 2 + (b : ℂ) / (a : ℂ) * z + (c : ℂ) / (a : ℂ)) =
            (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) := by
          field_simp [haC]
        rw [hcalc, mul_zero, hz]
      exact (ODE.forall_re_neg_of_quadratic_iff (b / a) (c / a)).mpr
        ⟨div_pos hb ha_pos, div_pos hc ha_pos⟩ z hmon

/-- A first-order transfer function `c / (a s + b)` with `a ≥ 0`, `b > 0`, and `c > 0` is strictly
positive real on the closed right half-plane. -/
theorem isStrictlyPositiveReal_firstOrder {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    (RatFunc.C c / (RatFunc.C a * RatFunc.X + RatFunc.C b)).IsStrictlyPositiveReal := by
  have heq : RatFunc.C c / (RatFunc.C a * RatFunc.X + RatFunc.C b) =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C c) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simp [map_add, map_mul]
  have hden := isHurwitzStable_linear_nonneg_pos ha hb
  rw [heq]
  refine ⟨isHurwitzStable_div_of_isHurwitzStable hden, fun s hs ↦ ?_⟩
  have hden_ne : Polynomial.aeval s (Polynomial.C a * Polynomial.X + Polynomial.C b) ≠ 0 := by
    intro h0
    linarith [hden.re_neg_of_aeval_eq_zero h0]
  rw [eval_complex_div_algebraMap hden_ne]
  have hre_den : 0 < (Polynomial.aeval s (Polynomial.C a * Polynomial.X + Polynomial.C b)).re := by
    simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hdiv : Polynomial.aeval s (Polynomial.C c) /
      Polynomial.aeval s (Polynomial.C a * Polynomial.X + Polynomial.C b) =
      (c : ℂ) * (Polynomial.aeval s (Polynomial.C a * Polynomial.X + Polynomial.C b))⁻¹ := by
    simp [div_eq_mul_inv]
  rw [hdiv]
  have hinv := re_inv_pos_of_re_pos hre_den
  simpa using mul_pos hc hinv

/-- A first-order transfer function `c / (a s + b)` with `a ≥ 0` and `b > 0` is BIBO stable. -/
theorem isBIBOStable_firstOrder {a b : ℝ} (c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    (RatFunc.C c / (RatFunc.C a * RatFunc.X + RatFunc.C b)).IsBIBOStable := by
  have heq : RatFunc.C c / (RatFunc.C a * RatFunc.X + RatFunc.C b) =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C c) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simp [map_add, map_mul]
  have hden := isHurwitzStable_linear_nonneg_pos ha hb
  rw [heq]
  refine isBIBOStable_div_of_isHurwitzStable hden ?_
  exact le_trans Polynomial.degree_C_le (Polynomial.zero_le_degree_iff.mpr hden.ne_zero)

/-- A second-order bandpass transfer function `s / (a s^2 + b s + c)` with `a ≥ 0`, `b > 0`, and
`c > 0` is positive real (special case of Chen--Smith (2009), Cor. 11). -/
theorem isPositiveReal_bandpass {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    (RatFunc.X /
      (RatFunc.C a * RatFunc.X ^ 2 + RatFunc.C b * RatFunc.X + RatFunc.C c)).IsPositiveReal := by
  set p : ℝ[X] := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp : PaperLib.Polynomial.IsHurwitzStable p :=
    isHurwitzStable_quadratic_nonneg_pos ha hb hc
  have heq : RatFunc.X / (RatFunc.C a * RatFunc.X ^ 2 + RatFunc.C b * RatFunc.X + RatFunc.C c) =
      algebraMap ℝ[X] (RatFunc ℝ) Polynomial.X / algebraMap ℝ[X] (RatFunc ℝ) p := by
    simp [p, map_add, map_mul, map_pow]
  have hstab := isHurwitzStable_div_of_isHurwitzStable (g := Polynomial.X) hp
  rw [heq]
  intro s hs
  refine ⟨hstab.aeval_denom_ne_zero hs.le, ?_⟩
  have hp_ne : Polynomial.aeval s p ≠ 0 := by
    intro h0
    linarith [hp.re_neg_of_aeval_eq_zero h0]
  rw [eval_complex_div_algebraMap hp_ne]
  have hs0 : s ≠ 0 := by
    intro h0
    simp [h0] at hs
  have hval : Polynomial.aeval s (Polynomial.X : ℝ[X]) / Polynomial.aeval s p =
      ((a : ℂ) * s + (b : ℂ) + (c : ℂ) * s⁻¹)⁻¹ := by
    simp only [p, map_add, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
    field_simp [hs0]
  rw [hval]
  have hre_den : 0 < ((a : ℂ) * s + (b : ℂ) + (c : ℂ) * s⁻¹).re := by
    have hinv := re_inv_pos_of_re_pos hs
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    nlinarith
  exact (re_inv_pos_of_re_pos hre_den).le

/-- A second-order bandpass transfer function `s / (a s^2 + b s + c)` with `a ≥ 0`, `b > 0`, and
`c > 0` is BIBO stable. -/
theorem isBIBOStable_bandpass {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    (RatFunc.X /
      (RatFunc.C a * RatFunc.X ^ 2 + RatFunc.C b * RatFunc.X + RatFunc.C c)).IsBIBOStable := by
  set p : ℝ[X] := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp : PaperLib.Polynomial.IsHurwitzStable p :=
    isHurwitzStable_quadratic_nonneg_pos ha hb hc
  have heq : RatFunc.X / (RatFunc.C a * RatFunc.X ^ 2 + RatFunc.C b * RatFunc.X + RatFunc.C c) =
      algebraMap ℝ[X] (RatFunc ℝ) Polynomial.X / algebraMap ℝ[X] (RatFunc ℝ) p := by
    simp [p, map_add, map_mul, map_pow]
  rw [heq]
  refine isBIBOStable_div_of_isHurwitzStable hp ?_
  rw [Polynomial.degree_X]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hlin : p = Polynomial.C b * Polynomial.X + Polynomial.C c := by simp [p]
    rw [hlin, Polynomial.degree_linear hb.ne']
  · have hdeg2 : p.degree = 2 := by
      have h1 : (Polynomial.C a * Polynomial.X ^ 2).degree = 2 := by
        rw [Polynomial.degree_C_mul_X_pow 2 ha_pos.ne']
        rfl
      have h2 : (Polynomial.C b * Polynomial.X + Polynomial.C c).degree < 2 := by
        rw [Polynomial.degree_linear hb.ne']
        decide
      have hassoc : p = Polynomial.C a * Polynomial.X ^ 2 +
          (Polynomial.C b * Polynomial.X + Polynomial.C c) := by
        simp [p, add_assoc]
      rw [hassoc, Polynomial.degree_add_eq_left_of_degree_lt (h1.symm ▸ h2), h1]
    rw [hdeg2]
    decide

/-- **Chen--Smith biquadratic positive-real criterion** (Chen & Smith, *IEEE Trans. Autom. Control*
54(2), 2009, Cor. 11): a biquadratic transfer function
`(a₂ s^2 + a₁ s + a₀) / (b₂ s^2 + b₁ s + b₀)` with `a₂, a₁, a₀, b₂ ≥ 0`, `b₁ > 0`, `b₀ > 0`, and
`(√(a₂ b₀) - √(a₀ b₂))^2 ≤ a₁ b₁` is positive real. -/
theorem isPositiveReal_biquadratic {a₂ a₁ a₀ b₂ b₁ b₀ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀)
    (hb₂ : 0 ≤ b₂) (hb₁ : 0 < b₁) (hb₀ : 0 < b₀)
    (hcs : (Real.sqrt (a₂ * b₀) - Real.sqrt (a₀ * b₂)) ^ 2 ≤ a₁ * b₁) :
    ((RatFunc.C a₂ * RatFunc.X ^ 2 + RatFunc.C a₁ * RatFunc.X + RatFunc.C a₀) /
      (RatFunc.C b₂ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C b₀)).IsPositiveReal := by
  set numP : ℝ[X] := Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
    Polynomial.C a₀
  set denP : ℝ[X] := Polynomial.C b₂ * Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X +
    Polynomial.C b₀
  have hden : PaperLib.Polynomial.IsHurwitzStable denP :=
    isHurwitzStable_quadratic_nonneg_pos hb₂ hb₁ hb₀
  have heq : (RatFunc.C a₂ * RatFunc.X ^ 2 + RatFunc.C a₁ * RatFunc.X + RatFunc.C a₀) /
      (RatFunc.C b₂ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C b₀) =
      algebraMap ℝ[X] (RatFunc ℝ) numP / algebraMap ℝ[X] (RatFunc ℝ) denP := by
    simp [numP, denP, map_add, map_mul, map_pow]
  have hstab := isHurwitzStable_div_of_isHurwitzStable (g := numP) hden
  rw [heq]
  intro s hs
  refine ⟨hstab.aeval_denom_ne_zero hs.le, ?_⟩
  have hden_ne : Polynomial.aeval s denP ≠ 0 := by
    intro h0
    linarith [hden.re_neg_of_aeval_eq_zero h0]
  rw [eval_complex_div_algebraMap hden_ne, Complex.div_re]
  set x : ℝ := s.re
  set y : ℝ := s.im
  set N : ℂ := Polynomial.aeval s numP
  set D : ℂ := Polynomial.aeval s denP
  have hDsq : 0 < Complex.normSq D := Complex.normSq_pos.mpr hden_ne
  suffices hnum_nonneg : 0 ≤ N.re * D.re + N.im * D.im by
    have : N.re * D.re / Complex.normSq D + N.im * D.im / Complex.normSq D =
        (N.re * D.re + N.im * D.im) / Complex.normSq D := by ring
    rw [this]
    exact div_nonneg hnum_nonneg hDsq.le
  have hNre : N.re = a₂ * (x ^ 2 - y ^ 2) + a₁ * x + a₀ := by
    simp only [N, numP, x, y, map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, sq,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hNim : N.im = a₂ * (2 * x * y) + a₁ * y := by
    simp only [N, numP, x, y, map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, sq,
      Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    ring
  have hDre : D.re = b₂ * (x ^ 2 - y ^ 2) + b₁ * x + b₀ := by
    simp only [D, denP, x, y, map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, sq,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hDim : D.im = b₂ * (2 * x * y) + b₁ * y := by
    simp only [D, denP, x, y, map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, sq,
      Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    ring
  have hsq1 : Real.sqrt (a₂ * b₂) ^ 2 = a₂ * b₂ := Real.sq_sqrt (mul_nonneg ha₂ hb₂)
  have hsq2 : Real.sqrt (a₀ * b₀) ^ 2 = a₀ * b₀ := Real.sq_sqrt (mul_nonneg ha₀ hb₀.le)
  have hsq3 : Real.sqrt (a₂ * b₀) ^ 2 = a₂ * b₀ := Real.sq_sqrt (mul_nonneg ha₂ hb₀.le)
  have hsq4 : Real.sqrt (a₀ * b₂) ^ 2 = a₀ * b₂ := Real.sq_sqrt (mul_nonneg ha₀ hb₂)
  have hprod_eq : Real.sqrt (a₂ * b₂) * Real.sqrt (a₀ * b₀) =
      Real.sqrt (a₂ * b₀) * Real.sqrt (a₀ * b₂) := by
    rw [← Real.sqrt_mul (mul_nonneg ha₂ hb₂), ← Real.sqrt_mul (mul_nonneg ha₂ hb₀.le)]
    congr 1
    ring
  have hcs_expand : a₂ * b₀ + a₀ * b₂ - 2 * (Real.sqrt (a₂ * b₂) * Real.sqrt (a₀ * b₀)) ≤
      a₁ * b₁ := by
    rw [hprod_eq]
    nlinarith [hsq3, hsq4, hcs]
  have hquad_y : 0 ≤ a₂ * b₂ * y ^ 4 + (a₁ * b₁ - a₂ * b₀ - a₀ * b₂) * y ^ 2 + a₀ * b₀ := by
    have hid : a₂ * b₂ * y ^ 4 + (a₁ * b₁ - a₂ * b₀ - a₀ * b₂) * y ^ 2 + a₀ * b₀ =
        (Real.sqrt (a₂ * b₂) * y ^ 2 - Real.sqrt (a₀ * b₀)) ^ 2 +
          (a₁ * b₁ - (a₂ * b₀ + a₀ * b₂ - 2 * (Real.sqrt (a₂ * b₂) * Real.sqrt (a₀ * b₀)))) *
            y ^ 2 := by
      rw [sub_sq, mul_pow, hsq1, hsq2]
      ring
    rw [hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hcs_expand) (sq_nonneg y))
  have hx : 0 < x := hs
  have hrest : 0 ≤ a₂ * b₂ * (x ^ 4 + 2 * x ^ 2 * y ^ 2) +
      (a₂ * b₁ + a₁ * b₂) * x * (x ^ 2 + y ^ 2) +
      (a₂ * b₀ + a₀ * b₂ + a₁ * b₁) * x ^ 2 +
      (a₁ * b₀ + a₀ * b₁) * x := by
    positivity
  have hdecomp : N.re * D.re + N.im * D.im =
      (a₂ * b₂ * y ^ 4 + (a₁ * b₁ - a₂ * b₀ - a₀ * b₂) * y ^ 2 + a₀ * b₀) +
      (a₂ * b₂ * (x ^ 4 + 2 * x ^ 2 * y ^ 2) +
        (a₂ * b₁ + a₁ * b₂) * x * (x ^ 2 + y ^ 2) +
        (a₂ * b₀ + a₀ * b₂ + a₁ * b₁) * x ^ 2 +
        (a₁ * b₀ + a₀ * b₁) * x) := by
    rw [hNre, hNim, hDre, hDim]
    ring
  rw [hdecomp]
  exact add_nonneg hquad_y hrest

end PositiveReal

/-! ### 5. Rational $\mathcal{H}_\infty$-norm -/

section HInfty

/-- The $\mathcal{H}_\infty$-norm of a real rational transfer function `r : RatFunc ℝ`, defined
via `RobustControl.hInftyNorm` along the imaginary axis `ω ↦ r(I * ω)`. -/
noncomputable def hInftyNorm (r : RatFunc ℝ) : ℝ :=
  RobustControl.hInftyNorm (fun ω : ℝ ↦ RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r)

/-- Definitional equation for `RatFunc.hInftyNorm`. -/
theorem hInftyNorm_def (r : RatFunc ℝ) :
    r.hInftyNorm =
      RobustControl.hInftyNorm
        (fun ω : ℝ ↦ RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r) := by rfl

/-- The rational $\mathcal{H}_\infty$-norm is nonnegative. -/
theorem hInftyNorm_nonneg (r : RatFunc ℝ) : 0 ≤ r.hInftyNorm :=
  RobustControl.hInftyNorm_nonneg _

/-- Pointwise imaginary-axis gain is bounded above by `r.hInftyNorm` whenever the imaginary-axis
norm is bounded above. -/
theorem norm_eval_imag_le_hInftyNorm {r : RatFunc ℝ}
    (hbd : BddAbove (Set.range fun ω : ℝ ↦
      ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖)) (ω : ℝ) :
    ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖ ≤ r.hInftyNorm :=
  RobustControl.norm_le_hInftyNorm hbd ω

/-- Characterization of `r.hInftyNorm ≤ γ` for `γ ≥ 0`. -/
theorem hInftyNorm_le_iff {r : RatFunc ℝ}
    (hbd : BddAbove (Set.range fun ω : ℝ ↦
      ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    r.hInftyNorm ≤ γ ↔
      ∀ ω : ℝ, ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖ ≤ γ :=
  RobustControl.hInftyNorm_le_iff hbd hγ

/-- Negation preserves the rational $\mathcal{H}_\infty$-norm. -/
@[simp]
theorem hInftyNorm_neg (r : RatFunc ℝ) : (-r).hInftyNorm = r.hInftyNorm := by
  simp only [hInftyNorm_def, RobustControl.hInftyNorm_def, RatFunc.eval_neg, norm_neg]

/-- Every BIBO-stable rational transfer function has bounded imaginary-axis gain. -/
theorem IsBIBOStable.bddAbove_norm_imag {r : RatFunc ℝ} (hr : r.IsBIBOStable) :
    BddAbove (Set.range fun ω : ℝ ↦
      ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖) := by
  have hcont : Continuous (fun ω : ℝ ↦
      ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖) := by
    refine Continuous.norm ?_
    rw [continuous_iff_continuousAt]
    intro ω
    have hden : Polynomial.aeval (Complex.I * (ω : ℂ)) r.denom ≠ 0 :=
      hr.2.aeval_denom_ne_zero (by simp)
    have hmul_cont : ContinuousAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) ω :=
      continuousAt_const.mul Complex.continuous_ofReal.continuousAt
    exact ContinuousAt.comp (g := fun z : ℂ ↦ RatFunc.eval (algebraMap ℝ ℂ) z r)
      (f := fun t : ℝ ↦ Complex.I * (t : ℂ)) (continuousAt_eval_complex r hden) hmul_cont
  have hdeg : r.num.natDegree ≤ r.denom.natDegree :=
    (PaperLib.RatFunc.isProper_iff_natDegree_le r).mp hr.1
  have hmonic : r.denom.Monic := RatFunc.monic_denom r
  set d : ℕ := r.denom.natDegree
  set M_num : ℝ := ∑ k ∈ Finset.range (d + 1), |r.num.coeff k|
  set M_den : ℝ := ∑ k ∈ Finset.range d, |r.denom.coeff k|
  set R : ℝ := max 1 (2 * M_den)
  have hR1 : 1 ≤ R := le_max_left _ _
  have htail : ∀ ω : ℝ, R ≤ |ω| →
      ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖ ≤ 2 * M_num := by
    intro ω hω
    have hω1 : 1 ≤ |ω| := le_trans hR1 hω
    have hω0 : 0 < |ω| := lt_of_lt_of_le zero_lt_one hω1
    set z : ℂ := Complex.I * (ω : ℂ)
    have hz_norm : ‖z‖ = |ω| := by simp [z]
    have hnum_le : ‖Polynomial.aeval z r.num‖ ≤ M_num * |ω| ^ d := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℝ ℂ)
        (Nat.lt_succ_of_le hdeg)]
      calc ‖∑ k ∈ Finset.range (d + 1), (r.num.coeff k : ℂ) * z ^ k‖
          ≤ ∑ k ∈ Finset.range (d + 1), ‖(r.num.coeff k : ℂ) * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (d + 1), |r.num.coeff k| * |ω| ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [hz_norm]
        _ ≤ ∑ k ∈ Finset.range (d + 1), |r.num.coeff k| * |ω| ^ d := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hω1 hkd) (abs_nonneg _)
        _ = M_num * |ω| ^ d := by rw [← Finset.sum_mul]
    have hden_ge : (1 / 2 : ℝ) * |ω| ^ d ≤ ‖Polynomial.aeval z r.denom‖ := by
      have hsplit : Polynomial.aeval z r.denom =
          z ^ d + ∑ k ∈ Finset.range d, (r.denom.coeff k : ℂ) * z ^ k := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
          add_comm]
        congr 1
        simp [d, hmonic.coeff_natDegree]
      rw [hsplit]
      have hlow_le : ‖∑ k ∈ Finset.range d, (r.denom.coeff k : ℂ) * z ^ k‖ ≤
          (1 / 2 : ℝ) * |ω| ^ d := by
        rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
        · simp [hd0]
        · have hle_sum : ‖∑ k ∈ Finset.range d, (r.denom.coeff k : ℂ) * z ^ k‖ ≤
              M_den * |ω| ^ (d - 1) := by
            calc ‖∑ k ∈ Finset.range d, (r.denom.coeff k : ℂ) * z ^ k‖
                ≤ ∑ k ∈ Finset.range d, ‖(r.denom.coeff k : ℂ) * z ^ k‖ := norm_sum_le _ _
              _ = ∑ k ∈ Finset.range d, |r.denom.coeff k| * |ω| ^ k := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp [hz_norm]
              _ ≤ ∑ k ∈ Finset.range d, |r.denom.coeff k| * |ω| ^ (d - 1) := by
                  refine Finset.sum_le_sum fun k hk ↦ ?_
                  have hkd : k ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hω1 hkd) (abs_nonneg _)
              _ = M_den * |ω| ^ (d - 1) := by rw [← Finset.sum_mul]
          have hM_le : M_den ≤ (1 / 2 : ℝ) * |ω| := by
            have := le_trans (le_max_right 1 (2 * M_den)) hω
            linarith
          have hpow : |ω| ^ d = |ω| * |ω| ^ (d - 1) := by
            have hsucc : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
            conv_lhs => rw [hsucc]
            rw [pow_succ']
          calc ‖∑ k ∈ Finset.range d, (r.denom.coeff k : ℂ) * z ^ k‖
              ≤ M_den * |ω| ^ (d - 1) := hle_sum
            _ ≤ ((1 / 2 : ℝ) * |ω|) * |ω| ^ (d - 1) :=
                mul_le_mul_of_nonneg_right hM_le (by positivity)
            _ = (1 / 2 : ℝ) * |ω| ^ d := by rw [hpow]; ring
      have htri := norm_sub_norm_le (z ^ d)
        (-(∑ k ∈ Finset.range d, (r.denom.coeff k : ℂ) * z ^ k))
      rw [sub_neg_eq_add, norm_neg, norm_pow, hz_norm] at htri
      linarith
    rw [eval_complex_eq_aeval, norm_div]
    have hpow_pos : (0 : ℝ) < |ω| ^ d := pow_pos hω0 d
    have hden_pos : 0 < ‖Polynomial.aeval z r.denom‖ := by linarith
    rw [div_le_iff₀ hden_pos]
    calc ‖Polynomial.aeval z r.num‖ ≤ M_num * |ω| ^ d := hnum_le
      _ = (2 * M_num) * ((1 / 2 : ℝ) * |ω| ^ d) := by ring
      _ ≤ (2 * M_num) * ‖Polynomial.aeval z r.denom‖ := by
          refine mul_le_mul_of_nonneg_left hden_ge ?_
          have : 0 ≤ M_num := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith
  have hcomp_bdd : BddAbove ((fun ω : ℝ ↦
      ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖) '' Set.Icc (-R) R) :=
    (isCompact_Icc.image hcont).bddAbove
  obtain ⟨B, hB⟩ := hcomp_bdd
  refine ⟨max B (2 * M_num), ?_⟩
  rintro _ ⟨ω, rfl⟩
  by_cases hω : |ω| ≤ R
  · refine le_trans (hB ⟨ω, ?_, rfl⟩) (le_max_left _ _)
    exact abs_le.mp hω
  · exact le_trans (htail ω (le_of_not_ge hω)) (le_max_right _ _)

/-- Submultiplicativity of the rational $\mathcal{H}_\infty$-norm on BIBO-stable transfer
functions. -/
theorem hInftyNorm_mul_le {r₁ r₂ : RatFunc ℝ} (h₁ : r₁.IsBIBOStable) (h₂ : r₂.IsBIBOStable) :
    (r₁ * r₂).hInftyNorm ≤ r₁.hInftyNorm * r₂.hInftyNorm := by
  have hbd₁ := h₁.bddAbove_norm_imag
  have hbd₂ := h₂.bddAbove_norm_imag
  have hbd₁₂ := (h₁.mul h₂).bddAbove_norm_imag
  rw [hInftyNorm_le_iff hbd₁₂ (mul_nonneg (hInftyNorm_nonneg r₁) (hInftyNorm_nonneg r₂))]
  intro ω
  have hd₁ : Polynomial.aeval (Complex.I * (ω : ℂ)) r₁.denom ≠ 0 :=
    h₁.2.aeval_denom_ne_zero (by simp)
  have hd₂ : Polynomial.aeval (Complex.I * (ω : ℂ)) r₂.denom ≠ 0 :=
    h₂.2.aeval_denom_ne_zero (by simp)
  rw [RatFunc.eval_mul (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) hd₁ hd₂, norm_mul]
  exact mul_le_mul (norm_eval_imag_le_hInftyNorm hbd₁ ω)
    (norm_eval_imag_le_hInftyNorm hbd₂ ω) (norm_nonneg _) (hInftyNorm_nonneg r₁)

/-- If the imaginary-axis gain `ω ↦ ‖r(I * ω)‖` of a real rational transfer function is monotone
on `[0, ∞)` and tends to `L` as `ω → ∞`, then `r.hInftyNorm = L`. -/
theorem hInftyNorm_eq_of_tendsto_atTop_of_monotoneOn {r : RatFunc ℝ} {L : ℝ}
    (hmono : MonotoneOn (fun ω : ℝ ↦ ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖)
      (Set.Ici 0))
    (htend : Tendsto (fun ω : ℝ ↦ ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖)
      atTop (𝓝 L)) :
    r.hInftyNorm = L := by
  set f : ℝ → ℝ := fun ω ↦ ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖
  have hle_L : ∀ ω : ℝ, f ω ≤ L := by
    intro ω
    have habs : f ω = f |ω| := by
      rcases le_total 0 ω with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]
        simpa [f] using (norm_eval_imag_neg r ω).symm
    rw [habs]
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨|ω|, fun x hx ↦
      hmono (abs_nonneg ω) (le_trans (abs_nonneg ω) hx) hx⟩)
  have hL_nonneg : 0 ≤ L := le_trans (norm_nonneg _) (hle_L 0)
  have hbd : BddAbove (Set.range f) := ⟨L, by rintro _ ⟨ω, rfl⟩; exact hle_L ω⟩
  apply le_antisymm
  · exact (hInftyNorm_le_iff hbd hL_nonneg).mpr hle_L
  · refine le_of_tendsto htend (Eventually.of_forall fun ω ↦ ?_)
    exact norm_eval_imag_le_hInftyNorm hbd ω

/-- Exact $\mathcal{H}_\infty$-norm of a reciprocal quadratic `1 / (a s^2 + c s + d)` with
`a > 0`, `c > 0`, and `d > 0`: equals `1 / d` in the overdamped/moderately damped regime
`2 a d ≤ c^2`, and `2 a / (c √(4 a d - c^2))` in the underdamped resonant regime `c^2 < 2 a d`. -/
theorem hInftyNorm_inv_quadratic {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    (1 / (RatFunc.C a * RatFunc.X ^ 2 + RatFunc.C c * RatFunc.X + RatFunc.C d)).hInftyNorm =
      if 2 * a * d ≤ c ^ 2 then 1 / d else 2 * a / (c * Real.sqrt (4 * a * d - c ^ 2)) := by
  set p : ℝ[X] := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d
  set r : RatFunc ℝ :=
    1 / (RatFunc.C a * RatFunc.X ^ 2 + RatFunc.C c * RatFunc.X + RatFunc.C d)
  have hp : PaperLib.Polynomial.IsHurwitzStable p :=
    isHurwitzStable_quadratic_nonneg_pos ha.le hc hd
  have hr_eq : r = algebraMap ℝ[X] (RatFunc ℝ) 1 / algebraMap ℝ[X] (RatFunc ℝ) p := by
    simp [r, p, map_add, map_mul, map_pow]
  have hbibo : r.IsBIBOStable := by
    rw [hr_eq]
    refine isBIBOStable_div_of_isHurwitzStable hp ?_
    rw [Polynomial.degree_one]
    exact Polynomial.zero_le_degree_iff.mpr hp.ne_zero
  have hbd := hbibo.bddAbove_norm_imag
  have hnorm_sq : ∀ ω : ℝ,
      ‖Polynomial.aeval (Complex.I * (ω : ℂ)) p‖ ^ 2 =
        (d - a * ω ^ 2) ^ 2 + (c * ω) ^ 2 := by
    intro ω
    have hre : (Polynomial.aeval (Complex.I * (ω : ℂ)) p).re = d - a * ω ^ 2 := by
      simp only [p, map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, sq,
        Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (Polynomial.aeval (Complex.I * (ω : ℂ)) p).im = c * ω := by
      simp only [p, map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, sq,
        Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hval : ∀ ω : ℝ,
      ‖RatFunc.eval (algebraMap ℝ ℂ) (Complex.I * (ω : ℂ)) r‖ =
        1 / ‖Polynomial.aeval (Complex.I * (ω : ℂ)) p‖ := by
    intro ω
    have hp_ne : Polynomial.aeval (Complex.I * (ω : ℂ)) p ≠ 0 := by
      intro h0
      have hneg := hp.re_neg_of_aeval_eq_zero h0
      simp at hneg
    rw [hr_eq, eval_complex_div_algebraMap hp_ne, map_one, norm_div, norm_one]
  split_ifs with hregime
  · apply le_antisymm
    · rw [hInftyNorm_le_iff hbd (by positivity)]
      intro ω
      rw [hval ω]
      have hge_d : d ≤ ‖Polynomial.aeval (Complex.I * (ω : ℂ)) p‖ := by
        have hsq : d ^ 2 ≤ ‖Polynomial.aeval (Complex.I * (ω : ℂ)) p‖ ^ 2 := by
          rw [hnorm_sq ω]
          have : (d - a * ω ^ 2) ^ 2 + (c * ω) ^ 2 =
              d ^ 2 + (c ^ 2 - 2 * a * d) * ω ^ 2 + a ^ 2 * ω ^ 4 := by ring
          rw [this]
          nlinarith [sq_nonneg ω, sq_nonneg (a * ω ^ 2)]
        nlinarith [norm_nonneg (Polynomial.aeval (Complex.I * (ω : ℂ)) p)]
      exact one_div_le_one_div_of_le hd hge_d
    · have h0 := norm_eval_imag_le_hInftyNorm hbd 0
      rw [hval 0] at h0
      have hnorm0 : ‖Polynomial.aeval (Complex.I * ((0 : ℝ) : ℂ)) p‖ = d := by
        have hsq := hnorm_sq 0
        have hn := norm_nonneg (Polynomial.aeval (Complex.I * ((0 : ℝ) : ℂ)) p)
        nlinarith
      rwa [hnorm0] at h0
  · push Not at hregime
    have hdisc : 0 < 4 * a * d - c ^ 2 := by nlinarith
    set M : ℝ := c * Real.sqrt (4 * a * d - c ^ 2) / (2 * a)
    have hM_pos : 0 < M := by positivity
    have hM_sq : M ^ 2 = c ^ 2 * (4 * a * d - c ^ 2) / (4 * a ^ 2) := by
      simp only [M]
      rw [div_pow, mul_pow, Real.sq_sqrt hdisc.le]
      ring
    have htarget : 1 / M = 2 * a / (c * Real.sqrt (4 * a * d - c ^ 2)) := by
      simp only [M, one_div_div]
    rw [← htarget]
    apply le_antisymm
    · rw [hInftyNorm_le_iff hbd (by positivity)]
      intro ω
      rw [hval ω]
      have hge_M : M ≤ ‖Polynomial.aeval (Complex.I * (ω : ℂ)) p‖ := by
        have hsq : M ^ 2 ≤ ‖Polynomial.aeval (Complex.I * (ω : ℂ)) p‖ ^ 2 := by
          rw [hnorm_sq ω, hM_sq]
          have hcomp : (d - a * ω ^ 2) ^ 2 + (c * ω) ^ 2 -
              c ^ 2 * (4 * a * d - c ^ 2) / (4 * a ^ 2) =
              (a * ω ^ 2 - (2 * a * d - c ^ 2) / (2 * a)) ^ 2 := by
            field_simp [ha.ne']
            ring
          linarith [sq_nonneg (a * ω ^ 2 - (2 * a * d - c ^ 2) / (2 * a))]
        nlinarith [norm_nonneg (Polynomial.aeval (Complex.I * (ω : ℂ)) p)]
      exact one_div_le_one_div_of_le hM_pos hge_M
    · set ω₀ : ℝ := Real.sqrt ((2 * a * d - c ^ 2) / (2 * a ^ 2))
      have hω₀_sq : ω₀ ^ 2 = (2 * a * d - c ^ 2) / (2 * a ^ 2) :=
        Real.sq_sqrt (by positivity)
      have hatt := norm_eval_imag_le_hInftyNorm hbd ω₀
      rw [hval ω₀] at hatt
      have hnorm_eq : ‖Polynomial.aeval (Complex.I * (ω₀ : ℂ)) p‖ = M := by
        have hsq : ‖Polynomial.aeval (Complex.I * (ω₀ : ℂ)) p‖ ^ 2 = M ^ 2 := by
          rw [hnorm_sq ω₀, mul_pow, hω₀_sq, hM_sq]
          field_simp [ha.ne']
          ring
        nlinarith [norm_nonneg (Polynomial.aeval (Complex.I * (ω₀ : ℂ)) p)]
      rwa [hnorm_eq] at hatt

end HInfty

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative sharpness witnesses for `IsStrictlyPositiveReal`, `IsPositiveReal`,
`IsBIBOStable`, and `IsMinimumPhase`:
1. `1 / (s + 1)` is strictly positive real, BIBO stable, and minimum phase.
2. `-1 / (s + 1)` is not positive real.
3. `(s - 1) / (s + 1)` is BIBO stable, but neither minimum phase nor positive real.
4. `(s^2 + 4) / (s^2 + s + 1)` violates the Chen--Smith biquadratic inequality and is not positive
   real (its real part is negative at `s = 1/10 + i √2`). -/
theorem positiveReal_witnesses :
    let G₁ : RatFunc ℝ := 1 / (RatFunc.X + 1)
    let G₂ : RatFunc ℝ := (RatFunc.X - 1) / (RatFunc.X + 1)
    let G₃ : RatFunc ℝ := (RatFunc.X ^ 2 + RatFunc.C 4) / (RatFunc.X ^ 2 + RatFunc.X + 1)
    G₁.IsStrictlyPositiveReal ∧ G₁.IsBIBOStable ∧ G₁.IsMinimumPhase ∧
      ¬ (-G₁).IsPositiveReal ∧
      G₂.IsBIBOStable ∧ ¬ G₂.IsMinimumPhase ∧ ¬ G₂.IsPositiveReal ∧
      ¬ G₃.IsPositiveReal := by
  intro G₁ G₂ G₃
  have hG₁_form : G₁ = RatFunc.C 1 / (RatFunc.C 1 * RatFunc.X + RatFunc.C 1) := by
    simp [G₁]
  have hG₁_spr : G₁.IsStrictlyPositiveReal := by
    rw [hG₁_form]
    exact isStrictlyPositiveReal_firstOrder zero_le_one zero_lt_one zero_lt_one
  have hG₁_bibo : G₁.IsBIBOStable := by
    rw [hG₁_form]
    exact isBIBOStable_firstOrder 1 zero_le_one zero_lt_one
  have hG₁_mp : G₁.IsMinimumPhase := by
    have hX1 : PaperLib.Polynomial.IsHurwitzStable (Polynomial.X + 1 : ℝ[X]) :=
      PaperLib.Polynomial.isHurwitzStable_X_add_one
    have hG₁_eq : G₁ = algebraMap ℝ[X] (RatFunc ℝ) 1 /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + 1) := by
      simp [G₁, map_add]
    have hnum_dvd : G₁.num ∣ 1 := by
      rw [hG₁_eq]
      exact RatFunc.num_div_dvd 1 hX1.ne_zero
    have hG₁_ne : G₁ ≠ 0 := by
      intro h0
      have := hG₁_spr.2 0 (by simp)
      simp [h0] at this
    refine ⟨hG₁_ne, ⟨RatFunc.num_ne_zero hG₁_ne, fun z hz ↦ ?_⟩,
      fun z hz ↦ (hG₁_spr.1.re_neg_of_aeval_eq_zero hz).le⟩
    rcases hnum_dvd with ⟨k, hk⟩
    have h1 := congrArg (Polynomial.aeval z) hk
    simp [hz] at h1
  have hnegG₁_not_pr : ¬ (-G₁).IsPositiveReal := by
    intro hpr
    have h1 := (hpr 1 (by simp)).2
    have h2 := hG₁_spr.2 1 (by simp)
    rw [RatFunc.eval_neg, Complex.neg_re] at h1
    linarith
  have hX1 : PaperLib.Polynomial.IsHurwitzStable (Polynomial.X + 1 : ℝ[X]) :=
    PaperLib.Polynomial.isHurwitzStable_X_add_one
  have hG₂_eq : G₂ = algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - 1) /
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + 1) := by
    simp [G₂, map_add, map_sub]
  have hG₂_bibo : G₂.IsBIBOStable := by
    rw [hG₂_eq]
    refine isBIBOStable_div_of_isHurwitzStable hX1 ?_
    rw [show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
      show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
      Polynomial.degree_X_sub_C, Polynomial.degree_X_add_C]
  have hG₂_not_mp : ¬ G₂.IsMinimumPhase := by
    intro hmp
    have hmul : G₂.num * (Polynomial.X + 1) = (Polynomial.X - 1) * G₂.denom :=
      (RatFunc.num_mul_eq_mul_denom_iff hX1.ne_zero).mpr hG₂_eq
    have hev := congrArg (Polynomial.aeval (1 : ℂ)) hmul
    simp only [map_mul, map_add, map_sub, aeval_X, map_one, sub_self, zero_mul] at hev
    have h2ne : (1 : ℂ) + 1 ≠ 0 := by norm_num
    have hnum1 : Polynomial.aeval (1 : ℂ) G₂.num = 0 := (mul_eq_zero.mp hev).resolve_right h2ne
    have hlt := hmp.2.1.re_neg_of_aeval_eq_zero hnum1
    simp at hlt
    linarith
  have hG₂_not_pr : ¬ G₂.IsPositiveReal := by
    intro hpr
    have h1 := (hpr (1 / 2 : ℂ) (by norm_num)).2
    have hden_ne : Polynomial.aeval (1 / 2 : ℂ) (Polynomial.X + 1 : ℝ[X]) ≠ 0 := by
      simp only [map_add, aeval_X, map_one]
      norm_num
    rw [hG₂_eq, eval_complex_div_algebraMap hden_ne] at h1
    simp only [map_sub, map_add, aeval_X, map_one] at h1
    norm_num at h1
  have hG₃_not_pr : ¬ G₃.IsPositiveReal := by
    intro hpr
    set s : ℂ := ⟨(1 / 10 : ℝ), Real.sqrt 2⟩
    have hs_re : 0 < s.re := by norm_num [s]
    have h1 := (hpr s hs_re).2
    have hG₃_eq : G₃ = algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 2 + Polynomial.C 4) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 2 + Polynomial.X + 1) := by
      simp [G₃, map_add, map_pow]
    have hden_stab :
        PaperLib.Polynomial.IsHurwitzStable (Polynomial.X ^ 2 + Polynomial.X + 1 : ℝ[X]) := by
      simpa using isHurwitzStable_quadratic_nonneg_pos (a := 1) (b := 1) (c := 1)
        zero_le_one zero_lt_one zero_lt_one
    have hden_ne : Polynomial.aeval s (Polynomial.X ^ 2 + Polynomial.X + 1 : ℝ[X]) ≠ 0 := by
      intro h0
      linarith [hden_stab.re_neg_of_aeval_eq_zero h0]
    rw [hG₃_eq, eval_complex_div_algebraMap hden_ne, Complex.div_re] at h1
    set N : ℂ := Polynomial.aeval s (Polynomial.X ^ 2 + Polynomial.C 4 : ℝ[X])
    set D : ℂ := Polynomial.aeval s (Polynomial.X ^ 2 + Polynomial.X + 1 : ℝ[X])
    have hDsq : 0 < Complex.normSq D := Complex.normSq_pos.mpr hden_ne
    have hN_eq : N = s * s + (4 : ℂ) := by
      simp [N, sq]
    have hD_eq : D = s * s + s + 1 := by
      simp [D, sq]
    have hNre : N.re = (1 / 10 : ℝ) ^ 2 - 2 + 4 := by
      rw [hN_eq]
      simp only [s, Complex.add_re, Complex.mul_re, Complex.re_ofNat]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hNim : N.im = (2 / 10 : ℝ) * Real.sqrt 2 := by
      rw [hN_eq]
      simp only [s, Complex.add_im, Complex.mul_im, Complex.im_ofNat]
      ring
    have hDre : D.re = (1 / 10 : ℝ) ^ 2 - 2 + (1 / 10 : ℝ) + 1 := by
      rw [hD_eq]
      simp only [s, Complex.add_re, Complex.mul_re, Complex.one_re]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hDim : D.im = (12 / 10 : ℝ) * Real.sqrt 2 := by
      rw [hD_eq]
      simp only [s, Complex.add_im, Complex.mul_im, Complex.one_im]
      ring
    have hprod_neg : N.re * D.re + N.im * D.im < 0 := by
      rw [hNre, hNim, hDre, hDim]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hdiv_eq : N.re * D.re / Complex.normSq D + N.im * D.im / Complex.normSq D =
        (N.re * D.re + N.im * D.im) / Complex.normSq D := by ring
    change 0 ≤ N.re * D.re / Complex.normSq D + N.im * D.im / Complex.normSq D at h1
    rw [hdiv_eq] at h1
    have := div_neg_of_neg_of_pos hprod_neg hDsq
    linarith
  exact ⟨hG₁_spr, hG₁_bibo, hG₁_mp, hnegG₁_not_pr, hG₂_bibo, hG₂_not_mp, hG₂_not_pr, hG₃_not_pr⟩

end Witnesses

end RatFunc
