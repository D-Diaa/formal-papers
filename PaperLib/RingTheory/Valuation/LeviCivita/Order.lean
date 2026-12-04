module

public import PaperLib.FieldTheory.RealClosure.PuiseuxHahnSeries
public import PaperLib.RingTheory.Valuation.LeviCivita.Basic

import PaperLib.RingTheory.NovikovSeries.Closure
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.RealClosure.QuadraticExtension

/-!
# Order, Real and Algebraic Closure, Rational Powers, and Modulus on Levi-Civita Fields

Building on `PaperLib.RingTheory.Valuation.LeviCivita.Basic`, this file equips the Levi-Civita ring
and field `LeviCivita R` with its non-Archimedean lexicographic linear order, proves the
Ostrowski--Laugwitz algebraic and real closure theorems for `LeviCivita K`, `LeviCivita ℝ`, and
`LeviCivita ℂ`, constructs unique nonnegative square roots, `n`-th roots, and rational powers on
`LeviCivita ℝ`, and develops real/imaginary projections, conjugation, and the `LeviCivita ℝ`-valued
complex modulus `absC` on `LeviCivita ℂ`.

## Main declarations

- `PaperLib.LeviCivita.instLinearOrder`, `PaperLib.LeviCivita.instIsStrictOrderedRing`,
  `PaperLib.LeviCivita.pos_iff_leadingCoeff_pos`,
  `PaperLib.LeviCivita.nonneg_iff_leadingCoeff_nonneg`,
  `PaperLib.LeviCivita.C_strictMono`, `PaperLib.LeviCivita.d_pos`,
  `PaperLib.LeviCivita.dPow_pos`, `PaperLib.LeviCivita.d_lt_C`,
  `PaperLib.LeviCivita.not_archimedean`, `PaperLib.LeviCivita.abs_lt_of_orderTop_gt`,
  `PaperLib.LeviCivita.ofPuiseux_strictMono`
- `PaperLib.LeviCivita.instCharZero`, `PaperLib.LeviCivita.instIsAlgClosed`,
  `PaperLib.LeviCivita.ofReal`, `PaperLib.LeviCivita.instAlgebraRealComplex`,
  `PaperLib.LeviCivita.re`, `PaperLib.LeviCivita.im`, `PaperLib.LeviCivita.complexEquiv`,
  `PaperLib.LeviCivita.conjAlgEquiv`, `PaperLib.LeviCivita.instIsRealClosedReal`,
  `PaperLib.LeviCivita.instIsAlgClosureRealComplex`
- `PaperLib.LeviCivita.sqrt`, `PaperLib.LeviCivita.nthRoot`, `PaperLib.LeviCivita.rpow`,
  `PaperLib.LeviCivita.absC`
-/

public section

noncomputable section

open Function

namespace PaperLib.LeviCivita

/-! ### 1. Lexicographic linear order and non-Archimedean structure -/

section LinearOrder
variable {R : Type*} [CommRing R] [LinearOrder R]

/-- The lexicographic linear order on `LeviCivita R`, transported along the injective Hahn series
embedding `a ↦ toLex (toHahnSeries a)`. -/
instance instLinearOrder : LinearOrder (LeviCivita R) :=
  LinearOrder.lift' (fun a : LeviCivita R ↦ toLex (toHahnSeries a))
    (toLex.injective.comp toHahnSeries_injective)

/-- Non-strict order comparison on `LeviCivita R` via `Lex (HahnSeries ℚ R)`. -/
theorem le_iff_toLex_le {a b : LeviCivita R} :
    a ≤ b ↔ toLex (toHahnSeries a) ≤ toLex (toHahnSeries b) :=
  Iff.rfl

/-- Strict order comparison on `LeviCivita R` via `Lex (HahnSeries ℚ R)`. -/
theorem lt_iff_toLex_lt {a b : LeviCivita R} :
    a < b ↔ toLex (toHahnSeries a) < toLex (toHahnSeries b) :=
  Iff.rfl

/-- A Levi-Civita series is strictly positive if and only if its leading coefficient is strictly
positive. -/
theorem pos_iff_leadingCoeff_pos {a : LeviCivita R} : 0 < a ↔ 0 < a.leadingCoeff := by
  rw [lt_iff_toLex_lt, map_zero, toLex_zero, ← HahnSeries.leadingCoeff_pos_iff, ofLex_toLex,
    leadingCoeff_def]

/-- A Levi-Civita series is nonnegative if and only if its leading coefficient is nonnegative. -/
theorem nonneg_iff_leadingCoeff_nonneg {a : LeviCivita R} : 0 ≤ a ↔ 0 ≤ a.leadingCoeff := by
  rw [le_iff_toLex_le, map_zero, toLex_zero, ← HahnSeries.leadingCoeff_nonneg_iff, ofLex_toLex,
    leadingCoeff_def]

end LinearOrder

private theorem leadingCoeff_eq_coeff_zero_of_isAtMostFinite {R : Type*} [CommRing R]
    {a : LeviCivita R} (ha : IsAtMostFinite a) (h0 : a.coeff 0 ≠ 0) :
    a.leadingCoeff = a.coeff 0 := by
  have hne : a ≠ 0 := fun h ↦ h0 (by simp [h])
  have hle : a.ord ≤ 0 := ord_le_of_coeff_ne_zero h0
  have hge : (0 : WithTop ℚ) ≤ (a.ord : WithTop ℚ) := by
    rw [← orderTop_of_ne_zero hne]
    exact isAtMostFinite_iff.mp ha
  have hord : a.ord = 0 := le_antisymm hle (WithTop.coe_le_coe.mp hge)
  rw [leadingCoeff_eq, hord]

/-- An at-most-finite series with strictly positive constant coefficient is strictly positive. -/
theorem pos_of_isAtMostFinite_of_coeff_zero_pos {R : Type*} [CommRing R] [LinearOrder R]
    {a : LeviCivita R} (ha : IsAtMostFinite a) (h0 : 0 < a.coeff 0) : 0 < a := by
  rw [pos_iff_leadingCoeff_pos, leadingCoeff_eq_coeff_zero_of_isAtMostFinite ha h0.ne']
  exact h0

section StrictOrderedRing
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `LeviCivita R` is a strictly ordered commutative ring under the lexicographic linear order. -/
instance instIsStrictOrderedRing : IsStrictOrderedRing (LeviCivita R) :=
  Function.Injective.isStrictOrderedRing (fun a : LeviCivita R ↦ toLex (toHahnSeries a))
    (by simp) (by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl)

/-- Strict inequality `a < b` holds on `LeviCivita R` if and only if `(b - a).leadingCoeff > 0`. -/
theorem lt_iff_sub_leadingCoeff_pos {a b : LeviCivita R} :
    a < b ↔ 0 < (b - a).leadingCoeff := by
  rw [← sub_pos, pos_iff_leadingCoeff_pos]

/-- The constant-series embedding `C : R →+* LeviCivita R` is strictly monotone. -/
theorem C_strictMono : StrictMono (C : R →+* LeviCivita R) := fun r s hrs ↦ by
  rw [lt_iff_sub_leadingCoeff_pos, ← map_sub, C_apply, leadingCoeff_single, sub_pos]
  exact hrs

@[simp, grind =]
theorem C_le_C {r s : R} : (C r : LeviCivita R) ≤ C s ↔ r ≤ s :=
  C_strictMono.le_iff_le

@[simp, grind =]
theorem C_lt_C {r s : R} : (C r : LeviCivita R) < C s ↔ r < s :=
  C_strictMono.lt_iff_lt

@[simp, grind =]
theorem C_pos_iff {r : R} : 0 < (C r : LeviCivita R) ↔ 0 < r := by
  rw [← map_zero C, C_lt_C]

/-- The fundamental infinitesimal `d` is strictly positive in `LeviCivita R`. -/
@[simp]
theorem d_pos : 0 < (d : LeviCivita R) := by
  rw [pos_iff_leadingCoeff_pos, d_def, leadingCoeff_single]
  exact zero_lt_one

/-- Every rational-exponent monomial `dPow q = d^q` is strictly positive in `LeviCivita R`. -/
@[simp]
theorem dPow_pos (q : ℚ) : 0 < (dPow q : LeviCivita R) := by
  rw [pos_iff_leadingCoeff_pos, dPow_def, leadingCoeff_single]
  exact zero_lt_one

/-- An at-most-finite series with strictly negative constant coefficient is strictly negative. -/
theorem neg_of_isAtMostFinite_of_coeff_zero_neg {a : LeviCivita R} (ha : IsAtMostFinite a)
    (h0 : a.coeff 0 < 0) : a < 0 := by
  have hneg : IsAtMostFinite (-a) := (atMostFiniteSubring R).neg_mem ha
  exact neg_pos.mp (pos_of_isAtMostFinite_of_coeff_zero_pos hneg (by simpa using h0))

/-- Any nonnegative at-most-finite series has nonnegative constant coefficient. -/
theorem coeff_zero_nonneg_of_nonneg {a : LeviCivita R} (ha : IsAtMostFinite a) (h : 0 ≤ a) :
    0 ≤ a.coeff 0 := by
  by_contra! hlt
  exact (neg_of_isAtMostFinite_of_coeff_zero_neg ha hlt).not_ge h

/-- The generator `d` is strictly smaller than every positive constant `C r` (`0 < r`). -/
theorem d_lt_C {r : R} (hr : 0 < r) : (d : LeviCivita R) < C r := by
  rw [← sub_pos]
  refine pos_of_isAtMostFinite_of_coeff_zero_pos ?_ ?_
  · exact (atMostFiniteSubring R).sub_mem (isAtMostFinite_C r) isInfinitelySmall_d.isAtMostFinite
  · simp [hr]

/-- Every natural multiple `n • d` is strictly bounded above by `1` in `LeviCivita R`. -/
theorem nsmul_d_lt_one (n : ℕ) : n • (d : LeviCivita R) < 1 := by
  rw [← sub_pos]
  refine pos_of_isAtMostFinite_of_coeff_zero_pos ?_ ?_
  · refine (atMostFiniteSubring R).sub_mem (atMostFiniteSubring R).one_mem ?_
    rw [mem_atMostFiniteSubring_iff, isAtMostFinite_iff_forall_neg]
    intro q hq
    rw [coeff_smul, coeff_d, ite_eq_right (by linarith), smul_zero]
  · rw [coeff_sub, coeff_one, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, coeff_smul, coeff_d,
      ite_eq_right zero_ne_one, smul_zero, sub_zero]
    exact zero_lt_one

/-- Over any nontrivial strictly ordered commutative ring `R`, `LeviCivita R` is non-Archimedean. -/
theorem not_archimedean : ¬ Archimedean (LeviCivita R) := fun harch ↦ by
  obtain ⟨n, hn⟩ := harch.arch 1 d_pos
  exact (nsmul_d_lt_one n).not_ge hn

@[simp, grind =]
theorem orderTop_abs (a : LeviCivita R) : |a|.orderTop = a.orderTop := by
  rcases le_total a 0 with h | h
  · rw [abs_of_nonpos h, orderTop_neg]
  · rw [abs_of_nonneg h]

@[simp, grind =]
theorem isAtMostFinite_abs_iff {a : LeviCivita R} : IsAtMostFinite |a| ↔ IsAtMostFinite a := by
  rw [isAtMostFinite_iff, isAtMostFinite_iff, orderTop_abs]

private theorem toLex_toHahnSeries_abs (a : LeviCivita R) :
    toLex (toHahnSeries |a|) = |toLex (toHahnSeries a)| := by
  rcases le_total a 0 with ha | ha
  · have ha' : toLex (toHahnSeries a) ≤ 0 := by simpa [le_iff_toLex_le] using ha
    rw [abs_of_nonpos ha, abs_of_nonpos ha', map_neg, toLex_neg]
  · have ha' : 0 ≤ toLex (toHahnSeries a) := by simpa [le_iff_toLex_le] using ha
    rw [abs_of_nonneg ha, abs_of_nonneg ha']

/-- If `b.orderTop < a.orderTop`, then `|a| < |b|` in the lexicographic order. -/
theorem abs_lt_abs_of_orderTop_lt {a b : LeviCivita R} (h : b.orderTop < a.orderTop) :
    |a| < |b| := by
  rw [lt_iff_toLex_lt, toLex_toHahnSeries_abs, toLex_toHahnSeries_abs]
  exact HahnSeries.abs_lt_abs_of_orderTop_ofLex h

/-- If `0 < ε` and `ε.orderTop < a.orderTop`, then `|a| < ε` in `LeviCivita R`. -/
theorem abs_lt_of_orderTop_gt {a ε : LeviCivita R} (hε : 0 < ε) (h : ε.orderTop < a.orderTop) :
    |a| < ε := by
  simpa only [abs_of_pos hε] using abs_lt_abs_of_orderTop_lt h

/-- If `|a| ≤ |b|` in `LeviCivita R`, then `b.orderTop ≤ a.orderTop`. -/
theorem orderTop_ge_of_abs_le {a b : LeviCivita R} (h : |a| ≤ |b|) : b.orderTop ≤ a.orderTop := by
  by_contra! hlt
  exact (abs_lt_abs_of_orderTop_lt hlt).not_ge h

/-- On at-most-finite series, taking `|·|` commutes with extracting the constant coefficient. -/
theorem coeff_zero_abs_of_isAtMostFinite {a : LeviCivita R} (ha : IsAtMostFinite a) :
    |a|.coeff 0 = |a.coeff 0| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (coeff_zero_nonneg_of_nonneg ha h)]
  · have hneg_fin : IsAtMostFinite (-a) := (atMostFiniteSubring R).neg_mem ha
    have hc : a.coeff 0 ≤ 0 := by
      simpa using coeff_zero_nonneg_of_nonneg hneg_fin (neg_nonneg.mpr h)
    rw [abs_of_nonpos h, coeff_neg, abs_of_nonpos hc]

end StrictOrderedRing

section PuiseuxOrder

/-- Over any linearly ordered field `K`, the canonical Puiseux embedding
`ofPuiseux K : TauCeti.puiseuxField K →ₐ[K] LeviCivita K` is strictly monotone. -/
theorem ofPuiseux_strictMono {K : Type*} [Field K] [LinearOrder K] :
    StrictMono (ofPuiseux K) := fun x y hxy ↦ by
  rwa [lt_iff_toLex_lt, toHahnSeries_ofPuiseux, toHahnSeries_ofPuiseux,
    ← TauCeti.puiseuxField.lt_iff_toLex_lt]

end PuiseuxOrder

/-! ### 2. Algebraic closure, complexification, and real closure -/

section AlgClosed

/-- `LeviCivita R` has characteristic zero whenever `R` has characteristic zero. -/
instance instCharZero {R : Type*} [Semiring R] [CharZero R] : CharZero (LeviCivita R) :=
  ⟨fun m n h ↦ by simpa using congrArg (fun a : LeviCivita R ↦ a.coeff 0) h⟩

/-- **Ostrowski--Laugwitz algebraic closure theorem**: over an algebraically closed field `K` of
characteristic zero, `LeviCivita K` is algebraically closed. -/
instance instIsAlgClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    IsAlgClosed (LeviCivita K) := by
  let _ : Field (TauCeti.NovikovSeries K ℚ (Rat.castHom ℝ)) :=
    TauCeti.NovikovSeries.fieldOfInjective Rat.cast_injective
  have : DivisibleBy ℚ ℕ :=
    { div q n := q / n
      div_zero _ := by simp
      div_cancel q hn := by rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)] }
  have : IsAlgClosed (TauCeti.NovikovSeries K ℚ (Rat.castHom ℝ)) :=
    (TauCeti.NovikovSeries.isAlgClosed_novikovSeries_iff (K := K) Rat.cast_injective).mpr
      ⟨inferInstance, ⟨inferInstance⟩⟩
  exact IsAlgClosed.of_ringEquiv _ (LeviCivita K) (equivNovikovSeries (R := K)).symm

end AlgClosed

section RealComplex

/-- Canonical coefficientwise ring embedding `LeviCivita ℝ →+* LeviCivita ℂ` induced by
`Complex.ofRealHom`. -/
abbrev ofReal : LeviCivita ℝ →+* LeviCivita ℂ := mapRingHom Complex.ofRealHom

/-- Canonical `LeviCivita ℝ`-algebra structure on `LeviCivita ℂ` via `ofReal`. -/
instance instAlgebraRealComplex : Algebra (LeviCivita ℝ) (LeviCivita ℂ) :=
  ofReal.toAlgebra

@[simp, grind =]
theorem algebraMap_real_complex_apply (a : LeviCivita ℝ) :
    algebraMap (LeviCivita ℝ) (LeviCivita ℂ) a = ofReal a :=
  rfl

/-- The embedding `ofReal : LeviCivita ℝ →+* LeviCivita ℂ` is injective. -/
theorem ofReal_injective : Injective ofReal :=
  mapRingHom_injective Complex.ofReal_injective

/-- Coefficientwise evaluation of `ofReal`. -/
@[grind =]
theorem coeff_ofReal (a : LeviCivita ℝ) (q : ℚ) : (ofReal a).coeff q = a.coeff q :=
  rfl

@[simp, grind =]
theorem orderTop_ofReal (a : LeviCivita ℝ) : (ofReal a).orderTop = a.orderTop :=
  orderTop_mapRingHom Complex.ofReal_injective a

@[simp, grind =]
theorem isAtMostFinite_ofReal_iff {a : LeviCivita ℝ} :
    IsAtMostFinite (ofReal a) ↔ IsAtMostFinite a := by
  rw [isAtMostFinite_iff, isAtMostFinite_iff, orderTop_ofReal]

/-- Coefficientwise real part of a complex Levi-Civita series `z : LeviCivita ℂ`. -/
def re (z : LeviCivita ℂ) : LeviCivita ℝ where
  coeff q := (z.coeff q).re
  isLeftFinite_support' := z.isLeftFinite_support.subset fun _ hq hz0 ↦ hq (by simp [hz0])

/-- Coefficientwise imaginary part of a complex Levi-Civita series `z : LeviCivita ℂ`. -/
def im (z : LeviCivita ℂ) : LeviCivita ℝ where
  coeff q := (z.coeff q).im
  isLeftFinite_support' := z.isLeftFinite_support.subset fun _ hq hz0 ↦ hq (by simp [hz0])

/-- Coefficientwise evaluation of the real part `re z`. -/
@[simp, grind =]
theorem coeff_re (z : LeviCivita ℂ) (q : ℚ) : (re z).coeff q = (z.coeff q).re := by rfl

/-- Coefficientwise evaluation of the imaginary part `im z`. -/
@[simp, grind =]
theorem coeff_im (z : LeviCivita ℂ) (q : ℚ) : (im z).coeff q = (z.coeff q).im := by rfl

/-- Definitional unfolding of `LeviCivita.re` on coefficients (alias of `coeff_re`). -/
theorem re_def (z : LeviCivita ℂ) (q : ℚ) : (re z).coeff q = (z.coeff q).re := coeff_re z q

/-- Definitional unfolding of `LeviCivita.im` on coefficients (alias of `coeff_im`). -/
theorem im_def (z : LeviCivita ℂ) (q : ℚ) : (im z).coeff q = (z.coeff q).im := coeff_im z q

@[simp, grind =]
theorem re_zero : re 0 = 0 := by ext; simp

@[simp, grind =]
theorem im_zero : im 0 = 0 := by ext; simp

@[simp, grind =]
theorem re_one : re 1 = 1 := by ext q; by_cases hq : q = 0 <;> simp [hq]

@[simp, grind =]
theorem im_one : im 1 = 0 := by ext q; by_cases hq : q = 0 <;> simp [hq]

@[simp, grind =]
theorem re_add (z w : LeviCivita ℂ) : re (z + w) = re z + re w := by ext; simp

@[simp, grind =]
theorem im_add (z w : LeviCivita ℂ) : im (z + w) = im z + im w := by ext; simp

@[simp, grind =]
theorem re_neg (z : LeviCivita ℂ) : re (-z) = -re z := by ext; simp

@[simp, grind =]
theorem im_neg (z : LeviCivita ℂ) : im (-z) = -im z := by ext; simp

@[simp, grind =]
theorem re_sub (z w : LeviCivita ℂ) : re (z - w) = re z - re w := by ext; simp

@[simp, grind =]
theorem im_sub (z w : LeviCivita ℂ) : im (z - w) = im z - im w := by ext; simp

@[simp, grind =]
theorem re_ofReal (a : LeviCivita ℝ) : re (ofReal a) = a := by ext; simp

@[simp, grind =]
theorem im_ofReal (a : LeviCivita ℝ) : im (ofReal a) = 0 := by ext; simp

@[simp, grind =]
theorem re_C (c : ℂ) : re (C c) = C c.re := by ext q; by_cases hq : q = 0 <;> simp [hq]

@[simp, grind =]
theorem im_C (c : ℂ) : im (C c) = C c.im := by ext q; by_cases hq : q = 0 <;> simp [hq]

@[simp, grind =]
theorem re_d : re (d : LeviCivita ℂ) = d := by ext q; by_cases hq : q = 1 <;> simp [hq]

@[simp, grind =]
theorem im_d : im (d : LeviCivita ℂ) = 0 := by ext q; by_cases hq : q = 1 <;> simp [hq]

@[simp, grind =]
theorem re_dPow (q : ℚ) : re (dPow q) = dPow q := by ext p; by_cases hp : p = q <;> simp [hp]

@[simp, grind =]
theorem im_dPow (q : ℚ) : im (dPow q) = 0 := by ext p; by_cases hp : p = q <;> simp [hp]

@[simp, grind =]
theorem re_star (z : LeviCivita ℂ) : re (star z) = re z := by ext; simp

@[simp, grind =]
theorem im_star (z : LeviCivita ℂ) : im (star z) = -im z := by ext; simp

/-- Rectangular decomposition `ofReal (re z) + C I * ofReal (im z) = z` in `LeviCivita ℂ`. -/
theorem ofReal_re_add_I_mul_ofReal_im (z : LeviCivita ℂ) :
    ofReal (re z) + C Complex.I * ofReal (im z) = z := by
  ext q
  simp only [coeff_add, coeff_mapRingHom, Complex.ofRealHom_eq_coe, coeff_re, coeff_C_mul,
    coeff_im, mul_comm Complex.I]
  exact Complex.re_add_im (z.coeff q)

/-- Rectangular formula for conjugation `star z = ofReal (re z) - C I * ofReal (im z)`. -/
theorem star_eq_re_sub_I_mul_im (z : LeviCivita ℂ) :
    star z = ofReal (re z) - C Complex.I * ofReal (im z) := by
  rw [← ofReal_re_add_I_mul_ofReal_im (star z), re_star, im_star, map_neg, mul_neg, sub_eq_add_neg]

/-- Extensionality of complex Levi-Civita series via `re` and `im`. -/
theorem ext_re_im {z w : LeviCivita ℂ} (hre : re z = re w) (him : im z = im w) : z = w := by
  rw [← ofReal_re_add_I_mul_ofReal_im z, ← ofReal_re_add_I_mul_ofReal_im w, hre, him]

private theorem mul_eq_ofReal_add_I_mul_ofReal (z w : LeviCivita ℂ) :
    z * w = ofReal (re z * re w - im z * im w) +
      C Complex.I * ofReal (re z * im w + im z * re w) := by
  have hI : (C Complex.I : LeviCivita ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  calc
    z * w = (ofReal (re z) + C Complex.I * ofReal (im z)) *
        (ofReal (re w) + C Complex.I * ofReal (im w)) := by
      rw [ofReal_re_add_I_mul_ofReal_im, ofReal_re_add_I_mul_ofReal_im]
    _ = ofReal (re z * re w - im z * im w) +
        C Complex.I * ofReal (re z * im w + im z * re w) := by
      simp only [map_sub, map_add, map_mul]
      linear_combination ofReal (im z) * ofReal (im w) * hI

/-- Real part of a product of complex Levi-Civita series. -/
theorem re_mul (z w : LeviCivita ℂ) : re (z * w) = re z * re w - im z * im w := by
  rw [mul_eq_ofReal_add_I_mul_ofReal, re_add, re_ofReal]
  have him : re (C Complex.I * ofReal (re z * im w + im z * re w)) = 0 := by
    ext q
    rw [coeff_re, coeff_C_mul, coeff_ofReal]
    simp
  rw [him, add_zero]

/-- Imaginary part of a product of complex Levi-Civita series. -/
theorem im_mul (z w : LeviCivita ℂ) : im (z * w) = re z * im w + im z * re w := by
  rw [mul_eq_ofReal_add_I_mul_ofReal, im_add, im_ofReal, zero_add]
  ext q
  rw [coeff_im, coeff_C_mul, coeff_ofReal]
  simp

/-- Norm-square identity `star z * z = ofReal (re z ^ 2 + im z ^ 2)` in `LeviCivita ℂ`. -/
theorem star_mul_self (z : LeviCivita ℂ) : star z * z = ofReal (re z ^ 2 + im z ^ 2) := by
  have hI : (C Complex.I : LeviCivita ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  calc
    star z * z = (ofReal (re z) - C Complex.I * ofReal (im z)) *
        (ofReal (re z) + C Complex.I * ofReal (im z)) := by
      rw [star_eq_re_sub_I_mul_im, ofReal_re_add_I_mul_ofReal_im]
    _ = ofReal (re z ^ 2 + im z ^ 2) := by
      rw [map_add, map_pow, map_pow]
      linear_combination -ofReal (im z) ^ 2 * hI

/-- Commuted norm-square identity `z * star z = ofReal (re z ^ 2 + im z ^ 2)` in `LeviCivita ℂ`. -/
theorem mul_star_self (z : LeviCivita ℂ) : z * star z = ofReal (re z ^ 2 + im z ^ 2) := by
  rw [mul_comm, star_mul_self]

/-- Coefficientwise conjugation `z ↦ star z` bundled as an involutive `LeviCivita ℝ`-algebra
automorphism of `LeviCivita ℂ`. -/
def conjAlgEquiv : LeviCivita ℂ ≃ₐ[LeviCivita ℝ] LeviCivita ℂ where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' z w := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' a := by
    ext q
    simp [algebraMap_real_complex_apply]

@[simp, grind =]
theorem conjAlgEquiv_apply (z : LeviCivita ℂ) : conjAlgEquiv z = star z := by rfl

/-- Valuation bound `z.orderTop ≤ (re z).orderTop`. -/
theorem le_orderTop_re (z : LeviCivita ℂ) : z.orderTop ≤ (re z).orderTop := by
  rw [le_orderTop_iff_forall]
  intro q hq
  rw [coeff_re, coeff_eq_zero_of_lt_orderTop hq, Complex.zero_re]

/-- Valuation bound `z.orderTop ≤ (im z).orderTop`. -/
theorem le_orderTop_im (z : LeviCivita ℂ) : z.orderTop ≤ (im z).orderTop := by
  rw [le_orderTop_iff_forall]
  intro q hq
  rw [coeff_im, coeff_eq_zero_of_lt_orderTop hq, Complex.zero_im]

/-- The valuation order of `z : LeviCivita ℂ` equals `min (re z).orderTop (im z).orderTop`. -/
theorem orderTop_eq_min_re_im (z : LeviCivita ℂ) :
    z.orderTop = min (re z).orderTop (im z).orderTop := by
  refine le_antisymm (le_min (le_orderTop_re z) (le_orderTop_im z)) ?_
  conv_rhs => rw [← ofReal_re_add_I_mul_ofReal_im z]
  refine (le_min ?_ ?_).trans (min_orderTop_le_orderTop_add _ _)
  · rw [orderTop_ofReal]
    exact min_le_left _ _
  · rw [orderTop_mul, orderTop_C Complex.I_ne_zero, zero_add, orderTop_ofReal]
    exact min_le_right _ _

/-- `re` preserves `IsAtMostFinite`. -/
theorem isAtMostFinite_re {z : LeviCivita ℂ} (hz : IsAtMostFinite z) : IsAtMostFinite (re z) :=
  hz.trans (le_orderTop_re z)

/-- `im` preserves `IsAtMostFinite`. -/
theorem isAtMostFinite_im {z : LeviCivita ℂ} (hz : IsAtMostFinite z) : IsAtMostFinite (im z) :=
  hz.trans (le_orderTop_im z)

/-- A complex Levi-Civita series is at most finite if and only if both its real and imaginary parts
are at most finite. -/
@[grind =]
theorem isAtMostFinite_complex_iff {z : LeviCivita ℂ} :
    IsAtMostFinite z ↔ IsAtMostFinite (re z) ∧ IsAtMostFinite (im z) := by
  rw [isAtMostFinite_iff, isAtMostFinite_iff, isAtMostFinite_iff, orderTop_eq_min_re_im,
    le_min_iff]

/-- Canonical `LeviCivita ℝ`-algebra isomorphism between `QuadraticAlgebra (LeviCivita ℝ) (-1) 0`
(`(LeviCivita ℝ)[i]`) and `LeviCivita ℂ`. -/
def complexEquiv : QuadraticAlgebra (LeviCivita ℝ) (-1) 0 ≃ₐ[LeviCivita ℝ] LeviCivita ℂ where
  toFun w := ofReal w.re + C Complex.I * ofReal w.im
  invFun z := ⟨re z, im z⟩
  left_inv w := by ext q <;> simp
  right_inv := ofReal_re_add_I_mul_ofReal_im
  map_mul' w₁ w₂ := by
    have hI : (C Complex.I : LeviCivita ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, neg_one_mul, zero_mul, add_zero,
      map_add, map_mul, map_neg]
    linear_combination -ofReal w₁.im * ofReal w₂.im * hI
  map_add' w₁ w₂ := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  commutes' a := by
    change ofReal (algebraMap (LeviCivita ℝ) (QuadraticAlgebra (LeviCivita ℝ) (-1) 0) a).re +
      C Complex.I *
        ofReal (algebraMap (LeviCivita ℝ) (QuadraticAlgebra (LeviCivita ℝ) (-1) 0) a).im =
      ofReal a
    simp

@[simp, grind =]
theorem complexEquiv_apply (w : QuadraticAlgebra (LeviCivita ℝ) (-1) 0) :
    complexEquiv w = ofReal w.re + C Complex.I * ofReal w.im := by
  rfl

@[simp, grind =]
theorem complexEquiv_symm_re (z : LeviCivita ℂ) : (complexEquiv.symm z).re = re z := by
  rfl

@[simp, grind =]
theorem complexEquiv_symm_im (z : LeviCivita ℂ) : (complexEquiv.symm z).im = im z := by
  rfl

/-- `LeviCivita ℂ` has rank `2` as a quadratic extension of `LeviCivita ℝ`. -/
instance instIsQuadraticExtensionRealComplex :
    Algebra.IsQuadraticExtension (LeviCivita ℝ) (LeviCivita ℂ) where
  finrank_eq_two' := by
    rw [← complexEquiv.toLinearEquiv.finrank_eq]
    exact QuadraticAlgebra.finrank_eq_two (-1 : LeviCivita ℝ) 0

/-- `LeviCivita ℂ` is finite-dimensional over `LeviCivita ℝ`. -/
instance instFiniteDimensionalRealComplex :
    FiniteDimensional (LeviCivita ℝ) (LeviCivita ℂ) :=
  Module.finite_of_finrank_eq_succ
    (Algebra.IsQuadraticExtension.finrank_eq_two (LeviCivita ℝ) (LeviCivita ℂ))

/-- **Ostrowski--Laugwitz real closure theorem**: the real Levi-Civita field `LeviCivita ℝ` is real
closed. -/
instance instIsRealClosedReal : IsRealClosed (LeviCivita ℝ) :=
  TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_isQuadraticExtension
    (R := LeviCivita ℝ) (K := LeviCivita ℂ)

/-- The lexicographic linear order on `LeviCivita ℝ` coincides with its unique real-closed linear
order `IsRealClosed.linearOrder (LeviCivita ℝ)`. -/
theorem linearOrder_eq_isRealClosedLinearOrder :
    (inferInstance : LinearOrder (LeviCivita ℝ)) = IsRealClosed.linearOrder (LeviCivita ℝ) :=
  IsRealClosed.linearOrder_unique inferInstance inferInstance

/-- `LeviCivita ℂ` is an algebraic closure of `LeviCivita ℝ`. -/
instance instIsAlgClosureRealComplex : IsAlgClosure (LeviCivita ℝ) (LeviCivita ℂ) where
  isAlgClosed := inferInstance
  isAlgebraic := .of_finite (LeviCivita ℝ) (LeviCivita ℂ)

end RealComplex

/-! ### 3. Square roots, positive `n`-th roots, and rational powers on `LeviCivita ℝ` -/

section SqrtAndPowers

/-- Nonnegative square root on `LeviCivita ℝ`, returning `0` on strictly negative inputs. -/
def sqrt (x : LeviCivita ℝ) : LeviCivita ℝ :=
  if hx : 0 ≤ x then |(IsSquare.of_nonneg hx).choose| else 0

/-- On strictly negative inputs, `sqrt x = 0`. -/
theorem sqrt_of_neg {x : LeviCivita ℝ} (hx : x < 0) : sqrt x = 0 := by
  rw [sqrt]
  split_ifs with h
  · exact (hx.not_ge h).elim
  · rfl

/-- On nonpositive inputs, `sqrt x = 0`. -/
theorem sqrt_eq_zero_of_nonpos {x : LeviCivita ℝ} (hx : x ≤ 0) : sqrt x = 0 := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact sqrt_of_neg hlt
  · rw [sqrt]
    split_ifs
    · have h0 := (IsSquare.of_nonneg (le_rfl : (0 : LeviCivita ℝ) ≤ 0)).choose_spec
      rw [mul_self_eq_zero.mp h0.symm, abs_zero]

@[simp, grind =]
theorem sqrt_zero : sqrt 0 = 0 :=
  sqrt_eq_zero_of_nonpos le_rfl

/-- `sqrt x` is always nonnegative. -/
@[simp]
theorem sqrt_nonneg (x : LeviCivita ℝ) : 0 ≤ sqrt x := by
  rw [sqrt]
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- For `0 ≤ x`, `sqrt x * sqrt x = x`. -/
theorem mul_self_sqrt {x : LeviCivita ℝ} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  rw [sqrt]
  split_ifs
  · rw [abs_mul_abs_self]
    exact (IsSquare.of_nonneg hx).choose_spec.symm

/-- For `0 ≤ x`, `sqrt x ^ 2 = x`. -/
theorem sq_sqrt {x : LeviCivita ℝ} (hx : 0 ≤ x) : sqrt x ^ 2 = x := by
  rw [sq, mul_self_sqrt hx]

/-- For `0 ≤ x`, `sqrt (x ^ 2) = x`. -/
theorem sqrt_sq {x : LeviCivita ℝ} (hx : 0 ≤ x) : sqrt (x ^ 2) = x :=
  (pow_left_inj₀ (sqrt_nonneg (x ^ 2)) hx two_ne_zero).mp (sq_sqrt (sq_nonneg x))

/-- Unconditional square-root identity `sqrt (x ^ 2) = |x|` on `LeviCivita ℝ`. -/
theorem sqrt_sq_eq_abs (x : LeviCivita ℝ) : sqrt (x ^ 2) = |x| := by
  rw [← sq_abs, sqrt_sq (abs_nonneg x)]

/-- Characterization `sqrt x = y ↔ x = y ^ 2` for `0 ≤ x` and `0 ≤ y`. -/
theorem sqrt_eq_iff_eq_sq {x y : LeviCivita ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sqrt x = y ↔ x = y ^ 2 :=
  ⟨fun h ↦ by rw [← h, sq_sqrt hx], fun h ↦ by rw [h, sqrt_sq hy]⟩

@[simp, grind =]
theorem sqrt_one : sqrt 1 = 1 := by
  simpa using sqrt_sq (zero_le_one' (LeviCivita ℝ))

@[simp]
theorem sqrt_pos {x : LeviCivita ℝ} : 0 < sqrt x ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hx
    exact (sqrt_eq_zero_of_nonpos hx ▸ h).false
  · refine lt_of_le_of_ne' (sqrt_nonneg x) fun h0 ↦ h.ne' ?_
    rw [← sq_sqrt h.le, h0, zero_pow two_ne_zero]

/-- For `0 ≤ x`, `sqrt x = 0` if and only if `x = 0`. -/
theorem sqrt_eq_zero {x : LeviCivita ℝ} (hx : 0 ≤ x) : sqrt x = 0 ↔ x = 0 := by
  rw [sqrt_eq_iff_eq_sq hx le_rfl, zero_pow two_ne_zero]

/-- Multiplicativity of `sqrt` on nonnegative series. -/
theorem sqrt_mul {x y : LeviCivita ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sqrt (x * y) = sqrt x * sqrt y := by
  rw [sqrt_eq_iff_eq_sq (mul_nonneg hx hy) (mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)), mul_pow,
    sq_sqrt hx, sq_sqrt hy]

/-- Inversion commutes with `sqrt` on `LeviCivita ℝ`. -/
theorem sqrt_inv (x : LeviCivita ℝ) : (sqrt x)⁻¹ = sqrt x⁻¹ := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [sqrt_of_neg hx, sqrt_of_neg (inv_lt_zero.mpr hx), inv_zero]
  · rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · have hinv : 0 ≤ x⁻¹ := inv_nonneg.mpr hx
      symm
      rw [sqrt_eq_iff_eq_sq hinv (inv_nonneg.mpr (sqrt_nonneg x)), inv_pow, sq_sqrt hx]

/-- Monotonicity of `sqrt` on `LeviCivita ℝ`. -/
theorem sqrt_le_sqrt {x y : LeviCivita ℝ} (h : x ≤ y) : sqrt x ≤ sqrt y := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [sqrt_of_neg hx]
    exact sqrt_nonneg y
  · have hy : 0 ≤ y := hx.trans h
    by_contra! hlt
    exact h.not_gt (by
      simpa only [sq_sqrt hx, sq_sqrt hy] using
        pow_lt_pow_left₀ hlt (sqrt_nonneg y) two_ne_zero)

/-- Strict monotonicity of `sqrt` on nonnegative series in `LeviCivita ℝ`. -/
theorem sqrt_lt_sqrt {x y : LeviCivita ℝ} (hx : 0 ≤ x) (h : x < y) : sqrt x < sqrt y := by
  have hy : 0 ≤ y := hx.trans h.le
  exact lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg y) (by rwa [sq_sqrt hx, sq_sqrt hy])

/-- For `0 ≤ x`, `(sqrt x).orderTop + (sqrt x).orderTop = x.orderTop`. -/
theorem orderTop_sqrt_add_self {x : LeviCivita ℝ} (hx : 0 ≤ x) :
    (sqrt x).orderTop + (sqrt x).orderTop = x.orderTop := by
  rw [← orderTop_mul, mul_self_sqrt hx]

/-- For `0 ≤ x`, `sqrt x` is at most finite if and only if `x` is at most finite. -/
theorem isAtMostFinite_sqrt_iff {x : LeviCivita ℝ} (hx : 0 ≤ x) :
    IsAtMostFinite (sqrt x) ↔ IsAtMostFinite x := by
  rw [isAtMostFinite_iff, isAtMostFinite_iff, ← orderTop_sqrt_add_self hx]
  refine ⟨fun h ↦ add_nonneg h h, fun h ↦ ?_⟩
  rcases eq_or_ne (sqrt x).orderTop ⊤ with htop | htop
  · simp [htop]
  · obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hq, ← WithTop.coe_add, WithTop.coe_nonneg] at h
    rw [← hq, WithTop.coe_nonneg]
    linarith

/-- On nonnegative at-most-finite series, `(sqrt x).coeff 0 = Real.sqrt (x.coeff 0)`. -/
theorem coeff_zero_sqrt {x : LeviCivita ℝ} (hfin : IsAtMostFinite x) (hx : 0 ≤ x) :
    (sqrt x).coeff 0 = Real.sqrt (x.coeff 0) := by
  have hfin_s : IsAtMostFinite (sqrt x) := (isAtMostFinite_sqrt_iff hx).mpr hfin
  have hs0 : 0 ≤ (sqrt x).coeff 0 := coeff_zero_nonneg_of_nonneg hfin_s (sqrt_nonneg x)
  have hx0 : 0 ≤ x.coeff 0 := coeff_zero_nonneg_of_nonneg hfin hx
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq hx0 hs0]
  have hmul := constPart_mul_of_isAtMostFinite hfin_s hfin_s
  rwa [constPart_def, constPart_def, mul_self_sqrt hx] at hmul

/-- Unique nonnegative `n`-th root on `LeviCivita ℝ` for `0 < n` and `0 ≤ x` (`0` otherwise). -/
def nthRoot (n : ℕ) (x : LeviCivita ℝ) : LeviCivita ℝ :=
  if h : 0 < n ∧ 0 ≤ x then
    |(IsRealClosed.exists_eq_pow_of_nonneg h.2 h.1.ne').choose|
  else 0

/-- `nthRoot n x` is always nonnegative. -/
@[simp]
theorem nthRoot_nonneg (n : ℕ) (x : LeviCivita ℝ) : 0 ≤ nthRoot n x := by
  rw [nthRoot]
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- For `0 < n` and `0 ≤ x`, `nthRoot n x ^ n = x`. -/
theorem pow_nthRoot {n : ℕ} {x : LeviCivita ℝ} (hn : 0 < n) (hx : 0 ≤ x) :
    nthRoot n x ^ n = x := by
  rw [nthRoot]
  split_ifs with h
  · rw [← abs_pow, ← (IsRealClosed.exists_eq_pow_of_nonneg h.2 h.1.ne').choose_spec,
      abs_of_nonneg hx]
  · exact (h ⟨hn, hx⟩).elim

/-- For `0 < n` and `0 ≤ y`, `nthRoot n (y ^ n) = y`. -/
theorem nthRoot_pow {n : ℕ} {y : LeviCivita ℝ} (hn : 0 < n) (hy : 0 ≤ y) :
    nthRoot n (y ^ n) = y :=
  (pow_left_inj₀ (nthRoot_nonneg n (y ^ n)) hy hn.ne').mp (pow_nthRoot hn (pow_nonneg hy n))

/-- Existence and uniqueness of nonnegative `n`-th roots (`0 < n`, `0 ≤ x`) in `LeviCivita ℝ`. -/
theorem existsUnique_nthRoot_nonneg {n : ℕ} {x : LeviCivita ℝ} (hn : 0 < n) (hx : 0 ≤ x) :
    ∃! y : LeviCivita ℝ, 0 ≤ y ∧ y ^ n = x := by
  refine ⟨nthRoot n x, ⟨nthRoot_nonneg n x, pow_nthRoot hn hx⟩, fun y ⟨hy0, hy⟩ ↦ ?_⟩
  exact (pow_left_inj₀ hy0 (nthRoot_nonneg n x) hn.ne').mp (hy.trans (pow_nthRoot hn hx).symm)

/-- For `0 < n`, `0 < nthRoot n x ↔ 0 < x`. -/
theorem nthRoot_pos {n : ℕ} {x : LeviCivita ℝ} (hn : 0 < n) : 0 < nthRoot n x ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hx
    rcases hx.lt_or_eq with hlt | rfl
    · have h0 : nthRoot n x = 0 := by
        rw [nthRoot]
        split_ifs with hc
        · exact (hlt.not_ge hc.2).elim
        · rfl
      exact (h0 ▸ h).false
    · have h0 : nthRoot n 0 = 0 := by
        simpa only [zero_pow hn.ne'] using nthRoot_pow hn (le_rfl : (0 : LeviCivita ℝ) ≤ 0)
      exact (h0 ▸ h).false
  · refine lt_of_le_of_ne' (nthRoot_nonneg n x) fun h0 ↦ h.ne' ?_
    rw [← pow_nthRoot hn h.le, h0, zero_pow hn.ne']

/-- The `2`-nd root `nthRoot 2 x` coincides with `sqrt x` for all `x : LeviCivita ℝ`. -/
theorem nthRoot_two_eq_sqrt (x : LeviCivita ℝ) : nthRoot 2 x = sqrt x := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [nthRoot, sqrt_of_neg hx]
    split_ifs with hc
    · exact (hx.not_ge hc.2).elim
    · rfl
  · exact (pow_left_inj₀ (nthRoot_nonneg 2 x) (sqrt_nonneg x) two_ne_zero).mp
      ((pow_nthRoot two_pos hx).trans (sq_sqrt hx).symm)

/-- Positive rational-exponent power `x ^ r = nthRoot r.den (x ^ r.num)` on `LeviCivita ℝ` (`0` for
`x ≤ 0`). -/
def rpow (x : LeviCivita ℝ) (r : ℚ) : LeviCivita ℝ :=
  if 0 < x then nthRoot r.den (x ^ r.num) else 0

/-- Definitional unfolding of `LeviCivita.rpow`. -/
theorem rpow_def (x : LeviCivita ℝ) (r : ℚ) :
    rpow x r = if 0 < x then nthRoot r.den (x ^ r.num) else 0 := by
  rfl

/-- For `x ≤ 0`, `rpow x r = 0`. -/
theorem rpow_of_nonpos {x : LeviCivita ℝ} (hx : x ≤ 0) (r : ℚ) : rpow x r = 0 := by
  rw [rpow_def]
  split_ifs with h
  · exact (hx.not_gt h).elim
  · rfl

/-- `rpow x r` is always nonnegative. -/
theorem rpow_nonneg (x : LeviCivita ℝ) (r : ℚ) : 0 ≤ rpow x r := by
  rw [rpow_def]
  split_ifs
  · exact nthRoot_nonneg _ _
  · exact le_rfl

/-- For `0 < x`, `0 < rpow x r`. -/
theorem rpow_pos {x : LeviCivita ℝ} (hx : 0 < x) (r : ℚ) : 0 < rpow x r := by
  rw [rpow_def]
  split_ifs
  · exact (nthRoot_pos r.den_pos).mpr (zpow_pos hx r.num)

/-- Defining power relation `rpow x r ^ r.den = x ^ r.num` for `0 < x`. -/
theorem rpow_pow_den {x : LeviCivita ℝ} (hx : 0 < x) (r : ℚ) :
    rpow x r ^ r.den = x ^ r.num := by
  rw [rpow_def]
  split_ifs
  · exact pow_nthRoot r.den_pos (zpow_pos hx r.num).le

/-- Fractional representation independence: for `0 < x`, `m : ℤ`, and `0 < n`,
`rpow x (m / n) = nthRoot n (x ^ m)`. -/
theorem rpow_div_int_nat {x : LeviCivita ℝ} (hx : 0 < x) (m : ℤ) {n : ℕ} (hn : 0 < n) :
    rpow x ((m : ℚ) / (n : ℚ)) = nthRoot n (x ^ m) := by
  set r : ℚ := (m : ℚ) / (n : ℚ)
  have hmn : r.num * (n : ℤ) = m * (r.den : ℤ) := by
    have hq : (r.num : ℚ) / (r.den : ℚ) = (m : ℚ) / (n : ℚ) := Rat.num_div_den r
    have h1 : (r.num : ℚ) * (n : ℚ) = (m : ℚ) * (r.den : ℚ) :=
      (div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_pos.ne')
        (Nat.cast_ne_zero.mpr hn.ne')).mp hq
    exact_mod_cast h1
  refine (pow_left_inj₀ (rpow_nonneg x r) (nthRoot_nonneg n (x ^ m))
    (mul_pos r.den_pos hn).ne').mp ?_
  calc
    rpow x r ^ (r.den * n) = (rpow x r ^ r.den) ^ n := pow_mul _ _ _
    _ = (x ^ r.num) ^ (n : ℤ) := by rw [rpow_pow_den hx, zpow_natCast]
    _ = x ^ (r.num * (n : ℤ)) := (zpow_mul x _ _).symm
    _ = x ^ (m * (r.den : ℤ)) := by rw [hmn]
    _ = (x ^ m) ^ r.den := by rw [zpow_mul, zpow_natCast]
    _ = (nthRoot n (x ^ m) ^ n) ^ r.den := by rw [pow_nthRoot hn (zpow_pos hx m).le]
    _ = nthRoot n (x ^ m) ^ (r.den * n) := by rw [← pow_mul, mul_comm n]

/-- For `0 < x`, `rpow x 0 = 1`. -/
theorem rpow_zero {x : LeviCivita ℝ} (hx : 0 < x) : rpow x 0 = 1 := by
  have h := rpow_div_int_nat hx 0 one_pos
  simpa using h.trans (by simpa using nthRoot_pow one_pos (zero_le_one' (LeviCivita ℝ)))

/-- For `0 < x`, `rpow x 1 = x`. -/
theorem rpow_one {x : LeviCivita ℝ} (hx : 0 < x) : rpow x 1 = x := by
  have h := rpow_pow_den hx 1
  simpa using h

/-- For `0 < x` and `n : ℕ`, `rpow x (n : ℚ) = x ^ n`. -/
theorem rpow_natCast {x : LeviCivita ℝ} (hx : 0 < x) (n : ℕ) : rpow x (n : ℚ) = x ^ n := by
  have h := rpow_pow_den hx (n : ℚ)
  simpa using h

/-- For `0 < x` and `z : ℤ`, `rpow x (z : ℚ) = x ^ z`. -/
theorem rpow_intCast {x : LeviCivita ℝ} (hx : 0 < x) (z : ℤ) : rpow x (z : ℚ) = x ^ z := by
  have h := rpow_pow_den hx (z : ℚ)
  simpa using h

/-- For `0 < x`, `rpow x (1 / 2) = sqrt x`. -/
theorem rpow_half_eq_sqrt {x : LeviCivita ℝ} (hx : 0 < x) : rpow x (1 / 2) = sqrt x := by
  have h := rpow_div_int_nat hx 1 two_pos
  simpa [nthRoot_two_eq_sqrt] using h

/-- Multiplicativity in the base: `rpow (x * y) r = rpow x r * rpow y r` for `0 < x`, `0 < y`. -/
theorem mul_rpow {x y : LeviCivita ℝ} (hx : 0 < x) (hy : 0 < y) (r : ℚ) :
    rpow (x * y) r = rpow x r * rpow y r := by
  refine (pow_left_inj₀ (rpow_nonneg _ r) (mul_nonneg (rpow_nonneg x r) (rpow_nonneg y r))
    r.den_pos.ne').mp ?_
  rw [rpow_pow_den (mul_pos hx hy), mul_pow, rpow_pow_den hx, rpow_pow_den hy, mul_zpow]

/-- Exponent addition law `rpow x (r + s) = rpow x r * rpow x s` for `0 < x`. -/
theorem rpow_add {x : LeviCivita ℝ} (hx : 0 < x) (r s : ℚ) :
    rpow x (r + s) = rpow x r * rpow x s := by
  have hrs : r + s =
      ((r.num * (s.den : ℤ) + s.num * (r.den : ℤ) : ℤ) : ℚ) / ((r.den * s.den : ℕ) : ℚ) := by
    have hdr : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
    have hds : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_pos.ne'
    conv_lhs => rw [← Rat.num_div_den r, ← Rat.num_div_den s]
    push_cast
    rw [div_add_div _ _ hdr hds]
    ring
  rw [hrs, rpow_div_int_nat hx _ (mul_pos r.den_pos s.den_pos)]
  refine (pow_left_inj₀ (nthRoot_nonneg _ _) (mul_nonneg (rpow_nonneg x r) (rpow_nonneg x s))
    (mul_pos r.den_pos s.den_pos).ne').mp ?_
  calc
    nthRoot (r.den * s.den) (x ^ (r.num * (s.den : ℤ) + s.num * (r.den : ℤ))) ^
        (r.den * s.den) = x ^ (r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) :=
      pow_nthRoot (mul_pos r.den_pos s.den_pos) (zpow_pos hx _).le
    _ = x ^ (r.num * (s.den : ℤ)) * x ^ (s.num * (r.den : ℤ)) := zpow_add₀ hx.ne' _ _
    _ = (x ^ r.num) ^ s.den * (x ^ s.num) ^ r.den := by
      rw [zpow_mul, zpow_natCast, zpow_mul, zpow_natCast]
    _ = (rpow x r ^ r.den) ^ s.den * (rpow x s ^ s.den) ^ r.den := by
      rw [rpow_pow_den hx, rpow_pow_den hx]
    _ = (rpow x r * rpow x s) ^ (r.den * s.den) := by
      rw [← pow_mul, ← pow_mul, mul_comm s.den r.den, ← mul_pow]

/-- Iterated rational power law `rpow (rpow x r) s = rpow x (r * s)` for `0 < x`. -/
theorem rpow_mul {x : LeviCivita ℝ} (hx : 0 < x) (r s : ℚ) :
    rpow (rpow x r) s = rpow x (r * s) := by
  have hrs : r * s = ((r.num * s.num : ℤ) : ℚ) / ((r.den * s.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den r, ← Rat.num_div_den s]
    push_cast
    exact div_mul_div_comm _ _ _ _
  rw [hrs, rpow_div_int_nat hx _ (mul_pos r.den_pos s.den_pos)]
  refine (pow_left_inj₀ (rpow_nonneg _ s) (nthRoot_nonneg _ _)
    (mul_pos r.den_pos s.den_pos).ne').mp ?_
  calc
    rpow (rpow x r) s ^ (r.den * s.den) = (rpow (rpow x r) s ^ s.den) ^ r.den := by
      rw [mul_comm r.den s.den, pow_mul]
    _ = (rpow x r ^ s.num) ^ (r.den : ℤ) := by
      rw [rpow_pow_den (rpow_pos hx r), zpow_natCast]
    _ = (rpow x r ^ r.den) ^ s.num := by
      rw [← zpow_mul, mul_comm s.num, zpow_mul, zpow_natCast]
    _ = x ^ (r.num * s.num) := by rw [rpow_pow_den hx, ← zpow_mul]
    _ = nthRoot (r.den * s.den) (x ^ (r.num * s.num)) ^ (r.den * s.den) :=
      (pow_nthRoot (mul_pos r.den_pos s.den_pos) (zpow_pos hx _).le).symm

/-- Strict monotonicity of `x ↦ rpow x r` on `[0, ∞)` for `0 < r`. -/
theorem rpow_lt_rpow {x y : LeviCivita ℝ} (hx : 0 ≤ x) (hxy : x < y) {r : ℚ} (hr : 0 < r) :
    rpow x r < rpow y r := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [rpow_of_nonpos le_rfl]
    exact rpow_pos (hx.trans_lt hxy) r
  · have hy_pos : 0 < y := hx_pos.trans hxy
    have hnum : 0 < r.num := Rat.num_pos.mpr hr
    lift r.num to ℕ using hnum.le with k hk
    have hk_pos : 0 < k := by exact_mod_cast hnum
    refine lt_of_pow_lt_pow_left₀ r.den (rpow_nonneg y r) ?_
    rw [rpow_pow_den hx_pos, rpow_pow_den hy_pos, ← hk, zpow_natCast, zpow_natCast]
    exact pow_lt_pow_left₀ hxy hx_pos.le hk_pos.ne'

/-- Nonnegative rational powers preserve `IsAtMostFinite` on positive series. -/
theorem isAtMostFinite_rpow {x : LeviCivita ℝ} {r : ℚ} (hx : 0 < x) (hr : 0 ≤ r)
    (hfin : IsAtMostFinite x) : IsAtMostFinite (rpow x r) := by
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  lift r.num to ℕ using hnum with k hk
  have hpow : rpow x r ^ r.den = x ^ k := by
    rw [rpow_pow_den hx, ← hk, zpow_natCast]
  have hx_pow_fin : (0 : WithTop ℚ) ≤ (x ^ k).orderTop := by
    rw [orderTop_pow]
    exact nsmul_nonneg (isAtMostFinite_iff.mp hfin) k
  rw [← hpow, orderTop_pow] at hx_pow_fin
  have hr_ne : rpow x r ≠ 0 := (rpow_pos hx r).ne'
  rw [orderTop_of_ne_zero hr_ne, ← WithTop.coe_nsmul, WithTop.coe_nonneg] at hx_pow_fin
  have hord : 0 ≤ (rpow x r).ord :=
    nonneg_of_mul_nonneg_right (by simpa [nsmul_eq_mul] using hx_pow_fin)
      (Nat.cast_pos.mpr r.den_pos)
  rw [isAtMostFinite_iff, orderTop_of_ne_zero hr_ne, WithTop.coe_nonneg]
  exact hord

/-- For `0 < x`, `0 < r`, `IsAtMostFinite x`, and `0 < x.coeff 0`, the constant coefficient of
`rpow x r` equals the real power `(x.coeff 0) ^ (r : ℝ)`. -/
theorem coeff_zero_rpow {x : LeviCivita ℝ} {r : ℚ} (hx : 0 < x) (hr : 0 < r)
    (hfin : IsAtMostFinite x) (hx0 : 0 < x.coeff 0) :
    (rpow x r).coeff 0 = (x.coeff 0) ^ (r : ℝ) := by
  have hy_fin : IsAtMostFinite (rpow x r) := isAtMostFinite_rpow hx hr.le hfin
  have hy0 : 0 ≤ (rpow x r).coeff 0 := coeff_zero_nonneg_of_nonneg hy_fin (rpow_pos hx r).le
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  lift r.num to ℕ using hnum.le with k hk
  have hpow_sub :
      (⟨rpow x r, hy_fin⟩ : atMostFiniteSubring ℝ) ^ r.den =
        (⟨x, hfin⟩ : atMostFiniteSubring ℝ) ^ k :=
    Subtype.ext (by
      change rpow x r ^ r.den = x ^ k
      rw [rpow_pow_den hx, ← hk, zpow_natCast])
  have hc_pow : ((rpow x r).coeff 0) ^ r.den = (x.coeff 0) ^ k := by
    have hmap := congrArg (constPartRingHom ℝ) hpow_sub
    rw [map_pow, map_pow] at hmap
    simpa [constPart_def] using hmap
  refine (pow_left_inj₀ hy0 (Real.rpow_nonneg hx0.le (r : ℝ)) r.den_pos.ne').mp ?_
  rw [hc_pow, ← Real.rpow_natCast ((x.coeff 0) ^ (r : ℝ)), ← Real.rpow_mul hx0.le]
  have hrmul : (r : ℝ) * (r.den : ℝ) = (k : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_pos.ne'), ← hk,
      Int.cast_natCast]
  rw [hrmul, Real.rpow_natCast]

end SqrtAndPowers

/-! ### 4. `LeviCivita ℝ`-valued complex modulus `absC` on `LeviCivita ℂ` -/

section ComplexModulus

/-- The `LeviCivita ℝ`-valued modulus `|z| = sqrt (re z ^ 2 + im z ^ 2)` on `LeviCivita ℂ`. -/
def absC (z : LeviCivita ℂ) : LeviCivita ℝ :=
  sqrt (re z ^ 2 + im z ^ 2)

/-- Definitional unfolding of `LeviCivita.absC`. -/
theorem absC_def (z : LeviCivita ℂ) : absC z = sqrt (re z ^ 2 + im z ^ 2) := by
  rfl

@[simp, grind =]
theorem absC_zero : absC 0 = 0 := by
  simp [absC_def]

@[simp, grind =]
theorem absC_one : absC 1 = 1 := by
  simp [absC_def]

@[simp, grind =]
theorem absC_neg (z : LeviCivita ℂ) : absC (-z) = absC z := by
  simp [absC_def]

@[simp, grind =]
theorem absC_star (z : LeviCivita ℂ) : absC (star z) = absC z := by
  simp [absC_def]

/-- `absC z` is always nonnegative in `LeviCivita ℝ`. -/
@[simp]
theorem absC_nonneg (z : LeviCivita ℂ) : 0 ≤ absC z :=
  sqrt_nonneg _

@[simp, grind =]
theorem sq_absC (z : LeviCivita ℂ) : absC z ^ 2 = re z ^ 2 + im z ^ 2 :=
  sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Norm-square relation `ofReal (absC z ^ 2) = star z * z` in `LeviCivita ℂ`. -/
theorem ofReal_sq_absC (z : LeviCivita ℂ) : ofReal (absC z ^ 2) = star z * z := by
  rw [sq_absC, star_mul_self]

@[simp, grind =]
theorem absC_eq_zero_iff {z : LeviCivita ℂ} : absC z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ absC_zero⟩
  have hsum : re z ^ 2 + im z ^ 2 = 0 := by rw [← sq_absC, h, zero_pow two_ne_zero]
  have hre0 : re z ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (im z)]) (sq_nonneg (re z))
  have him0 : im z ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (re z)]) (sq_nonneg (im z))
  exact ext_re_im (mul_self_eq_zero.mp (by rwa [← sq])) (mul_self_eq_zero.mp (by rwa [← sq]))

@[simp, grind =]
theorem absC_pos_iff {z : LeviCivita ℂ} : 0 < absC z ↔ z ≠ 0 := by
  rw [(absC_nonneg z).lt_iff_ne', Ne, absC_eq_zero_iff]

@[simp, grind =]
theorem absC_ofReal (a : LeviCivita ℝ) : absC (ofReal a) = |a| := by
  rw [absC_def, re_ofReal, im_ofReal, zero_pow two_ne_zero, add_zero, sqrt_sq_eq_abs]

@[simp, grind =]
theorem absC_C (c : ℂ) : absC (C c) = C ‖c‖ := by
  have hc : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hnonneg : (0 : LeviCivita ℝ) ≤ C ‖c‖ := by
    rw [← map_zero C, C_le_C]
    exact norm_nonneg c
  rw [absC_def, re_C, im_C, ← map_pow, ← map_pow, ← map_add, hc, map_pow, sqrt_sq hnonneg]

@[simp, grind =]
theorem absC_d : absC d = d := by
  rw [absC_def, re_d, im_d, zero_pow two_ne_zero, add_zero, sqrt_sq d_pos.le]

@[simp, grind =]
theorem absC_dPow (q : ℚ) : absC (dPow q) = dPow q := by
  rw [absC_def, re_dPow, im_dPow, zero_pow two_ne_zero, add_zero, sqrt_sq (dPow_pos q).le]

@[simp, grind =]
theorem absC_mul (z w : LeviCivita ℂ) : absC (z * w) = absC z * absC w := by
  refine (pow_left_inj₀ (absC_nonneg _) (mul_nonneg (absC_nonneg z) (absC_nonneg w))
    two_ne_zero).mp (ofReal_injective ?_)
  rw [ofReal_sq_absC, mul_pow, map_mul, ofReal_sq_absC, ofReal_sq_absC, star_mul]
  ring

@[simp, grind =]
theorem absC_pow (z : LeviCivita ℂ) (n : ℕ) : absC (z ^ n) = absC z ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, absC_mul, ih, pow_succ]

@[simp, grind =]
theorem absC_inv (z : LeviCivita ℂ) : absC z⁻¹ = (absC z)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have ha : absC z ≠ 0 := absC_eq_zero_iff.not.mpr hz
    refine mul_left_cancel₀ ha ?_
    rw [← absC_mul, mul_inv_cancel₀ hz, absC_one, mul_inv_cancel₀ ha]

@[simp, grind =]
theorem absC_div (z w : LeviCivita ℂ) : absC (z / w) = absC z / absC w := by
  rw [div_eq_mul_inv, absC_mul, absC_inv, div_eq_mul_inv]

/-- Real-part bound `|re z| ≤ absC z`. -/
theorem abs_re_le_absC (z : LeviCivita ℂ) : |re z| ≤ absC z := by
  rw [← sqrt_sq_eq_abs, absC_def]
  exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Signed real-part bound `re z ≤ absC z`. -/
theorem re_le_absC (z : LeviCivita ℂ) : re z ≤ absC z :=
  (le_abs_self _).trans (abs_re_le_absC z)

/-- Imaginary-part bound `|im z| ≤ absC z`. -/
theorem abs_im_le_absC (z : LeviCivita ℂ) : |im z| ≤ absC z := by
  rw [← sqrt_sq_eq_abs, absC_def]
  exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Signed imaginary-part bound `im z ≤ absC z`. -/
theorem im_le_absC (z : LeviCivita ℂ) : im z ≤ absC z :=
  (le_abs_self _).trans (abs_im_le_absC z)

/-- Triangle inequality `absC (z + w) ≤ absC z + absC w` on `LeviCivita ℂ`. -/
theorem absC_add_le (z w : LeviCivita ℂ) : absC (z + w) ≤ absC z + absC w := by
  have hnonneg : 0 ≤ absC z + absC w := add_nonneg (absC_nonneg z) (absC_nonneg w)
  have hinner : re z * re w + im z * im w ≤ absC z * absC w := by
    have hre_prod : re (star z * w) = re z * re w + im z * im w := by
      rw [re_mul, re_star, im_star]
      ring
    calc
      re z * re w + im z * im w = re (star z * w) := hre_prod.symm
      _ ≤ absC (star z * w) := re_le_absC (star z * w)
      _ = absC z * absC w := by rw [absC_mul, absC_star]
  have hsq : absC (z + w) ^ 2 ≤ (absC z + absC w) ^ 2 := by
    calc
      absC (z + w) ^ 2 = (re z + re w) ^ 2 + (im z + im w) ^ 2 := by
        rw [sq_absC, re_add, im_add]
      _ = (re z ^ 2 + im z ^ 2) + 2 * (re z * re w + im z * im w) + (re w ^ 2 + im w ^ 2) := by
        ring
      _ = absC z ^ 2 + 2 * (re z * re w + im z * im w) + absC w ^ 2 := by
        rw [sq_absC, sq_absC]
      _ ≤ absC z ^ 2 + 2 * (absC z * absC w) + absC w ^ 2 := by
        linarith
      _ = (absC z + absC w) ^ 2 := by ring
  simpa only [sqrt_sq (absC_nonneg _), sqrt_sq hnonneg] using sqrt_le_sqrt hsq

/-- Triangle inequality for subtraction `absC (z - w) ≤ absC z + absC w`. -/
theorem absC_sub_le (z w : LeviCivita ℂ) : absC (z - w) ≤ absC z + absC w := by
  simpa only [sub_eq_add_neg, absC_neg] using absC_add_le z (-w)

/-- Finite-sum triangle inequality for `absC`. -/
theorem absC_sum_le {ι : Type*} (s : Finset ι) (f : ι → LeviCivita ℂ) :
    absC (∑ i ∈ s, f i) ≤ ∑ i ∈ s, absC (f i) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (absC_add_le _ _).trans (add_le_add_right ih _)

private theorem coeff_sq_add_self {R : Type*} [Semiring R] {a : LeviCivita R} {q₀ : ℚ}
    (ha : ∀ q < q₀, a.coeff q = 0) : (a ^ 2).coeff (q₀ + q₀) = a.coeff q₀ ^ 2 := by
  rw [sq, sq]
  simpa using coeff_mul_eq_sum (s := {(q₀, q₀)}) (by simp) fun u v huv hu hv ↦ by
    have hu' : q₀ ≤ u := not_lt.mp fun h ↦ hu (ha u h)
    have hv' : q₀ ≤ v := not_lt.mp fun h ↦ hv (ha v h)
    simp [show u = q₀ by linarith, show v = q₀ by linarith]

@[simp, grind =]
theorem orderTop_absC (z : LeviCivita ℂ) : (absC z).orderTop = z.orderTop := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · set q₀ := z.ord
    have hz_ot : z.orderTop = (q₀ : WithTop ℚ) := orderTop_of_ne_zero hz
    have hq₀_ne : z.coeff q₀ ≠ 0 := ord_mem_support hz
    have hlt_re : ∀ q < q₀, (re z).coeff q = 0 := fun q hq ↦ by
      rw [coeff_re, coeff_eq_zero_of_lt_ord hq, Complex.zero_re]
    have hlt_im : ∀ q < q₀, (im z).coeff q = 0 := fun q hq ↦ by
      rw [coeff_im, coeff_eq_zero_of_lt_ord hq, Complex.zero_im]
    set s : LeviCivita ℝ := re z ^ 2 + im z ^ 2
    have hs_coeff : s.coeff (q₀ + q₀) ≠ 0 := by
      rw [coeff_add, coeff_sq_add_self hlt_re, coeff_sq_add_self hlt_im, coeff_re, coeff_im]
      have hns : (z.coeff q₀).re ^ 2 + (z.coeff q₀).im ^ 2 = ‖z.coeff q₀‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [hns]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hq₀_ne)
    have hs_le : s.orderTop ≤ ((q₀ + q₀ : ℚ) : WithTop ℚ) := orderTop_le_of_coeff_ne_zero hs_coeff
    have hs_ge : ((q₀ + q₀ : ℚ) : WithTop ℚ) ≤ s.orderTop := by
      rw [WithTop.coe_add, ← hz_ot]
      refine (le_min ?_ ?_).trans (min_orderTop_le_orderTop_add _ _)
      · rw [sq, orderTop_mul]
        exact add_le_add (le_orderTop_re z) (le_orderTop_re z)
      · rw [sq, orderTop_mul]
        exact add_le_add (le_orderTop_im z) (le_orderTop_im z)
    have hs_ot : (absC z).orderTop + (absC z).orderTop = ((q₀ + q₀ : ℚ) : WithTop ℚ) := by
      rw [← orderTop_mul, ← sq, sq_absC]
      exact le_antisymm hs_le hs_ge
    have habs_ne : absC z ≠ 0 := absC_eq_zero_iff.not.mpr hz
    rw [orderTop_of_ne_zero habs_ne, ← WithTop.coe_add, WithTop.coe_eq_coe] at hs_ot
    have hord_eq : (absC z).ord = q₀ := by linarith
    rw [orderTop_of_ne_zero habs_ne, hord_eq, hz_ot]

@[simp, grind =]
theorem isAtMostFinite_absC_iff {z : LeviCivita ℂ} :
    IsAtMostFinite (absC z) ↔ IsAtMostFinite z := by
  rw [isAtMostFinite_iff, isAtMostFinite_iff, orderTop_absC]

/-- On at-most-finite complex Levi-Civita series, `(absC z).coeff 0 = ‖z.coeff 0‖`. -/
theorem coeff_zero_absC {z : LeviCivita ℂ} (hz : IsAtMostFinite z) :
    (absC z).coeff 0 = ‖z.coeff 0‖ := by
  have hre_fin : IsAtMostFinite (re z) := isAtMostFinite_re hz
  have him_fin : IsAtMostFinite (im z) := isAtMostFinite_im hz
  have hs_fin : IsAtMostFinite (re z ^ 2 + im z ^ 2) :=
    (atMostFiniteSubring ℝ).add_mem ((atMostFiniteSubring ℝ).pow_mem hre_fin 2)
      ((atMostFiniteSubring ℝ).pow_mem him_fin 2)
  rw [absC_def, coeff_zero_sqrt hs_fin (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hc_eq : (re z ^ 2 + im z ^ 2).coeff 0 = (z.coeff 0).re ^ 2 + (z.coeff 0).im ^ 2 := by
    have hsub :
        constPartRingHom ℝ ((⟨re z, hre_fin⟩ : atMostFiniteSubring ℝ) ^ 2 +
          (⟨im z, him_fin⟩ : atMostFiniteSubring ℝ) ^ 2) =
          ((re z).coeff 0) ^ 2 + ((im z).coeff 0) ^ 2 := by
      rw [map_add, map_pow, map_pow]
      simp [constPart_def]
    simpa [constPart_def] using hsub
  have hnorm : (z.coeff 0).re ^ 2 + (z.coeff 0).im ^ 2 = ‖z.coeff 0‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hc_eq, hnorm, Real.sqrt_sq (norm_nonneg _)]

end ComplexModulus

end PaperLib.LeviCivita
