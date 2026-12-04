module

public import PaperLib.Computability.Halting.MyhillIsomorphism
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Rat.Floor

import PaperLib.Data.Nat.CantorPairing
import PaperLib.NumberTheory.AsymptoticBasis.BinarySupport
import PaperLib.NumberTheory.ContinuedFractions.SternBrocot.CalkinWilf
import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Basic.Denumerable
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Denumerable Bijections: Calkin–Wilf, Fueter–Pólya, Myhill–Cantor–Bernstein, and Finite Codings

This module develops four foundational constructive bijections in denumerability theory under
standard Lean axioms: the Calkin–Wilf enumeration of positive rationals and Newman's recurrence,
Cantor's quadratic pairing and Fueter–Pólya uniqueness for nonnegative coefficients, an effective
Myhill–Cantor–Bernstein bijection, and explicit encodings of finite sets, multisets, and univariate
polynomials.

## Main definitions

* `PaperLib.Logic.ArithmeticCodingDenumerable.calkinWilfSternBrocotPosRatEquiv`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat`: the explicit Calkin–Wilf
  bijection `ℕ ≃ {q : ℚ // 0 < q}` and its induced `Denumerable` structure.
* `PaperLib.Logic.ArithmeticCodingDenumerable.fueterPolyaCantorPairEquiv`: Cantor's quadratic
  pairing bijection `ℕ × ℕ ≃ ℕ`.
* `PaperLib.Logic.ArithmeticCodingDenumerable.myhillCantorBernsteinEquiv`: the staged
  back-and-forth Myhill–Cantor–Bernstein bijection between denumerable types.
* `PaperLib.Logic.ArithmeticCodingDenumerable.finsetEquivNat`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.denumerableFinset`: binary bit-support coding of
  `Finset α` for a denumerable type `α`.
* `PaperLib.Logic.ArithmeticCodingDenumerable.multisetEquivNat`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.denumerableMultiset`: sorted gap-list coding of
  `Multiset α` for a denumerable type `α`.
* `PaperLib.Logic.ArithmeticCodingDenumerable.polynomialEquivNat`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePolynomial`: trimmed coefficient-list
  coding of `Polynomial R` over a denumerable semiring `R`.

## Main results

* `PaperLib.Logic.ArithmeticCodingDenumerable.calkinWilfSternBrocotPosRatEquiv_left`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.calkinWilfSternBrocotPosRatEquiv_right`: tree
  recurrences for the Calkin–Wilf enumeration.
* `PaperLib.Logic.ArithmeticCodingDenumerable.calkinWilf_newman_recurrence`: Newman's one-line
  successor recurrence `x_{n+1} = 1 / (2 ⌊x_n⌋ + 1 - x_n)`.
* `PaperLib.Logic.ArithmeticCodingDenumerable.fueterPolyaCantorPairEquiv_apply_nat`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.fueterPolyaCantorPairEquiv_apply_real`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.fueterPolyaCantorPairEquiv_symm_apply`: closed
  formulas and triangular-root inverse for Cantor's pairing.
* `PaperLib.Logic.ArithmeticCodingDenumerable.fueterPolya_uniqueness_nonneg`: Fueter–Pólya
  uniqueness for quadratic bijections `ℕ × ℕ ≃ ℕ` with nonnegative real coefficients.
* `PaperLib.Logic.ArithmeticCodingDenumerable.myhillCantorBernstein_computable`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.myhillCantorBernstein_primrec`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.myhill_isomorphism_iff`: computability, primitive
  recursiveness, and one-one predicate invariance of the effective Myhill–Cantor–Bernstein
  bijection.
* `PaperLib.Logic.ArithmeticCodingDenumerable.finsetEquivNat_apply`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.finsetEquivNat_empty`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.multisetEquivNat_zero`,
  `PaperLib.Logic.ArithmeticCodingDenumerable.polynomialEquivNat_zero`: closed-form and base-case
  coding identities for finite sets, multisets, and polynomials.

## References

* N. Calkin and H. S. Wilf, *Recounting the Rationals*, Amer. Math. Monthly 107 (2000), 360–363,
  doi:10.1080/00029890.2000.12005205.
* D. E. Knuth, C. P. Rupert, A. Smith, and R. Stong, *Recounting the Rationals, Continued: 10906*,
  Amer. Math. Monthly 110 (2003), 642–643, doi:10.2307/3647762.
* H. B. Enderton, *Elements of Set Theory*, Academic Press, 1977, ISBN 978-0-12-238440-0.
* P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  Studies in Logic and the Foundations of Mathematics, vol. 125, Elsevier, 1989,
  ISBN 978-0-444-87295-1.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic,
  Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-662-02460-7.
-/

namespace PaperLib.Logic.ArithmeticCodingDenumerable

public section

/-! ## Section 1: Calkin–Wilf / Stern–Brocot Bijection and Newman's Recurrence -/

/-- Explicit Calkin–Wilf / Stern–Brocot bijection between `ℕ` and the positive rationals. -/
noncomputable def calkinWilfSternBrocotPosRatEquiv : ℕ ≃ {q : ℚ // 0 < q} :=
  Rat.calkinWilfEquiv

/-- Explicit `Denumerable` structure on `{q : ℚ // 0 < q}` induced by the Calkin–Wilf bijection. -/
@[instance_reducible]
noncomputable def denumerablePosRat : Denumerable {q : ℚ // 0 < q} :=
  Denumerable.mk' calkinWilfSternBrocotPosRatEquiv.symm

@[simp]
theorem calkinWilfSternBrocotPosRatEquiv_zero :
    calkinWilfSternBrocotPosRatEquiv 0 = ⟨1, one_pos⟩ := by
  change Rat.calkinWilfEquiv 0 = ⟨1, one_pos⟩
  rw [Rat.calkinWilfEquiv_apply, Rat.calkinWilfEnum_zero]

/-- Numerator-denominator left-child recurrence for the Calkin–Wilf enumeration:
`x_{2m+1} = p_m / (p_m + q_m)`. -/
theorem calkinWilfSternBrocotPosRatEquiv_two_mul_add_one (m : ℕ) :
    (calkinWilfSternBrocotPosRatEquiv (2 * m + 1) : ℚ) =
      (calkinWilfSternBrocotPosRatEquiv m).1.num /
        ((calkinWilfSternBrocotPosRatEquiv m).1.num +
          (calkinWilfSternBrocotPosRatEquiv m).1.den) := by
  change (Rat.calkinWilfEquiv (2 * m + 1) : ℚ) = _
  simp only [calkinWilfSternBrocotPosRatEquiv, Rat.calkinWilfEquiv_apply]
  exact Rat.calkinWilfEnum_two_mul_add_one m

/-- Numerator-denominator right-child recurrence for the Calkin–Wilf enumeration:
`x_{2m+2} = (p_m + q_m) / q_m`. -/
theorem calkinWilfSternBrocotPosRatEquiv_two_mul_add_two (m : ℕ) :
    (calkinWilfSternBrocotPosRatEquiv (2 * m + 2) : ℚ) =
      ((calkinWilfSternBrocotPosRatEquiv m).1.num +
          (calkinWilfSternBrocotPosRatEquiv m).1.den) /
        (calkinWilfSternBrocotPosRatEquiv m).1.den := by
  change (Rat.calkinWilfEquiv (2 * m + 2) : ℚ) = _
  simp only [calkinWilfSternBrocotPosRatEquiv, Rat.calkinWilfEquiv_apply]
  exact Rat.calkinWilfEnum_two_mul_add_two m

/-- Fractional left-child recurrence for the Calkin–Wilf enumeration:
`x_{2m+1} = x_m / (1 + x_m)`. -/
theorem calkinWilfSternBrocotPosRatEquiv_left (m : ℕ) :
    (calkinWilfSternBrocotPosRatEquiv (2 * m + 1) : ℚ) =
      (calkinWilfSternBrocotPosRatEquiv m : ℚ) /
        (1 + (calkinWilfSternBrocotPosRatEquiv m : ℚ)) := by
  rw [calkinWilfSternBrocotPosRatEquiv_two_mul_add_one]
  set q := calkinWilfSternBrocotPosRatEquiv m
  set a : ℚ := (q.1.num : ℚ)
  set b : ℚ := (q.1.den : ℚ)
  have hq : (q : ℚ) = a / b := (Rat.num_div_den q.1).symm
  have hb_pos : 0 < b := Nat.cast_pos.mpr q.1.den_pos
  have ha_pos : 0 < a := (div_pos_iff_of_pos_right hb_pos).mp (hq ▸ q.2)
  rw [hq]
  have hb : b ≠ 0 := ne_of_gt hb_pos
  have hab : a + b ≠ 0 := by linarith
  field_simp; ring

/-- Fractional right-child recurrence for the Calkin–Wilf enumeration:
`x_{2m+2} = x_m + 1`. -/
theorem calkinWilfSternBrocotPosRatEquiv_right (m : ℕ) :
    (calkinWilfSternBrocotPosRatEquiv (2 * m + 2) : ℚ) =
      (calkinWilfSternBrocotPosRatEquiv m : ℚ) + 1 := by
  rw [calkinWilfSternBrocotPosRatEquiv_two_mul_add_two]
  set q := calkinWilfSternBrocotPosRatEquiv m
  set a : ℚ := (q.1.num : ℚ)
  set b : ℚ := (q.1.den : ℚ)
  have hq : (q : ℚ) = a / b := (Rat.num_div_den q.1).symm
  have hb : b ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_nz
  rw [hq]
  field_simp

@[simp]
theorem denumerablePosRat_ofNat (n : ℕ) :
    @Denumerable.ofNat {q : ℚ // 0 < q} denumerablePosRat n =
      calkinWilfSternBrocotPosRatEquiv n := by
  rfl

@[simp]
theorem denumerablePosRat_encode (q : {q : ℚ // 0 < q}) :
    @Encodable.encode {q : ℚ // 0 < q} denumerablePosRat.toEncodable q =
      calkinWilfSternBrocotPosRatEquiv.symm q := by
  rfl

/-- Newman's one-line successor recurrence for the Calkin–Wilf enumeration of positive rationals:
`x_{n+1} = 1 / (2 ⌊x_n⌋ + 1 - x_n)`. -/
theorem calkinWilf_newman_recurrence (n : ℕ) :
    (calkinWilfSternBrocotPosRatEquiv (n + 1) : ℚ) =
      1 / (2 * (⌊(calkinWilfSternBrocotPosRatEquiv n : ℚ)⌋ : ℚ) + 1 -
        (calkinWilfSternBrocotPosRatEquiv n : ℚ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · have h0 : (calkinWilfSternBrocotPosRatEquiv 0 : ℚ) = 1 := by simp
      have h1 : (calkinWilfSternBrocotPosRatEquiv 1 : ℚ) = 1 / 2 := by
        have := calkinWilfSternBrocotPosRatEquiv_left 0
        rw [h0] at this; norm_num at this ⊢; exact this
      rw [h0, h1]; norm_num
    · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : m + m + 1 = 2 * m + 1 := by omega
        have h2 : m + m + 1 + 1 = 2 * m + 2 := by omega
        rw [h2, h1, calkinWilfSternBrocotPosRatEquiv_right,
          calkinWilfSternBrocotPosRatEquiv_left]
        set x : ℚ := (calkinWilfSternBrocotPosRatEquiv m : ℚ)
        have hxpos : 0 < x := (calkinWilfSternBrocotPosRatEquiv m).2
        have hlt1 : x / (1 + x) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hfloor : ⌊x / (1 + x)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, hlt1⟩
        rw [hfloor]
        have h1x : 1 + x ≠ 0 := by linarith
        field_simp; ring
      · have h1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
        have h2 : 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 := by omega
        rw [h2, h1, calkinWilfSternBrocotPosRatEquiv_left,
          calkinWilfSternBrocotPosRatEquiv_right]
        have hih := ih m (by omega)
        set x : ℚ := (calkinWilfSternBrocotPosRatEquiv m : ℚ)
        set y : ℚ := (calkinWilfSternBrocotPosRatEquiv (m + 1) : ℚ)
        have hypos : 0 < y := (calkinWilfSternBrocotPosRatEquiv (m + 1)).2
        rw [Int.floor_add_one]
        push_cast
        have hden : 2 * (⌊x⌋ : ℚ) + 1 - x ≠ 0 := by
          intro hzero; rw [hzero, div_zero] at hih; linarith
        have hinv : 2 * (⌊x⌋ : ℚ) + 1 - x = 1 / y := by rw [hih]; field_simp
        have hstep : 2 * ((⌊x⌋ : ℚ) + 1) + 1 - (x + 1) = (2 * (⌊x⌋ : ℚ) + 1 - x) + 1 := by ring
        rw [hstep, hinv]
        have hyne : y ≠ 0 := ne_of_gt hypos
        have h1y : 1 + y ≠ 0 := by linarith
        field_simp

/-! ## Section 2: Cantor's Pairing Bijection and Fueter–Pólya Uniqueness -/

/-- Cantor's quadratic pairing bijection `ℕ × ℕ ≃ ℕ`. -/
def fueterPolyaCantorPairEquiv : ℕ × ℕ ≃ ℕ :=
  Nat.cantorEquiv

/-- Natural-number closed form for Cantor's pairing: `(x + y) * (x + y + 1) / 2 + y`. -/
theorem fueterPolyaCantorPairEquiv_apply_nat (x y : ℕ) :
    fueterPolyaCantorPairEquiv (x, y) = (x + y) * (x + y + 1) / 2 + y := by
  change Nat.cantorEquiv (x, y) = _
  rw [Nat.cantorEquiv_apply, Nat.cantorPair_eq_mul_div_two]

/-- Real-valued closed form for Cantor's pairing: `(x + y) * (x + y + 1) / 2 + y`. -/
theorem fueterPolyaCantorPairEquiv_apply_real (x y : ℕ) :
    (fueterPolyaCantorPairEquiv (x, y) : ℝ) =
      ((x : ℝ) + y) * ((x : ℝ) + y + 1) / 2 + y := by
  have htwo : 2 * fueterPolyaCantorPairEquiv (x, y) = (x + y) * (x + y + 1) + 2 * y := by
    change 2 * Nat.cantorEquiv (x, y) = _
    rw [Nat.cantorEquiv_apply, Nat.two_mul_cantorPair]
  have hreal : (2 : ℝ) * (fueterPolyaCantorPairEquiv (x, y) : ℝ) =
      ((x : ℝ) + y) * ((x : ℝ) + y + 1) + 2 * (y : ℝ) := by
    exact_mod_cast htwo
  linarith

/-- Natural-number closed form for the swapped Cantor pairing. -/
theorem fueterPolyaCantorPairEquiv_swap_apply_nat (x y : ℕ) :
    fueterPolyaCantorPairEquiv (x, y).swap = (x + y) * (x + y + 1) / 2 + x := by
  simp only [Prod.swap_prod_mk, fueterPolyaCantorPairEquiv_apply_nat, Nat.add_comm]

/-- Real-valued closed form for the swapped Cantor pairing. -/
theorem fueterPolyaCantorPairEquiv_swap_apply_real (x y : ℕ) :
    (fueterPolyaCantorPairEquiv (x, y).swap : ℝ) =
      ((x : ℝ) + y) * ((x : ℝ) + y + 1) / 2 + x := by
  simp only [Prod.swap_prod_mk, fueterPolyaCantorPairEquiv_apply_real]; ring

/-- Explicit triangular-root formula for the inverse of Cantor's pairing bijection. -/
theorem fueterPolyaCantorPairEquiv_symm_apply (z : ℕ) :
    let s := (Nat.sqrt (8 * z + 1) - 1) / 2
    fueterPolyaCantorPairEquiv.symm z =
      (s - (z - s * (s + 1) / 2), z - s * (s + 1) / 2) := by
  change Nat.cantorEquiv.symm z = _
  rw [Nat.cantorEquiv_symm_apply, Nat.cantorUnpair_def, Nat.cantorDiag_def]
  have hchoose : ∀ s : ℕ, (s + 1).choose 2 = s * (s + 1) / 2 := fun s ↦ by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  simp only [hchoose]

private theorem quad_mono {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    {x₁ y₁ x₂ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    a * (x₁ : ℝ) ^ 2 + b * (x₁ : ℝ) * (y₁ : ℝ) + c * (y₁ : ℝ) ^ 2 +
        d * (x₁ : ℝ) + e * (y₁ : ℝ) + f ≤
      a * (x₂ : ℝ) ^ 2 + b * (x₂ : ℝ) * (y₂ : ℝ) + c * (y₂ : ℝ) ^ 2 +
        d * (x₂ : ℝ) + e * (y₂ : ℝ) + f := by
  have hx' : (x₁ : ℝ) ≤ (x₂ : ℝ) := Nat.cast_le.mpr hx
  have hy' : (y₁ : ℝ) ≤ (y₂ : ℝ) := Nat.cast_le.mpr hy
  have _hx0 : (0 : ℝ) ≤ (x₁ : ℝ) := Nat.cast_nonneg x₁
  have _hy0 : (0 : ℝ) ≤ (y₁ : ℝ) := Nat.cast_nonneg y₁
  have hx2 : (x₁ : ℝ) ^ 2 ≤ (x₂ : ℝ) ^ 2 := by nlinarith
  have hy2 : (y₁ : ℝ) ^ 2 ≤ (y₂ : ℝ) ^ 2 := by nlinarith
  have hxy : (x₁ : ℝ) * (y₁ : ℝ) ≤ (x₂ : ℝ) * (y₂ : ℝ) := by nlinarith
  nlinarith

private theorem nat_eq_of_real {m n : ℕ} (h : (m : ℝ) = (n : ℝ)) : m = n :=
  Nat.cast_injective h

private theorem fueterPolya_uniqueness_nonneg_aux {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (g : ℕ × ℕ ≃ ℕ)
    (hg : ∀ x y : ℕ, (g (x, y) : ℝ) =
      a * (x : ℝ) ^ 2 + b * (x : ℝ) * (y : ℝ) + c * (y : ℝ) ^ 2 +
        d * (x : ℝ) + e * (y : ℝ) + f)
    (hf0 : f = 0) (hg00 : g (0, 0) = 0) (hg10 : g (1, 0) = 1) :
    a = 1 / 2 ∧ b = 1 ∧ c = 1 / 2 ∧ d = 1 / 2 ∧ e = 3 / 2 ∧ f = 0 ∧
      ∀ p, g p = fueterPolyaCantorPairEquiv p := by
  have hmono : ∀ {x₁ y₁ x₂ y₂ : ℕ}, x₁ ≤ x₂ → y₁ ≤ y₂ → g (x₁, y₁) ≤ g (x₂, y₂) :=
    fun hx hy ↦ Nat.cast_le.mp (by rw [hg, hg]; exact quad_mono ha hb hc hd he hx hy)
  have hne_pt : ∀ {p q : ℕ × ℕ}, p ≠ q → g p ≠ g q := fun hpq h ↦ hpq (g.injective h)
  have had : a + d = 1 := by
    have h := hg 1 0; rw [hg10, hf0] at h; norm_num at h; linarith
  have hg01 : g (0, 1) = 2 := by
    obtain ⟨⟨x, y⟩, hxy⟩ := g.surjective 2
    by_cases hy : 1 ≤ y
    · have hle : g (0, 1) ≤ 2 := (hmono (Nat.zero_le x) hy).trans_eq hxy
      have h0 : g (0, 1) ≠ 0 := fun h ↦ hne_pt (by decide) (h.trans hg00.symm)
      have h1 : g (0, 1) ≠ 1 := fun h ↦ hne_pt (by decide) (h.trans hg10.symm)
      omega
    · have hy0 : y = 0 := by omega
      have hx2 : 2 ≤ x := by
        by_contra hlt
        rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
        · rw [hy0, hg00] at hxy; omega
        · rw [hy0, hg10] at hxy; omega
      have hle : (g (2, 0) : ℝ) ≤ 2 := by
        exact_mod_cast (hmono hx2 (Nat.zero_le y)).trans_eq hxy
      have h20 := hg 2 0; rw [hf0] at h20; norm_num at h20
      have ha0 : a = 0 := by linarith
      have hd1 : d = 1 := by linarith
      have hlin : ∀ k : ℕ, g (k, 0) = k := fun k ↦ by
        have hk := hg k 0; rw [ha0, hd1, hf0] at hk; norm_num at hk; exact hk
      have hinj := g.injective (hlin (g (0, 1))); simp at hinj
  have hce : c + e = 2 := by
    have h := hg 0 1; rw [hg01, hf0] at h; norm_num at h; linarith
  have hg20_ge : 3 ≤ g (2, 0) := by
    have h0 : g (2, 0) ≠ 0 := fun h ↦ hne_pt (by decide) (h.trans hg00.symm)
    have h1 : g (2, 0) ≠ 1 := fun h ↦ hne_pt (by decide) (h.trans hg10.symm)
    have h2 : g (2, 0) ≠ 2 := fun h ↦ hne_pt (by decide) (h.trans hg01.symm)
    omega
  have hg20_eq : (g (2, 0) : ℝ) = 2 * a + 2 := by
    have h := hg 2 0; rw [hf0] at h; norm_num at h; linarith
  have hg02_eq : (g (0, 2) : ℝ) = 2 * c + 4 := by
    have h := hg 0 2; rw [hf0] at h; norm_num at h; linarith
  have hg11_eq : (g (1, 1) : ℝ) = b + 3 := by
    have h := hg 1 1; rw [hf0] at h; norm_num at h; linarith
  set na : ℕ := g (2, 0) - 2
  set nc : ℕ := g (0, 2) - 4
  set nb : ℕ := g (1, 1) - 3
  have hna_real : 2 * a = (na : ℝ) := by
    have : (na : ℝ) = (g (2, 0) : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    linarith
  have hna_le : na ≤ 2 := by exact_mod_cast (show (na : ℝ) ≤ 2 by linarith)
  have hnc_ge : 4 ≤ g (0, 2) := by exact_mod_cast (show (4 : ℝ) ≤ (g (0, 2) : ℝ) by linarith)
  have hnc_real : 2 * c = (nc : ℝ) := by
    have : (nc : ℝ) = (g (0, 2) : ℝ) - 4 := by rw [Nat.cast_sub hnc_ge]; norm_num
    linarith
  have hnb_ge : 3 ≤ g (1, 1) := by exact_mod_cast (show (3 : ℝ) ≤ (g (1, 1) : ℝ) by linarith)
  have hnb_real : b = (nb : ℝ) := by
    have : (nb : ℝ) = (g (1, 1) : ℝ) - 3 := by rw [Nat.cast_sub hnb_ge]; norm_num
    linarith
  have hnc_ne0 : nc ≠ 0 := by
    intro hnc0
    have hc0 : c = 0 := by rw [hnc0] at hnc_real; norm_num at hnc_real; linarith
    have he2 : e = 2 := by linarith
    have hy_lin : ∀ y : ℕ, g (0, y) = 2 * y := fun y ↦ by
      have h := hg 0 y; rw [hc0, he2, hf0] at h; norm_num at h
      exact nat_eq_of_real (by push_cast; linarith)
    rcases (show na = 1 ∨ na = 2 by omega) with hna1 | hna2
    · have ha_v : a = 1 / 2 := by rw [hna1] at hna_real; norm_num at hna_real; linarith
      have hd_v : d = 1 / 2 := by linarith
      have h30 : g (3, 0) = 6 := nat_eq_of_real (by
        have h := hg 3 0; rw [ha_v, hd_v, hf0] at h; norm_num at h ⊢; linarith)
      exact absurd (h30.trans (hy_lin 3).symm) (hne_pt (by decide))
    · have ha_v : a = 1 := by rw [hna2] at hna_real; norm_num at hna_real; linarith
      have hd_v : d = 0 := by linarith
      have h20 : g (2, 0) = 4 := nat_eq_of_real (by
        have h := hg 2 0; rw [ha_v, hd_v, hf0] at h; norm_num at h ⊢; linarith)
      exact absurd (h20.trans (hy_lin 2).symm) (hne_pt (by decide))
  have hnb_ne0 : nb ≠ 0 := by
    intro hnb0
    have hb0 : b = 0 := by rw [hnb0] at hnb_real; norm_num at hnb_real; linarith
    rcases (show na = 1 ∨ na = 2 by omega) with hna1 | hna2
    · have ha_v : a = 1 / 2 := by rw [hna1] at hna_real; norm_num at hna_real; linarith
      have h20 : g (2, 0) = 3 := nat_eq_of_real (by rw [hg20_eq, ha_v]; norm_num)
      have h11 : g (1, 1) = 3 := nat_eq_of_real (by rw [hg11_eq, hb0]; norm_num)
      exact absurd (h20.trans h11.symm) (hne_pt (by decide))
    · have ha_v : a = 1 := by rw [hna2] at hna_real; norm_num at hna_real; linarith
      have hd_v : d = 0 := by linarith
      rcases (show nc = 1 ∨ nc = 2 ∨ 3 ≤ nc by omega) with hnc1 | hnc2 | hnc34
      · have hc_v : c = 1 / 2 := by rw [hnc1] at hnc_real; norm_num at hnc_real; linarith
        have he_v : e = 3 / 2 := by linarith
        have h21 : g (2, 1) = 6 := nat_eq_of_real (by
          have h := hg 2 1; rw [ha_v, hb0, hc_v, hd_v, he_v, hf0] at h; norm_num at h ⊢; linarith)
        have h12 : g (1, 2) = 6 := nat_eq_of_real (by
          have h := hg 1 2; rw [ha_v, hb0, hc_v, hd_v, he_v, hf0] at h; norm_num at h ⊢; linarith)
        exact absurd (h21.trans h12.symm) (hne_pt (by decide))
      · have hc_v : c = 1 := by rw [hnc2] at hnc_real; norm_num at hnc_real; linarith
        have he_v : e = 1 := by linarith
        have h21 : g (2, 1) = 6 := nat_eq_of_real (by
          have h := hg 2 1; rw [ha_v, hb0, hc_v, hd_v, he_v, hf0] at h; norm_num at h ⊢; linarith)
        have h02 : g (0, 2) = 6 := nat_eq_of_real (by rw [hg02_eq, hc_v]; norm_num)
        exact absurd (h21.trans h02.symm) (hne_pt (by decide))
      · obtain ⟨⟨x, y⟩, hxy⟩ := g.surjective 5
        have hc_ge32 : (3 : ℝ) / 2 ≤ c := by
          have : (3 : ℝ) ≤ (nc : ℝ) := by exact_mod_cast hnc34
          linarith
        have hx_lt : x < 3 := by
          by_contra hge
          have hle : (g (3, 0) : ℝ) ≤ 5 := by
            exact_mod_cast (hmono (by omega) (Nat.zero_le y)).trans_eq hxy
          have h30 := hg 3 0; rw [ha_v, hd_v, hf0] at h30; norm_num at h30; linarith
        have hy_lt : y < 2 := by
          by_contra hge
          have hle : (g (0, 2) : ℝ) ≤ 5 := by
            exact_mod_cast (hmono (Nat.zero_le x) (by omega)).trans_eq hxy
          linarith
        have hxy_r := hg x y; rw [hxy, ha_v, hb0, hd_v, hf0] at hxy_r
        interval_cases x <;> interval_cases y <;> norm_num at hxy_r <;> linarith
  have hb_ge1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ (nb : ℝ) := by exact_mod_cast (show 1 ≤ nb by omega)
    linarith
  have hc_ge : 1 / 2 ≤ c := by
    have : (1 : ℝ) ≤ (nc : ℝ) := by exact_mod_cast (show 1 ≤ nc by omega)
    linarith
  have hna1 : na = 1 := by
    by_contra hne
    have hna2 : na = 2 := by omega
    have ha_v : a = 1 := by rw [hna2] at hna_real; norm_num at hna_real; linarith
    have hd_v : d = 0 := by linarith
    obtain ⟨⟨x, y⟩, hxy⟩ := g.surjective 3
    have hx_lt : x < 2 := by
      by_contra hge
      have hle : (g (2, 0) : ℝ) ≤ 3 := by
        exact_mod_cast (hmono (by omega) (Nat.zero_le y)).trans_eq hxy
      linarith
    have hy_lt : y < 2 := by
      by_contra hge
      have hle : (g (0, 2) : ℝ) ≤ 3 := by
        exact_mod_cast (hmono (Nat.zero_le x) (by omega)).trans_eq hxy
      linarith
    have hxy_r := hg x y; rw [hxy, ha_v, hd_v, hf0] at hxy_r
    interval_cases x <;> interval_cases y <;> norm_num at hxy_r <;> linarith
  have ha_v : a = 1 / 2 := by rw [hna1] at hna_real; norm_num at hna_real; linarith
  have hd_v : d = 1 / 2 := by linarith
  have hb_v : b = 1 := by
    obtain ⟨⟨x, y⟩, hxy⟩ := g.surjective 4
    have hx_lt : x < 3 := by
      by_contra hge
      have hle : (g (3, 0) : ℝ) ≤ 4 := by
        exact_mod_cast (hmono (by omega) (Nat.zero_le y)).trans_eq hxy
      have h30 := hg 3 0; rw [ha_v, hd_v, hf0] at h30; norm_num at h30; linarith
    have hy_lt : y < 2 := by
      by_contra hge
      have hle : (g (0, 2) : ℝ) ≤ 4 := by
        exact_mod_cast (hmono (Nat.zero_le x) (by omega)).trans_eq hxy
      linarith
    have hxy_r := hg x y; rw [hxy, ha_v, hd_v, hf0] at hxy_r
    interval_cases x <;> interval_cases y <;> norm_num at hxy_r <;> linarith
  have hc_v : c = 1 / 2 := by
    obtain ⟨⟨x, y⟩, hxy⟩ := g.surjective 5
    have hx_lt : x < 3 := by
      by_contra hge
      have hle : (g (3, 0) : ℝ) ≤ 5 := by
        exact_mod_cast (hmono (by omega) (Nat.zero_le y)).trans_eq hxy
      have h30 := hg 3 0; rw [ha_v, hd_v, hf0] at h30; norm_num at h30; linarith
    have hy_lt : y < 3 := by
      by_contra hge
      have hle : (g (0, 3) : ℝ) ≤ 5 := by
        exact_mod_cast (hmono (Nat.zero_le x) (by omega)).trans_eq hxy
      have h03 := hg 0 3; rw [hf0] at h03; norm_num at h03; linarith
    have hxy_r := hg x y; rw [hxy, ha_v, hb_v, hd_v, hf0] at hxy_r
    interval_cases x <;> interval_cases y <;> norm_num at hxy_r <;> linarith
  have he_v : e = 3 / 2 := by linarith
  refine ⟨ha_v, hb_v, hc_v, hd_v, he_v, hf0, fun ⟨x, y⟩ ↦ nat_eq_of_real ?_⟩
  rw [hg x y, fueterPolyaCantorPairEquiv_apply_real, ha_v, hb_v, hc_v, hd_v, he_v, hf0]; ring

/-- **Fueter–Pólya uniqueness (nonnegative coefficients)**: any bijection `g : ℕ × ℕ ≃ ℕ`
represented by a quadratic polynomial with nonnegative real coefficients must be either Cantor's
pairing bijection or its swapped twin. -/
theorem fueterPolya_uniqueness_nonneg {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (g : ℕ × ℕ ≃ ℕ)
    (hg : ∀ x y : ℕ, (g (x, y) : ℝ) =
      a * (x : ℝ) ^ 2 + b * (x : ℝ) * (y : ℝ) + c * (y : ℝ) ^ 2 +
        d * (x : ℝ) + e * (y : ℝ) + f) :
    (a = 1 / 2 ∧ b = 1 ∧ c = 1 / 2 ∧ d = 1 / 2 ∧ e = 3 / 2 ∧ f = 0 ∧
      ∀ p, g p = fueterPolyaCantorPairEquiv p) ∨
    (a = 1 / 2 ∧ b = 1 ∧ c = 1 / 2 ∧ d = 3 / 2 ∧ e = 1 / 2 ∧ f = 0 ∧
      ∀ p, g p = fueterPolyaCantorPairEquiv p.swap) := by
  have hmono : ∀ {x₁ y₁ x₂ y₂ : ℕ}, x₁ ≤ x₂ → y₁ ≤ y₂ → g (x₁, y₁) ≤ g (x₂, y₂) :=
    fun hx hy ↦ Nat.cast_le.mp (by rw [hg, hg]; exact quad_mono ha hb hc hd he hx hy)
  have hf0 : f = 0 := by
    obtain ⟨⟨x, y⟩, hxy⟩ := g.surjective 0
    have h0 := hg x y; rw [hxy] at h0; simp only [Nat.cast_zero] at h0
    have hnn : 0 ≤ a * (x : ℝ) ^ 2 + b * (x : ℝ) * (y : ℝ) + c * (y : ℝ) ^ 2 +
        d * (x : ℝ) + e * (y : ℝ) := by positivity
    linarith
  have hg00 : g (0, 0) = 0 := nat_eq_of_real (by
    have h := hg 0 0; rw [hf0] at h; norm_num at h ⊢; exact h)
  have h1_cases : g (1, 0) = 1 ∨ g (0, 1) = 1 := by
    obtain ⟨⟨x, y⟩, hxy⟩ := g.surjective 1
    by_cases hx : 1 ≤ x
    · left
      have hle : g (1, 0) ≤ 1 := (hmono hx (Nat.zero_le y)).trans_eq hxy
      have hne : g (1, 0) ≠ 0 := fun h ↦ by
        have := g.injective (h.trans hg00.symm); simp at this
      omega
    · right
      have hy : 1 ≤ y := by
        by_contra hlt
        have hx0 : x = 0 := by omega
        have hy0 : y = 0 := by omega
        rw [hx0, hy0, hg00] at hxy; omega
      have hle : g (0, 1) ≤ 1 := (hmono (Nat.zero_le x) hy).trans_eq hxy
      have hne : g (0, 1) ≠ 0 := fun h ↦ by
        have := g.injective (h.trans hg00.symm); simp at this
      omega
  rcases h1_cases with hg10 | hg01
  · exact Or.inl (fueterPolya_uniqueness_nonneg_aux ha hb hc hd he g hg hf0 hg00 hg10)
  · right
    let g' : ℕ × ℕ ≃ ℕ := (Equiv.prodComm ℕ ℕ).trans g
    have hg' : ∀ x y : ℕ, (g' (x, y) : ℝ) =
        c * (x : ℝ) ^ 2 + b * (x : ℝ) * (y : ℝ) + a * (y : ℝ) ^ 2 +
          e * (x : ℝ) + d * (y : ℝ) + f := fun x y ↦ by
      change (g (y, x) : ℝ) = _; rw [hg y x]; ring
    obtain ⟨hc', hb', ha', he', hd', hf', hfeq⟩ :=
      fueterPolya_uniqueness_nonneg_aux hc hb ha he hd g' hg' hf0 hg00 hg01
    refine ⟨ha', hb', hc', hd', he', hf', fun p ↦ ?_⟩
    simpa [g', Equiv.trans_apply, Equiv.prodComm_apply] using hfeq p.swap

/-! ## Section 3: Effective Myhill–Cantor–Bernstein Bijection -/

/-- Effective Myhill–Cantor–Bernstein bijection constructed by conjugating `Equiv.myhillNat`
across denumerable types `α` and `β`. -/
def myhillCantorBernsteinEquiv {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) : α ≃ β :=
  let eα := Denumerable.eqv α
  let eβ := Denumerable.eqv β
  let f₀ : ℕ → ℕ := fun n ↦ eβ (f (eα.symm n))
  let g₀ : ℕ → ℕ := fun m ↦ eα (g (eβ.symm m))
  have hf₀ : Function.Injective f₀ := eβ.injective.comp (hf.comp eα.symm.injective)
  have hg₀ : Function.Injective g₀ := eα.injective.comp (hg.comp eβ.symm.injective)
  (eα.trans (Equiv.myhillNat hf₀ hg₀)).trans eβ.symm

/-- If `f` and `g` are computable injections between denumerable types, then both
`myhillCantorBernsteinEquiv hf hg` and its inverse are computable. -/
theorem myhillCantorBernstein_computable {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfc : Computable f) (hgc : Computable g) :
    Computable (myhillCantorBernsteinEquiv hf hg) ∧
      Computable (myhillCantorBernsteinEquiv hf hg).symm := by
  let eα := Denumerable.eqv α
  let eβ := Denumerable.eqv β
  let f₀ : ℕ → ℕ := fun n ↦ eβ (f (eα.symm n))
  let g₀ : ℕ → ℕ := fun m ↦ eα (g (eβ.symm m))
  have hf₀_inj : Function.Injective f₀ := eβ.injective.comp (hf.comp eα.symm.injective)
  have hg₀_inj : Function.Injective g₀ := eα.injective.comp (hg.comp eβ.symm.injective)
  have hf₀ : Computable f₀ := Computable.encode.comp (hfc.comp (Computable.ofNat α))
  have hg₀ : Computable g₀ := Computable.encode.comp (hgc.comp (Computable.ofNat β))
  have hm := Equiv.computable_myhillNat hf₀_inj hg₀_inj hf₀ hg₀
  exact ⟨(Computable.ofNat β).comp (hm.1.comp Computable.encode),
    (Computable.ofNat α).comp (hm.2.comp Computable.encode)⟩

/-- If `f` and `g` are primitive recursive injections between denumerable types, then both
`myhillCantorBernsteinEquiv hf hg` and its inverse are primitive recursive. -/
theorem myhillCantorBernstein_primrec {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfp : Primrec f) (hgp : Primrec g) :
    Primrec (myhillCantorBernsteinEquiv hf hg) ∧
      Primrec (myhillCantorBernsteinEquiv hf hg).symm := by
  let eα := Denumerable.eqv α
  let eβ := Denumerable.eqv β
  let f₀ : ℕ → ℕ := fun n ↦ eβ (f (eα.symm n))
  let g₀ : ℕ → ℕ := fun m ↦ eα (g (eβ.symm m))
  have hf₀_inj : Function.Injective f₀ := eβ.injective.comp (hf.comp eα.symm.injective)
  have hg₀_inj : Function.Injective g₀ := eα.injective.comp (hg.comp eβ.symm.injective)
  have hf₀ : Primrec f₀ := Primrec.encode.comp (hfp.comp (Primrec.ofNat α))
  have hg₀ : Primrec g₀ := Primrec.encode.comp (hgp.comp (Primrec.ofNat β))
  have hm := Equiv.primrec_myhillNat hf₀_inj hg₀_inj hf₀ hg₀
  exact ⟨(Primrec.ofNat β).comp (hm.1.comp Primrec.encode),
    (Primrec.ofNat α).comp (hm.2.comp Primrec.encode)⟩

/-- **Myhill isomorphism theorem**: if `f` and `g` are one-one reductions between predicates `P`
and `Q`, then `myhillCantorBernsteinEquiv hf hg` preserves the predicates pointwise. -/
theorem myhill_isomorphism_iff {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g)
    {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ a, P a ↔ Q (f a)) (hQP : ∀ b, Q b ↔ P (g b)) (a : α) :
    P a ↔ Q (myhillCantorBernsteinEquiv hf hg a) := by
  let eα := Denumerable.eqv α
  let eβ := Denumerable.eqv β
  let f₀ : ℕ → ℕ := fun n ↦ eβ (f (eα.symm n))
  let g₀ : ℕ → ℕ := fun m ↦ eα (g (eβ.symm m))
  have hf₀ : Function.Injective f₀ := eβ.injective.comp (hf.comp eα.symm.injective)
  have hg₀ : Function.Injective g₀ := eα.injective.comp (hg.comp eβ.symm.injective)
  let P₀ : ℕ → Prop := fun n ↦ P (eα.symm n)
  let Q₀ : ℕ → Prop := fun m ↦ Q (eβ.symm m)
  have hP₀Q₀ : ∀ n, P₀ n ↔ Q₀ (f₀ n) := fun n ↦ by
    simp only [P₀, Q₀, f₀, Equiv.symm_apply_apply]; exact hPQ (eα.symm n)
  have hQ₀P₀ : ∀ m, Q₀ m ↔ P₀ (g₀ m) := fun m ↦ by
    simp only [P₀, Q₀, g₀, Equiv.symm_apply_apply]; exact hQP (eβ.symm m)
  simpa [myhillCantorBernsteinEquiv, P₀, Q₀, eα, eβ, f₀, g₀] using
    Equiv.myhillNat_iff hf₀ hg₀ hP₀Q₀ hQ₀P₀ (eα a)

/-! ## Section 4: Constructive Enumerations of `Finset`, `Multiset`, and `Polynomial` -/

private def finsetMapEquiv {α β : Type*} (e : α ≃ β) : Finset α ≃ Finset β where
  toFun s := s.map e.toEmbedding
  invFun t := t.map e.symm.toEmbedding
  left_inv s := by ext a; simp
  right_inv t := by ext b; simp

private def finsetNatEquivNat : Finset ℕ ≃ ℕ where
  toFun s := ∑ k ∈ s, 2 ^ k
  invFun n := n.bitSupport
  left_inv s := Nat.bitSupport_sum_two_pow s
  right_inv n := Nat.sum_two_pow_bitSupport n

/-- Constructive bijection `Finset α ≃ ℕ` for any denumerable type `α`, defined via the binary
bit-support sum `s ↦ ∑ a ∈ s, 2 ^ (Encodable.encode a)`. -/
def finsetEquivNat {α : Type*} [Denumerable α] : Finset α ≃ ℕ :=
  (finsetMapEquiv (Denumerable.eqv α)).trans finsetNatEquivNat

/-- Explicit `Denumerable` structure on `Finset α` induced by `finsetEquivNat`. -/
@[instance_reducible]
def denumerableFinset {α : Type*} [Denumerable α] : Denumerable (Finset α) :=
  Denumerable.mk' finsetEquivNat

/-- Closed-form binary bit-support sum for `finsetEquivNat`. -/
theorem finsetEquivNat_apply {α : Type*} [Denumerable α] (s : Finset α) :
    finsetEquivNat s = ∑ a ∈ s, 2 ^ (Encodable.encode a) := by
  simp [finsetEquivNat, finsetMapEquiv, finsetNatEquivNat]; rfl

@[simp]
theorem finsetEquivNat_empty {α : Type*} [Denumerable α] :
    finsetEquivNat (∅ : Finset α) = 0 := by
  simp [finsetEquivNat_apply]

@[simp]
theorem denumerableFinset_encode {α : Type*} [Denumerable α] (s : Finset α) :
    @Encodable.encode (Finset α) denumerableFinset.toEncodable s = finsetEquivNat s := by
  rfl

private def listNatToNat : List ℕ → ℕ
  | [] => 0
  | a :: t => Nat.cantorPair a (listNatToNat t) + 1

private def natToListNat : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let p := Nat.cantorUnpair n
    p.1 :: natToListNat p.2
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.cantorUnpair_right_le n)

private theorem natToListNat_listNatToNat (l : List ℕ) : natToListNat (listNatToNat l) = l := by
  induction l with
  | nil => simp [listNatToNat, natToListNat]
  | cons a t ih =>
    simp only [listNatToNat]; rw [natToListNat]; simp [Nat.cantorUnpair_cantorPair, ih]

private theorem listNatToNat_natToListNat (n : ℕ) : listNatToNat (natToListNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp [natToListNat, listNatToNat]
    · rw [natToListNat]; simp only [listNatToNat]
      rw [ih _ (Nat.lt_succ_of_le (Nat.cantorUnpair_right_le m)), Nat.cantorPair_cantorUnpair]

private def listNatEquivNat : List ℕ ≃ ℕ :=
  ⟨listNatToNat, natToListNat, natToListNat_listNatToNat, listNatToNat_natToListNat⟩

private def toGaps : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, a :: t => (a - prev) :: toGaps a t

private def ofGaps : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, d :: t => (prev + d) :: ofGaps (prev + d) t

private theorem toGaps_ofGaps (prev : ℕ) (l : List ℕ) : toGaps prev (ofGaps prev l) = l := by
  induction l generalizing prev with
  | nil => rfl
  | cons d t ih => simp [ofGaps, toGaps, ih]

private theorem ofGaps_toGaps (prev : ℕ) (l : List ℕ) (hs : l.Pairwise (· ≤ ·))
    (hge : ∀ x ∈ l, prev ≤ x) : ofGaps prev (toGaps prev l) = l := by
  induction l generalizing prev with
  | nil => rfl
  | cons a t ih =>
    rw [List.pairwise_cons] at hs
    simp only [toGaps, ofGaps, Nat.add_sub_of_le (hge a (List.mem_cons_self ..))]
    exact congrArg (a :: ·) (ih a hs.2 hs.1)

private theorem ofGaps_ge (prev : ℕ) (l : List ℕ) : ∀ x ∈ ofGaps prev l, prev ≤ x := by
  induction l generalizing prev with
  | nil => intro _ hx; cases hx
  | cons d t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · omega
    · exact le_trans (by omega) (ih (prev + d) x ht)

private theorem ofGaps_pairwise (prev : ℕ) (l : List ℕ) : (ofGaps prev l).Pairwise (· ≤ ·) := by
  induction l generalizing prev with
  | nil => exact List.Pairwise.nil
  | cons d t ih => rw [ofGaps, List.pairwise_cons]; exact ⟨ofGaps_ge (prev + d) t, ih (prev + d)⟩

private def multisetNatEquivListNat : Multiset ℕ ≃ List ℕ where
  toFun m := toGaps 0 (m.sort (· ≤ ·))
  invFun l := (ofGaps 0 l : Multiset ℕ)
  left_inv m := by
    dsimp only
    rw [ofGaps_toGaps 0 _ (m.pairwise_sort (· ≤ ·)) (fun _ _ ↦ Nat.zero_le _), Multiset.sort_eq]
  right_inv l := by
    dsimp only
    rw [Multiset.coe_sort, List.mergeSort_of_pairwise (by simpa using ofGaps_pairwise 0 l),
      toGaps_ofGaps]

private def multisetMapEquiv {α β : Type*} (e : α ≃ β) : Multiset α ≃ Multiset β where
  toFun s := s.map e
  invFun t := t.map e.symm
  left_inv s := by simp [Multiset.map_map]
  right_inv t := by simp [Multiset.map_map]

/-- Constructive bijection `Multiset α ≃ ℕ` for any denumerable type `α`, defined by sorting the
encoded multiset, taking successive gaps, and applying Cantor list coding. -/
def multisetEquivNat {α : Type*} [Denumerable α] : Multiset α ≃ ℕ :=
  ((multisetMapEquiv (Denumerable.eqv α)).trans multisetNatEquivListNat).trans listNatEquivNat

/-- Explicit `Denumerable` structure on `Multiset α` induced by `multisetEquivNat`. -/
@[instance_reducible]
def denumerableMultiset {α : Type*} [Denumerable α] : Denumerable (Multiset α) :=
  Denumerable.mk' multisetEquivNat

@[simp]
theorem multisetEquivNat_zero {α : Type*} [Denumerable α] :
    multisetEquivNat (0 : Multiset α) = 0 := by
  simp [multisetEquivNat, multisetMapEquiv, multisetNatEquivListNat, listNatEquivNat,
    toGaps, listNatToNat]

@[simp]
theorem denumerableMultiset_encode {α : Type*} [Denumerable α] (s : Multiset α) :
    @Encodable.encode (Multiset α) denumerableMultiset.toEncodable s = multisetEquivNat s := by
  rfl

private def zeroPreservingEquiv (R : Type*) [Zero R] [Denumerable R] : R ≃ ℕ :=
  (Denumerable.eqv R).trans (Equiv.swap (Denumerable.eqv R 0) 0)

private theorem zeroPreservingEquiv_zero (R : Type*) [Zero R] [Denumerable R] :
    zeroPreservingEquiv R 0 = 0 := by simp [zeroPreservingEquiv]

private noncomputable def polyToTrimmed {R : Type*} [Semiring R] [DecidableEq R]
    (p : Polynomial R) : {l : List R // l.getLast? ≠ some 0} :=
  if hp : p = 0 then ⟨[], by simp⟩
  else
    ⟨(List.range (p.natDegree + 1)).map (fun i ↦ p.coeff i), by
      have hne : ((List.range (p.natDegree + 1)).map (fun i ↦ p.coeff i)) ≠ [] := by simp
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      simp [Polynomial.leadingCoeff_ne_zero.mpr hp]⟩

private noncomputable def trimmedToPoly {R : Type*} [Semiring R] (l : List R) : Polynomial R :=
  ∑ i ∈ Finset.range l.length, Polynomial.monomial i (l.getD i 0)

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ih => simp [Finset.sum_insert ha]

private theorem coeff_trimmedToPoly {R : Type*} [Semiring R] (l : List R) (i : ℕ) :
    (trimmedToPoly l).coeff i = l.getD i 0 := by
  classical
  rw [trimmedToPoly, coeff_finset_sum]
  by_cases hi : i < l.length
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
    · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
  · rw [Finset.sum_eq_zero]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    · intro j hj; rw [Finset.mem_range] at hj
      have hji : j ≠ i := by omega
      simp [Polynomial.coeff_monomial, hji]

private noncomputable def polyEquivTrimmed {R : Type*} [Semiring R] [DecidableEq R] :
    Polynomial R ≃ {l : List R // l.getLast? ≠ some 0} where
  toFun := polyToTrimmed
  invFun l := trimmedToPoly l.1
  left_inv p := by
    dsimp only [polyToTrimmed]
    split_ifs with hp
    · subst hp; simp [trimmedToPoly]
    · ext i; rw [coeff_trimmedToPoly]
      by_cases hi : i < p.natDegree + 1
      · simp [List.getD_eq_getElem?_getD, hi]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  right_inv := fun ⟨l, hl⟩ ↦ by
    apply Subtype.ext; dsimp only
    rcases l.eq_nil_or_concat with rfl | ⟨front, last, rfl⟩
    · simp [trimmedToPoly, polyToTrimmed]
    · have hlast0 : last ≠ 0 := by simpa [List.getLast?_concat] using hl
      set p := trimmedToPoly (front ++ [last])
      have hp_coeff : ∀ i, p.coeff i = (front ++ [last]).getD i 0 := coeff_trimmedToPoly _
      have hp_top : p.coeff front.length = last := by
        rw [hp_coeff]; simp [List.getD_eq_getElem?_getD]
      have hp_ne : p ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.coeff_zero] at hp_top; exact hlast0 hp_top.symm
      have hp_deg : p.natDegree = front.length := le_antisymm
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
          rw [hp_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hp_top]; exact hlast0))
      rw [List.concat_eq_append]
      change (polyToTrimmed p).1 = front ++ [last]
      simp only [polyToTrimmed, hp_ne, ↓reduceDIte]
      rw [hp_deg]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        rw [hp_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

private def trimmedNatEquivNat : {l : List ℕ // l.getLast? ≠ some 0} ≃ ℕ where
  toFun l := match l.1.reverse with
    | [] => 0
    | last :: revFront => Nat.cantorPair (listNatToNat revFront.reverse) (last - 1) + 1
  invFun
    | 0 => ⟨[], by simp⟩
    | n + 1 => ⟨natToListNat (Nat.cantorUnpair n).1 ++ [(Nat.cantorUnpair n).2 + 1], by simp⟩
  left_inv := fun ⟨l, hl⟩ ↦ by
    apply Subtype.ext; dsimp only
    cases hrev : l.reverse with
    | nil => obtain rfl : l = [] := List.reverse_eq_nil_iff.mp hrev; rfl
    | cons last revFront =>
      have hl_eq : l = revFront.reverse ++ [last] := by simpa using congrArg List.reverse hrev
      have hlast0 : last ≠ 0 := by rw [hl_eq] at hl; simpa using hl
      simp only [Nat.cantorUnpair_cantorPair, natToListNat_listNatToNat]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ last), ← hl_eq]
  right_inv n := by
    rcases n with _ | m
    · rfl
    · dsimp only
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      simp [listNatToNat_natToListNat, Nat.cantorPair_cantorUnpair]

private theorem getLast?_map_ne_zero {α β : Type*} [Zero α] [Zero β] (e : α ≃ β) (he : e 0 = 0)
    {l : List α} (hl : l.getLast? ≠ some 0) : (l.map e).getLast? ≠ some 0 := by
  rw [List.getLast?_map]
  cases h : l.getLast? with
  | none => simp
  | some a =>
    rw [h] at hl; simp only [Option.map_some, ne_eq, Option.some.injEq] at hl ⊢
    exact fun h0 ↦ hl (e.injective (h0.trans he.symm))

private def trimmedMapEquiv {R : Type*} [Zero R] [Denumerable R] :
    {l : List R // l.getLast? ≠ some 0} ≃ {l : List ℕ // l.getLast? ≠ some 0} where
  toFun l := ⟨l.1.map (zeroPreservingEquiv R),
    getLast?_map_ne_zero (zeroPreservingEquiv R) (zeroPreservingEquiv_zero R) l.2⟩
  invFun l := ⟨l.1.map (zeroPreservingEquiv R).symm,
    getLast?_map_ne_zero (zeroPreservingEquiv R).symm
      ((zeroPreservingEquiv R).symm_apply_eq.mpr (zeroPreservingEquiv_zero R).symm) l.2⟩
  left_inv l := Subtype.ext (by simp [List.map_map])
  right_inv l := Subtype.ext (by simp [List.map_map])

/-- Constructive bijection `Polynomial R ≃ ℕ` for any denumerable semiring `R` with decidable
equality, via trimmed coefficient lists with nonzero leading term. -/
noncomputable def polynomialEquivNat {R : Type*} [Semiring R] [DecidableEq R] [Denumerable R] :
    Polynomial R ≃ ℕ :=
  (polyEquivTrimmed.trans trimmedMapEquiv).trans trimmedNatEquivNat

/-- Explicit `Denumerable` structure on `Polynomial R` induced by `polynomialEquivNat`. -/
@[instance_reducible]
noncomputable def denumerablePolynomial {R : Type*} [Semiring R] [DecidableEq R] [Denumerable R] :
    Denumerable (Polynomial R) :=
  Denumerable.mk' polynomialEquivNat

@[simp]
theorem polynomialEquivNat_zero {R : Type*} [Semiring R] [DecidableEq R] [Denumerable R] :
    polynomialEquivNat (0 : Polynomial R) = 0 := by
  simp [polynomialEquivNat, polyEquivTrimmed, polyToTrimmed, trimmedMapEquiv, trimmedNatEquivNat]

@[simp]
theorem denumerablePolynomial_encode {R : Type*} [Semiring R] [DecidableEq R] [Denumerable R]
    (p : Polynomial R) :
    @Encodable.encode (Polynomial R) denumerablePolynomial.toEncodable p =
      polynomialEquivNat p := by
  rfl

/-! ## Section 5: Non-Vacuity Witnesses -/

/-- Concrete witness for the Calkin–Wilf enumeration and Newman's recurrence on initial values. -/
private theorem calkinWilf_witness :
    (calkinWilfSternBrocotPosRatEquiv 0 : ℚ) = 1 ∧
      (calkinWilfSternBrocotPosRatEquiv 1 : ℚ) = 1 / 2 ∧
      (calkinWilfSternBrocotPosRatEquiv 2 : ℚ) = 2 ∧
      (calkinWilfSternBrocotPosRatEquiv 3 : ℚ) = 1 / 3 ∧
      (calkinWilfSternBrocotPosRatEquiv 4 : ℚ) = 3 / 2 := by
  have h0 : (calkinWilfSternBrocotPosRatEquiv 0 : ℚ) = 1 := by simp
  have h1 : (calkinWilfSternBrocotPosRatEquiv 1 : ℚ) = 1 / 2 := by
    have h := calkinWilfSternBrocotPosRatEquiv_left 0
    rw [h0] at h; norm_num at h ⊢; exact h
  have h2 : (calkinWilfSternBrocotPosRatEquiv 2 : ℚ) = 2 := by
    have h := calkinWilfSternBrocotPosRatEquiv_right 0
    rw [h0] at h; norm_num at h ⊢; exact h
  have h3 : (calkinWilfSternBrocotPosRatEquiv 3 : ℚ) = 1 / 3 := by
    have h := calkinWilfSternBrocotPosRatEquiv_left 1
    rw [h1] at h; norm_num at h ⊢; exact h
  have h4 : (calkinWilfSternBrocotPosRatEquiv 4 : ℚ) = 3 / 2 := by
    have h := calkinWilfSternBrocotPosRatEquiv_right 1
    rw [h1] at h; norm_num at h ⊢; exact h
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Concrete witness instantiating `fueterPolya_uniqueness_nonneg` on Cantor's pairing. -/
private theorem fueterPolya_witness :
    fueterPolyaCantorPairEquiv (2, 1) = 7 ∧
      fueterPolyaCantorPairEquiv.symm 7 = (2, 1) ∧
      ∃ g : ℕ × ℕ ≃ ℕ,
        ∀ x y : ℕ, (g (x, y) : ℝ) =
          (1 / 2 : ℝ) * (x : ℝ) ^ 2 + 1 * (x : ℝ) * (y : ℝ) + (1 / 2 : ℝ) * (y : ℝ) ^ 2 +
            (1 / 2 : ℝ) * (x : ℝ) + (3 / 2 : ℝ) * (y : ℝ) + 0 := by
  refine ⟨?_, ?_, fueterPolyaCantorPairEquiv, fun x y ↦ ?_⟩
  · rw [fueterPolyaCantorPairEquiv_apply_nat]
  · rw [← (show fueterPolyaCantorPairEquiv (2, 1) = 7 by
      rw [fueterPolyaCantorPairEquiv_apply_nat])]
    exact fueterPolyaCantorPairEquiv.symm_apply_apply (2, 1)
  · rw [fueterPolyaCantorPairEquiv_apply_real]; ring

/-- Concrete non-vacuity witness for `myhillCantorBernsteinEquiv`, computability, primitive
recursiveness, and `myhill_isomorphism_iff` on two nontrivial shifts of `ℕ`. -/
private theorem myhillCantorBernstein_witness :
    let f : ℕ → ℕ := fun n ↦ n + 2
    let g : ℕ → ℕ := fun n ↦ n + 4
    have hf : Function.Injective f := fun _ _ h ↦ by dsimp only [f] at h; omega
    have hg : Function.Injective g := fun _ _ h ↦ by dsimp only [g] at h; omega
    let h := myhillCantorBernsteinEquiv hf hg
    Computable h ∧ Computable h.symm ∧ Primrec h ∧ Primrec h.symm ∧
      ∀ n : ℕ, Even n ↔ Even (h n) := by
  intro f g hf hg h
  have hfp : Primrec f := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  have hgp : Primrec g := Primrec.nat_add.comp Primrec.id (Primrec.const 4)
  have hcomp := myhillCantorBernstein_computable hf hg hfp.to_comp hgp.to_comp
  have hprim := myhillCantorBernstein_primrec hf hg hfp hgp
  refine ⟨hcomp.1, hcomp.2, hprim.1, hprim.2, fun n ↦ ?_⟩
  exact myhill_isomorphism_iff hf hg
    (P := Even) (Q := Even)
    (fun a ↦ by simp [f, parity_simps])
    (fun b ↦ by simp [g, parity_simps]) n

/-- Concrete non-vacuity witness for `finsetEquivNat` and `denumerableFinset` on `Finset ℕ`. -/
private theorem finsetNat_witness :
    finsetEquivNat ({0, 2, 3} : Finset ℕ) = 13 ∧
      finsetEquivNat.symm 13 = ({0, 2, 3} : Finset ℕ) ∧
      @Encodable.encode (Finset ℕ) denumerableFinset.toEncodable ({0, 2, 3} : Finset ℕ) = 13 := by
  have h1 : finsetEquivNat ({0, 2, 3} : Finset ℕ) = 13 := by
    rw [finsetEquivNat_apply]; simp
  exact ⟨h1, by rw [← h1, Equiv.symm_apply_apply], by simp [denumerableFinset_encode, h1]⟩

/-- Concrete non-vacuity witness for `multisetEquivNat` and `denumerableMultiset` on
`Multiset ℕ`. -/
private theorem multisetNat_witness :
    let m : Multiset ℕ := {1, 1, 3}
    multisetEquivNat.symm (multisetEquivNat m) = m ∧
      multisetEquivNat m ≠ 0 ∧
      @Encodable.encode (Multiset ℕ) denumerableMultiset.toEncodable m = multisetEquivNat m := by
  intro m
  refine ⟨Equiv.symm_apply_apply _ m, ?_, denumerableMultiset_encode m⟩
  intro h0
  have hzero : m = 0 := multisetEquivNat.injective (h0.trans multisetEquivNat_zero.symm)
  have hmem : (1 : ℕ) ∈ m := by simp [m]
  rw [hzero] at hmem; simp at hmem

/-- Concrete non-vacuity witness for `polynomialEquivNat` and `denumerablePolynomial` on
`Polynomial ℤ`. -/
private theorem polynomialInt_witness :
    let p : Polynomial ℤ := Polynomial.X ^ 2 + 1
    polynomialEquivNat.symm (polynomialEquivNat p) = p ∧
      polynomialEquivNat p ≠ 0 ∧
      @Encodable.encode (Polynomial ℤ) denumerablePolynomial.toEncodable p =
        polynomialEquivNat p := by
  intro p
  refine ⟨Equiv.symm_apply_apply _ p, ?_, denumerablePolynomial_encode p⟩
  intro h0
  have hzero : p = 0 := polynomialEquivNat.injective (h0.trans polynomialEquivNat_zero.symm)
  have hc : p.coeff 0 = 1 := by simp [p]
  rw [hzero, Polynomial.coeff_zero] at hc; norm_num at hc

end

end PaperLib.Logic.ArithmeticCodingDenumerable
