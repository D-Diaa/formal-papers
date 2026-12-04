/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.NumberTheory.EllipticDivisibilitySequence.NormEDS
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# Gauge Symmetries, Homogeneity, and Degenerate Sequences

This module develops the symmetry operations on elliptic nets and elliptic divisibility sequences,
proves Ward's parameter-homogeneity scaling identities for `normEDS` and `complEDS₂`, and
specialises the canonical normalised sequence to the cuspidal and nodal (Chebyshev--Vieta)
degenerate families.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.EllipticDivisibilitySequence.quadScale`: the quadratic gauge twist
  `n ↦ u ^ (n.natAbs ^ 2) * W n` of an integer-indexed sequence.

## Main results

* `PaperLib.EllipticDivisibilitySequence.quadScale_def`,
  `PaperLib.EllipticDivisibilitySequence.quadScale_apply`,
  `PaperLib.EllipticDivisibilitySequence.quadScale_one_left`,
  `PaperLib.EllipticDivisibilitySequence.Commute.quadScale_mul_left`,
  `PaperLib.EllipticDivisibilitySequence.comp_quadScale`,
  `PaperLib.EllipticDivisibilitySequence.quadScale_mul_left`,
  `PaperLib.EllipticDivisibilitySequence.quadScale_odd`: algebraic and functorial properties of
  `quadScale`.
* `PaperLib.EllipticDivisibilitySequence.IsEllipticNet.rel_comp_mul_left`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticNet.comp_mul_left`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticNet.comp_mul_right`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticSequence.comp_mul_left`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticSequence.comp_mul_right`,
  `PaperLib.EllipticDivisibilitySequence.IsDvdSequence.comp_mul_left`,
  `PaperLib.EllipticDivisibilitySequence.IsDvdSequence.comp_mul_right`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticDvdSequence.comp_mul_left`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticDvdSequence.comp_mul_right`: preservation of
  elliptic nets, elliptic sequences, and divisibility sequences under index dilation.
* `PaperLib.EllipticDivisibilitySequence.IsEllipticNet.rel_quadScale`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticNet.quadScale`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticSequence.quadScale`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticSequence.zero_of_isReduced`,
  `PaperLib.EllipticDivisibilitySequence.pow_natAbs_sq_dvd_of_dvd`,
  `PaperLib.EllipticDivisibilitySequence.IsDvdSequence.pow_natAbs_sq`,
  `PaperLib.EllipticDivisibilitySequence.IsDvdSequence.pow_natAbs_sq_iff`,
  `PaperLib.EllipticDivisibilitySequence.IsDvdSequence.quadScale_of_isUnit`,
  `PaperLib.EllipticDivisibilitySequence.IsDvdSequence.quadScale_of_zero_eq_zero`,
  `PaperLib.EllipticDivisibilitySequence.IsDvdSequence.quadScale`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticDvdSequence.quadScale_of_zero_eq_zero`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticDvdSequence.quadScale_of_isUnit`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticDvdSequence.quadScale`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticDvdSequence.quadScale_of_isReduced`:
  preservation of the elliptic and divisibility properties under quadratic gauge twists and
  exactness at index zero.
* `PaperLib.EllipticDivisibilitySequence.preNormEDS_five`,
  `PaperLib.EllipticDivisibilitySequence.normEDS_five`,
  `PaperLib.EllipticDivisibilitySequence.normEDS_seven`: closed polynomial formulas for the fifth
  and seventh terms of a normalised elliptic divisibility sequence.
* `PaperLib.EllipticDivisibilitySequence.mul_normEDS_scale`,
  `PaperLib.EllipticDivisibilitySequence.normEDS_scale_of_ne_zero`,
  `PaperLib.EllipticDivisibilitySequence.complEDS₂_scale`: Ward's parameter-homogeneity scaling laws
  for `normEDS` and `complEDS₂`.
* `PaperLib.EllipticDivisibilitySequence.mul_normEDS_cuspidal`,
  `PaperLib.EllipticDivisibilitySequence.normEDS_cuspidal_of_ne_zero`: closed forms for the
  cuspidal parameters `(2 * u ^ 3, 3 * u ^ 8, 2 * u ^ 12)`.
* `PaperLib.EllipticDivisibilitySequence.IsEllipticNet.chebyshev_S`,
  `PaperLib.EllipticDivisibilitySequence.normEDS_chebyshev`,
  `PaperLib.EllipticDivisibilitySequence.complEDS₂_chebyshev`,
  `PaperLib.EllipticDivisibilitySequence.IsEllipticDvdSequence.chebyshev_S`: identification of the
  nodal parameters `(b, b ^ 2 - 1, b ^ 2 - 2)` with the rescaled Chebyshev polynomials
  `Polynomial.Chebyshev.S` and `Polynomial.Chebyshev.C`.

## References

* [M. Ward, *Memoir on elliptic divisibility sequences*][ward1948] (1948), American Journal of
  Mathematics 70(1), 31--74, doi:10.2307/2371930.
* [K. E. Stange, *Elliptic nets and elliptic curves*][stange2011] (2011), Algebra & Number Theory
  5(2), 197--229, doi:10.2140/ant.2011.5.197.
* [G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward,
  *Recurrence Sequences*][everest2003], Mathematical Surveys and Monographs 104, American
  Mathematical Society, 2003, doi:10.1090/surv/104.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], 2nd ed., Graduate Texts
  in Mathematics 106, Springer, 2009, doi:10.1007/978-0-387-09494-6.

## Tags

elliptic divisibility sequence, elliptic net, quadratic gauge, homogeneity, Chebyshev
-/

public section

namespace PaperLib.EllipticDivisibilitySequence

open scoped nonZeroDivisors

/-! ### Quadratic gauge twist -/

section QuadScaleMonoid

variable {R : Type*} [Monoid R]

/-- The quadratic gauge twist of an integer-indexed sequence `W : ℤ → R` by a factor `u : R`,
sending `n` to `u ^ (n.natAbs ^ 2) * W n`. -/
def quadScale (u : R) (W : ℤ → R) (n : ℤ) : R :=
  u ^ (n.natAbs ^ 2) * W n

/-- Function-level defining equation for `quadScale`. -/
theorem quadScale_def (u : R) (W : ℤ → R) :
    quadScale u W = fun n ↦ u ^ (n.natAbs ^ 2) * W n := by
  rfl

/-- Pointwise evaluation of `quadScale`. -/
theorem quadScale_apply (u : R) (W : ℤ → R) (n : ℤ) :
    quadScale u W n = u ^ (n.natAbs ^ 2) * W n := by
  rfl

/-- Twisting a sequence by `1` via `quadScale` is the identity. -/
@[simp]
theorem quadScale_one_left (W : ℤ → R) : quadScale (1 : R) W = W := by
  ext n
  simp [quadScale_apply]

/-- Commuting factors compose multiplicatively under `quadScale`. -/
theorem Commute.quadScale_mul_left {u v : R} (h : Commute u v) (W : ℤ → R) :
    quadScale (u * v) W = quadScale u (quadScale v W) := by
  ext n
  simp [quadScale_apply, h.mul_pow, mul_assoc]

/-- Monoid homomorphisms commute with `quadScale`. -/
theorem comp_quadScale {S F : Type*} [Monoid S] [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (u : R) (W : ℤ → R) :
    f ∘ quadScale u W = quadScale (f u) (f ∘ W) := by
  ext n
  simp [quadScale_apply]

end QuadScaleMonoid

/-- Multiplicativity of `quadScale` in the scaling factor over a commutative monoid. -/
theorem quadScale_mul_left {R : Type*} [CommMonoid R] (u v : R) (W : ℤ → R) :
    quadScale (u * v) W = quadScale u (quadScale v W) :=
  Commute.quadScale_mul_left (_root_.Commute.all u v) W

/-- Twisting an odd sequence by `quadScale u` preserves oddness. -/
theorem quadScale_odd {R : Type*} [Ring R] (u : R) {W : ℤ → R} (hW : W.Odd) :
    (quadScale u W).Odd :=
  fun n ↦ by simp [quadScale_apply, hW n]

/-! ### Index dilation -/

section Dilation

variable {R : Type*} [CommRing R]

/-- Precomposing a sequence with left multiplication by `k : ℤ` dilates all four arguments of the
elliptic relator by `k`. -/
theorem IsEllipticNet.rel_comp_mul_left (W : ℤ → R) (k p q r s : ℤ) :
    _root_.IsEllipticNet.rel (fun n ↦ W (k * n)) p q r s =
      _root_.IsEllipticNet.rel W (k * p) (k * q) (k * r) (k * s) := by
  simp only [_root_.IsEllipticNet.rel, mul_add, mul_sub]

/-- Left index dilation `n ↦ W (k * n)` preserves elliptic nets. -/
protected theorem IsEllipticNet.comp_mul_left {W : ℤ → R} (h : IsEllipticNet W) (k : ℤ) :
    IsEllipticNet (fun n ↦ W (k * n)) :=
  fun p q r s ↦
    (IsEllipticNet.rel_comp_mul_left W k p q r s).trans (h (k * p) (k * q) (k * r) (k * s))

/-- Right index dilation `n ↦ W (n * k)` preserves elliptic nets. -/
protected theorem IsEllipticNet.comp_mul_right {W : ℤ → R} (h : IsEllipticNet W) (k : ℤ) :
    IsEllipticNet (fun n ↦ W (n * k)) := by
  simpa only [mul_comm _ k] using IsEllipticNet.comp_mul_left h k

/-- Left index dilation `n ↦ W (k * n)` preserves elliptic sequences. -/
protected theorem IsEllipticSequence.comp_mul_left {W : ℤ → R} (h : IsEllipticSequence W)
    (k : ℤ) : IsEllipticSequence (fun n ↦ W (k * n)) :=
  fun p q r ↦ by rw [IsEllipticNet.rel_comp_mul_left, mul_zero, h]

/-- Right index dilation `n ↦ W (n * k)` preserves elliptic sequences. -/
protected theorem IsEllipticSequence.comp_mul_right {W : ℤ → R} (h : IsEllipticSequence W)
    (k : ℤ) : IsEllipticSequence (fun n ↦ W (n * k)) := by
  simpa only [mul_comm _ k] using IsEllipticSequence.comp_mul_left h k

/-- Left index dilation `n ↦ f (k * n)` preserves divisibility sequences over any semigroup. -/
protected theorem IsDvdSequence.comp_mul_left {α β : Type*} [Semigroup α] [Dvd β] {f : α → β}
    (hf : IsDvdSequence f) (k : α) : IsDvdSequence (fun n ↦ f (k * n)) :=
  fun _ _ hab ↦ hf _ _ (mul_dvd_mul_left k hab)

/-- Right index dilation `n ↦ f (n * k)` preserves divisibility sequences over any commutative
semigroup. -/
protected theorem IsDvdSequence.comp_mul_right {α β : Type*} [CommSemigroup α] [Dvd β]
    {f : α → β} (hf : IsDvdSequence f) (k : α) : IsDvdSequence (fun n ↦ f (n * k)) := by
  simpa only [mul_comm _ k] using IsDvdSequence.comp_mul_left hf k

/-- Left index dilation `n ↦ W (k * n)` preserves elliptic divisibility sequences. -/
protected theorem IsEllipticDvdSequence.comp_mul_left {W : ℤ → R} (h : IsEllipticDvdSequence W)
    (k : ℤ) : IsEllipticDvdSequence (fun n ↦ W (k * n)) :=
  ⟨IsEllipticSequence.comp_mul_left h.left k, IsDvdSequence.comp_mul_left h.right k⟩

/-- Right index dilation `n ↦ W (n * k)` preserves elliptic divisibility sequences. -/
protected theorem IsEllipticDvdSequence.comp_mul_right {W : ℤ → R} (h : IsEllipticDvdSequence W)
    (k : ℤ) : IsEllipticDvdSequence (fun n ↦ W (n * k)) :=
  ⟨IsEllipticSequence.comp_mul_right h.left k, IsDvdSequence.comp_mul_right h.right k⟩

end Dilation

/-! ### Quadratic gauge preservation -/

section QuadScale

variable {R : Type*} [CommRing R]

private lemma natAbs_sq_four_perm₁ (p q r s : ℤ) :
    (p + r + s).natAbs ^ 2 + (p - r).natAbs ^ 2 + (q + s).natAbs ^ 2 + q.natAbs ^ 2 =
      (p + q + s).natAbs ^ 2 + (p - q).natAbs ^ 2 + (r + s).natAbs ^ 2 + r.natAbs ^ 2 := by
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
  ring1

private lemma natAbs_sq_four_perm₂ (p q r s : ℤ) :
    (q + r + s).natAbs ^ 2 + (q - r).natAbs ^ 2 + (p + s).natAbs ^ 2 + p.natAbs ^ 2 =
      (p + q + s).natAbs ^ 2 + (p - q).natAbs ^ 2 + (r + s).natAbs ^ 2 + r.natAbs ^ 2 := by
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
  ring1

/-- Under `quadScale u`, the elliptic relator scales homogeneously by
`u ^ ((p + q + s).natAbs ^ 2 + (p - q).natAbs ^ 2 + (r + s).natAbs ^ 2 + r.natAbs ^ 2)`. -/
theorem IsEllipticNet.rel_quadScale (u : R) (W : ℤ → R) (p q r s : ℤ) :
    _root_.IsEllipticNet.rel (quadScale u W) p q r s =
      u ^ ((p + q + s).natAbs ^ 2 + (p - q).natAbs ^ 2 + (r + s).natAbs ^ 2 + r.natAbs ^ 2) *
        _root_.IsEllipticNet.rel W p q r s := by
  have hmul (a b c d : ℤ) :
      quadScale u W a * quadScale u W b * quadScale u W c * quadScale u W d =
        u ^ (a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 + d.natAbs ^ 2) *
          (W a * W b * W c * W d) := by
    simp only [quadScale_apply, pow_add]
    ring1
  rw [_root_.IsEllipticNet.rel, _root_.IsEllipticNet.rel,
    hmul (p + q + s) (p - q) (r + s) r, hmul (p + r + s) (p - r) (q + s) q,
    hmul (q + r + s) (q - r) (p + s) p, natAbs_sq_four_perm₁ p q r s,
    natAbs_sq_four_perm₂ p q r s]
  ring1

/-- Twisting an elliptic net by `quadScale u` produces an elliptic net. -/
protected theorem IsEllipticNet.quadScale {W : ℤ → R} (h : IsEllipticNet W) (u : R) :
    IsEllipticNet (quadScale u W) :=
  fun p q r s ↦ by rw [IsEllipticNet.rel_quadScale, h p q r s, mul_zero]

/-- Twisting an elliptic sequence by `quadScale u` produces an elliptic sequence. -/
protected theorem IsEllipticSequence.quadScale {W : ℤ → R} (h : IsEllipticSequence W) (u : R) :
    IsEllipticSequence (quadScale u W) :=
  fun p q r ↦ by rw [IsEllipticNet.rel_quadScale, h p q r, mul_zero]

/-- Over a reduced commutative ring, every elliptic sequence vanishes at `0`. -/
theorem IsEllipticSequence.zero_of_isReduced [IsReduced R] {W : ℤ → R}
    (h : IsEllipticSequence W) : W 0 = 0 := by
  have h0 : W 0 ^ 4 = 0 := by
    simpa [_root_.IsEllipticNet.rel, pow_succ, mul_assoc] using h 0 0 0
  exact IsNilpotent.eq_zero ⟨4, h0⟩

end QuadScale

/-- Whenever `m ∣ n` in `ℤ` with `n ≠ 0`, `u ^ (m.natAbs ^ 2)` divides `u ^ (n.natAbs ^ 2)` in any
monoid `R`. -/
theorem pow_natAbs_sq_dvd_of_dvd {R : Type*} [Monoid R] (u : R) {m n : ℤ} (hmn : m ∣ n)
    (hn : n ≠ 0) : u ^ (m.natAbs ^ 2) ∣ u ^ (n.natAbs ^ 2) :=
  pow_dvd_pow u <| Nat.pow_le_pow_left
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hmn)) 2

/-- For a unit `u` in a monoid, the quadratic power sequence `n ↦ u ^ (n.natAbs ^ 2)` is a
divisibility sequence on all of `ℤ`. -/
protected theorem IsDvdSequence.pow_natAbs_sq {R : Type*} [Monoid R] {u : R} (hu : IsUnit u) :
    IsDvdSequence (fun n : ℤ ↦ u ^ (n.natAbs ^ 2)) :=
  fun _ _ _ ↦ (hu.pow _).dvd

/-- Over a commutative monoid, `n ↦ u ^ (n.natAbs ^ 2)` is a divisibility sequence on `ℤ` if and
only if `u` is a unit (since `(1 : ℤ) ∣ 0` requires `u ∣ 1`). -/
@[scoped simp]
theorem IsDvdSequence.pow_natAbs_sq_iff {R : Type*} [CommMonoid R] {u : R} :
    IsDvdSequence (fun n : ℤ ↦ u ^ (n.natAbs ^ 2)) ↔ IsUnit u := by
  refine ⟨fun h ↦ isUnit_iff_dvd_one.mpr ?_, IsDvdSequence.pow_natAbs_sq⟩
  simpa using h 1 0 (dvd_zero 1)

/-- Twisting a divisibility sequence by a unit `u` via `quadScale u` preserves divisibility
without any vanishing assumption at `0`. -/
theorem IsDvdSequence.quadScale_of_isUnit {R : Type*} [CommMonoid R] {W : ℤ → R}
    (hW : IsDvdSequence W) {u : R} (hu : IsUnit u) : IsDvdSequence (quadScale u W) :=
  (IsDvdSequence.pow_natAbs_sq hu).mul hW

/-- Twisting a divisibility sequence `W` with `W 0 = 0` by any element `u` via `quadScale u`
preserves divisibility. -/
theorem IsDvdSequence.quadScale_of_zero_eq_zero {R : Type*} [CommMonoidWithZero R] {W : ℤ → R}
    (hW : IsDvdSequence W) (h0 : W 0 = 0) (u : R) : IsDvdSequence (quadScale u W) := by
  intro a b hab
  by_cases hb : b = 0
  · simp [hb, h0, quadScale_apply]
  · exact mul_dvd_mul (pow_natAbs_sq_dvd_of_dvd u hab hb) (hW a b hab)

/-- If either `W 0 = 0` or `u` is a unit, twisting a divisibility sequence `W` by `quadScale u`
preserves divisibility on `ℤ`. -/
protected theorem IsDvdSequence.quadScale {R : Type*} [CommMonoidWithZero R] {W : ℤ → R}
    (hW : IsDvdSequence W) {u : R} (hu : W 0 = 0 ∨ IsUnit u) :
    IsDvdSequence (quadScale u W) := by
  rcases hu with h0 | hu
  · exact IsDvdSequence.quadScale_of_zero_eq_zero hW h0 u
  · exact IsDvdSequence.quadScale_of_isUnit hW hu

section QuadScaleEDS

variable {R : Type*} [CommRing R] {W : ℤ → R}

/-- Twisting an elliptic divisibility sequence vanishing at `0` by any element `u : R` via
`quadScale u` produces an elliptic divisibility sequence. -/
theorem IsEllipticDvdSequence.quadScale_of_zero_eq_zero (h : IsEllipticDvdSequence W)
    (h0 : W 0 = 0) (u : R) : IsEllipticDvdSequence (quadScale u W) :=
  ⟨IsEllipticSequence.quadScale h.left u, IsDvdSequence.quadScale_of_zero_eq_zero h.right h0 u⟩

/-- Twisting an elliptic divisibility sequence by a unit `u : R` via `quadScale u` produces an
elliptic divisibility sequence over any commutative ring. -/
theorem IsEllipticDvdSequence.quadScale_of_isUnit (h : IsEllipticDvdSequence W) {u : R}
    (hu : IsUnit u) : IsEllipticDvdSequence (quadScale u W) :=
  ⟨IsEllipticSequence.quadScale h.left u, IsDvdSequence.quadScale_of_isUnit h.right hu⟩

/-- If either `W 0 = 0` or `u` is a unit, twisting an elliptic divisibility sequence `W` by
`quadScale u` produces an elliptic divisibility sequence on `ℤ`. -/
protected theorem IsEllipticDvdSequence.quadScale (h : IsEllipticDvdSequence W) {u : R}
    (hu : W 0 = 0 ∨ IsUnit u) : IsEllipticDvdSequence (quadScale u W) :=
  ⟨IsEllipticSequence.quadScale h.left u, IsDvdSequence.quadScale h.right hu⟩

/-- Over a reduced commutative ring, twisting any elliptic divisibility sequence by any `u : R`
via `quadScale u` produces an elliptic divisibility sequence unconditionally. -/
theorem IsEllipticDvdSequence.quadScale_of_isReduced [IsReduced R] (h : IsEllipticDvdSequence W)
    (u : R) : IsEllipticDvdSequence (quadScale u W) :=
  IsEllipticDvdSequence.quadScale_of_zero_eq_zero h (IsEllipticSequence.zero_of_isReduced h.left) u

end QuadScaleEDS

/-! ### Initial terms five and seven -/

section FiveSeven

variable {R : Type*} [CommRing R] (b c d : R)

/-- The fifth term of the auxiliary sequence `preNormEDS` is `d * b - c ^ 3`. -/
@[scoped simp, scoped grind =]
theorem preNormEDS_five : preNormEDS b c d 5 = d * b - c ^ 3 := by
  simpa [even_two] using preNormEDS_odd b c d 2

/-- The fifth term of a normalised elliptic divisibility sequence is `d * b ^ 4 - c ^ 3`. -/
@[scoped simp, scoped grind =]
theorem normEDS_five : normEDS b c d 5 = d * b ^ 4 - c ^ 3 := by
  have h := normEDS_odd b c d 2
  norm_num at h
  linear_combination h

/-- The seventh term of a normalised elliptic divisibility sequence is
`(d * b ^ 4 - c ^ 3) * c ^ 3 - d ^ 3 * b ^ 4`. -/
theorem normEDS_seven : normEDS b c d 7 = (d * b ^ 4 - c ^ 3) * c ^ 3 - d ^ 3 * b ^ 4 := by
  have h := normEDS_odd b c d 3
  norm_num [normEDS_five] at h
  linear_combination h

end FiveSeven

/-! ### Ward's homogeneity and cuspidal sequences -/

section Homogeneity

variable {R : Type*} [CommRing R]

/-- Ward's parameter-homogeneity scaling identity: multiplying `normEDS` at the weighted
parameters `(u ^ 3 * b, u ^ 8 * c, u ^ 12 * d)` by `u` equals the quadratic gauge twist
`u ^ (n.natAbs ^ 2) * normEDS b c d n` for all `n : ℤ`. -/
theorem mul_normEDS_scale (u b c d : R) (n : ℤ) :
    u * normEDS (u ^ 3 * b) (u ^ 8 * c) (u ^ 12 * d) n =
      u ^ (n.natAbs ^ 2) * normEDS b c d n := by
  let U : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let B : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let C : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let D : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  let W : ℤ → MvPolynomial (Fin 4) ℤ := U • normEDS (U ^ 3 * B) (U ^ 8 * C) (U ^ 12 * D)
  let V : ℤ → MvPolynomial (Fin 4) ℤ := quadScale U (normEDS B C D)
  have hU : U ∈ (MvPolynomial (Fin 4) ℤ)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)
  have hB : B ∈ (MvPolynomial (Fin 4) ℤ)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 1)
  have hW : IsEllipticSequence W :=
    (IsEllipticSequence.normEDS (U ^ 3 * B) (U ^ 8 * C) (U ^ 12 * D)).smul U
  have hV : IsEllipticSequence V :=
    IsEllipticSequence.quadScale (_root_.IsEllipticSequence.normEDS B C D) U
  have one : W 1 ∈ (MvPolynomial (Fin 4) ℤ)⁰ := by simpa [W] using hU
  have two : W 2 ∈ (MvPolynomial (Fin 4) ℤ)⁰ := by
    simpa [W] using mul_mem hU (mul_mem (pow_mem hU 3) hB)
  have hWV : W n = V n := congr_fun
    (hW.ext hV one two (by simp [W, V, quadScale_apply])
      (by simp [W, V, quadScale_apply]; ring1)
      (by simp [W, V, quadScale_apply]; ring1)
      (by simp [W, V, quadScale_apply]; ring1)) n
  simpa [W, V, U, B, C, D, quadScale_apply] using congr(MvPolynomial.aeval ![u, b, c, d] $hWV)

/-- Away from `n = 0`, `normEDS` is homogeneous of weight `n.natAbs ^ 2 - 1` under the weighted
parameter scaling `(b, c, d) ↦ (u ^ 3 * b, u ^ 8 * c, u ^ 12 * d)`. -/
theorem normEDS_scale_of_ne_zero (u b c d : R) {n : ℤ} (hn : n ≠ 0) :
    normEDS (u ^ 3 * b) (u ^ 8 * c) (u ^ 12 * d) n =
      u ^ (n.natAbs ^ 2 - 1) * normEDS b c d n := by
  let U : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let B : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let C : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let D : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  have hpow : n.natAbs ^ 2 = (n.natAbs ^ 2 - 1) + 1 :=
    (Nat.sub_add_cancel (Nat.one_le_pow 2 n.natAbs (Int.natAbs_pos.mpr hn))).symm
  have huniv : normEDS (U ^ 3 * B) (U ^ 8 * C) (U ^ 12 * D) n =
      U ^ (n.natAbs ^ 2 - 1) * normEDS B C D n := by
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin 4))
    calc U * normEDS (U ^ 3 * B) (U ^ 8 * C) (U ^ 12 * D) n
        = U ^ (n.natAbs ^ 2) * normEDS B C D n := mul_normEDS_scale U B C D n
      _ = U * (U ^ (n.natAbs ^ 2 - 1) * normEDS B C D n) := by
          nth_rw 1 [hpow]
          rw [pow_succ', mul_assoc]
  simpa [U, B, C, D] using congr(MvPolynomial.aeval ![u, b, c, d] $huniv)

/-- Homogeneity of the `2`-complement sequence `complEDS₂` under weighted parameter scaling:
`complEDS₂ (u ^ 3 * b) (u ^ 8 * c) (u ^ 12 * d) k = u ^ (3 * k.natAbs ^ 2) * complEDS₂ b c d k`. -/
theorem complEDS₂_scale (u b c d : R) (k : ℤ) :
    complEDS₂ (u ^ 3 * b) (u ^ 8 * c) (u ^ 12 * d) k =
      u ^ (3 * k.natAbs ^ 2) * complEDS₂ b c d k := by
  by_cases hk : k = 0
  · subst hk
    simp
  let U : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let B : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let C : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let D : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  have hne : U ^ (k.natAbs ^ 2) * normEDS B C D k ≠ 0 := by
    intro h0
    apply hk
    simpa [U, B, C, D] using congr(MvPolynomial.eval ![1, 2, 3, 2] $h0)
  have hexp : (2 * k).natAbs ^ 2 = k.natAbs ^ 2 + 3 * k.natAbs ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]
    ring1
  have huniv : complEDS₂ (U ^ 3 * B) (U ^ 8 * C) (U ^ 12 * D) k =
      U ^ (3 * k.natAbs ^ 2) * complEDS₂ B C D k := by
    apply mul_left_cancel₀ hne
    calc (U ^ (k.natAbs ^ 2) * normEDS B C D k) *
            complEDS₂ (U ^ 3 * B) (U ^ 8 * C) (U ^ 12 * D) k
        = U * (normEDS (U ^ 3 * B) (U ^ 8 * C) (U ^ 12 * D) k *
            complEDS₂ (U ^ 3 * B) (U ^ 8 * C) (U ^ 12 * D) k) := by
          rw [← mul_assoc, mul_normEDS_scale]
      _ = U * normEDS (U ^ 3 * B) (U ^ 8 * C) (U ^ 12 * D) (2 * k) := by
          rw [normEDS_mul_complEDS₂]
      _ = U ^ ((2 * k).natAbs ^ 2) * normEDS B C D (2 * k) := mul_normEDS_scale U B C D (2 * k)
      _ = (U ^ (k.natAbs ^ 2) * normEDS B C D k) *
            (U ^ (3 * k.natAbs ^ 2) * complEDS₂ B C D k) := by
          rw [hexp, pow_add, ← normEDS_mul_complEDS₂]
          ring1
  simpa [U, B, C, D] using congr(MvPolynomial.aeval ![u, b, c, d] $huniv)

/-- Closed form for the cuspidal parameters `(2 * u ^ 3, 3 * u ^ 8, 2 * u ^ 12)` multiplied by `u`
at arbitrary integer index `n`. -/
theorem mul_normEDS_cuspidal (u : R) (n : ℤ) :
    u * normEDS (2 * u ^ 3) (3 * u ^ 8) (2 * u ^ 12) n = n * u ^ (n.natAbs ^ 2) := by
  calc u * normEDS (2 * u ^ 3) (3 * u ^ 8) (2 * u ^ 12) n
      = u * normEDS (u ^ 3 * 2) (u ^ 8 * 3) (u ^ 12 * 2) n := by
        rw [mul_comm 2, mul_comm 3, mul_comm 2]
    _ = u ^ (n.natAbs ^ 2) * normEDS (2 : R) 3 2 n := mul_normEDS_scale u 2 3 2 n
    _ = n * u ^ (n.natAbs ^ 2) := by
        rw [normEDS_two_three_two_eq_intCast, mul_comm]

/-- Closed form for the cuspidal parameters `(2 * u ^ 3, 3 * u ^ 8, 2 * u ^ 12)` at any nonzero
integer index `n`. -/
theorem normEDS_cuspidal_of_ne_zero (u : R) {n : ℤ} (hn : n ≠ 0) :
    normEDS (2 * u ^ 3) (3 * u ^ 8) (2 * u ^ 12) n = n * u ^ (n.natAbs ^ 2 - 1) := by
  calc normEDS (2 * u ^ 3) (3 * u ^ 8) (2 * u ^ 12) n
      = normEDS (u ^ 3 * 2) (u ^ 8 * 3) (u ^ 12 * 2) n := by
        rw [mul_comm 2, mul_comm 3, mul_comm 2]
    _ = u ^ (n.natAbs ^ 2 - 1) * normEDS (2 : R) 3 2 n := normEDS_scale_of_ne_zero u 2 3 2 hn
    _ = n * u ^ (n.natAbs ^ 2 - 1) := by
        rw [normEDS_two_three_two_eq_intCast, mul_comm]

end Homogeneity

/-! ### Nodal Chebyshev--Vieta sequences -/

section Chebyshev

open Polynomial

private lemma chebyshev_disc_mul_S_mul_S (p q : ℤ) :
    (X ^ 2 - 4 : ℤ[X]) * Chebyshev.S ℤ (p - 1) * Chebyshev.S ℤ (q - 1) =
      Chebyshev.C ℤ (p + q) - Chebyshev.C ℤ (p - q) := by
  induction q using Chebyshev.induct' with
  | zero => simp
  | one =>
    have h₁ := Chebyshev.C_eq_S_sub_X_mul_S ℤ (p + 1)
    rw [add_sub_cancel_right] at h₁
    have h₂ := Chebyshev.C_eq_S_sub_X_mul_S ℤ (p - 1)
    rw [show p - 1 - 1 = p - 2 by ring1] at h₂
    have h₃ := Chebyshev.S_add_one ℤ p
    have h₄ := Chebyshev.S_sub_two ℤ p
    simp only [sub_self, Chebyshev.S_zero, mul_one]
    linear_combination -h₁ + h₂ - 2 * h₃ - (X : ℤ[X]) * h₄
  | add_two q ih1 ih2 =>
    have h₁ := Chebyshev.S_add_two ℤ ((q : ℤ) - 1)
    rw [show (q : ℤ) - 1 + 2 = (q : ℤ) + 2 - 1 by ring1,
      show (q : ℤ) - 1 + 1 = (q : ℤ) + 1 - 1 by ring1] at h₁
    have h₂ := Chebyshev.C_add_two ℤ (p + q)
    rw [show p + (q : ℤ) + 2 = p + ((q : ℤ) + 2) by ring1,
      show p + (q : ℤ) + 1 = p + ((q : ℤ) + 1) by ring1] at h₂
    have h₃ := Chebyshev.C_sub_two ℤ (p - q)
    rw [show p - (q : ℤ) - 2 = p - ((q : ℤ) + 2) by ring1,
      show p - (q : ℤ) - 1 = p - ((q : ℤ) + 1) by ring1] at h₃
    linear_combination
      (X ^ 2 - 4 : ℤ[X]) * Chebyshev.S ℤ (p - 1) * h₁ - h₂ + h₃ + (X : ℤ[X]) * ih1 - ih2
  | neg q ih =>
    rw [Chebyshev.S_neg_sub_one, mul_neg, ih, ← sub_eq_add_neg, sub_neg_eq_add, neg_sub]

private theorem isEllipticNet_chebyshev_S_int :
    IsEllipticNet (fun n : ℤ ↦ Chebyshev.S ℤ (n - 1)) := by
  intro p q r s
  have hd : (X ^ 2 - 4 : ℤ[X]) ^ 2 ≠ 0 := by
    intro h0
    have hev := congr_arg (Polynomial.eval 0) h0
    norm_num at hev
  apply mul_left_cancel₀ hd
  have hprod (u v w z : ℤ) :
      (X ^ 2 - 4 : ℤ[X]) ^ 2 *
          (Chebyshev.S ℤ (u + v + z - 1) * Chebyshev.S ℤ (u - v - 1) *
            Chebyshev.S ℤ (w + z - 1) * Chebyshev.S ℤ (w - 1)) =
        (Chebyshev.C ℤ (2 * u + z) - Chebyshev.C ℤ (2 * v + z)) *
          (Chebyshev.C ℤ (2 * w + z) - Chebyshev.C ℤ z) := by
    have h1 := chebyshev_disc_mul_S_mul_S (u + v + z) (u - v)
    rw [show u + v + z + (u - v) = 2 * u + z by ring1,
      show u + v + z - (u - v) = 2 * v + z by ring1] at h1
    have h2 := chebyshev_disc_mul_S_mul_S (w + z) w
    rw [show w + z + w = 2 * w + z by ring1, add_sub_cancel_left] at h2
    calc (X ^ 2 - 4 : ℤ[X]) ^ 2 *
            (Chebyshev.S ℤ (u + v + z - 1) * Chebyshev.S ℤ (u - v - 1) *
              Chebyshev.S ℤ (w + z - 1) * Chebyshev.S ℤ (w - 1))
        = ((X ^ 2 - 4 : ℤ[X]) * Chebyshev.S ℤ (u + v + z - 1) * Chebyshev.S ℤ (u - v - 1)) *
            ((X ^ 2 - 4 : ℤ[X]) * Chebyshev.S ℤ (w + z - 1) * Chebyshev.S ℤ (w - 1)) := by ring1
      _ = (Chebyshev.C ℤ (2 * u + z) - Chebyshev.C ℤ (2 * v + z)) *
            (Chebyshev.C ℤ (2 * w + z) - Chebyshev.C ℤ z) := by rw [h1, h2]
  rw [_root_.IsEllipticNet.rel, mul_add, mul_sub, hprod p q r s, hprod p r q s, hprod q r p s]
  ring1

/-- Evaluating the shifted rescaled Chebyshev polynomials `Polynomial.Chebyshev.S R (n - 1)` at any
element `b : R` yields an elliptic net. -/
theorem IsEllipticNet.chebyshev_S {R : Type*} [CommRing R] (b : R) :
    IsEllipticNet (fun n : ℤ ↦ (Chebyshev.S R (n - 1)).eval b) := by
  convert isEllipticNet_chebyshev_S_int.comp (Polynomial.aeval b) using 1
  ext n
  simp

/-- At the nodal parameters `(b, b ^ 2 - 1, b ^ 2 - 2)`, the canonical normalised elliptic
divisibility sequence equals `(Polynomial.Chebyshev.S R (n - 1)).eval b` for all `n : ℤ`. -/
theorem normEDS_chebyshev {R : Type*} [CommRing R] (b : R) (n : ℤ) :
    normEDS b (b ^ 2 - 1) (b ^ 2 - 2) n = (Chebyshev.S R (n - 1)).eval b := by
  let W : ℤ → ℤ[X] := normEDS X (X ^ 2 - 1) (X ^ 2 - 2)
  let V : ℤ → ℤ[X] := fun k ↦ Chebyshev.S ℤ (k - 1)
  have hW : IsEllipticSequence W := IsEllipticSequence.normEDS X (X ^ 2 - 1) (X ^ 2 - 2)
  have hV : IsEllipticSequence V := isEllipticNet_chebyshev_S_int.isEllipticSequence
  have h4 : W 4 = V 4 := by
    change normEDS X (X ^ 2 - 1) (X ^ 2 - 2) 4 = Chebyshev.S ℤ ((1 : ℤ) + 2)
    rw [normEDS_four, Chebyshev.S_add_two, show (1 : ℤ) + 1 = 2 by rfl,
      Chebyshev.S_two, Chebyshev.S_one]
    ring1
  have hWV : W n = V n := congr_fun
    (hW.ext hV (by simp [W]) (by simp [W])
      (by simp [W, V]) (by simp [W, V]) (by simp [W, V, Chebyshev.S_two]) h4) n
  simpa [W, V, map_ofNat] using congr(Polynomial.aeval b $hWV)

/-- At the nodal parameters `(b, b ^ 2 - 1, b ^ 2 - 2)`, the `2`-complement sequence `complEDS₂`
equals `(Polynomial.Chebyshev.C R n).eval b` for all `n : ℤ`. -/
theorem complEDS₂_chebyshev {R : Type*} [CommRing R] (b : R) (n : ℤ) :
    complEDS₂ b (b ^ 2 - 1) (b ^ 2 - 2) n = (Chebyshev.C R n).eval b := by
  by_cases hn : n = 0
  · subst hn
    simp
  have hS_ne : Chebyshev.S ℤ (n - 1) ≠ 0 := by
    intro h0
    have hev := congr_arg (Polynomial.eval 2) h0
    simp only [Chebyshev.S_eval_two, eval_zero, sub_add_cancel, Int.cast_id] at hev
    exact hn hev
  have huniv : complEDS₂ (X : ℤ[X]) (X ^ 2 - 1) (X ^ 2 - 2) n = Chebyshev.C ℤ n := by
    apply mul_left_cancel₀ hS_ne
    have h1 := normEDS_mul_complEDS₂ (X : ℤ[X]) (X ^ 2 - 1) (X ^ 2 - 2) n
    rw [normEDS_chebyshev, normEDS_chebyshev, ← Chebyshev.aeval_S (R := ℤ),
      ← Chebyshev.aeval_S (R := ℤ), aeval_X_left_apply, aeval_X_left_apply] at h1
    have h2 := Chebyshev.C_mul_S ℤ n (n - 1)
    rw [show n - 1 + n = 2 * n - 1 by ring1, show n - 1 - n = -1 by ring1,
      Chebyshev.S_neg_one, add_zero, mul_comm] at h2
    exact h1.trans h2.symm
  simpa [map_ofNat] using congr(Polynomial.aeval b $huniv)

/-- Evaluating the shifted rescaled Chebyshev polynomials `Polynomial.Chebyshev.S R (n - 1)` at any
element `b : R` yields an elliptic divisibility sequence. -/
theorem IsEllipticDvdSequence.chebyshev_S {R : Type*} [CommRing R] (b : R) :
    IsEllipticDvdSequence (fun n : ℤ ↦ (Chebyshev.S R (n - 1)).eval b) := by
  convert IsEllipticDvdSequence.normEDS b (b ^ 2 - 1) (b ^ 2 - 2) using 1
  ext n
  exact (normEDS_chebyshev b n).symm

end Chebyshev

/-! ### Non-vacuity and non-tautology witnesses on `ℤ` -/

-- Positive witness on `ℤ`: there exists an elliptic divisibility sequence `W : ℤ → ℤ` with
-- `W 1 ≠ 0`.
example : ∃ W : ℤ → ℤ, IsEllipticDvdSequence W ∧ W 1 ≠ 0 :=
  ⟨id, IsEllipticDvdSequence.id, one_ne_zero⟩

-- Non-tautology witness on `ℤ`: there exists a divisibility sequence `W : ℤ → ℤ` that is not an
-- elliptic sequence.
example : ∃ W : ℤ → ℤ, IsDvdSequence W ∧ ¬ IsEllipticSequence W := by
  refine ⟨fun _ ↦ 1, IsDvdSequence.const ℤ 1, fun h ↦ ?_⟩
  simpa [_root_.IsEllipticNet.rel] using h 0 0 0

end PaperLib.EllipticDivisibilitySequence

end
