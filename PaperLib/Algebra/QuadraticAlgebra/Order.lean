/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.QuadraticAlgebra.Structure
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticAlgebra.Square

/-!
# Order, Sign Definiteness, Cauchy–Schwarz, and Ordered-Field Embeddings of Quadratic Algebras

This module develops the ordered algebraic theory of `QuadraticAlgebra R a b` over preordered,
partially ordered, and strictly linearly ordered commutative rings and fields, building on
`Mathlib.Algebra.QuadraticAlgebra.Discriminant`, `TauCeti.Algebra.QuadraticAlgebra.Discriminant`,
and `TauCeti.Algebra.QuadraticAlgebra.Square`. All results are proved unconditionally under
standard Lean axioms:

1. **Sign definiteness and norm criteria**: the identity
   `norm (⟨-b, 2⟩ : QuadraticAlgebra R a b) = -discr a b` yields exact equivalences between norm
   nonnegativity and `discr a b ≤ 0`, positive-definiteness (`∀ z ≠ 0, 0 < norm z`) and
   `discr a b < 0`, zero-divisor freedom and domain structure over strictly ordered commutative
   rings, and `IsField (QuadraticAlgebra K a b)` over strictly ordered fields when `discr a b < 0`
   (an equivalence when every nonnegative element of `K` is a square).
2. **Parallelogram law and quadratic trace Cauchy–Schwarz**: over any commutative ring,
   `norm (x + y) + norm (x - y) = 2 * (norm x + norm y)` and
   `trace (x * star y) ^ 2 - 4 * norm x * norm y = (x.im * y.re - x.re * y.im) ^ 2 * discr a b`;
   over strictly ordered commutative rings with `discr a b ≤ 0`,
   `trace (x * star y) ^ 2 ≤ 4 * norm x * norm y`, with equality iff `x.im * y.re = x.re * y.im`
   when `discr a b < 0`.
3. **Non-orderability and ordered-embedding obstructions**: when `discr a b < 0`, there is no
   `R`-algebra homomorphism into any strictly ordered ring `S` under a strictly monotone
   `algebraMap R S`, and `QuadraticAlgebra R a b` admits no strict ring ordering compatible with
   `algebraMap`; split-root quadratic algebras (including `QuadraticAlgebra R 1 0` and
   `QuadraticAlgebra R 0 0` over nontrivial `R`) admit no strict ring ordering at all.
4. **Real and square-root-closed ordered-field embeddings**: for a strictly monotone extension
   `K → L` of strictly ordered fields where nonnegative elements of `L` are squares,
   `Nonempty (QuadraticAlgebra K a b →ₐ[K] L) ↔ 0 ≤ discr a b`, with cardinality `2` when
   `0 < discr a b` and `0` when `discr a b < 0` (while `discr a b = 0` yields the unique
   homomorphism `PaperLib.QuadraticAlgebra.algHomOfDiscrEqZero` sending `ω` to
   `algebraMap K L b / 2` over any commutative ring `K` and field `L` with `2 ≠ 0`), specialized
   to `L = K` and `ℝ`.
5. **Complexification, positive-discriminant splitting, and square roots**: over any field `R`
   with `2 ≠ 0`, any nonzero `u` with `u ^ 2 = -discr a b` yields an explicit isomorphism
   `PaperLib.QuadraticAlgebra.algEquivComplexOfNegDiscr`; over a square-root-closed ordered
   field, `QuadraticAlgebra R a b` splits as `R × R` iff `0 < discr a b`, and every element is a
   square whenever `discr a b < 0`.
6. **Arithmetic realizations over `ℤ` and `ℚ`**: concrete sign-definiteness, Cauchy–Schwarz,
   field, and real-embedding counts over `ℤ[i]`, `ℚ(√5)`, `QuadraticAlgebra ℚ 0 0`,
   `QuadraticAlgebra ℚ 1 0`, and `ℚ[i]`.

## Main definitions

* `PaperLib.QuadraticAlgebra.algHomOfDiscrEqZero`: the unique `K`-algebra homomorphism
  `QuadraticAlgebra K a b →ₐ[K] L` when `discr a b = 0` and `(2 : L) ≠ 0`.
* `PaperLib.QuadraticAlgebra.algEquivComplexOfNegDiscr`: the explicit isomorphism
  `QuadraticAlgebra R (-1) 0 ≃ₐ[R] QuadraticAlgebra R a b` from `u ≠ 0` with
  `u ^ 2 = -discr a b`.

## Main results

* `PaperLib.QuadraticAlgebra.norm_mk_neg_b_two`,
  `PaperLib.QuadraticAlgebra.forall_norm_nonneg_iff_discr_nonpos`,
  `PaperLib.QuadraticAlgebra.norm_eq_zero_iff_eq_zero_of_discr_neg`,
  `PaperLib.QuadraticAlgebra.norm_pos_iff_ne_zero_of_discr_neg`,
  `PaperLib.QuadraticAlgebra.forall_norm_pos_of_ne_zero_iff_discr_neg`,
  `PaperLib.QuadraticAlgebra.noZeroDivisors_of_discr_lt_zero`,
  `PaperLib.QuadraticAlgebra.isDomain_of_discr_lt_zero`,
  `PaperLib.QuadraticAlgebra.not_isSquare_discr_of_neg`,
  `PaperLib.QuadraticAlgebra.isField_of_discr_neg`,
  `PaperLib.QuadraticAlgebra.isField_iff_discr_lt_zero_of_forall_nonneg_isSquare`: sign
  definiteness and domain/field criteria.
* `PaperLib.QuadraticAlgebra.norm_add_add_norm_sub`,
  `PaperLib.QuadraticAlgebra.sq_trace_mul_star_sub_four_mul_norm`,
  `PaperLib.QuadraticAlgebra.sq_trace_mul_star_le_four_mul_norm`,
  `PaperLib.QuadraticAlgebra.sq_trace_mul_star_eq_four_mul_norm_iff`,
  `PaperLib.QuadraticAlgebra.sq_trace_mul_star_lt_four_mul_norm_iff`: parallelogram law and
  quadratic trace Cauchy–Schwarz inequality.
* `PaperLib.QuadraticAlgebra.isEmpty_algHom_of_discr_neg`,
  `PaperLib.QuadraticAlgebra.false_of_isStrictOrderedRing_of_discr_neg`,
  `PaperLib.QuadraticAlgebra.natCard_algHom_of_discr_neg`,
  `PaperLib.QuadraticAlgebra.not_noZeroDivisors_of_roots`,
  `PaperLib.QuadraticAlgebra.false_of_isStrictOrderedRing_of_roots`,
  `PaperLib.QuadraticAlgebra.false_of_isStrictOrderedRing_splitComplex`,
  `PaperLib.QuadraticAlgebra.false_of_isStrictOrderedRing_dualNumber`: ordered-embedding and
  non-orderability obstructions.
* `PaperLib.QuadraticAlgebra.algHom_eq_algHomOfDiscrEqZero`,
  `PaperLib.QuadraticAlgebra.algHom_omega_eq_of_discr_eq_zero`,
  `PaperLib.QuadraticAlgebra.nonempty_algHom_iff_discr_nonneg`,
  `PaperLib.QuadraticAlgebra.natCard_algHom_of_discr_pos`,
  `PaperLib.QuadraticAlgebra.natCard_algHom_of_discr_eq_zero`,
  `PaperLib.QuadraticAlgebra.algHom_self_omega_eq_of_discr_eq_zero`,
  `PaperLib.QuadraticAlgebra.nonempty_algHom_self_iff_discr_nonneg`,
  `PaperLib.QuadraticAlgebra.natCard_algHom_self_of_discr_pos`,
  `PaperLib.QuadraticAlgebra.natCard_algHom_self_of_discr_eq_zero`,
  `PaperLib.QuadraticAlgebra.natCard_algHom_self_of_discr_neg`,
  `PaperLib.QuadraticAlgebra.algHom_real_omega_eq_of_discr_eq_zero`,
  `PaperLib.QuadraticAlgebra.nonempty_algHom_real_iff_discr_nonneg`,
  `PaperLib.QuadraticAlgebra.natCard_algHom_real_of_discr_pos`,
  `PaperLib.QuadraticAlgebra.natCard_algHom_real_of_discr_eq_zero`,
  `PaperLib.QuadraticAlgebra.natCard_algHom_real_of_discr_neg`: ordered-field and real
  embeddings.
* `PaperLib.QuadraticAlgebra.nonempty_algEquiv_prod_of_discr_pos`,
  `PaperLib.QuadraticAlgebra.nonempty_algEquiv_prod_iff_discr_pos`,
  `PaperLib.QuadraticAlgebra.isSquare_of_discr_neg`: positive-discriminant splitting and
  square-root existence.

## References

* [T. Y. Lam, *An introduction to real algebra*][lam_1984] (1984), Rocky Mountain Journal of
  Mathematics 14(4), 767–814, doi:10.1216/rmj-1984-14-4-767.
* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Elements of Mathematics, Ch. VI,
  ISBN 3-540-19375-8, MR1080964.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Elements of Mathematics, ISBN
  3-540-64243-9, Zbl 0904.00001.
* [R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*][elman-karpenko-merkurjev-2008] (2008), AMS Colloquium Publications 56,
  doi:10.1090/coll/056, ISBN 978-0-8218-4329-1, MR2427530.

## Tags

quadratic algebra, ordered ring, ordered field, discriminant, Cauchy-Schwarz, real embedding
-/

public section

open QuadraticAlgebra

namespace PaperLib.QuadraticAlgebra

/-! ### 1. Sign definiteness and norm criteria -/

section SignDefiniteness

/-- The norm of `⟨-b, 2⟩ : QuadraticAlgebra R a b` is `-discr a b` over any commutative ring. -/
theorem norm_mk_neg_b_two {R : Type*} [CommRing R] (a b : R) :
    norm (⟨-b, 2⟩ : QuadraticAlgebra R a b) = -discr a b := by
  rw [norm_def, discr_def]
  ring

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}

/-- Over a strictly ordered commutative ring, every element of `QuadraticAlgebra R a b` has
nonnegative norm if and only if `discr a b ≤ 0`. -/
theorem forall_norm_nonneg_iff_discr_nonpos :
    (∀ z : QuadraticAlgebra R a b, 0 ≤ norm z) ↔ discr a b ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun hd z ↦ norm_nonneg_of_discr_nonpos hd z⟩
  have hneg := h ⟨-b, 2⟩
  rw [norm_mk_neg_b_two] at hneg
  exact neg_nonneg.mp hneg

/-- Over a strictly ordered commutative ring with `discr a b < 0`, `norm z = 0` iff `z = 0`. -/
theorem norm_eq_zero_iff_eq_zero_of_discr_neg (hd : discr a b < 0)
    (z : QuadraticAlgebra R a b) :
    norm z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, norm_zero]⟩
  have h4 := four_mul_norm_eq z
  rw [hz, mul_zero] at h4
  have hsum : trace z ^ 2 + (-discr a b) * z.im ^ 2 = 0 := by linear_combination -h4
  have him_sq : z.im ^ 2 = 0 := by
    have hmul : (-discr a b) * z.im ^ 2 = 0 := by
      nlinarith [sq_nonneg (trace z), sq_nonneg z.im]
    exact (mul_eq_zero.mp hmul).resolve_left (neg_pos.mpr hd).ne'
  have him : z.im = 0 := sq_eq_zero_iff.mp him_sq
  have htr : trace z = 0 := by
    rw [him_sq, mul_zero, add_zero] at hsum
    exact sq_eq_zero_iff.mp hsum
  rw [trace_def, him, mul_zero, add_zero] at htr
  have hre : z.re = 0 := (mul_eq_zero.mp htr).resolve_left two_ne_zero
  ext <;> simp [hre, him]

/-- Over a strictly ordered commutative ring with `discr a b < 0`, `0 < norm z` iff `z ≠ 0`. -/
theorem norm_pos_iff_ne_zero_of_discr_neg (hd : discr a b < 0) (z : QuadraticAlgebra R a b) :
    0 < norm z ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (norm_nonneg_of_discr_nonpos hd.le z), ne_comm, Ne,
    norm_eq_zero_iff_eq_zero_of_discr_neg hd z]

/-- Over a strictly ordered commutative ring, every nonzero element of `QuadraticAlgebra R a b` has
strictly positive norm if and only if `discr a b < 0`. -/
theorem forall_norm_pos_of_ne_zero_iff_discr_neg :
    (∀ z : QuadraticAlgebra R a b, z ≠ 0 → 0 < norm z) ↔ discr a b < 0 := by
  refine ⟨fun h ↦ ?_, fun hd z hz ↦ (norm_pos_iff_ne_zero_of_discr_neg hd z).mpr hz⟩
  have hne : (⟨-b, 2⟩ : QuadraticAlgebra R a b) ≠ 0 := fun h0 ↦
    two_ne_zero (by simpa using congrArg im h0)
  have hpos := h ⟨-b, 2⟩ hne
  rw [norm_mk_neg_b_two] at hpos
  exact neg_pos.mp hpos

/-- Over a strictly ordered commutative ring, `discr a b < 0` implies
`NoZeroDivisors (QuadraticAlgebra R a b)`. -/
theorem noZeroDivisors_of_discr_lt_zero (hd : discr a b < 0) :
    NoZeroDivisors (QuadraticAlgebra R a b) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have hn : norm x * norm y = 0 := by rw [← map_mul, hxy, norm_zero]
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((norm_eq_zero_iff_eq_zero_of_discr_neg hd x).mp hx)
    · exact Or.inr ((norm_eq_zero_iff_eq_zero_of_discr_neg hd y).mp hy)

/-- Over a strictly ordered commutative ring, `discr a b < 0` implies
`IsDomain (QuadraticAlgebra R a b)`. -/
theorem isDomain_of_discr_lt_zero (hd : discr a b < 0) :
    IsDomain (QuadraticAlgebra R a b) :=
  have := noZeroDivisors_of_discr_lt_zero hd
  NoZeroDivisors.to_isDomain _

end OrderedRing

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b : K}

/-- In a strictly ordered field, a negative discriminant `discr a b < 0` is never a square. -/
theorem not_isSquare_discr_of_neg (hd : discr a b < 0) : ¬IsSquare (discr a b) :=
  not_isSquare_of_neg hd

/-- Over a strictly ordered field, `discr a b < 0` makes `QuadraticAlgebra K a b` a field. -/
theorem isField_of_discr_neg (hd : discr a b < 0) : IsField (QuadraticAlgebra K a b) :=
  have : NeZero (2 : K) := ⟨two_ne_zero⟩
  isField_iff_not_isSquare_discr.mpr (not_isSquare_discr_of_neg hd)

/-- Over a strictly ordered field `K` in which every nonnegative element is a square,
`QuadraticAlgebra K a b` is a field if and only if `discr a b < 0`. -/
theorem isField_iff_discr_lt_zero_of_forall_nonneg_isSquare
    (hsq : ∀ {c : K}, 0 ≤ c → IsSquare c) :
    IsField (QuadraticAlgebra K a b) ↔ discr a b < 0 := by
  have : NeZero (2 : K) := ⟨two_ne_zero⟩
  refine ⟨fun hf ↦ by_contra fun hle ↦ ?_, isField_of_discr_neg⟩
  exact not_isField_of_isSquare_discr (hsq (not_lt.mp hle)) hf

end OrderedField

end SignDefiniteness

/-! ### 2. Parallelogram law and quadratic trace Cauchy–Schwarz -/

section ParallelogramCauchySchwarz

/-- Parallelogram law for the quadratic norm over any commutative ring `R`:
`norm (x + y) + norm (x - y) = 2 * (norm x + norm y)`. -/
theorem norm_add_add_norm_sub {R : Type*} [CommRing R] {a b : R}
    (x y : QuadraticAlgebra R a b) :
    norm (x + y) + norm (x - y) = 2 * (norm x + norm y) := by
  simp only [norm_def, re_add, im_add, re_sub, im_sub]
  ring

/-- Universal algebraic identity behind the quadratic trace Cauchy–Schwarz inequality over any
commutative ring `R`:
`trace (x * star y) ^ 2 - 4 * norm x * norm y = (x.im * y.re - x.re * y.im) ^ 2 * discr a b`. -/
theorem sq_trace_mul_star_sub_four_mul_norm {R : Type*} [CommRing R] {a b : R}
    (x y : QuadraticAlgebra R a b) :
    trace (x * star y) ^ 2 - 4 * norm x * norm y =
      (x.im * y.re - x.re * y.im) ^ 2 * discr a b := by
  rw [← norm_star y, mul_assoc 4, ← map_mul, ← im_sq_mul_discr (x * star y)]
  have him : (x * star y).im = x.im * y.re - x.re * y.im := by
    simp only [im_mul, re_star, im_star]
    ring
  rw [him]

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}

/-- Over a strictly ordered commutative ring with `discr a b ≤ 0`, every pair `x, y` satisfies the
quadratic trace Cauchy–Schwarz inequality `trace (x * star y) ^ 2 ≤ 4 * norm x * norm y`. -/
theorem sq_trace_mul_star_le_four_mul_norm (hd : discr a b ≤ 0)
    (x y : QuadraticAlgebra R a b) :
    trace (x * star y) ^ 2 ≤ 4 * norm x * norm y := by
  have hid := sq_trace_mul_star_sub_four_mul_norm x y
  have hnonpos : (x.im * y.re - x.re * y.im) ^ 2 * discr a b ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd
  linarith

/-- When `discr a b < 0`, equality holds in the quadratic trace Cauchy–Schwarz inequality if and
only if `x` and `y` are `R`-collinear (`x.im * y.re = x.re * y.im`). -/
theorem sq_trace_mul_star_eq_four_mul_norm_iff (hd : discr a b < 0)
    (x y : QuadraticAlgebra R a b) :
    trace (x * star y) ^ 2 = 4 * norm x * norm y ↔ x.im * y.re = x.re * y.im := by
  rw [← sub_eq_zero, sq_trace_mul_star_sub_four_mul_norm, mul_eq_zero]
  rw [sq_eq_zero_iff, sub_eq_zero]
  exact or_iff_left hd.ne

/-- When `discr a b < 0`, strict inequality holds in the quadratic trace Cauchy–Schwarz inequality
if and only if `x.im * y.re ≠ x.re * y.im`. -/
theorem sq_trace_mul_star_lt_four_mul_norm_iff (hd : discr a b < 0)
    (x y : QuadraticAlgebra R a b) :
    trace (x * star y) ^ 2 < 4 * norm x * norm y ↔ x.im * y.re ≠ x.re * y.im := by
  rw [lt_iff_le_and_ne, and_iff_right (sq_trace_mul_star_le_four_mul_norm hd.le x y), ne_eq,
    sq_trace_mul_star_eq_four_mul_norm_iff hd x y]

end Ordered

end ParallelogramCauchySchwarz

/-! ### 3. Non-orderability and ordered-embedding obstructions -/

section OrderedObstructions

/-- If `discr a b < 0` in a preordered commutative ring `R`, there is no `R`-algebra
homomorphism `QuadraticAlgebra R a b →ₐ[R] S` into any strictly ordered ring `S` whose
`algebraMap R S` is strictly monotone. -/
theorem isEmpty_algHom_of_discr_neg {R S : Type*} [CommRing R] [Preorder R]
    [Ring S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra R S]
    (hmap : StrictMono (algebraMap R S)) {a b : R} (hd : discr a b < 0) :
    IsEmpty (QuadraticAlgebra R a b →ₐ[R] S) := by
  refine ⟨fun f ↦ ?_⟩
  have hsq : (f (ω - star ω)) ^ 2 = algebraMap R S (discr a b) := by
    rw [← map_pow, ← algebraMap_discr, AlgHom.commutes]
  have hnonneg : 0 ≤ algebraMap R S (discr a b) := hsq ▸ sq_nonneg _
  have hneg : algebraMap R S (discr a b) < 0 := by simpa using hmap hd
  exact not_lt_of_ge hnonneg hneg

/-- If `discr a b < 0` in a partially ordered commutative ring `R`, then `QuadraticAlgebra R a b`
admits no strict ring ordering for which `algebraMap R (QuadraticAlgebra R a b)` is monotone. -/
theorem false_of_isStrictOrderedRing_of_discr_neg {R : Type*} [CommRing R] [PartialOrder R]
    {a b : R} (hd : discr a b < 0)
    [LinearOrder (QuadraticAlgebra R a b)] [IsStrictOrderedRing (QuadraticAlgebra R a b)]
    (hmono : Monotone (algebraMap R (QuadraticAlgebra R a b))) :
    False :=
  have hstrict : StrictMono (algebraMap R (QuadraticAlgebra R a b)) :=
    hmono.strictMono_of_injective algebraMap_injective
  (isEmpty_algHom_of_discr_neg hstrict hd).false (AlgHom.id R _)

/-- If `discr a b < 0` in a preordered commutative ring `R`, there are `0` `R`-algebra
homomorphisms `QuadraticAlgebra R a b →ₐ[R] S` into any strictly ordered ring `S` whose
`algebraMap R S` is strictly monotone. -/
theorem natCard_algHom_of_discr_neg {R S : Type*} [CommRing R] [Preorder R]
    [Ring S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra R S]
    (hmap : StrictMono (algebraMap R S)) {a b : R} (hd : discr a b < 0) :
    Nat.card (QuadraticAlgebra R a b →ₐ[R] S) = 0 := by
  have := isEmpty_algHom_of_discr_neg hmap (a := a) (b := b) hd
  exact Nat.card_of_isEmpty

/-- Over a nontrivial commutative ring `R`, if `X ^ 2 - b X - a` splits into roots `r, s ∈ R`,
then `QuadraticAlgebra R a b` has zero divisors. -/
theorem not_noZeroDivisors_of_roots {R : Type*} [CommRing R] [Nontrivial R] {a b r s : R}
    (ha : a = -(r * s)) (hb : b = r + s) :
    ¬ NoZeroDivisors (QuadraticAlgebra R a b) := by
  intro hnz
  let u : QuadraticAlgebra R a b := ω - algebraMap R _ r
  let v : QuadraticAlgebra R a b := ω - algebraMap R _ s
  have hu : u ≠ 0 := fun h ↦ by have him := congrArg im h; simp [u] at him
  have hv : v ≠ 0 := fun h ↦ by have him := congrArg im h; simp [v] at him
  have huv : u * v = 0 := by
    ext <;> simp [u, v, ha, hb]
    ring
  rcases hnz.eq_zero_or_eq_zero_of_mul_eq_zero huv with h0 | h0
  · exact hu h0
  · exact hv h0

/-- Over a nontrivial commutative ring `R`, a split quadratic algebra `QuadraticAlgebra R a b`
(`a = -(r * s)`, `b = r + s`) admits no `IsStrictOrderedRing` structure at all. -/
theorem false_of_isStrictOrderedRing_of_roots {R : Type*} [CommRing R] [Nontrivial R]
    {a b r s : R} (ha : a = -(r * s)) (hb : b = r + s)
    [LinearOrder (QuadraticAlgebra R a b)] [IsStrictOrderedRing (QuadraticAlgebra R a b)] :
    False :=
  not_noZeroDivisors_of_roots ha hb inferInstance

/-- The split-complex algebra `QuadraticAlgebra R 1 0` over any nontrivial commutative ring `R`
admits no `IsStrictOrderedRing` structure. -/
theorem false_of_isStrictOrderedRing_splitComplex (R : Type*) [CommRing R] [Nontrivial R]
    [LinearOrder (QuadraticAlgebra R 1 0)] [IsStrictOrderedRing (QuadraticAlgebra R 1 0)] :
    False :=
  false_of_isStrictOrderedRing_of_roots (a := (1 : R)) (b := (0 : R)) (r := (1 : R)) (s := (-1 : R))
    (by ring) (by ring)

/-- The dual-number algebra `QuadraticAlgebra R 0 0` over any nontrivial commutative ring `R`
admits no `IsStrictOrderedRing` structure. -/
theorem false_of_isStrictOrderedRing_dualNumber (R : Type*) [CommRing R] [Nontrivial R]
    [LinearOrder (QuadraticAlgebra R 0 0)] [IsStrictOrderedRing (QuadraticAlgebra R 0 0)] :
    False :=
  false_of_isStrictOrderedRing_of_roots (a := (0 : R)) (b := (0 : R)) (r := (0 : R)) (s := (0 : R))
    (by ring) (by ring)

end OrderedObstructions

/-! ### 4. Real and square-root-closed ordered-field embeddings -/

section RealEmbeddings

private theorem four_ne_zero {L : Type*} [Field L] [NeZero (2 : L)] : (4 : L) ≠ 0 := by
  rw [show (4 : L) = 2 * 2 by norm_num]
  exact mul_ne_zero two_ne_zero two_ne_zero

private theorem lift_root_eq_of_sq_eq_discr {K L : Type*} [CommRing K] [Field L]
    [NeZero (2 : L)] [Algebra K L] {a b : K} {d : L}
    (hd : d ^ 2 = algebraMap K L (discr a b)) :
    let r : L := (algebraMap K L b + d) / 2
    r * r = a • (1 : L) + b • r := by
  intro r
  have hdL : d ^ 2 = algebraMap K L b ^ 2 + 4 * algebraMap K L a := by
    simpa [discr_def, map_ofNat] using hd
  simp only [Algebra.smul_def, mul_one]
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (four_ne_zero (L := L))
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  have hr2 : 4 * (r * r) = (algebraMap K L b + d) ^ 2 := by dsimp [r]; field_simp; ring
  have hr1 : 4 * (algebraMap K L b * r) = 2 * algebraMap K L b * (algebraMap K L b + d) := by
    dsimp [r]; field_simp; ring
  linear_combination hdL + hr2 - hr1

private theorem algHom_mem_two_roots {K L : Type*} [CommRing K] [CommRing L] [IsDomain L]
    [Algebra K L] {a b : K} {r s : L} (ha : algebraMap K L a = -(r * s))
    (hb : algebraMap K L b = r + s) (f : QuadraticAlgebra K a b →ₐ[K] L) :
    f ω = r ∨ f ω = s := by
  have hω : (f ω) ^ 2 = algebraMap K L a + algebraMap K L b * f ω := by
    have h0 := congrArg f (omega_pow_two_eq_add (R := K) (a := a) (b := b))
    simpa [Algebra.smul_def] using h0
  have hmul : (f ω - r) * (f ω - s) = 0 := by
    rw [ha, hb] at hω
    linear_combination hω
  rcases mul_eq_zero.mp hmul with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Over any commutative ring `K` and any field `L` with `2 ≠ 0` equipped with `Algebra K L`,
when `discr a b = 0`, the unique `K`-algebra homomorphism `QuadraticAlgebra K a b →ₐ[K] L`,
sending `ω` to `algebraMap K L b / 2`. -/
noncomputable def algHomOfDiscrEqZero {K L : Type*} [CommRing K] [Field L] [NeZero (2 : L)]
    [Algebra K L] {a b : K} (hd : discr a b = 0) :
    QuadraticAlgebra K a b →ₐ[K] L :=
  lift ⟨algebraMap K L b / 2, by
    simpa [add_zero] using
      lift_root_eq_of_sq_eq_discr (L := L) (d := 0) (by rw [hd, map_zero, zero_pow two_ne_zero])⟩

/-- Explicit evaluation formula for `PaperLib.QuadraticAlgebra.algHomOfDiscrEqZero`. -/
theorem algHomOfDiscrEqZero_def {K L : Type*} [CommRing K] [Field L] [NeZero (2 : L)]
    [Algebra K L] {a b : K} (hd : discr a b = 0) (z : QuadraticAlgebra K a b) :
    algHomOfDiscrEqZero (L := L) hd z =
      algebraMap K L z.re + algebraMap K L z.im * (algebraMap K L b / 2) := by
  simp [algHomOfDiscrEqZero, Algebra.smul_def]

/-- When `discr a b = 0`, `PaperLib.QuadraticAlgebra.algHomOfDiscrEqZero hd` sends `ω` to
`algebraMap K L b / 2`. -/
@[simp, grind =]
theorem algHomOfDiscrEqZero_omega {K L : Type*} [CommRing K] [Field L] [NeZero (2 : L)]
    [Algebra K L] {a b : K} (hd : discr a b = 0) :
    algHomOfDiscrEqZero (L := L) hd ω = algebraMap K L b / 2 := by
  simp [algHomOfDiscrEqZero]

/-- Over any commutative ring `K` and any field `L` with `2 ≠ 0` equipped with `Algebra K L`,
when `discr a b = 0`, every `K`-algebra homomorphism `QuadraticAlgebra K a b →ₐ[K] L` equals
`PaperLib.QuadraticAlgebra.algHomOfDiscrEqZero hd`. -/
theorem algHom_eq_algHomOfDiscrEqZero {K L : Type*} [CommRing K] [Field L] [NeZero (2 : L)]
    [Algebra K L] {a b : K} (hd : discr a b = 0) (f : QuadraticAlgebra K a b →ₐ[K] L) :
    f = algHomOfDiscrEqZero hd := by
  have hdL : algebraMap K L b ^ 2 + 4 * algebraMap K L a = 0 := by
    simpa [discr_def, map_ofNat] using congrArg (algebraMap K L) hd
  have hω : (f ω) ^ 2 = algebraMap K L a + algebraMap K L b * f ω := by
    simpa [Algebra.smul_def] using congrArg f (omega_pow_two_eq_add (R := K) (a := a) (b := b))
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  have hsq : 4 * (f ω - algebraMap K L b / 2) ^ 2 = 0 := by
    have hr : 4 * (algebraMap K L b / 2) ^ 2 = algebraMap K L b ^ 2 := by field_simp; ring
    have hrb : 4 * (f ω * (algebraMap K L b / 2)) = 2 * algebraMap K L b * f ω := by
      field_simp; ring
    linear_combination 4 * hω + hdL + hr - 2 * hrb
  have hdiff : f ω - algebraMap K L b / 2 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (four_ne_zero (L := L)))
  exact algHom_ext ((sub_eq_zero.mp hdiff).trans (algHomOfDiscrEqZero_omega (L := L) hd).symm)

/-- Over any commutative ring `K` and any field `L` with `2 ≠ 0` equipped with `Algebra K L`,
when `discr a b = 0`, every `K`-algebra homomorphism `QuadraticAlgebra K a b →ₐ[K] L` maps `ω`
to `algebraMap K L b / 2`. -/
theorem algHom_omega_eq_of_discr_eq_zero {K L : Type*} [CommRing K] [Field L] [NeZero (2 : L)]
    [Algebra K L] {a b : K} (hd : discr a b = 0) (f : QuadraticAlgebra K a b →ₐ[K] L) :
    f ω = algebraMap K L b / 2 := by
  rw [algHom_eq_algHomOfDiscrEqZero hd f, algHomOfDiscrEqZero_omega]

/-- Over any commutative ring `K` and any field `L` with `2 ≠ 0` equipped with `Algebra K L`,
when `discr a b = 0`, there is a unique `K`-algebra homomorphism
`QuadraticAlgebra K a b →ₐ[K] L`. -/
theorem natCard_algHom_of_discr_eq_zero {K L : Type*} [CommRing K] [Field L] [NeZero (2 : L)]
    [Algebra K L] {a b : K} (hd : discr a b = 0) :
    Nat.card (QuadraticAlgebra K a b →ₐ[K] L) = 1 :=
  have : Unique (QuadraticAlgebra K a b →ₐ[K] L) :=
    ⟨⟨algHomOfDiscrEqZero hd⟩, algHom_eq_algHomOfDiscrEqZero hd⟩
  Nat.card_unique

section GeneralExtension

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] [Algebra K L]
  (hmap : StrictMono (algebraMap K L)) (hsq : ∀ {c : L}, 0 ≤ c → IsSquare c) {a b : K}

include hmap hsq in
omit [IsStrictOrderedRing K] in
/-- Over a linearly ordered field `K` embedding strictly monotonically into a strictly ordered
field `L` where nonnegative elements are squares, `QuadraticAlgebra K a b` admits a `K`-algebra
homomorphism into `L` if and only if `0 ≤ discr a b`. -/
theorem nonempty_algHom_iff_discr_nonneg :
    Nonempty (QuadraticAlgebra K a b →ₐ[K] L) ↔ 0 ≤ discr a b := by
  constructor
  · rintro ⟨f⟩
    by_contra! hd
    exact (isEmpty_algHom_of_discr_neg hmap hd).false f
  · intro hd
    have hdL : 0 ≤ algebraMap K L (discr a b) := by simpa using hmap.monotone hd
    obtain ⟨d, _, hd2⟩ := (hsq hdL).exists_nonneg_sq
    exact ⟨lift ⟨(algebraMap K L b + d) / 2, lift_root_eq_of_sq_eq_discr hd2⟩⟩

include hmap hsq in
/-- When `0 < discr a b`, there are exactly `2` `K`-algebra homomorphisms
`QuadraticAlgebra K a b →ₐ[K] L`. -/
theorem natCard_algHom_of_discr_pos (hd : 0 < discr a b) :
    Nat.card (QuadraticAlgebra K a b →ₐ[K] L) = 2 := by
  have hdL : 0 < algebraMap K L (discr a b) := by simpa using hmap hd
  obtain ⟨d, _, hd2⟩ := (hsq hdL.le).exists_nonneg_sq
  have hd0 : d ≠ 0 := fun h ↦ hdL.ne' (by rw [← hd2, h]; ring)
  let r : L := (algebraMap K L b + d) / 2
  let s : L := (algebraMap K L b - d) / 2
  have hdL_eq : d ^ 2 = algebraMap K L b ^ 2 + 4 * algebraMap K L a := by
    simpa [discr_def, map_ofNat] using hd2
  have ha : algebraMap K L a = -(r * s) := by
    apply eq_of_sub_eq_zero
    apply mul_left_cancel₀ (four_ne_zero (L := L))
    have hrs4 : 4 * (r * s) = algebraMap K L b ^ 2 - d ^ 2 := by
      dsimp [r, s]
      ring
    linear_combination hrs4 - hdL_eq
  have hb : algebraMap K L b = r + s := by dsimp [r, s]; ring
  have hrs : r ≠ s := by
    intro h
    apply hd0
    dsimp [r, s] at h
    linear_combination h
  let fr : QuadraticAlgebra K a b →ₐ[K] L :=
    lift ⟨r, by simp only [Algebra.smul_def, mul_one, ha, hb]; ring⟩
  let fs : QuadraticAlgebra K a b →ₐ[K] L :=
    lift ⟨s, by simp only [Algebra.smul_def, mul_one, ha, hb]; ring⟩
  rw [Nat.card_eq_two_iff' fr]
  refine ⟨fs, fun h ↦ hrs ?_, fun f hf ↦ ?_⟩
  · simpa [fr, fs] using congrArg (fun g : QuadraticAlgebra K a b →ₐ[K] L ↦ g ω) h.symm
  · rcases algHom_mem_two_roots ha hb f with h1 | h2
    · exact False.elim (hf (algHom_ext (by simpa [fr] using h1)))
    · exact algHom_ext (by simpa [fs] using h2)

end GeneralExtension

section SelfAndReal

/-- Over any field `K` with `2 ≠ 0`, when `discr a b = 0`, every `K`-algebra endomorphism
`QuadraticAlgebra K a b →ₐ[K] K` maps `ω` to `b / 2`. -/
theorem algHom_self_omega_eq_of_discr_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {a b : K}
    (hd : discr a b = 0) (f : QuadraticAlgebra K a b →ₐ[K] K) :
    f ω = b / 2 := by
  rw [algHom_omega_eq_of_discr_eq_zero hd f, Algebra.algebraMap_self, RingHom.id_apply]

/-- Over any field `K` with `2 ≠ 0`, `discr a b = 0` yields a unique `K`-algebra endomorphism
`QuadraticAlgebra K a b →ₐ[K] K`. -/
theorem natCard_algHom_self_of_discr_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {a b : K}
    (hd : discr a b = 0) :
    Nat.card (QuadraticAlgebra K a b →ₐ[K] K) = 1 :=
  natCard_algHom_of_discr_eq_zero (L := K) hd

/-- Over any commutative ring `K` equipped with `Algebra K ℝ`, when `discr a b = 0`, every
`K`-algebra homomorphism `QuadraticAlgebra K a b →ₐ[K] ℝ` maps `ω` to
`algebraMap K ℝ b / 2`. -/
theorem algHom_real_omega_eq_of_discr_eq_zero {K : Type*} [CommRing K] [Algebra K ℝ] {a b : K}
    (hd : discr a b = 0) (f : QuadraticAlgebra K a b →ₐ[K] ℝ) :
    f ω = algebraMap K ℝ b / 2 :=
  algHom_omega_eq_of_discr_eq_zero hd f

/-- Over any commutative ring `K` equipped with `Algebra K ℝ`, `discr a b = 0` yields a unique
`K`-algebra homomorphism `QuadraticAlgebra K a b →ₐ[K] ℝ`. -/
theorem natCard_algHom_real_of_discr_eq_zero {K : Type*} [CommRing K] [Algebra K ℝ] {a b : K}
    (hd : discr a b = 0) :
    Nat.card (QuadraticAlgebra K a b →ₐ[K] ℝ) = 1 :=
  natCard_algHom_of_discr_eq_zero hd

/-- Over any preordered commutative ring `K` equipped with a strictly monotone `Algebra K ℝ`,
`discr a b < 0` yields `0` real `K`-embeddings `QuadraticAlgebra K a b →ₐ[K] ℝ`. -/
theorem natCard_algHom_real_of_discr_neg {K : Type*} [CommRing K] [Preorder K] [Algebra K ℝ]
    (hmap : StrictMono (algebraMap K ℝ)) {a b : K} (hd : discr a b < 0) :
    Nat.card (QuadraticAlgebra K a b →ₐ[K] ℝ) = 0 :=
  natCard_algHom_of_discr_neg hmap hd

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b : K}

/-- Over a square-root-closed strictly ordered field `K`, `QuadraticAlgebra K a b →ₐ[K] K` is
nonempty if and only if `0 ≤ discr a b`. -/
theorem nonempty_algHom_self_iff_discr_nonneg (hsq : ∀ {c : K}, 0 ≤ c → IsSquare c) :
    Nonempty (QuadraticAlgebra K a b →ₐ[K] K) ↔ 0 ≤ discr a b :=
  nonempty_algHom_iff_discr_nonneg strictMono_id hsq

/-- Over a square-root-closed strictly ordered field `K`, `0 < discr a b` yields exactly `2`
`K`-algebra homomorphisms `QuadraticAlgebra K a b →ₐ[K] K`. -/
theorem natCard_algHom_self_of_discr_pos (hsq : ∀ {c : K}, 0 ≤ c → IsSquare c)
    (hd : 0 < discr a b) :
    Nat.card (QuadraticAlgebra K a b →ₐ[K] K) = 2 :=
  natCard_algHom_of_discr_pos strictMono_id hsq hd

/-- Over a strictly ordered field `K`, `discr a b < 0` yields `0` `K`-algebra homomorphisms
`QuadraticAlgebra K a b →ₐ[K] K`. -/
theorem natCard_algHom_self_of_discr_neg (hd : discr a b < 0) :
    Nat.card (QuadraticAlgebra K a b →ₐ[K] K) = 0 :=
  natCard_algHom_of_discr_neg (S := K) strictMono_id hd

private theorem real_forall_nonneg_isSquare {c : ℝ} (hc : 0 ≤ c) : IsSquare c :=
  ⟨Real.sqrt c, (Real.mul_self_sqrt hc).symm⟩

omit [IsStrictOrderedRing K] in
/-- Over a linearly ordered field `K` equipped with a strictly monotone `Algebra K ℝ`,
`QuadraticAlgebra K a b` admits a real `K`-embedding into `ℝ` iff `0 ≤ discr a b`. -/
theorem nonempty_algHom_real_iff_discr_nonneg [Algebra K ℝ]
    (hmap : StrictMono (algebraMap K ℝ)) :
    Nonempty (QuadraticAlgebra K a b →ₐ[K] ℝ) ↔ 0 ≤ discr a b :=
  nonempty_algHom_iff_discr_nonneg hmap real_forall_nonneg_isSquare

/-- Over a strictly ordered field `K` equipped with a strictly monotone `Algebra K ℝ`,
`0 < discr a b` yields exactly `2` real `K`-embeddings `QuadraticAlgebra K a b →ₐ[K] ℝ`. -/
theorem natCard_algHom_real_of_discr_pos [Algebra K ℝ]
    (hmap : StrictMono (algebraMap K ℝ)) (hd : 0 < discr a b) :
    Nat.card (QuadraticAlgebra K a b →ₐ[K] ℝ) = 2 :=
  natCard_algHom_of_discr_pos hmap real_forall_nonneg_isSquare hd

end SelfAndReal

end RealEmbeddings

/-! ### 5. Complexification isomorphism, positive-discriminant splitting, and square roots -/

section ComplexificationAndSplitting

section NeZeroTwoField

variable {R : Type*} [Field R] [NeZero (2 : R)]

/-- Over any field `R` with `2 ≠ 0`, explicit `R`-algebra isomorphism
`QuadraticAlgebra R (-1) 0 ≃ₐ[R] QuadraticAlgebra R a b` from any nonzero `u : R` satisfying
`u ^ 2 = -discr a b`, sending `ω ↦ (2 / u) • ω + algebraMap R _ (-b / u)`. -/
def algEquivComplexOfNegDiscr {a b : R} (u : R) (hu0 : u ≠ 0) (hu : u ^ 2 = -discr a b) :
    QuadraticAlgebra R (-1) 0 ≃ₐ[R] QuadraticAlgebra R a b :=
  changeGeneratorEquiv a b (Units.mk0 (2 / u) (div_ne_zero (NeZero.ne 2) hu0)) (-b / u)
    (by
      have hdiscr : b ^ 2 + 4 * a = -u ^ 2 := by rw [← discr_def, hu, neg_neg]
      rw [Units.val_mk0]
      field_simp [hu0]
      linear_combination -hdiscr)
    (by rw [Units.val_mk0]; field_simp [hu0]; ring)

/-- Definitional expansion of `PaperLib.QuadraticAlgebra.algEquivComplexOfNegDiscr`. -/
theorem algEquivComplexOfNegDiscr_def {a b : R} (u : R) (hu0 : u ≠ 0)
    (hu : u ^ 2 = -discr a b) :
    algEquivComplexOfNegDiscr u hu0 hu =
      changeGeneratorEquiv a b (Units.mk0 (2 / u) (div_ne_zero (NeZero.ne 2) hu0)) (-b / u)
        (by
          have hdiscr : b ^ 2 + 4 * a = -u ^ 2 := by rw [← discr_def, hu, neg_neg]
          rw [Units.val_mk0]
          field_simp [hu0]
          linear_combination -hdiscr)
        (by rw [Units.val_mk0]; field_simp [hu0]; ring) := by
  ext z <;> simp [algEquivComplexOfNegDiscr]

/-- Real coordinate of `algEquivComplexOfNegDiscr u hu0 hu z`. -/
@[simp, grind =]
theorem algEquivComplexOfNegDiscr_apply_re {a b : R} (u : R) (hu0 : u ≠ 0)
    (hu : u ^ 2 = -discr a b) (z : QuadraticAlgebra R (-1) 0) :
    (algEquivComplexOfNegDiscr u hu0 hu z).re = z.re - (b / u) * z.im := by
  simp [algEquivComplexOfNegDiscr]
  ring

/-- Imaginary coordinate of `algEquivComplexOfNegDiscr u hu0 hu z`. -/
@[simp, grind =]
theorem algEquivComplexOfNegDiscr_apply_im {a b : R} (u : R) (hu0 : u ≠ 0)
    (hu : u ^ 2 = -discr a b) (z : QuadraticAlgebra R (-1) 0) :
    (algEquivComplexOfNegDiscr u hu0 hu z).im = (2 / u) * z.im := by
  simp [algEquivComplexOfNegDiscr]
  ring

/-- `algEquivComplexOfNegDiscr u hu0 hu` sends `ω` to `(2 / u) • ω + algebraMap R _ (-b / u)`. -/
@[simp, grind =]
theorem algEquivComplexOfNegDiscr_omega {a b : R} (u : R) (hu0 : u ≠ 0)
    (hu : u ^ 2 = -discr a b) :
    algEquivComplexOfNegDiscr u hu0 hu ω =
      (2 / u) • (ω : QuadraticAlgebra R a b) + algebraMap R _ (-b / u) := by
  ext <;> simp [neg_div, sub_eq_add_neg]

/-- Imaginary coordinate of `(algEquivComplexOfNegDiscr u hu0 hu).symm z`. -/
@[simp, grind =]
theorem algEquivComplexOfNegDiscr_symm_apply_im {a b : R} (u : R) (hu0 : u ≠ 0)
    (hu : u ^ 2 = -discr a b) (z : QuadraticAlgebra R a b) :
    ((algEquivComplexOfNegDiscr u hu0 hu).symm z).im = (u / 2) * z.im := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hz := AlgEquiv.apply_symm_apply (algEquivComplexOfNegDiscr u hu0 hu) z
  have him := congrArg im hz
  rw [algEquivComplexOfNegDiscr_apply_im] at him
  have him' : (2 / u) * ((algEquivComplexOfNegDiscr u hu0 hu).symm z).im = z.im := him
  calc
    ((algEquivComplexOfNegDiscr u hu0 hu).symm z).im
        = (u / 2) * ((2 / u) * ((algEquivComplexOfNegDiscr u hu0 hu).symm z).im) := by
          field_simp [hu0, h2]
    _ = (u / 2) * z.im := by rw [him']

/-- Real coordinate of `(algEquivComplexOfNegDiscr u hu0 hu).symm z`. -/
@[simp, grind =]
theorem algEquivComplexOfNegDiscr_symm_apply_re {a b : R} (u : R) (hu0 : u ≠ 0)
    (hu : u ^ 2 = -discr a b) (z : QuadraticAlgebra R a b) :
    ((algEquivComplexOfNegDiscr u hu0 hu).symm z).re = z.re + (b / 2) * z.im := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hz := AlgEquiv.apply_symm_apply (algEquivComplexOfNegDiscr u hu0 hu) z
  have hre := congrArg re hz
  rw [algEquivComplexOfNegDiscr_apply_re, algEquivComplexOfNegDiscr_symm_apply_im] at hre
  calc
    ((algEquivComplexOfNegDiscr u hu0 hu).symm z).re
        = (((algEquivComplexOfNegDiscr u hu0 hu).symm z).re - (b / u) * ((u / 2) * z.im)) +
            (b / 2) * z.im := by field_simp [hu0, h2]; ring
    _ = z.re + (b / 2) * z.im := by rw [hre]

/-- The inverse of `algEquivComplexOfNegDiscr u hu0 hu` sends `ω` to
`(u / 2) • ω + algebraMap R _ (b / 2)`. -/
@[simp, grind =]
theorem algEquivComplexOfNegDiscr_symm_omega {a b : R} (u : R) (hu0 : u ≠ 0)
    (hu : u ^ 2 = -discr a b) :
    (algEquivComplexOfNegDiscr u hu0 hu).symm ω =
      (u / 2) • (ω : QuadraticAlgebra R (-1) 0) + algebraMap R _ (b / 2) := by
  ext <;> simp

end NeZeroTwoField

section SqrtClosedOrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over an ordered field `R` in which every nonnegative element is a square,
`QuadraticAlgebra R a b` splits as `R × R` whenever `0 < discr a b`. -/
theorem nonempty_algEquiv_prod_of_discr_pos {a b : R} (hsq : ∀ {c : R}, 0 ≤ c → IsSquare c)
    (hd : 0 < discr a b) :
    Nonempty (QuadraticAlgebra R a b ≃ₐ[R] R × R) := by
  obtain ⟨u, hu⟩ := hsq hd.le
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hd.ne' hu
  rw [nonempty_algEquiv_prod_iff_exists_distinct_roots]
  refine ⟨(b + u) / 2, (b - u) / 2, ?_, ?_, ?_⟩
  · intro heq
    have : u = 0 := by linarith
    exact hu0 this
  · rw [discr_def] at hu
    have h4a : 4 * a = u * u - b ^ 2 := by linarith
    field_simp
    linear_combination h4a
  · field_simp
    ring

/-- Over an ordered field `R` in which every nonnegative element is a square,
`QuadraticAlgebra R a b` splits as `R × R` if and only if `0 < discr a b`. -/
theorem nonempty_algEquiv_prod_iff_discr_pos {a b : R} (hsq : ∀ {c : R}, 0 ≤ c → IsSquare c) :
    Nonempty (QuadraticAlgebra R a b ≃ₐ[R] R × R) ↔ 0 < discr a b := by
  refine ⟨fun h ↦ ?_, nonempty_algEquiv_prod_of_discr_pos hsq⟩
  have : NeZero (2 : R) := ⟨two_ne_zero⟩
  rcases lt_trichotomy (discr a b) 0 with hd | hd | hd
  · exact False.elim (not_isField_of_nonempty_algEquiv_prod h (isField_of_discr_neg hd))
  · obtain ⟨e⟩ := nonempty_algEquiv_dualNumber_iff_discr_eq_zero.mpr hd
    exact False.elim ((isEmpty_algEquiv_dualNumber_of_nonempty_algEquiv_prod h).false e)
  · exact hd

/-- Over an ordered field `R` in which every nonnegative element is a square, every element of
`QuadraticAlgebra R a b` has a square root whenever `discr a b < 0`. -/
theorem isSquare_of_discr_neg {a b : R} (hsq : ∀ {c : R}, 0 ≤ c → IsSquare c)
    (hd : discr a b < 0) (z : QuadraticAlgebra R a b) : IsSquare z := by
  have : NeZero (2 : R) := ⟨two_ne_zero⟩
  obtain ⟨u, hu⟩ := hsq (neg_pos.mpr hd).le
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hd.ne (neg_eq_zero.mp hu)
  let e := algEquivComplexOfNegDiscr (a := a) (b := b) u hu0 (by rw [sq, hu])
  obtain ⟨w, hw⟩ := isSquare_of_forall_nonneg_isSquare (e.symm z) hsq
  refine ⟨e w, ?_⟩
  rw [← map_mul, ← hw, AlgEquiv.apply_symm_apply]

end SqrtClosedOrderedField

end ComplexificationAndSplitting

/-! ### 6. Arithmetic realizations over `ℤ` and `ℚ` -/

section Examples

/-- In `ℤ[i] = QuadraticAlgebra ℤ (-1) 0`, the discriminant is `-4 < 0`. -/
theorem discr_gaussianInt_neg : discr (-1 : ℤ) 0 < 0 := by
  rw [discr_def]
  norm_num

/-- Strict Cauchy–Schwarz inequality in `ℤ[i] = QuadraticAlgebra ℤ (-1) 0`:
for `x = ⟨1, 2⟩` and `y = ⟨3, 4⟩`, `trace (x * star y) ^ 2 < 4 * norm x * norm y`. -/
theorem sq_trace_mul_star_lt_four_mul_norm_gaussianInt :
    let x : QuadraticAlgebra ℤ (-1) 0 := ⟨1, 2⟩
    let y : QuadraticAlgebra ℤ (-1) 0 := ⟨3, 4⟩
    trace (x * star y) ^ 2 < 4 * norm x * norm y :=
  (sq_trace_mul_star_lt_four_mul_norm_iff discr_gaussianInt_neg ⟨1, 2⟩ ⟨3, 4⟩).mpr (by norm_num)

/-- Equality case of Cauchy–Schwarz in `ℤ[i] = QuadraticAlgebra ℤ (-1) 0`:
for `x = ⟨1, 2⟩` and `y = ⟨2, 4⟩`, `trace (x * star y) ^ 2 = 4 * norm x * norm y`. -/
theorem sq_trace_mul_star_eq_four_mul_norm_gaussianInt :
    let x : QuadraticAlgebra ℤ (-1) 0 := ⟨1, 2⟩
    let y : QuadraticAlgebra ℤ (-1) 0 := ⟨2, 4⟩
    trace (x * star y) ^ 2 = 4 * norm x * norm y :=
  (sq_trace_mul_star_eq_four_mul_norm_iff discr_gaussianInt_neg ⟨1, 2⟩ ⟨2, 4⟩).mpr (by norm_num)

/-- There is no `ℤ`-algebra homomorphism from `ℤ[i] = QuadraticAlgebra ℤ (-1) 0` into `ℝ`. -/
theorem isEmpty_algHom_gaussianInt_real :
    IsEmpty (QuadraticAlgebra ℤ (-1) 0 →ₐ[ℤ] ℝ) :=
  isEmpty_algHom_of_discr_neg Int.cast_strictMono discr_gaussianInt_neg

/-- In `ℚ(√5) = QuadraticAlgebra ℚ 5 0`, the discriminant is `20 > 0`. -/
theorem discr_ratSqrtFive_pos : 0 < discr (5 : ℚ) 0 := by
  rw [discr_def]
  norm_num

/-- `ℚ(√5) = QuadraticAlgebra ℚ 5 0` has exactly `2` real `ℚ`-embeddings into `ℝ`. -/
theorem natCard_algHom_ratSqrtFive_real :
    Nat.card (QuadraticAlgebra ℚ 5 0 →ₐ[ℚ] ℝ) = 2 :=
  natCard_algHom_real_of_discr_pos Rat.cast_strictMono discr_ratSqrtFive_pos

/-- The degenerate algebra `QuadraticAlgebra ℚ 0 0` has a unique real `ℚ`-embedding into `ℝ`. -/
theorem natCard_algHom_ratDegenerate_real :
    Nat.card (QuadraticAlgebra ℚ 0 0 →ₐ[ℚ] ℝ) = 1 :=
  natCard_algHom_real_of_discr_eq_zero (by rw [discr_def]; norm_num)

/-- In `QuadraticAlgebra ℚ 1 0` (where `discr > 0`), `⟨0, 2⟩` has strictly negative norm `-4`. -/
theorem norm_mk_zero_two_ratOneZero_lt_zero : norm (⟨0, 2⟩ : QuadraticAlgebra ℚ 1 0) < 0 := by
  rw [norm_def]
  norm_num

/-- `ℚ[i] = QuadraticAlgebra ℚ (-1) 0` is a field. -/
theorem isField_ratGaussian : IsField (QuadraticAlgebra ℚ (-1) 0) :=
  isField_of_discr_neg (by rw [discr_def]; norm_num)

/-- `ℚ[i] = QuadraticAlgebra ℚ (-1) 0` has no real `ℚ`-embeddings into `ℝ`. -/
theorem isEmpty_algHom_ratGaussian_real : IsEmpty (QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] ℝ) :=
  isEmpty_algHom_of_discr_neg Rat.cast_strictMono (by rw [discr_def]; norm_num)

/-- The number of real `ℚ`-embeddings of `ℚ[i] = QuadraticAlgebra ℚ (-1) 0` into `ℝ` is `0`. -/
theorem natCard_algHom_ratGaussian_real :
    Nat.card (QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] ℝ) = 0 :=
  natCard_algHom_real_of_discr_neg Rat.cast_strictMono (by rw [discr_def]; norm_num)

end Examples

end PaperLib.QuadraticAlgebra
