module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Moments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Adapted
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Polynomial

/-!
# Ordered-Field Bridge for Sign-Determination Matrices and Tarski Queries

This module bridges rational sign-determination moment matrices (`TauCeti.SignDetermination`)
with polynomial sign partitions and Tarski queries over arbitrary linear ordered fields and
ordered integral domains.

## Main definitions and results

* `PaperLib.Geometry.TarskiSignCoxeterRootInterop.threeWaySignCounts`: single-polynomial
  `{-, 0, +}` sign partition on a finite point set, with monotonicity, negation symmetry,
  order-homomorphism invariance, and cleared-denominator integer recovery
  (`signCount_partition_signSum_identity`).
* `PaperLib.Geometry.TarskiSignCoxeterRootInterop.signMatrixOver` and `signInverseOver`:
  canonical rational-cast lifts of the one-coordinate sign matrix and its Lagrange inverse to a
  characteristic-zero field `K`, together with two-sided invertibility and closed-form Tarski
  query recovery (`signMatrix_signInverse_tarskiRecover_simp`,
  `tarskiQuery_threeWay_recovery_orderedField`, `tarskiQuery_signCount_pos_iff_orderedField`).
* `PaperLib.Geometry.TarskiSignCoxeterRootInterop.fullMatrixOver` and `fullInverseOver`:
  tensor-power ternary moment matrices over a characteristic-zero field `K`, two-sided
  invertibility and reindexed square unit characterization (`fullMatrix_invertible_orderedField`),
  adapted submatrix invertibility, functorial ring-homomorphism transport, and Tarski query
  preservation under strictly monotone homomorphisms when all roots lift.
* Concrete non-vacuity and sharpness examples over `ℚ` and arbitrary linear ordered fields.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Polynomial SignType
open scoped Matrix

namespace PaperLib.Geometry.TarskiSignCoxeterRootInterop

/-! ### Section 1: Single-polynomial `{-, 0, +}` sign partition and integer moments -/

section SinglePartition

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The multiplicity of points in `Z` where a single polynomial `q` takes sign `s`. -/
noncomputable def threeWaySignCounts (Z : Finset R) (q : R[X]) (s : SignType) : ℕ :=
  Finset.signCount Z (fun _ : Fin 1 => q) (fun _ => s)

/-- Unapplied definitional equation for `threeWaySignCounts`. -/
theorem threeWaySignCounts_def (Z : Finset R) (q : R[X]) :
    threeWaySignCounts Z q = fun s => Finset.signCount Z (fun _ : Fin 1 => q) (fun _ => s) := by
  rfl

/-- Pointwise evaluation of `threeWaySignCounts` as a `Fin 1` sign count. -/
@[grind =]
theorem threeWaySignCounts_apply (Z : Finset R) (q : R[X]) (s : SignType) :
    threeWaySignCounts Z q s = Finset.signCount Z (fun _ : Fin 1 => q) (fun _ => s) := by
  rfl

/-- Cardinality characterization of single-polynomial sign counts via filtering `Z`. -/
theorem threeWaySignCounts_eq_card_filter (Z : Finset R) (q : R[X]) (s : SignType) :
    threeWaySignCounts Z q s = (Z.filter fun x => SignType.sign (q.eval x) = s).card := by
  classical
  rw [threeWaySignCounts_apply, Finset.signCount_eq_card_filter]
  congr 1
  ext x
  simp

/-- Positivity of a single-polynomial sign count is equivalent to realization in `Z`. -/
theorem threeWaySignCounts_pos_iff (Z : Finset R) (q : R[X]) (s : SignType) :
    0 < threeWaySignCounts Z q s ↔ ∃ x ∈ Z, SignType.sign (q.eval x) = s := by
  rw [threeWaySignCounts_apply, Finset.signCount_pos]
  simp

/-- Every single-polynomial sign count vanishes on the empty point set. -/
@[simp, grind =]
theorem threeWaySignCounts_empty (q : R[X]) (s : SignType) :
    threeWaySignCounts (∅ : Finset R) q s = 0 := by
  rw [threeWaySignCounts_apply, Finset.signCount_empty]

/-- Multi-polynomial sign counts are monotone with respect to inclusion of finite point sets. -/
theorem signCount_mono {J : Type*} {Z₁ Z₂ : Finset R} (hZ : Z₁ ⊆ Z₂)
    (Q : J → R[X]) (σ : J → SignType) :
    Finset.signCount Z₁ Q σ ≤ Finset.signCount Z₂ Q σ := by
  classical
  rw [Finset.signCount_eq_card_filter, Finset.signCount_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hZ)

/-- Single-polynomial sign counts are monotone with respect to inclusion of finite point sets. -/
theorem threeWaySignCounts_mono {Z₁ Z₂ : Finset R} (hZ : Z₁ ⊆ Z₂) (q : R[X]) (s : SignType) :
    threeWaySignCounts Z₁ q s ≤ threeWaySignCounts Z₂ q s :=
  signCount_mono hZ (fun _ : Fin 1 => q) (fun _ => s)

/-- Single-polynomial sign counts are preserved by strictly monotone ring homomorphisms. -/
theorem threeWaySignCounts_map_image {S : Type*} [Semiring S] [LinearOrder S] [DecidableEq S]
    {f : R →+* S} (hf : StrictMono f) (Z : Finset R) (q : R[X]) (s : SignType) :
    threeWaySignCounts (Z.image f) (q.map f) s = threeWaySignCounts Z q s := by
  simpa only [threeWaySignCounts_apply] using
    Finset.signCount_map_image hf Z (fun _ : Fin 1 => q) (fun _ => s)

/-- The three-way sign counts partition the finite set `Z`. -/
theorem sum_threeWaySignCounts (Z : Finset R) (q : R[X]) :
    ∑ s : SignType, threeWaySignCounts Z q s = Z.card := by
  classical
  let e : SignType ≃ (Fin 1 → SignType) := (Equiv.funUnique (Fin 1) SignType).symm
  have hsum :
      ∑ s : SignType, threeWaySignCounts Z q s =
        ∑ σ : Fin 1 → SignType, Finset.signCount Z (fun _ : Fin 1 => q) σ := by
    refine Fintype.sum_equiv e _ _ fun s => ?_
    rw [threeWaySignCounts_apply]
    congr 1
  rw [hsum, Finset.sum_signCount]

/-- Positive sign count as cardinality of the strictly positive filter of `Z`. -/
theorem threeWaySignCounts_pos_eq_card_filter (Z : Finset R) (q : R[X]) :
    threeWaySignCounts Z q 1 = (Z.filter fun x => 0 < q.eval x).card := by
  classical
  rw [threeWaySignCounts_eq_card_filter]
  congr 1
  ext x
  simp [sign_eq_one_iff]

/-- Negative sign count as cardinality of the strictly negative filter of `Z`. -/
theorem threeWaySignCounts_neg_eq_card_filter (Z : Finset R) (q : R[X]) :
    threeWaySignCounts Z q (-1) = (Z.filter fun x => q.eval x < 0).card := by
  classical
  rw [threeWaySignCounts_eq_card_filter]
  congr 1
  ext x
  simp [sign_eq_neg_one_iff]

/-- Zero sign count as cardinality of the vanishing filter of `Z`. -/
theorem threeWaySignCounts_zero_eq_card_filter (Z : Finset R) (q : R[X]) :
    threeWaySignCounts Z q 0 = (Z.filter fun x => q.eval x = 0).card := by
  classical
  rw [threeWaySignCounts_eq_card_filter]
  congr 1
  ext x
  simp [sign_eq_zero_iff]

/-- Helper expanding a sum over `SignType` into its three terms `-1`, `0`, `1`. -/
private theorem sum_signType {M : Type*} [AddCommMonoid M] (f : SignType → M) :
    ∑ s : SignType, f s = f (-1) + f 0 + f 1 := by
  rw [SignType.univ_eq]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  abel

end SinglePartition

section OrderedRingPartition

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Negating a polynomial swaps its positive and negative sign counts and fixes the zero count. -/
theorem threeWaySignCounts_neg (Z : Finset R) (q : R[X]) (s : SignType) :
    threeWaySignCounts Z (-q) s = threeWaySignCounts Z q (-s) := by
  classical
  rw [threeWaySignCounts_eq_card_filter, threeWaySignCounts_eq_card_filter]
  congr 1
  ext x
  simp [eval_neg, Left.sign_neg, neg_eq_iff_eq_neg]

end OrderedRingPartition

section CommOrderedRingPartition

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Unification of single-polynomial sign counts, set cardinality, and first two sign moments
over any strictly ordered commutative ring. -/
theorem signCount_partition_signSum_identity (Z : Finset R) (q : R[X]) :
    threeWaySignCounts Z q (-1) + threeWaySignCounts Z q 0 + threeWaySignCounts Z q 1 = Z.card ∧
    (threeWaySignCounts Z q 1 : ℤ) - (threeWaySignCounts Z q (-1) : ℤ) = Finset.signSum Z q ∧
    (threeWaySignCounts Z q (-1) : ℤ) + (threeWaySignCounts Z q 1 : ℤ) =
      Finset.signSum Z (q ^ 2) := by
  classical
  have hpart :
      threeWaySignCounts Z q (-1) + threeWaySignCounts Z q 0 +
        threeWaySignCounts Z q 1 = Z.card := by
    rw [← sum_signType (threeWaySignCounts Z q)]
    exact sum_threeWaySignCounts Z q
  have hdiff :
      (threeWaySignCounts Z q 1 : ℤ) - (threeWaySignCounts Z q (-1) : ℤ) =
        Finset.signSum Z q := by
    rw [Finset.signSum_eq_card_sub_card, threeWaySignCounts_pos_eq_card_filter,
      threeWaySignCounts_neg_eq_card_filter]
  have hsq :
      (threeWaySignCounts Z q (-1) : ℤ) + (threeWaySignCounts Z q 1 : ℤ) =
        Finset.signSum Z (q ^ 2) := by
    rw [Finset.signSum_sq, threeWaySignCounts_neg_eq_card_filter,
      threeWaySignCounts_pos_eq_card_filter]
    have hdisj :
        Disjoint (Z.filter fun x => q.eval x < 0) (Z.filter fun x => 0 < q.eval x) := by
      rw [Finset.disjoint_filter]
      intro x _ hlt hgt
      exact (lt_asymm hlt) hgt
    have hunion :
        (Z.filter fun x => q.eval x < 0) ∪ (Z.filter fun x => 0 < q.eval x) =
          Z.filter fun x => q.eval x ≠ 0 := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
        · exact ⟨hx, hlt.ne⟩
        · exact ⟨hx, hgt.ne'⟩
      · rintro ⟨hx, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, hgt⟩
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj, hunion]
  exact ⟨hpart, hdiff, hsq⟩

/-- Cleared-denominator integer recovery of the vanishing count from cardinality and
`signSum (q^2)`. -/
theorem signCount_zero_eq_card_sub_signSum_sq (Z : Finset R) (q : R[X]) :
    (threeWaySignCounts Z q 0 : ℤ) = (Z.card : ℤ) - Finset.signSum Z (q ^ 2) := by
  obtain ⟨hpart, -, hsq⟩ := signCount_partition_signSum_identity Z q
  omega

/-- Cleared-denominator integer recovery of twice the positive sign count. -/
theorem two_mul_signCount_pos_eq_signSum_sq_add_signSum (Z : Finset R) (q : R[X]) :
    2 * (threeWaySignCounts Z q 1 : ℤ) = Finset.signSum Z (q ^ 2) + Finset.signSum Z q := by
  obtain ⟨-, hdiff, hsq⟩ := signCount_partition_signSum_identity Z q
  omega

/-- Cleared-denominator integer recovery of twice the negative sign count. -/
theorem two_mul_signCount_neg_eq_signSum_sq_sub_signSum (Z : Finset R) (q : R[X]) :
    2 * (threeWaySignCounts Z q (-1) : ℤ) = Finset.signSum Z (q ^ 2) - Finset.signSum Z q := by
  obtain ⟨-, hdiff, hsq⟩ := signCount_partition_signSum_identity Z q
  omega

/-- Root-set specialization of the three-way sign partition and Tarski query identities. -/
theorem tarskiQuery_partition_identity (p q : R[X]) :
    (threeWaySignCounts p.roots.toFinset q (-1) : ℤ) +
      (threeWaySignCounts p.roots.toFinset q 0 : ℤ) +
      (threeWaySignCounts p.roots.toFinset q 1 : ℤ) = Polynomial.tarskiQuery p 1 ∧
    (threeWaySignCounts p.roots.toFinset q 1 : ℤ) -
      (threeWaySignCounts p.roots.toFinset q (-1) : ℤ) = Polynomial.tarskiQuery p q ∧
    (threeWaySignCounts p.roots.toFinset q (-1) : ℤ) +
      (threeWaySignCounts p.roots.toFinset q 1 : ℤ) = Polynomial.tarskiQuery p (q ^ 2) := by
  obtain ⟨hpart, hdiff, hsq⟩ := signCount_partition_signSum_identity p.roots.toFinset q
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.tarskiQuery_one_right]
    exact_mod_cast hpart
  · rw [Polynomial.tarskiQuery_eq_signSum]
    exact hdiff
  · rw [Polynomial.tarskiQuery_eq_signSum]
    exact hsq

end CommOrderedRingPartition

/-! ### Section 2: Ordered-field `signMatrix`, `signInverse`, and Tarski recovery -/

section SignMatrixField

/-- The one-coordinate ternary sign matrix lifted to a characteristic-zero field `K` via
`Rat.castHom K`. -/
def signMatrixOver (K : Type*) [Field K] [CharZero K] : Matrix (Fin 3) SignType K :=
  TauCeti.SignDetermination.signMatrix.map (Rat.castHom K)

/-- Unapplied definitional equation for `signMatrixOver`. -/
theorem signMatrixOver_def (K : Type*) [Field K] [CharZero K] :
    signMatrixOver K = TauCeti.SignDetermination.signMatrix.map (Rat.castHom K) := by
  rfl

/-- Entrywise formula for `signMatrixOver K`. -/
@[simp, grind =]
theorem signMatrixOver_apply {K : Type*} [Field K] [CharZero K] (e : Fin 3) (s : SignType) :
    signMatrixOver K e s = (s : K) ^ e.val := by
  rw [signMatrixOver_def, Matrix.map_apply, TauCeti.SignDetermination.signMatrix_apply, map_pow]
  cases s <;> simp

/-- Over `ℚ`, `signMatrixOver` coincides identically with
`TauCeti.SignDetermination.signMatrix`. -/
@[simp]
theorem signMatrixOver_rat :
    signMatrixOver ℚ = TauCeti.SignDetermination.signMatrix := by
  ext e s
  simp

/-- The inverse of the one-coordinate ternary sign matrix lifted to a characteristic-zero field
`K`. -/
def signInverseOver (K : Type*) [Field K] [CharZero K] : Matrix SignType (Fin 3) K :=
  TauCeti.SignDetermination.signInverse.map (Rat.castHom K)

/-- Unapplied definitional equation for `signInverseOver`. -/
theorem signInverseOver_def (K : Type*) [Field K] [CharZero K] :
    signInverseOver K = TauCeti.SignDetermination.signInverse.map (Rat.castHom K) := by
  rfl

/-- Entrywise formula for `signInverseOver K` via rational cast of Lagrange coefficients. -/
@[simp, grind =]
theorem signInverseOver_apply {K : Type*} [Field K] [CharZero K] (s : SignType) (e : Fin 3) :
    signInverseOver K s e = ((SignType.lagrangeCoeff s e : ℚ) : K) := by
  rw [signInverseOver_def, Matrix.map_apply, TauCeti.SignDetermination.signInverse_apply]
  rfl

/-- Over a characteristic-zero field, entries of `signInverseOver K` equal
`SignType.lagrangeCoeff`. -/
theorem signInverseOver_apply_eq_lagrangeCoeff {K : Type*} [Field K] [CharZero K]
    (s : SignType) (e : Fin 3) :
    signInverseOver K s e = SignType.lagrangeCoeff s e := by
  rw [signInverseOver_apply]
  cases s <;> fin_cases e <;>
    simp [SignType.lagrangeCoeff_zero, SignType.lagrangeCoeff_neg_one, SignType.lagrangeCoeff_one]

/-- Over `ℚ`, `signInverseOver` coincides with `TauCeti.SignDetermination.signInverse`. -/
@[simp]
theorem signInverseOver_rat :
    signInverseOver ℚ = TauCeti.SignDetermination.signInverse := by
  ext s e
  simp

/-- Functorial transport of `signMatrixOver` along a ring homomorphism between fields. -/
theorem signMatrixOver_map_ringHom {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) :
    (signMatrixOver K).map f = signMatrixOver L := by
  ext e s
  simp only [Matrix.map_apply, signMatrixOver_apply, map_pow]
  cases s <;> simp

/-- Functorial transport of `signInverseOver` along a ring homomorphism between fields. -/
theorem signInverseOver_map_ringHom {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) :
    (signInverseOver K).map f = signInverseOver L := by
  ext s e
  simp only [Matrix.map_apply, signInverseOver_apply, map_ratCast]

/-- `signInverseOver K` is a left inverse of `signMatrixOver K` in characteristic zero. -/
@[simp]
theorem signInverseOver_mul_signMatrixOver {K : Type*} [Field K] [CharZero K] :
    signInverseOver K * signMatrixOver K = 1 := by
  rw [signInverseOver_def, signMatrixOver_def, ← Matrix.map_mul,
    TauCeti.SignDetermination.signInverse_mul_signMatrix,
    Matrix.map_one (Rat.castHom K) (map_zero _) (map_one _)]

/-- `signInverseOver K` is a right inverse of `signMatrixOver K` in characteristic zero. -/
@[simp]
theorem signMatrixOver_mul_signInverseOver {K : Type*} [Field K] [CharZero K] :
    signMatrixOver K * signInverseOver K = 1 := by
  rw [signMatrixOver_def, signInverseOver_def, ← Matrix.map_mul,
    TauCeti.SignDetermination.signMatrix_mul_signInverse,
    Matrix.map_one (Rat.castHom K) (map_zero _) (map_one _)]

/-- Left cancellation of `signInverseOver K` against `signMatrixOver K` on vectors. -/
theorem signInverseOver_mulVec_signMatrixOver {K : Type*} [Field K] [CharZero K]
    (v : SignType → K) :
    signInverseOver K *ᵥ (signMatrixOver K *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, signInverseOver_mul_signMatrixOver, Matrix.one_mulVec]

/-- Right cancellation of `signMatrixOver K` against `signInverseOver K` on vectors. -/
theorem signMatrixOver_mulVec_signInverseOver {K : Type*} [Field K] [CharZero K]
    (w : Fin 3 → K) :
    signMatrixOver K *ᵥ (signInverseOver K *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, signMatrixOver_mul_signInverseOver, Matrix.one_mulVec]

/-- Forward relation for `signMatrixOver K` acting on three-way sign counts. -/
theorem signMatrixOver_mulVec_signCount {R K : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [CharZero K] (Z : Finset R) (q : R[X]) :
    signMatrixOver K *ᵥ (fun s : SignType => (threeWaySignCounts Z q s : K)) =
      fun e : Fin 3 => (Finset.signSum Z (q ^ e.val) : K) := by
  obtain ⟨hpart, hdiff, hsq⟩ := signCount_partition_signSum_identity Z q
  ext e
  rw [Matrix.mulVec, dotProduct, sum_signType]
  fin_cases e
  · simp only [Fin.zero_eta, Fin.val_zero, pow_zero, signMatrixOver_apply, one_mul,
      Finset.signSum_one, Int.cast_natCast]
    have hpartK := congrArg (Nat.cast (R := K)) hpart
    push_cast at hpartK
    exact hpartK
  · simp only [Fin.mk_one, Fin.val_one, pow_one, signMatrixOver_apply, SignType.coe_neg_one,
      SignType.coe_zero, SignType.coe_one, zero_mul, add_zero, one_mul]
    have hdiffK := congrArg (Int.cast (R := K)) hdiff
    push_cast at hdiffK
    rw [← hdiffK]
    ring
  · simp only [Fin.reduceFinMk, Fin.val_two, signMatrixOver_apply, SignType.coe_neg_one,
      SignType.coe_zero, SignType.coe_one]
    have hsqK := congrArg (Int.cast (R := K)) hsq
    push_cast at hsqK
    rw [← hsqK]
    ring

/-- Inverting the one-coordinate sign matrix over any characteristic-zero field recovers
the three-way sign counts from the first three sign-sum moments. -/
theorem signInverseOver_mulVec_signSum {R K : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [CharZero K] (Z : Finset R) (q : R[X]) :
    signInverseOver K *ᵥ (fun e : Fin 3 => (Finset.signSum Z (q ^ e.val) : K)) =
      fun s : SignType => (threeWaySignCounts Z q s : K) := by
  rw [← signMatrixOver_mulVec_signCount (K := K) Z q, signInverseOver_mulVec_signMatrixOver]

/-- Closed-form recovery of the zero, positive, and negative sign counts in any
characteristic-zero field `K` from the cardinality and the first two sign sums. -/
theorem signCount_threeWay_recovery_orderedField {R K : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [CharZero K] (Z : Finset R) (q : R[X]) :
    (threeWaySignCounts Z q 0 : K) = (Z.card : K) - (Finset.signSum Z (q ^ 2) : K) ∧
    (threeWaySignCounts Z q 1 : K) =
      ((Finset.signSum Z (q ^ 2) : K) + (Finset.signSum Z q : K)) / 2 ∧
    (threeWaySignCounts Z q (-1) : K) =
      ((Finset.signSum Z (q ^ 2) : K) - (Finset.signSum Z q : K)) / 2 := by
  have h0 : (threeWaySignCounts Z q 0 : K) = (Z.card : K) - (Finset.signSum Z (q ^ 2) : K) := by
    have h := congrArg (Int.cast (R := K)) (signCount_zero_eq_card_sub_signSum_sq Z q)
    push_cast at h
    exact h
  have h1 :
      2 * (threeWaySignCounts Z q 1 : K) =
        (Finset.signSum Z (q ^ 2) : K) + (Finset.signSum Z q : K) := by
    have h := congrArg (Int.cast (R := K)) (two_mul_signCount_pos_eq_signSum_sq_add_signSum Z q)
    push_cast at h
    exact h
  have hm1 :
      2 * (threeWaySignCounts Z q (-1) : K) =
        (Finset.signSum Z (q ^ 2) : K) - (Finset.signSum Z q : K) := by
    have h := congrArg (Int.cast (R := K)) (two_mul_signCount_neg_eq_signSum_sq_sub_signSum Z q)
    push_cast at h
    exact h
  have h2 : (2 : K) ≠ 0 := by norm_num
  refine ⟨h0, ?_, ?_⟩
  · rw [eq_div_iff h2, mul_comm, h1]
  · rw [eq_div_iff h2, mul_comm, hm1]

/-- Simp-ready rational Tarski query recovery via `TauCeti.SignDetermination.signInverse`. -/
@[scoped simp]
theorem signMatrix_signInverse_tarskiRecover_simp {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (p q : R[X]) :
    TauCeti.SignDetermination.signInverse *ᵥ
        (fun e : Fin 3 => (Polynomial.tarskiQuery p (q ^ e.val) : ℚ)) =
      fun s : SignType =>
        (Finset.signCount p.roots.toFinset (fun _ : Fin 1 => q) (fun _ => s) : ℚ) := by
  have h := signInverseOver_mulVec_signSum (K := ℚ) p.roots.toFinset q
  simpa only [signInverseOver_rat, Polynomial.tarskiQuery_eq_signSum, threeWaySignCounts_apply]
    using h

/-- Forward one-coordinate sign-matrix relation for Tarski queries over any characteristic-zero
field `K`. -/
theorem signMatrixOver_mulVec_tarskiQuery {R K : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [CharZero K] (p q : R[X]) :
    signMatrixOver K *ᵥ (fun s : SignType => (threeWaySignCounts p.roots.toFinset q s : K)) =
      fun e : Fin 3 => (Polynomial.tarskiQuery p (q ^ e.val) : K) := by
  simpa only [Polynomial.tarskiQuery_eq_signSum] using
    signMatrixOver_mulVec_signCount (K := K) p.roots.toFinset q

/-- Inverse one-coordinate sign-matrix recovery of root sign counts from Tarski queries
over any characteristic-zero field `K`. -/
theorem signInverseOver_mulVec_tarskiQuery {R K : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [CharZero K] (p q : R[X]) :
    signInverseOver K *ᵥ (fun e : Fin 3 => (Polynomial.tarskiQuery p (q ^ e.val) : K)) =
      fun s : SignType => (threeWaySignCounts p.roots.toFinset q s : K) := by
  simpa only [Polynomial.tarskiQuery_eq_signSum] using
    signInverseOver_mulVec_signSum (K := K) p.roots.toFinset q

/-- Closed-form ordered-field recovery of root sign counts from Tarski queries at `1, q, q^2`. -/
theorem tarskiQuery_threeWay_recovery_orderedField {R K : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p q : R[X]) :
    (threeWaySignCounts p.roots.toFinset q 0 : K) =
      (Polynomial.tarskiQuery p 1 : K) - (Polynomial.tarskiQuery p (q ^ 2) : K) ∧
    (threeWaySignCounts p.roots.toFinset q 1 : K) =
      ((Polynomial.tarskiQuery p (q ^ 2) : K) + (Polynomial.tarskiQuery p q : K)) / 2 ∧
    (threeWaySignCounts p.roots.toFinset q (-1) : K) =
      ((Polynomial.tarskiQuery p (q ^ 2) : K) - (Polynomial.tarskiQuery p q : K)) / 2 := by
  rw [Polynomial.tarskiQuery_one_right, Int.cast_natCast, Polynomial.tarskiQuery_eq_signSum,
    Polynomial.tarskiQuery_eq_signSum]
  exact signCount_threeWay_recovery_orderedField (K := K) p.roots.toFinset q

/-- Over a linear ordered field `K`, positivity of the `signInverseOver K` Tarski-query solution
characterizes existence of a root of a nonzero polynomial `p` realizing sign `s` on `q`. -/
theorem tarskiQuery_signCount_pos_iff_orderedField {R K : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : R[X]} (hp : p ≠ 0) (q : R[X]) (s : SignType) :
    0 < (signInverseOver K *ᵥ
        (fun e : Fin 3 => (Polynomial.tarskiQuery p (q ^ e.val) : K))) s ↔
      ∃ x : R, p.eval x = 0 ∧ SignType.sign (q.eval x) = s := by
  rw [signInverseOver_mulVec_tarskiQuery, Nat.cast_pos, threeWaySignCounts_apply,
    Polynomial.signCount_roots_pos hp]
  simp

end SignMatrixField

/-! ### Section 3: Full tensor moment matrix invertibility and transport -/

section FullMatrixField

/-- The full ternary moment matrix on coordinate set `J`, lifted to a characteristic-zero
field `K`. -/
def fullMatrixOver (K J : Type*) [Field K] [CharZero K] [Fintype J] :
    Matrix (J → Fin 3) (J → SignType) K :=
  (TauCeti.SignDetermination.fullMatrix J).map (Rat.castHom K)

/-- Unapplied definitional equation for `fullMatrixOver`. -/
theorem fullMatrixOver_def (K J : Type*) [Field K] [CharZero K] [Fintype J] :
    fullMatrixOver K J = (TauCeti.SignDetermination.fullMatrix J).map (Rat.castHom K) := by
  rfl

/-- Entrywise formula for `fullMatrixOver K J`. -/
@[simp, grind =]
theorem fullMatrixOver_apply {K J : Type*} [Field K] [CharZero K] [Fintype J]
    (e : J → Fin 3) (σ : J → SignType) :
    fullMatrixOver K J e σ = ∏ j, (σ j : K) ^ (e j).val := by
  rw [fullMatrixOver_def, Matrix.map_apply, TauCeti.SignDetermination.fullMatrix_apply, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow]
  cases σ j <;> simp

/-- Over `ℚ`, `fullMatrixOver` coincides with `TauCeti.SignDetermination.fullMatrix`. -/
@[simp]
theorem fullMatrixOver_rat (J : Type*) [Fintype J] :
    fullMatrixOver ℚ J = TauCeti.SignDetermination.fullMatrix J := by
  ext e σ
  simp

/-- The tensor inverse of the full ternary moment matrix on `J`, lifted to a characteristic-zero
field `K`. -/
def fullInverseOver (K J : Type*) [Field K] [CharZero K] [Fintype J] :
    Matrix (J → SignType) (J → Fin 3) K :=
  (TauCeti.SignDetermination.fullInverse J).map (Rat.castHom K)

/-- Unapplied definitional equation for `fullInverseOver`. -/
theorem fullInverseOver_def (K J : Type*) [Field K] [CharZero K] [Fintype J] :
    fullInverseOver K J = (TauCeti.SignDetermination.fullInverse J).map (Rat.castHom K) := by
  rfl

/-- Entrywise formula for `fullInverseOver K J` via rational casts of Lagrange coefficients. -/
@[simp, grind =]
theorem fullInverseOver_apply {K J : Type*} [Field K] [CharZero K] [Fintype J]
    (σ : J → SignType) (e : J → Fin 3) :
    fullInverseOver K J σ e = ∏ j, ((SignType.lagrangeCoeff (σ j) (e j) : ℚ) : K) := by
  rw [fullInverseOver_def, Matrix.map_apply, TauCeti.SignDetermination.fullInverse_apply, map_prod]
  rfl

/-- Over a characteristic-zero field, entries of `fullInverseOver K J` are products of
`SignType.lagrangeCoeff` directly in `K`. -/
theorem fullInverseOver_apply_eq_prod_lagrangeCoeff {K J : Type*} [Field K] [CharZero K]
    [Fintype J] (σ : J → SignType) (e : J → Fin 3) :
    fullInverseOver K J σ e = ∏ j, SignType.lagrangeCoeff (σ j) (e j) := by
  rw [fullInverseOver_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  simpa only [signInverseOver_apply] using
    signInverseOver_apply_eq_lagrangeCoeff (K := K) (σ j) (e j)

/-- Over `ℚ`, `fullInverseOver` coincides with `TauCeti.SignDetermination.fullInverse`. -/
@[simp]
theorem fullInverseOver_rat (J : Type*) [Fintype J] :
    fullInverseOver ℚ J = TauCeti.SignDetermination.fullInverse J := by
  ext σ e
  simp

/-- `fullInverseOver K J` is a left inverse of `fullMatrixOver K J` in characteristic zero. -/
@[simp]
theorem fullInverseOver_mul_fullMatrixOver {K J : Type*} [Field K] [CharZero K]
    [Fintype J] [DecidableEq J] :
    fullInverseOver K J * fullMatrixOver K J = 1 := by
  rw [fullInverseOver_def, fullMatrixOver_def, ← Matrix.map_mul,
    TauCeti.SignDetermination.fullInverse_mul_fullMatrix,
    Matrix.map_one (Rat.castHom K) (map_zero _) (map_one _)]

/-- `fullInverseOver K J` is a right inverse of `fullMatrixOver K J` in characteristic zero. -/
@[simp]
theorem fullMatrixOver_mul_fullInverseOver {K J : Type*} [Field K] [CharZero K]
    [Fintype J] [DecidableEq J] :
    fullMatrixOver K J * fullInverseOver K J = 1 := by
  rw [fullMatrixOver_def, fullInverseOver_def, ← Matrix.map_mul,
    TauCeti.SignDetermination.fullMatrix_mul_fullInverse,
    Matrix.map_one (Rat.castHom K) (map_zero _) (map_one _)]

/-- Functorial transport of `fullMatrixOver` along a ring homomorphism between fields. -/
theorem fullMatrixOver_map_ringHom {K L J : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Fintype J] (f : K →+* L) :
    (fullMatrixOver K J).map f = fullMatrixOver L J := by
  ext e σ
  simp only [Matrix.map_apply, fullMatrixOver_apply, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases σ j <;> simp

/-- Functorial transport of `fullInverseOver` along a ring homomorphism between fields. -/
theorem fullInverseOver_map_ringHom {K L J : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Fintype J] (f : K →+* L) :
    (fullInverseOver K J).map f = fullInverseOver L J := by
  ext σ e
  simp only [Matrix.map_apply, fullInverseOver_apply, map_prod, map_ratCast]

/-- Two-sided invertibility and square unit characterization of the full ternary moment matrix
over any linear ordered field `K`. -/
theorem fullMatrix_invertible_orderedField {K J : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype J] [DecidableEq J] :
    fullInverseOver K J * fullMatrixOver K J = 1 ∧
    fullMatrixOver K J * fullInverseOver K J = 1 ∧
    IsUnit ((fullMatrixOver K J).submatrix id
      (fun e : J → Fin 3 => fun j => SignType.fin3Equiv.symm (e j))) := by
  refine ⟨fullInverseOver_mul_fullMatrixOver, fullMatrixOver_mul_fullInverseOver, ?_⟩
  let φ : (J → Fin 3) ≃ (J → SignType) :=
    Equiv.piCongrRight fun _ => SignType.fin3Equiv.symm
  let A : Matrix (J → Fin 3) (J → Fin 3) K := (fullMatrixOver K J).submatrix id φ
  let B : Matrix (J → Fin 3) (J → Fin 3) K := (fullInverseOver K J).submatrix φ id
  have hAB : A * B = 1 := by
    ext e₁ e₂
    simp only [A, B, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_equiv φ _ (fun σ => fullMatrixOver K J e₁ σ * fullInverseOver K J σ e₂)
      (fun _ => rfl)]
    have hmul := congrFun (congrFun (fullMatrixOver_mul_fullInverseOver (K := K) (J := J)) e₁) e₂
    simpa only [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hBA : B * A = 1 := by
    ext e₁ e₂
    simp only [A, B, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have hmul :=
      congrFun (congrFun (fullInverseOver_mul_fullMatrixOver (K := K) (J := J)) (φ e₁)) (φ e₂)
    simpa only [Matrix.mul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] using hmul
  exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-- Any adapted submatrix of `TauCeti.SignDetermination.fullMatrix J` that is a unit over `ℚ`
lifts to a unit over every characteristic-zero field `K`. -/
theorem fullMatrixOver_submatrix_isUnit {K J C : Type*} [Field K] [CharZero K] [Fintype J]
    [Fintype C] [DecidableEq C] (rows : C → J → Fin 3) (columns : C → J → SignType)
    (hunit : IsUnit ((TauCeti.SignDetermination.fullMatrix J).submatrix rows columns)) :
    IsUnit ((fullMatrixOver K J).submatrix rows columns) := by
  rcases hunit with ⟨u, hu⟩
  let f : ℚ →+* K := Rat.castHom K
  have hmap : ((u : Matrix C C ℚ).map f) = (fullMatrixOver K J).submatrix rows columns := by
    ext i j
    have hij := congrFun (congrFun hu i) j
    change f ((u : Matrix C C ℚ) i j) = _
    rw [hij, fullMatrixOver_def]
    rfl
  refine ⟨⟨(u : Matrix C C ℚ).map f, ((↑u⁻¹ : Matrix C C ℚ).map f), ?_, ?_⟩, hmap⟩
  · rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one f (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one f (map_zero _) (map_one _)]

/-- Every injective family of candidate sign columns admits a square invertible submatrix of
`fullMatrixOver K J` over any characteristic-zero field `K`. -/
theorem exists_isUnit_fullMatrixOver_submatrix {K J C : Type*} [Field K] [CharZero K]
    [Fintype J] [Fintype C] [DecidableEq C]
    (columns : C → J → SignType) (hinj : Function.Injective columns) :
    ∃ rows : C ↪ (J → Fin 3), IsUnit ((fullMatrixOver K J).submatrix rows columns) := by
  obtain ⟨rows, hunit⟩ := TauCeti.SignDetermination.exists_isUnit_fullMatrix_submatrix columns hinj
  exact ⟨rows, fullMatrixOver_submatrix_isUnit rows columns hunit⟩

/-- Forward full moment matrix identity relating sign counts to sign sums over any
characteristic-zero field `K`. -/
theorem fullMatrixOver_mulVec_signCount {R K J : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [CharZero K] [Fintype J] [DecidableEq J] (Z : Finset R) (Q : J → R[X]) :
    fullMatrixOver K J *ᵥ (fun σ : J → SignType => (Finset.signCount Z Q σ : K)) =
      fun e : J → Fin 3 => (Finset.signSum Z (∏ j, Q j ^ (e j).val) : K) := by
  have hm := Finset.mulVec_signCount (K := K) Z Q id (fun (e : J → Fin 3) j => (e j).val)
    Function.injective_id (fun x _ => ⟨fun j => SignType.sign ((Q j).eval x), rfl⟩)
  have hM : (Matrix.of fun (e : J → Fin 3) (σ : J → SignType) => ∏ j, (σ j : K) ^ (e j).val) =
      fullMatrixOver K J := by
    ext e σ
    simp
  simpa only [hM, id_eq] using hm

/-- Inverse full moment matrix recovery of multi-polynomial sign counts over any
characteristic-zero field `K`. -/
theorem fullInverseOver_mulVec_signSum {R K J : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [CharZero K] [Fintype J] [DecidableEq J] (Z : Finset R) (Q : J → R[X]) :
    fullInverseOver K J *ᵥ
        (fun e : J → Fin 3 => (Finset.signSum Z (∏ j, Q j ^ (e j).val) : K)) =
      fun σ : J → SignType => (Finset.signCount Z Q σ : K) := by
  rw [← fullMatrixOver_mulVec_signCount (K := K) Z Q, Matrix.mulVec_mulVec,
    fullInverseOver_mul_fullMatrixOver, Matrix.one_mulVec]

/-- Inverse full moment matrix recovery of multi-polynomial root sign counts from Tarski queries
over any characteristic-zero field `K`. -/
theorem fullInverseOver_mulVec_tarskiQuery {R K J : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [CharZero K] [Fintype J] [DecidableEq J] (p : R[X]) (Q : J → R[X]) :
    fullInverseOver K J *ᵥ
        (fun e : J → Fin 3 => (Polynomial.tarskiQuery p (∏ j, Q j ^ (e j).val) : K)) =
      fun σ : J → SignType => (Finset.signCount p.roots.toFinset Q σ : K) := by
  simpa only [Polynomial.tarskiQuery_eq_signSum] using
    fullInverseOver_mulVec_signSum (K := K) p.roots.toFinset Q

/-- Helper showing `roots.toFinset` commutes with a strictly monotone homomorphism when every
root of `p.map f` lifts to a root of `p`. -/
private theorem roots_toFinset_map_eq_image {R S : Type*}
    [CommRing R] [IsDomain R] [LinearOrder R]
    [CommRing S] [IsDomain S] [LinearOrder S] [DecidableEq S]
    {f : R →+* S} (hf : StrictMono f) (p : R[X])
    (hroots : ∀ y ∈ (p.map f).roots, ∃ x ∈ p.roots, f x = y) :
    (p.map f).roots.toFinset = p.roots.toFinset.image f := by
  classical
  ext y
  simp only [Multiset.mem_toFinset, Finset.mem_image]
  constructor
  · exact hroots y
  · rintro ⟨x, hx, rfl⟩
    have hp : p ≠ 0 := Polynomial.ne_zero_of_mem_roots hx
    have hpf : p.map f ≠ 0 := by
      intro h0
      exact hp ((Polynomial.map_injective f hf.injective) (by rw [h0, Polynomial.map_zero]))
    have hpx : p.eval x = 0 := (Polynomial.mem_roots hp).mp hx
    rw [Polynomial.mem_roots hpf, Polynomial.IsRoot.def, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, hpx, map_zero]

/-- Tarski queries are preserved under a strictly monotone ring homomorphism `f : R →+* S`
whenever every root of `p.map f` in `S` lies in the image of the roots of `p`. -/
theorem tarskiQuery_map_of_roots_subset {R S : Type*}
    [CommRing R] [IsDomain R] [LinearOrder R]
    [CommRing S] [IsDomain S] [LinearOrder S]
    {f : R →+* S} (hf : StrictMono f) (p q : R[X])
    (hroots : ∀ y ∈ (p.map f).roots, ∃ x ∈ p.roots, f x = y) :
    Polynomial.tarskiQuery (p.map f) (q.map f) = Polynomial.tarskiQuery p q := by
  classical
  rw [Polynomial.tarskiQuery_eq_signSum, Polynomial.tarskiQuery_eq_signSum,
    roots_toFinset_map_eq_image hf p hroots, Finset.signSum_map_image hf]

/-- Multi-polynomial root sign counts are preserved under a strictly monotone homomorphism
when every root of `p.map f` lifts to a root of `p`. -/
theorem signCount_roots_map_of_roots_subset {R S J : Type*}
    [CommRing R] [IsDomain R] [LinearOrder R]
    [CommRing S] [IsDomain S] [LinearOrder S]
    {f : R →+* S} (hf : StrictMono f) (p : R[X]) (Q : J → R[X]) (σ : J → SignType)
    (hroots : ∀ y ∈ (p.map f).roots, ∃ x ∈ p.roots, f x = y) :
    Finset.signCount (p.map f).roots.toFinset (fun j => (Q j).map f) σ =
      Finset.signCount p.roots.toFinset Q σ := by
  classical
  rw [roots_toFinset_map_eq_image hf p hroots, Finset.signCount_map_image hf]

end FullMatrixField

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Helper computing the distinct roots of `(X + 1) * X * (X - 1) * (X - 2)` over any ordered
field `K`. -/
private theorem roots_toFinset_quartic {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    (((X + 1) * X * (X - 1) * (X - 2) : K[X]).roots.toFinset) = {-1, 0, 1, 2} := by
  classical
  have hp : ((X + 1) * X * (X - 1) * (X - 2) : K[X]) ≠ 0 := by
    have h1 : (X + 1 : K[X]) ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval (0 : K)) h; simp at this
    have h2 : (X : K[X]) ≠ 0 := Polynomial.X_ne_zero
    have h3 : (X - 1 : K[X]) ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval (0 : K)) h; simp at this
    have h4 : (X - 2 : K[X]) ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval (0 : K)) h; simp at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  ext x
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, mul_eq_zero, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (((h | h) | h) | h)
    · left; linarith
    · right; left; exact h
    · right; right; left; linarith
    · right; right; right; linarith
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

-- Non-vacuity witness over `ℚ`: for `p = (X + 1) * X * (X - 1) * (X - 2)` and `q = X`,
-- the Tarski queries at `1, X, X^2` are `4, 1, 3`, and `signInverse` recovers the exact sign
-- counts `(1, 1, 2)` on `(-1, 0, 1)`.
example :
    let p : ℚ[X] := (X + 1) * X * (X - 1) * (X - 2)
    let q : ℚ[X] := X
    p ≠ 0 ∧
    Polynomial.tarskiQuery p 1 = 4 ∧
    Polynomial.tarskiQuery p q = 1 ∧
    Polynomial.tarskiQuery p (q ^ 2) = 3 ∧
    threeWaySignCounts p.roots.toFinset q (-1) = 1 ∧
    threeWaySignCounts p.roots.toFinset q 0 = 1 ∧
    threeWaySignCounts p.roots.toFinset q 1 = 2 ∧
    (TauCeti.SignDetermination.signInverse *ᵥ
        (fun e : Fin 3 => (Polynomial.tarskiQuery p (q ^ e.val) : ℚ))) (-1) = 1 ∧
    (TauCeti.SignDetermination.signInverse *ᵥ
        (fun e : Fin 3 => (Polynomial.tarskiQuery p (q ^ e.val) : ℚ))) 0 = 1 ∧
    (TauCeti.SignDetermination.signInverse *ᵥ
        (fun e : Fin 3 => (Polynomial.tarskiQuery p (q ^ e.val) : ℚ))) 1 = 2 := by
  intro p q
  have hroots : p.roots.toFinset = {-1, 0, 1, 2} := roots_toFinset_quartic (K := ℚ)
  have hp : p ≠ 0 := by
    intro h0
    have hmem : (0 : ℚ) ∈ p.roots.toFinset := by rw [hroots]; simp
    rw [h0] at hmem
    simp at hmem
  have ht1 : Polynomial.tarskiQuery p 1 = 4 := by
    rw [Polynomial.tarskiQuery_one_right, hroots]
    decide
  have htq : Polynomial.tarskiQuery p q = 1 := by
    rw [Polynomial.tarskiQuery_eq_sum, hroots]
    simp only [q, Polynomial.eval_X]
    norm_num
  have htq2 : Polynomial.tarskiQuery p (q ^ 2) = 3 := by
    rw [Polynomial.tarskiQuery_eq_sum, hroots]
    simp only [q, Polynomial.eval_pow, Polynomial.eval_X]
    norm_num
  have hc0 : threeWaySignCounts p.roots.toFinset q 0 = 1 := by
    have h := signCount_zero_eq_card_sub_signSum_sq p.roots.toFinset q
    rw [← Polynomial.tarskiQuery_one_right, ← Polynomial.tarskiQuery_eq_signSum, ht1, htq2] at h
    omega
  have hc1 : threeWaySignCounts p.roots.toFinset q 1 = 2 := by
    have h := two_mul_signCount_pos_eq_signSum_sq_add_signSum p.roots.toFinset q
    rw [← Polynomial.tarskiQuery_eq_signSum, ← Polynomial.tarskiQuery_eq_signSum, htq, htq2] at h
    omega
  have hcm1 : threeWaySignCounts p.roots.toFinset q (-1) = 1 := by
    have h := two_mul_signCount_neg_eq_signSum_sq_sub_signSum p.roots.toFinset q
    rw [← Polynomial.tarskiQuery_eq_signSum, ← Polynomial.tarskiQuery_eq_signSum, htq, htq2] at h
    omega
  refine ⟨hp, ht1, htq, htq2, hcm1, hc0, hc1, ?_, ?_, ?_⟩
  · rw [signMatrix_signInverse_tarskiRecover_simp]
    dsimp only
    rw [← threeWaySignCounts_apply, hcm1]
    norm_num
  · rw [signMatrix_signInverse_tarskiRecover_simp]
    dsimp only
    rw [← threeWaySignCounts_apply, hc0]
    norm_num
  · rw [signMatrix_signInverse_tarskiRecover_simp]
    dsimp only
    rw [← threeWaySignCounts_apply, hc1]
    norm_num

-- Non-vacuity multi-query witness over an arbitrary linear ordered field `K`:
-- on `Z = {-1, 0, 1}` with `Q = ![X, X - 1]`, the full tensor inverse recovers both a strictly
-- positive realized sign count (`1` on `![-1, -1]`) and a zero unrealized sign count (`0` on
-- `![1, 1]`), and the reindexed full matrix is a unit.
example {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let Z : Finset K := {-1, 0, 1}
    let Q : Fin 2 → K[X] := ![X, X - 1]
    IsUnit ((fullMatrixOver K (Fin 2)).submatrix id
      (fun e : Fin 2 → Fin 3 => fun j => SignType.fin3Equiv.symm (e j))) ∧
    (fullInverseOver K (Fin 2) *ᵥ
        (fun e : Fin 2 → Fin 3 => (Finset.signSum Z (∏ j, Q j ^ (e j).val) : K)))
      ![-1, -1] = 1 ∧
    (fullInverseOver K (Fin 2) *ᵥ
        (fun e : Fin 2 → Fin 3 => (Finset.signSum Z (∏ j, Q j ^ (e j).val) : K)))
      ![1, 1] = 0 := by
  intro Z Q
  have hunit := (fullMatrix_invertible_orderedField (K := K) (J := Fin 2)).2.2
  have hrec := fullInverseOver_mulVec_signSum (K := K) Z Q
  have hreal : Finset.signCount Z Q ![-1, -1] = 1 := by
    rw [Finset.signCount_eq_card_filter]
    refine Finset.card_eq_one.mpr ⟨-1, ?_⟩
    ext x
    simp only [Z, Q, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one]
    constructor
    · rintro ⟨rfl | rfl | rfl, h0, _⟩
      · rfl
      · simp at h0
      · simp at h0
    · rintro rfl
      refine ⟨Or.inl rfl, ?_, ?_⟩
      · rw [sign_eq_neg_one_iff]; linarith
      · rw [sign_eq_neg_one_iff]; linarith
  have hunreal : Finset.signCount Z Q ![1, 1] = 0 := by
    by_contra hne
    obtain ⟨x, hxZ, hsat⟩ := (Finset.signCount_pos Z Q ![1, 1]).mp (Nat.pos_of_ne_zero hne)
    have h0 := hsat 0
    have h1 := hsat 1
    simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one, sign_eq_one_iff] at h0 h1
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hxZ
    rcases hxZ with rfl | rfl | rfl <;> linarith
  refine ⟨hunit, ?_, ?_⟩
  · rw [congrFun hrec ![-1, -1], hreal]; norm_num
  · rw [congrFun hrec ![1, 1], hunreal]; norm_num

-- Sharpness witness at the zero polynomial: `(0 : R[X])` vanishes at `0`, yet its Tarski
-- queries, root sign counts, and inverted sign-matrix solution all vanish identically.
example {R K : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [CharZero K] (q : R[X]) (s : SignType) :
    (0 : R[X]).eval 0 = 0 ∧
    Polynomial.tarskiQuery (0 : R[X]) q = 0 ∧
    threeWaySignCounts (0 : R[X]).roots.toFinset q s = 0 ∧
    (signInverseOver K *ᵥ
        (fun e : Fin 3 => (Polynomial.tarskiQuery (0 : R[X]) (q ^ e.val) : K))) s = 0 := by
  refine ⟨Polynomial.eval_zero, Polynomial.tarskiQuery_zero_left q, ?_, ?_⟩
  · simp [threeWaySignCounts_apply]
  · rw [signInverseOver_mulVec_tarskiQuery]
    simp [threeWaySignCounts_apply]

end Witnesses

end PaperLib.Geometry.TarskiSignCoxeterRootInterop
