module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.CasimirCenter
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kudla-Rallis-Ichino Regularizing Central Differential Operators

We construct the matched pair of central universal enveloping algebra differential operators
`(z, z') ∈ Z(U(gl_m(ℂ))) × Z(U(gl_{2n}(ℂ)))` of Kudla-Rallis and Ichino via the Howe-Capelli
quadratic shift and establish their spectral theory on Siegel principal series representations,
parabolic boundary strata, and trivial modules.

## Main Definitions

* `PaperLib.UnitarySiegelEisenstein.siegelWeight`: Cartan weight of the Siegel principal series
  `I_n(s)` on `gl_{2n}(ℂ)`.
* `PaperLib.UnitarySiegelEisenstein.siegelWeilPoint`: the Siegel-Weil point `s₀ = (m - n) / 2`.
* `PaperLib.UnitarySiegelEisenstein.thetaBoundaryWeight`: Cartan weight of the `r`-th parabolic
  boundary stratum `P_r ⊂ U(V)` paired with `U(n, n)`.
* `PaperLib.UnitarySiegelEisenstein.capelliCasimirShift` and
  `PaperLib.UnitarySiegelEisenstein.capelliPolyTransfer`: the Howe-Capelli quadratic Casimir
  shift and polynomial transfer homomorphism.
* `PaperLib.UnitarySiegelEisenstein.kudlaRallisBasePoly`,
  `PaperLib.UnitarySiegelEisenstein.kudlaRallisOpV`,
  `PaperLib.UnitarySiegelEisenstein.kudlaRallisOpW`, and
  `PaperLib.UnitarySiegelEisenstein.kudlaRallisEigenPoly`: the base boundary-annihilating Casimir
  polynomial, matched central operators `(z, z')`, and Siegel eigenvalue polynomial
  `P_{m, n, r₀}(s)`.

## Main Results

* `PaperLib.UnitarySiegelEisenstein.casimirEigenvalue_siegelWeight` and
  `PaperLib.UnitarySiegelEisenstein.casimirEigenvalue_thetaBoundaryWeight`: closed-form quadratic
  Casimir eigenvalues on Siegel principal series and boundary strata.
* `PaperLib.UnitarySiegelEisenstein.kudlaRallisOpV_annihilates_boundary`: boundary stratum
  annihilation.
* `PaperLib.UnitarySiegelEisenstein.kudlaRallisOpW_eigenvalue_eq_poly`: exact Siegel eigenvalue
  identity.
* `PaperLib.UnitarySiegelEisenstein.kudlaRallisOpV_trivial_eval_eq_eigenPoly_siegelWeilPoint` and
  `PaperLib.UnitarySiegelEisenstein.kudlaRallisOpV_trivial_eq_eigenPoly_siegelWeilPoint`: Capelli
  matching at the Siegel-Weil point on trivial functionals and trivial modules.
* `PaperLib.UnitarySiegelEisenstein.kudlaRallisEigenPoly_eval_siegelWeilPoint_ne_zero_iff`:
  exact nonvanishing criterion at the Siegel-Weil point.
* Dual-pair specializations `u11_n2_*`, `u21_n1_*`, and `u21_n3_*` for `(U(1, 1), U(2, 2))`,
  `(U(2, 1), U(1, 1))`, and `(U(2, 1), U(3, 3))`.

## References

* Stephen S. Kudla and Stephen Rallis, *A Regularized Siegel-Weil Formula: The First Term Identity*,
  1994 (DOI: `10.2307/2118540`).
* Atsushi Ichino, *A regularized Siegel-Weil formula for unitary groups*, 2004
  (DOI: `10.1007/s00209-003-0580-5`).
* Roger Howe, *Remarks on Classical Invariant Theory*, 1989
  (DOI: `10.1090/s0002-9947-1989-0986027-x`).
* Roger Howe and Eng-Chye Tan, *Homogeneous functions on light cones: the infinitesimal structure
  of some degenerate principal series representations*, 1993
  (DOI: `10.1090/s0273-0979-1993-00360-4`).
* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
  Springer-Verlag, New York, 1972 (DOI: `10.1007/978-1-4612-6398-2`).
* Nicolas Bourbaki, *Lie groups and Lie algebras. Chapters 1–3*, Springer-Verlag, Berlin, 1998
  (ISBN: `3-540-64242-0`).

All results are proved unconditionally under standard Lean axioms.
-/

namespace PaperLib.UnitarySiegelEisenstein

public section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Siegel weights, boundary weights, and Capelli transfer -/

/-- The Cartan weight of the Siegel principal series representation `I_n(s)` on `gl_{2n}(ℂ)`:
equal to `s + n/2` on the first `n` indices and `-(s + n/2)` on the last `n` indices. -/
noncomputable def siegelWeight (n : ℕ) (s : ℂ) : Fin (2 * n) → ℂ :=
  fun i => if i.val < n then s + (n : ℂ) / 2 else -(s + (n : ℂ) / 2)

/-- Unfolding lemma for `siegelWeight`. -/
theorem siegelWeight_def (n : ℕ) (s : ℂ) :
    siegelWeight n s = fun i => if i.val < n then s + (n : ℂ) / 2 else -(s + (n : ℂ) / 2) := by
  rfl

/-- Pointwise evaluation of `siegelWeight`. -/
@[simp]
theorem siegelWeight_apply (n : ℕ) (s : ℂ) (i : Fin (2 * n)) :
    siegelWeight n s i = if i.val < n then s + (n : ℂ) / 2 else -(s + (n : ℂ) / 2) := by rfl

private theorem sum_range_cast_complex (k : ℕ) :
    (∑ i ∈ Finset.range k, (i : ℂ)) = (k : ℂ) * ((k : ℂ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- **Exact Siegel Casimir Eigenvalue Formula**: the quadratic Casimir eigenvalue of the Siegel
principal series weight `siegelWeight n s` on `gl_{2n}(ℂ)` equals
`2 * n * (s ^ 2 - (n / 2) ^ 2)`. -/
theorem casimirEigenvalue_siegelWeight (n : ℕ) (s : ℂ) :
    casimirEigenvalue (2 * n) (siegelWeight n s) =
      2 * (n : ℂ) * (s ^ 2 - ((n : ℂ) / 2) ^ 2) := by
  set a : ℂ := s + (n : ℂ) / 2
  rw [casimirEigenvalue_def]
  simp_rw [siegelWeight_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (if k < n then a else -a) ^ 2 -
      (((2 * n : ℕ) : ℂ) - 1 - 2 * (k : ℂ)) * (if k < n then a else -a))]
  have h2n : 2 * n = n + n := two_mul n
  rw [h2n, Finset.sum_range_add]
  have hfirst :
      (∑ k ∈ Finset.range n,
        ((if k < n then a else -a) ^ 2 -
          (((n + n : ℕ) : ℂ) - 1 - 2 * (k : ℂ)) * (if k < n then a else -a))) =
      (n : ℂ) * a ^ 2 - (n : ℂ) ^ 2 * a := by
    have hcongr :
        (∑ k ∈ Finset.range n,
          ((if k < n then a else -a) ^ 2 -
            (((n + n : ℕ) : ℂ) - 1 - 2 * (k : ℂ)) * (if k < n then a else -a))) =
        ∑ k ∈ Finset.range n, (a ^ 2 - ((2 * (n : ℂ) - 1) * a - 2 * a * (k : ℂ))) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp only [hkn, ↓reduceIte, Nat.cast_add]
      ring
    rw [hcongr]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, sum_range_cast_complex]
    ring
  have hsecond :
      (∑ k ∈ Finset.range n,
        ((if n + k < n then a else -a) ^ 2 -
          (((n + n : ℕ) : ℂ) - 1 - 2 * ((n + k : ℕ) : ℂ)) *
            (if n + k < n then a else -a))) =
      (n : ℂ) * a ^ 2 - (n : ℂ) ^ 2 * a := by
    have hcongr :
        (∑ k ∈ Finset.range n,
          ((if n + k < n then a else -a) ^ 2 -
            (((n + n : ℕ) : ℂ) - 1 - 2 * ((n + k : ℕ) : ℂ)) *
              (if n + k < n then a else -a))) =
        ∑ k ∈ Finset.range n, (a ^ 2 - (a + 2 * a * (k : ℂ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · omega
      · rw [Nat.cast_add, Nat.cast_add]
        ring
    rw [hcongr]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast_complex]
    ring
  rw [hfirst, hsecond]
  dsimp only [a]
  ring

/-- The Siegel principal series Casimir eigenvalue is even in `s`. -/
theorem casimirEigenvalue_siegelWeight_neg (n : ℕ) (s : ℂ) :
    casimirEigenvalue (2 * n) (siegelWeight n (-s)) =
      casimirEigenvalue (2 * n) (siegelWeight n s) := by
  rw [casimirEigenvalue_siegelWeight, casimirEigenvalue_siegelWeight]
  ring

/-- The Siegel-Weil point `s₀ = (m - n) / 2` for a dual pair `(U(V), U(n, n))` with `dim V = m`. -/
noncomputable def siegelWeilPoint (m n : ℕ) : ℂ :=
  ((m : ℂ) - (n : ℂ)) / 2

/-- Unfolding lemma for `siegelWeilPoint`. -/
theorem siegelWeilPoint_def (m n : ℕ) :
    siegelWeilPoint m n = ((m : ℂ) - (n : ℂ)) / 2 := by rfl

/-- The Cartan weight of the `r`-th parabolic boundary stratum `P_r ⊂ U(V)` (`dim V = m`,
`2 * r ≤ m`) for the theta integral paired with `U(n, n)`: equal to `n` on the first `r`
indices, `-n` on the last `r` indices, and `0` on the middle `m - 2r` indices. -/
noncomputable def thetaBoundaryWeight (m n r : ℕ) : Fin m → ℂ :=
  fun i => if i.val < r then (n : ℂ) else if m - r ≤ i.val then -(n : ℂ) else 0

/-- Unfolding lemma for `thetaBoundaryWeight`. -/
theorem thetaBoundaryWeight_def (m n r : ℕ) :
    thetaBoundaryWeight m n r =
      fun i => if i.val < r then (n : ℂ) else if m - r ≤ i.val then -(n : ℂ) else 0 := by rfl

/-- Pointwise evaluation of `thetaBoundaryWeight`. -/
@[simp]
theorem thetaBoundaryWeight_apply (m n r : ℕ) (i : Fin m) :
    thetaBoundaryWeight m n r i =
      if i.val < r then (n : ℂ) else if m - r ≤ i.val then -(n : ℂ) else 0 := by rfl

/-- **Exact Boundary Casimir Eigenvalue Formula**: for `2 * r ≤ m`, the quadratic Casimir
eigenvalue of `thetaBoundaryWeight m n r` on `gl_m(ℂ)` equals `2 * r * n * (n + r - m)`. -/
theorem casimirEigenvalue_thetaBoundaryWeight (m n r : ℕ) (hr : 2 * r ≤ m) :
    casimirEigenvalue m (thetaBoundaryWeight m n r) =
      2 * (r : ℂ) * (n : ℂ) * ((n : ℂ) + (r : ℂ) - (m : ℂ)) := by
  rw [casimirEigenvalue_def]
  simp_rw [thetaBoundaryWeight_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (if k < r then (n : ℂ) else if m - r ≤ k then -(n : ℂ) else 0) ^ 2 -
      ((m : ℂ) - 1 - 2 * (k : ℂ)) *
        (if k < r then (n : ℂ) else if m - r ≤ k then -(n : ℂ) else 0))]
  have hm : m = (r + (m - 2 * r)) + r := by omega
  rw [congrArg Finset.range hm, Finset.sum_range_add, Finset.sum_range_add]
  have h1 :
      (∑ k ∈ Finset.range r,
        ((if k < r then (n : ℂ) else if m - r ≤ k then -(n : ℂ) else 0) ^ 2 -
          ((m : ℂ) - 1 - 2 * (k : ℂ)) *
            (if k < r then (n : ℂ) else if m - r ≤ k then -(n : ℂ) else 0))) =
      (r : ℂ) * (n : ℂ) ^ 2 - (r : ℂ) * (n : ℂ) * ((m : ℂ) - (r : ℂ)) := by
    have hcongr :
        (∑ k ∈ Finset.range r,
          ((if k < r then (n : ℂ) else if m - r ≤ k then -(n : ℂ) else 0) ^ 2 -
            ((m : ℂ) - 1 - 2 * (k : ℂ)) *
              (if k < r then (n : ℂ) else if m - r ≤ k then -(n : ℂ) else 0))) =
        ∑ k ∈ Finset.range r,
          ((n : ℂ) ^ 2 - (((m : ℂ) - 1) * (n : ℂ) - 2 * (n : ℂ) * (k : ℂ))) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k < r := Finset.mem_range.mp hk
      simp only [hkr, ↓reduceIte]
      ring
    rw [hcongr]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, sum_range_cast_complex]
    ring
  have h2 :
      (∑ k ∈ Finset.range (m - 2 * r),
        ((if r + k < r then (n : ℂ) else if m - r ≤ r + k then -(n : ℂ) else 0) ^ 2 -
          ((m : ℂ) - 1 - 2 * ((r + k : ℕ) : ℂ)) *
            (if r + k < r then (n : ℂ) else if m - r ≤ r + k then -(n : ℂ) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < m - 2 * r := Finset.mem_range.mp hk
    split_ifs <;> first | omega | ring
  have h3 :
      (∑ k ∈ Finset.range r,
        ((if r + (m - 2 * r) + k < r then (n : ℂ)
          else if m - r ≤ r + (m - 2 * r) + k then -(n : ℂ) else 0) ^ 2 -
          ((m : ℂ) - 1 - 2 * ((r + (m - 2 * r) + k : ℕ) : ℂ)) *
            (if r + (m - 2 * r) + k < r then (n : ℂ)
              else if m - r ≤ r + (m - 2 * r) + k then -(n : ℂ) else 0))) =
      (r : ℂ) * (n : ℂ) ^ 2 - (r : ℂ) * (n : ℂ) * ((m : ℂ) - (r : ℂ)) := by
    have hcongr :
        (∑ k ∈ Finset.range r,
          ((if r + (m - 2 * r) + k < r then (n : ℂ)
            else if m - r ≤ r + (m - 2 * r) + k then -(n : ℂ) else 0) ^ 2 -
            ((m : ℂ) - 1 - 2 * ((r + (m - 2 * r) + k : ℕ) : ℂ)) *
              (if r + (m - 2 * r) + k < r then (n : ℂ)
                else if m - r ≤ r + (m - 2 * r) + k then -(n : ℂ) else 0))) =
        ∑ k ∈ Finset.range r,
          ((n : ℂ) ^ 2 + ((2 * (r : ℂ) - (m : ℂ) - 1) * (n : ℂ) - 2 * (n : ℂ) * (k : ℂ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcast : ((r + (m - 2 * r) + k : ℕ) : ℂ) = (m : ℂ) - (r : ℂ) + (k : ℂ) := by
        have hnat : r + (m - 2 * r) + k = m - r + k := by omega
        rw [hnat, Nat.cast_add, Nat.cast_sub (by omega)]
      split_ifs
      · omega
      · rw [hcast]
        ring
      · omega
    rw [hcongr]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast_complex]
    ring
  rw [h1, h2, add_zero, h3]
  ring

/-- The Howe-Capelli quadratic shift matching the quadratic Casimir of `gl_m(ℂ)` on the trivial
representation of `U(V)` with the quadratic Casimir of `gl_{2n}(ℂ)` on `I_n(s₀)`. -/
noncomputable def capelliCasimirShift (m n : ℕ) : ℂ :=
  2 * (n : ℂ) * ((siegelWeilPoint m n) ^ 2 - ((n : ℂ) / 2) ^ 2)

/-- Unfolding lemma for `capelliCasimirShift`. -/
theorem capelliCasimirShift_def (m n : ℕ) :
    capelliCasimirShift m n = 2 * (n : ℂ) * ((siegelWeilPoint m n) ^ 2 - ((n : ℂ) / 2) ^ 2) := by
  rfl

/-- Simplified closed form `n * m * (m - 2 * n) / 2` for `capelliCasimirShift m n`. -/
theorem capelliCasimirShift_eq (m n : ℕ) :
    capelliCasimirShift m n = (n : ℂ) * (m : ℂ) * ((m : ℂ) - 2 * (n : ℂ)) / 2 := by
  rw [capelliCasimirShift_def, siegelWeilPoint_def]
  ring

/-- `capelliCasimirShift m n` is the Siegel Casimir eigenvalue at the Siegel-Weil point
`s₀ = (m - n) / 2`. -/
theorem capelliCasimirShift_eq_casimirEigenvalue_siegelWeilPoint (m n : ℕ) :
    capelliCasimirShift m n =
      casimirEigenvalue (2 * n) (siegelWeight n (siegelWeilPoint m n)) := by
  rw [casimirEigenvalue_siegelWeight, capelliCasimirShift_def]

/-- The Capelli polynomial transfer homomorphism `Polynomial ℂ →ₐ[ℂ] Polynomial ℂ` sending
`X ↦ X - C (capelliCasimirShift m n)`. -/
noncomputable def capelliPolyTransfer (m n : ℕ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
  Polynomial.aeval (Polynomial.X - Polynomial.C (capelliCasimirShift m n))

/-- Unfolding lemma for `capelliPolyTransfer`. -/
theorem capelliPolyTransfer_def (m n : ℕ) :
    capelliPolyTransfer m n =
      Polynomial.aeval (Polynomial.X - Polynomial.C (capelliCasimirShift m n)) := by rfl

/-- Action of `capelliPolyTransfer m n` on `X`. -/
@[simp]
theorem capelliPolyTransfer_X (m n : ℕ) :
    capelliPolyTransfer m n Polynomial.X =
      Polynomial.X - Polynomial.C (capelliCasimirShift m n) := by
  rw [capelliPolyTransfer_def, Polynomial.aeval_X]

/-- Action of `capelliPolyTransfer m n` on a constant polynomial. -/
@[simp]
theorem capelliPolyTransfer_C (m n : ℕ) (c : ℂ) :
    capelliPolyTransfer m n (Polynomial.C c) = Polynomial.C c := by
  rw [capelliPolyTransfer_def, Polynomial.aeval_C]
  rfl

/-- Evaluating a transferred polynomial at `x` shifts the argument by
`-capelliCasimirShift m n`. -/
theorem eval_capelliPolyTransfer (m n : ℕ) (p : Polynomial ℂ) (x : ℂ) :
    (capelliPolyTransfer m n p).eval x = p.eval (x - capelliCasimirShift m n) := by
  rw [capelliPolyTransfer_def]
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    rw [map_add, Polynomial.eval_add, Polynomial.eval_add, hp, hq]
  · intro k a
    rw [Polynomial.aeval_monomial, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_monomial]
    change (Polynomial.C a).eval x * _ = _
    rw [Polynomial.eval_C]

/-! ### Section 2: Matched Kudla-Rallis-Ichino operators and spectral theorems -/

/-- The base Casimir polynomial `∏_{r=1}^{r₀} (X - 2 r n (n + r - m))` annihilating all
parabolic boundary Casimir eigenvalues of `U(V)` (`dim V = m`, Witt index `r₀`). -/
noncomputable def kudlaRallisBasePoly (m n r₀ : ℕ) : Polynomial ℂ :=
  ∏ r ∈ Finset.Icc 1 r₀,
    (Polynomial.X - Polynomial.C (2 * (r : ℂ) * (n : ℂ) * ((n : ℂ) + (r : ℂ) - (m : ℂ))))

/-- Unfolding lemma for `kudlaRallisBasePoly`. -/
theorem kudlaRallisBasePoly_def (m n r₀ : ℕ) :
    kudlaRallisBasePoly m n r₀ =
      ∏ r ∈ Finset.Icc 1 r₀,
        (Polynomial.X - Polynomial.C (2 * (r : ℂ) * (n : ℂ) * ((n : ℂ) + (r : ℂ) - (m : ℂ)))) := by
  rfl

/-- Pointwise evaluation of `kudlaRallisBasePoly`. -/
theorem eval_kudlaRallisBasePoly (m n r₀ : ℕ) (x : ℂ) :
    (kudlaRallisBasePoly m n r₀).eval x =
      ∏ r ∈ Finset.Icc 1 r₀, (x - 2 * (r : ℂ) * (n : ℂ) * ((n : ℂ) + (r : ℂ) - (m : ℂ))) := by
  rw [kudlaRallisBasePoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp

/-- `kudlaRallisBasePoly m n r₀` vanishes at every boundary Casimir eigenvalue for `1 ≤ r ≤ r₀`
with `2 * r ≤ m`. -/
theorem eval_kudlaRallisBasePoly_boundary_eq_zero (m n r₀ r : ℕ)
    (hr : r ∈ Finset.Icc 1 r₀) (h2r : 2 * r ≤ m) :
    (kudlaRallisBasePoly m n r₀).eval (casimirEigenvalue m (thetaBoundaryWeight m n r)) = 0 := by
  rw [eval_kudlaRallisBasePoly, casimirEigenvalue_thetaBoundaryWeight m n r h2r]
  refine Finset.prod_eq_zero hr ?_
  exact sub_self _

/-- The Kudla-Rallis-Ichino central differential operator `z ∈ Z(U(gl_m(ℂ)))` acting on the
unitary group `U(V)` side. -/
noncomputable def kudlaRallisOpV (m n r₀ : ℕ) : Subalgebra.center ℂ (glUEA m ℂ) :=
  casimirPolyEval m ℂ (kudlaRallisBasePoly m n r₀)

/-- Unfolding lemma for `kudlaRallisOpV`. -/
theorem kudlaRallisOpV_def (m n r₀ : ℕ) :
    kudlaRallisOpV m n r₀ = casimirPolyEval m ℂ (kudlaRallisBasePoly m n r₀) := by rfl

/-- The matched Kudla-Rallis-Ichino central differential operator `z' ∈ Z(U(gl_{2n}(ℂ)))` acting
on the Siegel unitary group `U(n, n)` side via the Capelli transfer. -/
noncomputable def kudlaRallisOpW (m n r₀ : ℕ) : Subalgebra.center ℂ (glUEA (2 * n) ℂ) :=
  casimirPolyEval (2 * n) ℂ (capelliPolyTransfer m n (kudlaRallisBasePoly m n r₀))

/-- Unfolding lemma for `kudlaRallisOpW`. -/
theorem kudlaRallisOpW_def (m n r₀ : ℕ) :
    kudlaRallisOpW m n r₀ =
      casimirPolyEval (2 * n) ℂ (capelliPolyTransfer m n (kudlaRallisBasePoly m n r₀)) := by rfl

/-- The eigenvalue polynomial `P_{m, n, r₀}(s) = ∏_{r=1}^{r₀} 2n (s^2 - (s₀ - r)^2)` describing
the scalar action of `kudlaRallisOpW m n r₀` on the Siegel principal series `I_n(s)`. -/
noncomputable def kudlaRallisEigenPoly (m n r₀ : ℕ) : Polynomial ℂ :=
  ∏ r ∈ Finset.Icc 1 r₀,
    (Polynomial.C (2 * (n : ℂ)) *
      (Polynomial.X ^ 2 - Polynomial.C ((siegelWeilPoint m n - (r : ℂ)) ^ 2)))

/-- Unfolding lemma for `kudlaRallisEigenPoly`. -/
theorem kudlaRallisEigenPoly_def (m n r₀ : ℕ) :
    kudlaRallisEigenPoly m n r₀ =
      ∏ r ∈ Finset.Icc 1 r₀,
        (Polynomial.C (2 * (n : ℂ)) *
          (Polynomial.X ^ 2 - Polynomial.C ((siegelWeilPoint m n - (r : ℂ)) ^ 2))) := by rfl

/-- Pointwise evaluation of `kudlaRallisEigenPoly`. -/
theorem eval_kudlaRallisEigenPoly (m n r₀ : ℕ) (s : ℂ) :
    (kudlaRallisEigenPoly m n r₀).eval s =
      ∏ r ∈ Finset.Icc 1 r₀,
        (2 * (n : ℂ) * (s ^ 2 - (siegelWeilPoint m n - (r : ℂ)) ^ 2)) := by
  rw [kudlaRallisEigenPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp

/-- Evenness of the Kudla-Rallis-Ichino eigenvalue polynomial:
`P_{m, n, r₀}(-s) = P_{m, n, r₀}(s)`. -/
theorem kudlaRallisEigenPoly_eval_neg (m n r₀ : ℕ) (s : ℂ) :
    (kudlaRallisEigenPoly m n r₀).eval (-s) = (kudlaRallisEigenPoly m n r₀).eval s := by
  rw [eval_kudlaRallisEigenPoly, eval_kudlaRallisEigenPoly]
  refine Finset.prod_congr rfl fun r _ => ?_
  ring

/-- Evaluation of the Capelli-transferred polynomial on the Siegel Casimir eigenvalue reproduces
the eigenvalue polynomial `kudlaRallisEigenPoly m n r₀` at `s`. -/
theorem eval_capelliPolyTransfer_kudlaRallisBasePoly_siegelWeight (m n r₀ : ℕ) (s : ℂ) :
    (capelliPolyTransfer m n (kudlaRallisBasePoly m n r₀)).eval
      (casimirEigenvalue (2 * n) (siegelWeight n s)) =
      (kudlaRallisEigenPoly m n r₀).eval s := by
  rw [eval_capelliPolyTransfer, eval_kudlaRallisBasePoly, eval_kudlaRallisEigenPoly,
    casimirEigenvalue_siegelWeight, capelliCasimirShift_def]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [siegelWeilPoint_def]
  ring

/-- Closed-form evaluation of `kudlaRallisEigenPoly m n r₀` at the Siegel-Weil point
`s₀ = (m - n) / 2`. -/
theorem kudlaRallisEigenPoly_eval_siegelWeilPoint (m n r₀ : ℕ) :
    (kudlaRallisEigenPoly m n r₀).eval (siegelWeilPoint m n) =
      ∏ r ∈ Finset.Icc 1 r₀,
        (2 * (n : ℂ) * (r : ℂ) * ((m : ℂ) - (n : ℂ) - (r : ℂ))) := by
  rw [eval_kudlaRallisEigenPoly]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [siegelWeilPoint_def]
  ring

/-- **Boundary Annihilation Theorem**: for every boundary index `r ∈ Finset.Icc 1 r₀` with
`2 * r ≤ m`, the central operator `kudlaRallisOpV m n r₀` annihilates every parabolic functional
of weight `thetaBoundaryWeight m n r`. -/
theorem kudlaRallisOpV_annihilates_boundary (m n r₀ r : ℕ) {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Matrix (Fin m) (Fin m) ℂ) M]
    [LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) M]
    (hr : r ∈ Finset.Icc 1 r₀) (h2r : 2 * r ≤ m)
    (ev : M →ₗ[ℂ] ℂ)
    (hUpper : ∀ (i j : Fin m), i < j → ∀ v : M, ev ⁅glUnit m ℂ i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin m) (v : M),
      ev ⁅glUnit m ℂ i i, v⁆ = thetaBoundaryWeight m n r i * ev v)
    (v : M) :
    ev (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin m) (Fin m) ℂ) M
      ((kudlaRallisOpV m n r₀ : Subalgebra.center ℂ (glUEA m ℂ)) : glUEA m ℂ) v) = 0 := by
  rw [kudlaRallisOpV_def, eval_casimirPolyEval_apply ev (thetaBoundaryWeight m n r) hUpper hCartan,
    eval_kudlaRallisBasePoly_boundary_eq_zero m n r₀ r hr h2r, zero_mul]

/-- **Siegel Eigenvalue Identity**: for every `s : ℂ`, the matched central operator
`kudlaRallisOpW m n r₀` acts on every Siegel principal series evaluation functional of weight
`siegelWeight n s` by the exact scalar `(kudlaRallisEigenPoly m n r₀).eval s`. -/
theorem kudlaRallisOpW_eigenvalue_eq_poly (m n r₀ : ℕ) {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) M]
    [LieModule ℂ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) M]
    (s : ℂ) (ev : M →ₗ[ℂ] ℂ)
    (hUpper : ∀ (i j : Fin (2 * n)), i < j → ∀ v : M, ev ⁅glUnit (2 * n) ℂ i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin (2 * n)) (v : M),
      ev ⁅glUnit (2 * n) ℂ i i, v⁆ = siegelWeight n s i * ev v)
    (v : M) :
    ev (TauCeti.UniversalEnvelopingAlgebra.representation ℂ
      (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) M
      ((kudlaRallisOpW m n r₀ : Subalgebra.center ℂ (glUEA (2 * n) ℂ)) : glUEA (2 * n) ℂ) v) =
      (kudlaRallisEigenPoly m n r₀).eval s * ev v := by
  rw [kudlaRallisOpW_def, eval_casimirPolyEval_apply ev (siegelWeight n s) hUpper hCartan,
    eval_capelliPolyTransfer_kudlaRallisBasePoly_siegelWeight]

/-- **Capelli Matching at the Siegel-Weil Point (Functional Form)**: on any `gl_m(ℂ)`-functional
of trivial weight `0`, `kudlaRallisOpV m n r₀` acts by the exact scalar
`(kudlaRallisEigenPoly m n r₀).eval (siegelWeilPoint m n)`. -/
theorem kudlaRallisOpV_trivial_eval_eq_eigenPoly_siegelWeilPoint (m n r₀ : ℕ) {M : Type*}
    [AddCommGroup M] [Module ℂ M] [LieRingModule (Matrix (Fin m) (Fin m) ℂ) M]
    [LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) M]
    (ev : M →ₗ[ℂ] ℂ)
    (hUpper : ∀ (i j : Fin m), i < j → ∀ v : M, ev ⁅glUnit m ℂ i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin m) (v : M), ev ⁅glUnit m ℂ i i, v⁆ = 0)
    (v : M) :
    ev (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin m) (Fin m) ℂ) M
      ((kudlaRallisOpV m n r₀ : Subalgebra.center ℂ (glUEA m ℂ)) : glUEA m ℂ) v) =
      (kudlaRallisEigenPoly m n r₀).eval (siegelWeilPoint m n) * ev v := by
  rw [kudlaRallisOpV_def, eval_casimirPolyEval_apply ev 0 hUpper
    (fun i w => by simp [hCartan i w]), casimirEigenvalue_zero, eval_kudlaRallisBasePoly,
    kudlaRallisEigenPoly_eval_siegelWeilPoint]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  ring

/-- **Capelli Matching at the Siegel-Weil Point (Trivial Module Form)**: on any trivial
`gl_m(ℂ)`-module `M`, `kudlaRallisOpV m n r₀` acts by the exact scalar
`(kudlaRallisEigenPoly m n r₀).eval (siegelWeilPoint m n) = ∏ r, 2 n r (m - n - r)`. -/
theorem kudlaRallisOpV_trivial_eq_eigenPoly_siegelWeilPoint (m n r₀ : ℕ) {M : Type*}
    [AddCommGroup M] [Module ℂ M] [LieRingModule (Matrix (Fin m) (Fin m) ℂ) M]
    [LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) M]
    (hTriv : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (w : M), ⁅A, w⁆ = 0)
    (v : M) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin m) (Fin m) ℂ) M
      ((kudlaRallisOpV m n r₀ : Subalgebra.center ℂ (glUEA m ℂ)) : glUEA m ℂ) v =
      (kudlaRallisEigenPoly m n r₀).eval (siegelWeilPoint m n) • v := by
  rw [kudlaRallisOpV_def, casimirPolyEval_apply_of_trivial_action hTriv,
    eval_kudlaRallisBasePoly, kudlaRallisEigenPoly_eval_siegelWeilPoint]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  ring

/-- Concrete non-vacuity witness for `kudlaRallisOpV_trivial_eq_eigenPoly_siegelWeilPoint` on the
trivial one-dimensional `gl_m(ℂ)`-module `TraceCharModule m ℂ 0`. -/
theorem kudlaRallisOpV_traceCharZero_apply (m n r₀ : ℕ) (x : TraceCharModule m ℂ 0) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin m) (Fin m) ℂ)
      (TraceCharModule m ℂ 0)
      ((kudlaRallisOpV m n r₀ : Subalgebra.center ℂ (glUEA m ℂ)) : glUEA m ℂ) x =
      (kudlaRallisEigenPoly m n r₀).eval (siegelWeilPoint m n) • x := by
  refine kudlaRallisOpV_trivial_eq_eigenPoly_siegelWeilPoint m n r₀ ?_ x
  intro A w
  ext
  simp
  rfl

/-- **Exact Nonvanishing Characterization**: for `n ≥ 1`, the Kudla-Rallis-Ichino eigenvalue
polynomial is nonzero at the Siegel-Weil point `s₀ = (m - n) / 2` if and only if
`m ≠ n + r` for every `r ∈ Finset.Icc 1 r₀`. -/
theorem kudlaRallisEigenPoly_eval_siegelWeilPoint_ne_zero_iff (m n r₀ : ℕ) (hn : 1 ≤ n) :
    (kudlaRallisEigenPoly m n r₀).eval (siegelWeilPoint m n) ≠ 0 ↔
      ∀ r ∈ Finset.Icc 1 r₀, m ≠ n + r := by
  rw [kudlaRallisEigenPoly_eval_siegelWeilPoint, Finset.prod_ne_zero_iff]
  refine forall₂_congr fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hpref : 2 * (n : ℂ) * (r : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero h2_ne hn_ne) hr_ne
  rw [mul_ne_zero_iff]
  constructor
  · intro h heq
    apply h.2
    rw [heq, Nat.cast_add]
    ring
  · intro hne
    refine ⟨hpref, ?_⟩
    intro hzero
    apply hne
    have hcast : (m : ℂ) = ((n + r : ℕ) : ℂ) := by
      rw [Nat.cast_add]
      linear_combination hzero
    exact Nat.cast_injective hcast

/-- Unconditional nonvanishing throughout the regularized first-term range `m ≤ n` (`1 ≤ n`). -/
theorem kudlaRallisEigenPoly_eval_siegelWeilPoint_ne_zero_of_le (m n r₀ : ℕ)
    (hn : 1 ≤ n) (hmn : m ≤ n) :
    (kudlaRallisEigenPoly m n r₀).eval (siegelWeilPoint m n) ≠ 0 := by
  rw [kudlaRallisEigenPoly_eval_siegelWeilPoint_ne_zero_iff m n r₀ hn]
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  omega

/-- Unconditional nonvanishing throughout the convergent Weil range `n + r₀ < m` (`1 ≤ n`). -/
theorem kudlaRallisEigenPoly_eval_siegelWeilPoint_ne_zero_of_lt (m n r₀ : ℕ)
    (hn : 1 ≤ n) (hmn : n + r₀ < m) :
    (kudlaRallisEigenPoly m n r₀).eval (siegelWeilPoint m n) ≠ 0 := by
  rw [kudlaRallisEigenPoly_eval_siegelWeilPoint_ne_zero_iff m n r₀ hn]
  intro r hr
  have hr2 : r ≤ r₀ := (Finset.mem_Icc.mp hr).2
  omega

/-! ### Section 3: Concrete instantiated witnesses for `U(1, 1)` and `U(2, 1)` -/

/-! #### Witness 1: `U(1, 1)` (`m = 2, r₀ = 1`) paired with `U(2, 2)` (`n = 2, s₀ = 0`) -/

/-- Siegel-Weil point `s₀ = 0` for `(U(1, 1), U(2, 2))`. -/
theorem u11_n2_siegelWeilPoint : siegelWeilPoint 2 2 = 0 := by
  rw [siegelWeilPoint_def]
  norm_num

/-- Explicit operator `z = C_2 - 4` in `Z(U(gl_2(ℂ)))` for `(U(1, 1), U(2, 2))`. -/
theorem u11_n2_kudlaRallisOpV :
    kudlaRallisOpV 2 2 1 =
      glCasimirCenterElem 2 ℂ - algebraMap ℂ (Subalgebra.center ℂ (glUEA 2 ℂ)) 4 := by
  rw [kudlaRallisOpV_def, kudlaRallisBasePoly_def]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton]
  have hnum :
      2 * ((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) =
      (4 : ℂ) := by norm_num
  rw [hnum, map_sub, casimirPolyEval_X, casimirPolyEval_C]

/-- Explicit matched operator `z' = C_4` in `Z(U(gl_4(ℂ)))` for `(U(1, 1), U(2, 2))`. -/
theorem u11_n2_kudlaRallisOpW :
    kudlaRallisOpW 2 2 1 = glCasimirCenterElem 4 ℂ := by
  rw [kudlaRallisOpW_def, kudlaRallisBasePoly_def]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton]
  have hnum :
      2 * ((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) =
      (4 : ℂ) := by norm_num
  have hshift : capelliCasimirShift 2 2 = -4 := by
    rw [capelliCasimirShift_eq]
    norm_num
  rw [hnum, map_sub, capelliPolyTransfer_X, capelliPolyTransfer_C, hshift]
  have hpoly : Polynomial.X - Polynomial.C (-4 : ℂ) - Polynomial.C (4 : ℂ) = Polynomial.X := by
    rw [map_neg, sub_neg_eq_add, add_sub_cancel_right]
  rw [hpoly]
  exact casimirPolyEval_X 4 ℂ

/-- Explicit eigenvalue polynomial `P_{2, 2, 1}(s) = 4 (s^2 - 1)` for `(U(1, 1), U(2, 2))`. -/
theorem u11_n2_eigenPoly_eval (s : ℂ) :
    (kudlaRallisEigenPoly 2 2 1).eval s = 4 * (s ^ 2 - 1) := by
  rw [eval_kudlaRallisEigenPoly]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton, u11_n2_siegelWeilPoint]
  ring

/-- Nonzero evaluation `P_{2, 2, 1}(0) = -4` at the Siegel-Weil point for `(U(1, 1), U(2, 2))`. -/
theorem u11_n2_eigenPoly_eval_siegelWeilPoint :
    (kudlaRallisEigenPoly 2 2 1).eval (siegelWeilPoint 2 2) = -4 := by
  rw [u11_n2_eigenPoly_eval, u11_n2_siegelWeilPoint]
  norm_num

/-- Nonvanishing at the Siegel-Weil point for `(U(1, 1), U(2, 2))`. -/
theorem u11_n2_eigenPoly_siegelWeilPoint_ne_zero :
    (kudlaRallisEigenPoly 2 2 1).eval (siegelWeilPoint 2 2) ≠ 0 := by
  rw [u11_n2_eigenPoly_eval_siegelWeilPoint]
  norm_num

/-- Exact boundary Casimir eigenvalue `4` for `r = 1` on `U(1, 1)` paired with `U(2, 2)`. -/
theorem u11_n2_boundary_eigenvalue :
    casimirEigenvalue 2 (thetaBoundaryWeight 2 2 1) = 4 := by
  rw [casimirEigenvalue_thetaBoundaryWeight 2 2 1 (by omega)]
  norm_num

/-- Boundary annihilation witness for `(U(1, 1), U(2, 2))`. -/
theorem u11_n2_annihilates_boundary {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) M]
    [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) M]
    (ev : M →ₗ[ℂ] ℂ)
    (hUpper : ∀ (i j : Fin 2), i < j → ∀ v : M, ev ⁅glUnit 2 ℂ i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin 2) (v : M),
      ev ⁅glUnit 2 ℂ i i, v⁆ = thetaBoundaryWeight 2 2 1 i * ev v)
    (v : M) :
    ev (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin 2) (Fin 2) ℂ) M
      ((kudlaRallisOpV 2 2 1 : Subalgebra.center ℂ (glUEA 2 ℂ)) : glUEA 2 ℂ) v) = 0 :=
  kudlaRallisOpV_annihilates_boundary 2 2 1 1 (by decide) (by omega) ev hUpper hCartan v

/-- Trivial-module action witness on `TraceCharModule 2 ℂ 0` for `(U(1, 1), U(2, 2))`. -/
private theorem u11_n2_traceCharZero_witness (x : TraceCharModule 2 ℂ 0) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      (TraceCharModule 2 ℂ 0)
      ((kudlaRallisOpV 2 2 1 : Subalgebra.center ℂ (glUEA 2 ℂ)) : glUEA 2 ℂ) x =
      (-4 : ℂ) • x := by
  rw [kudlaRallisOpV_traceCharZero_apply, u11_n2_eigenPoly_eval_siegelWeilPoint]

/-! #### Witness 2: `U(2, 1)` (`m = 3, r₀ = 1`) paired with `U(1, 1)` (`n = 1, s₀ = 1`) -/

/-- Siegel-Weil point `s₀ = 1` for `(U(2, 1), U(1, 1))`. -/
theorem u21_n1_siegelWeilPoint : siegelWeilPoint 3 1 = 1 := by
  rw [siegelWeilPoint_def]
  norm_num

/-- Explicit operator `z = C_3 + 2` in `Z(U(gl_3(ℂ)))` for `(U(2, 1), U(1, 1))`. -/
theorem u21_n1_kudlaRallisOpV :
    kudlaRallisOpV 3 1 1 =
      glCasimirCenterElem 3 ℂ + algebraMap ℂ (Subalgebra.center ℂ (glUEA 3 ℂ)) 2 := by
  rw [kudlaRallisOpV_def, kudlaRallisBasePoly_def]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton]
  have hnum :
      2 * ((1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) =
      (-2 : ℂ) := by norm_num
  rw [hnum, map_sub, casimirPolyEval_X, casimirPolyEval_C, map_neg, sub_neg_eq_add]

/-- Explicit matched operator `z' = C_2 + 1/2` in `Z(U(gl_2(ℂ)))` for `(U(2, 1), U(1, 1))`. -/
theorem u21_n1_kudlaRallisOpW :
    kudlaRallisOpW 3 1 1 =
      glCasimirCenterElem 2 ℂ +
        algebraMap ℂ (Subalgebra.center ℂ (glUEA 2 ℂ)) ((1 : ℂ) / 2) := by
  rw [kudlaRallisOpW_def, kudlaRallisBasePoly_def]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton]
  have hnum :
      2 * ((1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) =
      (-2 : ℂ) := by norm_num
  have hshift : capelliCasimirShift 3 1 = (3 : ℂ) / 2 := by
    rw [capelliCasimirShift_eq]
    norm_num
  rw [hnum, map_sub, capelliPolyTransfer_X, capelliPolyTransfer_C, hshift]
  have hpoly :
      Polynomial.X - Polynomial.C ((3 : ℂ) / 2) - Polynomial.C (-2 : ℂ) =
        Polynomial.X + Polynomial.C ((1 : ℂ) / 2) := by
    rw [sub_sub, ← map_add]
    have hadd : (3 : ℂ) / 2 + (-2 : ℂ) = -((1 : ℂ) / 2) := by norm_num
    rw [hadd, map_neg, sub_neg_eq_add]
  rw [hpoly, map_add, casimirPolyEval_X, casimirPolyEval_C]

/-- Explicit eigenvalue polynomial `P_{3, 1, 1}(s) = 2 s^2` for `(U(2, 1), U(1, 1))`. -/
theorem u21_n1_eigenPoly_eval (s : ℂ) :
    (kudlaRallisEigenPoly 3 1 1).eval s = 2 * s ^ 2 := by
  rw [eval_kudlaRallisEigenPoly]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton, u21_n1_siegelWeilPoint]
  ring

/-- Nonzero evaluation `P_{3, 1, 1}(1) = 2` at the Siegel-Weil point for `(U(2, 1), U(1, 1))`. -/
theorem u21_n1_eigenPoly_eval_siegelWeilPoint :
    (kudlaRallisEigenPoly 3 1 1).eval (siegelWeilPoint 3 1) = 2 := by
  rw [u21_n1_eigenPoly_eval, u21_n1_siegelWeilPoint]
  norm_num

/-- Nonvanishing at the Siegel-Weil point for `(U(2, 1), U(1, 1))`. -/
theorem u21_n1_eigenPoly_siegelWeilPoint_ne_zero :
    (kudlaRallisEigenPoly 3 1 1).eval (siegelWeilPoint 3 1) ≠ 0 := by
  rw [u21_n1_eigenPoly_eval_siegelWeilPoint]
  norm_num

/-- Exact boundary Casimir eigenvalue `-2` for `r = 1` on `U(2, 1)` paired with `U(1, 1)`. -/
theorem u21_n1_boundary_eigenvalue :
    casimirEigenvalue 3 (thetaBoundaryWeight 3 1 1) = -2 := by
  rw [casimirEigenvalue_thetaBoundaryWeight 3 1 1 (by omega)]
  norm_num

/-- Boundary annihilation witness for `(U(2, 1), U(1, 1))`. -/
theorem u21_n1_annihilates_boundary {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Matrix (Fin 3) (Fin 3) ℂ) M]
    [LieModule ℂ (Matrix (Fin 3) (Fin 3) ℂ) M]
    (ev : M →ₗ[ℂ] ℂ)
    (hUpper : ∀ (i j : Fin 3), i < j → ∀ v : M, ev ⁅glUnit 3 ℂ i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin 3) (v : M),
      ev ⁅glUnit 3 ℂ i i, v⁆ = thetaBoundaryWeight 3 1 1 i * ev v)
    (v : M) :
    ev (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin 3) (Fin 3) ℂ) M
      ((kudlaRallisOpV 3 1 1 : Subalgebra.center ℂ (glUEA 3 ℂ)) : glUEA 3 ℂ) v) = 0 :=
  kudlaRallisOpV_annihilates_boundary 3 1 1 1 (by decide) (by omega) ev hUpper hCartan v

/-- Trivial-module action witness on `TraceCharModule 3 ℂ 0` for `(U(2, 1), U(1, 1))`. -/
private theorem u21_n1_traceCharZero_witness (x : TraceCharModule 3 ℂ 0) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin 3) (Fin 3) ℂ)
      (TraceCharModule 3 ℂ 0)
      ((kudlaRallisOpV 3 1 1 : Subalgebra.center ℂ (glUEA 3 ℂ)) : glUEA 3 ℂ) x =
      (2 : ℂ) • x := by
  rw [kudlaRallisOpV_traceCharZero_apply, u21_n1_eigenPoly_eval_siegelWeilPoint]

/-! #### Witness 3: `U(2, 1)` (`m = 3, r₀ = 1`) paired with `U(3, 3)` (`n = 3, s₀ = 0`) -/

/-- Siegel-Weil point `s₀ = 0` for `(U(2, 1), U(3, 3))`. -/
theorem u21_n3_siegelWeilPoint : siegelWeilPoint 3 3 = 0 := by
  rw [siegelWeilPoint_def]
  norm_num

/-- Explicit operator `z = C_3 - 6` in `Z(U(gl_3(ℂ)))` for `(U(2, 1), U(3, 3))`. -/
theorem u21_n3_kudlaRallisOpV :
    kudlaRallisOpV 3 3 1 =
      glCasimirCenterElem 3 ℂ - algebraMap ℂ (Subalgebra.center ℂ (glUEA 3 ℂ)) 6 := by
  rw [kudlaRallisOpV_def, kudlaRallisBasePoly_def]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton]
  have hnum :
      2 * ((1 : ℕ) : ℂ) * ((3 : ℕ) : ℂ) * (((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) =
      (6 : ℂ) := by norm_num
  rw [hnum, map_sub, casimirPolyEval_X, casimirPolyEval_C]

/-- Explicit matched operator `z' = C_6 + 15/2` in `Z(U(gl_6(ℂ)))` for `(U(2, 1), U(3, 3))`. -/
theorem u21_n3_kudlaRallisOpW :
    kudlaRallisOpW 3 3 1 =
      glCasimirCenterElem 6 ℂ +
        algebraMap ℂ (Subalgebra.center ℂ (glUEA 6 ℂ)) ((15 : ℂ) / 2) := by
  rw [kudlaRallisOpW_def, kudlaRallisBasePoly_def]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton]
  have hnum :
      2 * ((1 : ℕ) : ℂ) * ((3 : ℕ) : ℂ) * (((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) =
      (6 : ℂ) := by norm_num
  have hshift : capelliCasimirShift 3 3 = -((27 : ℂ) / 2) := by
    rw [capelliCasimirShift_eq]
    norm_num
  rw [hnum, map_sub, capelliPolyTransfer_X, capelliPolyTransfer_C, hshift]
  have hpoly :
      Polynomial.X - Polynomial.C (-((27 : ℂ) / 2)) - Polynomial.C (6 : ℂ) =
        Polynomial.X + Polynomial.C ((15 : ℂ) / 2) := by
    rw [sub_sub, ← map_add]
    have hadd : -((27 : ℂ) / 2) + (6 : ℂ) = -((15 : ℂ) / 2) := by norm_num
    rw [hadd, map_neg, sub_neg_eq_add]
  rw [hpoly, map_add, casimirPolyEval_X, casimirPolyEval_C]

/-- Explicit eigenvalue polynomial `P_{3, 3, 1}(s) = 6 (s^2 - 1)` for `(U(2, 1), U(3, 3))`. -/
theorem u21_n3_eigenPoly_eval (s : ℂ) :
    (kudlaRallisEigenPoly 3 3 1).eval s = 6 * (s ^ 2 - 1) := by
  rw [eval_kudlaRallisEigenPoly]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton, u21_n3_siegelWeilPoint]
  ring

/-- Nonzero evaluation `P_{3, 3, 1}(0) = -6` at the Siegel-Weil point for `(U(2, 1), U(3, 3))`. -/
theorem u21_n3_eigenPoly_eval_siegelWeilPoint :
    (kudlaRallisEigenPoly 3 3 1).eval (siegelWeilPoint 3 3) = -6 := by
  rw [u21_n3_eigenPoly_eval, u21_n3_siegelWeilPoint]
  norm_num

/-- Nonvanishing at the Siegel-Weil point for `(U(2, 1), U(3, 3))`. -/
theorem u21_n3_eigenPoly_siegelWeilPoint_ne_zero :
    (kudlaRallisEigenPoly 3 3 1).eval (siegelWeilPoint 3 3) ≠ 0 := by
  rw [u21_n3_eigenPoly_eval_siegelWeilPoint]
  norm_num

/-- Exact boundary Casimir eigenvalue `6` for `r = 1` on `U(2, 1)` paired with `U(3, 3)`. -/
theorem u21_n3_boundary_eigenvalue :
    casimirEigenvalue 3 (thetaBoundaryWeight 3 3 1) = 6 := by
  rw [casimirEigenvalue_thetaBoundaryWeight 3 3 1 (by omega)]
  norm_num

/-- Boundary annihilation witness for `(U(2, 1), U(3, 3))`. -/
theorem u21_n3_annihilates_boundary {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Matrix (Fin 3) (Fin 3) ℂ) M]
    [LieModule ℂ (Matrix (Fin 3) (Fin 3) ℂ) M]
    (ev : M →ₗ[ℂ] ℂ)
    (hUpper : ∀ (i j : Fin 3), i < j → ∀ v : M, ev ⁅glUnit 3 ℂ i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin 3) (v : M),
      ev ⁅glUnit 3 ℂ i i, v⁆ = thetaBoundaryWeight 3 3 1 i * ev v)
    (v : M) :
    ev (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin 3) (Fin 3) ℂ) M
      ((kudlaRallisOpV 3 3 1 : Subalgebra.center ℂ (glUEA 3 ℂ)) : glUEA 3 ℂ) v) = 0 :=
  kudlaRallisOpV_annihilates_boundary 3 3 1 1 (by decide) (by omega) ev hUpper hCartan v

/-- Trivial-module action witness on `TraceCharModule 3 ℂ 0` for `(U(2, 1), U(3, 3))`. -/
private theorem u21_n3_traceCharZero_witness (x : TraceCharModule 3 ℂ 0) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin 3) (Fin 3) ℂ)
      (TraceCharModule 3 ℂ 0)
      ((kudlaRallisOpV 3 3 1 : Subalgebra.center ℂ (glUEA 3 ℂ)) : glUEA 3 ℂ) x =
      (-6 : ℂ) • x := by
  rw [kudlaRallisOpV_traceCharZero_apply, u21_n3_eigenPoly_eval_siegelWeilPoint]

end

end PaperLib.UnitarySiegelEisenstein
