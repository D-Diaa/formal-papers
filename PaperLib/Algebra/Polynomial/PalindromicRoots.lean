module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Root-Multiplicity Symmetry, Unit-Circle Criteria, and Annulus Inversion for Self-Reciprocal
Polynomials

This module develops the root-location, multiplicity, and annulus-inversion theory for
self-reciprocal (palindromic) univariate polynomials (`Polynomial.IsSelfReciprocal`) under standard
Lean axioms, building on `PaperLib.Algebra.Polynomial.SelfReciprocal` and
`TauCeti.Algebra.Polynomial.Reverse`:

1. **Root-multiplicity inversion symmetry and normed-field partitions**: `0` is never a root of a
   self-reciprocal polynomial over an integral domain, units and nonzero field elements share their
   root multiplicity with their multiplicative inverses (`p.roots.map Inv.inv = p.roots`), and
   roots inside `{‖z‖ < 1}` balance roots in `{1 < ‖z‖}`, yielding the unit-circle vs.
   punctured-disk dichotomy over `ℂ` and `ℝ`.
2. **Lindstrøm's palindromic root-multiplicity characterization**: over any field `K` with `2 ≠ 0`
   and an algebraically closed extension `L / K` (with specializations to `K = L`, `ℝ ↪ ℂ`, and
   `ℚ ↪ ℂ`), a nonzero polynomial `p : K[X]` is self-reciprocal if and only if `1` has even root
   multiplicity in `L` and every root `z ≠ ±1` is nonzero with equal multiplicity at `z` and `z⁻¹`.
3. **Konvalina–Matache unit-circle root criterion**: via discrete cosine orthogonality at the
   `(2 * m + 1)`-th roots of unity and the intermediate value theorem, any positive-even-degree
   self-reciprocal polynomial over `ℝ` or `ℚ` with `|p.coeff (n / 2)| ≤ |p.coeff k|` for some
   `k < n / 2` possesses a complex root on `‖z‖ = 1` (alongside the odd-degree root `-1`).
4. **Palindromic annulus inversion**: root-reversal equivalences and disk-exclusion annulus bounds
   forcing `r ≤ ‖z‖ ≤ r⁻¹` (resp. `r < ‖z‖ < r⁻¹`) when neither `p` nor `p.reverse` vanishes on
   `Metric.ball 0 r` (resp. `Metric.closedBall 0 r`), specialized to self-reciprocal polynomials and
   `ℝ[X]` over `ℂ`.

## Main results

* `PaperLib.Polynomial.IsSelfReciprocal.not_isRoot_zero`,
  `PaperLib.Polynomial.IsSelfReciprocal.zero_notMem_roots`,
  `PaperLib.Polynomial.IsSelfReciprocal.rootMultiplicity_unit_inv`,
  `PaperLib.Polynomial.IsSelfReciprocal.X_sub_C_pow_dvd_unit_inv_iff`,
  `PaperLib.Polynomial.IsSelfReciprocal.rootMultiplicity_inv`,
  `PaperLib.Polynomial.IsSelfReciprocal.rootMultiplicity_eq_inv`,
  `PaperLib.Polynomial.IsSelfReciprocal.X_sub_C_pow_dvd_iff_inv`,
  `PaperLib.Polynomial.IsSelfReciprocal.count_roots_unit_inv`,
  `PaperLib.Polynomial.IsSelfReciprocal.count_roots_inv`,
  `PaperLib.Polynomial.IsSelfReciprocal.map_inv_roots`,
  `PaperLib.Polynomial.IsSelfReciprocal.map_of_natDegree_eq`,
  `PaperLib.Polynomial.IsSelfReciprocal.map_complex`: zero exclusion, root-multiplicity inversion
  symmetry, and degree-preserving base change.
* `PaperLib.Polynomial.reverse_map_of_injective`,
  `PaperLib.Polynomial.isSelfReciprocal_map_iff`,
  `PaperLib.Polynomial.IsSelfReciprocal.even_rootMultiplicity_one`,
  `PaperLib.Polynomial.isSelfReciprocal_iff_rootMultiplicity`,
  `PaperLib.Polynomial.isSelfReciprocal_iff_rootMultiplicity_self`,
  `PaperLib.Polynomial.isSelfReciprocal_real_iff_rootMultiplicity`,
  `PaperLib.Polynomial.isSelfReciprocal_rat_iff_rootMultiplicity`: base-change invariance and
  Lindstrøm's multiplicity characterization (with `ZMod 2`, `p = X`, and `X + 1` sharpness
  witnesses).
* `PaperLib.Polynomial.IsSelfReciprocal.card_roots_lt_one_eq_one_lt`,
  `PaperLib.Polynomial.IsSelfReciprocal.card_roots_le_one_eq_one_le`,
  `PaperLib.Polynomial.IsSelfReciprocal.card_roots_eq_two_mul_card_lt_one_add_card_eq_one`,
  `PaperLib.Polynomial.IsSelfReciprocal.natDegree_eq_two_mul_lt_one_add_eq_one_of_splits`,
  `PaperLib.Polynomial.IsSelfReciprocal.natDegree_eq_two_mul_card_lt_one_add_card_eq_one`,
  `PaperLib.Polynomial.IsSelfReciprocal.even_card_roots_norm_eq_one_of_even_natDegree`,
  `PaperLib.Polynomial.IsSelfReciprocal.odd_card_roots_norm_eq_one_of_odd_natDegree`: balanced
  root-count and degree partitions over normed and algebraically closed normed fields.
* `PaperLib.Polynomial.IsSelfReciprocal.dichotomy`,
  `PaperLib.Polynomial.IsSelfReciprocal.not_forall_roots_norm_eq_one_iff`,
  `PaperLib.Polynomial.IsSelfReciprocal.forall_roots_norm_eq_one_iff_card_lt_one_eq_zero`,
  `PaperLib.Polynomial.IsSelfReciprocal.dichotomy_real`,
  `PaperLib.Polynomial.IsSelfReciprocal.natDegree_eq_two_mul_card_lt_one_add_card_eq_one_real`:
  unit-circle vs. punctured-disk dichotomy over `ℂ` and `ℝ`.
* `PaperLib.Polynomial.IsSelfReciprocal.exists_norm_eq_one_aeval_eq_zero`,
  `PaperLib.Polynomial.IsSelfReciprocal.exists_norm_eq_one_aeval_eq_zero_rat`,
  `PaperLib.Polynomial.IsSelfReciprocal.exists_norm_eq_one_aeval_eq_zero_of_odd`:
  Konvalina–Matache unit-circle root theorem and odd-degree companion.
* `PaperLib.Polynomial.isRoot_reverse_iff`,
  `PaperLib.Polynomial.isRoot_iff_isRoot_reverse_inv`,
  `PaperLib.Polynomial.isRoot_map_reverse_complex_iff`,
  `PaperLib.Polynomial.norm_mem_annulus_of_not_isRoot_ball`,
  `PaperLib.Polynomial.norm_mem_openAnnulus_of_not_isRoot_closedBall`,
  `PaperLib.Polynomial.IsSelfReciprocal.norm_mem_annulus_of_not_isRoot_ball`,
  `PaperLib.Polynomial.IsSelfReciprocal.norm_mem_openAnnulus_of_not_isRoot_closedBall`,
  `PaperLib.Polynomial.norm_mem_annulus_of_not_aeval_zero_ball`,
  `PaperLib.Polynomial.norm_mem_openAnnulus_of_not_aeval_zero_closedBall`,
  `PaperLib.Polynomial.IsSelfReciprocal.norm_mem_annulus_of_not_aeval_zero_ball`,
  `PaperLib.Polynomial.IsSelfReciprocal.norm_mem_openAnnulus_of_not_aeval_zero_closedBall`:
  palindromic root reversal and annulus inversion bounds.

## References

* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Springer, 1995,
  doi:10.1007/978-1-4612-0793-1.
* A. Cohn, "Über die Anzahl der Wurzeln einer algebraischen Gleichung in einem Kreise",
  *Mathematische Zeitschrift* 14 (1922), no. 1, 110–148, doi:10.1007/bf01215894.
* P. Erdős and P. Turán, "On the distribution of roots of polynomials",
  *Annals of Mathematics* (1950), doi:10.2307/1969500.
* M. Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  doi:10.1090/surv/003.
* V. V. Prasolov, *Polynomials*, Springer, 2004, doi:10.1007/978-3-642-03980-5.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  doi:10.1093/oso/9780198534938.001.0001.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press, 2000,
  doi:10.1017/cbo9780511542916.
* A. Schinzel, "Self-inversive polynomials with all zeros on the unit circle",
  *The Ramanujan Journal* 9 (2005), no. 1–2, 19–23, doi:10.1007/s11139-005-0821-9.
* S. R. Weller, W. Moran, B. Ninness, and A. D. Pollington, "Sampling zeros and the
  Euler–Frobenius polynomials", *IEEE Transactions on Automatic Control* 46 (2001), no. 2,
  340–343, doi:10.1109/9.905706.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section RootMultiplicitySymmetry

/-- A nonzero self-reciprocal polynomial over any semiring `R` does not have `0` as a root. -/
theorem IsSelfReciprocal.not_isRoot_zero {R : Type*} [Semiring R] {p : R[X]}
    (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0) : ¬ p.IsRoot 0 :=
  hp.eval_zero_ne_zero hp0

/-- Over any integral domain `R`, `(0 : R)` never belongs to the root multiset of a
self-reciprocal polynomial `p : R[X]` (including `p = 0`, where `p.roots = 0`). -/
theorem IsSelfReciprocal.zero_notMem_roots {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hp : p.IsSelfReciprocal) : (0 : R) ∉ p.roots := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [mem_roots hp0]
    exact IsSelfReciprocal.not_isRoot_zero hp hp0

/-- Over any commutative ring `R`, a self-reciprocal polynomial `p : R[X]` has the same root
multiplicity at a unit `u : Rˣ` and its inverse `u⁻¹`. -/
theorem IsSelfReciprocal.rootMultiplicity_unit_inv {R : Type*} [CommRing R] {p : R[X]}
    (hp : p.IsSelfReciprocal) (u : Rˣ) :
    p.rootMultiplicity ((u⁻¹ : Rˣ) : R) = p.rootMultiplicity (u : R) := by
  conv_lhs => rw [← hp.reverse_eq]
  exact p.rootMultiplicity_reflect le_rfl u

/-- Over any commutative ring `R`, for a self-reciprocal polynomial `p : R[X]`, a unit `u : Rˣ`,
and `k : ℕ`, `(X - C ↑u⁻¹) ^ k ∣ p ↔ (X - C ↑u) ^ k ∣ p`. -/
theorem IsSelfReciprocal.X_sub_C_pow_dvd_unit_inv_iff {R : Type*} [CommRing R] {p : R[X]}
    (hp : p.IsSelfReciprocal) (u : Rˣ) (k : ℕ) :
    (X - C ((u⁻¹ : Rˣ) : R)) ^ k ∣ p ↔ (X - C (u : R)) ^ k ∣ p := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [← le_rootMultiplicity_iff hp0, ← le_rootMultiplicity_iff hp0,
      IsSelfReciprocal.rootMultiplicity_unit_inv hp u]

/-- Over any field `R`, a self-reciprocal polynomial `p : R[X]` has equal root multiplicities at
any nonzero `x : R` and its inverse `x⁻¹`. -/
theorem IsSelfReciprocal.rootMultiplicity_inv {R : Type*} [Field R] {p : R[X]}
    (hp : p.IsSelfReciprocal) {x : R} (hx : x ≠ 0) :
    p.rootMultiplicity x⁻¹ = p.rootMultiplicity x := by
  conv_lhs => rw [← hp.reverse_eq]
  exact p.rootMultiplicity_reverse hx

/-- Over any field `K`, a self-reciprocal polynomial `p : K[X]` has equal root multiplicities at any
nonzero element `z : K` and its inverse `z⁻¹`. -/
theorem IsSelfReciprocal.rootMultiplicity_eq_inv {K : Type*} [Field K] {p : K[X]}
    (hp : p.IsSelfReciprocal) {z : K} (hz : z ≠ 0) :
    p.rootMultiplicity z = p.rootMultiplicity z⁻¹ :=
  (IsSelfReciprocal.rootMultiplicity_inv hp hz).symm

/-- Over any field `R`, for a self-reciprocal polynomial `p : R[X]`, nonzero `x : R`, and `k : ℕ`,
`(X - C x) ^ k ∣ p ↔ (X - C x⁻¹) ^ k ∣ p`. -/
theorem IsSelfReciprocal.X_sub_C_pow_dvd_iff_inv {R : Type*} [Field R] {p : R[X]}
    (hp : p.IsSelfReciprocal) {x : R} (hx : x ≠ 0) (k : ℕ) :
    (X - C x) ^ k ∣ p ↔ (X - C x⁻¹) ^ k ∣ p := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [← le_rootMultiplicity_iff hp0, ← le_rootMultiplicity_iff hp0,
      IsSelfReciprocal.rootMultiplicity_inv hp hx]

/-- Over any integral domain `R`, a self-reciprocal polynomial `p : R[X]` has equal root counts
at a unit `u : Rˣ` and its inverse `u⁻¹`. -/
theorem IsSelfReciprocal.count_roots_unit_inv {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {p : R[X]} (hp : p.IsSelfReciprocal) (u : Rˣ) :
    p.roots.count ((u⁻¹ : Rˣ) : R) = p.roots.count (u : R) := by
  rw [count_roots, count_roots, IsSelfReciprocal.rootMultiplicity_unit_inv hp u]

/-- Over any field `R`, a self-reciprocal polynomial `p : R[X]` has equal root counts at any nonzero
`x : R` and its inverse `x⁻¹`. -/
theorem IsSelfReciprocal.count_roots_inv {R : Type*} [Field R] [DecidableEq R] {p : R[X]}
    (hp : p.IsSelfReciprocal) {x : R} (hx : x ≠ 0) :
    p.roots.count x⁻¹ = p.roots.count x := by
  rw [count_roots, count_roots, IsSelfReciprocal.rootMultiplicity_inv hp hx]

/-- Over any field `R`, inversion `Inv.inv` preserves the root multiset `p.roots` (with exact
multiplicities) of any self-reciprocal polynomial `p : R[X]`. -/
theorem IsSelfReciprocal.map_inv_roots {R : Type*} [Field R] {p : R[X]}
    (hp : p.IsSelfReciprocal) : p.roots.map Inv.inv = p.roots := by
  classical
  refine Multiset.ext.mpr fun x ↦ ?_
  conv_lhs => rw [← inv_inv x]
  rw [Multiset.count_map_eq_count' Inv.inv p.roots inv_injective]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inv_zero]
  · exact IsSelfReciprocal.count_roots_inv hp hx

/-- Mapping a self-reciprocal polynomial along a ring homomorphism `f : R →+* S` that preserves
`natDegree` preserves `Polynomial.IsSelfReciprocal`. -/
theorem IsSelfReciprocal.map_of_natDegree_eq {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {p : R[X]} (hp : p.IsSelfReciprocal) (hdeg : (p.map f).natDegree = p.natDegree) :
    (p.map f).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, reverse, hdeg, reflect_map, ← reverse, hp.reverse_eq]

/-- Mapping a self-reciprocal real polynomial `p : ℝ[X]` along `algebraMap ℝ ℂ` preserves
`Polynomial.IsSelfReciprocal`. -/
theorem IsSelfReciprocal.map_complex {p : ℝ[X]} (hp : p.IsSelfReciprocal) :
    (p.map (algebraMap ℝ ℂ)).IsSelfReciprocal :=
  IsSelfReciprocal.map_of_natDegree_eq (algebraMap ℝ ℂ) hp
    (natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p)

end RootMultiplicitySymmetry

/-! ### Lindstrøm's Palindromic Root-Multiplicity Characterization -/

section PalindromicRootMultiplicity

/-- Polynomial reversal commutes with mapping along any injective semiring homomorphism
`f : R →+* S`. -/
theorem reverse_map_of_injective {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) :
    (p.map f).reverse = p.reverse.map f := by
  rw [reverse, reverse, natDegree_map_eq_of_injective hf, reflect_map]

/-- An injective semiring homomorphism `f : R →+* S` preserves and reflects
`Polynomial.IsSelfReciprocal`. -/
theorem isSelfReciprocal_map_iff {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) {p : R[X]} :
    (p.map f).IsSelfReciprocal ↔ p.IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, isSelfReciprocal_iff, reverse_map_of_injective hf,
    (map_injective f hf).eq_iff]

/-- Over a field `K` with `2 ≠ 0`, `1` has even root multiplicity in any nonzero self-reciprocal
polynomial `p : K[X]`. -/
theorem IsSelfReciprocal.even_rootMultiplicity_one {K : Type*} [Field K] [NeZero (2 : K)]
    {p : K[X]} (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0) :
    Even (p.rootMultiplicity 1) := by
  set k := p.rootMultiplicity 1
  obtain ⟨Q, hfac, hQndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 1
  have hQeval : Q.eval 1 ≠ 0 := mt dvd_iff_isRoot.mpr hQndvd
  have hpow_ne : (X - C (1 : K)) ^ k ≠ 0 := pow_ne_zero k (X_sub_C_ne_zero 1)
  have hrev := congrArg reverse hfac
  rw [hp.reverse_eq, reverse_mul_of_domain, reverse_X_sub_C_pow,
    show (1 - C (1 : K) * X : K[X]) = (-1) * (X - C 1) by rw [C_1]; ring,
    mul_pow, mul_comm ((-1 : K[X]) ^ k), mul_assoc] at hrev
  have hQ_eq : (-1 : K[X]) ^ k * Q.reverse = Q := by
    apply mul_left_cancel₀ hpow_ne
    calc (X - C (1 : K)) ^ k * ((-1 : K[X]) ^ k * Q.reverse) = p := hrev.symm
      _ = (X - C (1 : K)) ^ k * Q := hfac
  have hev := congrArg (eval 1) hQ_eq
  rw [eval_mul, eval_pow, eval_neg, eval_one, eval_reverse_of_ne_zero Q one_ne_zero, one_pow,
    one_mul, inv_one] at hev
  have hpow1 : (-1 : K) ^ k = 1 := by
    apply mul_right_cancel₀ hQeval
    simpa [one_mul] using hev
  rcases Nat.even_or_odd k with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hpow1
    exact absurd (by linear_combination -hpow1 : (2 : K) = 0) (NeZero.ne 2)

private lemma reverse_finset_prod_of_domain {R ι : Type*} [CommRing R] [IsDomain R] (s : Finset ι)
    (g : ι → R[X]) : (∏ i ∈ s, g i).reverse = ∏ i ∈ s, (g i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, reverse_C, C_1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih]

/-- **Lindstrøm's palindromic root-multiplicity characterization**: over a field `K` with `2 ≠ 0`
and an algebraically closed extension `L / K`, a nonzero polynomial `p : K[X]` is self-reciprocal if
and only if `1` has even root multiplicity in `p.map (algebraMap K L)` and every root `z ≠ ±1` in
`L` is nonzero and has the same multiplicity as `z⁻¹`. -/
theorem isSelfReciprocal_iff_rootMultiplicity {K : Type*} (L : Type*) [Field K] [NeZero (2 : K)]
    [Field L] [IsAlgClosed L] [Algebra K L] {p : K[X]} (hp : p ≠ 0) :
    p.IsSelfReciprocal ↔
      Even ((p.map (algebraMap K L)).rootMultiplicity 1) ∧
        ∀ z : L, z ≠ 1 → z ≠ -1 → (p.map (algebraMap K L)).IsRoot z →
          z ≠ 0 ∧ (p.map (algebraMap K L)).rootMultiplicity z =
            (p.map (algebraMap K L)).rootMultiplicity z⁻¹ := by
  classical
  set f := algebraMap K L
  set q := p.map f
  have hf_inj : Function.Injective f := f.injective
  have hq0 : q ≠ 0 := mt (_root_.Polynomial.map_eq_zero_iff hf_inj).mp hp
  have h2L : NeZero (2 : L) :=
    ⟨fun h ↦ NeZero.ne (2 : K) (hf_inj (by rw [map_ofNat, map_zero]; exact h))⟩
  constructor
  · intro hsr
    have hq_sr : q.IsSelfReciprocal := (isSelfReciprocal_map_iff hf_inj).mpr hsr
    refine ⟨@IsSelfReciprocal.even_rootMultiplicity_one L _ h2L q hq_sr hq0, fun z _ _ hz ↦ ?_⟩
    have hz0 : z ≠ 0 := by intro h0; subst h0; exact hq_sr.eval_zero_ne_zero hq0 hz
    exact ⟨hz0, IsSelfReciprocal.rootMultiplicity_eq_inv hq_sr hz0⟩
  · rintro ⟨heven1, hmult⟩
    rw [← isSelfReciprocal_map_iff hf_inj, isSelfReciprocal_iff]
    change q.reverse = q
    have hmem_root : ∀ z : L, z ∈ q.roots.toFinset ↔ q.IsRoot z := fun z ↦ by
      rw [Multiset.mem_toFinset, mem_roots hq0]
    have hne0_mem : ∀ z ∈ q.roots.toFinset, z ≠ 0 := fun z hz h0 ↦ by
      rw [h0] at hz
      exact (hmult 0 zero_ne_one (neg_ne_zero.mpr one_ne_zero).symm
        ((hmem_root 0).mp hz)).1 rfl
    have hmult_inv : ∀ z ∈ q.roots.toFinset,
        q.rootMultiplicity z = q.rootMultiplicity z⁻¹ := fun z hz ↦ by
      by_cases hz1 : z = 1; · simp [hz1]
      by_cases hzm1 : z = -1; · simp [hzm1]
      exact (hmult z hz1 hzm1 ((hmem_root z).mp hz)).2
    have hinv_mem : ∀ z ∈ q.roots.toFinset, z⁻¹ ∈ q.roots.toFinset := fun z hz ↦ by
      rw [hmem_root, ← rootMultiplicity_pos hq0, ← hmult_inv z hz, rootMultiplicity_pos hq0]
      exact (hmem_root z).mp hz
    have hsplit : q = C q.leadingCoeff *
        ∏ z ∈ q.roots.toFinset, (X - C z) ^ q.rootMultiplicity z := by
      have hpr := (IsAlgClosed.splits q).eq_prod_roots
      rw [Finset.prod_multiset_map_count] at hpr; simpa [count_roots] using hpr
    have hrev_fac : ∀ z ∈ q.roots.toFinset,
        ((X - C z) ^ q.rootMultiplicity z).reverse =
          C ((-z) ^ q.rootMultiplicity z) * (X - C z⁻¹) ^ q.rootMultiplicity z := fun z hz ↦ by
      have hz0 : z ≠ 0 := hne0_mem z hz
      have hlin : (1 - C z * X : L[X]) = C (-z) * (X - C z⁻¹) := by
        simp only [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hz0, C_neg, C_1]; ring
      rw [reverse_X_sub_C_pow, hlin, mul_pow, ← C_pow]
    have hscalar : ∏ z ∈ q.roots.toFinset, (-z) ^ q.rootMultiplicity z = 1 := by
      refine Finset.prod_involution (fun z _ ↦ z⁻¹) (fun z hz ↦ ?_) (fun z hz hne heq ↦ ?_)
        hinv_mem (fun z _ ↦ inv_inv z)
      · rw [← hmult_inv z hz, ← mul_pow, neg_mul_neg, mul_inv_cancel₀ (hne0_mem z hz), one_pow]
      · have hsq : z ^ 2 = 1 := by
          calc z ^ 2 = z * z := sq z
            _ = z * z⁻¹ := by rw [heq]
            _ = 1 := mul_inv_cancel₀ (hne0_mem z hz)
        rcases sq_eq_one_iff.mp hsq with rfl | rfl
        · exact hne heven1.neg_one_pow
        · exact hne (by simp)
    have hprod_eq : ∏ z ∈ q.roots.toFinset, (X - C z⁻¹) ^ q.rootMultiplicity z =
        ∏ z ∈ q.roots.toFinset, (X - C z) ^ q.rootMultiplicity z :=
      Finset.prod_bij (fun z _ ↦ z⁻¹) hinv_mem (fun _ _ _ _ h ↦ inv_injective h)
        (fun z hz ↦ ⟨z⁻¹, hinv_mem z hz, inv_inv z⟩) (fun z hz ↦ by rw [hmult_inv z hz])
    conv_lhs => rw [hsplit]
    rw [reverse_mul_of_domain, reverse_C, reverse_finset_prod_of_domain,
      Finset.prod_congr rfl hrev_fac, Finset.prod_mul_distrib, ← map_prod, hscalar, hprod_eq,
      ← mul_assoc, ← C_mul, mul_one, ← hsplit]

/-- Specialization of `PaperLib.Polynomial.isSelfReciprocal_iff_rootMultiplicity` to an
algebraically closed field `K` with `2 ≠ 0`. -/
theorem isSelfReciprocal_iff_rootMultiplicity_self {K : Type*} [Field K] [NeZero (2 : K)]
    [IsAlgClosed K] {p : K[X]} (hp : p ≠ 0) :
    p.IsSelfReciprocal ↔
      Even (p.rootMultiplicity 1) ∧
        ∀ z : K, z ≠ 1 → z ≠ -1 → p.IsRoot z →
          z ≠ 0 ∧ p.rootMultiplicity z = p.rootMultiplicity z⁻¹ := by
  simpa using isSelfReciprocal_iff_rootMultiplicity K hp

/-- Specialization of `PaperLib.Polynomial.isSelfReciprocal_iff_rootMultiplicity` to `ℝ[X]` over
`ℂ`. -/
theorem isSelfReciprocal_real_iff_rootMultiplicity {p : ℝ[X]} (hp : p ≠ 0) :
    p.IsSelfReciprocal ↔
      Even ((p.map (algebraMap ℝ ℂ)).rootMultiplicity 1) ∧
        ∀ z : ℂ, z ≠ 1 → z ≠ -1 → (p.map (algebraMap ℝ ℂ)).IsRoot z →
          z ≠ 0 ∧ (p.map (algebraMap ℝ ℂ)).rootMultiplicity z =
            (p.map (algebraMap ℝ ℂ)).rootMultiplicity z⁻¹ :=
  isSelfReciprocal_iff_rootMultiplicity ℂ hp

/-- Specialization of `PaperLib.Polynomial.isSelfReciprocal_iff_rootMultiplicity` to `ℚ[X]` over
`ℂ`. -/
theorem isSelfReciprocal_rat_iff_rootMultiplicity {p : ℚ[X]} (hp : p ≠ 0) :
    p.IsSelfReciprocal ↔
      Even ((p.map (algebraMap ℚ ℂ)).rootMultiplicity 1) ∧
        ∀ z : ℂ, z ≠ 1 → z ≠ -1 → (p.map (algebraMap ℚ ℂ)).IsRoot z →
          z ≠ 0 ∧ (p.map (algebraMap ℚ ℂ)).rootMultiplicity z =
            (p.map (algebraMap ℚ ℂ)).rootMultiplicity z⁻¹ :=
  isSelfReciprocal_iff_rootMultiplicity ℂ hp

/-- Sharpness witness for characteristic `2`: over `ZMod 2`, `X + 1` is nonzero and
self-reciprocal, yet in every field extension `L` of `ZMod 2` (in particular, in its algebraic
closure) `1` has odd root multiplicity `1`. -/
theorem isSelfReciprocal_X_add_one_zmod2_odd_rootMultiplicity :
    (X + 1 : (ZMod 2)[X]) ≠ 0 ∧ (X + 1 : (ZMod 2)[X]).IsSelfReciprocal ∧
      ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra (ZMod 2) L),
        ((X + 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) L)).rootMultiplicity 1 = 1 ∧
        ¬ Even (((X + 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) L)).rootMultiplicity 1) := by
  classical
  have hne : (X + 1 : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (·.coeff 0) h0
    simp at hc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hne, isSelfReciprocal_X_add_one,
    AlgebraicClosure (ZMod 2), inferInstance, inferInstance, inferInstance, ?_⟩
  have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) 2,
      show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hneg1 : (-1 : AlgebraicClosure (ZMod 2)) = 1 := by
    rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]
  have hmap : (X + 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) =
      X - C (1 : AlgebraicClosure (ZMod 2)) := by
    rw [_root_.Polynomial.map_add, _root_.Polynomial.map_X, _root_.Polynomial.map_one,
      sub_eq_add_neg, ← C_1, ← C_neg, hneg1, C_1]
  rw [hmap, rootMultiplicity_X_sub_C, ite_eq_left rfl]
  decide

/-- Sharpness witness for `z ≠ 0`: over any field `K` and extension `L`, `p = X` is nonzero and
not self-reciprocal, yet satisfies `Even (mult 1)` and `mult z = mult z⁻¹` for every root
`z ≠ ±1` (because `0⁻¹ = 0`). -/
theorem not_isSelfReciprocal_X_of_rootMultiplicity_inv {K : Type*} (L : Type*) [Field K]
    [Field L] [Algebra K L] :
    (X : K[X]) ≠ 0 ∧ ¬ (X : K[X]).IsSelfReciprocal ∧
      Even (((X : K[X]).map (algebraMap K L)).rootMultiplicity 1) ∧
      ∀ z : L, z ≠ 1 → z ≠ -1 → ((X : K[X]).map (algebraMap K L)).IsRoot z →
        ((X : K[X]).map (algebraMap K L)).rootMultiplicity z =
          ((X : K[X]).map (algebraMap K L)).rootMultiplicity z⁻¹ := by
  classical
  refine ⟨X_ne_zero, not_isSelfReciprocal_X, ?_, ?_⟩
  · have hX : (X : L[X]) = X - C 0 := by simp
    rw [_root_.Polynomial.map_X, hX, rootMultiplicity_X_sub_C, ite_eq_right (by norm_num)]
    exact Even.zero
  · intro z _ _ hz
    simp only [_root_.Polynomial.map_X, IsRoot.def, eval_X] at hz
    subst hz
    simp

/-- Asymmetry witness at `1` vs. `-1`: `X + 1 : ℚ[X]` is self-reciprocal with odd multiplicity `1`
at `-1` and even multiplicity `0` at `1`. -/
theorem isSelfReciprocal_X_add_one_rat_rootMultiplicity_neg_one :
    (X + 1 : ℚ[X]).IsSelfReciprocal ∧
      ((X + 1 : ℚ[X]).map (algebraMap ℚ ℂ)).rootMultiplicity (-1) = 1 ∧
      ((X + 1 : ℚ[X]).map (algebraMap ℚ ℂ)).rootMultiplicity 1 = 0 := by
  have h : (X + 1 : ℚ[X]).map (algebraMap ℚ ℂ) = X - C (-1 : ℂ) := by
    simp [_root_.Polynomial.map_add, sub_eq_add_neg]
  refine ⟨isSelfReciprocal_X_add_one,
    by rw [h, rootMultiplicity_X_sub_C, ite_eq_left rfl],
    by rw [h, rootMultiplicity_X_sub_C, ite_eq_right (by norm_num)]⟩

end PalindromicRootMultiplicity

section NormedFieldPartition

private lemma card_roots_partition_norm {K : Type*} [NormedField K] (p : K[X]) :
    p.roots.card =
      (p.roots.filter fun z : K ↦ ‖z‖ < 1).card +
        (p.roots.filter fun z : K ↦ ‖z‖ = 1).card +
        (p.roots.filter fun z : K ↦ 1 < ‖z‖).card := by
  have h1 : p.roots.card =
      (p.roots.filter fun z : K ↦ ‖z‖ < 1).card +
        (p.roots.filter fun z : K ↦ ¬ ‖z‖ < 1).card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have h2 : (p.roots.filter fun z : K ↦ ¬ ‖z‖ < 1).card =
      (p.roots.filter fun z : K ↦ ‖z‖ = 1).card +
        (p.roots.filter fun z : K ↦ 1 < ‖z‖).card := by
    have hsplit := congrArg Multiset.card
      (Multiset.filter_add_not (fun z : K ↦ ‖z‖ = 1) (p.roots.filter fun z : K ↦ ¬ ‖z‖ < 1))
    rw [Multiset.card_add] at hsplit
    have heq : ((p.roots.filter fun z : K ↦ ¬ ‖z‖ < 1).filter fun z : K ↦ ‖z‖ = 1) =
        p.roots.filter fun z : K ↦ ‖z‖ = 1 := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, not_lt.mpr h.ge⟩⟩
    have hgt : ((p.roots.filter fun z : K ↦ ¬ ‖z‖ < 1).filter fun z : K ↦ ¬ ‖z‖ = 1) =
        p.roots.filter fun z : K ↦ 1 < ‖z‖ := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun z _ ↦ ?_
      constructor
      · intro ⟨hne, hle⟩
        exact lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hne)
      · intro h
        exact ⟨h.ne', not_lt.mpr h.le⟩
    rw [heq, hgt] at hsplit
    exact hsplit.symm
  omega

/-- For any self-reciprocal polynomial `p : K[X]` over a normed field `K`, the number of roots
(counted with multiplicity) inside `{z | ‖z‖ < 1}` equals the number of roots in `{z | 1 < ‖z‖}`. -/
theorem IsSelfReciprocal.card_roots_lt_one_eq_one_lt {K : Type*} [NormedField K] {p : K[X]}
    (hp : p.IsSelfReciprocal) :
    (p.roots.filter fun z : K ↦ ‖z‖ < 1).card = (p.roots.filter fun z : K ↦ 1 < ‖z‖).card := by
  have hcongr : (p.roots.filter fun z : K ↦ ‖z‖ < 1) = p.roots.filter fun z : K ↦ 1 < ‖z⁻¹‖ := by
    refine Multiset.filter_congr fun z hz ↦ ?_
    have hz0 : z ≠ 0 := fun h0 ↦ IsSelfReciprocal.zero_notMem_roots hp (h0 ▸ hz)
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    rw [norm_inv, one_lt_inv₀ hnorm_pos]
  have hfm : (p.roots.filter fun z : K ↦ 1 < ‖z⁻¹‖).map Inv.inv =
      (p.roots.map Inv.inv).filter fun z : K ↦ 1 < ‖z‖ :=
    (Multiset.filter_map (fun z : K ↦ 1 < ‖z‖) Inv.inv p.roots).symm
  rw [hcongr, ← Multiset.card_map Inv.inv, hfm, IsSelfReciprocal.map_inv_roots hp]

/-- For any self-reciprocal polynomial `p : K[X]` over a normed field `K`, the number of roots
(counted with multiplicity) inside `{z | ‖z‖ ≤ 1}` equals the number of roots in `{z | 1 ≤ ‖z‖}`. -/
theorem IsSelfReciprocal.card_roots_le_one_eq_one_le {K : Type*} [NormedField K] {p : K[X]}
    (hp : p.IsSelfReciprocal) :
    (p.roots.filter fun z : K ↦ ‖z‖ ≤ 1).card = (p.roots.filter fun z : K ↦ 1 ≤ ‖z‖).card := by
  have hcongr : (p.roots.filter fun z : K ↦ ‖z‖ ≤ 1) = p.roots.filter fun z : K ↦ 1 ≤ ‖z⁻¹‖ := by
    refine Multiset.filter_congr fun z hz ↦ ?_
    have hz0 : z ≠ 0 := fun h0 ↦ IsSelfReciprocal.zero_notMem_roots hp (h0 ▸ hz)
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    rw [norm_inv, one_le_inv₀ hnorm_pos]
  have hfm : (p.roots.filter fun z : K ↦ 1 ≤ ‖z⁻¹‖).map Inv.inv =
      (p.roots.map Inv.inv).filter fun z : K ↦ 1 ≤ ‖z‖ :=
    (Multiset.filter_map (fun z : K ↦ 1 ≤ ‖z‖) Inv.inv p.roots).symm
  rw [hcongr, ← Multiset.card_map Inv.inv, hfm, IsSelfReciprocal.map_inv_roots hp]

/-- Total root-count partition for a self-reciprocal polynomial `p : K[X]` over a normed field `K`:
`p.roots.card = 2 * #(roots with ‖z‖ < 1) + #(roots with ‖z‖ = 1)`. -/
theorem IsSelfReciprocal.card_roots_eq_two_mul_card_lt_one_add_card_eq_one {K : Type*}
    [NormedField K] {p : K[X]} (hp : p.IsSelfReciprocal) :
    p.roots.card =
      2 * (p.roots.filter fun z : K ↦ ‖z‖ < 1).card +
        (p.roots.filter fun z : K ↦ ‖z‖ = 1).card := by
  have hpart := card_roots_partition_norm p
  rw [← IsSelfReciprocal.card_roots_lt_one_eq_one_lt hp] at hpart
  omega

/-- Degree partition for a split self-reciprocal polynomial `p : K[X]` over a normed field `K`:
`p.natDegree = 2 * #(roots with ‖z‖ < 1) + #(roots with ‖z‖ = 1)`. -/
theorem IsSelfReciprocal.natDegree_eq_two_mul_lt_one_add_eq_one_of_splits {K : Type*}
    [NormedField K] {p : K[X]} (hp : p.IsSelfReciprocal) (hs : p.Splits) :
    p.natDegree =
      2 * (p.roots.filter fun z : K ↦ ‖z‖ < 1).card +
        (p.roots.filter fun z : K ↦ ‖z‖ = 1).card := by
  rw [hs.natDegree_eq_card_roots]
  exact IsSelfReciprocal.card_roots_eq_two_mul_card_lt_one_add_card_eq_one hp

/-- Degree partition for a self-reciprocal polynomial `p : K[X]` over an algebraically closed
normed field `K` (in particular `K = ℂ`):
`p.natDegree = 2 * #(roots with ‖z‖ < 1) + #(roots with ‖z‖ = 1)`. -/
theorem IsSelfReciprocal.natDegree_eq_two_mul_card_lt_one_add_card_eq_one {K : Type*}
    [NormedField K] [IsAlgClosed K] {p : K[X]} (hp : p.IsSelfReciprocal) :
    p.natDegree =
      2 * (p.roots.filter fun z : K ↦ ‖z‖ < 1).card +
        (p.roots.filter fun z : K ↦ ‖z‖ = 1).card :=
  IsSelfReciprocal.natDegree_eq_two_mul_lt_one_add_eq_one_of_splits hp (IsAlgClosed.splits p)

/-- Over an algebraically closed normed field `K`, an even-degree self-reciprocal polynomial has an
even number of unit-circle roots (counted with multiplicity). -/
theorem IsSelfReciprocal.even_card_roots_norm_eq_one_of_even_natDegree {K : Type*} [NormedField K]
    [IsAlgClosed K] {p : K[X]} (hp : p.IsSelfReciprocal) (heven : Even p.natDegree) :
    Even (p.roots.filter fun z : K ↦ ‖z‖ = 1).card := by
  have hdeg := IsSelfReciprocal.natDegree_eq_two_mul_card_lt_one_add_card_eq_one hp
  rcases heven with ⟨k, hk⟩
  refine ⟨k - (p.roots.filter fun z : K ↦ ‖z‖ < 1).card, ?_⟩
  omega

/-- Over an algebraically closed normed field `K`, an odd-degree self-reciprocal polynomial has an
odd number of unit-circle roots (counted with multiplicity). -/
theorem IsSelfReciprocal.odd_card_roots_norm_eq_one_of_odd_natDegree {K : Type*} [NormedField K]
    [IsAlgClosed K] {p : K[X]} (hp : p.IsSelfReciprocal) (hodd : Odd p.natDegree) :
    Odd (p.roots.filter fun z : K ↦ ‖z‖ = 1).card := by
  have hdeg := IsSelfReciprocal.natDegree_eq_two_mul_card_lt_one_add_card_eq_one hp
  rcases hodd with ⟨k, hk⟩
  refine ⟨k - (p.roots.filter fun z : K ↦ ‖z‖ < 1).card, ?_⟩
  omega

end NormedFieldPartition

section ComplexDichotomy

/-- For a self-reciprocal complex polynomial `p : ℂ[X]`, filtering `p.roots` by membership in the
punctured open unit disk `Metric.ball (0 : ℂ) 1 \ {0}` agrees with filtering by `‖z‖ < 1`. -/
theorem IsSelfReciprocal.filter_mem_puncturedBall_roots {p : ℂ[X]} (hp : p.IsSelfReciprocal)
    [DecidablePred (· ∈ Metric.ball (0 : ℂ) 1 \ {0})] :
    p.roots.filter (· ∈ Metric.ball (0 : ℂ) 1 \ {0}) = p.roots.filter fun z : ℂ ↦ ‖z‖ < 1 := by
  refine Multiset.filter_congr fun z hz ↦ ?_
  have hz0 : z ≠ 0 := fun h0 ↦ IsSelfReciprocal.zero_notMem_roots hp (h0 ▸ hz)
  simp [Metric.mem_ball, dist_zero_right, hz0]

/-- For a self-reciprocal complex polynomial `p : ℂ[X]`, the root count in
`Metric.ball (0 : ℂ) 1 \ {0}` equals the root count in `{z : ℂ | ‖z‖ < 1}`. -/
theorem IsSelfReciprocal.card_roots_mem_puncturedBall_eq_lt_one {p : ℂ[X]}
    (hp : p.IsSelfReciprocal) [DecidablePred (· ∈ Metric.ball (0 : ℂ) 1 \ {0})] :
    (p.roots.filter (· ∈ Metric.ball (0 : ℂ) 1 \ {0})).card =
      (p.roots.filter fun z : ℂ ↦ ‖z‖ < 1).card :=
  congrArg Multiset.card (IsSelfReciprocal.filter_mem_puncturedBall_roots hp)

/-- For a self-reciprocal complex polynomial `p : ℂ[X]`, the root count in
`Metric.ball (0 : ℂ) 1 \ {0}` equals the root count in `{z : ℂ | 1 < ‖z‖}`. -/
theorem IsSelfReciprocal.card_roots_mem_puncturedBall_eq_one_lt {p : ℂ[X]}
    (hp : p.IsSelfReciprocal) [DecidablePred (· ∈ Metric.ball (0 : ℂ) 1 \ {0})] :
    (p.roots.filter (· ∈ Metric.ball (0 : ℂ) 1 \ {0})).card =
      (p.roots.filter fun z : ℂ ↦ 1 < ‖z‖).card := by
  rw [IsSelfReciprocal.card_roots_mem_puncturedBall_eq_lt_one hp,
    IsSelfReciprocal.card_roots_lt_one_eq_one_lt hp]

/-- A self-reciprocal complex polynomial `p : ℂ[X]` has a root in
`Metric.ball (0 : ℂ) 1 \ {0}` if and only if it has a root in `{w : ℂ | 1 < ‖w‖}`. -/
theorem IsSelfReciprocal.exists_isRoot_puncturedBall_iff_exists_isRoot_one_lt {p : ℂ[X]}
    (hp : p.IsSelfReciprocal) :
    (∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, p.IsRoot z) ↔ (∃ w : ℂ, 1 < ‖w‖ ∧ p.IsRoot w) := by
  constructor
  · rintro ⟨z, hz, hz_root⟩
    have hz_ball : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
    have hz0 : z ≠ 0 := by simpa using hz.2
    refine ⟨z⁻¹, ?_, (hp.isRoot_inv_iff hz0).mp hz_root⟩
    rw [norm_inv]
    exact one_lt_inv₀ (norm_pos_iff.mpr hz0) |>.mpr hz_ball
  · rintro ⟨w, hw, hw_root⟩
    have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
    refine ⟨w⁻¹, ?_, (hp.isRoot_inv_iff hw0).mp hw_root⟩
    refine ⟨?_, by simp [hw0]⟩
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_one_of_one_lt₀ hw

/-- For a nonzero self-reciprocal complex polynomial `p : ℂ[X]`, not all roots lie on the unit
circle if and only if `p` has a root in `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem IsSelfReciprocal.not_forall_roots_norm_eq_one_iff {p : ℂ[X]} (hp : p.IsSelfReciprocal)
    (hp0 : p ≠ 0) :
    (¬ ∀ z ∈ p.roots, ‖z‖ = 1) ↔ ∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, p.IsRoot z := by
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨z, hz_mem, hz_ne⟩ := hnot
    have hz0 : z ≠ 0 := fun h0 ↦ IsSelfReciprocal.zero_notMem_roots hp (h0 ▸ hz_mem)
    have hz_root : p.IsRoot z := (mem_roots hp0).mp hz_mem
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · exact ⟨z, ⟨Metric.mem_ball.mpr (by simpa [dist_zero_right] using hlt), by simpa using hz0⟩,
        hz_root⟩
    · exact absurd heq hz_ne
    · exact (IsSelfReciprocal.exists_isRoot_puncturedBall_iff_exists_isRoot_one_lt hp).mpr
        ⟨z, hgt, hz_root⟩
  · rintro ⟨z, hz, hz_root⟩ hall
    have hz_ball : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
    have hz_norm : ‖z‖ = 1 := hall z ((mem_roots hp0).mpr hz_root)
    linarith

/-- Over any normed field `K`, all roots of a self-reciprocal polynomial `p : K[X]` lie on the
unit circle `{z | ‖z‖ = 1}` if and only if `p` has zero roots in `{z | ‖z‖ < 1}`. -/
theorem IsSelfReciprocal.forall_roots_norm_eq_one_iff_card_lt_one_eq_zero {K : Type*}
    [NormedField K] {p : K[X]} (hp : p.IsSelfReciprocal) :
    (∀ z ∈ p.roots, ‖z‖ = 1) ↔ (p.roots.filter fun z : K ↦ ‖z‖ < 1).card = 0 := by
  constructor
  · intro hall
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz
    exact not_lt.mpr (hall z hz).ge
  · intro hcard
    have hcard_gt : (p.roots.filter fun z : K ↦ 1 < ‖z‖).card = 0 := by
      rwa [← IsSelfReciprocal.card_roots_lt_one_eq_one_lt hp]
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil] at hcard hcard_gt
    intro z hz
    exact le_antisymm (not_lt.mp (hcard_gt z hz)) (not_lt.mp (hcard z hz))

/-- **Root-location dichotomy for self-reciprocal complex polynomials**: for every nonzero
self-reciprocal polynomial `p : ℂ[X]`, either all complex roots of `p` lie on the unit circle
`‖z‖ = 1`, or `p` has a root in the punctured open unit disk `Metric.ball (0 : ℂ) 1 \ {0}`
(with positive filtered root multiplicity) and a root in the exterior `{w : ℂ | 1 < ‖w‖}`
(with positive filtered root multiplicity). -/
theorem IsSelfReciprocal.dichotomy {p : ℂ[X]} (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0) :
    (∀ z ∈ p.roots, ‖z‖ = 1) ∨
      ((∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, p.IsRoot z) ∧
        0 < (@Multiset.filter ℂ (· ∈ Metric.ball (0 : ℂ) 1 \ {0}) (Classical.decPred _)
          p.roots).card ∧
        (∃ w : ℂ, 1 < ‖w‖ ∧ p.IsRoot w) ∧
        0 < (p.roots.filter fun w : ℂ ↦ 1 < ‖w‖).card) := by
  by_cases hall : ∀ z ∈ p.roots, ‖z‖ = 1
  · exact Or.inl hall
  · refine Or.inr ?_
    obtain ⟨z, hz, hz_root⟩ := (IsSelfReciprocal.not_forall_roots_norm_eq_one_iff hp hp0).mp hall
    obtain ⟨w, hw, hw_root⟩ :=
      (IsSelfReciprocal.exists_isRoot_puncturedBall_iff_exists_isRoot_one_lt hp).mp
        ⟨z, hz, hz_root⟩
    let _ : DecidablePred (· ∈ Metric.ball (0 : ℂ) 1 \ {0}) := Classical.decPred _
    have hcard_ball : 0 < (p.roots.filter (· ∈ Metric.ball (0 : ℂ) 1 \ {0})).card := by
      rw [Multiset.card_pos_iff_exists_mem]
      exact ⟨z, Multiset.mem_filter.mpr ⟨(mem_roots hp0).mpr hz_root, hz⟩⟩
    have hcard_ext : 0 < (p.roots.filter fun w : ℂ ↦ 1 < ‖w‖).card := by
      rwa [← IsSelfReciprocal.card_roots_mem_puncturedBall_eq_one_lt hp]
    exact ⟨⟨z, hz, hz_root⟩, hcard_ball, ⟨w, hw, hw_root⟩, hcard_ext⟩

/-- Real-polynomial specialization of `PaperLib.Polynomial.IsSelfReciprocal.dichotomy`: for any
nonzero self-reciprocal polynomial `p : ℝ[X]`, either all complex roots of
`p.map (algebraMap ℝ ℂ)` lie on the unit circle, or `p.map (algebraMap ℝ ℂ)` has complex roots in
both `Metric.ball (0 : ℂ) 1 \ {0}` and `{w : ℂ | 1 < ‖w‖}` with positive filtered root counts. -/
theorem IsSelfReciprocal.dichotomy_real {p : ℝ[X]} (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0) :
    (∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z‖ = 1) ∨
      ((∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, (p.map (algebraMap ℝ ℂ)).IsRoot z) ∧
        0 < (@Multiset.filter ℂ (· ∈ Metric.ball (0 : ℂ) 1 \ {0}) (Classical.decPred _)
          (p.map (algebraMap ℝ ℂ)).roots).card ∧
        (∃ w : ℂ, 1 < ‖w‖ ∧ (p.map (algebraMap ℝ ℂ)).IsRoot w) ∧
        0 < ((p.map (algebraMap ℝ ℂ)).roots.filter fun w : ℂ ↦ 1 < ‖w‖).card) :=
  IsSelfReciprocal.dichotomy (IsSelfReciprocal.map_complex hp) (_root_.Polynomial.map_ne_zero hp0)

/-- Degree partition for a self-reciprocal real polynomial `p : ℝ[X]` via its complex roots:
`p.natDegree = 2 * #(roots of p_ℂ with ‖z‖ < 1) + #(roots of p_ℂ with ‖z‖ = 1)`. -/
theorem IsSelfReciprocal.natDegree_eq_two_mul_card_lt_one_add_card_eq_one_real {p : ℝ[X]}
    (hp : p.IsSelfReciprocal) :
    p.natDegree =
      2 * ((p.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card +
        ((p.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ ‖z‖ = 1).card := by
  have hdeg : (p.map (algebraMap ℝ ℂ)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
  rw [← hdeg]
  exact IsSelfReciprocal.natDegree_eq_two_mul_card_lt_one_add_card_eq_one
    (IsSelfReciprocal.map_complex hp)

end ComplexDichotomy

/-! ### Konvalina–Matache Unit-Circle Root Theorem -/

section KonvalinaMatache

private noncomputable def selfRecipCosSum (p : ℝ[X]) (m : ℕ) (θ : ℝ) : ℝ :=
  p.coeff m + ∑ j ∈ Finset.Icc 1 m, 2 * p.coeff (m - j) * Real.cos ((j : ℝ) * θ)

private lemma continuous_selfRecipCosSum (p : ℝ[X]) (m : ℕ) : Continuous (selfRecipCosSum p m) := by
  unfold selfRecipCosSum; fun_prop

private lemma selfRecipCosSum_neg (p : ℝ[X]) (m : ℕ) (θ : ℝ) :
    selfRecipCosSum (-p) m θ = -selfRecipCosSum p m θ := by
  simp only [selfRecipCosSum, coeff_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]; ring

private lemma selfRecipCosSum_eq_exp_mul_aeval {p : ℝ[X]} (hp : p.IsSelfReciprocal) {m : ℕ}
    (hm : p.natDegree = 2 * m) (θ : ℝ) :
    (selfRecipCosSum p m θ : ℂ) =
      Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) *
        aeval (Complex.exp ((θ : ℂ) * Complex.I)) p := by
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have haev : aeval w p = ∑ t ∈ Finset.range (2 * m + 1), (p.coeff t : ℂ) * w ^ t := by
    rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℝ ℂ) (by omega : p.natDegree < 2 * m + 1)]
    rfl
  have hsplit_sum : ∀ f : ℕ → ℂ,
      ∑ t ∈ Finset.range (2 * m + 1), f t =
        f m + ∑ j ∈ Finset.Icc 1 m, (f (m - j) + f (m + j)) := fun f ↦ by
    have hlow : ∑ t ∈ Finset.range m, f t = ∑ j ∈ Finset.Icc 1 m, f (m - j) :=
      Finset.sum_bij (fun t _ ↦ m - t)
        (fun t ht ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at ht; omega, Nat.sub_le m t⟩)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_range] at ht₁ ht₂; omega)
        (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun t ht ↦ congrArg f (by rw [Finset.mem_range] at ht; omega))
    have hhigh : ∑ i ∈ Finset.range m, f (m + 1 + i) = ∑ j ∈ Finset.Icc 1 m, f (m + j) :=
      Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun i _ ↦ congrArg f (by omega))
    rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ,
      hlow, hhigh, Finset.sum_add_distrib]
    ring
  have hexp_pow : ∀ k : ℕ, w ^ k = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := fun k ↦ by
    dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hcos_pair : ∀ j : ℕ,
      Complex.exp (-((j : ℝ) * θ : ℂ) * Complex.I) + Complex.exp (((j : ℝ) * θ : ℂ) * Complex.I) =
        2 * (Real.cos ((j : ℝ) * θ) : ℂ) := fun j ↦ by
    rw [show -((j : ℝ) * θ : ℂ) * Complex.I = ((-(j * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show ((j : ℝ) * θ : ℂ) * Complex.I = (((j * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [haev, hsplit_sum, mul_add, Finset.mul_sum,
    show Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) * ((p.coeff m : ℂ) * w ^ m) =
      (p.coeff m : ℂ) by rw [hexp_pow, mul_left_comm, ← Complex.exp_add, show -(m : ℂ) * θ *
        Complex.I + m * θ * Complex.I = 0 by ring, Complex.exp_zero, mul_one]]
  simp only [selfRecipCosSum, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
  rw [show p.coeff (m + j) = p.coeff (m - j) by
      rw [hp.coeff_natDegree_sub (by omega), show p.natDegree - (m + j) = m - j by omega],
    mul_add, mul_left_comm _ (p.coeff (m - j) : ℂ), mul_left_comm _ (p.coeff (m - j) : ℂ),
    show Complex.exp (-(m : ℂ) * θ * Complex.I) * w ^ (m - j) =
      Complex.exp (-((j : ℝ) * θ : ℂ) * Complex.I) by
      rw [hexp_pow, ← Complex.exp_add, Nat.cast_sub hj_le]; congr 1; push_cast; ring,
    show Complex.exp (-(m : ℂ) * θ * Complex.I) * w ^ (m + j) =
      Complex.exp (((j : ℝ) * θ : ℂ) * Complex.I) by
      rw [hexp_pow, ← Complex.exp_add]; congr 1; push_cast; ring,
    ← mul_add, hcos_pair]
  ring

private lemma sum_cos_rootsOfUnity_eq_zero {N : ℕ} (hN : 0 < N) {d : ℤ} (hd : ¬ (N : ℤ) ∣ d) :
    ∑ r ∈ Finset.range N, Real.cos ((d : ℝ) * (2 * Real.pi * (r : ℝ) / (N : ℝ))) = 0 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let ζ : ℂ := Complex.exp ((((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hζ_pow : ζ ^ N = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, show (N : ℂ) * ((((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) *
      Complex.I) = (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hNC],
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have him : (d : ℝ) * (2 * Real.pi / (N : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im] using congrArg Complex.im hk
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact hd ⟨k, by exact_mod_cast (by field_simp [hNR, h2pi] at him; linarith : (d : ℝ) = N * k)⟩
  have hre : (∑ r ∈ Finset.range N, ζ ^ r).re =
      ∑ r ∈ Finset.range N, Real.cos ((d : ℝ) * (2 * Real.pi * (r : ℝ) / (N : ℝ))) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show ζ ^ r = Complex.exp ((((d : ℝ) * (2 * Real.pi * (r : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
      Complex.I) by dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [← hre, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, Complex.zero_re]

private lemma not_dvd_of_abs_lt {N : ℕ} {d : ℤ} (hd0 : d ≠ 0) (hd_lt : d.natAbs < N) :
    ¬ (N : ℤ) ∣ d := by
  rintro ⟨k, rfl⟩
  have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr fun h0 ↦ hd0 (by simp [h0])
  have hmul : N * 1 ≤ N * k.natAbs := Nat.mul_le_mul_left N h1
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hd_lt; omega

private lemma konvalina_matache_contradiction {p : ℝ[X]} {m k : ℕ}
    (hm_pos : 0 < m) (hk : k < m) (hdom : |p.coeff m| ≤ |p.coeff k|)
    (hpos_g : ∀ θ : ℝ, 0 < selfRecipCosSum p m θ) :
    False := by
  set N : ℕ := 2 * m + 1
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let θ : ℕ → ℝ := fun r ↦ 2 * Real.pi * (r : ℝ) / (N : ℝ)
  have hsum_cos_zero : ∀ d : ℤ, d ≠ 0 → d.natAbs < N →
      ∑ r ∈ Finset.range N, Real.cos ((d : ℝ) * θ r) = 0 := fun d hd0 hd_lt ↦
    sum_cos_rootsOfUnity_eq_zero hN_pos (not_dvd_of_abs_lt hd0 hd_lt)
  have hsum_cos_nat : ∀ l : ℕ, 0 < l → l < N →
      ∑ r ∈ Finset.range N, Real.cos ((l : ℝ) * θ r) = 0 := fun l hl0 hlN ↦ by
    simpa using hsum_cos_zero (l : ℤ) (by omega) (by simp only [Int.natAbs_natCast]; omega)
  have hsum_g : ∑ r ∈ Finset.range N, selfRecipCosSum p m (θ r) = (N : ℝ) * p.coeff m := by
    simp_rw [selfRecipCosSum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_eq_zero (fun l hl ↦ by
      rw [Finset.mem_Icc] at hl; rw [← Finset.mul_sum, hsum_cos_nat l hl.1 (by omega), mul_zero]),
      add_zero]
  have hcm_pos : 0 < p.coeff m := pos_of_mul_pos_right
    (hsum_g ▸ Finset.sum_pos (fun r _ ↦ hpos_g (θ r)) ⟨0, Finset.mem_range.mpr hN_pos⟩)
    hNR_pos.le
  set j : ℕ := m - k
  have hj_mem : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmj : m - j = k := by omega
  have hsum_gj : ∑ r ∈ Finset.range N, selfRecipCosSum p m (θ r) * Real.cos ((j : ℝ) * θ r) =
      (N : ℝ) * p.coeff k := by
    have hsplit_r : ∀ r : ℕ, selfRecipCosSum p m (θ r) * Real.cos ((j : ℝ) * θ r) =
        p.coeff m * Real.cos ((j : ℝ) * θ r) + ∑ l ∈ Finset.Icc 1 m, p.coeff (m - l) *
          (Real.cos (((l : ℤ) + (j : ℤ) : ℤ) * θ r) +
            Real.cos (((l : ℤ) - (j : ℤ) : ℤ) * θ r)) := fun r ↦ by
      rw [selfRecipCosSum, add_mul, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hid : 2 * Real.cos ((l : ℝ) * θ r) * Real.cos ((j : ℝ) * θ r) =
          Real.cos (((l : ℤ) + (j : ℤ) : ℤ) * θ r) +
            Real.cos (((l : ℤ) - (j : ℤ) : ℤ) * θ r) := by
        push_cast; rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
      rw [← hid]; ring
    simp_rw [hsplit_r, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_cos_nat j (by omega) (by omega), mul_zero, zero_add, Finset.sum_comm]
    have hpair : ∀ l ∈ Finset.Icc 1 m, (∑ r ∈ Finset.range N, p.coeff (m - l) *
          (Real.cos ((((l : ℤ) + (j : ℤ) : ℤ) : ℝ) * θ r) +
            Real.cos ((((l : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ r))) =
        if l = j then (N : ℝ) * p.coeff k else 0 := fun l hl ↦ by
      rw [Finset.mem_Icc] at hl; rw [← Finset.mul_sum, Finset.sum_add_distrib,
        hsum_cos_zero ((l : ℤ) + j) (by omega) (by omega), zero_add]
      split_ifs with hlj
      · subst hlj; simp [sub_self, hmj, mul_comm]
      · rw [hsum_cos_zero ((l : ℤ) - j) (by omega) (by omega), mul_zero]
    rw [Finset.sum_congr rfl hpair, Finset.sum_ite_eq' (Finset.Icc 1 m) j, ite_eq_left hj_mem]
  have hstrict : (N : ℝ) * |p.coeff k| < (N : ℝ) * |p.coeff m| := by
    have hcos_lt_one : |Real.cos ((j : ℝ) * θ 1)| < 1 := by
      have hpos_ang : 0 < (j : ℝ) * θ 1 := by
        dsimp only [θ]; have : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega); positivity [Real.pi_pos]
      have hlt_pi : (j : ℝ) * θ 1 < Real.pi := by
        dsimp only [θ]
        have h2j : (2 : ℝ) * (j : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 * j < N)
        rw [Nat.cast_one, mul_one, mul_div_assoc', div_lt_iff₀ hNR_pos]; nlinarith [Real.pi_pos]
      have hlt1 : Real.cos ((j : ℝ) * θ 1) < 1 := by simpa [Real.cos_zero] using
        (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos_ang.le, hlt_pi.le⟩ hpos_ang)
      have hgt1 : -1 < Real.cos ((j : ℝ) * θ 1) := by simpa [Real.cos_pi] using
        (Real.strictAntiOn_cos ⟨hpos_ang.le, hlt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi)
      exact abs_lt.mpr ⟨hgt1, hlt1⟩
    calc (N : ℝ) * |p.coeff k|
        = |∑ r ∈ Finset.range N, selfRecipCosSum p m (θ r) * Real.cos ((j : ℝ) * θ r)| := by
          rw [hsum_gj, abs_mul, abs_of_pos hNR_pos]
      _ ≤ ∑ r ∈ Finset.range N, |selfRecipCosSum p m (θ r) * Real.cos ((j : ℝ) * θ r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ r ∈ Finset.range N, selfRecipCosSum p m (θ r) :=
          Finset.sum_lt_sum (fun r _ ↦ by
            rw [abs_mul, abs_of_pos (hpos_g (θ r))]
            exact mul_le_of_le_one_right (hpos_g (θ r)).le (Real.abs_cos_le_one _))
            ⟨1, Finset.mem_range.mpr (by omega), by
              rw [abs_mul, abs_of_pos (hpos_g (θ 1))]
              exact mul_lt_of_lt_one_right (hpos_g (θ 1)) hcos_lt_one⟩
      _ = (N : ℝ) * |p.coeff m| := by rw [hsum_g, abs_of_pos hcm_pos]
  nlinarith

/-- **Konvalina–Matache unit-circle root theorem**: if `p : ℝ[X]` is self-reciprocal of positive
even degree `n = 2 * m` and there exists `k < n / 2` with `|p.coeff (n / 2)| ≤ |p.coeff k|`, then
`p` has a complex root `z` with `‖z‖ = 1`. -/
theorem IsSelfReciprocal.exists_norm_eq_one_aeval_eq_zero {p : ℝ[X]} (hp : p.IsSelfReciprocal)
    (heven : Even p.natDegree) (hpos : 0 < p.natDegree)
    (hdom : ∃ k < p.natDegree / 2, |p.coeff (p.natDegree / 2)| ≤ |p.coeff k|) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z p = 0 := by
  obtain ⟨m, hm2⟩ := heven
  have hm : p.natDegree = 2 * m := by omega
  have hm_pos : 0 < m := by omega
  obtain ⟨k, hk, hdom'⟩ := hdom
  rw [hm, Nat.mul_div_right m two_pos] at hk hdom'
  by_cases hzero : ∃ θ : ℝ, selfRecipCosSum p m θ = 0
  · obtain ⟨θ, hθ⟩ := hzero
    refine ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, ?_⟩
    have heq := selfRecipCosSum_eq_exp_mul_aeval hp hm θ
    rw [hθ, Complex.ofReal_zero, eq_comm, mul_eq_zero] at heq
    exact heq.resolve_left (Complex.exp_ne_zero _)
  · push Not at hzero
    have hcont : ContinuousOn (selfRecipCosSum p m) Set.univ :=
      (continuous_selfRecipCosSum p m).continuousOn
    have hno_cross : ∀ a b : ℝ,
        ¬ (selfRecipCosSum p m a ≤ 0 ∧ 0 ≤ selfRecipCosSum p m b) := fun a b ⟨ha, hb⟩ ↦ by
      obtain ⟨θ, _, hθ⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ a)
        (Set.mem_univ b) hcont ⟨ha, hb⟩
      exact hzero θ hθ
    rcases lt_or_gt_of_ne (hzero 0) with hneg0 | hpos0
    · have hpos_neg : ∀ θ : ℝ, 0 < selfRecipCosSum (-p) m θ := fun θ ↦ by
        rw [selfRecipCosSum_neg]; by_contra! hle; exact hno_cross 0 θ ⟨hneg0.le, by linarith⟩
      exact False.elim (konvalina_matache_contradiction hm_pos hk
        (by simpa [coeff_neg, abs_neg] using hdom') hpos_neg)
    · have hpos_all : ∀ θ : ℝ, 0 < selfRecipCosSum p m θ := fun θ ↦ by
        by_contra! hle; exact hno_cross θ 0 ⟨hle, hpos0.le⟩
      exact False.elim (konvalina_matache_contradiction hm_pos hk hdom' hpos_all)

/-- Rational specialization of
`PaperLib.Polynomial.IsSelfReciprocal.exists_norm_eq_one_aeval_eq_zero`: any self-reciprocal
`p : ℚ[X]` of positive even degree `n` with `|p.coeff (n / 2)| ≤ |p.coeff k|` for some
`k < n / 2` has a complex root on the unit circle. -/
theorem IsSelfReciprocal.exists_norm_eq_one_aeval_eq_zero_rat {p : ℚ[X]}
    (hp : p.IsSelfReciprocal) (heven : Even p.natDegree) (hpos : 0 < p.natDegree)
    (hdom : ∃ k < p.natDegree / 2, |p.coeff (p.natDegree / 2)| ≤ |p.coeff k|) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z p = 0 := by
  let f : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hdeg : (p.map f).natDegree = p.natDegree := natDegree_map_eq_of_injective f.injective p
  have hdom_r : ∃ k < (p.map f).natDegree / 2,
      |(p.map f).coeff ((p.map f).natDegree / 2)| ≤ |(p.map f).coeff k| := by
    obtain ⟨k, hk, hle⟩ := hdom
    refine ⟨k, hdeg ▸ hk, ?_⟩
    rw [hdeg, coeff_map, coeff_map]
    simpa [f, Rat.cast_abs] using show ((|p.coeff (p.natDegree / 2)| : ℚ) : ℝ) ≤ |p.coeff k| from
      Rat.cast_le.mpr hle
  obtain ⟨z, hz1, hz_root⟩ :=
    IsSelfReciprocal.exists_norm_eq_one_aeval_eq_zero
      ((isSelfReciprocal_map_iff f.injective).mpr hp) (hdeg ▸ heven) (hdeg ▸ hpos) hdom_r
  exact ⟨z, hz1, by rwa [aeval_map_algebraMap] at hz_root⟩

/-- Odd-degree companion: over any commutative ring `R` with `[Algebra R ℂ]`, every odd-degree
self-reciprocal polynomial `p : R[X]` vanishes at `z = -1` on the unit circle. -/
theorem IsSelfReciprocal.exists_norm_eq_one_aeval_eq_zero_of_odd {R : Type*} [CommRing R]
    [Algebra R ℂ] {p : R[X]} (hp : p.IsSelfReciprocal) (hodd : Odd p.natDegree) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z p = 0 := by
  refine ⟨(-1 : ℂ), by simp, ?_⟩
  rw [← map_one (algebraMap R ℂ), ← map_neg, aeval_algebraMap_apply, coe_aeval_eq_eval,
    hp.eval_neg_one_eq_zero_of_odd hodd, map_zero]

/- Non-vacuity witness for the Konvalina–Matache unit-circle root theorem:
`1 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4 : ℝ[X]` satisfies all hypotheses and has a root on
`‖z‖ = 1`. -/
example :
    ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z (1 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4 : ℝ[X]) = 0 := by
  let p : ℝ[X] := C 1 + C 2 * X + X ^ 2 + C 2 * X ^ 3 + X ^ 4
  have hp_eq : p = 1 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 4 := by simp only [p, C_1, C_ofNat]
  have hdeg : p.natDegree = 4 := by dsimp only [p]; compute_degree!
  have hsr : p.IsSelfReciprocal := by
    rw [isSelfReciprocal_iff_coeff, hdeg]
    intro k hk; interval_cases k <;> simp [p, coeff_one]
  have hdom : ∃ k < p.natDegree / 2, |p.coeff (p.natDegree / 2)| ≤ |p.coeff k| := by
    refine ⟨1, by rw [hdeg]; norm_num, ?_⟩
    rw [hdeg, show p.coeff 2 = 1 by simp [p, coeff_one], show p.coeff 1 = 2 by simp [p, coeff_one]]
    norm_num
  rw [← hp_eq]
  exact IsSelfReciprocal.exists_norm_eq_one_aeval_eq_zero hsr (hdeg ▸ ⟨2, rfl⟩)
    (by rw [hdeg]; norm_num) hdom

/-- Sharpness witness for `0 < p.natDegree`: `1 : ℝ[X]` is self-reciprocal of even degree `0`
yet has no root on the unit circle. -/
theorem not_exists_norm_eq_one_aeval_eq_zero_one :
    (1 : ℝ[X]).IsSelfReciprocal ∧ Even (1 : ℝ[X]).natDegree ∧
      ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z (1 : ℝ[X]) = 0 :=
  ⟨isSelfReciprocal_one, by simp, fun ⟨_, _, h⟩ ↦ by simp at h⟩

/-- Sharpness witness for the dominance condition: `1 + 3 * X + X ^ 2 : ℝ[X]` is self-reciprocal
of degree `2`, fails `∃ k < 1, |p.coeff 1| ≤ |p.coeff k|`, and has no root on the unit circle. -/
theorem not_exists_norm_eq_one_aeval_eq_zero_one_add_three_X_add_X_sq :
    let p : ℝ[X] := 1 + 3 * X + X ^ 2
    p.IsSelfReciprocal ∧ Even p.natDegree ∧ 0 < p.natDegree ∧
      ¬ (∃ k < p.natDegree / 2, |p.coeff (p.natDegree / 2)| ≤ |p.coeff k|) ∧
      ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z p = 0 := by
  dsimp only
  let p : ℝ[X] := C 1 + C 3 * X + X ^ 2
  have hp_eq : p = 1 + 3 * X + X ^ 2 := by simp only [p, C_1, C_ofNat]
  rw [← hp_eq]
  have hdeg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
  have hsr : p.IsSelfReciprocal := by
    rw [isSelfReciprocal_iff_coeff, hdeg]
    intro k hk; interval_cases k <;> simp [p, coeff_one]
  refine ⟨hsr, hdeg ▸ ⟨1, rfl⟩, by rw [hdeg]; norm_num, ?_, ?_⟩
  · rintro ⟨k, hk, hle⟩
    obtain rfl : k = 0 := by rw [hdeg] at hk; omega
    rw [hdeg, show p.coeff 1 = 3 by simp [p, coeff_one],
      show p.coeff 0 = 1 by simp [p]] at hle
    norm_num at hle
  · rintro ⟨z, hz1, hz_root⟩
    have h3z : 3 * z = -(1 + z ^ 2) := by
      have heq : (1 : ℂ) + 3 * z + z ^ 2 = 0 := by simpa [p] using hz_root
      linear_combination heq
    have hnorm := congrArg norm h3z
    rw [norm_mul, norm_neg, Complex.norm_ofNat, hz1, mul_one] at hnorm
    have htri : ‖(1 : ℂ) + z ^ 2‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one, norm_pow, hz1, one_pow]; norm_num)
    linarith

end KonvalinaMatache

/-! ### Palindromic Annulus Inversion -/

section PalindromicAnnulus

/-- Over any field `K`, for any nonzero polynomial `p : K[X]`, `p.reverse.IsRoot z` if and only if
`z ≠ 0 ∧ p.IsRoot z⁻¹`. -/
theorem isRoot_reverse_iff {K : Type*} [Field K] {p : K[X]} (hp0 : p ≠ 0) (z : K) :
    p.reverse.IsRoot z ↔ z ≠ 0 ∧ p.IsRoot z⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨fun h ↦ absurd h (eval_zero_reverse_ne_zero hp0), fun h ↦ absurd rfl h.1⟩
  · rw [IsRoot.def, IsRoot.def, eval_reverse_of_ne_zero p hz, mul_eq_zero,
      or_iff_right (pow_ne_zero p.natDegree hz)]
    exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩

/-- Over any field `K`, for any polynomial `p : K[X]` with nonzero constant coefficient
`p.coeff 0 ≠ 0`, `p.IsRoot z` if and only if `z ≠ 0 ∧ p.reverse.IsRoot z⁻¹`. -/
theorem isRoot_iff_isRoot_reverse_inv {K : Type*} [Field K] {p : K[X]} (hc0 : p.coeff 0 ≠ 0)
    (z : K) :
    p.IsRoot z ↔ z ≠ 0 ∧ p.reverse.IsRoot z⁻¹ := by
  have hp0 : p ≠ 0 := fun h ↦ hc0 (by simp [h])
  rcases eq_or_ne z 0 with rfl | hz
  · refine ⟨fun h ↦ absurd ?_ hc0, fun h ↦ absurd rfl h.1⟩
    rwa [IsRoot.def, ← coeff_zero_eq_eval_zero] at h
  · rw [isRoot_reverse_iff hp0 z⁻¹, inv_inv, and_iff_right (inv_ne_zero hz)]
    exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩

/-- Real-to-complex specialization of `PaperLib.Polynomial.isRoot_reverse_iff`: for nonzero
`p : ℝ[X]`,
`(p.reverse.map (algebraMap ℝ ℂ)).IsRoot z ↔ z ≠ 0 ∧ (p.map (algebraMap ℝ ℂ)).IsRoot z⁻¹`. -/
theorem isRoot_map_reverse_complex_iff {p : ℝ[X]} (hp0 : p ≠ 0) (z : ℂ) :
    (p.reverse.map (algebraMap ℝ ℂ)).IsRoot z ↔ z ≠ 0 ∧ (p.map (algebraMap ℝ ℂ)).IsRoot z⁻¹ := by
  have hinj := (algebraMap ℝ ℂ).injective
  rw [← reverse_map_of_injective hinj p]
  exact isRoot_reverse_iff (mt (_root_.Polynomial.map_eq_zero_iff hinj).mp hp0) z

private lemma norm_pair_not_mem_of_not_isRoot_set {p : ℂ[X]} {s : Set ℂ} (h0 : (0 : ℂ) ∈ s)
    (hp_s : ∀ w ∈ s, ¬ p.IsRoot w) (hrev_s : ∀ w ∈ s, ¬ p.reverse.IsRoot w) {z : ℂ}
    (hz : p.IsRoot z) : z ≠ 0 ∧ z ∉ s ∧ z⁻¹ ∉ s :=
  ⟨fun h ↦ hp_s 0 h0 (h ▸ hz), fun hm ↦ hp_s z hm hz, fun hm ↦ hrev_s z⁻¹ hm
    ((isRoot_reverse_iff (fun h ↦ hp_s 0 h0 (by simp [h])) z⁻¹).mpr
      ⟨inv_ne_zero (fun h ↦ hp_s 0 h0 (h ▸ hz)), by simpa using hz⟩)⟩

private lemma not_isRoot_map_of_not_aeval {q : ℝ[X]} {s : Set ℂ}
    (h : ∀ w ∈ s, aeval w q ≠ 0) : ∀ w ∈ s, ¬ (q.map (algebraMap ℝ ℂ)).IsRoot w :=
  fun w hw hr ↦ h w hw (by rwa [IsRoot.def, eval_map_algebraMap] at hr)

private lemma not_isRoot_map_reverse_of_not_aeval {q : ℝ[X]} {s : Set ℂ}
    (h : ∀ w ∈ s, aeval w q.reverse ≠ 0) :
    ∀ w ∈ s, ¬ ((q.map (algebraMap ℝ ℂ)).reverse.IsRoot w) := by
  rw [reverse_map_of_injective (algebraMap ℝ ℂ).injective q]; exact not_isRoot_map_of_not_aeval h

/-- If `0 < r` and neither `p : ℂ[X]` nor `p.reverse` has a root in `Metric.ball 0 r`, then every
complex root `z` of `p` lies in the closed annulus `r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹`. -/
theorem norm_mem_annulus_of_not_isRoot_ball {p : ℂ[X]} {r : ℝ} (hr : 0 < r)
    (hp_ball : ∀ w ∈ Metric.ball (0 : ℂ) r, ¬ p.IsRoot w)
    (hrev_ball : ∀ w ∈ Metric.ball (0 : ℂ) r, ¬ p.reverse.IsRoot w)
    {z : ℂ} (hz : p.IsRoot z) : r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹ := by
  obtain ⟨hz0, hz_not, hinv_not⟩ :=
    norm_pair_not_mem_of_not_isRoot_set (Metric.mem_ball_self hr) hp_ball hrev_ball hz
  have hlow : r ≤ ‖z‖ := by
    by_contra! h; exact hz_not (by simpa [Metric.mem_ball, dist_zero_right] using h)
  have hinv_low : r ≤ ‖z⁻¹‖ := by
    by_contra! h; exact hinv_not (by simpa [Metric.mem_ball, dist_zero_right] using h)
  exact ⟨hlow, (le_inv_comm₀ hr (norm_pos_iff.mpr hz0)).mp (norm_inv z ▸ hinv_low)⟩

/-- If `0 < r` and neither `p : ℂ[X]` nor `p.reverse` has a root in `Metric.closedBall 0 r`, then
every complex root `z` of `p` lies in the open annulus `r < ‖z‖ ∧ ‖z‖ < r⁻¹`. -/
theorem norm_mem_openAnnulus_of_not_isRoot_closedBall {p : ℂ[X]} {r : ℝ} (hr : 0 < r)
    (hp_ball : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ¬ p.IsRoot w)
    (hrev_ball : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ¬ p.reverse.IsRoot w)
    {z : ℂ} (hz : p.IsRoot z) : r < ‖z‖ ∧ ‖z‖ < r⁻¹ := by
  obtain ⟨hz0, hz_not, hinv_not⟩ :=
    norm_pair_not_mem_of_not_isRoot_set (Metric.mem_closedBall_self hr.le) hp_ball hrev_ball hz
  have hlow : r < ‖z‖ := by
    by_contra! h; exact hz_not (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
  have hinv_low : r < ‖z⁻¹‖ := by
    by_contra! h; exact hinv_not (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
  exact ⟨hlow, (lt_inv_comm₀ hr (norm_pos_iff.mpr hz0)).mp (norm_inv z ▸ hinv_low)⟩

/-- Self-reciprocal closed-annulus inversion: if `p : ℂ[X]` is self-reciprocal and has no root in
`Metric.ball 0 r` (`0 < r`), then every root `z` of `p` satisfies `r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹`. -/
theorem IsSelfReciprocal.norm_mem_annulus_of_not_isRoot_ball {p : ℂ[X]} (hp : p.IsSelfReciprocal)
    {r : ℝ} (hr : 0 < r) (hp_ball : ∀ w ∈ Metric.ball (0 : ℂ) r, ¬ p.IsRoot w)
    {z : ℂ} (hz : p.IsRoot z) : r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹ :=
  _root_.PaperLib.Polynomial.norm_mem_annulus_of_not_isRoot_ball hr hp_ball
    (fun w hw ↦ by rw [hp.reverse_eq]; exact hp_ball w hw) hz

/-- Self-reciprocal open-annulus inversion: if `p : ℂ[X]` is self-reciprocal and has no root in
`Metric.closedBall 0 r` (`0 < r`), then every root `z` of `p` satisfies `r < ‖z‖ ∧ ‖z‖ < r⁻¹`. -/
theorem IsSelfReciprocal.norm_mem_openAnnulus_of_not_isRoot_closedBall {p : ℂ[X]}
    (hp : p.IsSelfReciprocal) {r : ℝ} (hr : 0 < r)
    (hp_ball : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ¬ p.IsRoot w)
    {z : ℂ} (hz : p.IsRoot z) : r < ‖z‖ ∧ ‖z‖ < r⁻¹ :=
  _root_.PaperLib.Polynomial.norm_mem_openAnnulus_of_not_isRoot_closedBall hr hp_ball
    (fun w hw ↦ by rw [hp.reverse_eq]; exact hp_ball w hw) hz

/-- Real-to-complex closed-annulus inversion: if `0 < r` and neither `p : ℝ[X]` nor `p.reverse`
vanishes on `Metric.ball (0 : ℂ) r`, then every root `z : ℂ` of `p` satisfies
`r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹`. -/
theorem norm_mem_annulus_of_not_aeval_zero_ball {p : ℝ[X]} {r : ℝ} (hr : 0 < r)
    (hp_ball : ∀ w ∈ Metric.ball (0 : ℂ) r, aeval w p ≠ 0)
    (hrev_ball : ∀ w ∈ Metric.ball (0 : ℂ) r, aeval w p.reverse ≠ 0)
    {z : ℂ} (hz : aeval z p = 0) : r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹ :=
  norm_mem_annulus_of_not_isRoot_ball hr (not_isRoot_map_of_not_aeval hp_ball)
    (not_isRoot_map_reverse_of_not_aeval hrev_ball) (by rwa [IsRoot.def, eval_map_algebraMap])

/-- Real-to-complex open-annulus inversion: if `0 < r` and neither `p : ℝ[X]` nor `p.reverse`
vanishes on `Metric.closedBall (0 : ℂ) r`, then every root `z : ℂ` of `p` satisfies
`r < ‖z‖ ∧ ‖z‖ < r⁻¹`. -/
theorem norm_mem_openAnnulus_of_not_aeval_zero_closedBall {p : ℝ[X]} {r : ℝ} (hr : 0 < r)
    (hp_ball : ∀ w ∈ Metric.closedBall (0 : ℂ) r, aeval w p ≠ 0)
    (hrev_ball : ∀ w ∈ Metric.closedBall (0 : ℂ) r, aeval w p.reverse ≠ 0)
    {z : ℂ} (hz : aeval z p = 0) : r < ‖z‖ ∧ ‖z‖ < r⁻¹ :=
  norm_mem_openAnnulus_of_not_isRoot_closedBall hr (not_isRoot_map_of_not_aeval hp_ball)
    (not_isRoot_map_reverse_of_not_aeval hrev_ball) (by rwa [IsRoot.def, eval_map_algebraMap])

/-- Self-reciprocal real-to-complex closed-annulus inversion: if `p : ℝ[X]` is self-reciprocal and
has no complex root in `Metric.ball (0 : ℂ) r` (`0 < r`), then every root `z : ℂ` of `p` satisfies
`r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹`. -/
theorem IsSelfReciprocal.norm_mem_annulus_of_not_aeval_zero_ball {p : ℝ[X]}
    (hp : p.IsSelfReciprocal) {r : ℝ} (hr : 0 < r)
    (hp_ball : ∀ w ∈ Metric.ball (0 : ℂ) r, aeval w p ≠ 0)
    {z : ℂ} (hz : aeval z p = 0) : r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹ :=
  _root_.PaperLib.Polynomial.norm_mem_annulus_of_not_aeval_zero_ball hr hp_ball
    (fun w hw ↦ by rw [hp.reverse_eq]; exact hp_ball w hw) hz

/-- Self-reciprocal real-to-complex open-annulus inversion: if `p : ℝ[X]` is self-reciprocal and
has no complex root in `Metric.closedBall (0 : ℂ) r` (`0 < r`), then every root `z : ℂ` of `p`
satisfies `r < ‖z‖ ∧ ‖z‖ < r⁻¹`. -/
theorem IsSelfReciprocal.norm_mem_openAnnulus_of_not_aeval_zero_closedBall {p : ℝ[X]}
    (hp : p.IsSelfReciprocal) {r : ℝ} (hr : 0 < r)
    (hp_ball : ∀ w ∈ Metric.closedBall (0 : ℂ) r, aeval w p ≠ 0)
    {z : ℂ} (hz : aeval z p = 0) : r < ‖z‖ ∧ ‖z‖ < r⁻¹ :=
  _root_.PaperLib.Polynomial.norm_mem_openAnnulus_of_not_aeval_zero_closedBall hr hp_ball
    (fun w hw ↦ by rw [hp.reverse_eq]; exact hp_ball w hw) hz

/- Non-vacuity witness for palindromic annulus inversion: every complex root of
`2 * X ^ 2 - 5 * X + 2 : ℝ[X]` lies in `{z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}`. -/
example {z : ℂ} (hz : aeval z (2 * X ^ 2 - 5 * X + 2 : ℝ[X]) = 0) :
    (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  let p : ℝ[X] := C 2 * X ^ 2 - C 5 * X + C 2
  have hp_eq : p = 2 * X ^ 2 - 5 * X + 2 := by simp only [p, C_ofNat]
  rw [← hp_eq] at hz
  have hfac : p = (C 2 * X - 1) * (X - C 2) := by simp only [p, C_ofNat]; ring
  have hsr : p.IsSelfReciprocal := by
    have hdeg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
    rw [isSelfReciprocal_iff_coeff, hdeg]
    intro k hk; interval_cases k <;> simp [p]
  have hball : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ), aeval w p ≠ 0 := fun w hw hev ↦ by
    have hw_lt : ‖w‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rcases mul_eq_zero.mp (by simpa [hfac] using hev : (2 * w - 1) * (w - 2) = 0) with h1 | h2
    · have : ‖w‖ = 1 / 2 := by rw [show w = 1 / 2 by linear_combination (1 / 2 : ℂ) * h1]; norm_num
      linarith
    · have : ‖w‖ = 2 := by rw [show w = 2 by linear_combination h2]; norm_num
      linarith
  simpa only [one_div, inv_inv] using
    IsSelfReciprocal.norm_mem_annulus_of_not_aeval_zero_ball hsr (by norm_num) hball hz

/-- Sharpness witness for annulus inversion: `p = X * (X - 2) : ℂ[X]` has `p.reverse = 1 - 2 * X`
root-free on `Metric.ball 0 (1 / 2)`, yet `p` has a root `0` outside the annulus `{1 / 2 ≤ ‖z‖}`. -/
theorem not_all_roots_annulus_X_mul_X_sub_two :
    (∀ w ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ), ¬ (X * (X - 2) : ℂ[X]).reverse.IsRoot w) ∧
      ∃ z : ℂ, (X * (X - 2) : ℂ[X]).IsRoot z ∧ ¬ ((1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2) := by
  have hrev : (X * (X - 2) : ℂ[X]).reverse = 1 - 2 * X := by
    rw [reverse_X_mul, show (X - 2 : ℂ[X]) = X ^ 1 - C 2 by simp [C_ofNat],
      reverse_X_pow_sub_C 1 2, pow_one, C_ofNat]
  refine ⟨fun w hw hroot ↦ ?_, ⟨0, by simp, by norm_num⟩⟩
  rw [hrev, IsRoot.def, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X] at hroot
  have hlt : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  rw [show w = 1 / 2 by linear_combination -(1 / 2 : ℂ) * hroot] at hlt; norm_num at hlt

end PalindromicAnnulus

section Witnesses

/-- Positive witness: `X ^ 2 + 1 : ℂ[X]` is self-reciprocal. -/
theorem isSelfReciprocal_X_sq_add_one_complex : (X ^ 2 + 1 : ℂ[X]).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff_coeff]
  have hdeg : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
  rw [hdeg]
  intro k hk
  interval_cases k <;> simp [coeff_X_pow, coeff_one]

/-- Positive witness: every complex root of `X ^ 2 + 1 : ℂ[X]` lies on the unit circle `‖z‖ = 1`. -/
theorem forall_roots_norm_eq_one_X_sq_add_one_complex :
    ∀ z ∈ (X ^ 2 + 1 : ℂ[X]).roots, ‖z‖ = 1 := by
  intro z hz
  have hp0 : (X ^ 2 + 1 : ℂ[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (·.coeff 0) h0
    simp at hc
  rw [mem_roots hp0, IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hz
  have hz2 : z ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
  have hsq : ‖z‖ ^ 2 = 1 := by
    calc ‖z‖ ^ 2 = ‖z ^ 2‖ := (norm_pow z 2).symm
      _ = ‖(-1 : ℂ)‖ := by rw [hz2]
      _ = 1 := by simp
  nlinarith [norm_nonneg z]

/-- Positive witness: `X ^ 2 + 1 : ℂ[X]` has zero roots in `{z : ℂ | ‖z‖ < 1}`. -/
theorem card_roots_lt_one_X_sq_add_one_complex :
    ((X ^ 2 + 1 : ℂ[X]).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card = 0 :=
  (IsSelfReciprocal.forall_roots_norm_eq_one_iff_card_lt_one_eq_zero
    isSelfReciprocal_X_sq_add_one_complex).mp forall_roots_norm_eq_one_X_sq_add_one_complex

private lemma two_X_sq_sub_five_X_add_two_eq :
    (2 * X ^ 2 - 5 * X + 2 : ℂ[X]) = C (2 : ℂ) * ((X - C (2 : ℂ)) * (X - C (2⁻¹ : ℂ))) := by
  have h2 : C (2 : ℂ) = 2 := map_ofNat C 2
  have h2inv : C (2 : ℂ) * C (2⁻¹ : ℂ) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (by norm_num), C_1]
  have hmul : C (2 : ℂ) * (X - C (2⁻¹ : ℂ)) = 2 * X - 1 := by
    rw [mul_sub, h2inv, h2]
  calc (2 * X ^ 2 - 5 * X + 2 : ℂ[X])
      = (X - C (2 : ℂ)) * (2 * X - 1) := by rw [h2]; ring
    _ = C (2 : ℂ) * ((X - C (2 : ℂ)) * (X - C (2⁻¹ : ℂ))) := by rw [← hmul]; ring

private lemma two_X_sq_sub_five_X_add_two_roots :
    (2 * X ^ 2 - 5 * X + 2 : ℂ[X]).roots = {2, 2⁻¹} := by
  rw [two_X_sq_sub_five_X_add_two_eq, roots_C_mul _ (by norm_num),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

/-- Positive witness (off-unit-circle branch): `2 * X ^ 2 - 5 * X + 2 : ℂ[X]` is
self-reciprocal. -/
theorem isSelfReciprocal_two_X_sq_sub_five_X_add_two :
    (2 * X ^ 2 - 5 * X + 2 : ℂ[X]).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff_coeff]
  have hdeg : (2 * X ^ 2 - 5 * X + 2 : ℂ[X]).natDegree = 2 := by compute_degree!
  rw [hdeg]
  intro k hk
  interval_cases k <;> simp [coeff_X_pow, coeff_X]

/-- Positive witness (off-unit-circle branch): `2 * X ^ 2 - 5 * X + 2 : ℂ[X]` has root `2⁻¹` in
the punctured open unit disk `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem exists_isRoot_puncturedBall_two_X_sq_sub_five_X_add_two :
    ∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, (2 * X ^ 2 - 5 * X + 2 : ℂ[X]).IsRoot z := by
  refine ⟨2⁻¹, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_inv]
    norm_num
  · simp
  · rw [two_X_sq_sub_five_X_add_two_eq, IsRoot.def]
    simp

/-- Positive witness: `2 * X ^ 2 - 5 * X + 2 : ℂ[X]` has exactly `1` root in `{‖z‖ < 1}`. -/
theorem card_roots_lt_one_two_X_sq_sub_five_X_add_two :
    ((2 * X ^ 2 - 5 * X + 2 : ℂ[X]).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card = 1 := by
  rw [two_X_sq_sub_five_X_add_two_roots]
  have h1 : ¬ ‖(2 : ℂ)‖ < 1 := by norm_num
  have h2 : ‖(2⁻¹ : ℂ)‖ < 1 := by rw [norm_inv]; norm_num
  rw [Multiset.insert_eq_cons, Multiset.filter_cons_of_neg (p := fun z : ℂ ↦ ‖z‖ < 1) {2⁻¹} h1,
    Multiset.filter_singleton, ite_eq_left h2, Multiset.card_singleton]

/-- Positive witness: `2 * X ^ 2 - 5 * X + 2 : ℂ[X]` has exactly `1` root in `{1 < ‖z‖}`. -/
theorem card_roots_one_lt_two_X_sq_sub_five_X_add_two :
    ((2 * X ^ 2 - 5 * X + 2 : ℂ[X]).roots.filter fun z : ℂ ↦ 1 < ‖z‖).card = 1 := by
  rw [← IsSelfReciprocal.card_roots_lt_one_eq_one_lt
    isSelfReciprocal_two_X_sq_sub_five_X_add_two]
  exact card_roots_lt_one_two_X_sq_sub_five_X_add_two

/-- Positive witness: `2 * X ^ 2 - 5 * X + 2 : ℂ[X]` has `0` roots on the unit circle `‖z‖ = 1`. -/
theorem card_roots_eq_one_two_X_sq_sub_five_X_add_two :
    ((2 * X ^ 2 - 5 * X + 2 : ℂ[X]).roots.filter fun z : ℂ ↦ ‖z‖ = 1).card = 0 := by
  have hdeg : (2 * X ^ 2 - 5 * X + 2 : ℂ[X]).natDegree = 2 := by compute_degree!
  have hpart := IsSelfReciprocal.natDegree_eq_two_mul_card_lt_one_add_card_eq_one
    isSelfReciprocal_two_X_sq_sub_five_X_add_two
  rw [hdeg, card_roots_lt_one_two_X_sq_sub_five_X_add_two] at hpart
  omega

/-- Negative unit-circle witness: `2 * X ^ 2 - 5 * X + 2 : ℂ[X]` does not have all roots on the
unit circle. -/
theorem not_forall_roots_norm_eq_one_two_X_sq_sub_five_X_add_two :
    ¬ ∀ z ∈ (2 * X ^ 2 - 5 * X + 2 : ℂ[X]).roots, ‖z‖ = 1 := by
  rw [IsSelfReciprocal.forall_roots_norm_eq_one_iff_card_lt_one_eq_zero
      isSelfReciprocal_two_X_sq_sub_five_X_add_two,
    card_roots_lt_one_two_X_sq_sub_five_X_add_two]
  exact one_ne_zero

/-- Positive witness exercising `PaperLib.Polynomial.IsSelfReciprocal.dichotomy`:
`2 * X ^ 2 - 5 * X + 2 : ℂ[X]` has a root in `{w : ℂ | 1 < ‖w‖}`. -/
theorem exists_isRoot_one_lt_two_X_sq_sub_five_X_add_two :
    ∃ w : ℂ, 1 < ‖w‖ ∧ (2 * X ^ 2 - 5 * X + 2 : ℂ[X]).IsRoot w := by
  have hp0 : (2 * X ^ 2 - 5 * X + 2 : ℂ[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (·.coeff 0) h0
    simp at hc
  rcases IsSelfReciprocal.dichotomy isSelfReciprocal_two_X_sq_sub_five_X_add_two hp0 with
    hall | ⟨_, _, hgt, _⟩
  · exact absurd hall not_forall_roots_norm_eq_one_two_X_sq_sub_five_X_add_two
  · exact hgt

/-- Sharpness witness (non-palindromic polynomial): `X - C (2⁻¹ : ℂ)` is not self-reciprocal. -/
theorem not_isSelfReciprocal_X_sub_half_complex :
    ¬ (X - C (2⁻¹ : ℂ) : ℂ[X]).IsSelfReciprocal := by
  intro h
  have h0 : (X - C (2⁻¹ : ℂ) : ℂ[X]).coeff 0 = (X - C (2⁻¹ : ℂ) : ℂ[X]).leadingCoeff :=
    h.coeff_zero_eq_leadingCoeff
  have hlc : (X - C (2⁻¹ : ℂ) : ℂ[X]).leadingCoeff = 1 := (monic_X_sub_C _).leadingCoeff
  rw [hlc] at h0
  simp at h0
  norm_num at h0

/-- Sharpness witness: dropping `IsSelfReciprocal` breaks `card_roots_lt_one_eq_one_lt`, since
`X - C (2⁻¹ : ℂ)` has `1` root with `‖z‖ < 1` and `0` roots with `1 < ‖z‖`. -/
theorem card_roots_lt_one_ne_one_lt_X_sub_half_complex :
    ((X - C (2⁻¹ : ℂ) : ℂ[X]).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card ≠
      ((X - C (2⁻¹ : ℂ) : ℂ[X]).roots.filter fun z : ℂ ↦ 1 < ‖z‖).card := by
  rw [roots_X_sub_C]
  have h1 : ‖(2⁻¹ : ℂ)‖ < 1 := by rw [norm_inv]; norm_num
  have h2 : ¬ 1 < ‖(2⁻¹ : ℂ)‖ := not_lt.mpr h1.le
  rw [Multiset.filter_singleton, ite_eq_left h1, Multiset.card_singleton, Multiset.filter_singleton,
    ite_eq_right h2, Multiset.empty_eq_zero, Multiset.card_zero]
  exact one_ne_zero

/-- Over any field `K`, there exists a positive-degree self-reciprocal polynomial `p : K[X]` whose
root multiset omits `0` and contains `-1 = (-1)⁻¹`. -/
theorem exists_isSelfReciprocal_nontrivial_field (K : Type*) [Field K] :
    ∃ p : K[X], 0 < p.natDegree ∧ p.IsSelfReciprocal ∧ (0 : K) ∉ p.roots ∧
      (-1 : K) ∈ p.roots := by
  refine ⟨X + 1, ?_, isSelfReciprocal_X_add_one,
    IsSelfReciprocal.zero_notMem_roots isSelfReciprocal_X_add_one, ?_⟩
  · rw [← C_1, natDegree_X_add_C]; exact Nat.zero_lt_one
  · rw [← C_1, roots_X_add_C]; simp

/-- Over any integral domain `R`, `(X : R[X])` witnesses that `IsSelfReciprocal` cannot be dropped
from `PaperLib.Polynomial.IsSelfReciprocal.zero_notMem_roots`. -/
theorem exists_not_isSelfReciprocal_mem_roots_zero (R : Type*) [CommRing R] [IsDomain R] :
    ∃ p : R[X], ¬ p.IsSelfReciprocal ∧ (0 : R) ∈ p.roots :=
  ⟨X, not_isSelfReciprocal_X, by simp⟩

end Witnesses

end PaperLib.Polynomial
