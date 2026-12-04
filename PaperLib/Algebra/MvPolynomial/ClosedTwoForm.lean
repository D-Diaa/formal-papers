module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.MvPolynomial.Expand
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Closed Polynomial Two-Forms, Frobenius Subalgebras, and Differential Equations

This module develops positive-characteristic multivariate polynomial calculus for iterated partial
derivatives, Frobenius subalgebras (`MvPolynomial.frobeniusSubalgebra`,
`MvPolynomial.frobeniusSubalgebraAlgEquiv`), Cartier-Frobenius decomposition of closed polynomial
two-forms (`MvPolynomial.exists_pderiv_sub_add_frobenius_mul_X_pow_pred`), Jacobian matrices and
canonical Frobenius-root extensions of `k`-algebra homomorphisms (`AlgHom.jacobian`,
`AlgHom.frobeniusRootExtend`), and total-degree bounds and uniqueness for prime-power differential
operators (`MvPolynomial.totalDegree_eq_zero_of_totalDegree_pow_prime_add_pderiv_pow_pred_lt`,
`MvPolynomial.eq_of_pow_prime_add_pderiv_pow_pred`), together with `ZMod 2` sharpness witnesses.

## Main declarations

* `MvPolynomial.pderiv_pow_char`, `MvPolynomial.pderiv_expand`,
  `MvPolynomial.pderiv_pow_pred_X_pow_pred`, `MvPolynomial.pderiv_pow_expand_mul`,
  `MvPolynomial.pderiv_pow_pred_expand_mul`.
* `MvPolynomial.frobeniusSubalgebra`, `MvPolynomial.frobeniusSubalgebraAlgEquiv`,
  `MvPolynomial.mem_frobeniusSubalgebra_iff_forall_pderiv_eq_zero`,
  `MvPolynomial.expand_map_frobenius`,
  `MvPolynomial.pderiv_map_frobenius`, `MvPolynomial.expand_pderiv_map_frobenius`.
* `MvPolynomial.cocycle_iff_lt`,
  `MvPolynomial.exists_pderiv_sub_add_frobenius_mul_X_pow_pred`,
  `MvPolynomial.eq_frobenius_of_pderiv_sub_add_frobenius_mul_X_pow_pred`.
* `MvPolynomial.pderiv_algHom_apply`, `AlgHom.jacobian`, `AlgHom.jacobian_id`,
  `AlgHom.jacobian_comp`, `AlgHom.frobeniusRootExtend`,
  `AlgHom.frobeniusRootExtend_comp_expand`, `AlgHom.frobeniusRootExtend_comp`,
  `AlgHom.jacobian_eq_map_frobenius_frobeniusRootExtend`,
  `AlgHom.expand_jacobian_eq_jacobian_frobeniusRootExtend_pow`.
* `MvPolynomial.totalDegree_eq_zero_of_totalDegree_pow_prime_add_pderiv_pow_pred_lt`,
  `MvPolynomial.pderiv_eq_zero_of_totalDegree_pow_prime_add_pderiv_pow_pred_lt`,
  `MvPolynomial.eq_of_pow_prime_add_pderiv_pow_pred`.
* `MvPolynomial.frobeniusSubalgebra_witness_zmod_two`,
  `MvPolynomial.closedTwoForm_exact_witness_zmod_two`,
  `MvPolynomial.closedTwoForm_nonexact_witness_zmod_two`,
  `MvPolynomial.closedTwoForm_nonclosed_witness_zmod_two`.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

open Finsupp

/-! ### Higher partial derivatives, Frobenius twists, and the Frobenius subalgebra -/

section HigherPDerivSemiring

variable {k σ : Type*} [CommSemiring k]

private lemma pderiv_toLinearMap_pow_succ (i : σ) (n : ℕ) (f : MvPolynomial σ k) :
    ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (n + 1)) f =
      pderiv i (((pderiv (R := k) (σ := σ) i).toLinearMap ^ n) f) := by
  rw [pow_succ', mul_apply_eq_comp, Derivation.coeFn_coe]

private lemma pderiv_toLinearMap_pow_eq_iterate (i : σ) (n : ℕ) (f : MvPolynomial σ k) :
    ((pderiv (R := k) (σ := σ) i).toLinearMap ^ n) f = (pderiv i)^[n] f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pderiv_toLinearMap_pow_succ, ih, Function.iterate_succ_apply']

private lemma pderiv_pow_monomial (i : σ) (n : ℕ) (s : σ →₀ ℕ) (a : k) :
    ((pderiv (R := k) (σ := σ) i).toLinearMap ^ n) (monomial s a) =
      monomial (s - single i n) (a * (Nat.descFactorial (s i) n : k)) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pderiv_toLinearMap_pow_succ, ih, pderiv_monomial]
    have hsub : s - single i n - single i 1 = s - single i (n + 1) := by
      ext j; obtain rfl | hj := eq_or_ne j i
      · simp; omega
      · simp [hj]
    rw [hsub, mul_assoc, ← Nat.cast_mul]
    congr 2
    by_cases hle : n ≤ s i
    · have hval : ((s - single i n : σ →₀ ℕ) i) = s i - n := by simp
      rw [hval, Nat.descFactorial_succ, mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), zero_mul]

/-- In positive characteristic `p` (`hp : p ≠ 0`), the `p`-th iterate of every partial derivative
`pderiv i` vanishes. -/
theorem pderiv_pow_char (p : ℕ) [CharP k p] (hp : p ≠ 0) (i : σ) (f : MvPolynomial σ k) :
    ((pderiv (R := k) (σ := σ) i).toLinearMap ^ p) f = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_pow_monomial]
    have hdvd : p ∣ Nat.descFactorial (s i) p :=
      (Nat.dvd_factorial (Nat.pos_of_ne_zero hp) le_rfl).trans
        (Nat.factorial_dvd_descFactorial (s i) p)
    rw [(CharP.cast_eq_zero_iff k p _).mpr hdvd, mul_zero, map_zero]
  | add f g hf hg => rw [map_add, hf, hg, add_zero]

/-- In characteristic `p`, every partial derivative annihilates the image of `expand p`. -/
theorem pderiv_expand (p : ℕ) [CharP k p] (i : σ) (g : MvPolynomial σ k) :
    pderiv i (expand p g) = 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [expand_monomial, pderiv_monomial, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul,
      CharP.cast_eq_zero k p, zero_mul, mul_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]

/-- Over a commutative semiring of characteristic `p`, multiplication by an element in the image of
`expand p` commutes with any iterate of `pderiv i`. -/
theorem pderiv_pow_expand_mul (p : ℕ) [CharP k p] (i : σ) (n : ℕ) (g f : MvPolynomial σ k) :
    ((pderiv (R := k) (σ := σ) i).toLinearMap ^ n) (expand p g * f) =
      expand p g * ((pderiv (R := k) (σ := σ) i).toLinearMap ^ n) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pderiv_toLinearMap_pow_succ, ih, pderiv_mul, pderiv_expand p i g, zero_mul, zero_add,
      pderiv_toLinearMap_pow_succ]

/-- Over a commutative semiring of characteristic `p`, multiplication by `expand p g` commutes
with `(pderiv i) ^ (p - 1)`. -/
theorem pderiv_pow_pred_expand_mul (p : ℕ) [CharP k p] (i : σ) (g f : MvPolynomial σ k) :
    ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1)) (expand p g * f) =
      expand p g * ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1)) f :=
  pderiv_pow_expand_mul p i (p - 1) g f

variable (k σ) in
/-- The **Frobenius subalgebra** `k[X_σ^p] ⊆ k[X_σ]` of polynomials whose variable exponents are
all multiples of `p`, defined as the range of `MvPolynomial.expand p`. Over a commutative ring of
prime characteristic `p`, it coincides with the simultaneous kernel of all partial derivatives
(`MvPolynomial.mem_frobeniusSubalgebra_iff_forall_pderiv_eq_zero`). -/
def frobeniusSubalgebra (p : ℕ) : Subalgebra k (MvPolynomial σ k) :=
  (expand p (R := k) (σ := σ)).range

/-- Unfolding formula for `MvPolynomial.frobeniusSubalgebra`. -/
theorem frobeniusSubalgebra_def (p : ℕ) :
    frobeniusSubalgebra k σ p = (expand p (R := k) (σ := σ)).range := rfl

/-- Membership in `MvPolynomial.frobeniusSubalgebra k σ p` is membership in the range of
`expand p`. -/
@[simp, grind =]
theorem mem_frobeniusSubalgebra (p : ℕ) {g : MvPolynomial σ k} :
    g ∈ frobeniusSubalgebra k σ p ↔ ∃ h : MvPolynomial σ k, expand p h = g := Iff.rfl

/-- For `hp : p ≠ 0`, `MvPolynomial.expand p` induces a canonical `k`-algebra isomorphism between
`MvPolynomial σ k` and `MvPolynomial.frobeniusSubalgebra k σ p`. -/
def frobeniusSubalgebraAlgEquiv {p : ℕ} (hp : p ≠ 0) :
    MvPolynomial σ k ≃ₐ[k] frobeniusSubalgebra k σ p :=
  AlgEquiv.ofInjective (expand p (R := k) (σ := σ)) (expand_injective (Nat.pos_of_ne_zero hp))

/-- Unfolding formula for `MvPolynomial.frobeniusSubalgebraAlgEquiv`. -/
theorem frobeniusSubalgebraAlgEquiv_def {p : ℕ} (hp : p ≠ 0) :
    frobeniusSubalgebraAlgEquiv (k := k) (σ := σ) hp =
      AlgEquiv.ofInjective (expand p (R := k) (σ := σ))
        (expand_injective (Nat.pos_of_ne_zero hp)) := rfl

@[simp, grind =]
theorem frobeniusSubalgebraAlgEquiv_apply {p : ℕ} (hp : p ≠ 0) (f : MvPolynomial σ k) :
    frobeniusSubalgebraAlgEquiv hp f = ⟨expand p f, ⟨f, rfl⟩⟩ := rfl

/-- Underlying polynomial of `frobeniusSubalgebraAlgEquiv hp f`. -/
theorem coe_frobeniusSubalgebraAlgEquiv_apply {p : ℕ} (hp : p ≠ 0) (f : MvPolynomial σ k) :
    (frobeniusSubalgebraAlgEquiv hp f : MvPolynomial σ k) = expand p f := rfl

@[simp, grind =]
theorem frobeniusSubalgebraAlgEquiv_symm_apply_expand {p : ℕ} (hp : p ≠ 0)
    (f : MvPolynomial σ k) (hf : expand p f ∈ frobeniusSubalgebra k σ p := ⟨f, rfl⟩) :
    (frobeniusSubalgebraAlgEquiv hp).symm ⟨expand p f, hf⟩ = f :=
  (frobeniusSubalgebraAlgEquiv hp).symm_apply_apply f

@[simp, grind =]
theorem expand_frobeniusSubalgebraAlgEquiv_symm_apply {p : ℕ} (hp : p ≠ 0)
    (g : frobeniusSubalgebra k σ p) :
    expand p ((frobeniusSubalgebraAlgEquiv hp).symm g) = g := by
  have h := congrArg Subtype.val ((frobeniusSubalgebraAlgEquiv hp).apply_symm_apply g)
  rwa [coe_frobeniusSubalgebraAlgEquiv_apply] at h

/-- Over a commutative semiring of characteristic `p`, any element of `frobeniusSubalgebra k σ p`
is annihilated by every partial derivative `pderiv i`. -/
theorem pderiv_eq_zero_of_mem_frobeniusSubalgebra {p : ℕ} [CharP k p] {g : MvPolynomial σ k}
    (hg : g ∈ frobeniusSubalgebra k σ p) (i : σ) : pderiv i g = 0 := by
  obtain ⟨h, rfl⟩ := (mem_frobeniusSubalgebra p).mp hg
  exact pderiv_expand p i h

/-- Over a commutative semiring of characteristic `p`, multiplication by
`c ∈ frobeniusSubalgebra k σ p` commutes with any iterate of `pderiv i`. -/
theorem pderiv_pow_mul_of_mem_frobeniusSubalgebra {p : ℕ} [CharP k p] {c : MvPolynomial σ k}
    (hc : c ∈ frobeniusSubalgebra k σ p) (i : σ) (n : ℕ) (f : MvPolynomial σ k) :
    ((pderiv (R := k) (σ := σ) i).toLinearMap ^ n) (c * f) =
      c * ((pderiv (R := k) (σ := σ) i).toLinearMap ^ n) f := by
  obtain ⟨h, rfl⟩ := (mem_frobeniusSubalgebra p).mp hc
  exact pderiv_pow_expand_mul p i n h f

/-- Expanding after applying the coefficientwise Frobenius endomorphism raises a multivariate
polynomial to the `p`-th power. -/
@[simp, grind =]
theorem expand_map_frobenius (p : ℕ) [ExpChar k p] (γ : MvPolynomial σ k) :
    expand p (map (frobenius k p) γ) = γ ^ p := by
  rw [← map_expand, map_frobenius_expand]

/-- Over a perfect commutative semiring of exponential characteristic `p`, `expand p f` equals the
`p`-th power of `map (frobeniusEquiv k p).symm f`. -/
private theorem expand_eq_map_frobeniusEquiv_symm_pow (p : ℕ) [ExpChar k p] [PerfectRing k p]
    (f : MvPolynomial σ k) :
    expand p f = (map (frobeniusEquiv k p).symm f) ^ p := by
  have hcomp : (frobenius k p).comp ↑(frobeniusEquiv k p).symm = RingHom.id k := by
    ext x; exact (frobeniusEquiv k p).apply_symm_apply x
  calc expand p f = expand p (map ((frobenius k p).comp ↑(frobeniusEquiv k p).symm) f) := by
        rw [hcomp, map_id]
    _ = expand p (map (frobenius k p) (map (frobeniusEquiv k p).symm f)) := by rw [map_map]
    _ = (map (frobeniusEquiv k p).symm f) ^ p := expand_map_frobenius p _

/-- Partial differentiation commutes with the coefficientwise Frobenius endomorphism. -/
theorem pderiv_map_frobenius (p : ℕ) [ExpChar k p] (j : σ) (γ : MvPolynomial σ k) :
    pderiv j (map (frobenius k p) γ) = map (frobenius k p) (pderiv j γ) :=
  pderiv_map

/-- Expanding the `j`-th partial derivative of `map (frobenius k p) γ` yields `(pderiv j γ) ^ p`. -/
theorem expand_pderiv_map_frobenius (p : ℕ) [ExpChar k p] (j : σ) (γ : MvPolynomial σ k) :
    expand p (pderiv j (map (frobenius k p) γ)) = (pderiv j γ) ^ p := by
  rw [pderiv_map_frobenius, expand_map_frobenius]

end HigherPDerivSemiring

section HigherPDerivRing

variable {k σ : Type*} [CommRing k]

/-- Over a commutative ring of prime characteristic `p`, applying `pderiv i` `(p - 1)` times to
`X i ^ (p - 1)` yields `-1` by Wilson's theorem. -/
theorem pderiv_pow_pred_X_pow_pred (p : ℕ) [Fact p.Prime] [CharP k p] (i : σ) :
    ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1))
      ((X i : MvPolynomial σ k) ^ (p - 1)) = -1 := by
  rw [X_pow_eq_monomial, pderiv_pow_monomial, tsub_self, Finsupp.single_eq_same,
    Nat.descFactorial_self, one_mul]
  have hw : ((p - 1).factorial : k) = -1 := by
    have hcast := congrArg (ZMod.castHom (dvd_refl p) k) (ZMod.wilsons_lemma p)
    rw [map_natCast, map_neg, map_one] at hcast
    exact hcast
  rw [hw, ← C_apply, map_neg, C_1]

private lemma exists_natCast_mul_eq_one {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
    (hn : ¬ p ∣ n) : ∃ r : k, (n : k) * r = 1 := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hn).symm
  refine ⟨(Nat.gcdA n p : k), ?_⟩
  have h := congrArg (Int.cast (R := k)) (Nat.gcd_eq_gcd_ab n p)
  rw [hcop.gcd_eq_one, Nat.cast_one] at h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    CharP.cast_eq_zero k p, zero_mul, add_zero] at h
  exact h.symm

/-- Over a commutative ring of prime characteristic `p`, a polynomial lies in
`frobeniusSubalgebra k σ p` if and only if all of its partial derivatives vanish. -/
theorem mem_frobeniusSubalgebra_iff_forall_pderiv_eq_zero {p : ℕ} [Fact p.Prime] [CharP k p]
    {g : MvPolynomial σ k} :
    g ∈ frobeniusSubalgebra k σ p ↔ ∀ i : σ, pderiv i g = 0 := by
  refine ⟨pderiv_eq_zero_of_mem_frobeniusSubalgebra, fun hg ↦ ?_⟩
  classical
  have hdvd : ∀ m ∈ g.support, ∀ i : σ, p ∣ m i := by
    intro m hm i
    by_contra hndvd
    have hmpos : 0 < m i := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    have hcoeff : (pderiv i g).coeff (m - single i 1) = 0 := by rw [hg i]; simp
    rw [coeff_pderiv] at hcoeff
    have hadd : m - single i 1 + single i 1 = m := by
      ext j; obtain rfl | hj := eq_or_ne j i
      · simp; omega
      · simp [hj]
    have hval : ((m - single i 1 : σ →₀ ℕ) i) + 1 = m i := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    have hcast : (((m - single i 1 : σ →₀ ℕ) i : k) + 1) = (m i : k) := by
      simpa using congrArg (Nat.cast (R := k)) hval
    rw [hadd, hcast] at hcoeff
    obtain ⟨u, hunit⟩ := exists_natCast_mul_eq_one (k := k) hndvd
    refine (mem_support_iff.mp hm) ?_
    calc g.coeff m = g.coeff m * ((m i : k) * u) := by rw [hunit, mul_one]
      _ = (g.coeff m * (m i : k)) * u := by ring
      _ = 0 := by rw [hcoeff, zero_mul]
  refine (mem_frobeniusSubalgebra p).mpr ⟨∑ m ∈ g.support,
    monomial (m.mapRange (· / p) (Nat.zero_div p)) (g.coeff m), ?_⟩
  rw [map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [expand_monomial]
  have hsmul : p • m.mapRange (· / p) (Nat.zero_div p) = m := by
    ext i; simp [Nat.mul_div_cancel' (hdvd m hm i)]
  rw [hsmul]

end HigherPDerivRing

/-! ### Closed polynomial two-forms in prime characteristic -/

section ClosedTwoForm

variable {k σ : Type*} [CommRing k]

private lemma coeff_zero_apply (m : σ →₀ ℕ) : (0 : MvPolynomial σ k).coeff m = 0 := by simp

private lemma coeff_add_apply (f g : MvPolynomial σ k) (m : σ →₀ ℕ) :
    (f + g).coeff m = f.coeff m + g.coeff m := by simp

private lemma tsub_single_comm (M : σ →₀ ℕ) (a b : σ) :
    M - single b 1 - single a 1 = M - single a 1 - single b 1 := by
  classical ext r; simp; omega

private lemma single_one_add_single_one_le_iff {M : σ →₀ ℕ} {i j : σ} (hij : i ≠ j) :
    single i 1 + single j 1 ≤ M ↔ 1 ≤ M i ∧ 1 ≤ M j := by
  classical
  refine ⟨fun h ↦ ⟨by simpa using (le_self_add.trans h) i,
    by simpa using (le_add_self.trans h) j⟩, fun ⟨hi, hj⟩ r ↦ ?_⟩
  obtain rfl | hri := eq_or_ne r i
  · simpa [Finsupp.single_eq_of_ne hij] using hi
  · obtain rfl | hrj := eq_or_ne r j
    · simpa [Finsupp.single_eq_of_ne hri] using hj
    · simp [Finsupp.single_eq_of_ne hri, Finsupp.single_eq_of_ne hrj]

/-- Under diagonal vanishing and skew-symmetry, the full cyclic closedness identity for a two-form
`ω` is equivalent to the strict-order cocycle condition `i < j < l`. -/
theorem cocycle_iff_lt [LinearOrder σ] (ω : σ → σ → MvPolynomial σ k)
    (hdiag : ∀ i, ω i i = 0) (hskew : ∀ i j, ω i j + ω j i = 0) :
    (∀ i j l, pderiv l (ω i j) + pderiv i (ω j l) + pderiv j (ω l i) = 0) ↔
      ∀ {i j l}, i < j → j < l →
        pderiv l (ω i j) + pderiv i (ω j l) - pderiv j (ω i l) = 0 := by
  have hneg : ∀ a b, ω b a = -ω a b := fun a b ↦ eq_neg_of_add_eq_zero_left (hskew b a)
  refine ⟨fun h i j l _ _ ↦ by simpa [hneg i l, sub_eq_add_neg] using h i j l, fun hlt i j l ↦ ?_⟩
  have hlt' : ∀ {a b c}, a < b → b < c →
      pderiv c (ω a b) + pderiv a (ω b c) + pderiv b (ω c a) = 0 := by
    intro a b c hab hbc; rw [hneg a c, map_neg, ← sub_eq_add_neg]; exact hlt hab hbc
  have hswap : ∀ {a b c}, pderiv c (ω a b) + pderiv a (ω b c) + pderiv b (ω c a) = 0 →
      pderiv c (ω b a) + pderiv b (ω a c) + pderiv a (ω c b) = 0 := by
    intro a b c h; rw [hneg a b, hneg c a, hneg b c, map_neg, map_neg, map_neg]
    linear_combination -h
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy j l with hjl | rfl | hlj
    · exact hlt' hij hjl
    · rw [hdiag j, map_zero, hneg i j, map_neg]; abel
    · rcases lt_trichotomy i l with hil | rfl | hli
      · exact hswap (hlt' hil hlj) |> fun h1 ↦ by linear_combination h1
      · rw [hdiag i, map_zero, hneg i j, map_neg]; abel
      · exact hlt' hli hij |> fun h1 ↦ by linear_combination h1
  · rw [hdiag i, map_zero, hneg i l, map_neg]; abel
  · rcases lt_trichotomy i l with hil | rfl | hli
    · exact hswap (hlt' hji hil)
    · rw [hdiag i, map_zero, hneg j i, map_neg]; abel
    · rcases lt_trichotomy j l with hjl | rfl | hlj
      · exact hlt' hjl hli |> fun h1 ↦ by linear_combination h1
      · rw [hdiag j, map_zero, hneg j i, map_neg]; abel
      · exact hswap (hlt' hlj hji) |> fun h1 ↦ by linear_combination h1

private lemma closedTwoForm_exact_weight_piece {p : ℕ} [Fact p.Prime] [CharP k p]
    {ω : σ → σ → MvPolynomial σ k} (hdiag : ∀ i, ω i i = 0) (hskew : ∀ i j, ω i j + ω j i = 0)
    (hclosed : ∀ i j l, pderiv l (ω i j) + pderiv i (ω j l) + pderiv j (ω l i) = 0)
    (M : σ →₀ ℕ) {l : σ} (hl : ¬ p ∣ M l) :
    ∃ v : σ → MvPolynomial σ k, ∀ i j, pderiv i (v j) - pderiv j (v i) =
      if single i 1 + single j 1 ≤ M then
        monomial (M - single i 1 - single j 1) ((ω i j).coeff (M - single i 1 - single j 1))
      else 0 := by
  classical
  obtain ⟨invL, hinvL⟩ := exists_natCast_mul_eq_one (k := k) hl
  have hMl_pos : 1 ≤ M l := Nat.pos_of_ne_zero fun h0 ↦ hl (h0 ▸ dvd_zero p)
  have hneg : ∀ a b, ω b a = -ω a b := fun a b ↦ eq_neg_of_add_eq_zero_left (hskew b a)
  let v : σ → MvPolynomial σ k := fun j ↦
    if 1 ≤ M j then
      monomial (M - single j 1) (invL * (ω l j).coeff (M - single l 1 - single j 1))
    else 0
  have hpv_of_ne : ∀ {a b : σ}, a ≠ b → 1 ≤ M b → pderiv a (v b) =
      monomial (M - single b 1 - single a 1)
        (invL * (ω l b).coeff (M - single l 1 - single b 1) * (M a : k)) := by
    intro a b hab hMb
    simp only [v, ite_eq_left_iff.mpr fun h ↦ absurd hMb h, pderiv_monomial]
    rw [show ((M - single b 1 : σ →₀ ℕ) a) = M a by simp [Finsupp.single_eq_of_ne hab]]
  refine ⟨v, fun i j ↦ ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · simp [hdiag]
  · by_cases hMij : single i 1 + single j 1 ≤ M
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hMij h]
      obtain ⟨hMi1, hMj1⟩ := (single_one_add_single_one_le_iff hij).mp hMij
      rw [hpv_of_ne hij hMj1, tsub_single_comm M i j, hpv_of_ne (Ne.symm hij) hMi1, ← map_sub]
      congr 1
      have hcoeff_closed :
          (M l : k) * (ω i j).coeff (M - single i 1 - single j 1) +
            (M i : k) * (ω j l).coeff (M - single j 1 - single l 1) +
            (M j : k) * (ω l i).coeff (M - single l 1 - single i 1) = 0 := by
        obtain rfl | hli := eq_or_ne l i
        · rw [hdiag l, coeff_zero_apply, mul_zero, add_zero, hneg l j, coeff_neg, mul_neg,
            tsub_single_comm M j l]; ring
        · obtain rfl | hlj := eq_or_ne l j
          · rw [hdiag l, coeff_zero_apply, mul_zero, add_zero, hneg i l, coeff_neg, mul_neg,
              tsub_single_comm M i l]; ring
          · set β := M - single i 1 - single j 1 - single l 1
            have hrestore : ∀ {a b c : σ}, a ≠ b → a ≠ c → 1 ≤ M a →
                M - single a 1 - single b 1 - single c 1 + single a 1 =
                  M - single b 1 - single c 1 ∧
                (((M - single a 1 - single b 1 - single c 1 : σ →₀ ℕ) a : k) + 1) = (M a : k) := by
              intro a b c hab hac hMa; refine ⟨?_, ?_⟩
              · ext r; obtain rfl | hra := eq_or_ne r a
                · simp [Finsupp.single_eq_of_ne hab, Finsupp.single_eq_of_ne hac]; omega
                · simp [Finsupp.single_eq_of_ne hra]
              · have hnat : ((M - single a 1 - single b 1 - single c 1 : σ →₀ ℕ) a) + 1 = M a := by
                  simp [Finsupp.single_eq_of_ne hab, Finsupp.single_eq_of_ne hac]; omega
                simpa using congrArg (Nat.cast (R := k)) hnat
            have hperm_l : β = M - single l 1 - single i 1 - single j 1 := by ext r; simp [β]; omega
            have hperm_j : β = M - single j 1 - single l 1 - single i 1 := by ext r; simp [β]; omega
            obtain ⟨hβl, hvl⟩ := hrestore hli hlj hMl_pos
            obtain ⟨hβi, hvi'⟩ := hrestore hij (Ne.symm hli) hMi1
            obtain ⟨hβj, hvj'⟩ := hrestore (Ne.symm hlj) (Ne.symm hij) hMj1
            rw [← hperm_l] at hβl hvl; rw [← hperm_j] at hβj hvj'
            have hc := congrArg (fun f ↦ f.coeff β) (hclosed i j l)
            rw [coeff_add_apply, coeff_add_apply, coeff_zero_apply,
              coeff_pderiv, coeff_pderiv, coeff_pderiv, hβl, hβi, hβj, hvl, hvi', hvj'] at hc
            linear_combination hc
      rw [tsub_single_comm M j l, hneg j l, coeff_neg]
      calc invL * -(ω j l).coeff (M - single j 1 - single l 1) * (M i : k) -
              invL * (ω l i).coeff (M - single l 1 - single i 1) * (M j : k)
          = ((M l : k) * invL) * (ω i j).coeff (M - single i 1 - single j 1) := by
              linear_combination -invL * hcoeff_closed
        _ = (ω i j).coeff (M - single i 1 - single j 1) := by rw [hinvL, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hMij]
      have hnot : ¬ 1 ≤ M i ∨ ¬ 1 ≤ M j := by
        by_contra h; push Not at h; exact hMij ((single_one_add_single_one_le_iff hij).mpr h)
      have hpv_zero : ∀ {a b : σ}, a ≠ b → ¬ 1 ≤ M a → pderiv a (v b) = 0 := by
        intro a b hab hna; have hMa0 : M a = 0 := by omega
        by_cases hMb : 1 ≤ M b
        · rw [hpv_of_ne hab hMb, hMa0, Nat.cast_zero, mul_zero, monomial_zero]
        · rw [show v b = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hMb, map_zero]
      rcases hnot with hni | hnj
      · rw [show v i = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hni, map_zero,
          hpv_zero hij hni, sub_zero]
      · rw [show v j = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hnj, map_zero,
          hpv_zero (Ne.symm hij) hnj, sub_zero]

private lemma closedTwoForm_frobenius_weight_piece {p : ℕ} [Fact p.Prime]
    {ω : σ → σ → MvPolynomial σ k} (hdiag : ∀ i, ω i i = 0) (hskew : ∀ i j, ω i j + ω j i = 0)
    (M : σ →₀ ℕ) (hM : ∀ r, p ∣ M r) :
    ∃ c : σ → σ → MvPolynomial σ k,
      (∀ i j, c i j ∈ frobeniusSubalgebra k σ p) ∧ (∀ i, c i i = 0) ∧
      (∀ i j, c i j + c j i = 0) ∧
      ∀ i j, c i j * X i ^ (p - 1) * X j ^ (p - 1) =
        if single i 1 + single j 1 ≤ M then
          monomial (M - single i 1 - single j 1) ((ω i j).coeff (M - single i 1 - single j 1))
        else 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : 1 ≤ p := hp.one_le
  let q : σ →₀ ℕ := M.mapRange (· / p) (Nat.zero_div p)
  have hq : ∀ r, p * q r = M r := fun r ↦ by simp [q, Nat.mul_div_cancel' (hM r)]
  let c : σ → σ → MvPolynomial σ k := fun i j ↦
    if i ≠ j ∧ single i 1 + single j 1 ≤ M then
      expand p (monomial (q - single i 1 - single j 1)
        ((ω i j).coeff (M - single i 1 - single j 1)))
    else 0
  refine ⟨c, fun i j ↦ ?_, fun i ↦ by simp [c], fun i j ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only [c]; split_ifs with h
    · exact ⟨_, rfl⟩
    · exact Subalgebra.zero_mem _
  · by_cases h : i ≠ j ∧ single i 1 + single j 1 ≤ M
    · have h' : j ≠ i ∧ single j 1 + single i 1 ≤ M := ⟨h.1.symm, by rw [add_comm]; exact h.2⟩
      simp only [c, ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h' hn, ← map_add]
      have hs := congrArg (fun f ↦ f.coeff (M - single i 1 - single j 1)) (hskew i j)
      rw [coeff_add_apply, coeff_zero_apply] at hs
      rw [tsub_single_comm q i j, tsub_single_comm M i j, ← map_add, hs, monomial_zero, map_zero]
    · have h' : ¬ (j ≠ i ∧ single j 1 + single i 1 ≤ M) := fun ⟨hne, hle⟩ ↦
        h ⟨hne.symm, by rw [add_comm]; exact hle⟩
      simp [c, ite_eq_right_iff.mpr fun hp' ↦ absurd hp' h,
        ite_eq_right_iff.mpr fun hp' ↦ absurd hp' h']
  · obtain rfl | hij := eq_or_ne i j
    · simp [c, hdiag]
    · by_cases hle : single i 1 + single j 1 ≤ M
      · have hcond : i ≠ j ∧ single i 1 + single j 1 ≤ M := ⟨hij, hle⟩
        simp only [c, ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hle hn, expand_monomial, X_pow_eq_monomial,
          monomial_mul_monomial, mul_one]
        obtain ⟨hMi1, hMj1⟩ := (single_one_add_single_one_le_iff hij).mp hle
        have hq_pos : ∀ {a : σ}, 1 ≤ M a → 1 ≤ q a := fun {a} hMa ↦ by
          have := hq a; by_contra h0; rw [show q a = 0 by omega, mul_zero] at this; omega
        congr 2; ext r; have hqr := hq r
        obtain rfl | hri := eq_or_ne r i
        · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.tsub_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, tsub_zero, add_zero]
          have hqi := hq_pos hMi1
          zify [hqi, hp_pos, hMi1, show 1 ≤ p * q r by nlinarith]; linarith
        · obtain rfl | hrj := eq_or_ne r j
          · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.tsub_apply,
              Finsupp.single_eq_same, Finsupp.single_eq_of_ne hri, tsub_zero, add_zero]
            have hqj := hq_pos hMj1
            zify [hqj, hp_pos, hMj1, show 1 ≤ p * q r by nlinarith]; linarith
          · simp [Finsupp.single_eq_of_ne hri, Finsupp.single_eq_of_ne hrj, hqr]
      · have hcond : ¬ (i ≠ j ∧ single i 1 + single j 1 ≤ M) := fun h ↦ hle h.2
        simp [c, ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hcond,
          ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hle]

/-- Every alternating closed polynomial two-form `ω` in finitely many variables over a commutative
ring of prime characteristic `p` decomposes as the sum of an exact two-form
`pderiv i (v j) - pderiv j (v i)` and a Cartier-Frobenius two-form
`c i j * X i ^ (p - 1) * X j ^ (p - 1)` with `c i j ∈ frobeniusSubalgebra k σ p`, `c i i = 0`,
and `c i j + c j i = 0`. -/
theorem exists_pderiv_sub_add_frobenius_mul_X_pow_pred [Finite σ] (p : ℕ) [Fact p.Prime]
    [CharP k p] (ω : σ → σ → MvPolynomial σ k) (hdiag : ∀ i, ω i i = 0)
    (hskew : ∀ i j, ω i j + ω j i = 0)
    (hclosed : ∀ i j l, pderiv l (ω i j) + pderiv i (ω j l) + pderiv j (ω l i) = 0) :
    ∃ (v : σ → MvPolynomial σ k) (c : σ → σ → MvPolynomial σ k),
      (∀ i j, c i j ∈ frobeniusSubalgebra k σ p) ∧ (∀ i, c i i = 0) ∧
      (∀ i j, c i j + c j i = 0) ∧
      (∀ i j, ω i j = pderiv i (v j) - pderiv j (v i) +
        c i j * X i ^ (p - 1) * X j ^ (p - 1)) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let S : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun i : σ ↦ Finset.univ.biUnion fun j : σ ↦
    (ω i j).support.image fun α ↦ α + single i 1 + single j 1
  have hpiece : ∀ M : σ →₀ ℕ, ∃ (vM : σ → MvPolynomial σ k) (cM : σ → σ → MvPolynomial σ k),
      (∀ i j, cM i j ∈ frobeniusSubalgebra k σ p) ∧ (∀ i, cM i i = 0) ∧
      (∀ i j, cM i j + cM j i = 0) ∧ ∀ i j,
        pderiv i (vM j) - pderiv j (vM i) + cM i j * X i ^ (p - 1) * X j ^ (p - 1) =
          if single i 1 + single j 1 ≤ M then
            monomial (M - single i 1 - single j 1) ((ω i j).coeff (M - single i 1 - single j 1))
          else 0 := fun M ↦ by
    by_cases hdiv : ∀ r, p ∣ M r
    · obtain ⟨cM, hc_mem, hc_diag, hc_skew, hc_eq⟩ :=
        closedTwoForm_frobenius_weight_piece (k := k) (p := p) hdiag hskew M hdiv
      exact ⟨fun _ ↦ 0, cM, hc_mem, hc_diag, hc_skew, fun i j ↦ by simpa using hc_eq i j⟩
    · push Not at hdiv; obtain ⟨l, hl⟩ := hdiv
      obtain ⟨vM, hv_eq⟩ :=
        closedTwoForm_exact_weight_piece (k := k) (p := p) hdiag hskew hclosed M hl
      exact ⟨vM, fun _ _ ↦ 0, fun _ _ ↦ Subalgebra.zero_mem _, fun _ ↦ rfl,
        fun _ _ ↦ add_zero 0, fun i j ↦ by simpa using hv_eq i j⟩
  choose vM cM hc_mem hc_diag hc_skew hpiece_eq using hpiece
  refine ⟨fun j ↦ ∑ M ∈ S, vM M j, fun i j ↦ ∑ M ∈ S, cM M i j,
    fun i j ↦ sum_mem fun M _ ↦ hc_mem M i j, fun i ↦ Finset.sum_eq_zero fun M _ ↦ hc_diag M i,
    fun i j ↦ by rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun M _ ↦ hc_skew M i j,
    fun i j ↦ ?_⟩
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun M _ ↦ hpiece_eq M i j]
  ext α; rw [coeff_sum]
  by_cases hα : α ∈ (ω i j).support
  · rw [Finset.sum_eq_single (α + single i 1 + single j 1)]
    · have hle : single i 1 + single j 1 ≤ α + single i 1 + single j 1 := fun r ↦ by simp
      have hsub : α + single i 1 + single j 1 - single i 1 - single j 1 = α := by ext r; simp; omega
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn, hsub]; simp
    · intro M _ hne; split_ifs with hle
      · rw [coeff_monomial, ite_eq_right_iff]; intro heq; refine absurd ?_ hne
        rw [← heq]; ext r; have hler := hle r
        simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hler ⊢; omega
      · simp
    · intro hnot; refine absurd ?_ hnot
      simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨i, j, α, hα, rfl⟩
  · have hzero : (ω i j).coeff α = 0 := notMem_support_iff.mp hα
    rw [hzero]; symm; refine Finset.sum_eq_zero fun M _ ↦ ?_
    split_ifs with hle
    · rw [coeff_monomial]; split_ifs with heq <;> simp_all
    · simp

/-- Applying `(pderiv i) ^ (p - 1)` and `(pderiv j) ^ (p - 1)` to a decomposed two-form component
`ω i j = pderiv i (v j) - pderiv j (v i) + c * X i ^ (p - 1) * X j ^ (p - 1)` with `i ≠ j` and
`c ∈ frobeniusSubalgebra k σ p` recovers the Frobenius coefficient `c`. -/
theorem eq_frobenius_of_pderiv_sub_add_frobenius_mul_X_pow_pred (p : ℕ) [Fact p.Prime] [CharP k p]
    {i j : σ} (hij : i ≠ j) {ωij vi vj c : MvPolynomial σ k} (hc : c ∈ frobeniusSubalgebra k σ p)
    (hω : ωij = pderiv i vj - pderiv j vi + c * X i ^ (p - 1) * X j ^ (p - 1)) :
    ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1))
      (((pderiv (R := k) (σ := σ) j).toLinearMap ^ (p - 1)) ωij) = c := by
  have hp : p.Prime := Fact.out
  have hp_pos : 1 ≤ p := hp.one_le
  have hcomm_single : ∀ (a b : σ) (n : ℕ) (f : MvPolynomial σ k),
      pderiv a (((pderiv (R := k) (σ := σ) b).toLinearMap ^ n) f) =
        ((pderiv (R := k) (σ := σ) b).toLinearMap ^ n) (pderiv a f) := fun a b n f ↦ by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pderiv_toLinearMap_pow_succ, pderiv_toLinearMap_pow_succ, pderiv_comm a b, ihn]
  have hcomm_pow : ∀ (a b : σ) (m n : ℕ) (f : MvPolynomial σ k),
      ((pderiv (R := k) (σ := σ) a).toLinearMap ^ m)
          (((pderiv (R := k) (σ := σ) b).toLinearMap ^ n) f) =
        ((pderiv (R := k) (σ := σ) b).toLinearMap ^ n)
          (((pderiv (R := k) (σ := σ) a).toLinearMap ^ m) f) :=
    fun a b m n f ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pderiv_toLinearMap_pow_succ, ihm, pderiv_toLinearMap_pow_succ, hcomm_single]
  have hkill : ∀ (a : σ) (g : MvPolynomial σ k),
      ((pderiv (R := k) (σ := σ) a).toLinearMap ^ (p - 1)) (pderiv a g) = 0 := fun a g ↦ by
    have h1 : ((pderiv (R := k) (σ := σ) a).toLinearMap ^ (p - 1)) (pderiv a g) =
        ((pderiv (R := k) (σ := σ) a).toLinearMap ^ p) g := by
      conv_rhs => rw [← Nat.sub_add_cancel hp_pos, pow_succ, mul_apply_eq_comp]
      rfl
    rw [h1, pderiv_pow_char p hp.ne_zero a g]
  have hX_const : ∀ (a b : σ) (hab : a ≠ b) (m n : ℕ) (f : MvPolynomial σ k),
      ((pderiv (R := k) (σ := σ) a).toLinearMap ^ n) (X b ^ m * f) =
        X b ^ m * ((pderiv (R := k) (σ := σ) a).toLinearMap ^ n) f := fun a b hab m n f ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pderiv_toLinearMap_pow_succ, ih, pderiv_mul, pderiv_pow,
        pderiv_X_of_ne hab.symm, mul_zero, zero_mul, zero_add, pderiv_toLinearMap_pow_succ]
  rw [hω, map_add, map_sub, map_add, map_sub, hkill j vi, map_zero, sub_zero,
    hcomm_pow i j (p - 1) (p - 1), hkill i vj, map_zero, zero_add, mul_assoc,
    pderiv_pow_mul_of_mem_frobeniusSubalgebra hc j (p - 1),
    hX_const j i hij.symm (p - 1) (p - 1), pderiv_pow_pred_X_pow_pred p j,
    pderiv_pow_mul_of_mem_frobeniusSubalgebra hc i (p - 1), mul_neg, mul_one, map_neg,
    pderiv_pow_pred_X_pow_pred p i, neg_neg, mul_one]

end ClosedTwoForm

/-! ### Chain rule for algebra homomorphisms -/

section ChainRule

variable {k σ τ : Type*} [CommSemiring k]

/-- **Chain rule for `k`-algebra homomorphisms**: for a finite variable type `σ` and any
`k`-algebra homomorphism `φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k`,
`pderiv j (φ f) = ∑ i : σ, φ (pderiv i f) * pderiv j (φ (X i))`. -/
theorem pderiv_algHom_apply [Fintype σ]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (j : τ) (f : MvPolynomial σ k) :
    pderiv j (φ f) = ∑ i : σ, φ (pderiv i f) * pderiv j (φ (X i)) := by
  have hφ : φ = aeval (fun i ↦ φ (X i)) := by ext1 i; simp
  rw [hφ]
  simpa using pderiv_aeval (fun i ↦ φ (X i)) j f

end ChainRule

end MvPolynomial

namespace AlgHom

/-! ### Jacobian matrices and canonical Frobenius-root extensions -/

section Jacobian

variable {k σ τ υ : Type*} [CommSemiring k]

/-- The **Jacobian matrix** of a `k`-algebra homomorphism
`φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k`, with `(i, j)`-entry `∂(φ(X_i))/∂X_j`. -/
def jacobian (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) :
    Matrix σ τ (MvPolynomial τ k) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv j (φ (MvPolynomial.X i))

/-- Unfolding formula for `AlgHom.jacobian`. -/
theorem jacobian_def (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) :
    jacobian φ = Matrix.of fun i j ↦ MvPolynomial.pderiv j (φ (MvPolynomial.X i)) := rfl

@[simp, grind =]
theorem jacobian_apply (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (i : σ) (j : τ) :
    jacobian φ i j = MvPolynomial.pderiv j (φ (MvPolynomial.X i)) := rfl

/-- The Jacobian matrix of the identity endomorphism is the identity matrix. -/
@[simp]
theorem jacobian_id [DecidableEq σ] :
    jacobian (AlgHom.id k (MvPolynomial σ k)) = (1 : Matrix σ σ (MvPolynomial σ k)) := by
  ext i j
  obtain rfl | hij := eq_or_ne i j <;> simp [Matrix.one_apply_ne, *]

/-- **Chain rule for Jacobian matrices**: for `[Fintype τ]` and `k`-algebra homomorphisms
`φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k` and `ψ : MvPolynomial τ k →ₐ[k] MvPolynomial υ k`,
`jacobian (ψ.comp φ) = (jacobian φ).map ψ * jacobian ψ`. -/
theorem jacobian_comp [Fintype τ]
    (ψ : MvPolynomial τ k →ₐ[k] MvPolynomial υ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) :
    jacobian (ψ.comp φ) = (jacobian φ).map ψ * jacobian ψ := by
  ext i j
  simp [MvPolynomial.pderiv_algHom_apply ψ j (φ (MvPolynomial.X i)), Matrix.mul_apply]

end Jacobian

section FrobeniusRootExtend

variable {k σ τ υ : Type*} [CommSemiring k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

/-- Over a perfect commutative semiring `k` of exponential characteristic `p`, the **canonical
Frobenius-root extension** of `φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k` is the `k`-algebra
homomorphism sending `X i ↦ map (frobeniusEquiv k p).symm (φ (X i))`, which extends `φ` across the
Frobenius embedding `MvPolynomial.expand p`. -/
def frobeniusRootExtend (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) :
    MvPolynomial σ k →ₐ[k] MvPolynomial τ k :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.map (frobeniusEquiv k p).symm (φ (MvPolynomial.X i))

/-- Unfolding formula for `AlgHom.frobeniusRootExtend`. -/
theorem frobeniusRootExtend_def (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) :
    frobeniusRootExtend p φ = MvPolynomial.aeval
      fun i ↦ MvPolynomial.map (frobeniusEquiv k p).symm (φ (MvPolynomial.X i)) := rfl

@[simp, grind =]
theorem frobeniusRootExtend_X (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (i : σ) :
    frobeniusRootExtend p φ (MvPolynomial.X i) =
      MvPolynomial.map (frobeniusEquiv k p).symm (φ (MvPolynomial.X i)) := by
  simp [frobeniusRootExtend_def]

/-- Applying `map (frobenius k p)` after `frobeniusRootExtend p φ` equals applying `φ` after
`map (frobenius k p)`. -/
theorem map_frobenius_frobeniusRootExtend (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (f : MvPolynomial σ k) :
    MvPolynomial.map (frobenius k p) (frobeniusRootExtend p φ f) =
      φ (MvPolynomial.map (frobenius k p) f) := by
  have hcomp :
      (MvPolynomial.map (frobenius k p)).comp (frobeniusRootExtend p φ).toRingHom =
        φ.toRingHom.comp (MvPolynomial.map (frobenius k p)) := by
    refine MvPolynomial.ringHom_ext' (by ext c; simp) fun i ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      frobeniusRootExtend_X, MvPolynomial.map_X, MvPolynomial.map_map]
    have hid : (frobenius k p).comp ↑(frobeniusEquiv k p).symm = RingHom.id k := by
      ext x; exact (frobeniusEquiv k p).apply_symm_apply x
    rw [hid, MvPolynomial.map_id]
  exact RingHom.congr_fun hcomp f

/-- Applying `map (frobenius k p)` to `frobeniusRootExtend p φ (X i)` recovers `φ (X i)`. -/
@[grind =]
theorem map_frobenius_frobeniusRootExtend_X (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (i : σ) :
    MvPolynomial.map (frobenius k p) (frobeniusRootExtend p φ (MvPolynomial.X i)) =
      φ (MvPolynomial.X i) := by
  simpa using map_frobenius_frobeniusRootExtend p φ (MvPolynomial.X i)

/-- `frobeniusRootExtend p φ` intertwines `MvPolynomial.expand p` with `φ`:
`(frobeniusRootExtend p φ).comp (expand p) = (expand p).comp φ`. -/
theorem frobeniusRootExtend_comp_expand (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) :
    (frobeniusRootExtend p φ).comp (MvPolynomial.expand p) =
      (MvPolynomial.expand p).comp φ := by
  ext1 i
  simp [MvPolynomial.expand_eq_map_frobeniusEquiv_symm_pow p (φ (MvPolynomial.X i))]

@[simp, grind =]
theorem frobeniusRootExtend_expand (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (f : MvPolynomial σ k) :
    frobeniusRootExtend p φ (MvPolynomial.expand p f) = MvPolynomial.expand p (φ f) :=
  AlgHom.congr_fun (frobeniusRootExtend_comp_expand p φ) f

/-- Raising `frobeniusRootExtend p φ (X i)` to the `p`-th power yields `expand p (φ (X i))`. -/
theorem frobeniusRootExtend_X_pow (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (i : σ) :
    (frobeniusRootExtend p φ (MvPolynomial.X i)) ^ p =
      MvPolynomial.expand p (φ (MvPolynomial.X i)) := by
  rw [← map_pow, ← MvPolynomial.expand_X, frobeniusRootExtend_expand]

@[simp]
theorem frobeniusRootExtend_id :
    frobeniusRootExtend p (AlgHom.id k (MvPolynomial σ k)) =
      AlgHom.id k (MvPolynomial σ k) := by
  ext1 i; simp

/-- Functoriality of `AlgHom.frobeniusRootExtend` under composition of `k`-algebra homomorphisms. -/
theorem frobeniusRootExtend_comp
    (ψ : MvPolynomial τ k →ₐ[k] MvPolynomial υ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) :
    frobeniusRootExtend p (ψ.comp φ) =
      (frobeniusRootExtend p ψ).comp (frobeniusRootExtend p φ) := by
  have hmap :
      (MvPolynomial.map (frobeniusEquiv k p).symm.toRingHom).comp ψ.toRingHom =
        (frobeniusRootExtend p ψ).toRingHom.comp
          (MvPolynomial.map (frobeniusEquiv k p).symm.toRingHom) :=
    MvPolynomial.ringHom_ext' (by ext c; simp) fun j ↦ by simp
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simpa using RingHom.congr_fun hmap (φ (MvPolynomial.X i))

/-- Entrywise Frobenius twist between `jacobian φ` and `jacobian (frobeniusRootExtend p φ)`. -/
theorem jacobian_eq_map_frobenius_frobeniusRootExtend
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (i : σ) (j : τ) :
    jacobian φ i j =
      MvPolynomial.map (frobenius k p) (jacobian (frobeniusRootExtend p φ) i j) := by
  rw [jacobian_apply, jacobian_apply, ← MvPolynomial.pderiv_map,
    map_frobenius_frobeniusRootExtend_X]

/-- Expanding the `(i, j)`-entry of `jacobian φ` produces the `p`-th power of the `(i, j)`-entry
of `jacobian (frobeniusRootExtend p φ)`. -/
theorem expand_jacobian_eq_jacobian_frobeniusRootExtend_pow
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (i : σ) (j : τ) :
    MvPolynomial.expand p (jacobian φ i j) =
      (jacobian (frobeniusRootExtend p φ) i j) ^ p := by
  rw [jacobian_eq_map_frobenius_frobeniusRootExtend p φ, MvPolynomial.expand_map_frobenius]

end FrobeniusRootExtend

end AlgHom

namespace MvPolynomial

/-! ### Prime-power differential operator degree bound and uniqueness -/

section PowerPrimeODE

variable {k σ : Type*} [CommRing k] [NoZeroDivisors k]

private lemma totalDegree_pow_of_ne_zero {g : MvPolynomial σ k} (hg : g ≠ 0) (n : ℕ) :
    (g ^ n).totalDegree = n * g.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero n hg) hg, ih, Nat.succ_mul]

/-- Over a commutative ring without zero divisors and for a prime `p`, if
`γ ^ p + ((pderiv i).toLinearMap ^ (p - 1)) γ` has total degree strictly less than `p`, then `γ`
has total degree `0` (hence is constant). -/
theorem totalDegree_eq_zero_of_totalDegree_pow_prime_add_pderiv_pow_pred_lt
    (p : ℕ) [Fact p.Prime] (i : σ) {γ : MvPolynomial σ k}
    (h : (γ ^ p + ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1)) γ).totalDegree < p) :
    γ.totalDegree = 0 := by
  have hp : p.Prime := Fact.out
  have h2 : 2 ≤ p := hp.two_le
  by_contra htd
  have hγ0 : γ ≠ 0 := fun h0 ↦ htd (by simp [h0])
  let d := ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1)) γ
  have hdeg_pow : (γ ^ p).totalDegree = p * γ.totalDegree :=
    totalDegree_pow_of_ne_zero hγ0 p
  have hdeg_d : d.totalDegree ≤ γ.totalDegree - (p - 1) := by
    dsimp only [d]
    rw [pderiv_toLinearMap_pow_eq_iterate]
    exact totalDegree_iterate_pderiv_le i (p - 1) γ
  have hmax : (γ ^ p).totalDegree ≤ max (γ ^ p + d).totalDegree d.totalDegree := by
    calc (γ ^ p).totalDegree = ((γ ^ p + d) - d).totalDegree := by rw [add_sub_cancel_right]
      _ ≤ max (γ ^ p + d).totalDegree d.totalDegree := totalDegree_sub _ _
  have hp_le : p ≤ p * γ.totalDegree :=
    Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero htd)
  have h2_le : 2 * γ.totalDegree ≤ p * γ.totalDegree := Nat.mul_le_mul_right _ h2
  have hh : (γ ^ p + d).totalDegree < p := h
  omega

/-- Over a commutative ring without zero divisors and for a prime `p`, if
`γ ^ p + ((pderiv i).toLinearMap ^ (p - 1)) γ` has total degree strictly less than `p`, then every
partial derivative `pderiv j γ` vanishes. -/
theorem pderiv_eq_zero_of_totalDegree_pow_prime_add_pderiv_pow_pred_lt
    (p : ℕ) [Fact p.Prime] (i j : σ) {γ : MvPolynomial σ k}
    (h : (γ ^ p + ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1)) γ).totalDegree < p) :
    pderiv j γ = 0 := by
  have h0 := totalDegree_eq_zero_of_totalDegree_pow_prime_add_pderiv_pow_pred_lt p i h
  rw [totalDegree_eq_zero_iff_eq_C.mp h0, pderiv_C]

/-- Over a commutative ring without zero divisors of prime characteristic `p`, the operator
`f ↦ f ^ p + (pderiv i) ^ (p - 1) f` is injective on `MvPolynomial σ k`. -/
theorem eq_of_pow_prime_add_pderiv_pow_pred (p : ℕ) [Fact p.Prime] [CharP k p] (i : σ)
    {f₁ f₂ : MvPolynomial σ k}
    (h : f₁ ^ p + ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1)) f₁ =
      f₂ ^ p + ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1)) f₂) :
    f₁ = f₂ := by
  have hp : p.Prime := Fact.out
  set g : MvPolynomial σ k := f₁ - f₂
  have hg : g ^ p + ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1)) g = 0 := by
    have hpow : g ^ p = f₁ ^ p - f₂ ^ p := by
      have hadd := add_pow_char (R := MvPolynomial σ k) (p := p) (f₁ - f₂) f₂
      rw [sub_add_cancel] at hadd
      exact eq_sub_of_add_eq hadd.symm
    rw [hpow, map_sub]
    linear_combination sub_eq_zero.mpr h
  have htd0 : g.totalDegree = 0 := by
    refine totalDegree_eq_zero_of_totalDegree_pow_prime_add_pderiv_pow_pred_lt p i ?_
    rw [hg, totalDegree_zero]
    exact hp.pos
  have hder0 : ((pderiv (R := k) (σ := σ) i).toLinearMap ^ (p - 1)) g = 0 := by
    rw [pderiv_toLinearMap_pow_eq_iterate]
    refine iterate_pderiv_eq_zero_of_degreeOf_lt ?_
    have := degreeOf_le_totalDegree g i
    have := hp.two_le
    omega
  rw [hder0, add_zero] at hg
  by_contra hne
  exact pow_ne_zero p (sub_ne_zero.mpr hne) hg

end PowerPrimeODE

/-! ### Non-vacuity and sharpness witnesses over `ZMod 2` -/

section Witnesses

/-- Positive and negative membership witnesses for `frobeniusSubalgebra` over `ZMod 2`:
`X 0 ^ 2` lies in `frobeniusSubalgebra (ZMod 2) (Fin 2) 2`, whereas `X 0` does not. -/
theorem frobeniusSubalgebra_witness_zmod_two :
    (X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ∈ frobeniusSubalgebra (ZMod 2) (Fin 2) 2 ∧
      (X 0 : MvPolynomial (Fin 2) (ZMod 2)) ∉ frobeniusSubalgebra (ZMod 2) (Fin 2) 2 := by
  refine ⟨⟨X 0, by simp⟩, fun hmem ↦ ?_⟩
  have hp0 := pderiv_eq_zero_of_mem_frobeniusSubalgebra hmem 0
  simp at hp0

/-- Exact two-form witness over `ZMod 2` in two variables: `ω 0 1 = 1 = pderiv 0 (X 0) -
pderiv 1 0` is closed with vanishing Frobenius representative `c = 0`. -/
theorem closedTwoForm_exact_witness_zmod_two :
    ∃ (ω : Fin 2 → Fin 2 → MvPolynomial (Fin 2) (ZMod 2))
      (v : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)),
      (∀ i, ω i i = 0) ∧
      (∀ i j, ω i j + ω j i = 0) ∧
      (∀ i j l, pderiv l (ω i j) + pderiv i (ω j l) + pderiv j (ω l i) = 0) ∧
      (∀ i j, ω i j = pderiv i (v j) - pderiv j (v i)) ∧
      ω 0 1 = 1 ∧ ω 0 1 ≠ 0 := by
  let ω : Fin 2 → Fin 2 → MvPolynomial (Fin 2) (ZMod 2) := fun i j ↦ if i = j then 0 else 1
  let v : Fin 2 → MvPolynomial (Fin 2) (ZMod 2) := fun j ↦ if j = 0 then 0 else X 0
  refine ⟨ω, v, fun i ↦ by simp [ω], ?_, ?_, ?_, by simp [ω], by simp [ω]⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [ω, CharTwo.add_self_eq_zero]
  · intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [ω]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [ω, v, CharTwo.neg_eq]

/-- Closed non-exact two-form witness over `ZMod 2` in two variables: `ω 0 1 = X 0 * X 1` is
alternating and closed, has Frobenius representative `c 0 1 = 1 ≠ 0`, and cannot be written as
`pderiv 0 (v 1) - pderiv 1 (v 0)`. -/
theorem closedTwoForm_nonexact_witness_zmod_two :
    ∃ (ω : Fin 2 → Fin 2 → MvPolynomial (Fin 2) (ZMod 2)),
      (∀ i, ω i i = 0) ∧
      (∀ i j, ω i j + ω j i = 0) ∧
      (∀ i j l, pderiv l (ω i j) + pderiv i (ω j l) + pderiv j (ω l i) = 0) ∧
      ω 0 1 = X 0 * X 1 ∧
      ¬ ∃ v : Fin 2 → MvPolynomial (Fin 2) (ZMod 2),
          ∀ i j, ω i j = pderiv i (v j) - pderiv j (v i) := by
  let ω : Fin 2 → Fin 2 → MvPolynomial (Fin 2) (ZMod 2) :=
    fun i j ↦ if i = j then 0 else X 0 * X 1
  refine ⟨ω, fun i ↦ by simp [ω], ?_, ?_, by simp [ω], ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [ω, CharTwo.add_self_eq_zero]
  · intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [ω, CharTwo.add_self_eq_zero]
  · rintro ⟨v, hv⟩
    have h01 : ω 0 1 = pderiv 0 (v 1) - pderiv 1 (v 0) +
        (0 : MvPolynomial (Fin 2) (ZMod 2)) * X 0 ^ (2 - 1) * X 1 ^ (2 - 1) := by
      simpa using hv 0 1
    have hzero := eq_frobenius_of_pderiv_sub_add_frobenius_mul_X_pow_pred 2
      (by decide : (0 : Fin 2) ≠ 1) (Subalgebra.zero_mem _) h01
    have h1 : ω 0 1 = pderiv 0 (0 : MvPolynomial (Fin 2) (ZMod 2)) - pderiv 1 0 +
        (1 : MvPolynomial (Fin 2) (ZMod 2)) * X 0 ^ (2 - 1) * X 1 ^ (2 - 1) := by simp [ω]
    have hone := eq_frobenius_of_pderiv_sub_add_frobenius_mul_X_pow_pred 2
      (by decide : (0 : Fin 2) ≠ 1) (Subalgebra.one_mem _) h1
    rw [hone] at hzero
    exact one_ne_zero hzero

/-- Non-closed alternating two-form witness over `ZMod 2` in three variables: `ω 0 1 = ω 1 0 = X 2`
(and `0` elsewhere) is alternating, yet `pderiv 2 (ω 0 1) + pderiv 0 (ω 1 2) + pderiv 1 (ω 2 0) =
1 ≠ 0`. -/
theorem closedTwoForm_nonclosed_witness_zmod_two :
    ∃ (ω : Fin 3 → Fin 3 → MvPolynomial (Fin 3) (ZMod 2)),
      (∀ i, ω i i = 0) ∧
      (∀ i j, ω i j + ω j i = 0) ∧
      pderiv 2 (ω 0 1) + pderiv 0 (ω 1 2) + pderiv 1 (ω 2 0) = 1 ∧
      ¬ ∀ i j l, pderiv l (ω i j) + pderiv i (ω j l) + pderiv j (ω l i) = 0 := by
  let ω : Fin 3 → Fin 3 → MvPolynomial (Fin 3) (ZMod 2) :=
    fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then X 2 else 0
  refine ⟨ω, fun i ↦ by fin_cases i <;> simp [ω], ?_, by simp [ω], fun h ↦ ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [ω, CharTwo.add_self_eq_zero]
  · have h0 := h 0 1 2; simp [ω] at h0

end Witnesses

end MvPolynomial
