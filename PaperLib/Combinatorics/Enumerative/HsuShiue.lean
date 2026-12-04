module

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Riordan.Sheffer
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Hsu–Shiue Generalized Stirling Numbers, Exponential Riordan Duality, and Umbral Specializations

This module develops the three-parameter generalized Stirling numbers $S(n, k; A, B, r)$ of Hsu
and Shiue (*Adv. in Appl. Math.* 20 (1998), 366–384), Corcino's finite-difference summation
formula (*Ars Combin.* 60 (2001), 273–286), the exponential Riordan group realization and duality
involution $(A, B, r) \leftrightarrow (B, A, -r)$ (Mansour and Schork, *Commutation Relations,
Normal Ordering, and Stirling Numbers*, CRC Press, 2016; Roman, *The Umbral Calculus*, Academic
Press, 1984), the first-order linear bivariate PDE characterization of their exponential
generating series, and specializations to classical Stirling numbers, binomial-Pochhammer
coefficients, and Laguerre polynomials. All results are proved under standard Lean axioms.

## Main declarations

- `HsuShiue.stirling`, `HsuShiue.stirlingInt`, `HsuShiue.poly`, `HsuShiue.poly_succ`:
  generalized Stirling numbers $S(n, k; A, B, r)$ over any commutative ring, integer-indexed
  extension and unified recurrence, and row polynomials $P_n(y; A, B, r)$.
- `HsuShiue.degenerateDescPochhammer_comp_add_eq_sum`,
  `HsuShiue.degenerateDescFactorial_add_eq_sum`, `HsuShiue.pow_mul_factorial_mul_stirling`,
  `HsuShiue.stirling_eq_sum_of_isUnit`, `HsuShiue.stirling_eq_sum_of_ne_zero`: degenerate
  falling-factorial basis connection and Corcino's explicit summation formula in
  cleared-denominator, unit, and characteristic-zero field forms.
- `HsuShiue.dSeries`, `HsuShiue.hSeries`, `HsuShiue.one_add_C_mul_hSeries_eq_dSeries`,
  `HsuShiue.one_add_C_mul_X_mul_derivative_dSeries`,
  `HsuShiue.one_add_C_mul_X_mul_derivative_hSeries`, `HsuShiue.dSeries_eq_oneAddPow_of_isUnit`,
  `HsuShiue.hSeries_eq_oneAddPow_of_isUnit`: multiplier and delta formal power series, linear
  ODEs, and binomial-power / exponential / logarithmic closed forms.
- `HsuShiue.expRiordanArray`, `HsuShiue.entry_expRiordanArray`,
  `HsuShiue.rowPoly_expRiordanArray`, `HsuShiue.hSeries_subst_hSeries`,
  `HsuShiue.dSeries_subst_hSeries_mul`, `HsuShiue.inv_expRiordanArray`,
  `HsuShiue.inv_rowPoly_expRiordanArray`, `HsuShiue.poly_eq_shefferSeq`,
  `HsuShiue.isShefferSequence_poly`, `HsuShiue.sum_stirling_mul_stirling_dual`: exponential
  Riordan realization, compositional duality, group inversion, canonical Sheffer realization, and
  orthogonality.
- `HsuShiue.egfSeries`, `HsuShiue.egf_poly`, `HsuShiue.IsHsuShiuePdeSolution`,
  `HsuShiue.isHsuShiuePdeSolution_egfSeries`, `HsuShiue.eq_egfSeries_of_isHsuShiuePdeSolution`,
  `HsuShiue.hsuShiue_egf_pde_recurrence_tfae`: bivariate EGF, closed forms, first-order linear PDE
  uniqueness, and multi-way equivalence with the triangular recurrence.
- `HsuShiue.stirling_neg`, `HsuShiue.poly_neg`, `HsuShiue.stirling_zero_mid_zero`,
  `HsuShiue.stirling_one_zero_zero`, `HsuShiue.stirling_zero_one_zero`,
  `HsuShiue.stirling_zero_one_one`, `HsuShiue.stirling_self_stride`,
  `HsuShiue.stirling_neg_stride`, `HsuShiue.stirling_neg_one_one_one`,
  `HsuShiue.poly_neg_one_one_one`, `HsuShiue.poly_one_neg_one_neg_one`: parameter symmetries and
  specializations to classical Stirling numbers and Laguerre polynomials.
-/

public section

open PaperLib.Polynomial

open scoped Finset Polynomial PowerSeries

namespace HsuShiue

/-! ### Generalized Stirling numbers, integer extension, and row polynomials -/

section Helpers

private lemma coeff_sum_poly {S ι : Type*} [Semiring S] (s : Finset ι) (f : ι → S[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff S m) f s

private lemma mul_degenerateDescFactorial_sub {S : Type*} [CommRing S] (A x : S) (m : ℕ) :
    x * degenerateDescFactorial A (x - A) m = degenerateDescFactorial A x (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ A x (m + 1), ← mul_assoc, ih]
    push_cast
    ring

private lemma choose_succ_mul_sub {k j : ℕ} (hj : j ≤ k + 1) :
    (k + 1).choose j * (k + 1 - j) = (k + 1) * k.choose j := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp
  · have hle : j ≤ k := Nat.lt_succ_iff.mp hlt
    have hsub : k + 1 - j = k - j + 1 := by omega
    rw [← Nat.choose_symm hj, hsub, ← Nat.add_one_mul_choose_eq k (k - j), Nat.choose_symm hle]

private lemma unit_inv_mul {S : Type*} [CommRing S] {u : S} (hu : IsUnit u) :
    (↑(hu.unit⁻¹) : S) * u = 1 := by
  simp

private lemma neg_X_pow {S : Type*} [CommRing S] (k : ℕ) :
    (-Polynomial.X : S[X]) ^ k = Polynomial.C ((-1 : S) ^ k) * Polynomial.X ^ k := by
  rw [show (-Polynomial.X : S[X]) = Polynomial.C (-1 : S) * Polynomial.X by simp,
    mul_pow, ← map_pow Polynomial.C]

private lemma constantCoeff_subst_of_zero {S : Type*} [CommRing S] (f : S⟦X⟧) {g : S⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff (f.subst g) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst_eq_sum_range f hg 0, Finset.sum_range_one]
  simp

private lemma subst_C_ps {S : Type*} [CommRing S] (c : S) (g : S⟦X⟧) :
    (PowerSeries.C c).subst g = PowerSeries.C c := by
  rw [PowerSeries.subst_C]
  rfl

private lemma derivative_mul_ps {S : Type*} [CommRing S] (F G : S⟦X⟧) :
    d⁄dX (F * G) = d⁄dX F * G + F * d⁄dX G := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm G]

private lemma map_C_derivative {S : Type*} [CommRing S] (f : S⟦X⟧) :
    PowerSeries.map Polynomial.C (d⁄dX f) = d⁄dX (PowerSeries.map Polynomial.C f) := by
  ext n k
  simp [PowerSeries.coeff_derivative]

private lemma polyDeriv_map_C {S : Type*} [CommRing S] (u : S⟦X⟧) :
    PowerSeries.polyDeriv (PowerSeries.map Polynomial.C u) = 0 := by
  ext n k
  rw [PowerSeries.coeff_polyDeriv, PowerSeries.coeff_map, Polynomial.derivative_C, map_zero]

end Helpers

section CommRing

variable {R : Type*} [CommRing R]

/-- The Hsu–Shiue generalized Stirling number $S(n, k; A, B, r) \in R$ over a commutative ring
$R$, defined recursively by $S(0, 0) = 1$, $S(0, k + 1) = 0$, $S(n + 1, 0) = (-n A + r) S(n, 0)$,
and $S(n + 1, k + 1) = (-n A + (k + 1) B + r) S(n, k + 1) + S(n, k)$. -/
def stirling (A B r : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (-A * (n : R) + r) * stirling A B r n 0
  | n + 1, k + 1 =>
    (-A * (n : R) + B * ((k + 1 : ℕ) : R) + r) * stirling A B r n (k + 1) +
      stirling A B r n k

/-- Pattern-matching characterization of `HsuShiue.stirling`. -/
theorem stirling_def (A B r : R) (n k : ℕ) :
    stirling A B r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (-A * (n : R) + r) * stirling A B r n 0
      | n + 1, k + 1 =>
        (-A * (n : R) + B * ((k + 1 : ℕ) : R) + r) * stirling A B r n (k + 1) +
          stirling A B r n k := by
  cases n <;> cases k <;> rfl

/-- Base value $S(0, 0; A, B, r) = 1$ (specializing `stirling_self`). -/
@[grind =] theorem stirling_zero_zero (A B r : R) : stirling A B r 0 0 = 1 := by rfl

/-- Upper-row boundary vanishing $S(0, k + 1; A, B, r) = 0$. -/
@[simp, grind =] theorem stirling_zero_succ (A B r : R) (k : ℕ) :
    stirling A B r 0 (k + 1) = 0 := by rfl

/-- Zeroth-column recurrence $S(n + 1, 0; A, B, r) = (-n A + r) S(n, 0; A, B, r)$. -/
@[simp, grind =] theorem stirling_succ_zero (A B r : R) (n : ℕ) :
    stirling A B r (n + 1) 0 = (-A * (n : R) + r) * stirling A B r n 0 := by rfl

/-- Triangular recurrence
$S(n + 1, k + 1; A, B, r) = (-n A + (k + 1) B + r) S(n, k + 1; A, B, r) + S(n, k; A, B, r)$. -/
@[simp, grind =] theorem stirling_succ_succ (A B r : R) (n k : ℕ) :
    stirling A B r (n + 1) (k + 1) =
      (-A * (n : R) + B * ((k + 1 : ℕ) : R) + r) * stirling A B r n (k + 1) +
        stirling A B r n k := by rfl

/-- Generalized Stirling numbers are lower triangular: $S(n, k; A, B, r) = 0$ for $n < k$. -/
theorem stirling_eq_zero_of_lt (A B r : R) {n k : ℕ} (h : n < k) :
    stirling A B r n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [stirling_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- Main-diagonal evaluation $S(n, n; A, B, r) = 1$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem stirling_self (A B r : R) (n : ℕ) : stirling A B r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stirling_succ_succ, stirling_eq_zero_of_lt A B r (Nat.lt_succ_self n), ih, mul_zero,
      zero_add]

/-- Zeroth-column closed form $S(n, 0; A, B, r) = (r)_{n, A}$. -/
theorem stirling_zero_right (A B r : R) (n : ℕ) :
    stirling A B r n 0 = degenerateDescFactorial A r n := by
  induction n with
  | zero => simp
  | succ n ih => rw [stirling_succ_zero, ih, degenerateDescFactorial_succ]; ring

/-- Ring homomorphisms preserve Hsu–Shiue generalized Stirling numbers. -/
theorem map_stirling {S : Type*} [CommRing S] (f : R →+* S) (A B r : R) (n k : ℕ) :
    f (stirling A B r n k) = stirling (f A) (f B) (f r) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [ih]

/-- Integer-indexed extension of `HsuShiue.stirling`, vanishing outside $0 \le n$ and
$0 \le k$. -/
def stirlingInt (A B r : R) (n k : ℤ) : R :=
  if 0 ≤ n ∧ 0 ≤ k then stirling A B r n.toNat k.toNat else 0

/-- Definitional unfolding of `HsuShiue.stirlingInt`. -/
theorem stirlingInt_def (A B r : R) (n k : ℤ) :
    stirlingInt A B r n k = if 0 ≤ n ∧ 0 ≤ k then stirling A B r n.toNat k.toNat else 0 := by rfl

/-- Natural-number casts evaluate `stirlingInt` to `stirling`. -/
@[simp, grind =] theorem stirlingInt_natCast (A B r : R) (n k : ℕ) :
    stirlingInt A B r (n : ℤ) (k : ℤ) = stirling A B r n k := by simp [stirlingInt_def]

/-- Base value $S_{\mathbb{Z}}(0, 0; A, B, r) = 1$. -/
@[simp, grind =] theorem stirlingInt_zero_zero (A B r : R) : stirlingInt A B r 0 0 = 1 := by
  simp [stirlingInt_def]

/-- Support vanishing: $S_{\mathbb{Z}}(n, k; A, B, r) = 0$ whenever $k < 0$ or $n < k$. -/
theorem stirlingInt_eq_zero_of_neg_or_gt (A B r : R) {n k : ℤ} (h : k < 0 ∨ n < k) :
    stirlingInt A B r n k = 0 := by
  rw [stirlingInt_def]
  split_ifs with hnk
  · rcases h with hk | hlt
    · omega
    · exact stirling_eq_zero_of_lt A B r (by omega)
  · rfl

/-- Unified integer-indexed recurrence valid for all $n \ge 0$ and all $k \in \mathbb{Z}$
(simultaneously encoding negative-$k$ vanishing, the $k = -1$ zeroth-column recurrence, and the
interior triangular recurrence). -/
theorem stirlingInt_succ_succ (A B r : R) {n : ℤ} (hn : 0 ≤ n) (k : ℤ) :
    stirlingInt A B r (n + 1) (k + 1) =
      (-A * (n : R) + B * ((k + 1 : ℤ) : R) + r) * stirlingInt A B r n (k + 1) +
        stirlingInt A B r n k := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rcases lt_trichotomy k (-1) with hlt | rfl | hgt
  · rw [stirlingInt_eq_zero_of_neg_or_gt A B r (Or.inl (by omega)),
      stirlingInt_eq_zero_of_neg_or_gt A B r (Or.inl (by omega)),
      stirlingInt_eq_zero_of_neg_or_gt A B r (Or.inl (by omega)), mul_zero, add_zero]
  · simp only [neg_add_cancel, Int.cast_zero, mul_zero, add_zero, Int.cast_natCast]
    have h1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
    have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
    rw [h1, h0, stirlingInt_natCast, stirlingInt_natCast,
      stirlingInt_eq_zero_of_neg_or_gt A B r (Or.inl (by omega)), add_zero, stirling_succ_zero]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have hm1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hj1 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hm1, hj1, stirlingInt_natCast, stirlingInt_natCast, stirlingInt_natCast]
    simp [stirling_succ_succ]

/-- The $n$-th Hsu–Shiue row polynomial
$P_n(y; A, B, r) = \sum_{k=0}^n S(n, k; A, B, r) y^k \in R[y]$. -/
noncomputable def poly (A B r : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (stirling A B r n k) * Polynomial.X ^ k

/-- Definitional unfolding of `HsuShiue.poly`. -/
theorem poly_def (A B r : R) (n : ℕ) :
    poly A B r n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (stirling A B r n k) * Polynomial.X ^ k := by rfl

/-- Coefficient extraction $[y^k] P_n(y; A, B, r) = S(n, k; A, B, r)$ for all
$n, k \in \mathbb{N}$. -/
@[simp, grind =] theorem coeff_poly (A B r : R) (n k : ℕ) :
    (poly A B r n).coeff k = stirling A B r n k := by
  rw [poly_def, coeff_sum_poly]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases le_or_gt k n with hle | hgt
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) k,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun _ ↦ by
      have := Finset.mem_range.mp hj; omega, stirling_eq_zero_of_lt A B r hgt]

/-- Zeroth Hsu–Shiue row polynomial $P_0(y; A, B, r) = 1$. -/
@[simp] theorem poly_zero (A B r : R) : poly A B r 0 = 1 := by
  rw [poly_def, Finset.sum_range_one]; simp

/-- First Hsu–Shiue row polynomial $P_1(y; A, B, r) = y + r$. -/
theorem poly_one (A B r : R) : poly A B r 1 = Polynomial.X + Polynomial.C r := by
  rw [poly_def, Finset.sum_range_succ, Finset.sum_range_one]; simp; ring

/-- Over a nontrivial commutative ring, `poly A B r n` has exact degree $n$. -/
theorem natDegree_poly [Nontrivial R] (A B r : R) (n : ℕ) :
    (poly A B r n).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_poly, stirling_eq_zero_of_lt A B r hk]
  · rw [coeff_poly, stirling_self]; exact one_ne_zero

/-- Every Hsu–Shiue row polynomial $P_n(y; A, B, r)$ is monic. -/
theorem monic_poly (A B r : R) (n : ℕ) : (poly A B r n).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_poly, coeff_poly, stirling_self]

/-- Differential-shift recurrence
$P_{n+1}(y) = (y - n A + r) P_n(y) + B y P_n'(y)$ of the Hsu–Shiue row polynomials. -/
theorem poly_succ (A B r : R) (n : ℕ) :
    poly A B r (n + 1) =
      (Polynomial.X + Polynomial.C (-A * (n : R) + r)) * poly A B r n +
        Polynomial.C B * Polynomial.X * Polynomial.derivative (poly A B r n) := by
  ext k
  cases k with
  | zero => simp [mul_assoc, add_mul]
  | succ k =>
    simp only [coeff_poly, stirling_succ_succ, Polynomial.coeff_add, add_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_derivative,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Ring homomorphisms commute with `HsuShiue.poly`. -/
theorem map_poly {S : Type*} [CommRing S] (f : R →+* S) (A B r : R) (n : ℕ) :
    (poly A B r n).map f = poly (f A) (f B) (f r) n := by ext k; simp [map_stirling]

/-! ### Degenerate falling-factorial connection and Corcino's summation formula -/

/-- **Polynomial falling-factorial connection identity**:
$(X + r)_{n, A} = \sum_{k=0}^n S(n, k; A, B, r)\, (X)_{k, B}$ in $R[X]$. -/
theorem degenerateDescPochhammer_comp_add_eq_sum (A B r : R) (n : ℕ) :
    (degenerateDescPochhammer R A n).comp (Polynomial.X + Polynomial.C r) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (stirling A B r n k) * degenerateDescPochhammer R B k := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P : ℕ → R[X] := degenerateDescPochhammer R B
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        Polynomial.C (stirling A B r n k) * P k *
            (Polynomial.X + Polynomial.C r - Polynomial.C ((n : R) * A)) =
          Polynomial.C (stirling A B r n k) * P (k + 1) +
            Polynomial.C ((-A * (n : R) + B * (k : R) + r) * stirling A B r n k) * P k :=
      fun k _ ↦ by
        dsimp only [P]
        rw [degenerateDescPochhammer_succ B k]
        simp only [map_mul, map_add, map_neg]
        ring
    rw [degenerateDescPochhammer_succ, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, ih, Finset.sum_mul]
    change ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (stirling A B r n k) * P k *
          (Polynomial.X + Polynomial.C r - Polynomial.C ((n : R) * A)) =
      ∑ k ∈ Finset.range (n + 2), Polynomial.C (stirling A B r (n + 1) k) * P k
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((-A * (n : R) + B * (k : R) + r) * stirling A B r n k) * P k =
          Polynomial.C (stirling A B r (n + 1) 0) * P 0 +
            ∑ k ∈ Finset.range (n + 1),
              Polynomial.C
                ((-A * (n : R) + B * ((k + 1 : ℕ) : R) + r) * stirling A B r n (k + 1)) *
                P (k + 1) := by
      have htop :
          Polynomial.C
              ((-A * (n : R) + B * ((n + 1 : ℕ) : R) + r) * stirling A B r n (n + 1)) *
            P (n + 1) = 0 := by
        rw [stirling_eq_zero_of_lt A B r (Nat.lt_succ_self n), mul_zero, map_zero, zero_mul]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ (n + 1), stirling_succ_zero,
        Nat.cast_zero, mul_zero, add_zero, add_comm]
    rw [hshift, ← add_assoc, add_comm _ (Polynomial.C (stirling A B r (n + 1) 0) * P 0),
      add_assoc, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1), add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [stirling_succ_succ, map_add]
      ring

/-- **Falling-factorial connection identity**:
$(x + r)_{n, A} = \sum_{k=0}^n S(n, k; A, B, r)\, (x)_{k, B}$ over any commutative ring $R$. -/
theorem degenerateDescFactorial_add_eq_sum (A B r x : R) (n : ℕ) :
    degenerateDescFactorial A (x + r) n =
      ∑ k ∈ Finset.range (n + 1), stirling A B r n k * degenerateDescFactorial B x k := by
  have h := congrArg (Polynomial.eval x) (degenerateDescPochhammer_comp_add_eq_sum A B r n)
  simpa [Polynomial.eval_comp, Polynomial.eval_finsetSum] using h

/-- **Cleared-denominator Corcino formula**:
$B^k k!\, S(n, k; A, B, r) = \sum_{j=0}^k (-1)^{k - j} \binom{k}{j} (B j + r)_{n, A}$
over any commutative ring $R$. -/
theorem pow_mul_factorial_mul_stirling (A B r : R) (n k : ℕ) :
    B ^ k * (k.factorial : R) * stirling A B r n k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - j) * (k.choose j : R) *
          degenerateDescFactorial A (B * (j : R) + r) n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [stirling_zero_succ, mul_zero, degenerateDescFactorial_zero, mul_one]
      have hbin : (1 + (-1 : R)) ^ (k + 1) = 0 := by simp
      rw [add_pow] at hbin
      symm
      simpa only [one_pow, one_mul, mul_comm ((-1 : R) ^ _)] using hbin
  | succ n ih =>
    cases k with
    | zero =>
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul, stirling_zero_right,
        Finset.sum_range_one]
      simp
    | succ k =>
      have hstep : ∀ j ∈ Finset.range (k + 2),
          (-1 : R) ^ (k + 1 - j) * ((k + 1).choose j : R) *
              degenerateDescFactorial A (B * (j : R) + r) (n + 1) =
            (-A * (n : R) + B * ((k + 1 : ℕ) : R) + r) *
                ((-1 : R) ^ (k + 1 - j) * ((k + 1).choose j : R) *
                  degenerateDescFactorial A (B * (j : R) + r) n) +
              (-1 : R) ^ (k + 1 - j) * (-B) *
                (((k + 1).choose j * (k + 1 - j) : ℕ) : R) *
                degenerateDescFactorial A (B * (j : R) + r) n := fun j hj ↦ by
        have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : ((k + 1 - j : ℕ) : R) = ((k + 1 : ℕ) : R) - (j : R) :=
          Nat.cast_sub hjle
        rw [degenerateDescFactorial_succ, Nat.cast_mul, hsub]
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← ih (k + 1)]
      have hsecond :
          (∑ j ∈ Finset.range (k + 2),
              (-1 : R) ^ (k + 1 - j) * (-B) *
                (((k + 1).choose j * (k + 1 - j) : ℕ) : R) *
                degenerateDescFactorial A (B * (j : R) + r) n) =
            B * ((k + 1 : ℕ) : R) *
              ∑ j ∈ Finset.range (k + 1),
                (-1 : R) ^ (k - j) * (k.choose j : R) *
                  degenerateDescFactorial A (B * (j : R) + r) n := by
        rw [Finset.sum_range_succ _ (k + 1)]
        have htop :
            (-1 : R) ^ (k + 1 - (k + 1)) * (-B) *
              (((k + 1).choose (k + 1) * (k + 1 - (k + 1)) : ℕ) : R) *
              degenerateDescFactorial A (B * ((k + 1 : ℕ) : R) + r) n = 0 := by simp
        rw [htop, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hch := choose_succ_mul_sub (Nat.le_succ_of_le hjle)
        have hpow : (-1 : R) ^ (k + 1 - j) = -((-1 : R) ^ (k - j)) := by
          rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
          ring
        rw [hch, hpow, Nat.cast_mul]
        ring
      rw [hsecond, ← ih k, stirling_succ_succ, Nat.factorial_succ, pow_succ, Nat.cast_mul]
      ring

end CommRing

section CorcinoDivided

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Corcino's explicit summation formula** when $B \in R^\times$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
theorem stirling_eq_sum_of_isUnit {B : R} (hB : IsUnit B) (A r : R) (n k : ℕ) :
    stirling A B r n k =
      (↑(hB.unit⁻¹) : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ (k - j) * (k.choose j : R) *
            degenerateDescFactorial A (B * (j : R) + r) n := by
  have hBpow : (↑(hB.unit⁻¹) : R) ^ k * B ^ k = 1 := by rw [← mul_pow, unit_inv_mul hB, one_pow]
  have hfac : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) = 1 := by
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, one_div_mul_cancel hkf, map_one]
  rw [← pow_mul_factorial_mul_stirling A B r n k]
  calc
    stirling A B r n k
      = ((↑(hB.unit⁻¹) : R) ^ k * B ^ k) *
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) *
          stirling A B r n k := by rw [hBpow, hfac, one_mul, one_mul]
    _ = (↑(hB.unit⁻¹) : R) ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          (B ^ k * (k.factorial : R) * stirling A B r n k) := by ring

end CorcinoDivided

/-- **Corcino's explicit summation formula over a field of characteristic zero** when
$B \ne 0$. -/
theorem stirling_eq_sum_of_ne_zero {K : Type*} [Field K] [CharZero K] {B : K} (hB : B ≠ 0)
    (A r : K) (n k : ℕ) :
    stirling A B r n k =
      (∑ j ∈ Finset.range (k + 1),
        (-1 : K) ^ (k - j) * (k.choose j : K) *
          degenerateDescFactorial A (B * (j : K) + r) n) /
        (B ^ k * (k.factorial : K)) := by
  have hne : B ^ k * (k.factorial : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k hB) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [eq_div_iff hne, mul_comm, pow_mul_factorial_mul_stirling]

/-! ### Hsu–Shiue power series, exponential Riordan array, duality, and PDE equivalence -/

section PowerSeriesCalculus

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The Hsu–Shiue multiplier series
$d_{A, r}(X) = \sum_{n=0}^\infty (r)_{n, A} \frac{X^n}{n!} \in R\llbracket X \rrbracket$,
representing $(1 + A X)^{r / A}$ without division by $A$. -/
noncomputable def dSeries (A r : R) : R⟦X⟧ :=
  PowerSeries.egf fun n ↦ degenerateDescFactorial A r n

/-- Definitional unfolding of `HsuShiue.dSeries`. -/
theorem dSeries_def (A r : R) :
    dSeries A r = PowerSeries.egf fun n ↦ degenerateDescFactorial A r n := by rfl

/-- The Hsu–Shiue delta series
$h_{A, B}(X) = \sum_{m=0}^\infty (B - A)_{m, A} \frac{X^{m+1}}{(m + 1)!} \in
R\llbracket X \rrbracket$, representing $\frac{(1 + A X)^{B / A} - 1}{B}$ without division by $A$
or $B$. -/
noncomputable def hSeries (A B : R) : R⟦X⟧ :=
  PowerSeries.egf fun n ↦
    match n with
    | 0 => 0
    | m + 1 => degenerateDescFactorial A (B - A) m

/-- Definitional unfolding of `HsuShiue.hSeries`. -/
theorem hSeries_def (A B : R) :
    hSeries A B =
      PowerSeries.egf fun n ↦
        match n with
        | 0 => 0
        | m + 1 => degenerateDescFactorial A (B - A) m := by rfl

/-- Constant term $d_{A, r}(0) = 1$. -/
@[simp, grind =]
theorem constantCoeff_dSeries (A r : R) : PowerSeries.constantCoeff (dSeries A r) = 1 := by
  simp [dSeries_def]

/-- Linear coefficient $[X^1] d_{A, r}(X) = r$. -/
theorem coeff_one_dSeries (A r : R) : PowerSeries.coeff 1 (dSeries A r) = r := by
  simp [dSeries_def]

/-- Vanishing constant term $h_{A, B}(0) = 0$. -/
@[simp, grind =]
theorem constantCoeff_hSeries (A B : R) : PowerSeries.constantCoeff (hSeries A B) = 0 := by
  simp [hSeries_def]

/-- Formal substitutability of `hSeries A B`. -/
theorem hasSubst_hSeries (A B : R) : PowerSeries.HasSubst (hSeries A B) :=
  .of_constantCoeff_zero' (constantCoeff_hSeries A B)

/-- Unit linear coefficient $[X^1] h_{A, B}(X) = 1$. -/
@[simp, grind =]
theorem coeff_one_hSeries (A B : R) : PowerSeries.coeff 1 (hSeries A B) = 1 := by
  simp [hSeries_def]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `dSeries`. -/
@[simp]
theorem map_dSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (A r : R) :
    PowerSeries.map f (dSeries A r) = dSeries (f A) (f r) := by
  ext n
  simp [dSeries_def, RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `hSeries`. -/
@[simp]
theorem map_hSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (A B : R) :
    PowerSeries.map f (hSeries A B) = hSeries (f A) (f B) := by
  ext n
  cases n with
  | zero => simp [hSeries_def]
  | succ m => simp [hSeries_def, RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial]

/-- Identification of `HsuShiue.dSeries` with the formal degenerate exponential series
`PowerSeries.degExp`. -/
theorem dSeries_eq_degExp (A r : R) : dSeries A r = PowerSeries.degExp A r := by
  ext n
  simp [dSeries_def, Algebra.smul_def, one_div]

/-- Addition law $d_{A, r_1 + r_2}(X) = d_{A, r_1}(X)\, d_{A, r_2}(X)$. -/
theorem dSeries_add (A r₁ r₂ : R) : dSeries A (r₁ + r₂) = dSeries A r₁ * dSeries A r₂ := by
  rw [dSeries_eq_degExp, dSeries_eq_degExp, dSeries_eq_degExp, PowerSeries.degExp_add]

/-- Evaluation $d_{A, 0}(X) = 1$. -/
@[simp]
theorem dSeries_zero_right (A : R) : dSeries A 0 = 1 := by
  rw [dSeries_eq_degExp, PowerSeries.degExp_zero_right]

/-- Multiplicative inverse law $d_{A, r}(X)\, d_{A, -r}(X) = 1$. -/
theorem dSeries_mul_neg (A r : R) : dSeries A r * dSeries A (-r) = 1 := by
  rw [← dSeries_add, add_neg_cancel, dSeries_zero_right]

/-- Diagonal evaluation $d_{A, A}(X) = 1 + A X$. -/
theorem dSeries_self (A : R) : dSeries A A = 1 + PowerSeries.C A * PowerSeries.X := by
  ext n
  rcases n with _ | (_ | m)
  · simp [dSeries_def]
  · simp [dSeries_def]
  · have hzero : degenerateDescFactorial A A (m + 2) = 0 := by
      have hmem : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
      rw [degenerateDescFactorial_def, Finset.prod_eq_zero hmem]
      simp
    simp [dSeries_def, hzero]

/-- Formal derivative identity $h_{A, B}'(X) = d_{A, B - A}(X)$. -/
theorem derivative_hSeries (A B : R) : d⁄dX (hSeries A B) = dSeries A (B - A) := by
  rw [hSeries_def, PowerSeries.derivative_egf, dSeries_def]

/-- Division-free bridge $1 + B\, h_{A, B}(X) = d_{A, B}(X)$ valid for all $A, B \in R$. -/
theorem one_add_C_mul_hSeries_eq_dSeries (A B : R) :
    1 + PowerSeries.C B * hSeries A B = dSeries A B := by
  ext n
  cases n with
  | zero => simp [hSeries_def, dSeries_def]
  | succ m =>
    simp only [map_add, PowerSeries.coeff_one, reduceCtorEq, ↓reduceIte, zero_add,
      PowerSeries.coeff_C_mul, hSeries_def, dSeries_def, PowerSeries.coeff_egf]
    rw [mul_left_comm B, mul_degenerateDescFactorial_sub]

/-- **First-order linear ODE for `dSeries`**:
$(1 + A X) d_{A, r}'(X) = r\, d_{A, r}(X)$. -/
theorem one_add_C_mul_X_mul_derivative_dSeries (A r : R) :
    (1 + PowerSeries.C A * PowerSeries.X) * d⁄dX (dSeries A r) =
      PowerSeries.C r * dSeries A r := by
  rw [dSeries_def, add_mul, one_mul, mul_assoc, PowerSeries.X_mul_derivative_egf,
    PowerSeries.derivative_egf, PowerSeries.C_mul_egf, ← PowerSeries.egf_add,
    PowerSeries.C_mul_egf]
  congr 1
  funext n
  change degenerateDescFactorial A r (n + 1) + A * ((n : R) * degenerateDescFactorial A r n) =
    r * degenerateDescFactorial A r n
  rw [degenerateDescFactorial_succ]
  ring

/-- **First-order linear ODE for `hSeries`**:
$(1 + A X) h_{A, B}'(X) = 1 + B\, h_{A, B}(X)$. -/
theorem one_add_C_mul_X_mul_derivative_hSeries (A B : R) :
    (1 + PowerSeries.C A * PowerSeries.X) * d⁄dX (hSeries A B) =
      1 + PowerSeries.C B * hSeries A B := by
  rw [← dSeries_self, derivative_hSeries, ← dSeries_add, add_sub_cancel,
    one_add_C_mul_hSeries_eq_dSeries]

/-- Closed-form binomial power $d_{A, r}(X) = (1 + A X)^{r A^{-1}}$ when $A \in R^\times$. -/
theorem dSeries_eq_oneAddPow_of_isUnit {A : R} (hA : IsUnit A) (r : R) :
    dSeries A r = PowerSeries.oneAddPow (r * ↑(hA.unit⁻¹)) (PowerSeries.C A * PowerSeries.X) := by
  have hAX : PowerSeries.HasSubst (PowerSeries.C A * (PowerSeries.X : R⟦X⟧)) :=
    .of_constantCoeff_zero' (by simp)
  refine PowerSeries.eq_of_mul_derivative_eq_linear
    (U := 1 + PowerSeries.C A * PowerSeries.X) (P := PowerSeries.C r) (R := 0) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_dSeries, PowerSeries.constantCoeff_oneAddPow _ (by simp)]
  · rw [add_zero]
    exact one_add_C_mul_X_mul_derivative_dSeries A r
  · rw [add_zero, PowerSeries.derivative_oneAddPow _ hAX, derivative_mul_ps,
      PowerSeries.derivative_C, zero_mul, zero_add, PowerSeries.derivative_X, mul_one,
      mul_right_comm, ← map_mul PowerSeries.C, mul_assoc r, unit_inv_mul hA, mul_one]

/-- Degenerate limit $d_{0, r}(X) = \exp(r X)$. -/
@[simp]
theorem dSeries_zero_left (r : R) :
    dSeries 0 r = (PowerSeries.exp R).subst (PowerSeries.C r * PowerSeries.X) := by
  have hrX : PowerSeries.HasSubst (PowerSeries.C r * (PowerSeries.X : R⟦X⟧)) :=
    .of_constantCoeff_zero' (by simp)
  refine PowerSeries.eq_of_mul_derivative_eq_linear
    (U := 1) (P := PowerSeries.C r) (R := 0) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_dSeries, constantCoeff_subst_of_zero _ (by simp),
      PowerSeries.constantCoeff_exp]
  · simpa using one_add_C_mul_X_mul_derivative_dSeries (0 : R) r
  · rw [add_zero, one_mul, PowerSeries.derivative_subst hrX, PowerSeries.derivative_exp,
      derivative_mul_ps, PowerSeries.derivative_C, zero_mul, zero_add, PowerSeries.derivative_X,
      mul_one, mul_comm]

/-- Closed-form binomial power $h_{A, B}(X) = B^{-1}\bigl((1 + A X)^{B A^{-1}} - 1\bigr)$ when
$A, B \in R^\times$. -/
theorem hSeries_eq_oneAddPow_of_isUnit {A B : R} (hA : IsUnit A) (hB : IsUnit B) :
    hSeries A B =
      (↑(hB.unit⁻¹) : R) •
        (PowerSeries.oneAddPow (B * ↑(hA.unit⁻¹)) (PowerSeries.C A * PowerSeries.X) - 1) := by
  have hrel := one_add_C_mul_hSeries_eq_dSeries A B
  rw [dSeries_eq_oneAddPow_of_isUnit hA B] at hrel
  rw [PowerSeries.smul_eq_C_mul, ← hrel, add_sub_cancel_left, ← mul_assoc, ← map_mul,
    unit_inv_mul hB, map_one, one_mul]

/-- Degenerate $A = 0$ closed form $h_{0, B}(X) = B^{-1}(\exp(B X) - 1)$ when $B \in R^\times$. -/
theorem hSeries_zero_left_of_isUnit {B : R} (hB : IsUnit B) :
    hSeries 0 B =
      (↑(hB.unit⁻¹) : R) •
        ((PowerSeries.exp R).subst (PowerSeries.C B * PowerSeries.X) - 1) := by
  have hrel := one_add_C_mul_hSeries_eq_dSeries (0 : R) B
  rw [dSeries_zero_left] at hrel
  rw [PowerSeries.smul_eq_C_mul, ← hrel, add_sub_cancel_left, ← mul_assoc, ← map_mul,
    unit_inv_mul hB, map_one, one_mul]

/-- Degenerate $B = 0$ closed form $h_{A, 0}(X) = A^{-1} \log(1 + A X)$ when $A \in R^\times$. -/
theorem hSeries_zero_right_of_isUnit {A : R} (hA : IsUnit A) :
    hSeries A 0 =
      (↑(hA.unit⁻¹) : R) • (PowerSeries.log R).subst (PowerSeries.C A * PowerSeries.X) := by
  have hAX : PowerSeries.HasSubst (PowerSeries.C A * (PowerSeries.X : R⟦X⟧)) :=
    .of_constantCoeff_zero' (by simp)
  have hlog : (d⁄dX (PowerSeries.log R)).subst (PowerSeries.C A * PowerSeries.X) *
      (1 + PowerSeries.C A * PowerSeries.X) = 1 := by
    have h := congrArg (PowerSeries.subst (PowerSeries.C A * PowerSeries.X))
      (PowerSeries.derivative_log_mul_one_add_X (A := R))
    rwa [PowerSeries.subst_mul hAX, PowerSeries.subst_add hAX, PowerSeries.subst_one,
      PowerSeries.subst_X hAX] at h
  refine PowerSeries.eq_of_mul_derivative_eq_linear
    (U := 1 + PowerSeries.C A * PowerSeries.X) (P := 0) (R := 1) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_hSeries, PowerSeries.constantCoeff_smul,
      constantCoeff_subst_of_zero _ (by simp), PowerSeries.constantCoeff_log, smul_zero]
  · simpa using one_add_C_mul_X_mul_derivative_hSeries A 0
  · rw [zero_mul, zero_add, PowerSeries.smul_eq_C_mul, derivative_mul_ps,
      PowerSeries.derivative_C, zero_mul, zero_add, PowerSeries.derivative_subst hAX,
      derivative_mul_ps, PowerSeries.derivative_C, zero_mul, zero_add, PowerSeries.derivative_X,
      mul_one]
    calc
      (1 + PowerSeries.C A * PowerSeries.X) *
          (PowerSeries.C (↑(hA.unit⁻¹) : R) *
            ((d⁄dX (PowerSeries.log R)).subst (PowerSeries.C A * PowerSeries.X) *
              PowerSeries.C A))
        = (PowerSeries.C (↑(hA.unit⁻¹) : R) * PowerSeries.C A) *
            ((d⁄dX (PowerSeries.log R)).subst (PowerSeries.C A * PowerSeries.X) *
              (1 + PowerSeries.C A * PowerSeries.X)) := by ring
      _ = 1 := by rw [← map_mul, unit_inv_mul hA, map_one, one_mul, hlog]

/-- Double degenerate limit $h_{0, 0}(X) = X$. -/
@[simp]
theorem hSeries_zero_zero : hSeries (0 : R) 0 = PowerSeries.X := by
  ext n
  rcases n with _ | (_ | m) <;> simp [hSeries_def, PowerSeries.coeff_X]

end PowerSeriesCalculus

section FieldClosedForms

/-- Closed-form binomial power $d_{A, r}(X) = (1 + A X)^{r / A}$ over a characteristic-zero field
when $A \ne 0$. -/
theorem dSeries_eq_oneAddPow_of_ne_zero {K : Type*} [Field K] [CharZero K] {A : K} (hA : A ≠ 0)
    (r : K) :
    dSeries A r = PowerSeries.oneAddPow (r / A) (PowerSeries.C A * PowerSeries.X) := by
  have hu : IsUnit A := hA.isUnit
  have hinv : (↑(hu.unit⁻¹) : K) = A⁻¹ :=
    mul_right_cancel₀ hA ((unit_inv_mul hu).trans (inv_mul_cancel₀ hA).symm)
  rw [dSeries_eq_oneAddPow_of_isUnit hu r, hinv, div_eq_mul_inv r A]

/-- Closed-form binomial power $h_{A, B}(X) = B^{-1}((1 + A X)^{B / A} - 1)$ over a
characteristic-zero field when $A \ne 0$ and $B \ne 0$. -/
theorem hSeries_eq_oneAddPow_of_ne_zero {K : Type*} [Field K] [CharZero K] {A B : K}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    hSeries A B =
      (1 / B) • (PowerSeries.oneAddPow (B / A) (PowerSeries.C A * PowerSeries.X) - 1) := by
  have huA : IsUnit A := hA.isUnit
  have huB : IsUnit B := hB.isUnit
  have hinvA : (↑(huA.unit⁻¹) : K) = A⁻¹ :=
    mul_right_cancel₀ hA ((unit_inv_mul huA).trans (inv_mul_cancel₀ hA).symm)
  have hinvB : (↑(huB.unit⁻¹) : K) = 1 / B :=
    mul_right_cancel₀ hB ((unit_inv_mul huB).trans (one_div_mul_cancel hB).symm)
  rw [hSeries_eq_oneAddPow_of_isUnit huA huB, hinvA, hinvB, div_eq_mul_inv B A]

end FieldClosedForms

section PdePredicate

variable {R : Type*} [CommRing R]

/-- First-order linear bivariate PDE problem
$(-A X - 1) \partial_X F + B y \partial_y F + (r + y) F = 0$ with initial condition $F(0, y) = 1$
characterizing the Hsu–Shiue bivariate EGF in $R[y]\llbracket X \rrbracket$. -/
def IsHsuShiuePdeSolution (A B r : R) (F : R[X]⟦X⟧) : Prop :=
  (-PowerSeries.C (Polynomial.C A) * PowerSeries.X - 1) * d⁄dX F +
      PowerSeries.C (Polynomial.C B * Polynomial.X) * PowerSeries.polyDeriv F +
      PowerSeries.C (Polynomial.C r + Polynomial.X) * F = 0 ∧
    PowerSeries.constantCoeff F = 1

/-- Unfolding equivalence for `HsuShiue.IsHsuShiuePdeSolution`. -/
@[simp]
theorem isHsuShiuePdeSolution_iff (A B r : R) (F : R[X]⟦X⟧) :
    IsHsuShiuePdeSolution A B r F ↔
      (-PowerSeries.C (Polynomial.C A) * PowerSeries.X - 1) * d⁄dX F +
          PowerSeries.C (Polynomial.C B * Polynomial.X) * PowerSeries.polyDeriv F +
          PowerSeries.C (Polynomial.C r + Polynomial.X) * F = 0 ∧
        PowerSeries.constantCoeff F = 1 := Iff.rfl

private lemma isHsuShiuePdeSolution_linear_iff (A B r : R) (F : R[X]⟦X⟧) :
    IsHsuShiuePdeSolution A B r F ↔
      (1 + PowerSeries.X * PowerSeries.C (Polynomial.C A)) * d⁄dX F =
          PowerSeries.C (Polynomial.C r + Polynomial.X) * F +
            PowerSeries.C (Polynomial.C B * Polynomial.X) * PowerSeries.polyDeriv F ∧
        PowerSeries.constantCoeff F = 1 := by
  rw [isHsuShiuePdeSolution_iff]
  refine and_congr_left' ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

end PdePredicate

section RiordanDualityAndPde

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The Hsu–Shiue exponential Riordan array `[dSeries A r, hSeries A B]`. -/
noncomputable def expRiordanArray (A B r : R) : Combinatorics.ExpRiordanArray R where
  g := dSeries A r
  f := hSeries A B
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := constantCoeff_hSeries A B
  isUnit_coeff_one_f := by simp

@[simp, grind =]
theorem g_expRiordanArray (A B r : R) : (expRiordanArray A B r).g = dSeries A r := by rfl

@[simp, grind =]
theorem f_expRiordanArray (A B r : R) : (expRiordanArray A B r).f = hSeries A B := by rfl

/-- **Hsu–Shiue compositional duality**: $h_{B, A}(h_{A, B}(X)) = X$ for all $A, B \in R$. -/
theorem hSeries_subst_hSeries (A B : R) :
    (hSeries B A).subst (hSeries A B) = PowerSeries.X := by
  set W := hSeries A B
  have hWs : PowerSeries.HasSubst W := hasSubst_hSeries A B
  have hsubB : (1 + PowerSeries.C B * PowerSeries.X).subst W = 1 + PowerSeries.C B * W := by
    rw [PowerSeries.subst_add hWs, PowerSeries.subst_one, PowerSeries.subst_mul hWs,
      subst_C_ps B W, PowerSeries.subst_X hWs]
  have hsubA : (1 + PowerSeries.C A * hSeries B A).subst W =
      1 + PowerSeries.C A * (hSeries B A).subst W := by
    rw [PowerSeries.subst_add hWs, PowerSeries.subst_one, PowerSeries.subst_mul hWs,
      subst_C_ps A W]
  refine PowerSeries.eq_of_mul_derivative_eq_linear
    (U := 1 + PowerSeries.C A * PowerSeries.X) (P := PowerSeries.C A) (R := 1) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_subst_of_zero _ (constantCoeff_hSeries A B), constantCoeff_hSeries,
      PowerSeries.constantCoeff_X]
  · rw [PowerSeries.derivative_subst hWs, ← mul_assoc,
      mul_comm (1 + PowerSeries.C A * PowerSeries.X), mul_assoc,
      one_add_C_mul_X_mul_derivative_hSeries A B, ← hsubB, ← PowerSeries.subst_mul hWs,
      mul_comm _ (1 + PowerSeries.C B * PowerSeries.X),
      one_add_C_mul_X_mul_derivative_hSeries B A, hsubA, add_comm]
  · rw [PowerSeries.derivative_X, mul_one, add_comm]

/-- **Hsu–Shiue multiplier duality**: $d_{B, -r}(h_{A, B}(X)) \cdot d_{A, r}(X) = 1$ for all
$A, B, r \in R$. -/
theorem dSeries_subst_hSeries_mul (A B r : R) :
    (dSeries B (-r)).subst (hSeries A B) * dSeries A r = 1 := by
  set W := hSeries A B
  have hWs : PowerSeries.HasSubst W := hasSubst_hSeries A B
  have hsubB : (1 + PowerSeries.C B * PowerSeries.X).subst W = 1 + PowerSeries.C B * W := by
    rw [PowerSeries.subst_add hWs, PowerSeries.subst_one, PowerSeries.subst_mul hWs,
      subst_C_ps B W, PowerSeries.subst_X hWs]
  have hdW : (1 + PowerSeries.C A * PowerSeries.X) * d⁄dX ((dSeries B (-r)).subst W) =
      -PowerSeries.C r * (dSeries B (-r)).subst W := by
    rw [PowerSeries.derivative_subst hWs, ← mul_assoc,
      mul_comm (1 + PowerSeries.C A * PowerSeries.X), mul_assoc,
      one_add_C_mul_X_mul_derivative_hSeries A B, ← hsubB, ← PowerSeries.subst_mul hWs,
      mul_comm _ (1 + PowerSeries.C B * PowerSeries.X),
      one_add_C_mul_X_mul_derivative_dSeries B (-r), PowerSeries.subst_mul hWs,
      subst_C_ps (-r) W, map_neg]
  refine PowerSeries.eq_of_mul_derivative_eq_linear
    (U := 1 + PowerSeries.C A * PowerSeries.X) (P := 0) (R := 0) (by simp) ?_ ?_ ?_
  · rw [map_mul, constantCoeff_subst_of_zero _ (constantCoeff_hSeries A B),
      constantCoeff_dSeries, constantCoeff_dSeries, mul_one, map_one]
  · rw [zero_mul, add_zero, derivative_mul_ps, mul_add, ← mul_assoc, hdW,
      mul_left_comm (1 + PowerSeries.C A * PowerSeries.X),
      one_add_C_mul_X_mul_derivative_dSeries A r]
    ring
  · simp

/-- **Riordan group inversion (Hsu–Shiue Duality)**:
`[dSeries A r, hSeries A B]⁻¹ = [dSeries B (-r), hSeries B A]`. -/
@[simp]
theorem inv_expRiordanArray (A B r : R) :
    (expRiordanArray A B r)⁻¹ = expRiordanArray B A (-r) := by
  apply inv_eq_of_mul_eq_one_right
  ext : 1
  · rw [Combinatorics.ExpRiordanArray.mul_g, g_expRiordanArray, g_expRiordanArray,
      f_expRiordanArray, Combinatorics.ExpRiordanArray.one_g, mul_comm,
      dSeries_subst_hSeries_mul]
  · rw [Combinatorics.ExpRiordanArray.mul_f, f_expRiordanArray, f_expRiordanArray,
      Combinatorics.ExpRiordanArray.one_f, hSeries_subst_hSeries]

/-- The bivariate exponential generating series
$d_{A, r}(X) \exp(y\, h_{A, B}(X)) \in R[y]\llbracket X \rrbracket$ of the Hsu–Shiue numbers. -/
noncomputable def egfSeries (A B r : R) : R[X]⟦X⟧ :=
  (expRiordanArray A B r).egfSeries

/-- Definitional unfolding of `HsuShiue.egfSeries`. -/
theorem egfSeries_def (A B r : R) :
    egfSeries A B r = (expRiordanArray A B r).egfSeries := by rfl

/-- Closed-form bivariate EGF
$(1 + A X)^{r A^{-1}} \exp\bigl(B^{-1} y ((1 + A X)^{B A^{-1}} - 1)\bigr)$ when
$A, B \in R^\times$. -/
theorem egfSeries_eq_oneAddPow_mul_exp_of_isUnit {A B : R} (hA : IsUnit A) (hB : IsUnit B)
    (r : R) :
    egfSeries A B r =
      PowerSeries.oneAddPow (Polynomial.C (r * ↑(hA.unit⁻¹)))
          (PowerSeries.C (Polynomial.C A) * PowerSeries.X) *
        (PowerSeries.exp R[X]).subst
          (PowerSeries.C (Polynomial.C (↑(hB.unit⁻¹) : R) * Polynomial.X) *
            (PowerSeries.oneAddPow (Polynomial.C (B * ↑(hA.unit⁻¹)))
              (PowerSeries.C (Polynomial.C A) * PowerSeries.X) - 1)) := by
  have hAX : PowerSeries.HasSubst (PowerSeries.C A * (PowerSeries.X : R⟦X⟧)) :=
    .of_constantCoeff_zero' (by simp)
  have hmapAX :
      PowerSeries.map (Polynomial.C : R →+* R[X]) (PowerSeries.C A * PowerSeries.X) =
        PowerSeries.C (Polynomial.C A) * PowerSeries.X := by
    rw [map_mul, PowerSeries.map_C, PowerSeries.map_X]
  have hmapH :
      PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (hSeries A B) =
        PowerSeries.C (Polynomial.C (↑(hB.unit⁻¹) : R) * Polynomial.X) *
          (PowerSeries.oneAddPow (Polynomial.C (B * ↑(hA.unit⁻¹)))
            (PowerSeries.C (Polynomial.C A) * PowerSeries.X) - 1) := by
    rw [hSeries_eq_oneAddPow_of_isUnit hA hB, PowerSeries.smul_eq_C_mul,
      map_mul (PowerSeries.map Polynomial.C), PowerSeries.map_C,
      map_sub (PowerSeries.map Polynomial.C), map_one (PowerSeries.map Polynomial.C),
      PowerSeries.map_oneAddPow Polynomial.C _ hAX, hmapAX, ← mul_assoc,
      ← map_mul PowerSeries.C, mul_comm Polynomial.X]
  rw [egfSeries_def, Combinatorics.ExpRiordanArray.egfSeries_def, g_expRiordanArray,
    f_expRiordanArray, dSeries_eq_oneAddPow_of_isUnit hA r,
    PowerSeries.map_oneAddPow Polynomial.C _ hAX, hmapAX, hmapH]

/-- The Riordan bivariate series `egfSeries A B r` solves the Hsu–Shiue PDE. -/
theorem isHsuShiuePdeSolution_egfSeries (A B r : R) :
    IsHsuShiuePdeSolution A B r (egfSeries A B r) := by
  rw [isHsuShiuePdeSolution_linear_iff]
  set d := dSeries A r
  set h := hSeries A B
  set E : R[X]⟦X⟧ :=
    (PowerSeries.exp R[X]).subst (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C h)
  have hH0 : PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.map Polynomial.C h) = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_hSeries, map_zero, mul_zero]
  have hHs : PowerSeries.HasSubst
      (PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.map Polynomial.C h) :=
    .of_constantCoeff_zero' hH0
  have hpd_exp : PowerSeries.polyDeriv (PowerSeries.exp R[X]) = 0 := by
    ext m j
    rw [PowerSeries.coeff_polyDeriv, PowerSeries.coeff_exp,
      show algebraMap ℚ R[X] (1 / (m.factorial : ℚ)) =
        Polynomial.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) from rfl,
      Polynomial.derivative_C, map_zero]
  have hF : egfSeries A B r = PowerSeries.map Polynomial.C d * E := by
    rw [egfSeries_def, Combinatorics.ExpRiordanArray.egfSeries_def, g_expRiordanArray,
      f_expRiordanArray]
  refine ⟨?_, ?_⟩
  · have hpdF : PowerSeries.polyDeriv (egfSeries A B r) =
        PowerSeries.map Polynomial.C (d * h) * E := by
      rw [hF, PowerSeries.polyDeriv_mul, polyDeriv_map_C, zero_mul, zero_add,
        PowerSeries.polyDeriv_subst (PowerSeries.exp R[X]) hH0, hpd_exp,
        PowerSeries.subst_zero, zero_add, PowerSeries.derivative_exp,
        PowerSeries.polyDeriv_C_mul, Polynomial.derivative_X, map_one, one_mul, polyDeriv_map_C,
        mul_zero, add_zero, map_mul]
      ring
    have hdF : d⁄dX (egfSeries A B r) =
        (PowerSeries.map Polynomial.C (d⁄dX d) +
          PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (d * d⁄dX h)) * E := by
      rw [hF, derivative_mul_ps, ← map_C_derivative, PowerSeries.derivative_subst hHs,
        PowerSeries.derivative_exp, derivative_mul_ps, PowerSeries.derivative_C, zero_mul,
        zero_add, ← map_C_derivative, map_mul]
      ring
    have hU : (1 : R[X]⟦X⟧) + PowerSeries.X * PowerSeries.C (Polynomial.C A) =
        PowerSeries.map Polynomial.C (1 + PowerSeries.C A * PowerSeries.X) := by
      rw [map_add, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, mul_comm PowerSeries.X]
    rw [hdF, hpdF, hF, hU, ← mul_assoc, mul_add, ← map_mul,
      one_add_C_mul_X_mul_derivative_dSeries, mul_left_comm _ (PowerSeries.C Polynomial.X),
      ← map_mul, mul_left_comm _ d, one_add_C_mul_X_mul_derivative_hSeries]
    simp only [map_mul, map_add, map_one, PowerSeries.map_C]
    ring
  · rw [hF, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_dSeries,
      map_one, constantCoeff_subst_of_zero _ hH0, PowerSeries.constantCoeff_exp, mul_one]

/-- **Uniqueness for the Hsu–Shiue PDE**: any solution in $R[y]\llbracket X \rrbracket$ coincides
with `egfSeries A B r`. -/
theorem eq_egfSeries_of_isHsuShiuePdeSolution {A B r : R} {F : R[X]⟦X⟧}
    (h : IsHsuShiuePdeSolution A B r F) :
    F = egfSeries A B r := by
  obtain ⟨h1, h0⟩ := (isHsuShiuePdeSolution_linear_iff A B r F).mp h
  obtain ⟨h2, h0'⟩ :=
    (isHsuShiuePdeSolution_linear_iff A B r (egfSeries A B r)).mp
      (isHsuShiuePdeSolution_egfSeries A B r)
  exact PowerSeries.eq_of_mul_derivative_eq_linear_polyDeriv
    (U := 1 + PowerSeries.X * PowerSeries.C (Polynomial.C A))
    (P := PowerSeries.C (Polynomial.C r + Polynomial.X))
    (Q := PowerSeries.C (Polynomial.C B * Polynomial.X))
    (R := 0) (by simp) (h0.trans h0'.symm) (by rwa [add_zero]) (by rwa [add_zero])

/-- Biconditional PDE characterization $F = \mathrm{egfSeries}(A, B, r)$. -/
theorem isHsuShiuePdeSolution_iff_eq_egfSeries (A B r : R) (F : R[X]⟦X⟧) :
    IsHsuShiuePdeSolution A B r F ↔ F = egfSeries A B r :=
  ⟨eq_egfSeries_of_isHsuShiuePdeSolution, fun h ↦ h ▸ isHsuShiuePdeSolution_egfSeries A B r⟩

/-- **Bivariate EGF of the Hsu–Shiue row polynomials**:
$\sum_{n=0}^\infty P_n(y; A, B, r) \frac{X^n}{n!} = d_{A, r}(X) \exp(y\, h_{A, B}(X))$. -/
theorem egf_poly (A B r : R) :
    PowerSeries.egf (poly A B r) = egfSeries A B r := by
  apply eq_egfSeries_of_isHsuShiuePdeSolution
  rw [isHsuShiuePdeSolution_linear_iff, PowerSeries.constantCoeff_egf, poly_zero,
    PowerSeries.one_add_X_mul_C_mul_derivative_egf_eq_iff]
  refine ⟨fun n ↦ ?_, rfl⟩
  rw [poly_succ]
  congr 2
  simp only [map_add, map_neg, map_mul, map_natCast]
  ring

/-- The row polynomials of `expRiordanArray A B r` coincide with `poly A B r`. -/
theorem rowPoly_expRiordanArray (A B r : R) (n : ℕ) :
    (expRiordanArray A B r).rowPoly n = poly A B r n := by
  have h : PowerSeries.egf (expRiordanArray A B r).rowPoly = PowerSeries.egf (poly A B r) := by
    rw [Combinatorics.ExpRiordanArray.egf_rowPoly, ← egfSeries_def, egf_poly]
  exact congrFun (PowerSeries.egf_injective h) n

/-- **Exponential Riordan realization of the Hsu–Shiue numbers**: the $(n, k)$-entry of
`expRiordanArray A B r` equals $S(n, k; A, B, r)$. -/
theorem entry_expRiordanArray (A B r : R) (n k : ℕ) :
    (expRiordanArray A B r).entry n k = stirling A B r n k := by
  rw [← Combinatorics.ExpRiordanArray.coeff_rowPoly, rowPoly_expRiordanArray, coeff_poly]

/-- The Sheffer row polynomials `((expRiordanArray B A (-r))⁻¹).rowPoly n` equal `poly A B r n`. -/
theorem inv_rowPoly_expRiordanArray (A B r : R) (n : ℕ) :
    ((expRiordanArray B A (-r))⁻¹).rowPoly n = poly A B r n := by
  rw [inv_expRiordanArray, neg_neg, rowPoly_expRiordanArray]

/-- Identification of `HsuShiue.poly A B r n` with the canonical Sheffer sequence
`PaperLib.Polynomial.shefferSeq` attached to `(dSeries B (-r), hSeries B A)`. -/
theorem poly_eq_shefferSeq (A B r : R) (n : ℕ) :
    poly A B r n =
      PaperLib.Polynomial.shefferSeq (dSeries B (-r)) (hSeries B A)
        ((PaperLib.PowerSeries.isDeltaSeries_iff _).mpr
          ⟨constantCoeff_hSeries B A, (coeff_one_hSeries B A).symm ▸ isUnit_one⟩) n := by
  rw [← inv_rowPoly_expRiordanArray A B r n,
    Combinatorics.ExpRiordanArray.inv_rowPoly_eq_shefferSeq]
  rfl

/-- Over any nontrivial commutative $\mathbb{Q}$-algebra, `HsuShiue.poly A B r` is a Sheffer
sequence for `(dSeries B (-r), hSeries B A)` in the sense of
`PaperLib.Combinatorics.Enumerative.UmbralCalculus.Sheffer`. -/
theorem isShefferSequence_poly [Nontrivial R] (A B r : R) :
    PaperLib.Polynomial.IsShefferSequence (dSeries B (-r)) (hSeries B A) (poly A B r) := by
  have hfun : poly A B r = ((expRiordanArray B A (-r))⁻¹).rowPoly :=
    funext (fun n ↦ (inv_rowPoly_expRiordanArray A B r n).symm)
  rw [hfun]
  exact (expRiordanArray B A (-r)).isShefferSequence_inv_rowPoly

/-- **Hsu–Shiue orthogonality relation**:
$\sum_{k=0}^n S(n, k; A, B, r)\, S(k, m; B, A, -r) = \delta_{n, m}$. -/
theorem sum_stirling_mul_stirling_dual (A B r : R) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), stirling A B r n k * stirling B A (-r) k m =
      if n = m then 1 else 0 := by
  have h := (expRiordanArray A B r).sum_entry_mul_inv_entry n m
  rwa [inv_expRiordanArray,
    Finset.sum_congr rfl fun k _ ↦ by rw [entry_expRiordanArray, entry_expRiordanArray]] at h

end RiordanDualityAndPde

/-- Closed-form bivariate EGF over a characteristic-zero field when $A \ne 0$ and $B \ne 0$. -/
theorem egfSeries_eq_oneAddPow_mul_exp_of_ne_zero {K : Type*} [Field K] [CharZero K] {A B : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (r : K) :
    egfSeries A B r =
      PowerSeries.oneAddPow (Polynomial.C (r / A))
          (PowerSeries.C (Polynomial.C A) * PowerSeries.X) *
        (PowerSeries.exp K[X]).subst
          (PowerSeries.C (Polynomial.C (1 / B) * Polynomial.X) *
            (PowerSeries.oneAddPow (Polynomial.C (B / A))
              (PowerSeries.C (Polynomial.C A) * PowerSeries.X) - 1)) := by
  have huA : IsUnit A := hA.isUnit
  have huB : IsUnit B := hB.isUnit
  have hinvA : (↑(huA.unit⁻¹) : K) = A⁻¹ :=
    mul_right_cancel₀ hA ((unit_inv_mul huA).trans (inv_mul_cancel₀ hA).symm)
  have hinvB : (↑(huB.unit⁻¹) : K) = 1 / B :=
    mul_right_cancel₀ hB ((unit_inv_mul huB).trans (one_div_mul_cancel hB).symm)
  rw [egfSeries_eq_oneAddPow_mul_exp_of_isUnit huA huB r, hinvA, hinvB, div_eq_mul_inv r A,
    div_eq_mul_inv B A]

section PdeRecurrenceEquivalence

/-- Over any commutative ring, a lower-triangular array `s` equals `stirling A B r` if and only if
it satisfies the Hsu–Shiue initial value and triangular recurrences. -/
theorem eq_stirling_iff_recurrence {R : Type*} [CommRing R] (A B r : R) {s : ℕ → ℕ → R}
    (hs_lt : ∀ n k, n < k → s n k = 0) :
    (∀ n k, s n k = stirling A B r n k) ↔
      s 0 0 = 1 ∧
        (∀ n, s (n + 1) 0 = (-A * (n : R) + r) * s n 0) ∧
        (∀ n k,
          s (n + 1) (k + 1) =
            (-A * (n : R) + B * ((k + 1 : ℕ) : R) + r) * s n (k + 1) + s n k) := by
  refine ⟨fun h ↦ ⟨by rw [h, stirling_zero_zero], fun n ↦ by simp [h], fun n k ↦ by simp [h]⟩,
    fun ⟨h00, h0, hsucc⟩ n ↦ ?_⟩
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => exact h00
    | succ k => rw [hs_lt 0 (k + 1) (Nat.zero_lt_succ k), stirling_zero_succ]
  | succ n ih =>
    intro k
    cases k with
    | zero => rw [h0, ih 0, stirling_succ_zero]
    | succ k => rw [hsucc, ih (k + 1), ih k, stirling_succ_succ]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Over a commutative $\mathbb{Q}$-algebra, a lower-triangular array `s` has bivariate EGF
`egfSeries A B r` if and only if `s` equals `stirling A B r` entrywise. -/
theorem egf_sum_eq_egfSeries_iff_eq_stirling (A B r : R) {s : ℕ → ℕ → R}
    (hs_lt : ∀ n k, n < k → s n k = 0) :
    PowerSeries.egf
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), Polynomial.C (s n k) * Polynomial.X ^ k) =
        egfSeries A B r ↔
      ∀ n k, s n k = stirling A B r n k := by
  refine ⟨fun h n k ↦ ?_, fun h ↦ ?_⟩
  · rw [← egf_poly] at h
    have hp := congrArg (fun p : R[X] ↦ p.coeff k) (congrFun (PowerSeries.egf_injective h) n)
    rw [coeff_poly, coeff_sum_poly] at hp
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hp
    rcases le_or_gt k n with hle | hgt
    · rwa [Finset.sum_ite_eq (Finset.range (n + 1)) k,
        ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm] at hp
    · rw [hs_lt n k hgt, stirling_eq_zero_of_lt A B r hgt]
  · simp_rw [h, ← poly_def, egf_poly]

/-- Equivalence between the Hsu–Shiue bivariate PDE and the triangular recurrence for any
lower-triangular array `s`. -/
theorem isHsuShiuePdeSolution_egf_sum_iff_recurrence (A B r : R) {s : ℕ → ℕ → R}
    (hs_lt : ∀ n k, n < k → s n k = 0) :
    IsHsuShiuePdeSolution A B r
        (PowerSeries.egf fun n ↦
          ∑ k ∈ Finset.range (n + 1), Polynomial.C (s n k) * Polynomial.X ^ k) ↔
      s 0 0 = 1 ∧
        (∀ n, s (n + 1) 0 = (-A * (n : R) + r) * s n 0) ∧
        (∀ n k,
          s (n + 1) (k + 1) =
            (-A * (n : R) + B * ((k + 1 : ℕ) : R) + r) * s n (k + 1) + s n k) := by
  rw [isHsuShiuePdeSolution_iff_eq_egfSeries, egf_sum_eq_egfSeries_iff_eq_stirling A B r hs_lt,
    eq_stirling_iff_recurrence A B r hs_lt]

/-- **Multi-way characterization (`List.TFAE`)** of the Hsu–Shiue numbers via their closed-form
Riordan EGF, first-order linear bivariate PDE, triangular recurrence, and explicit values. -/
theorem hsuShiue_egf_pde_recurrence_tfae (A B r : R) {s : ℕ → ℕ → R}
    (hs_lt : ∀ n k, n < k → s n k = 0) :
    [PowerSeries.egf
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), Polynomial.C (s n k) * Polynomial.X ^ k) =
        egfSeries A B r,
      IsHsuShiuePdeSolution A B r
        (PowerSeries.egf fun n ↦
          ∑ k ∈ Finset.range (n + 1), Polynomial.C (s n k) * Polynomial.X ^ k),
      s 0 0 = 1 ∧
        (∀ n, s (n + 1) 0 = (-A * (n : R) + r) * s n 0) ∧
        (∀ n k,
          s (n + 1) (k + 1) =
            (-A * (n : R) + B * ((k + 1 : ℕ) : R) + r) * s n (k + 1) + s n k),
      ∀ n k, s n k = stirling A B r n k].TFAE := by
  tfae_have 1 ↔ 4 := egf_sum_eq_egfSeries_iff_eq_stirling A B r hs_lt
  tfae_have 2 ↔ 1 := isHsuShiuePdeSolution_iff_eq_egfSeries A B r _
  tfae_have 4 ↔ 3 := eq_stirling_iff_recurrence A B r hs_lt
  tfae_finish

end PdeRecurrenceEquivalence

/-! ### Parameter symmetries and classical / Laguerre specializations -/

section SymmetriesAndClassical

variable {R : Type*} [CommRing R]

/-- **Parameter negation symmetry**:
$S(n, k; -A, -B, -r) = (-1)^{n - k} S(n, k; A, B, r)$. -/
theorem stirling_neg (A B r : R) (n k : ℕ) :
    stirling (-A) (-B) (-r) n k = (-1 : R) ^ (n - k) * stirling A B r n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [stirling_succ_zero, stirling_succ_zero, ih 0, Nat.sub_zero, Nat.sub_zero, pow_succ]
      ring
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [stirling_eq_zero_of_lt _ _ _ (Nat.succ_lt_succ hlt),
          stirling_eq_zero_of_lt _ _ _ (Nat.succ_lt_succ hlt), mul_zero]
      · rw [stirling_self, stirling_self, Nat.sub_self, pow_zero, one_mul]
      · have hpow : (-1 : R) ^ (n - k) = -((-1 : R) ^ (n - (k + 1))) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]
          ring
        rw [stirling_succ_succ, stirling_succ_succ, ih (k + 1), ih k, Nat.succ_sub_succ_eq_sub,
          hpow]
        ring

/-- **Row-polynomial negation symmetry**:
$P_n(y; -A, -B, -r) = (-1)^n P_n(-y; A, B, r)$. -/
theorem poly_neg (A B r : R) (n : ℕ) :
    poly (-A) (-B) (-r) n = (-1 : R) ^ n • (poly A B r n).comp (-Polynomial.X) := by
  rw [poly_def, poly_def, Polynomial.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsign : (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
    calc
      (-1 : R) ^ n * (-1 : R) ^ k
        = (-1 : R) ^ (n - k + k) * (-1 : R) ^ k := by rw [Nat.sub_add_cancel hkn]
      _ = (-1 : R) ^ (n - k) := by
          rw [pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  rw [stirling_neg, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.smul_eq_C_mul, neg_X_pow, ← mul_assoc, ← mul_assoc,
    ← map_mul Polynomial.C, ← map_mul Polynomial.C]
  congr 2
  rw [← hsign]
  ring

/-- Specialization $S(n, k; A, 0, 0) = S_{1, A}(n, k)$ to degenerate Stirling numbers of the first
kind. -/
theorem stirling_zero_mid_zero (A : R) (n k : ℕ) :
    stirling A 0 0 n k = degenerateStirlingFirst A n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [stirling_succ_zero, ih 0, degenerateStirlingFirst_succ_zero]
      cases n <;> simp
    | succ k =>
      rw [stirling_succ_succ, ih (k + 1), ih k, degenerateStirlingFirst_succ_succ]
      ring

/-- Specialization $S(n, k; 1, 0, 0) = s(n, k)$ to signed Stirling numbers of the first kind. -/
theorem stirling_one_zero_zero (n k : ℕ) :
    stirling (1 : R) 0 0 n k = (Nat.signedStirlingFirst n k : R) := by
  rw [stirling_zero_mid_zero, degenerateStirlingFirst_one_left]

/-- Specialization $S(n, k; 0, 1, 0) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ to Stirling numbers of the
second kind. -/
theorem stirling_zero_one_zero (n k : ℕ) :
    stirling (0 : R) 1 0 n k = (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stirling_succ_succ, ih (k + 1), ih k, Nat.stirlingSecond_succ_succ]
      push_cast
      ring

/-- Shifted specialization $S(n, k; 0, 1, 1) = \genfrac{\{}{\}}{0pt}{}{n + 1}{k + 1}$ to
$1$-Stirling numbers of the second kind. -/
theorem stirling_zero_one_one (n k : ℕ) :
    stirling (0 : R) 1 1 n k = (Nat.stirlingSecond (n + 1) (k + 1) : R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [stirling_zero_zero, Nat.stirlingSecond_self, Nat.cast_one]
    | succ k =>
      rw [stirling_zero_succ, Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < k + 2),
        Nat.cast_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [stirling_succ_zero, ih 0, Nat.stirlingSecond_one_right, Nat.stirlingSecond_one_right]
      ring
    | succ k =>
      rw [stirling_succ_succ, ih (k + 1), ih k, Nat.stirlingSecond_succ_succ (n + 1) (k + 1)]
      push_cast
      ring

/-- **Equal-stride specialization**:
$S(n, k; B, B, r) = \binom{n}{k} (r)_{n - k, B}$. -/
theorem stirling_self_stride (B r : R) (n k : ℕ) :
    stirling B B r n k = (n.choose k : R) * degenerateDescFactorial B r (n - k) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [stirling_zero_right, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [stirling_eq_zero_of_lt _ _ _ (Nat.succ_lt_succ hlt),
          Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt), Nat.cast_zero, zero_mul]
      · rw [stirling_self, Nat.choose_self, Nat.sub_self, degenerateDescFactorial_zero,
          Nat.cast_one, mul_one]
      · have hsub : n - k = n - (k + 1) + 1 := by omega
        have hcast : ((n - (k + 1) : ℕ) : R) = (n : R) - ((k + 1 : ℕ) : R) :=
          Nat.cast_sub hgt
        have hpas : (((n + 1).choose (k + 1) : ℕ) : R) =
            (n.choose k : R) + (n.choose (k + 1) : R) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
        rw [stirling_succ_succ, ih (k + 1), ih k, Nat.succ_sub_succ_eq_sub, hsub,
          degenerateDescFactorial_succ, hcast, hpas]
        ring

/-- **Opposite-stride specialization**:
$S(n, k; -B, B, r) = \binom{n}{k} (k B + r)_{n - k, -B}$. -/
theorem stirling_neg_stride (B r : R) (n k : ℕ) :
    stirling (-B) B r n k =
      (n.choose k : R) * degenerateDescFactorial (-B) (B * (k : R) + r) (n - k) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [stirling_zero_right, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.cast_zero, mul_zero, zero_add]
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [stirling_eq_zero_of_lt _ _ _ (Nat.succ_lt_succ hlt),
          Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt), Nat.cast_zero, zero_mul]
      · rw [stirling_self, Nat.choose_self, Nat.sub_self, degenerateDescFactorial_zero,
          Nat.cast_one, mul_one]
      · set p := n - (k + 1)
        have hp : n - k = p + 1 := by omega
        have hp_cast : (p : R) = (n : R) - ((k + 1 : ℕ) : R) := Nat.cast_sub hgt
        set D := degenerateDescFactorial (-B) (B * ((k + 1 : ℕ) : R) + r) p
        have hD1 : degenerateDescFactorial (-B) (B * ((k + 1 : ℕ) : R) + r) (p + 1) =
            D * (B * (n : R) + r) := by
          rw [degenerateDescFactorial_succ, hp_cast]
          dsimp only [D]
          ring
        have hD2 : degenerateDescFactorial (-B) (B * (k : R) + r) (p + 1) =
            (B * (k : R) + r) * D := by
          have harg : B * (k : R) + r - (-B) = B * ((k + 1 : ℕ) : R) + r := by
            push_cast; ring
          rw [← mul_degenerateDescFactorial_sub (-B) (B * (k : R) + r) p, harg]
        have hch : (n.choose (k + 1) : R) * ((k + 1 : ℕ) : R) =
            (n.choose k : R) * ((n : R) - (k : R)) := by
          have hnat := Nat.choose_succ_right_eq n k
          have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : R) =
              ((n.choose k * (n - k) : ℕ) : R) := congrArg Nat.cast hnat
          rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hgt)] at hcast
        have hpas : (((n + 1).choose (k + 1) : ℕ) : R) =
            (n.choose k : R) + (n.choose (k + 1) : R) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
        rw [stirling_succ_succ, ih (k + 1), ih k, Nat.succ_sub_succ_eq_sub, hp, hpas]
        change (- -B * (n : R) + B * ((k + 1 : ℕ) : R) + r) * ((n.choose (k + 1) : R) * D) +
            (n.choose k : R) * degenerateDescFactorial (-B) (B * (k : R) + r) (p + 1) =
          ((n.choose k : R) + (n.choose (k + 1) : R)) *
            degenerateDescFactorial (-B) (B * ((k + 1 : ℕ) : R) + r) (p + 1)
        rw [hD1, hD2]
        have hlin :
            (- -B * (n : R) + B * ((k + 1 : ℕ) : R) + r) * ((n.choose (k + 1) : R) * D) +
                (n.choose k : R) * ((B * (k : R) + r) * D) -
              ((n.choose k : R) + (n.choose (k + 1) : R)) * (D * (B * (n : R) + r)) =
            B * D *
              ((n.choose (k + 1) : R) * ((k + 1 : ℕ) : R) -
                (n.choose k : R) * ((n : R) - (k : R))) := by
          ring
        linear_combination B * D * hch - hlin

end SymmetriesAndClassical

section LaguerreSpecializations

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma degenerateDescFactorial_neg_one_rat (k m : ℕ) :
    degenerateDescFactorial (-1 : ℚ) ((k : ℚ) + 1) m = ((k + 1).ascFactorial m : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [degenerateDescFactorial_succ, ih, Nat.ascFactorial_succ, Nat.cast_mul]
    push_cast
    ring

/-- **Unsigned Laguerre / Lah-type specialization** $(-1, 1, 1)$:
$S(n, k; -1, 1, 1) = \binom{n}{k} \frac{n!}{k!}$. -/
theorem stirling_neg_one_one_one (n k : ℕ) :
    stirling (-1 : R) 1 1 n k =
      algebraMap ℚ R ((n.choose k : ℚ) * (n.factorial : ℚ) / (k.factorial : ℚ)) := by
  have hrat : stirling (-1 : ℚ) 1 1 n k =
      (n.choose k : ℚ) * (n.factorial : ℚ) / (k.factorial : ℚ) := by
    rw [stirling_neg_stride (1 : ℚ) 1 n k, one_mul, degenerateDescFactorial_neg_one_rat]
    rcases le_or_gt k n with hkn | hnk
    · have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfac : (k.factorial : ℚ) * ((k + 1).ascFactorial (n - k) : ℚ) = (n.factorial : ℚ) := by
        exact_mod_cast (by
          rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hkn])
      rw [eq_div_iff hkf, mul_assoc, mul_comm _ (k.factorial : ℚ), hfac]
    · simp [Nat.choose_eq_zero_of_lt hnk]
  have hmap := map_stirling (algebraMap ℚ R) (-1 : ℚ) 1 1 n k
  simpa [hrat] using hmap.symm

/-- **Signed Laguerre specialization** $(1, -1, -1)$:
$S(n, k; 1, -1, -1) = (-1)^{n - k} \binom{n}{k} \frac{n!}{k!}$. -/
theorem stirling_one_neg_one_neg_one (n k : ℕ) :
    stirling (1 : R) (-1) (-1) n k =
      (-1 : R) ^ (n - k) *
        algebraMap ℚ R ((n.choose k : ℚ) * (n.factorial : ℚ) / (k.factorial : ℚ)) := by
  have h := stirling_neg (-1 : R) 1 1 n k
  simpa [stirling_neg_one_one_one] using h

/-- **Row-polynomial Laguerre identity at $(-1, 1, 1)$**:
$P_n(y; -1, 1, 1) = n!\, L_n(-y)$. -/
theorem poly_neg_one_one_one (n : ℕ) :
    poly (-1 : R) 1 1 n =
      (n.factorial : R) •
        ((PaperLib.Polynomial.laguerre n).map (algebraMap ℚ R)).comp (-Polynomial.X) := by
  rw [laguerre_def, Polynomial.map_sum, Polynomial.sum_comp, Finset.smul_sum, poly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stirling_neg_one_one_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.smul_eq_C_mul, neg_X_pow, ← mul_assoc, ← mul_assoc,
    ← map_mul Polynomial.C, ← map_mul Polynomial.C, ← map_natCast (algebraMap ℚ R) n.factorial,
    show (-1 : R) ^ k = algebraMap ℚ R ((-1 : ℚ) ^ k) by simp,
    ← map_mul (algebraMap ℚ R), ← map_mul (algebraMap ℚ R)]
  congr 3
  have h1 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((n.factorial : ℚ) * (n.choose k : ℚ) / (k.factorial : ℚ)) * h1.symm

/-- **Row-polynomial Laguerre identity at $(1, -1, -1)$**:
$P_n(y; 1, -1, -1) = (-1)^n n!\, L_n(y)$. -/
theorem poly_one_neg_one_neg_one (n : ℕ) :
    poly (1 : R) (-1) (-1) n =
      ((-1 : R) ^ n * (n.factorial : R)) • (laguerre n).map (algebraMap ℚ R) := by
  have h := poly_neg (-1 : R) 1 1 n
  simp only [neg_neg] at h
  rw [h, poly_neg_one_one_one, Polynomial.smul_comp, smul_smul, Polynomial.comp_assoc]
  have hnegX : (-Polynomial.X : R[X]).comp (-Polynomial.X) = Polynomial.X := by simp
  rw [hnegX, Polynomial.comp_X]

/-- Multiplier series identity $d_{-1, 1}(X) (1 - X) = 1$ for the unsigned Laguerre pair. -/
theorem dSeries_neg_one_one_mul :
    dSeries (-1 : R) 1 * (1 - PowerSeries.X) = 1 := by
  have h := dSeries_mul_neg (-1 : R) 1
  rwa [dSeries_self (-1 : R), map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at h

/-- Delta series identity $h_{-1, 1}(X) (1 - X) = X$ for the unsigned Laguerre pair. -/
theorem hSeries_neg_one_one_mul :
    hSeries (-1 : R) 1 * (1 - PowerSeries.X) = PowerSeries.X := by
  have h1 := congrArg (· * (1 - PowerSeries.X)) (one_add_C_mul_hSeries_eq_dSeries (-1 : R) 1)
  simp only [map_one, one_mul] at h1
  rw [dSeries_neg_one_one_mul] at h1
  linear_combination h1

/-- Multiplier series identity $d_{1, -1}(X) (1 + X) = 1$ for the signed Laguerre pair. -/
theorem dSeries_one_neg_one_mul :
    dSeries (1 : R) (-1) * (1 + PowerSeries.X) = 1 := by
  have h := dSeries_mul_neg (1 : R) (-1)
  rwa [neg_neg, dSeries_self (1 : R), map_one, one_mul] at h

/-- Delta series identity $h_{1, -1}(X) (1 + X) = X$ for the signed Laguerre pair. -/
theorem hSeries_one_neg_one_mul :
    hSeries (1 : R) (-1) * (1 + PowerSeries.X) = PowerSeries.X := by
  have h1 := congrArg (· * (1 + PowerSeries.X)) (one_add_C_mul_hSeries_eq_dSeries (1 : R) (-1))
  simp only [map_neg, map_one, neg_one_mul] at h1
  rw [dSeries_one_neg_one_mul] at h1
  linear_combination -h1

end LaguerreSpecializations

end HsuShiue
