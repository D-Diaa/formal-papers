module

public import PaperLib.AlgebraicGeometry.Cohomology.FrobeniusVandermonde
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Graded Frobenius Retractions over Finite Fields

This module constructs an explicit graded Frobenius retraction `Λ : S →+ S` for a graded
algebra `S` over a polynomial ring `MvPolynomial (Fin (d + 1)) κ` over a finite field `κ`
of odd prime characteristic `p`, given a homogeneous integral generator `z` with monic minimal
polynomial `Q` of nonvanishing Hankel discriminant and a graded linear conductor map
`v : S →ₗ[MvPolynomial (Fin (d + 1)) κ] (Fin n → MvPolynomial (Fin (d + 1)) κ)`.

## Main declarations

* `AlgebraicGeometry.mvPolynomialFrobRetract`
* `AlgebraicGeometry.mvPolynomialFrobRetract_monomial`
* `AlgebraicGeometry.mvPolynomialFrobRetract_C`
* `AlgebraicGeometry.mvPolynomialFrobRetract_one`
* `AlgebraicGeometry.mvPolynomialFrobRetract_pow_mul`
* `AlgebraicGeometry.mvPolynomialFrobRetract_pow`
* `AlgebraicGeometry.mvPolynomialFrobRetract_mem_homogeneousSubmodule`
* `AlgebraicGeometry.exists_graded_frobenius_retraction`
-/

public section

noncomputable section

open Polynomial Matrix

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### Part 1: Finite-field `p`-th root retraction on `MvPolynomial (Fin (d + 1)) κ` -/

section MvPolynomialFrobRetract

/-- The additive `p`-th root retraction on `MvPolynomial (Fin (d + 1)) κ` over a finite field `κ`
of prime characteristic `p`, mapping `monomial α c` to `monomial (α / p) (c ^ (1 / p))` when `p`
divides every exponent of `α`, and to `0` otherwise. -/
def mvPolynomialFrobRetract (d : ℕ) (κ : Type u) [Field κ] [Finite κ]
    (p : ℕ) [Fact p.Prime] [CharP κ p] :
    MvPolynomial (Fin (d + 1)) κ →+ MvPolynomial (Fin (d + 1)) κ :=
  AddMonoidAlgebra.liftNC
    (MvPolynomial.C.toAddMonoidHom.comp (frobeniusEquiv κ p).symm.toAddMonoidHom)
    (fun α : Multiplicative (Fin (d + 1) →₀ ℕ) ↦
      if ∀ t, p ∣ α.toAdd t then
        MvPolynomial.monomial (α.toAdd.mapRange (· / p) (Nat.zero_div p)) 1
      else 0)

/-- Evaluation of `mvPolynomialFrobRetract` on a monomial. -/
@[simp]
theorem mvPolynomialFrobRetract_monomial {d : ℕ} {κ : Type u} [Field κ] [Finite κ]
    {p : ℕ} [Fact p.Prime] [CharP κ p] (α : Fin (d + 1) →₀ ℕ) (c : κ) :
    mvPolynomialFrobRetract d κ p (MvPolynomial.monomial α c) =
      if ∀ t, p ∣ α t then
        MvPolynomial.monomial (α.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv κ p).symm c)
      else 0 := by
  rw [mvPolynomialFrobRetract, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.liftNC_single]
  simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    toAdd_ofAdd]
  split_ifs <;> simp [MvPolynomial.C_mul_monomial]

/-- Evaluation of `mvPolynomialFrobRetract` on a constant polynomial. -/
@[simp]
theorem mvPolynomialFrobRetract_C {d : ℕ} {κ : Type u} [Field κ] [Finite κ]
    {p : ℕ} [Fact p.Prime] [CharP κ p] (c : κ) :
    mvPolynomialFrobRetract d κ p (MvPolynomial.C c) =
      MvPolynomial.C ((frobeniusEquiv κ p).symm c) := by
  rw [← MvPolynomial.monomial_zero', mvPolynomialFrobRetract_monomial]
  simp [Finsupp.mapRange_zero]

/-- `mvPolynomialFrobRetract` sends `1` to `1`. -/
@[simp]
theorem mvPolynomialFrobRetract_one {d : ℕ} {κ : Type u} [Field κ] [Finite κ]
    {p : ℕ} [Fact p.Prime] [CharP κ p] :
    mvPolynomialFrobRetract d κ p 1 = 1 := by
  rw [← map_one MvPolynomial.C, mvPolynomialFrobRetract_C, map_one, map_one]

/-- `mvPolynomialFrobRetract` is `F_*`-linear: it pulls `p`-th powers out of products. -/
@[simp]
theorem mvPolynomialFrobRetract_pow_mul {d : ℕ} {κ : Type u} [Field κ] [Finite κ]
    {p : ℕ} [Fact p.Prime] [CharP κ p] (a b : MvPolynomial (Fin (d + 1)) κ) :
    mvPolynomialFrobRetract d κ p (a ^ p * b) = a * mvPolynomialFrobRetract d κ p b := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  induction a using MvPolynomial.induction_on' with
  | add a₁ a₂ ih₁ ih₂ =>
    rw [add_pow_char, add_mul, map_add, ih₁, ih₂, add_mul]
  | monomial α c =>
    induction b using MvPolynomial.induction_on' with
    | add b₁ b₂ ih₁ ih₂ =>
      rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
    | monomial β e =>
      rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
        mvPolynomialFrobRetract_monomial, mvPolynomialFrobRetract_monomial]
      have hdvd_iff : (∀ t, p ∣ (p • α + β) t) ↔ ∀ t, p ∣ β t := by
        refine forall_congr' fun t ↦ ?_
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact Nat.dvd_add_right (dvd_mul_right p (α t))
      split_ifs with h1 h2 h2
      · rw [MvPolynomial.monomial_mul_monomial]
        refine congrArg₂
          (fun (s : Fin (d + 1) →₀ ℕ) (r : κ) ↦ MvPolynomial.monomial s r) ?_ ?_
        · ext t
          simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
          exact Nat.mul_add_div hp_pos (α t) (β t)
        · rw [map_mul]
          congr 1
          change (frobeniusEquiv κ p).symm (frobeniusEquiv κ p c) = c
          exact (frobeniusEquiv κ p).symm_apply_apply c
      · exact (h2 (hdvd_iff.mp h1)).elim
      · exact (h1 (hdvd_iff.mpr h2)).elim
      · rw [mul_zero]

/-- `mvPolynomialFrobRetract` is a left inverse to the `p`-th power map. -/
@[simp]
theorem mvPolynomialFrobRetract_pow {d : ℕ} {κ : Type u} [Field κ] [Finite κ]
    {p : ℕ} [Fact p.Prime] [CharP κ p] (a : MvPolynomial (Fin (d + 1)) κ) :
    mvPolynomialFrobRetract d κ p (a ^ p) = a := by
  simpa using mvPolynomialFrobRetract_pow_mul a (1 : MvPolynomial (Fin (d + 1)) κ)

/-- `mvPolynomialFrobRetract` maps degree-`p * k` homogeneous polynomials to degree-`k`
homogeneous polynomials. -/
theorem mvPolynomialFrobRetract_mem_homogeneousSubmodule {d : ℕ} {κ : Type u} [Field κ]
    [Finite κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {k : ℕ} {f : MvPolynomial (Fin (d + 1)) κ}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (p * k)) :
    mvPolynomialFrobRetract d κ p f ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ k := by
  rw [f.as_sum, map_sum]
  refine sum_mem fun α hα ↦ ?_
  rw [mvPolynomialFrobRetract_monomial]
  split_ifs with hdiv
  · rw [MvPolynomial.mem_homogeneousSubmodule]
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hdegα : ∑ t : Fin (d + 1), α t = p * k := by
      have h1 : α.degree = p * k := by
        rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
        exact hf (MvPolynomial.mem_support_iff.mp hα)
      rwa [Finsupp.degree_eq_sum] at h1
    have hmul : p * (α.mapRange (· / p) (Nat.zero_div p)).degree = p * k := by
      rw [Finsupp.degree_eq_sum, Finset.mul_sum, ← hdegα]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hdiv t)
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hmul
  · exact zero_mem _

end MvPolynomialFrobRetract

/-! ### Part 2: Explicit graded Frobenius retraction on `S` -/

section GradedFrobLiftHelpers

/-- In any commutative semiring where a prime `p` casts to `0`, `(x + y) ^ p = x ^ p + y ^ p`. -/
private lemma add_pow_prime_of_cast_eq_zero {A : Type*} [CommSemiring A] {p : ℕ}
    (hp : p.Prime) (hchar : (p : A) = 0) (x y : A) :
    (x + y) ^ p = x ^ p + y ^ p := by
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.sub_self, pow_zero, mul_one]
  have hp_split : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
  have hmid : ∑ m ∈ Finset.range p, x ^ m * y ^ (p - m) * (p.choose m : A) = y ^ p := by
    rw [hp_split, Finset.sum_range_succ']
    have hzero : ∑ k ∈ Finset.range (p - 1),
        x ^ (k + 1) * y ^ (p - 1 + 1 - (k + 1)) * ((p - 1 + 1).choose (k + 1) : A) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k + 1 < p := by
        have hk' := Finset.mem_range.mp hk
        omega
      rw [← hp_split]
      obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero k) hk_lt
      rw [hq, Nat.cast_mul, hchar, zero_mul, mul_zero]
    rw [hzero, zero_add, ← hp_split, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
  rw [hmid, add_comm]

/-- In any commutative semiring where a prime `p` casts to `0`,
`(∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p`. -/
private lemma sum_pow_prime_of_cast_eq_zero {A ι : Type*} [CommSemiring A] {p : ℕ}
    (hp : p.Prime) (hchar : (p : A) = 0) (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      add_pow_prime_of_cast_eq_zero hp hchar, ih]

/-- Reduction of `z ^ m` modulo a monic polynomial `Q` of positive degree `n` vanishing at `z`. -/
private lemma aeval_pow_eq_sum_modByMonic {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} (hn_pos : 0 < n) {Q : Polynomial A} (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    {z : B} (hQ_z : Polynomial.aeval z Q = 0) (m : ℕ) :
    z ^ m = ∑ j : Fin n, algebraMap A B ((Polynomial.X ^ m %ₘ Q).coeff j.1) * z ^ j.1 := by
  by_cases hA : Subsingleton A
  · have _ : Subsingleton B := RingHom.codomain_trivial (algebraMap A B)
    exact Subsingleton.elim _ _
  · have _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
    have hQ_ne_one : Q ≠ 1 := by
      intro h1
      rw [h1, Polynomial.natDegree_one] at hQ_deg
      omega
    have hnatDeg : (Polynomial.X ^ m %ₘ Q).natDegree < n := by
      rw [← hQ_deg]
      exact Polynomial.natDegree_modByMonic_lt _ hQ_monic hQ_ne_one
    have hexp : Polynomial.X ^ m %ₘ Q =
        ∑ j : Fin n, Polynomial.C ((Polynomial.X ^ m %ₘ Q).coeff j.1) * Polynomial.X ^ j.1 := by
      rw [Fin.sum_univ_eq_sum_range fun j ↦
        Polynomial.C ((Polynomial.X ^ m %ₘ Q).coeff j) * Polynomial.X ^ j]
      exact (Polynomial.X ^ m %ₘ Q).as_sum_range_C_mul_X_pow' hnatDeg
    have hdiv := congrArg (Polynomial.aeval z) (Polynomial.modByMonic_add_div (Polynomial.X ^ m) Q)
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, hQ_z, zero_mul, add_zero] at hdiv
    rw [← hdiv]
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]

/-- Row `0` of `(frobPowerMatrix Q p).adjugate` is `det (frobPowerMatrix Q p)` in column `0` and
`0` elsewhere. -/
private lemma adjugate_frobPowerMatrix_zero_row {A : Type*} [CommRing A] [Nontrivial A]
    {n : ℕ} (hn_pos : 0 < n) {Q : Polynomial A} (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    (p : ℕ) (r : Fin n) :
    (frobPowerMatrix (n := n) Q p).adjugate ⟨0, hn_pos⟩ r =
      if r = ⟨0, hn_pos⟩ then (frobPowerMatrix (n := n) Q p).det else 0 := by
  set j₀ : Fin n := ⟨0, hn_pos⟩
  set M := frobPowerMatrix (n := n) Q p
  have h1deg : (1 : Polynomial A).degree < Q.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]
    exact Nat.cast_lt.mpr hn_pos
  have hmod1 : (1 : Polynomial A) %ₘ Q = 1 :=
    (Polynomial.modByMonic_eq_self_iff hQ_monic).mpr h1deg
  have hrow0 : ∀ j : Fin n, M j₀ j = if j = j₀ then 1 else 0 := by
    intro j
    rw [show M j₀ j = frobPowerMatrix (n := n) Q p j₀ j from rfl, frobPowerMatrix_apply]
    simp only [j₀, zero_mul, pow_zero, hmod1, Polynomial.coeff_one]
    by_cases hj : j = ⟨0, hn_pos⟩
    · subst hj; simp
    · have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj, hj0]
  have hmul : (M * M.adjugate) j₀ r = M.adjugate j₀ r := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
    · simp [hrow0 j₀]
    · intro j _ hj
      simp [hrow0 j, hj]
    · intro hmem
      exact (hmem (Finset.mem_univ j₀)).elim
  rw [← hmul, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply]
  by_cases hr : r = j₀
  · subst hr; simp
  · have hr' : j₀ ≠ r := fun h ↦ hr h.symm
    simp [hr, hr']

end GradedFrobLiftHelpers

section GradedFrobLift

/-- Explicit existence of a graded Frobenius retraction `Λ : S →+ S` over a finite field `κ` of
odd prime characteristic `p`, lifting the monomial retraction on `MvPolynomial (Fin (d + 1)) κ`
via the Frobenius power matrix and a graded conductor map. -/
theorem exists_graded_frobenius_retraction
    {κ : Type u} [Field κ] [Finite κ] {p : ℕ} [Fact p.Prime] [CharP κ p] (hp2 : p ≠ 2)
    {d : ℕ} {S : Type u} [CommRing S] [Algebra (MvPolynomial (Fin (d + 1)) κ) S]
    {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
    (hgradφ : ∀ m f, f ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ m →
      algebraMap (MvPolynomial (Fin (d + 1)) κ) S f ∈ 𝒮 m)
    {z : S} (hz : z ∈ 𝒮 1) {n : ℕ} (hn_pos : 0 < n)
    {Q : Polynomial (MvPolynomial (Fin (d + 1)) κ)}
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    (hQ_grad : ∀ k < n, Q.coeff k ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (n - k))
    (hQ_z : Polynomial.aeval z Q = 0)
    {D_H : ℕ} {H : MvPolynomial (Fin (d + 1)) κ}
    (hH_deg : H ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ D_H) (hH_ne : H ≠ 0)
    (hΔ_ne : hankelDiscriminant (n := n) Q ≠ 0)
    (hH_reg : ∀ s : S, algebraMap (MvPolynomial (Fin (d + 1)) κ) S H * s = 0 → s = 0)
    (v : S →ₗ[MvPolynomial (Fin (d + 1)) κ] (Fin n → MvPolynomial (Fin (d + 1)) κ))
    (hI1 : ∀ s : S,
      (∑ j : Fin n, algebraMap (MvPolynomial (Fin (d + 1)) κ) S (v s j) * z ^ j.1) =
        algebraMap (MvPolynomial (Fin (d + 1)) κ) S H * s)
    (hI2 : ∀ c : Fin n → MvPolynomial (Fin (d + 1)) κ,
      v (∑ j : Fin n, algebraMap (MvPolynomial (Fin (d + 1)) κ) S (c j) * z ^ j.1) = H • c)
    (hI3 : ∀ m s, s ∈ 𝒮 m → ∀ j : Fin n,
      (m + D_H < j.1 → v s j = 0) ∧
      (j.1 ≤ m + D_H →
        v s j ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (m + D_H - j.1))) :
    ∃ Λ : S →+ S,
      Λ 1 = algebraMap (MvPolynomial (Fin (d + 1)) κ) S (H * hankelDiscriminant (n := n) Q) ∧
      (∀ a b : S, Λ (a ^ p * b) = a * Λ b) ∧
      (∀ (k : ℕ) (b : S), b ∈ 𝒮 (p * k) → Λ b ∈ 𝒮 (k + (D_H + n * (n - 1)))) := by
  let τ₀ := mvPolynomialFrobRetract d κ p
  let M := frobPowerMatrix (n := n) Q p
  let Δ := hankelDiscriminant (n := n) Q
  let φ := algebraMap (MvPolynomial (Fin (d + 1)) κ) S
  let j₀ : Fin n := ⟨0, hn_pos⟩
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 1 ≤ p := hp_prime.one_le
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
  have hcharS : (p : S) = 0 := by
    rw [← map_natCast φ, CharP.cast_eq_zero (MvPolynomial (Fin (d + 1)) κ) p, map_zero]
  have hMdet : M.det = Δ ^ ((p - 1) / 2) :=
    det_frobPowerMatrix_eq_hankelDiscriminant_pow hp2 hQ_monic hQ_deg
  have hMdet_ne : M.det ≠ 0 := by
    rw [hMdet]
    exact pow_ne_zero _ hΔ_ne
  let w : S → Fin n → MvPolynomial (Fin (d + 1)) κ :=
    fun b i ↦ ∑ j : Fin n, v b j * M.adjugate j i
  have hw_zero : ∀ i : Fin n, w 0 i = 0 := fun i ↦ by
    simp [w]
  have hw_add : ∀ (b₁ b₂ : S) (i : Fin n), w (b₁ + b₂) i = w b₁ i + w b₂ i :=
    fun b₁ b₂ i ↦ by
      simp only [w, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  let Λtilde : S →+ S :=
    { toFun := fun b ↦ ∑ i : Fin n, φ (τ₀ (w b i)) * z ^ i.1
      map_zero' := by
        simp [hw_zero]
      map_add' := fun b₁ b₂ ↦ by
        simp only [hw_add, map_add, add_mul, Finset.sum_add_distrib] }
  let s₀R : MvPolynomial (Fin (d + 1)) κ := H ^ (p - 1) * Δ ^ ((p + 1) / 2)
  let s₀ : S := φ s₀R
  let Λ : S →+ S := Λtilde.comp (AddMonoidHom.mulLeft s₀)
  refine ⟨Λ, ?_, ?_, ?_⟩
  · -- Property 1: `Λ 1 = φ (H * Δ)`
    have h1_sum : (1 : S) =
        ∑ j : Fin n,
          φ (if j = j₀ then (1 : MvPolynomial (Fin (d + 1)) κ) else 0) * z ^ j.1 := by
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    have hv1 : v 1 = H • fun j : Fin n ↦
        if j = j₀ then (1 : MvPolynomial (Fin (d + 1)) κ) else 0 := by
      conv_lhs => rw [h1_sum]
      exact hI2 _
    have hvs0 : ∀ j : Fin n, v (s₀ * 1) j =
        if j = j₀ then H ^ p * Δ ^ ((p + 1) / 2) else 0 := by
      intro j
      have hsmul : s₀ * (1 : S) = s₀R • (1 : S) := by
        rw [Algebra.smul_def]
      rw [hsmul, v.map_smul, Pi.smul_apply, smul_eq_mul, hv1, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = j₀
      · subst hj
        simp only [ite_true, mul_one, s₀R]
        calc
          H ^ (p - 1) * Δ ^ ((p + 1) / 2) * H = (H ^ (p - 1) * H) * Δ ^ ((p + 1) / 2) := by ring
          _ = H ^ p * Δ ^ ((p + 1) / 2) := by
            rw [← pow_succ, Nat.sub_add_cancel hp_pos]
      · simp [hj]
    have hws0 : ∀ r : Fin n, w (s₀ * 1) r = if r = j₀ then (H * Δ) ^ p else 0 := by
      intro r
      simp only [w]
      rw [Finset.sum_eq_single j₀]
      · rw [hvs0 j₀]
        simp only [↓reduceIte]
        rw [adjugate_frobPowerMatrix_zero_row hn_pos hQ_monic hQ_deg p r]
        split_ifs with hr
        · rw [hMdet, mul_assoc, ← pow_add]
          have hpow : (p + 1) / 2 + (p - 1) / 2 = p := by omega
          rw [hpow, ← mul_pow]
        · rw [mul_zero]
      · intro j _ hj
        rw [hvs0 j]
        simp [hj]
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    change ∑ r : Fin n, φ (τ₀ (w (s₀ * 1) r)) * z ^ r.1 = φ (H * Δ)
    rw [Finset.sum_eq_single j₀]
    · rw [hws0 j₀]
      simp [τ₀, j₀]
    · intro r _ hr
      rw [hws0 r]
      simp [hr]
    · intro hmem
      exact (hmem (Finset.mem_univ j₀)).elim
  · -- Property 2: `∀ a b : S, Λ (a ^ p * b) = a * Λ b`
    have hΛtilde_mul : ∀ a b : S, Λtilde (a ^ p * b) = a * Λtilde b := by
      intro a b
      have hb_exp : φ (M.det * H) * b = ∑ i : Fin n, φ (w b i) * z ^ (i.1 * p) := by
        have hstep1 : φ (M.det * H) * b =
            ∑ j : Fin n, φ (v b j) * (φ M.det * z ^ j.1) := by
          rw [map_mul, mul_assoc, ← hI1 b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hstep1]
        have hstep2 :
            ∑ j : Fin n, φ (v b j) * (φ M.det * z ^ j.1) =
              ∑ j : Fin n, ∑ i : Fin n, φ (v b j * M.adjugate j i) * z ^ (i.1 * p) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [det_frobPowerMatrix_mul_pow_eq_sum_adjugate hQ_monic hQ_deg hQ_z p j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, mul_assoc]
        rw [hstep2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, ← map_sum]
      have ha_pow : φ (H ^ p) * a ^ p =
          ∑ k : Fin n, φ ((v a k) ^ p) * z ^ (k.1 * p) := by
        have hpow := congrArg (· ^ p) (hI1 a)
        rw [mul_pow, ← map_pow,
          sum_pow_prime_of_cast_eq_zero hp_prime hcharS] at hpow
        rw [← hpow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← map_pow, ← pow_mul]
      let c : Fin n → Fin n → Fin n → MvPolynomial (Fin (d + 1)) κ :=
        fun k i m ↦ ((Polynomial.X ^ (k.1 + i.1)) %ₘ Q).coeff m.1
      have hc_eval : ∀ k i : Fin n,
          z ^ (k.1 + i.1) = ∑ m : Fin n, φ (c k i m) * z ^ m.1 :=
        fun k i ↦ aeval_pow_eq_sum_modByMonic hn_pos hQ_monic hQ_deg hQ_z (k.1 + i.1)
      have hc_pow : ∀ k i : Fin n,
          z ^ ((k.1 + i.1) * p) = ∑ m : Fin n, φ ((c k i m) ^ p) * z ^ (m.1 * p) := by
        intro k i
        rw [pow_mul, hc_eval k i, sum_pow_prime_of_cast_eq_zero hp_prime hcharS]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_pow, ← map_pow, ← pow_mul]
      let B : Fin n → MvPolynomial (Fin (d + 1)) κ :=
        fun m ↦ ∑ k : Fin n, ∑ i : Fin n, (v a k * c k i m) ^ p * w b i
      have hprod : φ (M.det * H * H ^ p) * (a ^ p * b) =
          ∑ l : Fin n, φ (∑ m : Fin n, B m * M m l) * z ^ l.1 := by
        have h1 : φ (M.det * H * H ^ p) * (a ^ p * b) =
            (φ (H ^ p) * a ^ p) * (φ (M.det * H) * b) := by
          rw [map_mul]; ring
        rw [h1, ha_pow, hb_exp, Finset.sum_mul]
        have h2 :
            ∑ k : Fin n, φ ((v a k) ^ p) * z ^ (k.1 * p) *
                (∑ i : Fin n, φ (w b i) * z ^ (i.1 * p)) =
              ∑ k : Fin n, ∑ i : Fin n, ∑ m : Fin n,
                φ ((v a k * c k i m) ^ p * w b i) * z ^ (m.1 * p) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hki : φ ((v a k) ^ p) * z ^ (k.1 * p) * (φ (w b i) * z ^ (i.1 * p)) =
              φ ((v a k) ^ p * w b i) * z ^ ((k.1 + i.1) * p) := by
            rw [map_mul, Nat.add_mul, pow_add]; ring
          rw [hki, hc_pow k i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_pow, map_mul, map_mul, map_mul]
          ring
        rw [h2]
        have h3 :
            ∑ k : Fin n, ∑ i : Fin n, ∑ m : Fin n,
                φ ((v a k * c k i m) ^ p * w b i) * z ^ (m.1 * p) =
              ∑ m : Fin n, φ (B m) * z ^ (m.1 * p) := by
          trans ∑ k : Fin n, ∑ m : Fin n, ∑ i : Fin n,
              φ ((v a k * c k i m) ^ p * w b i) * z ^ (m.1 * p)
          · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp only [B, map_sum, Finset.sum_mul]
        rw [h3]
        have h4 :
            ∑ m : Fin n, φ (B m) * z ^ (m.1 * p) =
              ∑ m : Fin n, ∑ l : Fin n, φ (B m * M m l) * z ^ l.1 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [aeval_pow_mul_eq_sum_frobPowerMatrix hQ_monic hQ_deg hQ_z p m, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_mul, mul_assoc]
        rw [h4, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_mul, ← map_sum]
      have hv_eq : ∀ l : Fin n,
          M.det * H * H ^ p * v (a ^ p * b) l = H * ∑ m : Fin n, B m * M m l := by
        intro l
        have hv_app := congrArg v hprod
        rw [← Algebra.smul_def, v.map_smul, hI2] at hv_app
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hv_app l
      have hw_eq : ∀ r : Fin n, H ^ p * w (a ^ p * b) r = B r := by
        intro r
        have hsum_eq :
            ∑ l : Fin n, M.det * H * H ^ p * v (a ^ p * b) l * M.adjugate l r =
              ∑ l : Fin n, (H * ∑ m : Fin n, B m * M m l) * M.adjugate l r :=
          Finset.sum_congr rfl fun l _ ↦ congrArg (· * M.adjugate l r) (hv_eq l)
        have hlhs :
            ∑ l : Fin n, M.det * H * H ^ p * v (a ^ p * b) l * M.adjugate l r =
              M.det * H * (H ^ p * w (a ^ p * b) r) := by
          simp only [w, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        have hrhs :
            ∑ l : Fin n, (H * ∑ m : Fin n, B m * M m l) * M.adjugate l r =
              M.det * H * B r := by
          have hs1 :
              ∑ l : Fin n, (H * ∑ m : Fin n, B m * M m l) * M.adjugate l r =
                ∑ l : Fin n, ∑ m : Fin n, H * B m * (M m l * M.adjugate l r) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
          rw [hs1, Finset.sum_comm]
          have hs2 :
              ∑ m : Fin n, ∑ l : Fin n, H * B m * (M m l * M.adjugate l r) =
                ∑ m : Fin n, H * B m * (M * M.adjugate) m r := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.mul_sum, Matrix.mul_apply]
          rw [hs2, Matrix.mul_adjugate, Finset.sum_eq_single r]
          · simp [Matrix.smul_apply]; ring
          · intro m _ hm
            simp [Matrix.smul_apply, hm]
          · intro hmem
            exact (hmem (Finset.mem_univ r)).elim
        rw [hlhs, hrhs] at hsum_eq
        exact mul_left_cancel₀ (mul_ne_zero hMdet_ne hH_ne) hsum_eq
      have hτ_eq : ∀ r : Fin n,
          H * τ₀ (w (a ^ p * b) r) =
            ∑ k : Fin n, ∑ i : Fin n, v a k * c k i r * τ₀ (w b i) := by
        intro r
        have h1 := congrArg τ₀ (hw_eq r)
        simp only [τ₀, B, mvPolynomialFrobRetract_pow_mul, map_sum] at h1
        exact h1
      have hH_mul_eq : φ H * Λtilde (a ^ p * b) = φ H * (a * Λtilde b) := by
        have hlhs : φ H * Λtilde (a ^ p * b) =
            ∑ r : Fin n, φ (H * τ₀ (w (a ^ p * b) r)) * z ^ r.1 := by
          change φ H * (∑ r : Fin n, φ (τ₀ (w (a ^ p * b) r)) * z ^ r.1) = _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_mul, mul_assoc]
        rw [hlhs]
        have hs1 :
            ∑ r : Fin n, φ (H * τ₀ (w (a ^ p * b) r)) * z ^ r.1 =
              ∑ r : Fin n, ∑ k : Fin n, ∑ i : Fin n,
                φ (v a k) * φ (τ₀ (w b i)) * (φ (c k i r) * z ^ r.1) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hτ_eq r, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, map_mul]
          ring
        rw [hs1]
        have hs2 :
            ∑ r : Fin n, ∑ k : Fin n, ∑ i : Fin n,
                φ (v a k) * φ (τ₀ (w b i)) * (φ (c k i r) * z ^ r.1) =
              ∑ k : Fin n, ∑ i : Fin n,
                φ (v a k) * φ (τ₀ (w b i)) * (∑ r : Fin n, φ (c k i r) * z ^ r.1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
        rw [hs2]
        have hs3 :
            ∑ k : Fin n, ∑ i : Fin n,
                φ (v a k) * φ (τ₀ (w b i)) * (∑ r : Fin n, φ (c k i r) * z ^ r.1) =
              (∑ k : Fin n, φ (v a k) * z ^ k.1) *
                (∑ i : Fin n, φ (τ₀ (w b i)) * z ^ i.1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hc_eval k i, pow_add]
          ring
        rw [hs3, hI1 a]
        change (φ H * a) * Λtilde b = φ H * (a * Λtilde b)
        ring
      have hsub : φ H * (Λtilde (a ^ p * b) - a * Λtilde b) = 0 := by
        rw [mul_sub, hH_mul_eq, sub_self]
      exact sub_eq_zero.mp (hH_reg _ hsub)
    intro a b
    change Λtilde (s₀ * (a ^ p * b)) = a * Λtilde (s₀ * b)
    have hcomm : s₀ * (a ^ p * b) = a ^ p * (s₀ * b) := by ring
    rw [hcomm, hΛtilde_mul]
  · -- Property 3: `∀ k b, b ∈ 𝒮 (p * k) → Λ b ∈ 𝒮 (k + (D_H + n * (n - 1)))`
    intro k b hb
    let D_Δ : ℕ := n * (n - 1)
    let D_s0 : ℕ := (p - 1) * D_H + ((p + 1) / 2) * D_Δ
    let D_adj : ℕ := (D_Δ / 2) * (p - 1)
    let D₀ : ℕ := D_H + D_Δ
    have hQ_grad1 : ∀ j < n,
        Q.coeff j ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ ((n - j) * 1) := by
      intro j hj
      simpa [mul_one] using hQ_grad j hj
    have hΔ_deg : Δ ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ D_Δ := by
      have h := hankelDiscriminant_mem_graded
        (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ) hQ_monic hQ_deg 1 hQ_grad1
      rw [mul_one] at h
      exact h
    have hs0R_deg : s₀R ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ D_s0 := by
      have h1 : H ^ (p - 1) ∈
          MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ ((p - 1) * D_H) := by
        simpa [smul_eq_mul] using SetLike.pow_mem_graded (p - 1) hH_deg
      have h2 : Δ ^ ((p + 1) / 2) ∈
          MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (((p + 1) / 2) * D_Δ) := by
        simpa [smul_eq_mul] using SetLike.pow_mem_graded ((p + 1) / 2) hΔ_deg
      exact SetLike.mul_mem_graded h1 h2
    have hs0b_mem : s₀ * b ∈ 𝒮 (D_s0 + p * k) :=
      SetLike.mul_mem_graded (hgradφ D_s0 s₀R hs0R_deg) hb
    have hD_total : D_s0 + D_H + D_adj = p * D₀ := by
      obtain ⟨q, hq⟩ := Nat.even_mul_pred_self n
      have hD_Δ : D_Δ = 2 * q := by dsimp [D_Δ]; omega
      have hD_Δ_div : D_Δ / 2 = q := by omega
      have hp_even_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
      have hp_odd_sum : p - 1 + 2 * ((p + 1) / 2) = 2 * p := by omega
      dsimp only [D_s0, D_adj, D₀]
      rw [hD_Δ_div, hD_Δ]
      calc
        (p - 1) * D_H + (p + 1) / 2 * (2 * q) + D_H + q * (p - 1)
            = ((p - 1) + 1) * D_H + q * ((p - 1) + 2 * ((p + 1) / 2)) := by ring
        _ = p * D_H + q * (2 * p) := by rw [hp_even_sub, hp_odd_sum]
        _ = p * (D_H + 2 * q) := by ring
    have hadj_deg := adjugate_frobPowerMatrix_mem_graded
      (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ) hp_pos hQ_monic hQ_deg 1 hQ_grad1
    change ∑ i : Fin n, φ (τ₀ (w (s₀ * b) i)) * z ^ i.1 ∈ 𝒮 (k + D₀)
    refine sum_mem fun i _ ↦ ?_
    have hi_le : i.1 ≤ k + D₀ := by
      have hi_pred : i.1 ≤ n - 1 := by omega
      have hpred_le : n - 1 ≤ D_Δ := by
        calc
          n - 1 = 1 * (n - 1) := (one_mul _).symm
          _ ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn_pos
      dsimp only [D₀]
      omega
    have hw_deg : w (s₀ * b) i ∈
        MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (p * (k + D₀ - i.1)) := by
      refine sum_mem fun j _ ↦ ?_
      by_cases hj1 : D_s0 + p * k + D_H < j.1
      · rw [(hI3 (D_s0 + p * k) (s₀ * b) hs0b_mem j).1 hj1, zero_mul]
        exact zero_mem _
      · by_cases hj2 : D_adj + j.1 < i.1 * p
        · have hj2' : (n * (n - 1) / 2) * (p - 1) * 1 + j.1 * 1 < i.1 * p * 1 := by
            simpa [D_adj, D_Δ] using hj2
          rw [(hadj_deg j i).2 hj2', mul_zero]
          exact zero_mem _
        · have hv_mem := (hI3 (D_s0 + p * k) (s₀ * b) hs0b_mem j).2 (not_lt.mp hj1)
          have ha_mem' := (hadj_deg j i).1 (by simpa [D_adj, D_Δ] using not_lt.mp hj2)
          have ha_mem : M.adjugate j i ∈
              MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (D_adj + j.1 - i.1 * p) := by
            rw [mul_one, mul_one, mul_one] at ha_mem'
            exact ha_mem'
          have hmul_mem := SetLike.mul_mem_graded hv_mem ha_mem
          have hdeg_eq : (D_s0 + p * k + D_H - j.1) + (D_adj + j.1 - i.1 * p) =
              p * (k + D₀ - i.1) := by
            have hj1' : j.1 ≤ D_s0 + p * k + D_H := not_lt.mp hj1
            have hj2' : i.1 * p ≤ D_adj + j.1 := not_lt.mp hj2
            have hmul_sub : p * (k + D₀ - i.1) = p * k + p * D₀ - i.1 * p := by
              rw [Nat.mul_sub_left_distrib, mul_add, mul_comm i.1 p]
            rw [hmul_sub, ← hD_total]
            omega
          rwa [hdeg_eq] at hmul_mem
    have hτ_mem : τ₀ (w (s₀ * b) i) ∈
        MvPolynomial.homogeneousSubmodule (Fin (d + 1)) κ (k + D₀ - i.1) :=
      mvPolynomialFrobRetract_mem_homogeneousSubmodule hw_deg
    have hz_mem : z ^ i.1 ∈ 𝒮 i.1 := by
      simpa [smul_eq_mul] using SetLike.pow_mem_graded i.1 hz
    have hterm_mem := SetLike.mul_mem_graded (hgradφ _ _ hτ_mem) hz_mem
    have hsum_deg : (k + D₀ - i.1) + i.1 = k + D₀ := Nat.sub_add_cancel hi_le
    rwa [hsum_deg] at hterm_mem

end GradedFrobLift

end AlgebraicGeometry
