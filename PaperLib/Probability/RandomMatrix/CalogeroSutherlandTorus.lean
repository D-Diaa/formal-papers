module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Calogero–Sutherland Operator on the Torus

This file defines the trigonometric Calogero–Sutherland differential-difference operator
`calogeroSuthOp` acting on multivariate polynomials over `ℂ` in `d` variables, together with its
pairwise interaction operator `calogeroPairOp`.

Main results (under standard Lean axioms):
* `calogeroPairOp_mul_sub`: the algebraic identity
  `(X a - X b) * calogeroPairOp a b P = (X a + X b) * (X a * pderiv a P - X b * pderiv b P)`
  for symmetric polynomials `P`.
* `isSymmetric_calogeroSuthOp` and `isHomogeneous_calogeroSuthOp`: preservation of symmetry and
  homogeneity.
* `calogeroSuthOp_prod_X_pow` and `eq_smul_prod_pow_of_calogeroSuthOp_eq`: eigenvalue property and
  uniqueness (for `θ > 0`) of the homogeneous symmetric eigenfunction `(∏ a, X a) ^ m`.
-/

public section

noncomputable section

namespace ProbabilityTheory

open MvPolynomial

/-! ### Euler operators and pairwise Calogero–Sutherland operators -/

/-- The Euler operator `X a * ∂_a` on multivariate polynomials over a commutative ring. -/
def eulerOp {σ : Type*} {R : Type*} [CommRing R] (a : σ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun P := X a * pderiv a P
  map_add' P Q := by simp [mul_add]
  map_smul' c P := by simp [MvPolynomial.smul_eq_C_mul, mul_left_comm]

theorem eulerOp_def {σ : Type*} {R : Type*} [CommRing R] (a : σ) :
    ⇑(eulerOp a : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) = fun P ↦ X a * pderiv a P := by
  ext P
  simp [eulerOp]

theorem eulerOp_apply {σ : Type*} {R : Type*} [CommRing R] (a : σ) (P : MvPolynomial σ R) :
    eulerOp a P = X a * pderiv a P := by
  simp [eulerOp]

@[simp]
theorem eulerOp_monomial {σ : Type*} {R : Type*} [CommRing R] (a : σ) (m : σ →₀ ℕ) (c : R) :
    eulerOp a (monomial m c) = (m a : R) • monomial m c := by
  rw [eulerOp_apply, MvPolynomial.X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul R]

private theorem X_eq_monomial {σ : Type*} {R : Type*} [CommRing R] (a : σ) :
    (X a : MvPolynomial σ R) = monomial (Finsupp.single a 1) 1 := by
  simpa using (MvPolynomial.monomial_single_add (R := R) (n := a) (e := 1) (s := 0) (a := 1)).symm

@[simp]
theorem coeff_eulerOp {σ : Type*} {R : Type*} [CommRing R] (a : σ) (P : MvPolynomial σ R)
    (m : σ →₀ ℕ) : (eulerOp a P).coeff m = (m a : R) * P.coeff m := by
  rw [eulerOp_apply]
  by_cases hm : m a = 0
  · rw [X_eq_monomial, MvPolynomial.coeff_monomial_mul']
    have hnot : ¬ Finsupp.single a 1 ≤ m := by
      intro hle
      have := hle a
      simp [hm] at this
    simp [hnot, hm]
  · have hpos : 0 < m a := Nat.pos_of_ne_zero hm
    have hle : Finsupp.single a 1 ≤ m := by
      intro x
      by_cases hx : x = a
      · subst hx; simpa using Nat.succ_le_of_lt hpos
      · simp [hx]
    have hm_eq : Finsupp.single a 1 + (m - Finsupp.single a 1) = m :=
      add_tsub_cancel_of_le hle
    conv_lhs => rw [← hm_eq]
    rw [MvPolynomial.coeff_X_mul, MvPolynomial.coeff_pderiv]
    have hsub : m - Finsupp.single a 1 + Finsupp.single a 1 = m := tsub_add_cancel_of_le hle
    have hcoord : (m - Finsupp.single a 1 : σ →₀ ℕ) a + 1 = m a := by
      rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    rw [hsub, ← hcoord, Nat.cast_add, Nat.cast_one, mul_comm]

theorem rename_eulerOp {σ τ : Type*} {R : Type*} [CommRing R] (e : σ ≃ τ) (a : σ)
    (P : MvPolynomial σ R) : rename e (eulerOp a P) = eulerOp (e a) (rename e P) := by
  simp [eulerOp_apply, MvPolynomial.pderiv_rename e.injective]

theorem isHomogeneous_eulerOp {σ : Type*} {R : Type*} [CommRing R] (a : σ) {n : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous n) : (eulerOp a P).IsHomogeneous n := by
  intro d hd
  apply hP
  intro hzero
  apply hd
  rw [coeff_eulerOp, hzero, mul_zero]

private def calogeroPairMonomialOrdered {σ : Type*} [DecidableEq σ] (a b : σ) (m : σ →₀ ℕ) :
    MvPolynomial σ ℂ :=
  ((m a - m b : ℕ) : ℂ) •
    ((1 / 2 : ℂ) • (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1) +
      ∑ t ∈ Finset.Ico 1 (m a - m b),
        monomial (m - Finsupp.single a t + Finsupp.single b t) 1)

private def calogeroPairMonomial {σ : Type*} [DecidableEq σ] (a b : σ) (m : σ →₀ ℕ) :
    MvPolynomial σ ℂ :=
  if m b < m a then calogeroPairMonomialOrdered a b m
  else if m a < m b then calogeroPairMonomialOrdered b a m
  else 0

/-- Pairwise Calogero–Sutherland interaction operator acting on multivariate polynomials
over `ℂ`. On a monomial `X^m`, it returns `0` if `m a = m b`, and otherwise acts symmetrically
by `|m a - m b|` times the average of the boundary monomials plus the interior shifted monomials. -/
def calogeroPairOp {σ : Type*} [DecidableEq σ] (a b : σ) :
    MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  (MvPolynomial.basisMonomials σ ℂ).constr ℂ (calogeroPairMonomial a b)

private theorem calogeroPairOp_monomial_one_eq {σ : Type*} [DecidableEq σ] (a b : σ)
    (m : σ →₀ ℕ) : calogeroPairOp a b (monomial m 1) = calogeroPairMonomial a b m := by
  have hb : (MvPolynomial.basisMonomials σ ℂ) m = monomial m 1 :=
    congrFun (MvPolynomial.coe_basisMonomials σ ℂ) m
  rw [← hb, calogeroPairOp, (MvPolynomial.basisMonomials σ ℂ).constr_basis]

@[simp]
theorem calogeroPairOp_monomial_of_gt {σ : Type*} [DecidableEq σ] {a b : σ} {m : σ →₀ ℕ}
    (h : m b < m a) :
    calogeroPairOp a b (monomial m 1) =
      ((m a - m b : ℕ) : ℂ) •
        ((1 / 2 : ℂ) •
            (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1) +
          ∑ t ∈ Finset.Ico 1 (m a - m b),
            monomial (m - Finsupp.single a t + Finsupp.single b t) 1) := by
  rw [calogeroPairOp_monomial_one_eq, calogeroPairMonomial,
    ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), calogeroPairMonomialOrdered]

@[simp]
theorem calogeroPairOp_monomial_of_lt {σ : Type*} [DecidableEq σ] {a b : σ} {m : σ →₀ ℕ}
    (h : m a < m b) :
    calogeroPairOp a b (monomial m 1) =
      ((m b - m a : ℕ) : ℂ) •
        ((1 / 2 : ℂ) •
            (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1) +
          ∑ t ∈ Finset.Ico 1 (m b - m a),
            monomial (m - Finsupp.single b t + Finsupp.single a t) 1) := by
  rw [calogeroPairOp_monomial_one_eq, calogeroPairMonomial]
  have hnot : ¬ m b < m a := not_lt.mpr h.le
  rw [ite_eq_right_iff.mpr (fun hy ↦ (hnot hy).elim), ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
    calogeroPairMonomialOrdered, Equiv.swap_comm]

@[simp]
theorem calogeroPairOp_monomial_of_eq {σ : Type*} [DecidableEq σ] {a b : σ} {m : σ →₀ ℕ}
    (h : m a = m b) : calogeroPairOp a b (monomial m 1) = 0 := by
  rw [calogeroPairOp_monomial_one_eq, calogeroPairMonomial]
  simp [h]

theorem calogeroPairOp_monomial {σ : Type*} [DecidableEq σ] (a b : σ) (m : σ →₀ ℕ) (c : ℂ) :
    calogeroPairOp a b (monomial m c) = c • calogeroPairOp a b (monomial m 1) := by
  have hsmul : monomial m c = c • monomial m (1 : ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul]

private theorem mapDomain_equiv_eq {σ τ : Type*} (e : σ ≃ τ) (m : σ →₀ ℕ) :
    Finsupp.mapDomain e m = Finsupp.equivMapDomain e m := by
  ext y
  rw [Finsupp.mapDomain_equiv_apply, Finsupp.equivMapDomain_apply]

private theorem equivMapDomain_swap_involutive {σ : Type*} [DecidableEq σ] (a b : σ)
    (m : σ →₀ ℕ) :
    Finsupp.equivMapDomain (Equiv.swap a b) (Finsupp.equivMapDomain (Equiv.swap a b) m) = m := by
  ext x
  simp [Finsupp.equivMapDomain_apply]

private theorem calogeroPairMonomial_comm {σ : Type*} [DecidableEq σ] (a b : σ) (m : σ →₀ ℕ) :
    calogeroPairMonomial a b m = calogeroPairMonomial b a m := by
  unfold calogeroPairMonomial
  by_cases h1 : m b < m a
  · have h2 : ¬ m a < m b := not_lt.mpr h1.le
    simp [h1, h2]
  · by_cases h2 : m a < m b
    · simp [h1, h2]
    · simp [h1, h2]

theorem calogeroPairOp_comm {σ : Type*} [DecidableEq σ] (a b : σ) :
    calogeroPairOp a b = calogeroPairOp b a := by
  apply (MvPolynomial.basisMonomials σ ℂ).ext
  intro m
  have hb : (MvPolynomial.basisMonomials σ ℂ) m = monomial m 1 :=
    congrFun (MvPolynomial.coe_basisMonomials σ ℂ) m
  rw [hb, calogeroPairOp_monomial_one_eq, calogeroPairOp_monomial_one_eq,
    calogeroPairMonomial_comm]

@[simp]
theorem calogeroPairOp_self {σ : Type*} [DecidableEq σ] (a : σ) :
    calogeroPairOp a a = 0 := by
  apply (MvPolynomial.basisMonomials σ ℂ).ext
  intro m
  have hb : (MvPolynomial.basisMonomials σ ℂ) m = monomial m 1 :=
    congrFun (MvPolynomial.coe_basisMonomials σ ℂ) m
  rw [hb, LinearMap.zero_apply, calogeroPairOp_monomial_one_eq, calogeroPairMonomial]
  simp

private theorem calogeroPairMonomialOrdered_swap {σ : Type*} [DecidableEq σ] {a b : σ}
    {m : σ →₀ ℕ} (hgt : m b < m a) :
    calogeroPairMonomialOrdered b a (Finsupp.equivMapDomain (Equiv.swap a b) m) =
      calogeroPairMonomialOrdered a b m := by
  set m' := Finsupp.equivMapDomain (Equiv.swap a b) m
  have hm'a : m' a = m b := by simp [m', Finsupp.equivMapDomain_apply]
  have hm'b : m' b = m a := by simp [m', Finsupp.equivMapDomain_apply]
  have hm'' : Finsupp.equivMapDomain (Equiv.swap a b) m' = m := equivMapDomain_swap_involutive a b m
  have hne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hgt
  unfold calogeroPairMonomialOrdered
  rw [Equiv.swap_comm, hm'a, hm'b, hm'', add_comm (monomial m' 1) (monomial m 1)]
  congr 2
  refine Finset.sum_bij (fun t _ ↦ (m a - m b) - t) ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_Ico] at ht ⊢; omega
  · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Ico] at ht₁ ht₂; omega
  · intro u hu
    rw [Finset.mem_Ico] at hu
    exact ⟨(m a - m b) - u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro t ht
    rw [Finset.mem_Ico] at ht
    congr 2
    refine Finsupp.ext fun x ↦ ?_
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hxa : x = a
    · subst hxa
      simp [m', Finsupp.equivMapDomain_apply, Finsupp.single_eq_of_ne hne]
      omega
    · by_cases hxb : x = b
      · subst hxb
        simp [m', Finsupp.equivMapDomain_apply, Finsupp.single_eq_of_ne hne.symm]
        omega
      · simp [m', Finsupp.equivMapDomain_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb]

private theorem calogeroPairMonomial_swap {σ : Type*} [DecidableEq σ] (a b : σ) (m : σ →₀ ℕ) :
    calogeroPairMonomial a b (Finsupp.equivMapDomain (Equiv.swap a b) m) =
      calogeroPairMonomial a b m := by
  set m' := Finsupp.equivMapDomain (Equiv.swap a b) m
  have hm'a : m' a = m b := by simp [m', Finsupp.equivMapDomain_apply]
  have hm'b : m' b = m a := by simp [m', Finsupp.equivMapDomain_apply]
  by_cases hgt : m b < m a
  · have hlt : m' a < m' b := by rw [hm'a, hm'b]; exact hgt
    have hnot : ¬ m' b < m' a := not_lt.mpr hlt.le
    unfold calogeroPairMonomial
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hgt).elim),
      ite_eq_right_iff.mpr (fun hy ↦ (hnot hy).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn hlt).elim)]
    exact calogeroPairMonomialOrdered_swap hgt
  · by_cases hlt : m a < m b
    · have hm'' : Finsupp.equivMapDomain (Equiv.swap a b) m' = m :=
        equivMapDomain_swap_involutive a b m
      have hgt' : m' b < m' a := by rw [hm'a, hm'b]; exact hlt
      have hnot' : ¬ m b < m a := hgt
      unfold calogeroPairMonomial
      rw [ite_eq_right_iff.mpr (fun hy ↦ (hnot' hy).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn hlt).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn hgt').elim)]
      exact (calogeroPairMonomialOrdered_swap hgt').symm.trans (by rw [hm''])
    · have heq : m a = m b := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      unfold calogeroPairMonomial
      simp [hm'a, hm'b, heq]

private theorem equivMapDomain_shift_comm {σ τ : Type*} (e : σ ≃ τ) (a b : σ) (m : σ →₀ ℕ)
    {t : ℕ} (_ht : t ≤ m a) :
    Finsupp.equivMapDomain e (m - Finsupp.single a t + Finsupp.single b t) =
      Finsupp.equivMapDomain e m - Finsupp.single (e a) t + Finsupp.single (e b) t := by
  classical
  ext y
  simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
    Finsupp.equivMapDomain_apply]
  by_cases hya : y = e a
  · subst hya
    by_cases hyb : e a = e b
    · have hab : a = b := e.injective hyb
      subst hab
      simp only [Equiv.symm_apply_apply, Finsupp.single_eq_same]
    · have hab : a ≠ b := fun h ↦ hyb (congrArg e h)
      rw [Equiv.symm_apply_apply]
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab,
        Finsupp.single_eq_of_ne hyb]
  · have hxa : e.symm y ≠ a := fun h ↦ hya (by rw [← h, e.apply_symm_apply])
    by_cases hyb : y = e b
    · subst hyb
      have hba : b ≠ a := fun h ↦ hya (congrArg e h)
      rw [Equiv.symm_apply_apply]
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hba,
        Finsupp.single_eq_of_ne hya]
    · have hxb : e.symm y ≠ b := fun h ↦ hyb (by rw [← h, e.apply_symm_apply])
      simp only [Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb,
        Finsupp.single_eq_of_ne hya, Finsupp.single_eq_of_ne hyb]

private theorem rename_calogeroPairMonomialOrdered {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) {a b : σ} {m : σ →₀ ℕ} (h : m b < m a) :
    rename e (calogeroPairMonomialOrdered a b m) =
      calogeroPairMonomialOrdered (e a) (e b) (Finsupp.equivMapDomain e m) := by
  set me := Finsupp.equivMapDomain e m
  have hea : me (e a) = m a := by simp [me, Finsupp.equivMapDomain_apply]
  have heb : me (e b) = m b := by simp [me, Finsupp.equivMapDomain_apply]
  have hswap : Finsupp.equivMapDomain e (Finsupp.equivMapDomain (Equiv.swap a b) m) =
      Finsupp.equivMapDomain (Equiv.swap (e a) (e b)) me := by
    ext y
    simp only [me, Finsupp.equivMapDomain_apply]
    congr 1
    by_cases hya : y = e a
    · subst hya; simp
    · by_cases hyb : y = e b
      · subst hyb; simp
      · have ha : e.symm y ≠ a := fun h' ↦ hya (by rw [← h', e.apply_symm_apply])
        have hb : e.symm y ≠ b := fun h' ↦ hyb (by rw [← h', e.apply_symm_apply])
        simp [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hya hyb]
  have hren : ∀ s : σ →₀ ℕ,
      rename e (monomial s (1 : ℂ)) = monomial (Finsupp.equivMapDomain e s) 1 := by
    intro s
    rw [MvPolynomial.rename_monomial, mapDomain_equiv_eq]
  unfold calogeroPairMonomialOrdered
  rw [hea, heb]
  simp only [map_smul, map_add, map_sum]
  rw [hren m, hren (Finsupp.equivMapDomain (Equiv.swap a b) m), hswap]
  congr 2
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_Ico] at ht
  rw [hren, equivMapDomain_shift_comm e a b m (by omega)]

private theorem rename_calogeroPairMonomial {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (a b : σ) (m : σ →₀ ℕ) :
    rename e (calogeroPairMonomial a b m) =
      calogeroPairMonomial (e a) (e b) (Finsupp.equivMapDomain e m) := by
  set me := Finsupp.equivMapDomain e m
  have hea : me (e a) = m a := by simp [me, Finsupp.equivMapDomain_apply]
  have heb : me (e b) = m b := by simp [me, Finsupp.equivMapDomain_apply]
  unfold calogeroPairMonomial
  by_cases h1 : m b < m a
  · have h1' : me (e b) < me (e a) := by rw [hea, heb]; exact h1
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h1').elim)]
    exact rename_calogeroPairMonomialOrdered e h1
  · by_cases h2 : m a < m b
    · have h1' : ¬ me (e b) < me (e a) := by rw [hea, heb]; exact h1
      have h2' : me (e a) < me (e b) := by rw [hea, heb]; exact h2
      rw [ite_eq_right_iff.mpr (fun hy ↦ (h1 hy).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h2).elim),
        ite_eq_right_iff.mpr (fun hy ↦ (h1' hy).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h2').elim)]
      exact rename_calogeroPairMonomialOrdered e h2
    · have heq : m a = m b := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      have heq' : me (e a) = me (e b) := by rw [hea, heb, heq]
      simp [heq, heq']

theorem rename_calogeroPairOp {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (a b : σ) (P : MvPolynomial σ ℂ) :
    rename e (calogeroPairOp a b P) = calogeroPairOp (e a) (e b) (rename e P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [calogeroPairOp_monomial a b m c, MvPolynomial.rename_monomial, mapDomain_equiv_eq,
      calogeroPairOp_monomial (e a) (e b) _ c, map_smul, calogeroPairOp_monomial_one_eq,
      calogeroPairOp_monomial_one_eq, rename_calogeroPairMonomial]
  | add P Q hP hQ =>
    simp [map_add, hP, hQ]

private theorem sum_Ico_sub_telescope {σ : Type*} (a b : σ) (μ : ℕ → σ →₀ ℕ)
    (k : ℕ) (hk : 1 ≤ k)
    (hX_shift : ∀ t < k, (X b : MvPolynomial σ ℂ) * monomial (μ t) 1 =
      X a * monomial (μ (t + 1)) 1) :
    ∑ t ∈ Finset.Ico 1 k, (X a - X b : MvPolynomial σ ℂ) * monomial (μ t) 1 =
      X a * monomial (μ 1) 1 - X a * monomial (μ k) 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Finset.sum_Ico_succ_top hj, ih (fun t ht ↦ hX_shift t (Nat.lt_succ_of_lt ht))]
    have hstep : (X a - X b : MvPolynomial σ ℂ) * monomial (μ j) 1 =
        X a * monomial (μ j) 1 - X a * monomial (μ (j + 1)) 1 := by
      rw [sub_mul, hX_shift j (Nat.lt_succ_self j)]
    rw [hstep]
    ring

private theorem calogeroPairOp_mul_sub_pair_of_gt {σ : Type*} [DecidableEq σ] {a b : σ}
    {m : σ →₀ ℕ} (hgt : m b < m a) :
    (X a - X b) *
        calogeroPairOp a b (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1) =
      (X a + X b) *
        (eulerOp a (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1) -
          eulerOp b (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1)) := by
  set m' := Finsupp.equivMapDomain (Equiv.swap a b) m
  set k := m a - m b
  have hk : 1 ≤ k := Nat.sub_pos_of_lt hgt
  have hne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hgt
  let μ : ℕ → σ →₀ ℕ := fun t ↦ m - Finsupp.single a t + Finsupp.single b t
  have hμ0 : μ 0 = m := by simp [μ]
  have hμk : μ k = m' := by
    ext x
    by_cases hxa : x = a
    · subst hxa
      simp [μ, m', Finsupp.equivMapDomain_apply, Finsupp.single_eq_of_ne hne, k]
      omega
    · by_cases hxb : x = b
      · subst hxb
        simp [μ, m', Finsupp.equivMapDomain_apply, Finsupp.single_eq_of_ne hne.symm, k]
        omega
      · simp [μ, m', Finsupp.equivMapDomain_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb]
  have hshift : ∀ t < k, μ (t + 1) + Finsupp.single a 1 = μ t + Finsupp.single b 1 := by
    intro t ht
    ext x
    simp only [μ, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hxa : x = a
    · subst hxa
      simp [Finsupp.single_eq_of_ne hne]
      omega
    · by_cases hxb : x = b
      · subst hxb
        simp [Finsupp.single_eq_of_ne hne.symm]
        omega
      · simp [Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb]
  have hX_shift : ∀ t < k,
      (X b : MvPolynomial σ ℂ) * monomial (μ t) 1 = X a * monomial (μ (t + 1)) 1 := by
    intro t ht
    have h1 : (X b : MvPolynomial σ ℂ) * monomial (μ t) 1 =
        monomial (Finsupp.single b 1 + μ t) 1 := by
      simpa using (MvPolynomial.monomial_single_add (R := ℂ) (n := b) (e := 1) (s := μ t)
        (a := 1)).symm
    have h2 : (X a : MvPolynomial σ ℂ) * monomial (μ (t + 1)) 1 =
        monomial (Finsupp.single a 1 + μ (t + 1)) 1 := by
      simpa using (MvPolynomial.monomial_single_add (R := ℂ) (n := a) (e := 1) (s := μ (t + 1))
        (a := 1)).symm
    rw [h1, h2, add_comm (Finsupp.single b 1), add_comm (Finsupp.single a 1), hshift t ht]
  have htelesc :
      (X a - X b : MvPolynomial σ ℂ) * ∑ t ∈ Finset.Ico 1 k, monomial (μ t) 1 =
        X b * monomial m 1 - X a * monomial m' 1 := by
    rw [Finset.mul_sum, sum_Ico_sub_telescope a b μ k hk hX_shift, hμk, ← hμ0, hX_shift 0 hk]
  have hswap_op : calogeroPairOp a b (monomial m' 1) = calogeroPairOp a b (monomial m 1) := by
    rw [calogeroPairOp_monomial_one_eq, calogeroPairOp_monomial_one_eq, calogeroPairMonomial_swap]
  have hLHS :
      (X a - X b) * calogeroPairOp a b (monomial m 1 + monomial m' 1) =
        (k : ℂ) • ((X a + X b) * (monomial m 1 - monomial m' 1)) := by
    rw [map_add, hswap_op, ← two_smul ℂ, calogeroPairOp_monomial_of_gt hgt,
      smul_comm (2 : ℂ) ((m a - m b : ℕ) : ℂ), mul_smul_comm, smul_add, smul_smul,
      mul_one_div_cancel (by norm_num), one_smul, mul_add, mul_smul_comm, htelesc]
    congr 1
    rw [two_smul]
    ring
  have hRHS :
      (X a + X b : MvPolynomial σ ℂ) *
        (eulerOp a (monomial m 1 + monomial m' 1) - eulerOp b (monomial m 1 + monomial m' 1)) =
        (k : ℂ) • ((X a + X b) * (monomial m 1 - monomial m' 1)) := by
    have hm'a : m' a = m b := by simp [m', Finsupp.equivMapDomain_apply]
    have hm'b : m' b = m a := by simp [m', Finsupp.equivMapDomain_apply]
    simp only [map_add, eulerOp_monomial, hm'a, hm'b]
    have hdiff :
        ((m a : ℂ) • monomial m (1 : ℂ) + (m b : ℂ) • monomial m' (1 : ℂ)) -
          ((m b : ℂ) • monomial m (1 : ℂ) + (m a : ℂ) • monomial m' (1 : ℂ)) =
            (k : ℂ) • (monomial m (1 : ℂ) - monomial m' (1 : ℂ)) := by
      have hkcast : (k : ℂ) = (m a : ℂ) - (m b : ℂ) := by
        rw [Nat.cast_sub hgt.le]
      rw [hkcast, smul_sub, sub_smul, sub_smul]
      abel
    rw [hdiff, mul_smul_comm]
  exact hLHS.trans hRHS.symm

private theorem calogeroPairOp_mul_sub_pair {σ : Type*} [DecidableEq σ] (a b : σ) (m : σ →₀ ℕ) :
    (X a - X b) *
        calogeroPairOp a b (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1) =
      (X a + X b) *
        (eulerOp a (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1) -
          eulerOp b (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1)) := by
  by_cases hgt : m b < m a
  · exact calogeroPairOp_mul_sub_pair_of_gt hgt
  · by_cases hlt : m a < m b
    · set m' := Finsupp.equivMapDomain (Equiv.swap a b) m
      have hgt' : m' b < m' a := by
        simpa [m', Finsupp.equivMapDomain_apply] using hlt
      have hm'' : Finsupp.equivMapDomain (Equiv.swap a b) m' = m :=
        equivMapDomain_swap_involutive a b m
      have h := calogeroPairOp_mul_sub_pair_of_gt hgt'
      rwa [hm'', add_comm (monomial m' 1) (monomial m 1)] at h
    · have heq : m a = m b := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      set m' := Finsupp.equivMapDomain (Equiv.swap a b) m
      have heq' : m' a = m' b := by
        simp [m', Finsupp.equivMapDomain_apply, heq]
      rw [map_add, calogeroPairOp_monomial_of_eq heq, calogeroPairOp_monomial_of_eq heq',
        add_zero, mul_zero, map_add, map_add, eulerOp_monomial, eulerOp_monomial, eulerOp_monomial,
        eulerOp_monomial, heq, heq', sub_self, mul_zero]

/-- For any symmetric polynomial `P`, the pairwise Calogero–Sutherland operator satisfies
`(X a - X b) * calogeroPairOp a b P = (X a + X b) * (X a * ∂_a P - X b * ∂_b P)`. -/
theorem calogeroPairOp_mul_sub {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ ℂ}
    (hP : P.IsSymmetric) (a b : σ) :
    (X a - X b) * calogeroPairOp a b P =
      (X a + X b) * (X a * pderiv a P - X b * pderiv b P) := by
  have hswap : rename (Equiv.swap a b) P = P := hP (Equiv.swap a b)
  have hPeq : P = (1 / 2 : ℂ) • (P + rename (Equiv.swap a b) P) := by
    rw [hswap, ← two_smul ℂ P, smul_smul]
    norm_num
  have hsum :
      P + rename (Equiv.swap a b) P =
        ∑ m ∈ P.support,
          P.coeff m • (monomial m 1 + monomial (Finsupp.equivMapDomain (Equiv.swap a b) m) 1) := by
    conv_lhs => rw [P.as_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsm : monomial m (P.coeff m) = P.coeff m • monomial m 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, map_smul, MvPolynomial.rename_monomial, mapDomain_equiv_eq, smul_add]
  change (X a - X b) * calogeroPairOp a b P = (X a + X b) * (eulerOp a P - eulerOp b P)
  conv_lhs => rw [hPeq, hsum, map_smul, map_sum, mul_smul_comm, Finset.mul_sum]
  conv_rhs => rw [hPeq, hsum, map_smul, map_smul, ← smul_sub, map_sum, map_sum,
    ← Finset.sum_sub_distrib, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_smul, mul_smul_comm, ← smul_sub]
  congr 1
  exact calogeroPairOp_mul_sub_pair a b m

/-! ### The Calogero–Sutherland operator and its algebraic properties -/

/-- The trigonometric Calogero–Sutherland differential-difference operator on multivariate
polynomials in `d` variables over `ℂ`:
`∑ a, (X a ∂_a)^2 + θ ∑_{a < b} calogeroPairOp a b`. -/
def calogeroSuthOp (d : ℕ) (θ : ℂ) :
    MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ :=
  ∑ a : Fin d, (eulerOp a).comp (eulerOp a) +
    θ • ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, calogeroPairOp a b

theorem calogeroSuthOp_def (d : ℕ) (θ : ℂ) :
    calogeroSuthOp d θ =
      ∑ a : Fin d, (eulerOp a).comp (eulerOp a) +
        θ • ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, calogeroPairOp a b := by
  simp [calogeroSuthOp]

@[simp]
theorem calogeroSuthOp_apply (d : ℕ) (θ : ℂ) (P : MvPolynomial (Fin d) ℂ) :
    calogeroSuthOp d θ P =
      ∑ a : Fin d, eulerOp a (eulerOp a P) +
        θ • ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, calogeroPairOp a b P := by
  simp [calogeroSuthOp_def]

private theorem sum_Ioi_eq_half_sum {d : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin d → Fin d → M) (hcomm : ∀ a b, f a b = f b a) (hdiag : ∀ a, f a a = 0) :
    ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, f a b = (1 / 2 : ℂ) • ∑ a : Fin d, ∑ b : Fin d, f a b := by
  have hsplit : ∀ a : Fin d,
      ∑ b : Fin d, f a b = f a a + (∑ b ∈ Finset.Ioi a, f a b + ∑ b ∈ Finset.Iio a, f a b) := by
    intro a
    have hsplit' : ∑ b : Fin d, f a b = f a a + ∑ b ∈ Finset.univ.erase a, f a b :=
      (Finset.add_sum_erase Finset.univ (f a) (Finset.mem_univ a)).symm
    rw [hsplit']
    have hunion : Finset.Ioi a ∪ Finset.Iio a = Finset.univ.erase a := by
      ext b
      simp [Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, ne_comm]
    have hdisj : Disjoint (Finset.Ioi a) (Finset.Iio a) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      rw [Finset.mem_Ioi] at hb1
      rw [Finset.mem_Iio] at hb2
      exact lt_asymm hb1 hb2
    rw [← hunion, Finset.sum_union hdisj]
  have hswap : ∑ a : Fin d, ∑ b ∈ Finset.Iio a, f a b =
      ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, f a b := by
    rw [Finset.sum_comm' (t := fun a ↦ Finset.Iio a)]
    · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ hcomm a b
    · intro a b
      simp
  have hdouble : ∑ a : Fin d, ∑ b : Fin d, f a b =
      (2 : ℂ) • ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, f a b := by
    calc
      ∑ a : Fin d, ∑ b : Fin d, f a b
          = ∑ a : Fin d, (f a a + (∑ b ∈ Finset.Ioi a, f a b + ∑ b ∈ Finset.Iio a, f a b)) := by
            refine Finset.sum_congr rfl fun a _ ↦ hsplit a
      _ = ∑ a : Fin d, (∑ b ∈ Finset.Ioi a, f a b + ∑ b ∈ Finset.Iio a, f a b) := by
            simp [hdiag]
      _ = ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, f a b + ∑ a : Fin d, ∑ b ∈ Finset.Iio a, f a b :=
            Finset.sum_add_distrib
      _ = (2 : ℂ) • ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, f a b := by
            rw [hswap, ← two_smul ℂ]
  rw [hdouble, smul_smul]
  norm_num

/-- `calogeroSuthOp d θ` preserves symmetry of multivariate polynomials. -/
theorem isSymmetric_calogeroSuthOp (d : ℕ) (θ : ℂ) {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsSymmetric) : (calogeroSuthOp d θ P).IsSymmetric := by
  intro e
  have he : rename e P = P := hP e
  rw [calogeroSuthOp_apply, map_add, map_smul, map_sum]
  have h1 : ∑ a : Fin d, rename e (eulerOp a (eulerOp a P)) =
      ∑ a : Fin d, eulerOp a (eulerOp a P) := by
    simp only [rename_eulerOp, he]
    exact Equiv.sum_comp e (fun a ↦ eulerOp a (eulerOp a P))
  have h2 : rename e (∑ a : Fin d, ∑ b ∈ Finset.Ioi a, calogeroPairOp a b P) =
      ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, calogeroPairOp a b P := by
    have hcomm : ∀ a b : Fin d, calogeroPairOp a b P = calogeroPairOp b a P := fun a b ↦ by
      rw [calogeroPairOp_comm]
    have hdiag : ∀ a : Fin d, calogeroPairOp a a P = 0 := fun a ↦ by simp
    rw [sum_Ioi_eq_half_sum (fun a b ↦ calogeroPairOp a b P) hcomm hdiag,
      map_smul, map_sum]
    congr 1
    simp only [map_sum, rename_calogeroPairOp, he]
    rw [Equiv.sum_comp e (fun a ↦ ∑ b : Fin d, calogeroPairOp a (e b) P)]
    refine Finset.sum_congr rfl fun a _ ↦ Equiv.sum_comp e (fun b ↦ calogeroPairOp a b P)
  rw [h1, h2]

private theorem isHomogeneous_smul {σ : Type*} {R : Type*} [CommRing R] {n : ℕ}
    (c : R) {P : MvPolynomial σ R} (hP : P.IsHomogeneous n) : (c • P).IsHomogeneous n := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact hP.C_mul c

private theorem isHomogeneous_calogeroPairMonomialOrdered {σ : Type*} [DecidableEq σ]
    {a b : σ} {m : σ →₀ ℕ} {n : ℕ} (hdeg : m.degree = n) (hgt : m b < m a) :
    (calogeroPairMonomialOrdered a b m).IsHomogeneous n := by
  unfold calogeroPairMonomialOrdered
  refine isHomogeneous_smul _ (MvPolynomial.IsHomogeneous.add ?_ ?_)
  · refine isHomogeneous_smul _ (MvPolynomial.IsHomogeneous.add ?_ ?_)
    · exact MvPolynomial.isHomogeneous_monomial _ hdeg
    · refine MvPolynomial.isHomogeneous_monomial _ ?_
      rw [← hdeg, ← mapDomain_equiv_eq]
      exact Finsupp.degree_mapDomain (Equiv.swap a b) m
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    rw [← hdeg]
    have hle : Finsupp.single a t ≤ m := by
      intro x
      by_cases hx : x = a
      · subst hx; simp; omega
      · simp [Finsupp.single_eq_of_ne hx]
    have hadd : (m - Finsupp.single a t) + Finsupp.single a t = m := tsub_add_cancel_of_le hle
    have hd1 : (m - Finsupp.single a t).degree + t = m.degree := by
      calc
        (m - Finsupp.single a t).degree + t
            = (m - Finsupp.single a t).degree + (Finsupp.single a t).degree := by
              simp [Finsupp.degree_single]
        _ = ((m - Finsupp.single a t) + Finsupp.single a t).degree := (map_add _ _ _).symm
        _ = m.degree := by rw [hadd]
    rw [map_add, Finsupp.degree_single]
    omega

private theorem isHomogeneous_calogeroPairOp {σ : Type*} [DecidableEq σ] (a b : σ) {n : ℕ}
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous n) :
    (calogeroPairOp a b P).IsHomogeneous n := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hdeg : m.degree = n := by
    rw [Finsupp.degree]
    exact (hP.degree_eq_sum_deg_support hm).symm
  rw [calogeroPairOp_monomial]
  refine isHomogeneous_smul _ ?_
  rw [calogeroPairOp_monomial_one_eq, calogeroPairMonomial]
  split_ifs with h1 h2
  · exact isHomogeneous_calogeroPairMonomialOrdered hdeg h1
  · exact isHomogeneous_calogeroPairMonomialOrdered hdeg h2
  · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- `calogeroSuthOp d θ` preserves homogeneity of degree `n`. -/
theorem isHomogeneous_calogeroSuthOp (d : ℕ) (θ : ℂ) {n : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous n) : (calogeroSuthOp d θ P).IsHomogeneous n := by
  rw [calogeroSuthOp_apply]
  refine MvPolynomial.IsHomogeneous.add ?_ ?_
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦
      isHomogeneous_eulerOp a (isHomogeneous_eulerOp a hP)
  · refine isHomogeneous_smul _ ?_
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ ↦ isHomogeneous_calogeroPairOp a b hP

/-! ### Eigenvalue property and uniqueness of `(∏ a, X a) ^ m` -/

private theorem prod_X_pow_eq_monomial (d m : ℕ) :
    ((∏ a : Fin d, (X a : MvPolynomial (Fin d) ℂ)) ^ m) =
      monomial (Finsupp.equivFunOnFinite.symm (fun _ ↦ m)) 1 := by
  have hprod : ∀ s : Finset (Fin d),
      ∏ a ∈ s, (X a : MvPolynomial (Fin d) ℂ) = monomial (∑ a ∈ s, Finsupp.single a 1) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, X_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hprod Finset.univ, MvPolynomial.monomial_pow, one_pow]
  have hexp : m • (∑ a : Fin d, Finsupp.single a 1) =
      Finsupp.equivFunOnFinite.symm (fun _ ↦ m) := by
    ext y
    simp [Finsupp.coe_smul]
  rw [hexp]

/-- `(∏ a, X a) ^ m` is an eigenfunction of `calogeroSuthOp d θ` with eigenvalue `d * m ^ 2`. -/
theorem calogeroSuthOp_prod_X_pow (d m : ℕ) (θ : ℂ) :
    calogeroSuthOp d θ ((∏ a : Fin d, X a) ^ m) =
      ((d : ℂ) * (m : ℂ) ^ 2) • ((∏ a : Fin d, X a) ^ m) := by
  set μ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ m)
  rw [prod_X_pow_eq_monomial, calogeroSuthOp_apply]
  have hμ : ∀ a : Fin d, μ a = m := fun a ↦ by simp [μ]
  have heuler : ∑ a : Fin d, eulerOp a (eulerOp a (monomial μ (1 : ℂ))) =
      ((d : ℂ) * (m : ℂ) ^ 2) • monomial μ 1 := by
    simp only [eulerOp_monomial, map_smul, hμ, smul_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    ring_nf
  have hpair : ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, calogeroPairOp a b (monomial μ 1) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    exact calogeroPairOp_monomial_of_eq (by simp [hμ])
  rw [heuler, hpair, smul_zero, add_zero]

private def sqSum {d : ℕ} (n : Fin d →₀ ℕ) : ℕ :=
  ∑ a : Fin d, (n a) ^ 2

private theorem sqSum_shift_lt {d : ℕ} {n : Fin d →₀ ℕ} {a b : Fin d} (h : n b < n a)
    {t : ℕ} (ht : t ∈ Finset.Ico 1 (n a - n b)) :
    sqSum (n - Finsupp.single a t + Finsupp.single b t) < sqSum n := by
  rw [Finset.mem_Ico] at ht
  have hne : a ≠ b := fun h_eq ↦ by subst h_eq; exact lt_irrefl _ h
  set n' := n - Finsupp.single a t + Finsupp.single b t
  have hna : n' a = n a - t := by
    simp [n', Finsupp.single_eq_of_ne hne]
  have hnb : n' b = n b + t := by
    simp [n', Finsupp.single_eq_of_ne hne.symm]
  have hnc : ∀ c : Fin d, c ≠ a → c ≠ b → n' c = n c := fun c hca hcb ↦ by
    simp [n', Finsupp.single_eq_of_ne hca, Finsupp.single_eq_of_ne hcb]
  have hsplit : ∀ f : Fin d → ℕ,
      ∑ c : Fin d, (f c) ^ 2 =
        (f a) ^ 2 + (f b) ^ 2 + ∑ c ∈ (Finset.univ.erase a).erase b, (f c) ^ 2 := by
    intro f
    have ha : a ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ a
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb]
    ring
  have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, (n' c) ^ 2 =
      ∑ c ∈ (Finset.univ.erase a).erase b, (n c) ^ 2 := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    rw [hnc c hc.2.1 hc.1]
  rw [sqSum, sqSum, hsplit n', hsplit n, hrest]
  have h2 : (n' a) ^ 2 + (n' b) ^ 2 < (n a) ^ 2 + (n b) ^ 2 := by
    rw [hna, hnb]
    zify [show t ≤ n a by omega, show n b ≤ n a from h.le] at h ht ⊢
    nlinarith
  omega

private theorem coeff_add_apply {σ : Type*} {R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (m : σ →₀ ℕ) : (p + q).coeff m = p.coeff m + q.coeff m := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]

private theorem coeff_calogeroPairOp_monomial_eq_zero_of_gt {d : ℕ} {a b : Fin d}
    {m' n : Fin d →₀ ℕ} (hle : sqSum n ≤ sqSum m') (hnm' : n ≠ m')
    (hnm'' : n ≠ Finsupp.equivMapDomain (Equiv.swap a b) m') (hn_gt : n b < n a) :
    (calogeroPairOp a b (monomial n 1)).coeff m' = 0 := by
  rw [calogeroPairOp_monomial_of_gt hn_gt]
  have h1 : (monomial n (1 : ℂ)).coeff m' = 0 := by simp [MvPolynomial.coeff_monomial, hnm']
  have h2 : (monomial (Finsupp.equivMapDomain (Equiv.swap a b) n) (1 : ℂ)).coeff m' = 0 := by
    rw [MvPolynomial.coeff_monomial]
    have hne : Finsupp.equivMapDomain (Equiv.swap a b) n ≠ m' := by
      intro heq
      apply hnm''
      rw [← heq, equivMapDomain_swap_involutive]
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  have h3 : ∀ t ∈ Finset.Ico 1 (n a - n b),
      (monomial (n - Finsupp.single a t + Finsupp.single b t) (1 : ℂ)).coeff m' = 0 := by
    intro t ht
    rw [MvPolynomial.coeff_monomial]
    have hne : n - Finsupp.single a t + Finsupp.single b t ≠ m' := by
      intro heq
      have hlt := sqSum_shift_lt hn_gt ht
      rw [heq] at hlt
      omega
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  rw [MvPolynomial.coeff_smul, coeff_add_apply, MvPolynomial.coeff_smul,
    coeff_add_apply, MvPolynomial.coeff_sum, h1, h2, add_zero, smul_zero, zero_add,
    Finset.sum_eq_zero h3, smul_zero]

private theorem coeff_calogeroPairOp_monomial_eq_zero {d : ℕ} (a b : Fin d)
    {m' n : Fin d →₀ ℕ} (hle : sqSum n ≤ sqSum m') (hnm' : n ≠ m')
    (hnm'' : n ≠ Finsupp.equivMapDomain (Equiv.swap a b) m') :
    (calogeroPairOp a b (monomial n 1)).coeff m' = 0 := by
  by_cases hn_gt : n b < n a
  · exact coeff_calogeroPairOp_monomial_eq_zero_of_gt hle hnm' hnm'' hn_gt
  · by_cases hn_lt : n a < n b
    · rw [calogeroPairOp_comm]
      exact coeff_calogeroPairOp_monomial_eq_zero_of_gt hle hnm'
        (by simpa [Equiv.swap_comm] using hnm'') hn_lt
    · have heq : n a = n b := le_antisymm (not_lt.mp hn_gt) (not_lt.mp hn_lt)
      rw [calogeroPairOp_monomial_of_eq heq]
      simp

private theorem coeff_calogeroPairOp_of_gt_aux {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hSymm : P.IsSymmetric) {m' : Fin d →₀ ℕ} (hm' : m' ∈ P.support)
    (hmax : ∀ n ∈ P.support, sqSum n ≤ sqSum m') {a b : Fin d} (hgt : m' b < m' a) :
    (calogeroPairOp a b P).coeff m' = ((m' a - m' b : ℕ) : ℂ) * P.coeff m' := by
  set m'' := Finsupp.equivMapDomain (Equiv.swap a b) m'
  have hcoeff_m'' : P.coeff m'' = P.coeff m' := by
    have hren : rename (Equiv.swap a b) P = P := hSymm (Equiv.swap a b)
    have h1 := MvPolynomial.coeff_rename_mapDomain (Equiv.swap a b) (Equiv.swap a b).injective P m'
    rw [hren, mapDomain_equiv_eq] at h1
    exact h1
  have hm''_ne : m'' ≠ m' := by
    intro h_eq
    have := congrArg (fun f : Fin d →₀ ℕ ↦ f a) h_eq
    simp only [m'', Finsupp.equivMapDomain_apply, Equiv.symm_swap, Equiv.swap_apply_left] at this
    omega
  have hm''_supp : m'' ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_m'']
    exact MvPolynomial.mem_support_iff.mp hm'
  have hsub : ({m', m''} : Finset (Fin d →₀ ℕ)) ⊆ P.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hrew : ∀ n : Fin d →₀ ℕ,
      (calogeroPairOp a b (monomial n (P.coeff n))).coeff m' =
        P.coeff n * (calogeroPairOp a b (monomial n 1)).coeff m' := fun n ↦ by
    rw [calogeroPairOp_monomial, MvPolynomial.coeff_smul, smul_eq_mul]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [hrew]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hm''_ne.symm, hcoeff_m'']
    have hswap_op : calogeroPairOp a b (monomial m'' 1) = calogeroPairOp a b (monomial m' 1) := by
      rw [calogeroPairOp_monomial_one_eq, calogeroPairOp_monomial_one_eq,
        calogeroPairMonomial_swap]
    rw [hswap_op]
    have hsingle : (calogeroPairOp a b (monomial m' 1)).coeff m' =
        (1 / 2 : ℂ) * ((m' a - m' b : ℕ) : ℂ) := by
      rw [calogeroPairOp_monomial_of_gt hgt]
      have hno : ∀ t ∈ Finset.Ico 1 (m' a - m' b),
          (monomial (m' - Finsupp.single a t + Finsupp.single b t) (1 : ℂ)).coeff m' = 0 := by
        intro t ht
        rw [MvPolynomial.coeff_monomial]
        have hne' : m' - Finsupp.single a t + Finsupp.single b t ≠ m' := by
          intro h_eq
          have hlt' := sqSum_shift_lt hgt ht
          rw [h_eq] at hlt'
          exact lt_irrefl _ hlt'
        exact ite_eq_right_iff.mpr fun h ↦ (hne' h).elim
      rw [MvPolynomial.coeff_smul, coeff_add_apply, MvPolynomial.coeff_smul,
        coeff_add_apply, MvPolynomial.coeff_sum, Finset.sum_eq_zero hno, add_zero,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim),
        ite_eq_right_iff.mpr (fun hy ↦ (hm''_ne hy).elim), add_zero]
      simp [smul_eq_mul, mul_comm]
    rw [hsingle]
    ring
  · intro n hn hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [coeff_calogeroPairOp_monomial_eq_zero a b (hmax n hn) hnot.1 hnot.2, mul_zero]

private theorem coeff_calogeroPairOp_of_max {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hSymm : P.IsSymmetric) {m' : Fin d →₀ ℕ} (hm' : m' ∈ P.support)
    (hmax : ∀ n ∈ P.support, sqSum n ≤ sqSum m') (a b : Fin d) :
    (calogeroPairOp a b P).coeff m' =
      ((|(m' a : ℝ) - m' b| : ℝ) : ℂ) * P.coeff m' := by
  rcases lt_trichotomy (m' a) (m' b) with hlt | heq | hgt
  · rw [calogeroPairOp_comm, coeff_calogeroPairOp_of_gt_aux hSymm hm' hmax hlt]
    have habs : |(m' a : ℝ) - m' b| = ((m' b - m' a : ℕ) : ℝ) := by
      rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt)), neg_sub, Nat.cast_sub hlt.le]
    rw [habs, Complex.ofReal_natCast]
  · have hm'' : Finsupp.equivMapDomain (Equiv.swap a b) m' = m' := by
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [Finsupp.equivMapDomain_apply, heq]
      · by_cases hxb : x = b
        · subst hxb; simp [Finsupp.equivMapDomain_apply, heq]
        · simp [Finsupp.equivMapDomain_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    have hrew : ∀ n : Fin d →₀ ℕ,
        (calogeroPairOp a b (monomial n (P.coeff n))).coeff m' =
          P.coeff n * (calogeroPairOp a b (monomial n 1)).coeff m' := fun n ↦ by
      rw [calogeroPairOp_monomial, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    simp_rw [hrew]
    have hsum0 : ∑ n ∈ P.support, P.coeff n * (calogeroPairOp a b (monomial n 1)).coeff m' = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      by_cases hn' : n = m'
      · subst hn'
        rw [calogeroPairOp_monomial_of_eq heq]
        simp
      · rw [coeff_calogeroPairOp_monomial_eq_zero a b (hmax n hn) hn' (by rwa [hm'']), mul_zero]
    rw [hsum0, heq]
    simp
  · rw [coeff_calogeroPairOp_of_gt_aux hSymm hm' hmax hgt]
    have habs : |(m' a : ℝ) - m' b| = ((m' a - m' b : ℕ) : ℝ) := by
      rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt)), Nat.cast_sub hgt.le]
    rw [habs, Complex.ofReal_natCast]

private theorem sum_Ioi_sq_sub {d : ℕ} (x : Fin d → ℝ) :
    ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, (x a - x b) ^ 2 =
      (d : ℝ) * ∑ a : Fin d, (x a) ^ 2 - (∑ a : Fin d, x a) ^ 2 := by
  have hsub_sq : ∀ a b : Fin d, (x a - x b) ^ 2 = x a ^ 2 - 2 * (x a * x b) + x b ^ 2 :=
    fun a b ↦ by ring
  have hfull : ∑ a : Fin d, ∑ b : Fin d, (x a - x b) ^ 2 =
      2 * ((d : ℝ) * ∑ a : Fin d, (x a) ^ 2 - (∑ a : Fin d, x a) ^ 2) := by
    simp_rw [hsub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hcomm : ∀ a b : Fin d, (x a - x b) ^ 2 = (x b - x a) ^ 2 := fun a b ↦ by ring
  have hsplit : ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, (x a - x b) ^ 2 =
      (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, (x a - x b) ^ 2 := by
    have hs := sum_Ioi_eq_half_sum (fun a b ↦ ((x a - x b) ^ 2 : ℂ))
      (fun a b ↦ by exact_mod_cast hcomm a b) (fun a ↦ by simp)
    have hs_real : (((∑ a : Fin d, ∑ b ∈ Finset.Ioi a, (x a - x b) ^ 2 : ℝ) : ℂ)) =
        ((((1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, (x a - x b) ^ 2 : ℝ) : ℂ)) := by
      simpa using hs
    exact Complex.ofReal_inj.mp hs_real
  rw [hsplit, hfull]
  ring

/-- Any symmetric homogeneous polynomial of degree `m * d` that is an eigenfunction of
`calogeroSuthOp d θ` (for `θ > 0`) with eigenvalue `d * m ^ 2` is a scalar multiple of
`(∏ a, X a) ^ m`. -/
theorem eq_smul_prod_pow_of_calogeroSuthOp_eq {d m : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {P : MvPolynomial (Fin d) ℂ} (hSymm : P.IsSymmetric) (hHom : P.IsHomogeneous (m * d))
    (hEig : calogeroSuthOp d (θ : ℂ) P = ((d : ℂ) * (m : ℂ) ^ 2) • P) :
    ∃ c : ℂ, P = c • ((∏ a : Fin d, X a) ^ m) := by
  by_cases hP0 : P = 0
  · exact ⟨0, by simp [hP0]⟩
  by_cases hd : d = 0
  · subst hd
    refine ⟨P.coeff 0, ?_⟩
    ext n
    have hn0 : n = 0 := Subsingleton.elim n 0
    subst hn0
    simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
  obtain ⟨m', hm', hmax⟩ := Finset.exists_max_image P.support sqSum hne
  have hdeg_eq : ∀ n ∈ P.support, ∑ a : Fin d, n a = m * d := by
    intro n hn
    have h1 := hHom.degree_eq_sum_deg_support hn
    have h2 : ∑ a ∈ n.support, n a = ∑ a : Fin d, n a := by
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
      simpa using ha
    omega
  have hcoeff_op : (calogeroSuthOp d (θ : ℂ) P).coeff m' =
      ((d : ℂ) * (m : ℂ) ^ 2) * P.coeff m' := by
    rw [hEig, MvPolynomial.coeff_smul, smul_eq_mul]
  have hcoeff_direct : (calogeroSuthOp d (θ : ℂ) P).coeff m' =
      (((∑ a : Fin d, (m' a : ℝ) ^ 2 +
          θ * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, |(m' a : ℝ) - m' b| : ℝ) : ℂ)) *
        P.coeff m' := by
    rw [calogeroSuthOp_apply, coeff_add_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
    have h1 : ∑ a : Fin d, (eulerOp a (eulerOp a P)).coeff m' =
        (∑ a : Fin d, (m' a : ℂ) ^ 2) * P.coeff m' := by
      simp only [coeff_eulerOp, sq, Finset.sum_mul, mul_assoc]
    have h2 : ∑ a : Fin d, (∑ b ∈ Finset.Ioi a, calogeroPairOp a b P).coeff m' =
        (∑ a : Fin d, ∑ b ∈ Finset.Ioi a, ((|(m' a : ℝ) - m' b| : ℝ) : ℂ)) * P.coeff m' := by
      simp_rw [MvPolynomial.coeff_sum, coeff_calogeroPairOp_of_max hSymm hm' hmax,
        ← Finset.sum_mul]
    rw [h1, h2]
    push_cast
    ring
  have hm'_nz : P.coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
  have heq_C : (((∑ a : Fin d, (m' a : ℝ) ^ 2 +
      θ * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, |(m' a : ℝ) - m' b| : ℝ) : ℂ)) =
      (((d : ℝ) * (m : ℝ) ^ 2 : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hm'_nz
    rw [← hcoeff_direct, hcoeff_op]
    push_cast
    ring
  have heq_R : ∑ a : Fin d, (m' a : ℝ) ^ 2 +
      θ * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, |(m' a : ℝ) - m' b| = (d : ℝ) * (m : ℝ) ^ 2 :=
    Complex.ofReal_inj.mp heq_C
  have hvar_m' : (d : ℝ) * ∑ a : Fin d, (m' a : ℝ) ^ 2 - ((d : ℝ) * (m : ℝ)) ^ 2 =
      ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, ((m' a : ℝ) - m' b) ^ 2 := by
    have hsum_m' : ∑ a : Fin d, (m' a : ℝ) = (d : ℝ) * (m : ℝ) := by
      exact_mod_cast (hdeg_eq m' hm').trans (mul_comm m d)
    rw [← hsum_m']
    exact (sum_Ioi_sq_sub (fun a ↦ (m' a : ℝ))).symm
  have hsq_ge : (d : ℝ) * (m : ℝ) ^ 2 ≤ ∑ a : Fin d, (m' a : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, ((m' a : ℝ) - m' b) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
    rw [← hvar_m'] at hnonneg
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    nlinarith
  have hpair_zero : ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, |(m' a : ℝ) - m' b| = 0 := by
    have hnonneg : 0 ≤ ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, |(m' a : ℝ) - m' b| :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _
    nlinarith
  have hm'_sq : ∑ a : Fin d, (m' a : ℝ) ^ 2 = (d : ℝ) * (m : ℝ) ^ 2 := by
    rw [hpair_zero, mul_zero, add_zero] at heq_R
    exact heq_R
  have hsqSum_m' : sqSum m' = d * m ^ 2 := by
    exact_mod_cast hm'_sq
  set μ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ m)
  have hsupp_sub : P.support ⊆ {μ} := by
    intro n hn
    rw [Finset.mem_singleton]
    have hle_n : sqSum n ≤ d * m ^ 2 := hsqSum_m' ▸ hmax n hn
    have hsum_n : ∑ a : Fin d, (n a : ℝ) = (d : ℝ) * (m : ℝ) := by
      exact_mod_cast (hdeg_eq n hn).trans (mul_comm m d)
    have hvar_n : ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, ((n a : ℝ) - n b) ^ 2 =
        (d : ℝ) * ∑ a : Fin d, (n a : ℝ) ^ 2 - ((d : ℝ) * (m : ℝ)) ^ 2 := by
      rw [← hsum_n]
      exact sum_Ioi_sq_sub (fun a ↦ (n a : ℝ))
    have hle_n_R : ∑ a : Fin d, (n a : ℝ) ^ 2 ≤ (d : ℝ) * (m : ℝ) ^ 2 := by
      exact_mod_cast hle_n
    have hvar_le : ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, ((n a : ℝ) - n b) ^ 2 ≤ 0 := by
      rw [hvar_n]
      have hd_real : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    have hvar_eq0 : ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, ((n a : ℝ) - n b) ^ 2 = 0 :=
      le_antisymm hvar_le (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
    have hall_eq : ∀ a b : Fin d, n a = n b := by
      have hterm0 : ∀ a : Fin d, ∀ b ∈ Finset.Ioi a, ((n a : ℝ) - n b) ^ 2 = 0 := by
        intro a b hb
        have := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ sq_nonneg ((n i : ℝ) - n j)) |>.mp hvar_eq0 a
            (Finset.mem_univ a)
        exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
          sq_nonneg ((n a : ℝ) - n j)) |>.mp this b hb
      intro a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · have h0 := hterm0 a b (Finset.mem_Ioi.mpr hab)
        have hsub0 : (n a : ℝ) - n b = 0 := sq_eq_zero_iff.mp h0
        exact Nat.cast_injective (sub_eq_zero.mp hsub0)
      · rfl
      · have h0 := hterm0 b a (Finset.mem_Ioi.mpr hba)
        have hsub0 : (n b : ℝ) - n a = 0 := sq_eq_zero_iff.mp h0
        exact (Nat.cast_injective (sub_eq_zero.mp hsub0)).symm
    ext a
    have hsum_const : ∑ b : Fin d, n b = d * n a := by
      simp_rw [hall_eq _ a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hprod_eq : d * n a = d * m := by
      rw [← hsum_const, hdeg_eq n hn, mul_comm]
    have hna : n a = m := Nat.eq_of_mul_eq_mul_left hd_pos hprod_eq
    simp [μ, hna]
  refine ⟨P.coeff μ, ?_⟩
  rw [prod_X_pow_eq_monomial]
  change P = P.coeff μ • monomial μ 1
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [P.as_sum]
  by_cases hμ : μ ∈ P.support
  · have hsub' : P.support = {μ} :=
      Finset.Subset.antisymm hsupp_sub (Finset.singleton_subset_iff.mpr hμ)
    rw [hsub', Finset.sum_singleton]
  · have hemp : P.support = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      have := hsupp_sub hn
      rw [Finset.mem_singleton] at this
      subst this
      exact hμ hn
    rw [hemp, Finset.sum_empty]
    simp [MvPolynomial.notMem_support_iff.mp hμ]

end ProbabilityTheory

end
