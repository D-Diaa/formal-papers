/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Total-Degree Division, Linear Shears, and Field-Extension Descent

This module provides the multivariate polynomial preliminaries for effective linear-system and
ideal-membership bounds over fields, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Last-variable equivalence and basic total-degree identities**: `lastVarEquiv` identifying
   `MvPolynomial (Fin (n + 1)) R` with `Polynomial (MvPolynomial (Fin n) R)`, exact additivity of
   `totalDegree` for nonzero products over an integral domain, and total-degree/last-variable-degree
   bounds under `lastVarEquiv`.
2. **Total-degree-preserving monic division**: Euclidean division in `X_n` by a polynomial monic
   of full total degree `δ` in `X_n`, preserving `totalDegree` of the remainder and bounding the
   quotient by `deg(h) - δ`.
3. **Linear coordinate shears over infinite fields**: nonvanishing of nonzero polynomials over an
   infinite field and existence of a `totalDegree`-preserving `L`-algebra automorphism making a
   nonzero polynomial monic of full degree in `X_n`.
4. **Field-extension descent**: descending a bounded-degree solution of `M x = b` from an
   extension field `L / K` back to `K`.

## Main definitions

* `PaperLib.RingTheory.MvPolynomial.lastVarEquiv`: `R`-algebra isomorphism identifying
  `MvPolynomial (Fin (n + 1)) R` with `Polynomial (MvPolynomial (Fin n) R)` in the last variable.

## Main results

* `PaperLib.RingTheory.MvPolynomial.totalDegree_mul_of_ne_zero`: exact additivity of total degree
  for nonzero polynomials over an integral domain.
* `PaperLib.RingTheory.MvPolynomial.totalDegree_coeff_lastVarEquiv_add_le`,
  `PaperLib.RingTheory.MvPolynomial.totalDegree_coeff_lastVarEquiv_le`,
  `PaperLib.RingTheory.MvPolynomial.natDegree_lastVarEquiv_le`,
  `PaperLib.RingTheory.MvPolynomial.totalDegree_lastVarEquiv_symm_le`: degree bounds relating
  `totalDegree` and `lastVarEquiv`.
* `PaperLib.RingTheory.MvPolynomial.exists_div_monic_lastVar_totalDegree_le`:
  total-degree-preserving division by a polynomial monic of full degree in the last variable.
* `PaperLib.RingTheory.MvPolynomial.exists_eval_ne_zero_of_infinite`,
  `PaperLib.RingTheory.MvPolynomial.exists_monic_lastVar_shear`: nonvanishing over infinite fields
  and degree-preserving monicizing linear shear.
* `PaperLib.RingTheory.MvPolynomial.exists_mulVec_totalDegree_le_of_fieldExtension`: field-extension
  descent for bounded-degree linear systems.

## References

* Grete Hermann, *Die Frage der endlich vielen Schritte in der Theorie der Polynomideale*,
  Math. Ann. **95** (1926), 736–788, DOI `10.1007/BF01206635`.
* Abraham Seidenberg, *Constructions in algebra*, Trans. Amer. Math. Soc. **197** (1974),
  273–313, DOI `10.1090/S0002-9947-1974-0349648-2`.

## Tags

Hermann-Seidenberg, multivariate polynomial, total degree, linear shear, field descent
-/

public section

namespace PaperLib.RingTheory.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Last-Variable Equivalence and Basic Total-Degree Identities -/

section TotalDegree

/-- The `R`-algebra isomorphism viewing `MvPolynomial (Fin (n + 1)) R` as univariate polynomials
in the last variable `X (Fin.last n)` with coefficients in `MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def lastVarEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (MvPolynomial.renameEquiv R (finSuccEquiv' (Fin.last n))).trans
    (MvPolynomial.optionEquivLeft R (Fin n))

@[simp]
lemma lastVarEquiv_C {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    lastVarEquiv R n (C r) = Polynomial.C (C r) := by
  simp [lastVarEquiv]

@[simp]
lemma lastVarEquiv_X_last {R : Type*} [CommSemiring R] (n : ℕ) :
    lastVarEquiv R n (X (Fin.last n)) = Polynomial.X := by
  simp [lastVarEquiv]

@[simp]
lemma lastVarEquiv_X_castSucc {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) :
    lastVarEquiv R n (X (Fin.castSucc j)) = Polynomial.C (X j) := by
  simp [lastVarEquiv, finSuccEquiv'_below (Fin.castSucc_lt_last j)]

@[simp]
lemma lastVarEquiv_symm_C_C {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    (lastVarEquiv R n).symm (Polynomial.C (C r)) = C r := by
  simp [lastVarEquiv]

@[simp]
lemma lastVarEquiv_symm_X {R : Type*} [CommSemiring R] (n : ℕ) :
    (lastVarEquiv R n).symm Polynomial.X = X (Fin.last n) := by
  simp [lastVarEquiv]

@[simp]
lemma lastVarEquiv_symm_C_X {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) :
    (lastVarEquiv R n).symm (Polynomial.C (X j)) = X (Fin.castSucc j) := by
  simp [lastVarEquiv]

private lemma totalDegree_finset_sum_le {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i ↦ (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (totalDegree_add _ _).trans (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private lemma totalDegree_finset_prod_le {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma homogeneousComponent_add_mul {R σ : Type*} [CommSemiring R]
    (c u : MvPolynomial σ R) :
    homogeneousComponent (c.totalDegree + u.totalDegree) (c * u) =
      homogeneousComponent c.totalDegree c * homogeneousComponent u.totalDegree u := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : Finsupp.degree m = c.totalDegree + u.totalDegree
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hc : c.coeff a = 0
    · simp [hc]
    · by_cases hu : u.coeff b = 0
      · simp [hu]
      · have hle1 : Finsupp.degree a ≤ c.totalDegree := by
          rw [Finsupp.degree_apply]
          exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e)
            (MvPolynomial.mem_support_iff.mpr hc)
        have hle2 : Finsupp.degree b ≤ u.totalDegree := by
          rw [Finsupp.degree_apply]
          exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e)
            (MvPolynomial.mem_support_iff.mpr hu)
        have hsum : Finsupp.degree a + Finsupp.degree b = c.totalDegree + u.totalDegree := by
          rw [← map_add Finsupp.degree, hab, hm]
        have h1 : Finsupp.degree a = c.totalDegree := by omega
        have h2 : Finsupp.degree b = u.totalDegree := by omega
        simp [h1, h2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
    have hprod : (homogeneousComponent c.totalDegree c *
        homogeneousComponent u.totalDegree u).IsHomogeneous (c.totalDegree + u.totalDegree) :=
      (homogeneousComponent_isHomogeneous c.totalDegree c).mul
        (homogeneousComponent_isHomogeneous u.totalDegree u)
    exact (hprod.coeff_eq_zero hm).symm

private lemma homogeneousComponent_totalDegree_ne_zero' {R σ : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  classical
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (fun s ↦ s.sum fun _ e ↦ e) hne
  have hdeg : Finsupp.degree m = f.totalDegree := by
    rw [Finsupp.degree_apply]
    exact le_antisymm
      (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)
      (Finset.sup_le fun b hb ↦ hmax b hb)
  intro h0
  have hc : (homogeneousComponent f.totalDegree f).coeff m = 0 := by rw [h0]; rfl
  rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h hdeg).elim)] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

/-- Over an integral domain `R`, total degree is strictly additive on nonzero products:
`(f * g).totalDegree = f.totalDegree + g.totalDegree`. -/
theorem totalDegree_mul_of_ne_zero {R σ : Type*} [CommRing R] [IsDomain R]
    {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree := by
  refine le_antisymm (totalDegree_mul f g) ?_
  have htop_ne : homogeneousComponent (f.totalDegree + g.totalDegree) (f * g) ≠ 0 := by
    rw [homogeneousComponent_add_mul]
    exact mul_ne_zero (homogeneousComponent_totalDegree_ne_zero' hf)
      (homogeneousComponent_totalDegree_ne_zero' hg)
  have hne : ∃ m, (homogeneousComponent (f.totalDegree + g.totalDegree) (f * g)).coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact htop_ne (by ext m; exact h m)
  obtain ⟨m, hm⟩ := hne
  rw [coeff_homogeneousComponent] at hm
  by_cases hdeg : Finsupp.degree m = f.totalDegree + g.totalDegree
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hdeg).elim)] at hm
    have hmem : m ∈ (f * g).support := MvPolynomial.mem_support_iff.mpr hm
    rw [← hdeg, Finsupp.degree_apply]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
  · exfalso
    rw [ite_eq_right_iff.mpr (fun h ↦ (hdeg h).elim)] at hm
    exact hm rfl

private lemma lastVarEquiv_symm_C {R : Type*} [CommSemiring R] {n : ℕ}
    (a : MvPolynomial (Fin n) R) :
    (lastVarEquiv R n).symm (Polynomial.C a) = rename Fin.castSucc a := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => simp [map_mul, hp]

private lemma mapDomain_castSucc_add_single_last {n : ℕ} (α : Fin n →₀ ℕ) (m : ℕ) :
    Finsupp.mapDomain Fin.castSucc α + Finsupp.single (Fin.last n) m =
      Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑α) m) := by
  classical
  ext i
  have hsum_eval : ∀ (s : Finset (Fin n)) (g : Fin n → (Fin (n + 1) →₀ ℕ)) (k : Fin (n + 1)),
      (∑ x ∈ s, g x) k = ∑ x ∈ s, g x k := by
    intro s g k
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hzero : (Finsupp.mapDomain Fin.castSucc α) (Fin.last n) = 0 := by
      change (∑ x ∈ α.support, Finsupp.single x.castSucc (α x)) (Fin.last n) = 0
      rw [hsum_eval]
      exact Finset.sum_eq_zero fun x _ ↦ Finsupp.single_eq_of_ne (Fin.castSucc_ne_last x).symm
    rw [Finsupp.add_apply, hzero, zero_add, Finsupp.single_eq_same]
    simp
  · have hval : (Finsupp.mapDomain Fin.castSucc α) j.castSucc = α j := by
      change (∑ x ∈ α.support, Finsupp.single x.castSucc (α x)) j.castSucc = α j
      rw [hsum_eval]
      by_cases hj : j ∈ α.support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hne
          exact Finsupp.single_eq_of_ne (fun h ↦ hne (Fin.castSucc_injective n h).symm)
        · intro hnot; exact (hnot hj).elim
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hj]
        intro x hx
        have hne : x ≠ j := fun h ↦ hj (h ▸ hx)
        exact Finsupp.single_eq_of_ne (fun h ↦ hne (Fin.castSucc_injective n h).symm)
    rw [Finsupp.add_apply, hval, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j)]
    simp

private lemma coeff_lastVarEquiv_symm_snoc {R : Type*} [CommSemiring R] {n : ℕ}
    (g : Polynomial (MvPolynomial (Fin n) R)) (j : ℕ) (β : Fin n →₀ ℕ) :
    ((lastVarEquiv R n).symm g).coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑β) j)) =
      (g.coeff j).coeff β := by
  classical
  induction g using Polynomial.induction_on' generalizing j with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, lastVarEquiv_symm_C,
      lastVarEquiv_symm_X]
    induction a using MvPolynomial.induction_on' with
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        ha₁, ha₂]
    | monomial α r =>
      rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
        mapDomain_castSucc_add_single_last]
      simp only [coeff_monomial, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : j = m
      · subst hm
        simp only [ite_true]
        have heq : (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑α) j) =
            Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑β) j)) ↔ α = β := by
          constructor
          · intro h
            ext i
            have := congr_arg (fun f : Fin (n + 1) →₀ ℕ ↦ f i.castSucc) h
            simpa using this
          · rintro rfl; rfl
        simp [heq]
      · simp only [hm, ite_false, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        rw [ite_eq_right_iff]
        intro h
        have := congr_arg (fun f : Fin (n + 1) →₀ ℕ ↦ f (Fin.last n)) h
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.snoc_last] at this
        exact (hm this.symm).elim

private lemma coeff_lastVarEquiv_eq {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (j : ℕ) (β : Fin n →₀ ℕ) :
    ((lastVarEquiv R n f).coeff j).coeff β =
      f.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑β) j)) := by
  exact (coeff_lastVarEquiv_symm_snoc (lastVarEquiv R n f) j β).symm.trans (by simp)

private lemma degree_snoc {n : ℕ} (β : Fin n →₀ ℕ) (j : ℕ) :
    (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑β) j)).sum (fun _ e ↦ e) =
      β.sum (fun _ e ↦ e) + j := by
  simp [Finsupp.sum_fintype, Fin.sum_univ_castSucc]

private lemma eq_snoc_of_finsupp {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    e = Finsupp.equivFunOnFinite.symm
      (Fin.snoc (⇑(Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ e i.castSucc)))
        (e (Fin.last n))) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- In `lastVarEquiv R n f`, for any nonzero coefficient `a_j = (lastVarEquiv R n f).coeff j`,
we have `a_j.totalDegree + j ≤ f.totalDegree`. -/
theorem totalDegree_coeff_lastVarEquiv_add_le {R : Type*} [CommSemiring R] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) R} {j : ℕ}
    (hj : (lastVarEquiv R n f).coeff j ≠ 0) :
    ((lastVarEquiv R n f).coeff j).totalDegree + j ≤ f.totalDegree := by
  classical
  let a := (lastVarEquiv R n f).coeff j
  have hne : a.support.Nonempty := MvPolynomial.support_nonempty.mpr hj
  obtain ⟨β, hβ, hmax⟩ := Finset.exists_max_image a.support (fun s ↦ s.sum fun _ e ↦ e) hne
  have hdeg_a : a.totalDegree = β.sum (fun _ e ↦ e) :=
    le_antisymm (Finset.sup_le fun b hb ↦ hmax b hb)
      (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hβ)
  have hc : f.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑β) j)) ≠ 0 := by
    rw [← coeff_lastVarEquiv_eq]
    exact MvPolynomial.mem_support_iff.mp hβ
  have hle : (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑β) j)).sum (fun _ e ↦ e) ≤
      f.totalDegree :=
    Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ ↦ s.sum fun _ e ↦ e)
      (MvPolynomial.mem_support_iff.mpr hc)
  rw [degree_snoc] at hle
  change a.totalDegree + j ≤ f.totalDegree
  rw [hdeg_a]
  exact hle

/-- Every coefficient of `lastVarEquiv R n f` has total degree at most `f.totalDegree`. -/
theorem totalDegree_coeff_lastVarEquiv_le {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (j : ℕ) :
    ((lastVarEquiv R n f).coeff j).totalDegree ≤ f.totalDegree := by
  by_cases hj : (lastVarEquiv R n f).coeff j = 0
  · simp [hj]
  · have h := totalDegree_coeff_lastVarEquiv_add_le hj
    omega

/-- The degree of `f` in the last variable `X_n` is at most `f.totalDegree`. -/
theorem natDegree_lastVarEquiv_le {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    (lastVarEquiv R n f).natDegree ≤ f.totalDegree := by
  by_cases hf : lastVarEquiv R n f = 0
  · simp [hf]
  · have hlc : (lastVarEquiv R n f).coeff (lastVarEquiv R n f).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hf
    have h := totalDegree_coeff_lastVarEquiv_add_le hlc
    omega

/-- Conversely, if `g : Polynomial (MvPolynomial (Fin n) R)` has `g.natDegree ≤ m` and every
coefficient `(g.coeff j).totalDegree ≤ B`, then `((lastVarEquiv R n).symm g).totalDegree ≤ B + m`.
-/
theorem totalDegree_lastVarEquiv_symm_le {R : Type*} [CommSemiring R] {n : ℕ}
    {g : Polynomial (MvPolynomial (Fin n) R)} {B m : ℕ} (hm : g.natDegree ≤ m)
    (hB : ∀ j ≤ m, (g.coeff j).totalDegree ≤ B) :
    ((lastVarEquiv R n).symm g).totalDegree ≤ B + m := by
  refine Finset.sup_le fun e he ↦ ?_
  have hc : ((lastVarEquiv R n).symm g).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  let β : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ e i.castSucc)
  let j : ℕ := e (Fin.last n)
  have he_eq : e = Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑β) j) := eq_snoc_of_finsupp e
  rw [he_eq, coeff_lastVarEquiv_symm_snoc] at hc
  have hj_le : j ≤ m :=
    (Polynomial.le_natDegree_of_ne_zero (fun h0 ↦ hc (by simp [h0]))).trans hm
  have hβ_le : β.sum (fun _ k ↦ k) ≤ B :=
    (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k)
      (MvPolynomial.mem_support_iff.mpr hc)).trans (hB j hj_le)
  rw [he_eq, degree_snoc]
  exact Nat.add_le_add hβ_le hj_le

/-- In one variable `Fin 1`, total degree equals `natDegree` under `lastVarEquiv R 0`. -/
theorem totalDegree_finOne_eq_natDegree {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 1) R) :
    f.totalDegree = (lastVarEquiv R 0 f).natDegree := by
  refine le_antisymm ?_ (natDegree_lastVarEquiv_le f)
  have h := totalDegree_lastVarEquiv_symm_le (g := lastVarEquiv R 0 f) (B := 0) le_rfl
    fun _ _ ↦ Finset.sup_le fun _ _ ↦ by simp [Finsupp.sum_fintype]
  simpa using h

end TotalDegree

/-! ### 2. Total-Degree-Preserving Division by a Full-Degree Monic Polynomial -/

section MonicDivision

/-- **Total-degree-preserving division by a full-degree monic polynomial**: if
`g : MvPolynomial (Fin (n + 1)) R` has total degree `δ` and is monic of degree `δ` in `X_n` under
`lastVarEquiv R n`, then every `h` can be written `h = q * g + r` with `(lastVarEquiv R n r)`
of degree `< δ` (or `r = 0` when `δ = 0`), `r.totalDegree ≤ h.totalDegree`, and
`q.totalDegree ≤ h.totalDegree - δ` (with `q = 0, r = h` when `h.totalDegree < δ`). -/
theorem exists_div_monic_lastVar_totalDegree_le {R : Type*} [CommRing R] {n δ : ℕ}
    {g : MvPolynomial (Fin (n + 1)) R} (hgdeg : g.totalDegree = δ)
    (hgmon : (lastVarEquiv R n g).Monic) (hgnat : (lastVarEquiv R n g).natDegree = δ)
    (h : MvPolynomial (Fin (n + 1)) R) :
    ∃ q r : MvPolynomial (Fin (n + 1)) R,
      h = q * g + r ∧
      (1 ≤ δ → (lastVarEquiv R n r).natDegree < δ) ∧
      (δ = 0 → r = 0) ∧
      r.totalDegree ≤ h.totalDegree ∧
      (δ ≤ h.totalDegree → q.totalDegree ≤ h.totalDegree - δ) ∧
      (h.totalDegree < δ → q = 0 ∧ r = h) := by
  by_cases hδ : δ = 0
  · subst hδ
    have hg1 : lastVarEquiv R n g = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hgmon hgnat
    have hg_eq : g = 1 := (lastVarEquiv R n).injective (by simpa using hg1)
    refine ⟨h, 0, by simp [hg_eq], fun h1 ↦ by omega, fun _ ↦ rfl, by simp, ?_, fun hlt ↦ by omega⟩
    intro _; simp
  · have hδ_pos : 1 ≤ δ := Nat.pos_of_ne_zero hδ
    suffices main : ∀ m : ℕ, ∀ h' : MvPolynomial (Fin (n + 1)) R,
        (lastVarEquiv R n h').natDegree ≤ m →
        ∃ q r : MvPolynomial (Fin (n + 1)) R,
          h' = q * g + r ∧
          (lastVarEquiv R n r).natDegree < δ ∧
          r.totalDegree ≤ h'.totalDegree ∧
          (δ ≤ h'.totalDegree → q.totalDegree ≤ h'.totalDegree - δ) ∧
          (h'.totalDegree < δ → q = 0 ∧ r = h') by
      obtain ⟨q, r, hqr, hrm, hrtot, hqtot, hlt⟩ := main (lastVarEquiv R n h).natDegree h le_rfl
      exact ⟨q, r, hqr, fun _ ↦ hrm, fun h0 ↦ (hδ h0).elim, hrtot, hqtot, hlt⟩
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro h' hm
      by_cases hmδ : (lastVarEquiv R n h').natDegree < δ
      · refine ⟨0, h', by simp, hmδ, le_rfl, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
        intro _; simp
      · have hdeg_ge : δ ≤ (lastVarEquiv R n h').natDegree := Nat.le_of_not_lt hmδ
        have h'nat_ge_1 : 1 ≤ (lastVarEquiv R n h').natDegree := hδ_pos.trans hdeg_ge
        have h'tot_ge : δ ≤ h'.totalDegree := hdeg_ge.trans (natDegree_lastVarEquiv_le h')
        let m' := (lastVarEquiv R n h').natDegree
        let c : MvPolynomial (Fin n) R := (lastVarEquiv R n h').coeff m'
        have hc_ne : c ≠ 0 := by
          intro hc0
          have hh0 : lastVarEquiv R n h' = 0 := Polynomial.leadingCoeff_eq_zero.mp hc0
          rw [hh0, Polynomial.natDegree_zero] at h'nat_ge_1
          omega
        have hc_deg : c.totalDegree + m' ≤ h'.totalDegree :=
          totalDegree_coeff_lastVarEquiv_add_le hc_ne
        let qterm : MvPolynomial (Fin (n + 1)) R :=
          (lastVarEquiv R n).symm (Polynomial.C c * Polynomial.X ^ (m' - δ))
        let h1 : MvPolynomial (Fin (n + 1)) R := h' - qterm * g
        have hqterm_nat : (Polynomial.C c * Polynomial.X ^ (m' - δ)).natDegree ≤ m' - δ :=
          (Polynomial.natDegree_C_mul_le c (Polynomial.X ^ (m' - δ))).trans
            (Polynomial.natDegree_X_pow_le (m' - δ))
        have hqterm_deg : qterm.totalDegree ≤ c.totalDegree + (m' - δ) := by
          refine totalDegree_lastVarEquiv_symm_le hqterm_nat fun j hj ↦ ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs
          · exact le_rfl
          · simp
        have hh1_coeff_ge : ∀ k ≥ m', (lastVarEquiv R n h1).coeff k = 0 := by
          intro k hk
          rw [map_sub, map_mul, Polynomial.coeff_sub]
          have hmul_eq : lastVarEquiv R n qterm * lastVarEquiv R n g =
              Polynomial.C c * (Polynomial.X ^ (m' - δ) * lastVarEquiv R n g) := by
            rw [AlgEquiv.apply_symm_apply, mul_assoc]
          rw [hmul_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          by_cases hkm : k = m'
          · subst hkm
            have hle_m : m' - δ ≤ m' := Nat.sub_le m' δ
            have hsub : m' - (m' - δ) = δ := by omega
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hle_m).elim), hsub, ← hgnat]
            change c - c * (lastVarEquiv R n g).leadingCoeff = 0
            rw [hgmon.leadingCoeff, mul_one, sub_self]
          · have hkgt : m' < k := lt_of_le_of_ne hk (Ne.symm hkm)
            have hh'_k : (lastVarEquiv R n h').coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt hkgt
            rw [hh'_k, zero_sub, neg_eq_zero]
            split_ifs with hle
            · have hlt_g : δ < k - (m' - δ) := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hgnat.symm ▸ hlt_g), mul_zero]
            · rw [mul_zero]
        have hh1_nat : (lastVarEquiv R n h1).natDegree < m' := by
          by_contra hge
          have hge' : m' ≤ (lastVarEquiv R n h1).natDegree := Nat.le_of_not_lt hge
          have hne : lastVarEquiv R n h1 ≠ 0 := by
            intro h0
            rw [h0, Polynomial.natDegree_zero] at hge'
            omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hne (hh1_coeff_ge _ hge')
        have hh1_tot : h1.totalDegree ≤ h'.totalDegree := by
          refine (totalDegree_sub h' (qterm * g)).trans (max_le le_rfl ?_)
          refine (totalDegree_mul qterm g).trans ?_
          rw [hgdeg]
          omega
        obtain ⟨q1, r, hqr1, hrnat, hrtot, hq1tot, h1lt⟩ :=
          ih (lastVarEquiv R n h1).natDegree (hh1_nat.trans_le hm) h1 le_rfl
        refine ⟨qterm + q1, r, ?_, hrnat, hrtot.trans hh1_tot, ?_, fun hlt ↦ by omega⟩
        · calc
            h' = h1 + qterm * g := by ring
            _ = (q1 * g + r) + qterm * g := by rw [hqr1]
            _ = (qterm + q1) * g + r := by ring
        · intro _
          refine (totalDegree_add qterm q1).trans (max_le (by omega) ?_)
          by_cases hh1_ge : δ ≤ h1.totalDegree
          · exact (hq1tot hh1_ge).trans (Nat.sub_le_sub_right hh1_tot δ)
          · rw [(h1lt (Nat.lt_of_not_le hh1_ge)).1, totalDegree_zero]
            exact Nat.zero_le _

end MonicDivision

/-! ### 3. Nonvanishing over Infinite Fields and Monicizing Linear Shear -/

section LinearShear

private lemma eval_snoc_lastVarEquiv {L : Type*} [CommRing L] {m : ℕ}
    (P : MvPolynomial (Fin (m + 1)) L) (v : Fin m → L) (x : L) :
    P.eval (Fin.snoc v x) = ((lastVarEquiv L m P).map (eval v)).eval x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, Polynomial.map_mul, Polynomial.eval_mul]
    congr 1
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Every nonzero polynomial in `MvPolynomial (Fin m) L` over an infinite field `L` takes a
nonzero value at some point of `Fin m → L`. -/
theorem exists_eval_ne_zero_of_infinite {L : Type*} [Field L] [Infinite L] {m : ℕ}
    {P : MvPolynomial (Fin m) L} (hP : P ≠ 0) :
    ∃ a : Fin m → L, P.eval a ≠ 0 := by
  classical
  induction m with
  | zero =>
    have hdeg0 : P.totalDegree = 0 := by
      rw [totalDegree_eq_zero_iff]
      intro _ _ x; exact Fin.elim0 x
    have hc : P = C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by simpa [h0] using hc)
    refine ⟨Fin.elim0, ?_⟩
    rw [hc, eval_C]
    exact hc0
  | succ m ih =>
    let Q := lastVarEquiv L m P
    have hQ : Q ≠ 0 := fun h ↦ hP ((lastVarEquiv L m).injective (by simpa [Q] using h))
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    obtain ⟨v, hv⟩ := ih hlc
    let q : Polynomial L := Q.map (eval v)
    have hq : q ≠ 0 := by
      intro h0
      have hcoeff : q.coeff Q.natDegree = 0 := by rw [h0]; rfl
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree] at hcoeff
      exact hv hcoeff
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    refine ⟨Fin.snoc v x, ?_⟩
    rw [eval_snoc_lastVarEquiv]
    intro h0
    exact hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))

private lemma totalDegree_aeval_le_of_totalDegree_le_one {L : Type*} [CommRing L] {n m : ℕ}
    (f : Fin n → MvPolynomial (Fin m) L) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (h : MvPolynomial (Fin n) L) :
    (aeval f h).totalDegree ≤ h.totalDegree := by
  classical
  have haeval_sum : aeval f h =
      ∑ s ∈ h.support, C (h.coeff s) * ∏ i : Fin n, f i ^ s i := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [monomial_eq, map_mul, algHom_C, map_finsuppProd]
    congr 1
    rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [map_pow]
  rw [haeval_sum]
  refine (totalDegree_finset_sum_le h.support _).trans (Finset.sup_le fun s hs ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le _ _).trans ?_
  have hle : (∑ i : Fin n, (f i ^ s i).totalDegree) ≤ s.sum (fun _ k ↦ k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      (f i ^ s i).totalDegree ≤ s i * (f i).totalDegree := totalDegree_pow _ _
      _ ≤ s i * 1 := Nat.mul_le_mul_left _ (hf i)
      _ = s i := mul_one _
  exact hle.trans (Finset.le_sup (f := fun e : Fin n →₀ ℕ ↦ e.sum (fun _ k ↦ k)) hs)

private lemma exists_monic_lastVar_shear_aux {L : Type*} [Field L] [Infinite L] {m : ℕ}
    {g : MvPolynomial (Fin (m + 2)) L} (hg : g ≠ 0) :
    ∃ (Φ : MvPolynomial (Fin (m + 2)) L ≃ₐ[L] MvPolynomial (Fin (m + 2)) L) (c : L),
      c ≠ 0 ∧ (∀ h, (Φ h).totalDegree = h.totalDegree) ∧
      (lastVarEquiv L (m + 1) (C c⁻¹ * Φ g)).Monic ∧
      (lastVarEquiv L (m + 1) (C c⁻¹ * Φ g)).natDegree = g.totalDegree ∧
      (C c⁻¹ * Φ g).totalDegree = g.totalDegree := by
  classical
  let δ := g.totalDegree
  let gδ : MvPolynomial (Fin (m + 2)) L := homogeneousComponent δ g
  have hgδ_ne : gδ ≠ 0 := homogeneousComponent_totalDegree_ne_zero' hg
  have hgδ_hom : gδ.IsHomogeneous δ := homogeneousComponent_isHomogeneous δ g
  let evLastOne : MvPolynomial (Fin (m + 2)) L →ₐ[L] MvPolynomial (Fin (m + 1)) L :=
    aeval (Fin.lastCases (1 : MvPolynomial (Fin (m + 1)) L) X)
  let P : MvPolynomial (Fin (m + 1)) L := evLastOne gδ
  have hev : ∀ α : Fin (m + 2) →₀ ℕ,
      evLastOne (monomial α (gδ.coeff α)) =
        monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin (m + 1) ↦ α j.castSucc))
          (gδ.coeff α) := by
    intro α
    rw [monomial_eq, map_mul, algHom_C, map_finsuppProd]
    rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    rw [Fin.prod_univ_castSucc]
    have hlast : evLastOne (X (Fin.last (m + 1)) ^ α (Fin.last (m + 1))) = 1 := by
      simp [evLastOne]
    have hprod : (∏ i : Fin (m + 1), evLastOne (X i.castSucc ^ α i.castSucc)) =
        ∏ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) L) ^ α i.castSucc := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [evLastOne]
    rw [hlast, mul_one, hprod, monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    simp
  have hcoeff : ∀ e ∈ gδ.support,
      P.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin (m + 1) ↦ e j.castSucc)) =
        gδ.coeff e := by
    intro e he
    have he_deg : e.sum (fun _ k ↦ k) = δ := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp he) (hgδ_hom.coeff_eq_zero hne)
    change (evLastOne gδ).coeff _ = gδ.coeff e
    conv_lhs => rw [gδ.as_sum, map_sum]
    rw [coeff_sum]
    have hinj : ∀ α ∈ gδ.support,
        (Finsupp.equivFunOnFinite.symm (fun j : Fin (m + 1) ↦ α j.castSucc) =
          Finsupp.equivFunOnFinite.symm (fun j : Fin (m + 1) ↦ e j.castSucc)) → α = e := by
      intro α hα h
      have hα_deg : α.sum (fun _ k ↦ k) = δ := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hα) (hgδ_hom.coeff_eq_zero hne)
      have hcast : ∀ j : Fin (m + 1), α j.castSucc = e j.castSucc := fun j ↦ by
        have := congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f j) h
        simpa using this
      have hsumα : α.sum (fun _ k ↦ k) =
          (∑ j : Fin (m + 1), α j.castSucc) + α (Fin.last (m + 1)) := by
        simp [Finsupp.sum_fintype, Fin.sum_univ_castSucc]
      have hsume : e.sum (fun _ k ↦ k) =
          (∑ j : Fin (m + 1), e j.castSucc) + e (Fin.last (m + 1)) := by
        simp [Finsupp.sum_fintype, Fin.sum_univ_castSucc]
      have hsum_eq : ∑ j : Fin (m + 1), α j.castSucc = ∑ j : Fin (m + 1), e j.castSucc :=
        Finset.sum_congr rfl fun j _ ↦ hcast j
      have hlast_eq : α (Fin.last (m + 1)) = e (Fin.last (m + 1)) := by omega
      ext i
      refine Fin.lastCases hlast_eq hcast i
    rw [Finset.sum_eq_single e]
    · rw [hev, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · intro α hα hne
      rw [hev, coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ (hne (hinj α hα h)).elim)]
    · intro hnot
      exact (hnot he).elim
  have hP_ne : P ≠ 0 := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hgδ_ne
    intro h0
    have h1 : P.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin (m + 1) ↦ e j.castSucc)) = 0 := by
      rw [h0]; rfl
    rw [hcoeff e he] at h1
    exact (MvPolynomial.mem_support_iff.mp he) h1
  obtain ⟨lam, hlam⟩ := exists_eval_ne_zero_of_infinite hP_ne
  let c : L := P.eval lam
  have hc_ne : c ≠ 0 := hlam
  let fΦ : Fin (m + 2) → MvPolynomial (Fin (m + 2)) L :=
    Fin.lastCases (X (Fin.last (m + 1))) (fun j ↦ X j.castSucc + C (lam j) * X (Fin.last (m + 1)))
  let fΨ : Fin (m + 2) → MvPolynomial (Fin (m + 2)) L :=
    Fin.lastCases (X (Fin.last (m + 1))) (fun j ↦ X j.castSucc - C (lam j) * X (Fin.last (m + 1)))
  let Φ : MvPolynomial (Fin (m + 2)) L ≃ₐ[L] MvPolynomial (Fin (m + 2)) L :=
    AlgEquiv.ofAlgHom (aeval fΦ) (aeval fΨ)
      (by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [fΦ, fΨ])
      (by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [fΦ, fΨ])
  have hfΦ_deg : ∀ i, (fΦ i).totalDegree ≤ 1 := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [fΦ, totalDegree_X]
    · simp only [fΦ, Fin.lastCases_castSucc]
      refine (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) ?_)
      refine (totalDegree_mul _ _).trans ?_
      simp [totalDegree_C, totalDegree_X]
  have hfΨ_deg : ∀ i, (fΨ i).totalDegree ≤ 1 := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [fΨ, totalDegree_X]
    · simp only [fΨ, Fin.lastCases_castSucc]
      refine (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) ?_)
      refine (totalDegree_mul _ _).trans ?_
      simp [totalDegree_C, totalDegree_X]
  have hΦ_deg : ∀ h, (Φ h).totalDegree = h.totalDegree := by
    intro h
    refine le_antisymm (totalDegree_aeval_le_of_totalDegree_le_one fΦ hfΦ_deg h) ?_
    calc
      h.totalDegree = (Φ.symm (Φ h)).totalDegree := by simp
      _ ≤ (Φ h).totalDegree := totalDegree_aeval_le_of_totalDegree_le_one fΨ hfΨ_deg (Φ h)
  have hgδ_Φ_hom : (Φ gδ).IsHomogeneous δ := by
    have hfΦ_hom : ∀ i, (fΦ i).IsHomogeneous 1 := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [fΦ, isHomogeneous_X]
      · simp only [fΦ, Fin.lastCases_castSucc]
        have hmul : (C (lam j) * X (Fin.last (m + 1)) : MvPolynomial (Fin (m + 2)) L).IsHomogeneous
            (0 + 1) :=
          (MvPolynomial.isHomogeneous_C (Fin (m + 2)) (lam j)).mul (isHomogeneous_X L _)
        rw [zero_add] at hmul
        exact (isHomogeneous_X L _).add hmul
    have hsub : ∀ s ∈ gδ.support,
        (C (gδ.coeff s) * ∏ i : Fin (m + 2), fΦ i ^ s i).IsHomogeneous δ := by
      intro s hs
      have hs_deg : s.sum (fun _ k ↦ k) = δ := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hs) (hgδ_hom.coeff_eq_zero hne)
      have hprod : (∏ i : Fin (m + 2), fΦ i ^ s i).IsHomogeneous (∑ i : Fin (m + 2), s i) :=
        IsHomogeneous.prod Finset.univ (fun i : Fin (m + 2) ↦ fΦ i ^ s i)
          (fun i ↦ s i) (fun i _ ↦ by simpa [one_mul] using (hfΦ_hom i).pow (s i))
      have hs_sum : ∑ i : Fin (m + 2), s i = δ := by
        simpa [Finsupp.sum_fintype] using hs_deg
      rw [hs_sum] at hprod
      simpa using (MvPolynomial.isHomogeneous_C (Fin (m + 2)) (gδ.coeff s)).mul hprod
    have hΦ_sum : Φ gδ = ∑ s ∈ gδ.support, C (gδ.coeff s) * ∏ i : Fin (m + 2), fΦ i ^ s i := by
      conv_lhs => rw [gδ.as_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change aeval fΦ (monomial s (gδ.coeff s)) = _
      rw [monomial_eq, map_mul, algHom_C, map_finsuppProd]
      congr 1
      rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [map_pow]
    rw [hΦ_sum]
    exact IsHomogeneous.sum gδ.support _ δ hsub
  have hΦg_coeff_δ : ((lastVarEquiv L (m + 1) (Φ g)).coeff δ) = C c := by
    have hg_decomp : g = ∑ k ∈ Finset.range (δ + 1), homogeneousComponent k g :=
      (MvPolynomial.sum_homogeneousComponent g).symm
    have hsplit : Φ g = (∑ k ∈ Finset.range δ, Φ (homogeneousComponent k g)) + Φ gδ := by
      conv_lhs => rw [hg_decomp, map_sum, Finset.sum_range_succ]
    rw [hsplit, map_add, Polynomial.coeff_add, map_sum]
    rw [← Polynomial.lcoeff_apply, map_sum]
    have hlow : ∀ k ∈ Finset.range δ,
        (Polynomial.lcoeff _ δ) (lastVarEquiv L (m + 1) (Φ (homogeneousComponent k g))) = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Polynomial.lcoeff_apply]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      refine (natDegree_lastVarEquiv_le _).trans_lt ?_
      rw [hΦ_deg]
      exact (homogeneousComponent_isHomogeneous k g).totalDegree_le.trans_lt hk
    rw [Finset.sum_eq_zero hlow, zero_add]
    have hb_deg : ((lastVarEquiv L (m + 1) (Φ gδ)).coeff δ).totalDegree = 0 := by
      by_cases h0 : (lastVarEquiv L (m + 1) (Φ gδ)).coeff δ = 0
      · simp [h0]
      · have hle := totalDegree_coeff_lastVarEquiv_add_le h0
        have htot : (Φ gδ).totalDegree ≤ δ := by
          rw [hΦ_deg]; exact (homogeneousComponent_isHomogeneous δ g).totalDegree_le
        omega
    have hc' : (lastVarEquiv L (m + 1) (Φ gδ)).coeff δ =
        C (((lastVarEquiv L (m + 1) (Φ gδ)).coeff δ).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb_deg
    let c' := ((lastVarEquiv L (m + 1) (Φ gδ)).coeff δ).coeff 0
    have heval1 : (Φ gδ).eval (Fin.snoc 0 1) = c' := by
      rw [eval_snoc_lastVarEquiv, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      have hterm : ∀ j ∈ Finset.range ((lastVarEquiv L (m + 1) (Φ gδ)).natDegree + 1),
          ((lastVarEquiv L (m + 1) (Φ gδ)).coeff j).eval 0 * (1 : L) ^ j =
            if j = δ then c' else 0 := by
        intro j _
        rw [one_pow, mul_one]
        by_cases hj : j = δ
        · subst hj
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hc', eval_C]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
          rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, coeff_lastVarEquiv_eq]
          have hsnoc_deg :
              (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑(0 : Fin (m + 1) →₀ ℕ)) j)).sum
                (fun _ k ↦ k) = j := by
            rw [degree_snoc]; simp
          exact hgδ_Φ_hom.coeff_eq_zero (by
            rw [Finsupp.degree_apply]
            change (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑(0 : Fin (m + 1) →₀ ℕ)) j)).sum
              (fun _ k ↦ k) ≠ δ
            rw [hsnoc_deg]
            exact hj)
      rw [Finset.sum_congr rfl hterm]
      by_cases hlt : δ < (lastVarEquiv L (m + 1) (Φ gδ)).natDegree + 1
      · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_range.mpr hlt)).elim)]
      · have hlt' : (lastVarEquiv L (m + 1) (Φ gδ)).natDegree < δ := by omega
        have hc0 : (lastVarEquiv L (m + 1) (Φ gδ)).coeff δ = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt'
        have hc'0 : c' = 0 := by simp [c', hc0]
        rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr (fun h ↦ (hlt (Finset.mem_range.mp h)).elim),
          hc'0]
    have heval2 : (Φ gδ).eval (Fin.snoc 0 1) = c := by
      have hcomp_hom :
          (eval (Fin.snoc (0 : Fin (m + 1) → L) 1)).comp (aeval fΦ).toRingHom =
            eval (Fin.snoc lam 1) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [fΦ]
      have hcomp2_hom :
          (eval lam).comp evLastOne.toRingHom = eval (Fin.snoc lam (1 : L)) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [evLastOne]
      have h1 : (Φ gδ).eval (Fin.snoc 0 1) = gδ.eval (Fin.snoc lam 1) :=
        RingHom.congr_fun hcomp_hom gδ
      have h2 : (evLastOne gδ).eval lam = gδ.eval (Fin.snoc lam 1) :=
        RingHom.congr_fun hcomp2_hom gδ
      exact h1.trans h2.symm
    rw [hc']
    change C c' = C c
    rw [← heval1, heval2]
  have hnat_Φg : (lastVarEquiv L (m + 1) (Φ g)).natDegree = δ := by
    refine le_antisymm ((natDegree_lastVarEquiv_le _).trans (hΦ_deg g).le) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hΦg_coeff_δ]
    intro h0
    exact hc_ne (by simpa using congr_arg (fun p : MvPolynomial (Fin (m + 1)) L ↦ p.coeff 0) h0)
  have hc_inv_ne : (C c⁻¹ : MvPolynomial (Fin (m + 2)) L) ≠ 0 := by
    intro h0
    exact inv_ne_zero hc_ne
      (by simpa using congr_arg (fun p : MvPolynomial (Fin (m + 2)) L ↦ p.coeff 0) h0)
  have hΦg_ne : Φ g ≠ 0 := fun h0 ↦ hg (Φ.injective (by simpa using h0))
  refine ⟨Φ, c, hc_ne, hΦ_deg, ?_, ?_, ?_⟩
  · rw [map_mul, lastVarEquiv_C]
    have hnat : (Polynomial.C (C c⁻¹) * lastVarEquiv L (m + 1) (Φ g)).natDegree = δ := by
      rw [Polynomial.natDegree_C_mul_of_mul_ne_zero]
      · exact hnat_Φg
      · rw [Polynomial.leadingCoeff, hnat_Φg, hΦg_coeff_δ, ← map_mul, inv_mul_cancel₀ hc_ne,
          map_one]
        exact one_ne_zero
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, Polynomial.coeff_C_mul, hΦg_coeff_δ,
      ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  · rw [map_mul, lastVarEquiv_C, Polynomial.natDegree_C_mul_of_mul_ne_zero]
    · exact hnat_Φg
    · rw [Polynomial.leadingCoeff, hnat_Φg, hΦg_coeff_δ, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
      exact one_ne_zero
  · rw [totalDegree_mul_of_ne_zero hc_inv_ne hΦg_ne, totalDegree_C, zero_add, hΦ_deg]

/-- **Degree-preserving monicizing shear**: over an infinite field `L`, for every nonzero
`g : MvPolynomial (Fin (n + 1)) L`, there exist an `L`-algebra automorphism `Φ` preserving
`totalDegree` and a nonzero scalar `c : L` such that `C c⁻¹ * Φ g` is monic of degree
`g.totalDegree` in `X_n` under `lastVarEquiv L n` and has total degree `g.totalDegree`. -/
theorem exists_monic_lastVar_shear {L : Type*} [Field L] [Infinite L] {n : ℕ}
    {g : MvPolynomial (Fin (n + 1)) L} (hg : g ≠ 0) :
    ∃ (Φ : MvPolynomial (Fin (n + 1)) L ≃ₐ[L] MvPolynomial (Fin (n + 1)) L) (c : L),
      c ≠ 0 ∧ (∀ h, (Φ h).totalDegree = h.totalDegree) ∧
      (lastVarEquiv L n (C c⁻¹ * Φ g)).Monic ∧
      (lastVarEquiv L n (C c⁻¹ * Φ g)).natDegree = g.totalDegree ∧
      (C c⁻¹ * Φ g).totalDegree = g.totalDegree := by
  by_cases hδ0 : g.totalDegree = 0
  · have hc : g = C (g.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hδ0
    have hc0 : g.coeff 0 ≠ 0 := fun h0 ↦ hg (by simpa [h0] using hc)
    refine ⟨AlgEquiv.refl, g.coeff 0, hc0, fun _ ↦ rfl, ?_, ?_, ?_⟩
    · have h1 : C (g.coeff 0)⁻¹ * (AlgEquiv.refl : _ ≃ₐ[L] _) g = 1 := by
        conv_lhs => arg 2; rw [AlgEquiv.coe_refl, id_eq, hc]
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      rw [h1, map_one]
      exact Polynomial.monic_one
    · have h1 : C (g.coeff 0)⁻¹ * (AlgEquiv.refl : _ ≃ₐ[L] _) g = 1 := by
        conv_lhs => arg 2; rw [AlgEquiv.coe_refl, id_eq, hc]
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      rw [h1, map_one, Polynomial.natDegree_one, hδ0]
    · have h1 : C (g.coeff 0)⁻¹ * (AlgEquiv.refl : _ ≃ₐ[L] _) g = 1 := by
        conv_lhs => arg 2; rw [AlgEquiv.coe_refl, id_eq, hc]
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      rw [h1, totalDegree_one, hδ0]
  · have hδ : 1 ≤ g.totalDegree := Nat.pos_of_ne_zero hδ0
    cases n with
    | zero =>
      let Q := lastVarEquiv L 0 g
      have hQ : Q ≠ 0 := fun h ↦ hg ((lastVarEquiv L 0).injective (by simpa [Q] using h))
      let c₀ := Q.leadingCoeff
      have hc₀_ne : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
      have hc₀_deg : c₀.totalDegree = 0 := by
        rw [totalDegree_eq_zero_iff]
        intro _ _ x; exact Fin.elim0 x
      have hc_eq : c₀ = C (c₀.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hc₀_deg
      have hc_ne : c₀.coeff 0 ≠ 0 := fun h0 ↦ hc₀_ne (by simpa [h0] using hc_eq)
      have hnat_eq : Q.natDegree = g.totalDegree := by
        refine le_antisymm (natDegree_lastVarEquiv_le g) ?_
        refine Finset.sup_le fun e he ↦ ?_
        have hc : g.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        have he_eq : e = Finsupp.equivFunOnFinite.symm (Fin.snoc Fin.elim0 (e 0)) := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ Fin.elim0 j) i
          rw [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.snoc_last]
          rfl
        have hcoeff_ne : (Q.coeff (e 0)).coeff 0 ≠ 0 := by
          rw [coeff_lastVarEquiv_eq]
          convert hc using 2
          exact he_eq.symm
        have hq_ne : Q.coeff (e 0) ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
        have hle : e 0 ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hq_ne
        have hdeg_e : e.sum (fun _ k ↦ k) = e 0 := by simp [Finsupp.sum_fintype]
        omega
      refine ⟨AlgEquiv.refl, c₀.coeff 0, hc_ne, fun _ ↦ rfl, ?_, ?_, ?_⟩
      · change (lastVarEquiv L 0 (C (c₀.coeff 0)⁻¹ * g)).Monic
        rw [map_mul, lastVarEquiv_C]
        change (Polynomial.C (C (c₀.coeff 0)⁻¹) * Q).Monic
        have hmul_lc : C (c₀.coeff 0)⁻¹ * c₀ = 1 := by
          conv_lhs => arg 2; rw [hc_eq]
          rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
        have hnat : (Polynomial.C (C (c₀.coeff 0)⁻¹) * Q).natDegree = Q.natDegree := by
          rw [Polynomial.natDegree_C_mul_of_mul_ne_zero]
          change C (c₀.coeff 0)⁻¹ * c₀ ≠ 0
          rw [hmul_lc]; exact one_ne_zero
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, Polynomial.coeff_C_mul,
          Polynomial.coeff_natDegree]
        exact hmul_lc
      · change (lastVarEquiv L 0 (C (c₀.coeff 0)⁻¹ * g)).natDegree = g.totalDegree
        rw [map_mul, lastVarEquiv_C]
        change (Polynomial.C (C (c₀.coeff 0)⁻¹) * Q).natDegree = g.totalDegree
        have hmul_lc : C (c₀.coeff 0)⁻¹ * c₀ = 1 := by
          conv_lhs => arg 2; rw [hc_eq]
          rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
        rw [Polynomial.natDegree_C_mul_of_mul_ne_zero, hnat_eq]
        change C (c₀.coeff 0)⁻¹ * c₀ ≠ 0
        rw [hmul_lc]; exact one_ne_zero
      · have hc_inv : (C (c₀.coeff 0)⁻¹ : MvPolynomial (Fin 1) L) ≠ 0 := by
          intro h0
          exact inv_ne_zero hc_ne
            (by simpa using congr_arg (fun p : MvPolynomial (Fin 1) L ↦ p.coeff 0) h0)
        rw [AlgEquiv.coe_refl, id_eq, totalDegree_mul_of_ne_zero hc_inv hg, totalDegree_C, zero_add]
    | succ m => exact exists_monic_lastVar_shear_aux hg

end LinearShear

/-! ### 4. Field-Extension Descent for Bounded-Degree Linear Systems -/

section FieldDescent

/-- **Field-extension descent for bounded-degree linear systems**: if `L / K` is a field
extension and `M x = b` admits a solution over `L[X_σ]` whose entries all have total degree at
most `B`, then `M x₀ = b` already admits a solution over `K[X_σ]` with entries of total degree
at most `B`. -/
theorem exists_mulVec_totalDegree_le_of_fieldExtension {K L α β σ : Type*}
    [Field K] [Field L] [Algebra K L] [Fintype β]
    {M : Matrix α β (MvPolynomial σ K)} {b : α → MvPolynomial σ K} {B : ℕ}
    (hsol : ∃ x : β → MvPolynomial σ L,
      (M.map (MvPolynomial.map (algebraMap K L))).mulVec x =
        MvPolynomial.map (algebraMap K L) ∘ b ∧ ∀ j, (x j).totalDegree ≤ B) :
    ∃ x₀ : β → MvPolynomial σ K, M.mulVec x₀ = b ∧ ∀ j, (x₀ j).totalDegree ≤ B := by
  classical
  obtain ⟨x, hx_eq, hx_deg⟩ := hsol
  obtain ⟨φ, hφ1⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  let proj : MvPolynomial σ L → MvPolynomial σ K :=
    fun q ↦ ∑ e ∈ q.support, monomial e (φ (q.coeff e))
  have hproj_coeff : ∀ q e, (proj q).coeff e = φ (q.coeff e) := by
    intro q e
    simp only [proj, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with he
    · rfl
    · simp [MvPolynomial.notMem_support_iff.mp he]
  have hproj_add : ∀ q₁ q₂, proj (q₁ + q₂) = proj q₁ + proj q₂ := fun q₁ q₂ ↦ by
    ext e
    simp only [hproj_coeff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, map_add]
  have hproj_zero : proj 0 = 0 := by ext e; simp [hproj_coeff]
  have hproj_sum : ∀ (s : Finset β) (f : β → MvPolynomial σ L),
      proj (∑ i ∈ s, f i) = ∑ i ∈ s, proj (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hproj_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hproj_add, ih]
  have hproj_map : ∀ a : MvPolynomial σ K, proj (MvPolynomial.map (algebraMap K L) a) = a := by
    intro a
    ext e
    rw [hproj_coeff, coeff_map, ← mul_one (algebraMap K L _), ← Algebra.smul_def, map_smul,
      hφ1, smul_eq_mul, mul_one]
  have hproj_map_mul : ∀ (a : MvPolynomial σ K) (q : MvPolynomial σ L),
      proj (MvPolynomial.map (algebraMap K L) a * q) = a * proj q := by
    intro a q
    ext e
    rw [hproj_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
    rw [coeff_map, hproj_coeff, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hproj_deg : ∀ q : MvPolynomial σ L, (proj q).totalDegree ≤ q.totalDegree := by
    intro q
    refine Finset.sup_le fun e he ↦ ?_
    have hc : (proj q).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [hproj_coeff] at hc
    have hq_e : q.coeff e ≠ 0 := fun h0 ↦ hc (by simp [h0])
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ k ↦ k)
      (MvPolynomial.mem_support_iff.mpr hq_e)
  refine ⟨fun j ↦ proj (x j), ?_, fun j ↦ (hproj_deg (x j)).trans (hx_deg j)⟩
  refine funext fun i ↦ ?_
  have hi := congr_arg proj (congr_fun hx_eq i)
  simp only [Function.comp_apply, hproj_map] at hi
  rw [← hi]
  change (∑ j : β, M i j * proj (x j)) =
    proj (∑ j : β, (M.map (MvPolynomial.map (algebraMap K L))) i j * x j)
  rw [hproj_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply, hproj_map_mul]

end FieldDescent

end PaperLib.RingTheory.MvPolynomial
