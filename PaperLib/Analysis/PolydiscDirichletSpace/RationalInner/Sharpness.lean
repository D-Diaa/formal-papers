/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.Basic
public import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.PartialDerivH1
public import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.SliceBlaschke

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Symmetric Singular Rational Inner Family and Hypothesis Sharpness

This module constructs the canonical Bickel–Pascoe–Sola symmetric denominator
$p_n(z) = n - \sum_{j=0}^{n-1} z_j$ (`Complex.bickelPascoeSolaDenom`), proves its irreducibility,
nonvanishing on `unitPolydisc n`, and coprimality with its reflection for $n \ge 2$, and establishes
sharpness witnesses and counterexamples for multivariate polynomial reflection, `IsRelPrime` in
the partial-derivative $H^1(\mathbb{D}^n)$ identity, and `Complex.IsRationalInner`.

## Main declarations

* `Complex.bickelPascoeSolaDenom`, `Complex.bickelPascoeSolaDenom_ne_zero_unitPolydisc`,
  `Complex.bickelPascoeSolaDenom_degreeOf`, `Complex.bickelPascoeSolaDenom_isRelPrime`.
* `Complex.bickelPascoeSolaDenom_rationalInner_two`,
  `Complex.bickelPascoeSolaDenom_rationalInner`,
  `Complex.bickelPascoeSolaDenom_norm_partialDeriv_eq`,
  `Complex.norm_partialDeriv_zero_degree_coord`.
* `Complex.not_isRelPrime_one_sub_X_reflect`,
  `Complex.reflection_and_rationalInner_sharpness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

private lemma degreeOf_mul_eq {n : ℕ} (k : Fin n) {p q : MvPolynomial (Fin n) ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0) : (p * q).degreeOf k = p.degreeOf k + q.degreeOf k := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · let e : MvPolynomial (Fin (m + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin m) ℂ) :=
      (MvPolynomial.renameEquiv ℂ (finSuccEquiv' k)).trans (MvPolynomial.optionEquivLeft ℂ (Fin m))
    have hdeg (r : MvPolynomial (Fin (m + 1)) ℂ) : (e r).natDegree = r.degreeOf k := by
      rw [show e r = (MvPolynomial.optionEquivLeft ℂ (Fin m))
          ((MvPolynomial.renameEquiv ℂ (finSuccEquiv' k)) r) from rfl,
        natDegree_optionEquivLeft, renameEquiv_apply]
      simpa using degreeOf_rename_of_injective (p := r) (finSuccEquiv' k).injective k
    rw [← hdeg, ← hdeg p, ← hdeg q, map_mul]
    exact Polynomial.natDegree_mul (fun h ↦ hp (e.injective (by simpa using h)))
      (fun h ↦ hq (e.injective (by simpa using h)))

/-! ### Section 5: Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Standard Bickel–Pascoe–Sola rational inner denominator $p_n(z) = n - \sum_{j=0}^{n-1} z_j$. -/
def bickelPascoeSolaDenom (n : ℕ) : MvPolynomial (Fin n) ℂ :=
  C (n : ℂ) - ∑ j : Fin n, X j

theorem bickelPascoeSolaDenom_def (n : ℕ) :
    bickelPascoeSolaDenom n = C (n : ℂ) - ∑ j : Fin n, X j := by
  rfl

theorem bickelPascoeSolaDenom_ne_zero_unitPolydisc {n : ℕ} (hn : 1 ≤ n) :
    ∀ z ∈ unitPolydisc n, eval z (bickelPascoeSolaDenom n) ≠ 0 := fun z hz h0 ↦ by
  simp only [bickelPascoeSolaDenom, map_sub, eval_C, map_sum, eval_X, sub_eq_zero] at h0
  have hlt : ‖∑ j : Fin n, z j‖ < (n : ℝ) := by
    have hfin : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    calc ‖∑ j : Fin n, z j‖ ≤ ∑ j : Fin n, ‖z j‖ := norm_sum_le _ _
      _ < ∑ _ : Fin n, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hfin fun j _ ↦
          mem_unitPolydisc_iff.mp hz j
      _ = (n : ℝ) := by simp
  have heq : ‖(n : ℂ)‖ = (n : ℝ) := by simp
  rw [← h0, heq] at hlt
  exact hlt.ne rfl

theorem bickelPascoeSolaDenom_degreeOf {n : ℕ} (j : Fin n) :
    (bickelPascoeSolaDenom n).degreeOf j = 1 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    rw [← natDegree_mvPolySplit j, bickelPascoeSolaDenom, map_sub, mvPolySplit_C]
    have hsum : mvPolySplit j (∑ i : Fin (m + 1), X i) =
        Polynomial.X + ∑ i : Fin m, Polynomial.C (X i) := by
      rw [map_sum, Fin.sum_univ_succAbove _ j, mvPolySplit_X_self]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ mvPolySplit_X_succAbove j i
    rw [hsum, sub_add_eq_sub_sub, show Polynomial.C (C ((m + 1 : ℕ) : ℂ)) - Polynomial.X -
      ∑ i : Fin m, Polynomial.C (X i) =
      Polynomial.C (C ((m + 1 : ℕ) : ℂ) - ∑ i : Fin m, X i) + (-Polynomial.X) by
        simp [map_sum]; ring]
    rw [Polynomial.natDegree_C_add, Polynomial.natDegree_neg, Polynomial.natDegree_X]

private lemma bickelPascoeSolaDenom_irreducible {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (bickelPascoeSolaDenom n) := by
  cases n with
  | zero => omega
  | succ m =>
    let k : Fin (m + 1) := ⟨0, hn⟩
    have hsplit : mvPolySplit k (bickelPascoeSolaDenom (m + 1)) =
        -(Polynomial.X - Polynomial.C (C ((m + 1 : ℕ) : ℂ) - ∑ i : Fin m, X i)) := by
      rw [bickelPascoeSolaDenom, map_sub, mvPolySplit_C, map_sum, Fin.sum_univ_succAbove _ k,
        mvPolySplit_X_self]
      have hs : (∑ i : Fin m, mvPolySplit k (X (k.succAbove i))) =
          Polynomial.C (∑ i : Fin m, X i) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ mvPolySplit_X_succAbove k i
      rw [hs, map_sub]; ring
    have hirr : Irreducible (mvPolySplit k (bickelPascoeSolaDenom (m + 1))) := by
      rw [hsplit]
      have hassoc :
          Associated (Polynomial.X - Polynomial.C (C ((m + 1 : ℕ) : ℂ) - ∑ i : Fin m, X i))
            (-(Polynomial.X - Polynomial.C (C ((m + 1 : ℕ) : ℂ) - ∑ i : Fin m, X i))) :=
        ⟨-1, by simp⟩
      exact hassoc.irreducible (Polynomial.irreducible_X_sub_C _)
    let e : MvPolynomial (Fin (m + 1)) ℂ ≃* Polynomial (MvPolynomial (Fin m) ℂ) :=
      { toEquiv := (mvPolySplit k).toEquiv, map_mul' := map_mul (mvPolySplit k) }
    exact (MulEquiv.irreducible_iff e).mp hirr

theorem bickelPascoeSolaDenom_isRelPrime {n : ℕ} (hn : 2 ≤ n)
    {d : Fin n → ℕ} (hd : ∀ j, 1 ≤ d j) :
    IsRelPrime (bickelPascoeSolaDenom n) (mvPolyReflect d (bickelPascoeSolaDenom n)) := by
  have hirr := bickelPascoeSolaDenom_irreducible (by omega : 1 ≤ n)
  rw [hirr.isRelPrime_iff_not_dvd]
  rintro ⟨r, hr⟩
  have hp_ne : bickelPascoeSolaDenom n ≠ 0 := hirr.ne_zero
  have hdecomp : mvPolyReflect d (bickelPascoeSolaDenom n) =
      (∏ j : Fin n, X j ^ (d j - 1)) * mvPolyReflect (fun _ ↦ 1) (bickelPascoeSolaDenom n) := by
    have hadd : d = (fun _ ↦ 1) + fun j ↦ d j - 1 := funext fun j ↦ by
      have := hd j; simp only [Pi.add_apply]; omega
    conv_lhs => rw [hadd]
    exact mvPolyReflect_add_right _ (fun j ↦ (bickelPascoeSolaDenom_degreeOf j).le)
  have hdvd1 : bickelPascoeSolaDenom n ∣ mvPolyReflect (fun _ ↦ 1) (bickelPascoeSolaDenom n) := by
    have h1 : bickelPascoeSolaDenom n ∣
        (∏ j : Fin n, X j ^ (d j - 1)) * mvPolyReflect (fun _ ↦ 1) (bickelPascoeSolaDenom n) :=
      hdecomp ▸ ⟨r, hr⟩
    have hnot_prod : ¬ bickelPascoeSolaDenom n ∣ ∏ j : Fin n, X j ^ (d j - 1) := fun hdiv ↦ by
      have hprod_dvd : ∀ s : Finset (Fin n),
          bickelPascoeSolaDenom n ∣ ∏ j ∈ s, X j ^ (d j - 1) →
          ∃ j ∈ s, bickelPascoeSolaDenom n ∣ X j ^ (d j - 1) := fun s hs ↦ by
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty] at hs
          exact absurd (isUnit_of_dvd_one hs) hirr.not_isUnit
        | @insert j s hj_not ih =>
          rw [Finset.prod_insert hj_not] at hs
          rcases hirr.prime.dvd_mul.mp hs with h1 | h2
          · exact ⟨j, Finset.mem_insert_self j s, h1⟩
          · obtain ⟨j', hj', hdiv'⟩ := ih h2
            exact ⟨j', Finset.mem_insert_of_mem hj', hdiv'⟩
      obtain ⟨j, _, hj⟩ := hprod_dvd Finset.univ hdiv
      have hXj := hirr.prime.dvd_of_dvd_pow hj
      obtain ⟨u, hu⟩ := hXj
      have hev := congrArg (eval (fun _ ↦ (1 : ℂ))) hu
      have hp1 : eval (fun _ ↦ (1 : ℂ)) (bickelPascoeSolaDenom n) = 0 := by
        simp [bickelPascoeSolaDenom]
      simp [hp1] at hev
    exact (hirr.prime.dvd_mul.mp h1).resolve_left hnot_prod
  obtain ⟨r₁, hr₁⟩ := hdvd1
  have hr₁_ne : r₁ ≠ 0 := fun h ↦ by
    have h0 : mvPolyReflect (fun _ ↦ 1) (bickelPascoeSolaDenom n) = 0 := by rw [hr₁, h, mul_zero]
    rw [mvPolyReflect_eq_zero_iff (fun j ↦ (bickelPascoeSolaDenom_degreeOf j).le)] at h0
    exact hp_ne h0
  have hr₁_deg : ∀ j : Fin n, r₁.degreeOf j = 0 := fun j ↦ by
    have hle := degreeOf_mvPolyReflect_le (fun _ ↦ 1) (bickelPascoeSolaDenom n) j
    rw [hr₁, degreeOf_mul_eq j hp_ne hr₁_ne, bickelPascoeSolaDenom_degreeOf] at hle; omega
  have hr₁_C : r₁ = C (r₁.coeff 0) := by
    conv_lhs => rw [r₁.as_sum]
    have hsub : r₁.support ⊆ {0} := fun α hα ↦ Finset.mem_singleton.mpr <| by
      ext j; exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf j hα).trans_eq (hr₁_deg j))
    by_cases h0 : (0 : Fin n →₀ ℕ) ∈ r₁.support
    · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun α hα ↦ Finset.mem_singleton.mp (hsub hα)⟩,
        Finset.sum_singleton, monomial_zero']
    · rw [(Finset.subset_singleton_iff.mp hsub).resolve_right
          fun heq ↦ h0 (by rw [heq]; exact Finset.mem_singleton_self 0),
        Finset.sum_empty, notMem_support_iff.mp h0, map_zero]
  have hev0 : eval 0 (mvPolyReflect (fun _ ↦ 1) (bickelPascoeSolaDenom n)) = 0 := by
    rw [bickelPascoeSolaDenom, mvPolyReflect_sub, mvPolyReflect_C, mvPolyReflect_sum, map_sub]
    have hC0 : eval 0 (monomial (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ 1))
        (starRingEnd ℂ (n : ℂ))) = 0 := by
      rw [eval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _)] <;> simp
    have hS0 : eval 0 (∑ j : Fin n, mvPolyReflect (fun _ ↦ 1) (X j)) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_ne : ∃ i : Fin n, i ≠ j := by
        rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hne
        · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, hne.symm⟩
      obtain ⟨i, hij⟩ := hj_ne
      rw [show (X j : MvPolynomial (Fin n) ℂ) = monomial (Finsupp.single j 1) 1 from rfl,
        mvPolyReflect_monomial, eval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Finset.prod_eq_zero (i := i) (Finset.mem_univ _)]
      · simp
      · simp [Finsupp.single_eq_of_ne hij]
    rw [hC0, hS0, sub_zero]
  have hev_r := congrArg (eval 0) hr₁
  rw [hev0, hr₁_C, map_mul, eval_C] at hev_r
  have hp0 : eval 0 (bickelPascoeSolaDenom n) = (n : ℂ) := by simp [bickelPascoeSolaDenom]
  rw [hp0] at hev_r
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : r₁.coeff 0 = 0 := (mul_eq_zero.mp hev_r.symm).resolve_left hn0
  exact hr₁_ne (by rw [hr₁_C, hc0, map_zero])

/-- **Concrete two-variable witness (Bickel–Pascoe–Sola)**:
$\phi(z_0, z_1) = (2 z_0 z_1 - z_0 - z_1) / (2 - z_0 - z_1)$ is a singular rational inner
function on $\mathbb{D}^2$ whose partial derivatives both have $H^1(\mathbb{D}^2)$ norm $1$. -/
theorem bickelPascoeSolaDenom_rationalInner_two (k : Fin 2) :
    let p : MvPolynomial (Fin 2) ℂ := bickelPascoeSolaDenom 2
    let d : Fin 2 → ℕ := fun _ ↦ 1
    (∀ z ∈ unitPolydisc 2, eval z p ≠ 0) ∧
    IsRelPrime p (mvPolyReflect d p) ∧
    eval (fun _ ↦ 1) p = 0 ∧
    IsRationalInner 2 (fun z ↦ eval z (mvPolyReflect d p) / eval z p) ∧
    ‖partialDerivRationalInnerHardy k (fun j ↦ (bickelPascoeSolaDenom_degreeOf j).le)
      (bickelPascoeSolaDenom_ne_zero_unitPolydisc (by norm_num))
      (bickelPascoeSolaDenom_isRelPrime (by norm_num) (fun _ ↦ le_rfl)) 1‖ = 1 := by
  refine ⟨bickelPascoeSolaDenom_ne_zero_unitPolydisc (by norm_num),
    bickelPascoeSolaDenom_isRelPrime (by norm_num) (fun _ ↦ le_rfl), ?_, ?_, ?_⟩
  · simp [bickelPascoeSolaDenom]; norm_num
  · simpa using isRationalInner_mvPolyReflect (fun j ↦ (bickelPascoeSolaDenom_degreeOf j).le)
      (bickelPascoeSolaDenom_ne_zero_unitPolydisc (n := 2) (by norm_num)) 1
  · simpa using norm_partialDerivRationalInnerHardy_eq k
      (fun j ↦ (bickelPascoeSolaDenom_degreeOf j).le)
      (bickelPascoeSolaDenom_ne_zero_unitPolydisc (n := 2) (by norm_num))
      (bickelPascoeSolaDenom_isRelPrime (by norm_num) (fun _ ↦ le_rfl)) 1

/-- **General $n$-variable singular witness ($n \ge 2$)**:
$\phi_n(z) = \tilde{p}_n(z) / (n - \sum_j z_j)$ is a rational inner function on $\mathbb{D}^n$
singular at $(1, \dots, 1)$ with $\|\partial_{z_k}\phi_n\|_{H^1(\mathbb{D}^n)} = 1$. -/
theorem bickelPascoeSolaDenom_rationalInner {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    let p := bickelPascoeSolaDenom n
    let d : Fin n → ℕ := fun _ ↦ 1
    (∀ z ∈ unitPolydisc n, eval z p ≠ 0) ∧
    IsRelPrime p (mvPolyReflect d p) ∧
    eval (fun _ ↦ 1) p = 0 ∧
    IsRationalInner n (fun z ↦ eval z (mvPolyReflect d p) / eval z p) ∧
    ‖partialDerivRationalInnerHardy k (fun j ↦ (bickelPascoeSolaDenom_degreeOf j).le)
      (bickelPascoeSolaDenom_ne_zero_unitPolydisc (by omega))
      (bickelPascoeSolaDenom_isRelPrime hn (fun _ ↦ le_rfl)) 1‖ = 1 := by
  refine ⟨bickelPascoeSolaDenom_ne_zero_unitPolydisc (by omega),
    bickelPascoeSolaDenom_isRelPrime hn (fun _ ↦ le_rfl), ?_, ?_, ?_⟩
  · simp [bickelPascoeSolaDenom]
  · simpa using isRationalInner_mvPolyReflect (fun j ↦ (bickelPascoeSolaDenom_degreeOf j).le)
      (bickelPascoeSolaDenom_ne_zero_unitPolydisc (by omega)) 1
  · simpa using norm_partialDerivRationalInnerHardy_eq k
      (fun j ↦ (bickelPascoeSolaDenom_degreeOf j).le)
      (bickelPascoeSolaDenom_ne_zero_unitPolydisc (by omega))
      (bickelPascoeSolaDenom_isRelPrime hn (fun _ ↦ le_rfl)) 1

/-- **Arbitrary positive degree witness ($d_0 = m \ge 1$)**: taking $p = 2 - z_0 - z_1$ and
$d = ![m, 1]$ yields a rational inner function on $\mathbb{D}^2$ with
$\|\partial_{z_0}\phi\|_{H^1(\mathbb{D}^2)} = m$. -/
theorem bickelPascoeSolaDenom_norm_partialDeriv_eq {m : ℕ} (hm : 1 ≤ m) :
    let p := bickelPascoeSolaDenom 2
    let d : Fin 2 → ℕ := ![m, 1]
    have hd : ∀ j, p.degreeOf j ≤ d j := fun j ↦ by
      fin_cases j
      · simpa [p, d, bickelPascoeSolaDenom_degreeOf] using hm
      · simp [p, d, bickelPascoeSolaDenom_degreeOf]
    have hp_nz := bickelPascoeSolaDenom_ne_zero_unitPolydisc (n := 2) (by norm_num)
    have hrel := bickelPascoeSolaDenom_isRelPrime (n := 2) (by norm_num)
      (d := d) (fun j ↦ by fin_cases j <;> [exact hm; exact le_rfl])
    ‖partialDerivRationalInnerHardy 0 hd hp_nz hrel 1‖ = (m : ℝ) := by
  simpa using norm_partialDerivRationalInnerHardy_eq 0
    (fun j ↦ by fin_cases j <;> [simpa [bickelPascoeSolaDenom_degreeOf] using hm;
      simp [bickelPascoeSolaDenom_degreeOf]])
    (bickelPascoeSolaDenom_ne_zero_unitPolydisc (n := 2) (by norm_num))
    (bickelPascoeSolaDenom_isRelPrime (n := 2) (by norm_num)
      (d := ![m, 1]) (fun j ↦ by fin_cases j <;> [exact hm; exact le_rfl])) 1

/-- **Zero-degree coordinate witness ($d_0 = 0, d_1 = 1$)**: taking $p = 2 - z_1$ and
$d = ![0, 1]$ gives $\|\partial_{z_0}\phi\|_{H^1(\mathbb{D}^2)} = 0$ and
$\|\partial_{z_1}\phi\|_{H^1(\mathbb{D}^2)} = 1$. -/
theorem norm_partialDeriv_zero_degree_coord :
    let p : MvPolynomial (Fin 2) ℂ := C 2 - X 1
    let d : Fin 2 → ℕ := ![0, 1]
    (∀ j, p.degreeOf j ≤ d j) ∧
    (∀ z ∈ unitPolydisc 2, eval z p ≠ 0) ∧
    IsRelPrime p (mvPolyReflect d p) ∧
    (∀ (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc 2, eval z p ≠ 0)
        (hrel : IsRelPrime p (mvPolyReflect d p)),
      ‖partialDerivRationalInnerHardy 0 hd hp_nz hrel 1‖ = 0 ∧
      ‖partialDerivRationalInnerHardy 1 hd hp_nz hrel 1‖ = 1) := by
  have hp_nz : ∀ z ∈ unitPolydisc 2, eval z (C 2 - X 1) ≠ 0 := fun z hz h0 ↦ by
    simp only [map_sub, eval_C, eval_X, sub_eq_zero] at h0
    have h1 := mem_unitPolydisc_iff.mp hz 1
    rw [← h0] at h1; norm_num at h1
  have hd : ∀ j, (C 2 - X 1 : MvPolynomial (Fin 2) ℂ).degreeOf j ≤ (![0, 1] : Fin 2 → ℕ) j := by
    intro j; fin_cases j
    · exact (degreeOf_sub_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X]))
    · exact (degreeOf_sub_le _ _ _).trans (max_le (by simp) (by simp))
  have href : mvPolyReflect ![0, 1] (C 2 - X 1 : MvPolynomial (Fin 2) ℂ) = C 2 * X 1 - 1 := by
    have h01 : Finsupp.equivFunOnFinite.symm (![0, 1] : Fin 2 → ℕ) = Finsupp.single 1 1 := by
      ext j; fin_cases j <;> simp
    have h10 : mvPolyReflectExp ![0, 1] (Finsupp.single 1 1) = 0 :=
      Finsupp.ext fun j ↦ by fin_cases j <;> simp [mvPolyReflectExp_apply]
    rw [mvPolyReflect_sub, mvPolyReflect_C, h01,
      show (X 1 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 1 1) 1 from rfl,
      mvPolyReflect_monomial, h10, map_one, monomial_zero', C_1,
      show (starRingEnd ℂ) (2 : ℂ) = 2 from map_ofNat (starRingEnd ℂ) 2, monomial_eq,
      Finsupp.prod_single_index (h := fun n e ↦ (X n : MvPolynomial (Fin 2) ℂ) ^ e)
        (pow_zero _),
      pow_one]
    rfl
  have hrel :
      IsRelPrime (C 2 - X 1 : MvPolynomial (Fin 2) ℂ) (mvPolyReflect ![0, 1] (C 2 - X 1)) := by
    rw [href]
    refine IsCoprime.isRelPrime ⟨C (2 / 3 : ℂ), C (1 / 3 : ℂ), ?_⟩
    calc (C (2 / 3 : ℂ) : MvPolynomial (Fin 2) ℂ) * (C 2 - X 1) + C (1 / 3 : ℂ) * (C 2 * X 1 - 1)
        = (C (2 / 3 : ℂ) * C 2 - C (1 / 3 : ℂ)) +
            (C (1 / 3 : ℂ) * C 2 - C (2 / 3 : ℂ)) * X 1 := by ring
      _ = 1 := by simp only [← map_mul, ← map_sub]; norm_num
  refine ⟨hd, hp_nz, hrel, fun hd' hp_nz' hrel' ↦ ⟨by
    simpa using norm_partialDerivRationalInnerHardy_eq 0 hd' hp_nz' hrel' 1, by
    simpa using norm_partialDerivRationalInnerHardy_eq 1 hd' hp_nz' hrel' 1⟩⟩

/-- **Coprimality sharpness counterexample**: for $n = 1$, $p = 1 - X_0$, and $d = (1)$,
`mvPolyReflect d p = -p` so `IsRelPrime p (mvPolyReflect d p)` fails, and the $H^1$ norm of
$\partial_{z_0}(\tilde{p}/p)$ is `0 ≠ 1`. -/
theorem not_isRelPrime_one_sub_X_reflect :
    let p : MvPolynomial (Fin 1) ℂ := 1 - X 0
    let d : Fin 1 → ℕ := fun _ ↦ 1
    (∀ z ∈ unitPolydisc 1, eval z p ≠ 0) ∧
    mvPolyReflect d p = -p ∧
    ¬ IsRelPrime p (mvPolyReflect d p) ∧
    (∀ z ∈ unitPolydisc 1,
      TauCeti.partialDeriv 0 (fun w ↦ eval w (mvPolyReflect d p) / eval w p) z = 0) := by
  have hp_nz : ∀ z ∈ unitPolydisc 1, eval z (1 - X 0 : MvPolynomial (Fin 1) ℂ) ≠ 0 :=
    fun z hz h0 ↦ by
      simp only [map_sub, map_one, eval_X, sub_eq_zero] at h0
      have h1 := mem_unitPolydisc_iff.mp hz 0
      rw [← h0, norm_one] at h1
      exact lt_irrefl 1 h1
  have href : mvPolyReflect (fun _ : Fin 1 ↦ 1) (1 - X 0) = -(1 - X 0) := by
    rw [mvPolyReflect_sub, mvPolyReflect_one,
      show (X 0 : MvPolynomial (Fin 1) ℂ) = monomial (Finsupp.single 0 1) 1 from rfl,
      mvPolyReflect_monomial]
    have h0 : mvPolyReflectExp (fun _ : Fin 1 ↦ 1) (Finsupp.single 0 1) = 0 :=
      Finsupp.ext fun j ↦ by fin_cases j; simp
    rw [h0, map_one, monomial_zero', C_1, Fin.prod_univ_one, pow_one,
      ← show (X 0 : MvPolynomial (Fin 1) ℂ) = monomial (Finsupp.single 0 1) 1 from rfl]
    ring
  have hnot_rel : ¬ IsRelPrime (1 - X 0 : MvPolynomial (Fin 1) ℂ)
      (mvPolyReflect (fun _ : Fin 1 ↦ 1) (1 - X 0)) := by
    rw [href]
    intro hrel
    have hu : IsUnit (1 - X 0 : MvPolynomial (Fin 1) ℂ) := hrel dvd_rfl (dvd_neg.mpr dvd_rfl)
    obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have hev0 := congrArg (eval 0) hc
    have hev1 := congrArg (eval 1) hc
    simp at hev0 hev1
    exact one_ne_zero (hev0.trans hev1.symm)
  refine ⟨hp_nz, href, hnot_rel, fun z hz ↦ ?_⟩
  have hcon :
      (fun w ↦ eval w (mvPolyReflect (fun _ : Fin 1 ↦ 1) (1 - X 0)) / eval w (1 - X 0)) =ᶠ[𝓝 z]
      fun _ ↦ (-1 : ℂ) := by
    filter_upwards [(isOpen_unitPolydisc 1).mem_nhds hz] with w hw
    rw [href, map_neg, neg_div_self (hp_nz w hw)]
  rw [TauCeti.partialDeriv_apply, hcon.fderiv_eq]
  simp

/-- **Sharpness of degree condition and negative `IsRationalInner` witnesses**:
(1) `mvPolyReflect` is not involutive on `X 0` for `d = 0`,
(2) `0` is not rational inner, and (3) `z ↦ z 0 / 2` is not rational inner. -/
theorem reflection_and_rationalInner_sharpness (n : ℕ) :
    mvPolyReflect (fun _ : Fin 1 ↦ 0) (mvPolyReflect (fun _ : Fin 1 ↦ 0) (X 0)) ≠ X 0 ∧
    ¬ IsRationalInner n 0 ∧
    ¬ IsRationalInner (n + 1) (fun z ↦ z 0 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : mvPolyReflect (fun _ : Fin 1 ↦ 0) (X 0) = 1 := by
      rw [show (X 0 : MvPolynomial (Fin 1) ℂ) = monomial (Finsupp.single 0 1) 1 from rfl,
        mvPolyReflect_monomial, map_one]
      have h0 : mvPolyReflectExp (fun _ : Fin 1 ↦ 0) (Finsupp.single 0 1) = 0 :=
        Finsupp.ext fun j ↦ by fin_cases j; simp
      rw [h0, monomial_zero', C_1]
    rw [h1, mvPolyReflect_one, Finset.prod_eq_one (fun _ _ ↦ pow_zero _)]
    intro h
    simpa using congrArg (eval (fun _ ↦ 0)) h
  · intro h0
    rw [isRationalInner_iff] at h0
    rcases h0 with ⟨p', q', hp'_nz, hf'_eq, hae⟩
    have hp'_ne : p' ≠ 0 := fun h ↦ hp'_nz 0 (zero_mem_unitPolydisc n) (by simp [h])
    have hq'_eq : q' = 0 := by
      apply MvPolynomial.eq_of_eval_eq_on_nonempty_open (isOpen_unitPolydisc n)
        ⟨0, zero_mem_unitPolydisc n⟩
      intro z hz
      have hdiv := hf'_eq z hz
      exact div_eq_zero_iff.mp hdiv.symm |>.resolve_right (hp'_nz z hz)
    have hae0 : ∀ᵐ θ ∂polydiscTorusMeasure n,
        eval (polydiscRadialPoint (fun _ ↦ 1) θ) p' = 0 :=
      hae.mono fun θ hθ ↦ by simpa [hq'_eq] using hθ.symm
    have hcont : Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        eval (polydiscRadialPoint (fun _ ↦ 1) θ) p') :=
      p'.continuous_eval.comp (continuous_polydiscRadialPoint _)
    exact hp'_ne (eq_zero_of_eval_polydiscRadialPoint_one_eq_zero p'
      (congrFun ((hcont.ae_eq_iff_eq (μ := polydiscTorusMeasure n) continuous_const).mp hae0)))
  · intro hhalf
    have hprob : IsProbabilityMeasure (polydiscTorusMeasure (n + 1)) := inferInstance
    rw [isRationalInner_iff] at hhalf
    rcases hhalf with ⟨p, q, hp_nz, hf_eq, hae⟩
    have hq_eq : 2 • q = X 0 * p := by
      apply MvPolynomial.eq_of_eval_eq_on_nonempty_open (isOpen_unitPolydisc (n + 1))
        ⟨0, zero_mem_unitPolydisc (n + 1)⟩
      intro z hz
      have h1 := hf_eq z hz
      simp only [nsmul_eq_mul, Nat.cast_ofNat, map_mul, eval_X]
      have hpz := hp_nz z hz
      field_simp [hpz] at h1 ⊢
      simpa [mul_comm] using h1.symm
    have hae_ne : ∀ᵐ θ ∂polydiscTorusMeasure (n + 1),
        eval (polydiscRadialPoint (fun _ ↦ 1) θ) p ≠ 0 := by
      rw [ae_iff]
      convert polydiscTorusMeasure_setOf_eval_eq_zero (P := p)
        (fun h ↦ hp_nz 0 (zero_mem_unitPolydisc _) (by rw [h, map_zero])) using 2
      ext θ; simp
    have hae_false : ∀ᵐ θ ∂polydiscTorusMeasure (n + 1), False := by
      filter_upwards [hae, hae_ne] with θ hθ hpθ
      have hev := congrArg (eval (polydiscRadialPoint (fun _ ↦ 1) θ)) hq_eq
      simp only [nsmul_eq_mul, Nat.cast_ofNat, map_mul, eval_X] at hev
      have hnorm := congrArg norm hev
      rw [norm_mul, norm_mul,
        show ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ)
          (2 : MvPolynomial (Fin (n + 1)) ℂ)‖ = 2 by simp,
        hθ, norm_polydiscRadialPoint_one (n + 1) θ 0, one_mul] at hnorm
      have hppos : 0 < ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) p‖ := norm_pos_iff.mpr hpθ
      linarith
    exact absurd hae_false
      (by rw [eventually_false_iff_eq_bot, ae_eq_bot]; exact IsProbabilityMeasure.ne_zero _)

end Witnesses

end Complex
