module

public import PaperLib.Combinatorics.IPSet.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PET-Induction Ordering and Hilbert-Space van der Corput Descent

Discrete forward difference operators on univariate and multivariate integer polynomials,
Bergelson--Leibman PET-induction well-founded complexity ordering on finite polynomial families,
and finite-set as well as asymptotic Følner van der Corput inequalities in complex inner product
spaces.

## Main definitions

- `PaperLib.Dynamics.AvilaHochmanCore.polyShiftDiffRel`,
  `PaperLib.Dynamics.AvilaHochmanCore.polyShiftDiff`,
  `PaperLib.Dynamics.AvilaHochmanCore.iterPolyDiff`,
  `PaperLib.Dynamics.AvilaHochmanCore.mvPolyShiftDiff`:
  discrete shift-difference operators on `Polynomial ℤ` and `MvPolynomial (Fin d) ℤ`.
- `PaperLib.Dynamics.AvilaHochmanCore.PetSignature`, `PaperLib.Dynamics.AvilaHochmanCore.PetLt`,
  `PaperLib.Dynamics.AvilaHochmanCore.petSignature`,
  `PaperLib.Dynamics.AvilaHochmanCore.petStepFamily`:
  PET-induction complexity signature, colexicographic ordering, and PET-differenced family.

## Main results

- `PaperLib.Dynamics.AvilaHochmanCore.wellFounded_petLt`,
  `PaperLib.Dynamics.AvilaHochmanCore.petSignature_petStepFamily_lt_of_nonconst`:
  well-foundedness of `PetLt` and strict PET-step complexity descent.
- `PaperLib.Dynamics.AvilaHochmanCore.vanDerCorput_finset_identity`,
  `PaperLib.Dynamics.AvilaHochmanCore.vanDerCorput_Icc_bound`,
  `PaperLib.Dynamics.AvilaHochmanCore.vanDerCorput_Icc_unitShift_bound`,
  `PaperLib.Dynamics.AvilaHochmanCore.tendsto_folner_average_zero_of_vanDerCorput`:
  finite-set and asymptotic Følner van der Corput inequalities in complex inner product spaces.

## References

- V. Bergelson and A. Leibman, *Polynomial extensions of van der Waerden's and Szemerédi's
  theorems*, J. Amer. Math. Soc. **9** (1996), no. 3, 725–753.
- V. Bergelson, H. Furstenberg, and R. McCutcheon, *IP-sets and polynomial recurrence*,
  Ergodic Theory Dynam. Systems **16** (1996), no. 5, 963–974.
- J. G. van der Corput, *Diophantische Ungleichungen. I. Zur Gleichverteilung Modulo Eins*,
  Acta Math. **56** (1931), 373–456.
-/

public section

namespace PaperLib.Dynamics.AvilaHochmanCore

section PolynomialDifferences

/-- Relative forward shift difference `P(X + h) - Q(X)` for `P, Q : ℤ[X]` and `h : ℤ`. -/
@[expose] noncomputable def polyShiftDiffRel (h : ℤ) (P Q : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C h) - Q

/-- Definitional unfolding of `polyShiftDiffRel`. -/
theorem polyShiftDiffRel_def (h : ℤ) (P Q : Polynomial ℤ) :
    polyShiftDiffRel h P Q = P.comp (Polynomial.X + Polynomial.C h) - Q := rfl

/-- Evaluation of `polyShiftDiffRel h P Q` at `n : ℤ`. -/
@[simp, grind =]
theorem eval_polyShiftDiffRel (h : ℤ) (P Q : Polynomial ℤ) (n : ℤ) :
    (polyShiftDiffRel h P Q).eval n = P.eval (n + h) - Q.eval n := by
  simp [polyShiftDiffRel]

/-- Forward shift difference `P(X + h) - P(X)` for `P : ℤ[X]` and `h : ℤ`. -/
@[expose] noncomputable def polyShiftDiff (h : ℤ) (P : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C h) - P

/-- Definitional unfolding of `polyShiftDiff`. -/
theorem polyShiftDiff_def (h : ℤ) (P : Polynomial ℤ) :
    polyShiftDiff h P = P.comp (Polynomial.X + Polynomial.C h) - P := rfl

/-- Relationship between `polyShiftDiff` and `polyShiftDiffRel`. -/
theorem polyShiftDiff_eq_self (h : ℤ) (P : Polynomial ℤ) :
    polyShiftDiff h P = polyShiftDiffRel h P P := rfl

/-- Evaluation of `polyShiftDiff h P` at `n : ℤ`. -/
@[simp, grind =]
theorem eval_polyShiftDiff (h : ℤ) (P : Polynomial ℤ) (n : ℤ) :
    (polyShiftDiff h P).eval n = P.eval (n + h) - P.eval n := by
  simp [polyShiftDiff]

/-- Shift difference by `0` vanishes identically. -/
@[simp]
theorem polyShiftDiff_zero (P : Polynomial ℤ) : polyShiftDiff 0 P = 0 := by
  simp [polyShiftDiff]

/-- Shift difference of `0` vanishes identically. -/
@[simp]
theorem zero_polyShiftDiff (h : ℤ) : polyShiftDiff h 0 = 0 := by
  simp [polyShiftDiff]

/-- Shift difference of a constant polynomial vanishes identically. -/
theorem polyShiftDiff_C (h c : ℤ) : polyShiftDiff h (Polynomial.C c) = 0 := by
  simp [polyShiftDiff]

private theorem hasseDeriv_pred_eq {P : Polynomial ℤ} (hP : 1 ≤ P.natDegree) :
    P.hasseDeriv (P.natDegree - 1) =
      Polynomial.C (P.coeff (P.natDegree - 1)) +
        Polynomial.C ((P.natDegree : ℤ) * P.leadingCoeff) * Polynomial.X := by
  set d := P.natDegree
  rw [Polynomial.hasseDeriv_apply, Polynomial.sum_def]
  have hsub : P.support ⊆ Finset.range (d + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)))
  rw [Finset.sum_subset hsub (fun i _ hi ↦ by
    rw [Polynomial.notMem_support_iff.mp hi, mul_zero, Polynomial.monomial_zero_right])]
  have hsplit : Finset.range (d + 1) = insert d (insert (d - 1) (Finset.range (d - 1))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert Finset.notMem_range_self]
  have hzero : ∀ i ∈ Finset.range (d - 1),
      Polynomial.monomial (i - (d - 1)) (↑(i.choose (d - 1)) * P.coeff i) = 0 := fun i hi ↦ by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul,
      Polynomial.monomial_zero_right]
  rw [Finset.sum_eq_zero hzero, add_zero]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hch1 : d.choose (d - 1) = d := by
    rw [hm, Nat.succ_sub_one, Nat.choose_succ_self_right]
  rw [show d - (d - 1) = 1 by omega, Nat.sub_self, hch1, Nat.choose_self, Nat.cast_one, one_mul,
    Polynomial.monomial_zero_left, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one,
    Polynomial.leadingCoeff, add_comm]

private theorem coeff_polyShiftDiff_pred {P : Polynomial ℤ} (hP : 1 ≤ P.natDegree) (h : ℤ) :
    (polyShiftDiff h P).coeff (P.natDegree - 1) = (P.natDegree : ℤ) * h * P.leadingCoeff := by
  rw [polyShiftDiff, Polynomial.coeff_sub, ← Polynomial.taylor_apply, Polynomial.taylor_coeff,
    hasseDeriv_pred_eq hP]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

private theorem coeff_polyShiftDiff_eq_zero_of_lt {P : Polynomial ℤ} (hP : 1 ≤ P.natDegree)
    (h : ℤ) {k : ℕ} (hk : P.natDegree - 1 < k) : (polyShiftDiff h P).coeff k = 0 := by
  rw [polyShiftDiff, Polynomial.coeff_sub, ← Polynomial.taylor_apply, Polynomial.taylor_coeff]
  rcases eq_or_lt_of_le (by omega : P.natDegree ≤ k) with rfl | hlt
  · rw [Polynomial.hasseDeriv_natDegree_eq_C, Polynomial.eval_C, Polynomial.coeff_natDegree,
      sub_self]
  · rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree P k hlt, Polynomial.eval_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_zero]

/-- For `1 ≤ P.natDegree` and `h ≠ 0`, `polyShiftDiff h P` has degree `P.natDegree - 1`. -/
theorem natDegree_polyShiftDiff {P : Polynomial ℤ} (hP : 1 ≤ P.natDegree) {h : ℤ}
    (hh : h ≠ 0) : (polyShiftDiff h P).natDegree = P.natDegree - 1 := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  have hne : (polyShiftDiff h P).coeff (P.natDegree - 1) ≠ 0 := by
    rw [coeff_polyShiftDiff_pred hP h]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hh)
      (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun k hk ↦ coeff_polyShiftDiff_eq_zero_of_lt hP h hk) hne

/-- For `1 ≤ P.natDegree` and `h ≠ 0`, `(polyShiftDiff h P).leadingCoeff` equals
`P.natDegree * h * P.leadingCoeff`. -/
theorem leadingCoeff_polyShiftDiff {P : Polynomial ℤ} (hP : 1 ≤ P.natDegree) {h : ℤ}
    (hh : h ≠ 0) :
    (polyShiftDiff h P).leadingCoeff = (P.natDegree : ℤ) * h * P.leadingCoeff := by
  rw [Polynomial.leadingCoeff, natDegree_polyShiftDiff hP hh, coeff_polyShiftDiff_pred hP h]

/-- For `1 ≤ P.natDegree` and any `h : ℤ`, `(polyShiftDiff h P).natDegree < P.natDegree`. -/
theorem natDegree_polyShiftDiff_lt {P : Polynomial ℤ} (hP : 1 ≤ P.natDegree) (h : ℤ) :
    (polyShiftDiff h P).natDegree < P.natDegree := by
  by_cases hh : h = 0
  · subst hh; simp only [polyShiftDiff_zero, Polynomial.natDegree_zero]; omega
  · rw [natDegree_polyShiftDiff hP hh]; omega

/-- If `P` and `Q` have equal positive degree and equal leading coefficient, then
`(polyShiftDiffRel h P Q).natDegree < P.natDegree`. -/
theorem natDegree_polyShiftDiffRel_lt {P Q : Polynomial ℤ} (hdeg : P.natDegree = Q.natDegree)
    (hP : 1 ≤ P.natDegree) (hlc : P.leadingCoeff = Q.leadingCoeff) (h : ℤ) :
    (polyShiftDiffRel h P Q).natDegree < P.natDegree := by
  have hdecomp : polyShiftDiffRel h P Q = polyShiftDiff h P + (P - Q) := by
    simp only [polyShiftDiffRel, polyShiftDiff]; abel
  rw [hdecomp]
  have h2 : (P - Q).natDegree < P.natDegree := by
    by_cases hsub : P - Q = 0
    · rw [hsub, Polynomial.natDegree_zero]; omega
    · refine lt_of_le_of_ne
        ((Polynomial.natDegree_sub_le P Q).trans (by rw [hdeg, max_self])) fun heq ↦ ?_
      have hne := Polynomial.leadingCoeff_ne_zero.mpr hsub
      rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, Polynomial.coeff_natDegree,
        show Q.coeff P.natDegree = Q.leadingCoeff by rw [hdeg, Polynomial.coeff_natDegree],
        hlc, sub_self] at hne
      exact hne rfl
  exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (natDegree_polyShiftDiff_lt hP h) h2)

/-- If `Q.natDegree < P.natDegree`, then `polyShiftDiffRel h P Q` preserves `P.natDegree` and
`P.leadingCoeff`. -/
theorem natDegree_polyShiftDiffRel_of_lt {P Q : Polynomial ℤ} (hlt : Q.natDegree < P.natDegree)
    (h : ℤ) :
    (polyShiftDiffRel h P Q).natDegree = P.natDegree ∧
      (polyShiftDiffRel h P Q).leadingCoeff = P.leadingCoeff := by
  rw [polyShiftDiffRel, ← Polynomial.taylor_apply]
  have hdeg : (Polynomial.taylor h P).natDegree = P.natDegree := Polynomial.natDegree_taylor P h
  have hres : (Polynomial.taylor h P - Q).natDegree = P.natDegree := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_neg, hdeg]; exact hlt), hdeg]
  refine ⟨hres, ?_⟩
  rw [Polynomial.leadingCoeff, hres, Polynomial.coeff_sub,
    show (Polynomial.taylor h P).coeff P.natDegree = P.leadingCoeff by
      rw [← hdeg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_taylor],
    Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_zero]

/-- If `P.natDegree = Q.natDegree` and `P.leadingCoeff ≠ Q.leadingCoeff`, then
`polyShiftDiffRel h P Q` preserves `P.natDegree` and has leading coefficient
`P.leadingCoeff - Q.leadingCoeff`. -/
theorem natDegree_polyShiftDiffRel_of_leadingCoeff_ne {P Q : Polynomial ℤ}
    (hdeg : P.natDegree = Q.natDegree) (hlc : P.leadingCoeff ≠ Q.leadingCoeff) (h : ℤ) :
    (polyShiftDiffRel h P Q).natDegree = P.natDegree ∧
      (polyShiftDiffRel h P Q).leadingCoeff = P.leadingCoeff - Q.leadingCoeff := by
  rw [polyShiftDiffRel, ← Polynomial.taylor_apply]
  have hTdeg : (Polynomial.taylor h P).natDegree = P.natDegree := Polynomial.natDegree_taylor P h
  have hcoeff :
      (Polynomial.taylor h P - Q).coeff P.natDegree = P.leadingCoeff - Q.leadingCoeff := by
    rw [Polynomial.coeff_sub,
      show (Polynomial.taylor h P).coeff P.natDegree = P.leadingCoeff by
        rw [← hTdeg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_taylor],
      show Q.coeff P.natDegree = Q.leadingCoeff by rw [hdeg, Polynomial.coeff_natDegree]]
  have hres : (Polynomial.taylor h P - Q).natDegree = P.natDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      ((Polynomial.natDegree_sub_le _ _).trans (by rw [hTdeg, hdeg, max_self]))
      (by rw [hcoeff]; exact sub_ne_zero.mpr hlc)
  exact ⟨hres, by rw [Polynomial.leadingCoeff, hres, hcoeff]⟩

/-- Iterated forward shift difference along `h : Fin r → ℤ`. -/
@[expose] noncomputable def iterPolyDiff : {r : ℕ} → (Fin r → ℤ) → Polynomial ℤ → Polynomial ℤ
  | 0, _, P => P
  | _ + 1, h, P => iterPolyDiff (Fin.tail h) (polyShiftDiff (h 0) P)

/-- Definitional unfolding of `iterPolyDiff` at `0`. -/
@[simp, grind =]
theorem iterPolyDiff_zero (h : Fin 0 → ℤ) (P : Polynomial ℤ) : iterPolyDiff h P = P := rfl

/-- Definitional unfolding of `iterPolyDiff` at `r + 1`. -/
@[simp, grind =]
theorem iterPolyDiff_succ {r : ℕ} (h : Fin (r + 1) → ℤ) (P : Polynomial ℤ) :
    iterPolyDiff h P = iterPolyDiff (Fin.tail h) (polyShiftDiff (h 0) P) := rfl

/-- Iterated shift difference of `0` vanishes identically. -/
@[simp]
theorem iterPolyDiff_zero_poly : ∀ {r : ℕ} (h : Fin r → ℤ), iterPolyDiff h 0 = 0
  | 0, _ => rfl
  | _ + 1, h => by simp [iterPolyDiff_succ, iterPolyDiff_zero_poly]

private theorem iterPolyDiff_eq_C_of_eq :
    ∀ {r : ℕ} {P : Polynomial ℤ} (_ : P.natDegree = r) (h : Fin r → ℤ),
      iterPolyDiff h P = Polynomial.C ((Nat.factorial r : ℤ) * P.leadingCoeff * ∏ i, h i)
  | 0, P, hr, h => by
    rw [iterPolyDiff_zero]
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr
    have hlc : P.leadingCoeff = P.coeff 0 := by rw [Polynomial.leadingCoeff, hr]
    simp [hlc, ← hC]
  | r + 1, P, hr, h => by
    rw [iterPolyDiff_succ]
    by_cases hh0 : h 0 = 0
    · rw [hh0, polyShiftDiff_zero, iterPolyDiff_zero_poly]
      simp [Fin.prod_univ_succ, hh0]
    · have hP1 : 1 ≤ P.natDegree := by omega
      have hdeg1 : (polyShiftDiff (h 0) P).natDegree = r := by
        rw [natDegree_polyShiftDiff hP1 hh0, hr, Nat.add_sub_cancel]
      have hlc1 : (polyShiftDiff (h 0) P).leadingCoeff =
          ((r + 1 : ℕ) : ℤ) * h 0 * P.leadingCoeff := by
        rw [leadingCoeff_polyShiftDiff hP1 hh0, hr]
      rw [iterPolyDiff_eq_C_of_eq hdeg1 (Fin.tail h), hlc1]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, Fin.prod_univ_succ]
      change (Nat.factorial r : ℤ) * (((r + 1 : ℕ) : ℤ) * h 0 * P.leadingCoeff) *
          ∏ i : Fin r, h i.succ =
        ((r + 1 : ℕ) : ℤ) * (Nat.factorial r : ℤ) * P.leadingCoeff *
          (h 0 * ∏ i : Fin r, h i.succ)
      ring

/-- Applying `P.natDegree` iterated forward differences reduces `P` to the constant polynomial
`(P.natDegree)! * P.leadingCoeff * ∏ i, h i`. -/
theorem iterPolyDiff_natDegree_eq_C (P : Polynomial ℤ) (h : Fin P.natDegree → ℤ) :
    iterPolyDiff h P =
      Polynomial.C ((Nat.factorial P.natDegree : ℤ) * P.leadingCoeff * ∏ i, h i) :=
  iterPolyDiff_eq_C_of_eq rfl h

/-- After `P.natDegree` iterated forward differences, the resulting polynomial has degree `0`. -/
theorem natDegree_iterPolyDiff_eq_zero (P : Polynomial ℤ) (h : Fin P.natDegree → ℤ) :
    (iterPolyDiff h P).natDegree = 0 := by
  rw [iterPolyDiff_natDegree_eq_C, Polynomial.natDegree_C]

/-- Evaluation of the `P.natDegree`-fold forward difference at `n : ℤ`. -/
theorem eval_iterPolyDiff_natDegree (P : Polynomial ℤ) (h : Fin P.natDegree → ℤ) (n : ℤ) :
    (iterPolyDiff h P).eval n =
      (Nat.factorial P.natDegree : ℤ) * P.leadingCoeff * ∏ i, h i := by
  rw [iterPolyDiff_natDegree_eq_C, Polynomial.eval_C]

/-- Alternation formula expressing `(iterPolyDiff h P).eval n` over finite subsets of `Fin r`. -/
theorem eval_iterPolyDiff_eq_sum_powerset :
    ∀ {r : ℕ} (h : Fin r → ℤ) (P : Polynomial ℤ) (n : ℤ),
      (iterPolyDiff h P).eval n =
        ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℤ) ^ (r - I.card) * P.eval (n + ∑ i ∈ I, h i)
  | 0, _, _, _ => by simp
  | r + 1, h, P, n => by
    rw [iterPolyDiff_succ, eval_iterPolyDiff_eq_sum_powerset (Fin.tail h) (polyShiftDiff (h 0) P) n]
    simp only [eval_polyShiftDiff, mul_sub, Finset.sum_sub_distrib]
    have huniv : (Finset.univ : Finset (Fin (r + 1))) =
        insert 0 ((Finset.univ : Finset (Fin r)).image Fin.succ) := by
      ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
    have h0_not : (0 : Fin (r + 1)) ∉ (Finset.univ : Finset (Fin r)).image Fin.succ := by simp
    rw [huniv, Finset.sum_powerset_insert h0_not]
    have hinj : Function.Injective (Finset.image (Fin.succ : Fin r → Fin (r + 1))) :=
      Finset.image_injective (Fin.succ_injective r)
    have hsum1 :
        ∑ I ∈ ((Finset.univ : Finset (Fin r)).image Fin.succ).powerset,
          (-1 : ℤ) ^ (r + 1 - I.card) * P.eval (n + ∑ i ∈ I, h i) =
        - ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℤ) ^ (r - J.card) * P.eval (n + ∑ j ∈ J, h j.succ) := by
      rw [Finset.powerset_image, Finset.sum_image (fun _ _ _ _ hJ ↦ hinj hJ),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hle : J.card ≤ r := by simpa using Finset.card_le_card (Finset.mem_powerset.mp hJ)
      rw [Finset.card_image_of_injective J (Fin.succ_injective r),
        show r + 1 - J.card = (r - J.card) + 1 by omega, pow_succ',
        Finset.sum_image (fun _ _ _ _ hab ↦ Fin.succ_injective r hab)]
      ring
    have hsum2 :
        ∑ I ∈ ((Finset.univ : Finset (Fin r)).image Fin.succ).powerset,
          (-1 : ℤ) ^ (r + 1 - (insert 0 I).card) * P.eval (n + ∑ i ∈ insert 0 I, h i) =
        ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℤ) ^ (r - J.card) * P.eval (n + ∑ j ∈ J, h j.succ + h 0) := by
      rw [Finset.powerset_image, Finset.sum_image (fun _ _ _ _ hJ ↦ hinj hJ)]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have h0J : (0 : Fin (r + 1)) ∉ J.image Fin.succ := by simp
      have hins : ∑ i ∈ insert (0 : Fin (r + 1)) (J.image Fin.succ), h i =
          h 0 + ∑ i ∈ J.image Fin.succ, h i := Finset.sum_insert h0J
      rw [Finset.card_insert_of_notMem h0J,
        Finset.card_image_of_injective J (Fin.succ_injective r), Nat.add_sub_add_right,
        hins, Finset.sum_image (fun _ _ _ _ hab ↦ Fin.succ_injective r hab)]
      ring_nf
    rw [hsum1, hsum2, sub_eq_add_neg, add_comm]
    rfl

/-- If `P(n + s) = 0` on the finite IP-set `Hindman.FSFin h`, then `(iterPolyDiff h P).eval n`
equals `(-1)^r * P(n)`. -/
theorem eval_iterPolyDiff_of_forall_fsFin {r : ℕ} (h : Fin r → ℤ) (P : Polynomial ℤ) (n : ℤ)
    (hfs : ∀ s : ℤ, Hindman.FSFin h s → P.eval (n + s) = 0) :
    (iterPolyDiff h P).eval n = (-1 : ℤ) ^ r * P.eval n := by
  rw [eval_iterPolyDiff_eq_sum_powerset]
  have hmem : (∅ : Finset (Fin r)) ∈ (Finset.univ : Finset (Fin r)).powerset :=
    Finset.empty_mem_powerset Finset.univ
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest :
      ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset.erase ∅,
        (-1 : ℤ) ^ (r - I.card) * P.eval (n + ∑ i ∈ I, h i) = 0 := by
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    have hIP : Hindman.FSFin h (∑ i ∈ I, h i) :=
      (Hindman.fsFin_iff_exists_finsetSum).mpr
        ⟨I, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1, rfl⟩
    rw [hfs _ hIP, mul_zero]
  rw [hrest, add_zero, Finset.card_empty, Nat.sub_zero, Finset.sum_empty, add_zero]

/-- Multivariate forward shift difference `p(X + h) - p(X)` on `MvPolynomial (Fin d) ℤ`. -/
@[expose] noncomputable def mvPolyShiftDiff {d : ℕ} (h : Fin d → ℤ)
    (p : MvPolynomial (Fin d) ℤ) : MvPolynomial (Fin d) ℤ :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i)) p - p

/-- Definitional unfolding of `mvPolyShiftDiff`. -/
theorem mvPolyShiftDiff_def {d : ℕ} (h : Fin d → ℤ) (p : MvPolynomial (Fin d) ℤ) :
    mvPolyShiftDiff h p =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i)) p - p := rfl

private theorem eval_aeval_shift {d : ℕ} (h : Fin d → ℤ) (p : MvPolynomial (Fin d) ℤ)
    (x : Fin d → ℤ) :
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i)) p).eval x =
      p.eval (x + h) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X _ i ihp =>
    rw [map_mul, map_mul, map_mul, ihp, MvPolynomial.aeval_X, map_add, MvPolynomial.eval_X]
    simp

/-- Evaluation of `mvPolyShiftDiff h p` at `x : Fin d → ℤ`. -/
@[simp, grind =]
theorem eval_mvPolyShiftDiff {d : ℕ} (h : Fin d → ℤ) (p : MvPolynomial (Fin d) ℤ)
    (x : Fin d → ℤ) :
    (mvPolyShiftDiff h p).eval x = p.eval (x + h) - p.eval x := by
  rw [mvPolyShiftDiff, MvPolynomial.eval_sub, eval_aeval_shift]

private theorem totalDegree_sum_le {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℤ) {B : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_cons_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

private theorem totalDegree_aeval_shift_monomial_le {d : ℕ} (h : Fin d → ℤ) (e : Fin d →₀ ℕ) :
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i))
      (MvPolynomial.monomial e (1 : ℤ))).totalDegree ≤ e.sum (fun _ m ↦ m) := by
  induction e using Finsupp.induction with
  | zero => simp
  | single_add i k e' _ _ ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single i k + e') (1 : ℤ) =
        MvPolynomial.X i ^ k * MvPolynomial.monomial e' 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, map_mul, map_pow, MvPolynomial.aeval_X]
    have hC : (MvPolynomial.C (h i) : MvPolynomial (Fin d) ℤ).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
    have hlin : (MvPolynomial.X i + MvPolynomial.C (h i) : MvPolynomial (Fin d) ℤ).totalDegree ≤
        1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X i).le hC)
    have hpow : ((MvPolynomial.X i + MvPolynomial.C (h i) :
        MvPolynomial (Fin d) ℤ) ^ k).totalDegree ≤ k :=
      (MvPolynomial.totalDegree_pow _ k).trans (by simpa using Nat.mul_le_mul_left k hlin)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hpow ih)

private theorem totalDegree_shift_monomial_sub_lt {d : ℕ} (h : Fin d → ℤ) :
    ∀ {e : Fin d →₀ ℕ}, e ≠ 0 →
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i))
        (MvPolynomial.monomial e (1 : ℤ)) - MvPolynomial.monomial e 1).totalDegree <
        e.sum (fun _ m ↦ m) := by
  intro e he
  induction e using Finsupp.induction with
  | zero => exact False.elim (he rfl)
  | single_add i k e' _ hk ih =>
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hmon : MvPolynomial.monomial (Finsupp.single i k + e') (1 : ℤ) =
        MvPolynomial.X i ^ k * MvPolynomial.monomial e' 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, map_mul, map_pow, MvPolynomial.aeval_X,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    set φ : MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin d) ℤ :=
      MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (h j))
    have hsplit : (MvPolynomial.X i + MvPolynomial.C (h i)) ^ k * φ (MvPolynomial.monomial e' 1) -
        MvPolynomial.X i ^ k * MvPolynomial.monomial e' 1 =
        ((MvPolynomial.X i + MvPolynomial.C (h i)) ^ k - MvPolynomial.X i ^ k) *
          φ (MvPolynomial.monomial e' 1) +
        MvPolynomial.X i ^ k * (φ (MvPolynomial.monomial e' 1) - MvPolynomial.monomial e' 1) := by
      ring
    rw [hsplit]
    have hbin : (MvPolynomial.X i + MvPolynomial.C (h i) : MvPolynomial (Fin d) ℤ) ^ k -
        MvPolynomial.X i ^ k =
        ∑ j ∈ Finset.range k,
          MvPolynomial.X i ^ j * MvPolynomial.C (h i ^ (k - j) * (k.choose j : ℤ)) := by
      rw [add_pow, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, map_natCast]
      ring
    have hpow_sub : ((MvPolynomial.X i + MvPolynomial.C (h i) :
        MvPolynomial (Fin d) ℤ) ^ k - MvPolynomial.X i ^ k).totalDegree ≤ k - 1 := by
      rw [hbin]
      refine totalDegree_sum_le (Finset.range k) _ fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have h1 : (MvPolynomial.X i ^ j : MvPolynomial (Fin d) ℤ).totalDegree ≤ j :=
        (MvPolynomial.totalDegree_pow _ j).trans
          (by simp)
      have h2 : (MvPolynomial.C (h i ^ (k - j) * (k.choose j : ℤ)) :
          MvPolynomial (Fin d) ℤ).totalDegree ≤ 0 := (MvPolynomial.totalDegree_C _).le
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hshift_le : (φ (MvPolynomial.monomial e' 1)).totalDegree ≤ e'.sum (fun _ m ↦ m) :=
      totalDegree_aeval_shift_monomial_le h e'
    have hterm1 : (((MvPolynomial.X i + MvPolynomial.C (h i)) ^ k - MvPolynomial.X i ^ k) *
        φ (MvPolynomial.monomial e' 1)).totalDegree < k + e'.sum (fun _ m ↦ m) := by
      have hle := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hpow_sub hshift_le)
      omega
    have hterm2 : (MvPolynomial.X i ^ k *
        (φ (MvPolynomial.monomial e' 1) - MvPolynomial.monomial e' 1)).totalDegree <
        k + e'.sum (fun _ m ↦ m) := by
      by_cases he' : e' = 0
      · subst he'; simp [φ]; omega
      · have hXk : (MvPolynomial.X i ^ k : MvPolynomial (Fin d) ℤ).totalDegree ≤ k :=
          (MvPolynomial.totalDegree_pow _ k).trans
            (by simp)
        exact (MvPolynomial.totalDegree_mul _ _).trans_lt (add_lt_add_of_le_of_lt hXk (ih he'))
    exact (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt hterm1 hterm2)

/-- For `p : MvPolynomial (Fin d) ℤ` with `1 ≤ p.totalDegree` and any `h : Fin d → ℤ`,
`(mvPolyShiftDiff h p).totalDegree < p.totalDegree`. -/
theorem totalDegree_mvPolyShiftDiff_lt {d : ℕ} (h : Fin d → ℤ) {p : MvPolynomial (Fin d) ℤ}
    (hp : 1 ≤ p.totalDegree) : (mvPolyShiftDiff h p).totalDegree < p.totalDegree := by
  set φ : MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin d) ℤ :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i))
  have hp_sum : p = ∑ e ∈ p.support, p.coeff e • MvPolynomial.monomial e 1 := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hdiff : mvPolyShiftDiff h p =
      ∑ e ∈ p.support, p.coeff e • (φ (MvPolynomial.monomial e 1) - MvPolynomial.monomial e 1) := by
    rw [mvPolyShiftDiff]
    conv_lhs => arg 1; arg 2; rw [hp_sum]
    conv_lhs => arg 2; rw [hp_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, smul_sub]
  rw [hdiff]
  have hlt_sup : ∀ e ∈ p.support,
      (p.coeff e • (φ (MvPolynomial.monomial e 1) - MvPolynomial.monomial e 1)).totalDegree ≤
        p.totalDegree - 1 := by
    intro e he
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    by_cases he0 : e = 0
    · subst he0; simp [φ]
    · have h1 : (φ (MvPolynomial.monomial e 1) - MvPolynomial.monomial e 1).totalDegree <
          e.sum (fun _ m ↦ m) := totalDegree_shift_monomial_sub_lt h he0
      have h2 := MvPolynomial.le_totalDegree he
      omega
  exact (totalDegree_sum_le p.support _ hlt_sup).trans_lt (by omega)

end PolynomialDifferences

section PetOrdering

/-- Complexity signature of a finite polynomial family: maps each degree `k ≥ 1` to the number
of distinct leading coefficients of degree-`k` polynomials in the family. -/
abbrev PetSignature := ℕ →₀ ℕ

/-- Colexicographic strict order on `PetSignature`. -/
@[expose] def PetLt (a b : PetSignature) : Prop :=
  ∃ k : ℕ, a k < b k ∧ ∀ j : ℕ, k < j → a j = b j

/-- Definitional unfolding of `PetLt`. -/
theorem petLt_def (a b : PetSignature) :
    PetLt a b = (∃ k : ℕ, a k < b k ∧ ∀ j : ℕ, k < j → a j = b j) := rfl

/-- Characterization of `PetLt`. -/
@[grind =]
theorem petLt_iff {a b : PetSignature} :
    PetLt a b ↔ ∃ k : ℕ, a k < b k ∧ ∀ j : ℕ, k < j → a j = b j := Iff.rfl

/-- The Bergelson--Leibman PET-induction complexity order `PetLt` is well-founded. -/
theorem wellFounded_petLt : WellFounded PetLt := by
  have hwf : WellFounded (Finsupp.Lex (fun j k : ℕ ↦ k < j) ((· < ·) : ℕ → ℕ → Prop)) := by
    refine Finsupp.Lex.wellFounded' (fun n ↦ Nat.not_lt_zero n) Nat.lt_wfRel.wf
      (r := fun j k : ℕ ↦ k < j) ?_
    have hswap : Function.swap (fun j k : ℕ ↦ k < j) = ((· < ·) : ℕ → ℕ → Prop) := rfl
    rw [hswap]
    exact Nat.lt_wfRel.wf
  refine hwf.mono fun {a b} hab ↦ ?_
  obtain ⟨k, hlt, heq⟩ := hab
  exact ⟨k, fun j hj ↦ heq j hj, hlt⟩

/-- Complexity signature of `F : Finset (Polynomial ℤ)`. -/
@[expose] noncomputable def petSignature (F : Finset (Polynomial ℤ)) : PetSignature :=
  Finsupp.onFinset
    ((F.image Polynomial.natDegree).filter (1 ≤ ·))
    (fun k ↦ if 1 ≤ k then
      ((F.filter (fun P ↦ P.natDegree = k)).image Polynomial.leadingCoeff).card else 0)
    (by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_image]
      split_ifs at hk with hk1
      · obtain ⟨_, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hk)
        obtain ⟨P, hP, _⟩ := Finset.mem_image.mp hmem
        exact ⟨⟨P, (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩, hk1⟩
      · exact False.elim (hk rfl))

/-- Definitional unfolding of `petSignature`. -/
theorem petSignature_def (F : Finset (Polynomial ℤ)) :
    petSignature F =
      Finsupp.onFinset
        ((F.image Polynomial.natDegree).filter (1 ≤ ·))
        (fun k ↦ if 1 ≤ k then
          ((F.filter (fun P ↦ P.natDegree = k)).image Polynomial.leadingCoeff).card else 0)
        (by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_image]
          split_ifs at hk with hk1
          · obtain ⟨_, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hk)
            obtain ⟨P, hP, _⟩ := Finset.mem_image.mp hmem
            exact ⟨⟨P, (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩, hk1⟩
          · exact False.elim (hk rfl)) := rfl

/-- Evaluation of `petSignature F` at degree `k : ℕ`. -/
@[grind =]
theorem petSignature_apply (F : Finset (Polynomial ℤ)) (k : ℕ) :
    petSignature F k =
      if 1 ≤ k then
        ((F.filter (fun P ↦ P.natDegree = k)).image Polynomial.leadingCoeff).card
      else 0 := rfl

/-- Evaluation of `petSignature F` at degree `k ≥ 1`. -/
theorem petSignature_apply_of_one_le (F : Finset (Polynomial ℤ)) {k : ℕ} (hk : 1 ≤ k) :
    petSignature F k =
      ((F.filter (fun P ↦ P.natDegree = k)).image Polynomial.leadingCoeff).card := by
  simp [petSignature_apply, hk]

/-- `petSignature F` vanishes at degree `0`. -/
theorem petSignature_zero (F : Finset (Polynomial ℤ)) : petSignature F 0 = 0 := by
  simp [petSignature_apply]

/-- PET-differenced polynomial family `{P(X + h) - Q(X) : P ∈ F} ∪ {Q(X + h) - Q(X)}`
filtered to non-constant polynomials (`1 ≤ natDegree`). -/
@[expose] noncomputable def petStepFamily (F : Finset (Polynomial ℤ)) (Q : Polynomial ℤ) (h : ℤ) :
    Finset (Polynomial ℤ) :=
  ((F.image (fun P ↦ polyShiftDiffRel h P Q)) ∪ {polyShiftDiff h Q}).filter
    (fun R ↦ 1 ≤ R.natDegree)

/-- Definitional unfolding of `petStepFamily`. -/
theorem petStepFamily_def (F : Finset (Polynomial ℤ)) (Q : Polynomial ℤ) (h : ℤ) :
    petStepFamily F Q h =
      ((F.image (fun P ↦ polyShiftDiffRel h P Q)) ∪ {polyShiftDiff h Q}).filter
        (fun R ↦ 1 ≤ R.natDegree) := rfl

/-- Membership characterization for `petStepFamily F Q h`. -/
@[grind =]
theorem mem_petStepFamily_iff {F : Finset (Polynomial ℤ)} {Q : Polynomial ℤ} {h : ℤ}
    {R : Polynomial ℤ} :
    R ∈ petStepFamily F Q h ↔
      1 ≤ R.natDegree ∧ ((∃ P ∈ F, polyShiftDiffRel h P Q = R) ∨ polyShiftDiff h Q = R) := by
  simp only [petStepFamily, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
    Finset.mem_singleton]
  aesop

/-- When `Q ∈ F`, membership in `petStepFamily F Q h` simplifies. -/
theorem mem_petStepFamily_iff_of_mem {F : Finset (Polynomial ℤ)} {Q : Polynomial ℤ} (hQ : Q ∈ F)
    {h : ℤ} {R : Polynomial ℤ} :
    R ∈ petStepFamily F Q h ↔ 1 ≤ R.natDegree ∧ ∃ P ∈ F, polyShiftDiffRel h P Q = R := by
  rw [mem_petStepFamily_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun hP ↦ Or.inl hP⟩
  rintro (hP | rfl)
  · exact hP
  · exact ⟨Q, hQ, rfl⟩

/-- Every polynomial in `petStepFamily F Q h` is non-constant. -/
theorem petStepFamily_nonconst (F : Finset (Polynomial ℤ)) (Q : Polynomial ℤ) (h : ℤ) :
    ∀ R ∈ petStepFamily F Q h, 1 ≤ R.natDegree :=
  fun _ hR ↦ (mem_petStepFamily_iff.mp hR).1

/-- When `2 ≤ Q.natDegree` and `h ≠ 0`, `petStepFamily F Q h` is nonempty. -/
theorem petStepFamily_nonempty_of_two_le_natDegree (F : Finset (Polynomial ℤ))
    {Q : Polynomial ℤ} (hQ2 : 2 ≤ Q.natDegree) {h : ℤ} (hh : h ≠ 0) :
    (petStepFamily F Q h).Nonempty := by
  refine ⟨polyShiftDiff h Q, mem_petStepFamily_iff.mpr ⟨?_, Or.inr rfl⟩⟩
  rw [natDegree_polyShiftDiff (by omega) hh]
  omega

/-- Sharp PET-step complexity descent for non-constant families `F` when `Q ∈ F` has minimal
degree in `F`. -/
theorem petSignature_petStepFamily_lt_of_nonconst {F : Finset (Polynomial ℤ)}
    (hF : ∀ P ∈ F, 1 ≤ P.natDegree) {Q : Polynomial ℤ} (hQ : Q ∈ F)
    (hQmin : ∀ P ∈ F, Q.natDegree ≤ P.natDegree) (h : ℤ) :
    PetLt (petSignature (petStepFamily F Q h)) (petSignature F) := by
  set d₀ := Q.natDegree
  have hd₀ : 1 ≤ d₀ := hF Q hQ
  set F' := petStepFamily F Q h
  refine ⟨d₀, ?_, ?_⟩
  · rw [petSignature_apply_of_one_le F' hd₀, petSignature_apply_of_one_le F hd₀]
    set L := (F.filter (fun P ↦ P.natDegree = d₀)).image Polynomial.leadingCoeff
    set L' := (F'.filter (fun R ↦ R.natDegree = d₀)).image Polynomial.leadingCoeff
    set c₀ := Q.leadingCoeff
    have hc₀ : c₀ ∈ L :=
      Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, rfl⟩, rfl⟩
    have hsub : L' ⊆ (L.erase c₀).image (· - c₀) := by
      intro c' hc'
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨hRF', hRdeg⟩ := Finset.mem_filter.mp hR
      obtain ⟨_, P, hPF, rfl⟩ := (mem_petStepFamily_iff_of_mem hQ).mp hRF'
      have hP_le : d₀ ≤ P.natDegree := hQmin P hPF
      have hP_eq : P.natDegree = d₀ := by
        by_contra hne
        have hdeg_eq := (natDegree_polyShiftDiffRel_of_lt
          (lt_of_le_of_ne hP_le (Ne.symm hne)) h).1
        omega
      have hlc_ne : P.leadingCoeff ≠ c₀ := fun hlc_eq ↦ by
        have hlt := natDegree_polyShiftDiffRel_lt hP_eq (hP_eq ▸ hd₀) hlc_eq h
        omega
      rw [(natDegree_polyShiftDiffRel_of_leadingCoeff_ne hP_eq hlc_ne h).2, Finset.mem_image]
      exact ⟨P.leadingCoeff, Finset.mem_erase.mpr
        ⟨hlc_ne, Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨hPF, hP_eq⟩, rfl⟩⟩, rfl⟩
    have hcard_le : L'.card ≤ (L.erase c₀).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem hc₀] at hcard_le
    have hpos : 0 < L.card := Finset.card_pos.mpr ⟨c₀, hc₀⟩
    omega
  · intro j hj
    have hj1 : 1 ≤ j := by omega
    rw [petSignature_apply_of_one_le F' hj1, petSignature_apply_of_one_le F hj1]
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨R, ⟨hRF', hRdeg⟩, rfl⟩
      obtain ⟨_, P, hPF, rfl⟩ := (mem_petStepFamily_iff_of_mem hQ).mp hRF'
      have hP_le : d₀ ≤ P.natDegree := hQmin P hPF
      have hlt : d₀ < P.natDegree := by
        by_contra hnot
        have hP_eq : P.natDegree = d₀ := by omega
        have hle : (polyShiftDiffRel h P Q).natDegree ≤ d₀ := by
          rw [polyShiftDiffRel, ← Polynomial.taylor_apply]
          exact (Polynomial.natDegree_sub_le _ _).trans
            (by rw [Polynomial.natDegree_taylor, hP_eq, max_self])
        omega
      obtain ⟨hdeg_eq, hlc_eq⟩ := natDegree_polyShiftDiffRel_of_lt hlt h
      exact ⟨P, ⟨hPF, hdeg_eq ▸ hRdeg⟩, hlc_eq.symm⟩
    · rintro ⟨P, ⟨hPF, hPdeg⟩, rfl⟩
      obtain ⟨hdeg_eq, hlc_eq⟩ := natDegree_polyShiftDiffRel_of_lt (by omega : d₀ < P.natDegree) h
      exact ⟨polyShiftDiffRel h P Q, ⟨(mem_petStepFamily_iff_of_mem hQ).mpr
        ⟨by omega, ⟨P, hPF, rfl⟩⟩, by omega⟩, hlc_eq⟩

end PetOrdering

section VanDerCorput

private theorem sum_sub_sum_shift_eq {G : Type*} [AddCommGroup G] (f : ℤ → G)
    (Φ : Finset ℤ) (k : ℤ) :
    ∑ n ∈ Φ, f n - ∑ n ∈ Φ, f (n + k) =
      ∑ x ∈ Φ \ Φ.image (· + k), f x - ∑ x ∈ Φ.image (· + k) \ Φ, f x := by
  have himg : ∑ n ∈ Φ, f (n + k) = ∑ x ∈ Φ.image (· + k), f x :=
    (Finset.sum_image (fun a _ b _ hab ↦ add_left_injective k hab)).symm
  rw [himg]
  have h1 : ∑ x ∈ Φ \ Φ.image (· + k), f x + ∑ x ∈ Φ ∩ Φ.image (· + k), f x = ∑ x ∈ Φ, f x := by
    rw [← Finset.sdiff_inter_self_left Φ (Φ.image (· + k))]
    exact Finset.sum_sdiff (f := f) Finset.inter_subset_left
  have h2 : ∑ x ∈ Φ.image (· + k) \ Φ, f x + ∑ x ∈ Φ ∩ Φ.image (· + k), f x =
      ∑ x ∈ Φ.image (· + k), f x := by
    rw [Finset.inter_comm Φ (Φ.image (· + k)),
      ← Finset.sdiff_inter_self_left (Φ.image (· + k)) Φ]
    exact Finset.sum_sdiff (f := f) Finset.inter_subset_left
  rw [eq_sub_of_add_eq h1, eq_sub_of_add_eq h2]
  abel

private theorem card_sdiff_image_add_eq (Φ : Finset ℤ) (k : ℤ) :
    (Φ \ Φ.image (· + k)).card = (Φ \ Φ.image (· - k)).card ∧
      (Φ.image (· + k) \ Φ).card = (Φ \ Φ.image (· - k)).card := by
  have hcard1 : (Φ \ Φ.image (· + k)).card + (Φ ∩ Φ.image (· + k)).card = Φ.card :=
    Finset.card_sdiff_add_card_inter Φ (Φ.image (· + k))
  have hcard2 : (Φ.image (· + k) \ Φ).card + (Φ.image (· + k) ∩ Φ).card =
      (Φ.image (· + k)).card :=
    Finset.card_sdiff_add_card_inter (Φ.image (· + k)) Φ
  have himg_card : (Φ.image (· + k)).card = Φ.card :=
    Finset.card_image_of_injective Φ (add_left_injective k)
  rw [Finset.inter_comm] at hcard2
  have heq12 : (Φ.image (· + k) \ Φ).card = (Φ \ Φ.image (· + k)).card := by omega
  have heq_set : Φ \ Φ.image (· - k) = (Φ.image (· + k) \ Φ).image (· - k) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hxΦ, hxnot⟩
      refine ⟨x + k, ⟨⟨x, hxΦ, rfl⟩, fun hxk ↦ hxnot ⟨x + k, hxk, by ring⟩⟩, by ring⟩
    · rintro ⟨_, ⟨⟨z, hz, rfl⟩, hy⟩, rfl⟩
      refine ⟨by rw [add_sub_cancel_right]; exact hz, ?_⟩
      rintro ⟨w, hw, hw_eq⟩
      exact hy ((by omega : z + k = w) ▸ hw)
  have hcard3 : (Φ \ Φ.image (· - k)).card = (Φ.image (· + k) \ Φ).card := by
    rw [heq_set]
    exact Finset.card_image_of_injective _ (fun a b (hab : a - k = b - k) ↦ by omega)
  exact ⟨by omega, hcard3.symm⟩

private theorem norm_sum_sub_sum_shift_le {E : Type*} [NormedAddCommGroup E] (f : ℤ → E)
    (Φ : Finset ℤ) (k : ℤ) {C : ℝ} (hf : ∀ n : ℤ, ‖f n‖ ≤ C) :
    ‖∑ n ∈ Φ, f n - ∑ n ∈ Φ, f (n + k)‖ ≤
      2 * ((Φ \ Φ.image (· - k)).card : ℝ) * C := by
  rw [sum_sub_sum_shift_eq]
  obtain ⟨hcardA, hcardB⟩ := card_sdiff_image_add_eq Φ k
  have hA : ‖∑ x ∈ Φ \ Φ.image (· + k), f x‖ ≤ ((Φ \ Φ.image (· - k)).card : ℝ) * C := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun x _ ↦ hf x).trans ?_)
    rw [nsmul_eq_mul, hcardA]
  have hB : ‖∑ x ∈ Φ.image (· + k) \ Φ, f x‖ ≤ ((Φ \ Φ.image (· - k)).card : ℝ) * C := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun x _ ↦ hf x).trans ?_)
    rw [nsmul_eq_mul, hcardB]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Exact algebraic Finset van der Corput identity on `ℤ` in a complex inner product space:
decomposes `‖∑ n ∈ Φ, u n‖^2` into the shifted `K`-average square plus the explicit boundary
shift discrepancy. -/
theorem vanDerCorput_finset_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : ℤ → H) (Φ K : Finset ℤ) (hK : K.Nonempty) :
    let S := ∑ n ∈ Φ, u n
    let A := (K.card : ℂ)⁻¹ • ∑ k ∈ K, ∑ n ∈ Φ, u (n + k)
    let B := (K.card : ℂ)⁻¹ • ∑ k ∈ K,
      (∑ x ∈ Φ \ Φ.image (· + k), u x - ∑ x ∈ Φ.image (· + k) \ Φ, u x)
    ‖S‖ ^ 2 = ‖A‖ ^ 2 + 2 * (inner ℂ A B).re + ‖B‖ ^ 2 := by
  intro S A B
  have hKne : (K.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.card_pos.ne'
  have hSAB : S = A + B := by
    dsimp only [A, B]
    rw [← smul_add]
    symm
    rw [inv_smul_eq_iff₀ hKne, ← Finset.sum_add_distrib]
    have hterm : ∀ k : ℤ,
        ∑ n ∈ Φ, u (n + k) + (∑ x ∈ Φ \ Φ.image (· + k), u x - ∑ x ∈ Φ.image (· + k) \ Φ, u x) =
          S := fun k ↦ by
      rw [← sum_sub_sum_shift_eq u Φ k]
      abel
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rw [hSAB, norm_add_sq (𝕜 := ℂ) A B]
  rfl

private theorem sum_norm_sq_sum_Icc_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : ℤ → H) (Φ : Finset ℤ) (M : ℕ) :
    ∑ n ∈ Φ, ‖∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)‖ ^ 2 =
      ∑ m₁ ∈ Finset.Icc 1 (M : ℤ), ∑ m₂ ∈ Finset.Icc 1 (M : ℤ),
        ∑ n ∈ Φ, (inner ℂ (u (n + m₁)) (u (n + m₂))).re := by
  have hn : ∀ n ∈ Φ,
      ‖∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)‖ ^ 2 =
        ∑ m₁ ∈ Finset.Icc 1 (M : ℤ), ∑ m₂ ∈ Finset.Icc 1 (M : ℤ),
          (inner ℂ (u (n + m₁)) (u (n + m₂))).re := by
    intro n _
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
    simp_rw [inner_sum]
    rw [map_sum (RCLike.re : ℂ →+ ℝ)]
    exact Finset.sum_congr rfl fun _ _ ↦ map_sum (RCLike.re : ℂ →+ ℝ) _ _
  rw [Finset.sum_congr rfl hn, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem sum_product_trichotomy (K : Finset ℤ) (f : ℤ → ℤ → ℝ) :
    ∑ k₁ ∈ K, ∑ k₂ ∈ K, f k₁ k₂ =
      (∑ k ∈ K, f k k) +
        (∑ p ∈ (K ×ˢ K).filter (fun p ↦ p.1 < p.2), f p.1 p.2) +
        (∑ p ∈ (K ×ˢ K).filter (fun p ↦ p.2 < p.1), f p.1 p.2) := by
  have hpt : ∀ k₁ k₂ : ℤ,
      f k₁ k₂ = (if k₁ = k₂ then f k₁ k₂ else 0) +
        (if k₁ < k₂ then f k₁ k₂ else 0) + (if k₂ < k₁ then f k₁ k₂ else 0) := by
    intro k₁ k₂
    rcases lt_trichotomy k₁ k₂ with h | rfl | h
    · simp [h, ne_of_lt h, lt_asymm h]
    · simp
    · simp [h, ne_of_gt h, lt_asymm h]
  have hsplit : ∑ k₁ ∈ K, ∑ k₂ ∈ K, f k₁ k₂ =
      (∑ k₁ ∈ K, ∑ k₂ ∈ K, if k₁ = k₂ then f k₁ k₂ else 0) +
      (∑ k₁ ∈ K, ∑ k₂ ∈ K, if k₁ < k₂ then f k₁ k₂ else 0) +
      (∑ k₁ ∈ K, ∑ k₂ ∈ K, if k₂ < k₁ then f k₁ k₂ else 0) := by
    have ha : ∀ k₁ ∈ K, ∑ k₂ ∈ K, f k₁ k₂ =
        (∑ k₂ ∈ K, if k₁ = k₂ then f k₁ k₂ else 0) +
        (∑ k₂ ∈ K, if k₁ < k₂ then f k₁ k₂ else 0) +
        (∑ k₂ ∈ K, if k₂ < k₁ then f k₁ k₂ else 0) := fun k₁ _ ↦ by
      calc ∑ k₂ ∈ K, f k₁ k₂ = ∑ k₂ ∈ K, ((if k₁ = k₂ then f k₁ k₂ else 0) +
            (if k₁ < k₂ then f k₁ k₂ else 0) + (if k₂ < k₁ then f k₁ k₂ else 0)) :=
          Finset.sum_congr rfl fun k₂ _ ↦ hpt k₁ k₂
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsplit]
  have h1 : (∑ x ∈ K, ∑ y ∈ K, if x = y then f x y else 0) = ∑ k ∈ K, f k k :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.sum_ite_eq K x (fun y ↦ f x y)]
      simp [hx]
  have h2 : (∑ x ∈ K, ∑ y ∈ K, if x < y then f x y else 0) =
      ∑ p ∈ (K ×ˢ K).filter (fun p ↦ p.1 < p.2), f p.1 p.2 := by
    rw [← Finset.sum_product', Finset.sum_filter]
  have h3 : (∑ x ∈ K, ∑ y ∈ K, if y < x then f x y else 0) =
      ∑ p ∈ (K ×ˢ K).filter (fun p ↦ p.2 < p.1), f p.1 p.2 := by
    rw [← Finset.sum_product', Finset.sum_filter]
  rw [h1, h2, h3]

private theorem sum_Icc_offDiag_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : ℤ → H) (Φ : Finset ℤ) (M : ℕ) {C : ℝ}
    (hu : ∀ n : ℤ, ‖u n‖ ≤ C) :
    ∑ p ∈ (Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ)).filter (fun p ↦ p.1 < p.2),
        ∑ n ∈ Φ, (inner ℂ (u (n + p.1)) (u (n + p.2))).re ≤
      (M : ℝ) * ∑ d ∈ Finset.Icc 1 (M : ℤ), ‖∑ n ∈ Φ, inner ℂ (u n) (u (n + d))‖ +
        2 * (M : ℝ) * C ^ 2 *
          ∑ m ∈ Finset.Icc 1 (M : ℤ), ((Φ \ Φ.image (· - m)).card : ℝ) := by
  have hKcard : (Finset.Icc 1 (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
  have hpt : ∀ p ∈ (Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ)).filter (fun p ↦ p.1 < p.2),
      ∑ n ∈ Φ, (inner ℂ (u (n + p.1)) (u (n + p.2))).re ≤
        ‖∑ n ∈ Φ, inner ℂ (u n) (u (n + (p.2 - p.1)))‖ +
          2 * ((Φ \ Φ.image (· - p.1)).card : ℝ) * C ^ 2 := by
    intro p _
    have hre : ∑ n ∈ Φ, (inner ℂ (u (n + p.1)) (u (n + p.2))).re ≤
        ‖∑ n ∈ Φ, inner ℂ (u (n + p.1)) (u (n + p.2))‖ := by
      rw [← Complex.re_sum]
      exact Complex.re_le_norm _
    have hshift_eq : ∑ n ∈ Φ, inner ℂ (u (n + p.1)) (u (n + p.2)) =
        ∑ n ∈ Φ, inner ℂ (u (n + p.1)) (u ((n + p.1) + (p.2 - p.1))) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [show n + p.2 = (n + p.1) + (p.2 - p.1) by omega]
    rw [hshift_eq] at hre
    have hw : ∀ n : ℤ, ‖inner ℂ (u n) (u (n + (p.2 - p.1)))‖ ≤ C ^ 2 := fun n ↦ by
      have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hu 0)
      calc
        ‖inner ℂ (u n) (u (n + (p.2 - p.1)))‖ ≤ ‖u n‖ * ‖u (n + (p.2 - p.1))‖ :=
          norm_inner_le_norm _ _
        _ ≤ C * C := mul_le_mul (hu n) (hu _) (norm_nonneg _) hC0
        _ = C ^ 2 := (sq C).symm
    have hdiff := norm_sum_sub_sum_shift_le (fun n ↦ inner ℂ (u n) (u (n + (p.2 - p.1))))
      Φ p.1 hw
    set X : ℂ := ∑ n ∈ Φ, inner ℂ (u (n + p.1)) (u ((n + p.1) + (p.2 - p.1)))
    set Y : ℂ := ∑ n ∈ Φ, inner ℂ (u n) (u (n + (p.2 - p.1)))
    have hsub_le : ‖X‖ ≤ ‖Y‖ + ‖Y - X‖ := by
      have hXY : X = Y - (Y - X) := by ring
      calc ‖X‖ = ‖Y - (Y - X)‖ := congrArg norm hXY
        _ ≤ ‖Y‖ + ‖Y - X‖ := norm_sub_le Y (Y - X)
    linarith
  let emb : ℤ × ℤ ↪ ℤ × ℤ :=
    ⟨fun p ↦ (p.2 - p.1, p.1), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      simp only [Prod.mk.injEq] at h; ext <;> omega⟩
  have hsub : ((Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ)).filter
      (fun p ↦ p.1 < p.2)).map emb ⊆ Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hemb1 : (emb p).1 = p.2 - p.1 := rfl
    have hemb2 : (emb p).2 = p.1 := rfl
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, hemb1, hemb2]
    exact ⟨⟨by omega, by omega⟩, ⟨hp.1.1.1, hp.1.1.2⟩⟩
  have hstep2 :
      ∑ p ∈ (Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ)).filter (fun p ↦ p.1 < p.2),
        (‖∑ n ∈ Φ, inner ℂ (u n) (u (n + (p.2 - p.1)))‖ +
          2 * ((Φ \ Φ.image (· - p.1)).card : ℝ) * C ^ 2) ≤
      ∑ q ∈ Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ),
        (‖∑ n ∈ Φ, inner ℂ (u n) (u (n + q.1))‖ +
          2 * ((Φ \ Φ.image (· - q.2)).card : ℝ) * C ^ 2) := by
    have hmap :
        ∑ p ∈ (Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ)).filter (fun p ↦ p.1 < p.2),
          (‖∑ n ∈ Φ, inner ℂ (u n) (u (n + (p.2 - p.1)))‖ +
            2 * ((Φ \ Φ.image (· - p.1)).card : ℝ) * C ^ 2) =
        ∑ q ∈ ((Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ)).filter
            (fun p ↦ p.1 < p.2)).map emb,
          (‖∑ n ∈ Φ, inner ℂ (u n) (u (n + q.1))‖ +
            2 * ((Φ \ Φ.image (· - q.2)).card : ℝ) * C ^ 2) := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ by positivity)
  have hstep3 :
      ∑ q ∈ Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ),
        (‖∑ n ∈ Φ, inner ℂ (u n) (u (n + q.1))‖ +
          2 * ((Φ \ Φ.image (· - q.2)).card : ℝ) * C ^ 2) =
        (M : ℝ) * ∑ d ∈ Finset.Icc 1 (M : ℤ), ‖∑ n ∈ Φ, inner ℂ (u n) (u (n + d))‖ +
          2 * (M : ℝ) * C ^ 2 *
            ∑ m ∈ Finset.Icc 1 (M : ℤ), ((Φ \ Φ.image (· - m)).card : ℝ) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hKcard,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  exact (Finset.sum_le_sum hpt).trans (hstep2.trans hstep3.le)

private theorem sum_norm_sq_sum_Icc_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : ℤ → H) (Φ : Finset ℤ) (M : ℕ) {C : ℝ}
    (hu : ∀ n : ℤ, ‖u n‖ ≤ C) :
    ∑ n ∈ Φ, ‖∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)‖ ^ 2 ≤
      (M : ℝ) * (Φ.card : ℝ) * C ^ 2 +
        2 * ((M : ℝ) * ∑ d ∈ Finset.Icc 1 (M : ℤ), ‖∑ n ∈ Φ, inner ℂ (u n) (u (n + d))‖ +
          2 * (M : ℝ) * C ^ 2 *
            ∑ m ∈ Finset.Icc 1 (M : ℤ), ((Φ \ Φ.image (· - m)).card : ℝ)) := by
  have hKcard : (Finset.Icc 1 (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
  have hdiag :
      ∑ m ∈ Finset.Icc 1 (M : ℤ), ∑ n ∈ Φ, (inner ℂ (u (n + m)) (u (n + m))).re ≤
        (M : ℝ) * (Φ.card : ℝ) * C ^ 2 := by
    calc
      ∑ m ∈ Finset.Icc 1 (M : ℤ), ∑ n ∈ Φ, (inner ℂ (u (n + m)) (u (n + m))).re =
          ∑ m ∈ Finset.Icc 1 (M : ℤ), ∑ n ∈ Φ, ‖u (n + m)‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
          (norm_sq_eq_re_inner (𝕜 := ℂ) (u (n + m))).symm
      _ ≤ ∑ _m ∈ Finset.Icc 1 (M : ℤ), ∑ _n ∈ Φ, C ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hu (n + m)) 2
      _ = (M : ℝ) * (Φ.card : ℝ) * C ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hKcard]; ring
  have hoff1 := sum_Icc_offDiag_bound u Φ M hu
  have hoff2 :
      ∑ p ∈ (Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ)).filter (fun p ↦ p.2 < p.1),
        ∑ n ∈ Φ, (inner ℂ (u (n + p.1)) (u (n + p.2))).re =
      ∑ p ∈ (Finset.Icc 1 (M : ℤ) ×ˢ Finset.Icc 1 (M : ℤ)).filter (fun p ↦ p.1 < p.2),
        ∑ n ∈ Φ, (inner ℂ (u (n + p.1)) (u (n + p.2))).re := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1),
        by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩,
        rfl⟩
    · intro p _
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← inner_conj_symm (u (n + p.1)) (u (n + p.2)), Complex.conj_re]
  rw [sum_norm_sq_sum_Icc_eq, sum_product_trichotomy (Finset.Icc 1 (M : ℤ)), hoff2]
  linarith

private theorem vanDerCorput_shiftAvg_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : ℤ → H) (Φ : Finset ℤ) (hΦ : Φ.Nonempty)
    (M : ℕ) (hM : 1 ≤ M) {C : ℝ} (hu : ∀ n : ℤ, ‖u n‖ ≤ C) :
    ‖((M : ℂ))⁻¹ • ∑ n ∈ Φ, ∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)‖ ^ 2 ≤
      (Φ.card : ℝ) ^ 2 * (C ^ 2 / (M : ℝ) +
        2 * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ),
          ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, inner ℂ (u n) (u (n + m))‖) +
        4 * C ^ 2 * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ),
          (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ)))) := by
  have hKpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hKne : (M : ℝ) ≠ 0 := ne_of_gt hKpos
  have hΦpos : (0 : ℝ) < Φ.card := Nat.cast_pos.mpr hΦ.card_pos
  have hΦne : (Φ.card : ℝ) ≠ 0 := ne_of_gt hΦpos
  rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  have hcs : ‖∑ n ∈ Φ, ∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)‖ ^ 2 ≤
      (Φ.card : ℝ) * ∑ n ∈ Φ, ‖∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  have hKK := sum_norm_sq_sum_Icc_le u Φ M hu
  have hnorm_smul : ∀ d : ℤ,
      ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, inner ℂ (u n) (u (n + d))‖ =
        (Φ.card : ℝ)⁻¹ * ‖∑ n ∈ Φ, inner ℂ (u n) (u (n + d))‖ := fun d ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hsum1 :
      ∑ m ∈ Finset.Icc 1 (M : ℤ),
        ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, inner ℂ (u n) (u (n + m))‖ =
      (Φ.card : ℝ)⁻¹ *
        ∑ m ∈ Finset.Icc 1 (M : ℤ), ‖∑ n ∈ Φ, inner ℂ (u n) (u (n + m))‖ := by
    rw [Finset.sum_congr rfl fun m _ ↦ hnorm_smul m, ← Finset.mul_sum]
  have hsum2 :
      ∑ m ∈ Finset.Icc 1 (M : ℤ), (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ)) =
      (Φ.card : ℝ)⁻¹ *
        ∑ m ∈ Finset.Icc 1 (M : ℤ), ((Φ \ Φ.image (· - m)).card : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_comm]
  have hfinal :
      ((M : ℝ) ^ 2)⁻¹ * ((Φ.card : ℝ) * ((M : ℝ) * (Φ.card : ℝ) * C ^ 2 +
        2 * ((M : ℝ) * ∑ d ∈ Finset.Icc 1 (M : ℤ), ‖∑ n ∈ Φ, inner ℂ (u n) (u (n + d))‖ +
          2 * (M : ℝ) * C ^ 2 *
            ∑ m ∈ Finset.Icc 1 (M : ℤ), ((Φ \ Φ.image (· - m)).card : ℝ)))) =
      (Φ.card : ℝ) ^ 2 * (C ^ 2 / (M : ℝ) +
        2 * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ),
          ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, inner ℂ (u n) (u (n + m))‖) +
        4 * C ^ 2 * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ),
          (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ)))) := by
    rw [hsum1, hsum2]
    field_simp
    ring
  calc
    ((M : ℝ) ^ 2)⁻¹ * ‖∑ n ∈ Φ, ∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)‖ ^ 2 ≤
        ((M : ℝ) ^ 2)⁻¹ * ((Φ.card : ℝ) *
          ∑ n ∈ Φ, ‖∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ ((M : ℝ) ^ 2)⁻¹ * ((Φ.card : ℝ) * ((M : ℝ) * (Φ.card : ℝ) * C ^ 2 +
        2 * ((M : ℝ) * ∑ d ∈ Finset.Icc 1 (M : ℤ), ‖∑ n ∈ Φ, inner ℂ (u n) (u (n + d))‖ +
          2 * (M : ℝ) * C ^ 2 *
            ∑ m ∈ Finset.Icc 1 (M : ℤ), ((Φ \ Φ.image (· - m)).card : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKK hΦpos.le) (by positivity)
    _ = _ := hfinal

/-- Explicit finite-set van der Corput inequality in a complex inner product space over
`Finset.Icc 1 (M : ℤ)` with `m`-dependent Følner boundary discrepancy. -/
theorem vanDerCorput_Icc_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : ℤ → H) (Φ : Finset ℤ) (hΦ : Φ.Nonempty)
    (M : ℕ) (hM : 1 ≤ M) {C : ℝ} (hu : ∀ n : ℤ, ‖u n‖ ≤ C) :
    ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, u n‖ ^ 2 ≤
      C ^ 2 / (M : ℝ) +
        2 * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ),
          ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, inner ℂ (u n) (u (n + m))‖) +
        12 * C ^ 2 * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ),
          (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ))) := by
  have hKcard : (Finset.Icc 1 (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
  have hKpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hKne : (M : ℝ) ≠ 0 := ne_of_gt hKpos
  have hΦpos : (0 : ℝ) < Φ.card := Nat.cast_pos.mpr hΦ.card_pos
  have hΦne : (Φ.card : ℝ) ≠ 0 := ne_of_gt hΦpos
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hu 0)
  set A : H := (M : ℂ)⁻¹ • ∑ n ∈ Φ, ∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)
  set B : H := (M : ℂ)⁻¹ • ∑ m ∈ Finset.Icc 1 (M : ℤ), (∑ n ∈ Φ, u n - ∑ n ∈ Φ, u (n + m))
  have hSAB : ∑ n ∈ Φ, u n = A + B := by
    have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← smul_add]
    symm
    rw [inv_smul_eq_iff₀ hMneC, Finset.sum_sub_distrib, Finset.sum_const, hKcard,
      Nat.cast_smul_eq_nsmul, Finset.sum_comm]
    abel
  have hA_norm : ‖A‖ ≤ (Φ.card : ℝ) * C := by
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hKpos]
    have h1 : ‖∑ n ∈ Φ, ∑ m ∈ Finset.Icc 1 (M : ℤ), u (n + m)‖ ≤
        ∑ n ∈ Φ, ∑ m ∈ Finset.Icc 1 (M : ℤ), ‖u (n + m)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    have h2 : ∑ n ∈ Φ, ∑ m ∈ Finset.Icc 1 (M : ℤ), ‖u (n + m)‖ ≤ (M : ℝ) * ((Φ.card : ℝ) * C) := by
      refine (Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ hu (n + m)).trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, hKcard]
      ring
    exact h1.trans h2
  let δ : ℝ := (M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ),
    (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ))
  have hδ0 : 0 ≤ δ := mul_nonneg (inv_nonneg.mpr hKpos.le)
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hΦpos.le)
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [inv_mul_le_iff₀ hKpos]
    calc
      ∑ m ∈ Finset.Icc 1 (M : ℤ), (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ)) ≤
          ∑ _m ∈ Finset.Icc 1 (M : ℤ), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ (div_le_one hΦpos).mpr
          (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
      _ = (M : ℝ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul, hKcard]
  have hB_norm : ‖B‖ ≤ 2 * δ * (Φ.card : ℝ) * C := by
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hKpos]
    have h1 : ‖∑ m ∈ Finset.Icc 1 (M : ℤ), (∑ n ∈ Φ, u n - ∑ n ∈ Φ, u (n + m))‖ ≤
        ∑ m ∈ Finset.Icc 1 (M : ℤ), (2 * ((Φ \ Φ.image (· - m)).card : ℝ) * C) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ norm_sum_sub_sum_shift_le u Φ m hu)
    have h2 : ∑ m ∈ Finset.Icc 1 (M : ℤ), (2 * ((Φ \ Φ.image (· - m)).card : ℝ) * C) =
        (M : ℝ) * (2 * δ * (Φ.card : ℝ) * C) := by
      have hfactor :
          ∑ m ∈ Finset.Icc 1 (M : ℤ), (2 * ((Φ \ Φ.image (· - m)).card : ℝ) * C) =
          (2 * C * (Φ.card : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (M : ℤ), (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        calc 2 * ((Φ \ Φ.image (· - m)).card : ℝ) * C
            = (2 * C) * ((Φ \ Φ.image (· - m)).card : ℝ) := by ring
          _ = (2 * C) * ((Φ.card : ℝ) *
                (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ))) := by
              rw [mul_div_cancel₀ _ hΦne]
          _ = (2 * C * (Φ.card : ℝ)) *
                (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ)) := by ring
      rw [hfactor]
      have hδM : ∑ m ∈ Finset.Icc 1 (M : ℤ),
          (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ)) = (M : ℝ) * δ := by
        dsimp only [δ]
        rw [← mul_assoc, mul_inv_cancel₀ hKne, one_mul]
      rw [hδM]
      ring
    exact h1.trans h2.le
  have hA_sq := vanDerCorput_shiftAvg_sq_le u Φ hΦ M hM hu
  have hS_sq : ‖∑ n ∈ Φ, u n‖ ^ 2 ≤ ‖A‖ ^ 2 + 2 * ‖A‖ * ‖B‖ + ‖B‖ ^ 2 := by
    rw [hSAB]
    have hsq := pow_le_pow_left₀ (norm_nonneg (A + B)) (norm_add_le A B) 2
    linarith
  have hAB_bound : 2 * ‖A‖ * ‖B‖ + ‖B‖ ^ 2 ≤ (Φ.card : ℝ) ^ 2 * (8 * C ^ 2 * δ) := by
    have h1 : 2 * ‖A‖ * ‖B‖ ≤ 2 * ((Φ.card : ℝ) * C) * (2 * δ * (Φ.card : ℝ) * C) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hA_norm zero_le_two) hB_norm
        (norm_nonneg B) (mul_nonneg zero_le_two (mul_nonneg hΦpos.le hC0))
    have h2 : ‖B‖ ^ 2 ≤ (2 * δ * (Φ.card : ℝ) * C) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg B) hB_norm 2
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    have hmul_sq : 4 * C ^ 2 * δ ^ 2 ≤ 4 * C ^ 2 * δ :=
      mul_le_mul_of_nonneg_left hδsq (mul_nonneg (by norm_num) (sq_nonneg C))
    calc
      2 * ‖A‖ * ‖B‖ + ‖B‖ ^ 2 ≤
          2 * ((Φ.card : ℝ) * C) * (2 * δ * (Φ.card : ℝ) * C) +
            (2 * δ * (Φ.card : ℝ) * C) ^ 2 := add_le_add h1 h2
      _ = (Φ.card : ℝ) ^ 2 * (4 * C ^ 2 * δ + 4 * C ^ 2 * δ ^ 2) := by ring
      _ ≤ (Φ.card : ℝ) ^ 2 * (4 * C ^ 2 * δ + 4 * C ^ 2 * δ) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hmul_sq) (sq_nonneg _)
      _ = (Φ.card : ℝ) ^ 2 * (8 * C ^ 2 * δ) := by ring
  rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (sq_pos_of_pos hΦpos)]
  change ‖∑ n ∈ Φ, u n‖ ^ 2 ≤ (Φ.card : ℝ) ^ 2 * (C ^ 2 / (M : ℝ) +
    2 * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ),
      ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, inner ℂ (u n) (u (n + m))‖) + 12 * C ^ 2 * δ)
  linarith

private theorem card_sdiff_image_sub_le_mul (Φ : Finset ℤ) :
    ∀ m : ℕ, (Φ \ Φ.image (· - (m : ℤ))).card ≤ m * (Φ \ Φ.image (· - 1)).card
  | 0 => by simp
  | m + 1 => by
    have hsub : Φ \ Φ.image (· - ((m + 1 : ℕ) : ℤ)) ⊆
        (Φ \ Φ.image (· - (m : ℤ))) ∪ (Φ \ Φ.image (· - 1)).image (· - (m : ℤ)) := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_image] at hx
      rcases hx with ⟨hxΦ, hxnot⟩
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
      by_cases hxm : ∃ y ∈ Φ, y - (m : ℤ) = x
      · obtain ⟨y, hyΦ, rfl⟩ := hxm
        refine Or.inr ⟨y, ⟨Finset.mem_sdiff.mpr ⟨hyΦ, ?_⟩, rfl⟩⟩
        rw [Finset.mem_image]
        rintro ⟨z, hzΦ, hz_eq⟩
        apply hxnot
        exact ⟨z, hzΦ, by push_cast; omega⟩
      · refine Or.inl ⟨hxΦ, ?_⟩
        intro hximg
        exact hxm hximg
    have hcard : (Φ \ Φ.image (· - ((m + 1 : ℕ) : ℤ))).card ≤
        (Φ \ Φ.image (· - (m : ℤ))).card + (Φ \ Φ.image (· - 1)).card := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_image_of_injective _ (fun a b (hab : a - (m : ℤ) = b - (m : ℤ)) ↦ by omega)]
    have ih := card_sdiff_image_sub_le_mul Φ m
    rw [Nat.add_mul, one_mul]
    omega

private theorem card_sdiff_image_sub_one_eq (Φ : Finset ℤ) :
    ((Φ \ Φ.image (· - 1)).card : ℝ) = (Φ.card : ℝ) - ((Φ.image (· + 1) ∩ Φ).card : ℝ) := by
  have h1 := (card_sdiff_image_add_eq Φ 1).2
  have h2 : (Φ.image (· + 1) \ Φ).card + (Φ.image (· + 1) ∩ Φ).card = Φ.card := by
    rw [Finset.card_sdiff_add_card_inter, Finset.card_image_of_injective Φ (add_left_injective 1)]
  have hle : (Φ.image (· + 1) ∩ Φ).card ≤ Φ.card := by omega
  have hnat : (Φ \ Φ.image (· - 1)).card = Φ.card - (Φ.image (· + 1) ∩ Φ).card := by omega
  rw [hnat, Nat.cast_sub hle]

/-- Explicit finite-set van der Corput inequality in a complex inner product space over
`Finset.Icc 1 (M : ℤ)` with unit-shift Følner boundary discrepancy. -/
theorem vanDerCorput_Icc_unitShift_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : ℤ → H) (Φ : Finset ℤ) (hΦ : Φ.Nonempty)
    (M : ℕ) (hM : 1 ≤ M) {C : ℝ} (hu : ∀ n : ℤ, ‖u n‖ ≤ C) :
    ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, u n‖ ^ 2 ≤
      C ^ 2 / (M : ℝ) +
        2 * ((M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ),
          ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, inner ℂ (u n) (u (n + m))‖) +
        12 * (M : ℝ) * C ^ 2 *
          (((Φ.card : ℝ) - ((Φ.image (· + 1) ∩ Φ).card : ℝ)) / (Φ.card : ℝ)) := by
  have hbase := vanDerCorput_Icc_bound u Φ hΦ M hM hu
  have hΦpos : (0 : ℝ) < Φ.card := Nat.cast_pos.mpr hΦ.card_pos
  have hKpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hu 0)
  have hKcard : (Finset.Icc 1 (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
  have hbound :
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M : ℤ), (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ)) ≤
        (M : ℝ) * (((Φ.card : ℝ) - ((Φ.image (· + 1) ∩ Φ).card : ℝ)) / (Φ.card : ℝ)) := by
    rw [← card_sdiff_image_sub_one_eq Φ, inv_mul_le_iff₀ hKpos]
    calc
      ∑ m ∈ Finset.Icc 1 (M : ℤ), (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ)) ≤
          ∑ _m ∈ Finset.Icc 1 (M : ℤ),
            ((M : ℝ) * (((Φ \ Φ.image (· - 1)).card : ℝ) / (Φ.card : ℝ))) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
        have hcard_le : ((Φ \ Φ.image (· - (k : ℤ))).card : ℝ) ≤
            (M : ℝ) * ((Φ \ Φ.image (· - 1)).card : ℝ) := by
          have h1 := Nat.cast_le (α := ℝ).mpr (card_sdiff_image_sub_le_mul Φ k)
          rw [Nat.cast_mul] at h1
          have h2 : (k : ℝ) ≤ M := Nat.cast_le.mpr (by omega)
          nlinarith [Nat.cast_nonneg (α := ℝ) (Φ \ Φ.image (· - 1)).card]
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hcard_le hΦpos.le
      _ = (M : ℝ) * ((M : ℝ) * (((Φ \ Φ.image (· - 1)).card : ℝ) / (Φ.card : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hKcard]
  have h12 := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 12 * C ^ 2)
  linarith

private theorem nat_folner_unitShift_ratio_eq (Ψ : Finset ℕ) (hΨ : Ψ.Nonempty) :
    let Φ : Finset ℤ := Ψ.image Int.ofNat
    (((Φ.card : ℝ) - ((Φ.image (· + 1) ∩ Φ).card : ℝ)) / (Φ.card : ℝ)) =
      1 - (((Ψ.image (· + 1) ∩ Ψ).card : ℝ) / (Ψ.card : ℝ)) := by
  intro Φ
  have hΦcard : Φ.card = Ψ.card :=
    Finset.card_image_of_injective Ψ (fun _ _ h ↦ Int.ofNat.inj h)
  have hinter : Φ.image (· + 1) ∩ Φ = (Ψ.image (· + 1) ∩ Ψ).image Int.ofNat := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, Int.ofNat_eq_natCast, Φ]
    constructor
    · rintro ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, b, hb, hEq⟩
      exact ⟨b, ⟨⟨a, ha, by omega⟩, hb⟩, hEq⟩
    · rintro ⟨b, ⟨⟨a, ha, rfl⟩, hb⟩, rfl⟩
      exact ⟨⟨(a : ℤ), ⟨a, ha, rfl⟩, by omega⟩, a + 1, hb, rfl⟩
  have hinter_card : (Φ.image (· + 1) ∩ Φ).card = (Ψ.image (· + 1) ∩ Ψ).card := by
    rw [hinter]
    exact Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h)
  rw [hΦcard, hinter_card, sub_div, div_self (Nat.cast_ne_zero.mpr hΨ.card_pos.ne')]

private theorem tendsto_finset_sum_zero_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    simpa using (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Asymptotic Følner van der Corput theorem on `ℕ`: if `Φ : ℕ → Finset ℕ` is a nonempty
sequence with unit-shift Følner invariance ratio tending to `1`, `u : ℕ → H` is uniformly
bounded, and every `m ≥ 1` correlation average tends to `0`, then
`‖(Φ N).card⁻¹ • ∑ n ∈ Φ N, u n‖ → 0`. -/
theorem tendsto_folner_average_zero_of_vanDerCorput {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Φ : ℕ → Finset ℕ} (hΦne : ∀ N : ℕ, (Φ N).Nonempty)
    (hΦshift : Filter.Tendsto
      (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1))
    (u : ℕ → H) {C : ℝ} (hu : ∀ n : ℕ, ‖u n‖ ≤ C)
    (hcorr : ∀ m : ℕ, 1 ≤ m →
      Filter.Tendsto
        (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ‖∑ n ∈ Φ N, inner ℂ (u n) (u (n + m))‖)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, u n‖)
      Filter.atTop (nhds 0) := by
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hu 0)
  let uZ : ℤ → H := fun z ↦ if 0 ≤ z then u z.toNat else 0
  have huZ : ∀ z : ℤ, ‖uZ z‖ ≤ C := fun z ↦ by
    dsimp only [uZ]
    split_ifs
    · exact hu z.toNat
    · simpa using hC0
  have huZ_nat : ∀ n : ℕ, uZ (n : ℤ) = u n := fun n ↦ by simp [uZ]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (3 * C ^ 2 / ε ^ 2)
  set M₁ : ℕ := max M 1
  have hM₁_pos : 1 ≤ M₁ := le_max_right M 1
  have hM₁_real : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (by omega)
  have hterm1 : C ^ 2 / (M₁ : ℝ) < ε ^ 2 / 3 := by
    have hlt : 3 * C ^ 2 / ε ^ 2 < (M₁ : ℝ) :=
      lt_of_lt_of_le hM_gt (Nat.cast_le.mpr (le_max_left M 1))
    rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hlt
    rw [div_lt_div_iff₀ hM₁_real (by positivity : (0 : ℝ) < 3)]
    linarith
  have hcorr_avg :
      Filter.Tendsto
        (fun N : ℕ ↦ 2 * ((M₁ : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M₁ : ℤ),
          ‖(((Φ N).card : ℂ))⁻¹ • ∑ n ∈ Φ N, inner ℂ (u n) (u (n + m.toNat))‖))
        Filter.atTop (nhds 0) := by
    have hzero : (0 : ℝ) = 2 * ((M₁ : ℝ)⁻¹ * (0 : ℝ)) := by ring
    rw [hzero]
    refine Filter.Tendsto.const_mul 2 (Filter.Tendsto.const_mul (M₁ : ℝ)⁻¹
      (tendsto_finset_sum_zero_real (Finset.Icc 1 (M₁ : ℤ)) _ fun m hm ↦ ?_))
    have hm' := Finset.mem_Icc.mp hm
    refine (hcorr m.toNat (by omega)).congr fun N ↦ ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hbdy_tend :
      Filter.Tendsto
        (fun N : ℕ ↦ 12 * (M₁ : ℝ) * C ^ 2 *
          (1 - (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ)))
        Filter.atTop (nhds 0) := by
    have hzero : (0 : ℝ) = 12 * (M₁ : ℝ) * C ^ 2 * (1 - 1) := by ring
    rw [hzero]
    exact Filter.Tendsto.const_mul _ (tendsto_const_nhds.sub hΦshift)
  rw [Metric.tendsto_atTop] at hcorr_avg hbdy_tend
  obtain ⟨N₁, hN₁⟩ := hcorr_avg (ε ^ 2 / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hbdy_tend (ε ^ 2 / 3) (by positivity)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let ΦZ : Finset ℤ := (Φ N).image Int.ofNat
  have hΦZ_ne : ΦZ.Nonempty := (hΦne N).image Int.ofNat
  have hΦZ_card : ΦZ.card = (Φ N).card :=
    Finset.card_image_of_injective (Φ N) (fun _ _ h ↦ Int.ofNat.inj h)
  have hvdc := vanDerCorput_Icc_unitShift_bound uZ ΦZ hΦZ_ne M₁ hM₁_pos huZ
  have hsum_u : ∑ z ∈ ΦZ, uZ z = ∑ n ∈ Φ N, u n := by
    rw [Finset.sum_image (fun _ _ _ _ hab ↦ Int.ofNat.inj hab)]
    exact Finset.sum_congr rfl fun n _ ↦ huZ_nat n
  have hsum_corr : ∀ m ∈ Finset.Icc 1 (M₁ : ℤ),
      ∑ z ∈ ΦZ, inner ℂ (uZ z) (uZ (z + m)) =
        ∑ n ∈ Φ N, inner ℂ (u n) (u (n + m.toNat)) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    rw [Finset.sum_image (fun _ _ _ _ hab ↦ Int.ofNat.inj hab)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hnm : (n : ℤ) + m = ((n + m.toNat : ℕ) : ℤ) := by omega
    rw [Int.ofNat_eq_natCast, huZ_nat n, hnm, huZ_nat (n + m.toNat)]
  have hnorm_lhs :
      ‖(((Φ N).card : ℝ))⁻¹ • ∑ n ∈ Φ N, u n‖ ^ 2 =
        ‖((ΦZ.card : ℂ))⁻¹ • ∑ z ∈ ΦZ, uZ z‖ ^ 2 := by
    rw [hΦZ_card, hsum_u, norm_smul, norm_smul, norm_inv, norm_inv,
      Real.norm_natCast, Complex.norm_natCast]
  have hterm2 :
      2 * ((M₁ : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (M₁ : ℤ),
        ‖((ΦZ.card : ℂ))⁻¹ • ∑ z ∈ ΦZ, inner ℂ (uZ z) (uZ (z + m))‖) < ε ^ 2 / 3 := by
    have h1 := hN₁ N (le_trans (le_max_left N₁ N₂) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have heq :
        (∑ m ∈ Finset.Icc 1 (M₁ : ℤ),
          ‖((ΦZ.card : ℂ))⁻¹ • ∑ z ∈ ΦZ, inner ℂ (uZ z) (uZ (z + m))‖) =
        (∑ m ∈ Finset.Icc 1 (M₁ : ℤ),
          ‖(((Φ N).card : ℂ))⁻¹ • ∑ n ∈ Φ N, inner ℂ (u n) (u (n + m.toNat))‖) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hΦZ_card, hsum_corr m hm]
    rwa [heq]
  have hterm3 :
      12 * (M₁ : ℝ) * C ^ 2 *
        (((ΦZ.card : ℝ) - ((ΦZ.image (· + 1) ∩ ΦZ).card : ℝ)) / (ΦZ.card : ℝ)) < ε ^ 2 / 3 := by
    have h2 := hN₂ N (le_trans (le_max_right N₁ N₂) hN)
    rw [Real.dist_eq, sub_zero] at h2
    have hle := (le_abs_self _).trans_lt h2
    rwa [nat_folner_unitShift_ratio_eq (Φ N) (hΦne N)]
  have hsq_lt : ‖(((Φ N).card : ℝ))⁻¹ • ∑ n ∈ Φ N, u n‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_lhs]; linarith
  nlinarith [norm_nonneg (((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, u n)]

/-- Asymptotic Følner van der Corput theorem on `ℤ` along `Φ : ℕ → Finset ℕ`. -/
theorem tendsto_folner_average_zero_of_vanDerCorput_int {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Φ : ℕ → Finset ℕ} (hΦne : ∀ N : ℕ, (Φ N).Nonempty)
    (hΦshift : Filter.Tendsto
      (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1))
    (u : ℤ → H) {C : ℝ} (hu : ∀ n : ℤ, ‖u n‖ ≤ C)
    (hcorr : ∀ m : ℕ, 1 ≤ m →
      Filter.Tendsto
        (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ‖∑ n ∈ Φ N, inner ℂ (u n) (u (n + m))‖)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ‖((Φ N).card : ℝ)⁻¹ • ∑ n ∈ Φ N, u n‖)
      Filter.atTop (nhds 0) :=
  tendsto_folner_average_zero_of_vanDerCorput hΦne hΦshift (fun n : ℕ ↦ u n)
    (fun n ↦ hu n) hcorr

/-- Concrete Følner invariance ratio for the interval sequence `N ↦ Finset.Icc 1 (N + 1)`. -/
theorem tendsto_Icc_unitShift_ratio_one :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((((Finset.Icc 1 (N + 1)).image (· + 1) ∩ Finset.Icc 1 (N + 1)).card : ℝ) /
          ((Finset.Icc 1 (N + 1)).card : ℝ)))
      Filter.atTop (nhds 1) := by
  have hsub : ∀ N : ℕ,
      (Finset.Icc 1 (N + 1)).image (· + 1) ∩ Finset.Icc 1 (N + 1) = Finset.Icc 2 (N + 1) := by
    intro N
    ext k
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, _, hk2⟩
      exact ⟨by omega, hk2⟩
    · rintro ⟨hk1, hk2⟩
      exact ⟨⟨k - 1, ⟨by omega, by omega⟩, by omega⟩, ⟨by omega, hk2⟩⟩
  have hratio : ∀ N : ℕ,
      ((((Finset.Icc 1 (N + 1)).image (· + 1) ∩ Finset.Icc 1 (N + 1)).card : ℝ) /
        ((Finset.Icc 1 (N + 1)).card : ℝ)) =
      1 - ((N + 1 : ℝ)⁻¹) := by
    intro N
    rw [hsub N, Nat.card_Icc, Nat.card_Icc]
    have h1 : N + 1 + 1 - 2 = N := by omega
    have h2 : N + 1 + 1 - 1 = N + 1 := by omega
    rw [h1, h2]
    have hne : (N + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  simp_rw [hratio]
  simpa using tendsto_const_nhds.sub
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))

end VanDerCorput

section Witnesses

/-- Concrete non-zero `PetLt` witness on `{X^2, X^3}`: stepping with `Q = X^2` and `h = 1`
strictly lowers the PET signature while keeping `petStepFamily` nonempty. -/
example :
    let F : Finset (Polynomial ℤ) := {Polynomial.X ^ 2, Polynomial.X ^ 3}
    let F' := petStepFamily F (Polynomial.X ^ 2) 1
    PetLt (petSignature F') (petSignature F) ∧ F'.Nonempty := by
  intro F F'
  have hF_nonconst : ∀ P ∈ F, 1 ≤ P.natDegree := by
    intro P hP
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> simp
  have hQ_mem : (Polynomial.X : Polynomial ℤ) ^ 2 ∈ F := Finset.mem_insert_self _ _
  have hQ_min : ∀ P ∈ F, ((Polynomial.X : Polynomial ℤ) ^ 2).natDegree ≤ P.natDegree := by
    intro P hP
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> simp
  exact ⟨petSignature_petStepFamily_lt_of_nonconst hF_nonconst hQ_mem hQ_min 1,
    petStepFamily_nonempty_of_two_le_natDegree F (by simp) one_ne_zero⟩

/-- Concrete van der Corput witness on the alternating sequence `u n = (-1 : ℂ) ^ n` over
`Φ = Finset.Icc 1 4` and `M = 2`. -/
example :
    let u : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n
    let Φ : Finset ℤ := Finset.Icc 1 4
    ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, u n‖ ^ 2 ≤
      (1 : ℝ) ^ 2 / (2 : ℝ) +
        2 * ((2 : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (2 : ℤ),
          ‖((Φ.card : ℂ))⁻¹ • ∑ n ∈ Φ, inner ℂ (u n) (u (n + m))‖) +
        12 * (1 : ℝ) ^ 2 * ((2 : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (2 : ℤ),
          (((Φ \ Φ.image (· - m)).card : ℝ) / (Φ.card : ℝ))) := by
  intro u Φ
  have hΦ : Φ.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hu : ∀ n : ℤ, ‖u n‖ ≤ 1 := fun n ↦ by simp [u]
  exact vanDerCorput_Icc_bound u Φ hΦ 2 (by omega) hu

end Witnesses

end PaperLib.Dynamics.AvilaHochmanCore
