module

public import PaperLib.NumberTheory.MahlerMeasure.SmythNonreciprocalDobrow.SmythSchurHardy
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal Integer Polynomials and Smyth's Blaschke-Ratio Contradiction

Reciprocal-polynomial predicates, invariance of the Mahler measure under coefficient reversal, and
the Blaschke-factorization / power-series congruence engine proving Smyth's Case-2 reduction
whenever `P : ℤ[X]` is nonreciprocal with `P(0) ≠ 0`, `M(P) < 2`, and `M(P)⁻³ + M(P)⁻² > 1`:

1. `IsReciprocalPoly` (`P.reverse = P ∨ P.reverse = -P`), closure under negation and
   multiplication, reciprocity of cyclotomic polynomials `Polynomial.cyclotomic m ℤ` (`m ≥ 1`),
   and invariance `mahlerMeasure_reverse`.
2. `smyth_blaschke_caseTwo_reduction`: given `P ≠ 0`, `P.coeff 0 ≠ 0`, `¬ IsReciprocalPoly P`,
   `M(P) < 2`, and `1 < c^3 + c^2` for `c = M(P)⁻¹`, constructs the holomorphic unit-disc Blaschke
   functions `f₁, f₂`, rules out Case 1 via `discTaylorAvg_exists_differentiableOn`,
   `schurTwoStep_bound_of_mapsTo_closedBall`, and `smythCaseOne_schur_contradiction`, and produces
   the Case-2 Möbius holomorphic functions `φ₁, φ₂` and gap indices `1 ≤ k < l < 2 * k`.

All results are proved under standard Lean axioms.
-/

public section

open Complex MeasureTheory Metric Polynomial Set
open scoped BigOperators ComplexConjugate Topology

namespace NumberTheory.GaussKuzminPellSmyth

/-! ### Section 1: Reciprocal Polynomials and Mahler Measure Under Reversal -/

/-- An integer polynomial `P : ℤ[X]` is **reciprocal** if its coefficient reversal equals `P` or
`-P` (`P.reverse = P ∨ P.reverse = -P`). -/
def IsReciprocalPoly (P : ℤ[X]) : Prop :=
  P.reverse = P ∨ P.reverse = -P

/-- Definitional characterization of `IsReciprocalPoly`. -/
theorem isReciprocalPoly_def (P : ℤ[X]) :
    IsReciprocalPoly P ↔ (P.reverse = P ∨ P.reverse = -P) := Iff.rfl

/-- The zero polynomial is reciprocal. -/
@[simp]
theorem isReciprocalPoly_zero : IsReciprocalPoly 0 := by
  simp [IsReciprocalPoly]

/-- The constant polynomial `1` is reciprocal. -/
@[simp]
theorem isReciprocalPoly_one : IsReciprocalPoly 1 := by
  rw [IsReciprocalPoly, ← C_1, Polynomial.reverse_C]; exact Or.inl rfl

/-- Negation preserves the reciprocal property on `ℤ[X]`. -/
@[simp]
theorem isReciprocalPoly_neg {P : ℤ[X]} :
    IsReciprocalPoly (-P) ↔ IsReciprocalPoly P := by
  simp only [IsReciprocalPoly, Polynomial.reverse_neg, neg_eq_iff_eq_neg, neg_neg]

/-- The product of two reciprocal integer polynomials is reciprocal. -/
theorem isReciprocalPoly_mul {P Q : ℤ[X]}
    (hP : IsReciprocalPoly P) (hQ : IsReciprocalPoly Q) : IsReciprocalPoly (P * Q) := by
  rcases hP with hP1 | hP2 <;> rcases hQ with hQ1 | hQ2
  · exact Or.inl (by rw [Polynomial.reverse_mul_of_domain, hP1, hQ1])
  · exact Or.inr (by rw [Polynomial.reverse_mul_of_domain, hP1, hQ2, mul_neg])
  · exact Or.inr (by rw [Polynomial.reverse_mul_of_domain, hP2, hQ1, neg_mul])
  · exact Or.inl (by rw [Polynomial.reverse_mul_of_domain, hP2, hQ2, neg_mul_neg])

private lemma map_reverse_intCast (P : ℤ[X]) :
    P.reverse.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).reverse := by
  rw [Polynomial.reverse, Polynomial.reverse, Polynomial.reflect_map,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective]

private lemma reverse_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] (r : R) :
    (X - C r : R[X]).reverse = 1 - C r * X := by
  ext n; rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_one]
  rcases n with _ | _ | n
  · simp [Polynomial.revAt_le (by omega : 0 ≤ 1)]
  · simp [Polynomial.revAt_le (by omega : 1 ≤ 1)]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < n + 2)]; simp

private lemma reverse_multiset_prod {R : Type*} [CommRing R] [IsDomain R]
    (s : Multiset R[X]) : s.prod.reverse = (s.map Polynomial.reverse).prod := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1,
      Polynomial.reverse_C, C_1]
  | @cons p s ih =>
    rw [Multiset.prod_cons, Polynomial.reverse_mul_of_domain, Multiset.map_cons,
      Multiset.prod_cons, ih]

/-- Every cyclotomic polynomial `Polynomial.cyclotomic m ℤ` (`0 < m`) is reciprocal. -/
theorem isReciprocalPoly_cyclotomic {m : ℕ} (hm : 0 < m) :
    IsReciprocalPoly (Polynomial.cyclotomic m ℤ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
  · right; rw [Polynomial.cyclotomic_one]; simpa [one_mul, neg_sub] using reverse_X_sub_C (1 : ℤ)
  · left; refine Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
    rw [map_reverse_intCast, Polynomial.map_cyclotomic_int]
    let Φ := Polynomial.cyclotomic m ℂ
    have hΦ_prod : Φ = ∏ μ ∈ primitiveRoots m ℂ, (X - C μ) :=
      Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp m hm.ne')
    have hΦ_rev : Φ.reverse =
        (∏ μ ∈ primitiveRoots m ℂ, C (-μ)) * ∏ μ ∈ primitiveRoots m ℂ, (X - C μ⁻¹) := by
      have hprod : Φ.reverse = ∏ μ ∈ primitiveRoots m ℂ, (X - C μ).reverse := by
        rw [hΦ_prod, Finset.prod_eq_multiset_prod, reverse_multiset_prod, Multiset.map_map]; rfl
      rw [hprod, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun μ hμ ↦ ?_
      have hμ0 : μ ≠ 0 := ((mem_primitiveRoots hm).mp hμ).ne_zero hm.ne'
      rw [reverse_X_sub_C]; ext n
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, mul_sub]; rcases n with _ | _ | n <;> simp [hμ0]
    have hinv_prod : (∏ μ ∈ primitiveRoots m ℂ, (X - C μ⁻¹)) = Φ := by
      rw [hΦ_prod]; exact Finset.prod_bij (fun μ _ ↦ μ⁻¹)
        (fun μ hμ ↦ (mem_primitiveRoots hm).mpr ((mem_primitiveRoots hm).mp hμ).inv)
        (fun _ _ _ _ h ↦ inv_injective h)
        (fun μ hμ ↦ ⟨μ⁻¹, (mem_primitiveRoots hm).mpr ((mem_primitiveRoots hm).mp hμ).inv,
          inv_inv μ⟩) (fun _ _ ↦ rfl)
    let c : ℂ := ∏ μ ∈ primitiveRoots m ℂ, (-μ)
    have hΦ_eq : Φ.reverse = C c * Φ := by rw [hΦ_rev, hinv_prod, map_prod]
    have hc0 : (Φ.reverse).coeff 0 = c * Φ.coeff 0 := by
      simpa using congrArg (fun p : ℂ[X] ↦ p.coeff 0) hΦ_eq
    have hc1 : c = 1 := by
      rw [Polynomial.coeff_zero_reverse, (Polynomial.cyclotomic.monic m ℂ).leadingCoeff,
        Polynomial.cyclotomic_coeff_zero ℂ hm1, mul_one] at hc0; exact hc0.symm
    rw [hΦ_eq, hc1, map_one, one_mul]

/-- The Mahler measure of an integer polynomial is invariant under coefficient reversal. -/
theorem mahlerMeasure_reverse (P : ℤ[X]) :
    (P.reverse.map (Int.castRingHom ℂ)).mahlerMeasure =
      (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  by_cases hP : P = 0; · subst hP; simp
  have hPC : P.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
  rw [map_reverse_intCast,
    Polynomial.mahlerMeasure_def_of_ne_zero (mt Polynomial.reverse_eq_zero.mp hPC),
    Polynomial.mahlerMeasure_def_of_ne_zero hPC]; congr 2
  have hfun : (fun x : ℝ ↦ Real.log ‖(P.map (Int.castRingHom ℂ)).reverse.eval (circleMap 0 1 x)‖) =
      fun x : ℝ ↦ Real.log ‖(P.map (Int.castRingHom ℂ)).eval (circleMap 0 1 (-x))‖ := by
    ext x; let z : ℂ := circleMap 0 1 x
    have hz_norm : ‖z‖ = 1 := by simp [z, norm_circleMap_zero]
    let _ : Invertible z⁻¹ :=
      invertibleOfNonzero (inv_ne_zero (norm_ne_zero_iff.mp (by rw [hz_norm]; norm_num)))
    have hev := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ (P.map (Int.castRingHom ℂ))
    rw [invOf_eq_inv, inv_inv] at hev
    change (P.map (Int.castRingHom ℂ)).reverse.eval z *
      (z⁻¹) ^ (P.map (Int.castRingHom ℂ)).natDegree = (P.map (Int.castRingHom ℂ)).eval z⁻¹ at hev
    have hnorm := congrArg norm hev
    rw [norm_mul, norm_pow, norm_inv, hz_norm, inv_one, one_pow, mul_one,
      show z⁻¹ = circleMap 0 1 (-x) from by simp [z, circleMap, ← Complex.exp_neg]] at hnorm
    rw [hnorm]
  rw [hfun, intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦ Real.log ‖(P.map (Int.castRingHom ℂ)).eval (circleMap 0 1 u)‖), neg_zero]
  have hper : Function.Periodic
      (fun u : ℝ ↦ Real.log ‖(P.map (Int.castRingHom ℂ)).eval (circleMap 0 1 u)‖)
      (2 * Real.pi) := fun u ↦ by simp [periodic_circleMap 0 1 u]
  have hint := Function.Periodic.intervalIntegral_add_eq hper (-(2 * Real.pi)) 0
  rwa [show -(2 * Real.pi) + 2 * Real.pi = 0 by ring, show (0 : ℝ) + 2 * Real.pi =
    2 * Real.pi by ring]
    at hint

/-! ### Section 2: Blaschke Factorization, Power-Series Congruence, and Case 1 Elimination -/

private lemma isReciprocalPoly_of_mahlerMeasure_eq_one {P : ℤ[X]}
    (hP : P ≠ 0) (hP0 : P.coeff 0 ≠ 0) (hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1) :
    IsReciprocalPoly P := by
  suffices h : ∀ n : ℕ, ∀ Q : ℤ[X], Q.natDegree = n → Q ≠ 0 → Q.coeff 0 ≠ 0 →
      (Q.map (Int.castRingHom ℂ)).mahlerMeasure = 1 → IsReciprocalPoly Q from
    h P.natDegree P rfl hP hP0 hM
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hdeg hQ hQ0 hQM
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
      rw [IsReciprocalPoly, Polynomial.reverse_C]; exact Or.inl rfl
    · have hX : ¬ X ∣ Q := fun hXd ↦ hQ0 (Polynomial.X_dvd_iff.mp hXd)
      have hQdeg : Q.degree ≠ 0 := fun hd ↦ by
        have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le; omega
      obtain ⟨m, hm, R, hQR⟩ := Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one hQM hX hQdeg
      have hR0 : R ≠ 0 := fun h0 ↦ hQ (by rw [hQR, h0, mul_zero])
      have hR_c0 : R.coeff 0 ≠ 0 := fun hc0 ↦ hQ0 (by
        have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hQR; simpa [hc0] using this)
      have hdeg_add : Q.natDegree = (Polynomial.cyclotomic m ℤ).natDegree + R.natDegree := by
        rw [hQR, Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero m ℤ) hR0]
      have hΦ_pos : 0 < (Polynomial.cyclotomic m ℤ).natDegree := by
        rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.mpr hm
      have hRM : (R.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
        have hmul : (Q.map (Int.castRingHom ℂ)).mahlerMeasure =
            ((Polynomial.cyclotomic m ℤ).map (Int.castRingHom ℂ)).mahlerMeasure *
              (R.map (Int.castRingHom ℂ)).mahlerMeasure := by
          rw [hQR, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
        have hΦM : ((Polynomial.cyclotomic m ℤ).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
          simpa using (Polynomial.cyclotomic_mahlerMeasure_eq_one (R := ℤ) m)
        rw [hQM, hΦM, one_mul] at hmul; exact hmul.symm
      rw [hQR]; exact isReciprocalPoly_mul (isReciprocalPoly_cyclotomic hm)
        (ih R.natDegree (by omega) R rfl hR0 hR_c0 hRM)

private lemma smyth_unit_leading_and_const {P : ℤ[X]} (hP : P ≠ 0) (hP0 : P.coeff 0 ≠ 0)
    (hM_lt : (P.map (Int.castRingHom ℂ)).mahlerMeasure < 2) :
    |P.leadingCoeff| = 1 ∧ |P.coeff 0| = 1 := by
  have hlead_le : |(P.leadingCoeff : ℝ)| ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
    have h1 := Polynomial.leadingCoeff_le_mahlerMeasure (P.map (Int.castRingHom ℂ))
    rwa [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, eq_intCast,
      Complex.norm_intCast]
      at h1
  have hrev_lead : P.reverse.leadingCoeff = P.coeff 0 := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0)]
  have hconst_le : |(P.coeff 0 : ℝ)| ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
    rw [← mahlerMeasure_reverse P, ← hrev_lead]
    have h1 := Polynomial.leadingCoeff_le_mahlerMeasure (P.reverse.map (Int.castRingHom ℂ))
    rwa [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, eq_intCast,
      Complex.norm_intCast]
      at h1
  have hlead_pos : 0 < |P.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hconst_pos : 0 < |P.coeff 0| := abs_pos.mpr hP0
  have hlead_lt2 : |P.leadingCoeff| < 2 :=
    by exact_mod_cast (by simpa using hlead_le.trans_lt hM_lt : (|P.leadingCoeff| : ℝ) < 2)
  have hconst_lt2 : |P.coeff 0| < 2 :=
    by exact_mod_cast (by simpa using hconst_le.trans_lt hM_lt : (|P.coeff 0| : ℝ) < 2)
  omega

private lemma roots_map_conj_eq {P : ℤ[X]} :
    ((P.map (Int.castRingHom ℂ)).roots.map (starRingEnd ℂ)) =
      (P.map (Int.castRingHom ℂ)).roots := by
  let P_C := P.map (Int.castRingHom ℂ)
  have hfix : P_C.map (starRingEnd ℂ) = P_C := by rw [Polynomial.map_map]; congr 1; ext; simp
  simpa [hfix] using Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (starRingEnd ℂ).injective (IsAlgClosed.splits P_C).natDegree_eq_card_roots.symm

private lemma norm_sub_eq_norm_one_sub_conj_mul {r z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - r‖ = ‖1 - starRingEnd ℂ r * z‖ := by
  have hsq : ‖1 - starRingEnd ℂ r * z‖ ^ 2 - ‖z - r‖ ^ 2 = 0 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hid : Complex.normSq (1 - starRingEnd ℂ r * z) - Complex.normSq (z - r) =
        (1 - Complex.normSq r) * (1 - Complex.normSq z) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hid, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz]; ring
  have h1 : ‖1 - starRingEnd ℂ r * z‖ ^ 2 = ‖z - r‖ ^ 2 := sub_eq_zero.mp hsq
  nlinarith [norm_nonneg (1 - starRingEnd ℂ r * z), norm_nonneg (z - r)]

private lemma multiset_norm_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with | empty => simp | @cons a s ih => simp [ih]

private lemma multiset_prod_eval_conj {R : Multiset ℂ} (hR : R.map (starRingEnd ℂ) = R)
    (p : ℂ → ℂ[X]) (hp : ∀ r : ℂ, (p r).map (starRingEnd ℂ) = p (starRingEnd ℂ r)) :
    (R.map p).prod.map (starRingEnd ℂ) = (R.map p).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map,
    show R.map (Polynomial.map (starRingEnd ℂ) ∘ p) = (R.map (starRingEnd ℂ)).map p from by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun r _ ↦ hp r, hR]

private lemma multiset_prod_C_mul (R : Multiset ℂ) (f : ℂ → ℂ[X]) (c : ℂ → ℂ) :
    (R.map fun r ↦ C (c r) * f r).prod = C (R.map c).prod * (R.map f).prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons r s ih => simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, ih]; ring

private lemma prod_norm_on_sphere_eq {R : Multiset ℂ}
    (hR : R.map (starRingEnd ℂ) = R) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(R.map fun r ↦ X - C r).prod.eval z‖ = ‖(R.map fun r ↦ 1 - C r * X).prod.eval z‖ := by
  have hl : (R.map fun r ↦ X - C r).prod.eval z = (R.map fun r ↦ z - r).prod := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]; simp
  have hr : (R.map fun r ↦ 1 - C r * X).prod.eval z = (R.map fun r ↦ 1 - r * z).prod := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]; simp
  have hcongr : R.map (norm ∘ fun r ↦ z - r) = R.map (norm ∘ fun r ↦ 1 - starRingEnd ℂ r * z) :=
    Multiset.map_congr rfl fun r _ ↦ norm_sub_eq_norm_one_sub_conj_mul hz
  rw [hl, hr, multiset_norm_prod, multiset_norm_prod, Multiset.map_map, Multiset.map_map, hcongr,
    show R.map (norm ∘ fun r ↦ 1 - starRingEnd ℂ r * z) =
      (R.map (starRingEnd ℂ)).map (norm ∘ fun r ↦ 1 - r * z) from by
        rw [Multiset.map_map]; rfl, hR]

private lemma le_fold_max_real (s : Multiset ℝ) (b x : ℝ) (hx : x = b ∨ x ∈ s) :
    x ≤ s.fold max b := by
  induction s using Multiset.induction_on generalizing b with
  | empty =>
    rcases hx with rfl | hmem
    · exact le_rfl
    · exact (Multiset.notMem_zero x hmem).elim
  | @cons a s ih =>
    rw [Multiset.fold_cons_left]
    rcases hx with rfl | hmem
    · exact le_max_of_le_right (ih x (Or.inl rfl))
    · rcases Multiset.mem_cons.mp hmem with rfl | hs
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih b (Or.inr hs))

private lemma fold_max_lt_real (s : Multiset ℝ) (b c : ℝ) (hb : b < c) (hs : ∀ x ∈ s, x < c) :
    s.fold max b < c := by
  induction s using Multiset.induction_on with
  | empty => simpa using hb
  | @cons a s ih =>
    rw [Multiset.fold_cons_left]
    exact max_lt (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

private lemma smyth_blaschke_functions {P : ℤ[X]}
    (hP : P ≠ 0) (_hP0 : P.coeff 0 ≠ 0) (hlc : |P.leadingCoeff| = 1) (hc0 : |P.coeff 0| = 1) :
    let M : ℝ := (P.map (Int.castRingHom ℂ)).mahlerMeasure; let c : ℝ := M⁻¹
    ∃ (R₀ : ℝ) (f₁ f₂ : ℂ → ℂ), 1 < R₀ ∧
      DifferentiableOn ℂ f₁ (ball 0 R₀) ∧ DifferentiableOn ℂ f₂ (ball 0 R₀) ∧
      f₁ 0 = (c : ℂ) ∧ f₂ 0 = (c : ℂ) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖f₁ z‖ ≤ 1 ∧ ‖f₂ z‖ ≤ 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, ‖f₁ z‖ = 1 ∧ ‖f₂ z‖ = 1) ∧
      (∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R₀ → (f₁ x).im = 0 ∧ (f₂ x).im = 0) ∧
      (∀ z ∈ ball (0 : ℂ) R₀, f₁ z * (P.reverse.map (Int.castRingHom ℂ)).eval z =
        (((P.coeff 0 * P.leadingCoeff : ℤ) : ℂ) * (P.map (Int.castRingHom ℂ)).eval z) * f₂ z) := by
  intro M c; let P_C := P.map (Int.castRingHom ℂ)
  have hPC_ne : P_C ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
  have hP_prod : P_C = C P_C.leadingCoeff * (P_C.roots.map fun r ↦ X - C r).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.splits P_C).natDegree_eq_card_roots.symm).symm
  let R_lt := P_C.roots.filter (fun r ↦ ‖r‖ < 1)
  let R_eq := P_C.roots.filter (fun r ↦ ‖r‖ = 1)
  let R_gt := P_C.roots.filter (fun r ↦ 1 < ‖r‖)
  have hpart : P_C.roots = R_lt + R_eq + R_gt := by
    ext r; simp only [R_lt, R_eq, R_gt, Multiset.count_add, Multiset.count_filter]
    rcases lt_trichotomy ‖r‖ 1 with h1 | h1 | h1
    · simp [h1, h1.ne, not_lt_of_gt h1]
    · simp [h1]
    · simp [h1, h1.ne', not_lt_of_gt h1]
  have hconj_flt : ∀ q : ℝ → Prop, ∀ [DecidablePred q],
      (P_C.roots.filter (fun r ↦ q ‖r‖)).map (starRingEnd ℂ) =
        P_C.roots.filter (fun r ↦ q ‖r‖) := fun q _ ↦ by
    have h1 : (P_C.roots.map (starRingEnd ℂ)).filter (fun r ↦ q ‖r‖) =
        P_C.roots.filter (fun r ↦ q ‖r‖) := by rw [roots_map_conj_eq]
    simpa [Multiset.filter_map, Complex.norm_conj] using h1
  have hlt_conj : R_lt.map (starRingEnd ℂ) = R_lt := hconj_flt (· < 1)
  have heq_conj : R_eq.map (starRingEnd ℂ) = R_eq := hconj_flt (· = 1)
  have hgt_conj : R_gt.map (starRingEnd ℂ) = R_gt := hconj_flt (1 < ·)
  have hgt_inv_conj : (R_gt.map Inv.inv).map (starRingEnd ℂ) = R_gt.map Inv.inv := by
    rw [Multiset.map_map, show ((starRingEnd ℂ) ∘ Inv.inv) = (Inv.inv ∘ (starRingEnd ℂ)) from
      by ext r; simp, ← Multiset.map_map, hgt_conj]
  let A : ℂ[X] := (R_lt.map fun r ↦ 1 - C r * X).prod
  let B : ℂ[X] := (R_lt.map fun r ↦ X - C r).prod
  let D : ℂ[X] := (R_gt.map fun r ↦ 1 - C r⁻¹ * X).prod
  let E : ℂ[X] := (R_gt.map fun r ↦ X - C r⁻¹).prod
  let U_eq : ℂ[X] := (R_eq.map fun r ↦ X - C r).prod
  let radii : Multiset ℝ := R_lt.map norm + R_gt.map (fun r ↦ ‖r⁻¹‖)
  let ρ : ℝ := radii.fold max 0
  have hρ_nonneg : 0 ≤ ρ := le_fold_max_real radii 0 0 (Or.inl rfl)
  have hρ_lt1 : ρ < 1 := by
    refine fold_max_lt_real radii 0 1 zero_lt_one fun t ht ↦ ?_
    rcases Multiset.mem_add.mp ht with ht | ht
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht; exact (Multiset.mem_filter.mp hr).2
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (Multiset.mem_filter.mp hr).2
  let R₀ : ℝ := if ρ = 0 then 2 else (1 + ρ⁻¹) / 2
  have hR₀_gt1 : 1 < R₀ := by
    dsimp [R₀]; split_ifs with h0
    · norm_num
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nonneg (Ne.symm h0)
      linarith [(one_lt_inv₀ hρ_pos).mpr hρ_lt1]
  have hD_inv : D = ((R_gt.map Inv.inv).map fun r ↦ 1 - C r * X).prod := by
    dsimp [D]; rw [Multiset.map_map]; rfl
  have hE_inv : E = ((R_gt.map Inv.inv).map fun r ↦ X - C r).prod := by
    dsimp [E]; rw [Multiset.map_map]; rfl
  have hAD_nz : ∀ z ∈ ball (0 : ℂ) R₀, A.eval z ≠ 0 ∧ D.eval z ≠ 0 := fun z hz ↦ by
    have hz_lt : ‖z‖ < R₀ := mem_ball_zero_iff.mp hz
    have hprod_lt : ∀ w ∈ radii, w * ‖z‖ < 1 := fun w hw ↦ by
      have hw_le : w ≤ ρ := le_fold_max_real radii 0 w (Or.inr hw)
      have hw_nn : 0 ≤ w := by
        rcases Multiset.mem_add.mp hw with hw | hw <;>
          obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hw <;> positivity
      dsimp [R₀] at hz_lt; split_ifs at hz_lt with h0
      · simp [le_antisymm (h0 ▸ hw_le) hw_nn]
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nonneg (Ne.symm h0)
        calc w * ‖z‖ ≤ ρ * ‖z‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg z)
          _ < ρ * ((1 + ρ⁻¹) / 2) := mul_lt_mul_of_pos_left hz_lt hρ_pos
          _ = (ρ + 1) / 2 := by field_simp [hρ_pos.ne']
          _ < 1 := by linarith
    have hnz_fac : ∀ S : Multiset ℂ, (∀ r ∈ S, ‖r‖ ∈ radii) →
        ((S.map fun r ↦ 1 - C r * X).prod).eval z ≠ 0 := fun S hS hev ↦ by
      rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hev
      obtain ⟨p, hp, hp0⟩ := hev
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
      have hr_lt := hprod_lt ‖r‖ (hS r hr)
      have h1 : r * z = 1 := by
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at hp0
        exact hp0.symm
      have hn : ‖r‖ * ‖z‖ = 1 := by rw [← norm_mul, h1, norm_one]
      linarith
    refine ⟨hnz_fac R_lt (fun r hr ↦ Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hr))),
      ?_⟩
    rw [hD_inv]
    refine hnz_fac (R_gt.map Inv.inv) fun s hs ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hs
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hr))
  have hA_map : A.map (starRingEnd ℂ) = A := multiset_prod_eval_conj hlt_conj _ (fun r ↦ by simp)
  have hB_map : B.map (starRingEnd ℂ) = B := multiset_prod_eval_conj hlt_conj _ (fun r ↦ by simp)
  have hD_map : D.map (starRingEnd ℂ) = D := by
    rw [hD_inv]; exact multiset_prod_eval_conj hgt_inv_conj _ (fun r ↦ by simp)
  have hE_map : E.map (starRingEnd ℂ) = E := by
    rw [hE_inv]; exact multiset_prod_eval_conj hgt_inv_conj _ (fun r ↦ by simp)
  have hM_pos : 0 < M := Polynomial.mahlerMeasure_pos_of_ne_zero hPC_ne
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  have hM_eq : M = (R_gt.map norm).prod := by
    dsimp [M, P_C]
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      Polynomial.leadingCoeff_map_of_injective Int.cast_injective, eq_intCast, Complex.norm_intCast,
      show (|(P.leadingCoeff : ℝ)|) = 1 from by exact_mod_cast hlc, one_mul, hpart,
      Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      Multiset.prod_eq_one fun t ht ↦ by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht
        exact max_eq_left (Multiset.mem_filter.mp hr).2.le,
      Multiset.prod_eq_one fun t ht ↦ by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht; rw [(Multiset.mem_filter.mp hr).2, max_self],
      congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦
        max_eq_right (Multiset.mem_filter.mp hr).2.le), one_mul, one_mul]
  have hE0_norm : ‖E.eval 0‖ = c := by
    dsimp [E]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, multiset_norm_prod, Multiset.map_map]
    have hnorm_inv : (R_gt.map (norm ∘ Polynomial.eval 0 ∘ fun r ↦ X - C r⁻¹)) =
        R_gt.map (fun r ↦ ‖r‖⁻¹) :=
      Multiset.map_congr rfl fun r _ ↦ by simp
    rw [hnorm_inv]
    have hinv : (R_gt.map fun r ↦ ‖r‖⁻¹).prod = (R_gt.map norm).prod⁻¹ := by
      induction R_gt using Multiset.induction_on with
      | empty => simp
      | @cons r s ih => simp [ih, mul_comm]
    rw [hinv, ← hM_eq]
  have hB0_norm : ‖B.eval 0‖ = c := by
    have hP0_eval : ‖P_C.eval 0‖ = 1 := by
      rw [show P_C.eval 0 =
        (P.coeff 0 : ℂ) by rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [P_C],
        Complex.norm_intCast]; exact_mod_cast hc0
    have hP0_prod : ‖P_C.eval 0‖ = ‖B.eval 0‖ * (R_gt.map norm).prod := by
      rw [hP_prod, Polynomial.eval_mul, Polynomial.eval_C, norm_mul,
        Polynomial.leadingCoeff_map_of_injective Int.cast_injective, eq_intCast,
        Complex.norm_intCast, show (|(P.leadingCoeff : ℝ)|) = 1 from by exact_mod_cast hlc,
        one_mul, hpart, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
        Polynomial.eval_mul, Polynomial.eval_mul, norm_mul, norm_mul]
      have hReq_norm : ‖(R_eq.map fun r ↦ X - C r).prod.eval 0‖ = 1 := by
        rw [Polynomial.eval_multiset_prod, Multiset.map_map, multiset_norm_prod, Multiset.map_map]
        exact Multiset.prod_eq_one fun t ht ↦ by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht; simpa using (Multiset.mem_filter.mp hr).2
      have hRgt_norm : ‖(R_gt.map fun r ↦ X - C r).prod.eval 0‖ = (R_gt.map norm).prod := by
        rw [Polynomial.eval_multiset_prod, Multiset.map_map, multiset_norm_prod, Multiset.map_map]
        exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)
      change (‖B.eval 0‖ * ‖(R_eq.map fun r ↦ X - C r).prod.eval 0‖) *
          ‖(R_gt.map fun r ↦ X - C r).prod.eval 0‖ = _
      rw [hReq_norm, hRgt_norm, mul_one]
    rw [hP0_eval, ← hM_eq] at hP0_prod
    dsimp [c]; rw [inv_eq_one_div, eq_div_iff hM_pos.ne']; exact hP0_prod.symm
  have him_zero : ∀ p : ℂ[X], p.map (starRingEnd ℂ) = p → (p.eval 0).im = 0 := fun p hp ↦ by
    have h := congrArg (fun q : ℂ[X] ↦ q.coeff 0) hp
    rwa [Polynomial.coeff_map, Complex.conj_eq_iff_im, Polynomial.coeff_zero_eq_eval_zero] at h
  let σ₁ : ℝ := if 0 ≤ (B.eval 0).re then 1 else -1
  let σ₂ : ℝ := if 0 ≤ (E.eval 0).re then 1 else -1
  have hsign_val : ∀ (p : ℂ[X]) (σ : ℝ), (p.eval 0).im = 0 → |(p.eval 0).re| = c →
      σ = (if 0 ≤ (p.eval 0).re then 1 else -1) → p.eval 0 = (σ : ℂ) * (c : ℂ) :=
    fun p σ him hre hσ ↦ by
      subst hσ; apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        split_ifs with hp
        · rw [one_mul, ← abs_of_nonneg hp]; exact hre
        · push Not at hp; linarith [abs_of_neg hp]
      · simp [him]
  have hB0_val := hsign_val B σ₁ (him_zero B hB_map)
    (by rwa [← Complex.abs_re_eq_norm.mpr (him_zero B hB_map)] at hB0_norm) rfl
  have hE0_val := hsign_val E σ₂ (him_zero E hE_map)
    (by rwa [← Complex.abs_re_eq_norm.mpr (him_zero E hE_map)] at hE0_norm) rfl
  let f₁ : ℂ → ℂ := fun z ↦ (σ₁ : ℂ) * (B.eval z / A.eval z)
  let f₂ : ℂ → ℂ := fun z ↦ (σ₂ : ℂ) * (E.eval z / D.eval z)
  have hf₁_diff : DifferentiableOn ℂ f₁ (ball 0 R₀) := fun z hz ↦
    ((differentiableAt_const _).mul ((B.differentiable _) |>.div (A.differentiable _)
      (hAD_nz z hz).1)).differentiableWithinAt
  have hf₂_diff : DifferentiableOn ℂ f₂ (ball 0 R₀) := fun z hz ↦
    ((differentiableAt_const _).mul ((E.differentiable _) |>.div (D.differentiable _)
      (hAD_nz z hz).2)).differentiableWithinAt
  have hconst_one : ∀ S : Multiset ℂ, ((S.map fun r ↦ 1 - C r * X).prod).eval 0 = 1 := fun S ↦ by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun t ht ↦ by obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ht; simp
  have hσ₁_sq : (σ₁ : ℂ) * (σ₁ : ℂ) = 1 := by dsimp [σ₁]; split_ifs <;> norm_num
  have hσ₂_sq : (σ₂ : ℂ) * (σ₂ : ℂ) = 1 := by dsimp [σ₂]; split_ifs <;> norm_num
  have hf₁_0 : f₁ 0 = (c : ℂ) := by
    dsimp [f₁]; rw [hconst_one R_lt, div_one, hB0_val, ← mul_assoc, hσ₁_sq, one_mul]
  have hf₂_0 : f₂ 0 = (c : ℂ) := by
    dsimp [f₂]; rw [hD_inv, hconst_one _, div_one, hE0_val, ← mul_assoc, hσ₂_sq, one_mul]
  have hf_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖f₁ z‖ = 1 ∧ ‖f₂ z‖ = 1 := fun z hz ↦ by
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hzR : z ∈ ball (0 : ℂ) R₀ := mem_ball_zero_iff.mpr (hzn.symm ▸ hR₀_gt1)
    have hσ₁_norm : ‖(σ₁ : ℂ)‖ = 1 := by dsimp [σ₁]; split_ifs <;> norm_num
    have hσ₂_norm : ‖(σ₂ : ℂ)‖ = 1 := by dsimp [σ₂]; split_ifs <;> norm_num
    refine ⟨?_, ?_⟩
    · dsimp [f₁]; rw [norm_mul, hσ₁_norm, one_mul, norm_div, prod_norm_on_sphere_eq hlt_conj hzn,
        div_self (norm_ne_zero_iff.mpr (hAD_nz z hzR).1)]
    · dsimp [f₂]; rw [norm_mul, hσ₂_norm, one_mul, norm_div, hE_inv, hD_inv,
        prod_norm_on_sphere_eq hgt_inv_conj hzn,
        div_self (norm_ne_zero_iff.mpr (by simpa [hD_inv] using (hAD_nz z hzR).2))]
  have hf_ball : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₁ z‖ ≤ 1 ∧ ‖f₂ z‖ ≤ 1 := by
    intro z hz
    have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R₀ := closedBall_subset_ball hR₀_gt1
    have hcl : z ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball (0 : ℂ) one_ne_zero]
    have hfr : frontier (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := frontier_ball (0 : ℂ) one_ne_zero
    refine ⟨Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (hf₁_diff.diffContOnCl_ball hsub) (fun w hw ↦ ?_) hcl,
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (hf₂_diff.diffContOnCl_ball hsub) (fun w hw ↦ ?_) hcl⟩
    · rw [hfr] at hw; exact (hf_sph w hw).1.le
    · rw [hfr] at hw; exact (hf_sph w hw).2.le
  have hf_real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R₀ → (f₁ x).im = 0 ∧ (f₂ x).im = 0 := by
    intro x _
    have hev_real : ∀ p : ℂ[X], p.map (starRingEnd ℂ) = p → (p.eval (x : ℂ)).im = 0 := fun p hp ↦ by
      have h1 : starRingEnd ℂ (p.eval (x : ℂ)) = p.eval (x : ℂ) := by
        calc starRingEnd ℂ (p.eval (x : ℂ)) = (p.map (starRingEnd ℂ)).eval (starRingEnd ℂ x) := by
              rw [Polynomial.eval_map, Polynomial.eval₂_hom]
          _ = p.eval (x : ℂ) := by rw [hp, Complex.conj_ofReal]
      exact Complex.conj_eq_iff_im.mp h1
    refine ⟨?_, ?_⟩ <;> [dsimp [f₁]; dsimp [f₂]] <;> rw [← Complex.conj_eq_iff_im]
    · simp only [map_mul, map_div₀, Complex.conj_ofReal,
        Complex.conj_eq_iff_im.mpr (hev_real B hB_map),
        Complex.conj_eq_iff_im.mpr (hev_real A hA_map)]
    · simp only [map_mul, map_div₀, Complex.conj_ofReal,
        Complex.conj_eq_iff_im.mpr (hev_real E hE_map),
        Complex.conj_eq_iff_im.mpr (hev_real D hD_map)]
  have hpoly_rel : ∀ z ∈ ball (0 : ℂ) R₀,
      f₁ z * (P.reverse.map (Int.castRingHom ℂ)).eval z =
        (((P.coeff 0 * P.leadingCoeff : ℤ) : ℂ) * P_C.eval z) * f₂ z := by
    let E0_inv : ℂ := (R_gt.map fun r ↦ -r).prod
    let ε : ℂ := (R_eq.map fun r ↦ -r).prod
    have hlin1 : ∀ a b : ℂ, a * b = 1 → (1 - C a * X : ℂ[X]) = C (-a) * (X - C b) := fun a b h ↦ by
      ext n; simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, mul_sub]
      rcases n with _ | _ | n <;> simp [h]
    have hRgt_fac : (R_gt.map fun r ↦ X - C r).prod = C E0_inv * D := by
      have h1 : ∀ r ∈ R_gt, (X - C r : ℂ[X]) = C (-r) * (1 - C r⁻¹ * X) := fun r hr ↦ by
        have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by linarith [(Multiset.mem_filter.mp hr).2])
        ext n
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
          Polynomial.coeff_C_mul, Polynomial.coeff_one, mul_sub]
        rcases n with _ | _ | n <;> simp [hr0]
      rw [Multiset.map_congr rfl h1, multiset_prod_C_mul]
    have hRgt_rev : (R_gt.map fun r ↦ 1 - C r * X).prod = C E0_inv * E := by
      rw [Multiset.map_congr (s := R_gt) rfl fun r hr ↦
          hlin1 r r⁻¹ (mul_inv_cancel₀ (norm_ne_zero_iff.mp (by
            linarith [(Multiset.mem_filter.mp hr).2]))),
        multiset_prod_C_mul]
    have hReq_rev : (R_eq.map fun r ↦ 1 - C r * X).prod = C ε * U_eq := by
      rw [Multiset.map_congr (s := R_eq) rfl fun r hr ↦ hlin1 r (starRingEnd ℂ r) (by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (Multiset.mem_filter.mp hr).2]
          norm_num),
        multiset_prod_C_mul]
      congr 1; rw [show (R_eq.map fun r ↦ X - C (starRingEnd ℂ r)) =
        (R_eq.map (starRingEnd ℂ)).map (fun r ↦ X - C r) from by rw [Multiset.map_map]; rfl,
        heq_conj]
    have hPC_fac : P_C = C P_C.leadingCoeff * (B * U_eq * (C E0_inv * D)) := by
      conv_lhs => rw [hP_prod, hpart, Multiset.map_add, Multiset.map_add,
        Multiset.prod_add, Multiset.prod_add, hRgt_fac]
    have hPC_rev_fac : P_C.reverse =
        C P_C.leadingCoeff * (A * (C ε * U_eq) * (C E0_inv * E)) := by
      have hrev_prod : P_C.reverse =
          C P_C.leadingCoeff * (P_C.roots.map fun r ↦ 1 - C r * X).prod := by
        conv_lhs => rw [hP_prod]
        rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, reverse_multiset_prod,
          Multiset.map_map]
        exact congrArg (C P_C.leadingCoeff * ·)
          (congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ reverse_X_sub_C r))
      rw [hrev_prod, hpart, Multiset.map_add, Multiset.map_add, Multiset.prod_add,
        Multiset.prod_add, hReq_rev, hRgt_rev]
    have hσ_rel : ∀ z ∈ ball (0 : ℂ) R₀,
        (σ₁ : ℂ) * (f₁ z * (P.reverse.map (Int.castRingHom ℂ)).eval z) =
          (σ₂ : ℂ) * ε * (P_C.eval z * f₂ z) := fun z hz ↦ by
      conv_lhs => rw [map_reverse_intCast, hPC_rev_fac]
      conv_rhs => rw [hPC_fac]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, f₁, f₂]
      rw [show (σ₁ : ℂ) * ((σ₁ : ℂ) * (B.eval z / A.eval z) *
          (P_C.leadingCoeff * (A.eval z * (ε * U_eq.eval z) * (E0_inv * E.eval z)))) =
          ((σ₁ : ℂ) * (σ₁ : ℂ)) * (B.eval z / A.eval z *
          (P_C.leadingCoeff * (A.eval z * (ε * U_eq.eval z) * (E0_inv * E.eval z)))) by ring,
        hσ₁_sq, one_mul,
        show (σ₂ : ℂ) * ε * (P_C.leadingCoeff * (B.eval z * U_eq.eval z * (E0_inv * D.eval z)) *
          ((σ₂ : ℂ) * (E.eval z / D.eval z))) =
          ((σ₂ : ℂ) * (σ₂ : ℂ)) * ε * (P_C.leadingCoeff *
          (B.eval z * U_eq.eval z * (E0_inv * D.eval z)) * (E.eval z / D.eval z)) by ring,
        hσ₂_sq, one_mul]
      field_simp [(hAD_nz z hz).1, (hAD_nz z hz).2]
    have h0_eval := hσ_rel 0 (mem_ball_self (by linarith))
    rw [hf₁_0, hf₂_0,
      show P_C.eval 0 = (P.coeff 0 : ℂ) by rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [P_C],
      show (P.reverse.map (Int.castRingHom ℂ)).eval 0 = (P.leadingCoeff : ℂ) by
        rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [Polynomial.coeff_zero_reverse]]
      at h0_eval
    have h0_cancel : (σ₁ : ℂ) * (P.leadingCoeff : ℂ) = (σ₂ : ℂ) * ε * (P.coeff 0 : ℂ) :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne') (by linear_combination h0_eval)
    have ha_0_sq : (P.coeff 0 : ℂ) * (P.coeff 0 : ℂ) = 1 := by
      rcases abs_eq (zero_le_one' ℤ) |>.mp hc0 with h | h <;> rw [h] <;> norm_num
    have hsign_eq : (σ₁ : ℂ) * (σ₂ : ℂ) * ε = ((P.coeff 0 * P.leadingCoeff : ℤ) : ℂ) := by
      have h' : (σ₁ : ℂ) * ((σ₁ : ℂ) * (P.leadingCoeff : ℂ)) * (P.coeff 0 : ℂ) =
          (σ₁ : ℂ) * ((σ₂ : ℂ) * ε * (P.coeff 0 : ℂ)) * (P.coeff 0 : ℂ) := by rw [h0_cancel]
      push_cast; linear_combination -h' + ((P.leadingCoeff : ℂ) * (P.coeff 0 : ℂ)) * hσ₁_sq -
        ((σ₁ : ℂ) * (σ₂ : ℂ) * ε) * ha_0_sq
    intro z hz
    have hmul1 := congrArg ((σ₁ : ℂ) * ·) (hσ_rel z hz)
    rw [← mul_assoc, ← mul_assoc, hσ₁_sq, one_mul] at hmul1
    rw [hmul1]; linear_combination (P_C.eval z * f₂ z) * hsign_eq
  exact ⟨R₀, f₁, f₂, hR₀_gt1, hf₁_diff, hf₂_diff, hf₁_0, hf₂_0, hf_ball, hf_sph, hf_real,
    hpoly_rel⟩

private lemma smyth_taylor_im_zero {R₀ : ℝ} (hR₀ : 1 < R₀) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 R₀))
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R₀ → (g x).im = 0) (n : ℕ) :
    (iteratedDeriv n g 0).im = 0 := by
  have hgen : ∀ m : ℕ, ∀ x : ℝ, x ∈ Ioo (-1 : ℝ) 1 → (iteratedDeriv m g x).im = 0 := by
    have hball : ∀ x : ℝ, x ∈ Ioo (-1 : ℝ) 1 → (x : ℂ) ∈ ball (0 : ℂ) R₀ := fun x hx ↦
      mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
                                exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    intro m; induction m with
    | zero => intro x hx; rw [iteratedDeriv_zero]; exact hreal x (hball x hx)
    | succ m ih =>
      intro x hx
      have hm_diff : DifferentiableOn ℂ (iteratedDeriv m g) (ball 0 R₀) := by
        clear hx ih; induction m with
        | zero => simpa [iteratedDeriv_zero] using hg
        | succ k ihk => simpa [iteratedDeriv_succ] using ihk.deriv isOpen_ball
      have hdC : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g x) x := by
        rw [iteratedDeriv_succ]
        exact (hm_diff.differentiableAt (isOpen_ball.mem_nhds (hball x hx))).hasDerivAt
      have hev0 :
          (fun t : ℝ ↦ ((-I) * iteratedDeriv m g (t : ℂ)).re) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht; simp [Complex.mul_re, ih t ht]
      simpa [Complex.mul_re] using
        ((hdC.const_mul (-I)).real_of_complex.congr_of_eventuallyEq hev0.symm).unique
          (hasDerivAt_const x (0 : ℝ))
  exact hgen n 0 (by norm_num)

private noncomputable def taylorPS (g : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0

private lemma taylorPS_const (a : ℂ) : taylorPS (fun _ ↦ a) = PowerSeries.C a := by
  ext n; dsimp [taylorPS]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rcases n with _ | n <;> simp [iteratedDeriv_const]

private lemma taylorPS_const_mul (a : ℂ) (g : ℂ → ℂ) :
    taylorPS (fun z ↦ a * g z) = a • taylorPS g := by
  ext n; simp only [taylorPS, PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul,
    iteratedDeriv_const_mul_field]; ring

private lemma taylorPS_add {R₀ : ℝ} (hR₀ : 0 < R₀) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 R₀)) (hh : DifferentiableOn ℂ h (ball 0 R₀)) :
    taylorPS (fun z ↦ g z + h z) = taylorPS g + taylorPS h := by
  ext n; have hmem : ball (0 : ℂ) R₀ ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self hR₀)
  simp only [taylorPS, PowerSeries.coeff_mk, map_add]
  rw [show (fun z ↦ g z + h z) = g + h from rfl, iteratedDeriv_add
    ((hg.contDiffOn isOpen_ball).contDiffAt hmem)
      ((hh.contDiffOn isOpen_ball).contDiffAt hmem)]; ring

private lemma taylorPS_sub {R₀ : ℝ} (hR₀ : 0 < R₀) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 R₀)) (hh : DifferentiableOn ℂ h (ball 0 R₀)) :
    taylorPS (fun z ↦ g z - h z) = taylorPS g - taylorPS h := by
  ext n; have hmem : ball (0 : ℂ) R₀ ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self hR₀)
  simp only [taylorPS, PowerSeries.coeff_mk, map_sub]
  rw [show (fun z ↦ g z - h z) = g - h from rfl, iteratedDeriv_sub
    ((hg.contDiffOn isOpen_ball).contDiffAt hmem)
      ((hh.contDiffOn isOpen_ball).contDiffAt hmem)]; ring

private lemma smyth_taylor_series_mul {R₀ : ℝ} (hR₀ : 0 < R₀) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 R₀)) (hh : DifferentiableOn ℂ h (ball 0 R₀)) :
    taylorPS (fun z ↦ g z * h z) = taylorPS g * taylorPS h := by
  ext n; dsimp [taylorPS]
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0) *
        PowerSeries.coeff j (PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m h 0))]
  have hmem : (ball (0 : ℂ) R₀) ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self hR₀)
  change ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (g * h) 0 = _
  rw [iteratedDeriv_mul ((hg.contDiffOn isOpen_ball).contDiffAt hmem)
    ((hh.contDiffOn isOpen_ball).contDiffAt hmem), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : (n.factorial : ℂ) =
      (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi_le).symm
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hci0 : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi_le).ne'
  simp only [PowerSeries.coeff_mk]; rw [hfac]; field_simp [hi0, hni0, hci0]

private lemma smyth_poly_taylorPS (p : ℂ[X]) :
    taylorPS (fun z ↦ p.eval z) = (p : PowerSeries ℂ) := by
  ext n; dsimp [taylorPS]; rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
  have hsum : (fun z : ℂ ↦ p.eval z) =
      fun z ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i := funext fun z ↦
    p.eval_eq_sum_range z
  rw [hsum, iteratedDeriv_fun_sum fun i _ ↦
      (by fun_prop : ContDiffAt ℂ n (fun z : ℂ ↦ p.coeff i * z ^ i) 0),
    Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  by_cases hn : n ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single n (fun i _ hni ↦ by simp [hni.symm])
      (fun hmem ↦ (hmem hn).elim)]; simp; field_simp [hn0]
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have hni : n ≠ i := fun h ↦ hn (h ▸ hi); simp [hni], mul_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range,
      not_lt] using hn)).symm

private lemma smyth_mobius_holomorphic {R₀ c : ℝ} (hR₀ : 1 < R₀) (hc0 : 0 < c) (hc1 : c < 1)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (ball 0 R₀)) (hf0 : f 0 = (c : ℂ))
    (hf_ball : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hf_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ = 1)
    (hf_real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R₀ → (f x).im = 0) :
    let φ : ℂ → ℂ := fun z ↦ (f z - (c : ℂ)) / (1 - (c : ℂ) * f z)
    ∃ r₁ : ℝ, 1 < r₁ ∧ r₁ ≤ R₀ ∧
      DifferentiableOn ℂ φ (ball 0 r₁) ∧ φ 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) ∧ (∀ z ∈ sphere (0 : ℂ) 1, ‖φ z‖ = 1) ∧
      (∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r₁ → (φ x).im = 0) ∧
      (∀ z ∈ ball (0 : ℂ) r₁, 1 - (c : ℂ) * f z ≠ 0) := by
  intro φ; let R' : ℝ := (1 + R₀) / 2
  have hR'1 : 1 < R' := by dsimp [R']; linarith
  have hR'R₀ : R' < R₀ := by dsimp [R']; linarith
  have hunif : UniformContinuousOn f (closedBall (0 : ℂ) R') :=
    (isCompact_closedBall (0 : ℂ) R').uniformContinuousOn_of_continuous
      (hf_diff.continuousOn.mono (closedBall_subset_ball hR'R₀))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif ((c⁻¹ - 1) / 2)
    (by have : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr hc1; linarith)
  let r₁ : ℝ := min R' (1 + δ / 2)
  have hr₁_gt1 : 1 < r₁ := lt_min hR'1 (by linarith)
  have hr₁_le : r₁ ≤ R₀ := (min_le_left _ _).trans hR'R₀.le
  have hden_ne : ∀ z ∈ ball (0 : ℂ) r₁, 1 - (c : ℂ) * f z ≠ 0 := fun z hz ↦ by
    have hz_lt : ‖z‖ < r₁ := mem_ball_zero_iff.mp hz
    have hzR' : z ∈ closedBall (0 : ℂ) R' :=
      mem_closedBall_zero_iff.mpr (hz_lt.le.trans (min_le_left _ _))
    have hf_lt : ‖f z‖ < c⁻¹ := by
      by_cases hz1 : ‖z‖ ≤ 1
      · exact (hf_ball z (mem_closedBall_zero_iff.mpr hz1)).trans_lt ((one_lt_inv₀ hc0).mpr hc1)
      · push Not at hz1; let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
        have hw_norm : ‖w‖ = 1 := by
          dsimp [w]; rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
        have hzw_dist : dist z w < δ := by
          have hinv : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1.le
          rw [dist_eq_norm, show z - w =
            ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z from by dsimp [w]; push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            show (1 - ‖z‖⁻¹) * ‖z‖ = ‖z‖ - 1 from by field_simp [(by linarith : ‖z‖ ≠ 0)]]
          linarith [hz_lt.trans_le (min_le_right _ _)]
        have hfw := hδ z hzR' w (mem_closedBall_zero_iff.mpr (by linarith [hR'1])) hzw_dist
        rw [dist_eq_norm] at hfw
        have hfw1 := hf_ball w (mem_closedBall_zero_iff.mpr hw_norm.le)
        calc ‖f z‖ = ‖f w + (f z - f w)‖ := by ring_nf
          _ ≤ ‖f w‖ + ‖f z - f w‖ := norm_add_le _ _
          _ < 1 + (c⁻¹ - 1) / 2 := by linarith
          _ < c⁻¹ := by linarith [(one_lt_inv₀ hc0).mpr hc1]
    intro h0
    have hnorm : (1 : ℝ) = c * ‖f z‖ := by
      simpa [Complex.norm_real, abs_of_nonneg hc0.le] using congrArg norm (sub_eq_zero.mp h0)
    have hmul : c * ‖f z‖ < c * c⁻¹ := mul_lt_mul_of_pos_left hf_lt hc0
    rw [mul_inv_cancel₀ hc0.ne'] at hmul; linarith
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 r₁) := fun z hz ↦ by
    have hdf := (hf_diff.mono (ball_subset_ball hr₁_le)).differentiableAt (isOpen_ball.mem_nhds hz)
    exact ((hdf.sub_const _).div ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul hdf)) (hden_ne z hz)).differentiableWithinAt
  have hid_normSq : ∀ w : ℂ, ‖1 - (c : ℂ) * w‖ ^ 2 - ‖w - (c : ℂ)‖ ^ 2 =
      (1 - c ^ 2) * (1 - ‖w‖ ^ 2) := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hφ_ball : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦ by
    have hfz := hf_ball z (ball_subset_closedBall hz)
    have hz_r₁ : z ∈ ball (0 : ℂ) r₁ :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans hr₁_gt1)
    dsimp [φ]; rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne z hz_r₁))]
    have hdiff : 0 ≤ ‖1 - (c : ℂ) * f z‖ ^ 2 - ‖f z - (c : ℂ)‖ ^ 2 := by
      rw [hid_normSq]; exact mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg (f z)])
    nlinarith [norm_nonneg (1 - (c : ℂ) * f z), norm_nonneg (f z - (c : ℂ))]
  have hφ_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖φ z‖ = 1 := fun z hz ↦ by
    have hz_r₁ : z ∈ ball (0 : ℂ) r₁ :=
      mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hr₁_gt1)
    have hsq := hid_normSq (f z); rw [hf_sph z hz] at hsq
    have hnum_eq : ‖f z - (c : ℂ)‖ = ‖1 - (c : ℂ) * f z‖ := by
      nlinarith [norm_nonneg (1 - (c : ℂ) * f z), norm_nonneg (f z - (c : ℂ)), hsq]
    dsimp [φ]; rw [norm_div, hnum_eq, div_self (norm_ne_zero_iff.mpr (hden_ne z hz_r₁))]
  have hφ_real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r₁ → (φ x).im = 0 := fun x hx ↦ by
    have him := hf_real x (ball_subset_ball hr₁_le hx)
    dsimp [φ]; rw [← Complex.conj_eq_iff_im]
    simp only [map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal,
      Complex.conj_eq_iff_im.mpr him]
  exact ⟨r₁, hr₁_gt1, hr₁_le, hφ_diff, by simp [φ, hf0], hφ_ball, hφ_sph, hφ_real, hden_ne⟩

private lemma smyth_avg_extract {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1)) (hf_ball : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hf0 : f 0 = (c : ℂ)) (hf_real : ∀ i : ℕ, (iteratedDeriv i f 0).im = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let u : ℝ := ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0).re / (1 - c ^ 2)
    let v : ℝ := (((2 * k).factorial : ℂ)⁻¹ * iteratedDeriv (2 * k) f 0).re / (1 - c ^ 2) +
      c * u ^ 2
    |u| ≤ 1 ∧ |v| ≤ 1 - u ^ 2 := by
  intro u v
  obtain ⟨F, hF_diff, hF_ball, hF_coeff⟩ :=
    PaperLib.NumberTheory.MahlerMeasure.discTaylorAvg_exists_differentiableOn hf_diff hf_ball hk
  have hF0 : F 0 = (c : ℂ) := by
    have h0 := hF_coeff 0; simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_zero, zero_mul] at h0; rw [h0, hf0]
  have hF1 : deriv F 0 = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 := by
    simpa [iteratedDeriv_one] using hF_coeff 1
  have hF2 : (2 : ℂ)⁻¹ * iteratedDeriv 2 F 0 =
      ((2 * k).factorial : ℂ)⁻¹ * iteratedDeriv (2 * k) f 0 := by simpa using hF_coeff 2
  have h1c2 : (1 - c ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - (c : ℂ) * F z ≠ 0 := fun z hz h0 ↦ by
    have hn : (1 : ℝ) = c * ‖F z‖ := by
      simpa [Complex.norm_real, abs_of_nonneg hc0.le] using congrArg norm (sub_eq_zero.mp h0)
    have hle : c * ‖F z‖ ≤ c * 1 := mul_le_mul_of_nonneg_left (hF_ball z hz) hc0.le; linarith
  let H : ℂ → ℂ := fun z ↦ (F z - (c : ℂ)) / (1 - (c : ℂ) * F z)
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) := fun z hz ↦ by
    have hdF := hF_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    exact ((hdF.sub_const _).div ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul hdF)) (hden_ne z hz)).differentiableWithinAt
  have hH_ball : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ 1 := fun z hz ↦ by
    dsimp [H]; rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne z hz))]
    have hid : ‖1 - (c : ℂ) * F z‖ ^ 2 - ‖F z - (c : ℂ)‖ ^ 2 = (1 - c ^ 2) * (1 - ‖F z‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hdiff : 0 ≤ ‖1 - (c : ℂ) * F z‖ ^ 2 - ‖F z - (c : ℂ)‖ ^ 2 := by
      rw [hid]; exact mul_nonneg (by nlinarith) (by nlinarith [hF_ball z hz, norm_nonneg (F z)])
    nlinarith [norm_nonneg (1 - (c : ℂ) * F z), norm_nonneg (F z - (c : ℂ))]
  have hH0 : H 0 = 0 := by simp [H, hF0]
  obtain ⟨hu_norm, hv_norm⟩ :=
    PaperLib.NumberTheory.MahlerMeasure.schurTwoStep_bound_of_mapsTo_closedBall hH_diff hH_ball hH0
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hprod_eq : (fun z : ℂ ↦ (1 - (c : ℂ) * F z) * H z) =ᶠ[𝓝 0] fun z ↦ F z - (c : ℂ) := by
    filter_upwards [hmem] with z hz; simp only [H]; rw [mul_div_cancel₀ _ (hden_ne z hz)]
  have hcd_A : ∀ n : ℕ, ContDiffAt ℂ n (fun z : ℂ ↦ 1 - (c : ℂ) * F z) 0 := fun n ↦
    contDiffAt_const.sub (contDiffAt_const.mul ((hF_diff.contDiffOn isOpen_ball).contDiffAt hmem))
  have hcd_H : ∀ n : ℕ, ContDiffAt ℂ n H 0 :=
    fun n ↦ (hH_diff.contDiffOn isOpen_ball).contDiffAt hmem
  have him_F1 : (deriv F 0).im = 0 := by
    rw [hF1, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]; simp [hf_real k]
  have him_F2 : (iteratedDeriv 2 F 0).im = 0 := by
    rw [show iteratedDeriv 2 F 0 = 2 * (((2 * k).factorial : ℂ)⁻¹ * iteratedDeriv (2 * k) f 0)
        from by rw [← hF2]; ring, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp [hf_real (2 * k)]
  have hderiv1 : (1 - (c : ℂ) ^ 2) * deriv H 0 = deriv F 0 := by
    have hd := hprod_eq.iteratedDeriv_eq 1
    change iteratedDeriv 1 ((fun z ↦ 1 - (c : ℂ) * F z) * H) 0 = _ at hd
    rw [iteratedDeriv_mul (hcd_A 1) (hcd_H 1)] at hd
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.sub_zero, Nat.sub_self, hH0, mul_zero, add_zero, hF0] at hd
    rw [((hF_diff.differentiableAt hmem).hasDerivAt.sub_const (c : ℂ)).deriv] at hd
    linear_combination hd
  have h1c2_C : (1 - (c : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1c2
  have hu_eq : deriv H 0 = (u : ℂ) := by
    rw [show deriv F 0 = ((deriv F 0).re : ℂ) from Complex.ext rfl him_F1] at hderiv1
    have hderiv1' : deriv H 0 = ((deriv F 0).re : ℂ) / (1 - (c : ℂ) ^ 2) := by
      rw [eq_div_iff h1c2_C]; linear_combination hderiv1
    rw [hderiv1']; dsimp [u]; rw [hF1]; push_cast; ring
  have hderiv2 : (1 - (c : ℂ) ^ 2) * ((2 : ℂ)⁻¹ * iteratedDeriv 2 H 0) -
      (c : ℂ) * deriv F 0 * deriv H 0 = (2 : ℂ)⁻¹ * iteratedDeriv 2 F 0 := by
    have hd := hprod_eq.iteratedDeriv_eq 2
    change iteratedDeriv 2 ((fun z ↦ 1 - (c : ℂ) * F z) * H) 0 = _ at hd
    rw [iteratedDeriv_mul (hcd_A 2) (hcd_H 2)] at hd
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.sub_zero, Nat.sub_self, hH0, mul_zero, add_zero, hF0,
      show Nat.choose 2 1 = 2 from rfl, Nat.cast_ofNat] at hd
    rw [show (2 - 1 : ℕ) = 1 from rfl, iteratedDeriv_one] at hd
    have hda : deriv (fun z : ℂ ↦ 1 - (c : ℂ) * F z) 0 = -(c : ℂ) * deriv F 0 := by
      have hdF := (hF_diff.differentiableAt hmem).hasDerivAt
      exact (((hasDerivAt_const 0 (1 : ℂ)).sub ((hasDerivAt_const 0 (c : ℂ)).mul hdF)).congr_deriv
        (by ring)).deriv
    have hiter2 : iteratedDeriv 2 (fun z : ℂ ↦ F z - (c : ℂ)) 0 = iteratedDeriv 2 F 0 := by
      have h2 : deriv (fun z : ℂ ↦ F z - (c : ℂ)) =ᶠ[𝓝 0] deriv F := by
        filter_upwards [hmem] with z hz
        exact ((hF_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const _).deriv
      rw [iteratedDeriv_succ', h2.iteratedDeriv_eq 1, ← iteratedDeriv_succ']
    rw [hda, hiter2] at hd; linear_combination (2 : ℂ)⁻¹ * hd
  have hv_eq : (2 : ℂ)⁻¹ * iteratedDeriv 2 H 0 = (v : ℂ) := by
    rw [hu_eq, show deriv F 0 = ((deriv F 0).re : ℂ) from Complex.ext rfl him_F1,
      show iteratedDeriv 2 F 0 = ((iteratedDeriv 2 F 0).re : ℂ) from Complex.ext rfl him_F2]
      at hderiv2
    have hv_c : (2 : ℂ)⁻¹ * iteratedDeriv 2 H 0 =
        ((2 : ℂ)⁻¹ * ((iteratedDeriv 2 F 0).re : ℂ) +
          (c : ℂ) * ((deriv F 0).re : ℂ) * (u : ℂ)) / (1 - (c : ℂ) ^ 2) := by
      rw [eq_div_iff h1c2_C]; linear_combination hderiv2
    have hre2 : (2 : ℂ)⁻¹ * ((iteratedDeriv 2 F 0).re : ℂ) =
        ((((2 * k).factorial : ℂ)⁻¹ * iteratedDeriv (2 * k) f 0).re : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      exact congrArg (↑· : ℝ → ℂ) (by simpa using congrArg Complex.re hF2)
    rw [hv_c, hre2]; dsimp [v, u]; rw [hF1]; push_cast; field_simp [h1c2]
  rw [hu_eq, Complex.norm_real, Real.norm_eq_abs] at hu_norm
  rw [hv_eq, hu_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs] at hv_norm
  exact ⟨hu_norm, hv_norm⟩

private lemma taylorPS_coeff_re_eq {f : ℂ → ℂ} {n : ℕ} (him : (iteratedDeriv n f 0).im = 0) :
    PowerSeries.coeff n (taylorPS f) = (((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re : ℂ) := by
  dsimp [taylorPS]; rw [PowerSeries.coeff_mk]
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp [him]

private lemma smyth_first_diff_eq {c : ℝ} {f₁ f₂ : ℂ → ℂ} {Q_Z : PowerSeries ℤ} {k : ℕ}
    (hk : 1 ≤ k) (_hf₁_0 : f₁ 0 = (c : ℂ)) (hf₂_0 : f₂ 0 = (c : ℂ))
    (he0 : PowerSeries.coeff 0 Q_Z = 1) (he_lt : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j Q_Z = 0)
    (hps_rel : taylorPS f₁ = Q_Z.map (Int.castRingHom ℂ) * taylorPS f₂)
    (him1 : (iteratedDeriv k f₁ 0).im = 0) (him2 : (iteratedDeriv k f₂ 0).im = 0) :
    ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₁ 0).re -
      ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₂ 0).re =
        ((PowerSeries.coeff k Q_Z : ℤ) : ℝ) * c := by
  have hk_C := congrArg (PowerSeries.coeff k) hps_rel
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (Q_Z.map (Int.castRingHom ℂ)) * PowerSeries.coeff j (taylorPS f₂)),
    Finset.sum_range_succ] at hk_C
  have hhead : (∑ j ∈ Finset.range k, PowerSeries.coeff j (Q_Z.map (Int.castRingHom ℂ)) *
      PowerSeries.coeff (k - j) (taylorPS f₂)) = PowerSeries.coeff k (taylorPS f₂) := by
    nth_rw 1 [show k = (k - 1) + 1 by omega]; rw [Finset.sum_range_succ']
    have hrest : (∑ j ∈ Finset.range (k - 1), PowerSeries.coeff (j + 1)
        (Q_Z.map (Int.castRingHom ℂ)) * PowerSeries.coeff (k - (j + 1)) (taylorPS f₂)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [PowerSeries.coeff_map, eq_intCast,
          he_lt (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)]; simp
    rw [hrest, zero_add, Nat.sub_zero, PowerSeries.coeff_map, eq_intCast, he0, Int.cast_one,
      one_mul]
  rw [hhead, Nat.sub_self, PowerSeries.coeff_map, eq_intCast,
    show PowerSeries.coeff 0 (taylorPS f₂) = (c : ℂ) from by
      dsimp [taylorPS]; rw [PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_mul, iteratedDeriv_zero, hf₂_0],
    taylorPS_coeff_re_eq him1, taylorPS_coeff_re_eq him2] at hk_C
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_add] at hk_C
  have hk_re := Complex.ofReal_injective hk_C
  linarith [hk_re]

private lemma smyth_coeff_k_abs_eq_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc_cube : 1 < c ^ 3 + c ^ 2) {f₁ f₂ : ℂ → ℂ}
    (hf₁_diff : DifferentiableOn ℂ f₁ (ball 0 1)) (hf₂_diff : DifferentiableOn ℂ f₂ (ball 0 1))
    (hf₁_ball : ∀ z ∈ ball (0 : ℂ) 1, ‖f₁ z‖ ≤ 1) (hf₂_ball : ∀ z ∈ ball (0 : ℂ) 1, ‖f₂ z‖ ≤ 1)
    (hf₁_0 : f₁ 0 = (c : ℂ)) (hf₂_0 : f₂ 0 = (c : ℂ)) {Q_Z : PowerSeries ℤ} {k : ℕ} (hk : 1 ≤ k)
    (he0 : PowerSeries.coeff 0 Q_Z = 1) (he_lt : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j Q_Z = 0)
    (hek_ne : PowerSeries.coeff k Q_Z ≠ 0)
    (hps_rel : taylorPS f₁ = Q_Z.map (Int.castRingHom ℂ) * taylorPS f₂)
    (hf_real : ∀ i : ℕ, (iteratedDeriv i f₁ 0).im = 0 ∧ (iteratedDeriv i f₂ 0).im = 0) :
    PowerSeries.coeff k Q_Z = 1 ∨ PowerSeries.coeff k Q_Z = -1 := by
  have hu₁ := (smyth_avg_extract hc0 hc1 hf₁_diff hf₁_ball hf₁_0 (fun i ↦ (hf_real i).1) hk).1
  have hu₂ := (smyth_avg_extract hc0 hc1 hf₂_diff hf₂_ball hf₂_0 (fun i ↦ (hf_real i).2) hk).1
  have hk_rel := smyth_first_diff_eq hk hf₁_0 hf₂_0 he0 he_lt hps_rel (hf_real k).1 (hf_real k).2
  have hdiff : ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₁ 0).re / (1 - c ^ 2) -
      ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₂ 0).re / (1 - c ^ 2) =
      (c / (1 - c ^ 2)) * ((PowerSeries.coeff k Q_Z : ℤ) : ℝ) := by rw [← sub_div, hk_rel]; ring
  have hc_gt : 3 / 4 < c := by
    by_contra hle; push Not at hle
    have : c ^ 3 + c ^ 2 ≤ (3 / 4) ^ 3 + (3 / 4) ^ 2 := by nlinarith
    linarith
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hg_gt1 : 1 < c / (1 - c ^ 2) := (one_lt_div h1c2).mpr (by nlinarith)
  have h_abs : |((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₁ 0).re / (1 - c ^ 2) -
      ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₂ 0).re / (1 - c ^ 2)| ≤ 2 := by
    have := abs_sub (((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₁ 0).re / (1 - c ^ 2))
      (((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₂ 0).re / (1 - c ^ 2)); linarith [hu₁, hu₂]
  rw [hdiff, abs_mul, abs_of_pos (div_pos hc0 h1c2)] at h_abs
  have he_int : |PowerSeries.coeff k Q_Z| < 2 := by
    exact_mod_cast (by nlinarith [abs_nonneg ((PowerSeries.coeff k Q_Z : ℤ) : ℝ)] :
      |((PowerSeries.coeff k Q_Z : ℤ) : ℝ)| < 2)
  rw [abs_lt] at he_int; omega

private lemma smyth_caseOne_contradiction {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc_cube : 1 < c ^ 3 + c ^ 2) {f₁ f₂ : ℂ → ℂ}
    (hf₁_diff : DifferentiableOn ℂ f₁ (ball 0 1)) (hf₂_diff : DifferentiableOn ℂ f₂ (ball 0 1))
    (hf₁_ball : ∀ z ∈ ball (0 : ℂ) 1, ‖f₁ z‖ ≤ 1) (hf₂_ball : ∀ z ∈ ball (0 : ℂ) 1, ‖f₂ z‖ ≤ 1)
    (hf₁_0 : f₁ 0 = (c : ℂ)) (hf₂_0 : f₂ 0 = (c : ℂ)) {Q_Z : PowerSeries ℤ} {k : ℕ} (hk : 1 ≤ k)
    (he0 : PowerSeries.coeff 0 Q_Z = 1) (he_lt : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j Q_Z = 0)
    (hek : PowerSeries.coeff k Q_Z = -1)
    (he_mid : ∀ j, k < j → j < 2 * k → PowerSeries.coeff j Q_Z = 0)
    (hps_rel : taylorPS f₁ = Q_Z.map (Int.castRingHom ℂ) * taylorPS f₂)
    (hf_real : ∀ i : ℕ, (iteratedDeriv i f₁ 0).im = 0 ∧ (iteratedDeriv i f₂ 0).im = 0) :
    False := by
  obtain ⟨hu₁, hv₁⟩ := smyth_avg_extract hc0 hc1 hf₁_diff hf₁_ball hf₁_0 (fun i ↦ (hf_real i).1) hk
  obtain ⟨hu₂, hv₂⟩ := smyth_avg_extract hc0 hc1 hf₂_diff hf₂_ball hf₂_0 (fun i ↦ (hf_real i).2) hk
  let a_k : ℝ := ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₁ 0).re
  let b_k : ℝ := ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f₂ 0).re
  let a_2k : ℝ := (((2 * k).factorial : ℂ)⁻¹ * iteratedDeriv (2 * k) f₁ 0).re
  let b_2k : ℝ := (((2 * k).factorial : ℂ)⁻¹ * iteratedDeriv (2 * k) f₂ 0).re
  have hk_rel := smyth_first_diff_eq hk hf₁_0 hf₂_0 he0 he_lt hps_rel (hf_real k).1 (hf_real k).2
  rw [hek, Int.cast_neg, Int.cast_one, neg_one_mul] at hk_rel
  have h2k_rel : a_2k - b_2k = -b_k + c * ((PowerSeries.coeff (2 * k) Q_Z : ℤ) : ℝ) := by
    have h2k_C := congrArg (PowerSeries.coeff (2 * k)) hps_rel
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (Q_Z.map (Int.castRingHom ℂ)) * PowerSeries.coeff j (taylorPS f₂)),
      Finset.sum_range_succ] at h2k_C
    have hsum_2k : (∑ j ∈ Finset.range (2 * k), PowerSeries.coeff j
        (Q_Z.map (Int.castRingHom ℂ)) * PowerSeries.coeff (2 * k - j) (taylorPS f₂)) =
        PowerSeries.coeff (2 * k) (taylorPS f₂) - PowerSeries.coeff k (taylorPS f₂) := by
      nth_rw 1 [show 2 * k = (2 * k - 1) + 1 by omega]; rw [Finset.sum_range_succ']
      have hsingle : (∑ j ∈ Finset.range (2 * k - 1), PowerSeries.coeff (j + 1)
          (Q_Z.map (Int.castRingHom ℂ)) * PowerSeries.coeff (2 * k - (j + 1)) (taylorPS f₂)) =
          PowerSeries.coeff k (Q_Z.map (Int.castRingHom ℂ)) *
            PowerSeries.coeff (2 * k - k) (taylorPS f₂) := by
        have hk_eq : (k - 1) + 1 = k := by omega
        rw [show PowerSeries.coeff k (Q_Z.map (Int.castRingHom ℂ)) *
            PowerSeries.coeff (2 * k - k) (taylorPS f₂) =
            PowerSeries.coeff ((k - 1) + 1) (Q_Z.map (Int.castRingHom ℂ)) *
              PowerSeries.coeff (2 * k - ((k - 1) + 1)) (taylorPS f₂) by rw [hk_eq]]
        refine Finset.sum_eq_single (k - 1) (fun j hj hne ↦ ?_) (fun hmem ↦ by
          exfalso; exact hmem (Finset.mem_range.mpr (by omega)))
        have hj_lt : j + 1 < 2 * k := by have := Finset.mem_range.mp hj; omega
        rw [PowerSeries.coeff_map, eq_intCast]
        rcases lt_or_gt_of_ne (by omega : j + 1 ≠ k) with hlt | hgt
        · rw [he_lt (j + 1) (by omega) hlt]; simp
        · rw [he_mid (j + 1) hgt hj_lt]; simp
      rw [hsingle, Nat.sub_zero, PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast,
        eq_intCast, he0, hek, show 2 * k - k = k by omega]; simp [sub_eq_add_neg, add_comm]
    rw [hsum_2k, Nat.sub_self, PowerSeries.coeff_map, eq_intCast,
      show PowerSeries.coeff 0 (taylorPS f₂) = (c : ℂ) from by
        dsimp [taylorPS]; rw [PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one,
          one_mul, iteratedDeriv_zero, hf₂_0],
      taylorPS_coeff_re_eq (hf_real (2 * k)).1, taylorPS_coeff_re_eq (hf_real (2 * k)).2,
      taylorPS_coeff_re_eq (hf_real k).2] at h2k_C
    rw [← Complex.ofReal_sub, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_add] at h2k_C
    have hre := Complex.ofReal_injective h2k_C
    dsimp [a_2k, b_2k, b_k]; linarith [hre]
  exact PaperLib.NumberTheory.MahlerMeasure.smythCaseOne_schur_contradiction
    hc0 hc1 hc_cube hu₁ hu₂ hv₁ hv₂
    (by rw [← sub_div, hk_rel]; ring)
    (by rw [show (a_2k / (1 - c ^ 2) + c * (a_k / (1 - c ^ 2)) ^ 2) -
          (b_2k / (1 - c ^ 2) + c * (b_k / (1 - c ^ 2)) ^ 2) = (a_2k - b_2k) / (1 - c ^ 2) +
            c * ((a_k / (1 - c ^ 2)) ^ 2 - (b_k / (1 - c ^ 2)) ^ 2) from by ring, h2k_rel]; ring)

private lemma smyth_taylor_rel_of_poly {Q : ℤ[X]}
    (hQ : Q ≠ 0) (hQ0 : Q.coeff 0 ≠ 0) (hQ_nonrec : ¬ IsReciprocalPoly Q)
    (hQ_lc : |Q.leadingCoeff| = 1) (hQ_c0 : |Q.coeff 0| = 1) :
    let M : ℝ := (Q.map (Int.castRingHom ℂ)).mahlerMeasure; let c : ℝ := M⁻¹
    ∃ (R₀ : ℝ) (f₁ f₂ : ℂ → ℂ) (Q_Z : PowerSeries ℤ), 1 < R₀ ∧
      DifferentiableOn ℂ f₁ (ball 0 R₀) ∧ DifferentiableOn ℂ f₂ (ball 0 R₀) ∧
      f₁ 0 = (c : ℂ) ∧ f₂ 0 = (c : ℂ) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖f₁ z‖ ≤ 1 ∧ ‖f₂ z‖ ≤ 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, ‖f₁ z‖ = 1 ∧ ‖f₂ z‖ = 1) ∧
      (∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R₀ → (f₁ x).im = 0 ∧ (f₂ x).im = 0) ∧
      (∀ z ∈ ball (0 : ℂ) R₀, f₁ z * (Q.reverse.map (Int.castRingHom ℂ)).eval z =
        (((Q.coeff 0 * Q.leadingCoeff : ℤ) : ℂ) * (Q.map (Int.castRingHom ℂ)).eval z) * f₂ z) ∧
      PowerSeries.coeff 0 Q_Z = 1 ∧ Q_Z * (Q.reverse : PowerSeries ℤ) =
        ((Q.coeff 0 * Q.leadingCoeff : ℤ) : PowerSeries ℤ) * (Q : PowerSeries ℤ) ∧
      (∃ n : ℕ, 1 ≤ n ∧ PowerSeries.coeff n Q_Z ≠ 0) ∧
      taylorPS f₁ = Q_Z.map (Int.castRingHom ℂ) * taylorPS f₂ := by
  obtain ⟨R₀, f₁, f₂, hR₀, hf₁_diff, hf₂_diff, hf₁_0, hf₂_0, hf_ball, hf_sph, hf_real, hpoly_rel⟩ :=
    smyth_blaschke_functions hQ hQ0 hQ_lc hQ_c0
  have hq_sq : Q.leadingCoeff * Q.leadingCoeff = 1 := by
    rcases abs_eq (zero_le_one' ℤ) |>.mp hQ_lc with h | h <;> rw [h] <;> norm_num
  let u_ad : ℤˣ := ⟨Q.leadingCoeff, Q.leadingCoeff, hq_sq, hq_sq⟩
  have hu_cc : PowerSeries.constantCoeff (Q.reverse : PowerSeries ℤ) = ↑u_ad := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse]
  let s0 : ℤ := Q.coeff 0 * Q.leadingCoeff
  let invQ := PowerSeries.invOfUnit (Q.reverse : PowerSeries ℤ) u_ad
  let Q_Z : PowerSeries ℤ := ((s0 : PowerSeries ℤ) * (Q : PowerSeries ℤ)) * invQ
  have hc_Z0 : PowerSeries.coeff 0 Q_Z = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp [Q_Z, invQ]
    rw [map_mul, map_mul, PowerSeries.constantCoeff_invOfUnit, Polynomial.constantCoeff_coe,
      map_intCast]
    have hq0_sq : Q.coeff 0 * Q.coeff 0 = 1 := by
      rcases abs_eq (zero_le_one' ℤ) |>.mp hQ_c0 with h | h <;> rw [h] <;> norm_num
    change (s0 * Q.coeff 0) * Q.leadingCoeff = 1; dsimp [s0]
    linear_combination Q.leadingCoeff ^ 2 * hq0_sq + hq_sq
  have hQ_inv_mul : Q_Z * (Q.reverse : PowerSeries ℤ) =
    (s0 : PowerSeries ℤ) * (Q : PowerSeries ℤ) := by
    dsimp [Q_Z, invQ]; rw [mul_assoc, PowerSeries.invOfUnit_mul _ u_ad hu_cc, mul_one]
  have hQ_nz : ∃ n : ℕ, 1 ≤ n ∧ PowerSeries.coeff n Q_Z ≠ 0 := by
    by_contra hall; push Not at hall
    have hQ1 : Q_Z = 1 := by
      ext n; rcases eq_or_ne n 0 with rfl | hn
      · simpa using hc_Z0
      · simp [hall n (Nat.pos_of_ne_zero hn), hn]
    rw [hQ1, one_mul] at hQ_inv_mul
    have hpoly : Q.reverse = C s0 * Q := by
      ext n; have h := congrArg (PowerSeries.coeff n) hQ_inv_mul
      rw [← map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) s0, PowerSeries.coeff_C_mul,
        Polynomial.coeff_coe, Polynomial.coeff_coe] at h
      simpa [Polynomial.coeff_C_mul] using h
    have hs0_cases : s0 = 1 ∨ s0 = -1 := by
      rcases abs_eq (zero_le_one' ℤ) |>.mp hQ_c0 with h1 | h1 <;>
        rcases abs_eq (zero_le_one' ℤ) |>.mp hQ_lc with h2 | h2 <;> simp [s0, h1, h2]
    rcases hs0_cases with h | h <;> rw [h] at hpoly
    · exact hQ_nonrec (Or.inl (by simpa using hpoly))
    · exact hQ_nonrec (Or.inr (by simpa using hpoly))
  have hps_rel : taylorPS f₁ = Q_Z.map (Int.castRingHom ℂ) * taylorPS f₂ := by
    have heq_t : taylorPS (fun z ↦ f₁ z * (Q.reverse.map (Int.castRingHom ℂ)).eval z) =
        taylorPS (fun z ↦ ((s0 : ℂ) * (Q.map (Int.castRingHom ℂ)).eval z) * f₂ z) := by
      ext n; dsimp [taylorPS]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]; congr 1
      exact (Set.EqOn.iteratedDeriv_of_isOpen hpoly_rel isOpen_ball n) (mem_ball_self (by linarith))
    have hL : taylorPS (fun z ↦ f₁ z * (Q.reverse.map (Int.castRingHom ℂ)).eval z) =
        taylorPS f₁ * (Q.reverse : PowerSeries ℤ).map (Int.castRingHom ℂ) := by
      rw [smyth_taylor_series_mul (by linarith) hf₁_diff
          (Polynomial.differentiable (Q.reverse.map (Int.castRingHom ℂ))).differentiableOn,
        smyth_poly_taylorPS, Polynomial.polynomial_map_coe]
    have hR : taylorPS (fun z ↦ ((s0 : ℂ) * (Q.map (Int.castRingHom ℂ)).eval z) * f₂ z) =
        (((s0 : PowerSeries ℤ) * (Q : PowerSeries ℤ)).map (Int.castRingHom ℂ)) * taylorPS f₂ := by
      have hdQ : DifferentiableOn ℂ (fun z ↦ (s0 : ℂ) * (Q.map (Int.castRingHom ℂ)).eval z)
          (ball 0 R₀) :=
        ((differentiable_const _).mul (Polynomial.differentiable _)).differentiableOn
      rw [smyth_taylor_series_mul (by linarith) hdQ hf₂_diff, taylorPS_const_mul,
        smyth_poly_taylorPS, Polynomial.polynomial_map_coe]
      congr 1; ext n
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_map, PowerSeries.coeff_map, smul_eq_mul,
        ← map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) s0, PowerSeries.coeff_C_mul,
        map_mul, map_intCast]
    rw [hL, hR] at heq_t
    have hinv_map : (Q.reverse : PowerSeries ℤ).map (Int.castRingHom ℂ) *
        invQ.map (Int.castRingHom ℂ) = 1 := by
      rw [← map_mul]; dsimp [invQ]; rw [PowerSeries.mul_invOfUnit _ u_ad hu_cc, map_one]
    rw [← mul_one (taylorPS f₁), ← hinv_map, ← mul_assoc, heq_t, mul_right_comm]
    simp only [Q_Z, map_mul]
  exact ⟨R₀, f₁, f₂, Q_Z, hR₀, hf₁_diff, hf₂_diff, hf₁_0, hf₂_0, hf_ball, hf_sph, hf_real,
    hpoly_rel, hc_Z0, hQ_inv_mul, hQ_nz, hps_rel⟩

private lemma smyth_caseTwo_from_neg {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc_cube : 1 < c ^ 3 + c ^ 2) {k : ℕ} (hk : 1 ≤ k) (Q : ℤ[X]) (hQ_lc : |Q.leadingCoeff| = 1)
    (R₀' : ℝ) (g₁ g₂ : ℂ → ℂ) (QZ' : PowerSeries ℤ) (hR₀' : 1 < R₀')
    (hg₁_d : DifferentiableOn ℂ g₁ (ball 0 R₀')) (hg₂_d : DifferentiableOn ℂ g₂ (ball 0 R₀'))
    (hg₁_0 : g₁ 0 = (c : ℂ)) (hg₂_0 : g₂ 0 = (c : ℂ))
    (hg_ball : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1 ∧ ‖g₂ z‖ ≤ 1)
    (hg_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖g₁ z‖ = 1 ∧ ‖g₂ z‖ = 1)
    (hg_real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R₀' → (g₁ x).im = 0 ∧ (g₂ x).im = 0)
    (hQ_rel : ∀ z ∈ ball (0 : ℂ) R₀', g₁ z * (Q.reverse.map (Int.castRingHom ℂ)).eval z =
      (((Q.coeff 0 * Q.leadingCoeff : ℤ) : ℂ) * (Q.map (Int.castRingHom ℂ)).eval z) * g₂ z)
    (hZ0 : PowerSeries.coeff 0 QZ' = 1)
    (hZ_mul : QZ' * (Q.reverse : PowerSeries ℤ) =
      ((Q.coeff 0 * Q.leadingCoeff : ℤ) : PowerSeries ℤ) * (Q : PowerSeries ℤ))
    (hZ_lt : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j QZ' = 0) (hZk : PowerSeries.coeff k QZ' = -1)
    (hg_ps : taylorPS g₁ = QZ'.map (Int.castRingHom ℂ) * taylorPS g₂) :
    0 < c ∧ c < 1 ∧ 1 < c ^ 3 + c ^ 2 ∧
    ∃ (r₁ : ℝ) (φ₁ φ₂ : ℂ → ℂ) (k' l : ℕ) (e : ℕ → ℤ),
      1 < r₁ ∧ 1 ≤ k' ∧ k' < l ∧ l < 2 * k' ∧
      DifferentiableOn ℂ φ₁ (ball 0 r₁) ∧ DifferentiableOn ℂ φ₂ (ball 0 r₁) ∧
      φ₁ 0 = 0 ∧ φ₂ 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖φ₁ z‖ ≤ 1 ∧ ‖φ₂ z‖ ≤ 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, ‖φ₁ z‖ = 1 ∧ ‖φ₂ z‖ = 1) ∧
      (∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r₁ → (φ₁ x).im = 0 ∧ (φ₂ x).im = 0) ∧
      (∀ i : ℕ, (iteratedDeriv i φ₁ 0).im = 0 ∧ (iteratedDeriv i φ₂ 0).im = 0) ∧
      e 0 = 1 ∧ (∀ j, 1 ≤ j → j < k' → e j = 0) ∧ e k' = -1 ∧
      (∀ j, k' < j → j < l → e j = 0) ∧ e l ≠ 0 ∧
      ((1 - c ^ 2 : ℂ) • (taylorPS φ₁ - taylorPS φ₂)) =
        ((PowerSeries.mk e).map (Int.castRingHom ℂ) - 1) *
          (1 + (c : ℂ) • taylorPS φ₁) * (PowerSeries.C (c : ℂ) + taylorPS φ₂) := by
  have hg_im : ∀ i : ℕ, (iteratedDeriv i g₁ 0).im = 0 ∧ (iteratedDeriv i g₂ 0).im = 0 := fun i ↦
    ⟨smyth_taylor_im_zero hR₀' hg₁_d (fun x hx ↦ (hg_real x hx).1) i,
     smyth_taylor_im_zero hR₀' hg₂_d (fun x hx ↦ (hg_real x hx).2) i⟩
  have hex_mid : ∃ j, k < j ∧ j < 2 * k ∧ PowerSeries.coeff j QZ' ≠ 0 := by
    by_contra hno; push Not at hno
    exact smyth_caseOne_contradiction hc0 hc1 hc_cube (hg₁_d.mono (ball_subset_ball hR₀'.le))
      (hg₂_d.mono (ball_subset_ball hR₀'.le))
      (fun z hz ↦ (hg_ball z (ball_subset_closedBall hz)).1)
      (fun z hz ↦ (hg_ball z (ball_subset_closedBall hz)).2) hg₁_0 hg₂_0 hk hZ0 hZ_lt
      hZk (fun j h1 h2 ↦ hno j h1 h2) hg_ps hg_im
  let l := Nat.find hex_mid; have hl_spec := Nat.find_spec hex_mid
  have hl_min : ∀ j, k < j → j < l → PowerSeries.coeff j QZ' = 0 := fun j hkj hjl ↦ by
    by_contra hne; exact absurd ⟨hkj, hjl.trans hl_spec.2.1, hne⟩ (Nat.find_min hex_mid hjl)
  obtain ⟨r₁a, hr₁a_gt, hr₁a_le, hφ₁_d, hφ₁_0, hφ₁_b, hφ₁_s, hφ₁_r, hden₁⟩ :=
    smyth_mobius_holomorphic hR₀' hc0 hc1 hg₁_d hg₁_0 (fun z hz ↦ (hg_ball z hz).1)
      (fun z hz ↦ (hg_sph z hz).1) (fun x hx ↦ (hg_real x hx).1)
  obtain ⟨r₁b, hr₁b_gt, _, hφ₂_d, hφ₂_0, hφ₂_b, hφ₂_s, hφ₂_r, hden₂⟩ :=
    smyth_mobius_holomorphic hR₀' hc0 hc1 hg₂_d hg₂_0 (fun z hz ↦ (hg_ball z hz).2)
      (fun z hz ↦ (hg_sph z hz).2) (fun x hx ↦ (hg_real x hx).2)
  let r₁ := min r₁a r₁b
  have hr₁_gt : 1 < r₁ := lt_min hr₁a_gt hr₁b_gt
  have hr₁_le : r₁ ≤ R₀' := (min_le_left _ _).trans hr₁a_le
  let φ₁ : ℂ → ℂ := fun z ↦ (g₁ z - (c : ℂ)) / (1 - (c : ℂ) * g₁ z)
  let φ₂ : ℂ → ℂ := fun z ↦ (g₂ z - (c : ℂ)) / (1 - (c : ℂ) * g₂ z)
  have hφ₁_d' : DifferentiableOn ℂ φ₁ (ball 0 r₁) := hφ₁_d.mono (ball_subset_ball (min_le_left _ _))
  have hφ₂_d' : DifferentiableOn ℂ φ₂ (ball 0 r₁) :=
    hφ₂_d.mono (ball_subset_ball (min_le_right _ _))
  have hφ₁_r' : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r₁ → (φ₁ x).im = 0 := fun x hx ↦
    hφ₁_r x (ball_subset_ball (min_le_left _ _) hx)
  have hφ₂_r' : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r₁ → (φ₂ x).im = 0 := fun x hx ↦
    hφ₂_r x (ball_subset_ball (min_le_right _ _) hx)
  have hφ_im : ∀ i : ℕ, (iteratedDeriv i φ₁ 0).im = 0 ∧ (iteratedDeriv i φ₂ 0).im = 0 := fun i ↦
    ⟨smyth_taylor_im_zero hr₁_gt hφ₁_d' hφ₁_r' i, smyth_taylor_im_zero hr₁_gt hφ₂_d' hφ₂_r' i⟩
  have hid_ball : ∀ z ∈ ball (0 : ℂ) r₁,
      ((1 - c ^ 2 : ℂ) * (φ₁ z - φ₂ z)) * (Q.reverse.map (Int.castRingHom ℂ)).eval z =
        (((Q.coeff 0 * Q.leadingCoeff : ℤ) : ℂ) * (Q.map (Int.castRingHom ℂ)).eval z -
          (Q.reverse.map (Int.castRingHom ℂ)).eval z) *
          ((1 + (c : ℂ) * φ₁ z) * ((c : ℂ) + φ₂ z)) := fun z hz ↦ by
    have hd1 : 1 - (c : ℂ) * g₁ z ≠ 0 := hden₁ z (ball_subset_ball (min_le_left _ _) hz)
    have hd2 : 1 - (c : ℂ) * g₂ z ≠ 0 := hden₂ z (ball_subset_ball (min_le_right _ _) hz)
    have hrel := hQ_rel z (ball_subset_ball hr₁_le hz)
    dsimp [φ₁, φ₂]; field_simp [hd1, hd2]; linear_combination (1 - (c : ℂ) ^ 2) ^ 2 * hrel
  have hps_ball : ((1 - c ^ 2 : ℂ) • (taylorPS φ₁ - taylorPS φ₂)) *
        (Q.reverse : PowerSeries ℤ).map (Int.castRingHom ℂ) =
      ((((Q.coeff 0 * Q.leadingCoeff : ℤ) : PowerSeries ℤ) * (Q : PowerSeries ℤ) -
          (Q.reverse : PowerSeries ℤ)).map (Int.castRingHom ℂ)) *
        ((1 + (c : ℂ) • taylorPS φ₁) * (PowerSeries.C (c : ℂ) + taylorPS φ₂)) := by
    have hr₁_pos : 0 < r₁ := by positivity
    have heq_t : taylorPS (fun z ↦ ((1 - c ^ 2 : ℂ) * (φ₁ z - φ₂ z)) *
          (Q.reverse.map (Int.castRingHom ℂ)).eval z) =
        taylorPS (fun z ↦ (((Q.coeff 0 * Q.leadingCoeff : ℤ) : ℂ) *
            (Q.map (Int.castRingHom ℂ)).eval z - (Q.reverse.map (Int.castRingHom ℂ)).eval z) *
            ((1 + (c : ℂ) * φ₁ z) * ((c : ℂ) + φ₂ z))) := by
      ext n; dsimp [taylorPS]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]; congr 1
      exact (Set.EqOn.iteratedDeriv_of_isOpen hid_ball isOpen_ball n) (mem_ball_self hr₁_pos)
    have hd_L1 : DifferentiableOn ℂ (fun z ↦ (1 - c ^ 2 : ℂ) * (φ₁ z - φ₂ z)) (ball 0 r₁) :=
      (differentiableOn_const _).mul (hφ₁_d'.sub hφ₂_d')
    have hd_1c : DifferentiableOn ℂ (fun z ↦ 1 + (c : ℂ) * φ₁ z) (ball 0 r₁) :=
      (differentiableOn_const _).add ((differentiableOn_const _).mul hφ₁_d')
    have hd_c2 : DifferentiableOn ℂ (fun z ↦ (c : ℂ) + φ₂ z) (ball 0 r₁) :=
      (differentiableOn_const _).add hφ₂_d'
    let pC : ℂ[X] := C ((Q.coeff 0 * Q.leadingCoeff : ℤ) : ℂ) * Q.map (Int.castRingHom ℂ) -
      Q.reverse.map (Int.castRingHom ℂ)
    have hrhs_eval : (fun z ↦ (((Q.coeff 0 * Q.leadingCoeff : ℤ) : ℂ) *
        (Q.map (Int.castRingHom ℂ)).eval z - (Q.reverse.map (Int.castRingHom ℂ)).eval z) *
          ((1 + (c : ℂ) * φ₁ z) * ((c : ℂ) + φ₂ z))) =
        fun z ↦ pC.eval z * ((1 + (c : ℂ) * φ₁ z) * ((c : ℂ) + φ₂ z)) := by ext z; simp [pC]
    have ht_Q : taylorPS (fun z ↦ pC.eval z) =
        (((Q.coeff 0 * Q.leadingCoeff : ℤ) : PowerSeries ℤ) * (Q : PowerSeries ℤ) -
          (Q.reverse : PowerSeries ℤ)).map (Int.castRingHom ℂ) := by
      rw [smyth_poly_taylorPS]; ext n
      rw [Polynomial.coeff_coe, PowerSeries.coeff_map, map_sub,
        ← map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) (Q.coeff 0 * Q.leadingCoeff),
        PowerSeries.coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_coe]
      dsimp [pC]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
        eq_intCast, eq_intCast, Int.cast_sub, Int.cast_mul]; push_cast; rfl
    have hd_cφ₁ : DifferentiableOn ℂ (fun z ↦ (c : ℂ) * φ₁ z) (ball 0 r₁) := fun z hz ↦
      ((differentiableAt_const _).mul
        (hφ₁_d'.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
    have hd_12 : DifferentiableOn ℂ (fun z ↦ (1 + (c : ℂ) * φ₁ z) * ((c : ℂ) + φ₂ z))
        (ball 0 r₁) := fun z hz ↦
      ((hd_1c.differentiableAt (isOpen_ball.mem_nhds hz)).mul
        (hd_c2.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
    have h_prod12 : taylorPS (fun z ↦ (1 + (c : ℂ) * φ₁ z) * ((c : ℂ) + φ₂ z)) =
        (1 + (c : ℂ) • taylorPS φ₁) * (PowerSeries.C (c : ℂ) + taylorPS φ₂) := by
      rw [smyth_taylor_series_mul hr₁_pos hd_1c hd_c2,
        taylorPS_add hr₁_pos (differentiableOn_const (1 : ℂ)) hd_cφ₁, taylorPS_const, map_one,
        taylorPS_const_mul, taylorPS_add hr₁_pos (differentiableOn_const (c : ℂ)) hφ₂_d',
        taylorPS_const]
    have h_lhs : taylorPS (fun z ↦ ((1 - c ^ 2 : ℂ) * (φ₁ z - φ₂ z)) *
          (Q.reverse.map (Int.castRingHom ℂ)).eval z) =
        ((1 - c ^ 2 : ℂ) • (taylorPS φ₁ - taylorPS φ₂)) *
          (Q.reverse : PowerSeries ℤ).map (Int.castRingHom ℂ) := by
      rw [smyth_taylor_series_mul hr₁_pos hd_L1
          (Polynomial.differentiable (Q.reverse.map (Int.castRingHom ℂ))).differentiableOn,
        taylorPS_const_mul, taylorPS_sub hr₁_pos hφ₁_d' hφ₂_d', smyth_poly_taylorPS,
        Polynomial.polynomial_map_coe]
    have h_rhs : taylorPS (fun z ↦ pC.eval z * ((1 + (c : ℂ) * φ₁ z) * ((c : ℂ) + φ₂ z))) =
        ((((Q.coeff 0 * Q.leadingCoeff : ℤ) : PowerSeries ℤ) * (Q : PowerSeries ℤ) -
            (Q.reverse : PowerSeries ℤ)).map (Int.castRingHom ℂ)) *
          ((1 + (c : ℂ) • taylorPS φ₁) * (PowerSeries.C (c : ℂ) + taylorPS φ₂)) := by
      rw [smyth_taylor_series_mul hr₁_pos (Polynomial.differentiable pC).differentiableOn hd_12,
        ht_Q, h_prod12]
    rw [← h_lhs, ← h_rhs, heq_t, hrhs_eval]
  have hq_sq : Q.leadingCoeff * Q.leadingCoeff = 1 := by
    rcases abs_eq (zero_le_one' ℤ) |>.mp hQ_lc with h | h <;> rw [h] <;> norm_num
  let u_ad : ℤˣ := ⟨Q.leadingCoeff, Q.leadingCoeff, hq_sq, hq_sq⟩
  let invQ := PowerSeries.invOfUnit (Q.reverse : PowerSeries ℤ) u_ad
  have hu_cc : PowerSeries.constantCoeff (Q.reverse : PowerSeries ℤ) = ↑u_ad := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse]
  have hinv_map : (Q.reverse : PowerSeries ℤ).map (Int.castRingHom ℂ) *
      invQ.map (Int.castRingHom ℂ) = 1 := by
    rw [← map_mul]; dsimp [invQ]; rw [PowerSeries.mul_invOfUnit _ u_ad hu_cc, map_one]
  have hmul_inv := congrArg (· * invQ.map (Int.castRingHom ℂ)) hps_ball
  rw [mul_assoc, hinv_map, mul_one] at hmul_inv
  have hps_final : ((1 - c ^ 2 : ℂ) • (taylorPS φ₁ - taylorPS φ₂)) =
      ((PowerSeries.mk fun n ↦ PowerSeries.coeff n QZ').map (Int.castRingHom ℂ) - 1) *
        (1 + (c : ℂ) • taylorPS φ₁) * (PowerSeries.C (c : ℂ) + taylorPS φ₂) := by
    rw [hmul_inv, mul_right_comm, ← map_mul, sub_mul, ← hZ_mul, mul_assoc,
      PowerSeries.mul_invOfUnit _ u_ad hu_cc, mul_one, show (PowerSeries.mk fun n ↦
        PowerSeries.coeff n QZ') = QZ' from by ext n; simp, map_sub, map_one]; ring
  exact ⟨hc0, hc1, hc_cube, r₁, φ₁, φ₂, k, l, (fun n ↦ PowerSeries.coeff n QZ'), hr₁_gt, hk,
    hl_spec.1, hl_spec.2.1, hφ₁_d', hφ₂_d', hφ₁_0, hφ₂_0, fun z hz ↦ ⟨hφ₁_b z hz, hφ₂_b z hz⟩,
    fun z hz ↦ ⟨hφ₁_s z hz, hφ₂_s z hz⟩, fun x hx ↦ ⟨hφ₁_r' x hx, hφ₂_r' x hx⟩, hφ_im, hZ0, hZ_lt,
    hZk, hl_min, hl_spec.2.2, hps_final⟩

/-- **Blaschke-ratio reduction for Smyth's lower bound**: if `P : ℤ[X]` is nonreciprocal with
`P ≠ 0`, `P.coeff 0 ≠ 0`, `M(P) < 2`, and `1 < c^3 + c^2` for `c = M(P)⁻¹`, then Case 1 is ruled
out via `smythCaseOne_schur_contradiction`, leaving the Case-2 Möbius holomorphic functions `φ₁, φ₂`
and gap indices `1 ≤ k < l < 2 * k`. -/
theorem smyth_blaschke_caseTwo_reduction {P : ℤ[X]}
    (hP : P ≠ 0) (hP0 : P.coeff 0 ≠ 0) (hnonrec : ¬ IsReciprocalPoly P)
    (hM_lt : (P.map (Int.castRingHom ℂ)).mahlerMeasure < 2)
    (hc_cube : let c := ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹; 1 < c ^ 3 + c ^ 2) :
    let c := ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹
    0 < c ∧ c < 1 ∧ 1 < c ^ 3 + c ^ 2 ∧
    ∃ (r₁ : ℝ) (φ₁ φ₂ : ℂ → ℂ) (k l : ℕ) (e : ℕ → ℤ),
      1 < r₁ ∧ 1 ≤ k ∧ k < l ∧ l < 2 * k ∧
      DifferentiableOn ℂ φ₁ (ball 0 r₁) ∧ DifferentiableOn ℂ φ₂ (ball 0 r₁) ∧
      φ₁ 0 = 0 ∧ φ₂ 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖φ₁ z‖ ≤ 1 ∧ ‖φ₂ z‖ ≤ 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, ‖φ₁ z‖ = 1 ∧ ‖φ₂ z‖ = 1) ∧
      (∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r₁ → (φ₁ x).im = 0 ∧ (φ₂ x).im = 0) ∧
      (∀ i : ℕ, (iteratedDeriv i φ₁ 0).im = 0 ∧ (iteratedDeriv i φ₂ 0).im = 0) ∧
      e 0 = 1 ∧ (∀ j, 1 ≤ j → j < k → e j = 0) ∧ e k = -1 ∧
      (∀ j, k < j → j < l → e j = 0) ∧ e l ≠ 0 ∧
      ((1 - c ^ 2 : ℂ) •
          ((PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₁ 0) -
            (PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₂ 0))) =
        ((PowerSeries.mk e).map (Int.castRingHom ℂ) - 1) *
          (1 + (c : ℂ) • (PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₁ 0)) *
          (PowerSeries.C (c : ℂ) +
            (PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₂ 0)) := by
  classical
  intro c
  have hM_ge1 : 1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero hP
  have hM_ne1 : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≠ 1 := fun h1 ↦
    hnonrec (isReciprocalPoly_of_mahlerMeasure_eq_one hP hP0 h1)
  have hc0 : 0 < c := inv_pos.mpr (by linarith)
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ (lt_of_le_of_ne hM_ge1 (Ne.symm hM_ne1))
  obtain ⟨hlc, hc0_abs⟩ := smyth_unit_leading_and_const hP hP0 hM_lt
  obtain ⟨R₀, f₁, f₂, Q_Z, hR₀, hf₁_diff, hf₂_diff, hf₁_0, hf₂_0, hf_ball, hf_sph, hf_real,
      hpoly_rel, he0, hQ_inv_mul, hQ_nz, hps_rel⟩ :=
    smyth_taylor_rel_of_poly hP hP0 hnonrec hlc hc0_abs
  let k := Nat.find hQ_nz; have hk_spec := Nat.find_spec hQ_nz
  have hk_min : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j Q_Z = 0 := fun j hj1 hjk ↦ by
    by_contra hne; exact absurd ⟨hj1, hne⟩ (Nat.find_min hQ_nz hjk)
  have hf_im : ∀ i : ℕ, (iteratedDeriv i f₁ 0).im = 0 ∧ (iteratedDeriv i f₂ 0).im = 0 := fun i ↦
    ⟨smyth_taylor_im_zero hR₀ hf₁_diff (fun x hx ↦ (hf_real x hx).1) i,
     smyth_taylor_im_zero hR₀ hf₂_diff (fun x hx ↦ (hf_real x hx).2) i⟩
  have hsub : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) R₀ := ball_subset_ball hR₀.le
  rcases smyth_coeff_k_abs_eq_one hc0 hc1 hc_cube (hf₁_diff.mono hsub) (hf₂_diff.mono hsub)
      (fun z hz ↦ (hf_ball z (ball_subset_closedBall hz)).1)
      (fun z hz ↦ (hf_ball z (ball_subset_closedBall hz)).2) hf₁_0 hf₂_0 hk_spec.1 he0 hk_min
      hk_spec.2 hps_rel hf_im with hek_pos | hek_neg
  · let P' := P.reverse
    have hP'_ne : P' ≠ 0 := mt Polynomial.reverse_eq_zero.mp hP
    have hP'_c0 : P'.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_reverse]; exact Polynomial.leadingCoeff_ne_zero.mpr hP
    have hP'_rev : P'.reverse = P := by
      rw [show P' = P.reverse from rfl, Polynomial.reverse, Polynomial.reverse_natDegree,
        Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0), Nat.sub_zero, Polynomial.reverse,
        Polynomial.reflect_reflect]
    have hP'_nr : ¬ IsReciprocalPoly P' := by
      rintro (h1 | h2)
      · exact hnonrec (Or.inl (h1.symm.trans hP'_rev))
      · exact hnonrec (Or.inr (by rw [show P = -P' by rw [← hP'_rev, h2], Polynomial.reverse_neg,
          h2, neg_neg]))
    have hP'_lc : |P'.leadingCoeff| = 1 := by
      simpa [P', Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
        Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0)] using hc0_abs
    have hP'_c0_abs : |P'.coeff 0| = 1 := by simpa [P', Polynomial.coeff_zero_reverse] using hlc
    obtain ⟨R₀', f₁', f₂', Q_Z', hR₀', hf₁_d', hf₂_d', hf₁_0', hf₂_0', hf_b', hf_s', hf_r',
        hrel', he0', hQ_inv_mul', _, hps'⟩ :=
      smyth_taylor_rel_of_poly hP'_ne hP'_c0 hP'_nr hP'_lc hP'_c0_abs
    rw [show ((P'.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ = c from by rw [mahlerMeasure_reverse]]
      at hf₁_0' hf₂_0'
    have hprod_one : Q_Z' * Q_Z = 1 := by
      have h_mul1 : Q_Z' * (P : PowerSeries ℤ) =
          ((P.coeff 0 * P.leadingCoeff : ℤ) : PowerSeries ℤ) * (P.reverse : PowerSeries ℤ) := by
        have h' := hQ_inv_mul'
        rw [hP'_rev, show P'.coeff 0 = P.leadingCoeff from Polynomial.coeff_zero_reverse P,
          show P'.leadingCoeff = P.coeff 0 from by
            dsimp [P']; rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
              Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0)],
          mul_comm P.leadingCoeff (P.coeff 0)] at h'; exact h'
      have ha_sq : ∀ a : ℤ, |a| = 1 → a * a = 1 := fun a ha ↦ by
        rcases abs_eq (zero_le_one' ℤ) |>.mp ha with h | h <;> rw [h] <;> norm_num
      have hs0_sq : ((P.coeff 0 * P.leadingCoeff : ℤ) : PowerSeries ℤ) *
          ((P.coeff 0 * P.leadingCoeff : ℤ) : PowerSeries ℤ) = 1 := by
        rw [← Int.cast_mul, show (P.coeff 0 * P.leadingCoeff) * (P.coeff 0 * P.leadingCoeff) = 1
          by linear_combination (P.coeff 0) ^ 2 * ha_sq _ hlc + ha_sq _ hc0_abs, Int.cast_one]
      have h_mul2 : (Q_Z' * Q_Z) * (P.reverse : PowerSeries ℤ) = (P.reverse : PowerSeries ℤ) := by
        rw [mul_assoc Q_Z' Q_Z _, hQ_inv_mul, mul_left_comm, h_mul1, ← mul_assoc, hs0_sq, one_mul]
      let u_ad : ℤˣ := ⟨P.leadingCoeff, P.leadingCoeff, ha_sq _ hlc, ha_sq _ hlc⟩
      have hu_cc : PowerSeries.constantCoeff (P.reverse : PowerSeries ℤ) = ↑u_ad := by
        rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse]
      rw [← mul_one (Q_Z' * Q_Z), ← PowerSeries.mul_invOfUnit _ u_ad hu_cc, ← mul_assoc, h_mul2,
        PowerSeries.mul_invOfUnit _ u_ad hu_cc]
    have hZ'_lt : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j Q_Z' = 0 := fun j hj1 hjk ↦ by
      have hc_j := congrArg (PowerSeries.coeff j) hprod_one
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
          PowerSeries.coeff a Q_Z' * PowerSeries.coeff b Q_Z), Finset.sum_range_succ,
        Finset.sum_eq_zero fun i hi ↦ by
          have := Finset.mem_range.mp hi; rw [hk_min (j - i) (by omega) (by omega), mul_zero],
        zero_add, Nat.sub_self, he0, mul_one] at hc_j; exact hc_j
    have hZ'_k : PowerSeries.coeff k Q_Z' = -1 := by
      have hc_k := congrArg (PowerSeries.coeff k) hprod_one
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by have := hk_spec.1; omega),
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
          PowerSeries.coeff a Q_Z' * PowerSeries.coeff b Q_Z), Finset.sum_range_succ] at hc_k
      nth_rw 1 [show k = (k - 1) + 1 by omega] at hc_k; rw [Finset.sum_range_succ'] at hc_k
      rw [Finset.sum_eq_zero fun i hi ↦ by
          have := Finset.mem_range.mp hi; rw [hZ'_lt (i + 1) (by omega) (by omega), zero_mul],
        zero_add, Nat.sub_zero, Nat.sub_self, he0', he0, hek_pos, one_mul, mul_one] at hc_k
      linarith [hc_k]
    exact smyth_caseTwo_from_neg hc0 hc1 hc_cube hk_spec.1 P' hP'_lc R₀' f₁' f₂' Q_Z' hR₀' hf₁_d'
      hf₂_d' hf₁_0' hf₂_0' hf_b' hf_s' hf_r' hrel' he0' hQ_inv_mul' hZ'_lt hZ'_k hps'
  · exact smyth_caseTwo_from_neg hc0 hc1 hc_cube hk_spec.1 P hlc R₀ f₁ f₂ Q_Z hR₀ hf₁_diff
      hf₂_diff hf₁_0 hf₂_0 hf_ball hf_sph hf_real hpoly_rel he0 hQ_inv_mul hk_min hek_neg hps_rel

end NumberTheory.GaussKuzminPellSmyth

