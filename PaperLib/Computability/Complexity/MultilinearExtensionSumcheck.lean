/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BooleanFunction.MultilinearDegree
public import PaperLib.RingTheory.MvPolynomial.BooleanInterpolation
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Interactive.Security
public import CslibFrontier.Computability.Interactive.Sumcheck
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs

import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.FinCases

/-!
# Multilinear Extensions, Schwartz–Zippel, and Finite-Field Sum-Check

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module
builds directly on the canonical carriers `PaperLib.MvPolynomial.IsMultilinear`,
`PaperLib.MvPolynomial.BooleanPolynomialRing.interpPoly`, and
`Cslib.Interactive.Sumcheck` to establish:

1. **Multilinearity bridges**: equivalence between `PaperLib.MvPolynomial.IsMultilinear` and
   individual degree bounds `∀ j, P.degreeOf j ≤ 1`, multilinearity of Lagrange multilinear
   extensions `BooleanPolynomialRing.interpPoly`, and equality of multilinear polynomials agreeing
   on `{0, 1}^n` over arbitrary commutative rings.
2. **Multilinear Schwartz–Zippel bound**: `Pr[P(r) = 0] ≤ n / |F|` for every nonzero multilinear
   polynomial `P` in `n` variables over a finite field `F`.
3. **Finite-field multilinear sum-check**: affine honest round polynomials, perfect completeness,
   and `n / |F|` soundness for the degree-`1` sum-check protocol on multilinear polynomials and on
   multilinear extensions `BooleanPolynomialRing.interpPoly F f`.

## Main definitions

* `PaperLib.Computability.Complexity.multilinearSumcheckProof`: degree-`1` sum-check interactive
  reduction `Cslib.Interactive.Sumcheck.proof 1 P`.

## Main results

* `PaperLib.Computability.Complexity.isMultilinear_iff_degreeOf_le_one`,
  `PaperLib.Computability.Complexity.isMultilinear_interpPoly`,
  `PaperLib.Computability.Complexity.eq_of_isMultilinear_of_eval_bool_eq`: degree characterization
  of `PaperLib.MvPolynomial.IsMultilinear`, multilinearity of `BooleanPolynomialRing.interpPoly`,
  and uniqueness on `{0, 1}^n` over arbitrary commutative rings.
* `PaperLib.Computability.Complexity.mvMultilinear_schwartzZippel`: multilinear Schwartz–Zippel
  bound `Pr[P(r) = 0] ≤ n / |F|` over finite fields.
* `PaperLib.Computability.Complexity.multilinearSumcheck_roundPoly_linear`,
  `PaperLib.Computability.Complexity.multilinearSumcheck_complete`,
  `PaperLib.Computability.Complexity.multilinearSumcheck_sound`: affine round polynomials,
  perfect completeness, and `n / |F|` soundness for multilinear sum-check.
* `PaperLib.Computability.Complexity.multilinearExtSumcheck_partialSum_zero`,
  `PaperLib.Computability.Complexity.multilinearExtSumcheck_complete`,
  `PaperLib.Computability.Complexity.multilinearExtSumcheck_sound`: specialization to
  `BooleanPolynomialRing.interpPoly F f`.

## References

* C. Lund, L. Fortnow, H. Karloff, and N. Nisan, *Algebraic methods for interactive proof systems*,
  Journal of the ACM **39**(4) (1992), 859–868, `doi:10.1145/146585.146605`.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
* J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial identities*,
  Journal of the ACM **27**(4) (1980), 701–717, `doi:10.1145/322217.322225`.

## Tags

multilinear polynomial, multilinear extension, Schwartz-Zippel, sum-check, interactive proofs
-/

public section

namespace PaperLib.Computability.Complexity

open scoped ENNReal BigOperators
open _root_.MvPolynomial
open PaperLib.MvPolynomial (IsMultilinear)
open PaperLib.MvPolynomial.BooleanPolynomialRing (boolToRing interpPoly)

/-! ### 1. Multilinearity degree bridge and uniqueness -/

section MultilinearBridge

/-- A multivariate polynomial satisfies `PaperLib.MvPolynomial.IsMultilinear` if and only if every
individual coordinate degree `P.degreeOf j` is at most `1`. -/
theorem isMultilinear_iff_degreeOf_le_one {ι R : Type*} [CommSemiring R]
    {P : MvPolynomial ι R} :
    IsMultilinear P ↔ ∀ j : ι, P.degreeOf j ≤ 1 := by
  constructor
  · intro hP j
    rw [degreeOf_le_iff]
    intro m hm
    exact hP m hm j
  · intro hP m hm j
    exact (degreeOf_le_iff.mp (hP j)) m hm

/-- Every multilinear Lagrange extension `BooleanPolynomialRing.interpPoly R f` is multilinear in
the sense of `PaperLib.MvPolynomial.IsMultilinear`. -/
theorem isMultilinear_interpPoly {R : Type*} [CommRing R] {n : ℕ}
    (f : (Fin n → Bool) → R) :
    IsMultilinear (interpPoly R f) :=
  isMultilinear_iff_degreeOf_le_one.mpr
    (PaperLib.MvPolynomial.BooleanPolynomialRing.degreeOf_interpPoly_le R f)

/-- Two multilinear polynomials over any commutative ring `R` agreeing on all Boolean points
`boolToRing R b` are identical. -/
theorem eq_of_isMultilinear_of_eval_bool_eq {R : Type*} [CommRing R] {n : ℕ}
    {P Q : MvPolynomial (Fin n) R} (hP : IsMultilinear P) (hQ : IsMultilinear Q)
    (heq : ∀ b : Fin n → Bool, eval (boolToRing R b) P = eval (boolToRing R b) Q) :
    P = Q := by
  have hPeq :=
    PaperLib.MvPolynomial.BooleanPolynomialRing.eq_interpPoly_of_degreeOf_le_one_of_eval_eq R
      (isMultilinear_iff_degreeOf_le_one.mp hP) (fun _ => rfl)
  have hQeq :=
    PaperLib.MvPolynomial.BooleanPolynomialRing.eq_interpPoly_of_degreeOf_le_one_of_eval_eq R
      (isMultilinear_iff_degreeOf_le_one.mp hQ) (fun b => (heq b).symm)
  exact hPeq.trans hQeq.symm

end MultilinearBridge

/-! ### 2. Multilinear Schwartz–Zippel lemma -/

section SchwartzZippel

private lemma finSuccEquiv_natDegree_le_one {R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) R} (hP : P.degreeOf 0 ≤ 1) :
    (finSuccEquiv R n P).natDegree ≤ 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra hne
  obtain ⟨μ, hμ⟩ := support_nonempty.mpr hne
  rw [mem_support_coeff_finSuccEquiv] at hμ
  have hle : (μ.cons k) 0 ≤ P.degreeOf 0 := (degreeOf_le_iff.mp le_rfl) (μ.cons k) hμ
  simp only [Finsupp.cons_zero] at hle
  omega

private lemma finSuccEquiv_eq_add_X_mul {R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) R} (hP : P.degreeOf 0 ≤ 1) :
    finSuccEquiv R n P =
      Polynomial.C ((finSuccEquiv R n P).coeff 0) +
        Polynomial.X * Polynomial.C ((finSuccEquiv R n P).coeff 1) := by
  have hdeg : (finSuccEquiv R n P).natDegree ≤ 1 := finSuccEquiv_natDegree_le_one hP
  ext k
  rcases k with _ | _ | k
  · simp
  · simp
  · have hzero : (finSuccEquiv R n P).coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    simp

private lemma isMultilinear_finSuccEquiv_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) R} (hP : IsMultilinear P) (k : ℕ) :
    IsMultilinear ((finSuccEquiv R n P).coeff k) := by
  rw [isMultilinear_iff_degreeOf_le_one]
  intro j
  rw [degreeOf_le_iff]
  intro μ hμ
  rw [mem_support_coeff_finSuccEquiv] at hμ
  have hle : (μ.cons k) j.succ ≤ P.degreeOf j.succ := (degreeOf_le_iff.mp le_rfl) (μ.cons k) hμ
  simpa using hle.trans ((isMultilinear_iff_degreeOf_le_one.mp hP) j.succ)

/-- **Multilinear Schwartz–Zippel lemma**: for any nonzero multilinear polynomial `P` in `n`
variables over a finite field `F`, `P` vanishes at a uniformly random `r : Fin n → F` with
probability at most `n / |F|`. -/
theorem mvMultilinear_schwartzZippel {F : Type*} [Field F] [Fintype F] :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) F}, IsMultilinear P → P ≠ 0 →
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).toOuterMeasure
          {r | eval r P = 0} ≤ (n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  | 0, P, _, hne => by
    have hc : P = C (eval (fun i => Fin.elim0 i) P) := by
      have hc0 := eq_C_of_isEmpty P
      have h0 : eval (fun i => Fin.elim0 i) P = P.coeff 0 := by
        conv_lhs => rw [hc0, eval_C]
      rw [h0]
      exact hc0
    have hval : eval (fun i => Fin.elim0 i) P ≠ 0 := by
      intro h0
      apply hne
      rw [hc, h0, map_zero]
    have hemp : {r : Fin 0 → F | eval r P = 0} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hr : r = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hr]
      exact hval
    rw [hemp]
    simp
  | n + 1, P, hP, hne => by
    classical
    let Q₀ : MvPolynomial (Fin n) F := (finSuccEquiv F n P).coeff 0
    let Q₁ : MvPolynomial (Fin n) F := (finSuccEquiv F n P).coeff 1
    have hPeq : finSuccEquiv F n P = Polynomial.C Q₀ + Polynomial.X * Polynomial.C Q₁ :=
      finSuccEquiv_eq_add_X_mul ((isMultilinear_iff_degreeOf_le_one.mp hP) 0)
    have hQ₀_ml : IsMultilinear Q₀ := isMultilinear_finSuccEquiv_coeff hP 0
    have hQ₁_ml : IsMultilinear Q₁ := isMultilinear_finSuccEquiv_coeff hP 1
    have heval : ∀ (r₀ : F) (r' : Fin n → F),
        eval (Fin.cons r₀ r') P = eval r' Q₀ + r₀ * eval r' Q₁ := by
      intro r₀ r'
      rw [eval_eq_eval_mv_eval', hPeq, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C]
    let splitEquiv : (Fin (n + 1) → F) ≃ (Fin n → F) × F :=
      { toFun := fun r => (r ∘ Fin.succ, r 0)
        invFun := fun p => Fin.cons p.2 p.1
        left_inv := fun r => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨r', r₀⟩ => by ext <;> simp }
    by_cases hQ₁ : Q₁ = 0
    · have hQ₀_ne : Q₀ ≠ 0 := by
        intro hQ₀
        apply hne
        rw [← EmbeddingLike.map_eq_zero_iff (f := finSuccEquiv F n), hPeq, hQ₀, hQ₁]
        simp
      have ih := mvMultilinear_schwartzZippel hQ₀_ml hQ₀_ne
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le splitEquiv
        (fun r' => eval r' Q₀ ≠ 0) (fun r => eval r P = 0)
        (p_top := (n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) (p_bot := 0) ?_ ?_).trans ?_
      · simpa only [not_not] using ih
      · intro r' hr'
        have hemp : {r₀ : F | eval (splitEquiv.symm (r', r₀)) P = 0} = ∅ := by
          ext r₀
          change eval (Fin.cons r₀ r') P = 0 ↔ False
          rw [heval, hQ₁, map_zero, mul_zero, add_zero]
          exact iff_false_intro hr'
        rw [hemp]
        simp
      · rw [add_zero]
        exact ENNReal.div_le_div_right (by norm_cast; omega) _
    · have ih := mvMultilinear_schwartzZippel hQ₁_ml hQ₁
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le splitEquiv
        (fun r' => eval r' Q₁ ≠ 0) (fun r => eval r P = 0)
        (p_top := (n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
        (p_bot := (1 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ?_ ?_).trans ?_
      · simpa only [not_not] using ih
      · intro r' hr'
        let lin : Polynomial F :=
          Polynomial.C (eval r' Q₀) + Polynomial.C (eval r' Q₁) * Polynomial.X
        have hlin_ne : lin ≠ 0 := by
          intro h0
          have h1 : lin.coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
          simp [lin, hr'] at h1
        have hlin_deg : lin.natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        simpa only [Nat.cast_one] using
          (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq (d := 1) (q := 0)
            hlin_ne hlin_deg (by simp) fun r₀ hr₀ => by
              change eval (Fin.cons r₀ r') P = 0 at hr₀
              rw [heval] at hr₀
              rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, Polynomial.eval_zero, mul_comm (eval r' Q₁) r₀]
              exact hr₀)
      · rw [← ENNReal.add_div, Nat.cast_succ]

end SchwartzZippel

/-! ### 3. Finite-field multilinear sum-check protocol -/

section Sumcheck

open Cslib.Interactive

/-- The degree-`1` sum-check protocol from `Cslib.Interactive.Sumcheck.proof` specialized to a
multivariate polynomial `P : MvPolynomial (Fin n) F`. -/
@[expose]
noncomputable def multilinearSumcheckProof {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (P : MvPolynomial (Fin n) F) :=
  Sumcheck.proof 1 P

/-- For any multilinear polynomial `P : MvPolynomial (Fin n) F`, every honest round polynomial
`Sumcheck.roundPoly P r` has degree at most `1` and equals the affine interpolant through its
evaluations at `0` and `1`. -/
theorem multilinearSumcheck_roundPoly_linear {F : Type} [Field F]
    {n : ℕ} {P : MvPolynomial (Fin n) F} (hP : IsMultilinear P) {i : ℕ} (hi : i < n)
    (r : Fin i → F) :
    (Sumcheck.roundPoly P r).natDegree ≤ 1 ∧
      Sumcheck.roundPoly P r =
        Polynomial.C ((Sumcheck.roundPoly P r).eval 0) +
          Polynomial.C ((Sumcheck.roundPoly P r).eval 1 - (Sumcheck.roundPoly P r).eval 0) *
            Polynomial.X := by
  have hdeg_term : ∀ b : Fin (n - (i + 1)) → Bool,
      (aeval (fun j : Fin n =>
        if h : j.val < i then Polynomial.C (r ⟨j.val, h⟩)
        else if _ : j.val = i then Polynomial.X
        else Polynomial.C (if b ⟨j.val - (i + 1), by omega⟩ then (1 : F) else 0)) P).natDegree ≤
          1 := by
    intro b
    let φ : Fin n → Polynomial F := fun j =>
      if h : j.val < i then Polynomial.C (r ⟨j.val, h⟩)
      else if _ : j.val = i then Polynomial.X
      else Polynomial.C (if b ⟨j.val - (i + 1), by omega⟩ then (1 : F) else 0)
    have hmem : (aeval φ P).natDegree ≤ P.degreeOf ⟨i, hi⟩ := by
      conv_lhs => rw [P.as_sum, map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      rw [aeval_monomial, Polynomial.algebraMap_eq]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine le_trans ?_ (monomial_le_degreeOf ⟨i, hi⟩ hm)
      calc
        ∑ j ∈ m.support, (φ j ^ m j).natDegree
          ≤ ∑ j ∈ m.support, if (⟨i, hi⟩ : Fin n) = j then m j else 0 := by
            refine Finset.sum_le_sum fun j _ => Polynomial.natDegree_pow_le.trans ?_
            by_cases hj : (⟨i, hi⟩ : Fin n) = j
            · subst hj
              have hφi : (φ ⟨i, hi⟩).natDegree ≤ 1 := by
                simp [φ]
              simpa only [ite_true, mul_one] using Nat.mul_le_mul_left (m ⟨i, hi⟩) hφi
            · have hji : j.val ≠ i := fun hval => hj (Fin.ext hval.symm)
              have hφj : (φ j).natDegree = 0 := by
                dsimp [φ]
                by_cases hlt : j.val < i
                · simp only [hlt, ↓reduceDIte, Polynomial.natDegree_C]
                · simp only [hlt, ↓reduceDIte, dite_eq_right hji, Polynomial.natDegree_C]
              rw [hφj, mul_zero]
              exact Nat.zero_le _
        _ ≤ m ⟨i, hi⟩ := by
            rw [Finset.sum_ite_eq]
            split_ifs <;> simp
    exact hmem.trans ((isMultilinear_iff_degreeOf_le_one.mp hP) ⟨i, hi⟩)
  have hdeg : (Sumcheck.roundPoly P r).natDegree ≤ 1 := by
    rw [Sumcheck.roundPoly]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => hdeg_term b
  refine ⟨hdeg, ?_⟩
  ext k
  rcases k with _ | _ | k
  · simp [Polynomial.coeff_zero_eq_eval_zero]
  · have hev0 : (Sumcheck.roundPoly P r).eval 0 = (Sumcheck.roundPoly P r).coeff 0 :=
      (Polynomial.coeff_zero_eq_eval_zero _).symm
    have hev1 : (Sumcheck.roundPoly P r).eval 1 =
        (Sumcheck.roundPoly P r).coeff 0 + (Sumcheck.roundPoly P r).coeff 1 := by
      rw [Polynomial.eval_eq_sum_range]
      have hsub : Finset.range ((Sumcheck.roundPoly P r).natDegree + 1) ⊆ Finset.range 2 :=
        Finset.range_mono (by omega)
      have hsum : ∑ j ∈ Finset.range ((Sumcheck.roundPoly P r).natDegree + 1),
            (Sumcheck.roundPoly P r).coeff j * (1 : F) ^ j =
          ∑ j ∈ Finset.range 2, (Sumcheck.roundPoly P r).coeff j * (1 : F) ^ j := by
        refine Finset.sum_subset hsub fun j _ hj => ?_
        rw [Finset.mem_range] at hj
        have hc0 : (Sumcheck.roundPoly P r).coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hc0]
      rw [hsum]
      simp [Finset.sum_range_succ]
    simp [hev0, hev1]
  · have h0 : (Sumcheck.roundPoly P r).coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    simp

/-- **Perfect completeness** of the multilinear sum-check protocol `multilinearSumcheckProof P`. -/
theorem multilinearSumcheck_complete {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {P : MvPolynomial (Fin n) F} (hP : IsMultilinear P) :
    (multilinearSumcheckProof P).Complete World.plain (Sumcheck.rel P 0) Accept 0 :=
  Sumcheck.proof_complete 1 P (isMultilinear_iff_degreeOf_le_one.mp hP)

/-- **Soundness** of the multilinear sum-check protocol `multilinearSumcheckProof P` with
soundness error `n / |F|`. -/
theorem multilinearSumcheck_sound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {P : MvPolynomial (Fin n) F} (hP : IsMultilinear P) :
    (multilinearSumcheckProof P).verifier.Sound (oP := Cslib.OracleSpec.empty) World.plain
      (language (Sumcheck.rel P 0)) Set.univ ((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  have hs := Sumcheck.proof_sound 1 P (isMultilinear_iff_degreeOf_le_one.mp hP)
  have h1 : (n : ℝ≥0∞) * ((1 : ℕ) / (Fintype.card F : ℝ≥0∞)) =
      (n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    rw [Nat.cast_one, one_div, ENNReal.div_eq_inv_mul, mul_comm]
  change (multilinearSumcheckProof P).verifier.Sound (oP := Cslib.OracleSpec.empty) World.plain
    (language (Sumcheck.rel P 0)) Set.univ ((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
  rw [← h1]
  exact hs

/-- The initial partial sum of `BooleanPolynomialRing.interpPoly F f` over `{0, 1}^n` equals
`∑ b, f b`. -/
theorem multilinearExtSumcheck_partialSum_zero {F : Type} [Field F]
    {n : ℕ} (f : (Fin n → Bool) → F) :
    Sumcheck.partialSum (interpPoly F f) Fin.elim0 = ∑ b : Fin n → Bool, f b := by
  rw [Sumcheck.partialSum]
  let e : (Fin (n - 0) → Bool) ≃ (Fin n → Bool) :=
    Equiv.piCongrLeft' (fun _ => Bool) (finCongr (Nat.sub_zero n)).symm
  rw [← Fintype.sum_equiv e _ f]
  intro b
  have hpt : Sumcheck.point (F := F) (n := n) Fin.elim0 b = boolToRing F (e b) := by
    ext j
    rw [PaperLib.MvPolynomial.BooleanPolynomialRing.boolToRing_apply]
    simp [Sumcheck.point, e, finCongr]
  rw [hpt, PaperLib.MvPolynomial.BooleanPolynomialRing.eval_interpPoly]

/-- **Perfect completeness** of sum-check for the multilinear extension
`BooleanPolynomialRing.interpPoly F f`. -/
theorem multilinearExtSumcheck_complete {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (f : (Fin n → Bool) → F) :
    (multilinearSumcheckProof (interpPoly F f)).Complete World.plain
      (Sumcheck.rel (interpPoly F f) 0) Accept 0 :=
  multilinearSumcheck_complete (isMultilinear_interpPoly f)

/-- **Soundness** (`n / |F|`) of sum-check for the multilinear extension
`BooleanPolynomialRing.interpPoly F f`. -/
theorem multilinearExtSumcheck_sound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (f : (Fin n → Bool) → F) :
    (multilinearSumcheckProof (interpPoly F f)).verifier.Sound (oP := Cslib.OracleSpec.empty)
      World.plain (language (Sumcheck.rel (interpPoly F f) 0)) Set.univ
      ((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) :=
  multilinearSumcheck_sound (isMultilinear_interpPoly f)

end Sumcheck

/-! ### 4. Private non-vacuity and sharpness witnesses -/

section Witnesses

private example :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let P : MvPolynomial (Fin 2) (ZMod 5) := X 0 * X 1
    IsMultilinear P ∧
      Cslib.Interactive.Sumcheck.partialSum P Fin.elim0 = 1 ∧
      P ≠ 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : MvPolynomial (Fin 2) (ZMod 5) := X 0 * X 1
  refine ⟨?_, ?_, ?_⟩
  · rw [isMultilinear_iff_degreeOf_le_one]
    intro j
    fin_cases j
    · exact (degreeOf_mul_le 0 (X 0) (X 1)).trans (by simp [degreeOf_X_self, degreeOf_X_of_ne])
    · exact (degreeOf_mul_le 1 (X 0) (X 1)).trans (by simp [degreeOf_X_self, degreeOf_X_of_ne])
  · have hsum : Cslib.Interactive.Sumcheck.partialSum P Fin.elim0 =
        eval (fun _ : Fin 2 => (1 : ZMod 5)) P := by
      simp only [Cslib.Interactive.Sumcheck.partialSum, Cslib.Interactive.Sumcheck.point, P,
        map_mul, eval_X, Nat.sub_zero]
      decide
    simpa [P] using hsum
  · intro h0
    have hev : eval (fun _ : Fin 2 => (1 : ZMod 5)) P = 0 := by
      dsimp [P] at h0 ⊢
      rw [h0, map_zero]
    simp [P] at hev

private example :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ¬ IsMultilinear ((X 0 : MvPolynomial (Fin 2) (ZMod 5)) ^ 2) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro _ hml
  have hle : ((X 0 : MvPolynomial (Fin 2) (ZMod 5)) ^ 2).degreeOf 0 ≤ 1 :=
    (isMultilinear_iff_degreeOf_le_one.mp hml) 0
  have h2 : ((X 0 : MvPolynomial (Fin 2) (ZMod 5)) ^ 2).degreeOf 0 = 2 := by
    rw [X_pow_eq_monomial, degreeOf_monomial_eq _ _ one_ne_zero, Finsupp.single_eq_same]
  omega

end Witnesses

end PaperLib.Computability.Complexity
