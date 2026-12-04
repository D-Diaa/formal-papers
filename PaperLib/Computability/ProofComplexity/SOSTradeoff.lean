module

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dual Atserias–Hakoniemi Size-Degree Trade-off for Sum-of-Squares

This module proves the dual Atserias–Hakoniemi (2019) conditioning trade-off for degree-`≤ 3`
Sum-of-Squares (`SoS`) refutations over `ℝ` containing `PCR.axioms W ℝ`, strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProofComplexity.sos_pcr_size_degree_tradeoff`: excludes small-size Sum-of-Squares
  refutation identities whenever a bounded-degree pseudo-expectation exists.

## References

* A. Atserias and T. Hakoniemi, *Size-degree trade-offs for sums-of-squares and Positivstellensatz
  proofs*, CCC 2019, LIPIcs 137, pp. 24:1–24:20, doi:10.4230/LIPIcs.CCC.2019.24.
-/

public section

namespace PaperLib.ProofComplexity

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial Finset

section Count2SOS

/-! ### Elementary degree, support, and multilinearization helpers -/

private theorem totalDegree_X_le_one_sos {V R : Type*} [CommRing R] (v : V) :
    (X v : MvPolynomial V R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_C_mul_le_sos {V R : Type*} [CommRing R] (c : R)
    (p : MvPolynomial V R) : (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

private theorem totalDegree_finsetSum_le_sos {ι V R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial V R) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (totalDegree_add _ _).trans
      (max_le (h a (mem_insert_self a t)) (ih fun i hi => h i (mem_insert_of_mem hi)))

private theorem totalDegree_finsetProd_le_sos {ι V R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial V R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_pow_le_sos {V R : Type*} [CommRing R]
    (p : MvPolynomial V R) (k : ℕ) : (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)

private theorem totalDegree_aeval_le_mul_sos {V W R : Type*} [CommRing R]
    (f : V → MvPolynomial W R) {k : ℕ} (hf : ∀ v, (f v).totalDegree ≤ k)
    (p : MvPolynomial V R) : (aeval f p).totalDegree ≤ k * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le_sos _ _ _ fun m hm => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_C_mul_le_sos _ _).trans ?_
  rw [Finsupp.prod]
  refine (totalDegree_finsetProd_le_sos _ _).trans ?_
  have h1 : ∑ v ∈ m.support, (f v ^ m v).totalDegree ≤ ∑ v ∈ m.support, k * m v :=
    sum_le_sum fun v _ => (totalDegree_pow_le_sos (f v) (m v)).trans
      ((Nat.mul_le_mul_left (m v) (hf v)).trans_eq (Nat.mul_comm _ _))
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left k (le_totalDegree hm)

private theorem size_card_restrict_le_sos {V W R : Type*} [CommRing R]
    (f : V → MvPolynomial W R)
    (hf : ∀ v, f v = 0 ∨ f v = 1 ∨ ∃ w : W, f v = X w)
    (p : MvPolynomial V R) : (aeval f p).support.card ≤ p.support.card := by
  classical
  have hmon_card : ∀ (m : V →₀ ℕ) (c : R), (aeval f (monomial m c)).support.card ≤ 1 := by
    intro m c
    rw [aeval_monomial, algebraMap_eq]
    have hprod : ∀ (s : Finset V), ∃ (t : W →₀ ℕ) (a : R),
        (∏ v ∈ s, f v ^ m v) = monomial t a := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, 1, by simp⟩
      | @insert v t hvt ih =>
        obtain ⟨mt, at_, hmt⟩ := ih
        rw [Finset.prod_insert hvt, hmt]
        rcases hf v with h0 | h1 | ⟨w, hw⟩
        · by_cases hmv : m v = 0
          · exact ⟨mt, at_, by simp [hmv]⟩
          · exact ⟨0, 0, by rw [h0, zero_pow hmv, zero_mul]; simp⟩
        · exact ⟨mt, at_, by rw [h1, one_pow, one_mul]⟩
        · refine ⟨Finsupp.single w (m v) + mt, at_, ?_⟩
          rw [hw, X, monomial_pow, one_pow, monomial_mul_monomial, one_mul, Finsupp.smul_single]
          simp
    obtain ⟨t, a, ht⟩ := hprod m.support
    change (C c * ∏ v ∈ m.support, f v ^ m v).support.card ≤ 1
    rw [ht, C_mul_monomial]
    exact (Finset.card_le_card support_monomial_subset).trans (by simp)
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Finset.card_le_card support_sum).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ m ∈ p.support, (aeval f (monomial m (p.coeff m))).support.card
      ≤ ∑ _ ∈ p.support, 1 := sum_le_sum fun m _ => hmon_card m (p.coeff m)
    _ = p.support.card := by simp

private noncomputable def radSos {V : Type*} (m : V →₀ ℕ) : V →₀ ℕ :=
  m.mapRange (fun k => if k = 0 then 0 else 1) rfl

private theorem radSos_apply {V : Type*} (m : V →₀ ℕ) (v : V) :
    radSos m v = if m v = 0 then 0 else 1 := by
  simp [radSos]

private theorem radSos_support {V : Type*} (m : V →₀ ℕ) : (radSos m).support = m.support := by
  ext v
  simp only [Finsupp.mem_support_iff, radSos_apply]
  split_ifs with h <;> simp [h]

private theorem radSos_degree {V : Type*} (m : V →₀ ℕ) : (radSos m).degree = m.support.card := by
  change ∑ v ∈ (radSos m).support, radSos m v = m.support.card
  rw [radSos_support]
  have h1 : ∀ v ∈ m.support, radSos m v = 1 := fun v hv => by
    rw [radSos_apply]; simp [Finsupp.mem_support_iff.1 hv]
  rw [Finset.sum_congr rfl h1]; simp

private theorem radSos_zero {V : Type*} : radSos (0 : V →₀ ℕ) = 0 := by
  ext v; simp [radSos_apply]

private theorem radSos_add_rad {V : Type*} (m₁ m₂ : V →₀ ℕ) :
    radSos (m₁ + m₂) = radSos (radSos m₁ + radSos m₂) := by
  ext v
  simp only [radSos_apply, Finsupp.add_apply]
  by_cases h1 : m₁ v = 0 <;> by_cases h2 : m₂ v = 0 <;> simp [h1, h2]

private noncomputable def mlSos {V R : Type*} [CommRing R] (p : MvPolynomial V R) :
    MvPolynomial V R :=
  ∑ m ∈ p.support, monomial (radSos m) (p.coeff m)

private theorem mlSos_eq_sum_of_subset {V R : Type*} [CommRing R]
    {p : MvPolynomial V R} {S : Finset (V →₀ ℕ)} (hS : p.support ⊆ S) :
    mlSos p = ∑ m ∈ S, monomial (radSos m) (p.coeff m) := by
  classical
  rw [mlSos]
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, monomial_zero]

private theorem mlSos_zero {V R : Type*} [CommRing R] : mlSos (0 : MvPolynomial V R) = 0 := by
  simp [mlSos]

private theorem mlSos_one {V R : Type*} [CommRing R] : mlSos (1 : MvPolynomial V R) = 1 := by
  classical
  rw [mlSos_eq_sum_of_subset (S := {0}) (by
    intro m hm
    rw [show (1 : MvPolynomial V R) = monomial 0 1 from rfl] at hm
    exact support_monomial_subset hm)]
  simp [radSos_zero]

private theorem mlSos_add {V R : Type*} [CommRing R] (p q : MvPolynomial V R) :
    mlSos (p + q) = mlSos p + mlSos q := by
  classical
  let S := p.support ∪ q.support
  rw [mlSos_eq_sum_of_subset (S := S) support_add,
    mlSos_eq_sum_of_subset (S := S) subset_union_left,
    mlSos_eq_sum_of_subset (S := S) subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

private theorem mlSos_neg {V R : Type*} [CommRing R] (p : MvPolynomial V R) :
    mlSos (-p) = -mlSos p := by
  have h : mlSos p + mlSos (-p) = 0 := by rw [← mlSos_add, add_neg_cancel, mlSos_zero]
  exact eq_neg_of_add_eq_zero_right h

private theorem mlSos_C_mul {V R : Type*} [CommRing R] (a : R) (p : MvPolynomial V R) :
    mlSos (C a * p) = C a * mlSos p := by
  classical
  have hsub : (C a * p).support ⊆ p.support := by rw [C_mul']; exact support_smul
  rw [mlSos_eq_sum_of_subset hsub, mlSos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, C_mul_monomial]

private theorem mlSos_monomial {V R : Type*} [CommRing R] (m : V →₀ ℕ) (c : R) :
    mlSos (monomial m c) = monomial (radSos m) c := by
  classical
  rw [mlSos_eq_sum_of_subset (S := {m}) support_monomial_subset]
  simp

private theorem mlSos_finset_sum {ι V R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial V R) :
    mlSos (∑ i ∈ s, f i) = ∑ i ∈ s, mlSos (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mlSos_zero]
  | @insert a t hat ih => rw [Finset.sum_insert hat, mlSos_add, ih, Finset.sum_insert hat]

private theorem mlSos_list_sum {V R : Type*} [CommRing R] (L : List (MvPolynomial V R)) :
    mlSos L.sum = (L.map mlSos).sum := by
  induction L with
  | nil => exact mlSos_zero
  | cons a tl ih => rw [List.sum_cons, mlSos_add, ih, List.map_cons, List.sum_cons]

private theorem mlSos_mul_congr {V R : Type*} [CommRing R] (p q : MvPolynomial V R) :
    mlSos (p * q) = mlSos (mlSos p * mlSos q) := by
  have hp := p.as_sum
  have hq := q.as_sum
  conv_lhs => rw [hp, hq]
  conv_rhs => arg 1; rw [mlSos, mlSos]
  simp only [Finset.sum_mul, Finset.mul_sum, mlSos_finset_sum]
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  rw [monomial_mul_monomial, monomial_mul_monomial, mlSos_monomial, mlSos_monomial, radSos_add_rad]

private theorem mlSos_mul_left {V R : Type*} [CommRing R] (p q : MvPolynomial V R) :
    mlSos (p * q) = mlSos (mlSos p * q) := by
  rw [mlSos_mul_congr p q, mlSos_mul_congr (mlSos p) q]
  have hid : mlSos (mlSos p) = mlSos p := by
    conv_lhs => arg 1; rw [mlSos]
    rw [mlSos_finset_sum]
    conv_rhs => rw [mlSos]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mlSos_monomial]
    refine congrArg (fun d => monomial d (p.coeff m)) ?_
    ext v
    by_cases h : m v = 0 <;> simp only [radSos_apply, h, ↓reduceIte, one_ne_zero]
  rw [hid]

private theorem totalDegree_mlSos_le {V R : Type*} [CommRing R] {p : MvPolynomial V R} {d : ℕ}
    (hp : ∀ m ∈ p.support, m.support.card ≤ d) : (mlSos p).totalDegree ≤ d := by
  rw [mlSos]
  refine totalDegree_finsetSum_le_sos _ _ _ fun m hm => ?_
  refine (totalDegree_monomial_le _ _).trans ?_
  change (radSos m).degree ≤ d
  rw [radSos_degree]
  exact hp m hm

/-! ### Pseudo-expectation properties: multilinearization, Cauchy–Schwarz, and conditioning -/

private theorem pseudoExpectation_mlSos_eq {V : Type*} {F : List (MvPolynomial V ℝ)} {D : ℕ}
    (E : SOS.PseudoExpectation F D) (P : MvPolynomial V ℝ) (hPdeg : P.totalDegree ≤ D)
    (hbool : ∀ m ∈ P.support, ∀ v ∈ m.support, boolAxiom v ∈ F) :
    E.toLinearMap (mlSos P) = E.toLinearMap P := by
  classical
  have hmon : ∀ (k : ℕ) (m : V →₀ ℕ) (c : ℝ), m.degree ≤ k → m.degree ≤ D →
      (∀ v ∈ m.support, boolAxiom v ∈ F) →
      E.toLinearMap (monomial m c - monomial (radSos m) c) = 0 := by
    intro k
    induction k with
    | zero =>
      intro m c hmk _ _
      have hm0 : m = 0 := by
        ext v; by_contra hne
        have hv : v ∈ m.support := Finsupp.mem_support_iff.2 hne
        have hpos : 0 < m v := Nat.pos_of_ne_zero hne
        have hle : m v ≤ m.degree := by
          change m v ≤ ∑ w ∈ m.support, m w
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
        omega
      subst hm0; rw [radSos_zero, sub_self, map_zero]
    | succ k ih =>
      intro m c hmk hmD hb
      by_cases hml : ∀ v ∈ m.support, m v = 1
      · have hrad : radSos m = m := by
          ext v; rw [radSos_apply]
          by_cases hv : m v = 0
          · simp [hv]
          · simp [hml v (Finsupp.mem_support_iff.2 hv)]
        rw [hrad, sub_self, map_zero]
      · push Not at hml
        obtain ⟨v, hv, hv1⟩ := hml
        have hv2 : 2 ≤ m v := by have := Finsupp.mem_support_iff.1 hv; omega
        let m₁ : V →₀ ℕ := m - Finsupp.single v 1
        let m₂ : V →₀ ℕ := m - Finsupp.single v 2
        have hm_eq2 : m₂ + Finsupp.single v 2 = m := by
          ext w; simp only [m₂, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        have hm₁_eq : m₂ + Finsupp.single v 1 = m₁ := by
          ext w; simp only [m₁, m₂, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        have hm_eq1 : m₁ + Finsupp.single v 1 = m := by
          ext w; simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        have hdeg_m₁ : m₁.degree + 1 = m.degree := by
          have := congrArg Finsupp.degree hm_eq1
          rw [map_add, Finsupp.degree_single] at this; exact this
        have hdeg_m₂ : m₂.degree + 2 = m.degree := by
          have := congrArg Finsupp.degree hm_eq2
          rw [map_add, Finsupp.degree_single] at this; exact this
        have hsupp_m₁ : m₁.support = m.support := by
          ext w; simp only [m₁, Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        have hrad_m₁ : radSos m₁ = radSos m := by
          ext w; simp only [radSos_apply, m₁, Finsupp.tsub_apply]
          by_cases h : v = w
          · subst h
            simp only [Finsupp.single_eq_same, show m v - 1 ≠ 0 by omega, show m v ≠ 0 by omega,
              ↓reduceIte]
          · simp only [Finsupp.single_apply, h, ↓reduceIte, Nat.sub_zero]
        have hstep : monomial m c - monomial m₁ c = monomial m₂ c * boolAxiom v := by
          rw [boolAxiom, mul_sub, ← hm_eq2, ← hm₁_eq]
          have hsq : (X v : MvPolynomial V ℝ) ^ 2 = monomial (Finsupp.single v 2) 1 := by
            rw [X, monomial_pow, one_pow]; simp
          rw [hsq, X, monomial_mul_monomial, monomial_mul_monomial, mul_one]
        have h0_step : E.toLinearMap (monomial m c - monomial m₁ c) = 0 := by
          rw [hstep]
          refine E.map_mul_eq_zero _ (hb v hv) _ ?_
          refine (totalDegree_mul _ _).trans ?_
          have h1 : (monomial m₂ c : MvPolynomial V ℝ).totalDegree ≤ m₂.degree :=
            totalDegree_monomial_le _ _
          have h2 : (boolAxiom v : MvPolynomial V ℝ).totalDegree ≤ 2 := totalDegree_boolAxiom_le v
          omega
        have h0_ih : E.toLinearMap (monomial m₁ c - monomial (radSos m) c) = 0 := by
          rw [← hrad_m₁]
          exact ih m₁ c (by omega) (by omega) (fun w hw => hb w (hsupp_m₁ ▸ hw))
        have htot : monomial m c - monomial (radSos m) c =
            (monomial m c - monomial m₁ c) + (monomial m₁ c - monomial (radSos m) c) := by
          ring
        rw [htot, map_add, h0_step, h0_ih, add_zero]
  have hdiff : E.toLinearMap (P - mlSos P) = 0 := by
    have hexp : P - mlSos P =
        ∑ m ∈ P.support, (monomial m (P.coeff m) - monomial (radSos m) (P.coeff m)) := by
      rw [Finset.sum_sub_distrib, ← P.as_sum, mlSos]
    rw [hexp, map_sum]
    exact Finset.sum_eq_zero fun m hm =>
      hmon m.degree m (P.coeff m) le_rfl ((le_totalDegree hm).trans hPdeg) (hbool m hm)
  rw [map_sub, sub_eq_zero] at hdiff
  exact hdiff.symm

/-- SoS Cauchy–Schwarz vanishing lemma: if `E (X l) = 0` and `boolAxiom l ∈ F` (`2 ≤ D`), then
`E (h * X l) = 0` for every polynomial `h` with `2 * h.totalDegree ≤ D`. -/
private theorem pseudoExpectation_mul_X_eq_zero {V : Type*} {F : List (MvPolynomial V ℝ)} {D : ℕ}
    (E : SOS.PseudoExpectation F D) {l : V} (hD2 : 2 ≤ D) (hbool : boolAxiom l ∈ F)
    (hzero : E.toLinearMap (X l) = 0) {h : MvPolynomial V ℝ} (hh : 2 * h.totalDegree ≤ D) :
    E.toLinearMap (h * X l) = 0 := by
  have hXsq : E.toLinearMap (X l ^ 2) = 0 := by
    have h1 : E.toLinearMap (1 * boolAxiom l) = 0 :=
      E.map_mul_eq_zero _ hbool 1 (by
        rw [one_mul]; exact (totalDegree_boolAxiom_le l).trans hD2)
    rw [one_mul, boolAxiom, map_sub, hzero, sub_zero] at h1
    exact h1
  by_contra hne
  let a := E.toLinearMap (h * X l)
  let b := E.toLinearMap (h ^ 2)
  let t : ℝ := -(b + 1) / (2 * a)
  let s : MvPolynomial V ℝ := C t * X l + h
  have hsdeg : 2 * s.totalDegree ≤ D := by
    have h1 : s.totalDegree ≤ max (C t * X l).totalDegree h.totalDegree := totalDegree_add _ _
    have h2 : (C t * X l).totalDegree ≤ 1 :=
      (totalDegree_C_mul_le_sos t (X l)).trans (totalDegree_X_le_one_sos l)
    omega
  have hnonneg : 0 ≤ E.toLinearMap (s ^ 2) := E.map_sq_nonneg s hsdeg
  have hexp : s ^ 2 = C (t ^ 2) * X l ^ 2 + C (2 * t) * (h * X l) + h ^ 2 := by
    dsimp only [s]; simp only [map_pow, map_mul, map_ofNat]; ring
  rw [hexp, map_add, map_add, C_mul', C_mul', map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hXsq, mul_zero, zero_add] at hnonneg
  have hval : 2 * t * a + b = -1 := by
    dsimp only [t]
    have h2a : (2 : ℝ) * a ≠ 0 := mul_ne_zero two_ne_zero hne
    have hmul : 2 * (-(b + 1) / (2 * a)) * a = (-(b + 1) / (2 * a)) * (2 * a) := by ring
    rw [hmul, div_mul_cancel₀ _ h2a]
    ring
  change 0 ≤ 2 * t * a + b at hnonneg
  linarith

private theorem pseudoExpectation_X_nonneg {V : Type*} {F : List (MvPolynomial V ℝ)} {D : ℕ}
    (E : SOS.PseudoExpectation F D) {l : V} (hD2 : 2 ≤ D) (hbool : boolAxiom l ∈ F) :
    0 ≤ E.toLinearMap (X l) := by
  have h1 : E.toLinearMap (1 * boolAxiom l) = 0 :=
    E.map_mul_eq_zero _ hbool 1 (by
      rw [one_mul]; exact (totalDegree_boolAxiom_le l).trans hD2)
  rw [one_mul, boolAxiom, map_sub, sub_eq_zero] at h1
  rw [← h1]
  exact E.map_sq_nonneg (X l) (by have := totalDegree_X_le_one_sos (R := ℝ) l; omega)

/-! ### Single-variable restriction and SoS conditioning (Case A) -/

private noncomputable def sosRestrictLit {W : Type*} [DecidableEq W]
    (w₀ : W) (b : Bool) (l : Literal W) : MvPolynomial (Literal W) ℝ :=
  if l.1 = w₀ then (if l.2 = b then 1 else 0) else X l

private noncomputable def sosRestrictSub {W : Type*} [DecidableEq W]
    (w₀ : W) (b : Bool) : MvPolynomial (Literal W) ℝ →ₐ[ℝ] MvPolynomial (Literal W) ℝ :=
  aeval (R := ℝ) (sosRestrictLit w₀ b)

private theorem totalDegree_sosRestrictLit_le_one {W : Type*} [DecidableEq W]
    (w₀ : W) (b : Bool) (l : Literal W) : (sosRestrictLit w₀ b l).totalDegree ≤ 1 := by
  dsimp only [sosRestrictLit]
  split_ifs
  · simp
  · simp
  · exact totalDegree_X_le_one_sos l

private theorem totalDegree_sosRestrictSub_le {W : Type*} [DecidableEq W]
    (w₀ : W) (b : Bool) (p : MvPolynomial (Literal W) ℝ) :
    (sosRestrictSub w₀ b p).totalDegree ≤ p.totalDegree := by
  dsimp only [sosRestrictSub]
  exact (totalDegree_aeval_le_mul_sos (sosRestrictLit w₀ b)
    (totalDegree_sosRestrictLit_le_one w₀ b) p).trans (by rw [one_mul])

private theorem sosRestrictSub_monomial {W : Type*} [DecidableEq W]
    (w₀ : W) (b : Bool) (m : Literal W →₀ ℕ) (c : ℝ) :
    sosRestrictSub w₀ b (monomial m c) =
      if (w₀, !b) ∈ m.support then 0 else monomial (m.erase (w₀, b)) c := by
  classical
  rw [sosRestrictSub, aeval_monomial, algebraMap_eq]
  split_ifs with hneg
  · have hzero : ∏ l ∈ m.support, sosRestrictLit w₀ b l ^ m l = 0 := by
      refine Finset.prod_eq_zero hneg ?_
      have hpos : m (w₀, !b) ≠ 0 := Finsupp.mem_support_iff.1 hneg
      have hne : (!b : Bool) ≠ b := by cases b <;> decide
      simp [sosRestrictLit, hne, zero_pow hpos]
    change C c * (∏ l ∈ m.support, sosRestrictLit w₀ b l ^ m l) = 0
    rw [hzero, mul_zero]
  · change C c * (∏ l ∈ m.support, sosRestrictLit w₀ b l ^ m l) =
      monomial (m.erase (w₀, b)) c
    have hprod_eq : ∏ l ∈ m.support, sosRestrictLit w₀ b l ^ m l =
        ∏ l ∈ (m.erase (w₀, b)).support, (X l : MvPolynomial (Literal W) ℝ) ^ m l := by
      rw [Finsupp.support_erase]
      by_cases hpos : (w₀, b) ∈ m.support
      · rw [← Finset.mul_prod_erase _ _ hpos]
        have h1 : sosRestrictLit w₀ b (w₀, b) ^ m (w₀, b) = 1 := by simp [sosRestrictLit]
        rw [h1, one_mul]
        refine Finset.prod_congr rfl fun l hl => ?_
        have hne_b : l ≠ (w₀, b) := (mem_erase.1 hl).1
        have hmem : l ∈ m.support := (mem_erase.1 hl).2
        have hne_w : l.1 ≠ w₀ := by
          intro hw; rcases l with ⟨w, c'⟩; dsimp only at hw; subst hw
          cases c' <;> cases b <;> simp_all
        simp [sosRestrictLit, hne_w]
      · rw [Finset.erase_eq_of_notMem hpos]
        refine Finset.prod_congr rfl fun l hl => ?_
        have hne_w : l.1 ≠ w₀ := by
          intro hw; rcases l with ⟨w, c'⟩; dsimp only at hw; subst hw
          cases c' <;> cases b <;> simp_all
        simp [sosRestrictLit, hne_w]
    rw [hprod_eq]
    have hmon' : (∏ l ∈ (m.erase (w₀, b)).support,
        (X l : MvPolynomial (Literal W) ℝ) ^ (m.erase (w₀, b)) l) =
        monomial (m.erase (w₀, b)) 1 := by
      have h := aeval_monomial (R := ℝ) (g := (X : Literal W → MvPolynomial (Literal W) ℝ))
        (d := m.erase (w₀, b)) (r := (1 : ℝ))
      rw [aeval_X_left, AlgHom.id_apply, algebraMap_eq, C_1, one_mul] at h
      exact h.symm
    have hcongr : (∏ l ∈ (m.erase (w₀, b)).support, (X l : MvPolynomial (Literal W) ℝ) ^ m l) =
        ∏ l ∈ (m.erase (w₀, b)).support,
          (X l : MvPolynomial (Literal W) ℝ) ^ (m.erase (w₀, b)) l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [Finsupp.support_erase] at hl
      rw [Finsupp.erase_ne (mem_erase.1 hl).1]
    rw [hcongr, hmon', C_mul_monomial, mul_one]

private theorem sosRestrictSub_vars {W : Type*} [DecidableEq W]
    (w₀ : W) (b : Bool) {U : Finset W} {p : MvPolynomial (Literal W) ℝ}
    (hU : ∀ m ∈ p.support, ∀ l ∈ m.support, l.1 ∈ U) :
    ∀ m' ∈ (sosRestrictSub w₀ b p).support, ∀ l ∈ m'.support, l.1 ∈ U.erase w₀ := by
  classical
  intro m' hm' l hl
  rw [p.as_sum, map_sum] at hm'
  obtain ⟨m, hm, hm'_sub⟩ := mem_biUnion.1 (support_sum hm')
  rw [sosRestrictSub_monomial] at hm'_sub
  split_ifs at hm'_sub with hneg
  · simp at hm'_sub
  · have hm'_eq : m' = m.erase (w₀, b) := mem_singleton.1 (support_monomial_subset hm'_sub)
    subst hm'_eq
    rw [Finsupp.support_erase] at hl
    have hne_b : l ≠ (w₀, b) := (mem_erase.1 hl).1
    have hl_m : l ∈ m.support := (mem_erase.1 hl).2
    have hne_w : l.1 ≠ w₀ := by
      intro hw; rcases l with ⟨w, c'⟩; dsimp only at hw; subst hw
      cases c' <;> cases b <;> simp_all
    exact mem_erase.2 ⟨hne_w, hU m hm l hl_m⟩

private theorem pow_sub_one_sos {V : Type*} (a : MvPolynomial V ℝ) (k : ℕ) :
    a ^ k - 1 = (∑ j ∈ range k, a ^ j) * (a - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ← ih]; ring

/-- Conditioning a degree-`D` pseudo-expectation `E` (`4 ≤ D`) on `X (w₀, !c₀) = 1` (when
`E (X (w₀, !c₀)) > 0`) yields a degree-`D - 4` pseudo-expectation for
`F.map (sosRestrictSub w₀ (!c₀))`. -/
private noncomputable def condPseudoExpectation {W : Type*} [DecidableEq W]
    {F : List (MvPolynomial (Literal W) ℝ)} {D : ℕ}
    (E : SOS.PseudoExpectation F D) {w₀ : W} {c₀ : Bool} (hD4 : 4 ≤ D)
    (hdeg_F : ∀ f ∈ F, f.totalDegree ≤ 3)
    (hbool : boolAxiom (w₀, !c₀) ∈ F)
    (hcomp : PCR.complementAxiom w₀ ∈ F)
    (hpos : 0 < E.toLinearMap (X (w₀, !c₀))) :
    SOS.PseudoExpectation (F.map (sosRestrictSub w₀ (!c₀))) (D - 4) := by
  classical
  let l₀ : Literal W := (w₀, c₀)
  let l₁ : Literal W := (w₀, !c₀)
  let denom : ℝ := E.toLinearMap (X l₁)
  have hcomp_eq : PCR.complementAxiom (R := ℝ) w₀ = X l₀ + X l₁ - 1 := by
    cases c₀
    · simp only [PCR.complementAxiom, l₀, l₁, Bool.not_false]; ring
    · simp only [PCR.complementAxiom, l₀, l₁, Bool.not_true]
  let mulL₁ : MvPolynomial (Literal W) ℝ →ₗ[ℝ] MvPolynomial (Literal W) ℝ :=
    LinearMap.mulLeft ℝ (X l₁)
  let Lmap : MvPolynomial (Literal W) ℝ →ₗ[ℝ] ℝ :=
    denom⁻¹ • (E.toLinearMap.comp mulL₁)
  refine ⟨Lmap, ?_, ?_, ?_⟩
  · change denom⁻¹ * E.toLinearMap (X l₁ * 1) = 1
    rw [mul_one]
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  · intro s hs
    change 0 ≤ denom⁻¹ * E.toLinearMap (X l₁ * s ^ 2)
    have hsplit : X l₁ * s ^ 2 = (X l₁ * s) ^ 2 - s ^ 2 * boolAxiom l₁ := by
      rw [boolAxiom]; ring
    rw [hsplit, map_sub]
    have h1 : 0 ≤ E.toLinearMap ((X l₁ * s) ^ 2) := by
      refine E.map_sq_nonneg (X l₁ * s) ?_
      have hdeg := (totalDegree_mul (X l₁ : MvPolynomial (Literal W) ℝ) s).trans
        (Nat.add_le_add_right (totalDegree_X_le_one_sos l₁) _)
      omega
    have h2 : E.toLinearMap (s ^ 2 * boolAxiom l₁) = 0 := by
      refine E.map_mul_eq_zero _ hbool (s ^ 2) ?_
      have hs2 : (s ^ 2).totalDegree ≤ 2 * s.totalDegree := totalDegree_pow_le_sos s 2
      have hb2 : (boolAxiom (w₀, !c₀) : MvPolynomial (Literal W) ℝ).totalDegree ≤ 2 :=
        totalDegree_boolAxiom_le _
      exact (totalDegree_mul _ _).trans (by omega)
    rw [h2, sub_zero]
    exact mul_nonneg (inv_nonneg.2 (le_of_lt hpos)) h1
  · intro f₁ hf₁ q hqf
    change denom⁻¹ * E.toLinearMap (X l₁ * (q * f₁)) = 0
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf₁
    by_cases hq0 : q = 0
    · simp [hq0]
    · by_cases hf10 : sosRestrictSub w₀ (!c₀) f = 0
      · simp [hf10]
      · have hqdeg : q.totalDegree ≤ D - 4 := by
          have := totalDegree_mul_of_isDomain hq0 hf10
          omega
        have hmain_f : E.toLinearMap ((X l₁ * q) * f) = 0 := by
          refine E.map_mul_eq_zero f hf (X l₁ * q) ?_
          have h1 : (X l₁ * q).totalDegree ≤ 1 + q.totalDegree :=
            (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_X_le_one_sos l₁) _)
          have h2 : f.totalDegree ≤ 3 := hdeg_F f hf
          exact (totalDegree_mul _ _).trans (by omega)
        have hdiff_mon : ∀ (m : Literal W →₀ ℕ) (c : ℝ), m.degree ≤ 3 →
            E.toLinearMap (q * (X l₁ * (monomial m c - sosRestrictSub w₀ (!c₀) (monomial m c)))) =
              0 := by
          intro m c hmd
          rw [sosRestrictSub_monomial]
          have hneg_eq : (w₀, !!c₀) = l₀ := by simp [l₀]
          rw [hneg_eq]
          by_cases hl0 : l₀ ∈ m.support
          · simp only [hl0, ↓reduceIte, sub_zero]
            let m' := m - Finsupp.single l₀ 1
            have hm_eq : m' + Finsupp.single l₀ 1 = m := by
              ext x; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with h
              · subst h; have := Finsupp.mem_support_iff.1 hl0; omega
              · simp
            have hdeg_m' : m'.degree + 1 = m.degree := by
              have := congrArg Finsupp.degree hm_eq
              rw [map_add, Finsupp.degree_single] at this; exact this
            have heq : q * (X l₁ * monomial m c) =
                (q * monomial m' c * X l₁) * PCR.complementAxiom w₀ -
                  (q * monomial m' c) * boolAxiom l₁ := by
              have hprod : X l₁ * monomial m c = monomial m' c * (X l₀ * X l₁) := by
                rw [← hm_eq, X, X, monomial_mul_monomial, monomial_mul_monomial,
                  monomial_mul_monomial]
                congr 1
                · abel_nf
                · ring
              rw [hprod, hcomp_eq, boolAxiom]; ring
            rw [heq, map_sub]
            have hm'_deg : (monomial m' c : MvPolynomial (Literal W) ℝ).totalDegree ≤ m'.degree :=
              totalDegree_monomial_le _ _
            have ht1 : E.toLinearMap ((q * monomial m' c * X l₁) * PCR.complementAxiom w₀) = 0 := by
              refine E.map_mul_eq_zero _ hcomp _ ?_
              have h1 := (totalDegree_mul (q * monomial m' c) (X l₁)).trans
                (Nat.add_le_add (totalDegree_mul q (monomial m' c)) (totalDegree_X_le_one_sos l₁))
              have h2 := PCR.totalDegree_complementAxiom_le (R := ℝ) w₀
              exact (totalDegree_mul _ _).trans (by omega)
            have ht2 : E.toLinearMap ((q * monomial m' c) * boolAxiom l₁) = 0 := by
              refine E.map_mul_eq_zero _ hbool _ ?_
              have h1 := totalDegree_mul q (monomial m' c)
              have h2 := totalDegree_boolAxiom_le (R := ℝ) (w₀, !c₀)
              exact (totalDegree_mul _ _).trans (by omega)
            rw [ht1, ht2, sub_self]
          · simp only [hl0, ↓reduceIte]
            by_cases hl1 : l₁ ∈ m.support
            · let k := m l₁
              have hk : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl1)
              let m' := m.erase l₁
              have hm_eq : m' + Finsupp.single l₁ k = m := by
                ext x; rw [Finsupp.add_apply]
                by_cases h : x = l₁
                · subst h; simp [m', k]
                · simp only [m', Finsupp.erase_ne h, Finsupp.single_apply, Ne.symm h, ↓reduceIte,
                    add_zero]
              have hdeg_m' : m'.degree + k = m.degree := by
                have := congrArg Finsupp.degree hm_eq
                rw [map_add, Finsupp.degree_single] at this; exact this
              have heq : q * (X l₁ * (monomial m c - monomial m' c)) =
                  ∑ j ∈ range k, (q * monomial (m' + Finsupp.single l₁ j) c) * boolAxiom l₁ := by
                have hxk : (X l₁ : MvPolynomial (Literal W) ℝ) ^ k =
                    monomial (Finsupp.single l₁ k) 1 := by
                  rw [X, monomial_pow, one_pow]; simp
                have hpow : X l₁ * (monomial m c - monomial m' c) =
                    monomial m' c * (X l₁ ^ k - 1) * X l₁ := by
                  have hmc : monomial m c = monomial m' c * X l₁ ^ k := by
                    rw [← hm_eq, hxk, monomial_mul_monomial, mul_one]
                  rw [hmc]; ring
                have hrearr : monomial m' c * ((∑ j ∈ range k, X l₁ ^ j) * (X l₁ - 1)) * X l₁ =
                    (∑ j ∈ range k, monomial m' c * X l₁ ^ j) * boolAxiom l₁ := by
                  rw [← Finset.mul_sum, boolAxiom]; ring
                rw [hpow, pow_sub_one_sos, hrearr, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                have hxj : (X l₁ : MvPolynomial (Literal W) ℝ) ^ j =
                    monomial (Finsupp.single l₁ j) 1 := by
                  rw [X, monomial_pow, one_pow]; simp
                rw [hxj, monomial_mul_monomial, mul_one, mul_assoc]
              rw [heq, map_sum]
              refine Finset.sum_eq_zero fun j hj => ?_
              have hjk : j < k := mem_range.1 hj
              refine E.map_mul_eq_zero _ hbool _ ?_
              have hmj : (monomial (m' + Finsupp.single l₁ j) c :
                  MvPolynomial (Literal W) ℝ).totalDegree ≤ m'.degree + j := by
                refine (totalDegree_monomial_le _ _).trans ?_
                change (m' + Finsupp.single l₁ j).degree ≤ m'.degree + j
                rw [map_add, Finsupp.degree_single]
              have h1 := totalDegree_mul q (monomial (m' + Finsupp.single l₁ j) c)
              have h2 := totalDegree_boolAxiom_le (R := ℝ) (w₀, !c₀)
              exact (totalDegree_mul _ _).trans (by omega)
            · have herase : m.erase l₁ = m := Finsupp.erase_of_notMem_support hl1
              rw [herase, sub_self, mul_zero, mul_zero, map_zero]
        have hdiff_f : E.toLinearMap (q * (X l₁ * (f - sosRestrictSub w₀ (!c₀) f))) = 0 := by
          have hexp : q * (X l₁ * (f - sosRestrictSub w₀ (!c₀) f)) =
              ∑ m ∈ f.support, q * (X l₁ * (monomial m (f.coeff m) -
                sosRestrictSub w₀ (!c₀) (monomial m (f.coeff m)))) := by
            conv_lhs => rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
              Finset.mul_sum]
          rw [hexp, map_sum]
          exact Finset.sum_eq_zero fun m hm =>
            hdiff_mon m (f.coeff m) ((le_totalDegree hm).trans (hdeg_F f hf))
        have heq_all : X l₁ * (q * sosRestrictSub w₀ (!c₀) f) =
            (X l₁ * q) * f - q * (X l₁ * (f - sosRestrictSub w₀ (!c₀) f)) := by
          ring
        rw [heq_all, map_sub, hmain_f, hdiff_f, sub_self, mul_zero]

private theorem condPseudoExpectation_apply {W : Type*} [DecidableEq W]
    {F : List (MvPolynomial (Literal W) ℝ)} {D : ℕ}
    (E : SOS.PseudoExpectation F D) {w₀ : W} {c₀ : Bool} (hD4 : 4 ≤ D)
    (hdeg_F : ∀ f ∈ F, f.totalDegree ≤ 3)
    (hbool : boolAxiom (w₀, !c₀) ∈ F) (hcomp : PCR.complementAxiom w₀ ∈ F)
    (hpos : 0 < E.toLinearMap (X (w₀, !c₀))) (p : MvPolynomial (Literal W) ℝ) :
    (condPseudoExpectation E hD4 hdeg_F hbool hcomp hpos).toLinearMap p =
      (E.toLinearMap (X (w₀, !c₀)))⁻¹ * E.toLinearMap (X (w₀, !c₀) * p) :=
  rfl

/-! ### Dual Atserias–Hakoniemi (2019) conditioning loop for SoS -/

private noncomputable def sosWideMonomials {V : Type*} (d : ℕ) (p : MvPolynomial V ℝ) :
    Finset (V →₀ ℕ) :=
  p.support.filter fun m => d < m.support.card

private noncomputable def sosWideCount {V : Type*} (d : ℕ)
    (L : List (MvPolynomial V ℝ)) : ℕ :=
  (L.map fun p => (sosWideMonomials d p).card).sum

private noncomputable def sosWideHits {V : Type*} (d : ℕ)
    (L : List (MvPolynomial V ℝ)) (l : V) : ℕ :=
  (L.map fun p => ((sosWideMonomials d p).filter fun m => m l ≠ 0).card).sum

private theorem sosWideCount_restrictSub_le {W : Type*} [DecidableEq W]
    (w₀ : W) (b : Bool) (d : ℕ) (L : List (MvPolynomial (Literal W) ℝ)) :
    sosWideCount d (L.map (sosRestrictSub w₀ b)) + sosWideHits d L (w₀, !b) ≤
      sosWideCount d L := by
  classical
  have hline : ∀ p : MvPolynomial (Literal W) ℝ,
      (sosWideMonomials d (sosRestrictSub w₀ b p)).card +
        ((sosWideMonomials d p).filter fun m => m (w₀, !b) ≠ 0).card ≤
      (sosWideMonomials d p).card := by
    intro p
    let Skeep := (sosWideMonomials d p).filter fun m => m (w₀, !b) = 0
    let Skill := (sosWideMonomials d p).filter fun m => m (w₀, !b) ≠ 0
    have hpart : Skeep.card + Skill.card = (sosWideMonomials d p).card := by
      simp only [Skeep, Skill, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ m ∈ sosWideMonomials d p,
          (if m (w₀, !b) = 0 then 1 else 0) + (if m (w₀, !b) ≠ 0 then 1 else 0) = 1 := by
        intro m _; by_cases h : m (w₀, !b) = 0 <;> simp [h]
      rw [Finset.sum_congr rfl h1]; simp
    have hsub : sosWideMonomials d (sosRestrictSub w₀ b p) ⊆
        Skeep.image (fun m => m.erase (w₀, b)) := by
      intro m' hm'
      have hm'_s : m' ∈ (sosRestrictSub w₀ b p).support := (mem_filter.1 hm').1
      have hm'_d : d < m'.support.card := (mem_filter.1 hm').2
      rw [p.as_sum, map_sum] at hm'_s
      obtain ⟨m, hm, hm'_sub⟩ := mem_biUnion.1 (support_sum hm'_s)
      rw [sosRestrictSub_monomial] at hm'_sub
      split_ifs at hm'_sub with hneg
      · simp at hm'_sub
      · have hm'_eq : m' = m.erase (w₀, b) := mem_singleton.1 (support_monomial_subset hm'_sub)
        refine mem_image.2 ⟨m, mem_filter.2 ⟨mem_filter.2 ⟨hm, ?_⟩,
          Finsupp.notMem_support_iff.1 hneg⟩, hm'_eq.symm⟩
        have hle : m'.support.card ≤ m.support.card := by
          rw [hm'_eq, Finsupp.support_erase]; exact Finset.card_erase_le
        omega
    have hcard : (sosWideMonomials d (sosRestrictSub w₀ b p)).card ≤ Skeep.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    dsimp only [Skill] at hpart
    omega
  induction L with
  | nil => simp [sosWideCount, sosWideHits]
  | cons p tl ih =>
    simp only [List.map_cons, sosWideCount, sosWideHits, List.sum_cons] at ih ⊢
    have hp := hline p
    omega

private theorem sos_exists_heavy_literal {W : Type*}
    {U : Finset W} {L : List (MvPolynomial (Literal W) ℝ)} {d : ℕ}
    (hU : ∀ p ∈ L, ∀ m ∈ p.support, ∀ l ∈ m.support, l.1 ∈ U)
    (hk : 0 < sosWideCount d L) :
    ∃ l₀ : Literal W, l₀.1 ∈ U ∧ d * sosWideCount d L ≤ 2 * #U * sosWideHits d L l₀ := by
  classical
  let Lits : Finset (Literal W) := U.biUnion fun w => {(w, true), (w, false)}
  have hLits_card : #Lits ≤ 2 * #U := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ w ∈ U, #({(w, true), (w, false)} : Finset (Literal W))
        ≤ ∑ _ ∈ U, 2 := sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * #U := by simp [Nat.mul_comm]
  have hmem_Lits : ∀ p ∈ L, ∀ m ∈ p.support, m.support ⊆ Lits := by
    intro p hp m hm l hl
    refine mem_biUnion.2 ⟨l.1, hU p hp m hm l hl, ?_⟩
    rcases l with ⟨w, _ | _⟩ <;> simp
  have hsum_ge : (d + 1) * sosWideCount d L ≤ ∑ l ∈ Lits, sosWideHits d L l := by
    have hline : ∀ p ∈ L,
        (d + 1) * (sosWideMonomials d p).card ≤
          ∑ l ∈ Lits, ((sosWideMonomials d p).filter fun m => m l ≠ 0).card := by
      intro p hp
      have hswap : ∑ l ∈ Lits, ((sosWideMonomials d p).filter fun m => m l ≠ 0).card =
          ∑ m ∈ sosWideMonomials d p, (Lits.filter fun l => m l ≠ 0).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      calc (d + 1) * (sosWideMonomials d p).card
          = ∑ _ ∈ sosWideMonomials d p, (d + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ m ∈ sosWideMonomials d p, (Lits.filter fun l => m l ≠ 0).card := by
            refine sum_le_sum fun m hm => ?_
            have hfilt : Lits.filter (fun l => m l ≠ 0) = m.support := by
              ext l
              simp only [mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
              exact fun hl => hmem_Lits p hp m (mem_filter.1 hm).1 (Finsupp.mem_support_iff.2 hl)
            rw [hfilt]
            exact (mem_filter.1 hm).2
    clear hLits_card hk
    induction L with
    | nil => simp [sosWideCount, sosWideHits]
    | cons p tl ih =>
      simp only [sosWideCount, sosWideHits, List.map_cons, List.sum_cons, Nat.mul_add]
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (hline p List.mem_cons_self)
        (ih (fun q hq => hU q (List.mem_cons_of_mem _ hq))
          (fun q hq => hmem_Lits q (List.mem_cons_of_mem _ hq))
          (fun q hq => hline q (List.mem_cons_of_mem _ hq)))
  have hLits_ne : Lits.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_ge
    have hpos : 0 < (d + 1) * sosWideCount d L := Nat.mul_pos (Nat.succ_pos d) hk
    omega
  obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image Lits (sosWideHits d L) hLits_ne
  have hsum_le : ∑ l ∈ Lits, sosWideHits d L l ≤ #Lits * sosWideHits d L l₀ := by
    calc ∑ l ∈ Lits, sosWideHits d L l
        ≤ ∑ _ ∈ Lits, sosWideHits d L l₀ := sum_le_sum fun l hl => hmax l hl
      _ = #Lits * sosWideHits d L l₀ := by simp
  have hl₀_U : l₀.1 ∈ U := by
    obtain ⟨w, hw, hmem⟩ := mem_biUnion.1 hl₀
    rcases mem_insert.1 hmem with rfl | h2
    · exact hw
    · rw [mem_singleton.1 h2]; exact hw
  refine ⟨l₀, hl₀_U, ?_⟩
  have h1 : d * sosWideCount d L ≤ (d + 1) * sosWideCount d L :=
    Nat.mul_le_mul_right _ (Nat.le_succ d)
  have h2 : #Lits * sosWideHits d L l₀ ≤ 2 * #U * sosWideHits d L l₀ :=
    Nat.mul_le_mul_right _ hLits_card
  omega

/-- Terminal contradiction when all multipliers `g i` and squares `sq` have no wide monomials
(`m.support.card ≤ d`), `E` is a degree-`D` pseudo-expectation for `F_A`, and `ρ_B` is a
zero-preserving Case-B restriction with `2 * d + 6 ≤ D`. -/
private theorem sos_terminal_contradiction {W : Type*}
    {F_A : List (MvPolynomial (Literal W) ℝ)} {D d : ℕ}
    (hD : 2 * d + 6 ≤ D)
    (E : SOS.PseudoExpectation F_A D)
    (hdeg_F : ∀ f ∈ F_A, f.totalDegree ≤ 3)
    (hbool_F : ∀ f ∈ F_A, ∀ m ∈ f.support, ∀ l ∈ m.support, boolAxiom l ∈ F_A)
    (ρ_B : MvPolynomial (Literal W) ℝ →ₐ[ℝ] MvPolynomial (Literal W) ℝ)
    (hρB_lit : ∀ l : Literal W,
      (ρ_B (X l) = 0 ∧ E.toLinearMap (X l) = 0 ∧ boolAxiom l ∈ F_A) ∨
      (ρ_B (X l) = 1 ∧ E.toLinearMap (X l.negate) = 0 ∧
        boolAxiom l.negate ∈ F_A ∧ PCR.complementAxiom l.1 ∈ F_A) ∨
      (ρ_B (X l) = X l))
    (g : Fin F_A.length → MvPolynomial (Literal W) ℝ)
    (sq : List (ℝ × MvPolynomial (Literal W) ℝ))
    (hbool_g : ∀ i, ∀ m ∈ (g i).support, ∀ l ∈ m.support, boolAxiom l ∈ F_A)
    (hbool_sq : ∀ p ∈ sq, ∀ m ∈ p.2.support, ∀ l ∈ m.support, boolAxiom l ∈ F_A)
    (hw : ∀ p ∈ sq, 0 ≤ p.1)
    (hg_w : ∀ i, ∀ m ∈ (g i).support, m.support.card ≤ d)
    (hsq_w : ∀ p ∈ sq, ∀ m ∈ p.2.support, m.support.card ≤ d)
    (heq : ∑ i : Fin F_A.length, g i * ρ_B (F_A.get i) +
      (sq.map fun p => C p.1 * p.2 ^ 2).sum = -1) : False := by
  classical
  have hρB_deg : ∀ p, (ρ_B p).totalDegree ≤ p.totalDegree := fun p => by
    have h1 : ∀ l : Literal W, (ρ_B (X l)).totalDegree ≤ 1 := fun l => by
      rcases hρB_lit l with ⟨h0, _⟩ | ⟨h1, _⟩ | hX
      · simp [h0]
      · simp [h1]
      · rw [hX]; exact totalDegree_X_le_one_sos l
    have haev : ρ_B = aeval (R := ℝ) (fun l => ρ_B (X l)) := by
      ext l; simp
    rw [haev]
    exact (totalDegree_aeval_le_mul_sos (fun l => ρ_B (X l)) h1 p).trans (by rw [one_mul])
  have hρB_bool : ∀ p, (∀ m ∈ p.support, ∀ l ∈ m.support, boolAxiom l ∈ F_A) →
      ∀ m ∈ (ρ_B p).support, ∀ l ∈ m.support, boolAxiom l ∈ F_A := by
    intro p hp m hm l hl
    have haev : ρ_B = aeval (R := ℝ) (fun x => ρ_B (X x)) := by ext x; simp
    rw [haev, p.as_sum, map_sum] at hm
    obtain ⟨m0, hm0, hm_sub⟩ := mem_biUnion.1 (support_sum hm)
    rw [aeval_monomial, algebraMap_eq] at hm_sub
    have hprod_b : ∀ (s : Finset (Literal W)), (∀ x ∈ s, boolAxiom x ∈ F_A) →
        ∀ m' ∈ (∏ x ∈ s, ρ_B (X x) ^ m0 x).support, ∀ y ∈ m'.support, boolAxiom y ∈ F_A := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ m' hm' y hy
        simp only [Finset.prod_empty] at hm'
        have hm0' : m' = 0 := mem_singleton.1 (support_monomial_subset
          (by rwa [show (1 : MvPolynomial (Literal W) ℝ) = monomial 0 1 from rfl] at hm'))
        subst hm0'; simp at hy
      | @insert x t hxt ih =>
        intro hs m' hm' y hy
        rw [Finset.prod_insert hxt] at hm'
        obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 (support_mul _ _ hm')
        rw [← hab] at hy
        rcases mem_union.1 (Finsupp.support_add hy) with hya | hyb
        · rcases hρB_lit x with ⟨h0, _⟩ | ⟨h1, _⟩ | hX
          · rw [h0] at ha
            by_cases hmx : m0 x = 0
            · rw [hmx, pow_zero] at ha
              have ha0 : a = 0 := mem_singleton.1 (support_monomial_subset
                (by rwa [show (1 : MvPolynomial (Literal W) ℝ) = monomial 0 1 from rfl] at ha))
              subst ha0; simp at hya
            · rw [zero_pow hmx] at ha; simp at ha
          · rw [h1, one_pow] at ha
            have ha0 : a = 0 := mem_singleton.1 (support_monomial_subset
              (by rwa [show (1 : MvPolynomial (Literal W) ℝ) = monomial 0 1 from rfl] at ha))
            subst ha0; simp at hya
          · rw [hX, X, monomial_pow, one_pow, Finsupp.smul_single] at ha
            have ha_eq : a = Finsupp.single x (m0 x * 1) :=
              mem_singleton.1 (support_monomial_subset ha)
            subst ha_eq
            have hyx : y = x := by
              by_contra hne
              have := Finsupp.mem_support_iff.1 hya
              simp [Ne.symm hne] at this
            rw [hyx]; exact hs x (mem_insert_self x t)
        · exact ih (fun z hz => hs z (mem_insert_of_mem hz)) b hb y hyb
    rw [C_mul'] at hm_sub
    exact hprod_b m0.support (hp m0 hm0) m (support_smul hm_sub) l hl
  -- Step 1: Show `E (q * (f - ρ_B f)) = 0` for `q.totalDegree ≤ d`, `f.totalDegree ≤ 3`.
  have hdiff_mon : ∀ (s : Multiset (Literal W)) (c : ℝ) (q : MvPolynomial (Literal W) ℝ),
      q.totalDegree + s.card ≤ d + 3 →
      E.toLinearMap (q * (monomial s.toFinsupp c - ρ_B (monomial s.toFinsupp c))) = 0 := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro c q _
      rw [Multiset.toFinsupp_zero, monomial_zero', ← algebraMap_eq, AlgHom.commutes, sub_self,
        mul_zero, map_zero]
    | cons l t ih =>
      intro c q hdeg_qt
      rw [Multiset.card_cons] at hdeg_qt
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      let P := monomial t.toFinsupp c
      have hmon_eq : monomial (Finsupp.single l 1 + t.toFinsupp) c = X l * P := by
        rw [monomial_single_add, pow_one]
      rw [hmon_eq, map_mul ρ_B]
      have hsplit : q * (X l * P - ρ_B (X l) * ρ_B P) =
          (q * P) * (X l - ρ_B (X l)) + (q * ρ_B (X l)) * (P - ρ_B P) := by ring
      rw [hsplit, map_add]
      have hPdeg : P.totalDegree ≤ t.card := by
        refine (totalDegree_monomial_le _ _).trans ?_
        have h := Finsupp.card_toMultiset t.toFinsupp
        rw [Multiset.toFinsupp_toMultiset] at h
        exact le_of_eq h.symm
      have hqP_deg : (q * P).totalDegree ≤ d + 2 :=
        (totalDegree_mul q P).trans (by omega)
      have hterm1 : E.toLinearMap ((q * P) * (X l - ρ_B (X l))) = 0 := by
        rcases hρB_lit l with ⟨h0, hE0, hb⟩ | ⟨h1, hE0, hb, hcomp⟩ | hX
        · rw [h0, sub_zero]
          exact pseudoExpectation_mul_X_eq_zero E (by omega) hb hE0 (by omega)
        · have hcomp_eq : PCR.complementAxiom (R := ℝ) l.1 = X l + X l.negate - 1 := by
            rcases l with ⟨w, _ | _⟩
            · simp only [PCR.complementAxiom, Std.Sat.Literal.negate, Bool.not_false]; ring
            · simp only [PCR.complementAxiom, Std.Sat.Literal.negate, Bool.not_true]
          have hsub : X l - 1 = PCR.complementAxiom (R := ℝ) l.1 - X l.negate := by
            rw [hcomp_eq]; ring
          rw [h1, hsub, mul_sub, map_sub]
          have ha : E.toLinearMap ((q * P) * PCR.complementAxiom l.1) = 0 :=
            E.map_mul_eq_zero _ hcomp (q * P) ((totalDegree_mul _ _).trans
              ((Nat.add_le_add hqP_deg (PCR.totalDegree_complementAxiom_le l.1)).trans (by omega)))
          have hb' : E.toLinearMap ((q * P) * X l.negate) = 0 :=
            pseudoExpectation_mul_X_eq_zero E (by omega) hb hE0 (by omega)
          rw [ha, hb', sub_self]
        · rw [hX, sub_self, mul_zero, map_zero]
      have hterm2 : E.toLinearMap ((q * ρ_B (X l)) * (P - ρ_B P)) = 0 := by
        rcases hρB_lit l with ⟨h0, _⟩ | ⟨h1, _⟩ | hX
        · rw [h0, mul_zero, zero_mul, map_zero]
        · rw [h1, mul_one]; exact ih c q (by omega)
        · rw [hX]
          refine ih c (q * X l) ?_
          have := (totalDegree_mul q (X l)).trans
            (Nat.add_le_add_left (totalDegree_X_le_one_sos l) _)
          omega
      rw [hterm1, hterm2, add_zero]
  have hdiff_f : ∀ (q f : MvPolynomial (Literal W) ℝ), q.totalDegree ≤ d → f.totalDegree ≤ 3 →
      E.toLinearMap (q * (f - ρ_B f)) = 0 := by
    intro q f hq hf
    have hexp : q * (f - ρ_B f) =
        ∑ m ∈ f.support, q * (monomial m (f.coeff m) - ρ_B (monomial m (f.coeff m))) := by
      conv_lhs => rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hexp, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm3 : m.toMultiset.card ≤ 3 := by
      rw [Finsupp.card_toMultiset]; exact (le_totalDegree hm).trans hf
    have h := hdiff_mon m.toMultiset (f.coeff m) q (by omega)
    rwa [Finsupp.toMultiset_toFinsupp] at h
  -- Step 2: Apply `mlSos` to `heq` and then evaluate `E`.
  have hml_eq := congrArg mlSos heq
  rw [mlSos_add, mlSos_finset_sum, mlSos_list_sum, mlSos_neg, mlSos_one] at hml_eq
  have hE_eq := congrArg E.toLinearMap hml_eq
  rw [map_add, map_sum, map_list_sum, List.map_map, map_neg, E.map_one] at hE_eq
  have hbool_mul : ∀ (P₁ P₂ : MvPolynomial (Literal W) ℝ),
      (∀ m ∈ P₁.support, ∀ l ∈ m.support, boolAxiom l ∈ F_A) →
      (∀ m ∈ P₂.support, ∀ l ∈ m.support, boolAxiom l ∈ F_A) →
      ∀ m ∈ (P₁ * P₂).support, ∀ l ∈ m.support, boolAxiom l ∈ F_A := by
    intro P₁ P₂ h1 h2 m hm l hl
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 (support_mul P₁ P₂ hm)
    rw [← hab] at hl
    rcases mem_union.1 (Finsupp.support_add hl) with hla | hlb
    · exact h1 a ha l hla
    · exact h2 b hb l hlb
  have hbool_ml : ∀ (P : MvPolynomial (Literal W) ℝ),
      (∀ m ∈ P.support, ∀ l ∈ m.support, boolAxiom l ∈ F_A) →
      ∀ m ∈ (mlSos P).support, ∀ l ∈ m.support, boolAxiom l ∈ F_A := by
    intro P hP m hm l hl
    rw [mlSos] at hm
    obtain ⟨m0, hm0, hm_sub⟩ := mem_biUnion.1 (support_sum hm)
    have hmeq : m = radSos m0 := mem_singleton.1 (support_monomial_subset hm_sub)
    subst hmeq
    rw [radSos_support] at hl
    exact hP m0 hm0 l hl
  have hsum_zero : ∑ i : Fin F_A.length, E.toLinearMap (mlSos (g i * ρ_B (F_A.get i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mlSos_mul_left]
    let q := mlSos (g i)
    let f := F_A.get i
    have hq_deg : q.totalDegree ≤ d := totalDegree_mlSos_le (hg_w i)
    have hf_deg : f.totalDegree ≤ 3 := hdeg_F f (List.get_mem F_A i)
    have hqf_deg : (q * ρ_B f).totalDegree ≤ D :=
      (totalDegree_mul q (ρ_B f)).trans ((Nat.add_le_add hq_deg ((hρB_deg f).trans hf_deg)).trans
        (by omega))
    have hqf_bool : ∀ m ∈ (q * ρ_B f).support, ∀ l ∈ m.support, boolAxiom l ∈ F_A :=
      hbool_mul q (ρ_B f) (hbool_ml (g i) (hbool_g i))
        (hρB_bool f (hbool_F f (List.get_mem F_A i)))
    rw [pseudoExpectation_mlSos_eq E (q * ρ_B f) hqf_deg hqf_bool]
    have hsplit : q * ρ_B f = q * f - q * (f - ρ_B f) := by ring
    rw [hsplit, map_sub]
    have h1 : E.toLinearMap (q * f) = 0 :=
      E.map_mul_eq_zero f (List.get_mem F_A i) q
        ((totalDegree_mul q f).trans ((Nat.add_le_add hq_deg hf_deg).trans (by omega)))
    have h2 : E.toLinearMap (q * (f - ρ_B f)) = 0 := hdiff_f q f hq_deg hf_deg
    rw [h1, h2, sub_self]
  have hsq_nonneg : 0 ≤ ((sq.map fun p => C p.1 * p.2 ^ 2).map (E.toLinearMap ∘ mlSos)).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨⟨c, s⟩, hcs, rfl⟩ := List.mem_map.1 hy
    simp only [Function.comp_apply]
    rw [mlSos_C_mul, C_mul', map_smul, smul_eq_mul]
    have hsq_ml : mlSos (s ^ 2) = mlSos ((mlSos s) ^ 2) := by
      rw [pow_two, pow_two, mlSos_mul_congr]
    rw [hsq_ml]
    have hs_deg : (mlSos s).totalDegree ≤ d := totalDegree_mlSos_le (hsq_w (c, s) hcs)
    have hs2_deg : ((mlSos s) ^ 2).totalDegree ≤ D :=
      (totalDegree_pow_le_sos (mlSos s) 2).trans (by omega)
    have hs2_bool : ∀ m ∈ ((mlSos s) ^ 2).support, ∀ l ∈ m.support, boolAxiom l ∈ F_A := by
      rw [pow_two]
      exact hbool_mul _ _ (hbool_ml s (hbool_sq (c, s) hcs)) (hbool_ml s (hbool_sq (c, s) hcs))
    rw [pseudoExpectation_mlSos_eq E ((mlSos s) ^ 2) hs2_deg hs2_bool]
    exact mul_nonneg (hw (c, s) hcs) (E.map_sq_nonneg (mlSos s) (by omega))
  rw [hsum_zero, zero_add] at hE_eq
  linarith

/-- Core dual Atserias–Hakoniemi induction on `(r, #U)`. -/
private theorem sos_ah_induction {W : Type*} {B d : ℕ} (hd0 : 0 < d) (hdB : d ≤ 2 * B) :
    ∀ (r m : ℕ) (U : Finset W)
      (F_A : List (MvPolynomial (Literal W) ℝ)) (D : ℕ)
      (E : SOS.PseudoExpectation F_A D)
      (ρ_B : MvPolynomial (Literal W) ℝ →ₐ[ℝ] MvPolynomial (Literal W) ℝ)
      (g : Fin F_A.length → MvPolynomial (Literal W) ℝ)
      (sq : List (ℝ × MvPolynomial (Literal W) ℝ)),
      #U ≤ m → #U ≤ B → 4 * r + 2 * d + 6 ≤ D →
      (∀ f ∈ F_A, f.totalDegree ≤ 3) →
      (∀ f ∈ F_A, ∀ mon ∈ f.support, ∀ l ∈ mon.support, boolAxiom l ∈ F_A) →
      (∀ w ∈ U, ∀ b : Bool, boolAxiom (w, b) ∈ F_A) →
      (∀ w ∈ U, PCR.complementAxiom w ∈ F_A) →
      (∀ l : Literal W,
        (ρ_B (X l) = 0 ∧ E.toLinearMap (X l) = 0 ∧ boolAxiom l ∈ F_A) ∨
        (ρ_B (X l) = 1 ∧ E.toLinearMap (X l.negate) = 0 ∧
          boolAxiom l.negate ∈ F_A ∧ PCR.complementAxiom l.1 ∈ F_A) ∨
        (ρ_B (X l) = X l)) →
      (∀ w ∈ U, ∀ b : Bool, ρ_B (X (w, b)) = X (w, b)) →
      (∀ i, ∀ mon ∈ (g i).support, ∀ l ∈ mon.support, l.1 ∈ U) →
      (∀ p ∈ sq, ∀ mon ∈ p.2.support, ∀ l ∈ mon.support, l.1 ∈ U) →
      (∀ p ∈ sq, 0 ≤ p.1) →
      (∑ i : Fin F_A.length, g i * ρ_B (F_A.get i) +
        (sq.map fun p => C p.1 * p.2 ^ 2).sum = -1) →
      (2 * B - d) ^ r *
        sosWideCount d (List.ofFn g ++ sq.map Prod.snd) < (2 * B) ^ r →
      False := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ U F_A D E ρ_B g sq _ _ hD hdeg_F hbool_F hbool_U _ hρB_lit _ hg_U hsq_U hw heq hbound
    simp only [pow_zero, one_mul] at hbound
    have hzero : sosWideCount d (List.ofFn g ++ sq.map Prod.snd) = 0 := by omega
    have hnowide : ∀ p ∈ List.ofFn g ++ sq.map Prod.snd, ∀ mon ∈ p.support, mon.support.card ≤
      d := by
      intro p hp mon hmon
      by_contra hgt; push Not at hgt
      have hpos : 0 < (sosWideMonomials d p).card :=
        Finset.card_pos.2 ⟨mon, mem_filter.2 ⟨hmon, hgt⟩⟩
      have hle : (sosWideMonomials d p).card ≤
          sosWideCount d (List.ofFn g ++ sq.map Prod.snd) :=
        List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩)
      omega
    exact sos_terminal_contradiction (by omega) E hdeg_F hbool_F ρ_B hρB_lit g sq
      (fun i mon hmon l hl => hbool_U l.1 (hg_U i mon hmon l hl) l.2)
      (fun p hp mon hmon l hl => hbool_U l.1 (hsq_U p hp mon hmon l hl) l.2)
      hw
      (fun i => hnowide (g i) (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩)))
      (fun p hp => hnowide p.2 (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)))
      heq
  | succ r ihr =>
    intro m
    induction m with
    | zero =>
      intro U F_A D E ρ_B g sq hUm _ hD hdeg_F hbool_F hbool_U _ hρB_lit _ hg_U hsq_U hw heq _
      have hUempty : U = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hUm)
      have hg_w : ∀ i, ∀ mon ∈ (g i).support, mon.support.card ≤ d := by
        intro i mon hmon
        have hms : mon.support = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl; have := hg_U i mon hmon l hl; rw [hUempty] at this; simp at this
        rw [hms, Finset.card_empty]; omega
      have hsq_w : ∀ p ∈ sq, ∀ mon ∈ p.2.support, mon.support.card ≤ d := by
        intro p hp mon hmon
        have hms : mon.support = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl; have := hsq_U p hp mon hmon l hl; rw [hUempty] at this; simp at this
        rw [hms, Finset.card_empty]; omega
      exact sos_terminal_contradiction (by omega) E hdeg_F hbool_F ρ_B hρB_lit g sq
        (fun i mon hmon l hl => hbool_U l.1 (hg_U i mon hmon l hl) l.2)
        (fun p hp mon hmon l hl => hbool_U l.1 (hsq_U p hp mon hmon l hl) l.2)
        hw hg_w hsq_w heq
    | succ m ihm =>
      intro U F_A D E ρ_B g sq hUm hUB hD hdeg_F hbool_F hbool_U hcomp_U hρB_lit hρB_U
        hg_U hsq_U hw heq hbound
      let allPolys := List.ofFn g ++ sq.map Prod.snd
      by_cases hk0 : sosWideCount d allPolys = 0
      · have hnowide : ∀ p ∈ allPolys, ∀ mon ∈ p.support, mon.support.card ≤ d := by
          intro p hp mon hmon
          by_contra hgt; push Not at hgt
          have hpos : 0 < (sosWideMonomials d p).card :=
            Finset.card_pos.2 ⟨mon, mem_filter.2 ⟨hmon, hgt⟩⟩
          have hle : (sosWideMonomials d p).card ≤ sosWideCount d allPolys :=
            List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩)
          omega
        exact sos_terminal_contradiction (by omega) E hdeg_F hbool_F ρ_B hρB_lit g sq
          (fun i mon hmon l hl => hbool_U l.1 (hg_U i mon hmon l hl) l.2)
          (fun p hp mon hmon l hl => hbool_U l.1 (hsq_U p hp mon hmon l hl) l.2)
          hw
          (fun i => hnowide (g i) (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩)))
          (fun p hp => hnowide p.2 (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)))
          heq
      · have hkpos : 0 < sosWideCount d allPolys := Nat.pos_of_ne_zero hk0
        have hall_U : ∀ p ∈ allPolys, ∀ mon ∈ p.support, ∀ l ∈ mon.support, l.1 ∈ U := by
          intro p hp
          rcases List.mem_append.1 hp with hp1 | hp2
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp1; exact hg_U i
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp2; exact hsq_U q hq
        obtain ⟨⟨w₀, c₀⟩, hw₀, hheavy⟩ := sos_exists_heavy_literal hall_U hkpos
        dsimp only at hw₀
        have hheavyB : d * sosWideCount d allPolys ≤ 2 * B * sosWideHits d allPolys (w₀, c₀) :=
          hheavy.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hUB))
        let U' := U.erase w₀
        have hU'_card : #U' ≤ m := by
          have := Finset.card_erase_add_one hw₀; change #(U.erase w₀) ≤ m; omega
        have hU'_B : #U' ≤ B := (Finset.card_erase_le).trans hUB
        have hnonneg_l1 : 0 ≤ E.toLinearMap (X (w₀, !c₀)) :=
          pseudoExpectation_X_nonneg E (by omega) (hbool_U w₀ hw₀ (!c₀))
        rcases lt_or_eq_of_le hnonneg_l1 with hpos_l1 | hzero_l1
        · -- Case A: `0 < E (X (w₀, !c₀))`: condition `E` on `w₀ ↦ !c₀`,
          -- dropping `r + 1 → r` and `D → D - 4`.
          let σ₁ := sosRestrictSub w₀ (!c₀)
          let F_A' := F_A.map σ₁
          have hlen_eq : F_A'.length = F_A.length := List.length_map _
          let E' := condPseudoExpectation E (by omega : 4 ≤ D) hdeg_F (hbool_U w₀ hw₀ (!c₀))
            (hcomp_U w₀ hw₀) hpos_l1
          let g' : Fin F_A'.length → MvPolynomial (Literal W) ℝ :=
            fun i => σ₁ (g (i.cast hlen_eq))
          let sq' : List (ℝ × MvPolynomial (Literal W) ℝ) :=
            sq.map fun p => (p.1, σ₁ p.2)
          have hcomm : σ₁.comp ρ_B = ρ_B.comp σ₁ := by
            refine MvPolynomial.algHom_ext fun l => ?_
            simp only [AlgHom.comp_apply]
            by_cases hlw : l.1 = w₀
            · rcases l with ⟨w, b⟩; dsimp only at hlw; subst w
              rw [hρB_U w₀ hw₀ b]
              change σ₁ (X (w₀, b)) = ρ_B (σ₁ (X (w₀, b)))
              rw [show σ₁ (X (w₀, b)) = sosRestrictLit w₀ (!c₀) (w₀, b) from aeval_X _ _]
              dsimp only [sosRestrictLit]
              simp only [↓reduceIte]
              split_ifs <;> simp
            · have hσX : σ₁ (X l) = X l := by simp [σ₁, sosRestrictSub, sosRestrictLit, hlw]
              rw [hσX]
              rcases hρB_lit l with ⟨h0, _⟩ | ⟨h1, _⟩ | hX
              · rw [h0, map_zero]
              · rw [h1, map_one]
              · rw [hX, hσX]
          have hcomm_apply : ∀ p, σ₁ (ρ_B p) = ρ_B (σ₁ p) := fun p =>
            congrArg (fun f => f p) hcomm
          have heq' : ∑ i : Fin F_A'.length, g' i * ρ_B (F_A'.get i) +
              (sq'.map fun p => C p.1 * p.2 ^ 2).sum = -1 := by
            have h1 := congrArg σ₁ heq
            rw [map_add, map_sum, map_list_sum, List.map_map, map_neg, map_one] at h1
            rw [← h1]
            congr 1
            · rw [← Equiv.sum_comp (finCongr hlen_eq)]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [g', map_mul, hcomm_apply]
              congr 2
              simp [F_A', List.get_eq_getElem]
            · simp only [sq', List.map_map]
              congr 1
              apply List.map_congr_left
              intro p _
              simp only [Function.comp_apply, map_mul, map_pow, σ₁, sosRestrictSub, aeval_C,
                algebraMap_eq]
          have hlist_eq : List.ofFn g' ++ sq'.map Prod.snd = allPolys.map σ₁ := by
            rw [List.map_append]
            congr 1
            · apply List.ext_getElem (by simp [g', hlen_eq])
              intro i h1 h2
              simp [g', List.getElem_ofFn]
            · simp [sq', List.map_map, Function.comp_def]
          have hwide1_step : 2 * B * sosWideCount d (allPolys.map σ₁) ≤
              (2 * B - d) * sosWideCount d allPolys := by
            have h1' := sosWideCount_restrictSub_le w₀ (!c₀) d allPolys
            simp only [Bool.not_not] at h1'
            have h2' : 2 * B * sosWideCount d (allPolys.map σ₁) +
                2 * B * sosWideHits d allPolys (w₀, c₀) ≤ 2 * B * sosWideCount d allPolys := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (2 * B) h1'
            have h3' : (2 * B - d) * sosWideCount d allPolys + d * sosWideCount d allPolys =
                2 * B * sosWideCount d allPolys := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hdB]
            omega
          have hbound1 : (2 * B - d) ^ r *
              sosWideCount d (List.ofFn g' ++ sq'.map Prod.snd) < (2 * B) ^ r := by
            rw [hlist_eq]
            have h2Bpos : 0 < 2 * B := by omega
            refine Nat.lt_of_mul_lt_mul_left (a := 2 * B) ?_
            calc 2 * B * ((2 * B - d) ^ r * sosWideCount d (allPolys.map σ₁))
                = (2 * B - d) ^ r * (2 * B * sosWideCount d (allPolys.map σ₁)) := by ring
              _ ≤ (2 * B - d) ^ r * ((2 * B - d) * sosWideCount d allPolys) :=
                  Nat.mul_le_mul_left _ hwide1_step
              _ = (2 * B - d) ^ (r + 1) * sosWideCount d allPolys := by rw [pow_succ]; ring
              _ < (2 * B) ^ (r + 1) := hbound
              _ = 2 * B * (2 * B) ^ r := by rw [pow_succ]; ring
          have hbool_ne : ∀ l : Literal W, l.1 ≠ w₀ → boolAxiom l ∈ F_A → boolAxiom l ∈ F_A' := by
            intro l hne hl
            refine List.mem_map.2 ⟨boolAxiom l, hl, ?_⟩
            simp [σ₁, sosRestrictSub, boolAxiom, sosRestrictLit, hne]
          have hcomp_ne : ∀ w : W, w ≠ w₀ → PCR.complementAxiom w ∈ F_A →
              PCR.complementAxiom w ∈ F_A' := by
            intro w hne hw_mem
            refine List.mem_map.2 ⟨PCR.complementAxiom w, hw_mem, ?_⟩
            simp [σ₁, sosRestrictSub, PCR.complementAxiom, sosRestrictLit, hne]
          refine ihr m U' F_A' (D - 4) E' ρ_B g' sq' hU'_card hU'_B (by omega)
            (fun f' hf' => by
              obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
              exact (totalDegree_sosRestrictSub_le w₀ (!c₀) f).trans (hdeg_F f hf))
            (fun f' hf' mon hmon l hl => by
              obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
              rw [f.as_sum, map_sum] at hmon
              obtain ⟨m0, hm0, hm_sub⟩ := mem_biUnion.1 (support_sum hmon)
              rw [sosRestrictSub_monomial] at hm_sub
              split_ifs at hm_sub with hneg
              · simp at hm_sub
              · have hmeq : mon = m0.erase (w₀, !c₀) :=
                  mem_singleton.1 (support_monomial_subset hm_sub)
                subst hmeq
                rw [Finsupp.support_erase] at hl
                have hne_b : l ≠ (w₀, !c₀) := (mem_erase.1 hl).1
                have hl_m0 : l ∈ m0.support := (mem_erase.1 hl).2
                have hne_w : l.1 ≠ w₀ := by
                  intro hw; rcases l with ⟨w, b'⟩; dsimp only at hw; subst w
                  cases b' <;> cases c₀
                  · exact hneg (by simpa using hl_m0)
                  · exact hne_b rfl
                  · exact hne_b rfl
                  · exact hneg (by simpa using hl_m0)
                exact hbool_ne l hne_w (hbool_F f hf m0 hm0 l hl_m0))
            (fun w hw b => hbool_ne (w, b) (mem_erase.1 hw).1 (hbool_U w (mem_erase.1 hw).2 b))
            (fun w hw => hcomp_ne w (mem_erase.1 hw).1 (hcomp_U w (mem_erase.1 hw).2))
            (fun l => by
              rcases hρB_lit l with ⟨h0, hE0, hb⟩ | ⟨h1, hE0, hb, hc⟩ | hX
              · have hne_w : l.1 ≠ w₀ := fun hw => by
                  have hX := hρB_U l.1 (hw ▸ hw₀) l.2
                  rw [h0] at hX
                  exact X_ne_zero l hX.symm
                refine Or.inl ⟨h0, ?_, hbool_ne l hne_w hb⟩
                rw [condPseudoExpectation_apply]
                have hcs := pseudoExpectation_mul_X_eq_zero E (by omega) hb hE0
                  (h := X (w₀, !c₀)) (by have := totalDegree_X_le_one_sos (R := ℝ) (w₀, !c₀); omega)
                rw [hcs, mul_zero]
              · have hne_w : l.1 ≠ w₀ := fun hw => by
                  have hX := hρB_U l.1 (hw ▸ hw₀) l.2
                  rw [h1] at hX
                  have hdeg := congrArg MvPolynomial.totalDegree hX
                  simp [totalDegree_X] at hdeg
                refine Or.inr (Or.inl ⟨h1, ?_, hbool_ne l.negate hne_w hb, hcomp_ne l.1 hne_w hc⟩)
                rw [condPseudoExpectation_apply]
                have hcs := pseudoExpectation_mul_X_eq_zero E (by omega) hb hE0
                  (h := X (w₀, !c₀)) (by have := totalDegree_X_le_one_sos (R := ℝ) (w₀, !c₀); omega)
                rw [hcs, mul_zero]
              · exact Or.inr (Or.inr hX))
            (fun w hw b => hρB_U w (mem_erase.1 hw).2 b)
            (fun i => sosRestrictSub_vars w₀ (!c₀) (hg_U _))
            (fun p hp => by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
              exact sosRestrictSub_vars w₀ (!c₀) (hsq_U q hq))
            (fun p hp => by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
              exact hw q hq)
            heq' hbound1
        · -- Case B: `E (X (w₀, !c₀)) = 0`: accumulate `w₀ ↦ c₀` in `ρ_B`,
          -- keeping `E`, `F_A`, `D`, and `r + 1`.
          have hE0_l1 : E.toLinearMap (X (w₀, !c₀)) = 0 := hzero_l1.symm
          let σ₂ := sosRestrictSub w₀ c₀
          let ρ_B' := σ₂.comp ρ_B
          let g' : Fin F_A.length → MvPolynomial (Literal W) ℝ := fun i => σ₂ (g i)
          let sq' : List (ℝ × MvPolynomial (Literal W) ℝ) := sq.map fun p => (p.1, σ₂ p.2)
          have heq' : ∑ i : Fin F_A.length, g' i * ρ_B' (F_A.get i) +
              (sq'.map fun p => C p.1 * p.2 ^ 2).sum = -1 := by
            have h1 := congrArg σ₂ heq
            rw [map_add, map_sum, map_list_sum, List.map_map, map_neg, map_one] at h1
            rw [← h1]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              simp [g', ρ_B', map_mul]
            · simp only [sq', List.map_map]
              congr 1
              apply List.map_congr_left
              intro p _
              simp only [Function.comp_apply, map_mul, map_pow, σ₂, sosRestrictSub, aeval_C,
                algebraMap_eq]
          have hlist_eq : List.ofFn g' ++ sq'.map Prod.snd = allPolys.map σ₂ := by
            rw [List.map_append]
            congr 1
            · apply List.ext_getElem (by simp [g'])
              intro i h1 h2; simp [g', List.getElem_ofFn]
            · simp [sq', List.map_map, Function.comp_def]
          have hwide2_le : sosWideCount d (List.ofFn g' ++ sq'.map Prod.snd) ≤
              sosWideCount d allPolys := by
            rw [hlist_eq]
            dsimp only [σ₂]
            have := sosWideCount_restrictSub_le w₀ c₀ d allPolys
            omega
          have hbound2 : (2 * B - d) ^ (r + 1) *
              sosWideCount d (List.ofFn g' ++ sq'.map Prod.snd) < (2 * B) ^ (r + 1) :=
            (Nat.mul_le_mul_left _ hwide2_le).trans_lt hbound
          refine ihm U' F_A D E ρ_B' g' sq' hU'_card hU'_B hD hdeg_F hbool_F
            (fun w hw b => hbool_U w (mem_erase.1 hw).2 b)
            (fun w hw => hcomp_U w (mem_erase.1 hw).2)
            (fun l => by
              change (σ₂ (ρ_B (X l)) = 0 ∧ _) ∨ (σ₂ (ρ_B (X l)) = 1 ∧ _) ∨ (σ₂ (ρ_B (X l)) = X l)
              by_cases hlw : l.1 = w₀
              · rcases l with ⟨w, b⟩; dsimp only at hlw; subst w
                rw [hρB_U w₀ hw₀ b]
                by_cases hbc : b = c₀
                · subst hbc
                  refine Or.inr (Or.inl ⟨by simp [σ₂, sosRestrictSub, sosRestrictLit], ?_, ?_,
                    hcomp_U w₀ hw₀⟩)
                  · simpa [Std.Sat.Literal.negate] using hE0_l1
                  · simpa [Std.Sat.Literal.negate] using hbool_U w₀ hw₀ (!b)
                · have hbe : b = !c₀ := by
                    cases b <;> cases c₀
                    · exact absurd rfl hbc
                    · rfl
                    · rfl
                    · exact absurd rfl hbc
                  subst hbe
                  refine Or.inl ⟨?_, hE0_l1, hbool_U w₀ hw₀ (!c₀)⟩
                  have hne : (!c₀ : Bool) ≠ c₀ := by cases c₀ <;> decide
                  simp [σ₂, sosRestrictSub, sosRestrictLit, hne]
              · have hσX : σ₂ (X l) = X l := by simp [σ₂, sosRestrictSub, sosRestrictLit, hlw]
                rcases hρB_lit l with ⟨h0, hE0, hb⟩ | ⟨h1, hE0, hb, hc⟩ | hX
                · exact Or.inl ⟨by rw [h0, map_zero], hE0, hb⟩
                · exact Or.inr (Or.inl ⟨by rw [h1, map_one], hE0, hb, hc⟩)
                · exact Or.inr (Or.inr (by rw [hX, hσX])) )
            (fun w hw b => by
              have hne : w ≠ w₀ := (mem_erase.1 hw).1
              change σ₂ (ρ_B (X (w, b))) = X (w, b)
              rw [hρB_U w (mem_erase.1 hw).2 b]
              simp [σ₂, sosRestrictSub, sosRestrictLit, hne])
            (fun i => sosRestrictSub_vars w₀ c₀ (hg_U i))
            (fun p hp => by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
              exact sosRestrictSub_vars w₀ c₀ (hsq_U q hq))
            (fun p hp => by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
              exact hw q hq)
            heq' hbound2

/-- **Dual Atserias–Hakoniemi (2019) size-degree trade-off for Sum-of-Squares**: if `F` is a
degree-`≤ 3` polynomial system over `Literal W` (`Fintype.card W ≤ B`) containing `PCR.axioms W ℝ`,
`E₀` is a pseudo-expectation for `F` of degree `D₀ ≥ 4 * r + 2 * d + 6`, and
`(2 * B - d) ^ r * s < (2 * B) ^ r` (`0 < d ≤ 2 * B`), then `F` admits no Sum-of-Squares identity
with total multiplier-plus-square monomial count at most `s`. -/
theorem sos_pcr_size_degree_tradeoff {W : Type*} [Fintype W]
    {F : List (MvPolynomial (Literal W) ℝ)}
    (hdeg : ∀ f ∈ F, f.totalDegree ≤ 3) (hax : PCR.axioms W ℝ ⊆ F)
    {B d r s D₀ : ℕ} (hB : Fintype.card W ≤ B) (hd0 : 0 < d) (hdB : d ≤ 2 * B)
    (hD : 4 * r + 2 * d + 6 ≤ D₀)
    (hsize : (2 * B - d) ^ r * s < (2 * B) ^ r)
    (E₀ : SOS.PseudoExpectation F D₀)
    (g : Fin F.length → MvPolynomial (Literal W) ℝ)
    (sq : List (ℝ × MvPolynomial (Literal W) ℝ))
    (hw : ∀ p ∈ sq, 0 ≤ p.1)
    (heq : ∑ i : Fin F.length, g i * F.get i + (sq.map fun p => C p.1 * p.2 ^ 2).sum = -1)
    (hsz : (∑ i : Fin F.length, (g i).support.card) +
      (sq.map fun p => p.2.support.card).sum ≤ s) : False := by
  have hwide_le : sosWideCount d (List.ofFn g ++ sq.map Prod.snd) ≤ s := by
    have h1 : sosWideCount d (List.ofFn g ++ sq.map Prod.snd) ≤
        ((List.ofFn g ++ sq.map Prod.snd).map fun p => p.support.card).sum := by
      have hgen : ∀ L : List (MvPolynomial (Literal W) ℝ),
          sosWideCount d L ≤ (L.map fun p => p.support.card).sum := fun L => by
        induction L with
        | nil => simp [sosWideCount]
        | cons p tl ih =>
          simp only [sosWideCount, List.map_cons, List.sum_cons] at ih ⊢
          exact Nat.add_le_add (Finset.card_filter_le _ _) ih
      exact hgen _
    have h2 : ((List.ofFn g ++ sq.map Prod.snd).map fun p => p.support.card).sum =
        (∑ i : Fin F.length, (g i).support.card) + (sq.map fun p => p.2.support.card).sum := by
      rw [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, List.map_map]
      rfl
    omega
  have hbound : (2 * B - d) ^ r * sosWideCount d (List.ofFn g ++ sq.map Prod.snd) < (2 * B) ^ r :=
    (Nat.mul_le_mul_left _ hwide_le).trans_lt hsize
  exact sos_ah_induction hd0 hdB r (Fintype.card W) Finset.univ F D₀ E₀ (AlgHom.id ℝ _) g sq
    (by simp) (by simpa using hB) hD hdeg
    (fun _ _ _ _ l _ => hax (PCR.boolAxiom_mem_axioms l))
    (fun w _ b => hax (PCR.boolAxiom_mem_axioms (w, b)))
    (fun w _ => hax (PCR.complementAxiom_mem_axioms w))
    (fun _ => Or.inr (Or.inr rfl))
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ => mem_univ _)
    hw (by simpa using heq) hbound

end Count2SOS

end PaperLib.ProofComplexity
