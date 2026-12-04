/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Quotient.ShelahImaginaries
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic

import PaperLib.ModelTheory.Algebra.Ring
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Finite Tuple Coding in Infinite Fields and Algebraically Closed Fields

Constructs uniform definable codes for bounded finite sets of $k$-tuples in infinite compatible
fields (`Language.ring`), and specializes to algebraically closed fields (`IsAlgClosed`) using
Mathlib's `Infinite` instance for algebraically closed fields, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. `ringEquivOfModelEquiv`: canonical correspondence between `Language.ring`-automorphisms and
   ring automorphisms `R ≃+* R`.
2. `hasUniformFiniteTupleCoding_infinite_field`: every infinite `FirstOrder.Ring.CompatibleRing`
   field `K` satisfies `HasUniformFiniteTupleCoding Language.ring K` via degree-normalized
   homogeneous linear-form products $\prod_{a \in F} (X_0 - \sum_{j=0}^{k-1} a_j X_{j+1})$.
3. `hasFiniteTupleCoding_infinite_field` and `hasUniformFiniteTupleCoding_isAlgClosed`:
   structure-level finite tuple coding for infinite fields and uniform finite tuple coding for
   all algebraically closed fields (`IsAlgClosed K`).

## Main definitions

* `PaperLib.ModelTheory.Quotient.ringEquivOfModelEquiv`

## Main results

* `PaperLib.ModelTheory.Quotient.hasUniformFiniteTupleCoding_infinite_field`
* `PaperLib.ModelTheory.Quotient.hasFiniteTupleCoding_infinite_field`
* `PaperLib.ModelTheory.Quotient.hasUniformFiniteTupleCoding_isAlgClosed`

## References

* B. Poizat, *Une théorie de Galois imaginaire*, J. Symbolic Logic **48** (1983), 1151–1170,
  doi:10.2307/2273680.
* K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic **40**, Cambridge
  University Press, 2012, Chapter 8, doi:10.1017/CBO9781139015417.

## Tags

model theory, finite tuple coding, elimination of imaginaries, infinite field, algebraically closed
-/

public section

namespace PaperLib.ModelTheory.Quotient

open FirstOrder FirstOrder.Language

section FieldTupleCoding

/-- Every `Language.ring`-automorphism of a compatible field/ring `R` corresponds to a ring
automorphism `R ≃+* R`. -/
def ringEquivOfModelEquiv {R : Type*} [NonAssocRing R] [FirstOrder.Ring.CompatibleRing R]
    (σ : R ≃[Language.ring] R) : R ≃+* R where
  toFun := σ
  invFun := σ.symm
  left_inv := σ.symm_apply_apply
  right_inv := σ.apply_symm_apply
  map_mul' x y := by
    simpa [FirstOrder.Language.ringEmbeddingEquiv_apply] using
      (FirstOrder.Language.ringEmbeddingEquiv R R σ.toEmbedding).1.map_mul x y
  map_add' x y := by
    simpa [FirstOrder.Language.ringEmbeddingEquiv_apply] using
      (FirstOrder.Language.ringEmbeddingEquiv R R σ.toEmbedding).1.map_add x y

private lemma eval_finSuccEquiv_eq {K : Type*} [CommRing K] {k : ℕ}
    (p : MvPolynomial (Fin (k + 1)) K) (t : K) (y : Fin k → K) :
    MvPolynomial.eval (Fin.cons t y) p =
      Polynomial.eval t ((MvPolynomial.finSuccEquiv K k p).map (MvPolynomial.eval y)) := by
  rw [MvPolynomial.finSuccEquiv_apply]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i using Fin.cases with
    | zero => simp [hp]
    | succ j => simp [hp]

private lemma mvPoly_eq_zero_of_forall_eval_zero {K : Type*} [CommRing K] [IsDomain K]
    [Infinite K] : ∀ (k : ℕ) (p : MvPolynomial (Fin k) K),
    (∀ x : Fin k → K, MvPolynomial.eval x p = 0) → p = 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro p hp
    have h0 := hp Fin.elim0
    rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eval_C] at h0
    rw [MvPolynomial.eq_C_of_isEmpty p, h0, map_zero]
  | succ k ih =>
    intro p hp
    let q : Polynomial (MvPolynomial (Fin k) K) := MvPolynomial.finSuccEquiv K k p
    have hcoeff : ∀ d : ℕ, q.coeff d = 0 := fun d ↦ by
      refine ih (q.coeff d) fun y ↦ ?_
      let qy : Polynomial K := q.map (MvPolynomial.eval y)
      have hqy_zero : ∀ t : K, qy.eval t = 0 := fun t ↦ by
        have hstep := hp (Fin.cons t y)
        rw [eval_finSuccEquiv_eq] at hstep
        simpa [qy, q] using hstep
      have hqy : qy = 0 := by
        by_contra hne
        have hsub : (Set.univ : Set K) ⊆ (qy.roots.toFinset : Set K) := fun t _ ↦ by
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
          exact hqy_zero t
        exact Set.infinite_univ.not_finite (qy.roots.toFinset.finite_toSet.subset hsub)
      have hd := congr_arg (fun r : Polynomial K ↦ r.coeff d) hqy
      simpa [qy] using hd
    have hq : q = 0 := by ext d; simp [hcoeff d]
    exact (MvPolynomial.finSuccEquiv K k).injective (by simpa [q] using hq)

private abbrev MonomIdx (k N : ℕ) : Type :=
  { α : Fin (k + 1) → Fin (N + 1) // ∑ i, (α i).1 ≤ N }

private noncomputable def monomEquiv (k N : ℕ) :
    MonomIdx k N ≃ Fin (Fintype.card (MonomIdx k N)) :=
  Fintype.equivFin (MonomIdx k N)

private noncomputable def toExp {k N : ℕ} (α : MonomIdx k N) : Fin (k + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (α.1 i).1)

private lemma toExp_injective {k N : ℕ} : Function.Injective (toExp (k := k) (N := N)) := by
  intro α β h
  apply Subtype.ext
  funext i
  exact Fin.ext (congr_fun (Finsupp.equivFunOnFinite.symm.injective h) i)

private lemma toExp_sum {k N : ℕ} (α : MonomIdx k N) :
    (toExp α).sum (fun _ e ↦ e) = ∑ i : Fin (k + 1), (α.1 i).1 := by
  rw [Finsupp.sum_fintype]
  · simp [toExp]
  · intro _; rfl

private noncomputable def polyOfCoeff {K : Type*} [CommRing K] (k N : ℕ)
    (d : Fin (Fintype.card (MonomIdx k N)) → K) : MvPolynomial (Fin (k + 1)) K :=
  ∑ α : MonomIdx k N, MvPolynomial.monomial (toExp α) (d (monomEquiv k N α))

private lemma coeff_polyOfCoeff {K : Type*} [CommRing K] (k N : ℕ)
    (d : Fin (Fintype.card (MonomIdx k N)) → K) (α : MonomIdx k N) :
    (polyOfCoeff k N d).coeff (toExp α) = d (monomEquiv k N α) := by
  classical
  simp only [polyOfCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    toExp_injective.eq_iff]
  rw [Finset.sum_eq_single α (fun β _ hne ↦ by simp [hne])
    (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
  simp

private lemma coeff_polyOfCoeff_eq_zero {K : Type*} [CommRing K] (k N : ℕ)
    (d : Fin (Fintype.card (MonomIdx k N)) → K) {s : Fin (k + 1) →₀ ℕ}
    (hs : N < s.sum (fun _ e ↦ e)) :
    (polyOfCoeff k N d).coeff s = 0 := by
  classical
  simp only [polyOfCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  split_ifs with heq
  · exfalso
    have hsum : s.sum (fun _ e ↦ e) ≤ N := by
      rw [← heq, toExp_sum]
      exact α.2
    exact Nat.not_le_of_gt hs hsum
  · rfl

private lemma totalDegree_polyOfCoeff_le {K : Type*} [CommRing K] (k N n : ℕ)
    (d : Fin (Fintype.card (MonomIdx k N)) → K)
    (hd : ∀ α : MonomIdx k N, n < ∑ i, (α.1 i).1 → d (monomEquiv k N α) = 0) :
    (polyOfCoeff k N d).totalDegree ≤ n := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  by_contra hgt
  have hlt : n < s.sum (fun _ e ↦ e) := Nat.lt_of_not_le hgt
  have hne : (polyOfCoeff k N d).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  simp only [polyOfCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hne
  have hex : ∃ α : MonomIdx k N, toExp α = s ∧ d (monomEquiv k N α) ≠ 0 := by
    by_contra hall
    apply hne
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    split_ifs with heq
    · by_contra hdz
      exact hall ⟨α, heq, hdz⟩
    · rfl
  obtain ⟨α, rfl, hdz⟩ := hex
  rw [toExp_sum] at hlt
  exact hdz (hd α hlt)

private lemma eq_polyOfCoeff_of_totalDegree_le {K : Type*} [CommRing K] {k N : ℕ}
    {p : MvPolynomial (Fin (k + 1)) K} (hp : p.totalDegree ≤ N) :
    p = polyOfCoeff k N (fun i ↦ p.coeff (toExp ((monomEquiv k N).symm i))) := by
  classical
  ext s
  by_cases hsum : s.sum (fun _ e ↦ e) ≤ N
  · have hbound : ∀ i : Fin (k + 1), s i < N + 1 := fun i ↦ Nat.lt_succ_of_le (by
      have hle : s i ≤ ∑ j : Fin (k + 1), s j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hsum_eq : ∑ j : Fin (k + 1), s j = s.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_fintype]; intro _; rfl
      exact hle.trans (hsum_eq ▸ hsum))
    let α : MonomIdx k N := ⟨fun i ↦ ⟨s i, hbound i⟩, by
      have hsum_eq : ∑ j : Fin (k + 1), s j = s.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_fintype]; intro _; rfl
      simpa using hsum_eq ▸ hsum⟩
    have hα : toExp α = s := by
      ext i; simp [toExp, α]
    rw [← hα, coeff_polyOfCoeff, Equiv.symm_apply_apply]
  · have hs_gt : N < s.sum (fun _ e ↦ e) := Nat.lt_of_not_le hsum
    rw [coeff_polyOfCoeff_eq_zero k N _ hs_gt]
    by_contra hpz
    have hs_mem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hpz
    have hle : s.sum (fun _ e ↦ e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun m : Fin (k + 1) →₀ ℕ ↦ m.sum fun _ e ↦ e) hs_mem
    exact hsum (hle.trans hp)

private lemma linearProduct_totalDegree_le {K : Type*} [CommRing K] {k : ℕ}
    (F : Finset (Fin k → K)) :
    (∏ a ∈ F, (MvPolynomial.X 0 -
      ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j.succ :
        MvPolynomial (Fin (k + 1)) K)).totalDegree ≤ F.card := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hlin : (MvPolynomial.X 0 -
        ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j.succ :
          MvPolynomial (Fin (k + 1)) K).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial K with _ | _
      · simp [Subsingleton.eq_zero (MvPolynomial.X 0 -
          ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j.succ :
            MvPolynomial (Fin (k + 1)) K)]
      · refine (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (MvPolynomial.totalDegree_X _).le ?_)
        refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_X _).le
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_comm 1 F.card ▸ Nat.add_le_add hlin ih)

private lemma coeff_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma coeff_leading_linearProduct {K : Type*} [CommRing K] {k : ℕ}
    (F : Finset (Fin k → K)) :
    (∏ a ∈ F, (MvPolynomial.X 0 -
      ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j.succ :
        MvPolynomial (Fin (k + 1)) K)).coeff (Finsupp.single 0 F.card) = 1 := by
  classical
  let φ : MvPolynomial (Fin (k + 1)) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ Fin.cases Polynomial.X (fun _ ↦ 0) i)
  have hφ_mon : ∀ (s : Fin (k + 1) →₀ ℕ) (c : K),
      φ (MvPolynomial.monomial s c) =
        if ∀ j : Fin k, s j.succ = 0 then Polynomial.C c * Polynomial.X ^ (s 0) else 0 := by
    intro s c
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_mul,
      MvPolynomial.eval₂Hom_C, map_prod, Fin.prod_univ_succ]
    simp only [φ, MvPolynomial.eval₂Hom_X', Fin.cases_zero, Fin.cases_succ, map_pow]
    by_cases h0 : ∀ j : Fin k, s j.succ = 0
    · simp [h0]
    · obtain ⟨j, hj⟩ := not_forall.mp h0
      have hj0 : (0 : Polynomial K) ^ s j.succ = 0 := zero_pow hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0]
      simp [h0]
  have hφ_prod : φ (∏ a ∈ F, (MvPolynomial.X 0 -
      ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j.succ :
        MvPolynomial (Fin (k + 1)) K)) = Polynomial.X ^ F.card := by
    simp only [map_prod, map_sub, map_sum, map_mul, φ, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero,
      sub_zero, Finset.prod_const]
  have hcoeff_n : (Polynomial.X ^ F.card : Polynomial K).coeff F.card = 1 := by simp
  rw [← hφ_prod] at hcoeff_n
  let P : MvPolynomial (Fin (k + 1)) K := ∏ a ∈ F, (MvPolynomial.X 0 -
    ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j.succ)
  have hφ_sum : φ P = ∑ s ∈ P.support, φ (MvPolynomial.monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [show φ (∏ a ∈ F, (MvPolynomial.X 0 -
      ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j.succ)) = φ P from rfl,
    hφ_sum, coeff_sum_poly] at hcoeff_n
  have hsingle : ∀ s ∈ P.support,
      (φ (MvPolynomial.monomial s (P.coeff s))).coeff F.card =
        if s = Finsupp.single 0 F.card then P.coeff s else 0 := by
    intro s _
    rw [hφ_mon]
    by_cases h0 : ∀ j : Fin k, s j.succ = 0
    · rw [show (if ∀ j : Fin k, s j.succ = 0 then
          Polynomial.C (P.coeff s) * Polynomial.X ^ s 0 else 0) =
          Polynomial.C (P.coeff s) * Polynomial.X ^ s 0 from by split_ifs; rfl,
        Polynomial.coeff_C_mul_X_pow]
      by_cases hS : s = Finsupp.single 0 F.card
      · have hF : F.card = s 0 := by rw [hS]; simp
        split_ifs
        simp [hS]
      · have hF : F.card ≠ s 0 := by
          intro hF
          apply hS
          ext i
          cases i using Fin.cases with
          | zero => simp [hF]
          | succ j => simp [h0 j]
        split_ifs <;> first | contradiction | rfl
    · rw [show (if ∀ j : Fin k, s j.succ = 0 then
          Polynomial.C (P.coeff s) * Polynomial.X ^ s 0 else 0) = 0 from by split_ifs; rfl,
        Polynomial.coeff_zero]
      have hS : s ≠ Finsupp.single 0 F.card := by
        intro hS
        apply h0
        rw [hS]
        intro j
        simp
      split_ifs <;> first | contradiction | rfl
  have hsum_eq : ∑ s ∈ P.support, (φ (MvPolynomial.monomial s (P.coeff s))).coeff F.card =
      P.coeff (Finsupp.single 0 F.card) := by
    rw [Finset.sum_congr rfl hsingle]
    by_cases hmem : Finsupp.single 0 F.card ∈ P.support
    · rw [Finset.sum_eq_single (Finsupp.single 0 F.card) (fun b _ hb ↦ by simp [hb])
        (fun h ↦ (h hmem).elim)]
      simp
    · simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
      exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  rw [hsum_eq] at hcoeff_n
  exact hcoeff_n

private lemma poly_eq_linearProduct_of_roots {K : Type*} [CommRing K] [IsDomain K]
    [Infinite K] {k : ℕ} (F : Finset (Fin k → K))
    (Q : MvPolynomial (Fin (k + 1)) K) (hdeg : Q.totalDegree ≤ F.card)
    (hlead : Q.coeff (Finsupp.single 0 F.card) = 1)
    (hzero : ∀ a ∈ F, ∀ u : Fin k → K,
      MvPolynomial.eval (Fin.cons (∑ j : Fin k, a j * u j) u) Q = 0) :
    Q = ∏ a ∈ F, (MvPolynomial.X 0 -
      ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j.succ :
        MvPolynomial (Fin (k + 1)) K) := by
  classical
  let q : Polynomial (MvPolynomial (Fin k) K) := MvPolynomial.finSuccEquiv K k Q
  let lin : (Fin k → K) → MvPolynomial (Fin k) K := fun a ↦
    ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j
  have hlin_inj : Function.Injective lin := by
    intro a b hab
    ext j
    have hj := congr_arg (fun r : MvPolynomial (Fin k) K ↦ r.coeff (Finsupp.single j 1)) hab
    simp only [lin, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hj
    have hsum : ∀ x : Fin k → K,
        ∑ i : Fin k, x i * (if Finsupp.single i 1 = Finsupp.single j 1 then (1 : K) else 0) =
          x j := fun x ↦ by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun heq ↦
          hij ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp heq)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    simp only [hsum] at hj
    exact hj
  have hq_coeff_gt : ∀ d : ℕ, F.card < d → q.coeff d = 0 := by
    intro d hd
    refine mvPoly_eq_zero_of_forall_eval_zero k (q.coeff d) fun u ↦ ?_
    have hdeg_u : (q.map (MvPolynomial.eval u)).natDegree ≤ F.card := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_map]
      have hQ_coeff : ∀ s ∈ Q.support, s 0 ≤ F.card := fun s hs ↦ by
        have hs_le : s.sum (fun _ e ↦ e) ≤ F.card := (Finset.le_sup hs).trans hdeg
        have h0_le : s 0 ≤ s.sum (fun _ e ↦ e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        exact h0_le.trans hs_le
      have hq_m : q.coeff m =
          (∑ s ∈ Q.support, (MvPolynomial.finSuccEquiv K k)
            (MvPolynomial.monomial s (Q.coeff s))).coeff m := by
        conv_lhs => rw [show q = MvPolynomial.finSuccEquiv K k Q from rfl, Q.as_sum, map_sum]
      rw [hq_m, coeff_sum_poly, map_sum]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hm_ne : s 0 ≠ m := Nat.ne_of_lt (lt_of_le_of_lt (hQ_coeff s hs) hm)
      rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_mul, MvPolynomial.eval₂Hom_C,
        map_prod, Fin.prod_univ_succ]
      simp only [MvPolynomial.eval₂Hom_X', Fin.cases_zero, Fin.cases_succ, map_pow,
        RingHom.comp_apply]
      have hprod : (Polynomial.C (MvPolynomial.C (Q.coeff s)) * (Polynomial.X ^ s 0 *
          ∏ j : Fin k, Polynomial.C (MvPolynomial.X j) ^ s j.succ)) =
          Polynomial.C (MvPolynomial.C (Q.coeff s) *
            ∏ j : Fin k, MvPolynomial.X j ^ s j.succ) * Polynomial.X ^ s 0 := by
        simp only [map_prod, map_pow, map_mul]; ring
      rw [hprod, Polynomial.coeff_C_mul_X_pow]
      simp only [hm_ne.symm, ↓reduceIte, map_zero]
    have hcoeff_d : (q.map (MvPolynomial.eval u)).coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_u hd)
    simpa using hcoeff_d
  have hq_lead : q.coeff F.card = 1 := by
    have hq_m : q.coeff F.card =
        (∑ s ∈ Q.support, (MvPolynomial.finSuccEquiv K k)
          (MvPolynomial.monomial s (Q.coeff s))).coeff F.card := by
      conv_lhs => rw [show q = MvPolynomial.finSuccEquiv K k Q from rfl, Q.as_sum, map_sum]
    rw [hq_m, coeff_sum_poly]
    have hterm : ∀ s ∈ Q.support,
        ((MvPolynomial.finSuccEquiv K k) (MvPolynomial.monomial s (Q.coeff s))).coeff F.card =
          if s = Finsupp.single 0 F.card then MvPolynomial.C (Q.coeff s) else 0 := by
      intro s hs
      rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_mul, MvPolynomial.eval₂Hom_C,
        map_prod, Fin.prod_univ_succ]
      simp only [MvPolynomial.eval₂Hom_X', Fin.cases_zero, Fin.cases_succ, map_pow,
        RingHom.comp_apply]
      have hprod : (Polynomial.C (MvPolynomial.C (Q.coeff s)) * (Polynomial.X ^ s 0 *
          ∏ j : Fin k, Polynomial.C (MvPolynomial.X j) ^ s j.succ)) =
          Polynomial.C (MvPolynomial.C (Q.coeff s) *
            ∏ j : Fin k, MvPolynomial.X j ^ s j.succ) * Polynomial.X ^ s 0 := by
        simp only [map_prod, map_pow, map_mul]; ring
      rw [hprod, Polynomial.coeff_C_mul_X_pow]
      by_cases hs0 : s 0 = F.card
      · have hs_le : s.sum (fun _ e ↦ e) ≤ F.card := (Finset.le_sup hs).trans hdeg
        have hzero_j : ∀ j : Fin k, s j.succ = 0 := by
          by_contra hex
          obtain ⟨j, hj⟩ := not_forall.mp hex
          have hpos : 0 < s j.succ := Nat.pos_of_ne_zero hj
          have hsum_gt : F.card < s.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ, hs0]
            have hjle : s j.succ ≤ ∑ i : Fin k, s i.succ :=
              Finset.single_le_sum (f := fun i : Fin k ↦ s i.succ)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            omega
          exact Nat.not_le_of_gt hsum_gt hs_le
        have hseq : s = Finsupp.single 0 F.card := by
          ext i
          cases i using Fin.cases with
          | zero => simp [hs0]
          | succ j => simp [hzero_j j]
        have _hF : F.card = s 0 := hs0.symm
        split_ifs
        rw [Finset.prod_eq_one (fun j _ ↦ by rw [hzero_j j, pow_zero]), mul_one]
      · have _hne : s ≠ Finsupp.single 0 F.card := fun h ↦ hs0 (by rw [h]; simp)
        have _hF : F.card ≠ s 0 := Ne.symm hs0
        split_ifs <;> first | contradiction | rfl
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : Finsupp.single 0 F.card ∈ Q.support
    · rw [Finset.sum_eq_single (Finsupp.single 0 F.card) (fun b _ hb ↦ by simp [hb])
        (fun h ↦ (h hmem).elim)]
      simp [hlead]
    · exfalso
      have h0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hlead] at h0
      exact one_ne_zero h0
  have hq_natDeg : q.natDegree = F.card :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hq_coeff_gt)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hq_lead]; exact one_ne_zero))
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_natDeg, hq_lead]
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  have hroots : ∀ a ∈ F, lin a ∈ q.roots := by
    intro a ha
    rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
    refine mvPoly_eq_zero_of_forall_eval_zero k (q.eval (lin a)) fun u ↦ ?_
    have hev : MvPolynomial.eval u (q.eval (lin a)) =
        Polynomial.eval (MvPolynomial.eval u (lin a)) (q.map (MvPolynomial.eval u)) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    have hlin_u : MvPolynomial.eval u (lin a) = ∑ j : Fin k, a j * u j := by
      simp [lin]
    rw [hev, hlin_u, ← eval_finSuccEquiv_eq]
    exact hzero a ha u
  let pF : Polynomial (MvPolynomial (Fin k) K) := ∏ a ∈ F, (Polynomial.X - Polynomial.C (lin a))
  have hpF_dvd : pF ∣ q := by
    have hsub_ms : (F.image lin).val ≤ q.roots := by
      rw [Multiset.le_iff_subset (F.image lin).nodup]
      intro t ht
      rw [Finset.mem_val, Finset.mem_image] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact hroots a ha
    have hdvd_ms := Polynomial.prod_multiset_X_sub_C_dvd q
    have hms_dvd : ((F.image lin).val.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod ∣
        (q.roots.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod :=
      Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hsub_ms)
    have hpF_eq : pF = ((F.image lin).val.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod := by
      have himg : (∏ a ∈ F, (Polynomial.X - Polynomial.C (lin a))) =
          ∏ t ∈ F.image lin, (Polynomial.X - Polynomial.C t) :=
        (Finset.prod_image (f := fun t : MvPolynomial (Fin k) K ↦
          Polynomial.X - Polynomial.C t) (fun a _ b _ hab ↦ hlin_inj hab)).symm
      exact himg
    exact hpF_eq ▸ hms_dvd.trans hdvd_ms
  have hpF_monic : pF.Monic :=
    Polynomial.monic_prod_of_monic F _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hpF_deg : pF.natDegree = F.card := by
    rw [Polynomial.natDegree_prod F _ fun a _ ↦ Polynomial.X_sub_C_ne_zero (lin a)]
    simp
  have hq_eq : q = pF :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hpF_monic hq_monic hpF_dvd
      (by rw [hq_natDeg, hpF_deg])
  apply (MvPolynomial.finSuccEquiv K k).injective
  rw [show (MvPolynomial.finSuccEquiv K k) Q = q from rfl, hq_eq]
  simp only [pF, map_prod, map_sub, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X',
    Fin.cases_zero, map_sum, map_mul, MvPolynomial.eval₂Hom_C, Fin.cases_succ]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp [lin]

private def ringPow {V : Type*} (t : Language.ring.Term V) : ℕ → Language.ring.Term V
  | 0 => 1
  | n + 1 => ringPow t n * t

private lemma realize_ringPow {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (v : V → K) (t : Language.ring.Term V) :
    ∀ n : ℕ, (ringPow t n).realize v = (t.realize v) ^ n
  | 0 => by simp [ringPow]
  | n + 1 => by simp [ringPow, realize_ringPow v t n, pow_succ]

private def ringSum {V : Type*} : List (Language.ring.Term V) → Language.ring.Term V
  | [] => 0
  | a :: l => a + ringSum l

private lemma realize_ringSum {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (v : V → K) (l : List (Language.ring.Term V)) :
    (ringSum l).realize v = (l.map (·.realize v)).sum := by
  induction l with
  | nil => simp [ringSum]
  | cons a l ih => simp [ringSum, ih]

private def ringProd {V : Type*} : List (Language.ring.Term V) → Language.ring.Term V
  | [] => 1
  | a :: l => a * ringProd l

private lemma realize_ringProd {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (v : V → K) (l : List (Language.ring.Term V)) :
    (ringProd l).realize v = (l.map (·.realize v)).prod := by
  induction l with
  | nil => simp [ringProd]
  | cons a l ih => simp [ringProd, ih]

private def linFormTerm {V : Type*} (k : ℕ) (x u : Fin k → Language.ring.Term V) :
    Language.ring.Term V :=
  ringSum ((List.finRange k).map fun j ↦ x j * u j)

private lemma realize_linFormTerm {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (k : ℕ) (v : V → K) (x u : Fin k → Language.ring.Term V) :
    (linFormTerm k x u).realize v = ∑ j : Fin k, (x j).realize v * (u j).realize v := by
  simp [linFormTerm, realize_ringSum, List.map_map, Function.comp_def, Fin.sum_univ_def]

private def monomTerm {V : Type*} (k N : ℕ) (t : Language.ring.Term V)
    (u : Fin k → Language.ring.Term V) (α : MonomIdx k N) : Language.ring.Term V :=
  ringPow t (α.1 0).1 * ringProd ((List.finRange k).map fun j ↦ ringPow (u j) (α.1 j.succ).1)

private lemma realize_monomTerm {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (k N : ℕ) (v : V → K) (t : Language.ring.Term V) (u : Fin k → Language.ring.Term V)
    (α : MonomIdx k N) :
    (monomTerm k N t u α).realize v =
      MvPolynomial.eval (Fin.cons (t.realize v) (fun j ↦ (u j).realize v))
        (MvPolynomial.monomial (toExp α) (1 : K)) := by
  have hmul : ∀ a b : Language.ring.Term V, (a * b).realize v = a.realize v * b.realize v :=
    fun _ _ ↦ by simp
  rw [monomTerm, hmul, realize_ringPow, realize_ringProd, MvPolynomial.eval_monomial,
    one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
  simp [toExp, List.map_map, Function.comp_def, realize_ringPow, Fin.prod_univ_def]

private noncomputable def polyTerm {V : Type*} (k N : ℕ)
    (d : Fin (Fintype.card (MonomIdx k N)) → Language.ring.Term V)
    (t : Language.ring.Term V) (u : Fin k → Language.ring.Term V) : Language.ring.Term V :=
  ringSum ((List.finRange (Fintype.card (MonomIdx k N))).map fun i ↦
    d i * monomTerm k N t u ((monomEquiv k N).symm i))

private lemma realize_polyTerm {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (k N : ℕ) (v : V → K) (d : Fin (Fintype.card (MonomIdx k N)) → Language.ring.Term V)
    (t : Language.ring.Term V) (u : Fin k → Language.ring.Term V) :
    (polyTerm k N d t u).realize v =
      MvPolynomial.eval (Fin.cons (t.realize v) (fun j ↦ (u j).realize v))
        (polyOfCoeff k N (fun i ↦ (d i).realize v)) := by
  have hmul : ∀ a b : Language.ring.Term V, (a * b).realize v = a.realize v * b.realize v :=
    fun _ _ ↦ by simp
  rw [polyTerm, realize_ringSum, polyOfCoeff, map_sum]
  simp only [List.map_map, Function.comp_def, hmul, realize_monomTerm, ← Fin.sum_univ_def]
  rw [← (monomEquiv k N).sum_comp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Equiv.symm_apply_apply]
  simp [MvPolynomial.monomial_eq, map_mul]

private def ringAllList {V : Type*} : List (Language.ring.Formula V) → Language.ring.Formula V
  | [] => ⊤
  | φ :: l => φ ⊓ ringAllList l

private lemma realize_ringAllList {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (v : V → K) (l : List (Language.ring.Formula V)) :
    (ringAllList l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [ringAllList]
  | cons φ l ih => simp [ringAllList, ih]

private def ringAnyList {V : Type*} : List (Language.ring.Formula V) → Language.ring.Formula V
  | [] => ⊥
  | φ :: l => φ ⊔ ringAnyList l

private lemma realize_ringAnyList {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (v : V → K) (l : List (Language.ring.Formula V)) :
    (ringAnyList l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [ringAnyList]
  | cons φ l ih => simp [ringAnyList, ih]

private def tupleEqFormula {V : Type*} (k : ℕ) (x y : Fin k → Language.ring.Term V) :
    Language.ring.Formula V :=
  ringAllList ((List.finRange k).map fun j ↦
    ((x j).relabel Sum.inl).bdEqual ((y j).relabel Sum.inl))

private lemma realize_tupleEqFormula {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (k : ℕ) (v : V → K) (x y : Fin k → Language.ring.Term V) :
    (tupleEqFormula k x y).Realize v ↔
      (fun j ↦ (x j).realize v) = (fun j ↦ (y j).realize v) := by
  simp only [tupleEqFormula, realize_ringAllList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_relabel]
  exact ⟨fun h ↦ funext fun j ↦ h j, fun h j ↦ congrFun h j⟩

private noncomputable def vanishFormula {V : Type*} (k N : ℕ)
    (x : Fin k → Language.ring.Term V)
    (d : Fin (Fintype.card (MonomIdx k N)) → Language.ring.Term V) :
    Language.ring.Formula V :=
  Formula.iAlls (Fin k)
    (((polyTerm k N (fun i ↦ (d i).relabel Sum.inl)
      (linFormTerm k (fun j ↦ (x j).relabel Sum.inl) (fun j ↦ Term.var (Sum.inr j)))
      (fun j ↦ Term.var (Sum.inr j))).relabel Sum.inl).bdEqual 0)

private lemma realize_vanishFormula {V K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (k N : ℕ) (v : V → K) (x : Fin k → Language.ring.Term V)
    (d : Fin (Fintype.card (MonomIdx k N)) → Language.ring.Term V) :
    (vanishFormula k N x d).Realize v ↔
      ∀ u : Fin k → K,
        MvPolynomial.eval (Fin.cons (∑ j : Fin k, (x j).realize v * u j) u)
          (polyOfCoeff k N (fun i ↦ (d i).realize v)) = 0 := by
  simp only [vanishFormula, Formula.realize_iAlls]
  refine forall_congr' fun u ↦ ?_
  simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_relabel,
    realize_polyTerm, realize_linFormTerm]
  simp [Function.comp_def]

private def leadingMonomIdx (k N n : ℕ) (hn : n ≤ N) : MonomIdx k N :=
  ⟨fun i ↦ Fin.cases ⟨n, Nat.lt_succ_of_le hn⟩ (fun _ ↦ 0) i, by
    rw [Fin.sum_univ_succ]; simp [hn]⟩

private lemma toExp_leadingMonomIdx {k N n : ℕ} (hn : n ≤ N) :
    toExp (leadingMonomIdx k N n hn) = Finsupp.single 0 n := by
  ext i
  cases i using Fin.cases with
  | zero => simp [toExp, leadingMonomIdx]
  | succ j => simp [toExp, leadingMonomIdx]

private noncomputable def degCondFormula (k N n : ℕ) (hn : n ≤ N) :
    Language.ring.Formula (Fin k ⊕ Fin (Fintype.card (MonomIdx k N))) :=
  (Term.var (Sum.inl (Sum.inr (monomEquiv k N (leadingMonomIdx k N n hn))))).bdEqual 1 ⊓
    ringAllList ((List.finRange (Fintype.card (MonomIdx k N))).map fun i ↦
      if n < ∑ s : Fin (k + 1), (((monomEquiv k N).symm i).1 s).1 then
        (Term.var (Sum.inl (Sum.inr i))).bdEqual 0
      else ⊤)

private lemma realize_degCondFormula {K : Type*} [CommRing K] [FirstOrder.Ring.CompatibleRing K]
    (k N n : ℕ) (hn : n ≤ N) (x : Fin k → K)
    (d : Fin (Fintype.card (MonomIdx k N)) → K) :
    (degCondFormula k N n hn).Realize (Sum.elim x d) ↔
      d (monomEquiv k N (leadingMonomIdx k N n hn)) = 1 ∧
      ∀ α : MonomIdx k N, n < ∑ s : Fin (k + 1), (α.1 s).1 → d (monomEquiv k N α) = 0 := by
  simp only [degCondFormula, Formula.realize_inf]
  refine and_congr (by simp [Formula.Realize, BoundedFormula.realize_bdEqual]) ?_
  simp only [realize_ringAllList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h α hgt ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (monomEquiv k N α)
    simp only [Equiv.symm_apply_apply, hgt, ↓reduceIte, Formula.Realize,
      BoundedFormula.realize_bdEqual] at hi
    simpa using hi
  · split_ifs with hgt
    · simpa [Formula.Realize, BoundedFormula.realize_bdEqual] using
        h ((monomEquiv k N).symm i) hgt
    · simp

private noncomputable def distinctWitnessFormula (k N n : ℕ) :
    Language.ring.Formula (Fin k ⊕ Fin (Fintype.card (MonomIdx k N))) :=
  let yDistinct : Language.ring.Formula ((Fin k ⊕ Fin (Fintype.card (MonomIdx k N))) ⊕
      (Fin n × Fin k)) :=
    ringAllList ((List.finRange n).map fun a ↦
      ringAllList ((List.finRange n).map fun b ↦
        if a.1 < b.1 then
          ∼(tupleEqFormula k (fun j ↦ Term.var (Sum.inr (a, j)))
            (fun j ↦ Term.var (Sum.inr (b, j))))
        else ⊤))
  let yExact : Language.ring.Formula ((Fin k ⊕ Fin (Fintype.card (MonomIdx k N))) ⊕
      (Fin n × Fin k)) :=
    Formula.iAlls (Fin k)
      ((vanishFormula k N (fun j ↦ Term.var (Sum.inr j))
        (fun i ↦ Term.var (Sum.inl (Sum.inl (Sum.inr i))))).iff
        (ringAnyList ((List.finRange n).map fun a ↦
          tupleEqFormula k (fun j ↦ Term.var (Sum.inr j))
            (fun j ↦ Term.var (Sum.inl (Sum.inr (a, j)))))))
  ∼(Formula.iAlls (Fin n × Fin k) (∼(yDistinct ⊓ yExact)))

private lemma realize_distinctWitnessFormula {K : Type*} [CommRing K]
    [FirstOrder.Ring.CompatibleRing K] (k N n : ℕ) (x : Fin k → K)
    (d : Fin (Fintype.card (MonomIdx k N)) → K) :
    (distinctWitnessFormula k N n).Realize (Sum.elim x d) ↔
      ∃ y : Fin n → Fin k → K,
        (∀ a b : Fin n, a.1 < b.1 → y a ≠ y b) ∧
        ∀ z : Fin k → K,
          (∀ u : Fin k → K, MvPolynomial.eval (Fin.cons (∑ j : Fin k, z j * u j) u)
            (polyOfCoeff k N d) = 0) ↔ ∃ a : Fin n, z = y a := by
  simp only [distinctWitnessFormula, Formula.realize_not, Formula.realize_iAlls,
    not_forall_not, Formula.realize_inf, realize_ringAllList, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, Formula.realize_iff,
    realize_vanishFormula, realize_ringAnyList, exists_exists_eq_and]
  constructor
  · rintro ⟨y, hy_dist, hy_ex⟩
    refine ⟨fun a j ↦ y (a, j), fun a b hab ↦ ?_, fun z ↦ ?_⟩
    · have h := hy_dist a b
      simp only [hab, ↓reduceIte, Formula.realize_not, realize_tupleEqFormula] at h
      exact h
    · refine (hy_ex z).trans (exists_congr fun a ↦ ?_)
      rw [realize_tupleEqFormula]
      simp [Term.realize_var]
  · rintro ⟨y, hy_dist, hy_ex⟩
    refine ⟨fun p ↦ y p.1 p.2, fun a b ↦ ?_, fun z ↦ ?_⟩
    · split_ifs with hab
      · simp only [Formula.realize_not, realize_tupleEqFormula]
        exact hy_dist a b hab
      · simp
    · refine (hy_ex z).trans (exists_congr fun a ↦ ?_)
      rw [realize_tupleEqFormula]
      simp [Term.realize_var]

private noncomputable def acfTupleCodingFormula (k N : ℕ) :
    Language.ring.Formula (Fin k ⊕ Fin (Fintype.card (MonomIdx k N))) :=
  ringAnyList ((List.finRange N).map fun r ↦
    degCondFormula k N (r.1 + 1) r.isLt ⊓
    distinctWitnessFormula k N (r.1 + 1) ⊓
    vanishFormula k N (fun j ↦ Term.var (Sum.inl j)) (fun i ↦ Term.var (Sum.inr i)))

private lemma realize_acfTupleCodingFormula {K : Type*} [CommRing K]
    [FirstOrder.Ring.CompatibleRing K] (k N : ℕ) (x : Fin k → K)
    (d : Fin (Fintype.card (MonomIdx k N)) → K) :
    (acfTupleCodingFormula k N).Realize (Sum.elim x d) ↔
      ∃ r : Fin N,
        (degCondFormula k N (r.1 + 1) r.isLt).Realize (Sum.elim x d) ∧
        (distinctWitnessFormula k N (r.1 + 1)).Realize (Sum.elim x d) ∧
        (vanishFormula k N (fun j ↦ Term.var (Sum.inl j))
          (fun i ↦ Term.var (Sum.inr i))).Realize (Sum.elim x d) := by
  simp only [acfTupleCodingFormula, realize_ringAnyList, List.mem_map, List.mem_finRange,
    true_and]
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, h⟩
    rw [Formula.realize_inf, Formula.realize_inf, and_assoc] at h
    exact ⟨r, h⟩
  · rintro ⟨r, h⟩
    refine ⟨_, ⟨r, rfl⟩, ?_⟩
    rw [Formula.realize_inf, Formula.realize_inf, and_assoc]
    exact h

/-- **Uniform Finite Tuple Coding in Infinite Fields**: every infinite `CompatibleRing` field `K`
admits uniform finite tuple coding (`HasUniformFiniteTupleCoding Language.ring K`). -/
theorem hasUniformFiniteTupleCoding_infinite_field (K : Type*) [Field K]
    [FirstOrder.Ring.CompatibleRing K] [Infinite K] :
    HasUniformFiniteTupleCoding Language.ring K := by
  classical
  intro k N
  rcases Nat.eq_zero_or_pos N with rfl | _
  · refine ⟨0, ⊥, fun F hF_ne hF_le ↦ ?_⟩
    exact absurd (Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr hF_ne)) (Nat.not_lt_of_ge hF_le)
  rcases Nat.eq_zero_or_pos k with rfl | _
  · refine ⟨0, ⊤, fun F hF_ne _ ↦ ⟨Fin.elim0, fun x ↦ ?_, fun d' _ ↦ funext fun i ↦ Fin.elim0 i⟩⟩
    obtain ⟨y, hy⟩ := hF_ne
    have hxy : x = y := Subsingleton.elim x y
    simp [hxy, hy]
  refine ⟨Fintype.card (MonomIdx k N), acfTupleCodingFormula k N, fun F hF_ne hF_card ↦ ?_⟩
  let P_F : MvPolynomial (Fin (k + 1)) K :=
    ∏ a ∈ F, (MvPolynomial.X 0 -
      ∑ j : Fin k, MvPolynomial.C (a j) * MvPolynomial.X j.succ :
        MvPolynomial (Fin (k + 1)) K)
  have hPF_deg : P_F.totalDegree ≤ F.card := linearProduct_totalDegree_le F
  let d : Fin (Fintype.card (MonomIdx k N)) → K :=
    fun i ↦ P_F.coeff (toExp ((monomEquiv k N).symm i))
  have hPF_eq : P_F = polyOfCoeff k N d :=
    eq_polyOfCoeff_of_totalDegree_le (hPF_deg.trans hF_card)
  have hPF_vanish : ∀ x : Fin k → K,
      (∀ u : Fin k → K, MvPolynomial.eval (Fin.cons (∑ j : Fin k, x j * u j) u)
        (polyOfCoeff k N d) = 0) ↔ x ∈ F := by
    intro x
    rw [← hPF_eq]
    constructor
    · intro hx
      have hp_eval : ∀ u : Fin k → K,
          MvPolynomial.eval u (∏ a ∈ F, (∑ j : Fin k, MvPolynomial.C (x j - a j) *
            MvPolynomial.X j)) = 0 := fun u ↦ by
        have hxu := hx u
        simp only [P_F, map_prod, map_sub, map_sum, map_mul, MvPolynomial.eval_X,
          MvPolynomial.eval_C, Fin.cons_zero, Fin.cons_succ] at hxu
        simpa [map_prod, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
          sub_mul, Finset.sum_sub_distrib] using hxu
      have hp_zero := mvPoly_eq_zero_of_forall_eval_zero k _ hp_eval
      rw [Finset.prod_eq_zero_iff] at hp_zero
      obtain ⟨a, haF, ha0⟩ := hp_zero
      have hx_eq_a : x = a := by
        ext j
        have hc := congr_arg (fun r : MvPolynomial (Fin k) K ↦ r.coeff (Finsupp.single j 1)) ha0
        have hsum : ∀ i : Fin k,
            (x i - a i) * (if Finsupp.single i 1 = Finsupp.single j 1 then (1 : K) else 0) =
              if i = j then x j - a j else 0 := fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun heq ↦
              hij ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp heq)
            simp [hij, hne]
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hsum, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at hc
        exact sub_eq_zero.mp hc
      exact hx_eq_a ▸ haF
    · intro hxF u
      simp only [P_F, map_prod, map_sub, map_sum, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Fin.cons_zero, Fin.cons_succ]
      exact Finset.prod_eq_zero hxF (by simp)
  have hF_pos : 0 < F.card := Finset.card_pos.mpr hF_ne
  let r₀ : Fin N := ⟨F.card - 1, by omega⟩
  have hr₀_eq : r₀.1 + 1 = F.card := Nat.sub_add_cancel hF_pos
  have hdeg_d : (degCondFormula k N (r₀.1 + 1) r₀.isLt).Realize (Sum.elim (fun _ ↦ 0) d) := by
    rw [realize_degCondFormula]
    refine ⟨?_, fun α hgt ↦ ?_⟩
    · have hlead := coeff_leading_linearProduct F
      dsimp only [d]
      rw [Equiv.symm_apply_apply, toExp_leadingMonomIdx, hr₀_eq]
      exact hlead
    · have hgt' : F.card < (toExp α).sum (fun _ e ↦ e) := by
        rw [toExp_sum]; exact hr₀_eq ▸ hgt
      dsimp only [d]
      rw [Equiv.symm_apply_apply]
      by_contra hnz
      have hmem : toExp α ∈ P_F.support := MvPolynomial.mem_support_iff.mpr hnz
      exact Nat.not_le_of_gt hgt' ((Finset.le_sup hmem).trans hPF_deg)
  have hdist_d : (distinctWitnessFormula k N (r₀.1 + 1)).Realize
      (Sum.elim (fun _ ↦ 0) d) := by
    rw [realize_distinctWitnessFormula]
    let enum : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
    refine ⟨fun a ↦ (enum (Fin.cast hr₀_eq a)).1, fun a b hab ↦ ?_, fun z ↦ ?_⟩
    · intro heq
      have hsub : enum (Fin.cast hr₀_eq a) = enum (Fin.cast hr₀_eq b) := Subtype.ext heq
      have hcast : Fin.cast hr₀_eq a = Fin.cast hr₀_eq b := enum.injective hsub
      have hab' : a = b := Fin.ext (by simpa using congrArg Fin.val hcast)
      exact Nat.ne_of_lt hab (congrArg Fin.val hab')
    · rw [hPF_vanish z]
      refine ⟨fun hzF ↦ ⟨Fin.cast hr₀_eq.symm (enum.symm ⟨z, hzF⟩), ?_⟩,
        fun ⟨a, ha⟩ ↦ ha ▸ (enum (Fin.cast hr₀_eq a)).2⟩
      simp
  refine ⟨d, fun x ↦ ?_, fun d' hd' ↦ ?_⟩
  · simp only [Finset.mem_coe, realize_acfTupleCodingFormula]
    constructor
    · intro hxF
      refine ⟨r₀, ?_, ?_, ?_⟩
      · simpa [realize_degCondFormula] using (realize_degCondFormula k N (r₀.1 + 1) r₀.isLt
          (fun _ ↦ 0) d).mp hdeg_d
      · simpa [realize_distinctWitnessFormula] using
          (realize_distinctWitnessFormula k N (r₀.1 + 1) (fun _ ↦ 0) d).mp hdist_d
      · rw [realize_vanishFormula]
        simpa using (hPF_vanish x).mpr hxF
    · rintro ⟨r, _, _, hvan⟩
      rw [realize_vanishFormula] at hvan
      exact (hPF_vanish x).mp (by simpa using hvan)
  · obtain ⟨x₀, hx₀⟩ := hF_ne
    have hx₀_real := (hd' x₀).mp hx₀
    rw [realize_acfTupleCodingFormula] at hx₀_real
    obtain ⟨r, hr_deg, hr_dist, _⟩ := hx₀_real
    rw [realize_degCondFormula] at hr_deg
    rw [realize_distinctWitnessFormula] at hr_dist
    obtain ⟨y, hy_dist, hy_ex⟩ := hr_dist
    have hY_eq_F : ∀ z : Fin k → K, (∃ a : Fin (r.1 + 1), z = y a) ↔ z ∈ F := by
      intro z
      constructor
      · rintro ⟨a, rfl⟩
        have hvan_z : (vanishFormula k N (fun j ↦ Term.var (Sum.inl j))
            (fun i ↦ Term.var (Sum.inr i))).Realize (Sum.elim (y a) d') := by
          rw [realize_vanishFormula]
          simpa using (hy_ex (y a)).mpr ⟨a, rfl⟩
        have hz_real : (acfTupleCodingFormula k N).Realize (Sum.elim (y a) d') := by
          rw [realize_acfTupleCodingFormula]
          refine ⟨r, ?_, ?_, hvan_z⟩
          · rw [realize_degCondFormula]; exact hr_deg
          · rw [realize_distinctWitnessFormula]; exact ⟨y, hy_dist, hy_ex⟩
        exact (hd' (y a)).mpr hz_real
      · intro hzF
        have hz_real := (hd' z).mp hzF
        rw [realize_acfTupleCodingFormula] at hz_real
        obtain ⟨r', _, _, hz_van⟩ := hz_real
        rw [realize_vanishFormula] at hz_van
        exact (hy_ex z).mp (by simpa using hz_van)
    have hy_inj : Function.Injective y := fun a b heq ↦ by
      rcases lt_trichotomy a.1 b.1 with hlt | heq_v | hgt
      · exact absurd heq (hy_dist a b hlt)
      · exact Fin.ext heq_v
      · exact absurd heq.symm (hy_dist b a hgt)
    have hF_card_eq : F.card = r.1 + 1 := by
      have himg : Finset.univ.image y = F := by
        ext z
        simpa [Finset.mem_image, eq_comm] using hY_eq_F z
      rw [← himg, Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
    have hQ_eq : polyOfCoeff k N d' = P_F := by
      refine poly_eq_linearProduct_of_roots F (polyOfCoeff k N d') ?_ ?_ fun a ha u ↦ ?_
      · rw [hF_card_eq]
        exact totalDegree_polyOfCoeff_le k N (r.1 + 1) d' hr_deg.2
      · rw [hF_card_eq, ← toExp_leadingMonomIdx r.isLt, coeff_polyOfCoeff]
        exact hr_deg.1
      · exact (hy_ex a).mpr ((hY_eq_F a).mpr ha) u
    ext i
    have hi := congr_arg (fun r : MvPolynomial (Fin (k + 1)) K ↦
      r.coeff (toExp ((monomEquiv k N).symm i))) hQ_eq
    rw [coeff_polyOfCoeff, Equiv.apply_symm_apply, hPF_eq, coeff_polyOfCoeff,
      Equiv.apply_symm_apply] at hi
    exact hi

/-- Structure-level finite tuple coding holds in every infinite compatible field `K`. -/
theorem hasFiniteTupleCoding_infinite_field (K : Type*) [Field K]
    [FirstOrder.Ring.CompatibleRing K] [Infinite K] :
    HasFiniteTupleCoding Language.ring K := by
  intro k F hF
  obtain ⟨m, θ, hcode⟩ := hasUniformFiniteTupleCoding_infinite_field K k F.card
  obtain ⟨d, hd⟩ := hcode F hF le_rfl
  exact ⟨m, θ, d, hd⟩

/-- **Uniform Finite Tuple Coding in `ACF`**: every algebraically closed field (`IsAlgClosed K`)
enjoys uniform finite tuple coding in `Language.ring`. -/
theorem hasUniformFiniteTupleCoding_isAlgClosed (K : Type*) [Field K]
    [FirstOrder.Ring.CompatibleRing K] [IsAlgClosed K] :
    HasUniformFiniteTupleCoding Language.ring K :=
  hasUniformFiniteTupleCoding_infinite_field K

end FieldTupleCoding

/-! ### Non-Vacuity Witnesses -/

section Witnesses

example :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℚ
    HasUniformFiniteTupleCoding Language.ring ℚ :=
  let _ := FirstOrder.Ring.compatibleRingOfRing ℚ
  hasUniformFiniteTupleCoding_infinite_field ℚ

example :
    let _ := FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
    HasUniformFiniteTupleCoding Language.ring (AlgebraicClosure ℚ) :=
  let _ := FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
  hasUniformFiniteTupleCoding_isAlgClosed (AlgebraicClosure ℚ)

end Witnesses

end PaperLib.ModelTheory.Quotient
