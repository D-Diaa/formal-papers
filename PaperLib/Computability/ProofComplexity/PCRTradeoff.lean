module

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Size-Degree Trade-off and Substitution Closure for Polynomial Calculus Resolution

This module proves the Impagliazzo–Pudlák–Sgall (1999) size-degree trade-off for bounded-degree
Polynomial Calculus Resolution (`PCR`) systems over any nontrivial commutative ring, together with
a sharp bounded-degree substitution closure theorem for Polynomial Calculus refutations over any
integral domain.

## Main results

* `PaperLib.Computability.ProofComplexity.pcr_size_degree_tradeoff`: Impagliazzo–Pudlák–Sgall
  size-degree trade-off for degree-`≤ d₀` `PCR` systems over any nontrivial commutative ring.
* `PaperLib.Computability.ProofComplexity.pc_refutableInDegree_of_aeval`: lifting a
  degree-`≤ d_in` `PC` refutation through any degree-`≤ k` polynomial substitution when every
  substituted axiom lies in the degree-`≤ D` ideal of the target system (`k * d_in ≤ D`).

## References

* R. Impagliazzo, P. Pudlák, and J. Sgall, *Lower bounds for the polynomial calculus and the
  Gröbner basis algorithm*, Computational Complexity 8(2), 1999, pp. 127–144,
  doi:10.1007/s000370050024.
* M. Clegg, J. Edmonds, and R. Impagliazzo, *Using the Groebner basis algorithm to find proofs of
  unsatisfiability*, STOC 1996, pp. 174–183, doi:10.1145/237814.237860.
-/

public section

namespace PaperLib.Computability.ProofComplexity

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial Finset

section PCRHelpers

private theorem totalDegree_aeval_le_mul {V W R : Type*} [CommRing R]
    (f : V → MvPolynomial W R) {k : ℕ} (hf : ∀ v, (f v).totalDegree ≤ k)
    (p : MvPolynomial V R) : (aeval f p).totalDegree ≤ k * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, algebraMap_eq, ← smul_eq_C_mul]
  refine (totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h1 : ∑ v ∈ m.support, (f v ^ m v).totalDegree ≤ ∑ v ∈ m.support, k * m v :=
    sum_le_sum fun v _ => (totalDegree_pow (f v) (m v)).trans
      ((Nat.mul_le_mul_left (m v) (hf v)).trans_eq (Nat.mul_comm _ _))
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left k (le_totalDegree hm)

/-! ### Degree-bounded PC derivability -/

/-- A polynomial `p` is `PC`-derivable from `F` in degree `≤ D` if either `p = 0` or there is a
`PC.IsProof F ls` containing `p` of degree `≤ D`. -/
private def PCDerivable {V R : Type*} [CommRing R]
    (F : List (MvPolynomial V R)) (D : ℕ) (p : MvPolynomial V R) : Prop :=
  p = 0 ∨ ∃ ls, PC.IsProof F ls ∧ p ∈ ls ∧ PC.degree ls ≤ D

private theorem PCDerivable.zero {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} : PCDerivable F D 0 :=
  Or.inl rfl

private theorem PCDerivable.of_mem {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} {p : MvPolynomial V R}
    (hp : p ∈ F) (hdeg : p.totalDegree ≤ D) : PCDerivable F D p :=
  Or.inr ⟨[p], PC.IsProof.nil.mem hp, List.mem_cons_self, by simp [hdeg]⟩

private theorem PCDerivable.mono {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D D' : ℕ} {p : MvPolynomial V R}
    (h : PCDerivable F D p) (hD : D ≤ D') : PCDerivable F D' p := by
  rcases h with rfl | ⟨ls, hls, hp, hd⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ls, hls, hp, hd.trans hD⟩

private theorem PCDerivable.linear {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} {p q : MvPolynomial V R}
    (a b : R) (hp : PCDerivable F D p) (hq : PCDerivable F D q) :
    PCDerivable F D (C a * p + C b * q) := by
  rcases hp with rfl | ⟨ls1, hls1, hp1, hd1⟩
  · rcases hq with rfl | ⟨ls2, hls2, hq2, hd2⟩
    · simp [PCDerivable]
    · refine Or.inr ⟨(C 0 * q + C b * q) :: ls2, hls2.linear 0 b hq2 hq2, ?_, ?_⟩
      · simp
      · rw [PC.degree_cons, max_le_iff]
        refine ⟨?_, hd2⟩
        have hqdeg : q.totalDegree ≤ D := (PC.degree_le_iff.1 hd2) q hq2
        simpa [← smul_eq_C_mul] using (totalDegree_smul_le b q).trans hqdeg
  · rcases hq with rfl | ⟨ls2, hls2, hq2, hd2⟩
    · refine Or.inr ⟨(C a * p + C 0 * p) :: ls1, hls1.linear a 0 hp1 hp1, ?_, ?_⟩
      · simp
      · rw [PC.degree_cons, max_le_iff]
        refine ⟨?_, hd1⟩
        have hpdeg : p.totalDegree ≤ D := (PC.degree_le_iff.1 hd1) p hp1
        simpa [← smul_eq_C_mul] using (totalDegree_smul_le a p).trans hpdeg
    · refine Or.inr ⟨(C a * p + C b * q) :: (ls1 ++ ls2),
        (hls1.append hls2).linear a b (List.mem_append_left _ hp1) (List.mem_append_right _ hq2),
        List.mem_cons_self, ?_⟩
      rw [PC.degree_cons, PC.degree_append, max_le_iff, max_le_iff]
      have hpdeg : p.totalDegree ≤ D := (PC.degree_le_iff.1 hd1) p hp1
      have hqdeg : q.totalDegree ≤ D := (PC.degree_le_iff.1 hd2) q hq2
      simp only [← smul_eq_C_mul]
      refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_smul_le a p).trans hpdeg)
        ((totalDegree_smul_le b q).trans hqdeg)), hd1, hd2⟩

private theorem PCDerivable.add {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} {p q : MvPolynomial V R}
    (hp : PCDerivable F D p) (hq : PCDerivable F D q) : PCDerivable F D (p + q) := by
  simpa using hp.linear (1 : R) 1 hq

private theorem PCDerivable.sub {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} {p q : MvPolynomial V R}
    (hp : PCDerivable F D p) (hq : PCDerivable F D q) : PCDerivable F D (p - q) := by
  have h := hp.linear (1 : R) (-1) hq
  simpa [sub_eq_add_neg] using h

private theorem PCDerivable.C_mul {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} (a : R) {p : MvPolynomial V R}
    (hp : PCDerivable F D p) : PCDerivable F D (C a * p) := by
  simpa using hp.linear a 0 PCDerivable.zero

private theorem PCDerivable.finset_sum {ι V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} (s : Finset ι) (f : ι → MvPolynomial V R)
    (hf : ∀ i ∈ s, PCDerivable F D (f i)) : PCDerivable F D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PCDerivable.zero]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hf a (mem_insert_self a t)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem PCDerivable.list_sum {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} (L : List (MvPolynomial V R))
    (hL : ∀ p ∈ L, PCDerivable F D p) : PCDerivable F D L.sum := by
  induction L with
  | nil => exact PCDerivable.zero
  | cons a tl ih =>
    rw [List.sum_cons]
    exact (hL a List.mem_cons_self).add (ih fun p hp => hL p (List.mem_cons_of_mem _ hp))

private theorem PCDerivable.mulVar {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} (v : V) {p : MvPolynomial V R}
    (hp : PCDerivable F D p) (hdeg : (X v * p).totalDegree ≤ D) :
    PCDerivable F D (X v * p) := by
  rcases hp with rfl | ⟨ls, hls, hmem, hd⟩
  · simp [PCDerivable.zero]
  · refine Or.inr ⟨(X v * p) :: ls, hls.mulVar v hmem, List.mem_cons_self, ?_⟩
    rw [PC.degree_cons, max_le_iff]
    exact ⟨hdeg, hd⟩

private theorem PCDerivable.monomial_mul {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} (m : V →₀ ℕ) (c : R) {p : MvPolynomial V R}
    (hp : PCDerivable F D p) (hdeg : m.degree + p.totalDegree ≤ D) :
    PCDerivable F D (monomial m c * p) := by
  classical
  have haux : ∀ (s : Multiset V), s.card + p.totalDegree ≤ D →
      PCDerivable F D (monomial s.toFinsupp c * p) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.toFinsupp_zero, monomial_zero']
      exact hp.C_mul c
    | cons v t ih =>
      intro hcard
      rw [Multiset.card_cons] at hcard
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      have heq : monomial (Finsupp.single v 1 + t.toFinsupp) c * p =
          X v * (monomial t.toFinsupp c * p) := by
        rw [monomial_single_add, pow_one, mul_assoc]
      rw [heq]
      refine (ih (by omega)).mulVar v ?_
      rw [← heq]
      refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (totalDegree_monomial_le _ _) _).trans ?_
      change (Finsupp.single v 1 + t.toFinsupp).degree + p.totalDegree ≤ D
      have hdt : t.toFinsupp.degree = t.card := by
        have h := Finsupp.card_toMultiset t.toFinsupp
        rw [Multiset.toFinsupp_toMultiset] at h
        exact h.symm
      rw [map_add, Finsupp.degree_single, hdt]
      omega
  have h1 := haux m.toMultiset (by rwa [Finsupp.card_toMultiset])
  rwa [Finsupp.toMultiset_toFinsupp] at h1

private theorem PCDerivable.poly_mul {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {D : ℕ} (q : MvPolynomial V R) {p : MvPolynomial V R}
    (hp : PCDerivable F D p) (hdeg : q.totalDegree + p.totalDegree ≤ D) :
    PCDerivable F D (q * p) := by
  classical
  rw [q.as_sum, Finset.sum_mul]
  refine PCDerivable.finset_sum q.support _ fun m hm => ?_
  exact hp.monomial_mul m (q.coeff m) ((Nat.add_le_add_right (le_totalDegree hm) _).trans hdeg)

private theorem PCDerivable.of_refute {V R : Type*} [CommRing R] [Nontrivial R]
    {F : List (MvPolynomial V R)} {D : ℕ} (h : PCDerivable F D 1) :
    PC.RefutableInDegree F D := by
  rcases h with h0 | ⟨ls, hls, h1, hd⟩
  · exact absurd h0 one_ne_zero
  · exact ⟨ls, hls, h1, hd⟩

private theorem PCDerivable.comp_isProof {V R : Type*} [CommRing R]
    {F G ls : List (MvPolynomial V R)} {D : ℕ}
    (hls : PC.IsProof G ls) (hdeg : PC.degree ls ≤ D)
    (hG : ∀ g ∈ G, PCDerivable F D g) :
    ∀ p ∈ ls, PCDerivable F D p := by
  induction hls with
  | nil => simp
  | mem _ hp ih =>
    rw [PC.degree_cons, max_le_iff] at hdeg
    exact List.forall_mem_cons.2 ⟨hG _ hp, ih hdeg.2⟩
  | linear a b _ hp hq ih =>
    rw [PC.degree_cons, max_le_iff] at hdeg
    have ih' := ih hdeg.2
    exact List.forall_mem_cons.2 ⟨(ih' _ hp).linear a b (ih' _ hq), ih'⟩
  | mulVar v _ hp ih =>
    rw [PC.degree_cons, max_le_iff] at hdeg
    have ih' := ih hdeg.2
    exact List.forall_mem_cons.2 ⟨(ih' _ hp).mulVar v hdeg.1, ih'⟩

private theorem PCDerivable.aeval_isProof {V W R : Type*} [CommRing R] [IsDomain R]
    (f : V → MvPolynomial W R) {k d_in D : ℕ}
    (hf : ∀ v, (f v).totalDegree ≤ k)
    {F : List (MvPolynomial V R)} {G : List (MvPolynomial W R)}
    {ls : List (MvPolynomial V R)}
    (hls : PC.IsProof F ls) (hdeg : PC.degree ls ≤ d_in)
    (hD : k * d_in ≤ D)
    (hF : ∀ p ∈ F, PCDerivable G D (aeval f p)) :
    ∀ p ∈ ls, PCDerivable G D (aeval f p) := by
  induction hls with
  | nil => simp
  | mem _ hp ih =>
    rw [PC.degree_cons, max_le_iff] at hdeg
    exact List.forall_mem_cons.2 ⟨hF _ hp, ih hdeg.2⟩
  | linear a b _ hp hq ih =>
    rw [PC.degree_cons, max_le_iff] at hdeg
    have ih' := ih hdeg.2
    refine List.forall_mem_cons.2 ⟨?_, ih'⟩
    simpa [map_add, map_mul, aeval_C, algebraMap_eq] using (ih' _ hp).linear a b (ih' _ hq)
  | @mulVar ls' p v _ hp ih =>
    rw [PC.degree_cons, max_le_iff] at hdeg
    have ih' := ih hdeg.2
    refine List.forall_mem_cons.2 ⟨?_, ih'⟩
    rw [map_mul, aeval_X]
    by_cases hp0 : p = 0
    · simp [hp0, PCDerivable.zero]
    · have hmul_deg : (X v * p).totalDegree = 1 + p.totalDegree := by
        rw [totalDegree_mul_of_isDomain (X_ne_zero v) hp0, totalDegree_X]
      have h1_le : 1 ≤ d_in := by omega
      have hp_deg : p.totalDegree ≤ d_in - 1 := by omega
      have h1 : (aeval f p).totalDegree ≤ k * (d_in - 1) :=
        (totalDegree_aeval_le_mul f hf p).trans (Nat.mul_le_mul_left k hp_deg)
      have hsum : (f v).totalDegree + (aeval f p).totalDegree ≤ D := by
        calc (f v).totalDegree + (aeval f p).totalDegree
            ≤ k + k * (d_in - 1) := Nat.add_le_add (hf v) h1
          _ = k * (1 + (d_in - 1)) := by rw [Nat.mul_add, Nat.mul_one]
          _ = k * d_in := by rw [Nat.add_sub_cancel' h1_le]
          _ ≤ D := hD
      exact (ih' _ hp).poly_mul (f v) hsum

/-! ### Multilinearization and base case of the IPS trade-off -/

private noncomputable def radFinsupp {V : Type*} (m : V →₀ ℕ) : V →₀ ℕ :=
  m.mapRange (fun k => if k = 0 then 0 else 1) rfl

private theorem radFinsupp_apply {V : Type*} (m : V →₀ ℕ) (v : V) :
    radFinsupp m v = if m v = 0 then 0 else 1 := by
  simp [radFinsupp]

private theorem radFinsupp_support {V : Type*} (m : V →₀ ℕ) :
    (radFinsupp m).support = m.support := by
  ext v
  simp only [Finsupp.mem_support_iff, radFinsupp_apply]
  split_ifs with h <;> simp [h]

private theorem radFinsupp_degree {V : Type*} (m : V →₀ ℕ) :
    (radFinsupp m).degree = m.support.card := by
  change ∑ v ∈ (radFinsupp m).support, radFinsupp m v = m.support.card
  rw [radFinsupp_support]
  have h1 : ∀ v ∈ m.support, radFinsupp m v = 1 := fun v hv => by
    rw [radFinsupp_apply]
    simp [Finsupp.mem_support_iff.1 hv]
  rw [Finset.sum_congr rfl h1]
  simp

private theorem radFinsupp_zero {V : Type*} : radFinsupp (0 : V →₀ ℕ) = 0 := by
  ext v; simp [radFinsupp_apply]

private theorem radFinsupp_single_add {V : Type*} [DecidableEq V] (v : V) (m : V →₀ ℕ) :
    radFinsupp (Finsupp.single v 1 + m) =
      if v ∈ m.support then radFinsupp m else Finsupp.single v 1 + radFinsupp m := by
  split_ifs with hv
  · ext w
    simp only [radFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hvw : v = w
    · subst hvw
      have hpos : m v ≠ 0 := Finsupp.mem_support_iff.1 hv
      simp [hpos]
    · simp [hvw]
  · ext w
    simp only [radFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hvw : v = w
    · subst hvw
      have h0 : m v = 0 := Finsupp.notMem_support_iff.1 hv
      simp [h0]
    · simp [hvw]

private noncomputable def mlPoly {V R : Type*} [CommRing R] (p : MvPolynomial V R) :
    MvPolynomial V R :=
  ∑ m ∈ p.support, monomial (radFinsupp m) (p.coeff m)

private theorem mlPoly_eq_sum_of_subset {V R : Type*} [CommRing R]
    {p : MvPolynomial V R} {S : Finset (V →₀ ℕ)} (hS : p.support ⊆ S) :
    mlPoly p = ∑ m ∈ S, monomial (radFinsupp m) (p.coeff m) := by
  classical
  rw [mlPoly]
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, monomial_zero]

private theorem mlPoly_zero {V R : Type*} [CommRing R] : mlPoly (0 : MvPolynomial V R) = 0 := by
  simp [mlPoly]

private theorem mlPoly_one {V R : Type*} [CommRing R] : mlPoly (1 : MvPolynomial V R) = 1 := by
  classical
  by_cases h0 : (1 : R) = 0
  · have h10 : (1 : MvPolynomial V R) = 0 := by rw [← C_1, h0, map_zero]
    rw [h10, mlPoly_zero]
  · rw [mlPoly_eq_sum_of_subset (S := {0}) (by
      intro m hm
      rw [show (1 : MvPolynomial V R) = monomial 0 1 from rfl] at hm
      exact support_monomial_subset hm)]
    simp [radFinsupp_zero]

private theorem mlPoly_add {V R : Type*} [CommRing R] (p q : MvPolynomial V R) :
    mlPoly (p + q) = mlPoly p + mlPoly q := by
  classical
  let S := p.support ∪ q.support
  rw [mlPoly_eq_sum_of_subset (S := S) support_add,
    mlPoly_eq_sum_of_subset (S := S) subset_union_left,
    mlPoly_eq_sum_of_subset (S := S) subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

private theorem mlPoly_C_mul {V R : Type*} [CommRing R] (a : R) (p : MvPolynomial V R) :
    mlPoly (C a * p) = C a * mlPoly p := by
  classical
  have hsub : (C a * p).support ⊆ p.support := by
    rw [C_mul']; exact support_smul
  rw [mlPoly_eq_sum_of_subset hsub, mlPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, C_mul_monomial]

private theorem mlPoly_monomial {V R : Type*} [CommRing R] (m : V →₀ ℕ) (c : R) :
    mlPoly (monomial m c) = monomial (radFinsupp m) c := by
  classical
  rw [mlPoly_eq_sum_of_subset (S := {m}) support_monomial_subset]
  simp

private theorem totalDegree_mlPoly_le {V R : Type*} [CommRing R] {p : MvPolynomial V R} {d : ℕ}
    (hp : ∀ m ∈ p.support, m.support.card ≤ d) : (mlPoly p).totalDegree ≤ d := by
  rw [mlPoly]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_monomial_le _ _).trans ?_
  change (radFinsupp m).degree ≤ d
  rw [radFinsupp_degree]
  exact hp m hm

private theorem pcDerivable_monomial_sub_rad {V R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} (m : V →₀ ℕ) (c : R)
    (hbool : ∀ v ∈ m.support, boolAxiom v ∈ F) :
    PCDerivable F m.degree (monomial m c - monomial (radFinsupp m) c) := by
  classical
  have hmain : ∀ (k : ℕ) (m : V →₀ ℕ), m.degree ≤ k →
      (∀ v ∈ m.support, boolAxiom v ∈ F) →
      PCDerivable F m.degree (monomial m c - monomial (radFinsupp m) c) := by
    intro k
    induction k with
    | zero =>
      intro m hdeg _
      have hm0 : m = 0 := by
        ext v
        by_contra hne
        have hv : v ∈ m.support := Finsupp.mem_support_iff.2 hne
        have hpos : 0 < m v := Nat.pos_of_ne_zero hne
        have hle : m v ≤ m.degree := by
          change m v ≤ ∑ w ∈ m.support, m w
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
        omega
      subst hm0
      rw [radFinsupp_zero, sub_self]
      exact PCDerivable.zero
    | succ k ih =>
      intro m hdeg hb
      by_cases hml : ∀ v ∈ m.support, m v = 1
      · have hrad : radFinsupp m = m := by
          ext v
          rw [radFinsupp_apply]
          by_cases hv : m v = 0
          · simp [hv]
          · simp [hml v (Finsupp.mem_support_iff.2 hv)]
        rw [hrad, sub_self]
        exact PCDerivable.zero
      · push Not at hml
        obtain ⟨v, hv, hv1⟩ := hml
        have hv2 : 2 ≤ m v := by
          have := Finsupp.mem_support_iff.1 hv; omega
        let m₁ : V →₀ ℕ := m - Finsupp.single v 1
        let m₂ : V →₀ ℕ := m - Finsupp.single v 2
        have hm_eq2 : m₂ + Finsupp.single v 2 = m := by
          ext w
          simp only [m₂, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        have hm₁_eq : m₂ + Finsupp.single v 1 = m₁ := by
          ext w
          simp only [m₁, m₂, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        have hm_eq1 : m₁ + Finsupp.single v 1 = m := by
          ext w
          simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        have hdeg_m₁ : m₁.degree + 1 = m.degree := by
          have := congrArg Finsupp.degree hm_eq1
          rw [map_add, Finsupp.degree_single] at this
          exact this
        have hdeg_m₂ : m₂.degree + 2 = m.degree := by
          have := congrArg Finsupp.degree hm_eq2
          rw [map_add, Finsupp.degree_single] at this
          exact this
        have hsupp_m₁ : m₁.support = m.support := by
          ext w
          simp only [m₁, Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · simp
        have hrad_m₁ : radFinsupp m₁ = radFinsupp m := by
          ext w
          simp only [radFinsupp_apply, m₁, Finsupp.tsub_apply]
          by_cases h : v = w
          · subst h
            simp only [Finsupp.single_eq_same, show m v - 1 ≠ 0 by omega, show m v ≠ 0 by omega,
              ↓reduceIte]
          · simp only [Finsupp.single_apply, h, ↓reduceIte, Nat.sub_zero]
        have hstep : monomial m c - monomial m₁ c = monomial m₂ c * boolAxiom v := by
          rw [boolAxiom, mul_sub, ← hm_eq2, ← hm₁_eq]
          have hsq : (X v : MvPolynomial V R) ^ 2 = monomial (Finsupp.single v 2) 1 := by
            rw [X, monomial_pow, one_pow]; simp
          rw [hsq, X, monomial_mul_monomial, monomial_mul_monomial, mul_one]
        have hd1 : PCDerivable F m.degree (monomial m c - monomial m₁ c) := by
          rw [hstep]
          have hax : PCDerivable F m.degree (boolAxiom v) :=
            PCDerivable.of_mem (hb v hv) ((totalDegree_boolAxiom_le v).trans (by omega))
          exact hax.monomial_mul m₂ c
            ((Nat.add_le_add_left (totalDegree_boolAxiom_le v) _).trans (by omega))
        have hd2 : PCDerivable F m.degree (monomial m₁ c - monomial (radFinsupp m) c) := by
          rw [← hrad_m₁]
          exact (ih m₁ (by omega) (fun w hw => hb w (hsupp_m₁ ▸ hw))).mono (by omega)
        have htot : monomial m c - monomial (radFinsupp m) c =
            (monomial m c - monomial m₁ c) + (monomial m₁ c - monomial (radFinsupp m) c) := by
          ring
        rw [htot]
        exact hd1.add hd2
  exact hmain m.degree m le_rfl hbool

/-- Base case (`0` wide monomials): if every monomial in every line of a `PC` proof `ls` has at
most `d` distinct variables, and every axiom of `F` has degree `≤ d₀`, then every `mlPoly p` is
`PC`-derivable in degree `≤ max (d + 1) (max d₀ 2)`. -/
private theorem pc_refutableInDegree_of_no_wide {V R : Type*} [CommRing R] [Nontrivial R]
    {F ls : List (MvPolynomial V R)} {U : Finset V} {d d₀ : ℕ}
    (hU_F : ∀ f ∈ F, ∀ m ∈ f.support, ∀ v ∈ m.support, v ∈ U)
    (hU_ls : ∀ p ∈ ls, ∀ m ∈ p.support, ∀ v ∈ m.support, v ∈ U)
    (hdeg_F : ∀ f ∈ F, f.totalDegree ≤ d₀)
    (hbool : ∀ v ∈ U, boolAxiom v ∈ F)
    (hproof : PC.IsProof F ls) (h1 : 1 ∈ ls)
    (hwide : ∀ p ∈ ls, ∀ m ∈ p.support, m.support.card ≤ d) :
    PC.RefutableInDegree F (max (d + 1) (max d₀ 2)) := by
  classical
  let D := max (d + 1) (max d₀ 2)
  have hml_proof : ∀ {ls' : List (MvPolynomial V R)}, PC.IsProof F ls' →
      (∀ p ∈ ls', ∀ m ∈ p.support, ∀ v ∈ m.support, v ∈ U) →
      (∀ p ∈ ls', ∀ m ∈ p.support, m.support.card ≤ d) →
      ∀ p ∈ ls', PCDerivable F D (mlPoly p) := by
    intro ls' hls'
    induction hls' with
    | nil => intro _ _ p hp; cases hp
    | @mem ls0 f _ hf ih =>
      intro hU0 hw0
      refine List.forall_mem_cons.2 ⟨?_, ih (fun p hp => hU0 p (List.mem_cons_of_mem _ hp))
        (fun p hp => hw0 p (List.mem_cons_of_mem _ hp))⟩
      have hfd : f.totalDegree ≤ D := (hdeg_F f hf).trans (by omega)
      have hf_der : PCDerivable F D f := PCDerivable.of_mem hf hfd
      have hdiff : f - mlPoly f =
          ∑ m ∈ f.support, (monomial m (f.coeff m) - monomial (radFinsupp m) (f.coeff m)) := by
        rw [Finset.sum_sub_distrib, ← f.as_sum, mlPoly]
      have hdiff_der : PCDerivable F D (f - mlPoly f) := by
        rw [hdiff]
        refine PCDerivable.finset_sum f.support _ fun m hm => ?_
        have hmd : m.degree ≤ D := (le_totalDegree hm).trans hfd
        exact (pcDerivable_monomial_sub_rad m (f.coeff m) fun v hv =>
          hbool v (hU_F f hf m hm v hv)).mono hmd
      have heq : mlPoly f = f - (f - mlPoly f) := by ring
      rw [heq]
      exact hf_der.sub hdiff_der
    | @linear ls0 p q a b _ hp hq ih =>
      intro hU0 hw0
      have ih' := ih (fun r hr => hU0 r (List.mem_cons_of_mem _ hr))
        (fun r hr => hw0 r (List.mem_cons_of_mem _ hr))
      refine List.forall_mem_cons.2 ⟨?_, ih'⟩
      rw [mlPoly_add, mlPoly_C_mul, mlPoly_C_mul]
      exact (ih' p hp).linear a b (ih' q hq)
    | @mulVar ls0 p v _ hp ih =>
      intro hU0 hw0
      have ih' := ih (fun r hr => hU0 r (List.mem_cons_of_mem _ hr))
        (fun r hr => hw0 r (List.mem_cons_of_mem _ hr))
      refine List.forall_mem_cons.2 ⟨?_, ih'⟩
      have hvp_deg : (X v * mlPoly p).totalDegree ≤ D := by
        refine (totalDegree_mul _ _).trans ?_
        have h1' : (X v : MvPolynomial V R).totalDegree ≤ 1 := (totalDegree_X v).le
        have h2' : (mlPoly p).totalDegree ≤ d :=
          totalDegree_mlPoly_le (hw0 p (List.mem_cons_of_mem _ hp))
        omega
      have hXp : PCDerivable F D (X v * mlPoly p) := (ih' p hp).mulVar v hvp_deg
      have hX_expand : X v * p =
        ∑ m ∈ p.support, monomial (Finsupp.single v 1 + m) (p.coeff m) := by
        conv_lhs => rw [p.as_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [X, monomial_mul_monomial, one_mul]
      have hml_Xp : mlPoly (X v * p) =
          ∑ m ∈ p.support, monomial (radFinsupp (Finsupp.single v 1 + m)) (p.coeff m) := by
        rw [hX_expand]
        have hsum_ml : ∀ (s : Finset (V →₀ ℕ)) (g : (V →₀ ℕ) → MvPolynomial V R),
            mlPoly (∑ m ∈ s, g m) = ∑ m ∈ s, mlPoly (g m) := fun s g => by
          induction s using Finset.induction_on with
          | empty => simp [mlPoly_zero]
          | @insert a t hat ihs => rw [Finset.sum_insert hat, mlPoly_add, ihs,
            Finset.sum_insert hat]
        rw [hsum_ml]
        exact Finset.sum_congr rfl fun m _ => mlPoly_monomial _ _
      have hX_mlp : X v * mlPoly p =
          ∑ m ∈ p.support, monomial (Finsupp.single v 1 + radFinsupp m) (p.coeff m) := by
        rw [mlPoly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [X, monomial_mul_monomial, one_mul]
      have hdiff_der : PCDerivable F D (X v * mlPoly p - mlPoly (X v * p)) := by
        rw [hX_mlp, hml_Xp, ← Finset.sum_sub_distrib]
        refine PCDerivable.finset_sum p.support _ fun m hm => ?_
        rw [radFinsupp_single_add v m]
        by_cases hv : v ∈ m.support
        · simp only [hv, ↓reduceIte]
          let m' := radFinsupp m - Finsupp.single v 1
          have hrv : radFinsupp m v = 1 := by
            rw [radFinsupp_apply]; simp [Finsupp.mem_support_iff.1 hv]
          have h1' : m' + Finsupp.single v 1 = radFinsupp m := by
            ext w; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h
            · subst h; omega
            · simp
          have h2' : m' + Finsupp.single v 2 = Finsupp.single v 1 + radFinsupp m := by
            ext w; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h
            · subst h; omega
            · simp
          have hdeg_m' : m'.degree + 1 = m.support.card := by
            have := congrArg Finsupp.degree h1'
            rw [map_add, Finsupp.degree_single, radFinsupp_degree] at this
            exact this
          have hterm : monomial (Finsupp.single v 1 + radFinsupp m) (p.coeff m) -
              monomial (radFinsupp m) (p.coeff m) = monomial m' (p.coeff m) * boolAxiom v := by
            rw [boolAxiom, mul_sub, ← h2', ← h1']
            have hsq : (X v : MvPolynomial V R) ^ 2 = monomial (Finsupp.single v 2) 1 := by
              rw [X, monomial_pow, one_pow]; simp
            rw [hsq, X, monomial_mul_monomial, monomial_mul_monomial, mul_one]
          rw [hterm]
          have hvU : v ∈ U := hU0 p (List.mem_cons_of_mem _ hp) m hm v hv
          have hmd : m.support.card ≤ d := hw0 p (List.mem_cons_of_mem _ hp) m hm
          have hax : PCDerivable F D (boolAxiom v) :=
            PCDerivable.of_mem (hbool v hvU) ((totalDegree_boolAxiom_le v).trans (by omega))
          exact hax.monomial_mul m' (p.coeff m)
            ((Nat.add_le_add_left (totalDegree_boolAxiom_le v) _).trans (by omega))
        · simp only [hv, ↓reduceIte, sub_self]
          exact PCDerivable.zero
      have heq : mlPoly (X v * p) = X v * mlPoly p - (X v * mlPoly p - mlPoly (X v * p)) := by
        ring
      rw [heq]
      exact hXp.sub hdiff_der
  have h1_der := hml_proof hproof hU_ls hwide 1 h1
  rw [mlPoly_one] at h1_der
  exact h1_der.of_refute

/-! ### Single-variable restriction and lifting for PCR -/

private noncomputable def restrictLit {W R : Type*} [CommRing R] [DecidableEq W]
    (w₀ : W) (b : Bool) (l : Literal W) : MvPolynomial (Literal W) R :=
  if l.1 = w₀ then (if l.2 = b then 1 else 0) else X l

private noncomputable def restrictSub {W R : Type*} [CommRing R] [DecidableEq W]
    (w₀ : W) (b : Bool) : MvPolynomial (Literal W) R →ₐ[R] MvPolynomial (Literal W) R :=
  aeval (restrictLit w₀ b)

private theorem totalDegree_restrictLit_le_one {W R : Type*} [CommRing R] [DecidableEq W]
    (w₀ : W) (b : Bool) (l : Literal W) : (restrictLit (R := R) w₀ b l).totalDegree ≤ 1 := by
  dsimp only [restrictLit]
  split_ifs
  · simp
  · simp
  · rw [X]; exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_restrictSub_le {W R : Type*} [CommRing R] [DecidableEq W]
    (w₀ : W) (b : Bool) (p : MvPolynomial (Literal W) R) :
    (restrictSub w₀ b p).totalDegree ≤ p.totalDegree := by
  dsimp only [restrictSub]
  simpa using totalDegree_aeval_le_mul (restrictLit (R := R) w₀ b)
    (totalDegree_restrictLit_le_one w₀ b) p

private theorem restrictSub_monomial {W R : Type*} [CommRing R] [DecidableEq W]
    (w₀ : W) (b : Bool) (m : Literal W →₀ ℕ) (c : R) :
    restrictSub w₀ b (monomial m c) =
      if (w₀, !b) ∈ m.support then 0 else monomial (m.erase (w₀, b)) c := by
  classical
  rw [restrictSub, aeval_monomial, algebraMap_eq]
  split_ifs with hneg
  · have hzero : ∏ l ∈ m.support, restrictLit (R := R) w₀ b l ^ m l = 0 := by
      refine Finset.prod_eq_zero hneg ?_
      have hpos : m (w₀, !b) ≠ 0 := Finsupp.mem_support_iff.1 hneg
      have hne : (!b : Bool) ≠ b := by cases b <;> decide
      simp [restrictLit, hne, zero_pow hpos]
    change C c * (∏ l ∈ m.support, restrictLit (R := R) w₀ b l ^ m l) = 0
    rw [hzero, mul_zero]
  · change C c * (∏ l ∈ m.support, restrictLit (R := R) w₀ b l ^ m l) =
      monomial (m.erase (w₀, b)) c
    have hprod_eq : ∏ l ∈ m.support, restrictLit (R := R) w₀ b l ^ m l =
        ∏ l ∈ (m.erase (w₀, b)).support, (X l : MvPolynomial (Literal W) R) ^ m l := by
      rw [Finsupp.support_erase]
      by_cases hpos : (w₀, b) ∈ m.support
      · rw [← Finset.mul_prod_erase _ _ hpos]
        have h1 : restrictLit (R := R) w₀ b (w₀, b) ^ m (w₀, b) = 1 := by simp [restrictLit]
        rw [h1, one_mul]
        refine Finset.prod_congr rfl fun l hl => ?_
        have hne_b : l ≠ (w₀, b) := (mem_erase.1 hl).1
        have hmem : l ∈ m.support := (mem_erase.1 hl).2
        have hne_w : l.1 ≠ w₀ := by
          intro hw
          rcases l with ⟨w, c'⟩
          dsimp only at hw; subst hw
          cases c' <;> cases b <;> simp_all
        simp [restrictLit, hne_w]
      · rw [Finset.erase_eq_of_notMem hpos]
        refine Finset.prod_congr rfl fun l hl => ?_
        have hne_w : l.1 ≠ w₀ := by
          intro hw
          rcases l with ⟨w, c'⟩
          dsimp only at hw; subst hw
          cases c' <;> cases b <;> simp_all
        simp [restrictLit, hne_w]
    rw [hprod_eq]
    have hmon' : (∏ l ∈ (m.erase (w₀, b)).support,
        (X l : MvPolynomial (Literal W) R) ^ (m.erase (w₀, b)) l) =
        monomial (m.erase (w₀, b)) 1 := by
      have h := aeval_monomial (R := R) (g := (X : Literal W → MvPolynomial (Literal W) R))
        (d := m.erase (w₀, b)) (r := (1 : R))
      rw [aeval_X_left, AlgHom.id_apply, algebraMap_eq, C_1, one_mul] at h
      exact h.symm
    have hcongr : (∏ l ∈ (m.erase (w₀, b)).support, (X l : MvPolynomial (Literal W) R) ^ m l) =
        ∏ l ∈ (m.erase (w₀, b)).support,
          (X l : MvPolynomial (Literal W) R) ^ (m.erase (w₀, b)) l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [Finsupp.support_erase] at hl
      rw [Finsupp.erase_ne (mem_erase.1 hl).1]
    rw [hcongr, hmon', C_mul_monomial, mul_one]

private theorem restrictSub_vars {W R : Type*} [CommRing R] [DecidableEq W]
    (w₀ : W) (b : Bool) {U : Finset W} {p : MvPolynomial (Literal W) R}
    (hU : ∀ m ∈ p.support, ∀ l ∈ m.support, l.1 ∈ U) :
    ∀ m' ∈ (restrictSub w₀ b p).support, ∀ l ∈ m'.support, l.1 ∈ U.erase w₀ := by
  classical
  intro m' hm' l hl
  rw [p.as_sum, map_sum] at hm'
  obtain ⟨m, hm, hm'_sub⟩ := mem_biUnion.1 (support_sum hm')
  rw [restrictSub_monomial] at hm'_sub
  split_ifs at hm'_sub with hneg
  · simp at hm'_sub
  · have hm'_eq : m' = m.erase (w₀, b) := mem_singleton.1 (support_monomial_subset hm'_sub)
    subst hm'_eq
    rw [Finsupp.support_erase] at hl
    have hne_b : l ≠ (w₀, b) := (mem_erase.1 hl).1
    have hl_m : l ∈ m.support := (mem_erase.1 hl).2
    have hne_w : l.1 ≠ w₀ := by
      intro hw
      rcases l with ⟨w, c'⟩
      dsimp only at hw; subst hw
      cases c' <;> cases b <;> simp_all
    exact mem_erase.2 ⟨hne_w, hU m hm l hl_m⟩

private theorem restrictSub_isProof {W R : Type*} [CommRing R] [DecidableEq W]
    (w₀ : W) (b : Bool) {F ls : List (MvPolynomial (Literal W) R)}
    (h : PC.IsProof F ls) :
    PC.IsProof (F.map (restrictSub w₀ b)) (ls.map (restrictSub w₀ b)) := by
  induction h with
  | nil => exact PC.IsProof.nil
  | mem _ hp ih => exact ih.mem (List.mem_map.2 ⟨_, hp, rfl⟩)
  | linear a c _ hp hq ih =>
    simpa [map_add, map_mul, aeval_C, algebraMap_eq] using
      ih.linear a c (List.mem_map.2 ⟨_, hp, rfl⟩) (List.mem_map.2 ⟨_, hq, rfl⟩)
  | @mulVar ls' p l _ hp ih =>
    rw [List.map_cons, map_mul]
    have hmem : restrictSub w₀ b p ∈ ls'.map (restrictSub w₀ b) :=
      List.mem_map.2 ⟨p, hp, rfl⟩
    rw [show restrictSub w₀ b (X l) = restrictLit w₀ b l from aeval_X _ _]
    dsimp only [restrictLit]
    split_ifs
    · simpa using ih.linear 1 0 hmem hmem
    · simpa using ih.linear 0 0 hmem hmem
    · exact ih.mulVar l hmem

private theorem restrictSub_boolAxiom_of_ne {W R : Type*} [CommRing R] [DecidableEq W]
    {w₀ w : W} (hne : w ≠ w₀) (b c : Bool) :
    restrictSub (R := R) w₀ b (boolAxiom (w, c)) = boolAxiom (w, c) := by
  simp [restrictSub, boolAxiom, restrictLit, hne]

private theorem restrictSub_complementAxiom_of_ne {W R : Type*} [CommRing R] [DecidableEq W]
    {w₀ w : W} (hne : w ≠ w₀) (b : Bool) :
    restrictSub (R := R) w₀ b (PCR.complementAxiom w) = PCR.complementAxiom w := by
  simp [restrictSub, PCR.complementAxiom, restrictLit, hne]

/-- Wide monomials in a polynomial (distinct-literal support card `> d`). -/
private noncomputable def wideMonomials {V R : Type*} [CommRing R]
    (d : ℕ) (p : MvPolynomial V R) : Finset (V →₀ ℕ) :=
  p.support.filter fun m => d < m.support.card

/-- Total number of wide monomials across all lines of a `PC` proof. -/
private noncomputable def wideCount {V R : Type*} [CommRing R]
    (d : ℕ) (ls : List (MvPolynomial V R)) : ℕ :=
  (ls.map fun p => (wideMonomials d p).card).sum

/-- Number of wide monomials across `ls` containing literal `l`. -/
private noncomputable def wideHits {V R : Type*} [CommRing R]
    (d : ℕ) (ls : List (MvPolynomial V R)) (l : V) : ℕ :=
  (ls.map fun p => ((wideMonomials d p).filter fun m => m l ≠ 0).card).sum

private theorem wideCount_le_size {V R : Type*} [CommRing R]
    (d : ℕ) (ls : List (MvPolynomial V R)) : wideCount d ls ≤ PC.size ls := by
  induction ls with
  | nil => simp [wideCount]
  | cons p tl ih =>
    simp only [wideCount, List.map_cons, List.sum_cons, PC.size_cons] at ih ⊢
    exact Nat.add_le_add (Finset.card_filter_le _ _) ih

private theorem wideCount_restrictSub_le {W R : Type*} [CommRing R] [DecidableEq W]
    (w₀ : W) (b : Bool) (d : ℕ) (ls : List (MvPolynomial (Literal W) R)) :
    wideCount d (ls.map (restrictSub w₀ b)) + wideHits d ls (w₀, !b) ≤ wideCount d ls := by
  classical
  have hline : ∀ p : MvPolynomial (Literal W) R,
      (wideMonomials d (restrictSub w₀ b p)).card +
        ((wideMonomials d p).filter fun m => m (w₀, !b) ≠ 0).card ≤
      (wideMonomials d p).card := by
    intro p
    let Skeep := (wideMonomials d p).filter fun m => m (w₀, !b) = 0
    let Skill := (wideMonomials d p).filter fun m => m (w₀, !b) ≠ 0
    have hpart : Skeep.card + Skill.card = (wideMonomials d p).card := by
      simp only [Skeep, Skill, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ m ∈ wideMonomials d p,
          (if m (w₀, !b) = 0 then 1 else 0) + (if m (w₀, !b) ≠ 0 then 1 else 0) = 1 := by
        intro m _; by_cases h : m (w₀, !b) = 0 <;> simp [h]
      rw [Finset.sum_congr rfl h1]; simp
    have hsub : wideMonomials d (restrictSub w₀ b p) ⊆ Skeep.image (fun m => m.erase (w₀, b)) := by
      intro m' hm'
      have hm'_s : m' ∈ (restrictSub w₀ b p).support := (mem_filter.1 hm').1
      have hm'_d : d < m'.support.card := (mem_filter.1 hm').2
      rw [p.as_sum, map_sum] at hm'_s
      obtain ⟨m, hm, hm'_sub⟩ := mem_biUnion.1 (support_sum hm'_s)
      rw [restrictSub_monomial] at hm'_sub
      split_ifs at hm'_sub with hneg
      · simp at hm'_sub
      · have hm'_eq : m' = m.erase (w₀, b) := mem_singleton.1 (support_monomial_subset hm'_sub)
        refine mem_image.2 ⟨m, mem_filter.2 ⟨mem_filter.2 ⟨hm, ?_⟩,
          Finsupp.notMem_support_iff.1 hneg⟩, hm'_eq.symm⟩
        have hle : m'.support.card ≤ m.support.card := by
          rw [hm'_eq, Finsupp.support_erase]; exact Finset.card_erase_le
        omega
    have hcard : (wideMonomials d (restrictSub w₀ b p)).card ≤ Skeep.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    dsimp only [Skill] at hpart
    omega
  induction ls with
  | nil => simp [wideCount, wideHits]
  | cons p tl ih =>
    simp only [List.map_cons, wideCount, wideHits, List.sum_cons] at ih ⊢
    have hp := hline p
    omega

private theorem exists_heavy_literal {W R : Type*} [CommRing R]
    {U : Finset W} {ls : List (MvPolynomial (Literal W) R)} {d : ℕ}
    (hU : ∀ p ∈ ls, ∀ m ∈ p.support, ∀ l ∈ m.support, l.1 ∈ U)
    (hk : 0 < wideCount d ls) :
    ∃ l₀ : Literal W, l₀.1 ∈ U ∧ d * wideCount d ls ≤ 2 * #U * wideHits d ls l₀ := by
  classical
  let Lits : Finset (Literal W) := U.biUnion fun w => {(w, true), (w, false)}
  have hLits_card : #Lits ≤ 2 * #U := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ w ∈ U, #({(w, true), (w, false)} : Finset (Literal W))
        ≤ ∑ _ ∈ U, 2 := sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * #U := by simp [Nat.mul_comm]
  have hmem_Lits : ∀ p ∈ ls, ∀ m ∈ p.support, m.support ⊆ Lits := by
    intro p hp m hm l hl
    refine mem_biUnion.2 ⟨l.1, hU p hp m hm l hl, ?_⟩
    rcases l with ⟨w, _ | _⟩ <;> simp
  have hsum_ge : (d + 1) * wideCount d ls ≤ ∑ l ∈ Lits, wideHits d ls l := by
    have hline : ∀ p ∈ ls,
        (d + 1) * (wideMonomials d p).card ≤
          ∑ l ∈ Lits, ((wideMonomials d p).filter fun m => m l ≠ 0).card := by
      intro p hp
      have hswap : ∑ l ∈ Lits, ((wideMonomials d p).filter fun m => m l ≠ 0).card =
          ∑ m ∈ wideMonomials d p, (Lits.filter fun l => m l ≠ 0).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc (d + 1) * (wideMonomials d p).card
          = ∑ _ ∈ wideMonomials d p, (d + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ m ∈ wideMonomials d p, (Lits.filter fun l => m l ≠ 0).card := by
            refine sum_le_sum fun m hm => ?_
            have hfilt : Lits.filter (fun l => m l ≠ 0) = m.support := by
              ext l
              simp only [mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
              exact fun hl => hmem_Lits p hp m (mem_filter.1 hm).1 (Finsupp.mem_support_iff.2 hl)
            rw [hfilt]
            exact (mem_filter.1 hm).2
    clear hLits_card hk
    induction ls with
    | nil => simp [wideCount, wideHits]
    | cons p tl ih =>
      simp only [wideCount, wideHits, List.map_cons, List.sum_cons, Nat.mul_add]
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (hline p List.mem_cons_self)
        (ih (fun q hq => hU q (List.mem_cons_of_mem _ hq))
          (fun q hq => hmem_Lits q (List.mem_cons_of_mem _ hq))
          (fun q hq => hline q (List.mem_cons_of_mem _ hq)))
  have hLits_ne : Lits.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_ge
    have hpos : 0 < (d + 1) * wideCount d ls := Nat.mul_pos (Nat.succ_pos d) hk
    omega
  obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image Lits (wideHits d ls) hLits_ne
  have hsum_le : ∑ l ∈ Lits, wideHits d ls l ≤ #Lits * wideHits d ls l₀ := by
    calc ∑ l ∈ Lits, wideHits d ls l
        ≤ ∑ _ ∈ Lits, wideHits d ls l₀ := sum_le_sum fun l hl => hmax l hl
      _ = #Lits * wideHits d ls l₀ := by simp
  have hl₀_U : l₀.1 ∈ U := by
    obtain ⟨w, hw, hmem⟩ := mem_biUnion.1 hl₀
    rcases mem_insert.1 hmem with rfl | h2
    · exact hw
    · rw [mem_singleton.1 h2]; exact hw
  refine ⟨l₀, hl₀_U, ?_⟩
  have h1 : d * wideCount d ls ≤ (d + 1) * wideCount d ls :=
    Nat.mul_le_mul_right _ (Nat.le_succ d)
  have h2 : #Lits * wideHits d ls l₀ ≤ 2 * #U * wideHits d ls l₀ :=
    Nat.mul_le_mul_right _ hLits_card
  omega

/-- Geometric series identity `a ^ k - 1 = (∑ j ∈ range k, a ^ j) * (a - 1)` in any comm ring. -/
private theorem pow_sub_one_eq_sum_mul {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    a ^ k - 1 = (∑ j ∈ range k, a ^ j) * (a - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    ring

/-- Branch-1 lifting: if `F.map (restrictSub w₀ (!c₀))` has a degree-`≤ D₁` `PC` refutation,
and `F` has degree `≤ d₀` and contains `boolAxiom (w₀, !c₀)` and `complementAxiom w₀`, then
`X (w₀, !c₀)` is `PC`-derivable from `F` in degree `≤ max (D₁ + 1) (max (d₀ + 1) 2)`. -/
private theorem pcDerivable_neg_lit_of_branch1 {W R : Type*} [CommRing R] [DecidableEq W]
    {F : List (MvPolynomial (Literal W) R)} {w₀ : W} {c₀ : Bool} {d₀ D₁ : ℕ}
    (hdeg_F : ∀ f ∈ F, f.totalDegree ≤ d₀)
    (hbool : boolAxiom (w₀, !c₀) ∈ F)
    (hcomp : PCR.complementAxiom w₀ ∈ F)
    (href : PC.RefutableInDegree (F.map (restrictSub w₀ (!c₀))) D₁) :
    PCDerivable F (max (D₁ + 1) (max (d₀ + 1) 2)) (X (w₀, !c₀)) := by
  classical
  let D := max (D₁ + 1) (max (d₀ + 1) 2)
  let l₀ : Literal W := (w₀, c₀)
  let l₁ : Literal W := (w₀, !c₀)
  have hX_le : ∀ l : Literal W, (X l : MvPolynomial (Literal W) R).totalDegree ≤ 1 := fun l => by
    rw [X]; exact (totalDegree_monomial_le _ _).trans_eq (by simp)
  have hcomp_eq : PCR.complementAxiom (R := R) w₀ = X l₀ + X l₁ - 1 := by
    cases c₀
    · simp only [PCR.complementAxiom, l₀, l₁, Bool.not_false]; ring
    · simp only [PCR.complementAxiom, l₀, l₁, Bool.not_true]
  have hprod_der : PCDerivable F D (X l₀ * X l₁) := by
    have h1 : (X l₀ : MvPolynomial (Literal W) R) * X l₁ =
        X l₁ * PCR.complementAxiom w₀ - boolAxiom l₁ := by
      rw [hcomp_eq, boolAxiom]; ring
    rw [h1]
    have hc : PCDerivable F D (PCR.complementAxiom w₀) :=
      PCDerivable.of_mem hcomp ((PCR.totalDegree_complementAxiom_le w₀).trans (by omega))
    have hb : PCDerivable F D (boolAxiom l₁) :=
      PCDerivable.of_mem hbool ((totalDegree_boolAxiom_le l₁).trans (by omega))
    refine (hc.mulVar l₁ ?_).sub hb
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (hX_le l₁) (PCR.totalDegree_complementAxiom_le w₀)).trans (by omega))
  have hdiff_mon : ∀ (m : Literal W →₀ ℕ) (c : R), m.degree ≤ d₀ →
      PCDerivable F D (X l₁ * (monomial m c - restrictSub w₀ (!c₀) (monomial m c))) := by
    intro m c hmd
    rw [restrictSub_monomial]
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
      have heq : X l₁ * monomial m c = monomial m' c * (X l₀ * X l₁) := by
        rw [← hm_eq, X, X, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial]
        congr 1
        · abel_nf
        · ring
      rw [heq]
      have hdeg_prod : (X l₀ * X l₁ : MvPolynomial (Literal W) R).totalDegree ≤ 2 :=
        (totalDegree_mul _ _).trans (Nat.add_le_add (hX_le l₀) (hX_le l₁))
      exact hprod_der.monomial_mul m' c (by omega)
    · simp only [hl0, ↓reduceIte]
      by_cases hl1 : l₁ ∈ m.support
      · let k := m l₁
        have hk : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl1)
        let m' := m.erase l₁
        have hm_eq : m' + Finsupp.single l₁ k = m := by
          ext x
          rw [Finsupp.add_apply]
          by_cases h : x = l₁
          · subst h; simp [m', k]
          · simp only [m', Finsupp.erase_ne h, Finsupp.single_apply, Ne.symm h, ↓reduceIte,
              add_zero]
        have hdeg_m' : m'.degree + k = m.degree := by
          have := congrArg Finsupp.degree hm_eq
          rw [map_add, Finsupp.degree_single] at this; exact this
        have heq : X l₁ * (monomial m c - monomial m' c) =
            ∑ j ∈ range k, monomial (m' + Finsupp.single l₁ j) c * boolAxiom l₁ := by
          have hxk : (X l₁ : MvPolynomial (Literal W) R) ^ k =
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
          rw [hpow, pow_sub_one_eq_sum_mul, hrearr, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hxj : (X l₁ : MvPolynomial (Literal W) R) ^ j =
              monomial (Finsupp.single l₁ j) 1 := by
            rw [X, monomial_pow, one_pow]; simp
          rw [hxj, monomial_mul_monomial, mul_one]
        rw [heq]
        refine PCDerivable.finset_sum (range k) _ fun j hj => ?_
        have hjk : j < k := mem_range.1 hj
        have hax : PCDerivable F D (boolAxiom l₁) :=
          PCDerivable.of_mem hbool ((totalDegree_boolAxiom_le l₁).trans (by omega))
        refine hax.monomial_mul (m' + Finsupp.single l₁ j) c ?_
        rw [map_add, Finsupp.degree_single]
        have hbd := totalDegree_boolAxiom_le (R := R) l₁
        omega
      · have herase : m.erase l₁ = m := Finsupp.erase_of_notMem_support hl1
        rw [herase, sub_self, mul_zero]
        exact PCDerivable.zero
  have hF_lift : ∀ f ∈ F, PCDerivable F D (X l₁ * restrictSub w₀ (!c₀) f) := by
    intro f hf
    have hf_der : PCDerivable F D f := PCDerivable.of_mem hf ((hdeg_F f hf).trans (by omega))
    have hXf : PCDerivable F D (X l₁ * f) :=
      hf_der.mulVar l₁ ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (hX_le l₁) (hdeg_F f hf)).trans (by omega)))
    have hdiff : PCDerivable F D (X l₁ * (f - restrictSub w₀ (!c₀) f)) := by
      have hexp : X l₁ * (f - restrictSub w₀ (!c₀) f) =
          ∑ m ∈ f.support, X l₁ * (monomial m (f.coeff m) -
            restrictSub w₀ (!c₀) (monomial m (f.coeff m))) := by
        conv_lhs => rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hexp]
      refine PCDerivable.finset_sum f.support _ fun m hm =>
        hdiff_mon m (f.coeff m) ((le_totalDegree hm).trans (hdeg_F f hf))
    have heq : X l₁ * restrictSub w₀ (!c₀) f = X l₁ * f - X l₁ * (f - restrictSub w₀ (!c₀) f) := by
      ring
    rw [heq]
    exact hXf.sub hdiff
  obtain ⟨ls₁, hls₁, h1, hd₁⟩ := href
  have hmul_proof : ∀ {ls' : List (MvPolynomial (Literal W) R)},
      PC.IsProof (F.map (restrictSub w₀ (!c₀))) ls' → PC.degree ls' ≤ D₁ →
      ∀ p ∈ ls', PCDerivable F D (X l₁ * p) := by
    intro ls' hls'
    induction hls' with
    | nil => intro _ p hp; cases hp
    | mem _ hp ih =>
      intro hd
      rw [PC.degree_cons, max_le_iff] at hd
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hp
      exact List.forall_mem_cons.2 ⟨hF_lift f hf, ih hd.2⟩
    | @linear _ p q a b _ hp hq ih =>
      intro hd
      rw [PC.degree_cons, max_le_iff] at hd
      have ih' := ih hd.2
      refine List.forall_mem_cons.2 ⟨?_, ih'⟩
      have heq : X l₁ * (C a * p + C b * q) = C a * (X l₁ * p) + C b * (X l₁ * q) := by ring
      rw [heq]
      exact (ih' p hp).linear a b (ih' q hq)
    | @mulVar _ p v _ hp ih =>
      intro hd
      rw [PC.degree_cons, max_le_iff] at hd
      have ih' := ih hd.2
      refine List.forall_mem_cons.2 ⟨?_, ih'⟩
      have heq : X l₁ * (X v * p) = X v * (X l₁ * p) := by ring
      rw [heq]
      refine (ih' p hp).mulVar v ?_
      rw [← heq]
      exact (totalDegree_mul _ _).trans
        ((Nat.add_le_add (hX_le l₁) hd.1).trans (by omega))
  simpa using hmul_proof hls₁ hd₁ 1 h1

/-- Branch-2 axiom lifting: given `PCDerivable F D (X (w₀, !c₀))`, `complementAxiom w₀ ∈ F`, and
`f ∈ F` with `f.totalDegree ≤ d₀` (where `max d₀ 1 ≤ D`), we have
`PCDerivable F D (restrictSub w₀ c₀ f)`. -/
private theorem pcDerivable_branch2_axiom {W R : Type*} [CommRing R] [DecidableEq W]
    {F : List (MvPolynomial (Literal W) R)} {w₀ : W} {c₀ : Bool} {d₀ D : ℕ}
    (hD : max d₀ 1 ≤ D) (hcomp : PCR.complementAxiom w₀ ∈ F)
    (hl1 : PCDerivable F D (X (w₀, !c₀)))
    {f : MvPolynomial (Literal W) R} (hf : f ∈ F) (hfd : f.totalDegree ≤ d₀) :
    PCDerivable F D (restrictSub w₀ c₀ f) := by
  classical
  let l₀ : Literal W := (w₀, c₀)
  let l₁ : Literal W := (w₀, !c₀)
  have hcomp_eq : PCR.complementAxiom (R := R) w₀ = X l₀ + X l₁ - 1 := by
    cases c₀
    · simp only [PCR.complementAxiom, l₀, l₁, Bool.not_false]; ring
    · simp only [PCR.complementAxiom, l₀, l₁, Bool.not_true]
  have hl0m1 : PCDerivable F D (X l₀ - 1) := by
    have heq : X l₀ - 1 = PCR.complementAxiom (R := R) w₀ - X l₁ := by rw [hcomp_eq]; ring
    rw [heq]
    exact (PCDerivable.of_mem hcomp
      ((PCR.totalDegree_complementAxiom_le w₀).trans (by omega))).sub hl1
  have hdeg_l0m1 : (X l₀ - 1 : MvPolynomial (Literal W) R).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le
      (by rw [X]; exact (totalDegree_monomial_le _ _).trans_eq (by simp)) (by simp))
  have hdiff_mon : ∀ (m : Literal W →₀ ℕ) (c : R), m.degree ≤ d₀ →
      PCDerivable F D (monomial m c - restrictSub w₀ c₀ (monomial m c)) := by
    intro m c hmd
    rw [restrictSub_monomial]
    by_cases hneg : l₁ ∈ m.support
    · simp only [l₁] at hneg
      simp only [hneg, ↓reduceIte, sub_zero]
      let m' := m - Finsupp.single l₁ 1
      have hm_eq : m' + Finsupp.single l₁ 1 = m := by
        ext x; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h
          have hpos : m l₁ ≠ 0 := Finsupp.mem_support_iff.1 hneg
          omega
        · simp
      have hdeg_m' : m'.degree + 1 = m.degree := by
        have := congrArg Finsupp.degree hm_eq
        rw [map_add, Finsupp.degree_single] at this; exact this
      have heq : monomial m c = monomial m' c * X l₁ := by
        rw [← hm_eq, X, monomial_mul_monomial, mul_one]
      rw [heq]
      have hx1 : (X (w₀, !c₀) : MvPolynomial (Literal W) R).totalDegree ≤ 1 := by
        rw [X]; exact (totalDegree_monomial_le _ _).trans (by simp)
      exact hl1.monomial_mul m' c (by omega)
    · simp only [l₁] at hneg
      simp only [hneg, ↓reduceIte]
      by_cases hpos : l₀ ∈ m.support
      · let k := m l₀
        have hk : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hpos)
        let m' := m.erase l₀
        have hm_eq : m' + Finsupp.single l₀ k = m := by
          ext x
          rw [Finsupp.add_apply]
          by_cases h : x = l₀
          · subst h; simp [m', k]
          · simp only [m', Finsupp.erase_ne h, Finsupp.single_apply, Ne.symm h, ↓reduceIte,
              add_zero]
        have hdeg_m' : m'.degree + k = m.degree := by
          have := congrArg Finsupp.degree hm_eq
          rw [map_add, Finsupp.degree_single] at this; exact this
        have heq : monomial m c - monomial m' c =
            ∑ j ∈ range k, monomial (m' + Finsupp.single l₀ j) c * (X l₀ - 1) := by
          have hpow : monomial m c - monomial m' c = monomial m' c * (X l₀ ^ k - 1) := by
            rw [← hm_eq]
            have hxk : (X l₀ : MvPolynomial (Literal W) R) ^ k =
              monomial (Finsupp.single l₀ k) 1 := by
              rw [X, monomial_pow, one_pow]; simp
            rw [mul_sub, mul_one, hxk, monomial_mul_monomial, mul_one]
          rw [hpow, pow_sub_one_eq_sum_mul, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hxj : (X l₀ : MvPolynomial (Literal W) R) ^ j =
            monomial (Finsupp.single l₀ j) 1 := by
            rw [X, monomial_pow, one_pow]; simp
          rw [hxj, monomial_mul_monomial, mul_one]
        rw [heq]
        refine PCDerivable.finset_sum (range k) _ fun j hj => ?_
        have hjk : j < k := mem_range.1 hj
        refine hl0m1.monomial_mul (m' + Finsupp.single l₀ j) c ?_
        rw [map_add, Finsupp.degree_single]
        omega
      · have herase : m.erase l₀ = m := Finsupp.erase_of_notMem_support hpos
        rw [herase, sub_self]
        exact PCDerivable.zero
  have hf_der : PCDerivable F D f :=
    PCDerivable.of_mem hf (hfd.trans (le_trans (le_max_left _ _) hD))
  have hdiff : PCDerivable F D (f - restrictSub w₀ c₀ f) := by
    have hexp : f - restrictSub w₀ c₀ f =
        ∑ m ∈ f.support, (monomial m (f.coeff m) - restrictSub w₀ c₀ (monomial m (f.coeff m))) := by
      conv_lhs => rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib]
    rw [hexp]
    refine PCDerivable.finset_sum f.support _ fun m hm =>
      hdiff_mon m (f.coeff m) ((le_totalDegree hm).trans hfd)
  have heq : restrictSub w₀ c₀ f = f - (f - restrictSub w₀ c₀ f) := by ring
  rw [heq]
  exact hf_der.sub hdiff

/-- Core IPS recursion on `(r, #U)`. -/
private theorem pcr_ips_induction {W R : Type*} [CommRing R] [Nontrivial R]
    {B d d₀ : ℕ} (hd0 : 0 < d) (hdB : d ≤ 2 * B) :
    ∀ (r m : ℕ) (U : Finset W) (F ls : List (MvPolynomial (Literal W) R)),
      #U ≤ m → #U ≤ B →
      (∀ f ∈ F, ∀ mon ∈ f.support, ∀ l ∈ mon.support, l.1 ∈ U) →
      (∀ p ∈ ls, ∀ mon ∈ p.support, ∀ l ∈ mon.support, l.1 ∈ U) →
      (∀ f ∈ F, f.totalDegree ≤ d₀) →
      (∀ w ∈ U, ∀ b : Bool, boolAxiom (w, b) ∈ F) →
      (∀ w ∈ U, PCR.complementAxiom w ∈ F) →
      PC.IsProof F ls → 1 ∈ ls →
      (2 * B - d) ^ r * wideCount d ls < (2 * B) ^ r →
      PC.RefutableInDegree F (max (d + 1) d₀ + r) := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ U F ls _ _ hU_F hU_ls hdeg_F hbool _ hproof h1 hbound
    simp only [pow_zero, one_mul, Nat.add_zero] at hbound ⊢
    have hzero : wideCount d ls = 0 := by omega
    have hnowide : ∀ p ∈ ls, ∀ mon ∈ p.support, mon.support.card ≤ d := by
      intro p hp mon hmon
      by_contra hgt
      push Not at hgt
      have hpos : 0 < (wideMonomials d p).card :=
        Finset.card_pos.2 ⟨mon, mem_filter.2 ⟨hmon, hgt⟩⟩
      have hle : (wideMonomials d p).card ≤ wideCount d ls := by
        exact List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩)
      omega
    let Ulit : Finset (Literal W) := U.biUnion fun w => {(w, true), (w, false)}
    have href0 := pc_refutableInDegree_of_no_wide (U := Ulit)
      (fun f hf mon hmon l hl => mem_biUnion.2 ⟨l.1, hU_F f hf mon hmon l hl, by
        rcases l with ⟨w, _ | _⟩ <;> simp⟩)
      (fun p hp mon hmon l hl => mem_biUnion.2 ⟨l.1, hU_ls p hp mon hmon l hl, by
        rcases l with ⟨w, _ | _⟩ <;> simp⟩)
      hdeg_F
      (fun l hl => by
        obtain ⟨w, hw, hmem⟩ := mem_biUnion.1 hl
        rcases mem_insert.1 hmem with rfl | h2
        · exact hbool w hw true
        · rw [mem_singleton.1 h2]; exact hbool w hw false)
      hproof h1 hnowide
    obtain ⟨ls0, hls0, h10, hd0'⟩ := href0
    exact ⟨ls0, hls0, h10, hd0'.trans (by omega)⟩
  | succ r ihr =>
    intro m
    induction m with
    | zero =>
      intro U F ls hUm _ hU_F hU_ls hdeg_F hbool _ hproof h1 _
      have hUempty : U = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hUm)
      have hnowide : ∀ p ∈ ls, ∀ mon ∈ p.support, mon.support.card ≤ d := by
        intro p hp mon hmon
        have hms : mon.support = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl
          have := hU_ls p hp mon hmon l hl
          rw [hUempty] at this
          simp at this
        rw [hms, Finset.card_empty]
        omega
      have href0 := pc_refutableInDegree_of_no_wide
        (U := (∅ : Finset (Literal W)))
        (fun f hf mon hmon l hl => by
          have := hU_F f hf mon hmon l hl; rw [hUempty] at this; simp at this)
        (fun p hp mon hmon l hl => by
          have := hU_ls p hp mon hmon l hl; rw [hUempty] at this; simp at this)
        hdeg_F (fun _ h => by simp at h) hproof h1 hnowide
      obtain ⟨ls0, hls0, h10, hd0'⟩ := href0
      exact ⟨ls0, hls0, h10, hd0'.trans (by omega)⟩
    | succ m ihm =>
      intro U F ls hUm hUB hU_F hU_ls hdeg_F hbool hcomp hproof h1 hbound
      by_cases hk0 : wideCount d ls = 0
      · have hnowide : ∀ p ∈ ls, ∀ mon ∈ p.support, mon.support.card ≤ d := by
          intro p hp mon hmon
          by_contra hgt
          push Not at hgt
          have hpos : 0 < (wideMonomials d p).card :=
            Finset.card_pos.2 ⟨mon, mem_filter.2 ⟨hmon, hgt⟩⟩
          have hle : (wideMonomials d p).card ≤ wideCount d ls :=
            List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩)
          omega
        let Ulit : Finset (Literal W) := U.biUnion fun w => {(w, true), (w, false)}
        have href0 := pc_refutableInDegree_of_no_wide (U := Ulit)
          (fun f hf mon hmon l hl => mem_biUnion.2 ⟨l.1, hU_F f hf mon hmon l hl, by
            rcases l with ⟨w, _ | _⟩ <;> simp⟩)
          (fun p hp mon hmon l hl => mem_biUnion.2 ⟨l.1, hU_ls p hp mon hmon l hl, by
            rcases l with ⟨w, _ | _⟩ <;> simp⟩)
          hdeg_F
          (fun l hl => by
            obtain ⟨w, hw, hmem⟩ := mem_biUnion.1 hl
            rcases mem_insert.1 hmem with rfl | h2
            · exact hbool w hw true
            · rw [mem_singleton.1 h2]; exact hbool w hw false)
          hproof h1 hnowide
        obtain ⟨ls0, hls0, h10, hd0'⟩ := href0
        exact ⟨ls0, hls0, h10, hd0'.trans (by omega)⟩
      · have hkpos : 0 < wideCount d ls := Nat.pos_of_ne_zero hk0
        obtain ⟨⟨w₀, c₀⟩, hw₀, hheavy⟩ := exists_heavy_literal hU_ls hkpos
        dsimp only at hw₀
        have hheavyB : d * wideCount d ls ≤ 2 * B * wideHits d ls (w₀, c₀) :=
          hheavy.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hUB))
        let U' := U.erase w₀
        have hU'_card : #U' ≤ m := by
          have := Finset.card_erase_add_one hw₀
          change #(U.erase w₀) ≤ m
          omega
        have hU'_B : #U' ≤ B := (Finset.card_erase_le).trans hUB
        -- Branch 1: set `w₀ ↦ !c₀` (kills literal `(w₀, c₀)`).
        let F₁ := F.map (restrictSub w₀ (!c₀))
        let ls₁ := ls.map (restrictSub w₀ (!c₀))
        have hwide1_step : 2 * B * wideCount d ls₁ ≤ (2 * B - d) * wideCount d ls := by
          have h1' := wideCount_restrictSub_le w₀ (!c₀) d ls
          simp only [Bool.not_not] at h1'
          have h2' : 2 * B * wideCount d ls₁ + 2 * B * wideHits d ls (w₀, c₀) ≤
              2 * B * wideCount d ls := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (2 * B) h1'
          have h3' : (2 * B - d) * wideCount d ls + d * wideCount d ls =
              2 * B * wideCount d ls := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hdB]
          omega
        have hbound1 : (2 * B - d) ^ r * wideCount d ls₁ < (2 * B) ^ r := by
          have h2Bpos : 0 < 2 * B := by omega
          refine Nat.lt_of_mul_lt_mul_left (a := 2 * B) ?_
          calc 2 * B * ((2 * B - d) ^ r * wideCount d ls₁)
              = (2 * B - d) ^ r * (2 * B * wideCount d ls₁) := by ring
            _ ≤ (2 * B - d) ^ r * ((2 * B - d) * wideCount d ls) :=
                Nat.mul_le_mul_left _ hwide1_step
            _ = (2 * B - d) ^ (r + 1) * wideCount d ls := by rw [pow_succ]; ring
            _ < (2 * B) ^ (r + 1) := hbound
            _ = 2 * B * (2 * B) ^ r := by rw [pow_succ]; ring
        have href1 : PC.RefutableInDegree F₁ (max (d + 1) d₀ + r) :=
          ihr m U' F₁ ls₁ hU'_card hU'_B
            (fun f' hf' => by
              obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
              exact restrictSub_vars w₀ (!c₀) (hU_F f hf))
            (fun p' hp' => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
              exact restrictSub_vars w₀ (!c₀) (hU_ls p hp))
            (fun f' hf' => by
              obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
              exact (totalDegree_restrictSub_le w₀ (!c₀) f).trans (hdeg_F f hf))
            (fun w hw b => by
              have hne : w ≠ w₀ := (mem_erase.1 hw).1
              have hwU : w ∈ U := (mem_erase.1 hw).2
              rw [← restrictSub_boolAxiom_of_ne hne (!c₀) b]
              exact List.mem_map.2 ⟨_, hbool w hwU b, rfl⟩)
            (fun w hw => by
              have hne : w ≠ w₀ := (mem_erase.1 hw).1
              have hwU : w ∈ U := (mem_erase.1 hw).2
              rw [← restrictSub_complementAxiom_of_ne hne (!c₀)]
              exact List.mem_map.2 ⟨_, hcomp w hwU, rfl⟩)
            (restrictSub_isProof w₀ (!c₀) hproof)
            (List.mem_map.2 ⟨1, h1, map_one _⟩)
            hbound1
        have hl1_der : PCDerivable F (max (d + 1) d₀ + (r + 1)) (X (w₀, !c₀)) := by
          have h := pcDerivable_neg_lit_of_branch1 hdeg_F (hbool w₀ hw₀ (!c₀)) (hcomp w₀ hw₀) href1
          exact h.mono (by omega)
        -- Branch 2: set `w₀ ↦ c₀` (keeps `r + 1`, shrinks `#U` to `≤ m`).
        let F₂ := F.map (restrictSub w₀ c₀)
        let ls₂ := ls.map (restrictSub w₀ c₀)
        have hwide2_le : wideCount d ls₂ ≤ wideCount d ls := by
          have := wideCount_restrictSub_le w₀ c₀ d ls
          dsimp only [ls₂]
          omega
        have hbound2 : (2 * B - d) ^ (r + 1) * wideCount d ls₂ < (2 * B) ^ (r + 1) :=
          (Nat.mul_le_mul_left _ hwide2_le).trans_lt hbound
        have href2 : PC.RefutableInDegree F₂ (max (d + 1) d₀ + (r + 1)) :=
          ihm U' F₂ ls₂ hU'_card hU'_B
            (fun f' hf' => by
              obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
              exact restrictSub_vars w₀ c₀ (hU_F f hf))
            (fun p' hp' => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
              exact restrictSub_vars w₀ c₀ (hU_ls p hp))
            (fun f' hf' => by
              obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
              exact (totalDegree_restrictSub_le w₀ c₀ f).trans (hdeg_F f hf))
            (fun w hw b => by
              have hne : w ≠ w₀ := (mem_erase.1 hw).1
              have hwU : w ∈ U := (mem_erase.1 hw).2
              rw [← restrictSub_boolAxiom_of_ne hne c₀ b]
              exact List.mem_map.2 ⟨_, hbool w hwU b, rfl⟩)
            (fun w hw => by
              have hne : w ≠ w₀ := (mem_erase.1 hw).1
              have hwU : w ∈ U := (mem_erase.1 hw).2
              rw [← restrictSub_complementAxiom_of_ne hne c₀]
              exact List.mem_map.2 ⟨_, hcomp w hwU, rfl⟩)
            (restrictSub_isProof w₀ c₀ hproof)
            (List.mem_map.2 ⟨1, h1, map_one _⟩)
            hbound2
        obtain ⟨ls2', hls2', h12', hd2'⟩ := href2
        have hF2_der : ∀ g ∈ F₂, PCDerivable F (max (d + 1) d₀ + (r + 1)) g := by
          intro g hg
          obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
          exact pcDerivable_branch2_axiom (by omega) (hcomp w₀ hw₀) hl1_der hf (hdeg_F f hf)
        exact (PCDerivable.comp_isProof hls2' hd2' hF2_der 1 h12').of_refute

/-- **Impagliazzo–Pudlák–Sgall (1999) size-degree trade-off for Polynomial Calculus Resolution**:
if a degree-`≤ d₀` polynomial system `F` over `Literal W` (containing `PCR.axioms W R` over a
nontrivial commutative ring `R`, with `Fintype.card W ≤ B`) has a `PC` refutation of size `s`,
and `(2 * B - d) ^ r * s < (2 * B) ^ r` with `0 < d` and `d ≤ 2 * B`, then `F` has a `PC`
refutation of degree at most `max (d + 1) d₀ + r`. -/
theorem pcr_size_degree_tradeoff {W : Type*} [Fintype W]
    {R : Type*} [CommRing R] [Nontrivial R] {F : List (MvPolynomial (Literal W) R)}
    {d₀ : ℕ} (hdeg : ∀ f ∈ F, f.totalDegree ≤ d₀) (hax : PCR.axioms W R ⊆ F)
    {B d r s : ℕ} (hB : Fintype.card W ≤ B) (hd0 : 0 < d) (hdB : d ≤ 2 * B)
    (hsize : (2 * B - d) ^ r * s < (2 * B) ^ r)
    (href : PC.RefutableInSize F s) :
    PC.RefutableInDegree F (max (d + 1) d₀ + r) := by
  obtain ⟨ls, hls, h1, hsz⟩ := href
  have hwide : wideCount d ls ≤ s := (wideCount_le_size d ls).trans hsz
  have hbound : (2 * B - d) ^ r * wideCount d ls < (2 * B) ^ r :=
    (Nat.mul_le_mul_left _ hwide).trans_lt hsize
  exact pcr_ips_induction hd0 hdB r (Fintype.card W) Finset.univ F ls
    (by simp) (by simpa using hB)
    (fun _ _ _ _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ => mem_univ _)
    hdeg
    (fun w _ b => hax (PCR.boolAxiom_mem_axioms (w, b)))
    (fun w _ => hax (PCR.complementAxiom_mem_axioms w))
    hls h1 hbound

/-- **Bounded-degree substitution closure for Polynomial Calculus**: if `F` admits a degree-`≤ d_in`
`PC` refutation over an integral domain `R`, `f : V → MvPolynomial W R` has degree `≤ k` on every
variable, `k * d_in ≤ D`, and every substituted axiom `aeval f p` (`p ∈ F`) is a degree-`≤ D`
linear combination of polynomials in `G`, then `G` admits a degree-`≤ D` `PC` refutation. -/
theorem pc_refutableInDegree_of_aeval {V W R : Type*} [CommRing R] [IsDomain R]
    (f : V → MvPolynomial W R) {k d_in D : ℕ}
    (hf : ∀ v, (f v).totalDegree ≤ k)
    {F : List (MvPolynomial V R)} {G : List (MvPolynomial W R)}
    (href : PC.RefutableInDegree F d_in) (hD : k * d_in ≤ D)
    (hF : ∀ p ∈ F, ∃ L : List (MvPolynomial W R × MvPolynomial W R),
      (∀ q ∈ L, q.2 ∈ G ∧ (q.1 * q.2).totalDegree ≤ D) ∧
      aeval f p = (L.map fun q => q.1 * q.2).sum) :
    PC.RefutableInDegree G D := by
  obtain ⟨ls, hls, h1, hd⟩ := href
  have hF_der : ∀ p ∈ F, PCDerivable G D (aeval f p) := by
    intro p hp
    obtain ⟨L, hL, hpeq⟩ := hF p hp
    rw [hpeq]
    refine PCDerivable.list_sum _ fun q hq => ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    obtain ⟨hbG, hdeg⟩ := hL (a, b) hab
    by_cases ha0 : a = 0
    · simp [ha0, PCDerivable.zero]
    · by_cases hb0 : b = 0
      · simp [hb0, PCDerivable.zero]
      · have hsum_deg : a.totalDegree + b.totalDegree ≤ D := by
          rwa [← totalDegree_mul_of_isDomain ha0 hb0]
        have hb_der : PCDerivable G D b := PCDerivable.of_mem hbG (by omega)
        exact hb_der.poly_mul a hsum_deg
  have h1_der := PCDerivable.aeval_isProof f hf hls hd hD hF_der 1 h1
  rw [map_one] at h1_der
  exact h1_der.of_refute

end PCRHelpers

end PaperLib.Computability.ProofComplexity
