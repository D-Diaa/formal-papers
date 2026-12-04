module

public import PaperLib.Computability.Circuit.ArithmeticPIT
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import PaperLib.Computability.Circuit.ArithmeticPITPillar
import PaperLib.Computability.Circuit.HeintzSchnorr

/-!
# Black-Box Polynomial Identity Testing for Multilinear Depth-4 Circuits

This module proves an existential black-box hitting-set theorem for multilinear depth-4
(`ΣΠΣΠ(k)`) arithmetic circuits of bounded size `s` over arbitrary fields `F : Type u` with
`2 * n ≤ |F|`, using the Heintz–Schnorr theorem to obtain a hitting set of cardinality at most
`(s + 1) * (s * (n + 3 * s + 4) + 2)` (independent of the top fan-in bound `k`). As an immediate
corollary, this also yields a non-constructive hitting set meeting the weaker Saraf–Volkovich
size benchmark `(n * s + 1) ^ (C * k ^ 3)` when `n ^ 2 < |F|`.

## Main results

- `PaperLib.ArithmeticCircuit.heintzSchnorr_multilinear_depth4_hittingSet`
- `PaperLib.ArithmeticCircuit.saraf_volkovich_multilinear_depth4_hittingSet`

## References

- J. Heintz and C.-P. Schnorr, *Testing Polynomials Which Are Easy to Compute*, Proc. 12th ACM
  STOC (1980), 262–272, doi:10.1145/800141.804674.
- S. Saraf and I. Volkovich, *Black-Box Identity Testing of Depth-4 Multilinear Circuits*,
  Proc. 43rd ACM STOC (2011), 421–430, doi:10.1145/1993636.1993693.
-/

namespace PaperLib.ArithmeticCircuit

open Finset MvPolynomial Cslib.Circuits.Arithmetic

universe u

/-! ### Multilinear Depth-4 (`ΣΠΣΠ(k)`) Hitting Sets -/

section Depth4PIT

/-- Combinatorial skeleton of a multilinear depth-4 circuit of size at most `s`. -/
private structure Depth4Skel (n s : ℕ) where
  termActive : Fin s → Bool
  termOfFactor : Fin s → Option (Fin s)
  factorOfMon : Fin s → Option (Fin s)
  monSubset : Fin s → Finset (Fin n)
  deriving DecidableEq

private def depth4SkelEquiv (n s : ℕ) :
    Depth4Skel n s ≃
      (Fin s → Bool) × (Fin s → Option (Fin s)) × (Fin s → Option (Fin s)) ×
        (Fin s → Finset (Fin n)) where
  toFun τ := (τ.termActive, τ.termOfFactor, τ.factorOfMon, τ.monSubset)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (n s : ℕ) : Fintype (Depth4Skel n s) :=
  Fintype.ofEquiv _ (depth4SkelEquiv n s).symm

private lemma card_depth4Skel (n s : ℕ) :
    Fintype.card (Depth4Skel n s) = 2 ^ s * (s + 1) ^ s * (s + 1) ^ s * (2 ^ n) ^ s := by
  rw [Fintype.card_congr (depth4SkelEquiv n s)]
  simp [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_finset, mul_assoc]

private def Depth4Skel.factorVars {n s : ℕ} (τ : Depth4Skel n s) (j : Fin s) : Finset (Fin n) :=
  (Finset.univ.filter fun r ↦ τ.factorOfMon r = some j).biUnion τ.monSubset

private def Depth4Skel.IsMultilinear {n s : ℕ} (τ : Depth4Skel n s) : Prop :=
  ∀ (t j₁ j₂ : Fin s), j₁ ≠ j₂ →
    τ.termOfFactor j₁ = some t → τ.termOfFactor j₂ = some t →
    Disjoint (τ.factorVars j₁) (τ.factorVars j₂)

private instance (n s : ℕ) : DecidablePred (Depth4Skel.IsMultilinear (n := n) (s := s)) := by
  intro τ
  unfold Depth4Skel.IsMultilinear
  infer_instance

private noncomputable def Depth4Skel.univFactor {F : Type u} [CommSemiring F] {n s : ℕ}
    (τ : Depth4Skel n s) (j : Fin s) : MvPolynomial (Fin n) (MvPolynomial (Fin s) F) :=
  ∑ r ∈ Finset.univ.filter fun r ↦ τ.factorOfMon r = some j,
    C (X r) * ∏ i ∈ τ.monSubset r, X i

private noncomputable def Depth4Skel.univTerm {F : Type u} [CommSemiring F] {n s : ℕ}
    (τ : Depth4Skel n s) (t : Fin s) : MvPolynomial (Fin n) (MvPolynomial (Fin s) F) :=
  if τ.termActive t then
    ∏ j ∈ Finset.univ.filter fun j ↦ τ.termOfFactor j = some t, τ.univFactor j
  else 0

private noncomputable def Depth4Skel.univPoly {F : Type u} [CommSemiring F] {n s : ℕ}
    (τ : Depth4Skel n s) : MvPolynomial (Fin n) (MvPolynomial (Fin s) F) :=
  ∑ t : Fin s, τ.univTerm t

private lemma degreeOf_prod_X_le_one {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Finset (Fin n)) (i : Fin n) :
    (∏ j ∈ A, (X j : MvPolynomial (Fin n) R)).degreeOf i ≤ 1 := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    by_cases hia : i = a
    · subst hia
      have h0 : (∏ j ∈ t, (X j : MvPolynomial (Fin n) R)).degreeOf i = 0 := by
        clear ih
        induction t using Finset.induction with
        | empty => simp
        | @insert b u hb ihu =>
          have hib : i ≠ b := fun h ↦ ha (h ▸ Finset.mem_insert_self b u)
          have hiu : i ∉ u := fun h ↦ ha (Finset.mem_insert_of_mem h)
          rw [Finset.prod_insert hb]
          have hle : ((X b : MvPolynomial (Fin n) R) * ∏ j ∈ u, X j).degreeOf i ≤ 0 + 0 := by
            refine (MvPolynomial.degreeOf_mul_le i (X b) _).trans
              (Nat.add_le_add ?_ (le_of_eq (ihu hiu)))
            rcases subsingleton_or_nontrivial R with _ | _
            · rw [Subsingleton.elim (X b : MvPolynomial (Fin n) R) 0]; simp
            · rw [MvPolynomial.degreeOf_X]; simp [hib]
          omega
      refine (MvPolynomial.degreeOf_mul_le i (X i) _).trans ?_
      rw [h0, add_zero]
      rcases subsingleton_or_nontrivial R with _ | _
      · rw [Subsingleton.elim (X i : MvPolynomial (Fin n) R) 0]; simp
      · rw [MvPolynomial.degreeOf_X]; simp
    · refine (MvPolynomial.degreeOf_mul_le i (X a) _).trans ?_
      have hx0 : (X a : MvPolynomial (Fin n) R).degreeOf i = 0 := by
        rcases subsingleton_or_nontrivial R with _ | _
        · rw [Subsingleton.elim (X a : MvPolynomial (Fin n) R) 0]; simp
        · rw [MvPolynomial.degreeOf_X]; simp [hia]
      rw [hx0, zero_add]
      exact ih

private lemma vars_prod_X_subset {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Finset (Fin n)) :
    (∏ j ∈ A, (X j : MvPolynomial (Fin n) R)).vars ⊆ A := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    intro v hv
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h1 | h2
    · rcases subsingleton_or_nontrivial R with _ | _
      · rw [Subsingleton.elim (X a : MvPolynomial (Fin n) R) 0] at h1; simp at h1
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1
        subst h1; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih h2)

private lemma Depth4Skel.degreeOf_univFactor_le_one {F : Type u} [CommSemiring F] {n s : ℕ}
    (τ : Depth4Skel n s) (j : Fin s) (i : Fin n) :
    (τ.univFactor (F := F) j).degreeOf i ≤ 1 := by
  classical
  unfold univFactor
  induction (Finset.univ.filter fun r ↦ τ.factorOfMon r = some j) using Finset.induction with
  | empty => simp
  | @insert r u hr ih =>
    rw [Finset.sum_insert hr]
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ih)
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    exact degreeOf_prod_X_le_one _ i

private lemma Depth4Skel.vars_univFactor_subset {F : Type u} [CommSemiring F] {n s : ℕ}
    (τ : Depth4Skel n s) (j : Fin s) :
    (τ.univFactor (F := F) j).vars ⊆ τ.factorVars j := by
  classical
  unfold univFactor factorVars
  induction (Finset.univ.filter fun r ↦ τ.factorOfMon r = some j) using Finset.induction with
  | empty => simp
  | @insert r u hr ih =>
    rw [Finset.sum_insert hr, Finset.biUnion_insert]
    intro v hv
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv) with h1 | h2
    · have hmul := MvPolynomial.vars_mul _ _ h1
      rw [MvPolynomial.vars_C, Finset.empty_union] at hmul
      exact Finset.mem_union_left _ (vars_prod_X_subset _ hmul)
    · exact Finset.mem_union_right _ (ih h2)

private lemma Depth4Skel.totalDegree_univPoly_le {F : Type u} [CommSemiring F] {n s : ℕ}
    {τ : Depth4Skel n s} (hml : τ.IsMultilinear) :
    τ.univPoly (F := F).totalDegree ≤ n := by
  classical
  refine (totalDegree_le_sum_degreeOf _).trans ?_
  calc ∑ i : Fin n, (τ.univPoly (F := F)).degreeOf i
      ≤ ∑ _i : Fin n, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        unfold univPoly
        have hsum : ∀ (T : Finset (Fin s)),
            (∑ t ∈ T, τ.univTerm (F := F) t).degreeOf i ≤ 1 := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | @insert t u ht ih =>
            rw [Finset.sum_insert ht]
            refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ih)
            unfold univTerm
            split_ifs
            · let Fset := Finset.univ.filter fun j ↦ τ.termOfFactor j = some t
              have hdisj : ∀ j₁ ∈ Fset, ∀ j₂ ∈ Fset, j₁ ≠ j₂ →
                  Disjoint (τ.factorVars j₁) (τ.factorVars j₂) := fun j₁ h1 j₂ h2 hne ↦
                hml t j₁ j₂ hne (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
              have hprod : ∀ (S : Finset (Fin s)),
                  (∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (τ.factorVars j₁) (τ.factorVars j₂)) →
                  (∏ j ∈ S, τ.univFactor (F := F) j).degreeOf i ≤ 1 ∧
                    (∏ j ∈ S, τ.univFactor (F := F) j).vars ⊆ S.biUnion τ.factorVars := by
                intro S
                induction S using Finset.induction with
                | empty => simp
                | @insert j u hj ihS =>
                  intro hd
                  rw [Finset.prod_insert hj, Finset.biUnion_insert]
                  obtain ⟨hdu, hvu⟩ := ihS fun a ha b hb hab ↦
                    hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
                  refine ⟨?_, ?_⟩
                  · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
                    by_cases hij : i ∈ τ.factorVars j
                    · have hiu : i ∉ u.biUnion τ.factorVars := by
                        intro hmem
                        obtain ⟨b, hbu, hib⟩ := Finset.mem_biUnion.mp hmem
                        have hjb : j ≠ b := fun h ↦ hj (h ▸ hbu)
                        exact Finset.disjoint_left.mp
                          (hd j (Finset.mem_insert_self j u) b (Finset.mem_insert_of_mem hbu) hjb)
                          hij hib
                      have hdeg0 : (∏ b ∈ u, τ.univFactor (F := F) b).degreeOf i = 0 := by
                        by_contra hne
                        exact hiu (hvu (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne))
                      rw [hdeg0, add_zero]
                      exact τ.degreeOf_univFactor_le_one j i
                    · have hdeg0 : (τ.univFactor (F := F) j).degreeOf i = 0 := by
                        by_contra hne
                        exact hij (τ.vars_univFactor_subset j
                          (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne))
                      rw [hdeg0, zero_add]
                      exact hdu
                  · intro v hv
                    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h1 | h2
                    · exact Finset.mem_union_left _ (τ.vars_univFactor_subset j h1)
                    · exact Finset.mem_union_right _ (hvu h2)
              exact (hprod Fset hdisj).1
            · simp
        exact hsum Finset.univ
    _ = n := by simp

private lemma Depth4Skel.coeff_totalDegree_univPoly_le {F : Type u} [CommSemiring F] {n s : ℕ}
    (τ : Depth4Skel n s) :
    ∀ α, ((τ.univPoly (F := F)).coeff α).totalDegree ≤ s := by
  classical
  refine coeff_totalDegree_sum_le Finset.univ (τ.univTerm (F := F)) s fun t _ ↦ ?_
  unfold univTerm
  split_ifs
  · have hprod := coeff_totalDegree_prod_le
      (Finset.univ.filter fun j ↦ τ.termOfFactor j = some t)
      (τ.univFactor (F := F)) (fun _ ↦ 1) fun j _ ↦ ?_
    · intro α
      refine (hprod α).trans ?_
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_filter_le _ _).trans (by simp)
    · refine coeff_totalDegree_sum_le _ _ 1 fun r _ ↦ ?_
      have hprod_deg : ∀ α, ((∏ i ∈ τ.monSubset r,
          (X i : MvPolynomial (Fin n) (MvPolynomial (Fin s) F))).coeff α).totalDegree ≤ 0 := by
        simpa using coeff_totalDegree_prod_le (τ.monSubset r)
          (fun i ↦ (X i : MvPolynomial (Fin n) (MvPolynomial (Fin s) F)))
          (fun _ ↦ 0) (fun i _ ↦ coeff_totalDegree_X_le i 0)
      intro α
      simpa using coeff_totalDegree_mul_le
        (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le r)) hprod_deg α
  · exact coeff_totalDegree_zero_le s

private lemma list_prod_degreeOf_eq_sum {F : Type u} [Field F] {n : ℕ}
    (fs : List (MvPolynomial (Fin n) F)) (hprod : fs.prod ≠ 0) (i : Fin n) :
    fs.prod.degreeOf i = (fs.map (MvPolynomial.degreeOf i)).sum := by
  induction fs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons] at hprod ⊢
    have hp : p ≠ 0 := left_ne_zero_of_mul hprod
    have hps : ps.prod ≠ 0 := right_ne_zero_of_mul hprod
    rw [MvPolynomial.degreeOf_mul_eq hp hps, ih hps]

private lemma multilinear_monomial_eq_prod_X {F : Type u} [CommSemiring F] {n : ℕ}
    {α : Fin n →₀ ℕ} (hα : ∀ i, α i ≤ 1) :
    (monomial α (1 : F) : MvPolynomial (Fin n) F) = ∏ i ∈ α.support, X i := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpos : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have h1 : α i = 1 := by have := hα i; omega
  rw [h1, pow_one]

private lemma fin_sum_filter_list {α M : Type*} [AddCommMonoid M] {s : ℕ}
    (L : List α) (hL : L.length ≤ s) (P : α → Bool) (g : α → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦
      if hi : i.1 < L.length then P L[i.1] = true else false),
      (if hi : i.1 < L.length then g L[i.1] else 0) =
      ((L.filter P).map g).sum := by
  classical
  rw [Finset.sum_filter]
  have hinner : ∀ i : Fin s,
      (if (if hi : i.1 < L.length then P L[i.1] = true else false) then
        (if hi : i.1 < L.length then g L[i.1] else 0) else 0) =
      if hi : i.1 < L.length then (if P L[i.1] then g L[i.1] else 0) else 0 := by
    intro i
    by_cases hi : i.1 < L.length <;> simp [hi]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    if hi : i < L.length then (if P L[i] then g L[i] else 0) else 0) s]
  have hcut : ∑ i ∈ Finset.range s,
      (if hi : i < L.length then (if P L[i] then g L[i] else 0) else 0) =
      ∑ i ∈ Finset.range L.length,
        (if hi : i < L.length then (if P L[i] then g L[i] else 0) else 0) := by
    refine (Finset.sum_subset (Finset.range_mono hL) fun i _ hi ↦ ?_).symm
    have hnot : ¬ i < L.length := by simpa [Finset.mem_range] using hi
    simp [hnot]
  rw [hcut]
  clear hL hinner hcut
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    rw [show Finset.range (L ++ [a]).length = Finset.range (L.length + 1) by simp,
      Finset.sum_range_succ, List.filter_append, List.filter_cons, List.filter_nil,
      List.map_append, List.sum_append]
    congr 1
    · rw [← ih]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < L.length := Finset.mem_range.mp hi
      have hi'' : i < (L ++ [a]).length := by simp; omega
      simp only [hi', hi'', ↓reduceDIte]
      rw [List.getElem_append_left hi']
    · have hlt : L.length < (L ++ [a]).length := by simp
      simp only [hlt, ↓reduceDIte, List.getElem_append_right (le_refl L.length), Nat.sub_self,
        List.getElem_singleton]
      cases P a <;> simp

private lemma fin_prod_filter_list {α M : Type*} [CommMonoid M] {s : ℕ}
    (L : List α) (hL : L.length ≤ s) (P : α → Bool) (g : α → M) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦
      if hi : i.1 < L.length then P L[i.1] = true else false),
      (if hi : i.1 < L.length then g L[i.1] else 1) =
      ((L.filter P).map g).prod := by
  classical
  rw [Finset.prod_filter]
  have hinner : ∀ i : Fin s,
      (if (if hi : i.1 < L.length then P L[i.1] = true else false) then
        (if hi : i.1 < L.length then g L[i.1] else 1) else 1) =
      if hi : i.1 < L.length then (if P L[i.1] then g L[i.1] else 1) else 1 := by
    intro i
    by_cases hi : i.1 < L.length <;> simp [hi]
  simp_rw [hinner]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦
    if hi : i < L.length then (if P L[i] then g L[i] else 1) else 1) s]
  have hcut : ∏ i ∈ Finset.range s,
      (if hi : i < L.length then (if P L[i] then g L[i] else 1) else 1) =
      ∏ i ∈ Finset.range L.length,
        (if hi : i < L.length then (if P L[i] then g L[i] else 1) else 1) := by
    refine (Finset.prod_subset (Finset.range_mono hL) fun i _ hi ↦ ?_).symm
    have hnot : ¬ i < L.length := by simpa [Finset.mem_range] using hi
    simp [hnot]
  rw [hcut]
  clear hL hinner hcut
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    rw [show Finset.range (L ++ [a]).length = Finset.range (L.length + 1) by simp,
      Finset.prod_range_succ, List.filter_append, List.filter_cons, List.filter_nil,
      List.map_append, List.prod_append]
    congr 1
    · rw [← ih]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi' : i < L.length := Finset.mem_range.mp hi
      have hi'' : i < (L ++ [a]).length := by simp; omega
      simp only [hi', hi'', ↓reduceDIte]
      rw [List.getElem_append_left hi']
    · have hlt : L.length < (L ++ [a]).length := by simp
      simp only [hlt, ↓reduceDIte, List.getElem_append_right (le_refl L.length), Nat.sub_self,
        List.getElem_singleton]
      cases P a <;> simp

private lemma flatMap_zipIdx_filter_eq {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (off : ℕ) :
    ((L.zipIdx off).flatMap fun x ↦ (f x.1).map fun b ↦ (x.2, b)).filter (fun y ↦ y.1 == k) =
      if h : off ≤ k ∧ k - off < L.length then
        (f L[k - off]).map fun b ↦ (k, b)
      else [] := by
  induction L generalizing off with
  | nil => simp
  | cons a t ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, List.filter_append, ih]
    by_cases hka : off = k
    · subst hka
      have hleft : ((f a).map fun b ↦ (off, b)).filter (fun y ↦ y.1 == off) =
          (f a).map fun b ↦ (off, b) := by
        rw [List.filter_eq_self]
        intro y hy
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        simp
      rw [hleft]
      simp
    · have hleft : ((f a).map fun b ↦ (off, b)).filter (fun y ↦ y.1 == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        simpa using hka
      rw [hleft, List.nil_append]
      by_cases hcond : off + 1 ≤ k ∧ k - (off + 1) < t.length
      · have hcond' : off ≤ k ∧ k - off < (a :: t).length := by simp; omega
        simp only [hcond, hcond', and_self, ↓reduceDIte]
        have hsub : k - off = (k - (off + 1)) + 1 := by omega
        simp [hsub]
      · have hcond' : ¬ (off ≤ k ∧ k - off < (a :: t).length) := by simp; omega
        simp only [hcond, hcond', ↓reduceDIte]

/-- **Heintz–Schnorr Hitting Set for Multilinear Depth-4 Circuits**: for every field `F`, all
`n, s ≥ 1` and `k : ℕ` with `2 * n ≤ ENat.card F`, there exists a hitting set `H` for
`multilinearDepth4Class F n k s` of cardinality at most `(s + 1) * (s * (n + 3 * s + 4) + 2)`. -/
public theorem heintzSchnorr_multilinear_depth4_hittingSet
    (F : Type u) [Field F] (n k s : ℕ)
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hF : ((2 * n : ℕ) : ℕ∞) ≤ ENat.card F) :
    ∃ H : Finset (Fin n → F),
      IsHittingSet H (multilinearDepth4Class F n k s) ∧
        H.card ≤ (s + 1) * (s * (n + 3 * s + 4) + 2) := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨H, hH, hcard⟩ := multilinearDepth4_hittingSet_n_one F k s
    refine ⟨H, hH, hcard.trans ?_⟩
    calc 2 ≤ s + 1 := by omega
      _ = (s + 1) * 1 := (mul_one _).symm
      _ ≤ (s + 1) * (s * (1 + 3 * s + 4) + 2) := Nat.mul_le_mul_left _ (by omega)
  · have h2n_lt : ((2 * n - 1 : ℕ) : ℕ∞) < ENat.card F :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hF
    obtain ⟨S, hScard⟩ := exists_finset_card_eq_of_lt_enatCard h2n_lt
    have hS2n : S.card = 2 * n := by omega
    let SkelType := {τ : Depth4Skel n s // τ.IsMultilinear}
    let N : ℕ := Fintype.card SkelType
    let eSkel : Fin N ≃ SkelType := (Fintype.equivFin SkelType).symm
    let U : Fin N → MvPolynomial (Fin n) (MvPolynomial (Fin s) F) :=
      fun idx ↦ (eSkel idx).1.univPoly
    obtain ⟨H, hHcard, _, hHhit⟩ := exists_hittingSet_universalFamily (F := F) (m := s) (n := n)
      (N := N) (D := n) (Δ := s) hs U
      (fun idx ↦ (eSkel idx).1.totalDegree_univPoly_le (eSkel idx).2)
      (fun idx ↦ (eSkel idx).1.coeff_totalDegree_univPoly_le)
      S (by omega) (by omega)
    refine ⟨H, ?_, ?_⟩
    · intro p hp hp0
      obtain ⟨C, _, hCsize, rfl⟩ := mem_multilinearDepth4Class_iff.mp hp
      let ts : List (Depth4Term F n) := C.terms.filter fun t ↦ decide (t.evalPoly ≠ 0)
      have hts_eval : (ts.map Depth4Term.evalPoly).sum = C.evalPoly := by
        rw [MultilinearDepth4Circuit.evalPoly_eq_sum]
        have haux : ∀ L : List (Depth4Term F n),
            ((L.filter fun t ↦ decide (t.evalPoly ≠ 0)).map Depth4Term.evalPoly).sum =
              (L.map Depth4Term.evalPoly).sum := by
          intro L
          induction L with
          | nil => simp
          | cons t tl ih =>
            by_cases ht : t.evalPoly = 0
            · have hdec : decide (t.evalPoly ≠ 0) = false := decide_eq_false (not_not.mpr ht)
              rw [List.filter_cons, hdec]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ht, zero_add]
              exact ih
            · have hdec : decide (t.evalPoly ≠ 0) = true := decide_eq_true ht
              rw [List.filter_cons, hdec]
              simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]
        exact haux C.terms
      have hts_size : 1 + (ts.map Depth4Term.size).sum ≤ s := by
        have hsub : (ts.map Depth4Term.size).sum ≤ (C.terms.map Depth4Term.size).sum := by
          have haux : ∀ L : List (Depth4Term F n),
              ((L.filter fun t ↦ decide (t.evalPoly ≠ 0)).map Depth4Term.size).sum ≤
                (L.map Depth4Term.size).sum := by
            intro L
            induction L with
            | nil => simp
            | cons t tl ih =>
              by_cases ht : t.evalPoly = 0
              · have hdec : decide (t.evalPoly ≠ 0) = false := decide_eq_false (not_not.mpr ht)
                rw [List.filter_cons, hdec]
                simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
                omega
              · have hdec : decide (t.evalPoly ≠ 0) = true := decide_eq_true ht
                rw [List.filter_cons, hdec]
                simp only [↓reduceIte, List.map_cons, List.sum_cons]
                omega
          exact haux C.terms
        have hC := C.size_eq_one_add_sum
        omega
      have hts_len : ts.length < s := by
        have hlen_le : ts.length ≤ (ts.map Depth4Term.size).sum := by
          induction ts with
          | nil => simp
          | cons t tl ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons,
              Depth4Term.size_eq_one_add_sum]
            omega
        omega
      let flatFactors : List (ℕ × MvPolynomial (Fin n) F) :=
        (ts.zipIdx 0).flatMap fun x ↦ x.1.factors.map fun q ↦ (x.2, q)
      have hff_len : flatFactors.length < s := by
        have haux : ∀ (L : List (Depth4Term F n)) (off : ℕ),
            ((L.zipIdx off).flatMap fun x ↦ x.1.factors.map fun q ↦ (x.2, q)).length ≤
              (L.map Depth4Term.size).sum := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons t tl ih =>
            intro off
            simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map,
              List.map_cons, List.sum_cons, Depth4Term.size_eq_one_add_sum]
            have h1 : t.factors.length ≤ (t.factors.map fun q ↦ q.support.card + 1).sum := by
              induction t.factors with
              | nil => simp
              | cons q qs ihq => simp; omega
            have h2 := ih (off + 1)
            omega
        have hff : flatFactors.length ≤ (ts.map Depth4Term.size).sum := haux ts 0
        omega
      let flatMons : List (ℕ × Finset (Fin n) × F) :=
        (flatFactors.zipIdx 0).flatMap fun x ↦
          x.1.2.support.toList.map fun α ↦ (x.2, α.support, x.1.2.coeff α)
      have hfm_len : flatMons.length < s := by
        have h1 : flatMons.length = (flatFactors.map fun x ↦ x.2.support.card).sum := by
          have haux : ∀ (L : List (ℕ × MvPolynomial (Fin n) F)) (off : ℕ),
              ((L.zipIdx off).flatMap fun x ↦
                x.1.2.support.toList.map fun α ↦ (x.2, α.support, x.1.2.coeff α)).length =
                (L.map fun x ↦ x.2.support.card).sum := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons a tl ih =>
              intro off
              simp [List.zipIdx_cons, ih (off + 1)]
          exact haux flatFactors 0
        have h2 : (flatFactors.map fun x ↦ x.2.support.card).sum ≤
            (ts.map Depth4Term.size).sum := by
          have haux : ∀ (L : List (Depth4Term F n)) (off : ℕ),
              (((L.zipIdx off).flatMap fun x ↦ x.1.factors.map fun q ↦ (x.2, q)).map
                fun y ↦ y.2.support.card).sum ≤ (L.map Depth4Term.size).sum := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons t tl ih =>
              intro off
              simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append,
                List.map_map, Function.comp_def, List.map_cons, List.sum_cons,
                Depth4Term.size_eq_one_add_sum]
              have hfac : (t.factors.map (fun q ↦ q.support.card)).sum ≤
                  (t.factors.map fun q ↦ q.support.card + 1).sum := by
                induction t.factors with
                | nil => simp
                | cons q qs ihq => simp; omega
              have hrest := ih (off + 1)
              omega
          exact haux ts 0
        omega
      have hff_fst_lt : ∀ x ∈ flatFactors, x.1 < s := by
        intro x hx
        obtain ⟨⟨t, idx⟩, hmem, hy⟩ := List.mem_flatMap.mp hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
        have hlt : idx < ts.length := by
          have := List.mem_zipIdx hmem; omega
        omega
      have hfm_fst_lt : ∀ y ∈ flatMons, y.1 < s := by
        intro y hy
        obtain ⟨⟨f, idx⟩, hmem, hz⟩ := List.mem_flatMap.mp hy
        obtain ⟨α, _, rfl⟩ := List.mem_map.mp hz
        have hlt : idx < flatFactors.length := by
          have := List.mem_zipIdx hmem; omega
        omega
      let τ : Depth4Skel n s := {
        termActive := fun t ↦ decide (t.1 < ts.length)
        termOfFactor := fun j ↦
          if hj : j.1 < flatFactors.length then
            some ⟨flatFactors[j.1].1, hff_fst_lt _ (List.getElem_mem hj)⟩
          else none
        factorOfMon := fun r ↦
          if hr : r.1 < flatMons.length then
            some ⟨flatMons[r.1].1, hfm_fst_lt _ (List.getElem_mem hr)⟩
          else none
        monSubset := fun r ↦
          if hr : r.1 < flatMons.length then flatMons[r.1].2.1 else ∅
      }
      let c : Fin s → F := fun r ↦
        if hr : r.1 < flatMons.length then flatMons[r.1].2.2 else 0
      -- Every factor in `flatFactors` belongs to a nonzero multilinear term, hence is multilinear.
      have hff_term : ∀ j (hj : j < flatFactors.length),
          ∃ ht : flatFactors[j].1 < ts.length, flatFactors[j].2 ∈ ts[flatFactors[j].1].factors := by
        intro j hj
        have hmem : flatFactors[j] ∈ flatFactors := List.getElem_mem hj
        obtain ⟨⟨t, idx⟩, hzip, hmap⟩ := List.mem_flatMap.mp hmem
        obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmap
        have hzip' := List.mem_zipIdx hzip
        have hidx : idx < ts.length := by omega
        have ht_eq : ts[idx] = t := by
          have hpair : (t, idx) = (ts[idx], idx) := by
            have hget := List.mem_iff_getElem.mp hzip
            rcases hget with ⟨k, hk, hkeq⟩
            have hk_eq : k = idx := by
              have := congrArg Prod.snd hkeq
              rw [List.getElem_zipIdx] at this
              omega
            subst hk_eq
            rw [List.getElem_zipIdx] at hkeq
            simpa using hkeq.symm
          exact (Prod.mk.inj hpair).1.symm
        have hfst : flatFactors[j].1 = idx := by rw [← heq]
        have hsnd : flatFactors[j].2 = q := by rw [← heq]
        refine ⟨by omega, ?_⟩
        rw [hsnd]
        simpa [hfst, ht_eq] using hq
      -- Check `τ.IsMultilinear` and `evalParams c τ.univPoly = C.evalPoly`.
      have hτ_ml : τ.IsMultilinear := by
        intro t j₁ j₂ hne hj₁ hj₂
        have hj₁_lt : j₁.1 < flatFactors.length := by
          by_contra h; simp [τ, h] at hj₁
        have hj₂_lt : j₂.1 < flatFactors.length := by
          by_contra h; simp [τ, h] at hj₂
        have hf₁_eq : flatFactors[j₁.1].1 = t.1 := by
          simp only [τ, hj₁_lt, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at hj₁
          exact hj₁
        have hf₂_eq : flatFactors[j₂.1].1 = t.1 := by
          simp only [τ, hj₂_lt, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at hj₂
          exact hj₂
        have ht_lt : t.1 < ts.length := by
          obtain ⟨h, _⟩ := hff_term j₁.1 hj₁_lt; omega
        have ht_mem : ts[t.1] ∈ C.terms ∧ ts[t.1].evalPoly ≠ 0 := by
          have := List.mem_filter.mp (List.getElem_mem ht_lt)
          exact ⟨this.1, of_decide_eq_true this.2⟩
        have ht_ml : ts[t.1].IsMultilinear := C.multilinear ts[t.1] ht_mem.1
        -- `τ.factorVars j ⊆ flatFactors[j.1].2.vars` for any `j < flatFactors.length`.
        have hfv_sub : ∀ (j : Fin s) (hj : j.1 < flatFactors.length),
            τ.factorVars j ⊆ flatFactors[j.1].2.vars := by
          intro j hj v hv
          obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.mp hv
          have hrf : τ.factorOfMon r = some j := (Finset.mem_filter.mp hr).2
          have hr_lt : r.1 < flatMons.length := by
            by_contra h; simp [τ, h] at hrf
          have hr_eq : flatMons[r.1].1 = j.1 := by
            simp only [τ, hr_lt, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at hrf
            exact hrf
          have hmem_m : flatMons[r.1] ∈ flatMons := List.getElem_mem hr_lt
          obtain ⟨⟨f, idx⟩, hzip, hmap⟩ := List.mem_flatMap.mp hmem_m
          obtain ⟨α, hα, heq⟩ := List.mem_map.mp hmap
          have hidx_eq : idx = j.1 := by
            have := congrArg Prod.fst heq; omega
          have hf_eq : f = flatFactors[j.1] := by
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hzip
            have hk_eq : k = idx := by
              have := congrArg Prod.snd hkeq; rw [List.getElem_zipIdx] at this; omega
            subst hk_eq
            rw [List.getElem_zipIdx] at hkeq
            have : f = flatFactors[k] := (Prod.mk.inj hkeq).1.symm
            simpa [hidx_eq] using this
          have hsub_eq : flatMons[r.1].2.1 = α.support := by rw [← heq]
          have hv_supp : v ∈ α.support := by
            simp only [τ, hr_lt, ↓reduceDIte] at hvr
            rwa [hsub_eq] at hvr
          have hα_supp : α ∈ flatFactors[j.1].2.support := by
            rw [← hf_eq]; exact Finset.mem_toList.mp hα
          exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr (by
            have hle := MvPolynomial.le_degreeVec hα_supp v
            rw [MvPolynomial.degreeVec_apply] at hle
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv_supp)
            omega)
        -- Distinct entries `j₁ ≠ j₂` of `flatFactors` assigned to `t` map to distinct entries of
        -- `ts[t.1].factors`, so their degrees sum to `≤ ts[t.1].evalPoly.degreeOf i ≤ 1`.
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have hv₁' : v ∈ flatFactors[j₁.1].2.vars := hfv_sub j₁ hj₁_lt hv₁
        have hv₂' : v ∈ flatFactors[j₂.1].2.vars := hfv_sub j₂ hj₂_lt hv₂
        have hd₁ : 1 ≤ flatFactors[j₁.1].2.degreeOf v :=
          Nat.pos_of_ne_zero (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hv₁')
        have hd₂ : 1 ≤ flatFactors[j₂.1].2.degreeOf v :=
          Nat.pos_of_ne_zero (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hv₂')
        have hsum_deg : (flatFactors.filter fun x ↦ x.1 == t.1).map
            (fun x ↦ x.2.degreeOf v) = ts[t.1].factors.map (MvPolynomial.degreeOf v) := by
          have hfilt := flatMap_zipIdx_filter_eq ts Depth4Term.factors t.1 0
          have hcond : 0 ≤ t.1 ∧ t.1 - 0 < ts.length := ⟨Nat.zero_le _, by simpa using ht_lt⟩
          simp only [hcond, and_self, ↓reduceDIte] at hfilt
          change ((flatFactors.filter fun x ↦ x.1 == t.1).map fun x ↦ x.2.degreeOf v) = _
          rw [hfilt, List.map_map]
          simp
        have htot : ((flatFactors.filter fun x ↦ x.1 == t.1).map
            (fun x ↦ x.2.degreeOf v)).sum ≤ 1 := by
          rw [hsum_deg, ← list_prod_degreeOf_eq_sum ts[t.1].factors ht_mem.2 v]
          exact Depth4Term.isMultilinear_iff.mp ht_ml v
        have hpair_le : flatFactors[j₁.1].2.degreeOf v + flatFactors[j₂.1].2.degreeOf v ≤
            ((flatFactors.filter fun x ↦ x.1 == t.1).map (fun x ↦ x.2.degreeOf v)).sum := by
          rw [← fin_sum_filter_list flatFactors (le_of_lt hff_len)
            (fun x ↦ x.1 == t.1) (fun x ↦ x.2.degreeOf v)]
          have h1m : j₁ ∈ Finset.univ.filter (fun i : Fin s ↦
              if hi : i.1 < flatFactors.length then (flatFactors[i.1].1 == t.1) = true
              else false) := by
            simp [hj₁_lt, hf₁_eq]
          have h2m : j₂ ∈ Finset.univ.filter (fun i : Fin s ↦
              if hi : i.1 < flatFactors.length then (flatFactors[i.1].1 == t.1) = true
              else false) := by
            simp [hj₂_lt, hf₂_eq]
          have hpair_sub : ({j₁, j₂} : Finset (Fin s)) ⊆ Finset.univ.filter (fun i : Fin s ↦
              if hi : i.1 < flatFactors.length then (flatFactors[i.1].1 == t.1) = true
              else false) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact h1m
            · rw [Finset.mem_singleton.mp hx2]; exact h2m
          have hle := Finset.sum_le_sum_of_subset hpair_sub (f := fun i : Fin s ↦
            if hi : i.1 < flatFactors.length then flatFactors[i.1].2.degreeOf v else 0)
          rw [Finset.sum_pair hne] at hle
          simpa [hj₁_lt, hj₂_lt] using hle
        omega
      have heval_eq : evalParams c τ.univPoly = C.evalPoly := by
        rw [← hts_eval]
        have hfac_eval : ∀ (j : Fin s) (hj : j.1 < flatFactors.length),
            evalParams c (τ.univFactor j) = flatFactors[j.1].2 := by
          intro j hj
          simp only [Depth4Skel.univFactor, evalParams_sum, evalParams_mul, evalParams_C,
            evalParams_prod, evalParams_X, eval_X]
          have hfilt_eq : (Finset.univ.filter fun r : Fin s ↦ τ.factorOfMon r = some j) =
              Finset.univ.filter (fun r : Fin s ↦
                if hr : r.1 < flatMons.length then (flatMons[r.1].1 == j.1) = true else false) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ]
            by_cases hr : r.1 < flatMons.length
            · simp [hr, Fin.ext_iff]
            · simp [hr]
          rw [hfilt_eq]
          have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin s ↦
                if hr : r.1 < flatMons.length then (flatMons[r.1].1 == j.1) = true else false),
              MvPolynomial.C (c r) * (∏ i ∈ τ.monSubset r, X i) =
                if hr : r.1 < flatMons.length then
                  MvPolynomial.C flatMons[r.1].2.2 * ∏ i ∈ flatMons[r.1].2.1, X i
                else 0 := by
            intro r _
            by_cases hr : r.1 < flatMons.length <;> simp [c, τ, hr]
          rw [Finset.sum_congr rfl hcongr,
            fin_sum_filter_list flatMons (le_of_lt hfm_len) (fun y ↦ y.1 == j.1)
              (fun y ↦ MvPolynomial.C y.2.2 * ∏ i ∈ y.2.1, X i)]
          have hfm_filt := flatMap_zipIdx_filter_eq flatFactors
            (fun x ↦ x.2.support.toList.map fun α ↦ (α.support, x.2.coeff α)) j.1 0
          have hcond : 0 ≤ j.1 ∧ j.1 - 0 < flatFactors.length := ⟨Nat.zero_le _, by simpa using hj⟩
          simp only [hcond, and_self, ↓reduceDIte] at hfm_filt
          have hfm_eq : flatMons.filter (fun y ↦ y.1 == j.1) =
              (flatFactors[j.1].2.support.toList.map fun α ↦
                (j.1, α.support, flatFactors[j.1].2.coeff α)) := by
            have h1 : flatMons = (flatFactors.zipIdx 0).flatMap
                (fun x ↦ (x.1.2.support.toList.map fun α ↦ (α.support, x.1.2.coeff α)).map
                  fun b ↦ (x.2, b)) := by
              simp [flatMons, List.map_map, Function.comp_def]
            rw [h1, hfm_filt, List.map_map]
            simp
          rw [hfm_eq, List.map_map]
          obtain ⟨ht_lt, hmem_fac⟩ := hff_term j.1 hj
          have ht_mem := List.mem_filter.mp (List.getElem_mem ht_lt)
          have ht_ml : ts[flatFactors[j.1].1].IsMultilinear := C.multilinear _ ht_mem.1
          have hfac_ml : ∀ i : Fin n, flatFactors[j.1].2.degreeOf i ≤ 1 := by
            intro i
            have hsum := list_prod_degreeOf_eq_sum ts[flatFactors[j.1].1].factors
              (of_decide_eq_true ht_mem.2) i
            have hle : flatFactors[j.1].2.degreeOf i ≤
                (ts[flatFactors[j.1].1].factors.map (MvPolynomial.degreeOf i)).sum :=
              List.le_sum_of_mem (List.mem_map_of_mem hmem_fac)
            have hml_i := Depth4Term.isMultilinear_iff.mp ht_ml i
            rw [Depth4Term.evalPoly_eq_prod] at hml_i
            omega
          conv_rhs => rw [flatFactors[j.1].2.as_sum]
          have htoList_sum :
              (flatFactors[j.1].2.support.toList.map
                (fun α ↦ monomial α (flatFactors[j.1].2.coeff α))).sum =
              ∑ α ∈ flatFactors[j.1].2.support, monomial α (flatFactors[j.1].2.coeff α) := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
            rfl
          rw [← htoList_sum]
          congr 1
          refine List.map_congr_left fun α hα ↦ ?_
          have hα_supp : α ∈ flatFactors[j.1].2.support := Finset.mem_toList.mp hα
          have hα_ml : ∀ i, α i ≤ 1 := fun i ↦ by
            have hle := MvPolynomial.le_degreeVec hα_supp i
            rw [MvPolynomial.degreeVec_apply] at hle
            exact hle.trans (hfac_ml i)
          simp only [Function.comp_apply]
          rw [← multilinear_monomial_eq_prod_X hα_ml, ← smul_eq_C_mul, smul_monomial,
            smul_eq_mul, mul_one]
        have hterm_eval : ∀ t : Fin s, evalParams c (τ.univTerm t) =
            if ht : t.1 < ts.length then ts[t.1].evalPoly else 0 := by
          intro t
          simp only [Depth4Skel.univTerm]
          by_cases ht : t.1 < ts.length
          · simp only [τ, ht, decide_true, ↓reduceIte, ↓reduceDIte, evalParams_prod]
            have hfilt_eq : (Finset.univ.filter fun j : Fin s ↦ τ.termOfFactor j = some t) =
                Finset.univ.filter (fun j : Fin s ↦
                  if hj : j.1 < flatFactors.length then (flatFactors[j.1].1 == t.1) = true
                  else false) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ]
              by_cases hj : j.1 < flatFactors.length
              · simp [hj, Fin.ext_iff]
              · simp [hj]
            rw [hfilt_eq]
            have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin s ↦
                  if hj : j.1 < flatFactors.length then (flatFactors[j.1].1 == t.1) = true
                  else false),
                evalParams c (τ.univFactor j) =
                  if hj : j.1 < flatFactors.length then flatFactors[j.1].2 else 1 := by
              intro j hj
              have hj' := (Finset.mem_filter.mp hj).2
              by_cases hjlt : j.1 < flatFactors.length
              · simp only [hjlt, ↓reduceDIte]; exact hfac_eval j hjlt
              · simp [hjlt] at hj'
            rw [Finset.prod_congr rfl hcongr,
              fin_prod_filter_list flatFactors (le_of_lt hff_len) (fun x ↦ x.1 == t.1) Prod.snd]
            have hff_filt := flatMap_zipIdx_filter_eq ts Depth4Term.factors t.1 0
            have hcond : 0 ≤ t.1 ∧ t.1 - 0 < ts.length := ⟨Nat.zero_le _, by simpa using ht⟩
            simp only [hcond, and_self, ↓reduceDIte] at hff_filt
            change ((flatFactors.filter fun x ↦ x.1 == t.1).map Prod.snd).prod = _
            rw [hff_filt, List.map_map]
            simp [Depth4Term.evalPoly_eq_prod]
          · simp [τ, ht]
        simp only [Depth4Skel.univPoly, evalParams_sum, hterm_eval]
        rw [Fin.sum_univ_eq_sum_range (fun t ↦
          if ht : t < ts.length then ts[t].evalPoly else 0) s]
        have hsplit : ∑ t ∈ Finset.range s,
            (if ht : t < ts.length then ts[t].evalPoly else 0) =
            ∑ t ∈ Finset.range ts.length,
              (if ht : t < ts.length then ts[t].evalPoly else 0) := by
          refine (Finset.sum_subset (Finset.range_mono (le_of_lt hts_len)) fun t _ ht ↦ ?_).symm
          have hnot : ¬ t < ts.length := by simpa [Finset.mem_range] using ht
          simp [hnot]
        rw [hsplit]
        have hlist : ∀ L : List (Depth4Term F n),
            ∑ t ∈ Finset.range L.length, (if ht : t < L.length then L[t].evalPoly else 0) =
              (L.map Depth4Term.evalPoly).sum := by
          intro L
          induction L using List.reverseRecOn with
          | nil => simp
          | append_singleton L a ih =>
            rw [show Finset.range (L ++ [a]).length = Finset.range (L.length + 1) by simp,
              Finset.sum_range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton]
            congr 1
            · rw [← ih]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have ht' : t < L.length := Finset.mem_range.mp ht
              have ht'' : t < (L ++ [a]).length := by simp; omega
              simp only [ht', ht'', ↓reduceDIte]
              rw [List.getElem_append_left ht']
            · have hlt : L.length < (L ++ [a]).length := by simp
              simp only [hlt, ↓reduceDIte]; simp
        exact hlist ts
      let idx : Fin N := eSkel.symm ⟨τ, hτ_ml⟩
      have hUidx : U idx = τ.univPoly := by simp [U, idx]
      rw [← heval_eq, ← hUidx] at hp0 ⊢
      exact hHhit idx c hp0
    · -- Cardinality bound: `H.card ≤ (s + 1) * (s * (n + 3 * s + 4) + 2)`.
      have hN_le : N ≤ 2 ^ s * (s + 1) ^ s * (s + 1) ^ s * (2 ^ n) ^ s := by
        calc N = Fintype.card SkelType := rfl
          _ ≤ Fintype.card (Depth4Skel n s) := Fintype.card_subtype_le _
          _ = 2 ^ s * (s + 1) ^ s * (s + 1) ^ s * (2 ^ n) ^ s := card_depth4Skel n s
      have hB : N * s ^ s + 1 ≤ 2 ^ (s * (n + 3 * s + 4) + 1) := by
        have hs1 : s + 1 ≤ 2 ^ (s + 1) := nat_le_two_pow (s + 1)
        have hs0 : s ≤ 2 ^ (s + 1) := le_trans (Nat.le_succ s) hs1
        have hstep : 2 * (s + 1) * (s + 1) * 2 ^ n * s ≤ 2 ^ (n + 3 * s + 4) := by
          calc 2 * (s + 1) * (s + 1) * 2 ^ n * s
              ≤ 2 ^ 1 * 2 ^ (s + 1) * 2 ^ (s + 1) * 2 ^ n * 2 ^ (s + 1) := by
                rw [pow_one]; gcongr
            _ = 2 ^ (1 + (s + 1) + (s + 1) + n + (s + 1)) := by
                simp only [← pow_add]
            _ = 2 ^ (n + 3 * s + 4) := by congr 1; omega
        have hpow : N * s ^ s ≤ 2 ^ (s * (n + 3 * s + 4)) := by
          calc N * s ^ s
              ≤ 2 ^ s * (s + 1) ^ s * (s + 1) ^ s * (2 ^ n) ^ s * s ^ s :=
                Nat.mul_le_mul_right _ hN_le
            _ = (2 * (s + 1) * (s + 1) * 2 ^ n * s) ^ s := by simp only [mul_pow]
            _ ≤ (2 ^ (n + 3 * s + 4)) ^ s := Nat.pow_le_pow_left hstep s
            _ = 2 ^ ((n + 3 * s + 4) * s) := (pow_mul 2 _ s).symm
            _ = 2 ^ (s * (n + 3 * s + 4)) := by ring_nf
        have h1 : 1 ≤ 2 ^ (s * (n + 3 * s + 4)) := Nat.one_le_pow _ 2 (by omega)
        rw [pow_succ]
        omega
      have hclog : Nat.clog 2 (N * s ^ s + 1) ≤ s * (n + 3 * s + 4) + 1 :=
        clog_two_le_of_le_two_pow hB
      calc H.card ≤ (s + 1) * (Nat.clog 2 (N * s ^ s + 1) + 1) := hHcard
        _ ≤ (s + 1) * (s * (n + 3 * s + 4) + 2) := Nat.mul_le_mul_left _ (by omega)

/-- Corollary of `heintzSchnorr_multilinear_depth4_hittingSet` yielding a non-constructive hitting
set meeting the Saraf–Volkovich-style bound `(n * s + 1) ^ (C * k ^ 3)` (with `C = 5`) whenever
`n ^ 2 < ENat.card F`. -/
public theorem saraf_volkovich_multilinear_depth4_hittingSet :
    ∃ C : ℕ, ∀ (F : Type u) [Field F] (n k s : ℕ),
      1 ≤ n → 1 ≤ k → 1 ≤ s → ((n ^ 2 : ℕ) : ℕ∞) < ENat.card F →
      ∃ H : Finset (Fin n → F),
        IsHittingSet H (multilinearDepth4Class F n k s) ∧
          H.card ≤ (n * s + 1) ^ (C * k ^ 3) := by
  refine ⟨5, fun F _ n k s hn hk hs hF ↦ ?_⟩
  rcases hn.eq_or_lt with rfl | hgt
  · obtain ⟨H, hH, hcard⟩ := multilinearDepth4_hittingSet_n_one F k s
    refine ⟨H, hH, hcard.trans ?_⟩
    have hbase : 2 ≤ 1 * s + 1 := by omega
    have hexp : 1 ≤ 5 * k ^ 3 := by
      have : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
      omega
    calc 2 ≤ 1 * s + 1 := hbase
      _ ≤ (1 * s + 1) ^ (5 * k ^ 3) := Nat.le_self_pow (by omega) _
  · have h2n : ((2 * n : ℕ) : ℕ∞) ≤ ENat.card F := by
      have hle : 2 * n ≤ n ^ 2 := by
        have : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        rw [sq]; exact this
      exact le_of_lt (lt_of_le_of_lt (Nat.cast_le.mpr hle) hF)
    obtain ⟨H, hH, hcard⟩ := heintzSchnorr_multilinear_depth4_hittingSet F n k s hn hs h2n
    refine ⟨H, hH, hcard.trans ?_⟩
    set x := n * s
    have hx : 1 ≤ x := Nat.mul_le_mul hn hs
    have hsx : s ≤ x := by simpa using Nat.mul_le_mul_right s hn
    have hs1 : s + 1 ≤ x + 1 := Nat.add_le_add_right hsx 1
    have hquad : s * (n + 3 * s + 4) + 2 ≤ 3 * x ^ 2 + 5 * x + 2 := by
      have hsn : s * n = x := mul_comm s n
      have hss : s * s ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsx hsx
      have hexp : s * (n + 3 * s + 4) + 2 = s * n + 3 * (s * s) + 4 * s + 2 := by ring
      omega
    have h4 : 3 * x ^ 2 + 5 * x + 2 ≤ (x + 1) ^ 4 := by
      have hx2 : x ≤ x ^ 2 := by rw [sq]; simpa using Nat.mul_le_mul_right x hx
      have hx4 : 1 ≤ x ^ 4 := Nat.one_le_pow 4 x hx
      have hpow4 : (x + 1) ^ 4 = x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 4 * x + 1 := by ring
      rw [hpow4]; omega
    have hexp : 5 ≤ 5 * k ^ 3 := by
      have : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
      omega
    calc (s + 1) * (s * (n + 3 * s + 4) + 2)
        ≤ (x + 1) * (x + 1) ^ 4 := Nat.mul_le_mul hs1 (hquad.trans h4)
      _ = (x + 1) ^ 5 := by ring
      _ ≤ (x + 1) ^ (5 * k ^ 3) := Nat.pow_le_pow_right (by omega) hexp

end Depth4PIT

end PaperLib.ArithmeticCircuit
