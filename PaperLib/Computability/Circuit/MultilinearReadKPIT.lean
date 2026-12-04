module

public import PaperLib.Computability.Circuit.ArithmeticPIT
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Circuit.ArithmeticPITPillar
import PaperLib.Computability.Circuit.HeintzSchnorr

/-!
# Black-Box and White-Box Polynomial Identity Testing for Multilinear Read-`k` Formulas

This module proves non-uniform polynomial-size hitting-set and polynomial-depth
algebraic-decision-tree identity testing theorems for syntactically multilinear read-`k` arithmetic
formulas over arbitrary fields `F : Type u` with `2 * n - 1 < |F|`, using the Heintz–Schnorr
theorem. Weakened corollaries matching the asymptotic bound shapes of
Anderson–van Melkebeek–Volkovich are derived from these polynomial bounds.

## Main results

- `PaperLib.ArithmeticCircuit.exists_multilinearReadK_hittingSet_poly`
- `PaperLib.ArithmeticCircuit.exists_multilinearReadK_algDecisionTree_poly`
- `PaperLib.ArithmeticCircuit.anderson_vanMelkebeek_volkovich_readK_blackBox_hittingSet`
- `PaperLib.ArithmeticCircuit.anderson_vanMelkebeek_volkovich_readK_whiteBox_pit`

## References

- J. Heintz and C.-P. Schnorr, *Testing Polynomials Which Are Easy to Compute*, Proc. 12th ACM
  STOC (1980), 262–272, doi:10.1145/800141.804674.
- M. Anderson, D. van Melkebeek, and I. Volkovich, *Derandomizing Polynomial Identity Testing
  for Multilinear Constant-Read Formulae*, Comput. Complexity 24(4) (2015), 695–776,
  doi:10.1007/s00037-015-0097-4 (preliminary version in Proc. 26th IEEE CCC, 2011, 273–284).
-/

public section

namespace PaperLib.ArithmeticCircuit

open Finset MvPolynomial Cslib.Circuits.Arithmetic

universe u

/-! ### Non-Uniform Multilinear Read-`k` Black-Box and White-Box PIT -/

section ReadKPIT

/-- Universal polynomial of a `ReadKTreeSkeleton` over its own `s.numConstants` parameters. -/
private noncomputable def ReadKTreeSkeleton.univPoly {F : Type u} [CommSemiring F] {n : ℕ} :
    (s : ReadKTreeSkeleton n) → MvPolynomial (Fin n) (MvPolynomial (Fin s.numConstants) F)
  | .leaf i =>
      C (X ⟨0, by simp⟩) * X i + C (X ⟨1, by simp⟩)
  | .gate .add l r =>
      let el : Fin l.numConstants → Fin (ReadKTreeSkeleton.gate .add l r).numConstants :=
        fun j ↦ ⟨2 + j.1, by simp only [numConstants_gate]; omega⟩
      let er : Fin r.numConstants → Fin (ReadKTreeSkeleton.gate .add l r).numConstants :=
        fun j ↦ ⟨2 + l.numConstants + j.1, by simp only [numConstants_gate]; omega⟩
      C (X ⟨0, by simp only [numConstants_gate]; omega⟩) *
          (MvPolynomial.map (MvPolynomial.rename el).toRingHom l.univPoly +
            MvPolynomial.map (MvPolynomial.rename er).toRingHom r.univPoly) +
        C (X ⟨1, by simp only [numConstants_gate]; omega⟩)
  | .gate .mul l r =>
      let el : Fin l.numConstants → Fin (ReadKTreeSkeleton.gate .mul l r).numConstants :=
        fun j ↦ ⟨2 + j.1, by simp only [numConstants_gate]; omega⟩
      let er : Fin r.numConstants → Fin (ReadKTreeSkeleton.gate .mul l r).numConstants :=
        fun j ↦ ⟨2 + l.numConstants + j.1, by simp only [numConstants_gate]; omega⟩
      C (X ⟨0, by simp only [numConstants_gate]; omega⟩) *
          (MvPolynomial.map (MvPolynomial.rename el).toRingHom l.univPoly *
            MvPolynomial.map (MvPolynomial.rename er).toRingHom r.univPoly) +
        C (X ⟨1, by simp only [numConstants_gate]; omega⟩)

private lemma ReadKTreeSkeleton.evalParams_univPoly {F : Type u} [CommSemiring F] {n : ℕ}
    (s : ReadKTreeSkeleton n) (c : Fin s.numConstants → F) :
    evalParams c s.univPoly = (s.instantiate c).evalPoly := by
  induction s with
  | leaf i =>
    simp only [univPoly, instantiate_leaf, ReadKTree.evalPoly_leaf, evalParams_add, evalParams_mul,
      evalParams_C, evalParams_X, eval_X]
  | gate op l r ihl ihr =>
    cases op with
    | add =>
      simp only [univPoly, instantiate_gate, ReadKTree.evalPoly_gate_add, evalParams_add,
        evalParams_mul, evalParams_C, eval_X, evalParams_map_rename]
      rw [ihl, ihr]
      rfl
    | mul =>
      simp only [univPoly, instantiate_gate, ReadKTree.evalPoly_gate_mul, evalParams_add,
        evalParams_mul, evalParams_C, eval_X, evalParams_map_rename]
      rw [ihl, ihr]
      rfl

private def ReadKTreeSkeleton.nodeCount {n : ℕ} : ReadKTreeSkeleton n → ℕ
  | .leaf _ => 1
  | .gate _ l r => 1 + l.nodeCount + r.nodeCount

private lemma ReadKTreeSkeleton.nodeCount_add_one {n : ℕ} (s : ReadKTreeSkeleton n) :
    s.nodeCount + 1 = 2 * s.leafCount := by
  induction s with
  | leaf _ => simp [nodeCount]
  | gate _ l r ihl ihr => simp only [nodeCount, leafCount_gate]; omega

private lemma ReadKTreeSkeleton.vars_univPoly_subset {F : Type u} [CommSemiring F] {n : ℕ}
    (s : ReadKTreeSkeleton n) : s.univPoly (F := F).vars ⊆ s.leafVars := by
  classical
  induction s with
  | leaf i =>
    intro j hj
    have h1 := MvPolynomial.vars_add_subset _ _ hj
    rw [MvPolynomial.vars_C, Finset.union_empty] at h1
    have h2 := MvPolynomial.vars_mul _ _ h1
    rw [MvPolynomial.vars_C, Finset.empty_union] at h2
    rcases subsingleton_or_nontrivial F with _ | _
    · have : Subsingleton
          (MvPolynomial (Fin n) (MvPolynomial (Fin (ReadKTreeSkeleton.leaf i).numConstants) F)) :=
        inferInstance
      rw [Subsingleton.elim (X i) (C 0), MvPolynomial.vars_C] at h2
      exact absurd h2 (Finset.notMem_empty j)
    · rw [MvPolynomial.vars_X] at h2; exact h2
  | gate op l r ihl ihr =>
    cases op with
    | add =>
      intro j hj
      have h1 := MvPolynomial.vars_add_subset _ _ hj
      rw [MvPolynomial.vars_C, Finset.union_empty] at h1
      have h2 := MvPolynomial.vars_mul _ _ h1
      rw [MvPolynomial.vars_C, Finset.empty_union] at h2
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h2) with hl | hr
      · exact Finset.mem_union_left _ (ihl (MvPolynomial.vars_map _ _ hl))
      · exact Finset.mem_union_right _ (ihr (MvPolynomial.vars_map _ _ hr))
    | mul =>
      intro j hj
      have h1 := MvPolynomial.vars_add_subset _ _ hj
      rw [MvPolynomial.vars_C, Finset.union_empty] at h1
      have h2 := MvPolynomial.vars_mul _ _ h1
      rw [MvPolynomial.vars_C, Finset.empty_union] at h2
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hl | hr
      · exact Finset.mem_union_left _ (ihl (MvPolynomial.vars_map _ _ hl))
      · exact Finset.mem_union_right _ (ihr (MvPolynomial.vars_map _ _ hr))

private lemma degreeOf_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (i : Fin n) (p : MvPolynomial (Fin n) R) :
    (MvPolynomial.map φ p).degreeOf i ≤ p.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s i) ?_
  exact mem_support_iff.mpr fun h0 ↦
    (mem_support_iff.mp hs) (by rw [coeff_map, h0, map_zero])

private lemma ReadKTreeSkeleton.degreeOf_univPoly_le_one {F : Type u} [CommSemiring F] {n : ℕ}
    {s : ReadKTreeSkeleton n} (hm : s.IsSyntacticallyMultilinear) (i : Fin n) :
    (s.univPoly (F := F)).degreeOf i ≤ 1 := by
  classical
  induction s with
  | leaf j =>
    refine (MvPolynomial.degreeOf_add_le i _ _).trans
      (max_le ?_ (by rw [MvPolynomial.degreeOf_C]; omega))
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    rcases subsingleton_or_nontrivial F with _ | _
    · have : Subsingleton
          (MvPolynomial (Fin n) (MvPolynomial (Fin (ReadKTreeSkeleton.leaf j).numConstants) F)) :=
        inferInstance
      rw [Subsingleton.elim (X j) 0, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le 1
    · rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega
  | gate op l r ihl ihr =>
    cases op with
    | add =>
      rw [ReadKTreeSkeleton.isSyntacticallyMultilinear_gate_add] at hm
      rcases hm with ⟨hml, hmr⟩
      refine (MvPolynomial.degreeOf_add_le i _ _).trans
        (max_le ?_ (by rw [MvPolynomial.degreeOf_C]; omega))
      refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
      · exact (degreeOf_map_le _ _ _).trans (ihl hml)
      · exact (degreeOf_map_le _ _ _).trans (ihr hmr)
    | mul =>
      rw [ReadKTreeSkeleton.isSyntacticallyMultilinear_gate_mul] at hm
      rcases hm with ⟨hdisj, hml, hmr⟩
      refine (MvPolynomial.degreeOf_add_le i _ _).trans
        (max_le ?_ (by rw [MvPolynomial.degreeOf_C]; omega))
      refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      by_cases hil : i ∈ l.leafVars
      · have hir : i ∉ r.leafVars := Finset.disjoint_left.mp hdisj hil
        have hdeg_r : (r.univPoly (F := F)).degreeOf i = 0 := by
          by_contra hne
          exact hir (r.vars_univPoly_subset (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne))
        exact (add_le_add
          ((degreeOf_map_le _ _ _).trans (ihl hml))
          ((degreeOf_map_le _ _ _).trans hdeg_r.le)).trans (by omega)
      · have hdeg_l : (l.univPoly (F := F)).degreeOf i = 0 := by
          by_contra hne
          exact hil (l.vars_univPoly_subset (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne))
        exact (add_le_add
          ((degreeOf_map_le _ _ _).trans hdeg_l.le)
          ((degreeOf_map_le _ _ _).trans (ihr hmr))).trans (by omega)

private lemma ReadKTreeSkeleton.coeff_totalDegree_univPoly_le {F : Type u} [CommSemiring F]
    {n : ℕ} (s : ReadKTreeSkeleton n) :
    ∀ α, ((s.univPoly (F := F)).coeff α).totalDegree ≤ s.nodeCount := by
  induction s with
  | leaf i =>
    intro α
    simp only [univPoly, nodeCount]
    refine (coeff_totalDegree_add_le
      (coeff_totalDegree_mul_le
        (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le _))
        (coeff_totalDegree_X_le i 0))
      (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le _)) α).trans ?_
    simp
  | gate op l r ihl ihr =>
    cases op with
    | add =>
      intro α
      simp only [univPoly, nodeCount]
      refine (coeff_totalDegree_add_le
        (coeff_totalDegree_mul_le
          (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le _))
          (coeff_totalDegree_add_le
            (coeff_totalDegree_map_rename _ ihl)
            (coeff_totalDegree_map_rename _ ihr)))
        (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le _)) α).trans ?_
      omega
    | mul =>
      intro α
      simp only [univPoly, nodeCount]
      refine (coeff_totalDegree_add_le
        (coeff_totalDegree_mul_le
          (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le _))
          (coeff_totalDegree_mul_le
            (coeff_totalDegree_map_rename _ ihl)
            (coeff_totalDegree_map_rename _ ihr)))
        (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le _)) α).trans ?_
      omega

private noncomputable def ReadKSkeleton.univPoly {F : Type u} [CommSemiring F] {n : ℕ} :
    (S : ReadKSkeleton n) → MvPolynomial (Fin n) (MvPolynomial (Fin S.numConstants) F)
  | .const => C (X ⟨0, by simp⟩)
  | .tree s => s.univPoly

private lemma ReadKSkeleton.evalParams_univPoly {F : Type u} [CommSemiring F] {n : ℕ}
    (S : ReadKSkeleton n) (c : Fin S.numConstants → F) :
    evalParams c S.univPoly = (S.instantiate c).evalPoly := by
  cases S with
  | const =>
    simp only [univPoly, ReadKSkeleton.instantiate_const, ReadKFormula.evalPoly_const,
      evalParams_C, eval_X]
  | tree s => exact s.evalParams_univPoly c

/-- Extract the underlying skeleton of a `ReadKTree`. -/
private def ReadKTree.toSkeleton {F : Type u} {n : ℕ} : ReadKTree F n → ReadKTreeSkeleton n
  | .leaf i _ _ => .leaf i
  | .gate op _ _ l r => .gate op l.toSkeleton r.toSkeleton

/-- Extract the parameter vector of a `ReadKTree`. -/
private def ReadKTree.toParams {F : Type u} {n : ℕ} :
    (t : ReadKTree F n) → Fin t.toSkeleton.numConstants → F
  | .leaf _ α β, j => if j.1 = 0 then α else β
  | .gate _ α β l r, j =>
      if h0 : j.1 = 0 then α
      else if h1 : j.1 = 1 then β
      else if h : j.1 < 2 + l.toSkeleton.numConstants then
        l.toParams ⟨j.1 - 2, by omega⟩
      else
        r.toParams ⟨j.1 - (2 + l.toSkeleton.numConstants), by
          have hj := j.2
          simp only [ReadKTree.toSkeleton, ReadKTreeSkeleton.numConstants_gate] at hj
          omega⟩

private lemma ReadKTree.instantiate_toParams {F : Type u} {n : ℕ} (t : ReadKTree F n) :
    t.toSkeleton.instantiate t.toParams = t := by
  induction t with
  | leaf i α β =>
    let p : Fin (ReadKTreeSkeleton.leaf i).numConstants → F := (ReadKTree.leaf i α β).toParams
    change (ReadKTreeSkeleton.leaf i).instantiate p = _
    rw [ReadKTreeSkeleton.instantiate_leaf]
    simp [p, toParams]
  | gate op α β l r ihl ihr =>
    let p : Fin (ReadKTreeSkeleton.gate op l.toSkeleton r.toSkeleton).numConstants → F :=
      (ReadKTree.gate op α β l r).toParams
    change (ReadKTreeSkeleton.gate op l.toSkeleton r.toSkeleton).instantiate p = _
    rw [ReadKTreeSkeleton.instantiate_gate]
    have hl : (fun j : Fin l.toSkeleton.numConstants ↦
        p ⟨2 + j.1, by simp only [ReadKTreeSkeleton.numConstants_gate]; omega⟩) =
        l.toParams := by
      ext j
      have hne1 : 2 + j.1 ≠ 1 := by omega
      have hlt : 2 + j.1 < 2 + l.toSkeleton.numConstants := by omega
      simp [p, toParams, hne1, hlt]
    have hr : (fun j : Fin r.toSkeleton.numConstants ↦
        p ⟨2 + l.toSkeleton.numConstants + j.1,
          by simp only [ReadKTreeSkeleton.numConstants_gate]; omega⟩) =
        r.toParams := by
      ext j
      have hge : ¬ 2 + l.toSkeleton.numConstants + j.1 < 2 + l.toSkeleton.numConstants := by omega
      have hne1 : 2 + l.toSkeleton.numConstants + j.1 ≠ 1 := by omega
      have hsub : 2 + l.toSkeleton.numConstants + j.1 - (2 + l.toSkeleton.numConstants) = j.1 := by
        omega
      simp [p, toParams, hne1, hge, hsub]
    rw [hl, hr, ihl, ihr]
    simp [p, toParams]

private lemma ReadKTree.toSkeleton_readCount {F : Type u} {n : ℕ} (i : Fin n) (t : ReadKTree F n) :
    t.toSkeleton.readCount i = t.readCount i := by
  induction t with
  | leaf _ _ _ => rfl
  | gate _ _ _ l r ihl ihr => simp [toSkeleton, ihl, ihr]

private lemma ReadKTree.toSkeleton_leafVars {F : Type u} {n : ℕ} (t : ReadKTree F n) :
    t.toSkeleton.leafVars = t.leafVars := by
  induction t with
  | leaf _ _ _ => rfl
  | gate _ _ _ l r ihl ihr => simp [toSkeleton, ihl, ihr]

private lemma ReadKTree.toSkeleton_isSyntacticallyMultilinear {F : Type u} {n : ℕ}
    {t : ReadKTree F n} (hm : t.IsSyntacticallyMultilinear) :
    t.toSkeleton.IsSyntacticallyMultilinear := by
  induction t with
  | leaf i _ _ => exact ReadKTreeSkeleton.isSyntacticallyMultilinear_leaf i
  | gate op _ _ l r ihl ihr =>
    cases op with
    | add =>
      rw [ReadKTree.isSyntacticallyMultilinear_gate_add] at hm
      rw [toSkeleton, ReadKTreeSkeleton.isSyntacticallyMultilinear_gate_add]
      exact ⟨ihl hm.1, ihr hm.2⟩
    | mul =>
      rw [ReadKTree.isSyntacticallyMultilinear_gate_mul] at hm
      rw [toSkeleton, ReadKTreeSkeleton.isSyntacticallyMultilinear_gate_mul]
      refine ⟨?_, ihl hm.2.1, ihr hm.2.2⟩
      rw [l.toSkeleton_leafVars, r.toSkeleton_leafVars]
      exact hm.1

/-- Prefix-free pre-order encoding of a `ReadKTreeSkeleton`. -/
private def encodeReadKTree {n : ℕ} : ReadKTreeSkeleton n → List (GateKind ⊕ Fin n)
  | .leaf i => [.inr i]
  | .gate op l r => .inl op :: (encodeReadKTree l ++ encodeReadKTree r)

private lemma encodeReadKTree_length {n : ℕ} (s : ReadKTreeSkeleton n) :
    (encodeReadKTree s).length = s.nodeCount := by
  induction s with
  | leaf _ => rfl
  | gate _ l r ihl ihr => simp only [encodeReadKTree, ReadKTreeSkeleton.nodeCount,
      List.length_cons, List.length_append, ihl, ihr]; omega

private lemma encodeReadKTree_prefix_inj {n : ℕ} (s₁ s₂ : ReadKTreeSkeleton n)
    (r₁ r₂ : List (GateKind ⊕ Fin n))
    (h : encodeReadKTree s₁ ++ r₁ = encodeReadKTree s₂ ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  induction s₁ generalizing s₂ r₁ r₂ with
  | leaf i =>
    cases s₂ with
    | leaf j =>
      simp only [encodeReadKTree, List.cons_append, List.nil_append, List.cons.injEq,
        Sum.inr.injEq] at h
      exact ⟨congrArg _ h.1, h.2⟩
    | gate _ _ _ => simp [encodeReadKTree] at h
  | gate op₁ l₁ t₁ ihl iht =>
    cases s₂ with
    | leaf _ => simp [encodeReadKTree] at h
    | gate op₂ l₂ t₂ =>
      simp only [encodeReadKTree, List.cons_append, List.append_assoc, List.cons.injEq,
        Sum.inl.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      obtain ⟨rfl, hrest2⟩ := ihl l₂ _ _ hrest
      obtain ⟨rfl, rfl⟩ := iht t₂ _ _ hrest2
      exact ⟨rfl, rfl⟩

private def gateKindEquivBool : GateKind ≃ Bool where
  toFun
    | .add => false
    | .mul => true
  invFun b := if b then .mul else .add
  left_inv g := by cases g <;> rfl
  right_inv b := by cases b <;> rfl

/-- **Polynomial-Size Hitting Set for Multilinear Read-`k` Formulas** (Heintz–Schnorr):
for every field `F` and all `n, k ≥ 1` with `2 * n - 1 < ENat.card F`, there exists a hitting set
`H` for `multilinearReadKClass F n k` of cardinality at most `144 * n ^ 3 * k ^ 3`. -/
theorem exists_multilinearReadK_hittingSet_poly (F : Type u) [Field F] (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hF : ((2 * n - 1 : ℕ) : ℕ∞) < ENat.card F) :
    ∃ H : Finset (Fin n → F),
      IsHittingSet H (multilinearReadKClass F n k) ∧ H.card ≤ 144 * n ^ 3 * k ^ 3 := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨H, hH, hcard⟩ := multilinearReadK_hittingSet_n_one F k
    refine ⟨H, hH, hcard.trans ?_⟩
    have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
    calc 2 ≤ 144 * 1 := by omega
      _ ≤ 144 * k ^ 3 := Nat.mul_le_mul_left 144 hk3
      _ = 144 * 1 ^ 3 * k ^ 3 := by ring
  have hn2 : 2 ≤ n := by omega
  let : Fintype GateKind := Fintype.ofEquiv Bool gateKindEquivBool.symm
  obtain ⟨S_grid, hScard⟩ := exists_finset_card_eq_of_lt_enatCard hF
  have hS2n : S_grid.card = 2 * n := by omega
  let m : ℕ := 4 * n * k + 1
  let Δ : ℕ := 2 * n * k + 1
  let Lmax : ℕ := 2 * n * k
  let ValidSkel := {S : ReadKSkeleton n // S.IsReadK k ∧ S.IsSyntacticallyMultilinear}
  let CodeType := Option (Fin Lmax → Option (GateKind ⊕ Fin n))
  let encodeSkel : ValidSkel → CodeType := fun S ↦
    match S.1 with
    | .const => none
    | .tree t => some fun idx ↦ (encodeReadKTree t)[idx.1]?
  have henc_inj : Function.Injective encodeSkel := by
    rintro ⟨S₁, h₁k, h₁m⟩ ⟨S₂, h₂k, h₂m⟩ heq
    apply Subtype.ext
    cases S₁ with
    | const =>
      cases S₂ with
      | const => rfl
      | tree _ => simp [encodeSkel] at heq
    | tree t₁ =>
      cases S₂ with
      | const => simp [encodeSkel] at heq
      | tree t₂ =>
        have heq' : (fun idx : Fin Lmax ↦ (encodeReadKTree t₁)[idx.1]?) =
            (fun idx : Fin Lmax ↦ (encodeReadKTree t₂)[idx.1]?) :=
          Option.some.inj heq
        have hlen₁ : (encodeReadKTree t₁).length ≤ Lmax := by
          rw [encodeReadKTree_length]
          have hsum : t₁.leafCount ≤ n * k := by
            rw [← t₁.sum_readCount]
            calc ∑ i : Fin n, t₁.readCount i
                ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ ↦
                  ReadKSkeleton.isReadK_tree_iff.mp h₁k i
              _ = n * k := by simp
          have hnc := t₁.nodeCount_add_one
          have h2 : 2 * t₁.leafCount ≤ Lmax := by dsimp [Lmax]; linarith
          omega
        have hlen₂ : (encodeReadKTree t₂).length ≤ Lmax := by
          rw [encodeReadKTree_length]
          have hsum : t₂.leafCount ≤ n * k := by
            rw [← t₂.sum_readCount]
            calc ∑ i : Fin n, t₂.readCount i
                ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ ↦
                  ReadKSkeleton.isReadK_tree_iff.mp h₂k i
              _ = n * k := by simp
          have hnc := t₂.nodeCount_add_one
          have h2 : 2 * t₂.leafCount ≤ Lmax := by dsimp [Lmax]; linarith
          omega
        have hlist_eq : encodeReadKTree t₁ = encodeReadKTree t₂ := by
          refine List.ext_getElem? fun i ↦ ?_
          by_cases hi : i < Lmax
          · exact congrFun heq' ⟨i, hi⟩
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        have ht_eq := (encodeReadKTree_prefix_inj t₁ t₂ [] [] (by simpa using hlist_eq)).1
        exact congrArg ReadKSkeleton.tree ht_eq
  let : Fintype ValidSkel := Fintype.ofInjective encodeSkel henc_inj
  let N : ℕ := Fintype.card ValidSkel
  have hN_le : N ≤ 1 + (n + 3) ^ Lmax := by
    have h1 : N ≤ Fintype.card CodeType := Fintype.card_le_of_injective encodeSkel henc_inj
    have hgate : Fintype.card GateKind = 2 := by
      rw [Fintype.card_congr gateKindEquivBool, Fintype.card_bool]
    have h2 : Fintype.card CodeType = (n + 3) ^ Lmax + 1 := by
      dsimp only [CodeType]
      simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hgate]
      ring
    omega
  let eSkel : Fin N ≃ ValidSkel := (Fintype.equivFin ValidSkel).symm
  let U : Fin N → MvPolynomial (Fin n) (MvPolynomial (Fin m) F) := fun idx ↦
    let S := (eSkel idx).1
    let hnc : S.numConstants ≤ m := ReadKSkeleton.numConstants_le (eSkel idx).2.1
    MvPolynomial.map (MvPolynomial.rename (Fin.castLE hnc : Fin S.numConstants → Fin m)).toRingHom
      S.univPoly
  have hD : ∀ idx : Fin N, (U idx).totalDegree ≤ n := by
    intro idx
    dsimp [U]
    refine (MvPolynomial.totalDegree_map_le _ _).trans ?_
    cases hS : (eSkel idx).1 with
    | const =>
      simp only [ReadKSkeleton.univPoly, MvPolynomial.totalDegree_C]
      exact Nat.zero_le n
    | tree t =>
      refine (totalDegree_le_sum_degreeOf _).trans ?_
      have hml : t.IsSyntacticallyMultilinear :=
        ReadKSkeleton.isSyntacticallyMultilinear_tree_iff.mp (hS ▸ (eSkel idx).2.2)
      calc ∑ i : Fin n, (t.univPoly (F := F)).degreeOf i
          ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ t.degreeOf_univPoly_le_one hml i
        _ = n := by simp
  have hC : ∀ (idx : Fin N) (α : Fin n →₀ ℕ), ((U idx).coeff α).totalDegree ≤ Δ := by
    intro idx α
    dsimp [U]
    refine coeff_totalDegree_map_rename _ ?_ α
    cases hS : (eSkel idx).1 with
    | const =>
      intro β
      exact (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le _) β).trans (by dsimp [Δ]; omega)
    | tree t =>
      intro β
      have hk_t : ∀ i : Fin n, t.readCount i ≤ k :=
        ReadKSkeleton.isReadK_tree_iff.mp (hS ▸ (eSkel idx).2.1)
      have hsum : t.leafCount ≤ n * k := by
        rw [← t.sum_readCount]
        calc ∑ i : Fin n, t.readCount i ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ ↦ hk_t i
          _ = n * k := by simp
      have hnc := t.nodeCount_add_one
      have h2 : 2 * t.leafCount ≤ 2 * n * k := by linarith
      exact (t.coeff_totalDegree_univPoly_le β).trans (by dsimp [Δ]; omega)
  obtain ⟨H, hHcard, _, hHhit⟩ := exists_hittingSet_universalFamily (F := F) (m := m) (n := n)
    (N := N) (D := n) (Δ := Δ) (by dsimp [Δ]; omega) U hD hC S_grid (by omega) (by omega)
  refine ⟨H, ?_, ?_⟩
  · intro p hp hp0
    obtain ⟨f, hfk, hfm, rfl⟩ := mem_multilinearReadKClass_iff.mp hp
    cases f with
    | const β =>
      let vSkel : ValidSkel :=
        ⟨.const, ReadKSkeleton.isReadK_const, ReadKSkeleton.isSyntacticallyMultilinear_const⟩
      let idx : Fin N := eSkel.symm vSkel
      let c : Fin m → F := fun _ ↦ β
      have hev : evalParams c (U idx) = C β := by
        have h1 : eSkel idx = vSkel := Equiv.apply_symm_apply eSkel vSkel
        have hstep := evalParams_map_rename c
          (Fin.castLE (ReadKSkeleton.numConstants_le (eSkel idx).2.1) : Fin _ → Fin m)
          ((eSkel idx).1.univPoly (F := F))
        change evalParams c (MvPolynomial.map
          (MvPolynomial.rename (Fin.castLE (ReadKSkeleton.numConstants_le (eSkel idx).2.1) :
            Fin _ → Fin m)).toRingHom ((eSkel idx).1.univPoly (F := F))) = C β
        rw [hstep, ReadKSkeleton.evalParams_univPoly]
        have hsub : ((eSkel idx).1.instantiate
            (c ∘ (Fin.castLE (ReadKSkeleton.numConstants_le (eSkel idx).2.1) :
              Fin _ → Fin _))).evalPoly =
            (vSkel.1.instantiate
              (c ∘ (Fin.castLE (ReadKSkeleton.numConstants_le vSkel.2.1) :
                Fin _ → Fin _))).evalPoly :=
          congrArg (fun S : ValidSkel ↦
            (S.1.instantiate
              (c ∘ Fin.castLE (ReadKSkeleton.numConstants_le S.2.1))).evalPoly) h1
        rw [hsub]
        rfl
      rw [ReadKFormula.evalPoly_const, ← hev] at hp0 ⊢
      exact hHhit idx c hp0
    | tree t =>
      have hkS : (ReadKSkeleton.tree t.toSkeleton).IsReadK k :=
        ReadKSkeleton.isReadK_tree_iff.mpr fun i ↦ by
          rw [t.toSkeleton_readCount]
          exact ReadKFormula.isReadK_iff.mp hfk i
      have hmS : (ReadKSkeleton.tree t.toSkeleton).IsSyntacticallyMultilinear :=
        ReadKSkeleton.isSyntacticallyMultilinear_tree_iff.mpr
          (t.toSkeleton_isSyntacticallyMultilinear
            (ReadKFormula.isSyntacticallyMultilinear_tree_iff.mp hfm))
      let vSkel : ValidSkel := ⟨.tree t.toSkeleton, hkS, hmS⟩
      let idx : Fin N := eSkel.symm vSkel
      let c : Fin m → F := fun j ↦
        if hj : j.1 < t.toSkeleton.numConstants then t.toParams ⟨j.1, hj⟩ else 0
      have hev : evalParams c (U idx) = t.evalPoly := by
        have h1 : eSkel idx = vSkel := Equiv.apply_symm_apply eSkel vSkel
        have hstep := evalParams_map_rename c
          (Fin.castLE (ReadKSkeleton.numConstants_le (eSkel idx).2.1) : Fin _ → Fin m)
          ((eSkel idx).1.univPoly (F := F))
        change evalParams c (MvPolynomial.map
          (MvPolynomial.rename (Fin.castLE (ReadKSkeleton.numConstants_le (eSkel idx).2.1) :
            Fin _ → Fin m)).toRingHom ((eSkel idx).1.univPoly (F := F))) = t.evalPoly
        rw [hstep, ReadKSkeleton.evalParams_univPoly]
        have hsub : ((eSkel idx).1.instantiate
            (c ∘ (Fin.castLE (ReadKSkeleton.numConstants_le (eSkel idx).2.1) :
              Fin _ → Fin _))).evalPoly =
            (vSkel.1.instantiate
              (c ∘ (Fin.castLE (ReadKSkeleton.numConstants_le vSkel.2.1) :
                Fin _ → Fin _))).evalPoly :=
          congrArg (fun S : ValidSkel ↦
            (S.1.instantiate
              (c ∘ Fin.castLE (ReadKSkeleton.numConstants_le S.2.1))).evalPoly) h1
        rw [hsub]
        have hpar : (fun j : Fin t.toSkeleton.numConstants ↦
            c (Fin.castLE (ReadKSkeleton.numConstants_le vSkel.2.1) j)) = t.toParams := by
          funext j
          change (if hj : j.1 < t.toSkeleton.numConstants then t.toParams ⟨j.1, hj⟩ else 0) =
            t.toParams j
          split_ifs with hj
          · rfl
          · exact absurd j.2 hj
        change (t.toSkeleton.instantiate (fun j : Fin t.toSkeleton.numConstants ↦
          c (Fin.castLE (ReadKSkeleton.numConstants_le vSkel.2.1) j))).evalPoly = t.evalPoly
        rw [hpar, t.instantiate_toParams]
      rw [ReadKFormula.evalPoly_tree, ← hev] at hp0 ⊢
      exact hHhit idx c hp0
  · -- Cardinality bound: `(m + 1) * (clog 2 (N * Δ^m + 1) + 1) ≤ 144 * n^3 * k^3`.
    have hnk : 2 ≤ n * k := by nlinarith
    have hN_pow : N ≤ 2 ^ (1 + Lmax * (n + 3)) := by
      have hbase : n + 3 ≤ 2 ^ (n + 3) := nat_le_two_pow (n + 3)
      have hpow : (n + 3) ^ Lmax ≤ 2 ^ (Lmax * (n + 3)) := by
        calc (n + 3) ^ Lmax ≤ (2 ^ (n + 3)) ^ Lmax := Nat.pow_le_pow_left hbase Lmax
          _ = 2 ^ ((n + 3) * Lmax) := (pow_mul 2 _ _).symm
          _ = 2 ^ (Lmax * (n + 3)) := by ring_nf
      have h1 : 1 ≤ 2 ^ (Lmax * (n + 3)) := Nat.one_le_pow _ 2 (by omega)
      rw [pow_add, pow_one]
      omega
    have hΔ_pow : Δ ^ m ≤ 2 ^ (m * Δ) := by
      calc Δ ^ m ≤ (2 ^ Δ) ^ m := Nat.pow_le_pow_left (nat_le_two_pow Δ) m
        _ = 2 ^ (Δ * m) := (pow_mul 2 Δ m).symm
        _ = 2 ^ (m * Δ) := by ring_nf
    have htot_pow : N * Δ ^ m + 1 ≤ 2 ^ (1 + Lmax * (n + 3) + m * Δ + 1) := by
      have hmul : N * Δ ^ m ≤ 2 ^ (1 + Lmax * (n + 3) + m * Δ) := by
        calc N * Δ ^ m
            ≤ 2 ^ (1 + Lmax * (n + 3)) * 2 ^ (m * Δ) := Nat.mul_le_mul hN_pow hΔ_pow
          _ = 2 ^ (1 + Lmax * (n + 3) + m * Δ) := (pow_add 2 _ _).symm
      have h1 : 1 ≤ 2 ^ (1 + Lmax * (n + 3) + m * Δ) := Nat.one_le_pow _ 2 (by omega)
      calc N * Δ ^ m + 1
          ≤ 2 ^ (1 + Lmax * (n + 3) + m * Δ) + 2 ^ (1 + Lmax * (n + 3) + m * Δ) :=
            Nat.add_le_add hmul h1
        _ = 2 ^ (1 + Lmax * (n + 3) + m * Δ + 1) := by rw [pow_succ]; omega
    have hclog : Nat.clog 2 (N * Δ ^ m + 1) ≤ 1 + Lmax * (n + 3) + m * Δ + 1 :=
      clog_two_le_of_le_two_pow htot_pow
    have hm1_le : m + 1 ≤ 6 * n * k := by dsimp [m]; nlinarith
    have hr_le : Nat.clog 2 (N * Δ ^ m + 1) + 1 ≤ 24 * n ^ 2 * k ^ 2 := by
      have h1 : Lmax * (n + 3) ≤ 6 * n ^ 2 * k ^ 2 := by
        have h3n : n + 3 ≤ 3 * n := by omega
        have hk2 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right k hk
        calc Lmax * (n + 3) = (2 * n * k) * (n + 3) := rfl
          _ ≤ (2 * n * k) * (3 * n) := Nat.mul_le_mul_left _ h3n
          _ = (6 * n ^ 2) * k := by ring
          _ ≤ (6 * n ^ 2) * k ^ 2 := Nat.mul_le_mul_left _ hk2
          _ = 6 * n ^ 2 * k ^ 2 := by ring
      have h2 : m * Δ ≤ 15 * n ^ 2 * k ^ 2 := by
        have hm5 : m ≤ 5 * n * k := by dsimp [m]; nlinarith
        have hΔ3 : Δ ≤ 3 * n * k := by dsimp [Δ]; nlinarith
        calc m * Δ ≤ (5 * n * k) * (3 * n * k) := Nat.mul_le_mul hm5 hΔ3
          _ = 15 * n ^ 2 * k ^ 2 := by ring
      have h3 : 3 ≤ 3 * n ^ 2 * k ^ 2 := by
        have : 1 ≤ n ^ 2 * k ^ 2 := by nlinarith
        nlinarith
      linarith
    calc H.card ≤ (m + 1) * (Nat.clog 2 (N * Δ ^ m + 1) + 1) := hHcard
      _ ≤ (6 * n * k) * (24 * n ^ 2 * k ^ 2) := Nat.mul_le_mul hm1_le hr_le
      _ = 144 * n ^ 3 * k ^ 3 := by ring

private lemma two_mul_sub_one_le_sq (n : ℕ) : 2 * n - 1 ≤ n ^ 2 := by
  rcases n with _ | m
  · simp
  · have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega

/-- **Non-Uniform Black-Box Multilinear Read-`k` PIT Corollary** (Heintz–Schnorr):
weakened corollary of `exists_multilinearReadK_hittingSet_poly` matching the asymptotic bound
shape of Anderson–van Melkebeek–Volkovich. This is a purely non-uniform existential hitting-set
bound deduced from Heintz–Schnorr (whereas Anderson–van Melkebeek–Volkovich construct explicit
hitting sets). -/
theorem anderson_vanMelkebeek_volkovich_readK_blackBox_hittingSet :
    ∃ C₁ C₂ : ℕ, ∀ (F : Type u) [Field F] (n k : ℕ),
      1 ≤ n → 1 ≤ k → ((n ^ 2 : ℕ) : ℕ∞) < ENat.card F →
      ∃ H : Finset (Fin n → F),
        IsHittingSet H (multilinearReadKClass F n k) ∧
          H.card ≤ (n + 1) ^ (k ^ (C₁ * k) + C₂ * k * (Nat.clog 2 n + 1)) := by
  refine ⟨1, 14, fun F _ n k hn hk hF ↦ ?_⟩
  have h2n_lt : ((2 * n - 1 : ℕ) : ℕ∞) < ENat.card F :=
    lt_of_le_of_lt (by exact_mod_cast two_mul_sub_one_le_sq n) hF
  obtain ⟨H, hH, hcard⟩ := exists_multilinearReadK_hittingSet_poly F n k hn hk h2n_lt
  refine ⟨H, hH, hcard.trans ?_⟩
  have hbase : 2 ≤ n + 1 := by omega
  have h144 : 144 ≤ (n + 1) ^ 8 := by
    calc 144 ≤ 2 ^ 8 := by omega
      _ ≤ (n + 1) ^ 8 := Nat.pow_le_pow_left hbase 8
  have hn3 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
  have hk3 : k ^ 3 ≤ (n + 1) ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (nat_le_two_pow k) 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ (n + 1) ^ (3 * k) := Nat.pow_le_pow_left hbase (3 * k)
  have hexp : 11 + 3 * k ≤ k ^ (1 * k) + 14 * k * (Nat.clog 2 n + 1) := by
    have hk_pow : 1 ≤ k ^ (1 * k) := Nat.one_le_pow _ k (by omega)
    have hmul : 14 * k ≤ 14 * k * (Nat.clog 2 n + 1) :=
      Nat.le_mul_of_pos_right (14 * k) (Nat.succ_pos _)
    omega
  calc 144 * n ^ 3 * k ^ 3
      ≤ (n + 1) ^ 8 * (n + 1) ^ 3 * (n + 1) ^ (3 * k) := by gcongr
    _ = (n + 1) ^ (11 + 3 * k) := by ring
    _ ≤ (n + 1) ^ (k ^ (1 * k) + 14 * k * (Nat.clog 2 n + 1)) :=
        Nat.pow_le_pow_right (by omega) hexp

/-- Lift an `AlgExpr` along an input index map `e : Fin m₁ → Fin m₂`. -/
private def AlgExpr.reindex {F : Type u} {m₁ m₂ : ℕ} (e : Fin m₁ → Fin m₂) :
    AlgExpr F m₁ → AlgExpr F m₂
  | .const a => .const a
  | .var i => .var (e i)
  | .add e₁ e₂ => .add (e₁.reindex e) (e₂.reindex e)
  | .sub e₁ e₂ => .sub (e₁.reindex e) (e₂.reindex e)
  | .mul e₁ e₂ => .mul (e₁.reindex e) (e₂.reindex e)
  | .div e₁ e₂ => .div (e₁.reindex e) (e₂.reindex e)

private lemma AlgExpr.eval_reindex {F : Type u} [Field F] {m₁ m₂ : ℕ} (e : Fin m₁ → Fin m₂)
    (c : Fin m₂ → F) (expr : AlgExpr F m₁) :
    (expr.reindex e).eval c = expr.eval (c ∘ e) := by
  induction expr with
  | const _ => rfl
  | var _ => rfl
  | add _ _ ih1 ih2 => simp [reindex, ih1, ih2]
  | sub _ _ ih1 ih2 => simp [reindex, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [reindex, ih1, ih2]
  | div _ _ ih1 ih2 => simp [reindex, ih1, ih2]

private lemma AlgExpr.opCount_reindex {F : Type u} {m₁ m₂ : ℕ} (e : Fin m₁ → Fin m₂)
    (expr : AlgExpr F m₁) : (expr.reindex e).opCount = expr.opCount := by
  induction expr with
  | const _ => rfl
  | var _ => rfl
  | add _ _ ih1 ih2 => simp [reindex, ih1, ih2]
  | sub _ _ ih1 ih2 => simp [reindex, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [reindex, ih1, ih2]
  | div _ _ ih1 ih2 => simp [reindex, ih1, ih2]

/-- Compile evaluating `(s.instantiate ·).evalPoly` at a fixed point `a : Fin n → F` into an
`AlgExpr F s.numConstants`. -/
private def ReadKTreeSkeleton.compileEval {F : Type u} {n : ℕ}
    (a : Fin n → F) : (s : ReadKTreeSkeleton n) → AlgExpr F s.numConstants
  | .leaf i =>
      .add (.mul (.var ⟨0, by simp⟩) (.const (a i)))
        (.var ⟨1, by simp⟩)
  | .gate .add l r =>
      let el : Fin l.numConstants → Fin (ReadKTreeSkeleton.gate .add l r).numConstants :=
        fun j ↦ ⟨2 + j.1, by simp only [numConstants_gate]; omega⟩
      let er : Fin r.numConstants → Fin (ReadKTreeSkeleton.gate .add l r).numConstants :=
        fun j ↦ ⟨2 + l.numConstants + j.1, by simp only [numConstants_gate]; omega⟩
      .add (.mul (.var ⟨0, by simp only [numConstants_gate]; omega⟩)
          (.add ((l.compileEval a).reindex el) ((r.compileEval a).reindex er)))
        (.var ⟨1, by simp only [numConstants_gate]; omega⟩)
  | .gate .mul l r =>
      let el : Fin l.numConstants → Fin (ReadKTreeSkeleton.gate .mul l r).numConstants :=
        fun j ↦ ⟨2 + j.1, by simp only [numConstants_gate]; omega⟩
      let er : Fin r.numConstants → Fin (ReadKTreeSkeleton.gate .mul l r).numConstants :=
        fun j ↦ ⟨2 + l.numConstants + j.1, by simp only [numConstants_gate]; omega⟩
      .add (.mul (.var ⟨0, by simp only [numConstants_gate]; omega⟩)
          (.mul ((l.compileEval a).reindex el) ((r.compileEval a).reindex er)))
        (.var ⟨1, by simp only [numConstants_gate]; omega⟩)

private lemma ReadKTreeSkeleton.eval_compileEval {F : Type u} [Field F] {n : ℕ}
    (a : Fin n → F) (s : ReadKTreeSkeleton n) (c : Fin s.numConstants → F) :
    (s.compileEval a).eval c = MvPolynomial.eval a (s.instantiate c).evalPoly := by
  induction s with
  | leaf i =>
    simp only [compileEval, instantiate_leaf, ReadKTree.evalPoly_leaf, AlgExpr.eval_add,
      AlgExpr.eval_mul, AlgExpr.eval_var, AlgExpr.eval_const, map_add, map_mul, eval_C, eval_X]
  | gate op l r ihl ihr =>
    cases op with
    | add =>
      simp only [compileEval, instantiate_gate, ReadKTree.evalPoly_gate_add,
        AlgExpr.eval_add, AlgExpr.eval_mul, AlgExpr.eval_var, AlgExpr.eval_reindex,
        map_add, map_mul, eval_C]
      rw [ihl, ihr]
      rfl
    | mul =>
      simp only [compileEval, instantiate_gate, ReadKTree.evalPoly_gate_mul,
        AlgExpr.eval_add, AlgExpr.eval_mul, AlgExpr.eval_var, AlgExpr.eval_reindex,
        map_add, map_mul, eval_C]
      rw [ihl, ihr]
      rfl

private lemma ReadKTreeSkeleton.opCount_compileEval_le {F : Type u} {n : ℕ}
    (a : Fin n → F) (s : ReadKTreeSkeleton n) :
    (s.compileEval a).opCount ≤ 3 * s.nodeCount := by
  induction s with
  | leaf _ => simp [compileEval, nodeCount]
  | gate op l r ihl ihr =>
    cases op <;>
      simp only [compileEval, AlgExpr.opCount_add, AlgExpr.opCount_mul, AlgExpr.opCount_var,
        AlgExpr.opCount_reindex, nodeCount] <;> omega

/-- Compile evaluating `(S.instantiate ·).evalPoly` at `a : Fin n → F` into an `AlgExpr`. -/
private def ReadKSkeleton.compileEval {F : Type u} {n : ℕ} (a : Fin n → F) :
    (S : ReadKSkeleton n) → AlgExpr F S.numConstants
  | .const => .var ⟨0, by simp⟩
  | .tree s => s.compileEval a

private lemma ReadKSkeleton.eval_compileEval {F : Type u} [Field F] {n : ℕ}
    (a : Fin n → F) (S : ReadKSkeleton n) (c : Fin S.numConstants → F) :
    (S.compileEval a).eval c = MvPolynomial.eval a (S.instantiate c).evalPoly := by
  cases S with
  | const =>
    simp only [compileEval, ReadKSkeleton.instantiate_const, ReadKFormula.evalPoly_const,
      AlgExpr.eval_var, eval_C]
  | tree s => exact s.eval_compileEval a c

private lemma ReadKSkeleton.opCount_compileEval_le {F : Type u} {n k : ℕ}
    (a : Fin n → F) {S : ReadKSkeleton n} (hk : S.IsReadK k) :
    (S.compileEval a).opCount ≤ 6 * n * k := by
  cases S with
  | const =>
    simp only [compileEval, AlgExpr.opCount_var]
    exact Nat.zero_le _
  | tree s =>
    have hsum : s.leafCount ≤ n * k := by
      rw [← s.sum_readCount]
      calc ∑ i : Fin n, s.readCount i
          ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ ↦ ReadKSkeleton.isReadK_tree_iff.mp hk i
        _ = n * k := by simp
    have hnc := s.nodeCount_add_one
    have hoc := s.opCount_compileEval_le a
    have h6 : 6 * s.leafCount ≤ 6 * n * k := by linarith
    change (s.compileEval a).opCount ≤ 6 * n * k
    omega

/-- Chain a list of test points into a linear `AlgDecisionTree` checking whether every point
evaluates to zero. -/
private def testPointsTree {F : Type u} {n : ℕ} (S : ReadKSkeleton n) :
    List (Fin n → F) → AlgDecisionTree F S.numConstants Bool
  | [] => .leaf true
  | a :: as => .branch (S.compileEval a) (testPointsTree S as) (.leaf false)

private lemma eval_testPointsTree {F : Type u} [Field F] {n : ℕ} (S : ReadKSkeleton n)
    (pts : List (Fin n → F)) (c : Fin S.numConstants → F) :
    (testPointsTree S pts).eval c =
      by classical
         exact decide (∀ a ∈ pts, MvPolynomial.eval a (S.instantiate c).evalPoly = 0) := by
  classical
  induction pts with
  | nil => simp [testPointsTree]
  | cons a as ih =>
    simp only [testPointsTree, AlgDecisionTree.eval_branch, AlgDecisionTree.eval_leaf,
      S.eval_compileEval, List.mem_cons, forall_eq_or_imp]
    by_cases ha : MvPolynomial.eval a (S.instantiate c).evalPoly = 0
    · simp [ha, ih]
    · simp [ha]

private lemma depth_testPointsTree_le {F : Type u} {n k : ℕ} {S : ReadKSkeleton n}
    (hk : S.IsReadK k) (pts : List (Fin n → F)) :
    (testPointsTree S pts).depth ≤ pts.length * (6 * n * k + 1) := by
  induction pts with
  | nil => simp [testPointsTree]
  | cons a as ih =>
    simp only [testPointsTree, AlgDecisionTree.depth_branch, AlgDecisionTree.depth_leaf,
      List.length_cons, max_eq_left (Nat.zero_le _)]
    have hoc := S.opCount_compileEval_le a hk
    nlinarith

/-- **Polynomial-Depth Non-Uniform Algebraic Decision Tree for Multilinear Read-`k` PIT**
(Heintz–Schnorr): for every field `F`, all `n, k ≥ 1` with `2 * n - 1 < ENat.card F`, and every
syntactically multilinear read-`k` formula skeleton `S`, there exists an algebraic decision tree
`T` over `F` deciding whether `S.instantiate c` computes the zero polynomial with worst-case depth
at most `1008 * n ^ 4 * k ^ 4`. -/
theorem exists_multilinearReadK_algDecisionTree_poly (F : Type u) [Field F] (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hF : ((2 * n - 1 : ℕ) : ℕ∞) < ENat.card F)
    (S : ReadKSkeleton n) (hSk : S.IsReadK k) (hSm : S.IsSyntacticallyMultilinear) :
    ∃ T : AlgDecisionTree F S.numConstants Bool,
      (∀ c, T.eval c = by classical exact decide ((S.instantiate c).evalPoly = 0)) ∧
        T.depth ≤ 1008 * n ^ 4 * k ^ 4 := by
  classical
  have hmem_inst : ∀ c : Fin S.numConstants → F,
      (S.instantiate c).evalPoly ∈ multilinearReadKClass F n k := by
    intro c
    rw [mem_multilinearReadKClass_iff]
    refine ⟨S.instantiate c, ?_, ?_, rfl⟩
    · rw [ReadKFormula.isReadK_iff]
      cases S with
      | const => intro i; simp
      | tree s =>
        intro i
        have hrc : ∀ (t : ReadKTreeSkeleton n) (d : Fin t.numConstants → F),
            (t.instantiate d).readCount i = t.readCount i := by
          intro t
          induction t with
          | leaf _ => intro _; rfl
          | gate _ l r ihl ihr => intro d; simp [ihl, ihr]
        let c' : Fin s.numConstants → F := c
        rw [ReadKSkeleton.instantiate_tree, ReadKFormula.readCount_tree]
        exact (hrc s c').le.trans (ReadKSkeleton.isReadK_tree_iff.mp hSk i)
    · cases S with
      | const => exact ReadKFormula.isSyntacticallyMultilinear_const _
      | tree s =>
        have hlv : ∀ (t : ReadKTreeSkeleton n) (d : Fin t.numConstants → F),
            (t.instantiate d).leafVars = t.leafVars := by
          intro t
          induction t with
          | leaf _ => intro _; rfl
          | gate _ l r ihl ihr => intro d; simp [ihl, ihr]
        have hml : ∀ (t : ReadKTreeSkeleton n) (d : Fin t.numConstants → F),
            t.IsSyntacticallyMultilinear → (t.instantiate d).IsSyntacticallyMultilinear := by
          intro t
          induction t with
          | leaf i =>
            intro d _
            exact ReadKTree.isSyntacticallyMultilinear_leaf i _ _
          | gate op l r ihl ihr =>
            intro d h
            cases op with
            | add =>
              rw [ReadKTreeSkeleton.isSyntacticallyMultilinear_gate_add] at h
              rw [ReadKTreeSkeleton.instantiate_gate,
                ReadKTree.isSyntacticallyMultilinear_gate_add]
              exact ⟨ihl _ h.1, ihr _ h.2⟩
            | mul =>
              rw [ReadKTreeSkeleton.isSyntacticallyMultilinear_gate_mul] at h
              rw [ReadKTreeSkeleton.instantiate_gate,
                ReadKTree.isSyntacticallyMultilinear_gate_mul]
              refine ⟨?_, ihl _ h.2.1, ihr _ h.2.2⟩
              rw [hlv, hlv]; exact h.1
        rw [ReadKSkeleton.instantiate_tree, ReadKFormula.isSyntacticallyMultilinear_tree_iff]
        exact hml s c (ReadKSkeleton.isSyntacticallyMultilinear_tree_iff.mp hSm)
  have htree_spec : ∀ H : Finset (Fin n → F), IsHittingSet H (multilinearReadKClass F n k) →
      ∀ c : Fin S.numConstants → F,
        (testPointsTree S H.toList).eval c = decide ((S.instantiate c).evalPoly = 0) := by
    intro H hH c
    rw [eval_testPointsTree]
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · intro hall
      by_contra hne
      obtain ⟨a, ha, ha_ne⟩ := hH _ (hmem_inst c) hne
      exact ha_ne (hall a (Finset.mem_toList.mpr ha))
    · intro h0 a _
      rw [h0, map_zero]
  obtain ⟨H, hH, hHcard⟩ := exists_multilinearReadK_hittingSet_poly F n k hn hk hF
  refine ⟨testPointsTree S H.toList, htree_spec H hH, ?_⟩
  have h1 := depth_testPointsTree_le hSk H.toList
  rw [Finset.length_toList] at h1
  have h2 : 6 * n * k + 1 ≤ 7 * n * k := by nlinarith
  calc (testPointsTree S H.toList).depth
      ≤ H.card * (6 * n * k + 1) := h1
    _ ≤ (144 * n ^ 3 * k ^ 3) * (7 * n * k) := Nat.mul_le_mul hHcard h2
    _ = 1008 * n ^ 4 * k ^ 4 := by ring

/-- **Non-Uniform White-Box Multilinear Read-`k` PIT Corollary** (Heintz–Schnorr):
weakened corollary of `exists_multilinearReadK_algDecisionTree_poly` matching the asymptotic bound
shape of Anderson–van Melkebeek–Volkovich. This is a purely non-uniform algebraic decision tree
bound deduced from Heintz–Schnorr (whereas Anderson–van Melkebeek–Volkovich construct a uniform
deterministic PIT algorithm). -/
theorem anderson_vanMelkebeek_volkovich_readK_whiteBox_pit :
    ∃ C₀ C₁ : ℕ, ∀ (F : Type u) [Field F] (n k : ℕ),
      1 ≤ n → 1 ≤ k → ((n ^ 2 : ℕ) : ℕ∞) < ENat.card F →
      ∀ (S : ReadKSkeleton n), S.IsReadK k → S.IsSyntacticallyMultilinear →
      ∃ T : AlgDecisionTree F S.numConstants Bool,
        (∀ c, T.eval c = by classical exact decide ((S.instantiate c).evalPoly = 0)) ∧
          T.depth ≤ (n + 1) ^ (C₀ * k ^ (C₁ * k)) := by
  refine ⟨18, 1, fun F _ n k hn hk hF S hSk hSm ↦ ?_⟩
  have h2n_lt : ((2 * n - 1 : ℕ) : ℕ∞) < ENat.card F :=
    lt_of_le_of_lt (by exact_mod_cast two_mul_sub_one_le_sq n) hF
  obtain ⟨T, hTeval, hTdepth⟩ :=
    exists_multilinearReadK_algDecisionTree_poly F n k hn hk h2n_lt S hSk hSm
  refine ⟨T, hTeval, hTdepth.trans ?_⟩
  have hbase : 2 ≤ n + 1 := by omega
  have h1008 : 1008 ≤ (n + 1) ^ 10 := by
    calc 1008 ≤ 2 ^ 10 := by omega
      _ ≤ (n + 1) ^ 10 := Nat.pow_le_pow_left hbase 10
  have hn4 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ n) 4
  have hk4 : k ^ 4 ≤ (n + 1) ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left (nat_le_two_pow k) 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ (n + 1) ^ (4 * k) := Nat.pow_le_pow_left hbase (4 * k)
  have hk_le : k ≤ k ^ (1 * k) := by
    simpa using Nat.le_self_pow (Nat.ne_of_gt hk) k
  have hexp : 14 + 4 * k ≤ 18 * k ^ (1 * k) := by
    have h1 : 14 + 4 * k ≤ 18 * k := by omega
    exact h1.trans (Nat.mul_le_mul_left 18 hk_le)
  calc 1008 * n ^ 4 * k ^ 4
      ≤ (n + 1) ^ 10 * (n + 1) ^ 4 * (n + 1) ^ (4 * k) := by gcongr
    _ = (n + 1) ^ (14 + 4 * k) := by ring
    _ ≤ (n + 1) ^ (18 * k ^ (1 * k)) := Nat.pow_le_pow_right (by omega) hexp

end ReadKPIT

end PaperLib.ArithmeticCircuit
