/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.RootBound
public import PaperLib.Combinatorics.SpectralGraph.EdgeSigning

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Godsil–Gutman Expected Signed Characteristic Polynomial Identity

This module proves Godsil–Gutman's identity expressing the sum and uniform expectation of signed
adjacency characteristic polynomials `(G.signingAdjMatrix σ ℝ).charpoly` over all `2^|E(G)|` edge
signings `σ : EdgeSigning G` in terms of the matching polynomial `G.matchingPoly`, under standard
Lean axioms.

## Main declarations

- `SimpleGraph.sum_charpoly_signingAdjMatrix_eq_two_pow_mul_matchingPoly`,
  `SimpleGraph.avg_charpoly_signingAdjMatrix_eq_matchingPoly`.
-/

public section

open scoped Finset Matrix

/-! ### 2. Godsil–Gutman Expected Signed Characteristic Polynomial Identity -/

namespace SimpleGraph

section GodsilGutman

private def swap01Matrix (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

private lemma charmatrix_add_smul_swap01_apply {m : ℕ}
    (A₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (h01 : A₀ 0 1 = 0) (h10 : A₀ 1 0 = 0)
    (t : ℝ) (i j : Fin (m + 2)) :
    (A₀ + t • swap01Matrix m).charmatrix i j =
      if i = 0 ∧ j = 1 then -Polynomial.C t
      else if i = 1 ∧ j = 0 then -Polynomial.C t
      else A₀.charmatrix i j := by
  have h01_ne : (0 : Fin (m + 2)) ≠ 1 := ne_of_apply_ne Fin.val (by simp)
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ (i = 0 ∧ i = 1) := fun h ↦ h01_ne (h.1.symm.trans h.2)
    have h2 : ¬ (i = 1 ∧ i = 0) := fun h ↦ h01_ne (h.2.symm.trans h.1)
    simp [Matrix.charmatrix_apply_eq, swap01Matrix, h1, h2]
  · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hij,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, swap01Matrix, Matrix.of_apply]
    by_cases h01' : i = 0 ∧ j = 1
    · rcases h01' with ⟨rfl, rfl⟩
      simp [h01]
    · by_cases h10' : i = 1 ∧ j = 0
      · rcases h10' with ⟨rfl, rfl⟩
        simp [h10, h01_ne.symm]
      · simp [h01', h10']

private lemma succAbove_one_succ {m : ℕ} (a : Fin m) :
    (1 : Fin (m + 2)).succAbove a.succ = a.succ.succ :=
  Fin.succAbove_of_le_castSucc (1 : Fin (m + 2)) a.succ (by change 1 ≤ a.1 + 1; omega)

private lemma succAbove_succ_succ_zero {m : ℕ} (j : Fin m) :
    j.succ.succ.succAbove 0 = 0 :=
  Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])

private lemma succAbove_succ_ne_zero {m : ℕ} (j : Fin (m + 1)) (l : Fin m) :
    j.succ.succAbove l.succ ≠ 0 := by
  intro h
  have h0 : j.succ.succAbove 0 = 0 :=
    Fin.succAbove_of_castSucc_lt j.succ 0 (by simp [Fin.lt_def])
  rw [← h0] at h
  exact Fin.succ_ne_zero l (Fin.succAbove_right_injective h)

private lemma exists_linear_charpoly_add_smul_swap01 {m : ℕ}
    (A₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (h01 : A₀ 0 1 = 0) (h10 : A₀ 1 0 = 0) :
    ∃ L : Polynomial ℝ, ∀ t : ℝ,
      (A₀ + t • swap01Matrix m).charpoly =
        A₀.charpoly + Polynomial.C t * L -
          Polynomial.C (t ^ 2) *
            (A₀.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).charpoly := by
  have h01_ne : (0 : Fin (m + 2)) ≠ 1 := ne_of_apply_ne Fin.val (by simp)
  let D : Fin (m + 1) → Fin (m + 1) → Polynomial ℝ := fun j l ↦
    ((A₀.charmatrix.submatrix Fin.succ j.succ.succAbove).submatrix Fin.succ l.succAbove).det
  have hD_indep : ∀ (t : ℝ) (j l : Fin (m + 1)),
      ((((A₀ + t • swap01Matrix m).charmatrix.submatrix Fin.succ j.succ.succAbove).submatrix
        Fin.succ l.succAbove)).det = D j l := by
    intro t j l; congr 1; ext a b
    simp only [Matrix.submatrix_apply, charmatrix_add_smul_swap01_apply A₀ h01 h10]
    have ha0 : a.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have ha1 : a.succ.succ ≠ (1 : Fin (m + 2)) := ne_of_apply_ne Fin.val (by simp)
    simp [ha0, ha1]
  have hD00 : D 0 0 =
      (A₀.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).charpoly := by
    dsimp [D]; rw [Matrix.charpoly]; congr 1; ext a b
    simp only [Matrix.submatrix_apply, Function.comp_apply, succAbove_one_succ,
      Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.succ_inj]
  let K₀ : Polynomial ℝ := A₀.charmatrix 0 0 * (A₀.charmatrix.submatrix Fin.succ Fin.succ).det
  let K₁ : Polynomial ℝ := ∑ j : Fin m, ∑ l : Fin m,
    (-1 : Polynomial ℝ) ^ (j.succ.succ : ℕ) * A₀.charmatrix 0 j.succ.succ *
      ((-1 : Polynomial ℝ) ^ (l.succ : ℕ) *
        A₀.charmatrix 1 (j.succ.succ.succAbove l.succ) * D j.succ l.succ)
  let K := K₀ + K₁
  let L₁ : Polynomial ℝ := ∑ l : Fin m, (-1 : Polynomial ℝ) ^ (l.succ : ℕ) *
    A₀.charmatrix 1 ((1 : Fin (m + 2)).succAbove l.succ) * D 0 l.succ
  let L₂ : Polynomial ℝ := ∑ j : Fin m,
    (-1 : Polynomial ℝ) ^ (j.succ.succ : ℕ) * A₀.charmatrix 0 j.succ.succ * (-D j.succ 0)
  let L := L₁ + L₂
  have hform : ∀ t : ℝ, (A₀ + t • swap01Matrix m).charpoly =
      K + Polynomial.C t * L - Polynomial.C (t ^ 2) * D 0 0 := by
    intro t
    let M := (A₀ + t • swap01Matrix m).charmatrix
    have hD_M : ∀ j l : Fin (m + 1),
        ((M.submatrix Fin.succ j.succ.succAbove).submatrix Fin.succ l.succAbove).det = D j l :=
      fun j l ↦ hD_indep t j l
    have hM00 : M 0 0 = A₀.charmatrix 0 0 := by
      dsimp [M]; rw [charmatrix_add_smul_swap01_apply A₀ h01 h10]; simp [h01_ne]
    have hM01 : M 0 1 = -Polynomial.C t := by
      dsimp [M]; rw [charmatrix_add_smul_swap01_apply A₀ h01 h10]; simp
    have hM0s : ∀ j : Fin m, M 0 j.succ.succ = A₀.charmatrix 0 j.succ.succ := fun j ↦ by
      have hj1 : j.succ.succ ≠ (1 : Fin (m + 2)) := ne_of_apply_ne Fin.val (by simp)
      dsimp [M]; rw [charmatrix_add_smul_swap01_apply A₀ h01 h10]; simp [hj1]
    have hM10 : M 1 0 = -Polynomial.C t := by
      dsimp [M]; rw [charmatrix_add_smul_swap01_apply A₀ h01 h10]; simp [h01_ne.symm]
    have hM1_ne : ∀ {k : Fin (m + 2)}, k ≠ 0 → M 1 k = A₀.charmatrix 1 k := fun {k} hk ↦ by
      dsimp [M]; rw [charmatrix_add_smul_swap01_apply A₀ h01 h10]; simp [hk, h01_ne.symm]
    have hsub0 : (M.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det =
        (A₀.charmatrix.submatrix Fin.succ Fin.succ).det := by
      congr 1; ext a b; simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      have ha0 : a.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero a
      have hb0 : b.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero b
      dsimp [M]; rw [charmatrix_add_smul_swap01_apply A₀ h01 h10]; simp [ha0, hb0]
    have hdet : M.det =
        K₀ + ∑ j : Fin (m + 1), (-1 : Polynomial ℝ) ^ (j.succ : ℕ) * M 0 j.succ *
          ((M.submatrix Fin.succ j.succ.succAbove).det) := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, hM00, hsub0]; rfl
    have hsub_det : ∀ j : Fin (m + 1),
        (M.submatrix Fin.succ j.succ.succAbove).det = M 1 (j.succ.succAbove 0) * D j 0 +
          ∑ l : Fin m, (-1 : Polynomial ℝ) ^ (l.succ : ℕ) *
            M 1 (j.succ.succAbove l.succ) * D j l.succ := by
      intro j; rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.val_zero, pow_zero, one_mul]
      rw [hD_M]; refine congrArg (_ + ·) (Finset.sum_congr rfl fun l _ ↦ ?_); rw [hD_M]
    rw [Matrix.charpoly]
    change M.det = K + Polynomial.C t * L - Polynomial.C (t ^ 2) * D 0 0
    rw [hdet, Fin.sum_univ_succ]; simp_rw [hsub_det]
    have h10_above : (1 : Fin (m + 2)).succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp)
    rw [Fin.succ_zero_eq_one, hM01, h10_above, hM10]
    simp_rw [succAbove_succ_succ_zero, hM0s, hM10]
    have h1_succ_ne : ∀ l : Fin m, (1 : Fin (m + 2)).succAbove l.succ ≠ 0 := fun l ↦ by
      rw [← Fin.succ_zero_eq_one]; exact succAbove_succ_ne_zero 0 l
    have hL1_term : ∑ l : Fin m, (-1 : Polynomial ℝ) ^ (1 : ℕ) * (-Polynomial.C t) *
        ((-1 : Polynomial ℝ) ^ (l.succ : ℕ) *
          M 1 ((1 : Fin (m + 2)).succAbove l.succ) * D 0 l.succ) = Polynomial.C t * L₁ := by
      dsimp [L₁]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hM1_ne (h1_succ_ne l)]; ring
    have hrest_term : (∑ j : Fin m,
        (-1 : Polynomial ℝ) ^ (j.succ.succ : ℕ) * A₀.charmatrix 0 j.succ.succ *
          ((-Polynomial.C t) * D j.succ 0 + ∑ l : Fin m, (-1 : Polynomial ℝ) ^ (l.succ : ℕ) *
            M 1 (j.succ.succ.succAbove l.succ) * D j.succ l.succ)) =
        Polynomial.C t * L₂ + K₁ := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · dsimp [L₂]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      · dsimp [K₁]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hM1_ne (succAbove_succ_ne_zero j.succ l)]
    have hlead : (-1 : Polynomial ℝ) ^ ((1 : Fin (m + 2)) : ℕ) * (-Polynomial.C t) *
        ((-Polynomial.C t) * D 0 0) = -Polynomial.C (t ^ 2) * D 0 0 := by
      rw [Fin.val_one, pow_one, Polynomial.C_pow]; ring
    have hsplit₀ : (-1 : Polynomial ℝ) ^ ((1 : Fin (m + 2)) : ℕ) * (-Polynomial.C t) *
        ((-Polynomial.C t) * D 0 0 + ∑ l : Fin m, (-1 : Polynomial ℝ) ^ (l.succ : ℕ) *
          M 1 ((1 : Fin (m + 2)).succAbove l.succ) * D 0 l.succ) =
        -Polynomial.C (t ^ 2) * D 0 0 + Polynomial.C t * L₁ := by
      rw [mul_add, hlead, Finset.mul_sum]
      exact congrArg (_ + ·) (by simpa only [Fin.val_one] using hL1_term)
    rw [hsplit₀, hrest_term]; dsimp [K, L]; ring
  have hK : A₀.charpoly = K := by
    have h0 := hform 0
    simp only [zero_smul, add_zero, Polynomial.C_0, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero] at h0
    exact h0
  refine ⟨L, fun t ↦ ?_⟩; rw [hform t, ← hK, hD00]

private noncomputable def finAddTwoEquiv {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) :
    Fin (Fintype.card {w : V | w ≠ u ∧ w ≠ v} + 2) ≃ V :=
  let W := {w : V | w ≠ u ∧ w ≠ v}
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  { toFun := Fin.cases u (Fin.cases v fun k ↦ (eW.symm k).1)
    invFun := fun x ↦
      if hxu : x = u then 0
      else if hxv : x = v then 1
      else (eW ⟨x, hxu, hxv⟩).succ.succ
    left_inv := fun i ↦ by
      refine Fin.cases ?_ (Fin.cases ?_ fun k ↦ ?_) i
      · simp
      · change (if hxu : v = u then 0 else if hxv : v = v then 1 else _) = 1
        simp [huv.symm]
      · have hk := (eW.symm k).2
        change (if hxu : (eW.symm k).1 = u then 0
          else if hxv : (eW.symm k).1 = v then 1 else _) = k.succ.succ
        simp [hk.1, hk.2]
    right_inv := fun x ↦ by
      by_cases hxu : x = u
      · simp [hxu]
      · by_cases hxv : x = v
        · subst hxv
          simp [huv.symm]
          rfl
        · simp [hxu, hxv] }

private lemma finAddTwoEquiv_sym2_eq_iff {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) (i j : Fin (Fintype.card {w : V | w ≠ u ∧ w ≠ v} + 2)) :
    s(finAddTwoEquiv huv i, finAddTwoEquiv huv j) = s(u, v) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  have h0 : finAddTwoEquiv huv 0 = u := rfl
  have h1 : finAddTwoEquiv huv 1 = v := rfl
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · left
      exact ⟨(finAddTwoEquiv huv).injective (hi.trans h0.symm),
        (finAddTwoEquiv huv).injective (hj.trans h1.symm)⟩
    · right
      exact ⟨(finAddTwoEquiv huv).injective (hi.trans h1.symm),
        (finAddTwoEquiv huv).injective (hj.trans h0.symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩

private def insertEdgeSigning {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (b : Bool) (σ' : EdgeSigning (G.deleteEdges {s(u, v)})) :
    EdgeSigning G where
  toFun e := if e = s(u, v) then (if b then 1 else -1) else σ' e
  mem_pm_one := fun e he ↦ by
    by_cases h : e = s(u, v)
    · cases b <;> simp [h]
    · simp only [h, ↓reduceIte]
      exact σ'.apply_mem_pm_one (by simp [edgeSet_deleteEdges, he, h])
  eq_zero_of_notMem := fun e he ↦ by
    have hne : e ≠ s(u, v) := fun h ↦ he (h ▸ G.mem_edgeSet.mpr huv)
    simp only [hne, ↓reduceIte]
    exact σ'.apply_of_notMem (by simp [edgeSet_deleteEdges, he])

private lemma insertEdgeSigning_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (b : Bool) (σ' : EdgeSigning (G.deleteEdges {s(u, v)})) (e : Sym2 V) :
    insertEdgeSigning huv b σ' e = if e = s(u, v) then (if b then 1 else -1) else σ' e :=
  rfl

private def deleteEdgeSigning {V : Type*} [DecidableEq V] {G : SimpleGraph V} (u v : V)
    (σ : EdgeSigning G) : EdgeSigning (G.deleteEdges {s(u, v)}) where
  toFun e := if e = s(u, v) then 0 else σ e
  mem_pm_one := fun e he ↦ by
    simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he
    simp only [he.2, ↓reduceIte]
    exact σ.apply_mem_pm_one he.1
  eq_zero_of_notMem := fun e he ↦ by
    by_cases h : e = s(u, v)
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact σ.apply_of_notMem (fun hm ↦ he (by simp [edgeSet_deleteEdges, hm, h]))

private lemma deleteEdgeSigning_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V} (u v : V)
    (σ : EdgeSigning G) (e : Sym2 V) :
    deleteEdgeSigning u v σ e = if e = s(u, v) then 0 else σ e :=
  rfl

private noncomputable def edgeSigningDeleteEquiv {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) :
    EdgeSigning G ≃ Bool × EdgeSigning (G.deleteEdges {s(u, v)}) where
  toFun σ := (@decide (σ s(u, v) = 1) (Classical.propDecidable _), deleteEdgeSigning u v σ)
  invFun p := insertEdgeSigning huv p.1 p.2
  left_inv σ := EdgeSigning.ext_edgeSet fun e _ ↦ by
    rw [insertEdgeSigning_apply]
    by_cases h : e = s(u, v)
    · subst h
      simp only [↓reduceIte]
      rcases σ.apply_adj_pm_one huv with hs | hs <;> simp [hs]
    · simp [h, deleteEdgeSigning_apply]
  right_inv p := by
    rcases p with ⟨b, σ'⟩
    refine Prod.ext ?_ (EdgeSigning.ext_edgeSet fun e he ↦ ?_)
    · dsimp only
      rw [insertEdgeSigning_apply]
      cases b <;> simp
    · simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he
      dsimp only
      rw [deleteEdgeSigning_apply, insertEdgeSigning_apply]
      simp [he.2]

private noncomputable def restrictEdgeSigningDelete {V : Type*} {G : SimpleGraph V} {u v : V}
    (σ' : EdgeSigning (G.deleteEdges {s(u, v)})) :
    EdgeSigning (G.induce {w : V | w ≠ u ∧ w ≠ v}) where
  toFun e := @ite _ (e ∈ (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeSet)
    (Classical.propDecidable _) (σ' (e.map Subtype.val)) 0
  mem_pm_one := fun e he ↦ by
    simp only [he, ↓reduceIte]
    refine σ'.apply_mem_pm_one ?_
    induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨he, fun h ↦ ?_⟩
      have ha : a.1 ∈ s(u, v) := h ▸ Sym2.mem_mk_left a.1 b.1
      rcases Sym2.mem_iff.mp ha with hau | hav
      · exact a.2.1 hau
      · exact a.2.2 hav
  eq_zero_of_notMem := fun _ he ↦ by simp only [he, ↓reduceIte]

private lemma restrictEdgeSigningDelete_apply {V : Type*} {G : SimpleGraph V} {u v : V}
    (σ' : EdgeSigning (G.deleteEdges {s(u, v)})) (e : Sym2 {w : V | w ≠ u ∧ w ≠ v}) :
    restrictEdgeSigningDelete σ' e =
      @ite _ (e ∈ (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeSet)
        (Classical.propDecidable _) (σ' (e.map Subtype.val)) 0 :=
  rfl

private noncomputable def edgeFinsetEmbeddingDelete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj]
    [DecidableRel (G.induce {w : V | w ≠ u ∧ w ≠ v}).Adj] :
    (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeFinset ↪ (G.deleteEdges {s(u, v)}).edgeFinset where
  toFun e := ⟨e.1.map Subtype.val, by
    rw [(G.deleteEdges {s(u, v)}).mem_edgeFinset]
    have he : e.1 ∈ (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeSet :=
      (G.induce {w : V | w ≠ u ∧ w ≠ v}).mem_edgeFinset.mp e.2
    revert he
    induction e.1 using Sym2.ind with | _ a b =>
      intro he
      simp only [Sym2.map_mk, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨he, fun h ↦ ?_⟩
      have ha : a.1 ∈ s(u, v) := h ▸ Sym2.mem_mk_left a.1 b.1
      rcases Sym2.mem_iff.mp ha with hau | hav
      · exact a.2.1 hau
      · exact a.2.2 hav⟩
  inj' e₁ e₂ h := Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))

private lemma sum_restrictEdgeSigningDelete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V}
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj]
    [DecidableRel (G.induce {w : V | w ≠ u ∧ w ≠ v}).Adj]
    {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : EdgeSigning (G.induce {w : V | w ≠ u ∧ w ≠ v}) → M) :
    ∑ σ' : EdgeSigning (G.deleteEdges {s(u, v)}), f (restrictEdgeSigningDelete σ') =
      ((2 : ℝ) ^ ((G.deleteEdges {s(u, v)}).edgeFinset.card -
        (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeFinset.card)) •
        ∑ τ : EdgeSigning (G.induce {w : V | w ≠ u ∧ w ≠ v}), f τ := by
  classical
  let G' := G.deleteEdges {s(u, v)}
  let GW := G.induce {w : V | w ≠ u ∧ w ≠ v}
  let emb := edgeFinsetEmbeddingDelete G u v
  let S : Finset G'.edgeFinset := Finset.univ.map emb
  let eSub : G'.edgeFinset ≃ GW.edgeFinset ⊕ ↥(Finset.univ \ S) :=
    { toFun := fun e ↦
        if h : e ∈ S then Sum.inl (Finset.mem_map.mp h).choose
        else Sum.inr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩
      invFun := fun
        | Sum.inl x => emb x
        | Sum.inr y => y.1
      left_inv := fun e ↦ by
        by_cases h : e ∈ S
        · simp only [h, ↓reduceDIte]; exact (Finset.mem_map.mp h).choose_spec.2
        · simp [h]
      right_inv := fun
        | Sum.inl x => by
          have hx : emb x ∈ S := Finset.mem_map_of_mem emb (Finset.mem_univ x)
          simp only [hx, ↓reduceDIte]
          exact congrArg Sum.inl (emb.injective (Finset.mem_map.mp hx).choose_spec.2)
        | Sum.inr y => by
          have hy : y.1 ∉ S := (Finset.mem_sdiff.mp y.2).2
          simp only [hy, ↓reduceDIte] }
  let eBoolG' : EdgeSigning G' ≃ (G'.edgeFinset → Bool) :=
    (EdgeSigning.edgeSigningEquivFunBool G').trans
      (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ G'.mem_edgeFinset.symm) (Equiv.refl Bool))
  let eBoolGW : EdgeSigning GW ≃ (GW.edgeFinset → Bool) :=
    (EdgeSigning.edgeSigningEquivFunBool GW).trans
      (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ GW.mem_edgeFinset.symm) (Equiv.refl Bool))
  let eProd : (G'.edgeFinset → Bool) ≃ (GW.edgeFinset → Bool) × (↥(Finset.univ \ S) → Bool) :=
    (Equiv.arrowCongr eSub (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow GW.edgeFinset ↥(Finset.univ \ S) Bool)
  let eqv : EdgeSigning G' ≃ EdgeSigning GW × (↥(Finset.univ \ S) → Bool) :=
    eBoolG'.trans (eProd.trans (Equiv.prodCongr eBoolGW.symm (Equiv.refl _)))
  have hfirst : ∀ σ' : EdgeSigning G', (eqv σ').1 = restrictEdgeSigningDelete σ' := fun σ' ↦ by
    refine EdgeSigning.ext_edgeSet fun e he ↦ ?_
    have hdec : (eqv σ').1 e = 1 ↔ restrictEdgeSigningDelete σ' e = 1 := by
      let x : GW.edgeFinset := ⟨e, GW.mem_edgeFinset.mpr he⟩
      have hb : eBoolGW (eqv σ').1 x =
          @decide (σ' (e.map Subtype.val) = 1) (Classical.propDecidable _) := by
        have happ := congrFun (eBoolGW.apply_symm_apply ((eProd (eBoolG' σ')).1)) x
        rw [show (eqv σ').1 = eBoolGW.symm ((eProd (eBoolG' σ')).1) from rfl, happ]
        have hsymm : eSub.symm (Sum.inl x) = emb x := rfl
        dsimp only [eProd, Equiv.trans_apply]
        change (eSub.arrowCongr (Equiv.refl Bool)) (eBoolG' σ') (Sum.inl x) = _
        rw [Equiv.arrowCongr_apply]
        simp only [Function.comp_apply, Equiv.refl_apply, hsymm]
        rfl
      have h1 : @decide ((eqv σ').1 e = 1) (Classical.propDecidable _) =
          @decide (σ' (e.map Subtype.val) = 1) (Classical.propDecidable _) := by
        have heq : eBoolGW (eqv σ').1 x =
            @decide ((eqv σ').1 e = 1) (Classical.propDecidable _) := rfl
        rw [← heq, hb]
      have h2 : ((eqv σ').1 e = 1) ↔ (σ' (e.map Subtype.val) = 1) := by
        have ht := congrArg (· = true) h1; simpa [decide_eq_true_eq] using ht
      rw [restrictEdgeSigningDelete_apply]
      split_ifs with hm
      · exact h2
      · exact absurd he hm
    rcases (eqv σ').1.apply_mem_pm_one he with h1 | h1 <;>
      rcases (restrictEdgeSigningDelete σ').apply_mem_pm_one he with h2 | h2
    · rw [h1, h2]
    · exact absurd (hdec.mp h1) (by omega)
    · exact absurd (hdec.mpr h2) (by omega)
    · rw [h1, h2]
  have hcard_rest : Fintype.card (↥(Finset.univ \ S) → Bool) =
      2 ^ (G'.edgeFinset.card - GW.edgeFinset.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_coe,
      Finset.card_map, Finset.card_univ, Fintype.card_coe]
  rw [Fintype.sum_equiv eqv _ (fun p ↦ f p.1) (fun σ' ↦ congrArg f (hfirst σ').symm),
    Fintype.sum_prod_type]
  dsimp only
  simp_rw [Finset.sum_const, Finset.card_univ, hcard_rest, ← Finset.smul_sum,
    ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast; rfl

private lemma sum_charpoly_signingAdjMatrix_aux :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
        ∑ σ : EdgeSigning G, (G.signingAdjMatrix σ ℝ).charpoly =
          Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) * G.matchingPoly := by
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ _ G _ hm; classical
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hemp : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hm
      have hbot : G = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]
        exact fun huv ↦ Finset.notMem_empty _ (hemp ▸ G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv))
      have hA0 : ∀ σ : EdgeSigning G, G.signingAdjMatrix σ ℝ = 0 := fun σ ↦ by
        ext u v; simp only [signingAdjMatrix_apply, Matrix.zero_apply]
        rw [σ.apply_of_notMem (fun h ↦ Finset.notMem_empty _ (hemp ▸ G.mem_edgeFinset.mpr h)),
          Int.cast_zero]
      have hcard : Fintype.card (EdgeSigning G) = 1 := by
        rw [card_edgeSigning, hemp, Finset.card_empty, pow_zero]
      simp_rw [hA0, Matrix.charpoly_zero]
      rw [Finset.sum_const, Finset.card_univ, hcard, one_smul, hemp, Finset.card_empty, pow_zero,
        map_one, one_mul, hbot, matchingPoly_bot]
    · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hm.symm ▸ hm_pos)
      have he₀_set : e₀ ∈ G.edgeSet := G.mem_edgeFinset.mp he₀
      have huv_ex : ∃ p : V × V, G.Adj p.1 p.2 ∧ s(p.1, p.2) = e₀ := by
        revert he₀_set; induction e₀ using Sym2.ind with | _ a b => exact fun h ↦ ⟨(a, b), h, rfl⟩
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := huv_ex
      have hne_uv : u ≠ v := huv.ne
      let G' := G.deleteEdges {s(u, v)}
      let W := {w : V | w ≠ u ∧ w ≠ v}
      let GW := G.induce W
      have hG'_fin : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext e; simp only [G'.mem_edgeFinset, G.mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
          Set.mem_singleton_iff, Finset.mem_erase, G']; tauto
      have hG'_card : G'.edgeFinset.card = m - 1 := by
        rw [hG'_fin, Finset.card_erase_of_mem he₀, hm]
      have hGW_le : GW.edgeFinset.card ≤ G'.edgeFinset.card := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
          (edgeFinsetEmbeddingDelete G u v) (edgeFinsetEmbeddingDelete G u v).injective
      have hih_G' := ih G'.edgeFinset.card (by rw [hG'_card]; omega) G' rfl
      have hih_GW := ih GW.edgeFinset.card (by omega) GW rfl
      let eV := finAddTwoEquiv hne_uv
      have heV0 : eV 0 = u := rfl
      have heV1 : eV 1 = v := rfl
      let eW : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
      have heV_succ : ∀ i : Fin (Fintype.card W), eV i.succ.succ = (eW i).1 := fun _ ↦ rfl
      have hnot_adj_uv : ¬ G'.Adj u v := by simp [G']
      have hstep : ∀ σ' : EdgeSigning G',
          (G.signingAdjMatrix (insertEdgeSigning huv true σ') ℝ).charpoly +
            (G.signingAdjMatrix (insertEdgeSigning huv false σ') ℝ).charpoly =
            Polynomial.C 2 * (G'.signingAdjMatrix σ' ℝ).charpoly -
              Polynomial.C 2 * (GW.signingAdjMatrix (restrictEdgeSigningDelete σ') ℝ).charpoly := by
        intro σ'
        let A₀ : Matrix (Fin (Fintype.card W + 2)) (Fin (Fintype.card W + 2)) ℝ :=
          (G'.signingAdjMatrix σ' ℝ).submatrix eV eV
        have h01 : A₀ 0 1 = 0 := by
          simp only [A₀, Matrix.submatrix_apply, heV0, heV1, signingAdjMatrix_apply]
          rw [σ'.apply_of_not_adj hnot_adj_uv, Int.cast_zero]
        have h10 : A₀ 1 0 = 0 := by
          simp only [A₀, Matrix.submatrix_apply, heV0, heV1, signingAdjMatrix_apply]
          rw [Sym2.eq_swap, σ'.apply_of_not_adj hnot_adj_uv, Int.cast_zero]
        obtain ⟨L, hL⟩ := exists_linear_charpoly_add_smul_swap01 A₀ h01 h10
        have hA_char : A₀.charpoly = (G'.signingAdjMatrix σ' ℝ).charpoly := by
          simpa only [A₀, Matrix.reindex_apply, Equiv.symm_symm] using
            Matrix.charpoly_reindex eV.symm (G'.signingAdjMatrix σ' ℝ)
        have hsub_char :
            (A₀.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).charpoly =
              (GW.signingAdjMatrix (restrictEdgeSigningDelete σ') ℝ).charpoly := by
          have hmat : A₀.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
              Matrix.reindex eW.symm eW.symm
                (GW.signingAdjMatrix (restrictEdgeSigningDelete σ') ℝ) := by
            ext i j
            simp only [Matrix.submatrix_apply, Function.comp_apply, A₀, Matrix.reindex_apply,
              Equiv.symm_symm, heV_succ, signingAdjMatrix_apply]
            rw [restrictEdgeSigningDelete_apply]
            by_cases hadj : GW.Adj (eW i) (eW j)
            · have hmem : s(eW i, eW j) ∈ GW.edgeSet := GW.mem_edgeSet.mpr hadj
              split_ifs with h
              · rfl
              · exact absurd hmem h
            · have hnmem : s(eW i, eW j) ∉ GW.edgeSet := fun h ↦ hadj (GW.mem_edgeSet.mp h)
              have hadj' : ¬ G'.Adj (eW i).1 (eW j).1 := fun h ↦
                hadj (by simp only [G', deleteEdges_adj, Set.mem_singleton_iff] at h; exact h.1)
              split_ifs with h
              · exact absurd h hnmem
              · simp [σ'.apply_of_not_adj hadj']
          rw [hmat, Matrix.charpoly_reindex]
        have hbranch : ∀ b : Bool,
            (G.signingAdjMatrix (insertEdgeSigning huv b σ') ℝ).charpoly =
              (A₀ + (if b then (1 : ℝ) else -1) • swap01Matrix (Fintype.card W)).charpoly := by
          intro b
          rw [← Matrix.charpoly_reindex eV.symm]
          congr 1; ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            signingAdjMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A₀,
            swap01Matrix, Matrix.of_apply]
          rw [insertEdgeSigning_apply]
          by_cases h01_ij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
          · have hs : s(eV i, eV j) = s(u, v) := (finAddTwoEquiv_sym2_eq_iff hne_uv i j).mpr h01_ij
            rw [hs, σ'.apply_of_not_adj hnot_adj_uv, Int.cast_zero]; simp [h01_ij]
          · have hs : s(eV i, eV j) ≠ s(u, v) :=
              fun h ↦ h01_ij ((finAddTwoEquiv_sym2_eq_iff hne_uv i j).mp h)
            simp [hs, h01_ij]
        have hplus := hbranch true
        have hminus := hbranch false
        simp only [↓reduceIte, Bool.false_eq_true] at hplus hminus
        rw [hplus, hminus, hL 1, hL (-1), hA_char, hsub_char]
        simp only [Polynomial.C_1, one_mul, one_pow, Polynomial.C_neg, neg_mul, neg_sq, map_ofNat]
        ring
      rw [Fintype.sum_equiv (edgeSigningDeleteEquiv huv) _ (fun p ↦
        (G.signingAdjMatrix (insertEdgeSigning huv p.1 p.2) ℝ).charpoly) (fun σ ↦
          congrArg (fun τ ↦ (G.signingAdjMatrix τ ℝ).charpoly)
            ((edgeSigningDeleteEquiv huv).left_inv σ).symm),
        Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      have hsum_step :
          (∑ x : EdgeSigning G',
            ((G.signingAdjMatrix (insertEdgeSigning huv true x) ℝ).charpoly +
              (G.signingAdjMatrix (insertEdgeSigning huv false x) ℝ).charpoly)) =
          ∑ x : EdgeSigning G',
            (Polynomial.C 2 * (G'.signingAdjMatrix x ℝ).charpoly -
              Polynomial.C 2 * (GW.signingAdjMatrix (restrictEdgeSigningDelete x) ℝ).charpoly) :=
        Finset.sum_congr rfl fun x _ ↦ hstep x
      have hsum_GW :
          (∑ x : EdgeSigning G', (GW.signingAdjMatrix (restrictEdgeSigningDelete x) ℝ).charpoly) =
          ((2 : ℝ) ^ (G'.edgeFinset.card - GW.edgeFinset.card)) •
            ∑ τ : EdgeSigning GW, (GW.signingAdjMatrix τ ℝ).charpoly :=
        sum_restrictEdgeSigningDelete G (fun τ ↦ (GW.signingAdjMatrix τ ℝ).charpoly)
      rw [hsum_step, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hih_G',
        hsum_GW, hih_GW, Polynomial.smul_eq_C_mul]
      have hpow₁ : (2 : ℝ) * (2 : ℝ) ^ G'.edgeFinset.card = (2 : ℝ) ^ G.edgeFinset.card := by
        rw [← pow_succ', hm, hG'_card, Nat.sub_add_cancel hm_pos]
      have hpow₂ : (2 : ℝ) * (2 : ℝ) ^ (G'.edgeFinset.card - GW.edgeFinset.card) *
          (2 : ℝ) ^ GW.edgeFinset.card = (2 : ℝ) ^ G.edgeFinset.card := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hGW_le, ← pow_succ', hm, hG'_card,
          Nat.sub_add_cancel hm_pos]
      calc Polynomial.C 2 * (Polynomial.C ((2 : ℝ) ^ G'.edgeFinset.card) * G'.matchingPoly) -
            Polynomial.C 2 * (Polynomial.C ((2 : ℝ) ^ (G'.edgeFinset.card - GW.edgeFinset.card)) *
              (Polynomial.C ((2 : ℝ) ^ GW.edgeFinset.card) * GW.matchingPoly))
          = Polynomial.C ((2 : ℝ) * (2 : ℝ) ^ G'.edgeFinset.card) * G'.matchingPoly -
            Polynomial.C ((2 : ℝ) * (2 : ℝ) ^ (G'.edgeFinset.card - GW.edgeFinset.card) *
              (2 : ℝ) ^ GW.edgeFinset.card) * GW.matchingPoly := by
            simp only [map_mul, map_ofNat]; ring
        _ = Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) * (G'.matchingPoly - GW.matchingPoly) := by
            rw [hpow₁, hpow₂]; ring
        _ = Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) * G.matchingPoly := by
            rw [G.matchingPoly_eq_deleteEdges_sub_induce huv]

end GodsilGutman

/-- **Godsil–Gutman Expected Signed Characteristic Polynomial Identity** (sum form):
for every finite simple graph `G`, summing `(G.signingAdjMatrix σ ℝ).charpoly` over all
`2 ^ #G.edgeFinset` edge signings `σ : EdgeSigning G` equals
`2 ^ #G.edgeFinset * G.matchingPoly`. -/
theorem sum_charpoly_signingAdjMatrix_eq_two_pow_mul_matchingPoly {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ σ : EdgeSigning G, (G.signingAdjMatrix σ ℝ).charpoly =
      Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) * G.matchingPoly :=
  sum_charpoly_signingAdjMatrix_aux G.edgeFinset.card G rfl

/-- **Godsil–Gutman Expected Signed Characteristic Polynomial Identity** (average form):
the uniform expectation of `(G.signingAdjMatrix σ ℝ).charpoly` over all `σ : EdgeSigning G`
equals `G.matchingPoly`. -/
theorem avg_charpoly_signingAdjMatrix_eq_matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((2 : ℝ)⁻¹ ^ G.edgeFinset.card) •
        ∑ σ : EdgeSigning G, (G.signingAdjMatrix σ ℝ).charpoly =
      G.matchingPoly := by
  rw [sum_charpoly_signingAdjMatrix_eq_two_pow_mul_matchingPoly, Polynomial.smul_eq_C_mul,
    ← mul_assoc, ← Polynomial.C_mul, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_pow, map_one, one_mul]

end SimpleGraph
