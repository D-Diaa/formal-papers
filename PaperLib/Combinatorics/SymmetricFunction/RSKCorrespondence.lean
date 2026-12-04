/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.Plactic
public import PaperLib.Probability.SpinGlassConformalKPZ.RobinsonSchensted
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.Combinatorics.Young.Schensted.Symmetry

/-!
# RSK Bridge, Cauchy Weight-Fiber Identity, and Transpose Symmetry

This module develops (under standard Lean axioms) the bridge between row-list semistandard Young
tableaux `ProbabilityTheory.SSYT` and `TauCeti.BoundedSSYT`, the Cauchy weight-fiber bijection for
the Robinson--Schensted--Knuth correspondence on nonnegative integer matrices, and full RSK
transpose symmetry under matrix transposition.

## Main definitions

- `PaperLib.Combinatorics.SymmetricFunction.SSYT.shapeBoundedSSYTEquiv`: canonical equivalence
  between `ProbabilityTheory.SSYT K N` of prescribed row-length shape `μ.rowLen` (when
  `μ.colLen 0 ≤ N`) and `TauCeti.BoundedSSYT K μ`, factored onto
  `List.tableauRowsEquivBoundedSSYT`.
- `PaperLib.Combinatorics.SymmetricFunction.SSYT.toPlactic`: row-reading embedding of a shaped
  `ProbabilityTheory.SSYT K N` into `FreeMonoid.Plactic (Fin K)`.
- `PaperLib.Combinatorics.SymmetricFunction.SSYT.toBoundedSSYT`: canonical conversion from
  `ProbabilityTheory.SSYT K N` to `TauCeti.BoundedSSYT K` on its row-length Young diagram.
- `PaperLib.Combinatorics.SymmetricFunction.rskPartitionFiberEquiv`: bijection between `M × N`
  nonnegative integer matrices of RSK partition shape `μ` and pairs of bounded SSYTs of shape `μ`.
- `PaperLib.Combinatorics.SymmetricFunction.rskEquivWeightEquiv`: bijection between `M × N`
  nonnegative integer matrices of total weight `n` and pairs of bounded SSYTs of common partition
  shape `μ ⊢ n`.

## Main results

- `PaperLib.Combinatorics.SymmetricFunction.SSYT.content_boundedSSYTEquiv_toPlactic`: content
  compatibility between `SSYT.shapeBoundedSSYTEquiv` and `FreeMonoid.Plactic.boundedSSYTEquiv`.
- `PaperLib.Combinatorics.SymmetricFunction.SSYT.toBoundedSSYT_weight`: weight preservation under
  `SSYT.toBoundedSSYT`.
- `PaperLib.Combinatorics.SymmetricFunction.rskEquiv_card_fiber_partition`,
  `PaperLib.Combinatorics.SymmetricFunction.rskEquiv_card_fiber_eq`: partition-fiber and
  enumerative Cauchy identities for the RSK correspondence.
- `PaperLib.Combinatorics.SymmetricFunction.rskEquiv_transpose`,
  `PaperLib.Combinatorics.SymmetricFunction.rskEquiv_transpose_square`: full row-by-row and
  square-matrix RSK transpose symmetry exchanging insertion and recording tableaux.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press
  (1995), `doi:10.1093/oso/9780198534891.001.0001`.
- W. Fulton, *Young Tableaux*, London Mathematical Society Student Texts 35, Cambridge University
  Press (1997), `doi:10.1017/CBO9780511626241`.
- R. P. Stanley (with an appendix by S. Fomin), *Enumerative Combinatorics*, Vol. 2, Cambridge
  University Press (1999), `doi:10.1017/CBO9780511609589`.
- C. De Concini, D. Eisenbud, and C. Procesi, *Young diagrams and determinantal varieties*,
  Inventiones Mathematicae 56 (1980), no. 2, 129--165, `doi:10.1007/BF01392548`.
- D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
-/

public section

namespace PaperLib.Combinatorics.SymmetricFunction

open ProbabilityTheory

/-! ### 1. SSYT Bridge -/

section SSYTBridge

private lemma sigma_cast_symm {α : Type*} {β : YoungDiagram → Type*}
    (e : α ≃ Σ ν : YoungDiagram, β ν) {μ : YoungDiagram}
    (a : α) (ha : (e a).1 = μ) :
    e.symm ⟨μ, ha ▸ (e a).2⟩ = a := by
  refine (Equiv.symm_apply_eq e).mpr ?_
  generalize e a = p at ha ⊢
  rcases p with ⟨ν, b⟩
  dsimp only at ha
  subst ha
  rfl

private lemma sigma_snd_cast_eq {β : YoungDiagram → Type*} {μ : YoungDiagram}
    (p : Σ ν : YoungDiagram, β ν) (b : β μ) (h : p = ⟨μ, b⟩) :
    (show p.1 = μ from congrArg Sigma.fst h) ▸ p.2 = b := by
  subst h
  rfl

private def sigmaFiberEquiv {α : Type*} {β : YoungDiagram → Type*}
    (e : α ≃ Σ ν : YoungDiagram, β ν) (μ : YoungDiagram) :
    { a : α // (e a).1 = μ } ≃ β μ where
  toFun a := a.2 ▸ (e a.1).2
  invFun b := ⟨e.symm ⟨μ, b⟩, by simp⟩
  left_inv a := Subtype.ext (sigma_cast_symm e a.1 a.2)
  right_inv b := sigma_snd_cast_eq (e (e.symm ⟨μ, b⟩)) b (e.apply_symm_apply ⟨μ, b⟩)

private lemma boundedSSYT_cast_apply {K : ℕ} {ν μ : YoungDiagram} (h : ν = μ)
    (U : TauCeti.BoundedSSYT K ν) (i j : ℕ) : (h ▸ U).1 i j = U.1 i j := by
  subst h
  rfl

private def SSYT.toTableauRows {K N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N)
    (T : { T : SSYT K N // T.shape = fun i : Fin N ↦ μ.rowLen i }) :
    { L : List (List (Fin K)) // L.IsTableauRows } :=
  ⟨List.ofFn fun i : Fin (μ.colLen 0) ↦ T.1.rows ⟨i.1, lt_of_lt_of_le i.2 hμ⟩, by
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hnil
      have hlen : (T.1.rows ⟨i.1, lt_of_lt_of_le i.2 hμ⟩).length = 0 := by
        rw [hi, List.length_nil]
      rw [← SSYT.shape_def, congrFun T.2 ⟨i.1, lt_of_lt_of_le i.2 hμ⟩] at hlen
      dsimp only at hlen
      have hpos : 0 < μ.rowLen i.1 :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.2)
      omega
    · intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact List.sortedLE_iff_pairwise.mpr (T.1.row_sorted ⟨i.1, lt_of_lt_of_le i.2 hμ⟩)
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      have hi0 : i < N := lt_of_lt_of_le (Nat.lt_of_succ_lt hi) hμ
      have hi1 : i + 1 < N := lt_of_lt_of_le hi hμ
      refine ⟨?_, fun j _ hl ↦ ?_⟩
      · rw [← SSYT.shape_def, ← SSYT.shape_def, congrFun T.2 ⟨i, hi0⟩,
          congrFun T.2 ⟨i + 1, hi1⟩]
        exact μ.rowLen_anti i (i + 1) (Nat.le_succ i)
      · obtain ⟨_, hlt⟩ := T.1.col_strict ⟨i, hi0⟩ ⟨i + 1, hi1⟩
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)) j hl
        exact hlt⟩

private lemma tableauShape_toTableauRows {K N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N)
    (T : { T : SSYT K N // T.shape = fun i : Fin N ↦ μ.rowLen i }) :
    (SSYT.toTableauRows hμ T).1.tableauShape (SSYT.toTableauRows hμ T).2 = μ := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [← YoungDiagram.getD_rowLens, List.rowLens_tableauShape]
  by_cases hi : i < μ.colLen 0
  · have hiN : i < N := lt_of_lt_of_le hi hμ
    dsimp only [SSYT.toTableauRows]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_ofFn]
    exact (SSYT.shape_def T.1 ⟨i, hiN⟩).symm.trans (congrFun T.2 ⟨i, hiN⟩)
  · have hle : ((SSYT.toTableauRows hμ T).1.map List.length).length ≤ i := by
      simp [SSYT.toTableauRows, Nat.le_of_not_lt hi]
    rw [List.getD_eq_default _ _ hle]
    exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.le_of_not_lt hi)).symm

private lemma isRowAbove_getElem_of_lt {α : Type*} [Preorder α] {L : List (List α)}
    (hL : L.IsTableauRows) {a b : ℕ} (hab : a < b) (hb : b < L.length) :
    (L[a]'(lt_trans hab hb)).IsRowAbove (L[b]'hb) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    have hstep := hL.isRowAbove_getD a
    rwa [List.getD_eq_getElem _ _ (lt_trans hab hb), List.getD_eq_getElem _ _ hb] at hstep
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hL.isRowAbove_getD (a + k + 1)
    rw [List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by simpa [Nat.add_assoc] using hb)] at h2
    simpa only [Nat.add_assoc] using h1.trans h2

private def SSYT.ofTableauRows {K N : ℕ} {μ : YoungDiagram}
    (L : { L : List (List (Fin K)) // L.IsTableauRows }) (hL : L.1.tableauShape L.2 = μ) :
    { T : SSYT K N // T.shape = fun i : Fin N ↦ μ.rowLen i } :=
  ⟨{
    rows := fun i ↦ L.1.getD i.1 []
    row_sorted := fun i ↦ by
      by_cases hi : i.1 < L.1.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact (L.2.sortedLE L.1[i.1] (List.getElem_mem hi)).pairwise
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
        exact List.Pairwise.nil
    col_strict := fun i j hij c hcj ↦ by
      have hjlen : j.1 < L.1.length := by
        by_contra hnj
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hnj), List.length_nil] at hcj
        exact Nat.not_lt_zero _ hcj
      have hilen : i.1 < L.1.length := lt_trans hij hjlen
      have hab := isRowAbove_getElem_of_lt L.2 hij hjlen
      rw [List.getD_eq_getElem _ _ hjlen] at hcj
      simp only [List.getD_eq_getElem _ _ hilen, List.getD_eq_getElem _ _ hjlen]
      exact ⟨hcj.trans_le hab.length_le, hab.getElem_lt c (hcj.trans_le hab.length_le) hcj⟩ },
    funext fun i ↦ by
      change (L.1.getD i.1 []).length = μ.rowLen i.1
      rw [← hL, ← YoungDiagram.getD_rowLens, List.rowLens_tableauShape]
      by_cases hi : i.1 < L.1.length
      · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp [hi]),
          List.getElem_map]
      · have hle : L.1.length ≤ i.1 := Nat.le_of_not_lt hi
        rw [List.getD_eq_default _ _ hle, List.getD_eq_default _ _ (by simp [hle]),
          List.length_nil]⟩

private def SSYT.tableauRowsFiberEquiv {K N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N) :
    { T : SSYT K N // T.shape = fun i : Fin N ↦ μ.rowLen i } ≃
      { L : { L : List (List (Fin K)) // L.IsTableauRows } //
        (List.tableauRowsEquivBoundedSSYT K L).1 = μ } where
  toFun T := ⟨SSYT.toTableauRows hμ T,
    (List.tableauRowsEquivBoundedSSYT_fst K _).trans (tableauShape_toTableauRows hμ T)⟩
  invFun L := SSYT.ofTableauRows L.1
    ((List.tableauRowsEquivBoundedSSYT_fst K L.1).symm.trans L.2)
  left_inv T := Subtype.ext (SSYT.ext (funext fun i ↦ by
    change (SSYT.toTableauRows hμ T).1.getD i.1 [] = T.1.rows i
    by_cases hi : i.1 < μ.colLen 0
    · rw [SSYT.toTableauRows, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    · rw [SSYT.toTableauRows, List.getD_eq_default _ _ (by simp [Nat.le_of_not_lt hi])]
      refine (List.length_eq_zero_iff.mp ?_).symm
      rw [← SSYT.shape_def, congrFun T.2 i]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.le_of_not_lt hi)))
  right_inv L := Subtype.ext (Subtype.ext (by
    have hsh : L.1.1.tableauShape L.1.2 = μ :=
      (List.tableauRowsEquivBoundedSSYT_fst K L.1).symm.trans L.2
    have hlen : μ.colLen 0 = L.1.1.length :=
      (congrArg (fun D : YoungDiagram ↦ D.colLen 0) hsh).symm.trans
        (by rw [← YoungDiagram.length_rowLens, List.rowLens_tableauShape, List.length_map])
    refine List.ext_getElem (by simp [SSYT.toTableauRows, hlen]) fun i _ hi₂ ↦ ?_
    simp only [SSYT.toTableauRows, List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hi₂))

/-- Canonical equivalence between `ProbabilityTheory.SSYT K N` tableaux of prescribed row-length
shape `μ.rowLen` (when `μ.colLen 0 ≤ N`) and `TauCeti.BoundedSSYT K μ`, factored onto
`List.tableauRowsEquivBoundedSSYT`. -/
def SSYT.shapeBoundedSSYTEquiv {K N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N) :
    { T : SSYT K N // T.shape = fun i : Fin N ↦ μ.rowLen i } ≃ TauCeti.BoundedSSYT K μ :=
  (SSYT.tableauRowsFiberEquiv hμ).trans
    (sigmaFiberEquiv (List.tableauRowsEquivBoundedSSYT K) μ)

/-- Evaluation formula for `SSYT.shapeBoundedSSYTEquiv`. -/
@[simp, grind =] theorem SSYT.shapeBoundedSSYTEquiv_apply {K N : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (T : { T : SSYT K N // T.shape = fun i : Fin N ↦ μ.rowLen i })
    (i j : ℕ) : (SSYT.shapeBoundedSSYTEquiv hμ T).1 i j = if hi : i < N then
      if hj : j < (T.1.rows ⟨i, hi⟩).length then ((T.1.rows ⟨i, hi⟩)[j]'hj).1 else 0 else 0 := by
  have hcast : (SSYT.shapeBoundedSSYTEquiv hμ T).1 i j =
      (List.tableauRowsEquivBoundedSSYT K (SSYT.toTableauRows hμ T)).2.1 i j :=
    boundedSSYT_cast_apply (SSYT.tableauRowsFiberEquiv hμ T).2
      (List.tableauRowsEquivBoundedSSYT K (SSYT.toTableauRows hμ T)).2 i j
  rw [hcast, List.tableauRowsEquivBoundedSSYT_entry, tableauShape_toTableauRows hμ T]
  by_cases hm : (i, j) ∈ μ
  · have hi_col : i < μ.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hm
    have hi : i < N := lt_of_lt_of_le hi_col hμ
    have hj : j < (T.1.rows ⟨i, hi⟩).length := by
      rw [← SSYT.shape_def, congrFun T.2 ⟨i, hi⟩]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hm
    rw [ite_eq_left hm, dite_eq_left hi, dite_eq_left hj]
    have hrow : (SSYT.toTableauRows hμ T).1.getD i [] = T.1.rows ⟨i, hi⟩ := by
      rw [SSYT.toTableauRows, List.getD_eq_getElem _ _ (by simp [hi_col]), List.getElem_ofFn]
    rw [hrow, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  · rw [ite_eq_right hm]
    by_cases hi : i < N
    · have hj : ¬ j < (T.1.rows ⟨i, hi⟩).length := by
        rw [← SSYT.shape_def, congrFun T.2 ⟨i, hi⟩, ← YoungDiagram.mem_iff_lt_rowLen]
        exact hm
      rw [dite_eq_left hi, dite_eq_right hj]
    · rw [dite_eq_right hi]

/-- Row formula for the inverse of `SSYT.shapeBoundedSSYTEquiv`. -/
@[simp, grind =] theorem SSYT.shapeBoundedSSYTEquiv_symm_apply_rows {K N : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (U : TauCeti.BoundedSSYT K μ) (i : Fin N) :
    ((SSYT.shapeBoundedSSYTEquiv hμ).symm U).1.rows i = List.ofFn fun j : Fin (μ.rowLen i.1) ↦
      ⟨U.1 i.1 j.1, U.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr j.2)⟩ := by
  let L := (List.tableauRowsEquivBoundedSSYT K).symm ⟨μ, U⟩
  change L.1.getD i.1 [] = _
  have hL : List.tableauRowsEquivBoundedSSYT K L = ⟨μ, U⟩ :=
    (List.tableauRowsEquivBoundedSSYT K).apply_symm_apply ⟨μ, U⟩
  have hsh : L.1.tableauShape L.2 = μ := by
    rw [← List.tableauRowsEquivBoundedSSYT_fst K L, hL]
  have hlen : (L.1.getD i.1 []).length = μ.rowLen i.1 := by
    rw [← hsh, ← YoungDiagram.getD_rowLens, List.rowLens_tableauShape]
    by_cases hi : i.1 < L.1.length
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    · have hle : L.1.length ≤ i.1 := Nat.le_of_not_lt hi
      rw [List.getD_eq_default _ _ hle, List.getD_eq_default _ _ (by simp [hle]), List.length_nil]
  refine List.ext_getElem (by simpa [List.length_ofFn] using hlen) fun j hj₁ hj₂ ↦ Fin.ext ?_
  simp only [List.getElem_ofFn]
  have hm : (i.1, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa using hj₂)
  have hent := List.tableauRowsEquivBoundedSSYT_entry K L i.1 j
  rw [hL, hsh, ite_eq_left hm] at hent
  dsimp only at hent
  change (L.1.getD i.1 [])[j].1 = U.1 i.1 j
  generalize L.1.getD i.1 [] = r at hj₁ hent ⊢
  rw [hent, List.getD_eq_getElem _ _ (by simpa using hj₁), List.getElem_map]

/-- Embed a `ProbabilityTheory.SSYT K N` tableau of prescribed shape `μ.rowLen` (`μ.colLen 0 ≤ N`)
into the rank-`K` plactic monoid `FreeMonoid.Plactic (Fin K)` via its row reading. -/
def SSYT.toPlactic {K N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N)
    (T : { T : SSYT K N // T.shape = fun i : Fin N ↦ μ.rowLen i }) :
    FreeMonoid.Plactic (Fin K) :=
  FreeMonoid.Plactic.tableauEquiv.symm (SSYT.toTableauRows hμ T)

/-- Convert `T : SSYT K N` to a `TauCeti.BoundedSSYT K` on its row-length Young diagram. -/
@[expose] def SSYT.toBoundedSSYT {K N : ℕ} (T : SSYT K N) :
    TauCeti.BoundedSSYT K (YoungDiagram.ofRowLensFin T.shape T.shape_antitone) :=
  SSYT.shapeBoundedSSYTEquiv (YoungDiagram.colLen_zero_ofRowLensFin_le T.shape T.shape_antitone)
    ⟨T, funext fun i ↦ (YoungDiagram.rowLen_ofRowLensFin T.shape T.shape_antitone i).symm⟩

/-- Definitional expansion of `SSYT.toBoundedSSYT`. -/
theorem SSYT.toBoundedSSYT_def {K N : ℕ} (T : SSYT K N) : SSYT.toBoundedSSYT T =
    SSYT.shapeBoundedSSYTEquiv (YoungDiagram.colLen_zero_ofRowLensFin_le T.shape T.shape_antitone)
      ⟨T, funext fun i ↦ (YoungDiagram.rowLen_ofRowLensFin T.shape T.shape_antitone i).symm⟩ :=
  rfl

/-- Entrywise evaluation of `SSYT.toBoundedSSYT`. -/
@[simp, grind =] theorem SSYT.toBoundedSSYT_apply {K N : ℕ} (T : SSYT K N) (i j : ℕ) :
    (SSYT.toBoundedSSYT T).1 i j = if hi : i < N then
      if hj : j < (T.rows ⟨i, hi⟩).length then ((T.rows ⟨i, hi⟩)[j]'hj).1 else 0 else 0 :=
  SSYT.shapeBoundedSSYTEquiv_apply _ _ i j

private theorem list_count_eq_card_filter_fin {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    l.count a = (Finset.univ.filter fun j : Fin l.length ↦ l[j.1] = a).card := by
  rw [Finset.card_filter]; induction l with
  | nil => simp
  | cons x xs ih =>
    have hsum : (∑ j : Fin (xs.length + 1), if (x :: xs)[j.1] = a then 1 else 0) =
        (if x = a then 1 else 0) + ∑ j : Fin xs.length, if xs[j.1] = a then 1 else 0 := by
      rw [Fin.sum_univ_succ]; rfl
    change _ = ∑ j : Fin (xs.length + 1), if (x :: xs)[j.1] = a then 1 else 0
    rw [hsum, List.count_cons, ← ih]; by_cases hx : x = a <;> simp [hx, add_comm]

/-- The content weight of `SSYT.toBoundedSSYT T` agrees with `SSYT.entryCount`. -/
@[grind =] theorem SSYT.toBoundedSSYT_weight {K N : ℕ} (T : SSYT K N) (a : Fin K) :
    (SSYT.toBoundedSSYT T).weight a = T.entryCount a := by
  rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
  change _ = ∑ i : Fin N, (T.rows i).count a
  let D := YoungDiagram.ofRowLensFin T.shape T.shape_antitone
  have hD (i : Fin N) : D.rowLen i = (T.rows i).length :=
    (YoungDiagram.rowLen_ofRowLensFin T.shape T.shape_antitone i).trans (SSYT.shape_def T i)
  let emb (i : Fin N) : Fin (T.rows i).length ↪ ℕ × ℕ :=
    ⟨fun j ↦ (i.1, j.1), fun _ _ h ↦ Fin.ext (Prod.mk.inj h).2⟩
  have hemb (i : Fin N) (j : Fin (T.rows i).length) : emb i j = (i.1, j.1) := rfl
  have hcells : D.cells = Finset.univ.biUnion fun i : Fin N ↦ Finset.univ.map (emb i) := by
    ext ⟨r, c⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and]
    refine ⟨fun hlt ↦ ?_, fun ⟨i, j, h⟩ ↦ ?_⟩
    · by_cases hr : r < N
      · rw [hD ⟨r, hr⟩] at hlt; exact ⟨⟨r, hr⟩, ⟨c, hlt⟩, rfl⟩
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le T.shape T.shape_antitone
          (not_lt.mp hr)] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    · cases h; rw [hD i]; exact j.2
  rw [hcells, Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.filter_map, Finset.card_map, list_count_eq_card_filter_fin]
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, hemb,
      SSYT.toBoundedSSYT_apply, dite_eq_left i.2, dite_eq_left j.2]; exact Fin.ext_iff.symm
  · intro i₁ _ i₂ _ hne s h₁ h₂ ⟨r, c⟩ hm
    obtain ⟨_, _, hj₁⟩ := Finset.mem_map.mp (Finset.mem_filter.mp (h₁ hm)).1
    obtain ⟨_, _, hj₂⟩ := Finset.mem_map.mp (Finset.mem_filter.mp (h₂ hm)).1
    exact False.elim (hne (Fin.ext (congrArg Prod.fst (hj₁.trans hj₂.symm))))

private lemma count_flatten_eq_sum_getD {α : Type*} [DecidableEq α] (L : List (List α)) (a : α) :
    L.flatten.count a = ∑ i ∈ Finset.range L.length, (L.getD i []).count a := by
  induction L with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatten_cons, List.count_append, List.length_cons,
      Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
    rw [ih, Nat.add_comm]

/-- Content compatibility with `FreeMonoid.Plactic.boundedSSYTEquiv`: the plactic image
`SSYT.toPlactic hμ T` has the same content multiplicities under
`FreeMonoid.Plactic.boundedSSYTEquiv` as `SSYT.shapeBoundedSSYTEquiv hμ T`. -/
theorem SSYT.content_boundedSSYTEquiv_toPlactic {K N : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N)
    (T : { T : SSYT K N // T.shape = fun i : Fin N ↦ μ.rowLen i }) (a : Fin K) :
    (FreeMonoid.Plactic.boundedSSYTEquiv K (SSYT.toPlactic hμ T)).2.1.content a.val =
      (SSYT.shapeBoundedSSYTEquiv hμ T).1.content a.val := by
  have hpl : (FreeMonoid.Plactic.boundedSSYTEquiv K (SSYT.toPlactic hμ T)).2.1.content a.val =
      T.1.entryCount a := by
    rw [FreeMonoid.Plactic.content_boundedSSYTEquiv, SSYT.toPlactic,
      FreeMonoid.Plactic.tableauEquiv_symm_rowReading, FreeMonoid.Plactic.content_mk_apply,
      FreeMonoid.toList_ofList, (SSYT.toTableauRows hμ T).1.rowReading_perm_flatten.count_eq,
      count_flatten_eq_sum_getD]
    have hlen : (SSYT.toTableauRows hμ T).1.length = μ.colLen 0 := by
      simp [SSYT.toTableauRows]
    have hsum1 : (∑ i ∈ Finset.range (SSYT.toTableauRows hμ T).1.length,
        ((SSYT.toTableauRows hμ T).1.getD i []).count a) =
        ∑ i ∈ Finset.range (μ.colLen 0),
          if hi : i < N then (T.1.rows ⟨i, hi⟩).count a else 0 := by
      rw [hlen]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < μ.colLen 0 := Finset.mem_range.mp hi
      have hiN : i < N := lt_of_lt_of_le hi' hμ
      rw [dite_eq_left hiN, SSYT.toTableauRows, List.getD_eq_getElem _ _ (by simp [hi']),
        List.getElem_ofFn]
    have hsum2 : T.1.entryCount a =
        ∑ i ∈ Finset.range N, if hi : i < N then (T.1.rows ⟨i, hi⟩).count a else 0 := by
      change ∑ i : Fin N, (T.1.rows i).count a = _
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dite_eq_left i.2]
    rw [hsum1, hsum2]
    refine Finset.sum_subset (Finset.range_mono hμ) fun i _ hni ↦ ?_
    by_cases hi : i < N
    · rw [dite_eq_left hi]
      have hlen0 : (T.1.rows ⟨i, hi⟩).length = 0 := by
        rw [← SSYT.shape_def, congrFun T.2 ⟨i, hi⟩]
        exact YoungDiagram.rowLen_eq_zero_of_colLen_le
          (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hni))
      rw [List.length_eq_zero_iff.mp hlen0, List.count_nil]
    · rw [dite_eq_right hi]
  have hμ_eq : μ = YoungDiagram.ofRowLensFin T.1.shape T.1.shape_antitone := by
    apply YoungDiagram.rowLen_injective
    funext i
    by_cases hi : i < N
    · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩, congrFun T.2 ⟨i, hi⟩]
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (le_trans hμ (not_lt.mp hi))]
  have hval : ∀ r c, (SSYT.shapeBoundedSSYTEquiv hμ T).1 r c = (SSYT.toBoundedSSYT T.1).1 r c :=
    fun r c ↦ by rw [SSYT.shapeBoundedSSYTEquiv_apply, SSYT.toBoundedSSYT_apply]
  have hcells : μ.cells = (YoungDiagram.ofRowLensFin T.1.shape T.1.shape_antitone).cells :=
    congrArg YoungDiagram.cells hμ_eq
  rw [hpl, ← SSYT.toBoundedSSYT_weight T.1 a, TauCeti.BoundedSSYT.weight_apply,
    SemistandardYoungTableau.content_apply, SemistandardYoungTableau.content_apply]
  refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, ← hcells] at hx ⊢
    exact ⟨hx.1, (hval x.1 x.2).trans hx.2⟩
  · refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_filter, hcells] at hx ⊢
    exact ⟨hx.1, (hval x.1 x.2).symm.trans hx.2⟩

end SSYTBridge

/-! ### 2. Cauchy Weight-Fiber Identity -/

section CauchyFiber

private lemma rsk_shape_funext {M N : ℕ} {μ : YoungDiagram} (A : Fin M → Fin N → ℕ)
    (h : YoungDiagram.ofRowLensFin (rskEquiv M N A).1.1.shape
      (rskEquiv M N A).1.1.shape_antitone = μ) :
    (rskEquiv M N A).1.1.shape = fun i : Fin N ↦ μ.rowLen i := funext fun i ↦ by
  simpa [YoungDiagram.rowLen_ofRowLensFin] using congrArg (fun D : YoungDiagram ↦ D.rowLen i.1) h

/-- Bijection between `M × N` nonnegative integer matrices whose RSK shape equals
`YoungDiagram.ofPartition μ` and pairs of bounded SSYTs of shape `μ`. -/
noncomputable def rskPartitionFiberEquiv (M N : ℕ) {n : ℕ} (μ : n.Partition) :
    { A : Fin M → Fin N → ℕ //
        YoungDiagram.ofRowLensFin (rskEquiv M N A).1.1.shape
          (rskEquiv M N A).1.1.shape_antitone = YoungDiagram.ofPartition μ } ≃
      TauCeti.BoundedSSYT N (YoungDiagram.ofPartition μ) ×
        TauCeti.BoundedSSYT M (YoungDiagram.ofPartition μ) :=
  if hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N then
    let sh : Fin N → ℕ := fun i ↦ (YoungDiagram.ofPartition μ).rowLen i
    have hsh_anti : Antitone sh := fun _ _ hle ↦ (YoungDiagram.ofPartition μ).rowLen_anti _ _ hle
    have hshape : ∀ A : Fin M → Fin N → ℕ,
        (YoungDiagram.ofRowLensFin (rskEquiv M N A).1.1.shape
          (rskEquiv M N A).1.1.shape_antitone = YoungDiagram.ofPartition μ) ↔
        (rskEquiv M N A).1.1.shape = sh := fun A ↦ ⟨rsk_shape_funext A, fun h ↦ by
      rw [← YoungDiagram.ofRowLensFin_rowLen (YoungDiagram.ofPartition μ) hμ]
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_); by_cases hi : i < N
      · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩,
          YoungDiagram.rowLen_ofRowLensFin sh hsh_anti ⟨i, hi⟩, congrFun h ⟨i, hi⟩]
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
          YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le sh hsh_anti (not_lt.mp hi)]⟩
    ((Equiv.subtypeEquivRight hshape).trans (rskFiberEquiv M N sh)).trans
      ((SSYT.shapeBoundedSSYTEquiv hμ).prodCongr (SSYT.shapeBoundedSSYTEquiv hμ))
  else
    have : IsEmpty { A : Fin M → Fin N → ℕ // YoungDiagram.ofRowLensFin (rskEquiv M N A).1.1.shape
        (rskEquiv M N A).1.1.shape_antitone = YoungDiagram.ofPartition μ } :=
      ⟨fun A ↦ (not_le.mp hμ).not_ge <| A.2 ▸
        YoungDiagram.colLen_zero_ofRowLensFin_le _ (rskEquiv M N A.1).1.1.shape_antitone⟩
    have : IsEmpty (TauCeti.BoundedSSYT N (YoungDiagram.ofPartition μ) ×
        TauCeti.BoundedSSYT M (YoungDiagram.ofPartition μ)) :=
      ⟨fun p ↦ (TauCeti.BoundedSSYT.isEmpty_of_lt_colLen (not_le.mp hμ)).false p.1⟩
    Equiv.equivOfIsEmpty _ _

/-- Defining expansion of `rskPartitionFiberEquiv` on matrices when
`(ofPartition μ).colLen 0 ≤ N`. -/
theorem rskPartitionFiberEquiv_apply_of_le {M N : ℕ} {n : ℕ} {μ : n.Partition}
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N)
    (A : { A : Fin M → Fin N → ℕ // YoungDiagram.ofRowLensFin (rskEquiv M N A).1.1.shape
        (rskEquiv M N A).1.1.shape_antitone = YoungDiagram.ofPartition μ }) :
    rskPartitionFiberEquiv M N μ A =
      (SSYT.shapeBoundedSSYTEquiv hμ ⟨(rskEquiv M N A.1).1.1, funext fun i ↦ by
          simpa [YoungDiagram.rowLen_ofRowLensFin] using
            congrArg (fun D : YoungDiagram ↦ D.rowLen i.1) A.2⟩,
       SSYT.shapeBoundedSSYTEquiv hμ ⟨(rskEquiv M N A.1).1.2, (rskEquiv M N A.1).2.symm.trans <|
          funext fun i ↦ by
            simpa [YoungDiagram.rowLen_ofRowLensFin] using
              congrArg (fun D : YoungDiagram ↦ D.rowLen i.1) A.2⟩) := by
  simp only [rskPartitionFiberEquiv, dite_eq_left hμ]; rfl

/-- Number of `M × N` matrices with RSK partition shape `μ` equals
`#(BoundedSSYT N (ofPartition μ)) * #(BoundedSSYT M (ofPartition μ))`. -/
theorem rskEquiv_card_fiber_partition (M N : ℕ) {n : ℕ} (μ : n.Partition) :
    Nat.card { A : Fin M → Fin N → ℕ //
        YoungDiagram.ofRowLensFin (rskEquiv M N A).1.1.shape
          (rskEquiv M N A).1.1.shape_antitone = YoungDiagram.ofPartition μ } =
      Fintype.card (TauCeti.BoundedSSYT N (YoungDiagram.ofPartition μ)) *
        Fintype.card (TauCeti.BoundedSSYT M (YoungDiagram.ofPartition μ)) := by
  rw [Nat.card_congr (rskPartitionFiberEquiv M N μ), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Equivalence between `M × N` nonnegative integer matrices of total weight `n` and pairs of
bounded semistandard Young tableaux of common partition shape `μ ⊢ n`. -/
noncomputable def rskEquivWeightEquiv (M N n : ℕ) :
    { A : Fin M → Fin N → ℕ // ∑ r : Fin M, ∑ c : Fin N, A r c = n } ≃
      Σ μ : n.Partition, TauCeti.BoundedSSYT N (YoungDiagram.ofPartition μ) ×
        TauCeti.BoundedSSYT M (YoungDiagram.ofPartition μ) :=
  let f : { A : Fin M → Fin N → ℕ // ∑ r : Fin M, ∑ c : Fin N, A r c = n } → n.Partition :=
    fun A ↦ (YoungDiagram.ofRowLensFin (rskEquiv M N A.1).1.1.shape
      (rskEquiv M N A.1).1.1.shape_antitone).toPartition <| by
        rw [YoungDiagram.card_ofRowLensFin, ← SSYT.weight_eq_sum_shape, rskEquiv_weight, A.2]
  have hf_diag : ∀ A, YoungDiagram.ofPartition (f A) =
      YoungDiagram.ofRowLensFin (rskEquiv M N A.1).1.1.shape
        (rskEquiv M N A.1).1.1.shape_antitone := fun _ ↦ YoungDiagram.ofPartition_toPartition _
  let eFiber (μ : n.Partition) :
      { A : { A : Fin M → Fin N → ℕ // ∑ r : Fin M, ∑ c : Fin N, A r c = n } // f A = μ } ≃
        { A : Fin M → Fin N → ℕ // YoungDiagram.ofRowLensFin (rskEquiv M N A).1.1.shape
          (rskEquiv M N A).1.1.shape_antitone = YoungDiagram.ofPartition μ } :=
    { toFun := fun ⟨⟨A, hA⟩, hμ⟩ ↦ ⟨A, by rw [← hf_diag ⟨A, hA⟩, hμ]⟩
      invFun := fun ⟨A, hA⟩ ↦
        ⟨⟨A, by rw [← rskEquiv_weight, SSYT.weight_eq_sum_shape,
            ← YoungDiagram.card_ofRowLensFin _ (rskEquiv M N A).1.1.shape_antitone, hA,
            YoungDiagram.card_ofPartition]⟩,
         YoungDiagram.ofPartition_injective (by rw [hf_diag, hA])⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun μ ↦ (eFiber μ).trans (rskPartitionFiberEquiv M N μ))

/-- Partition of `rskEquivWeightEquiv` sends `A` to `toPartition` of its RSK Young diagram. -/
theorem rskEquivWeightEquiv_apply_fst (M N n : ℕ)
    (A : { A : Fin M → Fin N → ℕ // ∑ r : Fin M, ∑ c : Fin N, A r c = n }) :
    YoungDiagram.ofPartition (rskEquivWeightEquiv M N n A).1 =
      YoungDiagram.ofRowLensFin (rskEquiv M N A.1).1.1.shape
        (rskEquiv M N A.1).1.1.shape_antitone :=
  YoungDiagram.ofPartition_toPartition
    (by rw [YoungDiagram.card_ofRowLensFin, ← SSYT.weight_eq_sum_shape, rskEquiv_weight, A.2])

/-- **RSK weight-fiber Cauchy identity**: the number of `M × N` nonnegative integer matrices of
total entry sum `n` equals
`∑ μ : n.Partition, #(BoundedSSYT N (ofPartition μ)) * #(BoundedSSYT M (ofPartition μ))`. -/
theorem rskEquiv_card_fiber_eq (M N n : ℕ) :
    Nat.card { A : Fin M → Fin N → ℕ // ∑ r : Fin M, ∑ c : Fin N, A r c = n } =
      ∑ μ : n.Partition,
        Fintype.card (TauCeti.BoundedSSYT N (YoungDiagram.ofPartition μ)) *
          Fintype.card (TauCeti.BoundedSSYT M (YoungDiagram.ofPartition μ)) := by
  rw [Nat.card_congr (rskEquivWeightEquiv M N n), Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun μ _ ↦ Fintype.card_prod _ _

end CauchyFiber

/-! ### 3. Full RSK Transpose Symmetry -/

section RSKTranspose

private abbrev Entry {M N : ℕ} (A : Fin M → Fin N → ℕ) : Type :=
  Σ r : Fin M, Σ c : Fin N, Fin (A r c)

private def rowList {M N : ℕ} (A : Fin M → Fin N → ℕ) : List (Entry A) :=
  (List.finRange M).flatMap fun r ↦ (List.finRange N).flatMap fun c ↦
    (List.finRange (A r c)).map fun e ↦ ⟨r, c, e⟩

private def EntryRowLT {M N : ℕ} {A : Fin M → Fin N → ℕ} (x y : Entry A) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2.1 < y.2.2.1)))

private lemma entryRowLT_irrefl {M N : ℕ} {A : Fin M → Fin N → ℕ} (x : Entry A) :
    ¬ EntryRowLT x x := by rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact lt_irrefl _ h

private lemma entryRowLT_asymm {M N : ℕ} {A : Fin M → Fin N → ℕ} {x y : Entry A}
    (hxy : EntryRowLT x y) (hyx : EntryRowLT y x) : False := by
  simp only [EntryRowLT, Fin.lt_def, Fin.ext_iff] at hxy hyx; omega

private lemma pairwise_rowList {M N : ℕ} (A : Fin M → Fin N → ℕ) :
    (rowList A).Pairwise EntryRowLT := by
  rw [rowList, List.pairwise_flatMap]; refine ⟨fun r _ ↦ List.pairwise_flatMap.mpr ⟨fun c _ ↦
    List.pairwise_map.mpr ((List.pairwise_lt_finRange (A r c)).imp fun h ↦
      Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩), (List.pairwise_lt_finRange N).imp fun hc x hx y hy ↦ by
      simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
      rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, rfl⟩; exact Or.inr ⟨rfl, Or.inl hc⟩⟩,
    (List.pairwise_lt_finRange M).imp fun hr x hx y hy ↦ by
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx hy
      rcases hx with ⟨_, _, _, rfl⟩; rcases hy with ⟨_, _, _, rfl⟩; exact Or.inl hr⟩

private lemma nodup_rowList {M N : ℕ} (A : Fin M → Fin N → ℕ) : (rowList A).Nodup :=
  (pairwise_rowList A).imp fun {a b} h (heq : a = b) ↦ entryRowLT_irrefl b (heq ▸ h)

private lemma mem_rowList {M N : ℕ} (A : Fin M → Fin N → ℕ) (x : Entry A) : x ∈ rowList A := by
  rcases x with ⟨r, c, e⟩; simp [rowList]

private lemma length_rowList {M N : ℕ} (A : Fin M → Fin N → ℕ) :
    (rowList A).length = ∑ r : Fin M, ∑ c : Fin N, A r c := by
  simp [rowList, List.length_flatMap, Fin.sum_univ_def]

private lemma length_rowList_transpose {M N : ℕ} (A : Fin M → Fin N → ℕ) :
    (rowList A).length = (rowList fun c r ↦ A r c).length := by
  rw [length_rowList, length_rowList, Finset.sum_comm]

private def eRow {M N : ℕ} (A : Fin M → Fin N → ℕ) : Fin (rowList A).length ≃ Entry A :=
  List.Nodup.getEquivOfForallMemList (rowList A) (nodup_rowList A) (mem_rowList A)

private lemma eRow_lt_iff {M N : ℕ} (A : Fin M → Fin N → ℕ) {i j : Fin (rowList A).length} :
    i < j ↔ EntryRowLT (eRow A i) (eRow A j) := by
  refine ⟨fun h ↦ (List.pairwise_iff_getElem.mp (pairwise_rowList A)) i.1 j.1 i.2 j.2 h,
    fun h ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact absurd h (entryRowLT_irrefl _)
  · exact absurd h (fun h1 ↦ entryRowLT_asymm h1
      ((List.pairwise_iff_getElem.mp (pairwise_rowList A)) j.1 i.1 j.2 i.2 hji))

private def swapEntry {M N : ℕ} (A : Fin M → Fin N → ℕ) : Entry A ≃ Entry fun c r ↦ A r c where
  toFun x := ⟨x.2.1, x.1, x.2.2⟩; invFun y := ⟨y.2.1, y.1, y.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

private def eCol {M N : ℕ} (A : Fin M → Fin N → ℕ) : Fin (rowList A).length ≃ Entry A :=
  (Fin.castOrderIso (length_rowList_transpose A)).toEquiv.trans
    ((eRow fun c r ↦ A r c).trans (swapEntry A).symm)

private def stdPerm {M N : ℕ} (A : Fin M → Fin N → ℕ) : Equiv.Perm (Fin (rowList A).length) :=
  (eRow A).trans (eCol A).symm

private def colOf {M N : ℕ} (A : Fin M → Fin N → ℕ) (k : Fin (rowList A).length) : Fin N :=
  (eCol A k).2.1

private lemma colOf_stdPerm {M N : ℕ} (A : Fin M → Fin N → ℕ) (t : Fin (rowList A).length) :
    colOf A (stdPerm A t) = (eRow A t).2.1 := by
  rw [colOf, stdPerm, Equiv.trans_apply, Equiv.apply_symm_apply]

private lemma monotone_colOf {M N : ℕ} (A : Fin M → Fin N → ℕ) : Monotone (colOf A) := by
  intro k₁ k₂ hk; rcases eq_or_lt_of_le hk with rfl | hlt; · exact le_rfl
  rcases (eRow_lt_iff fun c r ↦ A r c).mp
      ((Fin.castOrderIso (length_rowList_transpose A)).lt_iff_lt.mpr hlt) with hr | ⟨hr, _⟩
  · exact le_of_lt hr
  · exact le_of_eq hr

private lemma stdPerm_lt_of_col_eq {M N : ℕ} (A : Fin M → Fin N → ℕ)
    {t₁ t₂ : Fin (rowList A).length} (ht : t₁ < t₂)
    (hc : colOf A (stdPerm A t₁) = colOf A (stdPerm A t₂)) : stdPerm A t₁ < stdPerm A t₂ := by
  rw [colOf_stdPerm, colOf_stdPerm] at hc
  have hswap : EntryRowLT (swapEntry A (eRow A t₁)) (swapEntry A (eRow A t₂)) := by
    rcases (eRow_lt_iff A).mp ht with hr | ⟨_, hc' | ⟨_, _⟩⟩
    · exact Or.inr ⟨hc, Or.inl hr⟩
    · exact absurd hc (ne_of_lt hc')
    · exact Or.inr ⟨hc, Or.inr ⟨‹_›, ‹_›⟩⟩
  change Fin.castOrderIso (length_rowList_transpose A) (stdPerm A t₁) <
    Fin.castOrderIso (length_rowList_transpose A) (stdPerm A t₂)
  exact (eRow_lt_iff fun c r ↦ A r c).mpr (by simpa [stdPerm, eCol] using hswap)

private lemma stdPerm_transpose {M N : ℕ} (A : Fin M → Fin N → ℕ)
    (t : Fin (rowList fun c r ↦ A r c).length) :
    stdPerm (fun c r ↦ A r c) t = Fin.castOrderIso (length_rowList_transpose A)
      ((stdPerm A)⁻¹ ((Fin.castOrderIso (length_rowList_transpose A)).symm t)) := by
  have hsw : swapEntry (fun c r ↦ A r c) = (swapEntry A).symm := rfl
  simp only [stdPerm, eCol, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, hsw]; rfl

private def ColAnti {α β : Type*} [LT α] (f : α → β) (rows : List (List α)) : Prop :=
  rows.Pairwise fun r s ↦ ∀ u ∈ r, ∀ v ∈ s, f u = f v → v < u

private lemma colAnti_of_nodup_injective {α β : Type*} [LT α] {f : α → β}
    (hf : Function.Injective f) {rows : List (List α)} (hnd : rows.flatten.Nodup) :
    ColAnti f rows := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    exact List.pairwise_cons.mpr ⟨fun s hs u hu v hv hfeq ↦
      absurd (hf hfeq) (hnd.2.2 u hu v (List.mem_flatten.mpr ⟨s, hs, hv⟩)), ih hnd.2.1⟩

private lemma rowBump_map_of_monotone {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) {x : α} {row : List α} (hgt : ∀ y ∈ row, f y = f x → y < x) :
    TauCeti.rowBump (f x) (row.map f) =
      ((TauCeti.rowBump x row).1.map f, (TauCeti.rowBump x row).2.map f) := by
  induction row with
  | nil => simp [TauCeti.rowBump_nil]
  | cons y ys ih =>
    have hys : ∀ z ∈ ys, f z = f x → z < x := fun z hz ↦ hgt z (List.mem_cons_of_mem y hz)
    rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt'
    · simp [TauCeti.rowBump_cons_of_lt _ hlt,
        TauCeti.rowBump_cons_of_lt _ (lt_of_not_ge fun hle ↦ not_lt_of_ge (hf hle) hlt)]
    · rw [List.map_cons, TauCeti.rowBump_cons_of_le _ (le_of_eq heq.symm),
        TauCeti.rowBump_cons_of_le _ (le_of_lt (hgt y List.mem_cons_self heq.symm)), ih hys]
      simp
    · rw [List.map_cons, TauCeti.rowBump_cons_of_le _ (le_of_lt hgt'),
        TauCeti.rowBump_cons_of_le _ (not_lt.mp fun hlt ↦ not_lt_of_ge (hf hlt.le) hgt'), ih hys]
      simp

private lemma rowInsert_map_of_colAnti {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) {rows : List (List α)} (hnd : rows.flatten.Nodup)
    (hs : ∀ r ∈ rows, r.SortedLE) (hanti : ColAnti f rows) {x : α} (hx_fresh : x ∉ rows.flatten)
    (hx_gt : ∀ r ∈ rows, ∀ y ∈ r, f y = f x → y < x) :
    TauCeti.rowInsert (f x) (rows.map (List.map f)) =
        (TauCeti.rowInsert x rows).map (List.map f) ∧
      TauCeti.rowInsertIndex (f x) (rows.map (List.map f)) = TauCeti.rowInsertIndex x rows ∧
      ColAnti f (TauCeti.rowInsert x rows) := by
  induction rows generalizing x with
  | nil => simp [TauCeti.rowInsert_nil, TauCeti.rowInsertIndex_nil, ColAnti]
  | cons row rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd; rw [ColAnti, List.pairwise_cons] at hanti
    have hx_rest : ∀ r ∈ rest, ∀ y ∈ r, f y = f x → y < x :=
      fun r hr ↦ hx_gt r (List.mem_cons_of_mem row hr)
    have hb := rowBump_map_of_monotone hf (hx_gt row List.mem_cons_self)
    cases hrb : (TauCeti.rowBump x row).2 with
    | none =>
      have hrb' : (TauCeti.rowBump (f x) (row.map f)).2 = none := by rw [hb]; simp [hrb]
      rw [List.map_cons, TauCeti.rowInsert_cons_of_eq_none _ hrb',
        TauCeti.rowInsert_cons_of_eq_none _ hrb, TauCeti.rowInsertIndex_cons_of_eq_none _ hrb',
        TauCeti.rowInsertIndex_cons_of_eq_none _ hrb, hb]
      refine ⟨by simp, rfl, List.pairwise_cons.mpr ⟨fun s hs' u hu v hv hfeq ↦ ?_, hanti.2⟩⟩
      rcases List.mem_cons.mp ((TauCeti.rowBump_perm x row).subset (List.mem_append_left _ hu))
        with rfl | hu'
      · exact hx_rest s hs' v hv hfeq.symm
      · exact hanti.1 s hs' u hu' v hv hfeq
    | some b =>
      have hrb' : (TauCeti.rowBump (f x) (row.map f)).2 = some (f b) := by rw [hb]; simp [hrb]
      have hb_mem : b ∈ row := TauCeti.mem_of_rowBump_snd_eq_some hrb
      obtain ⟨ih1, ih2, ih3⟩ := ih hnd.2.1 (fun r hr ↦ hs r (List.mem_cons_of_mem row hr))
        hanti.2 (fun hm ↦ hnd.2.2 b hb_mem b hm rfl)
        (fun s hs' v hv hfeq ↦ hanti.1 s hs' b hb_mem v hv hfeq.symm)
      rw [List.map_cons, TauCeti.rowInsert_cons_of_eq_some _ hrb',
        TauCeti.rowInsert_cons_of_eq_some _ hrb, TauCeti.rowInsertIndex_cons_of_eq_some _ hrb',
        TauCeti.rowInsertIndex_cons_of_eq_some _ hrb, hb]
      refine ⟨by simp [ih1], by simp [ih2],
        List.pairwise_cons.mpr ⟨fun s hs' u hu v hv hfeq ↦ ?_, ih3⟩⟩
      obtain ⟨_, _, hrow_eq, hres_eq, hle_bef, hxb⟩ :=
        (TauCeti.rowBump_eq_some_iff x b row (TauCeti.rowBump x row).1).mp (Prod.ext rfl hrb)
      rcases List.mem_cons.mp ((TauCeti.flatten_rowInsert_perm b rest).subset
          (List.mem_flatten.mpr ⟨s, hs', hv⟩)) with rfl | hv_rest
      · have hfx_lt_fv : f x < f v := lt_of_le_of_ne (hf hxb.le) fun heq ↦
          lt_asymm hxb (hx_gt row List.mem_cons_self v hb_mem heq.symm)
        rw [hres_eq] at hu; simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with hu_bef | rfl | hu_aft
        · exact absurd hfeq (ne_of_lt ((hf (hle_bef u hu_bef)).trans_lt hfx_lt_fv))
        · exact absurd hfeq (ne_of_lt hfx_lt_fv)
        · have hlt_row := (hs row List.mem_cons_self).sortedLT_of_nodup hnd.1
          rw [hrow_eq, List.sortedLT_append, List.sortedLT_cons] at hlt_row
          exact hlt_row.2.1.1 u hu_aft
      · obtain ⟨s', hs'', hv'⟩ := List.mem_flatten.mp hv_rest
        rcases List.mem_cons.mp ((TauCeti.rowBump_perm x row).subset (List.mem_append_left _ hu))
          with rfl | hu'
        · exact hx_rest s' hs'' v hv' hfeq.symm
        · exact hanti.1 s' hs'' u hu' v hv' hfeq

private lemma robinsonSchensted_map_orderIso_of_nodup {α β : Type*} [LinearOrder α]
    [LinearOrder β] (φ : α ≃o β) {w : List α} (hw : w.Nodup) :
    TauCeti.robinsonSchensted (w.map φ) =
      ((TauCeti.robinsonSchensted w).1.map (List.map φ), (TauCeti.robinsonSchensted w).2) := by
  induction w using List.reverseRecOn with
  | nil => simp [TauCeti.robinsonSchensted_nil]
  | append_singleton w x ih =>
    rw [List.nodup_append] at hw; have hperm := TauCeti.flatten_robinsonSchensted_fst_perm w
    have hnd : (TauCeti.robinsonSchensted w).1.flatten.Nodup := hperm.nodup_iff.mpr hw.1
    have hfresh : x ∉ (TauCeti.robinsonSchensted w).1.flatten :=
      fun hm ↦ hw.2.2 x (hperm.subset hm) x (List.mem_singleton.mpr rfl) rfl
    obtain ⟨hins1, hins2, _⟩ := rowInsert_map_of_colAnti φ.monotone hnd
      (TauCeti.isTableauRows_robinsonSchensted_fst w).sortedLE
      (colAnti_of_nodup_injective φ.injective hnd) hfresh
      fun r hr y hy heq ↦ absurd (φ.injective heq ▸ List.mem_flatten.mpr ⟨r, hr, hy⟩) hfresh
    rw [List.map_append, List.map_singleton, TauCeti.robinsonSchensted_append_singleton,
      TauCeti.robinsonSchensted_append_singleton, ih hw.1, hins1, hins2]

private lemma isRowAbove_map_of_colAnti {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) {r s : List α} (h : r.IsRowAbove s)
    (hanti : ∀ u ∈ r, ∀ v ∈ s, f u = f v → v < u) : (r.map f).IsRowAbove (s.map f) := by
  refine ⟨by simpa using h.length_le, fun j hu hl ↦ ?_⟩
  simp only [List.length_map, List.getElem_map] at hu hl ⊢
  exact lt_of_le_of_ne (hf (h.getElem_lt j hu hl).le) fun heq ↦
    lt_asymm (h.getElem_lt j hu hl) (hanti _ (List.getElem_mem hu) _ (List.getElem_mem hl) heq)

private lemma isTableauRows_map_of_colAnti {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) {rows : List (List α)} (ht : rows.IsTableauRows)
    (hanti : ColAnti f rows) : (rows.map (List.map f)).IsTableauRows := by
  refine ⟨fun hmap ↦ ?_, fun r hr ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hnil⟩ := List.mem_map.mp hmap
    exact ht.nil_notMem (List.map_eq_nil_iff.mp hnil ▸ hr)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact List.sortedLE_iff_pairwise.mpr
      (List.pairwise_map.mpr ((ht.sortedLE s hs).pairwise.imp fun h ↦ hf h))
  · rw [List.isChain_map]; rw [ColAnti] at hanti; induction rows with
    | nil => simp
    | cons r rs ih =>
      rcases rs with _ | ⟨s, rs⟩
      · simp
      · have hc := ht.isChain; rw [List.isChain_cons_cons] at hc ⊢
        rw [List.pairwise_cons] at hanti
        exact ⟨isRowAbove_map_of_colAnti hf hc.1 (hanti.1 s List.mem_cons_self), ih
          ⟨fun h ↦ ht.nil_notMem (List.mem_cons_of_mem r h),
            fun t h' ↦ ht.sortedLE t (List.mem_cons_of_mem r h'), hc.2⟩ hanti.2⟩

private lemma isTableauRows_le_val {N : ℕ} {L : List (List (Fin N))} (hL : L.IsTableauRows) :
    ∀ (i : ℕ) (hi : i < L.length) (c : ℕ) (hc : c < L[i].length), i ≤ (L[i][c]).1 := by
  intro i; induction i with
  | zero => intros; exact Nat.zero_le _
  | succ i ih =>
    intro hi c hc; have hi0 : i < L.length := lt_trans (Nat.lt_succ_self i) hi
    have ha := hL.isRowAbove_getD i
    rw [List.getD_eq_getElem _ _ hi0, List.getD_eq_getElem _ _ hi] at ha
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hi0 c (hc.trans_le ha.length_le))
      (ha.getElem_lt c (hc.trans_le ha.length_le) hc))

private lemma probRowBump_eq_tauRowBump {K : ℕ} (x : Fin K) (r : List (Fin K)) :
    rowBump x r = TauCeti.rowBump x r := by
  induction r with
  | nil => rw [TauCeti.rowBump_nil]; rfl
  | cons y ys ih =>
    change (if x < y then (x :: ys, some y) else let r := rowBump x ys; (y :: r.1, r.2)) = _
    rw [TauCeti.rowBump_cons]; split_ifs <;> simp [ih]

private lemma update_dropLast_eq {N : ℕ} {k : ℕ} (hk : k < N) {rows rows' : Fin N → List (Fin N)}
    {r : List (Fin N)} {x : Fin N} (hfk : rows ⟨k, hk⟩ = r) (hrow_k : rows' ⟨k, hk⟩ = r ++ [x])
    (hbelow : ∀ i : Fin N, i.1 < k → rows' i = rows i)
    (hafter : ∀ i : Fin N, k < i.1 → rows' i = rows i) :
    Function.update rows' ⟨k, hk⟩ (rows' ⟨k, hk⟩).dropLast = rows := by
  funext i; by_cases hi : i = ⟨k, hk⟩
  · subst hi; simp [hrow_k, hfk]
  · rw [Function.update_of_ne hi]
    exact (lt_or_gt_of_ne fun h ↦ hi (Fin.ext h)).elim (hbelow i) (hafter i)

private lemma uninsertRows_rowInsert {N : ℕ} (l : List (List (Fin N))) (k : ℕ)
    (rows rows' : Fin N → List (Fin N)) (x : Fin N) (hs : ∀ r ∈ l, r.SortedLE)
    (hbelow : ∀ i : Fin N, i.1 < k → rows' i = rows i)
    (hag : ∀ i : Fin N, k ≤ i.1 → rows i = l.getD (i.1 - k) [])
    (hag' : ∀ i : Fin N, k ≤ i.1 → rows' i = (TauCeti.rowInsert x l).getD (i.1 - k) [])
    (endRow : Fin N) (hend : endRow.1 = k + TauCeti.rowInsertIndex x l)
    (hne : rows' endRow ≠ []) :
    uninsertRows (Function.update rows' endRow (rows' endRow).dropLast)
      endRow.1 ((rows' endRow).getLast hne) = uninsertRows rows k x := by
  induction l generalizing k rows rows' x with
  | nil =>
    simp only [TauCeti.rowInsertIndex_nil, add_zero] at hend
    have hk : k < N := hend ▸ endRow.2; obtain rfl : endRow = ⟨k, hk⟩ := Fin.ext hend
    have hrow_k : rows' ⟨k, hk⟩ = [x] := by simpa [TauCeti.rowInsert_nil] using hag' ⟨k, hk⟩ le_rfl
    have hupd := update_dropLast_eq hk (hag ⟨k, hk⟩ le_rfl) hrow_k hbelow fun i hgt ↦ by
      rw [hag i hgt.le, hag' i hgt.le, TauCeti.rowInsert_nil, List.getD_nil,
        show i.1 - k = (i.1 - (k + 1)) + 1 by omega]; rfl
    simp_rw [hupd, hrow_k, List.getLast_singleton]
  | cons row rest ih =>
    have hk : k < N := (by omega)
    have hfk : rows ⟨k, hk⟩ = row := by simpa using hag ⟨k, hk⟩ le_rfl
    cases hrb : (TauCeti.rowBump x row).2 with
    | none =>
      rw [TauCeti.rowInsertIndex_cons_of_eq_none rest hrb, add_zero] at hend
      obtain rfl : endRow = ⟨k, hk⟩ := Fin.ext hend
      have hrl : (TauCeti.rowBump x row).1 = row ++ [x] :=
        (TauCeti.rowBump_of_forall_le x row
          ((TauCeti.rowBump_snd_eq_none_iff x row).mp hrb)) ▸ rfl
      have hins : TauCeti.rowInsert x (row :: rest) = (row ++ [x]) :: rest := by
        rw [TauCeti.rowInsert_cons_of_eq_none rest hrb, hrl]
      have hrow_k : rows' ⟨k, hk⟩ = row ++ [x] := by simpa [hins] using hag' ⟨k, hk⟩ le_rfl
      have hupd := update_dropLast_eq hk hfk hrow_k hbelow fun i hgt ↦ by
        rw [hag i hgt.le, hag' i hgt.le, hins, show i.1 - k = (i.1 - (k + 1)) + 1 by omega]; rfl
      simp_rw [hupd, hrow_k, List.getLast_append_singleton]
    | some b =>
      have hidx := TauCeti.rowInsertIndex_cons_of_eq_some rest hrb
      have hins : TauCeti.rowInsert x (row :: rest) =
          (TauCeti.rowBump x row).1 :: TauCeti.rowInsert b rest :=
        TauCeti.rowInsert_cons_of_eq_some rest hrb
      let rows_mid := Function.update rows ⟨k, hk⟩ (TauCeti.rowBump x row).1
      have ih_res := ih (k + 1) rows_mid rows' b (fun r hr ↦ hs r (List.mem_cons_of_mem row hr))
        (fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq <;> dsimp only [rows_mid]
          · rw [Function.update_of_ne fun h ↦ by rw [h] at hlt; exact Nat.lt_irrefl _ hlt]
            exact hbelow i hlt
          · obtain rfl : i = ⟨k, hk⟩ := Fin.ext heq; rw [Function.update_self]
            simpa [hins] using hag' ⟨k, hk⟩ le_rfl)
        (fun i hi ↦ by
          dsimp only [rows_mid]
          rw [Function.update_of_ne fun h ↦ by rw [h] at hi; exact Nat.not_succ_le_self k hi,
            hag i (Nat.le_of_succ_le hi), show i.1 - k = (i.1 - (k + 1)) + 1 by omega]; rfl)
        (fun i hi ↦ by
          rw [hag' i (Nat.le_of_succ_le hi), hins, show i.1 - k = (i.1 - (k + 1)) + 1 by omega]
          rfl) (by omega) hne
      have hunb_step : uninsertRows rows_mid (k + 1) b = uninsertRows rows k x := by
        change (if hk' : k < N then match rowUnbump b (rows_mid ⟨k, hk'⟩) with
          | (r', some x') => uninsertRows (Function.update rows_mid ⟨k, hk'⟩ r') k x'
          | (_, none) => (rows_mid, b) else (rows_mid, b)) = _
        have hrb_prob := probRowBump_eq_tauRowBump x row
        have hunb : rowUnbump b (rows_mid ⟨k, hk⟩) = (row, some x) := by
          simp only [rows_mid, Function.update_self, ← hrb_prob]
          exact rowUnbump_rowBump (hs row List.mem_cons_self).pairwise (hrb_prob ▸ hrb)
        rw [dite_eq_left hk, hunb]
        exact congrArg (fun rs ↦ uninsertRows rs k x) (funext fun i ↦ by
          by_cases hi : i = ⟨k, hk⟩; · subst hi; simp [rows_mid, hfk]
          · simp [rows_mid, Function.update_of_ne hi])
      exact ih_res.trans hunb_step

private lemma ssyt_insert_eq_rowInsert {N : ℕ} (T : SSYT N N) (l : List (List (Fin N)))
    (hl_tab : l.IsTableauRows) (hl_rows : ∀ i : Fin N, T.rows i = l.getD i.1 []) (x : Fin N) :
    ∃ hend : TauCeti.rowInsertIndex x l < N,
      (∀ i : Fin N, (T.insert x).1.rows i = (TauCeti.rowInsert x l).getD i.1 []) ∧
      (T.insert x).2 = ⟨TauCeti.rowInsertIndex x l, hend⟩ := by
  let l' := TauCeti.rowInsert x l; have hl'_tab : l'.IsTableauRows := hl_tab.rowInsert x
  let endIdx := TauCeti.rowInsertIndex x l
  have hend_len : endIdx < l'.length := by
    rw [TauCeti.length_rowInsert]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have h0 : 0 < l'[endIdx].length :=
    List.length_pos_iff.mpr fun hnil ↦ hl'_tab.nil_notMem (hnil ▸ List.getElem_mem hend_len)
  have hlt : endIdx < N :=
    lt_of_le_of_lt (isTableauRows_le_val hl'_tab endIdx hend_len 0 h0) (l'[endIdx][0]'h0).2
  let endRow : Fin N := ⟨endIdx, hlt⟩
  let P' : SSYT N N :=
    { rows := fun i ↦ l'.getD i.1 []
      row_sorted := fun i ↦ by
        by_cases hi : i.1 < l'.length
        · rw [List.getD_eq_getElem _ _ hi]
          exact (hl'_tab.sortedLE _ (List.getElem_mem hi)).pairwise
        · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; exact List.Pairwise.nil
      col_strict := rowColStrict_of_adj fun m hm c hcs ↦ by
        have ha := hl'_tab.isRowAbove_getD m
        exact ⟨hcs.trans_le ha.length_le, ha.getElem_lt c (hcs.trans_le ha.length_le) hcs⟩ }
  have hneP' : P'.rows endRow ≠ [] := by
    change l'.getD endIdx [] ≠ []; rw [List.getD_eq_getElem _ _ hend_len]
    exact List.length_pos_iff.mp h0
  have hcorP' : ∀ j : Fin N, endRow < j → P'.shape j < P'.shape endRow := fun j hj ↦ by
    have hsucc := TauCeti.length_getD_succ_rowInsertIndex_lt hl_tab.sortedGE_map_length x
    have hj_le : endIdx + 1 ≤ j.1 := Nat.succ_le_of_lt hj
    have hant := P'.shape_antitone (a := ⟨endIdx + 1, lt_of_le_of_lt hj_le j.2⟩) (b := j)
      (Fin.mk_le_mk.mpr hj_le)
    change (P'.rows j).length ≤ (P'.rows ⟨endIdx + 1, lt_of_le_of_lt hj_le j.2⟩).length at hant
    exact lt_of_le_of_lt hant hsucc
  have hunb_raw := uninsertRows_rowInsert l 0 T.rows P'.rows x hl_tab.sortedLE
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (fun i _ ↦ by simpa using hl_rows i)
    (fun _ _ ↦ rfl) endRow (Nat.zero_add _).symm (by simpa [P'] using hneP')
  have hunb_eq : P'.uninsert endRow hneP' hcorP' = (T, x) := by
    have h1 : (P'.uninsert endRow hneP' hcorP').1.rows = T.rows := congrArg Prod.fst hunb_raw
    have h2 : (P'.uninsert endRow hneP' hcorP').2 = x := congrArg Prod.snd hunb_raw
    exact Prod.ext (SSYT.ext h1) h2
  have hins := SSYT.insert_uninsert P' endRow hneP' hcorP'; rw [hunb_eq] at hins
  exact ⟨hlt, fun i ↦ congrArg (fun p : SSYT N N × Fin N ↦ p.1.rows i) hins,
    congrArg Prod.snd hins⟩

private lemma matrixToBiword_eq_ofFn {M N : ℕ} (A : Fin M → Fin N → ℕ) : matrixToBiword A =
    List.ofFn (fun t : Fin (rowList A).length ↦ ((eRow A t).1, (eRow A t).2.1)) := by
  have h1 : (rowList A).map (fun x : Entry A ↦ (x.1, x.2.1)) = matrixToBiword A := by
    change _ = (List.finRange M).flatMap fun r ↦
      (List.finRange N).flatMap fun c ↦ List.replicate (A r c) (r, c)
    simp only [rowList, List.map_flatMap]; congr 1; funext r; congr 1; funext c
    simp [List.map_map, Function.comp_def, List.map_const']
  rw [← h1]; refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  simp only [List.getElem_map, List.getElem_ofFn]; rfl

private lemma rskFold_take_eq_robinsonSchensted {M N : ℕ} (hM : 0 < M) (A : Fin M → Fin N → ℕ)
    (t : ℕ) (ht : t ≤ (rowList A).length) :
    let w := (List.ofFn (stdPerm A)).take t; let Pσ := (TauCeti.robinsonSchensted w).1
    ColAnti (colOf A) Pσ ∧ (∀ z ∈ Pσ.flatten, z ∈ w) ∧
      (∀ i : Fin N, (rskFold ((matrixToBiword A).take t)).1.rows i =
        (Pσ.map (List.map (colOf A))).getD i.1 []) ∧
      (∀ k : Fin N, (rskFold ((matrixToBiword A).take t)).2 k =
        ((List.range t).filter fun s ↦ decide ((if hs : s < (rowList A).length then
            (TauCeti.robinsonSchensted (List.ofFn (stdPerm A))).2[s]'(by simpa using hs)
            else 0) = k.1)).map fun s ↦
          if hs : s < (rowList A).length then (eRow A ⟨s, hs⟩).1 else ⟨0, hM⟩) := by
  induction t with
  | zero =>
    dsimp only; rw [List.take_zero, TauCeti.robinsonSchensted_nil]
    exact ⟨List.Pairwise.nil, fun _ h ↦ by simp at h, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨ih_anti, ih_mem, ih_P, ih_Q⟩ := ih (Nat.le_of_succ_le ht)
    have ht' : t < (rowList A).length := ht
    -- Step 1: Decompose prefix takes of `stdPerm A` and `matrixToBiword A` at step `t + 1`.
    let w₀ := (List.ofFn (stdPerm A)).take t; let x := stdPerm A ⟨t, ht'⟩
    have hw_step : (List.ofFn (stdPerm A)).take (t + 1) = w₀ ++ [x] := by
      rw [List.take_succ_eq_append_getElem (by simpa using ht')]; simp [w₀, x]
    have hbw_step : (matrixToBiword A).take (t + 1) =
        (matrixToBiword A).take t ++ [((eRow A ⟨t, ht'⟩).1, (eRow A ⟨t, ht'⟩).2.1)] := by
      have hl : t < (matrixToBiword A).length := by rw [matrixToBiword_eq_ofFn]; simpa using ht'
      have hget : (matrixToBiword A)[t]'hl = ((eRow A ⟨t, ht'⟩).1, (eRow A ⟨t, ht'⟩).2.1) := by
        simp [matrixToBiword_eq_ofFn]
      simpa [hget] using List.take_succ_eq_append_getElem (l := matrixToBiword A) (i := t) hl
    -- Step 2: Establish freshness and column anti-monotonicity for inserting `x`.
    have htab := TauCeti.isTableauRows_robinsonSchensted_fst w₀
    have hnd_P : (TauCeti.robinsonSchensted w₀).1.flatten.Nodup :=
      (TauCeti.flatten_robinsonSchensted_fst_perm w₀).nodup_iff.mpr
        ((List.nodup_ofFn.mpr (stdPerm A).injective).sublist (List.take_sublist t _))
    have hlt_of_mem {z : Fin (rowList A).length}
        (hz : z ∈ (TauCeti.robinsonSchensted w₀).1.flatten) :
        ∃ s : Fin (rowList A).length, s.1 < t ∧ stdPerm A s = z := by
      obtain ⟨s, hs, hget⟩ := List.mem_iff_getElem.mp (ih_mem z hz)
      rw [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_succ_le ht)] at hs
      rw [List.getElem_take, List.getElem_ofFn] at hget
      exact ⟨⟨s, Nat.lt_of_lt_of_le hs (Nat.le_of_succ_le ht)⟩, hs, hget⟩
    have hx_fresh : x ∉ (TauCeti.robinsonSchensted w₀).1.flatten := fun hm ↦ by
      obtain ⟨s, hs, hget⟩ := hlt_of_mem hm
      have := congrArg Fin.val ((stdPerm A).injective hget); dsimp at this; omega
    have hx_gt : ∀ r ∈ (TauCeti.robinsonSchensted w₀).1, ∀ y ∈ r, colOf A y = colOf A x → y < x :=
      fun r hr y hy hcol ↦ by
        obtain ⟨s, hs, hget⟩ := hlt_of_mem (List.mem_flatten.mpr ⟨r, hr, hy⟩)
        rw [← hget] at hcol ⊢; exact stdPerm_lt_of_col_eq A (Fin.mk_lt_mk.mpr hs) hcol
    -- Step 3: Transport insertion along `colOf A` and match `rskFold` on `P` and `Q`.
    obtain ⟨hins_map, hins_idx, hins_anti⟩ :=
      rowInsert_map_of_colAnti (monotone_colOf A) hnd_P htab.sortedLE ih_anti hx_fresh hx_gt
    let P₀ := (rskFold ((matrixToBiword A).take t)).1
    let Q₀ := (rskFold ((matrixToBiword A).take t)).2
    obtain ⟨_, hstep_rows, hstep_end⟩ := ssyt_insert_eq_rowInsert P₀ _
      (isTableauRows_map_of_colAnti (monotone_colOf A) htab ih_anti) ih_P (colOf A x)
    have hrec_eq : (TauCeti.robinsonSchensted (List.ofFn (stdPerm A))).2[t]'(by simpa using ht') =
        TauCeti.rowInsertIndex x (TauCeti.robinsonSchensted w₀).1 := by
      rw [TauCeti.getElem_robinsonSchensted_snd]; simp [w₀, x]
    have hfold_step : ∀ (u : List (Fin M × Fin N)) (rc : Fin M × Fin N),
        rskFold (u ++ [rc]) = rskStep (rskFold u) rc := fun u rc ↦ List.foldl_concat _ _ _ _
    dsimp only; rw [hw_step, TauCeti.robinsonSchensted_append_singleton]
    refine ⟨hins_anti, fun z hz ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
    · rcases List.mem_cons.mp ((TauCeti.flatten_rowInsert_perm x _).subset hz) with rfl | hz'
      · simp
      · exact List.mem_append_left _ (ih_mem z hz')
    · rw [hbw_step, hfold_step]; change (P₀.insert (eRow A ⟨t, ht'⟩).2.1).1.rows i = _
      rw [← colOf_stdPerm A ⟨t, ht'⟩, hstep_rows i, hins_map]
    · rw [hbw_step, hfold_step]
      change Function.update Q₀ (P₀.insert (eRow A ⟨t, ht'⟩).2.1).2
        (Q₀ (P₀.insert (eRow A ⟨t, ht'⟩).2.1).2 ++ [(eRow A ⟨t, ht'⟩).1]) k = _
      have hend : (P₀.insert (eRow A ⟨t, ht'⟩).2.1).2.1 =
          TauCeti.rowInsertIndex x (TauCeti.robinsonSchensted w₀).1 := by
        rw [← colOf_stdPerm A ⟨t, ht'⟩]; exact (congrArg Fin.val hstep_end).trans hins_idx
      rw [List.range_succ, List.filter_append, List.map_append]
      by_cases hk : (P₀.insert (eRow A ⟨t, ht'⟩).2.1).2 = k
      · rw [hk, Function.update_self]; dsimp only [Q₀]
        rw [ih_Q k, List.filter_singleton, dite_eq_left ht', hrec_eq, ← hend,
          congrArg Fin.val hk, decide_eq_true rfl, Bool.cond_true, List.map_singleton,
          dite_eq_left ht']
      · have hne : TauCeti.rowInsertIndex x (TauCeti.robinsonSchensted w₀).1 ≠ k.1 :=
          fun h ↦ hk (Fin.ext (hend.trans h))
        rw [Function.update_of_ne (Ne.symm hk)]; dsimp only [Q₀]
        rw [ih_Q k, List.filter_singleton, dite_eq_left ht', hrec_eq, decide_eq_false hne,
          Bool.cond_false, List.map_nil, List.append_nil]

private lemma mem_getD_iff_findIdx? {α : Type*} [DecidableEq α] {L : List (List α)}
    (hnd : L.flatten.Nodup) (x : α) (k : ℕ) :
    x ∈ L.getD k [] ↔ L.findIdx? (fun row ↦ decide (x ∈ row)) = some k := by
  induction L generalizing k with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd; cases k with
    | zero => by_cases hx : x ∈ r <;> simp [hx, List.findIdx?_cons]
    | succ k' =>
      simp only [List.getD_cons_succ, List.findIdx?_cons]; by_cases hx : x ∈ r
      · simp only [decide_eq_true hx]; refine ⟨fun hmem ↦ ?_, fun h ↦ by cases h⟩
        by_cases hlt : k' < rs.length
        · rw [List.getD_eq_getElem _ _ hlt] at hmem
          exact absurd (List.mem_flatten.mpr ⟨rs[k'], List.getElem_mem hlt, hmem⟩)
            fun hm ↦ hnd.2.2 x hx x hm rfl
        · rw [List.getD_eq_default _ _ (not_lt.mp hlt)] at hmem; simp at hmem
      · simp only [decide_eq_false hx]; rw [ih hnd.2.1 k']
        cases rs.findIdx? (fun row ↦ decide (x ∈ row)) <;> simp

private lemma getD_map_nil {α β : Type*} (f : α → β) (l : List (List α)) (k : ℕ) :
    (l.map (List.map f)).getD k [] = (l.getD k []).map f := by
  induction l generalizing k with
  | nil => simp
  | cons _ _ ih => cases k with | zero => simp | succ k' => exact ih k'

private lemma nodup_getD_of_flatten {α : Type*} {L : List (List α)} (hnd : L.flatten.Nodup)
    (k : ℕ) : (L.getD k []).Nodup := by
  induction L generalizing k with
  | nil => simp
  | cons a as ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    cases k with | zero => exact hnd.1 | succ k' => exact ih hnd.2.1 k'

private theorem rskEquiv_transpose_left {M N : ℕ} (A : Fin M → Fin N → ℕ) (k : ℕ) :
    (if hk : k < M then (rskEquiv N M fun c r ↦ A r c).1.1.rows ⟨k, hk⟩ else []) =
      (if hk : k < N then (rskEquiv M N A).1.2.rows ⟨k, hk⟩ else []) := by
  by_cases hkM : k < M
  · by_cases hkN : k < N
    · rw [dite_eq_left hkM, dite_eq_left hkN]
      -- Step 1: Express `P(Aᵀ)` and `Q(A)` via `stdPerm B` and `stdPerm A`.
      have hMpos : 0 < M := Nat.zero_lt_of_lt hkM; have hNpos : 0 < N := Nat.zero_lt_of_lt hkN
      let B := fun c r ↦ A r c; let K := (rowList A).length
      have hPB :=
        (rskFold_take_eq_robinsonSchensted hNpos B (rowList B).length le_rfl).2.2.1 ⟨k, hkM⟩
      have hQA := (rskFold_take_eq_robinsonSchensted hMpos A K le_rfl).2.2.2 ⟨k, hkN⟩
      rw [List.take_of_length_le (by rw [matrixToBiword_eq_ofFn]; simp)] at hPB
      rw [List.take_of_length_le (by rw [matrixToBiword_eq_ofFn]; simp [K])] at hQA
      change (rskFold (matrixToBiword B)).1.rows ⟨k, hkM⟩ =
        (rskFold (matrixToBiword A)).2 ⟨k, hkN⟩
      rw [hPB, hQA]
      -- Step 2: Identify `stdPerm B` with `(stdPerm A)⁻¹` via `φ`.
      let φ : Fin K ≃o Fin (rowList B).length := Fin.castOrderIso (length_rowList_transpose A)
      have hstdB : List.ofFn (stdPerm B) = (List.ofFn ⇑(stdPerm A)⁻¹).map φ := by
        refine List.ext_getElem (by simp [K, B, length_rowList_transpose A]) fun i hi₁ _ ↦ ?_
        simp only [List.getElem_ofFn, List.getElem_map]
        have hi' : i < (rowList fun c r ↦ A r c).length := by simpa [B] using hi₁
        exact (stdPerm_transpose A ⟨i, hi'⟩).trans (congrArg (φ ∘ ⇑(stdPerm A)⁻¹) (Fin.ext rfl))
      rw [List.take_of_length_le (by simp), hstdB, robinsonSchensted_map_orderIso_of_nodup φ
        (List.nodup_ofFn.mpr (stdPerm A)⁻¹.injective), getD_map_nil, getD_map_nil, List.map_map]
      have hcol_φ : ∀ s : Fin K, colOf B (φ s) = (eRow A s).1 := fun s ↦ by
        simp [colOf, eCol, φ, swapEntry, B]
      have hrow_map : (((TauCeti.robinsonSchensted (List.ofFn ⇑(stdPerm A)⁻¹)).1.getD k []).map
          (colOf B ∘ ⇑φ)) =
          (((TauCeti.robinsonSchensted (List.ofFn ⇑(stdPerm A)⁻¹)).1.getD k []).map Fin.val).map
            (fun s ↦ if hs : s < K then (eRow A ⟨s, hs⟩).1 else ⟨0, hMpos⟩) := by
        rw [List.map_map]
        exact List.map_congr_left fun s _ ↦ by simp [hcol_φ s, dite_eq_left s.2]
      rw [hrow_map]; congr 1
      -- Step 3: Compare the two strictly increasing `ℕ`-lists via permutation RS symmetry.
      let Pinv := (TauCeti.robinsonSchensted (List.ofFn ⇑(stdPerm A)⁻¹)).1
      have htab_inv := TauCeti.isTableauRows_robinsonSchensted_fst (List.ofFn ⇑(stdPerm A)⁻¹)
      have hnd_inv : Pinv.flatten.Nodup :=
        (TauCeti.flatten_robinsonSchensted_fst_perm _).nodup_iff.mpr
          (List.nodup_ofFn.mpr (stdPerm A)⁻¹.injective)
      have hsort_row : (Pinv.getD k []).Pairwise (· < ·) := by
        by_cases hklen : k < Pinv.length
        · rw [List.getD_eq_getElem _ _ hklen]
          exact ((htab_inv.sortedLE _ (List.getElem_mem hklen)).sortedLT_of_nodup
            (List.getD_eq_getElem _ _ hklen ▸ nodup_getD_of_flatten hnd_inv k)).pairwise
        · rw [List.getD_eq_default _ _ (not_lt.mp hklen)]; exact List.Pairwise.nil
      have hpw_lhs : (List.map Fin.val (Pinv.getD k [])).Pairwise (· < ·) :=
        List.pairwise_map.mpr (hsort_row.imp fun h ↦ h)
      have hpw_rhs : ((List.range K).filter fun s ↦ decide ((if hs : s < K then
          (TauCeti.robinsonSchensted (List.ofFn (stdPerm A))).2[s]'(by simpa using hs)
          else 0) = k)).Pairwise (· < ·) := List.pairwise_lt_range.filter _
      have hsym (x : Fin K) : Pinv.findIdx? (fun row ↦ decide (x ∈ row)) =
          some ((TauCeti.robinsonSchensted (List.ofFn ⇑(stdPerm A))).2[x.1]'(by simp [K])) := by
        simpa [Pinv, inv_inv] using
          Equiv.Perm.findIdx?_robinsonSchensted_ofFn_eq_some (stdPerm A)⁻¹ x
      refine List.Pairwise.eq_of_mem_iff hpw_lhs hpw_rhs fun s ↦ ?_
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]; constructor
      · rintro ⟨x, hx, rfl⟩; refine ⟨x.2, ?_⟩; rw [dite_eq_left x.2]
        exact Option.some.inj ((hsym x).symm.trans ((mem_getD_iff_findIdx? hnd_inv x k).mp hx))
      · rintro ⟨hs, hrec⟩; rw [dite_eq_left hs] at hrec
        exact ⟨⟨s, hs⟩, (mem_getD_iff_findIdx? hnd_inv ⟨s, hs⟩ k).mpr
          ((hsym ⟨s, hs⟩).trans (congrArg some hrec)), rfl⟩
    · rw [dite_eq_left hkM, dite_eq_right hkN]
      have hnilQ : (rskEquiv N M fun c r ↦ A r c).1.2.rows ⟨k, hkM⟩ = [] :=
        SSYT.rows_eq_nil_of_le _ (not_lt.mp hkN)
      have hlen := congrFun (rskEquiv N M fun c r ↦ A r c).2 ⟨k, hkM⟩
      simp only [SSYT.shape_def, hnilQ, List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero hlen
  · rw [dite_eq_right hkM]; by_cases hkN : k < N
    · rw [dite_eq_left hkN]
      exact (SSYT.rows_eq_nil_of_le (rskEquiv M N A).1.2 (not_lt.mp hkM)).symm
    · rw [dite_eq_right hkN]

/-- **Full RSK transpose symmetry**: transposing `A : Fin M → Fin N → ℕ` exchanges the insertion
tableau `P` and the recording tableau `Q` (row-by-row, extended by `[]` past row bounds). -/
theorem rskEquiv_transpose {M N : ℕ} (A : Fin M → Fin N → ℕ) :
    (∀ k : ℕ,
        (if hk : k < M then (rskEquiv N M fun c r ↦ A r c).1.1.rows ⟨k, hk⟩ else []) =
        (if hk : k < N then (rskEquiv M N A).1.2.rows ⟨k, hk⟩ else [])) ∧
    (∀ k : ℕ,
        (if hk : k < M then (rskEquiv N M fun c r ↦ A r c).1.2.rows ⟨k, hk⟩ else []) =
        (if hk : k < N then (rskEquiv M N A).1.1.rows ⟨k, hk⟩ else [])) :=
  ⟨fun k ↦ rskEquiv_transpose_left A k,
    fun k ↦ (rskEquiv_transpose_left (fun c r ↦ A r c) k).symm⟩

/-- **Square-matrix RSK transpose symmetry**: for `A : Fin N → Fin N → ℕ`, transposing `A`
exchanges `P` and `Q` as `SSYT N N` tableaux: `(P(Aᵀ), Q(Aᵀ)) = (Q(A), P(A))`. -/
theorem rskEquiv_transpose_square {N : ℕ} (A : Fin N → Fin N → ℕ) :
    (rskEquiv N N fun c r ↦ A r c).1.1 = (rskEquiv N N A).1.2 ∧
      (rskEquiv N N fun c r ↦ A r c).1.2 = (rskEquiv N N A).1.1 := by
  obtain ⟨h1, h2⟩ := rskEquiv_transpose A
  refine ⟨SSYT.ext (funext fun i ↦ ?_), SSYT.ext (funext fun i ↦ ?_)⟩
  · simpa [i.2] using h1 i.1
  · simpa [i.2] using h2 i.1

end RSKTranspose

/-! ### 4. Concrete Non-Degenerate Sanity Example -/

-- Non-degenerate `2 × 2` RSK transpose sanity example with two-row bumping, `P(A) ≠ Q(A)`,
-- `P(Aᵀ) = Q(A)`, and `Q(Aᵀ) = P(A)`.
example :
    let A : Fin 2 → Fin 2 → ℕ :=
      fun r c ↦ if r = 0 then (if c = 0 then 0 else 2) else (if c = 0 then 1 else 1)
    (rskEquiv 2 2 A).1.1 ≠ (rskEquiv 2 2 A).1.2 ∧ (rskEquiv 2 2 A).1.1.rows 1 = [1] ∧
      (rskEquiv 2 2 fun c r ↦ A r c).1.1 = (rskEquiv 2 2 A).1.2 ∧
      (rskEquiv 2 2 fun c r ↦ A r c).1.2 = (rskEquiv 2 2 A).1.1 := by
  intro A; obtain ⟨h1, h2⟩ := rskEquiv_transpose_square A
  have hP0 : (rskEquiv 2 2 A).1.1.entryCount 0 = 1 := by rw [rskEquiv_P_entryCount]; decide
  have hQ0 : (rskEquiv 2 2 A).1.2.entryCount 0 = 2 := by rw [rskEquiv_Q_entryCount]; decide
  have hne : (rskEquiv 2 2 A).1.1 ≠ (rskEquiv 2 2 A).1.2 := fun h ↦ by
    have := congrArg (fun T : SSYT 2 2 ↦ T.entryCount 0) h; omega
  let W : ℕ → ℕ → ℝ := fun i j ↦ if hi : 1 ≤ i ∧ i ≤ 2 then if hj : 1 ≤ j ∧ j ≤ 2 then
    (A ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ : ℝ) else 0 else 0
  have hW12 : directedLastPassageTime W 1 2 = 2 := by
    rw [directedLastPassageTime_one_succ, directedLastPassageTime_one_one]; norm_num [W, A]
  have hW21 : directedLastPassageTime W 2 1 = 1 := by
    rw [directedLastPassageTime_succ_one, directedLastPassageTime_one_one]; norm_num [W, A]
  have hW22 : directedLastPassageTime W 2 2 = 3 := by
    rw [directedLastPassageTime_succ_succ, hW12, hW21]; norm_num [W, A]
  have hsh0 : (rskEquiv 2 2 A).1.1.shape 0 = 3 := Nat.cast_injective (R := ℝ) (by
    simpa using (rskEquiv_firstRow_eq_directedLastPassageTime
      (by decide : 0 < 2) (by decide : 0 < 2) A).trans hW22)
  have hwt : (rskEquiv 2 2 A).1.1.weight = 4 := by rw [rskEquiv_weight]; decide
  have hlen1 : ((rskEquiv 2 2 A).1.1.rows 1).length = 1 := by
    have hsum : (rskEquiv 2 2 A).1.1.weight =
        (rskEquiv 2 2 A).1.1.shape 0 + (rskEquiv 2 2 A).1.1.shape 1 := by
      rw [SSYT.weight_eq_sum_shape, Fin.sum_univ_two]
    rw [hwt, hsh0] at hsum; change 4 = 3 + ((rskEquiv 2 2 A).1.1.rows 1).length at hsum; omega
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
  have hx1 : x = 1 := Fin.ext (by
    have hle := (rskEquiv 2 2 A).1.1.le_val_of_mem 1 (hx ▸ List.mem_cons_self)
    dsimp at hle; omega)
  exact ⟨hne, hx.trans (congrArg (· :: []) hx1), h1, h2⟩

end PaperLib.Combinatorics.SymmetricFunction
