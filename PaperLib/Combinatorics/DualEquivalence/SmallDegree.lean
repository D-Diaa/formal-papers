/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DualEquivalence.Graph
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Transpose Symmetry and Small-Degree Classification of Dual Equivalence Graphs

Transpose / sign-negation symmetry for standard dual equivalence graphs and Assaf's small-degree
classification (`1 ≤ n ≤ 5`):

1. **Transpose symmetry**: transposition of standard Young tableaux induces an isomorphism of
   signed colored graphs `(stdDualEquivGraph μ).negateSig ≃ stdDualEquivGraph μ.conjugate`.
2. **Uniqueness of standard isomorphisms**: any two `SignedColoredGraphIso G (stdDualEquivGraph μ)`
   are equal (`DualEquivalence.SignedColoredGraphIso.unique_to_stdDualEquivGraph`).
3. **Small-degree classification (`1 ≤ n ≤ 5`)**: every nonempty connected dual equivalence graph
   of degree `1 ≤ n ≤ 5` is uniquely isomorphic to `stdDualEquivGraph μ` for a unique partition
   `μ : Nat.Partition n` (`DualEquivalence.existsUnique_iso_stdDualEquivGraph_of_le_five`).

## Main declarations

- `DualEquivalence.stdDualEquivGraphNegateSigIso`
- `DualEquivalence.SignedColoredGraphIso.unique_to_stdDualEquivGraph`
- `DualEquivalence.existsUnique_iso_stdDualEquivGraph_of_le_five`
- `DualEquivalence.smallDegree_nontrivial_witness`
-/

public section

namespace DualEquivalence

open Finset SimpleGraph TauCeti

/-! ### Transpose symmetry of standard dual equivalence graphs -/

section TransposeSymmetry

private theorem sytReadingPos_transpose_rev {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {a b : Fin μ.card} (hab : a.1 < b.1) (hgap : b.1 ≤ a.1 + 2) :
    (sytReadingWord T.transpose).symm ⟨b.1, by rw [YoungDiagram.card_transpose]; exact b.2⟩ <
      (sytReadingWord T.transpose).symm ⟨a.1, by rw [YoungDiagram.card_transpose]; exact a.2⟩ ↔
    (sytReadingWord T).symm a < (sytReadingWord T).symm b := by
  have hcard : μ.transpose.card = μ.card := YoungDiagram.card_transpose μ
  let a' : Fin μ.transpose.card := ⟨a.1, by omega⟩
  let b' : Fin μ.transpose.card := ⟨b.1, by omega⟩
  set ra := T.toTableau.rowIndex a; set ca := T.toTableau.colIndex a
  set rb := T.toTableau.rowIndex b; set cb := T.toTableau.colIndex b
  have hma : (ra, ca) ∈ μ := T.toTableau.rowIndex_colIndex_mem a
  have hmb : (rb, cb) ∈ μ := T.toTableau.rowIndex_colIndex_mem b
  have hval_cell (x : Fin μ.card) :
      T ⟨(T.toTableau.rowIndex x, T.toTableau.colIndex x),
        T.toTableau.rowIndex_colIndex_mem x⟩ = x := by
    rw [show (⟨(T.toTableau.rowIndex x, T.toTableau.colIndex x),
          T.toTableau.rowIndex_colIndex_mem x⟩ : ↥μ.cells) = T.toTableau.symm x from
        Subtype.ext (Prod.ext (YoungTableau.rowIndex_def _ x) (YoungTableau.colIndex_def _ x))]
    exact T.toTableau.apply_symm_apply x
  have hrt (x : Fin μ.card) :
      (T.transpose.toTableau.rowIndex ⟨x.1, by omega⟩,
       T.transpose.toTableau.colIndex ⟨x.1, by omega⟩) =
      (T.toTableau.colIndex x, T.toTableau.rowIndex x) := by
    simp [StandardYoungTableau.transpose_toTableau]
  rw [Fin.lt_def, Fin.lt_def, sytReadingWord_symm_apply_val, sytReadingWord_symm_apply_val,
    sytReadingWord_symm_apply_val, sytReadingWord_symm_apply_val,
    sytReadingPos_lt_iff (T.transpose.toTableau.rowIndex_colIndex_mem b')
      (T.transpose.toTableau.rowIndex_colIndex_mem a'),
    sytReadingPos_lt_iff hma hmb,
    congrArg Prod.fst (hrt a), congrArg Prod.snd (hrt a),
    congrArg Prod.fst (hrt b), congrArg Prod.snd (hrt b)]
  have hnot_both_le : ¬ (rb ≤ ra ∧ cb ≤ ca) := by
    rintro ⟨hr, hc⟩
    rcases eq_or_lt_of_le hr with hre | hrl <;> rcases eq_or_lt_of_le hc with hce | hcl
    · have := congrArg Fin.val (T.toTableau.rowIndex_colIndex_injective (Prod.ext hre hce)); omega
    · have := Fin.lt_def.mp (T.lt_of_colIndex_lt hre hcl); omega
    · have := Fin.lt_def.mp (T.lt_of_rowIndex_lt hce hrl); omega
    · have hm := μ.up_left_mem hrl.le le_rfl hma
      have hx1 : b < T ⟨(rb, ca), hm⟩ := by rw [← hval_cell b]; exact T.row_strict hcl hm
      have hx2 : T ⟨(rb, ca), hm⟩ < a := by rw [← hval_cell a]; exact T.col_strict hrl hma
      exact absurd (Fin.lt_def.mp (hx1.trans hx2)) (by omega)
  have hnot_both_lt : ¬ (ra < rb ∧ ca < cb) := by
    rintro ⟨hr, hc⟩
    have hm1 := μ.up_left_mem hr.le le_rfl hmb; have hm2 := μ.up_left_mem le_rfl hc.le hmb
    have h1a : a < T ⟨(ra, cb), hm1⟩ := by rw [← hval_cell a]; exact T.row_strict hc hm1
    have h1b : T ⟨(ra, cb), hm1⟩ < b := by rw [← hval_cell b]; exact T.col_strict hr hmb
    have h2a : a < T ⟨(rb, ca), hm2⟩ := by rw [← hval_cell a]; exact T.col_strict hr hm2
    have h2b : T ⟨(rb, ca), hm2⟩ < b := by rw [← hval_cell b]; exact T.row_strict hc hmb
    have heq : T ⟨(ra, cb), hm1⟩ = T ⟨(rb, ca), hm2⟩ := Fin.ext (by
      simp only [Fin.lt_def] at h1a h1b h2a h2b; omega)
    have := congrArg (fun c : ↥μ.cells ↦ c.1.1) (T.injective heq); dsimp at this; omega
  constructor <;> rintro (h | ⟨h1, h2⟩) <;> omega

private theorem sytDualEquiv_transpose {μ : YoungDiagram} (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i + 1 < μ.card) (T : StandardYoungTableau μ) :
    sytDualEquiv i hi1 (by rw [YoungDiagram.card_transpose]; exact hi2) T.transpose =
      (sytDualEquiv i hi1 hi2 T).transpose := by
  have hcard : μ.transpose.card = μ.card := YoungDiagram.card_transpose μ
  let v₀ : Fin μ.card := ⟨i - 1, by omega⟩; let v₁ : Fin μ.card := ⟨i, by omega⟩
  let v₂ : Fin μ.card := ⟨i + 1, hi2⟩
  let v₀' : Fin μ.transpose.card := ⟨i - 1, by omega⟩
  let v₁' : Fin μ.transpose.card := ⟨i, by omega⟩
  let v₂' : Fin μ.transpose.card := ⟨i + 1, by omega⟩
  have h01 := sytReadingPos_transpose_rev T (a := v₀) (b := v₁) (by dsimp [v₀, v₁]; omega)
    (by dsimp [v₀, v₁]; omega)
  have h12 := sytReadingPos_transpose_rev T (a := v₁) (b := v₂) (by dsimp [v₁, v₂]; omega)
    (by dsimp [v₁, v₂]; omega)
  have h02 := sytReadingPos_transpose_rev T (a := v₀) (b := v₂) (by dsimp [v₀, v₂]; omega)
    (by dsimp [v₀, v₂]; omega)
  have hlt_rev {x y : Fin μ.card} {x' y' : Fin μ.transpose.card} (hxy : x.1 ≠ y.1)
      (hxy' : x'.1 ≠ y'.1)
      (h : (sytReadingWord T.transpose).symm y' < (sytReadingWord T.transpose).symm x' ↔
        (sytReadingWord T).symm x < (sytReadingWord T).symm y) :
      (sytReadingWord T.transpose).symm x' < (sytReadingWord T.transpose).symm y' ↔
        (sytReadingWord T).symm y < (sytReadingWord T).symm x := by
    have h1 : (sytReadingWord T).symm x ≠ (sytReadingWord T).symm y :=
      fun he ↦ hxy (congrArg Fin.val ((sytReadingWord T).symm.injective he))
    have h2 : (sytReadingWord T.transpose).symm x' ≠ (sytReadingWord T.transpose).symm y' :=
      fun he ↦ hxy' (congrArg Fin.val ((sytReadingWord T.transpose).symm.injective he))
    rcases lt_trichotomy ((sytReadingWord T).symm x) ((sytReadingWord T).symm y) with ha | ha | ha
    · exact ⟨fun h' ↦ absurd (h.mpr ha) (asymm h'), fun h' ↦ absurd h' (asymm ha)⟩
    · exact absurd ha h1
    · rcases lt_trichotomy ((sytReadingWord T.transpose).symm x')
          ((sytReadingWord T.transpose).symm y') with hb | hb | hb
      · exact ⟨fun _ ↦ ha, fun _ ↦ hb⟩
      · exact absurd hb h2
      · exact absurd (h.mp hb) (asymm ha)
  have h10 := hlt_rev (x := v₀) (y := v₁) (x' := v₀') (y' := v₁')
    (by dsimp [v₀, v₁]; omega) (by dsimp [v₀', v₁']; omega) h01
  have h21 := hlt_rev (x := v₁) (y := v₂) (x' := v₁') (y' := v₂')
    (by dsimp [v₁, v₂]; omega) (by dsimp [v₁', v₂']; omega) h12
  have h20 := hlt_rev (x := v₀) (y := v₂) (x' := v₀') (y' := v₂')
    (by dsimp [v₀, v₂]; omega) (by dsimp [v₀', v₂']; omega) h02
  have hcell (U : StandardYoungTableau μ) (p : ↥μ.transpose.cells) :
      (U.transpose p).1 = (U ⟨p.1.swap, YoungDiagram.mem_transpose.mp p.2⟩).1 := by
    rw [← StandardYoungTableau.toTableau_apply, StandardYoungTableau.transpose_toTableau,
      YoungTableau.transpose_apply, Fin.val_cast]
    rw [show μ.transposeCellsEquiv p = ⟨p.1.swap, YoungDiagram.mem_transpose.mp p.2⟩ by
      ext <;> simp]
    rfl
  have hsw (a b : ℕ) (ha : a < μ.card) (hb : b < μ.card) (x : Fin μ.card) :
      (Equiv.swap (⟨a, by omega⟩ : Fin μ.transpose.card) ⟨b, by omega⟩ ⟨x.1, by omega⟩).1 =
        (Equiv.swap (⟨a, ha⟩ : Fin μ.card) ⟨b, hb⟩ x).1 := by
    rcases x with ⟨x, hx⟩; dsimp only
    by_cases hxa : x = a
    · subst hxa; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · subst hxb; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxa (congrArg Fin.val h))
            (fun h ↦ hxb (congrArg Fin.val h)),
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxa (congrArg Fin.val h))
            (fun h ↦ hxb (congrArg Fin.val h))]
  apply StandardYoungTableau.ext; intro p; apply Fin.ext
  have hL : ((sytDualEquiv i hi1 (by omega) T.transpose) p).1 =
      (permDualEquiv i hi1 (by omega) (sytReadingWord T.transpose)
        (sytReadingEquiv μ.transpose p)).1 := by
    simpa only [sytReadingWord_def, Equiv.trans_apply, Equiv.symm_apply_apply,
      StandardYoungTableau.toTableau_apply] using congrArg
      (fun w : Equiv.Perm (Fin μ.transpose.card) ↦ (w (sytReadingEquiv μ.transpose p)).1)
      (permDualEquiv_sytReadingWord i hi1 (by omega) T.transpose)
  have hR : ((sytDualEquiv i hi1 hi2 T) ⟨p.1.swap, YoungDiagram.mem_transpose.mp p.2⟩).1 =
      (permDualEquiv i hi1 hi2 (sytReadingWord T)
        (sytReadingEquiv μ ⟨p.1.swap, YoungDiagram.mem_transpose.mp p.2⟩)).1 := by
    simpa only [sytReadingWord_def, Equiv.trans_apply, Equiv.symm_apply_apply,
      StandardYoungTableau.toTableau_apply] using congrArg
      (fun w : Equiv.Perm (Fin μ.card) ↦
        (w (sytReadingEquiv μ ⟨p.1.swap, YoungDiagram.mem_transpose.mp p.2⟩)).1)
      (permDualEquiv_sytReadingWord i hi1 hi2 T)
  have htp_eq : T.transpose p = ⟨(T ⟨p.1.swap, YoungDiagram.mem_transpose.mp p.2⟩).1, by
      rw [hcard]; exact (T _).2⟩ := Fin.ext (hcell T p)
  have h1_iff : (((sytReadingWord T.transpose).symm v₁' < (sytReadingWord T.transpose).symm v₀' ∧
        (sytReadingWord T.transpose).symm v₀' < (sytReadingWord T.transpose).symm v₂') ∨
      ((sytReadingWord T.transpose).symm v₂' < (sytReadingWord T.transpose).symm v₀' ∧
        (sytReadingWord T.transpose).symm v₀' < (sytReadingWord T.transpose).symm v₁')) ↔
      (((sytReadingWord T).symm v₁ < (sytReadingWord T).symm v₀ ∧
        (sytReadingWord T).symm v₀ < (sytReadingWord T).symm v₂) ∨
      ((sytReadingWord T).symm v₂ < (sytReadingWord T).symm v₀ ∧
        (sytReadingWord T).symm v₀ < (sytReadingWord T).symm v₁)) :=
    ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨h20.mp b, h01.mp a⟩)
        (fun ⟨a, b⟩ ↦ Or.inl ⟨h10.mp b, h02.mp a⟩),
      fun h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨h02.mpr b, h10.mpr a⟩)
        (fun ⟨a, b⟩ ↦ Or.inl ⟨h01.mpr b, h20.mpr a⟩)⟩
  have h2_iff : (((sytReadingWord T.transpose).symm v₀' < (sytReadingWord T.transpose).symm v₂' ∧
        (sytReadingWord T.transpose).symm v₂' < (sytReadingWord T.transpose).symm v₁') ∨
      ((sytReadingWord T.transpose).symm v₁' < (sytReadingWord T.transpose).symm v₂' ∧
        (sytReadingWord T.transpose).symm v₂' < (sytReadingWord T.transpose).symm v₀')) ↔
      (((sytReadingWord T).symm v₀ < (sytReadingWord T).symm v₂ ∧
        (sytReadingWord T).symm v₂ < (sytReadingWord T).symm v₁) ∨
      ((sytReadingWord T).symm v₁ < (sytReadingWord T).symm v₂ ∧
        (sytReadingWord T).symm v₂ < (sytReadingWord T).symm v₀)) :=
    ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨h12.mp b, h20.mp a⟩)
        (fun ⟨a, b⟩ ↦ Or.inl ⟨h02.mp b, h21.mp a⟩),
      fun h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨h21.mpr b, h02.mpr a⟩)
        (fun ⟨a, b⟩ ↦ Or.inl ⟨h20.mpr b, h12.mpr a⟩)⟩
  rw [hL, hcell, hR, permDualEquiv_def, permDualEquiv_def]
  by_cases h1 : ((sytReadingWord T).symm v₁ < (sytReadingWord T).symm v₀ ∧
        (sytReadingWord T).symm v₀ < (sytReadingWord T).symm v₂) ∨
      ((sytReadingWord T).symm v₂ < (sytReadingWord T).symm v₀ ∧
        (sytReadingWord T).symm v₀ < (sytReadingWord T).symm v₁)
  · rw [ite_eq_left (h1_iff.mpr h1), ite_eq_left h1]
    simp only [Equiv.Perm.mul_apply, sytReadingWord_def, Equiv.trans_apply, Equiv.symm_apply_apply,
      StandardYoungTableau.toTableau_apply, htp_eq]
    exact hsw i (i + 1) (by omega) hi2 (T ⟨p.1.swap, YoungDiagram.mem_transpose.mp p.2⟩)
  · rw [ite_eq_right (mt h1_iff.mp h1), ite_eq_right h1]
    by_cases h2 : ((sytReadingWord T).symm v₀ < (sytReadingWord T).symm v₂ ∧
          (sytReadingWord T).symm v₂ < (sytReadingWord T).symm v₁) ∨
        ((sytReadingWord T).symm v₁ < (sytReadingWord T).symm v₂ ∧
          (sytReadingWord T).symm v₂ < (sytReadingWord T).symm v₀)
    · rw [ite_eq_left (h2_iff.mpr h2), ite_eq_left h2]
      simp only [Equiv.Perm.mul_apply, sytReadingWord_def, Equiv.trans_apply,
        Equiv.symm_apply_apply, StandardYoungTableau.toTableau_apply, htp_eq]
      exact hsw (i - 1) i (by omega) (by omega) (T ⟨p.1.swap, YoungDiagram.mem_transpose.mp p.2⟩)
    · rw [ite_eq_right (mt h2_iff.mp h2), ite_eq_right h2]
      simp only [sytReadingWord_def, Equiv.trans_apply, Equiv.symm_apply_apply,
        StandardYoungTableau.toTableau_apply, htp_eq]

private theorem ofPartition_conjugate {n : ℕ} (μ : Nat.Partition n) :
    YoungDiagram.ofPartition μ.conjugate = (YoungDiagram.ofPartition μ).transpose := by
  rw [Nat.Partition.conjugate, YoungDiagram.ofPartition_toPartition]

private noncomputable def sytCastEquiv {μ ν : YoungDiagram} (h : μ = ν) :
    StandardYoungTableau μ ≃ StandardYoungTableau ν where
  toFun T := h ▸ T
  invFun T := h.symm ▸ T
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl

private theorem sytCastEquiv_sytDualEquiv {μ ν : YoungDiagram} (h : μ = ν)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < μ.card) (T : StandardYoungTableau μ) :
    sytCastEquiv h (sytDualEquiv i hi1 hi2 T) =
      sytDualEquiv i hi1 (by subst h; exact hi2) (sytCastEquiv h T) := by subst h; rfl

private theorem sytCastEquiv_mem_sytDes {μ ν : YoungDiagram} (h : μ = ν)
    (T : StandardYoungTableau μ) (k : ℕ) :
    k ∈ sytDes (sytCastEquiv h T) ↔ k ∈ sytDes T := by subst h; rfl

/-- Transposition induces an isomorphism from the sign-negated standard dual equivalence graph
`(stdDualEquivGraph μ).negateSig` to `stdDualEquivGraph μ.conjugate`. -/
noncomputable def stdDualEquivGraphNegateSigIso {n : ℕ} (μ : Nat.Partition n) :
    SignedColoredGraphIso (stdDualEquivGraph μ).negateSig (stdDualEquivGraph μ.conjugate) :=
  let e := (StandardYoungTableau.transposeEquiv (YoungDiagram.ofPartition μ)).trans
    (sytCastEquiv (ofPartition_conjugate μ).symm)
  { toEquiv := e
    map_sig' := fun T j ↦ by
      have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
      have hcard' : (YoungDiagram.ofPartition μ.conjugate).card = n :=
        YoungDiagram.card_ofPartition μ.conjugate
      have he_apply : e T = sytCastEquiv (ofPartition_conjugate μ).symm T.transpose := by simp [e]
      have hdes : j ∈ (stdDualEquivGraph μ.conjugate).sigDes (e T) ↔
          j ∉ (stdDualEquivGraph μ).sigDes T := by
        have hdes_eq {ν : YoungDiagram} (U : StandardYoungTableau ν) (k : Fin (ν.card - 1)) :
            k ∈ sytDescentSet U ↔ k.1 ∈ sytDes U := by
          rw [mem_sytDescentSet_iff, mem_sytDes_iff_of_lt U (by omega)]
        have h1 := hdes_eq (e T) ⟨j.1, by omega⟩
        have h2 := hdes_eq T ⟨j.1, by omega⟩
        have h3 : j.1 ∈ sytDes (e T) ↔ j.1 ∈ sytDes T.transpose := by
          rw [he_apply]; exact sytCastEquiv_mem_sytDes _ T.transpose j.1
        have htr := Finset.ext_iff.mp (sytDescentSet_transpose T) ⟨j.1, by omega⟩
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, finCongr_apply, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at htr
        have htr' : (⟨j.1, by rw [YoungDiagram.card_transpose, hcard]; exact j.2⟩ :
            Fin ((YoungDiagram.ofPartition μ).transpose.card - 1)) ∈ sytDescentSet T.transpose ↔
            (⟨j.1, by omega⟩ : Fin ((YoungDiagram.ofPartition μ).card - 1)) ∉ sytDescentSet T := by
          rw [← htr]
          exact ⟨fun hm ↦ ⟨_, hm, Fin.ext rfl⟩, fun ⟨k, hk, hkj⟩ ↦
            (Fin.ext (by simpa using congrArg Fin.val hkj) :
              k = ⟨j.1, by rw [YoungDiagram.card_transpose, hcard]; exact j.2⟩) ▸ hk⟩
        have hmem {ν : Nat.Partition n} (U : StandardYoungTableau (YoungDiagram.ofPartition ν)) :
            j ∈ (stdDualEquivGraph ν).sigDes U ↔ j.1 ∈ sytDes U := by
          have hc : (YoungDiagram.ofPartition ν).card = n := YoungDiagram.card_ofPartition ν
          rw [stdDualEquivGraph_sigDes, Finset.mem_map, ← hdes_eq U ⟨j.1, by omega⟩]
          exact ⟨fun ⟨a, ha, haj⟩ ↦ (Fin.ext (by simpa using congrArg Fin.val haj) :
              a = ⟨j.1, by omega⟩) ▸ ha, fun h ↦ ⟨_, h, Fin.ext rfl⟩⟩
        rw [hmem, hmem, h3, ← hdes_eq T.transpose
          ⟨j.1, by rw [YoungDiagram.card_transpose, hcard]; exact j.2⟩, htr', h2]
      rw [SignedColoredGraph.negateSig_sig]
      rcases Int.units_eq_one_or ((stdDualEquivGraph μ.conjugate).sig (e T) j) with h1 | h1 <;>
        rcases Int.units_eq_one_or ((stdDualEquivGraph μ).sig T j) with h2 | h2
      · exact absurd ((SignedColoredGraph.mem_sigDes_iff _ _ _).mpr h2)
          (hdes.mp ((SignedColoredGraph.mem_sigDes_iff _ _ _).mpr h1))
      · rw [h1, h2]; decide
      · rw [h1, h2]
      · exact absurd (hdes.mpr ((SignedColoredGraph.sig_eq_neg_one_iff_notMem_sigDes _ _ _).mp h2))
          ((SignedColoredGraph.sig_eq_neg_one_iff_notMem_sigDes _ _ _).mp h1)
    map_edge' := fun i hi1 hi2 T S ↦ by
      simp only [SignedColoredGraph.negateSig_edge, stdDualEquivGraph_edge_adj, ne_eq,
        e.injective.eq_iff]
      have hcomm : sytDualEquiv i hi1 (by rw [YoungDiagram.card_ofPartition]; exact hi2) (e T) =
          e (sytDualEquiv i hi1 (by rw [YoungDiagram.card_ofPartition]; exact hi2) T) := by
        have he_apply : ∀ U, e U = sytCastEquiv (ofPartition_conjugate μ).symm U.transpose :=
          fun U ↦ by simp [e]
        rw [he_apply, he_apply,
          ← sytCastEquiv_sytDualEquiv (ofPartition_conjugate μ).symm i hi1
            (by rw [YoungDiagram.card_transpose, YoungDiagram.card_ofPartition]; exact hi2)
            T.transpose,
          sytDualEquiv_transpose i hi1 (by rw [YoungDiagram.card_ofPartition]; exact hi2) T]
      rw [hcomm, e.injective.eq_iff] }

end TransposeSymmetry

/-! ### Small-degree classification (`n ≤ 5`) -/

section SmallDegreeClassification

private theorem iso_unique_of_exists {n : ℕ} {V : Type*} {G : SignedColoredGraph n V}
    (hex : ∃ μ : Nat.Partition n, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph μ))) :
    ∃! μ : Nat.Partition n, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph μ)) := by
  obtain ⟨μ, ⟨φ⟩⟩ := hex
  exact ⟨μ, ⟨φ⟩, fun _ ⟨ψ⟩ ↦ stdDualEquivGraph_iso_eq_shape (ψ.symm.trans φ)⟩

/-- Any two signed colored graph isomorphisms from `G` to `stdDualEquivGraph μ` are equal. -/
theorem SignedColoredGraphIso.unique_to_stdDualEquivGraph {n : ℕ} {V : Type*}
    {G : SignedColoredGraph n V} {μ : Nat.Partition n}
    (φ ψ : SignedColoredGraphIso G (stdDualEquivGraph μ)) : φ = ψ := by
  have h := stdDualEquivGraph_aut_eq_refl μ (φ.symm.trans ψ)
  apply SignedColoredGraphIso.ext; intro v
  simpa using (congrArg (fun f : SignedColoredGraphIso _ _ ↦ f (φ v)) h).symm

private theorem iso_of_negate {n : ℕ} {V : Type*} {G : SignedColoredGraph n V}
    {μ : Nat.Partition n} (φ : SignedColoredGraphIso G.negateSig (stdDualEquivGraph μ)) :
    Nonempty (SignedColoredGraphIso G (stdDualEquivGraph μ.conjugate)) :=
  let ψ : SignedColoredGraphIso G (stdDualEquivGraph μ).negateSig :=
    { toEquiv := φ.toEquiv
      map_sig' := fun v j ↦ by
        have h := φ.map_sig v j
        simp only [SignedColoredGraph.negateSig_sig] at h ⊢; rw [h, neg_neg]
      map_edge' := fun i hi1 hi2 u v ↦ by
        simpa only [SignedColoredGraph.negateSig_edge] using φ.map_edge i hi1 hi2 u v }
  ⟨ψ.trans (stdDualEquivGraphNegateSigIso μ)⟩

private theorem singleton_iso_indiscrete {n : ℕ} {V : Type*} {G : SignedColoredGraph n V}
    (hsub : Subsingleton V) (v₀ : V) (hall : ∀ j : Fin (n - 1), G.sig v₀ j = -1) :
    Nonempty (SignedColoredGraphIso G (stdDualEquivGraph (Nat.Partition.indiscrete n))) := by
  have hsubS : Subsingleton (StandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete n))) :=
    StandardYoungTableau.subsingleton_of_colLen_le_one
      (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)
  let T₀ := StandardYoungTableau.rowSuperstandard
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n))
  have hsigS : ∀ (T : StandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete n))) (j : Fin (n - 1)),
      (stdDualEquivGraph (Nat.Partition.indiscrete n)).sig T j = -1 := fun T j ↦ by
    rw [SignedColoredGraph.sig_eq_neg_one_iff_notMem_sigDes, stdDualEquivGraph_sigDes,
      Finset.mem_map]
    rintro ⟨j', hj', _⟩
    have := (mem_sytDescentSet_iff T j').mp hj'
    have := YoungDiagram.lt_colLen_zero_of_mem
      (T.toTableau.rowIndex_colIndex_mem ⟨j'.1 + 1, by omega⟩)
    have := YoungDiagram.colLen_ofPartition_indiscrete_le_one n; omega
  let e : V ≃ StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) :=
    { toFun := fun _ ↦ T₀, invFun := fun _ ↦ v₀,
      left_inv := fun v ↦ hsub.elim v₀ v, right_inv := fun T ↦ hsubS.elim T₀ T }
  exact ⟨{
    toEquiv := e
    map_sig' := fun v j ↦ by rw [hsub.elim v v₀, hall j, hsigS]
    map_edge' := fun i hi1 hi2 u v ↦
      ⟨fun h ↦ absurd (hsubS.elim _ _) (((stdDualEquivGraph _).edge i hi1 hi2).ne_of_adj h),
       fun h ↦ absurd (hsub.elim u v) ((G.edge i hi1 hi2).ne_of_adj h)⟩ }⟩

private theorem singleton_iso_std {n : ℕ} {V : Type*} [Fintype V] {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) (hconn : G.allEdges.Connected) (hsub : Subsingleton V) :
    ∃ μ : Nat.Partition n, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph μ)) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hconst : ∀ j₁ j₂ : Fin (n - 1), G.sig v₀ j₁ = G.sig v₀ j₂ := by
    have hstep : ∀ k (hk : k + 1 < n - 1), G.sig v₀ ⟨k, by omega⟩ = G.sig v₀ ⟨k + 1, hk⟩ :=
      fun k hk ↦ by
        have h1 := (hG.ax1 (k + 1) (by omega) (by omega) v₀).1
        rcases Int.units_eq_one_or (G.sig v₀ ⟨k, by omega⟩) with ha | ha <;>
          rcases Int.units_eq_one_or (G.sig v₀ ⟨k + 1, hk⟩) with hb | hb
        · exact ha.trans hb.symm
        · obtain ⟨w, hw⟩ := h1.mp (by simp only [Nat.add_sub_cancel, ha, hb, neg_neg])
          exact absurd (hsub.elim v₀ w) ((G.edge _ _ _).ne_of_adj hw)
        · obtain ⟨w, hw⟩ := h1.mp (by simp only [Nat.add_sub_cancel, ha, hb])
          exact absurd (hsub.elim v₀ w) ((G.edge _ _ _).ne_of_adj hw)
        · exact ha.trans hb.symm
    have h0 : ∀ m (hm : m < n - 1), G.sig v₀ ⟨m, hm⟩ = G.sig v₀ ⟨0, by omega⟩ := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro hm; exact (hstep m hm).symm.trans (ih (by omega))
    intro j₁ j₂; exact (h0 j₁.1 j₁.2).trans (h0 j₂.1 j₂.2).symm
  by_cases hn1 : n ≤ 1
  · exact ⟨Nat.Partition.indiscrete n,
      singleton_iso_indiscrete hsub v₀ fun j ↦ absurd j.2 (by omega)⟩
  · rcases Int.units_eq_one_or (G.sig v₀ ⟨0, by omega⟩) with h1 | h1
    · obtain ⟨φ⟩ := singleton_iso_indiscrete (G := G.negateSig) hsub v₀ fun j ↦ by
        simp only [SignedColoredGraph.negateSig_sig, hconst j ⟨0, by omega⟩, h1]
      exact ⟨(Nat.Partition.indiscrete n).conjugate, iso_of_negate φ⟩
    · exact ⟨Nat.Partition.indiscrete n,
        singleton_iso_indiscrete hsub v₀ fun j ↦ (hconst j ⟨0, by omega⟩).trans h1⟩

private theorem units_eq_of_neg_iff {a b c d : ℤˣ} (h1 : a = c) (hiff : (a = -b) ↔ (c = -d)) :
    b = d := by
  subst h1; rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or d with rfl | rfl <;> simp_all

private theorem units_eq_of_neg_iff_right {a b c d : ℤˣ} (h1 : b = d)
    (hiff : (a = -b) ↔ (c = -d)) : a = c := by
  subst h1; rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp_all

private theorem units_neg_eq_of_neg_iff {a b c d : ℤˣ} (h1 : a = -c)
    (hiff : (a = -b) ↔ (c = -d)) : b = -d := by
  subst h1; rcases Int.units_eq_one_or c with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or d with rfl | rfl <;> simp_all

private theorem sig_unique_from_deg {n : ℕ} {V : Type*} [Fintype V]
    {G H : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G) (hH : IsDualEquivalenceGraph H)
    (hconn : G.allEdges.Connected)
    (hedge : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) u v,
      (H.edge i hi1 hi2).Adj u v ↔ (G.edge i hi1 hi2).Adj u v)
    (v₀ : V) (h0 : ∀ j : Fin (n - 1), H.sig v₀ j = G.sig v₀ j) :
    ∀ v j, H.sig v j = G.sig v j := by
  have hax1_eq (v : V) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
      (H.sig v ⟨k - 1, by omega⟩ = -H.sig v ⟨k, by omega⟩) ↔
      (G.sig v ⟨k - 1, by omega⟩ = -G.sig v ⟨k, by omega⟩) := by
    rw [(hH.ax1 k hk1 hk2 v).1, (hG.ax1 k hk1 hk2 v).1]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (hedge k hk1 hk2 v w).mp hw⟩,
      fun ⟨w, hw⟩ ↦ ⟨w, (hedge k hk1 hk2 v w).mpr hw⟩⟩
  have hstep_sig : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {u v : V},
      (G.edge i hi1 hi2).Adj u v → (∀ j, H.sig u j = G.sig u j) → ∀ j, H.sig v j = G.sig v j := by
    intro i hi1 hi2 u v huv hu
    have h2G := hG.ax2 i hi1 hi2 huv; have h2H := hH.ax2 i hi1 hi2 ((hedge i hi1 hi2 u v).mpr huv)
    have hflip1 : H.sig v ⟨i - 1, by omega⟩ = G.sig v ⟨i - 1, by omega⟩ :=
      neg_inj.mp ((by rw [← hu]; exact h2H.1 : G.sig u _ = -H.sig v _).symm.trans h2G.1)
    have hflip2 : H.sig v ⟨i, by omega⟩ = G.sig v ⟨i, by omega⟩ :=
      neg_inj.mp ((by rw [← hu]; exact h2H.2.1 : G.sig u _ = -H.sig v _).symm.trans h2G.2.1)
    intro j
    by_cases hj1 : j.1 = i - 1
    · exact (Fin.ext hj1 : j = ⟨i - 1, by omega⟩) ▸ hflip1
    · by_cases hj2 : j.1 = i
      · exact (Fin.ext hj2 : j = ⟨i, by omega⟩) ▸ hflip2
      · by_cases hfar : j.1 + 2 < i ∨ i + 1 < j.1
        · rw [← h2H.2.2 j hfar, ← h2G.2.2 j hfar, hu j]
        · by_cases hlo : j.1 + 2 = i
          · rw [(Fin.ext (by dsimp; omega) : j = ⟨i - 2, by omega⟩)]
            have h1 := hax1_eq v (i - 1) (by omega) (by omega)
            simp only [show i - 1 - 1 = i - 2 by omega] at h1
            exact units_eq_of_neg_iff_right hflip1 h1
          · rw [(Fin.ext (by dsimp; omega) : j = ⟨i + 1, by omega⟩)]
            have h1 := hax1_eq v (i + 1) (by omega) (by omega)
            simp only [show i + 1 - 1 = i by omega] at h1
            exact units_eq_of_neg_iff hflip2 h1
  have hwalk : ∀ {a b : V}, G.allEdges.Walk a b →
      (∀ j, H.sig a j = G.sig a j) → ∀ j, H.sig b j = G.sig b j := by
    intro a b w; induction w with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx; obtain ⟨i, hi1, hi2, he⟩ := (SignedColoredGraph.allEdges_adj G).mp hxy
      exact ih (hstep_sig i hi1 hi2 he hx)
  intro v j; obtain ⟨w⟩ := hconn.preconnected v₀ v; exact hwalk w h0 j

private theorem deg_iso_or_conj_of_color_equiv {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G) (hconn : G.allEdges.Connected)
    (μ : Nat.Partition n) (e : V ≃ StandardYoungTableau (YoungDiagram.ofPartition μ))
    (hedge : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) u v,
      ((stdDualEquivGraph μ).edge i hi1 hi2).Adj (e u) (e v) ↔ (G.edge i hi1 hi2).Adj u v) :
    ∃ ν : Nat.Partition n, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph ν)) := by
  let H' : SignedColoredGraph n V :=
    { sig := fun v j ↦ (stdDualEquivGraph μ).sig (e v) j
      edge := fun i hi1 hi2 ↦ ((stdDualEquivGraph μ).edge i hi1 hi2).comap e }
  have hH' : IsDualEquivalenceGraph H' := (isDualEquivalenceGraph_stdDualEquivGraph μ).ofIso
    { toEquiv := e.symm, map_sig' := fun w j ↦ by simp [H'],
      map_edge' := fun i hi1 hi2 u v ↦ by simp [H'] }
  obtain ⟨v₀⟩ := hconn.nonempty
  by_cases hn1 : n ≤ 1
  · exact ⟨μ, ⟨{ toEquiv := e, map_sig' := fun _ j ↦ absurd j.2 (by omega), map_edge' := hedge }⟩⟩
  · have hax1_eq (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
        (H'.sig v₀ ⟨k - 1, by omega⟩ = -H'.sig v₀ ⟨k, by omega⟩) ↔
        (G.sig v₀ ⟨k - 1, by omega⟩ = -G.sig v₀ ⟨k, by omega⟩) := by
      rw [(hH'.ax1 k hk1 hk2 v₀).1, (hG.ax1 k hk1 hk2 v₀).1]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (hedge k hk1 hk2 v₀ w).mp hw⟩,
        fun ⟨w, hw⟩ ↦ ⟨w, (hedge k hk1 hk2 v₀ w).mpr hw⟩⟩
    have hsign_prop : ∀ (s : ℤˣ), H'.sig v₀ ⟨0, by omega⟩ = s * G.sig v₀ ⟨0, by omega⟩ →
        ∀ m (hm : m < n - 1), H'.sig v₀ ⟨m, hm⟩ = s * G.sig v₀ ⟨m, hm⟩ := by
      intro s hs0 m; induction m with
      | zero => intro _; exact hs0
      | succ m ih =>
        intro hm; have hprev := ih (by omega); have h1 := hax1_eq (m + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        rcases Int.units_eq_one_or s with rfl | rfl
        · rw [one_mul] at hprev ⊢; exact units_eq_of_neg_iff hprev h1
        · rw [neg_one_mul] at hprev ⊢; exact units_neg_eq_of_neg_iff hprev h1
    rcases Int.units_eq_one_or (H'.sig v₀ ⟨0, by omega⟩ * (G.sig v₀ ⟨0, by omega⟩)⁻¹) with hs | hs
    · have h0 : ∀ j, H'.sig v₀ j = G.sig v₀ j := fun j ↦ by
        have hbase : H'.sig v₀ ⟨0, by omega⟩ = 1 * G.sig v₀ ⟨0, by omega⟩ := by
          rw [one_mul, ← mul_one (H'.sig v₀ _), ← inv_mul_cancel (G.sig v₀ ⟨0, by omega⟩),
            ← mul_assoc, hs, one_mul]
        simpa using hsign_prop 1 hbase j.1 j.2
      have hsig := sig_unique_from_deg hG hH' hconn hedge v₀ h0
      exact ⟨μ, ⟨{ toEquiv := e, map_sig' := hsig, map_edge' := hedge }⟩⟩
    · have h0 : ∀ j, H'.sig v₀ j = G.negateSig.sig v₀ j := fun j ↦ by
        have hbase : H'.sig v₀ ⟨0, by omega⟩ = (-1) * G.sig v₀ ⟨0, by omega⟩ := by
          rw [← hs, mul_assoc, inv_mul_cancel, mul_one]
        simpa [SignedColoredGraph.negateSig_sig] using hsign_prop (-1) hbase j.1 j.2
      have hconn' : G.negateSig.allEdges.Connected := by
        have heq : G.negateSig.allEdges = G.allEdges := by ext; simp
        rwa [heq]
      have hedge' : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) u v,
          ((stdDualEquivGraph μ).edge i hi1 hi2).Adj (e u) (e v) ↔
          (G.negateSig.edge i hi1 hi2).Adj u v := fun i hi1 hi2 u v ↦ by
        simpa only [SignedColoredGraph.negateSig_edge] using hedge i hi1 hi2 u v
      have hsig := sig_unique_from_deg hG.negateSig hH' hconn' hedge' v₀ h0
      exact ⟨μ.conjugate, iso_of_negate { toEquiv := e, map_sig' := hsig, map_edge' := hedge' }⟩

private def partOfRowLensFin {n r : ℕ} (f : Fin r → ℕ) (hf : Antitone f)
    (hsum : ∑ i, f i = n) : Nat.Partition n :=
  (YoungDiagram.ofRowLensFin f hf).toPartition (by rw [YoungDiagram.card_ofRowLensFin, hsum])

private theorem card_syt_partOfRowLensFin2 {n : ℕ} (a b : ℕ) (hab : b ≤ a) (hsum : a + b = n) :
    Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition
      (partOfRowLensFin (n := n) ![a, b]
        (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
        (by simp [hsum])))) * ((a + 1).factorial * b.factorial) =
      n.factorial * (a + 1 - b) := by
  let f : Fin 2 → ℕ := ![a, b]
  have hf : Antitone f := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
  let μ := YoungDiagram.ofRowLensFin f hf
  have hcard : μ.card = n := by rw [YoungDiagram.card_ofRowLensFin]; simp [f, hsum]
  have hb0 : μ.betaNumber 2 0 = a + 1 := by
    rw [YoungDiagram.betaNumber_def]; simpa [μ, f] using YoungDiagram.rowLen_ofRowLensFin f hf 0
  have hb1 : μ.betaNumber 2 1 = b := by
    rw [YoungDiagram.betaNumber_def]; simpa [μ, f] using YoungDiagram.rowLen_ofRowLensFin f hf 1
  have h := TauCeti.standardCount_mul_prod_factorial_betaNumber μ
    (YoungDiagram.colLen_zero_ofRowLensFin_le f hf)
  rw [TauCeti.standardCount_def, hcard] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Finset.Ico_self,
    Finset.prod_empty, mul_one, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton,
    hb0, hb1] at h
  simpa [partOfRowLensFin, YoungDiagram.ofPartition_toPartition, μ, f] using h

private theorem card_syt_partOfRowLensFin3 {n : ℕ} (a b c : ℕ) (hab : b ≤ a) (hbc : c ≤ b)
    (hsum : a + b + c = n) :
    Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition
      (partOfRowLensFin (n := n) ![a, b, c] (by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; omega)
        (by simp [Fin.sum_univ_three, hsum])))) *
        ((a + 2).factorial * (b + 1).factorial * c.factorial) =
      n.factorial * ((a + 2 - (b + 1)) * (a + 2 - c) * (b + 1 - c)) := by
  let f : Fin 3 → ℕ := ![a, b, c]
  have hf : Antitone f := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]; omega
  let μ := YoungDiagram.ofRowLensFin f hf
  have hcard : μ.card = n := by
    rw [YoungDiagram.card_ofRowLensFin]; simp [Fin.sum_univ_three, f, hsum]
  have hb0 : μ.betaNumber 3 0 = a + 2 := by
    rw [YoungDiagram.betaNumber_def]; simpa [μ, f] using YoungDiagram.rowLen_ofRowLensFin f hf 0
  have hb1 : μ.betaNumber 3 1 = b + 1 := by
    rw [YoungDiagram.betaNumber_def]; simpa [μ, f] using YoungDiagram.rowLen_ofRowLensFin f hf 1
  have hb2 : μ.betaNumber 3 2 = c := by
    rw [YoungDiagram.betaNumber_def]; simpa [μ, f] using YoungDiagram.rowLen_ofRowLensFin f hf 2
  have h := TauCeti.standardCount_mul_prod_factorial_betaNumber μ
    (YoungDiagram.colLen_zero_ofRowLensFin_le f hf)
  rw [TauCeti.standardCount_def, hcard] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Finset.Ico_self,
    Finset.prod_empty, mul_one, show Finset.Ico 1 3 = {1, 2} by decide,
    show Finset.Ico 2 3 = {2} by decide, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.prod_singleton, hb0, hb1, hb2] at h
  simpa [partOfRowLensFin, YoungDiagram.ofPartition_toPartition, μ, f] using h

private theorem exists_fin2_edge_of_deg3 {V : Type*} [Fintype V]
    {G : SignedColoredGraph 3 V} (hG : IsDualEquivalenceGraph G) (hconn : G.allEdges.Connected)
    (hnt : ∃ u v : V, u ≠ v) :
    ∃ e : Fin 2 ≃ V, ∀ a b : Fin 2, (G.edge 1 le_rfl (by decide)).Adj (e a) (e b) ↔ a ≠ b := by
  obtain ⟨u, v, huv⟩ := hnt; obtain ⟨w⟩ := hconn.preconnected u v
  have hex : ∃ a b : V, (G.edge 1 le_rfl (by decide)).Adj a b := by
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ y _ hxy _ =>
      obtain ⟨k, hk1, hk2, hke⟩ := (SignedColoredGraph.allEdges_adj G).mp hxy
      obtain rfl : k = 1 := by omega
      exact ⟨u, y, hke⟩
  obtain ⟨a, b, hab⟩ := hex
  have hne : a ≠ b := (G.edge 1 le_rfl (by decide)).ne_of_adj hab
  have hba : (G.edge 1 le_rfl (by decide)).Adj b a := hab.symm
  have hclosed : ∀ x, x = a ∨ x = b → ∀ y, G.allEdges.Adj x y → y = a ∨ y = b := by
    intro x hx y hxy
    obtain ⟨k, hk1, hk2, hke⟩ := (SignedColoredGraph.allEdges_adj G).mp hxy
    obtain rfl : k = 1 := by omega
    rcases hx with rfl | rfl
    · exact Or.inr ((hG.ax1 1 le_rfl (by decide) x).2 y b hke hab)
    · exact Or.inl ((hG.ax1 1 le_rfl (by decide) x).2 y a hke hba)
  have hall : ∀ x : V, x = a ∨ x = b := fun x ↦ by
    obtain ⟨w⟩ := hconn.preconnected a x
    have hgo : ∀ {p q : V}, G.allEdges.Walk p q → (p = a ∨ p = b) → (q = a ∨ q = b) := by
      intro p q w; induction w with
      | nil => exact id | @cons p' q' _ hpq _ ih => intro hp; exact ih (hclosed p' hp q' hpq)
    exact hgo w (Or.inl rfl)
  let f : Fin 2 → V := ![a, b]
  have hbij : Function.Bijective f := by
    refine ⟨fun i j h ↦ ?_, fun x ↦ (hall x).elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hne
    · rfl
  refine ⟨Equiv.ofBijective f hbij, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [f, hab, hba]

private noncomputable def compUnivEquiv {n : ℕ} {V : Type*} {G : SignedColoredGraph n V}
    (hconn : G.allEdges.Connected) (h i : ℕ) (hh : 1 ≤ h) (hi : i + 1 < n)
    (heq : G.intervalEdges h i hh hi = G.allEdges) :
    Σ C : (G.intervalEdges h i hh hi).ConnectedComponent,
      { e : V ≃ C.supp // ∀ x : C.supp, e.symm x = x.1 } := by
  let v₀ : V := Classical.choice hconn.nonempty
  let C := (G.intervalEdges h i hh hi).connectedComponentMk v₀
  have hmem : ∀ v : V, v ∈ C.supp := fun v ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, heq]; exact hconn.preconnected v v₀
  let e : V ≃ C.supp :=
    { toFun := fun v ↦ ⟨v, hmem v⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  exact ⟨C, ⟨e, fun _ ↦ rfl⟩⟩

private theorem deg4_allowed_two {V : Type*} [Fintype V] {G : SignedColoredGraph 4 V}
    (hG : IsDualEquivalenceGraph G) (hconn : G.allEdges.Connected) (hnt : ∃ u v : V, u ≠ v) :
    AllowedTwoColorComponent (G.edge 1 (by decide) (by decide))
      (G.edge 2 (by decide) (by decide)) := by
  have heq : G.intervalEdges 1 2 (by decide) (by decide) = G.allEdges := by
    ext u v; simp only [SignedColoredGraph.intervalEdges_adj, SignedColoredGraph.allEdges_adj]
    exact ⟨fun ⟨k, hk1, hk2, h⟩ ↦ ⟨k, hk1, by omega, h⟩,
      fun ⟨k, hk1, hk2, h⟩ ↦ ⟨k, hk1, by omega, h⟩⟩
  let P := compUnivEquiv hconn 1 2 (by decide) (by decide) heq
  obtain ⟨u, v, huv⟩ := hnt
  exact (hG.ax4_two 2 (by decide) (by decide) P.1
    ⟨P.2.1 u, P.2.1 v, fun h ↦ huv (P.2.1.injective h)⟩).congr P.2.1.symm
    (fun a b ↦ by simp [P.2.2]) (fun a b ↦ by simp [P.2.2])

private theorem deg5_allowed_three {V : Type*} [Fintype V] {G : SignedColoredGraph 5 V}
    (hG : IsDualEquivalenceGraph G) (hconn : G.allEdges.Connected) (hnt : ∃ u v : V, u ≠ v) :
    AllowedThreeColorComponent (G.edge 1 (by decide) (by decide))
      (G.edge 2 (by decide) (by decide)) (G.edge 3 (by decide) (by decide)) := by
  have heq : G.intervalEdges 1 3 (by decide) (by decide) = G.allEdges := by
    ext u v; simp only [SignedColoredGraph.intervalEdges_adj, SignedColoredGraph.allEdges_adj]
    exact ⟨fun ⟨k, hk1, hk2, h⟩ ↦ ⟨k, hk1, by omega, h⟩,
      fun ⟨k, hk1, hk2, h⟩ ↦ ⟨k, hk1, by omega, h⟩⟩
  let P := compUnivEquiv hconn 1 3 (by decide) (by decide) heq
  obtain ⟨u, v, huv⟩ := hnt
  exact (hG.ax4_three 3 (by decide) (by decide) P.1
    ⟨P.2.1 u, P.2.1 v, fun h ↦ huv (P.2.1.injective h)⟩).congr P.2.1.symm
    (fun a b ↦ by simp [P.2.2]) (fun a b ↦ by simp [P.2.2]) (fun a b ↦ by simp [P.2.2])

private theorem deg4_match {V : Type*} [Fintype V] {G : SignedColoredGraph 4 V}
    (hG : IsDualEquivalenceGraph G) (hconn : G.allEdges.Connected) {m : ℕ}
    (μ : Nat.Partition 4) (eG : Fin m ≃ V)
    (eS : Fin m ≃ StandardYoungTableau (YoungDiagram.ofPartition μ))
    (h1 : ∀ a b, ((stdDualEquivGraph μ).edge 1 (by decide) (by decide)).Adj (eS a) (eS b) ↔
      (G.edge 1 (by decide) (by decide)).Adj (eG a) (eG b))
    (h2 : ∀ a b, ((stdDualEquivGraph μ).edge 2 (by decide) (by decide)).Adj (eS a) (eS b) ↔
      (G.edge 2 (by decide) (by decide)).Adj (eG a) (eG b)) :
    ∃ ν : Nat.Partition 4, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph ν)) :=
  deg_iso_or_conj_of_color_equiv hG hconn μ (eG.symm.trans eS) fun i hi1 hi2 u v ↦ by
    obtain ⟨a, rfl⟩ := eG.surjective u; obtain ⟨b, rfl⟩ := eG.surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl; exacts [h1 a b, h2 a b]

private theorem deg5_match {V : Type*} [Fintype V] {G : SignedColoredGraph 5 V}
    (hG : IsDualEquivalenceGraph G) (hconn : G.allEdges.Connected) {m : ℕ}
    (μ : Nat.Partition 5) (eG : Fin m ≃ V)
    (eS : Fin m ≃ StandardYoungTableau (YoungDiagram.ofPartition μ))
    (h1 : ∀ a b, ((stdDualEquivGraph μ).edge 1 (by decide) (by decide)).Adj (eS a) (eS b) ↔
      (G.edge 1 (by decide) (by decide)).Adj (eG a) (eG b))
    (h2 : ∀ a b, ((stdDualEquivGraph μ).edge 2 (by decide) (by decide)).Adj (eS a) (eS b) ↔
      (G.edge 2 (by decide) (by decide)).Adj (eG a) (eG b))
    (h3 : ∀ a b, ((stdDualEquivGraph μ).edge 3 (by decide) (by decide)).Adj (eS a) (eS b) ↔
      (G.edge 3 (by decide) (by decide)).Adj (eG a) (eG b)) :
    ∃ ν : Nat.Partition 5, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph ν)) :=
  deg_iso_or_conj_of_color_equiv hG hconn μ (eG.symm.trans eS) fun i hi1 hi2 u v ↦ by
    obtain ⟨a, rfl⟩ := eG.surjective u; obtain ⟨b, rfl⟩ := eG.surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl; exacts [h1 a b, h2 a b, h3 a b]

/-- **Classification of small-degree dual equivalence graphs (`1 ≤ n ≤ 5`)**: every connected
dual equivalence graph of degree `1 ≤ n ≤ 5` is uniquely isomorphic to `stdDualEquivGraph μ` for
a unique partition `μ : Nat.Partition n`. -/
theorem existsUnique_iso_stdDualEquivGraph_of_le_five {n : ℕ} {V : Type*} [Fintype V]
    (hn1 : 1 ≤ n) (hn5 : n ≤ 5) {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) (hconn : G.allEdges.Connected) :
    ∃! μ : Nat.Partition n, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph μ)) := by
  apply iso_unique_of_exists
  by_cases hsub : Subsingleton V
  · exact singleton_iso_std hG hconn hsub
  · have hnt : ∃ u v : V, u ≠ v :=
      have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub; exists_pair_ne V
    have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hn_cases with rfl | rfl | rfl | rfl | rfl
    · exfalso; obtain ⟨u, v, huv⟩ := hnt; obtain ⟨w⟩ := hconn.preconnected u v
      cases w with
      | nil => exact huv rfl
      | cons h _ => obtain ⟨_, _, hi, _⟩ := (SignedColoredGraph.allEdges_adj G).mp h; omega
    · exfalso; obtain ⟨u, v, huv⟩ := hnt; obtain ⟨w⟩ := hconn.preconnected u v
      cases w with
      | nil => exact huv rfl
      | cons h _ => obtain ⟨_, _, hi, _⟩ := (SignedColoredGraph.allEdges_adj G).mp h; omega
    · obtain ⟨eG, hG1⟩ := exists_fin2_edge_of_deg3 hG hconn hnt
      let μ : Nat.Partition 3 := partOfRowLensFin ![2, 1] (by decide) (by decide)
      have hcard : Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) = 2 := by
        have h := card_syt_partOfRowLensFin2 (n := 3) 2 1 (by decide) (by decide)
        change Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) * 6 = 12 at h; omega
      obtain ⟨eS, hS1⟩ := exists_fin2_edge_of_deg3 (isDualEquivalenceGraph_stdDualEquivGraph μ)
        (stdDualEquivGraph_connected μ) (Fintype.exists_pair_of_one_lt_card (by omega))
      refine deg_iso_or_conj_of_color_equiv hG hconn μ (eG.symm.trans eS) fun i hi1 hi2 u v ↦ ?_
      obtain rfl : i = 1 := by omega
      obtain ⟨a, rfl⟩ := eG.surjective u; obtain ⟨b, rfl⟩ := eG.surjective v
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact (hS1 a b).trans (hG1 a b).symm
    · rcases deg4_allowed_two hG hconn hnt with ⟨eG, hG1, hG2⟩ | ⟨eG, hG1, hG2⟩
      · let μ : Nat.Partition 4 := partOfRowLensFin ![3, 1] (by decide) (by decide)
        have hcard : Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) = 3 := by
          have h := card_syt_partOfRowLensFin2 (n := 4) 3 1 (by decide) (by decide)
          change Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) * 24 = 72 at h
          omega
        rcases deg4_allowed_two (isDualEquivalenceGraph_stdDualEquivGraph μ)
            (stdDualEquivGraph_connected μ) (Fintype.exists_pair_of_one_lt_card (by omega)) with
          ⟨eS, hS1, hS2⟩ | ⟨eS, _, _⟩
        · exact deg4_match hG hconn μ eG eS (fun a b ↦ (hS1 a b).trans (hG1 a b).symm)
            (fun a b ↦ (hS2 a b).trans (hG2 a b).symm)
        · have := Fintype.card_congr eS; simp [hcard] at this
      · let μ : Nat.Partition 4 := partOfRowLensFin ![2, 2] (by decide) (by decide)
        have hcard : Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) = 2 := by
          have h := card_syt_partOfRowLensFin2 (n := 4) 2 2 (by decide) (by decide)
          change Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) * 12 = 24 at h
          omega
        rcases deg4_allowed_two (isDualEquivalenceGraph_stdDualEquivGraph μ)
            (stdDualEquivGraph_connected μ) (Fintype.exists_pair_of_one_lt_card (by omega)) with
          ⟨eS, _, _⟩ | ⟨eS, hS1, hS2⟩
        · have := Fintype.card_congr eS; simp [hcard] at this
        · exact deg4_match hG hconn μ eG eS (fun a b ↦ (hS1 a b).trans (hG1 a b).symm)
            (fun a b ↦ (hS2 a b).trans (hG2 a b).symm)
    · rcases deg5_allowed_three hG hconn hnt with
        ⟨eG, hG1, hG2, hG3⟩ | ⟨eG, hG1, hG2, hG3⟩ | ⟨eG, hG1, hG2, hG3⟩
      · let μ : Nat.Partition 5 := partOfRowLensFin ![4, 1] (by decide) (by decide)
        have hcard : Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) = 4 := by
          have h := card_syt_partOfRowLensFin2 (n := 5) 4 1 (by decide) (by decide)
          change Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) * 120 = 480 at h
          omega
        rcases deg5_allowed_three (isDualEquivalenceGraph_stdDualEquivGraph μ)
            (stdDualEquivGraph_connected μ) (Fintype.exists_pair_of_one_lt_card (by omega)) with
          ⟨eS, hS1, hS2, hS3⟩ | ⟨eS, _⟩ | ⟨eS, _⟩
        · exact deg5_match hG hconn μ eG eS (fun a b ↦ (hS1 a b).trans (hG1 a b).symm)
            (fun a b ↦ (hS2 a b).trans (hG2 a b).symm) (fun a b ↦ (hS3 a b).trans (hG3 a b).symm)
        · have := Fintype.card_congr eS; simp [hcard] at this
        · have := Fintype.card_congr eS; simp [hcard] at this
      · let μ : Nat.Partition 5 := partOfRowLensFin ![3, 2] (by decide) (by decide)
        have hcard : Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) = 5 := by
          have h := card_syt_partOfRowLensFin2 (n := 5) 3 2 (by decide) (by decide)
          change Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) * 48 = 240 at h
          omega
        rcases deg5_allowed_three (isDualEquivalenceGraph_stdDualEquivGraph μ)
            (stdDualEquivGraph_connected μ) (Fintype.exists_pair_of_one_lt_card (by omega)) with
          ⟨eS, _⟩ | ⟨eS, hS1, hS2, hS3⟩ | ⟨eS, _⟩
        · have := Fintype.card_congr eS; simp [hcard] at this
        · exact deg5_match hG hconn μ eG eS (fun a b ↦ (hS1 a b).trans (hG1 a b).symm)
            (fun a b ↦ (hS2 a b).trans (hG2 a b).symm) (fun a b ↦ (hS3 a b).trans (hG3 a b).symm)
        · have := Fintype.card_congr eS; simp [hcard] at this
      · let μ : Nat.Partition 5 := partOfRowLensFin ![3, 1, 1] (by decide) (by decide)
        have hcard : Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) = 6 := by
          have h := card_syt_partOfRowLensFin3 (n := 5) 3 1 1 (by decide) (by decide) (by decide)
          change Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition μ)) * 240 = 1440 at h
          omega
        rcases deg5_allowed_three (isDualEquivalenceGraph_stdDualEquivGraph μ)
            (stdDualEquivGraph_connected μ) (Fintype.exists_pair_of_one_lt_card (by omega)) with
          ⟨eS, _⟩ | ⟨eS, _⟩ | ⟨eS, hS1, hS2, hS3⟩
        · have := Fintype.card_congr eS; simp [hcard] at this
        · have := Fintype.card_congr eS; simp [hcard] at this
        · exact deg5_match hG hconn μ eG eS (fun a b ↦ (hS1 a b).trans (hG1 a b).symm)
            (fun a b ↦ (hS2 a b).trans (hG2 a b).symm) (fun a b ↦ (hS3 a b).trans (hG3 a b).symm)

end SmallDegreeClassification

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness for small-degree classification on a nontrivial carrier: the standard dual
equivalence graph of shape `(2, 1)` is nontrivial and uniquely classified by
`existsUnique_iso_stdDualEquivGraph_of_le_five`. -/
theorem smallDegree_nontrivial_witness :
    let μ : Nat.Partition 3 := TauCeti.Nat.Partition.singletonSecondRow 1
    Nontrivial (StandardYoungTableau (YoungDiagram.ofPartition μ)) ∧
      ∃! ν : Nat.Partition 3,
        Nonempty (SignedColoredGraphIso (stdDualEquivGraph μ) (stdDualEquivGraph ν)) := by
  let μ : Nat.Partition 3 := TauCeti.Nat.Partition.singletonSecondRow 1
  have hnt : Nontrivial (StandardYoungTableau (YoungDiagram.ofPartition μ)) :=
    ⟨⟨StandardYoungTableau.rowSuperstandard _, StandardYoungTableau.colSuperstandard _,
      StandardYoungTableau.rowSuperstandard_ne_colSuperstandard
        (by
          rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
          decide)
        (by rw [YoungDiagram.colLen_zero_ofPartition,
              TauCeti.Nat.Partition.singletonSecondRow_parts]; decide)⟩⟩
  exact ⟨hnt, existsUnique_iso_stdDualEquivGraph_of_le_five (by decide) (by decide)
    (isDualEquivalenceGraph_stdDualEquivGraph μ) (stdDualEquivGraph_connected μ)⟩

end Witnesses

end DualEquivalence
