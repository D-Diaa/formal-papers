module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselPieceUpgrade
public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselAnchorReturn

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hansel Single-Cell Inductive Upgrade (`upgrade_single_cell`)

This module implements the full inductive step of Hansel's strictly uniform model theorem
(Hansel 1974, Theorem 1) for a general (non-ergodic) purely aperiodic probability-preserving
automorphism `e : X ≃ᵐ X` on a countably separated space: given a level-`n` `HTowerStage` `S`
with `n + 2 ≤ S.hMin`, a measurable binary observable `A : X → Bool`, tolerances `err' > 0`,
`δ > 0`, and minimum height `hMin' ≥ n + 3`, it produces a level-`(n + 1)` `HTowerStage` `S'`
approximating `Fin.snoc (S.part x) (A x)` outside measure `< δ`, while preserving stage-`n`
column concatenation structure under `Fin.init`.

## References
* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCellUpgrade

open Filter Function MeasureTheory Set Finset
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord subwordFreq)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
  (IsConcatOf)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerLift
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCutReplacement
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselPieceUpgrade
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselAnchorReturn

section LocalHelpers

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_iterate_eqv (e : X ≃ᵐ X) : ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by rw [Function.iterate_succ]; exact (measurable_iterate_eqv e k).comp e.measurable

omit [MeasurableSpace X] in
private lemma mapsTo_iterate {f : X → X} {s : Set X} (hf : MapsTo f s s) :
    ∀ k : ℕ, MapsTo (f^[k]) s s
  | 0 => mapsTo_id s
  | k + 1 => by rw [Function.iterate_succ]; exact (mapsTo_iterate hf k).comp hf

private lemma iterate_symm_left (e : X ≃ᵐ X) :
    ∀ (k : ℕ) (x : X), (e.symm : X → X)^[k] ((e : X → X)^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, iterate_symm_left e k,
      e.symm_apply_apply]

private lemma iterate_symm_right (e : X ≃ᵐ X) :
    ∀ (k : ℕ) (x : X), (e : X → X)^[k] ((e.symm : X → X)^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, iterate_symm_right e k,
      e.apply_symm_apply]

private lemma measurable_itineraryWord {α : Type*} [MeasurableSpace α]
    (e : X ≃ᵐ X) {π : X → α} (hπ : Measurable π) (W : ℕ) :
    Measurable (fun x => itineraryWord e π W x) :=
  measurable_pi_iff.mpr fun i => hπ.comp (measurable_iterate_eqv e i.1)

private lemma getElem_append_fin_left {α : Type*} (l₁ l₂ : List α)
    (i : Fin (l₁ ++ l₂).length) (hi : i.1 < l₁.length) :
    (l₁ ++ l₂)[i] = l₁[i.1]'hi :=
  List.getElem_append_left hi

private lemma getElem_append_fin_right {α : Type*} (l₁ l₂ : List α)
    (i : Fin (l₁ ++ l₂).length) (hi : ¬ i.1 < l₁.length) :
    (l₁ ++ l₂)[i] =
      l₂[i.1 - l₁.length]'(by
        have hlt : i.1 < l₁.length + l₂.length := List.length_append ▸ i.2
        omega) :=
  List.getElem_append_right (not_lt.mp hi)

private lemma getElem_map_fin {α β : Type*} (f : α → β) (l : List α)
    (i : Fin (l.map f).length) :
    (l.map f)[i] = f (l[i.1]'(List.length_map f ▸ i.2)) :=
  List.getElem_map _

private lemma mapsTo_orbitSaturation (e : X ≃ᵐ X) (s : Set X) :
    MapsTo e (orbitSaturation e s) (orbitSaturation e s) := fun x hx => by
  change x ∈ e ⁻¹' orbitSaturation e s
  rwa [preimage_orbitSaturation]

private lemma mapsTo_symm_orbitSaturation (e : X ≃ᵐ X) (s : Set X) :
    MapsTo e.symm (orbitSaturation e s) (orbitSaturation e s) := fun x hx => by
  change x ∈ e.symm ⁻¹' orbitSaturation e s
  rw [← e.image_eq_preimage_symm]
  rwa [image_orbitSaturation]

private lemma ennreal_sum_lt_sum_of_nonempty {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {f g : ι → ℝ≥0∞}
    (hfg : ∀ i ∈ s, f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : f a < g a := hfg a (Finset.mem_insert_self a t)
    by_cases ht : t.Nonempty
    · exact ENNReal.add_lt_add hfa (ih ht fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty, Finset.sum_empty,
        add_zero, add_zero]
      exact hfa

end LocalHelpers

/-! ### 2. Single-Cell Inductive Decomposition -/

section SingleCellStep

variable {X : Type*} [MeasurableSpace X]

private lemma combine_cells_discrepancy
    (e : X ≃ᵐ X) (μ : Measure X)
    {n : ℕ} (π₀ : X → (Fin (n + 2) → Bool))
    (E_cut : Set X) (δ_c : ℝ≥0∞) (hδ_c_top : δ_c ≠ ⊤)
    (hE_cut_lt : μ E_cut < δ_c / 2)
    (cutCells : List (HTowerCell e μ (n + 1)))
    (hcut_sub : ∀ i : Fin cutCells.length, cutCells[i].cell ⊆ E_cut)
    (hcut_disj : Pairwise fun i j : Fin cutCells.length =>
      Disjoint (cutCells[i].cell) (cutCells[j].cell))
    {GoodKey : Type*} (posKeys : Finset GoodKey)
    (gpKeysList : List {k : GoodKey // k ∈ posKeys})
    (hgpKeys_len : gpKeysList.length = posKeys.card)
    (gpCell : posKeys → HTowerCell e μ (n + 1))
    (hgp_diff : ∀ k : posKeys,
      μ {x ∈ (gpCell k).cell | (gpCell k).part x ≠ π₀ x} <
        δ_c / (2 * ((posKeys.card + 1 : ℕ) : ℝ≥0∞))) :
    ∑ i : Fin (cutCells ++ gpKeysList.map gpCell).length,
      μ {x ∈ (cutCells ++ gpKeysList.map gpCell)[i].cell |
        (cutCells ++ gpKeysList.map gpCell)[i].part x ≠ π₀ x} < δ_c := by
  let δ_piece : ℝ≥0∞ := δ_c / (2 * ((posKeys.card + 1 : ℕ) : ℝ≥0∞))
  let gpCells : List (HTowerCell e μ (n + 1)) := gpKeysList.map gpCell
  let allCells : List (HTowerCell e μ (n + 1)) := cutCells ++ gpCells
  have hgp_len : gpCells.length = gpKeysList.length := List.length_map _
  have hall_len : allCells.length = cutCells.length + gpCells.length := List.length_append
  let f : HTowerCell e μ (n + 1) → ℝ≥0∞ := fun C => μ {x ∈ C.cell | C.part x ≠ π₀ x}
  have hsum_split :
      ∑ i : Fin allCells.length, f allCells[i] =
      (∑ i : Fin cutCells.length, f cutCells[i]) +
      (∑ j : Fin gpCells.length, f gpCells[j]) := by
    rw [← (finCongr hall_len).symm.sum_comp, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change f allCells[(⟨i.1, hall_len.symm ▸ (Fin.castAdd gpCells.length i).2⟩ :
        Fin allCells.length)] = f cutCells[i]
      rw [getElem_append_fin_left cutCells gpCells _ i.2]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      change f allCells[(⟨cutCells.length + j.1, hall_len.symm ▸
        (Fin.natAdd cutCells.length j).2⟩ : Fin allCells.length)] = f gpCells[j]
      rw [getElem_append_fin_right cutCells gpCells _ (by dsimp; omega)]
      congr 1
      have : cutCells.length + j.1 - cutCells.length = j.1 := by omega
      simp [this]
  have hcut_sum_lt : ∑ i : Fin cutCells.length, f cutCells[i] < δ_c / 2 := by
    have h1 : ∑ i : Fin cutCells.length, f cutCells[i] ≤
        ∑ i : Fin cutCells.length, μ cutCells[i].cell :=
      Finset.sum_le_sum fun i _ => measure_mono fun _ hx => hx.1
    have h2 : ∑ i : Fin cutCells.length, μ cutCells[i].cell =
        μ (⋃ i : Fin cutCells.length, cutCells[i].cell) := by
      rw [measure_iUnion hcut_disj fun i => cutCells[i].measurableSet_cell, tsum_fintype]
    have h3 : μ (⋃ i : Fin cutCells.length, cutCells[i].cell) ≤ μ E_cut :=
      measure_mono (iUnion_subset hcut_sub)
    exact lt_of_le_of_lt (h1.trans (h2 ▸ h3)) hE_cut_lt
  have hgp_sum_le : ∑ j : Fin gpCells.length, f gpCells[j] ≤ δ_c / 2 := by
    have hcard_eq : gpCells.length = posKeys.card := hgp_len.trans hgpKeys_len
    have h1 : ∑ j : Fin gpCells.length, f gpCells[j] ≤ ∑ _ : Fin gpCells.length, δ_piece := by
      refine Finset.sum_le_sum fun j _ => ?_
      change f gpCells[j] ≤ δ_piece
      rw [getElem_map_fin gpCell gpKeysList j]
      exact (hgp_diff _).le
    have h2 : ∑ _ : Fin gpCells.length, δ_piece = (posKeys.card : ℝ≥0∞) * δ_piece := by
      simp [hcard_eq]
    have h3 : (posKeys.card : ℝ≥0∞) * δ_piece ≤ δ_c / 2 := by
      have hN1_ne0 : ((posKeys.card + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have hN1_top : ((posKeys.card + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hle : (posKeys.card : ℝ≥0∞) ≤ ((posKeys.card + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.le_succ posKeys.card
      calc (posKeys.card : ℝ≥0∞) * δ_piece
          ≤ ((posKeys.card + 1 : ℕ) : ℝ≥0∞) * δ_piece := by gcongr
        _ = δ_c / 2 := by
            dsimp only [δ_piece]
            rw [mul_comm (2 : ℝ≥0∞), ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl hN1_ne0) (Or.inl hN1_top),
              ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hN1_ne0 hN1_top, one_mul,
              ← ENNReal.div_eq_inv_mul]
    exact h1.trans (h2 ▸ h3)
  calc ∑ i : Fin allCells.length, f allCells[i]
      = (∑ i : Fin cutCells.length, f cutCells[i]) + (∑ j : Fin gpCells.length, f gpCells[j]) :=
        hsum_split
    _ < δ_c / 2 + δ_c / 2 :=
        ENNReal.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top (ENNReal.div_ne_top hδ_c_top (by norm_num : (2 : ℝ≥0∞) ≠ 0))
            hgp_sum_le)
          hcut_sum_lt hgp_sum_le
    _ = δ_c := ENNReal.add_halves δ_c

private lemma combine_cut_and_good_cells
    (e : X ≃ᵐ X) (μ : Measure X)
    {n : ℕ} (S : HTowerStage e μ n) (c : Fin S.numCells)
    (π₀ : X → (Fin (n + 2) → Bool))
    (Ω_c E_cut : Set X) (hE_cut_sub : E_cut ⊆ S.cell c)
    (err' c_min : ℝ) (hMin' : ℕ) (δ_c : ℝ≥0∞) (hδ_c_top : δ_c ≠ ⊤)
    (hE_cut_lt : μ E_cut < δ_c / 2)
    (cutCells : List (HTowerCell e μ (n + 1)))
    (hcut_spec : ∀ i : Fin cutCells.length,
      cutCells[i].cell ⊆ E_cut ∧
      hMin' ≤ cutCells[i].hMin ∧
      cutCells[i].errBound ≤ err' ∧
      1 / ((2 * (S.hMax + 2) * (2 * (n + 2) * S.hMax + S.hMax) : ℕ) : ℝ) ≤
        cutCells[i].minFreq ∧
      ∀ b ∈ cutCells[i].base,
        IsConcatOf (S.columnSet c)
          (fun t : Fin (cutCells[i].ret b) =>
            Fin.init (itineraryWord e cutCells[i].part (cutCells[i].ret b) b t)))
    (hcut_disj : Pairwise fun i j : Fin cutCells.length =>
      Disjoint (cutCells[i].cell) (cutCells[j].cell))
    (hcut_cov : μ (E_cut \ ⋃ i : Fin cutCells.length, cutCells[i].cell) = 0)
    {GoodKey : Type*} [Countable GoodKey]
    (GoodPiece : GoodKey → Set X)
    (hGP_sub_cell : ∀ k : GoodKey, GoodPiece k ⊆ S.cell c)
    (hGP_disj : Pairwise fun k₁ k₂ : GoodKey => Disjoint (GoodPiece k₁) (GoodPiece k₂))
    (hGP_disj_cut : ∀ k : GoodKey, Disjoint (GoodPiece k) E_cut)
    (hcov_GP : ∀ x ∈ Ω_c, x ∉ E_cut → ∃ k : GoodKey, x ∈ GoodPiece k)
    (posKeys : Finset GoodKey)
    (hpos_iff : ∀ k : GoodKey, k ∈ posKeys ↔ 0 < μ (GoodPiece k))
    (gpCell : posKeys → HTowerCell e μ (n + 1))
    (hgpCell : ∀ k : posKeys,
      (gpCell k).cell ⊆ GoodPiece k.1 ∧
      μ (GoodPiece k.1 \ (gpCell k).cell) = 0 ∧
      hMin' ≤ (gpCell k).hMin ∧
      (gpCell k).errBound ≤ err' ∧
      c_min ≤ (gpCell k).minFreq ∧
      μ {x ∈ (gpCell k).cell | (gpCell k).part x ≠ π₀ x} <
        δ_c / (2 * ((posKeys.card + 1 : ℕ) : ℝ≥0∞)) ∧
      ∀ b ∈ (gpCell k).base, IsConcatOf (S.columnSet c)
        (fun t : Fin ((gpCell k).ret b) =>
          Fin.init (itineraryWord e (gpCell k).part ((gpCell k).ret b) b t))) :
    ∃ cells : List (HTowerCell e μ (n + 1)),
      (∀ i : Fin cells.length,
        cells[i].cell ⊆ S.cell c ∧
        hMin' ≤ cells[i].hMin ∧
        cells[i].errBound ≤ err' ∧
        min c_min
          (1 / ((2 * (S.hMax + 2) * (2 * (n + 2) * S.hMax + S.hMax) : ℕ) : ℝ)) ≤
          cells[i].minFreq ∧
        ∀ b ∈ cells[i].base,
          IsConcatOf (S.columnSet c)
            (fun t : Fin (cells[i].ret b) =>
              Fin.init (itineraryWord e cells[i].part (cells[i].ret b) b t))) ∧
      (Pairwise fun i j : Fin cells.length => Disjoint (cells[i].cell) (cells[j].cell)) ∧
      μ (Ω_c \ ⋃ i : Fin cells.length, cells[i].cell) = 0 ∧
      ∑ i : Fin cells.length, μ {x ∈ cells[i].cell | cells[i].part x ≠ π₀ x} < δ_c := by
  obtain ⟨gpKeysList, hgpKeys_nodup, hgpKeys_mem, hgpKeys_len⟩ :
      ∃ l : List {k : GoodKey // k ∈ posKeys},
        l.Nodup ∧ (∀ k, k ∈ l) ∧ l.length = posKeys.card :=
    ⟨posKeys.attach.toList, Finset.nodup_toList _,
      fun k => Finset.mem_toList.mpr (Finset.mem_attach posKeys k),
      (Finset.length_toList _).trans Finset.card_attach⟩
  let gpCells : List (HTowerCell e μ (n + 1)) := gpKeysList.map gpCell
  let allCells : List (HTowerCell e μ (n + 1)) := cutCells ++ gpCells
  have hgp_len : gpCells.length = gpKeysList.length := List.length_map _
  have hall_len : allCells.length = cutCells.length + gpCells.length := List.length_append
  have hall_left : ∀ (i : Fin allCells.length) (hi : i.1 < cutCells.length),
      allCells[i] = cutCells[(⟨i.1, hi⟩ : Fin cutCells.length)] :=
    fun i hi => getElem_append_fin_left cutCells gpCells i hi
  have hall_right : ∀ (i : Fin allCells.length) (hi : ¬ i.1 < cutCells.length),
      ∃ hj : i.1 - cutCells.length < gpKeysList.length,
        allCells[i] = gpCell (gpKeysList[i.1 - cutCells.length]'hj) := fun i hi => by
    have hlt : i.1 < cutCells.length + gpCells.length := hall_len ▸ i.2
    have hj : i.1 - cutCells.length < gpKeysList.length := by omega
    refine ⟨hj, ?_⟩
    have h1 := getElem_append_fin_right cutCells gpCells i hi
    have h2 : gpCells[i.1 - cutCells.length]'(by omega) =
        gpCell (gpKeysList[i.1 - cutCells.length]'hj) := List.getElem_map _
    exact h1.trans h2
  refine ⟨allCells, ?_, ?_, ?_, combine_cells_discrepancy e μ π₀ E_cut δ_c hδ_c_top hE_cut_lt
    cutCells (fun i => (hcut_spec i).1) hcut_disj posKeys gpKeysList hgpKeys_len gpCell
    (fun k => (hgpCell k).2.2.2.2.2.1)⟩
  · intro i
    by_cases hi : i.1 < cutCells.length
    · rw [hall_left i hi]
      have hs := hcut_spec ⟨i.1, hi⟩
      exact ⟨fun x hx => hE_cut_sub (hs.1 hx), hs.2.1, hs.2.2.1,
        le_trans (min_le_right _ _) hs.2.2.2.1, hs.2.2.2.2⟩
    · rcases hall_right i hi with ⟨hj, hget⟩
      rw [hget]
      have hs := hgpCell (gpKeysList[i.1 - cutCells.length]'hj)
      exact ⟨fun x hx => hGP_sub_cell _ (hs.1 hx), hs.2.2.1, hs.2.2.2.1,
        le_trans (min_le_left _ _) hs.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  · intro i j hne
    by_cases hi : i.1 < cutCells.length <;> by_cases hj : j.1 < cutCells.length
    · rw [hall_left i hi, hall_left j hj]
      exact hcut_disj fun heq => hne (Fin.ext (Fin.mk.inj heq))
    · rcases hall_right j hj with ⟨hj', h2⟩
      rw [hall_left i hi, h2]
      exact (hGP_disj_cut _).symm.mono (hcut_spec ⟨i.1, hi⟩).1 (hgpCell _).1
    · rcases hall_right i hi with ⟨hi', h1⟩
      rw [h1, hall_left j hj]
      exact (hGP_disj_cut _).mono (hgpCell _).1 (hcut_spec ⟨j.1, hj⟩).1
    · rcases hall_right i hi with ⟨hi', h1⟩
      rcases hall_right j hj with ⟨hj', h2⟩
      rw [h1, h2]
      have hne_k : (gpKeysList[i.1 - cutCells.length]'hi').1 ≠
          (gpKeysList[j.1 - cutCells.length]'hj').1 := by
        intro heq
        have hsub_eq : gpKeysList[i.1 - cutCells.length]'hi' =
            gpKeysList[j.1 - cutCells.length]'hj' := Subtype.ext heq
        have hij := (List.Nodup.getElem_inj_iff hgpKeys_nodup).mp hsub_eq
        exact hne (Fin.ext (by omega))
      exact (hGP_disj hne_k).mono (hgpCell _).1 (hgpCell _).1
  · have hsub : Ω_c \ (⋃ i : Fin allCells.length, allCells[i].cell) ⊆
        (E_cut \ ⋃ i : Fin cutCells.length, cutCells[i].cell) ∪
        (⋃ k ∈ {k : GoodKey | k ∉ posKeys}, GoodPiece k) ∪
        (⋃ k : posKeys, GoodPiece k.1 \ (gpCell k).cell) := by
      intro x ⟨hxΩ, hxn⟩
      by_cases hxCut : x ∈ E_cut
      · left; left
        refine ⟨hxCut, fun hmem => hxn ?_⟩
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        let idx : Fin allCells.length := ⟨i.1, by rw [hall_len]; omega⟩
        refine mem_iUnion.mpr ⟨idx, ?_⟩
        rw [hall_left idx i.2]
        exact hi
      · rcases hcov_GP x hxΩ hxCut with ⟨k, hxk⟩
        by_cases hpos : k ∈ posKeys
        · right
          refine mem_iUnion.mpr ⟨⟨k, hpos⟩, hxk, fun hxC => hxn ?_⟩
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (hgpKeys_mem ⟨k, hpos⟩)
          let idx : Fin allCells.length :=
            ⟨cutCells.length + j, by rw [hall_len, hgp_len]; omega⟩
          refine mem_iUnion.mpr ⟨idx, ?_⟩
          rcases hall_right idx (by dsimp [idx]; omega) with ⟨hj', hget⟩
          rw [hget]
          have hidx_eq : idx.1 - cutCells.length = j := by dsimp [idx]; omega
          have hkey_eq : gpKeysList[idx.1 - cutCells.length]'hj' = ⟨k, hpos⟩ := by
            simpa [hidx_eq] using hjeq
          rwa [hkey_eq]
        · left; right
          exact mem_iUnion₂.mpr ⟨k, hpos, hxk⟩
    refine measure_mono_null hsub (measure_union_null (measure_union_null hcut_cov ?_) ?_)
    · refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun k hk => ?_
      have hnpos : ¬ 0 < μ (GoodPiece k) := fun h => hk ((hpos_iff k).mpr h)
      exact nonpos_iff_eq_zero.mp (not_lt.mp hnpos)
    · exact measure_iUnion_null fun k => (hgpCell k).2.1

/-- Upgrades a single cell `c` of a level-`n` `HTowerStage` into a list of pairwise disjoint
level-`(n + 1)` `HTowerCell` cells covering `Ω ∩ S.cell c` up to a `μ`-null set, with total
coding discrepancy `< δ_c` against `π₀` and uniform `minFreq` lower bound. -/
theorem upgrade_single_cell [MeasurableSpace.CountablySeparated X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    {n : ℕ} (S : HTowerStage e μ n) (hS_hMin : n + 2 ≤ S.hMin) (c : Fin S.numCells)
    (π₀ : X → (Fin (n + 2) → Bool)) (hπ₀_m : Measurable π₀)
    (hπ₀_init : ∀ x, Fin.init (π₀ x) = S.part x)
    (Ω : Set X) (hΩ_m : MeasurableSet Ω) (hΩ_fwd : MapsTo e Ω Ω) (hΩ_bwd : MapsTo e.symm Ω Ω)
    (f_w : (Σ L : Fin (n + 3), Fin L.1 → (Fin (n + 2) → Bool)) → X → ℝ)
    (hf_w_m : ∀ q, Measurable (f_w q))
    (hf_w_inv : ∀ q, ∀ x ∈ Ω, f_w q (e x) = f_w q x ∧ f_w q (e.symm x) = f_w q x)
    (hf_w_b : ∀ q, ∀ x ∈ Ω, 0 ≤ f_w q x ∧ f_w q x ≤ 1)
    (hf_w_lim : ∀ q, ∀ x ∈ Ω, Tendsto (fun W => birkhoffAverage ℝ (e : X → X)
      (({y : X | itineraryWord e π₀ q.1.1 y = q.2}).indicator fun _ => (1 : ℝ)) W x)
      atTop (𝓝 (f_w q x)))
    (hf_w_zero : ∀ q, ∀ x ∈ Ω, f_w q x = 0 → itineraryWord e π₀ q.1.1 x ≠ q.2)
    (f_anc : ((Fin (n + 2) → (Fin (n + 2) → Bool)) ×
      (Fin (n + 2) → (Fin (n + 2) → Bool))) → X → ℝ)
    (hf_anc_m : ∀ p, Measurable (f_anc p))
    (hf_anc_inv : ∀ p, ∀ x ∈ Ω, f_anc p (e x) = f_anc p x ∧ f_anc p (e.symm x) = f_anc p x)
    (hf_anc_lim : ∀ p, ∀ x ∈ Ω, Tendsto (fun W => birkhoffAverage ℝ (e : X → X)
      (({b ∈ S.base c | itineraryWord e π₀ (2 * (n + 2)) ((e.symm : X → X)^[n + 2] b) =
        concatPair p.1 p.2}).indicator fun _ => (1 : ℝ)) W x) atTop (𝓝 (f_anc p x)))
    (k_min : ℕ) (err' : ℝ) (herr' : 0 < err')
    (hMin' : ℕ) (hhMin' : n + 2 ≤ hMin')
    (δ_c : ℝ≥0∞) (hδ_c_pos : 0 < δ_c) (hδ_c_top : δ_c ≠ ⊤)
    (hE_tiny_le :
      μ (⋃ q : Σ L : Fin (n + 3), Fin L.1 → (Fin (n + 2) → Bool),
        {x ∈ Ω ∩ S.cell c | 0 < f_w q x ∧ f_w q x < 1 / ((k_min + 1 : ℕ) : ℝ)}) ≤ δ_c / 4) :
    ∃ cells : List (HTowerCell e μ (n + 1)),
      (∀ i : Fin cells.length,
        cells[i].cell ⊆ S.cell c ∧
        hMin' ≤ cells[i].hMin ∧
        cells[i].errBound ≤ err' ∧
        min (1 / ((k_min + 1 : ℕ) : ℝ))
          (1 / ((2 * (S.hMax + 2) * (2 * (n + 2) * S.hMax + S.hMax) : ℕ) : ℝ)) ≤
          cells[i].minFreq ∧
        ∀ b ∈ cells[i].base,
          IsConcatOf (S.columnSet c)
            (fun t : Fin (cells[i].ret b) =>
              Fin.init (itineraryWord e cells[i].part (cells[i].ret b) b t))) ∧
      (Pairwise fun i j : Fin cells.length => Disjoint (cells[i].cell) (cells[j].cell)) ∧
      μ ((Ω ∩ S.cell c) \ ⋃ i : Fin cells.length, cells[i].cell) = 0 ∧
      ∑ i : Fin cells.length, μ {x ∈ cells[i].cell | cells[i].part x ≠ π₀ x} < δ_c := by
  classical
  let K : ℕ := n + 2
  let WordIdx := Σ L : Fin (K + 1), Fin L.1 → (Fin K → Bool)
  let AncPair := (Fin K → (Fin K → Bool)) × (Fin K → (Fin K → Bool))
  let Ω_c : Set X := Ω ∩ S.cell c
  have hΩ_c_m : MeasurableSet Ω_c := hΩ_m.inter (S.measurableSet_cell c)
  have hΩ_c_fwd : MapsTo e Ω_c Ω_c := fun x ⟨h1, h2⟩ => ⟨hΩ_fwd h1, S.mapsTo_cell c h2⟩
  have hΩ_c_bwd : MapsTo e.symm Ω_c Ω_c := fun x ⟨h1, h2⟩ => ⟨hΩ_bwd h1, S.mapsTo_symm_cell c h2⟩
  let U_anc : AncPair → Set X := fun p =>
    {b ∈ S.base c | itineraryWord e π₀ (2 * K) ((e.symm : X → X)^[K] b) = concatPair p.1 p.2}
  have hU_anc_m : ∀ p : AncPair, MeasurableSet (U_anc p) := fun p => by
    have h_it : Measurable (fun b => itineraryWord e π₀ (2 * K) ((e.symm : X → X)^[K] b)) :=
      (measurable_itineraryWord e hπ₀_m (2 * K)).comp (measurable_iterate_eqv e.symm K)
    exact (S.measurableSet_base c).inter (h_it (measurableSet_singleton _))
  have hU_anc_disj : Pairwise fun p₁ p₂ : AncPair => Disjoint (U_anc p₁) (U_anc p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    intro b h₁ h₂
    apply hne
    have hcat : concatPair p₁.1 p₁.2 = concatPair p₂.1 p₂.2 := h₁.2.symm.trans h₂.2
    apply Prod.ext <;> funext i
    · have h := congrFun hcat ⟨i.1, by omega⟩
      rw [concatPair_lt _ _ _ i.2, concatPair_lt _ _ _ i.2] at h
      exact h
    · have h := congrFun hcat ⟨K + i.1, by omega⟩
      have hge : K ≤ K + i.1 := Nat.le_add_right K i.1
      rw [concatPair_ge _ _ _ hge, concatPair_ge _ _ _ hge] at h
      simpa [Nat.add_sub_cancel_left] using h
  have hU_anc_cov : ⋃ p : AncPair, U_anc p = S.base c := by
    ext b; simp only [mem_iUnion, U_anc, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hb, _⟩; exact hb
    · intro hb
      let v : Fin (2 * K) → (Fin K → Bool) :=
        itineraryWord e π₀ (2 * K) ((e.symm : X → X)^[K] b)
      let p : AncPair := (fun i => v ⟨i.1, by omega⟩, fun i => v ⟨K + i.1, by omega⟩)
      refine ⟨p, hb, funext fun j => ?_⟩
      by_cases hlt : j.1 < K
      · rw [concatPair_lt _ _ _ hlt]
      · rw [concatPair_ge _ _ _ (not_lt.mp hlt)]
        change v j = v ⟨K + (j.1 - K), _⟩
        congr 1; exact Fin.ext (by dsimp; omega)
  -- Step 1: Tiny-frequency cut `E_tiny` with `μ E_tiny ≤ δ_c / 4`
  let c_min : ℝ := 1 / ((k_min + 1 : ℕ) : ℝ)
  have hc_min_pos : 0 < c_min := by positivity
  have hc_min_le_one : c_min ≤ 1 := by
    dsimp only [c_min]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_pos k_min
  let E_tiny : Set X :=
    ⋃ q : WordIdx, {x ∈ Ω_c | 0 < f_w q x ∧ f_w q x < c_min}
  have hE_tiny_m : MeasurableSet E_tiny :=
    MeasurableSet.iUnion fun q => hΩ_c_m.inter
      ((measurableSet_lt measurable_const (hf_w_m q)).inter
        (measurableSet_lt (hf_w_m q) measurable_const))
  have hE_tiny_fwd : MapsTo e E_tiny E_tiny := fun x hx => by
    rcases mem_iUnion.mp hx with ⟨q, hxΩ, h1, h2⟩
    refine mem_iUnion.mpr ⟨q, hΩ_c_fwd hxΩ, ?_, ?_⟩ <;>
    · rw [(hf_w_inv q x hxΩ.1).1]; assumption
  have hE_tiny_bwd : MapsTo e.symm E_tiny E_tiny := fun x hx => by
    rcases mem_iUnion.mp hx with ⟨q, hxΩ, h1, h2⟩
    refine mem_iUnion.mpr ⟨q, hΩ_c_bwd hxΩ, ?_, ?_⟩ <;>
    · rw [(hf_w_inv q x hxΩ.1).2]; assumption
  -- Step 2: Quantization + Anchor Selection on `Ω_good := Ω_c \ E_tiny`
  let Ω_good : Set X := Ω_c \ E_tiny
  have hΩ_good_m : MeasurableSet Ω_good := hΩ_c_m.diff hE_tiny_m
  have hΩ_good_fwd : MapsTo e Ω_good Ω_good := fun x ⟨hx1, hx2⟩ =>
    ⟨hΩ_c_fwd hx1, fun h => hx2 (by simpa [e.symm_apply_apply] using hE_tiny_bwd h)⟩
  have hΩ_good_bwd : MapsTo e.symm Ω_good Ω_good := fun x ⟨hx1, hx2⟩ =>
    ⟨hΩ_c_bwd hx1, fun h => hx2 (by simpa [e.apply_symm_apply] using hE_tiny_fwd h)⟩
  obtain ⟨Q_raw, hQ_raw⟩ := exists_nat_gt (1 / (err' / 8))
  let Q_grid : ℕ := max Q_raw 1
  have hQ_pos : 1 ≤ Q_grid := le_max_right _ _
  have hQ_posR : (0 : ℝ) < (Q_grid : ℝ) := by positivity
  have hQ_err : 1 / (Q_grid : ℝ) ≤ err' / 8 := by
    have herr8 : (0 : ℝ) < err' / 8 := by linarith
    have h1 : (Q_raw : ℝ) ≤ (Q_grid : ℝ) := by exact_mod_cast le_max_left Q_raw 1
    have h2 : 1 / (err' / 8) < (Q_grid : ℝ) := lt_of_lt_of_le hQ_raw h1
    rw [div_le_iff₀ hQ_posR]
    have h3 := (div_lt_iff₀ herr8).mp h2
    linarith
  let bucket : WordIdx → X → Fin (Q_grid + 2) := fun q x =>
    if f_w q x = 0 then ⟨0, by omega⟩
    else ⟨min (Nat.floor (f_w q x * (Q_grid : ℝ))) Q_grid + 1, by omega⟩
  have hbucket_m : ∀ q : WordIdx, Measurable (bucket q) := fun q => by
    have hfloor_m : Measurable (fun x => Nat.floor (f_w q x * (Q_grid : ℝ))) :=
      (Nat.measurable_floor).comp ((hf_w_m q).mul measurable_const)
    have hfin_m : Measurable (fun x => (⟨min (Nat.floor (f_w q x * (Q_grid : ℝ))) Q_grid + 1,
        by omega⟩ : Fin (Q_grid + 2))) :=
      (Measurable.of_discrete
        (f := fun m : ℕ => (⟨min m Q_grid + 1, by omega⟩ : Fin (Q_grid + 2)))).comp hfloor_m
    exact Measurable.ite (hf_w_m q (measurableSet_singleton 0)) measurable_const hfin_m
  have hbucket_inv : ∀ q, ∀ x ∈ Ω, bucket q (e x) = bucket q x ∧ bucket q (e.symm x) = bucket q x :=
    fun q x hx => by
      rcases hf_w_inv q x hx with ⟨h1, h2⟩
      simp only [bucket, h1, h2, and_self]
  let nAnc : ℕ := Fintype.card AncPair
  let eAnc : Fin nAnc ≃ AncPair := (Fintype.equivFin AncPair).symm
  have hanc_ex : ∀ x ∈ Ω_c, ∃ a : Fin nAnc, 0 < f_anc (eAnc a) x := fun x hx => by
    have hpos := exists_pos_anc_birkhoff_limit S c hx.2 U_anc hU_anc_disj hU_anc_cov
      (fun p => f_anc p x) (fun p => hf_anc_lim p x hx.1)
    rcases hpos with ⟨p, hp⟩
    exact ⟨eAnc.symm p, by simpa using hp⟩
  let ancIdx : X → Fin nAnc := fun x =>
    if h : ∃ a : Fin nAnc, 0 < f_anc (eAnc a) x then
      ⟨Nat.find (show ∃ m : ℕ, ∃ hm : m < nAnc, 0 < f_anc (eAnc ⟨m, hm⟩) x from
        let ⟨a, ha⟩ := h; ⟨a.1, a.2, ha⟩),
       (Nat.find_spec (show ∃ m : ℕ, ∃ hm : m < nAnc, 0 < f_anc (eAnc ⟨m, hm⟩) x from
        let ⟨a, ha⟩ := h; ⟨a.1, a.2, ha⟩)).1⟩
    else ⟨0, by
      have : Nonempty AncPair := ⟨(fun _ _ => false, fun _ _ => false)⟩
      exact Fintype.card_pos⟩
  have hancIdx_m : Measurable ancIdx := by
    refine measurable_to_countable' fun a => ?_
    have hpre : ancIdx ⁻¹' {a} =
        ((if a.1 = 0 then (⋂ b : Fin nAnc, {x | f_anc (eAnc b) x ≤ 0}) else ∅) ∪
          ({x | 0 < f_anc (eAnc a) x} ∩ ⋂ b ∈ (Finset.univ : Finset (Fin nAnc)).filter (· < a),
            {x | f_anc (eAnc b) x ≤ 0})) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hex : ∃ b : Fin nAnc, 0 < f_anc (eAnc b) x
      · have hnot_all : ¬ ∀ b : Fin nAnc, f_anc (eAnc b) x ≤ 0 := by
          push Not; exact hex
        have hleft_false : x ∉ (if a.1 = 0 then (⋂ b : Fin nAnc, {y | f_anc (eAnc b) y ≤ 0})
            else ∅) := by
          split_ifs with h0
          · simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hnot_all
          · exact Set.notMem_empty x
        simp only [hleft_false, false_or, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_ofPred_eq]
        have hex' : ∃ m : ℕ, ∃ hm : m < nAnc, 0 < f_anc (eAnc ⟨m, hm⟩) x :=
          let ⟨b, hb⟩ := hex; ⟨b.1, b.2, hb⟩
        have hsp := Nat.find_spec hex'
        simp only [ancIdx, hex, ↓reduceDIte]
        constructor
        · intro heq
          have ha_val : Nat.find hex' = a.1 := congrArg Fin.val heq
          have ha_fin : a = ⟨Nat.find hex', hsp.1⟩ := Fin.ext ha_val.symm
          refine ⟨ha_fin ▸ hsp.2, fun b hba => ?_⟩
          by_contra hlt; push Not at hlt
          have hle : Nat.find hex' ≤ b.1 := Nat.find_min' hex' ⟨b.2, hlt⟩
          have : b.1 < a.1 := hba
          omega
        · rintro ⟨ha_pos, hlt_le⟩
          apply Fin.ext
          have hle : Nat.find hex' ≤ a.1 := Nat.find_min' hex' ⟨a.2, ha_pos⟩
          by_contra hne
          dsimp only at hne
          have hlt : Nat.find hex' < a.1 := by omega
          exact not_le.mpr hsp.2 (hlt_le ⟨Nat.find hex', hsp.1⟩ hlt)
      · have hanc0 : ancIdx x = ⟨0, by
            have : Nonempty AncPair := ⟨(fun _ _ => false, fun _ _ => false)⟩
            exact Fintype.card_pos⟩ := dite_eq_right_of_eq_false (eq_false hex)
        simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, hanc0]
        have hall : ∀ b : Fin nAnc, f_anc (eAnc b) x ≤ 0 := fun b =>
          not_lt.mp fun h => hex ⟨b, h⟩
        have hnot_a : ¬ 0 < f_anc (eAnc a) x := not_lt.mpr (hall a)
        simp only [hnot_a, false_and, or_false]
        split_ifs with h0
        · constructor
          · intro _; exact Set.mem_iInter.mpr fun b => hall b
          · intro _; exact Fin.ext h0.symm
        · constructor
          · intro heq; exact absurd (congrArg Fin.val heq).symm h0
          · intro h; exact absurd h (Set.notMem_empty x)
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact MeasurableSet.iInter fun b => measurableSet_le (hf_anc_m (eAnc b)) measurable_const
      · exact MeasurableSet.empty
    · exact (measurableSet_lt measurable_const (hf_anc_m (eAnc a))).inter
        (MeasurableSet.biInter (Set.to_countable _) fun b _ =>
          measurableSet_le (hf_anc_m (eAnc b)) measurable_const)
  have hancIdx_pos : ∀ x ∈ Ω_c, 0 < f_anc (eAnc (ancIdx x)) x := fun x hx => by
    have hex := hanc_ex x hx
    simp only [ancIdx, hex, ↓reduceDIte]
    exact (Nat.find_spec (show ∃ m : ℕ, ∃ hm : m < nAnc, 0 < f_anc (eAnc ⟨m, hm⟩) x from
      let ⟨a, ha⟩ := hex; ⟨a.1, a.2, ha⟩)).2
  have hancIdx_inv : ∀ x ∈ Ω, ancIdx (e x) = ancIdx x ∧ ancIdx (e.symm x) = ancIdx x := by
    intro x hx
    have h1 : ∀ a : Fin nAnc, f_anc (eAnc a) (e x) = f_anc (eAnc a) x :=
      fun a => (hf_anc_inv (eAnc a) x hx).1
    have h2 : ∀ a : Fin nAnc, f_anc (eAnc a) (e.symm x) = f_anc (eAnc a) x :=
      fun a => (hf_anc_inv (eAnc a) x hx).2
    simp only [ancIdx, h1, h2, and_self]
  let Label := (WordIdx → Fin (Q_grid + 2)) × Fin nAnc
  let Piece : Label → Set X := fun lbl =>
    {x ∈ Ω_good | (∀ q : WordIdx, bucket q x = lbl.1 q) ∧ ancIdx x = lbl.2}
  have hPiece_m : ∀ lbl : Label, MeasurableSet (Piece lbl) := fun lbl => by
    have heq : Piece lbl =
        Ω_good ∩ ((⋂ q : WordIdx, bucket q ⁻¹' {lbl.1 q}) ∩ ancIdx ⁻¹' {lbl.2}) := by
      ext x
      simp only [Piece, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
    rw [heq]
    exact hΩ_good_m.inter
      ((MeasurableSet.iInter fun q => hbucket_m q (measurableSet_singleton (lbl.1 q))).inter
        (hancIdx_m (measurableSet_singleton lbl.2)))
  have hPiece_fwd : ∀ lbl : Label, MapsTo e (Piece lbl) (Piece lbl) := fun lbl x hx =>
    ⟨hΩ_good_fwd hx.1, fun q => (hbucket_inv q x hx.1.1.1).1.trans (hx.2.1 q),
      (hancIdx_inv x hx.1.1.1).1.trans hx.2.2⟩
  have hPiece_bwd : ∀ lbl : Label, MapsTo e.symm (Piece lbl) (Piece lbl) := fun lbl x hx =>
    ⟨hΩ_good_bwd hx.1, fun q => (hbucket_inv q x hx.1.1.1).2.trans (hx.2.1 q),
      (hancIdx_inv x hx.1.1.1).2.trans hx.2.2⟩
  have hPiece_disj : Pairwise fun l₁ l₂ : Label => Disjoint (Piece l₁) (Piece l₂) := by
    intro l₁ l₂ hne
    rw [Set.disjoint_left]
    intro x h₁ h₂
    apply hne
    exact Prod.ext (funext fun q => (h₁.2.1 q).symm.trans (h₂.2.1 q))
      (h₁.2.2.symm.trans h₂.2.2)
  have hPiece_cov : ⋃ lbl : Label, Piece lbl = Ω_good := by
    ext x; simp only [mem_iUnion, Piece, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hx, _, _⟩; exact hx
    · intro hx; exact ⟨(fun q => bucket q x, ancIdx x), hx, fun _ => rfl, rfl⟩
  -- Step 3: For each label `lbl`, construct `R_U`, `D_gcd`, and `N_ret` with tiny remainder
  have hlbl_data : ∀ lbl : Label, ∃ (R_U : X → ℕ) (N_ret : ℕ) (D_gcd : Set X),
      Measurable R_U ∧
      (∀ u ∈ U_anc (eAnc lbl.2) ∩ Piece lbl, K ≤ R_U u) ∧
      (∀ u ∈ U_anc (eAnc lbl.2) ∩ Piece lbl,
        e^[R_U u] u ∈ U_anc (eAnc lbl.2) ∩ Piece lbl ∧
        ∀ k, 0 < k → k < R_U u → e^[k] u ∉ U_anc (eAnc lbl.2) ∩ Piece lbl) ∧
      μ (Piece lbl \ ⋃ u ∈ U_anc (eAnc lbl.2) ∩ Piece lbl,
        ⋃ k ∈ Finset.range (R_U u), {(e : X → X)^[k] u}) = 0 ∧
      D_gcd ⊆ Piece lbl ∧ MeasurableSet D_gcd ∧
      MapsTo e D_gcd D_gcd ∧ MapsTo e.symm D_gcd D_gcd ∧
      μ (Piece lbl \ D_gcd) ≤ δ_c / (4 * ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞)) ∧
      (∀ x ∈ D_gcd,
        (∃ r ∈ Finset.Icc K N_ret,
          x ∈ orbitSaturation e {u ∈ U_anc (eAnc lbl.2) ∩ Piece lbl | R_U u = r}) ∧
        ∀ r : ℕ, x ∈ orbitSaturation e {u ∈ U_anc (eAnc lbl.2) ∩ Piece lbl | R_U u = r} →
          ((Finset.Icc K N_ret).filter fun s =>
            x ∈ orbitSaturation e {u ∈ U_anc (eAnc lbl.2) ∩ Piece lbl | R_U u = s}).gcd id ∣ r) :=
    fun lbl => by
    let D := Piece lbl
    let U₀ := U_anc (eAnc lbl.2) ∩ D
    have hU₀_m : MeasurableSet U₀ := (hU_anc_m (eAnc lbl.2)).inter (hPiece_m lbl)
    have hrec : ∀ x ∈ D, ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ U₀ := by
      intro x hx
      have hpos : 0 < f_anc (eAnc lbl.2) x := hx.2.2 ▸ hancIdx_pos x hx.1.1
      have hlim := hf_anc_lim (eAnc lbl.2) x hx.1.1.1
      by_contra hnone
      push Not at hnone
      have hba_le : ∀ W : ℕ, 1 ≤ W →
          birkhoffAverage ℝ (e : X → X) ((U_anc (eAnc lbl.2)).indicator fun _ => (1 : ℝ)) W x ≤
            1 / (W : ℝ) := by
        intro W hW
        have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hW_pos.le
        have hsum_eq : ∑ k ∈ Finset.range W,
            (U_anc (eAnc lbl.2)).indicator (fun _ => (1 : ℝ)) (e^[k] x) =
            (U_anc (eAnc lbl.2)).indicator (fun _ => (1 : ℝ)) x := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro k hk hne
            have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
            have hnot : e^[k] x ∉ U_anc (eAnc lbl.2) := fun hmem =>
              hnone k hk1 ⟨hmem, mapsTo_iterate (hPiece_fwd lbl) k hx⟩
            simp only [Set.indicator_of_notMem hnot]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        rw [hsum_eq]
        by_cases hxU : x ∈ U_anc (eAnc lbl.2)
        · simp [Set.indicator_of_mem hxU]
        · simp [Set.indicator_of_notMem hxU]
      have hle0 : f_anc (eAnc lbl.2) x ≤ 0 := by
        refine le_of_tendsto_of_tendsto hlim
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_
        filter_upwards [eventually_ge_atTop 1] with W hW
        rw [Function.comp_apply, ← one_div]
        exact hba_le W hW
      linarith
    obtain ⟨R_U, hR_m, hR_pos, hR_spec, hcov0⟩ :=
      exists_exact_firstReturn_of_forward_recurrent e μ hmp (hPiece_fwd lbl) (hPiece_bwd lbl)
        hU₀_m Set.inter_subset_right hrec
    have hR_min : ∀ u ∈ U₀, K ≤ R_U u := fun u hu => by
      have hu_base : u ∈ S.base c := hu.1.1
      have hret_base : e^[R_U u] u ∈ S.base c := (hR_spec u hu).1.1.1
      have hpos := hR_pos u hu
      have hge_ret : S.ret c u ≤ R_U u := by
        by_contra hlt
        exact (S.ret_spec c u hu_base).2 (R_U u) hpos (not_le.mp hlt) hret_base
      exact le_trans hS_hMin (le_trans (S.ret_bounds c u hu_base).1 hge_ret)
    let O_r : ℕ → Set X := fun r => orbitSaturation e {u ∈ U₀ | R_U u = r}
    have hO_m : ∀ r, MeasurableSet (O_r r) := fun r =>
      measurableSet_orbitSaturation e (hU₀_m.inter (hR_m (measurableSet_singleton r)))
    have hO_fwd : ∀ r, MapsTo e (O_r r) (O_r r) := fun r => mapsTo_orbitSaturation e _
    have hO_bwd : ∀ r, MapsTo e.symm (O_r r) (O_r r) := fun r => mapsTo_symm_orbitSaturation e _
    let D_gcd_of : ℕ → Set X := fun N =>
      ⋃ P ∈ (Finset.Icc K N).powerset.filter Finset.Nonempty,
        D ∩ (⋂ r ∈ P, O_r r) ∩ (⋂ r ∈ Finset.Icc K N \ P, (O_r r)ᶜ) ∩
          (⋂ (r : ℕ) (_ : ¬ P.gcd id ∣ r), (O_r r)ᶜ)
    have hD_gcd_iff : ∀ N x, x ∈ D_gcd_of N ↔
        x ∈ D ∧ (∃ r ∈ Finset.Icc K N, x ∈ O_r r) ∧
        ∀ r : ℕ, x ∈ O_r r → ((Finset.Icc K N).filter fun s => x ∈ O_r s).gcd id ∣ r := by
      intro N x
      constructor
      · intro hx
        rcases mem_iUnion₂.mp hx with ⟨P, hP, ⟨⟨⟨hxD, hPin⟩, hPout⟩, hPdvd⟩⟩
        rcases Finset.mem_filter.mp hP with ⟨hPsub, hPne⟩
        have hPsub' : P ⊆ Finset.Icc K N := Finset.mem_powerset.mp hPsub
        have hPeq : (Finset.Icc K N).filter (fun s => x ∈ O_r s) = P := by
          ext s; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hsI, hsO⟩
            by_contra hns
            exact (mem_iInter₂.mp hPout s (Finset.mem_sdiff.mpr ⟨hsI, hns⟩)) hsO
          · intro hsP; exact ⟨hPsub' hsP, mem_iInter₂.mp hPin s hsP⟩
        refine ⟨hxD, ?_, fun r hr => ?_⟩
        · rcases hPne with ⟨r₀, hr₀⟩
          exact ⟨r₀, hPsub' hr₀, mem_iInter₂.mp hPin r₀ hr₀⟩
        · rw [hPeq]
          by_contra hndvd
          exact (mem_iInter.mp (mem_iInter.mp hPdvd r) hndvd) hr
      · rintro ⟨hxD, ⟨r₀, hr₀I, hr₀O⟩, hdvd⟩
        let P : Finset ℕ := (Finset.Icc K N).filter fun s => x ∈ O_r s
        have hPne : P.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀I, hr₀O⟩⟩
        refine mem_iUnion₂.mpr ⟨P, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hPne⟩, ?_⟩
        refine ⟨⟨⟨hxD, mem_iInter₂.mpr fun r hr => (Finset.mem_filter.mp hr).2⟩,
          mem_iInter₂.mpr fun r hr hmem => ?_⟩, mem_iInter.mpr fun r =>
            mem_iInter.mpr fun hndvd hmem => hndvd (hdvd r hmem)⟩
        rcases Finset.mem_sdiff.mp hr with ⟨hrI, hrn⟩
        exact hrn (Finset.mem_filter.mpr ⟨hrI, hmem⟩)
    have hD_gcd_m : ∀ N, MeasurableSet (D_gcd_of N) := fun N =>
      MeasurableSet.biUnion (Set.to_countable _) fun P _ =>
        (((hPiece_m lbl).inter (MeasurableSet.biInter (Set.to_countable _) fun r _ =>
          hO_m r)).inter (MeasurableSet.biInter (Set.to_countable _) fun r _ =>
            (hO_m r).compl)).inter (MeasurableSet.iInter fun r =>
              MeasurableSet.iInter fun _ => (hO_m r).compl)
    have hD_gcd_fwd : ∀ N, MapsTo e (D_gcd_of N) (D_gcd_of N) := fun N x hx => by
      have hiff := (hD_gcd_iff N x).mp hx
      have hO_eq : ∀ r : ℕ, e x ∈ O_r r ↔ x ∈ O_r r := fun r =>
        ⟨fun h => by simpa [e.symm_apply_apply] using hO_bwd r h, fun h => hO_fwd r h⟩
      rw [hD_gcd_iff]
      simp_rw [hO_eq]
      exact ⟨hPiece_fwd lbl hiff.1, hiff.2.1, hiff.2.2⟩
    have hD_gcd_bwd : ∀ N, MapsTo e.symm (D_gcd_of N) (D_gcd_of N) := fun N x hx => by
      have hiff := (hD_gcd_iff N x).mp hx
      have hO_eq : ∀ r : ℕ, e.symm x ∈ O_r r ↔ x ∈ O_r r := fun r =>
        ⟨fun h => by simpa [e.apply_symm_apply] using hO_fwd r h, fun h => hO_bwd r h⟩
      rw [hD_gcd_iff]
      simp_rw [hO_eq]
      exact ⟨hPiece_bwd lbl hiff.1, hiff.2.1, hiff.2.2⟩
    have hD_gcd_mono : Monotone D_gcd_of := fun N₁ N₂ hle x hx => by
      rcases (hD_gcd_iff N₁ x).mp hx with ⟨hxD, ⟨r₀, hr₀I, hr₀O⟩, hdvd⟩
      rw [hD_gcd_iff]
      refine ⟨hxD, ⟨r₀, Finset.Icc_subset_Icc_right hle hr₀I, hr₀O⟩, fun r hr => ?_⟩
      have hsub : (Finset.Icc K N₁).filter (fun s => x ∈ O_r s) ⊆
          (Finset.Icc K N₂).filter (fun s => x ∈ O_r s) :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hle)
      have hgd : ((Finset.Icc K N₂).filter fun s => x ∈ O_r s).gcd id ∣
          ((Finset.Icc K N₁).filter fun s => x ∈ O_r s).gcd id :=
        Finset.dvd_gcd fun s hs => Finset.gcd_dvd (hsub hs)
      exact dvd_trans hgd (hdvd r hr)
    have hinter_null : μ (⋂ N : ℕ, (D \ D_gcd_of N)) = 0 := by
      refine measure_mono_null ?_ hcov0
      intro x hx
      have hxD : x ∈ D := (mem_iInter.mp hx 0).1
      refine ⟨hxD, fun hcov => ?_⟩
      simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range] at hcov
      rcases hcov with ⟨u, hu, k, _, rfl⟩
      let Sx : Set ℕ := {r : ℕ | e^[k] u ∈ O_r r}
      have hSx_ne : Sx.Nonempty := by
        refine ⟨R_U u, ?_⟩
        exact mapsTo_iterate (hO_fwd (R_U u)) k (subset_orbitSaturation e _ ⟨hu, rfl⟩)
      have hSx_min : ∀ r ∈ Sx, K ≤ r := by
        intro r hr
        change e^[k] u ∈ orbitSaturation e {u ∈ U₀ | R_U u = r} at hr
        rw [orbitSaturation_def] at hr
        rcases hr with h | h <;>
        · rcases mem_iUnion.mp h with ⟨_, v, ⟨hvU, hrv⟩, _⟩
          rw [← hrv]; exact hR_min v hvU
      rcases exists_finset_gcd_threshold (by omega : 1 ≤ K) hSx_ne hSx_min with ⟨N, hN1, hN2⟩
      exact (mem_iInter.mp hx N).2 ((hD_gcd_iff N (e^[k] u)).mpr ⟨hxD, hN1, hN2⟩)
    have hanti : Antitone (fun N => D \ D_gcd_of N) := fun N₁ N₂ hle =>
      Set.sdiff_subset_sdiff_right (hD_gcd_mono hle)
    have htend : Tendsto (fun N => μ (D \ D_gcd_of N)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop
        (fun N => ((hPiece_m lbl).diff (hD_gcd_m N)).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩
      rwa [hinter_null] at h
    let eps_lbl : ℝ≥0∞ := δ_c / (4 * ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞))
    have heps_pos : 0 < eps_lbl :=
      ENNReal.div_pos hδ_c_pos.ne' (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _))
    rcases (ENNReal.tendsto_atTop_zero.mp htend) eps_lbl heps_pos with ⟨N_ret, hN_ret⟩
    exact ⟨R_U, N_ret, D_gcd_of N_ret, hR_m, hR_min, hR_spec, hcov0,
      fun x hx => ((hD_gcd_iff N_ret x).mp hx).1, hD_gcd_m N_ret, hD_gcd_fwd N_ret,
      hD_gcd_bwd N_ret, hN_ret N_ret le_rfl, fun x hx => ((hD_gcd_iff N_ret x).mp hx).2⟩
  choose R_of N_of D_gcd_of hR_of_m hR_of_min hR_of_spec hcov_of hDg_sub hDg_m hDg_fwd
    hDg_bwd hDg_rem hDg_spec using hlbl_data
  -- Step 4: Combined cut set `E_cut := E_tiny ∪ ⋃ lbl, (Piece lbl \ D_gcd_of lbl)`
  let E_cut : Set X := E_tiny ∪ ⋃ lbl : Label, (Piece lbl \ D_gcd_of lbl)
  have hE_cut_sub : E_cut ⊆ S.cell c := by
    rintro x (hx | hx)
    · rcases mem_iUnion.mp hx with ⟨_, hxΩ, _⟩; exact hxΩ.2
    · rcases mem_iUnion.mp hx with ⟨lbl, hxP, _⟩; exact hxP.1.1.2
  have hE_cut_m : MeasurableSet E_cut :=
    hE_tiny_m.union (MeasurableSet.iUnion fun lbl => (hPiece_m lbl).diff (hDg_m lbl))
  have hE_cut_fwd : MapsTo e E_cut E_cut := by
    rintro x (hx | hx)
    · exact Or.inl (hE_tiny_fwd hx)
    · rcases mem_iUnion.mp hx with ⟨lbl, hxP, hxnD⟩
      exact Or.inr (mem_iUnion.mpr ⟨lbl, hPiece_fwd lbl hxP, fun h =>
        hxnD (by simpa [e.symm_apply_apply] using hDg_bwd lbl h)⟩)
  have hE_cut_bwd : MapsTo e.symm E_cut E_cut := by
    rintro x (hx | hx)
    · exact Or.inl (hE_tiny_bwd hx)
    · rcases mem_iUnion.mp hx with ⟨lbl, hxP, hxnD⟩
      exact Or.inr (mem_iUnion.mpr ⟨lbl, hPiece_bwd lbl hxP, fun h =>
        hxnD (by simpa [e.apply_symm_apply] using hDg_fwd lbl h)⟩)
  have hE_cut_lt : μ E_cut < δ_c / 2 := by
    have hrem_sum : μ (⋃ lbl : Label, (Piece lbl \ D_gcd_of lbl)) < δ_c / 4 := by
      have h1 : μ (⋃ lbl : Label, (Piece lbl \ D_gcd_of lbl)) ≤
          ∑ lbl : Label, μ (Piece lbl \ D_gcd_of lbl) := by
        simpa [Finset.mem_univ] using measure_biUnion_finset_le (μ := μ) Finset.univ
          (fun lbl : Label => Piece lbl \ D_gcd_of lbl)
      have h2 : ∑ lbl : Label, μ (Piece lbl \ D_gcd_of lbl) ≤
          (Fintype.card Label : ℝ≥0∞) *
            (δ_c / (4 * ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞))) := by
        calc ∑ lbl : Label, μ (Piece lbl \ D_gcd_of lbl)
            ≤ ∑ _ : Label, (δ_c / (4 * ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞))) :=
              Finset.sum_le_sum fun lbl _ => hDg_rem lbl
          _ = (Fintype.card Label : ℝ≥0∞) *
              (δ_c / (4 * ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞))) := by simp
      have h3 : (Fintype.card Label : ℝ≥0∞) *
          (δ_c / (4 * ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞))) < δ_c / 4 := by
        have hN1_ne0 : ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
        have hN1_top : ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have h4_ne0 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
        have h4_top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
        have hq_pos : δ_c / (4 * ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞)) ≠ 0 :=
          (ENNReal.div_pos hδ_c_pos.ne' (ENNReal.mul_ne_top h4_top hN1_top)).ne'
        have hq_top : δ_c / (4 * ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
          ENNReal.div_ne_top hδ_c_top (mul_ne_zero h4_ne0 hN1_ne0)
        have hcard_lt : (Fintype.card Label : ℝ≥0∞) < ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.lt_succ_self (Fintype.card Label)
        have hmul_eq : ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞) *
            (δ_c / (4 * ((Fintype.card Label + 1 : ℕ) : ℝ≥0∞))) = δ_c / 4 := by
          rw [mul_comm (4 : ℝ≥0∞), ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl hN1_ne0) (Or.inl hN1_top),
            ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hN1_ne0 hN1_top, one_mul,
            ← ENNReal.div_eq_inv_mul]
        rw [← hmul_eq]
        exact ENNReal.mul_lt_mul_left hq_pos hq_top hcard_lt
      exact lt_of_le_of_lt (h1.trans h2) h3
    have hsum2 : δ_c / 4 + δ_c / 4 = δ_c / 2 := by
      have hq : δ_c / 4 = (δ_c / 2) / 2 := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ← mul_assoc, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      rw [hq, ENNReal.add_halves]
    calc μ E_cut ≤ μ E_tiny + μ (⋃ lbl : Label, (Piece lbl \ D_gcd_of lbl)) := measure_union_le _ _
      _ < δ_c / 4 + δ_c / 4 :=
        ENNReal.add_lt_add_of_le_of_lt (measure_ne_top μ E_tiny) hE_tiny_le hrem_sum
      _ = δ_c / 2 := hsum2
  -- Build cut cells covering `E_cut`
  obtain ⟨cutCells, hcut_spec, hcut_disj, hcut_cov⟩ :=
    build_cut_cell_stage e μ hmp haper S c E_cut hE_cut_sub hE_cut_m hE_cut_fwd
      hE_cut_bwd err' herr' hMin' (by omega)
  -- Step 5: Partition each `D_gcd_of lbl` by `P₀ ∈ (Icc K (N_of lbl)).powerset` and upgrade
  let GoodKey := Σ lbl : Label, {P : Finset ℕ // P ∈ (Finset.Icc K (N_of lbl)).powerset}
  let GoodPiece : GoodKey → Set X := fun k =>
    let O_r := fun r => orbitSaturation e {u ∈ U_anc (eAnc k.1.2) ∩ Piece k.1 | R_of k.1 u = r}
    D_gcd_of k.1 ∩ (⋂ r ∈ k.2.1, O_r r) ∩ (⋂ r ∈ Finset.Icc K (N_of k.1) \ k.2.1, (O_r r)ᶜ)
  have hGP_sub : ∀ k : GoodKey, GoodPiece k ⊆ D_gcd_of k.1 := fun k x hx => hx.1.1
  have hGP_m : ∀ k : GoodKey, MeasurableSet (GoodPiece k) := fun k => by
    let O_r := fun r => orbitSaturation e {u ∈ U_anc (eAnc k.1.2) ∩ Piece k.1 | R_of k.1 u = r}
    have hOm : ∀ r, MeasurableSet (O_r r) := fun r =>
      measurableSet_orbitSaturation e (((hU_anc_m (eAnc k.1.2)).inter (hPiece_m k.1)).inter
        (hR_of_m k.1 (measurableSet_singleton r)))
    exact ((hDg_m k.1).inter (MeasurableSet.biInter (Set.to_countable _) fun r _ =>
      hOm r)).inter (MeasurableSet.biInter (Set.to_countable _) fun r _ => (hOm r).compl)
  have hGP_fwd : ∀ k : GoodKey, MapsTo e (GoodPiece k) (GoodPiece k) := fun k x hx => by
    refine ⟨⟨hDg_fwd k.1 hx.1.1, mem_iInter₂.mpr fun r hr =>
      mapsTo_orbitSaturation e _ (mem_iInter₂.mp hx.1.2 r hr)⟩,
      mem_iInter₂.mpr fun r hr hmem => (mem_iInter₂.mp hx.2 r hr)
        (by simpa [e.symm_apply_apply] using mapsTo_symm_orbitSaturation e _ hmem)⟩
  have hGP_bwd : ∀ k : GoodKey, MapsTo e.symm (GoodPiece k) (GoodPiece k) := fun k x hx => by
    refine ⟨⟨hDg_bwd k.1 hx.1.1, mem_iInter₂.mpr fun r hr =>
      mapsTo_symm_orbitSaturation e _ (mem_iInter₂.mp hx.1.2 r hr)⟩,
      mem_iInter₂.mpr fun r hr hmem => (mem_iInter₂.mp hx.2 r hr)
        (by simpa [e.apply_symm_apply] using mapsTo_orbitSaturation e _ hmem)⟩
  have hGP_disj : Pairwise fun k₁ k₂ : GoodKey => Disjoint (GoodPiece k₁) (GoodPiece k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    by_cases hlbl : k₁.1 = k₂.1
    · rcases k₁ with ⟨l₁, ⟨P₁, hP₁⟩⟩
      rcases k₂ with ⟨l₂, ⟨P₂, hP₂⟩⟩
      dsimp only at hlbl
      subst hlbl
      apply hne
      congr 1; apply Subtype.ext; ext r
      have h1 := Finset.mem_powerset.mp hP₁
      have h2 := Finset.mem_powerset.mp hP₂
      constructor
      · intro hr1; by_contra hr2
        exact (mem_iInter₂.mp hx₂.2 r (Finset.mem_sdiff.mpr ⟨h1 hr1, hr2⟩))
          (mem_iInter₂.mp hx₁.1.2 r hr1)
      · intro hr2; by_contra hr1
        exact (mem_iInter₂.mp hx₁.2 r (Finset.mem_sdiff.mpr ⟨h2 hr2, hr1⟩))
          (mem_iInter₂.mp hx₂.1.2 r hr2)
    · exact Set.disjoint_left.mp (hPiece_disj hlbl) (hDg_sub k₁.1 hx₁.1.1) (hDg_sub k₂.1 hx₂.1.1)
  have hGP_disj_cut : ∀ k : GoodKey, Disjoint (GoodPiece k) E_cut := by
    intro k
    rw [Set.disjoint_left]
    intro x hxG hxC
    have hxP : x ∈ Piece k.1 := hDg_sub k.1 hxG.1.1
    rcases hxC with hxTiny | hxRem
    · exact hxP.1.2 hxTiny
    · rcases mem_iUnion.mp hxRem with ⟨lbl', hxP', hxnD'⟩
      have heq : lbl' = k.1 := by
        by_contra hne'
        exact Set.disjoint_left.mp (hPiece_disj hne') hxP' hxP
      subst heq
      exact hxnD' hxG.1.1
  let posKeys : Finset GoodKey := Finset.univ.filter fun k => 0 < μ (GoodPiece k)
  let δ_piece : ℝ≥0∞ := δ_c / (2 * ((posKeys.card + 1 : ℕ) : ℝ≥0∞))
  have hδ_piece_pos : 0 < δ_piece :=
    ENNReal.div_pos hδ_c_pos.ne' (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _))
  have hgp_upgrade : ∀ k : posKeys, ∃ C : HTowerCell e μ (n + 1),
      C.cell ⊆ GoodPiece k.1 ∧
      μ (GoodPiece k.1 \ C.cell) = 0 ∧
      hMin' ≤ C.hMin ∧
      C.errBound ≤ err' ∧
      c_min ≤ C.minFreq ∧
      μ {x ∈ C.cell | C.part x ≠ π₀ x} < δ_piece ∧
      ∀ b ∈ C.base, IsConcatOf (S.columnSet c)
        (fun t : Fin (C.ret b) => Fin.init (itineraryWord e C.part (C.ret b) b t)) := fun k => by
    rcases k with ⟨⟨lbl, ⟨P₀, hP₀_pow⟩⟩, hk_mem⟩
    have hD_pos : 0 < μ (GoodPiece ⟨lbl, ⟨P₀, hP₀_pow⟩⟩) := (Finset.mem_filter.mp hk_mem).2
    let D := GoodPiece ⟨lbl, ⟨P₀, hP₀_pow⟩⟩
    have hD_ne : D.Nonempty := by
      by_contra hne
      have hemp : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      change 0 < μ D at hD_pos
      rw [hemp, measure_empty] at hD_pos; exact lt_irrefl 0 hD_pos
    let sp : AncPair := eAnc lbl.2
    let U₀ : Set X := U_anc sp ∩ D
    have hU₀_m' : MeasurableSet U₀ := (hU_anc_m sp).inter (hGP_m _)
    have hU₀_sub_Piece : U₀ ⊆ U_anc sp ∩ Piece lbl :=
      Set.inter_subset_inter_right _ (fun x hx => hDg_sub lbl hx.1.1)
    have hR_spec' : ∀ u ∈ U₀,
        e^[R_of lbl u] u ∈ U₀ ∧ ∀ j, 0 < j → j < R_of lbl u → e^[j] u ∉ U₀ := fun u hu => by
      have hsp := hR_of_spec lbl u (hU₀_sub_Piece hu)
      refine ⟨⟨hsp.1.1, mapsTo_iterate (hGP_fwd _) (R_of lbl u) hu.2⟩, fun j hj1 hj2 hmem =>
        hsp.2 j hj1 hj2 (hU₀_sub_Piece hmem)⟩
    have hU₀_cov' : μ (D \ ⋃ u ∈ U₀, ⋃ j ∈ Finset.range (R_of lbl u), {(e : X → X)^[j] u}) = 0 := by
      refine measure_mono_null ?_ (hcov_of lbl)
      intro x ⟨hxD, hxNot⟩
      refine ⟨hDg_sub lbl hxD.1.1, fun hcov => hxNot ?_⟩
      simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range] at hcov ⊢
      rcases hcov with ⟨u, hu, j, hj, rfl⟩
      have huD : u ∈ D := by
        have hback := mapsTo_iterate (hGP_bwd _) j hxD
        rwa [iterate_symm_left e j u] at hback
      exact ⟨u, ⟨hu.1, huD⟩, j, hj, rfl⟩
    let target : ∀ L : ℕ, (Fin L → (Fin K → Bool)) → ℝ := fun L w =>
      if hL : L ≤ K then
        let bk := lbl.1 ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩
        if bk.1 = 0 then 0 else max c_min (((bk.1 - 1 : ℕ) : ℝ) / (Q_grid : ℝ))
      else 0
    have htarget_b : ∀ L w, 0 ≤ target L w ∧ target L w ≤ 1 := fun L w => by
      dsimp only [target]
      split_ifs with hL h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hle : (lbl.1 ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩).1 - 1 ≤ Q_grid := by
          have := (lbl.1 ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩).2; omega
        have hdiv_le : (((lbl.1 ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩).1 - 1 : ℕ) : ℝ) /
            (Q_grid : ℝ) ≤ 1 := by
          rw [div_le_one hQ_posR]; exact_mod_cast hle
        exact ⟨le_trans hc_min_pos.le (le_max_left _ _), max_le hc_min_le_one hdiv_le⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hD_unif : ∀ x ∈ D, ∀ L ≤ K, ∀ w : Fin L → (Fin K → Bool),
        ∃ W₀ : ℕ, ∀ W ≥ W₀, |subwordFreq (itineraryWord e π₀ W x) w - target L w| ≤ err' / 4 := by
      intro x hxD L hL w
      let q : WordIdx := ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩
      have hxP : x ∈ Piece lbl := hDg_sub lbl hxD.1.1
      have hbk : bucket q x = lbl.1 q := hxP.2.1 q
      have hf_close : |f_w q x - target L w| ≤ err' / 8 := by
        dsimp only [target]
        simp only [hL, ↓reduceDIte]
        by_cases hf0 : f_w q x = 0
        · have hbk0 : (lbl.1 ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩).1 = 0 := by
            change (lbl.1 q).1 = 0; rw [← hbk]; simp [bucket, hf0]
          simp only [hbk0, ↓reduceIte, hf0, sub_self, abs_zero]
          linarith
        · have hbk_eq : lbl.1 q =
              ⟨min (Nat.floor (f_w q x * (Q_grid : ℝ))) Q_grid + 1, by omega⟩ := by
            rw [← hbk]; simp [bucket, hf0]
          have hbk_ne0 : (lbl.1 ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩).1 ≠ 0 := by
            change (lbl.1 q).1 ≠ 0; rw [hbk_eq]; simp
          simp only [hbk_ne0, ↓reduceIte]
          have hf_bounds := hf_w_b q x hxP.1.1.1
          have hf_pos : 0 < f_w q x := lt_of_le_of_ne hf_bounds.1 (Ne.symm hf0)
          have hf_ge_cmin : c_min ≤ f_w q x := by
            by_contra hlt
            exact hxP.1.2 (mem_iUnion.mpr ⟨q, hxP.1.1, hf_pos, not_le.mp hlt⟩)
          let m : ℕ := (lbl.1 q).1 - 1
          have hm_eq : m = min (Nat.floor (f_w q x * (Q_grid : ℝ))) Q_grid := by
            dsimp only [m]; rw [hbk_eq]; simp
          have hm_le_f : (m : ℝ) / (Q_grid : ℝ) ≤ f_w q x := by
            rw [div_le_iff₀ hQ_posR]
            have h1 : m ≤ Nat.floor (f_w q x * (Q_grid : ℝ)) := hm_eq ▸ min_le_left _ _
            exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
          have hf_le_m1 : f_w q x ≤ ((m : ℝ) + 1) / (Q_grid : ℝ) := by
            rw [le_div_iff₀ hQ_posR]
            by_cases hfl : Nat.floor (f_w q x * (Q_grid : ℝ)) ≤ Q_grid
            · have hm_fl : m = Nat.floor (f_w q x * (Q_grid : ℝ)) := by
                rw [hm_eq, min_eq_left hfl]
              rw [hm_fl]
              exact (Nat.lt_floor_add_one _).le
            · have hm_Q : m = Q_grid := by rw [hm_eq, min_eq_right (le_of_not_ge hfl)]
              rw [hm_Q]
              nlinarith [hf_bounds.2]
          have hlo : max c_min ((m : ℝ) / (Q_grid : ℝ)) ≤ f_w q x := max_le hf_ge_cmin hm_le_f
          have hhi : f_w q x - max c_min ((m : ℝ) / (Q_grid : ℝ)) ≤ 1 / (Q_grid : ℝ) := by
            have : (m : ℝ) / (Q_grid : ℝ) ≤ max c_min ((m : ℝ) / (Q_grid : ℝ)) := le_max_right _ _
            have : ((m : ℝ) + 1) / (Q_grid : ℝ) = (m : ℝ) / (Q_grid : ℝ) + 1 / (Q_grid : ℝ) :=
              add_div _ _ _
            linarith
          rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
          exact le_trans hhi hQ_err
      have hsub_lim := tendsto_subwordFreq_of_tendsto_birkhoffAverage e π₀ w
        (hf_w_lim q x hxP.1.1.1)
      have hev := (Metric.tendsto_atTop.mp hsub_lim) (err' / 8) (by linarith)
      rcases hev with ⟨W₀, hW₀⟩
      refine ⟨W₀, fun W hW => ?_⟩
      have h1 : |subwordFreq (itineraryWord e π₀ W x) w - f_w q x| < err' / 8 := by
        simpa [Real.dist_eq] using hW₀ W hW
      have htri := abs_sub_le (subwordFreq (itineraryWord e π₀ W x) w) (f_w q x) (target L w)
      linarith
    have hD_allowed : ∀ x ∈ D, ∀ L ≤ K, ∀ w : Fin L → (Fin K → Bool),
        itineraryWord e π₀ L x = w → c_min ≤ target L w := by
      intro x hxD L hL w hw
      let q : WordIdx := ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩
      have hxP : x ∈ Piece lbl := hDg_sub lbl hxD.1.1
      have hf_ne0 : f_w q x ≠ 0 := fun h0 => hf_w_zero q x hxP.1.1.1 h0 hw
      have hbk_ne0 : (lbl.1 ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩).1 ≠ 0 := by
        change (lbl.1 q).1 ≠ 0; rw [← hxP.2.1 q]; simp [bucket, hf_ne0]
      dsimp only [target]
      simp only [hL, ↓reduceDIte, hbk_ne0, ↓reduceIte]
      exact le_max_left _ _
    have hP₀_sub_Icc : P₀ ⊆ Finset.Icc K (N_of lbl) := Finset.mem_powerset.mp hP₀_pow
    have hP₀_min : ∀ r ∈ P₀, K ≤ r := fun r hr => (Finset.mem_Icc.mp (hP₀_sub_Icc hr)).1
    have hP₀_ne : P₀.Nonempty := by
      rcases hD_ne with ⟨x, hxD⟩
      rcases (hDg_spec lbl x hxD.1.1).1 with ⟨r, hrI, hrO⟩
      refine ⟨r, ?_⟩
      by_contra hnr
      exact (mem_iInter₂.mp hxD.2 r (Finset.mem_sdiff.mpr ⟨hrI, hnr⟩)) hrO
    have hP₀_wit : ∀ r ∈ P₀, ∃ u ∈ U₀, R_of lbl u = r := by
      intro r hr
      rcases hD_ne with ⟨x, hxD⟩
      have hxO := mem_iInter₂.mp hxD.1.2 r hr
      dsimp only at hxO
      rw [orbitSaturation_def] at hxO
      rcases hxO with h | h
      · rcases mem_iUnion.mp h with ⟨m, u, ⟨huU, hru⟩, hEq⟩
        have huD : u ∈ D := by
          have hback := mapsTo_iterate (hGP_bwd _) m hxD
          rw [← hEq, iterate_symm_left e m u] at hback
          exact hback
        exact ⟨u, ⟨huU.1, huD⟩, hru⟩
      · rcases mem_iUnion.mp h with ⟨m, u, ⟨huU, hru⟩, hEq⟩
        have huD : u ∈ D := by
          have hfwd := mapsTo_iterate (hGP_fwd _) m hxD
          rw [← hEq, iterate_symm_right e m u] at hfwd
          exact hfwd
        exact ⟨u, ⟨huU.1, huD⟩, hru⟩
    have hP₀_dvd : ∀ u ∈ U₀, P₀.gcd id ∣ R_of lbl u := by
      intro u hu
      have hfilt : ((Finset.Icc K (N_of lbl)).filter fun s =>
          u ∈ orbitSaturation e {v ∈ U_anc sp ∩ Piece lbl | R_of lbl v = s}) = P₀ := by
        ext s; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hsI, hsO⟩
          by_contra hns
          exact (mem_iInter₂.mp hu.2.2 s (Finset.mem_sdiff.mpr ⟨hsI, hns⟩)) hsO
        · intro hsP; exact ⟨hP₀_sub_Icc hsP, mem_iInter₂.mp hu.2.1.2 s hsP⟩
      rw [← hfilt]
      exact (hDg_spec lbl u hu.2.1.1).2 (R_of lbl u)
        (subset_orbitSaturation e _ ⟨hU₀_sub_Piece hu, rfl⟩)
    exact upgrade_good_piece e μ hmp haper S c π₀ hπ₀_m hπ₀_init D
      (fun x hx => (hDg_sub lbl hx.1.1).1.1.2) (hGP_m _) (hGP_fwd _) (hGP_bwd _) hD_pos
      sp.1 sp.2 U₀ hU₀_m' (fun u hu => ⟨hu.1.1, hu.2⟩) (R_of lbl) (hR_of_m lbl)
      (fun u hu => hR_of_min lbl u (hU₀_sub_Piece hu)) hR_spec' hU₀_cov'
      (fun u hu => hu.1.2) target htarget_b c_min hc_min_pos err' herr' hD_unif hD_allowed
      P₀ hP₀_ne hP₀_min hP₀_wit hP₀_dvd hMin' hhMin' δ_piece hδ_piece_pos
  choose gpCell hgpCell using hgp_upgrade
  refine combine_cut_and_good_cells e μ S c π₀ Ω_c E_cut hE_cut_sub err' c_min hMin' δ_c hδ_c_top
    hE_cut_lt cutCells hcut_spec hcut_disj hcut_cov GoodPiece
    (fun k x hx => (hDg_sub k.1 hx.1.1).1.1.2) hGP_disj hGP_disj_cut ?_ posKeys
    (fun k => by simp [posKeys]) gpCell hgpCell
  intro x hxΩ hxCut
  have hxGood : x ∈ Ω_good := ⟨hxΩ, fun ht => hxCut (Or.inl ht)⟩
  rw [← hPiece_cov] at hxGood
  rcases mem_iUnion.mp hxGood with ⟨lbl, hxP⟩
  have hxDg : x ∈ D_gcd_of lbl := by
    by_contra hnd
    exact hxCut (Or.inr (mem_iUnion.mpr ⟨lbl, hxP, hnd⟩))
  let O_r := fun r => orbitSaturation e {u ∈ U_anc (eAnc lbl.2) ∩ Piece lbl | R_of lbl u = r}
  let P : Finset ℕ := (Finset.Icc K (N_of lbl)).filter fun r => x ∈ O_r r
  refine ⟨⟨lbl, ⟨P, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩⟩,
    ⟨hxDg, mem_iInter₂.mpr fun r hr => (Finset.mem_filter.mp hr).2⟩,
    mem_iInter₂.mpr fun r hr hmem => ?_⟩
  rcases Finset.mem_sdiff.mp hr with ⟨hrI, hrn⟩
  exact hrn (Finset.mem_filter.mpr ⟨hrI, hmem⟩)

end SingleCellStep

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCellUpgrade
