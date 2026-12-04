module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCellUpgrade

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hansel Inductive Tower Stage Construction (`exists_next_hTowerStage`)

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

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselStageInduction

open Filter Function MeasureTheory Set Finset
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
  (IsConcatOf)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerLift
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselAnchorReturn
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCellUpgrade

section StageInduction

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_iterate_eqv (e : X ≃ᵐ X) : ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by rw [Function.iterate_succ]; exact (measurable_iterate_eqv e k).comp e.measurable

omit [MeasurableSpace X] in
private lemma mapsTo_iterate {f : X → X} {s : Set X} (hf : MapsTo f s s) :
    ∀ k : ℕ, MapsTo (f^[k]) s s
  | 0 => mapsTo_id s
  | k + 1 => by rw [Function.iterate_succ]; exact (mapsTo_iterate hf k).comp hf

private lemma measurable_itineraryWord {α : Type*} [MeasurableSpace α]
    (e : X ≃ᵐ X) {π : X → α} (hπ : Measurable π) (W : ℕ) :
    Measurable (fun x => itineraryWord e π W x) :=
  measurable_pi_iff.mpr fun i => hπ.comp (measurable_iterate_eqv e i.1)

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

private lemma flattened_disjoint
    (e : X ≃ᵐ X) (μ : Measure X)
    {n : ℕ} (S : HTowerStage e μ n)
    (cellsOf : Fin S.numCells → List (HTowerCell e μ (n + 1)))
    (tagList : List (Σ c : Fin S.numCells, Fin (cellsOf c).length))
    (htag_nodup : tagList.Nodup)
    (allCells : List (HTowerCell e μ (n + 1)))
    (hall_len : allCells.length = tagList.length)
    (hall_get : ∀ i : Fin allCells.length,
      allCells[i] = (cellsOf (tagList[i.1]'(hall_len ▸ i.2)).1)[
        (tagList[i.1]'(hall_len ▸ i.2)).2])
    (hcells_sub : ∀ c : Fin S.numCells, ∀ i : Fin (cellsOf c).length,
      (cellsOf c)[i].cell ⊆ S.cell c)
    (hcells_disj : ∀ c : Fin S.numCells, Pairwise fun i j : Fin (cellsOf c).length =>
      Disjoint ((cellsOf c)[i].cell) ((cellsOf c)[j].cell)) :
    Pairwise fun i j : Fin allCells.length =>
      Disjoint (allCells[i].cell) (allCells[j].cell) := by
  intro i j hne
  rw [hall_get i, hall_get j]
  have haux : ∀ t₁ t₂ : (Σ c : Fin S.numCells, Fin (cellsOf c).length), t₁ ≠ t₂ →
      Disjoint (cellsOf t₁.1)[t₁.2].cell (cellsOf t₂.1)[t₂.2].cell := by
    rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ hne_t
    by_cases hc : c₁ = c₂
    · subst hc
      exact hcells_disj c₁ (fun h => hne_t (by subst h; rfl))
    · exact (S.pairwise_disjoint_cell hc).mono (hcells_sub c₁ k₁) (hcells_sub c₂ k₂)
  exact haux _ _ fun heq => hne (Fin.ext ((List.Nodup.getElem_inj_iff htag_nodup).mp heq))

private lemma flattened_full_cover
    (e : X ≃ᵐ X) (μ : Measure X)
    {n : ℕ} (S : HTowerStage e μ n)
    (Ω : Set X) (hΩ_compl : μ Ωᶜ = 0)
    (cellsOf : Fin S.numCells → List (HTowerCell e μ (n + 1)))
    (tagList : List (Σ c : Fin S.numCells, Fin (cellsOf c).length))
    (htag_mem : ∀ t, t ∈ tagList)
    (allCells : List (HTowerCell e μ (n + 1)))
    (hall_len : allCells.length = tagList.length)
    (hall_get : ∀ i : Fin allCells.length,
      allCells[i] = (cellsOf (tagList[i.1]'(hall_len ▸ i.2)).1)[
        (tagList[i.1]'(hall_len ▸ i.2)).2])
    (hcells_cov : ∀ c : Fin S.numCells,
      μ ((Ω ∩ S.cell c) \ ⋃ i : Fin (cellsOf c).length, (cellsOf c)[i].cell) = 0) :
    μ (⋃ i : Fin allCells.length, allCells[i].cell)ᶜ = 0 := by
  have hsub : (⋃ i : Fin allCells.length, allCells[i].cell)ᶜ ⊆
      S.domᶜ ∪ Ωᶜ ∪ ⋃ c : Fin S.numCells,
        ((Ω ∩ S.cell c) \ ⋃ k : Fin (cellsOf c).length, (cellsOf c)[k].cell) := by
    intro x hx
    by_cases hdom : x ∈ S.dom
    · by_cases hΩx : x ∈ Ω
      · right
        rw [← S.iUnion_cell] at hdom
        rcases mem_iUnion.mp hdom with ⟨c, hxc⟩
        refine mem_iUnion.mpr ⟨c, ⟨hΩx, hxc⟩, fun hmem => hx ?_⟩
        rcases mem_iUnion.mp hmem with ⟨k, hk⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem (htag_mem ⟨c, k⟩)
        let j : Fin allCells.length := ⟨idx, hall_len.symm ▸ hidx⟩
        refine mem_iUnion.mpr ⟨j, ?_⟩
        have haux : ∀ t : (Σ c : Fin S.numCells, Fin (cellsOf c).length),
            t = ⟨c, k⟩ → (cellsOf t.1)[t.2] = (cellsOf c)[k] := by
          intro t ht; subst ht; rfl
        have hget : allCells[j] = (cellsOf c)[k] :=
          (hall_get j).trans (haux (tagList[j.1]'(hall_len ▸ j.2)) hidx_eq)
        rw [hget]
        exact hk
      · exact Or.inl (Or.inr hΩx)
    · exact Or.inl (Or.inl hdom)
  exact measure_mono_null hsub (measure_union_null (measure_union_null S.measure_dom_compl
    hΩ_compl) (measure_iUnion_null hcells_cov))

private lemma flattened_diff_lt
    (e : X ≃ᵐ X) (μ : Measure X)
    {n : ℕ} (S : HTowerStage e μ n) (π₀ : X → (Fin (n + 2) → Bool))
    (δ δ' δ_c : ℝ≥0∞) (hδ'_le : δ' ≤ δ) (hδ_c_sum : (S.numCells : ℝ≥0∞) * δ_c = δ')
    (cellsOf : Fin S.numCells → List (HTowerCell e μ (n + 1)))
    (tagList : List (Σ c : Fin S.numCells, Fin (cellsOf c).length))
    (htag_nodup : tagList.Nodup) (htag_mem : ∀ t, t ∈ tagList)
    (allCells : List (HTowerCell e μ (n + 1)))
    (hall_len : allCells.length = tagList.length)
    (hall_get : ∀ i : Fin allCells.length,
      allCells[i] = (cellsOf (tagList[i.1]'(hall_len ▸ i.2)).1)[
        (tagList[i.1]'(hall_len ▸ i.2)).2])
    (part' : X → (Fin (n + 2) → Bool))
    (hall_full : μ (⋃ i : Fin allCells.length, allCells[i].cell)ᶜ = 0)
    (hpart_eq : ∀ i : Fin allCells.length, ∀ x ∈ allCells[i].cell, part' x = allCells[i].part x)
    (hcells_diff : ∀ c : Fin S.numCells,
      ∑ i : Fin (cellsOf c).length,
        μ {x ∈ (cellsOf c)[i].cell | (cellsOf c)[i].part x ≠ π₀ x} < δ_c) :
    μ {x : X | part' x ≠ π₀ x} < δ := by
  have hsub : {x : X | part' x ≠ π₀ x} ⊆
      (⋃ i : Fin allCells.length, allCells[i].cell)ᶜ ∪
      ⋃ i : Fin allCells.length, {x ∈ allCells[i].cell | allCells[i].part x ≠ π₀ x} := by
    intro x hx
    by_cases hmem : x ∈ ⋃ i : Fin allCells.length, allCells[i].cell
    · right; rcases mem_iUnion.mp hmem with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i, hi, by rwa [← hpart_eq i x hi]⟩
    · exact Or.inl hmem
  let g : (Σ c : Fin S.numCells, Fin (cellsOf c).length) → ℝ≥0∞ :=
    fun t => μ {x ∈ (cellsOf t.1)[t.2].cell | (cellsOf t.1)[t.2].part x ≠ π₀ x}
  have hsum_eq : ∑ i : Fin allCells.length,
      μ {x ∈ allCells[i].cell | allCells[i].part x ≠ π₀ x} =
      ∑ c : Fin S.numCells, ∑ k : Fin (cellsOf c).length, g ⟨c, k⟩ := by
    rw [← Fintype.sum_sigma]
    refine Finset.sum_bij (fun i _ => tagList[i.1]'(hall_len ▸ i.2))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff htag_nodup).mp h))
      (fun t _ => by
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem (htag_mem t)
        exact ⟨⟨idx, hall_len.symm ▸ hidx⟩, Finset.mem_univ _, hidx_eq⟩)
      fun i _ => by rw [hall_get i]
  have hsum_lt : ∑ c : Fin S.numCells, ∑ k : Fin (cellsOf c).length, g ⟨c, k⟩ < δ' := by
    have hlt := ennreal_sum_lt_sum_of_nonempty
      (⟨⟨0, S.numCells_pos⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin S.numCells)).Nonempty)
      fun c _ => hcells_diff c
    have hconst : ∑ _ : Fin S.numCells, δ_c = δ' := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hδ_c_sum
    exact hconst ▸ hlt
  have hle_union : μ {x : X | part' x ≠ π₀ x} ≤
      ∑ i : Fin allCells.length, μ {x ∈ allCells[i].cell | allCells[i].part x ≠ π₀ x} := by
    calc μ {x : X | part' x ≠ π₀ x}
        ≤ μ ((⋃ i : Fin allCells.length, allCells[i].cell)ᶜ) +
          μ (⋃ i : Fin allCells.length,
            {x ∈ allCells[i].cell | allCells[i].part x ≠ π₀ x}) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ (⋃ i : Fin allCells.length,
            {x ∈ allCells[i].cell | allCells[i].part x ≠ π₀ x}) := by
          rw [hall_full, zero_add]
      _ ≤ ∑ i : Fin allCells.length,
            μ {x ∈ allCells[i].cell | allCells[i].part x ≠ π₀ x} := by
          simpa [Finset.mem_univ] using measure_biUnion_finset_le (μ := μ) Finset.univ
            (fun i : Fin allCells.length =>
              {x ∈ allCells[i].cell | allCells[i].part x ≠ π₀ x})
  exact lt_of_le_of_lt (hle_union.trans hsum_eq.le) (lt_of_lt_of_le hsum_lt hδ'_le)

private lemma stage_cell_concat_of_flat
    (e : X ≃ᵐ X) (μ : Measure X)
    {n : ℕ} (S : HTowerStage e μ n) (S' : HTowerStage e μ (n + 1))
    (D : HTowerCell e μ (n + 1)) (c : Fin S.numCells) (c' : Fin S'.numCells)
    (hcell_eq : S'.cell c' = D.cell) (hbase_eq : S'.base c' = D.base)
    (hret_eq : ∀ b, S'.ret c' b = D.ret b)
    (hpart_eq : ∀ x ∈ S'.cell c', S'.part x = D.part x)
    (hsub : D.cell ⊆ S.cell c)
    (hconcat : ∀ b ∈ D.base, IsConcatOf (S.columnSet c)
      (fun t : Fin (D.ret b) => Fin.init (itineraryWord e D.part (D.ret b) b t))) :
    S'.cell c' ⊆ S.cell c ∧
      ∀ b ∈ S'.base c', IsConcatOf (S.columnSet c)
        (fun t : Fin (S'.ret c' b) =>
          Fin.init (itineraryWord e S'.part (S'.ret c' b) b t)) := by
  refine ⟨hcell_eq ▸ hsub, fun b hb => ?_⟩
  have hb' : b ∈ D.base := hbase_eq ▸ hb
  have hret' : S'.ret c' b = D.ret b := hret_eq b
  have hit_eq : itineraryWord e S'.part (S'.ret c' b) b =
      fun j : Fin (S'.ret c' b) =>
        itineraryWord e D.part (D.ret b) b ⟨j.1, hret' ▸ j.2⟩ := by
    funext j
    have hmem : e^[j.1] b ∈ S'.cell c' :=
      mapsTo_iterate (S'.mapsTo_cell c') j.1 (S'.base_subset_cell c' hb)
    change S'.part (e^[j.1] b) = D.part (e^[j.1] b)
    exact hpart_eq (e^[j.1] b) hmem
  rcases hconcat b hb' with ⟨ws, hws_mem, hlen, hEq⟩
  exact ⟨ws, hws_mem, hlen.trans hret'.symm,
    fun j => by rw [hit_eq]; exact hEq ⟨j.1, hret' ▸ j.2⟩⟩

private lemma flatten_cells_to_stage
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (S : HTowerStage e μ n) (π₀ : X → (Fin (n + 2) → Bool))
    (A : X → Bool) (hπ₀_init : ∀ x, Fin.init (π₀ x) = S.part x)
    (hπ₀_last : ∀ x, π₀ x (Fin.last (n + 1)) = A x)
    (Ω : Set X) (hΩ_compl : μ Ωᶜ = 0)
    (err' err_eff m_floor : ℝ) (herr_eff : 0 < err_eff)
    (herr_eff_le : err_eff ≤ err') (herr_eff_m : err_eff ≤ m_floor / 4)
    (hMin' hMin_eff : ℕ) (hhMin_eff_ge : hMin' ≤ hMin_eff) (hhMin_eff_pos : 1 ≤ hMin_eff)
    (hhMin_eff_ratio : ((n + 2 : ℕ) : ℝ) / (hMin_eff : ℝ) ≤ m_floor / 4)
    (δ δ' δ_c : ℝ≥0∞) (hδ'_le : δ' ≤ δ) (hδ_c_sum : (S.numCells : ℝ≥0∞) * δ_c = δ')
    (cellsOf : Fin S.numCells → List (HTowerCell e μ (n + 1)))
    (hcells_spec : ∀ c : Fin S.numCells, ∀ i : Fin (cellsOf c).length,
      (cellsOf c)[i].cell ⊆ S.cell c ∧
      hMin_eff ≤ (cellsOf c)[i].hMin ∧
      (cellsOf c)[i].errBound ≤ err_eff ∧
      m_floor ≤ (cellsOf c)[i].minFreq ∧
      ∀ b ∈ (cellsOf c)[i].base,
        IsConcatOf (S.columnSet c)
          (fun t : Fin ((cellsOf c)[i].ret b) =>
            Fin.init (itineraryWord e (cellsOf c)[i].part ((cellsOf c)[i].ret b) b t)))
    (hcells_disj : ∀ c : Fin S.numCells, Pairwise fun i j : Fin (cellsOf c).length =>
      Disjoint ((cellsOf c)[i].cell) ((cellsOf c)[j].cell))
    (hcells_cov : ∀ c : Fin S.numCells,
      μ ((Ω ∩ S.cell c) \ ⋃ i : Fin (cellsOf c).length, (cellsOf c)[i].cell) = 0)
    (hcells_diff : ∀ c : Fin S.numCells,
      ∑ i : Fin (cellsOf c).length,
        μ {x ∈ (cellsOf c)[i].cell | (cellsOf c)[i].part x ≠ π₀ x} < δ_c) :
    ∃ S' : HTowerStage e μ (n + 1),
      hMin' ≤ S'.hMin ∧ S'.errBound ≤ err' ∧ S'.errBound ≤ S'.minFreq / 4 ∧
      ((n + 2 : ℕ) : ℝ) / (S'.hMin : ℝ) ≤ S'.minFreq / 4 ∧
      μ {x : X | Fin.init (S'.part x) ≠ S.part x} < δ ∧
      μ {x : X | S'.part x (Fin.last (n + 1)) ≠ A x} < δ ∧
      ∀ c' : Fin S'.numCells, ∃ c : Fin S.numCells,
        S'.cell c' ⊆ S.cell c ∧
        ∀ b ∈ S'.base c',
          IsConcatOf (S.columnSet c)
            (fun t : Fin (S'.ret c' b) =>
              Fin.init (itineraryWord e S'.part (S'.ret c' b) b t)) := by
  let Tagged := Σ c : Fin S.numCells, Fin (cellsOf c).length
  obtain ⟨tagList, htag_nodup, htag_mem⟩ :
      ∃ l : List Tagged, l.Nodup ∧ ∀ t : Tagged, t ∈ l :=
    ⟨(Finset.univ : Finset Tagged).toList, Finset.nodup_toList _,
      fun t => Finset.mem_toList.mpr (Finset.mem_univ t)⟩
  let allCells : List (HTowerCell e μ (n + 1)) :=
    tagList.map fun t => (cellsOf t.1)[t.2]
  have hall_len : allCells.length = tagList.length := List.length_map _
  have hall_get : ∀ i : Fin allCells.length,
      allCells[i] = (cellsOf (tagList[i.1]'(hall_len ▸ i.2)).1)[
        (tagList[i.1]'(hall_len ▸ i.2)).2] :=
    fun i => List.getElem_map _
  have hall_disj := flattened_disjoint e μ S cellsOf tagList htag_nodup allCells hall_len hall_get
    (fun c i => (hcells_spec c i).1) hcells_disj
  have hall_full := flattened_full_cover e μ S Ω hΩ_compl cellsOf tagList htag_mem allCells
    hall_len hall_get hcells_cov
  have hall_ne : allCells ≠ [] := by
    intro hemp
    have hU : (⋃ i : Fin allCells.length, allCells[i].cell) = ∅ := by ext x; simp [hemp]
    have h0 : μ (Set.univ : Set X) = 0 := by rw [hU, Set.compl_empty] at hall_full; exact hall_full
    rw [measure_univ] at h0; exact one_ne_zero h0
  obtain ⟨S', hS'_err, hS'_hMin, hS'_minFreq, hS'_cells, hS'_part⟩ :=
    HTowerStage.exists_ofCellList_minFreq allCells hall_ne hall_disj hall_full err_eff herr_eff
      fun i => by rw [hall_get i]; exact (hcells_spec _ _).2.2.1
  have hS'_hMin_eff : hMin_eff ≤ S'.hMin := hS'_hMin hMin_eff fun i => by
    rw [hall_get i]; exact (hcells_spec _ _).2.1
  have hS'_m_floor : m_floor ≤ S'.minFreq := hS'_minFreq m_floor fun i => by
    rw [hall_get i]; exact (hcells_spec _ _).2.2.2.1
  have hdiff_π₀ : μ {x : X | S'.part x ≠ π₀ x} < δ :=
    flattened_diff_lt e μ S π₀ δ δ' δ_c hδ'_le hδ_c_sum cellsOf tagList htag_nodup htag_mem
      allCells hall_len hall_get S'.part hall_full hS'_part hcells_diff
  refine ⟨S', le_trans hhMin_eff_ge hS'_hMin_eff, hS'_err.le.trans herr_eff_le, by linarith, ?_,
    lt_of_le_of_lt (measure_mono (t := {x : X | S'.part x ≠ π₀ x})
      fun x hx heq => hx (by rw [heq, hπ₀_init x])) hdiff_π₀,
    lt_of_le_of_lt (measure_mono (t := {x : X | S'.part x ≠ π₀ x})
      fun x hx heq => hx (by rw [heq, hπ₀_last x])) hdiff_π₀, fun c' => ?_⟩
  · have h1 : ((n + 2 : ℕ) : ℝ) / (S'.hMin : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / (hMin_eff : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hhMin_eff_pos)
        (by exact_mod_cast hS'_hMin_eff)
    linarith
  · rcases hS'_cells c' with ⟨i, hcell_eq, hbase_eq, hret_eq, hpart_eq⟩
    let t := tagList[i.1]'(hall_len ▸ i.2)
    have hget : allCells[i] = (cellsOf t.1)[t.2] := hall_get i
    have hsp := hcells_spec t.1 t.2
    exact ⟨t.1, stage_cell_concat_of_flat e μ S S' ((cellsOf t.1)[t.2]) t.1 c'
      (hcell_eq.trans (congrArg HTowerCell.cell hget))
      (hbase_eq.trans (congrArg HTowerCell.base hget))
      (fun b => by rw [hret_eq, hget])
      (fun x hx => by rw [hpart_eq x hx, hget]) hsp.1 hsp.2.2.2.2⟩

/-- **Hansel Inductive Stage Step**: given a purely aperiodic probability-preserving system
`(X, μ, e)` on a countably separated space, a level-`n` `HTowerStage` `S` with `n + 2 ≤ S.hMin`,
a measurable binary observable `A : X → Bool`, `err' > 0`, `δ > 0`, and `hMin' ≥ n + 3`, produces
a level-`(n + 1)` `HTowerStage` `S'` satisfying:
1. `hMin' ≤ S'.hMin`, `S'.errBound ≤ err'`, `S'.errBound ≤ S'.minFreq / 4`, and
   `((n + 2 : ℕ) : ℝ) / (S'.hMin : ℝ) ≤ S'.minFreq / 4`;
2. `μ {x | Fin.init (S'.part x) ≠ S.part x} < δ` and
   `μ {x | S'.part x (Fin.last (n + 1)) ≠ A x} < δ`;
3. every cell `c'` of `S'` lies inside some cell `c` of `S` with all `S'`-columns projecting via
   `Fin.init` into `IsConcatOf (S.columnSet c)`. -/
theorem exists_next_hTowerStage [MeasurableSpace.CountablySeparated X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    {n : ℕ} (S : HTowerStage e μ n) (hS_hMin : n + 2 ≤ S.hMin)
    (A : X → Bool) (hA : Measurable A)
    (err' : ℝ) (herr' : 0 < err')
    (δ : ℝ≥0∞) (hδ : 0 < δ)
    (hMin' : ℕ) (hhMin' : n + 3 ≤ hMin') :
    ∃ S' : HTowerStage e μ (n + 1),
      hMin' ≤ S'.hMin ∧
      S'.errBound ≤ err' ∧
      S'.errBound ≤ S'.minFreq / 4 ∧
      ((n + 2 : ℕ) : ℝ) / (S'.hMin : ℝ) ≤ S'.minFreq / 4 ∧
      μ {x : X | Fin.init (S'.part x) ≠ S.part x} < δ ∧
      μ {x : X | S'.part x (Fin.last (n + 1)) ≠ A x} < δ ∧
      ∀ c' : Fin S'.numCells, ∃ c : Fin S.numCells,
        S'.cell c' ⊆ S.cell c ∧
        ∀ b ∈ S'.base c',
          IsConcatOf (S.columnSet c)
            (fun t : Fin (S'.ret c' b) =>
              Fin.init (itineraryWord e S'.part (S'.ret c' b) b t)) := by
  classical
  let K : ℕ := n + 2
  let π₀ : X → (Fin K → Bool) := fun x => Fin.snoc (S.part x) (A x)
  have hπ₀_m : Measurable π₀ := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.lastCases ?_ ?_ i
    · simpa [π₀] using hA
    · intro j
      have heq : (fun x => π₀ x j.castSucc) = (fun f => f j) ∘ S.part := by
        funext x; simp [π₀]
      rw [heq]
      exact (measurable_pi_apply j).comp S.measurable_part
  have hπ₀_init : ∀ x, Fin.init (π₀ x) = S.part x := fun x => by
    funext i; simp [π₀, Fin.init]
  have hπ₀_last : ∀ x, π₀ x (Fin.last (n + 1)) = A x := fun x => by
    simp [π₀]
  let WordIdx := Σ L : Fin (K + 1), Fin L.1 → (Fin K → Bool)
  let AncPair := (Fin K → (Fin K → Bool)) × (Fin K → (Fin K → Bool))
  let FullIdx := WordIdx ⊕ (Fin S.numCells × AncPair)
  let SetOf : FullIdx → Set X
    | Sum.inl q => {y : X | itineraryWord e π₀ q.1.1 y = q.2}
    | Sum.inr ⟨c, p⟩ =>
        {b ∈ S.base c |
          itineraryWord e π₀ (2 * K) ((e.symm : X → X)^[K] b) = concatPair p.1 p.2}
  have hSetOf_m : ∀ idx : FullIdx, MeasurableSet (SetOf idx) := by
    rintro (q | ⟨c, p⟩)
    · exact (measurable_itineraryWord e hπ₀_m q.1.1) (measurableSet_singleton q.2)
    · exact (S.measurableSet_base c).inter
        (((measurable_itineraryWord e hπ₀_m (2 * K)).comp (measurable_iterate_eqv e.symm K))
          (measurableSet_singleton _))
  obtain ⟨f_all, Ω, hf_m, hΩ_m, hΩ_fwd, hΩ_bwd, hΩ_compl, hf_inv, hf_b, hf_lim, hf_zero⟩ :=
    exists_strictly_invariant_birkhoff_limits_fin e μ hmp SetOf hSetOf_m
  let δ' : ℝ≥0∞ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ one_pos
  have hδ'_top : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let δ_c : ℝ≥0∞ := δ' / (S.numCells : ℝ≥0∞)
  have hnum_ne0 : (S.numCells : ℝ≥0∞) ≠ 0 := by exact_mod_cast S.numCells_pos.ne'
  have hnum_top : (S.numCells : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top S.numCells
  have hδ_c_pos : 0 < δ_c := ENNReal.div_pos hδ'_pos.ne' hnum_top
  have hδ_c_top : δ_c ≠ ⊤ := ENNReal.div_ne_top hδ'_top hnum_ne0
  let E_tiny_all : ℕ → Set X := fun k =>
    ⋃ q : WordIdx,
      {x ∈ Ω | 0 < f_all (Sum.inl q) x ∧ f_all (Sum.inl q) x < 1 / ((k + 1 : ℕ) : ℝ)}
  have hE_all_m : ∀ k, MeasurableSet (E_tiny_all k) := fun k =>
    MeasurableSet.iUnion fun q => hΩ_m.inter
      ((measurableSet_lt measurable_const (hf_m (Sum.inl q))).inter
        (measurableSet_lt (hf_m (Sum.inl q)) measurable_const))
  have hE_all_anti : Antitone E_tiny_all := fun k₁ k₂ hle x hx => by
    rcases mem_iUnion.mp hx with ⟨q, hxΩ, h1, h2⟩
    refine mem_iUnion.mpr ⟨q, hxΩ, h1, lt_of_lt_of_le h2 ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
  have hE_all_emp : ⋂ k : ℕ, E_tiny_all k = ∅ := by
    ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro h
    have hkq_ex : ∀ q : WordIdx, ∃ k : ℕ,
        ¬ (0 < f_all (Sum.inl q) x ∧ f_all (Sum.inl q) x < 1 / ((k + 1 : ℕ) : ℝ)) := by
      intro q
      by_cases hpos : 0 < f_all (Sum.inl q) x
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        have hk' : 1 / ((k + 1 : ℕ) : ℝ) < f_all (Sum.inl q) x := by push_cast; exact hk
        exact ⟨k, fun hlt => not_lt.mpr hk'.le hlt.2⟩
      · exact ⟨0, fun hlt => hpos hlt.1⟩
    choose kq hkq using hkq_ex
    let kMax : ℕ := (Finset.univ : Finset WordIdx).sup kq
    rcases mem_iUnion.mp (h kMax) with ⟨q, _, h1, h2⟩
    have hle : kq q ≤ kMax := Finset.le_sup (f := kq) (Finset.mem_univ q)
    have hdiv : 1 / ((kMax + 1 : ℕ) : ℝ) ≤ 1 / ((kq q + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
    exact hkq q ⟨h1, lt_of_lt_of_le h2 hdiv⟩
  have hk_min_ex : ∃ k_min : ℕ, μ (E_tiny_all k_min) ≤ δ_c / 4 := by
    have htend := tendsto_measure_iInter_atTop (fun k => (hE_all_m k).nullMeasurableSet)
      hE_all_anti ⟨0, measure_ne_top μ _⟩
    rw [hE_all_emp, measure_empty] at htend
    have hδ4 : (0 : ℝ≥0∞) < δ_c / 4 := ENNReal.div_pos hδ_c_pos.ne' (by norm_num)
    rcases (ENNReal.tendsto_atTop_zero.mp htend) (δ_c / 4) hδ4 with ⟨k₀, hk₀⟩
    exact ⟨k₀, hk₀ k₀ le_rfl⟩
  rcases hk_min_ex with ⟨k_min, hE_all_le⟩
  let c_min : ℝ := 1 / ((k_min + 1 : ℕ) : ℝ)
  let c_cut : ℝ := 1 / ((2 * (S.hMax + 2) * (2 * (n + 2) * S.hMax + S.hMax) : ℕ) : ℝ)
  have hc_min_pos : 0 < c_min := by positivity
  have hc_cut_pos : 0 < c_cut := by
    have hSmax : 0 < S.hMax := lt_of_lt_of_le S.hMin_pos S.hMin_le_hMax
    have hdenom : 0 < 2 * (S.hMax + 2) * (2 * (n + 2) * S.hMax + S.hMax) := by positivity
    dsimp only [c_cut]; positivity
  let m_floor : ℝ := min c_min c_cut
  have hm_floor_pos : 0 < m_floor := lt_min hc_min_pos hc_cut_pos
  let err_eff : ℝ := min err' (m_floor / 4)
  have herr_eff : 0 < err_eff := lt_min herr' (by linarith)
  let hMin_eff : ℕ := max hMin' (Nat.ceil (4 * ((n + 2 : ℕ) : ℝ) / m_floor) + 1)
  have hhMin_eff_ge : hMin' ≤ hMin_eff := le_max_left _ _
  have hhMin_eff_ratio : ((n + 2 : ℕ) : ℝ) / (hMin_eff : ℝ) ≤ m_floor / 4 := by
    have hceil : 4 * ((n + 2 : ℕ) : ℝ) / m_floor ≤ (hMin_eff : ℝ) := by
      have h1 : 4 * ((n + 2 : ℕ) : ℝ) / m_floor ≤
          ((Nat.ceil (4 * ((n + 2 : ℕ) : ℝ) / m_floor) : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (4 * ((n + 2 : ℕ) : ℝ) / m_floor) ≤ hMin_eff :=
        le_trans (Nat.le_succ _) (le_max_right _ _)
      exact le_trans h1 (by exact_mod_cast h2)
    have hhMin_posR : (0 : ℝ) < (hMin_eff : ℝ) := by
      have : 1 ≤ hMin_eff := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ hhMin_posR (by norm_num : (0 : ℝ) < 4)]
    have hmul := (div_le_iff₀ hm_floor_pos).mp hceil
    nlinarith
  have hcell_up : ∀ c : Fin S.numCells, ∃ cells : List (HTowerCell e μ (n + 1)),
      (∀ i : Fin cells.length,
        cells[i].cell ⊆ S.cell c ∧
        hMin_eff ≤ cells[i].hMin ∧
        cells[i].errBound ≤ err_eff ∧
        m_floor ≤ cells[i].minFreq ∧
        ∀ b ∈ cells[i].base,
          IsConcatOf (S.columnSet c)
            (fun t : Fin (cells[i].ret b) =>
              Fin.init (itineraryWord e cells[i].part (cells[i].ret b) b t))) ∧
      (Pairwise fun i j : Fin cells.length => Disjoint (cells[i].cell) (cells[j].cell)) ∧
      μ ((Ω ∩ S.cell c) \ ⋃ i : Fin cells.length, cells[i].cell) = 0 ∧
      ∑ i : Fin cells.length, μ {x ∈ cells[i].cell | cells[i].part x ≠ π₀ x} < δ_c := fun c =>
    upgrade_single_cell e μ hmp haper S hS_hMin c π₀ hπ₀_m hπ₀_init Ω hΩ_m hΩ_fwd hΩ_bwd
      (fun q => f_all (Sum.inl q)) (fun q => hf_m (Sum.inl q))
      (fun q => hf_inv (Sum.inl q)) (fun q => hf_b (Sum.inl q))
      (fun q => hf_lim (Sum.inl q))
      (fun q x hx h0 => hf_zero (Sum.inl q) x hx h0)
      (fun p => f_all (Sum.inr (c, p))) (fun p => hf_m (Sum.inr (c, p)))
      (fun p => hf_inv (Sum.inr (c, p))) (fun p => hf_lim (Sum.inr (c, p)))
      k_min err_eff herr_eff hMin_eff (by omega) δ_c hδ_c_pos hδ_c_top
      (le_trans (measure_mono fun x hx => by
        rcases mem_iUnion.mp hx with ⟨q, hxΩc, h1, h2⟩
        exact mem_iUnion.mpr ⟨q, hxΩc.1, h1, h2⟩) hE_all_le)
  choose cellsOf hcells_spec hcells_disj hcells_cov hcells_diff using hcell_up
  exact flatten_cells_to_stage e μ S π₀ A hπ₀_init hπ₀_last Ω hΩ_compl err' err_eff m_floor
    herr_eff (min_le_left _ _) (min_le_right _ _) hMin' hMin_eff hhMin_eff_ge (by omega)
    hhMin_eff_ratio δ δ' δ_c (min_le_left _ _) (ENNReal.mul_div_cancel hnum_ne0 hnum_top)
    cellsOf hcells_spec hcells_disj hcells_cov hcells_diff

end StageInduction

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselStageInduction
