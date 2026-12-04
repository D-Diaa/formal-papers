module

public import PaperLib.Combinatorics.LatinSquare.IsotopeBalance
public import PaperLib.Combinatorics.LatinSquare.SingleCellRepair

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Iterative Defect Elimination on Prolonged Abelian Templates

This module executes the two-phase completion and conflict-elimination loop on a prolonged abelian
carrier `(ZMod m × (Fin D → ZMod 2)) ⊕ Fin t`:

1. **Partial-square embedding loop**: starting from a reference square `L₀` that agrees with group
   addition `(r, c) ↦ r + c` outside `S_snd`, each filled cell `(r₀, c₀)` of a `k`-bounded partial
   Latin square `P` is repaired (if `L r₀ c₀ ≠ v₀`) via
   `PaperLib.LatinSquare.exists_fixCellTo_colSwaps` and adjoined to the locked set `locked`, never
   creating new `A`-violations and preserving row/column uniqueness of `P` so `(L.rdiv v₀ c₀, c₀)`
   and `(r₀, L.ldiv r₀ v₀)` remain unlocked.
2. **Residual violation-elimination loop
   (`LatinSquare.exists_latinSquare_extending_avoiding_prolonged`)**: locking the entire domain of
   `P`, each remaining `A`-violating cell `(r₀, c₀)` (which lies outside `filledDom P` by
   `IsCompatiblePartialArray P A`) is reassigned to an `A`-compatible group symbol `Sum.inl s₀`
   whose row and column divisions avoid `filledDom P`, strictly decreasing the `A`-violation count
   until a bundled `LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)` extending `P` and avoiding
   `A` is obtained.

## Main declarations

- `LatinSquare.exists_latinSquare_extending_avoiding_prolonged`: full two-phase defect elimination
  producing a completion `L'` of `P` avoiding `A` on `(ZMod m × (Fin D → ZMod 2)) ⊕ Fin t`.
-/

public section

namespace LatinSquare

open PaperLib.LatinSquare

/-! ### Iterative two-phase completion and conflict elimination -/

section DefectEliminationLoop

private lemma card_filter_inj_mem_finset {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S : Finset β) :
    (Finset.univ.filter (fun a : α ↦ f a ∈ S)).card ≤ S.card :=
  Finset.card_le_card_of_injOn f (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ hf h)

private lemma card_filter_inj_pred {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (P : β → Prop) {instP : DecidablePred P}
    [DecidablePred (fun a : α ↦ P (f a))] :
    (Finset.univ.filter (fun a : α ↦ P (f a))).card ≤
      (@Finset.filter β P instP Finset.univ).card := by
  classical
  rw [Finset.filter_congr_decidable Finset.univ (fun a : α ↦ P (f a)),
      @Finset.filter_congr_decidable β Finset.univ P instP (Classical.decPred P)]
  clear instP
  exact Finset.card_le_card_of_injOn f
    (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ hf h)

private lemma bad_count_lt_card_G {m D t B k S_c cT cS cB cK cC : ℕ} [NeZero m]
    (ht_card : 24 * t ≤ m * 2 ^ D) (hS_snd : 24 * S_c ≤ 2 ^ D)
    (hslack : 2000000 * (B + k + 80000) ≤ 2 ^ D)
    (hcTS : cT + cS ≤ 10) (hcB : cB ≤ 20) (hcK : cK ≤ 20) (hcC : cC ≤ 50) :
    cT * t + cS * (m * S_c) + cB * B + cK * k + cC <
      Fintype.card (ZMod m × (Fin D → ZMod 2)) := by
  have hm : 0 < m := NeZero.pos m
  have hcard : Fintype.card (ZMod m × (Fin D → ZMod 2)) = m * 2 ^ D := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard]
  have h1 : 24 * (cT * t + cS * (m * S_c)) ≤ 10 * (m * 2 ^ D) := by
    calc 24 * (cT * t + cS * (m * S_c))
        = cT * (24 * t) + cS * (m * (24 * S_c)) := by ring
      _ ≤ cT * (m * 2 ^ D) + cS * (m * 2 ^ D) :=
          Nat.add_le_add (Nat.mul_le_mul_left cT ht_card)
            (Nat.mul_le_mul_left cS (Nat.mul_le_mul_left m hS_snd))
      _ = (cT + cS) * (m * 2 ^ D) := by ring
      _ ≤ 10 * (m * 2 ^ D) := Nat.mul_le_mul_right _ hcTS
  have h2 : 24 * (cB * B + cK * k + cC) < m * 2 ^ D := by
    have hb1 : cB * B ≤ 20 * B := Nat.mul_le_mul_right B hcB
    have hk1 : cK * k ≤ 20 * k := Nat.mul_le_mul_right k hcK
    have hlow : 24 * (cB * B + cK * k + cC) < 2000000 * (B + k + 80000) := by
      calc 24 * (cB * B + cK * k + cC)
          ≤ 24 * (20 * B + 20 * k + 50) :=
            Nat.mul_le_mul_left 24 (Nat.add_le_add (Nat.add_le_add hb1 hk1) hcC)
        _ = 480 * (B + k) + 1200 := by ring
        _ < 2000000 * (B + k) + 2000000 * 80000 :=
            Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (B + k) (by decide)) (by decide)
        _ = 2000000 * (B + k + 80000) := by ring
    exact lt_of_lt_of_le (lt_of_lt_of_le hlow hslack) (Nat.le_mul_of_pos_left (2 ^ D) hm)
  omega

private lemma exists_not_bad_of_card_lt {α : Type*} [Fintype α]
    (bad : α → Prop) [DecidablePred bad]
    (hlt : (Finset.univ.filter bad).card < Fintype.card α) :
    ∃ x : α, ¬ bad x := by
  classical
  obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty (s := Finset.univ \ Finset.univ.filter bad)
    (fun hemp ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_univ] at hle
      omega)
  exact ⟨x, fun hb ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hb⟩)⟩

private def filledDom {α : Type*} [Fintype α] (P : α → α → Option α) : Finset (α × α) :=
  Finset.univ.filter (fun rc : α × α ↦ (P rc.1 rc.2).isSome)

private def violCells {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) (A : α → α → Finset α) : Finset (α × α) :=
  Finset.univ.filter (fun rc : α × α ↦ L rc.1 rc.2 ∈ A rc.1 rc.2)

private lemma card_violCells_eq {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) (A : α → α → Finset α) :
    (violCells L A).card = L.arrayViolationCount A := by
  rw [violCells, arrayViolationCount_def, Finset.univ_product_univ]

private lemma isLockedSparse_of_sub_filledDom {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {P : α → α → Option α} {L : LatinSquare α} {locked : Finset (α × α)}
    (hrow : ∀ r, rowFilledCount P r ≤ k)
    (hcol : ∀ c, colFilledCount P c ≤ k)
    (hsym : ∀ s, symFilledCount P s ≤ k)
    (hsub : locked ⊆ filledDom P)
    (hagr : ∀ rc ∈ locked, P rc.1 rc.2 = some (L rc.1 rc.2)) :
    IsLockedSparse k L locked := by
  refine ⟨fun r ↦ ?_, fun c ↦ ?_, fun s ↦ ?_⟩
  · refine (Finset.card_le_card (t := filledColsInRow P r) fun c hc ↦ ?_).trans
      (rowFilledCount_def P r ▸ hrow r)
    have hm := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hc).2)).2
    exact mem_filledColsInRow_iff.mpr (Option.isSome_iff_ne_none.mp hm)
  · refine (Finset.card_le_card (t := filledRowsInCol P c) fun r hr ↦ ?_).trans
      (colFilledCount_def P c ▸ hcol c)
    have hm := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hr).2)).2
    exact mem_filledRowsInCol_iff.mpr (Option.isSome_iff_ne_none.mp hm)
  · refine (Finset.card_le_card
      (t := Finset.univ.filter (fun rc : α × α ↦ P rc.1 rc.2 = some s)) fun rc hrc ↦ ?_).trans
      (symFilledCount_def P s ▸ hsym s)
    rcases (Finset.mem_filter.mp hrc).2 with ⟨hl, heq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ rc, heq ▸ hagr rc hl⟩

private lemma apply_single_repair {m D t k B : ℕ} [NeZero m]
    (hB : 0 < B) (hD : 30 ≤ D) (hodd : Odd m)
    (hm_cases : m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021))
    (ht_card : 24 * t ≤ m * 2 ^ D)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    (L : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {locked : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    (hlock : IsLockedSparse k L locked)
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    (hexcl_card : exclG.card ≤ B * B)
    (hlock_ex : ∀ rc : (ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)),
      (Sum.inl rc.1, Sum.inl rc.2) ∈ locked → rc ∈ exclG)
    (hclean : ∀ r c : ZMod m × (Fin D → ZMod 2), (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd →
      L (Sum.inl r) (Sum.inl c) = Sum.inl (r + c))
    (hslack : 2000000 * (B + k + 80000) ≤ 2 ^ D)
    {r0 c0 v0 : (ZMod m × (Fin D → ZMod 2)) ⊕ Fin t}
    (hw_ne : L r0 c0 ≠ v0) (hv_av : v0 ∉ A r0 c0)
    (hl0 : (r0, c0) ∉ locked)
    (hl_r1 : (L.rdiv v0 c0, c0) ∉ locked)
    (hl_c1 : (r0, L.ldiv r0 v0) ∉ locked) :
    ∃ (L' : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
      (exclG' : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))),
      L' r0 c0 = v0 ∧
      (∀ rc ∈ locked, L' rc.1 rc.2 = L rc.1 rc.2) ∧
      violCells L' A ⊆ (violCells L A).erase (r0, c0) ∧
      exclG'.card ≤ exclG.card + defectStepCellBound m ∧
      (∀ rc : (ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)),
        (Sum.inl rc.1, Sum.inl rc.2) ∈ insert (r0, c0) locked → rc ∈ exclG') ∧
      ∀ r c : ZMod m × (Fin D → ZMod 2), (r, c) ∉ exclG' → c.2 - φ₂ r.2 ∉ S_snd →
        L' (Sum.inl r) (Sum.inl c) = Sum.inl (r + c) := by
  classical
  have hexcl := isGoodExclSlice_of_card_le hB hexcl_card
  have hclean_cell : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd →
      IsCleanAddCell L (Finset.univ \ locked) r c := fun r c hnot hsnd ↦
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ hnot (hlock_ex (r, c) hm)⟩,
     hclean r c hnot hsnd⟩
  have hm_le : m ≤ 1021 := by rcases hm_cases with rfl | ⟨_, _, h⟩ <;> omega
  have hcard :
      3 * Fintype.card (Fin t) + 5 * (2 * B + m * S_snd.card) +
        2 * (exclBadRows B exclG).card + 2 * (exclBadSyms B exclG).card + 8 * k + 29 <
        Fintype.card (ZMod m × (Fin D → ZMod 2)) := by
    have hlt := bad_count_lt_card_G ht_card hS_snd hslack
      (cT := 3) (cS := 5) (cB := 14) (cK := 8) (cC := 29)
      (by omega) (by omega) (by omega) (by omega)
    have h1 : (exclBadRows B exclG).card ≤ B := hexcl.1
    have h2 : (exclBadSyms B exclG).card ≤ B := hexcl.2.2.1
    rw [Fintype.card_fin]
    omega
  let forb0 : Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) := ∅
  obtain ⟨sw, hlen, hr0c0_sw, hsub_sw, hval0, hav_sw, hrm_sw⟩ := exists_fixCellTo_colSwaps
    (R := routedTwoRowSwapBound m) (E := 2 * B + m * S_snd.card)
    L hA hlock (badRows := exclBadRows B exclG) (badSyms := exclBadSyms B exclG)
    (fun r u ↦ IsRouterEndpointReady φ₂ S_snd exclG (exclBadCols B exclG) forb0 r u)
    (fun r u hr ↦ by
      have hc := hclean_cell r (u - r) hr.2.1 hr.2.2.1
      rw [hc.2, add_sub_cancel])
    (fun r hr inst ↦ by
      let inst := inst
      simpa [forb0] using card_not_isRouterEndpointReady_fixedRow_le φ₂ S_snd hexcl forb0 hr)
    (fun u hu inst ↦ by
      let inst := inst
      simpa [forb0] using card_not_isRouterEndpointReady_fixedSym_le hφ₂ S_snd hexcl forb0 hu)
    hcard
    (fun sw_prev hlen_prev hsub_prev hav_prev P_fut hP_card hnot_fut
        {r_a r_b a b} hr_ne hra_good hrb_good ha_good hb_good hra_ready hrb_ready
        hca_not_prev hcb_not_prev hca_not_fut hcb_not_fut ↦ by
      have hL_prev : sw_prev.length ≤ 32000 := by
        rw [routedTwoRowSwapBound_eq] at hlen_prev
        have hm' : 10 + 5 * (6 * m + 250) ≤ 32000 :=
          Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5
            (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hm_le) 250)) 10) (by decide)
        exact hlen_prev.trans hm'
      exact exists_protected_routed_twoRowSwap hD hodd hm_cases hφ₂ S_snd hS_snd hA hexcl
        hclean_cell hslack le_rfl hL_prev hsub_prev hav_prev P_fut hP_card hnot_fut hr_ne
        hra_good hrb_good ha_good hb_good hra_ready.1 hrb_ready.1 hra_ready.2.1 hrb_ready.2.1
        hra_ready.2.2.1 hrb_ready.2.2.1 hca_not_prev hcb_not_prev hca_not_fut hcb_not_fut)
    hw_ne hv_av hl0 hl_r1 hl_c1
  let L' : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) :=
    ⟨applyColSwaps L sw, row_bijective_of_rowMultiset_eq L hrm_sw,
     applyColSwaps_col_bijective L.col_bijective sw⟩
  have hL'_apply : ∀ r c, L' r c = applyColSwaps L sw r c := fun _ _ ↦ rfl
  let exclG' := exclG ∪ colSwapCellsG sw
  refine ⟨L', exclG', hval0, ?_, ?_, ?_, ?_, ?_⟩
  · intro rc hrc
    rw [hL'_apply]
    exact applyColSwaps_eq_of_notMem L sw fun hm ↦ (Finset.mem_sdiff.mp (hsub_sw hm)).2 hrc
  · intro rc hrc
    have hm_A : applyColSwaps L sw rc.1 rc.2 ∈ A rc.1 rc.2 := (Finset.mem_filter.mp hrc).2
    have hnot_sw : rc ∉ colSwapCells sw := fun hm ↦ hav_sw rc hm hm_A
    have hne0 : rc ≠ (r0, c0) := fun heq ↦ hnot_sw (heq ▸ hr0c0_sw)
    rw [applyColSwaps_eq_of_notMem L sw hnot_sw] at hm_A
    exact Finset.mem_erase.mpr ⟨hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ rc, hm_A⟩⟩
  · dsimp only [exclG']
    have hswG := card_colSwapCellsG_le sw
    have hcu := Finset.card_union_le exclG (colSwapCellsG sw)
    have hlen' : 2 * sw.length + 1 ≤ singleCellCellBound (routedTwoRowSwapBound m) :=
      card_le_singleCellCellBound hlen
    have hcell_eq : singleCellCellBound (routedTwoRowSwapBound m) = defectStepCellBound m := by
      rw [singleCellCellBound_eq, routedTwoRowSwapBound_eq, defectStepCellBound_eq]
      ring
    omega
  · intro rc hrc
    rcases Finset.mem_insert.mp hrc with heq | hmem
    · exact Finset.mem_union_right _ ((mem_colSwapCellsG_iff sw rc).mpr (heq ▸ hr0c0_sw))
    · exact Finset.mem_union_left _ (hlock_ex rc hmem)
  · intro r c hnot hsnd
    have hnot1 : (r, c) ∉ exclG := fun h ↦ hnot (Finset.mem_union_left _ h)
    have hnot2 : (Sum.inl r, Sum.inl c) ∉ colSwapCells sw := fun h ↦
      hnot (Finset.mem_union_right _ ((mem_colSwapCellsG_iff sw (r, c)).mpr h))
    rw [hL'_apply, applyColSwaps_eq_of_notMem L sw hnot2]
    exact hclean r c hnot1 hsnd

private lemma exists_partialExtends_loop {m D t k B : ℕ} [NeZero m]
    (hB : 0 < B) (hD : 30 ≤ D) (hodd : Odd m)
    (hm_cases : m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021))
    (ht_card : 24 * t ≤ m * 2 ^ D)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    {P : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Option ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hP : IsPartialLatinSquare P)
    (hP_row : ∀ r, rowFilledCount P r ≤ k)
    (hP_col : ∀ c, colFilledCount P c ≤ k)
    (hP_sym : ∀ s, symFilledCount P s ≤ k)
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    (hcomp : IsCompatiblePartialArray P A)
    (hslack : 2000000 * (B + k + 80000) ≤ 2 ^ D)
    {B_cap : ℕ} (hB_cap : B_cap ≤ B * B) :
    ∀ (rem : ℕ) (L : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
      (locked : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
        ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)))
      (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))),
      (filledDom P \ locked).card ≤ rem →
      locked ⊆ filledDom P →
      (∀ rc ∈ locked, P rc.1 rc.2 = some (L rc.1 rc.2)) →
      (∀ rc : (ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)),
        (Sum.inl rc.1, Sum.inl rc.2) ∈ locked → rc ∈ exclG) →
      (∀ r c : ZMod m × (Fin D → ZMod 2), (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd →
        L (Sum.inl r) (Sum.inl c) = Sum.inl (r + c)) →
      exclG.card + rem * defectStepCellBound m ≤ B_cap →
      ∃ (L₁ : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
        (exclG₁ : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))),
        (∀ rc ∈ filledDom P, P rc.1 rc.2 = some (L₁ rc.1 rc.2)) ∧
        violCells L₁ A ⊆ violCells L A ∧
        exclG₁.card ≤ B_cap ∧
        (∀ rc : (ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)),
          (Sum.inl rc.1, Sum.inl rc.2) ∈ filledDom P → rc ∈ exclG₁) ∧
        ∀ r c : ZMod m × (Fin D → ZMod 2), (r, c) ∉ exclG₁ → c.2 - φ₂ r.2 ∉ S_snd →
          L₁ (Sum.inl r) (Sum.inl c) = Sum.inl (r + c)
  | 0, L, locked, exclG, hrem, _, hagr, hlock_ex, hclean, hbud => by
    have hsub_all : filledDom P ⊆ locked :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem))
    exact ⟨L, exclG, fun rc hrc ↦ hagr rc (hsub_all hrc), Finset.Subset.rfl,
      by omega, fun rc hrc ↦ hlock_ex rc (hsub_all hrc), hclean⟩
  | rem + 1, L, locked, exclG, hrem, hsub, hagr, hlock_ex, hclean, hbud => by
    classical
    by_cases hemp : filledDom P \ locked = ∅
    · have hsub_all : filledDom P ⊆ locked := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact ⟨L, exclG, fun rc hrc ↦ hagr rc (hsub_all hrc), Finset.Subset.rfl,
        by omega, fun rc hrc ↦ hlock_ex rc (hsub_all hrc), hclean⟩
    · obtain ⟨⟨r0, c0⟩, hrc0⟩ := Finset.nonempty_of_ne_empty hemp
      have hmem_dom : (r0, c0) ∈ filledDom P := (Finset.mem_sdiff.mp hrc0).1
      have hl0 : (r0, c0) ∉ locked := (Finset.mem_sdiff.mp hrc0).2
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hmem_dom).2
      have hv_av : v0 ∉ A r0 c0 := isCompatiblePartialArray_iff.mp hcomp r0 c0 v0 hv0
      let locked' := insert (r0, c0) locked
      have hsdiff_eq : filledDom P \ locked' = (filledDom P \ locked).erase (r0, c0) := by
        ext rc; simp [locked', Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hrem' : (filledDom P \ locked').card ≤ rem := by
        rw [hsdiff_eq, Finset.card_erase_of_mem hrc0]; omega
      have hsub' : locked' ⊆ filledDom P := Finset.insert_subset hmem_dom hsub
      by_cases hw_eq : L r0 c0 = v0
      · let extra := Finset.univ.filter
          (fun rc : (ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)) ↦
            (Sum.inl rc.1, Sum.inl rc.2) = (r0, c0))
        have hextra_le : extra.card ≤ 1 := Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ by
          have heq := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
          exact Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2)
        have hpos_step : 1 ≤ defectStepCellBound m := by rw [defectStepCellBound_eq]; omega
        have hbud' : (exclG ∪ extra).card + rem * defectStepCellBound m ≤ B_cap := by
          have hcu := Finset.card_union_le exclG extra
          rw [Nat.succ_mul] at hbud
          omega
        refine exists_partialExtends_loop hB hD hodd hm_cases ht_card hφ₂ S_snd hS_snd
          hP hP_row hP_col hP_sym hA hcomp hslack hB_cap rem L locked' (exclG ∪ extra)
          hrem' hsub' ?_ ?_ ?_ hbud'
        · intro rc hrc
          rcases Finset.mem_insert.mp hrc with rfl | hm
          · exact hw_eq.symm ▸ hv0
          · exact hagr rc hm
        · intro rc hrc
          rcases Finset.mem_insert.mp hrc with heq | hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ rc, heq⟩)
          · exact Finset.mem_union_left _ (hlock_ex rc hm)
        · intro r c hnot hsnd
          exact hclean r c (fun h ↦ hnot (Finset.mem_union_left _ h)) hsnd
      · have hl_r1 : (L.rdiv v0 c0, c0) ∉ locked := fun hm ↦ hw_eq (by
          have hp1 : P (L.rdiv v0 c0) c0 = some v0 :=
            (hagr _ hm).trans (congrArg some (L.apply_rdiv v0 c0))
          have hr_eq : L.rdiv v0 c0 = r0 := (isPartialLatinSquare_iff.mp hP).2 c0 _ r0 v0 hp1 hv0
          exact (hr_eq ▸ L.apply_rdiv v0 c0 : L r0 c0 = v0))
        have hl_c1 : (r0, L.ldiv r0 v0) ∉ locked := fun hm ↦ hw_eq (by
          have hp1 : P r0 (L.ldiv r0 v0) = some v0 :=
            (hagr _ hm).trans (congrArg some (L.apply_ldiv r0 v0))
          have hc_eq : L.ldiv r0 v0 = c0 := (isPartialLatinSquare_iff.mp hP).1 r0 _ c0 v0 hp1 hv0
          exact (hc_eq ▸ L.apply_ldiv r0 v0 : L r0 c0 = v0))
        have hlock_sp := isLockedSparse_of_sub_filledDom hP_row hP_col hP_sym hsub hagr
        obtain ⟨L', exclG', hval0, hpres, hviol_sub, hex_le, hlock_ex', hclean'⟩ :=
          apply_single_repair hB hD hodd hm_cases ht_card hφ₂ S_snd hS_snd L hA hlock_sp
            (by omega) hlock_ex hclean hslack hw_eq hv_av hl0 hl_r1 hl_c1
        have hbud' : exclG'.card + rem * defectStepCellBound m ≤ B_cap := by
          rw [Nat.succ_mul] at hbud; omega
        obtain ⟨L₁, exclG₁, hagr₁, hviol₁, hcap₁, hlex₁, hcl₁⟩ :=
          exists_partialExtends_loop hB hD hodd hm_cases ht_card hφ₂ S_snd hS_snd
            hP hP_row hP_col hP_sym hA hcomp hslack hB_cap rem L' locked' exclG'
            hrem' hsub'
            (fun rc hrc ↦ (Finset.mem_insert.mp hrc).elim
              (fun heq ↦ heq ▸ hval0.symm ▸ hv0)
              (fun hm ↦ hpres rc hm ▸ hagr rc hm))
            hlock_ex' hclean' hbud'
        exact ⟨L₁, exclG₁, hagr₁, hviol₁.trans (hviol_sub.trans (Finset.erase_subset _ _)),
          hcap₁, hlex₁, hcl₁⟩

private lemma exists_avoidsArray_loop {m D t k B : ℕ} [NeZero m]
    (hB : 0 < B) (hD : 30 ≤ D) (hodd : Odd m)
    (hm_cases : m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021))
    (ht_card : 24 * t ≤ m * 2 ^ D)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    {P : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Option ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hP_row : ∀ r, rowFilledCount P r ≤ k)
    (hP_col : ∀ c, colFilledCount P c ≤ k)
    (hP_sym : ∀ s, symFilledCount P s ≤ k)
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    (hcomp : IsCompatiblePartialArray P A)
    (hslack : 2000000 * (B + k + 80000) ≤ 2 ^ D) :
    ∀ (rem : ℕ) (L : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
      (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))),
      (violCells L A).card ≤ rem →
      (∀ rc ∈ filledDom P, P rc.1 rc.2 = some (L rc.1 rc.2)) →
      (∀ rc : (ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)),
        (Sum.inl rc.1, Sum.inl rc.2) ∈ filledDom P → rc ∈ exclG) →
      (∀ r c : ZMod m × (Fin D → ZMod 2), (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd →
        L (Sum.inl r) (Sum.inl c) = Sum.inl (r + c)) →
      exclG.card + rem * defectStepCellBound m ≤ B * B →
      ∃ L₂ : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t),
        PartialExtends P L₂ ∧ L₂.AvoidsArray A
  | 0, L, _, hrem, hagr, _, _, _ => by
    have hemp : violCells L A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
    refine ⟨L, partialExtends_iff.mpr fun r c s hp ↦ ?_, avoidsArray_iff.mpr fun r c hm ↦ ?_⟩
    · have hmem : (r, c) ∈ filledDom P :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩
      exact Option.some.inj ((hagr (r, c) hmem).symm.trans hp)
    · exact Finset.notMem_empty (r, c)
        (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  | rem + 1, L, exclG, hrem, hagr, hlock_ex, hclean, hbud => by
    classical
    by_cases hemp : violCells L A = ∅
    · refine ⟨L, partialExtends_iff.mpr fun r c s hp ↦ ?_, avoidsArray_iff.mpr fun r c hm ↦ ?_⟩
      · have hmem : (r, c) ∈ filledDom P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩
        exact Option.some.inj ((hagr (r, c) hmem).symm.trans hp)
      · exact Finset.notMem_empty (r, c)
          (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    · obtain ⟨⟨r0, c0⟩, hrc0⟩ := Finset.nonempty_of_ne_empty hemp
      have hl0 : (r0, c0) ∉ filledDom P := fun hm ↦
        isCompatiblePartialArray_iff.mp hcomp r0 c0 (L r0 c0) (hagr (r0, c0) hm)
          (Finset.mem_filter.mp hrc0).2
      have hlock_sp := isLockedSparse_of_sub_filledDom hP_row hP_col hP_sym
        Finset.Subset.rfl hagr
      let badS0 (s : ZMod m × (Fin D → ZMod 2)) : Prop :=
        Sum.inl s ∈ ({L r0 c0} : Finset _) ∨ Sum.inl s ∈ A r0 c0 ∨
        (r0, L.ldiv r0 (Sum.inl s)) ∈ filledDom P ∨
        (L.rdiv (Sum.inl s) c0, c0) ∈ filledDom P
      have hbadS0_lt : (Finset.univ.filter badS0).card <
          Fintype.card (ZMod m × (Fin D → ZMod 2)) := by
        have s1 : (Finset.univ.filter
            (fun s : ZMod m × (Fin D → ZMod 2) ↦ Sum.inl s ∈ ({L r0 c0} : Finset _))).card ≤ 1 :=
          (card_filter_inj_mem_finset Sum.inl_injective _).trans (by simp)
        have s2 := (card_filter_inj_mem_finset Sum.inl_injective (A r0 c0)).trans (hA.1 r0 c0)
        have s3 := (card_filter_inj_pred
          ((L.ldiv_bijective r0).injective.comp Sum.inl_injective)
          (fun c ↦ (r0, c) ∈ filledDom P)).trans (hlock_sp.1 r0)
        have s4 := (card_filter_inj_pred
          ((L.rdiv_bijective c0).injective.comp Sum.inl_injective)
          (fun r ↦ (r, c0) ∈ filledDom P)).trans (hlock_sp.2.1 c0)
        have hall := card_filter_or_bound s1
          (card_filter_or_bound s2 (card_filter_or_bound s3 s4))
        have hlt := bad_count_lt_card_G ht_card hS_snd hslack
          (cT := 0) (cS := 0) (cB := 0) (cK := 3) (cC := 1)
          (by omega) (by omega) (by omega) (by omega)
        exact lt_of_le_of_lt
          (card_filter_mono hall (fun _ hg ↦ by dsimp only [badS0] at hg; exact hg)
            (le_of_eq (by ring))) hlt
      obtain ⟨s0, hs0⟩ := exists_not_bad_of_card_lt badS0 hbadS0_lt
      dsimp only [badS0] at hs0
      push Not at hs0
      obtain ⟨hs0_ne, hs0_av, hs0_c1, hs0_r1⟩ := hs0
      have hw_ne : L r0 c0 ≠ Sum.inl s0 := fun h ↦ hs0_ne (Finset.mem_singleton.mpr h.symm)
      obtain ⟨L', exclG', _, hpres, hviol_sub, hex_le, hlock_ex', hclean'⟩ :=
        apply_single_repair hB hD hodd hm_cases ht_card hφ₂ S_snd hS_snd L hA hlock_sp
          (by omega) hlock_ex hclean hslack hw_ne hs0_av hl0 hs0_r1 hs0_c1
      have hrem' : (violCells L' A).card ≤ rem := by
        have hle := Finset.card_le_card hviol_sub
        rw [Finset.card_erase_of_mem hrc0] at hle
        omega
      have hbud' : exclG'.card + rem * defectStepCellBound m ≤ B * B := by
        rw [Nat.succ_mul] at hbud; omega
      exact exists_avoidsArray_loop hB hD hodd hm_cases ht_card hφ₂ S_snd hS_snd
        hP_row hP_col hP_sym hA hcomp hslack rem L' exclG' hrem'
        (fun rc hrc ↦ hpres rc hrc ▸ hagr rc hrc)
        (fun rc hrc ↦ hlock_ex' rc (Finset.mem_insert_of_mem hrc)) hclean' hbud'

/-- **Prolonged Template Defect Elimination**: given a reference square
`L₀ : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)` agreeing with group addition outside
`S_snd`, a `k`-bounded partial Latin square `P`, and a compatible `k`-bounded forbidden array `A`
whose filled-cell count and initial template violation count fit within `B * B` step budgets, there
exists `L' : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)` extending `P` and avoiding `A`. -/
theorem exists_latinSquare_extending_avoiding_prolonged {m D t k B : ℕ} [NeZero m]
    (hB : 0 < B) (hD : 30 ≤ D) (hodd : Odd m)
    (hm_cases : m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021))
    (ht_card : 24 * t ≤ m * 2 ^ D)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    (L₀ : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    (hL₀_clean : ∀ r c : ZMod m × (Fin D → ZMod 2), c.2 - φ₂ r.2 ∉ S_snd →
      L₀ (Sum.inl r) (Sum.inl c) = Sum.inl (r + c))
    {P : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Option ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hP : IsPartialLatinSquare P)
    (hP_row : ∀ r, rowFilledCount P r ≤ k)
    (hP_col : ∀ c, colFilledCount P c ≤ k)
    (hP_sym : ∀ s, symFilledCount P s ≤ k)
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    (hcomp : IsCompatiblePartialArray P A)
    (hslack : 2000000 * (B + k + 80000) ≤ 2 ^ D)
    {N_P N_V : ℕ}
    (hNP : (Finset.univ.filter (fun rc : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ↦ (P rc.1 rc.2).isSome)).card ≤ N_P)
    (hNV : L₀.arrayViolationCount A ≤ N_V)
    (hbudget : (N_P + N_V) * defectStepCellBound m ≤ B * B) :
    ∃ L' : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t),
      PartialExtends P L' ∧ L'.AvoidsArray A := by
  classical
  have hB1 : N_P * defectStepCellBound m ≤ B * B :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right N_P N_V)).trans hbudget
  obtain ⟨L₁, exclG₁, hagr₁, hviol₁, hcap₁, hlex₁, hcl₁⟩ :=
    exists_partialExtends_loop hB hD hodd hm_cases ht_card hφ₂ S_snd hS_snd
      hP hP_row hP_col hP_sym hA hcomp hslack hB1 N_P L₀ ∅ ∅
      (by simpa [filledDom] using hNP)
      (Finset.empty_subset _)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      (fun r c _ hsnd ↦ hL₀_clean r c hsnd)
      (by simp)
  have hNV₁ : (violCells L₁ A).card ≤ N_V :=
    (Finset.card_le_card hviol₁).trans ((card_violCells_eq L₀ A).trans_le hNV)
  have hB2 : exclG₁.card + N_V * defectStepCellBound m ≤ B * B := by
    rw [Nat.add_mul] at hbudget; omega
  exact exists_avoidsArray_loop hB hD hodd hm_cases ht_card hφ₂ S_snd hS_snd
    hP_row hP_col hP_sym hA hcomp hslack N_V L₁ exclG₁ hNV₁ hagr₁ hlex₁ hcl₁ hB2

end DefectEliminationLoop

end LatinSquare
