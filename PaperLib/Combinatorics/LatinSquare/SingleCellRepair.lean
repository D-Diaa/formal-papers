/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatinSquare.ProtectedRowSwap

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Single-Cell Reassignment on Prolonged Abelian Templates

This module proves, under standard Lean axioms, the abstract single-cell reassignment gadget
(`PaperLib.LatinSquare.exists_fixCellTo_colSwaps`) on a prolonged abelian carrier `G ⊕ T`:

1. **Per-step swap and excluded-cell budgets (`PaperLib.LatinSquare.singleCellSwapBound`,
   `PaperLib.LatinSquare.singleCellCellBound`, `PaperLib.LatinSquare.defectStepSwapBound`,
   `PaperLib.LatinSquare.defectStepCellBound`)**: for any two-row router swap bound `R : ℕ`, each
   single-cell repair performs `10` local column swaps (`4`-cycles in `c₀` and `c₁` together with
   `3`-cycles in `c_w` and `c_v`) followed by `6` protected two-row exchanges, totaling at most
   `singleCellSwapBound R = 10 + 6 * R` column swaps and adding at most
   `singleCellCellBound R = 12 * R + 21` cells to the excluded set; instantiating `R` by
   `LatinSquare.routedTwoRowSwapBound m = 6 * m + 250` gives `defectStepSwapBound m = 36 * m + 1510`
   and `defectStepCellBound m = 72 * m + 3021` for every `m : ℕ`.
2. **Decoupled `10`-swap local frame and `6`-call row rebalancing
   (`PaperLib.LatinSquare.exists_fixCellTo_colSwaps`)**: given a finite abelian group `G`, a finite
   border type `T`, a `LatinSquare (G ⊕ T)`, a `k`-bounded forbidden array `A`, a `k`-locked-sparse
   set `locked`, a readiness predicate `Ready : G → G → Prop` on additive endpoints `(r, u - r)`
   failing on at most `E` elements per non-bad row or symbol outside `(badRows, badSyms)`, the
   sharp linear counting threshold
   `3 * Fintype.card T + 5 * E + 2 * badRows.card + 2 * badSyms.card + 8 * k + 29 < Fintype.card G`,
   and a protected two-row exchange router of swap bound `R`, any unlocked cell `(r₀, c₀)` with
   `L r₀ c₀ ≠ v₀` and unlocked divisions `(L.rdiv v₀ c₀, c₀)` and `(r₀, L.ldiv r₀ v₀)` can be
   reassigned to `v₀ ∉ A r₀ c₀` while avoiding `locked` and `A` and restoring every row multiset to
   `rowMultiset L r`.

## Main declarations

- `PaperLib.LatinSquare.singleCellSwapBound`, `PaperLib.LatinSquare.singleCellSwapBound_zero`,
  `PaperLib.LatinSquare.singleCellSwapBound_mono`, `PaperLib.LatinSquare.singleCellCellBound`,
  `PaperLib.LatinSquare.singleCellCellBound_eq`, `PaperLib.LatinSquare.singleCellCellBound_mono`,
  `PaperLib.LatinSquare.one_le_singleCellCellBound`,
  `PaperLib.LatinSquare.card_le_singleCellCellBound`: general router-parameterized swap and
  excluded-cell budgets.
- `PaperLib.LatinSquare.defectStepSwapBound`, `PaperLib.LatinSquare.defectStepSwapBound_zero`,
  `PaperLib.LatinSquare.defectStepSwapBound_eq`, `PaperLib.LatinSquare.defectStepCellBound`,
  `PaperLib.LatinSquare.defectStepCellBound_eq`: prolonged template swap and excluded-cell budgets
  (`36 * m + 1510` and `72 * m + 3021`) for arbitrary `m : ℕ`.
- `PaperLib.LatinSquare.exists_fixCellTo_colSwaps`: abstract single-cell `A`-avoiding value
  reassignment preserving all row multisets and all locked cells.
-/

open _root_.LatinSquare

namespace PaperLib.LatinSquare

universe u v

/-! ### Per-cell swap and excluded-cell budgets -/

section StepBudgets

/-- Column-swap budget `10 + 6 * R` (`10` local frame swaps plus `6` routed two-row exchanges of
bound `R`) for a single-cell reassignment step. -/
@[expose] public def singleCellSwapBound (R : ℕ) : ℕ :=
  10 + 6 * R

/-- Evaluation `PaperLib.LatinSquare.singleCellSwapBound 0 = 10`. -/
@[simp] public theorem singleCellSwapBound_zero : singleCellSwapBound 0 = 10 := by
  simp [singleCellSwapBound]

/-- Monotonicity of `PaperLib.LatinSquare.singleCellSwapBound`. -/
@[gcongr] public theorem singleCellSwapBound_mono {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    singleCellSwapBound R₁ ≤ singleCellSwapBound R₂ := by
  simp only [singleCellSwapBound]
  omega

/-- Excluded-cell growth budget `2 * singleCellSwapBound R + 1` (`12 * R + 21`) covering the cells
modified by one single-cell repair step (or locking `(r₀, c₀)` when no swap is needed). -/
@[expose] public def singleCellCellBound (R : ℕ) : ℕ :=
  2 * singleCellSwapBound R + 1

/-- Explicit formula `PaperLib.LatinSquare.singleCellCellBound R = 12 * R + 21`. -/
public theorem singleCellCellBound_eq (R : ℕ) : singleCellCellBound R = 12 * R + 21 := by
  rw [singleCellCellBound, singleCellSwapBound]
  ring

/-- Monotonicity of `PaperLib.LatinSquare.singleCellCellBound`. -/
@[gcongr] public theorem singleCellCellBound_mono {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    singleCellCellBound R₁ ≤ singleCellCellBound R₂ := by
  rw [singleCellCellBound_eq, singleCellCellBound_eq]
  omega

/-- Positivity `1 ≤ singleCellCellBound R`. -/
public theorem one_le_singleCellCellBound (R : ℕ) : 1 ≤ singleCellCellBound R := by
  rw [singleCellCellBound_eq]
  omega

/-- Cell-footprint bound from a swap-length bound `s ≤ singleCellSwapBound R`. -/
public theorem card_le_singleCellCellBound {R s : ℕ} (hs : s ≤ singleCellSwapBound R) :
    2 * s + 1 ≤ singleCellCellBound R := by
  rw [singleCellCellBound]
  omega

/-- Column-swap budget `36 * m + 1510` (`10` local frame swaps plus `6` routed two-row exchanges
of bound `routedTwoRowSwapBound m`) for a single-cell reassignment step, for all `m : ℕ`. -/
@[expose] public def defectStepSwapBound (m : ℕ) : ℕ :=
  singleCellSwapBound (routedTwoRowSwapBound m)

/-- Evaluation `PaperLib.LatinSquare.defectStepSwapBound 0 = 1510`. -/
@[simp] public theorem defectStepSwapBound_zero : defectStepSwapBound 0 = 1510 := by
  simp [defectStepSwapBound, singleCellSwapBound, routedTwoRowSwapBound_eq]

/-- Explicit formula `PaperLib.LatinSquare.defectStepSwapBound m = 36 * m + 1510` for all
`m : ℕ`. -/
public theorem defectStepSwapBound_eq (m : ℕ) : defectStepSwapBound m = 36 * m + 1510 := by
  rw [defectStepSwapBound, singleCellSwapBound, routedTwoRowSwapBound_eq]
  ring

/-- Upper bound `72 * m + 3021` on the number of new `G × G` cells added to `exclG` in one cell
repair step (including locking `(r₀, c₀)` when no swap is needed), for all `m : ℕ`. -/
@[expose] public def defectStepCellBound (m : ℕ) : ℕ :=
  singleCellCellBound (routedTwoRowSwapBound m)

/-- Explicit formula `PaperLib.LatinSquare.defectStepCellBound m = 72 * m + 3021` for all
`m : ℕ`. -/
public theorem defectStepCellBound_eq (m : ℕ) : defectStepCellBound m = 72 * m + 3021 := by
  rw [defectStepCellBound, singleCellCellBound_eq, routedTwoRowSwapBound_eq]
  ring

end StepBudgets

/-! ### Sequential parameter selection and single-cell reassignment -/

section SingleCellRepair

private def unSumG {G : Type u} [Zero G] {T : Type v} : G ⊕ T → G
  | Sum.inl x => x
  | Sum.inr _ => 0

private lemma sum_eq_inl_unSumG {G : Type u} [Zero G] {T : Type v} {z : G ⊕ T}
    (h : Sum.isRight z = false) : z = Sum.inl (unSumG z) := by
  rcases z with x | l
  · rfl
  · simp at h

private lemma card_filter_isRight_le {G : Type u} [Fintype G] {T : Type v} [Fintype T]
    {f : G → G ⊕ T} (hf : Function.Injective f) :
    (Finset.univ.filter (fun g : G ↦ Sum.isRight (f g) = true)).card ≤ Fintype.card T := by
  classical
  have hsub : (Finset.univ.filter (fun g : G ↦ Sum.isRight (f g) = true)).image f ⊆
      Finset.univ.image (Sum.inr : T → G ⊕ T) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩
    rcases hfg : f g with x | l
    · have := (Finset.mem_filter.mp hg).2; simp [hfg] at this
    · exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
  calc (Finset.univ.filter (fun g : G ↦ Sum.isRight (f g) = true)).card
      = ((Finset.univ.filter (fun g : G ↦ Sum.isRight (f g) = true)).image f).card :=
        (Finset.card_image_of_injective _ hf).symm
    _ ≤ (Finset.univ.image (Sum.inr : T → G ⊕ T)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset T).card := Finset.card_image_le
    _ = Fintype.card T := Finset.card_univ

private lemma card_filter_unSumG_pred_le {G : Type u} [Fintype G] [Zero G]
    {T : Type v} {K : ℕ} {f : G → G ⊕ T} (hf : Function.Injective f)
    (P : G → Prop) [DecidablePred P] (hP : (Finset.univ.filter P).card ≤ K) :
    (Finset.univ.filter (fun g : G ↦ Sum.isRight (f g) = false ∧ P (unSumG (f g)))).card ≤ K := by
  classical
  let S : Finset (G ⊕ T) := (Finset.univ.filter P).image Sum.inl
  have hsub : Finset.univ.filter (fun g : G ↦ Sum.isRight (f g) = false ∧ P (unSumG (f g))) ⊆
      Finset.univ.filter (fun g : G ↦ f g ∈ S) := fun g hg ↦ by
    rcases (Finset.mem_filter.mp hg).2 with ⟨hr, hp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, Finset.mem_image.mpr ⟨unSumG (f g), ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · exact (sum_eq_inl_unSumG hr).symm
  have hinj : (Finset.univ.filter (fun g : G ↦ f g ∈ S)).card ≤ S.card :=
    Finset.card_le_card_of_injOn f (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ hf h)
  exact (Finset.card_le_card hsub).trans (hinj.trans (Finset.card_image_le.trans hP))

private lemma card_filter_inj_mem_finset {α : Type u} {β : Type v} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S : Finset β) :
    (Finset.univ.filter (fun a : α ↦ f a ∈ S)).card ≤ S.card :=
  Finset.card_le_card_of_injOn f (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ hf h)

private lemma card_filter_inj_pred {α : Type u} {β : Type v} [Fintype α] [Fintype β]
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

private lemma bad_count_lt_card_G {t E B_r B_s k cardG cT cE cBr cBs cK cC : ℕ}
    (hcard : 3 * t + 5 * E + 2 * B_r + 2 * B_s + 8 * k + 29 < cardG)
    (hcT : cT ≤ 3) (hcE : cE ≤ 5) (hcBr : cBr ≤ 2) (hcBs : cBs ≤ 2)
    (hcK : cK ≤ 8) (hcC : cC ≤ 29) :
    cT * t + cE * E + cBr * B_r + cBs * B_s + cK * k + cC < cardG := by
  have h1 : cT * t ≤ 3 * t := Nat.mul_le_mul_right t hcT
  have h2 : cE * E ≤ 5 * E := Nat.mul_le_mul_right E hcE
  have h3 : cBr * B_r ≤ 2 * B_r := Nat.mul_le_mul_right B_r hcBr
  have h4 : cBs * B_s ≤ 2 * B_s := Nat.mul_le_mul_right B_s hcBs
  have h5 : cK * k ≤ 8 * k := Nat.mul_le_mul_right k hcK
  omega

private lemma exists_not_bad_of_card_lt {α : Type u} [Fintype α]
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

private lemma exists_step12_params {G : Type u} {T : Type v}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]
    {E k : ℕ}
    (L : LatinSquare (G ⊕ T))
    {A : (G ⊕ T) → (G ⊕ T) → Finset (G ⊕ T)}
    (hA : IsBoundedForbiddenArray k A)
    {locked : Finset ((G ⊕ T) × (G ⊕ T))}
    (hlock : IsLockedSparse k L locked)
    {badRows badSyms : Finset G} (Ready : G → G → Prop)
    (hReady_sym : ∀ u, u ∉ badSyms → ∀ [DecidablePred (fun r ↦ ¬ Ready r u)],
      (Finset.univ.filter (fun r ↦ ¬ Ready r u)).card ≤ E)
    (hcard : 3 * Fintype.card T + 5 * E + 2 * badRows.card + 2 * badSyms.card + 8 * k + 29 <
      Fintype.card G)
    (r0 c0 v0 w0 r1 c1 : G ⊕ T) :
    ∃ (g2 g8 g3 g4 u_a u_b u_c u_e : G)
      (c_w c_v : G ⊕ T),
      L (Sum.inl g2) c0 = Sum.inl u_a ∧
      c_w = L.ldiv (Sum.inl g2) w0 ∧
      L r0 c_w = Sum.inl u_c ∧
      L.rdiv (Sum.inl u_c) c1 = Sum.inl g3 ∧
      L (Sum.inl g8) c0 = Sum.inl u_b ∧
      c_v = L.ldiv r1 (Sum.inl u_b) ∧
      L.rdiv v0 c_v = Sum.inl g4 ∧
      L (Sum.inl g4) c1 = Sum.inl u_e ∧
      Sum.inl g2 ∉ ({r0, r1} : Finset (G ⊕ T)) ∧ c_w ≠ c1 ∧
      Sum.inl g8 ∉ ({r0, r1, Sum.inl g2, Sum.inl g3} : Finset (G ⊕ T)) ∧
      c_v ∉ ({c0, c1, c_w} : Finset (G ⊕ T)) ∧
      Sum.inl g4 ∉ ({r0, r1, Sum.inl g2, Sum.inl g3} : Finset (G ⊕ T)) ∧
      g2 ∉ badRows ∧ g3 ∉ badRows ∧ g8 ∉ badRows ∧ g4 ∉ badRows ∧
      u_a ∉ badSyms ∧ u_c ∉ badSyms ∧ u_b ∉ badSyms ∧ u_e ∉ badSyms ∧
      (Sum.inl g2, c0) ∉ locked ∧ (r0, c_w) ∉ locked ∧ (Sum.inl g2, c_w) ∉ locked ∧
      (Sum.inl g3, c1) ∉ locked ∧ (Sum.inl g8, c0) ∉ locked ∧ (Sum.inl g4, c1) ∉ locked ∧
      (r1, c_v) ∉ locked ∧ (Sum.inl g4, c_v) ∉ locked ∧
      w0 ∉ A (Sum.inl g2) c0 ∧ w0 ∉ A r0 c_w ∧ Sum.inl u_c ∉ A r0 c1 ∧
      Sum.inl u_b ∉ A r1 c0 ∧ Sum.inl u_a ∉ A (Sum.inl g8) c0 ∧
      v0 ∉ A (Sum.inl g4) c1 ∧ v0 ∉ A r1 c_v ∧
      Ready g8 u_a ∧ Sum.inl (u_a - g8) ∉ ({c0, c1, c_w} : Finset (G ⊕ T)) := by
  classical
  let Q := G ⊕ T
  -- Step 1: pick `g2 : G`
  let f_ua (g : G) : Q := L (Sum.inl g) c0
  let f_cw (g : G) : Q := L.ldiv (Sum.inl g) w0
  let f_uc (g : G) : Q := L r0 (f_cw g)
  let f_r3 (g : G) : Q := L.rdiv (f_uc g) c1
  have hf_ua : Function.Injective f_ua := (L.col_injective c0).comp Sum.inl_injective
  have hf_cw : Function.Injective f_cw := fun g₁ g₂ h ↦ by
    have h1 : L (Sum.inl g₁) (f_cw g₁) = w0 := L.apply_ldiv _ w0
    have h2 : L (Sum.inl g₂) (f_cw g₁) = w0 := h ▸ L.apply_ldiv _ w0
    exact Sum.inl.inj (L.col_injective _ (h1.trans h2.symm))
  have hf_uc : Function.Injective f_uc := (L.row_injective r0).comp hf_cw
  have hf_r3 : Function.Injective f_r3 := (L.rdiv_bijective c1).injective.comp hf_uc
  let bad2 (g : G) : Prop :=
    Sum.isRight (f_ua g) = true ∨ Sum.isRight (f_uc g) = true ∨ Sum.isRight (f_r3 g) = true ∨
    Sum.inl g ∈ ({r0, r1} : Finset Q) ∨ f_cw g ∈ ({c1} : Finset Q) ∨
    g ∈ badRows ∨ (Sum.isRight (f_r3 g) = false ∧ unSumG (f_r3 g) ∈ badRows) ∨
    (Sum.isRight (f_ua g) = false ∧ unSumG (f_ua g) ∈ badSyms) ∨
    (Sum.isRight (f_uc g) = false ∧ unSumG (f_uc g) ∈ badSyms) ∨
    (Sum.inl g, c0) ∈ locked ∨ (r0, f_cw g) ∈ locked ∨
    ((Sum.inl g, f_cw g) ∈ locked ∧ L (Sum.inl g) (f_cw g) = w0) ∨
    (f_r3 g, c1) ∈ locked ∨
    w0 ∈ A (Sum.inl g) c0 ∨ w0 ∈ A r0 (f_cw g) ∨ f_uc g ∈ A r0 c1
  have hbad2_lt : (Finset.univ.filter bad2).card < Fintype.card G := by
    have t1 := card_filter_isRight_le hf_ua
    have t2 := card_filter_isRight_le hf_uc
    have t3 := card_filter_isRight_le hf_r3
    have d1 : (Finset.univ.filter (fun g : G ↦ Sum.inl g ∈ ({r0, r1} : Finset Q))).card ≤ 2 :=
      (card_filter_inj_mem_finset Sum.inl_injective _).trans
        ((Finset.card_insert_le _ _).trans (by simp))
    have d2 : (Finset.univ.filter (fun g : G ↦ f_cw g ∈ ({c1} : Finset Q))).card ≤ 1 :=
      (card_filter_inj_mem_finset hf_cw _).trans (by simp)
    have b1 : (Finset.univ.filter (fun g : G ↦ g ∈ badRows)).card ≤ badRows.card :=
      card_filter_inj_mem_finset Function.injective_id badRows
    have b2 := card_filter_unSumG_pred_le hf_r3 (fun x ↦ x ∈ badRows)
      (card_filter_inj_mem_finset Function.injective_id badRows)
    have b3 := card_filter_unSumG_pred_le hf_ua (fun x ↦ x ∈ badSyms)
      (card_filter_inj_mem_finset Function.injective_id badSyms)
    have b4 := card_filter_unSumG_pred_le hf_uc (fun x ↦ x ∈ badSyms)
      (card_filter_inj_mem_finset Function.injective_id badSyms)
    have l1 := (card_filter_inj_pred (f := (Sum.inl : G → Q))
      Sum.inl_injective (fun r : Q ↦ (r, c0) ∈ locked)).trans (hlock.2.1 c0)
    have l2 := (card_filter_inj_pred hf_cw (fun c ↦ (r0, c) ∈ locked)).trans (hlock.1 r0)
    have l3 := (card_filter_inj_pred (f := fun g : G ↦ (Sum.inl g, f_cw g))
      (fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).1)
      (fun rc : Q × Q ↦ rc ∈ locked ∧ L rc.1 rc.2 = w0)).trans (hlock.2.2 w0)
    have l4 := (card_filter_inj_pred hf_r3 (fun r ↦ (r, c1) ∈ locked)).trans (hlock.2.1 c1)
    have a1 := (card_filter_inj_pred Sum.inl_injective (fun r ↦ w0 ∈ A r c0)).trans
      (hA.2.2 c0 w0)
    have a2 := (card_filter_inj_pred hf_cw (fun c ↦ w0 ∈ A r0 c)).trans (hA.2.1 r0 w0)
    have a3 := (card_filter_inj_mem_finset hf_uc (A r0 c1)).trans (hA.1 r0 c1)
    have hall := card_filter_or_bound t1 (card_filter_or_bound t2 (card_filter_or_bound t3
      (card_filter_or_bound d1 (card_filter_or_bound d2 (card_filter_or_bound b1
      (card_filter_or_bound b2 (card_filter_or_bound b3 (card_filter_or_bound b4
      (card_filter_or_bound l1 (card_filter_or_bound l2 (card_filter_or_bound l3
      (card_filter_or_bound l4 (card_filter_or_bound a1
      (card_filter_or_bound a2 a3))))))))))))))
    have hlt := bad_count_lt_card_G hcard (cT := 3) (cE := 0) (cBr := 2) (cBs := 2)
      (cK := 7) (cC := 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact lt_of_le_of_lt
      (card_filter_mono hall (fun _ hg ↦ by dsimp only [bad2] at hg; exact hg) (le_of_eq (by ring)))
      hlt
  obtain ⟨g2, hg2⟩ := exists_not_bad_of_card_lt bad2 hbad2_lt
  dsimp only [bad2] at hg2
  push Not at hg2
  obtain ⟨hua_r, huc_r, hr3_r, hg2_ne, hcw_ne1, hg2_br, hr3_br, hua_bs, huc_bs,
    hl_g2c0, hl_r0cw, hl_g2cw_eq, hl_r3c1, ha_w2, ha_w0, ha_uc⟩ := hg2
  let u_a := unSumG (f_ua g2)
  let c_w := f_cw g2
  let u_c := unSumG (f_uc g2)
  let g3 := unSumG (f_r3 g2)
  have hua_eq : L (Sum.inl g2) c0 = Sum.inl u_a :=
    sum_eq_inl_unSumG (Bool.eq_false_iff.mpr hua_r)
  have huc_eq : L r0 c_w = Sum.inl u_c :=
    sum_eq_inl_unSumG (Bool.eq_false_iff.mpr huc_r)
  have hfr3_eq : f_r3 g2 = Sum.inl g3 :=
    sum_eq_inl_unSumG (Bool.eq_false_iff.mpr hr3_r)
  have hr3_eq : L.rdiv (Sum.inl u_c) c1 = Sum.inl g3 := by
    rw [← huc_eq]
    exact hfr3_eq
  have hg3_br : g3 ∉ badRows := hr3_br (Bool.eq_false_iff.mpr hr3_r)
  have hua_good : u_a ∉ badSyms := hua_bs (Bool.eq_false_iff.mpr hua_r)
  have huc_good : u_c ∉ badSyms := huc_bs (Bool.eq_false_iff.mpr huc_r)
  have hl_g2cw : (Sum.inl g2, c_w) ∉ locked := fun hm ↦
    hl_g2cw_eq hm (L.apply_ldiv (Sum.inl g2) w0)
  -- Step 2: pick `g8 : G`
  let f_ub (g : G) : Q := L (Sum.inl g) c0
  let f_cv (g : G) : Q := L.ldiv r1 (f_ub g)
  let f_r4 (g : G) : Q := L.rdiv v0 (f_cv g)
  let f_ue (g : G) : Q := L (f_r4 g) c1
  have hf_ub : Function.Injective f_ub := (L.col_injective c0).comp Sum.inl_injective
  have hf_cv : Function.Injective f_cv := (L.ldiv_bijective r1).injective.comp hf_ub
  have hf_r4 : Function.Injective f_r4 := fun g₁ g₂ h ↦ by
    have h1 : L (f_r4 g₁) (f_cv g₁) = v0 := L.apply_rdiv v0 _
    have h2 : L (f_r4 g₁) (f_cv g₂) = v0 := h ▸ L.apply_rdiv v0 _
    exact hf_cv (L.row_injective _ (h1.trans h2.symm))
  have hf_ue : Function.Injective f_ue := (L.col_injective c1).comp hf_r4
  let forbR8 : Finset Q := {r0, r1, Sum.inl g2, Sum.inl g3}
  let forbCv : Finset Q := {c0, c1, c_w}
  let bad8 (g : G) : Prop :=
    Sum.isRight (f_ub g) = true ∨ Sum.isRight (f_r4 g) = true ∨ Sum.isRight (f_ue g) = true ∨
    Sum.inl g ∈ forbR8 ∨ f_cv g ∈ forbCv ∨ f_r4 g ∈ forbR8 ∨
    g ∈ badRows ∨ (Sum.isRight (f_r4 g) = false ∧ unSumG (f_r4 g) ∈ badRows) ∨
    (Sum.isRight (f_ub g) = false ∧ unSumG (f_ub g) ∈ badSyms) ∨
    (Sum.isRight (f_ue g) = false ∧ unSumG (f_ue g) ∈ badSyms) ∨
    (Sum.inl g, c0) ∈ locked ∨ (f_r4 g, c1) ∈ locked ∨ (r1, f_cv g) ∈ locked ∨
    ((f_r4 g, f_cv g) ∈ locked ∧ L (f_r4 g) (f_cv g) = v0) ∨
    f_ub g ∈ A r1 c0 ∨ Sum.inl u_a ∈ A (Sum.inl g) c0 ∨
    v0 ∈ A (f_r4 g) c1 ∨ v0 ∈ A r1 (f_cv g) ∨
    ¬ Ready g u_a ∨ Sum.inl (u_a - g) ∈ forbCv
  have hbad8_lt : (Finset.univ.filter bad8).card < Fintype.card G := by
    have hforbR8 : forbR8.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
        ((Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans (by simp)))
    have hforbCv : forbCv.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans (by simp))
    have t1 := card_filter_isRight_le hf_ub
    have t2 := card_filter_isRight_le hf_r4
    have t3 := card_filter_isRight_le hf_ue
    have d1 := (card_filter_inj_mem_finset Sum.inl_injective forbR8).trans hforbR8
    have d2 := (card_filter_inj_mem_finset hf_cv forbCv).trans hforbCv
    have d3 := (card_filter_inj_mem_finset hf_r4 forbR8).trans hforbR8
    have b1 := card_filter_inj_mem_finset Function.injective_id badRows
    have b2 := card_filter_unSumG_pred_le hf_r4 (fun x ↦ x ∈ badRows)
      (card_filter_inj_mem_finset Function.injective_id badRows)
    have b3 := card_filter_unSumG_pred_le hf_ub (fun x ↦ x ∈ badSyms)
      (card_filter_inj_mem_finset Function.injective_id badSyms)
    have b4 := card_filter_unSumG_pred_le hf_ue (fun x ↦ x ∈ badSyms)
      (card_filter_inj_mem_finset Function.injective_id badSyms)
    have l1 := (card_filter_inj_pred (f := (Sum.inl : G → Q))
      Sum.inl_injective (fun r : Q ↦ (r, c0) ∈ locked)).trans (hlock.2.1 c0)
    have l2 := (card_filter_inj_pred hf_r4 (fun r ↦ (r, c1) ∈ locked)).trans (hlock.2.1 c1)
    have l3 := (card_filter_inj_pred hf_cv (fun c ↦ (r1, c) ∈ locked)).trans (hlock.1 r1)
    have l4 := (card_filter_inj_pred (f := fun g : G ↦ (f_r4 g, f_cv g))
      (fun _ _ h ↦ hf_r4 (Prod.mk.inj h).1)
      (fun rc : Q × Q ↦ rc ∈ locked ∧ L rc.1 rc.2 = v0)).trans (hlock.2.2 v0)
    have a1 := (card_filter_inj_mem_finset hf_ub (A r1 c0)).trans (hA.1 r1 c0)
    have a2 := (card_filter_inj_pred Sum.inl_injective (fun r ↦ Sum.inl u_a ∈ A r c0)).trans
      (hA.2.2 c0 (Sum.inl u_a))
    have a3 := (card_filter_inj_pred hf_r4 (fun r ↦ v0 ∈ A r c1)).trans (hA.2.2 c1 v0)
    have a4 := (card_filter_inj_pred hf_cv (fun c ↦ v0 ∈ A r1 c)).trans (hA.2.1 r1 v0)
    have e5_r := hReady_sym u_a hua_good
    have e5_c := (card_filter_inj_mem_finset (f := fun g : G ↦ Sum.inl (u_a - g))
      (fun _ _ h ↦ sub_right_injective (Sum.inl.inj h)) forbCv).trans hforbCv
    have hall := card_filter_or_bound t1 (card_filter_or_bound t2 (card_filter_or_bound t3
      (card_filter_or_bound d1 (card_filter_or_bound d2 (card_filter_or_bound d3
      (card_filter_or_bound b1 (card_filter_or_bound b2 (card_filter_or_bound b3
      (card_filter_or_bound b4 (card_filter_or_bound l1 (card_filter_or_bound l2
      (card_filter_or_bound l3 (card_filter_or_bound l4 (card_filter_or_bound a1
      (card_filter_or_bound a2 (card_filter_or_bound a3
      (card_filter_or_bound a4 (card_filter_or_bound e5_r e5_c))))))))))))))))))
    have hlt := bad_count_lt_card_G hcard (cT := 3) (cE := 1) (cBr := 2) (cBs := 2)
      (cK := 8) (cC := 14) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact lt_of_le_of_lt
      (card_filter_mono hall (fun _ hg ↦ by dsimp only [bad8] at hg; exact hg) (le_of_eq (by ring)))
      hlt
  obtain ⟨g8, hg8⟩ := exists_not_bad_of_card_lt bad8 hbad8_lt
  dsimp only [bad8] at hg8
  push Not at hg8
  obtain ⟨hub_r, hr4_r, hue_r, hg8_ne, hcv_ne, hr4_ne, hg8_br, hr4_br, hub_bs, hue_bs,
    hl_g8c0, hl_r4c1, hl_r1cv, hl_r4cv_eq, ha_ub, ha_ua, ha_v4, ha_v1, he5_r, he5_c⟩ := hg8
  let u_b := unSumG (f_ub g8)
  let c_v := f_cv g8
  let g4 := unSumG (f_r4 g8)
  let u_e := unSumG (f_ue g8)
  have hub_eq : L (Sum.inl g8) c0 = Sum.inl u_b :=
    sum_eq_inl_unSumG (Bool.eq_false_iff.mpr hub_r)
  have hr4_eq : f_r4 g8 = Sum.inl g4 :=
    sum_eq_inl_unSumG (Bool.eq_false_iff.mpr hr4_r)
  have hue_eq : L (Sum.inl g4) c1 = Sum.inl u_e := by
    rw [← hr4_eq]
    exact sum_eq_inl_unSumG (Bool.eq_false_iff.mpr hue_r)
  have hl_r4cv : (Sum.inl g4, c_v) ∉ locked := fun hm ↦ by
    rw [← hr4_eq] at hm
    exact hl_r4cv_eq hm (L.apply_rdiv v0 c_v)
  refine ⟨g2, g8, g3, g4, u_a, u_b, u_c, u_e, c_w, c_v,
    hua_eq, rfl, huc_eq, hr3_eq, hub_eq,
    by change c_v = L.ldiv r1 (Sum.inl u_b); rw [← hub_eq],
    hr4_eq, hue_eq, hg2_ne, fun h ↦ hcw_ne1 (Finset.mem_singleton.mpr h),
    hg8_ne, hcv_ne, by rwa [← hr4_eq],
    hg2_br, hg3_br, hg8_br, hr4_br (Bool.eq_false_iff.mpr hr4_r),
    hua_good, huc_good, hub_bs (Bool.eq_false_iff.mpr hub_r),
    hue_bs (Bool.eq_false_iff.mpr hue_r),
    hl_g2c0, hl_r0cw, hl_g2cw, by rwa [← hfr3_eq],
    hl_g8c0, by rwa [← hr4_eq], hl_r1cv, hl_r4cv,
    ha_w2, ha_w0, by rwa [← huc_eq], by rwa [← hub_eq], ha_ua,
    by rwa [← hr4_eq], ha_v1, he5_r, he5_c⟩

private lemma exists_step345_params {G : Type u} {T : Type v}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]
    {E k : ℕ}
    (L : LatinSquare (G ⊕ T))
    {A : (G ⊕ T) → (G ⊕ T) → Finset (G ⊕ T)}
    (hA : IsBoundedForbiddenArray k A)
    {locked : Finset ((G ⊕ T) × (G ⊕ T))}
    (hlock : IsLockedSparse k L locked)
    {badRows badSyms : Finset G} (Ready : G → G → Prop)
    (hReady_row : ∀ r, r ∉ badRows → ∀ [DecidablePred (fun u ↦ ¬ Ready r u)],
      (Finset.univ.filter (fun u ↦ ¬ Ready r u)).card ≤ E)
    (hReady_sym : ∀ u, u ∉ badSyms → ∀ [DecidablePred (fun r ↦ ¬ Ready r u)],
      (Finset.univ.filter (fun r ↦ ¬ Ready r u)).card ≤ E)
    (hcard : 3 * Fintype.card T + 5 * E + 2 * badRows.card + 2 * badSyms.card + 8 * k + 29 <
      Fintype.card G)
    (r0 r1 c0 c1 c_w c_v : G ⊕ T)
    (u_a : G)
    {g2 g8 g3 g4 u_b u_c u_e : G}
    (hg2_br : g2 ∉ badRows) (hg3_br : g3 ∉ badRows)
    (hg8_br : g8 ∉ badRows) (hg4_br : g4 ∉ badRows)
    (hub_bs : u_b ∉ badSyms) (huc_bs : u_c ∉ badSyms) (hue_bs : u_e ∉ badSyms) :
    let forb4 : Finset (G ⊕ T) := {c0, c_w, c1, c_v}
    ∃ g5 g6 g7 u_f u_g u_h : G,
      L (Sum.inl g5) c_w = Sum.inl u_f ∧
      L (Sum.inl g6) c_v = Sum.inl u_g ∧
      L (Sum.inl g7) c1 = Sum.inl u_h ∧
      Sum.inl g5 ∉ ({r0, Sum.inl g2, Sum.inl g3, Sum.inl g8, Sum.inl g4} : Finset (G ⊕ T)) ∧
      Sum.inl g6 ∉
        ({r1, Sum.inl g2, Sum.inl g3, Sum.inl g8, Sum.inl g4, Sum.inl g5} : Finset (G ⊕ T)) ∧
      Sum.inl g7 ∉ ({r0, Sum.inl g2, Sum.inl g3, Sum.inl g8, Sum.inl g4,
        Sum.inl g5, Sum.inl g6} : Finset (G ⊕ T)) ∧
      u_f ∉ ({u_a, u_b, u_e} : Finset G) ∧
      u_g ∉ ({u_a, u_b, u_e, u_f} : Finset G) ∧
      u_h ∉ ({u_c, u_f} : Finset G) ∧
      g5 ∉ badRows ∧ g6 ∉ badRows ∧ g7 ∉ badRows ∧
      u_f ∉ badSyms ∧ u_g ∉ badSyms ∧ u_h ∉ badSyms ∧
      (Sum.inl g5, c_w) ∉ locked ∧ (Sum.inl g6, c_v) ∉ locked ∧ (Sum.inl g7, c1) ∉ locked ∧
      Sum.inl u_f ∉ A (Sum.inl g2) c_w ∧ Sum.inl u_c ∉ A (Sum.inl g5) c_w ∧
      Sum.inl u_g ∉ A (Sum.inl g4) c_v ∧ Sum.inl u_b ∉ A (Sum.inl g6) c_v ∧
      Sum.inl u_h ∉ A (Sum.inl g3) c1 ∧ Sum.inl u_e ∉ A (Sum.inl g7) c1 ∧
      Ready g5 u_c ∧ Sum.inl (u_c - g5) ∉ forb4 ∧
      Ready g2 u_f ∧ Sum.inl (u_f - g2) ∉ forb4 ∧
      Ready g8 u_f ∧ Sum.inl (u_f - g8) ∉ forb4 ∧
      Ready g6 u_b ∧ Sum.inl (u_b - g6) ∉ forb4 ∧
      Ready g6 u_f ∧ Sum.inl (u_f - g6) ∉ forb4 ∧
      Ready g4 u_g ∧ Sum.inl (u_g - g4) ∉ forb4 ∧
      Ready g7 u_e ∧ Sum.inl (u_e - g7) ∉ forb4 ∧
      Ready g7 u_g ∧ Sum.inl (u_g - g7) ∉ forb4 ∧
      Ready g7 u_f ∧ Sum.inl (u_f - g7) ∉ forb4 ∧
      Ready g3 u_h ∧ Sum.inl (u_h - g3) ∉ forb4 ∧
      Ready g5 u_h ∧ Sum.inl (u_h - g5) ∉ forb4 := by
  classical
  intro forb4
  let Q := G ⊕ T
  have hforb4 : forb4.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
      ((Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans (by simp)))
  -- Step 3: pick `g5 : G`
  let f_uf (g : G) : Q := L (Sum.inl g) c_w
  have hf_uf : Function.Injective f_uf := (L.col_injective c_w).comp Sum.inl_injective
  let forbR5 : Finset Q := {r0, Sum.inl g2, Sum.inl g3, Sum.inl g8, Sum.inl g4}
  let forbUf : Finset G := {u_a, u_b, u_e}
  let bad5 (g : G) : Prop :=
    Sum.isRight (f_uf g) = true ∨ Sum.inl g ∈ forbR5 ∨
    (Sum.isRight (f_uf g) = false ∧ unSumG (f_uf g) ∈ forbUf) ∨
    g ∈ badRows ∨ (Sum.isRight (f_uf g) = false ∧ unSumG (f_uf g) ∈ badSyms) ∨
    (Sum.inl g, c_w) ∈ locked ∨
    f_uf g ∈ A (Sum.inl g2) c_w ∨ Sum.inl u_c ∈ A (Sum.inl g) c_w ∨
    ¬ Ready g u_c ∨ Sum.inl (u_c - g) ∈ forb4 ∨
    (Sum.isRight (f_uf g) = false ∧ ¬ Ready g2 (unSumG (f_uf g))) ∨
    (Sum.isRight (f_uf g) = false ∧ Sum.inl (unSumG (f_uf g) - g2) ∈ forb4) ∨
    (Sum.isRight (f_uf g) = false ∧ ¬ Ready g8 (unSumG (f_uf g))) ∨
    (Sum.isRight (f_uf g) = false ∧ Sum.inl (unSumG (f_uf g) - g8) ∈ forb4)
  have hbad5_lt : (Finset.univ.filter bad5).card < Fintype.card G := by
    have hR5 : forbR5.card ≤ 5 :=
      (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
        ((Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans
          ((Nat.add_le_add_right (Finset.card_insert_le _ _) 3).trans (by simp))))
    have hUf : forbUf.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans (by simp))
    have t1 := card_filter_isRight_le hf_uf
    have d1 := (card_filter_inj_mem_finset Sum.inl_injective forbR5).trans hR5
    have d2 := card_filter_unSumG_pred_le hf_uf (fun x ↦ x ∈ forbUf)
      ((card_filter_inj_mem_finset Function.injective_id forbUf).trans hUf)
    have b1 := card_filter_inj_mem_finset Function.injective_id badRows
    have b2 := card_filter_unSumG_pred_le hf_uf (fun x ↦ x ∈ badSyms)
      (card_filter_inj_mem_finset Function.injective_id badSyms)
    have l1 := (card_filter_inj_pred (f := (Sum.inl : G → Q))
      Sum.inl_injective (fun r : Q ↦ (r, c_w) ∈ locked)).trans (hlock.2.1 c_w)
    have a1 := (card_filter_inj_mem_finset hf_uf (A (Sum.inl g2) c_w)).trans (hA.1 _ _)
    have a2 := (card_filter_inj_pred Sum.inl_injective (fun r ↦ Sum.inl u_c ∈ A r c_w)).trans
      (hA.2.2 c_w (Sum.inl u_c))
    have ep1_r := hReady_sym u_c huc_bs
    have ep1_c := (card_filter_inj_mem_finset (f := fun g : G ↦ Sum.inl (u_c - g))
      (fun _ _ h ↦ sub_right_injective (Sum.inl.inj h)) forb4).trans hforb4
    have ep2_r := card_filter_unSumG_pred_le hf_uf _ (hReady_row g2 hg2_br)
    have ep2_c := card_filter_unSumG_pred_le hf_uf _
      ((card_filter_inj_mem_finset (f := fun x : G ↦ Sum.inl (x - g2))
        (fun _ _ h ↦ sub_left_injective (Sum.inl.inj h)) forb4).trans hforb4)
    have ep3_r := card_filter_unSumG_pred_le hf_uf _ (hReady_row g8 hg8_br)
    have ep3_c := card_filter_unSumG_pred_le hf_uf _
      ((card_filter_inj_mem_finset (f := fun x : G ↦ Sum.inl (x - g8))
        (fun _ _ h ↦ sub_left_injective (Sum.inl.inj h)) forb4).trans hforb4)
    have hall := card_filter_or_bound t1 (card_filter_or_bound d1 (card_filter_or_bound d2
      (card_filter_or_bound b1 (card_filter_or_bound b2 (card_filter_or_bound l1
      (card_filter_or_bound a1 (card_filter_or_bound a2 (card_filter_or_bound ep1_r
      (card_filter_or_bound ep1_c (card_filter_or_bound ep2_r
      (card_filter_or_bound ep2_c (card_filter_or_bound ep3_r ep3_c))))))))))))
    have hlt := bad_count_lt_card_G hcard (cT := 1) (cE := 3) (cBr := 1) (cBs := 1)
      (cK := 3) (cC := 20) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact lt_of_le_of_lt
      (card_filter_mono hall (fun _ hg ↦ by dsimp only [bad5] at hg; exact hg) (le_of_eq (by ring)))
      hlt
  obtain ⟨g5, hg5⟩ := exists_not_bad_of_card_lt bad5 hbad5_lt
  dsimp only [bad5] at hg5
  push Not at hg5
  obtain ⟨huf_r, hg5_ne, huf_ne, hg5_br, huf_bs, hl_g5, ha_uf, ha_uc5,
    he2_r, he2_c, he6_r, he6_c, he8_r, he8_c⟩ := hg5
  let u_f := unSumG (f_uf g5)
  have huf_f : Sum.isRight (f_uf g5) = false := Bool.eq_false_iff.mpr huf_r
  have huf_eq : L (Sum.inl g5) c_w = Sum.inl u_f := sum_eq_inl_unSumG huf_f
  have huf_good : u_f ∉ badSyms := huf_bs huf_f
  -- Step 4: pick `g6 : G`
  let f_ug (g : G) : Q := L (Sum.inl g) c_v
  have hf_ug : Function.Injective f_ug := (L.col_injective c_v).comp Sum.inl_injective
  let forbR6 : Finset Q := {r1, Sum.inl g2, Sum.inl g3, Sum.inl g8, Sum.inl g4, Sum.inl g5}
  let forbUg : Finset G := {u_a, u_b, u_e, u_f}
  let bad6 (g : G) : Prop :=
    Sum.isRight (f_ug g) = true ∨ Sum.inl g ∈ forbR6 ∨
    (Sum.isRight (f_ug g) = false ∧ unSumG (f_ug g) ∈ forbUg) ∨
    g ∈ badRows ∨ (Sum.isRight (f_ug g) = false ∧ unSumG (f_ug g) ∈ badSyms) ∨
    (Sum.inl g, c_v) ∈ locked ∨
    f_ug g ∈ A (Sum.inl g4) c_v ∨ Sum.inl u_b ∈ A (Sum.inl g) c_v ∨
    ¬ Ready g u_b ∨ Sum.inl (u_b - g) ∈ forb4 ∨
    ¬ Ready g u_f ∨ Sum.inl (u_f - g) ∈ forb4 ∨
    (Sum.isRight (f_ug g) = false ∧ ¬ Ready g4 (unSumG (f_ug g))) ∨
    (Sum.isRight (f_ug g) = false ∧ Sum.inl (unSumG (f_ug g) - g4) ∈ forb4)
  have hbad6_lt : (Finset.univ.filter bad6).card < Fintype.card G := by
    have hR6 : forbR6.card ≤ 6 :=
      (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
        ((Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans
          ((Nat.add_le_add_right (Finset.card_insert_le _ _) 3).trans
            ((Nat.add_le_add_right (Finset.card_insert_le _ _) 4).trans (by simp)))))
    have hUg : forbUg.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
        ((Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans (by simp)))
    have t1 := card_filter_isRight_le hf_ug
    have d1 := (card_filter_inj_mem_finset Sum.inl_injective forbR6).trans hR6
    have d2 := card_filter_unSumG_pred_le hf_ug (fun x ↦ x ∈ forbUg)
      ((card_filter_inj_mem_finset Function.injective_id forbUg).trans hUg)
    have b1 := card_filter_inj_mem_finset Function.injective_id badRows
    have b2 := card_filter_unSumG_pred_le hf_ug (fun x ↦ x ∈ badSyms)
      (card_filter_inj_mem_finset Function.injective_id badSyms)
    have l1 := (card_filter_inj_pred (f := (Sum.inl : G → Q))
      Sum.inl_injective (fun r : Q ↦ (r, c_v) ∈ locked)).trans (hlock.2.1 c_v)
    have a1 := (card_filter_inj_mem_finset hf_ug (A (Sum.inl g4) c_v)).trans (hA.1 _ _)
    have a2 := (card_filter_inj_pred Sum.inl_injective (fun r ↦ Sum.inl u_b ∈ A r c_v)).trans
      (hA.2.2 c_v (Sum.inl u_b))
    have ep1_r := hReady_sym u_b hub_bs
    have ep1_c := (card_filter_inj_mem_finset (f := fun g : G ↦ Sum.inl (u_b - g))
      (fun _ _ h ↦ sub_right_injective (Sum.inl.inj h)) forb4).trans hforb4
    have ep2_r := hReady_sym u_f huf_good
    have ep2_c := (card_filter_inj_mem_finset (f := fun g : G ↦ Sum.inl (u_f - g))
      (fun _ _ h ↦ sub_right_injective (Sum.inl.inj h)) forb4).trans hforb4
    have ep3_r := card_filter_unSumG_pred_le hf_ug _ (hReady_row g4 hg4_br)
    have ep3_c := card_filter_unSumG_pred_le hf_ug _
      ((card_filter_inj_mem_finset (f := fun x : G ↦ Sum.inl (x - g4))
        (fun _ _ h ↦ sub_left_injective (Sum.inl.inj h)) forb4).trans hforb4)
    have hall := card_filter_or_bound t1 (card_filter_or_bound d1 (card_filter_or_bound d2
      (card_filter_or_bound b1 (card_filter_or_bound b2 (card_filter_or_bound l1
      (card_filter_or_bound a1 (card_filter_or_bound a2 (card_filter_or_bound ep1_r
      (card_filter_or_bound ep1_c (card_filter_or_bound ep2_r
      (card_filter_or_bound ep2_c (card_filter_or_bound ep3_r ep3_c))))))))))))
    have hlt := bad_count_lt_card_G hcard (cT := 1) (cE := 3) (cBr := 1) (cBs := 1)
      (cK := 3) (cC := 22) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact lt_of_le_of_lt
      (card_filter_mono hall (fun _ hg ↦ by dsimp only [bad6] at hg; exact hg) (le_of_eq (by ring)))
      hlt
  obtain ⟨g6, hg6⟩ := exists_not_bad_of_card_lt bad6 hbad6_lt
  dsimp only [bad6] at hg6
  push Not at hg6
  obtain ⟨hug_r, hg6_ne, hug_ne, hg6_br, hug_bs, hl_g6, ha_ug, ha_ub6,
    he7_r, he7_c, he10_r, he10_c, he3_r, he3_c⟩ := hg6
  let u_g := unSumG (f_ug g6)
  have hug_f : Sum.isRight (f_ug g6) = false := Bool.eq_false_iff.mpr hug_r
  have hug_eq : L (Sum.inl g6) c_v = Sum.inl u_g := sum_eq_inl_unSumG hug_f
  have hug_good : u_g ∉ badSyms := hug_bs hug_f
  -- Step 5: pick `g7 : G`
  let f_uh (g : G) : Q := L (Sum.inl g) c1
  have hf_uh : Function.Injective f_uh := (L.col_injective c1).comp Sum.inl_injective
  let forbR7 : Finset Q :=
    {r0, Sum.inl g2, Sum.inl g3, Sum.inl g8, Sum.inl g4, Sum.inl g5, Sum.inl g6}
  let forbUh : Finset G := {u_c, u_f}
  let bad7 (g : G) : Prop :=
    Sum.isRight (f_uh g) = true ∨ Sum.inl g ∈ forbR7 ∨
    (Sum.isRight (f_uh g) = false ∧ unSumG (f_uh g) ∈ forbUh) ∨
    g ∈ badRows ∨ (Sum.isRight (f_uh g) = false ∧ unSumG (f_uh g) ∈ badSyms) ∨
    (Sum.inl g, c1) ∈ locked ∨
    f_uh g ∈ A (Sum.inl g3) c1 ∨ Sum.inl u_e ∈ A (Sum.inl g) c1 ∨
    ¬ Ready g u_e ∨ Sum.inl (u_e - g) ∈ forb4 ∨
    ¬ Ready g u_g ∨ Sum.inl (u_g - g) ∈ forb4 ∨
    ¬ Ready g u_f ∨ Sum.inl (u_f - g) ∈ forb4 ∨
    (Sum.isRight (f_uh g) = false ∧ ¬ Ready g3 (unSumG (f_uh g))) ∨
    (Sum.isRight (f_uh g) = false ∧ Sum.inl (unSumG (f_uh g) - g3) ∈ forb4) ∨
    (Sum.isRight (f_uh g) = false ∧ ¬ Ready g5 (unSumG (f_uh g))) ∨
    (Sum.isRight (f_uh g) = false ∧ Sum.inl (unSumG (f_uh g) - g5) ∈ forb4)
  have hbad7_lt : (Finset.univ.filter bad7).card < Fintype.card G := by
    have hR7 : forbR7.card ≤ 7 :=
      (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
        ((Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans
          ((Nat.add_le_add_right (Finset.card_insert_le _ _) 3).trans
            ((Nat.add_le_add_right (Finset.card_insert_le _ _) 4).trans
              ((Nat.add_le_add_right (Finset.card_insert_le _ _) 5).trans (by simp))))))
    have hUh : forbUh.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have t1 := card_filter_isRight_le hf_uh
    have d1 := (card_filter_inj_mem_finset Sum.inl_injective forbR7).trans hR7
    have d2 := card_filter_unSumG_pred_le hf_uh (fun x ↦ x ∈ forbUh)
      ((card_filter_inj_mem_finset Function.injective_id forbUh).trans hUh)
    have b1 := card_filter_inj_mem_finset Function.injective_id badRows
    have b2 := card_filter_unSumG_pred_le hf_uh (fun x ↦ x ∈ badSyms)
      (card_filter_inj_mem_finset Function.injective_id badSyms)
    have l1 := (card_filter_inj_pred (f := (Sum.inl : G → Q))
      Sum.inl_injective (fun r : Q ↦ (r, c1) ∈ locked)).trans (hlock.2.1 c1)
    have a1 := (card_filter_inj_mem_finset hf_uh (A (Sum.inl g3) c1)).trans (hA.1 _ _)
    have a2 := (card_filter_inj_pred Sum.inl_injective (fun r ↦ Sum.inl u_e ∈ A r c1)).trans
      (hA.2.2 c1 (Sum.inl u_e))
    have ep1_r := hReady_sym u_e hue_bs
    have ep1_c := (card_filter_inj_mem_finset (f := fun g : G ↦ Sum.inl (u_e - g))
      (fun _ _ h ↦ sub_right_injective (Sum.inl.inj h)) forb4).trans hforb4
    have ep2_r := hReady_sym u_g hug_good
    have ep2_c := (card_filter_inj_mem_finset (f := fun g : G ↦ Sum.inl (u_g - g))
      (fun _ _ h ↦ sub_right_injective (Sum.inl.inj h)) forb4).trans hforb4
    have ep3_r := hReady_sym u_f huf_good
    have ep3_c := (card_filter_inj_mem_finset (f := fun g : G ↦ Sum.inl (u_f - g))
      (fun _ _ h ↦ sub_right_injective (Sum.inl.inj h)) forb4).trans hforb4
    have ep4_r := card_filter_unSumG_pred_le hf_uh _ (hReady_row g3 hg3_br)
    have ep4_c := card_filter_unSumG_pred_le hf_uh _
      ((card_filter_inj_mem_finset (f := fun x : G ↦ Sum.inl (x - g3))
        (fun _ _ h ↦ sub_left_injective (Sum.inl.inj h)) forb4).trans hforb4)
    have ep5_r := card_filter_unSumG_pred_le hf_uh _ (hReady_row g5 hg5_br)
    have ep5_c := card_filter_unSumG_pred_le hf_uh _
      ((card_filter_inj_mem_finset (f := fun x : G ↦ Sum.inl (x - g5))
        (fun _ _ h ↦ sub_left_injective (Sum.inl.inj h)) forb4).trans hforb4)
    have hall := card_filter_or_bound t1 (card_filter_or_bound d1 (card_filter_or_bound d2
      (card_filter_or_bound b1 (card_filter_or_bound b2 (card_filter_or_bound l1
      (card_filter_or_bound a1 (card_filter_or_bound a2 (card_filter_or_bound ep1_r
      (card_filter_or_bound ep1_c (card_filter_or_bound ep2_r
      (card_filter_or_bound ep2_c (card_filter_or_bound ep3_r
      (card_filter_or_bound ep3_c (card_filter_or_bound ep4_r
      (card_filter_or_bound ep4_c (card_filter_or_bound ep5_r ep5_c))))))))))))))))
    have hlt := bad_count_lt_card_G hcard (cT := 1) (cE := 5) (cBr := 1) (cBs := 1)
      (cK := 3) (cC := 29) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact lt_of_le_of_lt
      (card_filter_mono hall (fun _ hg ↦ by dsimp only [bad7] at hg; exact hg) (le_of_eq (by ring)))
      hlt
  obtain ⟨g7, hg7⟩ := exists_not_bad_of_card_lt bad7 hbad7_lt
  dsimp only [bad7] at hg7
  push Not at hg7
  obtain ⟨huh_r, hg7_ne, huh_ne, hg7_br, huh_bs, hl_g7, ha_uh, ha_ue7,
    he4_r, he4_c, he9_r, he9_c, he12_r, he12_c, he1_r, he1_c, he11_r, he11_c⟩ := hg7
  let u_h := unSumG (f_uh g7)
  have huh_f : Sum.isRight (f_uh g7) = false := Bool.eq_false_iff.mpr huh_r
  have huh_eq : L (Sum.inl g7) c1 = Sum.inl u_h := sum_eq_inl_unSumG huh_f
  exact ⟨g5, g6, g7, u_f, u_g, u_h, huf_eq, hug_eq, huh_eq, hg5_ne, hg6_ne, hg7_ne,
    huf_ne huf_f, hug_ne hug_f, huh_ne huh_f, hg5_br, hg6_br, hg7_br,
    huf_good, hug_good, huh_bs huh_f, hl_g5, hl_g6, hl_g7,
    by rwa [← huf_eq], ha_uc5, by rwa [← hug_eq], ha_ub6, by rwa [← huh_eq], ha_ue7,
    he2_r, he2_c, he6_r huf_f, he6_c huf_f, he8_r huf_f, he8_c huf_f,
    he7_r, he7_c, he10_r, he10_c, he3_r hug_f, he3_c hug_f,
    he4_r, he4_c, he9_r, he9_c, he12_r, he12_c, he1_r huh_f, he1_c huh_f,
    he11_r huh_f, he11_c huh_f⟩

private lemma applyColSwaps_other_col {α : Type u} [DecidableEq α] (M : α → α → α)
    {c c' : α} (hc : c' ≠ c) {sw : List (α × α × α)} (hsw : ∀ t ∈ sw, t.1 = c) (r : α) :
    applyColSwaps M sw r c' = M r c' :=
  applyColSwaps_eq_of_notMem M sw fun hm ↦ hc (colSwapCells_col_eq hsw (r, c') hm)

private lemma nodup_pair_sdiff_fut {α : Type u} [DecidableEq α]
    {pre suf : List α} {a b : α} (hnod : (pre ++ a :: b :: suf).Nodup)
    (hsuf : suf.length ≤ 10) :
    suf.toFinset.card ≤ 10 ∧ a ∉ suf.toFinset ∧ b ∉ suf.toFinset := by
  have hsub := (List.nodup_append.mp hnod).2.1
  have hcons_a := List.nodup_cons.mp hsub
  have hcons_b := List.nodup_cons.mp hcons_a.2
  refine ⟨List.toFinset_card_le suf |>.trans hsuf, ?_, ?_⟩
  · intro hm
    exact hcons_a.1 (List.mem_cons_of_mem b (List.mem_toFinset.mp hm))
  · exact fun hm ↦ hcons_b.1 (List.mem_toFinset.mp hm)

/-- **Single-Cell Prolonged Reassignment**: given a finite abelian group `G`, a finite border
type `T`, a Latin square `L : LatinSquare (G ⊕ T)`, a `k`-bounded forbidden array `A`, a
`k`-locked-sparse set `locked`, an endpoint-readiness predicate `Ready : G → G → Prop` failing on at
most `E` elements per non-bad row or symbol outside `(badRows, badSyms)`, the sharp linear
counting threshold
`3 * Fintype.card T + 5 * E + 2 * badRows.card + 2 * badSyms.card + 8 * k + 29 < Fintype.card G`,
and a protected two-row exchange router of swap bound `R`, any unlocked cell `(r₀, c₀)` with
`L r₀ c₀ ≠ v₀` and unlocked divisions `(L.rdiv v₀ c₀, c₀)` and `(r₀, L.ldiv r₀ v₀)` can be
reassigned to `v₀ ∉ A r₀ c₀` in at most `singleCellSwapBound R = 10 + 6 * R` column swaps
avoiding `locked` and `A` while preserving every row multiset of `L`. -/
public theorem exists_fixCellTo_colSwaps {G : Type u} {T : Type v}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]
    {R E k : ℕ}
    (L : LatinSquare (G ⊕ T))
    {A : (G ⊕ T) → (G ⊕ T) → Finset (G ⊕ T)}
    (hA : IsBoundedForbiddenArray k A)
    {locked : Finset ((G ⊕ T) × (G ⊕ T))}
    (hlock : IsLockedSparse k L locked)
    {badRows badSyms : Finset G} (Ready : G → G → Prop)
    (hReady_add : ∀ r u, Ready r u → L (Sum.inl r) (Sum.inl (u - r)) = Sum.inl u)
    (hReady_row : ∀ r, r ∉ badRows → ∀ [DecidablePred (fun u ↦ ¬ Ready r u)],
      (Finset.univ.filter (fun u ↦ ¬ Ready r u)).card ≤ E)
    (hReady_sym : ∀ u, u ∉ badSyms → ∀ [DecidablePred (fun r ↦ ¬ Ready r u)],
      (Finset.univ.filter (fun r ↦ ¬ Ready r u)).card ≤ E)
    (hcard : 3 * Fintype.card T + 5 * E + 2 * badRows.card + 2 * badSyms.card + 8 * k + 29 <
      Fintype.card G)
    (hrouter : ∀ (sw_prev : List ((G ⊕ T) × (G ⊕ T) × (G ⊕ T))),
      sw_prev.length ≤ 10 + 5 * R →
      colSwapCells sw_prev ⊆ Finset.univ \ locked →
      (∀ rc ∈ colSwapCells sw_prev, applyColSwaps L sw_prev rc.1 rc.2 ∉ A rc.1 rc.2) →
      ∀ (P_fut : Finset (G × G)), P_fut.card ≤ 10 →
      (∀ rc ∈ P_fut, (Sum.inl rc.1, Sum.inl rc.2) ∉ colSwapCells sw_prev) →
      ∀ {r_a r_b a b : G}, r_a ≠ r_b →
      r_a ∉ badRows → r_b ∉ badRows → a ∉ badSyms → b ∉ badSyms →
      Ready r_a a → Ready r_b b →
      (Sum.inl r_a, Sum.inl (a - r_a)) ∉ colSwapCells sw_prev →
      (Sum.inl r_b, Sum.inl (b - r_b)) ∉ colSwapCells sw_prev →
      (r_a, a - r_a) ∉ P_fut → (r_b, b - r_b) ∉ P_fut →
      ∃ sw_next,
        sw_next.length ≤ sw_prev.length + R ∧
        colSwapCells sw_prev ⊆ colSwapCells sw_next ∧
        colSwapCells sw_next ⊆ Finset.univ \ locked ∧
        (∀ rc ∈ colSwapCells sw_next, applyColSwaps L sw_next rc.1 rc.2 ∉ A rc.1 rc.2) ∧
        (∀ rc ∈ P_fut, (Sum.inl rc.1, Sum.inl rc.2) ∉ colSwapCells sw_next) ∧
        (∀ rc ∈ colSwapCells sw_prev,
          applyColSwaps L sw_next rc.1 rc.2 = applyColSwaps L sw_prev rc.1 rc.2) ∧
        ∀ r, rowMultiset (applyColSwaps L sw_next) r +
            rowInd (Sum.inl r_a) r (Sum.inl a) + rowInd (Sum.inl r_b) r (Sum.inl b) =
          rowMultiset (applyColSwaps L sw_prev) r +
            rowInd (Sum.inl r_a) r (Sum.inl b) + rowInd (Sum.inl r_b) r (Sum.inl a))
    {r0 c0 v0 : G ⊕ T}
    (hw_ne : L r0 c0 ≠ v0) (hv_av : v0 ∉ A r0 c0)
    (hl0 : (r0, c0) ∉ locked)
    (hl_r1 : (L.rdiv v0 c0, c0) ∉ locked)
    (hl_c1 : (r0, L.ldiv r0 v0) ∉ locked) :
    ∃ sw,
      sw.length ≤ singleCellSwapBound R ∧
      (r0, c0) ∈ colSwapCells sw ∧
      colSwapCells sw ⊆ Finset.univ \ locked ∧
      applyColSwaps L sw r0 c0 = v0 ∧
      (∀ rc ∈ colSwapCells sw, applyColSwaps L sw rc.1 rc.2 ∉ A rc.1 rc.2) ∧
      ∀ r, rowMultiset (applyColSwaps L sw) r = rowMultiset L r := by
  classical
  let w0 := L r0 c0
  let r1 := L.rdiv v0 c0
  let c1 := L.ldiv r0 v0
  have hr01 : r0 ≠ r1 := fun h ↦ hw_ne (h ▸ L.apply_rdiv v0 c0)
  have hc01 : c0 ≠ c1 := fun h ↦ hw_ne (h ▸ L.apply_ldiv r0 v0)
  obtain ⟨g2, g8, g3, g4, u_a, u_b, u_c, u_e, c_w, c_v,
    hua_eq, hcw_def, huc_eq, hr3_eq, hub_eq, hcv_def, hr4_eq, hue_eq,
    hg2_ne, hcw_ne1, hg8_ne, hcv_ne, hg4_ne,
    hg2_br, hg3_br, hg8_br, hg4_br, hua_bs, huc_bs, hub_bs, hue_bs,
    hl_g2c0, hl_r0cw, hl_g2cw, hl_g3c1, hl_g8c0, hl_g4c1, hl_r1cv, hl_g4cv,
    ha_w2, ha_w0, ha_uc, ha_ub, ha_ua8, ha_v4, ha_v1, he5_r, he5_c⟩ :=
    exists_step12_params L hA hlock Ready hReady_sym hcard r0 c0 v0 w0 r1 c1
  obtain ⟨g5, g6, g7, u_f, u_g, u_h, huf_eq, hug_eq, huh_eq,
    hg5_ne, hg6_ne, hg7_ne, huf_ne, hug_ne, huh_ne,
    hg5_br, hg6_br, hg7_br, huf_bs, hug_bs, huh_bs,
    hl_g5, hl_g6, hl_g7,
    ha_uf, ha_uc5, ha_ug, ha_ub6, ha_uh, ha_ue7,
    he2_r, he2_c, he6_r, he6_c, he8_r, he8_c, he7_r, he7_c, he10_r, he10_c,
    he3_r, he3_c, he4_r, he4_c, he9_r, he9_c, he12_r, he12_c, he1_r, he1_c,
    he11_r, he11_c⟩ :=
    exists_step345_params L hA hlock Ready hReady_row hReady_sym hcard
      r0 r1 c0 c1 c_w c_v u_a hg2_br hg3_br hg8_br hg4_br hub_bs huc_bs hue_bs
  let r2 : G ⊕ T := Sum.inl g2
  let r8 : G ⊕ T := Sum.inl g8
  let r3 : G ⊕ T := Sum.inl g3
  let r4 : G ⊕ T := Sum.inl g4
  let r5 : G ⊕ T := Sum.inl g5
  let r6 : G ⊕ T := Sum.inl g6
  let r7 : G ⊕ T := Sum.inl g7
  have hr2_r0 : r2 ≠ r0 := fun h ↦ hg2_ne (by simp [r2, h])
  have hr2_r1 : r2 ≠ r1 := fun h ↦ hg2_ne (by simp [r2, h])
  have hr8_r0 : r8 ≠ r0 := fun h ↦ hg8_ne (by simp [r8, h])
  have hr8_r1 : r8 ≠ r1 := fun h ↦ hg8_ne (by simp [r8, h])
  have hr8_r2 : r8 ≠ r2 := fun h ↦ hg8_ne (by simp [r8, r2, h])
  have hc0w : c0 ≠ c_w := fun h ↦ hr2_r0 (L.col_injective c0 (by
    change L (Sum.inl g2) c0 = w0
    rw [h, hcw_def]
    exact L.apply_ldiv (Sum.inl g2) w0))
  have hc0v : c0 ≠ c_v := fun h ↦ hcv_ne (by simp [h])
  have hc1v : c1 ≠ c_v := fun h ↦ hcv_ne (by simp [h])
  have hcwv : c_w ≠ c_v := fun h ↦ hcv_ne (by simp [h])
  have hr5_r0 : r5 ≠ r0 := fun h ↦ hg5_ne (by simp [r5, h])
  have hr5_r2 : r5 ≠ r2 := fun h ↦ hg5_ne (by simp [r5, r2, h])
  have hr3_eq_val : L r3 c1 = Sum.inl u_c := by
    change L (Sum.inl g3) c1 = Sum.inl u_c
    rw [← hr3_eq]
    exact L.apply_rdiv (Sum.inl u_c) c1
  have hr3_r0 : r3 ≠ r0 := fun h ↦
    hcw_ne1 (L.row_injective r0 (huc_eq.trans (h ▸ hr3_eq_val).symm))
  have hr4_r0 : r4 ≠ r0 := fun h ↦ hg4_ne (by simp [r4, h])
  have hr4_r1 : r4 ≠ r1 := fun h ↦ hg4_ne (by simp [r4, h])
  have hr4_r3 : r4 ≠ r3 := fun h ↦ hg4_ne (by simp [r4, r3, h])
  have hr7_r0 : r7 ≠ r0 := fun h ↦ hg7_ne (by simp [r7, h])
  have hr7_r3 : r7 ≠ r3 := fun h ↦ hg7_ne (by simp [r7, r3, h])
  have hr7_r4 : r7 ≠ r4 := fun h ↦ hg7_ne (by simp [r7, r4, h])
  have hr6_r1 : r6 ≠ r1 := fun h ↦ hg6_ne (by simp [r6, h])
  have hr6_r4 : r6 ≠ r4 := fun h ↦ hg6_ne (by simp [r6, r4, h])
  let s_c0 := colCycle4 c0 r0 r1 r8 r2
  let s_cw := colCycle3 c_w r0 r2 r5
  let s_c1 := colCycle4 c1 r0 r3 r7 r4
  let s_cv := colCycle3 c_v r1 r4 r6
  let sw_loc := ((s_c0 ++ s_cw) ++ s_c1) ++ s_cv
  have hs_c0_col : ∀ x ∈ s_c0, x.1 = c0 := colCycle4_col c0 r0 r1 r8 r2
  have hs_cw_col : ∀ x ∈ s_cw, x.1 = c_w := colCycle3_col c_w r0 r2 r5
  have hs_c1_col : ∀ x ∈ s_c1, x.1 = c1 := colCycle4_col c1 r0 r3 r7 r4
  have hs_cv_col : ∀ x ∈ s_cv, x.1 = c_v := colCycle3_col c_v r1 r4 r6
  let M_1 := applyColSwaps L s_c0
  let M_12 := applyColSwaps M_1 s_cw
  let M_123 := applyColSwaps M_12 s_c1
  let M_loc := applyColSwaps M_123 s_cv
  have hM_loc_eq : applyColSwaps L sw_loc = M_loc := by
    simp only [sw_loc, M_loc, M_123, M_12, M_1, applyColSwaps_append]
  have hM1_cw : ∀ r, M_1 r c_w = L r c_w :=
    applyColSwaps_other_col L hc0w.symm hs_c0_col
  have hM12_c1 : ∀ r, M_12 r c1 = L r c1 := fun r ↦
    (applyColSwaps_other_col M_1 hcw_ne1.symm hs_cw_col r).trans
      (applyColSwaps_other_col L hc01.symm hs_c0_col r)
  have hM123_cv : ∀ r, M_123 r c_v = L r c_v := fun r ↦
    (applyColSwaps_other_col M_12 hc1v.symm hs_c1_col r).trans
      ((applyColSwaps_other_col M_1 hcwv.symm hs_cw_col r).trans
        (applyColSwaps_other_col L hc0v.symm hs_c0_col r))
  have hev_c0 : ∀ r, M_loc r c0 = applyColSwaps L s_c0 r c0 := fun r ↦
    (applyColSwaps_other_col M_123 hc0v hs_cv_col r).trans
      ((applyColSwaps_other_col M_12 hc01 hs_c1_col r).trans
        (applyColSwaps_other_col M_1 hc0w hs_cw_col r))
  have hev_cw : ∀ r, M_loc r c_w = applyColSwaps L s_cw r c_w := fun r ↦
    (applyColSwaps_other_col M_123 hcwv hs_cv_col r).trans
      ((applyColSwaps_other_col M_12 hcw_ne1 hs_c1_col r).trans
        (applyColSwaps_congr_col hM1_cw s_cw hs_cw_col r))
  have hev_c1 : ∀ r, M_loc r c1 = applyColSwaps L s_c1 r c1 := fun r ↦
    (applyColSwaps_other_col M_123 hc1v hs_cv_col r).trans
      (applyColSwaps_congr_col hM12_c1 s_c1 hs_c1_col r)
  have hev_cv : ∀ r, M_loc r c_v = applyColSwaps L s_cv r c_v :=
    applyColSwaps_congr_col hM123_cv s_cv hs_cv_col
  obtain ⟨ev0_0, ev0_1, ev0_8, ev0_2⟩ := applyColSwaps_colCycle4_eval L c0
    hr01 hr8_r0.symm hr2_r0.symm hr8_r1.symm hr2_r1.symm hr8_r2
  obtain ⟨evw_0, evw_2, evw_5⟩ := applyColSwaps_colCycle3_eval L c_w
    hr2_r0.symm hr5_r0.symm hr5_r2.symm
  obtain ⟨ev1_0, ev1_3, ev1_7, ev1_4⟩ := applyColSwaps_colCycle4_eval L c1
    hr3_r0.symm hr7_r0.symm hr4_r0.symm hr7_r3.symm hr4_r3.symm hr7_r4
  obtain ⟨evv_1, evv_4, evv_6⟩ := applyColSwaps_colCycle3_eval L c_v
    hr4_r1.symm hr6_r1.symm hr6_r4.symm
  have hr1_c0 : L r1 c0 = v0 := L.apply_rdiv v0 c0
  have hr2_cw : L r2 c_w = w0 := by
    change L (Sum.inl g2) c_w = w0
    rw [hcw_def]
    exact L.apply_ldiv (Sum.inl g2) w0
  have hr0_c1 : L r0 c1 = v0 := L.apply_ldiv r0 v0
  have hr1_cv : L r1 c_v = Sum.inl u_b := by
    rw [hcv_def]
    exact L.apply_ldiv r1 (Sum.inl u_b)
  have hr4_cv : L r4 c_v = v0 := by
    change L (Sum.inl g4) c_v = v0
    rw [← hr4_eq]
    exact L.apply_rdiv v0 c_v
  have hloc_sub : colSwapCells sw_loc ⊆ Finset.univ \ locked := by
    intro rc hrc
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ rc, ?_⟩
    simp only [sw_loc, colSwapCells_append, Finset.mem_union] at hrc
    rcases hrc with ((h1 | h2) | h3) | h4
    · rw [colCycle4_cells] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      exacts [hl0, hl_r1, hl_g8c0, hl_g2c0]
    · rw [colCycle3_cells] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      exacts [hl_r0cw, hl_g2cw, hl_g5]
    · rw [colCycle4_cells] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl | rfl
      exacts [hl_c1, hl_g3c1, hl_g7, hl_g4c1]
    · rw [colCycle3_cells] at h4
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with rfl | rfl | rfl
      exacts [hl_r1cv, hl_g4cv, hl_g6]
  have hloc_av : ∀ rc ∈ colSwapCells sw_loc, applyColSwaps L sw_loc rc.1 rc.2 ∉ A rc.1 rc.2 := by
    intro rc hrc
    rw [hM_loc_eq]
    simp only [sw_loc, colSwapCells_append, Finset.mem_union] at hrc
    rcases hrc with ((h1 | h2) | h3) | h4
    · rw [colCycle4_cells] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · rw [hev_c0, ev0_0, hr1_c0]; exact hv_av
      · rw [hev_c0, ev0_1, hub_eq]; exact ha_ub
      · rw [hev_c0, ev0_8, hua_eq]; exact ha_ua8
      · rw [hev_c0, ev0_2]; exact ha_w2
    · rw [colCycle3_cells] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · rw [hev_cw, evw_0, hr2_cw]; exact ha_w0
      · rw [hev_cw, evw_2, huf_eq]; exact ha_uf
      · rw [hev_cw, evw_5, huc_eq]; exact ha_uc5
    · rw [colCycle4_cells] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl | rfl
      · rw [hev_c1, ev1_0, hr3_eq_val]; exact ha_uc
      · rw [hev_c1, ev1_3, huh_eq]; exact ha_uh
      · rw [hev_c1, ev1_7, hue_eq]; exact ha_ue7
      · rw [hev_c1, ev1_4, hr0_c1]; exact ha_v4
    · rw [colCycle3_cells] at h4
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with rfl | rfl | rfl
      · rw [hev_cv, evv_1, hr4_cv]; exact ha_v1
      · rw [hev_cv, evv_4, hug_eq]; exact ha_ug
      · rw [hev_cv, evv_6, hr1_cv]; exact ha_ub6
  have hloc_r0c0 : (r0, c0) ∈ colSwapCells sw_loc := by
    simp [sw_loc, s_c0, colCycle4_cells]
  have hloc_val0 : applyColSwaps L sw_loc r0 c0 = v0 := by
    rw [hM_loc_eq, hev_c0, ev0_0, hr1_c0]
  -- Local `rowMultiset` sum on `sw_loc` cancelling `r0` and `r1`
  have hrm_loc : ∀ r, rowMultiset (applyColSwaps L sw_loc) r +
      rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) +
      rowInd r3 r (Sum.inl u_c) + rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e) +
      rowInd r6 r (Sum.inl u_g) =
      rowMultiset L r +
      rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_c) +
      rowInd r3 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_e) + rowInd r4 r (Sum.inl u_g) +
      rowInd r6 r (Sum.inl u_b) := by
    intro r
    rw [hM_loc_eq]
    have q1 := rowMultiset_colCycle4_rowInd L c0 hr01 hr8_r0.symm hr2_r0.symm
      hr8_r1.symm hr2_r1.symm hr8_r2 r
    rw [hr1_c0, hub_eq, hua_eq] at q1
    have q2 := rowMultiset_colCycle3_rowInd M_1 c_w hr2_r0.symm hr5_r0.symm hr5_r2.symm r
    rw [hM1_cw, hM1_cw, hM1_cw, huc_eq, hr2_cw, huf_eq] at q2
    have q12 : rowMultiset M_12 r + rowInd r0 r (Sum.inl u_c) + rowInd r1 r v0 +
        rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) =
        rowMultiset L r + rowInd r0 r v0 + rowInd r1 r (Sum.inl u_b) +
        rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_c) := by
      apply add_right_cancel (b := rowInd r0 r w0 + rowInd r2 r w0)
      calc rowMultiset M_12 r + rowInd r0 r (Sum.inl u_c) + rowInd r1 r v0 +
              rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) +
              (rowInd r0 r w0 + rowInd r2 r w0)
          = (rowMultiset M_12 r + rowInd r0 r (Sum.inl u_c) +
              rowInd r2 r w0 + rowInd r5 r (Sum.inl u_f)) +
              rowInd r0 r w0 + rowInd r1 r v0 + rowInd r8 r (Sum.inl u_b) +
              rowInd r2 r (Sum.inl u_a) := by abel
        _ = (rowMultiset M_1 r + rowInd r0 r w0 + rowInd r2 r (Sum.inl u_f) +
              rowInd r5 r (Sum.inl u_c)) + rowInd r0 r w0 + rowInd r1 r v0 +
              rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) := by rw [q2]
        _ = (rowMultiset M_1 r + rowInd r0 r w0 + rowInd r1 r v0 +
              rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a)) +
              rowInd r0 r w0 + rowInd r2 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_c) := by abel
        _ = (rowMultiset L r + rowInd r0 r v0 + rowInd r1 r (Sum.inl u_b) +
              rowInd r8 r (Sum.inl u_a) + rowInd r2 r w0) +
              rowInd r0 r w0 + rowInd r2 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_c) := by rw [q1]
        _ = rowMultiset L r + rowInd r0 r v0 + rowInd r1 r (Sum.inl u_b) +
              rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_c) +
              (rowInd r0 r w0 + rowInd r2 r w0) := by abel
    have q3 := rowMultiset_colCycle4_rowInd M_12 c1 hr3_r0.symm hr7_r0.symm hr4_r0.symm
      hr7_r3.symm hr4_r3.symm hr7_r4 r
    rw [hM12_c1, hM12_c1, hM12_c1, hM12_c1, hr0_c1, hr3_eq_val, huh_eq, hue_eq] at q3
    have q123 : rowMultiset M_123 r + rowInd r1 r v0 + rowInd r8 r (Sum.inl u_b) +
        rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r3 r (Sum.inl u_c) +
        rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e) =
        rowMultiset L r + rowInd r1 r (Sum.inl u_b) + rowInd r8 r (Sum.inl u_a) +
        rowInd r2 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_c) + rowInd r3 r (Sum.inl u_h) +
        rowInd r7 r (Sum.inl u_e) + rowInd r4 r v0 := by
      apply add_right_cancel (b := rowInd r0 r v0 + rowInd r0 r (Sum.inl u_c))
      calc rowMultiset M_123 r + rowInd r1 r v0 + rowInd r8 r (Sum.inl u_b) +
              rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r3 r (Sum.inl u_c) +
              rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e) +
              (rowInd r0 r v0 + rowInd r0 r (Sum.inl u_c))
          = (rowMultiset M_123 r + rowInd r0 r v0 + rowInd r3 r (Sum.inl u_c) +
              rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e)) +
              rowInd r0 r (Sum.inl u_c) + rowInd r1 r v0 + rowInd r8 r (Sum.inl u_b) +
              rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) := by abel
        _ = (rowMultiset M_12 r + rowInd r0 r (Sum.inl u_c) + rowInd r3 r (Sum.inl u_h) +
              rowInd r7 r (Sum.inl u_e) + rowInd r4 r v0) +
              rowInd r0 r (Sum.inl u_c) + rowInd r1 r v0 + rowInd r8 r (Sum.inl u_b) +
              rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) := by rw [q3]
        _ = (rowMultiset M_12 r + rowInd r0 r (Sum.inl u_c) + rowInd r1 r v0 +
              rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f)) +
              rowInd r0 r (Sum.inl u_c) + rowInd r3 r (Sum.inl u_h) +
              rowInd r7 r (Sum.inl u_e) + rowInd r4 r v0 := by abel
        _ = (rowMultiset L r + rowInd r0 r v0 + rowInd r1 r (Sum.inl u_b) +
              rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_c)) +
              rowInd r0 r (Sum.inl u_c) + rowInd r3 r (Sum.inl u_h) +
              rowInd r7 r (Sum.inl u_e) + rowInd r4 r v0 := by rw [q12]
        _ = rowMultiset L r + rowInd r1 r (Sum.inl u_b) + rowInd r8 r (Sum.inl u_a) +
              rowInd r2 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_c) + rowInd r3 r (Sum.inl u_h) +
              rowInd r7 r (Sum.inl u_e) + rowInd r4 r v0 +
              (rowInd r0 r v0 + rowInd r0 r (Sum.inl u_c)) := by abel
    have q4 := rowMultiset_colCycle3_rowInd M_123 c_v hr4_r1.symm hr6_r1.symm hr6_r4.symm r
    rw [hM123_cv, hM123_cv, hM123_cv, hr1_cv, hr4_cv, hug_eq] at q4
    apply add_right_cancel (b := rowInd r1 r (Sum.inl u_b) + rowInd r4 r v0 + rowInd r1 r v0)
    calc rowMultiset M_loc r + rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) +
            rowInd r5 r (Sum.inl u_f) + rowInd r3 r (Sum.inl u_c) + rowInd r7 r (Sum.inl u_h) +
            rowInd r4 r (Sum.inl u_e) + rowInd r6 r (Sum.inl u_g) +
            (rowInd r1 r (Sum.inl u_b) + rowInd r4 r v0 + rowInd r1 r v0)
        = (rowMultiset M_loc r + rowInd r1 r (Sum.inl u_b) + rowInd r4 r v0 +
            rowInd r6 r (Sum.inl u_g)) + rowInd r1 r v0 + rowInd r8 r (Sum.inl u_b) +
            rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r3 r (Sum.inl u_c) +
            rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e) := by abel
      _ = (rowMultiset M_123 r + rowInd r1 r v0 + rowInd r4 r (Sum.inl u_g) +
            rowInd r6 r (Sum.inl u_b)) + rowInd r1 r v0 + rowInd r8 r (Sum.inl u_b) +
            rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r3 r (Sum.inl u_c) +
            rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e) := by rw [q4]
      _ = (rowMultiset M_123 r + rowInd r1 r v0 + rowInd r8 r (Sum.inl u_b) +
            rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r3 r (Sum.inl u_c) +
            rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e)) +
            rowInd r1 r v0 + rowInd r4 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b) := by abel
      _ = (rowMultiset L r + rowInd r1 r (Sum.inl u_b) + rowInd r8 r (Sum.inl u_a) +
            rowInd r2 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_c) + rowInd r3 r (Sum.inl u_h) +
            rowInd r7 r (Sum.inl u_e) + rowInd r4 r v0) +
            rowInd r1 r v0 + rowInd r4 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b) := by rw [q123]
      _ = rowMultiset L r + rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
            rowInd r5 r (Sum.inl u_c) + rowInd r3 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_e) +
            rowInd r4 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b) +
            (rowInd r1 r (Sum.inl u_b) + rowInd r4 r v0 + rowInd r1 r v0) := by abel
  -- Router endpoint list `E₁..E₁₂`: disjointness from `sw_loc` and `Nodup`
  let E1 := (g3, u_h - g3)
  let E2 := (g5, u_c - g5)
  let E3 := (g4, u_g - g4)
  let E4 := (g7, u_e - g7)
  let E5 := (g8, u_a - g8)
  let E6 := (g2, u_f - g2)
  let E7 := (g6, u_b - g6)
  let E8 := (g8, u_f - g8)
  let E9 := (g7, u_g - g7)
  let E10 := (g6, u_f - g6)
  let E11 := (g5, u_h - g5)
  let E12 := (g7, u_f - g7)
  have hloc_cols : ∀ rc ∈ colSwapCells sw_loc, rc.2 ∈ ({c0, c_w, c1, c_v} : Finset _) := by
    intro rc hrc
    simp only [sw_loc, colSwapCells_append, Finset.mem_union] at hrc
    rcases hrc with ((h1 | h2) | h3) | h4
    · rw [colSwapCells_col_eq hs_c0_col rc h1]; simp
    · rw [colSwapCells_col_eq hs_cw_col rc h2]; simp
    · rw [colSwapCells_col_eq hs_c1_col rc h3]; simp
    · rw [colSwapCells_col_eq hs_cv_col rc h4]; simp
  have hnot_loc_of_forb4 : ∀ E : G × G,
      Sum.inl E.2 ∉ ({c0, c_w, c1, c_v} : Finset (G ⊕ T)) →
      (Sum.inl E.1, Sum.inl E.2) ∉ colSwapCells sw_loc :=
    fun E hcol hm ↦ hcol (hloc_cols _ hm)
  have hE5_not_loc : (Sum.inl E5.1, Sum.inl E5.2) ∉ colSwapCells sw_loc := by
    intro hm
    simp only [sw_loc, colSwapCells_append, Finset.mem_union] at hm
    rcases hm with ((h1 | h2) | h3) | h4
    · exact he5_c (by rw [← colSwapCells_col_eq hs_c0_col _ h1]; simp [E5])
    · exact he5_c (by rw [← colSwapCells_col_eq hs_cw_col _ h2]; simp [E5])
    · exact he5_c (by rw [← colSwapCells_col_eq hs_c1_col _ h3]; simp [E5])
    · rw [colCycle3_cells] at h4
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with h | h | h
      · exact hr8_r1 (Prod.mk.inj h).1
      · have hcl5 := hReady_add g8 u_a he5_r
        have hv_eq : Sum.inl u_a = v0 := by
          calc Sum.inl u_a
              = L (Sum.inl g8) (Sum.inl (u_a - g8)) := hcl5.symm
            _ = L r4 c_v := by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]
            _ = v0 := hr4_cv
        exact hr2_r1 (L.col_injective c0 (hua_eq.trans (hv_eq.trans hr1_c0.symm)))
      · have hg86 : g8 = g6 := Sum.inl.inj (Prod.mk.inj h).1
        exact hg6_ne (by simp [hg86])
  let endList := [E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12]
  have hend_not_loc : ∀ rc ∈ endList, (Sum.inl rc.1, Sum.inl rc.2) ∉ colSwapCells sw_loc := by
    intro rc hrc
    simp only [endList, List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot_loc_of_forb4 E1 he1_c
    · exact hnot_loc_of_forb4 E2 he2_c
    · exact hnot_loc_of_forb4 E3 he3_c
    · exact hnot_loc_of_forb4 E4 he4_c
    · exact hE5_not_loc
    · exact hnot_loc_of_forb4 E6 he6_c
    · exact hnot_loc_of_forb4 E7 he7_c
    · exact hnot_loc_of_forb4 E8 he8_c
    · exact hnot_loc_of_forb4 E9 he9_c
    · exact hnot_loc_of_forb4 E10 he10_c
    · exact hnot_loc_of_forb4 E11 he11_c
    · exact hnot_loc_of_forb4 E12 he12_c
  have hend_nodup : endList.Nodup := by
    let tag (g : G) : ℕ :=
      if g = g2 ∨ g = g3 then 0
      else if g = g8 ∨ g = g4 then 1
      else if g = g5 then 2
      else if g = g6 then 3
      else 4
    have ht_g2 : tag g2 = 0 := by simp [tag]
    have ht_g3 : tag g3 = 0 := by simp [tag]
    have ht_g8 : tag g8 = 1 := by
      have h1 : g8 ≠ g2 := fun h ↦ hg8_ne (by simp [h])
      have h2 : g8 ≠ g3 := fun h ↦ hg8_ne (by simp [h])
      simp [tag, h1, h2]
    have ht_g4 : tag g4 = 1 := by
      have h1 : g4 ≠ g2 := fun h ↦ hg4_ne (by simp [h])
      have h2 : g4 ≠ g3 := fun h ↦ hg4_ne (by simp [h])
      simp [tag, h1, h2]
    have ht_g5 : tag g5 = 2 := by
      have h1 : g5 ≠ g2 := fun h ↦ hg5_ne (by simp [h])
      have h2 : g5 ≠ g3 := fun h ↦ hg5_ne (by simp [h])
      have h3 : g5 ≠ g8 := fun h ↦ hg5_ne (by simp [h])
      have h4 : g5 ≠ g4 := fun h ↦ hg5_ne (by simp [h])
      simp [tag, h1, h2, h3, h4]
    have ht_g6 : tag g6 = 3 := by
      have h1 : g6 ≠ g2 := fun h ↦ hg6_ne (by simp [h])
      have h2 : g6 ≠ g3 := fun h ↦ hg6_ne (by simp [h])
      have h3 : g6 ≠ g8 := fun h ↦ hg6_ne (by simp [h])
      have h4 : g6 ≠ g4 := fun h ↦ hg6_ne (by simp [h])
      have h5 : g6 ≠ g5 := fun h ↦ hg6_ne (by simp [h])
      simp [tag, h1, h2, h3, h4, h5]
    have ht_g7 : tag g7 = 4 := by
      have h1 : g7 ≠ g2 := fun h ↦ hg7_ne (by simp [h])
      have h2 : g7 ≠ g3 := fun h ↦ hg7_ne (by simp [h])
      have h3 : g7 ≠ g8 := fun h ↦ hg7_ne (by simp [h])
      have h4 : g7 ≠ g4 := fun h ↦ hg7_ne (by simp [h])
      have h5 : g7 ≠ g5 := fun h ↦ hg7_ne (by simp [h])
      have h6 : g7 ≠ g6 := fun h ↦ hg7_ne (by simp [h])
      simp [tag, h1, h2, h3, h4, h5, h6]
    have htag : ∀ {x y : G × G} {a b : ℕ},
        tag x.1 = a → tag y.1 = b → a ≠ b → x ≠ y :=
      fun hx hy hab heq ↦ hab (hx.symm.trans ((congrArg (fun p ↦ tag p.1) heq).trans hy))
    have h1_6 : E1 ≠ E6 := fun h ↦ huh_ne (by
      have h1 : g3 = g2 := (Prod.mk.inj h).1
      have h2 : u_h - g3 = u_f - g2 := (Prod.mk.inj h).2
      rw [h1] at h2; simp [sub_left_injective h2])
    have h3_5 : E3 ≠ E5 := fun h ↦ hug_ne (by
      have h1 : g4 = g8 := (Prod.mk.inj h).1
      have h2 : u_g - g4 = u_a - g8 := (Prod.mk.inj h).2
      rw [h1] at h2; simp [sub_left_injective h2])
    have h3_8 : E3 ≠ E8 := fun h ↦ hug_ne (by
      have h1 : g4 = g8 := (Prod.mk.inj h).1
      have h2 : u_g - g4 = u_f - g8 := (Prod.mk.inj h).2
      rw [h1] at h2; simp [sub_left_injective h2])
    have h5_8 : E5 ≠ E8 := fun h ↦ huf_ne (by
      have h2 : u_a - g8 = u_f - g8 := (Prod.mk.inj h).2
      simp [(sub_left_injective h2).symm])
    have h2_11 : E2 ≠ E11 := fun h ↦ huh_ne (by
      have h2 : u_c - g5 = u_h - g5 := (Prod.mk.inj h).2
      simp [(sub_left_injective h2).symm])
    have h7_10 : E7 ≠ E10 := fun h ↦ huf_ne (by
      have h2 : u_b - g6 = u_f - g6 := (Prod.mk.inj h).2
      simp [(sub_left_injective h2).symm])
    have h4_9 : E4 ≠ E9 := fun h ↦ hug_ne (by
      have h2 : u_e - g7 = u_g - g7 := (Prod.mk.inj h).2
      simp [(sub_left_injective h2).symm])
    have h4_12 : E4 ≠ E12 := fun h ↦ huf_ne (by
      have h2 : u_e - g7 = u_f - g7 := (Prod.mk.inj h).2
      simp [(sub_left_injective h2).symm])
    have h9_12 : E9 ≠ E12 := fun h ↦ hug_ne (by
      have h2 : u_g - g7 = u_f - g7 := (Prod.mk.inj h).2
      simp [sub_left_injective h2])
    dsimp only [endList]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g3 ht_g5 (by decide), htag ht_g3 ht_g4 (by decide),
        htag ht_g3 ht_g7 (by decide), htag ht_g3 ht_g8 (by decide), h1_6,
        htag ht_g3 ht_g6 (by decide), htag ht_g3 ht_g8 (by decide),
        htag ht_g3 ht_g7 (by decide), htag ht_g3 ht_g6 (by decide),
        htag ht_g3 ht_g5 (by decide), htag ht_g3 ht_g7 (by decide)⟩
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g5 ht_g4 (by decide), htag ht_g5 ht_g7 (by decide),
        htag ht_g5 ht_g8 (by decide), htag ht_g5 ht_g2 (by decide),
        htag ht_g5 ht_g6 (by decide), htag ht_g5 ht_g8 (by decide),
        htag ht_g5 ht_g7 (by decide), htag ht_g5 ht_g6 (by decide),
        h2_11, htag ht_g5 ht_g7 (by decide)⟩
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g4 ht_g7 (by decide), h3_5, htag ht_g4 ht_g2 (by decide),
        htag ht_g4 ht_g6 (by decide), h3_8, htag ht_g4 ht_g7 (by decide),
        htag ht_g4 ht_g6 (by decide), htag ht_g4 ht_g5 (by decide),
        htag ht_g4 ht_g7 (by decide)⟩
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g7 ht_g8 (by decide), htag ht_g7 ht_g2 (by decide),
        htag ht_g7 ht_g6 (by decide), htag ht_g7 ht_g8 (by decide),
        h4_9, htag ht_g7 ht_g6 (by decide), htag ht_g7 ht_g5 (by decide), h4_12⟩
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g8 ht_g2 (by decide), htag ht_g8 ht_g6 (by decide), h5_8,
        htag ht_g8 ht_g7 (by decide), htag ht_g8 ht_g6 (by decide),
        htag ht_g8 ht_g5 (by decide), htag ht_g8 ht_g7 (by decide)⟩
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g2 ht_g6 (by decide), htag ht_g2 ht_g8 (by decide),
        htag ht_g2 ht_g7 (by decide), htag ht_g2 ht_g6 (by decide),
        htag ht_g2 ht_g5 (by decide), htag ht_g2 ht_g7 (by decide)⟩
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g6 ht_g8 (by decide), htag ht_g6 ht_g7 (by decide),
        h7_10, htag ht_g6 ht_g5 (by decide), htag ht_g6 ht_g7 (by decide)⟩
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g8 ht_g7 (by decide), htag ht_g8 ht_g6 (by decide),
        htag ht_g8 ht_g5 (by decide), htag ht_g8 ht_g7 (by decide)⟩
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g7 ht_g6 (by decide), htag ht_g7 ht_g5 (by decide), h9_12⟩
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨htag ht_g6 ht_g5 (by decide), htag ht_g6 ht_g7 (by decide)⟩
    rw [List.nodup_cons]
    exact ⟨fun h ↦ htag ht_g5 ht_g7 (by decide) (List.mem_singleton.mp h),
      List.nodup_singleton _⟩
  -- Execute the 6 protected router calls
  let L1 := [E3, E4, E5, E6, E7, E8, E9, E10, E11, E12]
  let L2 := [E5, E6, E7, E8, E9, E10, E11, E12]
  let L3 := [E7, E8, E9, E10, E11, E12]
  let L4 := [E9, E10, E11, E12]
  let L5 := [E11, E12]
  let L6 : List (G × G) := []
  have hlen_loc : sw_loc.length ≤ 10 := by simp [sw_loc, s_c0, s_cw, s_c1, s_cv]
  obtain ⟨hP1_c, hE1_p1, hE2_p1⟩ := nodup_pair_sdiff_fut (pre := []) (suf := L1) hend_nodup le_rfl
  obtain ⟨sw₁, hlen₁, hsub01, hsub1L, hav₁, hfut₁, hpres₁, hrm₁⟩ :=
    hrouter sw_loc (by omega) hloc_sub hloc_av L1.toFinset hP1_c
      (fun rc hrc ↦ hend_not_loc rc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_toFinset.mp hrc))))
      (fun h ↦ hg5_ne (by simp [h])) hg3_br hg5_br huh_bs huc_bs he1_r he2_r
      (hend_not_loc E1 (by simp [endList])) (hend_not_loc E2 (by simp [endList])) hE1_p1 hE2_p1
  obtain ⟨hP2_c, hE3_p2, hE4_p2⟩ := nodup_pair_sdiff_fut (pre := [E1, E2]) (suf := L2)
    hend_nodup (by simp [L2])
  obtain ⟨sw₂, hlen₂, hsub12, hsub2L, hav₂, hfut₂, hpres₂, hrm₂⟩ :=
    hrouter sw₁ (by omega) hsub1L hav₁ L2.toFinset hP2_c
      (fun rc hrc ↦ hfut₁ rc (List.mem_toFinset.mpr (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp hrc)))))
      (fun h ↦ hg7_ne (by simp [h])) hg4_br hg7_br hug_bs hue_bs he3_r he4_r
      (hfut₁ E3 (by simp [L1])) (hfut₁ E4 (by simp [L1])) hE3_p2 hE4_p2
  obtain ⟨hP3_c, hE5_p3, hE6_p3⟩ := nodup_pair_sdiff_fut (pre := [E1, E2, E3, E4]) (suf := L3)
    hend_nodup (by simp [L3])
  obtain ⟨sw₃, hlen₃, hsub23, hsub3L, hav₃, hfut₃, hpres₃, hrm₃⟩ :=
    hrouter sw₂ (by omega) hsub2L hav₂ L3.toFinset hP3_c
      (fun rc hrc ↦ hfut₂ rc (List.mem_toFinset.mpr (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp hrc)))))
      (fun h ↦ hg8_ne (by simp [h])) hg8_br hg2_br hua_bs huf_bs he5_r he6_r
      (hfut₂ E5 (by simp [L2])) (hfut₂ E6 (by simp [L2])) hE5_p3 hE6_p3
  obtain ⟨hP4_c, hE7_p4, hE8_p4⟩ := nodup_pair_sdiff_fut (pre := [E1, E2, E3, E4, E5, E6])
    (suf := L4) hend_nodup (by simp [L4])
  obtain ⟨sw₄, hlen₄, hsub34, hsub4L, hav₄, hfut₄, hpres₄, hrm₄⟩ :=
    hrouter sw₃ (by omega) hsub3L hav₃ L4.toFinset hP4_c
      (fun rc hrc ↦ hfut₃ rc (List.mem_toFinset.mpr (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp hrc)))))
      (fun h ↦ hg6_ne (by simp [h])) hg6_br hg8_br hub_bs huf_bs he7_r he8_r
      (hfut₃ E7 (by simp [L3])) (hfut₃ E8 (by simp [L3])) hE7_p4 hE8_p4
  obtain ⟨hP5_c, hE9_p5, hE10_p5⟩ := nodup_pair_sdiff_fut
    (pre := [E1, E2, E3, E4, E5, E6, E7, E8]) (suf := L5) hend_nodup (by simp [L5])
  obtain ⟨sw₅, hlen₅, hsub45, hsub5L, hav₅, hfut₅, hpres₅, hrm₅⟩ :=
    hrouter sw₄ (by omega) hsub4L hav₄ L5.toFinset hP5_c
      (fun rc hrc ↦ hfut₄ rc (List.mem_toFinset.mpr (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp hrc)))))
      (fun h ↦ hg7_ne (by simp [h])) hg7_br hg6_br hug_bs huf_bs he9_r he10_r
      (hfut₄ E9 (by simp [L4])) (hfut₄ E10 (by simp [L4])) hE9_p5 hE10_p5
  obtain ⟨hP6_c, hE11_p6, hE12_p6⟩ := nodup_pair_sdiff_fut
    (pre := [E1, E2, E3, E4, E5, E6, E7, E8, E9, E10]) (suf := L6) hend_nodup (by simp [L6])
  obtain ⟨sw₆, hlen₆, hsub56, hsub6L, hav₆, _, hpres₆, hrm₆⟩ :=
    hrouter sw₅ (by omega) hsub5L hav₅ L6.toFinset hP6_c
      (fun _ h ↦ (List.not_mem_nil (List.mem_toFinset.mp h)).elim)
      (fun h ↦ hg7_ne (by simp [h.symm])) hg5_br hg7_br huh_bs huf_bs he11_r he12_r
      (hfut₅ E11 (by simp [L5])) (hfut₅ E12 (by simp [L5])) hE11_p6 hE12_p6
  have hr0c0_mem1 : (r0, c0) ∈ colSwapCells sw₁ := hsub01 hloc_r0c0
  have hr0c0_mem2 : (r0, c0) ∈ colSwapCells sw₂ := hsub12 hr0c0_mem1
  have hr0c0_mem3 : (r0, c0) ∈ colSwapCells sw₃ := hsub23 hr0c0_mem2
  have hr0c0_mem4 : (r0, c0) ∈ colSwapCells sw₄ := hsub34 hr0c0_mem3
  have hr0c0_mem5 : (r0, c0) ∈ colSwapCells sw₅ := hsub45 hr0c0_mem4
  have hr0c0_mem6 : (r0, c0) ∈ colSwapCells sw₆ := hsub56 hr0c0_mem5
  have hval_6 : applyColSwaps L sw₆ r0 c0 = v0 :=
    (hpres₆ _ hr0c0_mem5).trans ((hpres₅ _ hr0c0_mem4).trans ((hpres₄ _ hr0c0_mem3).trans
      ((hpres₃ _ hr0c0_mem2).trans ((hpres₂ _ hr0c0_mem1).trans
        ((hpres₁ _ hloc_r0c0).trans hloc_val0)))))
  refine ⟨sw₆, by rw [singleCellSwapBound]; omega, hr0c0_mem6, hsub6L, hval_6, hav₆, fun r ↦ ?_⟩
  -- Stepwise cancellation of `rowMultiset` across Calls 1..6
  have c1 : rowMultiset (applyColSwaps L sw₁) r + rowInd r8 r (Sum.inl u_b) +
      rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
      rowInd r4 r (Sum.inl u_e) + rowInd r6 r (Sum.inl u_g) =
      rowMultiset L r + rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
      rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_e) + rowInd r4 r (Sum.inl u_g) +
      rowInd r6 r (Sum.inl u_b) := by
    apply add_right_cancel (b := rowInd r3 r (Sum.inl u_h) + rowInd r5 r (Sum.inl u_c) +
      rowInd r3 r (Sum.inl u_c))
    calc rowMultiset (applyColSwaps L sw₁) r + rowInd r8 r (Sum.inl u_b) +
            rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
            rowInd r4 r (Sum.inl u_e) + rowInd r6 r (Sum.inl u_g) +
            (rowInd r3 r (Sum.inl u_h) + rowInd r5 r (Sum.inl u_c) + rowInd r3 r (Sum.inl u_c))
        = (rowMultiset (applyColSwaps L sw₁) r + rowInd r3 r (Sum.inl u_h) +
            rowInd r5 r (Sum.inl u_c)) + rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) +
            rowInd r5 r (Sum.inl u_f) + rowInd r3 r (Sum.inl u_c) + rowInd r7 r (Sum.inl u_h) +
            rowInd r4 r (Sum.inl u_e) + rowInd r6 r (Sum.inl u_g) := by abel
      _ = (rowMultiset (applyColSwaps L sw_loc) r + rowInd r3 r (Sum.inl u_c) +
            rowInd r5 r (Sum.inl u_h)) + rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) +
            rowInd r5 r (Sum.inl u_f) + rowInd r3 r (Sum.inl u_c) + rowInd r7 r (Sum.inl u_h) +
            rowInd r4 r (Sum.inl u_e) + rowInd r6 r (Sum.inl u_g) := by rw [hrm₁ r]
      _ = (rowMultiset (applyColSwaps L sw_loc) r + rowInd r8 r (Sum.inl u_b) +
            rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r3 r (Sum.inl u_c) +
            rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e) + rowInd r6 r (Sum.inl u_g)) +
            rowInd r3 r (Sum.inl u_c) + rowInd r5 r (Sum.inl u_h) := by abel
      _ = (rowMultiset L r + rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
            rowInd r5 r (Sum.inl u_c) + rowInd r3 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_e) +
            rowInd r4 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b)) +
            rowInd r3 r (Sum.inl u_c) + rowInd r5 r (Sum.inl u_h) := by rw [hrm_loc r]
      _ = rowMultiset L r + rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
            rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_e) + rowInd r4 r (Sum.inl u_g) +
            rowInd r6 r (Sum.inl u_b) +
            (rowInd r3 r (Sum.inl u_h) + rowInd r5 r (Sum.inl u_c) +
              rowInd r3 r (Sum.inl u_c)) := by
          abel
  have c2 : rowMultiset (applyColSwaps L sw₂) r + rowInd r8 r (Sum.inl u_b) +
      rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
      rowInd r6 r (Sum.inl u_g) =
      rowMultiset L r + rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
      rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b) := by
    apply add_right_cancel (b := rowInd r4 r (Sum.inl u_g) + rowInd r7 r (Sum.inl u_e) +
      rowInd r4 r (Sum.inl u_e))
    calc rowMultiset (applyColSwaps L sw₂) r + rowInd r8 r (Sum.inl u_b) +
            rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
            rowInd r6 r (Sum.inl u_g) +
            (rowInd r4 r (Sum.inl u_g) + rowInd r7 r (Sum.inl u_e) + rowInd r4 r (Sum.inl u_e))
        = (rowMultiset (applyColSwaps L sw₂) r + rowInd r4 r (Sum.inl u_g) +
            rowInd r7 r (Sum.inl u_e)) + rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) +
            rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e) +
            rowInd r6 r (Sum.inl u_g) := by abel
      _ = (rowMultiset (applyColSwaps L sw₁) r + rowInd r4 r (Sum.inl u_e) +
            rowInd r7 r (Sum.inl u_g)) + rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) +
            rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) + rowInd r4 r (Sum.inl u_e) +
            rowInd r6 r (Sum.inl u_g) := by rw [hrm₂ r]
      _ = (rowMultiset (applyColSwaps L sw₁) r + rowInd r8 r (Sum.inl u_b) +
            rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
            rowInd r4 r (Sum.inl u_e) + rowInd r6 r (Sum.inl u_g)) +
            rowInd r4 r (Sum.inl u_e) + rowInd r7 r (Sum.inl u_g) := by abel
      _ = (rowMultiset L r + rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
            rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_e) + rowInd r4 r (Sum.inl u_g) +
            rowInd r6 r (Sum.inl u_b)) +
            rowInd r4 r (Sum.inl u_e) + rowInd r7 r (Sum.inl u_g) := by rw [c1]
      _ = rowMultiset L r + rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
            rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b) +
            (rowInd r4 r (Sum.inl u_g) + rowInd r7 r (Sum.inl u_e) +
              rowInd r4 r (Sum.inl u_e)) := by
          abel
  have c3 : rowMultiset (applyColSwaps L sw₃) r + rowInd r8 r (Sum.inl u_b) +
      rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) + rowInd r6 r (Sum.inl u_g) =
      rowMultiset L r + rowInd r8 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_h) +
      rowInd r7 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b) := by
    apply add_right_cancel (b := rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
      rowInd r2 r (Sum.inl u_a))
    calc rowMultiset (applyColSwaps L sw₃) r + rowInd r8 r (Sum.inl u_b) +
            rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) + rowInd r6 r (Sum.inl u_g) +
            (rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) + rowInd r2 r (Sum.inl u_a))
        = (rowMultiset (applyColSwaps L sw₃) r + rowInd r8 r (Sum.inl u_a) +
            rowInd r2 r (Sum.inl u_f)) + rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) +
            rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
            rowInd r6 r (Sum.inl u_g) := by abel
      _ = (rowMultiset (applyColSwaps L sw₂) r + rowInd r8 r (Sum.inl u_f) +
            rowInd r2 r (Sum.inl u_a)) + rowInd r8 r (Sum.inl u_b) + rowInd r2 r (Sum.inl u_a) +
            rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
            rowInd r6 r (Sum.inl u_g) := by rw [hrm₃ r]
      _ = (rowMultiset (applyColSwaps L sw₂) r + rowInd r8 r (Sum.inl u_b) +
            rowInd r2 r (Sum.inl u_a) + rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
            rowInd r6 r (Sum.inl u_g)) + rowInd r8 r (Sum.inl u_f) +
            rowInd r2 r (Sum.inl u_a) := by abel
      _ = (rowMultiset L r + rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
            rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b)) +
            rowInd r8 r (Sum.inl u_f) + rowInd r2 r (Sum.inl u_a) := by rw [c2]
      _ = rowMultiset L r + rowInd r8 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_h) +
            rowInd r7 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b) +
            (rowInd r8 r (Sum.inl u_a) + rowInd r2 r (Sum.inl u_f) +
              rowInd r2 r (Sum.inl u_a)) := by
          abel
  have c4 : rowMultiset (applyColSwaps L sw₄) r + rowInd r5 r (Sum.inl u_f) +
      rowInd r7 r (Sum.inl u_h) + rowInd r6 r (Sum.inl u_g) =
      rowMultiset L r + rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_g) +
      rowInd r6 r (Sum.inl u_f) := by
    apply add_right_cancel (b := rowInd r6 r (Sum.inl u_b) + rowInd r8 r (Sum.inl u_f) +
      rowInd r8 r (Sum.inl u_b))
    calc rowMultiset (applyColSwaps L sw₄) r + rowInd r5 r (Sum.inl u_f) +
            rowInd r7 r (Sum.inl u_h) + rowInd r6 r (Sum.inl u_g) +
            (rowInd r6 r (Sum.inl u_b) + rowInd r8 r (Sum.inl u_f) + rowInd r8 r (Sum.inl u_b))
        = (rowMultiset (applyColSwaps L sw₄) r + rowInd r6 r (Sum.inl u_b) +
            rowInd r8 r (Sum.inl u_f)) + rowInd r8 r (Sum.inl u_b) + rowInd r5 r (Sum.inl u_f) +
            rowInd r7 r (Sum.inl u_h) + rowInd r6 r (Sum.inl u_g) := by abel
      _ = (rowMultiset (applyColSwaps L sw₃) r + rowInd r6 r (Sum.inl u_f) +
            rowInd r8 r (Sum.inl u_b)) + rowInd r8 r (Sum.inl u_b) + rowInd r5 r (Sum.inl u_f) +
            rowInd r7 r (Sum.inl u_h) + rowInd r6 r (Sum.inl u_g) := by rw [hrm₄ r]
      _ = (rowMultiset (applyColSwaps L sw₃) r + rowInd r8 r (Sum.inl u_b) +
            rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) + rowInd r6 r (Sum.inl u_g)) +
            rowInd r6 r (Sum.inl u_f) + rowInd r8 r (Sum.inl u_b) := by abel
      _ = (rowMultiset L r + rowInd r8 r (Sum.inl u_f) + rowInd r5 r (Sum.inl u_h) +
            rowInd r7 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_b)) +
            rowInd r6 r (Sum.inl u_f) + rowInd r8 r (Sum.inl u_b) := by rw [c3]
      _ = rowMultiset L r + rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_g) +
            rowInd r6 r (Sum.inl u_f) +
            (rowInd r6 r (Sum.inl u_b) + rowInd r8 r (Sum.inl u_f) +
              rowInd r8 r (Sum.inl u_b)) := by
          abel
  have c5 : rowMultiset (applyColSwaps L sw₅) r + rowInd r5 r (Sum.inl u_f) +
      rowInd r7 r (Sum.inl u_h) =
      rowMultiset L r + rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_f) := by
    apply add_right_cancel (b := rowInd r7 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_f) +
      rowInd r6 r (Sum.inl u_g))
    calc rowMultiset (applyColSwaps L sw₅) r + rowInd r5 r (Sum.inl u_f) +
            rowInd r7 r (Sum.inl u_h) +
            (rowInd r7 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_f) + rowInd r6 r (Sum.inl u_g))
        = (rowMultiset (applyColSwaps L sw₅) r + rowInd r7 r (Sum.inl u_g) +
            rowInd r6 r (Sum.inl u_f)) + rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
            rowInd r6 r (Sum.inl u_g) := by abel
      _ = (rowMultiset (applyColSwaps L sw₄) r + rowInd r7 r (Sum.inl u_f) +
            rowInd r6 r (Sum.inl u_g)) + rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) +
            rowInd r6 r (Sum.inl u_g) := by rw [hrm₅ r]
      _ = (rowMultiset (applyColSwaps L sw₄) r + rowInd r5 r (Sum.inl u_f) +
            rowInd r7 r (Sum.inl u_h) + rowInd r6 r (Sum.inl u_g)) +
            rowInd r7 r (Sum.inl u_f) + rowInd r6 r (Sum.inl u_g) := by abel
      _ = (rowMultiset L r + rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_g) +
            rowInd r6 r (Sum.inl u_f)) +
            rowInd r7 r (Sum.inl u_f) + rowInd r6 r (Sum.inl u_g) := by rw [c4]
      _ = rowMultiset L r + rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_f) +
            (rowInd r7 r (Sum.inl u_g) + rowInd r6 r (Sum.inl u_f) +
              rowInd r6 r (Sum.inl u_g)) := by
          abel
  apply add_right_cancel (b := rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_f))
  calc rowMultiset (applyColSwaps L sw₆) r +
          (rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_f))
      = rowMultiset (applyColSwaps L sw₆) r +
          rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_f) := by abel
    _ = rowMultiset (applyColSwaps L sw₅) r +
          rowInd r5 r (Sum.inl u_f) + rowInd r7 r (Sum.inl u_h) := hrm₆ r
    _ = rowMultiset L r +
          rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_f) := c5
    _ = rowMultiset L r +
          (rowInd r5 r (Sum.inl u_h) + rowInd r7 r (Sum.inl u_f)) := by abel

end SingleCellRepair

end PaperLib.LatinSquare
