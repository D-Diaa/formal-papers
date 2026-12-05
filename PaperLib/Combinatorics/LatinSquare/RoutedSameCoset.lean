module

public import PaperLib.Combinatorics.LatinSquare.Avoidance
public import PaperLib.Combinatorics.LatinSquare.ColumnSwapTrade

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Slice Load Invariants and Intra-Coset Same-Symbol Routing

This module establishes the excluded-cell slice invariants and `GF(2)^D` fiber pullback combinators
on `G = ZMod m × (Fin D → ZMod 2)`, together with the first routing layer (`r_a.1 = r_b.1`,
`a.1 = b.1`) of the prolonged column-swap router:

1. **Excluded-set line/transversal load bounds and `GF(2)^D` fiber combinators
   (`LatinSquare.exclBadRows`, `LatinSquare.exclBadCols`, `LatinSquare.exclBadSyms`,
   `LatinSquare.IsGoodExclSlice`, `LatinSquare.colSwapCellsG`)**: when `exclG.card ≤ B * B` and
   `0 < B`, at most `B` rows, `B` columns, and `B` additive symbol transversals `{(r, s - r)}` meet
   `exclG` in `B` or more cells; sequential swaps increment `B` additively by `2 * sw.length`.
2. **Same-coset fiber routing (`LatinSquare.exists_routed_sameRowSameSym`)**: when `11 ≤ D`,
   `r_a.1 = r_b.1`, `a.1 = b.1`, and `r_a ≠ r_b`, Markov-coupled pairs of `5`-cell XOR gadgets
   exchange `a` and `b` between `r_a` and `r_b` in at most `24` column swaps while avoiding `A`,
   `exclG`, and the prolongation transversal shifts `S_snd`.

## Main declarations

- `LatinSquare.exclBadRows`, `LatinSquare.exclBadCols`, `LatinSquare.exclBadSyms`,
  `LatinSquare.IsGoodExclSlice`, `LatinSquare.isGoodExclSlice_of_card_le`,
  `LatinSquare.IsGoodExclSlice.union_right`, `LatinSquare.colSwapCellsG`,
  `LatinSquare.card_colSwapCellsG_le`, `LatinSquare.clean_after_applyColSwaps`.
- `LatinSquare.card_heavy_fst_mul_le`, `LatinSquare.injective_diag_sub_ortho`,
  `LatinSquare.card_pullback_fiber_le`, `LatinSquare.card_pullback_exclG_le`: Markov product fiber
  bounds, orthomorphism diagonal injectivity, and `GF(2)^D` fiber pullback combinators.
- `LatinSquare.exists_routed_sameRowSameSym`: intra-coset same-symbol-coset router (`≤ 24` swaps).
-/

public section

namespace LatinSquare

/-! ### Excluded-cell slice invariants and `GF(2)^D` fiber counting combinators -/

section ExclSlicesAndFibers

private lemma sum_card_fiber_eq {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [DecidableRel P] :
    (∑ a : α, (Finset.univ.filter (P a)).card) =
      (Finset.univ.filter (fun ab : α × β ↦ P ab.1 ab.2)).card := by
  classical
  have heq : Finset.univ.filter (fun ab : α × β ↦ P ab.1 ab.2) =
      Finset.univ.biUnion (fun a : α ↦ (Finset.univ.filter (P a)).image (fun b ↦ (a, b))) := by
    ext ⟨a, b⟩
    simp
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦
      (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
  · intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun ab h₁ h₂ ↦ hne ?_
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, heq'⟩
    exact (Prod.mk.inj heq').1.symm

private lemma card_filter_equiv_local {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a ↦ P (e a))).card = (Finset.univ.filter P).card :=
  Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩)

/-- Rows `r : G` containing at least `B` cells of `exclG`. -/
@[expose]
def exclBadRows {G : Type*} [Fintype G] [DecidableEq G] (B : ℕ) (exclG : Finset (G × G)) :
    Finset G :=
  Finset.univ.filter (fun r : G ↦ B ≤ (Finset.univ.filter (fun c : G ↦ (r, c) ∈ exclG)).card)

/-- Columns `c : G` containing at least `B` cells of `exclG`. -/
@[expose]
def exclBadCols {G : Type*} [Fintype G] [DecidableEq G] (B : ℕ) (exclG : Finset (G × G)) :
    Finset G :=
  Finset.univ.filter (fun c : G ↦ B ≤ (Finset.univ.filter (fun r : G ↦ (r, c) ∈ exclG)).card)

/-- Symbols `s : G` whose additive transversal `{(r, s - r)}` contains at least `B` cells of
`exclG`. -/
@[expose]
def exclBadSyms {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (B : ℕ) (exclG : Finset (G × G)) : Finset G :=
  Finset.univ.filter (fun s : G ↦ B ≤ (Finset.univ.filter (fun r : G ↦ (r, s - r) ∈ exclG)).card)

/-- Joint `B`-boundedness of row, column, and additive-symbol-transversal slices of `exclG` outside
`(badRows, badCols, badSyms)`. -/
@[expose]
def IsGoodExclSlice {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (B : ℕ) (exclG : Finset (G × G)) (badRows badCols badSyms : Finset G) : Prop :=
  badRows.card ≤ B ∧ badCols.card ≤ B ∧ badSyms.card ≤ B ∧
  (∀ r, r ∉ badRows → (Finset.univ.filter (fun c ↦ (r, c) ∈ exclG)).card ≤ B) ∧
  (∀ c, c ∉ badCols → (Finset.univ.filter (fun r ↦ (r, c) ∈ exclG)).card ≤ B) ∧
  ∀ s, s ∉ badSyms → (Finset.univ.filter (fun r ↦ (r, s - r) ∈ exclG)).card ≤ B

/-- Definitional unfolding of `LatinSquare.IsGoodExclSlice`. -/
lemma isGoodExclSlice_def {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (B : ℕ) (exclG : Finset (G × G)) (badRows badCols badSyms : Finset G) :
    IsGoodExclSlice B exclG badRows badCols badSyms =
      (badRows.card ≤ B ∧ badCols.card ≤ B ∧ badSyms.card ≤ B ∧
        (∀ r, r ∉ badRows → (Finset.univ.filter (fun c ↦ (r, c) ∈ exclG)).card ≤ B) ∧
        (∀ c, c ∉ badCols → (Finset.univ.filter (fun r ↦ (r, c) ∈ exclG)).card ≤ B) ∧
        ∀ s, s ∉ badSyms → (Finset.univ.filter (fun r ↦ (r, s - r) ∈ exclG)).card ≤ B) := rfl

/-- Markov bound on `exclBadRows` when `0 < B` and `exclG.card ≤ B * B`. -/
theorem card_exclBadRows_le {G : Type*} [Fintype G] [DecidableEq G]
    {B : ℕ} {exclG : Finset (G × G)} (hB : 0 < B) (hcard : exclG.card ≤ B * B) :
    (exclBadRows B exclG).card ≤ B := by
  have hmul : (exclBadRows B exclG).card * B ≤ exclG.card := by
    calc (exclBadRows B exclG).card * B
        = ∑ _r ∈ exclBadRows B exclG, B := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ exclBadRows B exclG,
            (Finset.univ.filter (fun c : G ↦ (r, c) ∈ exclG)).card :=
          Finset.sum_le_sum fun r hr ↦ (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : G, (Finset.univ.filter (fun c : G ↦ (r, c) ∈ exclG)).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = exclG.card := by
          rw [sum_card_fiber_eq]
          congr 1; ext ⟨r, c⟩; simp
  exact Nat.le_of_mul_le_mul_right (hmul.trans hcard) hB

/-- Markov bound on `exclBadCols` when `0 < B` and `exclG.card ≤ B * B`. -/
theorem card_exclBadCols_le {G : Type*} [Fintype G] [DecidableEq G]
    {B : ℕ} {exclG : Finset (G × G)} (hB : 0 < B) (hcard : exclG.card ≤ B * B) :
    (exclBadCols B exclG).card ≤ B := by
  have hmul : (exclBadCols B exclG).card * B ≤ exclG.card := by
    calc (exclBadCols B exclG).card * B
        = ∑ _c ∈ exclBadCols B exclG, B := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ exclBadCols B exclG,
            (Finset.univ.filter (fun r : G ↦ (r, c) ∈ exclG)).card :=
          Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2
      _ ≤ ∑ c : G, (Finset.univ.filter (fun r : G ↦ (r, c) ∈ exclG)).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = exclG.card := by
          rw [sum_card_fiber_eq]
          exact (card_filter_equiv_local (Equiv.prodComm G G) (fun rc ↦ rc ∈ exclG)).trans
            (by congr 1; ext ⟨r, c⟩; simp)
  exact Nat.le_of_mul_le_mul_right (hmul.trans hcard) hB

/-- Markov bound on `exclBadSyms` when `0 < B` and `exclG.card ≤ B * B`. -/
theorem card_exclBadSyms_le {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {B : ℕ} {exclG : Finset (G × G)} (hB : 0 < B) (hcard : exclG.card ≤ B * B) :
    (exclBadSyms B exclG).card ≤ B := by
  let e : G × G ≃ G × G :=
    { toFun := fun sr ↦ (sr.2, sr.1 - sr.2)
      invFun := fun rc ↦ (rc.1 + rc.2, rc.1)
      left_inv := fun ⟨s, r⟩ ↦ Prod.ext (add_sub_cancel r s) rfl
      right_inv := fun ⟨r, c⟩ ↦ Prod.ext rfl (add_sub_cancel_left r c) }
  have hmul : (exclBadSyms B exclG).card * B ≤ exclG.card := by
    calc (exclBadSyms B exclG).card * B
        = ∑ _s ∈ exclBadSyms B exclG, B := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ exclBadSyms B exclG,
            (Finset.univ.filter (fun r : G ↦ (r, s - r) ∈ exclG)).card :=
          Finset.sum_le_sum fun s hs ↦ (Finset.mem_filter.mp hs).2
      _ ≤ ∑ s : G, (Finset.univ.filter (fun r : G ↦ (r, s - r) ∈ exclG)).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = exclG.card := by
          rw [sum_card_fiber_eq]
          exact (card_filter_equiv_local e (fun rc ↦ rc ∈ exclG)).trans
            (by congr 1; ext ⟨r, c⟩; simp)
  exact Nat.le_of_mul_le_mul_right (hmul.trans hcard) hB

/-- Whenever `0 < B` and `exclG.card ≤ B * B`, `(exclBadRows, exclBadCols, exclBadSyms)` satisfies
`IsGoodExclSlice B exclG`. -/
theorem isGoodExclSlice_of_card_le {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {B : ℕ} {exclG : Finset (G × G)} (hB : 0 < B) (hcard : exclG.card ≤ B * B) :
    IsGoodExclSlice B exclG (exclBadRows B exclG) (exclBadCols B exclG) (exclBadSyms B exclG) := by
  refine ⟨card_exclBadRows_le hB hcard, card_exclBadCols_le hB hcard,
    card_exclBadSyms_le hB hcard, fun r hr ↦ ?_, fun c hc ↦ ?_, fun s hs ↦ ?_⟩
  · exact Nat.le_of_lt (Nat.lt_of_not_ge fun g ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, g⟩))
  · exact Nat.le_of_lt (Nat.lt_of_not_ge fun g ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, g⟩))
  · exact Nat.le_of_lt (Nat.lt_of_not_ge fun g ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, g⟩))

/-- Monotonicity of `IsGoodExclSlice` in the bound `B`. -/
theorem IsGoodExclSlice.mono {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {B₁ B₂ : ℕ} {exclG : Finset (G × G)} {badRows badCols badSyms : Finset G}
    (h : IsGoodExclSlice B₁ exclG badRows badCols badSyms) (hle : B₁ ≤ B₂) :
    IsGoodExclSlice B₂ exclG badRows badCols badSyms :=
  ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.1.trans hle,
   fun r hr ↦ (h.2.2.2.1 r hr).trans hle,
   fun c hc ↦ (h.2.2.2.2.1 c hc).trans hle,
   fun s hs ↦ (h.2.2.2.2.2 s hs).trans hle⟩

/-- Enlarging `exclG` by `extra` preserves `(badRows, badCols, badSyms)` while incrementing `B` by
`extra.card`. -/
theorem IsGoodExclSlice.union_right {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {B : ℕ} {exclG : Finset (G × G)} {badRows badCols badSyms : Finset G}
    (h : IsGoodExclSlice B exclG badRows badCols badSyms) (extra : Finset (G × G)) :
    IsGoodExclSlice (B + extra.card) (exclG ∪ extra) badRows badCols badSyms := by
  have fib_le : ∀ {f : G → G × G}, Function.Injective f →
      (Finset.univ.filter (fun x ↦ f x ∈ exclG)).card ≤ B →
      (Finset.univ.filter (fun x ↦ f x ∈ exclG ∪ extra)).card ≤ B + extra.card := by
    intro f hf hB
    have hsub : Finset.univ.filter (fun x ↦ f x ∈ exclG ∪ extra) ⊆
        Finset.univ.filter (fun x ↦ f x ∈ exclG) ∪ Finset.univ.filter (fun x ↦ f x ∈ extra) :=
      fun x hx ↦ (Finset.mem_union.mp (Finset.mem_filter.mp hx).2).elim
        (fun h₁ ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h₁⟩))
        (fun h₂ ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h₂⟩))
    have hex : (Finset.univ.filter (fun x ↦ f x ∈ extra)).card ≤ extra.card :=
      Finset.card_le_card_of_injOn f (fun _ hx ↦ (Finset.mem_filter.mp hx).2) fun _ _ _ _ e ↦ hf e
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hB hex))
  exact ⟨h.1.trans (Nat.le_add_right _ _), h.2.1.trans (Nat.le_add_right _ _),
    h.2.2.1.trans (Nat.le_add_right _ _),
    fun r hr ↦ fib_le (fun _ _ e ↦ (Prod.mk.inj e).2) (h.2.2.2.1 r hr),
    fun c hc ↦ fib_le (fun _ _ e ↦ (Prod.mk.inj e).1) (h.2.2.2.2.1 c hc),
    fun s hs ↦ fib_le (fun _ _ e ↦ (Prod.mk.inj e).1) (h.2.2.2.2.2 s hs)⟩

/-- Preimage of `colSwapCells sw` inside `G × G` under `(r, c) ↦ (Sum.inl r, Sum.inl c)`. -/
@[expose]
def colSwapCellsG {G : Type*} [Fintype G] [DecidableEq G] {t : ℕ}
    (sw : List ((G ⊕ Fin t) × (G ⊕ Fin t) × (G ⊕ Fin t))) : Finset (G × G) :=
  Finset.univ.filter (fun rc : G × G ↦ (Sum.inl rc.1, Sum.inl rc.2) ∈ colSwapCells sw)

/-- Membership criterion for `LatinSquare.colSwapCellsG`. -/
@[simp]
lemma mem_colSwapCellsG_iff {G : Type*} [Fintype G] [DecidableEq G] {t : ℕ}
    (sw : List ((G ⊕ Fin t) × (G ⊕ Fin t) × (G ⊕ Fin t))) (rc : G × G) :
    rc ∈ colSwapCellsG sw ↔ (Sum.inl rc.1, Sum.inl rc.2) ∈ colSwapCells sw := by
  simp [colSwapCellsG]

/-- `(colSwapCellsG sw).card ≤ 2 * sw.length`. -/
theorem card_colSwapCellsG_le {G : Type*} [Fintype G] [DecidableEq G] {t : ℕ}
    (sw : List ((G ⊕ Fin t) × (G ⊕ Fin t) × (G ⊕ Fin t))) :
    (colSwapCellsG sw).card ≤ 2 * sw.length := by
  have hinj : (colSwapCellsG sw).card ≤ (colSwapCells sw).card :=
    Finset.card_le_card_of_injOn (fun rc : G × G ↦ (Sum.inl rc.1, Sum.inl rc.2))
      (fun rc hrc ↦ (Finset.mem_filter.mp hrc).2)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦
        Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2))
  exact hinj.trans (card_colSwapCells_le sw)

/-- Clean-cell interface preservation after applying `sw` and adjoining `colSwapCellsG sw` to
`exclG`. -/
theorem clean_after_applyColSwaps {G : Type*} [Fintype G] [DecidableEq G] [Add G] {t : ℕ}
    {V : Type*} [Sub V] {φ₂ : V → V} {S_snd : Finset V} {proj : G → V}
    {M : (G ⊕ Fin t) → (G ⊕ Fin t) → (G ⊕ Fin t)}
    {allowed : Finset ((G ⊕ Fin t) × (G ⊕ Fin t))}
    {exclG : Finset (G × G)}
    (hclean : ∀ r c : G, (r, c) ∉ exclG → proj c - φ₂ (proj r) ∉ S_snd →
      IsCleanAddCell M allowed r c)
    (sw : List ((G ⊕ Fin t) × (G ⊕ Fin t) × (G ⊕ Fin t))) :
    ∀ r c : G, (r, c) ∉ exclG ∪ colSwapCellsG sw → proj c - φ₂ (proj r) ∉ S_snd →
      IsCleanAddCell (applyColSwaps M sw) (allowed \ colSwapCells sw) r c := by
  intro r c hnot hsnd
  have hnot_ex : (r, c) ∉ exclG := fun h ↦ hnot (Finset.mem_union_left _ h)
  have hnot_sw : (Sum.inl r, Sum.inl c) ∉ colSwapCells sw := fun h ↦
    hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact (hclean r c hnot_ex hsnd).of_applyColSwaps sw hnot_sw

/-- Markov product fiber bound: if at least `K` first coordinates `y : V` each satisfy `Bad y x`
for at least `T` second coordinates `x : W`, then `K * T` does not exceed the total number of bad
pairs in `V × W`. -/
theorem card_heavy_fst_mul_le {V W : Type*} [Fintype V] [Fintype W]
    (Bad : V → W → Prop) [DecidableRel Bad] (T : ℕ) :
    (Finset.univ.filter (fun y : V ↦ T ≤ (Finset.univ.filter (Bad y)).card)).card * T ≤
      (Finset.univ.filter (fun yx : V × W ↦ Bad yx.1 yx.2)).card := by
  classical
  let heavy := Finset.univ.filter (fun y : V ↦ T ≤ (Finset.univ.filter (Bad y)).card)
  calc heavy.card * T
      = ∑ _y ∈ heavy, T := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ heavy, (Finset.univ.filter (Bad y)).card :=
        Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2
    _ ≤ ∑ y : V, (Finset.univ.filter (Bad y)).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = (Finset.univ.filter (fun yx : V × W ↦ Bad yx.1 yx.2)).card := sum_card_fiber_eq Bad

/-- Every vector `v : Fin D → ZMod 2` satisfies `v + v = 0`. -/
lemma elemTwo_add_self {D : ℕ} (v : Fin D → ZMod 2) : v + v = 0 := by
  have hz : ∀ x : ZMod 2, x + x = 0 := by decide
  ext i
  exact hz (v i)

/-- Subtraction equals addition on `Fin D → ZMod 2`. -/
lemma elemTwo_sub_eq_add {D : ℕ} (u v : Fin D → ZMod 2) : u - v = u + v := by
  rw [sub_eq_add_neg]
  have hneg : -v = v := neg_eq_iff_add_eq_zero.mpr (elemTwo_add_self v)
  rw [hneg]

/-- Right self-cancellation `u + v + v = u` on `Fin D → ZMod 2`. -/
lemma elemTwo_add_cancel_right {D : ℕ} (u v : Fin D → ZMod 2) : u + v + v = u := by
  rw [add_assoc, elemTwo_add_self, add_zero]

/-- Left self-cancellation `v + (v + u) = u` on `Fin D → ZMod 2`. -/
lemma elemTwo_add_cancel_left {D : ℕ} (u v : Fin D → ZMod 2) : v + (v + u) = u := by
  rw [← add_assoc, elemTwo_add_self, zero_add]

/-- Cardinality `Fintype.card (Fin D → ZMod 2) = 2 ^ D`. -/
lemma card_vec_elemTwo (D : ℕ) : Fintype.card (Fin D → ZMod 2) = 2 ^ D := by
  simp [ZMod.card]

/-- Orthomorphism diagonal injectivity on `Fin D → ZMod 2`: for any `hφ₂ : IsAddOrthomorphism φ₂`
and shifts `c_r, c_c`, `x ↦ (x + c_c) - φ₂ (x + c_r)` is injective. -/
theorem injective_diag_sub_ortho {D : ℕ} {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)}
    (hφ₂ : IsAddOrthomorphism φ₂) (c_r c_c : Fin D → ZMod 2) :
    Function.Injective (fun x : Fin D → ZMod 2 ↦ (x + c_c) - φ₂ (x + c_r)) := by
  intro x₁ x₂ (heq : (x₁ + c_c) - φ₂ (x₁ + c_r) = (x₂ + c_c) - φ₂ (x₂ + c_r))
  rw [elemTwo_sub_eq_add, elemTwo_sub_eq_add] at heq
  have hsum : (x₁ + c_r) + φ₂ (x₁ + c_r) = (x₂ + c_r) + φ₂ (x₂ + c_r) := by
    have hadd := congrArg (fun z ↦ z + (c_c + c_r)) heq
    have hl : x₁ + c_c + φ₂ (x₁ + c_r) + (c_c + c_r) = (x₁ + c_r) + φ₂ (x₁ + c_r) := by
      calc x₁ + c_c + φ₂ (x₁ + c_r) + (c_c + c_r)
          = (c_c + c_c) + ((x₁ + c_r) + φ₂ (x₁ + c_r)) := by abel
        _ = (x₁ + c_r) + φ₂ (x₁ + c_r) := by rw [elemTwo_add_self, zero_add]
    have hr : x₂ + c_c + φ₂ (x₂ + c_r) + (c_c + c_r) = (x₂ + c_r) + φ₂ (x₂ + c_r) := by
      calc x₂ + c_c + φ₂ (x₂ + c_r) + (c_c + c_r)
          = (c_c + c_c) + ((x₂ + c_r) + φ₂ (x₂ + c_r)) := by abel
        _ = (x₂ + c_r) + φ₂ (x₂ + c_r) := by rw [elemTwo_add_self, zero_add]
    exact hl.symm.trans (hadd.trans hr)
  exact add_right_cancel (hφ₂.2.injective hsum)

/-- Monotonicity bound for filtered `Finset.univ` under pointwise implication. -/
theorem card_filter_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    [DecidablePred P] [DecidablePred Q] {a b : ℕ}
    (hQ : (Finset.univ.filter Q).card ≤ a) (himp : ∀ ω, P ω → Q ω) (hab : a ≤ b) :
    (Finset.univ.filter P).card ≤ b :=
  ((Finset.card_le_card fun ω hω ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ ω, himp ω (Finset.mem_filter.mp hω).2⟩).trans
      hQ).trans hab

/-- Disjunction cardinality bound for filtered `Finset.univ` (accepting any `DecidablePred`
instance on the disjunction). -/
theorem card_filter_or_bound {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    [DecidablePred P] [DecidablePred Q]
    [DecidablePred (fun ω ↦ P ω ∨ Q ω)] {a b : ℕ}
    (ha : (Finset.univ.filter P).card ≤ a) (hb : (Finset.univ.filter Q).card ≤ b) :
    (Finset.univ.filter (fun ω ↦ P ω ∨ Q ω)).card ≤ a + b := by
  classical
  rw [Finset.filter_congr_decidable Finset.univ P] at ha
  rw [Finset.filter_congr_decidable Finset.univ Q] at hb
  rw [Finset.filter_congr_decidable Finset.univ (fun ω ↦ P ω ∨ Q ω)]
  have heq : Finset.univ.filter (fun ω ↦ P ω ∨ Q ω) =
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    ext ω; simp
  rw [heq]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)

private lemma card_filter_inj_mem_le {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S : Finset β) :
    (Finset.univ.filter (fun a : α ↦ f a ∈ S)).card ≤ S.card :=
  Finset.card_le_card_of_injOn f (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ hf h)

private lemma card_filter_inj_pred_le {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a : α ↦ P (f a))).card ≤ (Finset.univ.filter P).card :=
  Finset.card_le_card_of_injOn f
    (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ hf h)

/-- Uniform fiber pullback bound across an equivalence `e : Ω ≃ W × α`. -/
theorem card_pullback_fiber_le {Ω α W : Type*} [Fintype Ω] [Fintype α] [Fintype W]
    (e : Ω ≃ W × α) (R : W → α → Prop) [DecidableRel R] {M : ℕ}
    (hR : ∀ w : W, (Finset.univ.filter (R w)).card ≤ M) :
    (Finset.univ.filter (fun ω : Ω ↦ R (e ω).1 (e ω).2)).card ≤ M * Fintype.card W := by
  classical
  rw [card_filter_equiv_local e (fun wa : W × α ↦ R wa.1 wa.2)]
  rw [← sum_card_fiber_eq R]
  calc ∑ w : W, (Finset.univ.filter (R w)).card
      ≤ ∑ _w : W, M := Finset.sum_le_sum fun w _ ↦ hR w
    _ = M * Fintype.card W := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Uniform two-coordinate pullback bound for `exclG` membership across `e : Ω ≃ (U × V) × V`. -/
theorem card_pullback_exclG_le {m D : ℕ} [NeZero m] {Ω U : Type*} [Fintype Ω] [Fintype U]
    {B : ℕ} {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (e : Ω ≃ (U × (Fin D → ZMod 2)) × (Fin D → ZMod 2)) (i j : ZMod m) :
    (Finset.univ.filter (fun ω : Ω ↦
      (((i, (e ω).1.2), (j, (e ω).2)) :
        (ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))) ∈ exclG)).card ≤
      2 * B * 2 ^ D * Fintype.card U := by
  classical
  let V := Fin D → ZMod 2
  have hsub : ∀ ω : Ω, (((i, (e ω).1.2), (j, (e ω).2)) ∈ exclG) →
      (i, (e ω).1.2) ∈ badRows ∨ ((i, (e ω).1.2) ∉ badRows ∧
        ((i, (e ω).1.2), (j, (e ω).2)) ∈ exclG) := fun ω h ↦ by
    by_cases hb : (i, (e ω).1.2) ∈ badRows
    · exact Or.inl hb
    · exact Or.inr ⟨hb, h⟩
  have h1 : (Finset.univ.filter (fun ω : Ω ↦ (i, (e ω).1.2) ∈ badRows)).card ≤
      B * (Fintype.card U * 2 ^ D) := by
    let e1 : Ω ≃ (U × V) × V :=
      { toFun := fun ω ↦ (((e ω).1.1, (e ω).2), (e ω).1.2)
        invFun := fun p ↦ e.symm ((p.1.1, p.2), p.1.2)
        left_inv := fun ω ↦ by simp [Prod.mk.eta]
        right_inv := fun ⟨⟨u, v⟩, x⟩ ↦ by simp }
    have hb := card_pullback_fiber_le e1 (fun _ (u : V) ↦ (i, u) ∈ badRows) (M := B) fun _ ↦
      (card_filter_inj_mem_le (fun _ _ h ↦ (Prod.mk.inj h).2) badRows).trans hexcl.1
    have hV : Fintype.card V = 2 ^ D := card_vec_elemTwo D
    simpa [e1, Fintype.card_prod, hV, mul_comm, mul_left_comm, mul_assoc] using hb
  have h2 : (Finset.univ.filter (fun ω : Ω ↦ (i, (e ω).1.2) ∉ badRows ∧
      ((i, (e ω).1.2), (j, (e ω).2)) ∈ exclG)).card ≤ B * (Fintype.card U * 2 ^ D) := by
    have hb := card_pullback_fiber_le e
      (fun (ux : U × V) (v : V) ↦ (i, ux.2) ∉ badRows ∧ ((i, ux.2), (j, v)) ∈ exclG)
      (M := B) fun ⟨_, x⟩ ↦ by
        by_cases hbx : (i, x) ∈ badRows
        · simp [hbx]
        · have hle := hexcl.2.2.2.1 (i, x) hbx
          have hinj := card_filter_inj_pred_le (f := fun v : V ↦ (j, v))
            (fun _ _ h ↦ (Prod.mk.inj h).2) (fun c ↦ ((i, x), c) ∈ exclG)
          exact (Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.2⟩).trans (hinj.trans hle)
    simpa [Fintype.card_prod, card_vec_elemTwo, mul_comm, mul_left_comm, mul_assoc] using hb
  have hflt : Finset.univ.filter (fun ω : Ω ↦ ((i, (e ω).1.2), (j, (e ω).2)) ∈ exclG) ⊆
      Finset.univ.filter (fun ω : Ω ↦ (i, (e ω).1.2) ∈ badRows ∨
        ((i, (e ω).1.2) ∉ badRows ∧ ((i, (e ω).1.2), (j, (e ω).2)) ∈ exclG)) :=
    fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hsub ω (Finset.mem_filter.mp hω).2⟩
  have htot := (Finset.card_le_card hflt).trans (card_filter_or_bound h1 h2)
  calc (Finset.univ.filter (fun ω : Ω ↦ ((i, (e ω).1.2), (j, (e ω).2)) ∈ exclG)).card
      ≤ B * (Fintype.card U * 2 ^ D) + B * (Fintype.card U * 2 ^ D) := htot
    _ = 2 * B * 2 ^ D * Fintype.card U := by ring

/-- Fiber bound for coordinate equality `(e ω).2 = f (e ω).1` across `e : Ω ≃ W × (Fin D → ZMod 2)`.
-/
theorem pullback_eq_card_le {D : ℕ} {Ω W : Type*} [Fintype Ω] [Fintype W]
    (e : Ω ≃ W × (Fin D → ZMod 2)) (f : W → Fin D → ZMod 2) :
    (Finset.univ.filter (fun ω : Ω ↦ (e ω).2 = f (e ω).1)).card ≤ 1 * Fintype.card W := by
  classical
  refine card_pullback_fiber_le e (fun w v ↦ v = f w) (M := 1) fun w ↦ ?_
  have heq : Finset.univ.filter (fun v ↦ v = f w) = {f w} := by ext; simp
  simp [heq]

/-- Fiber bound for `g (e ω).1 (e ω).2 ∈ S (e ω).1` when `g w` is injective for each `w`. -/
theorem pullback_mem_finset_card_le {D : ℕ} {Ω W β : Type*} [Fintype Ω] [Fintype W]
    [DecidableEq β]
    (e : Ω ≃ W × (Fin D → ZMod 2)) {g : W → (Fin D → ZMod 2) → β}
    (hg : ∀ w, Function.Injective (g w)) (S : W → Finset β) {M : ℕ}
    (hS : ∀ w, (S w).card ≤ M) :
    (Finset.univ.filter (fun ω : Ω ↦ g (e ω).1 (e ω).2 ∈ S (e ω).1)).card ≤
      M * Fintype.card W :=
  card_pullback_fiber_le e (fun w v ↦ g w v ∈ S w) (M := M) fun w ↦
    (card_filter_inj_mem_le (hg w) (S w)).trans (hS w)

/-- Fiber bound for `(r, (j, (e ω).2 + c0 (e ω).1)) ∈ exclG` along a good row `r ∉ badRows`. -/
theorem pullback_excl_row_card_le {m D : ℕ} [NeZero m] {Ω W : Type*} [Fintype Ω] [Fintype W]
    {B : ℕ}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (e : Ω ≃ W × (Fin D → ZMod 2)) {r : ZMod m × (Fin D → ZMod 2)} (hr : r ∉ badRows)
    (j : ZMod m) (c0 : W → Fin D → ZMod 2) :
    (Finset.univ.filter (fun ω : Ω ↦ (r, (j, (e ω).2 + c0 (e ω).1)) ∈ exclG)).card ≤
      B * Fintype.card W :=
  card_pullback_fiber_le e (fun w v ↦ (r, (j, v + c0 w)) ∈ exclG) (M := B) fun _ ↦
    (card_filter_inj_pred_le (fun _ _ h ↦ add_right_cancel (Prod.mk.inj h).2)
      (fun c ↦ (r, c) ∈ exclG)).trans (hexcl.2.2.2.1 r hr)

/-- Fiber bound for `((i, (e ω).2 + r0 (e ω).1), c) ∈ exclG` along a good column `c ∉ badCols`. -/
theorem pullback_excl_col_card_le {m D : ℕ} [NeZero m] {Ω W : Type*} [Fintype Ω] [Fintype W]
    {B : ℕ}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (e : Ω ≃ W × (Fin D → ZMod 2)) {c : ZMod m × (Fin D → ZMod 2)} (hc : c ∉ badCols)
    (i : ZMod m) (r0 : W → Fin D → ZMod 2) :
    (Finset.univ.filter (fun ω : Ω ↦ ((i, (e ω).2 + r0 (e ω).1), c) ∈ exclG)).card ≤
      B * Fintype.card W :=
  card_pullback_fiber_le e (fun w v ↦ ((i, v + r0 w), c) ∈ exclG) (M := B) fun _ ↦
    (card_filter_inj_pred_le (fun _ _ h ↦ add_right_cancel (Prod.mk.inj h).2)
      (fun r ↦ (r, c) ∈ exclG)).trans (hexcl.2.2.2.2.1 c hc)

/-- Fiber bound for `(r, s - r) ∈ exclG` along a good symbol transversal `s ∉ badSyms`. -/
theorem pullback_excl_sym_card_le {m D : ℕ} [NeZero m] {Ω W : Type*} [Fintype Ω] [Fintype W]
    {B : ℕ}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (e : Ω ≃ W × (Fin D → ZMod 2)) {s : ZMod m × (Fin D → ZMod 2)} (hs : s ∉ badSyms)
    (i : ZMod m) (r0 : W → Fin D → ZMod 2) :
    (Finset.univ.filter (fun ω : Ω ↦
      ((i, (e ω).2 + r0 (e ω).1), s - (i, (e ω).2 + r0 (e ω).1)) ∈ exclG)).card ≤
      B * Fintype.card W :=
  card_pullback_fiber_le e
    (fun w v ↦ ((i, v + r0 w), s - (i, v + r0 w)) ∈ exclG) (M := B) fun w ↦
    (card_filter_inj_pred_le (f := fun v ↦ (i, v + r0 w))
      (fun _ _ h ↦ add_right_cancel (Prod.mk.inj h).2)
      (fun r ↦ (r, s - r) ∈ exclG)).trans (hexcl.2.2.2.2.2 s hs)

/-- Cellwise `IsBoundedForbiddenArray` fiber bound along a varying symbol coordinate. -/
theorem pullback_avoid_cell_card_le {m D t k : ℕ} [NeZero m] {Ω W : Type*} [Fintype Ω] [Fintype W]
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    (e : Ω ≃ W × (Fin D → ZMod 2))
    (r c : W → ZMod m × (Fin D → ZMod 2)) (s1 : W → ZMod m) (s0 : W → Fin D → ZMod 2) :
    (Finset.univ.filter (fun ω : Ω ↦
      Sum.inl (s1 (e ω).1, (e ω).2 + s0 (e ω).1) ∈
        A (Sum.inl (r (e ω).1)) (Sum.inl (c (e ω).1)))).card ≤ k * Fintype.card W :=
  pullback_mem_finset_card_le e
    (g := fun w v ↦ (Sum.inl (s1 w, v + s0 w) : (ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    (fun _ ↦ fun _ _ h ↦ add_right_cancel (Prod.mk.inj (Sum.inl.inj h)).2)
    (fun w ↦ A (Sum.inl (r w)) (Sum.inl (c w))) (fun _ ↦ hA.1 _ _)

/-- Row-symbol `IsBoundedForbiddenArray` fiber bound along a varying column coordinate. -/
theorem pullback_avoid_rowSym_card_le {m D t k : ℕ} [NeZero m] {Ω W : Type*} [Fintype Ω]
    [Fintype W]
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    (e : Ω ≃ W × (Fin D → ZMod 2))
    (r s : W → ZMod m × (Fin D → ZMod 2)) (j : W → ZMod m) (c0 : W → Fin D → ZMod 2) :
    (Finset.univ.filter (fun ω : Ω ↦
      Sum.inl (s (e ω).1) ∈
        A (Sum.inl (r (e ω).1)) (Sum.inl (j (e ω).1, (e ω).2 + c0 (e ω).1)))).card ≤
      k * Fintype.card W :=
  card_pullback_fiber_le e
    (fun w v ↦ Sum.inl (s w) ∈ A (Sum.inl (r w)) (Sum.inl (j w, v + c0 w))) (M := k) fun w ↦ by
    have hinj := card_filter_inj_pred_le
      (f := fun v : Fin D → ZMod 2 ↦ (Sum.inl (j w, v + c0 w) : _ ⊕ Fin t))
      (fun _ _ h ↦ add_right_cancel (Prod.mk.inj (Sum.inl.inj h)).2)
      (fun col ↦ Sum.inl (s w) ∈ A (Sum.inl (r w)) col)
    exact hinj.trans (hA.2.1 _ _)

/-- Column-symbol `IsBoundedForbiddenArray` fiber bound along a varying row coordinate. -/
theorem pullback_avoid_colSym_card_le {m D t k : ℕ} [NeZero m] {Ω W : Type*} [Fintype Ω]
    [Fintype W]
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    (e : Ω ≃ W × (Fin D → ZMod 2))
    (c s : W → ZMod m × (Fin D → ZMod 2)) (i : W → ZMod m) (r0 : W → Fin D → ZMod 2) :
    (Finset.univ.filter (fun ω : Ω ↦
      Sum.inl (s (e ω).1) ∈
        A (Sum.inl (i (e ω).1, (e ω).2 + r0 (e ω).1)) (Sum.inl (c (e ω).1)))).card ≤
      k * Fintype.card W :=
  card_pullback_fiber_le e
    (fun w v ↦ Sum.inl (s w) ∈ A (Sum.inl (i w, v + r0 w)) (Sum.inl (c w))) (M := k) fun w ↦ by
    have hinj := card_filter_inj_pred_le
      (f := fun v : Fin D → ZMod 2 ↦ (Sum.inl (i w, v + r0 w) : _ ⊕ Fin t))
      (fun _ _ h ↦ add_right_cancel (Prod.mk.inj (Sum.inl.inj h)).2)
      (fun row ↦ Sum.inl (s w) ∈ A row (Sum.inl (c w)))
    exact hinj.trans (hA.2.2 _ _)

end ExclSlicesAndFibers

/-! ### Intra-coset routing within a single symbol coset (`r_a.1 = r_b.1`, `a.1 = b.1`) -/

section SameRowSameSym

private alias pb_eq := pullback_eq_card_le

private alias pb_mem_finset := pullback_mem_finset_card_le

private alias pb_excl_row := pullback_excl_row_card_le

private alias pb_excl_col := pullback_excl_col_card_le

private alias pb_excl_sym := pullback_excl_sym_card_le

private alias pb_A_cell := pullback_avoid_cell_card_le

private alias pb_A_rowSym := pullback_avoid_rowSym_card_le

private alias pb_A_colSym := pullback_avoid_colSym_card_le

private def shearSnd {D : ℕ} (f : (Fin D → ZMod 2) → (Fin D → ZMod 2)) :
    ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ≃ ((Fin D → ZMod 2) × (Fin D → ZMod 2)) where
  toFun yx := (yx.1, yx.2 + f yx.1)
  invFun yx := (yx.1, yx.2 + f yx.1)
  left_inv := fun ⟨y, x⟩ ↦ Prod.ext rfl (elemTwo_add_cancel_right x (f y))
  right_inv := fun ⟨y, x⟩ ↦ Prod.ext rfl (elemTwo_add_cancel_right x (f y))

private def shearFst {D : ℕ} (g : (Fin D → ZMod 2) → (Fin D → ZMod 2)) :
    ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ≃ ((Fin D → ZMod 2) × (Fin D → ZMod 2)) where
  toFun yx := (yx.1 + g yx.2, yx.2)
  invFun yx := (yx.1 + g yx.2, yx.2)
  left_inv := fun ⟨y, x⟩ ↦ Prod.ext (elemTwo_add_cancel_right y (g x)) rfl
  right_inv := fun ⟨y, x⟩ ↦ Prod.ext (elemTwo_add_cancel_right y (g x)) rfl

private def toUnitProd {D : ℕ} :
    ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ≃
      (Unit × (Fin D → ZMod 2)) × (Fin D → ZMod 2) where
  toFun uv := (((), uv.1), uv.2)
  invFun p := (p.1.2, p.2)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨⟨(), _⟩, _⟩ ↦ rfl

private def halfSameNonEndCells {m D : ℕ}
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2)) (y x : Fin D → ZMod 2) :
    List ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))) :=
  let s := (u.1, y)
  let r_1 := (r_0.1, x)
  let c_0 := u - r_0
  let c_s1 := s - r_1
  let r_c1 := r_0 + (s - u)
  let c_u1 := u - r_1
  let c_st := s - r_t
  let r_c2 := r_1 + (s - u)
  [(r_1, c_0), (r_c1, c_0), (r_1, c_s1), (r_c1, c_s1),
   (r_1, c_u1), (r_t, c_u1), (r_c2, c_u1), (r_t, c_st), (r_c2, c_st)]

private def halfSameComb {m D t : ℕ}
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2)) (y x : Fin D → ZMod 2) : Prop :=
  let s : ZMod m × (Fin D → ZMod 2) := (u.1, y)
  let r_1 : ZMod m × (Fin D → ZMod 2) := (r_0.1, x)
  let c_0 := u - r_0
  let c_s1 := s - r_1
  let r_c1 := r_0 + (s - u)
  let z_1 := r_1 + c_0
  let c_u1 := u - r_1
  let c_st := s - r_t
  let r_c2 := r_1 + (s - u)
  let z_2 := r_t + c_u1
  y ≠ u.2 ∧ y ≠ (u.2 + r_0.2 + r_t.2) ∧
  x ≠ r_0.2 ∧ x ≠ r_t.2 ∧ x ≠ y + u.2 + r_0.2 ∧ x ≠ y + u.2 + r_t.2 ∧
  (∀ rc ∈ halfSameNonEndCells r_0 r_t u y x, rc ∉ exclG ∧ rc.2.2 - φ₂ rc.1.2 ∉ S_snd) ∧
  Sum.inl s ∉ A (Sum.inl r_0) (Sum.inl c_0) ∧
  Sum.inl u ∉ A (Sum.inl r_1) (Sum.inl c_0) ∧
  Sum.inl z_1 ∉ A (Sum.inl r_c1) (Sum.inl c_0) ∧
  Sum.inl z_1 ∉ A (Sum.inl r_1) (Sum.inl c_s1) ∧
  Sum.inl s ∉ A (Sum.inl r_c1) (Sum.inl c_s1) ∧
  Sum.inl s ∉ A (Sum.inl r_1) (Sum.inl c_u1) ∧
  Sum.inl u ∉ A (Sum.inl r_t) (Sum.inl c_u1) ∧
  Sum.inl z_2 ∉ A (Sum.inl r_c2) (Sum.inl c_u1) ∧
  Sum.inl z_2 ∉ A (Sum.inl r_t) (Sum.inl c_st) ∧
  Sum.inl s ∉ A (Sum.inl r_c2) (Sum.inl c_st)

private lemma exists_sw_of_halfSameComb {m D t : ℕ} [NeZero m]
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)}
    {S_snd : Finset (Fin D → ZMod 2)}
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    (hclean : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd → IsCleanAddCell M allowed r c)
    {r_0 r_t u : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_0.1 = r_t.1) (hr_ne : r_0 ≠ r_t)
    (hc0_clean : IsCleanAddCell M allowed r_0 (u - r_0))
    {y x : Fin D → ZMod 2}
    (hgood : halfSameComb φ₂ S_snd exclG A r_0 r_t u y x) :
    ∃ sw, sw.length ≤ 6 ∧
      (∀ rc ∈ colSwapCellsG sw,
        rc = (r_0, u - r_0) ∨ rc ∈ halfSameNonEndCells r_0 r_t u y x) ∧
      ValidColSwapList M A allowed (Sum.inl r_0) (Sum.inl r_t)
        (Sum.inl u) (Sum.inl (u.1, y)) sw := by
  let s : ZMod m × (Fin D → ZMod 2) := (u.1, y)
  let r_1 : ZMod m × (Fin D → ZMod 2) := (r_0.1, x)
  obtain ⟨hy_u, hy_col, hx_0, hx_t, hx_c1, hx_c2, hcells,
    hav1, hav2, hav3, hav4, hav5, hav6, hav7, hav8, hav9, hav10⟩ := hgood
  have hcl : ∀ rc ∈ halfSameNonEndCells r_0 r_t u y x, IsCleanAddCell M allowed rc.1 rc.2 :=
    fun rc hrc ↦ hclean rc.1 rc.2 (hcells rc hrc).1 (hcells rc hrc).2
  have hr01 : r_0 ≠ r_1 := fun h ↦ hx_0 (congrArg Prod.snd h).symm
  have hr1t : r_1 ≠ r_t := fun h ↦ hx_t (congrArg Prod.snd h)
  have hus : u ≠ s := fun h ↦ hy_u (congrArg Prod.snd h).symm
  have hc1_ne : s - r_1 ≠ u - r_0 := fun h ↦ by
    have h2 : y + x = u.2 + r_0.2 := by
      simpa [elemTwo_sub_eq_add] using congrArg Prod.snd h
    exact hx_c1 ((elemTwo_add_cancel_left x y).symm.trans (by rw [h2, add_assoc]))
  have hc2_ne : s - r_t ≠ u - r_1 := fun h ↦ by
    have h2 : y + r_t.2 = u.2 + x := by
      simpa [elemTwo_sub_eq_add] using congrArg Prod.snd h
    exact hx_c2 ((elemTwo_add_cancel_left x u.2).symm.trans (by rw [← h2]; abel))
  have hcol_disj : ∀ cA ∈ ([u - r_0, s - r_1] : List _),
      ∀ cB ∈ ([u - r_1, s - r_t] : List _), cA ≠ cB := by
    intro cA hcA cB hcB heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcA hcB
    rcases hcA with rfl | rfl <;> rcases hcB with rfl | rfl
    · exact hr01 (sub_right_injective heq)
    · have h2 : u.2 + r_0.2 = y + r_t.2 := by
        simpa [elemTwo_sub_eq_add] using congrArg Prod.snd heq
      exact hy_col ((elemTwo_add_cancel_right y r_t.2).symm.trans (by rw [← h2]))
    · exact hus.symm (sub_left_injective heq)
    · exact hr1t (sub_right_injective heq)
  let step1Allow : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    ([(r_0, u - r_0), (r_1, u - r_0), (r_0 + (s - u), u - r_0),
      (r_1, s - r_1), (r_0 + (s - u), s - r_1)].toFinset).image
        (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
  let step2Allow : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    ([(r_1, u - r_1), (r_t, u - r_1), (r_1 + (s - u), u - r_1),
      (r_t, s - r_t), (r_1 + (s - u), s - r_t)].toFinset).image
        (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
  have hsub1 : step1Allow ⊆ allowed := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨rc, hrc, rfl⟩
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl
    · exact hc0_clean.1
    all_goals exact (hcl _ (by dsimp only [s, r_1]; simp [halfSameNonEndCells])).1
  have hsub2 : step2Allow ⊆ allowed := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨rc, hrc, rfl⟩
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl <;>
      exact (hcl _ (by dsimp only [s, r_1]; simp [halfSameNonEndCells])).1
  have hdisj12 : Disjoint step1Allow step2Allow := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rcases Finset.mem_image.mp hp1 with ⟨rc1, hrc1, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨rc2, hrc2, heq⟩
    have hceq : rc2.2 = rc1.2 := Sum.inl.inj (Prod.mk.inj heq).2
    have hm1 : rc1.2 ∈ ([u - r_0, s - r_1] : List _) := by
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hrc1
      rcases hrc1 with rfl | rfl | rfl | rfl | rfl <;> simp
    have hm2 : rc2.2 ∈ ([u - r_1, s - r_t] : List _) := by
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hrc2
      rcases hrc2 with rfl | rfl | rfl | rfl | rfl <;> simp
    exact hcol_disj rc1.2 hm1 rc2.2 hm2 hceq.symm
  have mk1 : ∀ r c, (r, c) ∈
      [(r_0, u - r_0), (r_1, u - r_0), (r_0 + (s - u), u - r_0),
       (r_1, s - r_1), (r_0 + (s - u), s - r_1)] →
      IsCleanAddCell M allowed r c → IsCleanAddCell M step1Allow r c :=
    fun r c hm hc ↦ ⟨Finset.mem_image.mpr ⟨(r, c), List.mem_toFinset.mpr hm, rfl⟩, hc.2⟩
  obtain ⟨sw₁, hlen₁, hval₁⟩ := exists_xorFiveCell_colSwap (M := M) (A := A)
    (allowed := step1Allow) (r_a := r_0) (r_b := r_1) (a := u) (b := s)
    rfl rfl hr01 hus hc1_ne
    (mk1 r_0 (u - r_0) (by simp) hc0_clean)
    (mk1 r_1 (u - r_0) (by simp)
      (hcl (r_1, u - r_0) (by dsimp only [s, r_1]; simp [halfSameNonEndCells])))
    (mk1 (r_0 + (s - u)) (u - r_0) (by simp)
      (hcl (r_0 + (s - u), u - r_0) (by dsimp only [s, r_1]; simp [halfSameNonEndCells])))
    (mk1 r_1 (s - r_1) (by simp)
      (hcl (r_1, s - r_1) (by dsimp only [s, r_1]; simp [halfSameNonEndCells])))
    (mk1 (r_0 + (s - u)) (s - r_1) (by simp)
      (hcl (r_0 + (s - u), s - r_1) (by dsimp only [s, r_1]; simp [halfSameNonEndCells])))
    hav1 hav2 hav3 hav4 hav5
  have mk2 : ∀ r c, (r, c) ∈
      [(r_1, u - r_1), (r_t, u - r_1), (r_1 + (s - u), u - r_1),
       (r_t, s - r_t), (r_1 + (s - u), s - r_t)] →
      IsCleanAddCell M allowed r c →
      IsCleanAddCell (applyColSwaps M sw₁) (step2Allow \ colSwapCells sw₁) r c := by
    intro r c hm hc
    have hmem2 : (Sum.inl r, Sum.inl c) ∈ step2Allow :=
      Finset.mem_image.mpr ⟨(r, c), List.mem_toFinset.mpr hm, rfl⟩
    have hnot1 : (Sum.inl r, Sum.inl c) ∉ colSwapCells sw₁ := fun hm1 ↦
      Finset.disjoint_left.mp hdisj12 (hval₁.1 hm1) hmem2
    exact ⟨Finset.mem_sdiff.mpr ⟨hmem2, hnot1⟩,
      (applyColSwaps_eq_of_notMem M sw₁ hnot1).trans hc.2⟩
  obtain ⟨sw₂, hlen₂, hval₂⟩ := exists_xorFiveCell_colSwap (M := applyColSwaps M sw₁) (A := A)
    (allowed := step2Allow \ colSwapCells sw₁) (r_a := r_1) (r_b := r_t) (a := u) (b := s)
    hr_fst rfl hr1t hus hc2_ne
    (mk2 r_1 (u - r_1) (by simp)
      (hcl (r_1, u - r_1) (by dsimp only [s, r_1]; simp [halfSameNonEndCells])))
    (mk2 r_t (u - r_1) (by simp)
      (hcl (r_t, u - r_1) (by dsimp only [s, r_1]; simp [halfSameNonEndCells])))
    (mk2 (r_1 + (s - u)) (u - r_1) (by simp)
      (hcl (r_1 + (s - u), u - r_1) (by dsimp only [s, r_1]; simp [halfSameNonEndCells])))
    (mk2 r_t (s - r_t) (by simp)
      (hcl (r_t, s - r_t) (by dsimp only [s, r_1]; simp [halfSameNonEndCells])))
    (mk2 (r_1 + (s - u)) (s - r_t) (by simp)
      (hcl (r_1 + (s - u), s - r_t) (by dsimp only [s, r_1]; simp [halfSameNonEndCells])))
    hav6 hav7 hav8 hav9 hav10
  have hcomp := (hval₁.mono hsub1).trans_row
    (fun h ↦ hr01 (Sum.inl.inj h))
    (fun h ↦ hr1t (Sum.inl.inj h))
    (fun h ↦ hr_ne (Sum.inl.inj h))
    (hval₂.mono (Finset.sdiff_subset_sdiff hsub2 Finset.Subset.rfl))
  refine ⟨sw₁ ++ sw₂, by rw [List.length_append]; omega, fun rc hrc ↦ ?_, hcomp⟩
  have hm_u : (Sum.inl rc.1, Sum.inl rc.2) ∈ step1Allow ∪ step2Allow := by
    have hm_sw := (mem_colSwapCellsG_iff (sw₁ ++ sw₂) rc).mp hrc
    rw [colSwapCells_append] at hm_sw
    rcases Finset.mem_union.mp hm_sw with h₁ | h₂
    · exact Finset.mem_union_left _ (hval₁.1 h₁)
    · exact Finset.mem_union_right _ ((Finset.mem_sdiff.mp (hval₂.1 h₂)).1)
  rcases Finset.mem_union.mp hm_u with h₁ | h₂
  · rcases Finset.mem_image.mp h₁ with ⟨rc', hrc', heq⟩
    have hrc_eq : rc = rc' :=
      Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
    subst hrc_eq
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hrc'
    rcases hrc' with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    all_goals dsimp only [s, r_1]; exact Or.inr (by simp [halfSameNonEndCells])
  · rcases Finset.mem_image.mp h₂ with ⟨rc', hrc', heq⟩
    have hrc_eq : rc = rc' :=
      Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
    subst hrc_eq
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hrc'
    rcases hrc' with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [s, r_1]; exact Or.inr (by simp [halfSameNonEndCells]))

private def halfSameEqExcl {m D : ℕ}
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2)) (y x : Fin D → ZMod 2) : Prop :=
  y ≠ u.2 ∧ y ≠ u.2 + r_0.2 + r_t.2 ∧
  x ≠ r_0.2 ∧ x ≠ r_t.2 ∧ x ≠ y + u.2 + r_0.2 ∧ x ≠ y + u.2 + r_t.2 ∧
  ∀ rc ∈ halfSameNonEndCells r_0 r_t u y x, rc ∉ exclG

private def halfSameSnd {m D : ℕ}
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)) (S_snd : Finset (Fin D → ZMod 2))
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2)) (y x : Fin D → ZMod 2) : Prop :=
  ∀ rc ∈ halfSameNonEndCells r_0 r_t u y x, rc.2.2 - φ₂ rc.1.2 ∉ S_snd

private def halfSameAvoid {m D t : ℕ}
    (A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2)) (y x : Fin D → ZMod 2) : Prop :=
  let s : ZMod m × (Fin D → ZMod 2) := (u.1, y)
  let r_1 : ZMod m × (Fin D → ZMod 2) := (r_0.1, x)
  Sum.inl s ∉ A (Sum.inl r_0) (Sum.inl (u - r_0)) ∧
  Sum.inl u ∉ A (Sum.inl r_1) (Sum.inl (u - r_0)) ∧
  Sum.inl (r_1 + (u - r_0)) ∉ A (Sum.inl (r_0 + (s - u))) (Sum.inl (u - r_0)) ∧
  Sum.inl (r_1 + (u - r_0)) ∉ A (Sum.inl r_1) (Sum.inl (s - r_1)) ∧
  Sum.inl s ∉ A (Sum.inl (r_0 + (s - u))) (Sum.inl (s - r_1)) ∧
  Sum.inl s ∉ A (Sum.inl r_1) (Sum.inl (u - r_1)) ∧
  Sum.inl u ∉ A (Sum.inl r_t) (Sum.inl (u - r_1)) ∧
  Sum.inl (r_t + (u - r_1)) ∉ A (Sum.inl (r_1 + (s - u))) (Sum.inl (u - r_1)) ∧
  Sum.inl (r_t + (u - r_1)) ∉ A (Sum.inl r_t) (Sum.inl (s - r_t)) ∧
  Sum.inl s ∉ A (Sum.inl (r_1 + (s - u))) (Sum.inl (s - r_t))

private lemma card_bad_halfSame_eq_excl_le {m D B : ℕ} [NeZero m]
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    {r_0 r_t u : ZMod m × (Fin D → ZMod 2)}
    (hr_t : r_t ∉ badRows) (hc0 : u - r_0 ∉ badCols) (hu : u ∉ badSyms)
    [DecidablePred (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfSameEqExcl exclG r_0 r_t u yx.1 yx.2)] :
    (Finset.univ.filter (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfSameEqExcl exclG r_0 r_t u yx.1 yx.2)).card ≤
      (13 * B + 6) * 2 ^ D := by
  classical
  rw [Finset.filter_congr_decidable]
  let V := Fin D → ZMod 2
  let eId : (V × V) ≃ V × V := Equiv.refl _
  let eSwap : (V × V) ≃ V × V := Equiv.prodComm V V
  let eC3 : (V × V) ≃ V × V := eSwap.trans (shearSnd id)
  let eC4 : (V × V) ≃ V × V :=
    (shearSnd id).trans (Equiv.prodCongr (Equiv.addRight (r_0.2 + u.2)) (Equiv.refl V))
  let eC7 : (V × V) ≃ V × V :=
    (shearFst (fun x ↦ x + u.2)).trans (Equiv.prodCongr (Equiv.refl V) (Equiv.addRight u.2))
  let eC9 : (V × V) ≃ V × V :=
    eSwap.trans ((shearFst (fun y ↦ y + u.2)).trans
      (Equiv.prodCongr (Equiv.refl V) (Equiv.addRight r_t.2)))
  have b_eq1 := pb_eq eSwap (fun _ ↦ u.2)
  have b_eq2 := pb_eq eSwap (fun _ ↦ u.2 + r_0.2 + r_t.2)
  have b_eq3 := pb_eq eId (fun _ ↦ r_0.2)
  have b_eq4 := pb_eq eId (fun _ ↦ r_t.2)
  have b_eq5 := pb_eq eId (fun y ↦ y + u.2 + r_0.2)
  have b_eq6 := pb_eq eId (fun y ↦ y + u.2 + r_t.2)
  have b_ex1 := pb_excl_col hexcl eId hc0 r_0.1 (fun _ ↦ 0)
  have b_ex2 := pb_excl_col hexcl eSwap hc0 r_0.1 (fun _ ↦ r_0.2 + u.2)
  have b_ex3 := card_pullback_exclG_le hexcl (eC3.trans toUnitProd) r_0.1 (u.1 - r_0.1)
  have b_ex4 := card_pullback_exclG_le hexcl (eC4.trans toUnitProd) r_0.1 (u.1 - r_0.1)
  have b_ex5 := pb_excl_sym hexcl eId hu r_0.1 (fun _ ↦ 0)
  have b_ex6 := pb_excl_row hexcl eId hr_t (u.1 - r_0.1) (fun _ ↦ u.2)
  have b_ex7 := card_pullback_exclG_le hexcl (eC7.trans toUnitProd) r_0.1 (u.1 - r_0.1)
  have b_ex8 := pb_excl_row hexcl eSwap hr_t (u.1 - r_t.1) (fun _ ↦ r_t.2)
  have b_ex9 := card_pullback_exclG_le hexcl (eC9.trans toUnitProd) r_0.1 (u.1 - r_t.1)
  have h_eq := card_filter_or_bound b_eq1 (card_filter_or_bound b_eq2 (card_filter_or_bound b_eq3
    (card_filter_or_bound b_eq4 (card_filter_or_bound b_eq5 b_eq6))))
  have h_ex := card_filter_or_bound b_ex1 (card_filter_or_bound b_ex2 (card_filter_or_bound b_ex3
    (card_filter_or_bound b_ex4 (card_filter_or_bound b_ex5 (card_filter_or_bound b_ex6
      (card_filter_or_bound b_ex7 (card_filter_or_bound b_ex8 b_ex9)))))))
  have h_12 := card_filter_or_bound h_eq h_ex
  refine card_filter_mono h_12 (fun ⟨y, x⟩ hnot ↦ ?_) ?_
  · by_contra hnone; push Not at hnone
    rcases hnone with ⟨⟨he1, he2, he3, he4, he5, he6⟩,
      ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9⟩⟩
    apply hnot
    refine ⟨he1, he2, he3, he4, he5, he6, fun rc hrc ↦ ?_⟩
    simp only [halfSameNonEndCells, List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp : ((r_0.1, x), u - r_0) = ((r_0.1, x + 0), u - r_0) :=
        Prod.ext (Prod.ext rfl (add_zero x).symm) rfl
      rw [hp]; exact hx1
    · have hp : (r_0 + ((u.1, y) - u), u - r_0) = ((r_0.1, y + (r_0.2 + u.2)), u - r_0) :=
        Prod.ext (Prod.ext (by change r_0.1 + (u.1 - u.1) = r_0.1; ring)
          (by change r_0.2 + (y - u.2) = y + (r_0.2 + u.2); rw [elemTwo_sub_eq_add]; abel)) rfl
      rw [hp]; exact hx2
    · have hp : ((r_0.1, x), (u.1, y) - (r_0.1, x)) = ((r_0.1, x), (u.1 - r_0.1, y + x)) :=
        Prod.ext rfl (Prod.ext rfl (elemTwo_sub_eq_add y x))
      rw [hp]; exact hx3
    · have hp : (r_0 + ((u.1, y) - u), (u.1, y) - (r_0.1, x)) =
          ((r_0.1, y + (r_0.2 + u.2)), (u.1 - r_0.1, x + y)) :=
        Prod.ext (Prod.ext (by change r_0.1 + (u.1 - u.1) = r_0.1; ring)
          (by change r_0.2 + (y - u.2) = y + (r_0.2 + u.2); rw [elemTwo_sub_eq_add]; abel))
          (Prod.ext rfl ((elemTwo_sub_eq_add y x).trans (add_comm y x)))
      rw [hp]; exact hx4
    · have hp : ((r_0.1, x), u - (r_0.1, x)) = ((r_0.1, x + 0), u - (r_0.1, x + 0)) :=
        Prod.ext (Prod.ext rfl (add_zero x).symm) (by rw [add_zero])
      rw [hp]; exact hx5
    · have hp : (r_t, u - (r_0.1, x)) = (r_t, (u.1 - r_0.1, x + u.2)) :=
        Prod.ext rfl (Prod.ext rfl ((elemTwo_sub_eq_add u.2 x).trans (add_comm u.2 x)))
      rw [hp]; exact hx6
    · have hp : ((r_0.1, x) + ((u.1, y) - u), u - (r_0.1, x)) =
          ((r_0.1, y + (x + u.2)), (u.1 - r_0.1, x + u.2)) :=
        Prod.ext (Prod.ext (by change r_0.1 + (u.1 - u.1) = r_0.1; ring)
          (by change x + (y - u.2) = y + (x + u.2); rw [elemTwo_sub_eq_add]; abel))
          (Prod.ext rfl ((elemTwo_sub_eq_add u.2 x).trans (add_comm u.2 x)))
      rw [hp]; exact hx7
    · have hp : (r_t, (u.1, y) - r_t) = (r_t, (u.1 - r_t.1, y + r_t.2)) :=
        Prod.ext rfl (Prod.ext rfl (elemTwo_sub_eq_add y r_t.2))
      rw [hp]; exact hx8
    · have hp : ((r_0.1, x) + ((u.1, y) - u), (u.1, y) - r_t) =
          ((r_0.1, x + (y + u.2)), (u.1 - r_t.1, y + r_t.2)) :=
        Prod.ext (Prod.ext (by change r_0.1 + (u.1 - u.1) = r_0.1; ring)
          (by change x + (y - u.2) = _; rw [elemTwo_sub_eq_add]))
          (Prod.ext rfl (elemTwo_sub_eq_add y r_t.2))
      rw [hp]; exact hx9
  · simp only [V, card_vec_elemTwo, Fintype.card_unique, mul_one]
    exact le_of_eq (by ring)

private lemma card_bad_halfSame_snd_le {m D : ℕ}
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2))
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2))
    [DecidablePred (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfSameSnd φ₂ S_snd r_0 r_t u yx.1 yx.2)] :
    (Finset.univ.filter (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfSameSnd φ₂ S_snd r_0 r_t u yx.1 yx.2)).card ≤
      (9 * S_snd.card) * 2 ^ D := by
  classical
  rw [Finset.filter_congr_decidable]
  let V := Fin D → ZMod 2
  let eId : (V × V) ≃ V × V := Equiv.refl _
  let eSwap : (V × V) ≃ V × V := Equiv.prodComm V V
  have b_s1 := pb_mem_finset eId (g := fun _ x ↦ (u - r_0).2 - φ₂ x)
    (fun _ _ _ h ↦ hφ₂.1.injective (sub_right_injective h)) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s2 := pb_mem_finset eSwap (g := fun _ y ↦ (u - r_0).2 - φ₂ (r_0.2 + (y + u.2)))
    (fun _ _ _ h ↦ add_right_cancel (add_left_cancel (hφ₂.1.injective (sub_right_injective h))))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s3 := pb_mem_finset eSwap (g := fun x y ↦ (y + x) - φ₂ x)
    (fun x _ _ h ↦ add_right_cancel (sub_left_injective h)) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s4 := pb_mem_finset eId (g := fun y x ↦ (y + x) - φ₂ (r_0.2 + (y + u.2)))
    (fun y _ _ h ↦ add_left_cancel (sub_left_injective h)) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s5 := pb_mem_finset eId (g := fun _ x ↦ (u.2 - x) - φ₂ x)
    (fun _ x₁ x₂ heq ↦ injective_diag_sub_ortho hφ₂ 0 u.2 (by
      dsimp only at heq ⊢
      rw [elemTwo_sub_eq_add u.2 x₁, elemTwo_sub_eq_add u.2 x₂] at heq
      rwa [add_zero, add_zero, add_comm x₁ u.2, add_comm x₂ u.2]))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s6 := pb_mem_finset eId (g := fun _ x ↦ (u.2 - x) - φ₂ r_t.2)
    (fun _ _ _ h ↦ sub_right_injective (sub_left_injective h))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s7 := pb_mem_finset eSwap (g := fun x y ↦ (u.2 - x) - φ₂ (x + (y + u.2)))
    (fun _ _ _ h ↦ add_right_cancel (add_left_cancel (hφ₂.1.injective (sub_right_injective h))))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s8 := pb_mem_finset eSwap (g := fun _ y ↦ (y - r_t.2) - φ₂ r_t.2)
    (fun _ _ _ h ↦ sub_left_injective (sub_left_injective h)) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s9 := pb_mem_finset eId (g := fun y x ↦ (y - r_t.2) - φ₂ (x + (y + u.2)))
    (fun _ _ _ h ↦ add_right_cancel (hφ₂.1.injective (sub_right_injective h)))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have h_snd := card_filter_or_bound b_s1 (card_filter_or_bound b_s2 (card_filter_or_bound b_s3
    (card_filter_or_bound b_s4 (card_filter_or_bound b_s5 (card_filter_or_bound b_s6
      (card_filter_or_bound b_s7 (card_filter_or_bound b_s8 b_s9)))))))
  refine card_filter_mono h_snd (fun ⟨y, x⟩ hnot ↦ ?_) ?_
  · by_contra hnone; push Not at hnone
    rcases hnone with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩
    apply hnot
    intro rc hrc
    have hsub_u : y - u.2 = y + u.2 := elemTwo_sub_eq_add y u.2
    have hsub_yx : y - x = y + x := elemTwo_sub_eq_add y x
    simp only [halfSameNonEndCells, List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1
    · change (u - r_0).2 - φ₂ (r_0.2 + (y - u.2)) ∉ S_snd; rwa [hsub_u]
    · change (y - x) - φ₂ x ∉ S_snd; rwa [hsub_yx]
    · change (y - x) - φ₂ (r_0.2 + (y - u.2)) ∉ S_snd; rwa [hsub_yx, hsub_u]
    · exact hs5
    · exact hs6
    · change (u.2 - x) - φ₂ (x + (y - u.2)) ∉ S_snd; rwa [hsub_u]
    · exact hs8
    · change (y - r_t.2) - φ₂ (x + (y - u.2)) ∉ S_snd; rwa [hsub_u]
  · simp only [V, card_vec_elemTwo]
    exact le_of_eq (by ring)

private lemma card_bad_halfSame_avoid_le {m D t k : ℕ} [NeZero m]
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    (r_0 r_t u : ZMod m × (Fin D → ZMod 2))
    [DecidablePred (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfSameAvoid A r_0 r_t u yx.1 yx.2)] :
    (Finset.univ.filter (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfSameAvoid A r_0 r_t u yx.1 yx.2)).card ≤
      (10 * k) * 2 ^ D := by
  classical
  rw [Finset.filter_congr_decidable]
  let V := Fin D → ZMod 2
  let eId : (V × V) ≃ V × V := Equiv.refl _
  let eSwap : (V × V) ≃ V × V := Equiv.prodComm V V
  have b_a1 := pb_A_cell hA eSwap (fun _ ↦ r_0) (fun _ ↦ u - r_0) (fun _ ↦ u.1) (fun _ ↦ 0)
  have b_a2 := pb_A_colSym hA eId (fun _ ↦ u - r_0) (fun _ ↦ u) (fun _ ↦ r_0.1) (fun _ ↦ 0)
  have b_a3 := pb_A_cell hA eId (fun y ↦ r_0 + ((u.1, y) - u)) (fun _ ↦ u - r_0)
    (fun _ ↦ u.1) (fun _ ↦ (u - r_0).2)
  have b_a4 := pb_A_rowSym hA eSwap (fun x ↦ (r_0.1, x)) (fun x ↦ (r_0.1, x) + (u - r_0))
    (fun _ ↦ u.1 - r_0.1) (fun x ↦ x)
  have b_a5 := pb_A_rowSym hA eId (fun y ↦ r_0 + ((u.1, y) - u)) (fun y ↦ (u.1, y))
    (fun _ ↦ u.1 - r_0.1) (fun y ↦ y)
  have b_a6 := pb_A_cell hA eSwap (fun x ↦ (r_0.1, x)) (fun x ↦ u - (r_0.1, x))
    (fun _ ↦ u.1) (fun _ ↦ 0)
  have b_a7 := pb_A_rowSym hA eId (fun _ ↦ r_t) (fun _ ↦ u) (fun _ ↦ u.1 - r_0.1) (fun _ ↦ u.2)
  have b_a8 := pb_A_colSym hA eSwap (fun x ↦ u - (r_0.1, x))
    (fun x ↦ r_t + (u - (r_0.1, x))) (fun _ ↦ r_0.1) (fun x ↦ x + u.2)
  have b_a9 := pb_A_cell hA eId (fun _ ↦ r_t) (fun y ↦ (u.1, y) - r_t)
    (fun _ ↦ (r_t + (u - (r_0.1, 0))).1) (fun _ ↦ r_t.2 + u.2)
  have b_a10 := pb_A_colSym hA eId (fun y ↦ (u.1, y) - r_t) (fun y ↦ (u.1, y))
    (fun _ ↦ r_0.1) (fun y ↦ y + u.2)
  have h_av := card_filter_or_bound b_a1 (card_filter_or_bound b_a2 (card_filter_or_bound b_a3
    (card_filter_or_bound b_a4 (card_filter_or_bound b_a5 (card_filter_or_bound b_a6
      (card_filter_or_bound b_a7 (card_filter_or_bound b_a8 (card_filter_or_bound b_a9 b_a10))))))))
  refine card_filter_mono h_av (fun ⟨y, x⟩ hnot ↦ ?_) ?_
  · by_contra hnone; push Not at hnone
    rcases hnone with ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10⟩
    apply hnot
    have hsub_u : y - u.2 = y + u.2 := elemTwo_sub_eq_add y u.2
    have hsub_ux : u.2 - x = x + u.2 := (elemTwo_sub_eq_add u.2 x).trans (add_comm u.2 x)
    refine ⟨by simpa [eSwap] using ha1, by simpa [eId] using ha2, ?_, ?_, ?_,
      by simpa [eSwap] using ha6, ?_, ?_, ?_, ?_⟩
    · have : (r_0.1, x) + (u - r_0) = (u.1, x + (u - r_0).2) :=
        Prod.ext (by change r_0.1 + (u.1 - r_0.1) = u.1; ring) rfl
      simpa [eId, this] using ha3
    · have : ((u.1, y) - (r_0.1, x)) = (u.1 - r_0.1, y + x) :=
        Prod.ext rfl (elemTwo_sub_eq_add y x)
      simpa [eSwap, this, add_comm x y] using ha4
    · have : ((u.1, y) - (r_0.1, x)) = (u.1 - r_0.1, x + y) :=
        Prod.ext rfl ((elemTwo_sub_eq_add y x).trans (add_comm y x))
      simpa [eId, this] using ha5
    · have : u - (r_0.1, x) = (u.1 - r_0.1, x + u.2) :=
        Prod.ext rfl ((elemTwo_sub_eq_add u.2 x).trans (add_comm u.2 x))
      simpa [eId, this] using ha7
    · have : (r_0.1, x) + ((u.1, y) - u) = (r_0.1, y + (x + u.2)) :=
        Prod.ext (by change r_0.1 + (u.1 - u.1) = r_0.1; ring)
          (by change x + (y - u.2) = y + (x + u.2); rw [hsub_u]; abel)
      simpa [eSwap, this] using ha8
    · have : r_t + (u - (r_0.1, x)) = ((r_t + (u - (r_0.1, 0))).1, x + (r_t.2 + u.2)) :=
        Prod.ext rfl (by change r_t.2 + (u.2 - x) = x + (r_t.2 + u.2); rw [hsub_ux]; abel)
      simpa [eId, this] using ha9
    · have : (r_0.1, x) + ((u.1, y) - u) = (r_0.1, x + (y + u.2)) :=
        Prod.ext (by change r_0.1 + (u.1 - u.1) = r_0.1; ring)
          (by change x + (y - u.2) = x + (y + u.2); rw [hsub_u])
      simpa [eId, this] using ha10
  · simp only [V, card_vec_elemTwo]
    exact le_of_eq (by ring)

private lemma card_not_halfSameComb_le {m D t k B : ℕ} [NeZero m]
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2))
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {r_0 r_t u : ZMod m × (Fin D → ZMod 2)}
    (hr_t : r_t ∉ badRows) (hc0 : u - r_0 ∉ badCols) (hu : u ∉ badSyms)
    [DecidablePred (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfSameComb φ₂ S_snd exclG A r_0 r_t u yx.1 yx.2)] :
    (Finset.univ.filter (fun yx : (Fin D → ZMod 2) × (Fin D → ZMod 2) ↦
      ¬ halfSameComb φ₂ S_snd exclG A r_0 r_t u yx.1 yx.2)).card ≤
      (13 * B + 9 * S_snd.card + 10 * k + 6) * 2 ^ D := by
  classical
  rw [Finset.filter_congr_decidable]
  have h1 := card_bad_halfSame_eq_excl_le hexcl hr_t hc0 hu
  have h2 := card_bad_halfSame_snd_le hφ₂ S_snd r_0 r_t u
  have h3 := card_bad_halfSame_avoid_le hA r_0 r_t u
  have h123 := card_filter_or_bound h1 (card_filter_or_bound h2 h3)
  refine card_filter_mono h123 (fun ⟨y, x⟩ hnot ↦ ?_) (by ring_nf; exact le_rfl)
  by_contra hnone; push Not at hnone
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, cex⟩, csnd, cav⟩ := hnone
  exact hnot ⟨c1, c2, c3, c4, c5, c6, fun rc hrc ↦ ⟨cex rc hrc, csnd rc hrc⟩, cav⟩

private lemma exists_routed_sameRowSameSym_of_col_ne {m D t k B : ℕ} [NeZero m]
    (hD : 11 ≤ D)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (hclean : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd → IsCleanAddCell M allowed r c)
    (hslack : 500 * (B + k + 1) ≤ 2 ^ D)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 = r_b.1) (hs_fst : a.1 = b.1)
    (hr_ne : r_a ≠ r_b) (hc_ne : b - r_b ≠ a - r_a)
    (hra_good : r_a ∉ badRows) (hrb_good : r_b ∉ badRows)
    (hca_good : a - r_a ∉ badCols) (hcb_good : b - r_b ∉ badCols)
    (ha_good : a ∉ badSyms) (hb_good : b ∉ badSyms)
    (hca_clean : IsCleanAddCell M allowed r_a (a - r_a))
    (hcb_clean : IsCleanAddCell M allowed r_b (b - r_b)) :
    ∃ sw, sw.length ≤ 12 ∧
      ValidColSwapList M A allowed (Sum.inl r_a) (Sum.inl r_b) (Sum.inl a) (Sum.inl b) sw := by
  classical
  let V := Fin D → ZMod 2
  let Q := 2 ^ D
  have hQ : Fintype.card V = Q := card_vec_elemTwo D
  have hQ2048 : 2048 ≤ Q := Nat.pow_le_pow_right (n := 2) (by omega) hD
  let b_align : ZMod m × V := (a.1, b.2)
  have hb_eq : b_align = b := Prod.ext hs_fst rfl
  let BadA (y x : V) : Prop := ¬ halfSameComb φ₂ S_snd exclG A r_a r_b a y x
  let BadB (y x : V) : Prop := ¬ halfSameComb φ₂ S_snd exclG A r_b r_a b_align y x
  have hcardA := card_not_halfSameComb_le hφ₂ S_snd hexcl hA
    (r_0 := r_a) (r_t := r_b) (u := a) hrb_good hca_good ha_good
  have hcardB := card_not_halfSameComb_le hφ₂ S_snd hexcl hA
    (r_0 := r_b) (r_t := r_a) (u := b_align) hra_good (by rwa [hb_eq]) (by rwa [hb_eq])
  let failA := Finset.univ.filter (fun y : V ↦ (Q - 2) ≤ (Finset.univ.filter (BadA y)).card)
  let heavyB := Finset.univ.filter (fun y : V ↦ (Q - 84) ≤ (Finset.univ.filter (BadB y)).card)
  have hmA : failA.card * (Q - 84) ≤ (13 * B + 9 * S_snd.card + 10 * k + 6) * Q :=
    (Nat.mul_le_mul_left failA.card (by omega : Q - 84 ≤ Q - 2)).trans
      ((card_heavy_fst_mul_le BadA (Q - 2)).trans hcardA)
  have hmB : heavyB.card * (Q - 84) ≤ (13 * B + 9 * S_snd.card + 10 * k + 6) * Q :=
    (card_heavy_fst_mul_le BadB (Q - 84)).trans hcardB
  have hmAB : (failA.card + heavyB.card) * (Q - 84) ≤
      (26 * B + 18 * S_snd.card + 20 * k + 12) * Q := by
    rw [Nat.add_mul]
    exact (Nat.add_le_add hmA hmB).trans (by ring_nf; exact le_rfl)
  have hsum_lt : failA.card + heavyB.card < Q - 3 := by
    by_contra hge; push Not at hge
    have hmul : ((Q - 3) * 11) * Q ≤ (12 * (26 * B + 18 * S_snd.card + 20 * k + 12)) * Q :=
      calc ((Q - 3) * 11) * Q = (Q - 3) * (11 * Q) := by ring
        _ ≤ (failA.card + heavyB.card) * (12 * (Q - 84)) := Nat.mul_le_mul hge (by omega)
        _ = 12 * ((failA.card + heavyB.card) * (Q - 84)) := by ring
        _ ≤ 12 * ((26 * B + 18 * S_snd.card + 20 * k + 12) * Q) := Nat.mul_le_mul_left 12 hmAB
        _ = (12 * (26 * B + 18 * S_snd.card + 20 * k + 12)) * Q := by ring
    have := Nat.le_of_mul_le_mul_right hmul (by omega)
    omega
  let extraBadY : Finset V := {b.2}
  obtain ⟨y, hy_mem⟩ := Finset.nonempty_of_ne_empty
    (s := Finset.univ \ (failA ∪ (heavyB ∪ extraBadY))) (fun hemp ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have hc1 := Finset.card_union_le failA (heavyB ∪ extraBadY)
      have hc2 := Finset.card_union_le heavyB extraBadY
      have hc3 : extraBadY.card ≤ 1 := by simp [extraBadY]
      rw [Finset.card_univ, hQ] at hle; omega)
  have hy_not : y ∉ failA ∪ (heavyB ∪ extraBadY) := (Finset.mem_sdiff.mp hy_mem).2
  have hy_not_A : y ∉ failA := fun h ↦ hy_not (Finset.mem_union_left _ h)
  have hy_not_B : y ∉ heavyB := fun h ↦
    hy_not (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hy_ne_b : y ≠ b.2 := fun h ↦
    hy_not (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [extraBadY, h])))
  let forbX1 : Finset V := {y + (b - r_b).2, a.2 + (b - r_b).2}
  have hbadA_lt : (Finset.univ.filter (BadA y)).card < Q - 2 :=
    Nat.lt_of_not_ge fun hge ↦ hy_not_A (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
  obtain ⟨x₁, hx₁_mem⟩ := Finset.nonempty_of_ne_empty
    (s := Finset.univ \ (Finset.univ.filter (BadA y) ∪ forbX1)) (fun hemp ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have hc_u := Finset.card_union_le (Finset.univ.filter (BadA y)) forbX1
      have hc_f : forbX1.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [Finset.card_univ, hQ] at hle; omega)
  have hx₁_not : x₁ ∉ Finset.univ.filter (BadA y) ∪ forbX1 := (Finset.mem_sdiff.mp hx₁_mem).2
  have hx₁ : halfSameComb φ₂ S_snd exclG A r_a r_b a y x₁ := by
    by_contra hbad
    exact hx₁_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hbad⟩))
  have hx₁_not_f : x₁ ∉ forbX1 := fun h ↦ hx₁_not (Finset.mem_union_right _ h)
  have hx₁_ne1 : x₁ ≠ y + (b - r_b).2 := fun h ↦ hx₁_not_f (by simp [forbX1, h])
  have hx₁_ne2 : x₁ ≠ a.2 + (b - r_b).2 := fun h ↦ hx₁_not_f (by simp [forbX1, h])
  obtain ⟨swA, hlenA, hsuppA, hvalA⟩ := exists_sw_of_halfSameComb hclean hr_fst hr_ne hca_clean hx₁
  let s_y : ZMod m × V := (a.1, y)
  have hswA_cols : ∀ rc ∈ colSwapCellsG swA,
      rc.2 ∈ ([a - r_a, s_y - (r_a.1, x₁), a - (r_a.1, x₁), s_y - r_b] : List _) := by
    intro rc hrc
    rcases hsuppA rc hrc with rfl | hmem
    · simp
    · simp only [halfSameNonEndCells, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s_y]
  have hswA_not_col_b : ∀ r, (r, b - r_b) ∉ colSwapCellsG swA := by
    intro r hm
    have hcol := hswA_cols _ hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol
    rcases hcol with h | h | h | h
    · exact hc_ne h
    · have h2 : (b - r_b).2 = y + x₁ := by simpa [elemTwo_sub_eq_add] using congrArg Prod.snd h
      exact hx₁_ne1 ((elemTwo_add_cancel_left x₁ y).symm.trans (by rw [← h2]))
    · have h2 : (b - r_b).2 = a.2 + x₁ := by simpa [elemTwo_sub_eq_add] using congrArg Prod.snd h
      exact hx₁_ne2 ((elemTwo_add_cancel_left x₁ a.2).symm.trans (by rw [← h2]))
    · exact hy_ne_b (congrArg Prod.snd (sub_left_injective h)).symm
  have hs_ra_ne1 : s_y - r_a ≠ a - r_a :=
    fun h ↦ hx₁.1 (congrArg Prod.snd (sub_left_injective h))
  have hs_ra_ne2 : s_y - r_a ≠ s_y - r_b :=
    fun h ↦ hr_ne (sub_right_injective h)
  have hswA_not_sra : (r_a, s_y - r_a) ∉ colSwapCellsG swA := by
    intro hm
    rcases hsuppA _ hm with heq | hmem
    · exact hs_ra_ne1 (Prod.mk.inj heq).2
    · simp only [halfSameNonEndCells, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hr01 : r_a ≠ (r_a.1, x₁) := fun h ↦ hx₁.2.2.1 (congrArg Prod.snd h).symm
      have hrc1_ne : r_a ≠ r_a + (s_y - a) := fun h ↦ hx₁.1
        (congrArg Prod.snd (sub_eq_zero.mp (add_left_cancel (h.symm.trans (add_zero r_a).symm))))
      rcases hmem with h | h | h | h | h | h | h | h | h
      · exact hr01 (Prod.mk.inj h).1
      · exact hrc1_ne (Prod.mk.inj h).1
      · exact hr01 (Prod.mk.inj h).1
      · exact hrc1_ne (Prod.mk.inj h).1
      · exact hr01 (Prod.mk.inj h).1
      · exact hr_ne (Prod.mk.inj h).1
      · have h2 : y + r_a.2 = a.2 + x₁ := by
          have hs : y - r_a.2 = a.2 - x₁ := congrArg Prod.snd (Prod.mk.inj h).2
          rwa [elemTwo_sub_eq_add y r_a.2, elemTwo_sub_eq_add a.2 x₁] at hs
        exact hx₁.2.2.2.2.1 ((elemTwo_add_cancel_left x₁ a.2).symm.trans (by rw [← h2]; abel))
      · exact hr_ne (Prod.mk.inj h).1
      · exact hs_ra_ne2 (Prod.mk.inj h).2
  have hswA_card : (colSwapCellsG swA).card ≤ 12 := (card_colSwapCellsG_le swA).trans (by omega)
  let hitB (x₂ : V) : Prop :=
    ∃ rc ∈ halfSameNonEndCells r_b r_a b_align y x₂, rc ∈ colSwapCellsG swA
  have hhitB_card : (Finset.univ.filter hitB).card ≤ 72 := by
    have hinj_sub : ∀ c₀ : V, Function.Injective (fun x : V ↦ c₀ - x) :=
      fun _ _ _ (h : _ - _ = _ - _) ↦ sub_right_injective h
    have hc3 := (card_filter_inj_mem_le (f := fun x₂ : V ↦ ((r_b.1, x₂), s_y - (r_b.1, x₂)))
      (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).1).2) (colSwapCellsG swA)).trans hswA_card
    have hc4 := (card_filter_inj_mem_le
      (f := fun x₂ : V ↦ (r_b + (s_y - b_align), s_y - (r_b.1, x₂)))
      (fun _ _ h ↦ hinj_sub y (Prod.mk.inj (Prod.mk.inj h).2).2)
      (colSwapCellsG swA)).trans hswA_card
    have hc5 := (card_filter_inj_mem_le (f := fun x₂ : V ↦ ((r_b.1, x₂), b_align - (r_b.1, x₂)))
      (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).1).2) (colSwapCellsG swA)).trans hswA_card
    have hc6 := (card_filter_inj_mem_le (f := fun x₂ : V ↦ (r_a, b_align - (r_b.1, x₂)))
      (fun _ _ h ↦ hinj_sub b_align.2 (Prod.mk.inj (Prod.mk.inj h).2).2)
      (colSwapCellsG swA)).trans hswA_card
    have hc7 := (card_filter_inj_mem_le
      (f := fun x₂ : V ↦ ((r_b.1, x₂) + (s_y - b_align), b_align - (r_b.1, x₂)))
      (fun _ _ h ↦ add_right_cancel (Prod.mk.inj (Prod.mk.inj h).1).2)
      (colSwapCellsG swA)).trans hswA_card
    have hc9 := (card_filter_inj_mem_le
      (f := fun x₂ : V ↦ ((r_b.1, x₂) + (s_y - b_align), s_y - r_a))
      (fun _ _ h ↦ add_right_cancel (Prod.mk.inj (Prod.mk.inj h).1).2)
      (colSwapCellsG swA)).trans hswA_card
    have h6 := card_filter_or_bound hc3 (card_filter_or_bound hc4
      (card_filter_or_bound hc5 (card_filter_or_bound hc6 (card_filter_or_bound hc7 hc9))))
    refine card_filter_mono h6 (fun x₂ ⟨rc, hrc, hmemA⟩ ↦ ?_) le_rfl
    simp only [halfSameNonEndCells, List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hswA_not_col_b _ (hb_eq ▸ hmemA)).elim
    · exact (hswA_not_col_b _ (hb_eq ▸ hmemA)).elim
    · exact Or.inl hmemA
    · exact Or.inr (Or.inl hmemA)
    · exact Or.inr (Or.inr (Or.inl hmemA))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hmemA)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmemA))))
    · exact (hswA_not_sra hmemA).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmemA))))
  have hbadB_lt : (Finset.univ.filter (BadB y)).card < Q - 84 :=
    Nat.lt_of_not_ge fun hge ↦ hy_not_B (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
  obtain ⟨x₂, hx₂_mem⟩ := Finset.nonempty_of_ne_empty
    (s := Finset.univ \ (Finset.univ.filter (BadB y) ∪ Finset.univ.filter hitB)) (fun hemp ↦ by
      have hle : Fintype.card V ≤
          (Finset.univ.filter (BadB y) ∪ Finset.univ.filter hitB).card := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have hc_u := Finset.card_union_le (Finset.univ.filter (BadB y)) (Finset.univ.filter hitB)
      rw [hQ] at hle
      omega)
  have hx₂_not : x₂ ∉ Finset.univ.filter (BadB y) ∪ Finset.univ.filter hitB :=
    (Finset.mem_sdiff.mp hx₂_mem).2
  have hx₂_good : halfSameComb φ₂ S_snd exclG A r_b r_a b_align y x₂ := by
    by_contra hbad
    exact hx₂_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hbad⟩))
  have hx₂_nohit : ¬ hitB x₂ := fun h ↦
    hx₂_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, h⟩))
  have hx₂_comb : halfSameComb φ₂ S_snd (exclG ∪ colSwapCellsG swA) A r_b r_a b_align y x₂ := by
    refine ⟨hx₂_good.1, hx₂_good.2.1, hx₂_good.2.2.1, hx₂_good.2.2.2.1,
      hx₂_good.2.2.2.2.1, hx₂_good.2.2.2.2.2.1, fun rc hrc ↦ ?_, hx₂_good.2.2.2.2.2.2.2⟩
    refine ⟨fun hmem ↦ ?_, (hx₂_good.2.2.2.2.2.2.1 rc hrc).2⟩
    rcases Finset.mem_union.mp hmem with h₁ | h₂
    · exact (hx₂_good.2.2.2.2.2.2.1 rc hrc).1 h₁
    · exact hx₂_nohit ⟨rc, hrc, h₂⟩
  have hcb_clean' :
      IsCleanAddCell (applyColSwaps M swA) (allowed \ colSwapCells swA) r_b (b_align - r_b) := by
    rw [hb_eq]
    exact hcb_clean.of_applyColSwaps swA fun hm ↦
      hswA_not_col_b r_b ((mem_colSwapCellsG_iff swA (r_b, b - r_b)).mpr hm)
  obtain ⟨swB, hlenB, _, hvalB⟩ := exists_sw_of_halfSameComb
    (clean_after_applyColSwaps (proj := Prod.snd) hclean swA)
    hr_fst.symm hr_ne.symm hcb_clean' hx₂_comb
  have hvalB' : ValidColSwapList (applyColSwaps M swA) A (allowed \ colSwapCells swA)
      (Sum.inl r_a) (Sum.inl r_b) (Sum.inl s_y) (Sum.inl b) swB := by
    have hsy_eq : (b.1, y) = s_y := Prod.ext hs_fst.symm rfl
    rw [hb_eq, hsy_eq] at hvalB
    exact hvalB.symm
  exact ⟨swA ++ swB, by rw [List.length_append]; omega, hvalA.trans_sym hvalB'⟩

/-- **Intra-Coset Same-Symbol-Coset Router**: on `G = ZMod m × (Fin D → ZMod 2)` with
`11 ≤ D`, `24 * S_snd.card ≤ 2 ^ D`, and `500 * (B + k + 26) ≤ 2 ^ D`, whenever `r_a.1 = r_b.1`,
`a.1 = b.1`, `r_a ≠ r_b`, and the endpoints `(r_a, r_b, a - r_a, b - r_b, a, b)` are good and clean
(or trivially when `a = b`), at most `24` column swaps exchange `a` and `b` between `r_a` and
`r_b`. -/
theorem exists_routed_sameRowSameSym {m D t k B : ℕ} [NeZero m]
    (hD : 11 ≤ D)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (hclean : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd → IsCleanAddCell M allowed r c)
    (hslack : 500 * (B + k + 26) ≤ 2 ^ D)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 = r_b.1) (hs_fst : a.1 = b.1) (hr_ne : r_a ≠ r_b)
    (hra_good : r_a ∉ badRows) (hrb_good : r_b ∉ badRows)
    (hca_good : a - r_a ∉ badCols) (hcb_good : b - r_b ∉ badCols)
    (ha_good : a ∉ badSyms) (hb_good : b ∉ badSyms)
    (hca_clean : IsCleanAddCell M allowed r_a (a - r_a))
    (hcb_clean : IsCleanAddCell M allowed r_b (b - r_b)) :
    ∃ sw, sw.length ≤ 24 ∧
      ValidColSwapList M A allowed (Sum.inl r_a) (Sum.inl r_b) (Sum.inl a) (Sum.inl b) sw := by
  classical
  by_cases hab : a = b
  · subst hab
    exact ⟨[], Nat.zero_le _, ValidColSwapList.nil _ _ _ _ _ _⟩
  by_cases hc_ne : b - r_b ≠ a - r_a
  · obtain ⟨sw, hlen, hval⟩ := exists_routed_sameRowSameSym_of_col_ne hD hφ₂ S_snd hS_snd hA
      hexcl hclean (by omega) hr_fst hs_fst hr_ne hc_ne hra_good hrb_good hca_good hcb_good
      ha_good hb_good hca_clean hcb_clean
    exact ⟨sw, by omega, hval⟩
  · push Not at hc_ne
    let V := Fin D → ZMod 2
    have hQ : Fintype.card V = 2 ^ D := card_vec_elemTwo D
    have hQ2048 : 2048 ≤ 2 ^ D := Nat.pow_le_pow_right (n := 2) (by omega) hD
    let badY0 (y₀ : V) : Prop :=
      y₀ = a.2 ∨ y₀ = b.2 ∨
      (a.1, y₀) - r_b ∈ badCols ∨ (a.1, y₀) - r_a ∈ badCols ∨ (a.1, y₀) ∈ badSyms ∨
      (r_b, (a.1, y₀) - r_b) ∈ exclG ∨ (r_a, (a.1, y₀) - r_a) ∈ exclG ∨
      ((a.1, y₀) - r_b).2 - φ₂ r_b.2 ∈ S_snd ∨ ((a.1, y₀) - r_a).2 - φ₂ r_a.2 ∈ S_snd
    have hbadY0_lt : (Finset.univ.filter badY0).card < Fintype.card V := by
      have c1 : (Finset.univ.filter (fun y₀ : V ↦ y₀ = a.2)).card ≤ 1 :=
        (Finset.card_le_card (t := {a.2}) fun y₀ hy₀ ↦
          Finset.mem_singleton.mpr (Finset.mem_filter.mp hy₀).2).trans (by simp)
      have c2 : (Finset.univ.filter (fun y₀ : V ↦ y₀ = b.2)).card ≤ 1 :=
        (Finset.card_le_card (t := {b.2}) fun y₀ hy₀ ↦
          Finset.mem_singleton.mpr (Finset.mem_filter.mp hy₀).2).trans (by simp)
      have c3 : (Finset.univ.filter (fun y₀ : V ↦ (a.1, y₀) - r_b ∈ badCols)).card ≤ B :=
        (card_filter_inj_mem_le
          (fun _ _ h ↦ (Prod.mk.inj (sub_left_injective h)).2) badCols).trans hexcl.2.1
      have c4 : (Finset.univ.filter (fun y₀ : V ↦ (a.1, y₀) - r_a ∈ badCols)).card ≤ B :=
        (card_filter_inj_mem_le
          (fun _ _ h ↦ (Prod.mk.inj (sub_left_injective h)).2) badCols).trans hexcl.2.1
      have c5 : (Finset.univ.filter (fun y₀ : V ↦ (a.1, y₀) ∈ badSyms)).card ≤ B :=
        (card_filter_inj_mem_le (fun _ _ h ↦ (Prod.mk.inj h).2) badSyms).trans hexcl.2.2.1
      have c6 : (Finset.univ.filter (fun y₀ : V ↦ (r_b, (a.1, y₀) - r_b) ∈ exclG)).card ≤ B :=
        (card_filter_inj_pred_le
          (fun _ _ h ↦ (Prod.mk.inj (sub_left_injective h)).2)
          (fun c ↦ (r_b, c) ∈ exclG)).trans (hexcl.2.2.2.1 r_b hrb_good)
      have c7 : (Finset.univ.filter (fun y₀ : V ↦ (r_a, (a.1, y₀) - r_a) ∈ exclG)).card ≤ B :=
        (card_filter_inj_pred_le
          (fun _ _ h ↦ (Prod.mk.inj (sub_left_injective h)).2)
          (fun c ↦ (r_a, c) ∈ exclG)).trans (hexcl.2.2.2.1 r_a hra_good)
      have c8 : (Finset.univ.filter (fun y₀ : V ↦
          ((a.1, y₀) - r_b).2 - φ₂ r_b.2 ∈ S_snd)).card ≤ S_snd.card :=
        card_filter_inj_mem_le (fun _ _ h ↦ sub_left_injective (sub_left_injective h)) S_snd
      have c9 : (Finset.univ.filter (fun y₀ : V ↦
          ((a.1, y₀) - r_a).2 - φ₂ r_a.2 ∈ S_snd)).card ≤ S_snd.card :=
        card_filter_inj_mem_le (fun _ _ h ↦ sub_left_injective (sub_left_injective h)) S_snd
      have htot : (Finset.univ.filter badY0).card ≤
          1 + (1 + (B + (B + (B + (B + (B + (S_snd.card + S_snd.card))))))) :=
        card_filter_or_bound c1 (card_filter_or_bound c2 (card_filter_or_bound c3
          (card_filter_or_bound c4 (card_filter_or_bound c5 (card_filter_or_bound c6
            (card_filter_or_bound c7 (card_filter_or_bound c8 c9)))))))
      rw [hQ]
      omega
    obtain ⟨y₀, hy₀_mem⟩ := Finset.nonempty_of_ne_empty
      (s := Finset.univ \ Finset.univ.filter badY0) (fun hemp ↦ by
        have : Fintype.card V ≤ (Finset.univ.filter badY0).card := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega)
    have hy₀ : ¬ badY0 y₀ := fun h ↦
      (Finset.mem_sdiff.mp hy₀_mem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, h⟩)
    dsimp only [badY0] at hy₀
    push Not at hy₀
    rcases hy₀ with ⟨hya, hyb, hcol_b, hcol_a, hsym0, hex_b, hex_a, hsnd_b, hsnd_a⟩
    let s₀ : ZMod m × V := (a.1, y₀)
    have hs₀_ne_a : s₀ ≠ a := fun h ↦ hya (congrArg Prod.snd h)
    have hs₀_ne_b : s₀ ≠ b := fun h ↦ hyb (congrArg Prod.snd h)
    have hc1_ne : s₀ - r_b ≠ a - r_a := fun h ↦ hs₀_ne_b (sub_left_injective (h.trans hc_ne.symm))
    have hc2_ne : b - r_b ≠ s₀ - r_a :=
      fun h ↦ hs₀_ne_a (sub_left_injective (hc_ne.symm.trans h)).symm
    let prot : Finset ((ZMod m × V) × (ZMod m × V)) := {(r_b, b - r_b), (r_a, s₀ - r_a)}
    let protS : Finset (((ZMod m × V) ⊕ Fin t) × ((ZMod m × V) ⊕ Fin t)) :=
      prot.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
    have hprot_le : prot.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hexcl₁ : IsGoodExclSlice (B + prot.card) (exclG ∪ prot) badRows badCols badSyms :=
      hexcl.union_right prot
    have hclean₁ : ∀ r c, (r, c) ∉ exclG ∪ prot → c.2 - φ₂ r.2 ∉ S_snd →
        IsCleanAddCell M (allowed \ protS) r c := by
      intro r c hnot hsnd
      have hnot_ex : (r, c) ∉ exclG := fun h ↦ hnot (Finset.mem_union_left _ h)
      have hnot_pr : (r, c) ∉ prot := fun h ↦ hnot (Finset.mem_union_right _ h)
      have hc := hclean r c hnot_ex hsnd
      refine ⟨Finset.mem_sdiff.mpr ⟨hc.1, fun hm ↦ hnot_pr ?_⟩, hc.2⟩
      rcases Finset.mem_image.mp hm with ⟨rc', hrc', heq⟩
      have : (r, c) = rc' :=
        Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
      rwa [this]
    have hca_not_prot : (Sum.inl r_a, Sum.inl (a - r_a)) ∉ protS := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨rc', hrc', heq⟩
      have hrc_eq : rc' = (r_a, a - r_a) :=
        Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2)
      rw [hrc_eq] at hrc'
      simp only [prot, Finset.mem_insert, Finset.mem_singleton] at hrc'
      rcases hrc' with h | h
      · exact hr_ne (Prod.mk.inj h).1
      · exact hs₀_ne_a (sub_left_injective (Prod.mk.inj h).2).symm
    have hcs₀_b_clean : IsCleanAddCell M (allowed \ protS) r_b (s₀ - r_b) := by
      apply hclean₁ r_b (s₀ - r_b) _ hsnd_b
      intro hm
      rcases Finset.mem_union.mp hm with h₁ | h₂
      · exact hex_b h₁
      · simp only [prot, Finset.mem_insert, Finset.mem_singleton] at h₂
        rcases h₂ with h | h
        · exact hs₀_ne_b (sub_left_injective (Prod.mk.inj h).2)
        · exact hr_ne.symm (Prod.mk.inj h).1
    obtain ⟨sw₁, hlen₁, hval₁⟩ := exists_routed_sameRowSameSym_of_col_ne hD hφ₂ S_snd hS_snd hA
      hexcl₁ hclean₁ (by omega) (r_a := r_a) (r_b := r_b) (a := a) (b := s₀)
      hr_fst rfl hr_ne hc1_ne hra_good hrb_good hca_good hcol_b
      ha_good hsym0 ⟨Finset.mem_sdiff.mpr ⟨hca_clean.1, hca_not_prot⟩, hca_clean.2⟩ hcs₀_b_clean
    have hnot_sw1_s0a : (Sum.inl r_a, Sum.inl (s₀ - r_a)) ∉ colSwapCells sw₁ := fun hm ↦
      (Finset.mem_sdiff.mp (hval₁.1 hm)).2
        (Finset.mem_image.mpr ⟨(r_a, s₀ - r_a), by simp [prot], rfl⟩)
    have hnot_sw1_bb : (Sum.inl r_b, Sum.inl (b - r_b)) ∉ colSwapCells sw₁ := fun hm ↦
      (Finset.mem_sdiff.mp (hval₁.1 hm)).2
        (Finset.mem_image.mpr ⟨(r_b, b - r_b), by simp [prot], rfl⟩)
    have hsw1_card : (colSwapCellsG sw₁).card ≤ 24 :=
      (card_colSwapCellsG_le sw₁).trans (by omega)
    obtain ⟨sw₂, hlen₂, hval₂⟩ := exists_routed_sameRowSameSym_of_col_ne hD hφ₂ S_snd hS_snd hA
      (hexcl.union_right (colSwapCellsG sw₁))
      (clean_after_applyColSwaps (proj := Prod.snd) hclean sw₁)
      (by omega) (r_a := r_a) (r_b := r_b) (a := s₀) (b := b)
      hr_fst hs_fst hr_ne hc2_ne hra_good hrb_good hcol_a hcb_good hsym0 hb_good
      ((hclean r_a (s₀ - r_a) hex_a hsnd_a).of_applyColSwaps sw₁ hnot_sw1_s0a)
      (hcb_clean.of_applyColSwaps sw₁ hnot_sw1_bb)
    exact ⟨sw₁ ++ sw₂, by rw [List.length_append]; omega,
      (hval₁.mono Finset.sdiff_subset).trans_sym hval₂⟩

end SameRowSameSym

end LatinSquare
