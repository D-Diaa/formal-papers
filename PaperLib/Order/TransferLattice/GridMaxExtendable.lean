module

public import PaperLib.Order.TransferLattice.Defs
public import PaperLib.Order.TransferLattice.Duality
public import PaperLib.Combinatorics.RecursiveTree.RootedSubtree

/-!
# Bottom-Row-Maximal and Top-Row-Minimal Grid Transfer Systems

This module studies bottom-row-maximal (`Order.TransferOrder.IsBotRowMax`) and top-row-minimal
(`Order.TransferOrder.IsTopRowBot`) categorical transfer systems on the $2 \times (n + 1)$ grid
poset `Fin 2 × Fin (n + 1)`, proves their self-duality bijection and equinumerosity, formulates
the open rooted-subtree enumeration conjecture of Scott Balchin, Ethan MacBrough, and Kyle Ormsby
(*Glasgow Mathematical Journal* 66 (2024), 382–398), and proves the `n = 0` and `n = 1` base
cases unconditionally under standard Lean axioms.

## Main declarations

- `Order.TransferOrder.IsBotRowMax`, `Order.TransferOrder.isBotRowMax_def`,
  `Order.TransferOrder.isBotRowMax_iff`, `Order.TransferOrder.isBotRowMax_iff_forall_bot_rel`,
  `Order.TransferOrder.top_isBotRowMax`, `Order.TransferOrder.instFintypeSubtypeIsBotRowMax`:
  transfer systems on `Fin 2 × Fin (n + 1)` containing every relation along the bottom row.
- `Order.TransferOrder.IsTopRowBot`, `Order.TransferOrder.isTopRowBot_def`,
  `Order.TransferOrder.isTopRowBot_iff`, `Order.TransferOrder.bot_isTopRowBot`,
  `Order.TransferOrder.instFintypeSubtypeIsTopRowBot`: transfer systems on `Fin 2 × Fin (n + 1)`
  whose restriction to the top row is discrete.
- `Order.TransferOrder.isBotRowMaxEquivIsTopRowBot`,
  `Order.TransferOrder.card_isBotRowMax_eq_card_isTopRowBot`: self-duality equivalence and
  cardinality equality between bottom-row-maximal and top-row-minimal transfer systems.
- `Order.TransferOrder.GridMaxExtendableConjecture`,
  `Order.TransferOrder.gridMaxExtendableConjecture_def`,
  `Order.TransferOrder.gridMaxExtendableConjecture_iff`,
  `Order.TransferOrder.GridMaxExtendableConjecture.card_isTopRowBot`: canonical `Prop` statement
  of the Balchin–MacBrough–Ormsby rooted-subtree enumeration conjecture and its dual corollary.
- `Order.TransferOrder.card_isBotRowMax_zero`, `Order.TransferOrder.card_isTopRowBot_zero`,
  `Order.TransferOrder.card_isBotRowMax_one`, `Order.TransferOrder.card_isTopRowBot_one`:
  unconditional proofs of the `n = 0` (count `2`) and `n = 1` (count `7`) cases.
-/

public section

namespace Order.TransferOrder

/-! ### 1. Bottom-row-maximal and top-row-minimal grid transfer systems -/

private lemma rel_of_le_of_rel {P : Type*} [SemilatticeInf P] (R : TransferOrder P) {x z y : P}
    (hxz : x ≤ z) (hzy : z ≤ y) (hxy : R.rel x y) : R.rel x z :=
  inf_eq_left.mpr hxz ▸ R.inf_closed hxy hzy

/-- A transfer system `R` on `Fin 2 × Fin (n + 1)` is *bottom-row-maximal* if every bottom-row
element `(0, b)` is related to the bottom-row maximum `(0, Fin.last n)`. -/
def IsBotRowMax {n : ℕ} (R : TransferOrder (Fin 2 × Fin (n + 1))) : Prop :=
  ∀ b : Fin (n + 1), R.rel (0, b) (0, Fin.last n)

/-- Definitional expansion of `Order.TransferOrder.IsBotRowMax`. -/
theorem isBotRowMax_def {n : ℕ} (R : TransferOrder (Fin 2 × Fin (n + 1))) :
    R.IsBotRowMax = ∀ b : Fin (n + 1), R.rel (0, b) (0, Fin.last n) := by rfl

/-- Equivalence characterization of `Order.TransferOrder.IsBotRowMax`. -/
theorem isBotRowMax_iff {n : ℕ} (R : TransferOrder (Fin 2 × Fin (n + 1))) :
    R.IsBotRowMax ↔ ∀ b : Fin (n + 1), R.rel (0, b) (0, Fin.last n) := by rfl

/-- A transfer system on `Fin 2 × Fin (n + 1)` is bottom-row-maximal if and only if it relates
every comparable pair `(0, i) ≤ (0, j)` along the bottom row. -/
theorem isBotRowMax_iff_forall_bot_rel {n : ℕ} (R : TransferOrder (Fin 2 × Fin (n + 1))) :
    R.IsBotRowMax ↔ ∀ i j : Fin (n + 1), i ≤ j → R.rel (0, i) (0, j) :=
  ⟨fun h i j hij ↦ rel_of_le_of_rel R (Prod.mk_le_mk.mpr ⟨le_rfl, hij⟩)
      (Prod.mk_le_mk.mpr ⟨le_rfl, Fin.le_last j⟩) (h i),
    fun h b ↦ h b (Fin.last n) (Fin.le_last b)⟩

/-- The greatest transfer system `⊤` on `Fin 2 × Fin (n + 1)` is bottom-row-maximal. -/
theorem top_isBotRowMax {n : ℕ} : (⊤ : TransferOrder (Fin 2 × Fin (n + 1))).IsBotRowMax :=
  fun b ↦ (top_rel _ _).mpr ⟨le_rfl, Fin.le_last b⟩

/-- Noncomputable `Fintype` instance on bottom-row-maximal transfer systems on
`Fin 2 × Fin (n + 1)`. -/
noncomputable instance instFintypeSubtypeIsBotRowMax {n : ℕ} :
    Fintype { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsBotRowMax } :=
  have : Finite (TransferOrder (Fin 2 × Fin (n + 1))) :=
    Finite.of_injective (fun R ↦ R.rel) fun _ _ h ↦ ext_rel fun x y ↦ by dsimp at h; rw [h]
  Fintype.ofFinite _

/-- A transfer system `R` on `Fin 2 × Fin (n + 1)` is *top-row-minimal* if its restriction to
the top row `{1} × Fin (n + 1)` is discrete (`R.rel (1, i) (1, j) → i = j`). -/
def IsTopRowBot {n : ℕ} (R : TransferOrder (Fin 2 × Fin (n + 1))) : Prop :=
  ∀ i j : Fin (n + 1), R.rel (1, i) (1, j) → i = j

/-- Definitional expansion of `Order.TransferOrder.IsTopRowBot`. -/
theorem isTopRowBot_def {n : ℕ} (R : TransferOrder (Fin 2 × Fin (n + 1))) :
    R.IsTopRowBot = ∀ i j : Fin (n + 1), R.rel (1, i) (1, j) → i = j := by rfl

/-- Equivalence characterization of `Order.TransferOrder.IsTopRowBot`. -/
theorem isTopRowBot_iff {n : ℕ} (R : TransferOrder (Fin 2 × Fin (n + 1))) :
    R.IsTopRowBot ↔ ∀ i j : Fin (n + 1), R.rel (1, i) (1, j) → i = j := by rfl

/-- The least transfer system `⊥` on `Fin 2 × Fin (n + 1)` is top-row-minimal. -/
theorem bot_isTopRowBot {n : ℕ} : (⊥ : TransferOrder (Fin 2 × Fin (n + 1))).IsTopRowBot :=
  fun _ _ h ↦ (Prod.mk.inj ((bot_rel _ _).mp h)).2

/-- Noncomputable `Fintype` instance on top-row-minimal transfer systems on
`Fin 2 × Fin (n + 1)`. -/
noncomputable instance instFintypeSubtypeIsTopRowBot {n : ℕ} :
    Fintype { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsTopRowBot } :=
  have : Finite (TransferOrder (Fin 2 × Fin (n + 1))) :=
    Finite.of_injective (fun R ↦ R.rel) fun _ _ h ↦ ext_rel fun x y ↦ by dsimp at h; rw [h]
  Fintype.ofFinite _

/-! ### 2. Self-duality bijection between bottom-row-maximal and top-row-minimal systems -/

private def gridRevOrderIso (n : ℕ) : (Fin 2 × Fin (n + 1)) ≃o (Fin 2 × Fin (n + 1))ᵒᵈ where
  toFun p := OrderDual.toDual (p.1.rev, p.2.rev)
  invFun p := ((OrderDual.ofDual p).1.rev, (OrderDual.ofDual p).2.rev)
  left_inv p := Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2)
  right_inv p := congrArg OrderDual.toDual
    (Prod.ext (Fin.rev_rev (OrderDual.ofDual p).1) (Fin.rev_rev (OrderDual.ofDual p).2))
  map_rel_iff' {a b} := by
    change OrderDual.toDual (a.1.rev, a.2.rev) ≤ OrderDual.toDual (b.1.rev, b.2.rev) ↔ a ≤ b
    rw [OrderDual.toDual_le_toDual, Prod.mk_le_mk, Prod.mk_le_mk, Fin.rev_le_rev, Fin.rev_le_rev]

private lemma gridRevOrderIso_symm (n : ℕ) (x : Fin 2 × Fin (n + 1)) :
    (gridRevOrderIso n).symm (OrderDual.toDual x) = OrderDual.ofDual (gridRevOrderIso n x) :=
  rfl

private lemma dual_isTopRowBot_of_isBotRowMax {n : ℕ}
    {R : TransferOrder (Fin 2 × Fin (n + 1))} (hR : R.IsBotRowMax) :
    (R.dualMap (gridRevOrderIso n)).IsTopRowBot := by
  intro i j hrel
  rw [dualMap_rel_iff_of_involutive (gridRevOrderIso_symm n), downwardExtRel_iff] at hrel
  by_contra hne
  have hlt : j.rev < i.rev := Fin.rev_lt_rev.mpr (lt_of_le_of_ne hrel.1.2 hne)
  have hbot : R.rel (0, j.rev) (0, i.rev) :=
    (isBotRowMax_iff_forall_bot_rel R).mp hR j.rev i.rev hlt.le
  exact hrel.2 ⟨(0, j.rev), le_rfl,
    lt_of_le_of_ne ⟨le_rfl, hlt.le⟩ (fun h ↦ hlt.ne (Prod.mk.inj h).2), hbot⟩

private lemma dual_isBotRowMax_of_isTopRowBot {n : ℕ}
    {R : TransferOrder (Fin 2 × Fin (n + 1))} (hR : R.IsTopRowBot) :
    (R.dualMap (gridRevOrderIso n)).IsBotRowMax := by
  intro b
  rw [dualMap_rel_iff_of_involutive (gridRevOrderIso_symm n), downwardExtRel_iff]
  refine ⟨⟨le_rfl, Fin.le_last b⟩, fun ⟨⟨z1, z2⟩, hle, hlt, hrz⟩ ↦ ?_⟩
  have hz1 : z1 = 1 := le_antisymm hlt.le.1 hle.1
  subst hz1
  exact hlt.ne (Prod.ext rfl (hR z2 b.rev hrz))

/-- Self-duality bijection between bottom-row-maximal and top-row-minimal transfer systems on
`Fin 2 × Fin (n + 1)`, induced by `Order.TransferOrder.dualMap` along componentwise reversal. -/
noncomputable def isBotRowMaxEquivIsTopRowBot (n : ℕ) :
    { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsBotRowMax } ≃
      { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsTopRowBot } where
  toFun R := ⟨R.1.dualMap (gridRevOrderIso n), dual_isTopRowBot_of_isBotRowMax R.2⟩
  invFun R := ⟨R.1.dualMap (gridRevOrderIso n), dual_isBotRowMax_of_isTopRowBot R.2⟩
  left_inv R := Subtype.ext (dualMap_dualMap_of_involutive (gridRevOrderIso_symm n) R.1)
  right_inv R := Subtype.ext (dualMap_dualMap_of_involutive (gridRevOrderIso_symm n) R.1)

/-- The number of bottom-row-maximal transfer systems on `Fin 2 × Fin (n + 1)` equals the number
of top-row-minimal transfer systems on `Fin 2 × Fin (n + 1)`. -/
theorem card_isBotRowMax_eq_card_isTopRowBot (n : ℕ) :
    Fintype.card { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsBotRowMax } =
      Fintype.card { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsTopRowBot } :=
  Fintype.card_congr (isBotRowMaxEquivIsTopRowBot n)

/-! ### 3. Open rooted-subtree enumeration conjecture and conditional corollary -/

/-- Open conjecture of Scott Balchin, Ethan MacBrough, and Kyle Ormsby (*Glasgow Mathematical
Journal* 66 (2024), 382–398): for every `n : ℕ`, the number of bottom-row-maximal transfer
systems on `Fin 2 × Fin (n + 1)` equals `Nat.rootedSubtreeCount (n + 2)`. -/
def GridMaxExtendableConjecture : Prop :=
  ∀ n : ℕ, Fintype.card { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsBotRowMax } =
    Nat.rootedSubtreeCount (n + 2)

/-- Definitional expansion of `Order.TransferOrder.GridMaxExtendableConjecture`. -/
theorem gridMaxExtendableConjecture_def :
    GridMaxExtendableConjecture =
      ∀ n : ℕ, Fintype.card { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsBotRowMax } =
        Nat.rootedSubtreeCount (n + 2) := by rfl

/-- Equivalence characterization of `Order.TransferOrder.GridMaxExtendableConjecture`. -/
theorem gridMaxExtendableConjecture_iff :
    GridMaxExtendableConjecture ↔
      ∀ n : ℕ, Fintype.card { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsBotRowMax } =
        Nat.rootedSubtreeCount (n + 2) := by rfl

/-- Conditional on `GridMaxExtendableConjecture`, the number of top-row-minimal transfer systems
on `Fin 2 × Fin (n + 1)` also equals `Nat.rootedSubtreeCount (n + 2)`. -/
theorem GridMaxExtendableConjecture.card_isTopRowBot
    (h : GridMaxExtendableConjecture) (n : ℕ) :
    Fintype.card { R : TransferOrder (Fin 2 × Fin (n + 1)) // R.IsTopRowBot } =
      Nat.rootedSubtreeCount (n + 2) := by
  rw [← card_isBotRowMax_eq_card_isTopRowBot, h n]

/-! ### 4. Unconditional enumeration for `n = 0` and `n = 1` -/

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private noncomputable def isBotRowMaxZeroEquivBool :
    { R : TransferOrder (Fin 2 × Fin 1) // R.IsBotRowMax } ≃ Bool := by
  classical
  refine
    { toFun := fun R ↦ decide (R.1.rel (0, 0) (1, 0))
      invFun := fun b ↦ if b then ⟨⊤, top_isBotRowMax⟩ else ⟨⊥, fun i ↦ by
        rw [Fin.eq_zero i]; exact (bot_rel _ _).mpr rfl⟩
      left_inv := fun ⟨R, _⟩ ↦ Subtype.ext <| ext_rel_iff.mpr fun ⟨x, ix⟩ ⟨y, iy⟩ ↦ ?_
      right_inv := fun b ↦ ?_ }
  · rw [Fin.eq_zero ix, Fin.eq_zero iy]
    by_cases h01 : R.rel (0, 0) (1, 0)
    · simp only [decide_eq_true h01, ↓reduceIte, top_rel]
      rcases fin_two_cases x with rfl | rfl <;> rcases fin_two_cases y with rfl | rfl
      · exact ⟨fun _ ↦ R.rel_refl _, fun _ ↦ le_rfl⟩
      · exact ⟨fun _ ↦ h01, fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ R.le_of_rel h⟩
      · exact ⟨fun _ ↦ R.rel_refl _, fun _ ↦ le_rfl⟩
    · simp only [decide_eq_false h01, Bool.false_eq_true, ↓reduceIte, bot_rel]
      rcases fin_two_cases x with rfl | rfl <;> rcases fin_two_cases y with rfl | rfl
      · exact ⟨fun _ ↦ R.rel_refl _, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h01⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (R.le_of_rel h) (by decide)⟩
      · exact ⟨fun _ ↦ R.rel_refl _, fun _ ↦ rfl⟩
  · cases b <;> simp

/-- Unconditional verification of `GridMaxExtendableConjecture` at `n = 0`: both sides equal
`2`. -/
theorem card_isBotRowMax_zero :
    Fintype.card { R : TransferOrder (Fin 2 × Fin 1) // R.IsBotRowMax } =
      Nat.rootedSubtreeCount 2 := by
  rw [Fintype.card_congr isBotRowMaxZeroEquivBool, Fintype.card_bool, Nat.rootedSubtreeCount_two]

/-- Unconditional top-row-minimal count at `n = 0`: equal to `Nat.rootedSubtreeCount 2 = 2`. -/
theorem card_isTopRowBot_zero :
    Fintype.card { R : TransferOrder (Fin 2 × Fin 1) // R.IsTopRowBot } =
      Nat.rootedSubtreeCount 2 := by
  rw [← card_isBotRowMax_eq_card_isTopRowBot 0, card_isBotRowMax_zero]

private def IsValidBotRowMaxCode (t : Bool × Bool × Bool × Bool) : Bool :=
  (!t.2.1 || t.2.2.2) && (!t.2.2.2 || t.1) && (!(t.1 && t.2.2.1) || t.2.2.2)

private lemma isValidBotRowMaxCode_iff {u v w d : Bool} :
    IsValidBotRowMaxCode (u, v, w, d) = true ↔
      (v = true → d = true) ∧ (d = true → u = true) ∧ (u = true → w = true → d = true) := by
  cases u <;> cases v <;> cases w <;> cases d <;> decide

private def botRowMaxRel (t : Bool × Bool × Bool × Bool) (x y : Fin 2 × Fin 2) : Prop :=
  x = y ∨
    (x = (0, 0) ∧ y = (0, 1)) ∨
    (t.1 = true ∧ x = (0, 0) ∧ y = (1, 0)) ∨
    (t.2.1 = true ∧ x = (0, 1) ∧ y = (1, 1)) ∨
    (t.2.2.1 = true ∧ x = (1, 0) ∧ y = (1, 1)) ∨
    (t.2.2.2 = true ∧ x = (0, 0) ∧ y = (1, 1))

private lemma botRowMaxRel_le {t : Bool × Bool × Bool × Bool} {x y : Fin 2 × Fin 2}
    (h : botRowMaxRel t x y) : x ≤ y := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact le_rfl
  all_goals decide

private lemma botRowMaxRel_trans {t : Bool × Bool × Bool × Bool}
    (ht : IsValidBotRowMaxCode t = true) {x y z : Fin 2 × Fin 2}
    (hxy : botRowMaxRel t x y) (hyz : botRowMaxRel t y z) :
    botRowMaxRel t x z := by
  rcases t with ⟨u, v, w, d⟩
  obtain ⟨hvd, _, huwd⟩ := isValidBotRowMaxCode_iff.mp ht
  rcases hxy with rfl | hxy
  · exact hyz
  rcases hyz with rfl | hyz
  · exact Or.inr hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · rcases hyz with ⟨hy, _⟩ | ⟨_, hy, _⟩ | ⟨hv, _, rfl⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩
    · simp at hy
    · simp at hy
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvd hv, rfl, rfl⟩))))
    · simp at hy
    · simp at hy
  · rcases hyz with ⟨hy, _⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩ | ⟨hw, _, rfl⟩ | ⟨_, hy, _⟩
    · simp at hy
    · simp at hy
    · simp at hy
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨huwd hu hw, rfl, rfl⟩))))
    · simp at hy
  all_goals
    rcases hyz with ⟨hy, _⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩ <;> simp at hy

private lemma botRowMaxRel_restrict_inf {t : Bool × Bool × Bool × Bool}
    (ht : IsValidBotRowMaxCode t = true) {x y z : Fin 2 × Fin 2}
    (hxy : botRowMaxRel t x y) (hzy : z ≤ y) :
    botRowMaxRel t (x ⊓ z) z := by
  rcases t with ⟨u, v, w, d⟩
  obtain ⟨hvd, hdu, _⟩ := isValidBotRowMaxCode_iff.mp ht
  rcases hxy with rfl | hxy
  · rw [inf_eq_right.mpr hzy]; exact Or.inl rfl
  rcases z with ⟨z1, z2⟩
  rcases fin_two_cases z1 with rfl | rfl <;> rcases fin_two_cases z2 with rfl | rfl
  · have hbot : x ⊓ (0, 0) = (0, 0) := eq_bot_iff.mpr inf_le_right
    rw [hbot]; exact Or.inl rfl
  · rcases hxy with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨by decide, rfl⟩)
    · exact Or.inr (Or.inl ⟨by decide, rfl⟩)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl ⟨by decide, rfl⟩)
    · exact Or.inr (Or.inl ⟨by decide, rfl⟩)
  · rcases hxy with ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩ | ⟨hv, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨hd, rfl, rfl⟩
    · exact absurd hzy (by decide)
    · exact Or.inr (Or.inr (Or.inl ⟨hu, by decide, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hdu (hvd hv), by decide, rfl⟩))
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inr (Or.inl ⟨hdu hd, by decide, rfl⟩))
  · have hy : y = (1, 1) := le_antisymm le_top hzy
    subst hy
    have htop : x ⊓ (1, 1) = x := inf_top_eq x
    rw [htop]; exact Or.inr hxy

private lemma botRowMaxRel_refl (t : Bool × Bool × Bool × Bool) (x : Fin 2 × Fin 2) :
    botRowMaxRel t x x :=
  Or.inl rfl

private def ofBotRowMaxCode
    (t : { t : Bool × Bool × Bool × Bool // IsValidBotRowMaxCode t = true }) :
    { R : TransferOrder (Fin 2 × Fin 2) // R.IsBotRowMax } :=
  ⟨mkOfInf (botRowMaxRel t.1) botRowMaxRel_le (botRowMaxRel_refl t.1)
      (botRowMaxRel_trans t.2) (botRowMaxRel_restrict_inf t.2),
    isBotRowMax_iff _ |>.mpr fun b ↦
      (mkOfInf_rel (botRowMaxRel t.1) botRowMaxRel_le (botRowMaxRel_refl t.1)
        (botRowMaxRel_trans t.2) (botRowMaxRel_restrict_inf t.2) _ _).mpr <| by
        rcases fin_two_cases b with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl rfl⟩

private lemma ofBotRowMaxCode_rel
    (t : { t : Bool × Bool × Bool × Bool // IsValidBotRowMaxCode t = true })
    (x y : Fin 2 × Fin 2) :
    (ofBotRowMaxCode t).1.rel x y ↔ botRowMaxRel t.1 x y :=
  mkOfInf_rel (botRowMaxRel t.1) botRowMaxRel_le (botRowMaxRel_refl t.1)
    (botRowMaxRel_trans t.2) (botRowMaxRel_restrict_inf t.2) x y

private noncomputable def isBotRowMaxOneEquivCode :
    { R : TransferOrder (Fin 2 × Fin 2) // R.IsBotRowMax } ≃
      { t : Bool × Bool × Bool × Bool // IsValidBotRowMaxCode t = true } := by
  classical
  refine
    { toFun := fun R ↦ ⟨(decide (R.1.rel (0, 0) (1, 0)), decide (R.1.rel (0, 1) (1, 1)),
          decide (R.1.rel (1, 0) (1, 1)), decide (R.1.rel (0, 0) (1, 1))), ?_⟩
      invFun := ofBotRowMaxCode
      left_inv := fun ⟨R, hR⟩ ↦ Subtype.ext <| ext_rel_iff.mpr fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ?_
      right_inv := fun ⟨⟨u, v, w, d⟩, ht⟩ ↦ Subtype.ext <| ?_ }
  · rw [isValidBotRowMaxCode_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun hv ↦ R.1.rel_trans ((isBotRowMax_iff R.1).mp R.2 0) hv,
      fun hd ↦ rel_of_le_of_rel R.1 (by decide) (by decide) hd,
      fun hu hw ↦ R.1.rel_trans hu hw⟩
  · rw [ofBotRowMaxCode_rel]
    have h01 : R.rel (0, 0) (0, 1) := (isBotRowMax_iff R).mp hR 0
    rcases fin_two_cases a1 with rfl | rfl <;> rcases fin_two_cases a2 with rfl | rfl <;>
      rcases fin_two_cases b1 with rfl | rfl <;> rcases fin_two_cases b2 with rfl | rfl
    · exact ⟨fun _ ↦ R.rel_refl _, fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun _ ↦ h01, fun _ ↦ Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · simp [botRowMaxRel]
    · simp [botRowMaxRel]
    · exact ⟨fun h ↦ absurd (botRowMaxRel_le h) (by decide),
        fun h ↦ absurd (R.le_of_rel h) (by decide)⟩
    · exact ⟨fun _ ↦ R.rel_refl _, fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun h ↦ absurd (botRowMaxRel_le h) (by decide),
        fun h ↦ absurd (R.le_of_rel h) (by decide)⟩
    · simp [botRowMaxRel]
    · exact ⟨fun h ↦ absurd (botRowMaxRel_le h) (by decide),
        fun h ↦ absurd (R.le_of_rel h) (by decide)⟩
    · exact ⟨fun h ↦ absurd (botRowMaxRel_le h) (by decide),
        fun h ↦ absurd (R.le_of_rel h) (by decide)⟩
    · exact ⟨fun _ ↦ R.rel_refl _, fun _ ↦ Or.inl rfl⟩
    · simp [botRowMaxRel]
    · exact ⟨fun h ↦ absurd (botRowMaxRel_le h) (by decide),
        fun h ↦ absurd (R.le_of_rel h) (by decide)⟩
    · exact ⟨fun h ↦ absurd (botRowMaxRel_le h) (by decide),
        fun h ↦ absurd (R.le_of_rel h) (by decide)⟩
    · exact ⟨fun h ↦ absurd (botRowMaxRel_le h) (by decide),
        fun h ↦ absurd (R.le_of_rel h) (by decide)⟩
    · exact ⟨fun _ ↦ R.rel_refl _, fun _ ↦ Or.inl rfl⟩
  · have h1 : decide ((ofBotRowMaxCode ⟨(u, v, w, d), ht⟩).1.rel (0, 0) (1, 0)) = u := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ofBotRowMaxCode_rel]; simp [botRowMaxRel]
    have h2 : decide ((ofBotRowMaxCode ⟨(u, v, w, d), ht⟩).1.rel (0, 1) (1, 1)) = v := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ofBotRowMaxCode_rel]; simp [botRowMaxRel]
    have h3 : decide ((ofBotRowMaxCode ⟨(u, v, w, d), ht⟩).1.rel (1, 0) (1, 1)) = w := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ofBotRowMaxCode_rel]; simp [botRowMaxRel]
    have h4 : decide ((ofBotRowMaxCode ⟨(u, v, w, d), ht⟩).1.rel (0, 0) (1, 1)) = d := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ofBotRowMaxCode_rel]; simp [botRowMaxRel]
    simp only [h1, h2, h3, h4]

private lemma card_validBotRowMaxCode :
    Fintype.card { t : Bool × Bool × Bool × Bool // IsValidBotRowMaxCode t = true } = 7 := by
  decide

/-- Unconditional verification of `GridMaxExtendableConjecture` at `n = 1`: both sides equal
`7`. -/
theorem card_isBotRowMax_one :
    Fintype.card { R : TransferOrder (Fin 2 × Fin 2) // R.IsBotRowMax } =
      Nat.rootedSubtreeCount 3 := by
  rw [Fintype.card_congr isBotRowMaxOneEquivCode, card_validBotRowMaxCode,
    Nat.rootedSubtreeCount_three]

/-- Unconditional top-row-minimal count at `n = 1`: equal to `Nat.rootedSubtreeCount 3 = 7`. -/
theorem card_isTopRowBot_one :
    Fintype.card { R : TransferOrder (Fin 2 × Fin 2) // R.IsTopRowBot } =
      Nat.rootedSubtreeCount 3 := by
  rw [← card_isBotRowMax_eq_card_isTopRowBot 1, card_isBotRowMax_one]

end Order.TransferOrder
