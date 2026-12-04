module

public import PaperLib.Order.Domain.ChainComplete
public import PaperLib.Order.Domain.OmegaCpo
public import Mathlib.Order.OmegaCompletePartialOrder

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Countable Chain Completeness and the Tarski–Kantorovich Fixed-Point Principle

This module develops countable chain completeness (`Order.IsCountableChainComplete`), sequential
infimum completeness (`Order.IsSeqInfComplete`), equivalence of countable chain completeness with
`Order.IsOmegaCpo` (`PaperLib.Order.Domain.OmegaCpo`), countable-chain continuity
(`Order.IsCountableChainContinuous`), sequential supremum and infimum continuity
(`Order.IsSeqSupContinuous`, `Order.IsSeqInfContinuous`), the Tarski–Kantorovich fixed-point
principle above a post-fixed seed (and its dual greatest-fixed-point principle below a pre-fixed
seed), and the Jachymski–Gajek–Pokarowski finite-fibre characterization of $\supseteq$-continuity
for direct image operators on power sets.

## Main declarations

- `Order.IsCountableChainComplete`, `Order.IsSeqInfComplete`: mixin classes for suprema of nonempty
  countable chains and infima of antitone sequences, bridging to `Order.IsOmegaCpo`,
  `Order.isCountableChainComplete_iff_isOmegaCpo`, `Order.countableChainSup`, `Order.seqSup`,
  `Order.seqInf`, instances from `Order.IsChainComplete`, `CompleteLattice`, and
  `OmegaCompletePartialOrder`, and `Order.IsOmegaCpo.toOmegaCompletePartialOrder`.
- `Order.IsCountableChainContinuous`, `Order.IsSeqSupContinuous`, `Order.IsSeqInfContinuous`:
  predicates for preservation of suprema of nonempty countable chains and monotone sequences (and
  infima of antitone sequences), with `Order.IsCountableChainContinuous.monotone`,
  `Order.IsCountableChainContinuous.of_scottContinuous`,
  `Order.IsSeqSupContinuous.of_scottContinuous`,
  `Order.isCountableChainContinuous_iff_isSeqSupContinuous`, and
  `Order.isSeqSupContinuous_iff_ωScottContinuous`.
- `Order.monotone_iterate_of_le_map`, `Order.isFixedPt_of_isLUB_iterate`,
  `Order.isLeast_prefixedPoint_of_isLUB_iterate`, `Order.isLeast_fixedPoint_of_isLUB_iterate`,
  `Order.iterateSup`, `Order.isFixedPt_iterateSup`, `Order.isLeast_prefixedPoint_iterateSup`,
  `Order.isLeast_fixedPoint_iterateSup`, `Order.isLeast_fixedPoint_of_isCountableChainContinuous`:
  **Tarski–Kantorovich Fixed-Point Principle** on partial orders.
- `Order.antitone_iterate_of_map_le`, `Order.isGreatest_fixedPoint_of_antitone_isGLB`,
  `Order.iterateInf`, `Order.isFixedPt_iterateInf`, `Order.isGreatest_postfixedPoint_iterateInf`,
  `Order.isGreatest_fixedPoint_of_isSeqInfContinuous`: dual antitone / greatest-fixed-point
  Tarski–Kantorovich theorems below a pre-fixed seed `F a ≤ a`.
- `Set.forall_antitone_image_iInter_eq_iff_finite_preimage`,
  `Set.isSeqInfContinuous_image_iff_finite_preimage`,
  `Set.isCountableChainContinuous_orderDual_image_iff_finite_preimage`:
  **Jachymski–Gajek–Pokarowski Theorem** characterizing preservation of decreasing countable
  intersections (equivalently $\supseteq$-continuity) of `A ↦ f '' A` by finiteness of fibres.
- Concrete nontrivial positive and negative benchmark witnesses on
  `Set.Iio (Cardinal.aleph 1).ord`, `Set ℕ`, and `WithTop ℕ`.
-/

@[expose] public section

open Set Function Cardinal

namespace Order

/-! ### Countable Chain Completeness and Sequential Completeness -/

/-- A preorder `P` is *countably chain-complete* if every nonempty countable chain `C : Set P`
admits a least upper bound in `P`. -/
class IsCountableChainComplete (P : Type*) [Preorder P] : Prop where
  /-- Every nonempty countable chain has a least upper bound. -/
  exists_isLUB :
    ∀ ⦃C : Set P⦄, C.Nonempty → C.Countable → IsChain (· ≤ ·) C → ∃ u : P, IsLUB C u

/-- A preorder `P` is *sequentially infimum-complete* if the range of every antitone sequence
`c : ℕ → P` admits a greatest lower bound in `P`. -/
class IsSeqInfComplete (P : Type*) [Preorder P] : Prop where
  /-- Every antitone `ℕ`-indexed sequence has a greatest lower bound. -/
  exists_isGLB : ∀ ⦃c : ℕ → P⦄, Antitone c → ∃ v : P, IsGLB (Set.range c) v

section CompletenessDefs

variable {P Q : Type*} [Preorder P] [Preorder Q]

@[simp, grind =]
theorem isCountableChainComplete_iff : IsCountableChainComplete P ↔
    ∀ ⦃C : Set P⦄, C.Nonempty → C.Countable → IsChain (· ≤ ·) C → ∃ u : P, IsLUB C u :=
  ⟨fun h ↦ h.exists_isLUB, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isSeqInfComplete_iff :
    IsSeqInfComplete P ↔ ∀ ⦃c : ℕ → P⦄, Antitone c → ∃ v : P, IsGLB (Set.range c) v :=
  ⟨fun h ↦ h.exists_isGLB, fun h ↦ ⟨h⟩⟩

/-- Choose a least upper bound of a nonempty countable chain in a countably chain-complete
preorder. -/
noncomputable def countableChainSup [IsCountableChainComplete P] (C : Set P) (hne : C.Nonempty)
    (hcnt : C.Countable) (hchain : IsChain (· ≤ ·) C) : P :=
  (IsCountableChainComplete.exists_isLUB hne hcnt hchain).choose

theorem countableChainSup_def [IsCountableChainComplete P] (C : Set P) (hne : C.Nonempty)
    (hcnt : C.Countable) (hchain : IsChain (· ≤ ·) C) :
    countableChainSup C hne hcnt hchain =
      (IsCountableChainComplete.exists_isLUB hne hcnt hchain).choose := rfl

/-- `Order.countableChainSup C hne hcnt hchain` is a least upper bound of `C`. -/
theorem isLUB_countableChainSup [IsCountableChainComplete P] {C : Set P} (hne : C.Nonempty)
    (hcnt : C.Countable) (hchain : IsChain (· ≤ ·) C) :
    IsLUB C (countableChainSup C hne hcnt hchain) :=
  (IsCountableChainComplete.exists_isLUB hne hcnt hchain).choose_spec

/-- Choose a least upper bound of a monotone sequence in an `ω`-cpo (`Order.IsOmegaCpo P`). -/
noncomputable def seqSup (hP : IsOmegaCpo P) (c : ℕ → P) (hc : Monotone c) : P :=
  (hP.exists_isLUB_of_monotone hc).choose

theorem seqSup_def (hP : IsOmegaCpo P) (c : ℕ → P) (hc : Monotone c) :
    seqSup hP c hc = (hP.exists_isLUB_of_monotone hc).choose := rfl

/-- `Order.seqSup hP c hc` is a least upper bound of `Set.range c`. -/
theorem isLUB_seqSup (hP : IsOmegaCpo P) {c : ℕ → P} (hc : Monotone c) :
    IsLUB (Set.range c) (seqSup hP c hc) :=
  (hP.exists_isLUB_of_monotone hc).choose_spec

/-- Choose a greatest lower bound of an antitone sequence in a sequentially infimum-complete
preorder. -/
noncomputable def seqInf [IsSeqInfComplete P] (c : ℕ → P) (hc : Antitone c) : P :=
  (IsSeqInfComplete.exists_isGLB hc).choose

theorem seqInf_def [IsSeqInfComplete P] (c : ℕ → P) (hc : Antitone c) :
    seqInf c hc = (IsSeqInfComplete.exists_isGLB hc).choose := rfl

/-- `Order.seqInf c hc` is a greatest lower bound of `Set.range c`. -/
theorem isGLB_seqInf [IsSeqInfComplete P] {c : ℕ → P} (hc : Antitone c) :
    IsGLB (Set.range c) (seqInf c hc) :=
  (IsSeqInfComplete.exists_isGLB hc).choose_spec

/-- Every chain-complete preorder is countably chain-complete. -/
instance instIsCountableChainCompleteOfIsChainComplete [IsChainComplete P] :
    IsCountableChainComplete P where
  exists_isLUB _ hne _ hchain := IsChainComplete.exists_isLUB hne hchain

/-- Every countably chain-complete preorder is an `ω`-cpo (`Order.IsOmegaCpo P`). -/
theorem IsCountableChainComplete.isOmegaCpo [IsCountableChainComplete P] : IsOmegaCpo P :=
  fun _ hc ↦
    IsCountableChainComplete.exists_isLUB (Set.range_nonempty _) (Set.countable_range _)
      hc.isChain_range

/-- Every `ω`-cpo is countably chain-complete, using countable directed cofinality
(`Order.exists_monotone_cofinal_of_countable_directedOn`). -/
theorem IsOmegaCpo.isCountableChainComplete (hP : IsOmegaCpo P) : IsCountableChainComplete P where
  exists_isLUB C hne hcnt hchain := by
    obtain ⟨c, hmono, hcC, hcof⟩ :=
      exists_monotone_cofinal_of_countable_directedOn hne hchain.directedOn hcnt
    obtain ⟨u, hu⟩ := hP.exists_isLUB_of_monotone hmono
    refine ⟨u, fun x hxC ↦ ?_, fun b hb ↦ hu.2 (by rintro _ ⟨n, rfl⟩; exact hb (hcC n))⟩
    obtain ⟨n, hxn⟩ := hcof x hxC
    exact hxn.trans (hu.1 ⟨n, rfl⟩)

/-- On any preorder, nonempty countable chain completeness is equivalent to `Order.IsOmegaCpo`. -/
theorem isCountableChainComplete_iff_isOmegaCpo : IsCountableChainComplete P ↔ IsOmegaCpo P :=
  ⟨fun _ ↦ IsCountableChainComplete.isOmegaCpo, fun hP ↦ hP.isCountableChainComplete⟩

/-- `P` is sequentially infimum-complete if and only if `Pᵒᵈ` is an `ω`-cpo. -/
theorem isSeqInfComplete_iff_orderDual_isOmegaCpo : IsSeqInfComplete P ↔ IsOmegaCpo Pᵒᵈ := by
  simp only [isSeqInfComplete_iff, isOmegaCpo_iff]
  exact ⟨fun h c hc ↦ let ⟨v, hv⟩ := h (c := fun n ↦ OrderDual.ofDual (c n)) hc
      ⟨OrderDual.toDual v, hv⟩,
    fun h c hc ↦ let ⟨u, hu⟩ := h (fun n ↦ OrderDual.toDual (c n)) hc
      ⟨OrderDual.ofDual u, hu⟩⟩

/-- If `P` is sequentially infimum-complete, then `Pᵒᵈ` is an `ω`-cpo. -/
theorem IsSeqInfComplete.isOmegaCpo_orderDual [IsSeqInfComplete P] : IsOmegaCpo Pᵒᵈ :=
  isSeqInfComplete_iff_orderDual_isOmegaCpo.mp ‹_›

/-- Dual bridge: if `P` is an `ω`-cpo, then `Pᵒᵈ` is sequentially infimum-complete. -/
theorem IsOmegaCpo.isSeqInfComplete_orderDual (hP : IsOmegaCpo P) : IsSeqInfComplete Pᵒᵈ where
  exists_isGLB c hc :=
    let ⟨u, hu⟩ := hP.exists_isLUB_of_monotone (α := fun n ↦ OrderDual.ofDual (c n)) hc
    ⟨OrderDual.toDual u, hu⟩

/-- Countable chain completeness transfers across an order isomorphism. -/
theorem IsCountableChainComplete.of_orderIso [IsCountableChainComplete P] (e : P ≃o Q) :
    IsCountableChainComplete Q :=
  ((OrderIso.isOmegaCpo_iff e).mp IsCountableChainComplete.isOmegaCpo).isCountableChainComplete

/-- Sequential infimum completeness transfers across an order isomorphism. -/
theorem IsSeqInfComplete.of_orderIso [IsSeqInfComplete P] (e : P ≃o Q) : IsSeqInfComplete Q :=
  isSeqInfComplete_iff_orderDual_isOmegaCpo.mpr
    ((OrderIso.isOmegaCpo_iff e.dual).mp IsSeqInfComplete.isOmegaCpo_orderDual)

end CompletenessDefs

section OmegaCPOBridge

/-- Every `OmegaCompletePartialOrder` satisfies `Order.IsOmegaCpo`. -/
theorem isOmegaCpo_of_omegaCompletePartialOrder {P : Type*} [OmegaCompletePartialOrder P] :
    IsOmegaCpo P := fun c hc ↦
  ⟨OmegaCompletePartialOrder.ωSup ⟨c, hc⟩, OmegaCompletePartialOrder.isLUB_range_ωSup ⟨c, hc⟩⟩

/-- Every `OmegaCompletePartialOrder` is countably chain-complete. -/
instance instIsCountableChainCompleteOfOmegaCompletePartialOrder {P : Type*}
    [OmegaCompletePartialOrder P] : IsCountableChainComplete P :=
  isOmegaCpo_of_omegaCompletePartialOrder.isCountableChainComplete

/-- Every complete lattice is sequentially infimum-complete. -/
instance instIsSeqInfCompleteOfCompleteLattice {L : Type*} [CompleteLattice L] :
    IsSeqInfComplete L where
  exists_isGLB c _ := ⟨sInf (Set.range c), isGLB_sInf (Set.range c)⟩

/-- Construct an `OmegaCompletePartialOrder` structure from `[PartialOrder P]` and
`Order.IsOmegaCpo` by choosing the least upper bound of each `ω`-chain. -/
@[instance_reducible]
noncomputable def IsOmegaCpo.toOmegaCompletePartialOrder (P : Type*) [PartialOrder P]
    (hP : IsOmegaCpo P) : OmegaCompletePartialOrder P where
  ωSup c := seqSup hP c c.monotone
  le_ωSup c i := (isLUB_seqSup hP c.monotone).1 ⟨i, rfl⟩
  ωSup_le c _ hx := (isLUB_seqSup hP c.monotone).2 (by rintro _ ⟨i, rfl⟩; exact hx i)

/-- On any partial order, `Order.IsOmegaCpo P` is equivalent to the existence of an
`OmegaCompletePartialOrder P` structure extending its partial order. -/
theorem isOmegaCpo_iff_exists_omegaCompletePartialOrder {P : Type*} [ip : PartialOrder P] :
    IsOmegaCpo P ↔ ∃ inst : OmegaCompletePartialOrder P, inst.toPartialOrder = ip := by
  refine ⟨fun h ↦ ⟨IsOmegaCpo.toOmegaCompletePartialOrder P h, rfl⟩, ?_⟩
  rintro ⟨inst, hinst⟩
  have h : @IsOmegaCpo P inst.toPartialOrder.toPreorder :=
    @isOmegaCpo_of_omegaCompletePartialOrder P inst
  rwa [hinst] at h

end OmegaCPOBridge

/-! ### Countable-Chain Continuity and Sequential Continuity -/

section ContinuityDefs

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- A map `F : P → Q` between preorders is *countable-chain-continuous* if for every nonempty
countable chain `C : Set P` and every least upper bound `u` of `C`, `F u` is a least upper bound of
`F '' C`. -/
def IsCountableChainContinuous (F : P → Q) : Prop :=
  ∀ ⦃C : Set P⦄ ⦃u : P⦄,
    C.Nonempty → C.Countable → IsChain (· ≤ ·) C → IsLUB C u → IsLUB (F '' C) (F u)

theorem isCountableChainContinuous_def (F : P → Q) :
    IsCountableChainContinuous F = (∀ ⦃C : Set P⦄ ⦃u : P⦄,
      C.Nonempty → C.Countable → IsChain (· ≤ ·) C → IsLUB C u → IsLUB (F '' C) (F u)) := rfl

@[simp, grind =]
theorem isCountableChainContinuous_iff {F : P → Q} :
    IsCountableChainContinuous F ↔ ∀ ⦃C : Set P⦄ ⦃u : P⦄,
      C.Nonempty → C.Countable → IsChain (· ≤ ·) C → IsLUB C u → IsLUB (F '' C) (F u) := Iff.rfl

/-- A map `F : P → Q` between preorders is *sequentially supremum-continuous* if `F` is monotone
and preserves least upper bounds of monotone `ℕ`-sequences. -/
def IsSeqSupContinuous (F : P → Q) : Prop :=
  Monotone F ∧
    ∀ ⦃c : ℕ → P⦄ ⦃u : P⦄, Monotone c → IsLUB (Set.range c) u → IsLUB (Set.range (F ∘ c)) (F u)

theorem isSeqSupContinuous_def (F : P → Q) :
    IsSeqSupContinuous F = (Monotone F ∧ ∀ ⦃c : ℕ → P⦄ ⦃u : P⦄,
      Monotone c → IsLUB (Set.range c) u → IsLUB (Set.range (F ∘ c)) (F u)) := rfl

@[simp, grind =]
theorem isSeqSupContinuous_iff {F : P → Q} :
    IsSeqSupContinuous F ↔ Monotone F ∧ ∀ ⦃c : ℕ → P⦄ ⦃u : P⦄,
      Monotone c → IsLUB (Set.range c) u → IsLUB (Set.range (F ∘ c)) (F u) := Iff.rfl

/-- A map `F : P → Q` between preorders is *sequentially infimum-continuous* if `F` is monotone
and preserves greatest lower bounds of antitone `ℕ`-sequences. -/
def IsSeqInfContinuous (F : P → Q) : Prop :=
  Monotone F ∧
    ∀ ⦃c : ℕ → P⦄ ⦃v : P⦄, Antitone c → IsGLB (Set.range c) v → IsGLB (Set.range (F ∘ c)) (F v)

theorem isSeqInfContinuous_def (F : P → Q) :
    IsSeqInfContinuous F = (Monotone F ∧ ∀ ⦃c : ℕ → P⦄ ⦃v : P⦄,
      Antitone c → IsGLB (Set.range c) v → IsGLB (Set.range (F ∘ c)) (F v)) := rfl

@[simp, grind =]
theorem isSeqInfContinuous_iff {F : P → Q} :
    IsSeqInfContinuous F ↔ Monotone F ∧ ∀ ⦃c : ℕ → P⦄ ⦃v : P⦄,
      Antitone c → IsGLB (Set.range c) v → IsGLB (Set.range (F ∘ c)) (F v) := Iff.rfl

/-- Every countable-chain-continuous map is monotone, proved by testing the two-element chain
`{x, y}` for `x ≤ y`. -/
theorem IsCountableChainContinuous.monotone {F : P → Q} (hF : IsCountableChainContinuous F) :
    Monotone F := by
  intro x y hxy
  have hchain : IsChain (· ≤ ·) ({x, y} : Set P) := by
    rintro a (rfl | rfl) b (rfl | rfl) _ <;>
      first | exact Or.inl le_rfl | exact Or.inl hxy | exact Or.inr hxy
  have hlub : IsLUB ({x, y} : Set P) y :=
    ⟨by rintro a (rfl | rfl); exacts [hxy, le_rfl], fun _ hb ↦ hb (Or.inr rfl)⟩
  exact (hF ⟨x, Or.inl rfl⟩ ((Set.finite_singleton y).insert x).countable hchain hlub).1
    (Set.mem_image_of_mem F (Or.inl rfl))

/-- Monotone extraction from `Order.IsSeqSupContinuous`. -/
theorem IsSeqSupContinuous.monotone {F : P → Q} (hF : IsSeqSupContinuous F) : Monotone F := hF.1

/-- Monotone extraction from `Order.IsSeqInfContinuous`. -/
theorem IsSeqInfContinuous.monotone {F : P → Q} (hF : IsSeqInfContinuous F) : Monotone F := hF.1

/-- Countable-chain continuity is equivalent to sequential supremum continuity on arbitrary
preorders. -/
theorem isCountableChainContinuous_iff_isSeqSupContinuous {F : P → Q} :
    IsCountableChainContinuous F ↔ IsSeqSupContinuous F := by
  refine ⟨fun hF ↦ ⟨hF.monotone, fun c u hc hlub ↦ ?_⟩,
    fun ⟨hmono, hseq⟩ C u hne hcnt hchain hlub ↦ ?_⟩
  · rw [Set.range_comp]
    exact hF (Set.range_nonempty c) (Set.countable_range c) hc.isChain_range hlub
  · obtain ⟨c, hc_mono, hcC, hcof⟩ :=
      exists_monotone_cofinal_of_countable_directedOn hne hchain.directedOn hcnt
    have hlub_c : IsLUB (Set.range c) u := by
      refine ⟨by rintro _ ⟨n, rfl⟩; exact hlub.1 (hcC n), fun b hb ↦ hlub.2 fun x hxC ↦ ?_⟩
      obtain ⟨n, hxn⟩ := hcof x hxC
      exact hxn.trans (hb ⟨n, rfl⟩)
    have hFc : IsLUB (Set.range (F ∘ c)) (F u) := hseq hc_mono hlub_c
    exact ⟨by rintro _ ⟨x, hxC, rfl⟩; exact hmono (hlub.1 hxC),
      fun q hq ↦ hFc.2 (by rintro _ ⟨n, rfl⟩; exact hq ⟨c n, hcC n, rfl⟩)⟩

/-- Every Scott-continuous map is countable-chain-continuous. -/
theorem IsCountableChainContinuous.of_scottContinuous {F : P → Q} (hF : ScottContinuous F) :
    IsCountableChainContinuous F :=
  fun _ _ hne _ hchain hlub ↦ hF hne hchain.directedOn hlub

/-- Every Scott-continuous map is sequentially supremum-continuous. -/
theorem IsSeqSupContinuous.of_scottContinuous {F : P → Q} (hF : ScottContinuous F) :
    IsSeqSupContinuous F :=
  isCountableChainContinuous_iff_isSeqSupContinuous.mp (.of_scottContinuous hF)

/-- The identity map is countable-chain-continuous. -/
theorem IsCountableChainContinuous.id : IsCountableChainContinuous (id : P → P) := by
  intro C u _ _ _ hlub; simpa using hlub

/-- Any constant map is countable-chain-continuous. -/
theorem IsCountableChainContinuous.const (q : Q) :
    IsCountableChainContinuous (fun _ : P ↦ q) := by
  intro C _ ⟨x, hx⟩ _ _ _
  have himg : (fun _ : P ↦ q) '' C = {q} :=
    Set.Subset.antisymm (by rintro _ ⟨_, _, rfl⟩; exact rfl) (by rintro _ rfl; exact ⟨x, hx, rfl⟩)
  rw [himg]; exact isLUB_singleton

/-- Countable-chain-continuous maps are closed under composition. -/
theorem IsCountableChainContinuous.comp {G : Q → R} {F : P → Q}
    (hG : IsCountableChainContinuous G) (hF : IsCountableChainContinuous F) :
    IsCountableChainContinuous (G ∘ F) := by
  intro C u hne hcnt hchain hlub
  have hFC_chain : IsChain (· ≤ ·) (F '' C) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
    exact (hchain.total hx hy).imp (hF.monotone ·) (hF.monotone ·)
  rw [Set.image_comp]
  exact hG (hne.image F) (hcnt.image F) hFC_chain (hF hne hcnt hchain hlub)

/-- Sequentially supremum-continuous maps are closed under composition. -/
theorem IsSeqSupContinuous.comp {G : Q → R} {F : P → Q}
    (hG : IsSeqSupContinuous G) (hF : IsSeqSupContinuous F) : IsSeqSupContinuous (G ∘ F) := by
  rw [← isCountableChainContinuous_iff_isSeqSupContinuous] at hG hF ⊢; exact hG.comp hF

/-- `F : P → Q` is sequentially infimum-continuous if and only if the dual map `Pᵒᵈ → Qᵒᵈ` is
sequentially supremum-continuous. -/
theorem isSeqInfContinuous_iff_orderDual_isSeqSupContinuous {F : P → Q} :
    IsSeqInfContinuous F ↔
      IsSeqSupContinuous (fun x : Pᵒᵈ ↦ OrderDual.toDual (F (OrderDual.ofDual x))) := by
  simp only [isSeqInfContinuous_iff, isSeqSupContinuous_iff]
  exact ⟨fun ⟨hm, hs⟩ ↦ ⟨fun _ _ h ↦ hm h,
      fun c u hc hl ↦ hs (c := fun n ↦ OrderDual.ofDual (c n)) (v := OrderDual.ofDual u) hc hl⟩,
    fun ⟨hm, hs⟩ ↦ ⟨fun _ _ h ↦ hm h,
      fun c v hc hg ↦ hs (c := fun n ↦ OrderDual.toDual (c n)) (u := OrderDual.toDual v) hc hg⟩⟩

/-- `F : P → Q` is sequentially infimum-continuous if and only if the dual map `Pᵒᵈ → Qᵒᵈ` is
countable-chain-continuous. -/
theorem isSeqInfContinuous_iff_orderDual_isCountableChainContinuous {F : P → Q} :
    IsSeqInfContinuous F ↔
      IsCountableChainContinuous (fun x : Pᵒᵈ ↦ OrderDual.toDual (F (OrderDual.ofDual x))) := by
  rw [isCountableChainContinuous_iff_isSeqSupContinuous,
    isSeqInfContinuous_iff_orderDual_isSeqSupContinuous]

/-- Sequentially infimum-continuous maps are closed under composition. -/
theorem IsSeqInfContinuous.comp {G : Q → R} {F : P → Q}
    (hG : IsSeqInfContinuous G) (hF : IsSeqInfContinuous F) : IsSeqInfContinuous (G ∘ F) := by
  rw [isSeqInfContinuous_iff_orderDual_isSeqSupContinuous] at hG hF ⊢; exact hG.comp hF

end ContinuityDefs

section OmegaScottBridge

variable {P Q : Type*} [OmegaCompletePartialOrder P] [OmegaCompletePartialOrder Q]

/-- Between `ω`-complete partial orders, sequential supremum continuity is equivalent to
`OmegaCompletePartialOrder.ωScottContinuous`. -/
theorem isSeqSupContinuous_iff_ωScottContinuous {F : P → Q} :
    IsSeqSupContinuous F ↔ OmegaCompletePartialOrder.ωScottContinuous F := by
  rw [isSeqSupContinuous_iff, OmegaCompletePartialOrder.ωScottContinuous_iff_monotone_map_ωSup]
  refine ⟨fun ⟨hmono, hseq⟩ ↦ ⟨hmono, fun c ↦ ?_⟩,
    fun ⟨hmono, hmap⟩ ↦ ⟨hmono, fun c u hc hlub ↦ ?_⟩⟩
  · exact OmegaCompletePartialOrder.ωSup_eq_of_isLUB
      (hseq c.monotone (OmegaCompletePartialOrder.isLUB_range_ωSup c))
  · let ch : OmegaCompletePartialOrder.Chain P := ⟨c, hc⟩
    rw [OmegaCompletePartialOrder.ωSup_eq_of_isLUB (c := ch) hlub, hmap ch]
    exact OmegaCompletePartialOrder.isLUB_range_ωSup (ch.map ⟨F, hmono⟩)

/-- Between `ω`-complete partial orders, countable-chain continuity is equivalent to
`OmegaCompletePartialOrder.ωScottContinuous`. -/
theorem isCountableChainContinuous_iff_ωScottContinuous {F : P → Q} :
    IsCountableChainContinuous F ↔ OmegaCompletePartialOrder.ωScottContinuous F :=
  isCountableChainContinuous_iff_isSeqSupContinuous.trans isSeqSupContinuous_iff_ωScottContinuous

end OmegaScottBridge

/-! ### The Tarski–Kantorovich Fixed-Point Principle -/

section TarskiKantorovichSup

/-- If `F : P → P` is monotone on a preorder `P` and `a ≤ F a`, then the Picard iterate sequence
`n ↦ F^[n] a` is monotone (`F^[n] a ≤ F^[n + 1] a` for all `n`). -/
theorem monotone_iterate_of_le_map {P : Type*} [Preorder P] {F : P → P} (hF : Monotone F) {a : P}
    (ha : a ≤ F a) : Monotone (fun n : ℕ ↦ F^[n] a) := hF.monotone_iterate_of_le_map ha

/-- Stepwise inequality `F^[n] a ≤ F^[n + 1] a` for a monotone map above a post-fixed seed
`a ≤ F a`. -/
theorem iterate_le_iterate_succ_of_le_map {P : Type*} [Preorder P] {F : P → P} (hF : Monotone F)
    {a : P} (ha : a ≤ F a) (n : ℕ) : F^[n] a ≤ F^[n + 1] a :=
  (monotone_iterate_of_le_map hF ha) (Nat.le_succ n)

/-- Every iterate `F^[n] a` of a monotone map starting at `a` lies below any pre-fixed point `q`
above `a` (`a ≤ q` and `F q ≤ q`). -/
theorem iterate_le_of_le_of_map_le {P : Type*} [Preorder P] {F : P → P} (hF : Monotone F)
    {a q : P} (haq : a ≤ q) (hq : F q ≤ q) (n : ℕ) : F^[n] a ≤ q := by
  induction n with
  | zero => exact haq
  | succ n ih => rw [Function.iterate_succ_apply']; exact (hF ih).trans hq

variable {P : Type*} [PartialOrder P]

/-- **Tarski–Kantorovich Fixed-Point Principle (direct `IsLUB` form)**: if `F : P → P` on a partial
order is sequentially supremum-continuous, `a ≤ F a`, and `u` is a least upper bound of
`{F^[n] a | n : ℕ}`, then `F u = u`. -/
theorem isFixedPt_of_isLUB_iterate {F : P → P} (hF : IsSeqSupContinuous F) {a u : P}
    (ha : a ≤ F a) (hu : IsLUB (Set.range fun n : ℕ ↦ F^[n] a) u) : IsFixedPt F u := by
  have hFu : IsLUB (Set.range fun n : ℕ ↦ F (F^[n] a)) (F u) :=
    hF.2 (monotone_iterate_of_le_map hF.monotone ha) hu
  refine le_antisymm (hFu.2 ?_) (hu.2 ?_)
  · rintro _ ⟨n, rfl⟩
    change F (F^[n] a) ≤ u; rw [← Function.iterate_succ_apply' F n a]; exact hu.1 ⟨n + 1, rfl⟩
  · rintro _ ⟨_ | k, rfl⟩
    · exact ha.trans (hFu.1 ⟨0, rfl⟩)
    · change F^[k + 1] a ≤ F u; rw [Function.iterate_succ_apply' F k a]; exact hFu.1 ⟨k, rfl⟩

/-- **Tarski–Kantorovich Least Pre-Fixed Point Theorem (direct `IsLUB` form)**: under the
hypotheses of `Order.isFixedPt_of_isLUB_iterate`, `u` is the least element of
`{p : P | a ≤ p ∧ F p ≤ p}`. -/
theorem isLeast_prefixedPoint_of_isLUB_iterate {F : P → P} (hF : IsSeqSupContinuous F) {a u : P}
    (ha : a ≤ F a) (hu : IsLUB (Set.range fun n : ℕ ↦ F^[n] a) u) :
    IsLeast {p : P | a ≤ p ∧ F p ≤ p} u :=
  ⟨⟨hu.1 ⟨0, rfl⟩, (isFixedPt_of_isLUB_iterate hF ha hu).le⟩, fun _ ⟨haq, hq⟩ ↦
    hu.2 (by rintro _ ⟨n, rfl⟩; exact iterate_le_of_le_of_map_le hF.monotone haq hq n)⟩

/-- **Tarski–Kantorovich Least Fixed Point Theorem (direct `IsLUB` form)**: under the hypotheses of
`Order.isFixedPt_of_isLUB_iterate`, `u` is the least fixed point of `F` in `{p : P | a ≤ p}`. -/
theorem isLeast_fixedPoint_of_isLUB_iterate {F : P → P} (hF : IsSeqSupContinuous F) {a u : P}
    (ha : a ≤ F a) (hu : IsLUB (Set.range fun n : ℕ ↦ F^[n] a) u) :
    IsLeast {p : P | a ≤ p ∧ IsFixedPt F p} u :=
  let hpre := isLeast_prefixedPoint_of_isLUB_iterate hF ha hu
  ⟨⟨hpre.1.1, isFixedPt_of_isLUB_iterate hF ha hu⟩, fun _ ⟨haq, hq⟩ ↦ hpre.2 ⟨haq, hq.le⟩⟩

/-- Chosen supremum of the Picard–Kleene iterate sequence `n ↦ F^[n] a` for a monotone map `F`
starting at a post-fixed seed `a ≤ F a` in an `ω`-cpo (`Order.IsOmegaCpo Q`). -/
noncomputable def iterateSup {Q : Type*} [Preorder Q] (hQ : IsOmegaCpo Q) (F : Q → Q)
    (hF : Monotone F) (a : Q) (ha : a ≤ F a) : Q :=
  seqSup hQ (fun n : ℕ ↦ F^[n] a) (monotone_iterate_of_le_map hF ha)

theorem iterateSup_def {Q : Type*} [Preorder Q] (hQ : IsOmegaCpo Q) (F : Q → Q)
    (hF : Monotone F) (a : Q) (ha : a ≤ F a) :
    iterateSup hQ F hF a ha =
      seqSup hQ (fun n : ℕ ↦ F^[n] a) (monotone_iterate_of_le_map hF ha) := rfl

/-- `Order.iterateSup hQ F hF a ha` is a least upper bound of `{F^[n] a | n : ℕ}`. -/
theorem isLUB_iterateSup {Q : Type*} [Preorder Q] (hQ : IsOmegaCpo Q) {F : Q → Q}
    (hF : Monotone F) {a : Q} (ha : a ≤ F a) :
    IsLUB (Set.range fun n : ℕ ↦ F^[n] a) (iterateSup hQ F hF a ha) :=
  isLUB_seqSup hQ (monotone_iterate_of_le_map hF ha)

/-- Each iterate `F^[n] a` lies below `Order.iterateSup hQ F hF a ha`. -/
theorem iterate_le_iterateSup {Q : Type*} [Preorder Q] (hQ : IsOmegaCpo Q) {F : Q → Q}
    (hF : Monotone F) {a : Q} (ha : a ≤ F a) (n : ℕ) : F^[n] a ≤ iterateSup hQ F hF a ha :=
  (isLUB_iterateSup hQ hF ha).1 ⟨n, rfl⟩

/-- The seed `a` lies below `Order.iterateSup hQ F hF a ha`. -/
theorem le_iterateSup {Q : Type*} [Preorder Q] (hQ : IsOmegaCpo Q) {F : Q → Q}
    (hF : Monotone F) {a : Q} (ha : a ≤ F a) : a ≤ iterateSup hQ F hF a ha :=
  iterate_le_iterateSup hQ hF ha 0

/-- **Tarski–Kantorovich Fixed-Point Theorem**: on an `ω`-complete partial order, if `F : P → P`
is sequentially supremum-continuous and `a ≤ F a`, then `Order.iterateSup hP F hF.monotone a ha` is
a fixed point of `F`. -/
theorem isFixedPt_iterateSup (hP : IsOmegaCpo P) {F : P → P} (hF : IsSeqSupContinuous F) {a : P}
    (ha : a ≤ F a) : IsFixedPt F (iterateSup hP F hF.monotone a ha) :=
  isFixedPt_of_isLUB_iterate hF ha (isLUB_iterateSup hP hF.monotone ha)

/-- **Tarski–Kantorovich Least Pre-Fixed Point Theorem**: on an `ω`-complete partial order,
`Order.iterateSup hP F hF.monotone a ha` is the least element of `{p : P | a ≤ p ∧ F p ≤ p}`. -/
theorem isLeast_prefixedPoint_iterateSup (hP : IsOmegaCpo P) {F : P → P}
    (hF : IsSeqSupContinuous F) {a : P} (ha : a ≤ F a) :
    IsLeast {p : P | a ≤ p ∧ F p ≤ p} (iterateSup hP F hF.monotone a ha) :=
  isLeast_prefixedPoint_of_isLUB_iterate hF ha (isLUB_iterateSup hP hF.monotone ha)

/-- **Tarski–Kantorovich Least Fixed Point Theorem**: on an `ω`-complete partial order,
`Order.iterateSup hP F hF.monotone a ha` is the least fixed point of `F` in `{p : P | a ≤ p}`. -/
theorem isLeast_fixedPoint_iterateSup (hP : IsOmegaCpo P) {F : P → P}
    (hF : IsSeqSupContinuous F) {a : P} (ha : a ≤ F a) :
    IsLeast {p : P | a ≤ p ∧ IsFixedPt F p} (iterateSup hP F hF.monotone a ha) :=
  isLeast_fixedPoint_of_isLUB_iterate hF ha (isLUB_iterateSup hP hF.monotone ha)

/-- Countable-chain version of the **Tarski–Kantorovich Fixed-Point Principle**: on a countably
chain-complete partial order, if `F : P → P` is countable-chain-continuous and `a ≤ F a`, then
there exists `u : P` that is both a least upper bound of `{F^[n] a | n : ℕ}` and the least fixed
point of `F` in `{p : P | a ≤ p}` (with `u ≤ q` for every `q` satisfying `a ≤ q` and `F q ≤ q`). -/
theorem isLeast_fixedPoint_of_isCountableChainContinuous [IsCountableChainComplete P] {F : P → P}
    (hF : IsCountableChainContinuous F) {a : P} (ha : a ≤ F a) :
    ∃ u : P, IsLUB (Set.range fun n : ℕ ↦ F^[n] a) u ∧
      IsLeast {p : P | a ≤ p ∧ F p ≤ p} u ∧ IsLeast {p : P | a ≤ p ∧ IsFixedPt F p} u := by
  have hω : IsOmegaCpo P := IsCountableChainComplete.isOmegaCpo
  have hseqF : IsSeqSupContinuous F := isCountableChainContinuous_iff_isSeqSupContinuous.mp hF
  exact ⟨iterateSup hω F hseqF.monotone a ha,
    isLUB_iterateSup hω hseqF.monotone ha,
    isLeast_prefixedPoint_iterateSup hω hseqF ha,
    isLeast_fixedPoint_iterateSup hω hseqF ha⟩

end TarskiKantorovichSup

/-! ### Dual Antitone / Greatest-Fixed-Point Tarski–Kantorovich Principle -/

section TarskiKantorovichInf

/-- If `F : P → P` is monotone on a preorder `P` and `F a ≤ a`, then the Picard iterate sequence
`n ↦ F^[n] a` is antitone (`F^[n + 1] a ≤ F^[n] a` for all `n`). -/
theorem antitone_iterate_of_map_le {P : Type*} [Preorder P] {F : P → P} (hF : Monotone F) {a : P}
    (ha : F a ≤ a) : Antitone (fun n : ℕ ↦ F^[n] a) := hF.dual.monotone_iterate_of_le_map ha

/-- Stepwise inequality `F^[n + 1] a ≤ F^[n] a` for a monotone map below a pre-fixed seed
`F a ≤ a`. -/
theorem iterate_succ_le_iterate_of_map_le {P : Type*} [Preorder P] {F : P → P} (hF : Monotone F)
    {a : P} (ha : F a ≤ a) (n : ℕ) : F^[n + 1] a ≤ F^[n] a :=
  (antitone_iterate_of_map_le hF ha) (Nat.le_succ n)

/-- Every post-fixed point `q ≤ F q` below `a` (`q ≤ a`) lies below every iterate `F^[n] a` of a
monotone map `F`. -/
theorem le_iterate_of_le_of_le_map {P : Type*} [Preorder P] {F : P → P} (hF : Monotone F)
    {a q : P} (hqa : q ≤ a) (hq : q ≤ F q) (n : ℕ) : q ≤ F^[n] a :=
  iterate_le_of_le_of_map_le (P := Pᵒᵈ) hF.dual hqa hq n

variable {P : Type*} [PartialOrder P]

/-- **Dual Tarski–Kantorovich Fixed-Point Principle (direct `IsGLB` form)**: if `F : P → P` on a
partial order is sequentially infimum-continuous, `F a ≤ a`, and `v` is a greatest lower bound of
`{F^[n] a | n : ℕ}`, then `F v = v`. -/
theorem isFixedPt_of_antitone_isGLB {F : P → P} (hF : IsSeqInfContinuous F) {a v : P}
    (ha : F a ≤ a) (hv : IsGLB (Set.range fun n : ℕ ↦ F^[n] a) v) : IsFixedPt F v := by
  have hFv : IsGLB (Set.range fun n : ℕ ↦ F (F^[n] a)) (F v) :=
    hF.2 (antitone_iterate_of_map_le hF.monotone ha) hv
  refine le_antisymm (hv.2 ?_) (hFv.2 ?_)
  · rintro _ ⟨_ | k, rfl⟩
    · exact (hFv.1 ⟨0, rfl⟩).trans ha
    · change F v ≤ F^[k + 1] a; rw [Function.iterate_succ_apply' F k a]; exact hFv.1 ⟨k, rfl⟩
  · rintro _ ⟨n, rfl⟩
    change v ≤ F (F^[n] a); rw [← Function.iterate_succ_apply' F n a]; exact hv.1 ⟨n + 1, rfl⟩

/-- **Dual Tarski–Kantorovich Greatest Post-Fixed Point Theorem (direct `IsGLB` form)**: under the
hypotheses of `Order.isFixedPt_of_antitone_isGLB`, `v` is the greatest element of
`{p : P | p ≤ a ∧ p ≤ F p}`. -/
theorem isGreatest_postfixedPoint_of_antitone_isGLB {F : P → P} (hF : IsSeqInfContinuous F)
    {a v : P} (ha : F a ≤ a) (hv : IsGLB (Set.range fun n : ℕ ↦ F^[n] a) v) :
    IsGreatest {p : P | p ≤ a ∧ p ≤ F p} v :=
  ⟨⟨hv.1 ⟨0, rfl⟩, (isFixedPt_of_antitone_isGLB hF ha hv).ge⟩, fun _ ⟨hqa, hq⟩ ↦
    hv.2 (by rintro _ ⟨n, rfl⟩; exact le_iterate_of_le_of_le_map hF.monotone hqa hq n)⟩

/-- **Dual Tarski–Kantorovich Greatest Fixed Point Theorem (direct `IsGLB` form)**: under the
hypotheses of `Order.isFixedPt_of_antitone_isGLB`, `v` is the greatest fixed point of `F` in
`{p : P | p ≤ a}`. -/
theorem isGreatest_fixedPoint_of_antitone_isGLB {F : P → P} (hF : IsSeqInfContinuous F) {a v : P}
    (ha : F a ≤ a) (hv : IsGLB (Set.range fun n : ℕ ↦ F^[n] a) v) :
    IsGreatest {p : P | p ≤ a ∧ IsFixedPt F p} v :=
  let hpost := isGreatest_postfixedPoint_of_antitone_isGLB hF ha hv
  ⟨⟨hpost.1.1, isFixedPt_of_antitone_isGLB hF ha hv⟩, fun _ ⟨hqa, hq⟩ ↦ hpost.2 ⟨hqa, hq.ge⟩⟩

/-- Chosen infimum of the antitone Picard–Kleene iterate sequence `n ↦ F^[n] a` for a monotone map
`F` starting at a pre-fixed seed `F a ≤ a` in a sequentially infimum-complete preorder. -/
noncomputable def iterateInf {Q : Type*} [Preorder Q] [IsSeqInfComplete Q] (F : Q → Q)
    (hF : Monotone F) (a : Q) (ha : F a ≤ a) : Q :=
  seqInf (fun n : ℕ ↦ F^[n] a) (antitone_iterate_of_map_le hF ha)

theorem iterateInf_def {Q : Type*} [Preorder Q] [IsSeqInfComplete Q] (F : Q → Q)
    (hF : Monotone F) (a : Q) (ha : F a ≤ a) :
    iterateInf F hF a ha = seqInf (fun n : ℕ ↦ F^[n] a) (antitone_iterate_of_map_le hF ha) := rfl

/-- `Order.iterateInf F hF a ha` is a greatest lower bound of `{F^[n] a | n : ℕ}`. -/
theorem isGLB_iterateInf {Q : Type*} [Preorder Q] [IsSeqInfComplete Q] {F : Q → Q}
    (hF : Monotone F) {a : Q} (ha : F a ≤ a) :
    IsGLB (Set.range fun n : ℕ ↦ F^[n] a) (iterateInf F hF a ha) :=
  isGLB_seqInf (antitone_iterate_of_map_le hF ha)

/-- `Order.iterateInf F hF a ha` lies below each iterate `F^[n] a`. -/
theorem iterateInf_le_iterate {Q : Type*} [Preorder Q] [IsSeqInfComplete Q] {F : Q → Q}
    (hF : Monotone F) {a : Q} (ha : F a ≤ a) (n : ℕ) : iterateInf F hF a ha ≤ F^[n] a :=
  (isGLB_iterateInf hF ha).1 ⟨n, rfl⟩

/-- `Order.iterateInf F hF a ha` lies below the seed `a`. -/
theorem iterateInf_le {Q : Type*} [Preorder Q] [IsSeqInfComplete Q] {F : Q → Q}
    (hF : Monotone F) {a : Q} (ha : F a ≤ a) : iterateInf F hF a ha ≤ a :=
  iterateInf_le_iterate hF ha 0

/-- **Dual Tarski–Kantorovich Fixed-Point Theorem**: on a sequentially infimum-complete partial
order, if `F : P → P` is sequentially infimum-continuous and `F a ≤ a`, then
`Order.iterateInf F hF.monotone a ha` is a fixed point of `F`. -/
theorem isFixedPt_iterateInf [IsSeqInfComplete P] {F : P → P} (hF : IsSeqInfContinuous F) {a : P}
    (ha : F a ≤ a) : IsFixedPt F (iterateInf F hF.monotone a ha) :=
  isFixedPt_of_antitone_isGLB hF ha (isGLB_iterateInf hF.monotone ha)

/-- **Dual Tarski–Kantorovich Greatest Post-Fixed Point Theorem**: on a sequentially
infimum-complete partial order, `Order.iterateInf F hF.monotone a ha` is the greatest element of
`{p : P | p ≤ a ∧ p ≤ F p}`. -/
theorem isGreatest_postfixedPoint_iterateInf [IsSeqInfComplete P] {F : P → P}
    (hF : IsSeqInfContinuous F) {a : P} (ha : F a ≤ a) :
    IsGreatest {p : P | p ≤ a ∧ p ≤ F p} (iterateInf F hF.monotone a ha) :=
  isGreatest_postfixedPoint_of_antitone_isGLB hF ha (isGLB_iterateInf hF.monotone ha)

/-- **Dual Tarski–Kantorovich Greatest Fixed Point Theorem**: on a sequentially infimum-complete
partial order, `Order.iterateInf F hF.monotone a ha` is the greatest fixed point of `F` in
`{p : P | p ≤ a}`. -/
theorem isGreatest_fixedPoint_of_isSeqInfContinuous [IsSeqInfComplete P] {F : P → P}
    (hF : IsSeqInfContinuous F) {a : P} (ha : F a ≤ a) :
    IsGreatest {p : P | p ≤ a ∧ IsFixedPt F p} (iterateInf F hF.monotone a ha) :=
  isGreatest_fixedPoint_of_antitone_isGLB hF ha (isGLB_iterateInf hF.monotone ha)

end TarskiKantorovichInf

end Order

/-! ### Jachymski–Gajek–Pokarowski Finite-Fibre Characterization of Direct-Image Continuity -/

namespace Set

section DirectImageFiniteFibres

variable {X Y : Type*}

private lemma isGLB_range_iInter {ι : Type*} (C : ι → Set X) :
    IsGLB (Set.range C) (⋂ i, C i) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact iInter_subset C i, fun _ hb ↦ subset_iInter fun i ↦ hb ⟨i, rfl⟩⟩

/-- If every fibre `f ⁻¹' {y}` of `f : X → Y` is finite, then `f` preserves countable intersections
of decreasing sequences `C : ℕ → Set X` (`Antitone C`). -/
theorem image_iInter_eq_of_antitone_of_finite_preimage {f : X → Y}
    (hfin : ∀ y : Y, (f ⁻¹' {y}).Finite) {C : ℕ → Set X} (hC : Antitone C) :
    f '' (⋂ n, C n) = ⋂ n, f '' C n := by
  refine Subset.antisymm (image_iInter_subset C f) fun y hy ↦ ?_
  classical
  let K : ℕ → Set X := fun n ↦ C n ∩ f ⁻¹' {y}
  have hK_ne : ∀ n, (K n).Nonempty := fun n ↦
    let ⟨x, hxC, hx_eq⟩ := mem_iInter.mp hy n; ⟨x, hxC, hx_eq⟩
  have hK_anti : Antitone K := fun _ _ hmn _ hx ↦ ⟨hC hmn hx.1, hx.2⟩
  have hK0_fin : (K 0).Finite := (hfin y).subset inter_subset_right
  have hK_inter_ne : (⋂ n, K n).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hex : ∀ x : ↥(K 0), ∃ n : ℕ, x.1 ∉ K n := fun x ↦ by
      by_contra hall; push Not at hall; exact hemp.subset (mem_iInter.mpr hall)
    choose idx hidx using hex
    let N : ℕ := hK0_fin.toFinset.attach.sup fun z ↦ idx ⟨z.1, hK0_fin.mem_toFinset.mp z.2⟩
    obtain ⟨w, hwN⟩ := hK_ne N
    have hw0 : w ∈ K 0 := hK_anti (Nat.zero_le N) hwN
    have hle : idx ⟨w, hw0⟩ ≤ N :=
      Finset.le_sup (f := fun z : {x // x ∈ hK0_fin.toFinset} ↦
        idx ⟨z.1, hK0_fin.mem_toFinset.mp z.2⟩)
        (Finset.mem_attach _ ⟨w, hK0_fin.mem_toFinset.mpr hw0⟩)
    exact hidx ⟨w, hw0⟩ (hK_anti hle hwN)
  obtain ⟨x, hx⟩ := hK_inter_ne
  exact ⟨x, mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).1,
    mem_singleton_iff.mp (mem_iInter.mp hx 0).2⟩

/-- **Jachymski–Gajek–Pokarowski Proposition 1**: for any sets `X`, `Y` and map `f : X → Y`, the
direct image operator `A ↦ f '' A` preserves intersections of decreasing sequences
`C₀ ⊇ C₁ ⊇ ⋯` if and only if every fibre `f ⁻¹' {y}` (`y : Y`) is finite. -/
theorem forall_antitone_image_iInter_eq_iff_finite_preimage {f : X → Y} :
    (∀ C : ℕ → Set X, Antitone C → f '' (⋂ n, C n) = ⋂ n, f '' C n) ↔
      ∀ y : Y, (f ⁻¹' {y}).Finite := by
  refine ⟨fun hpres y ↦ ?_, fun hfin C hC ↦ image_iInter_eq_of_antitone_of_finite_preimage hfin hC⟩
  by_contra hinf
  let e : ℕ ↪ ↥(f ⁻¹' {y}) := Set.Infinite.natEmbedding (f ⁻¹' {y}) hinf
  let C : ℕ → Set X := fun n ↦ {x : X | ∃ k ≥ n, (e k : X) = x}
  have hC_anti : Antitone C := fun _ _ hmn _ ⟨k, hkn, hk⟩ ↦ ⟨k, hmn.trans hkn, hk⟩
  have hy_inter : y ∈ ⋂ n, f '' C n :=
    mem_iInter.mpr fun n ↦ ⟨(e n : X), ⟨n, le_rfl, rfl⟩, mem_singleton_iff.mp (e n).2⟩
  have hC_empty : (⋂ n, C n) = ∅ := by
    ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hall; obtain ⟨k₀, -, rfl⟩ := hall 0; obtain ⟨k₁, hk₁, heq⟩ := hall (k₀ + 1)
    have hidx : k₁ = k₀ := e.injective (Subtype.ext heq); omega
  rw [← hpres C hC_anti, hC_empty, image_empty] at hy_inter
  exact hy_inter

/-- The direct image operator `A ↦ f '' A` is sequentially infimum-continuous on `Set X → Set Y`
(ordered by `⊆`) if and only if every fibre `f ⁻¹' {y}` is finite. -/
theorem isSeqInfContinuous_image_iff_finite_preimage {f : X → Y} :
    Order.IsSeqInfContinuous (fun A : Set X ↦ f '' A) ↔ ∀ y : Y, (f ⁻¹' {y}).Finite := by
  rw [← forall_antitone_image_iInter_eq_iff_finite_preimage, Order.isSeqInfContinuous_iff]
  refine ⟨fun ⟨_, hseq⟩ C hC ↦ ?_,
    fun hpres ↦ ⟨fun _ _ hAB ↦ image_mono hAB, fun C V hC hglb ↦ ?_⟩⟩
  · exact (hseq hC (isGLB_range_iInter C)).unique (isGLB_range_iInter fun n ↦ f '' C n)
  · rw [hglb.unique (isGLB_range_iInter C)]
    change IsGLB (Set.range fun n ↦ f '' C n) (f '' ⋂ n, C n)
    rw [hpres C hC]; exact isGLB_range_iInter fun n ↦ f '' C n

/-- Viewed as a map `(Set X)ᵒᵈ → (Set Y)ᵒᵈ` (i.e. from `(𝒫(X), ⊇)` to `(𝒫(Y), ⊇)`), the direct
image operator `A ↦ f '' A` is sequentially supremum-continuous if and only if every fibre
`f ⁻¹' {y}` is finite. -/
theorem isSeqSupContinuous_orderDual_image_iff_finite_preimage {f : X → Y} :
    Order.IsSeqSupContinuous
        (fun A : (Set X)ᵒᵈ ↦ OrderDual.toDual (f '' OrderDual.ofDual A)) ↔
      ∀ y : Y, (f ⁻¹' {y}).Finite := by
  rw [← Order.isSeqInfContinuous_iff_orderDual_isSeqSupContinuous,
    isSeqInfContinuous_image_iff_finite_preimage]

/-- Viewed as a map `(Set X)ᵒᵈ → (Set Y)ᵒᵈ` (i.e. from `(𝒫(X), ⊇)` to `(𝒫(Y), ⊇)`), the direct
image operator `A ↦ f '' A` is countable-chain-continuous if and only if every fibre `f ⁻¹' {y}`
is finite. -/
theorem isCountableChainContinuous_orderDual_image_iff_finite_preimage {f : X → Y} :
    Order.IsCountableChainContinuous
        (fun A : (Set X)ᵒᵈ ↦ OrderDual.toDual (f '' OrderDual.ofDual A)) ↔
      ∀ y : Y, (f ⁻¹' {y}).Finite := by
  rw [Order.isCountableChainContinuous_iff_isSeqSupContinuous,
    isSeqSupContinuous_orderDual_image_iff_finite_preimage]

end DirectImageFiniteFibres

end Set

/-! ### Positive and Negative Benchmark Witnesses -/

namespace Order

section Witnesses

universe u

/-- Positive separation witness: the poset `Set.Iio (Cardinal.aleph.{u} 1).ord` of countable
ordinals is countably chain-complete (hence an `ω`-cpo via `Order.isOmegaCpo_Iio_ord_aleph_one`). -/
theorem isCountableChainComplete_Iio_aleph_one_ord :
    IsCountableChainComplete (Set.Iio (Cardinal.aleph.{u} 1).ord) :=
  (isOmegaCpo_Iio_ord_aleph_one.{u}).isCountableChainComplete

/-- Negative separation witness: `Set.Iio (Cardinal.aleph.{u} 1).ord` is not chain-complete (even
though it is countably chain-complete), because the uncountable chain of all countable ordinals has
no upper bound below `ω₁`. -/
theorem not_isChainComplete_Iio_aleph_one_ord :
    ¬ IsChainComplete (Set.Iio (Cardinal.aleph.{u} 1).ord) := by
  intro hcc
  have h0_lt : (0 : Ordinal.{u}) < (Cardinal.aleph.{u} 1).ord :=
    Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)
  obtain ⟨u₀, hu⟩ := @IsChainComplete.exists_isLUB (Set.Iio (Cardinal.aleph.{u} 1).ord) _ hcc
    Set.univ ⟨⟨0, h0_lt⟩, Set.mem_univ _⟩ (fun a _ b _ _ ↦ le_total a b)
  have hadd_lt : u₀.1 + 1 < (Cardinal.aleph.{u} 1).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).add_one_lt u₀.2
  exact (Order.lt_add_one_iff.mpr le_rfl).not_ge
    (Subtype.mk_le_mk.mp (hu.1 (Set.mem_univ (⟨u₀.1 + 1, hadd_lt⟩ : Set.Iio _))))

/-- Non-strict affine-union operator `A ↦ insert 0 (Nat.succ '' A)` on `Set ℕ`. -/
def succInsertZeroMap (A : Set ℕ) : Set ℕ := insert 0 (Nat.succ '' A)

theorem succInsertZeroMap_def (A : Set ℕ) : succInsertZeroMap A = insert 0 (Nat.succ '' A) := rfl

@[simp, grind =]
theorem mem_succInsertZeroMap_iff {A : Set ℕ} {k : ℕ} :
    k ∈ succInsertZeroMap A ↔ k = 0 ∨ ∃ m ∈ A, m + 1 = k := by simp [succInsertZeroMap]

/-- `Order.succInsertZeroMap` is countable-chain-continuous on `Set ℕ` (yet `succInsertZeroMap ∅ =
{0} ≠ ∅`, illustrating why `IsCountableChainContinuous` tests only nonempty chains). -/
theorem isCountableChainContinuous_succInsertZeroMap :
    IsCountableChainContinuous succInsertZeroMap := by
  intro C U ⟨A₀, hA₀⟩ _ _ hlub
  have hU : U = ⋃₀ C := hlub.unique (isLUB_sSup C)
  subst hU
  have himg : succInsertZeroMap (⋃₀ C) = ⋃₀ (succInsertZeroMap '' C) := by
    ext k
    simp only [mem_succInsertZeroMap_iff, mem_sUnion, mem_image]
    exact ⟨by rintro (rfl | ⟨m, ⟨A, hAC, hmA⟩, rfl⟩)
              · exact ⟨_, ⟨A₀, hA₀, rfl⟩, mem_succInsertZeroMap_iff.mpr (Or.inl rfl)⟩
              · exact ⟨_, ⟨A, hAC, rfl⟩, mem_succInsertZeroMap_iff.mpr (Or.inr ⟨m, hmA, rfl⟩)⟩,
      by rintro ⟨_, ⟨A, hAC, rfl⟩, hk⟩
         rcases mem_succInsertZeroMap_iff.mp hk with rfl | ⟨m, hmA, rfl⟩
         · exact Or.inl rfl
         · exact Or.inr ⟨m, ⟨A, hAC, hmA⟩, rfl⟩⟩
  rw [himg]
  exact isLUB_sSup (succInsertZeroMap '' C)

/-- Concrete positive Tarski–Kantorovich witness: iterating `succInsertZeroMap` from `∅` converges
to `Set.univ : Set ℕ` as the least fixed point. -/
theorem iterateSup_succInsertZeroMap_empty :
    iterateSup (CompleteLattice.isOmegaCpo) succInsertZeroMap
      (isCountableChainContinuous_iff_isSeqSupContinuous.mp
        isCountableChainContinuous_succInsertZeroMap).monotone
      (∅ : Set ℕ) (Set.empty_subset _) = Set.univ := by
  have hseq : IsSeqSupContinuous succInsertZeroMap :=
    isCountableChainContinuous_iff_isSeqSupContinuous.mp
      isCountableChainContinuous_succInsertZeroMap
  have hfix :
      succInsertZeroMap (iterateSup CompleteLattice.isOmegaCpo succInsertZeroMap hseq.monotone
        ∅ (Set.empty_subset _)) =
      iterateSup CompleteLattice.isOmegaCpo succInsertZeroMap hseq.monotone ∅
        (Set.empty_subset _) :=
    (isLeast_fixedPoint_iterateSup CompleteLattice.isOmegaCpo hseq
      (Set.empty_subset (succInsertZeroMap ∅))).1.2
  refine Set.eq_univ_of_forall fun k ↦ ?_
  induction k with
  | zero => rw [← hfix]; exact mem_succInsertZeroMap_iff.mpr (Or.inl rfl)
  | succ m ih => rw [← hfix]; exact mem_succInsertZeroMap_iff.mpr (Or.inr ⟨m, ih, rfl⟩)

/-- Finite-fibre direct image operator `A ↦ (fun n : ℕ ↦ 2 * n) '' A` on `Set ℕ`. -/
def doubleImageMap (A : Set ℕ) : Set ℕ := (fun n : ℕ ↦ 2 * n) '' A

theorem doubleImageMap_def (A : Set ℕ) : doubleImageMap A = (fun n : ℕ ↦ 2 * n) '' A := rfl

@[simp, grind =]
theorem mem_doubleImageMap_iff {A : Set ℕ} {m : ℕ} :
    m ∈ doubleImageMap A ↔ ∃ n ∈ A, 2 * n = m := Iff.rfl

/-- `Order.doubleImageMap` is sequentially infimum-continuous via the Jachymski–Gajek–Pokarowski
finite-fibre theorem. -/
theorem isSeqInfContinuous_doubleImageMap : IsSeqInfContinuous doubleImageMap := by
  refine Set.isSeqInfContinuous_image_iff_finite_preimage.mpr fun y ↦ ?_
  refine Set.Subsingleton.finite fun a ha b hb ↦ ?_
  have hab : 2 * a = 2 * b := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  omega

/-- Concrete dual Tarski–Kantorovich witness: iterating `doubleImageMap` downward from
`Set.univ : Set ℕ` yields `{0}` as the greatest fixed point in `Set ℕ` (the intersection of the
decreasing chain `{m | 2 ^ k ∣ m}`). -/
theorem iterateInf_doubleImageMap_univ :
    iterateInf doubleImageMap isSeqInfContinuous_doubleImageMap.monotone
      (Set.univ : Set ℕ) (Set.subset_univ _) = {0} := by
  have hglb := isGLB_iterateInf isSeqInfContinuous_doubleImageMap.monotone
    (Set.subset_univ (doubleImageMap Set.univ))
  rw [hglb.unique ⟨by rintro _ ⟨k, rfl⟩; exact Set.iInter_subset _ k,
    fun _ hb ↦ Set.subset_iInter fun k ↦ hb ⟨k, rfl⟩⟩]
  have hpow : ∀ k m : ℕ, m ∈ doubleImageMap^[k] Set.univ → 2 ^ k ∣ m := by
    intro k; induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm; rw [Function.iterate_succ_apply'] at hm
      obtain ⟨n, hn, rfl⟩ := hm; obtain ⟨d, rfl⟩ := ih n hn; exact ⟨d, by ring⟩
  ext m; simp only [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hm ↦ ?_, fun hm k ↦ ?_⟩
  · by_contra hne
    exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (hpow m m (hm m)))
      (Nat.lt_two_pow_self (n := m))
  · subst hm; induction k with
    | zero => exact Set.mem_univ 0
    | succ k ih => rw [Function.iterate_succ_apply']; exact ⟨0, ih, rfl⟩

/-- Negative witness for the Jachymski–Gajek–Pokarowski theorem: the constant-zero image operator
`A ↦ (fun _ : ℕ ↦ 0) '' A` has an infinite fibre at `0` and is not sequentially
infimum-continuous. -/
theorem not_isSeqInfContinuous_constZeroImage :
    ¬ IsSeqInfContinuous (fun A : Set ℕ ↦ (fun _ : ℕ ↦ (0 : ℕ)) '' A) := by
  rw [Set.isSeqInfContinuous_image_iff_finite_preimage]
  intro hfin
  have huniv : ((fun _ : ℕ ↦ (0 : ℕ)) ⁻¹' {0}) = Set.univ := by ext n; simp
  exact Set.infinite_univ (huniv ▸ hfin 0)

/-- Discontinuous monotone jump map on `WithTop ℕ` sending every `n : ℕ` to `0` and `⊤` to `⊤`. -/
def jumpWithTopNat (x : WithTop ℕ) : WithTop ℕ :=
  match x with
  | ⊤ => ⊤
  | (n : ℕ) => (0 : WithTop ℕ)

@[simp, grind =]
theorem jumpWithTopNat_coe (n : ℕ) : jumpWithTopNat (n : WithTop ℕ) = 0 := rfl

@[simp, grind =]
theorem jumpWithTopNat_top : jumpWithTopNat ⊤ = ⊤ := rfl

/-- `Order.jumpWithTopNat` is monotone on `WithTop ℕ`. -/
theorem monotone_jumpWithTopNat : Monotone jumpWithTopNat := by
  intro a b hab
  cases a using WithTop.recTopCoe with
  | top =>
    cases b using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe m => exact absurd (top_le_iff.mp hab) WithTop.coe_ne_top
  | coe n =>
    cases b using WithTop.recTopCoe with
    | top => exact le_top
    | coe m => exact le_rfl

/-- Negative continuity witness: `Order.jumpWithTopNat` is monotone on the complete linear order
`WithTop ℕ`, satisfies `0 ≤ jumpWithTopNat 0`, yet fails countable-chain continuity because
`⨆ n : ℕ, jumpWithTopNat n = 0 ≠ ⊤ = jumpWithTopNat (⨆ n : ℕ, (n : WithTop ℕ))`. -/
theorem not_isCountableChainContinuous_jumpWithTopNat :
    ¬ IsCountableChainContinuous jumpWithTopNat := by
  rw [isCountableChainContinuous_iff_isSeqSupContinuous]
  intro ⟨_, hseq⟩
  let c : ℕ → WithTop ℕ := fun n ↦ (n : WithTop ℕ)
  have hlub_c : IsLUB (Set.range c) ⊤ := by
    refine ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
    cases b using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe m => exact absurd (WithTop.coe_le_coe.mp (hb ⟨m + 1, rfl⟩)) (Nat.not_succ_le_self m)
  have hlub_img : IsLUB (Set.range (jumpWithTopNat ∘ c)) (jumpWithTopNat ⊤) :=
    hseq (fun _ _ hmn ↦ WithTop.coe_le_coe.mpr hmn) hlub_c
  have hrng : Set.range (jumpWithTopNat ∘ c) = {((0 : ℕ) : WithTop ℕ)} :=
    Set.Subset.antisymm (by rintro _ ⟨_, rfl⟩; rfl) (by rintro _ rfl; exact ⟨0, rfl⟩)
  rw [hrng, jumpWithTopNat_top] at hlub_img
  exact WithTop.coe_ne_top (top_le_iff.mp (hlub_img.2 (by rintro _ rfl; exact le_rfl)))

end Witnesses

end Order
