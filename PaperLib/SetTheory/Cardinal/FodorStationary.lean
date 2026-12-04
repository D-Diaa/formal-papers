module

public import PaperLib.SetTheory.Cardinal.ClubFilter
public import PaperLib.SetTheory.Cardinal.NormalIdeal
public import PaperLib.SetTheory.Cardinal.StationarySplitting
public import PaperLib.SetTheory.IteratedProperForcing.CountableClub
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Data.Nat.Pairing

/-!
# Fodor's Pressing-Down Lemma, Kueker's Theorem, Ulam Matrices, and Solovay Splitting

This module develops Fodor's pressing-down lemma, Kueker's single-operation characterization of
the club filter on `[X]^{≤ ℵ₀}`, generalized successor Ulam matrices, and Solovay's full
stationary splitting theorem under standard Lean axioms.

## Main declarations

- `Filter.IsNormal.exists_compl_notMem_fiber_of_isRegressiveOn`,
  `Filter.IsFineNormal.le_clubFilter`,
  `Filter.IsFineNormal.exists_isStationary_fiber_of_isRegressiveOn`,
  `Order.Ideal.IsFineNormal.exists_isStationary_fiber_of_isRegressiveOn`,
  `Order.exists_isStationary_fiber_of_isRegressiveOn`,
  `Order.exists_isStationary_fiber_of_regressive_ne_min`: Fodor's pressing-down lemma for fine
  normal filters, fine normal ideals, and club-stationary sets.
- `Cardinal.clubFilter`, `Cardinal.isFineNormal_clubFilter`,
  `Cardinal.isStationary_iff_compl_notMem_clubFilter`, `Cardinal.diagInter_mem_clubFilter`,
  `Cardinal.iInter_mem_clubFilter`, `Cardinal.fodor_pressing_down`,
  `Cardinal.fodor_pressing_down_of_ord_ne_zero`,
  `Cardinal.fodor_pressing_down_of_isRegressiveOn`: cardinal club filter closure and Fodor's
  pressing-down lemma on regular uncountable cardinals.
- `Set.CountableSubset.skolemSingleClosedSet`,
  `Set.CountableSubset.isClub_skolemSingleClosedSet`,
  `Set.CountableSubset.exists_skolemSingleClosedSet_subset_of_isClub`,
  `Set.CountableSubset.mem_clubFilter_iff_exists_skolemSingleClosedSet`,
  `Set.CountableSubset.exists_isStationary_fiber_of_mem_of_isStationary`: Kueker's single-operation
  theorem and Jech's generalized Fodor lemma on `Set.CountableSubset X`.
- `Set.IsSuccessorUlamMatrix`, `Set.isSuccessorUlamMatrix_def`,
  `Set.isSuccessorUlamMatrix_iff`, `Set.successorUlamInj`, `Set.injective_successorUlamInj`,
  `Set.successorUlamMatrix`, `Set.isSuccessorUlamMatrix_successorUlamMatrix`,
  `Set.exists_successorUlamMatrix`,
  `Cardinal.exists_pairwise_disjoint_isStationary_of_succ_ulam`,
  `Cardinal.exists_partition_isStationary_of_succ_ulam`: generalized successor Ulam matrices and
  successor stationary splitting.
- `Cardinal.solovay_stationary_splitting`, `Order.solovay_stationary_splitting`: Solovay's full
  stationary splitting theorem for all regular uncountable cardinals and regular cardinal orders.
- `Cardinal.exists_stationary_fiber_pred_aleph_one`,
  `Order.not_exists_isStationary_fiber_pred_nat`,
  `Set.isSuccessorUlamMatrix_successorUlamMatrix_aleph0`,
  `Cardinal.solovay_stationary_splitting_cofOmegaSet_aleph_one`,
  `Set.CountableSubset.exists_skolemSingleClosedSet_subset_Ici_nat`: concrete and sharpness
  witnesses.
-/

public section

open Cardinal Function Order Ordinal Set

universe u v

/-! ### Part 1: Direct Fodor's Pressing-Down Lemma and Club Filter Closure -/

namespace Filter

section NormalFodor

variable {α : Type u} [Preorder α]

/-- Fodor's pressing-down principle for any normal filter: if `Sᶜ ∉ F` and `g` is regressive on
`S`, then some fiber `{x ∈ S | g x = y}` also has complement outside `F`. -/
theorem IsNormal.exists_compl_notMem_fiber_of_isRegressiveOn {F : Filter α} (hF : F.IsNormal)
    {S : Set α} (hS : Sᶜ ∉ F) {g : α → α} (hg : Set.IsRegressiveOn g S) :
    ∃ y : α, ({x ∈ S | g x = y} : Set α)ᶜ ∉ F := by
  by_contra! hmem
  have hdiag : Set.diagInter (fun y ↦ ({x ∈ S | g x = y} : Set α)ᶜ) ∈ F :=
    hF.diagInter_mem hmem
  have hsub : Set.diagInter (fun y ↦ ({x ∈ S | g x = y} : Set α)ᶜ) ⊆ Sᶜ := by
    intro x hx hxS
    have hlt : g x < x := hg x hxS
    have hx' := Set.mem_diagInter_iff.mp hx (g x) hlt
    exact hx' ⟨hxS, rfl⟩
  exact hS (Filter.mem_of_superset hdiag hsub)

end NormalFodor

section DualIdeal

variable {α : Type u}

private def dualIdealOfFilter (F : Filter α) : Order.Ideal (Set α) where
  carrier := {S : Set α | Sᶜ ∈ F}
  lower' _ _ h hmem := Filter.mem_of_superset hmem (Set.compl_subset_compl.mpr h)
  nonempty' := ⟨∅, by simp⟩
  directed' a ha b hb := by
    refine ⟨a ∪ b, ?_, Set.subset_union_left, Set.subset_union_right⟩
    change (a ∪ b)ᶜ ∈ F
    rw [Set.compl_union]
    exact F.inter_mem ha hb

private lemma dualFilter_dualIdealOfFilter (F : Filter α) :
    (dualIdealOfFilter F).dualFilter = F := by
  ext s
  rw [Order.Ideal.mem_dualFilter_iff]
  change sᶜᶜ ∈ F ↔ s ∈ F
  rw [compl_compl]

end DualIdeal

section FineNormalClub

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- Every fine normal filter on a well-founded linear order of uncountable cofinality contains
the club filter (`F ≤ Order.clubFilter α hα`). -/
theorem IsFineNormal.le_clubFilter (hα : Order.cof α ≠ ℵ₀) {F : Filter α}
    (hF : F.IsFineNormal) : F ≤ Order.clubFilter α hα := by
  have hJ : (dualIdealOfFilter F).IsFineNormal :=
    Order.Ideal.isFineNormal_iff_isFineNormal_dualFilter.mpr
      (by rwa [dualFilter_dualIdealOfFilter])
  have hle := Order.nonstationaryIdeal_le_of_isFineNormal hα hJ
  have hdual := Order.Ideal.dualFilter_le_dualFilter_iff.mpr hle
  rwa [dualFilter_dualIdealOfFilter, Order.dualFilter_nonstationaryIdeal] at hdual

/-- Every club set belongs to every fine normal filter on a well-founded linear order of
uncountable cofinality. -/
theorem IsFineNormal.mem_of_isClub (hα : Order.cof α ≠ ℵ₀) {F : Filter α}
    (hF : F.IsFineNormal) {C : Set α} (hC : IsClub C) : C ∈ F :=
  hF.le_clubFilter hα hC.mem_clubFilter

/-- Every set whose complement lies outside a fine normal filter is stationary. -/
theorem IsFineNormal.isStationary_of_compl_notMem (hα : Order.cof α ≠ ℵ₀) {F : Filter α}
    (hF : F.IsFineNormal) {S : Set α} (hS : Sᶜ ∉ F) : IsStationary S :=
  (Order.isStationary_iff_compl_notMem_clubFilter hα).mpr fun hmem ↦
    hS (hF.le_clubFilter hα hmem)

/-- Fodor's pressing-down lemma for fine normal filters: if `Sᶜ ∉ F` and `g` is regressive on `S`,
then some fiber `{x ∈ S | g x = y}` is stationary. -/
theorem IsFineNormal.exists_isStationary_fiber_of_isRegressiveOn (hα : Order.cof α ≠ ℵ₀)
    {F : Filter α} (hF : F.IsFineNormal) {S : Set α} (hS : Sᶜ ∉ F) {g : α → α}
    (hg : Set.IsRegressiveOn g S) :
    ∃ y : α, IsStationary {x ∈ S | g x = y} := by
  obtain ⟨y, hy⟩ := hF.isNormal.exists_compl_notMem_fiber_of_isRegressiveOn hS hg
  exact ⟨y, hF.isStationary_of_compl_notMem hα hy⟩

end FineNormalClub

end Filter

namespace Order

section FineNormalIdealFodor

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- Fodor's pressing-down lemma for fine normal ideals: if `S ∉ J` and `g` is regressive on `S`,
then some fiber `{x ∈ S | g x = y}` is stationary. -/
theorem Ideal.IsFineNormal.exists_isStationary_fiber_of_isRegressiveOn (hα : Order.cof α ≠ ℵ₀)
    {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) {S : Set α} (hS : S ∉ J) {g : α → α}
    (hg : Set.IsRegressiveOn g S) :
    ∃ y : α, IsStationary {x ∈ S | g x = y} := by
  have hF : J.dualFilter.IsFineNormal :=
    Order.Ideal.isFineNormal_iff_isFineNormal_dualFilter.mp hJ
  have hS' : Sᶜ ∉ J.dualFilter := by
    rwa [Order.Ideal.compl_mem_dualFilter_iff]
  exact hF.exists_isStationary_fiber_of_isRegressiveOn hα hS' hg

end FineNormalIdealFodor

section OrderFodor

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [IsRegularCardinalOrder α]

/-- Fodor's pressing-down lemma via `Order.clubFilter`: for any stationary subset `S` of a
regular cardinal order of uncountable cofinality and any regressive map `g` on `S`, some fiber
`{x ∈ S | g x = y}` is stationary. -/
theorem exists_isStationary_fiber_of_isRegressiveOn (hα : Order.cof α ≠ ℵ₀) {S : Set α}
    (hS : IsStationary S) {g : α → α} (hg : Set.IsRegressiveOn g S) :
    ∃ y : α, IsStationary {x ∈ S | g x = y} := by
  have : Nonempty α := hS.nonempty.nonempty
  have hF : (clubFilter α hα).IsFineNormal := isFineNormal_clubFilter hα
  have hS' : Sᶜ ∉ clubFilter α hα := (isStationary_iff_compl_notMem_clubFilter hα).mp hS
  exact hF.exists_isStationary_fiber_of_isRegressiveOn hα hS' hg

/-- Fodor's pressing-down lemma allowing arbitrary behavior at the minimal element (`¬ IsMin x`):
if `g x < x` for all non-minimal `x ∈ S`, then some fiber `{x ∈ S | g x = y}` is stationary. -/
theorem exists_isStationary_fiber_of_regressive_ne_min (hα : Order.cof α ≠ ℵ₀) {S : Set α}
    (hS : IsStationary S) {g : α → α} (hg : ∀ x ∈ S, ¬ IsMin x → g x < x) :
    ∃ y : α, IsStationary {x ∈ S | g x = y} := by
  by_cases hsub : Subsingleton α
  · obtain ⟨x₀, hx₀⟩ := hS.nonempty
    refine ⟨g x₀, hS.mono fun x hx ↦ ⟨hx, ?_⟩⟩
    rw [Subsingleton.elim x x₀]
  · have : Nontrivial α := not_subsingleton_iff_nontrivial.mp hsub
    let := WellFoundedLT.toOrderBot α
    have hclubIoi : IsClub (Set.Ioi (⊥ : α)) := by
      refine ⟨DirSupClosed.Ioi (⊥ : α), fun a ↦ ?_⟩
      obtain ⟨b, hb⟩ := exists_ne (⊥ : α)
      rcases eq_or_ne a ⊥ with rfl | ha
      · exact ⟨b, bot_lt_iff_ne_bot.mpr hb, bot_le⟩
      · exact ⟨a, bot_lt_iff_ne_bot.mpr ha, le_rfl⟩
    have hS' : IsStationary {x ∈ S | ¬ IsMin x} := by
      intro C hC
      obtain ⟨x, hxS, hxC, hbotx⟩ := hS (hC.inter hα hclubIoi)
      exact ⟨x, ⟨hxS, not_isMin_iff.mpr ⟨⊥, hbotx⟩⟩, hxC⟩
    have hreg : Set.IsRegressiveOn g {x ∈ S | ¬ IsMin x} := fun x hx ↦ hg x hx.1 hx.2
    obtain ⟨y, hy⟩ := exists_isStationary_fiber_of_isRegressiveOn hα hS' hreg
    exact ⟨y, hy.mono fun x hx ↦ ⟨hx.1.1, hx.2⟩⟩

end OrderFodor

end Order

namespace Cardinal

section CardinalClubAndFodor

private lemma isRegularCardinalOrder_ord_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]⟩

private lemma aleph0_lt_cof_ord_toType {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ)
    (hκ : κ.IsRegular) : ℵ₀ < Order.cof κ.ord.ToType := by
  rw [Ordinal.cof_toType, hκ.cof_ord]
  exact aleph_one_le_iff.mp hκ₁

/-- The club filter on `κ.ord.ToType` for a regular uncountable cardinal `κ`. -/
noncomputable def clubFilter (κ : Cardinal.{u}) (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular) :
    Filter κ.ord.ToType :=
  Order.clubFilter κ.ord.ToType (aleph0_lt_cof_ord_toType hκ₁ hκ).ne'

/-- Unfolding equation for `Cardinal.clubFilter`. -/
theorem clubFilter_def (κ : Cardinal.{u}) (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular) :
    clubFilter κ hκ₁ hκ = Order.clubFilter κ.ord.ToType
      (by rw [Ordinal.cof_toType, hκ.cof_ord]; exact (aleph_one_le_iff.mp hκ₁).ne') := by
  rfl

/-- Membership in `Cardinal.clubFilter` is containment of a club subset of `κ.ord.ToType`. -/
@[simp]
theorem mem_clubFilter_iff {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular)
    {S : Set κ.ord.ToType} :
    S ∈ clubFilter κ hκ₁ hκ ↔ ∃ C ⊆ S, IsClub C := by
  rw [clubFilter_def, Order.mem_clubFilter_iff]

/-- For every regular uncountable cardinal `κ`, `Cardinal.clubFilter` is fine and normal. -/
theorem isFineNormal_clubFilter {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular) :
    (clubFilter κ hκ₁ hκ).IsFineNormal := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr hκ.ord_pos.ne'
  exact Order.isFineNormal_clubFilter (aleph0_lt_cof_ord_toType hκ₁ hκ).ne'

/-- Stationarity in `κ.ord.ToType` is equivalent to the complement not belonging to
`Cardinal.clubFilter`. -/
theorem isStationary_iff_compl_notMem_clubFilter {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ)
    (hκ : κ.IsRegular) {S : Set κ.ord.ToType} :
    IsStationary S ↔ Sᶜ ∉ clubFilter κ hκ₁ hκ :=
  Order.isStationary_iff_compl_notMem_clubFilter (aleph0_lt_cof_ord_toType hκ₁ hκ).ne'

/-- `Cardinal.clubFilter` is closed under diagonal intersections. -/
theorem diagInter_mem_clubFilter {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular)
    {f : κ.ord.ToType → Set κ.ord.ToType} (hf : ∀ α, f α ∈ clubFilter κ hκ₁ hκ) :
    Set.diagInter f ∈ clubFilter κ hκ₁ hκ :=
  (isFineNormal_clubFilter hκ₁ hκ).diagInter_mem hf

/-- `Cardinal.clubFilter` is `κ`-complete: closed under intersections indexed by any type `ι` of
cardinality strictly less than `κ`. -/
theorem iInter_mem_clubFilter {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular)
    {ι : Type v} (hι : Cardinal.lift.{u, v} #ι < Cardinal.lift.{v, u} κ)
    {f : ι → Set κ.ord.ToType} (hf : ∀ i, f i ∈ clubFilter κ hκ₁ hκ) :
    (⋂ i, f i) ∈ clubFilter κ hκ₁ hκ := by
  have hcof : Order.cof κ.ord.ToType = κ := by
    rw [Ordinal.cof_toType, hκ.cof_ord]
  exact (isFineNormal_clubFilter hκ₁ hκ).iInter_mem (hcof.symm ▸ hι) hf

/-- **Fodor's pressing-down lemma** on a regular uncountable cardinal `κ`: if `S ⊆ κ.ord.ToType`
is stationary and `f α < α` for every non-minimal `α ∈ S`, then some fiber `{α ∈ S | f α = γ}`
is stationary. -/
theorem fodor_pressing_down {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular)
    {S : Set κ.ord.ToType} (hS : IsStationary S) {f : κ.ord.ToType → κ.ord.ToType}
    (hf : ∀ α ∈ S, ¬ IsMin α → f α < α) :
    ∃ γ : κ.ord.ToType, IsStationary {α ∈ S | f α = γ} := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  exact Order.exists_isStationary_fiber_of_regressive_ne_min
    (aleph0_lt_cof_ord_toType hκ₁ hκ).ne' hS hf

/-- Ordinal-nonzero form of Fodor's pressing-down lemma on `κ.ord.ToType`: if `f α < α` whenever
`α ∈ S` and `(α : Ordinal) ≠ 0`, then some fiber `{α ∈ S | f α = γ}` is stationary. -/
theorem fodor_pressing_down_of_ord_ne_zero {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ)
    (hκ : κ.IsRegular) {S : Set κ.ord.ToType} (hS : IsStationary S)
    {f : κ.ord.ToType → κ.ord.ToType} (hf : ∀ α ∈ S, (α : Ordinal) ≠ 0 → f α < α) :
    ∃ γ : κ.ord.ToType, IsStationary {α ∈ S | f α = γ} := by
  refine fodor_pressing_down hκ₁ hκ hS fun α hαS hmin ↦ hf α hαS ?_
  intro hzero
  apply hmin
  intro β _
  rw [← Ordinal.ToType.mk.symm.le_iff_le]
  change ((α.toOrd : Ordinal)) ≤ (β.toOrd : Ordinal)
  rw [show (α.toOrd : Ordinal) = (α : Ordinal) from rfl, hzero]
  exact _root_.zero_le

/-- Strictly regressive form of Fodor's pressing-down lemma on `κ.ord.ToType`. -/
theorem fodor_pressing_down_of_isRegressiveOn {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ)
    (hκ : κ.IsRegular) {S : Set κ.ord.ToType} (hS : IsStationary S)
    {f : κ.ord.ToType → κ.ord.ToType} (hf : Set.IsRegressiveOn f S) :
    ∃ γ : κ.ord.ToType, IsStationary {α ∈ S | f α = γ} :=
  fodor_pressing_down hκ₁ hκ hS fun α hα _ ↦ hf α hα

end CardinalClubAndFodor

end Cardinal

/-! ### Part 2: Kueker's Single-Operation Theorem and Jech's Generalized Fodor Lemma -/

namespace Set.CountableSubset

section KuekerAndJech

variable {X : Type u}

/-- The closure set `{a : CountableSubset X | ∀ u : List X, (∀ x ∈ u, x ∈ a) → g u ∈ a}`
of a single finitary operation `g : List X → X`. -/
def skolemSingleClosedSet (g : List X → X) : Set (CountableSubset X) :=
  {a : CountableSubset X | ∀ u : List X, (∀ x ∈ u, x ∈ a) → g u ∈ a}

/-- Unfolding equation for `Set.CountableSubset.skolemSingleClosedSet`. -/
theorem skolemSingleClosedSet_def (g : List X → X) :
    skolemSingleClosedSet g =
      {a : CountableSubset X | ∀ u : List X, (∀ x ∈ u, x ∈ a) → g u ∈ a} := by
  rfl

/-- Membership characterization of `Set.CountableSubset.skolemSingleClosedSet`. -/
@[simp, grind =]
theorem mem_skolemSingleClosedSet_iff {g : List X → X} {a : CountableSubset X} :
    a ∈ skolemSingleClosedSet g ↔ ∀ u : List X, (∀ x ∈ u, x ∈ a) → g u ∈ a := by
  rfl

/-- `skolemSingleClosedSet g` coincides with `skolemClosedSet (fun u ↦ singleton (g u))`. -/
theorem skolemSingleClosedSet_eq_skolemClosedSet (g : List X → X) :
    skolemSingleClosedSet g = skolemClosedSet (fun u ↦ singleton (g u)) := by
  ext a
  simp only [mem_skolemSingleClosedSet_iff, mem_skolemClosedSet_iff, singleton_le_iff]

/-- Every single-operation Skolem closure set is club in `CountableSubset X`. -/
theorem isClub_skolemSingleClosedSet (g : List X → X) : IsClub (skolemSingleClosedSet g) := by
  rw [skolemSingleClosedSet_eq_skolemClosedSet]
  exact isClub_skolemClosedSet _

private def splitSentinel [DecidableEq X] (z₀ : X) : List X → ℕ × List X
  | [] => (0, [])
  | x :: xs =>
    if x = z₀ then
      let p := splitSentinel z₀ xs
      (p.1 + 1, p.2)
    else (0, xs)

private lemma splitSentinel_replicate_append [DecidableEq X] (z₀ : X) (n : ℕ) {y : X}
    (hy : y ≠ z₀) (u : List X) :
    splitSentinel z₀ (List.replicate n z₀ ++ y :: u) = (n, u) := by
  induction n with
  | zero =>
    simp [splitSentinel, hy]
  | succ k ih =>
    simp [splitSentinel, List.replicate_succ, ih]

private lemma list_eq_replicate_of_forall_eq {l : List X} {z₀ : X}
    (hl : ∀ x ∈ l, x = z₀) : l = List.replicate l.length z₀ :=
  List.eq_replicate_iff.mpr ⟨rfl, hl⟩

/-- **Kueker's theorem (single-operation form)**: for any nonempty `X`, every club in
`CountableSubset X` contains `skolemSingleClosedSet g` for a single finitary operation
`g : List X → X`. -/
theorem exists_skolemSingleClosedSet_subset_of_isClub [Nonempty X]
    {𝒞 : Set (CountableSubset X)} (h𝒞 : IsClub 𝒞) :
    ∃ g : List X → X, skolemSingleClosedSet g ⊆ 𝒞 := by
  classical
  obtain ⟨h, hh⟩ := exists_skolemClosedSet_subset_of_isClub h𝒞
  let z₀ : X := Classical.arbitrary X
  have henum : ∀ u : List X, ∃ e : ℕ → X, (h u : Set X) ⊆ Set.range e := by
    intro u
    rcases Set.eq_empty_or_nonempty (h u : Set X) with hempty | hne
    · refine ⟨fun _ ↦ z₀, ?_⟩
      rw [hempty]
      exact Set.empty_subset _
    · have : Nonempty (h u) := hne.to_subtype
      obtain ⟨φ, hφ⟩ := exists_surjective_nat (h u)
      refine ⟨fun n ↦ (φ n).1, fun x hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := hφ ⟨x, hx⟩
      exact ⟨n, congrArg Subtype.val hn⟩
  let enumH : List X → ℕ → X := fun u ↦ (henum u).choose
  have henumH : ∀ u : List X, (h u : Set X) ⊆ Set.range (enumH u) :=
    fun u ↦ (henum u).choose_spec
  let g : List X → X := fun w ↦
    match w with
    | [] => z₀
    | _ :: xs =>
      if ∀ z ∈ w, z = z₀ then
        let p := Nat.unpair xs.length
        enumH (List.replicate p.1 z₀) p.2
      else
        let q := splitSentinel z₀ xs
        enumH q.2 q.1
  refine ⟨g, fun a ha ↦ hh ?_⟩
  rw [mem_skolemClosedSet_iff]
  have hz₀ : z₀ ∈ a := by
    have := ha [] (fun _ hmem ↦ by simp at hmem)
    simpa [g] using this
  intro u hu y hyu
  obtain ⟨n, rfl⟩ := henumH u hyu
  by_cases hall : ∀ x ∈ u, x = z₀
  · let w : List X := z₀ :: List.replicate (Nat.pair u.length n) z₀
    have hwmem : ∀ x ∈ w, x ∈ a := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hz₀
      · rw [(List.mem_replicate.mp hx').2]
        exact hz₀
    have hwall : ∀ z ∈ w, z = z₀ := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · rfl
      · exact (List.mem_replicate.mp hz').2
    have hgw : g w = enumH u n := by
      have hu_eq : List.replicate u.length z₀ = u :=
        (list_eq_replicate_of_forall_eq hall).symm
      dsimp only [g, w]
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hwall).elim]
      simp [Nat.unpair_pair, hu_eq]
    exact hgw ▸ ha w hwmem
  · have hex : ∃ y₀ ∈ u, y₀ ≠ z₀ := by
      by_contra hnone
      exact hall fun x hx ↦ by
        by_contra hne
        exact hnone ⟨x, hx, hne⟩
    obtain ⟨y₀, hy₀u, hy₀ne⟩ := hex
    let w : List X := y₀ :: (List.replicate n z₀ ++ y₀ :: u)
    have hwmem : ∀ x ∈ w, x ∈ a := by
      intro x hx
      rcases List.mem_cons.mp hx with hxy | hx'
      · exact hxy ▸ hu y₀ hy₀u
      · rcases List.mem_append.mp hx' with hxrep | hxcons
        · rw [(List.mem_replicate.mp hxrep).2]
          exact hz₀
        · rcases List.mem_cons.mp hxcons with hxy | hxu
          · exact hxy ▸ hu y₀ hy₀u
          · exact hu x hxu
    have hwall : ¬ ∀ z ∈ w, z = z₀ := fun h ↦
      hy₀ne (h y₀ List.mem_cons_self)
    have hgw : g w = enumH u n := by
      dsimp only [g, w]
      rw [ite_eq_right_iff.mpr fun h ↦ (hwall h).elim]
      rw [splitSentinel_replicate_append z₀ n hy₀ne u]
    exact hgw ▸ ha w hwmem

/-- Club filter membership on `CountableSubset X` (`[Nonempty X]`) is equivalent to containing a
single-operation Skolem closure set. -/
theorem mem_clubFilter_iff_exists_skolemSingleClosedSet [Nonempty X]
    {ℱ : Set (CountableSubset X)} :
    ℱ ∈ clubFilter X ↔ ∃ g : List X → X, skolemSingleClosedSet g ⊆ ℱ := by
  rw [mem_clubFilter_iff]
  constructor
  · rintro ⟨𝒞, h𝒞, h𝒞sub⟩
    obtain ⟨g, hg⟩ := exists_skolemSingleClosedSet_subset_of_isClub h𝒞
    exact ⟨g, hg.trans h𝒞sub⟩
  · rintro ⟨g, hg⟩
    exact ⟨skolemSingleClosedSet g, isClub_skolemSingleClosedSet g, hg⟩

/-- **Jech's generalized Fodor lemma** on `[X]^{≤ ℵ₀}` (`Set.CountableSubset X`): if `𝒮` is
stationary and `f a ∈ a` for every nonempty `a ∈ 𝒮`, then there exists `x₀ : X` such that
`{a ∈ 𝒮 | f a = x₀}` is stationary. -/
theorem exists_isStationary_fiber_of_mem_of_isStationary [Nonempty X]
    {𝒮 : Set (CountableSubset X)} (h𝒮 : IsStationary 𝒮) {f : CountableSubset X → X}
    (hf : ∀ a ∈ 𝒮, a ≠ ⊥ → f a ∈ a) :
    ∃ x₀ : X, IsStationary {a ∈ 𝒮 | f a = x₀} := by
  have h𝒮' : IsStationary (𝒮 \ {⊥}) := h𝒮.diff_singleton_bot
  have hreg : IsChoiceRegressiveOn f (𝒮 \ {⊥}) := fun a ha ↦ hf a ha.1 ha.2
  obtain ⟨x₀, hx₀⟩ := exists_isStationary_fiber_of_isChoiceRegressiveOn h𝒮' hreg
  exact ⟨x₀, hx₀.mono fun a ha ↦ ⟨ha.1.1, ha.2⟩⟩

end KuekerAndJech

end Set.CountableSubset

/-! ### Part 3: Generalized Successor Ulam Matrix -/

namespace Set

section SuccessorUlamMatrix

/-- A generalized successor Ulam matrix for `μ` on a carrier `Ω` indexed by `J × I` is a family
`A : J → I → Set Ω` whose rows are pairwise disjoint and whose columns have complement of
cardinality at most `μ`. -/
def IsSuccessorUlamMatrix (μ : Cardinal.{u}) {J I : Type*} {Ω : Type u}
    (A : J → I → Set Ω) : Prop :=
  (∀ j : J, Pairwise (Disjoint on A j)) ∧
    ∀ i : I, #(Set.univ \ ⋃ j : J, A j i : Set Ω) ≤ μ

/-- Unfolding equation for `Set.IsSuccessorUlamMatrix`. -/
theorem isSuccessorUlamMatrix_def (μ : Cardinal.{u}) {J I : Type*} {Ω : Type u}
    (A : J → I → Set Ω) :
    IsSuccessorUlamMatrix μ A =
      ((∀ j : J, Pairwise (Disjoint on A j)) ∧
        ∀ i : I, #(Set.univ \ ⋃ j : J, A j i : Set Ω) ≤ μ) := by
  rfl

/-- Characterization of `Set.IsSuccessorUlamMatrix`. -/
@[simp, grind =]
theorem isSuccessorUlamMatrix_iff (μ : Cardinal.{u}) {J I : Type*} {Ω : Type u}
    {A : J → I → Set Ω} :
    IsSuccessorUlamMatrix μ A ↔
      (∀ j : J, Pairwise (Disjoint on A j)) ∧
        ∀ i : I, #(Set.univ \ ⋃ j : J, A j i : Set Ω) ≤ μ := by
  rfl

/-- Every row of a generalized successor Ulam matrix is pairwise disjoint. -/
theorem IsSuccessorUlamMatrix.pairwise_disjoint {μ : Cardinal.{u}} {J I : Type*} {Ω : Type u}
    {A : J → I → Set Ω} (hA : IsSuccessorUlamMatrix μ A) (j : J) :
    Pairwise (Disjoint on A j) :=
  hA.1 j

/-- The complement of each column union in a generalized successor Ulam matrix has cardinality at
most `μ`. -/
theorem IsSuccessorUlamMatrix.mk_univ_diff_iUnion_le {μ : Cardinal.{u}} {J I : Type*}
    {Ω : Type u} {A : J → I → Set Ω} (hA : IsSuccessorUlamMatrix μ A) (i : I) :
    #(Set.univ \ ⋃ j : J, A j i : Set Ω) ≤ μ :=
  hA.2 i

private lemma exists_inj_Iio_to_ord_toType (μ : Cardinal.{u})
    (β : (Order.succ μ).ord.ToType) :
    ∃ f : Set.Iio β → μ.ord.ToType, Function.Injective f := by
  have hlt : #(Set.Iio β) < #(Order.succ μ).ord.ToType :=
    Cardinal.mk_Iio_lt β (by rw [Ordinal.type_toType, Cardinal.mk_ord_toType])
  rw [Cardinal.mk_ord_toType] at hlt
  have hle : #(Set.Iio β) ≤ μ := Order.lt_succ_iff.mp hlt
  obtain ⟨e⟩ := (Cardinal.le_def (Set.Iio β) μ.ord.ToType).mp
    (hle.trans_eq (Cardinal.mk_ord_toType μ).symm)
  exact ⟨e, e.injective⟩

/-- An injective predecessor map from `Set.Iio β` into `μ.ord.ToType` for any
`β : (Order.succ μ).ord.ToType`. -/
noncomputable def successorUlamInj (μ : Cardinal.{u})
    (β : (Order.succ μ).ord.ToType) : Set.Iio β → μ.ord.ToType :=
  (exists_inj_Iio_to_ord_toType μ β).choose

/-- Injectivity of `Set.successorUlamInj`. -/
theorem injective_successorUlamInj (μ : Cardinal.{u})
    (β : (Order.succ μ).ord.ToType) :
    Function.Injective (successorUlamInj μ β) :=
  (exists_inj_Iio_to_ord_toType μ β).choose_spec

/-- The canonical Ulam matrix on `(Order.succ μ).ord.ToType` indexed by
`μ.ord.ToType × (Order.succ μ).ord.ToType`. -/
noncomputable def successorUlamMatrix (μ : Cardinal.{u}) (ξ : μ.ord.ToType)
    (η : (Order.succ μ).ord.ToType) : Set (Order.succ μ).ord.ToType :=
  {β : (Order.succ μ).ord.ToType | ∃ h : η < β, successorUlamInj μ β ⟨η, h⟩ = ξ}

/-- Unfolding equation for `Set.successorUlamMatrix`. -/
theorem successorUlamMatrix_def (μ : Cardinal.{u}) (ξ : μ.ord.ToType)
    (η : (Order.succ μ).ord.ToType) :
    successorUlamMatrix μ ξ η =
      {β : (Order.succ μ).ord.ToType | ∃ h : η < β, successorUlamInj μ β ⟨η, h⟩ = ξ} := by
  rfl

/-- Membership characterization of `Set.successorUlamMatrix`. -/
@[simp, grind =]
theorem mem_successorUlamMatrix_iff {μ : Cardinal.{u}} {ξ : μ.ord.ToType}
    {η β : (Order.succ μ).ord.ToType} :
    β ∈ successorUlamMatrix μ ξ η ↔
      ∃ h : η < β, successorUlamInj μ β ⟨η, h⟩ = ξ := by
  rfl

/-- For every infinite cardinal `μ`, `Set.successorUlamMatrix μ` is a generalized successor Ulam
matrix of size `μ × μ⁺`. -/
theorem isSuccessorUlamMatrix_successorUlamMatrix {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    IsSuccessorUlamMatrix μ (successorUlamMatrix μ) := by
  have hκreg : (Order.succ μ).IsRegular := Cardinal.isRegular_succ hμ
  have hκ_gt_one : 1 < Order.cof (Order.succ μ).ord.ToType := by
    rw [Ordinal.cof_toType, hκreg.cof_ord]
    exact one_lt_aleph0.trans_le (hμ.trans (Order.le_succ μ))
  have hne : Nonempty (Order.succ μ).ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr hκreg.ord_pos.ne'
  have : NoMaxOrder (Order.succ μ).ord.ToType :=
    (noTopOrder_iff_noMaxOrder _).mp (Order.one_lt_cof_iff.mp hκ_gt_one)
  refine ⟨fun ξ η₁ η₂ hne_η ↦ ?_, fun η ↦ ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    rintro β ⟨h₁, hξ₁⟩ ⟨h₂, hξ₂⟩
    have hinj := injective_successorUlamInj μ β (hξ₁.trans hξ₂.symm)
    exact hne_η (congrArg Subtype.val hinj)
  · have hsub :
        (Set.univ \ ⋃ ξ : μ.ord.ToType, successorUlamMatrix μ ξ η) =
          Set.Iio (Order.succ η) := by
      ext β
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion,
        mem_successorUlamMatrix_iff, not_exists, Set.mem_Iio, Order.lt_succ_iff]
      constructor
      · intro hnot
        by_contra hlt
        exact hnot _ (not_le.mp hlt) rfl
      · intro hle _ hlt _
        exact hle.not_gt hlt
    rw [hsub]
    have hlt : #(Set.Iio (Order.succ η)) < #(Order.succ μ).ord.ToType :=
      Cardinal.mk_Iio_lt (Order.succ η)
        (by rw [Ordinal.type_toType, Cardinal.mk_ord_toType])
    rw [Cardinal.mk_ord_toType] at hlt
    exact Order.lt_succ_iff.mp hlt

/-- Every infinite cardinal `μ` admits a generalized successor Ulam matrix on
`(Order.succ μ).ord.ToType`. -/
theorem exists_successorUlamMatrix {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    ∃ A : μ.ord.ToType → (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType,
      IsSuccessorUlamMatrix μ A :=
  ⟨successorUlamMatrix μ, isSuccessorUlamMatrix_successorUlamMatrix hμ⟩

end SuccessorUlamMatrix

end Set

namespace Cardinal

section SuccessorUlamSplitting

private lemma absorb_remainder {α : Type u} [LinearOrder α] [Nonempty α]
    {S : Set α} {F : α → Set α} (hdisj : Pairwise (Disjoint on F))
    (hF : ∀ i, F i ⊆ S ∧ IsStationary (F i)) :
    ∃ F' : α → Set α, (⋃ i, F' i) = S ∧ Pairwise (Disjoint on F') ∧
      ∀ i, IsStationary (F' i) := by
  classical
  let i₀ : α := Classical.arbitrary α
  let rem : Set α := S \ ⋃ i, F i
  let F' : α → Set α := fun i ↦ if i = i₀ then F i₀ ∪ rem else F i
  refine ⟨F', ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [F'] at hi
      split_ifs at hi with h
      · rcases hi with hx | hx
        · exact (hF i₀).1 hx
        · exact hx.1
      · exact (hF i).1 hi
    · intro hxS
      by_cases hx : ∃ i, x ∈ F i
      · obtain ⟨i, hi⟩ := hx
        refine ⟨i, ?_⟩
        dsimp only [F']
        split_ifs with h
        · exact Or.inl (h ▸ hi)
        · exact hi
      · refine ⟨i₀, ?_⟩
        dsimp only [F']
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot rfl).elim]
        exact Or.inr ⟨hxS, by simpa [Set.mem_iUnion] using hx⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;>
      simp only [F', hi, hj, ↓reduceIte] at hxi hxj
    · exact hij (hi.trans hj.symm)
    · rcases hxi with hx₀ | hxrem
      · exact Set.disjoint_left.mp (hdisj (hi ▸ hij)) hx₀ hxj
      · exact hxrem.2 (Set.mem_iUnion.mpr ⟨j, hxj⟩)
    · rcases hxj with hx₀ | hxrem
      · exact Set.disjoint_left.mp (hdisj (hj ▸ hij)) hxi hx₀
      · exact hxrem.2 (Set.mem_iUnion.mpr ⟨i, hxi⟩)
    · exact Set.disjoint_left.mp (hdisj hij) hxi hxj
  · intro i
    dsimp only [F']
    split_ifs with h
    · exact (hF i₀).2.mono Set.subset_union_left
    · exact (hF i).2

/-- **Successor Ulam matrix splitting**: for any infinite cardinal `μ`, every stationary subset
`S ⊆ (Order.succ μ).ord.ToType` contains `μ⁺` pairwise disjoint stationary subsets. -/
theorem exists_pairwise_disjoint_isStationary_of_succ_ulam {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    {S : Set (Order.succ μ).ord.ToType} (hS : IsStationary S) :
    ∃ F : (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType,
      Pairwise (Disjoint on F) ∧ ∀ ε, F ε ⊆ S ∧ IsStationary (F ε) := by
  classical
  let κ := Order.succ μ
  have hκ₁ : ℵ₁ ≤ κ := by
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_succ hμ
  have hκreg : κ.IsRegular := Cardinal.isRegular_succ hμ
  have hκ_cof : Order.cof κ.ord.ToType = κ := by
    rw [Ordinal.cof_toType, hκreg.cof_ord]
  have hκ_ne : Order.cof κ.ord.ToType ≠ ℵ₀ :=
    (aleph0_lt_cof_ord_toType hκ₁ hκreg).ne'
  have hne : Nonempty κ.ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr hκreg.ord_pos.ne'
  have hnoMax : NoMaxOrder κ.ord.ToType :=
    (noTopOrder_iff_noMaxOrder _).mp
      (Order.one_lt_cof_iff.mp (one_lt_aleph0.trans (aleph0_lt_cof_ord_toType hκ₁ hκreg)))
  have hregOrd : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκreg
  let A := Set.successorUlamMatrix μ
  have hA : Set.IsSuccessorUlamMatrix μ A := Set.isSuccessorUlamMatrix_successorUlamMatrix hμ
  have hcol : ∀ η : κ.ord.ToType, ∃ ξ : μ.ord.ToType, IsStationary (S ∩ A ξ η) := by
    intro η
    let R : Set κ.ord.ToType := S \ ⋃ ξ : μ.ord.ToType, (S ∩ A ξ η)
    have hRsub : R ⊆ Set.univ \ ⋃ ξ : μ.ord.ToType, A ξ η := by
      intro β hβ
      refine ⟨Set.mem_univ β, ?_⟩
      intro hmem
      rw [Set.mem_iUnion] at hmem
      obtain ⟨ξ, hξ⟩ := hmem
      exact hβ.2 (Set.mem_iUnion.mpr ⟨ξ, hβ.1, hξ⟩)
    have hRcard : #R < Order.cof κ.ord.ToType := by
      rw [hκ_cof]
      exact (Cardinal.mk_le_mk_of_subset hRsub).trans_lt ((hA.2 η).trans_lt (Order.lt_succ μ))
    have hRnotCof : ¬ IsCofinal R := fun hcof ↦
      hRcard.not_ge (Order.cof_le hcof)
    have hRnotStat : ¬ IsStationary R := by
      rw [not_isStationary_iff]
      obtain ⟨b, hb⟩ := not_isCofinal_iff.mp hRnotCof
      refine ⟨Set.Ioi b, ⟨DirSupClosed.Ioi b, IsCofinal.Ioi b⟩, Set.disjoint_left.mpr ?_⟩
      intro x hxR hbx
      exact hbx.not_gt (hb x hxR)
    have hSunion : IsStationary (R ∪ ⋃ ξ : μ.ord.ToType, (S ∩ A ξ η)) := by
      refine hS.mono fun x hxS ↦ ?_
      by_cases hx : x ∈ ⋃ ξ : μ.ord.ToType, (S ∩ A ξ η)
      · exact Or.inr hx
      · exact Or.inl ⟨hxS, hx⟩
    have hUstat : IsStationary (⋃ ξ : μ.ord.ToType, (S ∩ A ξ η)) := by
      rcases (isStationary_union_iff hκ_ne).mp hSunion with hR | hU
      · exact (hRnotStat hR).elim
      · exact hU
    have hμ_lt : Cardinal.lift.{u, u} #(μ.ord.ToType) <
        Cardinal.lift.{u, u} (Order.cof κ.ord.ToType) := by
      dsimp only [κ]
      rw [Cardinal.lift_id', Cardinal.lift_id', Cardinal.mk_ord_toType, Ordinal.cof_toType,
        (Cardinal.isRegular_succ hμ).cof_ord]
      exact Order.lt_succ μ
    exact (isStationary_iUnion_iff hκ_ne hμ_lt).mp hUstat
  let ξFn : κ.ord.ToType → μ.ord.ToType := fun η ↦ (hcol η).choose
  have hξFn : ∀ η : κ.ord.ToType, IsStationary (S ∩ A (ξFn η) η) :=
    fun η ↦ (hcol η).choose_spec
  have hpart : (⋃ ξ : μ.ord.ToType, {η : κ.ord.ToType | ξFn η = ξ}) = Set.univ := by
    ext η
    simp
  have hcof_univ : IsCofinal (⋃ ξ : μ.ord.ToType, {η : κ.ord.ToType | ξFn η = ξ}) := by
    rw [hpart]
    exact IsCofinal.univ
  have hμ_lt_cof : #(μ.ord.ToType) < Order.cof κ.ord.ToType := by
    rw [Cardinal.mk_ord_toType, hκ_cof]
    exact Order.lt_succ μ
  obtain ⟨ξ₀, hξ₀⟩ := isCofinal_of_isCofinal_iUnion hcof_univ hμ_lt_cof
  let Γ : Set κ.ord.ToType := {η : κ.ord.ToType | ξFn η = ξ₀}
  let e : κ.ord.ToType ≃o Γ := Order.enum Γ hξ₀
  refine ⟨fun ε ↦ S ∩ A ξ₀ (e ε).1, ?_, fun ε ↦ ⟨Set.inter_subset_left, ?_⟩⟩
  · intro ε₁ ε₂ hne_ε
    rw [Function.onFun, Set.disjoint_left]
    intro β hβ₁ hβ₂
    have he_ne : (e ε₁).1 ≠ (e ε₂).1 := fun heq ↦
      hne_ε (e.injective (Subtype.ext heq))
    exact Set.disjoint_left.mp (hA.1 ξ₀ he_ne) hβ₁.2 hβ₂.2
  · have hmem : ξFn (e ε).1 = ξ₀ := (e ε).2
    simpa only [hmem] using hξFn (e ε).1

/-- Full partition form of successor Ulam matrix splitting: for any infinite cardinal `μ`, every
stationary subset `S ⊆ (Order.succ μ).ord.ToType` partitions into `μ⁺` pairwise disjoint
stationary subsets. -/
theorem exists_partition_isStationary_of_succ_ulam {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    {S : Set (Order.succ μ).ord.ToType} (hS : IsStationary S) :
    ∃ F : (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType,
      (⋃ ε, F ε) = S ∧ Pairwise (Disjoint on F) ∧ ∀ ε, IsStationary (F ε) := by
  have hκreg : (Order.succ μ).IsRegular := Cardinal.isRegular_succ hμ
  have : Nonempty (Order.succ μ).ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr hκreg.ord_pos.ne'
  obtain ⟨F, hdisj, hF⟩ := exists_pairwise_disjoint_isStationary_of_succ_ulam hμ hS
  exact absorb_remainder hdisj hF

end SuccessorUlamSplitting

/-! ### Part 4: Solovay's Stationary Splitting Theorem -/

section SolovaySplitting

private lemma isClub_isSuccLimit {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (hα : ℵ₀ < Order.cof α) : IsClub {β : α | Order.IsSuccLimit β} := by
  refine ⟨?_, ?_⟩
  · intro d hd hne _ a ha
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hy⟩ := not_isMin_iff.mp (hd hx).not_isMin
      exact not_isMin_iff.mpr ⟨y, hy.trans_le (ha.1 hx)⟩
    · rw [Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
      intro b hba
      have hnot : ¬ b ∈ upperBounds d := fun hb ↦ hba.not_ge (ha.2 hb)
      simp only [mem_upperBounds, not_forall, not_le] at hnot
      obtain ⟨x, hx, hbx⟩ := hnot
      rcases (ha.1 hx).lt_or_eq with hxa | rfl
      · exact ⟨x, hbx, hxa⟩
      · exact (hd hx).isSuccPrelimit.nonempty_Ioo_of_lt hbx
  · intro x
    have hclubIci : IsClub (Set.Ici x) :=
      ⟨(IsUpperSet.Ici x).dirSupClosed, fun y ↦ ⟨max x y, le_max_left x y, le_max_right x y⟩⟩
    obtain ⟨β, hβcof, hβIci⟩ := (Order.isStationary_cofOmegaSet hα) hclubIci
    exact ⟨β, Order.isSuccLimit_of_mem_cofOmegaSet hβcof, hβIci⟩

private lemma isClub_derived {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (hα : ℵ₀ < Order.cof α) {C : Set α} (hC : IsClub C) :
    IsClub {β : α | (C ∩ Set.Iio β).Nonempty ∧ IsLUB (C ∩ Set.Iio β) β} := by
  have hneα : Nonempty α := Order.cof_ne_zero_iff.mp (aleph0_pos.trans hα).ne'
  have hnoMax : NoMaxOrder α :=
    (noTopOrder_iff_noMaxOrder _).mp (Order.one_lt_cof_iff.mp (one_lt_aleph0.trans hα))
  refine ⟨?_, ?_⟩
  · intro d hd hne _ a ha
    refine ⟨?_, ⟨fun c hc ↦ hc.2.le, fun b hb ↦ ?_⟩⟩
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨c₀, hc₀C, hc₀x⟩ := (hd hx₀).1
      exact ⟨c₀, hc₀C, hc₀x.trans_le (ha.1 hx₀)⟩
    · by_contra! hba
      have hnot_d : ¬ b ∈ upperBounds d := fun hbd ↦ hba.not_ge (ha.2 hbd)
      simp only [mem_upperBounds, not_forall, not_le] at hnot_d
      obtain ⟨x, hx, hbx⟩ := hnot_d
      have hnot_x : ¬ b ∈ upperBounds (C ∩ Set.Iio x) :=
        fun hbx' ↦ hbx.not_ge ((hd hx).2.2 hbx')
      simp only [mem_upperBounds, not_forall, not_le] at hnot_x
      obtain ⟨c, ⟨hcC, hcx⟩, hbc⟩ := hnot_x
      exact hbc.not_ge (hb ⟨hcC, hcx.trans_le (ha.1 hx)⟩)
  · intro x
    have hstep : ∀ y : α, ∃ z ∈ C, y < z := fun y ↦ by
      obtain ⟨y', hy'⟩ := exists_gt y
      obtain ⟨z, hzC, hyz⟩ := hC.isCofinal y'
      exact ⟨z, hzC, hy'.trans_le hyz⟩
    let step : α → α := fun y ↦ (hstep y).choose
    have hstep_mem : ∀ y, step y ∈ C := fun y ↦ (hstep y).choose_spec.1
    have hstep_gt : ∀ y, y < step y := fun y ↦ (hstep y).choose_spec.2
    let a : ℕ → α := Nat.rec (step x) (fun _ y ↦ step y)
    have ha_mem : ∀ n, a n ∈ C := fun n ↦ by
      cases n with
      | zero => exact hstep_mem x
      | succ k => exact hstep_mem (a k)
    have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun n ↦ hstep_gt (a n)
    have ha_not_cof : ¬ IsCofinal (Set.range a) := fun hcof ↦ by
      have hmk : (#(Set.range a) : Cardinal.{u}) ≤ ℵ₀ := by
        simpa [Cardinal.mk_nat, Cardinal.lift_aleph0] using
          Cardinal.mk_range_le_lift (f := a)
      exact (Order.cof_le hcof).not_gt (hmk.trans_lt hα)
    obtain ⟨u, hu⟩ := not_isCofinal_iff.mp ha_not_cof
    have hUne : (upperBounds (Set.range a)).Nonempty := ⟨u, fun y hy ↦ (hu y hy).le⟩
    let β : α := wellFounded_lt.min (upperBounds (Set.range a)) hUne
    have hβ_lub : IsLUB (Set.range a) β :=
      ⟨wellFounded_lt.min_mem (upperBounds (Set.range a)) hUne,
        fun _ hb ↦ WellFoundedLT.min_le hb⟩
    have ha0_lt : a 0 < β := (ha_strict Nat.zero_lt_one).trans_le (hβ_lub.1 ⟨1, rfl⟩)
    refine ⟨β, ⟨⟨a 0, ha_mem 0, ha0_lt⟩, fun c hc ↦ hc.2.le, fun b hb ↦ ?_⟩, ?_⟩
    · by_contra! hba
      have hnot_a : ¬ b ∈ upperBounds (Set.range a) := fun hba' ↦ hba.not_ge (hβ_lub.2 hba')
      simp only [mem_upperBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
        not_forall, not_le] at hnot_a
      obtain ⟨n, hbn⟩ := hnot_a
      have han_lt : a n < β := (ha_strict (Nat.lt_succ_self n)).trans_le (hβ_lub.1 ⟨n + 1, rfl⟩)
      exact hbn.not_ge (hb ⟨ha_mem n, han_lt⟩)
    · exact (hstep_gt x).le.trans (hβ_lub.1 ⟨0, rfl⟩)

private lemma not_isStationary_of_forall_eq {α : Type u} [LinearOrder α] [NoMaxOrder α]
    {S : Set α} (a : α) (ha : ∀ x ∈ S, x = a) : ¬ IsStationary S := by
  rw [not_isStationary_iff]
  exact ⟨Set.Ioi a, ⟨DirSupClosed.Ioi a, IsCofinal.Ioi a⟩,
    Set.disjoint_left.mpr fun x hxS hxa ↦ hxa.not_ge (ha x hxS).le⟩

private lemma solovay_splitting_of_unbounded_regressive {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ)
    (hκ : κ.IsRegular) {T : Set κ.ord.ToType} {g : κ.ord.ToType → κ.ord.ToType}
    (hg_reg : Set.IsRegressiveOn g T)
    (hunb : ∀ τ : κ.ord.ToType, IsStationary {α ∈ T | τ ≤ g α}) :
    ∃ F : κ.ord.ToType → Set κ.ord.ToType,
      Pairwise (Disjoint on F) ∧ ∀ ε, F ε ⊆ T ∧ IsStationary (F ε) := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  let R : Set κ.ord.ToType := {ρ : κ.ord.ToType | IsStationary {α ∈ T | g α = ρ}}
  have hR_cof : IsCofinal R := by
    intro τ
    let Tτ : Set κ.ord.ToType := {α ∈ T | τ ≤ g α}
    obtain ⟨ρ, hρ⟩ := fodor_pressing_down_of_isRegressiveOn hκ₁ hκ (hunb τ)
      (fun α hα ↦ hg_reg α hα.1)
    obtain ⟨α, ⟨_, hτα⟩, hgα⟩ := hρ.nonempty
    exact ⟨ρ, hρ.mono fun β ⟨⟨hβT, _⟩, hgβ⟩ ↦ ⟨hβT, hgβ⟩, hτα.trans_eq hgα⟩
  let e : κ.ord.ToType ≃o R := Order.enum R hR_cof
  refine ⟨fun ε ↦ {α ∈ T | g α = (e ε).1}, ?_, fun ε ↦ ⟨fun _ h ↦ h.1, (e ε).2⟩⟩
  intro ε₁ ε₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro α ⟨_, h1⟩ ⟨_, h2⟩
  exact hne (e.injective (Subtype.ext (h1.symm.trans h2)))

private lemma solovay_splitting_singular {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular)
    {S : Set κ.ord.ToType} (hS : IsStationary S)
    (hS_sing : ∀ α ∈ S, ¬ IsRegularCardinalOrder (Set.Iio α)) :
    ∃ F : κ.ord.ToType → Set κ.ord.ToType,
      Pairwise (Disjoint on F) ∧ ∀ ε, F ε ⊆ S ∧ IsStationary (F ε) := by
  classical
  have hκ_cof : Order.cof κ.ord.ToType = κ := by rw [Ordinal.cof_toType, hκ.cof_ord]
  have htype_κ : typeLT κ.ord.ToType = κ.ord := Ordinal.type_toType κ.ord
  have hne : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.mpr hκ.ord_pos.ne'
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  have hcof_lt : ∀ α : κ.ord.ToType, (Order.cof (Set.Iio α)).ord < typeLT κ.ord.ToType :=
    fun α ↦ by
      rw [htype_κ, Cardinal.ord_lt_ord]
      have h1 := Order.cof_le_cardinalMk (Set.Iio α)
      have h2 := Cardinal.mk_Iio_lt α (by rw [htype_κ, Cardinal.mk_ord_toType])
      rw [Cardinal.mk_ord_toType] at h2
      exact h1.trans_lt h2
  let cofRep : κ.ord.ToType → κ.ord.ToType := fun α ↦
    Ordinal.enum ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)
      ⟨(Order.cof (Set.Iio α)).ord, hcof_lt α⟩
  have hreg : Set.IsRegressiveOn cofRep S := by
    intro α hαS
    have hsing : (Order.cof (Set.Iio α)).ord < typeLT (Set.Iio α) :=
      not_le.mp fun hle ↦ hS_sing α hαS ⟨hle⟩
    have hlt : Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) (cofRep α) <
        Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) α := by
      dsimp only [cofRep]
      rw [Ordinal.typein_enum]
      exact hsing.trans_eq (Ordinal.type_Iio_lt α)
    exact (Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)).lt_iff_lt.mp hlt
  obtain ⟨θ, hT⟩ := fodor_pressing_down_of_isRegressiveOn hκ₁ hκ hS hreg
  let T : Set κ.ord.ToType := {α ∈ S | cofRep α = θ}
  obtain ⟨α₀, hα₀⟩ := hT.nonempty
  let μ : Cardinal.{u} := Order.cof (Set.Iio α₀)
  have hμ_lt : μ < κ := by
    have h1 := Order.cof_le_cardinalMk (Set.Iio α₀)
    have h2 := Cardinal.mk_Iio_lt α₀ (by rw [htype_κ, Cardinal.mk_ord_toType])
    rw [Cardinal.mk_ord_toType] at h2
    exact h1.trans_lt h2
  have hcof_T : ∀ α ∈ T, Order.cof (Set.Iio α) = μ := fun α hα ↦ by
    have heq : cofRep α = cofRep α₀ := hα.2.trans hα₀.2.symm
    have h1 := Ordinal.typein_enum ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) (hcof_lt α)
    have h2 := Ordinal.typein_enum ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) (hcof_lt α₀)
    have hord : (Order.cof (Set.Iio α)).ord = (Order.cof (Set.Iio α₀)).ord := by
      change (Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)) (cofRep α) = _ at h1
      change (Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)) (cofRep α₀) = _ at h2
      rw [← h1, ← h2, heq]
    calc Order.cof (Set.Iio α) = (Order.cof (Set.Iio α)).ord.card := (Cardinal.card_ord _).symm
      _ = (Order.cof (Set.Iio α₀)).ord.card := congrArg Ordinal.card hord
      _ = μ := Cardinal.card_ord _
  have hc_ex : ∀ α : T, ∃ c : μ.ord.ToType → Set.Iio α.1, IsCofinal (Set.range c) := by
    rintro ⟨α, hα⟩
    obtain ⟨E, hEcof, hEcard⟩ := Order.exists_cof_eq (Set.Iio α)
    obtain ⟨e⟩ := Cardinal.eq.mp (show #(μ.ord.ToType) = #E by
      rw [Cardinal.mk_ord_toType, hEcard, hcof_T α hα])
    refine ⟨fun ξ ↦ (e ξ).1, fun x ↦ ?_⟩
    obtain ⟨y, hyE, hxy⟩ := hEcof x
    obtain ⟨ξ, hξ⟩ := e.surjective ⟨y, hyE⟩
    exact ⟨(e ξ).1, ⟨ξ, rfl⟩, hxy.trans_eq (congrArg Subtype.val hξ).symm⟩
  let c : (α : T) → μ.ord.ToType → Set.Iio α.1 := fun α ↦ (hc_ex α).choose
  have hc_cof : ∀ α : T, IsCofinal (Set.range (c α)) := fun α ↦ (hc_ex α).choose_spec
  have hclaim : ∃ ξ₀ : μ.ord.ToType, ∀ τ : κ.ord.ToType,
      IsStationary {α : κ.ord.ToType | ∃ h : α ∈ T, τ ≤ (c ⟨α, h⟩ ξ₀).1} := by
    by_contra! hnot
    let τ_ : μ.ord.ToType → κ.ord.ToType := fun ξ ↦ (hnot ξ).choose
    have hD_ex : ∀ ξ : μ.ord.ToType, ∃ D : Set κ.ord.ToType, IsClub D ∧
        Disjoint {α : κ.ord.ToType | ∃ h : α ∈ T, τ_ ξ ≤ (c ⟨α, h⟩ ξ).1} D :=
      fun ξ ↦ not_isStationary_iff.mp (hnot ξ).choose_spec
    let D_ : μ.ord.ToType → Set κ.ord.ToType := fun ξ ↦ (hD_ex ξ).choose
    have hτ_not_cof : ¬ IsCofinal (Set.range τ_) := fun hcof ↦
      (Order.cof_le hcof).not_gt (by
        rw [hκ_cof]
        exact (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType μ)).trans_lt hμ_lt)
    obtain ⟨τ₀, hτ₀⟩ := not_isCofinal_iff.mp hτ_not_cof
    have hnoMax : NoMaxOrder κ.ord.ToType :=
      (noTopOrder_iff_noMaxOrder _).mp
        (Order.one_lt_cof_iff.mp (one_lt_aleph0.trans (aleph0_lt_cof_ord_toType hκ₁ hκ)))
    have hDmem : (⋂ ξ, D_ ξ) ∩ Set.Ioi τ₀ ∈ clubFilter κ hκ₁ hκ := by
      refine (clubFilter κ hκ₁ hκ).inter_mem ?_ ?_
      · refine iInter_mem_clubFilter hκ₁ hκ ?_ fun ξ ↦
          (mem_clubFilter_iff hκ₁ hκ).mpr ⟨D_ ξ, Subset.rfl, (hD_ex ξ).choose_spec.1⟩
        rw [Cardinal.lift_id', Cardinal.lift_id', Cardinal.mk_ord_toType]
        exact hμ_lt
      · exact (mem_clubFilter_iff hκ₁ hκ).mpr
          ⟨Set.Ioi τ₀, Subset.rfl, ⟨DirSupClosed.Ioi τ₀, IsCofinal.Ioi τ₀⟩⟩
    obtain ⟨C, hCsub, hCclub⟩ := (mem_clubFilter_iff hκ₁ hκ).mp hDmem
    obtain ⟨α, hαT, hαC⟩ := hT hCclub
    obtain ⟨y, ⟨ξ, rfl⟩, hy⟩ := hc_cof ⟨α, hαT⟩ ⟨τ₀, (hCsub hαC).2⟩
    have h2 : (c ⟨α, hαT⟩ ξ).1 < τ_ ξ := by
      by_contra! hle
      exact Set.disjoint_left.mp (hD_ex ξ).choose_spec.2 ⟨hαT, hle⟩
        (Set.mem_iInter.mp (hCsub hαC).1 ξ)
    exact (hy.trans_lt (h2.trans (hτ₀ (τ_ ξ) ⟨ξ, rfl⟩))).false
  obtain ⟨ξ₀, hξ₀⟩ := hclaim
  let g : κ.ord.ToType → κ.ord.ToType := fun α ↦ if h : α ∈ T then (c ⟨α, h⟩ ξ₀).1 else α
  obtain ⟨F, hdisj, hF⟩ := solovay_splitting_of_unbounded_regressive hκ₁ hκ (T := T) (g := g)
    (fun α hα ↦ show g α < α by
      simpa only [g, hα, ↓reduceDIte] using show (c ⟨α, hα⟩ ξ₀).1 < α from (c ⟨α, hα⟩ ξ₀).2)
    (fun τ ↦ (hξ₀ τ).mono fun α ⟨hα, hτ⟩ ↦
      ⟨hα, by simpa only [g, hα, ↓reduceDIte] using hτ⟩)
  exact ⟨F, hdisj, fun ε ↦ ⟨(hF ε).1.trans fun _ h ↦ h.1, (hF ε).2⟩⟩

private lemma solovay_splitting_nonreflecting {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ)
    (hκ : κ.IsRegular) {T : Set κ.ord.ToType} (hT : IsStationary T)
    (hT_reg : ∀ α ∈ T, IsRegularCardinalOrder (Set.Iio α))
    (hT_nonref : ∀ α ∈ T, ¬ IsStationary ((Subtype.val : Set.Iio α → κ.ord.ToType) ⁻¹' T)) :
    ∃ F : κ.ord.ToType → Set κ.ord.ToType,
      Pairwise (Disjoint on F) ∧ ∀ ε, F ε ⊆ T ∧ IsStationary (F ε) := by
  classical
  have hκ_gt : ℵ₀ < Order.cof κ.ord.ToType := aleph0_lt_cof_ord_toType hκ₁ hκ
  have hκ_ne : Order.cof κ.ord.ToType ≠ ℵ₀ := hκ_gt.ne'
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  have hne : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.mpr hκ.ord_pos.ne'
  have hnoMax : NoMaxOrder κ.ord.ToType :=
    (noTopOrder_iff_noMaxOrder _).mp (Order.one_lt_cof_iff.mp (one_lt_aleph0.trans hκ_gt))
  have hC_ex : ∀ α : T, ∃ C : Set (Set.Iio α.1),
      IsClub C ∧ Disjoint ((Subtype.val : Set.Iio α.1 → κ.ord.ToType) ⁻¹' T) C :=
    fun α ↦ not_isStationary_iff.mp (hT_nonref α.1 α.2)
  let C_ : (α : T) → Set (Set.Iio α.1) := fun α ↦ (hC_ex α).choose
  let c : (α : T) → Set.Iio α.1 → Set.Iio α.1 := fun α ↦
    Subtype.val ∘ @Order.enum (Set.Iio α.1) _ _ (hT_reg α.1 α.2)
      (C_ α) (hC_ex α).choose_spec.1.isCofinal
  have hc_norm : ∀ α : T, Order.IsNormal (c α) := fun α ↦
    @IsClub.isNormal_enum (Set.Iio α.1) _ _ (hT_reg α.1 α.2) (C_ α)
      (hC_ex α).choose_spec.1
  have hc_cof : ∀ α : T, IsCofinal (Set.range (c α)) := fun α x ↦ by
    obtain ⟨y, hyC, hxy⟩ := (hC_ex α).choose_spec.1.isCofinal x
    let e := @Order.enum (Set.Iio α.1) _ _ (hT_reg α.1 α.2)
      (C_ α) (hC_ex α).choose_spec.1.isCofinal
    obtain ⟨ξ, hξ⟩ := e.surjective ⟨y, hyC⟩
    exact ⟨(c α ξ), ⟨ξ, rfl⟩, hxy.trans_eq (congrArg Subtype.val hξ).symm⟩
  have hc_notMem : ∀ (α : T) (ξ : Set.Iio α.1), (c α ξ).1 ∉ T := fun α ξ hmem ↦ by
    let e := @Order.enum (Set.Iio α.1) _ _ (hT_reg α.1 α.2)
      (C_ α) (hC_ex α).choose_spec.1.isCofinal
    exact Set.disjoint_left.mp (hC_ex α).choose_spec.2 hmem (e ξ).2
  have hclaim : ∃ ξ₀ : κ.ord.ToType, ∀ τ : κ.ord.ToType,
      IsStationary {α : κ.ord.ToType | ∃ hTα : α ∈ T, ∃ hξ : ξ₀ < α,
        τ ≤ (c ⟨α, hTα⟩ ⟨ξ₀, hξ⟩).1} := by
    by_contra! hnot
    let τ_ : κ.ord.ToType → κ.ord.ToType := fun ξ ↦ (hnot ξ).choose
    have hD_ex : ∀ ξ : κ.ord.ToType, ∃ D : Set κ.ord.ToType, IsClub D ∧
        Disjoint {α : κ.ord.ToType | ∃ hTα : α ∈ T, ∃ hξ : ξ < α,
          τ_ ξ ≤ (c ⟨α, hTα⟩ ⟨ξ, hξ⟩).1} D :=
      fun ξ ↦ not_isStationary_iff.mp (hnot ξ).choose_spec
    let D_ : κ.ord.ToType → Set κ.ord.ToType := fun ξ ↦ (hD_ex ξ).choose
    let D : Set κ.ord.ToType :=
      (Set.diagInter D_ ∩ {β : κ.ord.ToType | Order.IsSuccLimit β}) ∩
        Set.diagInter (fun ξ ↦ Set.Ioi (τ_ ξ))
    have hD_isClub : IsClub D := IsClub.inter hκ_ne
      (IsClub.inter hκ_ne (IsClub.diagInter hκ_ne fun ξ ↦ (hD_ex ξ).choose_spec.1)
        (isClub_isSuccLimit hκ_gt))
      (IsClub.diagInter hκ_ne fun ξ ↦ ⟨DirSupClosed.Ioi (τ_ ξ), IsCofinal.Ioi (τ_ ξ)⟩)
    obtain ⟨γ₀, hγ₀T, hγ₀D⟩ := hT hD_isClub
    obtain ⟨γ₁, hγ₁T, hγ₁D, hγ₀γ₁⟩ :=
      hT (IsClub.inter hκ_ne hD_isClub ⟨DirSupClosed.Ioi γ₀, IsCofinal.Ioi γ₀⟩)
    let A : Set (Set.Iio γ₁) := {ξ : Set.Iio γ₁ | γ₀ ≤ (c ⟨γ₁, hγ₁T⟩ ξ).1}
    have hAne : A.Nonempty := by
      obtain ⟨_, ⟨ξ, rfl⟩, hy⟩ := hc_cof ⟨γ₁, hγ₁T⟩ ⟨γ₀, hγ₀γ₁⟩
      exact ⟨ξ, hy⟩
    let ξ : Set.Iio γ₁ := wellFounded_lt.min A hAne
    have hξA : γ₀ ≤ (c ⟨γ₁, hγ₁T⟩ ξ).1 := wellFounded_lt.min_mem A hAne
    have hξ_min : ∀ η : Set.Iio γ₁, η < ξ → (c ⟨γ₁, hγ₁T⟩ η).1 < γ₀ := fun η hηξ ↦ by
      by_contra! hle
      exact wellFounded_lt.not_lt_min A (x := η) hle hηξ
    have hγ₀_lt_c : γ₀ < (c ⟨γ₁, hγ₁T⟩ ξ).1 :=
      lt_of_le_of_ne hξA fun heq ↦ hc_notMem ⟨γ₁, hγ₁T⟩ ξ (heq.symm ▸ hγ₀T)
    have hξ_lt_γ₀ : ξ.1 < γ₀ := by
      by_cases hlim : Order.IsSuccLimit ξ
      · have hlub := (hc_norm ⟨γ₁, hγ₁T⟩).isLUB_image_Iio_of_isSuccLimit hlim
        have hup : ⟨γ₀, hγ₀γ₁⟩ ∈ upperBounds (c ⟨γ₁, hγ₁T⟩ '' Set.Iio ξ) := by
          rintro _ ⟨η, hηξ, rfl⟩
          exact (hξ_min η hηξ).le
        exact (hγ₀_lt_c.not_ge (hlub.2 hup)).elim
      · rcases Order.not_isSuccLimit_iff.mp hlim with hmin | hnotpre
        · obtain ⟨b, hb⟩ := not_isMin_iff.mp hγ₀D.1.2.not_isMin
          exact lt_of_le_of_lt (hmin.isBot ⟨b, hb.trans hγ₀γ₁⟩) hb
        · obtain ⟨η, hηξ⟩ := Order.not_isSuccPrelimit_iff.mp hnotpre
          have hη_lt_γ₀ : η.1 < γ₀ :=
            lt_of_le_of_lt ((hc_norm ⟨γ₁, hγ₁T⟩).strictMono.id_le η) (hξ_min η hηξ.lt)
          have hsucc_eq_ξ : Order.succ η.1 = ξ.1 := by
            refine le_antisymm (Order.succ_le_iff.mpr hηξ.lt) (le_of_not_gt fun hgt ↦ ?_)
            have hlt : η < (⟨Order.succ η.1, hgt.trans ξ.2⟩ : Set.Iio γ₁) :=
              Order.lt_succ_of_not_isMax (not_isMax_of_lt (show η.1 < ξ.1 from hηξ.lt))
            exact hηξ.2 hlt (show (⟨Order.succ η.1, hgt.trans ξ.2⟩ : Set.Iio γ₁) < ξ from hgt)
          exact hsucc_eq_ξ ▸ hγ₀D.1.2.succ_lt hη_lt_γ₀
    have hc_lt_τ : (c ⟨γ₁, hγ₁T⟩ ξ).1 < τ_ ξ.1 := by
      by_contra! hle
      exact Set.disjoint_left.mp (hD_ex ξ.1).choose_spec.2 ⟨hγ₁T, ξ.2, hle⟩
        (Set.mem_diagInter_iff.mp hγ₁D.1.1 ξ.1 ξ.2)
    exact (hγ₀_lt_c.trans (hc_lt_τ.trans
      (Set.mem_diagInter_iff.mp hγ₀D.2 ξ.1 hξ_lt_γ₀))).false
  obtain ⟨ξ₀, hξ₀⟩ := hclaim
  let T' : Set κ.ord.ToType := {α ∈ T | ξ₀ < α}
  let g : κ.ord.ToType → κ.ord.ToType :=
    fun α ↦ if h : α ∈ T' then (c ⟨α, h.1⟩ ⟨ξ₀, h.2⟩).1 else α
  obtain ⟨F, hdisj, hF⟩ := solovay_splitting_of_unbounded_regressive hκ₁ hκ (T := T') (g := g)
    (fun α hα ↦ show g α < α by
      simpa only [g, hα, ↓reduceDIte] using
        show (c ⟨α, hα.1⟩ ⟨ξ₀, hα.2⟩).1 < α from (c ⟨α, hα.1⟩ ⟨ξ₀, hα.2⟩).2)
    (fun τ ↦ (hξ₀ τ).mono fun α ⟨hTα, hξ, hτ⟩ ↦
      ⟨⟨hTα, hξ⟩, by
        have hmem : α ∈ T' := ⟨hTα, hξ⟩
        simpa only [g, hmem, ↓reduceDIte] using hτ⟩)
  exact ⟨F, hdisj, fun ε ↦ ⟨(hF ε).1.trans fun _ h ↦ h.1, (hF ε).2⟩⟩

/-- **Solovay's stationary splitting theorem** on regular uncountable cardinals: for every
regular uncountable cardinal `κ ≥ ℵ₁`, every stationary subset `S ⊆ κ.ord.ToType` partitions into
`κ` pairwise disjoint stationary subsets. -/
theorem solovay_stationary_splitting {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular)
    {S : Set κ.ord.ToType} (hS : IsStationary S) :
    ∃ F : κ.ord.ToType → Set κ.ord.ToType,
      (⋃ ε, F ε) = S ∧ Pairwise (Disjoint on F) ∧ ∀ ε, IsStationary (F ε) := by
  classical
  have hκ_gt : ℵ₀ < Order.cof κ.ord.ToType := aleph0_lt_cof_ord_toType hκ₁ hκ
  have hκ_ne : Order.cof κ.ord.ToType ≠ ℵ₀ := hκ_gt.ne'
  have hne : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.mpr hκ.ord_pos.ne'
  have hnoMax : NoMaxOrder κ.ord.ToType :=
    (noTopOrder_iff_noMaxOrder _).mp (Order.one_lt_cof_iff.mp (one_lt_aleph0.trans hκ_gt))
  let S₀ : Set κ.ord.ToType := S ∩ {α : κ.ord.ToType | Order.IsSuccLimit α}
  have hS₀ : IsStationary S₀ := fun C hC ↦ by
    obtain ⟨α, hxS, hxC, hxlim⟩ := hS (hC.inter hκ_ne (isClub_isSuccLimit hκ_gt))
    exact ⟨α, ⟨hxS, hxlim⟩, hxC⟩
  let Ssing : Set κ.ord.ToType := {α ∈ S₀ | ¬ IsRegularCardinalOrder (Set.Iio α)}
  let Somega : Set κ.ord.ToType :=
    {α ∈ S₀ | IsRegularCardinalOrder (Set.Iio α) ∧ Order.cof (Set.Iio α) = ℵ₀}
  let U : Set κ.ord.ToType :=
    {α ∈ S₀ | IsRegularCardinalOrder (Set.Iio α) ∧ ℵ₀ < Order.cof (Set.Iio α)}
  have hSomega_not : ¬ IsStationary Somega := by
    by_cases hemp : Somega = ∅
    · rw [hemp]; exact not_isStationary_empty
    · obtain ⟨α₀, hα₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      refine not_isStationary_of_forall_eq α₀ fun α hα ↦ ?_
      have heq : ∀ β ∈ Somega,
          Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) β =
            Cardinal.aleph0.ord := fun β ⟨_, hregβ, hcofβ⟩ ↦ by
        have h1 := (@Order.ord_cof_eq_type_lt (Set.Iio β) _ _ hregβ).symm
        rw [hcofβ] at h1
        exact (Ordinal.type_Iio_lt β).symm.trans h1
      exact (Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)).injective
        ((heq α hα).trans (heq α₀ hα₀).symm)
  have hS₀_sub : S₀ ⊆ Ssing ∪ (Somega ∪ U) := fun α hαS₀ ↦ by
    by_cases hreg : IsRegularCardinalOrder (Set.Iio α)
    · have : Nonempty (Set.Iio α) := hαS₀.2.nonempty_Iio.to_subtype
      have : NoMaxOrder (Set.Iio α) := hαS₀.2.isSuccPrelimit.noMaxOrder_Iio
      rcases (Order.aleph0_le_cof (α := Set.Iio α)).eq_or_lt with hco | hco
      · exact Or.inr (Or.inl ⟨hαS₀, hreg, hco.symm⟩)
      · exact Or.inr (Or.inr ⟨hαS₀, hreg, hco⟩)
    · exact Or.inl ⟨hαS₀, hreg⟩
  rcases (isStationary_union_iff hκ_ne).mp (hS₀.mono hS₀_sub) with hSing | hRest
  · obtain ⟨F, hdisj, hF⟩ := solovay_splitting_singular hκ₁ hκ hSing fun α hα ↦ hα.2
    exact absorb_remainder hdisj (fun ε ↦ ⟨(hF ε).1.trans fun _ h ↦ h.1.1, (hF ε).2⟩)
  · have hU : IsStationary U := by
      rcases (isStationary_union_iff hκ_ne).mp hRest with hOm | hU
      · exact (hSomega_not hOm).elim
      · exact hU
    let W : Set κ.ord.ToType :=
      {α ∈ U | IsStationary ((Subtype.val : Set.Iio α → κ.ord.ToType) ⁻¹' U)}
    have hU_sub : U ⊆ (U \ W) ∪ W := fun α hα ↦
      if h : α ∈ W then Or.inr h else Or.inl ⟨hα, h⟩
    rcases (isStationary_union_iff hκ_ne).mp (hU.mono hU_sub) with hT | hW
    · obtain ⟨F, hdisj, hF⟩ := solovay_splitting_nonreflecting hκ₁ hκ hT
        (fun α hα ↦ hα.1.2.1) (fun α hα hst ↦ hα.2 ⟨hα.1, hst.mono fun _ hx ↦ hx.1⟩)
      exact absorb_remainder hdisj (fun ε ↦ ⟨(hF ε).1.trans fun _ h ↦ h.1.1.1, (hF ε).2⟩)
    · let Sstar : Set κ.ord.ToType :=
        {α ∈ W | ¬ IsStationary ((Subtype.val : Set.Iio α → κ.ord.ToType) ⁻¹' W)}
      have hSstar : IsStationary Sstar := fun C hC ↦ by
        let C' : Set κ.ord.ToType :=
          {β : κ.ord.ToType | (C ∩ Set.Iio β).Nonempty ∧ IsLUB (C ∩ Set.Iio β) β}
        have hWC'_ne : (W ∩ C').Nonempty := hW (isClub_derived hκ_gt hC)
        let α : κ.ord.ToType := wellFounded_lt.min (W ∩ C') hWC'_ne
        have hαWC' : α ∈ W ∩ C' := wellFounded_lt.min_mem (W ∩ C') hWC'_ne
        have hαC : α ∈ C := hC.isLUB_mem Set.inter_subset_left hαWC'.2.1 hαWC'.2.2
        have hC_pre_club : IsClub ((Subtype.val : Set.Iio α → κ.ord.ToType) ⁻¹' C) := by
          refine ⟨fun d hd hne' _ b hb ↦ ?_, fun x ↦ ?_⟩
          · have hdir' : DirectedOn (· ≤ ·) (Subtype.val '' d) := by
              rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
              rcases le_total x y with hxy | hyx
              · exact ⟨y.1, ⟨y, hy, rfl⟩, hxy, le_rfl⟩
              · exact ⟨x.1, ⟨x, hx, rfl⟩, le_rfl, hyx⟩
            have hb' : IsLUB (Subtype.val '' d) b.1 :=
              ⟨by rintro _ ⟨x, hx, rfl⟩; exact hb.1 hx, fun u hu ↦ by
                by_contra! hub
                have hu_sub : (⟨u, hub.trans b.2⟩ : Set.Iio α) ∈ upperBounds d :=
                  fun x hx ↦ hu ⟨x, hx, rfl⟩
                exact hub.not_ge (hb.2 hu_sub)⟩
            exact hC.dirSupClosed (by rintro _ ⟨x, hx, rfl⟩; exact hd hx)
              (hne'.image Subtype.val) hdir' hb'
          · have hnot : ¬ x.1 ∈ upperBounds (C ∩ Set.Iio α) :=
              fun hx ↦ x.2.not_ge (hαWC'.2.2.2 hx)
            simp only [mem_upperBounds, not_forall, not_le] at hnot
            obtain ⟨y, ⟨hyC, hyα⟩, hxy⟩ := hnot
            exact ⟨⟨y, hyα⟩, hyC, hxy.le⟩
        let Cpre_der : Set (Set.Iio α) :=
          {β : Set.Iio α |
            (((Subtype.val : Set.Iio α → κ.ord.ToType) ⁻¹' C) ∩ Set.Iio β).Nonempty ∧
              IsLUB (((Subtype.val : Set.Iio α → κ.ord.ToType) ⁻¹' C) ∩ Set.Iio β) β}
        have hW_disj : Disjoint ((Subtype.val : Set.Iio α → κ.ord.ToType) ⁻¹' W) Cpre_der := by
          rw [Set.disjoint_left]
          intro β hβW hβder
          have hβC' : β.1 ∈ C' :=
            ⟨⟨hβder.1.choose.1, hβder.1.choose_spec.1, hβder.1.choose_spec.2⟩,
              ⟨fun _ hc ↦ hc.2.le, fun u hu ↦ by
                by_contra! huβ
                have hu_sub : (⟨u, huβ.trans β.2⟩ : Set.Iio α) ∈
                    upperBounds
                      (((Subtype.val : Set.Iio α → κ.ord.ToType) ⁻¹' C) ∩ Set.Iio β) :=
                  fun z hz ↦ hu ⟨hz.1, hz.2⟩
                exact huβ.not_ge (hβder.2.2 hu_sub)⟩⟩
          exact wellFounded_lt.not_lt_min (W ∩ C') ⟨hβW, hβC'⟩ β.2
        have hnotW : ¬ IsStationary ((Subtype.val : Set.Iio α → κ.ord.ToType) ⁻¹' W) :=
          not_isStationary_iff.mpr
            ⟨Cpre_der, isClub_derived hαWC'.1.1.2.2 hC_pre_club, hW_disj⟩
        exact ⟨α, ⟨hαWC'.1, hnotW⟩, hαC⟩
      obtain ⟨F, hdisj, hF⟩ := solovay_splitting_nonreflecting hκ₁ hκ hSstar
        (fun α hα ↦ hα.1.1.2.1) (fun α hα hst ↦ hα.2 (hst.mono fun _ hx ↦ hx.1))
      exact absorb_remainder hdisj (fun ε ↦ ⟨(hF ε).1.trans fun _ h ↦ h.1.1.1.1, (hF ε).2⟩)

end SolovaySplitting

end Cardinal

namespace Order

section SolovayOrder

private noncomputable def ordCofToTypeOrderIso {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] : (Order.cof α).ord.ToType ≃o α :=
  (Ordinal.ToType.mk.symm.trans
    { toFun := fun x ↦ ⟨x.1, Order.ord_cof_eq_type_lt (α := α) ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, (Order.ord_cof_eq_type_lt (α := α)).symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }).trans
    (OrderIso.ofRelIsoLT (Ordinal.enum ((· < ·) : α → α → Prop)))

private lemma orderIso_isClub_image {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {C : Set α} (hC : IsClub C) : IsClub (e '' C) := by
  refine ⟨?_, fun b ↦ ?_⟩
  · intro d hd hne hdir a ha
    have hed : e.symm '' d ⊆ C := by
      rintro x ⟨y, hy, rfl⟩
      obtain ⟨z, hzC, hzy⟩ := hd hy
      simpa [← hzy] using hzC
    have hdir' : DirectedOn (· ≤ ·) (e.symm '' d) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.symm.monotone hxz, e.symm.monotone hyz⟩
    have ha' : IsLUB (e.symm '' d) (e.symm a) :=
      ⟨by rintro _ ⟨y, hy, rfl⟩; exact e.symm.monotone (ha.1 hy),
        fun b hb ↦ e.symm_apply_le.mpr (ha.2 fun y hy ↦ e.symm_apply_le.mp (hb ⟨y, hy, rfl⟩))⟩
    exact ⟨e.symm a, hC.dirSupClosed hed (hne.image e.symm) hdir' ha', e.apply_symm_apply a⟩
  · obtain ⟨x, hxC, hbx⟩ := hC.isCofinal (e.symm b)
    exact ⟨e x, ⟨x, hxC, rfl⟩, e.symm_apply_le.mp hbx⟩

private lemma orderIso_isStationary_image {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {S : Set α} (hS : IsStationary S) : IsStationary (e '' S) := by
  intro D hD
  obtain ⟨x, hxS, y, hyD, hxy⟩ := hS (orderIso_isClub_image e.symm hD)
  exact ⟨e x, ⟨x, hxS, rfl⟩, by rwa [← hxy, e.apply_symm_apply]⟩

/-- **Solovay's stationary splitting theorem** on any regular cardinal order `α` of uncountable
cofinality (`ℵ₀ < Order.cof α`). -/
theorem solovay_stationary_splitting {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : ℵ₀ < Order.cof α) {S : Set α} (hS : IsStationary S) :
    ∃ F : α → Set α, (⋃ i, F i) = S ∧ Pairwise (Disjoint on F) ∧ ∀ i, IsStationary (F i) := by
  let κ : Cardinal.{u} := Order.cof α
  have hκ₁ : ℵ₁ ≤ κ := aleph_one_le_iff.mpr hα
  have hκreg : κ.IsRegular := ⟨hα.le, (Order.cof_ord_cof α).ge⟩
  let e : κ.ord.ToType ≃o α := ordCofToTypeOrderIso
  have hSe : IsStationary (e.symm '' S) := orderIso_isStationary_image e.symm hS
  obtain ⟨G, hGu, hGdisj, hGstat⟩ := Cardinal.solovay_stationary_splitting hκ₁ hκreg hSe
  refine ⟨fun i ↦ e '' G (e.symm i), ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, y, hyG, rfl⟩
      have hy : y ∈ ⋃ ε, G ε := Set.mem_iUnion.mpr ⟨e.symm i, hyG⟩
      rw [hGu] at hy
      obtain ⟨z, hzS, hzy⟩ := hy
      simpa [← hzy] using hzS
    · intro hxS
      have hx : e.symm x ∈ e.symm '' S := ⟨x, hxS, rfl⟩
      rw [← hGu, Set.mem_iUnion] at hx
      obtain ⟨ε, hε⟩ := hx
      exact ⟨e ε, e.symm x, by simpa using hε, e.apply_symm_apply x⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h2⟩
    exact Set.disjoint_left.mp (hGdisj fun h ↦ hij (e.symm.injective h))
      hy₁ (e.injective h2.symm ▸ hy₂)
  · intro i
    exact orderIso_isStationary_image e (hGstat (e.symm i))

end SolovayOrder

end Order

/-! ### Part 5: Non-Degenerate Concrete and Sharpness Witnesses -/

namespace Cardinal

section Witnesses

/-- Concrete Fodor pressing-down witness on `(ℵ₁ : Cardinal.{u}).ord.ToType`: a non-constant
regressive predecessor/limit-reset map on `Set.Ioi ⊥` has a stationary fiber. -/
theorem exists_stationary_fiber_pred_aleph_one :
    let κ : Cardinal.{u} := ℵ₁
    let bot0 : κ.ord.ToType := Ordinal.ToType.mk ⟨0, isRegular_aleph_one.ord_pos⟩
    ∃ f : κ.ord.ToType → κ.ord.ToType,
      Set.IsRegressiveOn f (Set.Ioi bot0) ∧ (∀ β, f (Order.succ β) = β) ∧
      ∃ γ : κ.ord.ToType, IsStationary {α ∈ Set.Ioi bot0 | f α = γ} := by
  classical
  intro κ bot0
  have hκ₁ : (ℵ₁ : Cardinal.{u}) ≤ κ := le_rfl
  have hκreg : κ.IsRegular := isRegular_aleph_one
  have hκgt : ℵ₀ < κ := aleph_one_le_iff.mp hκ₁
  have hne : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.mpr hκreg.ord_pos.ne'
  have hnoMax : NoMaxOrder κ.ord.ToType :=
    (noTopOrder_iff_noMaxOrder _).mp
      (Order.one_lt_cof_iff.mp (one_lt_aleph0.trans (by
        rw [Ordinal.cof_toType, hκreg.cof_ord]; exact hκgt)))
  let f : κ.ord.ToType → κ.ord.ToType :=
    fun α ↦ if h : ∃ β, Order.succ β = α then h.choose else bot0
  have hreg : Set.IsRegressiveOn f (Set.Ioi bot0) := by
    intro α hα
    dsimp only [f]
    split_ifs with h
    · exact (Order.lt_succ_of_not_isMax (not_isMax h.choose)).trans_eq h.choose_spec
    · exact hα
  have hsucc_eq : ∀ β : κ.ord.ToType, f (Order.succ β) = β := fun β ↦ by
    have hex : ∃ β', Order.succ β' = Order.succ β := ⟨β, rfl⟩
    dsimp only [f]
    simp only [hex, ↓reduceDIte]
    have h1 : hex.choose < Order.succ β :=
      (Order.lt_succ_of_not_isMax (not_isMax hex.choose)).trans_eq hex.choose_spec
    have h2 : β < Order.succ hex.choose :=
      (Order.lt_succ_of_not_isMax (not_isMax β)).trans_eq hex.choose_spec.symm
    exact le_antisymm (Order.lt_succ_iff.mp h1) (Order.lt_succ_iff.mp h2)
  have hclub : IsClub (Set.Ioi bot0) := ⟨DirSupClosed.Ioi bot0, IsCofinal.Ioi bot0⟩
  have hstat : IsStationary (Set.Ioi bot0) :=
    hclub.isStationary (by rw [Ordinal.cof_toType, hκreg.cof_ord]; exact hκgt.ne')
  exact ⟨f, hreg, hsucc_eq, fodor_pressing_down_of_isRegressiveOn hκ₁ hκreg hstat hreg⟩

/-- Concrete Solovay stationary splitting witness on `cofOmegaSet (ℵ₁ : Cardinal.{u})`. -/
theorem solovay_stationary_splitting_cofOmegaSet_aleph_one :
    ∃ F : (ℵ₁ : Cardinal.{u}).ord.ToType → Set (ℵ₁ : Cardinal.{u}).ord.ToType,
      (⋃ ε, F ε) = cofOmegaSet (ℵ₁ : Cardinal.{u}) ∧ Pairwise (Disjoint on F) ∧
        ∀ ε, IsStationary (F ε) :=
  solovay_stationary_splitting le_rfl isRegular_aleph_one isStationary_cofOmegaSet_aleph_one

end Witnesses

end Cardinal

namespace Order

section Witnesses

/-- Sharpness of `ℵ₀ < Order.cof α` in Fodor's lemma: `Nat.pred` is regressive on the
stationary set `Set.Ioi (0 : ℕ)`, yet no fiber is stationary in `ℕ`. -/
theorem not_exists_isStationary_fiber_pred_nat :
    IsStationary (Set.Ioi (0 : ℕ)) ∧ Set.IsRegressiveOn Nat.pred (Set.Ioi (0 : ℕ)) ∧
      ¬ ∃ k : ℕ, IsStationary {n ∈ Set.Ioi (0 : ℕ) | Nat.pred n = k} := by
  refine ⟨?_, Set.isRegressiveOn_pred_Ioi_zero, ?_⟩
  · intro C hC
    obtain ⟨n, hnC, h1n⟩ := hC.isCofinal 1
    exact ⟨n, h1n, hnC⟩
  · rintro ⟨k, hk⟩
    have hclub : IsClub (Set.Ioi (k + 1)) := ⟨DirSupClosed.Ioi (k + 1), IsCofinal.Ioi (k + 1)⟩
    obtain ⟨n, ⟨hnpos, hpred⟩, hn_gt⟩ := hk hclub
    change 0 < n at hnpos
    change k + 1 < n at hn_gt
    rw [Nat.pred_eq_sub_one] at hpred
    omega

end Witnesses

end Order

namespace Set

section Witnesses

/-- Concrete Ulam matrix witness at `μ = ℵ₀` (giving a matrix of size `ℵ₀ × ℵ₁`). -/
theorem isSuccessorUlamMatrix_successorUlamMatrix_aleph0 :
    IsSuccessorUlamMatrix (ℵ₀ : Cardinal.{u}) (successorUlamMatrix ℵ₀) :=
  isSuccessorUlamMatrix_successorUlamMatrix le_rfl

end Witnesses

end Set

namespace Set.CountableSubset

section Witnesses

/-- Concrete single-operation Skolem closure witness on `ℕ` containing `{0}`. -/
theorem exists_skolemSingleClosedSet_subset_Ici_nat :
    ∃ g : List ℕ → ℕ, skolemSingleClosedSet g ⊆ Set.Ici (singleton (0 : ℕ)) :=
  exists_skolemSingleClosedSet_subset_of_isClub (isClub_Ici (singleton (0 : ℕ)))

end Witnesses

end Set.CountableSubset
