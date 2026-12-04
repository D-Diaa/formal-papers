module

public import Mathlib.Order.PFilter
public import Mathlib.Order.SupClosed

/-!
# Deductive Detachment, Co-Implication Ideals, and the Algebraic Deduction Theorem

This module develops detachment closure predicates on sets equipped with Heyting implication (`⇨`)
or co-Heyting difference (`\`), deductive characterizations of order ideals and order filters, and
the algebraic deduction theorem and congruence theory of order ideals in generalized co-Heyting
algebras:

- Modus ponens closure (`Set.IsModusPonensClosed`) and co-implication detachment closure
  (`Set.IsCoimpClosed`), stability under intersections, directed unions, and homomorphic preimages,
  and bare-operation polarity-reversal duality on `αᵒᵈ` (`OrderDual.instSDiff`,
  `OrderDual.instHImp`, `Set.isCoimpClosed_preimage_ofDual_iff`,
  `Set.isModusPonensClosed_preimage_ofDual_iff`).
- Co-Heyting difference bounds for binary joins, binary meets, and nested differences
  (`sup_sdiff_sup_le`, `inf_sdiff_inf_le`, `sdiff_sdiff_sdiff_le_sup`), deductive characterizations
  of `Order.IsIdeal` in generalized co-Heyting algebras via `⊥`-membership and `Set.IsCoimpClosed`
  (`Order.isIdeal_iff_bot_mem_and_isCoimpClosed`, `Order.Ideal.ofCoimpClosed`), and dually of
  `Order.IsPFilter` in generalized Heyting algebras via `⊤`-membership and
  `Set.IsModusPonensClosed` (`Order.isPFilter_iff_top_mem_and_isModusPonensClosed`,
  `Order.PFilter.ofModusPonensClosed`).
- Compatibility of `Order.Ideal.principal` with binary and finite joins
  (`Order.Ideal.principal_sup`, `Order.Ideal.principal_finsetSup`), the algebraic deduction theorem
  for principal and finite-join ideal extensions (`Order.Ideal.mem_sup_principal_iff_sdiff_mem`,
  `Order.Ideal.mem_sup_finsetSup_principal_iff`,
  `Order.Ideal.mem_sup_finsetSup_principal_apply_iff`,
  `Order.Ideal.sup_principal_eq_top_iff_hnot_mem`), and the symmetric co-implication congruence
  `Order.Ideal.sdiffSetoid` compatible with `⊔`, `⊓`, and `\` whose `⊥`-class recovers the ideal.
- Concrete singleton closure (`Set.isCoimpClosed_singleton_bot`,
  `Set.isModusPonensClosed_singleton_top`) and nontrivial positive, proper, `⊥`-excluding, and
  lower-set non-closure separation witnesses (`exists_nontrivial_proper_isCoimpClosed`,
  `exists_nontrivial_isCoimpClosed_bot_notMem`, `not_isCoimpClosed_lowerSet_boolProd`,
  `exists_bot_mem_isLowerSet_not_isCoimpClosed`).

## Main declarations

- `Set.IsModusPonensClosed`, `Set.IsCoimpClosed`: detachment closure under `⇨` and `\`.
- `OrderDual.instSDiff`, `OrderDual.instHImp`, `OrderDual.ofDual_sdiff`, `OrderDual.ofDual_himp`,
  `Set.isCoimpClosed_preimage_ofDual_iff`, `Set.isModusPonensClosed_preimage_ofDual_iff`:
  bare-operation polarity reversal between `⇨` and `\` on `αᵒᵈ`.
- `sup_sdiff_sup_le`, `inf_sdiff_inf_le`, `sdiff_sdiff_sdiff_le_sup`: co-Heyting difference bounds
  for `⊔`, `⊓`, and `\`.
- `Order.isIdeal_iff_bot_mem_and_isCoimpClosed`, `Order.Ideal.ofCoimpClosed`: deductive
  characterization and constructor for order ideals in generalized co-Heyting algebras.
- `Order.isPFilter_iff_top_mem_and_isModusPonensClosed`, `Order.PFilter.ofModusPonensClosed`:
  deductive characterization and constructor for order filters in generalized Heyting algebras.
- `Order.Ideal.principal_sup`, `Order.Ideal.principal_finsetSup`,
  `Order.Ideal.mem_sup_principal_iff_sdiff_mem`, `Order.Ideal.mem_sup_finsetSup_principal_iff`,
  `Order.Ideal.mem_sup_finsetSup_principal_apply_iff`,
  `Order.Ideal.sup_principal_eq_top_iff_hnot_mem`: principal join homomorphisms and co-Heyting
  algebraic deduction theorems.
- `Order.Ideal.sdiffSetoid`, `Order.Ideal.sdiffSetoid_sup`, `Order.Ideal.sdiffSetoid_inf`,
  `Order.Ideal.sdiffSetoid_sdiff`, `Order.Ideal.setOf_sdiffSetoid_bot_eq`: ideal congruence and
  zero-class recovery.
- `Set.isCoimpClosed_singleton_bot`, `Set.isModusPonensClosed_singleton_top`,
  `exists_nontrivial_proper_isCoimpClosed`, `exists_nontrivial_isCoimpClosed_bot_notMem`,
  `not_isCoimpClosed_lowerSet_boolProd`, `exists_bot_mem_isLowerSet_not_isCoimpClosed`: singleton
  closure and nontrivial separation witnesses.
-/

public section

namespace OrderDual

section OrderDualPolarity

/-- Reversed-polarity difference on `αᵒᵈ` induced by an implication operation `⇨` on `α`, setting
`a \ b := b ⇨ a`. -/
instance instSDiff {α : Type*} [HImp α] : SDiff αᵒᵈ where
  sdiff a b := toDual (ofDual b ⇨ ofDual a)

/-- Reversed-polarity implication on `αᵒᵈ` induced by a difference operation `\` on `α`, setting
`a ⇨ b := b \ a`. -/
instance instHImp {α : Type*} [SDiff α] : HImp αᵒᵈ where
  himp a b := toDual (ofDual b \ ofDual a)

/-- Unfolding `\` on `αᵒᵈ` for any carrier `α` equipped with `⇨`. -/
@[simp]
theorem ofDual_sdiff {α : Type*} [HImp α] (a b : αᵒᵈ) :
    ofDual (a \ b) = ofDual b ⇨ ofDual a :=
  rfl

/-- Unfolding `⇨` on `αᵒᵈ` for any carrier `α` equipped with `\`. -/
@[simp]
theorem ofDual_himp {α : Type*} [SDiff α] (a b : αᵒᵈ) :
    ofDual (a ⇨ b) = ofDual b \ ofDual a :=
  rfl

end OrderDualPolarity

end OrderDual

namespace Set

section ModusPonensClosure

variable {α : Type*} [HImp α]

/-- A subset $s \subseteq \alpha$ of a type with implication `⇨` is closed under modus ponens
(implication detachment) if $x \in s$ and $x \Rightarrow y \in s$ imply $y \in s$. -/
@[expose]
def IsModusPonensClosed (s : Set α) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ s → x ⇨ y ∈ s → y ∈ s

/-- Definitional equality for `Set.IsModusPonensClosed`. -/
lemma isModusPonensClosed_def (s : Set α) :
    s.IsModusPonensClosed = (∀ ⦃x y : α⦄, x ∈ s → x ⇨ y ∈ s → y ∈ s) :=
  rfl

/-- Unfolding equivalence for `Set.IsModusPonensClosed`. -/
lemma isModusPonensClosed_iff {s : Set α} :
    s.IsModusPonensClosed ↔ ∀ ⦃x y : α⦄, x ∈ s → x ⇨ y ∈ s → y ∈ s :=
  Iff.rfl

/-- The empty set is closed under modus ponens. -/
@[simp]
theorem isModusPonensClosed_empty : (∅ : Set α).IsModusPonensClosed :=
  fun _ _ hx _ ↦ False.elim hx

/-- The universal set is closed under modus ponens. -/
@[simp]
theorem isModusPonensClosed_univ : (Set.univ : Set α).IsModusPonensClosed :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Binary intersection preserves modus ponens closure. -/
theorem IsModusPonensClosed.inter {s t : Set α} (hs : s.IsModusPonensClosed)
    (ht : t.IsModusPonensClosed) : (s ∩ t).IsModusPonensClosed :=
  fun _ _ hx hxy ↦ ⟨hs hx.1 hxy.1, ht hx.2 hxy.2⟩

/-- Arbitrary set intersection preserves modus ponens closure. -/
theorem isModusPonensClosed_sInter {S : Set (Set α)}
    (hS : ∀ s ∈ S, s.IsModusPonensClosed) : (⋂₀ S).IsModusPonensClosed :=
  fun _ _ hx hxy s hs ↦ hS s hs (hx s hs) (hxy s hs)

/-- Indexed intersection preserves modus ponens closure. -/
theorem isModusPonensClosed_iInter {ι : Sort*} {f : ι → Set α}
    (hf : ∀ i, (f i).IsModusPonensClosed) : (⋂ i, f i).IsModusPonensClosed :=
  isModusPonensClosed_sInter <| Set.forall_mem_range.2 hf

/-- A directed union of modus-ponens-closed sets is closed under modus ponens. -/
theorem isModusPonensClosed_iUnion_of_directed {ι : Sort*} {f : ι → Set α}
    (hdir : Directed (· ≤ ·) f) (hf : ∀ i, (f i).IsModusPonensClosed) :
    (⋃ i, f i).IsModusPonensClosed := by
  intro x y hx hxy
  rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
  rcases Set.mem_iUnion.1 hxy with ⟨j, hxyj⟩
  rcases hdir i j with ⟨k, hik, hjk⟩
  exact Set.mem_iUnion.2 ⟨k, hf k (hik hxi) (hjk hxyj)⟩

/-- Preimage under an implication-preserving map preserves modus ponens closure. -/
theorem IsModusPonensClosed.preimage {β : Type*} [HImp β] {s : Set β}
    (hs : s.IsModusPonensClosed) {f : α → β} (hf : ∀ x y, f (x ⇨ y) = f x ⇨ f y) :
    (f ⁻¹' s).IsModusPonensClosed := by
  intro x y hx hxy
  rw [Set.mem_preimage, hf] at hxy
  exact hs hx hxy

end ModusPonensClosure

section CoimpClosure

variable {α : Type*} [SDiff α]

/-- A subset $s \subseteq \alpha$ of a type with difference `\` is closed under co-implication
detachment if $y \in s$ and $x \setminus y \in s$ imply $x \in s$. -/
@[expose]
def IsCoimpClosed (s : Set α) : Prop :=
  ∀ ⦃x y : α⦄, y ∈ s → x \ y ∈ s → x ∈ s

/-- Definitional equality for `Set.IsCoimpClosed`. -/
lemma isCoimpClosed_def (s : Set α) :
    s.IsCoimpClosed = (∀ ⦃x y : α⦄, y ∈ s → x \ y ∈ s → x ∈ s) :=
  rfl

/-- Unfolding equivalence for `Set.IsCoimpClosed`. -/
lemma isCoimpClosed_iff {s : Set α} :
    s.IsCoimpClosed ↔ ∀ ⦃x y : α⦄, y ∈ s → x \ y ∈ s → x ∈ s :=
  Iff.rfl

/-- The empty set is closed under co-implication detachment. -/
@[simp]
theorem isCoimpClosed_empty : (∅ : Set α).IsCoimpClosed :=
  fun _ _ hy _ ↦ False.elim hy

/-- The universal set is closed under co-implication detachment. -/
@[simp]
theorem isCoimpClosed_univ : (Set.univ : Set α).IsCoimpClosed :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Binary intersection preserves co-implication detachment closure. -/
theorem IsCoimpClosed.inter {s t : Set α} (hs : s.IsCoimpClosed) (ht : t.IsCoimpClosed) :
    (s ∩ t).IsCoimpClosed :=
  fun _ _ hy hxy ↦ ⟨hs hy.1 hxy.1, ht hy.2 hxy.2⟩

/-- Arbitrary set intersection preserves co-implication detachment closure. -/
theorem isCoimpClosed_sInter {S : Set (Set α)} (hS : ∀ s ∈ S, s.IsCoimpClosed) :
    (⋂₀ S).IsCoimpClosed :=
  fun _ _ hy hxy s hs ↦ hS s hs (hy s hs) (hxy s hs)

/-- Indexed intersection preserves co-implication detachment closure. -/
theorem isCoimpClosed_iInter {ι : Sort*} {f : ι → Set α}
    (hf : ∀ i, (f i).IsCoimpClosed) : (⋂ i, f i).IsCoimpClosed :=
  isCoimpClosed_sInter <| Set.forall_mem_range.2 hf

/-- A directed union of co-implication-closed sets is closed under co-implication detachment. -/
theorem isCoimpClosed_iUnion_of_directed {ι : Sort*} {f : ι → Set α}
    (hdir : Directed (· ≤ ·) f) (hf : ∀ i, (f i).IsCoimpClosed) :
    (⋃ i, f i).IsCoimpClosed := by
  intro x y hy hxy
  rcases Set.mem_iUnion.1 hy with ⟨i, hyi⟩
  rcases Set.mem_iUnion.1 hxy with ⟨j, hxyj⟩
  rcases hdir i j with ⟨k, hik, hjk⟩
  exact Set.mem_iUnion.2 ⟨k, hf k (hik hyi) (hjk hxyj)⟩

/-- Preimage under a difference-preserving map preserves co-implication detachment closure. -/
theorem IsCoimpClosed.preimage {β : Type*} [SDiff β] {s : Set β} (hs : s.IsCoimpClosed)
    {f : α → β} (hf : ∀ x y, f (x \ y) = f x \ f y) : (f ⁻¹' s).IsCoimpClosed := by
  intro x y hy hxy
  rw [Set.mem_preimage, hf] at hxy
  exact hs hy hxy

end CoimpClosure

section OrderDualClosure

/-- On the order dual of any type with implication `⇨`, co-implication detachment closure coincides
with modus ponens closure on the original carrier. -/
@[simp]
theorem isCoimpClosed_preimage_ofDual_iff {α : Type*} [HImp α] {s : Set α} :
    (OrderDual.ofDual ⁻¹' s).IsCoimpClosed ↔ s.IsModusPonensClosed :=
  ⟨fun h x y hx hxy ↦ h (x := OrderDual.toDual y) (y := OrderDual.toDual x) hx hxy,
    fun h _ _ hy hxy ↦ h hy hxy⟩

/-- On the order dual of any type with difference `\`, modus ponens closure coincides with
co-implication detachment closure on the original carrier. -/
@[simp]
theorem isModusPonensClosed_preimage_ofDual_iff {α : Type*} [SDiff α] {s : Set α} :
    (OrderDual.ofDual ⁻¹' s).IsModusPonensClosed ↔ s.IsCoimpClosed :=
  ⟨fun h x y hy hxy ↦ h (x := OrderDual.toDual y) (y := OrderDual.toDual x) hy hxy,
    fun h _ _ hx hxy ↦ h hx hxy⟩

end OrderDualClosure

end Set

section CoheytingDifferenceBounds

variable {α : Type*} [GeneralizedCoheytingAlgebra α]

/-- Co-Heyting difference bound for binary joins:
`(x₁ ⊔ y₁) \ (x₂ ⊔ y₂) ≤ (x₁ \ x₂) ⊔ (y₁ \ y₂)`. -/
theorem sup_sdiff_sup_le (x₁ y₁ x₂ y₂ : α) :
    (x₁ ⊔ y₁) \ (x₂ ⊔ y₂) ≤ (x₁ \ x₂) ⊔ (y₁ \ y₂) := by
  rw [sup_sdiff]
  exact sup_le_sup (sdiff_le_sdiff_left le_sup_left) (sdiff_le_sdiff_left le_sup_right)

/-- Co-Heyting difference bound for binary meets:
`(x₁ ⊓ y₁) \ (x₂ ⊓ y₂) ≤ (x₁ \ x₂) ⊔ (y₁ \ y₂)`. -/
theorem inf_sdiff_inf_le (x₁ y₁ x₂ y₂ : α) :
    (x₁ ⊓ y₁) \ (x₂ ⊓ y₂) ≤ (x₁ \ x₂) ⊔ (y₁ \ y₂) := by
  rw [sdiff_inf]
  exact sup_le_sup (sdiff_le_sdiff_right inf_le_left) (sdiff_le_sdiff_right inf_le_right)

/-- Co-Heyting difference bound for nested differences:
`(x₁ \ y₁) \ (x₂ \ y₂) ≤ (x₁ \ x₂) ⊔ (y₂ \ y₁)`. -/
theorem sdiff_sdiff_sdiff_le_sup (x₁ y₁ x₂ y₂ : α) :
    (x₁ \ y₁) \ (x₂ \ y₂) ≤ (x₁ \ x₂) ⊔ (y₂ \ y₁) := by
  rw [sdiff_le_iff, sdiff_le_iff]
  calc
    x₁ ≤ x₂ ⊔ x₁ \ x₂ := le_sup_sdiff
    _ ≤ (y₂ ⊔ x₂ \ y₂) ⊔ x₁ \ x₂ := sup_le_sup_right le_sup_sdiff _
    _ ≤ ((y₁ ⊔ y₂ \ y₁) ⊔ x₂ \ y₂) ⊔ x₁ \ x₂ :=
      sup_le_sup_right (sup_le_sup_right le_sup_sdiff _) _
    _ = y₁ ⊔ (x₂ \ y₂ ⊔ (x₁ \ x₂ ⊔ y₂ \ y₁)) := by ac_rfl

end CoheytingDifferenceBounds

section DeductiveIdealCharacterization

variable {α : Type*} [GeneralizedCoheytingAlgebra α]

/-- In a generalized co-Heyting algebra, the singleton `{⊥}` is closed under co-implication
detachment. -/
@[simp]
theorem Set.isCoimpClosed_singleton_bot : ({(⊥ : α)} : Set α).IsCoimpClosed := by
  intro x y hy hxy
  rw [Set.mem_singleton_iff] at hy hxy ⊢
  subst hy
  simpa only [sdiff_bot] using hxy

/-- Every co-implication-closed subset of a generalized co-Heyting algebra containing `⊥` is
downward closed. -/
theorem Set.IsCoimpClosed.isLowerSet_of_bot_mem {s : Set α} (hbot : ⊥ ∈ s) (hs : s.IsCoimpClosed) :
    IsLowerSet s := by
  intro y x hxy hy
  have hsdiff : x \ y = ⊥ := sdiff_eq_bot_iff.2 hxy
  exact hs hy (hsdiff ▸ hbot)

/-- Every co-implication-closed subset of a generalized co-Heyting algebra containing `⊥` is closed
under binary joins. -/
theorem Set.IsCoimpClosed.supClosed_of_bot_mem {s : Set α} (hbot : ⊥ ∈ s) (hs : s.IsCoimpClosed) :
    SupClosed s := by
  intro x hx y hy
  have hlow : IsLowerSet s := hs.isLowerSet_of_bot_mem hbot
  have hsdiff : (x ⊔ y) \ y ∈ s := by
    rw [sup_sdiff_right_self]
    exact hlow sdiff_le hx
  exact hs hy hsdiff

/-- Every set satisfying `Order.IsIdeal` in a generalized co-Heyting algebra is closed under
co-implication detachment. -/
theorem Order.IsIdeal.isCoimpClosed {s : Set α} (hs : Order.IsIdeal s) : s.IsCoimpClosed := by
  intro x y hy hxy
  rcases hs.Directed y hy (x \ y) hxy with ⟨z, hz, hyz, hxyz⟩
  exact hs.IsLowerSet (le_sup_sdiff.trans (sup_le hyz hxyz)) hz

/-- Every order ideal in a generalized co-Heyting algebra is closed under co-implication
detachment. -/
theorem Order.Ideal.isCoimpClosed (I : Order.Ideal α) : (I : Set α).IsCoimpClosed :=
  I.isIdeal.isCoimpClosed

/-- Deductive characterization of order ideals in a generalized co-Heyting algebra: a subset is an
order ideal if and only if it contains `⊥` and is closed under co-implication detachment. -/
theorem Order.isIdeal_iff_bot_mem_and_isCoimpClosed {s : Set α} :
    Order.IsIdeal s ↔ ⊥ ∈ s ∧ s.IsCoimpClosed := by
  refine ⟨fun hs ↦ ?_, fun ⟨hbot, hs⟩ ↦ ?_⟩
  · rcases hs.Nonempty with ⟨x, hx⟩
    exact ⟨hs.IsLowerSet bot_le hx, hs.isCoimpClosed⟩
  · exact ⟨hs.isLowerSet_of_bot_mem hbot, ⟨⊥, hbot⟩, (hs.supClosed_of_bot_mem hbot).directedOn⟩

/-- Construct an `Order.Ideal` of a generalized co-Heyting algebra from `⊥`-membership and
co-implication detachment closure. -/
@[expose]
def Order.Ideal.ofCoimpClosed {s : Set α} (hbot : ⊥ ∈ s) (hs : s.IsCoimpClosed) : Order.Ideal α :=
  (Order.isIdeal_iff_bot_mem_and_isCoimpClosed.2 ⟨hbot, hs⟩).toIdeal

/-- Definitional equality for `Order.Ideal.ofCoimpClosed`. -/
lemma Order.Ideal.ofCoimpClosed_def {s : Set α} (hbot : ⊥ ∈ s) (hs : s.IsCoimpClosed) :
    Order.Ideal.ofCoimpClosed hbot hs =
      (Order.isIdeal_iff_bot_mem_and_isCoimpClosed.2 ⟨hbot, hs⟩).toIdeal :=
  rfl

/-- Membership in `Order.Ideal.ofCoimpClosed` coincides with membership in the underlying set. -/
@[simp, grind =]
lemma Order.Ideal.mem_ofCoimpClosed {s : Set α} (hbot : ⊥ ∈ s) (hs : s.IsCoimpClosed) {x : α} :
    x ∈ Order.Ideal.ofCoimpClosed hbot hs ↔ x ∈ s :=
  Iff.rfl

/-- Coercion of `Order.Ideal.ofCoimpClosed` to `Set α` recovers the underlying set. -/
@[simp]
lemma Order.Ideal.coe_ofCoimpClosed {s : Set α} (hbot : ⊥ ∈ s) (hs : s.IsCoimpClosed) :
    (Order.Ideal.ofCoimpClosed hbot hs : Set α) = s :=
  rfl

end DeductiveIdealCharacterization

section DeductivePFilterCharacterization

variable {α : Type*} [GeneralizedHeytingAlgebra α]

/-- In a generalized Heyting algebra, the singleton `{⊤}` is closed under modus ponens. -/
@[simp]
theorem Set.isModusPonensClosed_singleton_top : ({(⊤ : α)} : Set α).IsModusPonensClosed := by
  intro x y hx hxy
  rw [Set.mem_singleton_iff] at hx hxy ⊢
  subst hx
  simpa only [top_himp] using hxy

/-- Every modus-ponens-closed subset of a generalized Heyting algebra containing `⊤` is upward
closed. -/
theorem Set.IsModusPonensClosed.isUpperSet_of_top_mem {s : Set α} (htop : ⊤ ∈ s)
    (hs : s.IsModusPonensClosed) : IsUpperSet s := by
  have hdual : (OrderDual.ofDual ⁻¹' s).IsCoimpClosed :=
    Set.isCoimpClosed_preimage_ofDual_iff.2 hs
  exact isLowerSet_preimage_ofDual_iff.1 (hdual.isLowerSet_of_bot_mem htop)

/-- Every modus-ponens-closed subset of a generalized Heyting algebra containing `⊤` is closed
under binary meets. -/
theorem Set.IsModusPonensClosed.infClosed_of_top_mem {s : Set α} (htop : ⊤ ∈ s)
    (hs : s.IsModusPonensClosed) : InfClosed s := by
  intro x hx y hy
  have hdual : (OrderDual.ofDual ⁻¹' s).IsCoimpClosed :=
    Set.isCoimpClosed_preimage_ofDual_iff.2 hs
  exact hdual.supClosed_of_bot_mem htop (a := OrderDual.toDual x) hx (b := OrderDual.toDual y) hy

/-- Every set satisfying `Order.IsPFilter` in a generalized Heyting algebra is closed under modus
ponens. -/
theorem Order.IsPFilter.isModusPonensClosed {s : Set α} (hs : Order.IsPFilter s) :
    s.IsModusPonensClosed :=
  Set.isCoimpClosed_preimage_ofDual_iff.1 (Order.IsIdeal.isCoimpClosed hs)

/-- Every order filter in a generalized Heyting algebra is closed under modus ponens. -/
theorem Order.PFilter.isModusPonensClosed (F : Order.PFilter α) :
    (F : Set α).IsModusPonensClosed :=
  F.isPFilter.isModusPonensClosed

/-- Deductive characterization of order filters in a generalized Heyting algebra: a subset is an
order filter if and only if it contains `⊤` and is closed under modus ponens. -/
theorem Order.isPFilter_iff_top_mem_and_isModusPonensClosed {s : Set α} :
    Order.IsPFilter s ↔ ⊤ ∈ s ∧ s.IsModusPonensClosed := by
  change Order.IsIdeal (OrderDual.ofDual ⁻¹' s) ↔ ⊤ ∈ s ∧ s.IsModusPonensClosed
  rw [Order.isIdeal_iff_bot_mem_and_isCoimpClosed, Set.isCoimpClosed_preimage_ofDual_iff]
  rfl

/-- Construct an `Order.PFilter` of a generalized Heyting algebra from `⊤`-membership and modus
ponens closure. -/
@[expose]
def Order.PFilter.ofModusPonensClosed {s : Set α} (htop : ⊤ ∈ s) (hs : s.IsModusPonensClosed) :
    Order.PFilter α :=
  (Order.isPFilter_iff_top_mem_and_isModusPonensClosed.2 ⟨htop, hs⟩).toPFilter

/-- Definitional equality for `Order.PFilter.ofModusPonensClosed`. -/
lemma Order.PFilter.ofModusPonensClosed_def {s : Set α} (htop : ⊤ ∈ s)
    (hs : s.IsModusPonensClosed) :
    Order.PFilter.ofModusPonensClosed htop hs =
      (Order.isPFilter_iff_top_mem_and_isModusPonensClosed.2 ⟨htop, hs⟩).toPFilter :=
  rfl

/-- Membership in `Order.PFilter.ofModusPonensClosed` coincides with membership in the underlying
set. -/
@[simp, grind =]
lemma Order.PFilter.mem_ofModusPonensClosed {s : Set α} (htop : ⊤ ∈ s)
    (hs : s.IsModusPonensClosed) {x : α} :
    x ∈ Order.PFilter.ofModusPonensClosed htop hs ↔ x ∈ s :=
  Iff.rfl

/-- Coercion of `Order.PFilter.ofModusPonensClosed` to `Set α` recovers the underlying set. -/
@[simp]
lemma Order.PFilter.coe_ofModusPonensClosed {s : Set α} (htop : ⊤ ∈ s)
    (hs : s.IsModusPonensClosed) :
    (Order.PFilter.ofModusPonensClosed htop hs : Set α) = s :=
  rfl

end DeductivePFilterCharacterization

namespace Order.Ideal

section PrincipalSup

/-- The principal order ideal generated by a binary join equals the join of the two principal order
ideals. -/
@[simp]
theorem principal_sup {α : Type*} [SemilatticeSup α] [IsCodirectedOrder α] (a b : α) :
    Order.Ideal.principal (a ⊔ b) = Order.Ideal.principal a ⊔ Order.Ideal.principal b :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [principal_le_iff, sup_mem_iff, sup_le_iff]

/-- The principal order ideal generated by a finite supremum `F.sup f` equals the finite supremum
of the principal order ideals `Order.Ideal.principal (f i)`. -/
@[simp]
theorem principal_finsetSup {α : Type*} [SemilatticeSup α] [OrderBot α] {ι : Type*} (F : Finset ι)
    (f : ι → α) :
    Order.Ideal.principal (F.sup f) = F.sup fun i ↦ Order.Ideal.principal (f i) :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [principal_le_iff, finsetSup_mem_iff, Finset.sup_le_iff]

end PrincipalSup

section GeneralizedCoheytingDeduction

variable {α : Type*} [GeneralizedCoheytingAlgebra α]

/-- The algebraic deduction theorem for order ideals in a generalized co-Heyting algebra: an
element $x$ belongs to the ideal extension $I \sqcup \mathrm{principal}(a)$ if and only if
$x \setminus a \in I$. -/
theorem mem_sup_principal_iff_sdiff_mem (I : Order.Ideal α) (a x : α) :
    x ∈ I ⊔ Order.Ideal.principal a ↔ x \ a ∈ I := by
  rw [Order.Ideal.mem_sup]
  refine ⟨fun ⟨i, hi, j, hj, hx⟩ ↦ ?_, fun hx ↦ ⟨x \ a, hx, a, le_rfl, ?_⟩⟩
  · rw [Order.Ideal.mem_principal] at hj
    have hle : x \ a ≤ i :=
      sdiff_le_iff.2 (hx.trans ((sup_comm i j).le.trans (sup_le_sup_right hj i)))
    exact I.lower hle hi
  · rw [sup_comm]
    exact le_sup_sdiff

/-- Finite-context algebraic deduction theorem for order ideals in a generalized co-Heyting
algebra: $x \in I \sqcup \mathrm{principal}(\sup_{i \in F} f(i))$ if and only if
$x \setminus \sup_{i \in F} f(i) \in I$. -/
theorem mem_sup_finsetSup_principal_iff (I : Order.Ideal α) {ι : Type*} (F : Finset ι)
    (f : ι → α) (x : α) :
    x ∈ I ⊔ Order.Ideal.principal (F.sup f) ↔ x \ F.sup f ∈ I :=
  mem_sup_principal_iff_sdiff_mem I (F.sup f) x

/-- Finite-join algebraic deduction theorem in `Order.Ideal α`: an element $x$ belongs to
$I \sqcup \sup_{i \in F} \mathrm{principal}(f(i))$ if and only if
$x \setminus \sup_{i \in F} f(i) \in I$. -/
theorem mem_sup_finsetSup_principal_apply_iff (I : Order.Ideal α) {ι : Type*} (F : Finset ι)
    (f : ι → α) (x : α) :
    x ∈ I ⊔ (F.sup fun i ↦ Order.Ideal.principal (f i)) ↔ x \ F.sup f ∈ I := by
  rw [← Order.Ideal.principal_finsetSup, mem_sup_principal_iff_sdiff_mem]

/-- The congruence `Setoid` on a generalized co-Heyting algebra induced by an order ideal $I$,
relating $x$ and $y$ when both $x \setminus y \in I$ and $y \setminus x \in I$. -/
@[expose]
def sdiffSetoid (I : Order.Ideal α) : Setoid α where
  r x y := x \ y ∈ I ∧ y \ x ∈ I
  iseqv :=
    { refl := fun x ↦ by simp
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun {x y z} hxy hyz ↦
        ⟨I.lower (sdiff_triangle x y z) (I.sup_mem hxy.1 hyz.1),
          I.lower (sdiff_triangle z y x) (I.sup_mem hyz.2 hxy.2)⟩ }

/-- Definitional equality for the binary relation underlying `Order.Ideal.sdiffSetoid`. -/
lemma sdiffSetoid_def (I : Order.Ideal α) (x y : α) :
    (I.sdiffSetoid).r x y = (x \ y ∈ I ∧ y \ x ∈ I) :=
  rfl

/-- Unfolding equivalence for `(I.sdiffSetoid).r x y`. Not `@[grind =]` because the projection
`Setoid.r (I.sdiffSetoid) x y` leaves `I : Order.Ideal α` uninstantiable in `grind` E-matching. -/
@[simp]
lemma sdiffSetoid_rel_iff {I : Order.Ideal α} {x y : α} :
    (I.sdiffSetoid).r x y ↔ x \ y ∈ I ∧ y \ x ∈ I :=
  Iff.rfl

/-- Binary joins respect the ideal congruence `Order.Ideal.sdiffSetoid`. -/
theorem sdiffSetoid_sup {I : Order.Ideal α} {x₁ x₂ y₁ y₂ : α} (hx : (I.sdiffSetoid).r x₁ x₂)
    (hy : (I.sdiffSetoid).r y₁ y₂) : (I.sdiffSetoid).r (x₁ ⊔ y₁) (x₂ ⊔ y₂) :=
  ⟨I.lower (sup_sdiff_sup_le x₁ y₁ x₂ y₂) (I.sup_mem hx.1 hy.1),
    I.lower (sup_sdiff_sup_le x₂ y₂ x₁ y₁) (I.sup_mem hx.2 hy.2)⟩

/-- Binary meets respect the ideal congruence `Order.Ideal.sdiffSetoid`. -/
theorem sdiffSetoid_inf {I : Order.Ideal α} {x₁ x₂ y₁ y₂ : α} (hx : (I.sdiffSetoid).r x₁ x₂)
    (hy : (I.sdiffSetoid).r y₁ y₂) : (I.sdiffSetoid).r (x₁ ⊓ y₁) (x₂ ⊓ y₂) :=
  ⟨I.lower (inf_sdiff_inf_le x₁ y₁ x₂ y₂) (I.sup_mem hx.1 hy.1),
    I.lower (inf_sdiff_inf_le x₂ y₂ x₁ y₁) (I.sup_mem hx.2 hy.2)⟩

/-- Co-Heyting difference respects the ideal congruence `Order.Ideal.sdiffSetoid`. -/
theorem sdiffSetoid_sdiff {I : Order.Ideal α} {x₁ x₂ y₁ y₂ : α} (hx : (I.sdiffSetoid).r x₁ x₂)
    (hy : (I.sdiffSetoid).r y₁ y₂) : (I.sdiffSetoid).r (x₁ \ y₁) (x₂ \ y₂) :=
  ⟨I.lower (sdiff_sdiff_sdiff_le_sup x₁ y₁ x₂ y₂) (I.sup_mem hx.1 hy.2),
    I.lower (sdiff_sdiff_sdiff_le_sup x₂ y₂ x₁ y₁) (I.sup_mem hx.2 hy.1)⟩

/-- An element $x$ is congruent to `⊥` modulo `I.sdiffSetoid` if and only if $x \in I$. -/
theorem sdiffSetoid_rel_bot_iff {I : Order.Ideal α} {x : α} :
    (I.sdiffSetoid).r x ⊥ ↔ x ∈ I := by
  simp

/-- The congruence class of `⊥` under `I.sdiffSetoid` equals the underlying set of $I$. -/
theorem setOf_sdiffSetoid_bot_eq (I : Order.Ideal α) :
    {x : α | (I.sdiffSetoid).r x ⊥} = (I : Set α) := by
  ext x
  exact sdiffSetoid_rel_bot_iff

end GeneralizedCoheytingDeduction

section CoheytingRefutation

variable {α : Type*} [CoheytingAlgebra α]

/-- Refutation form of the algebraic deduction theorem in a co-Heyting algebra: adjoining $a$ to
an order ideal $I$ collapses to the improper ideal `⊤` if and only if the co-Heyting negation
`￢a` belongs to $I$. -/
theorem sup_principal_eq_top_iff_hnot_mem (I : Order.Ideal α) (a : α) :
    I ⊔ Order.Ideal.principal a = ⊤ ↔ ￢a ∈ I := by
  rw [← Order.Ideal.top_mem_iff_eq_top, mem_sup_principal_iff_sdiff_mem, top_sdiff']

end CoheytingRefutation

end Order.Ideal

section SeparationWitnesses

/-- Every nontrivial generalized co-Heyting algebra admits a proper subset containing `⊥` that is
closed under co-implication detachment. -/
theorem exists_nontrivial_proper_isCoimpClosed (α : Type*) [GeneralizedCoheytingAlgebra α]
    [Nontrivial α] :
    ∃ s : Set α, ⊥ ∈ s ∧ s.IsCoimpClosed ∧ s ≠ Set.univ :=
  ⟨{(⊥ : α)}, Set.mem_singleton ⊥, Set.isCoimpClosed_singleton_bot, Set.singleton_ne_univ (⊥ : α)⟩

/-- Every nontrivial generalized co-Heyting algebra admits a subset closed under co-implication
detachment that does not contain `⊥` (the proof exhibits the nonempty upward set `Set.Ici a` for
`a ≠ ⊥`, showing `⊥ ∈ s` is essential in `Order.isIdeal_iff_bot_mem_and_isCoimpClosed`). -/
theorem exists_nontrivial_isCoimpClosed_bot_notMem (α : Type*) [GeneralizedCoheytingAlgebra α]
    [Nontrivial α] :
    ∃ s : Set α, s.IsCoimpClosed ∧ ⊥ ∉ s := by
  rcases exists_ne (⊥ : α) with ⟨a, ha⟩
  refine ⟨Set.Ici a, fun _ _ _ hxy ↦ le_trans hxy sdiff_le, ?_⟩
  rw [Set.mem_Ici, le_bot_iff]
  exact ha

/-- The non-directed lower set `{(false, false), (true, false), (false, true)}` in `Bool × Bool`
fails co-implication detachment closure because `(true, false)` and
`(true, true) \ (true, false) = (false, true)` belong to it while `(true, true)` does not. -/
theorem not_isCoimpClosed_lowerSet_boolProd :
    ¬ ({(false, false), (true, false), (false, true)} : Set (Bool × Bool)).IsCoimpClosed := by
  intro h
  have hsdiff : ((true, true) : Bool × Bool) \ (true, false) = (false, true) := by
    ext <;> simp [sdiff_eq]
  have hmem : (true, true) ∈
      ({(false, false), (true, false), (false, true)} : Set (Bool × Bool)) :=
    h (x := (true, true)) (y := (true, false)) (by simp) (by rw [hsdiff]; simp)
  simp at hmem

/-- There exists a subset of `Bool × Bool` containing `⊥` that is downward closed (`IsLowerSet`)
yet fails `Set.IsCoimpClosed`. -/
theorem exists_bot_mem_isLowerSet_not_isCoimpClosed :
    ∃ s : Set (Bool × Bool), ⊥ ∈ s ∧ IsLowerSet s ∧ ¬ s.IsCoimpClosed := by
  refine ⟨{(false, false), (true, false), (false, true)}, ?_, ?_,
    not_isCoimpClosed_lowerSet_boolProd⟩
  · change (false, false) ∈ ({(false, false), (true, false), (false, true)} : Set (Bool × Bool))
    simp
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨h₁, h₂⟩ ha
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp_all [Bool.le_iff_imp]

end SeparationWitnesses
