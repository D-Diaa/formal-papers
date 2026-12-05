module

public import PaperLib.Order.Lattice.Trellis.SpecialElements

/-!
# Special Subsets, Sublattice Structure, and Finite Suprema in Trellises

Subalgebraic and lattice-theoretic structure of the special subsets `X^{\mathrm{rtr}}`,
`X^{\mathrm{ltr}}`, `X^{\mathrm{tr}}`, `X^{\mathrm{m\text{-}ass}}`, `X^{\mathrm{j\text{-}ass}}`,
`X^{\mathrm{ass}}`, and `X^{\mathrm{dis}}` of a trellis, together with permutation-invariant finite
joins and meets on right- and left-transitive subsets (Skala 1971, 1972).

## Main declarations

- **Subtrellises & restricted associativity**: `PaperLib.Order.isMeetSubTrellis_leftTransitiveSet`,
  `PaperLib.Order.isJoinSubTrellis_rightTransitiveSet`,
  `PaperLib.Order.isMeetSubTrellis_meetAssocSet`, `PaperLib.Order.isJoinSubTrellis_joinAssocSet`,
  `PaperLib.Order.isTransitiveOn_of_subset_rightTransitiveSet`,
  `PaperLib.Order.isTransitiveOn_of_subset_leftTransitiveSet`,
  `PaperLib.Order.sup_assoc_of_subset_rightTransitiveSet`,
  `PaperLib.Order.inf_assoc_of_subset_leftTransitiveSet`.
- **Sublattices & modular/pseudo-chain specializations**:
  `PaperLib.Order.IsMeetSubTrellis.isMeetSubLattice_of_subset_right_or_left`,
  `PaperLib.Order.IsJoinSubTrellis.isJoinSubLattice_of_subset_right_or_left`,
  `PaperLib.Order.IsSubTrellis.isSubLattice_of_subset_right_or_left`,
  `PaperLib.Order.IsModularTrellis.isSubLattice_transitiveSet`,
  `PaperLib.Order.IsModularTrellis.isSubLattice_assocSet`,
  `PaperLib.Order.Psoset.IsPseudoChainType.isSubLattice_transitiveSet`,
  `PaperLib.Order.Psoset.IsPseudoChainType.isSubLattice_assocSet`,
  `PaperLib.Order.Psoset.IsPseudoChainType.isSubTrellis_of_subset_right_or_left`.
- **Distributive sublattice & lattice characterization**:
  `PaperLib.Order.IsDistribElem.eq_of_inf_eq_of_sup_eq`,
  `PaperLib.Order.IsDistribElem.le_iff_inf_le_and_sup_le`,
  `PaperLib.Order.isSubLattice_distribSet`, `PaperLib.Order.distribSetDistribLattice`,
  `PaperLib.Order.Trellis.specialSet_univ_tfae`.
- **Finite joins and meets**: `PaperLib.Fin.trellisJoin`, `PaperLib.Fin.isLUB_trellisJoin`,
  `PaperLib.Fin.trellisJoin_comp_perm`, `PaperLib.Fin.trellisMeet`,
  `PaperLib.Fin.isGLB_trellisMeet`, `PaperLib.Fin.trellisMeet_comp_perm`,
  `PaperLib.Finset.trellisSup`, `PaperLib.Finset.isLUB_trellisSup`,
  `PaperLib.Finset.trellisInf`, `PaperLib.Finset.isGLB_trellisInf`.

## References

- Helen L. Skala, *Trellis theory*, Algebra Universalis 1 (1971), 218–233,
  `doi:10.1007/bf02944982`.
- Helen L. Skala, *Trellis theory*, Memoirs of the American Mathematical Society 121 (1972),
  `doi:10.1090/memo/0121`.
-/

public section

namespace PaperLib

namespace Order

/-! ### 1. Subtrellises, Restricted Associativity, and Sublattice Criteria -/

/-- `Psoset.leftTransitiveSet α` is a meet-subtrellis of any meet-semitrellis `α`. -/
theorem isMeetSubTrellis_leftTransitiveSet {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] :
    IsMeetSubTrellis (Psoset.leftTransitiveSet α) :=
  fun a b ha hb x _ hxy hyab ↦ MeetSemiTrellis.le_inf x a b
    (ha hxy (ha hyab (MeetSemiTrellis.inf_le_left a b)))
    (hb hxy (hb hyab (MeetSemiTrellis.inf_le_right a b)))

/-- `Psoset.rightTransitiveSet α` is a join-subtrellis of any join-semitrellis `α`. -/
theorem isJoinSubTrellis_rightTransitiveSet {α : Type*} [LE α] [LT α] [Max α]
    [JoinSemiTrellis α] : IsJoinSubTrellis (Psoset.rightTransitiveSet α) :=
  fun _ _ ha hb ↦ Psoset.isLeftTransitive_toDual_iff.mp
    (isMeetSubTrellis_leftTransitiveSet (α := OrderDual α)
      (Psoset.isLeftTransitive_toDual_iff.mpr ha) (Psoset.isLeftTransitive_toDual_iff.mpr hb))

/-- `meetAssocSet α` is a meet-subtrellis of any meet-semitrellis `α`. -/
theorem isMeetSubTrellis_meetAssocSet {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] :
    IsMeetSubTrellis (meetAssocSet α) := fun a b ha hb ↦
  isMeetAssocElem_iff.mpr fun x y ↦ by
    rw [ha.assoc_left b x, ha.assoc_left (b ⊓ x) y, hb.assoc_left x y, ← ha.assoc_left b (x ⊓ y)]

/-- `joinAssocSet α` is a join-subtrellis of any join-semitrellis `α`. -/
theorem isJoinSubTrellis_joinAssocSet {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α] :
    IsJoinSubTrellis (joinAssocSet α) :=
  fun _ _ ha hb ↦ isMeetAssocElem_toDual_iff.mp
    (isMeetSubTrellis_meetAssocSet (α := OrderDual α)
      (isMeetAssocElem_toDual_iff.mpr ha) (isMeetAssocElem_toDual_iff.mpr hb))

/-- Every subset of `Psoset.rightTransitiveSet α` is transitive under `≤`. -/
theorem isTransitiveOn_of_subset_rightTransitiveSet {α : Type*} [LE α] {A : Set α}
    (hA : A ⊆ Psoset.rightTransitiveSet α) : IsTransitiveOn A :=
  fun _ _ _ ha _ _ hab hbc ↦ hA ha hab hbc

/-- Every subset of `Psoset.leftTransitiveSet α` is transitive under `≤`. -/
theorem isTransitiveOn_of_subset_leftTransitiveSet {α : Type*} [LE α] {A : Set α}
    (hA : A ⊆ Psoset.leftTransitiveSet α) : IsTransitiveOn A :=
  fun _ _ _ _ _ hc hab hbc ↦ hA hc hab hbc

/-- Restricted join associativity on any subset `A ⊆ Psoset.rightTransitiveSet α`. -/
theorem sup_assoc_of_subset_rightTransitiveSet {α : Type*} [LE α] [LT α] [Max α]
    [JoinSemiTrellis α] {A : Set α} (hA : A ⊆ Psoset.rightTransitiveSet α) :
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z := fun x hx y hy z hz ↦
  Psoset.le_antisymm _ _
    (JoinSemiTrellis.sup_le x (y ⊔ z) ((x ⊔ y) ⊔ z)
      (hA hx (JoinSemiTrellis.le_sup_left x y) (JoinSemiTrellis.le_sup_left (x ⊔ y) z))
      (JoinSemiTrellis.sup_le y z ((x ⊔ y) ⊔ z)
        (hA hy (JoinSemiTrellis.le_sup_right x y) (JoinSemiTrellis.le_sup_left (x ⊔ y) z))
        (JoinSemiTrellis.le_sup_right (x ⊔ y) z)))
    (JoinSemiTrellis.sup_le (x ⊔ y) z (x ⊔ (y ⊔ z))
      (JoinSemiTrellis.sup_le x y (x ⊔ (y ⊔ z)) (JoinSemiTrellis.le_sup_left x (y ⊔ z))
        (hA hy (JoinSemiTrellis.le_sup_left y z) (JoinSemiTrellis.le_sup_right x (y ⊔ z))))
      (hA hz (JoinSemiTrellis.le_sup_right y z) (JoinSemiTrellis.le_sup_right x (y ⊔ z))))

/-- Restricted meet associativity on any subset `A ⊆ Psoset.leftTransitiveSet α`. -/
theorem inf_assoc_of_subset_leftTransitiveSet {α : Type*} [LE α] [LT α] [Min α]
    [MeetSemiTrellis α] {A : Set α} (hA : A ⊆ Psoset.leftTransitiveSet α) :
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z := by
  have hdual := sup_assoc_of_subset_rightTransitiveSet (α := OrderDual α)
    (A := OrderDual.ofDual ⁻¹' A) fun _ hx ↦ Psoset.isRightTransitive_toDual_iff.mpr (hA hx)
  exact fun x hx y hy z hz ↦ hdual (OrderDual.toDual x) hx (OrderDual.toDual y) hy
    (OrderDual.toDual z) hz

/-- Any meet-subtrellis contained in `rightTransitiveSet α` or `leftTransitiveSet α` is a
meet-sublattice. -/
theorem IsMeetSubTrellis.isMeetSubLattice_of_subset_right_or_left {α : Type*} [LE α] [Min α]
    {A : Set α} (hm : IsMeetSubTrellis A)
    (hA : A ⊆ Psoset.rightTransitiveSet α ∨ A ⊆ Psoset.leftTransitiveSet α) :
    IsMeetSubLattice A :=
  ⟨hm, hA.elim isTransitiveOn_of_subset_rightTransitiveSet
    isTransitiveOn_of_subset_leftTransitiveSet⟩

/-- Any join-subtrellis contained in `rightTransitiveSet α` or `leftTransitiveSet α` is a
join-sublattice. -/
theorem IsJoinSubTrellis.isJoinSubLattice_of_subset_right_or_left {α : Type*} [LE α] [Max α]
    {A : Set α} (hj : IsJoinSubTrellis A)
    (hA : A ⊆ Psoset.rightTransitiveSet α ∨ A ⊆ Psoset.leftTransitiveSet α) :
    IsJoinSubLattice A :=
  ⟨hj, hA.elim isTransitiveOn_of_subset_rightTransitiveSet
    isTransitiveOn_of_subset_leftTransitiveSet⟩

/-- Any subtrellis contained in `rightTransitiveSet α` or `leftTransitiveSet α` is a sublattice. -/
theorem IsSubTrellis.isSubLattice_of_subset_right_or_left {α : Type*} [LE α] [Min α] [Max α]
    {A : Set α} (hs : IsSubTrellis A)
    (hA : A ⊆ Psoset.rightTransitiveSet α ∨ A ⊆ Psoset.leftTransitiveSet α) : IsSubLattice A :=
  ⟨hs, hA.elim isTransitiveOn_of_subset_rightTransitiveSet
    isTransitiveOn_of_subset_leftTransitiveSet⟩

section TransitiveSetSublattices
variable {α : Type*} [LE α] [Min α] [Max α]

lemma isSubLattice_transitiveSet_of_isSubTrellis (h : IsSubTrellis (Psoset.transitiveSet α)) :
    IsSubLattice (Psoset.transitiveSet α) :=
  h.isSubLattice_of_subset_right_or_left (Or.inl (transitiveSet_subset_rightTransitiveSet α))

lemma isSubLattice_leftTransitiveSet_of_isSubTrellis
    (h : IsSubTrellis (Psoset.leftTransitiveSet α)) : IsSubLattice (Psoset.leftTransitiveSet α) :=
  h.isSubLattice_of_subset_right_or_left (Or.inr Set.Subset.rfl)

lemma isSubLattice_rightTransitiveSet_of_isSubTrellis
    (h : IsSubTrellis (Psoset.rightTransitiveSet α)) :
    IsSubLattice (Psoset.rightTransitiveSet α) :=
  h.isSubLattice_of_subset_right_or_left (Or.inl Set.Subset.rfl)
end TransitiveSetSublattices

section TrellisSublattices
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α]

lemma isSubLattice_assocSet_of_isSubTrellis (h : IsSubTrellis (assocSet α)) :
    IsSubLattice (assocSet α) := h.isSubLattice_of_subset_right_or_left
  (Or.inl ((assocSet_subset_meetAssocSet α).trans
    ((meetAssocSet_subset_transitiveSet α).trans (transitiveSet_subset_rightTransitiveSet α))))

lemma isSubLattice_meetAssocSet_of_isSubTrellis (h : IsSubTrellis (meetAssocSet α)) :
    IsSubLattice (meetAssocSet α) := h.isSubLattice_of_subset_right_or_left
  (Or.inl ((meetAssocSet_subset_transitiveSet α).trans
    (transitiveSet_subset_rightTransitiveSet α)))

lemma isSubLattice_joinAssocSet_of_isSubTrellis (h : IsSubTrellis (joinAssocSet α)) :
    IsSubLattice (joinAssocSet α) := h.isSubLattice_of_subset_right_or_left
  (Or.inl ((joinAssocSet_subset_transitiveSet α).trans
    (transitiveSet_subset_rightTransitiveSet α)))

/-- In a modular trellis, `Psoset.transitiveSet α` is a sublattice. -/
theorem IsModularTrellis.isSubLattice_transitiveSet [IsModularTrellis α] :
    IsSubLattice (Psoset.transitiveSet α) := by
  refine isSubLattice_transitiveSet_of_isSubTrellis ⟨?_, ?_⟩
  · rw [← IsModularTrellis.meetAssocSet_eq_transitiveSet]; exact isMeetSubTrellis_meetAssocSet
  · rw [← IsModularTrellis.joinAssocSet_eq_transitiveSet]; exact isJoinSubTrellis_joinAssocSet

/-- In a modular trellis, `assocSet α` is a sublattice. -/
theorem IsModularTrellis.isSubLattice_assocSet [IsModularTrellis α] :
    IsSubLattice (assocSet α) := by
  rw [IsModularTrellis.assocSet_eq_transitiveSet]; exact IsModularTrellis.isSubLattice_transitiveSet

/-- In a pseudo-chain trellis, `Psoset.transitiveSet α` is a sublattice. -/
theorem Psoset.IsPseudoChainType.isSubLattice_transitiveSet (h : Psoset.IsPseudoChainType α) :
    IsSubLattice (Psoset.transitiveSet α) := by
  refine isSubLattice_transitiveSet_of_isSubTrellis ⟨?_, ?_⟩
  · rw [← h.meetAssocSet_eq_transitiveSet]; exact isMeetSubTrellis_meetAssocSet
  · rw [← h.joinAssocSet_eq_transitiveSet]; exact isJoinSubTrellis_joinAssocSet

/-- In a pseudo-chain trellis, `assocSet α` is a sublattice. -/
theorem Psoset.IsPseudoChainType.isSubLattice_assocSet (h : Psoset.IsPseudoChainType α) :
    IsSubLattice (assocSet α) := by
  rw [h.assocSet_eq_transitiveSet]; exact h.isSubLattice_transitiveSet
end TrellisSublattices

lemma Psoset.IsPseudoChainType.le_or_le_of_subset_rightTransitiveSet {α : Type*} [LE α] [LT α]
    [Psoset α] (h : Psoset.IsPseudoChainType α) {A : Set α} (hA : A ⊆ Psoset.rightTransitiveSet α)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) : x ≤ y ∨ y ≤ x :=
  ((Psoset.isPseudoChainType_iff α).mp h x y).imp (hA hx).le_of_reach (hA hy).le_of_reach

lemma Psoset.IsPseudoChainType.le_or_le_of_subset_leftTransitiveSet {α : Type*} [LE α] [LT α]
    [Psoset α] (h : Psoset.IsPseudoChainType α) {A : Set α} (hA : A ⊆ Psoset.leftTransitiveSet α)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) : x ≤ y ∨ y ≤ x :=
  ((Psoset.isPseudoChainType_iff α).mp h x y).imp (hA hy).le_of_reach (hA hx).le_of_reach

/-- In a pseudo-chain trellis, any `A ⊆ rightTransitiveSet α` or `A ⊆ leftTransitiveSet α` is a
subtrellis. -/
theorem Psoset.IsPseudoChainType.isSubTrellis_of_subset_right_or_left {α : Type*} [LE α] [LT α]
    [Min α] [Max α] [Trellis α] (h : Psoset.IsPseudoChainType α) {A : Set α}
    (hA : A ⊆ Psoset.rightTransitiveSet α ∨ A ⊆ Psoset.leftTransitiveSet α) :
    IsSubTrellis A := by
  have hcomp : ∀ ⦃x y : α⦄, x ∈ A → y ∈ A → x ≤ y ∨ y ≤ x := fun _ _ hx hy ↦
    hA.elim (fun hr ↦ h.le_or_le_of_subset_rightTransitiveSet hr hx hy)
      (fun hl ↦ h.le_or_le_of_subset_leftTransitiveSet hl hx hy)
  refine ⟨fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
  · rcases hcomp hx hy with hxy | hyx
    · rwa [MeetSemiTrellis.inf_eq_left_iff.mpr hxy]
    · rwa [MeetSemiTrellis.inf_eq_right_iff.mpr hyx]
  · rcases hcomp hx hy with hxy | hyx
    · rwa [JoinSemiTrellis.sup_eq_right_iff.mpr hxy]
    · rwa [JoinSemiTrellis.sup_eq_left_iff.mpr hyx]

lemma Psoset.IsPseudoChainType.isSubTrellis_of_subset_rightTransitiveSet {α : Type*} [LE α] [LT α]
    [Min α] [Max α] [Trellis α] (h : Psoset.IsPseudoChainType α) {A : Set α}
    (hA : A ⊆ Psoset.rightTransitiveSet α) : IsSubTrellis A :=
  h.isSubTrellis_of_subset_right_or_left (Or.inl hA)

lemma Psoset.IsPseudoChainType.isSubTrellis_of_subset_leftTransitiveSet {α : Type*} [LE α] [LT α]
    [Min α] [Max α] [Trellis α] (h : Psoset.IsPseudoChainType α) {A : Set α}
    (hA : A ⊆ Psoset.leftTransitiveSet α) : IsSubTrellis A :=
  h.isSubTrellis_of_subset_right_or_left (Or.inr hA)

lemma Psoset.IsPseudoChainType.isSubLattice_of_subset_right_or_left {α : Type*} [LE α] [LT α]
    [Min α] [Max α] [Trellis α] (h : Psoset.IsPseudoChainType α) {A : Set α}
    (hA : A ⊆ Psoset.rightTransitiveSet α ∨ A ⊆ Psoset.leftTransitiveSet α) : IsSubLattice A :=
  (h.isSubTrellis_of_subset_right_or_left hA).isSubLattice_of_subset_right_or_left hA

/-! ### 2. Distributive Sublattice and Lattice Characterizations -/

section DistributiveSublattice
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α]

/-- Distributive cancellation in a trellis: if `c` is distributive, `u ⊓ c = v ⊓ c`, and
`u ⊔ c = v ⊔ c`, then `u = v`. -/
theorem IsDistribElem.eq_of_inf_eq_of_sup_eq {c u v : α} (hc : IsDistribElem c)
    (hinf : u ⊓ c = v ⊓ c) (hsup : u ⊔ c = v ⊔ c) : u = v := by
  have hjc := isJoinDistribElem_iff_left.mp (isDistribElem_iff_isJoinDistribElem.mp hc)
  calc
    u = u ⊓ (c ⊔ v) := by
      rw [JoinSemiTrellis.sup_comm c v, ← hsup, JoinSemiTrellis.sup_comm u c, Trellis.inf_sup_self]
    _ = (v ⊓ c) ⊔ (v ⊓ u) := by rw [hjc.2 u v, hinf, MeetSemiTrellis.inf_comm u v]
    _ = v := by
      rw [← hjc.2 v u, JoinSemiTrellis.sup_comm c u, hsup, JoinSemiTrellis.sup_comm v c,
        Trellis.inf_sup_self]

/-- Order characterization via a distributive element `c`:
`x ≤ y ↔ x ⊓ c ≤ y ⊓ c ∧ x ⊔ c ≤ y ⊔ c`. -/
theorem IsDistribElem.le_iff_inf_le_and_sup_le {c x y : α} (hc : IsDistribElem c) :
    x ≤ y ↔ x ⊓ c ≤ y ⊓ c ∧ x ⊔ c ≤ y ⊔ c := by
  refine ⟨fun hxy ↦ ⟨hc.isAssocElem.1.inf_le_inf_right hxy, hc.isAssocElem.2.sup_le_sup_right hxy⟩,
    fun ⟨hinf, hsup⟩ ↦ ?_⟩
  rw [MeetSemiTrellis.le_iff_inf_eq_left]
  apply hc.eq_of_inf_eq_of_sup_eq
  · have hcy : c ⊓ (y ⊓ c) = y ⊓ c :=
      MeetSemiTrellis.inf_eq_right_iff.mpr (MeetSemiTrellis.inf_le_right y c)
    rw [hc.isAssocElem.1.assoc_right x y, ← hcy, ← hc.isAssocElem.1.assoc_mid x (y ⊓ c),
      MeetSemiTrellis.inf_eq_left_iff.mpr hinf]
  · rw [(isMeetDistribElem_iff.mp (isDistribElem_iff_isMeetDistribElem.mp hc)).2 x y,
      MeetSemiTrellis.inf_eq_left_iff.mpr hsup]

lemma isMeetSubTrellis_distribSet : IsMeetSubTrellis (distribSet α) := by
  intro a b ha hb
  rw [mem_distribSet, isDistribElem_iff_isJoinDistribElem, isJoinDistribElem_iff_left]
  have haja := isJoinDistribElem_iff_left.mp (isDistribElem_iff_isJoinDistribElem.mp ha)
  have hajb := isJoinDistribElem_iff_left.mp (isDistribElem_iff_isJoinDistribElem.mp hb)
  have hma := isMeetDistribElem_iff.mp (isDistribElem_iff_isMeetDistribElem.mp ha)
  have haa := ha.isAssocElem
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [haa.1.assoc_left b (x ⊔ y), hajb.1 x y, haja.1, ← haa.1.assoc_left, ← haa.1.assoc_left]
  · apply ha.eq_of_inf_eq_of_sup_eq
    · have h1 : ((a ⊓ b) ⊔ y) ⊓ a = a ⊓ (b ⊔ y) := by
        rw [MeetSemiTrellis.inf_comm _ a, haja.1 (a ⊓ b) y,
          MeetSemiTrellis.inf_eq_right_iff.mpr (MeetSemiTrellis.inf_le_left a b), ← haja.1 b y]
      have h2 : (x ⊓ (a ⊓ b)) ⊓ a = (x ⊓ a) ⊓ b := by
        rw [← haa.1.assoc_mid x b, haa.1.assoc_right (x ⊓ a) b, MeetSemiTrellis.inf_comm b a,
          ← haa.1.assoc_mid (x ⊓ a) b,
          MeetSemiTrellis.inf_eq_left_iff.mpr (MeetSemiTrellis.inf_le_right x a)]
      rw [haa.1.assoc_right x _, h1, ← haa.1.assoc_mid x (b ⊔ y), hajb.2 (x ⊓ a) y, ← h2,
        haa.1.assoc_mid x y, MeetSemiTrellis.inf_comm a y, ← haa.1.assoc_right x y,
        ((isJoinDistribElem_iff.mp (isDistribElem_iff_isJoinDistribElem.mp ha)).2 _ _).symm]
    · have h3 : ((a ⊓ b) ⊔ y) ⊔ a = y ⊔ a := by
        rw [JoinSemiTrellis.sup_comm _ a, ← haa.2.assoc_left (a ⊓ b) y,
          Trellis.sup_inf_self_left, JoinSemiTrellis.sup_comm a y]
      have h4 : a ⊔ (x ⊓ (a ⊓ b)) = a := by
        rw [JoinSemiTrellis.sup_comm, hma.2 x (a ⊓ b), Trellis.inf_left_sup_self,
          Trellis.sup_inf_self_right]
      calc
        (x ⊓ ((a ⊓ b) ⊔ y)) ⊔ a = (x ⊓ y) ⊔ a := by rw [hma.2 x _, h3, ← hma.2 x y]
        _ = (a ⊔ (x ⊓ (a ⊓ b))) ⊔ (x ⊓ y) := by rw [h4, JoinSemiTrellis.sup_comm]
        _ = ((x ⊓ (a ⊓ b)) ⊔ (x ⊓ y)) ⊔ a := by rw [haa.2.assoc_left, JoinSemiTrellis.sup_comm a _]

lemma isJoinSubTrellis_distribSet : IsJoinSubTrellis (distribSet α) :=
  fun _ _ ha hb ↦ isDistribElem_toDual_iff.mp (isMeetSubTrellis_distribSet (α := OrderDual α)
    (isDistribElem_toDual_iff.mpr ha) (isDistribElem_toDual_iff.mpr hb))

lemma isSubTrellis_distribSet : IsSubTrellis (distribSet α) :=
  ⟨isMeetSubTrellis_distribSet, isJoinSubTrellis_distribSet⟩

/-- `distribSet α` is a sublattice of any trellis `α`. -/
theorem isSubLattice_distribSet : IsSubLattice (distribSet α) :=
  isSubTrellis_distribSet.isSubLattice_of_subset_right_or_left
    (Or.inl ((distribSet_subset_assocSet α).trans ((assocSet_subset_meetAssocSet α).trans
      ((meetAssocSet_subset_transitiveSet α).trans (transitiveSet_subset_rightTransitiveSet α)))))
end DistributiveSublattice

/-- Canonical `DistribLattice` structure on `distribSet α` for any trellis `α`. -/
@[expose, instance_reducible] def distribSetDistribLattice (α : Type*) [LE α] [LT α] [Min α]
    [Max α] [Trellis α] : DistribLattice (distribSet α) :=
  let _ : Min (distribSet α) := MeetSemiTrellis.subtypeMin isSubTrellis_distribSet.1
  let _ : Max (distribSet α) := JoinSemiTrellis.subtypeMax isSubTrellis_distribSet.2
  let _ : Trellis (distribSet α) := Trellis.subtype isSubTrellis_distribSet
  { Trellis.toLattice fun (a b c : distribSet α) hab hbc ↦
      (isSubLattice_distribSet (α := α)).2 a.2 b.2 c.2 hab hbc with
    le_sup_inf x y z := by
      have hx := isDistribElem_iff_isMeetDistribElem.mp x.2
      have heq : (x.1 ⊔ y.1) ⊓ (x.1 ⊔ z.1) = x.1 ⊔ (y.1 ⊓ z.1) := by
        rw [JoinSemiTrellis.sup_comm x.1 y.1, JoinSemiTrellis.sup_comm x.1 z.1,
          ← (isMeetDistribElem_iff.mp hx).2 y.1 z.1, JoinSemiTrellis.sup_comm _ x.1]
      change (x.1 ⊔ y.1) ⊓ (x.1 ⊔ z.1) ≤ x.1 ⊔ (y.1 ⊓ z.1)
      exact heq ▸ Psoset.le_rfl }

namespace Trellis
/-- In any trellis `α`, `IsTrans α (· ≤ ·)` is equivalent to any of `rightTransitiveSet α`,
`leftTransitiveSet α`, `meetAssocSet α`, or `joinAssocSet α` equaling `Set.univ`. -/
theorem specialSet_univ_tfae (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α] :
    List.TFAE [IsTrans α (· ≤ ·), Psoset.rightTransitiveSet α = Set.univ,
      Psoset.leftTransitiveSet α = Set.univ, meetAssocSet α = Set.univ,
      joinAssocSet α = Set.univ] := by
  tfae_have 1 → 4 := fun h ↦ by
    let _ : Lattice α := Trellis.toLattice h.trans
    exact Set.eq_univ_of_forall fun a ↦ isMeetAssocElem_iff.mpr fun x y ↦ _root_.inf_assoc a x y
  tfae_have 1 → 5 := fun h ↦ by
    let _ : Lattice α := Trellis.toLattice h.trans
    exact Set.eq_univ_of_forall fun a ↦ isJoinAssocElem_iff.mpr fun x y ↦ _root_.sup_assoc a x y
  tfae_have 4 → 2 := fun h ↦ Set.eq_univ_of_forall fun a ↦
    (Set.eq_univ_iff_forall.mp h a).isTransitiveElem.1
  tfae_have 5 → 3 := fun h ↦ Set.eq_univ_of_forall fun a ↦
    (Set.eq_univ_iff_forall.mp h a).isTransitiveElem.2.1
  tfae_have 2 → 1 := fun h ↦ ⟨fun a _ _ hab hbc ↦ (Set.eq_univ_iff_forall.mp h a) hab hbc⟩
  tfae_have 3 → 1 := fun h ↦ ⟨fun _ _ c hab hbc ↦ (Set.eq_univ_iff_forall.mp h c) hab hbc⟩
  tfae_finish
end Trellis

end Order

/-! ### 3. Finite Indexed and `Finset` Joins and Meets in Special Subsets -/

namespace Fin
open _root_.PaperLib.Order

/-- Right-associated binary join `f 0 ⊔ (f 1 ⊔ ⋯ ⊔ f k)` of a nonempty finite family. -/
def trellisJoin {α : Type*} [Max α] : ∀ {k : ℕ}, (Fin (k + 1) → α) → α
  | 0, f => f 0 | _ + 1, f => f 0 ⊔ trellisJoin (f ∘ _root_.Fin.succ)

@[simp] lemma trellisJoin_zero {α : Type*} [Max α] (f : Fin 1 → α) :
    trellisJoin f = f 0 := by rfl

@[simp] lemma trellisJoin_succ {α : Type*} [Max α] {k : ℕ} (f : Fin (k + 2) → α) :
    trellisJoin f = f 0 ⊔ trellisJoin (f ∘ _root_.Fin.succ) := by rfl

/-- Right-associated binary meet `f 0 ⊓ (f 1 ⊓ ⋯ ⊓ f k)` of a nonempty finite family. -/
def trellisMeet {α : Type*} [Min α] : ∀ {k : ℕ}, (Fin (k + 1) → α) → α
  | 0, f => f 0 | _ + 1, f => f 0 ⊓ trellisMeet (f ∘ _root_.Fin.succ)

@[simp] lemma trellisMeet_zero {α : Type*} [Min α] (f : Fin 1 → α) :
    trellisMeet f = f 0 := by rfl

@[simp] lemma trellisMeet_succ {α : Type*} [Min α] {k : ℕ} (f : Fin (k + 2) → α) :
    trellisMeet f = f 0 ⊓ trellisMeet (f ∘ _root_.Fin.succ) := by rfl

@[simp] lemma toDual_trellisMeet {α : Type*} [Min α] :
    ∀ {k : ℕ} (f : Fin (k + 1) → α),
      OrderDual.toDual (trellisMeet f) = trellisJoin (OrderDual.toDual ∘ f)
  | 0, _ => rfl | _ + 1, f => congrArg (OrderDual.toDual (f 0) ⊔ ·) (toDual_trellisMeet _)

lemma trellisJoin_mem_of_isJoinSubTrellis {α : Type*} [Max α] {A : Set α}
    (hA : IsJoinSubTrellis A) :
    ∀ {k : ℕ} {f : Fin (k + 1) → α}, (∀ i, f i ∈ A) → trellisJoin f ∈ A
  | 0, _, hf => hf 0
  | _ + 1, _, hf => hA (hf 0) (trellisJoin_mem_of_isJoinSubTrellis hA fun i ↦ hf i.succ)

section JoinProps
variable {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α]

lemma isRightTransitive_trellisJoin {k : ℕ} {f : Fin (k + 1) → α}
    (hf : ∀ i, Psoset.IsRightTransitive (f i)) : Psoset.IsRightTransitive (trellisJoin f) :=
  trellisJoin_mem_of_isJoinSubTrellis isJoinSubTrellis_rightTransitiveSet hf

lemma isJoinAssocElem_trellisJoin {k : ℕ} {f : Fin (k + 1) → α}
    (hf : ∀ i, IsJoinAssocElem (f i)) : IsJoinAssocElem (trellisJoin f) :=
  trellisJoin_mem_of_isJoinSubTrellis isJoinSubTrellis_joinAssocSet hf

/-- If every `f i` is right-transitive, then `PaperLib.Fin.trellisJoin f` is the LUB of
`Set.range f`. -/
theorem isLUB_trellisJoin : ∀ {k : ℕ} {f : Fin (k + 1) → α},
    (∀ i, Psoset.IsRightTransitive (f i)) → Psoset.IsLUB (Set.range f) (trellisJoin f)
  | 0, f, _ => ⟨by rintro _ ⟨i, rfl⟩; rw [_root_.Fin.eq_zero i]; exact Psoset.le_rfl,
      fun b hb ↦ hb (f 0) ⟨0, rfl⟩⟩
  | _ + 1, f, hf => by
    have ih := isLUB_trellisJoin (f := f ∘ _root_.Fin.succ) fun i ↦ hf i.succ
    refine ⟨?_, fun b hb ↦ JoinSemiTrellis.sup_le _ _ b (hb (f 0) ⟨0, rfl⟩)
      (ih.2 b fun _ ⟨i, h⟩ ↦ h ▸ hb (f i.succ) ⟨i.succ, rfl⟩)⟩
    rintro _ ⟨i, rfl⟩; refine _root_.Fin.cases (JoinSemiTrellis.le_sup_left _ _) (fun j ↦ ?_) i
    exact hf j.succ (ih.1 (f j.succ) ⟨j, rfl⟩) (JoinSemiTrellis.le_sup_right _ _)

/-- Permutation invariance of `PaperLib.Fin.trellisJoin` on right-transitive families. -/
theorem trellisJoin_comp_perm {k : ℕ} {f : Fin (k + 1) → α}
    (hf : ∀ i, Psoset.IsRightTransitive (f i)) (σ : Equiv.Perm (Fin (k + 1))) :
    trellisJoin (f ∘ σ) = trellisJoin f := by
  have hrange : Set.range (f ∘ σ) = Set.range f :=
    Set.ext fun _ ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simp [hi]⟩⟩
  exact (hrange ▸ isLUB_trellisJoin fun i ↦ hf (σ i)).unique (isLUB_trellisJoin hf)
end JoinProps

lemma trellisMeet_mem_of_isMeetSubTrellis {α : Type*} [Min α] {A : Set α}
    (hA : IsMeetSubTrellis A) {k : ℕ} {f : Fin (k + 1) → α}
    (hf : ∀ i, f i ∈ A) : trellisMeet f ∈ A := by
  have hdual : OrderDual.toDual (trellisMeet f) ∈ OrderDual.ofDual ⁻¹' A := by
    rw [toDual_trellisMeet]
    exact trellisJoin_mem_of_isJoinSubTrellis (α := OrderDual α) (fun _ _ hx hy ↦ hA hx hy) hf
  exact hdual

section MeetProps
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] {k : ℕ} {f : Fin (k + 1) → α}
lemma isLeftTransitive_trellisMeet (hf : ∀ i, Psoset.IsLeftTransitive (f i)) :
    Psoset.IsLeftTransitive (trellisMeet f) :=
  trellisMeet_mem_of_isMeetSubTrellis isMeetSubTrellis_leftTransitiveSet hf

lemma isMeetAssocElem_trellisMeet (hf : ∀ i, IsMeetAssocElem (f i)) :
    IsMeetAssocElem (trellisMeet f) :=
  trellisMeet_mem_of_isMeetSubTrellis isMeetSubTrellis_meetAssocSet hf

/-- If every `f i` is left-transitive, then `PaperLib.Fin.trellisMeet f` is the GLB of
`Set.range f`. -/
theorem isGLB_trellisMeet (hf : ∀ i, Psoset.IsLeftTransitive (f i)) :
    Psoset.IsGLB (Set.range f) (trellisMeet f) := by
  have h := isLUB_trellisJoin (α := OrderDual α) (f := OrderDual.toDual ∘ f)
    fun i ↦ Psoset.isRightTransitive_toDual_iff.mpr (hf i)
  rw [← toDual_trellisMeet] at h
  exact ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ h.1 (OrderDual.toDual (f i)) ⟨i, rfl⟩,
    fun b hb ↦ h.2 (OrderDual.toDual b) fun _ ⟨i, hi⟩ ↦ hi ▸ hb (f i) ⟨i, rfl⟩⟩

/-- Permutation invariance of `PaperLib.Fin.trellisMeet` on left-transitive families. -/
theorem trellisMeet_comp_perm (hf : ∀ i, Psoset.IsLeftTransitive (f i))
    (σ : Equiv.Perm (Fin (k + 1))) : trellisMeet (f ∘ σ) = trellisMeet f :=
  OrderDual.toDual.injective <| by
    rw [toDual_trellisMeet, toDual_trellisMeet]
    exact trellisJoin_comp_perm (α := OrderDual α)
      (fun i ↦ Psoset.isRightTransitive_toDual_iff.mpr (hf i)) σ
end MeetProps

end Fin

namespace Finset
open _root_.PaperLib.Order

section Sup
variable {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α]

/-- Existence of a LUB in every ambient join-subtrellis for a nonempty `Finset` in `X^rtr`. -/
theorem exists_isLUB_of_subset_rightTransitiveSet (s : Finset α) (hne : s.Nonempty)
    (hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α) :
    ∃ a : α, Psoset.IsLUB (s : Set α) a ∧
      ∀ A : Set α, IsJoinSubTrellis A → (s : Set α) ⊆ A → a ∈ A := by
  classical
  induction s using _root_.Finset.induction_on with
  | empty => exact False.elim (_root_.Finset.not_nonempty_empty hne)
  | insert x t _ ih =>
    by_cases ht : t.Nonempty
    · have ht_rtr : (t : Set α) ⊆ Psoset.rightTransitiveSet α :=
        fun _ hy ↦ hrtr (_root_.Finset.mem_insert_of_mem hy)
      obtain ⟨b, hbLUB, hbMem⟩ := ih ht ht_rtr
      refine ⟨x ⊔ b, ⟨fun y hy ↦ ?_, fun u hu ↦ ?_⟩, fun A hA hsA ↦
        hA (hsA (_root_.Finset.mem_insert_self x t))
          (hbMem A hA fun _ hy ↦ hsA (_root_.Finset.mem_insert_of_mem hy))⟩
      · rcases _root_.Finset.mem_insert.mp hy with rfl | hyt
        · exact JoinSemiTrellis.le_sup_left _ b
        · exact ht_rtr hyt (hbLUB.1 y hyt) (JoinSemiTrellis.le_sup_right x b)
      · exact JoinSemiTrellis.sup_le x b u (hu x (_root_.Finset.mem_insert_self x t))
          (hbLUB.2 u fun y hy ↦ hu y (_root_.Finset.mem_insert_of_mem hy))
    · rw [_root_.Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      exact ⟨x, ⟨fun _ hy ↦ (_root_.Finset.mem_singleton.mp hy) ▸ Psoset.le_rfl,
        fun u hu ↦ hu x (_root_.Finset.mem_singleton_self x)⟩,
        fun A _ hsA ↦ hsA (_root_.Finset.mem_singleton_self x)⟩

/-- Canonical supremum of a nonempty finite subset `s ⊆ Psoset.rightTransitiveSet α`. -/
noncomputable def trellisSup (s : Finset α) (hne : s.Nonempty)
    (hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α) : α :=
  (exists_isLUB_of_subset_rightTransitiveSet s hne hrtr).choose

/-- `PaperLib.Finset.trellisSup s hne hrtr` is the least upper bound of `(s : Set α)`. -/
theorem isLUB_trellisSup (s : Finset α) (hne : s.Nonempty)
    (hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α) :
    Psoset.IsLUB (s : Set α) (trellisSup s hne hrtr) :=
  (exists_isLUB_of_subset_rightTransitiveSet s hne hrtr).choose_spec.1

lemma trellisSup_mem_of_isJoinSubTrellis {s : Finset α} (hne : s.Nonempty)
    (hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α) {A : Set α} (hA : IsJoinSubTrellis A)
    (hsA : (s : Set α) ⊆ A) : trellisSup s hne hrtr ∈ A :=
  (exists_isLUB_of_subset_rightTransitiveSet s hne hrtr).choose_spec.2 A hA hsA

lemma trellisSup_mem_rightTransitiveSet (s : Finset α) (hne : s.Nonempty)
    (hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α) :
    trellisSup s hne hrtr ∈ Psoset.rightTransitiveSet α :=
  trellisSup_mem_of_isJoinSubTrellis (s := s) hne hrtr isJoinSubTrellis_rightTransitiveSet hrtr

lemma trellisSup_mem_joinAssocSet (s : Finset α) (hne : s.Nonempty)
    (hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α) (hj : (s : Set α) ⊆ joinAssocSet α) :
    trellisSup s hne hrtr ∈ joinAssocSet α :=
  trellisSup_mem_of_isJoinSubTrellis (s := s) hne hrtr isJoinSubTrellis_joinAssocSet hj

lemma le_trellisSup {s : Finset α} {hne : s.Nonempty}
    {hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α} {a : α} (ha : a ∈ s) :
    a ≤ trellisSup s hne hrtr := (isLUB_trellisSup s hne hrtr).1 a ha

lemma trellisSup_le {s : Finset α} {hne : s.Nonempty}
    {hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α} {b : α} (hb : ∀ a ∈ s, a ≤ b) :
    trellisSup s hne hrtr ≤ b := (isLUB_trellisSup s hne hrtr).2 b hb

lemma trellisSup_le_iff {s : Finset α} {hne : s.Nonempty}
    {hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α} {b : α} :
    trellisSup s hne hrtr ≤ b ↔ ∀ a ∈ s, a ≤ b :=
  ⟨fun h _ ha ↦ hrtr ha (le_trellisSup ha) h, trellisSup_le⟩

lemma trellisSup_mono {s₁ s₂ : Finset α} {h₁ : s₁.Nonempty} {h₂ : s₂.Nonempty}
    {hr₁ : (s₁ : Set α) ⊆ Psoset.rightTransitiveSet α}
    {hr₂ : (s₂ : Set α) ⊆ Psoset.rightTransitiveSet α} (hsub : s₁ ⊆ s₂) :
    trellisSup s₁ h₁ hr₁ ≤ trellisSup s₂ h₂ hr₂ :=
  trellisSup_le fun _ ha ↦ le_trellisSup (hsub ha)

lemma trellisSup_eq_of_isLUB {s : Finset α} {hne : s.Nonempty}
    {hrtr : (s : Set α) ⊆ Psoset.rightTransitiveSet α} {b : α} (hb : Psoset.IsLUB (s : Set α) b) :
    trellisSup s hne hrtr = b := (isLUB_trellisSup s hne hrtr).unique hb

@[simp] lemma trellisSup_singleton (a : α) (hne : ({a} : Finset α).Nonempty)
    (hrtr : (({a} : Finset α) : Set α) ⊆ Psoset.rightTransitiveSet α) :
    trellisSup ({a} : Finset α) hne hrtr = a :=
  trellisSup_eq_of_isLUB ⟨fun _ hx ↦ (_root_.Finset.mem_singleton.mp hx) ▸ Psoset.le_rfl,
    fun _ hb ↦ hb a (_root_.Finset.mem_singleton_self a)⟩
end Sup

section Inf
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α]

/-- Existence of a GLB in every ambient meet-subtrellis for a nonempty `Finset` in `X^ltr`. -/
theorem exists_isGLB_of_subset_leftTransitiveSet (s : Finset α) (hne : s.Nonempty)
    (hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α) :
    ∃ a : α, Psoset.IsGLB (s : Set α) a ∧
      ∀ A : Set α, IsMeetSubTrellis A → (s : Set α) ⊆ A → a ∈ A := by
  let s' : Finset (OrderDual α) := s.map OrderDual.toDual.toEmbedding
  have hrtr' : (s' : Set (OrderDual α)) ⊆ Psoset.rightTransitiveSet (OrderDual α) := by
    intro x hx; rcases _root_.Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact Psoset.isRightTransitive_toDual_iff.mpr (hltr hy)
  obtain ⟨a, haLUB, haMem⟩ :=
    exists_isLUB_of_subset_rightTransitiveSet (α := OrderDual α) s' hne.map hrtr'
  refine ⟨OrderDual.ofDual a, ⟨fun x hx ↦ haLUB.1 (OrderDual.toDual x)
      (_root_.Finset.mem_map_of_mem _ hx), fun b hb ↦ haLUB.2 (OrderDual.toDual b) fun x hx ↦ ?_⟩,
    fun A hA hsA ↦ haMem (OrderDual.ofDual ⁻¹' A) (fun _ _ hx hy ↦ hA hx hy) fun x hx ↦ ?_⟩
  · rcases _root_.Finset.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hb y hy
  · rcases _root_.Finset.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hsA hy

/-- Canonical infimum of a nonempty finite subset `s ⊆ Psoset.leftTransitiveSet α`. -/
noncomputable def trellisInf (s : Finset α) (hne : s.Nonempty)
    (hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α) : α :=
  (exists_isGLB_of_subset_leftTransitiveSet s hne hltr).choose

/-- `PaperLib.Finset.trellisInf s hne hltr` is the greatest lower bound of `(s : Set α)`. -/
theorem isGLB_trellisInf (s : Finset α) (hne : s.Nonempty)
    (hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α) :
    Psoset.IsGLB (s : Set α) (trellisInf s hne hltr) :=
  (exists_isGLB_of_subset_leftTransitiveSet s hne hltr).choose_spec.1

lemma trellisInf_mem_of_isMeetSubTrellis {s : Finset α} (hne : s.Nonempty)
    (hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α) {A : Set α} (hA : IsMeetSubTrellis A)
    (hsA : (s : Set α) ⊆ A) : trellisInf s hne hltr ∈ A :=
  (exists_isGLB_of_subset_leftTransitiveSet s hne hltr).choose_spec.2 A hA hsA

lemma trellisInf_mem_leftTransitiveSet (s : Finset α) (hne : s.Nonempty)
    (hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α) :
    trellisInf s hne hltr ∈ Psoset.leftTransitiveSet α :=
  trellisInf_mem_of_isMeetSubTrellis (s := s) hne hltr isMeetSubTrellis_leftTransitiveSet hltr

lemma trellisInf_mem_meetAssocSet (s : Finset α) (hne : s.Nonempty)
    (hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α) (hm : (s : Set α) ⊆ meetAssocSet α) :
    trellisInf s hne hltr ∈ meetAssocSet α :=
  trellisInf_mem_of_isMeetSubTrellis (s := s) hne hltr isMeetSubTrellis_meetAssocSet hm

lemma trellisInf_le {s : Finset α} {hne : s.Nonempty}
    {hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α} {a : α} (ha : a ∈ s) :
    trellisInf s hne hltr ≤ a := (isGLB_trellisInf s hne hltr).1 a ha

lemma le_trellisInf {s : Finset α} {hne : s.Nonempty}
    {hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α} {b : α} (hb : ∀ a ∈ s, b ≤ a) :
    b ≤ trellisInf s hne hltr := (isGLB_trellisInf s hne hltr).2 b hb

lemma le_trellisInf_iff {s : Finset α} {hne : s.Nonempty}
    {hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α} {b : α} :
    b ≤ trellisInf s hne hltr ↔ ∀ a ∈ s, b ≤ a :=
  ⟨fun h _ ha ↦ hltr ha h (trellisInf_le ha), le_trellisInf⟩

lemma trellisInf_anti {s₁ s₂ : Finset α} {h₁ : s₁.Nonempty} {h₂ : s₂.Nonempty}
    {hl₁ : (s₁ : Set α) ⊆ Psoset.leftTransitiveSet α}
    {hl₂ : (s₂ : Set α) ⊆ Psoset.leftTransitiveSet α} (hsub : s₁ ⊆ s₂) :
    trellisInf s₂ h₂ hl₂ ≤ trellisInf s₁ h₁ hl₁ :=
  le_trellisInf fun _ ha ↦ trellisInf_le (hsub ha)

lemma trellisInf_eq_of_isGLB {s : Finset α} {hne : s.Nonempty}
    {hltr : (s : Set α) ⊆ Psoset.leftTransitiveSet α} {b : α} (hb : Psoset.IsGLB (s : Set α) b) :
    trellisInf s hne hltr = b := (isGLB_trellisInf s hne hltr).unique hb

@[simp] lemma trellisInf_singleton (a : α) (hne : ({a} : Finset α).Nonempty)
    (hltr : (({a} : Finset α) : Set α) ⊆ Psoset.leftTransitiveSet α) :
    trellisInf ({a} : Finset α) hne hltr = a :=
  trellisInf_eq_of_isGLB ⟨fun _ hx ↦ (_root_.Finset.mem_singleton.mp hx) ▸ Psoset.le_rfl,
    fun _ hb ↦ hb a (_root_.Finset.mem_singleton_self a)⟩
end Inf

end Finset

end PaperLib
