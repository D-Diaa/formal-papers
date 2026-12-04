module

public import PaperLib.Order.BooleanAlgebra.StoneCategory
public import PaperLib.Order.Frame.PosetSite

/-!
# Zero-Dimensional Frames, Ultraparacompact Locales, and Grothendieck Boolean Duality

Develops the Boolean algebra `Order.ComplementedElements L`, zero-dimensional frames
`Order.IsZeroDimensionalFrame`, covers, partitions, and ultraparacompact (strongly zero-dimensional)
frames `Order.IsUltraparacompactFrame`. Introduces `Order.GrothendieckBoolTopology`,
`Order.GrothendieckBoolHom`, and `GrothendieckBoolAlg`; constructs the subcanonical site
`Order.GrothendieckBoolTopology.toInfSiteTopology`; proves categorical duality
`UltraparacompactLocale.{u}ᵒᵖ ≌ GrothendieckBoolAlg.{u}` and its profinite clopen specialization;
proves Johnstone's pairwise-disjoint site criterion; and gives separation and sharpness witnesses.

## Main declarations

- `Order.ComplementedElements`, `Order.ComplementedElements.instBooleanAlgebra`,
  `Order.ComplementedElements.map`, `TopologicalSpace.Opens.complementedElementsOrderIsoClopens`,
  `Order.IsZeroDimensionalFrame`, `Order.IsOpenCover`, `Order.CoverRefines`,
  `Order.IsExtendedPartition`, `Order.IsPartition`, `Order.IsUltraparacompactFrame`,
  `Order.IsExtendedPartition.isComplemented_of_mem`,
  `Order.isUltraparacompactFrame_of_isCompactElement_top`.
- `Order.IsBoolPartition`, `Order.boolPartitionComp`, `Order.GrothendieckBoolTopology`,
  `Order.GrothendieckBoolTopology.finitePartitions`,
  `Order.GrothendieckBoolTopology.completePartitions`,
  `Order.ComplementedElements.grothendieckTopology`, `Order.GrothendieckBoolHom`,
  `GrothendieckBoolAlg`, `Order.GrothendieckBoolTopology.toInfSiteTopology`,
  `Order.GrothendieckBoolTopology.isSubcanonical_toInfSiteTopology`,
  `Order.GrothendieckBoolTopology.principalOrderIsoComplemented`,
  `Order.GrothendieckBoolTopology.instIsUltraparacompactFrameJIdeal`.
- `Order.UltraparacompactFrame.orderIsoJIdeal`, `UltraparacompactLocale`,
  `UltraparacompactLocale.grothendieckDuality`, `GrothendieckBoolAlg.ultraparacompactDuality`,
  `Profinite.grothendieckBoolAlgIsoClopensFinitePartitions`,
  `Order.JIdeal.isUltraparacompactFrame_of_disjoint_covers`, `Order.DisjointCoverInd`,
  `Order.disjointCoverTopology`, `Order.disjointCoverLiftFrameHom`,
  `Order.isUltraparacompactFrame_jIdeal_disjointCoverTopology`.
- `Order.instIsUltraparacompactFrameOfSubsingleton`, `Set.instIsUltraparacompactFrame`,
  `Order.GrothendieckBoolTopology.finitePartitions_ne_completePartitions_set_nat`,
  `Order.forall_isOpenCover_exists_isPartition_refines_fin_three`,
  `Order.not_isZeroDimensionalFrame_fin_three`, `Order.not_isUltraparacompactFrame_fin_three`.
-/
@[expose] public section
open CategoryTheory Opposite
universe u v
namespace Order
/-- Bundled complemented elements `{u : L // IsComplemented u}` of a bounded lattice `L`. -/
structure ComplementedElements (L : Type*) [Lattice L] [BoundedOrder L] where
  /-- Underlying complemented element and its complementation witness. -/
  toSubtype : {u : L // IsComplemented u}
namespace ComplementedElements
section Lattice
variable {L : Type*} [Lattice L] [BoundedOrder L]
/-- Construct a bundled complemented element from `u : L` and `hu : IsComplemented u`. -/
def ofIsComplemented (u : L) (hu : IsComplemented u) : ComplementedElements L := ⟨⟨u, hu⟩⟩
lemma ofIsComplemented_def (u : L) (hu : IsComplemented u) :
    ofIsComplemented u hu = ⟨⟨u, hu⟩⟩ := rfl
/-- Underlying element of `L` of a bundled complemented element. -/
@[coe] def val (a : ComplementedElements L) : L := a.toSubtype.1
lemma val_def (a : ComplementedElements L) : a.val = a.toSubtype.1 := rfl
instance instCoeOut : CoeOut (ComplementedElements L) L := ⟨val⟩
@[simp, norm_cast, grind =] lemma coe_ofIsComplemented (u : L) (hu : IsComplemented u) :
    ((ofIsComplemented u hu : ComplementedElements L) : L) = u := rfl
/-- Every `a : ComplementedElements L` is complemented in `L`. -/
theorem isComplemented (a : ComplementedElements L) : IsComplemented (a : L) := a.toSubtype.2
theorem coe_injective : Function.Injective ((↑) : ComplementedElements L → L) := by
  rintro ⟨⟨a, _⟩⟩ ⟨⟨b, _⟩⟩ (rfl : a = b); rfl
@[ext] lemma ext {a b : ComplementedElements L} (h : (a : L) = b) : a = b := coe_injective h
@[simp, norm_cast] lemma coe_inj {a b : ComplementedElements L} : (a : L) = b ↔ a = b :=
  coe_injective.eq_iff
instance instPartialOrder : PartialOrder (ComplementedElements L) :=
  PartialOrder.lift ((↑) : ComplementedElements L → L) coe_injective
@[simp, norm_cast] lemma coe_le_coe {a b : ComplementedElements L} : (a : L) ≤ b ↔ a ≤ b := Iff.rfl
@[simp, norm_cast] lemma coe_lt_coe {a b : ComplementedElements L} : (a : L) < b ↔ a < b := Iff.rfl
instance instTop : Top (ComplementedElements L) := ⟨ofIsComplemented ⊤ isComplemented_top⟩
instance instBot : Bot (ComplementedElements L) := ⟨ofIsComplemented ⊥ isComplemented_bot⟩
@[simp, norm_cast] lemma coe_top : ((⊤ : ComplementedElements L) : L) = ⊤ := rfl
@[simp, norm_cast] lemma coe_bot : ((⊥ : ComplementedElements L) : L) = ⊥ := rfl
instance instBoundedOrder : BoundedOrder (ComplementedElements L) :=
  { le_top := fun a ↦ le_top (a := (a : L)), bot_le := fun a ↦ bot_le (a := (a : L)) }
instance instInhabited : Inhabited (ComplementedElements L) := ⟨⊥⟩
instance instSubsingleton [Subsingleton L] : Subsingleton (ComplementedElements L) :=
  coe_injective.subsingleton
end Lattice

section DistribLattice
variable {L : Type*} [DistribLattice L] [BoundedOrder L]
instance instSup : Max (ComplementedElements L) :=
  ⟨fun a b ↦ ofIsComplemented ((a : L) ⊔ b) (a.isComplemented.sup b.isComplemented)⟩
instance instInf : Min (ComplementedElements L) :=
  ⟨fun a b ↦ ofIsComplemented ((a : L) ⊓ b) (a.isComplemented.inf b.isComplemented)⟩
@[simp, norm_cast] lemma coe_sup (a b : ComplementedElements L) :
    ((a ⊔ b : ComplementedElements L) : L) = (a : L) ⊔ b := rfl
@[simp, norm_cast] lemma coe_inf (a b : ComplementedElements L) :
    ((a ⊓ b : ComplementedElements L) : L) = (a : L) ⊓ b := rfl
instance instDistribLattice : DistribLattice (ComplementedElements L) :=
  coe_injective.distribLattice ((↑) : ComplementedElements L → L) .rfl .rfl coe_sup coe_inf
@[simp, norm_cast] lemma disjoint_coe {a b : ComplementedElements L} :
    Disjoint (a : L) b ↔ Disjoint a b := by
  rw [disjoint_iff, disjoint_iff, ← coe_inf, ← coe_bot, coe_inj]
@[simp, norm_cast] lemma codisjoint_coe {a b : ComplementedElements L} :
    Codisjoint (a : L) b ↔ Codisjoint a b := by
  rw [codisjoint_iff, codisjoint_iff, ← coe_sup, ← coe_top, coe_inj]
@[simp, norm_cast] lemma isCompl_coe {a b : ComplementedElements L} :
    IsCompl (a : L) b ↔ IsCompl a b := by
  rw [isCompl_iff, isCompl_iff, disjoint_coe, codisjoint_coe]
noncomputable instance instCompl : Compl (ComplementedElements L) where
  compl a := ofIsComplemented (Classical.choose a.isComplemented)
    ⟨(a : L), (Classical.choose_spec a.isComplemented).symm⟩
/-- `((aᶜ : ComplementedElements L) : L)` is a complement of `(a : L)` in `L`. -/
theorem isCompl_coe_compl (a : ComplementedElements L) :
    IsCompl (a : L) ((aᶜ : ComplementedElements L) : L) := Classical.choose_spec a.isComplemented
/-- Uniqueness of complements in `L` identifies `((aᶜ : ComplementedElements L) : L)`. -/
theorem coe_compl_eq_of_isCompl {a : ComplementedElements L} {b : L} (h : IsCompl (a : L) b) :
    ((aᶜ : ComplementedElements L) : L) = b := (isCompl_coe_compl a).right_unique h
/-- Boolean algebra structure on `Order.ComplementedElements L`. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (ComplementedElements L) where
  __ := instDistribLattice
  __ := instBoundedOrder
  compl a := aᶜ
  sdiff a b := a ⊓ bᶜ
  himp a b := b ⊔ aᶜ
  inf_compl_le_bot a := coe_le_coe.mp (isCompl_coe_compl a).disjoint.le_bot
  top_le_sup_compl a := coe_le_coe.mp (isCompl_coe_compl a).codisjoint.top_le
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
@[simp, norm_cast] lemma coe_finsetSup {ι : Type*} (s : Finset ι) (f : ι → ComplementedElements L) :
    ((s.sup f : ComplementedElements L) : L) = s.sup (fun i ↦ (f i : L)) := by
  classical induction s using Finset.induction_on with
  | empty => rfl | insert _ _ _ ih => simp only [Finset.sup_insert, coe_sup, ih]
end DistribLattice
/-- In any Heyting algebra `L`, Boolean complementation coerces to `(a : L)ᶜ`. -/
@[simp, norm_cast] theorem coe_compl {L : Type*} [HeytingAlgebra L] (a : ComplementedElements L) :
    ((aᶜ : ComplementedElements L) : L) = (a : L)ᶜ :=
  let ⟨_, hb⟩ := a.isComplemented
  coe_compl_eq_of_isCompl ⟨disjoint_compl_right, codisjoint_iff.mpr (top_unique <|
    hb.codisjoint.top_le.trans (sup_le_sup_left (le_compl_iff_disjoint_left.mpr hb.disjoint) _))⟩
end ComplementedElements
end Order

namespace IsComplemented
/-- Any bounded lattice homomorphism (including any `FrameHom`) preserves `IsComplemented`. -/
theorem map_of_boundedLatticeHom {L M F : Type*} [DistribLattice L] [BoundedOrder L]
    [DistribLattice M] [BoundedOrder M] [FunLike F L M] [BoundedLatticeHomClass F L M]
    (f : F) {u : L} (hu : IsComplemented u) : IsComplemented (f u) :=
  let ⟨v, hv⟩ := hu; ⟨f v, IsCompl.of_eq (by rw [← map_inf, hv.inf_eq_bot, map_bot])
    (by rw [← map_sup, hv.sup_eq_top, map_top])⟩
end IsComplemented

namespace Order.ComplementedElements
section Functoriality
variable {L M F : Type*} [DistribLattice L] [BoundedOrder L] [DistribLattice M] [BoundedOrder M]
/-- Induced `BoundedLatticeHom` on `ComplementedElements` from `f : L → M`. -/
def map [FunLike F L M] [BoundedLatticeHomClass F L M] (f : F) :
    BoundedLatticeHom (ComplementedElements L) (ComplementedElements M) :=
  ⟨⟨⟨fun a ↦ ofIsComplemented (f (a : L)) (a.isComplemented.map_of_boundedLatticeHom f),
      fun a b ↦ ext (map_sup f (a : L) (b : L))⟩, fun a b ↦ ext (map_inf f (a : L) (b : L))⟩,
    ext (map_top f), ext (map_bot f)⟩
lemma map_def [FunLike F L M] [BoundedLatticeHomClass F L M] (f : F) (a : ComplementedElements L) :
    map f a = ofIsComplemented (f (a : L)) (a.isComplemented.map_of_boundedLatticeHom f) := rfl
@[simp, norm_cast, grind =] lemma coe_map_apply [FunLike F L M] [BoundedLatticeHomClass F L M]
    (f : F) (a : ComplementedElements L) : ((map f a : ComplementedElements M) : M) = f (a : L) :=
  rfl
end Functoriality
end Order.ComplementedElements

/-! ### Zero-dimensional frames, covers, partitions, and ultraparacompact frames -/
namespace Order
/-- A frame `L` is *zero-dimensional* if every element equals the join of complemented elements
below it. -/
class IsZeroDimensionalFrame (L : Type*) [Order.Frame L] : Prop where
  /-- Every element equals the join of the complemented elements below it. -/
  eq_sSup_isComplemented : ∀ u : L, u = sSup {b : L | IsComplemented b ∧ b ≤ u}

section ZeroDimensionalAndPartitions
variable {L : Type*} [Order.Frame L]
@[grind =] theorem isZeroDimensionalFrame_iff :
    IsZeroDimensionalFrame L ↔ ∀ u : L, u = sSup {b : L | IsComplemented b ∧ b ≤ u} :=
  ⟨fun h ↦ h.eq_sSup_isComplemented, fun h ↦ ⟨h⟩⟩
/-- Every `u : L` in a zero-dimensional frame equals the join of `b : ComplementedElements L`
below `u`. -/
theorem IsZeroDimensionalFrame.eq_iSup_complementedElements [IsZeroDimensionalFrame L] (u : L) :
    u = ⨆ (b : ComplementedElements L) (_ : (b : L) ≤ u), (b : L) := by
  refine le_antisymm ?_ (iSup₂_le fun _ hbu ↦ hbu)
  conv_lhs => rw [IsZeroDimensionalFrame.eq_sSup_isComplemented u]
  exact sSup_le fun b ⟨hb, hbu⟩ ↦
    le_iSup₂ (f := fun (c : ComplementedElements L) (_ : (c : L) ≤ u) ↦ (c : L))
      (.ofIsComplemented b hb) hbu
/-- Every complete Boolean algebra is a zero-dimensional frame. -/
instance instIsZeroDimensionalFrameOfCompleteBooleanAlgebra {B : Type*}
    [CompleteBooleanAlgebra B] : IsZeroDimensionalFrame B :=
  ⟨fun u ↦ le_antisymm (le_sSup ⟨⟨uᶜ, isCompl_compl⟩, le_rfl⟩) (sSup_le fun _ hb ↦ hb.2)⟩
/-- Every subsingleton frame is zero-dimensional. -/
instance instIsZeroDimensionalFrameOfSubsingleton [Subsingleton L] : IsZeroDimensionalFrame L :=
  ⟨fun _ ↦ Subsingleton.elim _ _⟩
/-- Every zero-dimensional frame is a regular frame. -/
instance IsZeroDimensionalFrame.toIsRegularFrame [IsZeroDimensionalFrame L] : IsRegularFrame L where
  eq_sSup_ratherBelow u := by
    refine le_antisymm ?_ (sSup_le fun _ hx ↦ hx.le)
    conv_lhs => rw [IsZeroDimensionalFrame.eq_sSup_isComplemented u]
    exact sSup_le fun b ⟨⟨c, hbc⟩, hbu⟩ ↦ le_sSup <| top_unique <|
      (sup_comm b c ▸ hbc.codisjoint.top_le).trans
        (sup_le_sup (le_compl_iff_disjoint_left.mpr hbc.disjoint) hbu)
end ZeroDimensionalAndPartitions

section CoversAndPartitions
/-- A subset `J` of a complete lattice `L` is an *open cover* if `sSup J = ⊤`. -/
def IsOpenCover {L : Type*} [CompleteLattice L] (J : Set L) : Prop := sSup J = ⊤
lemma isOpenCover_def {L : Type*} [CompleteLattice L] (J : Set L) :
    IsOpenCover J = (sSup J = ⊤) := rfl
@[simp, grind =] lemma isOpenCover_iff {L : Type*} [CompleteLattice L] {J : Set L} :
    IsOpenCover J ↔ sSup J = ⊤ := Iff.rfl
/-- Subset `J` *refines* `J'` if every `u ∈ J` lies below some `u' ∈ J'`. -/
def CoverRefines {L : Type*} [LE L] (J J' : Set L) : Prop := ∀ ⦃u : L⦄, u ∈ J → ∃ u' ∈ J', u ≤ u'
lemma coverRefines_def {L : Type*} [LE L] (J J' : Set L) :
    CoverRefines J J' = (∀ ⦃u : L⦄, u ∈ J → ∃ u' ∈ J', u ≤ u') := rfl
@[simp, grind =] lemma coverRefines_iff {L : Type*} [LE L] {J J' : Set L} :
    CoverRefines J J' ↔ ∀ ⦃u : L⦄, u ∈ J → ∃ u' ∈ J', u ≤ u' := Iff.rfl
/-- A subset `P` of a complete lattice `L` is an *extended partition* (`sSup P = ⊤` and
disjoint). -/
def IsExtendedPartition {L : Type*} [CompleteLattice L] (P : Set L) : Prop :=
  sSup P = ⊤ ∧ P.Pairwise Disjoint
lemma isExtendedPartition_def {L : Type*} [CompleteLattice L] (P : Set L) :
    IsExtendedPartition P = (sSup P = ⊤ ∧ P.Pairwise Disjoint) := rfl
@[simp, grind =] lemma isExtendedPartition_iff {L : Type*} [CompleteLattice L] {P : Set L} :
    IsExtendedPartition P ↔ sSup P = ⊤ ∧ P.Pairwise Disjoint := Iff.rfl
/-- A subset `P` of a complete lattice `L` is a *partition* (`IsExtendedPartition P ∧ ⊥ ∉ P`). -/
def IsPartition {L : Type*} [CompleteLattice L] (P : Set L) : Prop := IsExtendedPartition P ∧ ⊥ ∉ P
lemma isPartition_def {L : Type*} [CompleteLattice L] (P : Set L) :
    IsPartition P = (IsExtendedPartition P ∧ ⊥ ∉ P) := rfl
@[simp, grind =] lemma isPartition_iff {L : Type*} [CompleteLattice L] {P : Set L} :
    IsPartition P ↔ IsExtendedPartition P ∧ ⊥ ∉ P := Iff.rfl
private lemma sSup_sdiff_singleton_bot {L : Type*} [CompleteLattice L] (S : Set L) :
    sSup (S \ {⊥}) = sSup S :=
  le_antisymm (sSup_le_sSup Set.sdiff_subset) <| sSup_le fun x hx ↦ by
    by_cases hbot : x = ⊥; · subst hbot; exact bot_le
    · exact le_sSup ⟨hx, hbot⟩
/-- Removing `⊥` from any extended partition `P` yields a partition `P \ {⊥}`. -/
theorem IsExtendedPartition.sdiff_singleton_bot {L : Type*} [CompleteLattice L] {P : Set L}
    (hP : IsExtendedPartition P) : IsPartition (P \ {⊥}) :=
  ⟨⟨by rw [sSup_sdiff_singleton_bot, hP.1], hP.2.mono Set.sdiff_subset⟩, fun h ↦ h.2 rfl⟩
/-- For any extended partition `P` of a frame `L` and `S ⊆ P`, `IsCompl (sSup S) (sSup (P \ S))`. -/
theorem IsExtendedPartition.isCompl_sSup_sdiff {L : Type*} [Order.Frame L] {P S : Set L}
    (hP : IsExtendedPartition P) (hSP : S ⊆ P) : IsCompl (sSup S) (sSup (P \ S)) :=
  IsCompl.of_eq (by
      rw [sSup_inf_eq]; refine iSup₂_eq_bot.mpr fun a ha ↦ ?_; rw [inf_sSup_eq]
      exact iSup₂_eq_bot.mpr fun b hb ↦ (hP.2 (hSP ha) hb.1 fun hab ↦ hb.2 (hab ▸ ha)).eq_bot)
    (by rw [← sSup_union, Set.union_sdiff_cancel hSP, hP.1])
/-- Every element `u` of an extended partition `P` of a frame `L` is complemented. -/
theorem IsExtendedPartition.isComplemented_of_mem {L : Type*} [Order.Frame L] {P : Set L}
    (hP : IsExtendedPartition P) {u : L} (hu : u ∈ P) : IsComplemented u :=
  ⟨sSup (P \ {u}), by
    simpa only [sSup_singleton] using hP.isCompl_sSup_sdiff (Set.singleton_subset_iff.mpr hu)⟩
/-- Every element of a partition `P` of a frame `L` is complemented. -/
theorem IsPartition.isComplemented_of_mem {L : Type*} [Order.Frame L] {P : Set L}
    (hP : IsPartition P) {u : L} (hu : u ∈ P) : IsComplemented u := hP.1.isComplemented_of_mem hu
end CoversAndPartitions

/-- A frame `L` is *ultraparacompact* if `L` is zero-dimensional and every cover has a partition
refinement. -/
class IsUltraparacompactFrame (L : Type*) [Order.Frame L] : Prop extends
    IsZeroDimensionalFrame L where
  /-- Every open cover `J` of `L` is refined by a partition `P`. -/
  exists_isPartition_refines :
    ∀ ⦃J : Set L⦄, IsOpenCover J → ∃ P : Set L, IsPartition P ∧ CoverRefines P J

section UltraparacompactBasic
variable {L : Type*} [Order.Frame L]
@[grind =] theorem isUltraparacompactFrame_iff :
    IsUltraparacompactFrame L ↔ IsZeroDimensionalFrame L ∧
      ∀ ⦃J : Set L⦄, IsOpenCover J → ∃ P : Set L, IsPartition P ∧ CoverRefines P J :=
  ⟨fun h ↦ ⟨h.toIsZeroDimensionalFrame, h.exists_isPartition_refines⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsUltraparacompactFrame.mk L _ h₁ h₂⟩
/-- Every subsingleton frame (`⊥ = ⊤`, e.g. `PUnit`) is ultraparacompact, witnessed by `∅`. -/
instance instIsUltraparacompactFrameOfSubsingleton [Subsingleton L] : IsUltraparacompactFrame L :=
  { exists_isPartition_refines := fun _ _ ↦ ⟨∅, ⟨⟨Subsingleton.elim _ _, Set.pairwise_empty _⟩,
      Set.notMem_empty _⟩, fun _ h ↦ False.elim h⟩ }
/-- Every zero-dimensional frame `L` whose top element `⊤` is compact is ultraparacompact. -/
theorem isUltraparacompactFrame_of_isCompactElement_top [IsZeroDimensionalFrame L]
    (htop : IsCompactElement (⊤ : L)) : IsUltraparacompactFrame L where
  exists_isPartition_refines {J} hJ := by
    let S : Set L := {b : L | IsComplemented b ∧ ∃ u ∈ J, b ≤ u}
    have hsupS : (⊤ : L) ≤ sSup S := hJ ▸ sSup_le fun u hu ↦ by
      conv_lhs => rw [IsZeroDimensionalFrame.eq_sSup_isComplemented u]
      exact sSup_le fun b ⟨hb, hbu⟩ ↦ le_sSup ⟨hb, u, hu, hbu⟩
    obtain ⟨t, htS, ht_top⟩ :=
      (isCompactElement_iff_exists_le_sSup_of_le_sSup (⊤ : L)).mp htop S hsupS
    classical
    let f : t → ComplementedElements L := fun x ↦ .ofIsComplemented x.1 (htS x.2).1
    obtain ⟨g, hgf, hg_sup, hg_disj⟩ := Fintype.exists_disjointed_le f
    have hP₀_ext : IsExtendedPartition (Set.range fun x : t ↦ (g x : L)) := by
      refine ⟨top_unique ?_, by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne; exact
        ComplementedElements.disjoint_coe.mpr (hg_disj fun hxy ↦ hne (hxy ▸ rfl))⟩
      have htsup : (Finset.univ.sup f : ComplementedElements L) = ⊤ := ComplementedElements.ext <|
        top_unique <| (ComplementedElements.coe_finsetSup _ f).symm ▸ ht_top.trans
          (Finset.sup_le fun b hb ↦ show (f ⟨b, hb⟩ : L) ≤ _ from
            Finset.le_sup (f := fun x : t ↦ (f x : L)) (Finset.mem_univ (⟨b, hb⟩ : t)))
      have hgsup : Finset.univ.sup (fun x : t ↦ (g x : L)) = ⊤ := by
        rw [← ComplementedElements.coe_finsetSup, hg_sup, htsup, ComplementedElements.coe_top]
      exact hgsup ▸ Finset.sup_le fun x _ ↦ le_sSup ⟨x, rfl⟩
    refine ⟨(Set.range fun x : t ↦ (g x : L)) \ {⊥}, hP₀_ext.sdiff_singleton_bot, ?_⟩
    rintro _ ⟨⟨x, rfl⟩, _⟩; obtain ⟨u, huJ, hfu⟩ := (htS x.2).2
    exact ⟨u, huJ, (ComplementedElements.coe_le_coe.mpr (hgf x)).trans hfu⟩
/-- In any frame `L` with compact top element `⊤`, every partition of `L` is finite. -/
theorem IsPartition.finite_of_isCompactElement_top (htop : IsCompactElement (⊤ : L))
    {P : Set L} (hP : IsPartition P) : P.Finite := by
  obtain ⟨t, htP, ht_top⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup (⊤ : L)).mp htop P hP.1.1.ge
  refine t.finite_toSet.subset fun u huP ↦ ?_; by_contra hut
  have hu_bot : u = ⊥ := le_bot_iff.mp <|
    calc u = u ⊓ ⊤ := (inf_top_eq u).symm
      _ ≤ u ⊓ t.sup id := inf_le_inf_left u ht_top
      _ = t.sup (fun v ↦ u ⊓ v) := Finset.sup_inf_distrib_left t id u
      _ ≤ ⊥ := Finset.sup_le fun v hv ↦ (hP.1.2 huP (htP hv) fun huv ↦ hut (huv ▸ hv)).le_bot
  exact hP.2 (hu_bot ▸ huP)
end UltraparacompactBasic
end Order

namespace TopologicalSpace.Opens
variable {X : Type*} [TopologicalSpace X]
/-- In `TopologicalSpace.Opens X`, `U` is complemented iff `(U : Set X)` is clopen. -/
theorem isComplemented_iff_isClopen {U : Opens X} : IsComplemented U ↔ IsClopen (U : Set X) := by
  refine ⟨fun ⟨V, hUV⟩ ↦ ⟨?_, U.isOpen⟩, fun hU ↦ ⟨⟨(U : Set X)ᶜ, hU.isClosed.isOpen_compl⟩,
    IsCompl.of_eq (Opens.ext (Set.inter_compl_self _)) (Opens.ext (Set.union_compl_self _))⟩⟩
  have hdisj : (U : Set X) ∩ (V : Set X) = ∅ := by
    simpa only [Opens.coe_inf, Opens.coe_bot] using congrArg SetLike.coe hUV.inf_eq_bot
  have hcov : (U : Set X) ∪ (V : Set X) = Set.univ := by
    simpa only [Opens.coe_sup, Opens.coe_top] using congrArg SetLike.coe hUV.sup_eq_top
  exact isOpen_compl_iff.mp
    ((IsCompl.right_unique isCompl_compl (IsCompl.of_eq hdisj hcov)).symm ▸ V.isOpen)
variable (X) in
/-- Order isomorphism between `Order.ComplementedElements (Opens X)` and `Clopens X`. -/
def complementedElementsOrderIsoClopens : Order.ComplementedElements (Opens X) ≃o Clopens X :=
  ⟨⟨fun a ↦ ⟨((a : Opens X) : Set X), isComplemented_iff_isClopen.mp a.isComplemented⟩,
    fun K ↦ .ofIsComplemented ⟨(K : Set X), K.isOpen⟩ (isComplemented_iff_isClopen.mpr K.isClopen),
    fun _ ↦ Order.ComplementedElements.ext (Opens.ext rfl), fun _ ↦ Clopens.ext rfl⟩, Iff.rfl⟩
@[simp] lemma coe_complementedElementsOrderIsoClopens_apply
    (a : Order.ComplementedElements (Opens X)) :
    (complementedElementsOrderIsoClopens X a : Set X) = ((a : Opens X) : Set X) := rfl
@[simp] lemma coe_complementedElementsOrderIsoClopens_symm_apply (K : Clopens X) :
    (((complementedElementsOrderIsoClopens X).symm K : Opens X) : Set X) = (K : Set X) := rfl
/-- `TopologicalSpace.Opens X` is zero-dimensional iff `ZeroDimensionalSpace X`. -/
theorem isZeroDimensionalFrame_iff_zeroDimensionalSpace :
    Order.IsZeroDimensionalFrame (TopologicalSpace.Opens X) ↔ ZeroDimensionalSpace X := by
  rw [Order.isZeroDimensionalFrame_iff, zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine ⟨fun h ↦ TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ hs ↦ hs.isOpen) fun x U hxU hUo ↦ ?_,
    fun hbasis U ↦ le_antisymm ?_ (sSup_le fun _ hV ↦ hV.2)⟩
  · have hx : x ∈ sSup {V : TopologicalSpace.Opens X | IsComplemented V ∧ V ≤ ⟨U, hUo⟩} := by
      rw [← h ⟨U, hUo⟩]; exact hxU
    obtain ⟨V, ⟨hVc, hVU⟩, hxV⟩ := TopologicalSpace.Opens.mem_sSup.mp hx
    exact ⟨(V : Set X), isComplemented_iff_isClopen.mp hVc, hxV, hVU⟩
  · intro x hxU; obtain ⟨s, hs_clopen, hxs, hsU⟩ := hbasis.exists_subset_of_mem_open hxU U.isOpen
    exact TopologicalSpace.Opens.mem_sSup.mpr ⟨⟨s, hs_clopen.isOpen⟩,
      ⟨isComplemented_iff_isClopen.mpr hs_clopen, hsU⟩, hxs⟩
/-- For any zero-dimensional space `X`, `TopologicalSpace.Opens X` is a zero-dimensional frame. -/
instance instIsZeroDimensionalFrame [ZeroDimensionalSpace X] :
    Order.IsZeroDimensionalFrame (TopologicalSpace.Opens X) :=
  isZeroDimensionalFrame_iff_zeroDimensionalSpace.mpr inferInstance
/-- For any compact topological space `X`, `(⊤ : Opens X)` is a compact frame element. -/
theorem isCompactElement_top_of_compactSpace [CompactSpace X] :
    IsCompactElement (⊤ : TopologicalSpace.Opens X) := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]; intro S hS
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : S ↦ (U.1 : Set X))
    (fun U ↦ U.1.isOpen) fun x hx ↦ let ⟨U, hUS, hxU⟩ := TopologicalSpace.Opens.mem_sSup.mp (hS hx)
      Set.mem_iUnion.mpr ⟨⟨U, hUS⟩, hxU⟩
  classical
  refine ⟨t.image Subtype.val, ?_, fun x hx ↦ ?_⟩
  · intro U hU; obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU; exact V.2
  · obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact (Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hUt)) hxU
/-- For any compact zero-dimensional space `X`, `TopologicalSpace.Opens X` is ultraparacompact. -/
instance instIsUltraparacompactFrameOfCompact [CompactSpace X] [ZeroDimensionalSpace X] :
    Order.IsUltraparacompactFrame (TopologicalSpace.Opens X) :=
  Order.isUltraparacompactFrame_of_isCompactElement_top isCompactElement_top_of_compactSpace
end TopologicalSpace.Opens

/-! ### Boolean partitions and Grothendieck Boolean algebras -/
namespace Order
section GrothendieckBooleanTopologies
/-- A subset `P` of a bounded lattice `B` is a *Boolean partition* if `IsLUB P ⊤`, `P` is pairwise
disjoint, and `⊥ ∉ P`. -/
def IsBoolPartition {B : Type*} [Lattice B] [BoundedOrder B] (P : Set B) : Prop :=
  IsLUB P ⊤ ∧ P.Pairwise Disjoint ∧ ⊥ ∉ P
lemma isBoolPartition_def {B : Type*} [Lattice B] [BoundedOrder B] (P : Set B) :
    IsBoolPartition P = (IsLUB P ⊤ ∧ P.Pairwise Disjoint ∧ ⊥ ∉ P) := rfl
@[simp, grind =] lemma isBoolPartition_iff {B : Type*} [Lattice B] [BoundedOrder B] {P : Set B} :
    IsBoolPartition P ↔ IsLUB P ⊤ ∧ P.Pairwise Disjoint ∧ ⊥ ∉ P := Iff.rfl
/-- On a complete lattice `L`, `Order.IsBoolPartition` coincides with `Order.IsPartition`. -/
theorem isBoolPartition_iff_isPartition {L : Type*} [CompleteLattice L] {P : Set L} :
    IsBoolPartition P ↔ IsPartition P := by
  rw [isBoolPartition_iff, isPartition_iff, isExtendedPartition_iff]
  exact ⟨fun ⟨hlub, hd, hb⟩ ↦ ⟨⟨(isLUB_sSup P).unique hlub, hd⟩, hb⟩,
    fun ⟨⟨hsup, hd⟩, hb⟩ ↦ ⟨hsup ▸ isLUB_sSup P, hd, hb⟩⟩
/-- Order isomorphisms preserve `Order.IsBoolPartition`. -/
theorem IsBoolPartition.image_orderIso {B₁ B₂ : Type*} [Lattice B₁] [BoundedOrder B₁]
    [Lattice B₂] [BoundedOrder B₂] (e : B₁ ≃o B₂) {P : Set B₁} (hP : IsBoolPartition P) :
    IsBoolPartition (e '' P) := by
  refine ⟨⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩, ?_, ?_⟩
  · have htop : (⊤ : B₁) ≤ e.symm u := hP.1.2 fun a ha ↦
      e.le_symm_apply.mpr (hu (Set.mem_image_of_mem e ha))
    simpa only [map_top, e.apply_symm_apply] using e.monotone htop
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    rw [disjoint_iff, ← map_inf, (hP.2.1 ha hb fun h ↦ hne (congrArg e h)).eq_bot, map_bot]
  · rintro ⟨a, ha, habot⟩; exact hP.2.2 ((e.injective (habot.trans e.map_bot.symm)) ▸ ha)
private lemma isLUB_sdiff_singleton_bot {B : Type*} [PartialOrder B] [OrderBot B] {S : Set B}
    {a : B} : IsLUB (S \ {⊥}) a ↔ IsLUB S a := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x hx ↦ ?_, fun u hu ↦ h₂ fun x hx ↦ hu hx.1⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun x hx ↦ h₁ hx.1, fun u hu ↦ h₂ fun x hx ↦ ?_⟩⟩ <;>
  · by_cases hbot : x = ⊥; · subst hbot; exact bot_le
    · solve_by_elim
private lemma isLUB_image_inf_left {B : Type*} [HeytingAlgebra B] {S : Set B} {x : B}
    (hx : IsLUB S x) (a : B) : IsLUB ((fun s ↦ a ⊓ s) '' S) (a ⊓ x) := by
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact inf_le_inf_left a (hx.1 hs), fun u hu ↦ ?_⟩
  rw [inf_comm, ← le_himp_iff]
  exact hx.2 fun s hs ↦ le_himp_iff.mpr (inf_comm s a ▸ hu (Set.mem_image_of_mem _ hs))
private lemma le_of_forall_inf_le_of_isBoolPartition {B : Type*} [BooleanAlgebra B]
    {P : Set B} (hP : IsBoolPartition P) {a u : B} (h : ∀ p ∈ P, a ⊓ p ≤ u) : a ≤ u := by
  have hlub : IsLUB ((fun p ↦ a ⊓ p) '' P) a := by
    simpa only [inf_top_eq] using isLUB_image_inf_left hP.1 a
  exact hlub.2 (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)
/-- Partition composition $P ; Q := \{b \wedge c \mid b \in P,\, c \in Q_b\} \setminus \{\bot\}$. -/
def boolPartitionComp {B : Type*} [Lattice B] [OrderBot B] (P : Set B) (Q : B → Set B) : Set B :=
  (⋃ b ∈ P, (fun c ↦ b ⊓ c) '' Q b) \ {⊥}
lemma boolPartitionComp_def {B : Type*} [Lattice B] [OrderBot B] (P : Set B) (Q : B → Set B) :
    boolPartitionComp P Q = (⋃ b ∈ P, (fun c ↦ b ⊓ c) '' Q b) \ {⊥} := rfl
@[simp, grind =] lemma mem_boolPartitionComp {B : Type*} [Lattice B] [OrderBot B]
    {P : Set B} {Q : B → Set B} {x : B} :
    x ∈ boolPartitionComp P Q ↔ (∃ b ∈ P, ∃ c ∈ Q b, b ⊓ c = x) ∧ x ≠ ⊥ := by
  simp only [boolPartitionComp_def, Set.mem_sdiff, Set.mem_iUnion, Set.mem_image,
    Set.mem_singleton_iff, exists_prop]
/-- Composition of Boolean partitions in a Boolean algebra is a Boolean partition. -/
theorem IsBoolPartition.comp {B : Type*} [BooleanAlgebra B] {P : Set B} {Q : B → Set B}
    (hP : IsBoolPartition P) (hQ : ∀ b ∈ P, IsBoolPartition (Q b)) :
    IsBoolPartition (boolPartitionComp P Q) := by
  refine ⟨isLUB_sdiff_singleton_bot.mpr ⟨fun _ _ ↦ le_top, fun u hu ↦
    hP.1.2 fun b hb ↦ le_of_forall_inf_le_of_isBoolPartition (hQ b hb) fun c hc ↦
      hu (Set.mem_iUnion₂.mpr ⟨b, hb, Set.mem_image_of_mem _ hc⟩)⟩, ?_, fun h ↦ h.2 rfl⟩
  rintro x hx y hy hne
  obtain ⟨⟨b₁, hb₁, c₁, hc₁, rfl⟩, _⟩ := mem_boolPartitionComp.mp hx
  obtain ⟨⟨b₂, hb₂, c₂, hc₂, rfl⟩, _⟩ := mem_boolPartitionComp.mp hy
  by_cases hb : b₁ = b₂
  · subst hb
    exact ((hQ b₁ hb₁).2.1 hc₁ hc₂ fun hc ↦ hne (hc ▸ rfl)).mono inf_le_right inf_le_right
  · exact (hP.2.1 hb₁ hb₂ hb).mono inf_le_left inf_le_left
/-- Coarsening `P` along a surjection `f : P → I` with fiberwise suprema `g` gives a partition. -/
theorem IsBoolPartition.coarsening {B : Type*} [BooleanAlgebra B] {P : Set B}
    (hP : IsBoolPartition P) {I : Type*} {f : P → I} (hf : Function.Surjective f)
    {g : I → B} (hg : ∀ i : I, IsLUB (Subtype.val '' (f ⁻¹' {i})) (g i)) :
    IsBoolPartition (Set.range g) := by
  refine ⟨⟨fun _ _ ↦ le_top, fun u hu ↦ hP.1.2 fun p hp ↦
      ((hg (f ⟨p, hp⟩)).1 ⟨⟨p, hp⟩, rfl, rfl⟩).trans (hu ⟨f ⟨p, hp⟩, rfl⟩)⟩, ?_, ?_⟩
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    have hi : i₁ ≠ i₂ := fun h ↦ hne (h ▸ rfl)
    rw [disjoint_iff]; refine le_bot_iff.mp ((isLUB_image_inf_left (hg i₂) (g i₁)).2 ?_)
    rintro _ ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩; change g i₁ ⊓ x₂.1 ≤ ⊥; rw [inf_comm]
    refine (isLUB_image_inf_left (hg i₁) x₂.1).2 ?_
    rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩
    exact (hP.2.1 x₁.2 x₂.2 fun hval ↦
      hi (hx₁.symm.trans ((congrArg f (Subtype.ext hval)).trans hx₂))).symm.le_bot
  · rintro ⟨i, hgi⟩; obtain ⟨x, rfl⟩ := hf i
    exact hP.2.2 (le_bot_iff.mp (hgi ▸ (hg (f x)).1 ⟨x, rfl, rfl⟩) ▸ x.2)

/-- A *strongly zero-dimensional* (or *Grothendieck Boolean*) topology on a Boolean algebra `B`. -/
structure GrothendieckBoolTopology (B : Type u) [BooleanAlgebra B] where
  /-- Designated family of covering Boolean partitions of `B`. -/
  partitions : Set (Set B)
  /-- Every member of `partitions` is a Boolean partition of `B`. -/
  isBoolPartition_of_mem : ∀ ⦃P : Set B⦄, P ∈ partitions → IsBoolPartition P
  /-- Every finite Boolean partition of `B` belongs to `partitions`. -/
  finite_mem : ∀ ⦃P : Set B⦄, P.Finite → IsBoolPartition P → P ∈ partitions
  /-- `partitions` is closed under partition composition `P ; Q`. -/
  comp_mem : ∀ ⦃P : Set B⦄, P ∈ partitions → ∀ (Q : B → Set B),
    (∀ b ∈ P, Q b ∈ partitions) → boolPartitionComp P Q ∈ partitions
  /-- Surjective coarsenings of partitions in `partitions` have suprema in `B` and lie in
  `partitions`. -/
  coarsening_mem : ∀ ⦃P : Set B⦄, P ∈ partitions → ∀ ⦃I : Type u⦄ (f : P → I),
    Function.Surjective f →
    ∃ g : I → B, (∀ i : I, IsLUB (Subtype.val '' (f ⁻¹' {i})) (g i)) ∧ Set.range g ∈ partitions

namespace GrothendieckBoolTopology
variable {B : Type u} [BooleanAlgebra B]
instance instSetLike : SetLike (GrothendieckBoolTopology B) (Set B) :=
  ⟨partitions, fun 𝒢₁ 𝒢₂ h ↦ by cases 𝒢₁; cases 𝒢₂; congr⟩
@[ext] lemma ext {𝒢₁ 𝒢₂ : GrothendieckBoolTopology B} (h : ∀ P, P ∈ 𝒢₁ ↔ P ∈ 𝒢₂) : 𝒢₁ = 𝒢₂ :=
  SetLike.ext h
@[simp, grind =] lemma mem_partitions {𝒢 : GrothendieckBoolTopology B} {P : Set B} :
    P ∈ 𝒢.partitions ↔ P ∈ 𝒢 := Iff.rfl
/-- Every `P ∈ 𝒢` is a Boolean partition of `B`. -/
theorem isBoolPartition (𝒢 : GrothendieckBoolTopology B) {P : Set B} (hP : P ∈ 𝒢) :
    IsBoolPartition P := 𝒢.isBoolPartition_of_mem hP
theorem singleton_top_sdiff_bot_mem (𝒢 : GrothendieckBoolTopology B) : (({⊤} : Set B) \ {⊥}) ∈ 𝒢 :=
  𝒢.finite_mem (Set.finite_singleton ⊤).sdiff ⟨isLUB_sdiff_singleton_bot.mpr isLUB_singleton,
    (Set.pairwise_singleton ⊤ Disjoint).mono Set.sdiff_subset, fun h ↦ h.2 rfl⟩
theorem pair_compl_sdiff_bot_mem (𝒢 : GrothendieckBoolTopology B) (a : B) :
    (({a, aᶜ} : Set B) \ {⊥}) ∈ 𝒢 := by
  refine 𝒢.finite_mem ((Set.finite_singleton aᶜ).insert a).sdiff ⟨isLUB_sdiff_singleton_bot.mpr
    (by simpa only [sup_compl_eq_top] using (isLUB_pair (a := a) (b := aᶜ))),
    Set.Pairwise.mono Set.sdiff_subset ?_, fun h ↦ h.2 rfl⟩
  rintro x (rfl | hx) y (rfl | hy) hne
  · exact absurd rfl hne
  · rw [Set.mem_singleton_iff.mp hy]; exact disjoint_compl_right
  · rw [Set.mem_singleton_iff.mp hx]; exact disjoint_compl_left
  · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at hne; exact absurd rfl hne
variable (B) in
/-- Minimal Grothendieck Boolean topology `finitePartitions B` of all finite Boolean partitions. -/
def finitePartitions : GrothendieckBoolTopology B where
  partitions := {P : Set B | P.Finite ∧ IsBoolPartition P}
  isBoolPartition_of_mem _ hP := hP.2
  finite_mem _ hfin hP := ⟨hfin, hP⟩
  comp_mem _ hP _ hQ :=
    ⟨(hP.1.biUnion fun b hb ↦ (hQ b hb).1.image _).sdiff, hP.2.comp fun b hb ↦ (hQ b hb).2⟩
  coarsening_mem _ hP _ f hf := by
    classical
    have hsub : ∀ i, (Subtype.val '' (f ⁻¹' {i})).Finite := fun _ ↦
      hP.1.subset (by rintro _ ⟨x, _, rfl⟩; exact x.2)
    let g := fun i ↦ (hsub i).toFinset.sup id
    have hg : ∀ i, IsLUB (Subtype.val '' (f ⁻¹' {i})) (g i) := fun i ↦
      ⟨fun b hb ↦ Finset.le_sup (f := id) ((hsub i).mem_toFinset.mpr hb),
        fun u hu ↦ Finset.sup_le fun b hb ↦ hu ((hsub i).mem_toFinset.mp hb)⟩
    have hFin : Finite _ := hP.1.to_subtype
    exact ⟨g, hg, (hf.range_comp g).symm ▸ Set.finite_range (g ∘ f), hP.2.coarsening hf hg⟩
variable (B) in
lemma finitePartitions_def :
    (finitePartitions B : Set (Set B)) = {P : Set B | P.Finite ∧ IsBoolPartition P} := rfl
@[simp, grind =] lemma mem_finitePartitions {P : Set B} :
    P ∈ finitePartitions B ↔ P.Finite ∧ IsBoolPartition P := Iff.rfl
/-- Maximal Grothendieck Boolean topology `completePartitions B` on a `CompleteBooleanAlgebra B`. -/
def completePartitions (K : Type u) [CompleteBooleanAlgebra K] : GrothendieckBoolTopology K where
  partitions := {P : Set K | IsPartition P}
  isBoolPartition_of_mem _ hP := isBoolPartition_iff_isPartition.mpr hP
  finite_mem _ _ hP := isBoolPartition_iff_isPartition.mp hP
  comp_mem _ hP _ hQ := isBoolPartition_iff_isPartition.mp <|
    (isBoolPartition_iff_isPartition.mpr hP).comp fun b hb ↦
      isBoolPartition_iff_isPartition.mpr (hQ b hb)
  coarsening_mem _ hP _ f hf :=
    ⟨fun i ↦ sSup (Subtype.val '' (f ⁻¹' {i})), fun _ ↦ isLUB_sSup _,
      isBoolPartition_iff_isPartition.mp <|
        (isBoolPartition_iff_isPartition.mpr hP).coarsening hf fun _ ↦ isLUB_sSup _⟩
lemma completePartitions_def (K : Type u) [CompleteBooleanAlgebra K] :
    (completePartitions K : Set (Set K)) = {P : Set K | IsPartition P} := rfl
@[simp, grind =] lemma mem_completePartitions {K : Type u} [CompleteBooleanAlgebra K] {P : Set K} :
    P ∈ completePartitions K ↔ IsPartition P := Iff.rfl
end GrothendieckBoolTopology

namespace ComplementedElements
theorem isBoolPartition_of_isPartition_image {L : Type u} [Order.Frame L]
    {P : Set (ComplementedElements L)} (hP : IsPartition (val '' P)) : IsBoolPartition P :=
  ⟨⟨fun _ _ ↦ le_top, fun _ hu ↦ by
      rw [← coe_le_coe, coe_top, ← hP.1.1]; refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩; exact coe_le_coe.mpr (hu ha)⟩,
    fun _ ha _ hb hne ↦ disjoint_coe.mp
      (hP.1.2 (Set.mem_image_of_mem val ha) (Set.mem_image_of_mem val hb) (coe_injective.ne hne)),
    fun hbot ↦ hP.2 (coe_bot (L := L) ▸ Set.mem_image_of_mem val hbot)⟩
theorem pairwise_disjoint_image_val {L : Type u} [Order.Frame L]
    {P : Set (ComplementedElements L)} (hP : IsBoolPartition P) :
    (val '' P).Pairwise Disjoint ∧ (⊥ : L) ∉ val '' P :=
  ⟨by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact disjoint_coe.mpr (hP.2.1 ha hb fun hab ↦ hne (congrArg val hab)),
    by rintro ⟨a, ha, habot⟩; exact hP.2.2 ((coe_inj.mp (habot.trans coe_bot.symm)) ▸ ha)⟩
/-- Canonical Grothendieck Boolean topology on `Order.ComplementedElements L` for any frame `L`. -/
noncomputable def grothendieckTopology (L : Type u) [Order.Frame L] :
    GrothendieckBoolTopology (ComplementedElements L) where
  partitions := {P : Set (ComplementedElements L) | IsPartition (val '' P)}
  isBoolPartition_of_mem _ hP := isBoolPartition_of_isPartition_image hP
  finite_mem _ hfin hP := by
    obtain ⟨hdisj, hbot⟩ := pairwise_disjoint_image_val hP
    refine ⟨⟨top_unique ?_, hdisj⟩, hbot⟩; classical
    let s : Finset (ComplementedElements L) := hfin.toFinset
    have hs_top : s.sup id = ⊤ :=
      le_antisymm le_top (hP.1.2 fun a ha ↦ Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ha))
    rw [← (coe_finsetSup s id).symm.trans ((congrArg val hs_top).trans coe_top)]
    exact Finset.sup_le fun a ha ↦ le_sSup (Set.mem_image_of_mem val (hfin.mem_toFinset.mp ha))
  comp_mem {P} hP Q hQ := by
    obtain ⟨hdisj, hbot⟩ := pairwise_disjoint_image_val ((isBoolPartition_of_isPartition_image
      hP).comp fun b hb ↦ isBoolPartition_of_isPartition_image (hQ b hb))
    refine ⟨⟨top_unique ?_, hdisj⟩, hbot⟩; rw [← hP.1.1]; refine sSup_le ?_; rintro _ ⟨b, hbP, rfl⟩
    calc (b : L) = (b : L) ⊓ sSup (val '' Q b) := by rw [(hQ b hbP).1.1, inf_top_eq]
      _ = ⨆ x ∈ val '' Q b, ((b : L) ⊓ x) := inf_sSup_eq
      _ ≤ sSup (val '' boolPartitionComp P Q) := iSup₂_le <| by
          rintro _ ⟨c, hcQ, rfl⟩; by_cases hbc : b ⊓ c = ⊥
          · rw [(coe_inf b c).symm.trans ((congrArg val hbc).trans coe_bot)]; exact bot_le
          · exact le_sSup (Set.mem_image_of_mem val
              (mem_boolPartitionComp.mpr ⟨⟨b, hbP, c, hcQ, rfl⟩, hbc⟩))
  coarsening_mem {P} hP {I} f hf := by
    let S : I → Set L := fun i ↦ val '' (Subtype.val '' (f ⁻¹' {i}))
    have hS_sub : ∀ i, S i ⊆ val '' P := fun _ ↦ by
      rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact Set.mem_image_of_mem val x.2
    let g : I → ComplementedElements L := fun i ↦
      ofIsComplemented (sSup (S i)) ⟨_, hP.1.isCompl_sSup_sdiff (hS_sub i)⟩
    have hg : ∀ i, IsLUB (Subtype.val '' (f ⁻¹' {i})) (g i) := fun _ ↦
      ⟨fun _ ha ↦ coe_le_coe.mp (le_sSup (Set.mem_image_of_mem val ha)),
        fun _ hu ↦ coe_le_coe.mp (sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact coe_le_coe.mpr (hu ha)))⟩
    obtain ⟨hdisj, hbot⟩ :=
      pairwise_disjoint_image_val ((isBoolPartition_of_isPartition_image hP).coarsening hf hg)
    refine ⟨g, hg, ⟨⟨top_unique ?_, hdisj⟩, hbot⟩⟩
    rw [← hP.1.1]; refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩
    have hsub_mem : a ∈ Subtype.val '' (f ⁻¹' {f ⟨a, ha⟩}) := ⟨⟨a, ha⟩, rfl, rfl⟩
    exact (le_sSup (Set.mem_image_of_mem val hsub_mem)).trans
      (le_sSup (Set.mem_image_of_mem val (Set.mem_range_self (f ⟨a, ha⟩))))
lemma grothendieckTopology_def (L : Type u) [Order.Frame L] :
    (grothendieckTopology L : Set (Set (ComplementedElements L))) = {P | IsPartition (val '' P)} :=
  rfl
@[simp, grind =] lemma mem_grothendieckTopology {L : Type u} [Order.Frame L]
    {P : Set (ComplementedElements L)} :
    P ∈ grothendieckTopology L ↔ IsPartition (val '' P) := Iff.rfl
/-- Whenever `(⊤ : L)` is compact, `grothendieckTopology L = finitePartitions _`. -/
theorem grothendieckTopology_eq_finitePartitions_of_isCompactElement_top {L : Type u}
    [Order.Frame L] (htop : IsCompactElement (⊤ : L)) :
    grothendieckTopology L = GrothendieckBoolTopology.finitePartitions (ComplementedElements L) :=
  GrothendieckBoolTopology.ext fun _ ↦
    ⟨fun hP ↦ ⟨((mem_grothendieckTopology.mp hP).finite_of_isCompactElement_top
          htop).of_finite_image coe_injective.injOn, (grothendieckTopology L).isBoolPartition hP⟩,
      fun ⟨hfin, hP⟩ ↦ (grothendieckTopology L).finite_mem hfin hP⟩
end ComplementedElements

/-! ### Morphisms and category of Grothendieck Boolean algebras -/

/-- Bounded lattice homomorphism `B₁ → B₂` mapping every `P ∈ 𝒢₁` to `(f '' P) \ {⊥} ∈ 𝒢₂`. -/
structure GrothendieckBoolHom {B₁ : Type u} {B₂ : Type v} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (𝒢₁ : GrothendieckBoolTopology B₁) (𝒢₂ : GrothendieckBoolTopology B₂) where
  /-- Underlying bounded lattice homomorphism `B₁ → B₂`. -/
  toBoundedLatticeHom : BoundedLatticeHom B₁ B₂
  /-- Every partition in `𝒢₁` pushes forward (after removing `⊥`) to a partition in `𝒢₂`. -/
  map_partition_mem' : ∀ ⦃P : Set B₁⦄, P ∈ 𝒢₁ → (⇑toBoundedLatticeHom '' P) \ {⊥} ∈ 𝒢₂

namespace GrothendieckBoolHom
variable {B₁ : Type u} {B₂ : Type v} {B₃ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
  [BooleanAlgebra B₃] {𝒢₁ : GrothendieckBoolTopology B₁} {𝒢₂ : GrothendieckBoolTopology B₂}
  {𝒢₃ : GrothendieckBoolTopology B₃}
/-- `FunLike` instance for `Order.GrothendieckBoolHom`. -/
instance instFunLike : FunLike (GrothendieckBoolHom 𝒢₁ 𝒢₂) B₁ B₂ where
  coe f := ⇑f.toBoundedLatticeHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `BoundedLatticeHomClass` instance for `Order.GrothendieckBoolHom`. -/
instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (GrothendieckBoolHom 𝒢₁ 𝒢₂) B₁ B₂ where
  map_sup f := map_sup f.toBoundedLatticeHom
  map_inf f := map_inf f.toBoundedLatticeHom
  map_top f := map_top f.toBoundedLatticeHom
  map_bot f := map_bot f.toBoundedLatticeHom
@[ext] lemma ext {f g : GrothendieckBoolHom 𝒢₁ 𝒢₂} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
@[simp] lemma coe_toBoundedLatticeHom (f : GrothendieckBoolHom 𝒢₁ 𝒢₂) :
    ⇑f.toBoundedLatticeHom = ⇑f := rfl
/-- Pushforward of any partition `P ∈ 𝒢₁` along `f` (with `⊥` removed) belongs to `𝒢₂`. -/
theorem map_partition_mem (f : GrothendieckBoolHom 𝒢₁ 𝒢₂) {P : Set B₁} (hP : P ∈ 𝒢₁) :
    (f '' P) \ {⊥} ∈ 𝒢₂ := f.map_partition_mem' hP
/-- Identity morphism of a Grothendieck Boolean algebra. -/
def id (𝒢 : GrothendieckBoolTopology B₁) : GrothendieckBoolHom 𝒢 𝒢 :=
  ⟨BoundedLatticeHom.id B₁, fun {P} hP ↦ by
    have hEq : ((⇑(BoundedLatticeHom.id B₁) '' P) \ {⊥} : Set B₁) = P := by
      rw [BoundedLatticeHom.coe_id, Set.image_id, sdiff_eq_left]
      exact Set.disjoint_singleton_right.mpr (𝒢.isBoolPartition hP).2.2
    rw [hEq]; exact hP⟩
@[simp] lemma id_apply (𝒢 : GrothendieckBoolTopology B₁) (a : B₁) : id 𝒢 a = a := rfl
/-- Composition of Grothendieck Boolean algebra morphisms. -/
def comp (g : GrothendieckBoolHom 𝒢₂ 𝒢₃) (f : GrothendieckBoolHom 𝒢₁ 𝒢₂) :
    GrothendieckBoolHom 𝒢₁ 𝒢₃ :=
  ⟨g.toBoundedLatticeHom.comp f.toBoundedLatticeHom, fun {P} hP ↦ by
    have hEq : ((⇑(g.toBoundedLatticeHom.comp f.toBoundedLatticeHom) '' P) \ {⊥} : Set B₃) =
        (g '' ((f '' P) \ {⊥})) \ {⊥} := by
      ext c; simp only [BoundedLatticeHom.coe_comp, coe_toBoundedLatticeHom, Set.mem_sdiff,
        Set.mem_image, Set.mem_singleton_iff, Function.comp_apply]
      exact ⟨fun ⟨⟨a, ha, hac⟩, hc⟩ ↦
          ⟨⟨f a, ⟨⟨a, ha, rfl⟩, fun hfa ↦ hc (hac ▸ by rw [hfa, map_bot])⟩, hac⟩, hc⟩,
        fun ⟨⟨_, ⟨⟨a, ha, rfl⟩, _⟩, hac⟩, hc⟩ ↦ ⟨⟨a, ha, hac⟩, hc⟩⟩
    rw [hEq]; exact g.map_partition_mem (f.map_partition_mem hP)⟩
@[simp] lemma comp_apply (g : GrothendieckBoolHom 𝒢₂ 𝒢₃) (f : GrothendieckBoolHom 𝒢₁ 𝒢₂) (a : B₁) :
    comp g f a = g (f a) := rfl
/-- Every `FrameHom L₁ L₂` induces a `GrothendieckBoolHom` on `ComplementedElements`. -/
noncomputable def ofFrameHom {L₁ : Type u} {L₂ : Type v} [Order.Frame L₁] [Order.Frame L₂]
    (φ : FrameHom L₁ L₂) :
    GrothendieckBoolHom (ComplementedElements.grothendieckTopology L₁)
      (ComplementedElements.grothendieckTopology L₂) :=
  ⟨ComplementedElements.map φ, fun {P} hP ↦ by
    rw [ComplementedElements.mem_grothendieckTopology] at hP ⊢
    have hdisj : ((⇑(ComplementedElements.map φ) '' P) \ {⊥}).Pairwise Disjoint := by
      rintro _ ⟨⟨a, ha, rfl⟩, _⟩ _ ⟨⟨b, hb, rfl⟩, _⟩ hne
      have hd : Disjoint a b := ComplementedElements.disjoint_coe.mp
        (hP.1.2 (Set.mem_image_of_mem ComplementedElements.val ha)
          (Set.mem_image_of_mem ComplementedElements.val hb)
          (ComplementedElements.coe_injective.ne fun h ↦ hne (congrArg _ h)))
      rw [disjoint_iff, ← map_inf, hd.eq_bot, map_bot]
    refine ⟨⟨?_, ?_⟩, fun ⟨a, ha, habot⟩ ↦
      ha.2 (ComplementedElements.coe_inj.mp (habot.trans ComplementedElements.coe_bot.symm))⟩
    · have himg : ComplementedElements.val '' ((⇑(ComplementedElements.map φ) '' P) \ {⊥}) =
          (φ '' (ComplementedElements.val '' P)) \ {⊥} := Set.Subset.antisymm
        (by rintro _ ⟨b, ⟨⟨a, ha, rfl⟩, hbne⟩, rfl⟩
            exact ⟨Set.mem_image_of_mem φ (Set.mem_image_of_mem ComplementedElements.val ha),
              fun hy ↦ hbne (ComplementedElements.coe_inj.mp
                (hy.trans ComplementedElements.coe_bot.symm))⟩)
        (by rintro _ ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, hy⟩
            refine ⟨ComplementedElements.map φ a, ⟨Set.mem_image_of_mem _ ha, fun hb ↦ hy ?_⟩, rfl⟩
            rw [← ComplementedElements.coe_map_apply, Set.mem_singleton_iff.mp hb,
              ComplementedElements.coe_bot]; rfl)
      rw [himg, sSup_sdiff_singleton_bot, ← map_sSup, hP.1.1, map_top]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact ComplementedElements.disjoint_coe.mpr (hdisj ha hb fun hab ↦ hne (congrArg _ hab))⟩
@[simp, grind =] lemma coe_ofFrameHom_apply {L₁ : Type u} {L₂ : Type v}
    [Order.Frame L₁] [Order.Frame L₂] (φ : FrameHom L₁ L₂) (a : ComplementedElements L₁) :
    ((ofFrameHom φ a : ComplementedElements L₂) : L₂) = φ (a : L₁) := rfl
end GrothendieckBoolHom
end GrothendieckBooleanTopologies
end Order

/-- Bundled Grothendieck Boolean algebra $B_{\mathcal{J}}$, forming `GrothendieckBoolAlg.{u}`. -/
structure GrothendieckBoolAlg where
  /-- Construct a bundled Grothendieck Boolean algebra. -/
  of ::
  /-- Underlying Boolean algebra carrier. -/
  carrier : Type u
  /-- Boolean algebra structure on `carrier`. -/
  [str : BooleanAlgebra carrier]
  /-- Strongly zero-dimensional topology on `carrier`. -/
  topology : Order.GrothendieckBoolTopology carrier
attribute [instance] GrothendieckBoolAlg.str

namespace GrothendieckBoolAlg
/-- Coercion of a `GrothendieckBoolAlg` object to its underlying type. -/
instance instCoeSort : CoeSort GrothendieckBoolAlg.{u} (Type u) := ⟨carrier⟩
/-- Morphism wrapper in `GrothendieckBoolAlg.{u}`. -/
@[ext] structure Hom (X Y : GrothendieckBoolAlg.{u}) where
  /-- Construct a morphism from an `Order.GrothendieckBoolHom`. -/
  ofHom ::
  /-- Underlying `Order.GrothendieckBoolHom`. -/
  hom : Order.GrothendieckBoolHom X.topology Y.topology
/-- Category structure on `GrothendieckBoolAlg.{u}`. -/
instance instCategory : Category GrothendieckBoolAlg.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨.id X.topology⟩, comp := fun f g ↦ ⟨.comp g.hom f.hom⟩ }
@[ext] lemma hom_ext {X Y : GrothendieckBoolAlg.{u}} {f g : X ⟶ Y}
    (h : ∀ a : X, f.hom a = g.hom a) : f = g := Hom.ext (Order.GrothendieckBoolHom.ext h)
@[simp] lemma hom_id (X : GrothendieckBoolAlg.{u}) :
    (𝟙 X : X ⟶ X).hom = Order.GrothendieckBoolHom.id X.topology := rfl
@[simp] lemma hom_comp {X Y Z : GrothendieckBoolAlg.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = Order.GrothendieckBoolHom.comp g.hom f.hom := rfl
/-- Default `PUnit` inhabitant of `GrothendieckBoolAlg.{u}`. -/
instance instInhabited : Inhabited GrothendieckBoolAlg.{u} :=
  ⟨of PUnit (Order.GrothendieckBoolTopology.finitePartitions PUnit)⟩
/-- Forgetful functor `GrothendieckBoolAlg.{u} ⥤ BoolAlg.{u}` forgetting the partition topology. -/
def forgetToBoolAlg : GrothendieckBoolAlg.{u} ⥤ BoolAlg.{u} :=
  { obj := fun X ↦ BoolAlg.of X, map := fun f ↦ BoolAlg.ofHom f.hom.toBoundedLatticeHom }
private lemma image_orderIso_sdiff_bot {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) {P : Set A} (h0 : ⊥ ∉ P) : (⇑(e : BoundedLatticeHom A B) '' P) \ {⊥} = e '' P := by
  change (e '' P) \ {⊥} = e '' P; rw [sdiff_eq_left, Set.disjoint_singleton_right]
  rintro ⟨a, ha, hbot⟩; exact h0 ((e.injective (hbot.trans e.map_bot.symm)) ▸ ha)
/-- Construct an isomorphism in `GrothendieckBoolAlg.{u}` from a topology-preserving `OrderIso`. -/
def Iso.ofOrderIso {X Y : GrothendieckBoolAlg.{u}} (e : X ≃o Y)
    (he : ∀ P : Set X, P ∈ X.topology ↔ e '' P ∈ Y.topology) : X ≅ Y :=
  { hom := ⟨⟨(e : BoundedLatticeHom X Y), fun {P} hP ↦ by
      rw [image_orderIso_sdiff_bot e (X.topology.isBoolPartition hP).2.2]; exact (he P).mp hP⟩⟩
    inv := ⟨⟨(e.symm : BoundedLatticeHom Y X), fun {Q} hQ ↦ by
      rw [image_orderIso_sdiff_bot e.symm (Y.topology.isBoolPartition hQ).2.2, he]
      have himg : e '' (e.symm '' Q) = Q := by rw [Set.image_image]; simp
      rw [himg]; exact hQ⟩⟩
    hom_inv_id := by ext a; exact e.symm_apply_apply a
    inv_hom_id := by ext b; exact e.apply_symm_apply b }
end GrothendieckBoolAlg
/-! ### Site representation and categorical duality for ultraparacompact locales -/
namespace Order
private lemma JIdeal.exists_cover_top_of_sSup_eq_top {H : Type*} [SemilatticeInf H] [OrderTop H]
    {j : InfSiteTopology H} {𝒮 : Set (JIdeal j)} (h𝒮 : sSup 𝒮 = ⊤) :
    ∃ C ∈ j.covers ⊤, C ⊆ ⋃ U ∈ 𝒮, (U : Set H) := by
  have hlow : IsLowerSet (⋃ U ∈ 𝒮, (U : Set H)) := isLowerSet_iUnion₂ fun U _ ↦ U.isJIdeal.1
  have htop_mem : (⊤ : H) ∈ JIdeal.closure j (⋃ U ∈ 𝒮, (U : Set H)) := by
    rw [← JIdeal.sSup_eq_closure_biUnion, h𝒮]; exact JIdeal.mem_top ⊤
  change (⊤ : H) ∈ (JIdeal.closure j (⋃ U ∈ 𝒮, (U : Set H)) : Set H) at htop_mem
  rwa [← JIdeal.oneStepCover_eq_closure hlow,
    JIdeal.mem_oneStepCover_iff_exists_cover_of_isLowerSet hlow] at htop_mem

/-- Two `FrameHom`s out of `Order.JIdeal j` are equal iff they agree on `principal j a`. -/
theorem JIdeal.frameHom_ext {H L : Type*} [SemilatticeInf H] [OrderTop H]
    {j : InfSiteTopology H} [Order.Frame L] {φ₁ φ₂ : FrameHom (JIdeal j) L}
    (h : ∀ a : H, φ₁ (JIdeal.principal j a) = φ₂ (JIdeal.principal j a)) : φ₁ = φ₂ := by
  ext U; conv_lhs => rw [← JIdeal.sSup_principal_eq U]
  conv_rhs => rw [← JIdeal.sSup_principal_eq U]
  simp only [map_iSup, h]

namespace GrothendieckBoolTopology
variable {B : Type u} [BooleanAlgebra B] (𝒢 : GrothendieckBoolTopology B)
/-- Subcanonical poset site `Order.InfSiteTopology B` induced by `𝒢`. -/
def toInfSiteTopology : InfSiteTopology B where
  covers a := {C : Set B |
    (∀ c ∈ C, c ≤ a) ∧ ∃ P ∈ 𝒢, ∀ p ∈ P, a ⊓ p ≠ ⊥ → ∃ c ∈ C, a ⊓ p ≤ c}
  le_of_mem_cover _ _ hC _ hc := hC.1 _ hc
  singleton_mem_covers a := ⟨fun _ hc ↦ (Set.mem_singleton_iff.mp hc).le,
    ({⊤} : Set B) \ {⊥}, 𝒢.singleton_top_sdiff_bot_mem, fun p hp _ ↦
      ⟨a, Set.mem_singleton a, by rw [Set.mem_singleton_iff.mp hp.1, inf_top_eq]⟩⟩
  biUnion_mem_covers {a C D} hC hD := by
    refine ⟨fun _ hd ↦ let ⟨c, hcC, hdc⟩ := Set.mem_iUnion₂.mp hd
      ((hD c hcC).1 _ hdc).trans (hC.1 c hcC), ?_⟩
    obtain ⟨P, hP, hPC⟩ := hC.2; classical
    let R : B → Set B := fun p ↦ if hp : p ∈ P ∧ a ⊓ p ≠ ⊥ then
      ((hD (hPC p hp.1 hp.2).choose (hPC p hp.1 hp.2).choose_spec.1).2).choose else P
    have hR_mem : ∀ p ∈ P, R p ∈ 𝒢 := fun p hp ↦ by
      by_cases hne : a ⊓ p ≠ ⊥
      · dsimp only [R]; rw [dite_eq_left_of_eq_true (eq_true ⟨hp, hne⟩)]
        exact ((hD (hPC p hp hne).choose (hPC p hp hne).choose_spec.1).2).choose_spec.1
      · dsimp only [R]; rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hne h.2)]; exact hP
    refine ⟨boolPartitionComp P R, 𝒢.comp_mem hP R hR_mem, fun q hq haq ↦ ?_⟩
    obtain ⟨⟨p, hp, r, hr, rfl⟩, _⟩ := mem_boolPartitionComp.mp hq
    have hap : a ⊓ p ≠ ⊥ := fun hbot ↦ haq (by rw [← inf_assoc, hbot, bot_inf_eq])
    let c := (hPC p hp hap).choose
    have hcC : c ∈ C := (hPC p hp hap).choose_spec.1
    have hapc : a ⊓ p ≤ c := (hPC p hp hap).choose_spec.2
    have hr' : r ∈ ((hD c hcC).2).choose := by
      dsimp only [R] at hr; rwa [dite_eq_left_of_eq_true (eq_true ⟨hp, hap⟩)] at hr
    have hcr_ne : c ⊓ r ≠ ⊥ := fun hbot ↦ haq <| le_bot_iff.mp <|
      (inf_assoc a p r).symm.le.trans ((inf_le_inf_right r hapc).trans hbot.le)
    obtain ⟨d, hdD, hcrd⟩ := ((hD c hcC).2).choose_spec.2 r hr' hcr_ne
    exact ⟨d, Set.mem_iUnion₂.mpr ⟨c, hcC, hdD⟩,
      (inf_assoc a p r).symm.le.trans ((inf_le_inf_right r hapc).trans hcrd)⟩
  image_inf_mem_covers {a b C} hC := by
    obtain ⟨hC_le, P, hP, hPC⟩ := hC
    refine ⟨by rintro _ ⟨c, hc, rfl⟩; exact inf_le_inf_right b (hC_le c hc), P, hP,
      fun p hp habp ↦ ?_⟩
    obtain ⟨c, hcC, hapc⟩ := hPC p hp fun hbot ↦ habp <|
      (by ac_rfl : (a ⊓ b) ⊓ p = (a ⊓ p) ⊓ b).trans (by rw [hbot, bot_inf_eq])
    exact ⟨c ⊓ b, ⟨c, hcC, rfl⟩, (by ac_rfl : (a ⊓ b) ⊓ p = (a ⊓ p) ⊓ b).le.trans
      (inf_le_inf_right b hapc)⟩
lemma toInfSiteTopology_covers_def (a : B) :
    𝒢.toInfSiteTopology.covers a =
      {C : Set B | (∀ c ∈ C, c ≤ a) ∧ ∃ P ∈ 𝒢, ∀ p ∈ P, a ⊓ p ≠ ⊥ → ∃ c ∈ C, a ⊓ p ≤ c} := rfl
@[simp, grind =] lemma mem_toInfSiteTopology_covers {a : B} {C : Set B} :
    C ∈ 𝒢.toInfSiteTopology.covers a ↔
      (∀ c ∈ C, c ≤ a) ∧ ∃ P ∈ 𝒢, ∀ p ∈ P, a ⊓ p ≠ ⊥ → ∃ c ∈ C, a ⊓ p ≤ c := Iff.rfl
/-- Every Grothendieck Boolean site `𝒢.toInfSiteTopology` is subcanonical. -/
theorem isSubcanonical_toInfSiteTopology : 𝒢.toInfSiteTopology.IsSubcanonical := by
  rintro a C ⟨hC_le, P, hP, hPC⟩
  refine ⟨hC_le, fun u hu ↦ le_of_forall_inf_le_of_isBoolPartition (𝒢.isBoolPartition hP)
    fun p hp ↦ ?_⟩
  by_cases hap : a ⊓ p = ⊥; · rw [hap]; exact bot_le
  · obtain ⟨c, hcC, hapc⟩ := hPC p hp hap; exact hapc.trans (hu hcC)
@[simp] theorem coe_principal_toInfSiteTopology (a : B) :
    (JIdeal.principal 𝒢.toInfSiteTopology a : Set B) = Set.Iic a :=
  InfSiteTopology.isSubcanonical_iff_principal_eq_Iic.mp 𝒢.isSubcanonical_toInfSiteTopology a
/-- Representable `j`-ideals reflect and preserve order on `𝒢.toInfSiteTopology`. -/
@[grind =] theorem principal_toInfSiteTopology_le_iff {a b : B} :
    JIdeal.principal 𝒢.toInfSiteTopology a ≤ JIdeal.principal 𝒢.toInfSiteTopology b ↔ a ≤ b :=
  InfSiteTopology.isSubcanonical_iff_principal_le_iff.mp 𝒢.isSubcanonical_toInfSiteTopology a b
lemma principal_toInfSiteTopology_injective :
    Function.Injective (JIdeal.principal 𝒢.toInfSiteTopology) :=
  fun _ _ h ↦ le_antisymm (𝒢.principal_toInfSiteTopology_le_iff.mp h.le)
    (𝒢.principal_toInfSiteTopology_le_iff.mp h.ge)
@[simp] theorem principal_toInfSiteTopology_bot :
    JIdeal.principal 𝒢.toInfSiteTopology (⊥ : B) = ⊥ :=
  le_bot_iff.mp (JIdeal.principal_le_iff.mpr (JIdeal.mem_bot_iff.mpr
    ⟨fun _ h ↦ False.elim h, ({⊤} : Set B) \ {⊥}, 𝒢.singleton_top_sdiff_bot_mem,
      fun p _ hne ↦ False.elim (hne (bot_inf_eq p))⟩))
/-- The bottom `j`-ideal of `𝒢.toInfSiteTopology` has carrier `{⊥}`. -/
theorem coe_bot_jIdeal_toInfSiteTopology :
    ((⊥ : JIdeal 𝒢.toInfSiteTopology) : Set B) = {⊥} := by
  rw [← 𝒢.principal_toInfSiteTopology_bot, 𝒢.coe_principal_toInfSiteTopology]; ext; exact le_bot_iff
theorem mem_covers_top_of_mem {P : Set B} (hP : P ∈ 𝒢) : P ∈ 𝒢.toInfSiteTopology.covers ⊤ :=
  ⟨fun _ _ ↦ le_top, P, hP, fun p hp _ ↦ ⟨p, hp, inf_le_right⟩⟩
theorem image_inf_mem_covers_toInfSiteTopology {P : Set B} (hP : P ∈ 𝒢) (a : B) :
    (fun p ↦ a ⊓ p) '' P ∈ 𝒢.toInfSiteTopology.covers a :=
  ⟨by rintro _ ⟨p, _, rfl⟩; exact inf_le_left, P, hP, fun p hp _ ↦ ⟨a ⊓ p, ⟨p, hp, rfl⟩, le_rfl⟩⟩
theorem subset_mem_covers_of_isLUB {P S : Set B} (hP : P ∈ 𝒢) (hSP : S ⊆ P) {s : B}
    (hs : IsLUB S s) : S ∈ 𝒢.toInfSiteTopology.covers s := by
  refine ⟨fun _ hx ↦ hs.1 hx, P, hP, fun p hp hsp ↦ ⟨p, ?_, inf_le_right⟩⟩
  by_contra hpnot
  exact hsp (inf_comm s p ▸ le_bot_iff.mp ((isLUB_image_inf_left hs p).2 <| by
    rintro _ ⟨x, hxS, rfl⟩
    exact ((𝒢.isBoolPartition hP).2.1 hp (hSP hxS) fun hpx ↦ hpnot (hpx ▸ hxS)).le_bot))
/-- Every representable `JIdeal.principal 𝒢.toInfSiteTopology a` is complemented. -/
theorem isComplemented_principal (a : B) :
    IsComplemented (JIdeal.principal 𝒢.toInfSiteTopology a) := by
  refine ⟨JIdeal.principal 𝒢.toInfSiteTopology aᶜ, IsCompl.of_eq
    (by rw [← JIdeal.principal_inf, inf_compl_eq_bot, 𝒢.principal_toInfSiteTopology_bot])
    (top_unique ?_)⟩
  rw [← JIdeal.principal_top (j := 𝒢.toInfSiteTopology),
    ← JIdeal.sSup_principal_cover (𝒢.mem_covers_top_of_mem (𝒢.pair_compl_sdiff_bot_mem a))]
  refine iSup₂_le fun c hc ↦ ?_
  rcases hc.1 with rfl | hca; · exact le_sup_left
  · rw [Set.mem_singleton_iff.mp hca]; exact le_sup_right
/-- Every complemented `j`-ideal in `JIdeal 𝒢.toInfSiteTopology` is `principal a`. -/
theorem exists_principal_of_isComplemented {U : JIdeal 𝒢.toInfSiteTopology}
    (hU : IsComplemented U) : ∃ a : B, U = JIdeal.principal 𝒢.toInfSiteTopology a := by
  obtain ⟨V, hUV⟩ := hU; let j := 𝒢.toInfSiteTopology
  obtain ⟨C, ⟨_, P, hP, hPC⟩, hCUV⟩ := JIdeal.exists_cover_top_of_sSup_eq_top
    (𝒮 := ({U, V} : Set (JIdeal j))) (by rw [sSup_pair, hUV.sup_eq_top])
  have hP_UV : ∀ p ∈ P, p ∈ U ∨ p ∈ V := fun p hp ↦ by
    obtain ⟨c, hcC, hpc⟩ := hPC p hp
      (by rw [top_inf_eq]; exact fun hbot ↦ (𝒢.isBoolPartition hP).2.2 (hbot ▸ hp))
    rw [top_inf_eq] at hpc; obtain ⟨W, hW, hcW⟩ := Set.mem_iUnion₂.mp (hCUV hcC)
    rcases Set.mem_insert_iff.mp hW with hWU | hWV
    · rw [hWU] at hcW; exact Or.inl (U.lower hpc hcW)
    · rw [Set.mem_singleton_iff.mp hWV] at hcW; exact Or.inr (V.lower hpc hcW)
  have hUV_bot : ∀ x : B, x ∈ U → x ∈ V → x = ⊥ := fun x hxU hxV ↦
    Set.mem_singleton_iff.mp (𝒢.coe_bot_jIdeal_toInfSiteTopology ▸
      (hUV.inf_eq_bot ▸ (⟨hxU, hxV⟩ : x ∈ (U ⊓ V : JIdeal j))))
  let P_U : Set B := {p ∈ P | p ∈ U}; let P_V : Set B := {p ∈ P | p ∈ V}
  rcases P_U.eq_empty_or_nonempty with hPU_emp | ⟨p₁, hp₁⟩
  · refine ⟨⊥, le_antisymm (fun x hxU ↦ ?_) (𝒢.principal_toInfSiteTopology_bot ▸ bot_le)⟩
    rw [𝒢.coe_principal_toInfSiteTopology, Set.mem_Iic]
    refine le_of_forall_inf_le_of_isBoolPartition (𝒢.isBoolPartition hP) fun p hp ↦ ?_
    have hpV : p ∈ V := (hP_UV p hp).resolve_left fun hpU ↦ Set.notMem_empty p (hPU_emp ▸ ⟨hp, hpU⟩)
    exact (hUV_bot (x ⊓ p) (U.lower inf_le_left hxU) (V.lower inf_le_right hpV)).le
  · rcases P_V.eq_empty_or_nonempty with hPV_emp | ⟨p₂, hp₂⟩
    · refine ⟨⊤, JIdeal.principal_top (j := j) ▸ JIdeal.eq_top_iff_top_mem.mpr ?_⟩
      exact U.mem_of_cover (𝒢.mem_covers_top_of_mem hP) fun p hp ↦
        (hP_UV p hp).resolve_right fun hpV ↦ Set.notMem_empty p (hPV_emp ▸ ⟨hp, hpV⟩)
    · classical
      let f : P → ULift.{u} Bool := fun x ↦ ULift.up (decide (x.1 ∈ U))
      have hf : Function.Surjective f := by
        rintro ⟨false | true⟩
        · exact ⟨⟨p₂, hp₂.1⟩, by
            have hn : p₂ ∉ U := fun h ↦ (𝒢.isBoolPartition hP).2.2 ((hUV_bot p₂ h hp₂.2) ▸ hp₂.1)
            simp [f, hn]⟩
        · exact ⟨⟨p₁, hp₁.1⟩, by simp [f, hp₁.2]⟩
      obtain ⟨g, hg, _⟩ := 𝒢.coarsening_mem hP f hf; let a : B := g (ULift.up true)
      have hfib : Subtype.val '' (f ⁻¹' {ULift.up true}) = P_U := by
        ext p; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, f,
          ULift.up.injEq, decide_eq_true_eq, P_U, Set.mem_ofPred_eq]
        exact ⟨fun ⟨x, hxU, hxp⟩ ↦ ⟨hxp ▸ x.2, hxp ▸ hxU⟩, fun ⟨hpP, hpU⟩ ↦ ⟨⟨p, hpP⟩, hpU, rfl⟩⟩
      have hlub_a : IsLUB P_U a := hfib ▸ hg (ULift.up true)
      refine ⟨a, le_antisymm (fun x hxU ↦ ?_) ?_⟩
      · rw [𝒢.coe_principal_toInfSiteTopology, Set.mem_Iic]
        refine le_of_forall_inf_le_of_isBoolPartition (𝒢.isBoolPartition hP) fun p hp ↦ ?_
        rcases hP_UV p hp with hpU | hpV; · exact inf_le_right.trans (hlub_a.1 ⟨hp, hpU⟩)
        · rw [hUV_bot (x ⊓ p) (U.lower inf_le_left hxU) (V.lower inf_le_right hpV)]; exact bot_le
      · exact JIdeal.principal_le_iff.mpr <| U.mem_of_cover
          (𝒢.subset_mem_covers_of_isLUB hP (fun _ (h : _ ∈ P_U) ↦ h.1) hlub_a)
          fun _ (h : _ ∈ P_U) ↦ h.2
/-- Canonical order isomorphism `B ≃o ComplementedElements (JIdeal 𝒢.toInfSiteTopology)`. -/
noncomputable def principalOrderIsoComplemented :
    B ≃o ComplementedElements (JIdeal 𝒢.toInfSiteTopology) :=
  ⟨Equiv.ofBijective
    (fun a ↦ .ofIsComplemented (JIdeal.principal 𝒢.toInfSiteTopology a)
      (𝒢.isComplemented_principal a))
    ⟨fun _ _ h ↦ 𝒢.principal_toInfSiteTopology_injective (congrArg ComplementedElements.val h),
      fun U ↦ let ⟨a, ha⟩ := 𝒢.exists_principal_of_isComplemented U.isComplemented
        ⟨a, ComplementedElements.ext ha.symm⟩⟩, 𝒢.principal_toInfSiteTopology_le_iff⟩
@[simp] lemma coe_principalOrderIsoComplemented_apply (a : B) :
    ((𝒢.principalOrderIsoComplemented a : ComplementedElements (JIdeal 𝒢.toInfSiteTopology)) :
      JIdeal 𝒢.toInfSiteTopology) = JIdeal.principal 𝒢.toInfSiteTopology a := rfl
/-- `P ∈ 𝒢` iff `principalOrderIsoComplemented '' P` lies in `grothendieckTopology (JIdeal _)`. -/
theorem mem_iff_image_principalOrderIsoComplemented_mem {P : Set B} :
    P ∈ 𝒢 ↔ 𝒢.principalOrderIsoComplemented '' P ∈
      ComplementedElements.grothendieckTopology (JIdeal 𝒢.toInfSiteTopology) := by
  let j := 𝒢.toInfSiteTopology
  have himg : ComplementedElements.val '' (𝒢.principalOrderIsoComplemented '' P) =
      JIdeal.principal j '' P := by rw [Set.image_image]; rfl
  rw [ComplementedElements.mem_grothendieckTopology, himg]
  refine ⟨fun hP ↦ ⟨⟨by rw [sSup_image, JIdeal.sSup_principal_cover (𝒢.mem_covers_top_of_mem hP),
      JIdeal.principal_top], ?_⟩, ?_⟩, fun ⟨⟨hsup, hdisj⟩, hbot⟩ ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    rw [disjoint_iff, ← JIdeal.principal_inf,
      ((𝒢.isBoolPartition hP).2.1 ha hb fun hab ↦ hne (congrArg _ hab)).eq_bot,
      𝒢.principal_toInfSiteTopology_bot]
  · rintro ⟨a, ha, habot⟩; exact (𝒢.isBoolPartition hP).2.2
      ((𝒢.principal_toInfSiteTopology_injective
        (habot.trans 𝒢.principal_toInfSiteTopology_bot.symm)) ▸ ha)
  · have hP_bot : (⊥ : B) ∉ P := fun h0 ↦ hbot ⟨⊥, h0, 𝒢.principal_toInfSiteTopology_bot⟩
    have hP_disj : P.Pairwise Disjoint := fun a ha b hb hne ↦ by
      rw [disjoint_iff]
      have hd := (hdisj (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
        (𝒢.principal_toInfSiteTopology_injective.ne hne)).eq_bot
      rw [← JIdeal.principal_inf, ← 𝒢.principal_toInfSiteTopology_bot] at hd
      exact 𝒢.principal_toInfSiteTopology_injective hd
    obtain ⟨C, ⟨_, Q, hQ, hQC⟩, hCS⟩ := JIdeal.exists_cover_top_of_sSup_eq_top hsup
    have hQP : ∀ q ∈ Q, ∃ p ∈ P, q ≤ p := fun q hq ↦ by
      obtain ⟨c, hcC, hqc⟩ := hQC q hq
        (by rw [top_inf_eq]; exact fun h0 ↦ (𝒢.isBoolPartition hQ).2.2 (h0 ▸ hq))
      rw [top_inf_eq] at hqc; obtain ⟨_, ⟨p, hp, rfl⟩, hcP⟩ := Set.mem_iUnion₂.mp (hCS hcC)
      rw [𝒢.coe_principal_toInfSiteTopology, Set.mem_Iic] at hcP; exact ⟨p, hp, hqc.trans hcP⟩
    classical
    let f : Q → P := fun q ↦ ⟨(hQP q.1 q.2).choose, (hQP q.1 q.2).choose_spec.1⟩
    have hf_le : ∀ q : Q, q.1 ≤ (f q).1 := fun q ↦ (hQP q.1 q.2).choose_spec.2
    have hf_surj : Function.Surjective f := by
      rintro ⟨p, hp⟩; by_contra! hnot
      have hp0 : p ≤ ⊥ := le_of_forall_inf_le_of_isBoolPartition (𝒢.isBoolPartition hQ) fun q hq ↦
        (inf_le_inf_left p (hf_le ⟨q, hq⟩)).trans
          (hP_disj hp (f ⟨q, hq⟩).2 fun hv ↦ hnot ⟨q, hq⟩ (Subtype.ext hv.symm)).le_bot
      exact hP_bot (le_bot_iff.mp hp0 ▸ hp)
    have hf_lub : ∀ x : P, IsLUB (Subtype.val '' (f ⁻¹' {x})) x.1 := fun x ↦ by
      refine ⟨by rintro _ ⟨q, hqx, rfl⟩; exact (hf_le q).trans_eq (congrArg Subtype.val hqx),
        fun u hu ↦ le_of_forall_inf_le_of_isBoolPartition (𝒢.isBoolPartition hQ) fun q hq ↦ ?_⟩
      by_cases hfq : f ⟨q, hq⟩ = x
      · rw [inf_eq_right.mpr ((hf_le ⟨q, hq⟩).trans_eq (congrArg Subtype.val hfq))]
        exact hu ⟨⟨q, hq⟩, hfq, rfl⟩
      · exact ((inf_le_inf_left x.1 (hf_le ⟨q, hq⟩)).trans
          (hP_disj x.2 (f ⟨q, hq⟩).2 fun hv ↦ hfq (Subtype.ext hv.symm)).le_bot).trans bot_le
    obtain ⟨g, hg, hrange⟩ := 𝒢.coarsening_mem hQ f hf_surj
    have hgeq : ∀ x : P, g x = x.1 := fun x ↦ (hg x).unique (hf_lub x)
    have hrange_eq : Set.range g = P := by
      ext b; simp only [Set.mem_range, Subtype.exists, hgeq, exists_prop, exists_eq_right]
    exact hrange_eq ▸ hrange
/-- For every `GrothendieckBoolTopology B`, `JIdeal 𝒢.toInfSiteTopology` is ultraparacompact. -/
instance instIsUltraparacompactFrameJIdeal : IsUltraparacompactFrame (JIdeal 𝒢.toInfSiteTopology) :=
  { eq_sSup_isComplemented := fun U ↦ le_antisymm
      (by conv_lhs => rw [← JIdeal.sSup_principal_eq U]
          exact iSup₂_le fun a ha ↦
            le_sSup ⟨𝒢.isComplemented_principal a, JIdeal.principal_le_iff.mpr ha⟩)
      (sSup_le fun _ hb ↦ hb.2)
    exists_isPartition_refines := fun {𝒮} h𝒮 ↦ by
      obtain ⟨C, ⟨_, Q, hQ, hQC⟩, hC𝒮⟩ := JIdeal.exists_cover_top_of_sSup_eq_top h𝒮
      have hm := (𝒢.mem_iff_image_principalOrderIsoComplemented_mem (P := Q)).mp hQ
      rw [ComplementedElements.mem_grothendieckTopology, Set.image_image] at hm
      refine ⟨JIdeal.principal 𝒢.toInfSiteTopology '' Q, hm, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨c, hcC, hqc⟩ := hQC q hq
        (by rw [top_inf_eq]; exact fun h0 ↦ (𝒢.isBoolPartition hQ).2.2 (h0 ▸ hq))
      rw [top_inf_eq] at hqc; obtain ⟨U, hU𝒮, hcU⟩ := Set.mem_iUnion₂.mp (hC𝒮 hcC)
      exact ⟨U, hU𝒮, JIdeal.principal_le_iff.mpr (U.lower hqc hcU)⟩ }
end GrothendieckBoolTopology

namespace GrothendieckBoolHom
/-- Site morphism `InfSiteHom` induced by a `GrothendieckBoolHom`. -/
def toInfSiteHom {B₁ : Type u} {B₂ : Type v} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {𝒢₁ : GrothendieckBoolTopology B₁} {𝒢₂ : GrothendieckBoolTopology B₂}
    (f : GrothendieckBoolHom 𝒢₁ 𝒢₂) :
    InfSiteHom 𝒢₁.toInfSiteTopology 𝒢₂.toInfSiteTopology where
  toFun := f
  map_top' := map_top f
  map_inf' := map_inf f
  map_cover' {a C} hC := by
    obtain ⟨hC_le, P, hP, hPC⟩ := hC
    refine ⟨by rintro _ ⟨c, hc, rfl⟩; exact OrderHomClass.mono f (hC_le c hc),
      (f '' P) \ {⊥}, f.map_partition_mem hP, ?_⟩
    rintro _ ⟨⟨p, hp, rfl⟩, _⟩ hfap
    obtain ⟨c, hcC, hapc⟩ := hPC p hp fun h0 ↦ hfap (by rw [← map_inf, h0, map_bot])
    exact ⟨f c, ⟨c, hcC, rfl⟩, (map_inf f a p).symm.le.trans (OrderHomClass.mono f hapc)⟩
@[simp] lemma toInfSiteHom_apply {B₁ : Type u} {B₂ : Type v} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {𝒢₁ : GrothendieckBoolTopology B₁} {𝒢₂ : GrothendieckBoolTopology B₂}
    (f : GrothendieckBoolHom 𝒢₁ 𝒢₂) (a : B₁) : f.toInfSiteHom a = f a := rfl
end GrothendieckBoolHom

namespace UltraparacompactFrame
variable (L : Type u) [Order.Frame L]
/-- Cover join preservation along `ComplementedElements.val : ComplementedElements L → L`. -/
theorem val_cover_join {a : ComplementedElements L} {C : Set (ComplementedElements L)}
    (hC : C ∈ (ComplementedElements.grothendieckTopology L).toInfSiteTopology.covers a) :
    (a : L) = ⨆ c ∈ C, (c : L) := by
  obtain ⟨hC_le, P, hP, hPC⟩ := hC; rw [ComplementedElements.mem_grothendieckTopology] at hP
  refine le_antisymm ?_ (iSup₂_le fun c hc ↦ ComplementedElements.coe_le_coe.mpr (hC_le c hc))
  calc (a : L) = (a : L) ⊓ sSup (ComplementedElements.val '' P) := by rw [hP.1.1, inf_top_eq]
    _ = ⨆ x ∈ ComplementedElements.val '' P, ((a : L) ⊓ x) := inf_sSup_eq
    _ ≤ ⨆ c ∈ C, (c : L) := iSup₂_le <| by
        rintro _ ⟨p, hp, rfl⟩; by_cases hap : a ⊓ p = ⊥
        · rw [(ComplementedElements.coe_inf a p).symm.trans
            ((congrArg ComplementedElements.val hap).trans ComplementedElements.coe_bot)]
          exact bot_le
        · obtain ⟨c, hcC, hapc⟩ := hPC p hp hap
          exact (ComplementedElements.coe_le_coe.mpr hapc).trans
            (le_biSup ComplementedElements.val hcC)
/-- Canonical `FrameHom` from `JIdeal (ComplementedElements.grothendieckTopology L)...` to `L`. -/
noncomputable def frameHomFromJIdeal :
    FrameHom (JIdeal (ComplementedElements.grothendieckTopology L).toInfSiteTopology) L :=
  JIdeal.liftFrameHom ComplementedElements.val ComplementedElements.coe_top
    ComplementedElements.coe_inf fun _ _ hC ↦ val_cover_join L hC
/-- Evaluation formula for `Order.UltraparacompactFrame.frameHomFromJIdeal`. -/
@[grind =] lemma frameHomFromJIdeal_apply
    (U : JIdeal (ComplementedElements.grothendieckTopology L).toInfSiteTopology) :
    frameHomFromJIdeal L U = ⨆ a ∈ U, (a : L) := rfl
@[simp, grind =] lemma frameHomFromJIdeal_principal (a : ComplementedElements L) :
    frameHomFromJIdeal L
      (JIdeal.principal (ComplementedElements.grothendieckTopology L).toInfSiteTopology a) =
      (a : L) := JIdeal.liftFrameHom_principal _ _ _ _ a
/-- Canonical `j`-ideal `{a : ComplementedElements L | (a : L) ≤ u}` associated to `u : L`. -/
noncomputable def jIdealOfElement (u : L) :
    JIdeal (ComplementedElements.grothendieckTopology L).toInfSiteTopology :=
  ⟨{a : ComplementedElements L | (a : L) ≤ u},
    ⟨fun _ _ hab hb ↦ (ComplementedElements.coe_le_coe.mpr hab).trans hb,
      fun _ _ hC hCu ↦ (val_cover_join L hC).trans_le (iSup₂_le fun _ hc ↦ hCu hc)⟩⟩
@[simp, grind =] lemma mem_jIdealOfElement {u : L} {a : ComplementedElements L} :
    a ∈ jIdealOfElement L u ↔ (a : L) ≤ u := Iff.rfl
/-- **Representation of Ultraparacompact Frames**: `L ≃o JIdeal (...)`. -/
noncomputable def orderIsoJIdeal [IsUltraparacompactFrame L] :
    L ≃o JIdeal (ComplementedElements.grothendieckTopology L).toInfSiteTopology where
  toFun := jIdealOfElement L
  invFun := frameHomFromJIdeal L
  left_inv u := (IsZeroDimensionalFrame.eq_iSup_complementedElements u).symm
  right_inv U := by
    let 𝒢 := ComplementedElements.grothendieckTopology L
    ext a; change (a : L) ≤ ⨆ b ∈ U, (b : L) ↔ a ∈ U
    refine ⟨fun hle ↦ ?_, fun haU ↦ le_biSup ComplementedElements.val haU⟩
    let J : Set L := {(a : L)ᶜ} ∪ (ComplementedElements.val '' (U : Set (ComplementedElements L)))
    have hJ : IsOpenCover J := isOpenCover_iff.mpr <| top_unique <| by
      rw [sSup_union, sSup_singleton, sSup_image]
      have hca : (a : L)ᶜ ⊔ (a : L) = ⊤ := by
        rw [← ComplementedElements.coe_compl, ← ComplementedElements.coe_sup, compl_sup_eq_top,
          ComplementedElements.coe_top]
      exact hca ▸ sup_le_sup_left hle (a : L)ᶜ
    obtain ⟨P_L, hP_L, hPJ⟩ := IsUltraparacompactFrame.exists_isPartition_refines hJ
    let P : Set (ComplementedElements L) := {p : ComplementedElements L | (p : L) ∈ P_L}
    have hvalP : ComplementedElements.val '' P = P_L := Set.Subset.antisymm
      (by rintro _ ⟨p, hp, rfl⟩; exact hp)
      fun x hx ↦ ⟨.ofIsComplemented x (hP_L.isComplemented_of_mem hx), hx, rfl⟩
    have hP_mem : P ∈ 𝒢 := by rw [ComplementedElements.mem_grothendieckTopology, hvalP]; exact hP_L
    refine U.mem_of_cover (𝒢.image_inf_mem_covers_toInfSiteTopology hP_mem a) ?_
    rintro _ ⟨p, hp, rfl⟩; change a ⊓ p ∈ U
    rcases hPJ hp with ⟨_, rfl | ⟨b, hbU, rfl⟩, hpu⟩
    · have hbot : a ⊓ p = ⊥ := ComplementedElements.coe_inj.mp <| le_bot_iff.mp <|
        (ComplementedElements.coe_inf a p).le.trans
          ((inf_le_inf_left (a : L) hpu).trans inf_compl_eq_bot.le)
      rw [hbot]; exact bot_le (a := U) (by rw [𝒢.coe_bot_jIdeal_toInfSiteTopology]; rfl)
    · exact U.lower (inf_le_right.trans (ComplementedElements.coe_le_coe.mp hpu)) hbU
  map_rel_iff' {u v} := ⟨fun h ↦ by
    rw [IsZeroDimensionalFrame.eq_iSup_complementedElements u,
      IsZeroDimensionalFrame.eq_iSup_complementedElements v]
    exact iSup₂_le fun a hau ↦
      le_iSup₂ (f := fun (b : ComplementedElements L) (_ : (b : L) ≤ v) ↦ (b : L)) a (@h a hau),
    fun huv _ hau ↦ hau.trans huv⟩
@[simp] lemma orderIsoJIdeal_apply [IsUltraparacompactFrame L] (u : L) :
    orderIsoJIdeal L u = jIdealOfElement L u := rfl
@[simp] lemma orderIsoJIdeal_symm_apply [IsUltraparacompactFrame L]
    (U : JIdeal (ComplementedElements.grothendieckTopology L).toInfSiteTopology) :
    (orderIsoJIdeal L).symm U = frameHomFromJIdeal L U := rfl
end UltraparacompactFrame
end Order

/-! ### Category of ultraparacompact locales and categorical duality -/
/-- Bundled ultraparacompact locale, forming a full subcategory of `Locale.{u}`. -/
structure UltraparacompactLocale where
  /-- Construct a bundled ultraparacompact locale from an ultraparacompact frame. -/
  of ::
  /-- Underlying frame carrier. -/
  carrier : Type u
  /-- Frame structure on `carrier`. -/
  [str : Order.Frame carrier]
  /-- Ultraparacompactness of `carrier`. -/
  [isUltraparacompact : Order.IsUltraparacompactFrame carrier]
attribute [instance] UltraparacompactLocale.str UltraparacompactLocale.isUltraparacompact

namespace UltraparacompactLocale
/-- Coercion of an `UltraparacompactLocale` to its underlying frame carrier. -/
instance instCoeSort : CoeSort UltraparacompactLocale.{u} (Type u) := ⟨carrier⟩
/-- Morphisms in `UltraparacompactLocale.{u}` (contravariant `FrameHom`s, matching `Locale.{u}`). -/
@[ext] structure Hom (X Y : UltraparacompactLocale.{u}) where
  /-- Construct a locale morphism from its contravariant `FrameHom`. -/
  ofComap ::
  /-- Underlying contravariant `FrameHom Y X`. -/
  comap : FrameHom Y X
/-- Category structure on `UltraparacompactLocale.{u}`. -/
instance instCategory : Category UltraparacompactLocale.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨FrameHom.id X⟩, comp := fun f g ↦ ⟨f.comap.comp g.comap⟩ }
@[ext] lemma hom_ext {X Y : UltraparacompactLocale.{u}} {f g : X ⟶ Y}
    (h : ∀ u : Y, f.comap u = g.comap u) : f = g := Hom.ext (FrameHom.ext h)
@[simp] lemma comap_id (X : UltraparacompactLocale.{u}) : (𝟙 X : X ⟶ X).comap = FrameHom.id X := rfl
@[simp] lemma comap_comp {X Y Z : UltraparacompactLocale.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).comap = f.comap.comp g.comap := rfl
/-- Default `PUnit` inhabitant of `UltraparacompactLocale.{u}`. -/
instance instInhabited : Inhabited UltraparacompactLocale.{u} := ⟨of PUnit⟩
/-- Full and faithful forgetful functor `UltraparacompactLocale.{u} ⥤ Locale.{u}`. -/
def toLocaleFunctor : UltraparacompactLocale.{u} ⥤ Locale.{u} :=
  { obj := fun X ↦ Locale.of X, map := fun f ↦ (Frm.ofHom f.comap).op }
/-- `UltraparacompactLocale.toLocaleFunctor` is full. -/
instance instFullToLocaleFunctor : toLocaleFunctor.{u}.Full := ⟨fun h ↦ ⟨⟨h.unop.hom⟩, rfl⟩⟩
/-- `UltraparacompactLocale.toLocaleFunctor` is faithful. -/
instance instFaithfulToLocaleFunctor : toLocaleFunctor.{u}.Faithful :=
  ⟨fun h ↦ Hom.ext (congrArg Frm.Hom.hom (Quiver.Hom.op_inj h))⟩
/-- Construct an isomorphism in `UltraparacompactLocale.{u}` from `e : Y ≃o X`. -/
def Iso.ofFrameOrderIso {X Y : UltraparacompactLocale.{u}} (e : Y ≃o X) : X ≅ Y :=
  { hom := ⟨(e : FrameHom Y X)⟩, inv := ⟨(e.symm : FrameHom X Y)⟩,
    hom_inv_id := by ext u; exact e.apply_symm_apply u,
    inv_hom_id := by ext v; exact e.symm_apply_apply v }
/-- Functor `UltraparacompactLocale.{u}ᵒᵖ ⥤ GrothendieckBoolAlg.{u}` via `ComplementedElements`. -/
noncomputable def toGrothendieckBoolAlg : UltraparacompactLocale.{u}ᵒᵖ ⥤ GrothendieckBoolAlg.{u} :=
  { obj := fun L ↦ .of (Order.ComplementedElements L.unop)
      (Order.ComplementedElements.grothendieckTopology L.unop)
    map := fun f ↦ ⟨Order.GrothendieckBoolHom.ofFrameHom f.unop.comap⟩
    map_id := fun _ ↦ GrothendieckBoolAlg.Hom.ext (Order.GrothendieckBoolHom.ext fun _ ↦
      Order.ComplementedElements.ext rfl)
    map_comp := fun _ _ ↦ GrothendieckBoolAlg.Hom.ext (Order.GrothendieckBoolHom.ext fun _ ↦
      Order.ComplementedElements.ext rfl) }
end UltraparacompactLocale

namespace GrothendieckBoolAlg
/-- Functor `GrothendieckBoolAlg.{u} ⥤ UltraparacompactLocale.{u}ᵒᵖ` via `JIdeal`. -/
def toUltraparacompactLocaleOp : GrothendieckBoolAlg.{u} ⥤ UltraparacompactLocale.{u}ᵒᵖ where
  obj B := op (.of (Order.JIdeal B.topology.toInfSiteTopology))
  map f := op ⟨f.hom.toInfSiteHom.mapJIdeal⟩
  map_id B := Quiver.Hom.unop_inj <| UltraparacompactLocale.Hom.ext <|
    Order.JIdeal.frameHom_ext (L := Order.JIdeal B.topology.toInfSiteTopology) fun a ↦ by
      change (Order.GrothendieckBoolHom.id B.topology).toInfSiteHom.mapJIdeal
        (Order.JIdeal.principal B.topology.toInfSiteTopology a) =
        Order.JIdeal.principal B.topology.toInfSiteTopology a
      rw [Order.InfSiteHom.mapJIdeal_principal]; rfl
  map_comp {B₁ B₂ B₃} f g := Quiver.Hom.unop_inj <| UltraparacompactLocale.Hom.ext <|
    Order.JIdeal.frameHom_ext (L := Order.JIdeal B₃.topology.toInfSiteTopology) fun a ↦ by
      change (Order.GrothendieckBoolHom.comp g.hom f.hom).toInfSiteHom.mapJIdeal
        (Order.JIdeal.principal B₁.topology.toInfSiteTopology a) =
        g.hom.toInfSiteHom.mapJIdeal (f.hom.toInfSiteHom.mapJIdeal
          (Order.JIdeal.principal B₁.topology.toInfSiteTopology a))
      simp only [Order.InfSiteHom.mapJIdeal_principal, Order.GrothendieckBoolHom.toInfSiteHom_apply,
        Order.GrothendieckBoolHom.comp_apply]

/-- Equivalence `GrothendieckBoolAlg.{u} ≌ UltraparacompactLocale.{u}ᵒᵖ`. -/
noncomputable def ultraparacompactOpEquivalence :
    GrothendieckBoolAlg.{u} ≌ UltraparacompactLocale.{u}ᵒᵖ where
  functor := toUltraparacompactLocaleOp.{u}
  inverse := UltraparacompactLocale.toGrothendieckBoolAlg.{u}
  unitIso := NatIso.ofComponents
    (fun B ↦ Iso.ofOrderIso B.topology.principalOrderIsoComplemented
      fun P ↦ B.topology.mem_iff_image_principalOrderIsoComplemented_mem (P := P))
    fun {B₁ B₂} f ↦ GrothendieckBoolAlg.Hom.ext <| Order.GrothendieckBoolHom.ext fun a ↦ by
      change B₂.topology.principalOrderIsoComplemented (f.hom a) =
        Order.GrothendieckBoolHom.ofFrameHom f.hom.toInfSiteHom.mapJIdeal
          (B₁.topology.principalOrderIsoComplemented a)
      exact Order.ComplementedElements.ext
        (Order.InfSiteHom.mapJIdeal_principal f.hom.toInfSiteHom a).symm
  counitIso := NatIso.ofComponents
    (fun L ↦ Iso.op (UltraparacompactLocale.Iso.ofFrameOrderIso
      (Order.UltraparacompactFrame.orderIsoJIdeal L.unop).symm))
    fun {L₁ L₂} f ↦ Quiver.Hom.unop_inj <| UltraparacompactLocale.Hom.ext <|
      Order.JIdeal.frameHom_ext (L := L₂.unop.carrier) fun a ↦ by
        let a' : Order.ComplementedElements L₁.unop := a
        change Order.UltraparacompactFrame.frameHomFromJIdeal L₂.unop
            ((Order.GrothendieckBoolHom.ofFrameHom f.unop.comap).toInfSiteHom.mapJIdeal
              (Order.JIdeal.principal
                (Order.ComplementedElements.grothendieckTopology L₁.unop).toInfSiteTopology a')) =
          f.unop.comap (Order.UltraparacompactFrame.frameHomFromJIdeal L₁.unop
            (Order.JIdeal.principal
              (Order.ComplementedElements.grothendieckTopology L₁.unop).toInfSiteTopology a'))
        rw [Order.InfSiteHom.mapJIdeal_principal, Order.GrothendieckBoolHom.toInfSiteHom_apply,
          Order.UltraparacompactFrame.frameHomFromJIdeal_principal,
          Order.GrothendieckBoolHom.coe_ofFrameHom_apply,
          Order.UltraparacompactFrame.frameHomFromJIdeal_principal]
  functor_unitIso_comp B := Quiver.Hom.unop_inj <| UltraparacompactLocale.Hom.ext <|
    Order.JIdeal.frameHom_ext (L := Order.JIdeal B.topology.toInfSiteTopology) fun a ↦ by
      let η : Order.GrothendieckBoolHom B.topology
        (Order.ComplementedElements.grothendieckTopology
          (Order.JIdeal B.topology.toInfSiteTopology)) :=
        (Iso.ofOrderIso (X := B)
          (Y := UltraparacompactLocale.toGrothendieckBoolAlg.obj
            (toUltraparacompactLocaleOp.obj B))
          B.topology.principalOrderIsoComplemented
          fun P ↦ B.topology.mem_iff_image_principalOrderIsoComplemented_mem (P := P)).hom.hom
      change Order.UltraparacompactFrame.frameHomFromJIdeal
        (Order.JIdeal B.topology.toInfSiteTopology)
        (η.toInfSiteHom.mapJIdeal (Order.JIdeal.principal B.topology.toInfSiteTopology a)) =
        Order.JIdeal.principal B.topology.toInfSiteTopology a
      rw [Order.InfSiteHom.mapJIdeal_principal, Order.GrothendieckBoolHom.toInfSiteHom_apply,
        Order.UltraparacompactFrame.frameHomFromJIdeal_principal]
      exact B.topology.coe_principalOrderIsoComplemented_apply a
/-- **Grothendieck Boolean – Ultraparacompact Locale Duality**: `GrothendieckBoolAlg.{u}ᵒᵖ ≌
UltraparacompactLocale.{u}`. -/
noncomputable def ultraparacompactDuality :
    GrothendieckBoolAlg.{u}ᵒᵖ ≌ UltraparacompactLocale.{u} :=
  ultraparacompactOpEquivalence.{u}.op.trans (CategoryTheory.opOpEquivalence _)
end GrothendieckBoolAlg

namespace UltraparacompactLocale
/-- **Ultraparacompact Locale – Grothendieck Boolean Duality**: `UltraparacompactLocale.{u}ᵒᵖ ≌
GrothendieckBoolAlg.{u}`. -/
noncomputable def grothendieckDuality : UltraparacompactLocale.{u}ᵒᵖ ≌ GrothendieckBoolAlg.{u} :=
  GrothendieckBoolAlg.ultraparacompactOpEquivalence.{u}.symm
end UltraparacompactLocale

namespace Profinite
/-- For any profinite space `X`, the Grothendieck Boolean algebra of `Opens X` is canonically
isomorphic to `(Clopens X, finitePartitions)`. -/
noncomputable def grothendieckBoolAlgIsoClopensFinitePartitions (X : Profinite.{u}) :
    UltraparacompactLocale.toGrothendieckBoolAlg.obj
      (op (UltraparacompactLocale.of (TopologicalSpace.Opens X))) ≅
      GrothendieckBoolAlg.of (TopologicalSpace.Clopens X)
        (Order.GrothendieckBoolTopology.finitePartitions (TopologicalSpace.Clopens X)) := by
  let e0 := TopologicalSpace.Opens.complementedElementsOrderIsoClopens X
  refine GrothendieckBoolAlg.Iso.ofOrderIso (show _ ≃o _ from e0) fun P ↦ ?_
  let P' : Set (Order.ComplementedElements (TopologicalSpace.Opens X)) := P
  change P' ∈ Order.ComplementedElements.grothendieckTopology (TopologicalSpace.Opens X) ↔
    e0 '' P' ∈ Order.GrothendieckBoolTopology.finitePartitions (TopologicalSpace.Clopens X)
  rw [Order.ComplementedElements.grothendieckTopology_eq_finitePartitions_of_isCompactElement_top
    TopologicalSpace.Opens.isCompactElement_top_of_compactSpace,
    Order.GrothendieckBoolTopology.mem_finitePartitions,
    Order.GrothendieckBoolTopology.mem_finitePartitions]
  refine ⟨fun ⟨hfin, hP⟩ ↦ ⟨hfin.image e0, hP.image_orderIso e0⟩, fun ⟨hfin, hP⟩ ↦ ?_⟩
  have himg : e0.symm '' (e0 '' P') = P' := by rw [Set.image_image]; simp
  exact ⟨hfin.of_finite_image e0.injective.injOn, himg ▸ hP.image_orderIso e0.symm⟩
end Profinite

/-! ### Pairwise-disjoint poset site criterion and witnesses -/

namespace Order
/-- **Pairwise-Disjoint Site Criterion**: if `(H, j)` is a poset site with complemented
representables and pairwise `⊥`-disjoint `⊤`-covers, `JIdeal j` is ultraparacompact. -/
theorem JIdeal.isUltraparacompactFrame_of_disjoint_covers {H : Type*} [SemilatticeInf H]
    [OrderTop H] {j : InfSiteTopology H} (hcompl : ∀ a : H, IsComplemented (JIdeal.principal j a))
    (hdisj : ∀ ⦃C : Set H⦄, C ∈ j.covers ⊤ → ∀ ⦃x : H⦄, x ∈ C → ∀ ⦃y : H⦄, y ∈ C → x ≠ y →
      JIdeal.principal j x ⊓ JIdeal.principal j y = ⊥) : IsUltraparacompactFrame (JIdeal j) where
  eq_sSup_isComplemented U := le_antisymm
    (by conv_lhs => rw [← JIdeal.sSup_principal_eq U]
        exact iSup₂_le fun a ha ↦ le_sSup ⟨hcompl a, JIdeal.principal_le_iff.mpr ha⟩)
    (sSup_le fun _ hb ↦ hb.2)
  exists_isPartition_refines {𝒮} h𝒮 := by
    obtain ⟨C, hC, hC𝒮⟩ := JIdeal.exists_cover_top_of_sSup_eq_top h𝒮
    have h_ext : IsExtendedPartition (JIdeal.principal j '' C) :=
      ⟨by rw [sSup_image, JIdeal.sSup_principal_cover hC, JIdeal.principal_top], by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact disjoint_iff.mpr (hdisj hC hx hy fun hxy ↦ hne (hxy ▸ rfl))⟩
    refine ⟨(JIdeal.principal j '' C) \ {⊥}, h_ext.sdiff_singleton_bot, ?_⟩
    rintro _ ⟨⟨x, hx, rfl⟩, _⟩; obtain ⟨U, hU𝒮, hxU⟩ := Set.mem_iUnion₂.mp (hC𝒮 hx)
    exact ⟨U, hU𝒮, JIdeal.principal_le_iff.mpr hxU⟩

section DisjointCoverPresentation
variable {H : Type*} [SemilatticeInf H] [OrderTop H]
/-- Inductive covering relation on `H` generated by empty-covered `Z` and `⊤`-covers `CovTop`. -/
inductive DisjointCoverInd (Z : Set H) (CovTop : Set (Set H)) : H → Set H → Prop
  /-- Every `z ∈ Z` is covered by `∅`. -/
  | empty_of_mem {z : H} (hz : z ∈ Z) : DisjointCoverInd Z CovTop z ∅
  /-- Every `K ∈ CovTop` covers `⊤`. -/
  | of_mem_covTop {K : Set H} (hK : K ∈ CovTop) : DisjointCoverInd Z CovTop ⊤ K
  /-- Singleton reflexivity cover `{u}` of `u`. -/
  | singleton (u : H) : DisjointCoverInd Z CovTop u {u}
  /-- Stability under meet pullback along `v : H`. -/
  | inf_right {u : H} {J : Set H} (v : H) :
      DisjointCoverInd Z CovTop u J → DisjointCoverInd Z CovTop (u ⊓ v) ((fun j ↦ j ⊓ v) '' J)
  /-- Transitivity/composition of covers. -/
  | trans {u : H} {J : Set H} {K : H → Set H} :
      DisjointCoverInd Z CovTop u J → (∀ j ∈ J, DisjointCoverInd Z CovTop j (K j)) →
      DisjointCoverInd Z CovTop u (⋃ j ∈ J, K j)
/-- Grothendieck topology `InfSiteTopology H` presented by `(Z, CovTop)`. -/
def disjointCoverTopology (Z : Set H) (CovTop : Set (Set H)) : InfSiteTopology H where
  covers u := {J : Set H | DisjointCoverInd Z CovTop u J}
  le_of_mem_cover {u J} hJ := by
    induction hJ with
    | empty_of_mem => intro _ h; exact False.elim h
    | of_mem_covTop => intro _ _; exact le_top
    | singleton => intro _ hc; exact (Set.mem_singleton_iff.mp hc).le
    | inf_right v _ ih => rintro _ ⟨j, hj, rfl⟩; exact inf_le_inf_right v (ih hj)
    | trans _ _ ihJ ihK =>
      intro _ hc; obtain ⟨j, hj, hcj⟩ := Set.mem_iUnion₂.mp hc; exact (ihK j hj hcj).trans (ihJ hj)
  singleton_mem_covers := DisjointCoverInd.singleton
  biUnion_mem_covers _ _ _ hC hD := DisjointCoverInd.trans hC hD
  image_inf_mem_covers _ b _ hC := DisjointCoverInd.inf_right b hC
lemma disjointCoverTopology_covers_def (Z : Set H) (CovTop : Set (Set H)) (u : H) :
    (disjointCoverTopology Z CovTop).covers u = {J : Set H | DisjointCoverInd Z CovTop u J} := rfl
@[simp, grind =] lemma mem_disjointCoverTopology_covers {Z : Set H} {CovTop : Set (Set H)}
    {u : H} {J : Set H} :
    J ∈ (disjointCoverTopology Z CovTop).covers u ↔ DisjointCoverInd Z CovTop u J := Iff.rfl
/-- Universal frame extension out of `JIdeal (disjointCoverTopology Z CovTop)`. -/
def disjointCoverLiftFrameHom {Z : Set H} {CovTop : Set (Set H)} {L : Type*} [Order.Frame L]
    (f : H → L) (htop : f ⊤ = ⊤) (hinf : ∀ a b : H, f (a ⊓ b) = f a ⊓ f b)
    (hz : ∀ ⦃z : H⦄, z ∈ Z → f z = ⊥) (hcovTop : ∀ ⦃K : Set H⦄, K ∈ CovTop → ⨆ k ∈ K, f k = ⊤) :
    FrameHom (JIdeal (disjointCoverTopology Z CovTop)) L :=
  JIdeal.liftFrameHom f htop hinf fun {u J} hJ ↦ by
    induction hJ with
    | empty_of_mem hz' => rw [hz hz']; simp
    | of_mem_covTop hK => rw [htop, hcovTop hK]
    | singleton u => simp
    | @inf_right u J v _ ih =>
      rw [hinf, ih, iSup₂_inf_eq]
      refine le_antisymm
        (iSup₂_le fun j hj ↦ (hinf j v).symm.le.trans (le_biSup f (Set.mem_image_of_mem _ hj))) ?_
      refine iSup₂_le ?_; rintro _ ⟨j, hj, rfl⟩
      exact (hinf j v).le.trans (le_biSup (fun x ↦ f x ⊓ f v) hj)
    | @trans u J K _ _ ihJ ihK =>
      rw [ihJ]; exact le_antisymm
        (iSup₂_le fun j hj ↦ (ihK j hj).le.trans
          (iSup₂_le fun k hk ↦ le_biSup f (Set.mem_iUnion₂.mpr ⟨j, hj, hk⟩)))
        (iSup₂_le fun k hk ↦ let ⟨j, hj, hkj⟩ := Set.mem_iUnion₂.mp hk
          (le_biSup f hkj).trans ((ihK j hj).symm.le.trans (le_biSup f hj)))
@[simp] lemma disjointCoverLiftFrameHom_principal {Z : Set H} {CovTop : Set (Set H)}
    {L : Type*} [Order.Frame L] (f : H → L) (htop : f ⊤ = ⊤)
    (hinf : ∀ a b : H, f (a ⊓ b) = f a ⊓ f b) (hz : ∀ ⦃z : H⦄, z ∈ Z → f z = ⊥)
    (hcovTop : ∀ ⦃K : Set H⦄, K ∈ CovTop → ⨆ k ∈ K, f k = ⊤) (a : H) :
    disjointCoverLiftFrameHom f htop hinf hz hcovTop
      (JIdeal.principal (disjointCoverTopology Z CovTop) a) = f a :=
  JIdeal.liftFrameHom_principal _ _ _ _ a
private lemma empty_cover_of_le_disjointCoverInd {Z : Set H} {CovTop : Set (Set H)} {w z : H}
    (hwz : w ≤ z) (hz : DisjointCoverInd Z CovTop z ∅) : DisjointCoverInd Z CovTop w ∅ := by
  simpa only [Set.image_empty, inf_eq_right.mpr hwz] using hz.inf_right w
private lemma pairwise_empty_disjointCoverInd {Z : Set H} {CovTop : Set (Set H)}
    (hdisj : ∀ ⦃K : Set H⦄, K ∈ CovTop → ∀ ⦃x : H⦄, x ∈ K → ∀ ⦃y : H⦄, y ∈ K → x ≠ y →
      ∃ z ∈ Z, x ⊓ y ≤ z) {u : H} {J : Set H} (hJ : DisjointCoverInd Z CovTop u J) :
    ∀ ⦃x : H⦄, x ∈ J → ∀ ⦃y : H⦄, y ∈ J → x ≠ y → DisjointCoverInd Z CovTop (x ⊓ y) ∅ := by
  induction hJ with
  | empty_of_mem => intro _ h; exact False.elim h
  | of_mem_covTop hK =>
    intro x hx y hy hne; obtain ⟨z, hz, hle⟩ := hdisj hK hx hy hne
    exact empty_cover_of_le_disjointCoverInd hle (.empty_of_mem hz)
  | singleton u =>
    intro x hx y hy hne
    exact absurd ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm) hne
  | @inf_right u J v _ ih =>
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact empty_cover_of_le_disjointCoverInd (inf_le_inf inf_le_left inf_le_left)
      (ih hx hy fun h ↦ hne (h ▸ rfl))
  | @trans u J K _ hK ihJ ihK =>
    intro x hx y hy hne
    obtain ⟨j₁, hj₁, hxj₁⟩ := Set.mem_iUnion₂.mp hx; obtain ⟨j₂, hj₂, hyj₂⟩ := Set.mem_iUnion₂.mp hy
    by_cases hj : j₁ = j₂; · subst hj; exact ihK j₁ hj₁ hxj₁ hyj₂ hne
    · exact empty_cover_of_le_disjointCoverInd
        (inf_le_inf ((disjointCoverTopology Z CovTop).le_of_mem_cover (hK j₁ hj₁) hxj₁)
          ((disjointCoverTopology Z CovTop).le_of_mem_cover (hK j₂ hj₂) hyj₂)) (ihJ hj₁ hj₂ hj)
/-- **Inductive Disjoint-Cover Ultraparacompactness Theorem**: pairwise `Z`-disjoint `CovTop`
generating `H` under finite meets makes `JIdeal (disjointCoverTopology Z CovTop)` ultraparacompact.
-/
theorem isUltraparacompactFrame_jIdeal_disjointCoverTopology {Z : Set H} {CovTop : Set (Set H)}
    (hdisj : ∀ ⦃K : Set H⦄, K ∈ CovTop → ∀ ⦃x : H⦄, x ∈ K → ∀ ⦃y : H⦄, y ∈ K → x ≠ y →
      ∃ z ∈ Z, x ⊓ y ≤ z)
    (hgen : ∀ u : H, ∃ s : Finset H, (↑s : Set H) ⊆ ⋃₀ CovTop ∧ s.inf id = u) :
    IsUltraparacompactFrame (JIdeal (disjointCoverTopology Z CovTop)) := by
  let j := disjointCoverTopology Z CovTop
  have hcov_disj : ∀ ⦃C : Set H⦄, C ∈ j.covers ⊤ → ∀ ⦃x : H⦄, x ∈ C → ∀ ⦃y : H⦄, y ∈ C → x ≠ y →
      JIdeal.principal j x ⊓ JIdeal.principal j y = ⊥ := fun {C} hC x hx y hy hne ↦ by
    rw [← JIdeal.principal_inf]; exact le_bot_iff.mp (JIdeal.principal_le_iff.mpr
      (JIdeal.mem_bot_iff.mpr (pairwise_empty_disjointCoverInd hdisj hC hx hy hne)))
  have hgen_compl : ∀ g ∈ ⋃₀ CovTop, IsComplemented (JIdeal.principal j g) := by
    rintro g ⟨K, hK, hgK⟩; have hcovK : K ∈ j.covers ⊤ := DisjointCoverInd.of_mem_covTop hK
    have hext : IsExtendedPartition (JIdeal.principal j '' K) :=
      ⟨by rw [sSup_image, JIdeal.sSup_principal_cover hcovK, JIdeal.principal_top], by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact disjoint_iff.mpr (hcov_disj hcovK hx hy fun hxy ↦ hne (congrArg _ hxy))⟩
    exact hext.isComplemented_of_mem (Set.mem_image_of_mem _ hgK)
  refine JIdeal.isUltraparacompactFrame_of_disjoint_covers (fun u ↦ ?_) hcov_disj
  obtain ⟨s, hs_sub, rfl⟩ := hgen u
  have hfin : ∀ t : Finset H, (↑t : Set H) ⊆ ⋃₀ CovTop →
      IsComplemented (JIdeal.principal j (t.inf id)) := fun t ↦ by
    classical induction t using Finset.induction_on with
    | empty => intro _; rw [Finset.inf_empty, JIdeal.principal_top]; exact isComplemented_top
    | insert a r _ ih =>
      intro hsub; rw [Finset.inf_insert, id_eq, JIdeal.principal_inf]
      exact (hgen_compl a (hsub (Finset.mem_coe.mpr (Finset.mem_insert_self a r)))).inf
        (ih fun x hx ↦ hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))
  exact hfin s hs_sub
end DisjointCoverPresentation

private lemma isPartition_range_singleton (α : Type*) :
    IsPartition (Set.range fun x : α ↦ ({x} : Set α)) :=
  ⟨⟨top_unique fun x _ ↦ Set.mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, Set.mem_singleton x⟩, by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne; exact Set.disjoint_singleton.mpr fun hxy ↦ hne (hxy ▸ rfl)⟩,
    fun ⟨x, hx⟩ ↦ Set.singleton_ne_empty x hx⟩
end Order

namespace Set
/-- Every powerset frame `Set α` (including `α = Empty` and infinite `α = ℕ`) is
ultraparacompact. -/
instance instIsUltraparacompactFrame {α : Type*} : Order.IsUltraparacompactFrame (Set α) where
  exists_isPartition_refines {J} hJ := ⟨_, Order.isPartition_range_singleton α, by
    rintro _ ⟨x, rfl⟩; have hx : x ∈ sSup J := by rw [Order.isOpenCover_iff.mp hJ]; trivial
    obtain ⟨U, hUJ, hxU⟩ := Set.mem_sUnion.mp hx; exact ⟨U, hUJ, Set.singleton_subset_iff.mpr hxU⟩⟩
end Set

namespace Order
/-- Separation of Grothendieck Boolean topologies on `Set ℕ`: `finitePartitions ≠
completePartitions`. -/
theorem GrothendieckBoolTopology.finitePartitions_ne_completePartitions_set_nat :
    GrothendieckBoolTopology.finitePartitions (Set ℕ) ≠
      GrothendieckBoolTopology.completePartitions (Set ℕ) := fun hEq ↦
  Set.infinite_range_of_injective (fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h)
    (hEq ▸ GrothendieckBoolTopology.mem_completePartitions.mpr (isPartition_range_singleton ℕ)).1
/-- On `Fin 3`, every open cover is refined by `{2}`, yet `Fin 3` is not zero-dimensional. -/
theorem forall_isOpenCover_exists_isPartition_refines_fin_three :
    ∀ J : Set (Fin 3), IsOpenCover J → ∃ P : Set (Fin 3), IsPartition P ∧ CoverRefines P J := by
  intro J hJ
  have h2_mem : (2 : Fin 3) ∈ J := by
    by_contra hnot
    have hle1 : sSup J ≤ (1 : Fin 3) := sSup_le fun x hx ↦ by
      have hxne : x ≠ 2 := fun h ↦ hnot (h ▸ hx); omega
    rw [hJ] at hle1; exact absurd hle1 (by decide)
  exact ⟨{(2 : Fin 3)}, ⟨⟨sSup_singleton, Set.pairwise_singleton _ _⟩, by decide⟩,
    fun x hx ↦ ⟨2, h2_mem, (Set.mem_singleton_iff.mp hx).le⟩⟩
/-- Negative witness: `Fin 3` is not a zero-dimensional frame. -/
theorem not_isZeroDimensionalFrame_fin_three : ¬ IsZeroDimensionalFrame (Fin 3) :=
  fun _ ↦ not_isRegularFrame_fin_three inferInstance
/-- Negative witness: `Fin 3` is not an ultraparacompact frame. -/
theorem not_isUltraparacompactFrame_fin_three : ¬ IsUltraparacompactFrame (Fin 3) :=
  fun _ ↦ not_isZeroDimensionalFrame_fin_three inferInstance
end Order
