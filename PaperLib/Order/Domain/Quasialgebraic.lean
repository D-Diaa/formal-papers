module

public import PaperLib.Order.Domain.Quasicontinuous
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Data.Finset.Image
import Mathlib.Order.Zorn

/-!
# Quasialgebraic Domains, Heckmann--Keimel Representation, and Quasicontinuous Frames

This module develops quasialgebraic preorders (`Order.IsQuasialgebraic`), the poset of nonempty
finitely generated upper sets (`Order.FinsetUpperSet`), Heckmann and Keimel's representation
theorem characterizing quasicontinuous directed-complete posets via continuity of
`Order.FinsetUpperSet P` (`Order.isQuasicontinuous_iff_isContinuousPreorder_finsetUpper`), and
continuity of quasicontinuous frames (`Order.isContinuousPreorder_of_isQuasicontinuous_of_frame`).

## Main declarations

- `Order.IsQuasialgebraic`, `Order.isQuasialgebraic_iff`,
  `Order.IsQuasialgebraic.toIsQuasicontinuous`, `Order.isQuasialgebraic_of_isCompactlyGenerated`,
  `OrderIso.isQuasialgebraic_iff`, `OrderIso.isQuasicontinuous_iff`: quasialgebraic preorders,
  bridges from compactly generated lattices and to quasicontinuous preorders, and
  order-isomorphism invariance.
- `Order.exists_smythPreorder_of_setWayBelow`: Smyth-cofinality lemma on directed-complete posets.
- `Order.FinsetUpperSet`, `Order.FinsetUpperSet.ofFinset`, `Order.FinsetUpperSet.ofFinset_def`,
  `Order.FinsetUpperSet.carrier_ofFinset`, `Order.FinsetUpperSet.le_iff`,
  `Order.FinsetUpperSet.ofFinset_le_ofFinset_iff`, `Order.setWayBelow_iff_wayBelow_finsetUpper`,
  `Order.isQuasicontinuous_iff_isContinuousPreorder_finsetUpper`: Heckmann--Keimel's
  characterization of quasicontinuous dcpos via `Order.FinsetUpperSet P`.
- `Order.isContinuousPreorder_of_isQuasicontinuous_of_frame`: every quasicontinuous frame is a
  continuous complete lattice.
- `Topology.IsScott.mem_interior_upperClosure_of_setWayBelow`: Scott-interior membership from
  `Order.SetWayBelow`.
- `Order.isQuasialgebraic_bool`, `Order.isQuasialgebraic_fin_three`: non-vacuity witnesses on
  `Bool` and `Fin 3`.

## Formalization notes

None.
-/

public section

open Set Topology

namespace Order

section Quasialgebraic

/-- A preorder `P` is *quasialgebraic* if for every `x : P` there exists a nonempty family `ℱ` of
nonempty finite subsets `F` satisfying `SetWayBelow F F` and `SetWayBelow F {x}` that is filtered
with respect to upward closures and whose upward closures intersect to `Set.Ici x`. -/
class IsQuasialgebraic (P : Type*) [Preorder P] : Prop where
  /-- Every element `x : P` is approximated by a filtered family of self-way-below finite sets
  way below `{x}`. -/
  exists_filtered_finite : ∀ x : P, ∃ ℱ : Set (Set P),
    ℱ.Nonempty ∧
    (∀ F ∈ ℱ, F.Nonempty ∧ F.Finite ∧ SetWayBelow F F ∧ SetWayBelow F {x}) ∧
    (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
      F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
    (⋂ F ∈ ℱ, (upperClosure F : Set P)) ⊆ Ici x

/-- Unfolding characterization of `Order.IsQuasialgebraic`. -/
@[simp, grind =]
theorem isQuasialgebraic_iff {P : Type*} [Preorder P] :
    IsQuasialgebraic P ↔
      ∀ x : P, ∃ ℱ : Set (Set P),
        ℱ.Nonempty ∧
        (∀ F ∈ ℱ, F.Nonempty ∧ F.Finite ∧ SetWayBelow F F ∧ SetWayBelow F {x}) ∧
        (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
          F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
        (⋂ F ∈ ℱ, (upperClosure F : Set P)) ⊆ Ici x :=
  ⟨fun h ↦ h.exists_filtered_finite, fun h ↦ ⟨h⟩⟩

/-- Every quasialgebraic preorder is quasicontinuous. -/
theorem IsQuasialgebraic.toIsQuasicontinuous {P : Type*} [Preorder P] (h : IsQuasialgebraic P) :
    IsQuasicontinuous P where
  exists_filtered_finite x := by
    obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ := h.exists_filtered_finite x
    exact ⟨ℱ, hℱne, fun F hF ↦ ⟨(hℱprop F hF).1, (hℱprop F hF).2.1, (hℱprop F hF).2.2.2⟩,
      hℱfilt, hℱinter⟩

/-- Every compactly generated complete lattice is quasialgebraic. -/
theorem isQuasialgebraic_of_isCompactlyGenerated {L : Type*} [CompleteLattice L]
    [IsCompactlyGenerated L] : IsQuasialgebraic L where
  exists_filtered_finite x := by
    let ℱ : Set (Set L) := (fun k : L ↦ ({k} : Set L)) '' {k : L | IsCompactElement k ∧ k ≤ x}
    refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
    · exact ⟨{⊥}, ⊥, ⟨IsCompactElement.bot, bot_le⟩, rfl⟩
    · rintro _ ⟨k, ⟨hkc, hkx⟩, rfl⟩
      refine ⟨singleton_nonempty k, finite_singleton k, ?_, ?_⟩
      · exact setWayBelow_singleton_iff.mpr hkc
      · exact setWayBelow_singleton_iff.mpr (hkc.wayBelow_of_le hkx)
    · rintro _ ⟨k₁, ⟨hk₁c, hk₁x⟩, rfl⟩ _ ⟨k₂, ⟨hk₂c, hk₂x⟩, rfl⟩
      refine ⟨{k₁ ⊔ k₂}, ⟨k₁ ⊔ k₂, ⟨hk₁c.sup hk₂c, sup_le hk₁x hk₂x⟩, rfl⟩, ?_⟩
      simp only [singleton_subset_iff, mem_inter_iff, upperClosure_singleton, UpperSet.coe_Ici,
        mem_Ici]
      exact ⟨le_sup_left, le_sup_right⟩
    · intro z hz
      simp only [mem_iInter, upperClosure_singleton, UpperSet.coe_Ici, mem_Ici, ℱ,
        forall_mem_image] at hz
      rw [← sSup_compact_le_eq x]
      exact sSup_le fun k hk ↦ hz hk

private lemma upperClosure_orderIso_image {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    (F : Set P) : (upperClosure (e '' F) : Set Q) = e '' (upperClosure F : Set P) := by
  ext y
  simp only [SetLike.mem_coe, mem_upperClosure, mem_image]
  constructor
  · rintro ⟨_, ⟨a, haF, rfl⟩, hay⟩
    exact ⟨e.symm y, ⟨a, haF, e.le_symm_apply.mpr hay⟩, e.apply_symm_apply y⟩
  · rintro ⟨x, ⟨a, haF, hax⟩, rfl⟩
    exact ⟨e a, ⟨a, haF, rfl⟩, e.monotone hax⟩

private lemma setWayBelow_orderIso_image_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (F G : Set P) :
    SetWayBelow (e '' F) (e '' G) ↔ SetWayBelow F G := by
  constructor
  · intro h D u hDne hDdir hlub ⟨g, hgG, hgu⟩
    have heDlub : IsLUB (e '' D) (e u) := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨d, hdD, rfl⟩
        exact e.monotone (hlub.1 hdD)
      · exact e.le_symm_apply.mp (hlub.2 fun d hdD ↦ e.le_symm_apply.mpr (hb ⟨d, hdD, rfl⟩))
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdF⟩ := h (e u) (hDne.image e)
      (directedOn_image.mpr (hDdir.mono fun _ _ hxy ↦ e.monotone hxy)) heDlub
      ⟨e g, ⟨g, hgG, rfl⟩, e.monotone hgu⟩
    rw [upperClosure_orderIso_image] at hdF
    obtain ⟨w, hwF, hwd⟩ := hdF
    exact ⟨d, hdD, e.injective hwd ▸ hwF⟩
  · intro h D' u' hD'ne hD'dir hlub' ⟨_, ⟨g, hgG, rfl⟩, hgu'⟩
    have hpre_lub : IsLUB (e.symm '' D') (e.symm u') := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨d', hd'D', rfl⟩
        exact e.symm.monotone (hlub'.1 hd'D')
      · exact e.symm_apply_le.mpr (hlub'.2 fun d' hd'D' ↦ e.symm_apply_le.mp (hb ⟨d', hd'D', rfl⟩))
    obtain ⟨_, ⟨d', hd'D', rfl⟩, hd'F⟩ := h (e.symm u') (hD'ne.image e.symm)
      (directedOn_image.mpr (hD'dir.mono fun _ _ hxy ↦ e.symm.monotone hxy)) hpre_lub
      ⟨g, hgG, e.le_symm_apply.mpr hgu'⟩
    refine ⟨d', hd'D', ?_⟩
    rw [upperClosure_orderIso_image]
    exact ⟨e.symm d', hd'F, e.apply_symm_apply d'⟩

private theorem isQuasicontinuous_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    [IsQuasicontinuous P] (e : P ≃o Q) : IsQuasicontinuous Q where
  exists_filtered_finite y := by
    obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ :=
      IsQuasicontinuous.exists_filtered_finite (e.symm y)
    refine ⟨(fun F : Set P ↦ e '' F) '' ℱ, hℱne.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨F, hF, rfl⟩
      obtain ⟨hFne, hFfin, hFx⟩ := hℱprop F hF
      refine ⟨hFne.image e, hFfin.image e, ?_⟩
      have hsing : e '' ({e.symm y} : Set P) = {y} := by
        ext z
        simp
      rw [← hsing]
      exact (setWayBelow_orderIso_image_iff e F {e.symm y}).mpr hFx
    · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
      obtain ⟨F₃, hF₃, hsub⟩ := hℱfilt F₁ hF₁ F₂ hF₂
      refine ⟨e '' F₃, ⟨F₃, hF₃, rfl⟩, ?_⟩
      rintro _ ⟨x, hx₃, rfl⟩
      rw [upperClosure_orderIso_image, upperClosure_orderIso_image]
      exact ⟨⟨x, (hsub hx₃).1, rfl⟩, ⟨x, (hsub hx₃).2, rfl⟩⟩
    · intro z hz
      rw [mem_iInter₂] at hz
      have hpre : e.symm z ∈ ⋂ F ∈ ℱ, (upperClosure F : Set P) := by
        rw [mem_iInter₂]
        intro F hF
        have hzF : z ∈ e '' (upperClosure F : Set P) := by
          rw [← upperClosure_orderIso_image]
          exact hz (e '' F) ⟨F, hF, rfl⟩
        obtain ⟨w, hwF, hwz⟩ := hzF
        simpa [← hwz] using hwF
      have hyz : y ≤ z := by
        simpa using e.symm_apply_le.mp (hℱinter hpre)
      exact hyz

/-- Quasicontinuity of preorders is invariant under order isomorphism. -/
theorem _root_.OrderIso.isQuasicontinuous_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : IsQuasicontinuous P ↔ IsQuasicontinuous Q :=
  ⟨fun h ↦ @isQuasicontinuous_of_orderIso P Q _ _ h e,
    fun h ↦ @isQuasicontinuous_of_orderIso Q P _ _ h e.symm⟩

private theorem isQuasialgebraic_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    [IsQuasialgebraic P] (e : P ≃o Q) : IsQuasialgebraic Q where
  exists_filtered_finite y := by
    obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ :=
      IsQuasialgebraic.exists_filtered_finite (e.symm y)
    refine ⟨(fun F : Set P ↦ e '' F) '' ℱ, hℱne.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨F, hF, rfl⟩
      obtain ⟨hFne, hFfin, hFF, hFx⟩ := hℱprop F hF
      refine ⟨hFne.image e, hFfin.image e,
        (setWayBelow_orderIso_image_iff e F F).mpr hFF, ?_⟩
      have hsing : e '' ({e.symm y} : Set P) = {y} := by
        ext z
        simp
      rw [← hsing]
      exact (setWayBelow_orderIso_image_iff e F {e.symm y}).mpr hFx
    · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
      obtain ⟨F₃, hF₃, hsub⟩ := hℱfilt F₁ hF₁ F₂ hF₂
      refine ⟨e '' F₃, ⟨F₃, hF₃, rfl⟩, ?_⟩
      rintro _ ⟨x, hx₃, rfl⟩
      rw [upperClosure_orderIso_image, upperClosure_orderIso_image]
      exact ⟨⟨x, (hsub hx₃).1, rfl⟩, ⟨x, (hsub hx₃).2, rfl⟩⟩
    · intro z hz
      rw [mem_iInter₂] at hz
      have hpre : e.symm z ∈ ⋂ F ∈ ℱ, (upperClosure F : Set P) := by
        rw [mem_iInter₂]
        intro F hF
        have hzF : z ∈ e '' (upperClosure F : Set P) := by
          rw [← upperClosure_orderIso_image]
          exact hz (e '' F) ⟨F, hF, rfl⟩
        obtain ⟨w, hwF, hwz⟩ := hzF
        simpa [← hwz] using hwF
      have hyz : y ≤ z := by
        simpa using e.symm_apply_le.mp (hℱinter hpre)
      exact hyz

/-- Quasialgebraicity of preorders is invariant under order isomorphism. -/
theorem _root_.OrderIso.isQuasialgebraic_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : IsQuasialgebraic P ↔ IsQuasialgebraic Q :=
  ⟨fun h ↦ @isQuasialgebraic_of_orderIso P Q _ _ h e,
    fun h ↦ @isQuasialgebraic_of_orderIso Q P _ _ h e.symm⟩

end Quasialgebraic

section SmythCofinalityAndHeckmannKeimel

/-- **Smyth Cofinality Lemma**: in a directed-complete poset `P`, if `ℱ` is a nonempty filtered
family of finite subsets whose upward closures intersect inside `upperClosure G`, and
`SetWayBelow F₀ G`, then some `F ∈ ℱ` satisfies `F ⊆ upperClosure F₀`. -/
theorem exists_smythPreorder_of_setWayBelow {P : Type*} [PartialOrder P]
    [IsDirectedComplete P] {ℱ : Set (Set P)} (hℱne : ℱ.Nonempty)
    (hℱfin : ∀ F ∈ ℱ, F.Finite)
    (hℱfilt : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
      F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P))
    {F₀ G : Set P} (hFG : SetWayBelow F₀ G)
    (hsub : (⋂ F ∈ ℱ, (upperClosure F : Set P)) ⊆ (upperClosure G : Set P)) :
    ∃ F ∈ ℱ, F ⊆ (upperClosure F₀ : Set P) := by
  by_contra! hnot
  let shrink : Set P → Set P := fun F ↦ F \ (upperClosure F₀ : Set P)
  let ℱ' : Set (Set P) := shrink '' ℱ
  have hℱ'ne : ℱ'.Nonempty := hℱne.image shrink
  have hℱ'fin : ∀ H ∈ ℱ', H.Finite := by
    rintro _ ⟨F, hF, rfl⟩
    exact (hℱfin F hF).sdiff
  have hℱ'elem : ∀ H ∈ ℱ', H.Nonempty := by
    rintro _ ⟨F, hF, rfl⟩
    exact sdiff_nonempty.mpr (hnot F hF)
  have hℱ'filt : ∀ H₁ ∈ ℱ', ∀ H₂ ∈ ℱ', ∃ H₃ ∈ ℱ',
      H₃ ⊆ (upperClosure H₁ : Set P) ∩ (upperClosure H₂ : Set P) := by
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    obtain ⟨F₃, hF₃, h₁₂⟩ := hℱfilt F₁ hF₁ F₂ hF₂
    refine ⟨shrink F₃, ⟨F₃, hF₃, rfl⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨w, hwF₁, hwz⟩ := mem_upperClosure.mp (h₁₂ hz.1).1
      exact mem_upperClosure.mpr
        ⟨w, ⟨hwF₁, fun hwF₀ ↦ hz.2 ((upperClosure F₀).upper hwz hwF₀)⟩, hwz⟩
    · obtain ⟨w, hwF₂, hwz⟩ := mem_upperClosure.mp (h₁₂ hz.1).2
      exact mem_upperClosure.mpr
        ⟨w, ⟨hwF₂, fun hwF₀ ↦ hz.2 ((upperClosure F₀).upper hwz hwF₀)⟩, hwz⟩
  obtain ⟨D, hDne, hDdir, hDU, hDmeet⟩ :=
    exists_directedOn_of_filtered_finite hℱ'ne hℱ'fin hℱ'filt hℱ'elem
  let u := directedSup D hDne hDdir
  have hlub : IsLUB D u := isLUB_directedSup hDne hDdir
  have hu_inter : u ∈ ⋂ F ∈ ℱ, (upperClosure F : Set P) := by
    rw [mem_iInter₂]
    intro F hF
    obtain ⟨d, hdD, hdshrink⟩ := hDmeet (shrink F) ⟨F, hF, rfl⟩
    obtain ⟨w, hw, hwd⟩ := mem_upperClosure.mp hdshrink
    exact mem_upperClosure.mpr ⟨w, hw.1, hwd.trans (hlub.1 hdD)⟩
  obtain ⟨g, hgG, hgu⟩ := mem_upperClosure.mp (hsub hu_inter)
  obtain ⟨d, hdD, hdF₀⟩ := hFG u hDne hDdir hlub ⟨g, hgG, hgu⟩
  have hdU := hDU hdD
  rw [mem_sUnion] at hdU
  obtain ⟨_, ⟨F, _, rfl⟩, hdshrink⟩ := hdU
  exact hdshrink.2 hdF₀

/-- The poset of nonempty finitely generated upper sets of a preorder `P`, ordered by reverse
inclusion (`A ≤ B ↔ B.carrier ⊆ A.carrier`). -/
@[ext] structure FinsetUpperSet (P : Type*) [Preorder P] where
  /-- The underlying upper set in `P`. -/
  carrier : Set P
  /-- Witness that `carrier` is the upper closure of a nonempty finite subset of `P`. -/
  exists_finset : ∃ F : Finset P, F.Nonempty ∧ (upperClosure (F : Set P) : Set P) = carrier

namespace FinsetUpperSet

section Preorder

variable {P : Type*} [Preorder P]

/-- Partial order on finitary upper sets given by reverse inclusion
(`A ≤ B ↔ B.carrier ⊆ A.carrier`). -/
instance instPartialOrder : PartialOrder (FinsetUpperSet P) where
  le A B := B.carrier ⊆ A.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ hAB hBC := hBC.trans hAB
  le_antisymm _ _ hAB hBA := FinsetUpperSet.ext (Subset.antisymm hBA hAB)

/-- Construct an element of `Order.FinsetUpperSet P` from a nonempty finite set `F`. -/
@[expose] def ofFinset (F : Finset P) (hF : F.Nonempty) : FinsetUpperSet P :=
  ⟨(upperClosure (F : Set P) : Set P), F, hF, rfl⟩

/-- Unfolding equation for `Order.FinsetUpperSet.ofFinset`. -/
theorem ofFinset_def (F : Finset P) (hF : F.Nonempty) :
    ofFinset F hF = ⟨(upperClosure (F : Set P) : Set P), F, hF, rfl⟩ :=
  rfl

/-- Underlying carrier of `Order.FinsetUpperSet.ofFinset`. -/
@[simp, grind =]
theorem carrier_ofFinset (F : Finset P) (hF : F.Nonempty) :
    (ofFinset F hF).carrier = (upperClosure (F : Set P) : Set P) :=
  rfl

/-- Order characterization in `Order.FinsetUpperSet P`. -/
@[simp, grind =]
theorem le_iff {A B : FinsetUpperSet P} : A ≤ B ↔ B.carrier ⊆ A.carrier :=
  Iff.rfl

/-- On generated upper sets, the order in `Order.FinsetUpperSet P` coincides with upward-closure
inclusion. -/
@[grind =]
theorem ofFinset_le_ofFinset_iff {F G : Finset P} (hF : F.Nonempty) (hG : G.Nonempty) :
    ofFinset F hF ≤ ofFinset G hG ↔ (G : Set P) ⊆ (upperClosure (F : Set P) : Set P) :=
  ⟨fun h ↦ _root_.subset_upperClosure.trans h,
    fun h ↦ upperClosure_min h (upperClosure (F : Set P)).upper⟩

end Preorder

end FinsetUpperSet

/-- **Heckmann--Keimel Approximation Bridge**: in a directed-complete poset `P`, for nonempty
finite sets `F` and `G`, `SetWayBelow (F : Set P) (G : Set P)` holds if and only if
`WayBelow` holds between their generated upper sets in `Order.FinsetUpperSet P`. -/
theorem setWayBelow_iff_wayBelow_finsetUpper {P : Type*} [PartialOrder P] [IsDirectedComplete P]
    {F G : Finset P} (hF : F.Nonempty) (hG : G.Nonempty) :
    SetWayBelow (F : Set P) (G : Set P) ↔
      WayBelow (FinsetUpperSet.ofFinset F hF) (FinsetUpperSet.ofFinset G hG) := by
  constructor
  · intro hFG 𝒟 U h𝒟ne h𝒟dir h𝒟lub hGU
    let gen : 𝒟 → Finset P := fun A ↦ A.1.exists_finset.choose
    have hgen_spec :
        ∀ A : 𝒟, (gen A).Nonempty ∧ (upperClosure (gen A : Set P) : Set P) = A.1.carrier :=
      fun A ↦ A.1.exists_finset.choose_spec
    let ℱ : Set (Set P) := Set.range fun A : 𝒟 ↦ (gen A : Set P)
    have hℱne : ℱ.Nonempty := by
      obtain ⟨A₀, hA₀⟩ := h𝒟ne
      exact ⟨(gen ⟨A₀, hA₀⟩ : Set P), mem_range_self _⟩
    have hℱfin : ∀ H ∈ ℱ, H.Finite := by
      rintro _ ⟨A, rfl⟩
      exact (gen A).finite_toSet
    have hℱfilt : ∀ H₁ ∈ ℱ, ∀ H₂ ∈ ℱ, ∃ H₃ ∈ ℱ,
        H₃ ⊆ (upperClosure H₁ : Set P) ∩ (upperClosure H₂ : Set P) := by
      rintro _ ⟨A₁, rfl⟩ _ ⟨A₂, rfl⟩
      obtain ⟨A₃, hA₃𝒟, h₁₃, h₂₃⟩ := h𝒟dir A₁.1 A₁.2 A₂.1 A₂.2
      refine ⟨(gen ⟨A₃, hA₃𝒟⟩ : Set P), mem_range_self _, fun z hz ↦ ⟨?_, ?_⟩⟩
      · rw [(hgen_spec A₁).2]
        exact h₁₃ ((hgen_spec ⟨A₃, hA₃𝒟⟩).2 ▸ _root_.subset_upperClosure hz)
      · rw [(hgen_spec A₂).2]
        exact h₂₃ ((hgen_spec ⟨A₃, hA₃𝒟⟩).2 ▸ _root_.subset_upperClosure hz)
    have hsub :
        (⋂ H ∈ ℱ, (upperClosure H : Set P)) ⊆ (upperClosure (G : Set P) : Set P) := by
      intro x hx
      rw [mem_iInter₂] at hx
      let Ix : FinsetUpperSet P :=
        ⟨Set.Ici x, {x}, Finset.singleton_nonempty x, by simp⟩
      have hIx_ub : Ix ∈ upperBounds 𝒟 := by
        intro A hA𝒟
        have hxA : x ∈ A.carrier := by
          rw [← (hgen_spec ⟨A, hA𝒟⟩).2]
          exact hx (gen ⟨A, hA𝒟⟩ : Set P) (mem_range_self _)
        intro z hxz
        rw [← (hgen_spec ⟨A, hA𝒟⟩).2] at hxA ⊢
        exact (upperClosure (gen ⟨A, hA𝒟⟩ : Set P)).upper hxz hxA
      have hUIx : Ix.carrier ⊆ U.carrier := h𝒟lub.2 hIx_ub
      exact hGU (hUIx le_rfl)
    obtain ⟨_, ⟨A, rfl⟩, hFA⟩ := exists_smythPreorder_of_setWayBelow hℱne hℱfin hℱfilt hFG hsub
    refine ⟨A.1, A.2, ?_⟩
    change A.1.carrier ⊆ (upperClosure (F : Set P) : Set P)
    rw [← (hgen_spec A).2]
    exact upperClosure_min hFA (upperClosure (F : Set P)).upper
  · intro hWB D u hDne hDdir hlub ⟨g, hgG, hgu⟩
    let pt : D → FinsetUpperSet P :=
      fun d ↦ ⟨Set.Ici d.1, {d.1}, Finset.singleton_nonempty d.1, by simp⟩
    let 𝒟 : Set (FinsetUpperSet P) := Set.range pt
    have h𝒟ne : 𝒟.Nonempty := by
      obtain ⟨d₀, hd₀⟩ := hDne
      exact ⟨pt ⟨d₀, hd₀⟩, mem_range_self _⟩
    have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
      rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩
      obtain ⟨d₃, hd₃D, hd₁₃, hd₂₃⟩ := hDdir d₁.1 d₁.2 d₂.1 d₂.2
      refine ⟨pt ⟨d₃, hd₃D⟩, mem_range_self _, ?_, ?_⟩
      · exact fun z hdz ↦ hd₁₃.trans hdz
      · exact fun z hdz ↦ hd₂₃.trans hdz
    let Iu : FinsetUpperSet P :=
      ⟨Set.Ici u, {u}, Finset.singleton_nonempty u, by simp⟩
    have h𝒟lub : IsLUB 𝒟 Iu := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨d, rfl⟩
        exact fun z huz ↦ (hlub.1 d.2).trans huz
      · intro B hB
        obtain ⟨H, hHne, hHB⟩ := B.exists_finset
        intro z huz
        rw [← hHB] at huz
        obtain ⟨b, hbH, hbz⟩ := mem_upperClosure.mp huz
        have hbB : b ∈ B.carrier := hHB ▸ _root_.subset_upperClosure hbH
        have hub : u ≤ b := hlub.2 fun d hd ↦ by
          have hsubB : B.carrier ⊆ Set.Ici d := hB (mem_range_self ⟨d, hd⟩)
          exact hsubB hbB
        exact hub.trans hbz
    have hGIu : FinsetUpperSet.ofFinset G hG ≤ Iu :=
      fun _ huz ↦ (upperClosure (G : Set P)).upper (hgu.trans huz) (_root_.subset_upperClosure hgG)
    obtain ⟨_, ⟨d, rfl⟩, hdF⟩ := hWB Iu h𝒟ne h𝒟dir h𝒟lub hGIu
    exact ⟨d.1, d.2, hdF le_rfl⟩

private lemma attachBiUnion_nonempty_and_setWayBelow {P : Type*} [Preorder P] [DecidableEq P]
    {G : Finset P} (hGne : G.Nonempty) (F : G → Finset P)
    (hF : ∀ g : G, (F g).Nonempty ∧ SetWayBelow (F g : Set P) {g.1}) :
    (G.attach.biUnion F).Nonempty ∧
      SetWayBelow ((G.attach.biUnion F : Finset P) : Set P) (G : Set P) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g₀, hg₀⟩ := hGne
    obtain ⟨f₀, hf₀⟩ := (hF ⟨g₀, hg₀⟩).1
    exact ⟨f₀, Finset.mem_biUnion.mpr ⟨⟨g₀, hg₀⟩, Finset.mem_attach G _, hf₀⟩⟩
  · refine setWayBelow_of_forall_singleton fun g hgG ↦ ?_
    refine (hF ⟨g, hgG⟩).2.mono (upperClosure_anti fun f hf ↦ ?_) _root_.subset_upperClosure
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨g, hgG⟩, Finset.mem_attach G _, hf⟩)

private lemma ofFinset_eq_of_carrier {P : Type*} [Preorder P] {A : FinsetUpperSet P}
    {F : Finset P} (hF : F.Nonempty) (hFA : (upperClosure (F : Set P) : Set P) = A.carrier) :
    FinsetUpperSet.ofFinset F hF = A :=
  FinsetUpperSet.ext hFA

/-- **Heckmann--Keimel Characterization**: a directed-complete poset `P` is quasicontinuous if
and only if `Order.FinsetUpperSet P` is a continuous preorder. -/
theorem isQuasicontinuous_iff_isContinuousPreorder_finsetUpper {P : Type*}
    [PartialOrder P] [IsDirectedComplete P] :
    IsQuasicontinuous P ↔ IsContinuousPreorder (FinsetUpperSet P) := by
  classical
  constructor
  · intro hqc
    have hfin_ex : ∀ x : P, ∃ F : Finset P, F.Nonempty ∧ SetWayBelow (F : Set P) {x} := by
      intro x
      obtain ⟨ℱ, hℱne, hℱprop, _, _⟩ := IsQuasicontinuous.exists_filtered_finite x
      obtain ⟨F, hF⟩ := hℱne
      obtain ⟨hFne, hFfin, hFx⟩ := hℱprop F hF
      exact ⟨hFfin.toFinset, by simpa [hFfin.coe_toFinset] using hFne,
        by simpa [hFfin.coe_toFinset] using hFx⟩
    have hfin_dir : ∀ (x : P) (F₁ F₂ : Finset P),
        F₁.Nonempty → SetWayBelow (F₁ : Set P) {x} →
        F₂.Nonempty → SetWayBelow (F₂ : Set P) {x} →
        ∃ F₃ : Finset P, (F₃.Nonempty ∧ SetWayBelow (F₃ : Set P) {x}) ∧
          (F₃ : Set P) ⊆ (upperClosure (F₁ : Set P) : Set P) ∧
          (F₃ : Set P) ⊆ (upperClosure (F₂ : Set P) : Set P) := by
      intro x F₁ F₂ hF₁ne hF₁x hF₂ne hF₂x
      obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ := IsQuasicontinuous.exists_filtered_finite x
      have hsub :
          (⋂ F ∈ ℱ, (upperClosure F : Set P)) ⊆ (upperClosure ({x} : Set P) : Set P) := by
        rw [upperClosure_singleton]
        exact hℱinter
      obtain ⟨G₁, hG₁, hF₁G₁⟩ := exists_smythPreorder_of_setWayBelow hℱne
        (fun F hF ↦ (hℱprop F hF).2.1) hℱfilt hF₁x hsub
      obtain ⟨G₂, hG₂, hF₂G₂⟩ := exists_smythPreorder_of_setWayBelow hℱne
        (fun F hF ↦ (hℱprop F hF).2.1) hℱfilt hF₂x hsub
      obtain ⟨G₃, hG₃, hsub₁₂⟩ := hℱfilt G₁ hG₁ G₂ hG₂
      obtain ⟨hG₃ne, hG₃fin, hG₃x⟩ := hℱprop G₃ hG₃
      refine ⟨hG₃fin.toFinset, ⟨by simpa [hG₃fin.coe_toFinset] using hG₃ne,
        by simpa [hG₃fin.coe_toFinset] using hG₃x⟩, ?_, ?_⟩
      · rw [hG₃fin.coe_toFinset]
        exact fun z hz ↦
          upperClosure_min hF₁G₁ (upperClosure (F₁ : Set P)).upper (hsub₁₂ hz).1
      · rw [hG₃fin.coe_toFinset]
        exact fun z hz ↦
          upperClosure_min hF₂G₂ (upperClosure (F₂ : Set P)).upper (hsub₁₂ hz).2
    refine ⟨fun A ↦ ?_, fun A B₁ hB₁ B₂ hB₂ ↦ ?_, fun A ↦ ⟨fun B hB ↦ ?_, fun C hC ↦ ?_⟩⟩
    · obtain ⟨G, hGne, hGA⟩ := A.exists_finset
      choose F hF using fun g : G ↦ hfin_ex g.1
      obtain ⟨hF₀ne, hF₀G⟩ := attachBiUnion_nonempty_and_setWayBelow hGne F hF
      have hWB := (setWayBelow_iff_wayBelow_finsetUpper hF₀ne hGne).mp hF₀G
      exact ⟨FinsetUpperSet.ofFinset _ hF₀ne, ofFinset_eq_of_carrier hGne hGA ▸ hWB⟩
    · obtain ⟨G, hGne, hGA⟩ := A.exists_finset
      obtain ⟨F₁, hF₁ne, hF₁B₁⟩ := B₁.exists_finset
      obtain ⟨F₂, hF₂ne, hF₂B₂⟩ := B₂.exists_finset
      have hWB₁ : SetWayBelow (F₁ : Set P) (G : Set P) :=
        (setWayBelow_iff_wayBelow_finsetUpper hF₁ne hGne).mpr
          (ofFinset_eq_of_carrier hGne hGA ▸ ofFinset_eq_of_carrier hF₁ne hF₁B₁ ▸ hB₁)
      have hWB₂ : SetWayBelow (F₂ : Set P) (G : Set P) :=
        (setWayBelow_iff_wayBelow_finsetUpper hF₂ne hGne).mpr
          (ofFinset_eq_of_carrier hGne hGA ▸ ofFinset_eq_of_carrier hF₂ne hF₂B₂ ▸ hB₂)
      choose H hH using fun g : G ↦
        hfin_dir g.1 F₁ F₂ hF₁ne (hWB₁.singleton_of_mem g.2) hF₂ne (hWB₂.singleton_of_mem g.2)
      obtain ⟨hH₀ne, hH₀G⟩ := attachBiUnion_nonempty_and_setWayBelow hGne H fun g ↦ (hH g).1
      have hB₃ : WayBelow (FinsetUpperSet.ofFinset _ hH₀ne) A :=
        ofFinset_eq_of_carrier hGne hGA ▸
          (setWayBelow_iff_wayBelow_finsetUpper hH₀ne hGne).mp hH₀G
      refine ⟨FinsetUpperSet.ofFinset _ hH₀ne, hB₃, ?_, ?_⟩
      · intro z hz
        rw [← hF₁B₁]
        obtain ⟨w, hw, hwz⟩ := mem_upperClosure.mp hz
        rw [Finset.coe_biUnion, mem_iUnion₂] at hw
        obtain ⟨g, _, hwHg⟩ := hw
        exact (upperClosure (F₁ : Set P)).upper hwz ((hH g).2.1 hwHg)
      · intro z hz
        rw [← hF₂B₂]
        obtain ⟨w, hw, hwz⟩ := mem_upperClosure.mp hz
        rw [Finset.coe_biUnion, mem_iUnion₂] at hw
        obtain ⟨g, _, hwHg⟩ := hw
        exact (upperClosure (F₂ : Set P)).upper hwz ((hH g).2.2 hwHg)
    · obtain ⟨G, hGne, hGA⟩ := A.exists_finset
      obtain ⟨F, hFne, hFB⟩ := B.exists_finset
      have hFG : SetWayBelow (F : Set P) (G : Set P) :=
        (setWayBelow_iff_wayBelow_finsetUpper hFne hGne).mpr
          (ofFinset_eq_of_carrier hGne hGA ▸ ofFinset_eq_of_carrier hFne hFB ▸ hB)
      change A.carrier ⊆ B.carrier
      rw [← hGA, ← hFB]
      exact upperClosure_min hFG.subset_upperClosure (upperClosure (F : Set P)).upper
    · obtain ⟨G, hGne, hGA⟩ := A.exists_finset
      change C.carrier ⊆ A.carrier
      rw [← hGA]
      intro c hcC
      by_contra hcG
      have hnot_g : ∀ g : G, ∃ F : Finset P,
          (F.Nonempty ∧ SetWayBelow (F : Set P) {g.1}) ∧
            c ∉ (upperClosure (F : Set P) : Set P) := by
        intro g
        obtain ⟨ℱg, _, hℱgprop, _, hℱginter⟩ := IsQuasicontinuous.exists_filtered_finite g.1
        by_contra! hall
        have hcIci : c ∈ Set.Ici g.1 := by
          refine hℱginter (mem_iInter₂.mpr fun F hF ↦ ?_)
          obtain ⟨hFne, hFfin, hFg⟩ := hℱgprop F hF
          have hmem := hall hFfin.toFinset
            ⟨by simpa [hFfin.coe_toFinset] using hFne, by simpa [hFfin.coe_toFinset] using hFg⟩
          rwa [hFfin.coe_toFinset] at hmem
        exact hcG (mem_upperClosure.mpr ⟨g.1, g.2, hcIci⟩)
      choose F hF hFc using hnot_g
      obtain ⟨hF₀ne, hF₀G⟩ := attachBiUnion_nonempty_and_setWayBelow hGne F hF
      have hWB : WayBelow (FinsetUpperSet.ofFinset _ hF₀ne) A :=
        ofFinset_eq_of_carrier hGne hGA ▸
          (setWayBelow_iff_wayBelow_finsetUpper hF₀ne hGne).mp hF₀G
      have hcF₀ : c ∈ (upperClosure ((G.attach.biUnion F : Finset P) : Set P) : Set P) :=
        hC hWB hcC
      obtain ⟨f, hfF₀, hfc⟩ := mem_upperClosure.mp hcF₀
      rw [Finset.mem_coe, Finset.mem_biUnion] at hfF₀
      obtain ⟨g, _, hfg⟩ := hfF₀
      exact hFc g (mem_upperClosure.mpr ⟨f, hfg, hfc⟩)
  · intro hc
    refine ⟨fun x ↦ ?_⟩
    let Ax := FinsetUpperSet.ofFinset {x} (Finset.singleton_nonempty x)
    let ℱ : Set (Set P) :=
      {S : Set P | ∃ F : Finset P, ∃ hF : F.Nonempty,
        S = (F : Set P) ∧ WayBelow (FinsetUpperSet.ofFinset F hF) Ax}
    refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
    · obtain ⟨B, hBA⟩ := IsContinuousPreorder.nonempty_wayBelow Ax
      obtain ⟨F, hFne, hFB⟩ := B.exists_finset
      exact ⟨(F : Set P), F, hFne, rfl, ofFinset_eq_of_carrier hFne hFB ▸ hBA⟩
    · rintro _ ⟨F, hFne, rfl, hFAx⟩
      have hFx : SetWayBelow (F : Set P) {x} := by
        simpa using (setWayBelow_iff_wayBelow_finsetUpper hFne (Finset.singleton_nonempty x)).mpr
          (by simpa using hFAx)
      exact ⟨Finset.coe_nonempty.mpr hFne, F.finite_toSet, hFx⟩
    · rintro _ ⟨F₁, hF₁ne, rfl, hF₁Ax⟩ _ ⟨F₂, hF₂ne, rfl, hF₂Ax⟩
      obtain ⟨B₃, hB₃Ax, h₁₃, h₂₃⟩ :=
        IsContinuousPreorder.directedOn_wayBelow Ax _ hF₁Ax _ hF₂Ax
      obtain ⟨F₃, hF₃ne, hF₃B₃⟩ := B₃.exists_finset
      refine ⟨(F₃ : Set P), ⟨F₃, hF₃ne, rfl, ofFinset_eq_of_carrier hF₃ne hF₃B₃ ▸ hB₃Ax⟩,
        fun z hz ↦ ⟨?_, ?_⟩⟩
      · exact h₁₃ (hF₃B₃ ▸ _root_.subset_upperClosure hz)
      · exact h₂₃ (hF₃B₃ ▸ _root_.subset_upperClosure hz)
    · intro z hz
      rw [mem_iInter₂] at hz
      let Az := FinsetUpperSet.ofFinset {z} (Finset.singleton_nonempty z)
      have hAxAz : Ax ≤ Az := by
        refine (IsContinuousPreorder.isLUB_wayBelow Ax).2 fun B hBAx ↦ ?_
        obtain ⟨F, hFne, hFB⟩ := B.exists_finset
        have hzF : z ∈ (upperClosure (F : Set P) : Set P) :=
          hz (F : Set P) ⟨F, hFne, rfl, ofFinset_eq_of_carrier hFne hFB ▸ hBAx⟩
        intro w hzw
        rw [← hFB]
        exact (upperClosure (F : Set P)).upper (by simpa [Az] using hzw) hzF
      simpa [Ax] using
        hAxAz (_root_.subset_upperClosure (Finset.mem_coe.mpr (Finset.mem_singleton_self z)))

end SmythCofinalityAndHeckmannKeimel

section QuasicontinuousFrame

/-- Every quasicontinuous frame is a continuous complete lattice. -/
theorem isContinuousPreorder_of_isQuasicontinuous_of_frame {L : Type*} [Order.Frame L]
    [IsQuasicontinuous L] : IsContinuousPreorder L := by
  have hmc : IsMeetContinuous L := by
    rw [isMeetContinuous_iff_isLUB_inf]
    intro x D u hDne hDdir hDlub
    have hsup : x ⊓ u = sSup ((fun d ↦ x ⊓ d) '' D) := by
      rw [← hDlub.sSup_eq, inf_sSup_eq, sSup_image]
    rw [hsup]
    exact isLUB_sSup _
  exact isContinuousPreorder_of_isQuasicontinuous_of_isMeetContinuous

end QuasicontinuousFrame

end Order

namespace Topology

namespace IsScott

/-- In a quasicontinuous directed-complete poset equipped with the Scott topology, if
`Order.SetWayBelow F {x}`, then `x` lies in the Scott-interior of `upperClosure F`. -/
theorem mem_interior_upperClosure_of_setWayBelow {P : Type*} [Preorder P]
    [Order.IsDirectedComplete P] [Order.IsQuasicontinuous P]
    [TopologicalSpace P] [IsScott P Set.univ] {F : Set P} {x : P}
    (hFx : Order.SetWayBelow F {x}) :
    x ∈ interior (upperClosure F : Set P) := by
  have hopen : IsOpen {z : P | Order.SetWayBelow F {z}} := by
    have htop := ‹IsScott P Set.univ›.topology_eq
    exact (TopologicalSpace.ext_iff.mp htop _).mpr (isOpen_setOf_setWayBelow F)
  exact mem_interior.mpr ⟨{z : P | Order.SetWayBelow F {z}},
    fun _ hy ↦ hy.subset_upperClosure (mem_singleton _), hopen, hFx⟩

end IsScott

end Topology

namespace Order

section Witnesses

/-- Non-vacuity witness: `Bool` is a quasialgebraic preorder. -/
theorem isQuasialgebraic_bool : IsQuasialgebraic Bool :=
  isQuasialgebraic_of_isCompactlyGenerated

/-- Non-vacuity witness: the three-element chain `Fin 3` is a quasialgebraic preorder. -/
theorem isQuasialgebraic_fin_three : IsQuasialgebraic (Fin 3) :=
  isQuasialgebraic_of_isCompactlyGenerated

end Witnesses

end Order
