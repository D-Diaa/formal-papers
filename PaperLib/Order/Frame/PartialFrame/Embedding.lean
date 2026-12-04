module

public import PaperLib.Order.Frame.Subframe
public import PaperLib.Order.Frame.PartialFrame.Congruence
public import PaperLib.Order.Frame.PartialFrame.FreeFrame

/-!
# Embedding of the Free Frame into the Congruence Frame

Establishes the explicit directed-union identity for joins of closed `\mathcal{S}`-congruences
over an `\mathcal{S}`-ideal (`PaperLib.Order.SCongruence.mem_iSup_nabla_of_sIdeal`), the explicit
lower-set formula for the covariant functorial action `PaperLib.Order.SIdeal.map`
(`PaperLib.Order.SIdeal.mem_map_iff`), and the canonical frame embedding
`PaperLib.Order.SIdeal.toCongruence` (`e_L : \mathcal{H}_{\mathcal{S}} L \to
\mathcal{C}_{\mathcal{S}} L`) identifying the free frame over a partial frame `L` with a subframe
of its congruence frame, together with concrete examples on `Set ℕ` and `Fin 3` illustrating
non-degeneracy and non-surjectivity.

## Main definitions

- `PaperLib.Order.SIdeal.toCongruence`, `PaperLib.Order.SIdeal.toCongruenceRangeOrderIso`:
  canonical frame homomorphism `PaperLib.Order.SIdeal S L → PaperLib.Order.SCongruence S L`
  extending `PaperLib.Order.SCongruence.nabla` and the order isomorphism onto its range subframe.

## Main results

- `PaperLib.Order.SCongruence.mem_iSup_nabla_of_sIdeal`,
  `PaperLib.Order.SCongruence.coe_iSup_nabla_of_sIdeal`: for any `I : PaperLib.Order.SIdeal S L`,
  the congruence join `⨆ x ∈ I, PaperLib.Order.SCongruence.nabla x` coincides with the
  set-theoretic union `⋃ x ∈ I, (PaperLib.Order.SCongruence.nabla x : Set (L × L))`.
- `PaperLib.Order.SIdeal.mem_map_iff`, `PaperLib.Order.SIdeal.coe_map`: explicit membership formula
  `y ∈ PaperLib.Order.SIdeal.map h I ↔ ∃ x ∈ I, y ≤ h x` for the covariant functorial action along
  `h : PaperLib.Order.PartialFrameHom S L M`.
- `PaperLib.Order.SIdeal.toCongruence_le_iff`, `PaperLib.Order.SIdeal.toCongruence_injective`,
  `PaperLib.Order.SIdeal.toCongruence_eq_iff`, `PaperLib.Order.SIdeal.toCongruence_isDense`,
  `PaperLib.Order.SIdeal.toCongruence_unique`: order-reflection, injectivity, density, and
  uniqueness of `PaperLib.Order.SIdeal.toCongruence`.
- `PaperLib.Order.SIdeal.toCongruence_finiteNat_ne_top`,
  `PaperLib.Order.SIdeal.toCongruence_finiteNat_ne_bot`,
  `PaperLib.Order.SIdeal.not_mem_range_toCongruence_delta_one_fin_three`: concrete examples for
  `PaperLib.Order.SIdeal.toCongruence` on `Set ℕ` and non-surjectivity on `Fin 3`.

## References

- A. Schauerte and J. Frith, *Partial frames, their free frames and their congruence frames*,
  Electronic Notes in Theoretical Informatics and Computer Science (2023),
  DOI `10.46298/entics.10459`.
- J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Frontiers in Mathematics,
  Birkhäuser Basel (2011), ISBN `978-3-0348-0153-9`.
-/

public section

universe u

namespace PaperLib
namespace Order

section RefinementLift

private def sIdealTopSubsemilattice {S : SelectionFunction.{u}} {L : Type u}
    [DistribLattice L] [BoundedOrder L] [PartialFrame S L] (I : SIdeal S L) :
    InfTopSubsemilattice L where
  carrier := (I : Set L) ∪ {⊤}
  top_mem' := Set.mem_union_right _ (Set.mem_singleton _)
  inf_mem' := by
    rintro x y (hx | hx) (hy | hy)
    · exact Set.mem_union_left _ (I.inf_mem_left y hx)
    · rw [Set.mem_singleton_iff.mp hy, inf_top_eq]
      exact Set.mem_union_left _ hx
    · rw [Set.mem_singleton_iff.mp hx, top_inf_eq]
      exact Set.mem_union_left _ hy
    · rw [Set.mem_singleton_iff.mp hx, top_inf_eq]
      exact Set.mem_union_right _ hy

private lemma exists_mem_sIdeal_forall_le_map {S : SelectionFunction.{u}} {L M : Type u}
    [DistribLattice L] [BoundedOrder L] [PartialFrame S L] [SemilatticeInf M] [OrderTop M]
    (I : SIdeal S L) (f : InfTopHom L M) {U : Set M} (hUsel : U ∈ S.selected M)
    (hU : ∀ u ∈ U, ∃ x ∈ I, u ≤ f x) : ∃ z ∈ I, ∀ u ∈ U, u ≤ f z := by
  let I₁ : InfTopSubsemilattice L := sIdealTopSubsemilattice I
  let f₁ : InfTopHom I₁ M := f.comp I₁.subtype
  have hUY : ∀ u ∈ U, ∃ y ∈ f '' (I : Set L), u ≤ y := fun u hu ↦ by
    obtain ⟨x, hxI, hux⟩ := hU u hu
    exact ⟨f x, ⟨x, hxI, rfl⟩, hux⟩
  obtain ⟨C, hCsel, hCY, hUC⟩ := S.refinement hUY hUsel
  have hCrange : C ⊆ Set.range f₁ := fun c hc ↦ by
    obtain ⟨x, hxI, rfl⟩ := hCY hc
    exact ⟨⟨x, Set.mem_union_left _ hxI⟩, rfl⟩
  obtain ⟨G, hGsel, hGC⟩ := S.exists_preimage_mem f₁ hCrange hCsel
  have hG'sel : ((I₁.subtype : I₁ → L) '' G) ∈ S.selected L := S.image_mem I₁.subtype hGsel
  classical
  by_cases htop : (⊤ : I₁) ∈ G
  · have htopC : (⊤ : M) ∈ C := by
      rw [← hGC, ← map_top f₁]
      exact ⟨⊤, htop, rfl⟩
    obtain ⟨z, hzI, hz⟩ := hCY htopC
    exact ⟨z, hzI, fun _ _ ↦ le_top.trans_eq hz.symm⟩
  · have hG'sub : (I₁.subtype : I₁ → L) '' G ⊆ (I : Set L) := by
      rintro _ ⟨x, hxG, rfl⟩
      have hxmem : (x : L) ∈ (I : Set L) ∪ {⊤} := x.2
      rcases hxmem with hxI | hxtop
      · exact hxI
      · exfalso
        apply htop
        have hxeq : x = ⊤ := Subtype.ext
          ((Set.mem_singleton_iff.mp hxtop).trans (InfTopSubsemilattice.val_top I₁).symm)
        rwa [← hxeq]
    refine ⟨PartialFrame.sJoin ((I₁.subtype : I₁ → L) '' G), I.sJoin_mem hG'sub hG'sel,
      fun u huU ↦ ?_⟩
    obtain ⟨c, hcC, huc⟩ := hUC u huU
    rw [← hGC] at hcC
    obtain ⟨g, hgG, rfl⟩ := hcC
    have hgle : I₁.subtype g ≤ PartialFrame.sJoin ((I₁.subtype : I₁ → L) '' G) :=
      PartialFrame.le_sJoin hG'sel ⟨g, hgG, rfl⟩
    exact huc.trans (OrderHomClass.mono f hgle)

end RefinementLift

namespace SCongruence

section IdealJoin

variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

private def supLeftInfTopHom (b : L) : InfTopHom L L where
  toFun x := b ⊔ x
  map_inf' x y := sup_inf_left b x y
  map_top' := sup_top_eq b

private lemma supLeftInfTopHom_apply (b x : L) : supLeftInfTopHom b x = b ⊔ x := rfl

private lemma sJoin_le_sup_of_subset_biUnion_nabla {I : SIdeal S L}
    {A : Set (L × L)} (hA : A ⊆ ⋃ x ∈ I, (nabla (S := S) x : Set (L × L)))
    (hfst : Prod.fst '' A ∈ S.selected L) (hsnd : Prod.snd '' A ∈ S.selected L) :
    ∃ z ∈ I, PartialFrame.sJoin (Prod.fst '' A) ≤
      PartialFrame.sJoin (Prod.snd '' A) ⊔ z := by
  let b : L := PartialFrame.sJoin (Prod.snd '' A)
  have hU : ∀ u ∈ Prod.fst '' A, ∃ x ∈ I, u ≤ supLeftInfTopHom b x := by
    rintro _ ⟨p, hpA, rfl⟩
    obtain ⟨x, hxI, hpx⟩ := Set.mem_iUnion₂.mp (hA hpA)
    have hpx' : p.1 ⊔ x = p.2 ⊔ x := mem_nabla.mp hpx
    have hp2b : p.2 ≤ b := PartialFrame.le_sJoin hsnd ⟨p, hpA, rfl⟩
    refine ⟨x, hxI, ?_⟩
    rw [supLeftInfTopHom_apply]
    exact le_sup_left.trans (hpx'.le.trans (sup_le_sup_right hp2b x))
  obtain ⟨z, hzI, hz⟩ := exists_mem_sIdeal_forall_le_map I (supLeftInfTopHom b) hfst hU
  exact ⟨z, hzI, PartialFrame.sJoin_le hfst fun u hu ↦
    by simpa [supLeftInfTopHom_apply] using hz u hu⟩

/-- Directed-union identity for joins of closed congruences over an `\mathcal{S}`-ideal:
`(a, b) ∈ ⨆ x ∈ I, \nabla_x ↔ ∃ x ∈ I, (a, b) ∈ \nabla_x`. -/
theorem mem_iSup_nabla_of_sIdeal {I : SIdeal S L} {a b : L} :
    (a, b) ∈ (⨆ x ∈ I, nabla (S := S) x) ↔ ∃ x ∈ I, (a, b) ∈ nabla (S := S) x := by
  let sigma : SCongruence S L :=
    { carrier := ⋃ x ∈ I, (nabla (S := S) x : Set (L × L))
      refl' := fun c ↦ Set.mem_iUnion₂.mpr ⟨⊥, I.bot_mem, (nabla (S := S) ⊥).refl c⟩
      symm' := fun h ↦ by
        obtain ⟨x, hxI, hx⟩ := Set.mem_iUnion₂.mp h
        exact Set.mem_iUnion₂.mpr ⟨x, hxI, (nabla x).symm hx⟩
      trans' := fun hab hbc ↦ by
        obtain ⟨x, hxI, hx⟩ := Set.mem_iUnion₂.mp hab
        obtain ⟨y, hyI, hy⟩ := Set.mem_iUnion₂.mp hbc
        exact Set.mem_iUnion₂.mpr ⟨x ⊔ y, I.sup_mem hxI hyI,
          (nabla (x ⊔ y)).trans (nabla_mono le_sup_left hx) (nabla_mono le_sup_right hy)⟩
      inf' := fun hab hcd ↦ by
        obtain ⟨x, hxI, hx⟩ := Set.mem_iUnion₂.mp hab
        obtain ⟨y, hyI, hy⟩ := Set.mem_iUnion₂.mp hcd
        exact Set.mem_iUnion₂.mpr ⟨x ⊔ y, I.sup_mem hxI hyI,
          (nabla (x ⊔ y)).inf_mem (nabla_mono le_sup_left hx) (nabla_mono le_sup_right hy)⟩
      sJoin' := fun {A} hA hfst hsnd ↦ by
        obtain ⟨z₁, hz₁I, hz₁⟩ := sJoin_le_sup_of_subset_biUnion_nabla hA hfst hsnd
        let A' : Set (L × L) := Prod.swap '' A
        have hA' : A' ⊆ ⋃ x ∈ I, (nabla (S := S) x : Set (L × L)) := by
          rintro _ ⟨p, hpA, rfl⟩
          obtain ⟨x, hxI, hpx⟩ := Set.mem_iUnion₂.mp (hA hpA)
          exact Set.mem_iUnion₂.mpr ⟨x, hxI, (nabla x).symm hpx⟩
        have hfst' : Prod.fst '' A' = Prod.snd '' A := by rw [Set.image_image]; rfl
        have hsnd' : Prod.snd '' A' = Prod.fst '' A := by rw [Set.image_image]; rfl
        obtain ⟨z₂, hz₂I, hz₂⟩ :=
          sJoin_le_sup_of_subset_biUnion_nabla hA' (hfst' ▸ hsnd) (hsnd' ▸ hfst)
        rw [hfst', hsnd'] at hz₂
        refine Set.mem_iUnion₂.mpr ⟨z₁ ⊔ z₂, I.sup_mem hz₁I hz₂I, mem_nabla.mpr ?_⟩
        refine le_antisymm ?_ ?_
        · exact sup_le (hz₁.trans (sup_le_sup_left le_sup_left _)) le_sup_right
        · exact sup_le (hz₂.trans (sup_le_sup_left le_sup_right _)) le_sup_right }
  have hEq : (⨆ x ∈ I, nabla (S := S) x) = sigma := by
    refine le_antisymm (iSup₂_le fun x hxI _ hp ↦ Set.mem_iUnion₂.mpr ⟨x, hxI, hp⟩) ?_
    intro p hp
    obtain ⟨x, hxI, hx⟩ := Set.mem_iUnion₂.mp hp
    exact le_biSup (fun y ↦ nabla (S := S) y) hxI hx
  have hmem : (a, b) ∈ sigma ↔ (a, b) ∈ ⋃ x ∈ I, (nabla (S := S) x : Set (L × L)) := Iff.rfl
  rw [hEq, hmem]
  simp only [Set.mem_iUnion₂, SetLike.mem_coe, exists_prop]

/-- Carrier description of `⨆ x ∈ I, PaperLib.Order.SCongruence.nabla x` as a set-theoretic
union. -/
theorem coe_iSup_nabla_of_sIdeal (I : SIdeal S L) :
    ((⨆ x ∈ I, nabla (S := S) x : SCongruence S L) : Set (L × L)) =
      ⋃ x ∈ I, (nabla (S := S) x : Set (L × L)) := by
  ext ⟨a, b⟩
  simp only [SetLike.mem_coe, Set.mem_iUnion₂, mem_iSup_nabla_of_sIdeal, exists_prop]

end IdealJoin

end SCongruence

namespace SIdeal

section FunctorialityFormula

variable {S : SelectionFunction.{u}} {L M : Type u}
  [DistribLattice L] [BoundedOrder L] [PartialFrame S L]
  [DistribLattice M] [BoundedOrder M] [PartialFrame S M]

/-- Explicit membership characterization of `PaperLib.Order.SIdeal.map h I`:
`y ∈ map h I ↔ ∃ x ∈ I, y ≤ h x`. -/
theorem mem_map_iff {h : PartialFrameHom S L M} {I : SIdeal S L} {y : M} :
    y ∈ map h I ↔ ∃ x ∈ I, y ≤ h x := by
  let K : SIdeal S M :=
    { carrier := {y : M | ∃ x ∈ I, y ≤ h x}
      nonempty' := ⟨⊥, ⊥, I.bot_mem, bot_le⟩
      lower' := fun _ _ hab ⟨x, hxI, hbx⟩ ↦ ⟨x, hxI, hab.trans hbx⟩
      sJoin_mem' := fun {U} hU hUsel ↦ by
        obtain ⟨z, hzI, hz⟩ := exists_mem_sIdeal_forall_le_map I (h : InfTopHom L M) hUsel hU
        exact ⟨z, hzI, PartialFrame.sJoin_le hUsel hz⟩ }
  have hEq : map h I = K := by
    refine le_antisymm ?_ ?_
    · rw [map_apply]
      exact iSup₂_le fun x hxI ↦ principal_le_iff.mpr ⟨x, hxI, le_rfl⟩
    · intro z ⟨x, hxI, hzx⟩
      rw [map_apply]
      exact (⨆ u ∈ I, principal S (h u)).lower hzx
        (le_biSup (fun u ↦ principal S (h u)) hxI (mem_principal_self (h x)))
  rw [hEq]
  exact Iff.rfl

/-- Carrier description of `PaperLib.Order.SIdeal.map h I` as `{y : M | ∃ x ∈ I, y ≤ h x}`. -/
theorem coe_map {h : PartialFrameHom S L M} (I : SIdeal S L) :
    (map h I : Set M) = {y : M | ∃ x ∈ I, y ≤ h x} :=
  Set.ext fun _ ↦ mem_map_iff

end FunctorialityFormula

section CongruenceEmbedding

variable (S : SelectionFunction.{u}) (L : Type u)
  [DistribLattice L] [BoundedOrder L] [PartialFrame S L]

/-- The canonical frame embedding `e_L : PaperLib.Order.SIdeal S L → PaperLib.Order.SCongruence S L`
extending `PaperLib.Order.SCongruence.nablaHom S L` along `PaperLib.Order.SIdeal.principalHom S L`.
-/
@[expose] noncomputable def toCongruence : FrameHom (SIdeal S L) (SCongruence S L) :=
  lift (SCongruence.nablaHom S L)

variable {S L}

/-- Unfolding equation for `PaperLib.Order.SIdeal.toCongruence`. -/
theorem toCongruence_def :
    toCongruence S L = lift (SCongruence.nablaHom S L) := rfl

/-- `PaperLib.Order.SIdeal.toCongruence` sends each principal `\mathcal{S}`-ideal `principal S a` to
the closed congruence `\nabla_a`. -/
@[simp, grind =] theorem toCongruence_principal (a : L) :
    toCongruence S L (principal S a) = SCongruence.nabla a := by
  rw [toCongruence_def, lift_principal, SCongruence.nablaHom_apply]

/-- Evaluation formula `toCongruence S L I = ⨆ x ∈ I, SCongruence.nabla x`. -/
theorem toCongruence_apply (I : SIdeal S L) :
    toCongruence S L I = ⨆ x ∈ I, SCongruence.nabla x := by
  rw [toCongruence_def, lift_apply]
  simp only [SCongruence.nablaHom_apply]

/-- Carrier description of `PaperLib.Order.SIdeal.toCongruence S L I` as the set-theoretic union
`⋃ x ∈ I, (SCongruence.nabla x : Set (L × L))`. -/
theorem coe_toCongruence (I : SIdeal S L) :
    ((toCongruence S L I : SCongruence S L) : Set (L × L)) =
      ⋃ x ∈ I, (SCongruence.nabla (S := S) x : Set (L × L)) := by
  rw [toCongruence_apply, SCongruence.coe_iSup_nabla_of_sIdeal]

/-- Membership characterization `(a, b) ∈ toCongruence S L I ↔ ∃ x ∈ I, a ⊔ x = b ⊔ x`. -/
theorem mem_toCongruence {I : SIdeal S L} {a b : L} :
    (a, b) ∈ toCongruence S L I ↔ ∃ x ∈ I, a ⊔ x = b ⊔ x := by
  rw [toCongruence_apply, SCongruence.mem_iSup_nabla_of_sIdeal]
  simp only [SCongruence.mem_nabla]

/-- Composition compatibility of `PaperLib.Order.SIdeal.toCongruence` with
`PaperLib.Order.SIdeal.principalHom` and `PaperLib.Order.SCongruence.nablaHom`. -/
theorem toCongruence_comp_principalHom :
    PartialFrameHom.comp (FrameHom.toPartialFrameHom (toCongruence S L) S) (principalHom S L) =
      SCongruence.nablaHom S L := by
  rw [toCongruence_def, lift_comp_principalHom]

/-- Uniqueness of `PaperLib.Order.SIdeal.toCongruence`: any frame homomorphism
`SIdeal S L → SCongruence S L` agreeing with `PaperLib.Order.SCongruence.nabla` on principal
`\mathcal{S}`-ideals equals `PaperLib.Order.SIdeal.toCongruence S L`. -/
theorem toCongruence_unique (g : FrameHom (SIdeal S L) (SCongruence S L))
    (hg : ∀ a : L, g (principal S a) = SCongruence.nabla a) :
    g = toCongruence S L := by
  rw [toCongruence_def]
  exact lift_unique (SCongruence.nablaHom S L) g fun a ↦
    (hg a).trans (SCongruence.nablaHom_apply S L a).symm

/-- `PaperLib.Order.SIdeal.toCongruence S L` is order-preserving and order-reflecting. -/
theorem toCongruence_le_iff {I J : SIdeal S L} :
    toCongruence S L I ≤ toCongruence S L J ↔ I ≤ J := by
  refine ⟨fun h a haI ↦ ?_, fun h ↦ OrderHomClass.mono (toCongruence S L) h⟩
  have hmem : (⊥, a) ∈ toCongruence S L I := mem_toCongruence.mpr ⟨a, haI, by simp⟩
  obtain ⟨y, hyJ, hy⟩ := mem_toCongruence.mp (h hmem)
  rw [bot_sup_eq] at hy
  exact J.lower (le_sup_left.trans_eq hy.symm) hyJ

/-- The canonical frame homomorphism `PaperLib.Order.SIdeal.toCongruence S L` is injective. -/
theorem toCongruence_injective : Function.Injective (toCongruence S L) :=
  fun _ _ h ↦ le_antisymm (toCongruence_le_iff.mp h.le) (toCongruence_le_iff.mp h.ge)

/-- Equality characterization for `PaperLib.Order.SIdeal.toCongruence S L`. -/
@[simp] theorem toCongruence_eq_iff {I J : SIdeal S L} :
    toCongruence S L I = toCongruence S L J ↔ I = J :=
  toCongruence_injective.eq_iff

/-- `PaperLib.Order.SIdeal.toCongruence S L` is dense (`toCongruence S L I = ⊥ → I = ⊥`). -/
theorem toCongruence_isDense {I : SIdeal S L} :
    toCongruence S L I = ⊥ → I = ⊥ := by
  intro h
  rw [← map_bot (toCongruence S L)] at h
  exact toCongruence_injective h

variable (S L) in
/-- Order isomorphism (and frame isomorphism) identifying `PaperLib.Order.SIdeal S L` with the
range subframe `(PaperLib.Order.SIdeal.toCongruence S L).range` inside
`PaperLib.Order.SCongruence S L`. -/
@[expose] noncomputable def toCongruenceRangeOrderIso :
    SIdeal S L ≃o (toCongruence S L).range where
  toFun := (toCongruence S L).rangeRestrict
  invFun := (toCongruence S L).rangeRestrict.rightAdjoint
  left_inv := (toCongruence S L).rangeRestrict.forall_le_iff_rightAdjoint_apply_eq.mp
    fun _ _ h ↦ toCongruence_le_iff.mp h
  right_inv := (toCongruence S L).rangeRestrict.surjective_iff_apply_rightAdjoint_eq.mp
    (toCongruence S L).rangeRestrict_surjective
  map_rel_iff' := toCongruence_le_iff

/-- Forward evaluation formula for `PaperLib.Order.SIdeal.toCongruenceRangeOrderIso`. -/
@[simp, grind =] theorem toCongruenceRangeOrderIso_apply (I : SIdeal S L) :
    toCongruenceRangeOrderIso S L I = (toCongruence S L).rangeRestrict I := rfl

/-- Inverse evaluation formula for `PaperLib.Order.SIdeal.toCongruenceRangeOrderIso` on range
elements. -/
@[simp, grind =] theorem toCongruenceRangeOrderIso_symm_apply (I : SIdeal S L) :
    (toCongruenceRangeOrderIso S L).symm ((toCongruence S L).rangeRestrict I) = I :=
  (toCongruenceRangeOrderIso S L).symm_apply_apply I

/-- Recovering the underlying congruence of `(toCongruenceRangeOrderIso S L).symm θ`. -/
@[simp, grind =] theorem toCongruence_toCongruenceRangeOrderIso_symm
    (θ : (toCongruence S L).range) :
    toCongruence S L ((toCongruenceRangeOrderIso S L).symm θ) = θ :=
  Subtype.ext_iff.mp ((toCongruenceRangeOrderIso S L).apply_symm_apply θ)

end CongruenceEmbedding

section Examples

/-- `PaperLib.Order.SIdeal.toCongruence` sends the non-principal
`SelectionFunction.finite`-ideal `PaperLib.Order.SIdeal.finiteNat` of `Set ℕ` strictly below
`⊤`. -/
theorem toCongruence_finiteNat_ne_top :
    toCongruence SelectionFunction.finite.{0} (Set ℕ) finiteNat ≠ ⊤ := by
  intro htop
  rw [← map_top (toCongruence SelectionFunction.finite.{0} (Set ℕ)), toCongruence_eq_iff] at htop
  have huniv : (Set.univ : Set ℕ) ∈ finiteNat := htop.symm ▸ mem_top Set.univ
  exact Set.infinite_univ huniv

/-- `PaperLib.Order.SIdeal.toCongruence` sends `PaperLib.Order.SIdeal.finiteNat` strictly above
`⊥`. -/
theorem toCongruence_finiteNat_ne_bot :
    toCongruence SelectionFunction.finite.{0} (Set ℕ) finiteNat ≠ ⊥ := by
  intro hbot
  have hfin : finiteNat = ⊥ := toCongruence_isDense hbot
  have h0 : ({0} : Set ℕ) ∈ finiteNat := Set.finite_singleton 0
  rw [hfin, mem_bot] at h0
  exact Set.singleton_ne_empty 0 h0

/-- The open congruence `PaperLib.Order.SCongruence.delta 1` on `Fin 3` does not lie in the
range of `PaperLib.Order.SIdeal.toCongruence SelectionFunction.finite (Fin 3)`, showing that the
free-frame embedding into the congruence frame is not surjective in general. -/
theorem not_mem_range_toCongruence_delta_one_fin_three :
    SCongruence.delta (S := SelectionFunction.finite.{0}) (1 : Fin 3) ∉
      (toCongruence SelectionFunction.finite.{0} (Fin 3)).range := by
  rw [_root_.FrameHom.mem_range]
  rintro ⟨I, hI⟩
  have h12 : ((1 : Fin 3), (2 : Fin 3)) ∈ toCongruence SelectionFunction.finite.{0} (Fin 3) I := by
    rw [hI, SCongruence.mem_delta]
    decide
  obtain ⟨x, hxI, hx⟩ := mem_toCongruence.mp h12
  have hx2 : x = 2 := by
    match x with
    | 0 => exact absurd hx (by decide)
    | 1 => exact absurd hx (by decide)
    | 2 => rfl
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ toCongruence SelectionFunction.finite.{0} (Fin 3) I :=
    mem_toCongruence.mpr ⟨x, hxI, by rw [hx2]; decide⟩
  rw [hI, SCongruence.mem_delta] at h01
  exact absurd h01 (by decide)

end Examples

end SIdeal

end Order
end PaperLib
