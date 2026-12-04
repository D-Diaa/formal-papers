module

public import PaperLib.Topology.Sheaves.GTopology.Homeomorph
public import PaperLib.Topology.Sheaves.GTopology.LocalContinuity

/-!
# Admissible Open Embeddings of G-Topologies

This module develops admissible open embeddings of spaces equipped with G-topologies, their
equivalence characterizations, stability under composition, restriction, and base change, universal
factorisation, piece inclusions and homeomorphic uniqueness for compatible pasted G-topologies,
local-on-target descent of admissible open embeddings into a saturated G-topology, and comparison
with ordinary topological open embeddings.

## Main declarations

* `PaperLib.GTopology.restrictTopHomeomorph`: canonical homeomorphism
  `Homeomorph (G.restrict ⊤) G`.
* `PaperLib.GTopology.restrictRestrictHomeomorph`: transitivity homeomorphism
  `Homeomorph ((G.restrict U).restrict ⟨V, hVU⟩) (G.restrict V)` for `V ≤ U`.
* `PaperLib.GTopology.IsOpenEmbedding`: predicate on `f : G.ContinuousMap G'` stating that `f`
  factors as `G'.restrictInclusion V` composed with a homeomorphism
  `Homeomorph G (G'.restrict V)`.
* `PaperLib.GTopology.IsOpenEmbedding.rangeOpen` and
  `PaperLib.GTopology.IsOpenEmbedding.toHomeomorphRestrict`: canonical target range open and
  corestricted homeomorphism of an admissible open embedding.
* `PaperLib.GTopology.IsOpenEmbedding.mapOpen`: forward-image map `B → B'` on admissible opens.
* `PaperLib.GTopology.isOpenEmbedding_iff`: set-and-cover characterization of admissible open
  embeddings by injectivity, forward-image admissibility, and cover preservation.
* `PaperLib.GTopology.IsOpenEmbedding.comp`,
  `PaperLib.GTopology.IsOpenEmbedding.restrictPreimage`, and
  `PaperLib.GTopology.IsOpenEmbedding.lift`: stability under composition and base change, and
  universal factorisation through the range of an admissible open embedding.
* `PaperLib.GTopology.PasteCompatible.isOpenEmbedding_pasteInclusion`,
  `PaperLib.GTopology.PasteCompatible.pieceHomeomorph`, and `PaperLib.GTopology.pasteHomeomorph`:
  admissible open piece inclusions and homeomorphic uniqueness of `GTopology.paste`.
* `PaperLib.GTopology.IsOpenEmbedding.of_target_cover`: local-on-target descent of admissible open
  embeddings into a saturated target G-topology (requiring no saturation on the source G-topology).
* `PaperLib.GTopology.isOpenEmbedding_ofContinuousMap_iff`: equivalence between
  `IsOpenEmbedding (ContinuousMap.ofContinuousMap f)` and `Topology.IsOpenEmbedding f`.
-/

public section

namespace PaperLib.GTopology

open TauCeti TauCeti.GTopology TopologicalSpace Topology

universe u v u' v' u'' v'' w

section RestrictTrans

variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}

/-- The canonical homeomorphism `Homeomorph (G.restrict ⊤) G` identifying the restriction of a
G-topology `G` to the top admissible open `⊤` with `G` itself. -/
def restrictTopHomeomorph (G : GTopology ι) : Homeomorph (G.restrict ⊤) G where
  toContinuousMap := G.restrictInclusion ⊤
  invContinuousMap :=
    (TauCeti.GTopology.ContinuousMap.id G).codRestrict fun x ↦ by
      rw [TauCeti.GTopology.ContinuousMap.coe_id, id_eq, G.map_top]
      exact Set.mem_univ x
  left_inv x := Subtype.ext (by simp)
  right_inv x := by simp

/-- The forward continuous map of `restrictTopHomeomorph` is `restrictInclusion ⊤`. -/
@[simp]
theorem restrictTopHomeomorph_toContinuousMap (G : GTopology ι) :
    (restrictTopHomeomorph G).toContinuousMap = G.restrictInclusion ⊤ := (rfl)

/-- Pointwise evaluation of `restrictTopHomeomorph` returns the underlying point in `X`. -/
@[simp, grind =]
theorem restrictTopHomeomorph_apply (G : GTopology ι) (x : ι ⊤) :
    (restrictTopHomeomorph G x : X) = x.1 := by
  rw [← Homeomorph.toContinuousMap_eval,
    restrictTopHomeomorph_toContinuousMap, coe_restrictInclusion]

/-- Pointwise evaluation of the inverse `(restrictTopHomeomorph G).symm` in `X`. -/
@[simp, grind =]
theorem coe_restrictTopHomeomorph_symm_apply (G : GTopology ι) (y : X) :
    (((restrictTopHomeomorph G).symm y : ι ⊤) : X) = y := by
  rw [← restrictTopHomeomorph_apply G, (restrictTopHomeomorph G).apply_symm_apply]

/-- Transitivity of restriction to nested admissible opens: for `V ≤ U`, restricting `G.restrict U`
to `⟨V, hVU⟩` is canonically homeomorphic to `G.restrict V`. -/
def restrictRestrictHomeomorph (G : GTopology ι) {U V : B} (hVU : V ≤ U) :
    Homeomorph ((G.restrict U).restrict ⟨V, hVU⟩) (G.restrict V) where
  toContinuousMap :=
    ((G.restrictInclusion U).comp ((G.restrict U).restrictInclusion ⟨V, hVU⟩)).codRestrict
      fun x ↦ by
        simpa only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply,
          coe_restrictInclusion] using
          Set.mem_preimage.mp
            ((Set.ext_iff.mp (restrictEmbedding_apply (ι := ι) U ⟨V, hVU⟩) x.1).mp x.2)
  invContinuousMap :=
    { toFun := fun x ↦
        ⟨⟨x.1, ι.monotone hVU x.2⟩, by
          rw [restrictEmbedding_apply]
          exact x.2⟩
      comap := fun W ↦ ⟨W.1.1, W.2⟩
      coe_comap' := fun W ↦ by
        ext x
        simp only [restrictEmbedding_apply, Set.mem_preimage]
      covers_comap := fun {W S} hS ↦ by
        rw [restrict_covers_iff] at hS ⊢
        rw [restrict_covers_iff] at hS
        simpa only [Set.image_image] using hS }
  left_inv x := Subtype.ext (Subtype.ext (by simp))
  right_inv x := Subtype.ext (by simp)

/-- Composing `G.restrictInclusion V` with `restrictRestrictHomeomorph G hVU` recovers the iterated
restriction inclusion. -/
@[simp]
theorem restrictInclusion_comp_restrictRestrictHomeomorph (G : GTopology ι) {U V : B}
    (hVU : V ≤ U) :
    (G.restrictInclusion V).comp (restrictRestrictHomeomorph G hVU).toContinuousMap =
      (G.restrictInclusion U).comp ((G.restrict U).restrictInclusion ⟨V, hVU⟩) := by
  dsimp only [restrictRestrictHomeomorph]
  exact TauCeti.GTopology.ContinuousMap.restrictInclusion_comp_codRestrict _ _

/-- Pointwise evaluation of `restrictRestrictHomeomorph` in the ambient space `X`. -/
@[simp, grind =]
theorem coe_restrictRestrictHomeomorph_apply (G : GTopology ι) {U V : B} (hVU : V ≤ U)
    (x : restrictEmbedding ι U ⟨V, hVU⟩) :
    ((restrictRestrictHomeomorph G hVU x : ι V) : X) = x.1.1 := by
  have h := DFunLike.congr_fun (restrictInclusion_comp_restrictRestrictHomeomorph G hVU) x
  simpa only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply,
    coe_restrictInclusion, Homeomorph.toContinuousMap_eval] using h

/-- Pointwise evaluation of `(restrictRestrictHomeomorph G hVU).symm` in the ambient space `X`. -/
@[simp, grind =]
theorem coe_restrictRestrictHomeomorph_symm_apply (G : GTopology ι) {U V : B} (hVU : V ≤ U)
    (y : ι V) :
    (((restrictRestrictHomeomorph G hVU).symm y : restrictEmbedding ι U ⟨V, hVU⟩).1 : X) = y.1 := by
  rw [← coe_restrictRestrictHomeomorph_apply G hVU,
    (restrictRestrictHomeomorph G hVU).apply_symm_apply]

end RestrictTrans

section OpenEmbedding

variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {Y : Type u'} {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set Y}
  {Z : Type u''} {B'' : Type v''} [SemilatticeInf B''] [OrderTop B''] {ι'' : B'' ↪o Set Z}
  {G : GTopology ι} {G' : GTopology ι'} {G'' : GTopology ι''}

/-- A continuous map `f : G.ContinuousMap G'` of G-topologies is an admissible open embedding if it
factors as the inclusion `G'.restrictInclusion V` of an admissible open `V : B'` composed with a
homeomorphism `Homeomorph G (G'.restrict V)`. -/
def IsOpenEmbedding (f : G.ContinuousMap G') : Prop :=
  ∃ (V : B') (e : Homeomorph G (G'.restrict V)),
    (G'.restrictInclusion V).comp e.toContinuousMap = f

/-- Explicit unfolding equivalence for `IsOpenEmbedding`. -/
theorem isOpenEmbedding_def (f : G.ContinuousMap G') :
    IsOpenEmbedding f ↔
      ∃ (V : B') (e : Homeomorph G (G'.restrict V)),
        (G'.restrictInclusion V).comp e.toContinuousMap = f := Iff.rfl

namespace IsOpenEmbedding

/-- An admissible open embedding has an injective underlying function. -/
theorem injective {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) : Function.Injective f := by
  obtain ⟨V, e, rfl⟩ := hf
  intro x₁ x₂ h
  simp only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply, coe_restrictInclusion,
    Homeomorph.toContinuousMap_eval] at h
  exact EquivLike.injective e (Subtype.ext h)

/-- The set-theoretic range of an admissible open embedding is an admissible open of the target. -/
theorem range_mem_range {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) :
    Set.range f ∈ Set.range ι' := by
  obtain ⟨V, e, rfl⟩ := hf
  refine ⟨V, ?_⟩
  ext y
  simp only [TauCeti.GTopology.ContinuousMap.coe_comp, Set.mem_range, Function.comp_apply,
    coe_restrictInclusion, Homeomorph.toContinuousMap_eval]
  constructor
  · intro hy
    exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  · rintro ⟨x, rfl⟩
    exact (e x).2

/-- Forward images of admissible opens under an admissible open embedding are admissible opens in
the target. -/
theorem image_mem_range {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (U : B) :
    f '' ι U ∈ Set.range ι' := by
  obtain ⟨V, e, rfl⟩ := hf
  let W := e.comapOrderIso.symm U
  refine ⟨W.1, ?_⟩
  have hW : restrictEmbedding ι' V W = e '' ι U := e.coe_comapOrderIso_symm_eq_image U
  rw [← image_restrictEmbedding (ι := ι') V W, hW, ← Set.image_comp]
  ext y
  simp only [Set.mem_image, Function.comp_apply, TauCeti.GTopology.ContinuousMap.coe_comp,
    coe_restrictInclusion, Homeomorph.toContinuousMap_eval]

/-- The unique target admissible open whose underlying subset equals `Set.range f`. -/
noncomputable def rangeOpen {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) : B' :=
  hf.range_mem_range.choose

/-- The underlying subset of `hf.rangeOpen` is `Set.range f`. -/
@[grind =]
theorem coe_rangeOpen {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) :
    ι' hf.rangeOpen = Set.range f :=
  hf.range_mem_range.choose_spec

/-- Characterization of `hf.rangeOpen`: a target admissible open `V` equals `hf.rangeOpen` if and
only if its underlying subset is `Set.range f`. -/
theorem rangeOpen_eq_iff {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) {V : B'} :
    hf.rangeOpen = V ↔ ι' V = Set.range f := by
  rw [← ι'.injective.eq_iff, hf.coe_rangeOpen, eq_comm]

private lemma rangeOpen_eq_of_witness {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f)
    {V : B'} (e : Homeomorph G (G'.restrict V))
    (he : (G'.restrictInclusion V).comp e.toContinuousMap = f) :
    hf.rangeOpen = V := by
  apply ι'.injective
  rw [hf.coe_rangeOpen, ← he]
  ext y
  simp only [TauCeti.GTopology.ContinuousMap.coe_comp, Set.mem_range, Function.comp_apply,
    coe_restrictInclusion, Homeomorph.toContinuousMap_eval]
  constructor
  · rintro ⟨x, rfl⟩
    exact (e x).2
  · intro hy
    exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩

private def restrictEqHomeomorph {V W : B'} (hVW : V = W) :
    Homeomorph (G'.restrict V) (G'.restrict W) :=
  hVW ▸ Homeomorph.refl (G'.restrict V)

/-- The canonical homeomorphism from `G` onto `G'.restrict hf.rangeOpen` corestricting an
admissible open embedding `f`. -/
noncomputable def toHomeomorphRestrict {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) :
    Homeomorph G (G'.restrict hf.rangeOpen) :=
  hf.choose_spec.choose.trans
    (restrictEqHomeomorph (hf.rangeOpen_eq_of_witness hf.choose_spec.choose
      hf.choose_spec.choose_spec).symm)

/-- Pointwise evaluation of `hf.toHomeomorphRestrict` in the target space `Y` recovers `f x`. -/
@[simp, grind =]
theorem coe_toHomeomorphRestrict_apply {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f)
    (x : X) :
    ((hf.toHomeomorphRestrict x : ι' hf.rangeOpen) : Y) = f x := by
  have hcast : ∀ {V W : B'} (hVW : V = W) (z : ι' V),
      ((restrictEqHomeomorph (G' := G') hVW z : ι' W) : Y) = z.1 := by
    rintro V _ rfl z
    simp [restrictEqHomeomorph]
  change ((hf.choose_spec.choose.trans (restrictEqHomeomorph _) x : ι' hf.rangeOpen) : Y) = f x
  rw [Homeomorph.trans_apply, hcast]
  have hx := DFunLike.congr_fun hf.choose_spec.choose_spec x
  simpa only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply, coe_restrictInclusion,
    Homeomorph.toContinuousMap_eval] using hx

/-- Composing the range inclusion with `hf.toHomeomorphRestrict` recovers `f`. -/
@[simp]
theorem restrictInclusion_comp_toHomeomorphRestrict {f : G.ContinuousMap G'}
    (hf : IsOpenEmbedding f) :
    (G'.restrictInclusion hf.rangeOpen).comp hf.toHomeomorphRestrict.toContinuousMap = f := by
  ext x
  simp only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply, coe_restrictInclusion,
    Homeomorph.toContinuousMap_eval, coe_toHomeomorphRestrict_apply]

/-- The forward-image map `B → B'` sending an admissible open `U` to the unique target admissible
open with underlying subset `f '' ι U`. -/
noncomputable def mapOpen {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (U : B) : B' :=
  (hf.toHomeomorphRestrict.comapOrderIso.symm U).1

/-- The underlying subset of `hf.mapOpen U` is the forward image `f '' ι U`. -/
@[grind =]
theorem coe_mapOpen {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (U : B) :
    ι' (hf.mapOpen U) = f '' ι U := by
  have h := hf.toHomeomorphRestrict.coe_comapOrderIso_symm_eq_image U
  change ι' (hf.toHomeomorphRestrict.comapOrderIso.symm U).1 = f '' ι U
  rw [← image_restrictEmbedding (ι := ι') hf.rangeOpen
    (hf.toHomeomorphRestrict.comapOrderIso.symm U)]
  rw [h, ← Set.image_comp]
  ext y
  simp only [Set.mem_image, Function.comp_apply, coe_toHomeomorphRestrict_apply]

/-- Characterization of `hf.mapOpen U`: a target admissible open `V` equals `hf.mapOpen U` if and
only if its underlying subset is the forward image `f '' ι U`. -/
theorem mapOpen_eq_iff {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) {U : B} {V : B'} :
    hf.mapOpen U = V ↔ ι' V = f '' ι U := by
  rw [← ι'.injective.eq_iff, hf.coe_mapOpen, eq_comm]

/-- For every admissible open `U` of the source, its forward-image admissible open `hf.mapOpen U`
is contained in `hf.rangeOpen`. -/
theorem mapOpen_le_rangeOpen {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (U : B) :
    hf.mapOpen U ≤ hf.rangeOpen :=
  (hf.toHomeomorphRestrict.comapOrderIso.symm U).2

/-- Pulling back the forward-image admissible open `hf.mapOpen U` along `f` recovers `U`. -/
@[simp, grind =]
theorem comap_mapOpen {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (U : B) :
    f.comap (hf.mapOpen U) = U := by
  rw [f.comap_eq_iff, hf.coe_mapOpen, Set.preimage_image_eq _ hf.injective]

/-- The forward image of the top admissible open `⊤` is `hf.rangeOpen`. -/
@[simp, grind =]
theorem mapOpen_top {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) :
    hf.mapOpen ⊤ = hf.rangeOpen := by
  apply ι'.injective
  rw [hf.coe_mapOpen, G.map_top, Set.image_univ, hf.coe_rangeOpen]

/-- The forward-image operation `hf.mapOpen` on admissible opens is monotone. -/
theorem mapOpen_mono {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) :
    Monotone hf.mapOpen := by
  intro U₁ U₂ h
  rw [← ι'.le_iff_le, hf.coe_mapOpen, hf.coe_mapOpen]
  exact Set.image_mono (ι.monotone h)

/-- `hf.mapOpen` reflects and preserves order on admissible opens. -/
@[simp]
theorem mapOpen_le_mapOpen_iff {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) {U₁ U₂ : B} :
    hf.mapOpen U₁ ≤ hf.mapOpen U₂ ↔ U₁ ≤ U₂ := by
  constructor
  · intro h
    simpa only [hf.comap_mapOpen] using f.monotone_comap h
  · exact fun h ↦ hf.mapOpen_mono h

/-- The forward-image operation `hf.mapOpen` on admissible opens is injective. -/
theorem mapOpen_injective {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) :
    Function.Injective hf.mapOpen := fun U₁ U₂ h ↦ by
  rw [← hf.comap_mapOpen U₁, h, hf.comap_mapOpen]

/-- `hf.mapOpen` preserves binary meets of admissible opens. -/
@[simp, grind =]
theorem mapOpen_inf {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (U₁ U₂ : B) :
    hf.mapOpen (U₁ ⊓ U₂) = hf.mapOpen U₁ ⊓ hf.mapOpen U₂ := by
  apply ι'.injective
  rw [G'.map_inf, hf.coe_mapOpen, hf.coe_mapOpen, hf.coe_mapOpen, G.map_inf,
    Set.image_inter hf.injective]

/-- The forward image of `f.comap W` under `hf.mapOpen` is `hf.rangeOpen ⊓ W`. -/
@[simp, grind =]
theorem mapOpen_comap {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (W : B') :
    hf.mapOpen (f.comap W) = hf.rangeOpen ⊓ W := by
  apply ι'.injective
  rw [hf.coe_mapOpen, f.coe_comap, Set.image_preimage_eq_range_inter, G'.map_inf,
    hf.coe_rangeOpen]

/-- Under an admissible open embedding, a family `S` covers `U` in `G` if and only if its forward
image family `hf.mapOpen '' S` covers `hf.mapOpen U` in `G'`. -/
theorem covers_iff_mapOpen {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) {U : B} {S : Set B} :
    G.Covers U S ↔ G'.Covers (hf.mapOpen U) (hf.mapOpen '' S) := by
  let e := hf.toHomeomorphRestrict
  have hcov := e.covers_iff (V := e.comapOrderIso.symm U) (S := e.comapOrderIso.symm '' S)
  rw [restrict_covers_iff] at hcov
  have hV : e.comapOrderIso (e.comapOrderIso.symm U) = U := e.comapOrderIso.apply_symm_apply U
  have hS : e.comapOrderIso '' (e.comapOrderIso.symm '' S) = S := by
    rw [Set.image_image]
    convert Set.image_id S
    exact e.comapOrderIso.apply_symm_apply _
  have himg : ((↑) : Set.Iic hf.rangeOpen → B') '' (e.comapOrderIso.symm '' S) = hf.mapOpen '' S :=
    Set.image_image _ _ _
  rw [hV, hS, himg] at hcov
  exact hcov.symm

end IsOpenEmbedding

/-- Set-and-cover characterization of admissible open embeddings: a continuous map
`f : G.ContinuousMap G'` is an admissible open embedding if and only if `f` is injective, forward
images of `G`-admissible opens are `G'`-admissible, and `f` pushes `G`-admissible covers forward to
`G'`-admissible covers. -/
theorem isOpenEmbedding_iff (f : G.ContinuousMap G') :
    IsOpenEmbedding f ↔
      Function.Injective f ∧
        (∀ U : B, f '' ι U ∈ Set.range ι') ∧
        ∀ {U : B} {S : Set B} {V : B'} {T : Set B'},
          G.Covers U S → ι' V = f '' ι U → ι' '' T = (fun W ↦ f '' ι W) '' S → G'.Covers V T := by
  constructor
  · intro hf
    refine ⟨hf.injective, hf.image_mem_range, ?_⟩
    intro U S V T hS hV hT
    obtain rfl : V = hf.mapOpen U := ι'.injective (hV.trans (hf.coe_mapOpen U).symm)
    have himg : ι' '' T = ι' '' (hf.mapOpen '' S) := by
      rw [hT, Set.image_image]
      exact Set.image_congr fun W _ ↦ (hf.coe_mapOpen W).symm
    obtain rfl : T = hf.mapOpen '' S := Set.image_injective.mpr ι'.injective himg
    exact (hf.covers_iff_mapOpen).mp hS
  · rintro ⟨hinj, himg, hcov⟩
    classical
    choose ψ hψ using himg
    let V := ψ ⊤
    have hV : ι' V = Set.range f := by
      rw [hψ ⊤, G.map_top, Set.image_univ]
    have hle (U : B) : ψ U ≤ V := by
      rw [← ι'.le_iff_le, hψ U, hV]
      exact Set.image_subset_range f (ι U)
    have hmem (x : X) : f x ∈ ι' V := by
      rw [hV]
      exact ⟨x, rfl⟩
    let fwd : G.ContinuousMap (G'.restrict V) := f.codRestrict hmem
    have hsurj : ∀ y : ι' V, ∃ x : X, f x = y.1 := fun y ↦ by
      have hy : y.1 ∈ Set.range f := hV ▸ y.2
      exact hy
    choose g hg using hsurj
    have hgf (x : X) : g (fwd x) = x :=
      hinj ((hg (fwd x)).trans (f.coe_codRestrict_apply hmem x))
    let inv : (G'.restrict V).ContinuousMap G :=
      { toFun := g
        comap := fun U ↦ ⟨ψ U, hle U⟩
        coe_comap' := fun U ↦ by
          rw [restrictEmbedding_apply, hψ U]
          ext y
          rw [Set.mem_preimage, Set.mem_preimage, Set.mem_image]
          constructor
          · rintro ⟨x, hx, hfx⟩
            have hgx : g y = x := hinj ((hg y).trans hfx.symm)
            rwa [hgx]
          · intro hy
            exact ⟨g y, hy, hg y⟩
        covers_comap := fun {U S} hS ↦ by
          rw [restrict_covers_iff, Set.image_image]
          refine hcov hS (hψ U) ?_
          rw [Set.image_image]
          exact Set.image_congr fun W _ ↦ hψ W }
    have hfg (y : ι' V) : fwd (inv y) = y :=
      Subtype.ext ((f.coe_codRestrict_apply hmem (g y)).trans (hg y))
    refine ⟨V, ⟨fwd, inv, hgf, hfg⟩, ?_⟩
    exact TauCeti.GTopology.ContinuousMap.restrictInclusion_comp_codRestrict f hmem

/-- Every homeomorphism of G-topologies is an admissible open embedding. -/
theorem Homeomorph.isOpenEmbedding (e : Homeomorph G G') : IsOpenEmbedding e.toContinuousMap :=
  ⟨⊤, e.trans (restrictTopHomeomorph G').symm, by
    ext x
    simp⟩

/-- The identity continuous map of a G-topology is an admissible open embedding. -/
theorem IsOpenEmbedding.id (G : GTopology ι) :
    IsOpenEmbedding (TauCeti.GTopology.ContinuousMap.id G) := by
  have h : (Homeomorph.refl G).toContinuousMap =
      TauCeti.GTopology.ContinuousMap.id G := by
    ext x
    simp
  exact h ▸ Homeomorph.isOpenEmbedding (Homeomorph.refl G)

/-- For every admissible open `U : B`, the canonical inclusion `G.restrictInclusion U` is an
admissible open embedding. -/
theorem isOpenEmbedding_restrictInclusion (G : GTopology ι) (U : B) :
    IsOpenEmbedding (G.restrictInclusion U) :=
  ⟨U, Homeomorph.refl (G.restrict U), by
    ext x
    simp⟩

namespace IsOpenEmbedding

/-- Composition of admissible open embeddings is an admissible open embedding. -/
theorem comp {g : G'.ContinuousMap G''} {f : G.ContinuousMap G'} (hg : IsOpenEmbedding g)
    (hf : IsOpenEmbedding f) : IsOpenEmbedding (g.comp f) := by
  rw [isOpenEmbedding_iff]
  refine ⟨by rw [TauCeti.GTopology.ContinuousMap.coe_comp]; exact hg.injective.comp hf.injective,
    fun U ↦ ?_, ?_⟩
  · rw [TauCeti.GTopology.ContinuousMap.coe_comp, Set.image_comp, ← hf.coe_mapOpen]
    exact hg.image_mem_range (hf.mapOpen U)
  · intro U S V T hS hV hT
    have hcov₁ := (hf.covers_iff_mapOpen).mp hS
    have hcov₂ := (hg.covers_iff_mapOpen).mp hcov₁
    have hV_eq : V = hg.mapOpen (hf.mapOpen U) := by
      apply ι''.injective
      rw [hV, TauCeti.GTopology.ContinuousMap.coe_comp, Set.image_comp, ← hf.coe_mapOpen,
        hg.coe_mapOpen]
    subst hV_eq
    have hT_eq : T = hg.mapOpen '' (hf.mapOpen '' S) := by
      apply Set.image_injective.mpr ι''.injective
      rw [hT, Set.image_image, Set.image_image]
      refine Set.image_congr fun W _ ↦ ?_
      rw [TauCeti.GTopology.ContinuousMap.coe_comp, Set.image_comp, ← hf.coe_mapOpen,
        hg.coe_mapOpen]
    subst hT_eq
    exact hcov₂

/-- Restricting an admissible open embedding to an admissible open of the source yields an
admissible open embedding. -/
theorem comp_restrictInclusion {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (U : B) :
    IsOpenEmbedding (f.comp (G.restrictInclusion U)) :=
  hf.comp (isOpenEmbedding_restrictInclusion G U)

/-- Base change of an admissible open embedding along an admissible open `W : B'` of the target is
an admissible open embedding. -/
theorem restrictPreimage {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (W : B') :
    IsOpenEmbedding (ContinuousMap.restrictPreimage f W) := by
  rw [isOpenEmbedding_iff]
  have hinj : Function.Injective (ContinuousMap.restrictPreimage f W) := by
    intro x₁ x₂ h
    have hval : ((ContinuousMap.restrictPreimage f W x₁ : ι' W) : Y) =
        (ContinuousMap.restrictPreimage f W x₂ : Y) :=
      congrArg Subtype.val h
    rw [ContinuousMap.coe_restrictPreimage_apply, ContinuousMap.coe_restrictPreimage_apply] at hval
    exact Subtype.ext (hf.injective hval)
  have himg_coe (U : Set.Iic (f.comap W)) :
      ((↑) : ι' W → Y) '' (ContinuousMap.restrictPreimage f W ''
        restrictEmbedding ι (f.comap W) U) = ι' (hf.mapOpen U.1) := by
    rw [← Set.image_comp]
    have hcomp : (((↑) : ι' W → Y) ∘ ⇑(ContinuousMap.restrictPreimage f W)) =
        f ∘ ((↑) : ι (f.comap W) → X) := by
      ext x
      exact ContinuousMap.coe_restrictPreimage_apply f W x
    rw [hcomp, Set.image_comp, image_restrictEmbedding (ι := ι), hf.coe_mapOpen]
  refine ⟨hinj, fun U ↦ ?_, ?_⟩
  · rw [mem_range_restrictEmbedding_iff, himg_coe U]
    exact ⟨hf.mapOpen U.1, rfl⟩
  · intro U S V T hS hV hT
    rw [restrict_covers_iff] at hS ⊢
    have hV' : ι' V.1 = f '' ι U.1 := by
      rw [← image_restrictEmbedding (ι := ι') W V, hV, himg_coe U, hf.coe_mapOpen]
    have hT' : ι' '' (((↑) : Set.Iic W → B') '' T) =
        (fun Z : B ↦ f '' ι Z) '' (((↑) : Set.Iic (f.comap W) → B) '' S) := by
      calc
        ι' '' (((↑) : Set.Iic W → B') '' T)
            = (fun Z : Set.Iic W ↦ ((↑) : ι' W → Y) '' restrictEmbedding ι' W Z) '' T := by
              rw [Set.image_image]
              exact Set.image_congr fun Z _ ↦ (image_restrictEmbedding (ι := ι') W Z).symm
        _ = (Set.image ((↑) : ι' W → Y)) '' (restrictEmbedding ι' W '' T) :=
              (Set.image_image _ _ _).symm
        _ = (Set.image ((↑) : ι' W → Y)) ''
              ((fun Z ↦ ContinuousMap.restrictPreimage f W ''
                restrictEmbedding ι (f.comap W) Z) '' S) := by
              rw [hT]
        _ = (fun Z : Set.Iic (f.comap W) ↦ f '' ι Z.1) '' S := by
              rw [Set.image_image]
              refine Set.image_congr fun Z _ ↦ ?_
              rw [himg_coe Z, hf.coe_mapOpen]
        _ = (fun Z : B ↦ f '' ι Z) '' (((↑) : Set.Iic (f.comap W) → B) '' S) :=
              (Set.image_image (fun Z : B ↦ f '' ι Z) ((↑) : Set.Iic (f.comap W) → B) S).symm
    exact ((isOpenEmbedding_iff f).mp hf).2.2 hS hV' hT'

/-- The range admissible open of the base-changed open embedding
`ContinuousMap.restrictPreimage f W` in `Set.Iic W` is `⟨hf.rangeOpen ⊓ W, inf_le_right⟩`. -/
@[simp, grind =]
theorem rangeOpen_restrictPreimage {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f) (W : B') :
    (hf.restrictPreimage W).rangeOpen = ⟨hf.rangeOpen ⊓ W, inf_le_right⟩ := by
  apply (restrictEmbedding ι' W).injective
  rw [(hf.restrictPreimage W).coe_rangeOpen, restrictEmbedding_apply, G'.map_inf, hf.coe_rangeOpen]
  ext y
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_inter_iff, Subtype.coe_prop, and_true]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, by rw [← ContinuousMap.coe_restrictPreimage_apply f W x, hx]⟩
  · rintro ⟨x, hfx⟩
    have hxW : x ∈ ι (f.comap W) := by
      rw [f.coe_comap, Set.mem_preimage, hfx]
      exact y.2
    refine ⟨⟨x, hxW⟩, Subtype.ext ?_⟩
    rw [ContinuousMap.coe_restrictPreimage_apply, hfx]

/-- Universal factorisation of continuous maps through an admissible open embedding: a continuous
map `g : G''.ContinuousMap G'` factors through `f` if and only if `Set.range g ⊆ Set.range f`. -/
theorem exists_comp_eq_iff {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f)
    (g : G''.ContinuousMap G') :
    (∃ h : G''.ContinuousMap G, f.comp h = g) ↔ Set.range g ⊆ Set.range f := by
  constructor
  · rintro ⟨h, rfl⟩ _ ⟨z, rfl⟩
    exact ⟨h z, by simp⟩
  · intro hsub
    have hmem (z : Z) : g z ∈ ι' hf.rangeOpen := by
      rw [hf.coe_rangeOpen]
      exact hsub ⟨z, rfl⟩
    refine ⟨hf.toHomeomorphRestrict.invContinuousMap.comp (g.codRestrict hmem), ?_⟩
    ext z
    have hcomp := DFunLike.congr_fun hf.restrictInclusion_comp_toHomeomorphRestrict
      ((hf.toHomeomorphRestrict.invContinuousMap.comp (g.codRestrict hmem)) z)
    simp only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply,
      coe_restrictInclusion, Homeomorph.toContinuousMap_eval,
      Homeomorph.invContinuousMap_apply,
      Homeomorph.apply_symm_apply,
      TauCeti.GTopology.ContinuousMap.coe_codRestrict_apply] at hcomp ⊢
    exact hcomp.symm

/-- Any continuous map `g : G''.ContinuousMap G'` whose values lie in `Set.range f` lifts uniquely
along the admissible open embedding `f`. -/
theorem existsUnique_lift {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f)
    (g : G''.ContinuousMap G') (hg : ∀ z, g z ∈ Set.range f) :
    ∃! h : G''.ContinuousMap G, f.comp h = g := by
  obtain ⟨h, hh⟩ := (hf.exists_comp_eq_iff g).mpr (Set.range_subset_iff.mpr hg)
  refine ⟨h, hh, fun h' hh' ↦ ?_⟩
  ext z
  apply hf.injective
  have hz₁ := DFunLike.congr_fun hh' z
  have hz₂ := DFunLike.congr_fun hh z
  simp only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply] at hz₁ hz₂
  exact hz₁.trans hz₂.symm

/-- The canonical continuous lift of `g : G''.ContinuousMap G'` along an admissible open embedding
`f : G.ContinuousMap G'` when `∀ z, g z ∈ Set.range f`. -/
noncomputable def lift {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f)
    (g : G''.ContinuousMap G') (hg : ∀ z, g z ∈ Set.range f) : G''.ContinuousMap G :=
  hf.toHomeomorphRestrict.invContinuousMap.comp
    (g.codRestrict fun z ↦ hf.coe_rangeOpen.symm ▸ hg z)

/-- Explicit unfolding equation for `IsOpenEmbedding.lift`. -/
theorem lift_def {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f)
    (g : G''.ContinuousMap G') (hg : ∀ z, g z ∈ Set.range f) :
    hf.lift g hg =
      hf.toHomeomorphRestrict.invContinuousMap.comp
        (g.codRestrict fun z ↦ hf.coe_rangeOpen.symm ▸ hg z) := (rfl)

/-- Composing `f` with the canonical lift `hf.lift g hg` recovers `g`. -/
@[simp]
theorem comp_lift {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f)
    (g : G''.ContinuousMap G') (hg : ∀ z, g z ∈ Set.range f) :
    f.comp (hf.lift g hg) = g := by
  ext z
  rw [lift_def]
  have hcomp := DFunLike.congr_fun hf.restrictInclusion_comp_toHomeomorphRestrict
    ((hf.toHomeomorphRestrict.invContinuousMap.comp
      (g.codRestrict fun z ↦ hf.coe_rangeOpen.symm ▸ hg z)) z)
  simp only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply,
    coe_restrictInclusion, Homeomorph.toContinuousMap_eval,
    Homeomorph.invContinuousMap_apply,
    Homeomorph.apply_symm_apply,
    TauCeti.GTopology.ContinuousMap.coe_codRestrict_apply] at hcomp ⊢
  exact hcomp.symm

/-- Pointwise evaluation of `f (hf.lift g hg z)` recovers `g z`. -/
@[simp, grind =]
theorem f_lift_apply {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f)
    (g : G''.ContinuousMap G') (hg : ∀ z, g z ∈ Set.range f) (z : Z) :
    f (hf.lift g hg z) = g z := by
  simpa only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply] using
    DFunLike.congr_fun (hf.comp_lift g hg) z

/-- Uniqueness of `IsOpenEmbedding.lift`: any continuous map `h` satisfying `f.comp h = g` equals
`hf.lift g hg`. -/
theorem eq_lift {f : G.ContinuousMap G'} (hf : IsOpenEmbedding f)
    {g : G''.ContinuousMap G'} (hg : ∀ z, g z ∈ Set.range f)
    {h : G''.ContinuousMap G} (hh : f.comp h = g) :
    h = hf.lift g hg :=
  (hf.existsUnique_lift g hg).unique hh (hf.comp_lift g hg)

end IsOpenEmbedding

end OpenEmbedding

section PasteAndDescent

section Paste

variable {X : Type u} {I : Type w} {P : I → Set X} {B : I → Type v}
  [∀ i, SemilatticeInf (B i)] [∀ i, OrderTop (B i)] {ι : ∀ i, B i ↪o Set (P i)}
  {G : ∀ i, GTopology (ι i)}

namespace PasteCompatible

private lemma piece_fwd_mem (hc : PasteCompatible G) (hP : ⋃ i, P i = Set.univ)
    (hG : ∀ i, (G i).Saturated) (i : I) (x : P i) :
    pasteInclusion G hP hG i x ∈ pastedOpensEmbedding G (hc.piece i) := by
  rw [pastedOpensEmbedding_apply, hc.coe_piece, coe_pasteInclusion]
  exact x.2

/-- For paste-compatible G-topologies `G i` on pieces `P i` covering `X`, each piece `G i` is
canonically homeomorphic to the restriction of `paste G hP hG` to the pasted open `hc.piece i`. -/
noncomputable def pieceHomeomorph (hc : PasteCompatible G) (hP : ⋃ i, P i = Set.univ)
    (hG : ∀ i, (G i).Saturated) (i : I) :
    Homeomorph (G i) ((paste G hP hG).restrict (hc.piece i)) := by
  let fwd : (G i).ContinuousMap ((paste G hP hG).restrict (hc.piece i)) :=
    (pasteInclusion G hP hG i).codRestrict (piece_fwd_mem hc hP hG i)
  have hmem (U : B i) :
      (((↑) : P i → X) '' ι i U) ∈ Set.range (pastedOpensEmbedding G) := by
    rw [hc.mem_range_pastedOpensEmbedding_iff_of_subset (Subtype.coe_image_subset (P i) (ι i U)),
      Set.preimage_image_eq _ Subtype.val_injective]
    exact ⟨U, rfl⟩
  classical
  choose φ hφ using hmem
  have hφ_le (U : B i) : φ U ≤ hc.piece i := by
    rw [← (pastedOpensEmbedding G).le_iff_le, hφ U, pastedOpensEmbedding_apply, hc.coe_piece]
    exact Subtype.coe_image_subset (P i) (ι i U)
  have htoPiece (U : B i) : PastedOpens.toPiece i (φ U) = U := by
    rw [PastedOpens.toPiece_eq_iff, ← pastedOpensEmbedding_apply G (φ U), hφ U,
      Set.preimage_image_eq _ Subtype.val_injective]
  have hx_mem (x : pastedOpensEmbedding G (hc.piece i)) : x.1 ∈ P i :=
    ((pastedOpensEmbedding_apply G (hc.piece i)).trans (hc.coe_piece i)) ▸ x.2
  let inv : ((paste G hP hG).restrict (hc.piece i)).ContinuousMap (G i) :=
    { toFun := fun x ↦ ⟨x.1, hx_mem x⟩
      comap := fun U ↦ ⟨φ U, hφ_le U⟩
      coe_comap' := fun U ↦ by
        rw [restrictEmbedding_apply, hφ U]
        ext x
        rw [Set.mem_preimage, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨y, hy, hyx⟩
          obtain rfl : y = ⟨x.1, hx_mem x⟩ := Subtype.ext hyx
          exact hy
        · intro hx
          exact ⟨⟨x.1, hx_mem x⟩, hx, rfl⟩
      covers_comap := fun {U S} hS ↦ by
        rw [restrict_covers_iff, Set.image_image]
        refine (hc.paste_covers_iff_of_le (hU := hφ_le U) ?_).mpr ?_
        · rintro _ ⟨W, _, rfl⟩
          exact hφ_le W
        · rw [htoPiece U, Set.image_image]
          have himg : (fun W ↦ PastedOpens.toPiece i (φ W)) '' S = S := by
            convert Set.image_id S
            exact htoPiece _
          rwa [himg] }
  exact
    { toContinuousMap := fwd
      invContinuousMap := inv
      left_inv := fun x ↦ Subtype.ext (by simp [fwd, inv])
      right_inv := fun x ↦ Subtype.ext (by simp [fwd, inv]) }

/-- Composing the open inclusion of `hc.piece i` with `pieceHomeomorph hc` recovers
`pasteInclusion`. -/
@[simp]
theorem restrictInclusion_comp_pieceHomeomorph (hc : PasteCompatible G) (hP : ⋃ i, P i = Set.univ)
    (hG : ∀ i, (G i).Saturated) (i : I) :
    ((paste G hP hG).restrictInclusion (hc.piece i)).comp
      (pieceHomeomorph hc hP hG i).toContinuousMap = pasteInclusion G hP hG i := by
  change ((paste G hP hG).restrictInclusion (hc.piece i)).comp
    ((pasteInclusion G hP hG i).codRestrict (piece_fwd_mem hc hP hG i)) =
    pasteInclusion G hP hG i
  exact TauCeti.GTopology.ContinuousMap.restrictInclusion_comp_codRestrict _ _

/-- Pointwise evaluation of `pieceHomeomorph hc` in the ambient space `X`. -/
@[simp, grind =]
theorem coe_pieceHomeomorph_apply (hc : PasteCompatible G) (hP : ⋃ i, P i = Set.univ)
    (hG : ∀ i, (G i).Saturated) (i : I) (x : P i) :
    ((pieceHomeomorph hc hP hG i x : pastedOpensEmbedding G (hc.piece i)) : X) = x.1 := by
  have h := DFunLike.congr_fun (restrictInclusion_comp_pieceHomeomorph hc hP hG i) x
  simpa only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply,
    coe_restrictInclusion, Homeomorph.toContinuousMap_eval,
    coe_pasteInclusion] using h

/-- Pointwise evaluation of `(pieceHomeomorph hc).symm` in the ambient space `X`. -/
@[simp, grind =]
theorem coe_pieceHomeomorph_symm_apply (hc : PasteCompatible G) (hP : ⋃ i, P i = Set.univ)
    (hG : ∀ i, (G i).Saturated) (i : I) (x : pastedOpensEmbedding G (hc.piece i)) :
    (((pieceHomeomorph hc hP hG i).symm x : P i) : X) = x.1 := by
  rw [← coe_pieceHomeomorph_apply hc hP hG i, (pieceHomeomorph hc hP hG i).apply_symm_apply]

/-- Under `PasteCompatible G`, every piece inclusion `pasteInclusion G hP hG i` into the pasted
G-topology is an admissible open embedding. -/
theorem isOpenEmbedding_pasteInclusion (hc : PasteCompatible G) (hP : ⋃ i, P i = Set.univ)
    (hG : ∀ i, (G i).Saturated) (i : I) :
    IsOpenEmbedding (pasteInclusion G hP hG i) :=
  ⟨hc.piece i, pieceHomeomorph hc hP hG i, restrictInclusion_comp_pieceHomeomorph hc hP hG i⟩

end PasteCompatible

/-- Homeomorphic uniqueness of the pasted G-topology: any saturated G-topology `G'` on `X` in which
each piece `P i` is an admissible open `U i`, the pieces cover `X`, and `G'` induces `G i` on each
`P i` is canonically homeomorphic to `paste G hP hG` via the identity map of `X`. -/
noncomputable def pasteHomeomorph (hP : ⋃ i, P i = Set.univ) (hG : ∀ i, (G i).Saturated)
    {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set X} {G' : GTopology ι'}
    (hG' : G'.Saturated) (U : I → B') (hU : ∀ i, ι' (U i) = P i)
    (hUcov : G'.Covers ⊤ (Set.range U))
    (hopen : ∀ i {V : Set X}, V ⊆ P i →
      (V ∈ Set.range ι' ↔ ((↑) : P i → X) ⁻¹' V ∈ Set.range (ι i)))
    (hcovers : ∀ i {V : B'} {S : Set B'} {V' : B i} {S' : Set (B i)},
      ι' V = ((↑) : P i → X) '' ι i V' →
        ι' '' S = (fun W ↦ ((↑) : P i → X) '' ι i W) '' S' →
        (G'.Covers V S ↔ (G i).Covers V' S')) :
    Homeomorph G' (paste G hP hG) := by
  have hex := exists_orderIso_paste hP hG hG' U hU hUcov hopen hcovers
  refine Homeomorph.ofIsFiner ?_ ?_
  · rw [isFiner_iff_exists_comap]
    obtain ⟨e, he_coe, he_cov⟩ := hex
    refine ⟨e.symm, fun W ↦ ?_, fun {W S} hS ↦ ?_⟩
    · rw [← he_coe (e.symm W), e.apply_symm_apply, pastedOpensEmbedding_apply]
    · rw [he_cov (e.symm W) (e.symm '' S), e.apply_symm_apply]
      have himg : e '' (e.symm '' S) = S := by
        rw [Set.image_image]
        convert Set.image_id S
        exact e.apply_symm_apply _
      rwa [himg]
  · rw [isFiner_iff_exists_comap]
    obtain ⟨e, he_coe, he_cov⟩ := hex
    exact ⟨e, fun V ↦ (pastedOpensEmbedding_apply G (e V)).trans (he_coe V),
      fun {V S} hS ↦ (he_cov V S).mp hS⟩

/-- Pointwise evaluation of `pasteHomeomorph` is the identity on `X`. -/
@[simp, grind =]
theorem pasteHomeomorph_apply (hP : ⋃ i, P i = Set.univ) (hG : ∀ i, (G i).Saturated)
    {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set X} {G' : GTopology ι'}
    (hG' : G'.Saturated) (U : I → B') (hU : ∀ i, ι' (U i) = P i)
    (hUcov : G'.Covers ⊤ (Set.range U))
    (hopen : ∀ i {V : Set X}, V ⊆ P i →
      (V ∈ Set.range ι' ↔ ((↑) : P i → X) ⁻¹' V ∈ Set.range (ι i)))
    (hcovers : ∀ i {V : B'} {S : Set B'} {V' : B i} {S' : Set (B i)},
      ι' V = ((↑) : P i → X) '' ι i V' →
        ι' '' S = (fun W ↦ ((↑) : P i → X) '' ι i W) '' S' →
        (G'.Covers V S ↔ (G i).Covers V' S'))
    (x : X) :
    pasteHomeomorph hP hG hG' U hU hUcov hopen hcovers x = x :=
  Homeomorph.ofIsFiner_apply _ _ x

end Paste

section LocalDescent

variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {Y : Type u'} {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set Y}
  {G : GTopology ι} {G' : GTopology ι'}

/-- Local-on-target descent for admissible open embeddings: if `f : G.ContinuousMap G'` is an
injective continuous map into a saturated target G-topology `G'` (with arbitrary, not necessarily
saturated source G-topology `G`) and there exists an admissible cover `C` of `G'` such that every
base change `ContinuousMap.restrictPreimage f W` (`W ∈ C`) is an admissible open embedding, then
`f` is an admissible open embedding. -/
theorem IsOpenEmbedding.of_target_cover (hG' : G'.Saturated)
    {f : G.ContinuousMap G'} (hinj : Function.Injective f) {C : Set B'} (hC : G'.Covers ⊤ C)
    (hlocal : ∀ W ∈ C, IsOpenEmbedding (ContinuousMap.restrictPreimage f W)) :
    IsOpenEmbedding f := by
  have himg_inter (U : B) (W : B') : f '' ι U ∩ ι' W = f '' ι (U ⊓ f.comap W) := by
    rw [G.map_inf, f.coe_comap]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨⟨x, hxU, rfl⟩, hyW⟩
      exact ⟨x, ⟨hxU, hyW⟩, rfl⟩
    · rintro ⟨x, ⟨hxU, hxW⟩, rfl⟩
      exact ⟨⟨x, hxU, rfl⟩, hxW⟩
  have himg_sub (W : B') (hW : W ∈ C) (U : Set.Iic (f.comap W)) :
      ι' ((hlocal W hW).mapOpen U).1 = f '' ι U.1 := by
    have hcoe := (hlocal W hW).coe_mapOpen U
    have hsub := image_restrictEmbedding (ι := ι') W ((hlocal W hW).mapOpen U)
    rw [← hsub, hcoe, ← Set.image_comp]
    have hcomp : (((↑) : ι' W → Y) ∘ ⇑(ContinuousMap.restrictPreimage f W)) =
        f ∘ ((↑) : ι (f.comap W) → X) := by
      ext x
      exact ContinuousMap.coe_restrictPreimage_apply f W x
    rw [hcomp, Set.image_comp, image_restrictEmbedding (ι := ι)]
  have himg_local (U : B) (W : B') (hW : W ∈ C) :
      f '' ι U ∩ ι' W = ι' ((hlocal W hW).mapOpen ⟨U ⊓ f.comap W, inf_le_right⟩).1 := by
    rw [himg_inter, himg_sub W hW ⟨U ⊓ f.comap W, inf_le_right⟩]
  have himg (U : B) : f '' ι U ∈ Set.range ι' := by
    refine hG'.mem_range_of_covers hC (f '' ι U) (by rw [G'.map_top]; exact Set.subset_univ _) ?_
    intro W hW
    exact ⟨((hlocal W hW).mapOpen ⟨U ⊓ f.comap W, inf_le_right⟩).1, (himg_local U W hW).symm⟩
  rw [isOpenEmbedding_iff]
  refine ⟨hinj, himg, ?_⟩
  intro U S V T hS hV hT
  refine (hG'.covers_iff_restriction hC le_top).mpr ⟨?_, fun W hW ↦ ?_⟩
  · intro Z hZ
    have hZmem : ι' Z ∈ (fun M ↦ f '' ι M) '' S := hT ▸ ⟨Z, hZ, rfl⟩
    obtain ⟨M, hMS, hZM⟩ := hZmem
    rw [← ι'.le_iff_le, hV, ← hZM]
    exact Set.image_mono (ι.monotone (G.subset hS M hMS))
  · let eW := hlocal W hW
    have hSW := G.restriction hS (U ⊓ f.comap W) inf_le_left
    have hSW' : (G.restrict (f.comap W)).Covers ⟨U ⊓ f.comap W, inf_le_right⟩
        ((fun M : B ↦ (⟨M ⊓ (U ⊓ f.comap W), inf_le_right.trans inf_le_right⟩ :
          Set.Iic (f.comap W))) '' S) := by
      rw [restrict_covers_iff, Set.image_image]
      exact hSW
    have hcov_loc := (eW.covers_iff_mapOpen).mp hSW'
    rw [restrict_covers_iff] at hcov_loc
    have hVW : V ⊓ W = (eW.mapOpen ⟨U ⊓ f.comap W, inf_le_right⟩).1 := by
      apply ι'.injective
      rw [G'.map_inf, hV, himg_local U W hW]
    have hTW : ((fun Z ↦ Z ⊓ W) '' T) =
        ((↑) : Set.Iic W → B') '' (eW.mapOpen ''
          ((fun M : B ↦ (⟨M ⊓ (U ⊓ f.comap W), inf_le_right.trans inf_le_right⟩ :
            Set.Iic (f.comap W))) '' S)) := by
      apply Set.image_injective.mpr ι'.injective
      calc
        ι' '' ((fun Z ↦ Z ⊓ W) '' T)
            = (fun A : Set Y ↦ A ∩ ι' W) '' (ι' '' T) := by
              rw [Set.image_image, Set.image_image]
              exact Set.image_congr fun Z _ ↦ G'.map_inf Z W
        _ = (fun M : B ↦ f '' ι M ∩ ι' W) '' S := by
              rw [hT, Set.image_image]
        _ = (fun M : B ↦ f '' ι (M ⊓ (U ⊓ f.comap W))) '' S := by
              refine Set.image_congr fun M hMS ↦ ?_
              have hMU : M ⊓ U = M := inf_eq_left.mpr (G.subset hS M hMS)
              rw [← inf_assoc, hMU, himg_inter]
        _ = ι' '' (((↑) : Set.Iic W → B') '' (eW.mapOpen ''
              ((fun M : B ↦ (⟨M ⊓ (U ⊓ f.comap W), inf_le_right.trans inf_le_right⟩ :
                Set.Iic (f.comap W))) '' S))) := by
              rw [Set.image_image, Set.image_image, Set.image_image]
              exact Set.image_congr fun M _ ↦
                (himg_sub W hW ⟨M ⊓ (U ⊓ f.comap W), inf_le_right.trans inf_le_right⟩).symm
    rw [hVW, hTW]
    exact hcov_loc

end LocalDescent

section Topological

variable {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map `f : C(X, Y)` between ordinary topological spaces induces an admissible open
embedding of `topological` G-topologies if and only if `f` is an ordinary topological open
embedding (`Topology.IsOpenEmbedding f`). -/
@[simp, grind =]
theorem isOpenEmbedding_ofContinuousMap_iff (f : C(X, Y)) :
    IsOpenEmbedding (TauCeti.GTopology.ContinuousMap.ofContinuousMap f) ↔
      Topology.IsOpenEmbedding f := by
  rw [isOpenEmbedding_iff, Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap]
  constructor
  · rintro ⟨hinj, himg, -⟩
    rw [TauCeti.GTopology.ContinuousMap.coe_ofContinuousMap] at hinj
    refine ⟨f.continuous, hinj, fun U hU ↦ ?_⟩
    obtain ⟨V, hV⟩ := himg ⟨U, hU⟩
    rw [opensEmbedding_apply, TauCeti.GTopology.ContinuousMap.coe_ofContinuousMap,
      opensEmbedding_apply] at hV
    exact hV ▸ V.isOpen
  · rintro ⟨-, hinj, hopen⟩
    refine ⟨by rwa [TauCeti.GTopology.ContinuousMap.coe_ofContinuousMap], fun U ↦ ?_, ?_⟩
    · refine ⟨⟨f '' U, hopen U U.isOpen⟩, ?_⟩
      rw [opensEmbedding_apply, TauCeti.GTopology.ContinuousMap.coe_ofContinuousMap,
        opensEmbedding_apply]
      rfl
    · intro U S V T hS hV hT
      rw [topological_covers_iff] at hS ⊢
      rw [opensEmbedding_apply, TauCeti.GTopology.ContinuousMap.coe_ofContinuousMap,
        opensEmbedding_apply] at hV
      have hT' : ((fun W : Opens Y ↦ (W : Set Y)) '' T) =
          (fun W : Opens X ↦ ⇑f '' (W : Set X)) '' S := by
        simpa only [opensEmbedding_apply, TauCeti.GTopology.ContinuousMap.coe_ofContinuousMap]
          using hT
      have hU' : (V : Set Y) = ⇑f '' (U : Set X) := hV
      rw [hT', hU', ← hS, Set.image_sUnion, Set.image_image]

end Topological

end PasteAndDescent

end PaperLib.GTopology

end
