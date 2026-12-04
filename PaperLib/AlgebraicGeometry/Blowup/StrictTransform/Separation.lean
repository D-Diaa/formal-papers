module

public import PaperLib.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import PaperLib.AlgebraicGeometry.IdealSheaf.SubschemeLattice
public import TauCeti.AlgebraicGeometry.Blowup.Pullback

import TauCeti.AlgebraicGeometry.Blowup.StrictTransform

/-!
# Restricted Blowups, Coprime Separation, and Affine-Plane Witnesses

Building on `PaperLib.AlgebraicGeometry.Blowup.StrictTransform.Basic`, this module establishes
three main results on strict transforms over arbitrary schemes (with zero Noetherian or finite-type
hypotheses):

1. **Strict transform as the blowup of the restricted center (Stacks Tag `080E`)**: proves over any
   scheme $X$ that the Rees closed immersion `I.blowupMap J.subschemeι` has kernel
   `I.strictTransformAlong I.blowupToBase J` (`ker_blowupMap_subschemeι`), constructs
   `strictTransformBlowupIso` over both `I.blowup` and `J.subscheme`, and deduces
   `IsBlowupAlong.strictTransformToSubscheme` for every blowup `[IsBlowupAlong I π]`.
2. **Scheme-theoretic disjointness and coproduct decomposition**: proves that blowing up
   $\mathcal{I} \sqcup \mathcal{J}$ renders the strict transform ideal sheaves comaximal
   (`strictTransformAlong_sup_center_eq_top`), making their strict transform subschemes disjoint and
   decomposing the strict transform of $V(\mathcal{I} \sqcap \mathcal{J})$ as a categorical
   coproduct (`strictTransformSubschemeInfIsoCoprod`).
3. **Coordinate-axis separation witness on $\mathbb{A}^2_{\mathbb{Q}}$**: constructs the coordinate
   axes $V(X_0)$ and $V(X_1)$ on $\mathrm{Spec}\,\mathbb{Q}[X_0, X_1]$, proving that they meet at a
   nonempty origin subscheme while their strict transforms on $\mathrm{Bl}_{(X_0, X_1)}$ are
   isomorphic to $\mathbb{A}^1_{\mathbb{Q}}$ (hence nonempty and nontrivial), scheme-theoretically
   disjoint, and decompose the strict transform of $V(X_0 X_1)$ as a categorical coproduct.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData`: `ker_blowupMap_subschemeι`, `strictTransformBlowupIso`,
  `strictTransformSubschemeIsoOfIso`,
  `strictTransformAlong_sup_center_eq_top_of_isEffectiveCartier`,
  `strictTransformAlong_sup_center_eq_top`, `disjoint_support_strictTransformAlong_sup_center`,
  `isEmpty_subscheme_sup_strictTransformAlong`, `strictTransformSubschemeInfIsoCoprod`.
* `AlgebraicGeometry.IsBlowupAlong`: `strictTransformToSubscheme`.
* `AlgebraicGeometry`: `affinePlaneRatAxis`, `subschemeSupAffinePlaneRatAxisIsoSpec`,
  `nonempty_subscheme_sup_affinePlaneRatAxis`,
  `nonempty_iso_strictTransformSubscheme_affinePlaneRatAxis`,
  `nontrivial_strictTransformSubscheme_affinePlaneRatAxis`,
  `isEmpty_subscheme_sup_strictTransformAlong_affinePlaneRatAxis`,
  `nonempty_iso_coprod_strictTransformSubscheme_inf_affinePlaneRatAxis`.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Polynomial TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Strict transform as the blowup of the restricted center (Stacks Tag `080E`) -/

namespace Scheme.IdealSheafData

section RestrictedBlowup

variable {X B₁ B₂ : Scheme.{u}}

/-- **Kernel of the Rees closed immersion (Stacks Tag `080E`).** Over an arbitrary scheme `X` (with
zero Noetherian or finiteness assumption), the closed immersion
`I.blowupMap J.subschemeι : (I.comap J.subschemeι).blowup ⟶ I.blowup` has kernel ideal sheaf equal
to `I.strictTransformAlong I.blowupToBase J`. -/
@[simp, grind =]
theorem ker_blowupMap_subschemeι (I J : X.IdealSheafData) :
    (I.blowupMap J.subschemeι).ker = I.strictTransformAlong I.blowupToBase J := by
  let g := J.subschemeι
  let p₁ := pullback.fst g I.blowupToBase
  let p₂ := pullback.snd g I.blowupToBase
  let E := I.comap I.blowupToBase
  have : E.sheaf.IsFiniteType := I.isEffectiveCartier_comap_blowupToBase.isFiniteType_sheaf
  have hW : (p₁ ≫ g) ⁻¹ᵁ I.support.compl = p₂ ⁻¹ᵁ E.support.compl := by
    rw [pullback.condition, Scheme.Hom.comp_preimage, ← I.compl_support_comap I.blowupToBase]
  have hp₂ : p₂.ker = J.comap I.blowupToBase := by
    rw [ker_eq_comap_of_isPullback g (IsPullback.of_hasPullback g I.blowupToBase).flip,
      J.ker_subschemeι]
  rw [I.ker_blowupMap g, hW, ← morphismRestrict_ι p₂ E.support.compl, Scheme.Hom.ker_comp,
    ker_eq_comap_of_isPullback p₂ (isPullback_morphismRestrict p₂ E.support.compl), hp₂,
    strictTransformAlong_def]
  exact map_comap_compl_ι_eq_saturation (J.comap I.blowupToBase) E

/-- Canonical scheme isomorphism `I.strictTransformSubscheme I.blowupToBase J ≅
(I.comap J.subschemeι).blowup` identifying the strict transform of `V(J)` in `I.blowup` with the
blowup of `V(J)` along the restricted center `I.comap J.subschemeι`. -/
noncomputable def strictTransformBlowupIso (I J : X.IdealSheafData) :
    I.strictTransformSubscheme I.blowupToBase J ≅ (I.comap J.subschemeι).blowup where
  hom := IsClosedImmersion.lift (I.blowupMap J.subschemeι)
    (I.strictTransformAlong I.blowupToBase J).subschemeι
    (by rw [ker_blowupMap_subschemeι, ker_subschemeι])
  inv := IsClosedImmersion.lift (I.strictTransformAlong I.blowupToBase J).subschemeι
    (I.blowupMap J.subschemeι) (by rw [ker_subschemeι, ker_blowupMap_subschemeι])
  hom_inv_id := by
    rw [← cancel_mono (I.strictTransformAlong I.blowupToBase J).subschemeι, Category.assoc,
      IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (I.blowupMap J.subschemeι), Category.assoc, IsClosedImmersion.lift_fac,
      IsClosedImmersion.lift_fac, Category.id_comp]

/-- Definitional expansion of `(I.strictTransformBlowupIso J).hom`. -/
theorem strictTransformBlowupIso_hom_def (I J : X.IdealSheafData) :
    (I.strictTransformBlowupIso J).hom = IsClosedImmersion.lift (I.blowupMap J.subschemeι)
      (I.strictTransformAlong I.blowupToBase J).subschemeι
      (by rw [ker_blowupMap_subschemeι, ker_subschemeι]) := rfl

/-- Definitional expansion of `(I.strictTransformBlowupIso J).inv`. -/
theorem strictTransformBlowupIso_inv_def (I J : X.IdealSheafData) :
    (I.strictTransformBlowupIso J).inv =
      IsClosedImmersion.lift (I.strictTransformAlong I.blowupToBase J).subschemeι
        (I.blowupMap J.subschemeι) (by rw [ker_subschemeι, ker_blowupMap_subschemeι]) := rfl

/-- Compatibility of `(I.strictTransformBlowupIso J).hom` with the ambient closed immersion into
`I.blowup`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformBlowupIso_hom_blowupMap (I J : X.IdealSheafData) :
    (I.strictTransformBlowupIso J).hom ≫ I.blowupMap J.subschemeι =
      (I.strictTransformAlong I.blowupToBase J).subschemeι :=
  IsClosedImmersion.lift_fac _ _ _

/-- Compatibility of `(I.strictTransformBlowupIso J).inv` with the ambient closed immersion into
`I.blowup`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformBlowupIso_inv_subschemeι (I J : X.IdealSheafData) :
    (I.strictTransformBlowupIso J).inv ≫ (I.strictTransformAlong I.blowupToBase J).subschemeι =
      I.blowupMap J.subschemeι :=
  IsClosedImmersion.lift_fac _ _ _

/-- Compatibility of `(I.strictTransformBlowupIso J).hom` with the projections to `J.subscheme`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformBlowupIso_hom_blowupToBase (I J : X.IdealSheafData) :
    (I.strictTransformBlowupIso J).hom ≫ (I.comap J.subschemeι).blowupToBase =
      I.strictTransformToSubscheme I.blowupToBase J := by
  rw [← cancel_mono J.subschemeι, Category.assoc, ← I.blowupMap_blowupToBase J.subschemeι,
    strictTransformBlowupIso_hom_blowupMap_assoc, subschemeι_strictTransformAlong_comp]

/-- Compatibility of `(I.strictTransformBlowupIso J).inv` with the projections to `J.subscheme`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformBlowupIso_inv_strictTransformToSubscheme (I J : X.IdealSheafData) :
    (I.strictTransformBlowupIso J).inv ≫ I.strictTransformToSubscheme I.blowupToBase J =
      (I.comap J.subschemeι).blowupToBase := by
  rw [Iso.inv_comp_eq, strictTransformBlowupIso_hom_blowupToBase]

private lemma comap_iso_colon {A C : B₂.IdealSheafData} (e : B₁ ≅ B₂) :
    (A.colon C).comap e.hom = (A.comap e.hom).colon (C.comap e.hom) := by
  refine eq_of_forall_le_iff fun K ↦ ?_
  have h1 : K ≤ (A.colon C).comap e.hom ↔ K.comap e.inv ≤ A.colon C :=
    ⟨fun h ↦ by simpa [← comap_comp] using comap_mono e.inv h,
      fun h ↦ by simpa [← comap_comp] using comap_mono e.hom h⟩
  rw [h1, le_colon_iff, le_colon_iff]
  exact ⟨fun h ↦ by simpa [comap_mul, ← comap_comp] using comap_mono e.hom h,
    fun h ↦ by simpa [comap_mul, ← comap_comp] using comap_mono e.inv h⟩

private lemma comap_iso_saturation {A C : B₂.IdealSheafData} (e : B₁ ≅ B₂) :
    (A.saturation C).comap e.hom = (A.comap e.hom).saturation (C.comap e.hom) := by
  refine eq_of_forall_ge_iff fun K ↦ ?_
  have h1 : (A.saturation C).comap e.hom ≤ K ↔ A.saturation C ≤ K.comap e.inv :=
    ⟨fun h ↦ by simpa [← comap_comp] using comap_mono e.inv h,
      fun h ↦ by simpa [← comap_comp] using comap_mono e.hom h⟩
  rw [h1, saturation_def, saturation_def, iSup_le_iff, iSup_le_iff]
  refine forall_congr' fun n ↦ ?_
  rw [← comap_pow, ← comap_iso_colon]
  exact ⟨fun h ↦ by simpa [← comap_comp] using comap_mono e.hom h,
    fun h ↦ by simpa [← comap_comp] using comap_mono e.inv h⟩

/-- Transporting `strictTransformAlong` across a source isomorphism `e : B₁ ≅ B₂` over `X`
(`e.hom ≫ π₂ = π₁`) pulls back the strict transform ideal sheaf via `comap e.hom`. -/
theorem comap_strictTransformAlong_iso (I : X.IdealSheafData) {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X}
    (e : B₁ ≅ B₂) (he : e.hom ≫ π₂ = π₁) (J : X.IdealSheafData) :
    (I.strictTransformAlong π₂ J).comap e.hom = I.strictTransformAlong π₁ J := by
  rw [strictTransformAlong_def, strictTransformAlong_def, comap_iso_saturation, ← comap_comp,
    ← comap_comp, he]

/-- Isomorphism `I.strictTransformSubscheme π₁ J ≅ I.strictTransformSubscheme π₂ J` induced by a
source isomorphism `e : B₁ ≅ B₂` satisfying `e.hom ≫ π₂ = π₁`. -/
noncomputable def strictTransformSubschemeIsoOfIso (I : X.IdealSheafData) {π₁ : B₁ ⟶ X}
    {π₂ : B₂ ⟶ X} (e : B₁ ≅ B₂) (he : e.hom ≫ π₂ = π₁) (J : X.IdealSheafData) :
    I.strictTransformSubscheme π₁ J ≅ I.strictTransformSubscheme π₂ J where
  hom := subschemeMap (I.strictTransformAlong π₁ J) (I.strictTransformAlong π₂ J) e.hom
    (le_map_iff_comap_le.mpr (I.comap_strictTransformAlong_iso e he J).le)
  inv := subschemeMap (I.strictTransformAlong π₂ J) (I.strictTransformAlong π₁ J) e.inv
    (le_map_iff_comap_le.mpr
      (I.comap_strictTransformAlong_iso e.symm (e.inv_comp_eq.mpr he.symm) J).le)
  hom_inv_id := by
    rw [← cancel_mono (I.strictTransformAlong π₁ J).subschemeι, Category.assoc,
      subschemeMap_subschemeι, subschemeMap_subschemeι_assoc, e.hom_inv_id, Category.comp_id,
      Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (I.strictTransformAlong π₂ J).subschemeι, Category.assoc,
      subschemeMap_subschemeι, subschemeMap_subschemeι_assoc, e.inv_hom_id, Category.comp_id,
      Category.id_comp]

/-- Definitional expansion of `(I.strictTransformSubschemeIsoOfIso e he J).hom`. -/
theorem strictTransformSubschemeIsoOfIso_hom_def (I : X.IdealSheafData) {π₁ : B₁ ⟶ X}
    {π₂ : B₂ ⟶ X} (e : B₁ ≅ B₂) (he : e.hom ≫ π₂ = π₁) (J : X.IdealSheafData) :
    (I.strictTransformSubschemeIsoOfIso e he J).hom =
      subschemeMap (I.strictTransformAlong π₁ J) (I.strictTransformAlong π₂ J) e.hom
        (le_map_iff_comap_le.mpr (I.comap_strictTransformAlong_iso e he J).le) := rfl

/-- Definitional expansion of `(I.strictTransformSubschemeIsoOfIso e he J).inv`. -/
theorem strictTransformSubschemeIsoOfIso_inv_def (I : X.IdealSheafData) {π₁ : B₁ ⟶ X}
    {π₂ : B₂ ⟶ X} (e : B₁ ≅ B₂) (he : e.hom ≫ π₂ = π₁) (J : X.IdealSheafData) :
    (I.strictTransformSubschemeIsoOfIso e he J).inv =
      subschemeMap (I.strictTransformAlong π₂ J) (I.strictTransformAlong π₁ J) e.inv
        (le_map_iff_comap_le.mpr
          (I.comap_strictTransformAlong_iso e.symm (e.inv_comp_eq.mpr he.symm) J).le) := rfl

/-- Compatibility of `(I.strictTransformSubschemeIsoOfIso e he J).hom` with the ambient closed
immersions into `B₁` and `B₂`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformSubschemeIsoOfIso_hom_subschemeι (I : X.IdealSheafData) {π₁ : B₁ ⟶ X}
    {π₂ : B₂ ⟶ X} (e : B₁ ≅ B₂) (he : e.hom ≫ π₂ = π₁) (J : X.IdealSheafData) :
    (I.strictTransformSubschemeIsoOfIso e he J).hom ≫ (I.strictTransformAlong π₂ J).subschemeι =
      (I.strictTransformAlong π₁ J).subschemeι ≫ e.hom :=
  subschemeMap_subschemeι (I.strictTransformAlong π₁ J) (I.strictTransformAlong π₂ J) e.hom
    (le_map_iff_comap_le.mpr (I.comap_strictTransformAlong_iso e he J).le)

/-- Compatibility of `(I.strictTransformSubschemeIsoOfIso e he J).hom` with the projections to
`J.subscheme`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformSubschemeIsoOfIso_hom_strictTransformToSubscheme (I : X.IdealSheafData)
    {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X} (e : B₁ ≅ B₂) (he : e.hom ≫ π₂ = π₁) (J : X.IdealSheafData) :
    (I.strictTransformSubschemeIsoOfIso e he J).hom ≫ I.strictTransformToSubscheme π₂ J =
      I.strictTransformToSubscheme π₁ J := by
  rw [← cancel_mono J.subschemeι, Category.assoc, ← subschemeι_strictTransformAlong_comp,
    strictTransformSubschemeIsoOfIso_hom_subschemeι_assoc, he,
    subschemeι_strictTransformAlong_comp]

end RestrictedBlowup

end Scheme.IdealSheafData

namespace IsBlowupAlong

/-- **Universal property of the restricted blowup on strict transforms.** For every blowup
`π : B ⟶ X` along `I` and every closed subscheme `V(J) ⊆ X`, the induced projection
`I.strictTransformToSubscheme π J : I.strictTransformSubscheme π J ⟶ J.subscheme` is a blowup of
`J.subscheme` along the restricted center `I.comap J.subschemeι`. -/
theorem strictTransformToSubscheme {X B : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong I π] (J : X.IdealSheafData) :
    IsBlowupAlong (I.comap J.subschemeι) (I.strictTransformToSubscheme π J) := by
  let e : I.strictTransformSubscheme π J ≅ (I.comap J.subschemeι).blowup :=
    (I.strictTransformSubschemeIsoOfIso (isoBlowup I π)
      (isoBlowup_hom_blowupToBase I π) J).trans (I.strictTransformBlowupIso J)
  refine of_iso_source (I.comap J.subschemeι) e
    (π₂ := (I.comap J.subschemeι).blowupToBase) ?_
  dsimp [e]
  rw [Category.assoc, Scheme.IdealSheafData.strictTransformBlowupIso_hom_blowupToBase,
    Scheme.IdealSheafData.strictTransformSubschemeIsoOfIso_hom_strictTransformToSubscheme]

end IsBlowupAlong

/-! ### 2. Disjointness and coproduct decomposition after blowing up the intersection -/

namespace Scheme.IdealSheafData

section CoprimeSeparation

variable {X B : Scheme.{u}}

/-- **Comaximality of strict transforms under an effective Cartier sum pullback.** Whenever
`((I ⊔ J).comap π)` is effective Cartier on `B`, the strict transform ideal sheaves of `I` and `J`
along `π` relative to `I ⊔ J` satisfy
`(I ⊔ J).strictTransformAlong π I ⊔ (I ⊔ J).strictTransformAlong π J = ⊤`. -/
theorem strictTransformAlong_sup_center_eq_top_of_isEffectiveCartier (I J : X.IdealSheafData)
    (π : B ⟶ X) (hK : ((I ⊔ J).comap π).IsEffectiveCartier) :
    (I ⊔ J).strictTransformAlong π I ⊔ (I ⊔ J).strictTransformAlong π J = ⊤ := by
  let K := I ⊔ J
  have : (K.comap π).sheaf.IsFiniteType := hK.isFiniteType_sheaf
  choose W hxW c hc hWc using (isEffectiveCartier_iff (K.comap π)).mp hK
  refine ext_of_iSup_eq_top W (eq_top_iff.mpr fun b _ ↦ Opens.mem_iSup.mpr ⟨b, hxW b⟩) fun b ↦ ?_
  rw [ideal_top, Pi.top_apply, Ideal.eq_top_iff_one, ideal_sup, Pi.sup_apply]
  have hsup : (I.comap π).ideal (W b) ⊔ (J.comap π).ideal (W b) = Ideal.span {c b} := by
    rw [← Pi.sup_apply, ← ideal_sup, ← comap_sup]; exact hWc b
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
    (hsup.symm ▸ Ideal.mem_span_singleton_self (c b))
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hsup ▸ Submodule.mem_sup_left hx)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hsup ▸ Submodule.mem_sup_right hy)
  have huv : u + v = 1 := hc b (by
    change c b * (u + v) = c b * 1; rw [mul_add, ← hu, ← hv, hxy, mul_one])
  have hcolon {A : X.IdealSheafData} {z w : Γ(B, (W b).1)} (hz : z ∈ (A.comap π).ideal (W b))
      (hzw : c b * w = z) : w ∈ (K.strictTransformAlong π A).ideal (W b) := by
    refine colon_le_saturation (A.comap π) (K.comap π) (W b) ?_
    rw [ideal_colon_of_isFiniteType_sheaf, hWc b, Submodule.mem_colon]
    rintro r hr
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
    change w * (c b * q) ∈ (A.comap π).ideal (W b)
    rw [← mul_assoc, mul_comm w (c b), hzw]
    exact Ideal.mul_mem_right q _ hz
  rw [← huv]
  exact Submodule.add_mem_sup (hcolon hx hu.symm) (hcolon hy hv.symm)

/-- **Comaximality of strict transforms after blowing up the intersection.** For any closed
subschemes `V(I)` and `V(J)` of any scheme `X` and any blowup `π : B ⟶ X` along `I ⊔ J`,
`(I ⊔ J).strictTransformAlong π I ⊔ (I ⊔ J).strictTransformAlong π J = ⊤`. -/
@[simp, grind =]
theorem strictTransformAlong_sup_center_eq_top (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    (I ⊔ J).strictTransformAlong π I ⊔ (I ⊔ J).strictTransformAlong π J = ⊤ :=
  strictTransformAlong_sup_center_eq_top_of_isEffectiveCartier I J π
    (IsBlowupAlong.isEffectiveCartier_comap (I := I ⊔ J) (π := π))

/-- On any blowup `π : B ⟶ X` along `I ⊔ J`, the supports of the strict transforms of `I` and `J`
are disjoint in `Closeds B`. -/
theorem disjoint_support_strictTransformAlong_sup_center (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    Disjoint ((I ⊔ J).strictTransformAlong π I).support
      ((I ⊔ J).strictTransformAlong π J).support :=
  disjoint_support_iff_sup_eq_top.mpr (strictTransformAlong_sup_center_eq_top I J π)

/-- Set-level support disjointness of the strict transforms of `I` and `J` on any blowup along
`I ⊔ J`. -/
theorem disjoint_coe_support_strictTransformAlong_sup_center (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    Disjoint (((I ⊔ J).strictTransformAlong π I).support : Set B)
      (((I ⊔ J).strictTransformAlong π J).support : Set B) := by
  have h := disjoint_support_strictTransformAlong_sup_center I J π
  rw [disjoint_iff, ← SetLike.coe_set_eq] at h
  exact Set.disjoint_iff_inter_eq_empty.mpr h

/-- On any blowup `π : B ⟶ X` along `I ⊔ J`, the scheme-theoretic intersection
`V((I ⊔ J).strictTransformAlong π I ⊔ (I ⊔ J).strictTransformAlong π J)` is empty. -/
instance isEmpty_subscheme_sup_strictTransformAlong (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    IsEmpty (((I ⊔ J).strictTransformAlong π I ⊔ (I ⊔ J).strictTransformAlong π J).subscheme) :=
  (isEmpty_subscheme_iff _).mpr (strictTransformAlong_sup_center_eq_top I J π)

/-- On any blowup `π : B ⟶ X` along `I ⊔ J`, the fiber product of the strict transform closed
immersions into `B` is empty. -/
instance isEmpty_pullback_strictTransformSubschemeι (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    IsEmpty (Limits.pullback (C := Scheme.{u}) ((I ⊔ J).strictTransformSubschemeι π I)
      ((I ⊔ J).strictTransformSubschemeι π J)) := by
  rw [strictTransformSubschemeι_def, strictTransformSubschemeι_def]
  exact isEmpty_pullback_subschemeι_iff_sup_eq_top.mpr
    (strictTransformAlong_sup_center_eq_top I J π)

/-- **Coproduct decomposition of the strict transform of a union after blowing up the
intersection.** On any blowup `π : B ⟶ X` along `I ⊔ J`, the strict transform of the
scheme-theoretic union `I ⊓ J` decomposes canonically as the categorical coproduct of the strict
transforms of `I` and `J`. -/
noncomputable def strictTransformSubschemeInfIsoCoprod (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    ((I ⊔ J).strictTransformSubscheme π I) ⨿ ((I ⊔ J).strictTransformSubscheme π J) ≅
      (I ⊔ J).strictTransformSubscheme π (I ⊓ J) :=
  (subschemeInfIsoCoprod (disjoint_support_strictTransformAlong_sup_center I J π)).trans
    { hom := inclusion ((I ⊔ J).strictTransformAlong_inf π I J).le
      inv := inclusion ((I ⊔ J).strictTransformAlong_inf π I J).ge
      hom_inv_id := by rw [inclusion_comp, inclusion_id]
      inv_hom_id := by rw [inclusion_comp, inclusion_id] }

/-- Definitional expansion of `(strictTransformSubschemeInfIsoCoprod I J π).hom`. -/
theorem strictTransformSubschemeInfIsoCoprod_hom_def (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    (strictTransformSubschemeInfIsoCoprod I J π).hom =
      (subschemeInfIsoCoprod (disjoint_support_strictTransformAlong_sup_center I J π)).hom ≫
        inclusion ((I ⊔ J).strictTransformAlong_inf π I J).le := rfl

/-- Definitional expansion of `(strictTransformSubschemeInfIsoCoprod I J π).inv`. -/
theorem strictTransformSubschemeInfIsoCoprod_inv_def (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    (strictTransformSubschemeInfIsoCoprod I J π).inv =
      inclusion ((I ⊔ J).strictTransformAlong_inf π I J).ge ≫
        (subschemeInfIsoCoprod (disjoint_support_strictTransformAlong_sup_center I J π)).inv := rfl

/-- Composing `coprod.inl` with `strictTransformSubschemeInfIsoCoprod` recovers the closed
inclusion of the first strict transform. -/
@[reassoc (attr := simp), grind =]
theorem inl_strictTransformSubschemeInfIsoCoprod_hom (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    coprod.inl ≫ (strictTransformSubschemeInfIsoCoprod I J π).hom =
      inclusion ((I ⊔ J).strictTransformAlong_mono π inf_le_left) := by
  rw [strictTransformSubschemeInfIsoCoprod_hom_def, inl_subschemeInfIsoCoprod_hom_assoc,
    inclusion_comp]

/-- Composing `coprod.inr` with `strictTransformSubschemeInfIsoCoprod` recovers the closed
inclusion of the second strict transform. -/
@[reassoc (attr := simp), grind =]
theorem inr_strictTransformSubschemeInfIsoCoprod_hom (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    coprod.inr ≫ (strictTransformSubschemeInfIsoCoprod I J π).hom =
      inclusion ((I ⊔ J).strictTransformAlong_mono π inf_le_right) := by
  rw [strictTransformSubschemeInfIsoCoprod_hom_def, inr_subschemeInfIsoCoprod_hom_assoc,
    inclusion_comp]

/-- Compatibility of `strictTransformSubschemeInfIsoCoprod` with the ambient closed immersions
into `B`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformSubschemeInfIsoCoprod_hom_subschemeι (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I ⊔ J) π] :
    (strictTransformSubschemeInfIsoCoprod I J π).hom ≫
        ((I ⊔ J).strictTransformAlong π (I ⊓ J)).subschemeι =
      coprod.desc ((I ⊔ J).strictTransformAlong π I).subschemeι
        ((I ⊔ J).strictTransformAlong π J).subschemeι := by
  apply coprod.hom_ext
  · rw [inl_strictTransformSubschemeInfIsoCoprod_hom_assoc, inclusion_subschemeι, coprod.inl_desc]
  · rw [inr_strictTransformSubschemeInfIsoCoprod_hom_assoc, inclusion_subschemeι, coprod.inr_desc]

/-- Composing the closed inclusion of the first strict transform with
`(strictTransformSubschemeInfIsoCoprod I J π).inv` recovers `coprod.inl`. -/
@[reassoc (attr := simp), grind =]
theorem inclusion_left_strictTransformSubschemeInfIsoCoprod_inv (I J : X.IdealSheafData)
    (π : B ⟶ X) [IsBlowupAlong (I ⊔ J) π] :
    inclusion ((I ⊔ J).strictTransformAlong_mono π (inf_le_left : I ⊓ J ≤ I)) ≫
        (strictTransformSubschemeInfIsoCoprod I J π).inv = coprod.inl := by
  rw [Iso.comp_inv_eq, inl_strictTransformSubschemeInfIsoCoprod_hom]

/-- Composing the closed inclusion of the second strict transform with
`(strictTransformSubschemeInfIsoCoprod I J π).inv` recovers `coprod.inr`. -/
@[reassoc (attr := simp), grind =]
theorem inclusion_right_strictTransformSubschemeInfIsoCoprod_inv (I J : X.IdealSheafData)
    (π : B ⟶ X) [IsBlowupAlong (I ⊔ J) π] :
    inclusion ((I ⊔ J).strictTransformAlong_mono π (inf_le_right : I ⊓ J ≤ J)) ≫
        (strictTransformSubschemeInfIsoCoprod I J π).inv = coprod.inr := by
  rw [Iso.comp_inv_eq, inr_strictTransformSubschemeInfIsoCoprod_hom]

end CoprimeSeparation

end Scheme.IdealSheafData

/-! ### 3. Coordinate-axis separation witness in the rational affine plane -/

section AffinePlaneWitnesses

/-- The $i$-th coordinate-axis ideal sheaf $V(X_i)$ (`i : Fin 2`) on the rational affine plane
`Spec (.of (MvPolynomial (Fin 2) ℚ))`. -/
noncomputable def affinePlaneRatAxis (i : Fin 2) :
    (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span {MvPolynomial.X i}).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom)

/-- Definitional expansion of `affinePlaneRatAxis`. -/
theorem affinePlaneRatAxis_def (i : Fin 2) :
    affinePlaneRatAxis i = Scheme.IdealSheafData.ofIdealTop ((Ideal.span {MvPolynomial.X i}).map
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom) := rfl

private noncomputable def evalAxisHom (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* ℚ[X] :=
  (MvPolynomial.aeval (fun j : Fin 2 ↦ if j = i then (0 : ℚ[X]) else Polynomial.X)).toRingHom

private noncomputable def inclAxisHom (i : Fin 2) : ℚ[X] →+* MvPolynomial (Fin 2) ℚ :=
  (Polynomial.aeval (MvPolynomial.X (1 - i))).toRingHom

private lemma evalAxisHom_comp_inclAxisHom (i : Fin 2) :
    (evalAxisHom i).comp (inclAxisHom i) = RingHom.id ℚ[X] := by
  apply Polynomial.ringHom_ext
  · intro q; change MvPolynomial.aeval _ (Polynomial.aeval _ (Polynomial.C q)) = _; simp
  · change MvPolynomial.aeval _ (Polynomial.aeval _ Polynomial.X) = _; fin_cases i <;> simp

private lemma evalAxisHom_surjective (i : Fin 2) : Function.Surjective (evalAxisHom i) :=
  Function.RightInverse.surjective (RingHom.congr_fun (evalAxisHom_comp_inclAxisHom i))

private lemma sub_incl_eval_mem_span (i : Fin 2) (p : MvPolynomial (Fin 2) ℚ) :
    p - inclAxisHom i (evalAxisHom i p) ∈ Ideal.span {MvPolynomial.X i} := by
  let ψ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    (inclAxisHom i).comp (evalAxisHom i)
  change p - ψ p ∈ Ideal.span {MvPolynomial.X i}
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hψ : ψ (MvPolynomial.C a) = MvPolynomial.C a := by
      dsimp [ψ, inclAxisHom, evalAxisHom]; simp
    rw [hψ, sub_self]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ hf hg
  | mul_X f j hf =>
    have hsplit : f * MvPolynomial.X j - ψ (f * MvPolynomial.X j) =
        (f - ψ f) * MvPolynomial.X j + ψ f * (MvPolynomial.X j - ψ (MvPolynomial.X j)) := by
      rw [map_mul]; ring
    rw [hsplit]
    refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ ?_)
    by_cases hj : j = i
    · subst hj
      have hψX : ψ (MvPolynomial.X j) = 0 := by dsimp [ψ, inclAxisHom, evalAxisHom]; simp
      rw [hψX, sub_zero]; exact Ideal.subset_span rfl
    · have hj' : 1 - i = j := by fin_cases i <;> fin_cases j <;> simp_all
      have hψX : ψ (MvPolynomial.X j) = MvPolynomial.X j := by
        dsimp [ψ, inclAxisHom, evalAxisHom]; simp [hj, hj']
      rw [hψX, sub_self]; exact Submodule.zero_mem _

private lemma ker_evalAxisHom (i : Fin 2) :
    RingHom.ker (evalAxisHom i) = Ideal.span {MvPolynomial.X i} := by
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · rw [RingHom.mem_ker] at hp
    have hmem := sub_incl_eval_mem_span i p
    rwa [hp, map_zero, sub_zero] at hmem
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change MvPolynomial.aeval _ (MvPolynomial.X i) = 0; simp

private lemma isClosedImmersion_spec_evalAxisHom (i : Fin 2) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (evalAxisHom i))) :=
  IsClosedImmersion.spec_of_surjective _ (evalAxisHom_surjective i)

private lemma ker_spec_evalAxisHom (i : Fin 2) :
    (Spec.map (CommRingCat.ofHom (evalAxisHom i))).ker = affinePlaneRatAxis i := by
  rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, ker_evalAxisHom, affinePlaneRatAxis_def]

private lemma ofIdealTop_sup_eq {X : Scheme.{u}} (I J : Ideal Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  ext U : 2; simp [Ideal.map_sup]

private lemma isEffectiveCartier_comap_origin_affinePlaneRatAxis (i : Fin 2)
    (e : Spec (.of ℚ[X]) ≅ (affinePlaneRatAxis i).subscheme)
    (he_comp : e.hom ≫ (affinePlaneRatAxis i).subschemeι =
      Spec.map (CommRingCat.ofHom (evalAxisHom i))) :
    ((affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).comap
      (affinePlaneRatAxis i).subschemeι).IsEffectiveCartier := by
  have hpull : ((affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).comap
      (Spec.map (CommRingCat.ofHom (evalAxisHom i)))).IsEffectiveCartier := by
    have hmap : ((Ideal.span {MvPolynomial.X (0 : Fin 2)} ⊔
        Ideal.span {MvPolynomial.X (1 : Fin 2)}).map (evalAxisHom i)) =
        Ideal.span {(Polynomial.X : ℚ[X])} := by
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
      fin_cases i <;> simp [evalAxisHom]
    rw [Scheme.IdealSheafData.comap_sup, affinePlaneRatAxis_def, affinePlaneRatAxis_def,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
      ← ofIdealTop_sup_eq, ← Ideal.map_sup, ← Ideal.map_sup, hmap, Ideal.map_span,
      Set.image_singleton]
    let eΓ := (Scheme.ΓSpecIso (.of ℚ[X])).symm.commRingCatIsoToRingEquiv
    have hreg : IsSMulRegular Γ(Spec (.of ℚ[X]), ⊤) (eΓ Polynomial.X) := fun a b hab ↦ by
      apply eΓ.symm.injective
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      have heq := congrArg eΓ.symm (show eΓ Polynomial.X * a = eΓ Polynomial.X * b from hab)
      simpa only [map_mul, eΓ.symm_apply_apply] using heq
    have h := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop (𝟙 (Spec (.of ℚ[X]))) hreg
    rwa [Scheme.Hom.id_appTop] at h
  have hiso : ((affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).comap
      (affinePlaneRatAxis i).subschemeι) =
      (((affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).comap
        (Spec.map (CommRingCat.ofHom (evalAxisHom i)))).comap e.inv) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← he_comp, Iso.inv_hom_id_assoc]
  rw [hiso]; exact hpull.comap e.inv

private lemma sub_C_constantCoeff_mem (p : MvPolynomial (Fin 2) ℚ) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      Ideal.span {MvPolynomial.X (0 : Fin 2)} ⊔ Ideal.span {MvPolynomial.X (1 : Fin 2)} := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.constantCoeff_C, sub_self]; exact Submodule.zero_mem _
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]; exact Submodule.add_mem _ hf hg
  | mul_X f j _ =>
    rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero]
    refine Ideal.mul_mem_left _ f ?_
    fin_cases j
    · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    · exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private lemma ker_constantCoeff_fin2 :
    RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) =
      Ideal.span {MvPolynomial.X (0 : Fin 2)} ⊔ Ideal.span {MvPolynomial.X (1 : Fin 2)} := by
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · rw [RingHom.mem_ker] at hp
    have hmem := sub_C_constantCoeff_mem p
    rwa [hp, map_zero, sub_zero] at hmem
  · rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker, RingHom.mem_ker]
    exact ⟨MvPolynomial.constantCoeff_X (R := ℚ) (0 : Fin 2),
      MvPolynomial.constantCoeff_X (R := ℚ) (1 : Fin 2)⟩

private lemma isClosedImmersion_spec_constantCoeff :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ))) :=
  IsClosedImmersion.spec_of_surjective _ fun q ↦
    ⟨MvPolynomial.C q, MvPolynomial.constantCoeff_C (Fin 2) q⟩

private lemma ker_spec_constantCoeff :
    (Spec.map (CommRingCat.ofHom
      (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ))).ker =
      affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1 := by
  rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, ker_constantCoeff_fin2, Ideal.map_sup,
    ofIdealTop_sup_eq, affinePlaneRatAxis_def, affinePlaneRatAxis_def]

/-- On $\mathbb{A}^2_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X_0, X_1]$, the scheme-theoretic
intersection $Z_0 \cap Z_1 = V(X_0, X_1)$ of the two coordinate axes is canonically isomorphic to
$\mathrm{Spec}(\mathbb{Q})$. -/
@[no_expose] noncomputable def subschemeSupAffinePlaneRatAxisIsoSpec :
    (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).subscheme ≅ Spec (.of ℚ) :=
  let f := Spec.map (CommRingCat.ofHom
    (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ))
  have := isClosedImmersion_spec_constantCoeff
  { hom := IsClosedImmersion.lift f (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).subschemeι
      (by rw [ker_spec_constantCoeff, Scheme.IdealSheafData.ker_subschemeι])
    inv := IsClosedImmersion.lift (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).subschemeι f
      (by rw [Scheme.IdealSheafData.ker_subschemeι, ker_spec_constantCoeff])
    hom_inv_id := by
      rw [← cancel_mono (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).subschemeι, Category.assoc,
        IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono f, Category.assoc, IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac,
        Category.id_comp] }

/-- Compatibility of `subschemeSupAffinePlaneRatAxisIsoSpec.hom` with the origin closed immersion
`Spec (.of ℚ) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ))`. -/
@[reassoc (attr := simp), grind =]
theorem subschemeSupAffinePlaneRatAxisIsoSpec_hom_specMap :
    subschemeSupAffinePlaneRatAxisIsoSpec.hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ)) =
      (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).subschemeι := by
  have := isClosedImmersion_spec_constantCoeff
  exact IsClosedImmersion.lift_fac _ _ _

/-- On $\mathbb{A}^2_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X_0, X_1]$, the scheme-theoretic
intersection `(affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).subscheme` of the two coordinate axes is
nonempty (supported at the rational origin). -/
theorem nonempty_subscheme_sup_affinePlaneRatAxis :
    Nonempty (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).subscheme :=
  ⟨subschemeSupAffinePlaneRatAxisIsoSpec.inv ⟨⊥, Ideal.isPrime_bot⟩⟩

/-- On the blowup of $\mathbb{A}^2_{\mathbb{Q}}$ along the origin ideal `(X_0, X_1)`, the strict
transform of the $i$-th coordinate axis $V(X_i)$ is isomorphic to $\mathrm{Spec}\,\mathbb{Q}[X]$. -/
theorem nonempty_iso_strictTransformSubscheme_affinePlaneRatAxis (i : Fin 2) :
    Nonempty ((affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).strictTransformSubscheme
        (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).blowupToBase (affinePlaneRatAxis i) ≅
      Spec (.of ℚ[X])) := by
  have := isClosedImmersion_spec_evalAxisHom i
  let eSub : Spec (.of ℚ[X]) ≅ (affinePlaneRatAxis i).subscheme :=
    { hom := IsClosedImmersion.lift (affinePlaneRatAxis i).subschemeι
        (Spec.map (CommRingCat.ofHom (evalAxisHom i)))
        (by rw [Scheme.IdealSheafData.ker_subschemeι, ker_spec_evalAxisHom])
      inv := IsClosedImmersion.lift (Spec.map (CommRingCat.ofHom (evalAxisHom i)))
        (affinePlaneRatAxis i).subschemeι
        (by rw [ker_spec_evalAxisHom, Scheme.IdealSheafData.ker_subschemeι])
      hom_inv_id := by
        rw [← cancel_mono (Spec.map (CommRingCat.ofHom (evalAxisHom i))), Category.assoc,
          IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono (affinePlaneRatAxis i).subschemeι, Category.assoc,
          IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp] }
  let C := affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1
  have hCart : (C.comap (affinePlaneRatAxis i).subschemeι).IsEffectiveCartier :=
    isEffectiveCartier_comap_origin_affinePlaneRatAxis i eSub (IsClosedImmersion.lift_fac _ _ _)
  have : IsIso (C.comap (affinePlaneRatAxis i).subschemeι).blowupToBase :=
    ((C.comap (affinePlaneRatAxis i).subschemeι).isIso_blowupToBase_iff).mpr hCart
  exact ⟨(C.strictTransformBlowupIso (affinePlaneRatAxis i)).trans
    ((asIso (C.comap (affinePlaneRatAxis i).subschemeι).blowupToBase).trans eSub.symm)⟩

/-- On the blowup of $\mathbb{A}^2_{\mathbb{Q}}$ at the origin, the strict transform closed
subscheme of each coordinate axis $V(X_i)$ is a nontrivial scheme. -/
theorem nontrivial_strictTransformSubscheme_affinePlaneRatAxis (i : Fin 2) :
    Nontrivial ((affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).strictTransformSubscheme
      (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).blowupToBase (affinePlaneRatAxis i)) := by
  obtain ⟨iso⟩ := nonempty_iso_strictTransformSubscheme_affinePlaneRatAxis i
  let e := iso.symm
  obtain ⟨p, q, hpq⟩ := Scheme.IdealSheafData.nontrivial_Spec_polynomial_rat
  refine ⟨e.hom p, e.hom q, fun h ↦ hpq ?_⟩
  have hp : (e.hom ≫ e.inv) p = p := by rw [e.hom_inv_id]; rfl
  have hq : (e.hom ≫ e.inv) q = q := by rw [e.hom_inv_id]; rfl
  exact hp.symm.trans ((congrArg e.inv h).trans hq)

/-- On the blowup of $\mathbb{A}^2_{\mathbb{Q}}$ at the origin, the strict transform closed
subscheme of each coordinate axis $V(X_i)$ is nonempty. -/
theorem nonempty_strictTransformSubscheme_affinePlaneRatAxis (i : Fin 2) :
    Nonempty ((affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).strictTransformSubscheme
      (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).blowupToBase (affinePlaneRatAxis i)) := by
  have := nontrivial_strictTransformSubscheme_affinePlaneRatAxis i; infer_instance

/-- On the blowup of $\mathbb{A}^2_{\mathbb{Q}}$ at the origin `(X_0, X_1)`, the strict transforms
of the two coordinate axes have empty scheme-theoretic intersection. -/
theorem isEmpty_subscheme_sup_strictTransformAlong_affinePlaneRatAxis :
    IsEmpty (((affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).strictTransformAlong
        (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).blowupToBase (affinePlaneRatAxis 0) ⊔
      (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).strictTransformAlong
        (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).blowupToBase
        (affinePlaneRatAxis 1)).subscheme) :=
  inferInstance

/-- On the blowup of $\mathbb{A}^2_{\mathbb{Q}}$ at the origin `(X_0, X_1)`, the strict transform of
the union $V(X_0 X_1) = V((X_0) \cap (X_1))$ of the two coordinate axes is isomorphic to the
coproduct $\mathbb{A}^1_{\mathbb{Q}} \amalg \mathbb{A}^1_{\mathbb{Q}}$. -/
theorem nonempty_iso_coprod_strictTransformSubscheme_inf_affinePlaneRatAxis :
    Nonempty (Spec (.of ℚ[X]) ⨿ Spec (.of ℚ[X]) ≅
      (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).strictTransformSubscheme
        (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).blowupToBase
        (affinePlaneRatAxis 0 ⊓ affinePlaneRatAxis 1)) := by
  obtain ⟨e₀⟩ := nonempty_iso_strictTransformSubscheme_affinePlaneRatAxis 0
  obtain ⟨e₁⟩ := nonempty_iso_strictTransformSubscheme_affinePlaneRatAxis 1
  exact ⟨(coprod.mapIso e₀.symm e₁.symm).trans
    (Scheme.IdealSheafData.strictTransformSubschemeInfIsoCoprod
      (affinePlaneRatAxis 0) (affinePlaneRatAxis 1)
      (affinePlaneRatAxis 0 ⊔ affinePlaneRatAxis 1).blowupToBase)⟩

end AffinePlaneWitnesses

end AlgebraicGeometry
