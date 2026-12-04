module

public import PaperLib.AlgebraicGeometry.Compactification.Boundary
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Boundary Blow-Up Refinements and Cartier Divisorialization of the Boundary

For a compactification $C = (\overline{X}, j, p)$ of a scheme morphism $f : X \to S$ and a
boundary-supported quasi-coherent ideal sheaf $\mathcal{I}$ on $\overline{X}$ that is finitely
generated on every affine open, blowing up $\overline{X}$ along $\mathcal{I}$ produces a refined
compactification $C_{\mathcal{I}}$ of $f$ preserving schematic density whose pulled-back
exceptional ideal sheaf $\pi_{\mathcal{I}}^*\mathcal{I}$ is an effective Cartier divisor
supported in $\partial C_{\mathcal{I}}$. When $\overline{X}$ is locally Noetherian (for
instance whenever $S$ is locally Noetherian), blowing up $\mathcal{I}_{\partial C}$
divisorializes the boundary so that $\partial C_{\mathcal{I}_{\partial C}} =
\mathrm{V}(\pi_{\mathcal{I}_{\partial C}}^*\mathcal{I}_{\partial C})$.

## Main declarations

* `TauCeti.Compactification.blowupAtBoundaryJ`, `TauCeti.Compactification.eq_blowupAtBoundaryJ`:
  unique quasi-compact open immersion lift $j_{\mathcal{I}} : X \hookrightarrow
  \mathrm{Bl}_{\mathcal{I}}(\overline{X})$ over $j(X)$.
* `TauCeti.Compactification.blowupAtBoundary`, `TauCeti.Compactification.blowupAtBoundaryToSelf`,
  `TauCeti.Compactification.isEffectiveCartier_comap_blowupAtBoundaryToSelf`,
  `TauCeti.Compactification.isBoundarySupported_comap_blowupToBase`,
  `TauCeti.Compactification.isSchemeTheoreticallyDominant_blowupAtBoundary`: refined
  compactification $C_{\mathcal{I}} \to C$, effective Cartier exceptional divisor, and
  schematic density preservation.
* `TauCeti.Compactification.divisorializeBoundary`,
  `TauCeti.Compactification.divisorializeBoundaryToSelf`,
  `TauCeti.Compactification.coe_boundaryCloseds_divisorializeBoundary`,
  `TauCeti.Compactification.boundaryCloseds_divisorializeBoundary`: Noetherian Cartier
  divisorialization of $\partial C$.
* `TauCeti.DenseCompactification.blowupAtBoundary`,
  `TauCeti.DenseCompactification.blowupAtBoundaryToSelf`,
  `TauCeti.DenseCompactification.divisorializeBoundary`,
  `TauCeti.DenseCompactification.divisorializeBoundaryToSelf`,
  `TauCeti.DenseCompactification.nontrivial_divisorializeBoundary_projectiveLine`: schematically
  dense boundary blow-ups, divisorializations, and a nontrivial witness on
  $\mathbb{A}^1_K \hookrightarrow \mathbb{P}^1_K$.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti

/-! ### 4. Boundary blow-up refinements and Cartier divisorialization -/

namespace Compactification

section BoundaryBlowup

variable {X S : Scheme.{u}} {f : X ⟶ S} (C : Compactification f)

/-- Given a boundary-supported ideal sheaf $\mathcal{I}$ on $\overline{X}$, the blow-up
$\pi_{\mathcal{I}} : \mathrm{Bl}_{\mathcal{I}}(\overline{X}) \to \overline{X}$ restricts to an
isomorphism over $j(X)$, inducing a canonical open immersion lift $j_{\mathcal{I}} :
X \hookrightarrow \mathrm{Bl}_{\mathcal{I}}(\overline{X})$ with
$\pi_{\mathcal{I}} \circ j_{\mathcal{I}} = j$. -/
noncomputable def blowupAtBoundaryJ (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I) :
    X ⟶ I.blowup :=
  have : IsIso (I.blowupToBase ∣_ C.j.opensRange) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support (C.isBoundarySupported_iff_disjoint.mp hI)
  (IsOpenImmersion.isoOfRangeEq C.j C.j.opensRange.ι (by simp)).hom ≫
    inv (I.blowupToBase ∣_ C.j.opensRange) ≫ (I.blowupToBase ⁻¹ᵁ C.j.opensRange).ι

/-- The canonical lift $j_{\mathcal{I}} : X \to \mathrm{Bl}_{\mathcal{I}}(\overline{X})$ is an open
immersion. -/
instance isOpenImmersion_blowupAtBoundaryJ (I : C.Xbar.IdealSheafData)
    (hI : C.IsBoundarySupported I) : IsOpenImmersion (C.blowupAtBoundaryJ I hI) := by
  dsimp only [blowupAtBoundaryJ]
  have : IsIso (I.blowupToBase ∣_ C.j.opensRange) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support (C.isBoundarySupported_iff_disjoint.mp hI)
  infer_instance

/-- The canonical open immersion lift $j_{\mathcal{I}}$ is quasi-compact. -/
instance quasiCompact_blowupAtBoundaryJ (I : C.Xbar.IdealSheafData)
    (hI : C.IsBoundarySupported I) : QuasiCompact (C.blowupAtBoundaryJ I hI) := by
  dsimp only [blowupAtBoundaryJ]
  have : IsIso (I.blowupToBase ∣_ C.j.opensRange) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support (C.isBoundarySupported_iff_disjoint.mp hI)
  have hqcU : QuasiCompact C.j.opensRange.ι := by
    rw [← IsOpenImmersion.isoOfRangeEq_inv_fac C.j C.j.opensRange.ι (by simp)]; infer_instance
  have hqcW : QuasiCompact (I.blowupToBase ⁻¹ᵁ C.j.opensRange).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact)
      (isPullback_morphismRestrict I.blowupToBase C.j.opensRange) hqcU
  infer_instance

/-- Postcomposing the open immersion lift $j_{\mathcal{I}}$ with the blow-up projection
$\pi_{\mathcal{I}}$ recovers the original open immersion $j$. -/
@[reassoc (attr := simp)]
theorem blowupAtBoundaryJ_blowupToBase (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I) :
    C.blowupAtBoundaryJ I hI ≫ I.blowupToBase = C.j := by
  dsimp only [blowupAtBoundaryJ]
  have : IsIso (I.blowupToBase ∣_ C.j.opensRange) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support (C.isBoundarySupported_iff_disjoint.mp hI)
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac]

/-- Set-theoretically, the image of $j_{\mathcal{I}}$ is the preimage $\pi_{\mathcal{I}}^{-1}(j(X))$
in $\mathrm{Bl}_{\mathcal{I}}(\overline{X})$. -/
@[simp] theorem range_blowupAtBoundaryJ (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I) :
    Set.range (C.blowupAtBoundaryJ I hI) = I.blowupToBase ⁻¹' Set.range C.j := by
  have : IsIso (I.blowupToBase ∣_ C.j.opensRange) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support (C.isBoundarySupported_iff_disjoint.mp hI)
  let iso : X ≅ (I.blowupToBase ⁻¹ᵁ C.j.opensRange).toScheme :=
    IsOpenImmersion.isoOfRangeEq C.j C.j.opensRange.ι (by simp) ≪≫
      (asIso (I.blowupToBase ∣_ C.j.opensRange)).symm
  have hfac : C.blowupAtBoundaryJ I hI = iso.hom ≫ (I.blowupToBase ⁻¹ᵁ C.j.opensRange).ι := by
    simp [blowupAtBoundaryJ, iso]
  have hsurj : Function.Surjective iso.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map iso.hom)).2
  rw [hfac, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ,
    Scheme.Opens.range_ι]
  rfl

/-- The open range of $j_{\mathcal{I}}$ is the preimage open subscheme
$\pi_{\mathcal{I}}^{-1}(j(X))$ in $\mathrm{Bl}_{\mathcal{I}}(\overline{X})$. -/
@[simp]
theorem opensRange_blowupAtBoundaryJ (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I) :
    (C.blowupAtBoundaryJ I hI).opensRange = I.blowupToBase ⁻¹ᵁ C.j.opensRange :=
  SetLike.coe_injective (C.range_blowupAtBoundaryJ I hI)

/-- Any morphism $g : X \to \mathrm{Bl}_{\mathcal{I}}(\overline{X})$ satisfying
$\pi_{\mathcal{I}} \circ g = j$ coincides with $j_{\mathcal{I}}$. -/
theorem eq_blowupAtBoundaryJ {I : C.Xbar.IdealSheafData} (hI : C.IsBoundarySupported I)
    {g : X ⟶ I.blowup} (hg : g ≫ I.blowupToBase = C.j) :
    g = C.blowupAtBoundaryJ I hI := by
  have : IsIso (I.blowupToBase ∣_ C.j.opensRange) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support (C.isBoundarySupported_iff_disjoint.mp hI)
  let W := I.blowupToBase ⁻¹ᵁ C.j.opensRange
  have hgrange : Set.range g ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩; change (g ≫ I.blowupToBase) x ∈ C.j.opensRange; rw [hg]; exact ⟨x, rfl⟩
  have hcrange : Set.range (C.blowupAtBoundaryJ I hI) ⊆ Set.range W.ι := by
    rw [range_blowupAtBoundaryJ, Scheme.Opens.range_ι]; rfl
  rw [← IsOpenImmersion.lift_fac W.ι g hgrange,
    ← IsOpenImmersion.lift_fac W.ι (C.blowupAtBoundaryJ I hI) hcrange]
  congr 1
  rw [← cancel_mono (I.blowupToBase ∣_ C.j.opensRange), ← cancel_mono C.j.opensRange.ι,
    Category.assoc, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc,
    IsOpenImmersion.lift_fac_assoc, hg, blowupAtBoundaryJ_blowupToBase]

/-- Blowing up a boundary-supported ideal sheaf preserves scheme-theoretic dominance of the open
interior. -/
instance isSchemeTheoreticallyDominant_blowupAtBoundaryJ [IsSchemeTheoreticallyDominant C.j]
    (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I) :
    IsSchemeTheoreticallyDominant (C.blowupAtBoundaryJ I hI) := by
  let V : C.Xbar.Opens := I.support.compl
  have hle : Set.range C.j ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]; exact (C.isBoundarySupported_iff_disjoint.mp hI).subset_compl_right
  let jV : X ⟶ V.toScheme := IsOpenImmersion.lift V.ι C.j hle
  have hjV : jV ≫ V.ι = C.j := IsOpenImmersion.lift_fac V.ι C.j hle
  let c : PullbackCone C.j V.ι := PullbackCone.mk (𝟙 X) jV (by rw [Category.id_comp, hjV])
  have hpb : IsPullback (𝟙 X) jV C.j V.ι :=
    IsPullback.of_isLimit (c := c) <| PullbackCone.IsLimit.mk c.condition
      (fun s ↦ s.fst) (fun s ↦ Category.comp_id s.fst)
      (fun s ↦ (cancel_mono V.ι).mp
        ((Category.assoc s.fst jV V.ι).trans ((congrArg (s.fst ≫ ·) hjV).trans s.condition)))
      (fun s m hm _ ↦ by simpa [c] using hm)
  have : IsSchemeTheoreticallyDominant jV := IsSchemeTheoreticallyDominant.of_isPullback hpb
  have : IsIso (I.blowupToBase ∣_ V) := I.isIso_blowupToBase_restrict_compl_support
  have hcompl : (I.comap I.blowupToBase).support.compl = I.blowupToBase ⁻¹ᵁ V :=
    I.compl_support_comap I.blowupToBase
  have : IsSchemeTheoreticallyDominant (I.blowupToBase ⁻¹ᵁ V).ι := by
    have h := I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
    rwa [hcompl] at h
  let g : X ⟶ I.blowup := jV ≫ inv (I.blowupToBase ∣_ V) ≫ (I.blowupToBase ⁻¹ᵁ V).ι
  have hg : g ≫ I.blowupToBase = C.j := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hjV]
  rw [← C.eq_blowupAtBoundaryJ hI hg]; infer_instance

/-- For a boundary-supported ideal sheaf $\mathcal{I}$ on $\overline{X}$ that is finitely generated
on every affine open, blowing up $\overline{X}$ along $\mathcal{I}$ defines a refined
compactification $C_{\mathcal{I}}$ of $f$. -/
@[expose, instance_reducible]
noncomputable def blowupAtBoundary (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I)
    (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) : Compactification f :=
  have := I.isProper_blowupToBase hfg
  ofHom (C.blowupAtBoundaryJ I hI) (I.blowupToBase ≫ C.p)
    (by rw [blowupAtBoundaryJ_blowupToBase_assoc, C.obj.ι_π])

/-- The ambient scheme of `C.blowupAtBoundary I hI hfg` is the blow-up
$\mathrm{Bl}_{\mathcal{I}}(\overline{X})$. -/
@[simp] theorem blowupAtBoundary_Xbar (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I)
    (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    (C.blowupAtBoundary I hI hfg).Xbar = I.blowup := rfl

/-- The open immersion of `C.blowupAtBoundary I hI hfg` is the lift $j_{\mathcal{I}}$. -/
@[simp] theorem blowupAtBoundary_j (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I)
    (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    (C.blowupAtBoundary I hI hfg).j = C.blowupAtBoundaryJ I hI := rfl

/-- The structure morphism of `C.blowupAtBoundary I hI hfg` is $p \circ \pi_{\mathcal{I}}$. -/
@[simp] theorem blowupAtBoundary_p (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I)
    (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    (C.blowupAtBoundary I hI hfg).p = I.blowupToBase ≫ C.p := rfl

/-- The boundary closed subset of $C_{\mathcal{I}}$ is $\pi_{\mathcal{I}}^{-1}(\partial C)$. -/
theorem coe_boundaryCloseds_blowupAtBoundary (I : C.Xbar.IdealSheafData)
    (hI : C.IsBoundarySupported I) (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    ((C.blowupAtBoundary I hI hfg).boundaryCloseds : Set I.blowup) =
      I.blowupToBase ⁻¹' (C.boundaryCloseds : Set C.Xbar) := by
  rw [coe_boundaryCloseds, blowupAtBoundary_j, range_blowupAtBoundaryJ, ← Set.preimage_compl,
    coe_boundaryCloseds]

/-- The blow-up projection $\pi_{\mathcal{I}}$ as a morphism of compactifications
$C_{\mathcal{I}} \to C$. -/
noncomputable def blowupAtBoundaryToSelf (I : C.Xbar.IdealSheafData)
    (hI : C.IsBoundarySupported I) (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    C.blowupAtBoundary I hI hfg ⟶ C :=
  ObjectProperty.homMk
    { h := I.blowupToBase, ι_h := C.blowupAtBoundaryJ_blowupToBase I hI, h_π := rfl }

/-- The underlying ambient scheme morphism of `C.blowupAtBoundaryToSelf I hI hfg` is the blow-up
projection $\pi_{\mathcal{I}}$. -/
@[simp]
theorem blowupAtBoundaryToSelf_hom_h (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I)
    (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    (C.blowupAtBoundaryToSelf I hI hfg).hom.h = I.blowupToBase := by rfl

/-- The pulled-back ideal sheaf $\pi_{\mathcal{I}}^*\mathcal{I}$ along `blowupAtBoundaryToSelf` is
an effective Cartier divisor on $\mathrm{Bl}_{\mathcal{I}}(\overline{X})$. -/
theorem isEffectiveCartier_comap_blowupAtBoundaryToSelf (I : C.Xbar.IdealSheafData)
    (hI : C.IsBoundarySupported I) (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    (I.comap (C.blowupAtBoundaryToSelf I hI hfg).hom.h).IsEffectiveCartier := by
  rw [blowupAtBoundaryToSelf_hom_h]; exact I.isEffectiveCartier_comap_blowupToBase

/-- The pulled-back exceptional ideal sheaf $\pi_{\mathcal{I}}^*\mathcal{I}$ is boundary-supported
on $C_{\mathcal{I}}$. -/
theorem isBoundarySupported_comap_blowupToBase (I : C.Xbar.IdealSheafData)
    (hI : C.IsBoundarySupported I) (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    (C.blowupAtBoundary I hI hfg).IsBoundarySupported (I.comap I.blowupToBase) := by
  rw [isBoundarySupported_iff_comap_eq_top, blowupAtBoundary_j, ← Scheme.IdealSheafData.comap_comp,
    blowupAtBoundaryJ_blowupToBase]
  exact C.isBoundarySupported_iff_comap_eq_top.mp hI

/-- If $C$ has schematically dense interior, then $C_{\mathcal{I}}$ also has schematically dense
interior. -/
instance isSchemeTheoreticallyDominant_blowupAtBoundary [IsSchemeTheoreticallyDominant C.j]
    (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I)
    (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    IsSchemeTheoreticallyDominant (C.blowupAtBoundary I hI hfg).j :=
  C.isSchemeTheoreticallyDominant_blowupAtBoundaryJ I hI

end BoundaryBlowup

section Divisorialization

variable {X S : Scheme.{u}} {f : X ⟶ S} (C : Compactification f)

/-- Over a locally Noetherian base scheme $S$, the ambient scheme $\overline{X}$ of any
compactification $C$ of $f : X \to S$ is locally Noetherian. -/
instance isLocallyNoetherian_Xbar [IsLocallyNoetherian S] : IsLocallyNoetherian C.Xbar :=
  LocallyOfFiniteType.isLocallyNoetherian C.p

/-- On a locally Noetherian ambient scheme $\overline{X}$, every quasi-coherent ideal sheaf is
finitely generated on every affine open. -/
theorem fg_ideal_of_isLocallyNoetherian [IsLocallyNoetherian C.Xbar] (I : C.Xbar.IdealSheafData)
    (U : C.Xbar.affineOpens) : (I.ideal U).FG := by
  have := IsLocallyNoetherian.component_noetherian U
  exact IsNoetherian.noetherian (I.ideal U)

/-- On a locally Noetherian ambient scheme $\overline{X}$, blowing up $\mathcal{I}_{\partial C}$
produces a refined compactification `C.divisorializeBoundary` whose boundary is the support of an
effective Cartier divisor. -/
@[expose, instance_reducible]
noncomputable def divisorializeBoundary [IsLocallyNoetherian C.Xbar] : Compactification f :=
  C.blowupAtBoundary C.boundaryIdealSheaf C.isBoundarySupported_boundaryIdealSheaf
    (C.fg_ideal_of_isLocallyNoetherian C.boundaryIdealSheaf)

/-- Definitional unfolding of `C.divisorializeBoundary` as the boundary blow-up along
$\mathcal{I}_{\partial C}$. -/
theorem divisorializeBoundary_def [IsLocallyNoetherian C.Xbar] :
    C.divisorializeBoundary =
      C.blowupAtBoundary C.boundaryIdealSheaf C.isBoundarySupported_boundaryIdealSheaf
        (C.fg_ideal_of_isLocallyNoetherian C.boundaryIdealSheaf) := rfl

/-- The ambient scheme of `C.divisorializeBoundary` is the blow-up
$\mathrm{Bl}_{\mathcal{I}_{\partial C}}(\overline{X})$. -/
@[simp] theorem divisorializeBoundary_Xbar [IsLocallyNoetherian C.Xbar] :
    C.divisorializeBoundary.Xbar = C.boundaryIdealSheaf.blowup := rfl

/-- The open immersion of `C.divisorializeBoundary` is the lift $j_{\mathcal{I}_{\partial C}}$. -/
@[simp] theorem divisorializeBoundary_j [IsLocallyNoetherian C.Xbar] :
    C.divisorializeBoundary.j =
      C.blowupAtBoundaryJ C.boundaryIdealSheaf C.isBoundarySupported_boundaryIdealSheaf := rfl

/-- The structure morphism of `C.divisorializeBoundary` is
$p \circ \pi_{\mathcal{I}_{\partial C}}$. -/
@[simp] theorem divisorializeBoundary_p [IsLocallyNoetherian C.Xbar] :
    C.divisorializeBoundary.p = C.boundaryIdealSheaf.blowupToBase ≫ C.p := rfl

/-- The refinement morphism `C.divisorializeBoundary ⟶ C` given by blowing up
$\mathcal{I}_{\partial C}$. -/
noncomputable def divisorializeBoundaryToSelf [IsLocallyNoetherian C.Xbar] :
    C.divisorializeBoundary ⟶ C :=
  C.blowupAtBoundaryToSelf C.boundaryIdealSheaf C.isBoundarySupported_boundaryIdealSheaf
    (C.fg_ideal_of_isLocallyNoetherian C.boundaryIdealSheaf)

/-- The underlying ambient scheme morphism of `C.divisorializeBoundaryToSelf` is the blow-up
projection $\pi_{\mathcal{I}_{\partial C}}$. -/
@[simp] theorem divisorializeBoundaryToSelf_hom_h [IsLocallyNoetherian C.Xbar] :
    C.divisorializeBoundaryToSelf.hom.h = C.boundaryIdealSheaf.blowupToBase := by rfl

/-- Divisorializing the boundary preserves scheme-theoretic dominance of the open interior. -/
instance isSchemeTheoreticallyDominant_divisorializeBoundary [IsLocallyNoetherian C.Xbar]
    [IsSchemeTheoreticallyDominant C.j] :
    IsSchemeTheoreticallyDominant C.divisorializeBoundary.j :=
  C.isSchemeTheoreticallyDominant_blowupAtBoundary C.boundaryIdealSheaf
    C.isBoundarySupported_boundaryIdealSheaf
    (C.fg_ideal_of_isLocallyNoetherian C.boundaryIdealSheaf)

/-- The pulled-back boundary ideal sheaf on `C.divisorializeBoundary` is an effective Cartier
divisor. -/
theorem isEffectiveCartier_comap_divisorializeBoundaryToSelf [IsLocallyNoetherian C.Xbar] :
    (C.boundaryIdealSheaf.comap C.divisorializeBoundaryToSelf.hom.h).IsEffectiveCartier := by
  rw [divisorializeBoundaryToSelf_hom_h]
  exact C.boundaryIdealSheaf.isEffectiveCartier_comap_blowupToBase

/-- Set-theoretically, the boundary of `C.divisorializeBoundary` coincides with the support of the
pulled-back effective Cartier exceptional divisor
$\pi_{\mathcal{I}_{\partial C}}^*\mathcal{I}_{\partial C}$. -/
theorem coe_boundaryCloseds_divisorializeBoundary [IsLocallyNoetherian C.Xbar] :
    (C.divisorializeBoundary.boundaryCloseds : Set C.boundaryIdealSheaf.blowup) =
      ((C.boundaryIdealSheaf.comap C.boundaryIdealSheaf.blowupToBase).support :
        Set C.boundaryIdealSheaf.blowup) := by
  change ((C.blowupAtBoundary C.boundaryIdealSheaf C.isBoundarySupported_boundaryIdealSheaf
      (C.fg_ideal_of_isLocallyNoetherian C.boundaryIdealSheaf)).boundaryCloseds :
        Set C.boundaryIdealSheaf.blowup) = _
  rw [coe_boundaryCloseds_blowupAtBoundary, Scheme.IdealSheafData.support_comap,
    Closeds.coe_preimage, support_boundaryIdealSheaf]

/-- On `C.divisorializeBoundary`, the boundary closed subset equals the closed support of the
pulled-back effective Cartier exceptional divisor
$\pi_{\mathcal{I}_{\partial C}}^*\mathcal{I}_{\partial C}$. -/
theorem boundaryCloseds_divisorializeBoundary [IsLocallyNoetherian C.Xbar] :
    C.divisorializeBoundary.boundaryCloseds =
      (C.boundaryIdealSheaf.comap C.boundaryIdealSheaf.blowupToBase).support :=
  SetLike.coe_injective C.coe_boundaryCloseds_divisorializeBoundary

end Divisorialization

end Compactification

namespace DenseCompactification

section BoundaryBlowup

variable {X S : Scheme.{u}} {f : X ⟶ S} (D : DenseCompactification f)

/-- Blowing up a finite-type boundary-supported ideal sheaf on a schematically dense
compactification $D$ produces a schematically dense compactification refining $D$. -/
@[expose, instance_reducible] noncomputable def blowupAtBoundary (I : D.obj.Xbar.IdealSheafData)
    (hI : D.obj.IsBoundarySupported I) (hfg : ∀ U : D.obj.Xbar.affineOpens, (I.ideal U).FG) :
    DenseCompactification f :=
  ⟨D.obj.blowupAtBoundary I hI hfg, (denseCompactificationProperty_iff f _).mpr
    (D.obj.isSchemeTheoreticallyDominant_blowupAtBoundary I hI hfg)⟩

/-- The underlying compactification of `D.blowupAtBoundary I hI hfg` is
`D.obj.blowupAtBoundary I hI hfg`. -/
@[simp] theorem blowupAtBoundary_obj (I : D.obj.Xbar.IdealSheafData)
    (hI : D.obj.IsBoundarySupported I) (hfg : ∀ U : D.obj.Xbar.affineOpens, (I.ideal U).FG) :
    (D.blowupAtBoundary I hI hfg).obj = D.obj.blowupAtBoundary I hI hfg := rfl

/-- The refinement morphism `D.blowupAtBoundary I hI hfg ⟶ D` in `DenseCompactification f`. -/
noncomputable def blowupAtBoundaryToSelf (I : D.obj.Xbar.IdealSheafData)
    (hI : D.obj.IsBoundarySupported I) (hfg : ∀ U : D.obj.Xbar.affineOpens, (I.ideal U).FG) :
    D.blowupAtBoundary I hI hfg ⟶ D :=
  ObjectProperty.homMk (D.obj.blowupAtBoundaryToSelf I hI hfg)

/-- The underlying compactification morphism of `D.blowupAtBoundaryToSelf I hI hfg` is
`D.obj.blowupAtBoundaryToSelf I hI hfg`. -/
@[simp] theorem blowupAtBoundaryToSelf_hom (I : D.obj.Xbar.IdealSheafData)
    (hI : D.obj.IsBoundarySupported I) (hfg : ∀ U : D.obj.Xbar.affineOpens, (I.ideal U).FG) :
    (D.blowupAtBoundaryToSelf I hI hfg).hom = D.obj.blowupAtBoundaryToSelf I hI hfg := by rfl

/-- Divisorializing the boundary of a schematically dense compactification $D$ with locally
Noetherian ambient scheme produces a schematically dense compactification whose boundary is the
support of an effective Cartier divisor. -/
@[expose, instance_reducible]
noncomputable def divisorializeBoundary [IsLocallyNoetherian D.obj.Xbar] :
    DenseCompactification f :=
  ⟨D.obj.divisorializeBoundary, (denseCompactificationProperty_iff f _).mpr
    D.obj.isSchemeTheoreticallyDominant_divisorializeBoundary⟩

/-- The underlying compactification of `D.divisorializeBoundary` is
`D.obj.divisorializeBoundary`. -/
@[simp] theorem divisorializeBoundary_obj [IsLocallyNoetherian D.obj.Xbar] :
    D.divisorializeBoundary.obj = D.obj.divisorializeBoundary := rfl

/-- The refinement morphism `D.divisorializeBoundary ⟶ D` in `DenseCompactification f`. -/
noncomputable def divisorializeBoundaryToSelf [IsLocallyNoetherian D.obj.Xbar] :
    D.divisorializeBoundary ⟶ D :=
  ObjectProperty.homMk D.obj.divisorializeBoundaryToSelf

/-- The underlying compactification morphism of `D.divisorializeBoundaryToSelf` is
`D.obj.divisorializeBoundaryToSelf`. -/
@[simp] theorem divisorializeBoundaryToSelf_hom [IsLocallyNoetherian D.obj.Xbar] :
    D.divisorializeBoundaryToSelf.hom = D.obj.divisorializeBoundaryToSelf := by rfl

end BoundaryBlowup

section Witnesses

open AlgebraicGeometry
open scoped TauCeti.Compactification

/-- Non-vacuity witness on $\mathbb{A}^1_K \hookrightarrow \mathbb{P}^1_K$: over any field $K$,
divisorializing the boundary of `projectiveLine.denseCompactification K` yields a schematically
dense compactification with nontrivial ambient scheme whose pulled-back boundary ideal sheaf is a
boundary-supported effective Cartier divisor cutting out the boundary. -/
theorem nontrivial_divisorializeBoundary_projectiveLine (K : Type u) [Field K] :
    let D := projectiveLine.denseCompactification K
    let E := D.obj.boundaryIdealSheaf.comap D.divisorializeBoundaryToSelf.hom.hom.h
    Nontrivial D.divisorializeBoundary.obj.Xbar ∧
      E.IsEffectiveCartier ∧
      D.divisorializeBoundary.obj.IsBoundarySupported E ∧
      D.divisorializeBoundary.obj.boundaryCloseds = E.support := by
  let D := projectiveLine.denseCompactification K
  have hsurj : Function.Surjective D.divisorializeBoundaryToSelf.hom.hom.h :=
    Compactification.surjective_hom_h D.divisorializeBoundaryToSelf.hom
  have : Nontrivial D.obj.Xbar := Compactification.instNontrivialXbarProjectiveLine K
  have hnt : Nontrivial D.divisorializeBoundary.obj.Xbar := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne D.obj.Xbar
    obtain ⟨x', rfl⟩ := hsurj x
    obtain ⟨y', rfl⟩ := hsurj y
    exact ⟨⟨x', y', fun h ↦ hxy (congrArg D.divisorializeBoundaryToSelf.hom.hom.h h)⟩⟩
  have hbd : D.divisorializeBoundary.obj.boundaryCloseds =
      (D.obj.boundaryIdealSheaf.comap D.divisorializeBoundaryToSelf.hom.hom.h).support :=
    D.obj.boundaryCloseds_divisorializeBoundary
  exact ⟨hnt, D.obj.isEffectiveCartier_comap_divisorializeBoundaryToSelf,
    (Compactification.isBoundarySupported_iff _).mpr hbd.symm.le, hbd⟩

end Witnesses

end DenseCompactification

end TauCeti
