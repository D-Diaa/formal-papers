module

public import PaperLib.AlgebraicGeometry.Blowup.UniversalProperty
public import PaperLib.AlgebraicGeometry.IdealSheaf.Colon

import PaperLib.AlgebraicGeometry.IdealSheaf.SubschemeLattice

/-!
# Strict Transform Ideal Sheaves, Schematic Closure, and Lattice Laws

When a closed subscheme $Z = V(\mathcal{J}) \hookrightarrow X$ meets a blowup center
$V(\mathcal{I})$, its total transform $\pi^{-1}(Z) = V(\pi^{-1}\mathcal{J} \cdot \mathcal{O}_B)$
along $\pi : B \to X$ contains exceptional components supported inside
$V(\pi^{-1}\mathcal{I} \cdot \mathcal{O}_B)$. Saturating $\pi^{-1}\mathcal{J} \cdot \mathcal{O}_B$
against all powers of $\pi^{-1}\mathcal{I} \cdot \mathcal{O}_B$ removes this exceptional torsion and
defines the strict transform ideal sheaf $\mathcal{J}^{\mathrm{st}}_{\pi, \mathcal{I}}$ and closed
subscheme $\widetilde{Z} = V(\mathcal{J}^{\mathrm{st}}_{\pi, \mathcal{I}}) \subseteq B$.

This module develops the foundations of strict transforms unconditionally over arbitrary schemes,
requiring zero Noetherian or finite-type hypotheses on the base scheme $X$ or center $\mathcal{I}$:

1. **Strict transform ideal sheaves and closed subschemes**: defines `strictTransformAlong`, closed
   subscheme `strictTransformSubscheme`, closed immersion `strictTransformSubschemeι`, total
   transform factorizations `strictTransformToTotalTransform` and `strictTransformToPullback`, and
   induced projection `strictTransformToSubscheme` over $\pi$.
2. **Schematic-closure representation, topological support, and lattice laws**: proves automatic
   finite generation of the exceptional ideal sheaf (`IsBlowupAlong.isFiniteType_comap_sheaf`),
   schematic closure (`strictTransformAlong_eq_map_comap_compl`), topological support
   (`support_strictTransformAlong`), monotonicity, center vanishing (`strictTransformAlong_self`),
   unit preservation (`strictTransformAlong_top`), and binary-union compatibility
   (`comap_inf_of_flat`, `strictTransformAlong_inf_of_flat_morphismRestrict`,
   `strictTransformAlong_inf`).

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData`: `strictTransformAlong`, `strictTransformSubscheme`,
  `strictTransformSubschemeι`, `strictTransformToTotalTransform`, `strictTransformToPullback`,
  `strictTransformToSubscheme`, `comap_inf_of_flat`, `strictTransformAlong_eq_map_comap_compl`,
  `support_strictTransformAlong`, `strictTransformAlong_inf_of_flat_morphismRestrict`,
  `strictTransformAlong_inf`.
* `AlgebraicGeometry.IsBlowupAlong`: `isFiniteType_comap_sheaf`.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### 1. Strict transform along an exceptional-divisor morphism -/

namespace Scheme.IdealSheafData

section Defs

variable {X B : Scheme.{u}}

/-- The strict transform ideal sheaf $\mathcal{J}^{\mathrm{st}}_{\pi, \mathcal{I}}$ of `J` along
`π : B ⟶ X` relative to a center `I`, defined as `(J.comap π).saturation (I.comap π)`. -/
noncomputable def strictTransformAlong (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : B.IdealSheafData :=
  (J.comap π).saturation (I.comap π)

/-- Definitional expansion of `strictTransformAlong` as a colon saturation. -/
theorem strictTransformAlong_def (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    I.strictTransformAlong π J = (J.comap π).saturation (I.comap π) := rfl

/-- Expansion of `strictTransformAlong` as the indexed supremum of iterated colon ideal sheaves. -/
theorem strictTransformAlong_eq_iSup_colon_pow (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) :
    I.strictTransformAlong π J = ⨆ n : ℕ, (J.comap π).colon (I.comap π ^ n) :=
  saturation_def (J.comap π) (I.comap π)

/-- Every iterated colon ideal sheaf `(J.comap π).colon (I.comap π ^ n)` is contained in
`I.strictTransformAlong π J`. -/
theorem colon_pow_le_strictTransformAlong (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) (n : ℕ) :
    (J.comap π).colon (I.comap π ^ n) ≤ I.strictTransformAlong π J :=
  colon_pow_le_saturation (J.comap π) (I.comap π) n

/-- The total-transform ideal sheaf `J.comap π` is contained in `I.strictTransformAlong π J`. -/
theorem comap_le_strictTransformAlong (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    J.comap π ≤ I.strictTransformAlong π J :=
  le_saturation (J.comap π) (I.comap π)

/-- By the `comap ⊣ map` adjunction, `J` is contained in `(I.strictTransformAlong π J).map π`. -/
theorem le_map_strictTransformAlong (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    J ≤ (I.strictTransformAlong π J).map π :=
  le_map_iff_comap_le.mpr (I.comap_le_strictTransformAlong π J)

/-- The strict transform closed subscheme $\widetilde{Z} = V(\mathcal{J}^{\mathrm{st}}_{\pi,
\mathcal{I}}) \subseteq B$ of $Z = V(\mathcal{J})$ along `π : B ⟶ X` relative to `I`. -/
noncomputable abbrev strictTransformSubscheme (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : Scheme.{u} :=
  (I.strictTransformAlong π J).subscheme

/-- Definitional expansion of `strictTransformSubscheme`. -/
theorem strictTransformSubscheme_def (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    I.strictTransformSubscheme π J = (I.strictTransformAlong π J).subscheme := rfl

/-- Canonical closed immersion `I.strictTransformSubscheme π J ⟶ B` into the ambient scheme `B`. -/
noncomputable def strictTransformSubschemeι (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : I.strictTransformSubscheme π J ⟶ B :=
  (I.strictTransformAlong π J).subschemeι

/-- Definitional expansion of `strictTransformSubschemeι`. -/
theorem strictTransformSubschemeι_def (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    I.strictTransformSubschemeι π J = (I.strictTransformAlong π J).subschemeι := rfl

/-- The canonical morphism `I.strictTransformSubschemeι π J` is a closed immersion. -/
instance instIsClosedImmersionStrictTransformSubschemeι (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : IsClosedImmersion (I.strictTransformSubschemeι π J) := by
  rw [strictTransformSubschemeι_def]; infer_instance

/-- The kernel ideal sheaf of `I.strictTransformSubschemeι π J` equals
`I.strictTransformAlong π J`. -/
@[simp, grind =]
theorem ker_strictTransformSubschemeι (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : (I.strictTransformSubschemeι π J).ker = I.strictTransformAlong π J :=
  (I.strictTransformAlong π J).ker_subschemeι

/-- Closed immersion factoring the strict transform $\widetilde{Z}$ through the total transform
$\pi^{-1}(Z) = V(\pi^{-1}\mathcal{J} \cdot \mathcal{O}_B)$. -/
noncomputable def strictTransformToTotalTransform (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : I.strictTransformSubscheme π J ⟶ (J.comap π).subscheme :=
  inclusion (I.comap_le_strictTransformAlong π J)

/-- Definitional expansion of `strictTransformToTotalTransform`. -/
theorem strictTransformToTotalTransform_def (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) :
    I.strictTransformToTotalTransform π J = inclusion (I.comap_le_strictTransformAlong π J) := rfl

/-- Factorization of `strictTransformSubscheme` into `(J.comap π).subscheme` is a closed
immersion. -/
instance instIsClosedImmersionStrictTransformToTotalTransform (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : IsClosedImmersion (I.strictTransformToTotalTransform π J) := by
  rw [strictTransformToTotalTransform_def]; infer_instance

/-- Composing `I.strictTransformToTotalTransform π J` with the total-transform closed immersion
`(J.comap π).subschemeι` recovers `(I.strictTransformAlong π J).subschemeι`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformToTotalTransform_subschemeι (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) :
    I.strictTransformToTotalTransform π J ≫ (J.comap π).subschemeι =
      (I.strictTransformAlong π J).subschemeι :=
  inclusion_subschemeι (I.comap_le_strictTransformAlong π J)

/-- Closed immersion factoring `I.strictTransformSubscheme π J` into `pullback π J.subschemeι`. -/
noncomputable def strictTransformToPullback (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : I.strictTransformSubscheme π J ⟶ pullback π J.subschemeι :=
  I.strictTransformToTotalTransform π J ≫ (J.comapIso π).hom

/-- Definitional expansion of `strictTransformToPullback`. -/
theorem strictTransformToPullback_def (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    I.strictTransformToPullback π J =
      I.strictTransformToTotalTransform π J ≫ (J.comapIso π).hom := rfl

/-- Factorization of `strictTransformSubscheme` into `pullback π J.subschemeι` is a closed
immersion. -/
instance instIsClosedImmersionStrictTransformToPullback (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : IsClosedImmersion (I.strictTransformToPullback π J) := by
  rw [strictTransformToPullback_def]; infer_instance

/-- Composing `I.strictTransformToPullback π J` with `pullback.fst π J.subschemeι` recovers
`(I.strictTransformAlong π J).subschemeι`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformToPullback_fst (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    I.strictTransformToPullback π J ≫ pullback.fst π J.subschemeι =
      (I.strictTransformAlong π J).subschemeι := by
  rw [strictTransformToPullback_def, Category.assoc, comapIso_hom_fst,
    strictTransformToTotalTransform_subschemeι]

/-- Canonical projection $\widetilde{Z} \to Z$ from `I.strictTransformSubscheme π J` to
`J.subscheme` covering `π : B ⟶ X`. -/
noncomputable def strictTransformToSubscheme (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) : I.strictTransformSubscheme π J ⟶ J.subscheme :=
  subschemeMap (I.strictTransformAlong π J) J π (I.le_map_strictTransformAlong π J)

/-- Definitional expansion of `strictTransformToSubscheme`. -/
theorem strictTransformToSubscheme_def (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    I.strictTransformToSubscheme π J =
      subschemeMap (I.strictTransformAlong π J) J π (I.le_map_strictTransformAlong π J) := rfl

/-- The strict transform closed immersion `(I.strictTransformAlong π J).subschemeι` commutes with
`π` and `I.strictTransformToSubscheme π J`. -/
@[reassoc (attr := simp), grind =]
theorem subschemeι_strictTransformAlong_comp (I : X.IdealSheafData) (π : B ⟶ X)
    (J : X.IdealSheafData) :
    (I.strictTransformAlong π J).subschemeι ≫ π =
      I.strictTransformToSubscheme π J ≫ J.subschemeι :=
  (subschemeMap_subschemeι (I.strictTransformAlong π J) J π
    (I.le_map_strictTransformAlong π J)).symm

/-- The strict transform closed immersion `I.strictTransformSubschemeι π J` commutes with `π` and
`I.strictTransformToSubscheme π J`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformSubschemeι_comp (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    I.strictTransformSubschemeι π J ≫ π = I.strictTransformToSubscheme π J ≫ J.subschemeι :=
  I.subschemeι_strictTransformAlong_comp π J

/-- Composing `I.strictTransformToPullback π J` with `pullback.snd π J.subschemeι` recovers
`I.strictTransformToSubscheme π J`. -/
@[reassoc (attr := simp), grind =]
theorem strictTransformToPullback_snd (I : X.IdealSheafData) (π : B ⟶ X) (J : X.IdealSheafData) :
    I.strictTransformToPullback π J ≫ pullback.snd π J.subschemeι =
      I.strictTransformToSubscheme π J := by
  rw [← cancel_mono J.subschemeι, Category.assoc, ← pullback.condition,
    strictTransformToPullback_fst_assoc, subschemeι_strictTransformAlong_comp]

end Defs

end Scheme.IdealSheafData

/-! ### 2. Schematic-closure representation, topological support, and lattice compatibility -/

namespace IsBlowupAlong

/-- Whenever `π : B ⟶ X` is a blowup along `I`, the exceptional ideal sheaf `I.comap π` is
effective Cartier on `B` and therefore automatically of finite type as an `𝒪_B`-module, with zero
Noetherian or finite-type assumption on `X` or `I`. -/
theorem isFiniteType_comap_sheaf {X B : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong I π] : (I.comap π).sheaf.IsFiniteType :=
  (isEffectiveCartier_comap (I := I) (π := π)).isFiniteType_sheaf

end IsBlowupAlong

namespace Scheme.IdealSheafData

section ClosureAndLattice

private lemma ideal_map_inf_of_ringHom_flat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : φ.Flat) (I J : Ideal R) : Ideal.map φ (I ⊓ J) = Ideal.map φ I ⊓ Ideal.map φ J := by
  let _ : Algebra R S := φ.toAlgebra
  have : Module.Flat R S := hφ
  have hsmul (K : Ideal R) : (K • (⊤ : Submodule R S) : Submodule R S) =
      (Ideal.map φ K).restrictScalars R := by
    change K • (⊤ : Submodule R S) = (Ideal.map (algebraMap R S) K).restrictScalars R
    rw [← Ideal.smul_top_eq_map]
  refine le_antisymm (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right))
    fun s ⟨hsI, hsJ⟩ ↦ ?_
  obtain ⟨u, hu⟩ := (Submodule.ext_iff.mp (I.subtype_rTensor_range S) s).mpr (by rwa [hsmul])
  obtain ⟨v, hv⟩ := (Submodule.ext_iff.mp (J.subtype_rTensor_range S) s).mpr (by rwa [hsmul])
  let q : R →ₗ[R] R ⧸ J := Submodule.mkQ J
  have hqu : (q ∘ₗ I.subtype).rTensor S u = 0 := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply]
    refine (Module.Flat.rTensor_exact S (LinearMap.exact_subtype_mkQ J) _).mpr ⟨v, ?_⟩
    exact (TensorProduct.lid R S).injective (hv.trans hu.symm)
  let inc : ↥(I ⊓ J) →ₗ[R] ↥I := Submodule.inclusion inf_le_left
  have hexIJ : Function.Exact inc (q ∘ₗ I.subtype) := fun x ↦ by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.mem_range]
    exact ⟨fun hxJ ↦ ⟨⟨x.1, x.2, hxJ⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2.2⟩
  obtain ⟨w, rfl⟩ := (Module.Flat.rTensor_exact S hexIJ u).mp hqu
  have hcomp : I.subtype ∘ₗ inc = (I ⊓ J).subtype := rfl
  have hsIJ : s ∈ ((I ⊓ J) • (⊤ : Submodule R S)) := by
    rw [← (I ⊓ J).subtype_rTensor_range S]
    exact ⟨w, by
      rw [← hu, LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, hcomp]⟩
  rwa [hsmul] at hsIJ

private lemma comap_inf_of_isOpenImmersion {X Y : Scheme.{u}} (I J : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] : (I ⊓ J).comap f = I.comap f ⊓ J.comap f := by
  ext U : 2
  simp only [ideal_comap_of_isOpenImmersion, ideal_inf, Pi.inf_apply, Ideal.comap_inf]

private lemma ofIdealTop_inf_of_isAffine {X : Scheme.{u}} [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    ofIdealTop (I ⊓ J) = ofIdealTop I ⊓ ofIdealTop J := by
  have htop (K : Ideal Γ(X, ⊤)) : (ofIdealTop K).ideal ⟨⊤, isAffineOpen_top X⟩ = K :=
    equivOfIsAffine.apply_symm_apply K
  apply ext_of_isAffine
  rw [htop, ideal_inf, Pi.inf_apply, htop, htop]

/-- Inverse image of quasi-coherent ideal sheaves along any flat morphism of schemes `f : X ⟶ Y`
commutes with binary intersections: `(I ⊓ J).comap f = I.comap f ⊓ J.comap f`. -/
theorem comap_inf_of_flat {X Y : Scheme.{u}} (I J : Y.IdealSheafData) (f : X ⟶ Y) [Flat f] :
    (I ⊓ J).comap f = I.comap f ⊓ J.comap f := by
  refine ext_of_comap_fromSpec_over f fun U V hVU ↦ ?_
  let hU : IsAffineOpen U.1 := U.2
  let hV : IsAffineOpen V.1 := V.2
  let p : Spec Γ(X, V.1) ⟶ Spec Γ(Y, U.1) := Spec.map (f.appLE U.1 V.1 hVU)
  have hsq : hV.fromSpec ≫ f = p ≫ hU.fromSpec := (hU.SpecMap_appLE_fromSpec f hV hVU).symm
  have hp : Flat p := Flat.SpecMap_iff.mpr (f.flat_appLE hU hV hVU)
  let eU := equivOfIsAffine (X := Spec Γ(Y, U.1))
  have hspec (A B : (Spec Γ(Y, U.1)).IdealSheafData) :
      (A ⊓ B).comap p = A.comap p ⊓ B.comap p := by
    have hA : A = ofIdealTop (eU A) := (eU.symm_apply_apply A).symm
    have hB : B = ofIdealTop (eU B) := (eU.symm_apply_apply B).symm
    have htop : p.appTop.hom.Flat := HasRingHomProperty.appTop @Flat p hp
    rw [hA, hB, ← ofIdealTop_inf_of_isAffine, comap_ofIdealTop, comap_ofIdealTop, comap_ofIdealTop,
      ideal_map_inf_of_ringHom_flat p.appTop.hom htop, ofIdealTop_inf_of_isAffine]
  calc ((I ⊓ J).comap f).comap hV.fromSpec
    _ = ((I ⊓ J).comap hU.fromSpec).comap p := by rw [← comap_comp, hsq, comap_comp]
    _ = (I.comap hU.fromSpec).comap p ⊓ (J.comap hU.fromSpec).comap p := by
      rw [comap_inf_of_isOpenImmersion, hspec]
    _ = (I.comap f ⊓ J.comap f).comap hV.fromSpec := by
      rw [comap_inf_of_isOpenImmersion, ← comap_comp, ← comap_comp, ← hsq, comap_comp, comap_comp]

variable {X B : Scheme.{u}}

/-- **Schematic-closure representation of the strict transform.** When `(I.comap π).sheaf` is of
finite type on `B`, `I.strictTransformAlong π J` equals `(((J.comap π).comap j).map j)` across
`j = Scheme.Opens.ι (I.comap π).support.compl`. -/
theorem strictTransformAlong_eq_map_comap_compl_of_isFiniteType_sheaf (I : X.IdealSheafData)
    (π : B ⟶ X) [(I.comap π).sheaf.IsFiniteType] (J : X.IdealSheafData) :
    I.strictTransformAlong π J =
      ((J.comap π).comap (Scheme.Opens.ι (I.comap π).support.compl)).map
        (Scheme.Opens.ι (I.comap π).support.compl) := by
  rw [strictTransformAlong_def, ← map_comap_compl_ι_eq_saturation]

/-- **Schematic-closure representation on blowups.** Whenever `[IsBlowupAlong I π]`,
`I.strictTransformAlong π J` equals `(((J.comap π).comap j).map j)` across
`j = Scheme.Opens.ι (I.comap π).support.compl` unconditionally. -/
theorem strictTransformAlong_eq_map_comap_compl (I : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong I π] (J : X.IdealSheafData) :
    I.strictTransformAlong π J =
      ((J.comap π).comap (Scheme.Opens.ι (I.comap π).support.compl)).map
        (Scheme.Opens.ι (I.comap π).support.compl) := by
  have := IsBlowupAlong.isFiniteType_comap_sheaf I π
  exact I.strictTransformAlong_eq_map_comap_compl_of_isFiniteType_sheaf π J

/-- **Topological support of the strict transform.** When `(I.comap π).sheaf` is of finite type on
`B`, the support of `I.strictTransformAlong π J` in `B` is the closure of
`π ⁻¹' ((J.support : Set X) \ (I.support : Set X))`. -/
theorem support_strictTransformAlong_of_isFiniteType_sheaf (I : X.IdealSheafData) (π : B ⟶ X)
    [(I.comap π).sheaf.IsFiniteType] (J : X.IdealSheafData) :
    ((I.strictTransformAlong π J).support : Set B) =
      closure (π ⁻¹' ((J.support : Set X) \ (I.support : Set X))) := by
  let j := Scheme.Opens.ι (I.comap π).support.compl
  have : QuasiCompact j := quasiCompact_compl_ι_of_isFiniteType_sheaf (I.comap π)
  rw [I.strictTransformAlong_eq_map_comap_compl_of_isFiniteType_sheaf π J, support_map,
    Closeds.coe_closure]
  congr 1
  rw [(J.comap π).support_comap j, Closeds.coe_preimage, Set.image_preimage_eq_inter_range,
    Scheme.Opens.range_ι, Closeds.coe_compl, J.support_comap π, I.support_comap π,
    Closeds.coe_preimage, Closeds.coe_preimage, ← Set.preimage_compl, ← Set.preimage_inter,
    Set.sdiff_eq]

/-- **Topological support of the strict transform along a blowup.** Whenever `[IsBlowupAlong I π]`,
the support of `I.strictTransformAlong π J` in `B` equals
`closure (π ⁻¹' ((J.support : Set X) \ (I.support : Set X)))` unconditionally. -/
theorem support_strictTransformAlong (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (J : X.IdealSheafData) :
    ((I.strictTransformAlong π J).support : Set B) =
      closure (π ⁻¹' ((J.support : Set X) \ (I.support : Set X))) := by
  have := IsBlowupAlong.isFiniteType_comap_sheaf I π
  exact I.support_strictTransformAlong_of_isFiniteType_sheaf π J

/-- Monotonicity of `strictTransformAlong` in the subscheme ideal sheaf `J`. -/
theorem strictTransformAlong_mono (I : X.IdealSheafData) (π : B ⟶ X) {J₁ J₂ : X.IdealSheafData}
    (h : J₁ ≤ J₂) : I.strictTransformAlong π J₁ ≤ I.strictTransformAlong π J₂ := by
  rw [strictTransformAlong_eq_iSup_colon_pow, strictTransformAlong_eq_iSup_colon_pow]
  exact iSup_mono fun n ↦ colon_mono_left (comap_mono π h) (I.comap π ^ n)

/-- The strict transform of the center `I` along `π` relative to `I` itself is `⊤`. -/
@[simp, grind =]
theorem strictTransformAlong_self (I : X.IdealSheafData) (π : B ⟶ X) :
    I.strictTransformAlong π I = ⊤ :=
  eq_top_iff.mpr <|
    (colon_eq_top_iff.mpr le_rfl).symm.trans_le (colon_le_saturation (I.comap π) (I.comap π))

/-- The strict transform closed subscheme of the center `I` along `π` relative to `I` is empty. -/
instance isEmpty_strictTransformSubscheme_self (I : X.IdealSheafData) (π : B ⟶ X) :
    IsEmpty (I.strictTransformSubscheme π I) := by
  rw [strictTransformSubscheme_def, isEmpty_subscheme_iff]; exact I.strictTransformAlong_self π

/-- The strict transform of the unit ideal sheaf `⊤` along `π` is `⊤`. -/
@[simp, grind =]
theorem strictTransformAlong_top (I : X.IdealSheafData) (π : B ⟶ X) :
    I.strictTransformAlong π ⊤ = ⊤ := by
  rw [strictTransformAlong_def, comap_top, top_saturation]

/-- **Binary-union compatibility under flat restriction away from the center.** When
`(I.comap π).sheaf` is of finite type and `π ∣_ I.support.compl` is flat, `strictTransformAlong`
preserves binary infima (scheme-theoretic binary unions). -/
theorem strictTransformAlong_inf_of_flat_morphismRestrict (I : X.IdealSheafData) (π : B ⟶ X)
    [(I.comap π).sheaf.IsFiniteType] [Flat (π ∣_ I.support.compl)] (J₁ J₂ : X.IdealSheafData) :
    I.strictTransformAlong π (J₁ ⊓ J₂) =
      I.strictTransformAlong π J₁ ⊓ I.strictTransformAlong π J₂ := by
  let UB : B.Opens := (I.comap π).support.compl
  let UX : X.Opens := I.support.compl
  let e : UB.toScheme ≅ (π ⁻¹ᵁ UX).toScheme := B.isoOfEq (I.compl_support_comap π)
  have hjB_comp : UB.ι ≫ π = e.hom ≫ (π ∣_ UX) ≫ UX.ι := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]
  have : Flat (UB.ι ≫ π) := by rw [hjB_comp]; infer_instance
  rw [I.strictTransformAlong_eq_map_comap_compl_of_isFiniteType_sheaf π (J₁ ⊓ J₂),
    I.strictTransformAlong_eq_map_comap_compl_of_isFiniteType_sheaf π J₁,
    I.strictTransformAlong_eq_map_comap_compl_of_isFiniteType_sheaf π J₂]
  change (((J₁ ⊓ J₂).comap π).comap UB.ι).map UB.ι =
    ((J₁.comap π).comap UB.ι).map UB.ι ⊓ ((J₂.comap π).comap UB.ι).map UB.ι
  rw [← comap_comp, ← comap_comp, ← comap_comp, comap_inf_of_flat J₁ J₂ (UB.ι ≫ π), map_inf]

/-- **Binary-union compatibility along a blowup.** Whenever `[IsBlowupAlong I π]`,
`strictTransformAlong` commutes unconditionally with binary infima. -/
theorem strictTransformAlong_inf (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (J₁ J₂ : X.IdealSheafData) :
    I.strictTransformAlong π (J₁ ⊓ J₂) =
      I.strictTransformAlong π J₁ ⊓ I.strictTransformAlong π J₂ := by
  have := IsBlowupAlong.isFiniteType_comap_sheaf I π
  have : IsIso (π ∣_ I.support.compl) := IsBlowupAlong.isIso_morphismRestrict_compl_support I π
  exact I.strictTransformAlong_inf_of_flat_morphismRestrict π J₁ J₂

end ClosureAndLattice

end Scheme.IdealSheafData

end AlgebraicGeometry
