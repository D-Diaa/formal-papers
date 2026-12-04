module

public import PaperLib.AlgebraicGeometry.Modules.Linearization
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

import PaperLib.AlgebraicGeometry.Picard.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity

/-!
# Group Linearizations on Invertible Sheaves and Induced Section Representations

Let $X$ be a scheme equipped with a left group action $\sigma \colon G \to \mathrm{Aut}(X)$ by
scheme automorphisms. A **$G$-linearization** on an invertible $\mathcal{O}_X$-module $\mathcal{L}$
is a `AlgebraicGeometry.Scheme.Modules.Linearization` on its underlying $\mathcal{O}_X$-module
$\mathcal{L}.\mathrm{obj}$, i.e., a compatible family of $\mathcal{O}_X$-module isomorphisms
$\Phi_g \colon \sigma(g)^* \mathcal{L} \xrightarrow{\sim} \mathcal{L}$ ($g \in G$) satisfying the
identity normalization $\Phi_1 = \mathrm{can}_1$ and the $1$-cocycle identity
$\Phi_{g h} = \Phi_h \circ \sigma(h)^*(\Phi_g) \circ \mathrm{can}_{h, g}$.

This module specializes `AlgebraicGeometry.Scheme.Modules.Linearization` to invertible
$\mathcal{O}_X$-modules, constructs the category of bundled $G$-linearized invertible sheaves with
its embedding into `AlgebraicGeometry.Scheme.Modules.EquivariantModule`, its monoidal, dual, and
equivariant pullback operations, the induced semilinear $G$-representations on local sections over
$G$-invariant open subsets $U \subseteq X$, the invariant section
$\Gamma(U, \mathcal{O}_X)^G$-module $\Gamma(U, \mathcal{L})^G$, and equivariance and
$G$-invariance of nonvanishing loci of invariant and unit-semi-invariant sections. The equivariant
Picard group $\mathrm{Pic}^G(X)$, cocycle twists, and the $H^1$ exact sequence are developed in
`PaperLib.AlgebraicGeometry.LineBundle.EquivariantPicard`.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.Linearization`,
  `InvertibleSheaf.Linearization.trivial`, `InvertibleSheaf.Linearization.tensorProduct`,
  `InvertibleSheaf.Linearization.dual`, `InvertibleSheaf.Linearization.pullback`: $G$-linearizations
  on invertible $\mathcal{O}_X$-modules (defined as `Scheme.Modules.Linearization` on `L.obj`) and
  their invertible-sheaf trivial, tensor product, dual, and equivariant pullback operations.
* `TauCeti.AlgebraicGeometry.LinearizedInvertibleSheaf`,
  `LinearizedInvertibleSheaf.toEquivariantModule`, `LinearizedInvertibleSheaf.Hom`,
  `LinearizedInvertibleSheaf.instCategory`, `LinearizedInvertibleSheaf.unit`,
  `LinearizedInvertibleSheaf.trivial`, `LinearizedInvertibleSheaf.tensorProduct`,
  `LinearizedInvertibleSheaf.dual`, `LinearizedInvertibleSheaf.pullback`,
  `LinearizedInvertibleSheaf.pullbackFunctor`: bundled $G$-linearized invertible sheaves,
  equivariant morphisms, monoidal coherence isomorphisms, and equivariant pullback.
* `TauCeti.AlgebraicGeometry.LinearizedInvertibleSheaf.sectionsDistribMulAction`,
  `LinearizedInvertibleSheaf.smul_section_smul`,
  `LinearizedInvertibleSheaf.fixedSectionsAddSubgroup`,
  `LinearizedInvertibleSheaf.fixedSectionsModule`,
  `LinearizedInvertibleSheaf.nontrivial_fixedSectionsAddSubgroup_unit_specInt`: induced additive
  $G$-action on $\Gamma(U, \mathcal{L})$ over $G$-invariant opens $U$, semilinearity over
  $\Gamma(U, \mathcal{O}_X)$, the $\Gamma(U, \mathcal{O}_X)^G$-module $\Gamma(U, \mathcal{L})^G$,
  and a nontrivial invariant-section witness on $\mathrm{Spec}\,\mathbb{Z}$.
* `TauCeti.AlgebraicGeometry.LinearizedInvertibleSheaf.nonvanishingLocus_smul_section`,
  `LinearizedInvertibleSheaf.nonvanishingLocus_smul_section_eq_image`,
  `LinearizedInvertibleSheaf.isInvariant_nonvanishingLocus_of_semiInvariant`,
  `LinearizedInvertibleSheaf.isInvariant_nonvanishingLocus_of_fixed`: equivariance
  $X_{g \cdot s} = \sigma(g^{-1})^{-1}(X_s) = \sigma(g)(X_s)$ and $G$-invariance of $X_s$ for
  unit-semi-invariant and $G$-invariant sections.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Functor.OplaxMonoidal Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

section MonoidalHelpers

private lemma whiskerLeft_inv_comp {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] {A B P Q : C} (ev : A ⊗ B ≅ 𝟙_ C) (f : P ⟶ Q) :
    (λ_ P).inv ≫ ((β_ B A ≪≫ ev).inv ▷ P) ≫ (α_ B A P).hom ≫ (B ◁ (A ◁ f)) ≫
      (α_ B A Q).inv ≫ ((β_ B A ≪≫ ev).hom ▷ Q) ≫ (λ_ Q).hom = f := by
  rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma isIso_of_isIso_whiskerLeft {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] {A B P Q : C} (ev : A ⊗ B ≅ 𝟙_ C) (f : P ⟶ Q) [IsIso (A ◁ f)] :
    IsIso f := by rw [← whiskerLeft_inv_comp ev f]; infer_instance

private lemma eq_of_whiskerLeft_comp_iso {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] {A B P : C} (ev : A ⊗ B ≅ 𝟙_ C) {f₁ f₂ : P ⟶ B}
    (h : (A ◁ f₁) ≫ ev.hom = (A ◁ f₂) ≫ ev.hom) : f₁ = f₂ := by
  rw [← whiskerLeft_inv_comp ev f₁, ← whiskerLeft_inv_comp ev f₂, (cancel_mono ev.hom).mp h]

end MonoidalHelpers

/-! ### $G$-Linearizations and $G$-Linearized Invertible Sheaves -/

section LinearizationDefs

universe u v
variable {X Y : Scheme.{u}} {G : Type v} [Group G]

/-- A **$G$-linearization** on an invertible $\mathcal{O}_X$-module $L$ with respect to a group
action $\sigma \colon G \to \mathrm{Aut}(X)$ is a `Scheme.Modules.Linearization` on its
underlying $\mathcal{O}_X$-module `L.obj`. -/
abbrev InvertibleSheaf.Linearization (σ : G →* Aut X) (L : InvertibleSheaf X) :
    Type (max u v) :=
  Scheme.Modules.Linearization σ L.obj

namespace InvertibleSheaf.Linearization

variable {σ : G →* Aut X} {L K : InvertibleSheaf X}

/-- Canonical $G$-linearization on `InvertibleSheaf.trivial X`. -/
noncomputable def trivial (σ : G →* Aut X) :
    InvertibleSheaf.Linearization σ (InvertibleSheaf.trivial X) :=
  (Scheme.Modules.Linearization.unit σ).ofIso (InvertibleSheaf.trivialObjIsoUnit X).symm

/-- Definitional formula for `InvertibleSheaf.Linearization.trivial σ`. -/
theorem trivial_def (σ : G →* Aut X) :
    trivial σ =
      (Scheme.Modules.Linearization.unit σ).ofIso (InvertibleSheaf.trivialObjIsoUnit X).symm := by
  rfl

/-- Forward component morphism of the canonical $G$-linearization `trivial σ` at `g`. -/
@[simp, grind =] theorem trivial_iso_hom (g : G) :
    ((trivial σ).iso g).hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map (InvertibleSheaf.trivialObjIsoUnit X).hom ≫
        (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom ≫
        (InvertibleSheaf.trivialObjIsoUnit X).inv := by
  simp only [trivial, Scheme.Modules.Linearization.ofIso_iso_hom,
    Scheme.Modules.Linearization.unit_iso_hom, Iso.symm_inv, Iso.symm_hom]

/-- Tensor product of $G$-linearizations on `InvertibleSheaf.tensorProduct L K`. -/
noncomputable def tensorProduct (Φ : InvertibleSheaf.Linearization σ L)
    (Ψ : InvertibleSheaf.Linearization σ K) :
    InvertibleSheaf.Linearization σ (InvertibleSheaf.tensorProduct L K) :=
  (Scheme.Modules.Linearization.tensorProduct Φ Ψ).ofIso
    (InvertibleSheaf.tensorProductObjIso L K).symm

/-- Forward component morphism of the tensor product $G$-linearization `Φ.tensorProduct Ψ`
at `g`. -/
@[simp, grind =] theorem tensorProduct_iso_hom (Φ : InvertibleSheaf.Linearization σ L)
    (Ψ : InvertibleSheaf.Linearization σ K) (g : G) :
    ((Φ.tensorProduct Ψ).iso g).hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map
          (InvertibleSheaf.tensorProductObjIso L K).hom ≫
        δ (Scheme.Modules.pullback (σ g).asIso.hom) L.obj K.obj ≫
        ((Φ.iso g).hom ⊗ₘ (Ψ.iso g).hom) ≫
        (InvertibleSheaf.tensorProductObjIso L K).inv := by
  simp only [tensorProduct, Scheme.Modules.Linearization.ofIso_iso_hom,
    Scheme.Modules.Linearization.tensorProduct_iso_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]

private noncomputable def ihomObjIso (K : InvertibleSheaf X) :
    K.obj ⊗ ((ihom K.obj).obj (𝟙_ X.Modules)) ≅ 𝟙_ X.Modules := by
  let e : K.obj ⊗ ((ihom K.obj).obj (𝟙_ X.Modules)) ≅ 𝟙_ X.Modules :=
    Scheme.Modules.isoOfSheafIso X (InvertibleSheaf.evaluationDualIsoSheaf K)
  have heval := congrArg PresheafOfModules.Hom.app
    ((Scheme.Modules.isoOfSheafIso_hom_val X (InvertibleSheaf.evaluationDualIsoSheaf K)).trans
      (congrArg SheafOfModules.Hom.val (InvertibleSheaf.evaluationDualIsoSheaf_hom K)))
  have heq : ((ihom.ev K.obj).app (𝟙_ X.Modules) :
      K.obj ⊗ ((ihom K.obj).obj (𝟙_ X.Modules)) ⟶ 𝟙_ X.Modules) = e.hom := by
    refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_; ext x
    rw [Scheme.Modules.Hom.app_apply, Scheme.Modules.Hom.app_apply]
    exact (congrArg (fun φ ↦ φ (op U) x) heval).symm
  have hIso : IsIso ((ihom.ev K.obj).app (𝟙_ X.Modules) :
      K.obj ⊗ ((ihom K.obj).obj (𝟙_ X.Modules)) ⟶ 𝟙_ X.Modules) := by rw [heq]; exact e.isIso_hom
  exact @asIso X.Modules _ _ _ ((ihom.ev K.obj).app (𝟙_ X.Modules)) hIso

/-- Evaluation isomorphism $K \otimes K^\vee \cong \mathcal{O}_X$ in `X.Modules`. -/
noncomputable def evalObjIso (K : InvertibleSheaf X) :
    K.obj ⊗ (InvertibleSheaf.dual K).obj ≅ 𝟙_ X.Modules :=
  whiskerLeftIso K.obj
    (eqToIso ((InvertibleSheaf.dual_obj K).trans rfl :
      (InvertibleSheaf.dual K).obj = (ihom K.obj).obj (𝟙_ X.Modules))) ≪≫ ihomObjIso K

private noncomputable def ihomPullbackPairing (Φ : InvertibleSheaf.Linearization σ K) (g : G) :
    K.obj ⊗ (Scheme.Modules.pullback (σ g).asIso.hom).obj ((ihom K.obj).obj (𝟙_ X.Modules)) ≅
      𝟙_ X.Modules :=
  ((Φ.iso g).symm ⊗ᵢ Iso.refl _) ≪≫
    (asIso (δ (Scheme.Modules.pullback (σ g).asIso.hom)
      K.obj ((ihom K.obj).obj (𝟙_ X.Modules)))).symm ≪≫
    (Scheme.Modules.pullback (σ g).asIso.hom).mapIso (ihomObjIso K) ≪≫
    Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom

private noncomputable def ihomIsoAt (Φ : InvertibleSheaf.Linearization σ K) (g : G) :
    (Scheme.Modules.pullback (σ g).asIso.hom).obj ((ihom K.obj).obj (𝟙_ X.Modules)) ≅
      (ihom K.obj).obj (𝟙_ X.Modules) := by
  let ψ := ihomPullbackPairing Φ g
  let f : (Scheme.Modules.pullback (σ g).asIso.hom).obj ((ihom K.obj).obj (𝟙_ X.Modules)) ⟶
      (ihom K.obj).obj (𝟙_ X.Modules) := curry ψ.hom
  have hf : K.obj ◁ f = ψ.hom ≫ (ihomObjIso K).inv := by
    rw [← cancel_mono (ihomObjIso K).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact uncurry_curry ψ.hom
  have : IsIso (K.obj ◁ f) := by rw [hf]; infer_instance
  have : IsIso f := isIso_of_isIso_whiskerLeft (ihomObjIso K) f
  exact asIso f

private lemma delta_tensor_ihomIsoAt_comp_eval (Φ : InvertibleSheaf.Linearization σ K) (g : G) :
    δ (Scheme.Modules.pullback (σ g).asIso.hom) K.obj ((ihom K.obj).obj (𝟙_ X.Modules)) ≫
      ((Φ.iso g).hom ⊗ₘ (ihomIsoAt Φ g).hom) ≫ (ihomObjIso K).hom =
    (Scheme.Modules.pullback (σ g).asIso.hom).map (ihomObjIso K).hom ≫
      (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom := by
  rw [tensorHom_def_assoc, show (K.obj ◁ (ihomIsoAt Φ g).hom) ≫ (ihomObjIso K).hom =
      (ihomPullbackPairing Φ g).hom from uncurry_curry (ihomPullbackPairing Φ g).hom]
  dsimp only [ihomPullbackPairing, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    asIso_inv, Functor.mapIso_hom]
  rw [tensorHom_id, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    IsIso.hom_inv_id_assoc]

private noncomputable def ihomLinearization (Φ : InvertibleSheaf.Linearization σ K) :
    Scheme.Modules.Linearization σ ((ihom K.obj).obj (𝟙_ X.Modules)) where
  iso g := ihomIsoAt Φ g
  iso_one := by
    apply eq_of_whiskerLeft_comp_iso (ihomObjIso K)
    rw [← cancel_epi ((Φ.iso 1).hom ▷ _),
      ← cancel_epi (δ (Scheme.Modules.pullback (σ 1).asIso.hom) K.obj _)]
    simp only [← tensorHom_def_assoc, delta_tensor_ihomIsoAt_comp_eval]
    rw [Φ.iso_one, ← tensorHom_comp_tensorHom_assoc,
      ← Scheme.Modules.pullbackCongr_hom_app_comp_δ_assoc _
        (by rw [map_one, Aut.one_asIso]; rfl : (σ 1).asIso.hom = 𝟙 X) K.obj _,
      Scheme.Modules.pullback_id_δ_assoc]
    have hnat := (Scheme.Modules.pullbackId X).hom.naturality (ihomObjIso K).hom
    dsimp only [Functor.id_map] at hnat
    rw [← hnat, ← Scheme.Modules.pullbackObjUnitIso_id]
    have hc := (Scheme.Modules.pullbackCongr
      (by rw [map_one, Aut.one_asIso]; rfl : (σ 1).asIso.hom = 𝟙 X)).hom.naturality
        (ihomObjIso K).hom
    rw [← reassoc_of% hc, Scheme.Modules.pullbackObjUnitIso_congr
      (by rw [map_one, Aut.one_asIso]; rfl : (σ 1).asIso.hom = 𝟙 X)]
  iso_mul g h := by
    apply eq_of_whiskerLeft_comp_iso (ihomObjIso K)
    rw [← cancel_epi ((Φ.iso (g * h)).hom ▷ _),
      ← cancel_epi (δ (Scheme.Modules.pullback (σ (g * h)).asIso.hom) K.obj _)]
    simp only [← tensorHom_def_assoc, delta_tensor_ihomIsoAt_comp_eval]
    rw [Φ.iso_mul g h, ← tensorHom_comp_tensorHom_assoc,
      ← Scheme.Modules.pullbackCongr_hom_app_comp_δ_assoc _
        (by rw [map_mul, Aut.mul_asIso]; rfl :
          (σ (g * h)).asIso.hom = (σ h).asIso.hom ≫ (σ g).asIso.hom) K.obj _,
      Scheme.Modules.pullback_comp_δ]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
      ← tensorHom_comp_tensorHom_assoc,
      reassoc_of% (δ_natural (Scheme.Modules.pullback (σ h).asIso.hom)
        (Φ.iso g).hom (ihomIsoAt Φ g).hom),
      delta_tensor_ihomIsoAt_comp_eval Φ h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp only [Category.assoc, delta_tensor_ihomIsoAt_comp_eval Φ g, Functor.map_comp_assoc]
    have hcomp := (Scheme.Modules.pullbackComp (σ h).asIso.hom (σ g).asIso.hom).inv.naturality
      (ihomObjIso K).hom
    dsimp only [Functor.comp_map] at hcomp
    rw [← reassoc_of% hcomp, Scheme.Modules.pullbackObjUnitIso_comp]
    have hcongr := (Scheme.Modules.pullbackCongr
      (by rw [map_mul, Aut.mul_asIso]; rfl :
        (σ (g * h)).asIso.hom = (σ h).asIso.hom ≫ (σ g).asIso.hom)).hom.naturality
          (ihomObjIso K).hom
    rw [← reassoc_of% hcongr, Scheme.Modules.pullbackObjUnitIso_congr
      (by rw [map_mul, Aut.mul_asIso]; rfl :
        (σ (g * h)).asIso.hom = (σ h).asIso.hom ≫ (σ g).asIso.hom)]

/-- Dual $G$-linearization on `InvertibleSheaf.dual K` uniquely characterized by equivariance of
the evaluation pairing $K \otimes K^\vee \xrightarrow{\sim} \mathcal{O}_X$. -/
noncomputable def dual (Φ : InvertibleSheaf.Linearization σ K) :
    InvertibleSheaf.Linearization σ (InvertibleSheaf.dual K) :=
  (ihomLinearization Φ).ofIso
    (eqToIso ((InvertibleSheaf.dual_obj K).trans rfl :
      (InvertibleSheaf.dual K).obj = (ihom K.obj).obj (𝟙_ X.Modules))).symm

/-- The evaluation pairing $K \otimes K^\vee \to \mathcal{O}_X$ intertwines `Φ` and `Φ.dual`. -/
theorem delta_tensor_dual_comp_eval (Φ : InvertibleSheaf.Linearization σ K) (g : G) :
    δ (Scheme.Modules.pullback (σ g).asIso.hom) K.obj (InvertibleSheaf.dual K).obj ≫
      ((Φ.iso g).hom ⊗ₘ (Φ.dual.iso g).hom) ≫ (evalObjIso K).hom =
    (Scheme.Modules.pullback (σ g).asIso.hom).map (evalObjIso K).hom ≫
      (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom := by
  let P := Scheme.Modules.pullback (σ g).asIso.hom
  let eD : ((ihom K.obj).obj (𝟙_ X.Modules)) ≅ (InvertibleSheaf.dual K).obj :=
    (eqToIso ((InvertibleSheaf.dual_obj K).trans rfl :
      (InvertibleSheaf.dual K).obj = (ihom K.obj).obj (𝟙_ X.Modules))).symm
  dsimp only [dual, evalObjIso, Iso.trans_hom, whiskerLeftIso_hom]
  rw [Scheme.Modules.Linearization.ofIso_iso_hom]
  have h1 : ((Φ.iso g).hom ⊗ₘ (P.map eD.inv ≫ (ihomIsoAt Φ g).hom ≫ eD.hom)) ≫
      (K.obj ◁ eD.inv) =
      (P.obj K.obj ◁ P.map eD.inv) ≫ ((Φ.iso g).hom ⊗ₘ (ihomIsoAt Φ g).hom) := by
    rw [← id_tensorHom K.obj, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.id_comp (Φ.iso g).hom,
      ← tensorHom_comp_tensorHom, id_tensorHom, Category.id_comp]
  change δ P K.obj (InvertibleSheaf.dual K).obj ≫
      ((Φ.iso g).hom ⊗ₘ (P.map eD.inv ≫ (ihomIsoAt Φ g).hom ≫ eD.hom)) ≫
      (K.obj ◁ eD.inv) ≫ (ihomObjIso K).hom =
    P.map ((K.obj ◁ eD.inv) ≫ (ihomObjIso K).hom) ≫ _
  rw [reassoc_of% h1, δ_natural_right_assoc P K.obj eD.inv,
    delta_tensor_ihomIsoAt_comp_eval Φ g, P.map_comp_assoc]

/-- Pullback of a $G$-linearization along a $G$-equivariant scheme morphism $f \colon Y \to X$. -/
noncomputable def pullback {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (Φ : InvertibleSheaf.Linearization σ L) :
    InvertibleSheaf.Linearization σY ((InvertibleSheaf.pullback f).obj L) :=
  (Scheme.Modules.Linearization.pullback f hf Φ).ofIso
    (eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm)

/-- Forward component morphism of the pulled-back $G$-linearization `Φ.pullback f hf` at `g`. -/
@[simp, grind =] theorem pullback_iso_hom {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (Φ : InvertibleSheaf.Linearization σ L) (g : G) :
    ((Φ.pullback f hf).iso g).hom =
      (Scheme.Modules.pullback (σY g).asIso.hom).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj f L)) ≫
        (Scheme.Modules.pullbackComp (σY g).asIso.hom f).hom.app L.obj ≫
        (Scheme.Modules.pullbackCongr (hf g)).hom.app L.obj ≫
        (Scheme.Modules.pullbackComp f (σ g).asIso.hom).inv.app L.obj ≫
        (Scheme.Modules.pullback f).map (Φ.iso g).hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f L).symm := by
  simp only [pullback, Scheme.Modules.Linearization.ofIso_iso_hom,
    Scheme.Modules.Linearization.pullback_iso_hom, eqToIso.inv, eqToIso.hom, Category.assoc]

end InvertibleSheaf.Linearization

/-- A **$G$-linearized invertible sheaf** on $(X, \sigma)$ is a pair $(\mathcal{L}, \Phi)$
consisting of an invertible $\mathcal{O}_X$-module $\mathcal{L}$ and a $G$-linearization $\Phi$. -/
@[ext] structure LinearizedInvertibleSheaf (σ : G →* Aut X) where
  /-- The underlying invertible $\mathcal{O}_X$-module $\mathcal{L}$. -/
  sheaf : InvertibleSheaf X
  /-- The $G$-linearization $\Phi$ on $\mathcal{L}$. -/
  linearization : InvertibleSheaf.Linearization σ sheaf

namespace LinearizedInvertibleSheaf

variable {σ : G →* Aut X}

/-- Underlying $G$-equivariant $\mathcal{O}_X$-module of a $G$-linearized invertible sheaf. -/
@[expose] def toEquivariantModule (L : LinearizedInvertibleSheaf σ) :
    Scheme.Modules.EquivariantModule σ :=
  ⟨L.sheaf.obj, L.linearization⟩

/-- Definitional formula for `L.toEquivariantModule`. -/
theorem toEquivariantModule_def (L : LinearizedInvertibleSheaf σ) :
    L.toEquivariantModule = ⟨L.sheaf.obj, L.linearization⟩ := rfl

/-- Underlying $\mathcal{O}_X$-module of `L.toEquivariantModule`. -/
@[simp, grind =] theorem toEquivariantModule_M (L : LinearizedInvertibleSheaf σ) :
    L.toEquivariantModule.M = L.sheaf.obj := rfl

/-- Underlying $G$-linearization of `L.toEquivariantModule`. -/
@[simp, grind =] theorem toEquivariantModule_linearization (L : LinearizedInvertibleSheaf σ) :
    L.toEquivariantModule.linearization = L.linearization := rfl

/-- An **equivariant morphism** $(\mathcal{L}, \Phi) \to (\mathcal{M}, \Psi)$ of $G$-linearized
invertible sheaves is an $\mathcal{O}_X$-module morphism
$\alpha \colon \mathcal{L} \to \mathcal{M}$ satisfying
$\alpha \circ \Phi_g = \Psi_g \circ \sigma(g)^*(\alpha)$ for every $g \in G$. -/
@[ext] structure Hom (L M : LinearizedInvertibleSheaf σ) where
  /-- The underlying morphism of $\mathcal{O}_X$-modules. -/
  hom : L.sheaf.obj ⟶ M.sheaf.obj
  /-- Equivariance $\alpha \circ \Phi_g = \Psi_g \circ \sigma(g)^*(\alpha)$ for all $g \in G$. -/
  comm : ∀ g : G, (L.linearization.iso g).hom ≫ hom =
    (Scheme.Modules.pullback (σ g).asIso.hom).map hom ≫ (M.linearization.iso g).hom

/-- Category structure on $G$-linearized invertible sheaves on $(X, \sigma)$. -/
instance instCategory : Category (LinearizedInvertibleSheaf σ) where
  Hom := Hom
  id L := ⟨𝟙 L.sheaf.obj, fun _ ↦ by simp⟩
  comp α β := ⟨α.hom ≫ β.hom, fun g ↦ by
    rw [Functor.map_comp, Category.assoc, ← β.comm g, ← Category.assoc, α.comm g, Category.assoc]⟩

/-- Extensionality for morphisms in `LinearizedInvertibleSheaf σ`. -/
@[ext] theorem hom_ext {L M : LinearizedInvertibleSheaf σ} {α β : L ⟶ M} (h : α.hom = β.hom) :
    α = β := Hom.ext h

/-- Underlying $\mathcal{O}_X$-module morphism of the identity on `L`. -/
@[simp, grind =] theorem id_hom (L : LinearizedInvertibleSheaf σ) :
    (𝟙 L : L ⟶ L).hom = 𝟙 L.sheaf.obj := rfl

/-- Underlying $\mathcal{O}_X$-module morphism of the composition `α ≫ β`. -/
@[simp, grind =] theorem comp_hom {L M N : LinearizedInvertibleSheaf σ} (α : L ⟶ M) (β : M ⟶ N) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

/-- Construct an isomorphism of $G$-linearized invertible sheaves from an $\mathcal{O}_X$-module
isomorphism intertwining the $G$-linearizations. -/
def isoMk {L M : LinearizedInvertibleSheaf σ} (e : L.sheaf.obj ≅ M.sheaf.obj)
    (hcomm : ∀ g : G, (L.linearization.iso g).hom ≫ e.hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map e.hom ≫ (M.linearization.iso g).hom) :
    L ≅ M where
  hom := ⟨e.hom, hcomm⟩
  inv := ⟨e.inv, fun g ↦ by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hcomm g, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- Forward underlying morphism of `isoMk e hcomm`. -/
@[simp, grind =] theorem isoMk_hom_hom {L M : LinearizedInvertibleSheaf σ}
    (e : L.sheaf.obj ≅ M.sheaf.obj) (hcomm : ∀ g : G, (L.linearization.iso g).hom ≫ e.hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map e.hom ≫ (M.linearization.iso g).hom) :
    (isoMk e hcomm).hom.hom = e.hom := by rfl

/-- Inverse underlying morphism of `isoMk e hcomm`. -/
@[simp, grind =] theorem isoMk_inv_hom {L M : LinearizedInvertibleSheaf σ}
    (e : L.sheaf.obj ≅ M.sheaf.obj) (hcomm : ∀ g : G, (L.linearization.iso g).hom ≫ e.hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map e.hom ≫ (M.linearization.iso g).hom) :
    (isoMk e hcomm).inv.hom = e.inv := by rfl

/-- Canonical $G$-linearized structure sheaf $\mathcal{O}_X$. -/
@[expose] noncomputable def unit (σ : G →* Aut X) : LinearizedInvertibleSheaf σ :=
  ⟨⟨𝟙_ X.Modules, inferInstance⟩, Scheme.Modules.Linearization.unit σ⟩

/-- Definitional formula for `LinearizedInvertibleSheaf.unit σ`. -/
theorem unit_def (σ : G →* Aut X) :
    unit σ = ⟨⟨𝟙_ X.Modules, inferInstance⟩, Scheme.Modules.Linearization.unit σ⟩ := rfl

/-- Underlying invertible sheaf of `unit σ`. -/
@[simp, grind =] theorem unit_sheaf (σ : G →* Aut X) :
    (unit σ).sheaf = ⟨𝟙_ X.Modules, inferInstance⟩ := rfl

/-- Underlying $G$-linearization of `unit σ`. -/
@[simp, grind =] theorem unit_linearization (σ : G →* Aut X) :
    (unit σ).linearization = Scheme.Modules.Linearization.unit σ := rfl

/-- Canonical $G$-linearized trivial invertible sheaf on $(X, \sigma)$. -/
@[expose] noncomputable def trivial (σ : G →* Aut X) : LinearizedInvertibleSheaf σ :=
  ⟨InvertibleSheaf.trivial X, InvertibleSheaf.Linearization.trivial σ⟩

/-- Definitional formula for `LinearizedInvertibleSheaf.trivial σ`. -/
theorem trivial_def (σ : G →* Aut X) :
    trivial σ = ⟨InvertibleSheaf.trivial X, InvertibleSheaf.Linearization.trivial σ⟩ := rfl

/-- Underlying invertible sheaf of `trivial σ`. -/
@[simp, grind =] theorem trivial_sheaf (σ : G →* Aut X) :
    (trivial σ).sheaf = InvertibleSheaf.trivial X := rfl

/-- Underlying $G$-linearization of `trivial σ`. -/
@[simp, grind =] theorem trivial_linearization (σ : G →* Aut X) :
    (trivial σ).linearization = InvertibleSheaf.Linearization.trivial σ := rfl

/-- Canonical equivariant isomorphism `trivial σ ≅ unit σ`. -/
noncomputable def trivialIsoUnit (σ : G →* Aut X) : trivial σ ≅ unit σ :=
  isoMk (InvertibleSheaf.trivialObjIsoUnit X) fun g ↦ by
    dsimp only [trivial, unit]
    simp only [InvertibleSheaf.Linearization.trivial_iso_hom,
      Scheme.Modules.Linearization.unit_iso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Forward underlying morphism of `trivialIsoUnit σ`. -/
@[simp, grind =] theorem trivialIsoUnit_hom_hom (σ : G →* Aut X) :
    (trivialIsoUnit σ).hom.hom = (InvertibleSheaf.trivialObjIsoUnit X).hom := by rfl

/-- Inverse underlying morphism of `trivialIsoUnit σ`. -/
@[simp, grind =] theorem trivialIsoUnit_inv_hom (σ : G →* Aut X) :
    (trivialIsoUnit σ).inv.hom = (InvertibleSheaf.trivialObjIsoUnit X).inv := by rfl

/-- Tensor product of two $G$-linearized invertible sheaves. -/
@[expose] noncomputable def tensorProduct (L K : LinearizedInvertibleSheaf σ) :
    LinearizedInvertibleSheaf σ :=
  ⟨InvertibleSheaf.tensorProduct L.sheaf K.sheaf, L.linearization.tensorProduct K.linearization⟩

/-- Definitional formula for `L.tensorProduct K`. -/
theorem tensorProduct_def (L K : LinearizedInvertibleSheaf σ) :
    L.tensorProduct K = ⟨InvertibleSheaf.tensorProduct L.sheaf K.sheaf,
      L.linearization.tensorProduct K.linearization⟩ := rfl

/-- Underlying invertible sheaf of `L.tensorProduct K`. -/
@[simp, grind =] theorem tensorProduct_sheaf (L K : LinearizedInvertibleSheaf σ) :
    (L.tensorProduct K).sheaf = InvertibleSheaf.tensorProduct L.sheaf K.sheaf := rfl

/-- Underlying $G$-linearization of `L.tensorProduct K`. -/
@[simp, grind =] theorem tensorProduct_linearization (L K : LinearizedInvertibleSheaf σ) :
    (L.tensorProduct K).linearization = L.linearization.tensorProduct K.linearization := rfl

/-- Dual of a $G$-linearized invertible sheaf. -/
@[expose] noncomputable def dual (L : LinearizedInvertibleSheaf σ) : LinearizedInvertibleSheaf σ :=
  ⟨InvertibleSheaf.dual L.sheaf, L.linearization.dual⟩

/-- Definitional formula for `L.dual`. -/
theorem dual_def (L : LinearizedInvertibleSheaf σ) :
    L.dual = ⟨InvertibleSheaf.dual L.sheaf, L.linearization.dual⟩ := rfl

/-- Underlying invertible sheaf of `L.dual`. -/
@[simp, grind =] theorem dual_sheaf (L : LinearizedInvertibleSheaf σ) :
    L.dual.sheaf = InvertibleSheaf.dual L.sheaf := rfl

/-- Underlying $G$-linearization of `L.dual`. -/
@[simp, grind =] theorem dual_linearization (L : LinearizedInvertibleSheaf σ) :
    L.dual.linearization = L.linearization.dual := rfl

/-- Equivariant pullback of a $G$-linearized invertible sheaf along $f \colon Y \to X$. -/
@[expose] noncomputable def pullback {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (L : LinearizedInvertibleSheaf σ) : LinearizedInvertibleSheaf σY :=
  ⟨(InvertibleSheaf.pullback f).obj L.sheaf, L.linearization.pullback f hf⟩

/-- Definitional formula for `L.pullback f hf`. -/
theorem pullback_def {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (L : LinearizedInvertibleSheaf σ) :
    L.pullback f hf = ⟨(InvertibleSheaf.pullback f).obj L.sheaf, L.linearization.pullback f hf⟩ :=
  rfl

/-- Underlying invertible sheaf of `L.pullback f hf`. -/
@[simp, grind =] theorem pullback_sheaf {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (L : LinearizedInvertibleSheaf σ) :
    (L.pullback f hf).sheaf = (InvertibleSheaf.pullback f).obj L.sheaf := rfl

/-- Underlying $G$-linearization of `L.pullback f hf`. -/
@[simp, grind =] theorem pullback_linearization {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (L : LinearizedInvertibleSheaf σ) :
    (L.pullback f hf).linearization = L.linearization.pullback f hf := rfl

/-- Equivariant pullback functor `LinearizedInvertibleSheaf σ ⥤ LinearizedInvertibleSheaf σY`. -/
noncomputable def pullbackFunctor {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) :
    LinearizedInvertibleSheaf σ ⥤ LinearizedInvertibleSheaf σY where
  obj := pullback f hf
  map {L M} α :=
    { hom := eqToHom (InvertibleSheaf.pullback_obj_obj f L.sheaf) ≫
        (Scheme.Modules.pullback f).map α.hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f M.sheaf).symm
      comm g := by
        dsimp only [pullback]
        simp only [InvertibleSheaf.Linearization.pullback_iso_hom, Functor.map_comp,
          Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have heq1 : (Scheme.Modules.pullback (σY g).asIso.hom).map
            (eqToHom (InvertibleSheaf.pullback_obj_obj f M.sheaf).symm) ≫
            (Scheme.Modules.pullback (σY g).asIso.hom).map
              (eqToHom (InvertibleSheaf.pullback_obj_obj f M.sheaf)) = 𝟙 _ := by
          rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
        rw [reassoc_of% heq1]; congr 1
        simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
        rw [← Functor.map_comp, α.comm g, Functor.map_comp]
        have hn1 := (Scheme.Modules.pullbackComp f (σ g).asIso.hom).inv.naturality α.hom
        dsimp only [Functor.comp_map] at hn1
        have hn2 := (Scheme.Modules.pullbackCongr (hf g)).hom.naturality α.hom
        have hn3 := (Scheme.Modules.pullbackComp (σY g).asIso.hom f).hom.naturality α.hom
        dsimp only [Functor.comp_map] at hn3
        rw [reassoc_of% hn3, reassoc_of% hn2, reassoc_of% hn1] }
  map_id _ := hom_ext (by
    dsimp only [pullback]
    rw [id_hom, id_hom, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans,
      eqToHom_refl])
  map_comp α β := hom_ext (by
    change eqToHom _ ≫ (Scheme.Modules.pullback f).map (α ≫ β).hom ≫ eqToHom _ =
      (eqToHom _ ≫ (Scheme.Modules.pullback f).map α.hom ≫ eqToHom _) ≫
        (eqToHom _ ≫ (Scheme.Modules.pullback f).map β.hom ≫ eqToHom _)
    rw [comp_hom]; dsimp only [pullback]
    simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp])

/-- Object action of the equivariant pullback functor `pullbackFunctor f hf`. -/
@[simp, grind =] theorem pullbackFunctor_obj {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (L : LinearizedInvertibleSheaf σ) :
    (pullbackFunctor f hf).obj L = L.pullback f hf := by rfl

/-- Transport an equivariant isomorphism in the left tensor factor. -/
noncomputable def tensorProductCongrLeft {L L' : LinearizedInvertibleSheaf σ}
    (K : LinearizedInvertibleSheaf σ) (e : L ≅ L') :
    tensorProduct L K ≅ tensorProduct L' K := by
  let eObj : L.sheaf.obj ≅ L'.sheaf.obj :=
    ⟨e.hom.hom, e.inv.hom, congrArg Hom.hom e.hom_inv_id, congrArg Hom.hom e.inv_hom_id⟩
  refine isoMk ((InvertibleSheaf.tensorProductObjIso L.sheaf K.sheaf) ≪≫
    (eObj ⊗ᵢ Iso.refl K.sheaf.obj) ≪≫
    (InvertibleSheaf.tensorProductObjIso L'.sheaf K.sheaf).symm) fun g ↦ ?_
  let P := Scheme.Modules.pullback (σ g).asIso.hom
  dsimp only [tensorProduct, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom]
  simp only [InvertibleSheaf.Linearization.tensorProduct_iso_hom, Functor.map_comp, Category.assoc]
  rw [Iso.inv_hom_id_assoc]; congr 1
  have hcancel_inv : P.map (InvertibleSheaf.tensorProductObjIso L'.sheaf K.sheaf).inv ≫
      P.map (InvertibleSheaf.tensorProductObjIso L'.sheaf K.sheaf).hom = 𝟙 _ := by
    rw [← P.map_comp, Iso.inv_hom_id, P.map_id]
  rw [reassoc_of% hcancel_inv]; simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
  dsimp only [P, eObj]
  rw [tensorHom_comp_tensorHom, e.hom.comm g, Category.comp_id,
    ← Category.id_comp (K.linearization.iso g).hom,
    ← (Scheme.Modules.pullback (σ g).asIso.hom).map_id, ← tensorHom_comp_tensorHom,
    ← reassoc_of% (δ_natural (Scheme.Modules.pullback (σ g).asIso.hom) e.hom.hom
      (𝟙 K.sheaf.obj)),
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Equivariant symmetry isomorphism `L ⊗ K ≅ K ⊗ L`. -/
noncomputable def tensorProductComm (L K : LinearizedInvertibleSheaf σ) :
    tensorProduct L K ≅ tensorProduct K L := by
  refine isoMk ((InvertibleSheaf.tensorProductObjIso L.sheaf K.sheaf) ≪≫
    β_ L.sheaf.obj K.sheaf.obj ≪≫
    (InvertibleSheaf.tensorProductObjIso K.sheaf L.sheaf).symm) fun g ↦ ?_
  let P := Scheme.Modules.pullback (σ g).asIso.hom
  dsimp only [tensorProduct, Iso.trans_hom, Iso.symm_hom]
  simp only [InvertibleSheaf.Linearization.tensorProduct_iso_hom, Functor.map_comp, Category.assoc]
  rw [Iso.inv_hom_id_assoc]; congr 1
  have hcancel_inv : P.map (InvertibleSheaf.tensorProductObjIso K.sheaf L.sheaf).inv ≫
      P.map (InvertibleSheaf.tensorProductObjIso K.sheaf L.sheaf).hom = 𝟙 _ := by
    rw [← P.map_comp, Iso.inv_hom_id, P.map_id]
  rw [reassoc_of% hcancel_inv]; simp only [← Category.assoc]; congr 1
  rw [Category.assoc, BraidedCategory.braiding_naturality,
    ← Category.assoc, Scheme.Modules.pullback_map_braiding_hom_comp_δ]

/-- Equivariant associativity isomorphism `(L ⊗ K) ⊗ M ≅ L ⊗ (K ⊗ M)`. -/
noncomputable def tensorProductAssoc (L K M : LinearizedInvertibleSheaf σ) :
    tensorProduct (tensorProduct L K) M ≅ tensorProduct L (tensorProduct K M) := by
  let iLK := InvertibleSheaf.tensorProductObjIso L.sheaf K.sheaf
  let iKM := InvertibleSheaf.tensorProductObjIso K.sheaf M.sheaf
  let iLKM := InvertibleSheaf.tensorProductObjIso (L.sheaf.tensorProduct K.sheaf) M.sheaf
  let iL_KM := InvertibleSheaf.tensorProductObjIso L.sheaf (K.sheaf.tensorProduct M.sheaf)
  refine isoMk (iLKM ≪≫ (iLK ⊗ᵢ Iso.refl M.sheaf.obj) ≪≫ α_ L.sheaf.obj K.sheaf.obj M.sheaf.obj ≪≫
    (Iso.refl L.sheaf.obj ⊗ᵢ iKM.symm) ≪≫ iL_KM.symm) fun g ↦ ?_
  let P := Scheme.Modules.pullback (σ g).asIso.hom
  dsimp only [tensorProduct, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom]
  simp only [InvertibleSheaf.Linearization.tensorProduct_iso_hom, Functor.map_comp, Category.assoc]
  have hc2 : P.map iL_KM.inv ≫ P.map iL_KM.hom = 𝟙 _ := by
    rw [← P.map_comp, Iso.inv_hom_id, P.map_id]
  rw [reassoc_of% iLKM.inv_hom_id, reassoc_of% hc2]; congr 1
  simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
  have hlhs : (P.map iLK.hom ≫ δ P L.sheaf.obj K.sheaf.obj ≫
        ((L.linearization.iso g).hom ⊗ₘ (K.linearization.iso g).hom) ≫ iLK.inv ⊗ₘ
      (M.linearization.iso g).hom) ≫ (iLK.hom ⊗ₘ 𝟙 M.sheaf.obj) =
      (P.map iLK.hom ▷ P.obj M.sheaf.obj) ≫ (δ P L.sheaf.obj K.sheaf.obj ▷ P.obj M.sheaf.obj) ≫
        (((L.linearization.iso g).hom ⊗ₘ (K.linearization.iso g).hom) ⊗ₘ
          (M.linearization.iso g).hom) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.id_comp (M.linearization.iso g).hom, ← tensorHom_comp_tensorHom, tensorHom_id,
      ← Category.id_comp (M.linearization.iso g).hom, ← tensorHom_comp_tensorHom, tensorHom_id,
      Category.id_comp, Category.id_comp]
  rw [reassoc_of% hlhs, δ_natural_left_assoc P iLK.hom M.sheaf.obj, ← tensorHom_id iLK.hom]
  congr 1
  rw [← Category.assoc (((L.linearization.iso g).hom ⊗ₘ _) ⊗ₘ _), associator_naturality,
    Category.assoc, Functor.OplaxMonoidal.associativity_assoc P L.sheaf.obj K.sheaf.obj M.sheaf.obj]
  congr 1
  have hrhs : (P.obj L.sheaf.obj ◁ P.map iKM.inv) ≫
      ((L.linearization.iso g).hom ⊗ₘ
        (P.map iKM.hom ≫ δ P K.sheaf.obj M.sheaf.obj ≫
          ((K.linearization.iso g).hom ⊗ₘ (M.linearization.iso g).hom) ≫ iKM.inv)) =
      (P.obj L.sheaf.obj ◁ δ P K.sheaf.obj M.sheaf.obj) ≫
        ((L.linearization.iso g).hom ⊗ₘ
          ((K.linearization.iso g).hom ⊗ₘ (M.linearization.iso g).hom)) ≫
        (L.sheaf.obj ◁ iKM.inv) := by
    rw [← id_tensorHom (P.obj L.sheaf.obj), tensorHom_comp_tensorHom, Category.id_comp,
      ← Category.assoc (P.map iKM.inv), ← P.map_comp, Iso.inv_hom_id, P.map_id, Category.id_comp,
      ← Category.id_comp (L.linearization.iso g).hom, ← tensorHom_comp_tensorHom, id_tensorHom,
      ← Category.comp_id (L.linearization.iso g).hom, ← tensorHom_comp_tensorHom, id_tensorHom,
      Category.comp_id, Category.id_comp]
  rw [id_tensorHom L.sheaf.obj iKM.inv, ← hrhs, ← δ_natural_right_assoc P L.sheaf.obj iKM.inv]

/-- Equivariant left unit isomorphism `trivial σ ⊗ L ≅ L`. -/
noncomputable def tensorTrivialLeftIso (L : LinearizedInvertibleSheaf σ) :
    tensorProduct (trivial σ) L ≅ L := by
  let i0 := InvertibleSheaf.trivialObjIsoUnit X
  let iT := InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.trivial X) L.sheaf
  refine isoMk (iT ≪≫ (i0 ⊗ᵢ Iso.refl L.sheaf.obj) ≪≫ λ_ L.sheaf.obj) fun g ↦ ?_
  let P := Scheme.Modules.pullback (σ g).asIso.hom
  dsimp only [tensorProduct, trivial, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
  simp only [InvertibleSheaf.Linearization.tensorProduct_iso_hom,
    InvertibleSheaf.Linearization.trivial_iso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% iT.inv_hom_id]; congr 1
  have h1 : (P.map i0.hom ≫ (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom ≫ i0.inv ⊗ₘ
      (L.linearization.iso g).hom) ≫ (i0.hom ⊗ₘ 𝟙 L.sheaf.obj) =
      (P.map i0.hom ▷ P.obj L.sheaf.obj) ≫
        ((Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom ⊗ₘ
          (L.linearization.iso g).hom) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.id_comp (L.linearization.iso g).hom,
      ← tensorHom_comp_tensorHom, tensorHom_id, Category.id_comp]
  rw [reassoc_of% h1, δ_natural_left_assoc P i0.hom L.sheaf.obj, ← tensorHom_id i0.hom]; congr 1
  rw [tensorHom_def_assoc, leftUnitor_naturality, ← Scheme.Modules.pullback_η,
    Functor.OplaxMonoidal.left_unitality_hom_assoc]

/-- Equivariant evaluation isomorphism `L ⊗ L.dual ≅ trivial σ`. -/
noncomputable def tensorDualIso (L : LinearizedInvertibleSheaf σ) :
    tensorProduct L L.dual ≅ trivial σ := by
  let iT := InvertibleSheaf.tensorProductObjIso L.sheaf (InvertibleSheaf.dual L.sheaf)
  let ev := InvertibleSheaf.Linearization.evalObjIso L.sheaf
  let i0 := InvertibleSheaf.trivialObjIsoUnit X
  refine isoMk (iT ≪≫ ev ≪≫ i0.symm) fun g ↦ ?_
  let P := Scheme.Modules.pullback (σ g).asIso.hom
  dsimp only [tensorProduct, dual, trivial, Iso.trans_hom, Iso.symm_hom]
  simp only [InvertibleSheaf.Linearization.tensorProduct_iso_hom,
    InvertibleSheaf.Linearization.trivial_iso_hom, Functor.map_comp, Category.assoc]
  have hc0 : P.map i0.inv ≫ P.map i0.hom = 𝟙 _ := by rw [← P.map_comp, Iso.inv_hom_id, P.map_id]
  rw [reassoc_of% iT.inv_hom_id]; congr 1
  simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
  rw [reassoc_of% hc0]; exact L.linearization.delta_tensor_dual_comp_eval g

/-- Equivariant pullback preserves tensor products up to canonical equivariant isomorphism. -/
noncomputable def pullbackTensorIso {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (L K : LinearizedInvertibleSheaf σ) :
    pullback f hf (L.tensorProduct K) ≅ (pullback f hf L).tensorProduct (pullback f hf K) := by
  let iPB := InvertibleSheaf.tensorProductObjIso
    ((InvertibleSheaf.pullback f).obj L.sheaf) ((InvertibleSheaf.pullback f).obj K.sheaf)
  let eTLK := eqToIso (InvertibleSheaf.pullback_obj_obj f (L.sheaf.tensorProduct K.sheaf))
  let eL := eqToIso (InvertibleSheaf.pullback_obj_obj f L.sheaf)
  let eK := eqToIso (InvertibleSheaf.pullback_obj_obj f K.sheaf)
  refine isoMk (eTLK ≪≫
    (Scheme.Modules.pullback f).mapIso (InvertibleSheaf.tensorProductObjIso L.sheaf K.sheaf) ≪≫
    asIso (δ (Scheme.Modules.pullback f) L.sheaf.obj K.sheaf.obj) ≪≫
    (eL.symm ⊗ᵢ eK.symm) ≪≫ iPB.symm) fun g ↦ ?_
  let PY := Scheme.Modules.pullback (σY g).asIso.hom
  dsimp only [pullback, tensorProduct, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, asIso_hom,
    tensorIso_hom, Iso.symm_hom, eqToIso.inv]
  simp only [InvertibleSheaf.Linearization.pullback_iso_hom,
    InvertibleSheaf.Linearization.tensorProduct_iso_hom, Functor.map_comp, Category.assoc]
  have hcPB : PY.map iPB.inv ≫ PY.map iPB.hom = 𝟙 _ := by
    rw [← PY.map_comp, Iso.inv_hom_id, PY.map_id]
  have hcTLK : eqToHom (InvertibleSheaf.pullback_obj_obj f (L.sheaf.tensorProduct K.sheaf)).symm ≫
      eTLK.hom = 𝟙 _ := by dsimp only [eTLK, eqToIso.hom]; rw [eqToHom_trans, eqToHom_refl]
  have hcLK : (Scheme.Modules.pullback f).map (L.sheaf.tensorProductObjIso K.sheaf).inv ≫
      (Scheme.Modules.pullback f).map (L.sheaf.tensorProductObjIso K.sheaf).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hcPB, reassoc_of% hcTLK, reassoc_of% hcLK]
  dsimp only [PY, iPB, eTLK, eL, eK, eqToIso.hom, eqToIso.inv]
  have hn1 := (Scheme.Modules.pullbackComp (σY g).asIso.hom f).hom.naturality
    (L.sheaf.tensorProductObjIso K.sheaf).hom
  dsimp only [Functor.comp_map] at hn1
  have hn2 := (Scheme.Modules.pullbackCongr (hf g)).hom.naturality
    (L.sheaf.tensorProductObjIso K.sheaf).hom
  have hn3 := (Scheme.Modules.pullbackComp f (σ g).asIso.hom).inv.naturality
    (L.sheaf.tensorProductObjIso K.sheaf).hom
  dsimp only [Functor.comp_map] at hn3
  rw [← reassoc_of% hn3, ← reassoc_of% hn2, ← reassoc_of% hn1]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have heq_δ := δ_natural (Scheme.Modules.pullback (σY g).asIso.hom)
    (eqToHom (InvertibleSheaf.pullback_obj_obj f L.sheaf).symm)
    (eqToHom (InvertibleSheaf.pullback_obj_obj f K.sheaf).symm)
  rw [← reassoc_of% heq_δ, tensorHom_comp_tensorHom_assoc]
  simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simp only [← tensorHom_comp_tensorHom, ← Category.assoc]
  refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_); simp only [Category.assoc]
  rw [← pullbackComp_hom_app_comp_δ_assoc, ← Scheme.Modules.pullbackCongr_hom_app_comp_δ_assoc,
    Scheme.Modules.pullback_comp_δ f (σ g).asIso.hom L.sheaf.obj K.sheaf.obj]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
  dsimp only [Functor.comp_obj]
  rw [id_tensorHom_id, Category.id_comp,
    δ_natural (Scheme.Modules.pullback f) (L.linearization.iso g).hom (K.linearization.iso g).hom]

end LinearizedInvertibleSheaf

end LinearizationDefs

/-! ### Induced Section Representations and Invariant Nonvanishing Loci -/

section LinearizedSections

universe u v
variable {X : Scheme.{u}} {G : Type v} [Group G] {σ : G →* Aut X}

namespace LinearizedInvertibleSheaf

/-- Induced left additive $G$-action on $\Gamma(U, \mathcal{L})$ over a $G$-invariant open
$U \subseteq X$, given by $g \cdot s = \Phi_{g^{-1}}(U)\bigl((\sigma(g^{-1})^* s)|_U\bigr)$. -/
@[instance_reducible]
noncomputable def sectionsDistribMulAction (L : LinearizedInvertibleSheaf σ) {U : X.Opens}
    (hU : U.IsInvariant σ) : DistribMulAction G Γ(L.sheaf.obj, U) :=
  L.toEquivariantModule.sectionsDistribMulAction hU

/-- Explicit action formula for `sectionsDistribMulAction`. -/
theorem sectionsDistribMulAction_smul_def (L : LinearizedInvertibleSheaf σ) {U : X.Opens}
    (hU : U.IsInvariant σ) (g : G) (s : Γ(L.sheaf.obj, U)) :
    let _ := L.sectionsDistribMulAction hU
    g • s = (L.linearization.iso g⁻¹).hom.app U
      ((σ g⁻¹).asIso.hom.pullbackSectionsLE L.sheaf.obj U U (hU.preimage_eq g⁻¹).ge s) :=
  L.toEquivariantModule.sectionsDistribMulAction_smul_def hU g s

/-- Semilinearity of the section $G$-representation over `Scheme.sectionsMulSemiringAction σ hU`:
$g \cdot (r \cdot s) = (g \cdot r) \cdot (g \cdot s)$. -/
theorem smul_section_smul (L : LinearizedInvertibleSheaf σ) {U : X.Opens}
    (hU : U.IsInvariant σ) (g : G) (r : Γ(X, U)) (s : Γ(L.sheaf.obj, U)) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    let _ := L.sectionsDistribMulAction hU
    g • (r • s) = (g • r) • (g • s) :=
  L.toEquivariantModule.smul_section_smul hU g r s

/-- Additive subgroup $\Gamma(U, \mathcal{L})^G$ of $G$-invariant sections of `L` over `U`. -/
noncomputable def fixedSectionsAddSubgroup (L : LinearizedInvertibleSheaf σ) {U : X.Opens}
    (hU : U.IsInvariant σ) : AddSubgroup Γ(L.sheaf.obj, U) :=
  L.toEquivariantModule.fixedSectionsAddSubgroup hU

/-- Carrier set of `L.fixedSectionsAddSubgroup hU` as
`MulAction.fixedPoints G Γ(L.sheaf.obj, U)`. -/
theorem fixedSectionsAddSubgroup_def (L : LinearizedInvertibleSheaf σ) {U : X.Opens}
    (hU : U.IsInvariant σ) :
    let _ := L.sectionsDistribMulAction hU
    (L.fixedSectionsAddSubgroup hU : Set Γ(L.sheaf.obj, U)) =
      MulAction.fixedPoints G Γ(L.sheaf.obj, U) :=
  L.toEquivariantModule.fixedSectionsAddSubgroup_def hU

/-- A section lies in `L.fixedSectionsAddSubgroup hU` iff it is fixed by every `g : G`. -/
@[simp] theorem mem_fixedSectionsAddSubgroup_iff (L : LinearizedInvertibleSheaf σ)
    {U : X.Opens} (hU : U.IsInvariant σ) {s : Γ(L.sheaf.obj, U)} :
    let _ := L.sectionsDistribMulAction hU
    s ∈ L.fixedSectionsAddSubgroup hU ↔ ∀ g : G, g • s = s :=
  L.toEquivariantModule.mem_fixedSectionsAddSubgroup_iff hU

/-- Module structure on invariant sections $\Gamma(U, \mathcal{L})^G$ over the invariant ring
$\Gamma(U, \mathcal{O}_X)^G = \mathrm{FixedPoints.subring}\,\Gamma(X, U)\,G$. -/
@[instance_reducible]
noncomputable def fixedSectionsModule (L : LinearizedInvertibleSheaf σ) {U : X.Opens}
    (hU : U.IsInvariant σ) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    Module (FixedPoints.subring Γ(X, U) G) (L.fixedSectionsAddSubgroup hU) :=
  L.toEquivariantModule.fixedSectionsModule hU

/-- Scalar multiplication in `fixedSectionsModule` agrees with underlying section scaling. -/
theorem fixedSectionsModule_smul_val (L : LinearizedInvertibleSheaf σ) {U : X.Opens}
    (hU : U.IsInvariant σ)
    (r : let _ := Scheme.sectionsMulSemiringAction σ hU; FixedPoints.subring Γ(X, U) G)
    (s : L.fixedSectionsAddSubgroup hU) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    let _ := L.fixedSectionsModule hU
    ((r • s : L.fixedSectionsAddSubgroup hU) : Γ(L.sheaf.obj, U)) = r.1 • s.1 :=
  L.toEquivariantModule.fixedSectionsModule_smul_val hU r s

/-- Equivariance of nonvanishing loci under the induced $G$-action:
$X_{g \cdot s} = \sigma(g^{-1})^{-1}(X_s)$. -/
theorem nonvanishingLocus_smul_section (L : LinearizedInvertibleSheaf σ) {U : X.Opens}
    (hU : U.IsInvariant σ) (g : G) (s : Γ(L.sheaf.obj, U)) :
    let _ := L.sectionsDistribMulAction hU
    L.sheaf.obj.nonvanishingLocus (g • s) =
      (σ g⁻¹).asIso.hom ⁻¹ᵁ L.sheaf.obj.nonvanishingLocus s := by
  dsimp only; let _ := L.sectionsDistribMulAction hU
  rw [sectionsDistribMulAction_smul_def,
    Scheme.Modules.nonvanishingLocus_hom_app (L.linearization.iso g⁻¹),
    Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, inf_eq_right]
  calc (σ g⁻¹).asIso.hom ⁻¹ᵁ L.sheaf.obj.nonvanishingLocus s
      ≤ (σ g⁻¹).asIso.hom ⁻¹ᵁ U :=
        Scheme.Hom.preimage_mono _ (L.sheaf.obj.nonvanishingLocus_le s)
    _ = U := hU.preimage_eq g⁻¹

/-- Direct-image form of nonvanishing locus equivariance: $X_{g \cdot s} = \sigma(g)(X_s)$. -/
theorem nonvanishingLocus_smul_section_eq_image (L : LinearizedInvertibleSheaf σ) {U : X.Opens}
    (hU : U.IsInvariant σ) (g : G) (s : Γ(L.sheaf.obj, U)) :
    let _ := L.sectionsDistribMulAction hU
    L.sheaf.obj.nonvanishingLocus (g • s) =
      (σ g).asIso.hom ''ᵁ L.sheaf.obj.nonvanishingLocus s := by
  dsimp only; let _ := L.sectionsDistribMulAction hU
  rw [L.nonvanishingLocus_smul_section hU g s, map_inv, Aut.inv_asIso, Iso.symm_hom,
    Scheme.Hom.inv_preimage]

/-- If a local section $s \in \Gamma(U, \mathcal{L})$ is semi-invariant up to local units
($\forall g \in G,\; \exists u \in \Gamma(U, \mathcal{O}_X)^\times,\; g \cdot s = u \cdot s$),
then its nonvanishing locus $X_s$ is $G$-invariant. -/
theorem isInvariant_nonvanishingLocus_of_semiInvariant (L : LinearizedInvertibleSheaf σ)
    {U : X.Opens} (hU : U.IsInvariant σ) (s : Γ(L.sheaf.obj, U))
    (hs : let _ := L.sectionsDistribMulAction hU
      ∀ g : G, ∃ u : Γ(X, U)ˣ, g • s = (u : Γ(X, U)) • s) :
    (L.sheaf.obj.nonvanishingLocus s).IsInvariant σ := by
  let _ := L.sectionsDistribMulAction hU
  refine Scheme.Opens.isInvariant_iff.mpr fun g ↦ ?_
  have hpre := L.nonvanishingLocus_smul_section hU g⁻¹ s; rw [inv_inv] at hpre
  obtain ⟨u, hu⟩ := hs g⁻¹
  rw [← hpre, hu, Scheme.Modules.nonvanishingLocus_smul, X.basicOpen_of_isUnit u.isUnit]
  exact inf_eq_right.mpr (L.sheaf.obj.nonvanishingLocus_le s)

/-- If $s \in \Gamma(U, \mathcal{L})^G$ is $G$-invariant, then $X_s$ is $G$-invariant. -/
theorem isInvariant_nonvanishingLocus_of_fixed (L : LinearizedInvertibleSheaf σ)
    {U : X.Opens} (hU : U.IsInvariant σ) (s : Γ(L.sheaf.obj, U))
    (hs : let _ := L.sectionsDistribMulAction hU; ∀ g : G, g • s = s) :
    (L.sheaf.obj.nonvanishingLocus s).IsInvariant σ :=
  L.isInvariant_nonvanishingLocus_of_semiInvariant hU s fun g ↦
    ⟨1, by rw [Units.val_one, one_smul]; exact hs g⟩

end LinearizedInvertibleSheaf

end LinearizedSections

/-! ### Domain-Authentic Non-Vacuity Witness on $\mathrm{Spec}\,\mathbb{Z}$ -/

section NontrivialWitnesses

/-- Domain-authentic non-vacuity witness: under the trivial action of `Multiplicative ℤ` on
$\mathrm{Spec}\,\mathbb{Z}$, the invariant global section subgroup
$\Gamma(\mathrm{Spec}\,\mathbb{Z}, \mathcal{O}_{\mathrm{Spec}\,\mathbb{Z}})^{\mathbb{Z}}$ of
`LinearizedInvertibleSheaf.unit` is nontrivial. -/
theorem LinearizedInvertibleSheaf.nontrivial_fixedSectionsAddSubgroup_unit_specInt :
    let σ : Multiplicative ℤ →* Aut (Spec (.of ℤ)) := 1
    Nontrivial
      ((LinearizedInvertibleSheaf.unit σ).fixedSectionsAddSubgroup
        (Scheme.Opens.IsInvariant.top σ)) := by
  dsimp only
  let σ : Multiplicative ℤ →* Aut (Spec (.of ℤ)) := 1
  let htop := Scheme.Opens.IsInvariant.top σ
  let _ := Scheme.sectionsMulSemiringAction σ htop
  let _ := (LinearizedInvertibleSheaf.unit σ).sectionsDistribMulAction htop
  let s : Γ((LinearizedInvertibleSheaf.unit σ).sheaf.obj, ⊤) :=
    Scheme.Modules.EquivariantModule.unitSectionsLinearEquiv σ ⊤ 1
  have hs : s ∈ (LinearizedInvertibleSheaf.unit σ).fixedSectionsAddSubgroup htop :=
    (mem_fixedSectionsAddSubgroup_iff _ htop).mpr fun g ↦
      (Scheme.Modules.EquivariantModule.unit_sectionsDistribMulAction_smul htop g 1).trans
        (by rw [smul_one])
  refine ⟨⟨⟨s, hs⟩, 0, fun h ↦ ?_⟩⟩
  have h10 : (1 : Γ(Spec (.of ℤ), ⊤)) = 0 :=
    (Scheme.Modules.EquivariantModule.unitSectionsLinearEquiv σ ⊤).injective
      ((congrArg Subtype.val h).trans (map_zero _).symm)
  have hz : (1 : ℤ) = 0 := by
    simpa only [map_one, map_zero] using
      congrArg (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv h10
  exact one_ne_zero hz

end NontrivialWitnesses

end TauCeti.AlgebraicGeometry
