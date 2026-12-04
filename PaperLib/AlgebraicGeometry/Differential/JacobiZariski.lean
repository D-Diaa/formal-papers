module

public import PaperLib.AlgebraicGeometry.Differential.BaseChange
public import PaperLib.AlgebraicGeometry.Differential.UnramifiedEtale

import TauCeti.RingTheory.Kaehler.FormallyEtale

/-!
# Functoriality Coherence and the Jacobi–Zariski First Fundamental Sequence

Given composable morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ S`, the canonical pullback morphism
`differentialsPullback f g` (`ψ_{f,g} : f^* Ω_{Y/S} ⟶ Ω_{X/S}`) and relative projection
`differentialsProj f g` (`π_{f,g} : Ω_{X/S} ⟶ Ω_{X/Y}`) assemble into the Jacobi–Zariski sequence
of `𝒪_X`-modules `f^* Ω_{Y/S} ⟶ Ω_{X/S} ⟶ Ω_{X/Y} ⟶ 0`.

We prove identity and composition coherences (`differentialsPullback_id_left`,
`pullbackComp_hom_app_comp_differentialsPullback`,
`differentialsCongr_comp_differentialsProj_comp`),
right exactness of `jacobiZariskiShortComplex f g` (`isColimitCoforkJacobiZariski`,
`exact_jacobiZariskiShortComplex`), short exactness and Zariski-local splitting under smoothness,
invertibility and the converse Jacobian/étale criterion (`etale_iff_isIso_differentialsPullback`),
and explicit non-vacuity witnesses on `𝔸²_ℤ ⟶ 𝔸¹_ℤ ⟶ Spec ℤ` and `Spec ℤ[X][1/2] ⟶ 𝔸¹_ℤ ⟶ Spec ℤ`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.differentialsPullback_id_left`,
  `AlgebraicGeometry.Scheme.Hom.isIso_differentialsPullback_id_left`,
  `AlgebraicGeometry.Scheme.Hom.differentialsProj_id_left`,
  `AlgebraicGeometry.Scheme.Hom.differentialsProj_id_right`,
  `AlgebraicGeometry.Scheme.Hom.isIso_differentialsProj_id_right`,
  `AlgebraicGeometry.Scheme.Hom.pullbackComp_hom_app_comp_differentialsPullback`,
  `AlgebraicGeometry.Scheme.Hom.differentialsPullback_comp`,
  `AlgebraicGeometry.Scheme.Hom.differentialsProj_comp_differentialsProj`,
  `AlgebraicGeometry.Scheme.Hom.differentialsCongr_comp_differentialsProj_comp`:
  identity and pseudofunctorial composition coherences.
* `AlgebraicGeometry.Scheme.Hom.jacobiZariskiShortComplex`,
  `AlgebraicGeometry.Scheme.Hom.epi_differentialsProj`,
  `AlgebraicGeometry.Scheme.Hom.isColimitCoforkJacobiZariski`,
  `AlgebraicGeometry.Scheme.Hom.exact_jacobiZariskiShortComplex`,
  `AlgebraicGeometry.Scheme.Hom.cokernelDifferentialsPullbackIso`,
  `AlgebraicGeometry.Scheme.Hom.isZero_differentials_of_epi_differentialsPullback`:
  right exactness and cokernel identification for the first fundamental sequence.
* `AlgebraicGeometry.Scheme.Hom.mono_differentialsPullback_of_forall_formallySmooth_stalkMap`,
  `AlgebraicGeometry.Scheme.Hom.mono_differentialsPullback_of_smooth`,
  `AlgebraicGeometry.Scheme.Hom.shortExact_jacobiZariskiShortComplex`,
  `AlgebraicGeometry.Scheme.Hom.exists_open_splitting_jacobiZariskiShortComplex`:
  short exactness and Zariski-local splitting under smoothness.
* `AlgebraicGeometry.Scheme.Hom.isIso_differentialsPullback_iff_of_forall_formallySmooth_stalkMap`,
  `AlgebraicGeometry.Scheme.Hom.isIso_differentialsPullback_of_forall_formallyEtale_stalkMap`,
  `AlgebraicGeometry.Scheme.Hom.isIso_differentialsPullback_of_etale`,
  `AlgebraicGeometry.Scheme.Hom.differentialsPullbackEtaleIso`,
  `AlgebraicGeometry.Scheme.Hom.etale_of_isIso_differentialsPullback`,
  `AlgebraicGeometry.Scheme.Hom.etale_iff_isIso_differentialsPullback`:
  étale pullback isomorphism and smooth-tower converse criterion.
* `AlgebraicGeometry.Scheme.Hom.affinePlaneTower_jacobiZariski_witness`,
  `AlgebraicGeometry.Scheme.Hom.affineLineLocalizationAwayTwo_etale_witness`:
  non-vacuity and non-tautology witnesses on `𝔸²_ℤ ⟶ 𝔸¹_ℤ ⟶ Spec ℤ` and
  `Spec ℤ[X][1/2] ⟶ 𝔸¹_ℤ ⟶ Spec ℤ`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom
universe u
noncomputable section

/-! ### Part 1: Identity, composition, and zero-composite coherences -/

section Coherence

/-- Along `𝟙 Y`, `differentialsPullback (𝟙 Y) g` agrees with `(Scheme.Modules.pullbackId Y).hom`
followed by congruence along `𝟙 Y ≫ g = g`. -/
@[reassoc] theorem differentialsPullback_id_left {Y S : Scheme.{u}} (g : Y ⟶ S) :
    differentialsPullback (𝟙 Y) g = (Scheme.Modules.pullbackId Y).hom.app g.differentials ≫
      (differentialsCongr (Category.id_comp g).symm).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y)).homEquiv _ _).injective
  apply g.differentials_hom_ext; intro V b
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y)).homEquiv _ _
      ((Scheme.Modules.pullbackId Y).hom.app g.differentials) =
      (Scheme.Modules.pushforwardId Y).inv.app g.differentials := by
    rw [Adjunction.homEquiv_unit, ← CategoryTheory.unit_conjugateEquiv Adjunction.id,
      Scheme.Modules.conjugateEquiv_pullbackId_hom]; simp
  rw [pullbackPushforwardAdjunction_homEquiv_differentialsPullback_app_d (𝟙 Y) g b,
    Adjunction.homEquiv_naturality_right, hu]
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app]
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm
  rw [show ((Scheme.Modules.pushforwardId Y).inv.app g.differentials).app V
      (g.universalDerivation.d b) = g.universalDerivation.d b from rfl]
  exact (congrArg (𝟙 Y ≫ g).universalDerivation.d (rfl : (𝟙 Y : Y ⟶ Y).app V b = b)).trans
    (differentialsCongr_hom_app_d (Category.id_comp g).symm (U := V) b).symm

/-- Along the identity morphism `𝟙 Y`, `differentialsPullback (𝟙 Y) g` is an isomorphism. -/
instance isIso_differentialsPullback_id_left {Y S : Scheme.{u}} (g : Y ⟶ S) :
    IsIso (differentialsPullback (𝟙 Y) g) := by rw [differentialsPullback_id_left]; infer_instance

/-- Along the identity morphism `𝟙 Y`, the relative projection `differentialsProj (𝟙 Y) g` is
zero. -/
@[simp, grind =] lemma differentialsProj_id_left {Y S : Scheme.{u}} (g : Y ⟶ S) :
    differentialsProj (𝟙 Y) g = 0 :=
  ((𝟙 Y : Y ⟶ Y).isZero_differentials_of_formallyUnramified).eq_of_tgt _ _

/-- When the base is `𝟙 Y`, `differentialsProj f (𝟙 Y)` is congruence along `f ≫ 𝟙 Y = f`. -/
@[simp, grind =] lemma differentialsProj_id_right {X Y : Scheme.{u}} (f : X ⟶ Y) :
    differentialsProj f (𝟙 Y) = (differentialsCongr (Category.comp_id f)).hom := by ext U a; simp

/-- When the second morphism is `𝟙 Y`, `differentialsProj f (𝟙 Y)` is an isomorphism. -/
instance isIso_differentialsProj_id_right {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsIso (differentialsProj f (𝟙 Y)) := by rw [differentialsProj_id_right]; infer_instance

/-- Pseudofunctorial composition coherence for `differentialsPullback` across `Z ⟶ X ⟶ Y ⟶ S`. -/
@[reassoc] theorem pullbackComp_hom_app_comp_differentialsPullback {Z X Y S : Scheme.{u}}
    (h : Z ⟶ X) (f : X ⟶ Y) (g : Y ⟶ S) :
    (Scheme.Modules.pullbackComp h f).hom.app g.differentials ≫ differentialsPullback (h ≫ f) g =
      (Scheme.Modules.pullback h).map (differentialsPullback f g) ≫
        differentialsPullback h (f ≫ g) ≫ (differentialsCongr (Category.assoc h f g).symm).hom := by
  have hsq₁ : h ≫ (f ≫ g) = ((h ≫ f) ≫ g) ≫ 𝟙 S :=
    (Category.assoc h f g).symm.trans (Category.comp_id ((h ≫ f) ≫ g)).symm
  have hsq : (h ≫ f) ≫ g = ((h ≫ f) ≫ g) ≫ (𝟙 S ≫ 𝟙 S) := by simp
  have hp := differentialsBaseChange_paste_horiz (Category.comp_id (f ≫ g)).symm hsq₁ hsq
  have hb₁ : differentialsBaseChange hsq₁ =
      differentialsPullback h (f ≫ g) ≫ (differentialsCongr (Category.assoc h f g).symm).hom := by
    rw [differentialsBaseChange_eq_comp, differentialsProj_id_right, differentialsCongr_trans]
  have hb : differentialsBaseChange hsq = differentialsPullback (h ≫ f) g :=
    pullback_differentials_hom_ext fun V b ↦
      (differentialsBaseChange_app_pullbackSections_d hsq V b).trans
        (differentialsPullback_app_pullbackSections_d (h ≫ f) g V b).symm
  rwa [hb, hb₁, ← differentialsPullback_def] at hp

/-- Factorization of `differentialsPullback (h ≫ f) g` via `pullbackComp`. -/
@[reassoc] theorem differentialsPullback_comp {Z X Y S : Scheme.{u}}
    (h : Z ⟶ X) (f : X ⟶ Y) (g : Y ⟶ S) :
    differentialsPullback (h ≫ f) g = (Scheme.Modules.pullbackComp h f).inv.app g.differentials ≫
      (Scheme.Modules.pullback h).map (differentialsPullback f g) ≫
      differentialsPullback h (f ≫ g) ≫ (differentialsCongr (Category.assoc h f g).symm).hom := by
  rw [← cancel_epi ((Scheme.Modules.pullbackComp h f).hom.app g.differentials),
    pullbackComp_hom_app_comp_differentialsPullback, Iso.hom_inv_id_app_assoc]

/-- Composing two relative projections `differentialsProj (h ≫ f) g` and `differentialsProj h f`
equals `differentialsProj h (f ≫ g)` up to congruence along `(h ≫ f) ≫ g = h ≫ (f ≫ g)`. -/
@[simp, reassoc, grind =] lemma differentialsProj_comp_differentialsProj {Z X Y S : Scheme.{u}}
    (h : Z ⟶ X) (f : X ⟶ Y) (g : Y ⟶ S) :
    differentialsProj (h ≫ f) g ≫ differentialsProj h f =
      (differentialsCongr (Category.assoc h f g).symm).hom ≫ differentialsProj h (f ≫ g) := by
  apply ((h ≫ f) ≫ g).differentials_hom_ext; intro W c
  have hL := Scheme.Modules.Hom.comp_val_app_apply (differentialsProj (h ≫ f) g)
    (differentialsProj h f) W (((h ≫ f) ≫ g).universalDerivation.d c)
  have hR := Scheme.Modules.Hom.comp_val_app_apply
    (differentialsCongr (Category.assoc h f g).symm).hom (differentialsProj h (f ≫ g)) W
    (((h ≫ f) ≫ g).universalDerivation.d c)
  change (differentialsProj (h ≫ f) g ≫ differentialsProj h f).val.app (op W) _ =
    ((differentialsCongr (Category.assoc h f g).symm).hom ≫ differentialsProj h (f ≫ g)).val.app
      (op W) _
  rw [hL, hR]
  exact (congrArg ((differentialsProj h f).app W)
    (differentialsProj_app_d (h ≫ f) g c)).trans ((differentialsProj_app_d h f c).trans
      ((congrArg ((differentialsProj h (f ≫ g)).app W)
        (differentialsCongr_hom_app_d (Category.assoc h f g).symm c)).trans
          (differentialsProj_app_d h (f ≫ g) c)).symm)

/-- Composition coherence for `differentialsProj` across `h : Z ⟶ X`, `f : X ⟶ Y`, `g : Y ⟶ S`. -/
@[reassoc] theorem differentialsCongr_comp_differentialsProj_comp {Z X Y S : Scheme.{u}}
    (h : Z ⟶ X) (f : X ⟶ Y) (g : Y ⟶ S) :
    (differentialsCongr (Category.assoc h f g)).hom ≫
        differentialsProj (h ≫ f) g ≫ differentialsProj h f =
      differentialsProj h (f ≫ g) := by
  apply (h ≫ (f ≫ g)).differentials_hom_ext; intro W c
  have h1 := Scheme.Modules.Hom.comp_val_app_apply (differentialsCongr (Category.assoc h f g)).hom
    (differentialsProj (h ≫ f) g ≫ differentialsProj h f) W ((h ≫ (f ≫ g)).universalDerivation.d c)
  have h2 := Scheme.Modules.Hom.comp_val_app_apply (differentialsProj (h ≫ f) g)
    (differentialsProj h f) W (((h ≫ f) ≫ g).universalDerivation.d c)
  change ((differentialsCongr (Category.assoc h f g)).hom ≫
    (differentialsProj (h ≫ f) g ≫ differentialsProj h f)).val.app (op W) _ = _
  rw [h1]
  exact (congrArg ((differentialsProj (h ≫ f) g ≫ differentialsProj h f).app W)
    (differentialsCongr_hom_app_d (Category.assoc h f g) c)).trans
      (h2.trans ((congrArg ((differentialsProj h f).app W)
        (differentialsProj_app_d (h ≫ f) g c)).trans
          ((differentialsProj_app_d h f c).trans (differentialsProj_app_d h (f ≫ g) c).symm)))

/-- The Jacobi–Zariski short complex `f^* Ω_{Y/S} ⟶ Ω_{X/S} ⟶ Ω_{X/Y}` in `X.Modules`. -/
@[expose] def jacobiZariskiShortComplex {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    ShortComplex X.Modules :=
  ShortComplex.mk (differentialsPullback f g) (differentialsProj f g)
    (differentialsPullback_comp_differentialsProj f g)

/-- Definitional unfolding of `jacobiZariskiShortComplex f g`. -/
lemma jacobiZariskiShortComplex_def {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    jacobiZariskiShortComplex f g = ShortComplex.mk (differentialsPullback f g)
      (differentialsProj f g) (differentialsPullback_comp_differentialsProj f g) := by rfl

/-- The first object of `jacobiZariskiShortComplex f g` is `f^* Ω_{Y/S}`. -/
@[simp, grind =] lemma jacobiZariskiShortComplex_X₁ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    (jacobiZariskiShortComplex f g).X₁ = (Scheme.Modules.pullback f).obj g.differentials := by rfl

/-- The middle object of `jacobiZariskiShortComplex f g` is `Ω_{X/S}`. -/
@[simp, grind =] lemma jacobiZariskiShortComplex_X₂ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    (jacobiZariskiShortComplex f g).X₂ = (f ≫ g).differentials := by rfl

/-- The third object of `jacobiZariskiShortComplex f g` is `Ω_{X/Y}`. -/
@[simp, grind =] lemma jacobiZariskiShortComplex_X₃ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    (jacobiZariskiShortComplex f g).X₃ = f.differentials := by rfl

/-- The left morphism of `jacobiZariskiShortComplex f g` is `differentialsPullback f g`. -/
@[simp, grind =] lemma jacobiZariskiShortComplex_f {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    (jacobiZariskiShortComplex f g).f = differentialsPullback f g := by rfl

/-- The right morphism of `jacobiZariskiShortComplex f g` is `differentialsProj f g`. -/
@[simp, grind =] lemma jacobiZariskiShortComplex_g {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    (jacobiZariskiShortComplex f g).g = differentialsProj f g := by rfl

end Coherence

/-! ### Part 2: First fundamental right-exact sequence of relative differentials -/

section FirstFundamentalSequence

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)

/-- The canonical relative projection `differentialsProj f g` is an epimorphism. -/
instance epi_differentialsProj : Epi (differentialsProj f g) where
  left_cancellation {_} α β h := f.differentials_hom_ext fun U a ↦ by
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, differentialsProj_app_d]
      using ConcreteCategory.congr_hom (congrArg (fun k ↦ k.app U) h)
        ((f ≫ g).universalDerivation.d a)

/-- Universal property of `f.differentials` as the cokernel of `differentialsPullback f g`. -/
def isColimitCoforkJacobiZariski : IsColimit (CokernelCofork.ofπ (differentialsProj f g)
    (differentialsPullback_comp_differentialsProj f g)) :=
  CokernelCofork.IsColimit.ofπ (differentialsProj f g)
    (differentialsPullback_comp_differentialsProj f g)
    (fun {M} φ hφ ↦ (f.differentialsHomEquiv M).symm
      (Derivation.mk' (fun {_} ↦ ((f ≫ g).differentialsHomEquiv M φ).d)
        (fun a b ↦ ((f ≫ g).differentialsHomEquiv M φ).d_mul a b)
        (fun i a ↦ ((f ≫ g).differentialsHomEquiv M φ).d_map i a)
        (fun {V} b ↦ by
          rw [differentialsHomEquiv_apply, Derivation.postcomp_d,
            ← differentialsPullback_app_pullbackSections_d f g V b, ← ConcreteCategory.comp_apply,
            ← Scheme.Modules.Hom.comp_app, hφ, Scheme.Modules.Hom.zero_app]; rfl)))
    (fun {M} φ _ ↦ (f ≫ g).differentials_hom_ext fun U a ↦ by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, differentialsProj_app_d,
        differentialsHomEquiv_symm_app_d, Derivation.mk'_d, differentialsHomEquiv_apply,
        Derivation.postcomp_d])
    (fun {M} φ _ m hm ↦ f.differentials_hom_ext fun U a ↦ by
      rw [differentialsHomEquiv_symm_app_d, Derivation.mk'_d, differentialsHomEquiv_apply,
        Derivation.postcomp_d, ← hm, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        differentialsProj_app_d])

/-- First fundamental exact sequence: `jacobiZariskiShortComplex f g` is exact. -/
theorem exact_jacobiZariskiShortComplex : (jacobiZariskiShortComplex f g).Exact :=
  ShortComplex.exact_of_g_is_cokernel (jacobiZariskiShortComplex f g)
    (isColimitCoforkJacobiZariski f g)

/-- Canonical isomorphism `cokernel (differentialsPullback f g) ≅ f.differentials`. -/
def cokernelDifferentialsPullbackIso : cokernel (differentialsPullback f g) ≅ f.differentials :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit (parallelPair (differentialsPullback f g) 0))
    (isColimitCoforkJacobiZariski f g)

/-- Definitional unfolding of `cokernelDifferentialsPullbackIso f g`. -/
lemma cokernelDifferentialsPullbackIso_def :
    cokernelDifferentialsPullbackIso f g = IsColimit.coconePointUniqueUpToIso
      (colimit.isColimit (parallelPair (differentialsPullback f g) 0))
      (isColimitCoforkJacobiZariski f g) := by rfl

/-- Composing the cokernel projection with `(cokernelDifferentialsPullbackIso f g).hom` recovers
`differentialsProj f g`. -/
@[simp, reassoc, grind =] lemma cokernel_π_comp_cokernelDifferentialsPullbackIso_hom :
    cokernel.π (differentialsPullback f g) ≫ (cokernelDifferentialsPullbackIso f g).hom =
      differentialsProj f g :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (parallelPair (differentialsPullback f g) 0))
    (isColimitCoforkJacobiZariski f g) WalkingParallelPair.one

/-- Composing `differentialsProj f g` with `(cokernelDifferentialsPullbackIso f g).inv` recovers
the cokernel projection `cokernel.π (differentialsPullback f g)`. -/
@[simp, reassoc, grind =] lemma differentialsProj_comp_cokernelDifferentialsPullbackIso_inv :
    differentialsProj f g ≫ (cokernelDifferentialsPullbackIso f g).inv =
      cokernel.π (differentialsPullback f g) :=
  IsColimit.comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit (parallelPair (differentialsPullback f g) 0))
    (isColimitCoforkJacobiZariski f g) WalkingParallelPair.one

/-- If `differentialsPullback f g` is an epimorphism, then `f.differentials` is zero. -/
theorem isZero_differentials_of_epi_differentialsPullback [Epi (differentialsPullback f g)] :
    IsZero f.differentials := by
  have h0 : differentialsProj f g = 0 := (cancel_epi (differentialsPullback f g)).mp (by simp)
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (differentialsProj f g), h0, comp_zero, zero_comp]

end FirstFundamentalSequence

/-! ### Part 3: Smooth short exactness, local splitting, and étale pullback criteria -/

section SmoothAndEtale

private lemma kaehlerTensor_linearMap_ext {R A B M : Type*}
    [CommRing R] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra R A] [Algebra A B] [Module B M] {L₁ L₂ : B ⊗[A] Ω[A⁄R] →ₗ[B] M}
    (h : ∀ a : A, L₁ (1 ⊗ₜ[A] KaehlerDifferential.D R A a) =
      L₂ (1 ⊗ₜ[A] KaehlerDifferential.D R A a)) : L₁ = L₂ := by
  ext x; refine TensorProduct.inductionOn x (fun b w ↦ ?_) fun _ _ hx hy ↦ by simp [hx, hy]
  rw [TensorProduct.tmul_eq_smul_one_tmul, L₁.map_smul, L₂.map_smul]; congr 1
  have hw : w ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [TensorProduct.tmul_add, h₁, h₂]) (fun a u _ hu ↦ ?_) hw
  · rintro _ ⟨a, rfl⟩; exact h a
  · rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      TensorProduct.tmul_eq_smul_one_tmul (algebraMap A B a), L₁.map_smul, L₂.map_smul, hu]

private lemma mapBaseChange_injective_of_formallySmooth {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [Algebra.FormallySmooth A B] :
    Function.Injective (KaehlerDifferential.mapBaseChange R A B) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B x).mp hx
  rw [Subsingleton.elim y 0, map_zero]; exact Submodule.zero_mem _

private lemma mapBaseChange_injective_of_forall_atPrime {R A B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B]
    (hsm : ∀ (Q : Ideal B) [Q.IsPrime],
      let P := Ideal.comap (algebraMap A B) Q; let _ : Q.LiesOver P := ⟨rfl⟩
      let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) :=
        Localization.AtPrime.algebraOfLiesOver P Q
      Algebra.FormallySmooth (Localization.AtPrime P) (Localization.AtPrime Q)) :
    Function.Injective (KaehlerDifferential.mapBaseChange R A B) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro ω hω
  rw [LinearMap.mem_ker] at hω; rw [Submodule.mem_bot]
  have hloc (Q : Ideal B) [Q.IsMaximal] :
      IsLocalizedModule Q.primeCompl
        (TensorProduct.mk B (Localization.AtPrime Q) (B ⊗[A] Ω[A⁄R]) 1) :=
    (isLocalizedModule_iff_isBaseChange Q.primeCompl (Localization.AtPrime Q) _).mpr
      (TensorProduct.isBaseChange B (B ⊗[A] Ω[A⁄R]) (Localization.AtPrime Q))
  refine @Module.eq_zero_of_localization_maximal B (B ⊗[A] Ω[A⁄R]) _ _ _
    (fun Q _ ↦ Localization.AtPrime Q ⊗[B] (B ⊗[A] Ω[A⁄R])) _ _
    (fun Q _ ↦ TensorProduct.mk B (Localization.AtPrime Q) (B ⊗[A] Ω[A⁄R]) 1) hloc ω fun Q _ ↦ ?_
  let P := Ideal.comap (algebraMap A B) Q
  have _ : P.IsPrime := Ideal.comap_isPrime (algebraMap A B) Q; let _ : Q.LiesOver P := ⟨rfl⟩
  let A_P := Localization.AtPrime P; let B_Q := Localization.AtPrime Q
  let _ : Algebra A_P B_Q := Localization.AtPrime.algebraOfLiesOver P Q
  have _ : IsScalarTower R A_P B_Q := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A B_Q, IsScalarTower.algebraMap_apply R A A_P,
      ← IsScalarTower.algebraMap_apply A A_P B_Q]
  have _ : Algebra.FormallyEtale A A_P := Algebra.FormallyEtale.of_isLocalization P.primeCompl
  have _ : Algebra.FormallyEtale B B_Q := Algebra.FormallyEtale.of_isLocalization Q.primeCompl
  have _ : Algebra.FormallySmooth A_P B_Q := hsm Q
  let cB := TensorProduct.AlgebraTensorModule.cancelBaseChange A B B_Q B_Q Ω[A⁄R]
  let e₁ : B_Q ⊗[A] Ω[A⁄R] ≃ₗ[B_Q] B_Q ⊗[A_P] Ω[A_P⁄R] :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A A_P B_Q B_Q Ω[A⁄R]).symm.trans
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A A_P).baseChange A_P B_Q)
  let e₂ : B_Q ⊗[B] Ω[B⁄R] ≃ₗ[B_Q] Ω[B_Q⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B B_Q
  have hL : KaehlerDifferential.mapBaseChange R A_P B_Q ∘ₗ e₁.toLinearMap =
      e₂.toLinearMap ∘ₗ (KaehlerDifferential.mapBaseChange R A B).baseChange B_Q ∘ₗ
        cB.symm.toLinearMap :=
    kaehlerTensor_linearMap_ext fun a ↦ by
      simp [e₁, e₂, cB, KaehlerDifferential.mapBaseChange_tmul,
        ← IsScalarTower.algebraMap_apply A A_P B_Q, IsScalarTower.algebraMap_apply A B B_Q]
  apply (cB.trans e₁).injective; rw [map_zero]
  apply mapBaseChange_injective_of_formallySmooth (R := R) (A := A_P) (B := B_Q)
  simpa [cB, hω] using LinearMap.congr_fun hL (cB (1 ⊗ₜ[B] ω))

private lemma mono_of_injective_app_top_of_isAffine {X : Scheme.{u}} [IsAffine X]
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    (hinj : Function.Injective (φ.app ⊤)) : Mono φ := by
  have hX : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  have hbasic (r : Γ(X, ⊤)) : Function.Injective (φ.app (X.basicOpen r)) := by
    rw [← AddMonoidHom.ker_eq_bot_iff (φ.app (X.basicOpen r)).hom, eq_bot_iff]
    intro s hs; change φ.app (X.basicOpen r) s = 0 at hs
    have _ := M.isLocalizedModule_basicOpenRestrict hX r
    have _ := N.isLocalizedModule_basicOpenRestrict hX r
    obtain ⟨⟨m, c⟩, hmc⟩ := IsLocalizedModule.surj (Submonoid.powers r) (M.basicOpenRestrict r) s
    have hnat := ConcreteCategory.congr_hom
      (φ.mapPresheaf.naturality (homOfLE (X.basicOpen_le r)).op) m
    simp only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] at hnat
    have hφm : N.basicOpenRestrict r (φ.app ⊤ m) = N.basicOpenRestrict r 0 := by
      rw [map_zero, Scheme.Modules.basicOpenRestrict_apply, ← hnat,
        ← Scheme.Modules.basicOpenRestrict_apply, ← hmc, Submonoid.smul_def,
        Scheme.Modules.basicOpen_smul_def, φ.app_smul, hs, smul_zero]
    obtain ⟨d, hd⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers r)
      (f := N.basicOpenRestrict r) hφm
    rw [smul_zero, Submonoid.smul_def, ← φ.app_smul] at hd
    have hdm : d.1 • m = 0 := hinj (hd.trans (map_zero (φ.app ⊤).hom).symm)
    have hdc : (d * c) • s = 0 := by
      rw [mul_smul, hmc, Submonoid.smul_def, ← LinearMap.map_smul, hdm, map_zero]
    exact (IsLocalizedModule.map_units (M.basicOpenRestrict r) (d * c)).smul_left_cancel.mp
      (hdc.trans (smul_zero _).symm)
  refine ⟨fun {_} α β h ↦ ?_⟩; ext U z
  have hs : φ.app U (α.app U z) = φ.app U (β.app U z) := by
    simpa [Scheme.Modules.Hom.comp_app] using
      ConcreteCategory.congr_hom (congrArg (fun k ↦ k.app U) h) z
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hx ↦ ?_
  obtain ⟨r, hrU, hxr⟩ := hX.exists_basicOpen_le ⟨x, hx⟩ (Opens.mem_top x)
  exact ⟨X.basicOpen r, hrU, hxr, hbasic r
    ((PresheafOfModules.naturality_apply φ.val (homOfLE hrU).op (α.app U z)).trans
      ((congrArg (N.presheaf.map (homOfLE hrU).op) hs).trans
        (PresheafOfModules.naturality_apply φ.val (homOfLE hrU).op (β.app U z)).symm))⟩

private lemma formallySmooth_atPrime_congr {A B : Type u} [CommRing A] [CommRing B]
    {φ₁ φ₂ : A →+* B} (hφ : φ₁ = φ₂) {p₁ p₂ : Ideal A} (hp : p₁ = p₂)
    {q₁ q₂ : Ideal B} (hq : q₁ = q₂) [p₁.IsPrime] [p₂.IsPrime] [q₁.IsPrime] [q₂.IsPrime]
    (h₁ : p₁ = Ideal.comap φ₁ q₁) (h₂ : p₂ = Ideal.comap φ₂ q₂)
    (hsm : (Localization.localRingHom p₁ q₁ φ₁ h₁).FormallySmooth) :
    let _ : Algebra A B := φ₂.toAlgebra; let _ : q₂.LiesOver p₂ := ⟨h₂⟩
    let _ : Algebra (Localization.AtPrime p₂) (Localization.AtPrime q₂) :=
      Localization.AtPrime.algebraOfLiesOver p₂ q₂
    Algebra.FormallySmooth (Localization.AtPrime p₂) (Localization.AtPrime q₂) := by
  cases hφ; cases hp; cases hq
  let _ : Algebra A B := φ₁.toAlgebra; let _ : q₁.LiesOver p₁ := ⟨h₂⟩
  let _ : Algebra (Localization.AtPrime p₁) (Localization.AtPrime q₁) :=
    Localization.AtPrime.algebraOfLiesOver p₁ q₁
  rwa [← RingHom.formallySmooth_algebraMap]

private lemma formallySmooth_atPrime_of_forall_stalkMap {X Y S : Scheme.{u}}
    [IsAffine X] [IsAffine Y] (f : X ⟶ Y) (g : Y ⟶ S)
    (hf : ∀ x : X, (f.stalkMap x).hom.FormallySmooth)
    (I : Ideal Γ(X, f ⁻¹ᵁ (g ⁻¹ᵁ ⊤))) [hI : I.IsPrime] :
    let _ : Algebra Γ(Y, g ⁻¹ᵁ ⊤) Γ(X, f ⁻¹ᵁ (g ⁻¹ᵁ ⊤)) := (f.app (g ⁻¹ᵁ ⊤)).hom.toAlgebra
    let P := Ideal.comap (algebraMap Γ(Y, g ⁻¹ᵁ ⊤) Γ(X, f ⁻¹ᵁ (g ⁻¹ᵁ ⊤))) I
    let _ : I.LiesOver P := ⟨rfl⟩
    let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime I) :=
      Localization.AtPrime.algebraOfLiesOver P I
    Algebra.FormallySmooth (Localization.AtPrime P) (Localization.AtPrime I) := by
  let hY : IsAffineOpen (g ⁻¹ᵁ (⊤ : S.Opens)) := isAffineOpen_top Y
  let T : X.Opens := f ⁻¹ᵁ (g ⁻¹ᵁ ⊤); let hX : IsAffineOpen T := isAffineOpen_top X
  let qSpec : Spec Γ(X, T) := ⟨I, hI⟩; let y : T := hX.isoSpec.inv qSpec
  have hq : (hX.primeIdealOf y).asIdeal = I := congrArg PrimeSpectrum.asIdeal (by
    change hX.isoSpec.hom (hX.isoSpec.inv qSpec) = qSpec
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl)
  have hfg : (f.appLE (g ⁻¹ᵁ ⊤) T le_rfl).hom = (f.app (g ⁻¹ᵁ ⊤)).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app f)
  have hpq : (hY.primeIdealOf ⟨f y.1, y.2⟩).asIdeal =
      Ideal.comap (f.appLE (g ⁻¹ᵁ ⊤) T le_rfl).hom (hX.primeIdealOf y).asIdeal :=
    (congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE (g ⁻¹ᵁ ⊤) hY T hX le_rfl y.2)).symm
  let _ : Algebra Γ(Y, g ⁻¹ᵁ ⊤) Γ(X, T) := (f.app (g ⁻¹ᵁ ⊤)).hom.toAlgebra
  have hp : (hY.primeIdealOf ⟨f y.1, y.2⟩).asIdeal =
      Ideal.comap (algebraMap Γ(Y, g ⁻¹ᵁ ⊤) Γ(X, T)) I := by rw [hpq, hq, hfg]; rfl
  have _ : (Ideal.comap (algebraMap Γ(Y, g ⁻¹ᵁ ⊤) Γ(X, T)) I).IsPrime := Ideal.comap_isPrime _ I
  exact formallySmooth_atPrime_congr hfg hp hq hpq rfl
    ((RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f (g ⁻¹ᵁ ⊤) hY T hX le_rfl y.2)).mp (hf y.1))

private lemma affine_differentialsPullback_props {X Y S : Scheme.{u}}
    [IsAffine X] [IsAffine Y] [IsAffine S] (f : X ⟶ Y) (g : Y ⟶ S) :
    ((∀ x : X, (f.stalkMap x).hom.FormallySmooth) → Mono (differentialsPullback f g)) ∧
      (Smooth (f ≫ g) → IsIso (differentialsPullback f g) → (f.appTop).hom.FormallySmooth) := by
  let hS := isAffineOpen_top S; let hY : IsAffineOpen (g ⁻¹ᵁ (⊤ : S.Opens)) := isAffineOpen_top Y
  let T : X.Opens := f ⁻¹ᵁ (g ⁻¹ᵁ ⊤)
  have eT : T ≤ (f ≫ g) ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.comp_preimage]
  let hX : IsAffineOpen T := isAffineOpen_top X
  let R := Γ(S, ⊤); let A := Γ(Y, g ⁻¹ᵁ ⊤); let B := Γ(X, T)
  let _ : Algebra R A := (g.appLE ⊤ (g ⁻¹ᵁ ⊤) le_rfl).hom.toAlgebra
  let _ : Algebra A B := (f.app (g ⁻¹ᵁ ⊤)).hom.toAlgebra
  let _ : Algebra R B := ((f ≫ g).appLE ⊤ T eT).hom.toAlgebra
  have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change ((f ≫ g).appLE ⊤ T eT) r = f.app (g ⁻¹ᵁ ⊤) (g.appLE ⊤ (g ⁻¹ᵁ ⊤) le_rfl r)
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app,
      CommRingCat.comp_apply]
  let eY : Ω[A⁄R] ≃ₗ[A] Γ(g.differentials, g ⁻¹ᵁ ⊤) := differentialsAppLEEquiv g hS hY le_rfl
  let eX : Ω[B⁄R] ≃ₗ[B] Γ((f ≫ g).differentials, T) := differentialsAppLEEquiv (f ≫ g) hS hX eT
  let ePull : B ⊗[A] Γ(g.differentials, g ⁻¹ᵁ ⊤) ≃ₗ[B]
      Γ((Scheme.Modules.pullback f).obj g.differentials, T) :=
    f.pullbackSectionsEquiv g.differentials hY hX
  let eSrc : B ⊗[A] Ω[A⁄R] ≃ₗ[B] Γ((Scheme.Modules.pullback f).obj g.differentials, T) :=
    (eY.baseChange A B).trans ePull
  let ψT : Γ((Scheme.Modules.pullback f).obj g.differentials, T) →ₗ[B]
      Γ((f ≫ g).differentials, T) :=
    { toFun := (differentialsPullback f g).app T, map_add' := map_add _
      map_smul' := fun b m ↦ (differentialsPullback f g).app_smul b m }
  have hL : ψT ∘ₗ eSrc.toLinearMap = eX.toLinearMap ∘ₗ KaehlerDifferential.mapBaseChange R A B :=
    kaehlerTensor_linearMap_ext fun a ↦ by
      have hdY : eY (KaehlerDifferential.D R A a) = g.universalDerivation.d (U := g ⁻¹ᵁ ⊤) a :=
        differentialsAppLEEquiv_d g hS hY le_rfl a
      have hdX : eX (KaehlerDifferential.D R B (algebraMap A B a)) =
          (f ≫ g).universalDerivation.d (U := T) (f.app (g ⁻¹ᵁ ⊤) a) :=
        differentialsAppLEEquiv_d (f ≫ g) hS hX eT (f.app (g ⁻¹ᵁ ⊤) a)
      have he1 : ePull ((1 : B) ⊗ₜ[A] g.universalDerivation.d (U := g ⁻¹ᵁ ⊤) a) =
          f.pullbackSections g.differentials (g ⁻¹ᵁ ⊤) (g.universalDerivation.d a) :=
        f.pullbackSectionsEquiv_one_tmul g.differentials hY hX _
      change ψT (ePull ((eY.baseChange A B) ((1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a))) =
        eX (KaehlerDifferential.mapBaseChange R A B ((1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a))
      rw [LinearEquiv.baseChange_tmul, hdY, he1, KaehlerDifferential.mapBaseChange_tmul,
        KaehlerDifferential.map_D, one_smul, hdX]
      exact differentialsPullback_app_pullbackSections_d f g (g ⁻¹ᵁ ⊤) a
  have hcomm (t : B ⊗[A] Ω[A⁄R]) :
      (differentialsPullback f g).app T (eSrc t) =
        eX (KaehlerDifferential.mapBaseChange R A B t) := LinearMap.congr_fun hL t
  refine ⟨fun hf ↦ mono_of_injective_app_top_of_isAffine (differentialsPullback f g) ?_,
    fun hsm hiso ↦ ?_⟩
  · have hinj := mapBaseChange_injective_of_forall_atPrime (R := R) (A := A) (B := B) fun I _ ↦
      formallySmooth_atPrime_of_forall_stalkMap f g hf I
    intro x y hxy; obtain ⟨x', rfl⟩ := eSrc.surjective x; obtain ⟨y', rfl⟩ := eSrc.surjective y
    exact congrArg eSrc (hinj (eX.injective ((hcomm x').symm.trans (hxy.trans (hcomm y')))))
  · have hbij_T : Function.Bijective ((differentialsPullback f g).app T) :=
      (ConcreteCategory.isIso_iff_bijective ((differentialsPullback f g).app T)).mp inferInstance
    have hbij_map : Function.Bijective (KaehlerDifferential.mapBaseChange R A B) :=
      ⟨fun x y hxy ↦ eSrc.injective (hbij_T.1 ((hcomm x).trans (by rw [hxy, ← hcomm]))),
       fun z ↦ by
        obtain ⟨w, hw⟩ := hbij_T.2 (eX z)
        exact ⟨eSrc.symm w, eX.injective ((hcomm (eSrc.symm w)).symm.trans
          (by rw [eSrc.apply_symm_apply, hw]))⟩⟩
    have _ : Algebra.Smooth R B :=
      ((f ≫ g).smooth_appLE (isAffineOpen_top S) (isAffineOpen_top X) eT).toAlgebra
    have _ : Algebra.FormallyEtale A B := TauCeti.formallyEtale_of_bijective_mapBaseChange hbij_map
    change (algebraMap A B).FormallySmooth
    exact RingHom.formallySmooth_algebraMap.mpr inferInstance

private lemma pullback_ι_map_differentialsPullback_eq {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) (W : S.Opens) (V : Y.Opens) (eV : V ≤ g ⁻¹ᵁ W)
    (U : X.Opens) (eU : U ≤ f ⁻¹ᵁ V) :
    ∃ (e₁ : (Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.pullback f).obj g.differentials) ≅
        (Scheme.Modules.pullback (f.resLE V U eU)).obj (g.resLE W V eV).differentials)
      (e₂ : (Scheme.Modules.pullback U.ι).obj (f ≫ g).differentials ≅
        (f.resLE V U eU ≫ g.resLE W V eV).differentials),
      (Scheme.Modules.pullback U.ι).map (differentialsPullback f g) ≫ e₂.hom =
        e₁.hom ≫ differentialsPullback (f.resLE V U eU) (g.resLE W V eV) := by
  let f₀ := f.resLE V U eU; let g₀ := g.resLE W V eV
  have hsq_uY : V.ι ≫ g = g₀ ≫ W.ι := (g.resLE_comp_ι eV).symm
  have hsq_uX : U.ι ≫ (f ≫ g) = (f₀ ≫ g₀) ≫ W.ι := by
    rw [← Category.assoc, (f.resLE_comp_ι eU).symm, Category.assoc, hsq_uY, Category.assoc]
  have hf : U.ι ≫ f = f₀ ≫ V.ι := (f.resLE_comp_ι eU).symm
  have hsq₁ : (U.ι ≫ f) ≫ g = (f₀ ≫ g₀) ≫ (W.ι ≫ 𝟙 S) := by
    rw [Category.comp_id, Category.assoc, hsq_uX]
  have hsq₂ : (f₀ ≫ V.ι) ≫ g = (f₀ ≫ g₀) ≫ (𝟙 W.toScheme ≫ W.ι) := by
    rw [Category.id_comp, ← hf, Category.assoc, hsq_uX]
  have _ := isIso_differentialsBaseChange_of_isOpenImmersion hsq_uY
  have _ := isIso_differentialsBaseChange_of_isOpenImmersion hsq_uX
  have hp₁ := differentialsBaseChange_paste_horiz (Category.comp_id (f ≫ g)).symm hsq_uX hsq₁
  have hp₂ := differentialsBaseChange_paste_horiz hsq_uY (Category.comp_id (f₀ ≫ g₀)).symm hsq₂
  refine ⟨(Scheme.Modules.pullbackComp U.ι f).app g.differentials ≪≫
      (Scheme.Modules.pullbackCongr hf).app g.differentials ≪≫
      ((Scheme.Modules.pullbackComp f₀ V.ι).app g.differentials).symm ≪≫
      (Scheme.Modules.pullback f₀).mapIso (asIso (differentialsBaseChange hsq_uY)),
    asIso (differentialsBaseChange hsq_uX), ?_⟩
  change (Scheme.Modules.pullback U.ι).map (differentialsPullback f g) ≫
      differentialsBaseChange hsq_uX =
    ((Scheme.Modules.pullbackComp U.ι f).hom.app g.differentials ≫
      (Scheme.Modules.pullbackCongr hf).hom.app g.differentials ≫
      (Scheme.Modules.pullbackComp f₀ V.ι).inv.app g.differentials ≫
      (Scheme.Modules.pullback f₀).map (differentialsBaseChange hsq_uY)) ≫
      differentialsPullback f₀ g₀
  rw [differentialsPullback_def, ← hp₁, ← differentialsBaseChange_congr_top hf hsq₁ hsq₂,
    differentialsPullback_def]
  simp only [Category.assoc]; congr 2; rw [← hp₂, Iso.inv_hom_id_app_assoc]

private lemma isOpenCover_chartTriples {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    TopologicalSpace.IsOpenCover
      (fun q : { t : S.affineOpens × Y.affineOpens × X.affineOpens //
        t.2.1.1 ≤ g ⁻¹ᵁ t.1.1 ∧ t.2.2.1 ≤ f ⁻¹ᵁ t.2.1.1 } ↦ q.1.2.2.1) := by
  rw [TopologicalSpace.IsOpenCover, eq_top_iff]; intro x _
  obtain ⟨W, hW, hgfx, -⟩ := exists_isAffineOpen_mem_and_subset (x := g (f x)) (U := ⊤) trivial
  obtain ⟨V, hV, hfx, eV⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := g ⁻¹ᵁ W) hgfx
  obtain ⟨U, hU, hx, eU⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := f ⁻¹ᵁ V) hfx
  exact Opens.mem_iSup.mpr ⟨⟨(⟨W, hW⟩, ⟨V, hV⟩, ⟨U, hU⟩), ⟨eV, eU⟩⟩, hx⟩

private lemma formallySmooth_stalkMap_resLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ x : X, (f.stalkMap x).hom.FormallySmooth)
    (V : Y.Opens) (U : X.Opens) (eU : U ≤ f ⁻¹ᵁ V) (y : U.toScheme) :
    ((f.resLE V U eU).stalkMap y).hom.FormallySmooth := by
  let f₀ := f.resLE V U eU
  have h1 : ((U.ι ≫ f).stalkMap y).hom.FormallySmooth :=
    (RingHom.FormallySmooth.respectsIso.stalkMap_comp_isOpenImmersion_iff U.ι f y).mpr (hf (U.ι y))
  rw [(f.resLE_comp_ι eU).symm, Scheme.Hom.stalkMap_comp] at h1
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
    (V.ι.stalkMap (f₀ y)) (f₀.stalkMap y)).mp h1

/-- If `f` is formally smooth on stalks, `differentialsPullback f g` is a monomorphism. -/
theorem mono_differentialsPullback_of_forall_formallySmooth_stalkMap {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) (hf : ∀ x : X, (f.stalkMap x).hom.FormallySmooth) :
    Mono (differentialsPullback f g) := by
  rw [Scheme.Modules.mono_iff_of_isOpenCover (isOpenCover_chartTriples f g)]; intro q
  have _ : IsAffine q.1.1.1.toScheme := q.1.1.2; have _ : IsAffine q.1.2.1.1.toScheme := q.1.2.1.2
  have _ : IsAffine q.1.2.2.1.toScheme := q.1.2.2.2
  obtain ⟨e₁, e₂, heq⟩ :=
    pullback_ι_map_differentialsPullback_eq f g q.1.1.1 q.1.2.1.1 q.2.1 q.1.2.2.1 q.2.2
  have _ : Mono (differentialsPullback (f.resLE q.1.2.1.1 q.1.2.2.1 q.2.2)
      (g.resLE q.1.1.1 q.1.2.1.1 q.2.1)) :=
    (affine_differentialsPullback_props _ _).1
      (formallySmooth_stalkMap_resLE f hf q.1.2.1.1 q.1.2.2.1 q.2.2)
  have hcomp : Mono (e₁.hom ≫ differentialsPullback (f.resLE q.1.2.1.1 q.1.2.2.1 q.2.2)
      (g.resLE q.1.1.1 q.1.2.1.1 q.2.1)) := mono_comp _ _
  rw [← heq] at hcomp; exact mono_of_mono _ e₂.hom

/-- If `f` is formally smooth on stalks, `jacobiZariskiShortComplex f g` is short exact. -/
theorem shortExact_jacobiZariskiShortComplex_of_forall_formallySmooth_stalkMap {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) (hf : ∀ x : X, (f.stalkMap x).hom.FormallySmooth) :
    (jacobiZariskiShortComplex f g).ShortExact :=
  ShortComplex.ShortExact.mk' (exact_jacobiZariskiShortComplex f g)
    (mono_differentialsPullback_of_forall_formallySmooth_stalkMap f g hf)
    (epi_differentialsProj f g)

private lemma formallySmooth_stalkMap_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
    (f.stalkMap x).hom.FormallySmooth :=
  f.mem_smoothLocus.mp (by rw [f.smoothLocus_eq_top]; trivial)

/-- If `f : X ⟶ Y` is smooth, `differentialsPullback f g` is a monomorphism in `X.Modules`. -/
instance mono_differentialsPullback_of_smooth {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [Smooth f] : Mono (differentialsPullback f g) :=
  mono_differentialsPullback_of_forall_formallySmooth_stalkMap f g
    (formallySmooth_stalkMap_of_smooth f)

/-- If `f : X ⟶ Y` is smooth, `jacobiZariskiShortComplex f g` is short exact in `X.Modules`. -/
theorem shortExact_jacobiZariskiShortComplex {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [Smooth f] : (jacobiZariskiShortComplex f g).ShortExact :=
  shortExact_jacobiZariskiShortComplex_of_forall_formallySmooth_stalkMap f g
    (formallySmooth_stalkMap_of_smooth f)

private def splittingOfSpecQuasicoherent {R : CommRingCat.{u}}
    {K : ShortComplex (Spec R).Modules} (hK : K.ShortExact)
    [K.X₁.IsQuasicoherent] [K.X₂.IsQuasicoherent] [K.X₃.IsQuasicoherent]
    (P : ModuleCat.{u} R) [Projective P] (eP : K.X₃ ≅ tilde P) : K.Splitting := by
  have hMod := TauCeti.AlgebraicGeometry.shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hK
  have _ : Projective (K.map moduleSpecΓFunctor).X₃ :=
    Projective.of_iso (moduleSpecΓFunctor.mapIso eP ≪≫ (tilde.isoTop P).symm).symm inferInstance
  have _ : (tilde.functor (R := R)).Additive :=
    (tilde.functor (R := R)).additive_of_preserves_binary_products
  exact (hMod.splittingOfProjective.map (tilde.functor (R := R))).ofIso (ShortComplex.isoMk
    (@asIso _ _ _ _ K.X₁.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent K.X₁))
    (@asIso _ _ _ _ K.X₂.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent K.X₂))
    (@asIso _ _ _ _ K.X₃.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent K.X₃))
    ((tilde.adjunction (R := R)).counit.naturality K.f).symm
    ((tilde.adjunction (R := R)).counit.naturality K.g).symm)

/-- Zariski-local splitting: when `Smooth f`, every `x : X` has an open neighborhood `U` over which
`(jacobiZariskiShortComplex f g).map (Scheme.Modules.pullback U.ι)` splits. -/
theorem exists_open_splitting_jacobiZariskiShortComplex {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [Smooth f] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      Nonempty (((jacobiZariskiShortComplex f g).map (Scheme.Modules.pullback U.ι)).Splitting) := by
  obtain ⟨V, hV, U, hU, hxU, eU, hstd⟩ := Smooth.exists_isStandardSmooth f x
  refine ⟨U, hxU, ?_⟩
  have _ := hV.isOpenImmersion_fromSpec; have _ := hU.isOpenImmersion_fromSpec
  let S_Spec := (jacobiZariskiShortComplex f g).map (Scheme.Modules.pullback hU.fromSpec)
  have hSE_Spec : S_Spec.ShortExact :=
    (shortExact_jacobiZariskiShortComplex f g).map_of_exact (Scheme.Modules.pullback hU.fromSpec)
  have _ : S_Spec.X₁.IsQuasicoherent :=
    inferInstanceAs (((Scheme.Modules.pullback hU.fromSpec).obj
      ((Scheme.Modules.pullback f).obj g.differentials)).IsQuasicoherent)
  have _ : S_Spec.X₂.IsQuasicoherent :=
    inferInstanceAs (((Scheme.Modules.pullback hU.fromSpec).obj
      (f ≫ g).differentials).IsQuasicoherent)
  have _ : S_Spec.X₃.IsQuasicoherent :=
    inferInstanceAs (((Scheme.Modules.pullback hU.fromSpec).obj f.differentials).IsQuasicoherent)
  let _ : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U eU).hom.toAlgebra
  have _ : Algebra.IsStandardSmooth Γ(Y, V) Γ(X, U) := hstd.toAlgebra
  have _ : Module.Free Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U eU)) :=
    inferInstanceAs (Module.Free Γ(X, U) Ω[Γ(X, U)⁄Γ(Y, V)])
  let α := Scheme.Modules.pullbackComp hU.isoSpec.hom hU.fromSpec ≪≫
    Scheme.Modules.pullbackCongr hU.isoSpec_hom_fromSpec
  let sp := splittingOfSpecQuasicoherent hSE_Spec
    (CommRingCat.KaehlerDifferential (f.appLE V U eU))
    (differentialsPullbackOpenImmersionIso (IsAffineOpen.SpecMap_appLE_fromSpec f hV hU eU).symm ≪≫
      differentialsSpecIso (f.appLE V U eU))
  exact ⟨(sp.map (Scheme.Modules.pullback hU.isoSpec.hom)).ofIso
    (ShortComplex.isoMk (α.app _) (α.app _) (α.app _)
      (α.hom.naturality (differentialsPullback f g)).symm
      (α.hom.naturality (differentialsProj f g)).symm)⟩

/-- Under stalkwise formal smoothness of `f`, `IsIso (differentialsPullback f g)` iff
`FormallyUnramified f`. -/
theorem isIso_differentialsPullback_iff_of_forall_formallySmooth_stalkMap {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) (hf : ∀ x : X, (f.stalkMap x).hom.FormallySmooth) :
    IsIso (differentialsPullback f g) ↔ FormallyUnramified f :=
  (shortExact_jacobiZariskiShortComplex_of_forall_formallySmooth_stalkMap f g hf).isIso_f_iff.trans
    f.formallyUnramified_iff_isZero_differentials.symm

/-- If `f` is formally étale on stalks, `differentialsPullback f g` is an isomorphism. -/
theorem isIso_differentialsPullback_of_forall_formallyEtale_stalkMap {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) (hf : ∀ x : X, (f.stalkMap x).hom.FormallyEtale) :
    IsIso (differentialsPullback f g) := by
  have h (x : X) : (f.stalkMap x).hom.FormallySmooth ∧ (f.stalkMap x).hom.FormallyUnramified := by
    let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    have _ : Algebra.FormallyEtale (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := hf x
    exact ⟨inferInstanceAs (Algebra.FormallySmooth _ _),
      inferInstanceAs (Algebra.FormallyUnramified _ _)⟩
  exact (isIso_differentialsPullback_iff_of_forall_formallySmooth_stalkMap f g fun x ↦ (h x).1).mpr
    (f.formallyUnramified_iff_forall_stalkMap.mpr fun x ↦ (h x).2)

/-- If `f : X ⟶ Y` is étale, then `differentialsPullback f g` is an isomorphism in `X.Modules`. -/
instance isIso_differentialsPullback_of_etale {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [Etale f] : IsIso (differentialsPullback f g) :=
  (shortExact_jacobiZariskiShortComplex f g).isIso_f_iff.mpr f.isZero_differentials_of_etale

/-- Canonical isomorphism `f^* Ω_{Y/S} ≅ Ω_{X/S}` along an étale morphism `f : X ⟶ Y`. -/
def differentialsPullbackEtaleIso {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) [Etale f] :
    (Scheme.Modules.pullback f).obj g.differentials ≅ (f ≫ g).differentials :=
  asIso (differentialsPullback f g)

/-- Definitional unfolding of `differentialsPullbackEtaleIso f g`. -/
lemma differentialsPullbackEtaleIso_def {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) [Etale f] :
    differentialsPullbackEtaleIso f g = asIso (differentialsPullback f g) := by rfl

/-- The forward morphism of `differentialsPullbackEtaleIso f g` is `differentialsPullback f g`. -/
@[simp, grind =] lemma differentialsPullbackEtaleIso_hom {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [Etale f] :
    (differentialsPullbackEtaleIso f g).hom = differentialsPullback f g := by rfl

/-- On sections pulled back from `V : Y.Opens`, `(differentialsPullbackEtaleIso f g).inv` sends
`d_{X/S}(f^♯(b))` back to `f^*(d_{Y/S}(b))`. -/
@[simp, grind =] lemma differentialsPullbackEtaleIso_inv_app_d {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [Etale f] (V : Y.Opens) (b : Γ(Y, V)) :
    (differentialsPullbackEtaleIso f g).inv.app (f ⁻¹ᵁ V)
      ((f ≫ g).universalDerivation.d (f.app V b)) =
      f.pullbackSections g.differentials V (g.universalDerivation.d b) := by
  rw [← differentialsPullback_app_pullbackSections_d f g V b, ← differentialsPullbackEtaleIso_hom]
  exact congrArg (fun φ : (Scheme.Modules.pullback f).obj g.differentials ⟶
      (Scheme.Modules.pullback f).obj g.differentials ↦ φ.app (f ⁻¹ᵁ V) _)
    (differentialsPullbackEtaleIso f g).hom_inv_id

/-- Converse criterion: if `Smooth (f ≫ g)`, `LocallyOfFinitePresentation f`, and
`IsIso (differentialsPullback f g)`, then `Etale f`. -/
theorem etale_of_isIso_differentialsPullback {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [Smooth (f ≫ g)] [LocallyOfFinitePresentation f]
    (hiso : IsIso (differentialsPullback f g)) : Etale f := by
  refine f.etale_iff_smooth_and_isZero_differentials.mpr
    ⟨f.smoothLocus_eq_top_iff.mp ?_, isZero_differentials_of_epi_differentialsPullback f g⟩
  rw [← top_le_iff]; rintro x -
  obtain ⟨W, hW, hgfx, -⟩ := exists_isAffineOpen_mem_and_subset (x := g (f x)) (U := ⊤) trivial
  obtain ⟨V, hV, hfx, eV⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := g ⁻¹ᵁ W) hgfx
  obtain ⟨U, hU, hx, eU⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := f ⁻¹ᵁ V) hfx
  have eV' : V ≤ g ⁻¹ᵁ W := eV; have eU' : U ≤ f ⁻¹ᵁ V := eU
  have _ : IsAffine W.toScheme := hW; have _ : IsAffine V.toScheme := hV
  have _ : IsAffine U.toScheme := hU
  obtain ⟨e₁, e₂, heq⟩ := pullback_ι_map_differentialsPullback_eq f g W V eV' U eU'
  have hcomp_iso : IsIso ((Scheme.Modules.pullback U.ι).map (differentialsPullback f g) ≫ e₂.hom) :=
    inferInstance
  rw [heq] at hcomp_iso
  let f₀ := f.resLE V U eU'; let g₀ := g.resLE W V eV'
  have eUW : U ≤ (f ≫ g) ⁻¹ᵁ W := eU'.trans (f.preimage_mono eV')
  have hfg_eq : f₀ ≫ g₀ = (f ≫ g).resLE W U eUW := (cancel_mono W.ι).mp (by
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc])
  have _ : Smooth ((f ≫ g).resLE W U eUW) := inferInstance
  have hsm₀ : Smooth (f₀ ≫ g₀) := by rwa [hfg_eq]
  have hfs_appLE : (f.appLE V U eU').hom.FormallySmooth :=
    (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f V U eU')).mp
      ((affine_differentialsPullback_props f₀ g₀).2 hsm₀ (IsIso.of_isIso_comp_left e₁.hom _))
  let _ : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U eU').hom.toAlgebra
  have _ : Algebra.FormallySmooth Γ(Y, V) Γ(X, U) := hfs_appLE
  have _ : Algebra.FinitePresentation Γ(Y, V) Γ(X, U) := f.finitePresentation_appLE hV hU eU'
  have _ : Algebra.Smooth Γ(Y, V) Γ(X, U) := ⟨inferInstance, inferInstance⟩
  rw [f.mem_smoothLocus, formallySmooth_stalkMap_iff V hV U hU eU' hx]
  exact inferInstanceAs (Algebra.IsSmoothAt _ _)

/-- In a smooth tower (`Smooth (f ≫ g)`, `LocallyOfFinitePresentation f`), `Etale f` iff
`IsIso (differentialsPullback f g)`. -/
theorem etale_iff_isIso_differentialsPullback {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [Smooth (f ≫ g)] [LocallyOfFinitePresentation f] :
    Etale f ↔ IsIso (differentialsPullback f g) :=
  ⟨fun _ ↦ inferInstance, etale_of_isIso_differentialsPullback f g⟩

end SmoothAndEtale

/-! ### Part 4: Non-vacuity and non-tautology witnesses -/

section Witnesses

open Polynomial

/-- The coordinate projection `𝔸²_ℤ = Spec ℤ[X][Y] ⟶ 𝔸¹_ℤ = Spec ℤ[X]`. -/
def affinePlaneToAffineLineInt :
    Spec (.of (Polynomial (Polynomial ℤ))) ⟶ Spec (.of (Polynomial ℤ)) :=
  Spec.algebraMap (Polynomial ℤ) (Polynomial (Polynomial ℤ))

/-- Definitional unfolding of `affinePlaneToAffineLineInt`. -/
lemma affinePlaneToAffineLineInt_def : affinePlaneToAffineLineInt =
    Spec.algebraMap (Polynomial ℤ) (Polynomial (Polynomial ℤ)) := by rfl

/-- The structure morphism `𝔸¹_ℤ = Spec ℤ[X] ⟶ Spec ℤ`. -/
def affineLineToSpecInt : Spec (.of (Polynomial ℤ)) ⟶ Spec (.of ℤ) :=
  Spec.algebraMap ℤ (Polynomial ℤ)

/-- Definitional unfolding of `affineLineToSpecInt`. -/
lemma affineLineToSpecInt_def : affineLineToSpecInt = Spec.algebraMap ℤ (Polynomial ℤ) := by rfl

private lemma smooth_specAlgebraMap_polynomial (R : Type u) [CommRing R] :
    Smooth (Spec.algebraMap R (Polynomial R)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap R (Polynomial R)).Smooth; rw [RingHom.smooth_algebraMap]
  have _ : Algebra.FormallySmooth R (Polynomial R) :=
    Algebra.FormallySmooth.of_equiv (MvPolynomial.uniqueAlgEquiv R PUnit.{1})
  exact ⟨inferInstance, inferInstance⟩

/-- The coordinate projection `affinePlaneToAffineLineInt : 𝔸²_ℤ ⟶ 𝔸¹_ℤ` is smooth. -/
scoped instance smooth_affinePlaneToAffineLineInt : Smooth affinePlaneToAffineLineInt := by
  rw [affinePlaneToAffineLineInt_def]; exact smooth_specAlgebraMap_polynomial (Polynomial ℤ)

/-- The structure morphism `affineLineToSpecInt : 𝔸¹_ℤ ⟶ Spec ℤ` is smooth. -/
scoped instance smooth_affineLineToSpecInt : Smooth affineLineToSpecInt := by
  rw [affineLineToSpecInt_def]; exact smooth_specAlgebraMap_polynomial ℤ

/-- Non-vacuity and non-tautology witness on `𝔸²_ℤ ⟶ 𝔸¹_ℤ ⟶ Spec ℤ`:
`jacobiZariskiShortComplex affinePlaneToAffineLineInt affineLineToSpecInt` is short exact with all
three terms having nontrivial global sections, while `differentialsPullback` is not invertible. -/
theorem affinePlaneTower_jacobiZariski_witness :
    (jacobiZariskiShortComplex affinePlaneToAffineLineInt affineLineToSpecInt).ShortExact ∧
      Nontrivial Γ((Scheme.Modules.pullback affinePlaneToAffineLineInt).obj
        affineLineToSpecInt.differentials, ⊤) ∧
      Nontrivial Γ((affinePlaneToAffineLineInt ≫ affineLineToSpecInt).differentials, ⊤) ∧
      Nontrivial Γ(affinePlaneToAffineLineInt.differentials, ⊤) ∧
      ¬ Etale affinePlaneToAffineLineInt ∧
      ¬ IsIso (differentialsPullback affinePlaneToAffineLineInt affineLineToSpecInt) := by
  let f := affinePlaneToAffineLineInt; let g := affineLineToSpecInt
  have hX₃ : Nontrivial Γ(f.differentials, ⊤) :=
    nontrivial_sections_differentials_spec_polynomial (Polynomial ℤ)
  have _ : Nontrivial Γ(g.differentials, ⊤) := nontrivial_sections_differentials_spec_polynomial_int
  let s : Spec (.of (Polynomial ℤ)) ⟶ Spec (.of (Polynomial (Polynomial ℤ))) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Polynomial ℤ)))
  have hsf : s ≫ f = 𝟙 _ := by
    dsimp only [f]; rw [affinePlaneToAffineLineInt_def]
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Polynomial ℤ))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℤ) (Polynomial (Polynomial ℤ)))) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ Polynomial.eval_C))
  have hX₂ : Nontrivial Γ((f ≫ g).differentials, ⊤) := by
    obtain ⟨m, hm⟩ := exists_ne (0 : Γ(f.differentials, ⊤))
    obtain ⟨w, hw⟩ := Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen
      (differentialsProj f g) ⊤ (isAffineOpen_top _) m
    exact ⟨⟨w, 0, fun hw0 ↦ hm (by rw [← hw, hw0, map_zero])⟩⟩
  have hnot_etale : ¬ Etale f := by
    rw [f.etale_iff_smooth_and_isZero_differentials]; rintro ⟨-, hz⟩
    exact @false_of_nontrivial_of_subsingleton _ hX₃
      ((isZero_differentials_iff_forall_subsingleton_sections f).mp hz ⊤)
  exact ⟨shortExact_jacobiZariskiShortComplex f g,
    nontrivial_sections_pullback_of_retraction hsf g.differentials, hX₂, hX₃, hnot_etale,
    mt (etale_iff_isIso_differentialsPullback f g).mpr hnot_etale⟩

/-- The principal localization morphism `Spec ℤ[X][1/2] ⟶ 𝔸¹_ℤ = Spec ℤ[X]`. -/
def affineLineLocalizationAwayTwo :
    Spec (.of (Localization.Away (2 : Polynomial ℤ))) ⟶ Spec (.of (Polynomial ℤ)) :=
  Spec.algebraMap (Polynomial ℤ) (Localization.Away (2 : Polynomial ℤ))

/-- Definitional unfolding of `affineLineLocalizationAwayTwo`. -/
lemma affineLineLocalizationAwayTwo_def : affineLineLocalizationAwayTwo =
    Spec.algebraMap (Polynomial ℤ) (Localization.Away (2 : Polynomial ℤ)) := by rfl

private lemma etale_affineLineLocalizationAwayTwo : Etale affineLineLocalizationAwayTwo := by
  let A := Polynomial ℤ; let B := Localization.Away (2 : A)
  rw [affineLineLocalizationAwayTwo_def, Etale.iff_flat_and_formallyUnramified]
  exact ⟨(HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      ((RingHom.flat_algebraMap_iff (R := A) (S := B)).mpr
        (IsLocalization.flat B (Submonoid.powers (2 : A)))),
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
      ((RingHom.formallyUnramified_algebraMap (R := A) (S := B)).mpr
        (Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers (2 : A)))),
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      ((RingHom.finitePresentation_algebraMap (A := A) (B := B)).mpr
        (IsLocalization.Away.finitePresentation (2 : A)))⟩

private lemma not_isIso_affineLineLocalizationAwayTwo : ¬ IsIso affineLineLocalizationAwayTwo := by
  let A := Polynomial ℤ; let B := Localization.Away (2 : A)
  intro hiso; rw [affineLineLocalizationAwayTwo_def] at hiso
  have _ : IsIso (Scheme.Spec.map (CommRingCat.ofHom (algebraMap A B)).op) := hiso
  have _ : IsIso (CommRingCat.ofHom (algebraMap A B)).op :=
    Spec.fullyFaithful.isIso_of_isIso_map (CommRingCat.ofHom (algebraMap A B)).op
  have hbij := (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom (algebraMap A B))).mp
    (isIso_of_op (CommRingCat.ofHom (algebraMap A B)))
  obtain ⟨p, hp⟩ : ∃ p : A, algebraMap A B p = IsLocalization.Away.invSelf (2 : A) := hbij.2 _
  have h2p : (2 : A) * p = 1 := hbij.1 (by
    rw [CommRingCat.ofHom_apply, CommRingCat.ofHom_apply, map_mul, map_one, hp,
      IsLocalization.Away.mul_invSelf])
  have heval := congrArg (Polynomial.evalRingHom (0 : ℤ)) h2p
  rw [map_mul, map_one, show Polynomial.evalRingHom (0 : ℤ) 2 = 2 by simp] at heval
  omega

/-- Positive non-isomorphic étale witness on `Spec ℤ[X][1/2] ⟶ 𝔸¹_ℤ ⟶ Spec ℤ` with nontrivial
differential sheaves. -/
theorem affineLineLocalizationAwayTwo_etale_witness :
    Etale affineLineLocalizationAwayTwo ∧
      ¬ IsIso affineLineLocalizationAwayTwo ∧
      Smooth (affineLineLocalizationAwayTwo ≫ affineLineToSpecInt) ∧
      IsIso (differentialsPullback affineLineLocalizationAwayTwo affineLineToSpecInt) ∧
      Nontrivial Γ((Scheme.Modules.pullback affineLineLocalizationAwayTwo).obj
        affineLineToSpecInt.differentials, ⊤) ∧
      Nontrivial Γ((affineLineLocalizationAwayTwo ≫ affineLineToSpecInt).differentials, ⊤) := by
  let A := Polynomial ℤ; let B := Localization.Away (2 : A)
  let f := affineLineLocalizationAwayTwo; let g := affineLineToSpecInt
  have _ : Etale f := etale_affineLineLocalizationAwayTwo
  have huQ : IsUnit (((algebraMap ℤ ℚ).comp (Polynomial.evalRingHom 0)) (2 : A)) := by
    change IsUnit ((algebraMap ℤ ℚ) (Polynomial.eval 0 (2 : A))); norm_num
  have _ : Nontrivial B := (IsLocalization.Away.lift (2 : A) huQ).domain_nontrivial
  have _ : Algebra.FormallyEtale A B :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (2 : A))
  have hfg_eq : f ≫ g = Spec.algebraMap ℤ B := by
    dsimp only [f, g]; rw [affineLineLocalizationAwayTwo_def, affineLineToSpecInt_def]
    change Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℤ A)) = Spec.map (CommRingCat.ofHom (algebraMap ℤ B))
    rw [← Spec.map_comp]
    exact congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun z ↦ (IsScalarTower.algebraMap_apply ℤ A B z).symm))
  have _ : Nontrivial Ω[B⁄ℤ] :=
    ((TensorProduct.rid A B).symm.trans (((KaehlerDifferential.polynomialEquiv ℤ).symm.lTensor B)
      |>.trans ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ A B).restrictScalars A)))
      |>.symm.toEquiv.nontrivial
  let CB : CommRingCat.{0} := CommRingCat.of B; let MB : ModuleCat.{0} CB := ModuleCat.of CB Ω[B⁄ℤ]
  have hX₂ : Nontrivial Γ((f ≫ g).differentials, ⊤) :=
    (tilde.isoTop MB ≪≫ moduleSpecΓFunctor.mapIso
      ((differentialsSpecAlgebraMapIso ℤ B).symm ≪≫ (differentialsCongr hfg_eq).symm))
      |>.toLinearEquiv.symm.toEquiv.nontrivial
  have hX₁ : Nontrivial Γ((Scheme.Modules.pullback f).obj g.differentials, ⊤) :=
    (Scheme.Modules.sectionsLinearEquiv (differentialsPullbackEtaleIso f g) ⊤).toEquiv.nontrivial
  exact ⟨etale_affineLineLocalizationAwayTwo, not_isIso_affineLineLocalizationAwayTwo,
    inferInstance, inferInstance, hX₁, hX₂⟩

end Witnesses

end
end AlgebraicGeometry.Scheme.Hom
