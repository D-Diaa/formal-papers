module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.Condensed.AB
public import Mathlib.Condensed.Discrete.Module
public import Mathlib.Condensed.Epi
public import Mathlib.Condensed.Functors
public import Mathlib.Condensed.Light.AB
public import Mathlib.Condensed.Light.Functors
public import Mathlib.Condensed.Light.InternallyProjective
public import Mathlib.Condensed.Light.Module
public import Mathlib.Condensed.Light.Sequence
public import Mathlib.Condensed.Module
public import Mathlib.Topology.Category.Stonean.Basic

import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveColimits

/-!
# Condensed Abelian Groups: Stonean Exactness, Free Generators, and Internal Projectivity

This module develops reusable exactness, generator, and internal projectivity API for condensed
and light condensed `R`-modules (`CondensedMod R`, `CondensedAb`, `LightCondMod R`, `LightCondAb`)
on top of Mathlib's sheaf-theoretic and monoidal-closed condensed infrastructure.

## Main results

* `PaperLib.Condensed.AbExactness.evalStonean`: evaluation of a condensed `R`-module on an
  extremally disconnected (`Stonean`) test object `S`, proved to be additive and to preserve all
  small limits and small colimits (in particular finite limits and finite colimits, hence kernels,
  cokernels, and exact sequences).
* `PaperLib.Condensed.AbExactness.evalSectionAddMonoidHom`: the underlying additive group
  homomorphism on `S`-sections induced by a morphism of condensed `R`-modules.
* `PaperLib.Condensed.AbExactness.mono_iff_stonean_sections`,
  `PaperLib.Condensed.AbExactness.epi_iff_stonean_sections`,
  `PaperLib.Condensed.AbExactness.exact_iff_stonean_sections`, and
  `PaperLib.Condensed.AbExactness.shortExact_iff_stonean_sections`: sectionwise characterizations of
  monomorphisms, epimorphisms, exactness, and short exact sequences on `Stonean` test objects.
* Grothendieck `AB4`, `AB5`, and `AB4*` short-exactness packaging for products, coproducts, and
  filtered colimits in `CondensedMod R` (and countable products / `AB5` in `LightCondMod R`).
* `PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv`: the canonical adjunction
  equivalence `((Condensed.free R).obj S.toCondensed ⟶ M) ≃ M.obj.obj ⟨S⟩` for every compact
  Hausdorff space `S`, together with its light-condensed counterpart and projectivity of free
  condensed modules `R[S]` for `S : Stonean`.
* `PaperLib.Condensed.AbExactness.discreteMod_exact_bridge`: exactness and exactness-reflection of
  the discrete (locally constant) condensed module functor.
* `PaperLib.Condensed.AbExactness.lightInternallyProjective_retract` and
  `PaperLib.Condensed.AbExactness.lightInternallyProjective_finiteBiproduct`: closure of internally
  projective light condensed modules under retracts and finite biproducts, together with the
  null-sequence generator witness `ker(R[ℕ∪{∞}] → R[*])`.
-/

public section

universe u v w

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open scoped ZeroObject

namespace PaperLib.Condensed.AbExactness

noncomputable section

/-! ### Section Evaluation on Extremally Disconnected (`Stonean`) Test Objects -/

section EvalSections

variable {R : Type (u + 1)} [Ring R]

/-- The `R`-linear map on `S`-sections induced by a morphism of condensed `R`-modules. -/
@[expose] def evalSectionLinearMap {M N : CondensedMod.{u} R}
    (f : M ⟶ N) (S : CompHaus.{u}) :
    (M.obj.obj ⟨S⟩) →ₗ[R] (N.obj.obj ⟨S⟩) :=
  (f.hom.app ⟨S⟩).hom

/-- The additive group homomorphism on `S`-sections induced by a morphism of condensed `R`-modules
(specializing directly to `CondensedAb`). -/
@[expose] def evalSectionAddMonoidHom {M N : CondensedMod.{u} R}
    (f : M ⟶ N) (S : CompHaus.{u}) :
    (M.obj.obj ⟨S⟩) →+ (N.obj.obj ⟨S⟩) :=
  (f.hom.app ⟨S⟩).hom.toAddMonoidHom

@[simp]
lemma evalSectionLinearMap_apply {M N : CondensedMod.{u} R}
    (f : M ⟶ N) (S : CompHaus.{u}) (x : M.obj.obj ⟨S⟩) :
    evalSectionLinearMap f S x = f.hom.app ⟨S⟩ x := rfl

@[simp]
lemma evalSectionAddMonoidHom_apply {M N : CondensedMod.{u} R}
    (f : M ⟶ N) (S : CompHaus.{u}) (x : M.obj.obj ⟨S⟩) :
    evalSectionAddMonoidHom f S x = f.hom.app ⟨S⟩ x := rfl

@[simp]
lemma evalSectionAddMonoidHom_id (M : CondensedMod.{u} R) (S : CompHaus.{u}) :
    evalSectionAddMonoidHom (𝟙 M) S = AddMonoidHom.id _ := by
  ext x
  rfl

@[simp]
lemma evalSectionAddMonoidHom_comp {L M N : CondensedMod.{u} R}
    (f : L ⟶ M) (g : M ⟶ N) (S : CompHaus.{u}) :
    evalSectionAddMonoidHom (f ≫ g) S =
      (evalSectionAddMonoidHom g S).comp (evalSectionAddMonoidHom f S) := by
  ext x
  rfl

end EvalSections

section StoneanEvaluation

variable (R : Type (u + 1)) [Ring R]

/-- Evaluation of a condensed `R`-module on a compact Hausdorff test object `S`, viewed as a
functor `CondensedMod.{u} R ⥤ ModuleCat.{u + 1} R`. -/
@[expose] def evalCompHaus (S : CompHaus.{u}) : CondensedMod.{u} R ⥤ ModuleCat.{u + 1} R :=
  (sheafSections (coherentTopology CompHaus.{u}) (ModuleCat.{u + 1} R)).obj ⟨S⟩

/-- Evaluation of a condensed `R`-module on an extremally disconnected (`Stonean`) test object `S`,
viewed as a functor `CondensedMod.{u} R ⥤ ModuleCat.{u + 1} R`. -/
@[expose] def evalStonean (S : Stonean.{u}) : CondensedMod.{u} R ⥤ ModuleCat.{u + 1} R :=
  evalCompHaus R S.compHaus

@[simp]
lemma evalCompHaus_obj (S : CompHaus.{u}) (M : CondensedMod.{u} R) :
    (evalCompHaus R S).obj M = M.obj.obj ⟨S⟩ := rfl

@[simp]
lemma evalCompHaus_map (S : CompHaus.{u}) {M N : CondensedMod.{u} R} (f : M ⟶ N) :
    (evalCompHaus R S).map f = f.hom.app ⟨S⟩ := rfl

@[simp]
lemma evalStonean_obj (S : Stonean.{u}) (M : CondensedMod.{u} R) :
    (evalStonean R S).obj M = M.obj.obj ⟨S.compHaus⟩ := rfl

@[simp]
lemma evalStonean_map (S : Stonean.{u}) {M N : CondensedMod.{u} R} (f : M ⟶ N) :
    (evalStonean R S).map f = f.hom.app ⟨S.compHaus⟩ := rfl

/-- The canonical equivalence between condensed `R`-modules and extensive sheaves of `R`-modules on
`Stonean`. -/
def condensedModEquivExtensiveStonean :
    CondensedMod.{u} R ≌ Sheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R) :=
  have : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} R) :=
    hasLimitsOfSizeShrink.{u, u + 1, u + 1, u} _
  (Condensed.StoneanCompHaus.equivalence (ModuleCat.{u + 1} R)).symm.trans
    Presheaf.coherentExtensiveEquivalence

/-- Evaluation on a `Stonean` test object `S` factors through the equivalence with extensive
sheaves on `Stonean`. -/
def evalStoneanIsoExtensive (S : Stonean.{u}) :
    evalStonean R S ≅
      (condensedModEquivExtensiveStonean R).functor ⋙
        sheafToPresheaf (extensiveTopology Stonean.{u}) (ModuleCat.{u + 1} R) ⋙
        (evaluation Stonean.{u}ᵒᵖ (ModuleCat.{u + 1} R)).obj ⟨S⟩ :=
  Iso.refl _

instance evalCompHaus_additive (S : CompHaus.{u}) : (evalCompHaus R S).Additive where
  map_add := by intros; rfl

instance evalStonean_additive (S : Stonean.{u}) : (evalStonean R S).Additive where
  map_add := by intros; rfl

instance evalCompHaus_preservesLimitsOfShape (S : CompHaus.{u})
    (J : Type w) [Category.{v} J] [HasLimitsOfShape J (ModuleCat.{u + 1} R)] :
    PreservesLimitsOfShape J (evalCompHaus R S) := by
  change PreservesLimitsOfShape J
    (sheafToPresheaf (coherentTopology CompHaus.{u}) (ModuleCat.{u + 1} R) ⋙
      (evaluation CompHaus.{u}ᵒᵖ (ModuleCat.{u + 1} R)).obj ⟨S⟩)
  infer_instance

instance evalCompHaus_preservesFiniteLimits (S : CompHaus.{u}) :
    PreservesFiniteLimits (evalCompHaus R S) := by
  change PreservesFiniteLimits
    (sheafToPresheaf (coherentTopology CompHaus.{u}) (ModuleCat.{u + 1} R) ⋙
      (evaluation CompHaus.{u}ᵒᵖ (ModuleCat.{u + 1} R)).obj ⟨S⟩)
  infer_instance

instance evalStonean_preservesLimitsOfShape (S : Stonean.{u})
    (J : Type w) [Category.{v} J] [HasLimitsOfShape J (ModuleCat.{u + 1} R)] :
    PreservesLimitsOfShape J (evalStonean R S) :=
  evalCompHaus_preservesLimitsOfShape R S.compHaus J

instance evalStonean_preservesFiniteLimits (S : Stonean.{u}) :
    PreservesFiniteLimits (evalStonean R S) :=
  evalCompHaus_preservesFiniteLimits R S.compHaus

instance evalStonean_preservesColimitsOfShape (S : Stonean.{u})
    (J : Type w) [Category.{v} J] [HasColimitsOfShape J (ModuleCat.{u + 1} R)] :
    PreservesColimitsOfShape J (evalStonean R S) :=
  preservesColimitsOfShape_of_natIso (evalStoneanIsoExtensive R S).symm

instance evalStonean_preservesFiniteColimits (S : Stonean.{u}) :
    PreservesFiniteColimits (evalStonean R S) :=
  preservesFiniteColimits_of_natIso (evalStoneanIsoExtensive R S).symm

/-- Two morphisms of condensed `R`-modules are equal if and only if they agree on all `Stonean`
sections. -/
theorem hom_ext_iff_stonean {M N : CondensedMod.{u} R} (f g : M ⟶ N) :
    f = g ↔ ∀ S : Stonean.{u}, f.hom.app ⟨S.compHaus⟩ = g.hom.app ⟨S.compHaus⟩ := by
  constructor
  · intro h S
    rw [h]
  · intro h
    apply (condensedModEquivExtensiveStonean R).functor.map_injective
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext ⟨S⟩
    exact h S

/-- A morphism of condensed `R`-modules is zero if and only if it vanishes on all `Stonean`
sections. -/
theorem eq_zero_iff_stonean {M N : CondensedMod.{u} R} (f : M ⟶ N) :
    f = 0 ↔ ∀ S : Stonean.{u}, f.hom.app ⟨S.compHaus⟩ = 0 := by
  rw [hom_ext_iff_stonean]
  rfl

/-- A morphism of condensed `R`-modules is a monomorphism if and only if it is a monomorphism on
every `Stonean` section. -/
theorem mono_iff_stonean_sections {M N : CondensedMod.{u} R} (f : M ⟶ N) :
    Mono f ↔ ∀ S : Stonean.{u}, Mono (f.hom.app ⟨S.compHaus⟩) := by
  constructor
  · intro hf S
    exact (evalStonean R S).map_mono f
  · intro h
    constructor
    intro Z g₁ g₂ hg
    rw [hom_ext_iff_stonean]
    intro S
    have hS := h S
    apply (cancel_mono (f.hom.app ⟨S.compHaus⟩)).mp
    have := congr_arg (fun k : Z ⟶ N ↦ k.hom.app ⟨S.compHaus⟩) hg
    simpa using this

/-- A morphism of condensed `R`-modules is a monomorphism if and only if it is injective on every
`Stonean` section. -/
theorem mono_iff_injective_on_stonean {M N : CondensedMod.{u} R} (f : M ⟶ N) :
    Mono f ↔ ∀ S : Stonean.{u}, Function.Injective (f.hom.app ⟨S.compHaus⟩) := by
  rw [mono_iff_stonean_sections]
  refine forall_congr' fun S ↦ ?_
  exact ModuleCat.mono_iff_injective (f.hom.app ⟨S.compHaus⟩)

/-- A morphism of condensed `R`-modules is an epimorphism if and only if it is an epimorphism on
every `Stonean` section. -/
theorem epi_iff_stonean_sections {M N : CondensedMod.{u} R} (f : M ⟶ N) :
    Epi f ↔ ∀ S : Stonean.{u}, Epi (f.hom.app ⟨S.compHaus⟩) := by
  rw [CondensedMod.epi_iff_surjective_on_stonean R f]
  refine forall_congr' fun S ↦ ?_
  exact (ModuleCat.epi_iff_surjective (f.hom.app ⟨S.compHaus⟩)).symm

/-- A morphism of condensed `R`-modules is an isomorphism if and only if it is an isomorphism on
every `Stonean` section. -/
theorem isIso_iff_stonean_sections {M N : CondensedMod.{u} R} (f : M ⟶ N) :
    IsIso f ↔ ∀ S : Stonean.{u}, IsIso (f.hom.app ⟨S.compHaus⟩) := by
  constructor
  · intro hf S
    exact (evalStonean R S).map_isIso f
  · intro h
    have hmono : Mono f := (mono_iff_stonean_sections R f).mpr fun S ↦ by
      have := h S; infer_instance
    have hepi : Epi f := (epi_iff_stonean_sections R f).mpr fun S ↦ by
      have := h S; infer_instance
    exact isIso_of_mono_of_epi f

/-- Evaluation on a `Stonean` test object preserves kernels of condensed `R`-module morphisms. -/
def isLimitMapKernelForkStonean {M N : CondensedMod.{u} R} (f : M ⟶ N) (S : Stonean.{u}) :
    IsLimit ((evalStonean R S).mapCone (limit.cone (parallelPair f 0))) :=
  isLimitOfPreserves (evalStonean R S) (limit.isLimit _)

/-- Evaluation on a `Stonean` test object preserves cokernels of condensed `R`-module morphisms. -/
def isColimitMapCokernelCoforkStonean {M N : CondensedMod.{u} R} (f : M ⟶ N) (S : Stonean.{u}) :
    IsColimit ((evalStonean R S).mapCocone (colimit.cocone (parallelPair f 0))) :=
  isColimitOfPreserves (evalStonean R S) (colimit.isColimit _)

/-- A short complex of condensed `R`-modules is exact if and only if its evaluation on every
`Stonean` test object is exact in `ModuleCat R`. -/
theorem exact_iff_stonean_sections (C : ShortComplex (CondensedMod.{u} R)) :
    C.Exact ↔ ∀ S : Stonean.{u}, (C.map (evalStonean R S)).Exact := by
  constructor
  · intro hC S
    exact hC.map (evalStonean R S)
  · intro h
    rw [ShortComplex.exact_iff_epi_kernel_lift, epi_iff_stonean_sections]
    intro S
    have hS : Epi (kernel.lift ((evalStonean R S).map C.g) ((evalStonean R S).map C.f)
        ((C.map (evalStonean R S)).zero)) :=
      (ShortComplex.exact_iff_epi_kernel_lift _).mp (h S)
    have hcomp :
        (evalStonean R S).map (kernel.lift C.g C.f C.zero) ≫
          (PreservesKernel.iso (evalStonean R S) C.g).hom =
          kernel.lift ((evalStonean R S).map C.g) ((evalStonean R S).map C.f)
            ((C.map (evalStonean R S)).zero) := by
      apply equalizer.hom_ext
      simp only [Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι,
        kernel.lift_ι, ← Functor.map_comp]
    have heq :
        (evalStonean R S).map (kernel.lift C.g C.f C.zero) =
          kernel.lift ((evalStonean R S).map C.g) ((evalStonean R S).map C.f)
            ((C.map (evalStonean R S)).zero) ≫
            (PreservesKernel.iso (evalStonean R S) C.g).inv := by
      rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change Epi ((evalStonean R S).map (kernel.lift C.g C.f C.zero))
    rw [heq]
    exact epi_comp _ _

/-- A short complex of condensed `R`-modules is short exact if and only if its evaluation on every
`Stonean` test object is short exact in `ModuleCat R`. -/
theorem shortExact_iff_stonean_sections (C : ShortComplex (CondensedMod.{u} R)) :
    C.ShortExact ↔ ∀ S : Stonean.{u}, (C.map (evalStonean R S)).ShortExact := by
  constructor
  · intro hC S
    exact hC.map_of_exact (evalStonean R S)
  · intro h
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (exact_iff_stonean_sections R C).mpr fun S ↦ (h S).exact
    · exact (mono_iff_stonean_sections R C.f).mpr fun S ↦ (h S).mono_f
    · exact (epi_iff_stonean_sections R C.g).mpr fun S ↦ (h S).epi_g

/-- Elementwise criterion for short exactness in `CondensedMod R`: a short complex is short exact
if and only if on every `Stonean` space `S`, `f_S` is injective, `g_S` is surjective, and
`ker(g_S) = im(f_S)`. -/
theorem shortExact_iff_stonean_elements (C : ShortComplex (CondensedMod.{u} R)) :
    C.ShortExact ↔
      ∀ S : Stonean.{u},
        Function.Injective (C.f.hom.app ⟨S.compHaus⟩) ∧
        Function.Surjective (C.g.hom.app ⟨S.compHaus⟩) ∧
        (∀ x : C.X₂.obj.obj ⟨S.compHaus⟩,
          C.g.hom.app ⟨S.compHaus⟩ x = 0 →
            ∃ y : C.X₁.obj.obj ⟨S.compHaus⟩, C.f.hom.app ⟨S.compHaus⟩ y = x) := by
  rw [shortExact_iff_stonean_sections]
  refine forall_congr' fun S ↦ ?_
  constructor
  · intro hS
    refine ⟨(ModuleCat.mono_iff_injective _).mp hS.mono_f,
      (ModuleCat.epi_iff_surjective _).mp hS.epi_g, ?_⟩
    exact (ShortComplex.moduleCat_exact_iff _).mp hS.exact
  · rintro ⟨hinj, hsurj, hex⟩
    exact ShortComplex.ShortExact.mk'
      ((ShortComplex.moduleCat_exact_iff _).mpr hex)
      ((ModuleCat.mono_iff_injective _).mpr hinj)
      ((ModuleCat.epi_iff_surjective _).mpr hsurj)

end StoneanEvaluation

/-! ### Grothendieck AB4, AB5, and AB4* Exactness Packaging -/

section GrothendieckExactness

variable (R : Type (u + 1)) [Ring R]

/-- By Grothendieck's axiom `AB4*`, arbitrary products in `CondensedMod.{u} R` preserve
short exact sequences. -/
theorem shortExact_lim_discrete {ι : Type (u + 1)}
    (C : ShortComplex (Discrete ι ⥤ CondensedMod.{u} R)) (hC : C.ShortExact) :
    (C.map lim).ShortExact :=
  hC.map_of_exact lim

/-- By Grothendieck's axiom `AB4*`, arbitrary products of epimorphisms in `CondensedMod.{u} R` are
epimorphisms. -/
theorem epi_pi_map_of_epi {ι : Type (u + 1)} {M N : ι → CondensedMod.{u} R}
    (f : ∀ i, M i ⟶ N i) [∀ i, Epi (f i)] :
    Epi (Limits.Pi.map f) := by
  let α : Discrete.functor M ⟶ Discrete.functor N :=
    Discrete.natTrans (fun i ↦ f i.as)
  have happ : ∀ i : Discrete ι, Epi (α.app i) := fun ⟨i⟩ ↦ inferInstanceAs (Epi (f i))
  have hnat : Epi α := NatTrans.epi_of_epi_app α
  exact lim.map_epi α

/-- By Grothendieck's axiom `AB4`, arbitrary coproducts in `CondensedMod.{u} R` preserve
short exact sequences. -/
theorem shortExact_colim_discrete {ι : Type (u + 1)}
    (C : ShortComplex (Discrete ι ⥤ CondensedMod.{u} R)) (hC : C.ShortExact) :
    (C.map colim).ShortExact :=
  hC.map_of_exact colim

/-- By Grothendieck's axiom `AB4`, arbitrary coproducts of monomorphisms in `CondensedMod.{u} R`
are monomorphisms. -/
theorem mono_sigma_map_of_mono {ι : Type (u + 1)} {M N : ι → CondensedMod.{u} R}
    (f : ∀ i, M i ⟶ N i) [∀ i, Mono (f i)] :
    Mono (Limits.Sigma.map f) := by
  let α : Discrete.functor M ⟶ Discrete.functor N :=
    Discrete.natTrans (fun i ↦ f i.as)
  have happ : ∀ i : Discrete ι, Mono (α.app i) := fun ⟨i⟩ ↦ inferInstanceAs (Mono (f i))
  have hnat : Mono α := NatTrans.mono_of_mono_app α
  exact colim.map_mono α

/-- By Grothendieck's axiom `AB5`, filtered colimits in `CondensedMod.{u} R` preserve
short exact sequences. -/
theorem shortExact_colim_filtered {J : Type (u + 1)} [Category.{u + 1} J] [IsFiltered J]
    (C : ShortComplex (J ⥤ CondensedMod.{u} R)) (hC : C.ShortExact) :
    (C.map colim).ShortExact :=
  hC.map_of_exact colim

end GrothendieckExactness

section LightGrothendieckExactness

/-- In `LightCondMod.{u} R`, countable products preserve short exact sequences (`CountableAB4*`). -/
theorem light_shortExact_lim_countable {R : Type u} [Ring R] {ι : Type} [Countable ι]
    (C : ShortComplex (Discrete ι ⥤ LightCondMod.{u} R)) (hC : C.ShortExact) :
    (C.map lim).ShortExact :=
  hC.map_of_exact lim

/-- In `LightCondMod.{u} R`, filtered colimits preserve short exact sequences (`AB5`). -/
theorem light_shortExact_colim_filtered {R : Type u} [Ring R]
    {J : Type u} [Category.{u} J] [IsFiltered J]
    (C : ShortComplex (J ⥤ LightCondMod.{u} R)) (hC : C.ShortExact) :
    (C.map colim).ShortExact :=
  hC.map_of_exact colim

end LightGrothendieckExactness

/-! ### Free Condensed Modules `R[S]`, Adjunction Equivalences, and Stonean Projectivity -/

section FreeGenerators

variable (R : Type (u + 1)) [Ring R]

/-- The canonical adjunction equivalence `Hom(R[S], M) ≃ M(S)` identifying morphisms from the free
condensed `R`-module on a compact Hausdorff space `S` into `M` with `S`-sections of `M`. -/
def freeCondensedModAdjunctionHomEquiv (S : CompHaus.{u}) (M : CondensedMod.{u} R) :
    ((Condensed.free R).obj S.toCondensed ⟶ M) ≃ M.obj.obj ⟨S⟩ :=
  ((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed M).trans <|
    (fullyFaithfulSheafToPresheaf (coherentTopology CompHaus.{u}) (Type (u + 1))).homEquiv.trans
      uliftYonedaEquiv

lemma freeCondensedModAdjunctionHomEquiv_apply (S : CompHaus.{u}) (M : CondensedMod.{u} R)
    (f : (Condensed.free R).obj S.toCondensed ⟶ M) :
    freeCondensedModAdjunctionHomEquiv R S M f =
      uliftYonedaEquiv (((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed M f).hom) := by
  rfl

lemma freeCondensedModAdjunctionHomEquiv_comp_right (S : CompHaus.{u})
    {M N : CondensedMod.{u} R} (f : (Condensed.free R).obj S.toCondensed ⟶ M) (g : M ⟶ N) :
    freeCondensedModAdjunctionHomEquiv R S N (f ≫ g) =
      g.hom.app ⟨S⟩ (freeCondensedModAdjunctionHomEquiv R S M f) := by
  change uliftYonedaEquiv
      (((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed N (f ≫ g)).hom) =
    g.hom.app ⟨S⟩ (uliftYonedaEquiv
      (((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed M f).hom))
  rw [Adjunction.homEquiv_naturality_right]
  rfl

lemma freeCondensedModAdjunctionHomEquiv_comp_left {S T : CompHaus.{u}}
    (φ : S ⟶ T) (M : CondensedMod.{u} R)
    (f : (Condensed.free R).obj T.toCondensed ⟶ M) :
    freeCondensedModAdjunctionHomEquiv R S M
      ((Condensed.free R).map (compHausToCondensed.map φ) ≫ f) =
      M.obj.map ⟨φ⟩ (freeCondensedModAdjunctionHomEquiv R T M f) := by
  change uliftYonedaEquiv
      (((Condensed.freeForgetAdjunction R).homEquiv S.toCondensed M
        ((Condensed.free R).map (compHausToCondensed.map φ) ≫ f)).hom) =
    M.obj.map ⟨φ⟩ (uliftYonedaEquiv
      (((Condensed.freeForgetAdjunction R).homEquiv T.toCondensed M f).hom))
  rw [Adjunction.homEquiv_naturality_left]
  change uliftYonedaEquiv
      (CategoryTheory.uliftYoneda.map φ ≫
        ((Condensed.freeForgetAdjunction R).homEquiv T.toCondensed M f).hom) = _
  exact (uliftYonedaEquiv_naturality
    (((Condensed.freeForgetAdjunction R).homEquiv T.toCondensed M f).hom) φ.op).symm

@[simp]
lemma freeCondensedModAdjunctionHomEquiv_symm_comp_right (S : CompHaus.{u})
    {M N : CondensedMod.{u} R} (x : M.obj.obj ⟨S⟩) (g : M ⟶ N) :
    (freeCondensedModAdjunctionHomEquiv R S M).symm x ≫ g =
      (freeCondensedModAdjunctionHomEquiv R S N).symm (g.hom.app ⟨S⟩ x) := by
  apply (freeCondensedModAdjunctionHomEquiv R S N).injective
  rw [freeCondensedModAdjunctionHomEquiv_comp_right, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

@[simp]
lemma freeCondensedModAdjunctionHomEquiv_symm_comp_left {S T : CompHaus.{u}}
    (φ : S ⟶ T) (M : CondensedMod.{u} R) (x : M.obj.obj ⟨T⟩) :
    (Condensed.free R).map (compHausToCondensed.map φ) ≫
        (freeCondensedModAdjunctionHomEquiv R T M).symm x =
      (freeCondensedModAdjunctionHomEquiv R S M).symm (M.obj.map ⟨φ⟩ x) := by
  apply (freeCondensedModAdjunctionHomEquiv R S M).injective
  rw [freeCondensedModAdjunctionHomEquiv_comp_left, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

lemma freeCondensedModAdjunctionHomEquiv_zero (S : CompHaus.{u}) (M : CondensedMod.{u} R) :
    freeCondensedModAdjunctionHomEquiv R S M 0 = 0 := by
  have h : (0 : (Condensed.free R).obj S.toCondensed ⟶ M) =
      (0 : (Condensed.free R).obj S.toCondensed ⟶ M) ≫ (0 : M ⟶ M) := by simp
  rw [h, freeCondensedModAdjunctionHomEquiv_comp_right]
  exact map_zero ((0 : M ⟶ M).hom.app ⟨S⟩).hom

lemma freeCondensedModAdjunctionHomEquiv_add (S : CompHaus.{u}) (M : CondensedMod.{u} R)
    (f g : (Condensed.free R).obj S.toCondensed ⟶ M) :
    freeCondensedModAdjunctionHomEquiv R S M (f + g) =
      freeCondensedModAdjunctionHomEquiv R S M f +
        freeCondensedModAdjunctionHomEquiv R S M g := by
  let codiag : M ⊞ M ⟶ M := biprod.desc (𝟙 M) (𝟙 M)
  have hfg : f + g = biprod.lift f g ≫ codiag := by
    simp [codiag]
  rw [hfg, freeCondensedModAdjunctionHomEquiv_comp_right]
  have h1 : freeCondensedModAdjunctionHomEquiv R S M f =
      (biprod.fst : M ⊞ M ⟶ M).hom.app ⟨S⟩
        (freeCondensedModAdjunctionHomEquiv R S (M ⊞ M) (biprod.lift f g)) := by
    rw [← freeCondensedModAdjunctionHomEquiv_comp_right, biprod.lift_fst]
  have h2 : freeCondensedModAdjunctionHomEquiv R S M g =
      (biprod.snd : M ⊞ M ⟶ M).hom.app ⟨S⟩
        (freeCondensedModAdjunctionHomEquiv R S (M ⊞ M) (biprod.lift f g)) := by
    rw [← freeCondensedModAdjunctionHomEquiv_comp_right, biprod.lift_snd]
  have hcodiag : codiag = biprod.fst + biprod.snd := by
    apply biprod.hom_ext' <;> simp [codiag]
  rw [h1, h2, hcodiag]
  rfl

/-- The adjunction equivalence `Hom(R[S], M) ≃+ M(S)` as an additive group isomorphism. -/
def freeCondensedModAdjunctionAddEquiv (S : CompHaus.{u}) (M : CondensedMod.{u} R) :
    ((Condensed.free R).obj S.toCondensed ⟶ M) ≃+ M.obj.obj ⟨S⟩ :=
  { freeCondensedModAdjunctionHomEquiv R S M with
    map_add' := freeCondensedModAdjunctionHomEquiv_add R S M }

@[simp]
lemma freeCondensedModAdjunctionAddEquiv_apply (S : CompHaus.{u}) (M : CondensedMod.{u} R)
    (f : (Condensed.free R).obj S.toCondensed ⟶ M) :
    freeCondensedModAdjunctionAddEquiv R S M f =
      freeCondensedModAdjunctionHomEquiv R S M f := by
  rfl

/-- For every extremally disconnected (`Stonean`) space `S`, the free condensed `R`-module
`R[S]` is projective in `CondensedMod.{u} R`. -/
theorem projective_free_stonean (S : Stonean.{u}) :
    Projective ((Condensed.free R).obj S.toCondensed) where
  factors {E X} f e he := by
    let f' : (Condensed.free R).obj S.compHaus.toCondensed ⟶ X := f
    have hsurj := (CondensedMod.epi_iff_surjective_on_stonean R e).mp he S
    obtain ⟨x, hx⟩ := hsurj (freeCondensedModAdjunctionHomEquiv R S.compHaus X f')
    refine ⟨(freeCondensedModAdjunctionHomEquiv R S.compHaus E).symm x, ?_⟩
    change (freeCondensedModAdjunctionHomEquiv R S.compHaus E).symm x ≫ e = f'
    rw [freeCondensedModAdjunctionHomEquiv_symm_comp_right, hx, Equiv.symm_apply_apply]

end FreeGenerators

section LightFreeGenerators

/-- The canonical adjunction equivalence `Hom(R[S], M) ≃ M(S)` for light condensed `R`-modules
on a light profinite space `S`. -/
def freeLightCondModAdjunctionHomEquiv {R : Type u} [Ring R]
    (S : LightProfinite.{u}) (M : LightCondMod.{u} R) :
    ((LightCondensed.free R).obj S.toCondensed ⟶ M) ≃ M.obj.obj ⟨S⟩ :=
  ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed M).trans
    (coherentTopology LightProfinite.{u}).yonedaEquiv

lemma freeLightCondModAdjunctionHomEquiv_comp_right {R : Type u} [Ring R]
    (S : LightProfinite.{u}) {M N : LightCondMod.{u} R}
    (f : (LightCondensed.free R).obj S.toCondensed ⟶ M) (g : M ⟶ N) :
    freeLightCondModAdjunctionHomEquiv S N (f ≫ g) =
      g.hom.app ⟨S⟩ (freeLightCondModAdjunctionHomEquiv S M f) := by
  change (coherentTopology LightProfinite.{u}).yonedaEquiv
      ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed N (f ≫ g)) =
    g.hom.app ⟨S⟩ ((coherentTopology LightProfinite.{u}).yonedaEquiv
      ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed M f))
  rw [Adjunction.homEquiv_naturality_right]
  rfl

lemma freeLightCondModAdjunctionHomEquiv_comp_left {R : Type u} [Ring R]
    {S T : LightProfinite.{u}} (φ : S ⟶ T) (M : LightCondMod.{u} R)
    (f : (LightCondensed.free R).obj T.toCondensed ⟶ M) :
    freeLightCondModAdjunctionHomEquiv S M
      ((LightCondensed.free R).map (lightProfiniteToLightCondSet.map φ) ≫ f) =
      M.obj.map ⟨φ⟩ (freeLightCondModAdjunctionHomEquiv T M f) := by
  change (coherentTopology LightProfinite.{u}).yonedaEquiv
      ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed M
        ((LightCondensed.free R).map (lightProfiniteToLightCondSet.map φ) ≫ f)) =
    M.obj.map ⟨φ⟩ ((coherentTopology LightProfinite.{u}).yonedaEquiv
      ((LightCondensed.freeForgetAdjunction R).homEquiv T.toCondensed M f))
  rw [Adjunction.homEquiv_naturality_left]
  exact (GrothendieckTopology.yonedaEquiv_naturality (coherentTopology LightProfinite.{u})
    ((LightCondensed.freeForgetAdjunction R).homEquiv T.toCondensed M f) φ).symm

end LightFreeGenerators

/-! ### Exactness of Discrete Condensed Modules -/

section DiscreteExactness

variable (R : Type (u + 1)) [Ring R]

/-- The discrete (locally constant) condensed module functor
`CondensedMod.LocallyConstant.functor R : ModuleCat.{u + 1} R ⥤ CondensedMod.{u} R`
both preserves and reflects short exact sequences. -/
theorem discreteMod_exact_bridge (C : ShortComplex (ModuleCat.{u + 1} R)) :
    C.ShortExact ↔ (C.map (CondensedMod.LocallyConstant.functor R)).ShortExact := by
  rw [shortExact_iff_stonean_elements]
  constructor
  · intro hC S
    have hinj : Function.Injective C.f := (ModuleCat.mono_iff_injective C.f).mp hC.mono_f
    have hsurj : Function.Surjective C.g := (ModuleCat.epi_iff_surjective C.g).mp hC.epi_g
    have hex : ∀ x : C.X₂, C.g x = 0 → ∃ y : C.X₁, C.f y = x :=
      (ShortComplex.moduleCat_exact_iff C).mp hC.exact
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      refine LocallyConstant.ext fun s ↦ ?_
      exact hinj (congr_arg (fun f : LocallyConstant S.compHaus C.X₂ ↦ f s) hab)
    · intro b
      let b' : LocallyConstant S.compHaus C.X₃ := b
      obtain ⟨sec, hsec⟩ := hsurj.hasRightInverse
      refine ⟨b'.map sec, ?_⟩
      refine LocallyConstant.ext fun s ↦ ?_
      exact hsec (b' s)
    · intro a ha
      let a' : LocallyConstant S.compHaus C.X₂ := a
      classical
      let lift : C.X₂ → C.X₁ := fun x ↦
        if hx : C.g x = 0 then (hex x hx).choose else 0
      refine ⟨a'.map lift, ?_⟩
      refine LocallyConstant.ext fun s ↦ ?_
      have hs : C.g (a' s) = 0 := congr_arg (fun f : LocallyConstant S.compHaus C.X₃ ↦ f s) ha
      change C.f (lift (a' s)) = a' s
      dsimp only [lift]
      rw [dite_eq_left hs]
      exact (hex (a' s) hs).choose_spec
  · intro h
    let S₀ : Stonean.{u} := Stonean.of PUnit.{u + 1}
    obtain ⟨hinj, hsurj, hex⟩ := h S₀
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, hy⟩ := hex (LocallyConstant.const S₀.compHaus x)
        (LocallyConstant.ext fun _ ↦ hx)
      let y' : LocallyConstant S₀.compHaus C.X₁ := y
      exact ⟨y' PUnit.unit,
        congr_arg (fun f : LocallyConstant S₀.compHaus C.X₂ ↦ f PUnit.unit) hy⟩
    · rw [ModuleCat.mono_iff_injective]
      intro x₁ x₂ hx
      have hconst :
          ((C.map (CondensedMod.LocallyConstant.functor R)).f.hom.app ⟨S₀.compHaus⟩)
            (LocallyConstant.const S₀.compHaus x₁) =
          ((C.map (CondensedMod.LocallyConstant.functor R)).f.hom.app ⟨S₀.compHaus⟩)
            (LocallyConstant.const S₀.compHaus x₂) :=
        LocallyConstant.ext fun _ ↦ hx
      exact congr_arg (fun f : LocallyConstant S₀.compHaus C.X₁ ↦ f PUnit.unit) (hinj hconst)
    · rw [ModuleCat.epi_iff_surjective]
      intro z
      obtain ⟨y, hy⟩ := hsurj (LocallyConstant.const S₀.compHaus z)
      let y' : LocallyConstant S₀.compHaus C.X₂ := y
      exact ⟨y' PUnit.unit,
        congr_arg (fun f : LocallyConstant S₀.compHaus C.X₃ ↦ f PUnit.unit) hy⟩

/-- The constant-sheaf discrete condensed module functor
`Condensed.discrete (ModuleCat.{u + 1} R)` preserves and reflects short exact sequences. -/
theorem discrete_shortExact_iff (C : ShortComplex (ModuleCat.{u + 1} R)) :
    C.ShortExact ↔ (C.map (Condensed.discrete (ModuleCat.{u + 1} R))).ShortExact := by
  rw [discreteMod_exact_bridge R C]
  exact ShortComplex.shortExact_iff_of_iso
    (ShortComplex.mapNatIso C (CondensedMod.LocallyConstant.functorIsoDiscrete R))

end DiscreteExactness

section LightDiscreteExactness

/-- The discrete (locally constant) light condensed module functor
`LightCondMod.LocallyConstant.functor R : ModuleCat.{u} R ⥤ LightCondMod.{u} R`
preserves short exact sequences. -/
theorem lightDiscreteMod_shortExact_of_shortExact {R : Type u} [Ring R]
    (C : ShortComplex (ModuleCat.{u} R)) (hC : C.ShortExact) :
    (C.map (LightCondMod.LocallyConstant.functor R)).ShortExact := by
  have hinj : Function.Injective C.f := (ModuleCat.mono_iff_injective C.f).mp hC.mono_f
  have hsurj : Function.Surjective C.g := (ModuleCat.epi_iff_surjective C.g).mp hC.epi_g
  have hex : ∀ x : C.X₂, C.g x = 0 → ∃ y : C.X₁, C.f y = x :=
    (ShortComplex.moduleCat_exact_iff C).mp hC.exact
  let D : ShortComplex (LightCondMod.{u} R) := C.map (LightCondMod.LocallyConstant.functor R)
  have hmono : Mono D.f := by
    constructor
    intro Z a b hab
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext ⟨S⟩
    ext z
    refine LocallyConstant.ext fun s ↦ ?_
    have habS : (a ≫ D.f).hom.app ⟨S⟩ z = (b ≫ D.f).hom.app ⟨S⟩ z := by
      rw [hab]
    let fa : LocallyConstant S C.X₂ := (a ≫ D.f).hom.app ⟨S⟩ z
    let fb : LocallyConstant S C.X₂ := (b ≫ D.f).hom.app ⟨S⟩ z
    have habS' : fa = fb := habS
    have hab' := congr_arg (fun f : LocallyConstant S C.X₂ ↦ f s) habS'
    let za : LocallyConstant S C.X₁ := a.hom.app ⟨S⟩ z
    let zb : LocallyConstant S C.X₁ := b.hom.app ⟨S⟩ z
    change C.f (za s) = C.f (zb s) at hab'
    exact hinj hab'
  have hepi : Epi D.g := by
    rw [LightCondMod.epi_iff_locallySurjective_on_lightProfinite]
    intro S y
    let y' : LocallyConstant S C.X₃ := y
    obtain ⟨sec, hsec⟩ := hsurj.hasRightInverse
    refine ⟨S, 𝟙 S, Function.surjective_id, y'.map sec, ?_⟩
    refine LocallyConstant.ext fun s ↦ ?_
    exact hsec (y' s)
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  rw [LightCondMod.epi_iff_locallySurjective_on_lightProfinite]
  intro S y
  have hky : D.g.hom.app ⟨S⟩ ((kernel.ι D.g).hom.app ⟨S⟩ y) = 0 := by
    have hcomp := congr_arg
      (fun k : kernel D.g ⟶ D.X₃ ↦ k.hom.app ⟨S⟩ y) (kernel.condition D.g)
    exact hcomp
  let a : LocallyConstant S C.X₂ := (kernel.ι D.g).hom.app ⟨S⟩ y
  classical
  let lift : C.X₂ → C.X₁ := fun x ↦
    if hx : C.g x = 0 then (hex x hx).choose else 0
  refine ⟨S, 𝟙 S, Function.surjective_id, a.map lift, ?_⟩
  let evS : LightCondMod.{u} R ⥤ ModuleCat.{u} R :=
    sheafToPresheaf (coherentTopology LightProfinite.{u}) (ModuleCat.{u} R) ⋙
      (evaluation LightProfinite.{u}ᵒᵖ (ModuleCat.{u} R)).obj ⟨S⟩
  have hι_mono : Mono ((kernel.ι D.g).hom.app ⟨S⟩) := evS.map_mono (kernel.ι D.g)
  apply (ModuleCat.mono_iff_injective _).mp hι_mono
  have hcomp_lift :
      (kernel.ι D.g).hom.app ⟨S⟩ ((kernel.lift D.g D.f D.zero).hom.app ⟨S⟩ (a.map lift)) =
        D.f.hom.app ⟨S⟩ (a.map lift) :=
    congr_arg (fun k : D.X₁ ⟶ D.X₂ ↦ k.hom.app ⟨S⟩ (a.map lift))
      (kernel.lift_ι D.g D.f D.zero)
  change (kernel.ι D.g).hom.app ⟨S⟩ ((kernel.lift D.g D.f D.zero).hom.app ⟨S⟩ (a.map lift)) =
    (kernel.ι D.g).hom.app ⟨S⟩ ((kernel D.g).obj.map ⟨𝟙 S⟩ y)
  rw [hcomp_lift]
  have hidy : (kernel D.g).obj.map ⟨𝟙 S⟩ y = y := by
    change (kernel D.g).obj.map (𝟙 (op S)) y = y
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hidy]
  refine LocallyConstant.ext fun s ↦ ?_
  have hs : C.g (a s) = 0 := congr_arg (fun f : LocallyConstant S C.X₃ ↦ f s) hky
  change C.f (lift (a s)) = a s
  dsimp only [lift]
  rw [dite_eq_left hs]
  exact (hex (a s) hs).choose_spec

end LightDiscreteExactness

/-! ### Internal Projectivity in `LightCondMod R` and `LightCondAb` -/

section InternalProjectivity

variable {R : Type u} [CommRing R]

/-- Internally projective objects in `LightCondMod.{u} R` are closed under retracts. -/
theorem lightInternallyProjective_retract {P Q : LightCondMod.{u} R}
    (r : Retract Q P) [InternallyProjective P] :
    InternallyProjective Q :=
  CategoryTheory.InternallyProjective.ofRetract r

/-- Internally projective objects in `LightCondMod.{u} R` are invariant under isomorphism. -/
theorem lightInternallyProjective_of_iso {P Q : LightCondMod.{u} R}
    (e : P ≅ Q) [InternallyProjective P] :
    InternallyProjective Q :=
  lightInternallyProjective_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

private lemma tensorLeft_additive (Y : LightCondMod.{u} R) :
    (tensorLeft Y).Additive := by
  have : HasFiniteBiproducts (LightCondMod.{u} R) := Abelian.hasFiniteBiproducts
  have : PreservesFiniteColimits (tensorLeft Y) := inferInstance
  have : PreservesBinaryBiproducts (tensorLeft Y) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft Y)
  have : (tensorLeft Y).PreservesZeroMorphisms := by
    constructor
    intro A B
    have hinit : IsInitial (Y ⊗ (0 : LightCondMod.{u} R)) :=
      IsInitial.ofUniqueHom
        (fun Z ↦ MonoidalClosed.uncurry (0 : (0 : LightCondMod.{u} R) ⟶ (ihom Y).obj Z))
        (fun Z m ↦ by
          apply MonoidalClosed.curry_injective
          exact (Limits.isZero_zero _).eq_of_src _ _)
    have h0B : (tensorLeft Y).map (0 : (0 : LightCondMod.{u} R) ⟶ B) = 0 :=
      hinit.hom_ext _ _
    have hfac : (0 : A ⟶ B) = (0 : A ⟶ (0 : LightCondMod.{u} R)) ≫ (0 : 0 ⟶ B) := by simp
    rw [hfac, Functor.map_comp, h0B, comp_zero]
  exact Functor.additive_of_preservesBinaryBiproducts (tensorLeft Y)

private lemma tensorRight_additive (Y : LightCondMod.{u} R) :
    (tensorRight Y).Additive := by
  have : (tensorLeft Y).Additive := tensorLeft_additive Y
  exact Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight Y)

private lemma pre_zero (P Q X : LightCondMod.{u} R) :
    (MonoidalClosed.pre (0 : P ⟶ Q)).app X = 0 := by
  have htr : (tensorRight ((ihom Q).obj X)).Additive := tensorRight_additive _
  have htl : (tensorLeft P).Additive := tensorLeft_additive P
  apply MonoidalClosed.uncurry_injective
  have h0r : (0 : P ⟶ Q) ▷ (ihom Q).obj X = 0 :=
    (tensorRight ((ihom Q).obj X)).map_zero (X := P) (Y := Q)
  have h0l : MonoidalClosed.uncurry (0 : (ihom Q).obj X ⟶ (ihom P).obj X) = 0 := by
    rw [MonoidalClosed.uncurry_eq]
    have : P ◁ (0 : (ihom Q).obj X ⟶ (ihom P).obj X) = 0 :=
      (tensorLeft P).map_zero (X := (ihom Q).obj X) (Y := (ihom P).obj X)
    rw [this, zero_comp]
  rw [MonoidalClosed.uncurry_pre, h0r, zero_comp, h0l]

private lemma pre_add {P Q : LightCondMod.{u} R} (f g : P ⟶ Q) (X : LightCondMod.{u} R) :
    (MonoidalClosed.pre (f + g)).app X =
      (MonoidalClosed.pre f).app X + (MonoidalClosed.pre g).app X := by
  have htr : (tensorRight ((ihom Q).obj X)).Additive := tensorRight_additive _
  have htl : (tensorLeft P).Additive := tensorLeft_additive P
  apply MonoidalClosed.uncurry_injective
  have hwr : (f + g) ▷ (ihom Q).obj X = f ▷ (ihom Q).obj X + g ▷ (ihom Q).obj X :=
    htr.map_add
  have hwl : P ◁ ((MonoidalClosed.pre f).app X + (MonoidalClosed.pre g).app X) =
      P ◁ (MonoidalClosed.pre f).app X + P ◁ (MonoidalClosed.pre g).app X :=
    htl.map_add
  rw [MonoidalClosed.uncurry_pre, hwr, Preadditive.add_comp,
    MonoidalClosed.uncurry_eq, hwl, Preadditive.add_comp,
    ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre]

private lemma pre_comp_app {P Q S : LightCondMod.{u} R} (f : P ⟶ Q) (g : Q ⟶ S)
    (X : LightCondMod.{u} R) :
    (MonoidalClosed.pre (f ≫ g)).app X =
      (MonoidalClosed.pre g).app X ≫ (MonoidalClosed.pre f).app X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq, comp_whiskerRight_assoc,
    whiskerLeft_comp_assoc]
  have hf : P ◁ (MonoidalClosed.pre f).app X ≫ (ihom.ev P).app X =
      f ▷ (ihom Q).obj X ≫ (ihom.ev Q).app X := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  have hg : Q ◁ (MonoidalClosed.pre g).app X ≫ (ihom.ev Q).app X =
      g ▷ (ihom S).obj X ≫ (ihom.ev S).app X := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  rw [hf, whisker_exchange_assoc, hg]

private lemma pre_sum {ι : Type w} (s : Finset ι) {P Q : LightCondMod.{u} R}
    (f : ι → (P ⟶ Q)) (X : LightCondMod.{u} R) :
    (MonoidalClosed.pre (∑ i ∈ s, f i)).app X = ∑ i ∈ s, (MonoidalClosed.pre (f i)).app X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [pre_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pre_add, ih]

/-- The zero object in `LightCondMod.{u} R` is internally projective. -/
theorem lightInternallyProjective_zero :
    InternallyProjective (0 : LightCondMod.{u} R) := by
  rw [LightCondensed.internallyProjective_iff_tensor_condition]
  intro A B e _ S g
  refine ⟨S, 𝟙 S, Function.surjective_id, 0, ?_⟩
  have : (tensorRight ((LightCondensed.free R).obj S.toCondensed)).Additive :=
    tensorRight_additive _
  have h0 : IsZero ((0 : LightCondMod.{u} R) ⊗ (LightCondensed.free R).obj S.toCondensed) :=
    Functor.map_isZero (tensorRight ((LightCondensed.free R).obj S.toCondensed))
      (Limits.isZero_zero _)
  exact h0.eq_of_src _ _

private def ihomBiproductIso {ι : Type w} [Finite ι] (P : ι → LightCondMod.{u} R)
    [HasBiproduct P] (X : LightCondMod.{u} R) [HasBiproduct fun i ↦ (ihom (P i)).obj X] :
    (ihom (⨁ P)).obj X ≅ ⨁ fun i ↦ (ihom (P i)).obj X := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine
    { hom := biproduct.lift fun i ↦ (MonoidalClosed.pre (biproduct.ι P i)).app X
      inv := biproduct.desc fun i ↦ (MonoidalClosed.pre (biproduct.π P i)).app X
      hom_inv_id := by
        rw [biproduct.lift_desc]
        have hcomp : ∀ i : ι,
            (MonoidalClosed.pre (biproduct.ι P i)).app X ≫
              (MonoidalClosed.pre (biproduct.π P i)).app X =
              (MonoidalClosed.pre (biproduct.π P i ≫ biproduct.ι P i)).app X :=
          fun i ↦ (pre_comp_app (biproduct.π P i) (biproduct.ι P i) X).symm
        simp_rw [hcomp]
        rw [← pre_sum, biproduct.total, MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro i
        apply biproduct.hom_ext
        intro j
        rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
          biproduct.ι_π, ← pre_comp_app, biproduct.ι_π]
        by_cases hij : j = i
        · subst hij
          simp [MonoidalClosed.pre_id]
        · have hji : i ≠ j := Ne.symm hij
          simp [hij, hji, pre_zero] }

/-- Internally projective objects in `LightCondMod.{u} R` are closed under finite biproducts. -/
theorem lightInternallyProjective_finiteBiproduct {ι : Type w} [Finite ι]
    (P : ι → LightCondMod.{u} R) [HasBiproduct P]
    [∀ i, InternallyProjective (P i)] :
    InternallyProjective (⨁ P) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : HasFiniteBiproducts (LightCondMod.{u} R) := Abelian.hasFiniteBiproducts
  constructor
  constructor
  intro A B e he
  have hpi : Epi (biproduct.map fun i ↦ (ihom (P i)).map e) := by
    constructor
    intro Z g₁ g₂ hg
    apply biproduct.hom_ext'
    intro i
    have hi : Epi ((ihom (P i)).map e) := inferInstance
    apply (cancel_epi ((ihom (P i)).map e)).mp
    have := congr_arg (fun k ↦ biproduct.ι _ i ≫ k) hg
    simpa [biproduct.ι_map_assoc] using this
  have hnat :
      (ihom (⨁ P)).map e ≫ (ihomBiproductIso P B).hom =
        (ihomBiproductIso P A).hom ≫ biproduct.map fun i ↦ (ihom (P i)).map e := by
    apply biproduct.hom_ext
    intro i
    dsimp only [ihomBiproductIso]
    rw [Category.assoc, biproduct.lift_π, Category.assoc, biproduct.map_π]
    change (ihom (⨁ P)).map e ≫ (MonoidalClosed.pre (biproduct.ι P i)).app B =
      ((biproduct.lift fun j ↦ (MonoidalClosed.pre (biproduct.ι P j)).app A) ≫
        biproduct.π (fun j ↦ (ihom (P j)).obj A) i) ≫ (ihom (P i)).map e
    rw [biproduct.lift_π]
    exact (MonoidalClosed.pre (biproduct.ι P i)).naturality e
  have heq :
      (ihom (⨁ P)).map e =
        (ihomBiproductIso P A).hom ≫ (biproduct.map fun i ↦ (ihom (P i)).map e) ≫
          (ihomBiproductIso P B).inv := by
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [heq]
  exact epi_comp _ _

/-- Binary biproducts of internally projective objects in `LightCondMod.{u} R` are internally
projective. -/
theorem lightInternallyProjective_biprod (P Q : LightCondMod.{u} R)
    [InternallyProjective P] [InternallyProjective Q] :
    InternallyProjective (P ⊞ Q) := by
  have : HasFiniteBiproducts (LightCondMod.{u} R) := Abelian.hasFiniteBiproducts
  let f : Fin 2 → LightCondMod.{u} R := ![P, Q]
  have hf : ∀ i : Fin 2, InternallyProjective (f i) := by
    intro i
    fin_cases i <;> simpa [f]
  have : InternallyProjective (⨁ f) := lightInternallyProjective_finiteBiproduct f
  let descMap : (⨁ f) ⟶ P ⊞ Q := biproduct.desc fun i ↦
    match i with
    | ⟨0, _⟩ => biprod.inl
    | ⟨1, _⟩ => biprod.inr
  let liftMap : P ⊞ Q ⟶ (⨁ f) :=
    biprod.desc (biproduct.ι f 0) (biproduct.ι f 1)
  let e : (⨁ f) ≅ P ⊞ Q :=
    { hom := descMap
      inv := liftMap
      hom_inv_id := by
        apply biproduct.hom_ext'
        intro i
        fin_cases i
        · dsimp only [descMap, liftMap]
          rw [biproduct.ι_desc_assoc]
          exact (biprod.inl_desc _ _).trans (Category.comp_id _).symm
        · dsimp only [descMap, liftMap]
          rw [biproduct.ι_desc_assoc]
          exact (biprod.inr_desc _ _).trans (Category.comp_id _).symm
      inv_hom_id := by
        apply biprod.hom_ext'
        · dsimp only [descMap, liftMap]
          rw [← Category.assoc]
          change (biprod.inl ≫ biprod.desc (biproduct.ι f 0) (biproduct.ι f 1)) ≫ descMap =
            biprod.inl ≫ 𝟙 (P ⊞ Q)
          rw [biprod.inl_desc]
          exact (biproduct.ι_desc _ _).trans (Category.comp_id _).symm
        · dsimp only [descMap, liftMap]
          rw [← Category.assoc]
          change (biprod.inr ≫ biprod.desc (biproduct.ι f 0) (biproduct.ι f 1)) ≫ descMap =
            biprod.inr ≫ 𝟙 (P ⊞ Q)
          rw [biprod.inr_desc]
          exact (biproduct.ι_desc _ _).trans (Category.comp_id _).symm }
  exact lightInternallyProjective_of_iso e

end InternalProjectivity

/-! ### Non-Degenerate Witness: The Null-Sequence Generator in `LightCondMod R` and `LightCondAb` -/

section NullSeqWitness

open LightProfinite OnePoint

/-- The canonical projection `R[ℕ∪{∞}] ⟶ R[*]` induced by the unique map `ℕ∪{∞} ⟶ *`. -/
def nullSeqAugmentation (R : Type) [CommRing R] :
    (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed ⟶
      (LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed :=
  (LightCondensed.free R).map <|
    lightProfiniteToLightCondSet.map <|
      ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

/-- The canonical section `R[*] ⟶ R[ℕ∪{∞}]` picking out the limit point `∞ ∈ ℕ∪{∞}`. -/
def nullSeqInftySection (R : Type) [CommRing R] :
    (LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed ⟶
      (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed :=
  (LightCondensed.free R).map <|
    lightProfiniteToLightCondSet.map <|
      ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : ℕ∪{∞}), continuous_const⟩

@[simp]
lemma nullSeqInftySection_comp_augmentation (R : Type) [CommRing R] :
    nullSeqInftySection R ≫ nullSeqAugmentation R = 𝟙 _ := by
  dsimp [nullSeqInftySection, nullSeqAugmentation]
  rw [← Functor.map_comp, ← Functor.map_comp]
  have hid :
      (ConcreteCategory.ofHom ⟨fun (_ : LightProfinite.of PUnit) ↦ (∞ : ℕ∪{∞}), continuous_const⟩ ≫
        ConcreteCategory.ofHom ⟨fun (_ : ℕ∪{∞}) ↦ PUnit.unit, continuous_const⟩) =
        𝟙 (LightProfinite.of PUnit) := rfl
  rw [hid, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- The null-sequence generator `P = ker(R[ℕ∪{∞}] → R[*])` in `LightCondMod R`. -/
@[expose] def nullSeqGenerator (R : Type) [CommRing R] : LightCondMod R :=
  kernel (nullSeqAugmentation R)

/-- The null-sequence generator `P = ker(R[ℕ∪{∞}] → R[*])` is a retract of `R[ℕ∪{∞}]`. -/
def nullSeqGeneratorRetract (R : Type) [CommRing R] :
    Retract (nullSeqGenerator R) ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed) where
  i := kernel.ι (nullSeqAugmentation R)
  r := kernel.lift (nullSeqAugmentation R)
    (𝟙 _ - nullSeqAugmentation R ≫ nullSeqInftySection R) (by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        nullSeqInftySection_comp_augmentation, Category.comp_id, sub_self])
  retract := by
    have h1 :
        kernel.ι (nullSeqAugmentation R) ≫
          kernel.lift (nullSeqAugmentation R)
            (𝟙 _ - nullSeqAugmentation R ≫ nullSeqInftySection R)
            (by
              rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
                nullSeqInftySection_comp_augmentation, Category.comp_id, sub_self]) =
          𝟙 (kernel (nullSeqAugmentation R)) := by
      apply (cancel_mono (kernel.ι (nullSeqAugmentation R))).mp
      rw [Category.assoc, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
        Category.id_comp, kernel.condition_assoc, zero_comp, sub_zero]
    exact h1

/-- The null-sequence generator `P = ker(R[ℕ∪{∞}] → R[*])` is internally projective in
`LightCondMod R`. -/
theorem internallyProjective_nullSeqGenerator (R : Type) [CommRing R] :
    InternallyProjective (nullSeqGenerator R) := by
  have : InternallyProjective ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed) :=
    LightCondensed.internallyProjective_free_natUnionInfty R
  exact lightInternallyProjective_retract (nullSeqGeneratorRetract R)

/-- In `LightCondAb`, the null-sequence generator `P = ker(ℤ[ℕ∪{∞}] → ℤ[*])` is internally
projective. -/
theorem internallyProjective_nullSeqGeneratorAb :
    InternallyProjective (nullSeqGenerator ℤ) :=
  internallyProjective_nullSeqGenerator ℤ

/-- The null-sequence generator in `LightCondAb` is non-zero (genuine non-vacuity witness). -/
theorem nullSeqGeneratorAb_not_isZero :
    ¬ IsZero (nullSeqGenerator ℤ) := by
  classical
  intro hzero
  let pt0 : ℕ∪{∞} := ((0 : ℕ) : ℕ∪{∞})
  have h0_ne_infty : pt0 ≠ (∞ : ℕ∪{∞}) := by
    intro h
    exact Option.some_ne_none 0 h
  have hinfty_notMem : (∞ : ℕ∪{∞}) ∉ ({pt0} : Set ℕ∪{∞}) := fun h ↦ h0_ne_infty h.symm
  have hclopen0 : IsClopen ({pt0} : Set ℕ∪{∞}) := by
    constructor
    · exact isClosed_singleton
    · rw [OnePoint.isOpen_iff_of_notMem hinfty_notMem]
      exact isOpen_discrete _
  let ind0 : LocallyConstant (ℕ∪{∞}) (ModuleCat.of ℤ ℤ) :=
    ⟨fun x ↦ if x = pt0 then (1 : ℤ) else 0, by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro y
      by_cases hy1 : y = 1
      · subst hy1
        convert hclopen0.isOpen
        ext x; simp
      · by_cases hy0 : y = 0
        · subst hy0
          convert hclopen0.isClosed.isOpen_compl
          ext x; simp
        · convert isOpen_empty
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          split_ifs with hx
          · exact fun h ↦ hy1 h.symm
          · exact fun h ↦ hy0 h.symm⟩
  let Zdisc : LightCondAb := (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)
  let φ : (LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed ⟶ Zdisc :=
    (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) Zdisc).symm ind0
  let ι0 : nullSeqGenerator ℤ ⟶ (LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed :=
    (nullSeqGeneratorRetract ℤ).i
  have hzero_comp : ι0 ≫ φ = 0 := hzero.eq_of_src _ _
  have hret : (nullSeqGeneratorRetract ℤ).r ≫ ι0 =
      𝟙 _ - nullSeqAugmentation ℤ ≫ nullSeqInftySection ℤ := by
    dsimp [nullSeqGeneratorRetract, ι0]
    exact kernel.lift_ι _ _ _
  have hφ_eq : φ = nullSeqAugmentation ℤ ≫ nullSeqInftySection ℤ ≫ φ := by
    have hsub : (𝟙 _ - nullSeqAugmentation ℤ ≫ nullSeqInftySection ℤ) ≫ φ = 0 := by
      rw [← hret, Category.assoc, hzero_comp, comp_zero]
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, Category.assoc] at hsub
    exact hsub
  have heval := congr_arg (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) Zdisc) hφ_eq
  have hlhs : freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) Zdisc φ = ind0 :=
    (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) Zdisc).apply_symm_apply ind0
  rw [hlhs] at heval
  let constInfty : ℕ∪{∞} ⟶ ℕ∪{∞} :=
    ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : ℕ∪{∞}), continuous_const⟩
  have hcomp_eq :
      nullSeqAugmentation ℤ ≫ nullSeqInftySection ℤ =
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map constInfty) := by
    dsimp [nullSeqAugmentation, nullSeqInftySection]
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  rw [← Category.assoc, hcomp_eq, freeLightCondModAdjunctionHomEquiv_comp_left, hlhs] at heval
  let rhsLC : LocallyConstant (ℕ∪{∞}) (ModuleCat.of ℤ ℤ) := Zdisc.obj.map ⟨constInfty⟩ ind0
  have heval' : ind0 = rhsLC := heval
  have heval0 : ind0 pt0 = rhsLC pt0 := congr_arg (fun f ↦ f pt0) heval'
  have h1 : ind0 pt0 = (1 : ℤ) := by simp [ind0]
  have h2 : rhsLC pt0 = (0 : ℤ) := by
    change (if (∞ : ℕ∪{∞}) = pt0 then (1 : ℤ) else 0) = 0
    simp [h0_ne_infty.symm]
  have h10 : (1 : ℤ) = 0 := h1.symm.trans (heval0.trans h2)
  omega

end NullSeqWitness

end

end PaperLib.Condensed.AbExactness
