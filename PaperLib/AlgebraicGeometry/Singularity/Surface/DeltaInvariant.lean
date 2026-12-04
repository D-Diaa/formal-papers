module

public import PaperLib.AlgebraicGeometry.Singularity.Surface.ExceptionalEuler
public import PaperLib.AlgebraicGeometry.Singularity.Surface.ResolutionFiniteness
public import PaperLib.AlgebraicGeometry.Singularity.Surface.StrictTransformNormalization

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.AffinePushforward
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

/-!
# Curve Delta-Invariant Formula via Embedded Good Surface Resolutions

Given a good resolution `R : GoodSurfaceResolution ι` of a normal complex surface singularity
`(X, o)` and a nonzero regular function `f ∈ Γ(X, ⊤)` vanishing at `o` such that the local
curve ring `C_o = O_{X, o} / (f)` is reduced and `R` is an embedded good resolution of
`{f = 0}`, this module combines:
* the strict-transform ideal-sheaf exact sequence
  `0 ⟶ O_{X̃}(F) ⟶ O_{X̃} ⟶ ι_* O_{C̃} ⟶ 0` (where `F = R.exceptionalPart f hf`),
* the exceptional restriction exact sequence
  `0 ⟶ O_{X̃} ⟶ O_{X̃}(F) ⟶ O_F(F) ⟶ 0`,
* finite-dimensionality and `m`-primary torsion of `H^{n+1}(X̃, O_{X̃})`
  (`ResolutionFiniteness`), yielding `H^2(X̃, O_{X̃}) = 0`,
* the exceptional Euler characteristic identity `χ(O_F(F)) = -χ(-F)` (`ExceptionalEuler`), and
* the normalization identification `B_o ≃ₐ[C_o] \widetilde{O_{C, o}}`
  (`StrictTransformNormalization`),

to prove Hironaka's and Némethi's formula `δ(C, o) = χ(-div_{ϕ, E}(f))` unconditionally under
standard Lean axioms.

## Main declarations

* `PaperLib.AlgebraicGeometry.subsingleton_cohomology_unit_two_of_mem_singularity`:
  `Subsingleton (Cohomology (𝟙_ R.resolution.Modules) 2)` whenever there is a nonzero function in
  the singularity ideal.
* `PaperLib.AlgebraicGeometry.deltaInvariant_eq_cycleEuler_neg`:
  `(Module.finrank ℂ (N ⧸ img) : ℤ) = R.graph.cycleEuler (-R.exceptionalPart f hf)`.

## References

* H. Hironaka, *On the arithmetic genera and the effective genera of algebraic curves*, Mem. Coll.
  Sci. Univ. Kyoto Ser. A Math. 30 (1957), 177–195, doi:10.1215/kjm/1250777055.
* A. Némethi, *Normal Surface Singularities*, Springer, Cham, 2022, Example 6.3.8,
  doi:10.1007/978-3-031-06753-2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace PaperLib.AlgebraicGeometry

noncomputable section

section AuxiliaryLinearAlgebra

/-- Alternating dimension formula for a 4-term exact sequence `0 ⟶ V₀ ⟶ V₁ ⟶ V₂ ⟶ V₃ ⟶ 0`
of finite-dimensional vector spaces over a field `k`. -/
private lemma finrank_exact_four {k : Type*} [Field k]
    {V₀ V₁ V₂ V₃ : Type*} [AddCommGroup V₀] [Module k V₀]
    [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
    [FiniteDimensional k V₁] [FiniteDimensional k V₃]
    (f₀ : V₀ →ₗ[k] V₁) (f₁ : V₁ →ₗ[k] V₂) (f₂ : V₂ →ₗ[k] V₃)
    (hf₀ : Function.Injective f₀)
    (hex₁ : Function.Exact f₀ f₁)
    (hex₂ : Function.Exact f₁ f₂)
    (hf₂ : Function.Surjective f₂) :
    FiniteDimensional k V₂ ∧
      Module.finrank k V₀ + Module.finrank k V₂ =
        Module.finrank k V₁ + Module.finrank k V₃ := by
  have hker₁ : LinearMap.ker f₁ = LinearMap.range f₀ :=
    LinearMap.exact_iff.mp hex₁
  have hker₂ : LinearMap.ker f₂ = LinearMap.range f₁ :=
    LinearMap.exact_iff.mp hex₂
  have hrange₂ : LinearMap.range f₂ = ⊤ :=
    LinearMap.range_eq_top.mpr hf₂
  have hfin_r₁ : FiniteDimensional k (LinearMap.range f₁) :=
    Module.Finite.range f₁
  have hfin_ker₂ : FiniteDimensional k (LinearMap.ker f₂) := by
    rw [hker₂]; exact hfin_r₁
  have hfin_V₂ : FiniteDimensional k V₂ := by
    have heq : (V₂ ⧸ LinearMap.ker f₂) ≃ₗ[k] LinearMap.range f₂ :=
      f₂.quotKerEquivRange
    have hfin_q : FiniteDimensional k (V₂ ⧸ LinearMap.ker f₂) :=
      Module.Finite.equiv heq.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker f₂)
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker f₁
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker f₂
  have hfr_r₀ : Module.finrank k (LinearMap.range f₀) = Module.finrank k V₀ :=
    LinearMap.finrank_range_of_inj hf₀
  have hfr_r₂ : Module.finrank k (LinearMap.range f₂) = Module.finrank k V₃ := by
    rw [hrange₂, finrank_top]
  rw [hker₁, hfr_r₀] at hrn₁
  rw [hker₂, hfr_r₂] at hrn₂
  exact ⟨hfin_V₂, by omega⟩

end AuxiliaryLinearAlgebra

section CohomologyExactSequences

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : AlgebraicGeometry.GoodSurfaceResolution ι) {f : Γ(R.base, ⊤)} (hf : f ≠ 0)

/-- Higher cohomology of the pushforward structure sheaf `ι_* O_{C̃}` vanishes because the
strict transform subscheme `C̃` is affine. -/
private lemma subsingleton_cohomology_pushforward_strictTransform (n : ℕ) :
    Subsingleton
      (Cohomology
        ((Scheme.Modules.pushforward (strictTransformSubschemeι R hf)).obj
          (SheafOfModules.unit (strictTransformSubscheme R hf).ringCatSheaf))
        (n + 1)) := by
  have : Subsingleton (Cohomology (𝟙_ (strictTransformSubscheme R hf).Modules) (n + 1)) :=
    subsingleton_cohomology_succ_of_isAffine (𝟙_ (strictTransformSubscheme R hf).Modules) n
  let e := (cohomologyPushforwardIso (strictTransformSubschemeι R hf)
    (𝟙_ (strictTransformSubscheme R hf).Modules) (n + 1)).addCommGroupIsoToAddEquiv
  exact e.toEquiv.subsingleton

/-- The inclusion `O_{X̃}(0) ⟶ O_{X̃}(F)` in the exceptional restriction short exact sequence
`R.restrictionShortComplex F hF (R.exceptionalWeilDivisor F)` agrees (under the canonical
identifications of `F - F = 0` and `O_{X̃}(0) ≅ O_{X̃}`) with `unitIso ≫ sheafHomOfLE`. -/
private lemma restrictionShortComplex_f_comp_eq :
    let F := R.exceptionalPart f hf
    let hF := R.exceptionalPart_nonneg f hf
    let D := R.exceptionalWeilDivisor F
    let S_B := R.restrictionShortComplex F hF D
    let e₁ : (𝟙_ R.resolution.Modules) ≅ S_B.X₁ :=
      SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme ≪≫
        eqToIso (congrArg SchemeWeilDivisor.sheaf (sub_self D).symm)
    e₁.hom ≫ S_B.f =
      SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.hom ≫
        SchemeWeilDivisor.sheafHomOfLE (R.exceptionalWeilDivisor_nonneg_iff.mpr hF) := by
  intro F hF D S_B e₁
  apply (cancel_mono (SchemeWeilDivisor.sheafι D)).mp
  have hL : (e₁.hom ≫ S_B.f) ≫ SchemeWeilDivisor.sheafι D =
      SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.hom ≫
        SchemeWeilDivisor.sheafι (0 : SchemeWeilDivisor R.resolution) := by
    calc
      (e₁.hom ≫ S_B.f) ≫ SchemeWeilDivisor.sheafι D
          = e₁.hom ≫ (S_B.f ≫ SchemeWeilDivisor.sheafι D) := Category.assoc _ _ _
      _ = e₁.hom ≫ SchemeWeilDivisor.sheafι (D - D) := by
            congr 1
            exact SchemeWeilDivisor.sheafHomOfLE_ι _
      _ = SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.hom ≫
            ((eqToIso (congrArg SchemeWeilDivisor.sheaf (sub_self D).symm)).hom ≫
              SchemeWeilDivisor.sheafι (D - D)) := Category.assoc _ _ _
      _ = SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.hom ≫
            SchemeWeilDivisor.sheafι (0 : SchemeWeilDivisor R.resolution) := by
            congr 1
            exact SchemeWeilDivisor.eqToHom_sheafι (sub_self D).symm
  have hR : (SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.hom ≫
        SchemeWeilDivisor.sheafHomOfLE (R.exceptionalWeilDivisor_nonneg_iff.mpr hF)) ≫
      SchemeWeilDivisor.sheafι D =
      SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.hom ≫
        SchemeWeilDivisor.sheafι (0 : SchemeWeilDivisor R.resolution) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SchemeWeilDivisor.sheafHomOfLE_ι _))
  exact hL.trans hR.symm

include hf in
/-- On a good surface resolution `R`, if `f ∈ Γ(R.base, ⊤)` is nonzero and vanishes at
`R.singularity`, then `H^2(X̃, O_{X̃}) = 0`. -/
theorem subsingleton_cohomology_unit_two_of_mem_singularity
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal) :
    Subsingleton (Cohomology (𝟙_ R.resolution.Modules) 2) := by
  let F := R.exceptionalPart f hf
  let hF := R.exceptionalPart_nonneg f hf
  let D := R.exceptionalWeilDivisor F
  let S_B := R.restrictionShortComplex F hF D
  have hS_B : S_B.ShortExact := R.restrictionShortComplex_shortExact F hF D
  let S_A := ShortComplex.mk _ _
    (strictTransformIdealSheaf_sheafι_toPushforwardSubscheme R hf)
  have hS_A : S_A.ShortExact :=
    strictTransformIdealSheaf_shortExact_toPushforwardSubscheme R hf
  let e₁ : (𝟙_ R.resolution.Modules) ≅ S_B.X₁ :=
    SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme ≪≫
      eqToIso (congrArg SchemeWeilDivisor.sheaf (sub_self D).symm)
  -- Step 1: `H^2(O_{X̃}) ⟶ H^2(O_{X̃}(F))` is surjective because `H^2(O_F(F)) = 0`.
  have hsub_B2 : Subsingleton (Cohomology S_B.X₃ 2) :=
    subsingleton_cohomology_restrictedSheaf_of_two_le R F hF D le_rfl
  have hsurj_B2 : Function.Surjective (cohomologyMap S_B.f 2) := by
    intro y
    have hy0 : cohomologyMap S_B.g 2 y = 0 := Subsingleton.elim _ _
    exact (exact_cohomologyMap_cohomologyMap hS_B 2 y).mp hy0
  -- Step 2: `H^2(I_{C̃}) ⟶ H^2(O_{X̃})` is surjective because `H^2(ι_* O_{C̃}) = 0`.
  have hsub_A2 : Subsingleton (Cohomology S_A.X₃ 2) :=
    subsingleton_cohomology_pushforward_strictTransform R hf 1
  have hsurj_A2 : Function.Surjective (cohomologyMap S_A.f 2) := by
    intro y
    have hy0 : cohomologyMap S_A.g 2 y = 0 := Subsingleton.elim _ _
    exact (exact_cohomologyMap_cohomologyMap hS_A 2 y).mp hy0
  -- Step 3: The composite `H^2(O_{X̃}) ⟶ H^2(O_{X̃})` is surjective and equals multiplication
  -- by `R.morphism.appTop f`.
  let T : Cohomology (𝟙_ R.resolution.Modules) 2 →ₗ[ℂ]
      Cohomology (𝟙_ R.resolution.Modules) 2 :=
    cohomologyMapBaseLinear ℂ R.resolution
      (globalSectionsSmul (𝟙_ R.resolution.Modules) (R.morphism.appTop f)) 2
  have hT_apply : ∀ v, T v = R.morphism.appTop f • v := fun v ↦ by
    rw [coe_cohomologyMapBaseLinear, cohomologyMap_globalSectionsSmul_apply]
  have hT_surj : Function.Surjective T := by
    have hcomp :
        (e₁.hom ≫ S_B.f) ≫ (cycleSheafIsoStrictTransformIdeal R hf).hom ≫ S_A.f =
          globalSectionsSmul (𝟙_ R.resolution.Modules) (R.morphism.appTop f) := by
      rw [restrictionShortComplex_f_comp_eq R hf]
      exact (Category.assoc _ _ _).trans
        (unitIso_comp_sheafHomOfLE_comp_cycleSheafIso_comp_sheafι R hf)
    intro y
    obtain ⟨z, hz⟩ := hsurj_A2 y
    let w : Cohomology S_B.X₂ 2 :=
      cohomologyMapBaseLinear ℂ R.resolution (cycleSheafIsoStrictTransformIdeal R hf).inv 2 z
    obtain ⟨u, hu⟩ := hsurj_B2 w
    let x : Cohomology (𝟙_ R.resolution.Modules) 2 :=
      cohomologyMapBaseLinear ℂ R.resolution e₁.inv 2 u
    refine ⟨x, ?_⟩
    have he1 : cohomologyMapBaseLinear ℂ R.resolution e₁.hom 2 x = u := by
      dsimp only [x]
      rw [← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp, Iso.inv_hom_id,
        cohomologyMapBaseLinear_id, LinearMap.id_apply]
    have heA : cohomologyMapBaseLinear ℂ R.resolution
        (cycleSheafIsoStrictTransformIdeal R hf).hom 2 w = z := by
      dsimp only [w]
      rw [← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp, Iso.inv_hom_id,
        cohomologyMapBaseLinear_id, LinearMap.id_apply]
    have hu' : cohomologyMapBaseLinear ℂ R.resolution S_B.f 2 u = w := by
      rw [coe_cohomologyMapBaseLinear]; exact hu
    have hz' : cohomologyMapBaseLinear ℂ R.resolution S_A.f 2 z = y := by
      rw [coe_cohomologyMapBaseLinear]; exact hz
    have hstep1 : T x =
        cohomologyMapBaseLinear ℂ R.resolution
          ((cycleSheafIsoStrictTransformIdeal R hf).hom ≫ S_A.f) 2
          (cohomologyMapBaseLinear ℂ R.resolution (e₁.hom ≫ S_B.f) 2 x) := by
      dsimp only [T]
      rw [← hcomp]
      exact LinearMap.congr_fun
        (cohomologyMapBaseLinear_comp ℂ R.resolution (e₁.hom ≫ S_B.f)
          ((cycleSheafIsoStrictTransformIdeal R hf).hom ≫ S_A.f) 2) x
    have hstep2 : cohomologyMapBaseLinear ℂ R.resolution (e₁.hom ≫ S_B.f) 2 x = w := by
      refine (LinearMap.congr_fun
        (cohomologyMapBaseLinear_comp ℂ R.resolution e₁.hom S_B.f 2) x).trans ?_
      change cohomologyMapBaseLinear ℂ R.resolution S_B.f 2
        (cohomologyMapBaseLinear ℂ R.resolution e₁.hom 2 x) = w
      rw [he1, hu']
    have hstep3 : cohomologyMapBaseLinear ℂ R.resolution
        ((cycleSheafIsoStrictTransformIdeal R hf).hom ≫ S_A.f) 2 w = y := by
      refine (LinearMap.congr_fun
        (cohomologyMapBaseLinear_comp ℂ R.resolution
          (cycleSheafIsoStrictTransformIdeal R hf).hom S_A.f 2) w).trans ?_
      change cohomologyMapBaseLinear ℂ R.resolution S_A.f 2
        (cohomologyMapBaseLinear ℂ R.resolution
          (cycleSheafIsoStrictTransformIdeal R hf).hom 2 w) = y
      rw [heA, hz']
    exact hstep1.trans ((congrArg _ hstep2).trans hstep3)
  -- Step 4: On the finite-dimensional `ℂ`-space `H^2(O_{X̃})`, surjective ⇒ injective, while
  -- every vector is annihilated by some power of `R.morphism.appTop f`.
  have : FiniteDimensional ℂ (Cohomology (𝟙_ R.resolution.Modules) 2) :=
    finiteDimensional_cohomology_unit_goodSurfaceResolution R 1
  have hT_inj : Function.Injective T := LinearMap.injective_iff_surjective.mpr hT_surj
  have hT_pow : ∀ (k : ℕ) (v : Cohomology (𝟙_ R.resolution.Modules) 2),
      (T ^ k) v = R.morphism.appTop f ^ k • v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
        intro v
        rw [pow_succ', mul_apply_eq_comp, ih, hT_apply, pow_succ', mul_smul]
  refine subsingleton_iff.mpr fun x y ↦ ?_
  suffices h0 : ∀ v : Cohomology (𝟙_ R.resolution.Modules) 2, v = 0 by
    rw [h0 x, h0 y]
  intro v
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_cohomology_unit_goodSurfaceResolution R 1 hf_mem v
  have hpow_inj : Function.Injective (T ^ k : _ →ₗ[ℂ] _) := by
    clear hk v
    induction k with
    | zero => exact Function.injective_id
    | succ k ih =>
        rw [pow_succ']
        exact hT_inj.comp ih
  apply hpow_inj
  rw [hT_pow, hk, map_zero]

/-- On a good surface resolution `R`, the canonical inclusion `O_{X̃} ⟶ O_{X̃}(F)` (for any
effective exceptional cycle `F = R.exceptionalPart f hf`) induces a bijection on `H^0`. -/
private lemma bijective_cohomologyMap_zero_restrictionShortComplex_f :
    let F := R.exceptionalPart f hf
    let hF := R.exceptionalPart_nonneg f hf
    let D := R.exceptionalWeilDivisor F
    let S_B := R.restrictionShortComplex F hF D
    Function.Bijective (cohomologyMap S_B.f 0) := by
  intro F hF D S_B
  have hS_B : S_B.ShortExact := R.restrictionShortComplex_shortExact F hF D
  have : Mono S_B.f := hS_B.mono_f
  refine ⟨cohomologyMap_injective S_B.f, fun y ↦ ?_⟩
  let s : Γ(S_B.X₂, ⊤) := cohomologyZeroEquiv S_B.X₂ y
  let r : Γ(Scheme.rationalFunctions R.resolution, ⊤) :=
    Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) ⊤ s
  have hr_mem : r ∈ SchemeWeilDivisor.sections (-R.exceptionalWeilDivisor (-F)) ⊤ := by
    have hs_mem : r ∈ SchemeWeilDivisor.sections D ⊤ :=
      SchemeWeilDivisor.sheafι_app_mem D ⊤ s
    rwa [R.exceptionalWeilDivisor_neg, neg_neg]
  obtain ⟨a, ⟨_, ha_eq⟩, -⟩ := R.existsUnique_mem_excIdeal_of_mem_sections (-F) hr_mem
  let e₁ : (𝟙_ R.resolution.Modules) ≅ S_B.X₁ :=
    SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme ≪≫
      eqToIso (congrArg SchemeWeilDivisor.sheaf (sub_self D).symm)
  let x₀ : Cohomology (𝟙_ R.resolution.Modules) 0 :=
    (cohomologyZeroEquiv (𝟙_ R.resolution.Modules)).symm (R.morphism.appTop a)
  refine ⟨cohomologyMap e₁.hom 0 x₀, ?_⟩
  apply (cohomologyZeroEquiv S_B.X₂).injective
  apply sections_injective (SchemeWeilDivisor.sheafι D)
  rw [cohomologyZeroEquiv_cohomologyMap, cohomologyZeroEquiv_cohomologyMap]
  have hcomp :
      Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) ⊤
        (Scheme.Modules.Hom.app S_B.f ⊤
          (Scheme.Modules.Hom.app e₁.hom ⊤
            (cohomologyZeroEquiv (𝟙_ R.resolution.Modules) x₀))) =
      Scheme.Modules.Hom.app ((e₁.hom ≫ S_B.f) ≫ SchemeWeilDivisor.sheafι D) ⊤
        (cohomologyZeroEquiv (𝟙_ R.resolution.Modules) x₀) := rfl
  refine hcomp.trans ?_
  have h1 : (e₁.hom ≫ S_B.f) ≫ SchemeWeilDivisor.sheafι D =
      Scheme.toRationalFunctions R.resolution := by
    rw [restrictionShortComplex_f_comp_eq R hf,
      SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme_hom]
    exact (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (SchemeWeilDivisor.sheafHomOfLE_ι _)).trans
        (SchemeWeilDivisor.unitToSheaf_ι _)
  have h2 := congrArg
    (fun η : (𝟙_ R.resolution.Modules) ⟶ Scheme.rationalFunctions R.resolution ↦
      Scheme.Modules.Hom.app η ⊤ (cohomologyZeroEquiv (𝟙_ R.resolution.Modules) x₀)) h1
  refine h2.trans ?_
  exact (congrArg (Scheme.Modules.Hom.app (Scheme.toRationalFunctions R.resolution) ⊤)
    ((cohomologyZeroEquiv (𝟙_ R.resolution.Modules)).apply_symm_apply
      (R.morphism.appTop a))).trans ha_eq

/-- Identification of the `H^0`-cokernel of `O_{X̃} ⟶ ι_* O_{C̃}` with the global-sections
cokernel `Γ(C̃, O_{C̃}) / π_C^#(Γ(X, O_X))`. -/
private def cohomologyZeroCokerEquivGlobalSections :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
      (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
    let B := Γ(strictTransformSubscheme R hf, ⊤)
    let : Algebra Γ(R.base, ⊤) B := (strictTransformMorphism R hf).appTop.hom.toAlgebra
    have : IsScalarTower ℂ Γ(R.base, ⊤) B := IsScalarTower.of_algebraMap_smul fun c b ↦ by
      change (strictTransformMorphism R hf).appTop (baseRingToGlobalSections ℂ R.base c) * b =
        baseRingToGlobalSections ℂ (strictTransformSubscheme R hf) c * b
      rw [appTop_baseRingToGlobalSections]
    let qA : (𝟙_ R.resolution.Modules) ⟶
        (Scheme.Modules.pushforward (strictTransformSubschemeι R hf)).obj
          (SheafOfModules.unit (strictTransformSubscheme R hf).ringCatSheaf) :=
      SheafOfModules.unitToPushforwardObjUnit
        (strictTransformSubschemeι R hf).toRingCatSheafHom
    (Cohomology ((Scheme.Modules.pushforward (strictTransformSubschemeι R hf)).obj
          (SheafOfModules.unit (strictTransformSubscheme R hf).ringCatSheaf)) 0 ⧸
        LinearMap.range (cohomologyMapBaseLinear ℂ R.resolution qA 0)) ≃ₗ[ℂ]
      (B ⧸ (LinearMap.range (Algebra.linearMap Γ(R.base, ⊤) B)).restrictScalars ℂ) := by
  intro _ _ B _ _ qA
  let M₃ : R.resolution.Modules :=
    (Scheme.Modules.pushforward (strictTransformSubschemeι R hf)).obj
      (SheafOfModules.unit (strictTransformSubscheme R hf).ringCatSheaf)
  have hι_over : (strictTransformSubschemeι R hf).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  let e₀ : Cohomology M₃ 0 ≃ₗ[ℂ] B :=
    { toAddEquiv := (cohomologyZeroEquiv M₃).trans (AddEquiv.refl B)
      map_smul' := fun c x ↦ by
        let bx : B := cohomologyZeroEquiv M₃ x
        change cohomologyZeroEquiv M₃ (c • x) =
          baseRingToGlobalSections ℂ (strictTransformSubscheme R hf) c * bx
        have h1 : cohomologyZeroBaseLinearEquiv ℂ R.resolution M₃ (c • x) =
            c • cohomologyZeroBaseLinearEquiv ℂ R.resolution M₃ x :=
          (cohomologyZeroBaseLinearEquiv ℂ R.resolution M₃).map_smul c x
        rw [cohomologyZeroBaseLinearEquiv_apply, cohomologyZeroBaseLinearEquiv_apply] at h1
        rw [h1]
        change (strictTransformSubschemeι R hf).appTop
            (baseRingToGlobalSections ℂ R.resolution c) * bx =
          baseRingToGlobalSections ℂ (strictTransformSubscheme R hf) c * bx
        rw [appTop_baseRingToGlobalSections (strictTransformSubschemeι R hf) c] }
  have hsub : Submodule.map (e₀ : Cohomology M₃ 0 →ₗ[ℂ] B)
      (LinearMap.range (cohomologyMapBaseLinear ℂ R.resolution qA 0)) =
      (LinearMap.range (Algebra.linearMap Γ(R.base, ⊤) B)).restrictScalars ℂ := by
    have hbij_res : Function.Bijective R.morphism.appTop :=
      ConcreteCategory.bijective_of_isIso R.morphism.appTop
    ext b
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨a, ha⟩ := hbij_res.2 (cohomologyZeroEquiv (𝟙_ R.resolution.Modules) x)
      refine ⟨a, ?_⟩
      change (strictTransformMorphism R hf).appTop a = cohomologyZeroEquiv M₃
        (cohomologyMapBaseLinear ℂ R.resolution qA 0 x)
      rw [coe_cohomologyMapBaseLinear, cohomologyZeroEquiv_cohomologyMap,
        strictTransformMorphism_eq, Scheme.Hom.comp_appTop]
      change (strictTransformSubschemeι R hf).appTop (R.morphism.appTop a) =
        (strictTransformSubschemeι R hf).appTop
          (cohomologyZeroEquiv (𝟙_ R.resolution.Modules) x)
      rw [ha]
    · rintro ⟨a, rfl⟩
      let x : Cohomology (𝟙_ R.resolution.Modules) 0 :=
        (cohomologyZeroEquiv (𝟙_ R.resolution.Modules)).symm (R.morphism.appTop a)
      refine ⟨cohomologyMapBaseLinear ℂ R.resolution qA 0 x, ⟨x, rfl⟩, ?_⟩
      change cohomologyZeroEquiv M₃ (cohomologyMapBaseLinear ℂ R.resolution qA 0 x) =
        (strictTransformMorphism R hf).appTop a
      rw [coe_cohomologyMapBaseLinear, cohomologyZeroEquiv_cohomologyMap,
        strictTransformMorphism_eq, Scheme.Hom.comp_appTop]
      change (strictTransformSubschemeι R hf).appTop
          (cohomologyZeroEquiv (𝟙_ R.resolution.Modules) x) =
        (strictTransformSubschemeι R hf).appTop (R.morphism.appTop a)
      exact congrArg (strictTransformSubschemeι R hf).appTop
        ((cohomologyZeroEquiv (𝟙_ R.resolution.Modules)).apply_symm_apply (R.morphism.appTop a))
  exact Submodule.Quotient.equiv _ _ e₀ hsub

/-- Step 1 of the delta-invariant formula: from the exceptional restriction sequence
`0 ⟶ O_{X̃} ⟶ O_{X̃}(F) ⟶ O_F(F) ⟶ 0`, `H^1(O_{X̃}(F))` is finite-dimensional over `ℂ` and
`h^0(O_F(F)) + h^1(O_{X̃}(F)) = h^1(O_{X̃}) + h^1(O_F(F))`. -/
private lemma finrank_cohomology_one_exceptionalPart
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal) :
    let F := R.exceptionalPart f hf
    let hF := R.exceptionalPart_nonneg f hf
    let D := R.exceptionalWeilDivisor F
    let S_B := R.restrictionShortComplex F hF D
    FiniteDimensional ℂ (Cohomology S_B.X₂ 1) ∧
      Module.finrank ℂ (Cohomology S_B.X₃ 0) + Module.finrank ℂ (Cohomology S_B.X₂ 1) =
        Module.finrank ℂ (Cohomology (𝟙_ R.resolution.Modules) 1) +
          Module.finrank ℂ (Cohomology S_B.X₃ 1) := by
  intro F hF D S_B
  have hS_B : S_B.ShortExact := R.restrictionShortComplex_shortExact F hF D
  let e₁ : (𝟙_ R.resolution.Modules) ≅ S_B.X₁ :=
    SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme ≪≫
      eqToIso (congrArg SchemeWeilDivisor.sheaf (sub_self D).symm)
  have hH2_unit : Subsingleton (Cohomology (𝟙_ R.resolution.Modules) 2) :=
    subsingleton_cohomology_unit_two_of_mem_singularity R hf hf_mem
  have hH2_B1 : Subsingleton (Cohomology S_B.X₁ 2) :=
    (cohomologyBaseLinearEquivOfIso ℂ e₁ 2).toEquiv.subsingleton_congr.mp hH2_unit
  have hfin_B3_0 : FiniteDimensional ℂ (Cohomology S_B.X₃ 0) :=
    finiteDimensional_cohomology_restrictedSheaf R F hF D 0
  have hfin_B3_1 : FiniteDimensional ℂ (Cohomology S_B.X₃ 1) :=
    finiteDimensional_cohomology_restrictedSheaf R F hF D 1
  have hfin_unit_1 : FiniteDimensional ℂ (Cohomology (𝟙_ R.resolution.Modules) 1) :=
    finiteDimensional_cohomology_unit_goodSurfaceResolution R 0
  have hfin_B1_1 : FiniteDimensional ℂ (Cohomology S_B.X₁ 1) :=
    (finiteDimensional_cohomology_congr ℂ e₁ 1).mp hfin_unit_1
  have hδB_inj : Function.Injective (cohomologyδBaseLinear ℂ R.resolution hS_B 0 1 rfl) := by
    refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
    rw [LinearMap.mem_ker, coe_cohomologyδBaseLinear] at hx
    obtain ⟨y, hy⟩ := (exact_cohomologyMap_cohomologyδ hS_B 0 1 rfl x).mp hx
    obtain ⟨z, hz⟩ := (bijective_cohomologyMap_zero_restrictionShortComplex_f R hf).2 y
    rw [← hy, ← hz]
    exact (exact_cohomologyMap_cohomologyMap hS_B 0 _).mpr ⟨z, rfl⟩
  have hB1_surj : Function.Surjective (cohomologyMapBaseLinear ℂ R.resolution S_B.g 1) := by
    intro y
    have hy0 : cohomologyδ hS_B 1 2 rfl y = 0 := Subsingleton.elim _ _
    obtain ⟨x, hx⟩ := (exact_cohomologyMap_cohomologyδ hS_B 1 2 rfl y).mp hy0
    exact ⟨x, by rw [coe_cohomologyMapBaseLinear]; exact hx⟩
  have hex_B1 : Function.Exact (cohomologyδBaseLinear ℂ R.resolution hS_B 0 1 rfl)
      (cohomologyMapBaseLinear ℂ R.resolution S_B.f 1) := by
    simpa only [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear] using
      exact_cohomologyδ_cohomologyMap hS_B 0 1 rfl
  have hex_B2 : Function.Exact (cohomologyMapBaseLinear ℂ R.resolution S_B.f 1)
      (cohomologyMapBaseLinear ℂ R.resolution S_B.g 1) := by
    simpa only [coe_cohomologyMapBaseLinear] using exact_cohomologyMap_cohomologyMap hS_B 1
  obtain ⟨hfin_B2_1, hdim_B⟩ := finrank_exact_four
    (cohomologyδBaseLinear ℂ R.resolution hS_B 0 1 rfl)
    (cohomologyMapBaseLinear ℂ R.resolution S_B.f 1)
    (cohomologyMapBaseLinear ℂ R.resolution S_B.g 1)
    hδB_inj hex_B1 hex_B2 hB1_surj
  have hfr_B1 : Module.finrank ℂ (Cohomology S_B.X₁ 1) =
      Module.finrank ℂ (Cohomology (𝟙_ R.resolution.Modules) 1) :=
    (finrank_cohomology_congr ℂ e₁ 1).symm
  rw [hfr_B1] at hdim_B
  exact ⟨hfin_B2_1, hdim_B⟩

/-- Step 2 of the delta-invariant formula: from the strict-transform ideal-sheaf exact sequence
`0 ⟶ I_{C̃} ⟶ O_{X̃} ⟶ ι_* O_{C̃} ⟶ 0`, `h^1(O_{X̃}) + dim_ℂ(B / π_C^# A) = h^1(O_{X̃}(F))`. -/
private lemma finrank_strictTransform_coker_add_unit_one
    (hfin_F1 : FiniteDimensional ℂ
      (Cohomology (R.exceptionalWeilDivisor (R.exceptionalPart f hf)).sheaf 1)) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
      (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
    let B := Γ(strictTransformSubscheme R hf, ⊤)
    let : Algebra Γ(R.base, ⊤) B := (strictTransformMorphism R hf).appTop.hom.toAlgebra
    have : IsScalarTower ℂ Γ(R.base, ⊤) B := IsScalarTower.of_algebraMap_smul fun c b ↦ by
      change (strictTransformMorphism R hf).appTop (baseRingToGlobalSections ℂ R.base c) * b =
        baseRingToGlobalSections ℂ (strictTransformSubscheme R hf) c * b
      rw [appTop_baseRingToGlobalSections]
    Module.finrank ℂ (Cohomology (𝟙_ R.resolution.Modules) 1) +
      Module.finrank ℂ
        (B ⧸ (LinearMap.range (Algebra.linearMap Γ(R.base, ⊤) B)).restrictScalars ℂ) =
      Module.finrank ℂ
        (Cohomology (R.exceptionalWeilDivisor (R.exceptionalPart f hf)).sheaf 1) := by
  intro _ _ B _ _
  let S_A := ShortComplex.mk _ _
    (strictTransformIdealSheaf_sheafι_toPushforwardSubscheme R hf)
  have hS_A : S_A.ShortExact :=
    strictTransformIdealSheaf_shortExact_toPushforwardSubscheme R hf
  have hsub_A1 : Subsingleton (Cohomology S_A.X₃ 1) :=
    subsingleton_cohomology_pushforward_strictTransform R hf 0
  have hA1_surj : Function.Surjective (cohomologyMapBaseLinear ℂ R.resolution S_A.f 1) := by
    intro y
    have hy0 : cohomologyMap S_A.g 1 y = 0 := Subsingleton.elim _ _
    obtain ⟨x, hx⟩ := (exact_cohomologyMap_cohomologyMap hS_A 1 y).mp hy0
    exact ⟨x, by rw [coe_cohomologyMapBaseLinear]; exact hx⟩
  let δA := cohomologyδBaseLinear ℂ R.resolution hS_A 0 1 rfl
  let fA1 := cohomologyMapBaseLinear ℂ R.resolution S_A.f 1
  let gA0 := cohomologyMapBaseLinear ℂ R.resolution S_A.g 0
  have hker_δA : LinearMap.ker δA = LinearMap.range gA0 := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, δA, gA0,
      coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear]
    exact exact_cohomologyMap_cohomologyδ hS_A 0 1 rfl x
  have hrange_δA : LinearMap.range δA = LinearMap.ker fA1 := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, δA, fA1,
      coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear]
    exact (exact_cohomologyδ_cohomologyMap hS_A 0 1 rfl x).symm
  let eCokerToKer : (Cohomology S_A.X₃ 0 ⧸ LinearMap.range gA0) ≃ₗ[ℂ] LinearMap.ker fA1 :=
    (Submodule.quotEquivOfEq _ _ hker_δA.symm).trans
      (δA.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange_δA))
  have hfin_A1 : FiniteDimensional ℂ (Cohomology S_A.X₁ 1) :=
    (finiteDimensional_cohomology_congr ℂ (cycleSheafIsoStrictTransformIdeal R hf) 1).mp hfin_F1
  have hrn_A := LinearMap.finrank_range_add_finrank_ker fA1
  have hrange_fA1 : Module.finrank ℂ (LinearMap.range fA1) =
      Module.finrank ℂ (Cohomology (𝟙_ R.resolution.Modules) 1) := by
    rw [LinearMap.range_eq_top.mpr hA1_surj, finrank_top]
    rfl
  have hfr_ker : Module.finrank ℂ (LinearMap.ker fA1) =
      Module.finrank ℂ
        (B ⧸ (LinearMap.range (Algebra.linearMap Γ(R.base, ⊤) B)).restrictScalars ℂ) :=
    (eCokerToKer.symm.trans (cohomologyZeroCokerEquivGlobalSections R hf)).finrank_eq
  have hfr_A1 : Module.finrank ℂ (Cohomology S_A.X₁ 1) =
      Module.finrank ℂ
        (Cohomology (R.exceptionalWeilDivisor (R.exceptionalPart f hf)).sheaf 1) :=
    (finrank_cohomology_congr ℂ (cycleSheafIsoStrictTransformIdeal R hf) 1).symm
  rw [hrange_fA1, hfr_ker, hfr_A1] at hrn_A
  exact hrn_A

private lemma finrank_strictTransform_coker_eq_loc :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
      (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
    let B := Γ(strictTransformSubscheme R hf, ⊤)
    let : Algebra Γ(R.base, ⊤) B := (strictTransformMorphism R hf).appTop.hom.toAlgebra
    have : IsScalarTower ℂ Γ(R.base, ⊤) B := IsScalarTower.of_algebraMap_smul fun c b ↦ by
      change (strictTransformMorphism R hf).appTop (baseRingToGlobalSections ℂ R.base c) * b =
        baseRingToGlobalSections ℂ (strictTransformSubscheme R hf) c * b
      rw [appTop_baseRingToGlobalSections]
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    Module.finrank ℂ
        (B ⧸ (LinearMap.range (Algebra.linearMap Γ(R.base, ⊤) B)).restrictScalars ℂ) =
      Module.finrank ℂ (Bo ⧸ LinearMap.range (strictTransformLocLinearMap R hf)) :=
  (strictTransformCokerEquivLoc R hf).finrank_eq

private lemma finrank_strictTransform_loc_coker_eq_norm
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (hred : let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      _root_.IsReduced (Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}))
    (hE_nc : (Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ)
    (htot_nc : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩ *
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap R.morphism)).radical
      ).IsNormalCrossings ℂ) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let A_o := Localization.AtPrime m
    let C_o := A_o ⧸ Ideal.span {algebraMap Γ(R.base, ⊤) A_o f}
    let : Algebra ℂ C_o := Ideal.Quotient.algebra ℂ
    let N := integralClosure C_o (Localization (nonZeroDivisors C_o))
    let : Algebra ℂ N := Algebra.compHom N (algebraMap ℂ C_o)
    let : IsScalarTower ℂ C_o N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Algebra ℂ Γ(strictTransformSubscheme R hf, ⊤) :=
      (baseRingToGlobalSections ℂ (strictTransformSubscheme R hf)).toAlgebra
    let Bo := Localization (m.primeCompl.map (strictTransformMorphism R hf).appTop.hom)
    Module.finrank ℂ (Bo ⧸ LinearMap.range (strictTransformLocLinearMap R hf)) =
      Module.finrank ℂ
        (N ⧸ (LinearMap.range (Algebra.linearMap C_o N)).restrictScalars ℂ) :=
  (strictTransformLocCokerEquivNormalizationCoker R hf hf_mem hred hE_nc htot_nc).finrank_eq

private lemma eulerChar_restrictedSheaf_sub_eq :
    let F := R.exceptionalPart f hf
    let hF := R.exceptionalPart_nonneg f hf
    let D := R.exceptionalWeilDivisor F
    let S_B := R.restrictionShortComplex F hF D
    (Module.finrank ℂ (Cohomology S_B.X₃ 0) : ℤ) -
      (Module.finrank ℂ (Cohomology S_B.X₃ 1) : ℤ) =
    -R.graph.cycleEuler (-F) := by
  intro F hF D S_B
  exact (eulerCharBelow_two ℂ S_B.X₃).symm.trans
    (eulerChar_restrictedSheaf_self_eq_neg_cycleEuler_neg R F hF)

private lemma int_eq_of_finrank_rel {u₁ f₁ r₀ r₁ dB dBo dN : ℕ} {c : ℤ}
    (h1 : r₀ + f₁ = u₁ + r₁) (h2 : u₁ + dB = f₁) (h3 : dB = dBo) (h4 : dBo = dN)
    (h5 : (r₀ : ℤ) - (r₁ : ℤ) = -c) :
    (dN : ℤ) = c := by
  omega

/-- **Curve Delta-Invariant Formula via Embedded Good Surface Resolution** (Hironaka 1957;
Némethi 2022, Example 6.3.8): for a reduced local Cartier curve germ `C = {f = 0} ⊂ (X, o)`
admitting an embedded good surface resolution `R`, the `ℂ`-codimension of `O_{C, o}` inside its
normalization `\widetilde{O_{C, o}}` equals `R.graph.cycleEuler (-R.exceptionalPart f hf)`. -/
theorem deltaInvariant_eq_cycleEuler_neg
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (hred : let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      _root_.IsReduced (Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}))
    (hE_nc : (Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ)
    (htot_nc : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩ *
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap R.morphism)).radical
      ).IsNormalCrossings ℂ) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    let A_o := Localization.AtPrime m
    let C_o := A_o ⧸ Ideal.span {algebraMap Γ(R.base, ⊤) A_o f}
    let : Algebra ℂ C_o := Ideal.Quotient.algebra ℂ
    let N := integralClosure C_o (Localization (nonZeroDivisors C_o))
    let : Algebra ℂ N := Algebra.compHom N (algebraMap ℂ C_o)
    let : IsScalarTower ℂ C_o N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    (Module.finrank ℂ
      (N ⧸ (LinearMap.range (Algebra.linearMap C_o N)).restrictScalars ℂ) : ℤ) =
      R.graph.cycleEuler (-R.exceptionalPart f hf) :=
  int_eq_of_finrank_rel
    (finrank_cohomology_one_exceptionalPart R hf hf_mem).2
    (finrank_strictTransform_coker_add_unit_one R hf
      (finrank_cohomology_one_exceptionalPart R hf hf_mem).1)
    (finrank_strictTransform_coker_eq_loc R hf)
    (finrank_strictTransform_loc_coker_eq_norm R hf hf_mem hred hE_nc htot_nc)
    (eulerChar_restrictedSheaf_sub_eq R hf)

end CohomologyExactSequences

end

end PaperLib.AlgebraicGeometry
