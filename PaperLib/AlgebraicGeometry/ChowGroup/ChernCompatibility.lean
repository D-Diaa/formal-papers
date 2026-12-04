module

public import PaperLib.AlgebraicGeometry.ChowGroup.ProperPushforward
public import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierCommutativity
public import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierIntersection
public import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.Family
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

import PaperLib.AlgebraicGeometry.ChowGroup.CartierDescent
import PaperLib.AlgebraicGeometry.ChowGroup.OrderOfVanishing
import PaperLib.AlgebraicGeometry.ChowGroup.ProperDivisorPushforward
import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierProjection
import PaperLib.AlgebraicGeometry.Normalization.Absolute
import PaperLib.AlgebraicGeometry.Picard.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
import TauCeti.RingTheory.UniversallyJapanese

/-!
# Proper Projection Formula and Rational Equivalence Compatibility of `c₁(𝒪(1))`

Following Fulton's *Intersection Theory* (Proposition 2.3(c), Theorem 2.4) and Stacks Project
Tag `02RA`, this module establishes:

1. **General proper projection formula** for `LineBundleClass.intersectCycle` and `chernOneCap`,
   together with `ℤ`-linear and `ℚ`-linear wrappers `chernOneCapLinear` and
   `rationalChernOneCap`, compatibility with `1`, `*`, `⁻¹`, proper pushforward, and
   closed-immersion pushforward.
2. **Unconditional rational equivalence compatibility** (`IsRatCompatible`) of `𝒪(1)` and `𝒪(n)`
   on `Proj 𝒜` and their pullbacks along arbitrary morphisms `p : X ⟶ Proj 𝒜`, specialized to
   `projectiveSpace R m₀`, `coordProjectiveSpace R ι`, `projectiveLine R`, and arbitrary globally
   generated invertible sheaves (`IsGeneratingSectionFamily`).
3. **Non-degenerate witnesses on `ℙ¹_κ`** verifying `IsRatCompatible` in dimensions `1` and `0`,
   nontriviality and degree `1` of `c₁(𝒪(1)) ∩ [ℙ¹_κ]`, and proper projection compatibility along
   `ℙ¹_κ ↘ Spec κ`.

## Main declarations

- `AlgebraicGeometry.Chow.properPushforward_intersectCycle`,
  `AlgebraicGeometry.Chow.properPushforward_chernOneCap`
- `AlgebraicGeometry.Chow.chernOneCapLinear`, `AlgebraicGeometry.Chow.chernOneCapLinear_def`,
  `AlgebraicGeometry.Chow.chernOneCapLinear_apply`, `AlgebraicGeometry.Chow.chernOneCap_one`,
  `AlgebraicGeometry.Chow.chernOneCap_mul`, `AlgebraicGeometry.Chow.chernOneCap_inv`
- `AlgebraicGeometry.Chow.rationalChernOneCap`, `AlgebraicGeometry.Chow.rationalChernOneCap_def`,
  `AlgebraicGeometry.Chow.rationalChernOneCap_tmul`,
  `AlgebraicGeometry.Chow.rationalProperPushforward_rationalChernOneCap`,
  `AlgebraicGeometry.Chow.rationalPushforward_rationalChernOneCap`
- `AlgebraicGeometry.Chow.RatEquivFamily.finite_index`,
  `AlgebraicGeometry.Chow.twistingSheaf_isInvertible_of_iSup_eq_top`,
  `AlgebraicGeometry.Chow.isRatCompatible_pullback_twistingSheaf_one`,
  `AlgebraicGeometry.Chow.isRatCompatible_pullback_twistingSheaf`,
  `AlgebraicGeometry.Chow.isRatCompatible_twistingSheaf`,
  `AlgebraicGeometry.Chow.isRatCompatible_pullback_projectiveSpaceTwistingOne`,
  `AlgebraicGeometry.Chow.isRatCompatible_projectiveSpaceTwistingOne`,
  `AlgebraicGeometry.Chow.isRatCompatible_pullback_coordProjectiveSpace_twistingSheaf`,
  `AlgebraicGeometry.Chow.isRatCompatible_coordProjectiveSpace_twistingSheaf`,
  `AlgebraicGeometry.Chow.isRatCompatible_pullback_projectiveLine_twistingLineBundleClass`,
  `AlgebraicGeometry.Chow.isRatCompatible_projectiveLine_twistingLineBundleClass`,
  `AlgebraicGeometry.Chow.isRatCompatible_of_isGeneratingSectionFamily`
- `AlgebraicGeometry.Chow.projectiveLine_chernOneCap_witness`
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Chow

open PaperLib.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.HigherChow

/-! ### 1. General Proper Projection Formula and Linearized Chern Operators -/

section ProperProjectionHelpers

private noncomputable abbrev closureSubscheme (X : Scheme.{u}) (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩

private lemma residueDegree_genericPoint_eq_finrank_functionField
    {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V] (g : W ⟶ V) [IsDominant g] :
    let _ : Algebra V.functionField W.functionField := g.functionFieldMap.hom.toAlgebra
    g.residueDegree (genericPoint W) = Module.finrank V.functionField W.functionField := by
  let _ : Algebra V.functionField W.functionField := g.functionFieldMap.hom.toAlgebra
  have hgen : g (genericPoint W) = genericPoint V := g.genericPoint_eq_of_isDominant
  let eW := RingEquiv.ofBijective (W.residue (genericPoint W)).hom
    ⟨RingHom.injective _, W.residue_surjective _⟩
  let eV := (RingEquiv.ofBijective (V.residue (genericPoint V)).hom
    ⟨RingHom.injective _, V.residue_surjective _⟩).trans
    (V.residueFieldCongr hgen.symm).commRingCatIsoToRingEquiv
  let _ := (g.residueFieldMap (genericPoint W)).hom.toAlgebra
  rw [Scheme.Hom.residueDegree]
  refine (Algebra.finrank_eq_of_equiv_equiv eV eW ?_).symm
  ext fv
  obtain ⟨U, hU, hηU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (genericPoint V))
  have : Nonempty U := ⟨⟨genericPoint V, hηU⟩⟩
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint W, by change g (genericPoint W) ∈ U; rwa [hgen]⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V U hU
  obtain ⟨r₀, s₀, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(V, U)) fv
  have hgerm (a : Γ(V, U)) :
      (g.residueFieldMap (genericPoint W)).hom ((V.residueFieldCongr hgen.symm).hom
        ((V.residue (genericPoint V)).hom (V.germToFunctionField U a))) =
      (W.residue (genericPoint W)).hom (g.functionFieldMap.hom (V.germToFunctionField U a)) := by
    have hlhs : V.germToFunctionField U ≫ V.residue (genericPoint V) ≫
        (V.residueFieldCongr hgen.symm).hom ≫ g.residueFieldMap (genericPoint W) =
        g.app U ≫ W.germToFunctionField (g ⁻¹ᵁ U) ≫ W.residue (genericPoint W) := by
      rw [Scheme.residue_residueFieldCongr_assoc, Scheme.residue_residueFieldMap]
      change (V.presheaf.germ U (genericPoint V) hηU ≫
          V.presheaf.stalkSpecializes (specializes_of_eq hgen)) ≫
          g.stalkMap (genericPoint W) ≫ W.residue (genericPoint W) = _
      rw [TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap_assoc]
    have hrhs :=
      congrArg (· ≫ W.residue (genericPoint W)) (g.germToFunctionField_functionFieldMap U)
    exact (ConcreteCategory.congr_hom hlhs a).trans (ConcreteCategory.congr_hom hrhs a).symm
  change (g.residueFieldMap (genericPoint W)).hom ((V.residueFieldCongr hgen.symm).hom
      ((V.residue (genericPoint V)).hom
        (algebraMap Γ(V, U) V.functionField r₀ / algebraMap Γ(V, U) V.functionField s₀))) =
    (W.residue (genericPoint W)).hom (g.functionFieldMap.hom
      (algebraMap Γ(V, U) V.functionField r₀ / algebraMap Γ(V, U) V.functionField s₀))
  simp only [map_div₀]; exact congrArg₂ (· / ·) (hgerm r₀) (hgerm s₀)

private lemma toAlgebraicCycle_toWeilDivisor_eq_div_of_local {V : Scheme.{u}} [IsIntegral V]
    [IsNoetherian V] (D : Scheme.CartierDivisor V) {U : V.Opens} {y : V} (hyU : y ∈ U)
    [Nonempty U] (r : V.functionFieldˣ)
    (hrU : Scheme.rationalUnitClass V U (Additive.ofMul r) = (D |_ U)) :
    SchemeWeilDivisor.toAlgebraicCycle D.toWeilDivisor y =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div r y := by
  by_cases hy1 : coheight y = 1
  · let y1 : CodimensionOnePoint V := ⟨y, hy1⟩
    change SchemeWeilDivisor.toAlgebraicCycle D.toWeilDivisor y1 = _
    rw [SchemeWeilDivisor.toAlgebraicCycle_apply]
    change WeilDivisor.coeff D.toWeilDivisor y1 = _
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord D y1 hyU r hrU,
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
  · rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hy1,
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
      Scheme.ord_eq_zero_of_coheight_neq_one hy1]

private lemma map_toWeilDivisor_pullback_eq_smul_of_isProper (κ : Type u) [Field κ]
    {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V] [IsNoetherian W] [IsNoetherian V]
    [Scheme.Over W (Spec (.of κ))] [Scheme.Over V (Spec (.of κ))]
    [LocallyOfFiniteType (W ↘ Spec (.of κ))] [LocallyOfFiniteType (V ↘ Spec (.of κ))]
    (g : W ⟶ V) [g.IsOver (Spec (.of κ))] [IsProper g] [Surjective g]
    (hdim : topologicalKrullDim V = topologicalKrullDim W) (D : Scheme.CartierDivisor V) :
    AlgebraicCycle.map g height height
        (SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.pullback g D).toWeilDivisor) =
      g.residueDegree (genericPoint W) •
        SchemeWeilDivisor.toAlgebraicCycle D.toWeilDivisor := by
  let _ : Algebra V.functionField W.functionField := g.functionFieldMap.hom.toAlgebra
  have : FiniteDimensional V.functionField W.functionField :=
    g.finiteDimensional_functionField_of_dim_eq κ hdim
  ext y; obtain ⟨r, hr⟩ := D.exists_isLocalEquationAt y
  obtain ⟨U, hyU, hrU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hr
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have : Nonempty (g ⁻¹ᵁ U) := g.nonempty_preimage_of_isDominant U
  let rW : W.functionFieldˣ := Units.map g.functionFieldMap.hom.toMonoidHom r
  have hrW := Scheme.CartierDivisor.pullback_restrict_rationalUnitClass g hrU
  have hnorm : g.functionFieldNorm rW = r ^ Module.finrank V.functionField W.functionField := by
    apply Units.ext; rw [g.coe_functionFieldNorm, Units.val_pow_eq_pow_val]
    exact Algebra.norm_algebraMap (r : V.functionField)
  have hcongr : (∑ᶠ x ∈ g ⁻¹' {y},
      SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.pullback g D).toWeilDivisor x *
        (g.residueDegree x : ℤ)) =
      ∑ᶠ x ∈ g ⁻¹' {y},
        TauCeti.AlgebraicGeometry.AlgebraicCycle.div rW x * (g.residueDegree x : ℤ) :=
    finsum_mem_congr rfl fun x hx ↦ by
      rw [toAlgebraicCycle_toWeilDivisor_eq_div_of_local _
        (show x ∈ g ⁻¹ᵁ U from by change g x ∈ U; rw [hx]; exact hyU) rW hrW]
  rw [AlgebraicCycle.map_height_apply κ, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    toAlgebraicCycle_toWeilDivisor_eq_div_of_local D hyU r hrU,
    residueDegree_genericPoint_eq_finrank_functionField g, hcongr,
    ← AlgebraicCycle.map_height_apply κ,
    g.map_height_div_eq_div_functionFieldNorm_of_isProper κ hdim rW, hnorm]
  have hdiv_pow (m : ℕ) : TauCeti.AlgebraicGeometry.AlgebraicCycle.div (r ^ m) =
      m • TauCeti.AlgebraicGeometry.AlgebraicCycle.div r := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_mul, ih, succ_nsmul]
  rw [hdiv_pow, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply]

private lemma properPushforward_intersectCycle_primeCycle (κ : Type u) [Field κ]
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    (a : LineBundleClass Y) {k : ℤ} {x : X} (hx : x ∈ pointsOfDimension X k) :
    properPushforward κ f
        (LineBundleClass.intersectCycle κ (LineBundleClass.pullback f a) k
          ⟨AlgebraicCycle.primeCycle x,
            AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩) =
      LineBundleClass.intersectCycle κ a k
        (cyclesMap κ f ⟨AlgebraicCycle.primeCycle x,
          AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩) := by
  let WX := closureSubscheme X x; let VY := closureSubscheme Y (f x)
  let iX := WX.subschemeι; let iY := VY.subschemeι
  have : IsNoetherian WX.subscheme := isNoetherian_of_closedImmersion iX
  have : IsNoetherian VY.subscheme := isNoetherian_of_closedImmersion iY
  let _ : WX.subscheme.Over (Spec (.of κ)) := ⟨iX ≫ (X ↘ Spec (.of κ))⟩
  let _ : VY.subscheme.Over (Spec (.of κ)) := ⟨iY ≫ (Y ↘ Spec (.of κ))⟩
  have : iX.IsOver (Spec (.of κ)) := ⟨rfl⟩; have : iY.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (WX.subscheme ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (iX ≫ (X ↘ Spec (.of κ))))
  have : LocallyOfFiniteType (VY.subscheme ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (iY ≫ (Y ↘ Spec (.of κ))))
  have hηX : iX (genericPoint WX.subscheme) = x :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton x
  have hηY : iY (genericPoint VY.subscheme) = f x :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton (f x)
  have hgenX : genericPoint WX.subscheme ∈ pointsOfDimension WX.subscheme k := by
    rwa [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height iX, hηX,
      ← mem_pointsOfDimension]
  have hrange : Set.range (iX ≫ f) = closure {f x} := subset_antisymm
    (fun _ ⟨w, hw⟩ ↦ hw ▸ by
      have hs := (genericPoint_specializes w).map (iX ≫ f).continuous
      rw [Scheme.Hom.comp_apply, hηX] at hs
      exact hs.mem_closed isClosed_closure (subset_closure rfl))
    ((iX ≫ f).isClosedMap.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨genericPoint WX.subscheme, by simp [hηX]⟩))
  have hker : iY.ker ≤ (iX ≫ f).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (iX ≫ f) hrange.subset
  let g : WX.subscheme ⟶ VY.subscheme := IsClosedImmersion.lift iY (iX ≫ f) hker
  have hg_fac : g ≫ iY = iX ≫ f := IsClosedImmersion.lift_fac iY (iX ≫ f) hker
  have : g.IsOver (Spec (.of κ)) := ⟨by
    change g ≫ (iY ≫ (Y ↘ Spec (.of κ))) = iX ≫ (X ↘ Spec (.of κ))
    rw [← Category.assoc, hg_fac, Category.assoc, comp_over]⟩
  have : IsProper g :=
    have : IsProper (g ≫ iY) := hg_fac.symm ▸ inferInstance; IsProper.of_comp g iY
  have : Surjective g := ⟨fun v ↦ by
    have hv : iY v ∈ Set.range iY := ⟨v, rfl⟩
    rw [VY.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
      ← hrange] at hv
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, iY.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hg_fac, hw])⟩⟩
  have hdeg_eq : g.residueDegree (genericPoint WX.subscheme) = f.residueDegree x := by
    have hc12 : (g ≫ iY).residueDegree (genericPoint WX.subscheme) =
        (iX ≫ f).residueDegree (genericPoint WX.subscheme) := by rw [hg_fac]
    rwa [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks iY,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks iX, hηX, one_mul, mul_one] at hc12
  have hpf_pull (D : Scheme.CartierDivisor VY.subscheme)
      (hD : D.toLineBundleClass = LineBundleClass.pullback iY a) :
      properPushforward κ f
          (LineBundleClass.intersectIntegralSubscheme κ iX (LineBundleClass.pullback f a) k) =
        properPushforward κ iY (properPushforward κ g (cycleClass
          ⟨SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.pullback g D).toWeilDivisor,
            toAlgebraicCycle_mem_cyclesOfDimension κ iX hgenX _⟩)) := by
    have hDX : (Scheme.CartierDivisor.pullback g D).toLineBundleClass =
        LineBundleClass.pullback iX (LineBundleClass.pullback f a) := by
      rw [← Scheme.CartierDivisor.toLineBundleClass_pullback, hD, LineBundleClass.pullback_comp,
        hg_fac, ← LineBundleClass.pullback_comp]
    have hpf_eq : properPushforward κ (iX ≫ f) (n := k - 1) =
        properPushforward κ (g ≫ iY) (n := k - 1) := by
      have : ∀ (h₁ h₂ : WX.subscheme ⟶ Y) [h₁.IsOver (Spec (.of κ))] [h₂.IsOver (Spec (.of κ))]
          [IsProper h₁] [IsProper h₂], h₁ = h₂ →
          properPushforward κ h₁ (n := k - 1) = properPushforward κ h₂ (n := k - 1) := by
        rintro _ _ _ _ _ _ rfl; rfl
      exact this _ _ hg_fac.symm
    rw [LineBundleClass.intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ iX _ hgenX _ hDX,
      ← pushforwardLinear_apply iX (k - 1), ← properPushforward_eq_pushforward κ iX,
      ← LinearMap.comp_apply, ← properPushforward_comp κ iX f, hpf_eq,
      properPushforward_comp κ g iY, LinearMap.comp_apply]
  have hdim_eq_of_deg : f.residueDegree x ≠ 0 →
      topologicalKrullDim VY.subscheme = topologicalKrullDim WX.subscheme := fun hdeg ↦ by
    have hW := coheight_add_height_eq_topologicalKrullDim κ (genericPoint WX.subscheme)
    have hV := coheight_add_height_eq_topologicalKrullDim κ (genericPoint VY.subscheme)
    simp only [Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint,
      WithBot.coe_zero, zero_add] at hW hV
    rw [← hV, ← hW]; congr 1
    rw [← Scheme.Hom.height_apply_eq_height iX, ← Scheme.Hom.height_apply_eq_height iY, hηX, hηY,
      height_apply_eq_height_of_residueDegree_ne_zero κ f hdeg]
  by_cases hdim : topologicalKrullDim VY.subscheme = topologicalKrullDim WX.subscheme
  · let _ : Algebra VY.subscheme.functionField WX.subscheme.functionField :=
      g.functionFieldMap.hom.toAlgebra
    have : FiniteDimensional VY.subscheme.functionField WX.subscheme.functionField :=
      g.finiteDimensional_functionField_of_dim_eq κ hdim
    have hdeg : f.residueDegree x ≠ 0 := by
      rw [← hdeg_eq, residueDegree_genericPoint_eq_finrank_functionField g]
      exact Module.finrank_pos.ne'
    have hy : f x ∈ pointsOfDimension Y k := by
      rwa [mem_pointsOfDimension, height_apply_eq_height_of_residueDegree_ne_zero κ f hdeg,
        ← mem_pointsOfDimension]
    have hgenY : genericPoint VY.subscheme ∈ pointsOfDimension VY.subscheme k := by
      rwa [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height iY, hηY,
        ← mem_pointsOfDimension]
    obtain ⟨DY, hDY⟩ :=
      Scheme.CartierDivisor.toLineBundleClass_surjective (LineBundleClass.pullback iY a)
    have hmap_prime : cyclesMap κ f ⟨AlgebraicCycle.primeCycle x,
          AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩ =
        f.residueDegree x • ⟨AlgebraicCycle.primeCycle (f x),
          AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hy⟩ := by
      apply Subtype.ext; rw [coe_cyclesMap, AlgebraicCycle.map_primeCycle,
        AlgebraicCycle.mapCoeff_height_eq_residueDegree κ f x, AddSubgroup.coe_nsmul]
      ext z; simp [Function.locallyFinsuppWithin.coe_nsmul]
    rw [LineBundleClass.intersectCycle_primeCycle κ _ hx, hmap_prime, map_nsmul,
      LineBundleClass.intersectCycle_primeCycle κ a hy, hpf_pull DY hDY,
      LineBundleClass.intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ iY a hgenY DY hDY,
      ← pushforwardLinear_apply iY (k - 1), ← properPushforward_eq_pushforward κ iY,
      properPushforward_cycleClass, ← map_nsmul, ← map_nsmul]
    congr 2; apply Subtype.ext; rw [coe_cyclesMap, AddSubgroup.coe_nsmul, ← hdeg_eq]
    exact map_toWeilDivisor_pullback_eq_smul_of_isProper κ g hdim DY
  · have hdeg0 : f.residueDegree x = 0 := by_contra fun hne ↦ hdim (hdim_eq_of_deg hne)
    have hmap0 : cyclesMap κ f ⟨AlgebraicCycle.primeCycle x,
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩ = 0 := by
      apply Subtype.ext; rw [coe_cyclesMap, AlgebraicCycle.map_primeCycle,
        AlgebraicCycle.mapCoeff_height_eq_residueDegree κ f x, hdeg0, Nat.cast_zero, zero_smul]; rfl
    rw [hmap0, map_zero, LineBundleClass.intersectCycle_primeCycle κ _ hx]
    obtain ⟨n, hn_ht, hn_eq⟩ := mem_pointsOfDimension.mp hx
    have hdimWX : topologicalKrullDim WX.subscheme = (n : ℕ) := by
      have h0 : Order.coheight (genericPoint WX.subscheme) = 0 :=
        Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
      have hc := coheight_add_height_eq_topologicalKrullDim κ (genericPoint WX.subscheme)
      rw [h0, WithBot.coe_zero, zero_add, ← Scheme.Hom.height_apply_eq_height iX, hηX, hn_ht] at hc
      exact hc.symm
    have hV_dim := coheight_add_height_eq_topologicalKrullDim κ (genericPoint VY.subscheme)
    rw [Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint,
      WithBot.coe_zero, zero_add] at hV_dim
    obtain ⟨mV, hmV⟩ := WithTop.ne_top_iff_exists.mp
      (show Order.height (genericPoint VY.subscheme) ≠ ⊤ from by
        rw [height_eq_toNat_trdeg_residueField κ]; exact ENat.natCast_ne_top _)
    have hdimVY : topologicalKrullDim VY.subscheme = (mV : ℕ) := by rw [← hV_dim, ← hmV]; rfl
    have hle : mV ≤ n := by
      have hdom := Scheme.Hom.topologicalKrullDim_le_of_isDominant κ g
      rw [hdimVY, hdimWX] at hdom; exact_mod_cast hdom
    have hlt : mV < n := lt_of_le_of_ne hle fun heq ↦ hdim (by rw [hdimVY, hdimWX, heq])
    obtain ⟨DY0, hDY0⟩ :=
      Scheme.CartierDivisor.toLineBundleClass_surjective (LineBundleClass.pullback iY a)
    by_cases hmV_succ : mV + 1 = n
    · obtain ⟨r, hr⟩ := DY0.exists_isLocalEquationAt (genericPoint VY.subscheme)
      obtain ⟨U, hyU, hrU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hr
      have : Nonempty U := ⟨⟨genericPoint VY.subscheme, hyU⟩⟩
      let DY := DY0 - Scheme.principalCartierDivisor VY.subscheme r
      have hDY : DY.toLineBundleClass = LineBundleClass.pullback iY a := by
        dsimp only [DY]; rw [sub_eq_add_neg, Scheme.CartierDivisor.toLineBundleClass_add,
          Scheme.CartierDivisor.toLineBundleClass_neg,
          Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor, inv_one, mul_one, hDY0]
      have hDY_U : DY |_ U = 0 := by
        dsimp only [DY]; simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_sub]
        change (DY0 |_ U) - ((Scheme.principalCartierDivisor VY.subscheme r) |_ U) = 0
        rw [Scheme.principalCartierDivisor_restrict, hrU, sub_self]
      have : Nonempty (g ⁻¹ᵁ U) := g.nonempty_preimage_of_isDominant U
      have hDX_pre : (Scheme.CartierDivisor.pullback g DY) |_ (g ⁻¹ᵁ U) = 0 := by
        simpa using Scheme.CartierDivisor.pullback_restrict_of_restrict_eq_rationalUnitClass
          g DY U 0 (by simpa using hDY_U)
      have hpush_zero : cyclesMap κ g ⟨SchemeWeilDivisor.toAlgebraicCycle
          (Scheme.CartierDivisor.pullback g DY).toWeilDivisor,
          toAlgebraicCycle_mem_cyclesOfDimension κ iX hgenX _⟩ = 0 := by
        apply Subtype.ext; ext y
        by_cases hy_gen : y = genericPoint VY.subscheme
        · subst hy_gen; rw [coe_cyclesMap, AlgebraicCycle.map_height_apply κ]
          refine finsum_mem_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
          have hwU : w ∈ g ⁻¹ᵁ U := by
            change g w ∈ U; rw [Set.mem_preimage, Set.mem_singleton_iff] at hw; rwa [hw]
          have hcoeff0 : SchemeWeilDivisor.toAlgebraicCycle
              (Scheme.CartierDivisor.pullback g DY).toWeilDivisor w = 0 := by
            by_cases hw1 : Order.coheight w = 1
            · rw [SchemeWeilDivisor.toAlgebraicCycle_apply _ ⟨w, hw1⟩]
              change WeilDivisor.coeff (Scheme.CartierDivisor.pullback g DY).toWeilDivisor
                ⟨w, hw1⟩ = 0
              rw [Scheme.CartierDivisor.coeff_toWeilDivisor]
              exact Scheme.CartierDivisor.orderAt_eq_zero_of_restrict_eq_zero
                (Scheme.CartierDivisor.pullback g DY) ⟨w, hw1⟩ (g ⁻¹ᵁ U) hwU hDX_pre
            · exact SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ w hw1
          rw [hcoeff0, zero_mul]
        · have hy_not : y ∉ pointsOfDimension VY.subscheme (k - 1) := by
            rw [show k - 1 = (mV : ℤ) by omega, mem_pointsOfDimension_iff_eq_genericPoint κ hdimVY]
            exact hy_gen
          exact Function.notMem_support.mp fun hs ↦
            hy_not (mem_cyclesOfDimension_iff.mp (cyclesMap κ g _).2 hs)
      rw [hpf_pull DY hDY, properPushforward_cycleClass, hpush_zero, map_zero, map_zero]
    · have hsub : Subsingleton (ChowGroup VY.subscheme (k - 1)) := by
        by_cases hk0 : k - 1 < 0
        · exact ChowGroup.subsingleton_of_neg VY.subscheme hk0
        · have hlt' : topologicalKrullDim VY.subscheme < ((n - 1 : ℕ) : ℕ) := by
            rw [hdimVY]; exact_mod_cast (by omega : mV < n - 1)
          rw [show k - 1 = ((n - 1 : ℕ) : ℤ) by omega]
          exact ChowGroup.subsingleton_of_topologicalKrullDim_lt hlt'
      rw [hpf_pull DY0 hDY0, Subsingleton.elim (properPushforward κ g _) 0, map_zero]

end ProperProjectionHelpers

section ProperProjection

variable (κ : Type u) [Field κ] {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
  [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]

/-- **General cycle-level proper projection formula (Fulton Prop. 2.3(c) / Stacks 02RA).**
For any proper morphism `f : X ⟶ Y` of Noetherian schemes locally of finite type over `Spec κ`,
`f_*(c₁(f^* a) ∩_cyc α) = c₁(a) ∩_cyc (f_* α)` in `CH_{k-1}(Y)`. -/
theorem properPushforward_intersectCycle (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    (a : LineBundleClass Y) (k : ℤ) (α : cyclesOfDimension X k) :
    properPushforward κ f (LineBundleClass.intersectCycle κ (LineBundleClass.pullback f a) k α) =
      LineBundleClass.intersectCycle κ a k (cyclesMap κ f α) := by
  obtain ⟨S, hS, hα⟩ := TauCeti.AlgebraicGeometry.Chow.exists_finset_eq_sum_primeCycle α
  conv_lhs => rw [hα]
  conv_rhs => rw [hα]
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg ((α : AlgebraicCycle X ℤ) x.1 • ·)
    (properPushforward_intersectCycle_primeCycle κ f a (hS x.1 x.2))

/-- **General Chow-level proper projection formula (Fulton Prop. 2.3(c)).**
For any proper morphism `f : X ⟶ Y` of Noetherian schemes locally of finite type over `Spec κ`,
`f_*(c₁(f^* a) ∩ β) = c₁(a) ∩ (f_* β)` in `CH_{k-1}(Y)`. -/
theorem properPushforward_chernOneCap (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    {a : LineBundleClass Y} {k : ℤ} (ha : LineBundleClass.IsRatCompatible κ a k)
    (hfa : LineBundleClass.IsRatCompatible κ (LineBundleClass.pullback f a) k)
    (β : ChowGroup X k) :
    properPushforward κ f (LineBundleClass.chernOneCap hfa β) =
      LineBundleClass.chernOneCap ha (properPushforward κ f β) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective β
  rw [LineBundleClass.chernOneCap_cycleClass, properPushforward_cycleClass,
    LineBundleClass.chernOneCap_cycleClass]
  exact properPushforward_intersectCycle κ f a k α

end ProperProjection

section LinearAndRationalChern

variable {κ : Type u} [Field κ] {X : Scheme.{u}} [IsNoetherian X]
  [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- The `ℤ`-linear first Chern cap operator `c₁(a) ∩ (-) : CH_k(X) →ₗ[ℤ] CH_{k-1}(X)`. -/
noncomputable def chernOneCapLinear {a : LineBundleClass X} {k : ℤ}
    (ha : LineBundleClass.IsRatCompatible κ a k) : ChowGroup X k →ₗ[ℤ] ChowGroup X (k - 1) :=
  (LineBundleClass.chernOneCap ha).toIntLinearMap

/-- Unfolding lemma for `chernOneCapLinear`. -/
theorem chernOneCapLinear_def {a : LineBundleClass X} {k : ℤ}
    (ha : LineBundleClass.IsRatCompatible κ a k) :
    chernOneCapLinear ha = (LineBundleClass.chernOneCap ha).toIntLinearMap := by rfl

/-- Evaluation of `chernOneCapLinear ha` on `β : ChowGroup X k`. -/
@[simp, grind =] theorem chernOneCapLinear_apply {a : LineBundleClass X} {k : ℤ}
    (ha : LineBundleClass.IsRatCompatible κ a k) (β : ChowGroup X k) :
    chernOneCapLinear ha β = LineBundleClass.chernOneCap ha β := by rfl

/-- `c₁(1) ∩ β = 0` for the trivial line-bundle class `1 : LineBundleClass X`. -/
@[simp] theorem chernOneCap_one (k : ℤ)
    (h1 : LineBundleClass.IsRatCompatible κ (1 : LineBundleClass X) k :=
      LineBundleClass.isRatCompatible_one κ k)
    (β : ChowGroup X k) : LineBundleClass.chernOneCap h1 β = 0 := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective β
  rw [LineBundleClass.chernOneCap_cycleClass, LineBundleClass.intersectCycle_one]

/-- Additivity `c₁(a * b) ∩ β = c₁(a) ∩ β + c₁(b) ∩ β` of the Chow first Chern operator. -/
theorem chernOneCap_mul {a b : LineBundleClass X} {k : ℤ}
    (ha : LineBundleClass.IsRatCompatible κ a k) (hb : LineBundleClass.IsRatCompatible κ b k)
    (hab : LineBundleClass.IsRatCompatible κ (a * b) k := ha.mul κ hb)
    (β : ChowGroup X k) :
    LineBundleClass.chernOneCap hab β =
      LineBundleClass.chernOneCap ha β + LineBundleClass.chernOneCap hb β := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective β
  rw [LineBundleClass.chernOneCap_cycleClass, LineBundleClass.chernOneCap_cycleClass,
    LineBundleClass.chernOneCap_cycleClass, LineBundleClass.intersectCycle_mul]

/-- Inversion law `c₁(a⁻¹) ∩ β = -(c₁(a) ∩ β)` of the Chow first Chern operator. -/
theorem chernOneCap_inv {a : LineBundleClass X} {k : ℤ}
    (ha : LineBundleClass.IsRatCompatible κ a k)
    (hainv : LineBundleClass.IsRatCompatible κ a⁻¹ k := ha.inv κ)
    (β : ChowGroup X k) :
    LineBundleClass.chernOneCap hainv β = -LineBundleClass.chernOneCap ha β := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective β
  rw [LineBundleClass.chernOneCap_cycleClass, LineBundleClass.chernOneCap_cycleClass,
    LineBundleClass.intersectCycle_inv]

/-- The `ℚ`-linear first Chern cap operator `c₁(a) ∩ (-) : CH_k(X)_ℚ →ₗ[ℚ] CH_{k-1}(X)_ℚ`. -/
noncomputable def rationalChernOneCap {a : LineBundleClass X} {k : ℤ}
    (ha : LineBundleClass.IsRatCompatible κ a k) :
    rationalChowGroup X k →ₗ[ℚ] rationalChowGroup X (k - 1) :=
  (chernOneCapLinear ha).baseChange ℚ

/-- Unfolding lemma for `rationalChernOneCap`. -/
theorem rationalChernOneCap_def {a : LineBundleClass X} {k : ℤ}
    (ha : LineBundleClass.IsRatCompatible κ a k) :
    rationalChernOneCap ha = (chernOneCapLinear ha).baseChange ℚ := by rfl

/-- Evaluation of `rationalChernOneCap` on pure tensors `q ⊗ₜ[ℤ] c`. -/
@[simp, grind =] theorem rationalChernOneCap_tmul {a : LineBundleClass X} {k : ℤ}
    (ha : LineBundleClass.IsRatCompatible κ a k) (q : ℚ) (c : ChowGroup X k) :
    rationalChernOneCap ha (q ⊗ₜ[ℤ] c) = q ⊗ₜ[ℤ] LineBundleClass.chernOneCap ha c :=
  LinearMap.baseChange_tmul (chernOneCapLinear ha) q c

end LinearAndRationalChern

section RationalProjection

/-- **`ℚ`-linear proper projection formula:** `f_*(c₁(f^* a) ∩ β) = c₁(a) ∩ (f_* β)` in
`CH_{k-1}(Y)_ℚ`. -/
theorem rationalProperPushforward_rationalChernOneCap (κ : Type u) [Field κ]
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    {a : LineBundleClass Y} {k : ℤ} (ha : LineBundleClass.IsRatCompatible κ a k)
    (hfa : LineBundleClass.IsRatCompatible κ (LineBundleClass.pullback f a) k)
    (β : rationalChowGroup X k) :
    rationalProperPushforward κ f (rationalChernOneCap hfa β) =
      rationalChernOneCap ha (rationalProperPushforward κ f β) := by
  have h1 : (properPushforward κ f).comp (chernOneCapLinear hfa) =
      (chernOneCapLinear ha).comp (properPushforward κ f) :=
    LinearMap.ext fun c ↦ properPushforward_chernOneCap κ f ha hfa c
  have h2 := congrArg (LinearMap.baseChange ℚ) h1
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, ← rationalProperPushforward_def,
    ← rationalProperPushforward_def, ← rationalChernOneCap_def, ← rationalChernOneCap_def] at h2
  exact LinearMap.congr_fun h2 β

/-- **`ℚ`-linear closed-immersion projection formula:** `i_*(c₁(i^* a) ∩ β) = c₁(a) ∩ (i_* β)` in
`CH_{k-1}(Y)_ℚ`. -/
theorem rationalPushforward_rationalChernOneCap {κ : Type u} [Field κ] {Z Y : Scheme.{u}}
    [IsNoetherian Z] [IsNoetherian Y] [Scheme.Over Z (Spec (.of κ))]
    [Scheme.Over Y (Spec (.of κ))] [LocallyOfFiniteType (Z ↘ Spec (.of κ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of κ))] (i : Z ⟶ Y) [i.IsOver (Spec (.of κ))]
    [IsClosedImmersion i] {a : LineBundleClass Y} {k : ℤ}
    (ha : LineBundleClass.IsRatCompatible κ a k)
    (hia : LineBundleClass.IsRatCompatible κ (LineBundleClass.pullback i a) k)
    (β : rationalChowGroup Z k) :
    rationalPushforward i (k - 1) (rationalChernOneCap hia β) =
      rationalChernOneCap ha (rationalPushforward i k β) := by
  rw [← rationalProperPushforward_eq_rationalPushforward κ i,
    ← rationalProperPushforward_eq_rationalPushforward κ i]
  exact rationalProperPushforward_rationalChernOneCap κ i ha hia β

end RationalProjection

/-! ### 2. `IsRatCompatible` Descent for Twisting Sheaves and Projective Pullbacks -/

section RatCompatibilityDescent

/-- On a quasi-compact scheme `X`, every locally finite family of integral closed subschemes
`F : RatEquivFamily X k` has a finite index type `F.ι`. -/
theorem RatEquivFamily.finite_index {X : Scheme.{u}} [CompactSpace X] {k : ℤ}
    (F : RatEquivFamily X k) : Finite F.ι := by
  classical
  choose U hU_nhds hU_fin using F.locallyFinite
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ interior (U x))
    (fun _ ↦ isOpen_interior)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU_nhds x)⟩
  refine Set.finite_univ_iff.mp <| (S.finite_toSet.biUnion fun x _ ↦ hU_fin x).subset fun j _ ↦ ?_
  obtain ⟨y, hy⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ (F.i j (genericPoint (F.W j)))))
  exact Set.mem_iUnion₂.mpr ⟨y, hy.1, F.i j (genericPoint (F.W j)),
    ⟨genericPoint (F.W j), rfl⟩, interior_subset hy.2⟩

private lemma ratEquivFamily_eq_sum_cyclesPushforward (κ : Type u) [Field κ] {X : Scheme.{u}}
    [IsNoetherian X] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    {m : ℤ} (F : RatEquivFamily X m) {α : cyclesOfDimension X m} (hF : F.cycle = α) :
    have _ : Finite F.ι := RatEquivFamily.finite_index F
    let _ : Fintype F.ι := Fintype.ofFinite F.ι
    let _ (j : F.ι) : (F.W j).Over (Spec (.of κ)) := ⟨F.i j ≫ (X ↘ Spec (.of κ))⟩
    let _ (j : F.ι) : LocallyOfFiniteType ((F.W j) ↘ Spec (.of κ)) :=
      inferInstanceAs (LocallyOfFiniteType (F.i j ≫ (X ↘ Spec (.of κ))))
    α = ∑ j : F.ι, cyclesPushforward (F.i j) (principalCycle κ (F.genericPoint_mem j) (F.r j)) := by
  have hfin : Finite F.ι := RatEquivFamily.finite_index F
  let _ : Fintype F.ι := Fintype.ofFinite F.ι
  let _ (j : F.ι) : (F.W j).Over (Spec (.of κ)) := ⟨F.i j ≫ (X ↘ Spec (.of κ))⟩
  let _ (j : F.ι) : LocallyOfFiniteType ((F.W j) ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (F.i j ≫ (X ↘ Spec (.of κ))))
  apply Subtype.ext; ext x
  rw [← hF, RatEquivFamily.cycle_apply, finsum_eq_sum_of_fintype]
  change _ = ((cyclesOfDimension X m).subtype (∑ j : F.ι, _)) x
  rw [map_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [AddSubgroup.subtype_apply, coe_cyclesPushforward, coe_principalCycle,
    RatEquivFamily.component_def]

/-- On any `Proj 𝒜` covered by degree-one standard opens `D₊(f i)` indexed by an arbitrary
type `ι : Type*`, every twisting sheaf `𝒪(n)` (`n : ℤ`) is invertible. -/
theorem twistingSheaf_isInvertible_of_iSup_eq_top {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {ι : Type*} (f : ι → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤) (n : ℤ) :
    TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
      (Proj.twistingSheaf 𝒜 n) := by
  have hi : ∀ x : Proj 𝒜, ∃ i : ι, x ∈ Proj.basicOpen 𝒜 (f i) := fun x ↦
    Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x)
  exact Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun x : Proj 𝒜 ↦ f (hi x).choose)
    (fun x ↦ hf (hi x).choose)
    (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, (hi x).choose_spec⟩) n

private lemma intersectCycle_principalCycle_pullback_twisting_one_normal (κ : Type u) [Field κ]
    {W : Scheme.{u}} [IsNoetherian W] [IsIntegral W] [IsNormalScheme W]
    [W.Over (Spec (.of κ))] [LocallyOfFiniteType (W ↘ Spec (.of κ))]
    {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤) (q : W ⟶ Proj 𝒜)
    {m : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (m + 1)) (r : W.functionFieldˣ)
    (hinv₁ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
      (Proj.twistingSheaf 𝒜 1)) :
    LineBundleClass.intersectCycle κ
        (LineBundleClass.pullback q (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, hinv₁⟩)) m
        (principalCycle κ hW r) = 0 := by
  classical
  have hi : ∀ x : Proj 𝒜, ∃ i : ι, x ∈ Proj.basicOpen 𝒜 (f i) := fun x ↦
    Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x)
  let f' : Proj 𝒜 → A := fun x ↦ f (hi x).choose
  have hf' : ∀ x : Proj 𝒜, f' x ∈ 𝒜 1 := fun x ↦ hf (hi x).choose
  have hcover' : ⨆ x : Proj 𝒜, Proj.basicOpen 𝒜 (f' x) = ⊤ :=
    top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, (hi x).choose_spec⟩
  have hinv (n : ℤ) := Proj.isInvertible_twistingSheaf_of_iSup_eq_top f' hf' hcover' n
  let S : Finset W :=
    (Function.locallyFinsupp.finite_support (principalCycle κ hW r : AlgebraicCycle W ℤ)).toFinset
  let T : Finset (Proj 𝒜) := insert (q (genericPoint W)) (S.image q)
  obtain ⟨d, r₁, r₂, hT⟩ := exists_consecutive_degree_mem_basicOpen f hf hcover T
  have hord0 : ∀ v : W, v ∉ S → W.ord (r : W.functionField) v = 0 := fun v hv ↦ by
    simpa [S, principalCycle_apply] using hv
  have hvan_deg (k : ℕ) (rk : ↥(𝒜 k)) (hk_gen : q (genericPoint W) ∈ Proj.basicOpen 𝒜 (rk : A))
      (hk_S : ∀ v ∈ S, q v ∈ Proj.basicOpen 𝒜 (rk : A)) :
      LineBundleClass.intersectCycle κ (LineBundleClass.pullback q
          (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 (k : ℤ), hinv (k : ℤ)⟩)) m
        (principalCycle κ hW r) = 0 := by
    let Lk : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 (k : ℤ), hinv (k : ℤ)⟩
    let Mk : InvertibleSheaf W := (InvertibleSheaf.pullback q).obj Lk
    let sk : Γ(Mk.obj, ⊤) :=
      InvertibleSheaf.pullbackGlobalSection q Lk (Proj.toTwistingSheaf 𝒜 rfl ⊤ rk)
    have hloc : Mk.obj.nonvanishingLocus sk = q ⁻¹ᵁ Proj.basicOpen 𝒜 (rk : A) := by
      rw [InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection]
      change q ⁻¹ᵁ (Proj.twistingSheaf 𝒜 (k : ℤ)).nonvanishingLocus
          (Proj.toTwistingSheaf 𝒜 rfl ⊤ rk) = _
      rw [Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf f' hf' hcover' k rk]
    have hsk_ne : sk ≠ 0 := fun h0 ↦ by
      have hm : genericPoint W ∈ Mk.obj.nonvanishingLocus sk := by rw [hloc]; exact hk_gen
      rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hm; exact hm
    have hreg : Mk.IsRegularSection sk := InvertibleSheaf.isRegularSection_iff_ne_zero.mpr hsk_ne
    let Ik := Mk.zeroLocusIdealSheaf sk
    have hIk : Ik.IsEffectiveCartier := hreg.isEffectiveCartier_zeroLocusIdealSheaf
    have hdisj := intersectCycle_principalCycle_eq_zero_of_disjoint κ hW hIk r fun v _ hvI ↦
      hord0 v fun hvS ↦ by
        rw [InvertibleSheaf.support_zeroLocusIdealSheaf] at hvI
        exact hvI (by change v ∈ Mk.obj.nonvanishingLocus sk; rw [hloc]; exact hk_S v hvS)
    rwa [hreg.mk_divisorLineBundle_zeroLocusIdealSheaf, ← LineBundleClass.pullback_mk q Lk] at hdisj
  have hgenT := hT (q (genericPoint W)) (Finset.mem_insert_self _ _)
  have h1 := hvan_deg d r₁ hgenT.1 fun v hvS ↦
    (hT _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q hvS))).1
  have h2 := hvan_deg (d + 1) r₂ hgenT.2 fun v hvS ↦
    (hT _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q hvS))).2
  rw [Proj.lineBundleClass_twistingSheaf_eq_zpow f' hf' hcover' (d : ℤ)] at h1
  rw [Proj.lineBundleClass_twistingSheaf_eq_zpow f' hf' hcover' ((d + 1 : ℕ) : ℤ),
    Nat.cast_add, Nat.cast_one, zpow_add_one] at h2
  rw [← LineBundleClass.pullbackHom_apply q] at h1 h2
  rw [map_mul, LineBundleClass.intersectCycle_mul, h1, zero_add] at h2
  rwa [LineBundleClass.pullbackHom_apply q] at h2

private lemma intersectCycle_principalCycle_pullback_twisting_one (κ : Type u) [Field κ]
    {W : Scheme.{u}} [IsNoetherian W] [IsIntegral W]
    [W.Over (Spec (.of κ))] [LocallyOfFiniteType (W ↘ Spec (.of κ))]
    {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤) (q : W ⟶ Proj 𝒜)
    {m : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (m + 1)) (r : W.functionFieldˣ)
    (hinv₁ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
      (Proj.twistingSheaf 𝒜 1)) :
    LineBundleClass.intersectCycle κ
        (LineBundleClass.pullback q (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, hinv₁⟩)) m
        (principalCycle κ hW r) = 0 := by
  let ι₀ : Spec W.functionField ⟶ W := W.fromSpecStalk (genericPoint W)
  let Wn : Scheme.{u} := W.normalization; let ν : Wn ⟶ W := W.fromNormalization
  have hfin : IsFinite ν := by
    change IsFinite ι₀.fromNormalization
    exact isFinite_fromNormalization_fromSpecStalk_genericPoint_iff.mpr fun U hU _ ↦ by
      let φ := ((W ↘ Spec (.of κ)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of κ)).inv.hom
      let _ : Algebra κ Γ(W, U) := φ.toAlgebra
      have : Algebra.FiniteType κ Γ(W, U) :=
        (W ↘ Spec (.of κ)).finiteType_ΓSpecIso_inv_comp_appLE hU
      have : TauCeti.Ring.IsUniversallyJapanese κ := TauCeti.Ring.IsUniversallyJapanese.of_field κ
      have : TauCeti.Ring.IsNagata Γ(W, U) :=
        TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType κ Γ(W, U)
      infer_instance
  have : IsLocallyNoetherian Wn := LocallyOfFiniteType.isLocallyNoetherian ν
  have : CompactSpace Wn := QuasiCompact.compactSpace_of_compactSpace ν
  have : IsNoetherian Wn := ⟨⟩
  let _ : Wn.Over (Spec (.of κ)) := ⟨ν ≫ (W ↘ Spec (.of κ))⟩
  have : ν.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Wn ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ (W ↘ Spec (.of κ))))
  have hι_iso : IsIso ι₀.functionFieldMap := by
    let p0 : Spec W.functionField := IsLocalRing.closedPoint (W.functionField : Type u)
    have hη_eq : genericPoint (Spec W.functionField) = p0 := Subsingleton.elim _ _
    have : IsIso ((Spec W.functionField).presheaf.stalkSpecializes (specializes_of_eq hη_eq)) := by
      have : ∀ {x y : Spec W.functionField} (h : x = y),
          IsIso ((Spec W.functionField).presheaf.stalkSpecializes (specializes_of_eq h)) := by
        rintro x _ rfl; simp only [TopCat.Presheaf.stalkSpecializes_refl]; infer_instance
      exact this hη_eq
    have h1 : Spec.map ι₀.functionFieldMap = Spec.map ((stalkClosedPointIso W.functionField).inv ≫
        (Spec W.functionField).presheaf.stalkSpecializes (specializes_of_eq hη_eq)) := by
      rw [Spec.map_comp, Spec_stalkClosedPointIso]
      change _ = _ ≫ (Spec W.functionField).fromSpecStalk p0
      rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hη_eq)]
      exact (cancel_mono ι₀).mp (Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk ι₀)
    rw [Spec.map_inj] at h1; rw [h1]; exact inferInstance
  have hν_bij : Function.Bijective ν.functionFieldMap.hom := by
    have hcomp_cat :
        ν.functionFieldMap ≫ W.toNormalization.functionFieldMap = ι₀.functionFieldMap :=
      (Scheme.Hom.eq_functionFieldMap_iff ι₀ _).mpr <| by
        rw [Spec.map_comp_assoc, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
          Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc,
          W.toNormalization_fromNormalization]
    refine ⟨ν.functionFieldMap.hom.injective, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso ι₀.functionFieldMap).2
      (W.toNormalization.functionFieldMap.hom y)
    exact ⟨x, W.toNormalization.functionFieldMap.hom.injective <| by
      have hcomp := congrArg CommRingCat.Hom.hom hcomp_cat
      rw [CommRingCat.hom_comp] at hcomp; rw [← RingHom.comp_apply, hcomp, hx]⟩
  have hWn : genericPoint Wn ∈ pointsOfDimension Wn (m + 1) := by
    have hdeg := (ν.residueDegree_ne_zero_iff (genericPoint Wn)).mpr
      (ν.finite_residueField (genericPoint Wn))
    rwa [mem_pointsOfDimension, ← height_apply_eq_height_of_residueDegree_ne_zero κ ν hdeg,
      W.fromNormalization_genericPoint, ← mem_pointsOfDimension]
  let rn : Wn.functionFieldˣ := Units.map ν.functionFieldMap.hom.toMonoidHom r
  have hnorm : ν.functionFieldNorm rn = r := by
    let _ : Algebra W.functionField Wn.functionField := ν.functionFieldMap.hom.toAlgebra
    have hrank : Module.finrank W.functionField Wn.functionField = 1 := by
      rw [← (AlgEquiv.ofBijective (Algebra.ofId _ _) hν_bij).toLinearEquiv.finrank_eq,
        Module.finrank_self]
    ext; rw [Scheme.Hom.coe_functionFieldNorm, Units.coe_map]
    change Algebra.norm W.functionField (algebraMap W.functionField Wn.functionField _) = _
    rw [Algebra.norm_algebraMap, hrank, pow_one]
  have hmap : cyclesMap κ ν (principalCycle κ hWn rn) = principalCycle κ hW r := Subtype.ext <| by
    rw [coe_cyclesMap, coe_principalCycle, coe_principalCycle,
      Scheme.Hom.map_height_div_eq_div_functionFieldNorm κ ν rn, hnorm]
  rw [← hmap, ← LineBundleClass.finitePushforward_intersectCycle κ ν
      (LineBundleClass.pullback q (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, hinv₁⟩)) m
      (principalCycle κ hWn rn), LineBundleClass.pullback_comp,
    intersectCycle_principalCycle_pullback_twisting_one_normal κ f hf hcover (ν ≫ q) hWn rn hinv₁,
    map_zero]

/-- **Unconditional rational compatibility for pullbacks of `𝒪(1)` (Fulton Thm. 2.4).**
Let `𝒜` be an `ℕ`-graded commutative ring covered by degree-one standard opens `D₊(f i)` and let
`p : X ⟶ Proj 𝒜` be any morphism from a Noetherian scheme `X` locally of finite type over
`Spec κ`. Then `p^* [𝒪_{Proj 𝒜}(1)]` is rationally compatible in every dimension `m : ℤ`. -/
theorem isRatCompatible_pullback_twistingSheaf_one (κ : Type u) [Field κ] {X : Scheme.{u}}
    [IsNoetherian X] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤) (p : X ⟶ Proj 𝒜) (m : ℤ) :
    have hinv₁ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
        (Proj.twistingSheaf 𝒜 1) :=
      twistingSheaf_isInvertible_of_iSup_eq_top f hf hcover 1
    LineBundleClass.IsRatCompatible κ
      (LineBundleClass.pullback p (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, hinv₁⟩)) m := by
  intro hinv₁ α hα
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  have _ : Finite F.ι := RatEquivFamily.finite_index F
  let _ : Fintype F.ι := Fintype.ofFinite F.ι
  let _ (j : F.ι) : (F.W j).Over (Spec (.of κ)) := ⟨F.i j ≫ (X ↘ Spec (.of κ))⟩
  have _ (j : F.ι) : (F.i j).IsOver (Spec (.of κ)) := ⟨rfl⟩
  have _ (j : F.ι) : LocallyOfFiniteType ((F.W j) ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (F.i j ≫ (X ↘ Spec (.of κ))))
  have _ (j : F.ι) : IsNoetherian (F.W j) := isNoetherian_of_closedImmersion (F.i j)
  rw [AddMonoidHom.mem_ker, ratEquivFamily_eq_sum_cyclesPushforward κ F hF, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← LineBundleClass.pushforward_intersectCycle κ (F.i j), LineBundleClass.pullback_comp,
    intersectCycle_principalCycle_pullback_twisting_one κ f hf hcover (F.i j ≫ p)
      (F.genericPoint_mem j) (F.r j) hinv₁, map_zero]

/-- **Unconditional rational compatibility for pullbacks of `𝒪(n)` (`n : ℤ`).** -/
theorem isRatCompatible_pullback_twistingSheaf (κ : Type u) [Field κ] {X : Scheme.{u}}
    [IsNoetherian X] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤) (p : X ⟶ Proj 𝒜) (n m : ℤ) :
    have hinv : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
        (Proj.twistingSheaf 𝒜 n) :=
      twistingSheaf_isInvertible_of_iSup_eq_top f hf hcover n
    LineBundleClass.IsRatCompatible κ
      (LineBundleClass.pullback p (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 n, hinv⟩)) m := by
  intro hinv
  have hi : ∀ x : Proj 𝒜, ∃ i : ι, x ∈ Proj.basicOpen 𝒜 (f i) := fun x ↦
    Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x)
  let f' : Proj 𝒜 → A := fun x ↦ f (hi x).choose
  have hf' : ∀ x : Proj 𝒜, f' x ∈ 𝒜 1 := fun x ↦ hf (hi x).choose
  have hcover' : ⨆ x : Proj 𝒜, Proj.basicOpen 𝒜 (f' x) = ⊤ :=
    top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, (hi x).choose_spec⟩
  have h1 := isRatCompatible_pullback_twistingSheaf_one κ f' hf' hcover' p m
  dsimp only at h1; rw [← LineBundleClass.pullbackHom_apply p] at h1
  rw [Proj.lineBundleClass_twistingSheaf_eq_zpow f' hf' hcover' n,
    ← LineBundleClass.pullbackHom_apply p, map_zpow,
    ← LineBundleClass.mem_ratCompatibleSubgroup_iff κ]
  exact Subgroup.zpow_mem (LineBundleClass.ratCompatibleSubgroup κ X m)
    ((LineBundleClass.mem_ratCompatibleSubgroup_iff κ).mpr h1) n

/-- On any Noetherian `Proj 𝒜` locally of finite type over `Spec κ` covered by degree-one standard
opens, every twisting class `[𝒪(n)]` is rationally compatible in every dimension `m : ℤ`. -/
theorem isRatCompatible_twistingSheaf (κ : Type u) [Field κ]
    {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] [IsNoetherian (Proj 𝒜)] [(Proj 𝒜).Over (Spec (.of κ))]
    [LocallyOfFiniteType (Proj 𝒜 ↘ Spec (.of κ))]
    {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤) (n m : ℤ) :
    have hinv : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
        (Proj.twistingSheaf 𝒜 n) :=
      twistingSheaf_isInvertible_of_iSup_eq_top f hf hcover n
    LineBundleClass.IsRatCompatible κ (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 n, hinv⟩) m := by
  intro hinv
  have h := isRatCompatible_pullback_twistingSheaf κ f hf hcover (𝟙 (Proj 𝒜)) n m
  dsimp only at h; rwa [LineBundleClass.pullback_id] at h

/-- **Rational compatibility for pullbacks of `𝒪_{ℙ^{m₀}_R}(1)`** along arbitrary morphisms
`q : X ⟶ projectiveSpace R m₀` over any commutative ring `R`. -/
theorem isRatCompatible_pullback_projectiveSpaceTwistingOne (κ : Type u) [Field κ]
    {X : Scheme.{u}} [IsNoetherian X] [X.Over (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (R : Type u) [CommRing R] (m₀ : ℕ)
    (q : X ⟶ projectiveSpace R m₀) (k : ℤ) :
    LineBundleClass.IsRatCompatible κ
      (LineBundleClass.pullback q (LineBundleClass.mk (projectiveSpaceTwistingOne R m₀))) k := by
  let b := Pi.basisFun R (Fin (m₀ + 1)); let e := projSymmetricAlgebraIsoProjectiveSpace b
  let f : Fin (m₀ + 1) → SymmetricAlgebra R (Fin (m₀ + 1) → R) :=
    fun i ↦ SymmetricAlgebra.ι R (Fin (m₀ + 1) → R) (b i)
  have hf : ∀ i, f i ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m₀ + 1) → R) 1 :=
    fun i ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _
  have hcover : ⨆ i, Proj.basicOpen _ (f i) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (m₀ + 1) → R) b <|
      eq_top_iff.mpr fun _ _ ↦ b.span_eq ▸ Submodule.mem_top
  rw [show projectiveSpaceTwistingOne R m₀ = (InvertibleSheaf.pullback e.inv).obj
      ⟨Proj.twistingSheaf _ 1, inferInstance⟩ from rfl,
    ← LineBundleClass.pullback_mk e.inv, LineBundleClass.pullback_comp]
  exact isRatCompatible_pullback_twistingSheaf_one κ f hf hcover (q ≫ e.inv) k

/-- On `projectiveSpace κ m₀`, `[𝒪(1)]` is rationally compatible in every dimension `k : ℤ`. -/
theorem isRatCompatible_projectiveSpaceTwistingOne (κ : Type u) [Field κ] (m₀ : ℕ) (k : ℤ) :
    have : IsNoetherian (projectiveSpace κ m₀) :=
      isNoetherian_of_finiteType (projectiveSpace κ m₀ ↘ Spec (.of κ))
    LineBundleClass.IsRatCompatible κ (LineBundleClass.mk (projectiveSpaceTwistingOne κ m₀)) k := by
  intro _
  simpa only [LineBundleClass.pullback_id] using
    isRatCompatible_pullback_projectiveSpaceTwistingOne κ κ m₀ (𝟙 (projectiveSpace κ m₀)) k

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Rational compatibility for pullbacks of twisting sheaves on `coordProjectiveSpace R ι`.** -/
theorem isRatCompatible_pullback_coordProjectiveSpace_twistingSheaf (κ : Type u) [Field κ]
    {X : Scheme.{u}} [IsNoetherian X] [X.Over (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (R : Type u) [CommRing R] (ι : Type u)
    (q : X ⟶ coordProjectiveSpace R ι) (n m : ℤ) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule ι R
    have hinv : TauCeti.SheafOfModules.IsInvertible (R := (coordProjectiveSpace R ι).ringCatSheaf)
        (Proj.twistingSheaf 𝒜 n) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : ι ↦ MvPolynomial.X i) (X_mem_homogeneousSubmodule_one R ι)
        (iSup_coordBasicOpen R ι) n
    LineBundleClass.IsRatCompatible κ
      (LineBundleClass.pullback q (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 n, hinv⟩)) m := by
  intro 𝒜 hinv
  exact isRatCompatible_pullback_twistingSheaf κ (fun i : ι ↦ (MvPolynomial.X i : MvPolynomial ι R))
    (X_mem_homogeneousSubmodule_one R ι) (iSup_coordBasicOpen R ι) q n m

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- On `coordProjectiveSpace κ ι` with `[Finite ι]`, every `[𝒪(n)]` is rationally compatible in
every dimension `m : ℤ`. -/
theorem isRatCompatible_coordProjectiveSpace_twistingSheaf (κ : Type u) [Field κ] (ι : Type u)
    [Finite ι] (n m : ℤ) :
    have : IsProper (coordProjectiveSpace κ ι ↘ Spec (.of κ)) := by
      rw [over_coordProjectiveSpace]; infer_instance
    have : IsNoetherian (coordProjectiveSpace κ ι) :=
      isNoetherian_of_finiteType (coordProjectiveSpace κ ι ↘ Spec (.of κ))
    let 𝒜 := MvPolynomial.homogeneousSubmodule ι κ
    have hinv : TauCeti.SheafOfModules.IsInvertible (R := (coordProjectiveSpace κ ι).ringCatSheaf)
        (Proj.twistingSheaf 𝒜 n) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : ι ↦ MvPolynomial.X i) (X_mem_homogeneousSubmodule_one κ ι)
        (iSup_coordBasicOpen κ ι) n
    LineBundleClass.IsRatCompatible κ
      (LineBundleClass.mk (X := coordProjectiveSpace κ ι) ⟨Proj.twistingSheaf 𝒜 n, hinv⟩) m := by
  intro hprp hnoeth 𝒜 hinv
  have : IsProper (coordProjectiveSpace κ ι ↘ Spec (.of κ)) := hprp
  have : IsNoetherian (coordProjectiveSpace κ ι) := hnoeth
  have : LocallyOfFiniteType (coordProjectiveSpace κ ι ↘ Spec (.of κ)) := inferInstance
  have h := isRatCompatible_pullback_coordProjectiveSpace_twistingSheaf κ κ ι
    (𝟙 (coordProjectiveSpace κ ι)) n m
  dsimp only at h; simpa only [LineBundleClass.pullback_id] using h

/-- **Rational compatibility for pullbacks of `ProjectiveLine.twistingLineBundleClass`.** -/
theorem isRatCompatible_pullback_projectiveLine_twistingLineBundleClass (κ R : Type u)
    [Field κ] [Field R] {X : Scheme.{u}} [IsNoetherian X] [X.Over (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (q : X ⟶ projectiveLine R) (n m : ℤ) :
    LineBundleClass.IsRatCompatible κ
      (LineBundleClass.pullback q
        (IntersectionTheory.ProjectiveLine.twistingLineBundleClass R n)) m := by
  rw [IntersectionTheory.ProjectiveLine.twistingLineBundleClass_def]
  exact isRatCompatible_pullback_twistingSheaf κ (projectiveLine.coord R)
    (projectiveLine.coord_mem R) (projectiveLine.iSup_basicOpen_coord_eq_top R) q n m

/-- On `projectiveLine κ`, `ProjectiveLine.twistingLineBundleClass κ n` is rationally compatible in
every dimension `m : ℤ`. -/
theorem isRatCompatible_projectiveLine_twistingLineBundleClass (κ : Type u) [Field κ]
    (n m : ℤ) :
    have : IsNoetherian (projectiveLine κ) :=
      isNoetherian_of_finiteType (projectiveLine κ ↘ Spec (.of κ))
    LineBundleClass.IsRatCompatible κ
      (IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ n) m := by
  intro _
  simpa only [LineBundleClass.pullback_id] using
    isRatCompatible_pullback_projectiveLine_twistingLineBundleClass κ κ (𝟙 (projectiveLine κ)) n m

/-- **Every globally generated invertible sheaf is rationally compatible in every dimension `k`
(Fulton Thm. 2.4).** -/
theorem isRatCompatible_of_isGeneratingSectionFamily (κ : Type u) [Field κ] {X : Scheme.{u}}
    [IsNoetherian X] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] {m₀ : ℕ} (L : InvertibleSheaf X)
    (s : Fin (m₀ + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (k : ℤ) :
    LineBundleClass.IsRatCompatible κ (LineBundleClass.mk L) k := by
  have heq : LineBundleClass.mk L = LineBundleClass.pullback (L.toProjectiveSpace R s hs)
      (LineBundleClass.mk (projectiveSpaceTwistingOne R m₀)) := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
      (L.pullbackTwistingIsoOfToProjectiveSpace R s hs).symm⟩
  rw [heq]
  exact isRatCompatible_pullback_projectiveSpaceTwistingOne κ R m₀ (L.toProjectiveSpace R s hs) k

end RatCompatibilityDescent

/-! ### 3. Non-Degenerate Witnesses on `ℙ¹_κ` -/

section Witnesses

/-- **Non-degenerate Chern-compatibility witness on `ℙ¹_κ`.**
Over any field `κ`:
1. `𝒪_{ℙ¹_κ}(1)` is rationally compatible in both dimensions `1` and `0`.
2. `c₁(𝒪(1)) ∩ [ℙ¹_κ] ≠ 0` in `CH_0(ℙ¹_κ)`, with `chowDegree = 1`, and its rationalization has
   `rationalChowDegree = 1` (hence is nonzero in `CH_0(ℙ¹_κ)_ℚ`).
3. Proper projection compatibility holds along `π := projectiveLine κ ↘ Spec (.of κ)`:
   for any `a : LineBundleClass (Spec (.of κ))`, `π_*(c₁(π^* a) ∩ [ℙ¹_κ]) = c₁(a) ∩ π_*[ℙ¹_κ]`,
   and `π_*(c₁(𝒪(1)) ∩ [ℙ¹_κ]) ≠ 0` in `CH_0(Spec κ)` with `equivIntOfUnique` equal to `1`. -/
theorem projectiveLine_chernOneCap_witness (κ : Type u) [Field κ] :
    have : IsNoetherian (projectiveLine κ) :=
      isNoetherian_of_finiteType (projectiveLine κ ↘ Spec (.of κ))
    have hdim1 : topologicalKrullDim (projectiveLine κ) = (1 : ℕ) := by
      simpa using Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ) (X := projectiveLine κ)
    let cP1 : cyclesOfDimension (projectiveLine κ) 1 :=
      ⟨AlgebraicCycle.fundamentalCycle (projectiveLine κ),
        TauCeti.AlgebraicGeometry.Chow.fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩
    let O1 := IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1
    let π := projectiveLine κ ↘ Spec (.of κ)
    have _ : π.IsOver (Spec (.of κ)) := isOver_structureMorphism κ (projectiveLine κ)
    LineBundleClass.IsRatCompatible κ O1 1 ∧
      LineBundleClass.IsRatCompatible κ O1 0 ∧
      LineBundleClass.chernOneCap (isRatCompatible_projectiveLine_twistingLineBundleClass κ 1 1)
        (cycleClass cP1) ≠ 0 ∧
      chowDegree κ (projectiveLine κ)
        (LineBundleClass.chernOneCap (isRatCompatible_projectiveLine_twistingLineBundleClass κ 1 1)
          (cycleClass cP1)) = 1 ∧
      rationalChowDegree κ (projectiveLine κ)
        (rationalChernOneCap (isRatCompatible_projectiveLine_twistingLineBundleClass κ 1 1)
          (1 ⊗ₜ[ℤ] cycleClass cP1)) = 1 ∧
      ChowGroup.equivIntOfUnique (Spec (.of κ))
        (properPushforward κ π (LineBundleClass.chernOneCap
          (isRatCompatible_projectiveLine_twistingLineBundleClass κ 1 1) (cycleClass cP1))) = 1 ∧
      (∀ a : LineBundleClass (Spec (.of κ)),
        ∃ (ha : LineBundleClass.IsRatCompatible κ a 1)
          (hπa : LineBundleClass.IsRatCompatible κ (LineBundleClass.pullback π a) 1),
          properPushforward κ π (LineBundleClass.chernOneCap hπa (cycleClass cP1)) =
            LineBundleClass.chernOneCap ha (properPushforward κ π (cycleClass cP1))) := by
  intro _ hdim1 cP1 O1 π hπover
  have h1 := isRatCompatible_projectiveLine_twistingLineBundleClass κ 1 1
  have h0 := isRatCompatible_projectiveLine_twistingLineBundleClass κ 1 0
  have hdeg_curve : chowDegree κ (projectiveLine κ)
      (LineBundleClass.chernOneCap h1 (cycleClass cP1)) = 1 := by
    rw [chowDegree_eq_curveDegree κ (projectiveLine κ)
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ))]
    exact_mod_cast
      IntersectionTheory.ProjectiveLine.curveDegree_chernOneCap_twistingLineBundleClass κ 1
  have hcap_ne : LineBundleClass.chernOneCap h1 (cycleClass cP1) ≠ 0 := fun hzero ↦ by
    rw [hzero, map_zero] at hdeg_curve; exact zero_ne_one hdeg_curve
  have hrdeg : rationalChowDegree κ (projectiveLine κ)
      (rationalChernOneCap h1 (1 ⊗ₜ[ℤ] cycleClass cP1)) = 1 := by
    rw [rationalChernOneCap_tmul, rationalChowDegree_tmul, hdeg_curve, Int.cast_one, one_mul]
  have hpdeg : ChowGroup.equivIntOfUnique (Spec (.of κ))
      (properPushforward κ π (LineBundleClass.chernOneCap h1 (cycleClass cP1))) = 1 := by
    have := isOver_structureMorphism κ (projectiveLine κ)
    simpa [chowDegree_def, LinearMap.comp_apply] using hdeg_curve
  refine ⟨h1, h0, hcap_ne, hdeg_curve, hrdeg, hpdeg, fun a ↦ ?_⟩
  have hdimSpec : topologicalKrullDim (Spec (.of κ)) = (0 : ℕ) := by
    change topologicalKrullDim (PrimeSpectrum κ) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  have ha : LineBundleClass.IsRatCompatible κ a 1 := fun α hα ↦ by
    have hbot : RatEquiv (Spec (.of κ)) 1 = ⊥ :=
      ratEquiv_eq_bot_of_pointsOfDimension_eq_empty (Spec (.of κ))
        (pointsOfDimension_eq_empty_of_topologicalKrullDim_lt (Z := Spec (.of κ)) (n := 2) (by
          rw [hdimSpec]; decide))
    rw [hbot, AddSubgroup.mem_bot] at hα; rw [AddMonoidHom.mem_ker, hα, map_zero]
  have hπa : LineBundleClass.IsRatCompatible κ (LineBundleClass.pullback π a) 1 :=
    LineBundleClass.isRatCompatible_top κ hdim1 (LineBundleClass.pullback π a)
  exact ⟨ha, hπa, properPushforward_chernOneCap κ π ha hπa (cycleClass cP1)⟩

end Witnesses

end AlgebraicGeometry.Chow

end
