module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FinitePushforward
public import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierIntersection
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Cartier Divisor Projection Formulas and Curve Degree Agreement

Following Fulton's *Intersection Theory* (§2.3), this module proves the cycle-level and Chow-level
projection formulas for `LineBundleClass.intersectCycle` and `LineBundleClass.chernOneCap` along
finite morphisms and closed immersions over `Spec (.of κ)`, together with exact agreement between
the zero-cycle Chow degree `ChowGroup.curveDegree` of `c₁(ι^* a) ∩ [C]` and the
Euler-characteristic curve intersection number `LineBundleClass.intersectionNumber κ ι a`.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.finitePushforward_intersectCycle`
* `TauCeti.AlgebraicGeometry.LineBundleClass.finitePushforward_chernOneCap`
* `TauCeti.AlgebraicGeometry.LineBundleClass.pushforward_intersectCycle`
* `TauCeti.AlgebraicGeometry.LineBundleClass.pushforward_chernOneCap`
* `TauCeti.AlgebraicGeometry.LineBundleClass.curveDegree_chernOneCap_fundamentalCycle`
* `TauCeti.AlgebraicGeometry.LineBundleClass.finitePushforward_chernOneCap_and_degree`
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

/-! ### 4. Projection Formulas and Curve Degree Agreement -/

section ProjectionHelpers

private noncomputable abbrev closureSubscheme (X : Scheme.{u}) (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩

private lemma residueDegree_genericPoint_eq_finrank_functionField
    {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V] (g : W ⟶ V) [IsDominant g] :
    let _ : Algebra V.functionField W.functionField := g.functionFieldMap.hom.toAlgebra
    g.residueDegree (genericPoint W) = Module.finrank V.functionField W.functionField := by
  let _ : Algebra V.functionField W.functionField := g.functionFieldMap.hom.toAlgebra
  have hgen : g (genericPoint W) = genericPoint V := g.genericPoint_eq_of_isDominant
  let eW := RingEquiv.ofBijective (W.residue (genericPoint W)).hom
    ⟨RingHom.injective (W.residue (genericPoint W)).hom, W.residue_surjective (genericPoint W)⟩
  let eV := (RingEquiv.ofBijective (V.residue (genericPoint V)).hom
    ⟨RingHom.injective (V.residue (genericPoint V)).hom,
      V.residue_surjective (genericPoint V)⟩).trans
    (V.residueFieldCongr hgen.symm).commRingCatIsoToRingEquiv
  let _ := (g.residueFieldMap (genericPoint W)).hom.toAlgebra
  rw [Scheme.Hom.residueDegree]
  refine (Algebra.finrank_eq_of_equiv_equiv eV eW ?_).symm
  ext fv
  obtain ⟨U, hU, hηU, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (genericPoint V))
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
    [IsNoetherian V] (D : Scheme.CartierDivisor V) {U : V.Opens} {y : V} (hyU : y ∈ U) [Nonempty U]
    (r : V.functionFieldˣ)
    (hrU : Scheme.rationalUnitClass V U (Additive.ofMul r) = (D |_ U)) :
    SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor D) y =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div r y := by
  by_cases hy1 : coheight y = 1
  · let y1 : CodimensionOnePoint V := ⟨y, hy1⟩
    change SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor D) y1 = _
    rw [SchemeWeilDivisor.toAlgebraicCycle_apply]
    change WeilDivisor.coeff (Scheme.CartierDivisor.toWeilDivisor D) y1 = _
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord D y1 hyU r hrU,
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
  · rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hy1,
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
      Scheme.ord_eq_zero_of_coheight_neq_one hy1]

private lemma map_toWeilDivisor_pullback_eq_smul (κ : Type u) [Field κ]
    {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V] [IsNoetherian W] [IsNoetherian V]
    [Scheme.Over W (Spec (.of κ))] [Scheme.Over V (Spec (.of κ))]
    [LocallyOfFiniteType (W ↘ Spec (.of κ))] [LocallyOfFiniteType (V ↘ Spec (.of κ))]
    (g : W ⟶ V) [g.IsOver (Spec (.of κ))] [IsFinite g] [Surjective g]
    (D : Scheme.CartierDivisor V) :
    AlgebraicCycle.map g height height
        (SchemeWeilDivisor.toAlgebraicCycle
          (Scheme.CartierDivisor.toWeilDivisor (Scheme.CartierDivisor.pullback g D))) =
      g.residueDegree (genericPoint W) •
        SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor D) := by
  let _ : Algebra V.functionField W.functionField := g.functionFieldMap.hom.toAlgebra
  have : FiniteDimensional V.functionField W.functionField := g.finiteDimensional_functionField
  ext y
  obtain ⟨r, hr⟩ := D.exists_isLocalEquationAt y
  obtain ⟨U, hyU, hrU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hr
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have : Nonempty (g ⁻¹ᵁ U) := g.nonempty_preimage_of_isDominant U
  let rW : W.functionFieldˣ := Units.map g.functionFieldMap.hom.toMonoidHom r
  have hrW := Scheme.CartierDivisor.pullback_restrict_rationalUnitClass g hrU
  have hnorm : g.functionFieldNorm rW = r ^ Module.finrank V.functionField W.functionField := by
    apply Units.ext; rw [g.coe_functionFieldNorm, Units.val_pow_eq_pow_val]
    exact Algebra.norm_algebraMap (r : V.functionField)
  have hcongr : (∑ᶠ x ∈ g ⁻¹' {y},
      SchemeWeilDivisor.toAlgebraicCycle
        (Scheme.CartierDivisor.toWeilDivisor (Scheme.CartierDivisor.pullback g D)) x *
        (g.residueDegree x : ℤ)) =
      ∑ᶠ x ∈ g ⁻¹' {y},
        TauCeti.AlgebraicGeometry.AlgebraicCycle.div rW x * (g.residueDegree x : ℤ) :=
    finsum_mem_congr rfl fun x hx ↦ by
      have hxU : x ∈ g ⁻¹ᵁ U := by change g x ∈ U; rw [hx]; exact hyU
      rw [toAlgebraicCycle_toWeilDivisor_eq_div_of_local _ hxU rW hrW]
  rw [AlgebraicCycle.map_height_apply κ, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    toAlgebraicCycle_toWeilDivisor_eq_div_of_local D hyU r hrU,
    residueDegree_genericPoint_eq_finrank_functionField g, hcongr,
    ← AlgebraicCycle.map_height_apply κ, g.map_height_div_eq_div_functionFieldNorm κ rW, hnorm]
  have hdiv_pow (m : ℕ) : TauCeti.AlgebraicGeometry.AlgebraicCycle.div (r ^ m) =
      m • TauCeti.AlgebraicGeometry.AlgebraicCycle.div r := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_mul, ih, succ_nsmul]
  rw [hdiv_pow, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply]

private lemma finitePushforward_intersectCycle_primeCycle (κ : Type u) [Field κ]
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsFinite f]
    (a : LineBundleClass Y) {k : ℤ} {x : X} (hx : x ∈ pointsOfDimension X k) :
    ChowGroup.finitePushforward κ f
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
  have hy : f x ∈ pointsOfDimension Y k := by
    rwa [mem_pointsOfDimension, height_apply_eq_height_of_residueDegree_ne_zero κ f
      ((f.residueDegree_ne_zero_iff x).mpr (f.finite_residueField x)), ← mem_pointsOfDimension]
  have hgenX : genericPoint WX.subscheme ∈ pointsOfDimension WX.subscheme k := by
    rwa [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height iX, hηX,
      ← mem_pointsOfDimension]
  have hgenY : genericPoint VY.subscheme ∈ pointsOfDimension VY.subscheme k := by
    rwa [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height iY, hηY,
      ← mem_pointsOfDimension]
  have hrange : Set.range (iX ≫ f) = closure {f x} := by
    refine subset_antisymm ?_ ((iX ≫ f).isClosedMap.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨genericPoint WX.subscheme, by simp [hηX]⟩))
    rintro _ ⟨w, rfl⟩; rw [Scheme.Hom.comp_apply]
    have hs := (genericPoint_specializes w).map (iX ≫ f).continuous
    rw [Scheme.Hom.comp_apply, hηX] at hs
    exact hs.mem_closed isClosed_closure (subset_closure rfl)
  have hker : iY.ker ≤ (iX ≫ f).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (iX ≫ f) hrange.subset
  let g : WX.subscheme ⟶ VY.subscheme := IsClosedImmersion.lift iY (iX ≫ f) hker
  have hg_fac : g ≫ iY = iX ≫ f := IsClosedImmersion.lift_fac iY (iX ≫ f) hker
  have : g.IsOver (Spec (.of κ)) := ⟨by
    change g ≫ (iY ≫ (Y ↘ Spec (.of κ))) = iX ≫ (X ↘ Spec (.of κ))
    rw [← Category.assoc, hg_fac, Category.assoc, comp_over]⟩
  have : IsFinite g := by
    have : IsFinite (g ≫ iY) := hg_fac.symm ▸ inferInstance; exact IsFinite.of_comp g iY
  have : Surjective g := ⟨fun v ↦ by
    have hv : iY v ∈ Set.range iY := ⟨v, rfl⟩
    rw [VY.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
      ← hrange] at hv
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, iY.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hg_fac, hw])⟩⟩
  obtain ⟨DY, hDY⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback iY a)
  let DX := Scheme.CartierDivisor.pullback g DY
  have hDX : DX.toLineBundleClass = LineBundleClass.pullback iX (LineBundleClass.pullback f a) := by
    rw [← Scheme.CartierDivisor.toLineBundleClass_pullback, hDY, LineBundleClass.pullback_comp,
      hg_fac, ← LineBundleClass.pullback_comp]
  have hdeg_eq : g.residueDegree (genericPoint WX.subscheme) = f.residueDegree x := by
    have hc12 : (g ≫ iY).residueDegree (genericPoint WX.subscheme) =
        (iX ≫ f).residueDegree (genericPoint WX.subscheme) := by rw [hg_fac]
    rwa [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks iY,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks iX, hηX, one_mul, mul_one] at hc12
  have hmap_prime : cyclesMap κ f ⟨AlgebraicCycle.primeCycle x,
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩ =
      f.residueDegree x • ⟨AlgebraicCycle.primeCycle (f x),
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hy⟩ := by
    apply Subtype.ext
    rw [coe_cyclesMap, AlgebraicCycle.map_primeCycle,
      AlgebraicCycle.mapCoeff_height_eq_residueDegree κ f x, AddSubgroup.coe_nsmul]
    ext z; simp [Function.locallyFinsuppWithin.coe_nsmul]
  rw [LineBundleClass.intersectCycle_primeCycle κ _ hx, hmap_prime, map_nsmul,
    LineBundleClass.intersectCycle_primeCycle κ a hy,
    LineBundleClass.intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ iX _ hgenX DX hDX,
    LineBundleClass.intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ iY a hgenY DY hDY,
    ← ChowGroup.finitePushforward_eq_pushforward κ iX,
    ← ChowGroup.finitePushforward_eq_pushforward κ iY,
    ← AddMonoidHom.comp_apply, ← ChowGroup.finitePushforward_comp κ iX f]
  have hpf_congr : ∀ (h₁ h₂ : WX.subscheme ⟶ Y) [h₁.IsOver (Spec (.of κ))]
      [h₂.IsOver (Spec (.of κ))] [IsFinite h₁] [IsFinite h₂], h₁ = h₂ →
      ChowGroup.finitePushforward κ h₁ (n := k - 1) =
        ChowGroup.finitePushforward κ h₂ (n := k - 1) := by rintro _ _ _ _ _ _ rfl; rfl
  rw [hpf_congr (iX ≫ f) (g ≫ iY) hg_fac.symm, ChowGroup.finitePushforward_comp κ g iY,
    AddMonoidHom.comp_apply, ChowGroup.finitePushforward_cycleClass, ← map_nsmul, ← map_nsmul]
  congr 2; apply Subtype.ext
  rw [coe_cyclesMap, AddSubgroup.coe_nsmul, ← hdeg_eq]
  exact map_toWeilDivisor_pullback_eq_smul κ g DY

end ProjectionHelpers

namespace TauCeti.AlgebraicGeometry.LineBundleClass

section ProjectionAndCurveDegree

variable (κ : Type u) [Field κ]

/-- **Cycle-level projection formula along finite morphisms.** Let `f : X ⟶ Y` be a finite morphism
of Noetherian schemes locally of finite type over `Spec (.of κ)`. For every `a : LineBundleClass Y`,
`k : ℤ`, and `α : cyclesOfDimension X k`,
`f_*(c₁(f^* a) ∩_cyc α) = c₁(a) ∩_cyc (f_* α)` in `ChowGroup Y (k - 1)`. -/
theorem finitePushforward_intersectCycle {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsFinite f]
    (a : LineBundleClass Y) (k : ℤ) (α : cyclesOfDimension X k) :
    ChowGroup.finitePushforward κ f (intersectCycle κ (pullback f a) k α) =
      intersectCycle κ a k (cyclesMap κ f α) := by
  obtain ⟨S, hS, hα⟩ := exists_finset_eq_sum_primeCycle α
  conv_lhs => rw [hα]
  conv_rhs => rw [hα]
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg ((α : AlgebraicCycle X ℤ) x.1 • ·)
    (finitePushforward_intersectCycle_primeCycle κ f a (hS x.1 x.2))

/-- **Chow-level projection formula along finite morphisms.** -/
theorem finitePushforward_chernOneCap {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsFinite f]
    {a : LineBundleClass Y} {k : ℤ} (ha : IsRatCompatible κ a k)
    (hfa : IsRatCompatible κ (pullback f a) k) (β : ChowGroup X k) :
    ChowGroup.finitePushforward κ f (chernOneCap hfa β) =
      chernOneCap ha (ChowGroup.finitePushforward κ f β) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective β
  rw [chernOneCap_cycleClass, ChowGroup.finitePushforward_cycleClass, chernOneCap_cycleClass]
  exact finitePushforward_intersectCycle κ f a k α

/-- **Cycle-level projection formula along closed immersions.** -/
theorem pushforward_intersectCycle {Z Y : Scheme.{u}} [IsNoetherian Z] [IsNoetherian Y]
    [Scheme.Over Z (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
    [LocallyOfFiniteType (Z ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
    (i : Z ⟶ Y) [i.IsOver (Spec (.of κ))] [IsClosedImmersion i]
    (a : LineBundleClass Y) (k : ℤ) (α : cyclesOfDimension Z k) :
    ChowGroup.pushforward i (intersectCycle κ (pullback i a) k α) =
      intersectCycle κ a k (cyclesPushforward i α) := by
  rw [← ChowGroup.finitePushforward_eq_pushforward κ i, ← cyclesMap_eq_cyclesPushforward κ i]
  exact finitePushforward_intersectCycle κ i a k α

/-- **Chow-level projection formula along closed immersions.** -/
theorem pushforward_chernOneCap {Z Y : Scheme.{u}} [IsNoetherian Z] [IsNoetherian Y]
    [Scheme.Over Z (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
    [LocallyOfFiniteType (Z ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
    (i : Z ⟶ Y) [i.IsOver (Spec (.of κ))] [IsClosedImmersion i]
    {a : LineBundleClass Y} {k : ℤ} (ha : IsRatCompatible κ a k)
    (hia : IsRatCompatible κ (pullback i a) k) (β : ChowGroup Z k) :
    ChowGroup.pushforward i (chernOneCap hia β) =
      chernOneCap ha (ChowGroup.pushforward i β) := by
  rw [← ChowGroup.finitePushforward_eq_pushforward κ i,
    ← ChowGroup.finitePushforward_eq_pushforward κ i]
  exact finitePushforward_chernOneCap κ i ha hia β

/-- **Agreement with Euler-characteristic curve intersection numbers.** Let `C` be a proper
Noetherian integral curve over `Spec (.of κ)` with DVR codimension-one stalks and finite-dimensional
`H¹(C, 𝒪_C)`, and let `ι : C ⟶ X₀` be any morphism. Applying `ChowGroup.curveDegree` to
`c₁(ι^* a) ∩ [C] ∈ CH_0(C)` recovers `LineBundleClass.intersectionNumber κ ι a`. -/
theorem curveDegree_chernOneCap_fundamentalCycle {C X₀ : Scheme.{u}}
    [IsNoetherian C] [IsIntegral C] [Scheme.Over C (Spec (.of κ))] [IsProper (C ↘ Spec (.of κ))]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    [FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1)]
    (hdim : topologicalKrullDim C = 1) (ι : C ⟶ X₀) (a : LineBundleClass X₀) :
    have hdim1 : topologicalKrullDim C = (1 : ℕ) := by simpa using hdim
    ChowGroup.curveDegree κ C hdim
        (chernOneCap (isRatCompatible_top κ hdim1 (pullback ι a))
          (cycleClass ⟨AlgebraicCycle.fundamentalCycle C,
            fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩)) =
      intersectionNumber κ ι a := by
  intro hdim1; classical
  have hcoht : ∀ y : C, coheight y ≤ 1 := fun y ↦ by
    have h := TauCeti.coheight_le_topologicalKrullDim y; rw [hdim] at h; exact_mod_cast h
  obtain ⟨DC, hDC⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective (pullback ι a)
  have hη : genericPoint C ∈ pointsOfDimension C 1 := by
    simpa using (mem_pointsOfDimension_iff_eq_genericPoint κ hdim1).mpr rfl
  have hsub : AlgebraicCycle.ofIntegralSubscheme (𝟙 C) ∈ cyclesOfDimension C 1 := by
    rwa [AlgebraicCycle.ofIntegralSubscheme_eq_primeCycle,
      AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff]
  have hrep : intersectIntegralSubscheme κ (𝟙 C) (pullback ι a) 1 =
      cycleClass (⟨SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor DC),
        toAlgebraicCycle_mem_cyclesOfDimension κ (𝟙 C) hη _⟩ : cyclesOfDimension C 0) := by
    simpa [ChowGroup.pushforward_id] using
      intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ (𝟙 C) (pullback ι a) hη DC
        (by simpa using hDC)
  have hcap : chernOneCap (isRatCompatible_top κ hdim1 (pullback ι a))
      (cycleClass ⟨AlgebraicCycle.fundamentalCycle C,
        fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩) =
      cycleClass (⟨SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor DC),
        toAlgebraicCycle_mem_cyclesOfDimension κ (𝟙 C) hη _⟩ : cyclesOfDimension C 0) := by
    rw [chernOneCap_cycleClass, show (⟨AlgebraicCycle.fundamentalCycle C,
          fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩ : cyclesOfDimension C 1) =
        ⟨AlgebraicCycle.ofIntegralSubscheme (𝟙 C), hsub⟩ from
        Subtype.ext ((AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral C).trans
          (AlgebraicCycle.ofIntegralSubscheme_eq_primeCycle (𝟙 C)).symm)]
    exact (intersectCycle_ofIntegralSubscheme κ (𝟙 C) (pullback ι a) hη hsub).trans hrep
  rw [hcap, ChowGroup.curveDegree_cycleClass, intersectionNumber_def, ← hDC,
    Scheme.CartierDivisor.eulerDegree_toLineBundleClass hcoht,
    Scheme.CartierDivisor.relativeDegree_apply, cyclesDegree_apply,
    SchemeWeilDivisor.relativeDegree_apply]
  set D := Scheme.CartierDivisor.toWeilDivisor DC
  have hsupp : (Function.support fun x : C ↦
      (C ↘ Spec (.of κ)).residueDegree x • SchemeWeilDivisor.toAlgebraicCycle D x) ⊆
      D.support.image Subtype.val := fun x hx ↦ by
    rw [Function.mem_support] at hx
    have hDx : SchemeWeilDivisor.toAlgebraicCycle D x ≠ 0 := fun h0 ↦ hx (by rw [h0, smul_zero])
    have hx1 : coheight x = 1 := by
      by_contra hne; exact hDx (SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one D x hne)
    rw [SchemeWeilDivisor.toAlgebraicCycle_apply D ⟨x, hx1⟩] at hDx
    exact Finset.mem_image.mpr ⟨⟨x, hx1⟩, Finsupp.mem_support_iff.mpr hDx, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h), Finsupp.sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [SchemeWeilDivisor.toAlgebraicCycle_apply D y, nsmul_eq_mul, mul_comm]

/-- **Pushed-forward curve degree agreement along finite morphisms.** When `ι : C ⟶ X` is finite
over `Spec (.of κ)`, `finitePushforward κ ι (c₁(ι^* a) ∩ [C]) = c₁(a) ∩_cyc (ι_* [C])` in
`ChowGroup X 0`, and any zero-cycle `α₀` representing `c₁(ι^* a) ∩ [C]` on `C` pushes forward to a
representative of `c₁(a) ∩_cyc (ι_* [C])` of degree `intersectionNumber κ ι a`. -/
theorem finitePushforward_chernOneCap_and_degree {C X : Scheme.{u}}
    [IsNoetherian C] [IsNoetherian X] [IsIntegral C]
    [Scheme.Over C (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))]
    [IsProper (C ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    [FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1)]
    (hdim : topologicalKrullDim C = 1) (ι : C ⟶ X) [ι.IsOver (Spec (.of κ))] [IsFinite ι]
    (a : LineBundleClass X) :
    have hdim1 : topologicalKrullDim C = (1 : ℕ) := by simpa using hdim
    let cC : cyclesOfDimension C 1 :=
      ⟨AlgebraicCycle.fundamentalCycle C, fundamentalCycle_mem_cyclesOfDimension κ hdim1⟩
    ChowGroup.finitePushforward κ ι
        (chernOneCap (isRatCompatible_top κ hdim1 (pullback ι a)) (cycleClass cC)) =
      intersectCycle κ a 1 (cyclesMap κ ι cC) ∧
      ∃ α₀ : cyclesOfDimension C 0,
        cycleClass α₀ = chernOneCap (isRatCompatible_top κ hdim1 (pullback ι a)) (cycleClass cC) ∧
        cycleClass (cyclesMap κ ι α₀) = intersectCycle κ a 1 (cyclesMap κ ι cC) ∧
        cyclesDegree κ X (cyclesMap κ ι α₀) = intersectionNumber κ ι a := by
  intro hdim1 cC
  have hproj : ChowGroup.finitePushforward κ ι
      (chernOneCap (isRatCompatible_top κ hdim1 (pullback ι a)) (cycleClass cC)) =
      intersectCycle κ a 1 (cyclesMap κ ι cC) := by
    rw [chernOneCap_cycleClass]; exact finitePushforward_intersectCycle κ ι a 1 cC
  obtain ⟨α₀, hα₀⟩ := cycleClass_surjective
    (chernOneCap (isRatCompatible_top κ hdim1 (pullback ι a)) (cycleClass cC))
  refine ⟨hproj, α₀, hα₀, ?_, ?_⟩
  · rw [← ChowGroup.finitePushforward_cycleClass κ ι α₀, hα₀, hproj]
  · rw [cyclesDegree_cyclesMap κ ι α₀, ← ChowGroup.curveDegree_cycleClass κ C hdim α₀, hα₀,
      curveDegree_chernOneCap_fundamentalCycle κ hdim ι a]

end ProjectionAndCurveDegree

end TauCeti.AlgebraicGeometry.LineBundleClass


end
