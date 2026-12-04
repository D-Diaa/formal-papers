module

public import PaperLib.AlgebraicGeometry.Picard.Basic
public import PaperLib.AlgebraicGeometry.Picard.Cech
public import PaperLib.AlgebraicGeometry.RegularLocus.Morphism
public import PaperLib.AlgebraicGeometry.WeilDivisor.RamifiedPullback
public import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

import PaperLib.AlgebraicGeometry.AffineSpace.HomotopyInvariance.CechPullback
import PaperLib.AlgebraicGeometry.AffineSpace.HomotopyInvariance.Cuspidal
import PaperLib.AlgebraicGeometry.AffineSpace.HomotopyInvariance.Global
import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Localization
import PaperLib.AlgebraicGeometry.Geometrically.ClosureReduction
import PaperLib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.Smooth.Regular

/-!
# Smooth Weil-Divisor Localization and Zariski Cocycle Descent

This module provides two foundational (under standard Lean axioms) descent tools for line bundles on
schemes:

1. **Smooth product Weil-divisor localization**:
   * `ramificationIdxAt_eq_one_of_smooth`: a smooth morphism has ramification index `1` at every
     point specialization-maximal in its fibre.
   * `lineBundleClass_eq_pullback_of_trivial_on_open_of_smooth`: on a smooth morphism `f : P ⟶ X`
     between regular Noetherian integral schemes whose fibres over codimension-`1` points outside
     a nonempty open `U ⊆ X` are integral, every line bundle trivial on `f⁻¹(U)` is a pullback
     from `X`.
   * `lineBundleClass_eq_pullback_of_trivial_on_open_prod` and
     `lineBundleClass_eq_one_of_trivial_on_open_and_section_prod`: specialization to products
     `X ×_K Y ⟶ X`.

2. **Zariski cocycle descent along `p_* 𝒪 = 𝒪`**:
   * `lineBundleClass_eq_pullback_of_local_trivial_and_isIso_app` and
     `lineBundleClass_eq_one_of_local_trivial_and_section`: if `p_* 𝒪_Y = 𝒪_T` on all opens of `T`
     and a line bundle on `Y` is trivial over `p⁻¹(V)` locally on `T`, it descends to `T`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace Order
open scoped TensorProduct
open TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-! ### 1. Smooth Product Weil Divisor Localization -/

section SmoothDivisorLocalization

/-- Along a smooth morphism `f : X ⟶ Y` with `X` locally Noetherian, every point `x : X`
specialization-maximal in its fibre `f ⁻¹' {f x}` has ramification index `1`. -/
theorem ramificationIdxAt_eq_one_of_smooth {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : X ⟶ Y) [Smooth f] {x : X} (hx : Maximal (fun z : X ↦ f z = f x) x) :
    f.ramificationIdxAt x = 1 := by
  let R₀ := Y.presheaf.stalk (f x)
  let S₀ := X.presheaf.stalk x
  let : Algebra R₀ S₀ := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap R₀ S₀) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Algebra.EssFiniteType R₀ S₀ := f.essFiniteType_stalkMap_toAlgebra x
  have : Algebra.FormallySmooth R₀ S₀ := by
    rw [← RingHom.formallySmooth_algebraMap, RingHom.algebraMap_toAlgebra]
    exact f.mem_smoothLocus.mp (by rw [f.smoothLocus_eq_top]; trivial)
  have : IsRegularLocalRing (IsLocalRing.ResidueField R₀ ⊗[R₀] S₀) :=
    TauCeti.IsRegularLocalRing.of_formallySmooth (R := IsLocalRing.ResidueField R₀)
  let I : Ideal S₀ := (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ S₀)
  have hI_eq : f.fiberMaximalIdeal x = I := f.fiberMaximalIdeal_def x
  let e : IsLocalRing.ResidueField R₀ ⊗[R₀] S₀ ≃ₐ[R₀] S₀ ⧸ I :=
    (Algebra.TensorProduct.comm R₀ _ S₀).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S₀
        (IsLocalRing.maximalIdeal R₀)).symm.restrictScalars R₀)
  have hdomI : IsDomain (S₀ ⧸ I) := e.toRingEquiv.isDomain_iff.mp inferInstance
  have : IsDomain (S₀ ⧸ f.fiberMaximalIdeal x) := hI_eq.symm ▸ hdomI
  have : IsArtinianRing (S₀ ⧸ f.fiberMaximalIdeal x) :=
    f.isArtinianRing_quotient_fiberMaximalIdeal hx
  have hbot_max : (⊥ : Ideal (S₀ ⧸ f.fiberMaximalIdeal x)).IsMaximal :=
    Ring.krullDimLE_zero_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp inferInstance) ⊥
      inferInstance
  have heq : f.fiberMaximalIdeal x = IsLocalRing.maximalIdeal S₀ := by
    refine le_antisymm (f.fiberMaximalIdeal_le_maximalIdeal x) fun a ha ↦ ?_
    by_contra ha_not
    let q : S₀ ⧸ f.fiberMaximalIdeal x := Ideal.Quotient.mk (f.fiberMaximalIdeal x) a
    have hq0 : q ≠ 0 := fun h0 ↦ ha_not ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hspan_top : Ideal.span {q} = ⊤ := by
      by_contra hne_top
      have hbot : (⊥ : Ideal (S₀ ⧸ f.fiberMaximalIdeal x)) = Ideal.span {q} :=
        hbot_max.eq_of_le hne_top bot_le
      exact hq0 (Ideal.mem_bot.mp (hbot.symm ▸ Ideal.subset_span (Set.mem_singleton q)))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
      (hspan_top.symm ▸ Submodule.mem_top : (1 : S₀ ⧸ f.fiberMaximalIdeal x) ∈ Ideal.span {q})
    obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hdiff : y₀ * a - 1 ∈ f.fiberMaximalIdeal x := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hy, sub_self]
    have hdiff_max : y₀ * a - 1 ∈ IsLocalRing.maximalIdeal S₀ :=
      f.fiberMaximalIdeal_le_maximalIdeal x hdiff
    have h1 : (1 : S₀) ∈ IsLocalRing.maximalIdeal S₀ := by
      have hmul : y₀ * a ∈ IsLocalRing.maximalIdeal S₀ := Ideal.mul_mem_left _ y₀ ha
      simpa using Ideal.sub_mem _ hmul hdiff_max
    exact (IsLocalRing.maximalIdeal.isMaximal S₀).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  rw [f.ramificationIdxAt_eq_toNat_length_fiberMaximalIdeal x, heq,
    Ideal.length_quotient_eq_one, ENat.toNat_one]

/-- A codimension-one point of an integral scheme `P` mapping to a codimension-one point of `X`
along a flat morphism `f : P ⟶ X` is specialization-maximal in its fibre `f ⁻¹' {f z}`. -/
lemma maximal_in_fiber_of_coheight_eq_one {P X : Scheme.{u}} [IsIntegral P] [IsIntegral X]
    (f : P ⟶ X) [Flat f] (z : CodimensionOnePoint P) (hfy : coheight (f z.1) = 1) :
    Maximal (fun w : P ↦ f w = f z.1) z.1 := by
  refine ⟨rfl, fun w hfw hle ↦ ?_⟩
  by_contra hnot
  have hlt : z.1 < w := lt_iff_le_not_ge.mpr ⟨hle, hnot⟩
  have hlt_top : coheight w < ⊤ :=
    (Order.coheight_anti hlt.le).trans_lt (by rw [z.2]; exact WithTop.coe_lt_top 1)
  have hcoh_lt : coheight w < coheight z.1 := Order.coheight_strictAnti hlt hlt_top
  rw [z.2] at hcoh_lt
  have hcoh_zero : coheight w = 0 := by
    cases h : coheight w with
    | top => rw [h] at hcoh_lt; exact absurd hcoh_lt (not_lt_of_ge le_top)
    | coe n =>
      rw [h] at hcoh_lt
      have hn : n < 1 := by exact_mod_cast hcoh_lt
      have hn0 : n = 0 := by omega
      simp [hn0]
  have hwmax : IsMax w := Order.coheight_eq_zero.mp hcoh_zero
  have hwgen : w = genericPoint P := by
    have hsp : genericPoint P ⤳ w := genericPoint_specializes w
    have hsp' : w ⤳ genericPoint P :=
      Scheme.le_iff_specializes.mp (hwmax (Scheme.le_iff_specializes.mpr hsp))
    exact (hsp'.antisymm hsp).eq
  have hfgen : f w = genericPoint X := by
    rw [hwgen]
    exact f.genericPoint_eq_of_isDominant
  rw [hfw] at hfgen
  rw [hfgen, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at hfy
  exact zero_ne_one hfy

/-- If a flat morphism `f : P ⟶ X` between integral schemes has integral fibre over a
codimension-one point `y : CodimensionOnePoint X`, then at most one codimension-one point of `P`
maps to `y`. -/
theorem codimOneFiber_subsingleton_of_isIntegral_fiber {P X : Scheme.{u}}
    [IsIntegral P] [IsIntegral X] (f : P ⟶ X) [Flat f] (y : CodimensionOnePoint X)
    [IsIntegral (f.fiber y.1)] {z₁ z₂ : CodimensionOnePoint P}
    (hz₁ : f z₁.1 = y.1) (hz₂ : f z₂.1 = y.1) : z₁ = z₂ := by
  have hmax₁ := maximal_in_fiber_of_coheight_eq_one f z₁ (hz₁.symm ▸ y.2)
  have hmax₂ := maximal_in_fiber_of_coheight_eq_one f z₂ (hz₂.symm ▸ y.2)
  let h := f.fiberHomeo y.1
  let g : P := (h (genericPoint (f.fiber y.1))).1
  have hg_mem : f g = y.1 := (h (genericPoint (f.fiber y.1))).2
  have hspec (z : CodimensionOnePoint P) (hz : f z.1 = y.1)
      (hmax : Maximal (fun w : P ↦ f w = f z.1) z.1) : z.1 = g := by
    have hgen : genericPoint (f.fiber y.1) ⤳ h.symm ⟨z.1, hz⟩ :=
      genericPoint_specializes _
    have hsub : h (genericPoint (f.fiber y.1)) ⤳ ⟨z.1, hz⟩ := by
      simpa using hgen.map h.continuous
    have hP : g ⤳ z.1 := hsub.map continuous_subtype_val
    have hle : z.1 ≤ g := Scheme.le_iff_specializes.mpr hP
    have hP' : z.1 ⤳ g := Scheme.le_iff_specializes.mp (hmax.2 (hg_mem.trans hz.symm) hle)
    exact (hP'.antisymm hP).eq
  exact Subtype.ext ((hspec z₁ hz₁ hmax₁).trans (hspec z₂ hz₂ hmax₂).symm)

/-- For a smooth morphism `f : P ⟶ X` between Noetherian integral schemes and a codimension-one
point `z` mapping to a codimension-one point `y = f z` with integral fibre `f.fiber y`, the
ramified pullback of `[y]` is `[z]`. -/
theorem ramifiedPullback_ofPoint_eq_of_smooth {P X : Scheme.{u}}
    [IsIntegral P] [IsIntegral X] [AlgebraicGeometry.IsNoetherian P]
    (f : P ⟶ X) [Smooth f] (z : CodimensionOnePoint P)
    (hfy : coheight (f z.1) = 1) [IsIntegral (f.fiber (f z.1))] :
    SchemeWeilDivisor.ramifiedPullback f (WeilDivisor.ofPoint ⟨f z.1, hfy⟩) =
      WeilDivisor.ofPoint z := by
  ext x
  by_cases hfx : coheight (f x.1) = 1
  · rw [SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_eq_one f _ hfx]
    by_cases heq : f x.1 = f z.1
    · have hxz : x = z :=
        codimOneFiber_subsingleton_of_isIntegral_fiber f ⟨f z.1, hfy⟩ heq rfl
      subst hxz
      have hmax := maximal_in_fiber_of_coheight_eq_one f x hfy
      rw [ramificationIdxAt_eq_one_of_smooth f hmax, Nat.cast_one, one_mul,
        WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self]
    · have hne_pt : (⟨f x.1, hfx⟩ : CodimensionOnePoint X) ≠ ⟨f z.1, hfy⟩ :=
        fun h ↦ heq (congrArg Subtype.val h)
      have hne_x : x ≠ z := fun h ↦ heq (congrArg (fun w : CodimensionOnePoint P ↦ f w.1) h)
      rw [WeilDivisor.coeff_ofPoint_of_ne hne_pt, mul_zero, WeilDivisor.coeff_ofPoint_of_ne hne_x]
  · rw [SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_ne_one f _ hfx]
    have hne_x : x ≠ z := fun h ↦ hfx (h ▸ hfy)
    rw [WeilDivisor.coeff_ofPoint_of_ne hne_x]

/-- Under the regular Weil–Picard isomorphism `weilClassGroupEquivPicardOfRegular`, flat pullback
on Weil divisor class groups corresponds to pullback on `LineBundleClass`. -/
theorem weilClassGroupEquivPicardOfRegular_symm_pullback {P X : Scheme.{u}}
    [IsIntegral P] [IsIntegral X] [AlgebraicGeometry.IsNoetherian P]
    [AlgebraicGeometry.IsNoetherian X] [IsRegular P] [IsRegular X]
    (f : P ⟶ X) [Flat f] (L : LineBundleClass X) :
    SchemeWeilDivisor.flatClassGroupPullback f
        ((Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular X).symm (Additive.ofMul L)) =
      (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular P).symm
        (Additive.ofMul (LineBundleClass.pullback f L)) := by
  obtain ⟨c, hc⟩ :=
    (Scheme.CartierDivisor.classGroupAddEquivLineBundleClass X).surjective (Additive.ofMul L)
  obtain ⟨D, rfl⟩ := Scheme.CartierDivisor.divisorClass_surjective c
  have hL : D.toLineBundleClass = L := by
    rw [Scheme.CartierDivisor.classGroupAddEquivLineBundleClass_divisorClass] at hc
    exact Additive.ofMul.injective hc
  subst hL
  rw [Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular_symm_toLineBundleClass,
    SchemeWeilDivisor.flatClassGroupPullback_divisorClass,
    ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
    ← SchemeWeilDivisor.toWeilDivisor_pullback_eq_ramifiedPullback f D,
    Scheme.CartierDivisor.toWeilDivisorHom_apply,
    Scheme.CartierDivisor.toLineBundleClass_pullback f D,
    Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular_symm_toLineBundleClass]

/-- **Smooth Weil-divisor localization for line bundles.** Let `f : P ⟶ X` be a smooth morphism
between regular Noetherian integral schemes, let `U : X.Opens` be nonempty, and suppose that for
every codimension-one point `y` of `X` outside `U`, the scheme-theoretic fibre `f.fiber y` is
integral. Then every line bundle on `P` whose restriction to `f ⁻¹ᵁ U` is trivial is the pullback
of a line bundle on `X`. -/
theorem lineBundleClass_eq_pullback_of_trivial_on_open_of_smooth {P X : Scheme.{u}}
    [IsIntegral P] [IsIntegral X] [AlgebraicGeometry.IsNoetherian P]
    [AlgebraicGeometry.IsNoetherian X] [IsRegular P] [IsRegular X]
    (f : P ⟶ X) [Smooth f] (U : X.Opens) [Nonempty U]
    (hfib : ∀ y : CodimensionOnePoint X, y.1 ∉ U → IsIntegral (f.fiber y.1))
    (ℒ : LineBundleClass P) (hℒ : LineBundleClass.pullback (f ⁻¹ᵁ U).ι ℒ = 1) :
    ∃ M : LineBundleClass X, LineBundleClass.pullback f M = ℒ := by
  have hgenU : genericPoint X ∈ U := by
    obtain ⟨⟨x, hxU⟩⟩ := ‹Nonempty U›
    exact (genericPoint_specializes x).mem_open U.isOpen hxU
  have hgenP : genericPoint P ∈ f ⁻¹ᵁ U := by
    change f (genericPoint P) ∈ U
    rwa [f.genericPoint_eq_of_isDominant]
  let : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint P, hgenP⟩⟩
  have hreg_open : IsRegular (f ⁻¹ᵁ U : Scheme.{u}) := by
    rw [← Scheme.regularLocus_eq_univ_iff, Scheme.regularLocus_opens,
      Scheme.regularLocus_eq_univ P, Set.preimage_univ]
  have hnoeth_open : AlgebraicGeometry.IsNoetherian (f ⁻¹ᵁ U : Scheme.{u}) :=
    { toIsLocallyNoetherian := inferInstance
      toCompactSpace := NoetherianSpace.compactSpace _ }
  let cP := (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular P).symm (Additive.ofMul ℒ)
  have hker : cP ∈ (SchemeWeilDivisor.restrictClassGroup (f ⁻¹ᵁ U)).ker := by
    rw [AddMonoidHom.mem_ker, ← SchemeWeilDivisor.flatClassGroupPullback_opens_ι (f ⁻¹ᵁ U),
      weilClassGroupEquivPicardOfRegular_symm_pullback (f ⁻¹ᵁ U).ι ℒ, hℒ]
    exact map_zero _
  have hle : (SchemeWeilDivisor.restrictClassGroup (f ⁻¹ᵁ U)).ker ≤
      (SchemeWeilDivisor.flatClassGroupPullback f).range := by
    rw [SchemeWeilDivisor.ker_restrictClassGroup_eq_closure, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, rfl⟩
    rcases SchemeWeilDivisor.apply_eq_genericPoint_or_coheight_eq_one_of_flat f z with hgen | hfy
    · exact False.elim (hz (show f z.1 ∈ U from hgen.symm ▸ hgenU))
    · have hy_notU : f z.1 ∉ U := hz
      have : IsIntegral (f.fiber (f z.1)) := hfib ⟨f z.1, hfy⟩ hy_notU
      refine ⟨(WeilDivisor.OrderSystem.ofScheme X).divisorClass
          (WeilDivisor.ofPoint ⟨f z.1, hfy⟩), ?_⟩
      rw [SchemeWeilDivisor.flatClassGroupPullback_divisorClass,
        ramifiedPullback_ofPoint_eq_of_smooth f z hfy]
      rfl
  obtain ⟨cX, hcX⟩ := hle hker
  let M : LineBundleClass X :=
    Additive.toMul (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular X cX)
  refine ⟨M, ?_⟩
  apply Additive.ofMul.injective
  apply (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular P).symm.injective
  rw [← weilClassGroupEquivPicardOfRegular_symm_pullback f M]
  have hM : (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular X).symm
      (Additive.ofMul M) = cX := by
    change (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular X).symm
      (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular X cX) = cX
    exact AddEquiv.symm_apply_apply _ cX
  rw [hM, hcX]

/-- **Product Weil-divisor localization**: for a regular Noetherian integral `K`-scheme `X` and a
Noetherian smooth geometrically integral `K`-scheme `Y`, every line bundle on `X ×_K Y` trivial
over `U ×_K Y` for a nonempty open `U ⊆ X` is the pullback of a line bundle on `X`. -/
theorem lineBundleClass_eq_pullback_of_trivial_on_open_prod {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] [IsRegular X]
    [Smooth (Y ↘ Spec (.of K))] [GeometricallyIntegral (Y ↘ Spec (.of K))]
    (U : X.Opens) [Nonempty U]
    (ℒ : LineBundleClass (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))))
    (hℒ : LineBundleClass.pullback
      ((pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) ⁻¹ᵁ U).ι ℒ = 1) :
    ∃ M : LineBundleClass X,
      LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) M = ℒ := by
  let P := pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  let f : P ⟶ X := pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have : IsIntegral P :=
    GeometricallyIntegral.isIntegral_pullback_of_field' (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have : Smooth f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (inferInstance : Smooth (Y ↘ Spec (.of K)))
  have : QuasiCompact (Y ↘ Spec (.of K)) :=
    quasiCompact_of_compactSpace (Y ↘ Spec (.of K))
  have : QuasiCompact f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (inferInstance : QuasiCompact (Y ↘ Spec (.of K)))
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.IsNoetherian P := ⟨⟩
  have : IsRegular P := by
    rw [← Scheme.regularLocus_eq_univ_iff, ← f.preimage_regularLocus_of_smooth,
      Scheme.regularLocus_eq_univ X, Set.preimage_univ]
  refine lineBundleClass_eq_pullback_of_trivial_on_open_of_smooth f U (fun y _ ↦ ?_) ℒ hℒ
  let e : f.fiber y.1 ≅ pullback (X.fromSpecResidueField y.1 ≫ (X ↘ Spec (.of K)))
      (Y ↘ Spec (.of K)) :=
    (pullbackSymmetry f (X.fromSpecResidueField y.1)).trans
      (pullbackRightPullbackFstIso (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
        (X.fromSpecResidueField y.1))
  have : IsIntegral (pullback (X.fromSpecResidueField y.1 ≫ (X ↘ Spec (.of K)))
      (Y ↘ Spec (.of K))) :=
    GeometricallyIntegral.isIntegral_pullback_of_field' _ (Y ↘ Spec (.of K))
  exact IsIntegral.of_isIso e.inv

/-- **Product rigidity from open triviality and a section**: under the hypotheses of
`lineBundleClass_eq_pullback_of_trivial_on_open_prod`, if `ℒ` is also trivial along a section
`s : X ⟶ X ×_K Y` of `pullback.fst`, then `ℒ = 1`. -/
theorem lineBundleClass_eq_one_of_trivial_on_open_and_section_prod {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] [IsRegular X]
    [Smooth (Y ↘ Spec (.of K))] [GeometricallyIntegral (Y ↘ Spec (.of K))]
    (U : X.Opens) [Nonempty U]
    {s : X ⟶ pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))}
    (hs : s ≫ pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) = 𝟙 X)
    (ℒ : LineBundleClass (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))))
    (hℒU : LineBundleClass.pullback
      ((pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) ⁻¹ᵁ U).ι ℒ = 1)
    (hℒs : LineBundleClass.pullback s ℒ = 1) : ℒ = 1 := by
  obtain ⟨M, rfl⟩ := lineBundleClass_eq_pullback_of_trivial_on_open_prod U ℒ hℒU
  have hM : M = 1 := by
    rw [← LineBundleClass.pullback_id M, ← hs, ← LineBundleClass.pullback_comp]
    exact hℒs
  rw [hM, LineBundleClass.pullback_one]

end SmoothDivisorLocalization

/-! ### 2. General Zariski Cocycle Descent along `p_* 𝒪 = 𝒪` -/

section ZariskiCocycleDescent

private lemma app_resUnits_eq {Y T : Scheme.{u}} (p : Y ⟶ T)
    {V₁ V₂ : T.Opens} (hV : V₁ ≤ V₂) (u : Γ(T, V₂)ˣ) :
    Units.map (p.app V₁).hom.toMonoidHom (Scheme.resUnits hV u) =
      Scheme.resUnits (p.preimage_mono hV) (Units.map (p.app V₂).hom.toMonoidHom u) := by
  ext
  simp only [Units.coe_map, Scheme.resUnits_coe]
  exact ConcreteCategory.congr_hom (p.naturality (homOfLE hV).op) (u : Γ(T, V₂))

private def descendUnitOneCocycle {Y T : Scheme.{u}} (p : Y ⟶ T)
    (hp : ∀ V : T.Opens, IsIso (p.app V))
    {ι : Type*} (U : ι → T.Opens) (g : UnitOneCocycle (fun i ↦ p ⁻¹ᵁ U i)) :
    { h : UnitOneCocycle U // UnitOneCocycle.preimageHom p U h = g } := by
  let e (V : T.Opens) : Γ(T, V)ˣ ≃* Γ(Y, p ⁻¹ᵁ V)ˣ :=
    have := hp V
    Units.mapEquiv
      (RingEquiv.ofBijective (p.app V).hom
        (ConcreteCategory.bijective_of_isIso (p.app V))).toMulEquiv
  have he_apply (V : T.Opens) (u : Γ(T, V)ˣ) :
      e V u = Units.map (p.app V).hom.toMonoidHom u := rfl
  let h_raw (i j : ι) : Γ(T, U i ⊓ U j)ˣ := (e (U i ⊓ U j)).symm (g.1 i j)
  have hh_apply (i j : ι) :
      Units.map (p.app (U i ⊓ U j)).hom.toMonoidHom (h_raw i j) = g.1 i j :=
    (e (U i ⊓ U j)).apply_symm_apply (g.1 i j)
  have hh_coc : h_raw ∈ unitOneCocycleSubgroup U := by
    rw [mem_unitOneCocycleSubgroup_iff]
    intro i j k
    apply (e ((U i ⊓ U j) ⊓ U k)).injective
    rw [map_mul, he_apply, he_apply, he_apply,
      app_resUnits_eq p (inf_le_inf_right (U k) inf_le_left),
      app_resUnits_eq p inf_le_left,
      app_resUnits_eq p (inf_le_inf_right (U k) inf_le_right),
      hh_apply, hh_apply, hh_apply]
    exact (mem_unitOneCocycleSubgroup_iff _).mp g.2 i j k
  refine ⟨⟨h_raw, hh_coc⟩, Subtype.ext <| funext₂ fun i j ↦ ?_⟩
  rw [UnitOneCocycle.preimageHom_apply]
  exact hh_apply i j

/-- **Zariski cocycle descent for line bundles**: if `p : Y ⟶ T` satisfies `p_* 𝒪_Y = 𝒪_T` on all
opens of `T` and `a : LineBundleClass Y` is trivial on `p ⁻¹ᵁ V` locally around every point of `T`,
then `a` is the pullback of a line bundle on `T`. -/
theorem lineBundleClass_eq_pullback_of_local_trivial_and_isIso_app {Y T : Scheme.{u}}
    (p : Y ⟶ T) (hp : ∀ V : T.Opens, IsIso (p.app V)) (a : LineBundleClass Y)
    (htriv : ∀ t : T, ∃ V : T.Opens, t ∈ V ∧ LineBundleClass.pullback (p ⁻¹ᵁ V).ι a = 1) :
    ∃ b : LineBundleClass T, LineBundleClass.pullback p b = a := by
  let U : T → T.Opens := fun t ↦ (htriv t).choose
  have hU_mem (t : T) : t ∈ U t := (htriv t).choose_spec.1
  have hU_triv (t : T) : LineBundleClass.pullback (p ⁻¹ᵁ U t).ι a = 1 := (htriv t).choose_spec.2
  have hU : IsOpenCover U :=
    IsOpenCover.mk (top_unique fun t _ ↦ Opens.mem_iSup.mpr ⟨t, hU_mem t⟩)
  let W : T → Y.Opens := fun t ↦ p ⁻¹ᵁ U t
  have hW : IsOpenCover W := hU.preimage p
  obtain ⟨c_cech, hc_cech⟩ := (mem_range_coverUnitCechH1ToPic_iff W hW).mpr hU_triv
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c_cech
  obtain ⟨h, hh_eq⟩ := descendUnitOneCocycle p hp U g
  refine ⟨coverUnitCechH1ToPic U hU (QuotientGroup.mk h), ?_⟩
  rw [pullback_coverUnitCechH1ToPic p U hU hW (QuotientGroup.mk h),
    CoverUnitCechH1.preimageHom_apply, hh_eq, hc_cech]

/-- If in addition `p : Y ⟶ T` admits a section `σ` along which `a` is trivial, then `a = 1`. -/
theorem lineBundleClass_eq_one_of_local_trivial_and_section {Y T : Scheme.{u}}
    (p : Y ⟶ T) (hp : ∀ V : T.Opens, IsIso (p.app V))
    {σ : T ⟶ Y} (hσ : σ ≫ p = 𝟙 T) (a : LineBundleClass Y)
    (htriv : ∀ t : T, ∃ V : T.Opens, t ∈ V ∧ LineBundleClass.pullback (p ⁻¹ᵁ V).ι a = 1)
    (haσ : LineBundleClass.pullback σ a = 1) : a = 1 := by
  obtain ⟨b, rfl⟩ := lineBundleClass_eq_pullback_of_local_trivial_and_isIso_app p hp a htriv
  have hb : b = 1 := by
    rw [← LineBundleClass.pullback_id b, ← hσ, ← LineBundleClass.pullback_comp]
    exact haσ
  rw [hb, LineBundleClass.pullback_one]

end ZariskiCocycleDescent

end

end TauCeti.AlgebraicGeometry.AbelianVariety
