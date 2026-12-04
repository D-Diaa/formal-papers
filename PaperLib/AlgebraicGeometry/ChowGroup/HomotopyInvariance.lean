module

public import PaperLib.AlgebraicGeometry.AffineSpace.Basic
public import PaperLib.AlgebraicGeometry.ChowGroup.ChernCompatibility
public import PaperLib.AlgebraicGeometry.ChowGroup.Cycles
public import PaperLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import PaperLib.AlgebraicGeometry.ChowGroup.LocalizationHomotopy
public import PaperLib.AlgebraicGeometry.ChowGroup.ProperPushforward
public import PaperLib.AlgebraicGeometry.ChowGroup.RationalEquivalence
public import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierCommutativity
public import PaperLib.AlgebraicGeometry.AffineSpace.Relative.Charts
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
import PaperLib.AlgebraicGeometry.AlgebraicCycle.FundamentalCycle
import PaperLib.AlgebraicGeometry.ChowGroup.AffineBundleSurjectivity
import PaperLib.AlgebraicGeometry.ChowGroup.PushforwardPullback
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierIntersection
import PaperLib.AlgebraicGeometry.Picard.Affine
import PaperLib.AlgebraicGeometry.AffineSpace.Relative.Straightening
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.AlgebraicGeometry.CartierDivisor.WeilComparison
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# Homotopy Invariance of Chow Groups (Fulton Theorem 3.3 / Stacks 02TX)

Following Fulton's *Intersection Theory* (Theorem 3.3, Proposition 1.9) and Stacks Project
Tag `02TX`, this module proves full homotopy invariance of integral and rational Chow groups for
arbitrary finite-rank relative affine spaces `𝔸(I; X) ↘ X` over Noetherian `κ`-schemes locally of
finite type:

1. **The infinity Cartier divisor on `ℙ¹_κ` and the product `P(X) := X ×_κ ℙ¹_κ`**:
   the infinity section `i_∞ : Spec κ ↪ ℙ¹_κ` cuts out an effective Cartier divisor
   `I_∞ = (i_∞).ker` (`isEffectiveCartier_ker_infinitySection`) whose invertible ideal sheaf has
   Picard class `[𝒪_{ℙ¹_κ}(1)]⁻¹` (`mk_toInvertibleSheaf_ker_infinitySection`). Pulling back to
   `P(X) = X ×_κ ℙ¹_κ` exhibits `X` via `i_{∞,X}` and `𝔸¹_X` via `j_X` as complementary closed and
   open subschemes.
2. **Left inverse via `p_{X,*} (c₁(q_X^* 𝒪(1)) ∩ -)` and homotopy equivalence**:
   the linear map `P(X) → CH_m(X)` given by `γ ↦ p_{X,*} (c₁(q_X^* 𝒪(1)) ∩ γ)` vanishes on
   `range(i_{∞,X,*})`, hence descends across Chow localization to a `ℤ`-linear map
   `homotopyLeftInverse : CH_{m+1}(𝔸¹_X) →ₗ[ℤ] CH_m(X)` retracting `(𝔸¹_X ↘ X)^*`. Combined with
   surjectivity from `AffineBundleSurjectivity` and induction on `r = Nat.card I`, flat pullback
   induces `homotopyEquivAffineSpace : CH_m(X) ≃ₗ[ℤ] CH_{m + r}(𝔸(I; X))` and its `ℚ`-linear
   counterpart `rationalHomotopyEquivAffineSpace`.
3. **Non-degenerate homotopy witnesses**:
   explicit computations over `ℙ¹_κ` and `Spec κ` (`CH_2(𝔸¹_{ℙ¹_κ}) ≃ₗ[ℤ] CH_1(ℙ¹_κ) ≃ₗ[ℤ] ℤ`,
   `CH_1(𝔸¹_{ℙ¹_κ}) ≃ₗ[ℤ] CH_0(ℙ¹_κ)`, `CH_0(𝔸¹_{ℙ¹_κ}) = 0`, and `CH_r(𝔸^r_κ) ≃ₗ[ℤ] ℤ`).

## Main declarations

- `AlgebraicGeometry.Chow.isEffectiveCartier_ker_infinitySection`,
  `AlgebraicGeometry.Chow.mk_toInvertibleSheaf_ker_infinitySection`.
- `AlgebraicGeometry.Chow.projectiveLineProduct`,
  `AlgebraicGeometry.Chow.projectiveLineProduct_def`,
  `AlgebraicGeometry.Chow.projectiveLineProductProj`,
  `AlgebraicGeometry.Chow.projectiveLineProductToLine`,
  `AlgebraicGeometry.Chow.isPullback_projectiveLineProduct`,
  `AlgebraicGeometry.Chow.infinitySectionBaseChange`,
  `AlgebraicGeometry.Chow.infinitySectionBaseChange_proj`,
  `AlgebraicGeometry.Chow.infinitySectionBaseChange_toLine`,
  `AlgebraicGeometry.Chow.affineSpaceOneToProjectiveLineProduct`,
  `AlgebraicGeometry.Chow.affineSpaceOneToProjectiveLineProduct_proj`.
- `AlgebraicGeometry.Chow.homotopyIntersectionMap`,
  `AlgebraicGeometry.Chow.homotopyIntersectionMap_def`,
  `AlgebraicGeometry.Chow.homotopyIntersectionMap_apply`,
  `AlgebraicGeometry.Chow.homotopyIntersectionMap_pushforwardLinear_infinitySectionBaseChange`,
  `AlgebraicGeometry.Chow.homotopyLeftInverse`,
  `AlgebraicGeometry.Chow.homotopyLeftInverse_openPullbackLinear`,
  `AlgebraicGeometry.Chow.locallyOfFiniteType_affineSpace_toBase`.
- `AlgebraicGeometry.Chow.homotopyLeftInverse_flatPullback`,
  `AlgebraicGeometry.Chow.flatPullback_bijective_affineSpace`,
  `AlgebraicGeometry.Chow.homotopyEquivAffineSpace`,
  `AlgebraicGeometry.Chow.homotopyEquivAffineSpace_apply`,
  `AlgebraicGeometry.Chow.rationalHomotopyEquivAffineSpace`,
  `AlgebraicGeometry.Chow.rationalHomotopyEquivAffineSpace_apply`,
  `AlgebraicGeometry.Chow.rationalHomotopyEquivAffineSpace_tmul`,
  `AlgebraicGeometry.Chow.homotopyEquivAffineSpaceFin`,
  `AlgebraicGeometry.Chow.homotopyEquivAffineSpaceFin_apply`,
  `AlgebraicGeometry.Chow.rationalHomotopyEquivAffineSpaceFin`,
  `AlgebraicGeometry.Chow.rationalHomotopyEquivAffineSpaceFin_apply`,
  `AlgebraicGeometry.Chow.rationalHomotopyEquivAffineSpaceFin_tmul`.
- `AlgebraicGeometry.Chow.homotopyEquivAffineSpace_projectiveLine_witness`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open PaperLib.AlgebraicGeometry.HigherChow
open scoped TensorProduct Polynomial

universe u

namespace AlgebraicGeometry.Chow

/-! ### 1. Effective Cartier divisor at infinity on `ℙ¹_κ` and geometry of `X ×_κ ℙ¹_κ` -/

section InfinityCartier

private lemma ker_evalRingHom_zero (κ : Type u) [Field κ] :
    RingHom.ker (Polynomial.evalRingHom (0 : κ)) = Ideal.span {Polynomial.X} := by
  ext p
  rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.X_dvd_iff, Ideal.mem_span_singleton]

private lemma isPullback_evalRingHom_zero_polynomialChartι (κ : Type u) [Field κ] :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ))))
      (𝟙 (Spec (.of κ))) (projectiveLine.polynomialChartι κ 1)
      (projectiveLine.infinitySection κ) := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _
    (projectiveLine.infinitySection_def κ).symm) ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.snd) (fun s ↦ ?_) (fun s ↦ Category.comp_id _)
    fun s m _ hm ↦ by simpa using hm
  have hinf : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ))) ≫
      projectiveLine.polynomialChartι κ 1 = projectiveLine.infinitySection κ :=
    (projectiveLine.infinitySection_def κ).symm
  refine (cancel_mono (projectiveLine.polynomialChartι κ 1)).mp ?_
  change s.snd ≫ Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ))) ≫
      projectiveLine.polynomialChartι κ 1 = s.fst ≫ projectiveLine.polynomialChartι κ 1
  rw [hinf]
  exact s.condition.symm

/-- On `ℙ¹_κ`, the vanishing ideal sheaf `(projectiveLine.infinitySection κ).ker` of the point at
infinity is an effective Cartier divisor. -/
theorem isEffectiveCartier_ker_infinitySection (κ : Type u) [Field κ] :
    (projectiveLine.infinitySection κ).ker.IsEffectiveCartier := by
  let I_inf := (projectiveLine.infinitySection κ).ker
  refine Scheme.IdealSheafData.isEffectiveCartier_of_forall_exists_isOpenImmersion I_inf
    fun x ↦ ?_
  have hx : x ∈ Set.range (projectiveLine.polynomialChartι κ 0) ∪
      Set.range (projectiveLine.polynomialChartι κ 1) := by
    rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]; trivial
  rcases hx with hx0 | hx1
  · refine ⟨Spec (.of κ[X]), projectiveLine.polynomialChartι κ 0, inferInstance, hx0, ?_⟩
    have hsupp : (I_inf.comap (projectiveLine.polynomialChartι κ 0)).support = ⊥ := by
      ext y
      simp only [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Closeds.coe_bot,
        Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hy
      rw [Scheme.Hom.support_ker,
        (projectiveLine.infinitySection κ).isClosedEmbedding.isClosed_range.closure_eq,
        projectiveLine.range_infinitySection] at hy
      exact hy ⟨y, rfl⟩
    rw [(Scheme.IdealSheafData.support_eq_bot_iff _).mp hsupp]
    exact Scheme.IdealSheafData.isEffectiveCartier_top _
  · refine ⟨Spec (.of κ[X]), projectiveLine.polynomialChartι κ 1, inferInstance, hx1, ?_⟩
    have hpb := isPullback_evalRingHom_zero_polynomialChartι κ
    have hker : I_inf.comap (projectiveLine.polynomialChartι κ 1) =
        (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ)))).ker :=
      (Scheme.IdealSheafData.ker_eq_comap_of_isPullback
        (projectiveLine.infinitySection κ) hpb).symm
    rw [hker, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, ker_evalRingHom_zero κ,
      Ideal.map_span, Set.image_singleton]
    refine Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_singleton _ fun U ↦ ?_
    rcases U.1.1.eq_empty_or_nonempty with hU | hU
    · have : U.1 = ⊥ := SetLike.ext' hU
      have : Subsingleton Γ(Spec (.of κ[X]), U.1) :=
        CommRingCat.subsingleton_of_isTerminal
          ((Spec (.of κ[X])).sheaf.isTerminalOfEqEmpty this)
      intro a b _; exact Subsingleton.elim a b
    · have : Nonempty U.1 := hU.to_subtype
      have hne0 : (Spec (.of κ[X])).presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op
          ((Scheme.ΓSpecIso (.of κ[X])).inv Polynomial.X) ≠ 0 := by
        intro h0
        have hinj1 := AlgebraicGeometry.map_injective_of_isIntegral (X := Spec (.of κ[X]))
          (homOfLE (le_top : U.1 ≤ ⊤))
        have h1 : (Scheme.ΓSpecIso (.of κ[X])).inv (Polynomial.X : κ[X]) = 0 :=
          hinj1 (by simpa using h0)
        have h2 : (Polynomial.X : κ[X]) = 0 :=
          (Scheme.ΓSpecIso (.of κ[X])).symm.commRingCatIsoToRingEquiv.injective
            (by rw [map_zero]; exact h1)
        exact Polynomial.X_ne_zero h2
      exact fun a b hab ↦ mul_left_cancel₀ hne0 hab

private lemma infinitySection_default_eq (κ : Type u) [Field κ] :
    projectiveLine.infinitySection κ default = projectiveLine.infinity κ := by
  have hmem : projectiveLine.infinity κ ∈ Set.range (projectiveLine.infinitySection κ) := by
    rw [projectiveLine.range_infinitySection, projectiveLine.compl_range_polynomialChartι]; rfl
  obtain ⟨z, hz⟩ := hmem
  rw [← hz, Subsingleton.elim z default]

private lemma residueDegree_projectiveLine_infinity (κ : Type u) [Field κ] :
    (projectiveLine κ ↘ Spec (.of κ)).residueDegree (projectiveLine.infinity κ) = 1 := by
  have hnoeth : IsNoetherian (projectiveLine κ) :=
    isNoetherian_of_finiteType (projectiveLine κ ↘ Spec (.of κ))
  have _ : Scheme.Hom.IsOver (projectiveLine.infinitySection κ) (Spec (.of κ)) :=
    ⟨(projectiveLine.infinitySection_over κ).trans (specOverSpec_self_eq_id κ).symm⟩
  have hw := (chowDegree_projectiveLine_infinity κ).1
  have hdim0 : ∀ x : Spec (.of κ), Order.coheight x = 0 →
      x ∈ pointsOfDimension (Spec (.of κ)) 0 := fun x ↦ mem_pointsOfDimension_zero_of_unique x
  have hinf_mem : projectiveLine.infinity κ ∈ Set.range (projectiveLine.infinitySection κ) := by
    rw [projectiveLine.range_infinitySection, projectiveLine.compl_range_polynomialChartι]; rfl
  have hmem : projectiveLine.infinity κ ∈ pointsOfDimension (projectiveLine κ) 0 := by
    rw [mem_pointsOfDimension]
    refine ⟨0, Order.height_eq_zero.mpr fun y hy ↦ ?_, rfl⟩
    have hyc : y ∈ Set.range (projectiveLine.infinitySection κ) := by
      have hc : IsClosed (Set.range (projectiveLine.infinitySection κ)) :=
        (projectiveLine.infinitySection κ).isClosedEmbedding.isClosed_range
      exact (hy : projectiveLine.infinity κ ⤳ y).mem_closed hc hinf_mem
    obtain ⟨z, hz⟩ := hyc
    rw [← hz, Subsingleton.elim z default, infinitySection_default_eq]
  have hcyc : properPushforward κ (projectiveLine.infinitySection κ)
      (fundamentalClass (Spec (.of κ)) hdim0) =
      cycleClass ⟨AlgebraicCycle.primeCycle (projectiveLine.infinity κ),
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hmem⟩ := by
    rw [fundamentalClass_eq_primeCycle_of_isIntegral, properPushforward_eq_pushforward,
      pushforwardLinear_apply, ChowGroup.pushforward_cycleClass]
    congr 1; apply Subtype.ext; rw [coe_cyclesPushforward,
      AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion,
      Unique.eq_default (genericPoint (Spec (.of κ))), infinitySection_default_eq]
  rw [hcyc, chowDegree_cycleClass, cyclesDegree_apply,
    finsum_eq_single (a := projectiveLine.infinity κ) (f := fun x ↦ _)
      (fun x hx ↦ by simp [AlgebraicCycle.primeCycle_apply_of_ne hx]),
    AlgebraicCycle.primeCycle_apply_self, nsmul_eq_mul, mul_one] at hw
  exact_mod_cast hw

private lemma coheight_projectiveLine_infinity (κ : Type u) [Field κ] :
    Order.coheight (projectiveLine.infinity κ) = 1 := by
  have hdim1 : topologicalKrullDim (projectiveLine κ) = (1 : ℕ) := by
    simpa using Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ) (X := projectiveLine κ)
  have hc := coheight_add_height_eq_topologicalKrullDim κ (projectiveLine.infinity κ)
  have hinf_mem : projectiveLine.infinity κ ∈ Set.range (projectiveLine.infinitySection κ) := by
    rw [projectiveLine.range_infinitySection, projectiveLine.compl_range_polynomialChartι]; rfl
  have hh : Order.height (projectiveLine.infinity κ) = 0 := by
    refine Order.height_eq_zero.mpr fun y hy ↦ ?_
    have hyc : y ∈ Set.range (projectiveLine.infinitySection κ) :=
      (hy : projectiveLine.infinity κ ⤳ y).mem_closed
        (projectiveLine.infinitySection κ).isClosedEmbedding.isClosed_range hinf_mem
    obtain ⟨z, hz⟩ := hyc
    rw [← hz, Subsingleton.elim z default, infinitySection_default_eq]
  rw [hh, WithBot.coe_zero, add_zero, hdim1] at hc
  exact WithBot.coe_injective hc

/-- The invertible ideal sheaf `𝒪(-∞)` on `ℙ¹_κ` cut out by `infinitySection κ` has Picard
class `[𝒪_{ℙ¹_κ}(1)]⁻¹`. -/
theorem mk_toInvertibleSheaf_ker_infinitySection (κ : Type u) [Field κ] :
    LineBundleClass.mk (isEffectiveCartier_ker_infinitySection κ).toInvertibleSheaf =
      (IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1)⁻¹ := by
  have hnoeth : IsNoetherian (projectiveLine κ) :=
    isNoetherian_of_finiteType (projectiveLine κ ↘ Spec (.of κ))
  let hI := isEffectiveCartier_ker_infinitySection κ
  let pInf : CodimensionOnePoint (projectiveLine κ) :=
    ⟨projectiveLine.infinity κ, coheight_projectiveLine_infinity κ⟩
  have hweil : hI.toCartierDivisor.toWeilDivisor = WeilDivisor.ofPoint pInf := by
    ext x
    change hI.toCartierDivisor.toWeilDivisor x = WeilDivisor.ofPoint pInf x
    rw [← SchemeWeilDivisor.toAlgebraicCycle_apply,
      ← hI.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor, AlgebraicCycle.subschemeCycle_def]
    let i := projectiveLine.infinitySection κ
    let _ : Scheme.Over i.image (Spec (.of κ)) := ⟨i.imageι ≫ (projectiveLine κ ↘ Spec (.of κ))⟩
    have _ : LocallyOfFiniteType (i.image ↘ Spec (.of κ)) := MorphismProperty.comp_mem _ i.imageι
      (projectiveLine κ ↘ Spec (.of κ)) inferInstance inferInstance
    have _ : Scheme.Hom.IsOver i.imageι (Spec (.of κ)) := ⟨rfl⟩
    have _ : Scheme.Hom.IsOver i.toImage (Spec (.of κ)) := ⟨by
      rw [← comp_over i.imageι (Spec (.of κ)), ← Category.assoc, i.toImage_imageι,
        projectiveLine.infinitySection_over, specOverSpec_self_eq_id]⟩
    have heq_cyc : AlgebraicCycle.map i.ker.subschemeι height height
        (AlgebraicCycle.fundamentalCycle i.ker.subscheme) =
        AlgebraicCycle.primeCycle (projectiveLine.infinity κ) := by
      rw [← AlgebraicCycle.map_height_fundamentalCycle_of_isIso i.toImage,
        ← AlgebraicCycle.map_height_comp κ i.toImage i.imageι]
      convert (by
        rw [AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral,
          AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion,
          Unique.eq_default (genericPoint (Spec (.of κ))), infinitySection_default_eq] :
        AlgebraicCycle.map i height height (AlgebraicCycle.fundamentalCycle (Spec (.of κ))) =
          AlgebraicCycle.primeCycle (projectiveLine.infinity κ))
      exact i.toImage_imageι
    rw [heq_cyc]
    change AlgebraicCycle.primeCycle (projectiveLine.infinity κ) x.1 =
      WeilDivisor.coeff (WeilDivisor.ofPoint pInf) x
    by_cases hx : x = pInf
    · subst hx; rw [WeilDivisor.coeff_ofPoint_self, AlgebraicCycle.primeCycle_apply_self]
    · have hx' : x.1 ≠ projectiveLine.infinity κ := fun h ↦ hx (Subtype.ext h)
      rw [WeilDivisor.coeff_ofPoint_of_ne hx, AlgebraicCycle.primeCycle_apply_of_ne hx']
  have h_eq : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1 := by
    rw [← hI.toLineBundleClass_toCartierDivisor,
      TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toLineBundleClass_eq_toWeilDivisor
        (Scheme.IsCurveOver.coheight_le_one (k := κ)), hweil,
      projectiveLine.toLineBundleClass_ofPoint_eq_twistingSheaf_one κ pInf
        (residueDegree_projectiveLine_infinity κ),
      IntersectionTheory.ProjectiveLine.twistingLineBundleClass_def]
  exact inv_eq_iff_eq_inv.mp h_eq

end InfinityCartier

section ProductGeometry

/-- The fiber product `P(X) := X ×_{Spec κ} ℙ¹_κ`. -/
noncomputable def projectiveLineProduct (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] : Scheme.{u} :=
  pullback (X ↘ Spec (.of κ)) (projectiveLine κ ↘ Spec (.of κ))

/-- Definitional unfolding of `projectiveLineProduct`. -/
theorem projectiveLineProduct_def (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] :
    projectiveLineProduct κ X = pullback (X ↘ Spec (.of κ)) (projectiveLine κ ↘ Spec (.of κ)) := by
  rfl

/-- The first projection `p_X : X ×_κ ℙ¹_κ ⟶ X`. -/
noncomputable def projectiveLineProductProj (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] : projectiveLineProduct κ X ⟶ X :=
  pullback.fst (X ↘ Spec (.of κ)) (projectiveLine κ ↘ Spec (.of κ))

/-- The second projection `q_X : X ×_κ ℙ¹_κ ⟶ ℙ¹_κ`. -/
noncomputable def projectiveLineProductToLine (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] : projectiveLineProduct κ X ⟶ projectiveLine κ :=
  pullback.snd (X ↘ Spec (.of κ)) (projectiveLine κ ↘ Spec (.of κ))

/-- Universal pullback square exhibiting `P(X) = X ×_κ ℙ¹_κ` as the fiber product of `X` and
`ℙ¹_κ` over `Spec κ`. -/
theorem isPullback_projectiveLineProduct (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] :
    IsPullback (projectiveLineProductProj κ X) (projectiveLineProductToLine κ X)
      (X ↘ Spec (.of κ)) (projectiveLine κ ↘ Spec (.of κ)) :=
  IsPullback.of_hasPullback (X ↘ Spec (.of κ)) (projectiveLine κ ↘ Spec (.of κ))

/-- The base-changed infinity section `i_{∞,X} : X ⟶ X ×_κ ℙ¹_κ`. -/
noncomputable def infinitySectionBaseChange (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] : X ⟶ projectiveLineProduct κ X :=
  pullback.lift (𝟙 X) ((X ↘ Spec (.of κ)) ≫ projectiveLine.infinitySection κ) (by
    rw [Category.id_comp, Category.assoc, projectiveLine.infinitySection_over, Category.comp_id])

/-- Projecting `i_{∞,X}` onto `X` gives the identity `𝟙 X`. -/
@[simp, grind =]
theorem infinitySectionBaseChange_proj (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] :
    infinitySectionBaseChange κ X ≫ projectiveLineProductProj κ X = 𝟙 X := by
  dsimp only [infinitySectionBaseChange, projectiveLineProductProj]
  exact pullback.lift_fst _ _ _

/-- Projecting `i_{∞,X}` onto `ℙ¹_κ` factors through the infinity point `i_∞`. -/
@[simp, grind =]
theorem infinitySectionBaseChange_toLine (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] :
    infinitySectionBaseChange κ X ≫ projectiveLineProductToLine κ X =
      (X ↘ Spec (.of κ)) ≫ projectiveLine.infinitySection κ := by
  dsimp only [infinitySectionBaseChange, projectiveLineProductToLine]
  exact pullback.lift_snd _ _ _

private noncomputable def affineSpaceOneSpecIso (A : Type u) [CommRing A] :
    𝔸(ULift.{u} (Fin 1); Spec (.of A)) ≅ Spec (.of A[X]) :=
  let e1 := AffineSpace.isoOfIsAffine (ULift.{u} (Fin 1)) (Spec (.of A))
  let eA := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  let e2 : MvPolynomial (ULift.{u} (Fin 1)) Γ(Spec (.of A), ⊤) ≃+* A[X] :=
    (MvPolynomial.mapEquiv (ULift.{u} (Fin 1)) eA).trans
      (MvPolynomial.uniqueAlgEquiv A (ULift.{u} (Fin 1))).toRingEquiv
  e1.trans (AlgebraicGeometry.specRingEquivIso e2.symm)

private lemma affineSpaceOneSpecIso_hom_over (A : Type u) [CommRing A] :
    (affineSpaceOneSpecIso A).hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])) =
      𝔸(ULift.{u} (Fin 1); Spec (.of A)) ↘ Spec (.of A) := by
  let e1 := AffineSpace.isoOfIsAffine (ULift.{u} (Fin 1)) (Spec (.of A))
  let eA := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  let e2 : MvPolynomial (ULift.{u} (Fin 1)) Γ(Spec (.of A), ⊤) ≃+* A[X] :=
    (MvPolynomial.mapEquiv (ULift.{u} (Fin 1)) eA).trans
      (MvPolynomial.uniqueAlgEquiv A (ULift.{u} (Fin 1))).toRingEquiv
  rw [← cancel_epi (affineSpaceOneSpecIso A).inv, Iso.inv_hom_id_assoc]
  have hinv : (affineSpaceOneSpecIso A).inv =
      (AlgebraicGeometry.specRingEquivIso e2.symm).inv ≫ e1.inv := rfl
  rw [hinv, Category.assoc, AffineSpace.isoOfIsAffine_inv_over, ← Category.assoc,
    specRingEquivIso_inv, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun a ↦ ?_
  symm
  change e2 (MvPolynomial.C ((Scheme.ΓSpecIso (.of A)).inv a)) = Polynomial.C a
  simp only [RingEquiv.coe_trans, Function.comp_apply, e2, MvPolynomial.mapEquiv_apply,
    MvPolynomial.map_C]
  change (MvPolynomial.uniqueAlgEquiv A (ULift.{u} (Fin 1)))
    (MvPolynomial.C (eA ((Scheme.ΓSpecIso (.of A)).inv a))) = Polynomial.C a
  rw [show eA ((Scheme.ΓSpecIso (.of A)).inv a) = a from
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).inv_hom_id a]
  exact (MvPolynomial.uniqueAlgEquiv A (ULift.{u} (Fin 1))).commutes a

private noncomputable def affineSpaceOneChart (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] (i : Fin 2) :
    𝔸(ULift.{u} (Fin 1); X) ⟶ projectiveLineProduct κ X :=
  pullback.lift (𝔸(ULift.{u} (Fin 1); X) ↘ X)
    (AffineSpace.map (ULift.{u} (Fin 1)) (X ↘ Spec (.of κ)) ≫
      (affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ i) (by
    rw [Category.assoc, Category.assoc, projectiveLine.polynomialChartι_over,
      Polynomial.algebraMap_eq, affineSpaceOneSpecIso_hom_over, AffineSpace.map_over])

/-- The canonical open chart immersion `j_X : 𝔸¹_X ⟶ X ×_κ ℙ¹_κ` complementing `i_{∞,X}`. -/
noncomputable def affineSpaceOneToProjectiveLineProduct (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] : 𝔸(ULift.{u} (Fin 1); X) ⟶ projectiveLineProduct κ X :=
  affineSpaceOneChart κ X 0

/-- The open immersion `j_X : 𝔸¹_X ⟶ X ×_κ ℙ¹_κ` commutes with the projections onto `X`. -/
@[simp, grind =]
theorem affineSpaceOneToProjectiveLineProduct_proj (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] :
    affineSpaceOneToProjectiveLineProduct κ X ≫ projectiveLineProductProj κ X =
      𝔸(ULift.{u} (Fin 1); X) ↘ X := by
  dsimp only [affineSpaceOneToProjectiveLineProduct, affineSpaceOneChart, projectiveLineProductProj]
  exact pullback.lift_fst _ _ _

private lemma affineSpaceOneChart_toLine (κ : Type u) [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] (i : Fin 2) :
    affineSpaceOneChart κ X i ≫ projectiveLineProductToLine κ X =
      AffineSpace.map (ULift.{u} (Fin 1)) (X ↘ Spec (.of κ)) ≫
        (affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ i := by
  dsimp only [affineSpaceOneChart, projectiveLineProductToLine]
  exact pullback.lift_snd _ _ _

section ProductInstances

variable (κ : Type u) [Field κ] (X : Scheme.{u}) [Scheme.Over X (Spec (.of κ))]

noncomputable instance instOverProjectiveLineProduct :
    Scheme.Over (projectiveLineProduct κ X) (Spec (.of κ)) :=
  ⟨projectiveLineProductProj κ X ≫ (X ↘ Spec (.of κ))⟩

instance instIsOverProjectiveLineProductProj :
    Scheme.Hom.IsOver (projectiveLineProductProj κ X) (Spec (.of κ)) := ⟨rfl⟩

instance instIsOverProjectiveLineProductToLine :
    Scheme.Hom.IsOver (projectiveLineProductToLine κ X) (Spec (.of κ)) :=
  ⟨(isPullback_projectiveLineProduct κ X).w.symm⟩

instance instIsProperProjectiveLineProductProj : IsProper (projectiveLineProductProj κ X) :=
  MorphismProperty.of_isPullback (isPullback_projectiveLineProduct κ X).flip inferInstance

instance instFlatProjectiveLineProductProj : Flat (projectiveLineProductProj κ X) :=
  MorphismProperty.of_isPullback (isPullback_projectiveLineProduct κ X).flip inferInstance

instance instFlatProjectiveLineProductToLine : Flat (projectiveLineProductToLine κ X) :=
  MorphismProperty.of_isPullback (isPullback_projectiveLineProduct κ X) inferInstance

instance instPureRelativeDimensionProjectiveLineProductProj :
    PureRelativeDimension 1 (projectiveLineProductProj κ X) :=
  have : PureRelativeDimension 1 (projectiveLine κ ↘ Spec (.of κ)) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      (projectiveLine κ ↘ Spec (.of κ))).mp inferInstance |>.2
  PureRelativeDimension.of_isPullback (isPullback_projectiveLineProduct κ X).flip

instance instLocallyOfFiniteTypeProjectiveLineProduct [LocallyOfFiniteType (X ↘ Spec (.of κ))] :
    LocallyOfFiniteType (projectiveLineProduct κ X ↘ Spec (.of κ)) := by
  change LocallyOfFiniteType (projectiveLineProductProj κ X ≫ (X ↘ Spec (.of κ)))
  exact MorphismProperty.comp_mem _ (projectiveLineProductProj κ X) (X ↘ Spec (.of κ))
    inferInstance inferInstance

instance instIsLocallyNoetherianProjectiveLineProduct [IsLocallyNoetherian X] :
    IsLocallyNoetherian (projectiveLineProduct κ X) :=
  LocallyOfFiniteType.isLocallyNoetherian (projectiveLineProductProj κ X)

instance instIsNoetherianProjectiveLineProduct [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian (projectiveLineProduct κ X) :=
  TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (projectiveLineProductProj κ X)

private lemma isPullback_infinitySectionBaseChange :
    IsPullback (infinitySectionBaseChange κ X) (X ↘ Spec (.of κ))
      (projectiveLineProductToLine κ X) (projectiveLine.infinitySection κ) := by
  have houter : IsPullback (𝟙 X) (X ↘ Spec (.of κ)) (X ↘ Spec (.of κ)) (𝟙 (Spec (.of κ))) :=
    IsPullback.of_id_fst
  have houter' : IsPullback (infinitySectionBaseChange κ X ≫ projectiveLineProductProj κ X)
      (X ↘ Spec (.of κ)) (X ↘ Spec (.of κ))
      (projectiveLine.infinitySection κ ≫ (projectiveLine κ ↘ Spec (.of κ))) := by
    rwa [infinitySectionBaseChange_proj, projectiveLine.infinitySection_over]
  have hbot : IsPullback (projectiveLineProductToLine κ X) (projectiveLineProductProj κ X)
      (projectiveLine κ ↘ Spec (.of κ)) (X ↘ Spec (.of κ)) :=
    (isPullback_projectiveLineProduct κ X).flip
  exact (IsPullback.of_bot houter'.flip (infinitySectionBaseChange_toLine κ X).symm hbot).flip

instance instIsClosedImmersionInfinitySectionBaseChange :
    IsClosedImmersion (infinitySectionBaseChange κ X) :=
  MorphismProperty.of_isPullback (isPullback_infinitySectionBaseChange κ X).flip inferInstance

instance instIsOverInfinitySectionBaseChange :
    Scheme.Hom.IsOver (infinitySectionBaseChange κ X) (Spec (.of κ)) :=
  ⟨by rw [← comp_over (projectiveLineProductProj κ X) (Spec (.of κ)), ← Category.assoc,
    infinitySectionBaseChange_proj, Category.id_comp]⟩

private lemma isPullback_affineSpaceOneChart (i : Fin 2) :
    IsPullback (affineSpaceOneChart κ X i)
      (AffineSpace.map (ULift.{u} (Fin 1)) (X ↘ Spec (.of κ)))
      (projectiveLineProductToLine κ X)
      ((affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ i) := by
  have houter : IsPullback (𝔸(ULift.{u} (Fin 1); X) ↘ X)
      (AffineSpace.map (ULift.{u} (Fin 1)) (X ↘ Spec (.of κ)))
      (X ↘ Spec (.of κ)) (𝔸(ULift.{u} (Fin 1); Spec (.of κ)) ↘ Spec (.of κ)) :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin 1)) (X ↘ Spec (.of κ))).flip
  have heq_fst : affineSpaceOneChart κ X i ≫ projectiveLineProductProj κ X =
      𝔸(ULift.{u} (Fin 1); X) ↘ X := by
    dsimp only [affineSpaceOneChart, projectiveLineProductProj]
    exact pullback.lift_fst _ _ _
  have heq_bot :
      ((affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ i) ≫
        (projectiveLine κ ↘ Spec (.of κ)) =
      𝔸(ULift.{u} (Fin 1); Spec (.of κ)) ↘ Spec (.of κ) := by
    rw [Category.assoc, projectiveLine.polynomialChartι_over, Polynomial.algebraMap_eq,
      affineSpaceOneSpecIso_hom_over]
  have houter' : IsPullback (affineSpaceOneChart κ X i ≫ projectiveLineProductProj κ X)
      (AffineSpace.map (ULift.{u} (Fin 1)) (X ↘ Spec (.of κ))) (X ↘ Spec (.of κ))
      (((affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ i) ≫
        (projectiveLine κ ↘ Spec (.of κ))) := by
    rwa [heq_fst, heq_bot]
  have hbot : IsPullback (projectiveLineProductToLine κ X) (projectiveLineProductProj κ X)
      (projectiveLine κ ↘ Spec (.of κ)) (X ↘ Spec (.of κ)) :=
    (isPullback_projectiveLineProduct κ X).flip
  exact (IsPullback.of_bot houter'.flip (affineSpaceOneChart_toLine κ X i).symm hbot).flip

private lemma isOpenImmersion_affineSpaceOneChart (i : Fin 2) :
    IsOpenImmersion (affineSpaceOneChart κ X i) :=
  MorphismProperty.of_isPullback (isPullback_affineSpaceOneChart κ X i).flip inferInstance

instance instIsOpenImmersionAffineSpaceOneToProjectiveLineProduct :
    IsOpenImmersion (affineSpaceOneToProjectiveLineProduct κ X) :=
  isOpenImmersion_affineSpaceOneChart κ X 0

instance instIsOverAffineSpaceOneToProjectiveLineProduct :
    Scheme.Hom.IsOver (affineSpaceOneToProjectiveLineProduct κ X) (Spec (.of κ)) :=
  ⟨by
    rw [← comp_over (projectiveLineProductProj κ X) (Spec (.of κ)), ← Category.assoc,
      affineSpaceOneToProjectiveLineProduct_proj, comp_over]⟩

/-- The closed immersion `i_{∞,X}` and open chart immersion `j_X` have complementary images in
`X ×_κ ℙ¹_κ`. -/
theorem isCompl_range_infinitySectionBaseChange_affineSpaceOne :
    IsCompl (Set.range (infinitySectionBaseChange κ X))
      (Set.range (affineSpaceOneToProjectiveLineProduct κ X)) := by
  have hrange0 :
      Set.range ((affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ 0) =
        Set.range (projectiveLine.polynomialChartι κ 0) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr (affineSpaceOneSpecIso κ).hom.surjective, Set.image_univ]
  have hij_spec : IsCompl (Set.range (projectiveLine.infinitySection κ))
      (Set.range ((affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ 0)) := by
    rw [hrange0, projectiveLine.range_infinitySection]; exact isCompl_compl.symm
  have H_Z := isPullback_infinitySectionBaseChange κ X
  have H_U := isPullback_affineSpaceOneChart κ X 0
  have hri : Set.range (infinitySectionBaseChange κ X) =
      projectiveLineProductToLine κ X ⁻¹' Set.range (projectiveLine.infinitySection κ) := by
    rw [← (infinitySectionBaseChange κ X).isClosedEmbedding.isClosed_range.closure_eq,
      ← Scheme.Hom.support_ker,
      Scheme.IdealSheafData.ker_eq_comap_of_isPullback (projectiveLine.infinitySection κ) H_Z,
      Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
      Scheme.Hom.support_ker,
      (projectiveLine.infinitySection κ).isClosedEmbedding.isClosed_range.closure_eq]
  have hrj : Set.range (affineSpaceOneToProjectiveLineProduct κ X) =
      projectiveLineProductToLine κ X ⁻¹'
        Set.range ((affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ 0) := by
    let j := (affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ 0
    have H_U' : IsPullback ((projectiveLineProductToLine κ X) ⁻¹ᵁ j.opensRange).ι
        ((projectiveLineProductToLine κ X ∣_ j.opensRange) ≫ j.isoOpensRange.inv)
        (projectiveLineProductToLine κ X) j :=
      (isPullback_morphismRestrict (projectiveLineProductToLine κ X) j.opensRange).flip.of_iso
        (Iso.refl _) (Iso.refl _) j.isoOpensRange.symm (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    let e := H_U.isoIsPullback _ _ H_U'
    have he : e.hom ≫ ((projectiveLineProductToLine κ X) ⁻¹ᵁ j.opensRange).ι =
        affineSpaceOneToProjectiveLineProduct κ X :=
      H_U.isoIsPullback_hom_fst _ _ H_U'
    rw [← he, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ, Scheme.Opens.range_ι]
    exact congrArg (projectiveLineProductToLine κ X ⁻¹' ·) (Scheme.Hom.coe_opensRange j)
  rw [hri, hrj]
  exact ⟨Set.disjoint_iff.mpr fun z ⟨hz1, hz2⟩ ↦ Set.disjoint_left.mp hij_spec.disjoint hz1 hz2,
    codisjoint_iff.mpr (Set.ext fun z ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      simpa [Set.mem_preimage] using hij_spec.codisjoint.eq_top.ge
        (Set.mem_univ (projectiveLineProductToLine κ X z))⟩)⟩

end ProductInstances

section IntegralPermanence

private lemma isIntegral_projectiveLineProduct (κ : Type u) [Field κ] (V : Scheme.{u})
    [Scheme.Over V (Spec (.of κ))] [IsIntegral V] :
    IsIntegral (projectiveLineProduct κ V) := by
  let _ : IsIntegral 𝔸(ULift.{u} (Fin 1); V) := inferInstance
  let j₀ := affineSpaceOneChart κ V 0
  let j₁ := affineSpaceOneChart κ V 1
  have _ : IsOpenImmersion j₀ := isOpenImmersion_affineSpaceOneChart κ V 0
  have _ : IsOpenImmersion j₁ := isOpenImmersion_affineSpaceOneChart κ V 1
  have hrange (i : Fin 2) : Set.range (affineSpaceOneChart κ V i) =
      projectiveLineProductToLine κ V ⁻¹' Set.range (projectiveLine.polynomialChartι κ i) := by
    let f := (affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ i
    have H_pb := isPullback_affineSpaceOneChart κ V i
    have H' : IsPullback ((projectiveLineProductToLine κ V) ⁻¹ᵁ f.opensRange).ι
        ((projectiveLineProductToLine κ V ∣_ f.opensRange) ≫ f.isoOpensRange.inv)
        (projectiveLineProductToLine κ V) f :=
      (isPullback_morphismRestrict (projectiveLineProductToLine κ V) f.opensRange).flip.of_iso
        (Iso.refl _) (Iso.refl _) f.isoOpensRange.symm (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    let e := H_pb.isoIsPullback _ _ H'
    have he : e.hom ≫ ((projectiveLineProductToLine κ V) ⁻¹ᵁ f.opensRange).ι =
        affineSpaceOneChart κ V i := H_pb.isoIsPullback_hom_fst _ _ H'
    rw [← he, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ, Scheme.Opens.range_ι]
    have hrf : Set.range f = Set.range (projectiveLine.polynomialChartι κ i) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Set.range_eq_univ.mpr (affineSpaceOneSpecIso κ).hom.surjective, Set.image_univ]
    exact congrArg (projectiveLineProductToLine κ V ⁻¹' ·)
      ((Scheme.Hom.coe_opensRange f).trans hrf)
  have hcover : Set.range j₀ ∪ Set.range j₁ = Set.univ := by
    rw [hrange 0, hrange 1, ← Set.preimage_union,
      projectiveLine.range_polynomialChartι_union_range_polynomialChartι, Set.preimage_univ]
  have hinter : (Set.range j₀ ∩ Set.range j₁).Nonempty := by
    let v₀ : V := Nonempty.some inferInstance
    let w := AffineSpace.coordSection (fun _ : ULift.{u} (Fin 1) ↦ (1 : Γ(V, ⊤))) v₀
    let s₀ := AffineSpace.coordSection (fun _ : ULift.{u} (Fin 1) ↦ (1 : Γ(Spec (.of κ), ⊤)))
    let φ : Spec (.of κ) ⟶ Spec (.of κ[X]) := s₀ ≫ (affineSpaceOneSpecIso κ).hom
    let y₀ : Spec (.of κ) := (V ↘ Spec (.of κ)) v₀
    let q : Spec (.of κ[X]) := φ y₀
    have hw1 : AffineSpace.map (ULift.{u} (Fin 1)) (V ↘ Spec (.of κ)) w = s₀ y₀ := by
      have happ : (V ↘ Spec (.of κ)).appTop ∘
          (fun _ : ULift.{u} (Fin 1) ↦ (1 : Γ(Spec (.of κ), ⊤))) =
          (fun _ : ULift.{u} (Fin 1) ↦ (1 : Γ(V, ⊤))) := funext fun _ ↦ map_one _
      dsimp only [w, s₀, y₀]
      rw [← Scheme.Hom.comp_apply, ← happ, AffineSpace.coordSection_map]; rfl
    have hq₀ : projectiveLineProductToLine κ V (j₀ w) = projectiveLine.polynomialChartι κ 0 q := by
      have hjq : j₀ ≫ projectiveLineProductToLine κ V =
          AffineSpace.map (ULift.{u} (Fin 1)) (V ↘ Spec (.of κ)) ≫
            (affineSpaceOneSpecIso κ).hom ≫ projectiveLine.polynomialChartι κ 0 := by
        dsimp only [j₀, affineSpaceOneChart, projectiveLineProductToLine]
        exact pullback.lift_snd _ _ _
      rw [← Scheme.Hom.comp_apply, hjq, Scheme.Hom.comp_apply, hw1]; rfl
    have hXeq : (affineSpaceOneSpecIso κ).hom.appTop
        ((Scheme.ΓSpecIso (.of κ[X])).inv Polynomial.X) =
        AffineSpace.coord (Spec (.of κ)) (ULift.up 0) := by
      let e1 := AffineSpace.isoOfIsAffine (ULift.{u} (Fin 1)) (Spec (.of κ))
      let eA := (Scheme.ΓSpecIso (.of κ)).commRingCatIsoToRingEquiv
      let e2 : MvPolynomial (ULift.{u} (Fin 1)) Γ(Spec (.of κ), ⊤) ≃+* κ[X] :=
        (MvPolynomial.mapEquiv (ULift.{u} (Fin 1)) eA).trans
          (MvPolynomial.uniqueAlgEquiv κ (ULift.{u} (Fin 1))).toRingEquiv
      change (e1.trans (AlgebraicGeometry.specRingEquivIso e2.symm)).hom.appTop
        ((Scheme.ΓSpecIso (.of κ[X])).inv Polynomial.X) = _
      rw [Iso.trans_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, specRingEquivIso_hom]
      have hsp : (Spec.map (CommRingCat.ofHom e2.symm.toRingHom)).appTop
          ((Scheme.ΓSpecIso (.of κ[X])).inv Polynomial.X) =
          (Scheme.ΓSpecIso (.of _)).inv (e2.symm Polynomial.X) :=
        (ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e2.symm.toRingHom))
          Polynomial.X).symm
      have he2X : e2.symm Polynomial.X = MvPolynomial.X (ULift.up 0) :=
        e2.injective (by rw [e2.apply_symm_apply]; simp [e2])
      rw [hsp, he2X]
      have h1 := ConcreteCategory.congr_hom
        (AffineSpace.isoOfIsAffine_hom_appTop (n := ULift.{u} (Fin 1)) (Spec (.of κ)))
        ((Scheme.ΓSpecIso _).inv (MvPolynomial.X (ULift.up 0)))
      rw [CommRingCat.comp_apply, Iso.inv_hom_id_apply, ConcreteCategory.hom_ofHom,
        ← AffineSpace.globalPolyRingHom_def, AffineSpace.globalPolyRingHom_X] at h1
      change e1.hom.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X (ULift.up 0))) =
        AffineSpace.coord (Spec (.of κ)) (ULift.up 0)
      exact h1
    have hφX : φ.appTop ((Scheme.ΓSpecIso (.of κ[X])).inv Polynomial.X) = 1 := by
      change (s₀ ≫ (affineSpaceOneSpecIso κ).hom).appTop _ = 1
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hXeq,
        AffineSpace.coordSection_appTop_coord]
    have hX_not : Polynomial.X ∉ q.asIdeal := by
      obtain ⟨ψ, hψ⟩ := Spec.map_surjective φ
      have hψX : ψ.hom Polynomial.X = 1 := by
        apply (Scheme.ΓSpecIso (.of κ)).commRingCatIsoToRingEquiv.symm.injective
        change (Scheme.ΓSpecIso (.of κ)).inv (ψ Polynomial.X) =
          (Scheme.ΓSpecIso (.of κ)).inv 1
        rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_inv_naturality ψ,
          CommRingCat.comp_apply, hψ, hφX, map_one]
      intro hmem
      have h1mem : (1 : κ) ∈ y₀.asIdeal := by
        have hq' : q = PrimeSpectrum.comap ψ.hom y₀ := by
          change φ y₀ = _; rw [← hψ]; rfl
        rw [hq'] at hmem
        exact hψX ▸ hmem
      exact y₀.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
    refine ⟨j₀ w, Set.mem_range_self w, ?_⟩
    rw [hrange 1, Set.mem_preimage, hq₀]
    exact (projectiveLine.polynomialChartι_mem_range_iff κ 0 q).mpr hX_not
  have (j : Fin 2) : IsOpenImmersion (affineSpaceOneChart κ V j) :=
    isOpenImmersion_affineSpaceOneChart κ V j
  let 𝒰 : (projectiveLineProduct κ V).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 2) _ (affineSpaceOneChart κ V) fun z ↦ by
      rcases hcover.symm ▸ Set.mem_univ z with hz0 | hz1
      · exact ⟨0, hz0⟩
      · exact ⟨1, hz1⟩
  have _ : ∀ i : 𝒰.I₀, IsReduced (𝒰.X i) := fun _ ↦
    show IsReduced 𝔸(ULift.{u} (Fin 1); V) from inferInstance
  have _ : IsReduced (projectiveLineProduct κ V) := IsReduced.of_openCover _ 𝒰
  obtain ⟨z₀, ⟨a, ha⟩, b, hb⟩ := hinter
  have hinter01 : (j₀ ⁻¹' Set.range j₁).Nonempty := ⟨a, b, hb.trans ha.symm⟩
  have hinter10 : (j₁ ⁻¹' Set.range j₀).Nonempty := ⟨b, a, ha.trans hb.symm⟩
  have hPre : PreirreducibleSpace (projectiveLineProduct κ V) := by
    refine PreirreducibleSpace.of_forall_nonempty_inter fun U₁ U₂ hU₁ hU₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ?_
    have hit (U : Set (projectiveLineProduct κ V)) (hU : IsOpen U) (x : projectiveLineProduct κ V)
        (hx : x ∈ U) : (U ∩ Set.range j₀).Nonempty ∧ (U ∩ Set.range j₁).Nonempty := by
      rcases hcover.symm ▸ Set.mem_univ x with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · obtain ⟨q, hqU, q', hq'⟩ := nonempty_preirreducible_inter (hU.preimage j₀.continuous)
          (j₁.isOpenEmbedding.isOpen_range.preimage j₀.continuous) ⟨p, hx⟩ hinter01
        exact ⟨⟨j₀ p, hx, p, rfl⟩, j₀ q, hqU, q', hq'⟩
      · obtain ⟨q, hqU, q', hq'⟩ := nonempty_preirreducible_inter (hU.preimage j₁.continuous)
          (j₀.isOpenEmbedding.isOpen_range.preimage j₁.continuous) ⟨p, hx⟩ hinter10
        exact ⟨⟨j₁ q, hqU, q', hq'⟩, j₁ p, hx, p, rfl⟩
    obtain ⟨_, hp₁U₁, a₁, rfl⟩ := (hit U₁ hU₁ x₁ hx₁).1
    obtain ⟨_, hp₂U₂, a₂, ha₂⟩ := (hit U₂ hU₂ x₂ hx₂).1
    obtain ⟨b, hb1, hb2⟩ := nonempty_preirreducible_inter (hU₁.preimage j₀.continuous)
      (hU₂.preimage j₀.continuous) ⟨a₁, hp₁U₁⟩ ⟨a₂, show j₀ a₂ ∈ U₂ from ha₂.symm ▸ hp₂U₂⟩
    exact ⟨j₀ b, hb1, hb2⟩
  have hIrr : IrreducibleSpace (projectiveLineProduct κ V) :=
    { toPreirreducibleSpace := hPre, toNonempty := ⟨z₀⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced (projectiveLineProduct κ V)

end IntegralPermanence

end ProductGeometry

/-! ### 2. Homotopy left inverse `CH_{m+1}(𝔸¹_X) →ₗ[ℤ] CH_m(X)` -/

section HomotopyLeftInverse

/-- Intersection-projection linear map `γ ↦ p_{X,*} (c₁(q_X^* 𝒪(1)) ∩ γ)` from
`CH_{m+1}(X ×_κ ℙ¹_κ)` to `CH_m(X)`. -/
noncomputable def homotopyIntersectionMap (κ : Type u) [Field κ] (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    ChowGroup (projectiveLineProduct κ X) (m + 1) →ₗ[ℤ] ChowGroup X m :=
  (chowGroupCongr (by omega : m + 1 - 1 = m)).toLinearMap.comp
    ((properPushforward κ (projectiveLineProductProj κ X) (n := m + 1 - 1)).comp
      (chernOneCapLinear
        (isRatCompatible_pullback_projectiveLine_twistingLineBundleClass κ κ
          (projectiveLineProductToLine κ X) 1 (m + 1))))

/-- Definitional unfolding of `homotopyIntersectionMap`. -/
theorem homotopyIntersectionMap_def (κ : Type u) [Field κ] (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    homotopyIntersectionMap κ X m =
      (chowGroupCongr (by omega : m + 1 - 1 = m)).toLinearMap.comp
        ((properPushforward κ (projectiveLineProductProj κ X) (n := m + 1 - 1)).comp
          (chernOneCapLinear
            (isRatCompatible_pullback_projectiveLine_twistingLineBundleClass κ κ
              (projectiveLineProductToLine κ X) 1 (m + 1)))) := by
  rfl

/-- Evaluation of `homotopyIntersectionMap` on `γ`. -/
@[simp, grind =]
theorem homotopyIntersectionMap_apply (κ : Type u) [Field κ] (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ)
    (γ : ChowGroup (projectiveLineProduct κ X) (m + 1)) :
    homotopyIntersectionMap κ X m γ =
      chowGroupCongr (by omega : m + 1 - 1 = m)
        (properPushforward κ (projectiveLineProductProj κ X)
          (LineBundleClass.chernOneCap
            (isRatCompatible_pullback_projectiveLine_twistingLineBundleClass κ κ
              (projectiveLineProductToLine κ X) 1 (m + 1)) γ)) := by
  rw [homotopyIntersectionMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    chernOneCapLinear_apply]

/-- `homotopyIntersectionMap` vanishes on the image of `i_{∞,X,*}`. -/
theorem homotopyIntersectionMap_pushforwardLinear_infinitySectionBaseChange
    (κ : Type u) [Field κ] (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) (β : ChowGroup X (m + 1)) :
    homotopyIntersectionMap κ X m
      (pushforwardLinear (infinitySectionBaseChange κ X) (m + 1) β) = 0 := by
  let qX := projectiveLineProductToLine κ X
  let pX := projectiveLineProductProj κ X
  let iX := infinitySectionBaseChange κ X
  have hq : LineBundleClass.IsRatCompatible κ
      (LineBundleClass.pullback qX
        (IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1)) (m + 1) :=
    isRatCompatible_pullback_projectiveLine_twistingLineBundleClass κ κ qX 1 (m + 1)
  have hpull1 : LineBundleClass.pullback iX
      (LineBundleClass.pullback qX
        (IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1)) = 1 := by
    rw [LineBundleClass.pullback_comp, infinitySectionBaseChange_toLine,
      ← LineBundleClass.pullback_comp]
    have hsub : Subsingleton (LineBundleClass (Spec (.of κ))) :=
      LineBundleClass.subsingleton_spec_of_isGCDMonoid κ
    rw [Subsingleton.elim
      (LineBundleClass.pullback (projectiveLine.infinitySection κ)
        (IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1)) 1,
      LineBundleClass.pullback_one]
  have hiq : LineBundleClass.IsRatCompatible κ
      (LineBundleClass.pullback iX
        (LineBundleClass.pullback qX
          (IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1))) (m + 1) := by
    rw [hpull1]; exact LineBundleClass.isRatCompatible_one κ (m + 1)
  have hzero : LineBundleClass.chernOneCap hiq β = 0 := by
    obtain ⟨α, rfl⟩ := cycleClass_surjective β
    rw [LineBundleClass.chernOneCap_cycleClass, hpull1, LineBundleClass.intersectCycle_one]
  rw [homotopyIntersectionMap_apply, ← properPushforward_eq_pushforward κ iX,
    ← properPushforward_chernOneCap κ iX hq hiq β, hzero, map_zero, map_zero, map_zero]

/-- Over a field `κ`, `𝔸(n; X)` is locally of finite type over `Spec κ` whenever `n` is finite
and `X` is locally of finite type over `Spec κ`. -/
theorem locallyOfFiniteType_affineSpace_toBase (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r) (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] :
    LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) := by
  have : Smooth (𝔸(n; X) ↘ X) :=
    have := AffineSpace.smoothOfRelativeDimension_of_card_eq X hn
    SmoothOfRelativeDimension.smooth r (𝔸(n; X) ↘ X)
  have : LocallyOfFiniteType (𝔸(n; X) ↘ X) := inferInstance
  rw [← comp_over (𝔸(n; X) ↘ X) (Spec (.of κ))]
  exact MorphismProperty.comp_mem _ (𝔸(n; X) ↘ X) (X ↘ Spec (.of κ)) inferInstance inferInstance

/-- The homotopy left inverse `CH_{m+1}(𝔸¹_X) →ₗ[ℤ] CH_m(X)` obtained by descending
`homotopyIntersectionMap` across Chow localization for `i_{∞,X}` and `j_X`. -/
noncomputable def homotopyLeftInverse (κ : Type u) [Field κ] (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    ChowGroup 𝔸(ULift.{u} (Fin 1); X) (m + 1) →ₗ[ℤ] ChowGroup X m :=
  let _ : LocallyOfFiniteType (𝔸(ULift.{u} (Fin 1); X) ↘ Spec (.of κ)) :=
    locallyOfFiniteType_affineSpace_toBase κ (ULift.{u} (Fin 1))
      ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin 1)) X
  (Submodule.liftQ (LinearMap.range (pushforwardLinear (infinitySectionBaseChange κ X) (m + 1)))
    (homotopyIntersectionMap κ X m) (by
      rintro _ ⟨β, rfl⟩
      exact homotopyIntersectionMap_pushforwardLinear_infinitySectionBaseChange κ X m β)).comp
    (quotientRangePushforwardLinearEquiv κ (infinitySectionBaseChange κ X)
      (affineSpaceOneToProjectiveLineProduct κ X)
      (isCompl_range_infinitySectionBaseChange_affineSpaceOne κ X) (m + 1)).symm.toLinearMap

/-- Applying `homotopyLeftInverse` after open restriction `j_X^*` recovers
`homotopyIntersectionMap`. -/
@[grind =]
theorem homotopyLeftInverse_openPullbackLinear (κ : Type u) [Field κ] (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    [LocallyOfFiniteType (𝔸(ULift.{u} (Fin 1); X) ↘ Spec (.of κ))] (m : ℤ)
    (γ : ChowGroup (projectiveLineProduct κ X) (m + 1)) :
    homotopyLeftInverse κ X m
      (openPullbackLinear κ (affineSpaceOneToProjectiveLineProduct κ X) (m + 1) γ) =
      homotopyIntersectionMap κ X m γ := by
  dsimp only [homotopyLeftInverse, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← quotientRangePushforwardLinearEquiv_mk κ (infinitySectionBaseChange κ X)
    (affineSpaceOneToProjectiveLineProduct κ X)
    (isCompl_range_infinitySectionBaseChange_affineSpaceOne κ X) (m + 1) γ,
    LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]

private lemma pushforwardLinear_chowGroupCongr {Z X : Scheme.{u}}
    [IsLocallyNoetherian Z] [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]
    {m n : ℤ} (h : m = n) (α : ChowGroup Z m) :
    pushforwardLinear i n (chowGroupCongr h α) = chowGroupCongr h (pushforwardLinear i m α) := by
  subst h; simp

private lemma homotopyLeftInverse_flatPullback_prime (κ : Type u) [Field κ] (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] {m : ℤ} {x : X} (hx : x ∈ pointsOfDimension X m) :
    have : PureRelativeDimension 1 (𝔸(ULift.{u} (Fin 1); X) ↘ X) :=
      pureRelativeDimension_affineSpace_fin 1 X
    have : LocallyOfFiniteType (𝔸(ULift.{u} (Fin 1); X) ↘ Spec (.of κ)) :=
      locallyOfFiniteType_affineSpace_toBase κ (ULift.{u} (Fin 1))
        ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin 1)) X
    homotopyLeftInverse κ X m
      (chowGroupCongr (by omega : m + (1 : ℕ) = m + 1)
        (flatPullback κ 1 (𝔸(ULift.{u} (Fin 1); X) ↘ X)
          (cycleClass ⟨AlgebraicCycle.primeCycle x,
            AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩))) =
      cycleClass ⟨AlgebraicCycle.primeCycle x,
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩ := by
  intro _ _
  let I_x := Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  let V := I_x.subscheme
  let i : V ⟶ X := I_x.subschemeι
  have _ : IsIntegral V := inferInstance
  have _ : IsClosedImmersion i := inferInstance
  have _ : AlgebraicGeometry.IsNoetherian V := isNoetherian_of_closedImmersion i
  let _ : Scheme.Over V (Spec (.of κ)) := ⟨i ≫ (X ↘ Spec (.of κ))⟩
  have _ : Scheme.Hom.IsOver i (Spec (.of κ)) := ⟨rfl⟩
  have _ : LocallyOfFiniteType (V ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ i (X ↘ Spec (.of κ)) inferInstance inferInstance
  have hgenV : i (genericPoint V) = x :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton x
  have hV_mem : genericPoint V ∈ pointsOfDimension V m := by
    rw [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height i, hgenV,
      ← mem_pointsOfDimension]
    exact hx
  have hV_dim : ∀ v : V, Order.coheight v = 0 → v ∈ pointsOfDimension V m := fun v hv ↦ by
    rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hv)]
    exact hV_mem
  have hα_eq : cycleClass ⟨AlgebraicCycle.primeCycle x,
      AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩ =
      pushforwardLinear i m (fundamentalClass V hV_dim) := by
    rw [pushforwardLinear_apply, fundamentalClass_eq_primeCycle_of_isIntegral,
      ChowGroup.pushforward_cycleClass]
    congr 1; apply Subtype.ext
    rw [coe_cyclesPushforward, AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion, hgenV]
  let AX := 𝔸(ULift.{u} (Fin 1); X)
  let AV := 𝔸(ULift.{u} (Fin 1); V)
  let πX := AX ↘ X
  let πV := AV ↘ V
  let iA : AV ⟶ AX := AffineSpace.map (ULift.{u} (Fin 1)) i
  have H_A : IsPullback iA πV πX i := AffineSpace.isPullback_map (n := ULift.{u} (Fin 1)) i
  have _ : IsClosedImmersion iA := MorphismProperty.of_isPullback H_A.flip inferInstance
  have _ : PureRelativeDimension 1 πV := pureRelativeDimension_affineSpace_fin 1 V
  have _ : LocallyOfFiniteType (AV ↘ Spec (.of κ)) :=
    locallyOfFiniteType_affineSpace_toBase κ (ULift.{u} (Fin 1))
      ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin 1)) V
  have _ : Scheme.Hom.IsOver iA (Spec (.of κ)) := ⟨by
    rw [← comp_over πX (Spec (.of κ)), ← comp_over πV (Spec (.of κ)),
      ← Category.assoc, H_A.w, Category.assoc]
    rfl⟩
  have _ : IsIntegral AV := inferInstance
  have hAV_dim : ∀ y : AV, Order.coheight y = 0 → y ∈ pointsOfDimension AV (m + (1 : ℕ)) :=
    fun y hy ↦ mem_pointsOfDimension_of_coheight_eq_zero_of_flat κ 1 πV hy
      (hV_dim (πV y) (((Scheme.Hom.coheight_eq_zero_iff_of_flat πV y).mp hy).1))
  let PX := projectiveLineProduct κ X; let PV := projectiveLineProduct κ V
  let pX := projectiveLineProductProj κ X; let pV := projectiveLineProductProj κ V
  let qX := projectiveLineProductToLine κ X; let qV := projectiveLineProductToLine κ V
  let jX := affineSpaceOneToProjectiveLineProduct κ X
  let jV := affineSpaceOneToProjectiveLineProduct κ V
  have H_PX := isPullback_projectiveLineProduct κ X
  have H_PV := isPullback_projectiveLineProduct κ V
  let iP : PV ⟶ PX := H_PX.lift (pV ≫ i) qV (by
    rw [Category.assoc, comp_over i (Spec (.of κ)), H_PV.w])
  have hiP_proj : iP ≫ pX = pV ≫ i := H_PX.lift_fst _ _ _
  have hiP_toLine : iP ≫ qX = qV := H_PX.lift_snd _ _ _
  have H_P : IsPullback iP pV pX i := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hiP_proj) ?_
    refine PullbackCone.IsLimit.mk _
      (fun s ↦ H_PV.lift s.snd (s.fst ≫ qX) (by
        rw [← comp_over i (Spec (.of κ)), ← Category.assoc, ← s.condition, Category.assoc,
          H_PX.w, Category.assoc]))
      (fun s ↦ H_PX.hom_ext
        (by rw [Category.assoc, hiP_proj, ← Category.assoc, H_PV.lift_fst, s.condition])
        (by rw [Category.assoc, hiP_toLine, H_PV.lift_snd]))
      (fun s ↦ H_PV.lift_fst _ _ _)
      (fun s m hm1 hm2 ↦ H_PV.hom_ext (hm2.trans (H_PV.lift_fst _ _ _).symm)
        (by
          change m ≫ qV = _
          rw [← hiP_toLine, ← Category.assoc, hm1]
          exact (H_PV.lift_snd _ _ _).symm))
  have _ : IsClosedImmersion iP := MorphismProperty.of_isPullback H_P.flip inferInstance
  have _ : Scheme.Hom.IsOver iP (Spec (.of κ)) := ⟨by
    rw [← comp_over pX (Spec (.of κ)), ← comp_over pV (Spec (.of κ)),
      ← Category.assoc, hiP_proj, Category.assoc]; rfl⟩
  have _ : IsIntegral PV := isIntegral_projectiveLineProduct κ V
  have hPV_dim : ∀ z : PV, Order.coheight z = 0 → z ∈ pointsOfDimension PV (m + 1) := by
    intro z hz
    simpa using mem_pointsOfDimension_of_coheight_eq_zero_of_flat κ 1 pV hz
      (hV_dim (pV z) (((Scheme.Hom.coheight_eq_zero_iff_of_flat pV z).mp hz).1))
  have hcomm_open : iA ≫ jX = jV ≫ iP := by
    refine H_PX.hom_ext ?_ ?_
    · rw [Category.assoc, affineSpaceOneToProjectiveLineProduct_proj, H_A.w,
        Category.assoc, hiP_proj, ← Category.assoc, affineSpaceOneToProjectiveLineProduct_proj]
    · rw [Category.assoc, Category.assoc, hiP_toLine]
      dsimp only [jX, jV, affineSpaceOneToProjectiveLineProduct]
      rw [affineSpaceOneChart_toLine, affineSpaceOneChart_toLine, ← Category.assoc iA]
      have hmap : iA ≫ AffineSpace.map (ULift.{u} (Fin 1)) (X ↘ Spec (.of κ)) =
          AffineSpace.map (ULift.{u} (Fin 1)) (V ↘ Spec (.of κ)) := by
        dsimp only [iA]; rw [← AffineSpace.map_comp]; rfl
      rw [hmap]
  have H_open : IsPullback jV iA iP jX := by
    have H_outer : IsPullback iA (jV ≫ pV) (jX ≫ pX) i := by
      rwa [affineSpaceOneToProjectiveLineProduct_proj, affineSpaceOneToProjectiveLineProduct_proj]
    exact (IsPullback.of_bot H_outer hcomm_open H_P).flip
  have hflat : chowGroupCongr (by omega : m + (1 : ℕ) = m + 1)
      (flatPullback κ 1 πX (pushforwardLinear i m (fundamentalClass V hV_dim))) =
      openPullbackLinear κ jX (m + 1)
        (pushforwardLinear iP (m + 1) (fundamentalClass PV hPV_dim)) := by
    rw [flatPullback_pushforwardLinear_of_isPullback κ 1 i πX H_A.flip,
      flatPullback_fundamentalClass_of_isIntegral κ 1 πV hV_dim hAV_dim,
      ← pushforwardLinear_chowGroupCongr,
      openPullbackLinear_pushforwardLinear_of_isPullback κ iP jX H_open
        (fundamentalClass PV hPV_dim)]
    congr 1
    have hgen_jV : jV (genericPoint AV) = genericPoint PV :=
      TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (by
        rw [← Order.coheight_eq_zero, coheight_eq_of_isOpenImmersion jV, Order.coheight_eq_zero]
        exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint)
    rw [openPullbackLinear_apply, fundamentalClass_eq_primeCycle_of_isIntegral,
      fundamentalClass_eq_primeCycle_of_isIntegral, chowGroupCongr_cycleClass,
      ChowGroup.openPullback_cycleClass]
    congr 1; apply Subtype.ext; ext u
    rw [coe_cyclesOfDimensionCongr, cyclesOpenPullback_apply]
    by_cases hu : u = genericPoint AV
    · subst hu; rw [hgen_jV, AlgebraicCycle.primeCycle_apply_self,
        AlgebraicCycle.primeCycle_apply_self]
    · have hne : jV u ≠ genericPoint PV := fun h ↦
        hu (jV.isOpenEmbedding.injective (h.trans hgen_jV.symm))
      rw [AlgebraicCycle.primeCycle_apply_of_ne hne, AlgebraicCycle.primeCycle_apply_of_ne hu]
  rw [hα_eq, hflat, homotopyLeftInverse_openPullbackLinear, homotopyIntersectionMap_apply]
  have hIinf := isEffectiveCartier_ker_infinitySection κ
  have hIX : (infinitySectionBaseChange κ X).ker.IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
      (isPullback_infinitySectionBaseChange κ X)]
    exact hIinf.comap qX
  have hIX_comap : ((infinitySectionBaseChange κ X).ker.comap iP).IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
        (isPullback_infinitySectionBaseChange κ X),
      ← Scheme.IdealSheafData.comap_comp, hiP_toLine]
    exact hIinf.comap qV
  have hpic_eq : LineBundleClass.pullback qX
      (IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1) =
      (LineBundleClass.mk hIX.toInvertibleSheaf)⁻¹ := by
    have hpull_ker : LineBundleClass.pullback qX
        (LineBundleClass.mk hIinf.toInvertibleSheaf) =
        LineBundleClass.mk hIX.toInvertibleSheaf := by
      have h1 := hIinf.pullback_mk_toInvertibleSheaf (g := qX) (by
        rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
          (isPullback_infinitySectionBaseChange κ X)]
        exact hIX)
      exact h1.trans (TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_congr _ hIX
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
          (isPullback_infinitySectionBaseChange κ X)).symm)
    rw [mk_toInvertibleSheaf_ker_infinitySection, LineBundleClass.pullback_inv, inv_eq_iff_eq_inv]
      at hpull_ker
    exact hpull_ker
  have hPV_mem : genericPoint PV ∈ pointsOfDimension PV (m + 1) :=
    hPV_dim (genericPoint PV) (Order.coheight_eq_zero.mpr
      TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint)
  have hcyc_push : pushforwardLinear iP (m + 1) (fundamentalClass PV hPV_dim) =
      cycleClass ⟨AlgebraicCycle.ofIntegralSubscheme iP, by
        rw [AlgebraicCycle.ofIntegralSubscheme_eq_primeCycle iP,
          AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff, mem_pointsOfDimension,
          Scheme.Hom.height_apply_eq_height iP, ← mem_pointsOfDimension]
        exact hPV_mem⟩ := by
    rw [pushforwardLinear_apply, fundamentalClass_eq_primeCycle_of_isIntegral,
      ChowGroup.pushforward_cycleClass]
    congr 1; apply Subtype.ext; dsimp only
    rw [coe_cyclesPushforward, AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion,
      AlgebraicCycle.ofIntegralSubscheme_eq_primeCycle]
  have hcap : LineBundleClass.chernOneCap
      (isRatCompatible_pullback_projectiveLine_twistingLineBundleClass κ κ qX 1 (m + 1))
      (pushforwardLinear iP (m + 1) (fundamentalClass PV hPV_dim)) =
      cycleClass (cyclesPushforward iP ⟨AlgebraicCycle.subschemeCycle
        ((infinitySectionBaseChange κ X).ker.comap iP),
        hIX_comap.subschemeCycle_mem_cyclesOfDimension κ iP hPV_mem⟩) := by
    rw [hcyc_push, LineBundleClass.chernOneCap_cycleClass, hpic_eq,
      LineBundleClass.intersectCycle_ofIntegralSubscheme κ iP _ hPV_mem]
    exact LineBundleClass.intersectIntegralSubscheme_inv_mk_toInvertibleSheaf κ iP hIX hIX_comap
      hPV_mem
  have hsub_eq : AlgebraicCycle.subschemeCycle ((infinitySectionBaseChange κ X).ker.comap iP) =
      AlgebraicCycle.map (infinitySectionBaseChange κ V) height height
        (AlgebraicCycle.fundamentalCycle V) := by
    have hkerV : (infinitySectionBaseChange κ X).ker.comap iP =
        (infinitySectionBaseChange κ V).ker := by
      rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
          (isPullback_infinitySectionBaseChange κ X),
        ← Scheme.IdealSheafData.comap_comp, hiP_toLine,
        ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
          (isPullback_infinitySectionBaseChange κ V)]
    rw [hkerV, AlgebraicCycle.subschemeCycle_def]
    let iV := infinitySectionBaseChange κ V
    let _ : iV.image.Over (Spec (.of κ)) := ⟨iV.ker.subschemeι ≫ (PV ↘ Spec (.of κ))⟩
    have _ : iV.ker.subschemeι.IsOver (Spec (.of κ)) := ⟨rfl⟩
    have _ : iV.toImage.IsOver (Spec (.of κ)) := ⟨by
      change iV.toImage ≫ iV.ker.subschemeι ≫ (PV ↘ Spec (.of κ)) = _
      rw [← Category.assoc, iV.toImage_imageι, comp_over]⟩
    have _ : LocallyOfFiniteType (iV.image ↘ Spec (.of κ)) :=
      MorphismProperty.comp_mem _ iV.ker.subschemeι (PV ↘ Spec (.of κ))
        inferInstance inferInstance
    have _ : IsLocallyNoetherian iV.image :=
      LocallyOfFiniteType.isLocallyNoetherian iV.ker.subschemeι
    rw [← AlgebraicCycle.map_height_fundamentalCycle_of_isIso iV.toImage,
      ← AlgebraicCycle.map_height_comp κ iV.toImage iV.ker.subschemeι]
    convert rfl
    exact (iV.toImage_imageι).symm
  rw [hcap, properPushforward_cycleClass, chowGroupCongr_cycleClass, ← hα_eq]
  congr 1; apply Subtype.ext
  rw [coe_cyclesOfDimensionCongr, coe_cyclesMap, coe_cyclesPushforward]
  dsimp only
  rw [hsub_eq, ← AlgebraicCycle.map_height_comp κ (infinitySectionBaseChange κ V) iP,
    ← AlgebraicCycle.map_height_comp κ ((infinitySectionBaseChange κ V) ≫ iP) pX]
  convert (by
    rw [AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral,
      AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion, hgenV] :
    AlgebraicCycle.map i height height (AlgebraicCycle.fundamentalCycle V) =
      AlgebraicCycle.primeCycle x)
  rw [Category.assoc, hiP_proj, ← Category.assoc, infinitySectionBaseChange_proj, Category.id_comp]

/-- **Main homotopy retraction:** for any Noetherian `κ`-scheme `X` locally of finite type,
`homotopyLeftInverse κ X m` is a left inverse to flat pullback along `𝔸¹_X ↘ X`. -/
theorem homotopyLeftInverse_flatPullback (κ : Type u) [Field κ] (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) (α : ChowGroup X m) :
    have : PureRelativeDimension 1 (𝔸(ULift.{u} (Fin 1); X) ↘ X) :=
      pureRelativeDimension_affineSpace_fin 1 X
    have : LocallyOfFiniteType (𝔸(ULift.{u} (Fin 1); X) ↘ Spec (.of κ)) :=
      locallyOfFiniteType_affineSpace_toBase κ (ULift.{u} (Fin 1))
        ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin 1)) X
    homotopyLeftInverse κ X m
      (chowGroupCongr (by omega : m + (1 : ℕ) = m + 1)
        (flatPullback κ 1 (𝔸(ULift.{u} (Fin 1); X) ↘ X) α)) = α := by
  intro _ _
  have hcomp :
      ((homotopyLeftInverse κ X m).comp
        ((chowGroupCongr (by omega : m + (1 : ℕ) = m + 1)).toLinearMap.comp
          (flatPullback κ 1 (𝔸(ULift.{u} (Fin 1); X) ↘ X) (m := m)))) = LinearMap.id := by
    refine linearHom_ext ?_
    ext β
    obtain ⟨S, hS, hβ⟩ := TauCeti.AlgebraicGeometry.Chow.exists_finset_eq_sum_primeCycle β
    simp only [LinearMap.comp_apply, cycleClassLinear_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply]
    conv_lhs => rw [hβ, map_sum, map_sum, map_sum, map_sum]
    conv_rhs => rw [hβ, map_sum]
    simp only [map_zsmul]
    refine Finset.sum_congr rfl fun s hs ↦ congrArg ((β : AlgebraicCycle X ℤ) s.1 • ·) ?_
    exact homotopyLeftInverse_flatPullback_prime κ X (hS s.1 s.2)
  exact LinearMap.congr_fun hcomp α

end HomotopyLeftInverse

/-! ### 3. Homotopy invariance for arbitrary finite-rank relative affine spaces and witnesses -/

section HomotopyInvariance

private lemma flatPullback_injective_affineSpace (κ : Type u) [Field κ] (r : ℕ) :
    ∀ (n : Type u) [Finite n] (_ : Nat.card n = r) (X : Scheme.{u})
      [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
      [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ),
      have : PureRelativeDimension r (𝔸(n; X) ↘ X) := pureRelativeDimension_affineSpace n ‹_› X
      have : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) :=
        locallyOfFiniteType_affineSpace_toBase κ n ‹_› X
      Function.Injective (flatPullback κ r (𝔸(n; X) ↘ X) (m := m)) := by
  induction r with
  | zero =>
    intro n _ hn X _ _ _ m _ _
    have : IsEmpty n := (Nat.card_eq_zero.mp hn).resolve_right (not_infinite_iff_finite.mpr ‹_›)
    let e := AffineSpace.emptyIso n X
    have _ : IsIso (𝔸(n; X) ↘ X) := inferInstanceAs (IsIso e.hom)
    have _ : Scheme.Hom.IsOver e.inv (Spec (.of κ)) := ⟨by
      rw [← comp_over (𝔸(n; X) ↘ X) (Spec (.of κ)), ← Category.assoc]
      change (e.inv ≫ e.hom) ≫ _ = _
      rw [e.inv_hom_id, Category.id_comp]⟩
    have hcomp := LinearMap.ext_iff.mp
      (flatPullback_comp κ 0 0 e.inv (𝔸(n; X) ↘ X) (m := m))
    intro α₁ α₂ hα
    have h1 := hcomp α₁
    have h2 := hcomp α₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
    have heid : e.inv ≫ (𝔸(n; X) ↘ X) = 𝟙 X := e.inv_hom_id
    have hid1 : flatPullback κ (0 + 0) (e.inv ≫ (𝔸(n; X) ↘ X)) α₁ =
        chowGroupCongr (by omega : m = m + ↑(0 + 0)) α₁ := by
      have hid := LinearMap.congr_fun (flatPullback_id κ (X := X) (m := m)) α₁
      simp only [LinearEquiv.coe_coe] at hid
      simpa [heid] using hid
    have hid2 : flatPullback κ (0 + 0) (e.inv ≫ (𝔸(n; X) ↘ X)) α₂ =
        chowGroupCongr (by omega : m = m + ↑(0 + 0)) α₂ := by
      have hid := LinearMap.congr_fun (flatPullback_id κ (X := X) (m := m)) α₂
      simp only [LinearEquiv.coe_coe] at hid
      simpa [heid] using hid
    rw [hid1, hα] at h1
    rw [hid2] at h2
    exact (chowGroupCongr (by omega : m = m + ↑(0 + 0))).injective (h1.trans h2.symm)
  | succ r ih =>
    intro n _ hn X _ _ _ m _ _
    let _ : Fintype n := Fintype.ofFinite n
    let n₁ := ULift.{u} (Fin r); let n₂ := ULift.{u} (Fin 1)
    have hcard : Fintype.card n = Fintype.card (n₁ ⊕ n₂) := by
      simpa [n₁, n₂, Nat.card_eq_fintype_card, Fintype.card_sum] using hn
    let eqv : n ≃ n₁ ⊕ n₂ := Fintype.equivOfCardEq hcard
    let A := 𝔸(n; X); let A₁ := 𝔸(n₁; X); let A₂ := 𝔸(n₂; A₁)
    let π := A ↘ X; let π₁ := A₁ ↘ X; let π₂ := A₂ ↘ A₁
    let e : A₂ ≅ A := (AffineSpace.sumIso n₁ n₂ X).trans (AffineSpace.reindexIso eqv.symm X)
    have he : e.hom ≫ π = π₂ ≫ π₁ := by
      rw [Iso.trans_hom, Category.assoc, AffineSpace.reindexIso_hom_over,
        AffineSpace.sumIso_hom, AffineSpace.sumIsoHom_over]
    have _ : AlgebraicGeometry.IsNoetherian A₁ := AffineSpace.isNoetherian_of_finite n₁ X
    have _ : AlgebraicGeometry.IsNoetherian A₂ := AffineSpace.isNoetherian_of_finite n₂ A₁
    have hn₁ : Nat.card n₁ = r := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)
    have hn₂ : Nat.card n₂ = 1 := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 1)
    have _ : PureRelativeDimension r π₁ := pureRelativeDimension_affineSpace n₁ hn₁ X
    have _ : PureRelativeDimension 1 π₂ := pureRelativeDimension_affineSpace n₂ hn₂ A₁
    have _ : LocallyOfFiniteType (A₁ ↘ Spec (.of κ)) :=
      locallyOfFiniteType_affineSpace_toBase κ n₁ hn₁ X
    have _ : LocallyOfFiniteType (A₂ ↘ Spec (.of κ)) :=
      locallyOfFiniteType_affineSpace_toBase κ n₂ hn₂ A₁
    have _ : Flat (π₂ ≫ π₁) := MorphismProperty.comp_mem _ π₂ π₁ inferInstance inferInstance
    have _ : PureRelativeDimension (1 + r) (π₂ ≫ π₁) := by
      rw [← he]
      have _ : PureRelativeDimension (1 + r) π := by
        simpa [add_comm] using ‹PureRelativeDimension (r + 1) π›
      exact MorphismProperty.RespectsIso.precomp (@PureRelativeDimension.{u} (1 + r))
        e.hom π inferInstance
    have _ : PureRelativeDimension (0 + (r + 1)) (e.hom ≫ π) := by
      rw [he]; simpa [add_comm] using ‹PureRelativeDimension (1 + r) (π₂ ≫ π₁)›
    have _ : PureRelativeDimension 0 e.hom := inferInstance
    have _ : Scheme.Hom.IsOver e.hom (Spec (.of κ)) := ⟨by
      rw [← comp_over π (Spec (.of κ)), ← Category.assoc, he,
        ← comp_over π₂ (Spec (.of κ)), Category.assoc, comp_over π₁ (Spec (.of κ))]⟩
    have hcomp₁ := LinearMap.congr_fun (flatPullback_comp κ 0 (r + 1) e.hom π (m := m))
    have hcomp₂ := LinearMap.congr_fun (flatPullback_comp κ 1 r π₂ π₁ (m := m))
    have hinj₁ : Function.Injective (flatPullback κ r π₁ (m := m)) := ih n₁ hn₁ X m
    have hinj₂ : Function.Injective (flatPullback κ 1 π₂ (m := m + r)) := fun a b hab ↦ by
      have hl := congrArg (fun c ↦ homotopyLeftInverse κ A₁ (m + r)
        (chowGroupCongr (by omega : (m + r) + (1 : ℕ) = (m + r) + 1) c)) hab
      rwa [homotopyLeftInverse_flatPullback, homotopyLeftInverse_flatPullback] at hl
    intro α₁ α₂ hα
    have h1 := hcomp₁ α₁; have h2 := hcomp₁ α₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
    have h_eq : flatPullback κ (0 + (r + 1)) (e.hom ≫ π) α₁ =
        flatPullback κ (0 + (r + 1)) (e.hom ≫ π) α₂ := by rw [h1, h2, hα]
    have heq' : flatPullback κ (1 + r) (π₂ ≫ π₁) α₁ =
        flatPullback κ (1 + r) (π₂ ≫ π₁) α₂ := by
      have he1 : flatPullback κ (1 + r) (π₂ ≫ π₁) α₁ =
          chowGroupCongr (by omega : m + ↑(0 + (r + 1)) = m + ↑(1 + r))
            (flatPullback κ (0 + (r + 1)) (e.hom ≫ π) α₁) := by
        obtain ⟨c, rfl⟩ := cycleClass_surjective α₁
        rw [flatPullback_cycleClass, flatPullback_cycleClass, chowGroupCongr_cycleClass]
        congr 1; apply Subtype.ext
        rw [coe_cyclesOfDimensionCongr, coe_cyclesFlatPullback, coe_cyclesFlatPullback, he]
      have he2 : flatPullback κ (1 + r) (π₂ ≫ π₁) α₂ =
          chowGroupCongr (by omega : m + ↑(0 + (r + 1)) = m + ↑(1 + r))
            (flatPullback κ (0 + (r + 1)) (e.hom ≫ π) α₂) := by
        obtain ⟨c, rfl⟩ := cycleClass_surjective α₂
        rw [flatPullback_cycleClass, flatPullback_cycleClass, chowGroupCongr_cycleClass]
        congr 1; apply Subtype.ext
        rw [coe_cyclesOfDimensionCongr, coe_cyclesFlatPullback, coe_cyclesFlatPullback, he]
      rw [he1, he2, h_eq]
    have hc1 := hcomp₂ α₁; have hc2 := hcomp₂ α₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc1 hc2
    rw [hc1, hc2] at heq'
    exact hinj₁ (hinj₂ ((chowGroupCongr _).injective heq'))

/-- **Homotopy invariance (`flatPullback` bijectivity, Fulton Theorem 3.3):**
for any finite index type `n` with `Nat.card n = r` and any Noetherian `κ`-scheme `X` locally of
finite type, flat pullback along `𝔸(n; X) ↘ X` is bijective on `CH_m(X) → CH_{m + r}(𝔸(n; X))`. -/
theorem flatPullback_bijective_affineSpace (κ : Type u) [Field κ] (n : Type u) [Finite n]
    {r : ℕ} (hn : Nat.card n = r) {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    have : PureRelativeDimension r (𝔸(n; X) ↘ X) := pureRelativeDimension_affineSpace n hn X
    have : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) :=
      locallyOfFiniteType_affineSpace_toBase κ n hn X
    Function.Bijective (flatPullback κ r (𝔸(n; X) ↘ X) (m := m)) :=
  ⟨flatPullback_injective_affineSpace κ r n hn X m,
    flatPullback_surjective_affineSpace κ n hn m⟩

/-- **Homotopy invariance isomorphism (`CH_*`):**
`CH_m(X) ≃ₗ[ℤ] CH_{m + r}(𝔸(n; X))` induced by flat pullback along `𝔸(n; X) ↘ X`. -/
noncomputable def homotopyEquivAffineSpace (κ : Type u) [Field κ] (n : Type u) [Finite n]
    {r : ℕ} (hn : Nat.card n = r) (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    ChowGroup X m ≃ₗ[ℤ] ChowGroup 𝔸(n; X) (m + r) :=
  let _ : PureRelativeDimension r (𝔸(n; X) ↘ X) := pureRelativeDimension_affineSpace n hn X
  let _ : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) :=
    locallyOfFiniteType_affineSpace_toBase κ n hn X
  LinearEquiv.ofBijective (flatPullback κ r (𝔸(n; X) ↘ X) (m := m))
    (flatPullback_bijective_affineSpace κ n hn m)

/-- Evaluation of `homotopyEquivAffineSpace` via flat pullback. -/
@[simp, grind =]
theorem homotopyEquivAffineSpace_apply (κ : Type u) [Field κ] (n : Type u) [Finite n]
    {r : ℕ} (hn : Nat.card n = r) (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ)
    (α : ChowGroup X m) :
    homotopyEquivAffineSpace κ n hn X m α =
      (have : PureRelativeDimension r (𝔸(n; X) ↘ X) := pureRelativeDimension_affineSpace n hn X
       have : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) :=
         locallyOfFiniteType_affineSpace_toBase κ n hn X
       flatPullback κ r (𝔸(n; X) ↘ X) α) := by
  rfl

/-- **Rational homotopy invariance isomorphism (`CH_*(-)_ℚ`):**
`CH_m(X)_ℚ ≃ₗ[ℚ] CH_{m + r}(𝔸(n; X))_ℚ` induced by rational flat pullback along `𝔸(n; X) ↘ X`. -/
noncomputable def rationalHomotopyEquivAffineSpace (κ : Type u) [Field κ] (n : Type u) [Finite n]
    {r : ℕ} (hn : Nat.card n = r) (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    rationalChowGroup X m ≃ₗ[ℚ] rationalChowGroup 𝔸(n; X) (m + r) :=
  LinearEquiv.baseChange ℤ ℚ _ _ (homotopyEquivAffineSpace κ n hn X m)

/-- Evaluation of `rationalHomotopyEquivAffineSpace` as `rationalFlatPullback`. -/
theorem rationalHomotopyEquivAffineSpace_apply (κ : Type u) [Field κ] (n : Type u) [Finite n]
    {r : ℕ} (hn : Nat.card n = r) (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ)
    (α : rationalChowGroup X m) :
    rationalHomotopyEquivAffineSpace κ n hn X m α =
      (have : PureRelativeDimension r (𝔸(n; X) ↘ X) := pureRelativeDimension_affineSpace n hn X
       have : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) :=
         locallyOfFiniteType_affineSpace_toBase κ n hn X
       rationalFlatPullback κ r (𝔸(n; X) ↘ X) α) := by
  have hcomp :
      (rationalHomotopyEquivAffineSpace κ n hn X m).toLinearMap =
        (have : PureRelativeDimension r (𝔸(n; X) ↘ X) := pureRelativeDimension_affineSpace n hn X
         have : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) :=
           locallyOfFiniteType_affineSpace_toBase κ n hn X
         rationalFlatPullback κ r (𝔸(n; X) ↘ X)) := by
    refine rationalHom_ext (LinearMap.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | tmul q γ =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rationalCycleClass_tmul,
        LinearEquiv.coe_coe, rationalFlatPullback_tmul]
      change (LinearEquiv.baseChange ℤ ℚ _ _ (homotopyEquivAffineSpace κ n hn X m))
          (q ⊗ₜ[ℤ] cycleClass γ) = _
      rw [LinearEquiv.baseChange_tmul, homotopyEquivAffineSpace_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact LinearMap.congr_fun hcomp α

/-- Evaluation of `rationalHomotopyEquivAffineSpace` on pure tensors `q ⊗ₜ[ℤ] α`. -/
@[simp, grind =]
theorem rationalHomotopyEquivAffineSpace_tmul (κ : Type u) [Field κ] (n : Type u) [Finite n]
    {r : ℕ} (hn : Nat.card n = r) (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ)
    (q : ℚ) (α : ChowGroup X m) :
    rationalHomotopyEquivAffineSpace κ n hn X m (q ⊗ₜ[ℤ] α) =
      (have : PureRelativeDimension r (𝔸(n; X) ↘ X) := pureRelativeDimension_affineSpace n hn X
       have : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) :=
         locallyOfFiniteType_affineSpace_toBase κ n hn X
       q ⊗ₜ[ℤ] flatPullback κ r (𝔸(n; X) ↘ X) α) := by
  change (LinearEquiv.baseChange ℤ ℚ _ _ (homotopyEquivAffineSpace κ n hn X m))
      (q ⊗ₜ[ℤ] α) = _
  rw [LinearEquiv.baseChange_tmul, homotopyEquivAffineSpace_apply]

/-- **Homotopy invariance isomorphism (`CH_*`) for `𝔸^r_X := 𝔸(ULift (Fin r); X)`**. -/
noncomputable def homotopyEquivAffineSpaceFin (κ : Type u) [Field κ] (r : ℕ) (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    ChowGroup X m ≃ₗ[ℤ] ChowGroup 𝔸(ULift.{u} (Fin r); X) (m + r) :=
  homotopyEquivAffineSpace κ (ULift.{u} (Fin r))
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) X m

/-- Evaluation of `homotopyEquivAffineSpaceFin` via flat pullback. -/
@[simp, grind =]
theorem homotopyEquivAffineSpaceFin_apply (κ : Type u) [Field κ] (r : ℕ) (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) (α : ChowGroup X m) :
    homotopyEquivAffineSpaceFin κ r X m α =
      (have : PureRelativeDimension r (𝔸(ULift.{u} (Fin r); X) ↘ X) :=
         pureRelativeDimension_affineSpace_fin r X
       have : LocallyOfFiniteType (𝔸(ULift.{u} (Fin r); X) ↘ Spec (.of κ)) :=
         locallyOfFiniteType_affineSpace_toBase κ (ULift.{u} (Fin r))
           ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) X
       flatPullback κ r (𝔸(ULift.{u} (Fin r); X) ↘ X) α) := by
  rfl

/-- **Rational homotopy invariance isomorphism (`CH_*(-)_ℚ`) for `𝔸^r_X`**. -/
noncomputable def rationalHomotopyEquivAffineSpaceFin (κ : Type u) [Field κ] (r : ℕ)
    (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    rationalChowGroup X m ≃ₗ[ℚ] rationalChowGroup 𝔸(ULift.{u} (Fin r); X) (m + r) :=
  rationalHomotopyEquivAffineSpace κ (ULift.{u} (Fin r))
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) X m

/-- Evaluation of `rationalHomotopyEquivAffineSpaceFin` as `rationalFlatPullback`. -/
theorem rationalHomotopyEquivAffineSpaceFin_apply (κ : Type u) [Field κ] (r : ℕ) (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ)
    (α : rationalChowGroup X m) :
    rationalHomotopyEquivAffineSpaceFin κ r X m α =
      (have : PureRelativeDimension r (𝔸(ULift.{u} (Fin r); X) ↘ X) :=
         pureRelativeDimension_affineSpace_fin r X
       have : LocallyOfFiniteType (𝔸(ULift.{u} (Fin r); X) ↘ Spec (.of κ)) :=
         locallyOfFiniteType_affineSpace_toBase κ (ULift.{u} (Fin r))
           ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) X
       rationalFlatPullback κ r (𝔸(ULift.{u} (Fin r); X) ↘ X) α) :=
  rationalHomotopyEquivAffineSpace_apply κ (ULift.{u} (Fin r))
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) X m α

/-- Evaluation of `rationalHomotopyEquivAffineSpaceFin` on pure tensors `q ⊗ₜ[ℤ] α`. -/
@[simp, grind =]
theorem rationalHomotopyEquivAffineSpaceFin_tmul (κ : Type u) [Field κ] (r : ℕ)
    (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) (q : ℚ) (α : ChowGroup X m) :
    rationalHomotopyEquivAffineSpaceFin κ r X m (q ⊗ₜ[ℤ] α) =
      (have : PureRelativeDimension r (𝔸(ULift.{u} (Fin r); X) ↘ X) :=
         pureRelativeDimension_affineSpace_fin r X
       have : LocallyOfFiniteType (𝔸(ULift.{u} (Fin r); X) ↘ Spec (.of κ)) :=
         locallyOfFiniteType_affineSpace_toBase κ (ULift.{u} (Fin r))
           ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) X
       q ⊗ₜ[ℤ] flatPullback κ r (𝔸(ULift.{u} (Fin r); X) ↘ X) α) :=
  rationalHomotopyEquivAffineSpace_tmul κ (ULift.{u} (Fin r))
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) X m q α

end HomotopyInvariance

/-! ### 4. Non-degenerate homotopy invariance witnesses on `ℙ¹_κ` and `Spec κ` -/

section Witnesses

/-- **Non-degenerate homotopy invariance witnesses over `ℙ¹_κ` and `Spec κ`:**
1. `CH_1(ℙ¹_κ) ≃ₗ[ℤ] CH_2(𝔸¹_{ℙ¹_κ}) ≃ₗ[ℤ] ℤ` and `π^*[ℙ¹_κ] = [𝔸¹_{ℙ¹_κ}] ≠ 0`.
2. `CH_0(ℙ¹_κ) ≃ₗ[ℤ] CH_1(𝔸¹_{ℙ¹_κ})` and `CH_1(𝔸¹_{ℙ¹_κ})` is nontrivial.
3. `CH_0(𝔸¹_{ℙ¹_κ})` is trivial (`Subsingleton`).
4. For every `r : ℕ`, `CH_0(Spec κ) ≃ₗ[ℤ] CH_r(𝔸^r_κ) ≃ₗ[ℤ] ℤ` and `π_r^*[Spec κ] = [𝔸^r_κ] ≠ 0`. -/
theorem homotopyEquivAffineSpace_projectiveLine_witness (κ : Type u) [Field κ] (r : ℕ) :
    let P1 := projectiveLine κ
    let A1P := 𝔸(ULift.{u} (Fin 1); P1)
    let πP := A1P ↘ P1
    let Ar := 𝔸(ULift.{u} (Fin r); Spec (.of κ))
    have : AlgebraicGeometry.IsNoetherian P1 :=
      isNoetherian_of_finiteType (P1 ↘ Spec (.of κ))
    have : PureRelativeDimension 1 πP := pureRelativeDimension_affineSpace_fin 1 P1
    have : LocallyOfFiniteType (A1P ↘ Spec (.of κ)) :=
      locallyOfFiniteType_affineSpace_toBase κ (ULift.{u} (Fin 1))
        ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin 1)) P1
    have hP1_dim : topologicalKrullDim P1 = (1 : ℕ) := by
      simpa using Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ) (X := P1)
    have hA1P_dim : topologicalKrullDim A1P = (2 : ℕ) := by
      rw [AffineSpace.topologicalKrullDim_eq, hP1_dim,
        (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 1)]
      rfl
    let hP1_pts : ∀ x : P1, Order.coheight x = 0 → x ∈ pointsOfDimension P1 1 := fun x hx ↦ by
      rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hx)]
      exact (mem_pointsOfDimension_iff_eq_genericPoint κ hP1_dim).mpr rfl
    let hA1P_pts : ∀ x : A1P, Order.coheight x = 0 →
        x ∈ pointsOfDimension A1P (1 + (1 : ℕ)) := fun x hx ↦ by
      rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hx)]
      exact (mem_pointsOfDimension_iff_eq_genericPoint κ hA1P_dim).mpr rfl
    Nonempty (ChowGroup P1 1 ≃ₗ[ℤ] ChowGroup A1P 2) ∧
      Nonempty (ChowGroup A1P 2 ≃ₗ[ℤ] ℤ) ∧
      (flatPullback κ 1 πP (fundamentalClass P1 hP1_pts) = fundamentalClass A1P hA1P_pts ∧
        flatPullback κ 1 πP (fundamentalClass P1 hP1_pts) ≠ 0) ∧
      Nonempty (ChowGroup P1 0 ≃ₗ[ℤ] ChowGroup A1P 1) ∧
      Nontrivial (ChowGroup A1P 1) ∧
      Subsingleton (ChowGroup A1P 0) ∧
      Nonempty (ChowGroup (Spec (.of κ)) 0 ≃ₗ[ℤ] ChowGroup Ar r) ∧
      Nonempty (ChowGroup Ar r ≃ₗ[ℤ] ℤ) := by
  intro P1 A1P πP Ar _ _ _ hP1_dim hA1P_dim hP1_pts hA1P_pts
  let e2 : ChowGroup P1 1 ≃ₗ[ℤ] ChowGroup A1P 2 :=
    (homotopyEquivAffineSpaceFin κ 1 P1 1).trans (chowGroupCongr (by omega))
  let e2Z : ChowGroup A1P 2 ≃ₗ[ℤ] ℤ := chowGroupTopEquivInt κ hA1P_dim
  have hfundP := flatPullback_fundamentalClass_of_isIntegral κ 1 πP hP1_pts hA1P_pts
  have htopP : e2Z (chowGroupCongr (by omega : (1 : ℤ) + (1 : ℕ) = 2)
      (flatPullback κ 1 πP (fundamentalClass P1 hP1_pts))) = 1 := by
    rw [hfundP, fundamentalClass_eq_primeCycle_of_isIntegral, chowGroupCongr_cycleClass]
    dsimp only [e2Z]
    rw [chowGroupTopEquivInt_cycleClass, coe_cyclesOfDimensionCongr]
    exact AlgebraicCycle.primeCycle_apply_self (genericPoint A1P)
  have hneP : flatPullback κ 1 πP (fundamentalClass P1 hP1_pts) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, map_zero] at htopP; exact zero_ne_one htopP
  let e1 : ChowGroup P1 0 ≃ₗ[ℤ] ChowGroup A1P 1 :=
    (homotopyEquivAffineSpaceFin κ 1 P1 0).trans (chowGroupCongr (by omega))
  have hNontrivA1P1 : Nontrivial (ChowGroup A1P 1) := by
    have _ : Scheme.Hom.IsOver (projectiveLine.infinitySection κ) (Spec (.of κ)) :=
      ⟨(projectiveLine.infinitySection_over κ).trans (specOverSpec_self_eq_id κ).symm⟩
    let pt := properPushforward κ (projectiveLine.infinitySection κ)
      (fundamentalClass (Spec (.of κ)) mem_pointsOfDimension_zero_of_unique)
    have hdeg1 : chowDegree κ P1 pt = 1 := (chowDegree_projectiveLine_infinity κ).1
    exact ⟨⟨e1 pt, 0, fun h0 ↦ by
      have hpt0 : pt = 0 := e1.injective (h0.trans (map_zero e1).symm)
      rw [hpt0, map_zero] at hdeg1; exact zero_ne_one hdeg1⟩⟩
  let e0 : ChowGroup P1 (-1) ≃ₗ[ℤ] ChowGroup A1P 0 :=
    (homotopyEquivAffineSpaceFin κ 1 P1 (-1)).trans (chowGroupCongr (by omega))
  have _ : Subsingleton (ChowGroup P1 (-1)) := ChowGroup.subsingleton_of_neg P1 (by omega)
  have hSubA1P0 : Subsingleton (ChowGroup A1P 0) := e0.symm.injective.subsingleton
  let er : ChowGroup (Spec (.of κ)) 0 ≃ₗ[ℤ] ChowGroup Ar r :=
    (homotopyEquivAffineSpaceFin κ r (Spec (.of κ)) 0).trans (chowGroupCongr (by omega))
  let erZ : ChowGroup Ar r ≃ₗ[ℤ] ℤ :=
    er.symm.trans (ChowGroup.equivIntOfUnique (Spec (.of κ))).toIntLinearEquiv
  exact ⟨⟨e2⟩, ⟨e2Z⟩, ⟨hfundP, hneP⟩, ⟨e1⟩, hNontrivA1P1, hSubA1P0, ⟨er⟩, ⟨erZ⟩⟩

end Witnesses

end AlgebraicGeometry.Chow

end
