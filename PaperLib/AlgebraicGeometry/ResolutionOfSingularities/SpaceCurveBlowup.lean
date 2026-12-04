/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveBlowupChart
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.EquimultipleLocus
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveDelta
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FinitePointsCenter
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveFiber

import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Local Stalk, Specialization, and Closed-Point Dimension for 3D Space-Curve Blowups

This module provides the scheme-theoretic stalk, specialization, normal-curve stability, and
closed-point Krull-dimension foundations for `SpaceCurveGlobal.lean` (building on the pure-algebra
fiber results in `SpaceCurveFiber.lean`):

1. **Curve regularity, specialization pullback, and normal-curve stability**:
   - `IsRegularCurve`, `isRegularCurve_iff_forall_ne`,
     `coheight_and_dim_quotient_of_specializes_curve`.
   - `exists_prime_le_of_specializes_of_isIso_stalkMap`: lifts specializations `z ⤳ ψ Q` into a
     chart `ψ : Spec (.of B) ⟶ Z` with isomorphic stalk map at `Q`.
   - `isRegularCurve_strictTransform_of_notMem_support`: universal stability of regular 1D curves
     outside the blowup center under *any* blowup `I`, proved via DVR domination.
2. **Closed-point Krull dimension and 3D regular-curve fiber**:
   - `ringKrullDim_localization_pointBlowup_of_isMaximal`,
     `closedPoint_stalkDim_eq_three_of_closedPointIdeal`.
   - `ringKrullDim_localization_curveBlowup_of_isMaximal`, `curveBlowup_dim3_fiber_prime_notMem`,
     `closedPoint_stalkDim_eq_three_of_regularCurveBlowup`.
-/

@[expose] public section

universe u

open CategoryTheory Limits IsLocalRing MvPolynomial TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra

namespace AlgebraicGeometry

/-! ### Section 1: Curve Regularity, Specialization Pullback, and Normal-Curve Stability -/

section CurveRegularityAndCharts

/-- A curve generic point `η : W` is globally regular if the reduced closed subscheme
`closure {η}` is regular. -/
def IsRegularCurve (W : Scheme.{u}) (η : W) : Prop :=
  IsRegular (Scheme.IdealSheafData.vanishingIdeal
    ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme

/-- Explicit equivalence for `IsRegularCurve` to avoid cross-file unfolding. -/
theorem isRegularCurve_iff_isRegular (W : Scheme.{u}) (η : W) :
    IsRegularCurve W η ↔
      IsRegular (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme :=
  Iff.rfl

/-- For `η ⤳ x`, the stalk ideal of `vanishingIdeal ⟨closure {η}, isClosed_closure⟩` at `x` is
`(maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes h).hom`. -/
theorem stalkIdeal_vanishingIdeal_closure_singleton_of_specializes {W : Scheme.{u}} {η x : W}
    (h : η ⤳ x) :
    (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal x =
      (maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes h).hom := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ _ ⟨U, hU⟩ x hxU]
  exact Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes hxU h

/-- At `η` itself, the stalk ideal of `vanishingIdeal ⟨closure {η}, isClosed_closure⟩` is
`maximalIdeal (W.presheaf.stalk η)`. -/
theorem stalkIdeal_vanishingIdeal_closure_singleton_self {W : Scheme.{u}} (η : W) :
    (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal η =
      maximalIdeal (W.presheaf.stalk η) := by
  rw [stalkIdeal_vanishingIdeal_closure_singleton_of_specializes specializes_rfl]
  ext r; simp [TopCat.Presheaf.stalkSpecializes_refl]

/-- If `¬ η ⤳ x`, then the stalk ideal of `vanishingIdeal ⟨closure {η}, isClosed_closure⟩` at `x`
is `⊤`. -/
theorem stalkIdeal_vanishingIdeal_closure_singleton_of_not_specializes {W : Scheme.{u}} {η x : W}
    (h : ¬ η ⤳ x) :
    (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal x = ⊤ := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ _ ⟨U, hU⟩ x hxU]
  exact Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_not_specializes hxU h

/-- Characterization of `IsRegularCurve W η` in terms of stalk quotients at proper specializations
`w ∈ closure {η}`, `w ≠ η`. -/
theorem isRegularCurve_iff_forall_ne {W : Scheme.{u}} [IsLocallyNoetherian W] (η : W) :
    IsRegularCurve W η ↔
      ∀ w ∈ closure ({η} : Set W), w ≠ η →
        IsRegularLocalRing (W.presheaf.stalk w ⧸
          (Scheme.IdealSheafData.vanishingIdeal
            ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal w) := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  have hsupp : (I.support : Set W) = closure ({η} : Set W) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  rw [isRegularCurve_iff_isRegular, isRegular_subscheme_iff_forall_stalk_quotient I]
  constructor
  · intro h w hw _
    exact h w (show w ∈ (I.support : Set W) from hsupp.symm ▸ hw)
  · intro h w hw
    have hw' : w ∈ closure ({η} : Set W) := hsupp ▸ (hw : w ∈ (I.support : Set W))
    by_cases hwη : w = η
    · subst hwη
      rw [stalkIdeal_vanishingIdeal_closure_singleton_self]
      let _ : Field (W.presheaf.stalk w ⧸ maximalIdeal (W.presheaf.stalk w)) :=
        Ideal.Quotient.field (maximalIdeal (W.presheaf.stalk w))
      exact (isRegularLocalRing_iff _).mpr (by
        rw [IsLocalRing.maximalIdeal_eq_bot, Submodule.spanFinrank_bot,
          ringKrullDim_eq_zero_of_field]
        rfl)
    · exact h w hw' hwη

private lemma coheight_le_three_of_dim {W : Scheme.{u}}
    (hdim : topologicalKrullDim W ≤ 3) (w : W) : Order.coheight w ≤ 3 :=
  WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim w).trans hdim)

/-- On a scheme of Krull dimension `≤ 3`, strict specialization strictly increases coheight. -/
theorem coheight_lt_of_specializes_ne_dim3 {W : Scheme.{u}}
    (hdim : topologicalKrullDim W ≤ 3) {x y : W} (hxy : x ⤳ y) (hne : x ≠ y) :
    Order.coheight x < Order.coheight y := by
  have hlt : y < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
    (fun hyx ↦ hne (hxy.antisymm (Scheme.le_iff_specializes.mp hyx)).eq)
  exact Order.coheight_strictAnti hlt
    ((coheight_le_three_of_dim hdim x).trans_lt (by decide))

/-- On a scheme of Krull dimension `≤ 3`, a proper specialization `η ⤳ w` (`w ≠ η`) of a point
`η` with `Order.coheight η = 2` has `Order.coheight w = 3`, `IsClosed {w}`,
`topologicalKrullDim (closure {η}) ≤ 1`, and `ringKrullDim (stalk w ⧸ I_η.stalkIdeal w) = 1`. -/
theorem coheight_and_dim_quotient_of_specializes_curve {W : Scheme.{u}}
    (hdim : topologicalKrullDim W ≤ 3) {η w : W} (hη : Order.coheight η = 2)
    (hsp : η ⤳ w) (hne : w ≠ η) :
    Order.coheight w = 3 ∧
    ringKrullDim (W.presheaf.stalk w) = 3 ∧
    IsClosed ({w} : Set W) ∧
    ringKrullDim (W.presheaf.stalk w ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal w) = 1 := by
  have hlt : Order.coheight η < Order.coheight w :=
    coheight_lt_of_specializes_ne_dim3 hdim hsp hne.symm
  rw [hη] at hlt
  have hco_w : Order.coheight w = 3 :=
    le_antisymm (coheight_le_three_of_dim hdim w) (Order.succ_le_of_lt hlt)
  have hdim_w : ringKrullDim (W.presheaf.stalk w) = 3 := by
    rw [ringKrullDim_stalk_eq_coheight, hco_w]; rfl
  have hclosed_w : IsClosed ({w} : Set W) := by
    rw [← closure_eq_iff_isClosed]
    refine subset_antisymm (fun z hz ↦ ?_) subset_closure
    by_contra hzw
    have hlt' := coheight_lt_of_specializes_ne_dim3 hdim
      (specializes_iff_mem_closure.mpr hz) (Ne.symm hzw)
    rw [hco_w] at hlt'
    exact not_le.mpr hlt' (coheight_le_three_of_dim hdim z)
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  have hdimC : topologicalKrullDim I.subscheme ≤ 1 := by
    let j := I.subschemeι
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    refine iSup_le fun c ↦ WithBot.coe_le_coe.mpr ?_
    rw [Order.coheight_le_iff]
    intro l _
    by_contra hgt
    have hl_len : 2 ≤ l.length := by
      have : (1 : ℕ∞) < (l.length : ℕ∞) := not_le.mp hgt
      have : 1 < l.length := by exact_mod_cast this
      omega
    have h01 : l ⟨0, by omega⟩ < l ⟨1, by omega⟩ :=
      l.strictMono (show (⟨0, by omega⟩ : Fin (l.length + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
    have h12 : l ⟨1, by omega⟩ < l ⟨2, by omega⟩ :=
      l.strictMono
        (show (⟨1, by omega⟩ : Fin (l.length + 1)) < ⟨2, by omega⟩ from Nat.lt_succ_self 1)
    have hsp21 := (Scheme.le_iff_specializes.mp h12.le).map j.continuous
    have hsp10 := (Scheme.le_iff_specializes.mp h01.le).map j.continuous
    have hne21 : j (l ⟨2, by omega⟩) ≠ j (l ⟨1, by omega⟩) :=
      fun h ↦ h12.ne' (j.isClosedEmbedding.injective h)
    have hne10 : j (l ⟨1, by omega⟩) ≠ j (l ⟨0, by omega⟩) :=
      fun h ↦ h01.ne' (j.isClosedEmbedding.injective h)
    have hjc₂_mem : j (l ⟨2, by omega⟩) ∈ closure ({η} : Set W) := by
      have : j (l ⟨2, by omega⟩) ∈ Set.range j := ⟨_, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
    have hco2 : (2 : ℕ∞) ≤ Order.coheight (j (l ⟨2, by omega⟩)) :=
      hη ▸ Order.coheight_anti (Scheme.le_iff_specializes.mpr
        (specializes_iff_mem_closure.mpr hjc₂_mem))
    have hco1 : (3 : ℕ∞) ≤ Order.coheight (j (l ⟨1, by omega⟩)) :=
      Order.succ_le_of_lt (hco2.trans_lt (coheight_lt_of_specializes_ne_dim3 hdim hsp21 hne21))
    have hco0 : (4 : ℕ∞) ≤ Order.coheight (j (l ⟨0, by omega⟩)) :=
      Order.succ_le_of_lt (hco1.trans_lt (coheight_lt_of_specializes_ne_dim3 hdim hsp10 hne10))
    exact absurd (hco0.trans (coheight_le_three_of_dim hdim _)) (by decide)
  obtain ⟨c, hc⟩ : w ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.mp hsp
  let eC : (W.presheaf.stalk w ⧸ I.stalkIdeal w) ≃+* I.subscheme.presheaf.stalk c := by
    have h1 := stalkQuotEquiv I.subschemeι c
    rw [hc, Scheme.IdealSheafData.ker_subschemeι I] at h1
    exact h1
  have hdim_q : ringKrullDim (W.presheaf.stalk w ⧸ I.stalkIdeal w) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv eC, ringKrullDim_stalk_eq_coheight]
    have hle1 : Order.coheight c ≤ 1 := WithBot.coe_le_coe.mp
      ((TauCeti.coheight_le_topologicalKrullDim c).trans hdimC)
    have hne_gen : c ≠ genericPoint I.subscheme := fun h ↦ hne (by
      rw [← hc, h,
        Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton])
    have hge1 : 1 ≤ Order.coheight c := by
      rw [Order.one_le_iff_pos, Order.coheight_pos]
      intro hmax
      exact hne_gen ((genericPoint_specializes c).antisymm
        (Scheme.le_iff_specializes.mp (hmax (Scheme.le_iff_specializes.mpr
          (genericPoint_specializes c))))).eq.symm
    rw [le_antisymm hle1 hge1]; rfl
  exact ⟨hco_w, hdim_w, hclosed_w, hdim_q⟩

/-- **Specialization pullback along a chart with isomorphic stalk map**: if `ψ : Spec (.of B) ⟶ Z`
has `IsIso (ψ.stalkMap Q)` and `z ⤳ ψ Q`, then `z` lifts to a prime `q ≤ Q.asIdeal` of `B` with
`ψ ⟨q, _⟩ = z`, and under `e : Z.presheaf.stalk (ψ Q) ≃+* Localization.AtPrime Q.asIdeal`, the
stalk ideal of `vanishingIdeal ⟨closure {z}, _⟩` at `ψ Q` equals `q · B_Q`. -/
theorem exists_prime_le_of_specializes_of_isIso_stalkMap {Z : Scheme.{u}} {B : Type u} [CommRing B]
    (ψ : Spec (.of B) ⟶ Z) (Q : PrimeSpectrum B) [IsIso (ψ.stalkMap Q)] {z : Z}
    (hsp : z ⤳ ψ Q) :
    let e : Z.presheaf.stalk (ψ Q) ≃+* Localization.AtPrime Q.asIdeal :=
      (asIso (ψ.stalkMap Q)).commRingCatIsoToRingEquiv.trans
        (Spec.stalkIso (.of B) Q).commRingCatIsoToRingEquiv
    ∃ (q : Ideal B) (hq : q.IsPrime),
      q ≤ Q.asIdeal ∧
      ψ ⟨q, hq⟩ = z ∧
      ((Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({z} : Set Z), isClosed_closure⟩).stalkIdeal (ψ Q)).map e.toRingHom =
        q.map (algebraMap B (Localization.AtPrime Q.asIdeal)) := by
  intro e
  let p : Ideal (Z.presheaf.stalk (ψ Q)) :=
    (maximalIdeal (Z.presheaf.stalk z)).comap (Z.presheaf.stalkSpecializes hsp).hom
  have hp_prime : p.IsPrime := (maximalIdeal.isMaximal _).isPrime.comap _
  let p_loc : Ideal (Localization.AtPrime Q.asIdeal) := p.map e.toRingHom
  have _ : p_loc.IsPrime := Ideal.map_isPrime_of_equiv e
  let q : Ideal B := p_loc.comap (algebraMap B (Localization.AtPrime Q.asIdeal))
  have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
  have hq_le : q ≤ Q.asIdeal := fun b hb ↦ by
    by_contra hbQ
    have hu := IsLocalization.map_units (Localization.AtPrime Q.asIdeal)
      (⟨b, hbQ⟩ : Q.asIdeal.primeCompl)
    exact ‹p_loc.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem p_loc hb hu)
  have hq_map : q.map (algebraMap B (Localization.AtPrime Q.asIdeal)) = p_loc :=
    IsLocalization.map_under Q.asIdeal.primeCompl (Localization.AtPrime Q.asIdeal) p_loc
  have hstalk_eq : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({z} : Set Z), isClosed_closure⟩).stalkIdeal (ψ Q) = p :=
    stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp
  refine ⟨q, hq_prime, hq_le, ?_, by rw [hstalk_eq, hq_map]⟩
  have hcomp_spec :
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.AtPrime Q.asIdeal))) ≫ ψ =
        Spec.map (ψ.stalkMap Q ≫ (Spec.stalkIso (.of B) Q).hom) ≫ Z.fromSpecStalk (ψ Q) := by
    have h1 : (Spec (.of B)).fromSpecStalk Q =
        Spec.map (Spec.stalkIso (.of B) Q).inv ≫
          Spec.map (CommRingCat.ofHom (algebraMap B (Localization.AtPrime Q.asIdeal))) := by
      rw [Spec.fromSpecStalk_eq (.of B) Q,
        ← Spec.algebraMap_stalkIso_inv (R := .of B) (x := Q), Spec.map_comp]
    calc Spec.map (CommRingCat.ofHom (algebraMap B (Localization.AtPrime Q.asIdeal))) ≫ ψ
        = Spec.map (Spec.stalkIso (.of B) Q).hom ≫
            Spec.map (Spec.stalkIso (.of B) Q).inv ≫
            Spec.map (CommRingCat.ofHom (algebraMap B (Localization.AtPrime Q.asIdeal))) ≫ ψ := by
          rw [← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
      _ = Spec.map (Spec.stalkIso (.of B) Q).hom ≫ ((Spec (.of B)).fromSpecStalk Q ≫ ψ) := by
          rw [h1, Category.assoc]
      _ = Spec.map (Spec.stalkIso (.of B) Q).hom ≫
            (Spec.map (ψ.stalkMap Q) ≫ Z.fromSpecStalk (ψ Q)) :=
          congrArg (Spec.map (Spec.stalkIso (.of B) Q).hom ≫ ·)
            (Scheme.SpecMap_stalkMap_fromSpecStalk (f := ψ) (x := Q)).symm
      _ = Spec.map (ψ.stalkMap Q ≫ (Spec.stalkIso (.of B) Q).hom) ≫ Z.fromSpecStalk (ψ Q) := by
          rw [← Category.assoc, ← Spec.map_comp]
  have hp_comap : p_loc.comap e.toRingHom = p := by
    ext x
    change e x ∈ p.map e.toRingHom ↔ x ∈ p
    exact ⟨fun h ↦ by
      obtain ⟨y, hy, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h
      exact e.injective hy_eq ▸ hy, fun h ↦ Ideal.mem_map_of_mem e.toRingHom h⟩
  have h1 := congrArg (fun m : Spec (.of (Localization.AtPrime Q.asIdeal)) ⟶ Z ↦
    m ⟨p_loc, inferInstance⟩) hcomp_spec
  have h2 : (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.AtPrime Q.asIdeal))) ≫ ψ)
      ⟨p_loc, inferInstance⟩ = ψ ⟨q, hq_prime⟩ := rfl
  have h3 : Spec.map (ψ.stalkMap Q ≫ (Spec.stalkIso (.of B) Q).hom)
      ⟨p_loc, inferInstance⟩ = (⟨p, hp_prime⟩ : PrimeSpectrum (Z.presheaf.stalk (ψ Q))) :=
    PrimeSpectrum.ext hp_comap
  have h4 : Z.fromSpecStalk (ψ Q) ⟨p, hp_prime⟩ = z := by
    have hsp_eq := congrArg (fun m : Spec (Z.presheaf.stalk z) ⟶ Z ↦
      m (closedPoint (Z.presheaf.stalk z))) (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hsp)
    rw [Scheme.fromSpecStalk_closedPoint] at hsp_eq
    exact hsp_eq
  calc ψ ⟨q, hq_prime⟩
      = (Spec.map (ψ.stalkMap Q ≫ (Spec.stalkIso (.of B) Q).hom) ≫ Z.fromSpecStalk (ψ Q))
          ⟨p_loc, inferInstance⟩ := h2.symm.trans h1
    _ = Z.fromSpecStalk (ψ Q) ⟨p, hp_prime⟩ := by
        change Z.fromSpecStalk (ψ Q)
          (Spec.map (ψ.stalkMap Q ≫ (Spec.stalkIso (.of B) Q).hom) ⟨p_loc, inferInstance⟩) = _
        rw [h3]
    _ = z := h4

/-- Away from `I.support`, `I.blowupToBase` induces a ring isomorphism on stalk quotients of a
curve `closure {η'}` and its image `closure {I.blowupToBase η'}`. -/
theorem blowupToBase_stalkQuotEquiv_of_notMem_support {W : Scheme.{u}} (I : W.IdealSheafData)
    {η' w' : I.blowup} (hsp : η' ⤳ w') (hw : I.blowupToBase w' ∉ (I.support : Set W)) :
    let π := I.blowupToBase
    let I_η' := Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩
    let I_η := Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({π η'} : Set W), isClosed_closure⟩
    Nonempty ((W.presheaf.stalk (π w') ⧸ I_η.stalkIdeal (π w')) ≃+*
      (I.blowup.presheaf.stalk w' ⧸ I_η'.stalkIdeal w')) := by
  intro π I_η' I_η
  let U : W.Opens := I.support.compl
  have _ : IsIso (π ∣_ U) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support disjoint_compl_left
  have hwU : w' ∈ π ⁻¹ᵁ U := hw
  have hηU : η' ∈ π ⁻¹ᵁ U := hsp.mem_open (π ⁻¹ᵁ U).isOpen hwU
  have hiso_w : IsIso (π.stalkMap w') := isIso_stalkMap_of_isIso_morphismRestrict π hwU
  have hiso_η : IsIso (π.stalkMap η') := isIso_stalkMap_of_isIso_morphismRestrict π hηU
  let ew : W.presheaf.stalk (π w') ≃+* I.blowup.presheaf.stalk w' :=
    (@asIso _ _ _ _ _ hiso_w).commRingCatIsoToRingEquiv
  let eη : W.presheaf.stalk (π η') ≃+* I.blowup.presheaf.stalk η' :=
    (@asIso _ _ _ _ _ hiso_η).commRingCatIsoToRingEquiv
  have hsp_base : π η' ⤳ π w' := hsp.map π.continuous
  have hmap : I_η'.stalkIdeal w' = (I_η.stalkIdeal (π w')).map ew.toRingHom := by
    rw [stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp_base,
      stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp]
    have hcomm := π.stalkSpecializes_stalkMap η' w' hsp
    ext x
    obtain ⟨y, rfl⟩ := ew.surjective x
    rw [Ideal.mem_comap]
    constructor
    · intro hy
      refine Ideal.mem_map_of_mem ew.toRingHom ?_
      rw [Ideal.mem_comap]
      have hcomm_y := ConcreteCategory.congr_hom hcomm y
      change eη ((W.presheaf.stalkSpecializes hsp_base) y) =
        (I.blowup.presheaf.stalkSpecializes hsp) (ew y) at hcomm_y
      rw [← hcomm_y, ← IsLocalRing.map_ringEquiv_maximalIdeal eη] at hy
      obtain ⟨t, ht, hteq⟩ := (Ideal.mem_map_iff_of_surjective eη.toRingHom eη.surjective).mp hy
      exact eη.injective hteq ▸ ht
    · intro hy
      obtain ⟨y', hy', heq⟩ := (Ideal.mem_map_iff_of_surjective ew.toRingHom ew.surjective).mp hy
      have hy_eq : y' = y := ew.injective heq
      subst hy_eq
      have hcomm_y := ConcreteCategory.congr_hom hcomm y'
      change eη ((W.presheaf.stalkSpecializes hsp_base) y') =
        (I.blowup.presheaf.stalkSpecializes hsp) (ew y') at hcomm_y
      rw [← hcomm_y, ← IsLocalRing.map_ringEquiv_maximalIdeal eη]
      exact Ideal.mem_map_of_mem eη.toRingHom hy'
  exact ⟨Ideal.quotientEquiv _ _ ew hmap⟩

/-- Abstract DVR domination helper: if `φ : B →+* FractionRing D` (over a DVR `D = S ⧸ p`)
satisfies `φ (algebraMap S B r) = algebraMap D K (mk p r)`, `ker φ = q ≤ Q`, and
`Q.comap (algebraMap S B) = maximalIdeal S`, then `Localization.AtPrime Q ⧸ q · B_Q` is a regular
local ring (isomorphic to `D`). -/
private lemma isRegularLocalRing_dvr_domination {S B : Type u} [CommRing S] [IsLocalRing S]
    [CommRing B] [Algebra S B] {p : Ideal S} [p.IsPrime]
    [IsRegularLocalRing (S ⧸ p)] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    (φ : B →+* FractionRing (S ⧸ p))
    (hφ_alg : ∀ r : S, φ (algebraMap S B r) = algebraMap (S ⧸ p) _ (Ideal.Quotient.mk p r))
    {q Q : Ideal B} [Q.IsPrime] (hqQ : q ≤ Q) (hker_φ : RingHom.ker φ = q)
    (hQ_comap : Q.comap (algebraMap S B) = maximalIdeal S) :
    IsRegularLocalRing
      (Localization.AtPrime Q ⧸ q.map (algebraMap B (Localization.AtPrime Q))) := by
  let D := S ⧸ p
  let K := FractionRing D
  have _ : IsDiscreteValuationRing D :=
    (IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one (R := D)).mpr hp_dim
  let ψ := φ.rangeRestrict
  have hψ_surj : Function.Surjective ψ := φ.rangeRestrict_surjective
  have hker_ψ : RingHom.ker ψ = q := by
    rw [← hker_φ]; ext b; exact Subtype.ext_iff
  have hker_le_Q : RingHom.ker ψ ≤ Q := hker_ψ.le.trans hqQ
  have _ : (Q.map ψ).IsPrime := isPrime_map_of_surjective_ker_le hψ_surj hker_le_Q
  obtain ⟨eLoc⟩ := localization_quotient_equiv_of_surjective ψ hψ_surj Q hker_le_Q
  have hker_map : (RingHom.ker ψ).map (algebraMap B (Localization.AtPrime Q)) =
      q.map (algebraMap B (Localization.AtPrime Q)) := by rw [hker_ψ]
  let L := Localization.AtPrime (Q.map ψ)
  have eQ : (Localization.AtPrime Q ⧸ q.map (algebraMap B (Localization.AtPrime Q))) ≃+* L :=
    (Ideal.quotEquivOfEq hker_map.symm).trans eLoc
  have hunit_sub : ∀ s : (Q.map ψ).primeCompl, IsUnit (φ.range.subtype s.1) := fun ⟨s, hs⟩ ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ hs (by
      have hs0 : s = 0 := Subtype.ext h0
      rw [hs0]; exact Ideal.zero_mem _)
  let g : L →+* K := IsLocalization.lift hunit_sub
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Q.map ψ).primeCompl y
    have hspec : algebraMap φ.range L s * IsLocalization.mk' L r ⟨s, hs⟩ = algebraMap φ.range L r :=
      IsLocalization.mk'_spec' L r ⟨s, hs⟩
    have hr0 : (r : K) = 0 := by
      have h1 : g (algebraMap φ.range L r) = 0 := by rw [← hspec, map_mul, hy, mul_zero]
      rwa [IsLocalization.lift_eq hunit_sub r] at h1
    have hr_eq : r = 0 := Subtype.ext hr0
    rw [hr_eq, IsLocalization.mk'_zero]
  have hfD_mem : ∀ d : D, algebraMap D K d ∈ φ.range := fun d ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact ⟨algebraMap S B r, hφ_alg r⟩
  let fD : D →+* L :=
    { toFun := fun d ↦ algebraMap φ.range L ⟨algebraMap D K d, hfD_mem d⟩
      map_one' := by
        have h1 : (⟨algebraMap D K 1, hfD_mem 1⟩ : φ.range) = 1 := Subtype.ext (map_one _)
        rw [h1, map_one]
      map_mul' := fun x y ↦ by
        rw [← map_mul]; congr 1; exact Subtype.ext (map_mul _ x y)
      map_zero' := by
        have h0 : (⟨algebraMap D K 0, hfD_mem 0⟩ : φ.range) = 0 := Subtype.ext (map_zero _)
        rw [h0, map_zero]
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; exact Subtype.ext (map_add _ x y) }
  have hg_fD : ∀ d : D, g (fD d) = algebraMap D K d := fun d ↦
    IsLocalization.lift_eq hunit_sub ⟨algebraMap D K d, hfD_mem d⟩
  have hfD_bij : Function.Bijective fD := by
    refine ⟨fun x y hxy ↦ IsFractionRing.injective D K (by
      rw [← hg_fD x, ← hg_fD y, hxy]), fun y ↦ ?_⟩
    by_cases hy0 : g y = 0
    · exact ⟨0, hg_inj (by rw [hg_fD, map_zero, hy0])⟩
    rcases ValuationRing.isInteger_or_isInteger D (g y) with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact ⟨d, hg_inj (by rw [hg_fD, hd])⟩
    · have hdy : algebraMap D K d * g y = 1 := by rw [hd, inv_mul_cancel₀ hy0]
      by_cases hdu : IsUnit d
      · obtain ⟨u, rfl⟩ := hdu
        refine ⟨↑u⁻¹, hg_inj ?_⟩
        rw [hg_fD]
        have hu0 : algebraMap D K (u : D) ≠ 0 := fun h0 ↦
          u.ne_zero (IsFractionRing.injective D K (h0.trans (map_zero _).symm))
        apply mul_left_cancel₀ hu0
        rw [← map_mul, Units.mul_inv, map_one, hdy]
      · exfalso
        obtain ⟨r_rng, ⟨s_rng, hs_rng⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Q.map ψ).primeCompl y
        obtain ⟨b₁, hb₁⟩ := hψ_surj r_rng
        obtain ⟨b₂, hb₂⟩ := hψ_surj s_rng
        have hb₂Q : b₂ ∉ Q := fun hQ ↦ hs_rng (hb₂ ▸ Ideal.mem_map_of_mem ψ hQ)
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
        have hrm : r ∈ maximalIdeal S := by
          by_contra hru
          exact hdu ((IsLocalRing.notMem_maximalIdeal.mp hru).map (Ideal.Quotient.mk p))
        have hrQ : algebraMap S B r ∈ Q := by rw [← hQ_comap] at hrm; exact hrm
        have hspec : algebraMap φ.range L s_rng * IsLocalization.mk' L r_rng ⟨s_rng, hs_rng⟩ =
            algebraMap φ.range L r_rng := IsLocalization.mk'_spec' L r_rng ⟨s_rng, hs_rng⟩
        have hsr : (s_rng : K) * g (IsLocalization.mk' L r_rng ⟨s_rng, hs_rng⟩) = (r_rng : K) := by
          have := congrArg g hspec
          rw [map_mul, IsLocalization.lift_eq hunit_sub s_rng,
            IsLocalization.lift_eq hunit_sub r_rng] at this
          exact this
        have hmul_eq : φ (algebraMap S B r * b₁) = φ b₂ := by
          have hb₁' : φ b₁ = (r_rng : K) := congrArg Subtype.val hb₁
          have hb₂' : φ b₂ = (s_rng : K) := congrArg Subtype.val hb₂
          rw [map_mul, hφ_alg, hb₁', hb₂', ← hsr,
            show algebraMap D K (Ideal.Quotient.mk p r) *
                ((s_rng : K) * g (IsLocalization.mk' L r_rng ⟨s_rng, hs_rng⟩)) =
              (algebraMap D K (Ideal.Quotient.mk p r) *
                g (IsLocalization.mk' L r_rng ⟨s_rng, hs_rng⟩)) * (s_rng : K) by ring,
            hdy, one_mul]
        have hdiff : algebraMap S B r * b₁ - b₂ ∈ q := by
          rw [← hker_φ, RingHom.mem_ker, map_sub, hmul_eq, sub_self]
        exact hb₂Q (by simpa using sub_mem (Q.mul_mem_right b₁ hrQ) (hqQ hdiff))
  exact .of_ringEquiv ((RingEquiv.ofBijective fD hfD_bij).trans eQ.symm)

/-- **Pure-algebra DVR domination theorem for blowup strict transforms**: if `S` is a local domain,
`p ⊂ S` is a prime ideal with `S ⧸ p` a 1D regular local ring (a DVR), `a ∈ I \ p`,
`B := I.affineBlowup a (Localization.Away a)`, and `q ≤ Q` are primes of `B` contracting to `p`
and `maximalIdeal S`, then `Localization.AtPrime Q ⧸ q · B_Q ≃+* S ⧸ p` is regular local. -/
theorem isRegularLocalRing_affineBlowup_quotient_of_isRegular_quotient
    {S : Type u} [CommRing S] [IsLocalRing S]
    (I : Ideal S) {a : S} (ha : a ∈ I) (p : Ideal S) [p.IsPrime] (hap : a ∉ p)
    [IsRegularLocalRing (S ⧸ p)] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    (q Q : Ideal (I.affineBlowup a (Localization.Away a))) [q.IsPrime] [Q.IsPrime]
    (hqQ : q ≤ Q) (hq_comap : q.comap (algebraMap S _) = p)
    (hQ_comap : Q.comap (algebraMap S _) = maximalIdeal S) :
    IsRegularLocalRing (Localization.AtPrime Q ⧸
      q.map (algebraMap (I.affineBlowup a (Localization.Away a)) (Localization.AtPrime Q))) := by
  let B := I.affineBlowup a (Localization.Away a)
  let D := S ⧸ p
  let K := FractionRing D
  have haD0 : Ideal.Quotient.mk p a ≠ 0 := fun h0 ↦ hap (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let toK : S →+* K := (algebraMap D K).comp (Ideal.Quotient.mk p)
  have hunit_a : ∀ s : Submonoid.powers a, IsUnit (toK s.1) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n (isUnit_iff_ne_zero.mpr fun h0 ↦
      haD0 (IsFractionRing.injective D K (h0.trans (map_zero _).symm)))
  let φ : B →+* K := (IsLocalization.lift hunit_a).comp B.val.toRingHom
  have hφ_alg : ∀ r : S, φ (algebraMap S B r) = algebraMap D K (Ideal.Quotient.mk p r) := fun r ↦ by
    change IsLocalization.lift hunit_a (B.val (algebraMap S B r)) = toK r
    rw [AlgHom.commutes]
    exact IsLocalization.lift_eq hunit_a r
  have hker_φ : RingHom.ker φ = q := by
    have haB_notq : algebraMap S B a ∉ q := fun h ↦ hap (by rw [← hq_comap]; exact h)
    ext b
    rw [RingHom.mem_ker]
    obtain ⟨k, r, _, hkr⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away a) ha).mp b.2
    have hkrB : algebraMap S B a ^ k * b = algebraMap S B r := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
        Subalgebra.coe_algebraMap]
      exact hkr
    have hφ_eq : φ (algebraMap S B a) ^ k * φ b = φ (algebraMap S B r) := by
      rw [← map_pow, ← map_mul, hkrB]
    have hφa0 : φ (algebraMap S B a) ≠ 0 := by
      rw [hφ_alg]; intro h0
      exact haD0 (IsFractionRing.injective D K (h0.trans (map_zero _).symm))
    constructor
    · intro hb0
      rw [hb0, mul_zero, hφ_alg] at hφ_eq
      have hrp : r ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective D K (hφ_eq.symm.trans (map_zero _).symm))
      have hprod : algebraMap S B a ^ k * b ∈ q := by
        rw [hkrB]; rw [← hq_comap] at hrp; exact hrp
      exact (‹q.IsPrime›.mem_or_mem hprod).resolve_left
        fun hpow ↦ haB_notq (‹q.IsPrime›.mem_of_pow_mem k hpow)
    · intro hbq
      have hrp : r ∈ p := by
        rw [← hq_comap, Ideal.mem_comap, ← hkrB]; exact q.mul_mem_left _ hbq
      have hφr0 : φ (algebraMap S B r) = 0 := by
        rw [hφ_alg, Ideal.Quotient.eq_zero_iff_mem.mpr hrp, map_zero]
      rw [hφr0] at hφ_eq
      exact (mul_eq_zero.mp hφ_eq).resolve_left (pow_ne_zero k hφa0)
  exact isRegularLocalRing_dvr_domination (B := B) hp_dim φ hφ_alg hqQ hker_φ hQ_comap

/-- **Local regular-curve stability at a single point `y ∈ I.support`**: if `ξ ∉ I.support` has
`Order.coheight ξ = 2`, `η' : I.blowup` maps to `ξ`, `w' ∈ closure {η'}` maps to `y ∈ I.support`,
and `closure {ξ}` is regular at `y`, then `closure {η'}` is regular at `w'`. -/
theorem isRegularLocalRing_strictTransform_at_point_of_regular {W : Scheme.{u}} [IsRegular W]
    (hdim : topologicalKrullDim W ≤ 3) (I : W.IdealSheafData)
    {η' w' : I.blowup} (hsp : η' ⤳ w')
    (hξ_co : Order.coheight (I.blowupToBase η') = 2)
    (hξ_not : I.blowupToBase η' ∉ (I.support : Set W))
    (hy_supp : I.blowupToBase w' ∈ (I.support : Set W))
    (hreg_y : IsRegularLocalRing (W.presheaf.stalk (I.blowupToBase w') ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({I.blowupToBase η'} : Set W), isClosed_closure⟩).stalkIdeal
          (I.blowupToBase w'))) :
    IsRegularLocalRing (I.blowup.presheaf.stalk w' ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w') := by
  let ξ := I.blowupToBase η'
  let y := I.blowupToBase w'
  have hsp_base : ξ ⤳ y := hsp.map I.blowupToBase.continuous
  have hy_ne_ξ : y ≠ ξ := fun h ↦
    hξ_not (by change y ∈ (I.support : Set W) at hy_supp; rwa [h] at hy_supp)
  have ⟨_, _, _, hp_dim⟩ :=
    coheight_and_dim_quotient_of_specializes_curve hdim hξ_co hsp_base hy_ne_ξ
  let S := W.presheaf.stalk y
  have _ : IsRegularLocalRing S := ‹IsRegular W›.isRegularLocalRing_stalk y
  let p : Ideal S := (Scheme.IdealSheafData.vanishingIdeal
    ⟨closure ({ξ} : Set W), isClosed_closure⟩).stalkIdeal y
  have hp_eq : p = (maximalIdeal (W.presheaf.stalk ξ)).comap
      (W.presheaf.stalkSpecializes hsp_base).hom :=
    stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp_base
  have _ : p.IsPrime := hp_eq ▸ (maximalIdeal.isMaximal _).isPrime.comap _
  obtain ⟨u, hu, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y rfl
  have hcov := iSup_opensRange_affineBlowupι (I := I.stalkIdeal y)
    (s := ((↑) : (I.stalkIdeal y) → S)) (by simp)
  obtain ⟨⟨a, ha⟩, Q, hQu⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (hcov.ge (show u ∈ (⊤ : (Proj (grade (I.stalkIdeal y))).Opens) from trivial))
  let B := (I.stalkIdeal y).affineBlowup a (Localization.Away a)
  let ψ := affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I y
  have hψQ : ψ Q = w' := by
    change blowupStalkChart I y (affineBlowupι (Localization.Away a) ha Q) = w'
    rw [hQu, hu]
  have hiso_ψ : IsIso (ψ.stalkMap Q) := by
    rw [Scheme.Hom.stalkMap_comp]
    exact isIso_comp_of (isIso_stalkMap_blowupStalkChart I y _) inferInstance
  have _ : Q.asIdeal.IsPrime := Q.2
  let e : I.blowup.presheaf.stalk (ψ Q) ≃+* Localization.AtPrime Q.asIdeal :=
    (@asIso _ _ _ _ _ hiso_ψ).commRingCatIsoToRingEquiv.trans
      (Spec.stalkIso (.of B) Q).commRingCatIsoToRingEquiv
  obtain ⟨q, hq_prime, hqQ, hψq, hmap_stalk⟩ :=
    exists_prime_le_of_specializes_of_isIso_stalkMap ψ Q (hψQ.symm ▸ hsp)
  have hcomp_base : ψ ≫ I.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap S B)) ≫ W.fromSpecStalk y := by
    dsimp only [ψ]
    rw [Category.assoc, blowupStalkChart_comp_blowupToBase, ← Category.assoc,
      toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
  have hfrom_inj : Function.Injective (W.fromSpecStalk y) :=
    (W.fromSpecStalk y).isEmbedding.injective
  have hQ_comap : Q.asIdeal.comap (algebraMap S B) = maximalIdeal S := by
    have hpt : W.fromSpecStalk y (Spec.map (CommRingCat.ofHom (algebraMap S B)) Q) =
        W.fromSpecStalk y (closedPoint S) := by
      rw [Scheme.fromSpecStalk_closedPoint]
      change (Spec.map (CommRingCat.ofHom (algebraMap S B)) ≫ W.fromSpecStalk y) Q = y
      rw [← hcomp_base]; change I.blowupToBase (ψ Q) = y; rw [hψQ]
    exact congrArg PrimeSpectrum.asIdeal (hfrom_inj hpt)
  have hq_comap : q.comap (algebraMap S B) = p := by
    have hpt : (Spec.map (CommRingCat.ofHom (algebraMap S B)) ≫ W.fromSpecStalk y)
        ⟨q, hq_prime⟩ = ξ := by
      rw [← hcomp_base]; change I.blowupToBase (ψ ⟨q, hq_prime⟩) = ξ; rw [hψq]
    have hfrom_p : W.fromSpecStalk y ⟨p, inferInstance⟩ = ξ := by
      have hsp_eq := congrArg (fun m : Spec (W.presheaf.stalk ξ) ⟶ W ↦
        m (closedPoint (W.presheaf.stalk ξ)))
        (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hsp_base)
      rw [Scheme.fromSpecStalk_closedPoint] at hsp_eq
      have hp_spec : Spec.map (W.presheaf.stalkSpecializes hsp_base)
          (closedPoint (W.presheaf.stalk ξ)) = ⟨p, inferInstance⟩ := PrimeSpectrum.ext hp_eq.symm
      rw [← hp_spec]; exact hsp_eq
    exact congrArg PrimeSpectrum.asIdeal (hfrom_inj (hpt.trans hfrom_p.symm))
  have hap : a ∉ p := by
    intro hap'
    have haq : algebraMap S B a ∈ q := by rw [← hq_comap] at hap'; exact hap'
    have hI_le_p : I.stalkIdeal y ≤ p := fun x hx ↦ by
      have hmul : algebraMap S B x =
          algebraMap S B a * ⟨divBy x a, Ideal.divBy_mem_affineBlowup hx⟩ :=
        Subtype.ext (algebraMap_mul_divBy x a).symm
      rw [← hq_comap, Ideal.mem_comap, hmul]; exact q.mul_mem_right _ haq
    have hIξ_le : I.stalkIdeal ξ ≤ maximalIdeal (W.presheaf.stalk ξ) := by
      obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
      have hξU : ξ ∈ U := hsp_base.mem_open U.isOpen hyU
      rw [I.stalkIdeal_eq_map_germ ⟨U, hU⟩ ξ hξU]
      have hcomp : (W.presheaf.germ U ξ hξU).hom =
          (W.presheaf.stalkSpecializes hsp_base).hom.comp (W.presheaf.germ U y hyU).hom := by
        ext t
        exact (ConcreteCategory.congr_hom (W.presheaf.germ_stalkSpecializes hyU hsp_base) t).symm
      rw [hcomp, ← Ideal.map_map, ← I.stalkIdeal_eq_map_germ ⟨U, hU⟩ y hyU,
        Ideal.map_le_iff_le_comap]
      exact hp_eq ▸ hI_le_p
    exact hξ_not ((mem_support_iff_stalkIdeal_ne_top I ξ).mpr fun htop ↦
      (maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hIξ_le)))
  have _ : IsRegularLocalRing (Localization.AtPrime Q.asIdeal ⧸
      q.map (algebraMap B (Localization.AtPrime Q.asIdeal))) :=
    isRegularLocalRing_affineBlowup_quotient_of_isRegular_quotient
      (I.stalkIdeal y) ha p hap hp_dim q Q.asIdeal hqQ hq_comap hQ_comap
  let e_quot : (I.blowup.presheaf.stalk (ψ Q) ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal (ψ Q)) ≃+*
      (Localization.AtPrime Q.asIdeal ⧸
        q.map (algebraMap B (Localization.AtPrime Q.asIdeal))) :=
    Ideal.quotientEquiv _ _ e hmap_stalk.symm
  exact hψQ ▸ IsRegularLocalRing.of_ringEquiv e_quot.symm

/-- **Universal normal-curve stability under arbitrary blowups**: for ANY regular Noetherian
scheme `W` of dimension `≤ 3`, ANY ideal sheaf `I : W.IdealSheafData`, and ANY `η' : I.blowup`
mapping to a regular 1D curve `ξ := I.blowupToBase η' ∉ I.support`, `IsRegularCurve I.blowup η'`
holds. -/
theorem isRegularCurve_strictTransform_of_notMem_support {W : Scheme.{u}} [IsNoetherian W]
    [IsRegular W] (hdim : topologicalKrullDim W ≤ 3) (I : W.IdealSheafData)
    {η' : I.blowup} (hξ_co : Order.coheight (I.blowupToBase η') = 2)
    (hξ_not : I.blowupToBase η' ∉ (I.support : Set W))
    (hreg : IsRegularCurve W (I.blowupToBase η')) :
    IsRegularCurve I.blowup η' := by
  have _ : IsNoetherian I.blowup := isNoetherian_blowup I
  rw [isRegularCurve_iff_forall_ne]
  intro w' hw' _
  have hsp : η' ⤳ w' := specializes_iff_mem_closure.mpr hw'
  have hsp_base : I.blowupToBase η' ⤳ I.blowupToBase w' := hsp.map I.blowupToBase.continuous
  have hreg_y : IsRegularLocalRing (W.presheaf.stalk (I.blowupToBase w') ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({I.blowupToBase η'} : Set W), isClosed_closure⟩).stalkIdeal
          (I.blowupToBase w')) := by
    have h1 := (isRegular_subscheme_iff_forall_stalk_quotient _).mp
      ((isRegularCurve_iff_isRegular W (I.blowupToBase η')).mp hreg)
    exact h1 (I.blowupToBase w') (by
      change I.blowupToBase w' ∈
        ((Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({I.blowupToBase η'} : Set W), isClosed_closure⟩).support : Set W)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact specializes_iff_mem_closure.mp hsp_base)
  by_cases hy : I.blowupToBase w' ∈ (I.support : Set W)
  · exact isRegularLocalRing_strictTransform_at_point_of_regular hdim I hsp hξ_co hξ_not hy hreg_y
  · obtain ⟨e⟩ := blowupToBase_stalkQuotEquiv_of_notMem_support I hsp hy
    exact .of_ringEquiv e

end CurveRegularityAndCharts

/-! ### Section 2: 3D Point-Blowup Fiber Classification and Closed-Point Dimension -/

section PointBlowupFiberAlgebra
/-- Every maximal ideal `Q` lying over `maximalIdeal S` on a 3D point-blowup chart `B_j` has
localization Krull dimension equal to `3`. -/
theorem ringKrullDim_localization_pointBlowup_of_isMaximal {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j)))) [Q.IsMaximal]
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    ringKrullDim (Localization.AtPrime Q) = 3 := by
  let a := paramTuple u v z j
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  have _ : IsRegularRing B := isRegularRing_pointBlowup hdim hspan j
  have himage_lt : maximalIdeal S = Ideal.span (paramTuple u v z '' {i : Fin 3 | (i : ℕ) < 3}) := by
    rw [← span_range_paramTuple hspan]; congr 1; ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, i.2, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  have hle3 : ringKrullDim (Localization.AtPrime Q) ≤ 3 :=
    (ringKrullDim_localization_le Q.primeCompl _).trans
      (ringKrullDim_affineBlowup_of_regularSystem_le (le_refl 3)
        (span_range_paramTuple hspan) (spanFinrank_maximalIdeal_eq_three hdim) himage_lt j)
  let ψ : B →+* MvPolynomial (Fin 2) (ResidueField S) :=
    (pointBlowupQuotEquiv hdim hspan j).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
  have hsurj : Function.Surjective ψ :=
    (pointBlowupQuotEquiv hdim hspan j).surjective.comp Ideal.Quotient.mk_surjective
  have haQ : algebraMap S B a ∈ Q := by
    rw [← Ideal.mem_comap, hQ_over]
    exact span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  have hker_eq : RingHom.ker ψ = Ideal.span {algebraMap S B a} := by
    ext b
    change pointBlowupQuotEquiv hdim hspan j
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) b) = 0 ↔ _
    rw [map_eq_zero_iff _ (pointBlowupQuotEquiv hdim hspan j).injective,
      Ideal.Quotient.eq_zero_iff_mem]
  have hker_le : RingHom.ker ψ ≤ Q := by
    rw [hker_eq, Ideal.span_singleton_le_iff_mem]; exact haQ
  have h𝔫_max : (Q.map ψ).IsMaximal := isMaximal_map_of_surjective_ker_le hsurj hker_le
  have hht2 : (Q.map ψ).height = 2 := by
    have h := MvPolynomial.height_eq_natCard_of_isMaximal (k := ResidueField S) (Q.map ψ)
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  obtain ⟨P₁, hP₁_prime, hP₁_ne, hP₁_lt⟩ :
      ∃ P₁ : Ideal (MvPolynomial (Fin 2) (ResidueField S)),
        P₁.IsPrime ∧ P₁ ≠ ⊥ ∧ P₁ < Q.map ψ := by
    have hord : Order.height (⟨Q.map ψ, h𝔫_max.isPrime⟩ :
        PrimeSpectrum (MvPolynomial (Fin 2) (ResidueField S))) = (1 : ℕ) + 1 := by
      rw [← PrimeSpectrum.height_eq_orderHeight]; exact hht2
    obtain ⟨_, ⟨p, hp_lt, hp_ht⟩, _⟩ := Order.height_eq_coe_add_one_iff.mp hord
    exact ⟨p.asIdeal, p.isPrime,
      Ideal.ne_bot_of_height_eq_one ((PrimeSpectrum.height_eq_orderHeight p).trans hp_ht), hp_lt⟩
  have hcomap_Q : (Q.map ψ).comap ψ = Q := comap_map_of_surjective_ker_le hsurj hker_le
  have hcomap_P₁ : P₁.comap ψ < Q := by
    rw [← hcomap_Q]
    refine lt_of_le_of_ne (Ideal.comap_mono hP₁_lt.le) fun hEq ↦ hP₁_lt.ne ?_
    have := congrArg (Ideal.map ψ) hEq
    rwa [Ideal.map_comap_of_surjective ψ hsurj, Ideal.map_comap_of_surjective ψ hsurj] at this
  have hker_lt : RingHom.ker ψ < P₁.comap ψ := by
    refine lt_of_le_of_ne
      (fun b hb ↦ by rw [Ideal.mem_comap, RingHom.mem_ker.mp hb]; exact P₁.zero_mem)
      fun hEq ↦ hP₁_ne ?_
    have := congrArg (Ideal.map ψ) hEq
    rw [Ideal.map_comap_of_surjective ψ hsurj] at this
    rw [← this, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro b hb; rw [Ideal.mem_comap, Ideal.mem_bot]; exact RingHom.mem_ker.mp hb
  have ha0 : a ≠ 0 := by
    have hpow : a ∉ maximalIdeal S ^ 2 := by
      fin_cases j
      · exact notMem_maximalIdeal_sq_of_span_three hdim hspan
      · exact notMem_maximalIdeal_sq_of_span_three hdim
          (u := v) (v := u) (z := z) (by
            rw [← hspan]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto)
      · exact notMem_maximalIdeal_sq_of_span_three hdim
          (u := z) (v := v) (z := u) (by
            rw [← hspan]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto)
    exact fun h0 ↦ hpow (h0 ▸ zero_mem _)
  have hpow : Submonoid.powers a ≤ nonZeroDivisors S := fun _ ⟨n, hn⟩ ↦
    hn ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) n
  have haB0 : algebraMap S B a ≠ 0 := fun h0 ↦ ha0
    (IsLocalization.injective (Localization.Away a) hpow
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  have _ : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hpow
  have _ : IsDomain B := Subalgebra.isDomain B
  have _ : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hbot_lt_ker : (⊥ : Ideal B) < RingHom.ker ψ :=
    bot_lt_iff_ne_bot.mpr fun h0 ↦
      haB0 (Ideal.mem_bot.mp (h0 ▸ hker_eq.symm ▸ Ideal.mem_span_singleton_self _))
  have hge3 : (3 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
    exact WithBot.coe_le_coe.mpr (by
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_ker
      have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hker_lt
      have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hcomap_P₁
      calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by decide
        _ ≤ (⊥ : Ideal B).height + 1 + 1 + 1 := by gcongr; exact bot_le
        _ ≤ (RingHom.ker ψ).height + 1 + 1 := by gcongr
        _ ≤ (P₁.comap ψ).height + 1 := by gcongr
        _ ≤ Q.height := h3)
  exact le_antisymm hle3 hge3

/-- Canonical ring equivalence between `I₁.affineBlowup a` and `I₂.affineBlowup a` when
`I₁ = I₂`, together with induced localization equivalence at primes. -/
theorem affineBlowup_localization_equiv_of_eq {S : Type u} [CommRing S] {I₁ I₂ : Ideal S}
    (hI : I₁ = I₂) (a : S) (Q : Ideal (I₁.affineBlowup a (Localization.Away a))) [Q.IsPrime] :
    let eB : I₁.affineBlowup a (Localization.Away a) ≃+*
        I₂.affineBlowup a (Localization.Away a) :=
      { toFun := fun b ↦ ⟨b.1, hI ▸ b.2⟩, invFun := fun b ↦ ⟨b.1, hI.symm ▸ b.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
    have _ : (Q.map eB.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eB
    ∃ eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime (Q.map eB.toRingHom),
      ∀ r : S, eLoc (algebraMap S (Localization.AtPrime Q) r) =
        algebraMap S (Localization.AtPrime (Q.map eB.toRingHom)) r := by
  intro eB _
  let B₁ := I₁.affineBlowup a (Localization.Away a)
  let B₂ := I₂.affineBlowup a (Localization.Away a)
  let Q' : Ideal B₂ := Q.map eB.toRingHom
  let _ : Algebra B₁ (Localization.AtPrime Q') :=
    ((algebraMap B₂ (Localization.AtPrime Q')).comp eB.toRingHom).toAlgebra
  have hloc : IsLocalization.AtPrime (Localization.AtPrime Q') Q := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun z ↦ ?_, fun {x₁ x₂} h ↦ ?_⟩
    · have hx' : eB x ∈ Q'.primeCompl := fun hm ↦ hx (by
        obtain ⟨b, hb, heq⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp hm
        exact eB.injective heq ▸ hb)
      exact IsLocalization.map_units (Localization.AtPrime Q') ⟨eB x, hx'⟩
    · obtain ⟨⟨r, ⟨s, hs⟩⟩, hrs⟩ := IsLocalization.surj Q'.primeCompl z
      have hs' : eB.symm s ∈ Q.primeCompl := fun hm ↦ hs (by
        have h1 : eB (eB.symm s) ∈ Q' := Ideal.mem_map_of_mem eB.toRingHom hm
        rwa [eB.apply_symm_apply] at h1)
      refine ⟨⟨eB.symm r, ⟨eB.symm s, hs'⟩⟩, ?_⟩
      change z * algebraMap B₂ (Localization.AtPrime Q') (eB (eB.symm s)) =
        algebraMap B₂ (Localization.AtPrime Q') (eB (eB.symm r))
      simpa [eB.apply_symm_apply] using hrs
    · obtain ⟨⟨c, hc⟩, heq⟩ := IsLocalization.exists_of_eq (M := Q'.primeCompl) h
      have hc' : eB.symm c ∈ Q.primeCompl := fun hm ↦ hc (by
        have h1 : eB (eB.symm c) ∈ Q' := Ideal.mem_map_of_mem eB.toRingHom hm
        rwa [eB.apply_symm_apply] at h1)
      exact ⟨⟨eB.symm c, hc'⟩, eB.injective (by simpa [map_mul, eB.apply_symm_apply] using heq)⟩
  let eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime Q' :=
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
      (Localization.AtPrime Q')).toRingEquiv
  refine ⟨eLoc, fun r ↦ ?_⟩
  change IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime Q')
    (algebraMap B₁ (Localization.AtPrime Q) (algebraMap S B₁ r)) = _
  rw [AlgEquiv.commutes]
  rfl

/-- Helper: in an injective chart `ψ : Spec (.of B) ⟶ Z`, any prime `Q` mapping to a closed point
`w' = ψ Q` is maximal in `B`. -/
theorem isMaximal_of_isClosed_chart_image {Z : Scheme.{u}} {B : Type u} [CommRing B]
    (ψ : Spec (.of B) ⟶ Z) (hψ_inj : Function.Injective ψ) (Q : PrimeSpectrum B)
    (hw' : IsClosed ({ψ Q} : Set Z)) : Q.asIdeal.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1), fun J x hQJ hxQ hxJ ↦ ?_⟩
  by_contra h1
  obtain ⟨M, hM_max, hJM⟩ := Ideal.exists_le_maximal J (fun htop ↦ h1 (htop ▸ trivial))
  have hQM : Q ⤳ (⟨M, hM_max.isPrime⟩ : PrimeSpectrum B) :=
    (PrimeSpectrum.le_iff_specializes _ _).mp (hQJ.trans hJM)
  have hEq : ψ ⟨M, hM_max.isPrime⟩ = ψ Q :=
    Set.mem_singleton_iff.mp
      (hw'.closure_eq ▸ specializes_iff_mem_closure.mp (hQM.map ψ.continuous))
  exact hxQ (congrArg PrimeSpectrum.asIdeal (hψ_inj hEq) ▸ hJM hxJ)

/-- Blowing up an ideal sheaf `I` whose support consists of closed points with stalk ideal
`maximalIdeal` and stalk dimension 3 preserves the property that every closed point has stalk
Krull dimension 3. -/
theorem closedPoint_stalkDim_eq_three_of_closedPointIdeal {W : Scheme.{u}}
    [IsRegular W] (I : W.IdealSheafData)
    (hI : ∀ y ∈ (I.support : Set W),
      I.stalkIdeal y = maximalIdeal (W.presheaf.stalk y) ∧
      ringKrullDim (W.presheaf.stalk y) = 3)
    (hclosed : ∀ w : W, IsClosed ({w} : Set W) → ringKrullDim (W.presheaf.stalk w) = 3)
    {w' : I.blowup} (hw' : IsClosed ({w'} : Set I.blowup)) :
    ringKrullDim (I.blowup.presheaf.stalk w') = 3 := by
  let y := I.blowupToBase w'
  have hy_closed : IsClosed ({y} : Set W) := by
    simpa [Set.image_singleton] using (isClosedMap_blowupToBase I) {w'} hw'
  by_cases hy : y ∈ (I.support : Set W)
  · obtain ⟨hIy, hdimy⟩ := hI y hy
    let S := W.presheaf.stalk y
    have _ : IsRegularLocalRing S := ‹IsRegular W›.isRegularLocalRing_stalk y
    obtain ⟨u, v, z, hspan⟩ : ∃ u v z : S, Ideal.span {u, v, z} = maximalIdeal S := by
      let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
      obtain ⟨size, _, gen, _, hg_span, hrank, _⟩ :=
        Ideal.exists_regularSystem_of_quotient (maximalIdeal S)
      have hsize : size = 3 := hrank.symm.trans (spanFinrank_maximalIdeal_eq_three hdimy)
      subst hsize
      refine ⟨gen 0, gen 1, gen 2, ?_⟩
      rw [← hg_span]; congr 1; ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      exact ⟨fun hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩,
        fun ⟨i, hi⟩ ↦ by
          fin_cases i
          · exact Or.inl hi.symm
          · exact Or.inr (Or.inl hi.symm)
          · exact Or.inr (Or.inr hi.symm)⟩
    obtain ⟨u₀, hu₀, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y rfl
    have hs_span : Ideal.span (Set.range (paramTuple u v z)) = I.stalkIdeal y := by
      rw [hIy]; exact span_range_paramTuple hspan
    obtain ⟨j, Q, hQj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal y) hs_span).ge
        (show u₀ ∈ (⊤ : (Proj (grade (I.stalkIdeal y))).Opens) from trivial))
    let a := paramTuple u v z j
    have ha_I : a ∈ I.stalkIdeal y := hs_span ▸ Ideal.subset_span ⟨j, rfl⟩
    let B_I := (I.stalkIdeal y).affineBlowup a (Localization.Away a)
    let ψ := affineBlowupι (Localization.Away a) ha_I ≫ blowupStalkChart I y
    have hψQ : ψ Q = w' := by
      change blowupStalkChart I y (affineBlowupι (Localization.Away a) ha_I Q) = w'
      rw [hQj, hu₀]
    have hψ_inj : Function.Injective ψ :=
      (blowupStalkChart_injective I y).comp
        (affineBlowupι (Localization.Away a) ha_I).isOpenEmbedding.injective
    have _ : Q.asIdeal.IsMaximal := isMaximal_of_isClosed_chart_image ψ hψ_inj Q (hψQ.symm ▸ hw')
    have hQ_over : Q.asIdeal.comap (algebraMap S B_I) = maximalIdeal S := by
      have hcomp_base : ψ ≫ I.blowupToBase =
          Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y := by
        dsimp only [ψ]
        rw [Category.assoc, blowupStalkChart_comp_blowupToBase, ← Category.assoc,
          toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
      have hpt : W.fromSpecStalk y (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) Q) =
          W.fromSpecStalk y (closedPoint S) := by
        rw [Scheme.fromSpecStalk_closedPoint]
        change (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y) Q = y
        rw [← hcomp_base]; change I.blowupToBase (ψ Q) = y; rw [hψQ]
      exact congrArg PrimeSpectrum.asIdeal ((W.fromSpecStalk y).isEmbedding.injective hpt)
    have hiso_ψ : IsIso (ψ.stalkMap Q) := by
      rw [Scheme.Hom.stalkMap_comp]
      exact isIso_comp_of (isIso_stalkMap_blowupStalkChart I y _) inferInstance
    let e_st : I.blowup.presheaf.stalk w' ≃+* Localization.AtPrime Q.asIdeal :=
      (hψQ ▸ (@asIso _ _ _ _ _ hiso_ψ).commRingCatIsoToRingEquiv).trans
        (Spec.stalkIso (.of B_I) Q).commRingCatIsoToRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e_st]
    obtain ⟨eLoc, _⟩ := affineBlowup_localization_equiv_of_eq hIy a Q.asIdeal
    rw [ringKrullDim_eq_of_ringEquiv eLoc]
    let eB : B_I ≃+* (maximalIdeal S).affineBlowup a (Localization.Away a) :=
      { toFun := fun b ↦ ⟨b.1, show b.1 ∈ (maximalIdeal S).affineBlowup a (Localization.Away a)
          from hIy ▸ b.2⟩
        invFun := fun b ↦ ⟨b.1, show b.1 ∈ (I.stalkIdeal y).affineBlowup a (Localization.Away a)
          from hIy.symm ▸ b.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
    have _ : (Q.asIdeal.map eB.toRingHom).IsMaximal := Ideal.map_isMaximal_of_equiv eB
    have hQ'_over : (Q.asIdeal.map eB.toRingHom).comap (algebraMap S _) = maximalIdeal S := by
      ext r; simp only [Ideal.mem_comap]
      have hr_iff : r ∈ maximalIdeal S ↔ algebraMap S B_I r ∈ Q.asIdeal := by
        rw [← hQ_over]; rfl
      rw [hr_iff]
      exact ⟨fun h ↦ by
        obtain ⟨b, hb, heq⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp h
        have heq' : eB b = eB (algebraMap S B_I r) := heq
        exact eB.injective heq' ▸ hb,
        fun h ↦ Ideal.mem_map_of_mem eB.toRingHom h⟩
    exact ringKrullDim_localization_pointBlowup_of_isMaximal hdimy hspan j
      (Q.asIdeal.map eB.toRingHom) hQ'_over
  · let U : W.Opens := I.support.compl
    have _ : IsIso (I.blowupToBase ∣_ U) :=
      I.isIso_blowupToBase_restrict_of_disjoint_support disjoint_compl_left
    have hiso : IsIso (I.blowupToBase.stalkMap w') :=
      isIso_stalkMap_of_isIso_morphismRestrict I.blowupToBase (U := U) hy
    rw [← ringKrullDim_eq_of_ringEquiv (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv]
    exact hclosed y hy_closed

end PointBlowupFiberAlgebra

/-! ### Section 3: 3D Regular-Curve-Blowup Fiber and 2D Generic-Point Classification -/

section CurveBlowupFiberAlgebra

/-- Helper: on the `u`-chart `B = (Ideal.span {u, z}).affineBlowup u` of a 3D regular local ring
`S`, `⊥ < Ideal.span {u_B} < RingHom.ker (curveBlowupFiberHom hdim hspan)` is a strict chain of
primes in `B`. -/
private lemma curveBlowup_u_prime_chain {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
    let ψ := curveBlowupFiberHom hdim hspan
    IsDomain B ∧
    (Ideal.span {algebraMap S B u}).IsPrime ∧
    (RingHom.ker ψ).IsPrime ∧
    (⊥ : Ideal B) < Ideal.span {algebraMap S B u} ∧
    Ideal.span {algebraMap S B u} < RingHom.ker ψ := by
  intro B ψ
  have hu2 : u ∉ maximalIdeal S ^ 2 := notMem_maximalIdeal_sq_of_span_three hdim hspan
  have hu0 : u ≠ 0 := fun h0 ↦ hu2 (h0 ▸ zero_mem _)
  have hpow : Submonoid.powers u ≤ nonZeroDivisors S := fun _ ⟨n, hn⟩ ↦
    hn ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero hu0) n
  have _ : IsDomain (Localization.Away u) := IsLocalization.isDomain_localization hpow
  have hdomB : IsDomain B := Subalgebra.isDomain B
  have huB0 : algebraMap S B u ≠ 0 := fun h0 ↦ hu0
    (IsLocalization.injective (Localization.Away u) hpow
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  have ⟨_, hp_prime, _, hvp⟩ := span_pair_dim3_props hdim hspan
  have _ : IsDomain (S ⧸ Ideal.span {u, z}) := (Ideal.Quotient.isDomain_iff_prime _).mpr hp_prime
  have hu_prime : (Ideal.span {algebraMap S B u}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp
      ((curveBlowupQuotEquiv hdim hspan).toMulEquiv.isDomain_iff.mpr inferInstance)
  have hker_prime : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hbot_lt : (⊥ : Ideal B) < Ideal.span {algebraMap S B u} :=
    bot_lt_iff_ne_bot.mpr fun h0 ↦ huB0 (Ideal.span_singleton_eq_bot.mp h0)
  have hle_ker : Ideal.span {algebraMap S B u} ≤ RingHom.ker ψ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change curveBlowupFiberHom hdim hspan (algebraMap S _ u) = 0
    rw [curveBlowupFiberHom_algebraMap]
    have hu0' : residue S u = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hspan ▸ Ideal.subset_span (by simp))
    rw [hu0', map_zero]
  have hv_mem_ker : algebraMap S B v ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker]
    change curveBlowupFiberHom hdim hspan (algebraMap S _ v) = 0
    rw [curveBlowupFiberHom_algebraMap]
    have hv0' : residue S v = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hspan ▸ Ideal.subset_span (by simp))
    rw [hv0', map_zero]
  have hv_not_u : algebraMap S B v ∉ Ideal.span {algebraMap S B u} := by
    intro hv_in
    have h0 : Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) (algebraMap S B v) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hv_in
    have h1 := congrArg (curveBlowupQuotEquiv hdim hspan) h0
    rw [curveBlowupQuotEquiv_algebraMap, map_zero] at h1
    exact hvp (Ideal.Quotient.eq_zero_iff_mem.mp (C_eq_zero.mp h1))
  exact ⟨hdomB, hu_prime, hker_prime, hbot_lt,
    lt_of_le_of_ne hle_ker fun hEq ↦ hv_not_u (hEq ▸ hv_mem_ker)⟩

private def curveTuple3 {S : Type u} (u v z : S) : Fin 3 → S
  | 0 => u
  | 1 => z
  | 2 => v

private lemma ringKrullDim_curveBlowup_u_le_three {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    ringKrullDim ((Ideal.span {u, z}).affineBlowup u (Localization.Away u)) ≤ 3 := by
  have hx_span : Ideal.span (Set.range (curveTuple3 u v z)) = maximalIdeal S := by
    rw [← hspan]; congr 1; ext a
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    change (u = a ∨ z = a ∨ v = a) ↔ (a = u ∨ a = v ∨ a = z); tauto
  have hI_eq : Ideal.span {u, z} = Ideal.span (curveTuple3 u v z '' {j : Fin 3 | (j : ℕ) < 2}) := by
    congr 1; ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨j, hj, hja⟩ ↦ ?_⟩
    · rcases h with rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
    · fin_cases j <;> [exact Or.inl hja.symm; exact Or.inr hja.symm; exact absurd hj (by decide)]
  exact ringKrullDim_affineBlowup_of_regularSystem_le (by omega : 2 ≤ 3)
    hx_span (spanFinrank_maximalIdeal_eq_three hdim) hI_eq (0 : Fin 2)

/-- Every maximal ideal `Q` lying over `maximalIdeal S` on the `u`-chart of the blowup along
`Ideal.span {u, z}` has localization Krull dimension equal to `3`. -/
theorem ringKrullDim_localization_curveBlowup_of_isMaximal {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (Q : Ideal ((Ideal.span {u, z}).affineBlowup u (Localization.Away u))) [Q.IsMaximal]
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    ringKrullDim (Localization.AtPrime Q) = 3 := by
  let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
  let ψ := curveBlowupFiberHom hdim hspan
  have _ : IsRegularRing B := isRegularRing_curveBlowup_u hdim hspan
  have hle3 : ringKrullDim (Localization.AtPrime Q) ≤ 3 :=
    (ringKrullDim_localization_le Q.primeCompl _).trans
      (ringKrullDim_curveBlowup_u_le_three hdim hspan)
  obtain ⟨_, hu_prime, hker_prime, hbot_lt, hu_lt_ker⟩ := curveBlowup_u_prime_chain hdim hspan
  have hker_le : RingHom.ker ψ ≤ Q := curveBlowupFiberHom_ker_le hdim hspan Q hQ_over
  have hsurj : Function.Surjective ψ := curveBlowupFiberHom_surjective hdim hspan
  have hQ_map_max : (Q.map ψ).IsMaximal := isMaximal_map_of_surjective_ker_le hsurj hker_le
  have hker_lt_Q : RingHom.ker ψ < Q := lt_of_le_of_ne hker_le fun hEq ↦ by
    have hmap_bot : Q.map ψ = ⊥ := by
      rw [← hEq, eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro b hb; rw [Ideal.mem_comap, Ideal.mem_bot]; exact RingHom.mem_ker.mp hb
    have hnot_field : ¬ IsField (Polynomial (ResidueField S)) := fun hf ↦
      Polynomial.X_ne_zero (R := ResidueField S) (by
        obtain ⟨y, hy⟩ := hf.mul_inv_cancel (Polynomial.X_ne_zero (R := ResidueField S))
        have hdeg := congrArg Polynomial.natDegree hy
        rw [Polynomial.natDegree_one] at hdeg
        have hy0 : y ≠ 0 := fun h0 ↦
          one_ne_zero (α := Polynomial (ResidueField S)) (by rw [← hy, h0, mul_zero])
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hy0, Polynomial.natDegree_X] at hdeg
        omega)
    have hfield := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (hmap_bot ▸ hQ_map_max)
    exact hnot_field ((RingEquiv.quotientBot _).symm.toMulEquiv.isField hfield)
  have hge3 : (3 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
    exact WithBot.coe_le_coe.mpr (by
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
      have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hu_lt_ker
      have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hker_lt_Q
      calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by decide
        _ ≤ (⊥ : Ideal B).height + 1 + 1 + 1 := by gcongr; exact bot_le
        _ ≤ (Ideal.span {algebraMap S B u}).height + 1 + 1 := by gcongr
        _ ≤ (RingHom.ker ψ).height + 1 := by gcongr
        _ ≤ Q.height := h3)
  exact le_antisymm hle3 hge3

/-- **No height-2 fiber prime contains the strict transform** on the `u`-chart of a permissible
regular-curve blowup: if `f ≠ 0`, `f ∈ (u, z)^m`, `m = ordMax f`, `algebraMap S B f = u^m * f_B`,
and `Q` is a prime of `B` over `maximalIdeal S` with `ringKrullDim (Localization.AtPrime Q) = 2`,
then `f_B ∉ Q`. -/
theorem curveBlowup_dim3_fiber_prime_notMem {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} (hf0 : f ≠ 0) (hf_curve : f ∈ Ideal.span {u, z} ^ ordMax f)
    {f_B : (Ideal.span {u, z}).affineBlowup u (Localization.Away u)}
    (hf_eq : algebraMap S _ f = algebraMap S _ u ^ ordMax f * f_B)
    (Q : Ideal ((Ideal.span {u, z}).affineBlowup u (Localization.Away u))) [Q.IsPrime]
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S)
    (hQ_dim : ringKrullDim (Localization.AtPrime Q) = 2) :
    f_B ∉ Q := by
  let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
  let ψ := curveBlowupFiberHom hdim hspan
  obtain ⟨_, hu_prime, hker_prime, hbot_lt, hu_lt_ker⟩ := curveBlowup_u_prime_chain hdim hspan
  have hker_le : RingHom.ker ψ ≤ Q := curveBlowupFiberHom_ker_le hdim hspan Q hQ_over
  have hQ_eq_ker : Q = RingHom.ker ψ := by
    by_contra hne
    have hlt : RingHom.ker ψ < Q := lt_of_le_of_ne hker_le (Ne.symm hne)
    have hge3 : (3 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
      exact WithBot.coe_le_coe.mpr (by
        have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
        have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hu_lt_ker
        have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
        calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by decide
          _ ≤ (⊥ : Ideal B).height + 1 + 1 + 1 := by gcongr; exact bot_le
          _ ≤ (Ideal.span {algebraMap S B u}).height + 1 + 1 := by gcongr
          _ ≤ (RingHom.ker ψ).height + 1 := by gcongr
          _ ≤ Q.height := h3)
    rw [hQ_dim] at hge3; exact absurd hge3 (by decide)
  have hzI : z ∈ Ideal.span {u, z} := Ideal.subset_span (by simp)
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair (ordMax f) hf_curve
  have hfB_sum := strictTransform_eq_sum_divBy_pow hzI hc_eq hf_eq
  have hψ_fB : ψ f_B =
      ∑ k : Fin (ordMax f + 1), Polynomial.C (residue S (c k)) * Polynomial.X ^ k.1 := by
    rw [hfB_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_pow, curveBlowupFiberHom_algebraMap, curveBlowupFiberHom_divBy_z]
  have hψ_ne : ψ f_B ≠ 0 := by
    rw [hψ_fB]
    exact homog_poly_ne_zero_of_notMem_pow (hspan ▸ Ideal.subset_span (by simp))
      (hspan ▸ Ideal.subset_span (by simp)) hc_eq (notMem_maximalIdeal_pow_ordMax_succ hf0)
      (residue S) (fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mp hr)
  intro hfQ
  rw [hQ_eq_ker, RingHom.mem_ker] at hfQ
  exact hψ_ne hfQ

/-- Blowing up a regular curve `I = vanishingIdeal ⟨closure {η}, _⟩` (`Order.coheight η = 2`,
`IsRegularCurve W η`) preserves the property that every closed point has stalk Krull dimension 3. -/
theorem closedPoint_stalkDim_eq_three_of_regularCurveBlowup {W : Scheme.{u}}
    [IsRegular W] (hdim : topologicalKrullDim W ≤ 3) {η : W} (hη : Order.coheight η = 2)
    (hreg : IsRegularCurve W η)
    (hclosed : ∀ w : W, IsClosed ({w} : Set W) → ringKrullDim (W.presheaf.stalk w) = 3)
    {w' : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).blowup}
    (hw' : IsClosed ({w'} : Set _)) :
    ringKrullDim ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).blowup.presheaf.stalk w') = 3 := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  let y := I.blowupToBase w'
  have hy_closed : IsClosed ({y} : Set W) := by
    simpa [Set.image_singleton] using (isClosedMap_blowupToBase I) {w'} hw'
  by_cases hy : y ∈ (I.support : Set W)
  · have hy_cl : y ∈ closure ({η} : Set W) := by
      change y ∈ ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).support : Set W) at hy
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hy
    have hdimy : ringKrullDim (W.presheaf.stalk y) = 3 := hclosed y hy_closed
    have hy_ne : y ≠ η := fun h ↦ by
      rw [h, ringKrullDim_stalk_eq_coheight, hη] at hdimy; exact absurd hdimy (by decide)
    have ⟨_, _, _, hp_dim⟩ := coheight_and_dim_quotient_of_specializes_curve hdim hη
      (specializes_iff_mem_closure.mpr hy_cl) hy_ne
    let S := W.presheaf.stalk y
    have _ : IsRegularLocalRing S := ‹IsRegular W›.isRegularLocalRing_stalk y
    have _ : IsRegularLocalRing (S ⧸ I.stalkIdeal y) :=
      (isRegularCurve_iff_forall_ne η).mp hreg y hy_cl hy_ne
    obtain ⟨u, v, z, hspan, hIy⟩ :=
      exists_regularSystem_of_isRegularLocalRing_quotient_dim3 hdimy (I.stalkIdeal y) hp_dim
    obtain ⟨u₀, hu₀, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y rfl
    have hs_span : Ideal.span (Set.range (pairTuple u z)) = I.stalkIdeal y := by
      rw [hIy]; congr 1; ext a
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
        IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      change (u = a ∨ z = a) ↔ (a = u ∨ a = z); tauto
    obtain ⟨k, Q, hQk⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal y) hs_span).ge
        (show u₀ ∈ (⊤ : (Proj (grade (I.stalkIdeal y))).Opens) from trivial))
    suffices hchart : ∀ {u' z' : S}, Ideal.span {u', v, z'} = maximalIdeal S →
        I.stalkIdeal y = Ideal.span {u', z'} →
        ∀ (hu' : u' ∈ I.stalkIdeal y)
          (Q' : Spec (.of ((I.stalkIdeal y).affineBlowup u' (Localization.Away u')))),
          (affineBlowupι (Localization.Away u') hu' ≫ blowupStalkChart I y) Q' = w' →
          ringKrullDim (I.blowup.presheaf.stalk w') = 3 by
      match k, Q, hQk with
      | 0, Q, hQk =>
        let Q₀ : Spec (.of ((I.stalkIdeal y).affineBlowup u (Localization.Away u))) := Q
        exact hchart hspan hIy (hIy ▸ Ideal.subset_span (by simp)) Q₀ (by
          change blowupStalkChart I y (affineBlowupι (Localization.Away u) _ Q₀) = w'
          exact (congrArg (blowupStalkChart I y) hQk).trans hu₀)
      | 1, Q, hQk =>
        let Q₁ : Spec (.of ((I.stalkIdeal y).affineBlowup z (Localization.Away z))) := Q
        exact hchart (by rw [← hspan]; congr 1; ext x; simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff]; tauto)
          (by rw [hIy]; congr 1; ext x; simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff]; tauto) (hIy ▸ Ideal.subset_span (by simp)) Q₁ (by
            change blowupStalkChart I y (affineBlowupι (Localization.Away z) _ Q₁) = w'
            exact (congrArg (blowupStalkChart I y) hQk).trans hu₀)
    intro u' z' hspan' hIy' hu' Q' hψQ'
    let B_I := (I.stalkIdeal y).affineBlowup u' (Localization.Away u')
    let ψ : Spec (.of B_I) ⟶ I.blowup :=
      affineBlowupι (Localization.Away u') hu' ≫ blowupStalkChart I y
    have hψ_inj : Function.Injective ψ :=
      (blowupStalkChart_injective I y).comp
        (affineBlowupι (Localization.Away u') hu').isOpenEmbedding.injective
    have _ : Q'.asIdeal.IsMaximal := isMaximal_of_isClosed_chart_image ψ hψ_inj Q' (hψQ'.symm ▸ hw')
    have hQ_over : Q'.asIdeal.comap (algebraMap S B_I) = maximalIdeal S := by
      have hcomp_base : ψ ≫ I.blowupToBase =
          Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y := by
        dsimp only [ψ]
        rw [Category.assoc, blowupStalkChart_comp_blowupToBase, ← Category.assoc,
          toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
      have hpt : W.fromSpecStalk y (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) Q') =
          W.fromSpecStalk y (closedPoint S) := by
        rw [Scheme.fromSpecStalk_closedPoint]
        change (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y) Q' = y
        rw [← hcomp_base]; change I.blowupToBase (ψ Q') = y; rw [hψQ']
      exact congrArg PrimeSpectrum.asIdeal ((W.fromSpecStalk y).isEmbedding.injective hpt)
    have hiso_ψ : IsIso (ψ.stalkMap Q') := by
      dsimp only [ψ]
      rw [Scheme.Hom.stalkMap_comp]
      exact isIso_comp_of (isIso_stalkMap_blowupStalkChart I y _) inferInstance
    let e_st : I.blowup.presheaf.stalk w' ≃+* Localization.AtPrime Q'.asIdeal :=
      (hψQ' ▸ (@asIso _ _ _ _ _ hiso_ψ).commRingCatIsoToRingEquiv).trans
        (Spec.stalkIso (.of B_I) Q').commRingCatIsoToRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e_st]
    obtain ⟨eLoc, _⟩ := affineBlowup_localization_equiv_of_eq hIy' u' Q'.asIdeal
    rw [ringKrullDim_eq_of_ringEquiv eLoc]
    let eB : B_I ≃+* (Ideal.span {u', z'}).affineBlowup u' (Localization.Away u') :=
      { toFun := fun b ↦ ⟨b.1,
          show b.1 ∈ (Ideal.span {u', z'}).affineBlowup u' (Localization.Away u') from hIy' ▸ b.2⟩
        invFun := fun b ↦ ⟨b.1,
          show b.1 ∈ (I.stalkIdeal y).affineBlowup u' (Localization.Away u') from hIy'.symm ▸ b.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
    have _ : (Q'.asIdeal.map eB.toRingHom).IsMaximal := Ideal.map_isMaximal_of_equiv eB
    have hQ'_over : (Q'.asIdeal.map eB.toRingHom).comap (algebraMap S _) = maximalIdeal S := by
      ext r; simp only [Ideal.mem_comap]
      have hr_iff : r ∈ maximalIdeal S ↔ algebraMap S B_I r ∈ Q'.asIdeal := by
        rw [← hQ_over]; rfl
      rw [hr_iff]
      exact ⟨fun h ↦ by
        obtain ⟨b, hb, heq⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp h
        have heq' : eB b = eB (algebraMap S B_I r) := heq
        exact eB.injective heq' ▸ hb,
        fun h ↦ Ideal.mem_map_of_mem eB.toRingHom h⟩
    exact ringKrullDim_localization_curveBlowup_of_isMaximal hdimy hspan'
      (Q'.asIdeal.map eB.toRingHom) hQ'_over
  · let U : W.Opens := I.support.compl
    have _ : IsIso (I.blowupToBase ∣_ U) :=
      I.isIso_blowupToBase_restrict_of_disjoint_support disjoint_compl_left
    have hiso : IsIso (I.blowupToBase.stalkMap w') :=
      isIso_stalkMap_of_isIso_morphismRestrict I.blowupToBase (U := U) hy
    rw [← ringKrullDim_eq_of_ringEquiv (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv]
    exact hclosed y hy_closed

end CurveBlowupFiberAlgebra

end AlgebraicGeometry
