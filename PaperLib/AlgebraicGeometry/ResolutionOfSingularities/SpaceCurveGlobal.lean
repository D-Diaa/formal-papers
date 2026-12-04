/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveRegular
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ProperCurveLocus

import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Global Phase I: Equimultiple-Curve Desingularization via `δ`-Invariant Induction

This module proves the global Phase I curve-regularization theorem for 3-dimensional embedded
hypersurfaces `H : EmbeddedHypersurface W X ι` proper over a complete Noetherian local base
(re-exporting `SpaceCurveRegular`, `SpaceCurvePhase`, and `SpaceCurveLocus`):

1. `singularPointsOnCurve`, `curveDelta`, `totalCurveDelta`: finite singular locus and total
   `δ`-invariant of equimultiple curves of maximum multiplicity `m ≥ 2`.
2. `exists_embeddedBlowupTower_allEquimultipleCurvesRegular`: a finite sequence of permissible
   closed-point blowups inside `equimultipleLocus _ m` produces a model with
   `AllEquimultipleCurvesRegular H' m`, preserving `multAt ≤ m`, `EquidimThree`,
   `HasNonemptyOpenRegular`, and properness over `Spec (.of R)`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti
open TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra

namespace AlgebraicGeometry

/-! ### Section 1: Helpers for Curve Subschemes, Blowup Complement, and `δ`-Transport -/

section Helpers

private theorem deltaInvariant_eq_deltaAtQuotient {R B : Type u} [CommRing R] [CommRing B]
    {J : Ideal R} [J.IsPrime] {q Q : Ideal B} [Q.IsPrime]
    (e_st : R ≃+* Localization.AtPrime Q)
    (hJ : J.map e_st.toRingHom = q.map (algebraMap B (Localization.AtPrime Q))) :
    deltaInvariant (R ⧸ J) = deltaAtQuotient q Q := by
  let eQuot := Ideal.quotientEquiv J _ e_st hJ.symm
  have _ : IsDomain (Localization.AtPrime Q ⧸ q.map (algebraMap B (Localization.AtPrime Q))) :=
    eQuot.symm.toMulEquiv.isDomain _
  rw [deltaAtQuotient_eq_deltaInvariant]
  exact deltaInvariant_eq_of_ringEquiv eQuot

private theorem exists_span_three_eq_max' {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) :
    ∃ u v z : S, Ideal.span {u, v, z} = maximalIdeal S := by
  let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
  obtain ⟨size, _, gen, _, hspan_gen, hrank, _⟩ :=
    Ideal.exists_regularSystem_of_quotient (maximalIdeal S)
  have hsize : size = 3 := hrank.symm.trans (spanFinrank_maximalIdeal_eq_three hdim)
  subst hsize
  refine ⟨gen 0, gen 1, gen 2, ?_⟩
  rw [← hspan_gen]; congr 1; ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
    fun ⟨i, hi⟩ ↦ by
      fin_cases i
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inl hi.symm)
      · exact Or.inr (Or.inr hi.symm)⟩

private theorem isNoetherian_subscheme_of_isNoetherian' {W : Scheme.{u}} [IsNoetherian W]
    (I : W.IdealSheafData) : IsNoetherian I.subscheme := by
  have _ : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have _ : CompactSpace I.subscheme :=
    ⟨I.subschemeι.isClosedEmbedding.isCompact_iff.mpr (by
      rw [Set.image_univ]; exact I.subschemeι.isClosedEmbedding.isClosed_range.isCompact)⟩
  exact ⟨⟩

private theorem topologicalKrullDim_curve_le_one' {W : Scheme.{u}}
    (hdimW : topologicalKrullDim W ≤ 3) {η : W} (hη : Order.coheight η = 2) :
    topologicalKrullDim
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme ≤
        1 := by
  let Z : Closeds W := ⟨closure ({η} : Set W), isClosed_closure⟩
  let I_Z := Scheme.IdealSheafData.vanishingIdeal Z
  let C := I_Z.subscheme
  let j := I_Z.subschemeι
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun c ↦ ?_
  suffices hco : Order.coheight c ≤ 1 by exact WithBot.coe_le_coe.mpr hco
  rw [Order.coheight_le_iff]
  intro l _
  by_contra hgt
  have hl_len : 2 ≤ l.length := by
    have hlt1 : (1 : ℕ∞) < (l.length : ℕ∞) := not_le.mp hgt
    have : 1 < l.length := by exact_mod_cast hlt1
    omega
  let c₀ : C := l ⟨0, by omega⟩
  let c₁ : C := l ⟨1, by omega⟩
  let c₂ : C := l ⟨2, by omega⟩
  have h01 : c₀ < c₁ := l.strictMono (show (⟨0, by omega⟩ : Fin (l.length + 1)) < ⟨1, by omega⟩ from
    Nat.zero_lt_one)
  have h12 : c₁ < c₂ := l.strictMono (show (⟨1, by omega⟩ : Fin (l.length + 1)) < ⟨2, by omega⟩ from
    Nat.lt_succ_self 1)
  have hsp21 : j c₂ ⤳ j c₁ := (Scheme.le_iff_specializes.mp h12.le).map j.continuous
  have hsp10 : j c₁ ⤳ j c₀ := (Scheme.le_iff_specializes.mp h01.le).map j.continuous
  have hne21 : j c₂ ≠ j c₁ := fun h ↦ h12.ne' (j.isClosedEmbedding.injective h)
  have hne10 : j c₁ ≠ j c₀ := fun h ↦ h01.ne' (j.isClosedEmbedding.injective h)
  have hjc₂_mem : j c₂ ∈ closure ({η} : Set W) := by
    have h1 : j c₂ ∈ Set.range j := ⟨c₂, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      at h1
    exact h1
  have hlt_step : ∀ {a b : W}, a ⤳ b → a ≠ b → Order.coheight a < Order.coheight b :=
    fun {a _} hab hne ↦ Order.coheight_strictAnti
      (lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hab,
        fun hba ↦ hne (hab.antisymm (Scheme.le_iff_specializes.mp hba)).eq⟩)
      ((WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim a).trans hdimW)).trans_lt
        (by decide))
  have hco2 : (2 : ℕ∞) ≤ Order.coheight (j c₂) :=
    hη ▸ Order.coheight_anti (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr
      hjc₂_mem))
  have hco1 : (3 : ℕ∞) ≤ Order.coheight (j c₁) :=
    Order.succ_le_of_lt (hco2.trans_lt (hlt_step hsp21 hne21))
  have hco0 : (4 : ℕ∞) ≤ Order.coheight (j c₀) :=
    Order.succ_le_of_lt (hco1.trans_lt (hlt_step hsp10 hne10))
  have hle3 : Order.coheight (j c₀) ≤ 3 :=
    WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim (j c₀)).trans hdimW)
  exact absurd (hco0.trans hle3) (by decide)

/-- `I.blowupToBase` is injective on points mapping outside `I.support`. -/
private theorem blowupToBase_inj_of_notMem_support {W : Scheme.{u}} (I : W.IdealSheafData)
    {x₁ x₂ : I.blowup} (hx₁ : I.blowupToBase x₁ ∉ (I.support : Set W))
    (hx₂ : I.blowupToBase x₂ ∉ (I.support : Set W))
    (heq : I.blowupToBase x₁ = I.blowupToBase x₂) : x₁ = x₂ := by
  let U : W.Opens := I.support.compl
  let f := I.blowupToBase ∣_ U
  have _ : IsIso f := I.isIso_blowupToBase_restrict_compl_support
  let p₁ : (I.blowupToBase ⁻¹ᵁ U).toScheme := ⟨x₁, hx₁⟩
  let p₂ : (I.blowupToBase ⁻¹ᵁ U).toScheme := ⟨x₂, hx₂⟩
  have hfp : f p₁ = f p₂ := U.ι.isOpenEmbedding.injective <| by
    change (f ≫ U.ι) p₁ = (f ≫ U.ι) p₂
    rw [morphismRestrict_ι]; exact heq
  have hinv := congrArg (inv f) hfp
  have hid₁ : inv f (f p₁) = p₁ := by
    change (f ≫ inv f) p₁ = p₁; rw [IsIso.hom_inv_id]; rfl
  have hid₂ : inv f (f p₂) = p₂ := by
    change (f ≫ inv f) p₂ = p₂; rw [IsIso.hom_inv_id]; rfl
  rw [hid₁, hid₂] at hinv
  exact congrArg Subtype.val hinv

end Helpers

/-! ### Section 2: Curve `δ`-Invariant and Global Phase I Equimultiple-Curve Desingularization -/

section PhaseICurveDesingularization

/-- The set of singular points on the 1-dimensional integral closed subscheme `closure {η}`. -/
def singularPointsOnCurve (W : Scheme.{u}) (η : W) : Set W :=
  { y : W | y ∈ closure ({η} : Set W) ∧
    ¬ IsRegularLocalRing (W.presheaf.stalk y ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y) }

@[simp]
theorem mem_singularPointsOnCurve_iff (W : Scheme.{u}) (η y : W) :
    y ∈ singularPointsOnCurve W η ↔
      y ∈ closure ({η} : Set W) ∧
        ¬ IsRegularLocalRing (W.presheaf.stalk y ⧸
          (Scheme.IdealSheafData.vanishingIdeal
            ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y) :=
  Iff.rfl

/-- Total `δ`-invariant of the curve `closure {η}`, summed over its singular points. -/
noncomputable def curveDelta (W : Scheme.{u}) (η : W) : ℕ :=
  ∑ᶠ y ∈ singularPointsOnCurve W η,
    deltaInvariant (W.presheaf.stalk y ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y)

/-- Total `δ`-invariant across all equimultiple curves of multiplicity `≥ m`. -/
noncomputable def totalCurveDelta {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (m : ℕ) : ℕ :=
  ∑ᶠ η ∈ equimultipleCurves H m, curveDelta W η

/-- Every singular point `y ∈ singularPointsOnCurve W η` satisfies `y ≠ η` and is a closed point. -/
private theorem ne_and_isClosed_of_mem_singularPointsOnCurve {W : Scheme.{u}}
    (hdim : topologicalKrullDim W ≤ 3) {η y : W} (hη : Order.coheight η = 2)
    (hy : y ∈ singularPointsOnCurve W η) :
    y ≠ η ∧ IsClosed ({y} : Set W) ∧ ringKrullDim (W.presheaf.stalk y ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y) = 1 := by
  have hne : y ≠ η := by
    intro heq; subst heq
    apply hy.2
    rw [stalkIdeal_vanishingIdeal_closure_singleton_self]
    let _ : Field (W.presheaf.stalk y ⧸ maximalIdeal (W.presheaf.stalk y)) :=
      Ideal.Quotient.field (maximalIdeal _)
    infer_instance
  have ⟨_, _, hcl, hdim1⟩ := coheight_and_dim_quotient_of_specializes_curve hdim hη
    (specializes_iff_mem_closure.mpr hy.1) hne
  exact ⟨hne, hcl, hdim1⟩

/-- `singularPointsOnCurve W η` is empty iff `IsRegularCurve W η`. -/
private theorem singularPointsOnCurve_eq_empty_iff {W : Scheme.{u}} [IsLocallyNoetherian W]
    {η : W} : singularPointsOnCurve W η = ∅ ↔ IsRegularCurve W η := by
  rw [isRegularCurve_iff_forall_ne, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h y hy hne; by_contra hsing; exact h y ⟨hy, hsing⟩
  · intro h y ⟨hy, hsing⟩
    by_cases hne : y = η
    · subst hne; apply hsing
      rw [stalkIdeal_vanishingIdeal_closure_singleton_self]
      let _ : Field (W.presheaf.stalk y ⧸ maximalIdeal (W.presheaf.stalk y)) :=
        Ideal.Quotient.field (maximalIdeal _)
      infer_instance
    · exact hsing (h y hy hne)

/-- Every stalk quotient of `closure {η}` on a 3D Noetherian scheme proper over a complete
Noetherian local ring `R` is an N-1 ring. -/
private theorem isN1_curve_stalk_of_isProper_specComplete {W : Scheme.{u}} [IsNoetherian W]
    (hdim : topologicalKrullDim W ≤ 3) {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (π : W ⟶ Spec (.of R)) [IsProper π] {η : W} (hη : Order.coheight η = 2)
    {y : W} (hy : y ∈ closure ({η} : Set W)) :
    TauCeti.Ring.IsN1 (W.presheaf.stalk y ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y) := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  have _ : IsNoetherian I.subscheme := isNoetherian_subscheme_of_isNoetherian' I
  obtain ⟨c, hc⟩ : y ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hy
  let eC : (W.presheaf.stalk y ⧸ I.stalkIdeal y) ≃+* I.subscheme.presheaf.stalk c := by
    have h1 := stalkQuotEquiv I.subschemeι c
    rw [hc, Scheme.IdealSheafData.ker_subschemeι I] at h1
    exact h1
  have _ : TauCeti.Ring.IsN1 (I.subscheme.presheaf.stalk c) :=
    isN1_stalk_of_isProper_specComplete (topologicalKrullDim_curve_le_one' hdim hη)
      (I.subschemeι ≫ π) c
  exact isN1_of_ringEquiv eC

/-- `singularPointsOnCurve W η` is finite on any 3D Noetherian scheme proper over a Noetherian
local ring `R`. -/
private theorem finite_singularPointsOnCurve {W : Scheme.{u}} [IsNoetherian W]
    (hdim : topologicalKrullDim W ≤ 3) {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (π : W ⟶ Spec (.of R)) [IsProper π]
    {η : W} (hη : Order.coheight η = 2) :
    (singularPointsOnCurve W η).Finite := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  have _ : IsNoetherian I.subscheme := isNoetherian_subscheme_of_isNoetherian' I
  have hdimC := topologicalKrullDim_curve_le_one' hdim hη
  obtain ⟨U, hUne, hUreg⟩ := hasNonemptyOpenRegular_of_isProper_specLocal hdimC (I.subschemeι ≫ π)
  let Z : Set I.subscheme := (U : Set I.subscheme)ᶜ
  have hZ_closed : IsClosed Z := U.isOpen.isClosed_compl
  have hgen_in_U : genericPoint I.subscheme ∈ U := by
    obtain ⟨u, hu⟩ := hUne
    exact (genericPoint_specializes u).mem_open U.isOpen hu
  have hZ_all_closed : ∀ c ∈ Z, IsClosed ({c} : Set I.subscheme) := fun c hc ↦ by
    have hc_ne : c ≠ genericPoint I.subscheme := fun h ↦ hc (h ▸ hgen_in_U)
    have hco_ge : 1 ≤ Order.coheight c := by
      rw [Order.one_le_iff_pos, Order.coheight_pos]
      intro hmax
      exact hc_ne ((genericPoint_specializes c).antisymm
        (Scheme.le_iff_specializes.mp (hmax (Scheme.le_iff_specializes.mpr
          (genericPoint_specializes c))))).eq.symm
    have hco_le : Order.coheight c ≤ 1 :=
      WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim c).trans hdimC)
    have hco1 : Order.coheight c = 1 := le_antisymm hco_le hco_ge
    rw [← closure_eq_iff_isClosed]
    refine subset_antisymm (fun d hd ↦ ?_) subset_closure
    rw [Set.mem_singleton_iff]
    by_contra hne
    have hsp : c ⤳ d := specializes_iff_mem_closure.mpr hd
    have hlt_le : d < c := lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hsp,
      fun hba ↦ hne (hsp.antisymm (Scheme.le_iff_specializes.mp hba)).eq.symm⟩
    have hge2 : (2 : ℕ∞) ≤ Order.coheight d := by
      have := Order.coheight_strictAnti hlt_le
      rw [hco1] at this; exact Order.succ_le_of_lt (this (by decide))
    have hle1 : Order.coheight d ≤ 1 :=
      WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim d).trans hdimC)
    exact absurd (hge2.trans hle1) (by decide)
  have hZ_fin : Z.Finite := isFinite_of_isClosed_forall_isClosed_singleton hZ_closed hZ_all_closed
  refine (hZ_fin.image I.subschemeι).subset fun y hy ↦ ?_
  obtain ⟨c, hc⟩ : y ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hy.1
  refine ⟨c, ?_, hc⟩
  intro hcU
  have hreg_c : IsRegularLocalRing (I.subscheme.presheaf.stalk c) := hUreg hcU
  let eC : (W.presheaf.stalk y ⧸ I.stalkIdeal y) ≃+* I.subscheme.presheaf.stalk c := by
    have h1 := stalkQuotEquiv I.subschemeι c
    rw [hc, Scheme.IdealSheafData.ker_subschemeι I] at h1
    exact h1
  exact hy.2 (.of_ringEquiv eC.symm)

/-- On a 3D Noetherian scheme proper over a complete Noetherian local ring, `curveDelta W η = 0`
iff `IsRegularCurve W η`. -/
private theorem curveDelta_eq_zero_iff {W : Scheme.{u}} [IsNoetherian W]
    (hdim : topologicalKrullDim W ≤ 3) {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (π : W ⟶ Spec (.of R)) [IsProper π] {η : W} (hη : Order.coheight η = 2) :
    curveDelta W η = 0 ↔ IsRegularCurve W η := by
  classical
  have hfin := finite_singularPointsOnCurve hdim π hη
  have hsum : curveDelta W η = ∑ y ∈ hfin.toFinset,
      deltaInvariant (W.presheaf.stalk y ⧸
        (Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y) := by
    dsimp only [curveDelta]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [hsum, Finset.sum_eq_zero_iff, ← singularPointsOnCurve_eq_empty_iff,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h y hy
    have hy0 := h y (hfin.mem_toFinset.mpr hy)
    have ⟨_, _, hdim1⟩ := ne_and_isClosed_of_mem_singularPointsOnCurve hdim hη hy
    have hsp : η ⤳ y := specializes_iff_mem_closure.mpr hy.1
    have hp_eq := stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp
    have _ : ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y).IsPrime :=
      hp_eq ▸ (maximalIdeal.isMaximal _).isPrime.comap _
    have _ : IsLocalRing (W.presheaf.stalk y ⧸
        (Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have _ : TauCeti.Ring.IsN1 _ := isN1_curve_stalk_of_isProper_specComplete hdim π hη hy.1
    exact hy.2 ((deltaInvariant_eq_zero_iff_isRegularLocalRing hdim1).mp hy0)
  · intro h y hy; exact absurd (hfin.mem_toFinset.mp hy) (h y)

/-- Step 1 of `pointBlowup_fiber_point_chart_data`: on chart `j₀` over `y₀`, extracts the
specialization prime `q_I ≤ Q_I`, stalk-map equivalence at `w'`, base contractions, and `a ∉ p`. -/
private theorem pointBlowup_chart_comap_primes {W : Scheme.{u}}
    (I : W.IdealSheafData) {η y₀ : W} (hsp_base : η ⤳ y₀)
    {u v z : W.presheaf.stalk y₀}
    (hIy : I.stalkIdeal y₀ = maximalIdeal (W.presheaf.stalk y₀))
    (hmem_I : ∀ j : Fin 3, paramTuple u v z j ∈ I.stalkIdeal y₀)
    {p : Ideal (W.presheaf.stalk y₀)} [hp_prime : p.IsPrime]
    (hp_def : p = (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y₀)
    (hp_dim : ringKrullDim (W.presheaf.stalk y₀ ⧸ p) = 1)
    {η' w' : I.blowup} (hπη' : I.blowupToBase η' = η)
    (hsp' : η' ⤳ w') (hw'_base : I.blowupToBase w' = y₀)
    (j₀ : Fin 3)
    (Q_I : PrimeSpectrum ((I.stalkIdeal y₀).affineBlowup (paramTuple u v z j₀)
      (Localization.Away (paramTuple u v z j₀))))
    (hψQ : (affineBlowupι (Localization.Away (paramTuple u v z j₀)) (hmem_I j₀) ≫
      blowupStalkChart I y₀) Q_I = w') :
    ∃ (q_I : Ideal ((I.stalkIdeal y₀).affineBlowup (paramTuple u v z j₀)
        (Localization.Away (paramTuple u v z j₀)))) (_ : q_I.IsPrime)
      (e_st : I.blowup.presheaf.stalk w' ≃+* Localization.AtPrime Q_I.asIdeal),
      q_I ≤ Q_I.asIdeal ∧
      ((Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w').map
        e_st.toRingHom = q_I.map (algebraMap _ (Localization.AtPrime Q_I.asIdeal)) ∧
      Q_I.asIdeal.comap (algebraMap (W.presheaf.stalk y₀) _) =
        maximalIdeal (W.presheaf.stalk y₀) ∧
      q_I.comap (algebraMap (W.presheaf.stalk y₀) _) = p ∧
      paramTuple u v z j₀ ∉ p := by
  let S := W.presheaf.stalk y₀
  let a := paramTuple u v z j₀
  let B_I := (I.stalkIdeal y₀).affineBlowup a (Localization.Away a)
  let ψ : Spec (.of B_I) ⟶ I.blowup :=
    affineBlowupι (Localization.Away a) (hmem_I j₀) ≫ blowupStalkChart I y₀
  let q' : Spec (.of ((I.stalkIdeal y₀).affineBlowup a (Localization.Away a))) := Q_I
  have hiso_ψ : IsIso (ψ.stalkMap q') := by
    dsimp only [ψ]
    rw [Scheme.Hom.stalkMap_comp]
    have h1 : IsIso ((blowupStalkChart I y₀).stalkMap
        (affineBlowupι (Localization.Away a) (hmem_I j₀) q')) :=
      isIso_stalkMap_blowupStalkChart I y₀ _
    have h2 : IsIso ((affineBlowupι (Localization.Away a) (hmem_I j₀)).stalkMap q') :=
      inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have _ : IsIso (ψ.stalkMap Q_I) := hiso_ψ
  have hp_eq : p = (maximalIdeal (W.presheaf.stalk η)).comap
      (W.presheaf.stalkSpecializes hsp_base).hom :=
    hp_def.trans (stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp_base)
  obtain ⟨q_I, hqI_prime, hqQ_I, hψq, hmap_stalk⟩ :=
    exists_prime_le_of_specializes_of_isIso_stalkMap ψ Q_I (hψQ.symm ▸ hsp')
  have hcomp_base : ψ ≫ I.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y₀ := by
    dsimp only [ψ]
    rw [Category.assoc, blowupStalkChart_comp_blowupToBase, ← Category.assoc,
      toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
  have hfrom_inj := (W.fromSpecStalk y₀).isEmbedding.injective
  have hQ_comap_I : Q_I.asIdeal.comap (algebraMap S B_I) = maximalIdeal S := by
    have hpt : W.fromSpecStalk y₀ (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) Q_I) =
        W.fromSpecStalk y₀ (closedPoint S) := by
      rw [Scheme.fromSpecStalk_closedPoint]
      change (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y₀) Q_I = y₀
      rw [← hcomp_base]; change I.blowupToBase (ψ Q_I) = y₀; rw [hψQ, hw'_base]
    exact congrArg PrimeSpectrum.asIdeal (hfrom_inj hpt)
  have hq_comap_I : q_I.comap (algebraMap S B_I) = p := by
    have hpt : (Spec.map (CommRingCat.ofHom (algebraMap S B_I)) ≫ W.fromSpecStalk y₀)
        ⟨q_I, hqI_prime⟩ = η := by
      rw [← hcomp_base]; change I.blowupToBase (ψ ⟨q_I, hqI_prime⟩) = η; rw [hψq, hπη']
    have hfrom_p : W.fromSpecStalk y₀ ⟨p, hp_prime⟩ = η := by
      have hsp_eq := congrArg (fun g : Spec (W.presheaf.stalk η) ⟶ W ↦
        g (closedPoint (W.presheaf.stalk η)))
        (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hsp_base)
      rw [Scheme.fromSpecStalk_closedPoint] at hsp_eq
      have hp_spec : Spec.map (W.presheaf.stalkSpecializes hsp_base)
          (closedPoint (W.presheaf.stalk η)) = ⟨p, hp_prime⟩ := PrimeSpectrum.ext hp_eq.symm
      rw [← hp_spec]; exact hsp_eq
    exact congrArg PrimeSpectrum.asIdeal (hfrom_inj (hpt.trans hfrom_p.symm))
  have hap : a ∉ p := by
    intro hap'
    have haq : algebraMap S B_I a ∈ q_I := by rw [← Ideal.mem_comap, hq_comap_I]; exact hap'
    have hmax_le_p : maximalIdeal S ≤ p := fun r hr ↦ by
      have hrI : r ∈ I.stalkIdeal y₀ := by rw [hIy]; exact hr
      have hmul : algebraMap S B_I r =
          algebraMap S B_I a * ⟨divBy r a, Ideal.divBy_mem_affineBlowup hrI⟩ :=
        Subtype.ext (algebraMap_mul_divBy r a).symm
      rw [← hq_comap_I, Ideal.mem_comap, hmul]; exact q_I.mul_mem_right _ haq
    have hp_eq_max : p = maximalIdeal S :=
      le_antisymm (IsLocalRing.le_maximalIdeal hp_prime.ne_top) hmax_le_p
    have hdim0 : ringKrullDim (S ⧸ p) = 0 := by
      rw [hp_eq_max]
      let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
      exact ringKrullDim_eq_zero_of_isField (Field.toIsField _)
    rw [hp_dim] at hdim0; exact absurd hdim0 (by decide)
  let e_st0 : I.blowup.presheaf.stalk (ψ Q_I) ≃+* Localization.AtPrime Q_I.asIdeal :=
    (@asIso _ _ _ _ _ hiso_ψ).commRingCatIsoToRingEquiv.trans
      (Spec.stalkIso (.of B_I) Q_I).commRingCatIsoToRingEquiv
  have hret : ∃ (e_st : I.blowup.presheaf.stalk w' ≃+* Localization.AtPrime Q_I.asIdeal),
      ((Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w').map
        e_st.toRingHom = q_I.map (algebraMap B_I (Localization.AtPrime Q_I.asIdeal)) := by
    rw [← hψQ]; exact ⟨e_st0, hmap_stalk⟩
  obtain ⟨e_st, hmap_w'⟩ := hret
  exact ⟨q_I, hqI_prime, e_st, hqQ_I, hmap_w', hQ_comap_I, hq_comap_I, hap⟩

/-- Minimum-index affine blowup chart selection for a point `w'` over `y₀` when `I.stalkIdeal y₀`
is generated by `paramTuple u v z`. -/
private theorem exists_min_affineBlowup_chart_three {W : Scheme.{u}} (I : W.IdealSheafData)
    {y₀ : W} {u v z : W.presheaf.stalk y₀}
    (hspan_I : Ideal.span (Set.range (paramTuple u v z)) = I.stalkIdeal y₀)
    (hmem_I : ∀ j : Fin 3, paramTuple u v z j ∈ I.stalkIdeal y₀)
    {w' : I.blowup} (hw'_base : I.blowupToBase w' = y₀) :
    ∃ (j₀ : Fin 3)
      (Q_I : PrimeSpectrum ((I.stalkIdeal y₀).affineBlowup (paramTuple u v z j₀)
        (Localization.Away (paramTuple u v z j₀)))),
      (affineBlowupι (Localization.Away (paramTuple u v z j₀)) (hmem_I j₀) ≫
        blowupStalkChart I y₀) Q_I = w' ∧
      ∀ i : Fin 3, i < j₀ →
        (⟨divBy (paramTuple u v z i) (paramTuple u v z j₀),
          Ideal.divBy_mem_affineBlowup (hmem_I i)⟩ :
          (I.stalkIdeal y₀).affineBlowup (paramTuple u v z j₀)
            (Localization.Away (paramTuple u v z j₀))) ∈ Q_I.asIdeal := by
  classical
  have hcov : ⨆ j : Fin 3, (affineBlowupι (Localization.Away (paramTuple u v z j))
      (hmem_I j)).opensRange = ⊤ :=
    iSup_opensRange_affineBlowupι (I := I.stalkIdeal y₀) hspan_I
  obtain ⟨u₀, hu₀, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y₀ hw'_base
  have hsome : ∃ j : Fin 3, u₀ ∈ Set.range (affineBlowupι
      (Localization.Away (paramTuple u v z j)) (hmem_I j)) := by
    obtain ⟨j, Q, hQ⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (hcov.ge (show u₀ ∈ (⊤ : (Proj (grade (I.stalkIdeal y₀))).Opens) from trivial))
    exact ⟨j, Q, hQ⟩
  let Pj : Fin 3 → Prop := fun j ↦
    u₀ ∈ Set.range (affineBlowupι (Localization.Away (paramTuple u v z j)) (hmem_I j))
  obtain ⟨j₀, ⟨Q_I, hQI⟩, hmin⟩ : ∃ j₀ : Fin 3, Pj j₀ ∧ ∀ i : Fin 3, i < j₀ → ¬ Pj i := by
    by_cases h0 : Pj 0
    · exact ⟨0, h0, fun i hi ↦ (Fin.not_lt_zero i hi).elim⟩
    · by_cases h1 : Pj 1
      · exact ⟨1, h1, fun i hi ↦ by
          have hi0 : i = 0 := by fin_cases i <;> first | rfl | exact absurd hi (by decide)
          exact hi0 ▸ h0⟩
      · obtain ⟨j, hj⟩ := hsome
        have h2 : Pj 2 := by
          fin_cases j
          · exact absurd hj h0
          · exact absurd hj h1
          · exact hj
        exact ⟨2, h2, fun i hi ↦ by
          fin_cases i
          · exact h0
          · exact h1
          · exact absurd hi (by decide)⟩
  refine ⟨j₀, Q_I, (congrArg (blowupStalkChart I y₀) hQI).trans hu₀, fun i hi ↦ ?_⟩
  by_contra hnot_mem
  have hmem_range : (affineBlowupι (Localization.Away (paramTuple u v z j₀)) (hmem_I j₀)) Q_I ∈
      Set.range (affineBlowupι (Localization.Away (paramTuple u v z i)) (hmem_I i)) :=
    (mem_range_affineBlowupι_iff (hmem_I j₀) (hmem_I i) Q_I).mpr hnot_mem
  rw [hQI] at hmem_range
  exact hmin i hi hmem_range

private theorem deltaAtQuotient_eq_of_eq {B : Type u} [CommRing B] {P₁ P₂ Q : Ideal B}
    [Q.IsPrime] (h : P₁ = P₂) : deltaAtQuotient P₁ Q = deltaAtQuotient P₂ Q :=
  h ▸ rfl

private theorem forall_mem_map_attach {α β : Type u} {T : Finset α} (e : T ↪ β)
    {P : β → Prop} (h : ∀ w : T, P (e w)) : ∀ idx ∈ T.attach.map e, P idx := by
  intro idx hidx
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hidx
  exact h w

private theorem sum_lt_of_map_lt {α β : Type u} {T : Finset α} (e : T ↪ β)
    (g : β → ℕ) (n : ℕ) (h : ∑ idx ∈ T.attach.map e, g idx < n) :
    ∑ w ∈ T.attach, g (e w) < n :=
  (Finset.sum_map T.attach e g).symm.trans_lt h

/-- Pure-ring `δ`-drop sum over an abstract finite index set `T : Finset α` with explicit chart
assignments `(j_of, Q_of, q_of)`, isolating `sum_delta_affineBlowup_dim3_lt` from scheme stalks. -/
private theorem sum_delta_of_chart_map {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {I_S : Ideal S} (hIy : I_S = maximalIdeal S)
    (hmem_I : ∀ j : Fin 3, paramTuple u v z j ∈ I_S)
    (p : Ideal S) [p.IsPrime] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (S ⧸ p)] (hp_sing : ¬ IsRegularLocalRing (S ⧸ p))
    {α : Type u} (T : Finset α) (δ : α → ℕ)
    (φ : ∀ j : Fin 3, PrimeSpectrum (I_S.affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))) → α)
    (j_of : T → Fin 3)
    (Q_of : ∀ w : T, PrimeSpectrum (I_S.affineBlowup (paramTuple u v z (j_of w))
      (Localization.Away (paramTuple u v z (j_of w)))))
    (q_of : ∀ w : T, Ideal (I_S.affineBlowup (paramTuple u v z (j_of w))
      (Localization.Away (paramTuple u v z (j_of w)))))
    (hq_prime : ∀ w : T, (q_of w).IsPrime)
    (hφ : ∀ w : T, φ (j_of w) (Q_of w) = w.1)
    (hmin : ∀ w : T, ∀ i : Fin 3, i < j_of w →
      (⟨divBy (paramTuple u v z i) (paramTuple u v z (j_of w)),
        Ideal.divBy_mem_affineBlowup (hmem_I i)⟩ :
        I_S.affineBlowup (paramTuple u v z (j_of w))
          (Localization.Away (paramTuple u v z (j_of w)))) ∈ (Q_of w).asIdeal)
    (hqQ : ∀ w : T, q_of w ≤ (Q_of w).asIdeal)
    (hQ_comap : ∀ w : T, (Q_of w).asIdeal.comap (algebraMap S _) = maximalIdeal S)
    (hq_comap : ∀ w : T, (q_of w).comap (algebraMap S _) = p)
    (hap : ∀ w : T, paramTuple u v z (j_of w) ∉ p)
    (hδ : ∀ w : T, δ w.1 = deltaAtQuotient (q_of w) (Q_of w).asIdeal) :
    ∑ w ∈ T, δ w < deltaInvariant (S ⧸ p) := by
  subst hIy
  have hq_eq : ∀ w : T, q_of w = affineBlowupStrictTransformPrime p (hap w) := fun w ↦ by
    have _ : (q_of w).IsPrime := hq_prime w
    exact eq_affineBlowupStrictTransformPrime_of_comap p (hmem_I (j_of w)) (hap w) (q_of w)
      (hq_comap w) (fun h ↦ hap w (hq_comap w ▸ Ideal.mem_comap.mpr h))
  let getIdx : T → Σ j : { j : Fin 3 // paramTuple u v z j ∉ p },
      { Q : PrimeSpectrum ((maximalIdeal S).affineBlowup
          (paramTuple u v z j.1) (Localization.Away (paramTuple u v z j.1))) //
        affineBlowupStrictTransformPrime p j.2 ≤ Q.asIdeal } :=
    fun w ↦ ⟨⟨j_of w, hap w⟩, ⟨Q_of w, hq_eq w ▸ hqQ w⟩⟩
  have hget_inj : Function.Injective getIdx := fun w₁ w₂ hEq ↦ Subtype.ext <|
    ((hφ w₁).symm.trans (congrArg (fun x ↦ φ x.1.1 x.2.1) hEq)).trans (hφ w₂)
  let e : T ↪ Σ j : { j : Fin 3 // paramTuple u v z j ∉ p },
      { Q : PrimeSpectrum ((maximalIdeal S).affineBlowup
          (paramTuple u v z j.1) (Localization.Away (paramTuple u v z j.1))) //
        affineBlowupStrictTransformPrime p j.2 ≤ Q.asIdeal } := ⟨getIdx, hget_inj⟩
  have hlt := sum_lt_of_map_lt e
    (fun idx ↦ deltaAtQuotient (affineBlowupStrictTransformPrime p idx.1.2) idx.2.1.asIdeal)
    (deltaInvariant (S ⧸ p))
    (sum_delta_affineBlowup_dim3_lt hdim hspan p hp_dim hp_sing (T.attach.map e)
      (forall_mem_map_attach e fun w ↦ by
        change algebraMap S _ (paramTuple u v z (j_of w)) ∈ (Q_of w).asIdeal
        rw [← Ideal.mem_comap, hQ_comap w]; exact hmem_I (j_of w))
      (forall_mem_map_attach e fun w ↦ hmin w))
  have hsum : ∑ w ∈ T, δ w = ∑ w ∈ T.attach,
      deltaAtQuotient (affineBlowupStrictTransformPrime p (e w).1.2) (e w).2.1.asIdeal :=
    (Finset.sum_attach T δ).symm.trans <|
      Finset.sum_congr rfl fun w _ ↦ (hδ w).trans (deltaAtQuotient_eq_of_eq (hq_eq w))
  exact hsum ▸ hlt

/-- Abstracted core of `pointBlowup_fiber_delta_lt` over an arbitrary ideal sheaf `I` with
`I.stalkIdeal y₀ = maximalIdeal (𝒪_{W, y₀})` (avoids unfolding `pointIdeal`). -/
private theorem pointBlowup_fiber_delta_lt_of_ideal {W : Scheme.{u}} [IsNoetherian W] [IsRegular W]
    (hdim : topologicalKrullDim W ≤ 3) (hEq3 : EquidimThree W)
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (π : W ⟶ Spec (.of R)) [IsProper π]
    {η y₀ : W} (hη : Order.coheight η = 2) (hy₀_closed : IsClosed ({y₀} : Set W))
    (hy₀_sing : y₀ ∈ singularPointsOnCurve W η)
    (I : W.IdealSheafData) (hIy : I.stalkIdeal y₀ = maximalIdeal (W.presheaf.stalk y₀))
    {η' : I.blowup} (hπη' : I.blowupToBase η' = η)
    (T : Finset I.blowup)
    (hT : ∀ w' ∈ T, w' ∈ singularPointsOnCurve I.blowup η' ∧ I.blowupToBase w' = y₀) :
    ∑ w' ∈ T, deltaInvariant (I.blowup.presheaf.stalk w' ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w') <
    deltaInvariant (W.presheaf.stalk y₀ ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y₀) := by
  have ⟨_, _, hp_dim⟩ := ne_and_isClosed_of_mem_singularPointsOnCurve hdim hη hy₀_sing
  have hdimy : ringKrullDim (W.presheaf.stalk y₀) = 3 := hEq3 y₀ hy₀_closed
  obtain ⟨u, v, z, hspan⟩ :=
    @exists_span_three_eq_max' _ _ (‹IsRegular W›.isRegularLocalRing_stalk y₀) hdimy
  let p : Ideal (W.presheaf.stalk y₀) := (Scheme.IdealSheafData.vanishingIdeal
    ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y₀
  have hsp_base : η ⤳ y₀ := specializes_iff_mem_closure.mpr hy₀_sing.1
  have hp_eq : p = (maximalIdeal (W.presheaf.stalk η)).comap
      (W.presheaf.stalkSpecializes hsp_base).hom :=
    stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp_base
  have _ : p.IsPrime := hp_eq ▸ (maximalIdeal.isMaximal _).isPrime.comap _
  have _ : TauCeti.Ring.IsN1 (W.presheaf.stalk y₀ ⧸ p) :=
    isN1_curve_stalk_of_isProper_specComplete hdim π hη hy₀_sing.1
  have hmem_I : ∀ j : Fin 3, paramTuple u v z j ∈ I.stalkIdeal y₀ := fun j ↦
    hIy.symm ▸ span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  have hspan_I : Ideal.span (Set.range (paramTuple u v z)) = I.stalkIdeal y₀ :=
    (span_range_paramTuple hspan).trans hIy.symm
  have hchart := fun (w' : T) ↦
    exists_min_affineBlowup_chart_three I hspan_I hmem_I (hT w'.1 w'.2).2
  let j_of : T → Fin 3 := fun w' ↦ (hchart w').choose
  let Q_of := fun w' ↦ (hchart w').choose_spec.choose
  have hcomap := fun (w' : T) ↦ pointBlowup_chart_comap_primes I hsp_base hIy hmem_I rfl hp_dim
    hπη' (specializes_iff_mem_closure.mpr (hT w'.1 w'.2).1.1) (hT w'.1 w'.2).2
    (j_of w') (Q_of w') (hchart w').choose_spec.choose_spec.1
  let q_of := fun w' ↦ (hcomap w').choose
  refine @sum_delta_of_chart_map (W.presheaf.stalk y₀) _
    (‹IsRegular W›.isRegularLocalRing_stalk y₀) hdimy u v z hspan (I.stalkIdeal y₀) hIy hmem_I
    p _ hp_dim _ hy₀_sing.2 I.blowup T
    (fun w' ↦ deltaInvariant (I.blowup.presheaf.stalk w' ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w'))
    (fun j Q_I ↦ (affineBlowupι (Localization.Away (paramTuple u v z j)) (hmem_I j) ≫
      blowupStalkChart I y₀) Q_I)
    j_of Q_of q_of
    (fun w' ↦ (hcomap w').choose_spec.choose)
    (fun w' ↦ (hchart w').choose_spec.choose_spec.1)
    (fun w' ↦ (hchart w').choose_spec.choose_spec.2)
    (fun w' ↦ (hcomap w').choose_spec.choose_spec.choose_spec.1)
    (fun w' ↦ (hcomap w').choose_spec.choose_spec.choose_spec.2.2.1)
    (fun w' ↦ (hcomap w').choose_spec.choose_spec.choose_spec.2.2.2.1)
    (fun w' ↦ (hcomap w').choose_spec.choose_spec.choose_spec.2.2.2.2)
    (fun w' ↦ by
      have hsp' : η' ⤳ w'.1 := specializes_iff_mem_closure.mpr (hT w'.1 w'.2).1.1
      have _ : ((Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w'.1).IsPrime :=
        stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp' ▸
          (maximalIdeal.isMaximal _).isPrime.comap _
      exact deltaInvariant_eq_deltaAtQuotient (hcomap w').choose_spec.choose_spec.choose
        (hcomap w').choose_spec.choose_spec.choose_spec.2.1)

/-- **Local fiber `δ`-drop under a single closed-point blowup**: blowing up a singular closed point
`y₀ ∈ singularPointsOnCurve W η`, the sum of `deltaInvariant` over all points `w' ∈
singularPointsOnCurve I.blowup η'` lying over `y₀` is strictly less than
`deltaInvariant (𝒪_{closure {η}, y₀})`. -/
private theorem pointBlowup_fiber_delta_lt {W : Scheme.{u}} [IsNoetherian W] [IsRegular W]
    (hdim : topologicalKrullDim W ≤ 3) (hEq3 : EquidimThree W)
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (π : W ⟶ Spec (.of R)) [IsProper π]
    {η : W} (hη : Order.coheight η = 2)
    {y₀ : W} (hy₀_closed : IsClosed ({y₀} : Set W))
    (hy₀_sing : y₀ ∈ singularPointsOnCurve W η)
    {η' : (pointIdeal W y₀ hy₀_closed).blowup}
    (hπη' : (pointIdeal W y₀ hy₀_closed).blowupToBase η' = η)
    (T : Finset (pointIdeal W y₀ hy₀_closed).blowup)
    (hT : ∀ w' ∈ T, w' ∈ singularPointsOnCurve (pointIdeal W y₀ hy₀_closed).blowup η' ∧
      (pointIdeal W y₀ hy₀_closed).blowupToBase w' = y₀) :
    ∑ w' ∈ T, deltaInvariant ((pointIdeal W y₀ hy₀_closed).blowup.presheaf.stalk w' ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η'} : Set (pointIdeal W y₀ hy₀_closed).blowup),
          isClosed_closure⟩).stalkIdeal w') <
    deltaInvariant (W.presheaf.stalk y₀ ⧸
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y₀) :=
  pointBlowup_fiber_delta_lt_of_ideal hdim hEq3 π hη hy₀_closed hy₀_sing
    (pointIdeal W y₀ hy₀_closed) (stalkIdeal_pointIdeal_self W y₀ hy₀_closed) hπη' T hT

/-- Under a single closed-point blowup `I = pointIdeal W y₀ hy₀`, if `η' : I.blowup` maps to
`η ≠ y₀` (`Order.coheight η = 2`), then:
1. `curveDelta I.blowup η' ≤ curveDelta W η`;
2. if `y₀ ∈ singularPointsOnCurve W η`, then `curveDelta I.blowup η' < curveDelta W η`. -/
private theorem pointBlowup_curveDelta_le_and_lt {W : Scheme.{u}} [IsNoetherian W] [IsRegular W]
    (hdim : topologicalKrullDim W ≤ 3) (hEq3 : EquidimThree W)
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (π : W ⟶ Spec (.of R)) [IsProper π]
    {y₀ : W} (hy₀ : IsClosed ({y₀} : Set W))
    {η : W} (hη : Order.coheight η = 2)
    {η' : (pointIdeal W y₀ hy₀).blowup} (hη'_co : Order.coheight η' = 2)
    (hπη' : (pointIdeal W y₀ hy₀).blowupToBase η' = η) :
    curveDelta (pointIdeal W y₀ hy₀).blowup η' ≤ curveDelta W η ∧
      (y₀ ∈ singularPointsOnCurve W η →
        curveDelta (pointIdeal W y₀ hy₀).blowup η' < curveDelta W η) := by
  classical
  let I := pointIdeal W y₀ hy₀
  have _ : IsRegular I.subscheme := isRegular_subscheme_pointIdeal hy₀
  have _ : IsNoetherian I.blowup := isNoetherian_blowup I
  have hdim' : topologicalKrullDim I.blowup ≤ 3 :=
    (isRegular_and_dim_blowup_of_isRegular_subscheme hdim I).2
  have hsupp_eq : (I.support : Set W) = {y₀} := support_pointIdeal W y₀ hy₀
  have hη_ne_y₀ : η ≠ y₀ := fun heq ↦ by
    have h3 : ringKrullDim (W.presheaf.stalk y₀) = 3 := hEq3 y₀ hy₀
    rw [← heq, ringKrullDim_stalk_eq_coheight, hη] at h3; exact absurd h3 (by decide)
  have hη_not_supp : η ∉ (I.support : Set W) := by rw [hsupp_eq]; exact hη_ne_y₀
  have hfin := finite_singularPointsOnCurve hdim π hη
  have hfin' := finite_singularPointsOnCurve hdim' (I.blowupToBase ≫ π) hη'_co
  let δW : W → ℕ := fun y ↦ deltaInvariant (W.presheaf.stalk y ⧸
    (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y)
  let δB : I.blowup → ℕ := fun w' ↦ deltaInvariant (I.blowup.presheaf.stalk w' ⧸
    (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w')
  let T_fiber : Finset I.blowup := hfin'.toFinset.filter (fun w' ↦ I.blowupToBase w' = y₀)
  let T_out : Finset I.blowup := hfin'.toFinset.filter (fun w' ↦ I.blowupToBase w' ≠ y₀)
  have hsplit : curveDelta I.blowup η' = (∑ w' ∈ T_fiber, δB w') + ∑ w' ∈ T_out, δB w' := by
    dsimp only [curveDelta, δB]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin', ← Finset.sum_filter_add_sum_filter_not
      hfin'.toFinset (fun w' ↦ I.blowupToBase w' = y₀)]
  have h_out_mem : ∀ w' ∈ T_out, I.blowupToBase w' ∈ hfin.toFinset.erase y₀ := by
    intro w' hw'
    obtain ⟨hw'_sing, hw'_ne⟩ := Finset.mem_filter.mp hw'
    rw [Set.Finite.mem_toFinset] at hw'_sing
    rw [Finset.mem_erase, Set.Finite.mem_toFinset]
    refine ⟨hw'_ne, ?_, ?_⟩
    · have hsp : η' ⤳ w' := specializes_iff_mem_closure.mpr hw'_sing.1
      exact specializes_iff_mem_closure.mp (hπη' ▸ hsp.map I.blowupToBase.continuous)
    · intro hreg_base
      have hnot : I.blowupToBase w' ∉ (I.support : Set W) := by rw [hsupp_eq]; exact hw'_ne
      obtain ⟨e⟩ := blowupToBase_stalkQuotEquiv_of_notMem_support I
        (specializes_iff_mem_closure.mpr hw'_sing.1) hnot
      rw [hπη'] at e
      exact hw'_sing.2 (.of_ringEquiv e)
  have h_out_inj : Set.InjOn I.blowupToBase (T_out : Set I.blowup) := by
    intro w₁ hw₁ w₂ hw₂ heq
    exact blowupToBase_inj_of_notMem_support I
      (by rw [hsupp_eq]; exact (Finset.mem_filter.mp hw₁).2)
      (by rw [hsupp_eq]; exact (Finset.mem_filter.mp hw₂).2) heq
  have h_out_delta : ∀ w' ∈ T_out, δB w' = δW (I.blowupToBase w') := by
    intro w' hw'
    obtain ⟨hw'_sing, hw'_ne⟩ := Finset.mem_filter.mp hw'
    rw [Set.Finite.mem_toFinset] at hw'_sing
    have hsp' : η' ⤳ w' := specializes_iff_mem_closure.mpr hw'_sing.1
    have hsp_b : η ⤳ I.blowupToBase w' := hπη' ▸ hsp'.map I.blowupToBase.continuous
    have _ : ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w').IsPrime :=
      stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp' ▸
        (maximalIdeal.isMaximal _).isPrime.comap _
    have _ : ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal (I.blowupToBase w')).IsPrime :=
      stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hsp_b ▸
        (maximalIdeal.isMaximal _).isPrime.comap _
    have hnot : I.blowupToBase w' ∉ (I.support : Set W) := by rw [hsupp_eq]; exact hw'_ne
    obtain ⟨e⟩ := blowupToBase_stalkQuotEquiv_of_notMem_support I hsp' hnot
    rw [hπη'] at e
    exact deltaInvariant_eq_of_ringEquiv e.symm
  have h_out_le : ∑ w' ∈ T_out, δB w' ≤ ∑ y ∈ hfin.toFinset.erase y₀, δW y := by
    calc ∑ w' ∈ T_out, δB w' = ∑ w' ∈ T_out, δW (I.blowupToBase w') :=
          Finset.sum_congr rfl h_out_delta
      _ = ∑ y ∈ T_out.image I.blowupToBase, δW y :=
          (Finset.sum_image (f := δW) (fun a ha b hb h ↦ h_out_inj ha hb h)).symm
      _ ≤ ∑ y ∈ hfin.toFinset.erase y₀, δW y :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr h_out_mem)
  have hbase_sum : curveDelta W η = ∑ y ∈ hfin.toFinset, δW y := by
    dsimp only [curveDelta, δW]; rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  by_cases hy₀_sing : y₀ ∈ singularPointsOnCurve W η
  · have hfib_lt : ∑ w' ∈ T_fiber, δB w' < δW y₀ :=
      pointBlowup_fiber_delta_lt hdim hEq3 π hη hy₀ hy₀_sing hπη' T_fiber
        (fun w' hw' ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hw'
          exact ⟨hfin'.mem_toFinset.mp h1, h2⟩)
    have hlt : curveDelta I.blowup η' < curveDelta W η := by
      rw [hsplit, hbase_sum, ← Finset.add_sum_erase _ _ (hfin.mem_toFinset.mpr hy₀_sing)]
      omega
    exact ⟨hlt.le, fun _ ↦ hlt⟩
  · have hT_fiber_empty : T_fiber = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w' hw'
      obtain ⟨hw'_sing, hw'_base⟩ := Finset.mem_filter.mp hw'
      rw [Set.Finite.mem_toFinset] at hw'_sing
      have hsp' : η' ⤳ w' := specializes_iff_mem_closure.mpr hw'_sing.1
      have hy₀_cl : y₀ ∈ closure ({η} : Set W) :=
        specializes_iff_mem_closure.mp (hw'_base ▸ hπη' ▸ hsp'.map I.blowupToBase.continuous)
      have hreg_y₀ : IsRegularLocalRing (W.presheaf.stalk y₀ ⧸
          (Scheme.IdealSheafData.vanishingIdeal
            ⟨closure ({η} : Set W), isClosed_closure⟩).stalkIdeal y₀) := by
        by_contra hsing; exact hy₀_sing ⟨hy₀_cl, hsing⟩
      have hreg_w' := isRegularLocalRing_strictTransform_at_point_of_regular hdim I hsp'
        (hπη'.symm ▸ hη) (hπη'.symm ▸ hη_not_supp)
        (by rw [hw'_base, hsupp_eq]; exact Set.mem_singleton y₀)
        (by rw [hπη', hw'_base]; exact hreg_y₀)
      exact hw'_sing.2 hreg_w'
    have hle : curveDelta I.blowup η' ≤ curveDelta W η := by
      rw [hsplit, hT_fiber_empty, Finset.sum_empty, zero_add, hbase_sum]
      exact h_out_le.trans (Finset.sum_le_sum_of_subset (Finset.erase_subset y₀ hfin.toFinset))
    exact ⟨hle, fun h ↦ absurd h hy₀_sing⟩

/-- **Global Phase I Equimultiple-Curve Desingularization**: on any 3-dimensional embedded
hypersurface `H : EmbeddedHypersurface W X ι` proper over `Spec (.of R)` (where `R` is a complete
Noetherian local ring) with `EquidimThree W`, `HasNonemptyOpenRegular X`, and `∀ w, multAt H w
≤ m` (`2 ≤ m`), a finite sequence of permissible closed-point blowups yields a model
`H' : EmbeddedHypersurface W' X' ι'` with `AllEquimultipleCurvesRegular H' m`. -/
theorem exists_embeddedBlowupTower_allEquimultipleCurvesRegular {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq3 : EquidimThree W) {m : ℕ} (hm : 2 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m)
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (π : W ⟶ Spec (.of R)) [IsProper π]
    (hregX : HasNonemptyOpenRegular X) :
    ∃ (W' X' : Scheme.{u}) (ι' : X' ⟶ W') (H' : EmbeddedHypersurface W' X' ι'),
      IsEmbeddedBlowupTower H' H ∧
      (∀ w' : W', multAt H' w' ≤ m) ∧
      EquidimThree W' ∧
      HasNonemptyOpenRegular X' ∧
      (∃ π' : W' ⟶ Spec (.of R), IsProper π') ∧
      AllEquimultipleCurvesRegular H' m := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, totalCurveDelta H m ≤ k := ⟨_, le_rfl⟩
  induction k generalizing W X ι with
  | zero =>
    have h0 : totalCurveDelta H m = 0 := Nat.eq_zero_of_le_zero hk
    refine ⟨W, X, ι, H, .refl, hmax, hEq3, hregX, ⟨π, inferInstance⟩, fun η hη ↦ ?_⟩
    have _ := H.isNoetherianW
    have _ := H.isRegularW
    have hclosed := isClosed_equimultipleLocus_complete H π hregX m
    have hfin := finite_equimultipleCurves H hm hclosed
    have hsum0 : ∑ ξ ∈ hfin.toFinset, curveDelta W ξ = 0 := by
      rw [← finsum_mem_eq_finite_toFinset_sum _ hfin]; exact h0
    have hη0 : curveDelta W η = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum0) η (hfin.mem_toFinset.mpr hη)
    exact (curveDelta_eq_zero_iff H.dimW π hη.2).mp hη0
  | succ k ih =>
    have _ := H.isNoetherianW
    have _ := H.isRegularW
    have _ := H.isClosedImmersion
    have _ := H.isIntegralX
    by_cases hall : AllEquimultipleCurvesRegular H m
    · exact ⟨W, X, ι, H, .refl, hmax, hEq3, hregX, ⟨π, inferInstance⟩, hall⟩
    · obtain ⟨η₀, hη₀, hnot_reg⟩ : ∃ η₀ ∈ equimultipleCurves H m, ¬ IsRegularCurve W η₀ := by
        by_contra h
        exact hall fun η hη ↦ by_contra fun hnr ↦ h ⟨η, hη, hnr⟩
      have hsing_ne : (singularPointsOnCurve W η₀).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hnot_reg (singularPointsOnCurve_eq_empty_iff.mp hemp)
      obtain ⟨y₀, hy₀_sing⟩ := hsing_ne
      have ⟨_, hy₀_closed, _⟩ := ne_and_isClosed_of_mem_singularPointsOnCurve H.dimW hη₀.2 hy₀_sing
      have hclosed := isClosed_equimultipleLocus_complete H π hregX m
      have hy₀_mem : y₀ ∈ equimultipleLocus H m :=
        (hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη₀.1)) hy₀_sing.1
      let I := pointIdeal W y₀ hy₀_closed
      have _ : IsRegular I.subscheme := isRegular_subscheme_pointIdeal hy₀_closed
      have hI : I.comap ι ≠ ⊥ := comap_ne_bot_of_forall_coheight_ge_two H I fun w hw ↦ by
        rw [support_pointIdeal] at hw; subst hw
        exact PaperLib.AlgebraicGeometry.coheight_ge_two_of_mem_equimultipleLocus H hm hy₀_mem
      let H₁ := H.strictTransform I hI
      have _ := H₁.isNoetherianW
      have _ := H₁.isRegularW
      have hsupp_eq : (I.support : Set W) = {y₀} := support_pointIdeal W y₀ hy₀_closed
      have hperm : ∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w := by
        intro w hw; rw [hsupp_eq] at hw; subst hw
        rw [stalkIdeal_pointIdeal_self]
        obtain ⟨f, hf⟩ := H.locallyPrincipal w
        have hf0 : f ≠ 0 := fun h0 ↦
          H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
        rw [hf, Ideal.span_singleton_le_iff_mem, multAt_eq_ordMax H w hf]
        exact mem_maximalIdeal_pow_ordMax hf0
      have hmax₁ : ∀ w' : I.blowup, multAt H₁ w' ≤ m := fun w' ↦
        (multAt_strictTransform_le_of_isRegular_subscheme H I hI hperm w').trans (hmax _)
      have hEq3₁ : EquidimThree I.blowup := hEq3.blowup I
      have hregX₁ : HasNonemptyOpenRegular (I.comap ι).blowup :=
        HasNonemptyOpenRegular.strictTransform H I hI hregX
      have hclosed₁ := isClosed_equimultipleLocus_complete H₁ (I.blowupToBase ≫ π) hregX₁ m
      have hfin := finite_equimultipleCurves H hm hclosed
      have hfin₁ := finite_equimultipleCurves H₁ hm hclosed₁
      have hlt_total : totalCurveDelta H₁ m < totalCurveDelta H m := by
        let S_exc := hfin₁.toFinset.filter (fun η' ↦ I.blowupToBase η' = y₀)
        let S_st := hfin₁.toFinset.filter (fun η' ↦ I.blowupToBase η' ≠ y₀)
        have htot₁ : totalCurveDelta H₁ m =
            (∑ η' ∈ S_exc, curveDelta I.blowup η') + ∑ η' ∈ S_st, curveDelta I.blowup η' := by
          dsimp only [totalCurveDelta]
          rw [finsum_mem_eq_finite_toFinset_sum _ hfin₁,
            ← Finset.sum_filter_add_sum_filter_not hfin₁.toFinset (fun η' ↦ I.blowupToBase η' = y₀)]
        have hexc_zero : ∑ η' ∈ S_exc, curveDelta I.blowup η' = 0 := by
          refine Finset.sum_eq_zero fun η' hη' ↦ ?_
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hη'
          have hη'_mem := hfin₁.mem_toFinset.mp h1
          have hreg' := (pointBlowup_exceptional_curves_regular H hEq3 hm hmax hy₀_closed
            hy₀_mem).1 η' hη'_mem h2
          exact (curveDelta_eq_zero_iff H₁.dimW (I.blowupToBase ≫ π) hη'_mem.2).mpr hreg'
        have hst_mem : ∀ η' ∈ S_st, I.blowupToBase η' ∈ hfin.toFinset := by
          intro η' hη'
          obtain ⟨h1, hne⟩ := Finset.mem_filter.mp hη'
          have hη'_mem := hfin₁.mem_toFinset.mp h1
          have hnot : I.blowupToBase η' ∉ (I.support : Set W) := by rw [hsupp_eq]; exact hne
          have hIso_st : IsIso (I.blowupToBase.stalkMap η') :=
            isIso_stalkMap_of_isIso_morphismRestrict I.blowupToBase (U := I.support.compl) hnot
          have hco : Order.coheight (I.blowupToBase η') = 2 := by
            have hd : ringKrullDim (W.presheaf.stalk (I.blowupToBase η')) =
                ringKrullDim (I.blowup.presheaf.stalk η') :=
              ringKrullDim_eq_of_ringEquiv (@asIso _ _ _ _ _ hIso_st).commRingCatIsoToRingEquiv
            rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hη'_mem.2] at hd
            exact WithBot.coe_injective hd
          have hmult : multAt H (I.blowupToBase η') = multAt H₁ η' :=
            (multAt_strictTransform_eq_of_notMem_support H I hI hnot).symm
          exact hfin.mem_toFinset.mpr
            ⟨by change m ≤ multAt H (I.blowupToBase η'); rw [hmult]; exact hη'_mem.1, hco⟩
        have hst_inj : Set.InjOn I.blowupToBase (S_st : Set I.blowup) := by
          intro a ha b hb heq
          exact blowupToBase_inj_of_notMem_support I
            (by rw [hsupp_eq]; exact (Finset.mem_filter.mp ha).2)
            (by rw [hsupp_eq]; exact (Finset.mem_filter.mp hb).2) heq
        have htot : totalCurveDelta H m = ∑ η ∈ hfin.toFinset, curveDelta W η := by
          dsimp only [totalCurveDelta]; rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
        rw [htot₁, hexc_zero, zero_add, htot]
        have hη₀_pos : 0 < curveDelta W η₀ :=
          Nat.pos_of_ne_zero fun h0 ↦ hnot_reg ((curveDelta_eq_zero_iff H.dimW π hη₀.2).mp h0)
        by_cases hhit : η₀ ∈ S_st.image I.blowupToBase
        · obtain ⟨η₀', hη₀'S, hη₀'_eq⟩ := Finset.mem_image.mp hhit
          have hη₀'_mem := hfin₁.mem_toFinset.mp (Finset.mem_filter.mp hη₀'S).1
          have hlt₀ : curveDelta I.blowup η₀' < curveDelta W η₀ :=
            (pointBlowup_curveDelta_le_and_lt H.dimW hEq3 π hy₀_closed hη₀.2
              hη₀'_mem.2 hη₀'_eq).2 hy₀_sing
          have hsum_le : ∑ η' ∈ S_st.erase η₀', curveDelta I.blowup η' ≤
              ∑ η ∈ hfin.toFinset.erase η₀, curveDelta W η := by
            calc ∑ η' ∈ S_st.erase η₀', curveDelta I.blowup η'
                ≤ ∑ η' ∈ S_st.erase η₀', curveDelta W (I.blowupToBase η') :=
                  Finset.sum_le_sum fun η' hη' ↦ by
                    have hS := Finset.mem_of_mem_erase hη'
                    have hη'_m := hfin₁.mem_toFinset.mp (Finset.mem_filter.mp hS).1
                    have hbase_m := hfin.mem_toFinset.mp (hst_mem η' hS)
                    exact (pointBlowup_curveDelta_le_and_lt H.dimW hEq3 π hy₀_closed
                      hbase_m.2 hη'_m.2 rfl).1
              _ = ∑ η ∈ (S_st.erase η₀').image I.blowupToBase, curveDelta W η :=
                  (Finset.sum_image (fun a ha b hb h ↦
                    hst_inj (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) h)).symm
              _ ≤ ∑ η ∈ hfin.toFinset.erase η₀, curveDelta W η :=
                  Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun η' hη' ↦ by
                    rw [Finset.mem_erase]
                    refine ⟨fun heq ↦ (Finset.ne_of_mem_erase hη')
                      (hst_inj (Finset.mem_of_mem_erase hη') hη₀'S (heq.trans hη₀'_eq.symm)),
                      hst_mem η' (Finset.mem_of_mem_erase hη')⟩)
          rw [← Finset.add_sum_erase _ _ hη₀'S,
            ← Finset.add_sum_erase _ _ (hfin.mem_toFinset.mpr hη₀)]
          omega
        · have hsum_le : ∑ η' ∈ S_st, curveDelta I.blowup η' ≤
              ∑ η ∈ hfin.toFinset.erase η₀, curveDelta W η := by
            calc ∑ η' ∈ S_st, curveDelta I.blowup η'
                ≤ ∑ η' ∈ S_st, curveDelta W (I.blowupToBase η') :=
                  Finset.sum_le_sum fun η' hη' ↦ by
                    have hη'_m := hfin₁.mem_toFinset.mp (Finset.mem_filter.mp hη').1
                    have hbase_m := hfin.mem_toFinset.mp (hst_mem η' hη')
                    exact (pointBlowup_curveDelta_le_and_lt H.dimW hEq3 π hy₀_closed
                      hbase_m.2 hη'_m.2 rfl).1
              _ = ∑ η ∈ S_st.image I.blowupToBase, curveDelta W η :=
                  (Finset.sum_image (fun a ha b hb h ↦ hst_inj ha hb h)).symm
              _ ≤ ∑ η ∈ hfin.toFinset.erase η₀, curveDelta W η :=
                  Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun η' hη' ↦ by
                    rw [Finset.mem_erase]
                    exact ⟨fun heq ↦ hhit (Finset.mem_image.mpr ⟨η', hη', heq⟩), hst_mem η' hη'⟩)
          rw [← Finset.add_sum_erase _ _ (hfin.mem_toFinset.mpr hη₀)]
          omega
      obtain ⟨W', X', ι', H', htw, hmax', hEq3', hregX', hprop', hall'⟩ :=
        ih H₁ hEq3₁ hmax₁ (I.blowupToBase ≫ π) hregX₁ (by omega)
      exact ⟨W', X', ι', H', IsEmbeddedBlowupTower.stepPoint hy₀_closed hI htw,
        hmax', hEq3', hregX', hprop', hall'⟩

end PhaseICurveDesingularization

end AlgebraicGeometry
