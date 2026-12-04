/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveBlowupFiber

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ProjectiveConsequences
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Embedded Curve Desingularization on Regular Noetherian J-2 Surfaces

This module proves embedded curve desingularization on regular Noetherian J-2 surfaces with
`HasN1Curves` (`exists_pointBlowupTower_hasRegularCurveComponents`), matching the `hdesing` oracle
required by `RegularSurfaceLog.exists_pointBlowupTower_isRegularNormalCrossings_of_oracles`.

## Main results

1. **Stage 1 (`exists_pointBlowupTower_noIsolatedPoints`)**: eliminates all isolated coheight-2
   points of `S` by induction on `(isolatedCurveLocus S).ncard`.
2. **Stage 2 (`exists_pointBlowupTower_regularCurves_of_noIsolated`)**: eliminates all singular
   1-dimensional curve branches by induction on `globalDelta S` using
   `CurveDeltaInvariant.sum_delta_affineBlowup_lt` and `IsJ2Scheme`.
3. **Master theorem (`exists_pointBlowupTower_hasRegularCurveComponents`)**: composes Stages 1
   and 2 into a single `IsPointBlowupTower`, keeping the morphism an isomorphism over every open
   `U ⊆ Y₀` where `(D₀.comap U.ι).IsRegularNormalCrossings`.
-/

public section

universe u

open CategoryTheory Limits IsLocalRing TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra

namespace AlgebraicGeometry

/-! ### 1. Stage 1: Elimination of Isolated Coheight-2 Points -/

section IsolatedElimination

/-- Blowing up an isolated point `y ∈ isolatedCurveLocus S` strictly decreases
`(isolatedCurveLocus S).ncard`. -/
private lemma pointBlowup_isolated_step {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y} (hS : Dense (S.compl : Set Y))
    {y : Y} (hy : y ∈ isolatedCurveLocus S) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy.1
    let J := pointIdeal Y y hyc
    let π := J.blowupToBase
    let S' : Closeds J.blowup := ⟨π ⁻¹' (S : Set Y) ∪ π.exceptionalLocus,
      (S.isClosed.preimage π.continuous).union π.isClosed_exceptionalLocus⟩
    Dense (S'.compl : Set J.blowup) ∧
    (isolatedCurveLocus S').ncard < (isolatedCurveLocus S).ncard := by
  classical
  intro hyc J π S'
  have _ : IsRegular J.blowup := (isRegular_and_dim_pointBlowup hdim hy.1).1
  have _ : IsNoetherian J.blowup := isNoetherian_pointBlowup hdim hy.1
  have hyS : y ∈ (S : Set Y) := mem_of_nonempty_minimalPrimes_stalkIdeal ⟨_, hy.2⟩
  obtain ⟨hS'_dense, hvan_eq, haway_eq, hinj, hsurj⟩ :=
    pointBlowup_totalTransform_setup hdim hS hyS hy.1
  have haway_iso : ∀ z : J.blowup, π z ≠ y →
      (z ∈ isolatedCurveLocus S' ↔ π z ∈ isolatedCurveLocus S) := fun z hz ↦ by
    obtain ⟨e, he⟩ := haway_eq z hz
    have hco : Order.coheight z = Order.coheight (π z) := WithBot.coe_injective (by
      rw [← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
      exact ringKrullDim_eq_of_ringEquiv e.symm)
    have hmap_max : (maximalIdeal (Y.presheaf.stalk (π z))).map e.toRingHom =
        maximalIdeal (J.blowup.presheaf.stalk z) :=
      IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective
    rw [mem_isolatedCurveLocus_iff, mem_isolatedCurveLocus_iff, hco, ← he,
      minimalPrimes_map_ringEquiv e]
    refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨_, h, hmap_max⟩⟩
    rintro ⟨p, hp, hp_eq⟩
    exact (eq_maximalIdeal_of_map_ringEquiv e hp_eq) ▸ hp
  refine ⟨hS'_dense, ?_⟩
  have hfinY : (isolatedCurveLocus S).Finite := finite_isolatedCurveLocus S
  have hfinZ : (isolatedCurveLocus S').Finite := finite_isolatedCurveLocus S'
  rw [Set.ncard_eq_toFinset_card _ hfinZ, Set.ncard_eq_toFinset_card _ hfinY]
  have hcard : hfinZ.toFinset.card = (hfinY.toFinset.erase y).card := by
    refine Finset.card_bij (fun z _ ↦ π z) ?_ ?_ ?_
    · intro z hz
      have hzIso : z ∈ isolatedCurveLocus S' := hfinZ.mem_toFinset.mp hz
      have hz_ne : π z ≠ y :=
        fun hEq ↦ notMem_isolatedCurveLocus_fiber hdim hyS hy.1 S' hvan_eq hEq hzIso
      exact Finset.mem_erase.mpr ⟨hz_ne, hfinY.mem_toFinset.mpr ((haway_iso z hz_ne).mp hzIso)⟩
    · intro z₁ hz₁ z₂ hz₂ hEq
      have hz₁_ne : π z₁ ≠ y := fun h ↦
        notMem_isolatedCurveLocus_fiber hdim hyS hy.1 S' hvan_eq h (hfinZ.mem_toFinset.mp hz₁)
      have hz₂_ne : π z₂ ≠ y := fun h ↦
        notMem_isolatedCurveLocus_fiber hdim hyS hy.1 S' hvan_eq h (hfinZ.mem_toFinset.mp hz₂)
      exact hinj hz₁_ne hz₂_ne hEq
    · intro w hw
      rw [Finset.mem_erase] at hw
      obtain ⟨z, hπz⟩ := hsurj hw.1
      have hz_ne : π z ≠ y := hπz.symm ▸ hw.1
      refine ⟨z, hfinZ.mem_toFinset.mpr ((haway_iso z hz_ne).mpr ?_), hπz⟩
      rw [hπz]; exact hfinY.mem_toFinset.mp hw.2
  rw [hcard]
  exact Finset.card_erase_lt_of_mem (hfinY.mem_toFinset.mpr hy)

/-- **Stage 1**: By induction on `(isolatedCurveLocus S).ncard`, there exists a point-blowup tower
`f : Z ⟶ Y` eliminating all isolated coheight-2 points of `S` while acting as an isomorphism over
every open `V ⊆ Y` where `(vanishingIdeal S)|_V` is RNC. -/
theorem exists_pointBlowupTower_noIsolatedPoints {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) (S : Closeds Y) (hS : Dense (S.compl : Set Y)) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (f : Z ⟶ Y),
      IsPointBlowupTower n f ∧
      (let S_Z : Closeds Z := ⟨f ⁻¹' (S : Set Y) ∪ f.exceptionalLocus,
          (S.isClosed.preimage f.continuous).union f.isClosed_exceptionalLocus⟩;
        Dense (S_Z.compl : Set Z) ∧ NoIsolatedPoints S_Z) ∧
      (∀ V : Y.Opens,
        ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings →
          IsIso (f ∣_ V)) := by
  obtain ⟨k, hk⟩ : ∃ k, (isolatedCurveLocus S).ncard ≤ k := ⟨_, le_rfl⟩
  induction k generalizing Y with
  | zero =>
    have hempty : isolatedCurveLocus S = ∅ :=
      (Set.ncard_eq_zero (finite_isolatedCurveLocus S)).mp (Nat.le_zero.mp hk)
    let idY : Y ⟶ Y := 𝟙 Y
    refine ⟨0, Y, idY, IsPointBlowupTower.id Y, ?_, fun V _ ↦ by
      rw [morphismRestrict_id]; exact IsIso.id _⟩
    have hEq : (⟨idY ⁻¹' (S : Set Y) ∪ idY.exceptionalLocus,
        (S.isClosed.preimage idY.continuous).union idY.isClosed_exceptionalLocus⟩ : Closeds Y) =
        S := Closeds.ext (by
      change idY ⁻¹' (S : Set Y) ∪ idY.exceptionalLocus = (S : Set Y)
      rw [Scheme.Hom.exceptionalLocus_eq_empty_of_isIso, Set.union_empty]; rfl)
    rw [hEq]; exact ⟨hS, hempty⟩
  | succ k ih =>
    by_cases hempty : isolatedCurveLocus S = ∅
    · exact ih hdim S hS (by rw [hempty, Set.ncard_empty]; exact Nat.zero_le k)
    · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      let hyc := isClosed_singleton_of_coheight_eq_two hdim hy.1
      let J := pointIdeal Y y hyc
      let π := J.blowupToBase
      have ⟨hreg_bl, hdim_bl⟩ := isRegular_and_dim_pointBlowup hdim hy.1
      have _ : IsNoetherian J.blowup := isNoetherian_pointBlowup hdim hy.1
      let S' : Closeds J.blowup := ⟨π ⁻¹' (S : Set Y) ∪ π.exceptionalLocus,
        (S.isClosed.preimage π.continuous).union π.isClosed_exceptionalLocus⟩
      obtain ⟨hS'_dense, hcard_lt⟩ := pointBlowup_isolated_step hdim hS hy
      obtain ⟨n, Z, g, hg_tower, hg_props, hg_iso⟩ :=
        ih hdim_bl S' hS'_dense (Nat.le_of_lt_succ (lt_of_lt_of_le hcard_lt hk))
      refine ⟨n + 1, Z, g ≫ π, IsPointBlowupTower.succ hdim y hy.1 g hg_tower, ?_,
        fun V hV ↦ isIso_comp_pointBlowup_of_notMem hdim hy.1
          (fun W hW hyW ↦ (notMem_isolated_and_singular_of_rnc hW hyW).1 hy)
          g S' rfl hg_iso hV⟩
      have hEq : (⟨(g ≫ π) ⁻¹' (S : Set Y) ∪ (g ≫ π).exceptionalLocus,
          (S.isClosed.preimage (g ≫ π).continuous).union (g ≫ π).isClosed_exceptionalLocus⟩ :
            Closeds Z) =
          ⟨g ⁻¹' (S' : Set J.blowup) ∪ g.exceptionalLocus,
            (S'.isClosed.preimage g.continuous).union g.isClosed_exceptionalLocus⟩ :=
        Closeds.ext (preimage_union_exceptionalLocus_comp g π hg_tower.surjective
          (isModification_pointBlowupToBase hdim hy.1) S)
      rw [hEq]; exact hg_props

end IsolatedElimination

/-! ### 2. Stage 2: Curve Desingularization via Global `δ`-Drop -/

section SingularCurveResolution

/-- A regular curve quotient `R ⧸ q` in a 2-dim regular local ring `R` is a DVR, hence has
`deltaInvariant (R ⧸ q) = 0`. -/
private lemma deltaInvariant_eq_zero_of_regularCurve {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (hdim : ringKrullDim R = 2) {q : Ideal R} (hreg : RegularCurve q) :
    deltaInvariant (R ⧸ q) = 0 := by
  obtain ⟨t, htm, ht2, rfl⟩ := (regularCurve_iff q).mp hreg
  let Q := R ⧸ Ideal.span {t}
  have _ : IsRegularLocalRing Q := IsRegularLocalRing.quotient_span_singleton htm ht2
  have hdimQ : ringKrullDim Q = 1 :=
    TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdim htm
      (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ht2 (h0 ▸ zero_mem _))
  have _ : IsDiscreteValuationRing Q :=
    (IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one).mpr hdimQ
  have hsub : Subsingleton (integralClosure Q (FractionRing Q) ⧸
      LinearMap.range (Algebra.linearMap Q (integralClosure Q (FractionRing Q)))) := ⟨fun a b ↦ by
    suffices h0 : ∀ w : integralClosure Q (FractionRing Q) ⧸
        LinearMap.range (Algebra.linearMap Q (integralClosure Q (FractionRing Q))), w = 0 by
      rw [h0 a, h0 b]
    intro w
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨c, hc⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Q) (K := FractionRing Q)).mp x.2
    exact ⟨c, Subtype.ext hc⟩⟩
  change (Module.length Q (integralClosure Q (FractionRing Q) ⧸
    LinearMap.range (Algebra.linearMap Q (integralClosure Q (FractionRing Q))))).toNat = 0
  rw [Module.length_eq_zero]; rfl

private lemma deltaInvariant_quotient_eq_deltaAtQuotient {B R : Type u} [CommRing B] [CommRing R]
    {q P : Ideal B} [q.IsPrime] [P.IsPrime] (hqP : q ≤ P)
    (e : Localization.AtPrime P ≃+* R) :
    deltaInvariant (R ⧸ (q.map (algebraMap B (Localization.AtPrime P))).map e.toRingHom) =
      deltaAtQuotient q P := by
  have hdisj : Disjoint (P.primeCompl : Set B) (q : Set B) :=
    Set.disjoint_left.mpr fun b hb hbq ↦ hb (hqP hbq)
  have _ : (q.map (algebraMap B (Localization.AtPrime P))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P) q
      inferInstance hdisj
  have eQ : (Localization.AtPrime P ⧸ q.map (algebraMap B (Localization.AtPrime P))) ≃+*
      (R ⧸ (q.map (algebraMap B (Localization.AtPrime P))).map e.toRingHom) :=
    Ideal.quotientEquiv _ _ e rfl
  have _ : IsDomain (R ⧸ (q.map (algebraMap B (Localization.AtPrime P))).map e.toRingHom) :=
    eQ.symm.injective.isDomain
  exact (deltaInvariant_eq_of_ringEquiv eQ).symm

/-- Branch contribution of a singular curve prime `p` to a maximal prime `P` on the affine blowup
chart `Bu`: equals `deltaAtQuotient p̃ P` if the strict transform `p̃ ≤ P`, and `0` otherwise. -/
private noncomputable def chartBranchDelta {A : Type u} [CommRing A] [IsLocalRing A]
    {u₀ : A} (p : Ideal A) (hp : p.IsPrime) (hu : u₀ ∉ p)
    (P : Ideal ((maximalIdeal A).affineBlowup u₀ (Localization.Away u₀))) [P.IsPrime] : ℕ := by
  classical
  have _ : p.IsPrime := hp
  exact if affineBlowupStrictTransformPrime p hu ≤ P then
    deltaAtQuotient (affineBlowupStrictTransformPrime p hu) P
  else 0

private lemma chartBranchDelta_of_le {A : Type u} [CommRing A] [IsLocalRing A]
    {u₀ : A} (p : Ideal A) [p.IsPrime] (hu : u₀ ∉ p)
    (P : Ideal ((maximalIdeal A).affineBlowup u₀ (Localization.Away u₀))) [P.IsPrime]
    (hle : affineBlowupStrictTransformPrime p hu ≤ P) :
    chartBranchDelta p inferInstance hu P =
      deltaAtQuotient (affineBlowupStrictTransformPrime p hu) P := by
  classical
  simp only [chartBranchDelta, hle, ↓reduceIte]

private lemma chartBranchDelta_of_not_le {A : Type u} [CommRing A] [IsLocalRing A]
    {u₀ : A} (p : Ideal A) [p.IsPrime] (hu : u₀ ∉ p)
    (P : Ideal ((maximalIdeal A).affineBlowup u₀ (Localization.Away u₀))) [P.IsPrime]
    (hnot : ¬ affineBlowupStrictTransformPrime p hu ≤ P) :
    chartBranchDelta p inferInstance hu P = 0 := by
  classical
  simp only [chartBranchDelta, hnot, ↓reduceIte]

/-- Pure-algebra stalk `δ`-bound at a maximal prime `P ∋ u₀` of an affine blowup chart `Bu`,
transported across a ring isomorphism `e : Localization.AtPrime P ≃+* R`. -/
private lemma sum_delta_chart_ring_le {A R : Type u} [CommRing A] [IsRegularLocalRing A]
    [CommRing R] [IsRegularLocalRing R]
    (hdimA : ringKrullDim A = 2) (hdimR : ringKrullDim R = 2)
    {I_y : Ideal A} (hrad : I_y.IsRadical) (hI_le : I_y ≤ maximalIdeal A)
    (hnoIso_y : ∀ p ∈ I_y.minimalPrimes, p ≠ ⊥ ∧ p ≠ maximalIdeal A)
    {u₀ v₀ : A} (huv : Ideal.span {u₀, v₀} = maximalIdeal A)
    {P : Ideal ((maximalIdeal A).affineBlowup u₀ (Localization.Away u₀))} [P.IsPrime]
    (hP_max : P.IsMaximal) (huP : algebraMap A _ u₀ ∈ P)
    (e : Localization.AtPrime P ≃+* R)
    {I_z : Ideal R}
    (he_rad : (((I_y.map (algebraMap A _)).map
        (algebraMap ((maximalIdeal A).affineBlowup u₀ (Localization.Away u₀))
          (Localization.AtPrime P))).radical).map e.toRingHom = I_z)
    (F_sing : Finset (Ideal A))
    (hF_sing : ∀ p, p ∈ F_sing ↔ p ∈ I_y.minimalPrimes ∧ ¬ IsRegularLocalRing (A ⧸ p))
    (hu_not_p : ∀ p (_hp : p ∈ F_sing), u₀ ∉ p) :
    (∑ q ∈ (I_z.finite_minimalPrimes_of_isNoetherianRing R).toFinset, deltaInvariant (R ⧸ q)) ≤
      ∑ p ∈ F_sing.attach,
        chartBranchDelta p.1 ((hF_sing p.1).mp p.2).1.1.1 (hu_not_p p.1 p.2) P := by
  classical
  let Bu := (maximalIdeal A).affineBlowup u₀ (Localization.Away u₀)
  let Bp := Localization.AtPrime P
  have _ : IsRegularLocalRing Bp :=
    (isRegularRing_affineBlowup_maximalIdeal hdimA huv).isRegularLocalRing_localization P
  let F_z := (I_z.finite_minimalPrimes_of_isNoetherianRing R).toFinset
  let F_z_sing := F_z.filter (fun q ↦ ¬ RegularCurve q)
  have hsum_eq : ∑ q ∈ F_z, deltaInvariant (R ⧸ q) = ∑ q ∈ F_z_sing, deltaInvariant (R ⧸ q) := by
    rw [← Finset.sum_filter_add_sum_filter_not F_z (fun q ↦ ¬ RegularCurve q)]
    have hzero : ∑ q ∈ F_z.filter (fun q ↦ ¬ ¬ RegularCurve q), deltaInvariant (R ⧸ q) = 0 :=
      Finset.sum_eq_zero fun q hq ↦
        deltaInvariant_eq_zero_of_regularCurve hdimR (not_not.mp (Finset.mem_filter.mp hq).2)
    rw [hzero, add_zero]
  rw [show (∑ q ∈ (I_z.finite_minimalPrimes_of_isNoetherianRing R).toFinset,
        deltaInvariant (R ⧸ q)) =
      ∑ q ∈ F_z_sing, deltaInvariant (R ⧸ q) from hsum_eq]
  let stOf (p : { p : Ideal A // p ∈ F_sing }) : Ideal Bu :=
    have _ : p.1.IsPrime := ((hF_sing p.1).mp p.2).1.1.1
    affineBlowupStrictTransformPrime p.1 (hu_not_p p.1 p.2)
  let imgOf (p : { p : Ideal A // p ∈ F_sing }) : Ideal R :=
    ((stOf p).map (algebraMap Bu Bp)).map e.toRingHom
  let G : Finset { p : Ideal A // p ∈ F_sing } := F_sing.attach.filter (fun p ↦ stOf p ≤ P)
  have hsub_img : F_z_sing ⊆ G.image imgOf := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hq_min : q ∈ I_z.minimalPrimes :=
      (I_z.finite_minimalPrimes_of_isNoetherianRing R).mem_toFinset.mp hq.1
    rw [← he_rad, minimalPrimes_map_ringEquiv e] at hq_min
    obtain ⟨q₀, hq₀_min, rfl⟩ := hq_min
    have hq₀_not_reg : ¬ RegularCurve q₀ := fun h ↦ hq.2 (h.map_ringEquiv e)
    obtain ⟨p, hp_min, _, hp_sing, _, hp1_le, hq₀_eq⟩ :=
      minimalPrimes_blowup_chart_nonRegular hdimA huv hrad hI_le hnoIso_y hP_max huP
        q₀ hq₀_min hq₀_not_reg
    have hp_in : p ∈ F_sing := (hF_sing p).mpr ⟨hp_min, hp_sing⟩
    refine Finset.mem_image.mpr ⟨⟨p, hp_in⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, ?_⟩
    · exact hp1_le
    · dsimp only [imgOf, stOf]; rw [← hq₀_eq]
  have hval : ∀ p ∈ G, deltaInvariant (R ⧸ imgOf p) =
      chartBranchDelta p.1 ((hF_sing p.1).mp p.2).1.1.1 (hu_not_p p.1 p.2) P := by
    intro p hp
    have _ : p.1.IsPrime := ((hF_sing p.1).mp p.2).1.1.1
    have hle : affineBlowupStrictTransformPrime p.1 (hu_not_p p.1 p.2) ≤ P :=
      (Finset.mem_filter.mp hp).2
    rw [chartBranchDelta_of_le p.1 (hu_not_p p.1 p.2) P hle]
    exact deltaInvariant_quotient_eq_deltaAtQuotient hle e
  calc ∑ q ∈ F_z_sing, deltaInvariant (R ⧸ q)
      ≤ ∑ q ∈ G.image imgOf, deltaInvariant (R ⧸ q) :=
        Finset.sum_le_sum_of_subset hsub_img
    _ ≤ ∑ p ∈ G, deltaInvariant (R ⧸ imgOf p) :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
    _ = ∑ p ∈ G, chartBranchDelta p.1 ((hF_sing p.1).mp p.2).1.1.1 (hu_not_p p.1 p.2) P :=
        Finset.sum_congr rfl hval
    _ ≤ ∑ p ∈ F_sing.attach,
          chartBranchDelta p.1 ((hF_sing p.1).mp p.2).1.1.1 (hu_not_p p.1 p.2) P :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Away-from-center `stalkDelta` preservation and global `δ`-splitting under a point blowup. -/
private lemma pointBlowup_delta_away_split {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    [IsJ2Scheme Y] (hdim : topologicalKrullDim Y ≤ 2) (hN1 : HasN1Curves Y)
    {S : Closeds Y} (hS : Dense (S.compl : Set Y)) (hnoIso : NoIsolatedPoints S)
    {y : Y} (hy : y ∈ singularCurveLocus S) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy.1
    let J := pointIdeal Y y hyc
    let π := J.blowupToBase
    have _ : IsRegular J.blowup := (isRegular_and_dim_pointBlowup hdim hy.1).1
    have _ : IsNoetherian J.blowup := isNoetherian_pointBlowup hdim hy.1
    have _ : IsJ2Scheme J.blowup := IsJ2Scheme.of_locallyOfFiniteType π
    let S' : Closeds J.blowup := ⟨π ⁻¹' (S : Set Y) ∪ π.exceptionalLocus,
      (S.isClosed.preimage π.continuous).union π.isClosed_exceptionalLocus⟩
    Dense (S'.compl : Set J.blowup) ∧
    Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap π).radical ∧
    NoIsolatedPoints S' ∧
    ∀ (hS'_d : Dense (S'.compl : Set J.blowup)) (hnoIso' : NoIsolatedPoints S'),
      let hdim_bl := (isRegular_and_dim_pointBlowup hdim hy.1).2
      let hN1_bl := HasN1Curves.of_isPointBlowupTower hdim hN1
        (IsPointBlowupTower.single hdim y hy.1)
      let hfinZ : (Function.support (stalkDelta S')).Finite :=
        (finite_singularCurveLocus hdim_bl hS'_d).subset fun z hz ↦
          (mem_support_stalkDelta_iff hN1_bl hS'_d hnoIso' z).mp hz
      let _ : DecidablePred (fun z ↦ π z = y) := Classical.decPred _
      (∑ z ∈ hfinZ.toFinset.filter (fun z ↦ π z = y), stalkDelta S' z) < stalkDelta S y →
      globalDelta S' < globalDelta S := by
  classical
  intro hyc J π _ _ _ S'
  have hdim_bl : topologicalKrullDim J.blowup ≤ 2 := (isRegular_and_dim_pointBlowup hdim hy.1).2
  have hN1_bl : HasN1Curves J.blowup :=
    HasN1Curves.of_isPointBlowupTower hdim hN1 (IsPointBlowupTower.single hdim y hy.1)
  have hyS : y ∈ (S : Set Y) := mem_of_nonempty_minimalPrimes_stalkIdeal
    (let ⟨p, hp, _⟩ := hy.2; ⟨p, hp⟩)
  obtain ⟨hS'_dense, hvan_eq, haway_eq, hinj, hsurj⟩ :=
    pointBlowup_totalTransform_setup hdim hS hyS hy.1
  have hnoIso' : NoIsolatedPoints S' := by
    rw [noIsolatedPoints_iff, Set.eq_empty_iff_forall_notMem]
    intro z hzIso
    by_cases hzy : π z = y
    · exact notMem_isolatedCurveLocus_fiber hdim hyS hy.1 S' hvan_eq hzy hzIso
    · obtain ⟨e, he⟩ := haway_eq z hzy
      have hco : Order.coheight (π z) = 2 := WithBot.coe_injective (by
        rw [← ringKrullDim_stalk_eq_coheight, ringKrullDim_eq_of_ringEquiv e,
          ringKrullDim_stalk_eq_coheight, hzIso.1])
      have hmin := hzIso.2
      rw [← he, minimalPrimes_map_ringEquiv e] at hmin
      obtain ⟨p, hp, hp_eq⟩ := hmin
      exact Set.eq_empty_iff_forall_notMem.mp hnoIso (π z)
        ⟨hco, (eq_maximalIdeal_of_map_ringEquiv e hp_eq) ▸ hp⟩
  refine ⟨hS'_dense, hvan_eq, hnoIso', fun hS'_d hnoIso'' hfib_lt ↦ ?_⟩
  have haway_delta : ∀ z : J.blowup, π z ≠ y → stalkDelta S' z = stalkDelta S (π z) := fun z hz ↦ by
    obtain ⟨e, he⟩ := haway_eq z hz
    have hco : Order.coheight z = Order.coheight (π z) := WithBot.coe_injective (by
      rw [← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
      exact ringKrullDim_eq_of_ringEquiv e.symm)
    have hcomap_map : ∀ p : Ideal (Y.presheaf.stalk (π z)),
        (p.map e.toRingHom).comap e.toRingHom = p := fun p ↦ by
      ext x; simp only [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      constructor
      · rintro ⟨a, ha, hax⟩
        have hEq : a = x := e.injective hax
        exact hEq ▸ ha
      · exact fun hx ↦ ⟨x, hx, rfl⟩
    by_cases hc : Order.coheight z = 2
    · rw [stalkDelta_eq_of_coheight_eq_two S' hc,
        stalkDelta_eq_of_coheight_eq_two S (hco ▸ hc)]
      refine Finset.sum_nbij (Ideal.comap e.toRingHom) ?_ ?_ ?_ ?_
      · intro q hq
        have hq' := ((Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal z
          |>.finite_minimalPrimes_of_isNoetherianRing _).mem_toFinset.mp hq
        rw [← he, minimalPrimes_map_ringEquiv e] at hq'
        obtain ⟨p, hp, rfl⟩ := hq'
        rw [hcomap_map p]
        exact ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal (π z)
          |>.finite_minimalPrimes_of_isNoetherianRing _).mem_toFinset.mpr hp
      · intro q₁ _ q₂ _ hEq
        have := congrArg (Ideal.map e.toRingHom) hEq
        rwa [Ideal.map_comap_of_surjective e.toRingHom e.surjective,
          Ideal.map_comap_of_surjective e.toRingHom e.surjective] at this
      · intro p hp
        have hp' := ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal (π z)
          |>.finite_minimalPrimes_of_isNoetherianRing _).mem_toFinset.mp hp
        refine ⟨p.map e.toRingHom, Finset.mem_coe.mpr
          (((Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal z
            |>.finite_minimalPrimes_of_isNoetherianRing _).mem_toFinset.mpr
            (by rw [← he, minimalPrimes_map_ringEquiv e]; exact ⟨p, hp', rfl⟩)), hcomap_map p⟩
      · intro q hq
        have hq' := ((Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal z
          |>.finite_minimalPrimes_of_isNoetherianRing _).mem_toFinset.mp hq
        have _ : q.IsPrime := hq'.1.1
        have _ : (q.comap e.toRingHom).IsPrime := hq'.1.1.comap _
        exact (deltaInvariant_eq_of_ringEquiv (Ideal.quotientEquiv (q.comap e.toRingHom) q e
          (Ideal.map_comap_of_surjective e.toRingHom e.surjective q).symm)).symm
    · rw [stalkDelta_eq_zero_of_coheight_ne_two S' hc,
        stalkDelta_eq_zero_of_coheight_ne_two S (hco ▸ hc)]
  have hfinY : (Function.support (stalkDelta S)).Finite :=
    (finite_singularCurveLocus hdim hS).subset fun w hw ↦
      (mem_support_stalkDelta_iff hN1 hS hnoIso w).mp hw
  have hfinZ : (Function.support (stalkDelta S')).Finite :=
    (finite_singularCurveLocus hdim_bl hS'_d).subset fun z hz ↦
      (mem_support_stalkDelta_iff hN1_bl hS'_d hnoIso'' z).mp hz
  have hy_in : y ∈ hfinY.toFinset :=
    hfinY.mem_toFinset.mpr ((mem_support_stalkDelta_iff hN1 hS hnoIso y).mpr hy)
  rw [globalDelta_eq_finsum, globalDelta_eq_finsum, finsum_eq_sum _ hfinZ, finsum_eq_sum _ hfinY,
    ← Finset.sum_filter_add_sum_filter_not _ (fun z ↦ π z = y),
    ← Finset.add_sum_erase _ _ hy_in]
  have haway_sum : ∑ z ∈ hfinZ.toFinset.filter (fun z ↦ ¬ π z = y), stalkDelta S' z =
      ∑ w ∈ hfinY.toFinset.erase y, stalkDelta S w := by
    refine Finset.sum_nbij π ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine Finset.mem_erase.mpr ⟨hz.2, hfinY.mem_toFinset.mpr ?_⟩
      have hne0 : stalkDelta S' z ≠ 0 := hfinZ.mem_toFinset.mp hz.1
      rwa [Function.mem_support, ← haway_delta z hz.2]
    · intro z₁ hz₁ z₂ hz₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      exact hinj hz₁.2 hz₂.2 hEq
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_erase] at hw
      obtain ⟨z, hπz⟩ := hsurj hw.1
      have hz_ne : π z ≠ y := hπz.symm ▸ hw.1
      refine ⟨z, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hfinZ.mem_toFinset.mpr ?_, hz_ne⟩), hπz⟩
      have hne0 : stalkDelta S w ≠ 0 := hfinY.mem_toFinset.mp hw.2
      rwa [Function.mem_support, haway_delta z hz_ne, hπz]
    · intro z hz; exact haway_delta z (Finset.mem_filter.mp hz).2
  rw [haway_sum]
  exact Nat.add_lt_add_right hfib_lt _

private lemma stalkDelta_chart_point_le {Y Z : Scheme.{u}} [IsRegular Z]
    {y : Y} [IsRegularLocalRing (Y.presheaf.stalk y)]
    (hdimA : ringKrullDim (Y.presheaf.stalk y) = 2)
    (π : Z ⟶ Y) {S : Closeds Y} {S' : Closeds Z}
    (hvan_eq : Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap π).radical)
    (hI_le : (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y ≤
      maximalIdeal (Y.presheaf.stalk y))
    (hnoIso_y : ∀ p ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes,
      p ≠ ⊥ ∧ p ≠ maximalIdeal (Y.presheaf.stalk y))
    {u₀ v₀ : Y.presheaf.stalk y}
    (huv : Ideal.span {u₀, v₀} = maximalIdeal (Y.presheaf.stalk y))
    (φ : Spec (.of ((maximalIdeal (Y.presheaf.stalk y)).affineBlowup u₀
      (Localization.Away u₀))) ⟶ Z)
    (hcomp : φ ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y)
        ((maximalIdeal (Y.presheaf.stalk y)).affineBlowup u₀ (Localization.Away u₀)))) ≫
        Y.fromSpecStalk y)
    (hiso : ∀ P, IsIso (φ.stalkMap P))
    (F_sing : Finset (Ideal (Y.presheaf.stalk y)))
    (hF_sing : ∀ p, p ∈ F_sing ↔
      p ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes ∧
      ¬ IsRegularLocalRing (Y.presheaf.stalk y ⧸ p))
    (hu_not_p : ∀ p (_hp : p ∈ F_sing), u₀ ∉ p)
    (Q : PrimeSpectrum ((maximalIdeal (Y.presheaf.stalk y)).affineBlowup u₀ (Localization.Away u₀)))
    (hQ_max : Q.asIdeal.IsMaximal)
    (huQ : algebraMap (Y.presheaf.stalk y) _ u₀ ∈ Q.asIdeal)
    {z : Z} (hQz : φ Q = z) (hz_co : Order.coheight z = 2) :
    have _ : Q.asIdeal.IsPrime := Q.isPrime
    stalkDelta S' z ≤ ∑ p ∈ F_sing.attach,
      chartBranchDelta p.1 ((hF_sing p.1).mp p.2).1.1.1 (hu_not_p p.1 p.2) Q.asIdeal := by
  have _ : Q.asIdeal.IsPrime := Q.isPrime
  obtain ⟨e, he⟩ := exists_stalk_equiv_of_chart π φ hcomp hiso
    (Scheme.IdealSheafData.vanishingIdeal S) Q
  have _ : IsRegularLocalRing (Z.presheaf.stalk (φ Q)) := ‹IsRegular Z›.isRegularLocalRing_stalk _
  have hdim_z : ringKrullDim (Z.presheaf.stalk (φ Q)) = 2 := by
    rw [ringKrullDim_stalk_eq_coheight, hQz, hz_co]; rfl
  have he_rad : (((((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).map
      (algebraMap (Y.presheaf.stalk y) _)).map
      (algebraMap ((maximalIdeal (Y.presheaf.stalk y)).affineBlowup u₀ (Localization.Away u₀))
        (Localization.AtPrime Q.asIdeal))).radical).map e.toRingHom =
      (Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal (φ Q) := by
    rw [hvan_eq, stalkIdeal_radical, map_radical_ringEquiv e, he]
  have h := sum_delta_chart_ring_le hdimA hdim_z (isRadical_stalkIdeal_vanishingIdeal S y)
    hI_le hnoIso_y huv hQ_max huQ e rfl F_sing hF_sing hu_not_p
  rw [he_rad] at h
  rw [← hQz, stalkDelta_eq_of_coheight_eq_two S' (hQz.symm ▸ hz_co)]
  exact h

private lemma per_prime_delta_lt {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdimA : ringKrullDim A = 2) {x t : A} (hxt : Ideal.span {x, t} = maximalIdeal A)
    {p : Ideal A} [p.IsPrime] (hp_dim : ringKrullDim (A ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (A ⧸ p)] (hsing : ¬ IsRegularLocalRing (A ⧸ p))
    (hx_not : x ∉ p) (ht_not : t ∉ p)
    {ι₁ ι₂ : Type u}
    (T₁ : Finset ι₁) (T₂ : Finset ι₂)
    (Q₁ : ι₁ → PrimeSpectrum ((maximalIdeal A).affineBlowup x (Localization.Away x)))
    (hQ₁_inj : ∀ a ∈ T₁, ∀ b ∈ T₁, Q₁ a = Q₁ b → a = b)
    (hQ₁_x : ∀ a ∈ T₁, algebraMap A _ x ∈ (Q₁ a).asIdeal)
    (hT₂_card : T₂.card ≤ 1) :
    let p_inf : PrimeSpectrum ((maximalIdeal A).affineBlowup t (Localization.Away t)) :=
      ⟨infinityIdeal hxt, (isMaximal_infinityIdeal hdimA hxt).isPrime⟩
    (∑ z ∈ T₁,
        have _ : (Q₁ z).asIdeal.IsPrime := (Q₁ z).isPrime
        chartBranchDelta p inferInstance hx_not (Q₁ z).asIdeal) +
      (∑ _z ∈ T₂,
        have _ : p_inf.asIdeal.IsPrime := p_inf.isPrime
        chartBranchDelta p inferInstance ht_not p_inf.asIdeal) <
      deltaInvariant (A ⧸ p) := by
  classical
  intro p_inf
  have _ : p_inf.asIdeal.IsPrime := p_inf.isPrime
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  let Bt := (maximalIdeal A).affineBlowup t (Localization.Away t)
  have hxm : x ∈ maximalIdeal A := hxt ▸ Ideal.subset_span (by simp)
  obtain ⟨S₁, S₂, hS₁, hS₂, hlt⟩ := sum_delta_affineBlowup_lt hdimA hxt p hp_dim hsing
  let p₁ := affineBlowupStrictTransformPrime p hx_not
  let p₂ := affineBlowupStrictTransformPrime p ht_not
  have hle₁ : (∑ z ∈ T₁,
      have _ : (Q₁ z).asIdeal.IsPrime := (Q₁ z).isPrime
      chartBranchDelta p inferInstance hx_not (Q₁ z).asIdeal) ≤
      ∑ Q ∈ S₁, deltaAtQuotient p₁ Q.1.asIdeal := by
    let T₁' := T₁.filter (fun z ↦ p₁ ≤ (Q₁ z).asIdeal)
    have hbrX_eq : (∑ z ∈ T₁,
        have _ : (Q₁ z).asIdeal.IsPrime := (Q₁ z).isPrime
        chartBranchDelta p inferInstance hx_not (Q₁ z).asIdeal) =
        ∑ z ∈ T₁', deltaAtQuotient p₁ (Q₁ z).asIdeal := by
      rw [← Finset.sum_filter_add_sum_filter_not T₁ (fun z ↦ p₁ ≤ (Q₁ z).asIdeal)]
      have hzero : (∑ z ∈ T₁.filter (fun z ↦ ¬ p₁ ≤ (Q₁ z).asIdeal),
          have _ : (Q₁ z).asIdeal.IsPrime := (Q₁ z).isPrime
          chartBranchDelta p inferInstance hx_not (Q₁ z).asIdeal) = 0 :=
        Finset.sum_eq_zero fun z hz ↦
          chartBranchDelta_of_not_le p hx_not (Q₁ z).asIdeal (Finset.mem_filter.mp hz).2
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun z hz ↦
        chartBranchDelta_of_le p hx_not (Q₁ z).asIdeal (Finset.mem_filter.mp hz).2
    rw [hbrX_eq, ← Finset.sum_attach T₁' (fun z ↦ deltaAtQuotient p₁ (Q₁ z).asIdeal)]
    let f_emb : { z : ι₁ // z ∈ T₁' } → { Q : PrimeSpectrum Bx // p₁ ≤ Q.asIdeal } :=
      fun z ↦ ⟨Q₁ z.1, (Finset.mem_filter.mp z.2).2⟩
    have hf_inj : Function.Injective f_emb := fun z₁ z₂ h ↦ Subtype.ext (by
      exact hQ₁_inj z₁.1 (Finset.mem_filter.mp z₁.2).1 z₂.1 (Finset.mem_filter.mp z₂.2).1
        (congrArg Subtype.val h))
    have hf_sub : T₁'.attach.image f_emb ⊆ S₁ := by
      intro Q hQ
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hQ
      exact (hS₁ _).mpr (hQ₁_x z.1 (Finset.mem_filter.mp z.2).1)
    let g : { Q : PrimeSpectrum Bx // p₁ ≤ Q.asIdeal } → ℕ :=
      fun Q ↦ deltaAtQuotient p₁ Q.1.asIdeal
    calc ∑ z ∈ T₁'.attach, g (f_emb z)
        = ∑ Q ∈ T₁'.attach.image f_emb, g Q :=
          (Finset.sum_image (f := g) (fun a _ b _ h ↦ hf_inj h)).symm
      _ ≤ ∑ Q ∈ S₁, g Q := Finset.sum_le_sum_of_subset hf_sub
  have hle₂ : (∑ _z ∈ T₂,
      have _ : p_inf.asIdeal.IsPrime := p_inf.isPrime
      chartBranchDelta p inferInstance ht_not p_inf.asIdeal) ≤
      ∑ Q ∈ S₂, deltaAtQuotient p₂ Q.1.asIdeal := by
    let g₂ : { Q : PrimeSpectrum Bt // p₂ ≤ Q.asIdeal } → ℕ :=
      fun Q ↦ deltaAtQuotient p₂ Q.1.asIdeal
    by_cases h2 : p₂ ≤ p_inf.asIdeal
    · let q_inf : { Q : PrimeSpectrum Bt // p₂ ≤ Q.asIdeal } := ⟨p_inf, h2⟩
      have hbrT : (have _ : p_inf.asIdeal.IsPrime := p_inf.isPrime
          chartBranchDelta p inferInstance ht_not p_inf.asIdeal) = g₂ q_inf :=
        chartBranchDelta_of_le p ht_not p_inf.asIdeal h2
      have hpinf_in : q_inf ∈ S₂ := by
        rw [hS₂]
        refine ⟨?_, ?_⟩
        · change algebraMap A Bt t ∈ infinityIdeal hxt
          rw [infinityIdeal_eq_span hxt]; exact Ideal.subset_span (Or.inl rfl)
        · change (⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩ : Bt) ∈ infinityIdeal hxt
          rw [infinityIdeal_eq_span hxt]; exact Ideal.subset_span (Or.inr rfl)
      rw [Finset.sum_const, smul_eq_mul, hbrT]
      calc T₂.card * g₂ q_inf
          ≤ 1 * g₂ q_inf := Nat.mul_le_mul_right _ hT₂_card
        _ = g₂ q_inf := one_mul _
        _ ≤ ∑ Q ∈ S₂, g₂ Q := Finset.single_le_sum (f := g₂) (fun _ _ ↦ Nat.zero_le _) hpinf_in
    · have hbrT : (have _ : p_inf.asIdeal.IsPrime := p_inf.isPrime
          chartBranchDelta p inferInstance ht_not p_inf.asIdeal) = 0 :=
        chartBranchDelta_of_not_le p ht_not p_inf.asIdeal h2
      rw [Finset.sum_const, smul_eq_mul, hbrT, mul_zero]
      exact Nat.zero_le _
  exact (add_le_add hle₁ hle₂).trans_lt hlt

/-- Single point-blowup step at a singular curve point `y ∈ singularCurveLocus S`: preserves
`Dense (S'.compl)` and `NoIsolatedPoints S'`, and strictly decreases `globalDelta S`. -/
private lemma pointBlowup_singular_step {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    [IsJ2Scheme Y] (hdim : topologicalKrullDim Y ≤ 2) (hN1 : HasN1Curves Y)
    {S : Closeds Y} (hS : Dense (S.compl : Set Y)) (hnoIso : NoIsolatedPoints S)
    {y : Y} (hy : y ∈ singularCurveLocus S) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy.1
    let J := pointIdeal Y y hyc
    let π := J.blowupToBase
    have _ : IsRegular J.blowup := (isRegular_and_dim_pointBlowup hdim hy.1).1
    have _ : IsNoetherian J.blowup := isNoetherian_pointBlowup hdim hy.1
    let S' : Closeds J.blowup := ⟨π ⁻¹' (S : Set Y) ∪ π.exceptionalLocus,
      (S.isClosed.preimage π.continuous).union π.isClosed_exceptionalLocus⟩
    Dense (S'.compl : Set J.blowup) ∧
    NoIsolatedPoints S' ∧
    globalDelta S' < globalDelta S := by
  classical
  intro hyc J π _ _ S'
  have hdim_bl : topologicalKrullDim J.blowup ≤ 2 := (isRegular_and_dim_pointBlowup hdim hy.1).2
  have _ : IsJ2Scheme J.blowup := IsJ2Scheme.of_locallyOfFiniteType π
  have hN1_bl : HasN1Curves J.blowup :=
    HasN1Curves.of_isPointBlowupTower hdim hN1 (IsPointBlowupTower.single hdim y hy.1)
  obtain ⟨hS'_dense, hvan_eq, hnoIso', hdrop_of_fib⟩ :=
    pointBlowup_delta_away_split hdim hN1 hS hnoIso hy
  refine ⟨hS'_dense, hnoIso', hdrop_of_fib hS'_dense hnoIso' ?_⟩
  have hfinZ : (Function.support (stalkDelta S')).Finite :=
    (finite_singularCurveLocus hdim_bl hS'_dense).subset fun z hz ↦
      (mem_support_stalkDelta_iff hN1_bl hS'_dense hnoIso' z).mp hz
  let T := hfinZ.toFinset.filter (fun z ↦ π z = y)
  let A := Y.presheaf.stalk y
  have _ : IsRegularLocalRing A := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hdimA : ringKrullDim A = 2 := by rw [ringKrullDim_stalk_eq_coheight, hy.1]; rfl
  obtain ⟨x, t, hxt⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdimA
  have htx : Ideal.span {t, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxt
  have hxm : x ∈ maximalIdeal A := hxt ▸ Ideal.subset_span (by simp)
  have htm : t ∈ maximalIdeal A := hxt ▸ Ideal.subset_span (by simp)
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (R := A) (hdimA ▸ by decide)
  have hx2 : x ∉ maximalIdeal A ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hxt
  have ht2 : t ∉ maximalIdeal A ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin htx
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  let Bt := (maximalIdeal A).affineBlowup t (Localization.Away t)
  have hdimBx : ringKrullDim Bx ≤ 2 := ringKrullDim_affineBlowup_maximalIdeal_le_two hdimA hxt
  let I_y := (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y
  have hyS : y ∈ (S : Set Y) := mem_of_nonempty_minimalPrimes_stalkIdeal
    (let ⟨p, hp, _⟩ := hy.2; ⟨p, hp⟩)
  have hI_le : I_y ≤ maximalIdeal A := stalkIdeal_vanishingIdeal_le_maximalIdeal hyS
  have hI_ne_bot : I_y ≠ ⊥ := by
    have hdense : Dense ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) := by
      simpa [Scheme.IdealSheafData.coe_support_vanishingIdeal] using hS
    exact stalkIdeal_ne_bot_of_dense_support_compl hdense y
  have hnoIso_y : ∀ p ∈ I_y.minimalPrimes, p ≠ ⊥ ∧ p ≠ maximalIdeal A := fun p hp ↦
    ⟨fun h0 ↦ hI_ne_bot (le_bot_iff.mp (h0 ▸ hp.1.2)),
     fun hmax ↦ Set.eq_empty_iff_forall_notMem.mp hnoIso y ⟨hy.1, hmax ▸ hp⟩⟩
  let F_y := (I_y.finite_minimalPrimes_of_isNoetherianRing A).toFinset
  let F_sing := F_y.filter (fun p ↦ ¬ IsRegularLocalRing (A ⧸ p))
  have hF_sing : ∀ p, p ∈ F_sing ↔ p ∈ I_y.minimalPrimes ∧ ¬ IsRegularLocalRing (A ⧸ p) :=
    fun p ↦ by simp only [F_sing, F_y, Finset.mem_filter, Set.Finite.mem_toFinset]; rfl
  have hF_sing_ne : F_sing.Nonempty := by
    obtain ⟨p, hp, hsing⟩ := hy.2
    exact ⟨p, (hF_sing p).mpr ⟨hp, hsing⟩⟩
  have hp_dim_N1 : ∀ p (hp : p ∈ F_sing),
      have _ : p.IsPrime := ((hF_sing p).mp hp).1.1.1
      ringKrullDim (A ⧸ p) = 1 ∧ TauCeti.Ring.IsN1 (A ⧸ p) := fun p hp ↦ by
    have _ : p.IsPrime := ((hF_sing p).mp hp).1.1.1
    have ⟨hbot, hmax⟩ := hnoIso_y p ((hF_sing p).mp hp).1
    have ⟨_, hdp⟩ := height_and_dim_quotient_of_prime_dim_two hdimA hbot hmax
    exact ⟨hdp, hN1 y p inferInstance hdp.le⟩
  have hx_not_p : ∀ p (hp : p ∈ F_sing), x ∉ p := fun p hp ↦ by
    have _ : p.IsPrime := ((hF_sing p).mp hp).1.1.1
    exact notMem_singular_prime_of_notMem_sq hdimA hxm hx2 p (hp_dim_N1 p hp).1
      ((hF_sing p).mp hp).2
  have ht_not_p : ∀ p (hp : p ∈ F_sing), t ∉ p := fun p hp ↦ by
    have _ : p.IsPrime := ((hF_sing p).mp hp).1.1.1
    exact notMem_singular_prime_of_notMem_sq hdimA htm ht2 p (hp_dim_N1 p hp).1
      ((hF_sing p).mp hp).2
  obtain ⟨φ₁, φ₂, hcomp₁, hcomp₂, hiso₁, hiso₂, -, hinf_not_x, hcover⟩ :=
    pointBlowup_two_charts hdim hy.1 hdimA hxt
  let p_inf : PrimeSpectrum Bt := ⟨infinityIdeal hxt, (isMaximal_infinityIdeal hdimA hxt).isPrime⟩
  let T₁ := T.filter (fun z ↦ ∃ Q : PrimeSpectrum Bx, φ₁ Q = z)
  let T₂ := T.filter (fun z ↦ φ₂ p_inf = z)
  have hT_union : T = T₁ ∪ T₂ := by
    ext z; simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      rcases hcover z (Finset.mem_filter.mp hz).2 with ⟨Q, hQ, _⟩ | hinf
      · exact Or.inl ⟨hz, Q, hQ⟩
      · exact Or.inr ⟨hz, hinf⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hT_disj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨Q, hQ⟩ := (Finset.mem_filter.mp hz₁).2
    exact hinf_not_x Q (hQ.trans (Finset.mem_filter.mp hz₂).2.symm)
  have hQ_of_T₁ : ∀ z ∈ T₁, ∃ Q : PrimeSpectrum Bx, φ₁ Q = z ∧ Q.asIdeal.IsMaximal ∧
      algebraMap A Bx x ∈ Q.asIdeal ∧ Order.coheight z = 2 := fun z hz ↦ by
    have hzT : z ∈ T := (Finset.mem_filter.mp hz).1
    have hzy : π z = y := (Finset.mem_filter.mp hzT).2
    have hz_sing : z ∈ singularCurveLocus S' :=
      (mem_support_stalkDelta_iff hN1_bl hS'_dense hnoIso' z).mp
        (hfinZ.mem_toFinset.mp (Finset.mem_filter.mp hzT).1)
    rcases hcover z hzy with ⟨Q, hQz, hxQ⟩ | hinf
    · obtain ⟨e, -⟩ := exists_stalk_equiv_of_chart π φ₁ hcomp₁ hiso₁
        (Scheme.IdealSheafData.vanishingIdeal S) Q
      have hdim_z : ringKrullDim (J.blowup.presheaf.stalk z) = 2 := by
        rw [ringKrullDim_stalk_eq_coheight, hz_sing.1]; rfl
      have hQ_max : Q.asIdeal.IsMaximal :=
        isMaximal_of_ringKrullDim_atPrime_eq_two hdimBx
          (by rw [ringKrullDim_eq_of_ringEquiv e, hQz]; exact hdim_z)
      exact ⟨Q, hQz, hQ_max, hxQ, hz_sing.1⟩
    · obtain ⟨Q, hQz⟩ := (Finset.mem_filter.mp hz).2
      exact False.elim (hinf_not_x Q (hQz.trans hinf.symm))
  let Q₁ (z : { z : J.blowup // z ∈ T₁ }) : PrimeSpectrum Bx := (hQ_of_T₁ z.1 z.2).choose
  have hQ₁_spec (z : { z : J.blowup // z ∈ T₁ }) : φ₁ (Q₁ z) = z.1 ∧ (Q₁ z).asIdeal.IsMaximal ∧
      algebraMap A Bx x ∈ (Q₁ z).asIdeal ∧ Order.coheight z.1 = 2 :=
    (hQ_of_T₁ z.1 z.2).choose_spec
  let brX (p : { p : Ideal A // p ∈ F_sing }) (z : { z : J.blowup // z ∈ T₁ }) : ℕ :=
    have _ : (Q₁ z).asIdeal.IsPrime := (Q₁ z).isPrime
    chartBranchDelta p.1 ((hF_sing p.1).mp p.2).1.1.1 (hx_not_p p.1 p.2) (Q₁ z).asIdeal
  let brT (p : { p : Ideal A // p ∈ F_sing }) : ℕ :=
    have _ : p_inf.asIdeal.IsPrime := p_inf.isPrime
    chartBranchDelta p.1 ((hF_sing p.1).mp p.2).1.1.1 (ht_not_p p.1 p.2) p_inf.asIdeal
  have hT₁_bound : ∑ z ∈ T₁, stalkDelta S' z ≤
      ∑ p ∈ F_sing.attach, ∑ z ∈ T₁.attach, brX p z := by
    rw [Finset.sum_comm, ← Finset.sum_attach T₁ (fun z ↦ stalkDelta S' z)]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    obtain ⟨hQz, hQ_max, hxQ, hz_co⟩ := hQ₁_spec z
    exact stalkDelta_chart_point_le hdimA π hvan_eq hI_le hnoIso_y hxt φ₁ hcomp₁ hiso₁
      F_sing hF_sing hx_not_p (Q₁ z) hQ_max hxQ hQz hz_co
  have hT₂_bound : ∑ z ∈ T₂, stalkDelta S' z ≤
      ∑ p ∈ F_sing.attach, ∑ _z ∈ T₂.attach, brT p := by
    rw [Finset.sum_comm, ← Finset.sum_attach T₂ (fun z ↦ stalkDelta S' z)]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hzT : z.1 ∈ T := (Finset.mem_filter.mp z.2).1
    have hinf : φ₂ p_inf = z.1 := (Finset.mem_filter.mp z.2).2
    have hz_sing : z.1 ∈ singularCurveLocus S' :=
      (mem_support_stalkDelta_iff hN1_bl hS'_dense hnoIso' z.1).mp
        (hfinZ.mem_toFinset.mp (Finset.mem_filter.mp hzT).1)
    have hP_max : p_inf.asIdeal.IsMaximal := isMaximal_infinityIdeal hdimA hxt
    have ht_inf : algebraMap A Bt t ∈ p_inf.asIdeal := by
      change algebraMap A Bt t ∈ infinityIdeal hxt
      rw [infinityIdeal_eq_span hxt]; exact Ideal.subset_span (Or.inl rfl)
    exact stalkDelta_chart_point_le hdimA π hvan_eq hI_le hnoIso_y htx φ₂ hcomp₂ hiso₂
      F_sing hF_sing ht_not_p p_inf hP_max ht_inf hinf hz_sing.1
  have hT₂_card : T₂.attach.card ≤ 1 := by
    rw [Finset.card_attach, Finset.card_le_one]
    intro z₁ hz₁ z₂ hz₂
    exact (Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2
  have hper_p : ∀ p ∈ F_sing.attach,
      (∑ z ∈ T₁.attach, brX p z) + (∑ _z ∈ T₂.attach, brT p) < deltaInvariant (A ⧸ p.1) := by
    intro p _
    have _ : p.1.IsPrime := ((hF_sing p.1).mp p.2).1.1.1
    have ⟨hp_dim, _⟩ := hp_dim_N1 p.1 p.2
    exact per_prime_delta_lt hdimA hxt hp_dim ((hF_sing p.1).mp p.2).2
      (hx_not_p p.1 p.2) (ht_not_p p.1 p.2) T₁.attach T₂.attach Q₁
      (fun a _ b _ h ↦ Subtype.ext (by rw [← (hQ₁_spec a).1, ← (hQ₁_spec b).1, h]))
      (fun a _ ↦ (hQ₁_spec a).2.2.1) hT₂_card
  have hsum_sing_le : ∑ p ∈ F_sing, deltaInvariant (A ⧸ p) ≤ stalkDelta S y := by
    rw [stalkDelta_eq_of_coheight_eq_two S hy.1]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  calc ∑ z ∈ T, stalkDelta S' z
      = (∑ z ∈ T₁, stalkDelta S' z) + (∑ z ∈ T₂, stalkDelta S' z) := by
        rw [hT_union, Finset.sum_union hT_disj]
    _ ≤ (∑ p ∈ F_sing.attach, ∑ z ∈ T₁.attach, brX p z) +
        (∑ p ∈ F_sing.attach, ∑ _z ∈ T₂.attach, brT p) := add_le_add hT₁_bound hT₂_bound
    _ = ∑ p ∈ F_sing.attach, ((∑ z ∈ T₁.attach, brX p z) + (∑ _z ∈ T₂.attach, brT p)) :=
        (Finset.sum_add_distrib).symm
    _ < ∑ p ∈ F_sing.attach, deltaInvariant (A ⧸ p.1) :=
        Finset.sum_lt_sum_of_nonempty (Finset.attach_nonempty_iff.mpr hF_sing_ne) hper_p
    _ = ∑ p ∈ F_sing, deltaInvariant (A ⧸ p) :=
        Finset.sum_attach F_sing (fun p ↦ deltaInvariant (A ⧸ p))
    _ ≤ stalkDelta S y := hsum_sing_le

/-- **Stage 2**: Given a closed subset `S` with dense complement and `NoIsolatedPoints S` on a
regular Noetherian J-2 surface with `HasN1Curves`, induction on `globalDelta S` yields a
point-blowup tower making all coheight-2 minimal primes regular curves, isomorphic over every RNC
open `V ⊆ Y`. -/
theorem exists_pointBlowupTower_regularCurves_of_noIsolated
    {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y] [IsJ2Scheme Y]
    (hdim : topologicalKrullDim Y ≤ 2) (hN1 : HasN1Curves Y)
    (S : Closeds Y) (hS : Dense (S.compl : Set Y)) (hnoIso : NoIsolatedPoints S) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (f : Z ⟶ Y),
      IsPointBlowupTower n f ∧
      (∀ (z : Z), Order.coheight z = 2 →
        ∀ p ∈ ((Scheme.IdealSheafData.vanishingIdeal
          ⟨f ⁻¹' (S : Set Y) ∪ f.exceptionalLocus,
            (S.isClosed.preimage f.continuous).union f.isClosed_exceptionalLocus⟩).stalkIdeal
              z).minimalPrimes,
          ∃ t ∈ IsLocalRing.maximalIdeal (Z.presheaf.stalk z),
            t ∉ IsLocalRing.maximalIdeal (Z.presheaf.stalk z) ^ 2 ∧ p = Ideal.span {t}) ∧
      (∀ V : Y.Opens,
        ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings →
          IsIso (f ∣_ V)) := by
  obtain ⟨k, hk⟩ : ∃ k, globalDelta S ≤ k := ⟨_, le_rfl⟩
  induction k generalizing Y with
  | zero =>
    let idY : Y ⟶ Y := 𝟙 Y
    refine ⟨0, Y, idY, IsPointBlowupTower.id Y, ?_, fun V _ ↦ by
      rw [morphismRestrict_id]; exact IsIso.id _⟩
    have hEq : (⟨idY ⁻¹' (S : Set Y) ∪ idY.exceptionalLocus,
        (S.isClosed.preimage idY.continuous).union idY.isClosed_exceptionalLocus⟩ : Closeds Y) =
        S := Closeds.ext (by
      change idY ⁻¹' (S : Set Y) ∪ idY.exceptionalLocus = (S : Set Y)
      rw [Scheme.Hom.exceptionalLocus_eq_empty_of_isIso, Set.union_empty]; rfl)
    rw [hEq]
    intro z hz_co p hp
    have _ : IsRegularLocalRing (Y.presheaf.stalk z) := ‹IsRegular Y›.isRegularLocalRing_stalk z
    have hdim_z : ringKrullDim (Y.presheaf.stalk z) = 2 := by
      rw [ringKrullDim_stalk_eq_coheight, hz_co]; rfl
    have hI_ne_bot : (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal z ≠ ⊥ := by
      have hdense : Dense ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) := by
        simpa [Scheme.IdealSheafData.coe_support_vanishingIdeal] using hS
      exact stalkIdeal_ne_bot_of_dense_support_compl hdense z
    have _ : p.IsPrime := hp.1.1
    have hp_bot : p ≠ ⊥ := fun h0 ↦ hI_ne_bot (le_bot_iff.mp (h0 ▸ hp.1.2))
    have hp_max : p ≠ maximalIdeal (Y.presheaf.stalk z) := fun hmax ↦
      Set.eq_empty_iff_forall_notMem.mp hnoIso z ⟨hz_co, hmax ▸ hp⟩
    have hregQ : IsRegularLocalRing (Y.presheaf.stalk z ⧸ p) := by
      by_contra hsing
      have hz_sup : z ∈ Function.support (stalkDelta S) :=
        (mem_support_stalkDelta_iff hN1 hS hnoIso z).mpr ⟨hz_co, p, hp, hsing⟩
      have hfin : (Function.support (stalkDelta S)).Finite :=
        (finite_singularCurveLocus hdim hS).subset fun w hw ↦
          (mem_support_stalkDelta_iff hN1 hS hnoIso w).mp hw
      have hpos : 0 < globalDelta S := by
        rw [globalDelta_eq_finsum, finsum_eq_sum _ hfin]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨z, hfin.mem_toFinset.mpr hz_sup, Nat.pos_of_ne_zero (Function.mem_support.mp hz_sup)⟩
      omega
    exact (regularCurve_iff p).mp
      ((regularCurve_iff_isRegularLocalRing_quotient hdim_z hp_bot hp_max).mpr hregQ)
  | succ k ih =>
    by_cases h0 : globalDelta S = 0
    · exact ih hdim hN1 S hS hnoIso (h0 ▸ Nat.zero_le k)
    · have hsup_ne : (Function.support (stalkDelta S)).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hempty
        apply h0
        rw [globalDelta_eq_finsum]
        exact finsum_eq_zero_of_forall_eq_zero fun y ↦ by
          by_contra hne; exact Set.eq_empty_iff_forall_notMem.mp hempty y hne
      obtain ⟨y, hy_sup⟩ := hsup_ne
      have hy : y ∈ singularCurveLocus S :=
        (mem_support_stalkDelta_iff hN1 hS hnoIso y).mp hy_sup
      let hyc := isClosed_singleton_of_coheight_eq_two hdim hy.1
      let J := pointIdeal Y y hyc
      let π := J.blowupToBase
      have ⟨hreg_bl, hdim_bl⟩ := isRegular_and_dim_pointBlowup hdim hy.1
      have _ : IsNoetherian J.blowup := isNoetherian_pointBlowup hdim hy.1
      have _ : IsJ2Scheme J.blowup := IsJ2Scheme.of_locallyOfFiniteType π
      have hN1_bl : HasN1Curves J.blowup :=
        HasN1Curves.of_isPointBlowupTower hdim hN1 (IsPointBlowupTower.single hdim y hy.1)
      let S' : Closeds J.blowup := ⟨π ⁻¹' (S : Set Y) ∪ π.exceptionalLocus,
        (S.isClosed.preimage π.continuous).union π.isClosed_exceptionalLocus⟩
      obtain ⟨hS'_dense, hnoIso', hdrop⟩ :=
        pointBlowup_singular_step hdim hN1 hS hnoIso hy
      obtain ⟨n, Z, g, hg_tower, hg_reg, hg_iso⟩ :=
        ih hdim_bl hN1_bl S' hS'_dense hnoIso' (Nat.le_of_lt_succ (lt_of_lt_of_le hdrop hk))
      refine ⟨n + 1, Z, g ≫ π, IsPointBlowupTower.succ hdim y hy.1 g hg_tower, ?_,
        fun V hV ↦ isIso_comp_pointBlowup_of_notMem hdim hy.1
          (fun W hW hyW ↦ (notMem_isolated_and_singular_of_rnc hW hyW).2 hy)
          g S' rfl hg_iso hV⟩
      have hEq : (⟨(g ≫ π) ⁻¹' (S : Set Y) ∪ (g ≫ π).exceptionalLocus,
          (S.isClosed.preimage (g ≫ π).continuous).union (g ≫ π).isClosed_exceptionalLocus⟩ :
            Closeds Z) =
          ⟨g ⁻¹' (S' : Set J.blowup) ∪ g.exceptionalLocus,
            (S'.isClosed.preimage g.continuous).union g.isClosed_exceptionalLocus⟩ :=
        Closeds.ext (preimage_union_exceptionalLocus_comp g π hg_tower.surjective
          (isModification_pointBlowupToBase hdim hy.1) S)
      rw [hEq]; exact hg_reg

end SingularCurveResolution

/-! ### 3. Master Embedded Curve Desingularization Theorem -/

section MasterTheorem

/-- **Embedded curve desingularization on regular Noetherian J-2 surfaces**:
Given a regular Noetherian J-2 surface `Y₀` (`topologicalKrullDim Y₀ ≤ 2`, `HasN1Curves Y₀`) and an
ideal sheaf `D₀` with dense complement `D₀.support.compl`, there exists a finite sequence of
closed-point blowups `f₁ : Z₁ ⟶ Y₀` (`IsPointBlowupTower n f₁`) such that:
1. At every coheight-2 point `z : Z₁`, every minimal prime of the reduced total transform
   `vanishingIdeal (f₁⁻¹'(D₀.support) ∪ f₁.exceptionalLocus)` is a regular curve (`Ideal.span {t}`
   with `t ∈ 𝔪_z \ 𝔪_z²`).
2. Over every open `U ⊆ Y₀` where `D₀|_U` is already regular normal crossings, `f₁ ∣_ U` is an
   isomorphism. -/
theorem exists_pointBlowupTower_hasRegularCurveComponents
    (Y₀ : Scheme.{u}) [IsRegular Y₀] [IsNoetherian Y₀] [IsJ2Scheme Y₀]
    (hdim : topologicalKrullDim Y₀ ≤ 2) (hN1 : HasN1Curves Y₀)
    (D₀ : Y₀.IdealSheafData) (hD₀ : Dense (D₀.support.compl : Set Y₀)) :
    ∃ (n : ℕ) (Z₁ : Scheme.{u}) (f₁ : Z₁ ⟶ Y₀),
      IsPointBlowupTower n f₁ ∧
      (∀ (z : Z₁), Order.coheight z = 2 →
        ∀ p ∈ ((Scheme.IdealSheafData.vanishingIdeal
          ⟨f₁ ⁻¹' (D₀.support : Set Y₀) ∪ f₁.exceptionalLocus,
            (D₀.support.isClosed.preimage f₁.continuous).union
              f₁.isClosed_exceptionalLocus⟩).stalkIdeal z).minimalPrimes,
          ∃ t ∈ IsLocalRing.maximalIdeal (Z₁.presheaf.stalk z),
            t ∉ IsLocalRing.maximalIdeal (Z₁.presheaf.stalk z) ^ 2 ∧ p = Ideal.span {t}) ∧
      (∀ U : Y₀.Opens, (D₀.comap U.ι).IsRegularNormalCrossings → IsIso (f₁ ∣_ U)) := by
  let S₀ : Closeds Y₀ := D₀.support
  obtain ⟨n₁, Z₀, f₁, hf₁_tower, ⟨hS₁_dense, hnoIso₁⟩, hf₁_iso⟩ :=
    exists_pointBlowupTower_noIsolatedPoints hdim S₀ hD₀
  have ⟨hreg₀, hdim₀⟩ := hf₁_tower.isRegular_and_dim hdim
  have hf₁_mod : IsModification f₁ := hf₁_tower.isModification
  have _ : IsNoetherian Z₀ := isNoetherian_of_finiteType f₁
  have _ : IsJ2Scheme Z₀ := IsJ2Scheme.of_locallyOfFiniteType f₁
  have hN1₀ : HasN1Curves Z₀ := HasN1Curves.of_isPointBlowupTower hdim hN1 hf₁_tower
  let S₁ : Closeds Z₀ := ⟨f₁ ⁻¹' (S₀ : Set Y₀) ∪ f₁.exceptionalLocus,
    (S₀.isClosed.preimage f₁.continuous).union f₁.isClosed_exceptionalLocus⟩
  obtain ⟨n₂, Z₁, f₂, hf₂_tower, hreg₂, hf₂_iso⟩ :=
    exists_pointBlowupTower_regularCurves_of_noIsolated hdim₀ hN1₀ S₁ hS₁_dense hnoIso₁
  refine ⟨n₂ + n₁, Z₁, f₂ ≫ f₁, hf₂_tower.comp hf₁_tower, ?_, fun U hU ↦ ?_⟩
  · have hEq : (⟨(f₂ ≫ f₁) ⁻¹' (S₀ : Set Y₀) ∪ (f₂ ≫ f₁).exceptionalLocus,
        (S₀.isClosed.preimage (f₂ ≫ f₁).continuous).union (f₂ ≫ f₁).isClosed_exceptionalLocus⟩ :
          Closeds Z₁) =
        ⟨f₂ ⁻¹' (S₁ : Set Z₀) ∪ f₂.exceptionalLocus,
          (S₁.isClosed.preimage f₂.continuous).union f₂.isClosed_exceptionalLocus⟩ :=
      Closeds.ext (preimage_union_exceptionalLocus_comp f₂ f₁ hf₂_tower.surjective hf₁_mod S₀)
    rw [hEq]; exact hreg₂
  · have hU_van :
        ((Scheme.IdealSheafData.vanishingIdeal S₀).comap U.ι).IsRegularNormalCrossings := by
      have hrad_D : (D₀.comap U.ι).radical = D₀.comap U.ι :=
        (D₀.comap U.ι).isReduced_subscheme_iff_radical_eq.mp hU.isReduced_subscheme
      have hrad_S := radical_comap_vanishingIdeal_open S₀ U
      have hsupp : ((Scheme.IdealSheafData.vanishingIdeal S₀).comap U.ι).support =
          (D₀.comap U.ι).support := Closeds.ext (by
        rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
        ext x
        change U.ι x ∈ ((Scheme.IdealSheafData.vanishingIdeal S₀).support : Set Y₀) ↔
          U.ι x ∈ (D₀.support : Set Y₀)
        rw [Scheme.IdealSheafData.coe_support_vanishingIdeal])
      have hEq : (Scheme.IdealSheafData.vanishingIdeal S₀).comap U.ι = D₀.comap U.ι := by
        rw [← hrad_S, ← hrad_D, ← Scheme.IdealSheafData.vanishingIdeal_support,
          ← Scheme.IdealSheafData.vanishingIdeal_support, hsupp]
      exact hEq ▸ hU
    have hf₁U : IsIso (f₁ ∣_ U) := hf₁_iso U hU_van
    have hV_rnc := rnc_comap_of_isIso_restrict f₁ (S_Z := S₁) rfl hf₁U hU_van
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (hf₂_iso (f₁ ⁻¹ᵁ U) hV_rnc) hf₁U

end MasterTheorem

end AlgebraicGeometry
