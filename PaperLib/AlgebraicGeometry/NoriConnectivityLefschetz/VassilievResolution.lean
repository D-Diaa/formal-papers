/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.CompactifyVanishing
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SphereTubular
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.VassilievStrata

import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.TubeIsotopy
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.VassilievVanishing
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.VietorisBegle
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension

/-!
# Vassiliev Resolution, Fiberwise Sphere Shear Isotopy, and Nori–Green Connectivity

This module constructs the fiberwise sphere shear isotopy on `SphereComp (F × H) × Y`, proves the
outer-stratum Thom–Gysin isomorphism via Tietze extension and antitone intersection passage,
performs bounded-range Five-Lemma induction across the Vassiliev filtration and Carathéodory tail,
descends via relative convex-fiber Vietoris–Begle, and proves Nori–Green connectivity under
standard Lean axioms for all `1 ≤ h ≤ N`.

## Main declarations

* `PaperLib.AlgebraicGeometry.zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify`,
  `PaperLib.AlgebraicGeometry.zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus`,
  `PaperLib.AlgebraicGeometry.zeroSection_sphereTubeEmbedProd_preimage_vassilievHull`,
  `PaperLib.AlgebraicGeometry.zeroSection_sphereTubeEmbedProd_preimage_infty_prod`: zero-section
  preimage identities for compactified product strata.
* `PaperLib.AlgebraicGeometry.isIso_thomGysin_vassilievOuter`: outer-stratum Thom–Gysin
  isomorphism on `(vassilievLocus (k + 1), vassilievBad k)`.
* `PaperLib.AlgebraicGeometry.epi_and_isIso_thomGysin_vassilievHull`: Thom–Gysin connectivity on
  the Vassiliev resolution `(vassilievHull, {∞} × B_E)`.
* `PaperLib.AlgebraicGeometry.epi_and_isIso_thomGysin_singLocusV`: Vietoris–Begle descent onto
  the compactified singular locus `(closedCompactify (singLocusV N d), {∞})`.
* `PaperLib.AlgebraicGeometry.nori_green_connectivity_proof`: proof under standard Lean axioms of
  Nori–Green connectivity for universal smooth complete intersections (`1 ≤ h ≤ N`).
-/

public section

noncomputable section

open CategoryTheory Limits Topology AlgebraicTopology AlgebraicGeometry
open scoped Matrix

namespace PaperLib.AlgebraicGeometry

/-! ### Section 1: Positive-Real Scaling Invariance and Fiberwise Sphere Shear Isotopy -/

section ShearIsotopy

private lemma isSingularAt_tupleOfSplit_smul_pos {N h : ℕ} {d : Fin h → ℕ}
    {v : BaseFib h × RestHyp N d} {t : ℝ} (ht : 0 < t)
    {p : (projectiveSpace ℂ N).Analytification ℂ} :
    isSingularAt (tupleOfSplit (t • v)) p ↔ isSingularAt (tupleOfSplit v) p := by
  obtain ⟨z, hz, rfl⟩ := exists_projPointOfVec_eq p
  rw [isSingularAt_projPointOfVec_iff _ hz, isSingularAt_projPointOfVec_iff _ hz]
  let c : ℂ := (t : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hval : ∀ j : Fin h, MvPolynomial.aeval z ((tupleOfSplit (t • v)).component j).1 =
      c * MvPolynomial.aeval z ((tupleOfSplit v).component j).1 := fun j ↦ by
    rw [tupleOfSplit_smul_real t v j, map_smul, smul_eq_mul]
  have hjac : homogTupleJacobian (tupleOfSplit (t • v)) z =
      c • homogTupleJacobian (tupleOfSplit v) z := by
    ext j i
    simp only [homogTupleJacobian_apply, Matrix.smul_apply, smul_eq_mul]
    rw [tupleOfSplit_smul_real t v j, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  have hrank : (homogTupleJacobian (tupleOfSplit (t • v)) z).rank =
      (homogTupleJacobian (tupleOfSplit v) z).rank := by
    rw [hjac]
    have hrange : LinearMap.range (c • homogTupleJacobian (tupleOfSplit v) z).mulVecLin =
        LinearMap.range (homogTupleJacobian (tupleOfSplit v) z).mulVecLin := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; exact ⟨c • x, by simp⟩
      · rintro ⟨x, rfl⟩; exact ⟨c⁻¹ • x, by simp [smul_smul, inv_mul_cancel₀ hc]⟩
    change Module.finrank ℂ _ = Module.finrank ℂ _; rw [hrange]
  rw [hrank]; refine and_congr (forall_congr' fun j ↦ ?_) Iff.rfl
  rw [hval j, mul_eq_zero, or_iff_right hc]

private lemma isZero_isIso_hom {X Y : ModuleCat.{0} ℚ}
    (hX : IsZero X) (hY : IsZero Y) (f : X ⟶ Y) : IsIso f :=
  ⟨⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩⟩

private def stereoInv (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : SphereComp E) : E :=
  (1 / (1 - (q.1).2)) • (q.1).1

private lemma stereoInv_stereoIncl {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : stereoInv E (stereoIncl E v) = v := by
  unfold stereoInv
  have hpos : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have h1 : 1 - ((stereoIncl E v).1).2 = 2 / (1 + ‖v‖ ^ 2) := by
    rw [stereoIncl_val_snd]; field_simp; ring
  rw [h1, stereoIncl_val_fst, smul_smul]
  have hmul : 1 / (2 / (1 + ‖v‖ ^ 2)) * (2 / (1 + ‖v‖ ^ 2)) = 1 := by field_simp
  rw [hmul, one_smul]

private def fiberShearMap {F H Y : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Y → F → H) (t : ℝ) (p : SphereComp (F × H) × Y) : SphereComp (F × H) × Y := by
  classical
  exact if p.1 = sphereInfty (F × H) then (sphereInfty (F × H), p.2)
  else let v := stereoInv (F × H) p.1; (stereoIncl (F × H) (v.1, v.2 + t • S p.2 v.1), p.2)

private lemma fiberShearMap_infty {F H Y : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Y → F → H) (t : ℝ) (y : Y) :
    fiberShearMap S t (sphereInfty (F × H), y) = (sphereInfty (F × H), y) := by
  unfold fiberShearMap; split_ifs with h <;> [rfl; exact (h rfl).elim]

private lemma fiberShearMap_stereoIncl {F H Y : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Y → F → H) (t : ℝ) (a : F) (x : H) (y : Y) :
    fiberShearMap S t (stereoIncl (F × H) (a, x), y) =
      (stereoIncl (F × H) (a, x + t • S y a), y) := by
  unfold fiberShearMap; split_ifs with h
  · exact (stereoIncl_ne_infty (F × H) (a, x) h).elim
  · rw [stereoInv_stereoIncl]

private lemma fiberShearMap_snd {F H Y : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Y → F → H) (t : ℝ) (p : SphereComp (F × H) × Y) :
    (fiberShearMap S t p).2 = p.2 := by
  unfold fiberShearMap; split_ifs <;> rfl

private lemma fiberShearMap_neg_comp {F H Y : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Y → F → H) (t : ℝ) (p : SphereComp (F × H) × Y) :
    fiberShearMap (fun y a ↦ -S y a) t (fiberShearMap S t p) = p := by
  rcases p with ⟨q, y⟩
  by_cases hq : q = sphereInfty (F × H)
  · subst hq; simp only [fiberShearMap_infty]
  · obtain ⟨⟨a, x⟩, rfl⟩ : q ∈ Set.range (stereoIncl (F × H)) := by
      rw [range_stereoIncl]; exact hq
    rw [fiberShearMap_stereoIncl, fiberShearMap_stereoIncl]
    simp only [smul_neg, add_neg_cancel_right]

private lemma fiberShearMap_zero {F H Y : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Y → F → H) (p : SphereComp (F × H) × Y) :
    fiberShearMap S 0 p = p := by
  rcases p with ⟨q, y⟩
  by_cases hq : q = sphereInfty (F × H)
  · subst hq; exact fiberShearMap_infty S 0 y
  · obtain ⟨⟨a, x⟩, rfl⟩ : q ∈ Set.range (stereoIncl (F × H)) := by rw [range_stereoIncl]; exact hq
    rw [fiberShearMap_stereoIncl, zero_smul, add_zero]

private lemma fiberShearMap_zeroSection {F H : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Y : Type 0} [TopologicalSpace Y]
    {S : Y → F → H} (hS0 : ∀ y, S y 0 = 0) (t : ℝ) (z : SphereComp H × Y) :
    fiberShearMap S t (zeroSection (sphereTubeBigProd F H (TopCat.of Y)) z) =
      zeroSection (sphereTubeBigProd F H (TopCat.of Y)) z := by
  rcases z with ⟨p, y⟩
  rw [zeroSection_sphereTubeBigProd, zeroSection_sphereTubeEmbedProd_apply]
  by_cases hp : p = sphereInfty H
  · subst hp
    rw [zeroSection_sphereTubeEmbed_infty, fiberShearMap_infty]
  · obtain ⟨x, rfl⟩ : p ∈ Set.range (stereoIncl H) := by rw [range_stereoIncl]; exact hp
    rw [zeroSection_sphereTubeEmbed_stereoIncl, fiberShearMap_stereoIncl, hS0 y, smul_zero,
      add_zero]

private lemma fiberShearMap_bounds {F H Y : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Y → F → H} {C : ℝ} (hC0 : 0 ≤ C) (hSb : ∀ y a, ‖S y a‖ ≤ C * ‖a‖)
    (t : unitInterval) (q : SphereComp (F × H)) (y : Y) :
    let q' := (fiberShearMap S (t : ℝ) (q, y)).1
    0 ≤ 1 - (q'.1).2 ∧
    1 - (q'.1).2 ≤ (1 + C) ^ 2 * (1 - (q.1).2) ∧
    ‖(q'.1).1‖ ^ 2 ≤ 2 * (1 + C) ^ 2 * (1 - (q.1).2) := by
  intro q'
  have hle1 : ∀ r : SphereComp (F × H), (r.1).2 ≤ 1 := fun r ↦ by
    have h := r.2; nlinarith [sq_nonneg ‖(r.1).1‖]
  have h0' : 0 ≤ 1 - (q'.1).2 := sub_nonneg.2 (hle1 q')
  have hbound2 : 1 - (q'.1).2 ≤ (1 + C) ^ 2 * (1 - (q.1).2) := by
    by_cases hq : q = sphereInfty (F × H)
    · subst hq
      have hq' : q' = sphereInfty (F × H) := congrArg Prod.fst (fiberShearMap_infty S t y)
      rw [hq', sphereInfty_val]; simp
    · obtain ⟨⟨a, x⟩, rfl⟩ : q ∈ Set.range (stereoIncl (F × H)) := by
        rw [range_stereoIncl]; exact hq
      have hq' : q' = stereoIncl (F × H) (a, x + (t : ℝ) • S y a) :=
        congrArg Prod.fst (fiberShearMap_stereoIncl S t a x y)
      rw [hq']
      let v : F × H := (a, x)
      let v' : F × H := (a, x + (t : ℝ) • S y a)
      have hv_pos : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
      have hv'_pos : (0 : ℝ) < 1 + ‖v'‖ ^ 2 := by positivity
      have h1 : 1 - ((stereoIncl (F × H) v).1).2 = 2 / (1 + ‖v‖ ^ 2) := by
        rw [stereoIncl_val_snd]; field_simp; ring
      have h1' : 1 - ((stereoIncl (F × H) v').1).2 = 2 / (1 + ‖v'‖ ^ 2) := by
        rw [stereoIncl_val_snd]; field_simp; ring
      rw [h1, h1']
      have hna : ‖a‖ ≤ ‖v'‖ := le_max_left ‖a‖ ‖x + (t : ℝ) • S y a‖
      have hnx' : ‖x + (t : ℝ) • S y a‖ ≤ ‖v'‖ := le_max_right ‖a‖ ‖x + (t : ℝ) • S y a‖
      have hS_norm : ‖(t : ℝ) • S y a‖ ≤ C * ‖v'‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
        calc (t : ℝ) * ‖S y a‖ ≤ 1 * (C * ‖a‖) :=
              mul_le_mul t.2.2 (hSb y a) (norm_nonneg _) zero_le_one
          _ = C * ‖a‖ := one_mul _
          _ ≤ C * ‖v'‖ := mul_le_mul_of_nonneg_left hna hC0
      have hnx : ‖x‖ ≤ (1 + C) * ‖v'‖ := by
        have hsub : x = (x + (t : ℝ) • S y a) - (t : ℝ) • S y a := by abel
        calc ‖x‖ = ‖(x + (t : ℝ) • S y a) - (t : ℝ) • S y a‖ := congrArg norm hsub
          _ ≤ ‖x + (t : ℝ) • S y a‖ + ‖(t : ℝ) • S y a‖ := norm_sub_le _ _
          _ ≤ ‖v'‖ + C * ‖v'‖ := add_le_add hnx' hS_norm
          _ = (1 + C) * ‖v'‖ := by ring
      have hnv : ‖v‖ ≤ (1 + C) * ‖v'‖ := by
        rw [Prod.norm_def]; exact max_le (by nlinarith [norm_nonneg v', hna, hC0]) hnx
      have hnv_sq : 1 + ‖v‖ ^ 2 ≤ (1 + C) ^ 2 * (1 + ‖v'‖ ^ 2) := by
        have hsq : ‖v‖ ^ 2 ≤ ((1 + C) * ‖v'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnv 2
        have hK1 : 1 ≤ (1 + C) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ‖v'‖]
      rw [mul_div_assoc', div_le_div_iff₀ hv'_pos hv_pos]; nlinarith
  have hbound3 : ‖(q'.1).1‖ ^ 2 ≤ 2 * (1 + C) ^ 2 * (1 - (q.1).2) := by
    have hsq : ‖(q'.1).1‖ ^ 2 = (1 + (q'.1).2) * (1 - (q'.1).2) := by have h := q'.2; linarith
    have h2 : 1 + (q'.1).2 ≤ 2 := by linarith [hle1 q']
    calc ‖(q'.1).1‖ ^ 2 = (1 + (q'.1).2) * (1 - (q'.1).2) := hsq
      _ ≤ 2 * (1 - (q'.1).2) := mul_le_mul_of_nonneg_right h2 h0'
      _ ≤ 2 * ((1 + C) ^ 2 * (1 - (q.1).2)) := mul_le_mul_of_nonneg_left hbound2 (by norm_num)
      _ = 2 * (1 + C) ^ 2 * (1 - (q.1).2) := by ring
  exact ⟨h0', hbound2, hbound3⟩

private lemma continuous_fiberShearMap {F H Y : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace Y] {S : Y → F → H} (hS_cont : Continuous fun p : Y × F ↦ S p.1 p.2)
    {C : ℝ} (hC0 : 0 ≤ C) (hSb : ∀ y a, ‖S y a‖ ≤ C * ‖a‖) :
    Continuous fun z : unitInterval × (SphereComp (F × H) × Y) ↦
      fiberShearMap S (z.1 : ℝ) z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, q₀, y₀⟩
  by_cases hq₀ : q₀ = sphereInfty (F × H)
  · subst hq₀
    have hf1 : ContinuousAt
        (fun z : unitInterval × (SphereComp (F × H) × Y) ↦ (fiberShearMap S (z.1 : ℝ) z.2).1)
        (t₀, (sphereInfty (F × H), y₀)) := by
      have hf_val : (fiberShearMap S (t₀ : ℝ) (sphereInfty (F × H), y₀)).1 =
          sphereInfty (F × H) := congrArg Prod.fst (fiberShearMap_infty S (t₀ : ℝ) y₀)
      rw [ContinuousAt, hf_val, tendsto_subtype_rng, sphereInfty_val,
        show 𝓝 ((0 : F × H), (1 : ℝ)) = 𝓝 0 ×ˢ 𝓝 1 from nhds_prod_eq,
        Filter.tendsto_prod_iff']
      have h1m_tendsto : Filter.Tendsto
          (fun z : unitInterval × (SphereComp (F × H) × Y) ↦ 1 - (z.2.1.1).2)
          (nhds (t₀, (sphereInfty (F × H), y₀))) (nhds 0) := by
        have hc : Continuous (fun z : unitInterval × (SphereComp (F × H) × Y) ↦
            1 - (z.2.1.1).2) :=
          continuous_const.sub (continuous_snd.comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
        simpa [sphereInfty_val] using
          (hc.continuousAt (x := (t₀, (sphereInfty (F × H), y₀)))).tendsto
      constructor
      · rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
        intro ε hε
        have hK_pos : (0 : ℝ) < 2 * (1 + C) ^ 2 := by positivity
        have hδ : 0 < ε ^ 2 / (2 * (1 + C) ^ 2) := by positivity
        have hev := (Metric.tendsto_nhds.1 h1m_tendsto) (ε ^ 2 / (2 * (1 + C) ^ 2)) hδ
        filter_upwards [hev] with z hz
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        rw [Real.dist_eq, sub_zero] at hz
        have hle := (fiberShearMap_bounds hC0 hSb z.1 z.2.1 z.2.2).2.2
        have hlt_sq : ‖((fiberShearMap S (z.1 : ℝ) z.2).1.1).1‖ ^ 2 < ε ^ 2 := by
          calc ‖((fiberShearMap S (z.1 : ℝ) z.2).1.1).1‖ ^ 2
              ≤ 2 * (1 + C) ^ 2 * (1 - (z.2.1.1).2) := hle
            _ ≤ 2 * (1 + C) ^ 2 * |1 - (z.2.1.1).2| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hK_pos.le
            _ < 2 * (1 + C) ^ 2 * (ε ^ 2 / (2 * (1 + C) ^ 2)) :=
                mul_lt_mul_of_pos_left hz hK_pos
            _ = ε ^ 2 := mul_div_cancel₀ _ hK_pos.ne'
        nlinarith [norm_nonneg ((fiberShearMap S (z.1 : ℝ) z.2).1.1).1]
      · have hsub_zero : Filter.Tendsto
            (fun z : unitInterval × (SphereComp (F × H) × Y) ↦
              1 - ((fiberShearMap S (z.1 : ℝ) z.2).1.1).2)
            (nhds (t₀, (sphereInfty (F × H), y₀))) (nhds 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using h1m_tendsto.const_mul ((1 + C) ^ 2))
            (fun z ↦ (fiberShearMap_bounds hC0 hSb z.1 z.2.1 z.2.2).1)
            (fun z ↦ (fiberShearMap_bounds hC0 hSb z.1 z.2.1 z.2.2).2.1)
        have hrew := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_zero
        simpa using hrew
    exact ContinuousAt.prodMk hf1
      ((continuous_snd.comp continuous_snd).continuousAt.congr
        (Filter.Eventually.of_forall fun z ↦ (fiberShearMap_snd S (z.1 : ℝ) z.2).symm))
  · let U : Set (unitInterval × (SphereComp (F × H) × Y)) :=
      { z | z.2.1 ≠ sphereInfty (F × H) }
    have hU_open : IsOpen U :=
      isClosed_singleton.isOpen_compl.preimage (continuous_fst.comp continuous_snd)
    have hU_mem : (t₀, (q₀, y₀)) ∈ U := hq₀
    let g : ↥U → SphereComp (F × H) × Y := fun z ↦
      let v := stereoInv (F × H) z.1.2.1
      (stereoIncl (F × H) (v.1, v.2 + (z.1.1 : ℝ) • S z.1.2.2 v.1), z.1.2.2)
    have hg_cont : Continuous g := by
      have hdenom_ne : ∀ z : ↥U, 1 - (z.1.2.1.1).2 ≠ 0 := fun z h0 ↦ z.2 (by
        have h2 : (z.1.2.1.1).2 = 1 := by linarith
        have hnorm : ‖(z.1.2.1.1).1‖ ^ 2 = 0 := by nlinarith [z.1.2.1.2]
        have hfst : (z.1.2.1.1).1 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)
        apply Subtype.ext; rw [sphereInfty_val]; exact Prod.ext hfst h2)
      have hv_cont : Continuous (fun z : ↥U ↦ stereoInv (F × H) z.1.2.1) :=
        (continuous_const.div (continuous_const.sub (continuous_snd.comp
          (continuous_subtype_val.comp (continuous_fst.comp
            (continuous_snd.comp continuous_subtype_val))))) hdenom_ne).smul
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp
            (continuous_snd.comp continuous_subtype_val))))
      have ht_cont : Continuous (fun z : ↥U ↦ (z.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hy_cont : Continuous (fun z : ↥U ↦ z.1.2.2) :=
        continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
      have hS_comp : Continuous (fun z : ↥U ↦ S z.1.2.2 (stereoInv (F × H) z.1.2.1).1) :=
        hS_cont.comp (hy_cont.prodMk (continuous_fst.comp hv_cont))
      exact ((stereoIncl (F × H)).hom.continuous.comp
        ((continuous_fst.comp hv_cont).prodMk
          ((continuous_snd.comp hv_cont).add (ht_cont.smul hS_comp)))).prodMk hy_cont
    have hU_contOn : ContinuousOn
        (fun z : unitInterval × (SphereComp (F × H) × Y) ↦ fiberShearMap S (z.1 : ℝ) z.2) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg_cont.congr fun z ↦ ?_
      change _ = fiberShearMap S (z.1.1 : ℝ) z.1.2
      unfold fiberShearMap; split_ifs with h
      · exact (z.2 h).elim
      · rfl
    exact hU_contOn.continuousAt (hU_open.mem_nhds hU_mem)

private def fiberShearHomeo {F H Y : Type 0}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace Y] {S : Y → F → H} (hS_cont : Continuous fun p : Y × F ↦ S p.1 p.2)
    {C : ℝ} (hC0 : 0 ≤ C) (hSb : ∀ y a, ‖S y a‖ ≤ C * ‖a‖) (t : unitInterval) :
    (SphereComp (F × H) × Y) ≃ₜ (SphereComp (F × H) × Y) where
  toFun := fiberShearMap S (t : ℝ)
  invFun := fiberShearMap (fun y a ↦ -S y a) (t : ℝ)
  left_inv := fiberShearMap_neg_comp S (t : ℝ)
  right_inv p := by
    have h := fiberShearMap_neg_comp (fun y a ↦ -S y a) (t : ℝ) p
    simpa only [neg_neg] using h
  continuous_toFun :=
    (continuous_fiberShearMap hS_cont hC0 hSb).comp (continuous_const.prodMk continuous_id)
  continuous_invFun :=
    (continuous_fiberShearMap (S := fun y a ↦ -S y a) (continuous_neg.comp hS_cont) hC0
      (fun y a ↦ by simpa using hSb y a)).comp (continuous_const.prodMk continuous_id)

end ShearIsotopy

/-! ### Section 2: Single-Step Outer Thom–Gysin Isomorphism via Tietze Shear Extension -/

section OuterStep

private lemma exists_tietze_shear_extension {N h M s : ℕ} {d : Fin h → ℕ}
    (hs : 2 * s ≤ M + 1) {ε : ℝ} (hε : 0 < ε) :
    let B_E := Metric.closedBall (0 : VerAmb N M) 2
    let D : Set ↥B_E := { y | ε ≤ Metric.infDist y.1 (veroneseBaseSimplex N M s) ∧
      y.1 ∈ veroneseSimplex N M s }
    ∃ (S : ↥B_E → BaseFib h → RestHyp N d) (C : ℝ),
      0 ≤ C ∧
      (Continuous fun p : ↥B_E × BaseFib h ↦ S p.1 p.2) ∧
      (∀ y, S y 0 = 0) ∧
      (∀ y a, ‖S y a‖ ≤ C * ‖a‖) ∧
      (∀ y ∈ D, ∀ a, S y a = orderTwoShear d (simplexVertices N M s y.1) a) := by
  intro B_E D
  have hB_comp : CompactSpace ↥B_E := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
  have hD_cl : IsClosed D :=
    (isClosed_Ici.preimage ((Metric.continuous_infDist_pt _).comp continuous_subtype_val)).inter
      ((isClosed_veroneseSimplex N M s).preimage continuous_subtype_val)
  have hD_not_base : ∀ y ∈ D, y.1 ∉ veroneseBaseSimplex N M s := fun y hy hmem ↦ by
    have h0 : Metric.infDist y.1 (veroneseBaseSimplex N M s) = 0 :=
      Metric.infDist_zero_of_mem hmem
    linarith [hy.1]
  have hcoeff_ext : ∀ r : RestMonomIdx N d, ∃ g : C(↥B_E, ℂ),
      ∀ y ∈ D, g y = (canonicalOrderTwoPoly (d r.1.1) (simplexVertices N M s y.1)).coeff r.1.2.1 :=
    fun r ↦ by
      have hcontD : Continuous (fun y : ↥D ↦
          (canonicalOrderTwoPoly (d r.1.1) (simplexVertices N M s y.1.1)).coeff r.1.2.1) :=
        (continuousOn_coeff_canonicalOrderTwoPoly_simplexVertices hs (d r.1.1)
          r.1.2.1).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun y ↦ ⟨y.2.2, hD_not_base y.1 y.2⟩
      let fRe : C(↥D, ℝ) := ⟨fun y ↦
        ((canonicalOrderTwoPoly (d r.1.1) (simplexVertices N M s y.1.1)).coeff r.1.2.1).re,
        Complex.continuous_re.comp hcontD⟩
      let fIm : C(↥D, ℝ) := ⟨fun y ↦
        ((canonicalOrderTwoPoly (d r.1.1) (simplexVertices N M s y.1.1)).coeff r.1.2.1).im,
        Complex.continuous_im.comp hcontD⟩
      obtain ⟨gRe, hgRe⟩ := ContinuousMap.exists_restrict_eq hD_cl fRe
      obtain ⟨gIm, hgIm⟩ := ContinuousMap.exists_restrict_eq hD_cl fIm
      refine ⟨⟨fun y ↦ ⟨gRe y, gIm y⟩,
        Complex.continuous_ofReal.comp gRe.continuous |>.add
          ((Complex.continuous_ofReal.comp gIm.continuous).mul
            (continuous_const (y := Complex.I))) |>.congr fun y ↦ by
            apply Complex.ext <;> simp⟩, fun y hy ↦ ?_⟩
      apply Complex.ext
      · exact congrArg (fun f : C(↥D, ℝ) ↦ f ⟨y, hy⟩) hgRe
      · exact congrArg (fun f : C(↥D, ℝ) ↦ f ⟨y, hy⟩) hgIm
  choose c hc_eq using hcoeff_ext
  let S : ↥B_E → BaseFib h → RestHyp N d := fun y a r ↦ a r.1.1 * c r y
  have hS_cont : Continuous fun p : ↥B_E × BaseFib h ↦ S p.1 p.2 :=
    continuous_pi fun r ↦
      ((continuous_apply r.1.1).comp continuous_snd).mul
        ((c r).continuous.comp continuous_fst)
  let bndFun : ↥B_E → ℝ := fun y ↦ ∑ r : RestMonomIdx N d, ‖c r y‖
  have hbnd_cont : Continuous bndFun :=
    continuous_finsetSum _ fun r _ ↦ (c r).continuous.norm
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hbnd_cont.continuousOn
  let C : ℝ := max 0 C₀
  have hC0 : 0 ≤ C := le_max_left 0 C₀
  have hSb : ∀ y a, ‖S y a‖ ≤ C * ‖a‖ := fun y a ↦ by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg a))]
    intro r
    have hna : ‖a r.1.1‖ ≤ ‖a‖ := norm_le_pi_norm a r.1.1
    have hnc : ‖c r y‖ ≤ C := by
      have h1 : ‖c r y‖ ≤ bndFun y :=
        Finset.single_le_sum (f := fun r' : RestMonomIdx N d ↦ ‖c r' y‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)
      have h2 : bndFun y ≤ C₀ := by
        have hb := hC₀ y (Set.mem_univ y)
        rw [Real.norm_eq_abs] at hb
        exact (le_abs_self _).trans hb
      exact h1.trans (h2.trans (le_max_right 0 C₀))
    change ‖a r.1.1 * c r y‖ ≤ C * ‖a‖
    rw [norm_mul, mul_comm]
    exact mul_le_mul hnc hna (norm_nonneg _) hC0
  refine ⟨S, C, hC0, hS_cont, fun y ↦ by ext r; simp [S], hSb, fun y hy a ↦ ?_⟩
  ext r
  simp only [S, orderTwoShear_apply, hc_eq r y hy]

/-- Preimage of `prodClosedCompactify` along the zero section of `sphereTubeEmbedProd` when `Z_H`
is the zero-slice of `Z_V`. -/
lemma zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify {N h M : ℕ}
    {d : Fin h → ℕ} {Z_V : Set ((BaseFib h × RestHyp N d) × VerAmb N M)}
    {Z_H : Set (RestHyp N d × VerAmb N M)}
    (hslice : ∀ x y, ((0, x), y) ∈ Z_V ↔ (x, y) ∈ Z_H) :
    let K := TopCat.of ↥(Metric.closedBall (0 : VerAmb N M) 2)
    zeroSection (sphereTubeEmbedProd (BaseFib h) (RestHyp N d) K) ⁻¹'
        prodClosedCompactify (BaseFib h × RestHyp N d) (VerAmb N M) 2 Z_V =
      prodClosedCompactify (RestHyp N d) (VerAmb N M) 2 Z_H := by
  intro K
  ext ⟨p, y⟩
  rw [Set.mem_preimage, zeroSection_sphereTubeEmbedProd_apply]
  change (zeroSection (sphereTubeEmbed (BaseFib h) (RestHyp N d)) p,
      (y : ↥(Metric.closedBall (0 : VerAmb N M) 2))) ∈
    prodClosedCompactify (BaseFib h × RestHyp N d) (VerAmb N M) 2 Z_V ↔
    (p, (y : ↥(Metric.closedBall (0 : VerAmb N M) 2))) ∈
    prodClosedCompactify (RestHyp N d) (VerAmb N M) 2 Z_H
  rw [mem_prodClosedCompactify, mem_prodClosedCompactify]
  by_cases hp : p = sphereInfty (RestHyp N d)
  · subst hp
    rw [zeroSection_sphereTubeEmbed_infty]
    simp only [or_true]
  · obtain ⟨x, rfl⟩ : p ∈ Set.range (stereoIncl (RestHyp N d)) := by
      rw [range_stereoIncl]; exact hp
    rw [zeroSection_sphereTubeEmbed_stereoIncl]
    constructor
    · rintro (⟨v, hv, hmem⟩ | hinf)
      · have hv_eq : (0, x) = v := (isOpenEmbedding_stereoIncl _).injective hv
        exact Or.inl ⟨x, rfl, (hslice x y.1).1 (hv_eq ▸ hmem)⟩
      · exact (stereoIncl_ne_infty _ (0, x) hinf).elim
    · rintro (⟨x', hx', hmem⟩ | hinf)
      · have hx_eq : x = x' := (isOpenEmbedding_stereoIncl _).injective hx'
        exact Or.inl ⟨(0, x), rfl, (hslice x y.1).2 (hx_eq ▸ hmem)⟩
      · exact (stereoIncl_ne_infty _ x hinf).elim

/-- Zero-section preimage of the compactified Vassiliev stratum `vassilievLocusV`. -/
lemma zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus {N h M : ℕ}
    {d : Fin h → ℕ} (k : ℕ) :
    let K := TopCat.of ↥(Metric.closedBall (0 : VerAmb N M) 2)
    zeroSection (sphereTubeEmbedProd (BaseFib h) (RestHyp N d) K) ⁻¹'
        prodClosedCompactify (BaseFib h × RestHyp N d) (VerAmb N M) 2
          (vassilievLocusV N d M k) =
      prodClosedCompactify (RestHyp N d) (VerAmb N M) 2 (vassilievLocusH N d M k) :=
  zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify fun _ _ ↦ Iff.rfl

/-- Zero-section preimage of the compactified Vassiliev hull `vassilievHullV`. -/
lemma zeroSection_sphereTubeEmbedProd_preimage_vassilievHull {N h M : ℕ}
    {d : Fin h → ℕ} :
    let K := TopCat.of ↥(Metric.closedBall (0 : VerAmb N M) 2)
    zeroSection (sphereTubeEmbedProd (BaseFib h) (RestHyp N d) K) ⁻¹'
        prodClosedCompactify (BaseFib h × RestHyp N d) (VerAmb N M) 2
          (vassilievHullV N d M) =
      prodClosedCompactify (RestHyp N d) (VerAmb N M) 2 (vassilievHullH N d M) :=
  zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify fun _ _ ↦ Iff.rfl

/-- Preimage identity for `{∞} × K` along the zero section of `sphereTubeEmbedProd`. -/
lemma zeroSection_sphereTubeEmbedProd_preimage_infty_prod (F H : Type 0)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : TopCat.{0}) :
    zeroSection (sphereTubeEmbedProd F H K) ⁻¹'
        (({sphereInfty (F × H)} : Set (SphereComp (F × H))) ×ˢ (Set.univ : Set K)) =
      ({sphereInfty H} : Set (SphereComp H)) ×ˢ (Set.univ : Set K) := by
  ext ⟨p, k⟩
  rw [Set.mem_preimage, zeroSection_sphereTubeEmbedProd_apply]
  simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  exact Set.ext_iff.1 (zeroSection_sphereTubeEmbed_preimage_infty F H) p

private lemma preimage_vassilievBad_eps_subset {N h M k : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hs : 2 * (k + 1) ≤ M + 1) (hd : ∀ j, 2 * (k + 1) ≤ d j) (ε : ℝ) :
    let F := BaseFib h
    let H := RestHyp N d
    let B_E := Metric.closedBall (0 : VerAmb N M) 2
    let K := TopCat.of ↥B_E
    let S_bad : Set ↥B_E := { y | Metric.infDist y.1 (veroneseBaseSimplex N M (k + 1)) ≤ ε }
    zeroSection (sphereTubeEmbedProd F H K) ⁻¹'
      (prodClosedCompactify (F × H) (VerAmb N M) 2 (vassilievBadV N d M k) ∪
        (prodClosedCompactify (F × H) (VerAmb N M) 2 (vassilievLocusV N d M (k + 1)) ∩
          (Set.univ ×ˢ S_bad))) ⊆
      prodClosedCompactify H (VerAmb N M) 2 (vassilievBadH N d M k) ∪
        (prodClosedCompactify H (VerAmb N M) 2 (vassilievLocusH N d M (k + 1)) ∩
          (Set.univ ×ˢ S_bad)) := by
  intro F H B_E K S_bad
  rw [Set.preimage_union, Set.preimage_inter,
    zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify
      (mem_vassilievBadV_zero_iff hh hs hd),
    zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus (k + 1)]
  exact Set.union_subset_union Set.Subset.rfl
    (Set.inter_subset_inter_right _ fun ⟨_, _⟩ h ↦ Set.mem_prod.2 ⟨Set.mem_univ _, by
      rw [Set.mem_preimage, zeroSection_sphereTubeEmbedProd_apply] at h
      exact (Set.mem_prod.1 h).2⟩)

private lemma isIso_thomGysin_vassilievOuter_eps {N h M k : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hs : 2 * (k + 1) ≤ M + 1) (hd : ∀ j, 2 * (k + 1) ≤ d j)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    let F := BaseFib h
    let H := RestHyp N d
    let B_E := Metric.closedBall (0 : VerAmb N M) 2
    let K := TopCat.of ↥B_E
    let A_V := prodClosedCompactify (F × H) (VerAmb N M) 2 (vassilievLocusV N d M (k + 1))
    let A_H := prodClosedCompactify H (VerAmb N M) 2 (vassilievLocusH N d M (k + 1))
    let S_bad : Set ↥B_E := { y | Metric.infDist y.1 (veroneseBaseSimplex N M (k + 1)) ≤ ε }
    let B_V_ε := prodClosedCompactify (F × H) (VerAmb N M) 2 (vassilievBadV N d M k) ∪
      (A_V ∩ (Set.univ ×ˢ S_bad))
    let B_H_ε := prodClosedCompactify H (VerAmb N M) 2 (vassilievBadH N d M k) ∪
      (A_H ∩ (Set.univ ×ˢ S_bad))
    IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K)
      (isClosed_prodClosedCompactify
        ((isClosed_vassilievLocus N d M (k + 1)).preimage (continuous_splitVeroneseMap N d M)))
      (show IsClosed B_V_ε from
        (isClosed_prodClosedCompactify (isClosed_vassilievBadV N d M k)).union
          ((isClosed_prodClosedCompactify
            ((isClosed_vassilievLocus N d M (k + 1)).preimage
              (continuous_splitVeroneseMap N d M))).inter
            (isClosed_univ.prod (isClosed_Iic.preimage
              ((Metric.continuous_infDist_pt _).comp continuous_subtype_val)))))
      (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus (k + 1)).le
      (show zeroSection (sphereTubeEmbedProd F H K) ⁻¹' B_V_ε ⊆ B_H_ε from
        preimage_vassilievBad_eps_subset hh hs hd ε) m) := by
  intro F H B_E K A_V A_H S_bad B_V_ε B_H_ε
  have : CompactSpace ↥B_E := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
  have hAV_cl : IsClosed A_V :=
    isClosed_prodClosedCompactify
      ((isClosed_vassilievLocus N d M (k + 1)).preimage (continuous_splitVeroneseMap N d M))
  have hAH_cl : IsClosed A_H :=
    isClosed_prodClosedCompactify
      ((isClosed_vassilievLocus N d M (k + 1)).preimage (continuous_sliceVeroneseMap N d M))
  have hSbad_cl : IsClosed S_bad :=
    isClosed_Iic.preimage ((Metric.continuous_infDist_pt _).comp continuous_subtype_val)
  have hBV_cl : IsClosed B_V_ε :=
    (isClosed_prodClosedCompactify (isClosed_vassilievBadV N d M k)).union
      (hAV_cl.inter (isClosed_univ.prod hSbad_cl))
  have hBH_cl : IsClosed B_H_ε :=
    (isClosed_prodClosedCompactify
      ((isClosed_vassilievBadSlice N d M k).preimage (continuous_sliceVeroneseMap N d M))).union
      (hAH_cl.inter (isClosed_univ.prod hSbad_cl))
  have hBV_sub : B_V_ε ⊆ A_V :=
    Set.union_subset
      (fun p hp ↦ mem_prodClosedCompactify.2 ((mem_prodClosedCompactify.1 hp).elim
        (fun ⟨v, hv, hmem⟩ ↦
          Or.inl ⟨v, hv, vassilievBadV_subset_vassilievLocusV_succ hh hs hd hmem⟩)
        Or.inr))
      Set.inter_subset_left
  have hBH_sub : B_H_ε ⊆ A_H :=
    Set.union_subset
      (fun p hp ↦ mem_prodClosedCompactify.2 ((mem_prodClosedCompactify.1 hp).elim
        (fun ⟨x, hx, hmem⟩ ↦
          Or.inl ⟨x, hx, vassilievBadSlice_subset_vassilievLocus_succ hh hmem⟩)
        Or.inr))
      Set.inter_subset_left
  let D : Set ↥B_E := { y | ε ≤ Metric.infDist y.1 (veroneseBaseSimplex N M (k + 1)) ∧
    y.1 ∈ veroneseSimplex N M (k + 1) }
  obtain ⟨S, C, hC0, hS_cont, hS0, hSb, hS_eq⟩ := exists_tietze_shear_extension (d := d) hs hε
  let Ψ : unitInterval → (TopCat.of (SphereComp (F × H) × ↥B_E) ≃ₜ
      TopCat.of (SphereComp (F × H) × ↥B_E)) :=
    fiberShearHomeo hS_cont hC0 hSb
  have hΨ_cont : Continuous fun p : unitInterval × TopCat.of (SphereComp (F × H) × ↥B_E) ↦
      Ψ p.1 p.2 := continuous_fiberShearMap hS_cont hC0 hSb
  have hΨ_symm_cont : Continuous fun p : unitInterval × TopCat.of (SphereComp (F × H) × ↥B_E) ↦
      (Ψ p.1).symm p.2 :=
    continuous_fiberShearMap (S := fun y a ↦ -S y a) (continuous_neg.comp hS_cont) hC0
      (fun y a ↦ by simpa using hSb y a)
  have hΨ0 : ∀ z, Ψ 0 z = z := fun z ↦ fiberShearMap_zero S z
  have hΨ_zero : ∀ t z, Ψ t (zeroSection (sphereTubeBigProd F H K) z) =
      zeroSection (sphereTubeBigProd F H K) z := fun t z ↦ fiberShearMap_zeroSection hS0 t z
  let Φ₀ := sphereTubeBigProd F H K
  have hΦ₀ : IsOpenEmbedding Φ₀ := isOpenEmbedding_sphereTubeBigProd F H K
  let Φ₁ : TopCat.of (UnitBall F × TopCat.of (SphereComp H × K)) ⟶
      TopCat.of (SphereComp (F × H) × K) :=
    Φ₀ ≫ TopCat.ofHom ⟨Ψ 1, (Ψ 1).continuous⟩
  have hΦ₁ : IsOpenEmbedding Φ₁ := (Ψ 1).isOpenEmbedding.comp hΦ₀
  have hzero_eq : ∀ z, zeroSection Φ₁ z = zeroSection (sphereTubeEmbedProd F H K) z := fun z ↦ by
    rw [zeroSection_apply]; change Ψ 1 (Φ₀ (unitBallZero F, z)) = _
    rw [← zeroSection_apply, hΨ_zero 1 z, zeroSection_sphereTubeBigProd]
  have hAV0_emb : zeroSection (sphereTubeEmbedProd F H K) ⁻¹' A_V ⊆ A_H :=
    (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus (k + 1)).le
  have hBV0_emb : zeroSection (sphereTubeEmbedProd F H K) ⁻¹' B_V_ε ⊆ B_H_ε :=
    preimage_vassilievBad_eps_subset hh hs hd ε
  have hAV0_big : zeroSection Φ₀ ⁻¹' A_V ⊆ A_H := fun z hz ↦ by
    rw [Set.mem_preimage, zeroSection_sphereTubeBigProd] at hz; exact hAV0_emb hz
  have hBV0_big : zeroSection Φ₀ ⁻¹' B_V_ε ⊆ B_H_ε := fun z hz ↦ by
    rw [Set.mem_preimage, zeroSection_sphereTubeBigProd] at hz; exact hBV0_emb hz
  have hAV0_1 : zeroSection Φ₁ ⁻¹' A_V ⊆ A_H := fun z hz ↦ by
    rw [Set.mem_preimage, hzero_eq] at hz; exact hAV0_emb hz
  have hBV0_1 : zeroSection Φ₁ ⁻¹' B_V_ε ⊆ B_H_ε := fun z hz ↦ by
    rw [Set.mem_preimage, hzero_eq] at hz; exact hBV0_emb hz
  -- Rewrite target `thomGysin` via `sphereTubeBigProd` and isotopy `Ψ`.
  change IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K) hAV_cl hBV_cl
    hAV0_emb hBV0_emb m)
  rw [thomGysin_sphereTubeEmbedProd_eq_big F H K hAV_cl hBV_cl hAV0_emb hBV0_emb hAV0_big
      hBV0_big m,
    ← thomGysin_eq_of_isotopy hΦ₀ Ψ hΨ_cont hΨ_symm_cont hΨ0 hΨ_zero hAV_cl hBV_cl
      hAV0_big hBV0_big hAV0_1 hBV0_1 m]
  -- Define excision closed sets `C_H` and `C_V`.
  let S_fib : Set (SphereComp (F × H)) := { q | (q.1.1).2 = 0 }
  let C_H : Set (SphereComp H × ↥B_E) :=
    ({stereoIncl H 0, sphereInfty H} ×ˢ Set.univ) ∪ (Set.univ ×ˢ S_bad)
  let C_V : Set (SphereComp (F × H) × ↥B_E) :=
    (Ψ 1) '' ((S_fib ×ˢ Set.univ) ∪ (Set.univ ×ˢ S_bad))
  have hSfib_cl : IsClosed S_fib :=
    isClosed_eq (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)) continuous_const
  have hCH_cl : IsClosed C_H :=
    ((isClosed_singleton.union isClosed_singleton).prod isClosed_univ).union
      (isClosed_univ.prod hSbad_cl)
  have hCV_cl : IsClosed C_V :=
    (Ψ 1).isClosed_image.2 ((hSfib_cl.prod isClosed_univ).union (isClosed_univ.prod hSbad_cl))
  -- Check `(Set.range Φ₁)ᶜ ⊆ C_V`.
  have hrange_out : (Set.range Φ₁)ᶜ ⊆ C_V := by
    intro z hz
    refine ⟨(Ψ 1).symm z, ?_, (Ψ 1).apply_symm_apply z⟩
    left
    refine ⟨?_, trivial⟩
    have hnot : (Ψ 1).symm z ∉ Set.range Φ₀ := fun ⟨u, hu⟩ ↦ hz ⟨u, by
      change Ψ 1 (Φ₀ u) = z; rw [hu, (Ψ 1).apply_symm_apply]⟩
    have hnot_big : ((Ψ 1).symm z).1 ∉ Set.range (sphereTubeBig F H) := by
      rintro ⟨⟨w, p⟩, hwp⟩
      exact hnot ⟨(w, (p, ((Ψ 1).symm z).2)),
        (sphereTubeBigProd_apply F H K w p ((Ψ 1).symm z).2).trans (Prod.ext hwp rfl)⟩
    have hmem : ((Ψ 1).symm z).1 ∈ (Set.range (sphereTubeBig F H))ᶜ := hnot_big
    rw [compl_range_sphereTubeBig] at hmem
    exact hmem.1
  -- Check `A_H ∩ C_H ⊆ B_H_ε`.
  have hAH_exc : A_H ∩ C_H ⊆ B_H_ε := by
    rintro ⟨p, y⟩ ⟨hpA, hpC⟩
    rcases hpC with ⟨hp0, -⟩ | ⟨-, hy⟩
    · rcases hp0 with rfl | rfl
      · left
        rcases mem_prodClosedCompactify.1 hpA with ⟨x, hx, hmem⟩ | hinf
        · have hx0 : (0 : H) = x := (isOpenEmbedding_stereoIncl H).injective hx
          subst hx0
          exact mem_prodClosedCompactify.2 (Or.inl ⟨0, rfl, mem_vassilievBadSlice_iff.2 (Or.inr
            (mem_vassilievZeroH_iff.2 ⟨rfl, snd_mem_veroneseSimplex_of_mem_vassilievLocus
              (q := sliceVeroneseMap N d M (0, y.1)) hmem⟩))⟩)
        · exact (stereoIncl_ne_infty H 0 hinf).elim
      · left; exact mem_prodClosedCompactify.2 (Or.inr rfl)
    · exact Or.inr ⟨hpA, trivial, hy⟩
  -- Check `A_V ∩ C_V ⊆ B_V_ε`.
  have hAV_exc : A_V ∩ C_V ⊆ B_V_ε := by
    rintro z ⟨hzA, hzC⟩
    obtain ⟨⟨q, y⟩, hqy, rfl⟩ := hzC
    have hy_snd : (Ψ 1 (q, y)).2 = y := fiberShearMap_snd S 1 (q, y)
    by_cases hy : y ∈ S_bad
    · exact Or.inr ⟨hzA, trivial, by rw [hy_snd]; exact hy⟩
    · rcases hqy with ⟨hqfib, -⟩ | ⟨-, hy'⟩
      · left
        by_cases hqinf : q = sphereInfty (F × H)
        · subst hqinf
          rw [show Ψ 1 (sphereInfty (F × H), y) = (sphereInfty (F × H), y) from
            fiberShearMap_infty S 1 y]
          exact mem_prodClosedCompactify.2 (Or.inr rfl)
        · obtain ⟨⟨a, x⟩, rfl⟩ : q ∈ Set.range (stereoIncl (F × H)) := by
            rw [range_stereoIncl]; exact hqinf
          have hx0 : x = 0 := by
            have h1 : ((stereoIncl (F × H) (a, x)).1.1).2 = 0 := hqfib
            rw [stereoIncl_val_fst, Prod.smul_mk] at h1
            have hpos : (2 / (1 + ‖(a, x)‖ ^ 2) : ℝ) ≠ 0 := by positivity
            exact (smul_eq_zero.1 h1).resolve_left hpos
          subst hx0
          have hPsi : Ψ 1 (stereoIncl (F × H) (a, 0), y) =
              (stereoIncl (F × H) (a, S y a), y) := by
            change fiberShearMap S 1 (stereoIncl (F × H) (a, 0), y) = _
            rw [fiberShearMap_stereoIncl, one_smul, zero_add]
          rw [hPsi] at hzA ⊢
          rcases mem_prodClosedCompactify.1 hzA with ⟨v, hv, hmem⟩ | hinf
          · have hv_eq : (a, S y a) = v := (isOpenEmbedding_stereoIncl (F × H)).injective hv
            rw [← hv_eq] at hmem
            have hy_simp : y.1 ∈ veroneseSimplex N M (k + 1) :=
              snd_mem_veroneseSimplex_of_mem_vassilievLocus
                (q := splitVeroneseMap N d M ((a, S y a), y.1)) hmem
            have hy_gt : ε < Metric.infDist y.1 (veroneseBaseSimplex N M (k + 1)) :=
              lt_of_not_ge hy
            have hyD : y ∈ D := ⟨hy_gt.le, hy_simp⟩
            have hy_not_base : y.1 ∉ veroneseBaseSimplex N M (k + 1) := fun hb ↦ by
              linarith [Metric.infDist_zero_of_mem hb]
            exact mem_prodClosedCompactify.2 (Or.inl ⟨(a, S y a), rfl,
              mem_vassilievBadV_iff.2 (Or.inr
                ((mem_vassilievZeroV_iff_of_notMem_base hs hy_not_base).2
                  (mem_vassilievZeroRawV_iff.2 ⟨⟨hy_simp, hy_not_base⟩, hS_eq y hyD a⟩)))⟩)
          · exact (stereoIncl_ne_infty (F × H) (a, S y a) hinf).elim
      · exact (hy hy').elim
  have hPhi1_val : ∀ w p y, Φ₁ (w, (p, y)) = Ψ 1 (sphereTubeBig F H (w, p), y) := fun w p y ↦ by
    change Ψ 1 (Φ₀ (w, (p, y))) = _; rw [sphereTubeBigProd_apply]
  -- Exact preimage `Φ₁ ⁻¹' C_V = Set.univ ×ˢ C_H`.
  have hCV_pre : Φ₁ ⁻¹' C_V = Set.univ ×ˢ C_H := by
    ext ⟨w, p, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, C_V, C_H]
    rw [hPhi1_val, (Ψ 1).injective.mem_set_image]
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and]
    have hpre : sphereTubeBig F H (w, p) ∈ S_fib ↔
        p ∈ ({stereoIncl H 0, sphereInfty H} : Set _) := by
      have h := Set.ext_iff.1 (sphereTubeBig_preimage_fiberSphere F H) (w, p)
      simpa only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and] using h
    rw [hpre]
  -- Exact preimage `Φ₁ ⁻¹' (B_V_ε ∪ C_V) = Set.univ ×ˢ (B_H_ε ∪ C_H)`.
  have hBV_pre : Φ₁ ⁻¹' (B_V_ε ∪ C_V) = Set.univ ×ˢ (B_H_ε ∪ C_H) := by
    ext ⟨w, p, y⟩
    by_cases hC : (p, y) ∈ C_H
    · have hCV : Φ₁ (w, (p, y)) ∈ C_V := by
        have h := Set.ext_iff.1 hCV_pre (w, (p, y))
        exact h.2 ⟨trivial, hC⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, hCV, hC,
        or_true]
    · have hCV : Φ₁ (w, (p, y)) ∉ C_V := fun h ↦ hC (by
        have heq := Set.ext_iff.1 hCV_pre (w, (p, y))
        exact (heq.1 h).2)
      have hp_ne_inf : p ≠ sphereInfty H := fun hp ↦ hC (Or.inl ⟨Or.inr hp, trivial⟩)
      have hp_ne_0 : p ≠ stereoIncl H 0 := fun hp ↦ hC (Or.inl ⟨Or.inl hp, trivial⟩)
      have hy_not_bad : y ∉ S_bad := fun hy ↦ hC (Or.inr ⟨trivial, hy⟩)
      obtain ⟨x, rfl⟩ : p ∈ Set.range (stereoIncl H) := by rw [range_stereoIncl]; exact hp_ne_inf
      have hx_ne : x ≠ 0 := fun hx0 ↦ hp_ne_0 (hx0 ▸ rfl)
      obtain ⟨α, β, hβ_pos, hbig⟩ := sphereTubeBig_stereoIncl F H w x
      have hPhi1 : Φ₁ (w, (stereoIncl H x, y)) =
          (stereoIncl (F × H) (α • (w : F), β • x + S y (α • (w : F))), y) := by
        rw [hPhi1_val, hbig]
        change fiberShearMap S 1 (stereoIncl (F × H) (α • (w : F), β • x), y) = _
        rw [fiberShearMap_stereoIncl, one_smul]
      have hy_not_base : y.1 ∉ veroneseBaseSimplex N M (k + 1) := fun hb ↦
        hy_not_bad (by
          change Metric.infDist _ _ ≤ ε; rw [Metric.infDist_zero_of_mem hb]; exact hε.le)
      have hnotV : Φ₁ (w, (stereoIncl H x, y)) ∉ B_V_ε := by
        rintro (hbad | ⟨-, -, hy'⟩)
        · rw [hPhi1] at hbad
          rcases mem_prodClosedCompactify.1 hbad with ⟨v, hv, hmem⟩ | hinf
          · have hv_eq : (α • (w : F), β • x + S y (α • (w : F))) = v :=
              (isOpenEmbedding_stereoIncl (F × H)).injective hv
            rw [← hv_eq] at hmem
            rcases mem_vassilievBadV_iff.1 hmem with hmid | hzero
            · exact hy_not_base (mem_vassilievMid_iff.1 hmid).2
            · obtain ⟨hyU, hxeq⟩ := mem_vassilievZeroRawV_iff.1
                ((mem_vassilievZeroV_iff_of_notMem_base hs hy_not_base).1 hzero)
              dsimp only at hxeq
              have hyD : y ∈ D := ⟨(lt_of_not_ge hy_not_bad).le, hyU.1⟩
              rw [hS_eq y hyD (α • (w : F))] at hxeq
              have hβx0 : β • x = 0 := add_right_cancel (hxeq.trans (zero_add _).symm)
              exact hx_ne ((smul_eq_zero.1 hβx0).resolve_left hβ_pos.ne')
          · exact (stereoIncl_ne_infty (F × H) _ hinf).elim
        · exact hy_not_bad (by simpa [hPhi1] using hy')
      have hnotH : (stereoIncl H x, y) ∉ B_H_ε := by
        rintro (hbad | ⟨-, -, hy'⟩)
        · rcases mem_prodClosedCompactify.1 hbad with ⟨x', hx', hmem⟩ | hinf
          · have hx_eq : x = x' := (isOpenEmbedding_stereoIncl H).injective hx'
            rw [← hx_eq] at hmem
            rcases mem_vassilievBadSlice_iff.1 hmem with hmid | hzero
            · exact hy_not_base (mem_vassilievMid_iff.1 hmid).2
            · exact hx_ne (mem_vassilievZeroH_iff.1 hzero).1
          · exact (stereoIncl_ne_infty H x hinf).elim
        · exact hy_not_bad hy'
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
        hnotV, hCV, hnotH, hC, or_self]
  -- Exact preimage `Φ₁ ⁻¹' (A_V ∪ C_V) = Set.univ ×ˢ (A_H ∪ C_H)`.
  have hAV_pre : Φ₁ ⁻¹' (A_V ∪ C_V) = Set.univ ×ˢ (A_H ∪ C_H) := by
    ext ⟨w, p, y⟩
    by_cases hC : (p, y) ∈ C_H
    · have hCV : Φ₁ (w, (p, y)) ∈ C_V := (Set.ext_iff.1 hCV_pre (w, (p, y))).2 ⟨trivial, hC⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, hCV, hC,
        or_true]
    · have hCV : Φ₁ (w, (p, y)) ∉ C_V := fun h ↦ hC ((Set.ext_iff.1 hCV_pre (w, (p, y))).1 h).2
      have hp_ne_inf : p ≠ sphereInfty H := fun hp ↦ hC (Or.inl ⟨Or.inr hp, trivial⟩)
      have hy_not_bad : y ∉ S_bad := fun hy ↦ hC (Or.inr ⟨trivial, hy⟩)
      obtain ⟨x, rfl⟩ : p ∈ Set.range (stereoIncl H) := by rw [range_stereoIncl]; exact hp_ne_inf
      obtain ⟨α, β, hβ_pos, hbig⟩ := sphereTubeBig_stereoIncl F H w x
      have hPhi1 : Φ₁ (w, (stereoIncl H x, y)) =
          (stereoIncl (F × H) (α • (w : F), β • x + S y (α • (w : F))), y) := by
        rw [hPhi1_val, hbig]
        change fiberShearMap S 1 (stereoIncl (F × H) (α • (w : F), β • x), y) = _
        rw [fiberShearMap_stereoIncl, one_smul]
      have hy_not_base : y.1 ∉ veroneseBaseSimplex N M (k + 1) := fun hb ↦
        hy_not_bad (by
          change Metric.infDist _ _ ≤ ε; rw [Metric.infDist_zero_of_mem hb]; exact hε.le)
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
        hCV, hC, or_false]
      rw [hPhi1, mem_prodClosedCompactify, mem_prodClosedCompactify]
      have hiffV : ((∃ v, stereoIncl (F × H) (α • (w : F), β • x + S y (α • (w : F))) =
            stereoIncl (F × H) v ∧ (v, y.1) ∈ vassilievLocusV N d M (k + 1)) ∨
          stereoIncl (F × H) (α • (w : F), β • x + S y (α • (w : F))) = sphereInfty (F × H)) ↔
          ((α • (w : F), β • x + S y (α • (w : F))), y.1) ∈ vassilievLocusV N d M (k + 1) := by
        constructor
        · rintro (⟨v, hv, hmem⟩ | hinf)
          · exact (isOpenEmbedding_stereoIncl (F × H)).injective hv ▸ hmem
          · exact (stereoIncl_ne_infty (F × H) _ hinf).elim
        · intro hmem; exact Or.inl ⟨_, rfl, hmem⟩
      have hiffH : ((∃ x', stereoIncl H x = stereoIncl H x' ∧
            (x', y.1) ∈ vassilievLocusH N d M (k + 1)) ∨ stereoIncl H x = sphereInfty H) ↔
          (x, y.1) ∈ vassilievLocusH N d M (k + 1) := by
        constructor
        · rintro (⟨x', hx', hmem⟩ | hinf)
          · exact (isOpenEmbedding_stereoIncl H).injective hx' ▸ hmem
          · exact (stereoIncl_ne_infty H x hinf).elim
        · intro hmem; exact Or.inl ⟨x, rfl, hmem⟩
      rw [hiffV, hiffH]
      change (tupleOfSplit (α • (w : F), β • x + S y (α • (w : F))), y.1) ∈
          vassilievLocus N d M (k + 1) ↔
        (tupleOfSplit (0, x), y.1) ∈ vassilievLocus N d M (k + 1)
      by_cases hy_simp : y.1 ∈ veroneseSimplex N M (k + 1)
      · have hyU : y.1 ∈ veroneseSimplex N M (k + 1) \ veroneseBaseSimplex N M (k + 1) :=
          ⟨hy_simp, hy_not_base⟩
        have hyD : y ∈ D := ⟨(lt_of_not_ge hy_not_bad).le, hy_simp⟩
        rw [hS_eq y hyD (α • (w : F)),
          mem_vassilievLocus_iff_forall_simplexVertices hs hyU,
          mem_vassilievLocus_iff_forall_simplexVertices hs hyU]
        refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
        have hqb : q ≠ basePoint N := fun hEq ↦
          basePoint_notMem_simplexVertices hs hyU (hEq ▸ hq)
        have hds' : ∀ j, 2 * (simplexVertices N M (k + 1) y.1).card ≤ d j := fun j ↦ by
          rw [card_simplexVertices hs hyU]; exact hd j
        have hsh := isSingularAt_add_orderTwoShear_iff hds' (0 : F) (α • (w : F)) (β • x) hq hqb
        rw [zero_add] at hsh
        rw [hsh]
        have hsm : ((0 : F), β • x) = β • ((0 : F), x) := by
          apply Prod.ext <;> simp
        rw [hsm, isSingularAt_tupleOfSplit_smul_pos hβ_pos]
      · exact iff_of_false
          (fun h ↦ hy_simp (snd_mem_veroneseSimplex_of_mem_vassilievLocus
            (q := (tupleOfSplit (α • (w : F), β • x + S y (α • (w : F))), y.1)) h))
          (fun h ↦ hy_simp (snd_mem_veroneseSimplex_of_mem_vassilievLocus
            (q := (tupleOfSplit (0, x), y.1)) h))
  -- Combine product-tube Thom isomorphism with strong excision on both sides.
  have hCV0_1 : zeroSection Φ₁ ⁻¹' C_V ⊆ C_H := fun z hz ↦ by
    have h1 : (unitBallZero F, z) ∈ Φ₁ ⁻¹' C_V := by
      rw [Set.mem_preimage, ← zeroSection_apply]; exact hz
    rw [hCV_pre] at h1; exact h1.2
  have hAUC0 : zeroSection Φ₁ ⁻¹' (A_V ∪ C_V) ⊆ A_H ∪ C_H := by
    rw [Set.preimage_union]; exact Set.union_subset_union hAV0_1 hCV0_1
  have hBUC0 : zeroSection Φ₁ ⁻¹' (B_V_ε ∪ C_V) ⊆ B_H_ε ∪ C_H := by
    rw [Set.preimage_union]; exact Set.union_subset_union hBV0_1 hCV0_1
  have hprod_iso : IsIso (thomGysin hΦ₁ (hAV_cl.union hCV_cl) (hBV_cl.union hCV_cl)
      hAUC0 hBUC0 m) :=
    isIso_thomGysin_of_product hΦ₁ (hAV_cl.union hCV_cl) (hBV_cl.union hCV_cl)
      hAV_pre hBV_pre (hrange_out.trans Set.subset_union_right)
      (hrange_out.trans Set.subset_union_right) hAUC0 hBUC0 m
  have hexc_H : IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp H × K))
      (A := A_H) (B := B_H_ε) (A' := A_H ∪ C_H) (B' := B_H_ε ∪ C_H)
      Set.subset_union_left Set.subset_union_left m) :=
    isIso_nbhdCohomologyMap_excision hAH_cl hBH_cl hCH_cl hBH_sub hAH_exc m
  have hexc_V : IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp (F × H) × K))
      (A := A_V) (B := B_V_ε) (A' := A_V ∪ C_V) (B' := B_V_ε ∪ C_V)
      Set.subset_union_left Set.subset_union_left (Module.finrank ℝ F + m)) :=
    isIso_nbhdCohomologyMap_excision hAV_cl hBV_cl hCV_cl hBV_sub hAV_exc (Module.finrank ℝ F + m)
  have hcomm := thomGysin_res hΦ₁ (hAV_cl.union hCV_cl) (hBV_cl.union hCV_cl) hAV_cl hBV_cl
    Set.subset_union_left Set.subset_union_left hAUC0 hBUC0 hAV0_1 hBV0_1
    Set.subset_union_left Set.subset_union_left m
  have hcomp_iso : IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp H × K))
      (A := A_H) (B := B_H_ε) (A' := A_H ∪ C_H) (B' := B_H_ε ∪ C_H)
      Set.subset_union_left Set.subset_union_left m ≫
      thomGysin hΦ₁ hAV_cl hBV_cl hAV0_1 hBV0_1 m) := by
    rw [hcomm]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hprod_iso hexc_V
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hexc_H hcomp_iso

/-- **Outer-stratum Thom–Gysin isomorphism**: for `1 ≤ h`, `2 * (k + 1) ≤ M + 1`, and
`∀ j, 2 * (k + 1) ≤ d j`, `thomGysin` on the outer Vassiliev pair
`(vassilievLocus (k + 1), vassilievBad k)` is an isomorphism in EVERY degree `m : ℕ`. -/
theorem isIso_thomGysin_vassilievOuter {N h M k : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hs : 2 * (k + 1) ≤ M + 1) (hd : ∀ j, 2 * (k + 1) ≤ d j) (m : ℕ) :
    let F := BaseFib h
    let H := RestHyp N d
    let K := TopCat.of ↥(Metric.closedBall (0 : VerAmb N M) 2)
    IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K)
      (isClosed_prodClosedCompactify
        ((isClosed_vassilievLocus N d M (k + 1)).preimage (continuous_splitVeroneseMap N d M)))
      (isClosed_prodClosedCompactify (isClosed_vassilievBadV N d M k))
      (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus (k + 1)).le
      (zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify
        (mem_vassilievBadV_zero_iff hh hs hd)).le m) := by
  intro F H K
  have : CompactSpace ↥(Metric.closedBall (0 : VerAmb N M) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
  let A_V := prodClosedCompactify (F × H) (VerAmb N M) 2 (vassilievLocusV N d M (k + 1))
  let A_H := prodClosedCompactify H (VerAmb N M) 2 (vassilievLocusH N d M (k + 1))
  let B_V_lim := prodClosedCompactify (F × H) (VerAmb N M) 2 (vassilievBadV N d M k)
  let B_H_lim := prodClosedCompactify H (VerAmb N M) 2 (vassilievBadH N d M k)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_anti : Antitone ε := fun a b hab ↦ by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  let S_bad : ℕ → Set ↥(Metric.closedBall (0 : VerAmb N M) 2) := fun n ↦
    { y | Metric.infDist y.1 (veroneseBaseSimplex N M (k + 1)) ≤ ε n }
  let B_V : ℕ → Set (TopCat.of (SphereComp (F × H) × K)) := fun n ↦
    B_V_lim ∪ (A_V ∩ (Set.univ ×ˢ S_bad n))
  let B_H : ℕ → Set (TopCat.of (SphereComp H × K)) := fun n ↦
    B_H_lim ∪ (A_H ∩ (Set.univ ×ˢ S_bad n))
  have hAV_cl : IsClosed A_V :=
    isClosed_prodClosedCompactify
      ((isClosed_vassilievLocus N d M (k + 1)).preimage (continuous_splitVeroneseMap N d M))
  have hAH_cl : IsClosed A_H :=
    isClosed_prodClosedCompactify
      ((isClosed_vassilievLocus N d M (k + 1)).preimage (continuous_sliceVeroneseMap N d M))
  have hSbad_cl : ∀ n, IsClosed (S_bad n) := fun n ↦
    isClosed_Iic.preimage ((Metric.continuous_infDist_pt _).comp continuous_subtype_val)
  have hBV_cl : ∀ n, IsClosed (B_V n) := fun n ↦
    (isClosed_prodClosedCompactify (isClosed_vassilievBadV N d M k)).union
      (hAV_cl.inter (isClosed_univ.prod (hSbad_cl n)))
  have hBH_cl : ∀ n, IsClosed (B_H n) := fun n ↦
    (isClosed_prodClosedCompactify
      ((isClosed_vassilievBadSlice N d M k).preimage (continuous_sliceVeroneseMap N d M))).union
      (hAH_cl.inter (isClosed_univ.prod (hSbad_cl n)))
  have hBV_anti : Antitone B_V := fun a b hab ↦
    Set.union_subset_union Set.Subset.rfl (Set.inter_subset_inter_right _
      (Set.prod_mono Set.Subset.rfl fun y hy ↦ hy.trans (hε_anti hab)))
  have hBH_anti : Antitone B_H := fun a b hab ↦
    Set.union_subset_union Set.Subset.rfl (Set.inter_subset_inter_right _
      (Set.prod_mono Set.Subset.rfl fun y hy ↦ hy.trans (hε_anti hab)))
  have hbase_cl := isClosed_veroneseBaseSimplex N M (k + 1)
  have hbase_ne := veroneseBaseSimplex_nonempty (N := N) (M := M) (Nat.succ_pos k)
  have hmem_base : ∀ y : VerAmb N M,
      (∀ n : ℕ, Metric.infDist y (veroneseBaseSimplex N M (k + 1)) ≤ ε n) →
      y ∈ veroneseBaseSimplex N M (k + 1) := fun y hle ↦ by
    refine (hbase_cl.mem_iff_infDist_zero hbase_ne).2 (le_antisymm ?_ Metric.infDist_nonneg)
    by_contra hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_not_ge hpos)
    linarith [hle n]
  have hBV_inter : (⋂ n, B_V n) = B_V_lim := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.subset_iInter fun n ↦ Set.subset_union_left)
    by_contra hnot
    have hzA : z ∈ A_V := ((Set.mem_iInter.1 hz 0).resolve_left hnot).1
    have hyb := hmem_base z.2.1 fun n ↦ ((Set.mem_iInter.1 hz n).resolve_left hnot).2.2
    rcases mem_prodClosedCompactify.1 hzA with ⟨v, hv, hmem⟩ | hinf
    · exact hnot (mem_prodClosedCompactify.2 (Or.inl ⟨v, hv,
        mem_vassilievBadV_iff.2 (Or.inl (mem_vassilievMid_iff.2 ⟨hmem, hyb⟩))⟩))
    · exact hnot (mem_prodClosedCompactify.2 (Or.inr hinf))
  have hBH_inter : (⋂ n, B_H n) = B_H_lim := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.subset_iInter fun n ↦ Set.subset_union_left)
    by_contra hnot
    have hzA : z ∈ A_H := ((Set.mem_iInter.1 hz 0).resolve_left hnot).1
    have hyb := hmem_base z.2.1 fun n ↦ ((Set.mem_iInter.1 hz n).resolve_left hnot).2.2
    rcases mem_prodClosedCompactify.1 hzA with ⟨x, hx, hmem⟩ | hinf
    · exact hnot (mem_prodClosedCompactify.2 (Or.inl ⟨x, hx,
        mem_vassilievBadSlice_iff.2 (Or.inl (mem_vassilievMid_iff.2 ⟨hmem, hyb⟩))⟩))
    · exact hnot (mem_prodClosedCompactify.2 (Or.inr hinf))
  exact isIso_thomGysin_of_iInter_antitone (isOpenEmbedding_sphereTubeEmbedProd F H K)
    hAV_cl
    (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus (k + 1)).le
    hBV_cl hBV_anti hBH_cl hBH_anti
    (fun n ↦ preimage_vassilievBad_eps_subset hh hs hd (ε n))
    (isClosed_prodClosedCompactify (isClosed_vassilievBadV N d M k))
    hBV_inter hBH_inter
    (zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify
      (mem_vassilievBadV_zero_iff hh hs hd)).le
    m (fun n ↦ isIso_thomGysin_vassilievOuter_eps hh hs hd (hε_pos n) m)

end OuterStep

/-! ### Section 3: Filtration Induction, Vietoris–Begle Descent, and Nori–Green Connectivity -/

section ResolutionAndMain

/-- **Vassiliev resolution Thom–Gysin connectivity**: for `1 ≤ h < N`, `2 * (N - h) + 2 ≤ R`,
`2 * R ≤ M + 1`, `∀ j, 2 * (dim_ℝ (VerAmb N M) + 2) ≤ d j`, and
`2 * N * R + R + 2 * (N - h) + 2 ≤ dim_H`, `thomGysin` on `(vassilievHull, {∞} × B_E)` is an
isomorphism in every degree `m ∈ [dim_H - 2(N - h), dim_H - 2]` and an epimorphism at
`dim_H - 2(N - h) - 1`. -/
theorem epi_and_isIso_thomGysin_vassilievHull {N h M R : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h < N)
    (hR : 2 * (N - h) + 2 ≤ R) (hM : 2 * R ≤ M + 1)
    (hd : ∀ j, 2 * (Module.finrank ℝ (VerAmb N M) + 2) ≤ d j)
    (hdim : 2 * N * R + R + 2 * (N - h) + 2 ≤ Module.finrank ℝ (RestHyp N d)) :
    let F := BaseFib h
    let H := RestHyp N d
    let K_sp := TopCat.of ↥(Metric.closedBall (0 : VerAmb N M) 2)
    let dimH := Module.finrank ℝ H
    let K := 2 * (N - h)
    let hA_cl := isClosed_prodClosedCompactify
      ((isClosed_vassilievHull N d M).preimage (continuous_splitVeroneseMap N d M))
    let hB_cl : IsClosed (({sphereInfty (F × H)} : Set _) ×ˢ (Set.univ : Set K_sp)) :=
      isClosed_singleton.prod isClosed_univ
    let hA₀ := (zeroSection_sphereTubeEmbedProd_preimage_vassilievHull (N := N) (M := M)
      (d := d)).le
    let hB₀ := (zeroSection_sphereTubeEmbedProd_preimage_infty_prod F H K_sp).le
    (∀ m, dimH - K ≤ m → m ≤ dimH - 2 →
      IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp) hA_cl hB_cl hA₀ hB₀ m)) ∧
    Epi (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp) hA_cl hB_cl hA₀ hB₀
      (dimH - K - 1)) := by
  intro F H K_sp dimH K hA_cl hB_cl hA₀ hB₀
  have : CompactSpace ↥(Metric.closedBall (0 : VerAmb N M) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
  have hK2 : 2 ≤ K := by dsimp only [K]; omega
  have hR4 : 4 ≤ R := by omega
  have hdim_tail : 2 * (N - h) + 4 ≤ dimH := by
    have hNR : 2 ≤ 2 * N * R + R := by nlinarith
    dsimp only [dimH, H] at *; omega
  have hd_R : ∀ j, 2 * R ≤ d j := fun j ↦ by
    have h1 := le_finrank_VerAmb (N := N) (M := M) (by omega)
    have h2 : M + 1 ≤ (M + 1) ^ 2 := Nat.le_self_pow (by decide) (M + 1)
    have h3 := hd j
    omega
  let m₀ := dimH - K
  let M_max := dimH - 2
  have hm₀ : 1 ≤ m₀ := by dsimp only [m₀, dimH, K, H] at *; omega
  have hmM : m₀ ≤ M_max := by dsimp only [m₀, M_max, dimH, K, H] at *; omega
  let infV : Set (TopCat.of (SphereComp (F × H) × K_sp)) := {sphereInfty (F × H)} ×ˢ Set.univ
  let infH : Set (TopCat.of (SphereComp H × K_sp)) := {sphereInfty H} ×ˢ Set.univ
  have hsub_infV : ∀ Z : Set ((F × H) × VerAmb N M),
      infV ⊆ prodClosedCompactify (F × H) (VerAmb N M) 2 Z :=
    fun _ ⟨_, _⟩ h ↦ mem_prodClosedCompactify.2 (Or.inr h.1)
  have hsub_infH : ∀ Z : Set (H × VerAmb N M),
      infH ⊆ prodClosedCompactify H (VerAmb N M) 2 Z :=
    fun _ ⟨_, _⟩ h ↦ mem_prodClosedCompactify.2 (Or.inr h.1)
  have hmono_cc : ∀ {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {Z₁ Z₂ : Set (E × VerAmb N M)}, Z₁ ⊆ Z₂ →
      prodClosedCompactify E (VerAmb N M) 2 Z₁ ⊆ prodClosedCompactify E (VerAmb N M) 2 Z₂ :=
    fun h _ hp ↦ mem_prodClosedCompactify.2
      ((mem_prodClosedCompactify.1 hp).elim (fun ⟨v, hv, hm⟩ ↦ Or.inl ⟨v, hv, h hm⟩) Or.inr)
  -- Induction on `k ≤ R`.
  have hind : ∀ k ≤ R,
      (∀ m, m₀ ≤ m → m ≤ M_max →
        IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp)
          (isClosed_prodClosedCompactify
            ((isClosed_vassilievLocus N d M k).preimage (continuous_splitVeroneseMap N d M)))
          hB_cl (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus k).le hB₀ m)) ∧
      Epi (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp)
        (isClosed_prodClosedCompactify
          ((isClosed_vassilievLocus N d M k).preimage (continuous_splitVeroneseMap N d M)))
        hB_cl (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus k).le hB₀ (m₀ - 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0V : prodClosedCompactify (F × H) (VerAmb N M) 2
          (splitVeroneseMap N d M ⁻¹' vassilievLocus N d M 0) = infV := by
        have h0 : splitVeroneseMap N d M ⁻¹' vassilievLocus N d M 0 = ∅ := by
          rw [vassilievLocus_zero, Set.preimage_empty]
        ext ⟨q, y⟩; simp [mem_prodClosedCompactify, h0, infV]
      have h0H : prodClosedCompactify H (VerAmb N M) 2 (vassilievLocusH N d M 0) = infH := by
        have h0 : vassilievLocusH N d M 0 = ∅ := by
          change sliceVeroneseMap N d M ⁻¹' vassilievLocus N d M 0 = ∅
          rw [vassilievLocus_zero, Set.preimage_empty]
        ext ⟨q, y⟩; simp [mem_prodClosedCompactify, h0, infH]
      have hall : ∀ m, IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp)
          (isClosed_prodClosedCompactify
            ((isClosed_vassilievLocus N d M 0).preimage (continuous_splitVeroneseMap N d M)))
          hB_cl (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus 0).le hB₀ m) :=
        fun m ↦ by
          refine isZero_isIso_hom ?_ ?_ _
          · rw [h0H]; exact isZero_nbhdCohomology_self _ _ _
          · rw [h0V]; exact isZero_nbhdCohomology_self _ _ _
      exact ⟨fun m _ _ ↦ hall m, @IsIso.epi_of_iso _ _ _ _ _ (hall (m₀ - 1))⟩
    | succ k ih =>
      intro hkR
      have hk : k < R := by omega
      have hs_le : 2 * (k + 1) ≤ M + 1 := by omega
      have hds : ∀ j, 2 * (k + 1) ≤ d j := fun j ↦ by have := hd_R j; omega
      have hdim_k : 2 * N * (k + 1) + k + 2 * (N - h) + 3 ≤ dimH := by
        have hmul : 2 * N * (k + 1) ≤ 2 * N * R := Nat.mul_le_mul_left (2 * N) (by omega)
        dsimp only [dimH, H] at *; omega
      obtain ⟨hLk_iso, hLk_epi⟩ := ih (Nat.le_of_lt hk)
      -- Step 1: `(vassilievBad k, vassilievLocus k, inf)` → `(vassilievBad k, inf)`.
      have hBad_iso : ∀ m, m₀ - 1 ≤ m → m ≤ M_max + 1 →
          IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp)
            (isClosed_prodClosedCompactify (isClosed_vassilievBadV N d M k))
            (isClosed_prodClosedCompactify
              ((isClosed_vassilievLocus N d M k).preimage (continuous_splitVeroneseMap N d M)))
            (zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify
              (mem_vassilievBadV_zero_iff hh hs_le hds)).le
            (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus k).le m) :=
        fun m hlo hhi ↦ by
          dsimp only [m₀, M_max, dimH, K, H] at hlo hhi
          exact isZero_isIso_hom
            (isZero_nbhdCohomology_vassilievBadH hh hN hs_le hds hdim_k (by omega) (by omega))
            (isZero_nbhdCohomology_vassilievBadV hh hN hs_le hds hdim_k (by omega) (by omega)) _
      obtain ⟨hBadInf_iso, hBadInf_epi⟩ :=
        epi_and_isIso_thomGysin_total_of_outer_inner_range
          (isOpenEmbedding_sphereTubeEmbedProd F H K_sp)
          (isClosed_prodClosedCompactify (isClosed_vassilievBadV N d M k))
          (isClosed_prodClosedCompactify
            ((isClosed_vassilievLocus N d M k).preimage (continuous_splitVeroneseMap N d M)))
          hB_cl
          (hmono_cc (vassilievLocusV_subset_vassilievBadV N d M k)) (hsub_infV _)
          (hmono_cc (Set.preimage_mono (vassilievLocus_subset_vassilievBadSlice N d M k)))
          (hsub_infH _)
          (zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify
            (mem_vassilievBadV_zero_iff hh hs_le hds)).le
          (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus k).le hB₀
          hm₀ hmM
          (fun m h1 h2 ↦ hBad_iso m (by omega) h2)
          (@IsIso.epi_of_iso _ _ _ _ _ (hBad_iso (m₀ - 1) le_rfl (by omega)))
          hLk_iso hLk_epi
      -- Step 2: `(vassilievLocus (k + 1), vassilievBad k, inf)` → `(vassilievLocus (k + 1), inf)`.
      exact epi_and_isIso_thomGysin_total_of_outer_inner_range
        (isOpenEmbedding_sphereTubeEmbedProd F H K_sp)
        (isClosed_prodClosedCompactify
          ((isClosed_vassilievLocus N d M (k + 1)).preimage (continuous_splitVeroneseMap N d M)))
        (isClosed_prodClosedCompactify (isClosed_vassilievBadV N d M k)) hB_cl
        (hmono_cc (vassilievBadV_subset_vassilievLocusV_succ hh hs_le hds)) (hsub_infV _)
        (hmono_cc (Set.preimage_mono (vassilievBadSlice_subset_vassilievLocus_succ hh)))
        (hsub_infH _)
        (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus (k + 1)).le
        (zeroSection_sphereTubeEmbedProd_preimage_prodClosedCompactify
          (mem_vassilievBadV_zero_iff hh hs_le hds)).le hB₀
        hm₀ hmM
        (fun m _ _ ↦ isIso_thomGysin_vassilievOuter hh hs_le hds m)
        (@IsIso.epi_of_iso _ _ _ _ _ (isIso_thomGysin_vassilievOuter hh hs_le hds (m₀ - 1)))
        hBadInf_iso hBadInf_epi
  -- Tail step: `(vassilievHull, vassilievLocus R, inf)` → `(vassilievHull, inf)`.
  obtain ⟨hLR_iso, hLR_epi⟩ := hind R le_rfl
  have hTail_iso : ∀ m, m₀ - 1 ≤ m → m ≤ M_max + 1 →
      IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp)
        hA_cl (isClosed_prodClosedCompactify
          ((isClosed_vassilievLocus N d M R).preimage (continuous_splitVeroneseMap N d M)))
        hA₀ (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus R).le m) :=
    fun m hlo hhi ↦ by
      dsimp only [m₀, M_max, dimH, K, H] at hlo hhi
      exact isZero_isIso_hom
        (isZero_nbhdCohomology_vassilievTailH hh hN hR hd hdim_tail (by omega) (by omega))
        (isZero_nbhdCohomology_vassilievTailV hh hN hR hd hdim_tail (by omega) (by omega)) _
  exact epi_and_isIso_thomGysin_total_of_outer_inner_range
    (isOpenEmbedding_sphereTubeEmbedProd F H K_sp)
    hA_cl (isClosed_prodClosedCompactify
      ((isClosed_vassilievLocus N d M R).preimage (continuous_splitVeroneseMap N d M)))
    hB_cl
    (hmono_cc (Set.preimage_mono (vassilievLocus_subset_vassilievHull N d M R))) (hsub_infV _)
    (hmono_cc (Set.preimage_mono (vassilievLocus_subset_vassilievHull N d M R))) (hsub_infH _)
    hA₀ (zeroSection_sphereTubeEmbedProd_preimage_vassilievLocus R).le hB₀
    hm₀ hmM
    (fun m h1 h2 ↦ hTail_iso m (by omega) h2)
    (@IsIso.epi_of_iso _ _ _ _ _ (hTail_iso (m₀ - 1) le_rfl (by omega)))
    hLR_iso hLR_epi

/-- **Vietoris–Begle descent onto the singular locus**: for `1 ≤ h < N`,
`∀ j, 2 * (dim_ℝ (VerAmb N (vassilievVerDeg N h)) + 2) ≤ d j`, and
`2 * N * vassilievRank N h + vassilievRank N h + 2 * (N - h) + 2 ≤ dim_H`, `thomGysin` on
`(closedCompactify (tupleSplitHomeo N d '' smoothCompleteIntersectionLocus N d)ᶜ, {∞})` is an
isomorphism in every degree `m ∈ [dim_H - 2(N - h), dim_H - 2]` and an epimorphism at
`dim_H - 2(N - h) - 1`. -/
theorem epi_and_isIso_thomGysin_singLocusV {N h : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h < N)
    (hd : ∀ j, 2 * (Module.finrank ℝ (VerAmb N (vassilievVerDeg N h)) + 2) ≤ d j)
    (hdim : 2 * N * vassilievRank N h + vassilievRank N h + 2 * (N - h) + 2 ≤
      Module.finrank ℝ (RestHyp N d)) :
    let F := BaseFib h
    let H := RestHyp N d
    let S := tupleSplitHomeo N d '' smoothCompleteIntersectionLocus N d
    have hS : IsOpen S := (tupleSplitHomeo N d).isOpenMap _
      (isOpen_smoothCompleteIntersectionLocus (le_of_lt hN)
        (fun j ↦ by have := hd j; omega))
    let dimH := Module.finrank ℝ H
    let K := 2 * (N - h)
    (∀ m, dimH - K ≤ m → m ≤ dimH - 2 →
      IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbed F H)
        (isClosed_closedCompactify (F × H) hS.isClosed_compl) isClosed_singleton
        (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
        (zeroSection_sphereTubeEmbed_preimage_infty F H).le m)) ∧
    Epi (thomGysin (isOpenEmbedding_sphereTubeEmbed F H)
      (isClosed_closedCompactify (F × H) hS.isClosed_compl) isClosed_singleton
      (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
      (zeroSection_sphereTubeEmbed_preimage_infty F H).le (dimH - K - 1)) := by
  intro F H S hS dimH K
  let M := vassilievVerDeg N h
  let R := vassilievRank N h
  let B_E : Set (VerAmb N M) := Metric.closedBall (0 : VerAmb N M) 2
  let K_sp := TopCat.of ↥B_E
  have hB_comp : IsCompact B_E := isCompact_closedBall 0 2
  have hB_conv : Convex ℝ B_E := convex_closedBall 0 2
  have : CompactSpace ↥B_E := isCompact_iff_compactSpace.1 hB_comp
  have hd1 : ∀ j, 1 ≤ d j := fun j ↦ by have := hd j; omega
  have hSc_eq : Sᶜ = singLocusV N d := by
    ext v
    rw [Set.mem_compl_iff, mem_singLocusV_iff]
    constructor
    · intro hnot hmem
      exact hnot ⟨tupleOfSplit v, hmem, tupleSplitHomeo_tupleOfSplit v⟩
    · rintro hnot ⟨F', hF', hEq⟩
      have h1 : tupleOfSplit v = F' := by rw [← hEq, tupleOfSplit_tupleSplitHomeo]
      exact hnot (h1.symm ▸ hF')
  have hSlicec_eq : (sliceSet S)ᶜ = singLocusH N d := by
    ext x
    rw [Set.mem_compl_iff, mem_singLocusH_iff, sliceSet_image_tupleSplitHomeo]
    rfl
  let A_V := prodClosedCompactify (F × H) (VerAmb N M) 2 (vassilievHullV N d M)
  let B_V : Set (SphereComp (F × H) × ↥B_E) := {sphereInfty (F × H)} ×ˢ Set.univ
  let C_V := closedCompactify (F × H) Sᶜ
  let D_V : Set (SphereComp (F × H)) := {sphereInfty (F × H)}
  let A_H := prodClosedCompactify H (VerAmb N M) 2 (vassilievHullH N d M)
  let B_H : Set (SphereComp H × ↥B_E) := {sphereInfty H} ×ˢ Set.univ
  let C_H := closedCompactify H (sliceSet S)ᶜ
  let D_H : Set (SphereComp H) := {sphereInfty H}
  have hsubAV : A_V ⊆ Prod.fst ⁻¹' C_V := by
    rintro ⟨q, y⟩ h
    rcases mem_prodClosedCompactify.1 h with ⟨v, hv, hmem⟩ | hinf
    · exact (mem_closedCompactify (F × H)).2 (Or.inl ⟨v,
        hSc_eq.symm ▸ mem_singLocusV_iff.2
          (fst_notMem_smoothCompleteIntersectionLocus_of_mem_vassilievHull
            (q := splitVeroneseMap N d M (v, y)) (le_of_lt hN) hd1 hmem), hv.symm⟩)
    · exact (mem_closedCompactify (F × H)).2 (Or.inr hinf)
  have hsubAH : A_H ⊆ Prod.fst ⁻¹' C_H := by
    rintro ⟨q, y⟩ h
    rcases mem_prodClosedCompactify.1 h with ⟨x, hx, hmem⟩ | hinf
    · exact (mem_closedCompactify H).2 (Or.inl ⟨x,
        hSlicec_eq.symm ▸ mem_singLocusH_iff.2
          (fst_notMem_smoothCompleteIntersectionLocus_of_mem_vassilievHull
            (q := sliceVeroneseMap N d M (x, y)) (le_of_lt hN) hd1 hmem), hx.symm⟩)
    · exact (mem_closedCompactify H).2 (Or.inr hinf)
  have hfib_univ : ({ k : ↥B_E | True }).Nonempty ∧
      Convex ℝ (Subtype.val '' { k : ↥B_E | True }) := by
    refine ⟨⟨⟨0, mem_closedBall_zero_iff.2 (by norm_num)⟩, trivial⟩, ?_⟩
    have himg : Subtype.val '' { k : ↥B_E | True } = B_E := by
      ext y; exact ⟨fun ⟨k, _, hk⟩ ↦ hk ▸ k.2, fun hy ↦ ⟨⟨y, hy⟩, trivial, rfl⟩⟩
    rw [himg]; exact hB_conv
  have hfibAV : ∀ q ∈ C_V, ({ k : ↥B_E | (q, k) ∈ A_V }).Nonempty ∧
      Convex ℝ (Subtype.val '' { k : ↥B_E | (q, k) ∈ A_V }) := by
    intro q hq
    rcases (mem_closedCompactify (F × H)).1 hq with ⟨v, hv, rfl⟩ | rfl
    · have hv' : v ∈ singLocusV N d := hSc_eq ▸ hv
      have hset : { k : ↥B_E | (stereoIncl (F × H) v, k) ∈ A_V } =
          { k : ↥B_E | (v, k.1) ∈ vassilievHullV N d M } := by
        ext k; constructor
        · intro hk
          rcases mem_prodClosedCompactify.1 hk with ⟨v', hv', hmem⟩ | hinf
          · exact (isOpenEmbedding_stereoIncl (F × H)).injective hv' ▸ hmem
          · exact (stereoIncl_ne_infty (F × H) v hinf).elim
        · intro hmem; exact mem_prodClosedCompactify.2 (Or.inl ⟨v, rfl, hmem⟩)
      rw [hset]; exact vassilievHull_fiber_convex (le_of_lt hN) hd1 (mem_singLocusV_iff.1 hv')
    · have hset : { k : ↥B_E | (sphereInfty (F × H), k) ∈ A_V } = { k : ↥B_E | True } :=
        Set.ext fun _ ↦ iff_true_intro (mem_prodClosedCompactify.2 (Or.inr rfl))
      rw [hset]; exact hfib_univ
  have hfibAH : ∀ q ∈ C_H, ({ k : ↥B_E | (q, k) ∈ A_H }).Nonempty ∧
      Convex ℝ (Subtype.val '' { k : ↥B_E | (q, k) ∈ A_H }) := by
    intro q hq
    rcases (mem_closedCompactify H).1 hq with ⟨x, hx, rfl⟩ | rfl
    · have hx' : x ∈ singLocusH N d := hSlicec_eq ▸ hx
      have hset : { k : ↥B_E | (stereoIncl H x, k) ∈ A_H } =
          { k : ↥B_E | (x, k.1) ∈ vassilievHullH N d M } := by
        ext k; constructor
        · intro hk
          rcases mem_prodClosedCompactify.1 hk with ⟨x', hx', hmem⟩ | hinf
          · exact (isOpenEmbedding_stereoIncl H).injective hx' ▸ hmem
          · exact (stereoIncl_ne_infty H x hinf).elim
        · intro hmem; exact mem_prodClosedCompactify.2 (Or.inl ⟨x, rfl, hmem⟩)
      rw [hset]; exact vassilievHull_fiber_convex (le_of_lt hN) hd1 (mem_singLocusH_iff.1 hx')
    · have hset : { k : ↥B_E | (sphereInfty H, k) ∈ A_H } = { k : ↥B_E | True } :=
        Set.ext fun _ ↦ iff_true_intro (mem_prodClosedCompactify.2 (Or.inr rfl))
      rw [hset]; exact hfib_univ
  have hfibBV : ∀ q ∈ D_V, ({ k : ↥B_E | (q, k) ∈ B_V }).Nonempty ∧
      Convex ℝ (Subtype.val '' { k : ↥B_E | (q, k) ∈ B_V }) := by
    intro q hq
    rw [Set.mem_singleton_iff] at hq; subst hq
    convert hfib_univ using 2 <;> ext k <;> simp [B_V]
  have hfibBH : ∀ q ∈ D_H, ({ k : ↥B_E | (q, k) ∈ B_H }).Nonempty ∧
      Convex ℝ (Subtype.val '' { k : ↥B_E | (q, k) ∈ B_H }) := by
    intro q hq
    rw [Set.mem_singleton_iff] at hq; subst hq
    convert hfib_univ using 2 <;> ext k <;> simp [B_H]
  have hcongr : ∀ {X Y : TopCat.{0}} {f g : X ⟶ Y}, f = g →
      ∀ {A B : Set X} {C D : Set Y} {h1 : Set.MapsTo f A C} {h2 : Set.MapsTo f B D}
        {h1' : Set.MapsTo g A C} {h2' : Set.MapsTo g B D} {n : ℕ},
        IsIso (nbhdCohomologyMap f h1 h2 n) → IsIso (nbhdCohomologyMap g h1' h2' n) := by
    rintro _ _ _ _ rfl _ _ _ _ _ _ _ _ _ h; exact h
  have hAV_cl : IsClosed A_V :=
    isClosed_prodClosedCompactify
      ((isClosed_vassilievHull N d M).preimage (continuous_splitVeroneseMap N d M))
  have hAH_cl : IsClosed A_H :=
    isClosed_prodClosedCompactify
      ((isClosed_vassilievHull N d M).preimage (continuous_sliceVeroneseMap N d M))
  have hBV_cl : IsClosed B_V := isClosed_singleton.prod isClosed_univ
  have hBH_cl : IsClosed B_H := isClosed_singleton.prod isClosed_univ
  have hCV_cl : IsClosed C_V := isClosed_closedCompactify (F × H) hS.isClosed_compl
  have hCH_cl : IsClosed C_H := isClosed_closedCompactify H (isOpen_sliceSet hS).isClosed_compl
  have hVB_V : ∀ n, IsIso (nbhdCohomologyMap
      (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(SphereComp (F × H) × ↥B_E, SphereComp (F × H))))
      (show Set.MapsTo Prod.fst A_V C_V from fun _ h ↦ hsubAV h)
      (show Set.MapsTo Prod.fst B_V D_V from fun _ h ↦ h.1) n) := fun n ↦
    hcongr (TopCat.ext fun p ↦ projFst_apply B_E p) <|
      isIso_nbhdCohomologyMap_fst_convex_rel hB_comp hB_conv hAV_cl hBV_cl hCV_cl isClosed_singleton
        (fun _ h ↦ mem_prodClosedCompactify.2 (Or.inr h.1))
        (fun _ h ↦ (mem_closedCompactify (F × H)).2 (Or.inr h))
        hsubAV (fun _ h ↦ h.1) hfibAV hfibBV n
  have hVB_H : ∀ n, IsIso (nbhdCohomologyMap
      (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(SphereComp H × ↥B_E, SphereComp H)))
      (show Set.MapsTo Prod.fst A_H C_H from fun _ h ↦ hsubAH h)
      (show Set.MapsTo Prod.fst B_H D_H from fun _ h ↦ h.1) n) := fun n ↦
    hcongr (TopCat.ext fun p ↦ projFst_apply B_E p) <|
      isIso_nbhdCohomologyMap_fst_convex_rel hB_comp hB_conv hAH_cl hBH_cl hCH_cl isClosed_singleton
        (fun _ h ↦ mem_prodClosedCompactify.2 (Or.inr h.1))
        (fun _ h ↦ (mem_closedCompactify H).2 (Or.inr h))
        hsubAH (fun _ h ↦ h.1) hfibAH hfibBH n
  obtain ⟨hHull_iso, hHull_epi⟩ := epi_and_isIso_thomGysin_vassilievHull (M := M) (R := R) hh hN
    (by dsimp only [R]; rw [vassilievRank_eq])
    (by dsimp only [M, R]; rw [vassilievVerDeg_eq]; omega) hd hdim
  have hA₀ := (zeroSection_sphereTubeEmbedProd_preimage_vassilievHull (N := N) (M := M) (d := d)).le
  have hB₀ := (zeroSection_sphereTubeEmbedProd_preimage_infty_prod F H K_sp).le
  have hnat := fun m ↦ thomGysin_sphereTubeEmbedProd_naturality F H K_sp hCV_cl isClosed_singleton
    (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
    (zeroSection_sphereTubeEmbed_preimage_infty F H).le hAV_cl hBV_cl hA₀ hB₀
    (show Set.MapsTo Prod.fst A_H C_H from fun _ h ↦ hsubAH h)
    (show Set.MapsTo Prod.fst B_H D_H from fun _ h ↦ h.1)
    (show Set.MapsTo Prod.fst A_V C_V from fun _ h ↦ hsubAV h)
    (show Set.MapsTo Prod.fst B_V D_V from fun _ h ↦ h.1) m
  refine ⟨fun m h1 h2 ↦ ?_, ?_⟩
  · have hHull_m : IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp)
        hAV_cl hBV_cl hA₀ hB₀ m) := hHull_iso m h1 h2
    have hIsoL : IsIso (nbhdCohomologyMap _ _ _ m ≫
        thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp) hAV_cl hBV_cl hA₀ hB₀ m) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ (hVB_H m) hHull_m
    rw [hnat m] at hIsoL
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (hVB_V (Module.finrank ℝ F + m)) hIsoL
  · let m₀ := dimH - K - 1
    let fH := nbhdCohomologyMap
      (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(SphereComp H × ↥B_E, SphereComp H)))
      (show Set.MapsTo Prod.fst A_H C_H from fun _ h ↦ hsubAH h)
      (show Set.MapsTo Prod.fst B_H D_H from fun _ h ↦ h.1) m₀
    let gP := thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K_sp) hAV_cl hBV_cl hA₀ hB₀ m₀
    let fV := nbhdCohomologyMap
      (TopCat.ofHom
        (⟨Prod.fst, continuous_fst⟩ : C(SphereComp (F × H) × ↥B_E, SphereComp (F × H))))
      (show Set.MapsTo Prod.fst A_V C_V from fun _ h ↦ hsubAV h)
      (show Set.MapsTo Prod.fst B_V D_V from fun _ h ↦ h.1) (Module.finrank ℝ F + m₀)
    let gB := thomGysin (isOpenEmbedding_sphereTubeEmbed F H) hCV_cl isClosed_singleton
      (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
      (zeroSection_sphereTubeEmbed_preimage_infty F H).le m₀
    have : IsIso fH := hVB_H m₀
    have : Epi gP := hHull_epi
    have : IsIso fV := hVB_V (Module.finrank ℝ F + m₀)
    have hEpiL : Epi (fH ≫ gP) := epi_comp fH gP
    have hsq : fH ≫ gP = gB ≫ fV := hnat m₀
    have : Epi (gB ≫ fV) := hsq ▸ hEpiL
    have hfac : gB = (gB ≫ fV) ≫ inv fV := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    change Epi gB; rw [hfac]
    exact epi_comp (gB ≫ fV) (inv fV)

/-- **Complete proof under standard Lean axioms of the Nori–Green Connectivity Theorem** for
universal smooth complete intersections of codimension `1 ≤ h ≤ N` in `ℙ^N_ℂ`. -/
theorem nori_green_connectivity_proof (N h : ℕ) (hh : 1 ≤ h) (hN : h ≤ N) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d : Fin h → ℕ), (∀ j : Fin h, d₀ ≤ d j) →
        ∀ k : ℕ, k ≤ 2 * (N - h) →
          Subsingleton (universalCIRelCohomology N d (smoothCompleteIntersectionLocus N d) k) := by
  -- Helper establishing path-connectedness and nonemptiness of `S` and `baseZeroSlice N d S`.
  have hconn : ∀ {d : Fin h → ℕ}, (∀ j, 4 ≤ d j) →
      let S := smoothCompleteIntersectionLocus N d
      PathConnectedSpace S ∧ PathConnectedSpace (baseZeroSlice N d S) ∧
        Nonempty (baseZeroSlice N d S) := fun {d} hd4 ↦ by
    intro S
    have hd2 : ∀ j, 2 ≤ d j := fun j ↦ by have := hd4 j; omega
    let S_sp := tupleSplitHomeo N d '' S
    have hSc_eq : S_sp = (singLocusV N d)ᶜ := by
      ext v; rw [Set.mem_compl_iff, mem_singLocusV_iff, not_not]; constructor
      · rintro ⟨F', hF', hEq⟩
        exact (show tupleOfSplit v = F' by rw [← hEq, tupleOfSplit_tupleSplitHomeo]).symm ▸ hF'
      · intro hmem; exact ⟨tupleOfSplit v, hmem, tupleSplitHomeo_tupleOfSplit v⟩
    have hSl_eq : sliceSet S_sp = (singLocusH N d)ᶜ := by
      ext x
      rw [Set.mem_compl_iff, mem_singLocusH_iff, not_not, sliceSet_image_tupleSplitHomeo]; rfl
    have hdimH : 2 ≤ Module.finrank ℝ (RestHyp N d) := by
      have h1 := le_finrank_RestHyp (d := d) hh hN; have h2 := hd2 ⟨0, hh⟩; omega
    have hdimV : 2 ≤ Module.finrank ℝ (BaseFib h × RestHyp N d) := by
      rw [Module.finrank_prod]; omega
    have hpcV : PathConnectedSpace ↥((singLocusV N d)ᶜ) :=
      pathConnectedSpace_compl_of_coveredByDiff (coveredByDiff_singLocusV hh hN hd2) (by omega)
    have hpcH : PathConnectedSpace ↥((singLocusH N d)ᶜ) :=
      pathConnectedSpace_compl_of_coveredByDiff (coveredByDiff_singLocusH hh hN hd4) (by omega)
    let eV : ↥((singLocusV N d)ᶜ) ≃ₜ ↥S :=
      (Homeomorph.setCongr hSc_eq.symm).trans (subtypeHomeoTupleSplit S).symm
    let eH : ↥((singLocusH N d)ᶜ) ≃ₜ ↥(baseZeroSlice N d S) :=
      (Homeomorph.setCongr hSl_eq.symm).trans (baseZeroSliceHomeoSliceSet S).symm
    have hpcS : PathConnectedSpace S := eV.surjective.pathConnectedSpace eV.continuous
    have hpcS0 : PathConnectedSpace (baseZeroSlice N d S) :=
      eH.surjective.pathConnectedSpace eH.continuous
    exact ⟨hpcS, hpcS0, hpcS0.nonempty⟩
  rcases eq_or_lt_of_le hN with rfl | hlt
  · -- Boundary case `h = N`, where `2 * (N - h) = 0`.
    refine ⟨4, by omega, fun d hd ↦ ?_⟩
    have hd1 : ∀ j, 1 ≤ d j := fun j ↦ by have := hd j; omega
    have : PathConnectedSpace (smoothCompleteIntersectionLocus h d) := (hconn hd).1
    have : PathConnectedSpace (baseZeroSlice h d (smoothCompleteIntersectionLocus h d)) :=
      (hconn hd).2.1
    have : Nonempty (baseZeroSlice h d (smoothCompleteIntersectionLocus h d)) := (hconn hd).2.2
    have h0 : 2 * (h - h) = 0 := by omega
    rw [h0]
    exact subsingleton_universalCIRelCohomology_of_homology (K := 0)
      (fun g F ↦ homogTuplePullback_mem_smoothCompleteIntersectionLocus_iff le_rfl hd1 g F)
      (fun q hq1 hq0 ↦ by omega) (fun q hq1 hq0 ↦ by omega)
  · -- Main case `1 ≤ h < N`.
    let d₀ : ℕ := max (2 * (Module.finrank ℝ (VerAmb N (vassilievVerDeg N h)) + 2))
      (N * vassilievRank N h + vassilievRank N h + (N - h) + 1)
    have hd₀_pos : 1 ≤ d₀ := by
      have : 4 ≤ 2 * (Module.finrank ℝ (VerAmb N (vassilievVerDeg N h)) + 2) := by omega
      exact le_trans (by omega) (le_max_left _ _)
    refine ⟨d₀, hd₀_pos, fun d hd ↦ ?_⟩
    have hd_ver : ∀ j, 2 * (Module.finrank ℝ (VerAmb N (vassilievVerDeg N h)) + 2) ≤ d j :=
      fun j ↦ (le_max_left _ _).trans (hd j)
    have hdim_bound : 2 * N * vassilievRank N h + vassilievRank N h + 2 * (N - h) + 2 ≤
        Module.finrank ℝ (RestHyp N d) := by
      have h1 := le_finrank_RestHyp (d := d) hh (le_of_lt hlt)
      have h2 := (le_max_right (2 * (Module.finrank ℝ (VerAmb N (vassilievVerDeg N h)) + 2))
        (N * vassilievRank N h + vassilievRank N h + (N - h) + 1)).trans (hd ⟨0, hh⟩)
      have hmul : 2 * (N * vassilievRank N h) = 2 * N * vassilievRank N h := by ring
      omega
    have hd4 : ∀ j, 4 ≤ d j := fun j ↦ by have := hd_ver j; omega
    have hd1 : ∀ j, 1 ≤ d j := fun j ↦ by have := hd4 j; omega
    have : PathConnectedSpace (smoothCompleteIntersectionLocus N d) := (hconn hd4).1
    have : PathConnectedSpace (baseZeroSlice N d (smoothCompleteIntersectionLocus N d)) :=
      (hconn hd4).2.1
    have : Nonempty (baseZeroSlice N d (smoothCompleteIntersectionLocus N d)) := (hconn hd4).2.2
    let S := smoothCompleteIntersectionLocus N d
    let S_sp := tupleSplitHomeo N d '' S
    have hS_open : IsOpen S_sp := (tupleSplitHomeo N d).isOpenMap _
      (isOpen_smoothCompleteIntersectionLocus hN hd1)
    let dimH := Module.finrank ℝ (RestHyp N d)
    let K := 2 * (N - h)
    obtain ⟨hTG_iso, hTG_epi⟩ := epi_and_isIso_thomGysin_singLocusV hh hlt hd_ver hdim_bound
    -- Commutative homeomorphism square between `baseSlicePair.map` and `sliceIncl S_sp`.
    let e₀ := TopCat.isoOfHomeo (X := (baseSlicePair N d S).snd)
      (Y := TopCat.of ↥(sliceSet S_sp)) (baseZeroSliceHomeoSliceSet S)
    let e₁ := TopCat.isoOfHomeo (X := (baseSlicePair N d S).fst)
      (Y := TopCat.of ↥S_sp) (subtypeHomeoTupleSplit S)
    have hsq : e₀.hom ≫ sliceIncl S_sp = (baseSlicePair N d S).map ≫ e₁.hom :=
      TopCat.ext fun F ↦ subtypeHomeoTupleSplit_comm_sliceIncl S F
    have hEpi_transfer : ∀ q,
        Epi (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj QMod).map (sliceIncl S_sp)) →
        Epi (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj QMod).map
          (baseSlicePair N d S).map) := fun q hq ↦ by
      let Fq := (singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj QMod
      have hfac : Fq.map (baseSlicePair N d S).map =
          Fq.map e₀.hom ≫ Fq.map (sliceIncl S_sp) ≫ Fq.map e₁.inv := by
        rw [← Fq.map_comp, ← Fq.map_comp, ← Category.assoc e₀.hom, hsq,
          Category.assoc, e₁.hom_inv_id, Category.comp_id]
      rw [hfac]; have := hq
      have : Epi (Fq.map e₀.hom) := @IsIso.epi_of_iso _ _ _ _ _ (Fq.mapIso e₀).isIso_hom
      have : Epi (Fq.map e₁.inv) := @IsIso.epi_of_iso _ _ _ _ _ (Fq.mapIso e₁.symm).isIso_hom
      exact epi_comp _ (Fq.map (sliceIncl S_sp) ≫ Fq.map e₁.inv)
    have hMono_transfer : ∀ q,
        Mono (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj QMod).map (sliceIncl S_sp)) →
        Mono (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj QMod).map
          (baseSlicePair N d S).map) := fun q hq ↦ by
      let Fq := (singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj QMod
      have hfac : Fq.map (baseSlicePair N d S).map =
          Fq.map e₀.hom ≫ Fq.map (sliceIncl S_sp) ≫ Fq.map e₁.inv := by
        rw [← Fq.map_comp, ← Fq.map_comp, ← Category.assoc e₀.hom, hsq,
          Category.assoc, e₁.hom_inv_id, Category.comp_id]
      rw [hfac]; have := hq
      have : Mono (Fq.map e₀.hom) := @IsIso.mono_of_iso _ _ _ _ _ (Fq.mapIso e₀).isIso_hom
      have : Mono (Fq.map e₁.inv) := @IsIso.mono_of_iso _ _ _ _ _ (Fq.mapIso e₁.symm).isIso_hom
      exact mono_comp _ (Fq.map (sliceIncl S_sp) ≫ Fq.map e₁.inv)
    refine subsingleton_universalCIRelCohomology_of_homology (K := K)
      (fun g F ↦ homogTuplePullback_mem_smoothCompleteIntersectionLocus_iff hN hd1 g F)
      (fun q hq1 hqK ↦ hEpi_transfer q ?_) (fun q hq1 hqK ↦ hMono_transfer q ?_)
    · let p := dimH - 1 - q
      have hpq : p + 1 + q = dimH := by dsimp only [p, dimH, K] at *; omega
      have hp2 : p + 2 ≤ dimH := by dsimp only [p, dimH, K] at *; omega
      have : Epi (thomGysin (isOpenEmbedding_sphereTubeEmbed (BaseFib h) (RestHyp N d))
          (isClosed_closedCompactify (BaseFib h × RestHyp N d) hS_open.isClosed_compl)
          isClosed_singleton
          (zeroSection_sphereTubeEmbed_preimage_closedCompactify (BaseFib h) (RestHyp N d) S_sp).le
          (zeroSection_sphereTubeEmbed_preimage_infty (BaseFib h) (RestHyp N d)).le p) := by
        rcases eq_or_lt_of_le hqK with rfl | hqlt
        · have hp_eq : p = dimH - K - 1 := by dsimp only [p, dimH, K] at *; omega
          rw [hp_eq]; exact hTG_epi
        · exact @IsIso.epi_of_iso _ _ _ _ _ (hTG_iso p (by omega) (by omega))
      exact epi_sliceIncl_homology_of_epi_thomGysin hS_open hpq hp2
    · let p := dimH - 1 - q
      have hpq : p + 1 + q = dimH := by dsimp only [p, dimH, K] at *; omega
      have hp2 : p + 2 ≤ dimH := by dsimp only [p, dimH, K] at *; omega
      have : Mono (thomGysin (isOpenEmbedding_sphereTubeEmbed (BaseFib h) (RestHyp N d))
          (isClosed_closedCompactify (BaseFib h × RestHyp N d) hS_open.isClosed_compl)
          isClosed_singleton
          (zeroSection_sphereTubeEmbed_preimage_closedCompactify (BaseFib h) (RestHyp N d) S_sp).le
          (zeroSection_sphereTubeEmbed_preimage_infty (BaseFib h) (RestHyp N d)).le p) :=
        @IsIso.mono_of_iso _ _ _ _ _ (hTG_iso p (by omega) (by omega))
      exact mono_sliceIncl_homology_of_mono_thomGysin hS_open hpq hp2

end ResolutionAndMain

end PaperLib.AlgebraicGeometry

end
