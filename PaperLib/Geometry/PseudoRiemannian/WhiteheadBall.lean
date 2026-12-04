/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.WorldFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Whitehead Convex Normal Balls and Geodesic Null Equivalence

This module proves the existence of Whitehead convex normal neighborhoods in Riemann normal
coordinate charts `c : NormalChart g p e` for any smooth symmetric nondegenerate pseudo-Riemannian
metric `g`, including subball geodesic convexity, geodesic uniqueness, characterization of null
geodesic connectivity inside a Whitehead ball via `coordWorldSq c x y = 0`, and a 3D Minkowski
instantiation witness.

* `PseudoRiemannian.NormalChart.exists_whitehead_ball`: existence of a Whitehead convex normal ball
  with smooth coordinate logarithm, subball convexity for every `δ ∈ (0, r_w]`, and uniqueness of
  geodesics remaining in the ball.
* `PseudoRiemannian.NormalChart.coordWorldSq_eq_zero_iff`: equivalence inside a Whitehead ball
  between `x ≠ y ∧ coordWorldSq c x y = 0` and existence of an internal null geodesic.
* `PseudoRiemannian.NormalChart.minkowskiMetric3_whitehead_witness`: instantiation on
  `(ℝ^{2,1}, minkowskiMetric3)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
  TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace NormalChart

section WhiteheadBallTheory

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {p : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {e : F ≃L[ℝ] TangentSpace I p}

private lemma extChartAt_ballOpens_eq_wb (c : NormalChart g p e) (x : c.ballOpens) :
    extChartAt 𝓘(ℝ, F) x = extChartAt 𝓘(ℝ, F) c.zeroPt := by
  simp [extChartAt, Opens.chartAt_eq]

private lemma extChartAt_ballOpens_apply_wb (c : NormalChart g p e) (x : c.ballOpens) :
    extChartAt 𝓘(ℝ, F) c.zeroPt x = (x : F) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private lemma curveVelocityWithin_ballOpens_coe (c : NormalChart g p e)
    {γ_B : ℝ → c.ballOpens} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ_B s t) :
    (curveVelocityWithin 𝓘(ℝ, F) γ_B s t : F) = derivWithin (Subtype.val ∘ γ_B) s t := by
  have hmap := curveVelocityWithin_map (I := 𝓘(ℝ, F)) (J := 𝓘(ℝ, F))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) hs hγ
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    curveVelocityWithin_eq_derivWithin] at hmap
  have h1 := congrArg (fun q : TangentSpace 𝓘(ℝ, F) (γ_B t : F) ↦ (q : F)) hmap
  rw [tangentSpaceOpenEquiv_apply] at h1
  exact h1.symm

private lemma isPseudoGeodesicCurveOn_congr
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)} {γ₁ γ₂ : ℝ → M} {s : Set ℝ}
    (h₁ : g₀.IsPseudoGeodesicCurveOn γ₁ s) (heq : EqOn γ₂ γ₁ s) :
    g₀.IsPseudoGeodesicCurveOn γ₂ s := by
  have hs := h₁.uniqueDiffOn; rw [isPseudoGeodesicCurveOn_iff_chart hs] at h₁ ⊢
  refine ⟨h₁.1.congr heq, fun r hr ↦ ?_⟩
  have heq_chart : EqOn (extChartAt I (γ₂ r) ∘ γ₂) (extChartAt I (γ₁ r) ∘ γ₁) s :=
    fun t ht ↦ by simp [heq hr, heq ht]
  have hd1 : EqOn (derivWithin (extChartAt I (γ₂ r) ∘ γ₂) s)
      (derivWithin (extChartAt I (γ₁ r) ∘ γ₁) s) s :=
    fun t ht ↦ derivWithin_congr heq_chart (heq_chart ht)
  rw [derivWithin_congr hd1 (hd1 hr), hd1 hr, heq hr]; exact h₁.2 r hr

private lemma isPseudoGeodesicCurveOn_ball_congr (c : NormalChart g p e)
    {γ₁ γ₂ : ℝ → c.ballOpens} {s : Set ℝ}
    (h₁ : c.pullbackMetric.IsPseudoGeodesicCurveOn γ₁ s) (heq : EqOn γ₂ γ₁ s) :
    c.pullbackMetric.IsPseudoGeodesicCurveOn γ₂ s := by
  have hs := h₁.uniqueDiffOn; rw [isPseudoGeodesicCurveOn_iff_chart hs] at h₁ ⊢
  refine ⟨h₁.1.congr heq, fun r hr ↦ ?_⟩
  have heq_chart :
      EqOn (extChartAt 𝓘(ℝ, F) (γ₂ r) ∘ γ₂) (extChartAt 𝓘(ℝ, F) (γ₁ r) ∘ γ₁) s :=
    fun t ht ↦ by simp [heq hr, heq ht]
  have hd1 : EqOn (derivWithin (extChartAt 𝓘(ℝ, F) (γ₂ r) ∘ γ₂) s)
      (derivWithin (extChartAt 𝓘(ℝ, F) (γ₁ r) ∘ γ₁) s) s :=
    fun t ht ↦ derivWithin_congr heq_chart (heq_chart ht)
  rw [derivWithin_congr hd1 (hd1 hr), hd1 hr, heq hr]; exact h₁.2 r hr

private lemma pullbackMetric_geodesic_ode (c : NormalChart g p e) {a b : ℝ} (hab : a < b)
    {γ_B : ℝ → c.ballOpens} (hgeo_B : c.pullbackMetric.IsPseudoGeodesicCurveOn γ_B (Icc a b)) :
    ContDiffOn ℝ 2 (Subtype.val ∘ γ_B) (Icc a b) ∧
      ∀ t ∈ Icc a b,
        derivWithin (derivWithin (Subtype.val ∘ γ_B) (Icc a b)) (Icc a b) t +
          christoffelSecondKind c.metricAt (γ_B t : F)
            (derivWithin (Subtype.val ∘ γ_B) (Icc a b) t)
            (derivWithin (Subtype.val ∘ γ_B) (Icc a b) t) = 0 := by
  have hF_cd : ContDiffOn ℝ 2 (Subtype.val ∘ γ_B) (Icc a b) :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiff_subtype_val (n := 2)).comp_contMDiffOn
      hgeo_B.contMDiffOn)
  refine ⟨hF_cd, fun t ht ↦ ?_⟩
  have heq := ((isPseudoGeodesicCurveOn_iff_chart (uniqueDiffOn_Icc hab)).mp hgeo_B).2 t ht
  have hchart : extChartAt 𝓘(ℝ, F) (γ_B t) ∘ γ_B = Subtype.val ∘ γ_B := funext fun r ↦ by
    rw [Function.comp_apply, c.extChartAt_ballOpens_eq_wb, c.extChartAt_ballOpens_apply_wb]; rfl
  have hcr := c.pullbackMetric.isLeviCivitaConnection_leviCivitaConnection
    |>.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ F)
      (x₀ := γ_B t) (y := γ_B t) (mem_extChartAt_source _)
      (by rw [ModelWithCorners.range_eq_univ, interior_univ]; exact mem_univ _)
      (derivWithin (Subtype.val ∘ γ_B) (Icc a b) t)
      (derivWithin (Subtype.val ∘ γ_B) (Icc a b) t)
  have hcm := c.chartMetric_ballOpens_eq (γ_B t)
  have hpt : (extChartAt 𝓘(ℝ, F) (γ_B t)) (γ_B t) = (γ_B t : F) := by
    rw [c.extChartAt_ballOpens_eq_wb, c.extChartAt_ballOpens_apply_wb]
  rw [hchart] at heq
  rw [hcr, hpt, christoffelSecondKind_def, hcm.self_of_nhds, hcm.fderiv_eq,
    ← christoffelSecondKind_def] at heq
  exact heq

private lemma coordGeodesic_lift (c : NormalChart g p e) {a b : ℝ} (hab : a < b) {γ : ℝ → M}
    (hW : ∀ t ∈ Icc a b, γ t ∈ c.nbhd) (hgeo : g.IsPseudoGeodesicCurveOn γ (Icc a b)) :
    let γ_B : ℝ → c.ballOpens :=
      fun t ↦ if ht : t ∈ Icc a b then c.toDiffeomorph.symm ⟨γ t, hW t ht⟩ else c.zeroPt
    c.pullbackMetric.IsPseudoGeodesicCurveOn γ_B (Icc a b) ∧
      ContDiffOn ℝ 2 (Subtype.val ∘ γ_B) (Icc a b) ∧
      (∀ t ∈ Icc a b, (c.toDiffeomorph (γ_B t) : M) = γ t) ∧
      ∀ t ∈ Icc a b,
        derivWithin (derivWithin (Subtype.val ∘ γ_B) (Icc a b)) (Icc a b) t +
          christoffelSecondKind c.metricAt (γ_B t : F)
            (derivWithin (Subtype.val ∘ γ_B) (Icc a b) t)
            (derivWithin (Subtype.val ∘ γ_B) (Icc a b) t) = 0 := by
  intro γ_B
  have hval : ∀ t ∈ Icc a b, (c.toDiffeomorph (γ_B t) : M) = γ t := fun t ht ↦ by
    dsimp only [γ_B]; rw [dite_eq_left ht]; simp
  let γ_open : ℝ → c.nbhd :=
    fun t ↦ if ht : t ∈ Icc a b then ⟨γ t, hW t ht⟩ else ⟨p, c.mem_nbhd⟩
  have hopen_cd : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ_open (Icc a b) :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff c.nbhd γ_open (Icc a b)).mp
      (hgeo.contMDiffOn.congr fun t ht ↦ by
        dsimp only [Function.comp_def, γ_open]; rw [dite_eq_left ht])
  have hB_cd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 γ_B (Icc a b) :=
    ((c.toDiffeomorph.symm.contMDiff.of_le (by simp)).comp_contMDiffOn hopen_cd).congr
      fun t ht ↦ by
        dsimp only [Function.comp_def, γ_B, γ_open]; rw [dite_eq_left ht, dite_eq_left ht]
  have hgeo_comp := isPseudoGeodesicCurveOn_congr hgeo fun t ht ↦ hval t ht
  have hgeo_B : c.pullbackMetric.IsPseudoGeodesicCurveOn γ_B (Icc a b) :=
    ⟨uniqueDiffOn_Icc hab, hB_cd, fun t ht ↦
      (c.isLocalIsometry_val_comp_toDiffeomorph.accelerationWithin_comp_eq_zero_iff
        c.pullbackMetric.isLeviCivitaConnection_leviCivitaConnection
        g.isLeviCivitaConnection_leviCivitaConnection
        (uniqueDiffOn_Icc hab) hB_cd ht).mp (hgeo_comp.accelerationWithin_eq_zero t ht)⟩
  obtain ⟨hF_cd, hode⟩ := c.pullbackMetric_geodesic_ode hab hgeo_B
  exact ⟨hgeo_B, hF_cd, hval, hode⟩

private lemma radialCoordExp_geodesic (c : NormalChart g p e)
    {x v : F} (hx : x ∈ Metric.ball (0 : F) c.radius)
    (hv : ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hx⟩ : c.ballOpens)).symm
      ((NormedSpace.fromTangentSpace x).symm v)) ∈ c.pullbackMetric.expDomain ⟨x, hx⟩) :
    let x₀ : c.ballOpens := ⟨x, hx⟩
    let v₀ : TangentSpace 𝓘(ℝ, F) x₀ :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) x₀).symm ((NormedSpace.fromTangentSpace x).symm v)
    let γ_B : ℝ → c.ballOpens := c.pullbackMetric.maximalPseudoGeodesic x₀ v₀
    c.pullbackMetric.IsPseudoGeodesicCurveOnFrom γ_B (Icc (0 : ℝ) 1) x₀ v₀ ∧
      ContDiffOn ℝ 2 (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ_B t : F) = coordExp c x (t • v)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        c.pullbackMetric (γ_B t) (curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc 0 1) t)
          (curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc 0 1) t) = c.metricAt x v v) := by
  intro x₀ v₀ γ_B
  have h1 := c.pullbackMetric.mem_expDomain_iff.mp hv
  have h0 : (0 : ℝ) ∈ c.pullbackMetric.pseudoGeodesicInterval x₀ v₀ :=
    c.pullbackMetric.zero_mem_pseudoGeodesicInterval
  have hsub : Icc (0 : ℝ) 1 ⊆ c.pullbackMetric.pseudoGeodesicInterval x₀ v₀ :=
    (c.pullbackMetric.ordConnected_pseudoGeodesicInterval x₀ v₀).out h0 h1
  have hfrom := (c.pullbackMetric.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic x₀ v₀).mono
    (uniqueDiffOn_Icc zero_lt_one) hsub ⟨le_rfl, zero_le_one⟩
  have hF_cd : ContDiffOn ℝ 2 (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1) :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiff_subtype_val (n := 2)).comp_contMDiffOn
      hfrom.isPseudoGeodesicCurveOn.contMDiffOn)
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, (γ_B t : F) = coordExp c x (t • v) := fun t _ ↦ by
    dsimp only [γ_B, x₀, v₀]
    rw [c.coordExp_apply_of_mem hx, map_smul, map_smul, c.pullbackMetric.exp_smul]
  have henergy : ∀ t ∈ Icc (0 : ℝ) 1,
      c.pullbackMetric (γ_B t) (curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc 0 1) t)
        (curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc 0 1) t) = c.metricAt x v v := fun t ht ↦ by
    rw [hfrom.apply_curveVelocityWithin_eq_initial isPreconnected_Icc ht,
      c.metricAt_eq_pullbackMetric hx v v]
  exact ⟨hfrom, hF_cd, hval, henergy⟩

private lemma geodesic_euclidean_derivatives {n : ℕ}
    (eE : F ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (c : NormalChart g p e) {γ_F : ℝ → F}
    (hF_cd : ContDiffOn ℝ 2 γ_F (Icc (0 : ℝ) 1))
    (hode : ∀ s ∈ Icc (0 : ℝ) 1,
      derivWithin (derivWithin γ_F (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s +
        christoffelSecondKind c.metricAt (γ_F s) (derivWithin γ_F (Icc (0 : ℝ) 1) s)
          (derivWithin γ_F (Icc (0 : ℝ) 1) s) = 0)
    {C_Γ r_c : ℝ}
    (hΓ_quad : ∀ z : F, ‖eE z‖ ≤ r_c → ∀ w : F,
      ‖eE (christoffelSecondKind c.metricAt z w w)‖ ≤ C_Γ * ‖eE w‖ ^ 2)
    (hγ_rc : ∀ s ∈ Icc (0 : ℝ) 1, ‖eE (γ_F s)‖ ≤ r_c) :
    let u : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ eE (γ_F s)
    let u' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ eE (derivWithin γ_F (Icc (0 : ℝ) 1) s)
    let u'' : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ eE (derivWithin (derivWithin γ_F (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s)
    (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' s) (Icc (0 : ℝ) 1) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' s) (Icc (0 : ℝ) 1) s) ∧
      ContinuousOn u' (Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ‖u'' s‖ ≤ C_Γ * ‖u' s‖ ^ 2) := by
  intro u u' u''
  have hcd1 : ContDiffOn ℝ 1 (derivWithin γ_F (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hF_cd.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 1) (by norm_num)
  refine ⟨fun s hs ↦ eE.hasFDerivAt.comp_hasDerivWithinAt s
      ((hF_cd.differentiableOn (by simp) s hs).hasDerivWithinAt),
    fun s hs ↦ eE.hasFDerivAt.comp_hasDerivWithinAt s
      ((hcd1.differentiableOn (by simp) s hs).hasDerivWithinAt),
    eE.continuous.comp_continuousOn hcd1.continuousOn, fun s hs ↦ ?_⟩
  have h1 : u'' s = -eE (christoffelSecondKind c.metricAt (γ_F s)
      (derivWithin γ_F (Icc (0 : ℝ) 1) s) (derivWithin γ_F (Icc (0 : ℝ) 1) s)) := by
    dsimp [u'']; rw [eq_neg_iff_add_eq_zero, ← map_add, hode s hs, map_zero]
  rw [h1, norm_neg]
  exact hΓ_quad (γ_F s) (hγ_rc s hs) _

private lemma convex_energy_ball_of_bound {n : ℕ} {u u' u'' : ℝ → EuclideanSpace ℝ (Fin n)}
    {r_c r_w C_Γ : ℝ} (hrc_pos : 0 ≤ r_c) (hr_small : r_c * C_Γ ≤ 1)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' s) (Icc (0 : ℝ) 1) s)
    (hu' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' s) (Icc (0 : ℝ) 1) s)
    (hu_rc : ∀ s ∈ Icc (0 : ℝ) 1, ‖u s‖ ≤ r_c)
    (hu''_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖u'' s‖ ≤ C_Γ * ‖u' s‖ ^ 2)
    (hrw_pos : 0 < r_w) (h0 : ‖u 0‖ < r_w) (h1 : ‖u 1‖ < r_w) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ < r_w := by
  let h : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * @inner ℝ _ _ (u s) (u s)
  let h' : ℝ → ℝ := fun s ↦ @inner ℝ _ _ (u s) (u' s)
  let h'' : ℝ → ℝ := fun s ↦ ‖u' s‖ ^ 2 + @inner ℝ _ _ (u s) (u'' s)
  have hh_d : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt h (h' s) (Ioo (0 : ℝ) 1) s := fun s hs ↦ by
    have hid := HasDerivWithinAt.inner ℝ ((hu s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self)
      ((hu s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self)
    refine (hid.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    dsimp [h']; rw [real_inner_comm (u' s) (u s)]; ring
  have hh'_d : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt h' (h'' s) (Ioo (0 : ℝ) 1) s :=
    fun s hs ↦ (HasDerivWithinAt.inner ℝ
      ((hu s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self)
      ((hu' s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self)).congr_deriv
      (by rw [real_inner_self_eq_norm_sq, add_comm])
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) 1) := fun s hs ↦
    (HasDerivWithinAt.inner ℝ (hu s hs) (hu s hs)).const_mul (1 / 2 : ℝ) |>.continuousWithinAt
  have hh'_cont : ContinuousOn h' (Icc (0 : ℝ) 1) := fun s hs ↦
    (HasDerivWithinAt.inner ℝ (hu s hs) (hu' s hs)).continuousWithinAt
  have hh''_ge : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ h'' s := fun s hs ↦ by
    have hsI := Ioo_subset_Icc_self hs
    have hcs : |@inner ℝ _ _ (u s) (u'' s)| ≤ ‖u' s‖ ^ 2 := by
      calc |@inner ℝ _ _ (u s) (u'' s)|
          ≤ ‖u s‖ * ‖u'' s‖ := abs_real_inner_le_norm _ _
        _ ≤ r_c * (C_Γ * ‖u' s‖ ^ 2) :=
            mul_le_mul (hu_rc s hsI) (hu''_bound s hsI) (norm_nonneg _) hrc_pos
        _ = (r_c * C_Γ) * ‖u' s‖ ^ 2 := by ring
        _ ≤ 1 * ‖u' s‖ ^ 2 := mul_le_mul_of_nonneg_right hr_small (sq_nonneg _)
        _ = ‖u' s‖ ^ 2 := one_mul _
    dsimp [h'']; linarith [neg_le_of_abs_le hcs]
  have hmono : MonotoneOn h' (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hh'_cont
      (by simpa only [interior_Icc] using hh'_d) (by simpa only [interior_Icc] using hh''_ge)
  intro t ht
  have hmax : h t ≤ max (h 0) (h 1) := by
    rcases le_total (h' t) 0 with ht0 | ht0
    · have hanti : AntitoneOn h (Icc 0 t) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (hh_cont.mono (Icc_subset_Icc_right ht.2))
          (fun s hs ↦ by
            rw [interior_Icc] at hs ⊢
            exact (hh_d s ⟨hs.1, hs.2.trans_le ht.2⟩).mono (Ioo_subset_Ioo_right ht.2))
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hmono ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht hs.2.le).trans ht0)
      exact (hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1).trans (le_max_left _ _)
    · have hmon : MonotoneOn h (Icc t 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 1)
          (hh_cont.mono (Icc_subset_Icc_left ht.1))
          (fun s hs ↦ by
            rw [interior_Icc] at hs ⊢
            exact (hh_d s ⟨ht.1.trans_lt hs.1, hs.2⟩).mono (Ioo_subset_Ioo_left ht.1))
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact ht0.trans (hmono ht ⟨ht.1.trans hs.1.le, hs.2.le⟩ hs.1.le))
      exact (hmon ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2).trans (le_max_right _ _)
  have hpt_lt (z : ℝ) (hz : ‖u z‖ < r_w) : h z < (1 / 2 : ℝ) * r_w ^ 2 := by
    dsimp [h]; rw [real_inner_self_eq_norm_sq]
    exact mul_lt_mul_of_pos_left
      (sq_lt_sq' (by linarith [norm_nonneg (u z)]) hz) (by norm_num)
  have h_max_lt : max (h 0) (h 1) < (1 / 2 : ℝ) * r_w ^ 2 := max_lt (hpt_lt 0 h0) (hpt_lt 1 h1)
  have hlt := hmax.trans_lt h_max_lt
  dsimp [h] at hlt; rw [real_inner_self_eq_norm_sq] at hlt
  have hsq : ‖u t‖ ^ 2 < r_w ^ 2 := by linarith
  nlinarith [norm_nonneg (u t), hrw_pos]

private lemma convex_energy_speed_bound {n : ℕ} {u u' u'' : ℝ → EuclideanSpace ℝ (Fin n)}
    {r_w C_Γ : ℝ} (hr_pos : 0 < r_w) (hC_pos : 0 < C_Γ) (hr_small : r_w < 1 / (12 * C_Γ))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Icc (0 : ℝ) 1) t)
    (hu' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' t) (Icc (0 : ℝ) 1) t)
    (hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1))
    (hu_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ < r_w)
    (hu''_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖u'' t‖ ≤ C_Γ * ‖u' t‖ ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖u' t‖ < 12 * r_w := by
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hu'_cont.norm
  let M : ℝ := ‖u' t₀‖
  have hM_ge : ∀ s ∈ Icc (0 : ℝ) 1, ‖u' s‖ ≤ M := fun s hs ↦ ht₀_max hs
  rcases eq_or_lt_of_le (norm_nonneg (u' t₀)) with hM0 | hM_pos
  · intro t ht; exact (hM_ge t ht).trans_lt (by dsimp [M]; rw [← hM0]; positivity)
  · let L : ℝ := min (1 / 2 : ℝ) (1 / (2 * C_Γ * M))
    have hL_pos : 0 < L := lt_min (by positivity) (by positivity)
    have hL_inv : L ≤ 1 / (2 * C_Γ * M) := min_le_right _ _
    obtain ⟨a, b, ha, hb, ht₀_ab, hba⟩ : ∃ a b : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
        t₀ ∈ Icc a b ∧ b - a = L := by
      rcases le_total t₀ (1 / 2 : ℝ) with ht | ht
      · exact ⟨t₀, t₀ + L, ht₀_mem,
          ⟨by linarith [ht₀_mem.1],
           by linarith [min_le_left (1 / 2 : ℝ) (1 / (2 * C_Γ * M))]⟩,
          ⟨le_rfl, by linarith⟩, by ring⟩
      · exact ⟨t₀ - L, t₀,
          ⟨by linarith [min_le_left (1 / 2 : ℝ) (1 / (2 * C_Γ * M))],
           by linarith [ht₀_mem.2]⟩,
          ht₀_mem, ⟨by linarith, le_rfl⟩, by ring⟩
    have hab_sub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
    have hvel_half : ∀ s ∈ Icc a b, M / 2 ≤ ‖u' s‖ := fun s hs ↦ by
      have hsq (r : ℝ) (hr : r ∈ Icc a b) : ‖u' r‖ ^ 2 ≤ M ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u' r), hM_ge r (hab_sub hr)]) (hM_ge r (hab_sub hr))
      have hdiff := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ (hu' r (hab_sub hr)).mono hab_sub)
        (fun r hr ↦ (hu''_bound r (hab_sub hr)).trans (mul_le_mul_of_nonneg_left (hsq r hr)
          hC_pos.le))
        ht₀_ab hs
      have hst : ‖s - t₀‖ ≤ L := by
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        exact ⟨by linarith [hs.2, ht₀_ab.1, hba], by linarith [hs.1, ht₀_ab.2, hba]⟩
      have hsub_le : ‖u' s - u' t₀‖ ≤ M / 2 := by
        calc ‖u' s - u' t₀‖ ≤ (C_Γ * M ^ 2) * ‖s - t₀‖ := hdiff
          _ ≤ (C_Γ * M ^ 2) * L := mul_le_mul_of_nonneg_left hst (by positivity)
          _ ≤ (C_Γ * M ^ 2) * (1 / (2 * C_Γ * M)) :=
              mul_le_mul_of_nonneg_left hL_inv (by positivity)
          _ = M / 2 := by field_simp [hC_pos.ne', hM_pos.ne']
      linarith [norm_sub_norm_le (u' t₀) (u' s), norm_sub_rev (u' s) (u' t₀)]
    let h : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * @inner ℝ _ _ (u s) (u s)
    let h' : ℝ → ℝ := fun s ↦ @inner ℝ _ _ (u s) (u' s)
    let h'' : ℝ → ℝ := fun s ↦ ‖u' s‖ ^ 2 + @inner ℝ _ _ (u s) (u'' s)
    have hh_d : ∀ s ∈ Icc a b, HasDerivWithinAt h (h' s) (Icc a b) s := fun s hs ↦ by
      have hid := HasDerivWithinAt.inner ℝ
        ((hu s (hab_sub hs)).mono hab_sub) ((hu s (hab_sub hs)).mono hab_sub)
      refine (hid.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      dsimp [h']; rw [real_inner_comm (u' s) (u s)]; ring
    have hh'_d : ∀ s ∈ Icc a b, HasDerivWithinAt h' (h'' s) (Icc a b) s := fun s hs ↦
      (HasDerivWithinAt.inner ℝ ((hu s (hab_sub hs)).mono hab_sub)
        ((hu' s (hab_sub hs)).mono hab_sub)).congr_deriv
        (by rw [real_inner_self_eq_norm_sq, add_comm])
    have hh_cont : ContinuousOn h (Icc a b) := fun s hs ↦ (hh_d s hs).continuousWithinAt
    have hh'_cont : ContinuousOn h' (Icc a b) := fun s hs ↦ (hh'_d s hs).continuousWithinAt
    have hh''_ge : ∀ s ∈ Icc a b, M ^ 2 / 8 ≤ h'' s := fun s hs ↦ by
      have h12 : r_w * C_Γ < 1 / 12 := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * C_Γ)] at hr_small; linarith
      have hcs : |@inner ℝ _ _ (u s) (u'' s)| ≤ (1 / 2 : ℝ) * ‖u' s‖ ^ 2 := by
        calc |@inner ℝ _ _ (u s) (u'' s)| ≤ ‖u s‖ * ‖u'' s‖ := abs_real_inner_le_norm _ _
          _ ≤ r_w * (C_Γ * ‖u' s‖ ^ 2) := mul_le_mul (hu_bound s (hab_sub hs)).le
              (hu''_bound s (hab_sub hs)) (norm_nonneg _) hr_pos.le
          _ = (r_w * C_Γ) * ‖u' s‖ ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) * ‖u' s‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hsq : (M / 2) ^ 2 ≤ ‖u' s‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u' s), hvel_half s hs]) (hvel_half s hs)
      dsimp [h'']; linarith [neg_le_of_abs_le hcs]
    let m : ℝ := (a + b) / 2
    have hm_ab : m ∈ Icc a b := by
      dsimp [m]; exact ⟨by linarith [hba, hL_pos], by linarith [hba, hL_pos]⟩
    have hm_nn : 0 ≤ h m := mul_nonneg (by norm_num) real_inner_self_nonneg
    have hpt_lt (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : h z < (1 / 2 : ℝ) * r_w ^ 2 := by
      dsimp [h]; rw [real_inner_self_eq_norm_sq]
      exact mul_lt_mul_of_pos_left
        (sq_lt_sq' (by linarith [norm_nonneg (u z), hu_bound z hz]) (hu_bound z hz)) (by norm_num)
    have hmono_lin : MonotoneOn (fun s ↦ h' s - (M ^ 2 / 8) * s) (Icc a b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ h'' s - M ^ 2 / 8) (convex_Icc a b)
        (hh'_cont.sub (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hd : HasDerivWithinAt (fun t ↦ h' t - (M ^ 2 / 8) * t) (h'' s - M ^ 2 / 8)
              (Ioo a b) s :=
            (((hh'_d s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self).sub
              ((hasDerivWithinAt_id s _).const_mul (M ^ 2 / 8))).congr_deriv (by ring)
          simpa only [interior_Icc] using hd)
        (fun s hs ↦ by rw [interior_Icc] at hs; linarith [hh''_ge s (Ioo_subset_Icc_self hs)])
    have hquad : M ^ 2 * L ^ 2 / 64 < (1 / 2 : ℝ) * r_w ^ 2 := by
      rcases le_total 0 (h' m) with hm0 | hm0
      · have hmon_h : MonotoneOn (fun s ↦ h s - (M ^ 2 / 16) * (s - m) ^ 2) (Icc m b) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ h' s - (M ^ 2 / 8) * (s - m))
            (convex_Icc m b)
            ((hh_cont.mono (Icc_subset_Icc_left hm_ab.1)).sub
              (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              have hd1 := (hh_d s ⟨hm_ab.1.trans hs.1.le, hs.2.le⟩).mono
                (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hm_ab.1))
              have hd2 := (((hasDerivWithinAt_id s (Ioo m b)).sub_const m).pow 2).const_mul
                (M ^ 2 / 16)
              have hd : HasDerivWithinAt (fun t ↦ h t - (M ^ 2 / 16) * (t - m) ^ 2)
                  (h' s - (M ^ 2 / 8) * (s - m)) (Ioo m b) s :=
                (hd1.sub hd2).congr_deriv (by norm_num; ring)
              simpa only [interior_Icc] using hd)
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              linarith [hmono_lin hm_ab ⟨hm_ab.1.trans hs.1.le, hs.2.le⟩ hs.1.le])
        have hle := hmon_h ⟨le_rfl, hm_ab.2⟩ ⟨hm_ab.2, le_rfl⟩ hm_ab.2
        have hbm : b - m = L / 2 := by dsimp [m]; linarith
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, sub_zero, hbm] at hle
        linarith [hpt_lt b hb]
      · have hanti_h : AntitoneOn (fun s ↦ h s - (M ^ 2 / 16) * (m - s) ^ 2) (Icc a m) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ h' s + (M ^ 2 / 8) * (m - s))
            (convex_Icc a m)
            ((hh_cont.mono (Icc_subset_Icc_right hm_ab.2)).sub
              (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)))
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              have hd1 := (hh_d s ⟨hs.1.le, hs.2.le.trans hm_ab.2⟩).mono
                (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hm_ab.2))
              have hd2 := (((hasDerivWithinAt_const s (Ioo a m) m).sub
                (hasDerivWithinAt_id s (Ioo a m))).pow 2).const_mul (M ^ 2 / 16)
              have hd : HasDerivWithinAt (fun t ↦ h t - (M ^ 2 / 16) * (m - t) ^ 2)
                  (h' s + (M ^ 2 / 8) * (m - s)) (Ioo a m) s :=
                (hd1.sub hd2).congr_deriv (by norm_num; ring)
              simpa only [interior_Icc] using hd)
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              linarith [hmono_lin ⟨hs.1.le, hs.2.le.trans hm_ab.2⟩ hm_ab hs.2.le])
        have hle := hanti_h ⟨le_rfl, hm_ab.1⟩ ⟨hm_ab.1, le_rfl⟩ hm_ab.1
        have hma : m - a = L / 2 := by dsimp [m]; linarith
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, sub_zero, hma] at hle
        linarith [hpt_lt a ha]
    have hML_lt : M * L < 6 * r_w := by
      have hsq : (M * L) ^ 2 < (6 * r_w) ^ 2 := by
        calc (M * L) ^ 2 = 64 * (M ^ 2 * L ^ 2 / 64) := by ring
          _ < 64 * ((1 / 2 : ℝ) * r_w ^ 2) := by linarith
          _ < (6 * r_w) ^ 2 := by nlinarith [hr_pos]
      nlinarith [mul_pos hM_pos hL_pos]
    have hL_eq : L = 1 / 2 := by
      refine min_eq_left ?_
      by_contra hlt
      push Not at hlt
      dsimp [L] at hML_lt
      have hML_simp : M * (1 / (2 * C_Γ * M)) = 1 / (2 * C_Γ) := by
        field_simp; exact div_self hM_pos.ne'
      rw [min_eq_right hlt.le, hML_simp] at hML_lt
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * C_Γ)] at hr_small
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * C_Γ)] at hML_lt
      linarith
    rw [hL_eq] at hML_lt
    intro t ht; exact (hM_ge t ht).trans_lt (by linarith)

private lemma exists_christoffel_euclidean_bound {n : ℕ}
    (eE : F ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (c : NormalChart g p e) :
    ∃ C_Γ > 0, ∃ r_c > 0, r_c * C_Γ ≤ 1 / 48 ∧
      (∀ z : F, ‖eE z‖ ≤ r_c → z ∈ Metric.ball (0 : F) c.radius) ∧
      (∀ z : F, ‖eE z‖ ≤ r_c → ∀ u : F,
        ‖eE (christoffelSecondKind c.metricAt z u u)‖ ≤ C_Γ * ‖eE u‖ ^ 2) := by
  let eEC := eE.toContinuousLinearMap
  let eES := eE.symm.toContinuousLinearMap
  let r₀ : ℝ := (c.radius / 2) / (‖eES‖ + 1)
  have hr₀_pos : 0 < r₀ := div_pos (half_pos c.radius_pos) (by positivity)
  let K₀ : Set F := eE.symm '' Metric.closedBall 0 r₀
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀).image eE.symm.continuous
  have hK₀_sub : K₀ ⊆ Metric.ball (0 : F) c.radius := by
    rintro z ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖eE.symm y‖ ≤ ‖eES‖ * ‖y‖ := eES.le_opNorm y
      _ ≤ ‖eES‖ * r₀ := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ < (‖eES‖ + 1) * r₀ := mul_lt_mul_of_pos_right (lt_add_one _) hr₀_pos
      _ = c.radius / 2 := by dsimp [r₀]; field_simp
      _ < c.radius := half_lt_self c.radius_pos
  have hΓ_cont : ContinuousOn (christoffelSecondKind c.metricAt) K₀ := fun z hz ↦
    (contDiffAt_christoffelSecondKind (n := 0) (c.contDiffAt_metricAt (hK₀_sub hz)) (by simp)
      (c.nondegenerate_metricAt (hK₀_sub hz))).continuousAt.continuousWithinAt
  obtain ⟨M_Γ, hM_Γ⟩ := hK₀_comp.exists_bound_of_continuousOn hΓ_cont
  let C_Γ : ℝ := max (‖eEC‖ * max M_Γ 0 * ‖eES‖ ^ 2) 1
  have hC_pos : 0 < C_Γ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r_c : ℝ := min r₀ (1 / (48 * C_Γ))
  have hrc_pos : 0 < r_c := lt_min hr₀_pos (by positivity)
  have hrc_ball : ∀ z : F, ‖eE z‖ ≤ r_c → z ∈ K₀ := fun z hz ↦
    ⟨eE z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz.trans (min_le_left _ _),
      eE.symm_apply_apply z⟩
  refine ⟨C_Γ, hC_pos, r_c, hrc_pos, ?_, fun z hz ↦ hK₀_sub (hrc_ball z hz), fun z hz u ↦ ?_⟩
  · have h2 : r_c ≤ 1 / (48 * C_Γ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 48 * C_Γ)] at h2; linarith
  · have hM0 : ‖christoffelSecondKind c.metricAt z‖ ≤ max M_Γ 0 :=
      (hM_Γ z (hrc_ball z hz)).trans (le_max_left _ _)
    have hu : ‖u‖ ≤ ‖eES‖ * ‖eE u‖ := by
      simpa [eES, eE.symm_apply_apply] using eES.le_opNorm (eE u)
    calc ‖eE (christoffelSecondKind c.metricAt z u u)‖
        ≤ ‖eEC‖ * ‖christoffelSecondKind c.metricAt z u u‖ := eEC.le_opNorm _
      _ ≤ ‖eEC‖ * (‖christoffelSecondKind c.metricAt z‖ * ‖u‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
            (norm_nonneg _)
      _ ≤ ‖eEC‖ * (max M_Γ 0 * (‖eES‖ * ‖eE u‖) * (‖eES‖ * ‖eE u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hM0 hu (norm_nonneg _)
            (le_max_right _ _)) hu (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = (‖eEC‖ * max M_Γ 0 * ‖eES‖ ^ 2) * ‖eE u‖ ^ 2 := by ring
      _ ≤ C_Γ * ‖eE u‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

omit [FiniteDimensional ℝ F] in
private lemma exists_radius_of_continuousAt_prod {n : ℕ}
    (eE : F ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {U : Set (F × F)} (hU : IsOpen U)
    (hU0 : ((0 : F), (0 : F)) ∈ U) {f : F × F → F}
    (hf : ContinuousAt f ((0 : F), (0 : F))) (hf0 : f ((0 : F), (0 : F)) = 0)
    {B : ℝ} (hB : 0 < B) :
    ∃ r > 0, ∀ x y : F, ‖eE x‖ < r → ‖eE y‖ < r → (x, y) ∈ U ∧ ‖eE (f (x, y))‖ < B := by
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F × F := Prod.map eE.symm eE.symm
  have hg_cont : Continuous g := eE.symm.continuous.prodMap eE.symm.continuous
  have hg0 : g (0, 0) = ((0 : F), (0 : F)) := by simp [g]
  have hU_mem : g ⁻¹' U ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))) :=
    (hU.preimage hg_cont).mem_nhds (by simpa [hg0] using hU0)
  have hf_cont : ContinuousAt (fun q ↦ ‖eE (f (g q))‖)
      ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))) := by
    have hf' : ContinuousAt (fun p : F × F ↦ ‖eE (f p)‖) (g (0, 0)) := by
      rw [hg0]; exact (eE.continuous.continuousAt.comp hf).norm
    exact hf'.comp hg_cont.continuousAt
  have hB_mem : {q | ‖eE (f (g q))‖ < B} ∈
      𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))) :=
    hf_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa [hg0, hf0, map_zero] using hB))
  rw [nhds_prod_eq] at hU_mem hB_mem
  obtain ⟨s₁, hs₁, t₁, ht₁, hst₁⟩ := Filter.mem_prod_iff.mp hU_mem
  obtain ⟨s₂, hs₂, t₂, ht₂, hst₂⟩ := Filter.mem_prod_iff.mp hB_mem
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs₁ hs₂)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht₁ ht₂)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x y hx hy ↦ ?_⟩
  have hx' : eE x ∈ s₁ ∩ s₂ :=
    hball₁ (by simpa [Metric.mem_ball, dist_zero_right] using hx.trans_le (min_le_left _ _))
  have hy' : eE y ∈ t₁ ∩ t₂ :=
    hball₂ (by simpa [Metric.mem_ball, dist_zero_right] using hy.trans_le (min_le_right _ _))
  have hxy : g (eE x, eE y) = (x, y) := by simp [g]
  have hUxy : g (eE x, eE y) ∈ U := hst₁ ⟨hx'.1, hy'.1⟩
  have hBxy : ‖eE (f (g (eE x, eE y)))‖ < B := hst₂ ⟨hx'.2, hy'.2⟩
  rw [hxy] at hUxy hBxy
  exact ⟨hUxy, hBxy⟩

/-- **Existence of a Whitehead convex normal ball.** Around `p`, there exist a Euclidean radius
`r_w > 0` (for `eE : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F))`) and an open
neighborhood `W ≤ c.nbhd` of `p` corresponding to `B := {z : F | ‖eE z‖ < r_w}` such that:
1. `coordLog c` is `C^∞` on `B ×ˢ B`, with `coordExp c x (coordLog c x y) = y`,
   `coordLog c x x = 0`, `coordLog c 0 y = y`, and `(x, coordLog c x y)` in `expDomain`.
2. Every Euclidean subball `{z | ‖eE z‖ < δ}` (`0 < δ ≤ r_w`) is geodesically convex along radial
   geodesics `t ↦ coordExp c x (t • coordLog c x y)`.
3. Every `g`-geodesic `γ` on `[0, 1]` lying inside `W` with endpoints corresponding to `x, y ∈ B`
   coincides with the radial exponential segment `t ↦ coordExp c x (t • coordLog c x y)`. -/
theorem exists_whitehead_ball [I.Boundaryless] [T2Space M] (c : NormalChart g p e) :
    let eE : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
      ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
    ∃ r_w > 0,
      let B : Set F := {z : F | ‖eE z‖ < r_w}
      ∃ hB : ∀ z ∈ B, z ∈ Metric.ball (0 : F) c.radius,
        ∃ W : Opens M, p ∈ W ∧ W ≤ c.nbhd ∧
          (∀ x : F, x ∈ B ↔
            ∃ hx : x ∈ Metric.ball (0 : F) c.radius, (c.toDiffeomorph ⟨x, hx⟩ : M) ∈ W) ∧
          ContDiffOn ℝ ∞ (fun q : F × F ↦ coordLog c q.1 q.2) (B ×ˢ B) ∧
          (∀ x ∈ B, ∀ y ∈ B,
            coordExp c x (coordLog c x y) = y ∧ coordLog c x x = 0 ∧ coordLog c 0 y = y) ∧
          (∀ (x : F) (hx : x ∈ B) (y : F) (_hy : y ∈ B),
            ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hB x hx⟩ : c.ballOpens)).symm
              ((NormedSpace.fromTangentSpace x).symm (coordLog c x y))) ∈
              c.pullbackMetric.expDomain ⟨x, hB x hx⟩) ∧
          (∀ δ ∈ Ioc (0 : ℝ) r_w, ∀ x y : F, ‖eE x‖ < δ → ‖eE y‖ < δ →
            ∀ t ∈ Icc (0 : ℝ) 1, ‖eE (coordExp c x (t • coordLog c x y))‖ < δ) ∧
          (∀ (γ : ℝ → M) (x y : F) (hx : x ∈ B) (hy : y ∈ B),
            (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W) →
            g.IsPseudoGeodesicCurveOn γ (Icc (0 : ℝ) 1) →
            γ 0 = (c.toDiffeomorph ⟨x, hB x hx⟩ : M) →
            γ 1 = (c.toDiffeomorph ⟨y, hB y hy⟩ : M) →
            ∀ t ∈ Icc (0 : ℝ) 1,
              ∃ hγt : coordExp c x (t • coordLog c x y) ∈ Metric.ball (0 : F) c.radius,
                γ t = (c.toDiffeomorph ⟨coordExp c x (t • coordLog c x y), hγt⟩ : M)) := by
  intro eE
  obtain ⟨S, T, hS_open, hT_open, hS0, hT0, _, hS_dom, hS_cd, hT_cd, hlog_exp, hexp_log,
    hlog_self, hlog_zero⟩ := c.exists_coordExpLog_nbhd
  obtain ⟨C_Γ, hC_pos, r_c, hrc_pos, hrc_small48, hrc_ball, hΓ_quad⟩ :=
    exists_christoffel_euclidean_bound eE c
  obtain ⟨r_e, hre_pos, hre_sub⟩ := exists_radius_of_continuousAt_prod eE hS_open hS0
    (f := fun q : F × F ↦ coordExp c q.1 q.2)
    (contDiffAt_snd.comp ((0 : F), (0 : F))
      (hS_cd.contDiffAt (hS_open.mem_nhds hS0))).continuousAt
    (c.coordExp_zero_vel 0) hrc_pos
  obtain ⟨r_w0, hrw0_pos, hrw0_sub⟩ := exists_radius_of_continuousAt_prod eE hT_open hT0
    (f := fun q : F × F ↦ coordLog c q.1 q.2)
    (hT_cd.contDiffAt (hT_open.mem_nhds hT0)).continuousAt
    (hlog_self 0 hS0) hre_pos
  let r_w : ℝ := min r_w0 (min (r_c / 2) (min (r_e / 12) (1 / (24 * C_Γ))))
  have hrw_pos : 0 < r_w :=
    lt_min hrw0_pos (lt_min (half_pos hrc_pos) (lt_min (by positivity) (by positivity)))
  have hrw_lt_rc : r_w < r_c :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrc_pos))
  have hrw_le_re12 : 12 * r_w ≤ r_e := by
    have h1 : r_w ≤ r_e / 12 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hrw_small : r_w < 1 / (12 * C_Γ) := by
    have h1 : r_w ≤ 1 / (24 * C_Γ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact h1.trans_lt (div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith))
  have hBB_tgt : ∀ x y : F, ‖eE x‖ < r_w → ‖eE y‖ < r_w →
      (x, y) ∈ T ∧ ‖eE (coordLog c x y)‖ < r_e := fun x y hx hy ↦
    hrw0_sub x y (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _))
  have hrw_re : r_w < r_e := by linarith
  have hrc_small : r_c * C_Γ ≤ 1 := by linarith
  let B : Set F := {z : F | ‖eE z‖ < r_w}
  have hB : ∀ z ∈ B, z ∈ Metric.ball (0 : F) c.radius := fun z hz ↦
    hrc_ball z ((show ‖eE z‖ < r_w from hz).le.trans hrw_lt_rc.le)
  let B_open : Opens c.ballOpens :=
    ⟨{x : c.ballOpens | (x : F) ∈ B},
      isOpen_lt (eE.continuous.comp continuous_subtype_val).norm continuous_const⟩
  let W : Opens M :=
    ⟨Subtype.val '' (c.toDiffeomorph '' (B_open : Set c.ballOpens)),
      c.nbhd.isOpen.isOpenMap_subtype_val _
        ((c.toDiffeomorph.toHomeomorph.isOpen_image).mpr B_open.isOpen)⟩
  have hpW : p ∈ W := ⟨c.toDiffeomorph c.zeroPt,
    ⟨c.zeroPt, by simpa [B, B_open, map_zero] using hrw_pos, rfl⟩, c.toDiffeomorph_zero⟩
  have hW_le : W ≤ c.nbhd := fun _ ⟨q, _, hm⟩ ↦ hm ▸ q.2
  have hW_iff : ∀ x : F, x ∈ B ↔
      ∃ hx : x ∈ Metric.ball (0 : F) c.radius, (c.toDiffeomorph ⟨x, hx⟩ : M) ∈ W := by
    intro x; refine ⟨fun hxB ↦ ⟨hB x hxB, ⟨c.toDiffeomorph ⟨x, hB x hxB⟩,
      ⟨⟨x, hB x hxB⟩, hxB, rfl⟩, rfl⟩⟩, fun ⟨hx, q, ⟨x', hx'B, hqx'⟩, hqm⟩ ↦ ?_⟩
    have hinj : (⟨x, hx⟩ : c.ballOpens) = x' :=
      c.toDiffeomorph.injective (Subtype.ext (hqm.symm.trans (congrArg Subtype.val hqx'.symm)))
    rw [show x = (x' : F) from congrArg Subtype.val hinj]
    exact hx'B
  have hlog_cd : ContDiffOn ℝ ∞ (fun q : F × F ↦ coordLog c q.1 q.2) (B ×ˢ B) :=
    hT_cd.mono fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ (hBB_tgt x y hx hy).1
  have hlog_props : ∀ x ∈ B, ∀ y ∈ B,
      coordExp c x (coordLog c x y) = y ∧ coordLog c x x = 0 ∧ coordLog c 0 y = y :=
    fun x hx y hy ↦ ⟨hexp_log x y (hBB_tgt x y hx hy).1,
      hlog_self x (hre_sub x 0 (lt_trans hx hrw_re) (by simpa using hre_pos)).1,
      hlog_zero y (hB y hy) (hre_sub 0 y (by simpa using hre_pos) (lt_trans hy hrw_re)).1⟩
  have hdom : ∀ (x : F) (hx : x ∈ B) (y : F) (_hy : y ∈ B),
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hB x hx⟩ : c.ballOpens)).symm
        ((NormedSpace.fromTangentSpace x).symm (coordLog c x y))) ∈
        c.pullbackMetric.expDomain ⟨x, hB x hx⟩ := fun x hx y hy ↦ by
    have hsrc : (x, coordLog c x y) ∈ S :=
      (hre_sub x (coordLog c x y) (lt_trans hx hrw_re) (hBB_tgt x y hx hy).2).1
    exact hS_dom x (hB x hx) (coordLog c x y) hsrc
  have hconv_sub : ∀ δ ∈ Ioc (0 : ℝ) r_w, ∀ x y : F, ‖eE x‖ < δ → ‖eE y‖ < δ →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖eE (coordExp c x (t • coordLog c x y))‖ < δ := by
    intro δ hδ x y hx hy t ht
    have hxB : x ∈ B := hx.trans_le hδ.2
    have hyB : y ∈ B := hy.trans_le hδ.2
    have htv_re : ∀ s ∈ Icc (0 : ℝ) 1,
        (x, s • coordLog c x y) ∈ S ∧ ‖eE (coordExp c x (s • coordLog c x y))‖ < r_c :=
      fun s hs ↦ hre_sub x (s • coordLog c x y) (lt_trans hxB hrw_re) (by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt
          (by simpa using (hBB_tgt x y hxB hyB).2))
    let v_dom : TangentSpace 𝓘(ℝ, F) (⟨x, hB x hxB⟩ : c.ballOpens) :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hB x hxB⟩ : c.ballOpens)).symm
        ((NormedSpace.fromTangentSpace x).symm (coordLog c x y))
    obtain ⟨hfrom, hB_cd, hval, _⟩ := c.radialCoordExp_geodesic (hB x hxB) (hdom x hxB y hyB)
    let γ_B := c.pullbackMetric.maximalPseudoGeodesic ⟨x, hB x hxB⟩ v_dom
    obtain ⟨_, hB_ode⟩ := c.pullbackMetric_geodesic_ode zero_lt_one hfrom.isPseudoGeodesicCurveOn
    let γ_F : ℝ → F := fun s ↦ coordExp c x (s • coordLog c x y)
    have hdw_eq : EqOn (derivWithin (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1))
        (derivWithin γ_F (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := fun r hr ↦
      derivWithin_congr hval (hval r hr)
    have hγF_cd : ContDiffOn ℝ 2 γ_F (Icc (0 : ℝ) 1) :=
      hB_cd.congr fun s hs ↦ (hval s hs).symm
    have hγF_ode : ∀ s ∈ Icc (0 : ℝ) 1,
        derivWithin (derivWithin γ_F (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s +
          christoffelSecondKind c.metricAt (γ_F s) (derivWithin γ_F (Icc (0 : ℝ) 1) s)
            (derivWithin γ_F (Icc (0 : ℝ) 1) s) = 0 := fun s hs ↦ by
      have h1 := hB_ode s hs
      rw [derivWithin_congr hdw_eq (hdw_eq hs), hdw_eq hs, hval s hs] at h1; exact h1
    obtain ⟨hu_d, hu'_d, _, hu''_b⟩ := geodesic_euclidean_derivatives eE c hγF_cd hγF_ode
      hΓ_quad (fun s hs ↦ (htv_re s hs).2.le)
    exact convex_energy_ball_of_bound hrc_pos.le hrc_small hu_d hu'_d
      (fun s hs ↦ (htv_re s hs).2.le) hu''_b hδ.1
      (by simpa [γ_F, zero_smul] using hx)
      (by simpa [γ_F, one_smul, (hlog_props x hxB y hyB).1] using hy) t ht
  have huniq : ∀ (γ : ℝ → M) (x y : F) (hx : x ∈ B) (hy : y ∈ B),
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W) →
      g.IsPseudoGeodesicCurveOn γ (Icc (0 : ℝ) 1) →
      γ 0 = (c.toDiffeomorph ⟨x, hB x hx⟩ : M) →
      γ 1 = (c.toDiffeomorph ⟨y, hB y hy⟩ : M) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ hγt : coordExp c x (t • coordLog c x y) ∈ Metric.ball (0 : F) c.radius,
          γ t = (c.toDiffeomorph ⟨coordExp c x (t • coordLog c x y), hγt⟩ : M) := by
    intro γ x y hx hy hγW hgeo hγ0 hγ1
    obtain ⟨hgeo_B, hF_cd, hval, hode⟩ := c.coordGeodesic_lift zero_lt_one
      (fun t ht ↦ hW_le (hγW t ht)) hgeo
    let γ_B : ℝ → c.ballOpens := fun t ↦
      if ht : t ∈ Icc (0 : ℝ) 1 then c.toDiffeomorph.symm ⟨γ t, hW_le (hγW t ht)⟩ else c.zeroPt
    let γ_F : ℝ → F := Subtype.val ∘ γ_B
    have hγF_B : ∀ t ∈ Icc (0 : ℝ) 1, ‖eE (γ_F t)‖ < r_w := fun t ht ↦
      (hW_iff _).mpr ⟨(γ_B t).2, by
        dsimp only [γ_F, Function.comp_apply]; rw [Subtype.eta, hval t ht]; exact hγW t ht⟩
    obtain ⟨hu_d, hu'_d, hu'_cont, hu''_b⟩ := geodesic_euclidean_derivatives eE c hF_cd hode
      hΓ_quad (fun t ht ↦ (hγF_B t ht).le.trans hrw_lt_rc.le)
    have hspeed := convex_energy_speed_bound hrw_pos hC_pos hrw_small hu_d hu'_d hu'_cont
      hγF_B hu''_b
    have hγB_0 : γ_B 0 = ⟨x, hB x hx⟩ :=
      c.toDiffeomorph.injective (Subtype.ext ((hval 0 ⟨le_rfl, zero_le_one⟩).trans hγ0))
    have hγB_1 : γ_B 1 = ⟨y, hB y hy⟩ :=
      c.toDiffeomorph.injective (Subtype.ext ((hval 1 ⟨zero_le_one, le_rfl⟩).trans hγ1))
    let v_init_F : F := derivWithin γ_F (Icc (0 : ℝ) 1) 0
    have hsrc0 : (x, v_init_F) ∈ S :=
      (hre_sub x v_init_F (lt_trans hx hrw_re)
        ((hspeed 0 ⟨le_rfl, zero_le_one⟩).trans_le (by linarith [hrw_le_re12]))).1
    have hv₀_dom : ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hB x hx⟩ : c.ballOpens)).symm
        ((NormedSpace.fromTangentSpace x).symm v_init_F)) ∈
        c.pullbackMetric.expDomain ⟨x, hB x hx⟩ :=
      hS_dom x (hB x hx) v_init_F hsrc0
    obtain ⟨hη_from, _, hη_val, _⟩ := c.radialCoordExp_geodesic (hB x hx) hv₀_dom
    let η_B := c.pullbackMetric.maximalPseudoGeodesic ⟨x, hB x hx⟩
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hB x hx⟩ : c.ballOpens)).symm
        ((NormedSpace.fromTangentSpace x).symm v_init_F))
    have hvel_lift_eq : curveVelocityLiftWithin 𝓘(ℝ, F) γ_B (Icc (0 : ℝ) 1) 0 =
        curveVelocityLiftWithin 𝓘(ℝ, F) η_B (Icc (0 : ℝ) 1) 0 := by
      have hleft : (curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc (0 : ℝ) 1) 0 : F) = v_init_F :=
        c.curveVelocityWithin_ballOpens_coe
          ((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl, zero_le_one⟩)
          (hgeo_B.mdifferentiableOn 0 ⟨le_rfl, zero_le_one⟩)
      have hheq {a b : c.ballOpens} (h : a = b) (w : TangentSpace 𝓘(ℝ, F) a)
          (w' : TangentSpace 𝓘(ℝ, F) b)
          (hw : NormedSpace.fromTangentSpace (a : F)
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) a w) =
            NormedSpace.fromTangentSpace (b : F)
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) b w')) : HEq w w' := by
        subst h
        exact heq_of_eq ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) a).injective
          ((NormedSpace.fromTangentSpace (a : F)).injective hw))
      rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply]
      have hγ_init :
          (⟨γ_B 0, curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc (0 : ℝ) 1) 0⟩ :
              TotalSpace F (TangentSpace 𝓘(ℝ, F))) =
            ⟨⟨x, hB x hx⟩,
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hB x hx⟩ : c.ballOpens)).symm
                ((NormedSpace.fromTangentSpace x).symm v_init_F)⟩ := by
        refine TotalSpace.ext hγB_0 (hheq hγB_0 _ _ ?_)
        change NormedSpace.fromTangentSpace ((γ_B 0 : c.ballOpens) : F)
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (γ_B 0)
              (curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc (0 : ℝ) 1) 0)) =
          NormedSpace.fromTangentSpace x
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hB x hx⟩ : c.ballOpens)
              ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hB x hx⟩ : c.ballOpens)).symm
                ((NormedSpace.fromTangentSpace x).symm v_init_F)))
        rw [NormedSpace.fromTangentSpace_apply, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply, tangentSpaceOpenEquiv_apply, hleft]
      exact hγ_init.trans hη_from.initial_eq.symm
    have hlift_γ := (c.pullbackMetric.isMIntegralCurveOn_curveVelocityLiftWithin_iff
      (uniqueDiffOn_Icc zero_lt_one) hgeo_B.contMDiffOn).2 hgeo_B
    have hlift_η := (c.pullbackMetric.isMIntegralCurveOn_curveVelocityLiftWithin_iff
      (uniqueDiffOn_Icc zero_lt_one) hη_from.isPseudoGeodesicCurveOn.contMDiffOn).2
      hη_from.isPseudoGeodesicCurveOn
    have heq_B : EqOn γ_B η_B (Icc (0 : ℝ) 1) := fun t ht ↦ by
      have hpr := congrArg TotalSpace.proj <|
        hlift_γ.eqOn_of_isPreconnected hlift_η isPreconnected_Icc ⟨le_rfl, zero_le_one⟩
          (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
          (fun _ _ ↦ c.pullbackMetric.contMDiff_one_geodesicSpray.contMDiffAt) hvel_lift_eq ht
      simpa only [curveVelocityLiftWithin_proj] using hpr
    have hexp_1 : coordExp c x v_init_F = y := by
      have h1 := congrArg Subtype.val (heq_B ⟨zero_le_one, le_rfl⟩)
      rw [hγB_1, hη_val 1 ⟨zero_le_one, le_rfl⟩, one_smul] at h1; exact h1.symm
    have hv_log : v_init_F = coordLog c x y := by
      have hleft := hlog_exp x v_init_F hsrc0
      rw [hexp_1] at hleft
      exact hleft.symm
    intro t ht
    refine ⟨hB _ (hconv_sub r_w ⟨hrw_pos, le_rfl⟩ x y hx hy t ht), ?_⟩
    rw [← hval t ht]
    refine congrArg (fun q : c.ballOpens ↦ (c.toDiffeomorph q : M)) (Subtype.ext ?_)
    have hrt := congrArg Subtype.val (heq_B ht)
    rw [hη_val t ht, hv_log] at hrt
    exact hrt
  exact ⟨r_w, hrw_pos, hB, W, hpW, hW_le, hW_iff, hlog_cd, hlog_props, hdom, hconv_sub, huniq⟩

/-- **Geodesic null equivalence in a Whitehead convex normal ball.** For points `x, y` inside a
Whitehead normal ball `W` such that the radial geodesic from `x` to `y` stays in `W`, `x ≠ y` and
`coordWorldSq c x y = 0` holds iff `c.toDiffeomorph x` and `c.toDiffeomorph y` are connected by a
null geodesic staying inside `W` with nonzero tangent velocity. -/
theorem coordWorldSq_eq_zero_iff
    (c : NormalChart g p e) {W : Opens M} {x y : F}
    (hx : x ∈ Metric.ball (0 : F) c.radius) (hy : y ∈ Metric.ball (0 : F) c.radius)
    (hv : ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hx⟩ : c.ballOpens)).symm
      ((NormedSpace.fromTangentSpace x).symm (coordLog c x y))) ∈
      c.pullbackMetric.expDomain ⟨x, hx⟩)
    (hexp : coordExp c x (coordLog c x y) = y)
    (hself : coordLog c x x = 0)
    (hsegW : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ hγt : coordExp c x (t • coordLog c x y) ∈ Metric.ball (0 : F) c.radius,
        (c.toDiffeomorph ⟨coordExp c x (t • coordLog c x y), hγt⟩ : M) ∈ W)
    (huniq : ∀ γ : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W) →
      g.IsPseudoGeodesicCurveOn γ (Icc (0 : ℝ) 1) →
      γ 0 = (c.toDiffeomorph ⟨x, hx⟩ : M) → γ 1 = (c.toDiffeomorph ⟨y, hy⟩ : M) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ hγt : coordExp c x (t • coordLog c x y) ∈ Metric.ball (0 : F) c.radius,
          γ t = (c.toDiffeomorph ⟨coordExp c x (t • coordLog c x y), hγt⟩ : M)) :
    (x ≠ y ∧ coordWorldSq c x y = 0) ↔
      ∃ γ : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W) ∧
        g.IsPseudoGeodesicCurveOn γ (Icc (0 : ℝ) 1) ∧
        γ 0 = (c.toDiffeomorph ⟨x, hx⟩ : M) ∧
        γ 1 = (c.toDiffeomorph ⟨y, hy⟩ : M) ∧
        ∃ t ∈ Icc (0 : ℝ) 1,
          g (γ t) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) t)
            (curveVelocityWithin I γ (Icc (0 : ℝ) 1) t) = 0 ∧
          curveVelocityWithin I γ (Icc (0 : ℝ) 1) t ≠ 0 := by
  let x₀ : c.ballOpens := ⟨x, hx⟩
  let v₀ : TangentSpace 𝓘(ℝ, F) x₀ :=
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) x₀).symm
      ((NormedSpace.fromTangentSpace x).symm (coordLog c x y))
  let γ_B : ℝ → c.ballOpens := c.pullbackMetric.maximalPseudoGeodesic x₀ v₀
  obtain ⟨hfrom, _, hB_val, hB_energy⟩ := c.radialCoordExp_geodesic hx hv
  let η : ℝ → M := (Subtype.val ∘ c.toDiffeomorph) ∘ γ_B
  have hη_mem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ W := fun t ht ↦ by
    obtain ⟨hγt, hWmem⟩ := hsegW t ht
    have hcoe : γ_B t = ⟨coordExp c x (t • coordLog c x y), hγt⟩ := Subtype.ext (hB_val t ht)
    change (c.toDiffeomorph (γ_B t) : M) ∈ W; rwa [hcoe]
  have hη_geo : g.IsPseudoGeodesicCurveOn η (Icc (0 : ℝ) 1) := by
    have hiso := c.isLocalIsometry_val_comp_toDiffeomorph
    refine ⟨uniqueDiffOn_Icc zero_lt_one,
      (hiso.contMDiff.of_le (by simp)).comp_contMDiffOn hfrom.isPseudoGeodesicCurveOn.contMDiffOn,
      fun t ht ↦ ?_⟩
    rw [hiso.accelerationWithin_comp_eq_zero_iff
      c.pullbackMetric.isLeviCivitaConnection_leviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection (uniqueDiffOn_Icc zero_lt_one)
      hfrom.isPseudoGeodesicCurveOn.contMDiffOn ht]
    exact hfrom.isPseudoGeodesicCurveOn.accelerationWithin_eq_zero t ht
  have hη_0 : η 0 = (c.toDiffeomorph ⟨x, hx⟩ : M) := by
    change (c.toDiffeomorph (γ_B 0) : M) = _
    have h0eq : γ_B 0 = x₀ :=
      Subtype.ext ((hB_val 0 ⟨le_rfl, zero_le_one⟩).trans (by rw [zero_smul, coordExp_zero_vel]))
    rw [h0eq]
  have hη_1 : η 1 = (c.toDiffeomorph ⟨y, hy⟩ : M) := by
    change (c.toDiffeomorph (γ_B 1) : M) = _
    have h1eq : γ_B 1 = ⟨y, hy⟩ :=
      Subtype.ext ((hB_val 1 ⟨zero_le_one, le_rfl⟩).trans (by rw [one_smul, hexp]))
    rw [h1eq]
  constructor
  · rintro ⟨hxy, hsq⟩
    have hv_ne : coordLog c x y ≠ 0 := fun h0 ↦
      hxy (by have h := hexp; rw [h0, coordExp_zero_vel] at h; exact h)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0; apply hv_ne
      have h1 := congrArg (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) x₀) h0
      dsimp only [v₀] at h1
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
      have h2 := congrArg (NormedSpace.fromTangentSpace x) h1
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2
      exact h2
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hv_map := curveVelocityWithin_map (I := 𝓘(ℝ, F)) (J := I)
      (f := Subtype.val ∘ c.toDiffeomorph)
      (c.isLocalIsometry_val_comp_toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((uniqueDiffOn_Icc zero_lt_one) 0 h0_mem)
      (hfrom.isPseudoGeodesicCurveOn.mdifferentiableOn 0 h0_mem)
    have hvel0 : curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc 0 1) 0 = v₀ := by
      have hi := hfrom.initial_eq
      have hcast : ∀ (a b : c.ballOpens) (_ : a = b) (u : TangentSpace 𝓘(ℝ, F) a)
          (w : TangentSpace 𝓘(ℝ, F) b), HEq u w → (u : F) = (w : F) := by
        rintro _ _ rfl _ _ h; rw [eq_of_heq h]
      have h0eq : γ_B 0 = x₀ :=
        Subtype.ext ((hB_val 0 h0_mem).trans (by rw [zero_smul, coordExp_zero_vel]))
      exact hcast (γ_B 0) x₀ h0eq _ _ (TotalSpace.ext_iff.mp hi).2
    refine ⟨η, hη_mem, hη_geo, hη_0, hη_1, 0, h0_mem, ?_, ?_⟩
    · change g ((Subtype.val ∘ c.toDiffeomorph) (γ_B 0)) _ _ = 0
      rw [hv_map, c.isLocalIsometry_val_comp_toDiffeomorph.apply_mfderiv (γ_B 0),
        hB_energy 0 h0_mem, ← coordWorldSq_apply, hsq]
    · rw [hv_map]
      intro h0
      have hinj := (c.isLocalIsometry_val_comp_toDiffeomorph.isInvertible_mfderiv (γ_B 0)).injective
      exact hv₀_ne (hvel0 ▸ hinj (h0.trans (map_zero _).symm))
  · rintro ⟨γ, hγW, hγ_geo, hγ0, hγ1, t₀, ht₀, hnull, hne⟩
    have hγ_eq : EqOn γ η (Icc (0 : ℝ) 1) := fun t ht ↦ by
      obtain ⟨hγt, heqt⟩ := huniq γ hγW hγ_geo hγ0 hγ1 t ht
      have hB : γ_B t = ⟨coordExp c x (t • coordLog c x y), hγt⟩ := Subtype.ext (hB_val t ht)
      exact heqt.trans (congrArg (fun q : c.ballOpens ↦ (c.toDiffeomorph q : M)) hB.symm)
    have hlift := Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
      (hγ_eq.eventuallyEq_of_mem self_mem_nhdsWithin) (hγ_eq ht₀)
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply] at hlift
    have hv_map := curveVelocityWithin_map (I := 𝓘(ℝ, F)) (J := I)
      (f := Subtype.val ∘ c.toDiffeomorph)
      (c.isLocalIsometry_val_comp_toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((uniqueDiffOn_Icc zero_lt_one) t₀ ht₀)
      (hfrom.isPseudoGeodesicCurveOn.mdifferentiableOn t₀ ht₀)
    refine ⟨?_, ?_⟩
    · rintro rfl
      have hB_const : EqOn γ_B (fun _ ↦ x₀) (Icc (0 : ℝ) 1) := fun t ht ↦
        Subtype.ext ((hB_val t ht).trans (by simp [hself]; rfl))
      have hvB0 : curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc (0 : ℝ) 1) t₀ = 0 := by
        have hcoe := c.curveVelocityWithin_ballOpens_coe
          ((uniqueDiffOn_Icc zero_lt_one) t₀ ht₀)
          (hfrom.isPseudoGeodesicCurveOn.mdifferentiableOn t₀ ht₀)
        have hF_const : EqOn (Subtype.val ∘ γ_B) (fun _ ↦ x) (Icc (0 : ℝ) 1) := fun t ht ↦
          congrArg Subtype.val (hB_const ht)
        rw [derivWithin_congr hF_const (hF_const ht₀), derivWithin_fun_const, Pi.zero_apply] at hcoe
        exact hcoe
      have hcast_v : ∀ (a b : M) (_ : a = b) (u : TangentSpace I a) (w : TangentSpace I b),
          HEq u w → (u = 0 ↔ w = 0) := by rintro _ _ rfl _ _ h; rw [eq_of_heq h]
      exact hne ((hcast_v _ _ (hγ_eq ht₀) _ _ (TotalSpace.ext_iff.mp hlift).2).mpr
        (by rw [hv_map, hvB0, map_zero]))
    · have hcast : ∀ (a b : M) (_ : a = b) (u : TangentSpace I a) (w : TangentSpace I b),
          HEq u w → g a u u = g b w w := by rintro _ _ rfl _ _ h; rw [eq_of_heq h]
      have hg_eq := hcast _ _ (hγ_eq ht₀) _ _ (TotalSpace.ext_iff.mp hlift).2
      rw [← hnull, hg_eq]
      symm
      change g ((Subtype.val ∘ c.toDiffeomorph) (γ_B t₀)) _ _ = _
      rw [hv_map, c.isLocalIsometry_val_comp_toDiffeomorph.apply_mfderiv (γ_B t₀),
        hB_energy t₀ ht₀, coordWorldSq_apply]

end WhiteheadBallTheory

section MinkowskiWitness

/-- **3D Minkowski Whitehead-ball witness**: around any point `p` of `(ℝ^{2,1}, minkowskiMetric3)`
and any Minkowski frame `e` at `p`, `exists_whitehead_ball` and `coordWorldSq_eq_zero_iff` produce
an open convex normal neighborhood `W` of `p` and two distinct points joined inside `W` by a
null geodesic with `coordWorldSq c x y = 0`. -/
theorem minkowskiMetric3_whitehead_witness (p : EuclideanSpace ℝ (Fin 3))
    (e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p)
    (he : ∀ u v : EuclideanSpace ℝ (Fin 3),
      TauCeti.Manifold.minkowskiMetric3 p (e u) (e v) = minkowskiBilin3CLM u v)
    (c : NormalChart TauCeti.Manifold.minkowskiMetric3 p e) :
    ∃ (W : Opens (EuclideanSpace ℝ (Fin 3))) (x y : EuclideanSpace ℝ (Fin 3))
      (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) c.radius)
      (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) c.radius),
      p ∈ W ∧ x ≠ y ∧
        (c.toDiffeomorph ⟨x, hx⟩ : EuclideanSpace ℝ (Fin 3)) ∈ W ∧
        (c.toDiffeomorph ⟨y, hy⟩ : EuclideanSpace ℝ (Fin 3)) ∈ W ∧
        coordWorldSq c x y = 0 ∧
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
          (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W) ∧
          TauCeti.Manifold.minkowskiMetric3.IsPseudoGeodesicCurveOn γ (Icc (0 : ℝ) 1) ∧
          γ 0 = (c.toDiffeomorph ⟨x, hx⟩ : EuclideanSpace ℝ (Fin 3)) ∧
          γ 1 = (c.toDiffeomorph ⟨y, hy⟩ : EuclideanSpace ℝ (Fin 3)) ∧
          ∃ t ∈ Icc (0 : ℝ) 1,
            TauCeti.Manifold.minkowskiMetric3 (γ t)
              (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ (Icc (0 : ℝ) 1) t)
              (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ (Icc (0 : ℝ) 1) t) = 0 ∧
            curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ (Icc (0 : ℝ) 1) t ≠ 0 := by
  let eE : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨r_w, hrw_pos, hB, W, hpW, _, hW_iff, _, hlog_props, hdom, hconv_sub, huniq⟩ :=
    c.exists_whitehead_ball
  let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
  let s : ℝ := r_w / (2 * (‖eE v₀‖ + 1))
  have hs_pos : 0 < s := div_pos hrw_pos (by positivity)
  let x : EuclideanSpace ℝ (Fin 3) := 0
  let y : EuclideanSpace ℝ (Fin 3) := s • v₀
  have hxB : ‖eE x‖ < r_w := by simpa [x, map_zero] using hrw_pos
  have hyB : ‖eE y‖ < r_w := by
    rw [show y = s • v₀ from rfl, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    have h1 : ‖eE v₀‖ < ‖eE v₀‖ + 1 := lt_add_one _
    calc s * ‖eE v₀‖ < s * (‖eE v₀‖ + 1) := mul_lt_mul_of_pos_left h1 hs_pos
      _ = r_w / 2 := by dsimp [s]; field_simp
      _ < r_w := half_lt_self hrw_pos
  have hxy : x ≠ y := by
    intro h0
    have hv0 : y 0 = 0 := by rw [← h0]; simp [x]
    have hs1 : s * (1 : ℝ) = 0 := by simpa [y, v₀] using hv0
    linarith
  have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) c.radius := hB x hxB
  have hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) c.radius := hB y hyB
  have hxW : (c.toDiffeomorph ⟨x, hx⟩ : EuclideanSpace ℝ (Fin 3)) ∈ W :=
    ((hW_iff x).mp hxB).choose_spec
  have hyW : (c.toDiffeomorph ⟨y, hy⟩ : EuclideanSpace ℝ (Fin 3)) ∈ W :=
    ((hW_iff y).mp hyB).choose_spec
  have hlog0y : coordLog c x y = y := (hlog_props x hxB y hyB).2.2
  have hworld0 : coordWorldSq c x y = 0 := by
    rw [coordWorldSq_apply, hlog0y, c.metricAt_zero, he y y, minkowskiBilin3CLM_apply]
    simp [y, v₀]
  have hsegW : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ hγt : coordExp c x (t • coordLog c x y) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) c.radius,
        (c.toDiffeomorph ⟨coordExp c x (t • coordLog c x y), hγt⟩ :
          EuclideanSpace ℝ (Fin 3)) ∈ W := fun t ht ↦ by
    have hmemB := hconv_sub r_w ⟨hrw_pos, le_rfl⟩ x y hxB hyB t ht
    exact ⟨hB _ hmemB, ((hW_iff _).mp hmemB).choose_spec⟩
  have hgeo := (c.coordWorldSq_eq_zero_iff hx hy (hdom x hxB y hyB)
    (hlog_props x hxB y hyB).1 (hlog_props x hxB y hyB).2.1 hsegW
    (fun γ hγW hγ_geo hγ0 hγ1 t ht ↦ huniq γ x y hxB hyB hγW hγ_geo hγ0 hγ1 t ht)).mp
    ⟨hxy, hworld0⟩
  exact ⟨W, x, y, hx, hy, hpW, hxy, hxW, hyW, hworld0, hgeo⟩

end MinkowskiWitness

end NormalChart

end PseudoRiemannian

end
