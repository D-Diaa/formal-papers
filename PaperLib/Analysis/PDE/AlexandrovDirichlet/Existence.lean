/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.AlexandrovDirichlet.WeightedPerron

import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Existence, Uniqueness, and Stability for the Alexandrov Monge–Ampère Dirichlet Problem

Let `E` be a nontrivial finite-dimensional real inner product space equipped with its Borel
σ-algebra and Lebesgue measure `volume`, and let `Ω ⊆ E` be a nonempty bounded open convex domain
with strict supporting hyperplanes (`HasStrictSupportingHyperplanes Ω`). Building on the atomic
weighted Perron theorem (`WeightedPerron.lean`), this module establishes the full existence,
uniqueness, and stability theory for the unweighted and gradient-weighted Alexandrov Monge–Ampère
Dirichlet problems:

1. **Uniform boundary collar control**: combining `exists_affine_boundary_barriers` with the
   Alexandrov maximum principle (`ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure`)
   yields uniform oscillation bounds near every `x₀ ∈ frontier Ω` for all convex solutions whose
   unweighted Monge–Ampère mass is bounded by `M < ⊤`.
2. **Weighted Dirichlet existence**: passing from finite atomic approximations `ν_k` supported in
   `Ω` to an arbitrary finite Borel measure `ν` via Arzelà–Ascoli compactness, uniform collar
   control, and weak continuity of `weightedMongeAmpereMeasure` proves
   `exists_isWeightedAlexandrovDirichletSolution`.
3. **Unweighted Dirichlet well-posedness and stability**: specialization to `ϑ = 1` and the
   comparison principle yield existence, uniqueness on `closure Ω`, the canonical witness
   `alexandrovDirichletSol`, source-perturbation stability in `C(closure Ω)`, and simultaneous
   source-and-boundary-datum stability in `C(closure Ω)`.
4. **Non-vacuity and sharpness witnesses**: the quadratic radial potential on the unit disk in
   `ℝ²` solves `MA_u = volume.restrict Ω` with zero boundary data, whereas on the open unit square
   `(0, 1)²` (which lacks strict supporting hyperplanes) strictly concave edge data admit no
   Alexandrov Dirichlet solution.

## Main declarations

* `TauCeti.exists_nhds_barrier_of_mongeAmpereMeasure_le`: uniform boundary collar oscillation
  control under a Monge–Ampère total mass bound.
* `TauCeti.exists_isWeightedAlexandrovDirichletSolution`: existence for the gradient-weighted
  Alexandrov Monge–Ampère Dirichlet problem with general finite Borel source `ν`.
* `TauCeti.exists_isAlexandrovDirichletSolution`, `TauCeti.eqOn_of_isAlexandrovDirichletSolution`,
  `TauCeti.alexandrovDirichletSol`, `TauCeti.alexandrovDirichletSol_spec`: existence, uniqueness,
  and canonical solution operator for the unweighted Alexandrov Dirichlet problem.
* `TauCeti.tendstoUniformlyOn_of_isAlexandrovDirichletSolution_source`: uniform stability on
  `closure Ω` under vague source perturbations with uniformly bounded mass.
* `TauCeti.tendstoUniformlyOn_of_isAlexandrovDirichletSolution`: uniform stability on `closure Ω`
  under simultaneous vague source and uniform boundary-datum perturbations.
* `TauCeti.witness_unitBall_fin2_alexandrovDirichletSolution`,
  `TauCeti.witness_not_exists_alexandrovDirichletSolution_unitSquare_fin2`: positive and negative
  sharpness witnesses in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Metric Module Bornology
open scoped Topology ENNReal NNReal CompactlySupported InnerProductSpace Pointwise

namespace TauCeti

/-! ### 1. Uniform Boundary Collar Control and General Weighted Perron Existence -/

section WeightedExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Uniform boundary collar control via Alexandrov maximum principle and affine barriers.**
Given a nonempty bounded open convex domain `Ω` with strict supporting hyperplanes, continuous
boundary datum `φ`, and an upper bound `M < ⊤` on the unweighted Monge–Ampère mass, for every
`x₀ ∈ frontier Ω` and `ε > 0` there is a radius `δ > 0` such that every convex `u` continuous on
`closure Ω` with `u = φ` on `frontier Ω` and `MA_u(Ω) ≤ M` satisfies
`φ x₀ - 2 * ε ≤ u y ≤ φ x₀ + 2 * ε` for all `y ∈ closure Ω` with `dist y x₀ < δ`. -/
theorem exists_nhds_barrier_of_mongeAmpereMeasure_le
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {M : ℝ≥0∞} (hMfin : M ≠ ⊤)
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : E → ℝ}, ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) →
      EqOn u φ (frontier Ω) →
      mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω ≤ M →
      ∀ y ∈ closure Ω, dist y x₀ < δ → φ x₀ - 2 * ε ≤ u y ∧ u y ≤ φ x₀ + 2 * ε := by
  obtain ⟨p_lo, p_hi, c_lo, c_hi, hfr, hlo_ge, _, hhi_le⟩ :=
    exists_affine_boundary_barriers hb hstrict hφ hx₀ hε
  have hcont_lo : Continuous (fun y : E ↦ ⟪p_lo, y⟫_ℝ + c_lo) := by fun_prop
  have hcont_hi : Continuous (fun y : E ↦ ⟪p_hi, y⟫_ℝ + c_hi) := by fun_prop
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1 (hcont_lo.continuousAt (x := x₀))
    (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.1 (hcont_hi.continuousAt (x := x₀)) ε hε
  set n := finrank ℝ E
  have hvol_pos : 0 < ((volume : Measure E) (ball 0 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_ne_top
  set C : ℝ := 2 ^ (n + 1) * diam Ω ^ (n - 1) * M.toReal /
    ((volume : Measure E) (ball 0 1)).toReal
  have hC0 : 0 ≤ C := by positivity
  set δ₃ : ℝ := (ε / 2) ^ n / (C + 1)
  have hδ₃ : 0 < δ₃ := by positivity
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃,
    fun {u} huc hucont hufr hMA y hy hdist ↦ ?_⟩
  have hdist₁ : dist y x₀ < δ₁ := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdist₂ : dist y x₀ < δ₂ := hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdist₃ : dist y x₀ < δ₃ := hdist.trans_le (min_le_right _ _)
  have hupper : u y ≤ φ x₀ + 2 * ε := by
    have h1 : u y ≤ boundaryConvexEnvelope Ω φ y :=
      le_boundaryConvexEnvelope hΩo hΩc hb hne hφ huc hucont (fun z hz ↦ (hufr hz).le) hy
    have h2 : boundaryConvexEnvelope Ω φ y ≤ ⟪p_hi, y⟫_ℝ + c_hi :=
      boundaryConvexEnvelope_le_affine hΩo hΩc hb hne hφ (fun z hz ↦ (hfr z hz).2) hy
    have h3 := (abs_lt.1 (Real.dist_eq _ _ ▸ hball₂ hdist₂)).2
    linarith
  have hlower : φ x₀ - 2 * ε ≤ u y := by
    by_cases hyΩ : y ∈ Ω
    · set v : E → ℝ := fun z ↦ u z - (⟪p_lo, z⟫_ℝ + c_lo)
      have hv_conv : ConvexOn ℝ Ω v :=
        (huc.subset subset_closure hΩc).sub
          (((innerSL ℝ p_lo).toLinearMap.concaveOn hΩc).add_const c_lo)
      have hv_cont : ContinuousOn v (closure Ω) := hucont.sub hcont_lo.continuousOn
      have hv_fr : ∀ z ∈ frontier Ω, 0 ≤ v z := fun z hz ↦ by
        dsimp only [v]; rw [hufr hz]; linarith [(hfr z hz).1]
      have hMA_v : mongeAmpereMeasure (volume : Measure E)
          (fun z ↦ if z ∈ Ω then (v z : EReal) else ⊤) =
          mongeAmpereMeasure (volume : Measure E) (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) := by
        have hshift := mongeAmpereMeasure_ite_add_linearMap (volume : Measure E) (U := Ω) u
          (-(innerSL ℝ p_lo).toLinearMap) (-c_lo)
        have hfn : (fun z ↦ if z ∈ Ω then (v z : EReal) else ⊤) =
            fun z ↦ if z ∈ Ω then ((u z + (-(innerSL ℝ p_lo).toLinearMap) z + -c_lo : ℝ) : EReal)
              else ⊤ := by
          ext z; split_ifs
          · congr 1; simp only [v, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
              innerSL_apply_apply]; ring
          · rfl
        rw [hfn, hshift]
      have hAMP := ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure (volume : Measure E)
        hΩo hb hv_conv hv_cont hv_fr hyΩ
      rw [hMA_v] at hAMP
      have hAMP_M : ENNReal.ofReal (-v y) ^ n * (volume : Measure E) (ball 0 1) ≤
          2 ^ (n + 1) * ENNReal.ofReal (diam Ω ^ (n - 1) * infDist y Ωᶜ) * M :=
        hAMP.trans (mul_le_mul_of_nonneg_left hMA zero_le)
      have hinf_le : infDist y Ωᶜ ≤ dist y x₀ :=
        infDist_le_dist_of_mem (hΩo.frontier_eq ▸ hx₀).2
      have hvy_ge : -(ε / 2) ≤ v y := by
        rcases le_or_gt 0 (v y) with hvy0 | hvy0
        · linarith
        · have hne_top_rhs :
              (2 : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (diam Ω ^ (n - 1) * infDist y Ωᶜ) * M ≠ ⊤ := by
            finiteness
          have hreal := ENNReal.toReal_mono hne_top_rhs hAMP_M
          rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
            ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg diam_nonneg _) infDist_nonneg)] at hreal
          have hpow_le : (-v y) ^ n ≤ C * infDist y Ωᶜ := by
            rw [← le_div_iff₀ hvol_pos] at hreal
            refine hreal.trans_eq ?_
            dsimp only [C]; ring
          have hpow_lt : (-v y) ^ n < (ε / 2) ^ n := by
            calc (-v y) ^ n ≤ C * infDist y Ωᶜ := hpow_le
              _ ≤ C * dist y x₀ := mul_le_mul_of_nonneg_left hinf_le hC0
              _ ≤ (C + 1) * dist y x₀ :=
                  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
              _ < (C + 1) * δ₃ := mul_lt_mul_of_pos_left hdist₃ (by positivity)
              _ = (ε / 2) ^ n := mul_div_cancel₀ _ (by positivity)
          have hlt : -v y < ε / 2 := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hge n) hpow_lt
          linarith
      have hlo_y := (abs_lt.1 (Real.dist_eq _ _ ▸ hball₁ hdist₁)).1
      dsimp only [v] at hvy_ge
      linarith
    · have hyfr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩
      rw [hufr hyfr]
      have h1 : ⟪p_lo, y⟫_ℝ + c_lo ≤ φ y := (hfr y hyfr).1
      have h2 := (abs_lt.1 (Real.dist_eq _ _ ▸ hball₁ hdist₁)).1
      linarith
  exact ⟨hlower, hupper⟩

/-- Global uniform `L^∞` bound on `Ω` for convex functions continuous on `closure Ω` with given
boundary datum `φ` and unweighted Monge–Ampère mass bounded by `M < ⊤`. -/
private lemma exists_abs_le_of_mongeAmpereMeasure_le
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {M : ℝ≥0∞} (hMfin : M ≠ ⊤) :
    ∃ B : ℝ, ∀ {u : E → ℝ}, ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) →
      EqOn u φ (frontier Ω) →
      mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω ≤ M →
      ∀ z ∈ Ω, |u z| ≤ B := by
  have hKfr : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrne : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb)⟩
  obtain ⟨zmin, _, hzmin⟩ := hKfr.exists_isMinOn hfrne hφ
  obtain ⟨zmax, _, hzmax⟩ := hKfr.exists_isMaxOn hfrne hφ
  set n := finrank ℝ E
  have hvol_pos : 0 < ((volume : Measure E) (ball 0 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_ne_top
  set C_amp : ℝ := 2 ^ (n + 1) * diam Ω ^ (n - 1) * diam Ω * M.toReal /
    ((volume : Measure E) (ball 0 1)).toReal
  have hCamp0 : 0 ≤ C_amp := by positivity
  refine ⟨max |φ zmax| (|φ zmin| + (C_amp + 1) ^ ((n : ℝ)⁻¹)),
    fun {u} huc hucont hufr hMA z hz ↦ ?_⟩
  have hupper : u z ≤ φ zmax := by
    have h1 := le_boundaryConvexEnvelope hΩo hΩc hb hne hφ huc hucont
      (fun w hw ↦ (hufr hw).le) (subset_closure hz)
    have h2 := boundaryConvexEnvelope_le_affine hΩo hΩc hb hne hφ (p := 0) (c := φ zmax)
      (fun w hw ↦ by simp [isMaxOn_iff.1 hzmax w hw]) (subset_closure hz)
    simpa using h1.trans h2
  have hlower : φ zmin - (C_amp + 1) ^ ((n : ℝ)⁻¹) ≤ u z := by
    set v : E → ℝ := fun w ↦ u w - φ zmin
    have hv_conv : ConvexOn ℝ Ω v := (huc.subset subset_closure hΩc).add_const (-φ zmin)
    have hv_cont : ContinuousOn v (closure Ω) := hucont.sub continuousOn_const
    have hv_fr : ∀ w ∈ frontier Ω, 0 ≤ v w := fun w hw ↦ by
      dsimp only [v]; rw [hufr hw]; linarith [isMinOn_iff.1 hzmin w hw]
    have hMA_v : mongeAmpereMeasure (volume : Measure E)
        (fun w ↦ if w ∈ Ω then (v w : EReal) else ⊤) =
        mongeAmpereMeasure (volume : Measure E) (fun w ↦ if w ∈ Ω then (u w : EReal) else ⊤) := by
      have hshift := mongeAmpereMeasure_ite_add_linearMap (volume : Measure E) (U := Ω) u
        0 (-φ zmin)
      have hfn : (fun w ↦ if w ∈ Ω then (v w : EReal) else ⊤) =
          fun w ↦ if w ∈ Ω then ((u w + (0 : E →ₗ[ℝ] ℝ) w + -φ zmin : ℝ) : EReal) else ⊤ := by
        ext w; split_ifs <;> simp [v, sub_eq_add_neg]
      rw [hfn, hshift]
    have hAMP := ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure (volume : Measure E)
      hΩo hb hv_conv hv_cont hv_fr hz
    rw [hMA_v] at hAMP
    have hAMP_M := hAMP.trans (mul_le_mul_of_nonneg_left hMA zero_le)
    rcases le_or_gt 0 (v z) with hv0 | hv0
    · have : 0 ≤ (C_amp + 1) ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg (by positivity) _
      dsimp only [v] at hv0; linarith
    · have hinf_diam : infDist z Ωᶜ ≤ diam Ω := by
        obtain ⟨w₀, hw₀⟩ := hfrne
        calc infDist z Ωᶜ ≤ dist z w₀ := infDist_le_dist_of_mem (hΩo.frontier_eq ▸ hw₀).2
          _ ≤ diam (closure Ω) := dist_le_diam_of_mem hb.closure (subset_closure hz)
              (frontier_subset_closure hw₀)
          _ = diam Ω := diam_closure Ω
      have hne_top_rhs :
          (2 : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (diam Ω ^ (n - 1) * infDist z Ωᶜ) * M ≠ ⊤ := by
        finiteness
      have hreal := ENNReal.toReal_mono hne_top_rhs hAMP_M
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg diam_nonneg _) infDist_nonneg)] at hreal
      have hpow_le : (-v z) ^ n ≤ C_amp + 1 := by
        rw [← le_div_iff₀ hvol_pos] at hreal
        have h1 : 2 ^ (n + 1) * (diam Ω ^ (n - 1) * infDist z Ωᶜ) * M.toReal /
            ((volume : Measure E) (ball 0 1)).toReal ≤ C_amp := by
          dsimp only [C_amp]
          rw [← mul_assoc (2 ^ (n + 1)) (diam Ω ^ (n - 1)) (infDist z Ωᶜ)]
          gcongr
        linarith
      have hle_rpow : -v z ≤ (C_amp + 1) ^ ((n : ℝ)⁻¹) := by
        have hfn : n ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
        calc -v z = ((-v z) ^ n) ^ ((n : ℝ)⁻¹) :=
              (Real.pow_rpow_inv_natCast (by linarith) hfn).symm
          _ ≤ (C_amp + 1) ^ ((n : ℝ)⁻¹) :=
              Real.rpow_le_rpow (pow_nonneg (by linarith) n) hpow_le (by positivity)
      dsimp only [v] at hle_rpow; linarith
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 : -|φ zmin| ≤ φ zmin := neg_abs_le _
    linarith [le_max_right |φ zmax| (|φ zmin| + (C_amp + 1) ^ ((n : ℝ)⁻¹))]
  · have h1 : φ zmax ≤ |φ zmax| := le_abs_self _
    linarith [le_max_left |φ zmax| (|φ zmin| + (C_amp + 1) ^ ((n : ℝ)⁻¹))]

/-- Extending a locally uniform limit on `Ω` of convex functions with fixed continuous boundary
datum `φ` and uniformly bounded Monge–Ampère mass `≤ M < ⊤` by `φ` on `frontier Ω` produces a
convex continuous function on `closure Ω`. -/
private lemma convexOn_continuousOn_extend_of_tendstoLocallyUniformlyOn
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {M : ℝ≥0∞} (hMfin : M ≠ ⊤)
    {us : ℕ → E → ℝ} (hconv : ∀ k, ConvexOn ℝ (closure Ω) (us k))
    (hcont : ∀ k, ContinuousOn (us k) (closure Ω))
    (hfr : ∀ k, EqOn (us k) φ (frontier Ω))
    (hMA : ∀ k, mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ Ω then (us k z : EReal) else ⊤) Ω ≤ M)
    {u₀ : E → ℝ} (hu₀_conv : ConvexOn ℝ Ω u₀)
    (hloc : TendstoLocallyUniformlyOn us u₀ atTop Ω) :
    let u : E → ℝ := fun z ↦ if z ∈ Ω then u₀ z else φ z
    ConvexOn ℝ (closure Ω) u ∧ ContinuousOn u (closure Ω) ∧ EqOn u φ (frontier Ω) ∧
      EqOn u u₀ Ω := by
  let u : E → ℝ := fun z ↦ if z ∈ Ω then u₀ z else φ z
  have hu_eq_u₀ : EqOn u u₀ Ω := fun z hz ↦ by simp [u, hz]
  have hu_fr : EqOn u φ (frontier Ω) := fun z hz ↦ by simp [u, (hΩo.frontier_eq ▸ hz).2]
  have hu_conv_Ω : ConvexOn ℝ Ω u := hu₀_conv.congr hu_eq_u₀.symm
  have hu_cont : ContinuousOn u (closure Ω) := by
    have hu_int : ContinuousOn u Ω := hu_conv_Ω.continuousOn hΩo
    intro x₀ hx₀
    by_cases hx₀Ω : x₀ ∈ Ω
    · exact (hu_int.continuousAt (hΩo.mem_nhds hx₀Ω)).continuousWithinAt
    · have hx₀fr : x₀ ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hx₀, hx₀Ω⟩
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbar⟩ := exists_nhds_barrier_of_mongeAmpereMeasure_le hΩo hΩc hb hne hstrict
        hφ hMfin hx₀fr (ε := ε / 3) (by positivity)
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq, hu_fr hx₀fr]
      by_cases hyΩ : y ∈ Ω
      · have hlim_y : Tendsto (fun n ↦ us n y) atTop (𝓝 (u y)) := by
          rw [hu_eq_u₀ hyΩ]; exact hloc.tendsto_at hyΩ
        have hlo_y : φ x₀ - 2 * (ε / 3) ≤ u y :=
          ge_of_tendsto hlim_y (Eventually.of_forall fun n ↦
            (hbar (hconv n) (hcont n) (hfr n) (hMA n) y hy hdist).1)
        have hhi_y : u y ≤ φ x₀ + 2 * (ε / 3) :=
          le_of_tendsto hlim_y (Eventually.of_forall fun n ↦
            (hbar (hconv n) (hcont n) (hfr n) (hMA n) y hy hdist).2)
        rw [abs_lt]; constructor <;> linarith
      · have hyfr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩
        have hb0 := hbar (hconv 0) (hcont 0) (hfr 0) (hMA 0) y hy hdist
        rw [hu_fr hyfr, ← hfr 0 hyfr, abs_lt]
        constructor <;> linarith
  exact ⟨hu_conv_Ω.closure_of_continuousOn hu_cont, hu_cont, hu_fr, hu_eq_u₀⟩

/-- **Existence for the gradient-weighted Alexandrov Monge–Ampère Dirichlet problem.**
Let `Ω ⊆ E` (`[Nontrivial E]`) be a nonempty bounded open convex domain with strict supporting
hyperplanes, let `ϑ : E → ℝ` be locally integrable with `c_ϑ > 0` such that `c_ϑ ≤ ϑ` a.e., let
`ν : Measure E` be finite on `Ω` (`ν Ω < ⊤`), and let `φ : E → ℝ` be continuous on `frontier Ω`.
Then there exists `u : E → ℝ` satisfying `IsWeightedAlexandrovDirichletSolution ϑ Ω ν φ u`. -/
theorem exists_isWeightedAlexandrovDirichletSolution
    {ϑ : E → ℝ} (hϑloc : LocallyIntegrable ϑ volume)
    {cϑ : ℝ} (hcϑ : 0 < cϑ) (hϑlb : ∀ᵐ p ∂(volume : Measure E), cϑ ≤ ϑ p)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {ν : Measure E} (hνfin : ν Ω < ⊤)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    ∃ u : E → ℝ, IsWeightedAlexandrovDirichletSolution ϑ Ω ν φ u := by
  classical
  obtain ⟨N, x, α, hx, hα, hmass, hvague⟩ := exists_atomic_vague_approx_on hΩo hνfin
  let νk : ℕ → Measure E := fun k ↦
    ∑ i : Fin (N k), ENNReal.ofReal (α k i) • Measure.dirac (x k i)
  have hνk_rest : ∀ k, (νk k).restrict Ω = νk k := fun k ↦ by
    have h0 : νk k Ωᶜ = 0 := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [_root_.smul_apply, Measure.dirac_apply' _ hΩo.measurableSet.compl,
          indicator_of_notMem (not_not.2 (hx k i)), smul_eq_mul, mul_zero]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h0)
  have hex_k : ∀ k, ∃ uk : E → ℝ, IsWeightedAlexandrovDirichletSolution ϑ Ω (νk k) φ uk := fun k ↦
    exists_isWeightedAlexandrovDirichletSolution_of_atomic hϑloc hcϑ hϑlb hΩo hΩc hb hne hstrict hφ
      (x k) (hx k) (α k) (hα k)
  choose uk huk using hex_k
  set M : ℝ≥0∞ := (ENNReal.ofReal cϑ)⁻¹ * ν Ω
  have hMfin : M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hcϑ).ne') hνfin.ne
  have hMA_uk_le : ∀ k, mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ Ω then (uk k z : EReal) else ⊤) Ω ≤ M := fun k ↦ by
    have hcomp := smul_mongeAmpereMeasure_ite_le_weightedMongeAmpereMeasure hcϑ.le hϑlb Ω (uk k) Ω
    rw [_root_.smul_apply, smul_eq_mul, (isWeightedAlexandrovDirichletSolution_iff.1 (huk k)).2.2.2,
      hνk_rest k] at hcomp
    have hle := hcomp.trans (hmass k)
    have hcpos : ENNReal.ofReal cϑ ≠ 0 := (ENNReal.ofReal_pos.2 hcϑ).ne'
    calc mongeAmpereMeasure (volume : Measure E) (fun z ↦ if z ∈ Ω then (uk k z : EReal) else ⊤) Ω
        = (ENNReal.ofReal cϑ)⁻¹ * (ENNReal.ofReal cϑ * mongeAmpereMeasure (volume : Measure E)
            (fun z ↦ if z ∈ Ω then (uk k z : EReal) else ⊤) Ω) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcpos ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal cϑ)⁻¹ * ν Ω := mul_le_mul_of_nonneg_left hle zero_le
  obtain ⟨B, hB⟩ := exists_abs_le_of_mongeAmpereMeasure_le hΩo hΩc hb hne hφ hMfin
  have huk_bdd : ∀ k, ∀ z ∈ Ω, |uk k z| ≤ B := fun k z hz ↦ by
    have hk := isWeightedAlexandrovDirichletSolution_iff.1 (huk k)
    exact hB hk.1 hk.2.1 hk.2.2.1 (hMA_uk_le k) z hz
  obtain ⟨sub, u₀, hsub_mono, hu₀_conv, hloc⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_convexOn_bdd hΩo
      (fun k ↦ (isWeightedAlexandrovDirichletSolution_iff.1 (huk k)).1.subset subset_closure hΩc)
      huk_bdd
  obtain ⟨hu_conv, hu_cont, hu_fr, hu_eq_u₀⟩ :=
    convexOn_continuousOn_extend_of_tendstoLocallyUniformlyOn hΩo hΩc hb hne hstrict hφ hMfin
      (fun n ↦ (isWeightedAlexandrovDirichletSolution_iff.1 (huk (sub n))).1)
      (fun n ↦ (isWeightedAlexandrovDirichletSolution_iff.1 (huk (sub n))).2.1)
      (fun n ↦ (isWeightedAlexandrovDirichletSolution_iff.1 (huk (sub n))).2.2.1)
      (fun n ↦ hMA_uk_le (sub n)) hu₀_conv hloc
  set u : E → ℝ := fun z ↦ if z ∈ Ω then u₀ z else φ z
  refine ⟨u, isWeightedAlexandrovDirichletSolution_iff.2 ⟨hu_conv, hu_cont, hu_fr, ?_⟩⟩
  let μϑ : Measure E := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have : IsLocallyFiniteMeasure μϑ := isLocallyFiniteMeasure_withDensity_ofReal hϑloc
  have hfin_u : ∀ K, IsCompact K → K ⊆ Ω → weightedMongeAmpereMeasure ϑ Ω u K < ⊤ :=
    fun K hKc hKΩ ↦ mongeAmpereMeasure_lt_top μϑ
      (convexOn_iff_convex_epigraph_ite.1 (hu_conv.subset subset_closure hΩc)) ite_ne_bot
      (withDensity_absolutelyContinuous volume _) hKc (by rwa [setOf_ite_ne_top, hΩo.interior_eq])
  have hfin_ν : ∀ K, IsCompact K → K ⊆ Ω → (ν.restrict Ω) K < ⊤ := fun K hKc _ ↦ by
    rw [Measure.restrict_apply hKc.measurableSet]
    exact (measure_mono inter_subset_right).trans_lt hνfin
  have hloc_u : TendstoLocallyUniformlyOn (fun n ↦ uk (sub n)) u atTop Ω :=
    hloc.congr_right hu_eq_u₀.symm
  refine measure_eq_of_forall_integral_eq_on hΩo hfin_u hfin_ν
    (weightedMongeAmpereMeasure_compl hΩo)
    (by rw [Measure.restrict_apply hΩo.measurableSet.compl, compl_inter_self, measure_empty])
    fun ψ hψΩ ↦ ?_
  have hlim_lhs := tendsto_integral_weightedMongeAmpereMeasure_of_tendstoLocallyUniformlyOn hϑloc
    hΩo (fun n ↦ (isWeightedAlexandrovDirichletSolution_iff.1 (huk (sub n))).1.subset
      subset_closure hΩc) hloc_u ψ hψΩ
  have hlim_rhs : Tendsto (fun n ↦ ∫ z, ψ z ∂νk (sub n)) atTop (𝓝 (∫ z, ψ z ∂ν)) :=
    (hvague ψ hψΩ).comp hsub_mono.tendsto_atTop
  have hcongr_n : (fun n ↦ ∫ z, ψ z ∂weightedMongeAmpereMeasure ϑ Ω (uk (sub n))) =
      fun n ↦ ∫ z, ψ z ∂νk (sub n) := by
    ext n
    rw [(isWeightedAlexandrovDirichletSolution_iff.1 (huk (sub n))).2.2.2, hνk_rest (sub n)]
  rw [hcongr_n] at hlim_lhs
  have hrest_int : ∫ z, ψ z ∂ν.restrict Ω = ∫ z, ψ z ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
      by_contra fun h0 ↦ hz (hψΩ (subset_tsupport ψ h0))
  rw [hrest_int]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end WeightedExistence

/-! ### 2. Unweighted Well-Posedness and Canonical Solution Operator -/

section UnweightedWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Existence for the unweighted Alexandrov Monge–Ampère Dirichlet problem.**
For every nonempty bounded open convex domain `Ω ⊆ E` (`[Nontrivial E]`) with strict supporting
hyperplanes, every finite Borel measure `ν` on `Ω` (`ν Ω < ⊤`), and every `φ` continuous on
`frontier Ω`, there exists `u : E → ℝ` solving `IsAlexandrovDirichletSolution Ω ν φ u`. -/
theorem exists_isAlexandrovDirichletSolution
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {ν : Measure E} (hνfin : ν Ω < ⊤)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    ∃ u : E → ℝ, IsAlexandrovDirichletSolution Ω ν φ u := by
  have h1loc : LocallyIntegrable (fun _ : E ↦ (1 : ℝ)) volume := locallyIntegrable_const 1
  obtain ⟨u, hu⟩ := exists_isWeightedAlexandrovDirichletSolution h1loc zero_lt_one
    (Eventually.of_forall fun _ ↦ le_rfl) hΩo hΩc hb hne hstrict hνfin hφ
  exact ⟨u, isWeightedAlexandrovDirichletSolution_one_iff.1 hu⟩

/-- **Uniqueness for the unweighted Alexandrov Monge–Ampère Dirichlet problem.**
Any two unweighted Alexandrov Dirichlet solutions for the same source measure `ν` and boundary
datum `φ` on a bounded open convex set `Ω ⊆ E` (`[Nontrivial E]`) agree on all of `closure Ω`. -/
theorem eqOn_of_isAlexandrovDirichletSolution
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    {ν : Measure E} {φ u₁ u₂ : E → ℝ}
    (hu₁ : IsAlexandrovDirichletSolution Ω ν φ u₁)
    (hu₂ : IsAlexandrovDirichletSolution Ω ν φ u₂) :
    EqOn u₁ u₂ (closure Ω) := by
  obtain ⟨hc₁, hct₁, hfr₁, hMA₁⟩ := isAlexandrovDirichletSolution_iff.1 hu₁
  obtain ⟨hc₂, hct₂, hfr₂, hMA₂⟩ := isAlexandrovDirichletSolution_iff.1 hu₂
  have hΩeq : EqOn u₁ u₂ Ω :=
    eqOn_of_mongeAmpereMeasure_eq_of_eqOn_frontier (volume : Measure E) hΩo hb
      (hc₁.subset subset_closure hΩc) (hc₂.subset subset_closure hΩc)
      hct₁ hct₂ (hMA₁.trans hMA₂.symm) (hfr₁.trans hfr₂.symm)
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · exact hΩeq hxΩ
  · exact (hfr₁ (hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩)).trans
      (hfr₂ (hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩)).symm

omit [Nontrivial E] in
/-- Canonical witness for the unique unweighted Alexandrov Dirichlet solution on `closure Ω`
associated to `(Ω, ν, φ)`. When a solution exists, `alexandrovDirichletSol Ω ν φ` selects one via
choice; otherwise it defaults to `0`. -/
def alexandrovDirichletSol (Ω : Set E) [DecidablePred (· ∈ Ω)]
    (ν : Measure E) (φ : E → ℝ) : E → ℝ := by
  classical
  exact if h : ∃ u : E → ℝ, IsAlexandrovDirichletSolution Ω ν φ u then h.choose else 0

omit [Nontrivial E] in
lemma alexandrovDirichletSol_def (Ω : Set E) [DecidablePred (· ∈ Ω)]
    (ν : Measure E) (φ : E → ℝ) :
    alexandrovDirichletSol Ω ν φ = by
      classical
      exact if h : ∃ u : E → ℝ, IsAlexandrovDirichletSolution Ω ν φ u then h.choose else 0 := by
  rw [alexandrovDirichletSol]

/-- Specification of the canonical unweighted Alexandrov Dirichlet solution: under the standard
well-posedness hypotheses, `alexandrovDirichletSol Ω ν φ` satisfies
`IsAlexandrovDirichletSolution Ω ν φ`. -/
theorem alexandrovDirichletSol_spec
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {ν : Measure E} (hνfin : ν Ω < ⊤)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    IsAlexandrovDirichletSolution Ω ν φ (alexandrovDirichletSol Ω ν φ) := by
  have hex : ∃ u : E → ℝ, IsAlexandrovDirichletSolution Ω ν φ u :=
    exists_isAlexandrovDirichletSolution hΩo hΩc hb hne hstrict hνfin hφ
  classical
  rw [alexandrovDirichletSol_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- Any unweighted Alexandrov Dirichlet solution agrees with `alexandrovDirichletSol Ω ν φ` on
`closure Ω`. -/
theorem eqOn_alexandrovDirichletSol
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    {ν : Measure E} {φ u : E → ℝ}
    (hu : IsAlexandrovDirichletSolution Ω ν φ u) :
    EqOn u (alexandrovDirichletSol Ω ν φ) (closure Ω) := by
  have hex : ∃ v : E → ℝ, IsAlexandrovDirichletSolution Ω ν φ v := ⟨u, hu⟩
  have hsol : IsAlexandrovDirichletSolution Ω ν φ (alexandrovDirichletSol Ω ν φ) := by
    classical
    rw [alexandrovDirichletSol_def, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  exact eqOn_of_isAlexandrovDirichletSolution hΩo hΩc hb hu hsol

end UnweightedWellPosedness

/-! ### 3. Stability under Source and Boundary-Datum Perturbations -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Upgrading local uniform convergence on `Ω` to uniform convergence on `closure Ω` under a
uniform Monge–Ampère mass bound and fixed continuous boundary datum `φ`. -/
private lemma tendstoUniformlyOn_closure_of_tendstoLocallyUniformlyOn
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {M : ℝ≥0∞} (hMfin : M ≠ ⊤)
    {us : ℕ → E → ℝ} {u : E → ℝ}
    (hconv : ∀ k, ConvexOn ℝ (closure Ω) (us k))
    (hcont : ∀ k, ContinuousOn (us k) (closure Ω))
    (hfr : ∀ k, EqOn (us k) φ (frontier Ω))
    (hMA : ∀ k, mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ Ω then (us k z : EReal) else ⊤) Ω ≤ M)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_fr : EqOn u φ (frontier Ω))
    (hloc : TendstoLocallyUniformlyOn us u atTop Ω) :
    TendstoUniformlyOn us u atTop (closure Ω) := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbar_x : ∀ x ∈ frontier Ω, ∃ r > 0,
      (∀ k, ∀ y ∈ closure Ω, dist y x < r → |us k y - φ x| ≤ ε / 3) ∧
      (∀ y ∈ closure Ω, dist y x < r → |u y - φ x| ≤ ε / 3) := by
    intro x hx
    obtain ⟨δ₁, hδ₁, hbar⟩ := exists_nhds_barrier_of_mongeAmpereMeasure_le hΩo hΩc hb hne hstrict
      hφ hMfin hx (ε := ε / 6) (by positivity)
    obtain ⟨δ₂, hδ₂, hu_osc⟩ := Metric.continuousWithinAt_iff.1
      (hu_cont x (frontier_subset_closure hx)) (ε / 3) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun k y hy hdist ↦ ?_, fun y hy hdist ↦ ?_⟩
    · have hb' := hbar (hconv k) (hcont k) (hfr k) (hMA k) y hy (hdist.trans_le (min_le_left _ _))
      rw [abs_le]; constructor <;> linarith
    · have hu' := hu_osc hy (hdist.trans_le (min_le_right _ _))
      rw [Real.dist_eq, hu_fr hx] at hu'
      exact hu'.le
  choose r hr_pos hbar_us hbar_u using hbar_x
  have hKfr : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht_sub, -, ht_cov⟩ := hKfr.elim_finite_subcover_image
    (c := fun x ↦ ball x (if hx : x ∈ frontier Ω then r x hx else 1))
    (fun _ _ ↦ isOpen_ball) fun x hx ↦
      mem_biUnion hx (by simp only [hx, dite_true]; exact mem_ball_self (hr_pos x hx))
  set U : Set E := ⋃ x ∈ t, ball x (if hx : x ∈ frontier Ω then r x hx else 1)
  have hUo : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_ball
  set K : Set E := closure Ω \ U
  have hKc : IsCompact K := hb.isCompact_closure.of_isClosed_subset
    (isClosed_closure.sdiff hUo) sdiff_subset
  have hKΩ : K ⊆ Ω := fun z hz ↦ by
    by_contra hzΩ
    have hzfr : z ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hz.1, hzΩ⟩
    exact hz.2 (ht_cov hzfr)
  have hK_unif : TendstoUniformlyOn us u atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩo).1 hloc K hKΩ hKc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hK_unif ε hε)
  refine eventually_atTop.2 ⟨N₀, fun k hk y hy ↦ ?_⟩
  by_cases hyU : y ∈ U
  · obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 hyU
    have hxfr : x ∈ frontier Ω := ht_sub hxt
    simp only [hxfr, dite_true, mem_ball] at hyx
    have h1 := hbar_us x hxfr k y hy hyx
    have h2 := hbar_u x hxfr y hy hyx
    rw [Real.dist_eq]
    have htri : |u y - us k y| ≤ |u y - φ x| + |us k y - φ x| := by
      rw [show u y - us k y = (u y - φ x) - (us k y - φ x) by ring]
      exact abs_sub _ _
    linarith
  · exact hN₀ k hk y ⟨hy, hyU⟩

/-- **Stability under source perturbations for the unweighted Alexandrov Dirichlet problem.**
Let `Ω ⊆ E` (`[Nontrivial E]`) be a nonempty bounded open convex domain with strict supporting
hyperplanes, and let `φ` be continuous on `frontier Ω`. If `(ν_k)` has uniformly bounded total mass
on `Ω` (`∃ M < ⊤, ∀ k, ν_k Ω ≤ M`) and converges vaguely to `ν` on `Ω`, and if `u_k` and `u` solve
the unweighted Alexandrov Dirichlet problem for `(ν_k, φ)` and `(ν, φ)` respectively, then
`u_k → u` uniformly on `closure Ω`. -/
theorem tendstoUniformlyOn_of_isAlexandrovDirichletSolution_source
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {νs : ℕ → Measure E} {ν : Measure E} {M : ℝ≥0∞} (hMfin : M ≠ ⊤)
    (hmass : ∀ k, νs k Ω ≤ M)
    (hvague : ∀ ψ : C_c(E, ℝ), tsupport ψ ⊆ Ω →
      Tendsto (fun k ↦ ∫ x, ψ x ∂νs k) atTop (𝓝 (∫ x, ψ x ∂ν)))
    {us : ℕ → E → ℝ} {u : E → ℝ}
    (hus : ∀ k, IsAlexandrovDirichletSolution Ω (νs k) φ (us k))
    (hu : IsAlexandrovDirichletSolution Ω ν φ u) :
    TendstoUniformlyOn us u atTop (closure Ω) := by
  have hMA_le : ∀ k, mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ Ω then (us k z : EReal) else ⊤) Ω ≤ M := fun k ↦ by
    rw [(isAlexandrovDirichletSolution_iff.1 (hus k)).2.2.2,
      Measure.restrict_apply hΩo.measurableSet, inter_self]
    exact hmass k
  obtain ⟨B, hB⟩ := exists_abs_le_of_mongeAmpereMeasure_le hΩo hΩc hb hne hφ hMfin
  have hus_bdd : ∀ k, ∀ z ∈ Ω, |us k z| ≤ B := fun k z hz ↦ by
    have hk := isAlexandrovDirichletSolution_iff.1 (hus k)
    exact hB hk.1 hk.2.1 hk.2.2.1 (hMA_le k) z hz
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex_k : ∀ m : ℕ, ∃ k ≥ m, ∃ y ∈ closure Ω, ε ≤ dist (u y) (us k y) :=
    fun m ↦ Filter.frequently_atTop.1 hfreq m
  have hex_strict : ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ n, ∃ y ∈ closure Ω, ε ≤ dist (u y) (us (sub n) y) := by
    choose f hf_ge hf_bad using hex_k
    let sub : ℕ → ℕ := Nat.rec (f 0) fun _ prev ↦ f (prev + 1)
    have hmono : StrictMono sub := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (hf_ge (sub n + 1))
    refine ⟨sub, hmono, fun n ↦ ?_⟩
    cases n with
    | zero => exact hf_bad 0
    | succ n => exact hf_bad (sub n + 1)
  obtain ⟨sub, hsub_mono, hsub_bad⟩ := hex_strict
  obtain ⟨sub₂, v₀, hsub₂_mono, hv₀_conv, hloc⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_convexOn_bdd hΩo
      (fun n ↦ (isAlexandrovDirichletSolution_iff.1 (hus (sub n))).1.subset subset_closure hΩc)
      (fun n z hz ↦ hus_bdd (sub n) z hz)
  set idx : ℕ → ℕ := sub ∘ sub₂
  have hidx_mono : StrictMono idx := hsub_mono.comp hsub₂_mono
  obtain ⟨hv_conv, hv_cont, hv_fr, hv_eq_v₀⟩ :=
    convexOn_continuousOn_extend_of_tendstoLocallyUniformlyOn hΩo hΩc hb hne hstrict hφ hMfin
      (fun n ↦ (isAlexandrovDirichletSolution_iff.1 (hus (idx n))).1)
      (fun n ↦ (isAlexandrovDirichletSolution_iff.1 (hus (idx n))).2.1)
      (fun n ↦ (isAlexandrovDirichletSolution_iff.1 (hus (idx n))).2.2.1)
      (fun n ↦ hMA_le (idx n)) hv₀_conv hloc
  set v : E → ℝ := fun z ↦ if z ∈ Ω then v₀ z else φ z
  have hloc_v : TendstoLocallyUniformlyOn (fun n ↦ us (idx n)) v atTop Ω :=
    hloc.congr_right hv_eq_v₀.symm
  have hv_sol : IsAlexandrovDirichletSolution Ω ν φ v := by
    refine isAlexandrovDirichletSolution_iff.2 ⟨hv_conv, hv_cont, hv_fr, ?_⟩
    have hfin_v : ∀ K, IsCompact K → K ⊆ Ω →
        mongeAmpereMeasure (volume : Measure E) (fun z ↦ if z ∈ Ω then (v z : EReal) else ⊤) K <
          ⊤ := fun K hKc hKΩ ↦
      mongeAmpereMeasure_lt_top volume
        (convexOn_iff_convex_epigraph_ite.1 (hv_conv.subset subset_closure hΩc)) ite_ne_bot
        AbsolutelyContinuous.rfl hKc (by rwa [setOf_ite_ne_top, hΩo.interior_eq])
    have hfin_ν : ∀ K, IsCompact K → K ⊆ Ω → (ν.restrict Ω) K < ⊤ := fun K hKc hKΩ ↦ by
      rw [← (isAlexandrovDirichletSolution_iff.1 hu).2.2.2]
      exact mongeAmpereMeasure_lt_top volume
        (convexOn_iff_convex_epigraph_ite.1
          ((isAlexandrovDirichletSolution_iff.1 hu).1.subset subset_closure hΩc))
        ite_ne_bot AbsolutelyContinuous.rfl hKc (by rwa [setOf_ite_ne_top, hΩo.interior_eq])
    have hMA_v_compl : mongeAmpereMeasure (volume : Measure E)
        (fun z ↦ if z ∈ Ω then (v z : EReal) else ⊤) Ωᶜ = 0 := by
      have hD : interior {z | (if z ∈ Ω then (v z : EReal) else ⊤) ≠ ⊤} = Ω := by
        rw [setOf_ite_ne_top, hΩo.interior_eq]
      simpa only [hD] using mongeAmpereMeasure_compl_interior (volume : Measure E)
        (f := fun z ↦ if z ∈ Ω then (v z : EReal) else ⊤)
    refine measure_eq_of_forall_integral_eq_on hΩo hfin_v hfin_ν hMA_v_compl
      (by rw [Measure.restrict_apply hΩo.measurableSet.compl, compl_inter_self, measure_empty])
      fun ψ hψΩ ↦ ?_
    have hlim_lhs := tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn hΩo
      (fun n ↦ (isAlexandrovDirichletSolution_iff.1 (hus (idx n))).1.subset subset_closure hΩc)
      hloc_v ψ hψΩ
    have hlim_rhs : Tendsto (fun n ↦ ∫ z, ψ z ∂νs (idx n)) atTop (𝓝 (∫ z, ψ z ∂ν)) :=
      (hvague ψ hψΩ).comp hidx_mono.tendsto_atTop
    have hcongr_n : (fun n ↦ ∫ z, ψ z ∂mongeAmpereMeasure (volume : Measure E)
          (fun w ↦ if w ∈ Ω then (us (idx n) w : EReal) else ⊤)) =
        fun n ↦ ∫ z, ψ z ∂νs (idx n) := by
      ext n
      rw [(isAlexandrovDirichletSolution_iff.1 (hus (idx n))).2.2.2]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        by_contra fun h0 ↦ hz (hψΩ (subset_tsupport ψ h0))
    rw [hcongr_n] at hlim_lhs
    have hrest_int : ∫ z, ψ z ∂ν.restrict Ω = ∫ z, ψ z ∂ν :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        by_contra fun h0 ↦ hz (hψΩ (subset_tsupport ψ h0))
    rw [hrest_int]
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hv_eq_u : EqOn v u (closure Ω) := eqOn_of_isAlexandrovDirichletSolution hΩo hΩc hb hv_sol hu
  have hloc_u : TendstoLocallyUniformlyOn (fun n ↦ us (idx n)) u atTop Ω :=
    hloc_v.congr_right fun z hz ↦ hv_eq_u (subset_closure hz)
  have hunif_u : TendstoUniformlyOn (fun n ↦ us (idx n)) u atTop (closure Ω) :=
    tendstoUniformlyOn_closure_of_tendstoLocallyUniformlyOn hΩo hΩc hb hne hstrict hφ hMfin
      (fun n ↦ (isAlexandrovDirichletSolution_iff.1 (hus (idx n))).1)
      (fun n ↦ (isAlexandrovDirichletSolution_iff.1 (hus (idx n))).2.1)
      (fun n ↦ (isAlexandrovDirichletSolution_iff.1 (hus (idx n))).2.2.1)
      (fun n ↦ hMA_le (idx n))
      (isAlexandrovDirichletSolution_iff.1 hu).2.1 (isAlexandrovDirichletSolution_iff.1 hu).2.2.1
      hloc_u
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif_u ε hε)
  obtain ⟨y, hy, hbad⟩ := hsub_bad (sub₂ N₀)
  exact (not_lt_of_ge hbad) (hN₀ N₀ le_rfl y hy)

/-- **Simultaneous source and boundary-datum stability for the unweighted Alexandrov Dirichlet
problem.** Under the source assumptions of
`tendstoUniformlyOn_of_isAlexandrovDirichletSolution_source`, if additionally `φ_k → φ` uniformly
on `frontier Ω`, and `u_k` solves the unweighted Alexandrov Dirichlet problem for `(ν_k, φ_k)`
while `u` solves it for `(ν, φ)`, then `u_k → u` uniformly on `closure Ω`. -/
theorem tendstoUniformlyOn_of_isAlexandrovDirichletSolution
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φs : ℕ → E → ℝ} {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    (hφ_unif : TendstoUniformlyOn φs φ atTop (frontier Ω))
    {νs : ℕ → Measure E} {ν : Measure E} {M : ℝ≥0∞} (hMfin : M ≠ ⊤)
    (hmass : ∀ k, νs k Ω ≤ M)
    (hvague : ∀ ψ : C_c(E, ℝ), tsupport ψ ⊆ Ω →
      Tendsto (fun k ↦ ∫ x, ψ x ∂νs k) atTop (𝓝 (∫ x, ψ x ∂ν)))
    {us : ℕ → E → ℝ} {u : E → ℝ}
    (hus : ∀ k, IsAlexandrovDirichletSolution Ω (νs k) (φs k) (us k))
    (hu : IsAlexandrovDirichletSolution Ω ν φ u) :
    TendstoUniformlyOn us u atTop (closure Ω) := by
  have hex_v : ∀ k, ∃ v : E → ℝ, IsAlexandrovDirichletSolution Ω (νs k) φ v := fun k ↦
    exists_isAlexandrovDirichletSolution hΩo hΩc hb hne hstrict
      ((hmass k).trans_lt hMfin.lt_top) hφ
  choose vs hvs using hex_v
  have hv_unif : TendstoUniformlyOn vs u atTop (closure Ω) :=
    tendstoUniformlyOn_of_isAlexandrovDirichletSolution_source hΩo hΩc hb hne hstrict hφ hMfin
      hmass hvague hvs hu
  rw [Metric.tendstoUniformlyOn_iff] at hv_unif hφ_unif ⊢
  intro ε hε
  filter_upwards [hv_unif (ε / 2) (half_pos hε), hφ_unif (ε / 2) (half_pos hε)] with k hvk hφk
    y hy
  have hcomp_uv : |us k y - vs k y| ≤ ε / 2 := by
    have hus_k := isAlexandrovDirichletSolution_iff.1 (hus k)
    have hvs_k := isAlexandrovDirichletSolution_iff.1 (hvs k)
    by_cases hyΩ : y ∈ Ω
    · have hplus := isAlexandrovDirichletSolution_iff.1 ((hvs k).add_const (ε / 2))
      have hminus := isAlexandrovDirichletSolution_iff.1 ((hvs k).add_const (-(ε / 2)))
      have hhi : us k y ≤ vs k y + ε / 2 :=
        le_of_mongeAmpereMeasure_le_of_le_frontier (volume : Measure E) hΩo hb
          (hplus.1.subset subset_closure hΩc) (hus_k.1.subset subset_closure hΩc)
          hplus.2.1 hus_k.2.1 (hplus.2.2.2.trans hus_k.2.2.2.symm).le
          (fun z hz ↦ by
            have hdz := hφk z hz
            rw [Real.dist_eq, abs_lt] at hdz
            linarith [hus_k.2.2.1 hz, hvs_k.2.2.1 hz])
          hyΩ
      have hlo : vs k y - ε / 2 ≤ us k y := by
        have h := le_of_mongeAmpereMeasure_le_of_le_frontier (volume : Measure E) hΩo hb
          (hus_k.1.subset subset_closure hΩc) (hminus.1.subset subset_closure hΩc)
          hus_k.2.1 hminus.2.1 (hus_k.2.2.2.trans hminus.2.2.2.symm).le
          (fun z hz ↦ by
            have hdz := hφk z hz
            rw [Real.dist_eq, abs_lt] at hdz
            linarith [hus_k.2.2.1 hz, hvs_k.2.2.1 hz])
          hyΩ
        linarith
      rw [abs_le]; constructor <;> linarith
    · have hyfr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩
      rw [hus_k.2.2.1 hyfr, hvs_k.2.2.1 hyfr]
      have hdy := hφk y hyfr
      rw [Real.dist_eq, abs_sub_comm] at hdy
      exact hdy.le
  have h1 : dist (u y) (vs k y) < ε / 2 := hvk y hy
  have h2 : dist (vs k y) (us k y) ≤ ε / 2 := by rw [Real.dist_eq, abs_sub_comm]; exact hcomp_uv
  linarith [dist_triangle (u y) (vs k y) (us k y)]

end Stability

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: on the open unit disk `Ω = ball 0 1 ⊆ ℝ²`, the radial quadratic potential
`u(x) = (1 / 2) * ‖x‖ ^ 2 + (-1 / 2)` solves `IsAlexandrovDirichletSolution Ω volume 0 u`, with
`u 0 = -1 / 2` and `alexandrovDirichletSol Ω volume 0` agreeing with `u` on `closure Ω`. -/
theorem witness_unitBall_fin2_alexandrovDirichletSolution
    [DecidablePred (· ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 + (-1 / 2)
    IsAlexandrovDirichletSolution Ω volume 0 u ∧ u 0 = -1 / 2 ∧
      EqOn (alexandrovDirichletSol Ω volume 0) u (closure Ω) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 + (-1 / 2)
  have hconv : ConvexOn ℝ (closure Ω) u :=
    convexOn_mul_norm_sq_add (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).closure zero_le_one _
  have hcont : ContinuousOn u (closure Ω) := by fun_prop
  have hfr : EqOn u 0 (frontier Ω) := fun x hx ↦ by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm] at hx
    dsimp only [u, Pi.zero_apply]
    rw [hx]; norm_num
  have hMA : mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) = volume.restrict Ω := by
    have hq := mongeAmpereMeasure_ite_mul_norm_sq_add (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (U := Ω) isOpen_ball (convex_ball 0 1) (a := 1) zero_le_one (-1 / 2)
    simpa [u] using hq
  have hsol : IsAlexandrovDirichletSolution Ω volume 0 u :=
    isAlexandrovDirichletSolution_iff.2 ⟨hconv, hcont, hfr, hMA⟩
  exact ⟨hsol, by dsimp only [u]; norm_num,
    (eqOn_alexandrovDirichletSol isOpen_ball (convex_ball 0 1) isBounded_ball hsol).symm⟩

/-- Negative sharpness witness: on the open unit square `Ω = (0, 1)² ⊆ ℝ²` (which fails
`HasStrictSupportingHyperplanes`), the continuous boundary datum `φ(x) = -(x 0 - 1 / 2) ^ 2`
admits no unweighted Alexandrov Dirichlet solution `u` for `ν = 0`, because convexity along the
flat bottom segment `[0, 1] × {0}` is incompatible with strictly concave boundary values. -/
theorem witness_not_exists_alexandrovDirichletSolution_unitSquare_fin2
    [DecidablePred (· ∈ {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1})] :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0 - 1 / 2) ^ 2
    ContinuousOn φ (frontier Ω) ∧ ¬ ∃ u, IsAlexandrovDirichletSolution Ω 0 φ u := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0 - 1 / 2) ^ 2
  have hφ_cont : ContinuousOn φ (frontier Ω) := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    exact (((h0.sub continuous_const).pow 2).neg).continuousOn
  refine ⟨hφ_cont, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨hconv, -, hfr, -⟩ := isAlexandrovDirichletSolution_iff.1 hu
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hcl_of : ∀ (x : EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1) → x ∈ closure Ω := fun x hx ↦ by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 4) (ε / 4)
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ (1 - δ) * x i + δ * (1 / 2))
    refine ⟨y, fun i ↦ ?_, ?_⟩
    · have hxi := hx i
      have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
      change (1 - δ) * x i + δ * (1 / 2) ∈ Ioo (0 : ℝ) 1
      constructor <;> nlinarith [hxi.1, hxi.2]
    · rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hterm : ∀ i : Fin 2, ‖(x - y) i‖ ^ 2 ≤ (δ / 2) ^ 2 := fun i ↦ by
        have hxi := hx i
        change ‖x i - ((1 - δ) * x i + δ * (1 / 2))‖ ^ 2 ≤ (δ / 2) ^ 2
        rw [Real.norm_eq_abs, sq_abs,
          show x i - ((1 - δ) * x i + δ * (1 / 2)) = δ * (x i - 1 / 2) by ring, mul_pow]
        have habs : (x i - 1 / 2) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [hxi.1, hxi.2]
        nlinarith [sq_nonneg δ]
      have hsum : ∑ i : Fin 2, ‖(x - y) i‖ ^ 2 ≤ δ ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp; nlinarith [sq_nonneg δ])
      have hsqrt : Real.sqrt (∑ i : Fin 2, ‖(x - y) i‖ ^ 2) ≤ δ :=
        (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hδpos.le)
      linarith [min_le_right (1 / 4 : ℝ) (ε / 4)]
  have hΩo : IsOpen Ω := by
    rw [show Ω = ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Ioo (0 : ℝ) 1 by
      ext x; simp [Ω]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hfr_of : ∀ (x : EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1) → x 1 = 0 → x ∈ frontier Ω := fun x hx hx1 ↦
    hΩo.frontier_eq.symm ▸ ⟨hcl_of x hx, fun h ↦ by linarith [(h 1).1]⟩
  have ha_fr : a ∈ frontier Ω := hfr_of a (fun i ↦ by fin_cases i <;> norm_num [a]) (by simp [a])
  have hb_fr : b ∈ frontier Ω := hfr_of b (fun i ↦ by fin_cases i <;> norm_num [b]) (by simp [b])
  have hx₀_fr : x₀ ∈ frontier Ω :=
    hfr_of x₀ (fun i ↦ by fin_cases i <;> norm_num [x₀]) (by simp [x₀])
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = x₀ := by
    ext i; fin_cases i <;> norm_num [a, b, x₀]
  have hineq := hconv.2 (frontier_subset_closure ha_fr) (frontier_subset_closure hb_fr)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, hfr hx₀_fr, hfr ha_fr, hfr hb_fr] at hineq
  norm_num [φ, a, b, x₀] at hineq

end Witnesses

end TauCeti

end
