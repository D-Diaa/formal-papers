/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.AlexandrovDirichlet.Existence

import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Zero and Affine Boundary Data on General Bounded Convex Domains

Let `E` be a nontrivial finite-dimensional real inner product space equipped with its Borel
σ-algebra and Lebesgue measure `volume`, and let `Ω ⊆ E` be a nonempty bounded open convex domain.
Without `HasStrictSupportingHyperplanes Ω`, continuous boundary data need not admit any convex
extension to `closure Ω` (for example, strictly concave data along a flat edge of `(0, 1)²`). When
the boundary datum vanishes identically—or, in the unweighted problem, is affine—the strict
supporting hyperplane assumption can be dropped completely:

1. **Zero-boundary Dirichlet convex envelope**: `boundaryConvexEnvelope Ω 0` vanishes identically on
   `closure Ω`, is continuous on `closure Ω`, vanishes on `frontier Ω`, and has zero Aleksandrov
   Monge–Ampère measure on `E`.
2. **Uniform zero-boundary collar control**: convexity bounds any zero-boundary convex solution from
   above by `0`, while the Aleksandrov maximum principle controls `u` from below near every
   `x₀ ∈ frontier Ω` uniformly under an unweighted Monge–Ampère mass bound `MA_u(Ω) ≤ M < ⊤`.
3. **Gradient-weighted zero-boundary existence**: the Perron construction with `boundaryCone` lower
   barriers and atomic vague approximation yields gradient-weighted Alexandrov Dirichlet solutions
   for zero boundary data on arbitrary nonempty bounded open convex domains.
4. **Unweighted zero- and affine-boundary well-posedness and flat-boundary witness**: unit-weight
   specialization and `IsAlexandrovDirichletSolution.add_affine` solve the unweighted Alexandrov
   Dirichlet problem for `0` and for `x ↦ ⟪p₀, x⟫_ℝ + c₀` on arbitrary nonempty bounded open convex
   domains, witnessed on the open unit square `(0, 1)² ⊆ ℝ²` where `HasStrictSupportingHyperplanes`
   fails.

## Main declarations

* `AlexandrovDirichlet.boundaryConvexEnvelope_eq_zero`,
  `AlexandrovDirichlet.continuousOn_boundaryConvexEnvelope_zero`,
  `AlexandrovDirichlet.boundaryConvexEnvelope_zero_eqOn_frontier`,
  `AlexandrovDirichlet.mongeAmpereMeasure_ite_boundaryConvexEnvelope_zero_eq_zero`: exact
  vanishing, continuity, frontier attainment, and zero Monge–Ampère measure of
  `boundaryConvexEnvelope Ω 0` without strict supporting hyperplanes.
* `AlexandrovDirichlet.exists_nhds_barrier_of_mongeAmpereMeasure_le_zero`: uniform zero-boundary
  collar oscillation control near `frontier Ω` without strict supporting hyperplanes.
* `AlexandrovDirichlet.exists_isWeightedAlexandrovDirichletSolution_of_atomic_zero`,
  `AlexandrovDirichlet.exists_isWeightedAlexandrovDirichletSolution_zero`: gradient-weighted
  Alexandrov Dirichlet existence for zero boundary data on general nonempty bounded open convex
  domains.
* `AlexandrovDirichlet.exists_isAlexandrovDirichletSolution_zero`,
  `AlexandrovDirichlet.alexandrovDirichletSol_spec_zero`,
  `AlexandrovDirichlet.alexandrovDirichletSol_zero_nonpos`,
  `AlexandrovDirichlet.exists_isAlexandrovDirichletSolution_of_affine`,
  `AlexandrovDirichlet.alexandrovDirichletSol_spec_of_affine`: unweighted Alexandrov Dirichlet
  existence, canonical witness specification, and nonpositivity for zero and affine boundary data.
* `AlexandrovDirichlet.witness_unitSquare_fin2_alexandrovDirichletSolution_zero`: non-vacuity
  witness on the open unit square `(0, 1)² ⊆ ℝ²` failing `HasStrictSupportingHyperplanes`.
-/

public section

noncomputable section

namespace AlexandrovDirichlet

open TauCeti MeasureTheory Measure Set Filter Metric Module Bornology
open scoped Topology ENNReal NNReal CompactlySupported InnerProductSpace Pointwise

/-! ### 1. Zero-Boundary Dirichlet Convex Envelope -/

section ZeroEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- On any nonempty bounded open convex domain `Ω ⊆ E`, the homogeneous Dirichlet convex envelope of
zero boundary data vanishes identically on `closure Ω` without requiring strict supporting
hyperplanes. -/
theorem boundaryConvexEnvelope_eq_zero
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) :
    EqOn (boundaryConvexEnvelope Ω 0) 0 (closure Ω) := by
  intro x hx
  have h0 : ContinuousOn (0 : E → ℝ) (frontier Ω) := continuousOn_const
  have hlo := affine_le_boundaryConvexEnvelope hΩo hΩc hb hne h0 (p := 0) (c := 0)
    (fun _ _ ↦ by simp) hx
  have hhi := boundaryConvexEnvelope_le_affine hΩo hΩc hb hne h0 (p := 0) (c := 0)
    (fun _ _ ↦ by simp) hx
  simp only [inner_zero_left, zero_add, Pi.zero_apply] at hlo hhi ⊢
  exact le_antisymm hhi hlo

/-- On any nonempty bounded open convex domain `Ω ⊆ E`, `boundaryConvexEnvelope Ω 0` is continuous
on `closure Ω`. -/
theorem continuousOn_boundaryConvexEnvelope_zero
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) :
    ContinuousOn (boundaryConvexEnvelope Ω 0) (closure Ω) :=
  (continuousOn_const : ContinuousOn (0 : E → ℝ) (closure Ω)).congr
    (boundaryConvexEnvelope_eq_zero hΩo hΩc hb hne)

/-- On any nonempty bounded open convex domain `Ω ⊆ E`, `boundaryConvexEnvelope Ω 0` vanishes on
`frontier Ω`. -/
theorem boundaryConvexEnvelope_zero_eqOn_frontier
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) :
    EqOn (boundaryConvexEnvelope Ω 0) 0 (frontier Ω) :=
  (boundaryConvexEnvelope_eq_zero hΩo hΩc hb hne).mono frontier_subset_closure

/-- Any convex function continuous on `closure Ω` and nonpositive on `frontier Ω` is nonpositive
throughout `closure Ω`. -/
private lemma nonpos_on_closure_of_convexOn_of_frontier_nonpos
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {w : E → ℝ} (hwc : ConvexOn ℝ (closure Ω) w) (hwcont : ContinuousOn w (closure Ω))
    (hwfr : ∀ z ∈ frontier Ω, w z ≤ 0) {x : E} (hx : x ∈ closure Ω) :
    w x ≤ 0 :=
  (le_boundaryConvexEnvelope hΩo hΩc hb hne continuousOn_const hwc hwcont hwfr hx).trans_eq
    (boundaryConvexEnvelope_eq_zero hΩo hΩc hb hne hx)

section ZeroEnvelopeMeasure

variable [MeasurableSpace E] [BorelSpace E]

/-- On any nonempty bounded open convex domain `Ω ⊆ E`, the Aleksandrov Monge–Ampère measure of
`boundaryConvexEnvelope Ω 0` (extended by `⊤` outside `Ω`) vanishes identically on `E`. -/
theorem mongeAmpereMeasure_ite_boundaryConvexEnvelope_zero_eq_zero
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) :
    mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ Ω then (boundaryConvexEnvelope Ω 0 x : EReal) else ⊤) = 0 := by
  have hfn : (fun x ↦ if x ∈ Ω then (boundaryConvexEnvelope Ω 0 x : EReal) else ⊤) =
      fun x ↦ if x ∈ Ω then ((0 : ℝ) : EReal) else ⊤ := by
    ext x
    split_ifs with hx
    · rw [boundaryConvexEnvelope_eq_zero hΩo hΩc hb hne (subset_closure hx), Pi.zero_apply]
    · rfl
  rw [hfn]
  exact mongeAmpereMeasure_ite_const (volume : Measure E) 0

end ZeroEnvelopeMeasure

end ZeroEnvelope

/-! ### 2. Uniform Zero-Boundary Collar Control -/

section ZeroCollar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Pointwise Aleksandrov negative-part power bound under a finite Monge–Ampère mass bound `≤ M`
and zero frontier trace. -/
private lemma neg_pow_le_mul_infDist_of_mongeAmpereMeasure_le_zero
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    {M : ℝ≥0∞} (hMfin : M ≠ ⊤) {u : E → ℝ}
    (huc : ConvexOn ℝ (closure Ω) u) (hucont : ContinuousOn u (closure Ω))
    (hufr : EqOn u 0 (frontier Ω))
    (hMA : mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω ≤ M)
    {y : E} (hyΩ : y ∈ Ω) (huy : u y < 0) :
    (-u y) ^ finrank ℝ E ≤
      (2 ^ (finrank ℝ E + 1) * diam Ω ^ (finrank ℝ E - 1) * M.toReal /
        ((volume : Measure E) (ball 0 1)).toReal) * infDist y Ωᶜ := by
  set n := finrank ℝ E
  have hvol_pos : 0 < ((volume : Measure E) (ball 0 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_ne_top
  have hAMP := (ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure (volume : Measure E)
    hΩo hb (huc.subset subset_closure hΩc) hucont (fun z hz ↦ (hufr hz).ge) hyΩ).trans
    (mul_le_mul_of_nonneg_left hMA zero_le)
  have hne_top_rhs :
      (2 : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (diam Ω ^ (n - 1) * infDist y Ωᶜ) * M ≠ ⊤ := by
    finiteness
  have hreal := ENNReal.toReal_mono hne_top_rhs hAMP
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg diam_nonneg _) infDist_nonneg),
    ← le_div_iff₀ hvol_pos] at hreal
  exact hreal.trans_eq (by ring)

/-- **Uniform boundary collar control for zero boundary data.** Let `Ω ⊆ E` (`[Nontrivial E]`) be a
nonempty bounded open convex domain (without assuming `HasStrictSupportingHyperplanes Ω`), and let
`M < ⊤`. For every `x₀ ∈ frontier Ω` and `ε > 0`, there exists `δ > 0` such that every convex
function `u` continuous on `closure Ω` with `EqOn u 0 (frontier Ω)` and `MA_u(Ω) ≤ M` satisfies
`-2 * ε ≤ u y ∧ u y ≤ 0` for all `y ∈ closure Ω` with `dist y x₀ < δ`. -/
theorem exists_nhds_barrier_of_mongeAmpereMeasure_le_zero
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {M : ℝ≥0∞} (hMfin : M ≠ ⊤)
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : E → ℝ}, ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) →
      EqOn u 0 (frontier Ω) →
      mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω ≤ M →
      ∀ y ∈ closure Ω, dist y x₀ < δ → -2 * ε ≤ u y ∧ u y ≤ 0 := by
  set n := finrank ℝ E
  set C : ℝ := 2 ^ (n + 1) * diam Ω ^ (n - 1) * M.toReal /
    ((volume : Measure E) (ball 0 1)).toReal
  have hC0 : 0 ≤ C := by positivity
  set δ : ℝ := ε ^ n / (C + 1)
  refine ⟨δ, by positivity, fun {u} huc hucont hufr hMA y hy hdist ↦ ?_⟩
  have hupper : u y ≤ 0 :=
    nonpos_on_closure_of_convexOn_of_frontier_nonpos hΩo hΩc hb hne huc hucont
      (fun z hz ↦ (hufr hz).le) hy
  refine ⟨?_, hupper⟩
  by_cases hyΩ : y ∈ Ω
  · rcases eq_or_lt_of_le hupper with huy0 | huy0
    · linarith
    · have hpow_le := neg_pow_le_mul_infDist_of_mongeAmpereMeasure_le_zero hΩo hΩc hb hMfin huc
        hucont hufr hMA hyΩ huy0
      have hinf_le : infDist y Ωᶜ ≤ dist y x₀ :=
        infDist_le_dist_of_mem (hΩo.frontier_eq ▸ hx₀).2
      have hpow_lt : (-u y) ^ n < ε ^ n := by
        calc (-u y) ^ n ≤ C * infDist y Ωᶜ := hpow_le
          _ ≤ C * dist y x₀ := mul_le_mul_of_nonneg_left hinf_le hC0
          _ ≤ (C + 1) * dist y x₀ :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
          _ < (C + 1) * δ := mul_lt_mul_of_pos_left hdist (by positivity)
          _ = ε ^ n := mul_div_cancel₀ _ (by positivity)
      have hlt : -u y < ε := by
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (pow_le_pow_left₀ hε.le hge n) hpow_lt
      linarith
  · rw [hufr (hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩), Pi.zero_apply]
    linarith

/-- Global uniform `L^∞` bound on `Ω` for convex functions continuous on `closure Ω` with zero
boundary data and unweighted Monge–Ampère mass bounded by `M < ⊤`. -/
private lemma exists_abs_le_of_mongeAmpereMeasure_le_zero
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {M : ℝ≥0∞} (hMfin : M ≠ ⊤) :
    ∃ B : ℝ, ∀ {u : E → ℝ}, ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) →
      EqOn u 0 (frontier Ω) →
      mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω ≤ M →
      ∀ z ∈ Ω, |u z| ≤ B := by
  obtain ⟨w₀, hw₀⟩ : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb)⟩
  set n := finrank ℝ E
  set C : ℝ := 2 ^ (n + 1) * diam Ω ^ (n - 1) * M.toReal /
    ((volume : Measure E) (ball 0 1)).toReal
  have hC0 : 0 ≤ C := by positivity
  refine ⟨(C * diam Ω + 1) ^ ((n : ℝ)⁻¹), fun {u} huc hucont hufr hMA z hz ↦ ?_⟩
  have hupper : u z ≤ 0 :=
    nonpos_on_closure_of_convexOn_of_frontier_nonpos hΩo hΩc hb hne huc hucont
      (fun w hw ↦ (hufr hw).le) (subset_closure hz)
  have hB0 : 0 ≤ (C * diam Ω + 1) ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg (by positivity) _
  refine abs_le.2 ⟨?_, hupper.trans hB0⟩
  rcases eq_or_lt_of_le hupper with huz0 | huz0
  · linarith
  · have hpow_le := neg_pow_le_mul_infDist_of_mongeAmpereMeasure_le_zero hΩo hΩc hb hMfin huc
      hucont hufr hMA hz huz0
    have hinf_diam : infDist z Ωᶜ ≤ diam Ω :=
      (infDist_le_dist_of_mem (hΩo.frontier_eq ▸ hw₀).2).trans
        ((dist_le_diam_of_mem hb.closure (subset_closure hz) (frontier_subset_closure hw₀)).trans_eq
          (diam_closure Ω))
    have hpow_le' : (-u z) ^ n ≤ C * diam Ω + 1 := by
      linarith [mul_le_mul_of_nonneg_left hinf_diam hC0]
    have hfn : n ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
    have hle_rpow : -u z ≤ (C * diam Ω + 1) ^ ((n : ℝ)⁻¹) := by
      calc -u z = ((-u z) ^ n) ^ ((n : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by linarith) hfn).symm
        _ ≤ (C * diam Ω + 1) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg (by linarith) n) hpow_le' (by positivity)
    linarith

/-- Extending a locally uniform limit on `Ω` of convex functions with zero boundary data and
uniformly bounded Monge–Ampère mass `≤ M < ⊤` by `0` outside `Ω` yields a convex continuous
function on `closure Ω` without requiring strict supporting hyperplanes. -/
private lemma convexOn_continuousOn_extend_of_tendstoLocallyUniformlyOn_zero
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {M : ℝ≥0∞} (hMfin : M ≠ ⊤)
    {us : ℕ → E → ℝ} (hconv : ∀ k, ConvexOn ℝ (closure Ω) (us k))
    (hcont : ∀ k, ContinuousOn (us k) (closure Ω))
    (hfr : ∀ k, EqOn (us k) 0 (frontier Ω))
    (hMA : ∀ k, mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ Ω then (us k z : EReal) else ⊤) Ω ≤ M)
    {u₀ : E → ℝ} (hu₀_conv : ConvexOn ℝ Ω u₀)
    (hloc : TendstoLocallyUniformlyOn us u₀ atTop Ω) :
    let u : E → ℝ := fun z ↦ if z ∈ Ω then u₀ z else 0
    ConvexOn ℝ (closure Ω) u ∧ ContinuousOn u (closure Ω) ∧ EqOn u 0 (frontier Ω) ∧
      EqOn u u₀ Ω := by
  let u : E → ℝ := fun z ↦ if z ∈ Ω then u₀ z else 0
  have hu_eq_u₀ : EqOn u u₀ Ω := fun z hz ↦ by simp [u, hz]
  have hu_fr : EqOn u 0 (frontier Ω) := fun z hz ↦ by simp [u, (hΩo.frontier_eq ▸ hz).2]
  have hu_conv_Ω : ConvexOn ℝ Ω u := hu₀_conv.congr hu_eq_u₀.symm
  have hu_cont : ContinuousOn u (closure Ω) := by
    have hu_int : ContinuousOn u Ω := hu_conv_Ω.continuousOn hΩo
    intro x₀ hx₀
    by_cases hx₀Ω : x₀ ∈ Ω
    · exact (hu_int.continuousAt (hΩo.mem_nhds hx₀Ω)).continuousWithinAt
    · have hx₀fr : x₀ ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hx₀, hx₀Ω⟩
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbar⟩ := exists_nhds_barrier_of_mongeAmpereMeasure_le_zero hΩo hΩc hb hne
        hMfin hx₀fr (ε := ε / 3) (by positivity)
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq, hu_fr hx₀fr, Pi.zero_apply, sub_zero]
      by_cases hyΩ : y ∈ Ω
      · have hlim_y : Tendsto (fun n ↦ us n y) atTop (𝓝 (u y)) := by
          rw [hu_eq_u₀ hyΩ]; exact hloc.tendsto_at hyΩ
        have hlo_y : -2 * (ε / 3) ≤ u y :=
          ge_of_tendsto hlim_y (Eventually.of_forall fun n ↦
            (hbar (hconv n) (hcont n) (hfr n) (hMA n) y hy hdist).1)
        have hhi_y : u y ≤ 0 :=
          le_of_tendsto hlim_y (Eventually.of_forall fun n ↦
            (hbar (hconv n) (hcont n) (hfr n) (hMA n) y hy hdist).2)
        rw [abs_lt]; constructor <;> linarith
      · rw [hu_fr (hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩), Pi.zero_apply, abs_zero]
        exact hε
  exact ⟨hu_conv_Ω.closure_of_continuousOn hu_cont, hu_cont, hu_fr, hu_eq_u₀⟩

end ZeroCollar

/-! ### 3. Gradient-Weighted Zero-Boundary Perron Existence -/

section DiracHelpers

variable {E : Type*} [MeasurableSpace E]

/-- Evaluation of a finite weighted sum of Dirac measures on a measurable set `A`. -/
private lemma finset_sum_smul_dirac_apply (S : Finset E) (β : E → ℝ)
    {A : Set E} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) A =
      ∑ z ∈ S.filter (· ∈ A), ENNReal.ofReal (β z) := by
  rw [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_filter_add_sum_filter_not S (· ∈ A)]
  have h0 : ∑ z ∈ S.filter (fun z ↦ z ∉ A), (ENNReal.ofReal (β z) • Measure.dirac z) A = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rw [_root_.smul_apply, Measure.dirac_apply' _ hA,
        indicator_of_notMem (Finset.mem_filter.1 hz).2, smul_eq_mul, mul_zero]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun z hz ↦ by
    rw [_root_.smul_apply, Measure.dirac_apply' _ hA,
      indicator_of_mem (Finset.mem_filter.1 hz).2, Pi.one_apply, smul_eq_mul, mul_one]

/-- A finite sum of Dirac masses supported in an open set `Ω` vanishes on `Ωᶜ` and equals its
restriction to `Ω`. -/
private lemma fintype_sum_smul_dirac_compl_and_restrict {N : ℕ} {Ω : Set E} (hΩ : MeasurableSet Ω)
    (x : Fin N → E) (hx : ∀ i, x i ∈ Ω) (α : Fin N → ℝ) :
    (∑ i : Fin N, ENNReal.ofReal (α i) • Measure.dirac (x i)) Ωᶜ = 0 ∧
      (∑ i : Fin N, ENNReal.ofReal (α i) • Measure.dirac (x i)).restrict Ω =
        ∑ i : Fin N, ENNReal.ofReal (α i) • Measure.dirac (x i) := by
  have h0 : (∑ i : Fin N, ENNReal.ofReal (α i) • Measure.dirac (x i)) Ωᶜ = 0 := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [_root_.smul_apply, Measure.dirac_apply' _ hΩ.compl,
        indicator_of_notMem (not_not.2 (hx i)), smul_eq_mul, mul_zero]
  exact ⟨h0, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h0)⟩

section SingletonDirac

variable [MeasurableSingletonClass E]

/-- A finite sum of Dirac masses is bounded above by `μ` once each singleton atom is bounded above
by `μ {z}`. -/
private lemma finset_sum_smul_dirac_le_of_atoms (S : Finset E)
    (β : E → ℝ) {μ : Measure E} (hAtom : ∀ z ∈ S, ENNReal.ofReal (β z) ≤ μ {z}) :
    (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ μ := by
  classical
  rw [Measure.le_iff]
  intro A hA
  rw [finset_sum_smul_dirac_apply S β hA]
  calc ∑ z ∈ S.filter (· ∈ A), ENNReal.ofReal (β z)
      ≤ ∑ z ∈ S.filter (· ∈ A), μ {z} :=
        Finset.sum_le_sum fun z hz ↦ hAtom z (Finset.mem_filter.1 hz).1
    _ = μ (⋃ z ∈ S.filter (· ∈ A), {z}) := by
        rw [measure_biUnion_finset (fun z₁ _ z₂ _ hne ↦ disjoint_singleton.2 hne)
          (fun z _ ↦ measurableSet_singleton z)]
    _ ≤ μ A :=
        measure_mono (iUnion₂_subset fun z hz ↦ singleton_subset_iff.2 (Finset.mem_filter.1 hz).2)

/-- Lower bound on a single atom from a measure inequality against a finite Dirac sum. -/
private lemma ofReal_le_of_finset_sum_smul_dirac_le (S : Finset E)
    (β : E → ℝ) {μ : Measure E}
    (hle : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ μ) {z : E} (hz : z ∈ S) :
    ENNReal.ofReal (β z) ≤ μ {z} := by
  have h1 := hle {z}
  rw [FunLike.coe_sum, Finset.sum_apply] at h1
  refine le_trans ?_ h1
  calc ENNReal.ofReal (β z) = (ENNReal.ofReal (β z) • Measure.dirac z) {z} := by simp
    _ ≤ ∑ w ∈ S, (ENNReal.ofReal (β w) • Measure.dirac w) {z} :=
        Finset.single_le_sum (f := fun w ↦ (ENNReal.ofReal (β w) • Measure.dirac w) {z})
          (fun _ _ ↦ zero_le) hz

end SingletonDirac

end DiracHelpers

section RadialShrink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotone radial shrinkage around `p ∈ interior K` covers `interior K` inside `K`. -/
private lemma interior_subset_iUnion_radial_shrink_and_monotone {K : Set E} (hKc : Convex ℝ K)
    {p : E} (hp : p ∈ interior K) :
    interior K ⊆ ⋃ n : ℕ, (fun q : E ↦ p + (1 - 1 / ((n : ℝ) + 2)) • (q - p)) '' K ∧
      Monotone (fun n : ℕ ↦ (fun q : E ↦ p + (1 - 1 / ((n : ℝ) + 2)) • (q - p)) '' K) := by
  have hpK : p ∈ K := interior_subset hp
  have ht0 : ∀ n : ℕ, 0 < 1 - 1 / ((n : ℝ) + 2) := fun n ↦ by
    rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · intro q hq
    have hmem : (fun s : ℝ ↦ p + (1 + s) • (q - p)) ⁻¹' interior K ∈ 𝓝 (0 : ℝ) :=
      (isOpen_interior.preimage (by fun_prop)).mem_nhds (by simpa using hq)
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hmem
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    set x : E := p + (1 + 1 / ((n : ℝ) + 1)) • (q - p)
    have hxK : x ∈ K := interior_subset <| hball <| by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos Nat.one_div_pos_of_nat]; exact hn
    refine mem_iUnion.2 ⟨n, x, hxK, ?_⟩
    have hx_sub : x - p = (1 + 1 / ((n : ℝ) + 1)) • (q - p) := by simp [x]
    have hmul : (1 - 1 / ((n : ℝ) + 2)) * (1 + 1 / ((n : ℝ) + 1)) = 1 := by field_simp; ring
    dsimp only
    rw [hx_sub, smul_smul, hmul, one_smul, add_sub_cancel]
  · intro m n hmn
    rintro _ ⟨q, hq, rfl⟩
    set s₁ : ℝ := 1 - 1 / ((m : ℝ) + 2)
    set s₂ : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hs₁0 : 0 < s₁ := ht0 m
    have hs₂0 : 0 < s₂ := ht0 n
    have hs₁₂ : s₁ ≤ s₂ := by dsimp only [s₁, s₂]; gcongr
    set y : E := (1 - s₁ / s₂) • p + (s₁ / s₂) • q
    have hyK : y ∈ K := hKc hpK hq (sub_nonneg.2 ((div_le_one hs₂0).2 hs₁₂)) (by positivity)
      (by ring)
    refine ⟨y, hyK, ?_⟩
    have hy_sub : y - p = (s₁ / s₂) • (q - p) := by
      simp only [y, sub_smul, one_smul, smul_sub]; abel
    dsimp only
    rw [hy_sub, smul_smul, mul_div_cancel₀ _ hs₂0.ne']

end RadialShrink

section ShiftedAffine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity and concavity of the shifted affine function `y ↦ c + ⟪y - x₀, p⟫_ℝ` on a convex
set `s`. -/
private lemma convexOn_and_concaveOn_add_inner_sub {s : Set E} (hs : Convex ℝ s)
    (c : ℝ) (x₀ p : E) :
    ConvexOn ℝ s (fun y ↦ c + ⟪y - x₀, p⟫_ℝ) ∧ ConcaveOn ℝ s (fun y ↦ c + ⟪y - x₀, p⟫_ℝ) := by
  have heq : ∀ y : E, ((innerSL ℝ p).toLinearMap y + (c - ⟪p, x₀⟫_ℝ)) = c + ⟪y - x₀, p⟫_ℝ :=
    fun y ↦ by
      simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left]
      rw [real_inner_comm p y, real_inner_comm p x₀]; ring
  exact ⟨(((innerSL ℝ p).toLinearMap.convexOn hs).add_const (c - ⟪p, x₀⟫_ℝ)).congr
      (fun y _ ↦ heq y),
    (((innerSL ℝ p).toLinearMap.concaveOn hs).add_const (c - ⟪p, x₀⟫_ℝ)).congr
      (fun y _ ↦ heq y)⟩

end ShiftedAffine

section WeightedZeroBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Explicit zero-boundary lower barrier in the weighted Perron family for a finite atomic source
supported in `S ⊆ Ω`, constructed from superadditivity of `mongeAmpereMeasure` on `boundaryCone`. -/
private lemma exists_atomic_weightedPerron_lowerBarrier_zero
    {ϑ : E → ℝ} {cϑ : ℝ} (hcϑ : 0 < cϑ) (hϑlb : ∀ᵐ p ∂(volume : Measure E), cϑ ≤ ϑ p)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (S : Finset E) (hSΩ : ∀ z ∈ S, z ∈ Ω) (β : E → ℝ) :
    ∃ vL : E → ℝ, ConvexOn ℝ (closure Ω) vL ∧ ContinuousOn vL (closure Ω) ∧
      EqOn vL 0 (frontier Ω) ∧
      (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω vL := by
  classical
  let volCone : E → ℝ≥0∞ := fun z ↦ (volume : Measure E)
    (subdifferential (innerₗ E) (fun y ↦ if y ∈ Ω then (boundaryCone Ω z y : EReal) else ⊤) z)
  let L : E → ℝ := fun z ↦
    1 + (max 0 (β z) / (cϑ * (volCone z).toReal)) ^ ((finrank ℝ E : ℝ)⁻¹)
  have hLpos : ∀ z, 0 < L z := fun z ↦ by
    have : 0 ≤ (max 0 (β z) / (cϑ * (volCone z).toReal)) ^ ((finrank ℝ E : ℝ)⁻¹) :=
      Real.rpow_nonneg (div_nonneg (le_max_left 0 _) (mul_nonneg hcϑ.le ENNReal.toReal_nonneg)) _
    linarith
  have hind : ∀ (T : Finset E), (∀ z ∈ T, z ∈ Ω) →
      ConvexOn ℝ (closure Ω) (fun y ↦ ∑ z ∈ T, L z * boundaryCone Ω z y) ∧
      ContinuousOn (fun y ↦ ∑ z ∈ T, L z * boundaryCone Ω z y) (closure Ω) ∧
      EqOn (fun y ↦ ∑ z ∈ T, L z * boundaryCone Ω z y) 0 (frontier Ω) ∧
      (∑ z ∈ T, (ENNReal.ofReal (L z ^ finrank ℝ E) * volCone z) • Measure.dirac z) ≤
        mongeAmpereMeasure volume
          (fun y ↦ if y ∈ Ω then ((∑ z ∈ T, L z * boundaryCone Ω z y : ℝ) : EReal) else ⊤) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨?_, ?_, fun _ _ ↦ by simp, by simpa using Measure.zero_le _⟩
      · simpa using convexOn_const (0 : ℝ) hΩc.closure
      · simpa using (continuousOn_const : ContinuousOn (fun _ : E ↦ (0 : ℝ)) (closure Ω))
    | insert a T ha ih =>
      obtain ⟨hconvT, hcontT, hfrT, hMAT⟩ := ih fun z hz ↦ hT z (Finset.mem_insert_of_mem hz)
      have haΩ : a ∈ Ω := hT a (Finset.mem_insert_self a T)
      have ha_conv : ConvexOn ℝ (closure Ω) (fun y ↦ L a * boundaryCone Ω a y) :=
        (((convexOn_boundaryCone hΩo hΩc haΩ).subset (subset_univ _) hΩc.closure).smul
          (hLpos a).le).congr fun _ _ ↦ rfl
      have ha_cont : ContinuousOn (fun y ↦ L a * boundaryCone Ω a y) (closure Ω) :=
        continuousOn_const.mul (continuous_boundaryCone hΩo hΩc haΩ).continuousOn
      simp_rw [Finset.sum_insert ha]
      refine ⟨ha_conv.add hconvT, ha_cont.add hcontT, fun y hy ↦ ?_, ?_⟩
      · simp only [Pi.zero_apply, boundaryCone_eq_zero_of_mem_frontier hΩo hΩc haΩ hy, mul_zero,
          zero_add]
        exact hfrT hy
      · have hMA_a : mongeAmpereMeasure (volume : Measure E)
            (fun y ↦ if y ∈ Ω then ((L a * boundaryCone Ω a y : ℝ) : EReal) else ⊤) =
            (ENNReal.ofReal (L a ^ finrank ℝ E) * volCone a) • Measure.dirac a := by
          rw [mongeAmpereMeasure_ite_mul_of_pos volume (hLpos a),
            mongeAmpereMeasure_ite_boundaryCone AbsolutelyContinuous.rfl hΩo hΩc haΩ, smul_smul]
        exact (add_le_add hMA_a.ge hMAT).trans
          (mongeAmpereMeasure_ite_add_le hΩo (ha_conv.subset subset_closure hΩc)
            (hconvT.subset subset_closure hΩc))
  obtain ⟨hvL_conv, hvL_cont, hvL_fr, hvL_MA_vol⟩ := hind S hSΩ
  refine ⟨fun y ↦ ∑ z ∈ S, L z * boundaryCone Ω z y, hvL_conv, hvL_cont, hvL_fr, ?_⟩
  have hsmul_vol : ENNReal.ofReal cϑ •
        (∑ z ∈ S, (ENNReal.ofReal (L z ^ finrank ℝ E) * volCone z) • Measure.dirac z) ≤
      ENNReal.ofReal cϑ • mongeAmpereMeasure volume
        (fun y ↦ if y ∈ Ω then ((∑ z ∈ S, L z * boundaryCone Ω z y : ℝ) : EReal) else ⊤) := by
    rw [Measure.le_iff]
    intro s _
    simpa only [_root_.smul_apply, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (hvL_MA_vol s) zero_le
  refine (le_trans ?_ hsmul_vol).trans
    (smul_mongeAmpereMeasure_ite_le_weightedMongeAmpereMeasure hcϑ.le hϑlb Ω _)
  rw [Finset.smul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  rw [smul_smul]
  suffices ENNReal.ofReal (β z) ≤
      ENNReal.ofReal cϑ * (ENNReal.ofReal (L z ^ finrank ℝ E) * volCone z) by
    rw [Measure.le_iff]
    intro s _
    simpa only [_root_.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_right this zero_le
  have hzΩ : z ∈ Ω := hSΩ z hz
  have hpos_v : 0 < volCone z := volume_subdifferential_ite_boundaryCone_self_pos hΩo hb hzΩ
  have hfin_v : volCone z ≠ ⊤ := by
    have hkc : IsCompact (subdifferential (innerₗ E)
        (fun y ↦ if y ∈ Ω then (boundaryCone Ω z y : EReal) else ⊤) z) := by
      rw [← subgradientImage_singleton]
      exact isCompact_subgradientImage
        (convexOn_iff_convex_epigraph_ite.1
          ((convexOn_boundaryCone hΩo hΩc hzΩ).subset (subset_univ Ω) hΩc))
        ite_ne_bot isCompact_singleton
        (by rw [setOf_ite_ne_top, hΩo.interior_eq, singleton_subset_iff]; exact hzΩ)
    exact hkc.measure_lt_top.ne
  rw [← mul_assoc, ← ENNReal.ofReal_mul hcϑ.le, ← ENNReal.ofReal_toReal hfin_v,
    ← ENNReal.ofReal_mul (mul_nonneg hcϑ.le (pow_nonneg (hLpos z).le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hvol_r : 0 < (volCone z).toReal := ENNReal.toReal_pos hpos_v.ne' hfin_v
  have hfn : (finrank ℝ E : ℕ) ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
  have hq_nn : 0 ≤ max 0 (β z) / (cϑ * (volCone z).toReal) :=
    div_nonneg (le_max_left 0 _) (mul_pos hcϑ hvol_r).le
  have hrpow_le : (max 0 (β z) / (cϑ * (volCone z).toReal)) ^ ((finrank ℝ E : ℝ)⁻¹) ≤ L z := by
    dsimp only [L]; linarith
  have hpow : β z / (cϑ * (volCone z).toReal) ≤ L z ^ finrank ℝ E := by
    calc β z / (cϑ * (volCone z).toReal)
        ≤ max 0 (β z) / (cϑ * (volCone z).toReal) :=
          div_le_div_of_nonneg_right (le_max_right 0 _) (mul_pos hcϑ hvol_r).le
      _ = ((max 0 (β z) / (cϑ * (volCone z).toReal)) ^ ((finrank ℝ E : ℝ)⁻¹)) ^ finrank ℝ E :=
          (Real.rpow_inv_natCast_pow hq_nn hfn).symm
      _ ≤ L z ^ finrank ℝ E := pow_le_pow_left₀ (Real.rpow_nonneg hq_nn _) hrpow_le _
  have := (div_le_iff₀ (mul_pos hcϑ hvol_r)).1 hpow
  linarith

end WeightedZeroBoundary

section MonotonePerronExhaustion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Monotone exhaustion of a pointwise supremum over a max-closed family of continuous convex
nonpositive functions on `closure Ω` bounded below by a member `vL`. -/
private lemma exists_monotone_tendstoLocallyUniformlyOn_of_max_closed
    {Ω : Set E} (hΩo : IsOpen Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {Perron : Set (E → ℝ)}
    (hconv : ∀ v ∈ Perron, ConvexOn ℝ (closure Ω) v)
    (hcont : ∀ v ∈ Perron, ContinuousOn v (closure Ω))
    (hnonpos : ∀ v ∈ Perron, ∀ y ∈ closure Ω, v y ≤ 0)
    (hsup : ∀ {v₁ v₂}, v₁ ∈ Perron → v₂ ∈ Perron → (fun y ↦ max (v₁ y) (v₂ y)) ∈ Perron)
    {vL : E → ℝ} (hvL : vL ∈ Perron)
    {u : E → ℝ} (hu_eq : ∀ y, u y = sSup ((fun v : E → ℝ ↦ v y) '' Perron))
    (hu_cont : ContinuousOn u (closure Ω))
    (hle_u : ∀ v ∈ Perron, ∀ y ∈ closure Ω, v y ≤ u y) :
    ∃ w : ℕ → E → ℝ, (∀ n, w n ∈ Perron) ∧ TendstoLocallyUniformlyOn w u atTop Ω := by
  have : Nonempty (closure Ω) := ⟨⟨hne.some, subset_closure hne.some_mem⟩⟩
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq (closure Ω)
  have hex_seq : ∀ m k : ℕ, ∃ v ∈ Perron, u (d m : E) - 1 / ((k : ℝ) + 1) < v (d m : E) := by
    intro m k
    have hlt : u (d m : E) - 1 / ((k : ℝ) + 1) < sSup ((fun v : E → ℝ ↦ v (d m : E)) '' Perron) :=
      hu_eq (d m : E) ▸ sub_lt_self _ Nat.one_div_pos_of_nat
    have hne_img : ((fun v : E → ℝ ↦ v (d m : E)) '' Perron).Nonempty := ⟨vL _, vL, hvL, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne_img hlt
    exact ⟨v, hv, hgt⟩
  choose seq hseq_mem hseq_gt using hex_seq
  let g : ℕ → E → ℝ := fun n ↦ seq (Nat.unpair n).1 (Nat.unpair n).2
  let w : ℕ → E → ℝ := Nat.rec (g 0) fun n prev y ↦ max (prev y) (g (n + 1) y)
  have hw_mem : ∀ n, w n ∈ Perron := fun n ↦ by
    induction n with
    | zero => exact hseq_mem _ _
    | succ _ ih => exact hsup ih (hseq_mem _ _)
  have hw_mono : ∀ y, Monotone (fun n ↦ w n y) := fun y ↦
    monotone_nat_of_le_succ fun n ↦ le_max_left (w n y) (g (n + 1) y)
  have hg_le_w : ∀ n y, g n y ≤ w n y := fun n y ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right (w n y) (g (n + 1) y)
  have hw_tendsto_dense : ∀ m : ℕ, Tendsto (fun n ↦ w n (d m : E)) atTop (𝓝 (u (d m : E))) := by
    intro m
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨Nat.pair m k, fun n hn ↦ ?_⟩
    have h1 : u (d m : E) - 1 / ((k : ℝ) + 1) < g (Nat.pair m k) (d m : E) := by
      simpa only [g, Nat.unpair_pair] using hseq_gt m k
    have h2 : g (Nat.pair m k) (d m : E) ≤ w n (d m : E) := (hg_le_w _ _).trans (hw_mono _ hn)
    have h3 : w n (d m : E) ≤ u (d m : E) := hle_u (w n) (hw_mem n) _ (d m).2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 h3)]
    linarith
  refine ⟨w, hw_mem, Monotone.tendstoLocallyUniformlyOn_of_forall_tendsto
    (fun n ↦ (hcont (w n) (hw_mem n)).mono subset_closure) (fun y _ ↦ hw_mono y)
    (hu_cont.mono subset_closure) fun y hy ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo y hy
  obtain ⟨M₀, hM₀⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hcont (w 0) (hw_mem 0))
  set M : ℝ := max M₀ 0
  have hw_bdd : ∀ n, ∀ z ∈ ball y r, |w n z| ≤ M := fun n z hz ↦ by
    have hzcl : z ∈ closure Ω := subset_closure (hball hz)
    have h0 : -M₀ ≤ w 0 z := (abs_le.1 (by simpa only [Real.norm_eq_abs] using hM₀ z hzcl)).1
    exact abs_le.2 ⟨by linarith [le_max_left M₀ 0, hw_mono z (Nat.zero_le n)],
      by linarith [le_max_right M₀ 0, hnonpos (w n) (hw_mem n) z hzcl]⟩
  have hr2 : 0 < r / 2 := half_pos hr
  set Ly : ℝ≥0 := (2 * M / (r / 2)).toNNReal
  have hLip_w : ∀ n, LipschitzOnWith Ly (w n) (ball y (r / 2)) := fun n ↦ by
    have hL := ((hconv (w n) (hw_mem n)).subset (hball.trans subset_closure)
      (convex_ball y r)).lipschitzOnWith_of_abs_le hr2 (hw_bdd n)
    rwa [show r - r / 2 = r / 2 by ring] at hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hu_osc⟩ := Metric.continuousWithinAt_iff.1 (hu_cont y (subset_closure hy))
    (ε / 3) (by positivity)
  set δ : ℝ := min (min δ₁ (r / 2)) (ε / (3 * ((Ly : ℝ) + 1)))
  obtain ⟨m, hm⟩ := (Metric.denseRange_iff.1 hd_dense) ⟨y, subset_closure hy⟩ δ
    (lt_min (lt_min hδ₁ hr2) (by positivity))
  have hdm_dist : dist (d m : E) y < δ := by rwa [Subtype.dist_eq, dist_comm] at hm
  have hdm_ball : (d m : E) ∈ ball y (r / 2) :=
    mem_ball.2 (hdm_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hw_tendsto_dense m) (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h1 : dist (w n y) (w n (d m : E)) < ε / 3 := by
    have hL := (hLip_w n).dist_le_mul y (mem_ball_self hr2) (d m : E) hdm_ball
    have hd_lt : dist (d m : E) y < ε / (3 * ((Ly : ℝ) + 1)) :=
      hdm_dist.trans_le (min_le_right _ _)
    have hpos : (0 : ℝ) < (Ly : ℝ) + 1 := by positivity
    calc dist (w n y) (w n (d m : E)) ≤ (Ly : ℝ) * dist y (d m : E) := by simpa using hL
      _ = (Ly : ℝ) * dist (d m : E) y := by rw [dist_comm]
      _ ≤ ((Ly : ℝ) + 1) * dist (d m : E) y :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ((Ly : ℝ) + 1) * (ε / (3 * ((Ly : ℝ) + 1))) := mul_lt_mul_of_pos_left hd_lt hpos
      _ = ε / 3 := by field_simp
  have h2 : dist (w n (d m : E)) (u (d m : E)) < ε / 3 := hN₀ n hn
  have h3 : dist (u (d m : E)) (u y) < ε / 3 :=
    hu_osc (d m).2 (hdm_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  linarith [dist_triangle (w n y) (w n (d m : E)) (u y),
    dist_triangle (w n (d m : E)) (u (d m : E)) (u y)]

end MonotonePerronExhaustion

section WeightedZeroBoundaryPerron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Pointwise supremum of the zero-boundary weighted Perron subsolution family: without requiring
`HasStrictSupportingHyperplanes Ω`, the supremum `u` belongs to the Perron family and vanishes on
`frontier Ω`. -/
private lemma weightedPerron_sup_mem_zero
    {ϑ : E → ℝ} (hϑloc : LocallyIntegrable ϑ volume)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty)
    {ν : Measure E} (hνK : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤) (hνc : ν Ωᶜ = 0)
    {vL : E → ℝ} (hvL_conv : ConvexOn ℝ (closure Ω) vL) (hvL_cont : ContinuousOn vL (closure Ω))
    (hvL_fr : EqOn vL 0 (frontier Ω)) (hvL_MA : ν ≤ weightedMongeAmpereMeasure ϑ Ω vL) :
    let Perron : Set (E → ℝ) :=
      {v | ConvexOn ℝ (closure Ω) v ∧ ContinuousOn v (closure Ω) ∧
        (∀ z ∈ frontier Ω, v z ≤ 0) ∧ ν ≤ weightedMongeAmpereMeasure ϑ Ω v}
    let u : E → ℝ := fun y ↦ sSup ((fun v : E → ℝ ↦ v y) '' Perron)
    u ∈ Perron ∧ EqOn u 0 (frontier Ω) ∧ ∀ v ∈ Perron, ∀ y ∈ closure Ω, v y ≤ u y := by
  let μϑ : Measure E := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have hμϑ_ac : μϑ ≪ (volume : Measure E) := withDensity_absolutelyContinuous volume _
  have : IsLocallyFiniteMeasure μϑ := isLocallyFiniteMeasure_withDensity_ofReal hϑloc
  set Perron : Set (E → ℝ) :=
    {v | ConvexOn ℝ (closure Ω) v ∧ ContinuousOn v (closure Ω) ∧
      (∀ z ∈ frontier Ω, v z ≤ 0) ∧ ν ≤ weightedMongeAmpereMeasure ϑ Ω v}
  have hvL_mem : vL ∈ Perron := ⟨hvL_conv, hvL_cont, fun z hz ↦ (hvL_fr hz).le, hvL_MA⟩
  have hPerron_sup : ∀ {v₁ v₂}, v₁ ∈ Perron → v₂ ∈ Perron → (fun y ↦ max (v₁ y) (v₂ y)) ∈ Perron :=
    fun hv₁ hv₂ ↦ ⟨hv₁.1.sup hv₂.1, hv₁.2.1.sup hv₂.2.1,
      fun z hz ↦ max_le (hv₁.2.2.1 z hz) (hv₂.2.2.1 z hz),
      le_mongeAmpereMeasure_ite_sup hμϑ_ac hΩo (hv₁.1.subset subset_closure hΩc)
        (hv₂.1.subset subset_closure hΩc) hv₁.2.2.2 hv₂.2.2.2⟩
  set u : E → ℝ := fun y ↦ sSup ((fun v : E → ℝ ↦ v y) '' Perron)
  have hPerron_nonpos : ∀ v ∈ Perron, ∀ y ∈ closure Ω, v y ≤ 0 := fun v hv _ hy ↦
    nonpos_on_closure_of_convexOn_of_frontier_nonpos hΩo hΩc hb hne hv.1 hv.2.1 hv.2.2.1 hy
  have hle_u : ∀ v ∈ Perron, ∀ y ∈ closure Ω, v y ≤ u y := fun v hv y hy ↦
    le_csSup ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact hPerron_nonpos w hw y hy⟩ ⟨v, hv, rfl⟩
  have hu_nonpos : ∀ y ∈ closure Ω, u y ≤ 0 := fun y hy ↦
    csSup_le ⟨vL y, vL, hvL_mem, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hPerron_nonpos v hv y hy)
  have hvL_le_u : ∀ y ∈ closure Ω, vL y ≤ u y := fun y hy ↦ hle_u vL hvL_mem y hy
  have hu_conv : ConvexOn ℝ (closure Ω) u := by
    refine ⟨hΩc.closure, fun y₁ hy₁ y₂ hy₂ a b ha hb' hab ↦ ?_⟩
    refine csSup_le ⟨vL _, vL, hvL_mem, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hv.1.2 hy₁ hy₂ ha hb' hab).trans
      (add_le_add (smul_le_smul_of_nonneg_left (hle_u v hv y₁ hy₁) ha)
        (smul_le_smul_of_nonneg_left (hle_u v hv y₂ hy₂) hb'))
  have hu_fr : EqOn u 0 (frontier Ω) := fun y hy ↦
    le_antisymm (hu_nonpos y (frontier_subset_closure hy))
      ((hvL_fr hy).ge.trans (hvL_le_u y (frontier_subset_closure hy)))
  have hu_cont : ContinuousOn u (closure Ω) := by
    have hu_int : ContinuousOn u Ω := (hu_conv.subset subset_closure hΩc).continuousOn hΩo
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · exact (hu_int.continuousAt (hΩo.mem_nhds hyΩ)).continuousWithinAt
    · have hyfr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by rw [hu_fr hyfr, ← hvL_fr hyfr]; exact hvL_cont y hy)
        (by rw [hu_fr hyfr]; exact continuousOn_const y hy)
        (eventually_nhdsWithin_of_forall fun z hz ↦ hvL_le_u z hz)
        (eventually_nhdsWithin_of_forall fun z hz ↦ hu_nonpos z hz)
  obtain ⟨w, hw_mem, hw_loc⟩ := exists_monotone_tendstoLocallyUniformlyOn_of_max_closed
    (Perron := Perron) hΩo hb hne (fun _ hv ↦ hv.1) (fun _ hv ↦ hv.2.1) hPerron_nonpos
    hPerron_sup hvL_mem (fun _ ↦ rfl) hu_cont hle_u
  refine ⟨⟨hu_conv, hu_cont, fun z hz ↦ (hu_fr hz).le, ?_⟩, hu_fr, hle_u⟩
  have hfin_of (v : E → ℝ) (hv : ConvexOn ℝ (closure Ω) v) (K : Set E) (hKc : IsCompact K)
      (hKΩ : K ⊆ Ω) : weightedMongeAmpereMeasure ϑ Ω v K < ⊤ :=
    mongeAmpereMeasure_lt_top μϑ
      (convexOn_iff_convex_epigraph_ite.1 (hv.subset subset_closure hΩc)) ite_ne_bot hμϑ_ac
      hKc (by rwa [setOf_ite_ne_top, hΩo.interior_eq])
  refine measure_le_of_forall_integral_nonneg_le_on hΩo hνK (hfin_of u hu_conv) hνc
    fun ψ hψ0 hψΩ ↦ ?_
  have hlim_int := tendsto_integral_weightedMongeAmpereMeasure_of_tendstoLocallyUniformlyOn hϑloc
    hΩo (fun n ↦ (hw_mem n).1.subset subset_closure hΩc) hw_loc ψ hψΩ
  refine ge_of_tendsto hlim_int (Eventually.of_forall fun n ↦ ?_)
  have hint_wn : Integrable ψ (weightedMongeAmpereMeasure ϑ Ω (w n)) :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).mp <|
      ψ.continuous.continuousOn.integrableOn_of_subset_isCompact ψ.hasCompactSupport
        (isClosed_tsupport ψ).measurableSet Subset.rfl
        (hfin_of (w n) (hw_mem n).1 _ ψ.hasCompactSupport hψΩ).ne
  exact integral_mono_measure (hw_mem n).2.2.2 (Eventually.of_forall hψ0) hint_wn

/-- Off-atom affine bump modification for zero boundary data: for a maximal weighted Perron
subsolution `u`, `weightedMongeAmpereMeasure ϑ Ω u` vanishes on `Ω \ S`. -/
private lemma weightedMongeAmpereMeasure_off_atoms_eq_zero_of_zero
    {ϑ : E → ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : IsBounded Ω) (hne : Ω.Nonempty) {u : E → ℝ}
    (S : Finset E) (hSΩ : ∀ z ∈ S, z ∈ Ω) (β : E → ℝ)
    (hu_conv : ConvexOn ℝ (closure Ω) u) (hu_cont : ContinuousOn u (closure Ω))
    (hu_fr : EqOn u 0 (frontier Ω))
    (hu_MA : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω u)
    (hu_max : ∀ v : E → ℝ, ConvexOn ℝ (closure Ω) v → ContinuousOn v (closure Ω) →
      (∀ z ∈ frontier Ω, v z ≤ 0) →
      (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω v →
      ∀ y ∈ closure Ω, v y ≤ u y) :
    weightedMongeAmpereMeasure ϑ Ω u (Ω \ (S : Set E)) = 0 := by
  classical
  let μϑ : Measure E := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have hμϑ_ac : μϑ ≪ (volume : Measure E) := withDensity_absolutelyContinuous volume _
  by_contra hne0
  have hSm : MeasurableSet (Ω \ (S : Set E)) :=
    hΩo.measurableSet.diff S.finite_toSet.measurableSet
  rw [weightedMongeAmpereMeasure_apply hΩo (hu_conv.subset subset_closure hΩc) hSm,
    inter_eq_left.2 sdiff_subset] at hne0
  let uBar : E → EReal := fun y ↦ if y ∈ closure Ω then (u y : EReal) else ⊤
  let Z : Set E := {p | ∃ x₁ x₂, x₁ ≠ x₂ ∧
    p ∈ subdifferential (innerₗ E) uBar x₁ ∧ p ∈ subdifferential (innerₗ E) uBar x₂}
  have hZ0 : μϑ Z = 0 := hμϑ_ac (measure_setOf_exists_ne_mem_subdifferential_eq_zero volume uBar)
  have hnot_sub : ¬ (⋃ y ∈ Ω \ (S : Set E), {p : E | ∀ y' ∈ Ω, u y + ⟪y' - y, p⟫_ℝ ≤ u y'}) ⊆ Z :=
    fun hsub ↦ hne0 (measure_mono_null hsub hZ0)
  obtain ⟨p, hpU, hpZ⟩ := not_subset.mp hnot_sub
  obtain ⟨x₀, hx₀, hp⟩ := mem_iUnion₂.1 hpU
  have hp_cl : ∀ y ∈ closure Ω, u x₀ + ⟪y - x₀, p⟫_ℝ ≤ u y := fun y hy ↦
    le_on_closure hp (by fun_prop) hu_cont hy
  have hp_uBar : p ∈ subdifferential (innerₗ E) uBar x₀ :=
    (mem_subdifferential_ite_iff (innerₗ E) (subset_closure hx₀.1)).2 fun y hy ↦ by
      simpa only [innerₗ_apply_apply] using hp_cl y hy
  let F : Set E := (S : Set E) ∪ frontier Ω
  have hFc : IsCompact F := S.finite_toSet.isCompact.union
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hFcl : F ⊆ closure Ω :=
    union_subset (fun z hz ↦ subset_closure (hSΩ z hz)) frontier_subset_closure
  have hFne : F.Nonempty :=
    (nonempty_frontier_iff.2 ⟨hne, fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb)⟩).mono
      subset_union_right
  have hstrict_F : ∀ y ∈ F, 0 < u y - (u x₀ + ⟪y - x₀, p⟫_ℝ) := fun y hy ↦ by
    refine (sub_nonneg.2 (hp_cl y (hFcl hy))).lt_of_ne' fun heq0 ↦ hpZ ?_
    have hne_yx : x₀ ≠ y := by
      rintro rfl
      rcases hy with hyS | hyfr
      · exact hx₀.2 hyS
      · exact (hΩo.frontier_eq ▸ hyfr).2 hx₀.1
    refine ⟨x₀, y, hne_yx, hp_uBar,
      (mem_subdifferential_ite_iff (innerₗ E) (hFcl hy)).2 fun z hz ↦ ?_⟩
    simp only [innerₗ_apply_apply]
    have hlin : ⟪z - x₀, p⟫_ℝ = ⟪y - x₀, p⟫_ℝ + ⟪z - y, p⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    linarith [hp_cl z hz]
  have hgap_cont : ContinuousOn (fun y : E ↦ u y - (u x₀ + ⟪y - x₀, p⟫_ℝ)) F :=
    (hu_cont.mono hFcl).sub (by fun_prop)
  obtain ⟨y₀, hy₀, hmin⟩ := hFc.exists_isMinOn hFne hgap_cont
  set ε : ℝ := (u y₀ - (u x₀ + ⟪y₀ - x₀, p⟫_ℝ)) / 2
  have hε : 0 < ε := half_pos (hstrict_F y₀ hy₀)
  let ℓ : E → ℝ := fun y ↦ (u x₀ + ε) + ⟪y - x₀, p⟫_ℝ
  let u' : E → ℝ := fun y ↦ max (u y) (ℓ y)
  have hℓ_conv : ConvexOn ℝ (closure Ω) ℓ :=
    (convexOn_and_concaveOn_add_inner_sub hΩc.closure (u x₀ + ε) x₀ p).1
  have hu'_conv : ConvexOn ℝ (closure Ω) u' := hu_conv.sup hℓ_conv
  have hu'_eq_F : ∀ y ∈ F, ℓ y < u y := fun y hy ↦ by
    have hm := isMinOn_iff.1 hmin y hy
    dsimp only [ℓ, ε]; linarith [hstrict_F y₀ hy₀]
  have hu'_MA : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤
      weightedMongeAmpereMeasure ϑ Ω u' := by
    refine finset_sum_smul_dirac_le_of_atoms S β fun z hz ↦ ?_
    refine (ofReal_le_of_finset_sum_smul_dirac_le S β hu_MA hz).trans ?_
    rw [weightedMongeAmpereMeasure_apply hΩo (hu_conv.subset subset_closure hΩc)
      (measurableSet_singleton z),
      weightedMongeAmpereMeasure_apply hΩo (hu'_conv.subset subset_closure hΩc)
      (measurableSet_singleton z),
      inter_eq_left.2 (singleton_subset_iff.2 (hSΩ z hz)), biUnion_singleton, biUnion_singleton]
    refine measure_mono fun q hq y' hy' ↦ ?_
    rw [show u' z = u z from max_eq_left (hu'_eq_F z (Or.inl hz)).le]
    exact (hq y' hy').trans (le_max_left _ _)
  have hcontra : u' x₀ ≤ u x₀ := hu_max u' hu'_conv (hu_cont.sup (by fun_prop))
    (fun y hy ↦ by
      rw [show u' y = u y from max_eq_left (hu'_eq_F y (Or.inr hy)).le]
      exact (hu_fr hy).le)
    hu'_MA x₀ (subset_closure hx₀.1)
  have hgt : u x₀ + ε ≤ u' x₀ := by
    rw [show u x₀ + ε = ℓ x₀ by simp [ℓ]]; exact le_max_right _ _
  linarith

/-- Radial subdifferential shrinkage at an atom `z₀ ∈ S` for zero boundary data: for a maximal
weighted Perron subsolution `u`, the weighted Monge–Ampère mass at `z₀` equals
`ENNReal.ofReal (β z₀)`. -/
private lemma weightedMongeAmpereMeasure_atom_eq_of_zero
    {ϑ : E → ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : IsBounded Ω) (hne : Ω.Nonempty) {u : E → ℝ}
    (S : Finset E) (hSΩ : ∀ z ∈ S, z ∈ Ω) (β : E → ℝ) (hβpos : ∀ z ∈ S, 0 < β z)
    (hu_conv : ConvexOn ℝ (closure Ω) u) (hu_cont : ContinuousOn u (closure Ω))
    (hu_fr : EqOn u 0 (frontier Ω))
    (hu_MA : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω u)
    (hu_max : ∀ v : E → ℝ, ConvexOn ℝ (closure Ω) v → ContinuousOn v (closure Ω) →
      (∀ z ∈ frontier Ω, v z ≤ 0) →
      (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω v →
      ∀ y ∈ closure Ω, v y ≤ u y)
    {z₀ : E} (hz₀ : z₀ ∈ S) :
    weightedMongeAmpereMeasure ϑ Ω u {z₀} = ENNReal.ofReal (β z₀) := by
  classical
  let μϑ : Measure E := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have hμϑ_ac : μϑ ≪ (volume : Measure E) := withDensity_absolutelyContinuous volume _
  refine le_antisymm ?_ (ofReal_le_of_finset_sum_smul_dirac_le S β hu_MA hz₀)
  by_contra hnotle
  have hstrict_gt : ENNReal.ofReal (β z₀) < weightedMongeAmpereMeasure ϑ Ω u {z₀} :=
    lt_of_not_ge hnotle
  have hz₀Ω : z₀ ∈ Ω := hSΩ z₀ hz₀
  set K : Set E := subdifferential (innerₗ E) (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) z₀
  have hK_eq : {q : E | ∀ y' ∈ Ω, u z₀ + ⟪y' - z₀, q⟫_ℝ ≤ u y'} = K := by
    ext q; simp only [K, mem_subdifferential_ite_iff (innerₗ E) hz₀Ω, innerₗ_apply_apply,
      mem_ofPred_eq]
  have hμu_z₀ : weightedMongeAmpereMeasure ϑ Ω u {z₀} = μϑ K := by
    rw [weightedMongeAmpereMeasure_apply hΩo (hu_conv.subset subset_closure hΩc)
      (measurableSet_singleton z₀),
      inter_eq_left.2 (singleton_subset_iff.2 hz₀Ω), biUnion_singleton, hK_eq]
  have hKc : Convex ℝ K := convex_subdifferential (innerₗ E) _ z₀
  have hvolK_pos : 0 < (volume : Measure E) K := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    exact ((ENNReal.ofReal_pos.2 (hβpos z₀ hz₀)).trans (hμu_z₀ ▸ hstrict_gt)).ne' (hμϑ_ac h0)
  obtain ⟨p, hp⟩ : (interior K).Nonempty := hKc.addHaar_pos_iff_interior_nonempty.1 hvolK_pos
  obtain ⟨r, hr, hballK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  let ℓ : E → ℝ := fun y ↦ u z₀ + ⟪y - z₀, p⟫_ℝ
  let U : E → ℝ := fun y ↦ u y - ℓ y
  obtain ⟨hℓ_conv, hℓ_conc⟩ := convexOn_and_concaveOn_add_inner_sub hΩc.closure (u z₀) z₀ p
  have hU_conv : ConvexOn ℝ (closure Ω) U := hu_conv.sub hℓ_conc
  have hU_cont : ContinuousOn U (closure Ω) := hu_cont.sub (by fun_prop)
  have hU_z₀ : U z₀ = 0 := by simp [U, ℓ]
  have hU_pos : ∀ z ∈ closure Ω, z ≠ z₀ → 0 < U z := fun z hz hne_z ↦ by
    have hnorm : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne_z)
    set q : E := p + ((r / 2) / ‖z - z₀‖) • (z - z₀)
    have hqK : q ∈ K := hballK <| by
      rw [mem_ball, dist_eq_norm, show q - p = ((r / 2) / ‖z - z₀‖) • (z - z₀) by simp [q],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hnorm.ne']
      exact half_lt_self hr
    have hqz := le_on_closure (fun y' hy' ↦ by
      simpa only [innerₗ_apply_apply] using
        (mem_subdifferential_ite_iff (innerₗ E) hz₀Ω).1 hqK y' hy') (by fun_prop) hu_cont hz
    have hinner : ⟪z - z₀, q⟫_ℝ = ⟪z - z₀, p⟫_ℝ + (r / 2) * ‖z - z₀‖ := by
      simp only [q, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    dsimp only [U, ℓ]
    nlinarith [mul_pos (half_pos hr) hnorm]
  let F₀ : Set E := ((S.erase z₀ : Finset E) : Set E) ∪ frontier Ω
  have hF₀c : IsCompact F₀ := (S.erase z₀).finite_toSet.isCompact.union
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hF₀cl : F₀ ⊆ closure Ω :=
    union_subset (fun z hz ↦ subset_closure (hSΩ z (Finset.mem_of_mem_erase hz)))
      frontier_subset_closure
  have hF₀ne : F₀.Nonempty :=
    (nonempty_frontier_iff.2 ⟨hne, fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb)⟩).mono
      subset_union_right
  obtain ⟨y₁, hy₁, hminU⟩ := hF₀c.exists_isMinOn hF₀ne (hU_cont.mono hF₀cl)
  have hy₁ne : y₁ ≠ z₀ := by
    rintro rfl
    rcases hy₁ with hyS | hyfr
    · exact (Finset.mem_erase.1 hyS).1 rfl
    · exact (hΩo.frontier_eq ▸ hyfr).2 hz₀Ω
  set a : ℝ := U y₁ / 2
  have ha_pos : 0 < a := half_pos (hU_pos y₁ (hF₀cl hy₁) hy₁ne)
  have ha_lt_F₀ : ∀ z ∈ F₀, a < U z := fun z hz ↦ by
    have hm := isMinOn_iff.1 hminU z hz
    dsimp only [a]; linarith [hU_pos y₁ (hF₀cl hy₁) hy₁ne]
  set Kn : ℕ → Set E := fun n ↦ (fun q : E ↦ p + (1 - 1 / ((n : ℝ) + 2)) • (q - p)) '' K
  obtain ⟨hKn_cov, hKn_mono⟩ := interior_subset_iUnion_radial_shrink_and_monotone hKc hp
  have hμϑ_int : μϑ (interior K) = μϑ K := by
    have hdiff0 : μϑ (K \ interior K) = 0 :=
      measure_mono_null
        (fun x (hx : x ∈ K \ interior K) ↦ (⟨subset_closure hx.1, hx.2⟩ : x ∈ frontier K))
        (hμϑ_ac (hKc.addHaar_frontier volume))
    rw [← measure_sdiff_add_inter K isOpen_interior.measurableSet, inter_eq_right.2 interior_subset,
      hdiff0, zero_add]
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 <| hstrict_gt.trans_le <| by
    rw [hμu_z₀, ← hμϑ_int, ← hKn_mono.measure_iUnion]
    exact measure_mono hKn_cov
  set δ : ℝ := 1 / ((n : ℝ) + 2)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let Uhat : E → ℝ := fun y ↦ max (U y) ((1 - δ) * U y + δ * a)
  let uhat : E → ℝ := fun y ↦ Uhat y + ℓ y
  have hU_sc : ConvexOn ℝ (closure Ω) (fun y ↦ (1 - δ) * U y) :=
    (hU_conv.smul (sub_nonneg.2 hδ1.le)).congr fun _ _ ↦ rfl
  have huhat_conv : ConvexOn ℝ (closure Ω) uhat :=
    (hU_conv.sup (hU_sc.add_const (δ * a))).add hℓ_conv
  have huhat_cont : ContinuousOn uhat (closure Ω) :=
    (hU_cont.sup ((continuousOn_const.mul hU_cont).add continuousOn_const)).add (by fun_prop)
  have huhat_eq_F₀ : ∀ z ∈ F₀, uhat z = u z := fun z hz ↦ by
    have hlt : (1 - δ) * U z + δ * a < U z := by nlinarith [ha_lt_F₀ z hz]
    simp only [uhat, Uhat, max_eq_left hlt.le, U, sub_add_cancel]
  have huhat_ge_u : ∀ y, u y ≤ uhat y := fun y ↦ by
    have : U y ≤ Uhat y := le_max_left _ _
    dsimp only [uhat, U] at this ⊢; linarith
  have hUhat_z₀ : Uhat z₀ = δ * a := by
    simp only [Uhat, hU_z₀, mul_zero, zero_add]
    exact max_eq_right (mul_pos hδ0 ha_pos).le
  have hKn_sub : Kn n ⊆ {q : E | ∀ y' ∈ Ω, uhat z₀ + ⟪y' - z₀, q⟫_ℝ ≤ uhat y'} := by
    rintro _ ⟨q, hqK, rfl⟩ y' hy'
    have hq' : u z₀ + ⟪y' - z₀, q⟫_ℝ ≤ u y' := by
      simpa only [innerₗ_apply_apply] using
        (mem_subdifferential_ite_iff (innerₗ E) hz₀Ω).1 hqK y' hy'
    have hU_le : ⟪y' - z₀, q - p⟫_ℝ ≤ U y' := by
      dsimp only [U, ℓ]; rw [inner_sub_right]; linarith
    have hUhat_y' : (1 - δ) * U y' + δ * a ≤ Uhat y' := le_max_right _ _
    have hinner : ⟪y' - z₀, p + (1 - δ) • (q - p)⟫_ℝ =
        ⟪y' - z₀, p⟫_ℝ + (1 - δ) * ⟪y' - z₀, q - p⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]
    dsimp only [uhat, ℓ]
    rw [hUhat_z₀, sub_self, inner_zero_left, add_zero, hinner]
    nlinarith [sub_nonneg.2 hδ1.le]
  have huhat_MA : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤
      weightedMongeAmpereMeasure ϑ Ω uhat := by
    refine finset_sum_smul_dirac_le_of_atoms S β fun z hz ↦ ?_
    rw [weightedMongeAmpereMeasure_apply hΩo (huhat_conv.subset subset_closure hΩc)
      (measurableSet_singleton z),
      inter_eq_left.2 (singleton_subset_iff.2 (hSΩ z hz)), biUnion_singleton]
    rcases eq_or_ne z z₀ with rfl | hne_z
    · exact hn.le.trans (measure_mono hKn_sub)
    · have hzF₀ : z ∈ F₀ := Or.inl (Finset.mem_erase.2 ⟨hne_z, hz⟩)
      have hle_u := ofReal_le_of_finset_sum_smul_dirac_le S β hu_MA hz
      rw [weightedMongeAmpereMeasure_apply hΩo (hu_conv.subset subset_closure hΩc)
        (measurableSet_singleton z),
        inter_eq_left.2 (singleton_subset_iff.2 (hSΩ z hz)), biUnion_singleton] at hle_u
      refine hle_u.trans (measure_mono fun q hq y' hy' ↦ ?_)
      rw [huhat_eq_F₀ z hzF₀]
      exact (hq y' hy').trans (huhat_ge_u y')
  have hle_z₀ : uhat z₀ ≤ u z₀ := hu_max uhat huhat_conv huhat_cont
    (fun z hz ↦ by rw [huhat_eq_F₀ z (Or.inr hz)]; exact (hu_fr hz).le)
    huhat_MA z₀ (subset_closure hz₀Ω)
  have hgt_z₀ : u z₀ < uhat z₀ := by
    have hℓ_z₀ : ℓ z₀ = u z₀ := by simp [ℓ]
    dsimp only [uhat]; rw [hUhat_z₀, hℓ_z₀]; linarith [mul_pos hδ0 ha_pos]
  linarith

/-- **Weighted Perron existence for finite atomic sources with zero boundary data.**
Let `Ω ⊆ E` (`[Nontrivial E]`) be any nonempty bounded open convex domain (without assuming
`HasStrictSupportingHyperplanes Ω`), let `ϑ : E → ℝ` be locally integrable with `c_ϑ > 0` such
that `c_ϑ ≤ ϑ` a.e., and let `ν = ∑ i, ENNReal.ofReal (α i) • δ_{x i}` with `x i ∈ Ω` and
`0 < α i`. Then there exists a gradient-weighted Alexandrov Dirichlet solution `u` for
`(ϑ, Ω, ν, 0)`. -/
theorem exists_isWeightedAlexandrovDirichletSolution_of_atomic_zero
    {ϑ : E → ℝ} (hϑloc : LocallyIntegrable ϑ volume)
    {cϑ : ℝ} (hcϑ : 0 < cϑ) (hϑlb : ∀ᵐ p ∂(volume : Measure E), cϑ ≤ ϑ p)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty)
    {N : ℕ} (x : Fin N → E) (hx : ∀ i, x i ∈ Ω) (α : Fin N → ℝ) (hα : ∀ i, 0 < α i) :
    ∃ u : E → ℝ, IsWeightedAlexandrovDirichletSolution ϑ Ω
      (∑ i : Fin N, ENNReal.ofReal (α i) • Measure.dirac (x i)) 0 u := by
  classical
  set ν : Measure E := ∑ i : Fin N, ENNReal.ofReal (α i) • Measure.dirac (x i)
  obtain ⟨hν_compl, hν_rest⟩ := fintype_sum_smul_dirac_compl_and_restrict hΩo.measurableSet x hx α
  let S : Finset E := Finset.univ.image x
  have hSΩ : ∀ z ∈ S, z ∈ Ω := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz; exact hx i
  let β : E → ℝ := fun z ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i = z), α i
  have hβpos : ∀ z ∈ S, 0 < β z := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.sum_pos (fun j _ ↦ hα j) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
  have hν_eq : ν = ∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z := by
    calc ν = ∑ z ∈ S, ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z),
          ENNReal.ofReal (α i) • Measure.dirac (x i) :=
        (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))
          _).symm
      _ = ∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z),
            ENNReal.ofReal (α i) • Measure.dirac (x i) =
            (∑ i ∈ Finset.univ.filter (fun i ↦ x i = z), ENNReal.ofReal (α i)) •
              Measure.dirac z := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
        rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hα i).le]
  have hfin_ν : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤ := fun K _ _ ↦ by
    rw [hν_eq, FunLike.coe_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun z _ ↦ by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono (subset_univ K)).trans_lt (by simp))
  obtain ⟨vL, hvL_conv, hvL_cont, hvL_fr, hvL_MA⟩ :=
    exists_atomic_weightedPerron_lowerBarrier_zero hcϑ hϑlb hΩo hΩc hb S hSΩ β
  obtain ⟨hu_mem, hu_fr, hle_u⟩ := weightedPerron_sup_mem_zero hϑloc hΩo hΩc hb hne
    hfin_ν hν_compl hvL_conv hvL_cont hvL_fr (hν_eq.symm ▸ hvL_MA)
  set Perron : Set (E → ℝ) :=
    {v | ConvexOn ℝ (closure Ω) v ∧ ContinuousOn v (closure Ω) ∧
      (∀ z ∈ frontier Ω, v z ≤ 0) ∧ ν ≤ weightedMongeAmpereMeasure ϑ Ω v}
  set u : E → ℝ := fun y ↦ sSup ((fun v : E → ℝ ↦ v y) '' Perron)
  have hu_max : ∀ v : E → ℝ, ConvexOn ℝ (closure Ω) v → ContinuousOn v (closure Ω) →
      (∀ z ∈ frontier Ω, v z ≤ 0) →
      (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω v →
      ∀ y ∈ closure Ω, v y ≤ u y :=
    fun v hvc hvct hvfr hvMA ↦ hle_u v ⟨hvc, hvct, hvfr, hν_eq.symm ▸ hvMA⟩
  have hμu_off := weightedMongeAmpereMeasure_off_atoms_eq_zero_of_zero hΩo hΩc hb hne S hSΩ β
    hu_mem.1 hu_mem.2.1 hu_fr (hν_eq ▸ hu_mem.2.2.2) hu_max
  have hμu_atom : ∀ z₀ ∈ S, weightedMongeAmpereMeasure ϑ Ω u {z₀} = ENNReal.ofReal (β z₀) :=
    fun z₀ hz₀ ↦ weightedMongeAmpereMeasure_atom_eq_of_zero hΩo hΩc hb hne S hSΩ β hβpos
      hu_mem.1 hu_mem.2.1 hu_fr (hν_eq ▸ hu_mem.2.2.2) hu_max hz₀
  refine ⟨u, isWeightedAlexandrovDirichletSolution_iff.2 ⟨hu_mem.1, hu_mem.2.1, hu_fr, ?_⟩⟩
  rw [hν_rest]
  change weightedMongeAmpereMeasure ϑ Ω u = ν
  rw [hν_eq]
  ext A hA
  have hA_split : weightedMongeAmpereMeasure ϑ Ω u A =
      weightedMongeAmpereMeasure ϑ Ω u (A ∩ (S : Set E)) := by
    have h1 : weightedMongeAmpereMeasure ϑ Ω u (A \ Ω) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) (weightedMongeAmpereMeasure_compl hΩo)
    have h2 : weightedMongeAmpereMeasure ϑ Ω u ((A ∩ Ω) \ (S : Set E)) = 0 :=
      measure_mono_null
        (fun _ (hx : _ ∈ (A ∩ Ω) \ (S : Set E)) ↦ (⟨hx.1.2, hx.2⟩ : _ ∈ Ω \ (S : Set E))) hμu_off
    have hSsub : A ∩ (S : Set E) = (A ∩ Ω) ∩ (S : Set E) := by
      ext z; simp only [mem_inter_iff]
      exact ⟨fun ⟨ha, hs⟩ ↦ ⟨⟨ha, hSΩ z hs⟩, hs⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [← measure_inter_add_sdiff A hΩo.measurableSet, h1, add_zero,
      ← measure_inter_add_sdiff (A ∩ Ω) S.finite_toSet.measurableSet, h2, add_zero, hSsub]
  rw [hA_split, finset_sum_smul_dirac_apply S β hA]
  have hAS_eq : A ∩ (S : Set E) = ⋃ z ∈ S.filter (· ∈ A), {z} := by
    ext z; simp [and_comm]
  rw [hAS_eq, measure_biUnion_finset (fun z₁ _ z₂ _ hne ↦ disjoint_singleton.2 hne)
    (fun z _ ↦ measurableSet_singleton z)]
  exact Finset.sum_congr rfl fun z hz ↦ hμu_atom z (Finset.mem_filter.1 hz).1

/-- **Existence for the gradient-weighted Alexandrov Monge–Ampère Dirichlet problem with zero
boundary data on general bounded convex domains.**
Let `Ω ⊆ E` (`[Nontrivial E]`) be any nonempty bounded open convex domain (without assuming
`HasStrictSupportingHyperplanes Ω`), let `ϑ : E → ℝ` be locally integrable with `c_ϑ > 0` such
that `c_ϑ ≤ ϑ` a.e., and let `ν : Measure E` satisfy `ν Ω < ⊤`. Then there exists `u : E → ℝ`
satisfying `IsWeightedAlexandrovDirichletSolution ϑ Ω ν 0 u`. -/
theorem exists_isWeightedAlexandrovDirichletSolution_zero
    {ϑ : E → ℝ} (hϑloc : LocallyIntegrable ϑ volume)
    {cϑ : ℝ} (hcϑ : 0 < cϑ) (hϑlb : ∀ᵐ p ∂(volume : Measure E), cϑ ≤ ϑ p)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {ν : Measure E} (hνfin : ν Ω < ⊤) :
    ∃ u : E → ℝ, IsWeightedAlexandrovDirichletSolution ϑ Ω ν 0 u := by
  classical
  obtain ⟨N, x, α, hx, hα, hmass, hvague⟩ := exists_atomic_vague_approx_on hΩo hνfin
  let νk : ℕ → Measure E := fun k ↦
    ∑ i : Fin (N k), ENNReal.ofReal (α k i) • Measure.dirac (x k i)
  have hνk_rest : ∀ k, (νk k).restrict Ω = νk k := fun k ↦
    (fintype_sum_smul_dirac_compl_and_restrict hΩo.measurableSet (x k) (hx k) (α k)).2
  have hex_k : ∀ k, ∃ uk : E → ℝ, IsWeightedAlexandrovDirichletSolution ϑ Ω (νk k) 0 uk := fun k ↦
    exists_isWeightedAlexandrovDirichletSolution_of_atomic_zero hϑloc hcϑ hϑlb hΩo hΩc hb hne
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
  obtain ⟨B, hB⟩ := exists_abs_le_of_mongeAmpereMeasure_le_zero hΩo hΩc hb hne hMfin
  have huk_bdd : ∀ k, ∀ z ∈ Ω, |uk k z| ≤ B := fun k z hz ↦ by
    have hk := isWeightedAlexandrovDirichletSolution_iff.1 (huk k)
    exact hB hk.1 hk.2.1 hk.2.2.1 (hMA_uk_le k) z hz
  obtain ⟨sub, u₀, hsub_mono, hu₀_conv, hloc⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_convexOn_bdd hΩo
      (fun k ↦ (isWeightedAlexandrovDirichletSolution_iff.1 (huk k)).1.subset subset_closure hΩc)
      huk_bdd
  obtain ⟨hu_conv, hu_cont, hu_fr, hu_eq_u₀⟩ :=
    convexOn_continuousOn_extend_of_tendstoLocallyUniformlyOn_zero hΩo hΩc hb hne hMfin
      (fun n ↦ (isWeightedAlexandrovDirichletSolution_iff.1 (huk (sub n))).1)
      (fun n ↦ (isWeightedAlexandrovDirichletSolution_iff.1 (huk (sub n))).2.1)
      (fun n ↦ (isWeightedAlexandrovDirichletSolution_iff.1 (huk (sub n))).2.2.1)
      (fun n ↦ hMA_uk_le (sub n)) hu₀_conv hloc
  set u : E → ℝ := fun z ↦ if z ∈ Ω then u₀ z else 0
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

end WeightedZeroBoundaryPerron

/-! ### 4. Unweighted Zero- and Affine-Boundary Well-Posedness -/

section UnweightedZeroAndAffine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper extracting `IsAlexandrovDirichletSolution` for `alexandrovDirichletSol` from any
existence proof. -/
private lemma isAlexandrovDirichletSolution_alexandrovDirichletSol_of_exists
    {Ω : Set E} [DecidablePred (· ∈ Ω)] {ν : Measure E} {φ : E → ℝ}
    (hex : ∃ u : E → ℝ, IsAlexandrovDirichletSolution Ω ν φ u) :
    IsAlexandrovDirichletSolution Ω ν φ (alexandrovDirichletSol Ω ν φ) := by
  classical
  rw [alexandrovDirichletSol_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

variable [Nontrivial E]

/-- **Existence for the unweighted Alexandrov Monge–Ampère Dirichlet problem with zero boundary
data on general bounded convex domains.**
For every nonempty bounded open convex domain `Ω ⊆ E` (`[Nontrivial E]`, without assuming
`HasStrictSupportingHyperplanes Ω`) and every Borel measure `ν` with `ν Ω < ⊤`, there exists
`u : E → ℝ` solving `IsAlexandrovDirichletSolution Ω ν 0 u`. -/
theorem exists_isAlexandrovDirichletSolution_zero
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {ν : Measure E} (hνfin : ν Ω < ⊤) :
    ∃ u : E → ℝ, IsAlexandrovDirichletSolution Ω ν 0 u := by
  obtain ⟨u, hu⟩ := exists_isWeightedAlexandrovDirichletSolution_zero
    (locallyIntegrable_const 1) zero_lt_one (Eventually.of_forall fun _ ↦ le_rfl)
    hΩo hΩc hb hne hνfin
  exact ⟨u, isWeightedAlexandrovDirichletSolution_one_iff.1 hu⟩

/-- **Canonical zero-boundary Alexandrov Dirichlet solution specification.**
On any nonempty bounded open convex domain `Ω ⊆ E` (`[Nontrivial E]`) with `ν Ω < ⊤`,
`alexandrovDirichletSol Ω ν 0` satisfies `IsAlexandrovDirichletSolution Ω ν 0`. -/
theorem alexandrovDirichletSol_spec_zero
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {ν : Measure E} (hνfin : ν Ω < ⊤) :
    IsAlexandrovDirichletSolution Ω ν 0 (alexandrovDirichletSol Ω ν 0) :=
  isAlexandrovDirichletSolution_alexandrovDirichletSol_of_exists
    (exists_isAlexandrovDirichletSolution_zero hΩo hΩc hb hne hνfin)

/-- **Nonpositivity of the zero-boundary Alexandrov Dirichlet solution.**
On any nonempty bounded open convex domain `Ω ⊆ E` (`[Nontrivial E]`) with `ν Ω < ⊤`,
`alexandrovDirichletSol Ω ν 0` is nonpositive throughout `closure Ω`. -/
theorem alexandrovDirichletSol_zero_nonpos
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {ν : Measure E} (hνfin : ν Ω < ⊤) {x : E} (hx : x ∈ closure Ω) :
    alexandrovDirichletSol Ω ν 0 x ≤ 0 := by
  obtain ⟨hconv, hcont, hfr, -⟩ := isAlexandrovDirichletSolution_iff.1
    (alexandrovDirichletSol_spec_zero hΩo hΩc hb hne hνfin)
  exact nonpos_on_closure_of_convexOn_of_frontier_nonpos hΩo hΩc hb hne hconv hcont
    (fun z hz ↦ (hfr hz).le) hx

/-- **Existence for the unweighted Alexandrov Monge–Ampère Dirichlet problem with affine boundary
data on general bounded convex domains.**
For every nonempty bounded open convex domain `Ω ⊆ E` (`[Nontrivial E]`, without assuming
`HasStrictSupportingHyperplanes Ω`), every Borel measure `ν` with `ν Ω < ⊤`, and every slope
`p₀ : E` and intercept `c₀ : ℝ`, there exists `u : E → ℝ` solving
`IsAlexandrovDirichletSolution Ω ν (fun x ↦ ⟪p₀, x⟫_ℝ + c₀) u`. -/
theorem exists_isAlexandrovDirichletSolution_of_affine
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {ν : Measure E} (hνfin : ν Ω < ⊤) (p₀ : E) (c₀ : ℝ) :
    ∃ u : E → ℝ, IsAlexandrovDirichletSolution Ω ν (fun x ↦ ⟪p₀, x⟫_ℝ + c₀) u := by
  obtain ⟨u₀, hu₀⟩ := exists_isAlexandrovDirichletSolution_zero hΩo hΩc hb hne hνfin
  refine ⟨fun x ↦ u₀ x + ⟪p₀, x⟫_ℝ + c₀, ?_⟩
  simpa only [Pi.zero_apply, zero_add] using hu₀.add_affine p₀ c₀

/-- **Canonical affine-boundary Alexandrov Dirichlet solution specification.**
On any nonempty bounded open convex domain `Ω ⊆ E` (`[Nontrivial E]`) with `ν Ω < ⊤`,
`alexandrovDirichletSol Ω ν (fun x ↦ ⟪p₀, x⟫_ℝ + c₀)` solves the unweighted Alexandrov Dirichlet
problem for boundary datum `x ↦ ⟪p₀, x⟫_ℝ + c₀`. -/
theorem alexandrovDirichletSol_spec_of_affine
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {ν : Measure E} (hνfin : ν Ω < ⊤) (p₀ : E) (c₀ : ℝ) :
    IsAlexandrovDirichletSolution Ω ν (fun x ↦ ⟪p₀, x⟫_ℝ + c₀)
      (alexandrovDirichletSol Ω ν (fun x ↦ ⟪p₀, x⟫_ℝ + c₀)) :=
  isAlexandrovDirichletSolution_alexandrovDirichletSol_of_exists
    (exists_isAlexandrovDirichletSolution_of_affine hΩo hΩc hb hne hνfin p₀ c₀)

end UnweightedZeroAndAffine

/-! ### 5. Non-Vacuity Witness on a Flat-Boundary Domain -/

section Witness

/-- Non-vacuity witness on the open unit square `Ω = (0, 1)² ⊆ ℝ²`: `Ω` fails
`HasStrictSupportingHyperplanes Ω` along its flat bottom edge `[0, 1] × {0}`, yet
`alexandrovDirichletSol Ω volume 0` solves `IsAlexandrovDirichletSolution Ω volume 0`. -/
theorem witness_unitSquare_fin2_alexandrovDirichletSolution_zero
    [DecidablePred
      (· ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1})] :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}
    ¬ HasStrictSupportingHyperplanes Ω ∧
      IsAlexandrovDirichletSolution Ω volume 0 (alexandrovDirichletSol Ω volume 0) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}
  have hΩ_eq : Ω = ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Ioo (0 : ℝ) 1) ∩
      ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Ioo (0 : ℝ) 1) := rfl
  have hΩo : IsOpen Ω := by
    rw [hΩ_eq]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  have hΩc : Convex ℝ Ω := by
    rw [hΩ_eq]
    exact ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hb : IsBounded Ω := by
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have h0 : ‖x 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1.1, hx.1.2]
    have h1 : ‖x 1‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.2.1, hx.2.2]
    have hsum : ∑ i : Fin 2, ‖x i‖ ^ 2 ≤ 2 ^ 2 := by
      rw [Fin.sum_univ_two]; linarith
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by norm_num))
  have hne : Ω.Nonempty := ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by constructor <;> norm_num⟩
  have hνfin : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top
  refine ⟨?_, alexandrovDirichletSol_spec_zero hΩo hΩc hb hne hνfin⟩
  intro hstrict
  have hcl_of : ∀ (x : EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1) → x ∈ closure Ω := fun x hx ↦ by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 4) (ε / 4)
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ (1 - δ) * x i + δ * (1 / 2))
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · have hx0 := hx 0
      have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
      change (1 - δ) * x 0 + δ * (1 / 2) ∈ Ioo (0 : ℝ) 1
      constructor <;> nlinarith [hx0.1, hx0.2]
    · have hx1 := hx 1
      have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
      change (1 - δ) * x 1 + δ * (1 / 2) ∈ Ioo (0 : ℝ) 1
      constructor <;> nlinarith [hx1.1, hx1.2]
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
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀_fr : x₀ ∈ frontier Ω :=
    hΩo.frontier_eq.symm ▸
      ⟨hcl_of x₀ (fun i ↦ by fin_cases i <;> norm_num [x₀]), fun h ↦ by
        have h1 := h.2.1; norm_num [x₀] at h1⟩
  have ha_cl : a ∈ closure Ω := hcl_of a (fun i ↦ by fin_cases i <;> norm_num [a])
  have hb_cl : b ∈ closure Ω := hcl_of b (fun i ↦ by fin_cases i <;> norm_num [b])
  have ha_ne : a ≠ x₀ := fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num [a, x₀] at h0
  have hb_ne : b ≠ x₀ := fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num [b, x₀] at h0
  obtain ⟨q, hq⟩ := hasStrictSupportingHyperplanes_iff.1 hstrict x₀ hx₀_fr
  have hqa := hq a ha_cl ha_ne
  have hqb := hq b hb_cl hb_ne
  have hsum_zero : (a - x₀) + (b - x₀) = 0 := by
    ext i; fin_cases i <;> norm_num [a, b, x₀]
  have hinner_zero : ⟪q, a - x₀⟫_ℝ + ⟪q, b - x₀⟫_ℝ = 0 := by
    rw [← inner_add_right, hsum_zero, inner_zero_right]
  linarith

end Witness

end AlexandrovDirichlet

end
