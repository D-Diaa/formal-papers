module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.VariationalAnalysis.PsiSemismooth.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Norkin Generalized Differentiability and Clarke Inclusion

Euclidean Norkin–Clarke theory for $\Psi$-semismooth mappings:

1. **Norkin generalized differentiability & local Lipschitz regularity**:
   `IsNorkinGeneralizedDiff`, `isNorkinGeneralizedDiff_of_isPsiSemismoothOn`,
   `locallyLipschitzOn_of_isPsiSemismoothOn`, and
   `locallyLipschitzOn_of_isPsiSemismoothOn_scalar`.
2. **Vector and scalar Norkin–Clarke inclusions & strict differentiability**:
   `clarkeJacobian_subset_mapConvClosure_of_isPsiSemismoothOn`,
   `clarkeSubdiff_subset_mapConvClosure_of_isPsiSemismoothOn`,
   `strictDiff_of_mapConvClosure_eq_singleton`,
   `ae_strictDiff_and_singleton_of_isPsiSemismoothOn`,
   `ae_strictDiff_and_singleton_of_isPsiSemismoothOn_scalar`, and
   `exists_isPsiSemismoothOn_iff_gSemismoothOn`.

## Main declarations
- `VariationalAnalysis.IsNorkinGeneralizedDiff`,
  `VariationalAnalysis.isNorkinGeneralizedDiff_of_isPsiSemismoothOn`.
- `VariationalAnalysis.locallyLipschitzOn_of_isPsiSemismoothOn`,
  `VariationalAnalysis.locallyLipschitzOn_of_isPsiSemismoothOn_scalar`.
- `VariationalAnalysis.clarkeJacobian_subset_mapConvClosure_of_isPsiSemismoothOn`,
  `VariationalAnalysis.clarkeSubdiff_subset_mapConvClosure_of_isPsiSemismoothOn`.
- `VariationalAnalysis.strictDiff_of_mapConvClosure_eq_singleton`,
  `VariationalAnalysis.ae_strictDiff_and_singleton_of_isPsiSemismoothOn`,
  `VariationalAnalysis.ae_strictDiff_and_singleton_of_isPsiSemismoothOn_scalar`,
  `VariationalAnalysis.exists_isPsiSemismoothOn_iff_gSemismoothOn`.
-/

@[expose] public section

open Filter Set Metric ContinuousLinearMap MeasureTheory
open scoped Topology ENNReal NNReal Pointwise

namespace VariationalAnalysis

section NorkinClarke
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Norkin generalized differentiability of `Fmap : E → F` on `Ω : Set E`. -/
def IsNorkinGeneralizedDiff (Fmap : E → F) (Ω : Set E) : Prop :=
  ∃ G : E → Set (E →L[ℝ] F),
    (∀ x ∈ Ω, (G x).Nonempty ∧ Convex ℝ (G x) ∧ IsCompact (G x) ∧
      ∀ {V : Set (E →L[ℝ] F)}, IsOpen V → G x ⊆ V → {u | G u ⊆ V} ∈ 𝓝 x) ∧
    IsPsiSemismoothOn Fmap G Ω

/-- Definitional unfolding of `IsNorkinGeneralizedDiff`. -/
theorem isNorkinGeneralizedDiff_def (Fmap : E → F) (Ω : Set E) :
    IsNorkinGeneralizedDiff Fmap Ω ↔
      ∃ G : E → Set (E →L[ℝ] F),
        (∀ x ∈ Ω, (G x).Nonempty ∧ Convex ℝ (G x) ∧ IsCompact (G x) ∧
          ∀ {V : Set (E →L[ℝ] F)}, IsOpen V → G x ⊆ V → {u | G u ⊆ V} ∈ 𝓝 x) ∧
        IsPsiSemismoothOn Fmap G Ω := Iff.rfl

/-- Logical characterization of `IsNorkinGeneralizedDiff`. -/
@[simp, grind =] theorem isNorkinGeneralizedDiff_iff {Fmap : E → F} {Ω : Set E} :
    IsNorkinGeneralizedDiff Fmap Ω ↔
      ∃ G : E → Set (E →L[ℝ] F),
        (∀ x ∈ Ω, (G x).Nonempty ∧ Convex ℝ (G x) ∧ IsCompact (G x) ∧
          ∀ {V : Set (E →L[ℝ] F)}, IsOpen V → G x ⊆ V → {u | G u ⊆ V} ∈ 𝓝 x) ∧
        IsPsiSemismoothOn Fmap G Ω := Iff.rfl

/-- In finite dimensions, every $\Psi$-semismooth map on an open domain `Ω` is Norkin generalized
differentiable with `G = mapConvClosure Ψ`. -/
theorem isNorkinGeneralizedDiff_of_isPsiSemismoothOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)} {Ω : Set E} (hΩ : IsOpen Ω)
    (h : IsPsiSemismoothOn Fmap Ψ Ω) :
    IsNorkinGeneralizedDiff Fmap Ω := by
  refine ⟨VariationalAnalysis.mapConvClosure Ψ, fun x hx ↦ ?_, h.mapConvClosure hΩ⟩
  obtain ⟨_, hne, hbdd, _⟩ := h x hx
  exact ⟨(mem_of_mem_nhds hne).mono (subset_mapConvClosure Ψ x),
    convex_mapConvClosure Ψ x, isCompact_mapConvClosure hbdd,
    fun hV hsub ↦ usc_mapConvClosure hbdd hV hsub⟩

/-- Every $\Psi$-semismooth map on an open domain `Ω` is locally Lipschitz on `Ω`. -/
theorem locallyLipschitzOn_of_isPsiSemismoothOn
    {Fmap : E → F} {Ψ : E → Set (E →L[ℝ] F)} {Ω : Set E} (hΩ : IsOpen Ω)
    (h : IsPsiSemismoothOn Fmap Ψ Ω) :
    LocallyLipschitzOn Ω Fmap := by
  intro x hx
  obtain ⟨_, _, ⟨U₁, hU₁, M, hM⟩, _⟩ := h x hx
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU₁ (hΩ.mem_nhds hx))
  let Kval : ℝ := max M 0 + 1
  let K : ℝ≥0 := ⟨Kval, by positivity⟩
  have hK_val : (K : ℝ) = max M 0 + 1 := rfl
  refine ⟨K, Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le]; intro y hy z hz
  by_cases hyz : y = z
  · subst hyz; simp
  have hyz_pos : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
  let γ : ℝ → E := fun t ↦ z + t • (y - z)
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x r := fun t ht ↦
    (convex_ball x r).segment_subset hz hy
      ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, by
        dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel⟩
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hF_cont : ContinuousOn Fmap Ω :=
    fun u hu ↦ (continuousAt_of_isPsiSemismoothAt hΩ (h u hu)).continuousWithinAt
  have hcomp_cont : ContinuousOn (fun t ↦ ‖Fmap (γ t) - Fmap z‖ - (K : ℝ) * t * ‖y - z‖)
      (Set.Icc (0 : ℝ) 1) :=
    ((hF_cont.comp hγ_cont.continuousOn fun t ht ↦ (hr_sub (hγ_ball t ht)).2).sub
      continuousOn_const).norm.sub ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ‖Fmap (γ t) - Fmap z‖ ≤ (K : ℝ) * t * ‖y - z‖}
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
  have hbdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hS_eq : S = Set.Icc (0 : ℝ) 1 ∩
      (fun t ↦ ‖Fmap (γ t) - Fmap z‖ - (K : ℝ) * t * ‖y - z‖) ⁻¹' Set.Iic 0 := by
    ext t; simp [S]
  have hS_closed : IsClosed S :=
    hS_eq ▸ hcomp_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0⟩ hbdd
  have ht₀_eq : t₀ = 1 := by
    by_contra hne1
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 hne1
    obtain ⟨_, hne_t₀, _, hrem_t₀⟩ := h (γ t₀) (hr_sub (hγ_ball t₀ ht₀_mem.1)).2
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (hγ_ball t₀ ht₀_mem.1))
        (Filter.inter_mem hne_t₀ (eventually_nhdsWithin_iff.1 (hrem_t₀ 1 zero_lt_one))))
    set s : ℝ := min 1 (t₀ + ρ / (2 * ‖y - z‖))
    have hts : t₀ < s := lt_min ht₀_lt (lt_add_of_pos_right t₀ (by positivity))
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1.trans hts.le, min_le_left _ _⟩
    have hdist_s : dist (γ s) (γ t₀) < ρ := by
      rw [dist_eq_norm, show γ s - γ t₀ = (s - t₀) • (y - z) by dsimp [γ]; rw [sub_smul]; abel,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hts.le)]
      calc (s - t₀) * ‖y - z‖
          ≤ (ρ / (2 * ‖y - z‖)) * ‖y - z‖ :=
            mul_le_mul_of_nonneg_right (by linarith [min_le_right 1 (t₀ + ρ / (2 * ‖y - z‖))])
              (norm_nonneg _)
        _ = ρ / 2 := by field_simp [hyz_pos.ne']
        _ < ρ := half_lt_self hρ
    obtain ⟨hγs_ball, ⟨A, hA⟩, hγs_rem⟩ := hρ_sub (Metric.mem_ball.2 hdist_s)
    have hγs_ne : γ s ≠ γ t₀ := fun hEq ↦ by
      have h0' : (s - t₀) • (y - z) = 0 := by
        have := congrArg (· - γ t₀) hEq; dsimp [γ] at this
        rwa [show z + s • (y - z) - (z + t₀ • (y - z)) = (s - t₀) • (y - z) by
          rw [sub_smul]; abel, sub_self] at this
      rcases smul_eq_zero.1 h0' with hs0 | hyz0
      · linarith
      · exact hyz (sub_eq_zero.1 hyz0)
    have hA_le : ‖A‖ ≤ max M 0 :=
      (hM (γ s) (hr_sub hγs_ball).1 A hA).trans (le_max_left _ _)
    have hstep_le : ‖Fmap (γ s) - Fmap (γ t₀)‖ ≤ (K : ℝ) * (s - t₀) * ‖y - z‖ := by
      have hnorm_eq : ‖γ s - γ t₀‖ = (s - t₀) * ‖y - z‖ := by
        rw [show γ s - γ t₀ = (s - t₀) • (y - z) by dsimp [γ]; rw [sub_smul]; abel,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hts.le)]
      calc ‖Fmap (γ s) - Fmap (γ t₀)‖
          = ‖(Fmap (γ s) - Fmap (γ t₀) - A (γ s - γ t₀)) + A (γ s - γ t₀)‖ := by
              rw [sub_add_cancel]
        _ ≤ ‖Fmap (γ s) - Fmap (γ t₀) - A (γ s - γ t₀)‖ + ‖A (γ s - γ t₀)‖ := norm_add_le _ _
        _ ≤ 1 * ‖γ s - γ t₀‖ + ‖A‖ * ‖γ s - γ t₀‖ :=
            add_le_add (hγs_rem ⟨(hr_sub hγs_ball).2, hγs_ne⟩ A hA) (A.le_opNorm _)
        _ ≤ 1 * ‖γ s - γ t₀‖ + max M 0 * ‖γ s - γ t₀‖ := by gcongr
        _ = (K : ℝ) * (s - t₀) * ‖y - z‖ := by rw [hnorm_eq, hK_val]; ring
    have hs_in_S : s ∈ S := ⟨hs_mem, by
      calc ‖Fmap (γ s) - Fmap z‖
          = ‖(Fmap (γ s) - Fmap (γ t₀)) + (Fmap (γ t₀) - Fmap z)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖Fmap (γ s) - Fmap (γ t₀)‖ + ‖Fmap (γ t₀) - Fmap z‖ := norm_add_le _ _
        _ ≤ (K : ℝ) * (s - t₀) * ‖y - z‖ + (K : ℝ) * t₀ * ‖y - z‖ :=
            add_le_add hstep_le ht₀_mem.2
        _ = (K : ℝ) * s * ‖y - z‖ := by ring⟩
    exact hts.not_ge (le_csSup hbdd hs_in_S)
  simpa [γ, ht₀_eq] using ht₀_mem.2

/-- Scalar specialization of `locallyLipschitzOn_of_isPsiSemismoothOn`. -/
theorem locallyLipschitzOn_of_isPsiSemismoothOn_scalar
    {f : E → ℝ} {Ψ : E → Set (E →L[ℝ] ℝ)} {Ω : Set E} (hΩ : IsOpen Ω)
    (h : IsPsiSemismoothOn f Ψ Ω) :
    LocallyLipschitzOn Ω f ∧ ∀ x ∈ Ω, IsLocallyLipschitzAt f x := by
  have hloc := locallyLipschitzOn_of_isPsiSemismoothOn hΩ h
  refine ⟨hloc, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hlip⟩ := hloc hx
  exact ⟨K, isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨t, hΩ.nhdsWithin_eq hx ▸ ht, hlip⟩⟩

end NorkinClarke

section EuclideanNorkin

private lemma effrosMeasurable_mapConvClosure_selector
    {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Fmap : E → F'} {Ψ : E → Set (E →L[ℝ] F')} {Ω : Set E} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω) :
    ∃ A : E → (E →L[ℝ] F'), Measurable A ∧ ∀ y ∈ Ω, A y ∈ mapConvClosure Ψ y := by
  classical
  let X := E →L[ℝ] F'
  let Φ : E → Set X := fun y ↦ if y ∈ Ω then mapConvClosure Ψ y else {0}
  have hΦ_ne : ∀ y, (Φ y).Nonempty := fun y ↦ by
    by_cases hy : y ∈ Ω
    · have hΦy : Φ y = mapConvClosure Ψ y := ite_eq_left hy
      rw [hΦy]
      exact (mem_of_mem_nhds (hF y hy).2.1).mono (subset_mapConvClosure Ψ y)
    · have hΦy : Φ y = {0} := ite_eq_right hy
      rw [hΦy]
      exact singleton_nonempty 0
  have hΦ_closed : ∀ y, IsClosed (Φ y) := fun y ↦ by
    by_cases hy : y ∈ Ω
    · have hΦy : Φ y = mapConvClosure Ψ y := ite_eq_left hy
      rw [hΦy]
      exact (isCompact_mapConvClosure (hF y hy).2.2.1).isClosed
    · have hΦy : Φ y = {0} := ite_eq_right hy
      rw [hΦy]
      exact isClosed_singleton
  have hK_meas : ∀ K : Set X, IsCompact K → MeasurableSet {y | (Φ y ∩ K).Nonempty} := by
    intro K hK
    set AK : Set E := {y ∈ Ω | (mapConvClosure Ψ y ∩ K).Nonempty}
    have hAK_open : IsOpen (Ω \ AK) := isOpen_iff_mem_nhds.2 fun y ⟨hyΩ, hyK⟩ ↦ by
      have hsub : mapConvClosure Ψ y ⊆ Kᶜ := fun M hM hMK ↦ hyK ⟨hyΩ, ⟨M, hM, hMK⟩⟩
      filter_upwards [hΩ.mem_nhds hyΩ, usc_mapConvClosure (hF y hyΩ).2.2.1
        hK.isClosed.isOpen_compl hsub] with u huΩ hu_sub
      exact ⟨huΩ, fun h ↦ by obtain ⟨M, hMu, hMK⟩ := h.2; exact hu_sub hMu hMK⟩
    have hAK_eq : AK = Ω \ (Ω \ AK) := by
      ext y; simp only [AK, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
    have hAK_meas : MeasurableSet AK := hAK_eq ▸ hΩ.measurableSet.diff hAK_open.measurableSet
    have hpre_eq : {y | (Φ y ∩ K).Nonempty} = AK ∪ (if (0 : X) ∈ K then Ωᶜ else ∅) := by
      ext y; by_cases hy : y ∈ Ω
      · have hΦy : Φ y = mapConvClosure Ψ y := ite_eq_left hy
        by_cases h0 : (0 : X) ∈ K <;> simp [AK, hy, h0, hΦy]
      · have hΦy : Φ y = {0} := ite_eq_right hy
        by_cases h0 : (0 : X) ∈ K <;> simp [AK, hy, h0, hΦy]
    rw [hpre_eq]; refine hAK_meas.union ?_
    split_ifs; exacts [hΩ.measurableSet.compl, MeasurableSet.empty]
  have hΦ_eff : IsEffrosMeasurable Φ := by
    intro U hU
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense X
    let I : Set (X × ℕ) := {q | q.1 ∈ s ∧ Metric.closedBall q.1 (1 / ((q.2 : ℝ) + 1)) ⊆ U}
    have hI_cnt : I.Countable := (hs_cnt.prod countable_univ).mono fun _ h ↦ And.intro h.1 trivial
    have hU_eq : U = ⋃ q ∈ I, Metric.closedBall q.1 (1 / ((q.2 : ℝ) + 1)) := by
      ext M; refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU M hM
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr)
        obtain ⟨p, hpM, hps⟩ := hs_dense.inter_open_nonempty
          (Metric.ball M (1 / ((m : ℝ) + 1))) Metric.isOpen_ball
          ⟨M, Metric.mem_ball_self (by positivity)⟩
        refine mem_iUnion₂.2 ⟨(p, m), ⟨hps, fun z hz ↦ hball (Metric.mem_ball.2 ?_)⟩, ?_⟩
        · calc dist z M ≤ dist z p + dist p M := dist_triangle z p M
            _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) :=
                add_le_add (Metric.mem_closedBall.1 hz) (Metric.mem_ball.1 hpM).le
            _ < r / 2 + r / 2 := add_lt_add hm hm
            _ = r := add_halves r
        · exact Metric.mem_closedBall.2 (dist_comm p M ▸ (Metric.mem_ball.1 hpM).le)
      · obtain ⟨q, hqI, hMq⟩ := mem_iUnion₂.1 hM; exact hqI.2 hMq
    rw [show SetValuedMap.preimage Φ U =
        ⋃ q ∈ I, {y | (Φ y ∩ Metric.closedBall q.1 (1 / ((q.2 : ℝ) + 1))).Nonempty} by
      ext y
      simp only [SetValuedMap.mem_preimage_iff, hU_eq, Set.mem_iUnion, Set.inter_iUnion,
        Set.nonempty_iUnion, exists_prop, Set.mem_ofPred_eq]]
    exact MeasurableSet.biUnion hI_cnt fun q _ ↦ hK_meas _ (isCompact_closedBall _ _)
  obtain ⟨A, hA_meas, hA_mem⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable hΦ_ne hΦ_closed hΦ_eff
  exact ⟨A, hA_meas, fun y hy ↦ by simpa [Φ, hy] using hA_mem y⟩

private lemma exists_countable_ball_cover_of_isOpen {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] {Ω : Set E} (hΩ : IsOpen Ω) :
    ∃ Q : Set (E × ℝ), Q.Countable ∧
      (∀ q ∈ Q, 0 < q.2 ∧ Metric.closedBall q.1 (2 * q.2) ⊆ Ω) ∧
      Ω = ⋃ q ∈ Q, Metric.ball q.1 q.2 := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense E
  let I : Set (E × ℕ) :=
    {q | q.1 ∈ s ∧ Metric.closedBall q.1 (2 * (1 / ((q.2 : ℝ) + 1))) ⊆ Ω}
  have hI_cnt : I.Countable := (hs_cnt.prod countable_univ).mono fun _ h ↦ And.intro h.1 trivial
  let f : E × ℕ → E × ℝ := fun q ↦ (q.1, 1 / ((q.2 : ℝ) + 1))
  refine ⟨f '' I, hI_cnt.image f, ?_, ?_⟩
  · rintro _ ⟨q, hqI, rfl⟩; exact ⟨by positivity, hqI.2⟩
  · ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ y hy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < R / 4)
      set r : ℝ := 1 / ((m : ℝ) + 1); have hr : 0 < r := by positivity
      obtain ⟨p, hpy, hps⟩ := hs_dense.inter_open_nonempty
        (Metric.ball y (min (R / 4) r)) Metric.isOpen_ball
        ⟨y, Metric.mem_ball_self (lt_min (by positivity) hr)⟩
      have hpI : (p, m) ∈ I := ⟨hps, fun z hz ↦ hball (Metric.mem_ball.2 ?_)⟩
      · refine mem_iUnion₂.2 ⟨f (p, m), mem_image_of_mem f hpI, Metric.mem_ball.2 ?_⟩
        exact dist_comm p y ▸ (Metric.mem_ball.1 hpy).trans_le (min_le_right _ _)
      · calc dist z y ≤ dist z p + dist p y := dist_triangle z p y
          _ ≤ 2 * r + min (R / 4) r := add_le_add (Metric.mem_closedBall.1 hz)
              (Metric.mem_ball.1 hpy).le
          _ < 2 * (R / 4) + R / 4 := add_lt_add_of_lt_of_le (by linarith) (min_le_left _ _)
          _ < R := by linarith
    · obtain ⟨_, ⟨q, hqI, rfl⟩, hyb⟩ := mem_iUnion₂.1 hy
      have hpos : (0 : ℝ) < 1 / ((q.2 : ℝ) + 1) := by positivity
      exact hqI.2 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hyb))

private lemma ae_fderiv_eq_measurable_of_isPsiSemismoothOn {n : ℕ}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Fmap : EuclideanSpace ℝ (Fin n) → F'}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] F')}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω) :
    ∃ A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] F'),
      Measurable A ∧ (∀ y ∈ Ω, A y ∈ mapConvClosure Ψ y) ∧
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        y ∈ Ω → DifferentiableAt ℝ Fmap y ∧ fderiv ℝ Fmap y = A y := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨A, hA_meas, hA_mem⟩ := effrosMeasurable_mapConvClosure_selector hΩ hF
  have hloc : LocallyLipschitzOn Ω Fmap := locallyLipschitzOn_of_isPsiSemismoothOn hΩ hF
  have hdiff_ae : ∀ᵐ y ∂(volume : Measure E), y ∈ Ω → DifferentiableAt ℝ Fmap y :=
    hloc.ae_differentiableAt_of_mem hΩ
  obtain ⟨Q, hQ_cnt, hQ_spec, hΩ_eq⟩ := exists_countable_ball_cover_of_isOpen hΩ
  have h_dir : ∀ v : E, ∀ᵐ y ∂(volume : Measure E),
      y ∈ Ω → DifferentiableAt ℝ Fmap y → fderiv ℝ Fmap y v = A y v := by
    intro v
    have h_ball : ∀ q ∈ Q, ∀ᵐ y ∂(volume : Measure E),
        y ∈ Metric.ball q.1 q.2 → DifferentiableAt ℝ Fmap y → fderiv ℝ Fmap y v = A y v := by
      rintro ⟨c, r⟩ hcr
      obtain ⟨hr, hcb_sub⟩ := hQ_spec (c, r) hcr
      have hbd_ex : ∀ z ∈ Metric.closedBall c (2 * r),
          ∃ U ∈ 𝓝 z, ∃ M : ℝ, ∀ u ∈ U, ∀ B ∈ mapConvClosure Ψ u, ‖B‖ ≤ M := fun z hz ↦
        isLocallyBoundedMapAt_mapConvClosure (hF z (hcb_sub hz)).2.2.1
      choose Uf hUf Mf hMf using hbd_ex
      obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_closedBall c (2 * r)).elim_nhds_subcover
        (fun z ↦ if hz : z ∈ Metric.closedBall c (2 * r) then Uf z hz else ∅)
        fun z hz ↦ by simp only [hz, ↓reduceDIte]; exact hUf z hz
      let Mnn : ℝ≥0 := t.attach.sup fun p ↦ ⟨max (Mf p.1 (ht_sub p.1 p.2)) 0, le_max_right _ _⟩
      let M : ℝ := (Mnn : ℝ)
      have hM_nn : 0 ≤ M := Mnn.coe_nonneg
      have hM_cb : ∀ z ∈ Metric.closedBall c (2 * r), ‖A z‖ ≤ M := fun z hz ↦ by
        obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.1 (ht_cov hz)
        have hw : w ∈ Metric.closedBall c (2 * r) := ht_sub w hwt
        simp only [hw, ↓reduceDIte] at hzw
        exact (hMf w hw z hzw (A z) (hA_mem z (hcb_sub hz))).trans
          ((le_max_left _ _).trans (NNReal.coe_le_coe.2 (Finset.le_sup
            (f := fun p : t ↦ ⟨max (Mf p.1 (ht_sub p.1 p.2)) 0, le_max_right _ _⟩)
            (Finset.mem_attach t ⟨w, hwt⟩))))
      let g : E → F' := Set.indicator (Metric.ball c (2 * r)) (fun y ↦ A y v)
      have hg_meas : AEStronglyMeasurable g volume :=
        ((ContinuousLinearMap.apply ℝ F' v).continuous.aestronglyMeasurable.comp_measurable
          hA_meas).indicator measurableSet_ball
      have hg_bound : ∀ y, ‖g y‖ ≤ M * ‖v‖ := fun y ↦ by
        by_cases hy : y ∈ Metric.ball c (2 * r)
        · dsimp [g]; rw [Set.indicator_of_mem hy]
          exact ((A y).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right
              (hM_cb y (Metric.ball_subset_closedBall hy)) (norm_nonneg v))
        · dsimp [g]; rw [Set.indicator_of_notMem hy, norm_zero]
          exact mul_nonneg hM_nn (norm_nonneg v)
      have hg_int : Integrable g volume :=
        ((integrableOn_const (C := M * ‖v‖)
          (isCompact_closedBall c (2 * r)).measure_lt_top.ne).integrable_indicator
          measurableSet_closedBall).mono hg_meas (.of_forall fun y ↦ by
            by_cases hy : y ∈ Metric.closedBall c (2 * r)
            · rw [indicator_of_mem hy, Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg v))]
              exact hg_bound y
            · have hyb : y ∉ Metric.ball c (2 * r) :=
                fun h ↦ hy (Metric.ball_subset_closedBall h)
              dsimp [g]
              rw [indicator_of_notMem hy, indicator_of_notMem hyb]
              simp)
      have hg_memLp : MemLp g 1 volume := memLp_one_iff_integrable.2 hg_int
      let gLp : Lp F' 1 (volume : Measure E) := hg_memLp.toLp g
      let hseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have hh_lim : Tendsto hseq atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h_vadd : Tendsto (fun k : ℕ ↦ DomAddAct.mk (hseq k • v) +ᵥ gLp) atTop (𝓝 gLp) := by
        have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
        have h0 : (DomAddAct.mk (0 : E)) +ᵥ gLp = gLp := by ext1; simp
        have hcont_act : Continuous (fun a : DomAddAct E ↦ a +ᵥ gLp) :=
          continuous_id.vadd continuous_const
        have ht0 := hcont_act.tendsto (DomAddAct.mk (0 : E))
        rw [h0] at ht0
        refine ht0.comp ((DomAddAct.continuous_mk.tendsto (0 : E)).comp ?_)
        simpa only [zero_smul] using hh_lim.smul (tendsto_const_nhds (x := v))
      have h_meas : TendstoInMeasure volume (fun k y ↦ g (y + hseq k • v)) atTop g := by
        rw [tendstoInMeasure_iff_eNorm]; intro ε hε hε_top
        have hm := (tendstoInMeasure_iff_eNorm.1 (tendstoInMeasure_of_tendsto_Lp h_vadd))
          ε hε hε_top
        refine hm.congr fun k ↦ measure_congr ?_
        have hk1 : (fun y ↦ (DomAddAct.mk (hseq k • v) +ᵥ gLp : Lp F' 1 volume) y) =ᵐ[volume]
            fun y ↦ gLp (hseq k • v +ᵥ y) :=
          DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (hseq k • v)) gLp
        have hk2 : (fun y ↦ gLp (hseq k • v +ᵥ y)) =ᵐ[volume] fun y ↦ g (y + hseq k • v) :=
          (hg_memLp.coeFn_toLp.comp_tendsto
            (measurePreserving_add_left (volume : Measure E)
              (hseq k • v)).quasiMeasurePreserving.tendsto_ae).mono
            fun y hy ↦ by simpa [vadd_eq_add, add_comm] using hy
        filter_upwards [hk1.trans hk2, hg_memLp.coeFn_toLp] with y hy1 hy2
        rw [hy1, show (gLp : E → F') y = g y from hy2]
      obtain ⟨φ, hφ_mono, hφ_ae⟩ := h_meas.exists_seq_tendsto_ae
      filter_upwards [hφ_ae] with y hy_lim hyb hyd
      have hyΩ : y ∈ Ω := hcb_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (by linarith) hyb))
      have ht_y : Tendsto (fun k ↦ y + hseq (φ k) • v) atTop (𝓝 y) := by
        simpa only [Function.comp_def, zero_smul, add_zero] using (tendsto_const_nhds (x := y)).add
          ((hh_lim.comp hφ_mono.tendsto_atTop).smul (tendsto_const_nhds (x := v)))
      have h_ev_ball : ∀ᶠ k in atTop, y + hseq (φ k) • v ∈ Metric.ball c (2 * r) :=
        ht_y.eventually (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hyb))
      have hy_ball2 : y ∈ Metric.ball c (2 * r) := Metric.ball_subset_ball (by linarith) hyb
      have hA_lim : Tendsto (fun k ↦ A (y + hseq (φ k) • v) v) atTop (𝓝 (A y v)) := by
        have hgy : g y = A y v := Set.indicator_of_mem hy_ball2 _
        rw [← hgy]
        refine hy_lim.congr' ?_
        filter_upwards [h_ev_ball] with k hk
        exact Set.indicator_of_mem hk _
      have hslope_lim : Tendsto
          (fun k ↦ (hseq (φ k))⁻¹ • (Fmap (y + hseq (φ k) • v) - Fmap y))
          atTop (𝓝 (fderiv ℝ Fmap y v)) := by
        have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
        have hcomp := (hasDerivAt_iff_tendsto_slope.1
          ((by simpa using hyd.hasFDerivAt :
            HasFDerivAt Fmap (fderiv ℝ Fmap y) (y + (0 : ℝ) • v)).comp_hasDerivAt 0 hline))
        have hht : Tendsto (fun k ↦ hseq (φ k)) atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.2
            ⟨hh_lim.comp hφ_mono.tendsto_atTop,
              .of_forall fun k ↦ (by positivity : 0 < hseq (φ k)).ne'⟩
        simpa [Function.comp_def, slope, vsub_eq_sub, sub_zero, zero_smul, add_zero] using
          hcomp.comp hht
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have hε' : 0 < (ε / 3) / (‖v‖ + 1) :=
        div_pos (div_pos hε (by norm_num)) (add_pos_of_nonneg_of_pos (norm_nonneg v) zero_lt_one)
      have hF_conv := hF.mapConvClosure hΩ
      obtain ⟨_, _, _, hrem⟩ := hF_conv y hyΩ
      have hrem_ev : ∀ᶠ k in atTop,
          ‖Fmap (y + hseq (φ k) • v) - Fmap y -
            A (y + hseq (φ k) • v) (hseq (φ k) • v)‖ ≤
            ((ε / 3) / (‖v‖ + 1)) * ‖hseq (φ k) • v‖ := by
        by_cases hv0 : v = 0
        · refine .of_forall fun k ↦ ?_; subst hv0; simp
        · have ht_ne : Tendsto (fun k ↦ y + hseq (φ k) • v) atTop (𝓝[Ω \ {y}] y) :=
            tendsto_nhdsWithin_iff.2 ⟨ht_y, (h_ev_ball.mono fun k hk ↦ ⟨hcb_sub
              (Metric.ball_subset_closedBall hk), fun hEq ↦ by
                have h0 : hseq (φ k) • v = 0 := by simpa using congrArg (· - y) hEq
                rcases smul_eq_zero.1 h0 with hs | hv
                · exact (by positivity : (0 : ℝ) < hseq (φ k)).ne' hs
                · exact hv0 hv⟩)⟩
          filter_upwards [ht_ne.eventually (hrem _ hε'), h_ev_ball] with k hk_rem hk_b
          simpa only [add_sub_cancel_left] using
            hk_rem _ (hA_mem _ (hcb_sub (Metric.ball_subset_closedBall hk_b)))
      obtain ⟨k, hk_rem, hk_s, hk_A⟩ :=
        (hrem_ev.and ((Metric.tendsto_nhds.1 hslope_lim (ε / 3) (by positivity)).and
          (Metric.tendsto_nhds.1 hA_lim (ε / 3) (by positivity)))).exists
      have hhk_pos : 0 < hseq (φ k) := by positivity
      have h_mid : dist ((hseq (φ k))⁻¹ • (Fmap (y + hseq (φ k) • v) - Fmap y))
          (A (y + hseq (φ k) • v) v) ≤ ε / 3 := by
        rw [dist_eq_norm, show (hseq (φ k))⁻¹ • (Fmap (y + hseq (φ k) • v) - Fmap y) -
            A (y + hseq (φ k) • v) v =
            (hseq (φ k))⁻¹ • (Fmap (y + hseq (φ k) • v) - Fmap y -
              A (y + hseq (φ k) • v) (hseq (φ k) • v)) by
          simp only [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hhk_pos.ne', one_smul],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hhk_pos.le)]
        calc (hseq (φ k))⁻¹ * ‖Fmap (y + hseq (φ k) • v) - Fmap y -
                A (y + hseq (φ k) • v) (hseq (φ k) • v)‖
            ≤ (hseq (φ k))⁻¹ * (((ε / 3) / (‖v‖ + 1)) * ‖hseq (φ k) • v‖) :=
              mul_le_mul_of_nonneg_left hk_rem (inv_nonneg.2 hhk_pos.le)
          _ = ((ε / 3) / (‖v‖ + 1)) * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg hhk_pos.le]; field_simp [hhk_pos.ne']
          _ = (ε / 3) * (‖v‖ / (‖v‖ + 1)) := by ring
          _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
          _ = ε / 3 := mul_one _
      calc dist (fderiv ℝ Fmap y v) (A y v)
          ≤ dist (fderiv ℝ Fmap y v) ((hseq (φ k))⁻¹ • (Fmap (y + hseq (φ k) • v) - Fmap y)) +
              dist ((hseq (φ k))⁻¹ • (Fmap (y + hseq (φ k) • v) - Fmap y)) (A y v) :=
            dist_triangle _ _ _
        _ ≤ dist (fderiv ℝ Fmap y v) ((hseq (φ k))⁻¹ • (Fmap (y + hseq (φ k) • v) - Fmap y)) +
              (dist ((hseq (φ k))⁻¹ • (Fmap (y + hseq (φ k) • v) - Fmap y))
                (A (y + hseq (φ k) • v) v) + dist (A (y + hseq (φ k) • v) v) (A y v)) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ ≤ ε / 3 + (ε / 3 + ε / 3) :=
            add_le_add (by rw [dist_comm]; exact hk_s.le) (add_le_add h_mid hk_A.le)
        _ = ε := by ring
    filter_upwards [(ae_ball_iff hQ_cnt).2 h_ball] with y hy hyΩ hyd
    rw [hΩ_eq, mem_iUnion₂] at hyΩ
    obtain ⟨q, hqQ, hyq⟩ := hyΩ
    exact hy q hqQ hyq hyd
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h_all : ∀ᵐ y ∂(volume : Measure E), ∀ i : Fin n,
      y ∈ Ω → DifferentiableAt ℝ Fmap y → fderiv ℝ Fmap y (b i) = A y (b i) :=
    ae_all_iff.2 fun i ↦ h_dir (b i)
  refine ⟨A, hA_meas, hA_mem, ?_⟩
  filter_upwards [hdiff_ae, h_all] with y hydiff hall hyΩ
  have hyd : DifferentiableAt ℝ Fmap y := hydiff hyΩ
  exact ⟨hyd, ContinuousLinearMap.coe_inj.1 (b.toBasis.ext fun i ↦ hall i hyΩ hyd)⟩

private lemma hasDerivAt_bump_scalar (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max (1 - t) 0 ^ 2) (-2 * max (1 - s) 0) s := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds s (lt_min zero_lt_one (half_pos hε))] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  rcases lt_or_ge 1 s with hs | hs <;> rcases lt_or_ge 1 t with ht1 | ht1
  · rw [max_eq_right (sub_nonpos.2 ht1.le), max_eq_right (sub_nonpos.2 hs.le)]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, smul_zero, sub_zero, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)
  · rw [max_eq_left (sub_nonneg.2 ht1), max_eq_right (sub_nonpos.2 hs.le)]
    have hid : ‖(1 - t) ^ 2 - (0 : ℝ) ^ 2 - (t - s) • (-2 * 0)‖ = |(1 - t) ^ 2| := by
      rw [smul_eq_mul, show (1 - t) ^ 2 - (0 : ℝ) ^ 2 - (t - s) * (-2 * 0) =
        (1 - t) ^ 2 by ring, Real.norm_eq_abs]
    rw [hid, abs_pow, sq, Real.norm_eq_abs]
    have h1t : 1 - t ≤ |t - s| := by rw [abs_of_neg (by linarith)]; linarith
    have hts : |t - s| ≤ ε / 2 := (ht.trans_le (min_le_right _ _)).le
    rw [abs_of_nonneg (sub_nonneg.2 ht1)]
    calc (1 - t) * (1 - t) ≤ |t - s| * |t - s| :=
          mul_le_mul h1t h1t (sub_nonneg.2 ht1) (abs_nonneg _)
      _ ≤ (ε / 2) * |t - s| := mul_le_mul_of_nonneg_right hts (abs_nonneg _)
      _ ≤ ε * |t - s| := mul_le_mul_of_nonneg_right (half_le_self hε.le) (abs_nonneg _)
  · rw [max_eq_right (sub_nonpos.2 ht1.le), max_eq_left (sub_nonneg.2 hs)]
    have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs
    have hid : ‖(0 : ℝ) ^ 2 - (1 - s) ^ 2 - (t - s) • (-2 * (1 - s))‖ =
        |(1 - s) * (2 * (t - s) - (1 - s))| := by
      rw [smul_eq_mul, show (0 : ℝ) ^ 2 - (1 - s) ^ 2 - (t - s) * (-2 * (1 - s)) =
        (1 - s) * (2 * (t - s) - (1 - s)) by ring, Real.norm_eq_abs]
    rw [hid, abs_mul, Real.norm_eq_abs]
    have h1 : 1 - s ≤ |t - s| := by rw [abs_of_pos (by linarith)]; linarith
    have h2 : |2 * (t - s) - (1 - s)| ≤ 2 * |t - s| := by
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    have hts : |t - s| ≤ ε / 2 := (ht.trans_le (min_le_right _ _)).le
    calc |1 - s| * |2 * (t - s) - (1 - s)|
        = (1 - s) * |2 * (t - s) - (1 - s)| := by rw [abs_of_nonneg h1s]
      _ ≤ |t - s| * (2 * |t - s|) := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ = 2 * |t - s| * |t - s| := by ring
      _ ≤ 2 * (ε / 2) * |t - s| := by gcongr
      _ = ε * |t - s| := by ring
  · rw [max_eq_left (sub_nonneg.2 ht1), max_eq_left (sub_nonneg.2 hs)]
    have hid : ‖(1 - t) ^ 2 - (1 - s) ^ 2 - (t - s) • (-2 * (1 - s))‖ = |(t - s) ^ 2| := by
      rw [smul_eq_mul, show (1 - t) ^ 2 - (1 - s) ^ 2 - (t - s) * (-2 * (1 - s)) =
        (t - s) ^ 2 by ring, Real.norm_eq_abs]
    rw [hid, abs_pow, sq, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((ht.trans_le (min_le_right _ _)).le.trans
      (half_le_self hε.le)) (abs_nonneg _)

private lemma integrable_mollifier_grad_smul {n : ℕ}
    {Dφ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H : EuclideanSpace ℝ (Fin n) → F'} {u v : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hρ : 0 < ρ) (hDφ_cont : Continuous Dφ)
    (hDφ_supp : ∀ w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, Dφ w = 0)
    (hH_cont : ContinuousOn H (Metric.closedBall u (2 * ρ))) :
    Integrable (fun w ↦ (Dφ (u - w) v) • H w) volume := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall u (2 * ρ)).exists_bound_of_continuousOn hH_cont
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).exists_bound_of_continuousOn
      hDφ_cont.continuousOn
  have hcont : Continuous (fun w ↦ (Dφ (u - w) v) • H w) := by
    rw [continuous_iff_continuousAt]; intro w
    by_cases hw : ‖w - u‖ < 2 * ρ
    · exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (hDφ_cont.comp (continuous_const.sub continuous_id))).continuousAt.smul
        (hH_cont.continuousAt (Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.2 hw)))
    · have hev : (fun w' ↦ (Dφ (u - w') v) • H w') =ᶠ[𝓝 w] 0 := by
        filter_upwards [Metric.ball_mem_nhds w (by linarith : 0 < ‖w - u‖ - ρ)] with w' hw'
        have hnot : u - w' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
          rw [Metric.mem_ball, dist_zero_right, norm_sub_rev, not_lt]
          have := dist_triangle w w' u
          rw [Metric.mem_ball, dist_comm w' w, dist_eq_norm] at hw'
          rw [dist_eq_norm w u, dist_eq_norm w w', dist_eq_norm w' u] at this; linarith
        simp [hDφ_supp _ hnot]
      exact continuousAt_const.congr hev.symm
  refine ((integrableOn_const (C := (max M₁ 0 * ‖v‖) * max M₀ 0)
    (isCompact_closedBall u (2 * ρ)).measure_lt_top.ne).integrable_indicator
    measurableSet_closedBall).mono hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ Metric.closedBall u (2 * ρ)
  · rw [norm_indicator_eq_indicator_norm, indicator_of_mem hw, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _)) (le_max_right _ _)),
      norm_smul, Real.norm_eq_abs]
    have h1 : |Dφ (u - w) v| ≤ max M₁ 0 * ‖v‖ := by
      by_cases huw : u - w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ
      · exact ((Dφ (u - w)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          ((hM₁ _ (Metric.ball_subset_closedBall huw)).trans (le_max_left _ _)) (norm_nonneg v))
      · rw [hDφ_supp _ huw, zero_apply, abs_zero]; positivity
    exact mul_le_mul h1 ((hM₀ w hw).trans (le_max_left _ _)) (norm_nonneg _)
      (mul_nonneg (le_max_right _ _) (norm_nonneg _))
  · have hnot : u - w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := fun h ↦ hw (by
      refine Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) ?_)
      rw [Metric.mem_ball, dist_comm w u, dist_eq_norm]
      simpa [Metric.mem_ball, dist_zero_right] using h)
    simp [hDφ_supp _ hnot, hw]

private lemma ibp_mollifier_identity {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Dφ : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H : EuclideanSpace ℝ (Fin n) → F'} {DH : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] F')}
    {u v : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} {K : ℝ≥0} (hρ : 0 < ρ)
    (hφ_deriv : ∀ w, HasFDerivAt φ (Dφ w) w)
    (hφ_supp : ∀ w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, φ w = 0 ∧ Dφ w = 0)
    (hDφ_cont : Continuous Dφ)
    (hH_cont : ContinuousOn H (Metric.closedBall u (2 * ρ)))
    (hH_lip : LipschitzOnWith K H (Metric.closedBall u (2 * ρ)))
    (hDH_ae : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      w ∈ Metric.ball u ρ → HasFDerivAt H (DH w) w) :
    (∫ w, (Dφ (u - w) v) • H w ∂volume) = ∫ w, φ (u - w) • DH w v ∂volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun w ↦ (hφ_deriv w).continuousAt
  obtain ⟨M₀_Dφ, hM₀_Dφ⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
    hDφ_cont.continuousOn
  let M_Dφ : ℝ := max M₀_Dφ 0; have hM_Dφ_nn : 0 ≤ M_Dφ := le_max_right _ _
  have hM_Dφ : ∀ z, ‖Dφ z‖ ≤ M_Dφ := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : E) ρ
    · exact (hM₀_Dφ z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
    · rw [(hφ_supp z hz).2, norm_zero]; exact hM_Dφ_nn
  obtain ⟨M₀_φ, hM₀_φ⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
    hφ_cont.continuousOn
  let M_φ : ℝ := max M₀_φ 0; have hM_φ_nn : 0 ≤ M_φ := le_max_right _ _
  have hM_φ : ∀ z, ‖φ z‖ ≤ M_φ := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : E) ρ
    · exact (hM₀_φ z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
    · rw [(hφ_supp z hz).1, norm_zero]; exact hM_φ_nn
  obtain ⟨M₀_H, hM₀_H⟩ := (isCompact_closedBall u (2 * ρ)).exists_bound_of_continuousOn hH_cont
  let M_H : ℝ := max M₀_H 0; have hM_H_nn : 0 ≤ M_H := le_max_right _ _
  have hM_H : ∀ w ∈ Metric.closedBall u (2 * ρ), ‖H w‖ ≤ M_H := fun w hw ↦
    (hM₀_H w hw).trans (le_max_left _ _)
  have cont_mul_H : ∀ (g : E → ℝ), Continuous g →
      (∀ w ∉ Metric.closedBall u (3 * ρ / 2), g w = 0) → Continuous (fun w ↦ g w • H w) :=
    fun g hg_cont hg_supp ↦ by
      rw [continuous_iff_continuousAt]; intro w
      by_cases hw : ‖w - u‖ < 2 * ρ
      · exact hg_cont.continuousAt.smul (hH_cont.continuousAt
          (Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.2 hw)))
      · have hev : (fun w' ↦ g w' • H w') =ᶠ[𝓝 w] 0 := by
          filter_upwards [Metric.ball_mem_nhds w (by linarith : 0 < ‖w - u‖ - 3 * ρ / 2)]
            with w' hw'
          have hnot : w' ∉ Metric.closedBall u (3 * ρ / 2) := by
            by_contra hle
            rw [Metric.mem_closedBall, dist_eq_norm] at hle
            have := dist_triangle w w' u
            rw [Metric.mem_ball, dist_comm w' w, dist_eq_norm] at hw'
            rw [dist_eq_norm w u, dist_eq_norm w w', dist_eq_norm w' u] at this; linarith
          simp [hg_supp w' hnot]
        exact continuousAt_const.congr hev.symm
  have int_of_supp : ∀ (f : E → F') (C : ℝ), AEStronglyMeasurable f volume →
      (∀ w, ‖f w‖ ≤ C) → (∀ w ∉ Metric.closedBall u (2 * ρ), f w = 0) →
      Integrable f volume := fun f C hf_meas hf_bd hf_supp ↦ by
    refine ((integrableOn_const (C := C)
      (isCompact_closedBall u (2 * ρ)).measure_lt_top.ne).integrable_indicator
        measurableSet_closedBall).mono hf_meas (.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ Metric.closedBall u (2 * ρ)
    · rw [norm_indicator_eq_indicator_norm, indicator_of_mem hw, Real.norm_of_nonneg
        ((norm_nonneg (f w)).trans (hf_bd w))]
      exact hf_bd w
    · rw [hf_supp w hw, norm_zero, norm_indicator_eq_indicator_norm, indicator_of_notMem hw]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖v‖).eventually
      (Iio_mem_nhds (by simpa only [zero_mul] using half_pos hρ)))
  let hseq : ℕ → ℝ := fun k ↦ 1 / (((k + N₀ : ℕ) : ℝ) + 1)
  have hh_pos : ∀ k, 0 < hseq k := fun k ↦ by positivity
  have hh_v : ∀ k, hseq k * ‖v‖ < ρ / 2 := fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  have hh_lim : Tendsto hseq atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N₀)
  have hf₁_supp : ∀ k, ∀ w ∉ Metric.closedBall u (3 * ρ / 2), φ ((u - w) + hseq k • v) = 0 :=
    fun k w hw ↦ (hφ_supp _ (by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw
      calc ρ ≤ ‖w - u‖ - hseq k * ‖v‖ := by linarith [hh_v k]
        _ = ‖u - w‖ - ‖-(hseq k • v)‖ := by rw [norm_sub_rev, norm_neg, norm_smul,
            Real.norm_of_nonneg (hh_pos k).le]
        _ ≤ ‖(u - w) - (-(hseq k • v))‖ := norm_sub_norm_le _ _
        _ = ‖(u - w) + hseq k • v‖ := by rw [sub_neg_eq_add])).1
  have hf₂_supp : ∀ w ∉ Metric.closedBall u (3 * ρ / 2), φ (u - w) = 0 := fun w hw ↦
    (hφ_supp _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_sub_rev]
      exact fun h ↦ hw (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.ball_subset_closedBall h)))).1
  have hf₁_cont : ∀ k, Continuous (fun w ↦ φ ((u - w) + hseq k • v) • H w) := fun k ↦
    cont_mul_H _ (hφ_cont.comp ((continuous_const.sub continuous_id).add continuous_const))
      (hf₁_supp k)
  have hf₂_cont : Continuous (fun w ↦ φ (u - w) • H w) :=
    cont_mul_H _ (hφ_cont.comp (continuous_const.sub continuous_id)) hf₂_supp
  have h_eq : ∀ k : ℕ,
      (∫ w, (hseq k)⁻¹ • ((φ ((u - w) + hseq k • v) - φ (u - w)) • H w) ∂volume) =
      (∫ w, φ (u - w) • ((hseq k)⁻¹ • (H (w + hseq k • v) - H w)) ∂volume) := fun k ↦ by
    let f₁ : E → F' := fun w ↦ φ ((u - w) + hseq k • v) • H w
    let f₂ : E → F' := fun w ↦ φ (u - w) • H w
    have hf₁_int : Integrable f₁ volume := int_of_supp f₁ (M_φ * M_H)
      (hf₁_cont k).aestronglyMeasurable
      (fun w ↦ by
        by_cases hw : w ∈ Metric.closedBall u (3 * ρ / 2)
        · rw [norm_smul]
          exact mul_le_mul (hM_φ _) (hM_H w (Metric.closedBall_subset_closedBall (by linarith) hw))
            (norm_nonneg _) hM_φ_nn
        · dsimp [f₁]; rw [hf₁_supp k w hw, zero_smul, norm_zero]; positivity)
      (fun w hw ↦ by
        simp [f₁, hf₁_supp k w fun h ↦ hw (Metric.closedBall_subset_closedBall (by linarith) h)])
    have hf₂_int : Integrable f₂ volume := int_of_supp f₂ (M_φ * M_H)
      hf₂_cont.aestronglyMeasurable
      (fun w ↦ by
        by_cases hw : w ∈ Metric.closedBall u (3 * ρ / 2)
        · rw [norm_smul]
          exact mul_le_mul (hM_φ _) (hM_H w (Metric.closedBall_subset_closedBall (by linarith) hw))
            (norm_nonneg _) hM_φ_nn
        · dsimp [f₂]; rw [hf₂_supp w hw, zero_smul, norm_zero]; positivity)
      (fun w hw ↦ by
        simp [f₂, hf₂_supp w fun h ↦ hw (Metric.closedBall_subset_closedBall (by linarith) h)])
    have hf₃_eq : (fun w ↦ f₁ (w + hseq k • v)) = fun w ↦ φ (u - w) • H (w + hseq k • v) := by
      ext w; dsimp only [f₁]; rw [show u - (w + hseq k • v) + hseq k • v = u - w by abel]
    have htrans : (∫ w, φ (u - w) • H (w + hseq k • v) ∂volume) = ∫ w, f₁ w ∂volume := by
      rw [← hf₃_eq]; exact integral_add_right_eq_self f₁ (hseq k • v)
    have hf₃_int : Integrable (fun w ↦ φ (u - w) • H (w + hseq k • v)) volume :=
      hf₃_eq ▸ hf₁_int.comp_add_right (hseq k • v)
    calc (∫ w, (hseq k)⁻¹ • ((φ ((u - w) + hseq k • v) - φ (u - w)) • H w) ∂volume)
        = (hseq k)⁻¹ • ∫ w, (f₁ w - f₂ w) ∂volume := by
            rw [← integral_smul]; congr 1 with w; simp [f₁, f₂, sub_smul]
      _ = (hseq k)⁻¹ • ((∫ w, f₁ w ∂volume) - ∫ w, f₂ w ∂volume) := by
            rw [integral_sub hf₁_int hf₂_int]
      _ = (hseq k)⁻¹ • ((∫ w, φ (u - w) • H (w + hseq k • v) ∂volume) - ∫ w, f₂ w ∂volume) := by
            rw [htrans]
      _ = (hseq k)⁻¹ • ∫ w, (φ (u - w) • H (w + hseq k • v) - f₂ w) ∂volume := by
            rw [integral_sub hf₃_int hf₂_int]
      _ = ∫ w, φ (u - w) • ((hseq k)⁻¹ • (H (w + hseq k • v) - H w)) ∂volume := by
            rw [← integral_smul]
            congr 1 with w
            simp [f₂, smul_sub, smul_comm (hseq k)⁻¹ (φ (u - w))]
  let C_dom : ℝ := max (M_Dφ * ‖v‖ * M_H) (M_φ * ((K : ℝ) * ‖v‖))
  have hC_dom_nn : 0 ≤ C_dom := le_trans (by positivity) (le_max_left _ _)
  let bound : E → ℝ := (Metric.closedBall u (2 * ρ)).indicator (fun _ ↦ C_dom)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (C := C_dom)
      (isCompact_closedBall u (2 * ρ)).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have h_lhs_tendsto : Tendsto
      (fun k ↦ ∫ w, (hseq k)⁻¹ • ((φ ((u - w) + hseq k • v) - φ (u - w)) • H w) ∂volume)
      atTop (𝓝 (∫ w, (Dφ (u - w) v) • H w ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      have heq_f : (fun w ↦ (hseq k)⁻¹ • ((φ ((u - w) + hseq k • v) - φ (u - w)) • H w)) =
          fun w ↦ (hseq k)⁻¹ • ((φ ((u - w) + hseq k • v) • H w) - (φ (u - w) • H w)) := by
        ext w; simp [sub_smul]
      rw [heq_f]
      exact (Continuous.const_smul ((hf₁_cont k).sub hf₂_cont) _).aestronglyMeasurable
    · refine fun k ↦ .of_forall fun w ↦ ?_
      by_cases hw : w ∈ Metric.closedBall u (2 * ρ)
      · dsimp only [bound]
        rw [indicator_of_mem hw]
        have hmv : ‖φ ((u - w) + hseq k • v) - φ (u - w)‖ ≤ M_Dφ * (hseq k * ‖v‖) := by
          have hmv' := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun z _ ↦ (hφ_deriv z).hasFDerivWithinAt) (fun z _ ↦ hM_Dφ z) convex_univ
            (mem_univ (u - w)) (mem_univ ((u - w) + hseq k • v))
          rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hh_pos k).le] at hmv'
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hh_pos k).le),
          norm_smul, Real.norm_eq_abs]
        calc (hseq k)⁻¹ * (|φ ((u - w) + hseq k • v) - φ (u - w)| * ‖H w‖)
            ≤ (hseq k)⁻¹ * ((M_Dφ * (hseq k * ‖v‖)) * M_H) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hmv (hM_H w hw) (norm_nonneg _)
                (mul_nonneg hM_Dφ_nn (mul_nonneg (hh_pos k).le (norm_nonneg _))))
                (inv_nonneg.2 (hh_pos k).le)
          _ = M_Dφ * ‖v‖ * M_H := by field_simp [(hh_pos k).ne']
          _ ≤ C_dom := le_max_left _ _
      · have hw1 : w ∉ Metric.closedBall u (3 * ρ / 2) :=
          fun h ↦ hw (Metric.closedBall_subset_closedBall (by linarith) h)
        simp [bound, hw, hf₁_supp k w hw1, hf₂_supp w hw1]
    · refine .of_forall fun w ↦ ?_
      have hline : HasDerivAt (fun t : ℝ ↦ (u - w) + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (u - w)
      have hφ_deriv' : HasFDerivAt φ (Dφ (u - w)) ((u - w) + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hφ_deriv (u - w)
      have hcomp := hasDerivAt_iff_tendsto_slope.1 (hφ_deriv'.comp_hasDerivAt 0 hline)
      have hht : Tendsto hseq atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hh_lim, .of_forall fun k ↦ (hh_pos k).ne'⟩
      have hslope : Tendsto (fun k ↦ (hseq k)⁻¹ * (φ ((u - w) + hseq k • v) - φ (u - w)))
          atTop (𝓝 (Dφ (u - w) v)) := by
        simpa [Function.comp_def, slope, vsub_eq_sub, sub_zero, zero_smul, add_zero, smul_eq_mul]
          using hcomp.comp hht
      simpa [smul_smul] using hslope.smul tendsto_const_nhds
  have h_rhs_tendsto : Tendsto
      (fun k ↦ ∫ w, φ (u - w) • ((hseq k)⁻¹ • (H (w + hseq k • v) - H w)) ∂volume)
      atTop (𝓝 (∫ w, φ (u - w) • DH w v ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      have heq_f : (fun w ↦ φ (u - w) • ((hseq k)⁻¹ • (H (w + hseq k • v) - H w))) =
          fun w ↦ (hseq k)⁻¹ • ((φ ((u - (w + hseq k • v)) + hseq k • v) •
            H (w + hseq k • v)) - (φ (u - w) • H w)) := by
        ext w
        rw [show (u - (w + hseq k • v)) + hseq k • v = u - w by abel]
        simp [smul_sub, smul_comm (hseq k)⁻¹ (φ (u - w))]
      rw [heq_f]
      exact (Continuous.const_smul (((hf₁_cont k).comp
        (continuous_id.add continuous_const)).sub hf₂_cont) _).aestronglyMeasurable
    · refine fun k ↦ .of_forall fun w ↦ ?_
      by_cases hw : w ∈ Metric.ball u ρ
      · have hw_cb : w ∈ Metric.closedBall u (2 * ρ) :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hw)
        have hwv_cb : w + hseq k • v ∈ Metric.closedBall u (2 * ρ) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          rw [Metric.mem_ball, dist_eq_norm] at hw
          calc ‖w + hseq k • v - u‖ = ‖(w - u) + hseq k • v‖ := by rw [add_sub_right_comm]
            _ ≤ ‖w - u‖ + ‖hseq k • v‖ := norm_add_le _ _
            _ = ‖w - u‖ + hseq k * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (hh_pos k).le]
            _ ≤ ρ + ρ := add_le_add hw.le (by linarith [hh_v k])
            _ = 2 * ρ := by ring
        have hlip_w : ‖H (w + hseq k • v) - H w‖ ≤ (K : ℝ) * (hseq k * ‖v‖) := by
          have h1 := hH_lip.norm_sub_le hwv_cb hw_cb
          rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hh_pos k).le] at h1
        dsimp only [bound]
        rw [indicator_of_mem hw_cb, norm_smul, Real.norm_eq_abs,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hh_pos k).le)]
        calc |φ (u - w)| * ((hseq k)⁻¹ * ‖H (w + hseq k • v) - H w‖)
            ≤ M_φ * ((hseq k)⁻¹ * ((K : ℝ) * (hseq k * ‖v‖))) :=
              mul_le_mul (hM_φ _) (mul_le_mul_of_nonneg_left hlip_w (inv_nonneg.2 (hh_pos k).le))
                (by positivity) hM_φ_nn
          _ = M_φ * ((K : ℝ) * ‖v‖) := by field_simp [(hh_pos k).ne']
          _ ≤ C_dom := le_max_right _ _
      · have hφ0 : φ (u - w) = 0 :=
          (hφ_supp _ (by rwa [Metric.mem_ball, dist_zero_right, norm_sub_rev])).1
        by_cases hw2 : w ∈ Metric.closedBall u (2 * ρ)
        · simp [bound, hw2, hφ0, hC_dom_nn]
        · simp [bound, hw2, hφ0]
    · filter_upwards [hDH_ae] with w hDHw
      by_cases hw : w ∈ Metric.ball u ρ
      · have hline : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
        have hDHw' : HasFDerivAt H (DH w) (w + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using hDHw hw
        have hcomp := hasDerivAt_iff_tendsto_slope.1 (hDHw'.comp_hasDerivAt 0 hline)
        have hht : Tendsto hseq atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.2 ⟨hh_lim, .of_forall fun k ↦ (hh_pos k).ne'⟩
        have hslope : Tendsto (fun k ↦ (hseq k)⁻¹ • (H (w + hseq k • v) - H w))
            atTop (𝓝 (DH w v)) := by
          simpa [Function.comp_def, slope, vsub_eq_sub, sub_zero, zero_smul, add_zero] using
            hcomp.comp hht
        exact tendsto_const_nhds.smul hslope
      · have hφ0 : φ (u - w) = 0 :=
          (hφ_supp _ (by rwa [Metric.mem_ball, dist_zero_right, norm_sub_rev])).1
        simp [hφ0]
  exact tendsto_nhds_unique h_lhs_tendsto (h_rhs_tendsto.congr' (.of_forall fun k ↦ (h_eq k).symm))

/-- Vector-valued Norkin–Clarke inclusion: in Euclidean spaces, `clarkeJacobian Fmap x ⊆
mapConvClosure Ψ x` for every $\Psi$-semismooth map on an open domain `Ω`. -/
theorem clarkeJacobian_subset_mapConvClosure_of_isPsiSemismoothOn {n : ℕ}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Fmap : EuclideanSpace ℝ (Fin n) → F'}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] F')}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    clarkeJacobian Fmap x ⊆ mapConvClosure Ψ x := by
  rw [clarkeJacobian_def]
  refine convexHull_min (fun M hM ↦ ?_) (convex_mapConvClosure Ψ x)
  by_contra hM_not
  have hcomp_x : IsCompact (mapConvClosure Ψ x) := isCompact_mapConvClosure (hF x hx).2.2.1
  obtain ⟨Λ, α, hΛ_lt, hΛ_gt⟩ :=
    geometric_hahn_banach_closed_point (convex_mapConvClosure Ψ x) hcomp_x.isClosed hM_not
  have hne_x : (mapConvClosure Ψ x).Nonempty :=
    (mem_of_mem_nhds (hF x hx).2.1).mono (subset_mapConvClosure Ψ x)
  rcases (hcomp_x.image Λ.continuous).sSup_mem (hne_x.image Λ) with ⟨C₀, hC₀, hβ⟩
  set γ : ℝ := (Λ C₀ + α) / 2
  have hC₀_lt : Λ C₀ < α := hΛ_lt C₀ hC₀
  have hβ_lt_γ : Λ C₀ < γ := by dsimp [γ]; linarith
  have hγ_lt_α : γ < α := by dsimp [γ]; linarith
  have hsub_γ : mapConvClosure Ψ x ⊆ Λ ⁻¹' Set.Iio γ := fun C hC ↦
    (le_csSup (hcomp_x.image Λ.continuous).bddAbove ⟨C, hC, rfl⟩).trans_lt (hβ.symm ▸ hβ_lt_γ)
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hΩ.mem_nhds hx)
    (usc_mapConvClosure (hF x hx).2.2.1 (isOpen_Iio.preimage Λ.continuous) hsub_γ))
  let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ max (1 - ‖w‖ ^ 2) 0 ^ 2
  let Dφ₀ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun w ↦ (-2 * max (1 - ‖w‖ ^ 2) 0) • (2 • innerSL ℝ w)
  have hφ₀_deriv : ∀ w : EuclideanSpace ℝ (Fin n), HasFDerivAt φ₀ (Dφ₀ w) w := fun w ↦ by
    have hcomp := (hasDerivAt_bump_scalar (‖w‖ ^ 2)).comp_hasFDerivAt w
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    have hD : Dφ₀ w = (-2 * max (1 - ‖w‖ ^ 2) 0) • (2 • innerSL ℝ w) := rfl
    exact hD ▸ hcomp
  have hDφ₀_cont : Continuous Dφ₀ :=
    (continuous_const.mul
      ((continuous_const.sub (continuous_norm.pow 2)).max continuous_const)).smul
      (continuous_const.smul (innerSL ℝ).continuous)
  have hφ₀_cont : Continuous φ₀ := continuous_iff_continuousAt.2 fun w ↦ (hφ₀_deriv w).continuousAt
  have hφ₀_supp : ∀ w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      φ₀ w = 0 ∧ Dφ₀ w = 0 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
    have hsq : 1 ≤ ‖w‖ ^ 2 := one_le_pow₀ hw
    have hmax : max (1 - ‖w‖ ^ 2) 0 = 0 := max_eq_right (sub_nonpos.2 hsq)
    simp [φ₀, Dφ₀, hmax]
  have hφ₀_int : Integrable φ₀ volume := by
    have h_ball_fin :
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top.ne
    refine ((integrableOn_const (C := (1 : ℝ)) h_ball_fin).integrable_indicator
      measurableSet_closedBall).mono hφ₀_cont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
    · rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [norm_indicator_eq_indicator_norm, indicator_of_mem (Metric.mem_closedBall.2 (by
        rwa [dist_zero_right])), Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one ‖w‖).2
        ((abs_norm w).symm ▸ hw))
      rw [max_eq_left h1]
      nlinarith [norm_nonneg w]
    · have hw' : w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        fun h ↦ hw (Metric.ball_subset_closedBall h)
      rw [(hφ₀_supp w hw').1, norm_zero, norm_indicator_eq_indicator_norm, indicator_of_notMem hw]
  set c₀ : ℝ := ∫ w : EuclideanSpace ℝ (Fin n), φ₀ w ∂volume
  have hc₀_pos : 0 < c₀ := integral_pos_of_integrable_nonneg_ne_zero
    hφ₀_cont hφ₀_int (fun _ ↦ sq_nonneg _) (by norm_num [φ₀] : φ₀ 0 ≠ 0)
  set I₀ : ℝ := ∫ w : EuclideanSpace ℝ (Fin n), ‖Dφ₀ w‖ ∂volume
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ norm_nonneg _
  let φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun ρ w ↦ (ρ ^ n * c₀)⁻¹ * φ₀ (ρ⁻¹ • w)
  let Dφ : ℝ → EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun ρ w ↦ ((ρ ^ n * c₀)⁻¹ * ρ⁻¹) • Dφ₀ (ρ⁻¹ • w)
  have hφ_deriv : ∀ ρ > 0, ∀ w, HasFDerivAt (φ ρ) (Dφ ρ w) w := fun ρ _ w ↦ by
    have hcomp := ((hφ₀_deriv (ρ⁻¹ • w)).comp w
      ((hasFDerivAt_id w).const_smul ρ⁻¹)).const_mul (ρ ^ n * c₀)⁻¹
    have hD_eq : Dφ ρ w = (ρ ^ n * c₀)⁻¹ • Dφ₀ (ρ⁻¹ • w) ∘SL
        (ρ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
      ext v
      simp only [Dφ, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      ring
    exact hD_eq ▸ hcomp
  have hφ_supp : ∀ ρ > 0, ∀ w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      φ ρ w = 0 ∧ Dφ ρ w = 0 :=
    fun ρ hρ w hw ↦ by
      have hw1 : ρ⁻¹ • w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
          not_lt, inv_mul_eq_div, le_div_iff₀ hρ, one_mul]
        exact hw
      simp [φ, Dφ, (hφ₀_supp _ hw1).1, (hφ₀_supp _ hw1).2]
  have hc₀_eq : (∫ x : EuclideanSpace ℝ (Fin n), φ₀ x ∂volume) = c₀ := rfl
  have hI₀_eq : (∫ x : EuclideanSpace ℝ (Fin n), ‖Dφ₀ x‖ ∂volume) = I₀ := rfl
  have hφ_int : ∀ ρ > 0, ∫ w : EuclideanSpace ℝ (Fin n), φ ρ w ∂volume = 1 := fun ρ hρ ↦ by
    simp only [φ, integral_const_mul]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume φ₀ hρ.le, finrank_euclideanSpace_fin,
      smul_eq_mul, hc₀_eq]
    field_simp [hρ.ne', hc₀_pos.ne']
  have hDφ_int : ∀ ρ > 0, ∫ w : EuclideanSpace ℝ (Fin n), ‖Dφ ρ w‖ ∂volume =
      ρ⁻¹ * (c₀⁻¹ * I₀) := fun ρ hρ ↦ by
    have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖Dφ ρ w‖) =
        fun w ↦ ((ρ ^ n * c₀)⁻¹ * ρ⁻¹) * ‖Dφ₀ (ρ⁻¹ • w)‖ := by
      ext w; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [heq, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg volume (fun z ↦ ‖Dφ₀ z‖) hρ.le,
      finrank_euclideanSpace_fin, smul_eq_mul, hI₀_eq]
    field_simp [hρ.ne', hc₀_pos.ne']
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ξ : Fin n → (F' →L[ℝ] ℝ) := fun i ↦
    Λ.comp (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) F' (innerSL ℝ (b i)))
  have hΛ_decomp : ∀ N : EuclideanSpace ℝ (Fin n) →L[ℝ] F',
      Λ N = ∑ i : Fin n, ξ i (N (b i)) := fun N ↦ by
    have hN_eq : N = ∑ i : Fin n, (innerSL ℝ (b i)).smulRight (N (b i)) := by
      ext w
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
      change N w = ∑ i : Fin n, inner ℝ (b i) w • N (b i)
      simp_rw [← map_smul]
      rw [← map_sum, b.sum_repr' w]
    conv_lhs => rw [hN_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ξ]
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨A_sel, hA_meas, hA_mem, hae_eq⟩ := ae_fderiv_eq_measurable_of_isPsiSemismoothOn hΩ hF
  have hae_mem : ∀ᵐ y ∂(volume : Measure E),
      y ∈ Ω → DifferentiableAt ℝ Fmap y ∧ fderiv ℝ Fmap y ∈ mapConvClosure Ψ y := by
    filter_upwards [hae_eq] with y hy hyΩ
    exact ⟨(hy hyΩ).1, (hy hyΩ).2 ▸ hA_mem y hyΩ⟩
  have hloc := locallyLipschitzOn_of_isPsiSemismoothOn hΩ hF
  have h_le_γ : ∀ u ∈ Metric.ball x (R / 2), DifferentiableAt ℝ Fmap u →
      Λ (fderiv ℝ Fmap u) ≤ γ := fun u hu hu_diff ↦ by
    have huΩ : u ∈ Ω := (hR_sub (Metric.ball_subset_ball (by linarith) hu)).1
    obtain ⟨K, U_lip, hU_lip, hlip⟩ := hloc huΩ
    obtain ⟨r_lip, hr_lip, hr_lip_sub⟩ := Metric.mem_nhds_iff.1 (hΩ.nhdsWithin_eq huΩ ▸ hU_lip)
    have hF_cont : ContinuousOn Fmap Ω :=
      fun z hz ↦ (continuousAt_of_isPsiSemismoothAt hΩ (hF z hz)).continuousWithinAt
    have h_rho : ∀ ρ > 0, ρ < min (R / 4) (r_lip / 2) →
        ∃ L_ρ : E →L[ℝ] F',
          Λ L_ρ ≤ γ ∧
          (∀ v : E, L_ρ v = ∫ w, (Dφ ρ (u - w) v) • Fmap w ∂volume) ∧
          (∀ v : E, L_ρ v = ∫ w, φ ρ (u - w) • fderiv ℝ Fmap w v ∂volume) := by
      intro ρ hρ hρ_lt
      have hρ_R4 : ρ < R / 4 := hρ_lt.trans_le (min_le_left _ _)
      have hρ_rlip : ρ < r_lip / 2 := hρ_lt.trans_le (min_le_right _ _)
      have hcb_ball : Metric.closedBall u (2 * ρ) ⊆ Metric.ball x R := fun w hw ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        rw [Metric.mem_ball, dist_eq_norm] at hu
        calc ‖w - x‖ = ‖(w - u) + (u - x)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖w - u‖ + ‖u - x‖ := norm_add_le _ _
          _ < 2 * ρ + R / 2 := add_lt_add_of_le_of_lt hw hu
          _ < R := by linarith
      have hcb_Ω : Metric.closedBall u (2 * ρ) ⊆ Ω := fun w hw ↦ (hR_sub (hcb_ball hw)).1
      have hcb_lip : LipschitzOnWith K Fmap (Metric.closedBall u (2 * ρ)) :=
        hlip.mono fun w hw ↦ hr_lip_sub (Metric.mem_ball.2 (by
          have hw' : ‖w - u‖ ≤ 2 * ρ := Metric.mem_closedBall.1 hw
          rw [dist_eq_norm]; linarith))
      have hDφ_cont : Continuous (Dφ ρ) :=
        Continuous.const_smul (hDφ₀_cont.comp (continuous_id.const_smul ρ⁻¹))
          ((ρ ^ n * c₀)⁻¹ * ρ⁻¹)
      have hφ_cont : Continuous (φ ρ) :=
        Continuous.const_mul (hφ₀_cont.comp (continuous_id.const_smul ρ⁻¹))
          (ρ ^ n * c₀)⁻¹
      let L_ρ : E →L[ℝ] F' :=
        ∫ w in Metric.closedBall u (2 * ρ), (Dφ ρ (u - w)).smulRight (Fmap w) ∂volume
      have hL_eq : L_ρ = ∫ w, (Dφ ρ (u - w)).smulRight (Fmap w) ∂volume := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
        have hnot : u - w ∉ Metric.ball (0 : E) ρ := fun h ↦ hw (Metric.mem_closedBall.2 (by
          rw [dist_comm, dist_eq_norm]
          rw [Metric.mem_ball, dist_zero_right] at h
          linarith))
        simp [(hφ_supp ρ hρ _ hnot).2]
      have h_int_op : Integrable (fun w ↦ (Dφ ρ (u - w)).smulRight (Fmap w)) volume := by
        obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall u (2 * ρ)).exists_bound_of_continuousOn
          (hF_cont.mono hcb_Ω)
        obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
          hDφ_cont.continuousOn
        have hcont_op : Continuous (fun w ↦ (Dφ ρ (u - w)).smulRight (Fmap w)) := by
          rw [continuous_iff_continuousAt]; intro w
          by_cases hw : ‖w - u‖ < 2 * ρ
          · exact (ContinuousLinearMap.smulRightL ℝ E F').continuous₂.continuousAt.comp
              ((hDφ_cont.continuousAt.comp (continuousAt_const.sub continuousAt_id)).prodMk
                ((hF_cont.mono hcb_Ω).continuousAt
                  (Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.2 hw))))
          · have hev : (fun w' ↦ (Dφ ρ (u - w')).smulRight (Fmap w')) =ᶠ[𝓝 w] 0 := by
              filter_upwards [Metric.ball_mem_nhds w (by linarith : 0 < ‖w - u‖ - ρ)] with w' hw'
              have hnot : u - w' ∉ Metric.ball (0 : E) ρ := by
                rw [Metric.mem_ball, dist_zero_right, norm_sub_rev, not_lt]
                have := dist_triangle w w' u
                rw [Metric.mem_ball, dist_comm w' w, dist_eq_norm] at hw'
                rw [dist_eq_norm w u, dist_eq_norm w w', dist_eq_norm w' u] at this; linarith
              simp [(hφ_supp ρ hρ _ hnot).2]
            exact continuousAt_const.congr hev.symm
        refine ((integrableOn_const (C := max M₁ 0 * max M₀ 0)
          (isCompact_closedBall u (2 * ρ)).measure_lt_top.ne).integrable_indicator
          measurableSet_closedBall).mono hcont_op.aestronglyMeasurable (.of_forall fun w ↦ ?_)
        by_cases hw : w ∈ Metric.closedBall u (2 * ρ)
        · rw [norm_indicator_eq_indicator_norm, indicator_of_mem hw, Real.norm_of_nonneg
            (mul_nonneg (le_max_right _ _) (le_max_right _ _))]
          have h1 : ‖Dφ ρ (u - w)‖ ≤ max M₁ 0 := by
            by_cases huw : u - w ∈ Metric.ball (0 : E) ρ
            · exact (hM₁ _ (Metric.ball_subset_closedBall huw)).trans (le_max_left _ _)
            · rw [(hφ_supp ρ hρ _ huw).2, norm_zero]; exact le_max_right _ _
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul h1 ((hM₀ w hw).trans (le_max_left _ _)) (norm_nonneg _)
            (le_max_right _ _)
        · have hnot : u - w ∉ Metric.ball (0 : E) ρ := fun h ↦ hw (Metric.mem_closedBall.2 (by
            rw [dist_comm, dist_eq_norm]
            rw [Metric.mem_ball, dist_zero_right] at h
            linarith))
          simp [(hφ_supp ρ hρ _ hnot).2, hw]
      have hL_apply : ∀ v : E, L_ρ v = ∫ w, (Dφ ρ (u - w) v) • Fmap w ∂volume := fun v ↦ by
        rw [hL_eq, ContinuousLinearMap.integral_apply h_int_op v]; rfl
      have hDH_ae : ∀ᵐ w ∂(volume : Measure E),
          w ∈ Metric.ball u ρ → HasFDerivAt Fmap (fderiv ℝ Fmap w) w := by
        filter_upwards [hae_mem] with w hw hwb
        exact (hw (hcb_Ω (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hwb)))).1.hasFDerivAt
      have h_ibp : ∀ v : E, L_ρ v = ∫ w, φ ρ (u - w) • fderiv ℝ Fmap w v ∂volume := fun v ↦ by
        rw [hL_apply v]
        exact ibp_mollifier_identity hρ (hφ_deriv ρ hρ) (hφ_supp ρ hρ) hDφ_cont
          (hF_cont.mono hcb_Ω) hcb_lip hDH_ae
      have hL_le : Λ L_ρ ≤ γ := by
        classical
        obtain ⟨M₀_φ, hM₀_φ⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
          hφ_cont.continuousOn
        let M_φ : ℝ := max M₀_φ 0
        have hM_φ : ∀ z, ‖φ ρ z‖ ≤ M_φ := fun z ↦ by
          by_cases hz : z ∈ Metric.ball (0 : E) ρ
          · exact (hM₀_φ z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
          · rw [(hφ_supp ρ hρ z hz).1, norm_zero]; exact le_max_right _ _
        have hbd_ex : ∀ z ∈ Metric.closedBall u (2 * ρ),
            ∃ U ∈ 𝓝 z, ∃ M : ℝ, ∀ w ∈ U, ∀ B ∈ mapConvClosure Ψ w, ‖B‖ ≤ M := fun z hz ↦
          isLocallyBoundedMapAt_mapConvClosure (hF z (hcb_Ω hz)).2.2.1
        choose Uf hUf Mf hMf using hbd_ex
        obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_closedBall u (2 * ρ)).elim_nhds_subcover
          (fun z ↦ if hz : z ∈ Metric.closedBall u (2 * ρ) then Uf z hz else ∅)
          fun z hz ↦ by simp only [hz, ↓reduceDIte]; exact hUf z hz
        let M_Ann : ℝ≥0 := t.attach.sup fun p ↦ ⟨max (Mf p.1 (ht_sub p.1 p.2)) 0, le_max_right _ _⟩
        let M_A : ℝ := (M_Ann : ℝ)
        have hM_A_nn : 0 ≤ M_A := M_Ann.coe_nonneg
        have hM_A : ∀ w ∈ Metric.closedBall u (2 * ρ), ‖A_sel w‖ ≤ M_A := fun w hw ↦ by
          obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (ht_cov hw)
          have hz : z ∈ Metric.closedBall u (2 * ρ) := ht_sub z hzt
          simp only [hz, ↓reduceDIte] at hwz
          exact (hMf z hz w hwz (A_sel w) (hA_mem w (hcb_Ω hw))).trans
            ((le_max_left _ _).trans (NNReal.coe_le_coe.2 (Finset.le_sup
              (f := fun p : t ↦ ⟨max (Mf p.1 (ht_sub p.1 p.2)) 0, le_max_right _ _⟩)
              (Finset.mem_attach t ⟨z, hzt⟩))))
        have h_int_v : ∀ v : E,
            Integrable (fun w ↦ φ ρ (u - w) • fderiv ℝ Fmap w v) volume := fun v ↦ by
          let g_v : E → F' := fun w ↦ φ ρ (u - w) • A_sel w v
          have hg_meas : AEStronglyMeasurable g_v volume :=
            (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
              ((ContinuousLinearMap.apply ℝ F' v).continuous.aestronglyMeasurable.comp_measurable
                hA_meas)
          have hg_int : Integrable g_v volume := by
            refine ((integrableOn_const (C := M_φ * (M_A * ‖v‖))
              (isCompact_closedBall u (2 * ρ)).measure_lt_top.ne).integrable_indicator
              measurableSet_closedBall).mono hg_meas (.of_forall fun w ↦ ?_)
            by_cases hw : w ∈ Metric.closedBall u (2 * ρ)
            · rw [norm_indicator_eq_indicator_norm, indicator_of_mem hw, Real.norm_of_nonneg
                (mul_nonneg (le_max_right _ _) (mul_nonneg hM_A_nn (norm_nonneg _))), norm_smul]
              exact mul_le_mul (hM_φ _)
                (((A_sel w).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hM_A w hw)
                  (norm_nonneg v)))
                (norm_nonneg _) (le_max_right _ _)
            · have hnot : u - w ∉ Metric.ball (0 : E) ρ := fun h ↦ hw (Metric.mem_closedBall.2 (by
                rw [dist_comm, dist_eq_norm]
                rw [Metric.mem_ball, dist_zero_right] at h
                linarith))
              simp [g_v, (hφ_supp ρ hρ _ hnot).1, hw]
          refine hg_int.congr ?_
          filter_upwards [hae_eq] with w hw
          by_cases hwb : w ∈ Metric.ball u ρ
          · rw [(hw (hcb_Ω (Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by linarith) hwb)))).2]
          · have hnot : u - w ∉ Metric.ball (0 : E) ρ := fun h ↦ hwb (by
              rw [Metric.mem_ball, dist_comm w u, dist_eq_norm]
              simpa [Metric.mem_ball, dist_zero_right] using h)
            simp [g_v, (hφ_supp ρ hρ _ hnot).1]
        have hsum_int : ∀ i : Fin n,
            Integrable (fun w ↦ φ ρ (u - w) * ξ i (fderiv ℝ Fmap w (b i))) volume := fun i ↦ by
          have h1 := (ξ i).integrable_comp (h_int_v (b i))
          simpa only [Function.comp_def, ContinuousLinearMap.map_smul, smul_eq_mul] using h1
        have hsum_int_and_eq : ∀ s : Finset (Fin n),
            Integrable (fun w ↦ ∑ i ∈ s, φ ρ (u - w) * ξ i (fderiv ℝ Fmap w (b i))) volume ∧
            (∑ i ∈ s, ∫ w, φ ρ (u - w) * ξ i (fderiv ℝ Fmap w (b i)) ∂volume) =
              ∫ w, ∑ i ∈ s, φ ρ (u - w) * ξ i (fderiv ℝ Fmap w (b i)) ∂volume := by
          refine Finset.induction ?_ ?_
          · simp
          · intro i s his ⟨hs_int, hs_eq⟩
            refine ⟨((hsum_int i).add hs_int).congr (.of_forall fun w ↦ by
              simp only [Pi.add_apply, Finset.sum_insert his]), ?_⟩
            rw [Finset.sum_insert his, hs_eq, ← integral_add (hsum_int i) hs_int]
            congr 1 with w; rw [Finset.sum_insert his]
        have hΛ_eq : Λ L_ρ = ∫ w, φ ρ (u - w) * Λ (fderiv ℝ Fmap w) ∂volume := by
          rw [hΛ_decomp L_ρ]
          simp_rw [h_ibp]
          have hξ_eq : ∀ i : Fin n,
              ξ i (∫ w, φ ρ (u - w) • fderiv ℝ Fmap w (b i) ∂volume) =
              ∫ w, φ ρ (u - w) * ξ i (fderiv ℝ Fmap w (b i)) ∂volume := fun i ↦ by
            rw [← (ξ i).integral_comp_comm (h_int_v (b i))]
            congr 1 with w; rw [(ξ i).map_smul, smul_eq_mul]
          simp_rw [hξ_eq]
          rw [(hsum_int_and_eq Finset.univ).2]
          congr 1 with w
          rw [← Finset.mul_sum, ← hΛ_decomp (fderiv ℝ Fmap w)]
        have hφ_int_u : Integrable (fun w ↦ φ ρ (u - w)) volume := by
          have hint0 : Integrable (φ ρ) volume := by
            refine ((integrableOn_const (C := M_φ)
              (isCompact_closedBall (0 : E) ρ).measure_lt_top.ne).integrable_indicator
              measurableSet_closedBall).mono hφ_cont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
            by_cases hz : z ∈ Metric.closedBall (0 : E) ρ
            · rw [norm_indicator_eq_indicator_norm, indicator_of_mem hz,
                Real.norm_of_nonneg (le_max_right _ _)]
              exact hM_φ z
            · have hz' : z ∉ Metric.ball (0 : E) ρ := fun h ↦ hz (Metric.ball_subset_closedBall h)
              simp [(hφ_supp ρ hρ z hz').1, hz]
          exact hint0.comp_sub_left u
        have h_ae_le : ∀ᵐ w ∂(volume : Measure E),
            φ ρ (u - w) * Λ (fderiv ℝ Fmap w) ≤ φ ρ (u - w) * γ := by
          filter_upwards [hae_mem] with w hw
          by_cases hwb : w ∈ Metric.ball u ρ
          · have hφ_nn : 0 ≤ φ ρ (u - w) := by
              dsimp [φ]; positivity
            have hwb_R : w ∈ Metric.ball x R := hcb_ball (Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by linarith) hwb))
            have hlt : Λ (fderiv ℝ Fmap w) < γ :=
              (hR_sub hwb_R).2 (hw (hR_sub hwb_R).1).2
            exact mul_le_mul_of_nonneg_left hlt.le hφ_nn
          · have hnot : u - w ∉ Metric.ball (0 : E) ρ := fun h ↦ hwb (by
              rw [Metric.mem_ball, dist_comm w u, dist_eq_norm]
              simpa [Metric.mem_ball, dist_zero_right] using h)
            simp [(hφ_supp ρ hρ _ hnot).1]
        rw [hΛ_eq]
        calc ∫ w, φ ρ (u - w) * Λ (fderiv ℝ Fmap w) ∂volume
            ≤ ∫ w, φ ρ (u - w) * γ ∂volume :=
              integral_mono_ae ((hsum_int_and_eq Finset.univ).1.congr
                (.of_forall fun w ↦ by dsimp only; rw [← Finset.mul_sum, ← hΛ_decomp]))
                (hφ_int_u.mul_const γ) h_ae_le
          _ = (∫ w, φ ρ (u - w) ∂volume) * γ := integral_mul_const γ _
          _ = γ := by rw [integral_sub_left_eq_self (φ ρ) volume u, hφ_int ρ hρ, one_mul]
      exact ⟨L_ρ, hL_le, hL_apply, h_ibp⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set η : ℝ := ε / (‖Λ‖ * (c₀⁻¹ * I₀) + 1)
    have hη : 0 < η := by positivity
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.1 (hu_diff.hasFDerivAt.isLittleO.bound hη)
    set m₀ : ℝ := min (min (R / 4) (r_lip / 2)) δ
    have hm₀ : 0 < m₀ := lt_min (lt_min (by positivity) (half_pos hr_lip)) hδ
    set ρ : ℝ := (1 / 2) * m₀
    have hρ : 0 < ρ := by positivity
    have hρ_lt1 : ρ < min (R / 4) (r_lip / 2) := calc
      ρ = m₀ / 2 := by dsimp [ρ]; ring
      _ < m₀ := half_lt_self hm₀
      _ ≤ min (R / 4) (r_lip / 2) := min_le_left _ _
    have hρ_lt2 : ρ < δ := calc
      ρ = m₀ / 2 := by dsimp [ρ]; ring
      _ < m₀ := half_lt_self hm₀
      _ ≤ δ := min_le_right _ _
    obtain ⟨L_ρ, hL_le, hL_apply, _⟩ := h_rho ρ hρ hρ_lt1
    have h_op_le : ‖fderiv ℝ Fmap u - L_ρ‖ ≤ c₀⁻¹ * I₀ * η := by
      rw [norm_sub_rev]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      let H_aff : E → F' := fun w ↦ Fmap u + fderiv ℝ Fmap u (w - u)
      have hH_deriv : ∀ w, HasFDerivAt H_aff (fderiv ℝ Fmap u) w := fun w ↦ by
        simpa [H_aff] using ((fderiv ℝ Fmap u).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub_const u)).const_add (Fmap u)
      have hH_lip : LipschitzOnWith ‖fderiv ℝ Fmap u‖₊ H_aff (Metric.closedBall u (2 * ρ)) := by
        rw [lipschitzOnWith_iff_norm_sub_le]; intro w₁ _ w₂ _
        simp only [H_aff, add_sub_add_left_eq_sub, ← map_sub, show w₁ - u - (w₂ - u) = w₁ - w₂
          by abel]
        exact (fderiv ℝ Fmap u).le_opNorm _
      have hDφ_cont : Continuous (Dφ ρ) :=
        Continuous.const_smul (hDφ₀_cont.comp (continuous_id.const_smul ρ⁻¹))
          ((ρ ^ n * c₀)⁻¹ * ρ⁻¹)
      have h_aff_ibp : ∫ w, (Dφ ρ (u - w) v) • H_aff w ∂volume = fderiv ℝ Fmap u v := by
        rw [ibp_mollifier_identity hρ (hφ_deriv ρ hρ) (hφ_supp ρ hρ) hDφ_cont
          (Continuous.continuousOn (continuous_iff_continuousAt.2 fun w ↦
            (hH_deriv w).continuousAt)) hH_lip (.of_forall fun w _ ↦ hH_deriv w)]
        rw [integral_smul_const, integral_sub_left_eq_self (φ ρ) volume u, hφ_int ρ hρ, one_smul]
      have hcb_ball : Metric.closedBall u (2 * ρ) ⊆ Metric.ball x R := fun w hw ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        rw [Metric.mem_ball, dist_eq_norm] at hu
        have hρ4 : ρ < R / 4 := hρ_lt1.trans_le (min_le_left _ _)
        calc ‖w - x‖ = ‖(w - u) + (u - x)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖w - u‖ + ‖u - x‖ := norm_add_le _ _
          _ < 2 * ρ + R / 2 := add_lt_add_of_le_of_lt hw hu
          _ < R := by linarith
      have hcb_Ω : Metric.closedBall u (2 * ρ) ⊆ Ω := fun w hw ↦ (hR_sub (hcb_ball hw)).1
      have h_int_sub1 : Integrable (fun w ↦ (Dφ ρ (u - w) v) • Fmap w) volume :=
        integrable_mollifier_grad_smul hρ hDφ_cont (fun w hw ↦ (hφ_supp ρ hρ w hw).2)
          (hF_cont.mono hcb_Ω)
      have h_int_sub2 : Integrable (fun w ↦ (Dφ ρ (u - w) v) • H_aff w) volume :=
        integrable_mollifier_grad_smul hρ hDφ_cont (fun w hw ↦ (hφ_supp ρ hρ w hw).2)
          (Continuous.continuousOn (continuous_iff_continuousAt.2 fun w ↦
            (hH_deriv w).continuousAt))
      have h_diff_eq : L_ρ v - fderiv ℝ Fmap u v =
          ∫ w, (Dφ ρ (u - w) v) • (Fmap w - H_aff w) ∂volume := by
        rw [hL_apply v, ← h_aff_ibp, ← integral_sub h_int_sub1 h_int_sub2]
        congr 1 with w; simp [smul_sub]
      have hDφ_int_norm : Integrable (fun w ↦ ‖Dφ ρ (u - w)‖) volume := by
        obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
          hDφ_cont.continuousOn
        refine ((integrableOn_const (C := max M₁ 0)
          (isCompact_closedBall (0 : E) ρ).measure_lt_top.ne).integrable_indicator
          measurableSet_closedBall).mono hDφ_cont.norm.aestronglyMeasurable
          (.of_forall fun z ↦ ?_) |>.comp_sub_left u
        by_cases hz : z ∈ Metric.closedBall (0 : E) ρ
        · rw [norm_indicator_eq_indicator_norm, indicator_of_mem hz,
            Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (norm_nonneg _)]
          exact (hM₁ z hz).trans (le_max_left _ _)
        · have hz' : z ∉ Metric.ball (0 : E) ρ := fun h ↦ hz (Metric.ball_subset_closedBall h)
          simp [(hφ_supp ρ hρ z hz').2, hz]
      rw [sub_apply, h_diff_eq]
      calc ‖∫ w, (Dφ ρ (u - w) v) • (Fmap w - H_aff w) ∂volume‖
          ≤ ∫ w, ‖(Dφ ρ (u - w) v) • (Fmap w - H_aff w)‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w, ‖Dφ ρ (u - w)‖ * (η * ρ * ‖v‖) ∂volume := by
            refine integral_mono ((h_int_sub1.sub h_int_sub2).congr
              (.of_forall fun w ↦ (smul_sub _ _ _).symm)).norm
              (hDφ_int_norm.mul_const _) fun w ↦ ?_
            by_cases hwb : w ∈ Metric.ball u ρ
            · have hwb_δ : w ∈ Metric.ball u δ := Metric.ball_subset_ball hρ_lt2.le hwb
              have hrem_w : ‖Fmap w - H_aff w‖ ≤ η * ‖w - u‖ := by
                dsimp only [H_aff]; rw [← sub_sub]; exact hδ_ball hwb_δ
              have hrem_ρ : ‖Fmap w - H_aff w‖ ≤ η * ρ :=
                hrem_w.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hwb).le hη.le)
              rw [norm_smul, Real.norm_eq_abs]
              calc |Dφ ρ (u - w) v| * ‖Fmap w - H_aff w‖
                  ≤ (‖Dφ ρ (u - w)‖ * ‖v‖) * (η * ρ) :=
                    mul_le_mul ((Dφ ρ (u - w)).le_opNorm v) hrem_ρ (norm_nonneg _)
                      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                _ = ‖Dφ ρ (u - w)‖ * (η * ρ * ‖v‖) := by ring
            · have hnot : u - w ∉ Metric.ball (0 : E) ρ := fun h ↦ hwb (by
                rw [Metric.mem_ball, dist_comm w u, dist_eq_norm]
                simpa [Metric.mem_ball, dist_zero_right] using h)
              simp [(hφ_supp ρ hρ _ hnot).2]
        _ = (∫ w, ‖Dφ ρ (u - w)‖ ∂volume) * (η * ρ * ‖v‖) := integral_mul_const _ _
        _ = (ρ⁻¹ * (c₀⁻¹ * I₀)) * (η * ρ * ‖v‖) := by
            rw [integral_sub_left_eq_self (fun z ↦ ‖Dφ ρ z‖) volume u, hDφ_int ρ hρ]
        _ = (c₀⁻¹ * I₀ * η) * ‖v‖ := by field_simp [hρ.ne']
    calc Λ (fderiv ℝ Fmap u) = Λ L_ρ + Λ (fderiv ℝ Fmap u - L_ρ) := by
            rw [← map_add, add_sub_cancel]
      _ ≤ γ + ‖Λ‖ * ‖fderiv ℝ Fmap u - L_ρ‖ :=
            add_le_add hL_le ((Real.le_norm_self _).trans (Λ.le_opNorm _))
      _ ≤ γ + ‖Λ‖ * (c₀⁻¹ * I₀ * η) := by gcongr
      _ ≤ γ + ε := by
            refine add_le_add le_rfl ?_
            dsimp [η]
            rw [show ‖Λ‖ * (c₀⁻¹ * I₀ * (ε / (‖Λ‖ * (c₀⁻¹ * I₀) + 1))) =
                ε * ((‖Λ‖ * (c₀⁻¹ * I₀)) / (‖Λ‖ * (c₀⁻¹ * I₀) + 1)) by ring]
            exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨u, hux, hud, huf⟩ := mem_bouligandJacobian_iff.1 hM
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hux.eventually (Metric.ball_mem_nhds x (half_pos hR)))
  have hlim_le : Λ M ≤ γ := le_of_tendsto ((Λ.continuous.tendsto M).comp huf)
    (eventually_atTop.2 ⟨K₀, fun k hk ↦ h_le_γ (u k) (hK₀ k hk) (hud k)⟩)
  dsimp [γ] at hlim_le
  linarith

/-- Scalar specialization of the Norkin–Clarke inclusion:
`clarkeSubdiff f x ⊆ mapConvClosure Ψ x`. -/
theorem clarkeSubdiff_subset_mapConvClosure_of_isPsiSemismoothOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn f Ψ Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    clarkeSubdiff f x ⊆ mapConvClosure Ψ x := by
  obtain ⟨K, U, hU, hlip⟩ := locallyLipschitzOn_of_isPsiSemismoothOn hΩ hF hx
  rw [← clarkeJacobian_eq_clarkeSubdiff
    ⟨K, isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hΩ.nhdsWithin_eq hx ▸ hU, hlip⟩⟩]
  exact clarkeJacobian_subset_mapConvClosure_of_isPsiSemismoothOn hΩ hF hx

/-- Pointwise strict Fréchet differentiability when `mapConvClosure Ψ x = {A}` on an open set
`Ω`. -/
theorem strictDiff_of_mapConvClosure_eq_singleton {n : ℕ}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Fmap : EuclideanSpace ℝ (Fin n) → F'}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] F')}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] F'} (hΨ : mapConvClosure Ψ x = {A}) :
    clarkeJacobian Fmap x = {A} ∧ bouligandJacobian Fmap x = {A} ∧
      HasStrictFDerivAt Fmap A x := by
  obtain ⟨K, U, hU, hlip⟩ := locallyLipschitzOn_of_isPsiSemismoothOn hΩ hF hx
  have hU' : U ∈ 𝓝 x := hΩ.nhdsWithin_eq hx ▸ hU
  obtain ⟨B, hB⟩ := nonempty_bouligandJacobian hU' hlip
  have hcj_sub : clarkeJacobian Fmap x ⊆ {A} :=
    hΨ ▸ clarkeJacobian_subset_mapConvClosure_of_isPsiSemismoothOn hΩ hF hx
  have hbou_sub : bouligandJacobian Fmap x ⊆ {A} :=
    (subset_convexHull ℝ _).trans hcj_sub
  have hBA : B = A := mem_singleton_iff.1 (hbou_sub hB)
  have hbou_eq : bouligandJacobian Fmap x = {A} :=
    subset_antisymm hbou_sub (singleton_subset_iff.2 (hBA ▸ hB))
  have hcj_eq : clarkeJacobian Fmap x = {A} := by
    rw [clarkeJacobian_def, hbou_eq, convexHull_singleton]
  exact ⟨hcj_eq, hbou_eq,
    (hasStrictFDerivAt_iff_bouligandJacobian_eq_singleton ⟨K, U, hU', hlip⟩).2 hbou_eq⟩

/-- Almost-everywhere strict Fréchet differentiability and singleton Clarke/Bouligand Jacobians
when `mapConvClosure Ψ` is almost everywhere a singleton on `Ω`. -/
theorem ae_strictDiff_and_singleton_of_isPsiSemismoothOn {n : ℕ}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Fmap : EuclideanSpace ℝ (Fin n) → F'}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] F')}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω)
    (h_sing : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ Ω → ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] F', mapConvClosure Ψ x = {A}) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ Ω → ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] F',
        mapConvClosure Ψ x = {A} ∧ clarkeJacobian Fmap x = {A} ∧
          bouligandJacobian Fmap x = {A} ∧ HasStrictFDerivAt Fmap A x := by
  filter_upwards [h_sing] with x hx_sing hxΩ
  obtain ⟨A, hΨ⟩ := hx_sing hxΩ
  exact ⟨A, hΨ, strictDiff_of_mapConvClosure_eq_singleton hΩ hF hxΩ hΨ⟩

/-- Scalar specialization of `ae_strictDiff_and_singleton_of_isPsiSemismoothOn`. -/
theorem ae_strictDiff_and_singleton_of_isPsiSemismoothOn_scalar {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn f Ψ Ω)
    (h_sing : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ Ω → ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, mapConvClosure Ψ x = {A}) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ Ω → ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        mapConvClosure Ψ x = {A} ∧ clarkeSubdiff f x = {A} ∧
          bouligandJacobian f x = {A} ∧ HasStrictFDerivAt f A x := by
  filter_upwards [ae_strictDiff_and_singleton_of_isPsiSemismoothOn hΩ hF h_sing] with x hx hxΩ
  obtain ⟨A, hΨ, _, hbou, hstrict⟩ := hx hxΩ
  exact ⟨A, hΨ, hstrict.clarkeSubdiff_eq_singleton, hbou, hstrict⟩

/-- Equivalence between existence of a $\Psi$-semismooth correspondence, Clarke Jacobian
semismoothness, Bouligand Jacobian semismoothness, and Norkin generalized differentiability on open
Euclidean domains. -/
theorem exists_isPsiSemismoothOn_iff_gSemismoothOn {n : ℕ}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (Fmap : EuclideanSpace ℝ (Fin n) → F') {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) :
    (∃ Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] F'),
      IsPsiSemismoothOn Fmap Ψ Ω) ↔
      IsPsiSemismoothOn Fmap (clarkeJacobian Fmap) Ω ∧
      IsPsiSemismoothOn Fmap (bouligandJacobian Fmap) Ω ∧
      IsNorkinGeneralizedDiff Fmap Ω := by
  constructor
  · rintro ⟨Ψ, hΨ⟩
    have hloc := locallyLipschitzOn_of_isPsiSemismoothOn hΩ hΨ
    have hconv := hΨ.mapConvClosure hΩ
    have hbou_ne : ∀ x ∈ Ω, {u | (bouligandJacobian Fmap u).Nonempty} ∈ 𝓝 x := fun x hx ↦ by
      filter_upwards [hΩ.mem_nhds hx] with u hu
      obtain ⟨_, U, hU, hlip⟩ := hloc hu
      exact nonempty_bouligandJacobian (hΩ.nhdsWithin_eq hu ▸ hU) hlip
    have hcj_ne : ∀ x ∈ Ω, {u | (clarkeJacobian Fmap u).Nonempty} ∈ 𝓝 x := fun x hx ↦
      Filter.mem_of_superset (hbou_ne x hx) fun u hu ↦ hu.mono (subset_convexHull ℝ _)
    have hcj : IsPsiSemismoothOn Fmap (clarkeJacobian Fmap) Ω := fun x hx ↦
      (hconv x hx).mono (hcj_ne x hx) (Filter.eventually_of_mem (hΩ.mem_nhds hx)
        fun u hu ↦ clarkeJacobian_subset_mapConvClosure_of_isPsiSemismoothOn hΩ hΨ hu)
    have hbou : IsPsiSemismoothOn Fmap (bouligandJacobian Fmap) Ω := fun x hx ↦
      (hcj x hx).mono (hbou_ne x hx) (Eventually.of_forall fun u ↦ subset_convexHull ℝ _)
    exact ⟨hcj, hbou, isNorkinGeneralizedDiff_of_isPsiSemismoothOn hΩ hΨ⟩
  · rintro ⟨hcj, _, _⟩
    exact ⟨clarkeJacobian Fmap, hcj⟩

end EuclideanNorkin

end VariationalAnalysis
