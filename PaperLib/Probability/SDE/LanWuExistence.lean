module

public import PaperLib.Probability.Martingale.DoobMeyer.CadlagModification
public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.SDE.CaratheodoryApprox
import PaperLib.Probability.SDE.LanWuEstimates
import PaperLib.Probability.StochasticDifferentialEquation.LocalConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Probability.Process.StochasticInterval

/-!
# Lan–Wu Multidimensional Strong SDE Existence under Local Weak Monotonicity

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) the Lan–Wu multidimensional strong SDE existence theorem: on any filtered probability
space satisfying the usual conditions carrying a continuous $m$-dimensional Brownian motion $B$,
every Carathéodory SDE on $[0, T]$ with locally integrable closed-ball suprema, local weak
monotonicity (Osgood modulus), and a coercive $C^2$ Lyapunov generator bound admits an adapted
everywhere sample-continuous strong solution.

Combining the uniform-in-truncation Lyapunov non-explosion bound
(`exists_lyapunov_exitBallTime_prob_le`) and the uniform-in-truncation Osgood Cauchy bound
(`exists_osgood_cauchy_prob_le`) from `LanWuEstimates` yields a diagonal sequence of radially
truncated Carathéodory approximations that is almost surely uniformly Cauchy in
$C([0, T], \mathbb{R}^d)$ by the Borel–Cantelli lemma. Passing to the limit locally on balls via
dominated convergence and Itô isometry establishes the integral equation simultaneously on $[0, T]$.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_caratheodoryStrongSDE_of_localWeakMonotonicity`
-/

public section

open Filter MeasureTheory Set Topology TauCeti TauCeti.Probability ProbabilityTheory
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal Matrix NNReal

namespace PaperLib.ProbabilityTheory

section PrivateHelpers

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

private lemma exists_caratheodoryStrongSDE_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsCaratheodoryStrongSDE ℱ P B hB 0 b σ x₀ X := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hIcc0 : nnvolume.restrict (Set.Icc (0 : ℝ≥0) 0) = 0 := by
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := nnvolume) (a := (0 : ℝ≥0)) (b := 0)),
      Set.Ioc_self, Measure.restrict_empty]
  have hlbi0 : ∀ (i : Fin d) (k : Fin m),
      LocallyBrownianIntegrable ℱ P
        (fun s (_ : Ω) ↦ if s ≤ (0 : ℝ≥0) then σ s x₀ i k else 0) := fun i k ↦ by
    have hpred : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) (_ : Ω) ↦ if s ≤ 0 then σ s x₀ i k else 0) := by
      have heq : Function.uncurry (fun (s : ℝ≥0) (_ : Ω) ↦ if s ≤ 0 then σ s x₀ i k else 0) =
          {p : ℝ≥0 × Ω | p.1 ≤ 0}.indicator (fun _ ↦ σ 0 x₀ i k) := by
        ext ⟨s, ω⟩; simp only [Function.uncurry, Set.indicator, Set.mem_ofPred_eq]
        split_ifs with hs
        · rw [le_zero_iff.mp hs]
        · rfl
      rw [IsStronglyPredictable, heq]
      exact stronglyMeasurable_const.indicator
        (ℱ.measurable_fst_predictable measurableSet_Iic)
    refine ⟨hpred, .of_forall fun _ S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    refine (MemLp.zero (p := 2) (μ := nnvolume.restrict (Set.Ioc 0 S))).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (ite_eq_right (not_le.mpr hs.1)).symm
  refine ⟨fun _ _ ↦ x₀, fun _ ↦ measurable_const, fun _ ↦ continuous_const, ?_, hlbi0, ?_⟩
  · exact .of_forall fun _ ↦ by rw [IntegrableOn, hIcc0]; exact integrable_zero_measure
  · have hloc_zero : ∀ (i : Fin d) (k : Fin m),
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s _ ↦ if s ≤ (0 : ℝ≥0) then σ s x₀ i k else 0) 0 =ᵐ[P] 0 := fun i k ↦
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_time_ae_eq (hB_cont k)
        (hlbi0 i k)
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hloc_zero i k] with ω hω t ht i
    have ht0 : t = 0 := le_zero_iff.mp ht
    subst ht0
    rw [hIcc0, integral_zero_measure, add_zero, Finset.sum_eq_zero fun k _ ↦ hω i k, add_zero]

private lemma brownianIntegrable_of_sq_le_Icc' [IsProbabilityMeasure P]
    {T : ℝ≥0} {M : ℝ≥0 → ℝ} (hM : IntegrableOn M (Set.Icc 0 T) nnvolume)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_le : ∀ s ≤ T, ∀ ω, (H s ω) ^ 2 ≤ M s)
    (hH_zero : ∀ s, T < s → ∀ ω, H s ω = 0) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hsm : AEStronglyMeasurable (Function.uncurry H) ((nnvolume.restrict (Set.Ioc 0 S)).prod P) :=
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hsm]
  have hM_int : Integrable (fun s : ℝ≥0 ↦ if s ≤ T then M s else 0)
      (nnvolume.restrict (Set.Ioc 0 S)) := by
    have hfun : (fun s : ℝ≥0 ↦ if s ≤ T then M s else 0) = (Set.Iic T).indicator M := by
      ext s; simp [Set.indicator]
    rw [hfun, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic]
    exact hM.mono_set fun s hs ↦ ⟨zero_le, hs.1⟩
  refine (hM_int.mul_prod (integrable_const (1 : ℝ))).mono' (hsm.pow 2)
    (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one]
  by_cases hs : s ≤ T
  · simpa [hs] using hH_le s hs ω
  · simp [hs, hH_zero s (lt_of_not_ge hs) ω]

private lemma brownianIntegrable_sub' {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : BrownianIntegrable ℱ P H₁) (h₂ : BrownianIntegrable ℱ P H₂) :
    BrownianIntegrable ℱ P (H₁ - H₂) := by
  have heq : H₁ - H₂ = fun t ω ↦ H₁ t ω + (-1 : ℝ) * H₂ t ω := by
    ext t ω; simp [Pi.sub_apply, sub_eq_add_neg]
  rw [heq]; exact h₁.add (h₂.const_mul (-1))

private lemma isStoppingTime_min' {τ₁ τ₂ : Ω → WithTop ℝ≥0}
    (h₁ : IsStoppingTime ℱ τ₁) (h₂ : IsStoppingTime ℱ τ₂) :
    IsStoppingTime ℱ (fun ω ↦ min (τ₁ ω) (τ₂ ω)) := by
  intro t
  have heq : {ω | min (τ₁ ω) (τ₂ ω) ≤ (t : WithTop ℝ≥0)} =
      {ω | τ₁ ω ≤ (t : WithTop ℝ≥0)} ∪ {ω | τ₂ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω; exact min_le_iff (a := τ₁ ω) (b := τ₂ ω) (c := (t : WithTop ℝ≥0))
  rw [heq]; exact (h₁ t).union (h₂ t)

private lemma exists_subseq_ae_tendsto_zero_of_integral_nonneg [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} (hf_nn : ∀ n ω, 0 ≤ f n ω) (hf_int : ∀ n, Integrable (f n) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun n ↦ f (φ n) ω) atTop (𝓝 0) := by
  have hmeas : TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n ↦ ENNReal.ofReal ((∫ ω, f n ω ∂P) / ε.toReal)) atTop (𝓝 0) by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using hlim.div_const ε.toReal))
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    by_cases hε_top : ε = ⊤
    · subst hε_top; simp
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      have hsub : {ω | ε ≤ edist (f n ω) 0} ⊆ {ω | ε.toReal ≤ f n ω} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, edist_dist, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (hf_nn n ω)] at hω
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
        rwa [ENNReal.toReal_ofReal (hf_nn n ω)] at this
      have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall (hf_nn n)) (hf_int n)
        ε.toReal
      have hreal : P.real {ω | ε ≤ edist (f n ω) 0} ≤ (∫ ω, f n ω ∂P) / ε.toReal :=
        (le_div_iff₀' hε_pos).mpr
          ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε_pos.le).trans hmark)
      calc P {ω | ε ≤ edist (f n ω) 0}
          = ENNReal.ofReal (P.real {ω | ε ≤ edist (f n ω) 0}) :=
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal ((∫ ω, f n ω ∂P) / ε.toReal) := ENNReal.ofReal_le_ofReal hreal
  exact hmeas.exists_seq_tendsto_ae

private lemma cauchySeq_of_eventually_geom_two {α : Type*} [PseudoMetricSpace α]
    {u : ℕ → α} {K : ℕ} (h : ∀ k ≥ K, dist (u (k + 1)) (u k) ≤ (2⁻¹ : ℝ) ^ (k + 1)) :
    CauchySeq u := by
  have hshift : CauchySeq (fun n ↦ u (K + n)) := by
    refine cauchySeq_of_le_geometric_two (C := 1) fun n ↦ ?_
    rw [dist_comm, ← add_assoc]
    have h1 := h (K + n) (Nat.le_add_right K n)
    have h2 : (2⁻¹ : ℝ) ^ (K + n + 1) ≤ (1 : ℝ) / 2 / 2 ^ n := by
      have : (1 : ℝ) / 2 / 2 ^ n = (2⁻¹ : ℝ) ^ (n + 1) := by
        rw [pow_succ, one_div, div_eq_mul_inv, inv_pow, mul_comm]
      rw [this]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact h1.trans h2
  rw [Metric.cauchySeq_iff] at hshift ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hshift ε hε
  refine ⟨K + N, fun a ha b hb ↦ ?_⟩
  have ha' : a = K + (a - K) := by omega
  have hb' : b = K + (b - K) := by omega
  rw [ha', hb']
  exact hN (a - K) (by omega) (b - K) (by omega)

private lemma exitBallTime_le_of_radius_le {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {R₁ R₂ : ℝ} {T : ℝ≥0} {ω : Ω}
    (hcont : Continuous (fun t ↦ X t ω)) (hR : R₁ ≤ R₂)
    (h2 : exitBallTime X R₂ ω ≤ (T : WithTop ℝ≥0)) :
    exitBallTime X R₁ ω ≤ (T : WithTop ℝ≥0) := by
  obtain ⟨u, huT, huR⟩ := (exitBallTime_le_iff_of_continuous hcont T).mp h2
  exact (exitBallTime_le_iff_of_continuous hcont T).mpr ⟨u, huT, hR.trans huR⟩

private lemma exists_nat_lt_exitBallTime {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} (hcont : ∀ ω, Continuous (fun t ↦ X t ω)) (x₀ : E) (T : ℝ≥0) (ω : Ω) :
    ∃ r : ℕ, (T : WithTop ℝ≥0) < exitBallTime X (‖x₀‖ + (r : ℝ) + 1) ω := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hcont ω).continuousOn
  obtain ⟨r, hr⟩ := exists_nat_gt C
  refine ⟨r, lt_of_not_ge fun hle ↦ ?_⟩
  obtain ⟨u, huT, huR⟩ := (exitBallTime_le_iff_of_continuous (hcont ω) T).mp hle
  have h1 := hC u ⟨zero_le, huT⟩
  linarith [norm_nonneg x₀]

private lemma norm_le_of_le_exitBallTime' {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {R : ℝ} {ω : Ω}
    (hcont : Continuous (fun t ↦ X t ω)) (h0 : ‖X 0 ω‖ ≤ R)
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ exitBallTime X R ω) :
    ‖X s ω‖ ≤ R := by
  simpa [stoppedProcess_eq_of_le hs] using norm_stoppedProcess_exitBallTime_le hcont h0 s

end PrivateHelpers

/-- **Lan–Wu Multidimensional Strong SDE Existence under Local Weak Monotonicity and Coercive
Lyapunov Bounds**: on any filtered probability space satisfying the usual conditions carrying a
continuous $m$-dimensional Brownian motion $B$, every Carathéodory SDE on $[0, T]$ with locally
integrable closed-ball suprema, local weak monotonicity (Osgood modulus), and a coercive $C^2$
Lyapunov generator bound admits a strong adapted everywhere sample-continuous solution. -/
theorem exists_caratheodoryStrongSDE_of_localWeakMonotonicity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P)
    {d m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {g f : ℝ≥0 → ℝ} {ε₀ : ℝ} {ηMod : ℝ → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (hmono : HasLocalWeakMonotonicity T b σ g ε₀ ηMod)
    (hlyap : HasCoerciveLyapunovBound T b σ f V γ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsCaratheodoryStrongSDE ℱ P B hB T b σ x₀ X := by
  classical
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rcases eq_zero_or_pos T with rfl | hT
  · exact exists_caratheodoryStrongSDE_zero hB hB_cont x₀
  -- Step 1: Diagonal sequence of radii `RSeq` and grid sizes `NSeq`
  have hlyap_step : ∀ k : ℕ, ∃ R : ℝ, max ‖x₀‖ (‖x₀‖ + (k : ℝ)) < R ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ R' : ℝ, R ≤ R' →
        P {ω | exitBallTime (caratheodoryApprox hB T b σ x₀ R' n) R ω ≤ (T : WithTop ℝ≥0)} ≤
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 3)) := fun k ↦
    exists_lyapunov_exitBallTime_prob_le hℱ hB hB_cont hT hreg hball hlyap x₀
      (‖x₀‖ + (k : ℝ)) (by positivity)
  choose R₀ hR₀_gt N₁ hN₁_ge hlyap_bd using hlyap_step
  let RSeq : ℕ → ℝ := Nat.rec (R₀ 0) (fun k prev ↦ max (prev + 1) (R₀ (k + 1)))
  have hRSeq_ge_R₀ : ∀ k, R₀ k ≤ RSeq k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hRSeq_step : ∀ k, RSeq k + 1 ≤ RSeq (k + 1) := fun k ↦ le_max_left _ _
  have hRSeq_mono : Monotone RSeq :=
    monotone_nat_of_le_succ fun k ↦ by linarith [hRSeq_step k]
  have hRSeq_gt_add : ∀ k : ℕ, ‖x₀‖ + (k : ℝ) < RSeq k := fun k ↦
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (hR₀_gt k)) (hRSeq_ge_R₀ k)
  have hRSeq_gt_x₀ : ∀ k : ℕ, ‖x₀‖ < RSeq k := fun k ↦
    lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hRSeq_gt_add k)
  have hRSeq_pos : ∀ k : ℕ, 0 < RSeq k := fun k ↦
    lt_of_le_of_lt (norm_nonneg x₀) (hRSeq_gt_x₀ k)
  let αSeq : ℕ → ℝ := fun k ↦ min (ε₀ / 2) ((2⁻¹ : ℝ) ^ (k + 1))
  have hαSeq_mem : ∀ k : ℕ, αSeq k ∈ Set.Ioo (0 : ℝ) ε₀ := fun k ↦
    ⟨lt_min (half_pos hmono.eps0_mem.1) (by positivity),
      (min_le_left _ _).trans_lt (half_lt_self hmono.eps0_mem.1)⟩
  have hosg_step : ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n₁ ≥ N, ∀ n₂ ≥ N,
      ∀ R₁ : ℝ, RSeq k ≤ R₁ → ∀ R₂ : ℝ, RSeq k ≤ R₂ →
        P {ω | (∃ t ≤ T, αSeq k ≤ ‖caratheodoryApprox hB T b σ x₀ R₁ n₁ t ω -
            caratheodoryApprox hB T b σ x₀ R₂ n₂ t ω‖) ∧
          (T : WithTop ℝ≥0) < exitBallTime (caratheodoryApprox hB T b σ x₀ R₁ n₁) (RSeq k) ω ∧
          (T : WithTop ℝ≥0) < exitBallTime (caratheodoryApprox hB T b σ x₀ R₂ n₂) (RSeq k) ω} ≤
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 3)) := fun k ↦
    exists_osgood_cauchy_prob_le hℱ hB hB_cont hT hreg hball hmono x₀ (hRSeq_gt_x₀ k)
      (hαSeq_mem k) (by positivity)
  choose N₂ hN₂_ge hosg_bd using hosg_step
  let NSeq : ℕ → ℕ :=
    Nat.rec (max (N₁ 0) (N₂ 0)) (fun k prev ↦ max (prev + 1) (max (N₁ (k + 1)) (N₂ (k + 1))))
  have hNSeq_ge_N₁ : ∀ k, N₁ k ≤ NSeq k := by
    intro k; cases k with
    | zero => exact le_max_left _ _
    | succ k => exact (le_max_left _ _).trans (le_max_right _ _)
  have hNSeq_ge_N₂ : ∀ k, N₂ k ≤ NSeq k := by
    intro k; cases k with
    | zero => exact le_max_right _ _
    | succ k => exact (le_max_right _ _).trans (le_max_right _ _)
  have hNSeq_strict : StrictMono NSeq :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hNSeq_pos : ∀ k, 0 < NSeq k := fun k ↦
    lt_of_lt_of_le Nat.zero_lt_one ((hN₁_ge k).trans (hNSeq_ge_N₁ k))
  let Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ caratheodoryApprox hB T b σ x₀ (RSeq k) (NSeq k)
  let Yd : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ caratheodoryDelay hB T b σ x₀ (RSeq k) (NSeq k)
  have hY_cont : ∀ k ω, Continuous (fun t ↦ Y k t ω) := fun k ↦
    continuous_caratheodoryApprox hB hreg (hRSeq_pos k).le (hball (RSeq k) (hRSeq_pos k)) x₀
      (hNSeq_pos k)
  have hY_ad : ∀ k, Adapted ℱ (Y k) := fun k ↦
    adapted_caratheodoryApprox hℱ hB hB_cont hreg (hRSeq_pos k).le
      (hball (RSeq k) (hRSeq_pos k)) x₀ (hNSeq_pos k)
  -- Step 2: Borel–Cantelli uniform Cauchy convergence in `C(Icc 0 T, ℝ^d)`
  let A : ℕ → Set Ω := fun k ↦ {ω | ∃ t ≤ T, αSeq k ≤ ‖Y (k + 1) t ω - Y k t ω‖}
  have hPA : ∀ k : ℕ, P (A k) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    let E₁ : Set Ω := {ω | exitBallTime (Y (k + 1)) (R₀ k) ω ≤ (T : WithTop ℝ≥0)}
    let E₂ : Set Ω := {ω | exitBallTime (Y k) (R₀ k) ω ≤ (T : WithTop ℝ≥0)}
    let E₃ : Set Ω := {ω | (∃ t ≤ T, αSeq k ≤ ‖Y (k + 1) t ω - Y k t ω‖) ∧
      (T : WithTop ℝ≥0) < exitBallTime (Y (k + 1)) (RSeq k) ω ∧
      (T : WithTop ℝ≥0) < exitBallTime (Y k) (RSeq k) ω}
    have hsub : A k ⊆ E₁ ∪ E₂ ∪ E₃ := fun ω hω ↦ by
      by_cases h1 : exitBallTime (Y (k + 1)) (RSeq k) ω ≤ (T : WithTop ℝ≥0)
      · exact Or.inl (Or.inl (exitBallTime_le_of_radius_le (hY_cont (k + 1) ω)
          (hRSeq_ge_R₀ k) h1))
      · by_cases h2 : exitBallTime (Y k) (RSeq k) ω ≤ (T : WithTop ℝ≥0)
        · exact Or.inl (Or.inr (exitBallTime_le_of_radius_le (hY_cont k ω)
            (hRSeq_ge_R₀ k) h2))
        · exact Or.inr ⟨hω, lt_of_not_ge h1, lt_of_not_ge h2⟩
    have hPE₁ : P E₁ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 3)) :=
      hlyap_bd k (NSeq (k + 1)) ((hNSeq_ge_N₁ k).trans (hNSeq_strict.monotone (Nat.le_succ k)))
        (RSeq (k + 1)) ((hRSeq_ge_R₀ k).trans (hRSeq_mono (Nat.le_succ k)))
    have hPE₂ : P E₂ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 3)) :=
      hlyap_bd k (NSeq k) (hNSeq_ge_N₁ k) (RSeq k) (hRSeq_ge_R₀ k)
    have hPE₃ : P E₃ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 3)) :=
      hosg_bd k (NSeq (k + 1)) ((hNSeq_ge_N₂ k).trans (hNSeq_strict.monotone (Nat.le_succ k)))
        (NSeq k) (hNSeq_ge_N₂ k) (RSeq (k + 1)) (hRSeq_mono (Nat.le_succ k)) (RSeq k) le_rfl
    have hsum_le : P (A k) ≤ ENNReal.ofReal (3 * (2⁻¹ : ℝ) ^ (k + 3)) := by
      calc P (A k) ≤ P (E₁ ∪ E₂ ∪ E₃) := measure_mono hsub
        _ ≤ P (E₁ ∪ E₂) + P E₃ := measure_union_le _ _
        _ ≤ P E₁ + P E₂ + P E₃ := add_le_add (measure_union_le _ _) le_rfl
        _ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 3)) + ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 3)) +
              ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 3)) :=
            add_le_add (add_le_add hPE₁ hPE₂) hPE₃
        _ = ENNReal.ofReal (3 * (2⁻¹ : ℝ) ^ (k + 3)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hreal : 3 * (2⁻¹ : ℝ) ^ (k + 3) ≤ (2⁻¹ : ℝ) ^ (k + 1) := by
      have : (2⁻¹ : ℝ) ^ (k + 3) = (2⁻¹ : ℝ) ^ (k + 1) * (1 / 4) := by
        rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; norm_num
      rw [this]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (k + 1)]
    have hpow : ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    exact hsum_le.trans ((ENNReal.ofReal_le_ofReal hreal).trans_eq hpow)
  have htsum_ne_top : ∑' k : ℕ, P (A k) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hPA) ?_)
    have hle : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1)) ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k :=
      tsum_le_tsum fun k ↦ by
        rw [pow_succ]; exact mul_le_of_le_one_right zero_le (by norm_num)
    refine lt_of_le_of_lt hle ?_
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  have hae_notA : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k := by
    have hbc := measure_limsup_atTop_eq_zero htsum_ne_top
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hbc
    have hcompl : ∀ᵐ ω ∂P, ω ∉ ⋂ n, ⋃ k ≥ n, A k := compl_mem_ae_iff.mpr (by simpa using hbc)
    refine hcompl.mono fun ω hω ↦ ?_
    simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
    obtain ⟨K, hK⟩ := hω
    exact Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ hK k hk⟩
  let YPath : ℕ → Ω → C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d)) :=
    fun k ω ↦ ⟨fun t ↦ Y k t.1 ω, (hY_cont k ω).comp continuous_subtype_val⟩
  let E_conv : Set Ω :=
    {ω | ∃ p : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d)),
      Tendsto (fun k ↦ YPath k ω) atTop (𝓝 p)}
  have hE_ae : ∀ᵐ ω ∂P, ω ∈ E_conv := hae_notA.mono fun ω hω ↦ by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hω
    have hcauchy : CauchySeq (fun k ↦ YPath k ω) := by
      refine cauchySeq_of_eventually_geom_two (K := K) fun k hk ↦ ?_
      rw [ContinuousMap.dist_le (by positivity)]
      intro t
      have hnot := hK k hk
      simp only [A, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
      rw [dist_eq_norm]
      exact (hnot t.1 t.2.2).le.trans (min_le_right _ _)
    exact cauchySeq_tendsto_of_complete hcauchy
  have hE_null : P E_convᶜ = 0 := ae_iff.mp hE_ae
  -- Step 3: Limit process `X` and basic properties (`continuous_paths`, `adapted`, `integrable`)
  let limPath : Ω → C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ if h : ω ∈ E_conv then h.choose else ContinuousMap.const _ x₀
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ limPath ω ⟨min t T, zero_le, min_le_right t T⟩
  have hlim_tendsto : ∀ ω ∈ E_conv, Tendsto (fun k ↦ YPath k ω) atTop (𝓝 (limPath ω)) :=
    fun ω hω ↦ by simp only [limPath, dite_eq_left hω]; exact hω.choose_spec
  have hX_tendsto : ∀ ω ∈ E_conv, ∀ t ≤ T, Tendsto (fun k ↦ Y k t ω) atTop (𝓝 (X t ω)) := by
    intro ω hω t ht
    have heval := ((continuous_eval_const
      (⟨t, zero_le, ht⟩ : Set.Icc (0 : ℝ≥0) T)).tendsto (limPath ω)).comp (hlim_tendsto ω hω)
    have hXeq : X t ω = limPath ω ⟨t, zero_le, ht⟩ := by simp only [X, min_eq_left ht]
    rw [hXeq]
    exact heval.congr fun _ ↦ rfl
  have hX0 : ∀ ω, X 0 ω = x₀ := fun ω ↦ by
    by_cases hω : ω ∈ E_conv
    · have h1 := hX_tendsto ω hω 0 zero_le
      have h2 : (fun k ↦ Y k 0 ω) = fun _ ↦ x₀ := funext fun k ↦ caratheodoryApprox_zero ..
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · simp [X, limPath, dite_eq_right hω]
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦
    (limPath ω).continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _)
  have hX_ad : Adapted ℱ X := fun t ↦ by
    have hE_meas : MeasurableSet[ℱ t] E_conv := by
      have hc := hℱ.measurableSet_of_null_at t hE_null
      simpa using hc.compl
    let Zk : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ if ω ∈ E_conv then Y k (min t T) ω else x₀
    have hZk_meas : ∀ k, Measurable[ℱ t] (Zk k) := fun k ↦
      ((hY_ad k (min t T)).mono (ℱ.mono (min_le_left t T)) le_rfl).ite hE_meas measurable_const
    let : MeasurableSpace Ω := ℱ t
    refine measurable_of_tendsto_metrizable hZk_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ E_conv
    · simp only [Zk, ite_eq_left hω]
      have h := hX_tendsto ω hω (min t T) (min_le_right t T)
      simpa [X, min_eq_left (min_le_right t T)] using h
    · simp only [Zk, ite_eq_right hω, X, limPath, dite_eq_right hω, ContinuousMap.const_apply]
      exact tendsto_const_nhds
  have hX_sa : StronglyAdapted ℱ X := fun t ↦ (hX_ad t).stronglyMeasurable
  have hX_pred : IsStronglyPredictable ℱ X :=
    hX_sa.isStronglyPredictable_of_isLeftContinuous fun ω ↦ (hX_cont ω).isLeftContinuous
  have hX_drift_int : ∀ ω, IntegrableOn (fun s ↦ b s (X s ω)) (Set.Icc 0 T) nnvolume := fun ω ↦ by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hX_cont ω).continuousOn
    let Rω : ℝ := max C 1
    have hRω : 0 < Rω := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hmeas : Measurable (fun s ↦ b s (X s ω)) :=
      hreg.measurable_b.comp (measurable_id.prodMk (hX_cont ω).measurable)
    refine (hball Rω hRω).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hnorm : ‖X s ω‖ ≤ Rω := (hC s hs).trans (le_max_left _ _)
    linarith [le_caratheodoryBallSup hreg hs.2 hnorm, sdeFrobeniusSq_nonneg (σ s (X s ω))]
  let H : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k s ω ↦ if s ≤ T then σ s (X s ω) i k else 0
  have hH_pred : ∀ i k, IsStronglyPredictable ℱ (H i k) := fun i k ↦ by
    have hcomp : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ σ p.1 (X p.1 p.2) i k) :=
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hreg.measurable_sigma)).comp
        (ℱ.measurable_fst_predictable.prodMk hX_pred.measurable)
    have heq : Function.uncurry (H i k) =
        {p : ℝ≥0 × Ω | p.1 ≤ T}.indicator (fun p ↦ σ p.1 (X p.1 p.2) i k) := by
      ext ⟨s, ω⟩; simp [H, Set.indicator]
    rw [IsStronglyPredictable, heq]
    exact hcomp.stronglyMeasurable.indicator (ℱ.measurable_fst_predictable measurableSet_Iic)
  have hH_lbi : ∀ i k, LocallyBrownianIntegrable ℱ P (H i k) := fun i k ↦ by
    refine ⟨hH_pred i k, .of_forall fun ω S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hX_cont ω).continuousOn
    let Rω : ℝ := max C 1
    have hRω : 0 < Rω := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hsm : AEStronglyMeasurable (fun s ↦ H i k s ω) (nnvolume.restrict (Set.Ioc 0 S)) :=
      (((hH_pred i k).mono ℱ.predictable_le_prod).comp_measurable
        (measurable_id.prodMk
          (measurable_const : Measurable fun _ : ℝ≥0 ↦ ω))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hsm]
    have hM_int : Integrable (fun s : ℝ≥0 ↦ if s ≤ T then caratheodoryBallSup b σ Rω s else 0)
        (nnvolume.restrict (Set.Ioc 0 S)) := by
      have hfun : (fun s : ℝ≥0 ↦ if s ≤ T then caratheodoryBallSup b σ Rω s else 0) =
          (Set.Iic T).indicator (caratheodoryBallSup b σ Rω) := by ext s; simp [Set.indicator]
      rw [hfun, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic]
      exact (hball Rω hRω).mono_set fun s hs ↦ ⟨zero_le, hs.1⟩
    refine hM_int.mono' (hsm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [H]
    split_ifs with hsT
    · have hnorm : ‖X s ω‖ ≤ Rω := (hC s ⟨zero_le, hsT⟩).trans (le_max_left _ _)
      have h1 : (σ s (X s ω) i k) ^ 2 ≤ sdeFrobeniusSq (σ s (X s ω)) := by
        rw [sdeFrobeniusSq_def]
        exact (Finset.single_le_sum (f := fun l ↦ (σ s (X s ω) i l) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun j ↦ ∑ l : Fin m, (σ s (X s ω) j l) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      linarith [le_caratheodoryBallSup hreg hsT hnorm, norm_nonneg (b s (X s ω))]
    · simp
  -- Step 4: Fixed-time localized passage to the limit
  have hYd_tendsto : ∀ ω ∈ E_conv, ∀ s ≤ T, Tendsto (fun n ↦ Yd n s ω) atTop (𝓝 (X s ω)) := by
    intro ω hω s hs
    have hlim_path := hlim_tendsto ω hω
    have hfl_tendsto : Tendsto (fun n ↦ caratheodoryGridFloor T (NSeq n) s) atTop (𝓝 s) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle := caratheodoryGridFloor_le T (NSeq n) s
      rw [NNReal.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
      have h1 := sub_caratheodoryGridFloor_le hT (hNSeq_pos n) hs
      have hNpos : (0 : ℝ) < (Nat.cast (R := ℝ) (NSeq n)) := Nat.cast_pos.mpr (hNSeq_pos n)
      have hNgt : (T : ℝ) / ε < (Nat.cast (R := ℝ) (NSeq n)) :=
        hN.trans_le (Nat.cast_le.mpr (hn.trans (hNSeq_strict.id_le n)))
      have h2 : (T : ℝ) / (Nat.cast (R := ℝ) (NSeq n)) < ε := by
        rw [div_lt_iff₀ hNpos]
        rw [div_lt_iff₀ hε] at hNgt
        linarith
      exact h1.trans_lt h2
    have hX_fl : Tendsto (fun n ↦ X (caratheodoryGridFloor T (NSeq n) s) ω) atTop (𝓝 (X s ω)) :=
      ((hX_cont ω).tendsto s).comp hfl_tendsto
    rw [Metric.tendsto_atTop] at hlim_path hX_fl ⊢
    intro ε hε
    obtain ⟨N₁', hN₁'⟩ := hlim_path (ε / 2) (half_pos hε)
    obtain ⟨N₂', hN₂'⟩ := hX_fl (ε / 2) (half_pos hε)
    refine ⟨max N₁' N₂', fun n hn ↦ ?_⟩
    have hfl_le_T : caratheodoryGridFloor T (NSeq n) s ≤ T :=
      (caratheodoryGridFloor_le T (NSeq n) s).trans hs
    have hd1 : dist (Yd n s ω) (X (caratheodoryGridFloor T (NSeq n) s) ω) < ε / 2 := by
      have hpt := ContinuousMap.dist_apply_le_dist (f := YPath n ω) (g := limPath ω)
        ⟨caratheodoryGridFloor T (NSeq n) s, zero_le, hfl_le_T⟩
      have heq1 : YPath n ω ⟨caratheodoryGridFloor T (NSeq n) s, zero_le, hfl_le_T⟩ =
          Yd n s ω := by simp [YPath, Y, Yd, caratheodoryDelay_apply]
      have heq2 : limPath ω ⟨caratheodoryGridFloor T (NSeq n) s, zero_le, hfl_le_T⟩ =
          X (caratheodoryGridFloor T (NSeq n) s) ω := by simp [X, min_eq_left hfl_le_T]
      rw [heq1, heq2] at hpt
      exact hpt.trans_lt (hN₁' n (le_of_max_le_left hn))
    have hd2 := hN₂' n (le_of_max_le_right hn)
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hfixed_time : ∀ (t : ℝ≥0) (_ : t ≤ T) (r : ℕ),
      ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < exitBallTime X (‖x₀‖ + (r : ℝ) + 1) ω →
        ∀ i : Fin d, X t ω i = x₀ i + (∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume) +
          ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H i k) t ω := by
    intro t ht r
    let R_r : ℝ := ‖x₀‖ + (r : ℝ) + 1
    let R_r' : ℝ := ‖x₀‖ + (r : ℝ) + 2
    have hR_r_pos : 0 < R_r := by linarith [norm_nonneg x₀, Nat.cast_nonneg (α := ℝ) r]
    have hR_r'_pos : 0 < R_r' := by linarith [hR_r_pos]
    let M_r : ℝ≥0 → ℝ := caratheodoryBallSup b σ R_r'
    have hM_r_int : IntegrableOn M_r (Set.Icc 0 T) nnvolume := hball R_r' hR_r'_pos
    have hM_r_nn : ∀ s ≤ T, 0 ≤ M_r s := fun s hs ↦ by
      linarith [le_caratheodoryBallSup hreg (R := R_r') hs (x := 0) (by simp [hR_r'_pos.le]),
        norm_nonneg (b s 0), sdeFrobeniusSq_nonneg (σ s 0)]
    let N_r : ℕ := r + 2
    have hRSeq_ge_Rr' : ∀ q : ℕ, R_r' ≤ RSeq (q + N_r) := fun q ↦ by
      have h1 := hRSeq_gt_add (q + N_r)
      have h2 : (r : ℝ) + 2 ≤ ((q + N_r : ℕ) : ℝ) := by
        push_cast [N_r]; linarith [Nat.cast_nonneg (α := ℝ) q]
      dsimp only [R_r']; linarith
    let τ_r := exitBallTime X R_r
    have hτ_r_st : IsStoppingTime ℱ τ_r := isStoppingTime_exitBallTime hX_ad hX_cont R_r
    let H_r : Fin d → Fin m → ℝ≥0 → Ω → ℝ :=
      fun i k s ω ↦ if (s : WithTop ℝ≥0) ≤ τ_r ω then H i k s ω else 0
    have hH_r_bi : ∀ i k, BrownianIntegrable ℱ P (H_r i k) := fun i k ↦ by
      refine brownianIntegrable_of_sq_le_Icc' hM_r_int
        ((hH_lbi i k).ite_le hτ_r_st).isStronglyPredictable ?_ ?_
      · intro s hs ω
        dsimp only [H_r, H]
        split_ifs with hst
        · have hXs : ‖X s ω‖ ≤ R_r' := (norm_le_of_le_exitBallTime' (hX_cont ω)
            (by rw [hX0 ω]; dsimp only [R_r]; linarith [Nat.cast_nonneg (α := ℝ) r]) hst).trans
            (by dsimp only [R_r, R_r']; linarith)
          have h1 : (σ s (X s ω) i k) ^ 2 ≤ sdeFrobeniusSq (σ s (X s ω)) := by
            rw [sdeFrobeniusSq_def]
            exact (Finset.single_le_sum (f := fun l ↦ (σ s (X s ω) i l) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
              (Finset.single_le_sum (f := fun j ↦ ∑ l : Fin m, (σ s (X s ω) j l) ^ 2)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
          linarith [le_caratheodoryBallSup hreg hs hXs, norm_nonneg (b s (X s ω))]
        · simp [hM_r_nn s hs]
      · intro s hs ω
        dsimp only [H_r, H]
        split_ifs with h1 h2
        · exact absurd h2 hs.not_ge
        · rfl
        · rfl
    let τ_q : ℕ → Ω → WithTop ℝ≥0 := fun q ↦ exitBallTime (Y (q + N_r)) R_r'
    let σ_q : ℕ → Ω → WithTop ℝ≥0 := fun q ω ↦ min (τ_r ω) (τ_q q ω)
    have hσ_q_st : ∀ q, IsStoppingTime ℱ (σ_q q) := fun q ↦
      isStoppingTime_min' hτ_r_st (isStoppingTime_exitBallTime (hY_ad (q + N_r))
        (hY_cont (q + N_r)) R_r')
    let H_full : ℕ → Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun q i k s ω ↦
      if s ≤ T then caratheodoryTruncSigma (RSeq (q + N_r)) σ s (Yd (q + N_r) s ω) i k else 0
    have hH_full_bi : ∀ q i k, BrownianIntegrable ℱ P (H_full q i k) := fun q i k ↦
      brownianIntegrable_sigma_caratheodoryDelay hℱ hB hB_cont hT hreg
        (hRSeq_pos (q + N_r)).le (hball (RSeq (q + N_r)) (hRSeq_pos (q + N_r))) x₀
        (hNSeq_pos (q + N_r)) i k
    let H_q : ℕ → Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun q i k s ω ↦
      if (s : WithTop ℝ≥0) ≤ σ_q q ω then H_full q i k s ω else 0
    have hH_q_bi : ∀ q i k, BrownianIntegrable ℱ P (H_q q i k) := fun q i k ↦
      (hH_full_bi q i k).ite_le (hσ_q_st q)
    have hL2_conv : ∀ i k, Tendsto (fun q ↦
        ∫ ω, ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_q q i k) t ω -
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
      intro i k
      have heq_iso : ∀ q, ∫ ω, ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_q q i k) t ω -
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) t ω) ^ 2 ∂P =
          ∫ p, (H_q q i k p.1 p.2 - H_r i k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := fun q ↦ by
        have hsub := ((hB.coord_isFilteredPreBrownianReal k).itoIntegral_sub_indist (hB_cont k)
          (hH_q_bi q i k) (hH_r_bi i k)).ae_eq_eval t
        have heq_int : ∫ ω, ((hB.coord_isFilteredPreBrownianReal k).itoIntegral
            (H_q q i k - H_r i k) t ω) ^ 2 ∂P =
            ∫ ω, ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_q q i k) t ω -
              (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) t ω) ^ 2 ∂P :=
          integral_congr_ae (hsub.mono fun ω hω ↦ by
            simp only [Pi.sub_apply] at hω; exact congrArg (· ^ 2) hω)
        rw [← heq_int]
        exact (hB.coord_isFilteredPreBrownianReal k).integral_sq_itoIntegral (hB_cont k)
          (brownianIntegrable_sub' (hH_q_bi q i k) (hH_r_bi i k)) t
      simp_rw [heq_iso]
      let μt := (timeMeasure t).prod P
      have hbound_int : Integrable (fun p : ℝ≥0 × Ω ↦ (4 * M_r p.1) * (1 : ℝ)) μt := by
        have hM_tm : Integrable (fun s : ℝ≥0 ↦ 4 * M_r s) (timeMeasure t) := by
          rw [timeMeasure_def, ← nnvolume_def]
          exact IntegrableOn.mono_set (hM_r_int.const_mul 4) fun s hs ↦ ⟨zero_le, hs.2.trans ht⟩
        exact hM_tm.mul_prod (integrable_const (1 : ℝ))
      have hae_pair : ∀ᵐ p : ℝ≥0 × Ω ∂μt, p.1 ∈ Set.Ioc (0 : ℝ≥0) t ∧ p.2 ∈ E_conv := by
        have h1 : ∀ᵐ p : ℝ≥0 × Ω ∂μt, p.1 ∈ Set.Ioc (0 : ℝ≥0) t := by
          rw [show μt = (nnvolume.restrict (Set.Ioc 0 t)).prod P by
            simp only [μt, timeMeasure_def, nnvolume_def]]
          exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
            ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ .of_forall fun _ ↦ hs)
        have hE_meas : MeasurableSet E_conv := by
          have hc := hℱ.measurableSet_of_null_at 0 hE_null
          simpa using (ℱ.le 0 _ hc).compl
        have h2 : ∀ᵐ p : ℝ≥0 × Ω ∂μt, p.2 ∈ E_conv :=
          (Measure.ae_prod_iff_ae_ae (hE_meas.preimage measurable_snd)).mpr
            (.of_forall fun _ ↦ hE_ae)
        exact h1.and h2
      have hlim_zero : (0 : ℝ) = ∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂μt := by simp
      rw [hlim_zero]
      refine tendsto_integral_of_dominated_convergence (fun p ↦ (4 * M_r p.1) * (1 : ℝ))
        (fun q ↦ (((brownianIntegrable_sub' (hH_q_bi q i k)
          (hH_r_bi i k)).isStronglyPredictable.mono
          ℱ.predictable_le_prod).aestronglyMeasurable).pow 2)
        hbound_int (fun q ↦ ?_) ?_
      · filter_upwards [hae_pair] with ⟨s, ω⟩ ⟨hs, _⟩
        have hsT : s ≤ T := hs.2.trans ht
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one]
        have hHq_sq : (H_q q i k s ω) ^ 2 ≤ M_r s := by
          dsimp only [H_q, H_full]
          split_ifs with hst
          · have hst' : (s : WithTop ℝ≥0) ≤ τ_q q ω := hst.trans (min_le_right _ _)
            have hYd_le : ‖Yd (q + N_r) s ω‖ ≤ R_r' := by
              dsimp only [Yd]; rw [caratheodoryDelay_apply]
              exact norm_le_of_le_exitBallTime' (hY_cont (q + N_r) ω)
                (by dsimp only [Y, R_r']; rw [caratheodoryApprox_zero]
                    linarith [Nat.cast_nonneg (α := ℝ) r])
                ((WithTop.coe_le_coe.mpr (caratheodoryGridFloor_le T (NSeq (q +
                  N_r)) s)).trans hst')
            rw [caratheodoryTruncSigma_eq_of_norm_le (hYd_le.trans (hRSeq_ge_Rr' q))]
            have h1 : (σ s (Yd (q + N_r) s ω) i k) ^ 2 ≤
                sdeFrobeniusSq (σ s (Yd (q + N_r) s ω)) := by
              rw [sdeFrobeniusSq_def]
              exact (Finset.single_le_sum (f := fun l ↦ (σ s (Yd (q + N_r) s ω) i l) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
                (Finset.single_le_sum (f := fun j ↦ ∑ l : Fin m, (σ s (Yd (q + N_r) s ω) j l) ^ 2)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
            linarith [le_caratheodoryBallSup hreg hsT hYd_le, norm_nonneg (b s (Yd (q + N_r) s ω))]
          · simp [hM_r_nn s hsT]
        have hHr_sq : (H_r i k s ω) ^ 2 ≤ M_r s := by
          dsimp only [H_r, H]
          split_ifs with hst
          · have hXs : ‖X s ω‖ ≤ R_r' := (norm_le_of_le_exitBallTime' (hX_cont ω)
              (by rw [hX0 ω]; dsimp only [R_r]; linarith [Nat.cast_nonneg (α := ℝ) r]) hst).trans
              (by dsimp only [R_r, R_r']; linarith)
            have h1 : (σ s (X s ω) i k) ^ 2 ≤ sdeFrobeniusSq (σ s (X s ω)) := by
              rw [sdeFrobeniusSq_def]
              exact (Finset.single_le_sum (f := fun l ↦ (σ s (X s ω) i l) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
                (Finset.single_le_sum (f := fun j ↦ ∑ l : Fin m, (σ s (X s ω) j l) ^ 2)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
            linarith [le_caratheodoryBallSup hreg hsT hXs, norm_nonneg (b s (X s ω))]
          · simp [hM_r_nn s hsT]
        nlinarith [sq_nonneg (H_q q i k s ω + H_r i k s ω)]
      · filter_upwards [hae_pair] with ⟨s, ω⟩ ⟨hs, hω⟩
        have hsT : s ≤ T := hs.2.trans ht
        by_cases hst : (s : WithTop ℝ≥0) ≤ τ_r ω
        · have hev_exit : ∀ᶠ q in atTop, (s : WithTop ℝ≥0) ≤ τ_q q ω := by
            have hlim_p := (Metric.tendsto_atTop.mp (hlim_tendsto ω hω)) (1 / 2) (by norm_num)
            obtain ⟨Q₀, hQ₀⟩ := hlim_p
            refine Filter.eventually_atTop.mpr ⟨Q₀, fun q hq ↦ ?_⟩
            refine le_of_lt (lt_of_not_ge fun hle ↦ ?_)
            obtain ⟨u, hus, huR⟩ :=
              (exitBallTime_le_iff_of_continuous (hY_cont (q + N_r) ω) s).mp hle
            have huT : u ≤ T := hus.trans hsT
            have hXu : ‖X u ω‖ ≤ R_r := norm_le_of_le_exitBallTime' (hX_cont ω)
              (by rw [hX0 ω]; dsimp only [R_r]; linarith [Nat.cast_nonneg (α := ℝ) r])
              ((WithTop.coe_le_coe.mpr hus).trans hst)
            have hclose : ‖Y (q + N_r) u ω - X u ω‖ < 1 / 2 := by
              have hpt := ContinuousMap.dist_apply_le_dist (f := YPath (q + N_r) ω) (g := limPath ω)
                ⟨u, zero_le, huT⟩
              have heq1 : YPath (q + N_r) ω ⟨u, zero_le, huT⟩ = Y (q + N_r) u ω := rfl
              have heq2 : limPath ω ⟨u, zero_le, huT⟩ = X u ω := by simp [X, min_eq_left huT]
              rw [heq1, heq2, dist_eq_norm] at hpt
              exact hpt.trans_lt (hQ₀ (q + N_r) (by omega))
            have htri : ‖Y (q + N_r) u ω‖ ≤ ‖X u ω‖ + ‖Y (q + N_r) u ω - X u ω‖ := by
              have : Y (q + N_r) u ω = X u ω + (Y (q + N_r) u ω - X u ω) := by abel
              conv_lhs => rw [this]
              exact norm_add_le _ _
            dsimp only [R_r, R_r'] at hXu huR; linarith
          have hσ_lim : Tendsto (fun q ↦ σ s (Yd (q + N_r) s ω) i k) atTop (𝓝 (σ s (X s ω) i k)) :=
            (((continuous_apply k).comp ((continuous_apply i).comp
              (hreg.continuous_sigma s hsT))).tendsto (X s ω)).comp
              ((hYd_tendsto ω hω s hsT).comp (tendsto_add_atTop_nat N_r))
          have hsq_lim : Tendsto (fun q ↦ (σ s (Yd (q + N_r) s ω) i k - σ s (X s ω) i k) ^ 2)
              atTop (𝓝 0) := by
            have := (hσ_lim.sub (tendsto_const_nhds (x := σ s (X s ω) i k))).pow 2
            simpa using this
          refine hsq_lim.congr' (hev_exit.mono fun q hq ↦ ?_)
          have hσq_le : (s : WithTop ℝ≥0) ≤ σ_q q ω := le_min hst hq
          have hYd_le : ‖Yd (q + N_r) s ω‖ ≤ R_r' := by
            dsimp only [Yd]; rw [caratheodoryDelay_apply]
            exact norm_le_of_le_exitBallTime' (hY_cont (q + N_r) ω)
              (by dsimp only [Y, R_r']; rw [caratheodoryApprox_zero]
                  linarith [Nat.cast_nonneg (α := ℝ) r])
              ((WithTop.coe_le_coe.mpr (caratheodoryGridFloor_le T (NSeq (q + N_r)) s)).trans hq)
          simp only [H_q, H_full, H_r, H, ite_eq_left hσq_le, ite_eq_left hsT, ite_eq_left hst,
            caratheodoryTruncSigma_eq_of_norm_le (hYd_le.trans (hRSeq_ge_Rr' q))]
        · refine tendsto_const_nhds.congr fun q ↦ ?_
          have hnot : ¬ (s : WithTop ℝ≥0) ≤ σ_q q ω := fun h ↦ hst (h.trans (min_le_left _ _))
          dsimp only [H_q, H_r]
          rw [ite_eq_right hnot, ite_eq_right hst]; ring
    let sumErr : ℕ → Ω → ℝ := fun q ω ↦ ∑ i : Fin d, ∑ k : Fin m,
      ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_q q i k) t ω -
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) t ω) ^ 2
    have hinner_int : ∀ q i, Integrable (fun ω ↦ ∑ k : Fin m,
        ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_q q i k) t ω -
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) t ω) ^ 2) P := fun q i ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        (((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral
          (hB_cont k) (hH_q_bi q i k) t).sub
          ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hB_cont k)
            (hH_r_bi i k) t)).integrable_sq
    have hsum_int : ∀ q, Integrable (sumErr q) P := fun q ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hinner_int q i
    have hsum_lim : Tendsto (fun q ↦ ∫ ω, sumErr q ω ∂P) atTop (𝓝 0) := by
      have heq : ∀ q, ∫ ω, sumErr q ω ∂P = ∑ i : Fin d, ∑ k : Fin m,
          ∫ ω, ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_q q i k) t ω -
            (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) t ω) ^ 2 ∂P := fun q ↦ by
        dsimp only [sumErr]
        rw [integral_finsetSum Finset.univ fun i _ ↦ hinner_int q i]
        refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun k _ ↦
          (((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hB_cont k)
            (hH_q_bi q i k) t).sub
            ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hB_cont k)
              (hH_r_bi i k) t)).integrable_sq
      simp_rw [heq]
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun k _ ↦ hL2_conv i k
    obtain ⟨φ, hφ_strict, hφ_ae⟩ := exists_subseq_ae_tendsto_zero_of_integral_nonneg
      (fun q ω ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hsum_int hsum_lim
    have hstop_approx : ∀ q i k,
        stoppedProcess ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_full q i k)) (σ_q q)
          ≡ᵐ[P] (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_q q i k) := fun q i k ↦
      (hB.coord_isFilteredPreBrownianReal k).stoppedProcess_itoIntegral_indist (hB_cont k)
        (hH_full_bi q i k) (hσ_q_st q)
    have hstop_lim : ∀ i k,
        stoppedProcess ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H i k)) τ_r
          ≡ᵐ[P] (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) := fun i k ↦
      (hB.coord_isFilteredPreBrownianReal k).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (hB_cont k) (hH_lbi i k) hτ_r_st (hH_r_bi i k)
    filter_upwards [hE_ae, hφ_ae,
      ae_all_iff.mpr fun q ↦ caratheodoryApprox_ae_eq hℱ hB hB_cont hT hreg
        (hRSeq_pos (φ q + N_r)).le (hball (RSeq (φ q + N_r)) (hRSeq_pos (φ q + N_r))) x₀
        (hNSeq_pos (φ q + N_r)),
      ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
        (hstop_approx (φ q) i k).ae_eq_eval t,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ (hstop_lim i k).ae_eq_eval t]
      with ω hω hφω happrox hstop_a hstop_l hT_lt i
    have hev_T_lt : ∀ᶠ q in atTop, (T : WithTop ℝ≥0) < τ_q (φ q) ω := by
      obtain ⟨Q₀, hQ₀⟩ := (Metric.tendsto_atTop.mp (hlim_tendsto ω hω)) (1 / 2) (by norm_num)
      refine Filter.eventually_atTop.mpr ⟨Q₀, fun q hq ↦ lt_of_not_ge fun hle ↦ ?_⟩
      obtain ⟨u, huT, huR⟩ := (exitBallTime_le_iff_of_continuous (hY_cont (φ q + N_r) ω) T).mp hle
      have hXu : ‖X u ω‖ ≤ R_r := norm_le_of_le_exitBallTime' (hX_cont ω)
        (by rw [hX0 ω]; dsimp only [R_r]; linarith [Nat.cast_nonneg (α := ℝ) r])
        ((WithTop.coe_le_coe.mpr huT).trans hT_lt.le)
      have hclose : ‖Y (φ q + N_r) u ω - X u ω‖ < 1 / 2 := by
        have hpt := ContinuousMap.dist_apply_le_dist (f := YPath (φ q + N_r) ω) (g := limPath ω)
          ⟨u, zero_le, huT⟩
        have heq1 : YPath (φ q + N_r) ω ⟨u, zero_le, huT⟩ = Y (φ q + N_r) u ω := rfl
        have heq2 : limPath ω ⟨u, zero_le, huT⟩ = X u ω := by simp [X, min_eq_left huT]
        rw [heq1, heq2, dist_eq_norm] at hpt
        exact hpt.trans_lt (hQ₀ (φ q + N_r)
          (hq.trans ((hφ_strict.id_le q).trans (Nat.le_add_right _ _))))
      have htri : ‖Y (φ q + N_r) u ω‖ ≤ ‖X u ω‖ + ‖Y (φ q + N_r) u ω - X u ω‖ := by
        have : Y (φ q + N_r) u ω = X u ω + (Y (φ q + N_r) u ω - X u ω) := by abel
        conv_lhs => rw [this]
        exact norm_add_le _ _
      dsimp only [R_r, R_r'] at hXu huR; linarith
    have hlhs_lim : Tendsto (fun q ↦ Y (φ q + N_r) t ω i) atTop (𝓝 (X t ω i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (X t ω)).comp
        ((hX_tendsto ω hω t ht).comp ((tendsto_add_atTop_nat N_r).comp hφ_strict.tendsto_atTop))
    have hdrift_lim : Tendsto (fun q ↦ ∫ s in Set.Icc 0 t,
        caratheodoryTruncDrift (RSeq (φ q + N_r)) b s (Yd (φ q + N_r) s ω) i ∂nnvolume)
        atTop (𝓝 (∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume)) := by
      have hsub_dom : IntegrableOn M_r (Set.Icc 0 t) nnvolume :=
        hM_r_int.mono_set (Set.Icc_subset_Icc_right ht)
      obtain ⟨Q₁, hQ₁⟩ := Filter.eventually_atTop.mp hev_T_lt
      suffices hsh : Tendsto (fun q ↦ ∫ s in Set.Icc 0 t,
          caratheodoryTruncDrift (RSeq (φ (q + Q₁) + N_r)) b s (Yd (φ (q + Q₁) + N_r) s ω) i
          ∂nnvolume) atTop (𝓝 (∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume)) from
        (tendsto_add_atTop_iff_nat Q₁).mp hsh
      refine tendsto_integral_of_dominated_convergence M_r (fun q ↦ ?_) hsub_dom (fun q ↦ ?_) ?_
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
          (ae_integrable_drift_caratheodoryDelay hB hT hreg (hRSeq_pos (φ (q + Q₁) + N_r)).le
            (hball (RSeq (φ (q + Q₁) + N_r)) (hRSeq_pos (φ (q + Q₁) + N_r))) x₀
            (hNSeq_pos (φ (q + Q₁) + N_r)) ω)).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Set.Icc_subset_Icc_right ht) le_rfl)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hsT : s ≤ T := hs.2.trans ht
        have hYd_le : ‖Yd (φ (q + Q₁) + N_r) s ω‖ ≤ R_r' := by
          dsimp only [Yd]; rw [caratheodoryDelay_apply]
          exact norm_le_of_le_exitBallTime' (hY_cont (φ (q + Q₁) + N_r) ω)
            (by dsimp only [Y, R_r']; rw [caratheodoryApprox_zero]
                linarith [Nat.cast_nonneg (α := ℝ) r])
            ((WithTop.coe_le_coe.mpr ((caratheodoryGridFloor_le T (NSeq (φ (q + Q₁) + N_r)) s).trans
              hsT)).trans (hQ₁ (q + Q₁) (Nat.le_add_left _ _)).le)
        rw [caratheodoryTruncDrift_eq_of_norm_le (hYd_le.trans (hRSeq_ge_Rr' (φ (q + Q₁))))]
        have hcoord : ‖b s (Yd (φ (q + Q₁) + N_r) s ω) i‖ ≤ ‖b s (Yd (φ (q + Q₁) + N_r) s ω)‖ :=
          PiLp.norm_apply_le _ i
        linarith [le_caratheodoryBallSup hreg hsT hYd_le,
          sdeFrobeniusSq_nonneg (σ s (Yd (φ (q + Q₁) + N_r) s ω))]
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hsT : s ≤ T := hs.2.trans ht
        have heq_f : ∀ q, caratheodoryTruncDrift (RSeq (φ (q + Q₁) + N_r)) b s
            (Yd (φ (q + Q₁) + N_r) s ω) i = b s (Yd (φ (q + Q₁) + N_r) s ω) i := fun q ↦ by
          have hYd_le : ‖Yd (φ (q + Q₁) + N_r) s ω‖ ≤ R_r' := by
            dsimp only [Yd]; rw [caratheodoryDelay_apply]
            exact norm_le_of_le_exitBallTime' (hY_cont (φ (q + Q₁) + N_r) ω)
              (by dsimp only [Y, R_r']; rw [caratheodoryApprox_zero]
                  linarith [Nat.cast_nonneg (α := ℝ) r])
              ((WithTop.coe_le_coe.mpr
                ((caratheodoryGridFloor_le T (NSeq (φ (q + Q₁) + N_r)) s).trans hsT)).trans
                (hQ₁ (q + Q₁) (Nat.le_add_left _ _)).le)
          rw [caratheodoryTruncDrift_eq_of_norm_le (hYd_le.trans (hRSeq_ge_Rr' (φ (q + Q₁))))]
        simp_rw [heq_f]
        exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (hreg.continuous_b s hsT)).tendsto (X s ω)).comp
          ((hYd_tendsto ω hω s hsT).comp ((tendsto_add_atTop_nat N_r).comp
            (hφ_strict.tendsto_atTop.comp (tendsto_add_atTop_nat Q₁))))
    have hmart_lim : Tendsto (fun q ↦ ∑ k : Fin m,
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_full (φ q) i k) t ω)
        atTop (𝓝 (∑ k : Fin m,
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H i k) t ω)) := by
      refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
      have hsq_k : Tendsto (fun q ↦
          ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_q (φ q) i k) t ω -
            (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) t ω) ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun q ↦
          (Finset.single_le_sum (f := fun l ↦
            ((hB.coord_isFilteredPreBrownianReal l).itoIntegral (H_q (φ q) i l) t ω -
              (hB.coord_isFilteredPreBrownianReal l).itoIntegral (H_r i l) t ω) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun j ↦ ∑ l : Fin m,
            ((hB.coord_isFilteredPreBrownianReal l).itoIntegral (H_q (φ q) j l) t ω -
              (hB.coord_isFilteredPreBrownianReal l).itoIntegral (H_r j l) t ω) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))) hφω
      have hlim_q : Tendsto (fun q ↦
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_q (φ q) i k) t ω)
          atTop (𝓝 ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) t ω)) := by
        rw [Metric.tendsto_atTop] at hsq_k ⊢
        intro ε hε
        obtain ⟨Q, hQ⟩ := hsq_k (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨Q, fun q hq ↦ ?_⟩
        have h1 := hQ q hq
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
        rw [Real.dist_eq, ← abs_of_pos hε, ← sq_lt_sq]
        exact h1
      have hHr_eq : (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_r i k) t ω =
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H i k) t ω := by
        have h1 := hstop_l i k
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht).trans hT_lt.le)] at h1
        exact h1.symm
      rw [hHr_eq] at hlim_q
      refine hlim_q.congr' (hev_T_lt.mono fun q hq ↦ ?_)
      have h1 := hstop_a q i k
      have hle_σ : (t : WithTop ℝ≥0) ≤ σ_q (φ q) ω :=
        le_min ((WithTop.coe_le_coe.mpr ht).trans hT_lt.le)
          ((WithTop.coe_le_coe.mpr ht).trans hq.le)
      rw [stoppedProcess_eq_of_le hle_σ] at h1
      exact h1.symm
    have hrhs_lim : Tendsto (fun q ↦ x₀ i +
        (∫ s in Set.Icc 0 t,
          caratheodoryTruncDrift (RSeq (φ q + N_r)) b s (Yd (φ q + N_r) s ω) i ∂nnvolume) +
        ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_full (φ q) i k) t ω)
        atTop (𝓝 (x₀ i + (∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume) +
          ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H i k) t ω)) :=
      (tendsto_const_nhds.add hdrift_lim).add hmart_lim
    have heq_q : ∀ q, Y (φ q + N_r) t ω i = x₀ i +
        (∫ s in Set.Icc 0 t,
          caratheodoryTruncDrift (RSeq (φ q + N_r)) b s (Yd (φ q + N_r) s ω) i ∂nnvolume) +
        ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_full (φ q) i k) t ω :=
      fun q ↦ happrox q t ht i
    exact tendsto_nhds_unique (hlhs_lim.congr heq_q) hrhs_lim
  -- Step 5: Remove localization and extend simultaneously to all `t ≤ T`
  have hfix : ∀ (t : ℝ≥0) (_ : t ≤ T) (i : Fin d),
      (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ x₀ i + (∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume) +
        ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H i k) t ω := by
    intro t ht i
    filter_upwards [ae_all_iff.mpr fun r ↦ hfixed_time t ht r] with ω hω
    obtain ⟨r, hr⟩ := exists_nat_lt_exitBallTime hX_cont x₀ T ω
    exact hω r hr i
  have hae_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
      X t ω i = x₀ i + (∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume) +
        ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H i k) t ω := by
    have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T,
        X t ω i = x₀ i + (∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume) +
          ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H i k) t ω := by
      intro i
      refine ae_forall_Iic_of_rat_and_T
        (.of_forall fun ω ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (hX_cont ω)).continuousOn)
        ?_ (hfix T le_rfl i) (hfix 0 zero_le i)
        (fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2) i)
      filter_upwards [ae_all_iff.mpr fun k ↦
          (hB.coord_isFilteredPreBrownianReal k).ae_continuous_localItoIntegral (hB_cont k)
            (hH_lbi i k)] with ω hMcont
      have hdrift_cont : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Set.Icc 0 t, b s (X s ω) i ∂nnvolume)
          (Set.Icc 0 T) := by
        have hIoc_cont : Continuous (fun t : ℝ≥0 ↦
            ∫ s in Set.Ioc 0 t, (if s ≤ T then b s (X s ω) i else 0) ∂nnvolume) := by
          refine continuous_integral_Ioc_of_forall_integrable fun S ↦ ?_
          have hfun : (fun s : ℝ≥0 ↦ if s ≤ T then b s (X s ω) i else 0) =
              (Set.Iic T).indicator (fun s ↦ b s (X s ω) i) := by ext s; simp [Set.indicator]
          rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Iic,
            IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
          exact IntegrableOn.mono_set
            ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hX_drift_int ω))
            fun s hs ↦ ⟨zero_le, hs.1⟩
        exact hIoc_cont.continuousOn.congr fun t ht ↦ by
          rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := nnvolume) (a := (0 : ℝ≥0)) (b := t))]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
            (ite_eq_left (hs.2.trans ht.2)).symm
      exact (continuousOn_const.add hdrift_cont).add
        (continuousOn_finsetSum Finset.univ fun k _ ↦ (hMcont k).continuousOn)
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω t ht i
    exact hω i t ht
  exact ⟨X, hX_ad, hX_cont, .of_forall hX_drift_int, hH_lbi, hae_eq⟩

end PaperLib.ProbabilityTheory
