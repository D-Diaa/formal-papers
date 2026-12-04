module

public import PaperLib.Probability.MarkovProcess.MarkovAveraging.Product
public import PaperLib.Probability.MarkovProcess.MarkovAveraging.DrivenSol
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.ODE.Gronwall

/-!
# Quantitative Stochastic Averaging and Circle Brownian / Multi-Delay Witnesses

This module proves quantitative convergence in probability
(`tendsto_prob_sSup_norm_sub_drivenRetardedSol_family`,
`tendsto_prob_sSup_norm_sub_drivenRetardedSol`, and
`tendsto_prob_sup_norm_sub_drivenRetardedSol`) for fast-varying Markovian averaging of driven
retarded functional differential equations in finite-dimensional Banach spaces, constructs the
circle Brownian semigroup and process via Wiener path gluing and Doeblin minorization, and supplies
positive, multi-delay product, and sharpness witnesses.

## Main declarations

* `ProbabilityTheory.averagedField`, `ProbabilityTheory.isRetardedLipschitz_averagedField`:
  stationary-averaged vector field and inheritance of `ODE.IsRetardedLipschitz`.
* `ProbabilityTheory.tendsto_prob_sSup_norm_sub_drivenRetardedSol_family`,
  `ProbabilityTheory.tendsto_prob_sSup_norm_sub_drivenRetardedSol`,
  `ProbabilityTheory.tendsto_prob_sup_norm_sub_drivenRetardedSol`: convergence in probability of
  uniform path errors on `[0, T]` as the fast time-scale rate `c → ∞`.
* `ProbabilityTheory.circleBrownianSemigroup`,
  `ProbabilityTheory.isMarkovSemigroup_circleBrownianSemigroup`,
  `ProbabilityTheory.invariant_haarAddCircle_circleBrownianSemigroup`,
  `ProbabilityTheory.isDoeblinMinorized_circleBrownianSemigroup`,
  `ProbabilityTheory.tvDist_circleBrownianSemigroup_exp_decay`,
  `ProbabilityTheory.circleBrownianProcess`,
  `ProbabilityTheory.isMarkovTwoTimeProcess_circleBrownianProcess`: circle Brownian Markov
  semigroup, uniform Haar invariance, Doeblin minorization, exponential TV mixing, and two-time
  Markovianity under `canonicalWienerMeasure`.
* `ProbabilityTheory.exists_drivenRetardedSol_circleBrownian_witness`,
  `ProbabilityTheory.exists_multiDelay_product_averaging_witness`,
  `ProbabilityTheory.not_tendsto_drivenRetardedSol_wrong_fbar`,
  `ProbabilityTheory.not_tendsto_drivenRetardedSol_nonergodic_bool`: positive, multi-delay product,
  and sharpness witnesses.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ODE Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Quantitative Stochastic Averaging in Probability -/

section AveragingField

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stationary averaged retarded vector field `φ ↦ ∫ s, f φ s ∂π`. -/
def averagedField [MeasurableSpace S] (f : (ℝ → E) → S → E) (π : Measure S)
    (φ : ℝ → E) : E :=
  ∫ s, f φ s ∂π

/-- Definitional unfolding of `ProbabilityTheory.averagedField`. -/
theorem averagedField_def [MeasurableSpace S] (f : (ℝ → E) → S → E) (π : Measure S)
    (φ : ℝ → E) :
    averagedField f π φ = ∫ s, f φ s ∂π := rfl

section Integrability

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace S]

omit [NormedSpace ℝ E] in
/-- Under `IsDrivenRetardedLipschitz` and a finite measure `π`, `s ↦ f φ s` is Bochner integrable
for every continuous history `φ` on `Icc (-τ) 0`. -/
theorem IsDrivenRetardedLipschitz.integrable_eval {f : (ℝ → E) → S → E} {τ L : ℝ}
    (hf : IsDrivenRetardedLipschitz f τ L) {π : Measure S} [IsFiniteMeasure π]
    {φ : ℝ → E} (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    Integrable (fun s ↦ f φ s) π := by
  obtain ⟨M₀, _, hgrow⟩ := hf.linear_growth
  refine Integrable.of_bound (hf.measurable_eval hφ).stronglyMeasurable.aestronglyMeasurable
    (M₀ + L * historySupNorm τ φ) (ae_of_all _ fun s ↦ ?_)
  exact hgrow s φ hφ

/-- A stationary averaged field inherits `ODE.IsRetardedLipschitz` with the same delay `τ` and
Lipschitz constant `L`. -/
theorem isRetardedLipschitz_averagedField {f : (ℝ → E) → S → E} {τ L : ℝ}
    (hf : IsDrivenRetardedLipschitz f τ L) {π : Measure S} [IsProbabilityMeasure π] :
    ODE.IsRetardedLipschitz (averagedField f π) τ L := by
  refine ⟨hf.nonneg, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  have h1 := hf.integrable_eval (π := π) hφ₁
  have h2 := hf.integrable_eval (π := π) hφ₂
  have hsub : averagedField f π φ₁ - averagedField f π φ₂ = ∫ s, (f φ₁ s - f φ₂ s) ∂π := by
    simp only [averagedField]
    exact (integral_sub h1 h2).symm
  rw [hsub]
  refine (norm_integral_le_of_norm_le_const (C := L * historySupNorm τ (φ₁ - φ₂))
    (ae_of_all _ fun s ↦ hf.norm_sub_le s hφ₁ hφ₂)).trans ?_
  simp [Measure.real]

end Integrability

end AveragingField

section AveragingInProbability

private lemma exists_delta_historySupNorm_sub_le_Icc {E : Type*} [NormedAddCommGroup E]
    {τ T ε : ℝ} {x : ℝ → E} (hτ : 0 ≤ τ) (hx : ContinuousOn x (Icc (-τ) T)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, dist s₁ s₂ < δ →
      historySupNorm τ (historySegment x s₁ - historySegment x s₂) ≤ ε := by
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hx) ε hε
  refine ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hdist ↦ historySupNorm_le_of_forall_le hτ fun θ hθ ↦ ?_⟩
  change ‖x (s₁ + θ) - x (s₂ + θ)‖ ≤ ε; rw [← dist_eq_norm]
  exact (huc (s₁ + θ) ⟨by linarith [hs₁.1, hθ.1], by linarith [hs₁.2, hθ.2]⟩
    (s₂ + θ) ⟨by linarith [hs₂.1, hθ.1], by linarith [hs₂.2, hθ.2]⟩
    (by simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hdist)).le

private lemma continuousOn_historySegment_Icc' {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} {τ T s : ℝ} (hx : ContinuousOn x (Icc (-τ) T)) (hs : s ∈ Icc 0 T) :
    ContinuousOn (historySegment x s) (Icc (-τ) 0) :=
  continuousOn_historySegment_of_continuousOn hx
    fun _ hθ ↦ ⟨by linarith [hs.1, hθ.1], by linarith [hs.2, hθ.2]⟩

private lemma continuousOn_historySegment_Ici' {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} {τ s : ℝ} (hx : ContinuousOn x (Ici (-τ))) (hs : 0 ≤ s) :
    ContinuousOn (historySegment x s) (Icc (-τ) 0) :=
  continuousOn_historySegment_of_continuousOn hx fun _ hθ ↦ by
    simp only [mem_Ici]; linarith [hθ.1]

private lemma partition_intervalIntegral_split {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {T : ℝ} (hg : ∀ s ∈ Icc 0 T, IntervalIntegrable g volume 0 s)
    {t : ℕ → ℝ} (ht0 : t 0 = 0) {k : ℕ} (ht_mem : ∀ i ≤ k, t i ∈ Icc 0 T)
    {u : ℝ} (hu : u ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..u, g s =
      (∑ i ∈ Finset.range k, ∫ s in (t i)..(t (i + 1)), g s) + ∫ s in (t k)..u, g s := by
  induction k with
  | zero => simp [ht0]
  | succ k ih =>
    have hprev := ih fun i hi ↦ ht_mem i (Nat.le_succ_of_le hi)
    rw [hprev, Finset.sum_range_succ, add_assoc]
    congr 1
    have h1 : IntervalIntegrable g volume (t k) (t (k + 1)) :=
      (hg (t k) (ht_mem k (Nat.le_succ k))).symm.trans (hg (t (k + 1)) (ht_mem (k + 1) le_rfl))
    have h2 : IntervalIntegrable g volume (t (k + 1)) u :=
      (hg (t (k + 1)) (ht_mem (k + 1) le_rfl)).symm.trans (hg u hu)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

/-- **Quantitative stochastic averaging in probability for rate-indexed process families** on
finite-dimensional Banach spaces: if for every `c > 0`, `Z c` is a Markov two-time process for the
common semigroup `P` with exponential total-variation convergence `(Γ, γ)` to `π`, `f` is driven
history-Lipschitz, `fbar` matches the stationary `π`-average on continuous histories, `x c ω`
solves `x'(t) = f(x_t, Z c (c t))`, and `y` solves `y'(t) = fbar(y_t)`, then
`sup_{t ∈ [0, T]} ‖x c ω t - y t‖ → 0` in probability as `c → ∞`. -/
theorem tendsto_prob_sSup_norm_sub_drivenRetardedSol_family
    {E Ω S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {P : ℝ → Kernel S S} {π : Measure S} {Z : ℝ → ℝ → Ω → S}
    (hP : IsMarkovSemigroup P) [IsProbabilityMeasure π]
    {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ)
    (hdecay : ∀ t ≥ 0, ∀ s : S, tvDist (P t s) π ≤ Γ * Real.exp (-γ * t))
    (hZ : ∀ c > 0, IsMarkovTwoTimeProcess μ P (Z c))
    {τ L T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {f : (ℝ → E) → S → E} {fbar : (ℝ → E) → E} {φ : ℝ → E}
    (hf : IsDrivenRetardedLipschitz f τ L)
    (havg : ∀ ψ : ℝ → E, ContinuousOn ψ (Icc (-τ) 0) → fbar ψ = ∫ s, f ψ s ∂π)
    {x : ℝ → Ω → ℝ → E} {y : ℝ → E}
    (hx : ∀ c > 0, ∀ ω : Ω, IsDrivenRetardedSol τ f (fun s ↦ Z c (c * s) ω) φ (x c ω))
    (hy : ODE.IsGlobalRetardedSol τ fbar φ y)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun c : ℝ ↦ μ.real {ω | ε ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T)})
      atTop (𝓝 0) := by
  have := (hZ 1 one_pos).isProbabilityMeasure
  rcases hT.eq_or_lt with rfl | hTpos
  · have hzero : ∀ c > 0,
        {ω | ε ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc (0 : ℝ) 0)} = ∅ := fun c hc ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hx0 : x c ω 0 = φ 0 := (hx c hc ω).apply_zero hτ
      have hy0 : y 0 = φ 0 := hy.apply_zero hτ
      have himg : (fun t ↦ ‖x c ω t - y t‖) '' Icc (0 : ℝ) 0 = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨t, ht, hr⟩ ↦ by
          rw [← hr, le_antisymm ht.2 ht.1, hx0, hy0, sub_self, norm_zero],
          fun hr ↦ ⟨0, ⟨le_rfl, le_rfl⟩, by simp [hx0, hy0, hr]⟩⟩
      rw [himg, csSup_singleton]; exact hε
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun c hc ↦ ?_)
    dsimp only; rw [hzero c hc, measureReal_empty]
  rcases subsingleton_or_nontrivial E with _ | _
  · have hzero : ∀ c > 0,
        {ω | ε ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T)} = ∅ := fun c hc ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have himg : (fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨t, _, ht⟩ ↦ by
          rw [← ht, Subsingleton.elim (x c ω t) (y t), sub_self, norm_zero],
          fun hr ↦ ⟨0, ⟨le_rfl, hTpos.le⟩, by
            rw [Subsingleton.elim (x c ω 0) (y 0), sub_self, norm_zero, hr]⟩⟩
      rw [himg, csSup_singleton]; exact hε
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun c hc ↦ ?_)
    dsimp only; rw [hzero c hc, measureReal_empty]
  have hfbar_lip : ODE.IsRetardedLipschitz fbar τ L := by
    refine ⟨hf.nonneg, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
    rw [havg ψ₁ hψ₁, havg ψ₂ hψ₂]
    exact (isRetardedLipschitz_averagedField hf (π := π)).norm_sub_le hψ₁ hψ₂
  have hy_int : ∀ t ≥ 0, y t = φ 0 + ∫ s in (0 : ℝ)..t, fbar (historySegment y s) :=
    fun t ht ↦ ((ODE.isGlobalRetardedSol_iff_integral hτ hfbar_lip hy.continuousOn).mp hy).2 t ht
  have hy_cont_Icc : ContinuousOn y (Icc (-τ) T) := hy.continuousOn.mono Icc_subset_Ici_self
  have hfbar_cont_Icc : ContinuousOn (fun s ↦ fbar (historySegment y s)) (Icc 0 T) :=
    hfbar_lip.continuousOn_historySegment hτ hy_cont_Icc
  let C_exp : ℝ := Real.exp (L * T)
  have hC_exp_pos : 0 < C_exp := Real.exp_pos _
  let δ₁ : ℝ := ε / (4 * C_exp * (2 * L * T + 1))
  have hδ₁_pos : 0 < δ₁ := by
    have := hf.nonneg
    positivity
  obtain ⟨δ, hδ_pos, huc_y⟩ := exists_delta_historySupNorm_sub_le_Icc hτ hy_cont_Icc hδ₁_pos
  obtain ⟨M₀, hM₀, hgrow⟩ := hf.linear_growth
  let M_sup : ℝ := sSup ((fun s ↦ historySupNorm τ (historySegment y s)) '' Icc 0 T)
  have hM_sup_bdd : BddAbove ((fun s ↦ historySupNorm τ (historySegment y s)) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image (continuousOn_historySupNorm_historySegment hτ hy_cont_Icc)
  have hM_sup_nn : 0 ≤ M_sup :=
    (historySupNorm_nonneg _ _).trans (le_csSup hM_sup_bdd ⟨0, ⟨le_rfl, hTpos.le⟩, rfl⟩)
  let M_y : ℝ := M₀ + L * M_sup + 1
  have hM_y_pos : 0 < M_y := by
    have := hf.nonneg
    positivity
  have hy_bdd : ∀ s ∈ Icc 0 T, ∀ z : S, ‖f (historySegment y s) z‖ ≤ M_y := by
    intro s hs z
    have hs_le : historySupNorm τ (historySegment y s) ≤ M_sup := le_csSup hM_sup_bdd ⟨s, hs, rfl⟩
    have := hf.nonneg
    calc ‖f (historySegment y s) z‖
        ≤ M₀ + L * historySupNorm τ (historySegment y s) :=
          hgrow z (historySegment y s) (continuousOn_historySegment_Icc' hy_cont_Icc hs)
      _ ≤ M₀ + L * M_sup := by gcongr
      _ ≤ M_y := by dsimp [M_y]; linarith
  have hfbar_bdd : ∀ s ∈ Icc 0 T, ‖fbar (historySegment y s)‖ ≤ M_y := by
    intro s hs
    rw [havg _ (continuousOn_historySegment_Icc' hy_cont_Icc hs)]
    simpa [Measure.real] using
      norm_integral_le_of_norm_le_const (μ := π) (ae_of_all _ fun z ↦ hy_bdd s hs z)
  let thresh : ℝ := min (δ / T) (ε / (4 * C_exp * (2 * M_y) * T + 1))
  have hthresh_pos : 0 < thresh := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hthresh_pos
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_cast : (N : ℝ) = (N₀ : ℝ) + 1 := by simp [N]
  have hTN_lt_δ : T / (N : ℝ) < δ := by
    have h1 : 1 / (N : ℝ) < δ / T := by rw [hN_cast]; exact hN₀.trans_le (min_le_left _ _)
    rw [div_lt_div_iff₀ hN_pos hTpos] at h1
    rw [div_lt_iff₀ hN_pos]
    linarith
  have hTN_rem : C_exp * (2 * M_y * (T / (N : ℝ))) < ε / 4 := by
    have h1 : 1 / (N : ℝ) < ε / (4 * C_exp * (2 * M_y) * T + 1) := by
      rw [hN_cast]; exact hN₀.trans_le (min_le_right _ _)
    have h2 : (4 * C_exp * (2 * M_y) * T + 1) < (N : ℝ) * ε := by
      have := (div_lt_div_iff₀ hN_pos (by positivity)).mp h1
      linarith
    have h3 : 4 * C_exp * (2 * M_y) * T < (N : ℝ) * ε := by linarith
    rw [show C_exp * (2 * M_y * (T / (N : ℝ))) = (4 * C_exp * (2 * M_y) * T) / (4 * (N : ℝ)) by
      ring, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let t (i : ℕ) : ℝ := (i : ℝ) * T / (N : ℝ)
  have ht0 : t 0 = 0 := by simp [t]
  have ht_mem : ∀ i ≤ N, t i ∈ Icc 0 T := fun i hi ↦ by
    refine ⟨by dsimp [t]; positivity, ?_⟩
    dsimp [t]
    rw [div_le_iff₀ hN_pos]
    have hiR : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    nlinarith
  have ht_step : ∀ i : ℕ, t (i + 1) - t i = T / (N : ℝ) := fun i ↦ by
    dsimp [t]; push_cast; ring
  have ht_mono : ∀ i : ℕ, t i ≤ t (i + 1) := fun i ↦ by
    have := ht_step i
    have hpos : 0 ≤ T / (N : ℝ) := by positivity
    linarith
  let B := Module.finBasis ℝ E
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let coordCLM (j : Fin d) : E →L[ℝ] ℝ := (B.coord j).toContinuousLinearMap
  let F_obs (i : Fin N) (j : Fin d) (z : S) : ℝ :=
    coordCLM j (f (historySegment y (t i)) z - fbar (historySegment y (t i)))
  have hF_meas : ∀ (i : Fin N) (j : Fin d), Measurable (F_obs i j) := fun i j ↦
    (coordCLM j).continuous.measurable.comp
      ((hf.measurable_eval (continuousOn_historySegment_Icc' hy_cont_Icc
        (ht_mem i i.2.le))).sub measurable_const)
  let M_obs (j : Fin d) : ℝ := ‖coordCLM j‖ * (2 * M_y)
  have hM_obs_nn : ∀ j, 0 ≤ M_obs j := fun j ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hF_bdd : ∀ (i : Fin N) (j : Fin d) (z : S), |F_obs i j z| ≤ M_obs j := fun i j z ↦ by
    have hnorm : ‖f (historySegment y (t i)) z - fbar (historySegment y (t i))‖ ≤ 2 * M_y :=
      (norm_sub_le _ _).trans <| by
        linarith [hy_bdd (t i) (ht_mem i i.2.le) z, hfbar_bdd (t i) (ht_mem i i.2.le)]
    calc |F_obs i j z|
        = ‖coordCLM j (f (historySegment y (t i)) z - fbar (historySegment y (t i)))‖ := rfl
      _ ≤ ‖coordCLM j‖ * ‖f (historySegment y (t i)) z - fbar (historySegment y (t i))‖ :=
          (coordCLM j).le_opNorm _
      _ ≤ ‖coordCLM j‖ * (2 * M_y) := by gcongr
  have hF_mean : ∀ (i : Fin N) (j : Fin d), ∫ z, F_obs i j z ∂π = 0 := fun i j ↦ by
    have hint : Integrable
        (fun z ↦ f (historySegment y (t i)) z - fbar (historySegment y (t i))) π :=
      (hf.integrable_eval (continuousOn_historySegment_Icc' hy_cont_Icc (ht_mem i i.2.le))).sub
        (integrable_const _)
    have hcomm := (coordCLM j).integral_comp_comm hint
    change ∫ z, coordCLM j (f (historySegment y (t i)) z - fbar (historySegment y (t i))) ∂π = 0
    rw [hcomm, integral_sub
      (hf.integrable_eval (continuousOn_historySegment_Icc' hy_cont_Icc (ht_mem i i.2.le)))
      (integrable_const _),
      havg _ (continuousOn_historySegment_Icc' hy_cont_Icc (ht_mem i i.2.le))]
    simp
  have hB_pos : ∀ j : Fin d, 0 < ‖B j‖ := fun j ↦ norm_pos_iff.mpr (B.ne_zero j)
  let η (j : Fin d) : ℝ := ε / (2 * C_exp * (N : ℝ) * (d : ℝ) * ‖B j‖)
  have hη_pos : ∀ j : Fin d, 0 < η j := fun j ↦ by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have := hB_pos j; positivity
  have hsubset : ∀ c > 0,
      {ω | ε ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T)} ⊆
        ⋃ i : Fin N, ⋃ j : Fin d,
          {ω | η j ≤ |∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)|} := by
    intro c hc ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    let g_err (s : ℝ) : E := f (historySegment y s) (Z c (c * s) ω) - fbar (historySegment y s)
    have hz_meas : Measurable (fun s ↦ Z c (c * s) ω) :=
      (hZ c hc).measurable_uncurry.comp
        ((measurable_const.mul measurable_id).prodMk measurable_const)
    have hg_int : ∀ s ∈ Icc 0 T, IntervalIntegrable g_err volume 0 s := fun s hs ↦
      (hf.intervalIntegrable_historySegment hτ hT hy_cont_Icc hz_meas hs).sub
        ((hfbar_cont_Icc.mono (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2)).intervalIntegrable)
    have hfrozen_bound : ∀ i : Fin N,
        ‖∫ s in (t i)..(t (i + 1)),
            (f (historySegment y (t i)) (Z c (c * s) ω) - fbar (historySegment y (t i)))‖ <
          ε / (2 * C_exp * (N : ℝ)) := fun i ↦ by
      let v : E := ∫ s in (t i)..(t (i + 1)),
        (f (historySegment y (t i)) (Z c (c * s) ω) - fbar (historySegment y (t i)))
      have hv_sum : v = ∑ j : Fin d, coordCLM j v • B j := (B.sum_equivFun v).symm
      have hv_norm : ‖v‖ ≤ ∑ j : Fin d, ‖B j‖ * |coordCLM j v| := by
        conv_lhs => rw [hv_sum]
        calc ‖∑ j : Fin d, coordCLM j v • B j‖
            ≤ ∑ j : Fin d, ‖coordCLM j v • B j‖ := norm_sum_le _ _
          _ = ∑ j : Fin d, ‖B j‖ * |coordCLM j v| :=
              Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_comm]
      have hv_int : IntegrableOn
          (fun s ↦ f (historySegment y (t i)) (Z c (c * s) ω) - fbar (historySegment y (t i)))
          (Icc (t i) (t (i + 1))) volume := by
        have hm : Measurable
            (fun s ↦ f (historySegment y (t i)) (Z c (c * s) ω) - fbar (historySegment y (t i))) :=
          ((hf.measurable_eval (continuousOn_historySegment_Icc' hy_cont_Icc
            (ht_mem i i.2.le))).comp hz_meas).sub measurable_const
        have : IsFiniteMeasure (volume.restrict (Icc (t i) (t (i + 1)))) := ⟨by
          rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (2 * M_y)
          (ae_of_all _ fun s ↦ (norm_sub_le _ _).trans <| by
            linarith [hy_bdd (t i) (ht_mem i i.2.le) (Z c (c * s) ω),
              hfbar_bdd (t i) (ht_mem i i.2.le)])
      have hcoord_eq : ∀ j : Fin d,
          coordCLM j v = ∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω) := fun j ↦ by
        dsimp only [v]
        rw [intervalIntegral.integral_of_le (ht_mono i), ← integral_Icc_eq_integral_Ioc]
        exact ((coordCLM j).integral_comp_comm hv_int).symm
      calc ‖v‖ ≤ ∑ j : Fin d, ‖B j‖ * |coordCLM j v| := hv_norm
        _ = ∑ j : Fin d, ‖B j‖ * |∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)| := by
            simp_rw [hcoord_eq]
        _ < ∑ j : Fin d, ‖B j‖ * η j :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
              mul_lt_mul_of_pos_left (hnot i j) (hB_pos j)
        _ = ε / (2 * C_exp * (N : ℝ)) := by
            have hterm : ∀ j : Fin d, ‖B j‖ * η j = ε / (2 * C_exp * (N : ℝ) * (d : ℝ)) :=
              fun j ↦ by dsimp only [η]; have hBj : ‖B j‖ ≠ 0 := (hB_pos j).ne'; field_simp
            simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            field_simp
    have herr_piece : ∀ i : Fin N,
        ‖∫ s in (t i)..(t (i + 1)), g_err s‖ <
          ε / (2 * C_exp * (N : ℝ)) + 2 * L * δ₁ * (t (i + 1) - t i) := fun i ↦ by
      let g_fr (s : ℝ) : E :=
        f (historySegment y (t i)) (Z c (c * s) ω) - fbar (historySegment y (t i))
      have hfr_int : IntervalIntegrable g_fr volume (t i) (t (i + 1)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ht_mono i)]
        have hm : Measurable g_fr :=
          ((hf.measurable_eval (continuousOn_historySegment_Icc' hy_cont_Icc
            (ht_mem i i.2.le))).comp hz_meas).sub measurable_const
        have : IsFiniteMeasure (volume.restrict (Ioc (t i) (t (i + 1)))) := ⟨by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (2 * M_y)
          (ae_of_all _ fun s ↦ (norm_sub_le _ _).trans <| by
            linarith [hy_bdd (t i) (ht_mem i i.2.le) (Z c (c * s) ω),
              hfbar_bdd (t i) (ht_mem i i.2.le)])
      have hg_piece_int : IntervalIntegrable g_err volume (t i) (t (i + 1)) :=
        (hg_int (t i) (ht_mem i i.2.le)).symm.trans (hg_int (t (i + 1)) (ht_mem (i + 1) i.2))
      have hsplit : ∫ s in (t i)..(t (i + 1)), g_err s =
          (∫ s in (t i)..(t (i + 1)), g_fr s) +
            ∫ s in (t i)..(t (i + 1)), (g_err s - g_fr s) := by
        rw [← intervalIntegral.integral_add hfr_int (hg_piece_int.sub hfr_int)]
        exact intervalIntegral.integral_congr fun s _ ↦ by simp
      have hdisc_le : ‖∫ s in (t i)..(t (i + 1)), (g_err s - g_fr s)‖ ≤
          2 * L * δ₁ * (t (i + 1) - t i) := by
        have hpt : ∀ s ∈ Icc (t i) (t (i + 1)), ‖g_err s - g_fr s‖ ≤ 2 * L * δ₁ := fun s hs ↦ by
          have hsT : s ∈ Icc 0 T :=
            ⟨(ht_mem i i.2.le).1.trans hs.1, hs.2.trans (ht_mem (i + 1) i.2).2⟩
          have hdist : dist s (t i) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2, ht_step i, hTN_lt_δ]
          have hsup := huc_y s hsT (t i) (ht_mem i i.2.le) hdist
          have h1 : ‖f (historySegment y s) (Z c (c * s) ω) -
                f (historySegment y (t i)) (Z c (c * s) ω)‖ ≤ L * δ₁ :=
            (hf.norm_sub_le (Z c (c * s) ω) (continuousOn_historySegment_Icc' hy_cont_Icc hsT)
              (continuousOn_historySegment_Icc' hy_cont_Icc (ht_mem i i.2.le))).trans
              (mul_le_mul_of_nonneg_left hsup hf.nonneg)
          have h2 : ‖fbar (historySegment y s) - fbar (historySegment y (t i))‖ ≤ L * δ₁ :=
            (hfbar_lip.norm_sub_le (continuousOn_historySegment_Icc' hy_cont_Icc hsT)
              (continuousOn_historySegment_Icc' hy_cont_Icc (ht_mem i i.2.le))).trans
              (mul_le_mul_of_nonneg_left hsup hf.nonneg)
          calc ‖g_err s - g_fr s‖
              = ‖(f (historySegment y s) (Z c (c * s) ω) -
                    f (historySegment y (t i)) (Z c (c * s) ω)) -
                  (fbar (historySegment y s) - fbar (historySegment y (t i)))‖ := by
                  congr 1; dsimp only [g_err, g_fr]; abel
            _ ≤ ‖f (historySegment y s) (Z c (c * s) ω) -
                    f (historySegment y (t i)) (Z c (c * s) ω)‖ +
                  ‖fbar (historySegment y s) - fbar (historySegment y (t i))‖ := norm_sub_le _ _
            _ ≤ L * δ₁ + L * δ₁ := add_le_add h1 h2
            _ = 2 * L * δ₁ := by ring
        calc ‖∫ s in (t i)..(t (i + 1)), (g_err s - g_fr s)‖
            ≤ ∫ s in (t i)..(t (i + 1)), ‖g_err s - g_fr s‖ :=
              intervalIntegral.norm_integral_le_integral_norm (ht_mono i)
          _ ≤ ∫ _ in (t i)..(t (i + 1)), (2 * L * δ₁) :=
              intervalIntegral.integral_mono_on (ht_mono i) (hg_piece_int.sub hfr_int).norm
                intervalIntegrable_const hpt
          _ = 2 * L * δ₁ * (t (i + 1) - t i) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hsplit]
      exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hfrozen_bound i) hdisc_le)
    let M_err : ℝ := ε / (2 * C_exp) + 2 * L * δ₁ * T + 2 * M_y * (T / (N : ℝ))
    have herr_all : ∀ u ∈ Icc 0 T, ‖∫ s in (0 : ℝ)..u, g_err s‖ ≤ M_err := fun u hu ↦ by
      let k : ℕ := min (Nat.floor ((N : ℝ) * u / T)) N
      have hk_le_N : k ≤ N := min_le_right _ _
      have htk_le_u : t k ≤ u := by
        have hfl : (Nat.floor ((N : ℝ) * u / T) : ℝ) ≤ (N : ℝ) * u / T :=
          Nat.floor_le (div_nonneg (mul_nonneg hN_pos.le hu.1) hTpos.le)
        dsimp only [t, k]
        rcases le_total (Nat.floor ((N : ℝ) * u / T)) N with hkn | hnk
        · rw [min_eq_left hkn, div_le_iff₀ hN_pos]; linarith [(le_div_iff₀ hTpos).mp hfl]
        · rw [min_eq_right hnk, show (N : ℝ) * T / (N : ℝ) = T by field_simp]
          have hNle : (N : ℝ) ≤ Nat.floor ((N : ℝ) * u / T) := by exact_mod_cast hnk
          have hN_le_div : (N : ℝ) ≤ (N : ℝ) * u / T := hNle.trans hfl
          nlinarith [(le_div_iff₀ hTpos).mp hN_le_div]
      have hu_sub_tk : u - t k ≤ T / (N : ℝ) := by
        dsimp only [t, k]
        rcases le_total (Nat.floor ((N : ℝ) * u / T)) N with hkn | hnk
        · rw [min_eq_left hkn]
          have hlt : (N : ℝ) * u / T < (Nat.floor ((N : ℝ) * u / T) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul : (N : ℝ) * u < ((Nat.floor ((N : ℝ) * u / T) : ℝ) + 1) * T :=
            (div_lt_iff₀ hTpos).mp hlt
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith
        · rw [min_eq_right hnk, show (N : ℝ) * T / (N : ℝ) = T by field_simp]
          linarith [hu.2, show (0 : ℝ) ≤ T / (N : ℝ) by positivity]
      rw [partition_intervalIntegral_split hg_int ht0 (fun i hi ↦ ht_mem i (hi.trans hk_le_N)) hu]
      have hrem_int : IntervalIntegrable g_err volume (t k) u :=
        (hg_int (t k) (ht_mem k hk_le_N)).symm.trans (hg_int u hu)
      have hrem_norm : ‖∫ s in (t k)..u, g_err s‖ ≤ 2 * M_y * (T / (N : ℝ)) := by
        have hpt : ∀ s ∈ Icc (t k) u, ‖g_err s‖ ≤ 2 * M_y := fun s hs ↦ by
          have hsT : s ∈ Icc 0 T := ⟨(ht_mem k hk_le_N).1.trans hs.1, hs.2.trans hu.2⟩
          exact (norm_sub_le _ _).trans <| by
            linarith [hy_bdd s hsT (Z c (c * s) ω), hfbar_bdd s hsT]
        calc ‖∫ s in (t k)..u, g_err s‖
            ≤ ∫ s in (t k)..u, ‖g_err s‖ := intervalIntegral.norm_integral_le_integral_norm htk_le_u
          _ ≤ ∫ _ in (t k)..u, (2 * M_y) :=
              intervalIntegral.integral_mono_on htk_le_u hrem_int.norm intervalIntegrable_const hpt
          _ = 2 * M_y * (u - t k) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ 2 * M_y * (T / (N : ℝ)) := by gcongr
      have hsum_norm : ‖∑ i ∈ Finset.range k, ∫ s in (t i)..(t (i + 1)), g_err s‖ ≤
          ε / (2 * C_exp) + 2 * L * δ₁ * T := by
        calc ‖∑ i ∈ Finset.range k, ∫ s in (t i)..(t (i + 1)), g_err s‖
            ≤ ∑ i ∈ Finset.range k, ‖∫ s in (t i)..(t (i + 1)), g_err s‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin N, (ε / (2 * C_exp * (N : ℝ)) + 2 * L * δ₁ * (t (i + 1) - t i)) := by
              have hsub_fin : (Finset.range k).sum
                  (fun i ↦ ‖∫ s in (t i)..(t (i + 1)), g_err s‖) ≤
                (Finset.range N).sum (fun i ↦ ‖∫ s in (t i)..(t (i + 1)), g_err s‖) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le_N)
                  fun _ _ _ ↦ norm_nonneg _
              refine hsub_fin.trans ?_
              rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ‖∫ s in (t i)..(t (i + 1)), g_err s‖) N]
              exact Finset.sum_le_sum fun i _ ↦ (herr_piece i).le
          _ = ε / (2 * C_exp) + 2 * L * δ₁ * T := by
              simp_rw [ht_step, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
              have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp
      exact (norm_add_le _ _).trans (add_le_add hsum_norm hrem_norm)
    have hM_err_le : M_err * C_exp < ε := by
      have h1 : (2 * L * δ₁ * T) * C_exp ≤ ε / 4 := by
        dsimp only [δ₁]; have hCe : C_exp ≠ 0 := hC_exp_pos.ne'
        have hdiv : (2 * L * (ε / (4 * C_exp * (2 * L * T + 1))) * T) * C_exp =
            ε / 4 * ((2 * L * T) / (2 * L * T + 1)) := by field_simp
        rw [hdiv]; refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one (by have := hf.nonneg; positivity)]; linarith
      have h2 : (2 * M_y * (T / (N : ℝ))) * C_exp < ε / 4 := by
        calc (2 * M_y * (T / (N : ℝ))) * C_exp = C_exp * (2 * M_y * (T / (N : ℝ))) := mul_comm _ _
          _ < ε / 4 := hTN_rem
      have hexp_eq : (ε / (2 * C_exp)) * C_exp = ε / 2 := by
        have hCe : C_exp ≠ 0 := hC_exp_pos.ne'; field_simp
      dsimp only [M_err]
      calc (ε / (2 * C_exp) + 2 * L * δ₁ * T + 2 * M_y * (T / (N : ℝ))) * C_exp
          = (ε / (2 * C_exp)) * C_exp + (2 * L * δ₁ * T) * C_exp +
              (2 * M_y * (T / (N : ℝ))) * C_exp := by ring
        _ < ε / 2 + ε / 4 + ε / 4 := by linarith
        _ = ε := by ring
    let w : ℝ → E := fun s ↦ x c ω s - y s
    let m : ℝ → ℝ := fun s ↦ historySupNorm τ (historySegment w s)
    have hw_cont : ContinuousOn w (Ici (-τ)) := (hx c hc ω).continuousOn.sub hy.continuousOn
    have hm_cont : ContinuousOn m (Icc 0 T) :=
      continuousOn_historySupNorm_historySegment hτ (hw_cont.mono Icc_subset_Ici_self)
    have hw_le : ∀ r ∈ Icc 0 T, ∀ u ∈ Icc 0 r, ‖w u‖ ≤ M_err + L * ∫ s in (0 : ℝ)..r, m s := by
      intro r hr u hu
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hr.2⟩
      have hdiff : w u = (∫ s in (0 : ℝ)..u,
            (f (historySegment (x c ω) s) (Z c (c * s) ω) -
              f (historySegment y s) (Z c (c * s) ω))) +
          ∫ s in (0 : ℝ)..u, g_err s := by
        have hfx := (hx c hc ω).intervalIntegrable hu.1
        have hfy := hf.intervalIntegrable_historySegment hτ hT hy_cont_Icc hz_meas huT
        have hfybar : IntervalIntegrable (fun s ↦ fbar (historySegment y s)) volume 0 u :=
          (hfbar_cont_Icc.mono (uIcc_of_le hu.1 ▸ Icc_subset_Icc_right huT.2)).intervalIntegrable
        have h1 : w u = ∫ s in (0 : ℝ)..u,
            (f (historySegment (x c ω) s) (Z c (c * s) ω) - fbar (historySegment y s)) := by
          dsimp only [w]
          rw [(hx c hc ω).integral_eq hu.1, hy_int u hu.1]
          rw [show (φ 0 + ∫ s in (0 : ℝ)..u, f (historySegment (x c ω) s) (Z c (c * s) ω)) -
              (φ 0 + ∫ s in (0 : ℝ)..u, fbar (historySegment y s)) =
              (∫ s in (0 : ℝ)..u, f (historySegment (x c ω) s) (Z c (c * s) ω)) -
              (∫ s in (0 : ℝ)..u, fbar (historySegment y s)) by abel,
            ← intervalIntegral.integral_sub hfx hfybar]
        rw [h1, ← intervalIntegral.integral_add (hfx.sub hfy) (hg_int u huT)]
        exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g_err]; abel
      have hi1 := ((hx c hc ω).intervalIntegrable hu.1).sub
        (hf.intervalIntegrable_historySegment hτ hT hy_cont_Icc hz_meas huT)
      have hm_int_u : IntervalIntegrable (fun s ↦ L * m s) volume 0 u :=
        (continuousOn_const.mul (hm_cont.mono (Icc_subset_Icc_right (hu.2.trans hr.2)))).mono
          (uIcc_of_le hu.1 ▸ Subset.rfl) |>.intervalIntegrable
      have hint1 : ‖∫ s in (0 : ℝ)..u,
            (f (historySegment (x c ω) s) (Z c (c * s) ω) -
              f (historySegment y s) (Z c (c * s) ω))‖ ≤ L * ∫ s in (0 : ℝ)..r, m s := by
        have h1 : ‖∫ s in (0 : ℝ)..u,
              (f (historySegment (x c ω) s) (Z c (c * s) ω) -
                f (historySegment y s) (Z c (c * s) ω))‖ ≤
            ∫ s in (0 : ℝ)..u, ‖f (historySegment (x c ω) s) (Z c (c * s) ω) -
              f (historySegment y s) (Z c (c * s) ω)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu.1
        have h2 : ∫ s in (0 : ℝ)..u, ‖f (historySegment (x c ω) s) (Z c (c * s) ω) -
              f (historySegment y s) (Z c (c * s) ω)‖ ≤ L * ∫ s in (0 : ℝ)..u, m s := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hu.1 hi1.norm hm_int_u fun s hs ↦ ?_
          have hsub_seg : historySegment (x c ω) s - historySegment y s =
              historySegment w s := by
            ext θ; simp [w, historySegment_apply]
          simpa only [m, hsub_seg] using hf.norm_sub_le (Z c (c * s) ω)
            (continuousOn_historySegment_Ici' (hx c hc ω).continuousOn hs.1)
            (continuousOn_historySegment_Ici' hy.continuousOn hs.1)
        have h3 : ∫ s in (0 : ℝ)..u, m s ≤ ∫ s in (0 : ℝ)..r, m s :=
          intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
            (Eventually.of_forall fun _ ↦ historySupNorm_nonneg _ _)
            ((hm_cont.mono (uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2)).intervalIntegrable)
        have := hf.nonneg
        exact h1.trans (h2.trans (by gcongr))
      rw [hdiff]
      exact (norm_add_le _ _).trans (by linarith [herr_all u huT, hint1])
    have hgr : ∀ r ∈ Icc 0 T, m r ≤ M_err + L * ∫ s in (0 : ℝ)..r, m s :=
      fun r hr ↦ historySupNorm_le_of_forall_le hτ fun θ hθ ↦ by
        change ‖w (r + θ)‖ ≤ _
        by_cases hrt : r + θ ≤ 0
        · have hmem : r + θ ∈ Icc (-τ) 0 := ⟨by linarith [hr.1, hθ.1], hrt⟩
          have hw0 : w (r + θ) = 0 := by
            simp [w, (hx c hc ω).eqOn hmem, hy.eqOn hmem]
          rw [hw0, norm_zero]
          have hM_err_nn : 0 ≤ M_err := by
            have := hf.nonneg
            positivity
          exact add_nonneg hM_err_nn <| mul_nonneg hf.nonneg <|
            intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ historySupNorm_nonneg _ _
        · exact hw_le r hr (r + θ) ⟨(not_le.mp hrt).le, by linarith [hθ.2]⟩
    have hm_bound : ∀ u ∈ Icc 0 T, ‖x c ω u - y u‖ ≤ M_err * C_exp := fun u hu ↦ by
      have hpt : ‖w u‖ ≤ m u := by
        simpa only [m, w, historySegment_apply, add_zero] using norm_apply_le_historySupNorm
          (continuousOn_historySegment_Ici' hw_cont hu.1) ⟨neg_nonpos.mpr hτ, le_rfl⟩
      have hgr_u := TauCeti.le_mul_exp_of_le_add_mul_integral hm_cont hf.nonneg hgr u hu
      rw [sub_zero] at hgr_u
      have hM_err_nn : 0 ≤ M_err := by have := hf.nonneg; positivity
      exact hpt.trans (hgr_u.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hu.2 hf.nonneg)) hM_err_nn))
    have hsup_lt : sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T) < ε := by
      have hle : sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T) ≤ M_err * C_exp := by
        refine csSup_le ⟨‖x c ω 0 - y 0‖, 0, ⟨le_rfl, hTpos.le⟩, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        exact hm_bound u hu
      exact hle.trans_lt hM_err_le
    exact not_le.mpr hsup_lt hω
  have hbound : ∀ c > 0,
      μ.real {ω | ε ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T)} ≤
        ∑ i : Fin N, ∑ j : Fin d,
          (∫ ω, (∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)) ^ 2 ∂μ) /
            (η j) ^ 2 := fun c hc ↦ by
    refine (measureReal_mono (hsubset c hc)).trans ?_
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hmeas_sq : Measurable
        (fun ω ↦ (∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)) ^ 2) := by
      have hjoint : StronglyMeasurable
          (fun p : Ω × ℝ ↦ F_obs i j (Z c (c * p.2) p.1)) :=
        ((hF_meas i j).comp ((hZ c hc).measurable_uncurry.comp
          ((measurable_const.mul measurable_snd).prodMk measurable_fst))).stronglyMeasurable
      have : IsFiniteMeasure (volume.restrict (Icc (t i) (t (i + 1)))) := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      exact (hjoint.integral_prod_right'.measurable).pow_const 2
    let M_int := M_obs j * (t (i + 1) - t i)
    have hint_sq : Integrable
        (fun ω ↦ (∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)) ^ 2) μ := by
      refine Integrable.of_bound hmeas_sq.aestronglyMeasurable (M_int ^ 2)
        (ae_of_all _ fun ω ↦ ?_)
      have habs : |∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)| ≤ M_int := by
        have hlen : (volume.restrict (Icc (t i) (t (i + 1)))).real univ = t (i + 1) - t i := by
          rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (ht_mono i))]
        have hni := norm_integral_le_of_norm_le_const
          (μ := volume.restrict (Icc (t i) (t (i + 1))))
          (f := fun s ↦ F_obs i j (Z c (c * s) ω)) (C := M_obs j)
          (ae_of_all _ fun s ↦ by
            simpa only [Real.norm_eq_abs] using hF_bdd i j (Z c (c * s) ω))
        simpa only [Real.norm_eq_abs, hlen, M_int] using hni
      rw [Real.norm_eq_abs, abs_sq, sq_le_sq, abs_of_nonneg (mul_nonneg (hM_obs_nn j)
        (sub_nonneg.mpr (ht_mono i)))]
      exact habs
    have hset_sub :
        {ω | η j ≤ |∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)|} ⊆
          {ω | (η j) ^ 2 ≤ (∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)) ^ 2} :=
      fun _ hω ↦ (sq_le_sq₀ (hη_pos j).le (abs_nonneg _)).mpr hω |>.trans_eq (sq_abs _)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint_sq ((η j) ^ 2)
    have hη_sq_pos : 0 < (η j) ^ 2 := sq_pos_of_pos (hη_pos j)
    exact (measureReal_mono hset_sub).trans ((le_div_iff₀' hη_sq_pos).mpr hmarkov)
  have hsum_lim : Tendsto (fun c : ℝ ↦ ∑ i : Fin N, ∑ j : Fin d,
        (∫ ω, (∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)) ^ 2 ∂μ) /
          (η j) ^ 2) atTop (𝓝 0) := by
    have heq0 : (0 : ℝ) = ∑ _i : Fin N, ∑ _j : Fin d, (0 : ℝ) := by simp
    rw [heq0]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    have hlim_ij : Tendsto (fun c : ℝ ↦
        ∫ ω, (∫ s in Icc (t i) (t (i + 1)), F_obs i j (Z c (c * s) ω)) ^ 2 ∂μ)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun c : ℝ ↦
          2 * Γ * (M_obs j) ^ 2 * (t (i + 1) - t i) / (γ * c)) atTop (𝓝 0) := by
        simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply, id_eq] using
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hγ))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ((eventually_gt_atTop (0 : ℝ)).mono fun c hc ↦ ?_) h0
      exact integral_sq_timeAvg_Icc_le_of_tvDist_exp_decay hP hΓ hγ hdecay (hZ c hc)
        (hF_meas i j) (hM_obs_nn j) (hF_bdd i j) (hF_mean i j)
        (ht_mem i i.2.le).1 (ht_mono i) hc
    simpa only [zero_div] using hlim_ij.div_const ((η j) ^ 2)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_gt_atTop (0 : ℝ)).mono hbound) hsum_lim

/-- **Quantitative stochastic averaging in probability** on finite-dimensional Banach spaces: if `Z`
is a Markov two-time process with exponential total-variation convergence to `π`, `f` is driven
history-Lipschitz, `fbar` matches the stationary `π`-average on continuous histories, `x c ω`
solves the fast-driven RFDE `x'(t) = f(x_t, Z(c t))`, and `y` solves the averaged RFDE
`y'(t) = fbar(y_t)`, then `sup_{t ∈ [0, T]} ‖x c ω t - y t‖ → 0` in probability as `c → ∞`. -/
theorem tendsto_prob_sSup_norm_sub_drivenRetardedSol
    {E Ω S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {P : ℝ → Kernel S S} {π : Measure S} {Z : ℝ → Ω → S}
    (hP : IsMarkovSemigroup P) [IsProbabilityMeasure π]
    {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ)
    (hdecay : ∀ t ≥ 0, ∀ s : S, tvDist (P t s) π ≤ Γ * Real.exp (-γ * t))
    (hZ : IsMarkovTwoTimeProcess μ P Z)
    {τ L T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {f : (ℝ → E) → S → E} {fbar : (ℝ → E) → E} {φ : ℝ → E}
    (hf : IsDrivenRetardedLipschitz f τ L)
    (havg : ∀ ψ : ℝ → E, ContinuousOn ψ (Icc (-τ) 0) → fbar ψ = ∫ s, f ψ s ∂π)
    {x : ℝ → Ω → ℝ → E} {y : ℝ → E}
    (hx : ∀ c > 0, ∀ ω : Ω, IsDrivenRetardedSol τ f (fun s ↦ Z (c * s) ω) φ (x c ω))
    (hy : ODE.IsGlobalRetardedSol τ fbar φ y)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun c : ℝ ↦ μ.real {ω | ε ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T)})
      atTop (𝓝 0) :=
  tendsto_prob_sSup_norm_sub_drivenRetardedSol_family (Z := fun _ ↦ Z) hP hΓ hγ hdecay
    (fun _ _ ↦ hZ) hτ hT hf havg hx hy hε

/-- **Uniform-error convergence in measure** (`MeasureTheory.TendstoInMeasure`) for driven
retarded averaging on finite-dimensional Banach spaces. -/
theorem tendsto_prob_sup_norm_sub_drivenRetardedSol
    {E Ω S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {P : ℝ → Kernel S S} {π : Measure S} {Z : ℝ → Ω → S}
    (hP : IsMarkovSemigroup P) [IsProbabilityMeasure π]
    {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ)
    (hdecay : ∀ t ≥ 0, ∀ s : S, tvDist (P t s) π ≤ Γ * Real.exp (-γ * t))
    (hZ : IsMarkovTwoTimeProcess μ P Z)
    {τ L T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {f : (ℝ → E) → S → E} {fbar : (ℝ → E) → E} {φ : ℝ → E}
    (hf : IsDrivenRetardedLipschitz f τ L)
    (havg : ∀ ψ : ℝ → E, ContinuousOn ψ (Icc (-τ) 0) → fbar ψ = ∫ s, f ψ s ∂π)
    {x : ℝ → Ω → ℝ → E} {y : ℝ → E}
    (hx : ∀ c > 0, ∀ ω : Ω, IsDrivenRetardedSol τ f (fun s ↦ Z (c * s) ω) φ (x c ω))
    (hy : ODE.IsGlobalRetardedSol τ fbar φ y) :
    TendstoInMeasure μ (fun c ω ↦ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T)) atTop 0 := by
  have := hZ.isProbabilityMeasure
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hlim := tendsto_prob_sSup_norm_sub_drivenRetardedSol hP hΓ hγ hdecay hZ hτ hT hf havg
    hx hy hε
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun c hc ↦ ?_)
  congr 1; ext ω
  have hcont : ContinuousOn (fun t ↦ ‖x c ω t - y t‖) (Icc 0 T) :=
    ((hx c hc ω).continuousOn.sub hy.continuousOn).norm.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ)))
  have hbdd : BddAbove ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image hcont
  have hnn : 0 ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 T) :=
    (norm_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hT⟩, rfl⟩)
  simp [Real.norm_eq_abs, abs_of_nonneg hnn]

end AveragingInProbability

/-! ### Circle Brownian Motion, Multi-Delay Product Witness, and Sharpness -/

section CircleBrownian

lemma measurable_circle_translation_pushforward (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun x : AddCircle (2 * Real.pi) ↦
      μ.map (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi)))) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hB_prod : MeasurableSet {p : AddCircle (2 * Real.pi) × ℝ |
      p.1 + (p.2 : AddCircle (2 * Real.pi)) ∈ B} :=
    hB.preimage (continuous_fst.add ((AddCircle.continuous_mk' _).comp continuous_snd)).measurable
  have hrew : (fun x : AddCircle (2 * Real.pi) ↦
        (μ.map (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi)))) B) =
      fun x ↦ ∫⁻ y, ({p : AddCircle (2 * Real.pi) × ℝ |
        p.1 + (p.2 : AddCircle (2 * Real.pi)) ∈ B}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ := by
    ext x
    have hmx : Measurable (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi))) :=
      (AddCircle.continuous_mk' (2 * Real.pi)).measurable.const_add x
    rw [Measure.map_apply hmx hB, ← lintegral_indicator_one (hmx hB)]
    rfl
  rw [hrew]
  exact (measurable_const.indicator hB_prod).lintegral_prod_right'

/-- **Circle Brownian motion transition kernel** on `AddCircle (2 * Real.pi)`: for `t ≥ 0`,
`circleBrownianSemigroup t x` is the pushforward of `gaussianReal 0 t.toNNReal` along
`y ↦ x + (y : AddCircle (2 * Real.pi))`, and `0` for `t < 0`. -/
def circleBrownianSemigroup (t : ℝ) :
    Kernel (AddCircle (2 * Real.pi)) (AddCircle (2 * Real.pi)) :=
  if 0 ≤ t then
    { toFun := fun x ↦
        (gaussianReal 0 t.toNNReal).map (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi)))
      measurable' := measurable_circle_translation_pushforward (gaussianReal 0 t.toNNReal) }
  else 0

/-- Definitional unfolding of `ProbabilityTheory.circleBrownianSemigroup`. -/
theorem circleBrownianSemigroup_def (t : ℝ) :
    circleBrownianSemigroup t =
      if 0 ≤ t then
        { toFun := fun x ↦
            (gaussianReal 0 t.toNNReal).map (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi)))
          measurable' := measurable_circle_translation_pushforward (gaussianReal 0 t.toNNReal) }
      else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.circleBrownianSemigroup` for `t ≥ 0`. -/
@[simp, grind =]
theorem circleBrownianSemigroup_apply {t : ℝ} (ht : 0 ≤ t) (x : AddCircle (2 * Real.pi)) :
    circleBrownianSemigroup t x =
      (gaussianReal 0 t.toNNReal).map (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi))) := by
  simp [circleBrownianSemigroup, ht]

/-- `circleBrownianSemigroup` satisfies `ProbabilityTheory.IsMarkovSemigroup`. -/
theorem isMarkovSemigroup_circleBrownianSemigroup :
    IsMarkovSemigroup circleBrownianSemigroup := by
  have hm : ∀ x : AddCircle (2 * Real.pi),
      Measurable (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi))) :=
    fun x ↦ (AddCircle.continuous_mk' (2 * Real.pi)).measurable.const_add x
  refine ⟨fun t ht ↦ ⟨fun x ↦ ?_⟩, ?_, fun s hs t ht ↦ ?_⟩
  · rw [circleBrownianSemigroup_apply ht]
    exact (Measure.isProbabilityMeasure_map_iff (hm x).aemeasurable).mpr inferInstance
  · ext x : 1
    rw [circleBrownianSemigroup_apply le_rfl, Kernel.id_apply, Real.toNNReal_zero,
      gaussianReal_zero_var, Measure.map_dirac' (hm x)]
    simp
  · ext x B hB
    rw [Kernel.comp_apply' _ _ _ hB, circleBrownianSemigroup_apply (add_nonneg hs ht)]
    have hmap : ∀ u : AddCircle (2 * Real.pi),
        circleBrownianSemigroup t u B =
          ∫⁻ v : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u + ↑v) ∂(gaussianReal 0 t.toNNReal) :=
      fun u ↦ by
        rw [circleBrownianSemigroup_apply ht, Measure.map_apply (hm u) hB,
          ← lintegral_indicator_one (hm u hB)]
        rfl
    have hm1 : Measurable (fun u : AddCircle (2 * Real.pi) ↦ circleBrownianSemigroup t u B) :=
      Kernel.measurable_coe _ hB
    rw [circleBrownianSemigroup_apply hs, lintegral_map hm1 (hm x)]
    simp_rw [hmap, add_assoc, ← AddCircle.coe_add]
    have hconv : ((gaussianReal 0 s.toNNReal) ∗ (gaussianReal 0 t.toNNReal)) =
        gaussianReal 0 (s + t).toNNReal := by
      rw [gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hs ht]
    have hm2 : Measurable (fun w : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + ↑w)) :=
      (measurable_const.indicator hB).comp (hm x)
    rw [← Measure.lintegral_conv hm2, hconv, Measure.map_apply (hm x) hB,
      ← lintegral_indicator_one (hm x hB)]
    rfl

/-- Normalized Haar measure on `AddCircle (2 * Real.pi)` is invariant under
`circleBrownianSemigroup t` for all `t ≥ 0`. -/
theorem invariant_haarAddCircle_circleBrownianSemigroup {t : ℝ} (ht : 0 ≤ t) :
    (circleBrownianSemigroup t).Invariant
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  let π : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩
  have hm : ∀ x : AddCircle (2 * Real.pi),
      Measurable (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi))) :=
    fun x ↦ (AddCircle.continuous_mk' (2 * Real.pi)).measurable.const_add x
  change (circleBrownianSemigroup t) ∘ₘ π = π
  ext B hB
  rw [Measure.bind_apply hB (circleBrownianSemigroup t).aemeasurable]
  have hinner : ∀ x : AddCircle (2 * Real.pi),
      circleBrownianSemigroup t x B =
        ∫⁻ y : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + ↑y) ∂(gaussianReal 0 t.toNNReal) :=
    fun x ↦ by
      rw [circleBrownianSemigroup_apply ht, Measure.map_apply (hm x) hB,
        ← lintegral_indicator_one (hm x hB)]
      rfl
  simp_rw [hinner]
  have hm_prod : Measurable
      (fun p : AddCircle (2 * Real.pi) × ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + ↑p.2)) :=
    (measurable_const.indicator hB).comp
      (continuous_fst.add ((AddCircle.continuous_mk' _).comp continuous_snd)).measurable
  rw [lintegral_lintegral_swap hm_prod.aemeasurable]
  have htrans : ∀ y : ℝ,
      ∫⁻ x : AddCircle (2 * Real.pi), B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + ↑y) ∂π = π B :=
    fun y ↦ by
      have hm_x : MeasurableSet ((fun x : AddCircle (2 * Real.pi) ↦ x + ↑y) ⁻¹' B) :=
        hB.preimage (continuous_id.add continuous_const).measurable
      have heq : (fun x : AddCircle (2 * Real.pi) ↦
            ((fun x ↦ x + (y : AddCircle (2 * Real.pi))) ⁻¹' B).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) x) =
          fun x ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + ↑y) := rfl
      rw [← heq]
      change ∫⁻ x : AddCircle (2 * Real.pi),
        ((fun x ↦ x + (y : AddCircle (2 * Real.pi))) ⁻¹' B).indicator 1 x ∂π = π B
      rw [lintegral_indicator_one hm_x]
      exact measure_preimage_add_right π (y : AddCircle (2 * Real.pi)) B
  simp_rw [htrans]
  simp [π, measure_univ]

/-- Global Doeblin minorization of `circleBrownianSemigroup 1` by `AddCircle.haarAddCircle` with
explicit positive constant `√(2π) * exp (-π^2 / 2)`. -/
theorem isDoeblinMinorized_circleBrownianSemigroup :
    IsDoeblinMinorized (circleBrownianSemigroup 1)
      (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi ^ 2 / 2))
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let π : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-Real.pi ^ 2 / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  refine isDoeblinMinorized_iff.mpr ⟨by positivity, inferInstance, fun x B hB ↦ ?_⟩
  have hm : Measurable (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi))) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable.const_add x
  rw [circleBrownianSemigroup_apply zero_le_one, Real.toNNReal_one, Measure.map_apply hm hB]
  let S_real : Set ℝ := (fun y : ℝ ↦ x + (y : AddCircle (2 * Real.pi))) ⁻¹' B
  have hS_meas : MeasurableSet S_real := hB.preimage hm
  have hIoc_sub : S_real ∩ Ioc (-Real.pi) Real.pi ⊆ S_real := inter_subset_left
  have hpdf_lb : ∀ y ∈ S_real ∩ Ioc (-Real.pi) Real.pi,
      c₀ ≤ gaussianPDFReal 0 1 y := fun y hy ↦ by
    have hy2 : y ^ 2 ≤ Real.pi ^ 2 := by
      have habs : |y| ≤ Real.pi := abs_le.mpr ⟨hy.2.1.le, hy.2.2⟩
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) habs 2
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    dsimp only [c₀]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hgauss_lb :
      ENNReal.ofReal c₀ * volume (S_real ∩ Ioc (-Real.pi) Real.pi) ≤ gaussianReal 0 1 S_real := by
    refine le_trans ?_ (measure_mono hIoc_sub)
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
    have hint_c : IntegrableOn (fun _ : ℝ ↦ c₀) (S_real ∩ Ioc (-Real.pi) Real.pi) volume := by
      have : IsFiniteMeasure (volume.restrict (S_real ∩ Ioc (-Real.pi) Real.pi)) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono inter_subset_right).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)⟩
      exact integrable_const _
    have hint_pdf : IntegrableOn (gaussianPDFReal 0 1)
        (S_real ∩ Ioc (-Real.pi) Real.pi) volume :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    have hle_int := setIntegral_mono_on hint_c hint_pdf
      (hS_meas.inter measurableSet_Ioc) hpdf_lb
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hle_int
    have hfin : volume (S_real ∩ Ioc (-Real.pi) Real.pi) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
    calc ENNReal.ofReal c₀ * volume (S_real ∩ Ioc (-Real.pi) Real.pi)
        = ENNReal.ofReal (c₀ * (volume (S_real ∩ Ioc (-Real.pi) Real.pi)).toReal) := by
          rw [ENNReal.ofReal_mul hc₀_pos.le, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (∫ x in S_real ∩ Ioc (-Real.pi) Real.pi, gaussianPDFReal 0 1 x) :=
          ENNReal.ofReal_le_ofReal hle_int
  let B' : Set (AddCircle (2 * Real.pi)) := (fun z : AddCircle (2 * Real.pi) ↦ x + z) ⁻¹' B
  have hB'_meas : MeasurableSet B' :=
    hB.preimage (continuous_const.add continuous_id).measurable
  have hS_eq : S_real ∩ Ioc (-Real.pi) Real.pi =
      QuotientAddGroup.mk ⁻¹' B' ∩ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    have : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [this]; rfl
  have hvol_eq : volume (S_real ∩ Ioc (-Real.pi) Real.pi) =
      ENNReal.ofReal (2 * Real.pi) * π B' := by
    rw [hS_eq, ← AddCircle.add_projection_respects_measure (2 * Real.pi) (-Real.pi) hB'_meas,
      AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul]
  have hpi_eq : π B' = π B := measure_preimage_add π x B
  have hconst_eq : ENNReal.ofReal c₀ * ENNReal.ofReal (2 * Real.pi) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi ^ 2 / 2)) := by
    rw [← ENNReal.ofReal_mul hc₀_pos.le]
    congr 1
    dsimp only [c₀]
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-Real.pi ^ 2 / 2) * (2 * Real.pi)
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
            Real.exp (-Real.pi ^ 2 / 2) := by
          rw [Real.mul_self_sqrt Real.two_pi_pos.le]; ring
      _ = Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi ^ 2 / 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
  calc ENNReal.ofReal (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi ^ 2 / 2)) * π B
      = (ENNReal.ofReal c₀ * ENNReal.ofReal (2 * Real.pi)) * π B' := by rw [hconst_eq, hpi_eq]
    _ = ENNReal.ofReal c₀ * volume (S_real ∩ Ioc (-Real.pi) Real.pi) := by rw [hvol_eq, mul_assoc]
    _ ≤ gaussianReal 0 1 S_real := hgauss_lb

/-- **Exponential total-variation ergodicity of circle Brownian motion**: there exist `Γ > 0`
and `γ > 0` such that `tvDist (circleBrownianSemigroup t x) haarAddCircle ≤ Γ * exp (-γ * t)`
for all `t ≥ 0` and all `x : AddCircle (2 * Real.pi)`. -/
theorem tvDist_circleBrownianSemigroup_exp_decay :
    ∃ Γ > 0, ∃ γ > 0, ∀ t ≥ 0, ∀ x : AddCircle (2 * Real.pi),
      tvDist (circleBrownianSemigroup t x)
        (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ≤
        Γ * Real.exp (-γ * t) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let π : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  obtain ⟨π', ⟨_, hinv'⟩, huniq', Γ, hΓ, γ, hγ, hdecay⟩ :=
    existsUnique_invariant_tvDist_exponential_ergodic_of_doeblin
      isMarkovSemigroup_circleBrownianSemigroup one_pos (by positivity)
      isDoeblinMinorized_circleBrownianSemigroup
  have hpi_eq : π = π' := huniq' π inferInstance
    fun t ht ↦ invariant_haarAddCircle_circleBrownianSemigroup ht
  refine ⟨Γ, hΓ, γ, hγ, fun t ht x ↦ ?_⟩
  simpa only [← hpi_eq] using hdecay t ht x

/-- **Circle Brownian motion sample-path process** on canonical Wiener space `C(ℝ≥0, ℝ)`:
`circleBrownianProcess t ω = (ω t.toNNReal : AddCircle (2 * Real.pi))`. -/
def circleBrownianProcess (t : ℝ) (ω : C(ℝ≥0, ℝ)) : AddCircle (2 * Real.pi) :=
  (ω t.toNNReal : AddCircle (2 * Real.pi))

/-- Definitional unfolding of `ProbabilityTheory.circleBrownianProcess`. -/
theorem circleBrownianProcess_def (t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    circleBrownianProcess t ω = (ω t.toNNReal : AddCircle (2 * Real.pi)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.circleBrownianProcess`. -/
@[simp, grind =]
theorem circleBrownianProcess_apply (t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    circleBrownianProcess t ω = (ω t.toNNReal : AddCircle (2 * Real.pi)) := rfl

/-- **Two-time Markovianity of circle Brownian motion** under `canonicalWienerMeasure` with
semigroup `circleBrownianSemigroup`. -/
theorem isMarkovTwoTimeProcess_circleBrownianProcess :
    IsMarkovTwoTimeProcess canonicalWienerMeasure circleBrownianSemigroup
      circleBrownianProcess := by
  refine ⟨inferInstance, ?_, fun u v hu huv F G hF hFbdd hG hGbdd ↦ ?_⟩
  · have hcont : Continuous (Function.uncurry circleBrownianProcess) :=
      (AddCircle.continuous_mk' _).comp
        (continuous_eval.comp
          (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))
    exact hcont.measurable
  let u' : ℝ≥0 := u.toNNReal
  let v' : ℝ≥0 := v.toNNReal
  let d' : ℝ≥0 := (v - u).toNNReal
  have huv' : u' ≤ v' := Real.toNNReal_le_toNNReal huv
  have hd_eq : v' - u' = d' := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub huv']
    simp [u', v', d', hu, hu.trans huv, sub_nonneg.mpr huv]
  let H (ω : C(ℝ≥0, ℝ)) : ℝ := F (circleBrownianProcess u ω) * G (circleBrownianProcess v ω)
  have hH_meas : Measurable H := by
    have h1 : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ circleBrownianProcess u ω) :=
      (AddCircle.continuous_mk' _).measurable.comp (ContinuousMap.measurable_eval u')
    have h2 : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ circleBrownianProcess v ω) :=
      (AddCircle.continuous_mk' _).measurable.comp (ContinuousMap.measurable_eval v')
    exact (hF.comp h1).mul (hG.comp h2)
  obtain ⟨MF, hMF⟩ := hFbdd
  obtain ⟨MG, hMG⟩ := hGbdd
  have hH_int : Integrable H canonicalWienerMeasure := by
    refine Integrable.of_bound hH_meas.aestronglyMeasurable (MF * MG) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMF _) (hMG _) (abs_nonneg _)
      ((abs_nonneg _).trans (hMF (circleBrownianProcess u ω)))
  rw [show (∫ ω, F (circleBrownianProcess u ω) * G (circleBrownianProcess v ω)
        ∂canonicalWienerMeasure) = ∫ ω, H ω ∂canonicalWienerMeasure by rfl,
    integral_canonicalWienerMeasure_gluePath u' hH_meas hH_int]
  refine integral_congr_ae (ae_of_all _ fun ω₁ ↦ ?_)
  have hleft : ∀ ω₂ : C(ℝ≥0, ℝ),
      circleBrownianProcess u (gluePath u' ω₁ ω₂) = circleBrownianProcess u ω₁ := fun ω₂ ↦ by
    dsimp only [circleBrownianProcess]
    change ((gluePath u' ω₁ ω₂ u' : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [gluePath_apply_of_le (le_refl u')]
  have hright_ae : ∀ᵐ ω₂ ∂canonicalWienerMeasure,
      circleBrownianProcess v (gluePath u' ω₁ ω₂) =
        circleBrownianProcess u ω₁ + (ω₂ d' : AddCircle (2 * Real.pi)) := by
    filter_upwards [isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero] with ω₂ h0
    simp only [circleBrownianProcess]
    change ((gluePath u' ω₁ ω₂ v' : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [gluePath_apply_of_ge huv', hd_eq, h0, sub_zero, AddCircle.coe_add]
  have hinner_eq :
      (∫ ω₂, H (gluePath u' ω₁ ω₂) ∂canonicalWienerMeasure) =
        F (circleBrownianProcess u ω₁) *
          ∫ y, G y ∂(circleBrownianSemigroup (v - u) (circleBrownianProcess u ω₁)) := by
    have hae : (fun ω₂ ↦ H (gluePath u' ω₁ ω₂)) =ᵐ[canonicalWienerMeasure]
        fun ω₂ ↦ F (circleBrownianProcess u ω₁) *
          G (circleBrownianProcess u ω₁ + (ω₂ d' : AddCircle (2 * Real.pi))) :=
      hright_ae.mono fun ω₂ hω₂ ↦ by
        dsimp only [H]
        rw [hleft ω₂, hω₂]
    rw [integral_congr_ae hae, integral_const_mul]
    congr 1
    have hlaw := isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval d'
    have hm : Measurable (fun y : ℝ ↦
        circleBrownianProcess u ω₁ + (y : AddCircle (2 * Real.pi))) :=
      (AddCircle.continuous_mk' (2 * Real.pi)).measurable.const_add _
    have hG_meas : Measurable
        (fun y : ℝ ↦ G (circleBrownianProcess u ω₁ + (y : AddCircle (2 * Real.pi)))) :=
      hG.comp hm
    rw [circleBrownianSemigroup_apply (sub_nonneg.mpr huv),
      integral_map hm.aemeasurable hG.stronglyMeasurable.aestronglyMeasurable,
      ← hlaw.map_eq, integral_map (ContinuousMap.measurable_eval d').aemeasurable
        hG_meas.stronglyMeasurable.aestronglyMeasurable]
  exact hinner_eq

end CircleBrownian

section Witnesses

private lemma integral_fourier_re_eq_zero :
    ∫ θ : AddCircle (2 * Real.pi),
      (_root_.fourier (T := 2 * Real.pi) 1 θ).re
      ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) = 0 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let a : AddCircle (2 * Real.pi) := ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
  have hneg : ∀ θ : AddCircle (2 * Real.pi),
      (_root_.fourier (T := 2 * Real.pi) 1 (θ + a)).re =
        -(_root_.fourier (T := 2 * Real.pi) 1 θ).re := fun θ ↦ by
    have ha_eq : a = ((2 * Real.pi / 2 / ((1 : ℤ) : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by
      dsimp [a]; congr 1; ring
    rw [ha_eq, _root_.fourier_add_half_inv_index (n := (1 : ℤ)) one_ne_zero Real.two_pi_pos θ]
    simp
  exact integral_eq_zero_of_add_right_eq_neg hneg

private lemma norm_fourier_re_le_one (θ : AddCircle (2 * Real.pi)) :
    |(_root_.fourier (T := 2 * Real.pi) 1 θ).re| ≤ 1 := by
  have h1 : |(_root_.fourier (T := 2 * Real.pi) 1 θ).re| ≤
      ‖_root_.fourier (T := 2 * Real.pi) 1 θ‖ := Complex.abs_re_le_norm _
  have h2 : ‖_root_.fourier (T := 2 * Real.pi) 1 θ‖ = 1 := by
    rw [_root_.fourier_apply]
    exact Circle.norm_coe _
  linarith

/-- **Positive circle-Brownian averaging witness**: the delayed equation
`x'(t) = -x(t - 1) + Re(fourier 1 (circleBrownianProcess (c * t) ω))` from initial history `φ ≡ 1`
admits global driven solutions `x c ω` converging in probability on `[0, 1]` to the nontrivial
deterministic averaged solution `y` (`y 0 = 1`, `y 1 = 0`). -/
theorem exists_drivenRetardedSol_circleBrownian_witness :
    ∃ (f : (ℝ → ℝ) → AddCircle (2 * Real.pi) → ℝ) (fbar : (ℝ → ℝ) → ℝ) (φ : ℝ → ℝ)
      (x : ℝ → C(ℝ≥0, ℝ) → ℝ → ℝ) (y : ℝ → ℝ),
      IsDrivenRetardedLipschitz f 1 1 ∧
      (∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (-1) 0) →
        fbar ψ = ∫ θ, f ψ θ ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) ∧
      ContinuousOn φ (Icc (-1) 0) ∧
      (∀ c : ℝ, ∀ ω : C(ℝ≥0, ℝ),
        IsDrivenRetardedSol 1 f (fun s ↦ circleBrownianProcess (c * s) ω) φ (x c ω)) ∧
      ODE.IsGlobalRetardedSol 1 fbar φ y ∧
      y 0 ≠ y 1 ∧
      ∀ ε > 0, Tendsto (fun c : ℝ ↦
        canonicalWienerMeasure.real {ω | ε ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)})
          atTop (𝓝 0) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let π := @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩
  let g (θ : AddCircle (2 * Real.pi)) : ℝ := (_root_.fourier (T := 2 * Real.pi) 1 θ).re
  have hg_cont : Continuous g := Complex.continuous_re.comp (_root_.fourier 1).continuous
  let f (ψ : ℝ → ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ := -(ψ (-1)) + g θ
  let fbar (ψ : ℝ → ℝ) : ℝ := -(ψ (-1))
  let φ : ℝ → ℝ := fun _ ↦ 1
  have hf : IsDrivenRetardedLipschitz f 1 1 := by
    refine ⟨zero_le_one, fun θ ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_, fun ψ _ ↦ ?_, ⟨1, zero_le_one, fun θ ↦ ?_⟩⟩
    · have hsub : ‖f ψ₁ θ - f ψ₂ θ‖ = ‖(ψ₁ - ψ₂) (-1)‖ := by
        simp only [f, add_sub_add_right_eq_sub, neg_sub_neg]
        rw [← norm_neg, neg_sub]
        rfl
      rw [hsub, one_mul]
      exact norm_apply_le_historySupNorm (hψ₁.sub hψ₂) ⟨le_rfl, by norm_num⟩
    · exact measurable_const.add hg_cont.measurable
    · simp only [f, Pi.zero_apply, neg_zero, zero_add, Real.norm_eq_abs]
      exact norm_fourier_re_le_one θ
  have havg : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (-1) 0) → fbar ψ = ∫ θ, f ψ θ ∂π := by
    intro ψ _
    have hint : Integrable g π :=
      Integrable.of_bound hg_cont.measurable.stronglyMeasurable.aestronglyMeasurable
        1 (ae_of_all _ fun θ ↦ by simpa only [Real.norm_eq_abs] using norm_fourier_re_le_one θ)
    rw [integral_add (integrable_const _) hint, integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul, integral_fourier_re_eq_zero, add_zero]
  have hφ : ContinuousOn φ (Icc (-1) 0) := continuousOn_const
  have hex : ∀ (c : ℝ) (ω : C(ℝ≥0, ℝ)),
      ∃ x : ℝ → ℝ, IsDrivenRetardedSol 1 f (fun s ↦ circleBrownianProcess (c * s) ω) φ x :=
    fun c ω ↦ exists_isDrivenRetardedSol_of_isDrivenRetardedLipschitz
      (τ := 1) (L := 1) zero_le_one hf
      ((isMarkovTwoTimeProcess_circleBrownianProcess.measurable_uncurry).comp
        ((measurable_const.mul measurable_id).prodMk measurable_const)) hφ
  choose x hx using hex
  have hfbar_lip : ODE.IsRetardedLipschitz fbar 1 1 := by
    refine ⟨zero_le_one, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
    have hsub : ‖fbar ψ₁ - fbar ψ₂‖ = ‖(ψ₁ - ψ₂) (-1)‖ := by
      simp only [fbar, neg_sub_neg]
      rw [← norm_neg, neg_sub]
      rfl
    rw [hsub, one_mul]
    exact norm_apply_le_historySupNorm (hψ₁.sub hψ₂) ⟨le_rfl, by norm_num⟩
  obtain ⟨y, hy⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz zero_le_one hfbar_lip hφ
  have hy0 : y 0 = 1 := hy.apply_zero zero_le_one
  have hy_int := fun t ht ↦
    ((ODE.isGlobalRetardedSol_iff_integral zero_le_one hfbar_lip hy.continuousOn).mp hy).2 t ht
  have hy1 : y 1 = 0 := by
    rw [hy_int 1 zero_le_one]
    have hcongr : ∫ s in (0 : ℝ)..1, fbar (historySegment y s) = ∫ _ in (0 : ℝ)..1, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hmem : s + (-1) ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      dsimp only [fbar, historySegment_apply]
      rw [hy.eqOn hmem]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num [φ]
  obtain ⟨Γ, hΓ, γ, hγ, hdecay⟩ := tvDist_circleBrownianSemigroup_exp_decay
  refine ⟨f, fbar, φ, x, y, hf, havg, hφ, hx, hy, by rw [hy0, hy1]; norm_num, fun ε hε ↦ ?_⟩
  exact tendsto_prob_sSup_norm_sub_drivenRetardedSol isMarkovSemigroup_circleBrownianSemigroup
    hΓ hγ hdecay isMarkovTwoTimeProcess_circleBrownianProcess zero_le_one zero_le_one hf havg
    (fun c _ ω ↦ hx c ω) hy hε

/-- **Multi-delay product averaging witness**: on the `n`-channel product circle
`Fin n → AddCircle (2 * Real.pi)` with distinct channel shifts `D i = (i : ℝ)`, the shifted
product circle-Brownian process satisfies `IsMarkovTwoTimeProcess`, exponential TV ergodicity via
`tvDist_piFamilyKernel_le_sum`, and quantitative averaging in probability for the multi-channel
driven RFDE `x'(t) = -x(t - 1) + ∑ i, Re(fourier 1 (Z_i(c * t)))`. -/
theorem exists_multiDelay_product_averaging_witness (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (D : Fin n → ℝ)
      (P : ℝ → Kernel (Fin n → AddCircle (2 * Real.pi)) (Fin n → AddCircle (2 * Real.pi)))
      (π : Measure (Fin n → AddCircle (2 * Real.pi)))
      (Z : ℝ → Ω → (Fin n → AddCircle (2 * Real.pi)))
      (f : (ℝ → ℝ) → (Fin n → AddCircle (2 * Real.pi)) → ℝ)
      (fbar : (ℝ → ℝ) → ℝ) (φ : ℝ → ℝ)
      (x : ℝ → Ω → ℝ → ℝ) (y : ℝ → ℝ),
      Function.Injective D ∧ (∀ i, 0 ≤ D i) ∧
      IsMarkovSemigroup P ∧ IsProbabilityMeasure π ∧
      (∃ Γ > 0, ∃ γ > 0, ∀ t ≥ 0, ∀ θ, tvDist (P t θ) π ≤ Γ * Real.exp (-γ * t)) ∧
      IsMarkovTwoTimeProcess μ P Z ∧
      IsDrivenRetardedLipschitz f 1 1 ∧
      (∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (-1) 0) → fbar ψ = ∫ θ, f ψ θ ∂π) ∧
      (∀ c : ℝ, ∀ ω : Ω, IsDrivenRetardedSol 1 f (fun s ↦ Z (c * s) ω) φ (x c ω)) ∧
      ODE.IsGlobalRetardedSol 1 fbar φ y ∧
      y 0 ≠ y 1 ∧
      ∀ ε > 0, Tendsto (fun c : ℝ ↦
        μ.real {ω | ε ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)}) atTop (𝓝 0) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Ω := Fin n → C(ℝ≥0, ℝ)
  let μ : Measure Ω := Measure.pi (fun _ : Fin n ↦ canonicalWienerMeasure)
  let D : Fin n → ℝ := fun i ↦ (i : ℝ)
  have hD_inj : Function.Injective D := fun i j hij ↦ by
    ext; exact Nat.cast_injective hij
  have hD_nn : ∀ i : Fin n, 0 ≤ D i := fun i ↦ Nat.cast_nonneg i
  let P : ℝ → Kernel (Fin n → AddCircle (2 * Real.pi)) (Fin n → AddCircle (2 * Real.pi)) :=
    fun t ↦ if ht : 0 ≤ t then
      piFamilyKernel (fun _ : Fin n ↦ circleBrownianSemigroup t)
        (fun _ ↦ isMarkovSemigroup_circleBrownianSemigroup.isMarkovKernel ht)
    else 0
  let π₀ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩
  let π : Measure (Fin n → AddCircle (2 * Real.pi)) := Measure.pi (fun _ : Fin n ↦ π₀)
  let Z : ℝ → Ω → (Fin n → AddCircle (2 * Real.pi)) :=
    fun t ω i ↦ circleBrownianProcess (t + D i) (ω i)
  have hP : IsMarkovSemigroup P :=
    isMarkovSemigroup_piFamilyKernel (fun _ : Fin n ↦ isMarkovSemigroup_circleBrownianSemigroup)
  have hZ : IsMarkovTwoTimeProcess μ P Z :=
    isMarkovTwoTimeProcess_pi_shift hD_nn
      (fun _ : Fin n ↦ isMarkovSemigroup_circleBrownianSemigroup)
      (fun _ : Fin n ↦ isMarkovTwoTimeProcess_circleBrownianProcess)
  obtain ⟨Γ₀, hΓ₀, γ, hγ, hdecay₀⟩ := tvDist_circleBrownianSemigroup_exp_decay
  have hdecay : ∀ t ≥ 0, ∀ θ, tvDist (P t θ) π ≤ ((n : ℝ) + 1) * Γ₀ * Real.exp (-γ * t) := by
    intro t ht θ
    dsimp only [P]
    rw [dite_eq_left ht]
    refine (tvDist_piFamilyKernel_le_sum _ θ).trans ?_
    calc ∑ i : Fin n, tvDist (circleBrownianSemigroup t (θ i)) π₀
        ≤ ∑ _i : Fin n, Γ₀ * Real.exp (-γ * t) :=
          Finset.sum_le_sum fun i _ ↦ hdecay₀ t ht (θ i)
      _ = (n : ℝ) * Γ₀ * Real.exp (-γ * t) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ ((n : ℝ) + 1) * Γ₀ * Real.exp (-γ * t) := by
          gcongr; linarith
  let g (θ : AddCircle (2 * Real.pi)) : ℝ := (_root_.fourier (T := 2 * Real.pi) 1 θ).re
  have hg_cont : Continuous g := Complex.continuous_re.comp (_root_.fourier 1).continuous
  let f (ψ : ℝ → ℝ) (θ : Fin n → AddCircle (2 * Real.pi)) : ℝ :=
    -(ψ (-1)) + ∑ i : Fin n, g (θ i)
  let fbar (ψ : ℝ → ℝ) : ℝ := -(ψ (-1))
  let φ : ℝ → ℝ := fun _ ↦ 1
  have hf : IsDrivenRetardedLipschitz f 1 1 := by
    refine ⟨zero_le_one, fun θ ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_, fun ψ _ ↦ ?_,
      ⟨(n : ℝ), by positivity, fun θ ↦ ?_⟩⟩
    · have hsub : ‖f ψ₁ θ - f ψ₂ θ‖ = ‖(ψ₁ - ψ₂) (-1)‖ := by
        simp only [f, add_sub_add_right_eq_sub, neg_sub_neg]
        rw [← norm_neg, neg_sub]
        rfl
      rw [hsub, one_mul]
      exact norm_apply_le_historySupNorm (hψ₁.sub hψ₂) ⟨le_rfl, by norm_num⟩
    · refine measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_)
      exact hg_cont.measurable.comp (measurable_pi_apply i)
    · simp only [f, Pi.zero_apply, neg_zero, zero_add, Real.norm_eq_abs]
      calc |∑ i : Fin n, g (θ i)|
          ≤ ∑ i : Fin n, |g (θ i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ norm_fourier_re_le_one (θ i)
        _ = (n : ℝ) := by simp
  have havg : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (-1) 0) → fbar ψ = ∫ θ, f ψ θ ∂π := by
    intro ψ _
    have hint : ∀ i : Fin n, Integrable (fun θ : Fin n → AddCircle (2 * Real.pi) ↦ g (θ i)) π :=
      fun i ↦ Integrable.of_bound
        (hg_cont.measurable.comp (measurable_pi_apply i)).stronglyMeasurable.aestronglyMeasurable
        1 (ae_of_all _ fun θ ↦ by simpa only [Real.norm_eq_abs] using norm_fourier_re_le_one (θ i))
    have hsum_int : Integrable (fun θ : Fin n → AddCircle (2 * Real.pi) ↦ ∑ i : Fin n, g (θ i))
        π := integrable_finsetSum _ fun i _ ↦ hint i
    have hcoord_zero : ∀ i : Fin n, ∫ θ : Fin n → AddCircle (2 * Real.pi), g (θ i) ∂π = 0 := by
      intro i
      have hmp := (measurePreserving_eval (fun _ : Fin n ↦ π₀) i).map_eq
      calc ∫ θ : Fin n → AddCircle (2 * Real.pi), g (θ i) ∂π
          = ∫ θ, g θ ∂(π.map (Function.eval i)) :=
            (integral_map (measurable_pi_apply i).aemeasurable
              hg_cont.measurable.aestronglyMeasurable).symm
        _ = ∫ θ, g θ ∂π₀ := by rw [hmp]
        _ = 0 := integral_fourier_re_eq_zero
    rw [integral_add (integrable_const _) hsum_int, integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul, integral_finsetSum _ fun i _ ↦ hint i]
    simp [fbar, hcoord_zero]
  have hφ : ContinuousOn φ (Icc (-1) 0) := continuousOn_const
  have hex : ∀ (c : ℝ) (ω : Ω),
      ∃ x : ℝ → ℝ, IsDrivenRetardedSol 1 f (fun s ↦ Z (c * s) ω) φ x :=
    fun c ω ↦ exists_isDrivenRetardedSol_of_isDrivenRetardedLipschitz
      (τ := 1) (L := 1) zero_le_one hf
      (hZ.measurable_uncurry.comp ((measurable_const.mul measurable_id).prodMk measurable_const)) hφ
  choose x hx using hex
  have hfbar_lip : ODE.IsRetardedLipschitz fbar 1 1 := by
    refine ⟨zero_le_one, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
    have hsub : ‖fbar ψ₁ - fbar ψ₂‖ = ‖(ψ₁ - ψ₂) (-1)‖ := by
      simp only [fbar, neg_sub_neg]
      rw [← norm_neg, neg_sub]
      rfl
    rw [hsub, one_mul]
    exact norm_apply_le_historySupNorm (hψ₁.sub hψ₂) ⟨le_rfl, by norm_num⟩
  obtain ⟨y, hy⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz zero_le_one hfbar_lip hφ
  have hy0 : y 0 = 1 := hy.apply_zero zero_le_one
  have hy_int := fun t ht ↦
    ((ODE.isGlobalRetardedSol_iff_integral zero_le_one hfbar_lip hy.continuousOn).mp hy).2 t ht
  have hy1 : y 1 = 0 := by
    rw [hy_int 1 zero_le_one]
    have hcongr : ∫ s in (0 : ℝ)..1, fbar (historySegment y s) = ∫ _ in (0 : ℝ)..1, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      dsimp only [fbar, historySegment_apply]
      rw [hy.eqOn ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num [φ]
  refine ⟨Ω, inferInstance, μ, D, P, π, Z, f, fbar, φ, x, y, hD_inj, hD_nn, hP, inferInstance,
    ⟨((n : ℝ) + 1) * Γ₀, by positivity, γ, hγ, hdecay⟩, hZ, hf, havg, hx, hy,
    by rw [hy0, hy1]; norm_num, fun ε hε ↦ ?_⟩
  exact tendsto_prob_sSup_norm_sub_drivenRetardedSol hP (by positivity) hγ hdecay hZ zero_le_one
    zero_le_one hf havg (fun c _ ω ↦ hx c ω) hy hε

/-- **Sharpness of the averaged vector field**: under the genuinely mixing `circleBrownianProcess`,
replacing the true `haarAddCircle`-average `0` by the wrong averaged field `fbar_wrong ≡ 1` breaks
convergence in probability of `sup_{t ∈ [0, 1]} ‖x c ω t - y t‖`. -/
theorem not_tendsto_drivenRetardedSol_wrong_fbar :
    ∃ (f : (ℝ → ℝ) → AddCircle (2 * Real.pi) → ℝ) (fbar_wrong : (ℝ → ℝ) → ℝ)
      (x : ℝ → C(ℝ≥0, ℝ) → ℝ → ℝ) (y : ℝ → ℝ),
      IsDrivenRetardedLipschitz f 1 0 ∧
      ODE.IsRetardedLipschitz fbar_wrong 1 0 ∧
      (∀ c : ℝ, ∀ ω : C(ℝ≥0, ℝ),
        IsDrivenRetardedSol 1 f (fun s ↦ circleBrownianProcess (c * s) ω) 0 (x c ω)) ∧
      ODE.IsGlobalRetardedSol 1 fbar_wrong 0 y ∧
      ¬ Tendsto (fun c : ℝ ↦ canonicalWienerMeasure.real
        {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)}) atTop (𝓝 0) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let π := @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩
  let g (θ : AddCircle (2 * Real.pi)) : ℝ := (_root_.fourier (T := 2 * Real.pi) 1 θ).re
  have hg_cont : Continuous g := Complex.continuous_re.comp (_root_.fourier 1).continuous
  let f (_ : ℝ → ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ := g θ
  let fbar_true (_ : ℝ → ℝ) : ℝ := 0
  let fbar_wrong (_ : ℝ → ℝ) : ℝ := 1
  have hf : IsDrivenRetardedLipschitz f 1 0 :=
    ⟨le_rfl, fun _ _ _ _ _ ↦ by simp [f], fun _ _ ↦ hg_cont.measurable,
      ⟨1, zero_le_one, fun θ ↦ by
        simpa only [f, Real.norm_eq_abs] using norm_fourier_re_le_one θ⟩⟩
  have havg_true : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (-1) 0) → fbar_true ψ = ∫ θ, f ψ θ ∂π :=
    fun _ _ ↦ integral_fourier_re_eq_zero.symm
  have hfbar_wrong : ODE.IsRetardedLipschitz fbar_wrong 1 0 :=
    ⟨le_rfl, fun _ _ _ _ ↦ by simp [fbar_wrong]⟩
  have hex : ∀ (c : ℝ) (ω : C(ℝ≥0, ℝ)),
      ∃ x : ℝ → ℝ, IsDrivenRetardedSol 1 f (fun s ↦ circleBrownianProcess (c * s) ω) 0 x :=
    fun c ω ↦ exists_isDrivenRetardedSol_of_isDrivenRetardedLipschitz
      (τ := 1) (L := 0) zero_le_one hf
      (isMarkovTwoTimeProcess_circleBrownianProcess.measurable_uncurry.comp
        ((measurable_const.mul measurable_id).prodMk measurable_const)) continuousOn_const
  choose x hx using hex
  let y_true : ℝ → ℝ := fun _ ↦ 0
  have hy_true : ODE.IsGlobalRetardedSol 1 fbar_true 0 y_true :=
    ⟨fun _ _ ↦ rfl, continuousOn_const, fun _ _ ↦ hasDerivWithinAt_const _ _ _⟩
  let y : ℝ → ℝ := fun t ↦ max 0 t
  have hy : ODE.IsGlobalRetardedSol 1 fbar_wrong 0 y := by
    have hcont : ContinuousOn y (Ici (-1)) := (continuous_const.max continuous_id).continuousOn
    refine (ODE.isGlobalRetardedSol_iff_integral zero_le_one hfbar_wrong hcont).mpr
      ⟨fun t ht ↦ by simp [y, ht.2], fun t ht ↦ ?_⟩
    have heq : ∫ s in (0 : ℝ)..t, fbar_wrong (historySegment y s) = t := by
      simp [fbar_wrong]
    rw [heq, Pi.zero_apply, zero_add]
    dsimp only [y]
    rw [max_eq_right ht]
  obtain ⟨Γ, hΓ, γ, hγ, hdecay⟩ := tvDist_circleBrownianSemigroup_exp_decay
  have hconv0 := tendsto_prob_sSup_norm_sub_drivenRetardedSol
    isMarkovSemigroup_circleBrownianSemigroup hΓ hγ hdecay
    isMarkovTwoTimeProcess_circleBrownianProcess zero_le_one zero_le_one hf havg_true
    (fun c _ ω ↦ hx c ω) hy_true (ε := 1 / 2) (by norm_num)
  refine ⟨f, fbar_wrong, x, y, hf, hfbar_wrong, hx, hy, fun hlim ↦ ?_⟩
  have hdisj : ∀ c > 0,
      {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)}ᶜ ⊆
        {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y_true t‖) '' Icc 0 1)} := by
    intro c _ ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hcont1 : ContinuousOn (fun t ↦ ‖x c ω t - y t‖) (Icc 0 1) :=
      ((hx c ω).continuousOn.sub hy.continuousOn).norm.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num)))
    have hbdd1 : BddAbove ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1) :=
      isCompact_Icc.bddAbove_image hcont1
    have hlt1 : |x c ω 1 - 1| < 1 / 2 := by
      have hmem : |x c ω 1 - 1| ∈ (fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1 :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [y, Real.norm_eq_abs]⟩
      exact (le_csSup hbdd1 hmem).trans_lt hω
    have hge_true : (1 / 2 : ℝ) ≤ |x c ω 1| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) (x c ω 1)
      rw [abs_one, abs_sub_comm] at this
      linarith
    have hcont0 : ContinuousOn (fun t ↦ ‖x c ω t - y_true t‖) (Icc 0 1) :=
      ((hx c ω).continuousOn.sub hy_true.continuousOn).norm.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num)))
    have hbdd0 : BddAbove ((fun t ↦ ‖x c ω t - y_true t‖) '' Icc 0 1) :=
      isCompact_Icc.bddAbove_image hcont0
    have hmem0 : |x c ω 1| ∈ (fun t ↦ ‖x c ω t - y_true t‖) '' Icc 0 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [y_true, Real.norm_eq_abs]⟩
    exact hge_true.trans (le_csSup hbdd0 hmem0)
  have hge_one_minus : ∀ c > 0,
      1 - canonicalWienerMeasure.real
          {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y_true t‖) '' Icc 0 1)} ≤
        canonicalWienerMeasure.real
          {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)} := by
    intro c hc
    have h1 := measureReal_mono (hdisj c hc) (measure_ne_top canonicalWienerMeasure _)
    have hsub : 1 - canonicalWienerMeasure.real
        {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)} ≤
        canonicalWienerMeasure.real
        {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)}ᶜ := by
      have hu := measureReal_union_le (μ := canonicalWienerMeasure)
        {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)}
        {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)}ᶜ
      rw [Set.union_compl_self, probReal_univ] at hu
      linarith
    linarith
  have hlim_ge_one : (1 : ℝ) ≤ (0 : ℝ) := by
    have h1 : Tendsto (fun c : ℝ ↦ 1 - canonicalWienerMeasure.real
        {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y_true t‖) '' Icc 0 1)}) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hconv0
    exact le_of_tendsto_of_tendsto h1 hlim ((eventually_gt_atTop (0 : ℝ)).mono hge_one_minus)
  norm_num at hlim_ge_one

/-- **Sharpness of ergodicity**: for the non-ergodic identity Markov semigroup `fun _ ↦ Kernel.id`
on `Bool` with invariant measure `Measure.dirac false` and symmetric coin-flip initial law
`μ = (1/2) δ_false + (1/2) δ_true`, the fast-driven solution fails to converge to the averaged
solution. -/
theorem not_tendsto_drivenRetardedSol_nonergodic_bool :
    ∃ (μ : Measure Bool) (P : ℝ → Kernel Bool Bool) (π : Measure Bool)
      (Z : ℝ → Bool → Bool) (f : (ℝ → ℝ) → Bool → ℝ) (fbar : (ℝ → ℝ) → ℝ)
      (x : ℝ → Bool → ℝ → ℝ) (y : ℝ → ℝ),
      IsMarkovSemigroup P ∧ IsProbabilityMeasure π ∧ (∀ t ≥ 0, (P t).Invariant π) ∧
      IsMarkovTwoTimeProcess μ P Z ∧ IsDrivenRetardedLipschitz f 1 0 ∧
      (∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (-1) 0) → fbar ψ = ∫ b, f ψ b ∂π) ∧
      (∀ c : ℝ, ∀ ω : Bool, IsDrivenRetardedSol 1 f (fun s ↦ Z (c * s) ω) 0 (x c ω)) ∧
      ODE.IsGlobalRetardedSol 1 fbar 0 y ∧
      ¬ Tendsto (fun c : ℝ ↦
        μ.real {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)}) atTop (𝓝 0) := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, one_div]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  let P : ℝ → Kernel Bool Bool := fun _ ↦ Kernel.id
  have hP : IsMarkovSemigroup P := ⟨fun _ _ ↦ inferInstance, rfl, fun _ _ _ _ ↦ by simp [P]⟩
  let π : Measure Bool := Measure.dirac false
  have hinv : ∀ t ≥ 0, (P t).Invariant π := fun _ _ ↦ by
    change Kernel.id ∘ₘ π = π
    simp
  let Z : ℝ → Bool → Bool := fun _ ω ↦ ω
  have hZ : IsMarkovTwoTimeProcess μ P Z := by
    refine ⟨hμ_prob, measurable_snd, fun u v _ _ F G _ _ _ _ ↦ ?_⟩
    simp [P, Z, Kernel.id_apply, integral_dirac]
  let f (_ : ℝ → ℝ) (b : Bool) : ℝ := if b then 1 else 0
  let fbar (_ : ℝ → ℝ) : ℝ := 0
  have hf : IsDrivenRetardedLipschitz f 1 0 :=
    ⟨le_rfl, fun _ _ _ _ _ ↦ by simp [f], fun _ _ ↦ measurable_of_countable _,
      ⟨1, zero_le_one, fun b ↦ by by_cases hb : b <;> simp [f, hb]⟩⟩
  have havg : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (-1) 0) → fbar ψ = ∫ b, f ψ b ∂π :=
    fun _ _ ↦ by simp [f, fbar, π]
  let x (_ : ℝ) (ω : Bool) (t : ℝ) : ℝ := if ω then max 0 t else 0
  have hx : ∀ c : ℝ, ∀ ω : Bool, IsDrivenRetardedSol 1 f (fun s ↦ Z (c * s) ω) 0 (x c ω) := by
    intro c ω
    have hx_cont : ContinuousOn (x c ω) (Ici (-1)) := by
      by_cases hω : ω
      · simp only [x, hω]; exact (continuous_const.max continuous_id).continuousOn
      · simp only [x, hω]; exact continuousOn_const
    refine (isDrivenRetardedSol_iff_integral zero_le_one hf measurable_const hx_cont).mpr
      ⟨fun t ht ↦ by by_cases hω : ω <;> simp [x, hω, ht.2], fun t ht ↦ ?_⟩
    by_cases hω : ω
    · simp [x, f, hω, max_eq_right ht]
    · simp [x, f, hω]
  let y : ℝ → ℝ := fun _ ↦ 0
  have hy : ODE.IsGlobalRetardedSol 1 fbar 0 y :=
    ⟨fun _ _ ↦ rfl, continuousOn_const, fun _ _ ↦ hasDerivWithinAt_const _ _ _⟩
  refine ⟨μ, P, π, Z, f, fbar, x, y, hP, inferInstance, hinv, hZ, hf, havg, hx, hy, fun hlim ↦ ?_⟩
  have hset : ∀ c : ℝ,
      {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)} = {true} := by
    intro c
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    by_cases hω : ω
    · have himg : (fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1 = Icc 0 1 := by
        ext r
        simp only [Set.mem_image, Set.mem_Icc, x, y, hω, ↓reduceIte, sub_zero, Real.norm_eq_abs]
        exact ⟨fun ⟨t, ht, hr⟩ ↦ by rw [← hr, max_eq_right ht.1, abs_of_nonneg ht.1]; exact ht,
          fun hr ↦ ⟨r, hr, by rw [max_eq_right hr.1, abs_of_nonneg hr.1]⟩⟩
      rw [himg, csSup_Icc zero_le_one]
      norm_num [hω]
    · have himg : (fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1 = {0} := by
        ext r; simp [x, y, hω]
      rw [himg, csSup_singleton]
      norm_num [hω]
  have hconst : ∀ c : ℝ,
      μ.real {ω | (1 / 2 : ℝ) ≤ sSup ((fun t ↦ ‖x c ω t - y t‖) '' Icc 0 1)} = 1 / 2 := by
    intro c
    rw [hset c, Measure.real]
    simp [μ]
  simp_rw [hconst] at hlim
  have h12 : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h12

end Witnesses

end ProbabilityTheory
