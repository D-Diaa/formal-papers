module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import PaperLib.Probability.StochasticDifferentialEquation.FiniteHorizonLipschitz.Defs

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Process.HittingTime

/-!
# Ball-Exit Localization and A Priori $L^2$ Moment Bounds for Lipschitz Itô SDEs

This module establishes the ball-exit stopping localization and a priori $L^2$ moment propagation
estimates for multidimensional Lipschitz Itô stochastic differential equations
$$\mathrm{d}X_t = b(X_t)\,\mathrm{d}t + \sigma(X_t)\,\mathrm{d}B_t, \qquad X_0 = \xi,$$
on a raw filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$:

1. **Ball-exit localization (`ProbabilityTheory.exists_ball_stopped_seq_of_solvesMultidimItoSDE`)**:
   passes to the ambient null-augmentation filtration $\mathcal{G} = \mathcal{F}^P$, constructs an
   everywhere continuous $\mathcal{G}$-adapted modification $X'$, and truncates $X'$ by the initial
   ball event $\{\lVert X'_0\rVert \le R + 1\}$ and first exit time $\tau_R = \inf\{t \ge 0 :
   \lVert X'_t\rVert \ge R + 1\}$, producing uniformly bounded `IsMultiItoProcess` approximations
   converging pathwise to $X$ on $[0, T]$.
2. **A priori $L^2$ moment propagation and `BrownianIntegrable` upgrade
   (`ProbabilityTheory.memLp_and_integral_sq_le_of_solvesMultidimItoSDE`)**: combines the $L^2$
   Itô process bound (`IsMultiItoProcess.integral_sq_le_of_le`), Grönwall's inequality
   (`TauCeti.le_mul_exp_of_le_add_mul_integral`), and Fatou's lemma to show $\sup_{t \le T}
   \mathbb{E}[\lVert X_t\rVert^2] \le C$ and upgrade the stopped drift and diffusion coefficients
   to `BrownianIntegrable ℱ P` (along with global versions
   `ProbabilityTheory.brownianIntegrable_diff_of_forall_solvesMultidimItoSDE` and
   `ProbabilityTheory.isMultiItoProcess_coord_of_forall_solvesMultidimItoSDE`).

## Main declarations

* `ProbabilityTheory.multiItoQuadVar_sub_ae_eq`
* `ProbabilityTheory.integral_timeMeasure_prod_const_add_mul`
* `ProbabilityTheory.exists_ball_stopped_seq_of_solvesMultidimItoSDE`
* `ProbabilityTheory.memLp_and_integral_sq_le_of_solvesMultidimItoSDE`
* `ProbabilityTheory.brownianIntegrable_diff_of_forall_solvesMultidimItoSDE`
* `ProbabilityTheory.isMultiItoProcess_coord_of_forall_solvesMultidimItoSDE`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Private ball-exit localization and quadratic variation helpers -/

section LocalizationHelpers

private lemma stopped_ball_norm_le {d : ℕ} {Ω : Type*} {X : ℝ≥0 → Ω → Euc(d)} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) {R : ℕ} (h0 : ‖X 0 ω‖ ≤ (R : ℝ) + 1) (t : ℝ≥0) :
    ‖stoppedProcess X (hittingAfter X (Metric.ball (0 : Euc(d)) ((R : ℝ) + 1))ᶜ 0) t ω‖ ≤
      (R : ℝ) + 1 := by
  let U : Set (Euc(d)) := Metric.ball 0 ((R : ℝ) + 1)
  let τ := hittingAfter X Uᶜ 0
  by_cases ht : (t : WithTop ℝ≥0) < τ ω
  · rw [stoppedProcess_eq_of_le ht.le]
    have hlt : ‖X t ω‖ < (R : ℝ) + 1 := by
      simpa only [U, Metric.mem_ball, dist_zero_right] using
        (not_not.mp fun hc' ↦ not_le_of_gt ht (hittingAfter_le_of_mem zero_le hc') : X t ω ∈ U)
    exact hlt.le
  · have hle : τ ω ≤ t := le_of_not_gt ht
    obtain ⟨v, hv_eq, -, _⟩ := (Metric.isOpen_ball (x := (0 : Euc(d)))
      (ε := (R : ℝ) + 1)).isClosed_compl.exists_hittingAfter_eq hc
      (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have hv_τ : τ ω = v := hv_eq
    have hval : stoppedProcess X τ t ω = X v ω := by
      rw [stoppedProcess_eq_of_ge hle, hv_τ]; rfl
    rw [hval]; by_contra hgt; push Not at hgt
    let mid : ℝ := ((R : ℝ) + 1 + ‖X v ω‖) / 2
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ v)
      (continuous_norm.comp hc).continuousOn
      ⟨(show ‖X 0 ω‖ < mid by dsimp only [mid]; linarith).le,
       (show mid < ‖X v ω‖ by dsimp only [mid]; linarith).le⟩
    have hw_norm : ‖X w ω‖ = mid := hw_eq
    have hw_lt : (w : WithTop ℝ≥0) < τ ω := by
      rw [hv_τ, WithTop.coe_lt_coe]
      exact lt_of_le_of_ne hw_mem.2 fun hweq ↦ by
        rw [hweq] at hw_norm; dsimp only [mid] at hw_norm; linarith
    exact not_le_of_gt hw_lt (hittingAfter_le_of_mem hw_mem.1 fun hwU ↦ by
      have : ‖X w ω‖ < (R : ℝ) + 1 := by
        simpa only [U, Metric.mem_ball, dist_zero_right] using hwU
      dsimp only [mid] at hw_norm; linarith)

private lemma continuous_stoppedProcess_of_continuous {Ω β : Type*} [TopologicalSpace β]
    {X : ℝ≥0 → Ω → β} (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous (fun t ↦ stoppedProcess X τ t ω) := by
  cases hτ : τ ω with
  | top =>
    refine (hc ω).congr fun t ↦ ?_
    rw [stoppedProcess_eq_of_le (hτ ▸ le_top)]
  | coe v =>
    refine Continuous.congr ((hc ω).comp (continuous_id.min (continuous_const (y := v)))) fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    by_cases htv : t ≤ v
    · rw [stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.mpr htv), min_eq_left htv]
    · have hvt : v ≤ t := (lt_of_not_ge htv).le
      rw [stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.mpr hvt), hτ, min_eq_right hvt]
      rfl

/-- Pathwise increment decomposition of `multiItoQuadVar H` over `Set.Ioc s t` (`s ≤ t`). -/
theorem multiItoQuadVar_sub_ae_eq {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j)) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, multiItoQuadVar H t ω - multiItoQuadVar H s ω =
      ∫ u in Set.Ioc s t, (∑ j : ι, (H j u ω) ^ 2) ∂nnvolume := by
  have hall : ∀ᵐ ω ∂P, ∀ j : ι, IntegrableOn (fun u ↦ (H j u ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
    rw [ae_all_iff]
    intro j
    exact (hH j).ae_integrableOn_sq.mono fun ω hω ↦ hω t
  filter_upwards [hall] with ω hω
  simp only [multiItoQuadVar_apply, itoQuadVar_apply]
  have hsub (j : ι) :
      (∫ u in Set.Ioc 0 t, (H j u ω) ^ 2 ∂nnvolume) -
        (∫ u in Set.Ioc 0 s, (H j u ω) ^ 2 ∂nnvolume) =
      ∫ u in Set.Ioc s t, (H j u ω) ^ 2 ∂nnvolume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hω j).mono_set (Set.Ioc_subset_Ioc_right hst))
        ((hω j).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s)))),
      add_sub_cancel_left]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hsub]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (hω j).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s)))]

/-- Fubini evaluation of `∫ p, (c₁ + c₂ * g p.1 p.2) ∂((timeMeasure s).prod P)`. -/
theorem integral_timeMeasure_prod_const_add_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : ℝ≥0) (c₁ c₂ : ℝ) {g : ℝ≥0 → Ω → ℝ}
    (hg : Integrable (Function.uncurry g) ((timeMeasure s).prod P)) :
    ∫ p, (c₁ + c₂ * g p.1 p.2) ∂((timeMeasure s).prod P) =
      c₁ * (s : ℝ) + c₂ * ∫ u in (0 : ℝ)..(s : ℝ), (∫ ω, g u.toNNReal ω ∂P) := by
  have hfin : IsFiniteMeasure ((timeMeasure s).prod P) := by infer_instance
  rw [integral_add (f := fun _ : ℝ≥0 × Ω ↦ c₁) (g := fun p : ℝ≥0 × Ω ↦ c₂ * g p.1 p.2)
      (integrable_const c₁) (hg.const_mul c₂),
    integral_const, smul_eq_mul, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := P), mul_one, integral_const_mul,
    integral_timeMeasure_prod_eq_intervalIntegral s hg,
    timeMeasure_eq_nnvolume_restrict, Measure.restrict_apply_univ,
    nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm (s : ℝ) c₁]

/-- Ball-exit stopping localization sequence on the ambient null-augmentation filtration
`ℱ.ambientNullAugmentation P` for any strong solution `X` on `[0, T]` with globally Lipschitz
coefficients `(b, σ)`. -/
theorem exists_ball_stopped_seq_of_solvesMultidimItoSDE
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P) :
    let 𝒢 := ℱ.ambientNullAugmentation P
    let hB' : IsFilteredIndepPreBrownian 𝒢 B P :=
      IsFilteredIndepPreBrownian.ambientNullAugmentation hB
    ∃ (X_R : ℕ → ℝ≥0 → Ω → Euc(d)) (X₀_R : ℕ → Ω → Euc(d))
      (b_R : ℕ → Fin d → ℝ≥0 → Ω → ℝ) (σ_R : ℕ → Fin d → Fin m → ℝ≥0 → Ω → ℝ),
      (∀ R, StronglyAdapted 𝒢 (X_R R)) ∧
      (∀ R ω, Continuous (fun t ↦ X_R R t ω)) ∧
      (∀ R s ω, ‖X_R R s ω‖ ≤ (R : ℝ) + 1) ∧
      (∀ R ω, ‖X₀_R R ω‖ ≤ ‖X₀ ω‖) ∧
      (∀ R, ∃ M : ℝ, 0 ≤ M ∧
        (∀ i s ω, |b_R R i s ω| ≤ M) ∧ (∀ i j s ω, |σ_R R i j s ω| ≤ M)) ∧
      (∀ R i, IsMultiItoProcess 𝒢 B P
        (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' ·)
        (stoppedCoordProcess T (X_R R) i) (fun ω ↦ (X₀_R R ω).ofLp i)
        (fun s ω ↦ if s ≤ T then b_R R i s ω else 0)
        (fun j s ω ↦ if s ≤ T then σ_R R i j s ω else 0)) ∧
      (∀ R, ∀ s ≤ T, ∀ ω,
        (∑ i : Fin d, (b_R R i s ω) ^ 2 ≤ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X_R R s ω‖ ^ 2) ∧
        (∑ i : Fin d, ∑ j : Fin m, (σ_R R i j s ω) ^ 2 ≤
          2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X_R R s ω‖ ^ 2)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun R : ℕ ↦ X_R R t ω) atTop (𝓝 (X t ω))) := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' : IsFilteredIndepPreBrownian 𝒢 B P :=
    IsFilteredIndepPreBrownian.ambientNullAugmentation hB
  obtain ⟨X', hX'_ad, hX'_cont, hX'_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hX.stronglyAdapted.adapted hX.ae_continuous
  have hX'_sa : StronglyAdapted 𝒢 X' := fun t ↦ (hX'_ad t).stronglyMeasurable
  have hσ'_loc (i : Fin d) (j : Fin m) :
      LocallyBrownianIntegrable 𝒢 P (fun s ω ↦ σ (X' s ω) i j) :=
    locallyBrownianIntegrable_of_adapted_continuous
      (fun s ↦ (hcoeff.continuous_diff_entry i j).measurable.comp (hX'_ad s))
      (fun ω ↦ (hcoeff.continuous_diff_entry i j).comp (hX'_cont ω))
  have hb'_loc (i : Fin d) :
      LocallyBrownianIntegrable 𝒢 P (fun s ω ↦ (b (X' s ω)).ofLp i) :=
    locallyBrownianIntegrable_of_adapted_continuous
      (fun s ↦ ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        hcoeff.continuous_drift).measurable.comp (hX'_ad s))
      (fun ω ↦ ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        hcoeff.continuous_drift).comp (hX'_cont ω))
  have hX'_solves : SolvesMultidimItoSDE hB' T X₀ b σ X' := by
    refine ⟨hX'_sa, .of_forall hX'_cont, fun i ↦ .of_forall fun ω ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (hcoeff.continuous_drift.comp (hX'_cont ω))).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self,
      hσ'_loc, fun t ht i ↦ ?_⟩
    have hM_eq : multiLocalItoIntegral hB' (fun j s ω ↦ σ (X' s ω) i j) t =ᵐ[P]
        multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t := by
      have hall : ∀ᵐ ω ∂P, ∀ j : Fin m,
          (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).localItoIntegral
            (fun s ω' ↦ σ (X' s ω') i j) t ω =
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω' ↦ σ (X s ω') i j) t ω := by
        rw [ae_all_iff]
        intro j
        have h1 :=
          ((IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB'
            j).localItoIntegral_congr_indist (hB_cont j) (hσ'_loc i j)
            ((hX.locallyBrownianIntegrable i j).isStronglyPredictable.mono
              (predictable_mono (ℱ.le_ambientNullAugmentation P)))
            (fun _ ↦ hX'_ind.mono fun ω hω ↦ .of_forall fun s ↦ by rw [hω s])).ae_eq_eval t
        have h2 :=
          ((hB.coord_isFilteredPreBrownianReal j).localItoIntegral_ambientNullAugmentation_indist
            (hB_cont j) (hX.locallyBrownianIntegrable i j)).ae_eq_eval t
        exact h1.trans h2
      filter_upwards [hall] with ω hω
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun j _ ↦ hω j
    filter_upwards [hX'_ind, hX.ae_eq ht i, hM_eq] with ω hωX hωeq hωM
    rw [hωX t, hωeq, hωM]
    congr 2
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [hωX s.toNNReal]
  have hall_path : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, X' t ω = X t ω) ∧
      (∀ t ≤ T, ∀ i : Fin d, (X' t ω).ofLp i = (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t, (b (X' s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB' (fun j s ω' ↦ σ (X' s ω') i j) t ω) := by
    filter_upwards [hX'_ind,
      hX'_solves.ae_forall_le_eq_setIntegral_Ioc hB_cont hcoeff.continuous_drift] with ω h1 h2
    exact ⟨h1, h2⟩
  let A_R (R : ℕ) : Set Ω := {ω | ‖X' 0 ω‖ ≤ (R : ℝ) + 1}
  have hA_meas (R : ℕ) : MeasurableSet[𝒢 0] (A_R R) :=
    (continuous_norm.measurable.comp (hX'_ad 0)) measurableSet_Iic
  let τ_R (R : ℕ) : Ω → WithTop ℝ≥0 :=
    hittingAfter X' (Metric.ball (0 : Euc(d)) ((R : ℝ) + 1))ᶜ 0
  have hτ_stop (R : ℕ) : IsStoppingTime 𝒢 (τ_R R) :=
    hX'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hX'_cont Metric.isOpen_ball 0
  let X_R (R : ℕ) (t : ℝ≥0) (ω : Ω) : Euc(d) :=
    if ω ∈ A_R R then stoppedProcess X' (τ_R R) t ω else 0
  let X₀_R (R : ℕ) (ω : Ω) : Euc(d) := if ω ∈ A_R R then X₀ ω else 0
  let b_R (R : ℕ) (i : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if ω ∈ A_R R ∧ (s : WithTop ℝ≥0) ≤ τ_R R ω then (b (X' s ω)).ofLp i else 0
  let σ_R (R : ℕ) (i : Fin d) (j : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if ω ∈ A_R R ∧ (s : WithTop ℝ≥0) ≤ τ_R R ω then σ (X' s ω) i j else 0
  have hXR_sa (R : ℕ) : StronglyAdapted 𝒢 (X_R R) := fun t ↦ by
    have hsp := hX'_sa.stoppedProcess hX'_cont (hτ_stop R) t
    have heq : X_R R t = (A_R R).indicator (stoppedProcess X' (τ_R R) t) := by
      ext ω; rfl
    rw [heq]
    exact hsp.indicator (𝒢.mono bot_le (A_R R) (hA_meas R))
  have hXR_cont (R : ℕ) (ω : Ω) : Continuous (fun t ↦ X_R R t ω) := by
    dsimp only [X_R]; split_ifs with hω
    · exact continuous_stoppedProcess_of_continuous hX'_cont (τ_R R) ω
    · exact continuous_const
  have hXR_norm (R : ℕ) (s : ℝ≥0) (ω : Ω) : ‖X_R R s ω‖ ≤ (R : ℝ) + 1 := by
    dsimp only [X_R]
    split_ifs with hω
    · exact @stopped_ball_norm_le d Ω X' ω (hX'_cont ω) R hω s
    · rw [norm_zero]; positivity
  have hactive_norm (R : ℕ) {s : ℝ≥0} {ω : Ω} (hω : ω ∈ A_R R)
      (hs : (s : WithTop ℝ≥0) ≤ τ_R R ω) :
      X_R R s ω = X' s ω ∧ ‖X' s ω‖ ≤ (R : ℝ) + 1 := by
    have hsp : stoppedProcess X' (τ_R R) s ω = X' s ω := stoppedProcess_eq_of_le hs
    have hxr : X_R R s ω = X' s ω := by simp [X_R, hω, hsp]
    exact ⟨hxr, hxr ▸ hXR_norm R s ω⟩
  have h1_loc : LocallyBrownianIntegrable 𝒢 P (1 : ℝ≥0 → Ω → ℝ) :=
    locallyBrownianIntegrable_of_adapted_continuous (fun _ ↦ measurable_const)
      (fun _ ↦ continuous_const)
  have hindA_pred (R : ℕ) :
      IsStronglyPredictable 𝒢 (fun (_ : ℝ≥0) ω ↦ (A_R R).indicator (1 : Ω → ℝ) ω) := by
    have hsa : StronglyAdapted 𝒢 (fun (_ : ℝ≥0) ω ↦ (A_R R).indicator (1 : Ω → ℝ) ω) :=
      fun _ ↦ (measurable_const.indicator
        ((𝒢.mono bot_le) (A_R R) (hA_meas R))).stronglyMeasurable
    exact hsa.isStronglyPredictable_of_continuous (fun _ ↦ continuous_const)
  have hite_τ_pred (R : ℕ) :
      IsStronglyPredictable 𝒢
        (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ_R R ω then (1 : ℝ) else 0) :=
    (h1_loc.ite_le (hτ_stop R)).isStronglyPredictable
  refine ⟨X_R, X₀_R, b_R, σ_R, hXR_sa, hXR_cont, hXR_norm, ?_, ?_, ?_, ?_, ?_⟩
  · intro R ω
    dsimp only [X₀_R]; split_ifs <;> simp [norm_nonneg]
  · intro R
    let M : ℝ := max (‖b 0‖ + L * ((R : ℝ) + 1))
      (√(2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ((R : ℝ) + 1) ^ 2))
    have hM0 : 0 ≤ M := le_trans (add_nonneg (norm_nonneg _)
      (mul_nonneg hcoeff.nonneg (by positivity))) (le_max_left _ _)
    refine ⟨M, hM0, fun i s ω ↦ ?_, fun i j s ω ↦ ?_⟩
    · dsimp only [b_R]; split_ifs with hact
      · obtain ⟨_, hnorm⟩ := hactive_norm R hact.1 hact.2
        exact ((abs_ofLp_le_norm (b (X' s ω)) i).trans
          ((hcoeff.norm_drift_le (X' s ω)).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hcoeff.nonneg)))).trans
          (le_max_left _ _)
      · rw [abs_zero]; exact hM0
    · dsimp only [σ_R]; split_ifs with hact
      · obtain ⟨_, hnorm⟩ := hactive_norm R hact.1 hact.2
        have hfr : sdeFrobeniusSq (σ (X' s ω)) ≤
            2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ((R : ℝ) + 1) ^ 2 :=
          (hcoeff.sdeFrobeniusSq_diff_le (X' s ω)).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)))
        exact ((abs_entry_le_sqrt_sdeFrobeniusSq (σ (X' s ω)) i j).trans
          (Real.sqrt_le_sqrt hfr)).trans (le_max_right _ _)
      · rw [abs_zero]; exact hM0
  · intro R i
    have hb_pred : IsStronglyPredictable 𝒢 (b_R R i) := by
      have heq : b_R R i = fun (s : ℝ≥0) ω ↦
          ((A_R R).indicator (1 : Ω → ℝ) ω) *
            ((if (s : WithTop ℝ≥0) ≤ τ_R R ω then (1 : ℝ) else 0) * (b (X' s ω)).ofLp i) := by
        ext s ω; dsimp only [b_R]
        by_cases hA : ω ∈ A_R R
        · by_cases hs : (s : WithTop ℝ≥0) ≤ τ_R R ω
          · rw [ite_eq_left ⟨hA, hs⟩, Set.indicator_of_mem hA, ite_eq_left hs,
              Pi.one_apply, one_mul, one_mul]
          · rw [ite_eq_right (fun h ↦ hs h.2), ite_eq_right hs, zero_mul, mul_zero]
        · rw [ite_eq_right (fun h ↦ hA h.1), Set.indicator_of_notMem hA, zero_mul]
      rw [heq]; exact (hindA_pred R).mul ((hite_τ_pred R).mul (hb'_loc i).isStronglyPredictable)
    have hσ_pred (j : Fin m) : IsStronglyPredictable 𝒢 (σ_R R i j) := by
      have heq : σ_R R i j = fun (s : ℝ≥0) ω ↦
          ((A_R R).indicator (1 : Ω → ℝ) ω) *
            ((if (s : WithTop ℝ≥0) ≤ τ_R R ω then (1 : ℝ) else 0) * σ (X' s ω) i j) := by
        ext s ω; dsimp only [σ_R]
        by_cases hA : ω ∈ A_R R
        · by_cases hs : (s : WithTop ℝ≥0) ≤ τ_R R ω
          · rw [ite_eq_left ⟨hA, hs⟩, Set.indicator_of_mem hA, ite_eq_left hs,
              Pi.one_apply, one_mul, one_mul]
          · rw [ite_eq_right (fun h ↦ hs h.2), ite_eq_right hs, zero_mul, mul_zero]
        · rw [ite_eq_right (fun h ↦ hA h.1), Set.indicator_of_notMem hA, zero_mul]
      rw [heq]; exact (hindA_pred R).mul ((hite_τ_pred R).mul (hσ'_loc i j).isStronglyPredictable)
    have hite_T : IsStronglyPredictable 𝒢
        (fun (s : ℝ≥0) (_ : Ω) ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
      (h1_loc.ite_le (isStoppingTime_const 𝒢 T)).isStronglyPredictable
    have hb_cut_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ if s ≤ T then b_R R i s ω else 0) := by
      have heq : (fun s ω ↦ if s ≤ T then b_R R i s ω else 0) =
          fun (s : ℝ≥0) ω ↦ (if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then (1 : ℝ) else 0) *
            b_R R i s ω := by
        ext s ω; by_cases hs : s ≤ T
        · rw [ite_eq_left hs, ite_eq_left (WithTop.coe_le_coe.mpr hs), one_mul]
        · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs (WithTop.coe_le_coe.mp h)), zero_mul]
      rw [heq]; exact hite_T.mul hb_pred
    have hσ_cut_pred (j : Fin m) :
        IsStronglyPredictable 𝒢 (fun s ω ↦ if s ≤ T then σ_R R i j s ω else 0) := by
      have heq : (fun s ω ↦ if s ≤ T then σ_R R i j s ω else 0) =
          fun (s : ℝ≥0) ω ↦ (if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then (1 : ℝ) else 0) *
            σ_R R i j s ω := by
        ext s ω; by_cases hs : s ≤ T
        · rw [ite_eq_left hs, ite_eq_left (WithTop.coe_le_coe.mpr hs), one_mul]
        · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs (WithTop.coe_le_coe.mp h)), zero_mul]
      rw [heq]; exact hite_T.mul (hσ_pred j)
    have hb_bi : BrownianIntegrable 𝒢 P (fun s ω ↦ if s ≤ T then b_R R i s ω else 0) := by
      let M_b : ℝ := ‖b 0‖ + L * ((R : ℝ) + 1)
      have hMb0 : 0 ≤ M_b := add_nonneg (norm_nonneg _) (mul_nonneg hcoeff.nonneg (by positivity))
      refine brownianIntegrable_of_uniform_L2_bound_general hb_cut_pred
        fun _ ↦ ⟨M_b ^ 2, fun t _ ↦ ?_⟩
      have hmem : MemLp (fun ω ↦ if t ≤ T then b_R R i t ω else 0) 2 P :=
        MemLp.of_bound ((hb_cut_pred.stronglyAdapted t).mono (𝒢.le t)).aestronglyMeasurable M_b
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; dsimp only [b_R]; split_ifs with ht hact
            · obtain ⟨_, hnorm⟩ := hactive_norm R hact.1 hact.2
              exact (abs_ofLp_le_norm (b (X' t ω)) i).trans ((hcoeff.norm_drift_le (X' t ω)).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hcoeff.nonneg)))
            · rw [abs_zero]; exact hMb0
            · rw [abs_zero]; exact hMb0)
      refine ⟨hmem, ?_⟩
      calc ∫ ω, (if t ≤ T then b_R R i t ω else 0) ^ 2 ∂P
          ≤ ∫ _ : Ω, M_b ^ 2 ∂P := integral_mono hmem.integrable_sq (integrable_const _) fun ω ↦ by
            rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            dsimp only [b_R]; split_ifs with ht hact
            · obtain ⟨_, hnorm⟩ := hactive_norm R hact.1 hact.2
              exact (abs_ofLp_le_norm (b (X' t ω)) i).trans ((hcoeff.norm_drift_le (X' t ω)).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hcoeff.nonneg)))
            · rw [abs_zero]; exact hMb0
            · rw [abs_zero]; exact hMb0
        _ = M_b ^ 2 := by simp
    have hσ_bi (j : Fin m) :
        BrownianIntegrable 𝒢 P (fun s ω ↦ if s ≤ T then σ_R R i j s ω else 0) := by
      let M_s : ℝ := √(2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ((R : ℝ) + 1) ^ 2)
      have hMs0 : 0 ≤ M_s := Real.sqrt_nonneg _
      refine brownianIntegrable_of_uniform_L2_bound_general (hσ_cut_pred j)
        fun _ ↦ ⟨M_s ^ 2, fun t _ ↦ ?_⟩
      have hmem : MemLp (fun ω ↦ if t ≤ T then σ_R R i j t ω else 0) 2 P :=
        MemLp.of_bound (((hσ_cut_pred j).stronglyAdapted t).mono (𝒢.le t)).aestronglyMeasurable M_s
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; dsimp only [σ_R]; split_ifs with ht hact
            · obtain ⟨_, hnorm⟩ := hactive_norm R hact.1 hact.2
              have hfr : sdeFrobeniusSq (σ (X' t ω)) ≤
                  2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ((R : ℝ) + 1) ^ 2 :=
                (hcoeff.sdeFrobeniusSq_diff_le (X' t ω)).trans
                  (add_le_add le_rfl (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)))
              exact (abs_entry_le_sqrt_sdeFrobeniusSq (σ (X' t ω)) i j).trans
                (Real.sqrt_le_sqrt hfr)
            · rw [abs_zero]; exact hMs0
            · rw [abs_zero]; exact hMs0)
      refine ⟨hmem, ?_⟩
      calc ∫ ω, (if t ≤ T then σ_R R i j t ω else 0) ^ 2 ∂P
          ≤ ∫ _ : Ω, M_s ^ 2 ∂P := integral_mono hmem.integrable_sq (integrable_const _) fun ω ↦ by
            rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            dsimp only [σ_R]; split_ifs with ht hact
            · obtain ⟨_, hnorm⟩ := hactive_norm R hact.1 hact.2
              have hfr : sdeFrobeniusSq (σ (X' t ω)) ≤
                  2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ((R : ℝ) + 1) ^ 2 :=
                (hcoeff.sdeFrobeniusSq_diff_le (X' t ω)).trans
                  (add_le_add le_rfl (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)))
              exact (abs_entry_le_sqrt_sdeFrobeniusSq (σ (X' t ω)) i j).trans
                (Real.sqrt_le_sqrt hfr)
            · rw [abs_zero]; exact hMs0
            · rw [abs_zero]; exact hMs0
        _ = M_s ^ 2 := by simp
    have hX0R_sm : StronglyMeasurable[𝒢 0] (fun ω ↦ (X₀_R R ω).ofLp i) := by
      have hX₀_sm : StronglyMeasurable[𝒢 0] X₀ :=
        (hX₀_meas.mono (ℱ.le_ambientNullAugmentation P 0) le_rfl).stronglyMeasurable
      have heq : (fun ω ↦ (X₀_R R ω).ofLp i) =
          (A_R R).indicator (fun ω ↦ (X₀ ω).ofLp i) := by
        ext ω; dsimp only [X₀_R, Set.indicator]; split_ifs <;> simp
      rw [heq]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
        hX₀_sm).indicator (hA_meas R)
    have hX0R_lp : MemLp (fun ω ↦ (X₀_R R ω).ofLp i) 2 P :=
      hX₀_L2.mono ((hX0R_sm.mono (𝒢.le 0)).aestronglyMeasurable) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
        dsimp only [X₀_R]; split_ifs
        · exact abs_ofLp_le_norm (X₀ ω) i
        · simp [norm_nonneg])
    let b_cut : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then b_R R i s ω else 0
    let σ_cut : Fin m → ℝ≥0 → Ω → ℝ := fun j s ω ↦ if s ≤ T then σ_R R i j s ω else 0
    have hτR_zero_of_notMem {ω : Ω} (hω : ω ∉ A_R R) : τ_R R ω = 0 := by
      have h0_out : X' 0 ω ∈ (Metric.ball (0 : Euc(d)) ((R : ℝ) + 1))ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        exact (lt_of_not_ge hω).le
      have hle : τ_R R ω ≤ (0 : WithTop ℝ≥0) := hittingAfter_le_of_mem le_rfl h0_out
      have hge : (0 : WithTop ℝ≥0) ≤ τ_R R ω := by
        dsimp only [τ_R, hittingAfter_def]
        split_ifs with hex
        · exact WithTop.coe_le_coe.mpr (le_csInf hex fun _ hu ↦ hu.1)
        · exact le_top
      exact le_antisymm hle hge
    have hdec (t : ℝ≥0) : stoppedCoordProcess T (X_R R) i t =ᵐ[P] fun ω ↦
        (X₀_R R ω).ofLp i + (∫ s in Set.Ioc 0 t, b_cut s ω ∂nnvolume) +
          ∑ j : Fin m,
            (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).itoIntegral
              (σ_cut j) t ω := by
      let τ_T : Ω → WithTop ℝ≥0 := τ_R R ⊓ fun _ ↦ (T : WithTop ℝ≥0)
      have hτT_stop : IsStoppingTime 𝒢 τ_T := (hτ_stop R).min (isStoppingTime_const 𝒢 T)
      have hM_stop_eq : ∀ᵐ ω ∂P, ∀ j : Fin m,
          stoppedProcess
            ((IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).localItoIntegral
              (fun s ω' ↦ σ (X' s ω') i j)) τ_T t ω =
          (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).itoIntegral
            (σ_cut j) t ω := by
        rw [ae_all_iff]
        intro j
        let hWj := IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j
        let G : ℝ≥0 → Ω → ℝ := fun s ω' ↦
          if (s : WithTop ℝ≥0) ≤ τ_T ω' then σ (X' s ω') i j else 0
        have hG_Ioc (S : ℝ≥0) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 S) (ω' : Ω) :
            G s ω' = σ_cut j s ω' := by
          dsimp only [G, τ_T, σ_cut, σ_R, Pi.inf_apply]
          by_cases hA : ω' ∈ A_R R
          · by_cases hsR : (s : WithTop ℝ≥0) ≤ τ_R R ω'
            · by_cases hsT : s ≤ T
              · rw [ite_eq_left (le_inf hsR (WithTop.coe_le_coe.mpr hsT)),
                  ite_eq_left hsT, ite_eq_left ⟨hA, hsR⟩]
              · rw [ite_eq_right (fun h ↦ hsT (WithTop.coe_le_coe.mp (h.trans (min_le_right _ _)))),
                  ite_eq_right hsT]
            · rw [ite_eq_right (fun h ↦ hsR (h.trans (min_le_left _ _)))]
              by_cases hsT : s ≤ T
              · rw [ite_eq_left hsT, ite_eq_right (fun h ↦ hsR h.2)]
              · rw [ite_eq_right hsT]
          · have h0 : τ_R R ω' = 0 := hτR_zero_of_notMem hA
            have hnot : ¬ (s : WithTop ℝ≥0) ≤ min (τ_R R ω') (T : WithTop ℝ≥0) := by
              rw [h0]; intro hle
              have hs0 : (s : WithTop ℝ≥0) ≤ 0 := hle.trans (min_le_left _ _)
              exact hs.1.not_ge (WithTop.coe_le_coe.mp hs0)
            rw [ite_eq_right hnot]
            by_cases hsT : s ≤ T
            · rw [ite_eq_left hsT, ite_eq_right (fun h ↦ hA h.1)]
            · rw [ite_eq_right hsT]
        let M_s : ℝ := √(2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ((R : ℝ) + 1) ^ 2)
        have hMs0 : 0 ≤ M_s := Real.sqrt_nonneg _
        have hG_pred : IsStronglyPredictable 𝒢 G :=
          ((hσ'_loc i j).ite_le hτT_stop).isStronglyPredictable
        have hnull (S : ℝ≥0) :
            ((timeMeasure S).prod P) ((Set.Ioc 0 S)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
          rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
            Set.compl_inter_self, measure_empty, zero_mul]
        have hG_bi : BrownianIntegrable 𝒢 P G := by
          refine ⟨hG_pred, fun S ↦ ?_⟩
          rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
          refine MemLp.of_bound ((hG_pred.mono 𝒢.predictable_le_prod).aestronglyMeasurable) M_s ?_
          filter_upwards [compl_mem_ae_iff.mpr (hnull S)] with p hp
          have hpIoc : p.1 ∈ Set.Ioc 0 S := by simpa using hp
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, hG_Ioc S p.1 hpIoc p.2]
          dsimp only [σ_cut, σ_R]; split_ifs with ht hact
          · obtain ⟨_, hnorm⟩ := hactive_norm R hact.1 hact.2
            have hfr : sdeFrobeniusSq (σ (X' p.1 p.2)) ≤
                2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ((R : ℝ) + 1) ^ 2 :=
              (hcoeff.sdeFrobeniusSq_diff_le (X' p.1 p.2)).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)))
            exact (abs_entry_le_sqrt_sdeFrobeniusSq (σ (X' p.1 p.2)) i j).trans
              (Real.sqrt_le_sqrt hfr)
          · rw [abs_zero]; exact hMs0
          · rw [abs_zero]; exact hMs0
        have h1 := (hWj.stoppedProcess_localItoIntegral_indist (hB_cont j)
          (hσ'_loc i j) hτT_stop).ae_eq_eval t
        have h2 := (hWj.localItoIntegral_eq_itoIntegral_indist (hB_cont j) hG_bi).ae_eq_eval t
        have h3 := (hWj.itoIntegral_congr_indist (hB_cont j) hG_bi (hσ_cut_pred j)
          (fun S ↦ Filter.Eventually.mono (compl_mem_ae_iff.mpr (hnull S)) fun p hp ↦
            hG_Ioc S p.1 (by simpa using hp) p.2)).ae_eq_eval t
        filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
        exact hω1.trans (hω2.trans hω3)
      have hM_zero0 : ∀ᵐ ω ∂P, ∀ j : Fin m,
          (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).localItoIntegral
            (fun s ω' ↦ σ (X' s ω') i j) 0 ω = 0 := by
        rw [ae_all_iff]
        intro j
        exact (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB'
          j).localItoIntegral_zero_time_ae_eq (hB_cont j) (hσ'_loc i j)
      filter_upwards [stoppedCoordProcess_ae_eq_min (.of_forall (hXR_cont R)) T i,
        hall_path, hM_stop_eq, hM_zero0] with ω hsc ⟨_, hX'eq⟩ hMω hM0
      rw [hsc t]
      by_cases hA : ω ∈ A_R R
      · let u : ℝ≥0 := min (min t T) ((τ_R R ω).untopD (min t T))
        have hu_le_min : u ≤ min t T := min_le_left _ _
        have hu_le_t : u ≤ t := hu_le_min.trans (min_le_left t T)
        have hu_le_T : u ≤ T := hu_le_min.trans (min_le_right t T)
        have hsp_eq : stoppedProcess X' (τ_R R) (min t T) ω = X' u ω := by
          cases hτ : τ_R R ω with
          | top =>
            have hu : u = min t T := by dsimp only [u]; rw [hτ, WithTop.untopD_top, min_self]
            rw [hu, stoppedProcess_eq_of_le (hτ ▸ le_top)]
          | coe v =>
            have hu : u = min (min t T) v := by dsimp only [u]; rw [hτ, WithTop.untopD_coe]
            by_cases htv : min t T ≤ v
            · rw [hu, min_eq_left htv, stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.mpr htv)]
            · have hvt : v ≤ min t T := (lt_of_not_ge htv).le
              rw [hu, min_eq_right hvt, stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.mpr hvt),
                hτ]
              rfl
        have hM_u : ∀ j : Fin m,
            stoppedProcess
              ((IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).localItoIntegral
                (fun s ω' ↦ σ (X' s ω') i j)) τ_T t ω =
            (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).localItoIntegral
              (fun s ω' ↦ σ (X' s ω') i j) u ω := by
          intro j
          cases hτ : τ_R R ω with
          | top =>
            have hu : u = min t T := by dsimp only [u]; rw [hτ, WithTop.untopD_top, min_self]
            have hτT : τ_T ω = (T : WithTop ℝ≥0) := by
              dsimp only [τ_T, Pi.inf_apply]; rw [hτ, top_inf_eq]
            rw [hu]
            by_cases htT : t ≤ T
            · rw [min_eq_left htT, stoppedProcess_eq_of_le (hτT ▸ WithTop.coe_le_coe.mpr htT)]
            · have hTt : T ≤ t := (lt_of_not_ge htT).le
              rw [min_eq_right hTt, stoppedProcess_eq_of_ge (hτT ▸ WithTop.coe_le_coe.mpr hTt),
                hτT]
              rfl
          | coe v =>
            have hu : u = min (min t T) v := by dsimp only [u]; rw [hτ, WithTop.untopD_coe]
            have hτT : τ_T ω = ((min v T : ℝ≥0) : WithTop ℝ≥0) := by
              dsimp only [τ_T, Pi.inf_apply]; rw [hτ]; rfl
            have hmin_eq : min t (min v T) = u := by
              rw [hu]; ac_rfl
            by_cases htm : t ≤ min v T
            · rw [← hmin_eq, min_eq_left htm,
                stoppedProcess_eq_of_le (hτT ▸ WithTop.coe_le_coe.mpr htm)]
            · have hmt : min v T ≤ t := (lt_of_not_ge htm).le
              rw [← hmin_eq, min_eq_right hmt,
                stoppedProcess_eq_of_ge (hτT ▸ WithTop.coe_le_coe.mpr hmt), hτT]
              rfl
        have hIoc_iff (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 t) :
            (s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ_R R ω) ↔ s ≤ u := by
          cases hτ : τ_R R ω with
          | top =>
            have hu : u = min t T := by dsimp only [u]; rw [hτ, WithTop.untopD_top, min_self]
            rw [hu]; exact ⟨fun h ↦ le_min hs.2 h.1, fun h ↦ ⟨h.trans (min_le_right t T), le_top⟩⟩
          | coe v =>
            have hu : u = min (min t T) v := by dsimp only [u]; rw [hτ, WithTop.untopD_coe]
            rw [hu, WithTop.coe_le_coe]
            exact ⟨fun h ↦ le_min (le_min hs.2 h.1) h.2,
              fun h ↦ ⟨h.trans ((min_le_left _ _).trans (min_le_right t T)),
                h.trans (min_le_right _ _)⟩⟩
        have hint_b : IntegrableOn (fun s ↦ (b (X' s ω)).ofLp i) (Set.Ioc 0 t) nnvolume :=
          (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
            (hcoeff.continuous_drift.comp (hX'_cont ω))).continuousOn.integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have hdrift_eq : (∫ s in Set.Ioc 0 u, (b (X' s ω)).ofLp i ∂nnvolume) =
            ∫ s in Set.Ioc 0 t, b_cut s ω ∂nnvolume := by
          have h1 : ∫ s in Set.Ioc 0 u, b_cut s ω ∂nnvolume =
              ∫ s in Set.Ioc 0 u, (b (X' s ω)).ofLp i ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              have hcond := (hIoc_iff s ⟨hs.1, hs.2.trans hu_le_t⟩).mpr hs.2
              dsimp only [b_cut, b_R]
              rw [ite_eq_left hcond.1, ite_eq_left ⟨hA, hcond.2⟩]
          have h2 : ∫ s in Set.Ioc u t, b_cut s ω ∂nnvolume = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              have hnot : ¬ (s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ_R R ω) :=
                fun hcond ↦ hs.1.not_ge
                  ((hIoc_iff s ⟨(zero_le (a := u)).trans_lt hs.1, hs.2⟩).mp hcond)
              dsimp only [b_cut, b_R]
              by_cases hsT : s ≤ T
              · rw [ite_eq_left hsT, ite_eq_right (fun h ↦ hnot ⟨hsT, h.2⟩)]
              · rw [ite_eq_right hsT]
          have hcut_int : IntegrableOn (fun s ↦ b_cut s ω) (Set.Ioc 0 t) nnvolume := by
            rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := u)) hu_le_t]
            refine IntegrableOn.union
              ((hint_b.mono_set (Set.Ioc_subset_Ioc_right hu_le_t)).congr_fun
                (fun s hs ↦ by
                  have hcond := (hIoc_iff s ⟨hs.1, hs.2.trans hu_le_t⟩).mpr hs.2
                  dsimp only [b_cut, b_R]
                  rw [ite_eq_left hcond.1, ite_eq_left ⟨hA, hcond.2⟩])
                measurableSet_Ioc)
              ((integrableOn_zero (μ := nnvolume) (s := Set.Ioc u t)).congr_fun
                (fun s hs ↦ by
                  have hnot : ¬ (s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ_R R ω) :=
                    fun hcond ↦ hs.1.not_ge
                      ((hIoc_iff s ⟨(zero_le (a := u)).trans_lt hs.1, hs.2⟩).mp hcond)
                  dsimp only [b_cut, b_R]
                  by_cases hsT : s ≤ T
                  · rw [ite_eq_left hsT, ite_eq_right (fun h ↦ hnot ⟨hsT, h.2⟩)]
                  · rw [ite_eq_right hsT])
                measurableSet_Ioc)
          rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := u)) hu_le_t,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hcut_int.mono_set (Set.Ioc_subset_Ioc_right hu_le_t))
              (hcut_int.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := u)))),
            h1, h2, add_zero]
        have hXR_val : (X_R R (min t T) ω).ofLp i = (X' u ω).ofLp i := by
          simp only [X_R, hA, ↓reduceIte, hsp_eq]
        rw [hXR_val, hX'eq u hu_le_T i, multiLocalItoIntegral_apply]
        simp only [X₀_R, hA, ↓reduceIte]
        rw [hdrift_eq]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ (hM_u j).symm.trans (hMω j)
      · have h0 : τ_T ω = 0 := by
          dsimp only [τ_T, Pi.inf_apply]; rw [hτR_zero_of_notMem hA, zero_min]
        have hM_zero : ∀ j : Fin m,
            (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).itoIntegral
              (σ_cut j) t ω = 0 := by
          intro j
          rw [← hMω j, stoppedProcess_eq_of_ge (h0 ▸ bot_le), h0]
          exact hM0 j
        have hdrift0 : ∫ s in Set.Ioc 0 t, b_cut s ω ∂nnvolume = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by simp [b_cut, b_R, hA]
        simp only [X_R, X₀_R, hA, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, hdrift0, zero_add]
        exact (Finset.sum_eq_zero fun j _ ↦ hM_zero j).symm
    rw [isMultiItoProcess_iff]
    refine ⟨hX0R_sm, hX0R_lp, isStronglyPredictable_stoppedCoordProcess (hXR_sa R) T i,
      ae_continuous_stoppedCoordProcess (.of_forall (hXR_cont R)) T i, fun t ↦ ?_,
      hb_bi, hσ_bi, hdec⟩
    have hrhs_lp : MemLp (fun ω ↦ (X₀_R R ω).ofLp i + (∫ s in Set.Ioc 0 t, b_cut s ω ∂nnvolume) +
        ∑ j : Fin m, (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).itoIntegral
          (σ_cut j) t ω) 2 P :=
      (hX0R_lp.add (memLp_and_integral_sq_integral_Ioc_le_general hb_bi t).1).add
        (memLp_finsetSum Finset.univ fun j _ ↦
          (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' j).memLp_itoIntegral
            (hB_cont j) (hσ_bi j) t)
    exact hrhs_lp.ae_eq (hdec t).symm
  · intro R s hs ω
    refine ⟨?_, ?_⟩
    · by_cases hact : ω ∈ A_R R ∧ (s : WithTop ℝ≥0) ≤ τ_R R ω
      · obtain ⟨hxr, _⟩ := hactive_norm R hact.1 hact.2
        have hsum : ∑ i : Fin d, (b_R R i s ω) ^ 2 = ‖b (X' s ω)‖ ^ 2 := by
          rw [euclideanSpace_norm_sq]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [b_R]; rw [ite_eq_left hact]
        rw [hsum, ← hxr]
        exact hcoeff.norm_drift_sq_le (X_R R s ω)
      · have h0 : ∑ i : Fin d, (b_R R i s ω) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by dsimp only [b_R]; rw [ite_eq_right hact]; ring
        rw [h0]; positivity
    · by_cases hact : ω ∈ A_R R ∧ (s : WithTop ℝ≥0) ≤ τ_R R ω
      · obtain ⟨hxr, _⟩ := hactive_norm R hact.1 hact.2
        have hsum : ∑ i : Fin d, ∑ j : Fin m, (σ_R R i j s ω) ^ 2 =
            sdeFrobeniusSq (σ (X' s ω)) := by
          rw [sdeFrobeniusSq_def]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [σ_R]; rw [ite_eq_left hact]
        rw [hsum, ← hxr]
        exact hcoeff.sdeFrobeniusSq_diff_le (X_R R s ω)
      · have h0 : ∑ i : Fin d, ∑ j : Fin m, (σ_R R i j s ω) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            dsimp only [σ_R]; rw [ite_eq_right hact]; ring
        rw [h0]
        exact add_nonneg (mul_nonneg (by norm_num) (sdeFrobeniusSq_nonneg _)) (by positivity)
  · filter_upwards [hall_path] with ω ⟨hX'X, _⟩ t ht
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
      (hX'_cont ω).continuousOn
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt M
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hMR : M < (R : ℝ) + 1 := by
      have : (R₀ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
      linarith
    have hA : ω ∈ A_R R := by
      change ‖X' 0 ω‖ ≤ (R : ℝ) + 1
      exact (hM 0 ⟨zero_le, zero_le⟩).trans hMR.le
    have hτ_gt : (t : WithTop ℝ≥0) < τ_R R ω := by
      by_contra hle; push Not at hle
      obtain ⟨u, hu_mem, hu_out⟩ := (Metric.isOpen_ball (x := (0 : Euc(d)))
        (ε := (R : ℝ) + 1)).isClosed_compl.hittingAfter_le_iff (hX'_cont ω) |>.mp hle
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hu_out
      exact hu_out.not_gt ((hM u ⟨hu_mem.1, hu_mem.2.trans ht⟩).trans_lt hMR)
    simp only [X_R, hA, ↓reduceIte, stoppedProcess_eq_of_le hτ_gt.le, hX'X t]

end LocalizationHelpers

/-! ### A priori $L^2$ moment propagation and `BrownianIntegrable` upgrade -/

section L2Moments

/-- **A priori $L^2$ moment propagation and `BrownianIntegrable` upgrade**: for any strong
solution `X` on `[0, T]` with globally Lipschitz coefficients `(b, σ)` and $L^2(\mathcal{F}_0, P)$
initial datum `X₀`, `‖X t‖` is uniformly bounded in $L^2(P)$ on `[0, T]`, and the stopped
drift and diffusion processes on `[0, T]` belong to `BrownianIntegrable ℱ P`. -/
theorem memLp_and_integral_sq_le_of_solvesMultidimItoSDE
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ≤ T, MemLp (fun ω ↦ ‖X t ω‖) 2 P ∧ ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ C) ∧
      (∀ i : Fin d, BrownianIntegrable ℱ P
        (fun s ω ↦ if s ≤ T then (b (stoppedStateProcess T X s ω)).ofLp i else 0)) ∧
      (∀ i : Fin d, ∀ j : Fin m, BrownianIntegrable ℱ P
        (fun s ω ↦ if s ≤ T then σ (X s ω) i j else 0)) := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  obtain ⟨X_R, X₀_R, b_R, σ_R, hXR_sa, hXR_cont, hXR_norm, hX0R_norm, _, hMulti, hgrowth, hlim⟩ :=
    exists_ball_stopped_seq_of_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  let c₀ : ℝ := 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
    6 * ((T : ℝ) + (m : ℝ)) * (‖b 0‖ ^ 2 + sdeFrobeniusSq (σ 0)) * (T : ℝ)
  let K₀ : ℝ := 12 * ((T : ℝ) + (m : ℝ)) * L ^ 2
  have hc₀_nn : 0 ≤ c₀ := add_nonneg
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (add_nonneg (sq_nonneg _) (sdeFrobeniusSq_nonneg _))) T.coe_nonneg)
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (sq_nonneg _)
  let C : ℝ := c₀ * Real.exp (K₀ * (T : ℝ))
  have hC0 : 0 ≤ C := mul_nonneg hc₀_nn (Real.exp_pos _).le
  have hbound_R (R : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      ∫ ω, ‖X_R R t ω‖ ^ 2 ∂P ≤ C := by
    let Y_R (i : Fin d) := stoppedCoordProcess T (X_R R) i
    let φ (r : ℝ) : ℝ := ∫ ω, ‖X_R R r.toNNReal ω‖ ^ 2 ∂P
    have hXR_mem (s : ℝ≥0) : MemLp (fun ω ↦ ‖X_R R s ω‖) 2 P :=
      MemLp.of_bound (((hXR_sa R s).norm).mono (𝒢.le s)).aestronglyMeasurable
        ((R : ℝ) + 1) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hXR_norm R s ω)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 (T : ℝ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_of_dominated (bound := fun _ ↦ ((R : ℝ) + 1) ^ 2)
        (fun r ↦ (hXR_mem r.1.toNNReal).integrable_sq.aestronglyMeasurable)
        (fun r ↦ .of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hXR_norm R r.1.toNNReal ω) 2)
        (integrable_const _) (.of_forall fun ω ↦ ?_)
      exact ((hXR_cont R ω).norm.comp (continuous_real_toNNReal.comp continuous_subtype_val)).pow 2
    have hφ_gron : ∀ r ∈ Set.Icc 0 (T : ℝ), φ r ≤ c₀ + K₀ * ∫ u in (0 : ℝ)..r, φ u := by
      intro r hr
      let s : ℝ≥0 := r.toNNReal
      have hsT : s ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]; exact hr.2
      have hsr : (s : ℝ) = r := Real.coe_toNNReal r hr.1
      have hXR_prod_mem : MemLp (fun p : ℝ≥0 × Ω ↦ ‖X_R R p.1 p.2‖) 2 ((timeMeasure s).prod P) := by
        have hmeas : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ‖X_R R p.1 p.2‖)
            ((timeMeasure s).prod P) := by
          have hps := isStronglyPredictable_predictableLeftSample (hXR_sa R)
          have heq : (fun p : ℝ≥0 × Ω ↦ ‖X_R R p.1 p.2‖) =
              fun p ↦ ‖predictableLeftSample (X_R R) p.1 p.2‖ := by
            ext ⟨u, ω⟩; rw [predictableLeftSample_eq_of_continuous (hXR_cont R ω) u]
          rw [heq]
          exact ((hps.mono 𝒢.predictable_le_prod).norm).aestronglyMeasurable
        exact MemLp.of_bound hmeas ((R : ℝ) + 1) (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hXR_norm R p.1 p.2)
      have hφ_eq_sum : φ r = ∑ i : Fin d, ∫ ω, (Y_R i s ω) ^ 2 ∂P := by
        dsimp only [φ]
        have hsum_norm : (fun ω ↦ ‖X_R R s ω‖ ^ 2) =
            fun ω ↦ ∑ i : Fin d, (X_R R s ω).ofLp i ^ 2 := by
          ext ω; exact euclideanSpace_norm_sq _
        rw [hsum_norm, integral_finsetSum Finset.univ fun i _ ↦
          ((hXR_mem s).mono
            ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
              (hXR_sa R s)).mono (𝒢.le s)).aestronglyMeasurable)
            (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
              exact abs_ofLp_le_norm (X_R R s ω) i)).integrable_sq]
        refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
        filter_upwards [stoppedCoordProcess_ae_eq_min (.of_forall (hXR_cont R)) T i] with ω hω
        dsimp only [Y_R]
        rw [hω s, min_eq_left hsT]
      have hcoord_le (i : Fin d) : ∫ ω, (Y_R i s ω) ^ 2 ∂P ≤
          3 * (∫ ω, (X₀_R R ω).ofLp i ^ 2 ∂P) +
            3 * (s : ℝ) * (∫ p, (if p.1 ≤ T then b_R R i p.1 p.2 else 0) ^ 2
              ∂((timeMeasure s).prod P)) +
            3 * (m : ℝ) * ∑ j : Fin m, ∫ p, (if p.1 ≤ T then σ_R R i j p.1 p.2 else 0) ^ 2
              ∂((timeMeasure s).prod P) := by
        have h := (hMulti R i).integral_sq_le_of_le (fun j ↦ hB_cont j) (le_refl s)
        simpa only [Fintype.card_fin] using h
      have hX0_sum : ∑ i : Fin d, ∫ ω, (X₀_R R ω).ofLp i ^ 2 ∂P ≤ ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := by
        have hX0R_mem (i : Fin d) : MemLp (fun ω ↦ (X₀_R R ω).ofLp i) 2 P :=
          (isMultiItoProcess_iff.mp (hMulti R i)).2.1
        rw [← integral_finsetSum Finset.univ fun i _ ↦ (hX0R_mem i).integrable_sq]
        refine integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ (hX0R_mem i).integrable_sq)
          hX₀_L2.integrable_sq fun ω ↦ ?_
        rw [← euclideanSpace_norm_sq (X₀_R R ω)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hX0R_norm R ω) 2
      have hdom_b : Integrable (fun p : ℝ≥0 × Ω ↦ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X_R R p.1 p.2‖ ^ 2)
          ((timeMeasure s).prod P) :=
        (integrable_const _).add (hXR_prod_mem.integrable_sq.const_mul _)
      have hdom_σ :
          Integrable (fun p : ℝ≥0 × Ω ↦ 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X_R R p.1 p.2‖ ^ 2)
            ((timeMeasure s).prod P) :=
        (integrable_const _).add (hXR_prod_mem.integrable_sq.const_mul _)
      have hnull_s : ((timeMeasure s).prod P) ((Set.Ioc 0 s)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty, zero_mul]
      have hb_int_i (i : Fin d) :
          Integrable (fun p : ℝ≥0 × Ω ↦ (if p.1 ≤ T then b_R R i p.1 p.2 else 0) ^ 2)
            ((timeMeasure s).prod P) :=
        ((isMultiItoProcess_iff.mp (hMulti R i)).2.2.2.2.2.1.memLp_timeMeasure s).integrable_sq
      have hσ_int_ij (i : Fin d) (j : Fin m) :
          Integrable (fun p : ℝ≥0 × Ω ↦ (if p.1 ≤ T then σ_R R i j p.1 p.2 else 0) ^ 2)
            ((timeMeasure s).prod P) :=
        (((isMultiItoProcess_iff.mp (hMulti R i)).2.2.2.2.2.2.1 j).memLp_timeMeasure
          s).integrable_sq
      have hb_sum_le :
          (∑ i : Fin d, ∫ p, (if p.1 ≤ T then b_R R i p.1 p.2 else 0) ^ 2
            ∂((timeMeasure s).prod P)) ≤
            2 * ‖b 0‖ ^ 2 * r + 2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hb_int_i i]
        calc ∫ p, ∑ i : Fin d, (if p.1 ≤ T then b_R R i p.1 p.2 else 0) ^ 2
              ∂((timeMeasure s).prod P)
            ≤ ∫ p, (2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X_R R p.1 p.2‖ ^ 2) ∂((timeMeasure s).prod P) := by
              refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hb_int_i i)
                hdom_b ?_
              filter_upwards [compl_mem_ae_iff.mpr hnull_s] with p hp
              have hp1 : p.1 ≤ T := (by simpa using hp : p.1 ∈ Set.Ioc 0 s).2.trans hsT
              simp only [hp1, ↓reduceIte]
              exact (hgrowth R p.1 hp1 p.2).1
          _ = 2 * ‖b 0‖ ^ 2 * r + 2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u := by
              rw [integral_timeMeasure_prod_const_add_mul s (2 * ‖b 0‖ ^ 2) (2 * L ^ 2)
                (g := fun u ω ↦ ‖X_R R u ω‖ ^ 2) hXR_prod_mem.integrable_sq, hsr]
      have hσ_sum_le :
          (∑ i : Fin d, ∑ j : Fin m,
            ∫ p, (if p.1 ≤ T then σ_R R i j p.1 p.2 else 0) ^ 2 ∂((timeMeasure s).prod P)) ≤
            2 * sdeFrobeniusSq (σ 0) * r + 2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u := by
        have hinner (i : Fin d) :
            (∑ j : Fin m, ∫ p, (if p.1 ≤ T then σ_R R i j p.1 p.2 else 0) ^ 2
              ∂((timeMeasure s).prod P)) =
            ∫ p, (∑ j : Fin m, (if p.1 ≤ T then σ_R R i j p.1 p.2 else 0) ^ 2)
              ∂((timeMeasure s).prod P) :=
          (integral_finsetSum Finset.univ fun j _ ↦ hσ_int_ij i j).symm
        simp_rw [hinner]
        rw [← integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hσ_int_ij i j]
        calc ∫ p, ∑ i : Fin d, ∑ j : Fin m, (if p.1 ≤ T then σ_R R i j p.1 p.2 else 0) ^ 2
              ∂((timeMeasure s).prod P)
            ≤ ∫ p, (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X_R R p.1 p.2‖ ^ 2)
              ∂((timeMeasure s).prod P) := by
              refine integral_mono_ae
                (integrable_finsetSum Finset.univ fun i _ ↦
                  integrable_finsetSum Finset.univ fun j _ ↦ hσ_int_ij i j)
                hdom_σ ?_
              filter_upwards [compl_mem_ae_iff.mpr hnull_s] with p hp
              have hp1 : p.1 ≤ T := (by simpa using hp : p.1 ∈ Set.Ioc 0 s).2.trans hsT
              simp only [hp1, ↓reduceIte]
              exact (hgrowth R p.1 hp1 p.2).2
          _ = 2 * sdeFrobeniusSq (σ 0) * r + 2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u := by
              rw [integral_timeMeasure_prod_const_add_mul s (2 * sdeFrobeniusSq (σ 0)) (2 * L ^ 2)
                (g := fun u ω ↦ ‖X_R R u ω‖ ^ 2) hXR_prod_mem.integrable_sq, hsr]
      have hsr_le_T : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
      have hb_nn : 0 ≤ ∑ i : Fin d,
          ∫ p, (if p.1 ≤ T then b_R R i p.1 p.2 else 0) ^ 2 ∂((timeMeasure s).prod P) :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hσ_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin m,
          ∫ p, (if p.1 ≤ T then σ_R R i j p.1 p.2 else 0) ^ 2 ∂((timeMeasure s).prod P) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      calc φ r = ∑ i : Fin d, ∫ ω, (Y_R i s ω) ^ 2 ∂P := hφ_eq_sum
        _ ≤ ∑ i : Fin d, (3 * (∫ ω, (X₀_R R ω).ofLp i ^ 2 ∂P) +
              3 * (s : ℝ) * (∫ p, (if p.1 ≤ T then b_R R i p.1 p.2 else 0) ^ 2
                ∂((timeMeasure s).prod P)) +
              3 * (m : ℝ) * ∑ j : Fin m, ∫ p, (if p.1 ≤ T then σ_R R i j p.1 p.2 else 0) ^ 2
                ∂((timeMeasure s).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ hcoord_le i
        _ = 3 * (∑ i : Fin d, ∫ ω, (X₀_R R ω).ofLp i ^ 2 ∂P) +
              3 * (s : ℝ) * (∑ i : Fin d, ∫ p, (if p.1 ≤ T then b_R R i p.1 p.2 else 0) ^ 2
                ∂((timeMeasure s).prod P)) +
              3 * (m : ℝ) * (∑ i : Fin d, ∑ j : Fin m,
                ∫ p, (if p.1 ≤ T then σ_R R i j p.1 p.2 else 0) ^ 2 ∂((timeMeasure s).prod P)) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
              3 * (T : ℝ) * (2 * ‖b 0‖ ^ 2 * r + 2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u) +
              3 * (m : ℝ) * (2 * sdeFrobeniusSq (σ 0) * r +
                2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u) := by
            refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hX0_sum (by norm_num)) ?_) ?_
            · calc 3 * (s : ℝ) * (∑ i : Fin d,
                    ∫ p, (if p.1 ≤ T then b_R R i p.1 p.2 else 0) ^ 2 ∂((timeMeasure s).prod P))
                  ≤ 3 * (T : ℝ) * (∑ i : Fin d,
                      ∫ p, (if p.1 ≤ T then b_R R i p.1 p.2 else 0) ^ 2
                        ∂((timeMeasure s).prod P)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hsr_le_T (by norm_num)) hb_nn
                _ ≤ 3 * (T : ℝ) * (2 * ‖b 0‖ ^ 2 * r + 2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u) :=
                    mul_le_mul_of_nonneg_left hb_sum_le (by positivity)
            · exact mul_le_mul_of_nonneg_left hσ_sum_le (by positivity)
        _ ≤ 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
              3 * (T : ℝ) * (2 * ‖b 0‖ ^ 2 * (T : ℝ) + 2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u) +
              3 * (m : ℝ) * (2 * sdeFrobeniusSq (σ 0) * (T : ℝ) +
                2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u) := by
            have hfr0 : 0 ≤ sdeFrobeniusSq (σ 0) := sdeFrobeniusSq_nonneg _
            refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hr.2 (by positivity)) le_rfl)
              (by positivity))) (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hr.2 (by positivity)) le_rfl) (by positivity))
        _ ≤ c₀ + K₀ * ∫ u in (0 : ℝ)..r, φ u := by
            have h1 : 0 ≤ 6 * (T : ℝ) * sdeFrobeniusSq (σ 0) * (T : ℝ) :=
              mul_nonneg (mul_nonneg (by positivity) (sdeFrobeniusSq_nonneg _)) T.coe_nonneg
            have h2 : 0 ≤ 6 * (m : ℝ) * ‖b 0‖ ^ 2 * (T : ℝ) := by positivity
            have h3 : 0 ≤ 6 * ((T : ℝ) + (m : ℝ)) * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u :=
              mul_nonneg (by positivity)
                (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦
                  integral_nonneg fun _ ↦ sq_nonneg _)
            have heq : 3 * (T : ℝ) * (2 * ‖b 0‖ ^ 2 * (T : ℝ) +
                  2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u) +
                3 * (m : ℝ) * (2 * sdeFrobeniusSq (σ 0) * (T : ℝ) +
                  2 * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u) +
                (6 * (T : ℝ) * sdeFrobeniusSq (σ 0) * (T : ℝ) + 6 * (m : ℝ) * ‖b 0‖ ^ 2 * (T : ℝ) +
                  6 * ((T : ℝ) + (m : ℝ)) * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u) =
                6 * ((T : ℝ) + (m : ℝ)) * (‖b 0‖ ^ 2 + sdeFrobeniusSq (σ 0)) * (T : ℝ) +
                  12 * ((T : ℝ) + (m : ℝ)) * L ^ 2 * ∫ u in (0 : ℝ)..r, φ u := by ring
            dsimp only [c₀, K₀]
            linarith
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK₀_nn hφ_gron
      (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    rw [sub_zero] at hgron
    have hφ_t : φ (t : ℝ) = ∫ ω, ‖X_R R t ω‖ ^ 2 ∂P := by
      dsimp only [φ]; simp only [Real.toNNReal_coe]
    calc ∫ ω, ‖X_R R t ω‖ ^ 2 ∂P = φ (t : ℝ) := hφ_t.symm
      _ ≤ c₀ * Real.exp (K₀ * (t : ℝ)) := hgron
      _ ≤ C := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hK₀_nn)) hc₀_nn
  have hX_L2 : ∀ t ≤ T, MemLp (fun ω ↦ ‖X t ω‖) 2 P ∧ ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ C := by
    intro t ht
    have hlim_enorm : ∀ᵐ ω ∂P,
        Tendsto (fun R : ℕ ↦ ENNReal.ofReal (‖X_R R t ω‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (‖X t ω‖ ^ 2))) := by
      filter_upwards [hlim] with ω hω
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((continuous_norm.tendsto _).comp (hω t ht)).pow 2)
    have hXR_meas (R : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (‖X_R R t ω‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((((hXR_sa R t).norm).pow 2).mono (𝒢.le t)).measurable)
    have hXR_lint (R : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (‖X_R R t ω‖ ^ 2) ∂P ≤ ENNReal.ofReal C := by
      have hmem : MemLp (fun ω ↦ ‖X_R R t ω‖) 2 P :=
        MemLp.of_bound (((hXR_sa R t).norm).mono (𝒢.le t)).aestronglyMeasurable
          ((R : ℝ) + 1) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hXR_norm R t ω)
      rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbound_R R ht)
    have hX_lint : ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 2) ∂P ≤ ENNReal.ofReal C := by
      calc ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 2) ∂P
          = ∫⁻ ω, liminf (fun R : ℕ ↦ ENNReal.ofReal (‖X_R R t ω‖ ^ 2)) atTop ∂P :=
            lintegral_congr_ae (hlim_enorm.mono fun ω hω ↦ hω.liminf_eq.symm)
        _ ≤ liminf (fun R : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (‖X_R R t ω‖ ^ 2) ∂P) atTop :=
            lintegral_liminf_le hXR_meas
        _ ≤ ENNReal.ofReal C :=
            liminf_le_of_le (by isBoundedDefault) fun b hb ↦
              let ⟨n, hn1, hn2⟩ := (hb.and (Filter.Eventually.of_forall hXR_lint)).exists
              hn1.trans hn2
    have hX_meas : AEStronglyMeasurable (fun ω ↦ ‖X t ω‖) P :=
      (((hX.stronglyAdapted t).norm).mono (ℱ.le t)).aestronglyMeasurable
    have hX_sq_int : Integrable (fun ω ↦ ‖X t ω‖ ^ 2) P := by
      refine ⟨hX_meas.pow 2, ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ ω, ‖‖X t ω‖ ^ 2‖ₑ ∂P
          = ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 2) ∂P :=
            lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
        _ ≤ ENNReal.ofReal C := hX_lint
        _ < ∞ := ENNReal.ofReal_lt_top
    refine ⟨(memLp_two_iff_integrable_sq hX_meas).mpr hX_sq_int, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hC0,
      ofReal_integral_eq_lintegral_ofReal hX_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact hX_lint
  have hite_T : IsStronglyPredictable ℱ
      (fun (s : ℝ≥0) (_ : Ω) ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
    ((locallyBrownianIntegrable_of_adapted_continuous (P := P) (fun _ ↦ measurable_const)
      (fun _ ↦ continuous_const)).ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable
  refine ⟨C, hC0, hX_L2, fun i ↦ ?_, fun i j ↦ ?_⟩
  · let X_pred := stoppedStateProcess T X
    have hb_pred0 : IsStronglyPredictable ℱ (fun s ω ↦ (b (X_pred s ω)).ofLp i) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        hcoeff.continuous_drift).comp_stronglyMeasurable
        (isStronglyPredictable_stoppedStateProcess hX.stronglyAdapted T)
    have hb_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ if s ≤ T then (b (X_pred s ω)).ofLp i else 0) := by
      have heq : (fun s ω ↦ if s ≤ T then (b (X_pred s ω)).ofLp i else 0) =
          fun (s : ℝ≥0) ω ↦ (if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then (1 : ℝ) else 0) *
            (b (X_pred s ω)).ofLp i := by
        ext s ω; by_cases hs : s ≤ T
        · rw [ite_eq_left hs, ite_eq_left (WithTop.coe_le_coe.mpr hs), one_mul]
        · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs (WithTop.coe_le_coe.mp h)), zero_mul]
      rw [heq]; exact hite_T.mul hb_pred0
    let C_b : ℝ := 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C
    have hCb0 : 0 ≤ C_b := by positivity
    refine brownianIntegrable_of_uniform_L2_bound_general hb_pred fun _ ↦ ⟨C_b, fun t _ ↦ ?_⟩
    have hm : AEStronglyMeasurable (fun ω ↦ if t ≤ T then (b (X_pred t ω)).ofLp i else 0) P :=
      ((hb_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
    by_cases htT : t ≤ T
    · have hae : (fun ω ↦ if t ≤ T then (b (X_pred t ω)).ofLp i else 0) =ᵐ[P]
          fun ω ↦ (b (X t ω)).ofLp i := by
        filter_upwards [stoppedStateProcess_ae_eq_min hX.ae_continuous T] with ω hω
        dsimp only [X_pred]
        rw [ite_eq_left htT, hω t, min_eq_left htT]
      have hpw : ∀ ω, ((b (X t ω)).ofLp i) ^ 2 ≤ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X t ω‖ ^ 2 :=
        fun ω ↦ (sq_le_sq.mpr ((abs_ofLp_le_norm (b (X t ω)) i).trans
          (le_abs_self _))).trans (hcoeff.norm_drift_sq_le (X t ω))
      have hdom : Integrable (fun ω ↦ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X t ω‖ ^ 2) P :=
        (integrable_const _).add ((hX_L2 t htT).1.integrable_sq.const_mul _)
      have hsq_int : Integrable
          (fun ω ↦ (if t ≤ T then (b (X_pred t ω)).ofLp i else 0) ^ 2) P :=
        hdom.mono' (hm.pow 2) (hae.mono fun ω hω ↦ by
          dsimp only at hω ⊢
          rw [Real.norm_of_nonneg (sq_nonneg _), hω]; exact hpw ω)
      refine ⟨(memLp_two_iff_integrable_sq hm).mpr hsq_int, ?_⟩
      calc ∫ ω, (if t ≤ T then (b (X_pred t ω)).ofLp i else 0) ^ 2 ∂P
          ≤ ∫ ω, (2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X t ω‖ ^ 2) ∂P :=
            integral_mono_ae hsq_int hdom (hae.mono fun ω hω ↦ by
              dsimp only at hω ⊢; rw [hω]; exact hpw ω)
        _ = 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ∫ ω, ‖X t ω‖ ^ 2 ∂P := by
            rw [integral_add (integrable_const _) ((hX_L2 t htT).1.integrable_sq.const_mul _),
              integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_mul, integral_const_mul]
        _ ≤ C_b := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_L2 t htT).2 (by positivity))
    · have hae0 : (fun ω ↦ if t ≤ T then (b (X_pred t ω)).ofLp i else 0) =ᵐ[P] 0 :=
        .of_forall fun ω ↦ by simp [htT]
      refine ⟨MemLp.zero.ae_eq hae0.symm, ?_⟩
      have h0 : (fun ω ↦ (if t ≤ T then (b (X_pred t ω)).ofLp i else 0) ^ 2) = fun _ ↦ 0 :=
        funext fun ω ↦ by simp [htT]
      rw [h0, integral_zero]
      exact hCb0
  · have hσ_pred : IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then σ (X s ω) i j else 0) := by
      have heq : (fun s ω ↦ if s ≤ T then σ (X s ω) i j else 0) =
          fun (s : ℝ≥0) ω ↦ (if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then (1 : ℝ) else 0) *
            σ (X s ω) i j := by
        ext s ω; by_cases hs : s ≤ T
        · rw [ite_eq_left hs, ite_eq_left (WithTop.coe_le_coe.mpr hs), one_mul]
        · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs (WithTop.coe_le_coe.mp h)), zero_mul]
      rw [heq]; exact hite_T.mul (hX.locallyBrownianIntegrable i j).isStronglyPredictable
    let C_σ : ℝ := 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C
    have hCσ0 : 0 ≤ C_σ :=
      add_nonneg (mul_nonneg (by norm_num) (sdeFrobeniusSq_nonneg _)) (by positivity)
    refine brownianIntegrable_of_uniform_L2_bound_general hσ_pred fun _ ↦ ⟨C_σ, fun t _ ↦ ?_⟩
    have hm : AEStronglyMeasurable (fun ω ↦ if t ≤ T then σ (X t ω) i j else 0) P :=
      ((hσ_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
    by_cases htT : t ≤ T
    · have hpw : ∀ ω, (if t ≤ T then σ (X t ω) i j else 0) ^ 2 ≤
          2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X t ω‖ ^ 2 := fun ω ↦ by
        simp only [htT, ↓reduceIte]
        exact (sq_entry_le_sdeFrobeniusSq (σ (X t ω)) i j).trans
          (hcoeff.sdeFrobeniusSq_diff_le (X t ω))
      have hdom : Integrable (fun ω ↦ 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X t ω‖ ^ 2) P :=
        (integrable_const _).add ((hX_L2 t htT).1.integrable_sq.const_mul _)
      have hsq_int : Integrable (fun ω ↦ (if t ≤ T then σ (X t ω) i j else 0) ^ 2) P :=
        hdom.mono' (hm.pow 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω)
      refine ⟨(memLp_two_iff_integrable_sq hm).mpr hsq_int, ?_⟩
      calc ∫ ω, (if t ≤ T then σ (X t ω) i j else 0) ^ 2 ∂P
          ≤ ∫ ω, (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X t ω‖ ^ 2) ∂P :=
            integral_mono hsq_int hdom hpw
        _ = 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ∫ ω, ‖X t ω‖ ^ 2 ∂P := by
            rw [integral_add (integrable_const _) ((hX_L2 t htT).1.integrable_sq.const_mul _),
              integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_mul, integral_const_mul]
        _ ≤ C_σ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_L2 t htT).2 (by positivity))
    · have hae0 : (fun ω ↦ if t ≤ T then σ (X t ω) i j else 0) =ᵐ[P] 0 :=
        .of_forall fun ω ↦ by simp [htT]
      refine ⟨MemLp.zero.ae_eq hae0.symm, ?_⟩
      have h0 : (fun ω ↦ (if t ≤ T then σ (X t ω) i j else 0) ^ 2) = fun _ ↦ 0 :=
        funext fun ω ↦ by simp [htT]
      rw [h0, integral_zero]
      exact hCσ0

/-- Global `BrownianIntegrable` upgrade for a solution `X` satisfying `SolvesMultidimItoSDE` on
every finite horizon `[0, T]`. -/
theorem brownianIntegrable_diff_of_forall_solvesMultidimItoSDE
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : ∀ T : ℝ≥0, SolvesMultidimItoSDE hB T X₀ b σ X)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P) :
    (∀ i : Fin d, BrownianIntegrable ℱ P
      (fun s ω ↦ (b (predictableLeftSample X s ω)).ofLp i)) ∧
    (∀ i : Fin d, ∀ j : Fin m, BrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i j)) := by
  have := hB.isProbabilityMeasure
  have hL2_all (T : ℝ≥0) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, MemLp (fun ω ↦ ‖X t ω‖) 2 P ∧ ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ C := by
    obtain ⟨C, hC0, hC, _, _⟩ :=
      memLp_and_integral_sq_le_of_solvesMultidimItoSDE hB hB_cont (hX T) hcoeff hX₀_meas hX₀_L2
    exact ⟨C, hC0, hC⟩
  have hX_ae_pred : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, predictableLeftSample X t ω = X t ω := by
    filter_upwards [(hX 0).ae_continuous] with ω hω t
    exact predictableLeftSample_eq_of_continuous hω t
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hb_pred :
        IsStronglyPredictable ℱ (fun s ω ↦ (b (predictableLeftSample X s ω)).ofLp i) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        hcoeff.continuous_drift).comp_stronglyMeasurable
        (isStronglyPredictable_predictableLeftSample (hX 0).stronglyAdapted)
    refine brownianIntegrable_of_uniform_L2_bound_general hb_pred fun T ↦ ?_
    obtain ⟨C, _, hC⟩ := hL2_all T
    refine ⟨2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C, fun t ht ↦ ?_⟩
    have hm : AEStronglyMeasurable (fun ω ↦ (b (predictableLeftSample X t ω)).ofLp i) P :=
      ((hb_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
    have hpw : ∀ ω, ((b (X t ω)).ofLp i) ^ 2 ≤ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X t ω‖ ^ 2 :=
      fun ω ↦ (sq_le_sq.mpr ((abs_ofLp_le_norm (b (X t ω)) i).trans
        (le_abs_self _))).trans (hcoeff.norm_drift_sq_le (X t ω))
    have hdom : Integrable (fun ω ↦ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X t ω‖ ^ 2) P :=
      (integrable_const _).add ((hC t ht).1.integrable_sq.const_mul _)
    have hsq_int : Integrable (fun ω ↦ ((b (predictableLeftSample X t ω)).ofLp i) ^ 2) P :=
      hdom.mono' (hm.pow 2) (hX_ae_pred.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), hω t]; exact hpw ω)
    refine ⟨(memLp_two_iff_integrable_sq hm).mpr hsq_int, ?_⟩
    calc ∫ ω, ((b (predictableLeftSample X t ω)).ofLp i) ^ 2 ∂P
        ≤ ∫ ω, (2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X t ω‖ ^ 2) ∂P :=
          integral_mono_ae hsq_int hdom (hX_ae_pred.mono fun ω hω ↦ by
            dsimp only; rw [hω t]; exact hpw ω)
      _ = 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ∫ ω, ‖X t ω‖ ^ 2 ∂P := by
          rw [integral_add (integrable_const _) ((hC t ht).1.integrable_sq.const_mul _),
            integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
            one_mul, integral_const_mul]
      _ ≤ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC t ht).2 (by positivity))
  · have hσ_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (X s ω) i j) :=
      ((hX 0).locallyBrownianIntegrable i j).isStronglyPredictable
    refine brownianIntegrable_of_uniform_L2_bound_general hσ_pred fun T ↦ ?_
    obtain ⟨C, _, hC⟩ := hL2_all T
    refine ⟨2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C, fun t ht ↦ ?_⟩
    have hm : AEStronglyMeasurable (fun ω ↦ σ (X t ω) i j) P :=
      ((hσ_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
    have hpw : ∀ ω, (σ (X t ω) i j) ^ 2 ≤ 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X t ω‖ ^ 2 :=
      fun ω ↦ (sq_entry_le_sdeFrobeniusSq (σ (X t ω)) i j).trans
        (hcoeff.sdeFrobeniusSq_diff_le (X t ω))
    have hdom : Integrable (fun ω ↦ 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X t ω‖ ^ 2) P :=
      (integrable_const _).add ((hC t ht).1.integrable_sq.const_mul _)
    have hsq_int : Integrable (fun ω ↦ (σ (X t ω) i j) ^ 2) P :=
      hdom.mono' (hm.pow 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω)
    refine ⟨(memLp_two_iff_integrable_sq hm).mpr hsq_int, ?_⟩
    calc ∫ ω, (σ (X t ω) i j) ^ 2 ∂P
        ≤ ∫ ω, (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X t ω‖ ^ 2) ∂P :=
          integral_mono hsq_int hdom hpw
      _ = 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ∫ ω, ‖X t ω‖ ^ 2 ∂P := by
          rw [integral_add (integrable_const _) ((hC t ht).1.integrable_sq.const_mul _),
            integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
            one_mul, integral_const_mul]
      _ ≤ 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC t ht).2 (by positivity))

/-- Global `IsMultiItoProcess` bridge for the `i`-th coordinate of a global solution `X`. -/
theorem isMultiItoProcess_coord_of_forall_solvesMultidimItoSDE
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : ∀ T : ℝ≥0, SolvesMultidimItoSDE hB T X₀ b σ X)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P)
    (i : Fin d) :
    IsMultiItoProcess ℱ B P hB.coord_isFilteredPreBrownianReal
      (predictableLeftSample (fun t ω ↦ (X t ω).ofLp i)) (fun ω ↦ (X₀ ω).ofLp i)
      (fun s ω ↦ (b (predictableLeftSample X s ω)).ofLp i)
      (fun j s ω ↦ σ (X s ω) i j) := by
  have := hB.isProbabilityMeasure
  obtain ⟨hb_bi, hσ_bi⟩ :=
    brownianIntegrable_diff_of_forall_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  have hX₀_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ (X₀ ω).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
      hX₀_meas.stronglyMeasurable
  have hX₀_lp : MemLp (fun ω ↦ (X₀ ω).ofLp i) 2 P :=
    hX₀_L2.mono ((hX₀_sm.mono (ℱ.le 0)).aestronglyMeasurable) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
      exact abs_ofLp_le_norm (X₀ ω) i)
  have hcoord_pred : IsStronglyPredictable ℱ (predictableLeftSample (fun t ω ↦ (X t ω).ofLp i)) :=
    isStronglyPredictable_predictableLeftSample fun t ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
        ((hX 0).stronglyAdapted t)
  have hcoord_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      predictableLeftSample (fun s ω' ↦ (X s ω').ofLp i) t ω = (X t ω).ofLp i := by
    filter_upwards [(hX 0).ae_continuous] with ω hω t
    exact predictableLeftSample_eq_of_continuous
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hω) t
  have hcoord_cont : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ predictableLeftSample (fun s ω' ↦ (X s ω').ofLp i) t ω) := by
    filter_upwards [(hX 0).ae_continuous, hcoord_ae] with ω hcX heq
    exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hcX).congr fun t ↦ (heq t).symm
  have hX_ae_pred : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, predictableLeftSample X t ω = X t ω := by
    filter_upwards [(hX 0).ae_continuous] with ω hω t
    exact predictableLeftSample_eq_of_continuous hω t
  have hdec (t : ℝ≥0) : predictableLeftSample (fun s ω' ↦ (X s ω').ofLp i) t =ᵐ[P] fun ω ↦
      (X₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (b (predictableLeftSample X s ω)).ofLp i ∂nnvolume) +
        ∑ j : Fin m, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ σ (X s ω') i j) t ω := by
    have hM_eq : ∀ᵐ ω ∂P, ∀ j : Fin m,
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (fun s ω' ↦ σ (X s ω') i j) t ω =
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ σ (X s ω') i j) t ω := by
      rw [ae_all_iff]
      intro j
      exact ((hB.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_itoIntegral_indist
        (hB_cont j) (hσ_bi i j)).ae_eq_eval t
    filter_upwards [hcoord_ae, (hX t).ae_eq_setIntegral_Ioc le_rfl i, hX_ae_pred, hM_eq]
      with ω hc hxe hxp hMω
    rw [hc t, hxe, multiLocalItoIntegral_apply]
    congr 1
    · congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hxp s]
    · exact Finset.sum_congr rfl fun j _ ↦ hMω j
  rw [isMultiItoProcess_iff]
  refine ⟨hX₀_sm, hX₀_lp, hcoord_pred, hcoord_cont, fun t ↦ ?_, hb_bi i, hσ_bi i, hdec⟩
  have hrhs_lp : MemLp (fun ω ↦ (X₀ ω).ofLp i +
      (∫ s in Set.Ioc 0 t, (b (predictableLeftSample X s ω)).ofLp i ∂nnvolume) +
      ∑ j : Fin m, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ σ (X s ω') i j) t ω) 2 P :=
    (hX₀_lp.add (memLp_and_integral_sq_integral_Ioc_le_general (hb_bi i) t).1).add
      (memLp_finsetSum Finset.univ fun j _ ↦
        (hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hB_cont j) (hσ_bi i j) t)
  exact hrhs_lp.ae_eq (hdec t).symm

end L2Moments

end ProbabilityTheory
