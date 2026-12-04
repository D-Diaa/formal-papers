/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.StochasticCompositional.CompositionalProximal

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tracking Mean-Square Error Bounds for Accelerated Constrained Stochastic Compositional
  Proximal Gradient

Non-asymptotic tracking mean-square error bounds for exponentially weighted moving-average (EWMA)
inner-function estimators along trajectories of the Accelerated Constrained Stochastic Compositional
Proximal Gradient (ACSCPG) algorithm on `Optimization.CompositionalProblem`, proved under standard
Lean axioms:

- **General EWMA tracking bound (`PaperLib.Optimization.ewma_tracking_mse_le`)**:
  For any jointly measurable inner map `G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)`
  whose expectation `meanMap prob.probLaw G` is `B_G`-Lipschitz (`0 ≤ B_G`) and whose second moment
  is uniformly bounded (`∫ s, ‖G x s‖ ^ 2 ∂prob.probLaw ≤ σSq`), and any EWMA estimator `Y`
  initialized at `Y 1 = 0` with update `Y (t + 1) = (1 - β t) • Y t + β t • G (w_{t+1}) (ξ_{t+1})`,
  under step sizes `α t = C_a * t ^ (-a)` (`0 < C_a`) and `δ t = C_c * t ^ (-c)` (`0 ≤ C_c`,
  `0 ≤ c ≤ a`) for all `t ≥ 1`, together with `0 < β t ≤ 1` for all `t ≥ 1` and
  `β t = C_b * t ^ (-b)` for all `t ≥ t₀` (`2 < C_b`, `0 < b ≤ 1`), there exists `D ≥ 0` such that
  for all `t ≥ 1`, `𝔼[‖Y t - 𝔼[G(x_t, ξ)]‖ ^ 2] ≤ D * (t ^ (-min (2 * c - 2 * b) 1) + t ^ (-b))`.
- **ACSCPG tracking bounds (`PaperLib.Optimization.acscpg_tracking_mse_le`)**:
  Specializes `PaperLib.Optimization.ewma_tracking_mse_le` to the objective and constraint inner
  estimators `(acscpgY, prob.g)` and `(acscpgZ, prob.h)`.

## Main declarations

- `PaperLib.Optimization.ewma_tracking_mse_le`
- `PaperLib.Optimization.acscpg_tracking_mse_le`

## References

- S. T. Thomdapu, H. Vardhan, and K. Rajawat, *Stochastic Compositional Gradient Descent Under
  Compositional Constraints*, IEEE Trans. Signal Process. **71** (2023), 1138–1153,
  `doi:10.1109/tsp.2023.3244326`.
- M. Wang, E. X. Fang, and H. Liu, *Stochastic compositional gradient descent: algorithms for
  minimizing compositions of expected-value functions*, Math. Program. **161** (2017), 419–449,
  `doi:10.1007/s10107-016-1017-3`.
- T. Chen, Y. Sun, and W. Yin, *Solving Stochastic Compositional Optimization is Nearly as Easy as
  Solving Stochastic Optimization*, IEEE Trans. Signal Process. **69** (2021), 4937–4948,
  `doi:10.1109/tsp.2021.3092377`.
- G. Lan, *First-order and Stochastic Optimization Methods for Machine Learning*, Springer, Cham,
  2020, `doi:10.1007/978-3-030-39568-1`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### Tracking mean-square error bounds -/

section TrackingMSE

@[instance_reducible]
private def acscpgFilt {ι Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ι → Ω → Ξ) (S : Set ι) :
    MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (ξ i) inferInstance

private lemma acscpgFilt_mono {ι Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ι → Ω → Ξ)
    {S₁ S₂ : Set ι} (hS : S₁ ⊆ S₂) : acscpgFilt ξ S₁ ≤ acscpgFilt ξ S₂ :=
  iSup₂_le fun _ hi ↦ le_biSup (fun j ↦ MeasurableSpace.comap (ξ j) inferInstance) (hS hi)

private lemma acscpgFilt_le {ι Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ξ : ι → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (S : Set ι) : acscpgFilt ξ S ≤ mΩ :=
  iSup₂_le fun i _ ↦ (hξ i).comap_le

private lemma measurable_acscpgFilt_eval {ι Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ι → Ω → Ξ)
    {S : Set ι} {i : ι} (hi : i ∈ S) : Measurable[acscpgFilt ξ S] (ξ i) :=
  (comap_measurable (ξ i)).mono
    (le_biSup (fun j ↦ MeasurableSpace.comap (ξ j) inferInstance) hi) le_rfl

private lemma indepFun_of_measurable_acscpgFilt {ι Ω Ξ β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace β] {ℙ : Measure Ω} {ξ : ι → Ω → Ξ}
    (hξ_meas : ∀ i, Measurable (ξ i)) (hξ_indep : ProbabilityTheory.iIndepFun ξ ℙ)
    {S : Set ι} {i : ι} (hi : i ∉ S) {Z : Ω → β} (hZ : Measurable[acscpgFilt ξ S] Z) :
    ProbabilityTheory.IndepFun Z (ξ i) ℙ := by
  have hsup := ProbabilityTheory.indep_iSup_of_disjoint (fun j ↦ (hξ_meas j).comap_le)
    hξ_indep.iIndep (Set.disjoint_singleton_right.mpr hi)
  exact (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mpr
    (ProbabilityTheory.indep_of_indep_of_le_left
      (ProbabilityTheory.indep_of_indep_of_le_right hsup
        (le_biSup (fun j ↦ MeasurableSpace.comap (ξ j) inferInstance) (Set.mem_singleton i)))
      hZ.comap_le)

private lemma continuous_euclidGrad_of_lip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v : E, ‖euclidGrad φ u - euclidGrad φ v‖ ≤ L * ‖u - v‖) :
    Continuous (euclidGrad φ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip u v).continuous

private lemma continuous_euclidGrad_f {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) : Continuous (euclidGrad prob.f) :=
  continuous_euclidGrad_of_lip prob.hL_f fun y₁ y₂ ↦ by
    rw [euclidGrad_def, euclidGrad_def, ← map_sub,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.norm_map]
    exact prob.hf_grad_lip y₁ y₂

private lemma continuous_euclidGrad_huber {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) :
    Continuous (euclidGrad (huberCompositePenalty prob)) :=
  continuous_euclidGrad_of_lip
    (add_nonneg (sq_nonneg _) (mul_nonneg prob.hL_q (mul_nonneg (Real.sqrt_nonneg _)
      prob.hcHuber_nonneg)))
    (norm_sub_euclidGrad_huberCompositePenalty_le prob)

private noncomputable def stepXFn {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α δ : ℕ → ℝ) (t : ℕ) (s₁ : Ξ)
    (st : AcscpgState n m d) : EuclideanSpace ℝ (Fin n) :=
  euclidProx prob.R prob.X (α t)
    (st.1 -
      α t • ((fderiv ℝ (fun u ↦ prob.g u s₁) st.1).adjoint (euclidGrad prob.f st.2.2.1)) -
      δ t • ((fderiv ℝ (fun u ↦ prob.h u s₁) st.1).adjoint
        (euclidGrad (huberCompositePenalty prob) st.2.2.2)))

private lemma measurable_stepXFn {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α δ : ℕ → ℝ) {t : ℕ} (hαt : 0 < α t) :
    Measurable (fun q : Ξ × AcscpgState n m d ↦ stepXFn prob α δ t q.1 q.2) := by
  have hprox_cont : Continuous (euclidProx prob.R prob.X (α t)) :=
    continuous_euclidProx prob.hX_ne prob.hX_compact.isClosed prob.hX_convex
      (prob.hR_convex.subset (Set.subset_univ _) prob.hX_convex)
      ((prob.hR_convex.continuousOn isOpen_univ).mono (Set.subset_univ _)) hαt
  have hfg_unc : Measurable (Function.uncurry fun x s ↦ fderiv ℝ (fun u ↦ prob.g u s) x) :=
    measurable_uncurry_fderiv_innerMap prob.hg_meas prob.hg_diff prob.hg_grad_lip
  have hfh_unc : Measurable (Function.uncurry fun x s ↦ fderiv ℝ (fun u ↦ prob.h u s) x) :=
    measurable_uncurry_fderiv_innerMap prob.hh_meas prob.hh_diff prob.hh_grad_lip
  have hs1 : Measurable (fun q : Ξ × AcscpgState n m d ↦ q.1) := measurable_fst
  have hx : Measurable (fun q : Ξ × AcscpgState n m d ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun q : Ξ × AcscpgState n m d ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hz : Measurable (fun q : Ξ × AcscpgState n m d ↦ q.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hadj_g : Measurable (fun q : Ξ × AcscpgState n m d ↦
      (fderiv ℝ (fun u ↦ prob.g u q.1) q.2.1).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.measurable.comp (hfg_unc.comp (hx.prodMk hs1))
  have hadj_h : Measurable (fun q : Ξ × AcscpgState n m d ↦
      (fderiv ℝ (fun u ↦ prob.h u q.1) q.2.1).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.measurable.comp (hfh_unc.comp (hx.prodMk hs1))
  have hgx : Measurable (fun q : Ξ × AcscpgState n m d ↦
      (fderiv ℝ (fun u ↦ prob.g u q.1) q.2.1).adjoint (euclidGrad prob.f q.2.2.2.1)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      (hadj_g.prodMk ((continuous_euclidGrad_f prob).measurable.comp hy))
  have hhx : Measurable (fun q : Ξ × AcscpgState n m d ↦
      (fderiv ℝ (fun u ↦ prob.h u q.1) q.2.1).adjoint
        (euclidGrad (huberCompositePenalty prob) q.2.2.2.2)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      (hadj_h.prodMk ((continuous_euclidGrad_huber prob).measurable.comp hz))
  exact hprox_cont.measurable.comp ((hx.sub (hgx.const_smul (α t))).sub (hhx.const_smul (δ t)))

private noncomputable def acscpgStepPair {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (t : ℕ)
    (q : (Ξ × Ξ) × AcscpgState n m d) : AcscpgState n m d :=
  acscpgStep prob α β δ t q.1.1 q.1.2 q.2

private lemma measurable_acscpgStep_fn {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) {t : ℕ} (hαt : 0 < α t) :
    Measurable (acscpgStepPair prob α β δ t) := by
  have hx : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦ stepXFn prob α δ t q.1.1 q.2) :=
    (measurable_stepXFn prob α δ hαt).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hw : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      (1 - 1 / β t) • q.2.1 + (1 / β t) • stepXFn prob α δ t q.1.1 q.2) :=
    ((measurable_fst.comp measurable_snd).const_smul (1 - 1 / β t)).add (hx.const_smul (1 / β t))
  have hg_unc : Measurable (Function.uncurry prob.g) :=
    measurable_uncurry_innerMap prob.hg_meas prob.hg_diff
  have hh_unc : Measurable (Function.uncurry prob.h) :=
    measurable_uncurry_innerMap prob.hh_meas prob.hh_diff
  have hy0 : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hz0 : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦ q.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hy : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      (1 - β t) • q.2.2.2.1 +
        β t • prob.g ((1 - 1 / β t) • q.2.1 + (1 / β t) • stepXFn prob α δ t q.1.1 q.2)
          q.1.2) :=
    (hy0.const_smul (1 - β t)).add
      ((hg_unc.comp (hw.prodMk (measurable_snd.comp measurable_fst))).const_smul (β t))
  have hz : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      (1 - β t) • q.2.2.2.2 +
        β t • prob.h ((1 - 1 / β t) • q.2.1 + (1 / β t) • stepXFn prob α δ t q.1.1 q.2)
          q.1.2) :=
    (hz0.const_smul (1 - β t)).add
      ((hh_unc.comp (hw.prodMk (measurable_snd.comp measurable_fst))).const_smul (β t))
  change Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
    acscpgStep prob α β δ t q.1.1 q.1.2 q.2)
  simpa [acscpgStep, stepXFn] using hx.prodMk (hw.prodMk (hy.prodMk hz))

private lemma measurable_acscpgStateSeq_filt {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (hα : ∀ t, 1 ≤ t → 0 < α t) :
    ∀ t : ℕ, 1 ≤ t →
      Measurable[acscpgFilt ξ (Set.Icc 1 t)] (acscpgStateSeq prob α β δ ξ x₁ t) ∧
      Measurable[acscpgFilt ξ (Set.Icc 1 t)] (acscpgX prob α β δ ξ x₁ (t + 1)) := by
  have hx_next_of_state : ∀ t : ℕ, 1 ≤ t →
      Measurable[acscpgFilt ξ (Set.Icc 1 t)] (acscpgStateSeq prob α β δ ξ x₁ t) →
      Measurable[acscpgFilt ξ (Set.Icc 1 t)] (acscpgX prob α β δ ξ x₁ (t + 1)) := by
    intro t ht hst
    have hxi_t : Measurable[acscpgFilt ξ (Set.Icc 1 t)] (ξ t) :=
      measurable_acscpgFilt_eval ξ (Set.mem_Icc.2 ⟨ht, le_rfl⟩)
    have heq : acscpgX prob α β δ ξ x₁ (t + 1) = fun ω ↦
        stepXFn prob α δ t (ξ t ω) (acscpgStateSeq prob α β δ ξ x₁ t ω) := by
      funext ω
      rw [acscpgX_succ prob α β δ ξ x₁ ht ω]
      rfl
    rw [heq]
    exact (measurable_stepXFn prob α δ (hα t ht)).comp (hxi_t.prodMk hst)
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have h1 : Measurable[acscpgFilt ξ (Set.Icc 1 1)] (acscpgStateSeq prob α β δ ξ x₁ 1) :=
      measurable_const
    exact ⟨h1, hx_next_of_state 1 le_rfl h1⟩
  | succ k hk ih =>
    have hsub : Set.Icc 1 k ⊆ Set.Icc 1 (k + 1) := Set.Icc_subset_Icc_right (Nat.le_succ k)
    have hle : acscpgFilt ξ (Set.Icc 1 k) ≤ acscpgFilt ξ (Set.Icc 1 (k + 1)) :=
      acscpgFilt_mono ξ hsub
    have hst_k1 : Measurable[acscpgFilt ξ (Set.Icc 1 (k + 1))]
        (acscpgStateSeq prob α β δ ξ x₁ k) := ih.1.mono hle le_rfl
    have hxi_k : Measurable[acscpgFilt ξ (Set.Icc 1 (k + 1))] (ξ k) :=
      measurable_acscpgFilt_eval ξ (Set.mem_Icc.2 ⟨hk, Nat.le_succ k⟩)
    have hxi_k1 : Measurable[acscpgFilt ξ (Set.Icc 1 (k + 1))] (ξ (k + 1)) :=
      measurable_acscpgFilt_eval ξ (Set.mem_Icc.2 ⟨Nat.le_add_left 1 k, le_rfl⟩)
    have hst_succ : Measurable[acscpgFilt ξ (Set.Icc 1 (k + 1))]
        (acscpgStateSeq prob α β δ ξ x₁ (k + 1)) := by
      rw [show acscpgStateSeq prob α β δ ξ x₁ (k + 1) = acscpgStepPair prob α β δ k ∘ fun ω ↦
          ((ξ k ω, ξ (k + 1) ω), acscpgStateSeq prob α β δ ξ x₁ k ω) from
        funext fun ω ↦ acscpgStateSeq_succ prob α β δ ξ x₁ hk ω]
      exact (measurable_acscpgStep_fn prob α β δ (hα k hk)).comp
        ((hxi_k.prodMk hxi_k1).prodMk hst_k1)
    exact ⟨hst_succ, hx_next_of_state (k + 1) (Nat.le_add_left 1 k) hst_succ⟩

private lemma exists_polyRecurrence_bound_from_cutoff {s : ℕ → ℝ} {C₁ C₂ C₃ C₄ : ℝ} (a : ℝ)
    {b : ℝ} (c : ℝ) (t₀ : ℕ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 2 < C₄)
    (hb₀ : 0 < b) (hb₁ : b ≤ 1) (hd_le : min (a - b) (c - b) ≤ 1)
    (hs_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ s t)
    (hs_step : ∀ t : ℕ, max (Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1) t₀ ≤ t →
      s (t + 1) ≤
        (1 - C₄ * (t : ℝ) ^ (-b) + C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2) * s t +
          C₂ * (t : ℝ) ^ (-a) + C₃ * (t : ℝ) ^ (-c)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℕ, 1 ≤ t →
      s t ≤ D * (t : ℝ) ^ (-min (a - b) (c - b)) := by
  set N₀ : ℕ := Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1
  rcases le_or_gt t₀ N₀ with ht₀_le | ht₀_gt
  · refine ⟨polyRecurrenceBound s C₁ C₂ C₃ C₄ b c,
      polyRecurrenceBound_nonneg hC₂ hC₃ hC₄ (hs_nonneg 1 le_rfl), ?_⟩
    exact polyRecurrence_tail_le a c hC₁ hC₂ hC₃ hC₄ hb₀ hb₁ hd_le hs_nonneg fun t htN ↦
      hs_step t (max_le htN (ht₀_le.trans htN))
  · have hN₀_ge : 1 ≤ N₀ := Nat.le_add_left 1 _
    have ht₀_ge2 : 2 ≤ t₀ := by omega
    let s' : ℕ → ℝ := fun t ↦ if t < t₀ then 0 else s t
    let C₂' : ℝ := max C₂ (s t₀ * ((t₀ - 1 : ℕ) : ℝ) ^ a)
    have hC₂' : 0 ≤ C₂' := le_max_of_le_left hC₂
    have hs'_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ s' t := fun t ht ↦ by
      dsimp only [s']; split_ifs; exacts [le_rfl, hs_nonneg t ht]
    have hs'_step : ∀ t : ℕ, N₀ ≤ t →
        s' (t + 1) ≤ (1 - C₄ * (t : ℝ) ^ (-b) + C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2) * s' t +
          C₂' * (t : ℝ) ^ (-a) + C₃ * (t : ℝ) ^ (-c) := by
      intro t htN
      have ht_ge1 : 1 ≤ t := hN₀_ge.trans htN
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_ge1
      rcases lt_trichotomy (t + 1) t₀ with hlt | heq | hgt
      · simp only [s', hlt, show t < t₀ by omega, ↓reduceIte, mul_zero, zero_add]
        positivity [Real.rpow_nonneg ht_pos.le]
      · simp only [s', show ¬ t + 1 < t₀ by omega, show t < t₀ by omega, ↓reduceIte, mul_zero,
          zero_add]
        have hC₂_bound : s t₀ * (t : ℝ) ^ a ≤ C₂' := by
          rw [show t = t₀ - 1 by omega]; exact le_max_right C₂ (s t₀ * ((t₀ - 1 : ℕ) : ℝ) ^ a)
        have hmul := mul_le_mul_of_nonneg_right hC₂_bound (Real.rpow_nonneg ht_pos.le (-a))
        rw [mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
        have h3 : 0 ≤ C₃ * (t : ℝ) ^ (-c) := mul_nonneg hC₃ (Real.rpow_nonneg ht_pos.le (-c))
        rw [heq]; linarith
      · simp only [s', show ¬ t + 1 < t₀ by omega, show ¬ t < t₀ by omega, ↓reduceIte]
        have hstep := hs_step t (max_le htN (by omega))
        have hC₂_le : C₂ * (t : ℝ) ^ (-a) ≤ C₂' * (t : ℝ) ^ (-a) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le (-a))
        linarith
    have htail := polyRecurrence_tail_le a c hC₁ hC₂' hC₃ hC₄ hb₀ hb₁ hd_le hs'_nonneg hs'_step
    let D' : ℝ := polyRecurrenceBound s' C₁ C₂' C₃ C₄ b c
    have hD'_nonneg : 0 ≤ D' := polyRecurrenceBound_nonneg hC₂' hC₃ hC₄ (hs'_nonneg 1 le_rfl)
    let d : ℝ := min (a - b) (c - b)
    let D_init : ℝ :=
      (Finset.Icc 1 t₀).sup' (Finset.nonempty_Icc.2 (by omega)) fun k ↦ s k * (k : ℝ) ^ d
    refine ⟨max D' D_init, le_max_of_le_left hD'_nonneg, fun t ht ↦ ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    rcases lt_or_ge t t₀ with ht_lt | ht_ge
    · have hsup : s t * (t : ℝ) ^ d ≤ max D' D_init :=
        (Finset.le_sup' (fun k ↦ s k * (k : ℝ) ^ d)
          (Finset.mem_Icc.2 ⟨ht, ht_lt.le⟩)).trans (le_max_right D' D_init)
      have hmul := mul_le_mul_of_nonneg_right hsup (Real.rpow_nonneg ht_pos.le (-d))
      rwa [mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    · have h1 : s' t ≤ D' * (t : ℝ) ^ (-d) := htail t ht
      simp only [s', not_lt.mpr ht_ge, ↓reduceIte] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left D' D_init)
        (Real.rpow_nonneg ht_pos.le (-d)))

private noncomputable def ewmaRemWeight (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 (t - 1), (1 - β i)

private lemma ewmaRemWeight_succ (β : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ewmaRemWeight β (t + 1) = (1 - β t) * ewmaRemWeight β t := by
  simp only [ewmaRemWeight, Nat.add_sub_cancel]
  have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : t ∉ Finset.Icc 1 (t - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.prod_insert hnot]

private lemma ewmaRemWeight_nonneg {β : ℕ → ℝ} (hβ_le : ∀ i, 1 ≤ i → β i ≤ 1) (t : ℕ) :
    0 ≤ ewmaRemWeight β t :=
  Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hβ_le i (Finset.mem_Icc.mp hi).1)

private lemma ewmaRemWeight_add_sum_eq_one (β : ℕ → ℝ) (t : ℕ) :
    ewmaRemWeight β t + ∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1) = 1 := by
  rw [sum_Icc_one_ewmaWeight, ewmaRemWeight]
  ring

private lemma sum_Icc_one_ewmaWeight_le_one {β : ℕ → ℝ}
    (hβ_le : ∀ i, 1 ≤ i → β i ≤ 1) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1) ≤ 1 := by
  have h1 := ewmaRemWeight_add_sum_eq_one β t
  have h2 := ewmaRemWeight_nonneg hβ_le t
  linarith

private lemma ewma_eq_sum_of_recurrence {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (Y u : ℕ → E) (hY_one : Y 1 = 0)
    (hY_succ : ∀ {t : ℕ}, 1 ≤ t → Y (t + 1) = (1 - β t) • Y t + β t • u (t + 1))
    {t : ℕ} (ht : 1 ≤ t) :
    Y t = ∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1) • u (k + 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht1
  · simp [hY_one]
  · obtain ⟨u₀, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ t by omega)
    have hu : 1 ≤ u₀ + 1 := by omega
    have hrec := ewma_recurrence_eq_sum β Y u hY_one (fun t ht ↦ hY_succ ht) (u₀ + 1) hu
    simpa only [show u₀ + 1 + 1 = u₀ + 2 by omega, show u₀ + 2 - 1 = u₀ + 1 by omega] using hrec

private lemma norm_sq_three_add_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    have h1 := norm_add_le (a + b) c
    have h2 := norm_add_le a b
    linarith
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact htri)
  have h2 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 + (‖b‖ - ‖c‖) ^ 2 + (‖c‖ - ‖a‖) ^ 2 := by positivity
  linarith [show (‖a‖ + ‖b‖ + ‖c‖) ^ 2 +
    ((‖a‖ - ‖b‖) ^ 2 + (‖b‖ - ‖c‖) ^ 2 + (‖c‖ - ‖a‖) ^ 2) =
    3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 by ring]

private lemma norm_sq_young {E : Type*} [NormedAddCommGroup E] {θ : ℝ} (hθ : 0 < θ) (a b : E) :
    ‖a + b‖ ^ 2 ≤ (1 + θ) * ‖a‖ ^ 2 + (1 + 1 / θ) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact norm_add_le a b)
  have hsq : 0 ≤ (Real.sqrt θ * ‖a‖ - (1 / Real.sqrt θ) * ‖b‖) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  have hid : (Real.sqrt θ * ‖a‖ - (1 / Real.sqrt θ) * ‖b‖) ^ 2 =
      θ * ‖a‖ ^ 2 + (1 / θ) * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ := by
    have h1' : (Real.sqrt θ) ^ 2 = θ := Real.sq_sqrt hθ.le
    calc
      (Real.sqrt θ * ‖a‖ - (1 / Real.sqrt θ) * ‖b‖) ^ 2
          = (Real.sqrt θ) ^ 2 * ‖a‖ ^ 2 + (1 / (Real.sqrt θ) ^ 2) * ‖b‖ ^ 2 -
              2 * (Real.sqrt θ * (1 / Real.sqrt θ)) * ‖a‖ * ‖b‖ := by ring
      _ = θ * ‖a‖ ^ 2 + (1 / θ) * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ := by
            rw [h1', mul_one_div_cancel hrt]
            ring
  linarith [show (‖a‖ + ‖b‖) ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ‖a‖ * ‖b‖ by ring]

private lemma subconvex_sum_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} {v : ι → E}
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1) :
    ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
  let S : ℝ := ∑ i ∈ s, w i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hw_nonneg
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hw0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw_nonneg).mp hS0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_smul],
      Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]]; simp
  · let w' : ι → ℝ := fun i ↦ w i / S
    have hw'_nonneg : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ div_nonneg (hw_nonneg i hi) hS_pos.le
    have hw'_sum : ∑ i ∈ s, w' i = 1 := by
      simp only [w', ← Finset.sum_div]; exact div_self hS_pos.ne'
    have htri : ‖∑ i ∈ s, w i • v i‖ ≤ S * ∑ i ∈ s, w' i * ‖v i‖ := calc
      ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, ‖w i • v i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, w i * ‖v i‖ := Finset.sum_congr rfl fun i hi ↦
            (norm_smul (w i) (v i)).trans (by rw [Real.norm_of_nonneg (hw_nonneg i hi)])
      _ = S * ∑ i ∈ s, w' i * ‖v i‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [w']; field_simp [hS_pos.ne']
    have hjensen := (convexOn_pow 2).map_sum_le hw'_nonneg hw'_sum
      (fun i _ ↦ Set.mem_Ici.mpr (norm_nonneg (v i)))
    simp only [smul_eq_mul] at hjensen
    have hsq : ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ (S * ∑ i ∈ s, w' i * ‖v i‖) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hS_nonneg
        (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw'_nonneg i hi) (norm_nonneg _)))]
      exact htri)
    calc
      ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ S ^ 2 * (∑ i ∈ s, w' i * ‖v i‖) ^ 2 := by
        linarith [show (S * ∑ i ∈ s, w' i * ‖v i‖) ^ 2 =
          S ^ 2 * (∑ i ∈ s, w' i * ‖v i‖) ^ 2 by ring]
      _ ≤ S * ∑ i ∈ s, w' i * ‖v i‖ ^ 2 := mul_le_mul (by nlinarith) hjensen (sq_nonneg _) hS_nonneg
      _ = ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [w']; field_simp [hS_pos.ne']

private lemma ewmaWeight_Icc_one_nonneg {β : ℕ → ℝ}
    (hβ_nonneg : ∀ i, 1 ≤ i → 0 ≤ β i) (hβ_le : ∀ i, 1 ≤ i → β i ≤ 1)
    {k u : ℕ} (hk : 1 ≤ k) :
    0 ≤ ewmaWeight β k u := by
  rw [ewmaWeight_def]
  split_ifs
  · exact mul_nonneg (hβ_nonneg k hk)
      (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hβ_le i (by
        have := (Finset.mem_Icc.mp hi).1; omega)))
  · exact le_rfl

private noncomputable def ewmaOffsetSq {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1) *
    ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2

private lemma ewmaOffsetSq_nonneg {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n))
    (hβ_nonneg : ∀ i, 1 ≤ i → 0 ≤ β i) (hβ_le : ∀ i, 1 ≤ i → β i ≤ 1)
    (t : ℕ) (ω : Ω) :
    0 ≤ ewmaOffsetSq prob α β δ ξ x₁ t ω :=
  Finset.sum_nonneg fun _ hk ↦
    mul_nonneg (ewmaWeight_Icc_one_nonneg hβ_nonneg hβ_le (Finset.mem_Icc.mp hk).1) (sq_nonneg _)

private lemma ewmaOffsetSq_succ_le {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n))
    (hβ_pos : ∀ i, 1 ≤ i → 0 < β i) (hβ_le : ∀ i, 1 ≤ i → β i ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ewmaOffsetSq prob α β δ ξ x₁ (t + 1) ω ≤
      (1 - (1 - ε) * β t) * ewmaOffsetSq prob α β δ ξ x₁ t ω +
        ((2 + 1 / ε) / β t) *
          ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 := by
  have hβt_pos : 0 < β t := hβ_pos t ht
  have hβt_le : β t ≤ 1 := hβ_le t ht
  have hsplit_sum : ewmaOffsetSq prob α β δ ξ x₁ (t + 1) ω =
      (1 - β t) * ∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1) *
        ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω‖ ^ 2 +
      β t * ‖acscpgW prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω‖ ^ 2 := by
    simp only [ewmaOffsetSq, Nat.add_sub_cancel]
    have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have ht_notMem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert ht_notMem, add_comm]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsucc := ewmaWeight_succ_of_le β (Finset.mem_Icc.mp hk).2
      rw [Nat.sub_add_cancel ht] at hsucc
      rw [hsucc]; ring
    · rw [ewmaWeight_self]
  let dx := acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω
  have hterm_k : ∀ k ∈ Finset.Icc 1 (t - 1),
      ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω‖ ^ 2 ≤
        (1 + ε * β t) * ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 +
        (1 + 1 / (ε * β t)) * ‖dx‖ ^ 2 := fun k _ ↦ by
    have heq : acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω =
        (acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ t ω) + (-dx) := by
      dsimp only [dx]; abel
    rw [heq]
    have hy := norm_sq_young (mul_pos hε_pos hβt_pos)
      (acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ t ω) (-dx)
    rwa [norm_neg] at hy
  have hsum_k :
      ∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1) *
        ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω‖ ^ 2 ≤
      (1 + ε * β t) * ewmaOffsetSq prob α β δ ξ x₁ t ω + (1 + 1 / (ε * β t)) * ‖dx‖ ^ 2 := by
    have hmul_sum := mul_le_mul_of_nonneg_right (sum_Icc_one_ewmaWeight_le_one hβ_le t)
      (show 0 ≤ (1 + 1 / (ε * β t)) * ‖dx‖ ^ 2 by positivity)
    rw [one_mul] at hmul_sum
    calc
      ∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1) *
          ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω‖ ^ 2
          ≤ ∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1) *
              ((1 + ε * β t) *
                ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 +
              (1 + 1 / (ε * β t)) * ‖dx‖ ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hterm_k k hk)
              (ewmaWeight_Icc_one_nonneg (fun i hi ↦ (hβ_pos i hi).le) hβ_le
                (Finset.mem_Icc.mp hk).1)
      _ = (1 + ε * β t) * ewmaOffsetSq prob α β δ ξ x₁ t ω +
            (∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1)) *
              ((1 + 1 / (ε * β t)) * ‖dx‖ ^ 2) := by
            simp only [mul_add, Finset.sum_add_distrib, ewmaOffsetSq, ← Finset.sum_mul,
              Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 + ε * β t) * ewmaOffsetSq prob α β δ ξ x₁ t ω + (1 + 1 / (ε * β t)) * ‖dx‖ ^ 2 := by
            linarith
  have hw_off : acscpgW prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω =
      (1 / β t - 1) • dx :=
    (acscpgX_eq_convex_comb prob α β δ ξ x₁ ht hβt_pos.ne' ω).2
  have hterm_t :
      β t * ‖acscpgW prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω‖ ^ 2 ≤
        (1 / β t) * ‖dx‖ ^ 2 := by
    rw [hw_off, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (one_le_one_div hβt_pos hβt_le))]
    have hsq_le : (1 / β t - 1) ^ 2 ≤ (1 / β t) ^ 2 := by
      nlinarith [one_le_one_div hβt_pos hβt_le]
    calc
      β t * ((1 / β t - 1) * ‖dx‖) ^ 2 = (β t * (1 / β t - 1) ^ 2) * ‖dx‖ ^ 2 := by ring
      _ ≤ (β t * (1 / β t) ^ 2) * ‖dx‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hβt_pos.le) (sq_nonneg _)
      _ = (1 / β t) * ‖dx‖ ^ 2 := by field_simp [hβt_pos.ne']
  have hcontr : (1 - β t) * (1 + ε * β t) ≤ 1 - (1 - ε) * β t := by
    have : 0 ≤ ε * β t ^ 2 := mul_nonneg hε_pos.le (sq_nonneg _)
    linarith [show (1 - β t) * (1 + ε * β t) = 1 - (1 - ε) * β t - ε * β t ^ 2 by ring]
  have hcoeff_dx : (1 - β t) * (1 + 1 / (ε * β t)) + 1 / β t ≤ (2 + 1 / ε) / β t := by
    have h1 : (1 - β t) * (1 + 1 / (ε * β t)) ≤ 1 * (1 + 1 / (ε * β t)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 1 ≤ 1 / β t := one_le_one_div hβt_pos hβt_le
    linarith [show 1 / (ε * β t) = (1 / ε) * (1 / β t) by field_simp [hε_pos.ne', hβt_pos.ne'],
      show (2 + 1 / ε) / β t = 1 / β t + (1 / ε) * (1 / β t) + 1 / β t by
        field_simp [hε_pos.ne', hβt_pos.ne']; ring]
  rw [hsplit_sum]
  calc
    (1 - β t) * ∑ k ∈ Finset.Icc 1 (t - 1), ewmaWeight β k (t - 1) *
          ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω‖ ^ 2 +
        β t * ‖acscpgW prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω‖ ^ 2
        ≤ (1 - β t) * ((1 + ε * β t) * ewmaOffsetSq prob α β δ ξ x₁ t ω +
            (1 + 1 / (ε * β t)) * ‖dx‖ ^ 2) + (1 / β t) * ‖dx‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_k (sub_nonneg.mpr hβt_le)) hterm_t
    _ = ((1 - β t) * (1 + ε * β t)) * ewmaOffsetSq prob α β δ ξ x₁ t ω +
          ((1 - β t) * (1 + 1 / (ε * β t)) + 1 / β t) * ‖dx‖ ^ 2 := by ring
    _ ≤ (1 - (1 - ε) * β t) * ewmaOffsetSq prob α β δ ξ x₁ t ω +
          ((2 + 1 / ε) / β t) * ‖dx‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hcontr (ewmaOffsetSq_nonneg prob α β δ ξ x₁
            (fun i hi ↦ (hβ_pos i hi).le) hβ_le t ω))
            (mul_le_mul_of_nonneg_right hcoeff_dx (sq_nonneg _))

private lemma meanMap_norm_sq_le {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_memLp : ∀ x, MemLp (G x) 2 μ) {σSq : ℝ}
    (hG_sec : ∀ x, ∫ s, ‖G x s‖ ^ 2 ∂μ ≤ σSq) (x : EuclideanSpace ℝ (Fin n)) :
    ‖meanMap μ G x‖ ^ 2 ≤ σSq := by
  have hint1 : Integrable (fun s ↦ ‖G x s‖) μ := (hG_memLp x).norm.integrable one_le_two
  have hint2 : Integrable (fun s ↦ ‖G x s‖ ^ 2) μ := by
    simpa using (hG_memLp x).integrable_norm_rpow (by norm_num) (by norm_num)
  let c : ℝ := ∫ s, ‖G x s‖ ∂μ
  have hvar : 0 ≤ ∫ s, (‖G x s‖ - c) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ s, (‖G x s‖ - c) ^ 2 ∂μ = (∫ s, ‖G x s‖ ^ 2 ∂μ) - c ^ 2 := by
    have hfun : ∀ s, (‖G x s‖ - c) ^ 2 = (‖G x s‖ ^ 2 - 2 * c * ‖G x s‖) + c ^ 2 :=
      fun s ↦ by ring
    have hint3 : Integrable (fun s ↦ ‖G x s‖ ^ 2 - 2 * c * ‖G x s‖) μ :=
      hint2.sub (hint1.const_mul (2 * c))
    simp_rw [hfun]
    rw [integral_add hint3 (integrable_const _),
      integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, c]
    ring
  have hnorm : ‖meanMap μ G x‖ ≤ c := norm_integral_le_integral_norm _
  have hsq1 : ‖meanMap μ G x‖ ^ 2 ≤ c ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hnorm)
  linarith [hG_sec x]

private lemma integral_sub_meanMap_norm_sq_le {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_memLp : ∀ x, MemLp (G x) 2 μ) {σSq : ℝ}
    (hG_sec : ∀ x, ∫ s, ‖G x s‖ ^ 2 ∂μ ≤ σSq) (u : EuclideanSpace ℝ (Fin n)) :
    ∫ s, ‖G u s - meanMap μ G u‖ ^ 2 ∂μ ≤ 4 * σSq := by
  have h1 : Integrable (fun s ↦ ‖G u s‖ ^ 2) μ := by
    simpa using (hG_memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
  have hmean := meanMap_norm_sq_le μ hG_memLp hG_sec u
  calc
    ∫ s, ‖G u s - meanMap μ G u‖ ^ 2 ∂μ
        ≤ ∫ s, (2 * ‖G u s‖ ^ 2 + 2 * σSq) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            ((h1.const_mul 2).add (integrable_const _)) (Eventually.of_forall fun s ↦ ?_)
          have := norm_sq_young zero_lt_one (G u s) (-meanMap μ G u)
          rw [norm_neg, ← sub_eq_add_neg] at this
          linarith
    _ = 2 * (∫ s, ‖G u s‖ ^ 2 ∂μ) + 2 * σSq := by
          rw [integral_add (h1.const_mul 2) (integrable_const _), integral_const_mul]
          simp
    _ ≤ 4 * σSq := by linarith [hG_sec u]

private noncomputable def ewmaNoiseSum {n k : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k))
    (β : ℕ → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  ∑ j ∈ Finset.Icc 1 (t - 1), ewmaWeight β j (t - 1) •
    (G (w (j + 1) ω) (ξ (j + 1) ω) - meanMap μ G (w (j + 1) ω))

private lemma ewmaNoiseSum_succ {n k : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k))
    (β : ℕ → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ewmaNoiseSum μ G β w ξ (t + 1) ω =
      (1 - β t) • ewmaNoiseSum μ G β w ξ t ω +
        β t • (G (w (t + 1) ω) (ξ (t + 1) ω) - meanMap μ G (w (t + 1) ω)) := by
  simp only [ewmaNoiseSum, Nat.add_sub_cancel]
  have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have ht_notMem : t ∉ Finset.Icc 1 (t - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert ht_notMem, add_comm, ewmaWeight_self, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjt : j ≤ t - 1 := (Finset.mem_Icc.mp hj).2
  have hsucc := ewmaWeight_succ_of_le β (show j ≤ t - 1 by omega)
  have hsub_add : t - 1 + 1 = t := Nat.sub_add_cancel ht
  rw [hsub_add] at hsucc
  rw [hsucc, mul_smul]

private lemma integrable_ewmaNoiseSum_norm_sq {n m d J k : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (hξ : ∀ t, Measurable (ξ t))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ P) (hξ_law : ∀ t, Measure.map (ξ t) P = prob.probLaw)
    (hα_pos : ∀ t, 1 ≤ t → 0 < α t)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_unc : Measurable (Function.uncurry G))
    (hG_memLp : ∀ x, MemLp (G x) 2 prob.probLaw) {σSq : ℝ}
    (hG_sec : ∀ x, ∫ s, ‖G x s‖ ^ 2 ∂prob.probLaw ≤ σSq) :
    ∀ t : ℕ, 1 ≤ t →
      Integrable (fun ω ↦
        ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω‖ ^ 2) P := by
  have hcomp := measurable_acscpg_components prob α β δ ξ x₁ hξ hα_pos
  have hgbar_meas : Measurable (meanMap prob.probLaw G) :=
    (MeasureTheory.StronglyMeasurable.integral_prod_right' hG_unc.stronglyMeasurable).measurable
  have hstep_int : ∀ j : ℕ, 1 ≤ j →
      Integrable (fun ω ↦
        ‖G (acscpgW prob α β δ ξ x₁ (j + 1) ω) (ξ (j + 1) ω) -
          meanMap prob.probLaw G (acscpgW prob α β δ ξ x₁ (j + 1) ω)‖ ^ 2) P := by
    intro j hj
    have hj1 : 1 ≤ j + 1 := by omega
    have hindep : ProbabilityTheory.IndepFun
        (acscpgW prob α β δ ξ x₁ (j + 1)) (ξ (j + 1)) P :=
      (indepFun_acscpgStep_next_xi prob α β δ ξ x₁ hξ hξ_indep hα_pos hj).comp
        (measurable_fst.comp measurable_fst) measurable_id
    let Φ : EuclideanSpace ℝ (Fin n) × Ξ → ℝ := fun q ↦ ‖G q.1 q.2 - meanMap prob.probLaw G q.1‖ ^ 2
    have hΦ_meas : Measurable Φ :=
      ((hG_unc.sub (hgbar_meas.comp measurable_fst)).norm).pow_const 2
    have hprod_map :=
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hcomp (j + 1) hj1).2.1.aemeasurable (hξ (j + 1)).aemeasurable).1 hindep
    rw [hξ_law (j + 1)] at hprod_map
    have hΦ_prod :
        Integrable Φ ((Measure.map (acscpgW prob α β δ ξ x₁ (j + 1)) P).prod prob.probLaw) := by
      refine (MeasureTheory.integrable_prod_iff hΦ_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
      · refine Eventually.of_forall fun u ↦ ?_
        have h1 : Integrable (fun s ↦ ‖G u s‖ ^ 2) prob.probLaw := by
          simpa using (hG_memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
        have hdom : ∀ s, ‖Φ (u, s)‖ ≤ 2 * ‖G u s‖ ^ 2 + 2 * σSq := fun s ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hsub := norm_sq_young zero_lt_one (G u s) (-meanMap prob.probLaw G u)
          rw [norm_neg, ← sub_eq_add_neg] at hsub
          linarith [meanMap_norm_sq_le prob.probLaw hG_memLp hG_sec u]
        exact ((h1.const_mul 2).add (integrable_const (2 * σSq))).mono'
          (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall hdom)
      · refine Integrable.of_bound
          (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
            hΦ_meas.norm.aestronglyMeasurable)
          (4 * σSq) (Eventually.of_forall fun u ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq_norm : (fun s ↦ ‖Φ (u, s)‖) = fun s ↦ ‖G u s - meanMap prob.probLaw G u‖ ^ 2 :=
          funext fun s ↦ Real.norm_of_nonneg (sq_nonneg _)
        rw [heq_norm]
        exact integral_sub_meanMap_norm_sq_le prob.probLaw hG_memLp hG_sec u
    rw [← hprod_map] at hΦ_prod
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      ((hcomp (j + 1) hj1).2.1.prodMk (hξ (j + 1))).aemeasurable).1 hΦ_prod
  intro t ht
  have hmeas : Measurable (fun ω ↦
      ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω‖ ^ 2) := by
    refine (Measurable.norm ?_).pow_const 2
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hj1 : 1 ≤ j + 1 := by omega
    exact ((hG_unc.comp ((hcomp (j + 1) hj1).2.1.prodMk (hξ (j + 1)))).sub
      (hgbar_meas.comp (hcomp (j + 1) hj1).2.1)).const_smul (ewmaWeight β j (t - 1))
  have hdom : ∀ ω,
      ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω‖ ^ 2 ≤
        ((Finset.Icc 1 (t - 1)).card : ℝ) * ∑ j ∈ Finset.Icc 1 (t - 1),
          (ewmaWeight β j (t - 1)) ^ 2 *
            ‖G (acscpgW prob α β δ ξ x₁ (j + 1) ω) (ξ (j + 1) ω) -
              meanMap prob.probLaw G (acscpgW prob α β δ ξ x₁ (j + 1) ω)‖ ^ 2 := by
    intro ω
    let f : ℕ → ℝ := fun j ↦ |ewmaWeight β j (t - 1)| *
      ‖G (acscpgW prob α β δ ξ x₁ (j + 1) ω) (ξ (j + 1) ω) -
        meanMap prob.probLaw G (acscpgW prob α β δ ξ x₁ (j + 1) ω)‖
    have htri : ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω‖ ≤
        ∑ j ∈ Finset.Icc 1 (t - 1), f j :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        dsimp only [f]; rw [norm_smul, Real.norm_eq_abs])
    have hsq : ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω‖ ^ 2 ≤
        (∑ j ∈ Finset.Icc 1 (t - 1), f j) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        exact htri)
    have hcs := sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (t - 1)) (fun _ ↦ (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    refine hsq.trans (hcs.trans_eq ?_)
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; rw [mul_pow, sq_abs]
  have hint_rhs : Integrable (fun ω ↦
      ((Finset.Icc 1 (t - 1)).card : ℝ) * ∑ j ∈ Finset.Icc 1 (t - 1),
        (ewmaWeight β j (t - 1)) ^ 2 *
          ‖G (acscpgW prob α β δ ξ x₁ (j + 1) ω) (ξ (j + 1) ω) -
            meanMap prob.probLaw G (acscpgW prob α β δ ξ x₁ (j + 1) ω)‖ ^ 2) P :=
    (integrable_finsetSum _ fun j hj ↦
      (hstep_int j (Finset.mem_Icc.mp hj).1).const_mul _).const_mul _
  exact hint_rhs.mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom ω)

/-- General EWMA tracking mean-square error bound along an ACSCPG trajectory: for any jointly
measurable inner map `G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)` whose
expectation `meanMap prob.probLaw G` is `B_G`-Lipschitz (`0 ≤ B_G`) and whose second moment is
uniformly bounded (`∀ x, ∫ s, ‖G x s‖ ^ 2 ∂prob.probLaw ≤ σSq`), and any EWMA tracker `Y`
satisfying `Y 1 ω = 0` and `Y (t + 1) ω = (1 - β t) • Y t ω + β t • G (w_{t+1} ω) (ξ_{t+1} ω)`,
under step sizes `α t = C_a * t ^ (-a)` (`0 < C_a`) and `δ t = C_c * t ^ (-c)` (`0 ≤ C_c`,
`0 ≤ c ≤ a`) for all `t ≥ 1`, `0 < β t ≤ 1` for all `t ≥ 1`, and `β t = C_b * t ^ (-b)` for all
`t ≥ t₀` (`2 < C_b`, `0 < b ≤ 1`), there exists `D ≥ 0` such that for all `t ≥ 1`,
`𝔼[‖Y t - 𝔼[G(x_t, ξ)]‖ ^ 2] ≤ D * (t ^ (-min (2 * c - 2 * b) 1) + t ^ (-b))`. -/
theorem ewma_tracking_mse_le {n m d J k : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ prob.X)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : ProbabilityTheory.iIndepFun ξ P)
    (hξ_law : ∀ t, Measure.map (ξ t) P = prob.probLaw)
    {C_a C_b C_c a b c : ℝ} (hC_a : 0 < C_a) (hC_b : 2 < C_b) (hC_c : 0 ≤ C_c)
    (hca : c ≤ a) (hb_pos : 0 < b) (hb_le : b ≤ 1) (_hc_nonneg : 0 ≤ c)
    (hα_eq : ∀ t, 1 ≤ t → α t = C_a * (t : ℝ) ^ (-a))
    {t₀ : ℕ} (hβ_eq : ∀ t, t₀ ≤ t → β t = C_b * (t : ℝ) ^ (-b))
    (hδ_eq : ∀ t, 1 ≤ t → δ t = C_c * (t : ℝ) ^ (-c))
    (hβ_pos : ∀ t, 1 ≤ t → 0 < β t) (hβ_le_one : ∀ t, 1 ≤ t → β t ≤ 1)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k))
    (hG_unc : Measurable (Function.uncurry G))
    {B_G : ℝ} (hB_G : 0 ≤ B_G)
    (hG_lip : ∀ u₁ u₂,
      ‖meanMap prob.probLaw G u₁ - meanMap prob.probLaw G u₂‖ ≤ B_G * ‖u₁ - u₂‖)
    (hG_memLp : ∀ x, MemLp (G x) 2 prob.probLaw)
    {σSq : ℝ} (hG_sec : ∀ x, ∫ s, ‖G x s‖ ^ 2 ∂prob.probLaw ≤ σSq)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (hY_one : ∀ ω, Y 1 ω = 0)
    (hY_succ : ∀ {t : ℕ}, 1 ≤ t → ∀ ω,
      Y (t + 1) ω = (1 - β t) • Y t ω +
        β t • G (acscpgW prob α β δ ξ x₁ (t + 1) ω) (ξ (t + 1) ω)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (t : ℕ) (_ht : 1 ≤ t),
      ∫ ω, ‖Y t ω - meanMap prob.probLaw G (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ∂P ≤
        D * ((t : ℝ) ^ (-min (2 * c - 2 * b) 1) + (t : ℝ) ^ (-b)) := by
  have hσSq : 0 ≤ σSq :=
    (integral_nonneg fun s ↦ sq_nonneg ‖G 0 s‖).trans (hG_sec 0)
  have hα_pos : ∀ t, 1 ≤ t → 0 < α t := fun t ht ↦ by
    rw [hα_eq t ht]
    exact mul_pos hC_a (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _)
  have hδ_nonneg : ∀ t, 1 ≤ t → 0 ≤ δ t := fun t ht ↦ by
    rw [hδ_eq t ht]
    exact mul_nonneg hC_c (Real.rpow_nonneg (Nat.cast_nonneg t) _)
  obtain ⟨C_step, hC_step, hstep_sq⟩ :=
    acscpg_step_norm_sq_le (P := P) prob α β δ ξ hx₁ hξ hα_pos hδ_nonneg
  obtain ⟨R_X, hR_X_pos, hR_X⟩ := prob.hX_compact.isBounded.exists_pos_norm_le
  let ε : ℝ := (C_b - 2) / (2 * C_b)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  let C_4 : ℝ := (1 - ε) * C_b
  have hC_4 : 2 < C_4 := by
    have : C_4 = (C_b + 2) / 2 := by
      dsimp only [C_4, ε]
      field_simp [show C_b ≠ 0 by linarith]
      ring
    linarith
  let s_off : ℕ → ℝ := fun t ↦ ∫ ω, ewmaOffsetSq prob α β δ ξ x₁ t ω ∂P
  have hs_off_nonneg : ∀ t, 1 ≤ t → 0 ≤ s_off t := fun t _ ↦
    integral_nonneg fun ω ↦ ewmaOffsetSq_nonneg prob α β δ ξ x₁
      (fun i hi ↦ (hβ_pos i hi).le) hβ_le_one t ω
  let C_rhs : ℝ := ((2 + 1 / ε) / C_b) * C_step
  have hC_rhs_nonneg : 0 ≤ C_rhs := by positivity
  let e_min : ℝ := min (2 * c - b) (1 + b)
  have he_min_le_2c : e_min ≤ 2 * c - b := min_le_left _ _
  have he_min_le_2a : e_min ≤ 2 * a - b := he_min_le_2c.trans (by linarith)
  have hd_off_le : min (e_min - b) (e_min - b) ≤ 1 := by
    simp only [min_self]
    linarith [min_le_right (2 * c - b) (1 + b)]
  have hd_off_eq : min (e_min - b) (e_min - b) = min (2 * c - 2 * b) 1 := by
    simp only [min_self, e_min]
    have hsub := min_sub_sub_right (2 * c - b) (1 + b) b
    have h1 : 2 * c - b - b = 2 * c - 2 * b := by ring
    have h2 : 1 + b - b = 1 := by ring
    rw [h1, h2] at hsub
    exact hsub.symm
  have hcomp := measurable_acscpg_components prob α β δ ξ x₁ hξ hα_pos
  have hoff_int : ∀ u, 1 ≤ u → Integrable (ewmaOffsetSq prob α β δ ξ x₁ u) P := by
    intro u hu
    refine Integrable.of_bound ?_ (∑ k ∈ Finset.Icc 1 (u - 1), ewmaWeight β k (u - 1) *
        ((1 + 2 / β k) * R_X + R_X) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    · change AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.Icc 1 (u - 1), ewmaWeight β k (u - 1) *
        ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ u ω‖ ^ 2) P
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (((hcomp (k + 1) (by omega)).2.1.sub (hcomp u hu).1).norm.pow_const 2 |>.const_mul _
          |>.aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (ewmaOffsetSq_nonneg prob α β δ ξ x₁
        (fun i hi ↦ (hβ_pos i hi).le) hβ_le_one u ω)]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hβk_pos : 0 < β k := hβ_pos k hk_pos
      have hwk_norm : ‖acscpgW prob α β δ ξ x₁ (k + 1) ω‖ ≤ (1 + 2 / β k) * R_X := by
        rw [acscpgW_succ prob α β δ ξ x₁ hk_pos ω]
        have hle1 : |1 - 1 / β k| ≤ 1 / β k := by
          rw [abs_of_nonpos (sub_nonpos.mpr (one_le_one_div hβk_pos (hβ_le_one k hk_pos)))]
          linarith
        have h1 : ‖(1 - 1 / β k) • acscpgX prob α β δ ξ x₁ k ω‖ ≤ (1 / β k) * R_X := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hle1 (hR_X _ (acscpgX_mem prob α β δ ξ hx₁ hα_pos hk_pos ω))
            (norm_nonneg _) (by positivity)
        have h2 : ‖(1 / β k) • acscpgX prob α β δ ξ x₁ (k + 1) ω‖ ≤ (1 / β k) * R_X := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (hR_X _ (acscpgX_mem prob α β δ ξ hx₁ hα_pos (by omega) ω)) (by positivity)
        refine (norm_add_le _ _).trans ?_
        linarith [show (1 + 2 / β k) * R_X = R_X + (1 / β k) * R_X + (1 / β k) * R_X by ring]
      have hdiff_norm : ‖acscpgW prob α β δ ξ x₁ (k + 1) ω - acscpgX prob α β δ ξ x₁ u ω‖ ≤
          (1 + 2 / β k) * R_X + R_X :=
        (norm_sub_le _ _).trans
          (add_le_add hwk_norm (hR_X _ (acscpgX_mem prob α β δ ξ hx₁ hα_pos hu ω)))
      refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hdiff_norm))
        (ewmaWeight_Icc_one_nonneg (fun i hi ↦ (hβ_pos i hi).le) hβ_le_one hk_pos)
  have hs_off_step : ∀ t, max 1 t₀ ≤ t →
      s_off (t + 1) ≤
        (1 - C_4 * (t : ℝ) ^ (-b) + 0 * (C_4 * (t : ℝ) ^ (-b)) ^ 2) * s_off t +
          (C_rhs * C_a ^ 2) * (t : ℝ) ^ (-e_min) +
          (C_rhs * C_c ^ 2) * (t : ℝ) ^ (-e_min) := by
    intro t ht_max
    have ht : 1 ≤ t := (le_max_left 1 t₀).trans ht_max
    have ht_t₀ : t₀ ≤ t := (le_max_right 1 t₀).trans ht_max
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have ht_ge : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have hβt_pos : 0 < β t := hβ_pos t ht
    have hdx_int : Integrable (fun ω ↦
        ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2) P := by
      refine Integrable.of_bound
        (((hcomp (t + 1) (by omega)).1.sub (hcomp t ht).1).norm.pow_const 2).aestronglyMeasurable
        ((2 * R_X) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        have h1 : ‖acscpgX prob α β δ ξ x₁ (t + 1) ω‖ ≤ R_X :=
          hR_X _ (acscpgX_mem prob α β δ ξ hx₁ hα_pos (Nat.le_add_left 1 t) ω)
        have h2 : ‖acscpgX prob α β δ ξ x₁ t ω‖ ≤ R_X :=
          hR_X _ (acscpgX_mem prob α β δ ξ hx₁ hα_pos ht ω)
        linarith [norm_sub_le (acscpgX prob α β δ ξ x₁ (t + 1) ω)
          (acscpgX prob α β δ ξ x₁ t ω)])
    have h1_ε_nonneg : 0 ≤ 1 - (1 - ε) * β t := by
      have : (1 - ε) * β t ≤ 1 * 1 :=
        mul_le_mul (by linarith) (hβ_le_one t ht) (hβ_pos t ht).le zero_le_one
      linarith
    have hint_mono :
        s_off (t + 1) ≤ (1 - (1 - ε) * β t) * s_off t + ((2 + 1 / ε) / β t) *
            ∫ ω, ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 ∂P := by
      have hrhs_int := ((hoff_int t ht).const_mul (1 - (1 - ε) * β t)).add
        (hdx_int.const_mul ((2 + 1 / ε) / β t))
      calc
        s_off (t + 1)
            ≤ ∫ ω, ((1 - (1 - ε) * β t) * ewmaOffsetSq prob α β δ ξ x₁ t ω +
                ((2 + 1 / ε) / β t) *
                  ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2) ∂P :=
              integral_mono (hoff_int (t + 1) (by omega)) hrhs_int fun ω ↦
                ewmaOffsetSq_succ_le prob α β δ ξ x₁ hβ_pos hβ_le_one hε_pos ht ω
        _ = (1 - (1 - ε) * β t) * s_off t + ((2 + 1 / ε) / β t) *
              ∫ ω, ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 ∂P := by
            rw [integral_add ((hoff_int t ht).const_mul _) (hdx_int.const_mul _),
              integral_const_mul, integral_const_mul]
    have hcoeff_eq : (1 - ε) * β t = C_4 * (t : ℝ) ^ (-b) := by
      rw [hβ_eq t ht_t₀]; dsimp only [C_4]; ring
    have hnoise_term :
        ((2 + 1 / ε) / β t) *
            ∫ ω, ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 ∂P ≤
          (C_rhs * C_a ^ 2) * (t : ℝ) ^ (-e_min) + (C_rhs * C_c ^ 2) * (t : ℝ) ^ (-e_min) := by
      have h1 := mul_le_mul_of_nonneg_left (hstep_sq t ht)
        (show 0 ≤ (2 + 1 / ε) / β t by positivity)
      have hβ_inv : ((2 + 1 / ε) / β t) * C_step = C_rhs * (t : ℝ) ^ b := by
        rw [hβ_eq t ht_t₀, Real.rpow_neg ht_pos.le]; dsimp only [C_rhs]
        field_simp [show C_b ≠ 0 by linarith, (Real.rpow_pos_of_pos ht_pos b).ne']
      have ha_pow : α t ^ 2 * (t : ℝ) ^ b = C_a ^ 2 * (t : ℝ) ^ (-2 * a + b) := by
        rw [hα_eq t ht, mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (-a)) 2,
          ← Real.rpow_mul ht_pos.le, mul_assoc, ← Real.rpow_add ht_pos]; ring_nf
      have hc_pow : δ t ^ 2 * (t : ℝ) ^ b = C_c ^ 2 * (t : ℝ) ^ (-2 * c + b) := by
        rw [hδ_eq t ht, mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (-c)) 2,
          ← Real.rpow_mul ht_pos.le, mul_assoc, ← Real.rpow_add ht_pos]; ring_nf
      calc
        ((2 + 1 / ε) / β t) *
            ∫ ω, ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 ∂P
            ≤ (((2 + 1 / ε) / β t) * C_step) * (α t ^ 2 + δ t ^ 2) := by
              linarith [show ((2 + 1 / ε) / β t) * (C_step * (α t ^ 2 + δ t ^ 2)) =
                (((2 + 1 / ε) / β t) * C_step) * (α t ^ 2 + δ t ^ 2) by ring]
        _ = C_rhs * (α t ^ 2 * (t : ℝ) ^ b) + C_rhs * (δ t ^ 2 * (t : ℝ) ^ b) := by
              rw [hβ_inv]; ring
        _ = (C_rhs * C_a ^ 2) * (t : ℝ) ^ (-2 * a + b) +
              (C_rhs * C_c ^ 2) * (t : ℝ) ^ (-2 * c + b) := by
              rw [ha_pow, hc_pow]; ring
        _ ≤ (C_rhs * C_a ^ 2) * (t : ℝ) ^ (-e_min) + (C_rhs * C_c ^ 2) * (t : ℝ) ^ (-e_min) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht_ge (by linarith))
                (by positivity))
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht_ge (by linarith))
                (by positivity))
    rw [hcoeff_eq] at hint_mono; linarith
  obtain ⟨D_off, hD_off_nonneg, hs_off_bound⟩ :=
    exists_polyRecurrence_bound_from_cutoff e_min e_min t₀ le_rfl (by positivity) (by positivity)
      hC_4 hb_pos hb_le hd_off_le hs_off_nonneg fun t htM ↦
      hs_off_step t (max_le ((Nat.le_add_left 1 _).trans (le_trans (le_max_left _ _) htM))
        ((le_max_right _ _).trans htM))
  let s_rem : ℕ → ℝ := fun t ↦ ewmaRemWeight β t ^ 2
  have hs_rem_nonneg : ∀ t, 1 ≤ t → 0 ≤ s_rem t := fun t _ ↦ sq_nonneg _
  have hs_rem_step : ∀ t, max 1 t₀ ≤ t →
      s_rem (t + 1) ≤
        (1 - (2 * C_b) * (t : ℝ) ^ (-b) + (1 / 4) * ((2 * C_b) * (t : ℝ) ^ (-b)) ^ 2) *
          s_rem t + 0 * (t : ℝ) ^ (-(2 * b)) + 0 * (t : ℝ) ^ (-(2 * b)) := by
    intro t ht_max
    have ht : 1 ≤ t := (le_max_left 1 t₀).trans ht_max
    have ht_t₀ : t₀ ≤ t := (le_max_right 1 t₀).trans ht_max
    have hsucc := ewmaRemWeight_succ β ht
    have hcoeff : (1 - β t) ^ 2 =
        1 - (2 * C_b) * (t : ℝ) ^ (-b) + (1 / 4) * ((2 * C_b) * (t : ℝ) ^ (-b)) ^ 2 := by
      rw [hβ_eq t ht_t₀]; ring
    dsimp only [s_rem]
    rw [hsucc, mul_pow, hcoeff]
    ring_nf
    exact le_rfl
  obtain ⟨D_rem, hD_rem_nonneg, hs_rem_bound⟩ :=
    exists_polyRecurrence_bound_from_cutoff (2 * b) (2 * b) t₀ (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      le_rfl le_rfl (show 2 < 2 * C_b by linarith) hb_pos hb_le (by simp only [min_self]; linarith)
      hs_rem_nonneg fun t htM ↦
      hs_rem_step t (max_le ((Nat.le_add_left 1 _).trans (le_trans (le_max_left _ _) htM))
        ((le_max_right _ _).trans htM))
  have hgbar_meas : Measurable (meanMap prob.probLaw G) :=
    (MeasureTheory.StronglyMeasurable.integral_prod_right' hG_unc.stronglyMeasurable).measurable
  have hint_nsq := integrable_ewmaNoiseSum_norm_sq prob α β δ ξ x₁ hξ hξ_indep hξ_law
    hα_pos hG_unc hG_memLp hG_sec
  let s_n : ℕ → ℝ := fun t ↦
    ∫ ω, ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω‖ ^ 2 ∂P
  have hs_n_nonneg : ∀ t, 1 ≤ t → 0 ≤ s_n t := fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hfilt_seq := measurable_acscpgStateSeq_filt prob α β δ ξ x₁ hα_pos
  have hs_n_step : ∀ t, max 1 t₀ ≤ t →
      s_n (t + 1) ≤
        (1 - (2 * C_b) * (t : ℝ) ^ (-b) + (1 / 4) * ((2 * C_b) * (t : ℝ) ^ (-b)) ^ 2) *
          s_n t + (4 * σSq * C_b ^ 2) * (t : ℝ) ^ (-(2 * b)) + 0 * (t : ℝ) ^ (-(2 * b)) := by
    intro t ht_max
    have ht : 1 ≤ t := (le_max_left 1 t₀).trans ht_max
    have ht_t₀ : t₀ ≤ t := (le_max_right 1 t₀).trans ht_max
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    let V : Ω → EuclideanSpace ℝ (Fin k) :=
      ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t
    let W : Ω → EuclideanSpace ℝ (Fin n) := acscpgW prob α β δ ξ x₁ (t + 1)
    let Δ : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦
      G (W ω) (ξ (t + 1) ω) - meanMap prob.probLaw G (W ω)
    have hV_block : Measurable[acscpgFilt ξ (Set.Icc 1 t)] V := by
      refine Finset.measurable_sum _ fun j hj ↦ ?_
      obtain ⟨hj_ge, hj_le⟩ := Finset.mem_Icc.mp hj
      have hj1 : 1 ≤ j + 1 := by omega
      obtain ⟨hst_j, hx_j1⟩ := hfilt_seq j hj_ge
      have hsub_j : acscpgFilt ξ (Set.Icc 1 j) ≤ acscpgFilt ξ (Set.Icc 1 t) :=
        acscpgFilt_mono ξ (Set.Icc_subset_Icc_right (by omega))
      have hx_j : Measurable[acscpgFilt ξ (Set.Icc 1 t)] (acscpgX prob α β δ ξ x₁ j) :=
        (measurable_fst.comp hst_j).mono hsub_j le_rfl
      have hw_j1 : Measurable[acscpgFilt ξ (Set.Icc 1 t)]
          (acscpgW prob α β δ ξ x₁ (j + 1)) := by
        have heq : acscpgW prob α β δ ξ x₁ (j + 1) = fun ω ↦
            (1 - 1 / β j) • acscpgX prob α β δ ξ x₁ j ω +
              (1 / β j) • acscpgX prob α β δ ξ x₁ (j + 1) ω := by
          funext ω; exact acscpgW_succ prob α β δ ξ x₁ hj_ge ω
        rw [heq]
        exact (hx_j.const_smul (1 - 1 / β j)).add
          ((hx_j1.mono hsub_j le_rfl).const_smul (1 / β j))
      have hxi_j1 : Measurable[acscpgFilt ξ (Set.Icc 1 t)] (ξ (j + 1)) :=
        measurable_acscpgFilt_eval ξ (Set.mem_Icc.2 ⟨hj1, by omega⟩)
      exact ((hG_unc.comp (hw_j1.prodMk hxi_j1)).sub (hgbar_meas.comp hw_j1)).const_smul
        (ewmaWeight β j (t - 1))
    have hW_block : Measurable[acscpgFilt ξ (Set.Icc 1 t)] W := by
      obtain ⟨hst_t, hx_t1⟩ := hfilt_seq t ht
      have hx_t : Measurable[acscpgFilt ξ (Set.Icc 1 t)] (acscpgX prob α β δ ξ x₁ t) :=
        measurable_fst.comp hst_t
      have heq : W = fun ω ↦
          (1 - 1 / β t) • acscpgX prob α β δ ξ x₁ t ω +
            (1 / β t) • acscpgX prob α β δ ξ x₁ (t + 1) ω := by
        funext ω; exact acscpgW_succ prob α β δ ξ x₁ ht ω
      rw [heq]
      exact (hx_t.const_smul (1 - 1 / β t)).add (hx_t1.const_smul (1 / β t))
    have hVW_indep : ProbabilityTheory.IndepFun (fun ω ↦ (V ω, W ω)) (ξ (t + 1)) P :=
      indepFun_of_measurable_acscpgFilt hξ hξ_indep (by simp [Set.mem_Icc])
        (hV_block.prodMk hW_block)
    have hle_amb : acscpgFilt ξ (Set.Icc 1 t) ≤ ‹MeasurableSpace Ω› :=
      acscpgFilt_le hξ (Set.Icc 1 t)
    have hV_meas : Measurable V := hV_block.mono hle_amb le_rfl
    have hW_meas : Measurable W := hW_block.mono hle_amb le_rfl
    have hΔ_meas : Measurable Δ :=
      (hG_unc.comp (hW_meas.prodMk (hξ (t + 1)))).sub (hgbar_meas.comp hW_meas)
    have hΔ_sq_int : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) P := by
      have hβΔ_eq : ∀ ω, β t • Δ ω =
          ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ (t + 1) ω -
            (1 - β t) • V ω := fun ω ↦ by
        rw [ewmaNoiseSum_succ prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ ht ω]; abel
      have hβΔ_int : Integrable (fun ω ↦ ‖β t • Δ ω‖ ^ 2) P := by
        refine (((hint_nsq (t + 1) (by omega)).const_mul 2).add
          (((hint_nsq t ht).const_mul ((1 - β t) ^ 2)).const_mul 2)).mono'
          ((hΔ_meas.const_smul (β t)).norm.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), hβΔ_eq ω]
        have hy := norm_sq_young zero_lt_one
          (ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ (t + 1) ω)
          (-((1 - β t) • V ω))
        rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← sub_eq_add_neg] at hy
        dsimp only [Pi.add_apply]
        dsimp only [V] at hy ⊢
        linarith
      have hscale : (fun ω ↦ ‖Δ ω‖ ^ 2) = fun ω ↦ (β t ^ 2)⁻¹ * ‖β t • Δ ω‖ ^ 2 := by
        ext ω; rw [norm_smul, Real.norm_of_nonneg (hβ_pos t ht).le, mul_pow]
        field_simp [(hβ_pos t ht).ne']
      rw [hscale]; exact hβΔ_int.const_mul _
    have hinner_int : Integrable (fun ω ↦ ⟪V ω, Δ ω⟫_ℝ) P := by
      refine ((hint_nsq t ht).add hΔ_sq_int).mono'
        (continuous_inner.measurable.comp (hV_meas.prodMk hΔ_meas)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      change |⟪V ω, Δ ω⟫_ℝ| ≤
        ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω‖ ^ 2 + ‖Δ ω‖ ^ 2
      have h1 := abs_real_inner_le_norm (V ω) (Δ ω)
      have h2 := two_mul_le_add_sq ‖V ω‖ ‖Δ ω‖
      have h3 : 0 ≤ ‖V ω‖ * ‖Δ ω‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      dsimp only [V] at h1 h2 h3
      linarith
    have horth : ∫ ω, ⟪V ω, Δ ω⟫_ℝ ∂P = 0 :=
      integral_indepFun_inner_sub_eq_zero (hV_meas.prodMk hW_meas) (hξ (t + 1)) hVW_indep
        (hξ_law (t + 1)) (fun p ↦ p.1) measurable_fst (fun p s ↦ G p.2 s)
        (hG_unc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        (fun p ↦ (hG_memLp p.2).integrable one_le_two) hinner_int
    have hΔ_exp : ∫ ω, ‖Δ ω‖ ^ 2 ∂P ≤ 4 * σSq := by
      let Φ : EuclideanSpace ℝ (Fin n) × Ξ → ℝ :=
        fun q ↦ ‖G q.1 q.2 - meanMap prob.probLaw G q.1‖ ^ 2
      have hΦ_meas : Measurable Φ :=
        ((hG_unc.sub (hgbar_meas.comp measurable_fst)).norm).pow_const 2
      have hW_indep : ProbabilityTheory.IndepFun W (ξ (t + 1)) P :=
        hVW_indep.comp measurable_snd measurable_id
      rw [integral_indepFun_real_eq hW_meas (hξ (t + 1)) hW_indep (hξ_law (t + 1))
        hΦ_meas hΔ_sq_int]
      calc
        ∫ ω, (∫ s, Φ (W ω, s) ∂prob.probLaw) ∂P
            ≤ ∫ _ω, 4 * σSq ∂P :=
              integral_mono_of_nonneg
                (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
                (integrable_const _) (Eventually.of_forall fun ω ↦
                  integral_sub_meanMap_norm_sq_le prob.probLaw hG_memLp hG_sec (W ω))
        _ = 4 * σSq := by simp
    have hexpand : ∀ ω,
        ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ (t + 1) ω‖ ^ 2 =
          (1 - β t) ^ 2 * ‖V ω‖ ^ 2 + 2 * (1 - β t) * β t * ⟪V ω, Δ ω⟫_ℝ +
            β t ^ 2 * ‖Δ ω‖ ^ 2 := by
      intro ω
      rw [ewmaNoiseSum_succ prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ ht ω]
      change ‖(1 - β t) • V ω + β t • Δ ω‖ ^ 2 = _
      rw [norm_add_sq_real ((1 - β t) • V ω) (β t • Δ ω),
        norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hβ_le_one t ht)),
        Real.norm_of_nonneg (hβ_pos t ht).le,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hint_v2 : Integrable (fun ω ↦
        (1 - β t) ^ 2 * ‖V ω‖ ^ 2 + 2 * (1 - β t) * β t * ⟪V ω, Δ ω⟫_ℝ) P :=
      ((hint_nsq t ht).const_mul ((1 - β t) ^ 2)).add (hinner_int.const_mul (2 * (1 - β t) * β t))
    have hs_eq : s_n (t + 1) =
        (1 - β t) ^ 2 * s_n t + β t ^ 2 * ∫ ω, ‖Δ ω‖ ^ 2 ∂P := by
      dsimp only [s_n, V] at hint_v2 ⊢
      simp_rw [hexpand]
      rw [integral_add hint_v2 (hΔ_sq_int.const_mul _),
        integral_add ((hint_nsq t ht).const_mul _) (hinner_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, horth]
      ring
    have hcoeff_sn : (1 - β t) ^ 2 =
        1 - (2 * C_b) * (t : ℝ) ^ (-b) + (1 / 4) * ((2 * C_b) * (t : ℝ) ^ (-b)) ^ 2 := by
      rw [hβ_eq t ht_t₀]; ring
    have hβ_sq_eq : β t ^ 2 = C_b ^ 2 * (t : ℝ) ^ (-2 * b) := by
      rw [hβ_eq t ht_t₀, mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (-b)) 2,
        ← Real.rpow_mul ht_pos.le]
      ring_nf
    rw [hs_eq, hcoeff_sn, hβ_sq_eq]
    have hmul_Δ := mul_le_mul_of_nonneg_left hΔ_exp (mul_nonneg (sq_nonneg C_b)
      (Real.rpow_nonneg ht_pos.le (-2 * b)))
    linarith [show (C_b ^ 2 * (t : ℝ) ^ (-2 * b)) * (4 * σSq) =
      (4 * σSq * C_b ^ 2) * (t : ℝ) ^ (-(2 * b)) by ring_nf]
  obtain ⟨D_n, hD_n_nonneg, hs_n_bound⟩ :=
    exists_polyRecurrence_bound_from_cutoff (2 * b) (2 * b) t₀ (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      (show (0 : ℝ) ≤ 4 * σSq * C_b ^ 2 by positivity) le_rfl (show 2 < 2 * C_b by linarith)
      hb_pos hb_le (by simp only [min_self]; linarith) hs_n_nonneg fun t htM ↦
      hs_n_step t (max_le ((Nat.le_add_left 1 _).trans (le_trans (le_max_left _ _) htM))
        ((le_max_right _ _).trans htM))
  let D_tot : ℝ := max (3 * B_G ^ 2 * D_off) (3 * σSq * D_rem + 3 * D_n)
  refine ⟨D_tot, le_max_of_le_left (by positivity), fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hY_sum : ∀ {u : ℕ}, 1 ≤ u → ∀ ω : Ω,
      Y u ω = ∑ j ∈ Finset.Icc 1 (u - 1), ewmaWeight β j (u - 1) •
        G (acscpgW prob α β δ ξ x₁ (j + 1) ω) (ξ (j + 1) ω) := fun hu ω ↦
    ewma_eq_sum_of_recurrence β (fun k ↦ Y k ω)
      (fun k ↦ G (acscpgW prob α β δ ξ x₁ k ω) (ξ k ω))
      (hY_one ω) (fun {k} hk ↦ hY_succ hk ω) hu
  have hpt : ∀ ω,
      ‖Y t ω - meanMap prob.probLaw G (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ≤
        3 * σSq * s_rem t +
        3 * B_G ^ 2 * ewmaOffsetSq prob α β δ ξ x₁ t ω +
        3 * ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω‖ ^ 2 := by
    intro ω
    let x := acscpgX prob α β δ ξ x₁ t ω
    let gbar := meanMap prob.probLaw G
    have hdecomp : Y t ω - gbar x = (-ewmaRemWeight β t) • gbar x +
        (∑ j ∈ Finset.Icc 1 (t - 1), ewmaWeight β j (t - 1) •
          (gbar (acscpgW prob α β δ ξ x₁ (j + 1) ω) - gbar x)) +
        ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω := by
      have h1 : gbar x = ewmaRemWeight β t • gbar x +
          ∑ j ∈ Finset.Icc 1 (t - 1), ewmaWeight β j (t - 1) • gbar x := by
        rw [← Finset.sum_smul, ← add_smul, ewmaRemWeight_add_sum_eq_one β t, one_smul]
      rw [hY_sum ht ω, ewmaNoiseSum]
      nth_rw 1 [h1]
      rw [add_assoc, ← Finset.sum_add_distrib]
      conv_lhs =>
        rw [sub_eq_add_neg, neg_add, ← neg_smul, ← Finset.sum_neg_distrib, add_comm,
          add_assoc, ← Finset.sum_add_distrib]
      refine congrArg ((-ewmaRemWeight β t) • gbar x + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [smul_sub]; abel
    rw [hdecomp]
    have h3 := norm_sq_three_add_le ((-ewmaRemWeight β t) • gbar x)
      (∑ j ∈ Finset.Icc 1 (t - 1), ewmaWeight β j (t - 1) •
        (gbar (acscpgW prob α β δ ξ x₁ (j + 1) ω) - gbar x))
      (ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω)
    have ha_sq : ‖(-ewmaRemWeight β t) • gbar x‖ ^ 2 ≤ σSq * s_rem t := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (meanMap_norm_sq_le prob.probLaw hG_memLp hG_sec x) (sq_nonneg _)
    have hb_sq :
        ‖∑ j ∈ Finset.Icc 1 (t - 1), ewmaWeight β j (t - 1) •
          (gbar (acscpgW prob α β δ ξ x₁ (j + 1) ω) - gbar x)‖ ^ 2 ≤
        B_G ^ 2 * ewmaOffsetSq prob α β δ ξ x₁ t ω := by
      refine (subconvex_sum_norm_sq_le (Finset.Icc 1 (t - 1))
        (fun j hj ↦ ewmaWeight_Icc_one_nonneg (fun i hi ↦ (hβ_pos i hi).le) hβ_le_one
          (Finset.mem_Icc.mp hj).1)
        (sum_Icc_one_ewmaWeight_le_one hβ_le_one t)).trans ?_
      rw [ewmaOffsetSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hlip2 : ‖gbar (acscpgW prob α β δ ξ x₁ (j + 1) ω) - gbar x‖ ^ 2 ≤
          B_G ^ 2 * ‖acscpgW prob α β δ ξ x₁ (j + 1) ω - x‖ ^ 2 := by
        have hsq : ‖gbar (acscpgW prob α β δ ξ x₁ (j + 1) ω) - gbar x‖ ^ 2 ≤
            (B_G * ‖acscpgW prob α β δ ξ x₁ (j + 1) ω - x‖) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
            exact hG_lip (acscpgW prob α β δ ξ x₁ (j + 1) ω) x)
        linarith [show (B_G * ‖acscpgW prob α β δ ξ x₁ (j + 1) ω - x‖) ^ 2 =
          B_G ^ 2 * ‖acscpgW prob α β δ ξ x₁ (j + 1) ω - x‖ ^ 2 by ring]
      calc
        ewmaWeight β j (t - 1) * ‖gbar (acscpgW prob α β δ ξ x₁ (j + 1) ω) - gbar x‖ ^ 2
            ≤ ewmaWeight β j (t - 1) * (B_G ^ 2 * ‖acscpgW prob α β δ ξ x₁ (j + 1) ω - x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hlip2 (ewmaWeight_Icc_one_nonneg
                (fun i hi ↦ (hβ_pos i hi).le) hβ_le_one (Finset.mem_Icc.mp hj).1)
        _ = B_G ^ 2 * (ewmaWeight β j (t - 1) * ‖acscpgW prob α β δ ξ x₁ (j + 1) ω - x‖ ^ 2) := by
              ring
    linarith
  have hint_nsq_t := hint_nsq t ht
  have hint12 : Integrable (fun ω ↦
      3 * σSq * s_rem t + 3 * B_G ^ 2 * ewmaOffsetSq prob α β δ ξ x₁ t ω) P :=
    (integrable_const _).add ((hoff_int t ht).const_mul _)
  have hrhs_int := hint12.add (hint_nsq_t.const_mul 3)
  have hrem_t : s_rem t ≤ D_rem * (t : ℝ) ^ (-b) := by
    simpa only [min_self, show 2 * b - b = b by ring] using hs_rem_bound t ht
  have hoff_t : s_off t ≤ D_off * (t : ℝ) ^ (-min (2 * c - 2 * b) 1) := by
    rw [← hd_off_eq]
    exact hs_off_bound t ht
  have hn_t : s_n t ≤ D_n * (t : ℝ) ^ (-b) := by
    simpa only [min_self, show 2 * b - b = b by ring] using hs_n_bound t ht
  calc
    ∫ ω, ‖Y t ω - meanMap prob.probLaw G (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ∂P
        ≤ ∫ ω, (3 * σSq * s_rem t + 3 * B_G ^ 2 * ewmaOffsetSq prob α β δ ξ x₁ t ω +
            3 * ‖ewmaNoiseSum prob.probLaw G β (acscpgW prob α β δ ξ x₁) ξ t ω‖ ^ 2) ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hrhs_int
            (Eventually.of_forall hpt)
    _ = 3 * σSq * s_rem t + 3 * B_G ^ 2 * s_off t +
          3 * s_n t := by
          rw [integral_add hint12 (hint_nsq_t.const_mul 3),
            integral_add (integrable_const _) ((hoff_int t ht).const_mul _),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_const_mul, integral_const_mul]
    _ ≤ (3 * B_G ^ 2 * D_off) * (t : ℝ) ^ (-min (2 * c - 2 * b) 1) +
          (3 * σSq * D_rem + 3 * D_n) * (t : ℝ) ^ (-b) := by
          have h1 := mul_le_mul_of_nonneg_left hoff_t (show 0 ≤ 3 * B_G ^ 2 by positivity)
          have h2 := mul_le_mul_of_nonneg_left hrem_t (show 0 ≤ 3 * σSq by positivity)
          have h3 := mul_le_mul_of_nonneg_left hn_t zero_le_three
          linarith
    _ ≤ D_tot * ((t : ℝ) ^ (-min (2 * c - 2 * b) 1) + (t : ℝ) ^ (-b)) := by
          have h1 := mul_le_mul_of_nonneg_right (le_max_left (3 * B_G ^ 2 * D_off)
            (3 * σSq * D_rem + 3 * D_n)) (Real.rpow_nonneg ht_pos.le (-min (2 * c - 2 * b) 1))
          have h2 := mul_le_mul_of_nonneg_right (le_max_right (3 * B_G ^ 2 * D_off)
            (3 * σSq * D_rem + 3 * D_n)) (Real.rpow_nonneg ht_pos.le (-b))
          rw [mul_add]
          exact add_le_add h1 h2

/-- Tracking mean-square error bounds for the ACSCPG moving-average inner-function estimators
`acscpgY` and `acscpgZ`: under polynomial step sizes `α t = C_a * t ^ (-a)` (`0 < C_a`) and
`δ t = C_c * t ^ (-c)` (`0 ≤ C_c`, `0 ≤ c ≤ a`) for all `t ≥ 1`, together with `0 < β t ≤ 1` for
all `t ≥ 1` and `β t = C_b * t ^ (-b)` for all `t ≥ t₀` (`2 < C_b`, `0 < b ≤ 1`), there exist
constants `D_y, D_z ≥ 0` such that for all `t ≥ 1`,
`𝔼[‖y_t - 𝔼[g(x_t, ξ)]‖ ^ 2] ≤ D_y * (t ^ (-min (2 * c - 2 * b) 1) + t ^ (-b))` and
`𝔼[‖z_t - 𝔼[h(x_t, ξ)]‖ ^ 2] ≤ D_z * (t ^ (-min (2 * c - 2 * b) 1) + t ^ (-b))`. -/
theorem acscpg_tracking_mse_le {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ prob.X)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : ProbabilityTheory.iIndepFun ξ P)
    (hξ_law : ∀ t, Measure.map (ξ t) P = prob.probLaw)
    {C_a C_b C_c a b c : ℝ} (hC_a : 0 < C_a) (hC_b : 2 < C_b) (hC_c : 0 ≤ C_c)
    (hca : c ≤ a) (hb_pos : 0 < b) (hb_le : b ≤ 1) (hc_nonneg : 0 ≤ c)
    (hα_eq : ∀ t, 1 ≤ t → α t = C_a * (t : ℝ) ^ (-a))
    {t₀ : ℕ} (hβ_eq : ∀ t, t₀ ≤ t → β t = C_b * (t : ℝ) ^ (-b))
    (hδ_eq : ∀ t, 1 ≤ t → δ t = C_c * (t : ℝ) ^ (-c))
    (hβ_pos : ∀ t, 1 ≤ t → 0 < β t) (hβ_le_one : ∀ t, 1 ≤ t → β t ≤ 1) :
    (∃ D_y : ℝ, 0 ≤ D_y ∧ ∀ (t : ℕ) (_ht : 1 ≤ t),
      ∫ ω, ‖acscpgY prob α β δ ξ x₁ t ω -
        meanMap prob.probLaw prob.g (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ∂P ≤
        D_y * ((t : ℝ) ^ (-min (2 * c - 2 * b) 1) + (t : ℝ) ^ (-b))) ∧
    (∃ D_z : ℝ, 0 ≤ D_z ∧ ∀ (t : ℕ) (_ht : 1 ≤ t),
      ∫ ω, ‖acscpgZ prob α β δ ξ x₁ t ω -
        meanMap prob.probLaw prob.h (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ∂P ≤
        D_z * ((t : ℝ) ^ (-min (2 * c - 2 * b) 1) + (t : ℝ) ^ (-b))) := by
  refine ⟨?_, ?_⟩
  · exact ewma_tracking_mse_le prob α β δ ξ hx₁ hξ hξ_indep hξ_law
      hC_a hC_b hC_c hca hb_pos hb_le hc_nonneg hα_eq hβ_eq hδ_eq hβ_pos hβ_le_one
      prob.g (measurable_uncurry_innerMap prob.hg_meas prob.hg_diff) prob.hB_g
      (norm_sub_meanMap_le prob.probLaw prob.hg_meas prob.hg_diff prob.hB_g prob.hg_grad_bound
        prob.hg_grad_lip prob.hg_memLp)
      prob.hg_memLp prob.hg_second_moment (acscpgY prob α β δ ξ x₁)
      (acscpgY_one prob α β δ ξ x₁) (fun {t} ht ω ↦ acscpgY_succ prob α β δ ξ x₁ ht ω)
  · exact ewma_tracking_mse_le prob α β δ ξ hx₁ hξ hξ_indep hξ_law
      hC_a hC_b hC_c hca hb_pos hb_le hc_nonneg hα_eq hβ_eq hδ_eq hβ_pos hβ_le_one
      prob.h (measurable_uncurry_innerMap prob.hh_meas prob.hh_diff) prob.hB_h
      (norm_sub_meanMap_le prob.probLaw prob.hh_meas prob.hh_diff prob.hB_h prob.hh_grad_bound
        prob.hh_grad_lip prob.hh_memLp)
      prob.hh_memLp prob.hh_second_moment (acscpgZ prob α β δ ξ x₁)
      (acscpgZ_one prob α β δ ξ x₁) (fun {t} ht ω ↦ acscpgZ_succ prob α β δ ξ x₁ ht ω)

/- Non-vacuity check: concrete `CompositionalProblem 1 1 1 1 Unit` with clipped polynomial step
sizes `β t = min 1 (3 * t ^ (-1))` (`t₀ = 3`) satisfies all hypotheses of
`PaperLib.Optimization.acscpg_tracking_mse_le`. -/
section NonVacuity

private noncomputable def witnessMap (t : ℝ) : ℝ := 1 - Real.cos t

private lemma hasDerivAt_witnessMap (t : ℝ) : HasDerivAt witnessMap (Real.sin t) t := by
  have h : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (0 - -Real.sin t) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)
  have h' : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin t) t := by
    convert h using 1; ring
  exact h'

private lemma convexOn_witnessMap : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) witnessMap := by
  refine ⟨convex_Icc (-1) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.two_le_pi, hx.1], by linarith [Real.two_le_pi, hx.2]⟩
  have hy' : y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.two_le_pi, hy.1], by linarith [Real.two_le_pi, hy.2]⟩
  have h := strictConcaveOn_cos_Icc.concaveOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul, witnessMap] at h ⊢; linarith

private noncomputable def witnessVec (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![witnessMap (x 0)]

private noncomputable def witnessVecLin (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦
      Real.sin (x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))

private lemma hasFDerivAt_witnessVec (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt witnessVec (witnessVecLin x) x := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  have hpi : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ witnessMap (p u))
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ Real.sin (p x) • p) x :=
    hasFDerivAt_pi.mpr fun _ ↦ (hasDerivAt_witnessMap (p x)).comp_hasFDerivAt x p.hasFDerivAt
  have hev : witnessVec =
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap ∘
        fun u : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ witnessMap (p u)) := by
    ext u i; fin_cases i; rfl
  rw [hev]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp x hpi

private lemma witnessVec_grad_bound (x : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ witnessVec x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [(hasFDerivAt_witnessVec x).fderiv]
  have hnorm : ‖witnessVecLin x v‖ = |Real.sin (x 0) * v 0| := by
    simp [witnessVecLin, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v (0 : Fin 1)
  rw [hnorm, abs_mul, one_mul]
  exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (x 0)) (abs_nonneg _)).trans (by linarith)

private lemma witnessVec_grad_lip (x₁ x₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ witnessVec x₁ - fderiv ℝ witnessVec x₂‖ ≤ 1 * ‖x₁ - x₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(fderiv ℝ witnessVec x₁) v - (fderiv ℝ witnessVec x₂) v‖ ≤ 1 * ‖x₁ - x₂‖ * ‖v‖
  rw [(hasFDerivAt_witnessVec x₁).fderiv, (hasFDerivAt_witnessVec x₂).fderiv]
  have hnorm : ‖witnessVecLin x₁ v - witnessVecLin x₂ v‖ =
      |(Real.sin (x₁ 0) - Real.sin (x₂ 0)) * v 0| := by
    simp [witnessVecLin, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, sub_mul]
  have hx0 : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := by
    simpa using PiLp.norm_apply_le (x₁ - x₂) (0 : Fin 1)
  have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v (0 : Fin 1)
  rw [hnorm, abs_mul, one_mul]
  exact (mul_le_mul_of_nonneg_right ((Real.abs_sin_sub_sin_le (x₁ 0) (x₂ 0)).trans hx0)
    (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hv0 (norm_nonneg _))

private lemma witnessVec_second_moment (x : EuclideanSpace ℝ (Fin 1)) :
    ∫ _ : Unit, ‖witnessVec x‖ ^ 2 ∂(Measure.dirac ()) ≤ 4 := by
  rw [integral_dirac, show ‖witnessVec x‖ = |witnessMap (x 0)| by
    simp [witnessVec, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs], sq_abs]
  have hb : |witnessMap (x 0)| ≤ 2 :=
    (abs_sub _ _).trans (by rw [abs_one]; linarith [Real.abs_cos_le_one (x 0)])
  nlinarith [abs_le.mp hb]

private lemma witnessVec_convexOn :
    ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (fun x ↦ (∫ _ : Unit, witnessVec x ∂(Measure.dirac ())) 0) := by
  refine ⟨convex_closedBall 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  change (∫ _ : Unit, witnessVec (a • x + b • y) ∂Measure.dirac ()) 0 ≤
      a * (∫ _ : Unit, witnessVec x ∂Measure.dirac ()) 0 +
        b * (∫ _ : Unit, witnessVec y ∂Measure.dirac ()) 0
  rw [integral_dirac, integral_dirac, integral_dirac]
  have hmem : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      z 0 ∈ Set.Icc (-1 : ℝ) 1 := fun z hz ↦ by
    have h1 : |z 0| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z (0 : Fin 1)
    have h2 : ‖z‖ ≤ 1 := by simpa [dist_zero_right] using hz
    exact abs_le.mp (h1.trans h2)
  exact convexOn_witnessMap.2 (hmem x hx) (hmem y hy) ha hb hab

private noncomputable def witnessProb : CompositionalProblem 1 1 1 1 Unit where
  probLaw := Measure.dirac ()
  f := fun y ↦ y 0
  q := id
  g := fun x _ ↦ witnessVec x
  h := fun x _ ↦ witnessVec x
  R := fun _ ↦ 0
  X := Metric.closedBall 0 1
  cHuber := 2
  boundF := 1
  lipF := 0
  boundQ := 1
  lipQ := 0
  boundG := 1
  lipG := 1
  boundH := 1
  lipH := 1
  varG := 4
  varH := 4
  hX_ne := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  hX_compact := isCompact_closedBall 0 1
  hX_convex := convex_closedBall 0 1
  hf_diff := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).differentiable
  hB_f := zero_le_one
  hf_grad_bound := fun y ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    change |(fderiv ℝ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y) v| ≤ 1 * ‖v‖
    rw [ContinuousLinearMap.fderiv]; simpa using PiLp.norm_apply_le v (0 : Fin 1)
  hL_f := le_rfl
  hf_grad_lip := fun y₁ y₂ ↦ by
    change ‖fderiv ℝ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y₁ -
      fderiv ℝ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y₂‖ ≤ 0 * ‖y₁ - y₂‖
    rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, sub_self, norm_zero, zero_mul]
  hq_diff := differentiable_id
  hB_q := zero_le_one
  hq_grad_bound := fun z ↦ by
    rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le
  hL_q := le_rfl
  hq_grad_lip := fun z₁ z₂ ↦ by
    rw [fderiv_id, fderiv_id, sub_self, norm_zero, zero_mul]
  hg_meas := fun _ ↦ measurable_const
  hg_diff := fun _ x ↦ (hasFDerivAt_witnessVec x).differentiableAt
  hB_g := zero_le_one
  hg_grad_bound := fun x _ ↦ witnessVec_grad_bound x
  hL_g := zero_le_one
  hg_grad_lip := fun x₁ x₂ _ ↦ witnessVec_grad_lip x₁ x₂
  hg_memLp := fun _ ↦ memLp_const _
  hσ_gSq := by norm_num
  hg_second_moment := witnessVec_second_moment
  hh_meas := fun _ ↦ measurable_const
  hh_diff := fun _ x ↦ (hasFDerivAt_witnessVec x).differentiableAt
  hB_h := zero_le_one
  hh_grad_bound := fun x _ ↦ witnessVec_grad_bound x
  hL_h := zero_le_one
  hh_grad_lip := fun x₁ x₂ _ ↦ witnessVec_grad_lip x₁ x₂
  hh_memLp := fun _ ↦ memLp_const _
  hσ_hSq := by norm_num
  hh_second_moment := witnessVec_second_moment
  hcHuber_nonneg := by norm_num
  hcHuber_bound := fun x _ j ↦ by
    fin_cases j; rw [integral_dirac]; dsimp only [witnessVec, witnessMap]
    change 1 - Real.cos (x 0) ≤ 2; linarith [Real.neg_one_le_cos (x 0)]
  hR_convex := convexOn_const 0 convex_univ
  hF_convex := witnessVec_convexOn
  hQ_convex := fun j ↦ by fin_cases j; exact witnessVec_convexOn

private lemma iIndepFun_unit_const :
    ProbabilityTheory.iIndepFun (fun (_ : ℕ) (_ : Unit) ↦ ()) (Measure.dirac ()) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hempty : ∃ i ∈ S, (fun _ : Unit ↦ ()) ⁻¹' sets i = ∅
  · obtain ⟨i₀, hi₀, he₀⟩ := hempty
    have hL : (⋂ i ∈ S, (fun _ : Unit ↦ ()) ⁻¹' sets i) = ∅ :=
      Set.eq_empty_of_subset_empty fun ω hω ↦ by
        have := Set.mem_iInter₂.mp hω i₀ hi₀; rwa [he₀] at this
    rw [hL, measure_empty, Finset.prod_eq_zero hi₀ (by rw [he₀, measure_empty])]
  · push Not at hempty
    have huniv : ∀ i ∈ S, (fun _ : Unit ↦ ()) ⁻¹' sets i = Set.univ := fun i hi ↦ by
      obtain ⟨u, hu⟩ := hempty i hi; cases u; ext ⟨⟩; simpa using hu
    have hL : (⋂ i ∈ S, (fun _ : Unit ↦ ()) ⁻¹' sets i) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_univ, iff_true]
      intro i hi; rw [huniv i hi]; exact Set.mem_univ ω
    rw [hL, measure_univ, Finset.prod_eq_one fun i hi ↦ by rw [huniv i hi, measure_univ]]

example :
    let β : ℕ → ℝ := fun t ↦ min 1 (3 * (t : ℝ) ^ (-(1 : ℝ)))
    let α : ℕ → ℝ := fun t ↦ (t : ℝ) ^ (-(1 : ℝ))
    let δ : ℕ → ℝ := fun t ↦ (t : ℝ) ^ (-(1 : ℝ))
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    (∃ D_y : ℝ, 0 ≤ D_y ∧ ∀ (t : ℕ), 1 ≤ t →
      ∫ ω, ‖acscpgY witnessProb α β δ (fun _ _ ↦ ()) x₁ t ω -
        meanMap witnessProb.probLaw witnessProb.g
          (acscpgX witnessProb α β δ (fun _ _ ↦ ()) x₁ t ω)‖ ^ 2 ∂(Measure.dirac ()) ≤
        D_y * ((t : ℝ) ^ (-min (2 * (1 : ℝ) - 2 * 1) 1) + (t : ℝ) ^ (-(1 : ℝ)))) ∧
    (∃ D_z : ℝ, 0 ≤ D_z ∧ ∀ (t : ℕ), 1 ≤ t →
      ∫ ω, ‖acscpgZ witnessProb α β δ (fun _ _ ↦ ()) x₁ t ω -
        meanMap witnessProb.probLaw witnessProb.h
          (acscpgX witnessProb α β δ (fun _ _ ↦ ()) x₁ t ω)‖ ^ 2 ∂(Measure.dirac ()) ≤
        D_z * ((t : ℝ) ^ (-min (2 * (1 : ℝ) - 2 * 1) 1) + (t : ℝ) ^ (-(1 : ℝ)))) := by
  let β : ℕ → ℝ := fun t ↦ min 1 (3 * (t : ℝ) ^ (-(1 : ℝ)))
  let α : ℕ → ℝ := fun t ↦ (t : ℝ) ^ (-(1 : ℝ))
  let δ : ℕ → ℝ := fun t ↦ (t : ℝ) ^ (-(1 : ℝ))
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hx₁ : x₁ ∈ witnessProb.X := by
    change x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    rw [Metric.mem_closedBall, dist_zero_right]; simp [x₁, EuclideanSpace.norm_eq]
  have hβ_pos : ∀ t, 1 ≤ t → 0 < β t := fun t ht ↦ lt_min zero_lt_one
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _))
  have hβ_eq : ∀ t, 3 ≤ t → β t = 3 * (t : ℝ) ^ (-(1 : ℝ)) := fun t ht ↦ by
    refine min_eq_right ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one ht_pos]; exact_mod_cast ht
  exact acscpg_tracking_mse_le (P := Measure.dirac ()) witnessProb α β δ (fun _ _ ↦ ())
    hx₁ (fun _ ↦ measurable_const) iIndepFun_unit_const (fun _ ↦ by simp [witnessProb])
    zero_lt_one (by norm_num : (2 : ℝ) < 3) zero_le_one le_rfl zero_lt_one le_rfl zero_le_one
    (fun _ _ ↦ by simp [α]) (t₀ := 3) hβ_eq (fun _ _ ↦ by simp [δ]) hβ_pos
    fun _ _ ↦ min_le_left _ _

end NonVacuity

end TrackingMSE

end PaperLib.Optimization
