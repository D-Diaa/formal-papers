/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Control.TeamControl.WitsenhausenReduction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.MeasureTheory.Selection.LowerSemicontinuousMin
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Backward Blackwell Purification for Sequential Stochastic Teams

This module establishes the static weighted cost and backward stage-by-stage Blackwell
purification machinery for sequential $N$-stage ($N \ge 2$) Gaussian-observation stochastic teams,
building on `PaperLib.Probability.Control.TeamControl.WitsenhausenReduction` and the general
variational measurable-selection results in
`PaperLib.MeasureTheory.Selection.LowerSemicontinuousMin`:

* `PaperLib.ProbabilityTheory.staticCostReal`,
  `PaperLib.ProbabilityTheory.staticCostReal_apply`,
  `PaperLib.ProbabilityTheory.continuous_staticCostReal`,
  `PaperLib.ProbabilityTheory.staticCostReal_nonneg`: static Witsenhausen weighted cost integrand,
  pointwise formula, joint continuity, and nonnegativity.
* `PaperLib.ProbabilityTheory.lintegral_staticCostReal_policyGraph_eq`: equivalence between the
  product static cost of deterministic policy graphs and the dynamic recursive team `lintegral`.
* `PaperLib.ProbabilityTheory.purify_single_stage`,
  `PaperLib.ProbabilityTheory.purify_all_stages`: single-stage and full $N$-stage backward
  Blackwell purification converting randomized behavioral rules into deterministic Borel policies
  without increasing static team cost.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open PaperLib.MeasureTheory.Selection
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Static Weighted Cost and Backward Stage-by-Stage Blackwell Purification -/

/-- Static Witsenhausen weighted cost integrand on the observation-action product space
`Fin N → ℝ × ℝ` (`ω j = (y_j, u_j)`): multiplies the product Gaussian likelihood ratio by `costFn`
evaluated at reconstructed noises `v_i = y_{i+1} - obsDrift i y_0 u_{\le i}`. -/
@[expose] def staticCostReal {N : ℕ} (hN : 2 ≤ N)
    (R : Fin (N - 1) → ℝ)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ)
    (ω : Fin N → ℝ × ℝ) : ℝ :=
  (∏ i : Fin (N - 1),
    gaussianShiftRatio (R i) (ω ⟨i.val + 1, by omega⟩).1
      (obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2))) *
    costFn (ω ⟨0, by omega⟩).1
      (fun i ↦ (ω ⟨i.val + 1, by omega⟩).1 -
        obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2))
      (fun j ↦ (ω j).2)

/-- Pointwise evaluation of `staticCostReal`. -/
theorem staticCostReal_apply {N : ℕ} (hN : 2 ≤ N)
    (R : Fin (N - 1) → ℝ)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ)
    (ω : Fin N → ℝ × ℝ) :
    staticCostReal hN R obsDrift costFn ω =
      (∏ i : Fin (N - 1),
        gaussianShiftRatio (R i) (ω ⟨i.val + 1, by omega⟩).1
          (obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2))) *
        costFn (ω ⟨0, by omega⟩).1
          (fun i ↦ (ω ⟨i.val + 1, by omega⟩).1 -
            obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2))
          (fun j ↦ (ω j).2) :=
  rfl

/-- Continuity of `staticCostReal` on `Fin N → ℝ × ℝ`. -/
theorem continuous_staticCostReal {N : ℕ} (hN : 2 ≤ N)
    (R : Fin (N - 1) → ℝ)
    {obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ}
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ}
    (hCostCont : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin N → ℝ) ↦
      costFn p.1 p.2.1 p.2.2)) :
    Continuous (staticCostReal hN R obsDrift costFn) := by
  unfold staticCostReal
  have hdrift : ∀ i : Fin (N - 1), Continuous (fun ω : Fin N → ℝ × ℝ ↦
      obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2)) := fun i ↦
    (hDriftCont i).comp ((continuous_fst.comp (continuous_apply (⟨0, by omega⟩ : Fin N))).prodMk
      (continuous_pi fun j ↦
        continuous_snd.comp (continuous_apply (⟨j.val, by omega⟩ : Fin N))))
  have hrat : ∀ i : Fin (N - 1), Continuous (fun ω : Fin N → ℝ × ℝ ↦
      gaussianShiftRatio (R i) (ω ⟨i.val + 1, by omega⟩).1
        (obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2))) := fun i ↦
    (continuous_gaussianShiftRatio (R i)).comp
      ((continuous_fst.comp (continuous_apply (⟨i.val + 1, by omega⟩ : Fin N))).prodMk (hdrift i))
  have hprod : Continuous (fun ω : Fin N → ℝ × ℝ ↦
      ∏ i : Fin (N - 1), gaussianShiftRatio (R i) (ω ⟨i.val + 1, by omega⟩).1
        (obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2))) := by
    fun_prop
  refine hprod.mul ?_
  exact hCostCont.comp ((continuous_fst.comp (continuous_apply (⟨0, by omega⟩ : Fin N))).prodMk
    ((continuous_pi fun i ↦
      (continuous_fst.comp
        (continuous_apply (⟨i.val + 1, by omega⟩ : Fin N))).sub (hdrift i)).prodMk
      (continuous_pi fun j ↦ continuous_snd.comp (continuous_apply j))))

/-- Nonnegativity of `staticCostReal` under nonnegative `costFn`. -/
theorem staticCostReal_nonneg {N : ℕ} (hN : 2 ≤ N)
    (R : Fin (N - 1) → ℝ)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    {costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ}
    (hCostNonneg : ∀ x v u, 0 ≤ costFn x v u)
    (ω : Fin N → ℝ × ℝ) :
    0 ≤ staticCostReal hN R obsDrift costFn ω :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ (gaussianShiftRatio_pos (R i) _ _).le)
    (hCostNonneg _ _ _)

/-- Integrating `staticCostReal` against the product of policy-graph pushforwards
`(μ j).map (y ↦ (y, γ j y))` reproduces the dynamic `m2Actions` `lintegral` cost. -/
theorem lintegral_staticCostReal_policyGraph_eq {N : ℕ} (hN : 2 ≤ N)
    (μ : Fin N → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i)
    (hμ_succ : ∀ i : Fin (N - 1), μ ⟨i.val + 1, by omega⟩ = gaussianReal 0 ⟨R i, (hR i).le⟩)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ}
    (hCostCont : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin N → ℝ) ↦
      costFn p.1 p.2.1 p.2.2))
    {γ : Fin N → ℝ → ℝ} (hγ : ∀ j, Measurable (γ j)) :
    ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω)
        ∂Measure.pi (fun j ↦ (μ j).map (fun y ↦ (y, γ j y))) =
      ∫⁻ w, ENNReal.ofReal (costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
        (m2Actions hN obsDrift γ w)) ∂Measure.pi μ := by
  have : ∀ j : Fin N, IsProbabilityMeasure ((μ j).map (fun y ↦ (y, γ j y))) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_id'.prodMk (hγ j)).aemeasurable).mpr
      inferInstance
  have hpi_map : Measure.pi (fun j ↦ (μ j).map (fun y ↦ (y, γ j y))) =
      (Measure.pi μ).map (fun y j ↦ (y j, γ j (y j))) :=
    (Measure.pi_map_pi fun j ↦ (measurable_id'.prodMk (hγ j)).aemeasurable).symm
  have hgraph_meas : Measurable (fun (y : Fin N → ℝ) (j : Fin N) ↦ (y j, γ j (y j))) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j).prodMk ((hγ j).comp (measurable_pi_apply j))
  have hstat_meas : Measurable (fun ω ↦ ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω)) :=
    (continuous_staticCostReal hN R hDriftCont hCostCont).measurable.ennreal_ofReal
  rw [hpi_map, lintegral_map hstat_meas hgraph_meas,
    lintegral_m2Actions_eq_static hN μ hR hμ_succ obsDrift hDriftCont hγ
      (F := fun x v u ↦ ENNReal.ofReal (costFn x v u)) hCostCont.measurable.ennreal_ofReal]
  refine lintegral_congr fun y ↦ ?_
  simp only [staticCostReal_apply]
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (gaussianShiftRatio_pos (R i) _ _).le),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (gaussianShiftRatio_pos (R i) _ _).le]

private theorem lintegral_pi_splitAt_pair {N : ℕ} (k : Fin N)
    (ν : Fin N → Measure (ℝ × ℝ)) [∀ j, SigmaFinite (ν j)]
    {F : (Fin N → ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂Measure.pi ν =
      ∫⁻ p : ℝ × ℝ,
        (∫⁻ rest : {j : Fin N // j ≠ k} → ℝ × ℝ,
          F ((Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (p, rest))
          ∂Measure.pi (fun j : {j : Fin N // j ≠ k} ↦ ν j.1))
        ∂ν k := by
  let e : (Fin N → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ({j : Fin N // j ≠ k} → ℝ × ℝ) :=
    { toEquiv := Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)
      measurable_toFun := (measurable_pi_apply k).prodMk
        (Measurable.of_eval fun j : {j : Fin N // j ≠ k} ↦ measurable_pi_apply j.1)
      measurable_invFun := by
        refine Measurable.of_eval fun j : Fin N ↦ ?_
        by_cases hj : j = k
        · have h1 : (fun q : (ℝ × ℝ) × ({l : Fin N // l ≠ k} → ℝ × ℝ) ↦
              (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm q j) = Prod.fst := by
            funext q
            simp [Equiv.piSplitAt, hj]
          rw [h1]
          exact measurable_fst
        · have h2 : (fun q : (ℝ × ℝ) × ({l : Fin N // l ≠ k} → ℝ × ℝ) ↦
              (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm q j) =
              fun q ↦ q.2 ⟨j, hj⟩ := by
            funext q
            simp [Equiv.piSplitAt, hj]
          rw [h2]
          exact (measurable_pi_apply (⟨j, hj⟩ : {l : Fin N // l ≠ k})).comp measurable_snd }
  have hmp : MeasurePreserving e (Measure.pi ν)
      ((ν k).prod (Measure.pi (fun j : {j : Fin N // j ≠ k} ↦ ν j.1))) := by
    refine MeasurePreserving.symm e.symm ⟨e.symm.measurable, (Measure.pi_eq fun A _ ↦ ?_).symm⟩
    have hpre : e.symm ⁻¹' Set.univ.pi A =
        (A k) ×ˢ Set.univ.pi (fun j : {j : Fin N // j ≠ k} ↦ A j.1) := by
      ext ⟨x, rest⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      refine ⟨fun h ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨hx, hr⟩ j ↦ ?_⟩
      · have hk := h k
        change (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (x, rest) k ∈ A k at hk
        simpa using hk
      · have hj := h j.1
        change (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (x, rest) j.1 ∈ A j.1 at hj
        simpa [j.2] using hj
      · change (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (x, rest) j ∈ A j
        by_cases hjk : j = k
        · subst hjk; simpa using hx
        · simpa [hjk] using hr ⟨j, hjk⟩
    rw [MeasurableEquiv.map_apply, hpre, Measure.prod_prod, Measure.pi_pi]
    have hprod : ∏ j : {j : Fin N // j ≠ k}, ν j.1 (A j.1) =
        ∏ j ∈ Finset.univ.erase k, ν j (A j) :=
      Finset.prod_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ hab ↦ Subtype.ext hab)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hprod, mul_comm, Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)]
  have heq : ∀ ω, F ω = F (e.symm (e ω)) :=
    fun ω ↦ congrArg F (MeasurableEquiv.symm_apply_apply e ω).symm
  rw [lintegral_congr heq,
    hmp.lintegral_comp_emb e.measurableEmbedding (f := fun q ↦ F (e.symm q)),
    lintegral_prod (fun q ↦ F (e.symm q)) (hF.comp e.symm.measurable).aemeasurable]
  rfl

private theorem continuous_piSplitAt_symm_fst {N : ℕ} (k : Fin N)
    (rest : {j : Fin N // j ≠ k} → ℝ × ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (p, rest)) := by
  refine continuous_pi fun j : Fin N ↦ ?_
  by_cases hj : j = k
  · have h1 : (fun p : ℝ × ℝ ↦
        (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (p, rest) j) = id := by
      funext p
      simp [Equiv.piSplitAt, hj]
    rw [h1]
    exact continuous_id
  · have h2 : (fun p : ℝ × ℝ ↦
        (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (p, rest) j) =
        fun _ ↦ rest ⟨j, hj⟩ := by
      funext p
      simp [Equiv.piSplitAt, hj]
    rw [h2]
    exact continuous_const

private theorem measurable_piSplitAt_symm_snd {N : ℕ} (k : Fin N) (p : ℝ × ℝ) :
    Measurable (fun rest : {j : Fin N // j ≠ k} → ℝ × ℝ ↦
      (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (p, rest)) := by
  refine Measurable.of_eval fun j : Fin N ↦ ?_
  by_cases hj : j = k
  · have h1 : (fun rest : {l : Fin N // l ≠ k} → ℝ × ℝ ↦
        (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (p, rest) j) = fun _ ↦ p := by
      funext rest
      simp [Equiv.piSplitAt, hj]
    rw [h1]
    exact measurable_const
  · have h2 : (fun rest : {l : Fin N // l ≠ k} → ℝ × ℝ ↦
        (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ × ℝ)).symm (p, rest) j) =
        fun rest ↦ rest ⟨j, hj⟩ := by
      funext rest
      simp [Equiv.piSplitAt, hj]
    rw [h2]
    exact measurable_pi_apply (⟨j, hj⟩ : {l : Fin N // l ≠ k})

private theorem lintegral_graph_le_of_fst_eq (μ₀ : Measure ℝ)
    (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] (hρ_fst : ρ.fst = μ₀)
    {H : ℝ × ℝ → ℝ≥0∞} (hH_meas : Measurable H)
    {γm : ℝ → ℝ} (hγm_meas : Measurable γm)
    (hγm_min : ∀ ym um : ℝ, H (ym, γm ym) ≤ H (ym, um)) :
    ∫⁻ p : ℝ × ℝ, H p ∂μ₀.map (fun y ↦ (y, γm y)) ≤ ∫⁻ p : ℝ × ℝ, H p ∂ρ := by
  calc
    ∫⁻ p : ℝ × ℝ, H p ∂μ₀.map (fun y ↦ (y, γm y))
      = ∫⁻ ym : ℝ, H (ym, γm ym) ∂μ₀ :=
        lintegral_map hH_meas (measurable_id'.prodMk hγm_meas)
    _ ≤ ∫⁻ ym : ℝ, (∫⁻ um : ℝ, H (ym, um) ∂ρ.condKernel ym) ∂μ₀ := by
        refine lintegral_mono fun ym ↦ ?_
        calc
          H (ym, γm ym) = ∫⁻ _ : ℝ, H (ym, γm ym) ∂ρ.condKernel ym := by simp
          _ ≤ ∫⁻ um : ℝ, H (ym, um) ∂ρ.condKernel ym :=
            lintegral_mono fun um ↦ hγm_min ym um
    _ = ∫⁻ ym : ℝ, (∫⁻ um : ℝ, H (ym, um) ∂ρ.condKernel ym) ∂ρ.fst := by rw [hρ_fst]
    _ = ∫⁻ p : ℝ × ℝ, H p ∂(ρ.fst ⊗ₘ ρ.condKernel) :=
        (Measure.lintegral_compProd hH_meas).symm
    _ = ∫⁻ p : ℝ × ℝ, H p ∂ρ := by rw [ρ.disintegrate ρ.condKernel]

private theorem exists_coercive_terminal_stage {N : ℕ} (hN : 2 ≤ N)
    (R : Fin (N - 1) → ℝ)
    {obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ}
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ}
    {α : ℝ} (hα : 0 < α)
    {fN : ℝ → (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) → ℝ}
    (hfN_cont : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin (N - 1) → ℝ) ↦
      fN p.1 p.2.1 p.2.2))
    (hCoercive : ∀ x v u, α * (∑ i : Fin (N - 1), u ⟨i.val, by omega⟩ ^ 2 +
      (fN x v (fun i ↦ u ⟨i.val, by omega⟩) + u ⟨N - 1, by omega⟩) ^ 2) ≤ costFn x v u)
    {jm : Fin N} (hjm : jm.val = N - 1)
    (νRest : Measure ({j : Fin N // j ≠ jm} → ℝ × ℝ)) [IsProbabilityMeasure νRest]
    (ym : ℝ) (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ um : ℝ, L < |um| →
      B < ∫⁻ rest, ENNReal.ofReal (staticCostReal hN R obsDrift costFn
        ((Equiv.piSplitAt jm (fun _ : Fin N ↦ ℝ × ℝ)).symm ((ym, um), rest))) ∂νRest := by
  let ωOf : ℝ → ({j : Fin N // j ≠ jm} → ℝ × ℝ) → (Fin N → ℝ × ℝ) := fun um rest ↦
    (Equiv.piSplitAt jm (fun _ : Fin N ↦ ℝ × ℝ)).symm ((ym, um), rest)
  have hω0_meas : Measurable (ωOf 0) := measurable_piSplitAt_symm_snd jm (ym, 0)
  have hfst_indep : ∀ um rest (j : Fin N), (ωOf um rest j).1 = (ωOf 0 rest j).1 := by
    intro um rest j
    by_cases hj : j = jm
    · subst hj
      simp [ωOf]
    · simp [ωOf, hj]
  have hsnd_lt : ∀ um rest (j : Fin N), j.val < N - 1 → (ωOf um rest j).2 = (ωOf 0 rest j).2 := by
    intro um rest j hj_lt
    have hj_ne : j ≠ jm := by
      intro heq
      have hv := congrArg Fin.val heq
      omega
    simp [ωOf, hj_ne]
  have hsnd_last : ∀ um rest, (ωOf um rest ⟨N - 1, by omega⟩).2 = um := by
    intro um rest
    have hlast_eq : (⟨N - 1, by omega⟩ : Fin N) = jm := Fin.ext hjm.symm
    rw [hlast_eq]
    simp [ωOf]
  let ψ0 : ({j : Fin N // j ≠ jm} → ℝ × ℝ) → ℝ := fun rest ↦
    ∏ i : Fin (N - 1),
      gaussianShiftRatio (R i) (ωOf 0 rest ⟨i.val + 1, by omega⟩).1
        (obsDrift i (ωOf 0 rest ⟨0, by omega⟩).1 (fun j ↦ (ωOf 0 rest ⟨j.val, by omega⟩).2))
  let b0 : ({j : Fin N // j ≠ jm} → ℝ × ℝ) → ℝ := fun rest ↦
    fN (ωOf 0 rest ⟨0, by omega⟩).1
      (fun i ↦ (ωOf 0 rest ⟨i.val + 1, by omega⟩).1 -
        obsDrift i (ωOf 0 rest ⟨0, by omega⟩).1 (fun j ↦ (ωOf 0 rest ⟨j.val, by omega⟩).2))
      (fun i ↦ (ωOf 0 rest ⟨i.val, by omega⟩).2)
  have hdrift0_meas : ∀ i : Fin (N - 1), Measurable (fun rest ↦
      obsDrift i (ωOf 0 rest ⟨0, by omega⟩).1 (fun j ↦ (ωOf 0 rest ⟨j.val, by omega⟩).2)) :=
    fun i ↦ (hDriftCont i).measurable.comp
      ((measurable_fst.comp
        ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).comp hω0_meas)).prodMk
        (Measurable.of_eval fun j ↦
          measurable_snd.comp ((measurable_pi_apply (⟨j.val, by omega⟩ : Fin N)).comp hω0_meas)))
  have hψ0_meas : Measurable ψ0 :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (continuous_gaussianShiftRatio (R i)).measurable.comp
        ((measurable_fst.comp
          ((measurable_pi_apply (⟨i.val + 1, by omega⟩ : Fin N)).comp hω0_meas)).prodMk
          (hdrift0_meas i))
  have hb0_meas : Measurable b0 := by
    have hx_m : Measurable (fun rest ↦ (ωOf 0 rest ⟨0, by omega⟩).1) :=
      measurable_fst.comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).comp hω0_meas)
    have hv_m : Measurable (fun rest (i : Fin (N - 1)) ↦
        (ωOf 0 rest ⟨i.val + 1, by omega⟩).1 -
          obsDrift i (ωOf 0 rest ⟨0, by omega⟩).1
            (fun j ↦ (ωOf 0 rest ⟨j.val, by omega⟩).2)) :=
      Measurable.of_eval fun i ↦
        (measurable_fst.comp
          ((measurable_pi_apply (⟨i.val + 1, by omega⟩ : Fin N)).comp hω0_meas)).sub
          (hdrift0_meas i)
    have hu_m : Measurable (fun rest (i : Fin (N - 1)) ↦ (ωOf 0 rest ⟨i.val, by omega⟩).2) :=
      Measurable.of_eval fun i ↦
        measurable_snd.comp ((measurable_pi_apply (⟨i.val, by omega⟩ : Fin N)).comp hω0_meas)
    exact hfN_cont.measurable.comp (hx_m.prodMk (hv_m.prodMk hu_m))
  have hpt_lower : ∀ um rest,
      ψ0 rest * (α * (b0 rest + um) ^ 2) ≤ staticCostReal hN R obsDrift costFn (ωOf um rest) := by
    intro um rest
    rw [staticCostReal_apply]
    have hu_sub : ∀ i : Fin (N - 1),
        (fun j : Fin (i.val + 1) ↦ (ωOf um rest ⟨j.val, by omega⟩).2) =
          fun j : Fin (i.val + 1) ↦ (ωOf 0 rest ⟨j.val, by omega⟩).2 := fun i ↦
      funext fun j ↦ hsnd_lt um rest ⟨j.val, by omega⟩ (Nat.lt_of_lt_of_le j.isLt (by omega))
    have hψ_eq : (∏ i : Fin (N - 1),
        gaussianShiftRatio (R i) (ωOf um rest ⟨i.val + 1, by omega⟩).1
          (obsDrift i (ωOf um rest ⟨0, by omega⟩).1
            (fun j ↦ (ωOf um rest ⟨j.val, by omega⟩).2))) = ψ0 rest := by
      dsimp only [ψ0]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hfst_indep um rest, hfst_indep um rest, hu_sub i]
    have hv_eq : (fun i : Fin (N - 1) ↦ (ωOf um rest ⟨i.val + 1, by omega⟩).1 -
        obsDrift i (ωOf um rest ⟨0, by omega⟩).1 (fun j ↦ (ωOf um rest ⟨j.val, by omega⟩).2)) =
        fun i : Fin (N - 1) ↦ (ωOf 0 rest ⟨i.val + 1, by omega⟩).1 -
          obsDrift i (ωOf 0 rest ⟨0, by omega⟩).1
            (fun j ↦ (ωOf 0 rest ⟨j.val, by omega⟩).2) := by
      funext i
      rw [hfst_indep um rest, hfst_indep um rest, hu_sub i]
    have huPrev_eq : (fun i : Fin (N - 1) ↦ (ωOf um rest ⟨i.val, by omega⟩).2) =
        fun i : Fin (N - 1) ↦ (ωOf 0 rest ⟨i.val, by omega⟩).2 :=
      funext fun i ↦ hsnd_lt um rest ⟨i.val, by omega⟩ i.isLt
    rw [hψ_eq]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun i _ ↦ (gaussianShiftRatio_pos (R i) _ _).le)
    have hc := hCoercive (ωOf um rest ⟨0, by omega⟩).1
      (fun i ↦ (ωOf um rest ⟨i.val + 1, by omega⟩).1 -
        obsDrift i (ωOf um rest ⟨0, by omega⟩).1 (fun j ↦ (ωOf um rest ⟨j.val, by omega⟩).2))
      (fun j ↦ (ωOf um rest j).2)
    have hfN_eq : fN (ωOf um rest ⟨0, by omega⟩).1
        (fun i ↦ (ωOf um rest ⟨i.val + 1, by omega⟩).1 -
          obsDrift i (ωOf um rest ⟨0, by omega⟩).1 (fun j ↦ (ωOf um rest ⟨j.val, by omega⟩).2))
        (fun i ↦ (ωOf um rest ⟨i.val, by omega⟩).2) = b0 rest := by
      dsimp only [b0]
      rw [hv_eq, huPrev_eq, hfst_indep um rest ⟨0, by omega⟩]
    rw [hfN_eq, hsnd_last] at hc
    have hsum_nn : 0 ≤ ∑ i : Fin (N - 1), (ωOf um rest ⟨i.val, by omega⟩).2 ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  let E : ℕ → Set ({j : Fin N // j ≠ jm} → ℝ × ℝ) := fun k ↦
    {rest | 1 / ((k : ℝ) + 1) ≤ ψ0 rest ∧ |b0 rest| ≤ (k : ℝ) + 1}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    (measurableSet_le measurable_const hψ0_meas).inter
      (measurableSet_le hb0_meas.norm measurable_const)
  have hE_union : (⋃ k : ℕ, E k) = Set.univ := by
    ext rest
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E, mem_ofPred_eq]
    have hψ_pos : 0 < ψ0 rest := Finset.prod_pos fun i _ ↦ gaussianShiftRatio_pos (R i) _ _
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hψ_pos
    let k₂ : ℕ := ⌈|b0 rest|⌉₊
    let km : ℕ := max k₁ k₂
    refine ⟨km, ?_, ?_⟩
    · have hk1_le : (k₁ : ℝ) + 1 ≤ (km : ℝ) + 1 := by
        have h1 : (k₁ : ℝ) ≤ (km : ℝ) := Nat.cast_le.mpr (Nat.le_max_left k₁ k₂)
        linarith
      exact (one_div_le_one_div_of_le (by positivity) hk1_le).trans hk₁.le
    · have hk2_le : (k₂ : ℝ) ≤ (km : ℝ) := Nat.cast_le.mpr (Nat.le_max_right k₁ k₂)
      exact (Nat.le_ceil |b0 rest|).trans (by linarith)
  have hex_pos : ∃ k₀ : ℕ, νRest (E k₀) ≠ 0 := by
    by_contra hall
    have hall' : ∀ k, νRest (E k) = 0 := fun k ↦ not_ne_iff.mp (fun h ↦ hall ⟨k, h⟩)
    have huniv0 : νRest Set.univ = 0 := by
      rw [← hE_union]
      exact measure_iUnion_null_iff.mpr hall'
    simp at huniv0
  obtain ⟨k₀, hk₀⟩ := hex_pos
  set c₀ : ℝ := (νRest (E k₀)).toReal
  have hc₀_pos : 0 < c₀ :=
    ENNReal.toReal_pos hk₀ ((measure_mono (Set.subset_univ _)).trans_lt (by simp)).ne
  set δ : ℝ := 1 / ((k₀ : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  set M₀ : ℝ := (k₀ : ℝ) + 1
  let R₀ : ℝ := Real.sqrt ((B.toReal + 1) / (δ * α * c₀)) + 1
  have hR₀_pos : 0 < R₀ := by positivity
  refine ⟨M₀ + R₀, by positivity, fun um hum ↦ ?_⟩
  have hR₀_sq : (B.toReal + 1) / (δ * α * c₀) < R₀ ^ 2 := by
    have hnn : 0 ≤ (B.toReal + 1) / (δ * α * c₀) := by positivity
    have hlt : Real.sqrt ((B.toReal + 1) / (δ * α * c₀)) < R₀ := by
      dsimp [R₀]
      linarith
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((B.toReal + 1) / (δ * α * c₀))]) hlt
    rwa [Real.sq_sqrt hnn] at hsq
  have hval_gt : B.toReal < δ * α * R₀ ^ 2 * c₀ := by
    have hprod_pos : 0 < δ * α * c₀ := by positivity
    have hmul := (div_lt_iff₀ hprod_pos).mp hR₀_sq
    linarith
  have hset_le : ∀ rest ∈ E k₀,
      ENNReal.ofReal (δ * α * R₀ ^ 2) ≤
        ENNReal.ofReal (staticCostReal hN R obsDrift costFn (ωOf um rest)) := by
    intro rest hrest
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (hpt_lower um rest)
    have hb_le : |b0 rest| ≤ M₀ := hrest.2
    have hsum_abs : R₀ ≤ |b0 rest + um| := by
      have htri : |um| ≤ |b0 rest + um| + |-b0 rest| := by
        simpa using abs_add_le (b0 rest + um) (-b0 rest)
      rw [abs_neg] at htri
      linarith
    have hsq_le : R₀ ^ 2 ≤ (b0 rest + um) ^ 2 := by
      have h1 : R₀ ^ 2 ≤ |b0 rest + um| ^ 2 := sq_le_sq' (by linarith) hsum_abs
      rwa [sq_abs] at h1
    have hαR : α * R₀ ^ 2 ≤ α * (b0 rest + um) ^ 2 := mul_le_mul_of_nonneg_left hsq_le hα.le
    calc
      δ * α * R₀ ^ 2 = δ * (α * R₀ ^ 2) := by ring
      _ ≤ ψ0 rest * (α * (b0 rest + um) ^ 2) :=
        mul_le_mul hrest.1 hαR (by positivity) (hδ_pos.le.trans hrest.1)
  have hint_lower : ENNReal.ofReal (δ * α * R₀ ^ 2 * c₀) ≤
      ∫⁻ rest, ENNReal.ofReal (staticCostReal hN R obsDrift costFn (ωOf um rest)) ∂νRest := by
    have hc₀_eq : ENNReal.ofReal c₀ = νRest (E k₀) :=
      ENNReal.ofReal_toReal ((measure_mono (Set.subset_univ _)).trans_lt (by simp)).ne
    rw [ENNReal.ofReal_mul (by positivity), hc₀_eq, ← setLIntegral_const (E k₀)]
    exact (setLIntegral_mono' (hE_meas k₀) hset_le).trans
      (setLIntegral_le_lintegral (E k₀) _)
  have hpos_rhs : 0 < δ * α * R₀ ^ 2 * c₀ := by positivity
  have hB_lt : B < ENNReal.ofReal (δ * α * R₀ ^ 2 * c₀) := by
    rw [← ENNReal.ofReal_toReal hB]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hval_gt
  exact hB_lt.trans_le hint_lower

private theorem exists_coercive_nonterminal_stage {N : ℕ} (hN : 2 ≤ N)
    (μ : Fin N → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i)
    (hμ_succ : ∀ i : Fin (N - 1), μ ⟨i.val + 1, by omega⟩ = gaussianReal 0 ⟨R i, (hR i).le⟩)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ}
    (hCostCont : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin N → ℝ) ↦
      costFn p.1 p.2.1 p.2.2))
    {α : ℝ} (hα : 0 < α)
    {fN : ℝ → (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) → ℝ}
    (hCoercive : ∀ x v u, α * (∑ i : Fin (N - 1), u ⟨i.val, by omega⟩ ^ 2 +
      (fN x v (fun i ↦ u ⟨i.val, by omega⟩) + u ⟨N - 1, by omega⟩) ^ 2) ≤ costFn x v u)
    {jm : Fin N} (hjm : jm.val < N - 1)
    (ν : Fin N → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (ν j)]
    {γ : Fin N → ℝ → ℝ} (hγ : ∀ j, Measurable (γ j))
    (hν_after : ∀ j : Fin N, jm.val < j.val → ν j = (μ j).map (fun y ↦ (y, γ j y)))
    (ym : ℝ) (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ um : ℝ, L < |um| →
      B < ∫⁻ rest : {j : Fin N // j ≠ jm} → ℝ × ℝ,
        ENNReal.ofReal (staticCostReal hN R obsDrift costFn
          ((Equiv.piSplitAt jm (fun _ : Fin N ↦ ℝ × ℝ)).symm ((ym, um), rest)))
        ∂Measure.pi (fun j : {j : Fin N // j ≠ jm} ↦ ν j.1) := by
  let pLt : {j : Fin N // j ≠ jm} → Prop := fun j ↦ j.1.val < jm.val
  let JLt := {j : {j : Fin N // j ≠ jm} // pLt j}
  let JGt := {j : {j : Fin N // j ≠ jm} // ¬ pLt j}
  let νLt : Measure (JLt → ℝ × ℝ) := Measure.pi (fun j : JLt ↦ ν j.1.1)
  let μGt : Measure (JGt → ℝ) := Measure.pi (fun j : JGt ↦ μ j.1.1)
  let yLe : (JLt → ℝ × ℝ) → Fin N → ℝ := fun ωLt l ↦
    if hlt : l.val < jm.val then
      (ωLt ⟨⟨l, Fin.ne_of_val_ne (by omega)⟩, hlt⟩).1
    else ym
  let uLt : (JLt → ℝ × ℝ) → Fin N → ℝ := fun ωLt l ↦
    if hlt : l.val < jm.val then
      (ωLt ⟨⟨l, Fin.ne_of_val_ne (by omega)⟩, hlt⟩).2
    else 0
  let yGtExt : (JGt → ℝ) → Fin N → ℝ := fun yGt l ↦
    if h : ¬ l.val < jm.val ∧ l ≠ jm then yGt ⟨⟨l, h.2⟩, h.1⟩ else 0
  let ψUp : (JLt → ℝ × ℝ) → ℝ≥0∞ := fun ωLt ↦
    ∏ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ i.val < jm.val),
      ENNReal.ofReal (gaussianShiftRatio (R i)
        (yLe ωLt ⟨i.val + 1, by omega⟩)
        (obsDrift i (yLe ωLt ⟨0, by omega⟩) (fun j ↦ uLt ωLt ⟨j.val, by omega⟩)))
  have hyLe_meas : ∀ l : Fin N, Measurable (fun ωLt ↦ yLe ωLt l) := by
    intro l
    by_cases hlt : l.val < jm.val
    · have h1 : (fun ωLt : JLt → ℝ × ℝ ↦ yLe ωLt l) =
          fun ωLt ↦ (ωLt ⟨⟨l, Fin.ne_of_val_ne (by omega)⟩, hlt⟩).1 := by
        funext ωLt
        exact dite_eq_left hlt
      rw [h1]
      exact measurable_fst.comp (measurable_pi_apply _)
    · have h2 : (fun ωLt : JLt → ℝ × ℝ ↦ yLe ωLt l) = fun _ ↦ ym := by
        funext ωLt
        exact dite_eq_right hlt
      rw [h2]
      exact measurable_const
  have huLt_meas : ∀ l : Fin N, Measurable (fun ωLt ↦ uLt ωLt l) := by
    intro l
    by_cases hlt : l.val < jm.val
    · have h1 : (fun ωLt : JLt → ℝ × ℝ ↦ uLt ωLt l) =
          fun ωLt ↦ (ωLt ⟨⟨l, Fin.ne_of_val_ne (by omega)⟩, hlt⟩).2 := by
        funext ωLt
        exact dite_eq_left hlt
      rw [h1]
      exact measurable_snd.comp (measurable_pi_apply _)
    · have h2 : (fun ωLt : JLt → ℝ × ℝ ↦ uLt ωLt l) = fun _ ↦ 0 := by
        funext ωLt
        exact dite_eq_right hlt
      rw [h2]
      exact measurable_const
  have hyGtExt_meas : ∀ l : Fin N, Measurable (fun yGt ↦ yGtExt yGt l) := by
    intro l
    by_cases h : ¬ l.val < jm.val ∧ l ≠ jm
    · have h1 : (fun yGt : JGt → ℝ ↦ yGtExt yGt l) = fun yGt ↦ yGt ⟨⟨l, h.2⟩, h.1⟩ := by
        funext yGt
        exact dite_eq_left h
      rw [h1]
      exact measurable_pi_apply _
    · have h2 : (fun yGt : JGt → ℝ ↦ yGtExt yGt l) = fun _ ↦ 0 := by
        funext yGt
        exact dite_eq_right h
      rw [h2]
      exact measurable_const
  have hψUp_meas : Measurable ψUp := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    refine ((continuous_gaussianShiftRatio (R i)).measurable.comp
      ((hyLe_meas ⟨i.val + 1, by omega⟩).prodMk ?_)).ennreal_ofReal
    exact (hDriftCont i).measurable.comp ((hyLe_meas ⟨0, by omega⟩).prodMk
      (Measurable.of_eval fun j ↦ huLt_meas ⟨j.val, by omega⟩))
  let c_ym : ℝ≥0∞ := ∫⁻ ωLt, ψUp ωLt ∂νLt
  have hc_pos : 0 < c_ym := by
    rw [MeasureTheory.lintegral_pos_iff_support hψUp_meas]
    have hsupp : Function.support ψUp = Set.univ := by
      ext ωLt
      simp only [Function.mem_support, Set.mem_univ, iff_true, ψUp]
      have hprod_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ i.val < jm.val),
          ENNReal.ofReal (gaussianShiftRatio (R i)
            (yLe ωLt ⟨i.val + 1, by omega⟩)
            (obsDrift i (yLe ωLt ⟨0, by omega⟩) (fun j ↦ uLt ωLt ⟨j.val, by omega⟩)))) =
          ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ i.val < jm.val),
            gaussianShiftRatio (R i)
              (yLe ωLt ⟨i.val + 1, by omega⟩)
              (obsDrift i (yLe ωLt ⟨0, by omega⟩) (fun j ↦ uLt ωLt ⟨j.val, by omega⟩))) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (gaussianShiftRatio_pos (R i) _ _).le).symm
      rw [hprod_eq]
      exact (ENNReal.ofReal_pos.mpr
        (Finset.prod_pos fun i _ ↦ gaussianShiftRatio_pos (R i) _ _)).ne'
    rw [hsupp]
    simp
  have hmain_bound : ∀ um : ℝ,
      c_ym * ENNReal.ofReal (α * um ^ 2) ≤
        ∫⁻ rest : {j : Fin N // j ≠ jm} → ℝ × ℝ,
          ENNReal.ofReal (staticCostReal hN R obsDrift costFn
            ((Equiv.piSplitAt jm (fun _ : Fin N ↦ ℝ × ℝ)).symm ((ym, um), rest)))
          ∂Measure.pi (fun j : {j : Fin N // j ≠ jm} ↦ ν j.1) := by
    intro um
    let eSub := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : {j : Fin N // j ≠ jm} ↦ ℝ × ℝ) pLt
    have hmpSub := measurePreserving_piEquivPiSubtypeProd
      (fun j : {j : Fin N // j ≠ jm} ↦ ν j.1) pLt
    let G0 : ({j : Fin N // j ≠ jm} → ℝ × ℝ) → ℝ≥0∞ := fun rest ↦
      ENNReal.ofReal (staticCostReal hN R obsDrift costFn
        ((Equiv.piSplitAt jm (fun _ : Fin N ↦ ℝ × ℝ)).symm ((ym, um), rest)))
    have hG0_meas : Measurable G0 :=
      ((continuous_staticCostReal hN R hDriftCont hCostCont).measurable.comp
        (measurable_piSplitAt_symm_snd jm (ym, um))).ennreal_ofReal
    have hsplit_int : ∫⁻ rest, G0 rest ∂Measure.pi (fun j : {j : Fin N // j ≠ jm} ↦ ν j.1) =
        ∫⁻ ωLt : JLt → ℝ × ℝ,
          (∫⁻ ωGt : JGt → ℝ × ℝ, G0 (eSub.symm (ωLt, ωGt))
            ∂Measure.pi (fun j : JGt ↦ ν j.1.1)) ∂νLt := by
      have heq : ∀ rest, G0 rest = G0 (eSub.symm (eSub rest)) :=
        fun rest ↦ congrArg G0 (MeasurableEquiv.symm_apply_apply eSub rest).symm
      rw [lintegral_congr heq,
        hmpSub.lintegral_comp_emb eSub.measurableEmbedding (f := fun q ↦ G0 (eSub.symm q)),
        lintegral_prod (fun q ↦ G0 (eSub.symm q)) (hG0_meas.comp eSub.symm.measurable).aemeasurable]
    rw [hsplit_int]
    have hνGt_eq : (fun j : JGt ↦ ν j.1.1) =
        fun j : JGt ↦ (μ j.1.1).map (fun y ↦ (y, γ j.1.1 y)) := by
      funext j
      have hj_gt : jm.val < j.1.1.val := by
        have hnot : ¬ j.1.1.val < jm.val := j.2
        have hv_ne : j.1.1.val ≠ jm.val := fun h ↦ j.1.2 (Fin.ext h)
        omega
      exact hν_after j.1.1 hj_gt
    have hpiGt : Measure.pi (fun j : JGt ↦ ν j.1.1) =
        μGt.map (fun (yGt : JGt → ℝ) (j : JGt) ↦ (yGt j, γ j.1.1 (yGt j))) := by
      rw [hνGt_eq]
      have : ∀ j : JGt, IsProbabilityMeasure ((μ j.1.1).map (fun y ↦ (y, γ j.1.1 y))) :=
        fun j ↦
          (Measure.isProbabilityMeasure_map_iff (measurable_id'.prodMk (hγ j.1.1)).aemeasurable).mpr
            inferInstance
      exact (Measure.pi_map_pi fun j : JGt ↦ (measurable_id'.prodMk (hγ j.1.1)).aemeasurable).symm
    have hgraphGt_meas : Measurable (fun (yGt : JGt → ℝ) (j : JGt) ↦ (yGt j, γ j.1.1 (yGt j))) :=
      Measurable.of_eval fun j ↦
        (measurable_pi_apply j).prodMk ((hγ j.1.1).comp (measurable_pi_apply j))
    have hinner_ge : ∀ ωLt : JLt → ℝ × ℝ,
        ψUp ωLt * ENNReal.ofReal (α * um ^ 2) ≤
          ∫⁻ ωGt : JGt → ℝ × ℝ, G0 (eSub.symm (ωLt, ωGt))
            ∂Measure.pi (fun j : JGt ↦ ν j.1.1) := by
      intro ωLt
      have hG0_sub_meas : Measurable (fun ωGt : JGt → ℝ × ℝ ↦ G0 (eSub.symm (ωLt, ωGt))) :=
        hG0_meas.comp (eSub.symm.measurable.comp (measurable_const.prodMk measurable_id))
      rw [hpiGt, lintegral_map hG0_sub_meas hgraphGt_meas]
      let driftFix : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ :=
        fun i _ u ↦ obsDrift i (yLe ωLt ⟨0, by omega⟩) u
      have hdriftFix_cont : ∀ i,
          Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ driftFix i p.1 p.2) :=
        fun i ↦ (hDriftCont i).comp (continuous_const.prodMk continuous_snd)
      let uFix : (Fin N → ℝ) → (Fin N → ℝ) := fun y j ↦
        if j.val < jm.val then uLt ωLt j
        else if j.val = jm.val then um
        else γ j (y j)
      have huFix_meas : Measurable uFix := by
        refine Measurable.of_eval fun j : Fin N ↦ ?_
        by_cases hj_lt : j.val < jm.val
        · have h1 : (fun y : Fin N → ℝ ↦ uFix y j) = fun _ ↦ uLt ωLt j := by
            funext y
            exact ite_eq_left hj_lt
          rw [h1]
          exact measurable_const
        · by_cases hj_eq : j.val = jm.val
          · have h2 : (fun y : Fin N → ℝ ↦ uFix y j) = fun _ ↦ um := by
              funext y
              dsimp only [uFix]
              rw [ite_eq_right hj_lt, ite_eq_left hj_eq]
            rw [h2]
            exact measurable_const
          · have h3 : (fun y : Fin N → ℝ ↦ uFix y j) = fun y ↦ γ j (y j) := by
              funext y
              dsimp only [uFix]
              rw [ite_eq_right hj_lt, ite_eq_right hj_eq]
            rw [h3]
            exact (hγ j).comp (measurable_pi_apply j)
      have huFix_causal : ∀ (j : Fin N) (y y' : Fin N → ℝ),
          (∀ l : Fin N, l.val ≤ j.val → y l = y' l) → uFix y j = uFix y' j := by
        intro j y y' hyy'
        dsimp only [uFix]
        split_ifs
        · rfl
        · rfl
        · exact congrArg (γ j) (hyy' j le_rfl)
      have hshear_id := lintegral_shearFrom_eq hN μ hR hμ_succ driftFix hdriftFix_cont
        huFix_meas huFix_causal jm.val
        (F := fun _ ↦ ENNReal.ofReal (α * um ^ 2)) measurable_const
      have hshear_lhs : ∫⁻ _ : Fin N → ℝ, ENNReal.ofReal (α * um ^ 2) ∂Measure.pi μ =
          ENNReal.ofReal (α * um ^ 2) := by simp
      rw [hshear_lhs] at hshear_id
      let pLe : Fin N → Prop := fun j ↦ j.val ≤ jm.val
      let eLe := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) pLe
      have hmpLe := measurePreserving_piEquivPiSubtypeProd μ pLe
      let eGtIdx : {j : Fin N // ¬ pLe j} ≃ JGt :=
        { toFun := fun j ↦ ⟨⟨j.1, by
            intro heq
            exact j.2 (by rw [heq])⟩, fun hlt ↦ j.2 hlt.le⟩
          invFun := fun j ↦ ⟨j.1.1, fun hle ↦ by
            have hnot : ¬ j.1.1.val < jm.val := j.2
            have hv_ne : j.1.1.val ≠ jm.val := fun h ↦ j.1.2 (Fin.ext h)
            omega⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let eGtMeas : ({j : Fin N // ¬ pLe j} → ℝ) ≃ᵐ (JGt → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eGtIdx
      have hmpGtIdx : MeasurePreserving eGtMeas
          (Measure.pi (fun j : {j : Fin N // ¬ pLe j} ↦ μ j.1)) μGt :=
        measurePreserving_piCongrLeft (fun j : JGt ↦ μ j.1.1) eGtIdx
      let uGtAct : (JGt → ℝ) → Fin N → ℝ := fun yGt l ↦
        if l.val < jm.val then uLt ωLt l
        else if l.val = jm.val then um
        else γ l (yGtExt yGt l)
      have huGtAct_meas : ∀ l : Fin N, Measurable (fun yGt ↦ uGtAct yGt l) := by
        intro l
        by_cases hlt : l.val < jm.val
        · have h1 : (fun yGt : JGt → ℝ ↦ uGtAct yGt l) = fun _ ↦ uLt ωLt l := by
            funext yGt
            exact ite_eq_left hlt
          rw [h1]
          exact measurable_const
        · by_cases heq : l.val = jm.val
          · have h2 : (fun yGt : JGt → ℝ ↦ uGtAct yGt l) = fun _ ↦ um := by
              funext yGt
              dsimp only [uGtAct]
              rw [ite_eq_right hlt, ite_eq_left heq]
            rw [h2]
            exact measurable_const
          · have h3 : (fun yGt : JGt → ℝ ↦ uGtAct yGt l) =
                fun yGt ↦ γ l (yGtExt yGt l) := by
              funext yGt
              dsimp only [uGtAct]
              rw [ite_eq_right hlt, ite_eq_right heq]
            rw [h3]
            exact (hγ l).comp (hyGtExt_meas l)
      let IDown : (JGt → ℝ) → ℝ≥0∞ := fun yGt ↦
        (∏ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ jm.val ≤ i.val),
          ENNReal.ofReal (gaussianShiftRatio (R i)
            (yGtExt yGt ⟨i.val + 1, by omega⟩)
            (obsDrift i (yLe ωLt ⟨0, by omega⟩) (fun j ↦ uGtAct yGt ⟨j.val, by omega⟩)))) *
          ENNReal.ofReal (α * um ^ 2)
      have hIDown_meas : Measurable IDown := by
        refine (Finset.measurable_prod _ fun i _ ↦ ?_).mul measurable_const
        refine ((continuous_gaussianShiftRatio (R i)).measurable.comp
          ((hyGtExt_meas ⟨i.val + 1, by omega⟩).prodMk ?_)).ennreal_ofReal
        exact (hDriftCont i).measurable.comp
          (measurable_const.prodMk (Measurable.of_eval fun j ↦ huGtAct_meas ⟨j.val, by omega⟩))
      have hyGtExt_apply : ∀ (y : Fin N → ℝ) (l : Fin N), jm.val < l.val →
          yGtExt (eGtMeas ((eLe y).2)) l = y l := by
        intro y l hgt
        have hcond : ¬ l.val < jm.val ∧ l ≠ jm := by
          refine ⟨by omega, ?_⟩
          intro heq
          have hv := congrArg Fin.val heq
          omega
        dsimp only [yGtExt]
        rw [dite_eq_left hcond]
        let idx : JGt := ⟨⟨l, hcond.2⟩, hcond.1⟩
        change (Equiv.piCongrLeft (fun _ : JGt ↦ ℝ) eGtIdx) ((eLe y).2) idx = y l
        have hidx : idx = eGtIdx (eGtIdx.symm idx) := (eGtIdx.apply_symm_apply idx).symm
        rw [hidx, Equiv.piCongrLeft_apply_apply]
        rfl
      have hIDown_int : ∫⁻ yGt, IDown yGt ∂μGt = ENNReal.ofReal (α * um ^ 2) := by
        have hpull_eq : ∀ y : Fin N → ℝ,
            (∏ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ jm.val ≤ i.val),
              ENNReal.ofReal (gaussianShiftRatio (R i) (y ⟨i.val + 1, by omega⟩)
                (driftFix i (y ⟨0, by omega⟩) (fun j ↦ uFix y ⟨j.val, by omega⟩)))) *
              ENNReal.ofReal (α * um ^ 2) =
            IDown (eGtMeas ((eLe y).2)) := by
          intro y
          dsimp only [IDown, driftFix]
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hi_ge : jm.val ≤ i.val := (Finset.mem_filter.mp hi).2
          have hy_succ : y ⟨i.val + 1, by omega⟩ =
              yGtExt (eGtMeas ((eLe y).2)) ⟨i.val + 1, by omega⟩ :=
            (hyGtExt_apply y ⟨i.val + 1, by omega⟩ (Nat.lt_succ_of_le hi_ge)).symm
          have hu_vec : (fun j : Fin (i.val + 1) ↦ uFix y ⟨j.val, by omega⟩) =
              fun j : Fin (i.val + 1) ↦ uGtAct (eGtMeas ((eLe y).2)) ⟨j.val, by omega⟩ := by
            funext j
            set lj : Fin N := ⟨j.val, by omega⟩
            dsimp only [uFix, uGtAct]
            by_cases hj_lt : lj.val < jm.val
            · rw [ite_eq_left hj_lt, ite_eq_left hj_lt]
            · by_cases hj_eq : lj.val = jm.val
              · rw [ite_eq_right hj_lt, ite_eq_right hj_lt, ite_eq_left hj_eq, ite_eq_left hj_eq]
              · rw [ite_eq_right hj_lt, ite_eq_right hj_lt, ite_eq_right hj_eq, ite_eq_right hj_eq]
                have hj_gt : jm.val < lj.val := by omega
                rw [hyGtExt_apply y lj hj_gt]
          rw [hy_succ, hu_vec]
        symm
        rw [hshear_id, lintegral_congr hpull_eq,
          hmpLe.lintegral_comp_emb eLe.measurableEmbedding
            (f := fun q ↦ IDown (eGtMeas q.2)),
          lintegral_prod (fun q ↦ IDown (eGtMeas q.2))
            (hIDown_meas.comp (eGtMeas.measurable.comp measurable_snd)).aemeasurable]
        simp only [lintegral_const, measure_univ, mul_one]
        exact hmpGtIdx.lintegral_comp_emb eGtMeas.measurableEmbedding (f := IDown)
      have hpt_ge : ∀ yGt : JGt → ℝ,
          ψUp ωLt * IDown yGt ≤
            G0 (eSub.symm (ωLt, fun j : JGt ↦ (yGt j, γ j.1.1 (yGt j)))) := by
        intro yGt
        set ω : Fin N → ℝ × ℝ :=
          (Equiv.piSplitAt jm (fun _ : Fin N ↦ ℝ × ℝ)).symm
            ((ym, um), eSub.symm (ωLt, fun j : JGt ↦ (yGt j, γ j.1.1 (yGt j))))
        change ψUp ωLt * IDown yGt ≤ ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω)
        have hω_lt : ∀ (l : Fin N) (hlt : l.val < jm.val),
            ω l = ωLt ⟨⟨l, Fin.ne_of_val_ne (by omega)⟩, hlt⟩ := by
          intro l hlt
          have hl_ne : l ≠ jm := Fin.ne_of_val_ne (by omega)
          have hp_lt : pLt ⟨l, hl_ne⟩ := hlt
          simp [ω, Equiv.piSplitAt, hl_ne, eSub, hp_lt]
        have hω_jm : ω jm = (ym, um) := by simp [ω, Equiv.piSplitAt]
        have hω_gt : ∀ (l : Fin N), jm.val < l.val →
            ω l = (yGtExt yGt l, γ l (yGtExt yGt l)) := by
          intro l hgt
          have hl_ne : l ≠ jm := Fin.ne_of_val_ne (by omega)
          have hnot_lt : ¬ l.val < jm.val := by omega
          have hp_gt : ¬ pLt ⟨l, hl_ne⟩ := hnot_lt
          have hy_eq : yGtExt yGt l = yGt ⟨⟨l, hl_ne⟩, hnot_lt⟩ :=
            dite_eq_left ⟨hnot_lt, hl_ne⟩
          rw [hy_eq]
          simp [ω, Equiv.piSplitAt, hl_ne, eSub, hp_gt]
        have hyLe_eq : ∀ l : Fin N, l.val ≤ jm.val → (ω l).1 = yLe ωLt l := by
          intro l hl
          by_cases hlt : l.val < jm.val
          · rw [hω_lt l hlt]
            dsimp only [yLe]
            rw [dite_eq_left hlt]
          · have hljm : l = jm := Fin.ext (by omega)
            have hnot_jm : ¬ jm.val < jm.val := lt_irrefl jm.val
            rw [hljm, hω_jm]
            dsimp only [yLe]
            rw [dite_eq_right hnot_jm]
        have hu_eq : ∀ l : Fin N, (ω l).2 = uGtAct yGt l := by
          intro l
          by_cases hlt : l.val < jm.val
          · rw [hω_lt l hlt]
            dsimp only [uGtAct, uLt]
            rw [ite_eq_left hlt, dite_eq_left hlt]
          · by_cases heq : l.val = jm.val
            · have hljm : l = jm := Fin.ext heq
              have hnot_jm : ¬ jm.val < jm.val := lt_irrefl jm.val
              rw [hljm, hω_jm]
              dsimp only [uGtAct]
              rw [ite_eq_right hnot_jm, ite_eq_left rfl]
            · have hgt : jm.val < l.val := by omega
              rw [hω_gt l hgt]
              dsimp only [uGtAct]
              rw [ite_eq_right hlt, ite_eq_right heq]
        rw [staticCostReal_apply,
          ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (gaussianShiftRatio_pos (R i) _ _).le),
          ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (gaussianShiftRatio_pos (R i) _ _).le]
        have hpart : (∏ i : Fin (N - 1),
            ENNReal.ofReal (gaussianShiftRatio (R i) (ω ⟨i.val + 1, by omega⟩).1
              (obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2)))) =
            ψUp ωLt *
              ∏ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ jm.val ≤ i.val),
                ENNReal.ofReal (gaussianShiftRatio (R i)
                  (yGtExt yGt ⟨i.val + 1, by omega⟩)
                  (obsDrift i (yLe ωLt ⟨0, by omega⟩)
                    (fun j ↦ uGtAct yGt ⟨j.val, by omega⟩))) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun i : Fin (N - 1) ↦ i.val < jm.val)]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hi_lt : i.val < jm.val := (Finset.mem_filter.mp hi).2
            have hy1 : (ω ⟨i.val + 1, by omega⟩).1 = yLe ωLt ⟨i.val + 1, by omega⟩ :=
              hyLe_eq ⟨i.val + 1, by omega⟩ (Nat.succ_le_of_lt hi_lt)
            have hy0 : (ω ⟨0, by omega⟩).1 = yLe ωLt ⟨0, by omega⟩ :=
              hyLe_eq ⟨0, by omega⟩ (Nat.zero_le _)
            have hu1 : (fun j : Fin (i.val + 1) ↦ (ω ⟨j.val, by omega⟩).2) =
                fun j : Fin (i.val + 1) ↦ uLt ωLt ⟨j.val, by omega⟩ := by
              funext j
              set lj : Fin N := ⟨j.val, by omega⟩
              rw [hu_eq lj]
              have hj_lt : lj.val < jm.val := by
                dsimp [lj]
                omega
              exact ite_eq_left hj_lt
            rw [hy1, hy0, hu1]
          · have hfilt_eq : Finset.univ.filter (fun i : Fin (N - 1) ↦ ¬ i.val < jm.val) =
                Finset.univ.filter (fun i : Fin (N - 1) ↦ jm.val ≤ i.val) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            rw [hfilt_eq]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hi_ge : jm.val ≤ i.val := (Finset.mem_filter.mp hi).2
            have hy1 : (ω ⟨i.val + 1, by omega⟩).1 = yGtExt yGt ⟨i.val + 1, by omega⟩ := by
              rw [hω_gt ⟨i.val + 1, by omega⟩ (Nat.lt_succ_of_le hi_ge)]
            have hy0 : (ω ⟨0, by omega⟩).1 = yLe ωLt ⟨0, by omega⟩ :=
              hyLe_eq ⟨0, by omega⟩ (Nat.zero_le _)
            have hu1 : (fun j : Fin (i.val + 1) ↦ (ω ⟨j.val, by omega⟩).2) =
                fun j : Fin (i.val + 1) ↦ uGtAct yGt ⟨j.val, by omega⟩ :=
              funext fun j ↦ hu_eq ⟨j.val, by omega⟩
            rw [hy1, hy0, hu1]
        rw [hpart, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        apply ENNReal.ofReal_le_ofReal
        have hc := hCoercive (ω ⟨0, by omega⟩).1
          (fun i ↦ (ω ⟨i.val + 1, by omega⟩).1 -
            obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2))
          (fun j ↦ (ω j).2)
        let im : Fin (N - 1) := ⟨jm.val, hjm⟩
        have him_le : (ω ⟨im.val, by omega⟩).2 ^ 2 ≤
            ∑ i : Fin (N - 1), (ω ⟨i.val, by omega⟩).2 ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin (N - 1) ↦ (ω ⟨i.val, by omega⟩).2 ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ im)
        have him_eq : (ω ⟨im.val, by omega⟩).2 = um := by
          have heq_im : (⟨im.val, by omega⟩ : Fin N) = jm := Fin.ext rfl
          rw [heq_im, hω_jm]
        rw [him_eq] at him_le
        nlinarith [sq_nonneg (fN (ω ⟨0, by omega⟩).1
          (fun i ↦ (ω ⟨i.val + 1, by omega⟩).1 -
            obsDrift i (ω ⟨0, by omega⟩).1 (fun j ↦ (ω ⟨j.val, by omega⟩).2))
          (fun i ↦ (ω ⟨i.val, by omega⟩).2) + (ω ⟨N - 1, by omega⟩).2)]
      calc
        ψUp ωLt * ENNReal.ofReal (α * um ^ 2)
          = ψUp ωLt * ∫⁻ yGt, IDown yGt ∂μGt := by rw [hIDown_int]
        _ = ∫⁻ yGt, ψUp ωLt * IDown yGt ∂μGt := (lintegral_const_mul _ hIDown_meas).symm
        _ ≤ ∫⁻ yGt, G0 (eSub.symm (ωLt, fun j : JGt ↦ (yGt j, γ j.1.1 (yGt j)))) ∂μGt :=
          lintegral_mono hpt_ge
    calc
      c_ym * ENNReal.ofReal (α * um ^ 2)
        = ∫⁻ ωLt, ψUp ωLt * ENNReal.ofReal (α * um ^ 2) ∂νLt :=
          (lintegral_mul_const _ hψUp_meas).symm
      _ ≤ ∫⁻ ωLt : JLt → ℝ × ℝ,
            (∫⁻ ωGt : JGt → ℝ × ℝ, G0 (eSub.symm (ωLt, ωGt))
              ∂Measure.pi (fun j : JGt ↦ ν j.1.1)) ∂νLt :=
          lintegral_mono hinner_ge
  by_cases hc_top : c_ym = ⊤
  · refine ⟨1, zero_le_one, fun um hum ↦ ?_⟩
    have hum_sq : 0 < α * um ^ 2 := by
      have hum_pos : 0 < |um| := lt_trans zero_lt_one hum
      have hum_ne : um ≠ 0 := abs_pos.mp hum_pos
      positivity
    have htop_prod : c_ym * ENNReal.ofReal (α * um ^ 2) = ⊤ := by
      rw [hc_top, ENNReal.top_mul ((ENNReal.ofReal_pos.mpr hum_sq).ne')]
    exact hB.lt_top.trans_le (htop_prod ▸ hmain_bound um)
  · set cReal : ℝ := c_ym.toReal
    have hcReal_pos : 0 < cReal := ENNReal.toReal_pos hc_pos.ne' hc_top
    let L : ℝ := Real.sqrt ((B.toReal + 1) / (cReal * α)) + 1
    refine ⟨L, by positivity, fun um hum ↦ ?_⟩
    have hL_sq : (B.toReal + 1) / (cReal * α) < um ^ 2 := by
      have hnn : 0 ≤ (B.toReal + 1) / (cReal * α) := by positivity
      have hlt : Real.sqrt ((B.toReal + 1) / (cReal * α)) < |um| := by
        dsimp [L] at hum
        linarith
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((B.toReal + 1) / (cReal * α))]) hlt
      rwa [Real.sq_sqrt hnn, sq_abs] at hsq
    have hgt : B.toReal < cReal * (α * um ^ 2) := by
      have hmul := (div_lt_iff₀ (by positivity : 0 < cReal * α)).mp hL_sq
      linarith
    have hpos_rhs : 0 < cReal * (α * um ^ 2) := lt_of_le_of_lt ENNReal.toReal_nonneg hgt
    have hB_lt : B < c_ym * ENNReal.ofReal (α * um ^ 2) := by
      rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_toReal hc_top,
        ← ENNReal.ofReal_mul hcReal_pos.le]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hgt
    exact hB_lt.trans_le (hmain_bound um)

/-- **Single-stage backward Blackwell purification**: if coordinate `jm` of `ν` has first marginal
`μ jm` and every strictly downstream coordinate `j > jm` already has deterministic policy-graph law
`(μ j).map (y ↦ (y, γ j y))`, then there exists a Borel policy `γm : ℝ → ℝ` such that replacing
`ν jm` by `(μ jm).map (y ↦ (y, γm y))` does not increase the expected static weighted cost. -/
theorem purify_single_stage {N : ℕ} (hN : 2 ≤ N)
    (μ : Fin N → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i)
    (hμ_succ : ∀ i : Fin (N - 1), μ ⟨i.val + 1, by omega⟩ = gaussianReal 0 ⟨R i, (hR i).le⟩)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    (costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ)
    (hCostCont : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin N → ℝ) ↦
      costFn p.1 p.2.1 p.2.2))
    (hCostCoercive : ∃ α : ℝ, 0 < α ∧
      ∃ fN : ℝ → (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) → ℝ,
        Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin (N - 1) → ℝ) ↦ fN p.1 p.2.1 p.2.2) ∧
        ∀ x v u, α * (∑ i : Fin (N - 1), u ⟨i.val, by omega⟩ ^ 2 +
          (fN x v (fun i ↦ u ⟨i.val, by omega⟩) + u ⟨N - 1, by omega⟩) ^ 2) ≤ costFn x v u)
    (jm : Fin N)
    (ν : Fin N → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (ν j)]
    (hν_fst : (ν jm).fst = μ jm)
    {γ : Fin N → ℝ → ℝ} (hγ : ∀ j, Measurable (γ j))
    (hν_after : ∀ j : Fin N, jm.val < j.val → ν j = (μ j).map (fun y ↦ (y, γ j y))) :
    ∃ γm : ℝ → ℝ, Measurable γm ∧
      ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω)
        ∂Measure.pi (Function.update ν jm ((μ jm).map (fun y ↦ (y, γm y)))) ≤
        ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω) ∂Measure.pi ν := by
  obtain ⟨α, hα, fN, hfN_cont, hCoer⟩ := hCostCoercive
  let νRest : Measure ({j : Fin N // j ≠ jm} → ℝ × ℝ) :=
    Measure.pi (fun j : {j : Fin N // j ≠ jm} ↦ ν j.1)
  let F : (ℝ × ℝ) → ({j : Fin N // j ≠ jm} → ℝ × ℝ) → ℝ≥0∞ := fun p rest ↦
    ENNReal.ofReal (staticCostReal hN R obsDrift costFn
      ((Equiv.piSplitAt jm (fun _ : Fin N ↦ ℝ × ℝ)).symm (p, rest)))
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ∫⁻ rest, F p rest ∂νRest
  let G : ℝ → ℝ → ℝ≥0∞ := fun ym um ↦ H (ym, um)
  have hstat_cont := continuous_staticCostReal hN R hDriftCont hCostCont
  have hF_meas : ∀ p : ℝ × ℝ, Measurable (F p) := fun p ↦
    (hstat_cont.measurable.comp (measurable_piSplitAt_symm_snd jm p)).ennreal_ofReal
  have hF_cont : ∀ rest, Continuous (fun p : ℝ × ℝ ↦ F p rest) := fun rest ↦
    ENNReal.continuous_ofReal.comp (hstat_cont.comp (continuous_piSplitAt_symm_fst jm rest))
  have hH_lsc : LowerSemicontinuous H :=
    lowerSemicontinuous_lintegral_of_continuous νRest hF_meas hF_cont
  have hG_lsc : LowerSemicontinuous (Function.uncurry G) := hH_lsc
  have hG_min : ∀ ym : ℝ, ∃ um : ℝ, IsMinOn (G ym) Set.univ um := by
    intro ym
    have hGym_lsc : LowerSemicontinuous (G ym) :=
      hH_lsc.comp (continuous_const.prodMk continuous_id : Continuous fun um : ℝ ↦ (ym, um))
    refine exists_isMinOn_univ_of_coercive hGym_lsc fun B hB ↦ ?_
    by_cases hjm_lt : jm.val < N - 1
    · exact exists_coercive_nonterminal_stage hN μ hR hμ_succ obsDrift hDriftCont hCostCont
        hα hCoer hjm_lt ν hγ hν_after ym B hB
    · have hjm_eq : jm.val = N - 1 := by omega
      exact exists_coercive_terminal_stage hN R hDriftCont hα hfN_cont hCoer hjm_eq νRest ym B hB
  obtain ⟨γm, hγm_meas, hγm_min⟩ :=
    exists_measurable_isMinOn_real_of_lowerSemicontinuous hG_lsc hG_min
  refine ⟨γm, hγm_meas, ?_⟩
  let ν' : Fin N → Measure (ℝ × ℝ) := Function.update ν jm ((μ jm).map (fun y ↦ (y, γm y)))
  have : ∀ j : Fin N, IsProbabilityMeasure (ν' j) := fun j ↦ by
    by_cases hj : j = jm
    · rw [hj]
      simp only [ν', Function.update_self]
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_id'.prodMk hγm_meas).aemeasurable).mpr inferInstance
    · simp only [ν', Function.update_of_ne hj]
      infer_instance
  have hstat_meas : Measurable (fun ω ↦ ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω)) :=
    hstat_cont.measurable.ennreal_ofReal
  have hRest_eq : (Measure.pi fun j : {j : Fin N // j ≠ jm} ↦ ν' j.1) = νRest := by
    dsimp [νRest, ν']
    congr 1
    funext j
    exact Function.update_of_ne j.2 _ _
  have hlhs : ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω) ∂Measure.pi ν' =
      ∫⁻ p : ℝ × ℝ, H p ∂(μ jm).map (fun y ↦ (y, γm y)) := by
    rw [lintegral_pi_splitAt_pair jm ν' hstat_meas, hRest_eq]
    have hν'jm : ν' jm = (μ jm).map (fun y ↦ (y, γm y)) := Function.update_self jm _ ν
    rw [hν'jm]
  have hrhs : ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω) ∂Measure.pi ν =
      ∫⁻ p : ℝ × ℝ, H p ∂ν jm :=
    lintegral_pi_splitAt_pair jm ν hstat_meas
  rw [hlhs, hrhs]
  exact lintegral_graph_le_of_fst_eq (μ jm) (ν jm) hν_fst hH_lsc.measurable hγm_meas
    fun ym um ↦ hγm_min ym (Set.mem_univ um)

/-- **Full $N$-stage backward Blackwell purification**: given any coordinate family of probability
measures `Q` on `ℝ × ℝ` with first marginals `(Q j).fst = μ j`, backward induction across stages
`N - 1, …, 0` produces a deterministic Borel policy tuple `γ` whose dynamic `m2Actions` `lintegral`
cost is at most the product static cost of `Q`. -/
theorem purify_all_stages {N : ℕ} (hN : 2 ≤ N)
    (μ : Fin N → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i)
    (hμ_succ : ∀ i : Fin (N - 1), μ ⟨i.val + 1, by omega⟩ = gaussianReal 0 ⟨R i, (hR i).le⟩)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    (costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ)
    (hCostCont : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin N → ℝ) ↦
      costFn p.1 p.2.1 p.2.2))
    (hCostCoercive : ∃ α : ℝ, 0 < α ∧
      ∃ fN : ℝ → (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) → ℝ,
        Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin (N - 1) → ℝ) ↦ fN p.1 p.2.1 p.2.2) ∧
        ∀ x v u, α * (∑ i : Fin (N - 1), u ⟨i.val, by omega⟩ ^ 2 +
          (fN x v (fun i ↦ u ⟨i.val, by omega⟩) + u ⟨N - 1, by omega⟩) ^ 2) ≤ costFn x v u)
    (Q : Fin N → ProbabilityMeasure (ℝ × ℝ))
    (hQ_fst : ∀ j : Fin N, (Q j : Measure (ℝ × ℝ)).fst = μ j) :
    ∃ γ : Fin N → ℝ → ℝ, (∀ j, Measurable (γ j)) ∧
      ∫⁻ w, ENNReal.ofReal (costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
        (m2Actions hN obsDrift γ w)) ∂Measure.pi μ ≤
        ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω)
          ∂Measure.pi (fun j ↦ (Q j : Measure (ℝ × ℝ))) := by
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ (ν : Fin N → Measure (ℝ × ℝ)) (γ : Fin N → ℝ → ℝ),
        (∀ j, IsProbabilityMeasure (ν j)) ∧
        (∀ j, Measurable (γ j)) ∧
        (∀ j : Fin N, j.val < N - k → ν j = (Q j : Measure (ℝ × ℝ))) ∧
        (∀ j : Fin N, N - k ≤ j.val → ν j = (μ j).map (fun y ↦ (y, γ j y))) ∧
        ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω) ∂Measure.pi ν ≤
          ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω)
            ∂Measure.pi (fun j ↦ (Q j : Measure (ℝ × ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j ↦ (Q j : Measure (ℝ × ℝ)), fun _ _ ↦ 0,
        fun j ↦ inferInstance, fun _ ↦ measurable_const,
        fun j _ ↦ rfl, fun j hj ↦ absurd hj (by omega), le_rfl⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨ν, γ, hν_prob, hγ_meas, hν_lt, hν_ge, hν_cost⟩ := ih (by omega)
      have : ∀ j, IsProbabilityMeasure (ν j) := hν_prob
      let jm : Fin N := ⟨N - (k + 1), by omega⟩
      have hjm_val : jm.val = N - (k + 1) := rfl
      have hν_jm_fst : (ν jm).fst = μ jm := by
        rw [hν_lt jm (by omega)]
        exact hQ_fst jm
      have hν_after : ∀ j : Fin N, jm.val < j.val → ν j = (μ j).map (fun y ↦ (y, γ j y)) :=
        fun j hj ↦ hν_ge j (by omega)
      obtain ⟨γm, hγm_meas, hstep_le⟩ :=
        purify_single_stage hN μ hR hμ_succ obsDrift hDriftCont costFn hCostCont hCostCoercive
          jm ν hν_jm_fst hγ_meas hν_after
      let ν' := Function.update ν jm ((μ jm).map (fun y ↦ (y, γm y)))
      let γ' := Function.update γ jm γm
      refine ⟨ν', γ', ?_, ?_, ?_, ?_, hstep_le.trans hν_cost⟩
      · intro j
        by_cases hj : j = jm
        · rw [hj]
          simp only [ν', Function.update_self]
          exact (Measure.isProbabilityMeasure_map_iff
            (measurable_id'.prodMk hγm_meas).aemeasurable).mpr inferInstance
        · simp only [ν', Function.update_of_ne hj]
          exact hν_prob j
      · intro j
        by_cases hj : j = jm
        · rw [hj]
          simpa [γ'] using hγm_meas
        · simpa [γ', hj] using hγ_meas j
      · intro j hj_lt
        have hj_ne : j ≠ jm := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [jm] at hv
          omega
        simp only [ν', Function.update_of_ne hj_ne]
        exact hν_lt j (by omega)
      · intro j hj_ge
        by_cases hj : j = jm
        · rw [hj]
          simp [ν', γ']
        · have hj_gt : N - k ≤ j.val := by
            have hv_ne : j.val ≠ jm.val := fun h ↦ hj (Fin.ext h)
            dsimp [jm] at hv_ne
            omega
          simp only [ν', γ', Function.update_of_ne hj]
          exact hν_ge j hj_gt
  obtain ⟨ν, γ, _, hγ_meas, _, hν_ge, hν_cost⟩ := hind N le_rfl
  refine ⟨γ, hγ_meas, ?_⟩
  have hν_eq : ν = fun j ↦ (μ j).map (fun y ↦ (y, γ j y)) := by
    funext j
    exact hν_ge j (by omega)
  rw [hν_eq, lintegral_staticCostReal_policyGraph_eq hN μ hR hμ_succ obsDrift hDriftCont
    hCostCont hγ_meas] at hν_cost
  exact hν_cost

end PaperLib.ProbabilityTheory
