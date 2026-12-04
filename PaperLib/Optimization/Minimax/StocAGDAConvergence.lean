/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.StocAGDAPotential
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczGrowth
import PaperLib.Optimization.Minimax.InexactDescent
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Unconditional Potential Convergence of Stochastic AGDA

Unconditional convergence and iteration complexity of unconstrained stochastic alternating gradient
descent ascent (Stoc-AGDA) for smooth nonconvex-strongly concave minimax problems satisfying the
primal Polyak-Łojasiewicz condition.

## Main declarations

* `Optimization.stocAGDA_one_step_potential_le`: one-step contraction of the expected Stoc-AGDA
  potential `E[Φ(x_{t+1}, y_{t+1})] ≤ (1 - α τ₂) E[Φ(x_t, y_t)] + (ℓ / 10) τ₂² σ²` for two-timescale
  stepsizes `τ₁ = (μ_y² / (24 ℓ²)) τ₂` with `0 ≤ τ₂ ≤ 1 / ℓ`.
* `Optimization.stocAGDA_diminishing_recurrence_le`: weighted telescoping inequality for the
  `O(1 / t)` diminishing-stepsize potential recurrence.
* `Optimization.stocAGDA_potential_convergence`: global `O((ℓ⁵ / (μ² μ_y⁴ εHat)) (σ² + ℓ ε₀))`
  expected-potential iteration complexity of Stoc-AGDA (Yang, Kiyavash, and He, 2020, Theorem 3.3).
* `Optimization.stocAGDA_potential_convergence_quadratic_witness`: concrete non-degenerate
  quadratic instantiation of `Optimization.stocAGDA_potential_convergence`.
-/

public section

open Filter MeasureTheory Set
open ProbabilityTheory (IndepFun iIndepFun)
open scoped InnerProductSpace ENNReal

namespace Optimization

/-! ### 1. Private Filtration, Independence, and Stochastic Oracle Moment Helpers -/

section FiltrationAndMoments

@[instance_reducible]
private def stocAGDAFilt {ι Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ι → Ω → Ξ) (S : Set ι) :
    MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (ξ i) inferInstance

private lemma stocAGDAFilt_mono {ι Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ι → Ω → Ξ)
    {S₁ S₂ : Set ι} (hS : S₁ ⊆ S₂) : stocAGDAFilt ξ S₁ ≤ stocAGDAFilt ξ S₂ :=
  iSup₂_le fun _ hi ↦ le_biSup (fun j ↦ MeasurableSpace.comap (ξ j) inferInstance) (hS hi)

private lemma stocAGDAFilt_le {ι Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ξ : ι → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (S : Set ι) : stocAGDAFilt ξ S ≤ mΩ :=
  iSup₂_le fun i _ ↦ (hξ i).comap_le

private lemma measurable_stocAGDAFilt_eval {ι Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ι → Ω → Ξ)
    {S : Set ι} {i : ι} (hi : i ∈ S) : Measurable[stocAGDAFilt ξ S] (ξ i) :=
  (comap_measurable (ξ i)).mono
    (le_biSup (fun j ↦ MeasurableSpace.comap (ξ j) inferInstance) hi) le_rfl

private lemma indepFun_of_measurable_stocAGDAFilt {ι Ω Ξ β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace β] {ℙ : Measure Ω} {ξ : ι → Ω → Ξ}
    (hξ_meas : ∀ i, Measurable (ξ i)) (hξ_indep : iIndepFun ξ ℙ) {S : Set ι} {i : ι}
    (hi : i ∉ S) {Z : Ω → β} (hZ : Measurable[stocAGDAFilt ξ S] Z) :
    IndepFun Z (ξ i) ℙ := by
  have hsup := ProbabilityTheory.indep_iSup_of_disjoint (fun j ↦ (hξ_meas j).comap_le)
    hξ_indep.iIndep (Set.disjoint_singleton_right.mpr hi)
  exact (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mpr
    (ProbabilityTheory.indep_of_indep_of_le_left
      (ProbabilityTheory.indep_of_indep_of_le_right hsup
        (le_biSup (fun j ↦ MeasurableSpace.comap (ξ j) inferInstance) (Set.mem_singleton i)))
      hZ.comap_le)

private lemma memLp_two_of_norm_le_affine {Ω E A B : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] [NormedAddCommGroup E] [NormedAddCommGroup A]
    [NormedAddCommGroup B] {X : Ω → E} {fA : Ω → A} {fB : Ω → B} (hX : AEStronglyMeasurable X ℙ)
    (hA : MemLp fA 2 ℙ) (hB : MemLp fB 2 ℙ) {C c₁ c₂ : ℝ}
    (hle : ∀ ω, ‖X ω‖ ≤ C + c₁ * ‖fA ω‖ + c₂ * ‖fB ω‖) : MemLp X 2 ℙ :=
  (eLpNorm_mono_real hX hle).trans_lt
    (((memLp_const C).add (hA.norm.const_smul c₁)).add (hB.norm.const_smul c₂)).eLpNorm_lt_top

private lemma memLp_two_and_integral_norm_sq_le_of_indepFun
    {Ω Ξ β E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {Z : Ω → β} {S : Ω → Ξ} (hZ : Measurable Z)
    (hS : Measurable S) (hZS : IndepFun Z S ℙ) {ψ : β → Ξ → E}
    (hψ : Measurable (fun p : β × Ξ ↦ ψ p.1 p.2)) {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ b : β, MemLp (fun ω ↦ ψ b (S ω)) 2 ℙ ∧ (∫ ω, ‖ψ b (S ω)‖ ^ 2 ∂ℙ) ≤ C) :
    MemLp (fun ω ↦ ψ (Z ω) (S ω)) 2 ℙ ∧ (∫ ω, ‖ψ (Z ω) (S ω)‖ ^ 2 ∂ℙ) ≤ C := by
  have hcomp_m : Measurable (fun ω ↦ ψ (Z ω) (S ω)) := hψ.comp (hZ.prodMk hS)
  let g : β × Ξ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖ψ p.1 p.2‖ ^ 2)
  have hg_m : Measurable g := ENNReal.measurable_ofReal.comp ((hψ.norm).pow_const 2)
  have hinner_le : ∀ b : β, (∫⁻ s, g (b, s) ∂(ℙ.map S)) ≤ ENNReal.ofReal C := fun b ↦ by
    rw [show (∫⁻ s, g (b, s) ∂(ℙ.map S)) = ∫⁻ ω, g (b, S ω) ∂ℙ from
      lintegral_map (hg_m.comp (measurable_const.prodMk measurable_id)) hS]
    have hint_b : Integrable (fun ω ↦ ‖ψ b (S ω)‖ ^ 2) ℙ := (memLp_two_iff_integrable_sq_norm
      (hψ.comp (measurable_const.prodMk hS)).aestronglyMeasurable).1 (hbnd b).1
    change (∫⁻ ω, ENNReal.ofReal (‖ψ b (S ω)‖ ^ 2) ∂ℙ) ≤ ENNReal.ofReal C
    rw [← ofReal_integral_eq_lintegral_ofReal hint_b (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbnd b).2
  have hlint_le : (∫⁻ ω, g (Z ω, S ω) ∂ℙ) ≤ ENNReal.ofReal C := by
    rw [← lintegral_map hg_m (hZ.prodMk hS),
      hZS.map_prod_eq_prod_map_map hZ.aemeasurable hS.aemeasurable,
      lintegral_prod g hg_m.aemeasurable]
    exact (lintegral_mono hinner_le).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hint_sq : Integrable (fun ω ↦ ‖ψ (Z ω) (S ω)‖ ^ 2) ℙ :=
    ⟨((hcomp_m.norm).pow_const 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun ω ↦ ‖‖ψ (Z ω) (S ω)‖ ^ 2‖ₑ) = fun ω ↦ g (Z ω, S ω) by
        ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hcomp_m.aestronglyMeasurable).2 hint_sq, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC,
    ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hlint_le

private lemma integrable_inner_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {U V : Ω → E} (hU_m : Measurable U) (hV_m : Measurable V)
    (hU : MemLp U 2 ℙ) (hV : MemLp V 2 ℙ) : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) ℙ := by
  refine Integrable.mono'
    ((((memLp_two_iff_integrable_sq_norm hU_m.aestronglyMeasurable).1 hU).add
      ((memLp_two_iff_integrable_sq_norm hV_m.aestronglyMeasurable).1 hV)).const_mul (1 / 2))
    (Measurable.inner hU_m hV_m).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hcs := abs_real_inner_le_norm (U ω) (V ω)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖U ω‖ - ‖V ω‖)]

private lemma integral_inner_eq_zero_of_indepFun
    {Ω Ξ β E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {Z : Ω → β} {V : Ω → E} {S : Ω → Ξ}
    (hZ : Measurable Z) (hV : Measurable V) (hS : Measurable S)
    (hZVS : IndepFun (fun ω ↦ (Z ω, V ω)) S ℙ) {ψ : β → Ξ → E}
    (hψ : Measurable (fun p : β × Ξ ↦ ψ p.1 p.2))
    (hMemψ : MemLp (fun ω ↦ ψ (Z ω) (S ω)) 2 ℙ) (hMemV : MemLp V 2 ℙ)
    (hmean : ∀ b : β, MemLp (fun ω ↦ ψ b (S ω)) 2 ℙ ∧ (∫ ω, ψ b (S ω) ∂ℙ) = 0) :
    Integrable (fun ω ↦ ⟪ψ (Z ω) (S ω), V ω⟫_ℝ) ℙ ∧ (∫ ω, ⟪ψ (Z ω) (S ω), V ω⟫_ℝ ∂ℙ) = 0 := by
  have hint_in := integrable_inner_of_memLp_two (hψ.comp (hZ.prodMk hS)) hV hMemψ hMemV
  refine ⟨hint_in, ?_⟩
  let W : Ω → β × E := fun ω ↦ (Z ω, V ω)
  let φ : (β × E) × Ξ → ℝ := fun p ↦ ⟪ψ p.1.1 p.2, p.1.2⟫_ℝ
  have hW : Measurable W := hZ.prodMk hV
  have hφ : Measurable φ := Measurable.inner
    (hψ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (measurable_snd.comp measurable_fst)
  have hmap := hZVS.map_prod_eq_prod_map_map hW.aemeasurable hS.aemeasurable
  have hint_φ : Integrable φ ((ℙ.map W).prod (ℙ.map S)) :=
    hmap ▸ (integrable_map_measure hφ.aestronglyMeasurable (hW.prodMk hS).aemeasurable).2 hint_in
  change ∫ ω, φ (W ω, S ω) ∂ℙ = 0
  rw [← integral_map (hW.prodMk hS).aemeasurable hφ.aestronglyMeasurable, hmap,
    MeasureTheory.integral_prod φ hint_φ]
  have hzero : ∀ w : β × E, (∫ s, ⟪ψ w.1 s, w.2⟫_ℝ ∂(ℙ.map S)) = 0 := fun w ↦ by
    have hm_s : Measurable (fun s ↦ ⟪ψ w.1 s, w.2⟫_ℝ) :=
      Measurable.inner (hψ.comp (measurable_const.prodMk measurable_id)) measurable_const
    rw [integral_map hS.aemeasurable hm_s.aestronglyMeasurable,
      show (fun ω ↦ ⟪ψ w.1 (S ω), w.2⟫_ℝ) = fun ω ↦ ⟪w.2, ψ w.1 (S ω)⟫_ℝ from
        funext fun ω ↦ real_inner_comm w.2 (ψ w.1 (S ω)),
      integral_inner ((hmean w.1).1.integrable one_le_two) w.2, (hmean w.1).2, inner_zero_right]
  dsimp only [φ]; simp_rw [hzero, integral_zero]

private lemma oracle_moments_of_indepFun
    {Ω Ξ E₁ E₂ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E₁]
    [MeasurableSpace E₂] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {Z : Ω → E₁ × E₂} {S : Ω → Ξ}
    (hZ : Measurable Z) (hS : Measurable S) (hZS : IndepFun Z S ℙ)
    {G : E₁ → E₂ → Ξ → E} {g : E₁ → E₂ → E} {σ : ℝ}
    (hG : Measurable (fun p : E₁ × E₂ × Ξ ↦ G p.1 p.2.1 p.2.2))
    (hg : Measurable (fun p : E₁ × E₂ ↦ g p.1 p.2))
    (hMem_g : MemLp (fun ω ↦ g (Z ω).1 (Z ω).2) 2 ℙ)
    (hor : ∀ x y, MemLp (fun ω ↦ G x y (S ω)) 2 ℙ ∧ (∫ ω, G x y (S ω) ∂ℙ) = g x y ∧
      (∫ ω, ‖G x y (S ω) - g x y‖ ^ 2 ∂ℙ) ≤ σ ^ 2) :
    MemLp (fun ω ↦ G (Z ω).1 (Z ω).2 (S ω)) 2 ℙ ∧
      (∫ ω, ‖G (Z ω).1 (Z ω).2 (S ω)‖ ^ 2 ∂ℙ) ≤ (∫ ω, ‖g (Z ω).1 (Z ω).2‖ ^ 2 ∂ℙ) + σ ^ 2 ∧
      ∀ {V : E₁ × E₂ → E}, Measurable V → MemLp (fun ω ↦ V (Z ω)) 2 ℙ →
        Integrable (fun ω ↦ ⟪V (Z ω), G (Z ω).1 (Z ω).2 (S ω)⟫_ℝ) ℙ ∧
        Integrable (fun ω ↦ ⟪V (Z ω), g (Z ω).1 (Z ω).2⟫_ℝ) ℙ ∧
        (∫ ω, ⟪V (Z ω), G (Z ω).1 (Z ω).2 (S ω)⟫_ℝ ∂ℙ) =
          ∫ ω, ⟪V (Z ω), g (Z ω).1 (Z ω).2⟫_ℝ ∂ℙ := by
  let ψ : (E₁ × E₂) → Ξ → E := fun p s ↦ G p.1 p.2 s - g p.1 p.2
  have hψ : Measurable (fun q : (E₁ × E₂) × Ξ ↦ ψ q.1 q.2) :=
    (hG.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).sub (hg.comp measurable_fst)
  have hmean : ∀ p : E₁ × E₂, MemLp (fun ω ↦ ψ p (S ω)) 2 ℙ ∧ (∫ ω, ψ p (S ω) ∂ℙ) = 0 :=
    fun p ↦ ⟨(hor p.1 p.2).1.sub (memLp_const _), by
      rw [integral_sub ((hor p.1 p.2).1.integrable one_le_two) (integrable_const _),
        (hor p.1 p.2).2.1, integral_const, probReal_univ, one_smul, sub_self]⟩
  have ⟨hMem_ψ, hVar⟩ := memLp_two_and_integral_norm_sq_le_of_indepFun hZ hS hZS hψ
    (sq_nonneg σ) fun p ↦ ⟨(hmean p).1, (hor p.1 p.2).2.2⟩
  have hG_eq : (fun ω ↦ G (Z ω).1 (Z ω).2 (S ω)) = fun ω ↦ ψ (Z ω) (S ω) + g (Z ω).1 (Z ω).2 := by
    ext ω; simp only [ψ, sub_add_cancel]
  have hMem_G : MemLp (fun ω ↦ G (Z ω).1 (Z ω).2 (S ω)) 2 ℙ := hG_eq ▸ hMem_ψ.add hMem_g
  have hG_m : Measurable (fun ω ↦ G (Z ω).1 (Z ω).2 (S ω)) :=
    hG.comp ((measurable_fst.comp hZ).prodMk ((measurable_snd.comp hZ).prodMk hS))
  have hg_m : Measurable (fun ω ↦ g (Z ω).1 (Z ω).2) := hg.comp hZ
  have hinner : ∀ {V : E₁ × E₂ → E}, Measurable V → MemLp (fun ω ↦ V (Z ω)) 2 ℙ →
      Integrable (fun ω ↦ ⟪V (Z ω), G (Z ω).1 (Z ω).2 (S ω)⟫_ℝ) ℙ ∧
      Integrable (fun ω ↦ ⟪V (Z ω), g (Z ω).1 (Z ω).2⟫_ℝ) ℙ ∧
      (∫ ω, ⟪V (Z ω), G (Z ω).1 (Z ω).2 (S ω)⟫_ℝ ∂ℙ) =
        ∫ ω, ⟪V (Z ω), g (Z ω).1 (Z ω).2⟫_ℝ ∂ℙ := fun {V} hV hMemV ↦ by
    have hVZ_m : Measurable (fun ω ↦ V (Z ω)) := hV.comp hZ
    have ⟨hint_ψ, hzero⟩ := integral_inner_eq_zero_of_indepFun hZ hVZ_m hS
      (hZS.comp (measurable_id.prodMk hV) measurable_id) hψ hMem_ψ hMemV hmean
    have hint_g := integrable_inner_of_memLp_two hVZ_m hg_m hMemV hMem_g
    refine ⟨integrable_inner_of_memLp_two hVZ_m hG_m hMemV hMem_G, hint_g, ?_⟩
    have hsplit : (fun ω ↦ ⟪V (Z ω), G (Z ω).1 (Z ω).2 (S ω)⟫_ℝ) =
        fun ω ↦ ⟪ψ (Z ω) (S ω), V (Z ω)⟫_ℝ + ⟪V (Z ω), g (Z ω).1 (Z ω).2⟫_ℝ := by
      ext ω
      rw [show G (Z ω).1 (Z ω).2 (S ω) = ψ (Z ω) (S ω) + g (Z ω).1 (Z ω).2 from
        (sub_add_cancel _ _).symm, inner_add_right, real_inner_comm (V (Z ω))]
    rw [hsplit, integral_add hint_ψ hint_g, hzero, zero_add]
  have hsq : (∫ ω, ‖G (Z ω).1 (Z ω).2 (S ω)‖ ^ 2 ∂ℙ) ≤
      (∫ ω, ‖g (Z ω).1 (Z ω).2‖ ^ 2 ∂ℙ) + σ ^ 2 := by
    have hψ_m : Measurable (fun ω ↦ ψ (Z ω) (S ω)) := hψ.comp (hZ.prodMk hS)
    have hint_ψsq := (memLp_two_iff_integrable_sq_norm hψ_m.aestronglyMeasurable).1 hMem_ψ
    have hint_gsq := (memLp_two_iff_integrable_sq_norm hg_m.aestronglyMeasurable).1 hMem_g
    have ⟨hint_cross, hzero_cross⟩ := integral_inner_eq_zero_of_indepFun hZ hg_m hS
      (hZS.comp (measurable_id.prodMk hg) measurable_id) hψ hMem_ψ hMem_g hmean
    have hexp : (fun ω ↦ ‖G (Z ω).1 (Z ω).2 (S ω)‖ ^ 2) = fun ω ↦
        (‖ψ (Z ω) (S ω)‖ ^ 2 + ‖g (Z ω).1 (Z ω).2‖ ^ 2) +
          2 * ⟪ψ (Z ω) (S ω), g (Z ω).1 (Z ω).2⟫_ℝ := by
      ext ω
      rw [show G (Z ω).1 (Z ω).2 (S ω) = ψ (Z ω) (S ω) + g (Z ω).1 (Z ω).2 from
        (sub_add_cancel _ _).symm, norm_add_sq_real]; ring
    have hsum_int : Integrable (fun ω ↦ ‖ψ (Z ω) (S ω)‖ ^ 2 + ‖g (Z ω).1 (Z ω).2‖ ^ 2) ℙ :=
      hint_ψsq.add hint_gsq
    rw [hexp, integral_add hsum_int (hint_cross.const_mul 2),
      integral_add hint_ψsq hint_gsq, integral_const_mul, hzero_cross]; linarith
  exact ⟨hMem_G, hsq, fun hV hMemV ↦ hinner hV hMemV⟩

end FiltrationAndMoments

/-! ### 2. Smoothness, Continuity, Parameter Relations, and Gap Integrability -/

section RegularityAndParams

private lemma norm_fst_le_lp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (z : WithLp 2 (E₁ × E₂)) : ‖z.fst‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by linarith [WithLp.prod_norm_sq_eq_of_L2 z, sq_nonneg ‖z.snd‖]) (norm_nonneg z)

private lemma norm_snd_le_lp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (z : WithLp 2 (E₁ × E₂)) : ‖z.snd‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by linarith [WithLp.prod_norm_sq_eq_of_L2 z, sq_nonneg ‖z.fst‖]) (norm_nonneg z)

private lemma norm_lp_le_add {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (z : WithLp 2 (E₁ × E₂)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [norm_nonneg z.fst, norm_nonneg z.snd])

private lemma norm_lp_same_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (x : E₁) (y₁ y₂ : E₂) : ‖WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂)‖ = ‖y₁ - y₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂)‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma norm_lp_same_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (x₁ x₂ : E₁) (y : E₂) : ‖WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)‖ = ‖x₁ - x₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma eq_zero_of_innerSL_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : innerSL ℝ v = 0) : v = 0 := by
  have h0 : (innerSL ℝ v) v = 0 := by rw [hv]; rfl
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0

private lemma continuous_of_lip {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {h : E → F} {L : ℝ} (hL : 0 < L) (hlip : ∀ a b, ‖h a - h b‖ ≤ L * ‖a - b‖) : Continuous h := by
  rw [Metric.continuous_iff]; intro a ε hε
  refine ⟨ε / L, by positivity, fun a' hlt ↦ ?_⟩
  rw [dist_eq_norm] at hlt ⊢
  calc ‖h a' - h a‖ ≤ L * ‖a' - a‖ := hlip a' a
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hlt hL
    _ = ε := by field_simp [hL.ne']

private lemma continuous_of_lip_prod {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedAddCommGroup F] {h : E₁ → E₂ → F} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ a₁ a₂ b₁ b₂, ‖h a₁ b₁ - h a₂ b₂‖ ≤ L * (‖a₁ - a₂‖ + ‖b₁ - b₂‖)) :
    Continuous (fun p : E₁ × E₂ ↦ h p.1 p.2) := by
  rw [Metric.continuous_iff]; intro ⟨a, b⟩ ε hε
  refine ⟨ε / (2 * L), by positivity, fun ⟨a', b'⟩ hlt ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hlt; rw [dist_eq_norm]
  calc ‖h a' b' - h a b‖ ≤ L * (‖a' - a‖ + ‖b' - b‖) := hlip a' a b' b
    _ < L * (ε / (2 * L) + ε / (2 * L)) := mul_lt_mul_of_pos_left (add_lt_add hlt.1 hlt.2) hL
    _ = ε := by field_simp [hL.ne']; ring

private lemma lip_gx_of_saddle {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
      saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
      ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖) (x₁ x₂ : E₁) (y₁ y₂ : E₂) :
    ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ ℓ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hfst := norm_fst_le_lp (saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
    saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂)))
  simp only [WithLp.sub_fst, saddleGradOp_fst] at hfst
  exact hfst.trans ((hlip x₁ x₂ y₁ y₂).trans (mul_le_mul_of_nonneg_left (norm_lp_le_add _) hℓ))

private lemma lip_gy_of_saddle {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
      saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
      ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖) (x₁ x₂ : E₁) (y₁ y₂ : E₂) :
    ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ ℓ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hsnd := norm_snd_le_lp (saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
    saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂)))
  simp only [WithLp.sub_snd, saddleGradOp_snd, neg_sub_neg, norm_sub_rev] at hsnd
  exact hsnd.trans ((hlip x₁ x₂ y₁ y₂).trans (mul_le_mul_of_nonneg_left (norm_lp_le_add _) hℓ))

private lemma hasLipschitzGrad_x_of_saddle {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
      saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
      ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖) (y : E₂) :
    TauCeti.HasLipschitzGrad ℓ (fun x ↦ f x y) (fun x ↦ gx x y) := by
  refine ⟨hℓ, fun x ↦ hdx x y, fun x₁ x₂ ↦ ?_⟩
  have hfst := norm_fst_le_lp (saddleGradOp gx gy (WithLp.toLp 2 (x₁, y)) -
    saddleGradOp gx gy (WithLp.toLp 2 (x₂, y)))
  simp only [WithLp.sub_fst, saddleGradOp_fst] at hfst
  have hl := hlip x₁ x₂ y y; rw [norm_lp_same_snd] at hl; exact hfst.trans hl

private lemma hasLipschitzGrad_y_of_saddle {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hdy : ∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
      saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
      ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖) (x : E₁) :
    TauCeti.HasLipschitzGrad ℓ (f x) (gy x) := by
  refine ⟨hℓ, fun y ↦ hdy x y, fun y₁ y₂ ↦ ?_⟩
  have hsnd := norm_snd_le_lp (saddleGradOp gx gy (WithLp.toLp 2 (x, y₁)) -
    saddleGradOp gx gy (WithLp.toLp 2 (x, y₂)))
  simp only [WithLp.sub_snd, saddleGradOp_snd, neg_sub_neg, norm_sub_rev] at hsnd
  have hl := hlip x x y₁ y₂; rw [norm_lp_same_fst] at hl; exact hsnd.trans hl

private lemma abs_sub_le_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {gh : E → E} {L : ℝ}
    (hsm : TauCeti.HasLipschitzGrad L h gh) (a b : E) :
    |h b - h a| ≤ ‖gh a‖ * ‖b - a‖ + (L / 2) * ‖b - a‖ ^ 2 := by
  have h1 := inexact_descent_step_le hsm 1 a (a - b)
  have h2 := inexact_descent_step_le hsm.neg 1 a (a - b)
  simp only [one_smul, sub_sub_cancel, one_mul, one_pow, mul_one, Pi.neg_apply,
    inner_neg_left] at h1 h2
  have hcs := abs_real_inner_le_norm (gh a) (a - b)
  rw [norm_sub_rev a b] at h1 h2 hcs; rw [abs_le]
  exact ⟨by linarith [(abs_le.1 hcs).2], by linarith [(abs_le.1 hcs).1]⟩

private lemma continuous_saddle_obj {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
      saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
      ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖) :
    Continuous (fun p : E₁ × E₂ ↦ f p.1 p.2) := by
  have hsm_x := hasLipschitzGrad_x_of_saddle hℓ hdx hlip
  have hsm_y := hasLipschitzGrad_y_of_saddle hℓ hdy hlip
  rw [continuous_iff_continuousAt]; intro ⟨x₀, y₀⟩
  let B : E₁ × E₂ → ℝ := fun p ↦
    (‖gx x₀ y₀‖ + ℓ * ‖p.2 - y₀‖) * ‖p.1 - x₀‖ + (ℓ / 2) * ‖p.1 - x₀‖ ^ 2 +
      ‖gy x₀ y₀‖ * ‖p.2 - y₀‖ + (ℓ / 2) * ‖p.2 - y₀‖ ^ 2
  have hbd : ∀ p : E₁ × E₂, |f p.1 p.2 - f x₀ y₀| ≤ B p := fun ⟨x, y⟩ ↦ by
    have habs_x := abs_sub_le_of_hasLipschitzGrad (hsm_x y) x₀ x
    have habs_y := abs_sub_le_of_hasLipschitzGrad (hsm_y x₀) y₀ y
    have hgx_bd : ‖gx x₀ y‖ ≤ ‖gx x₀ y₀‖ + ℓ * ‖y - y₀‖ := by
      have hl := lip_gx_of_saddle hℓ hlip x₀ x₀ y y₀
      simp only [sub_self, norm_zero, zero_add] at hl
      linarith [norm_sub_norm_le (gx x₀ y) (gx x₀ y₀)]
    have htri : |f x y - f x₀ y₀| ≤ |f x y - f x₀ y| + |f x₀ y - f x₀ y₀| := by
      rw [show f x y - f x₀ y₀ = (f x y - f x₀ y) + (f x₀ y - f x₀ y₀) by ring]
      exact abs_add_le _ _
    have hmul := mul_le_mul_of_nonneg_right hgx_bd (norm_nonneg (x - x₀))
    dsimp only [B]; linarith
  have htend : Tendsto B (nhds (x₀, y₀)) (nhds 0) := by
    have hcont : Continuous B := by dsimp only [B]; fun_prop
    have h0 : B (x₀, y₀) = 0 := by simp [B]
    rw [← h0]; exact hcont.continuousAt.tendsto
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 htend) ε hε] with p hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp only [B]; positivity)] at hp
  rw [Real.dist_eq]
  exact (hbd p).trans_lt hp

private lemma mu_y_le_ell_of_nontrivial {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [Nontrivial E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ℓ μ_y : ℝ}
    (hℓ : 0 ≤ ℓ) (hμy : 0 < μ_y)
    (hdy : ∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ y₁ y₂,
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖)
    (hconc : ∀ x, StrongConcaveOn univ μ_y (f x)) :
    μ_y ≤ ℓ := by
  have hcont : ContinuousOn (f 0) univ := fun y _ ↦ (hdy 0 y).continuousAt.continuousWithinAt
  let yHat : E₂ := strongConcaveArgmax univ f 0
  have hmax : IsMaxOn (f 0) univ yHat :=
    isMaxOn_strongConcaveArgmax univ_nonempty isClosed_univ hcont (hconc 0) hμy
  have hloc : IsLocalMax (f 0) yHat := Eventually.of_forall fun y' ↦ hmax (mem_univ y')
  have hgy0 : gy 0 yHat = 0 := eq_zero_of_innerSL_zero (hloc.hasFDerivAt_eq_zero (hdy 0 yHat))
  have hpl_neg : TauCeti.IsPolyakLojasiewicz μ_y (-f 0 yHat) (-f 0) (-gy 0) :=
    isPolyakLojasiewicz_neg_of_strongConcaveOn (hconc 0) hμy (hdy 0) hgy0
  have hsm_neg : TauCeti.HasLipschitzGrad ℓ (-f 0) (-gy 0) :=
    (hasLipschitzGrad_y_of_saddle hℓ hdy hlip 0).neg
  obtain ⟨y₁, hy₁⟩ := exists_ne yHat
  have hne : (-f 0) y₁ ≠ -f 0 yHat := by
    have hq := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn (hconc 0) hmax
      (mem_univ yHat) (mem_univ y₁)
    have hpos : 0 < (μ_y / 2) * ‖y₁ - yHat‖ ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hy₁)))
    simp only [Pi.neg_apply]; linarith
  exact le_of_isPolyakLojasiewicz_of_ne hsm_neg hpl_neg rfl ⟨y₁, hne⟩

private lemma regularity_bundle_of_memLp
    {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ℓ μ_y μ : ℝ}
    {xStar : E₁} {x : Ω → E₁} {y : Ω → E₂}
    (hℓ : 0 < ℓ) (hμy : 0 < μ_y)
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hlip : ∀ x₁ x₂ y₁ y₂,
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖)
    (hconc : ∀ x', StrongConcaveOn univ μ_y (f x'))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (sSup ((f xStar) '' univ))
      (fun x' ↦ sSup ((f x') '' univ)) (fun x' ↦ gx x' (strongConcaveArgmax univ f x')))
    (hx_m : Measurable x) (hy_m : Measurable y) (hx : MemLp x 2 ℙ) (hy : MemLp y 2 ℙ) :
    MemLp (fun ω ↦ gx (x ω) (y ω)) 2 ℙ ∧
      MemLp (fun ω ↦ gy (x ω) (y ω)) 2 ℙ ∧
      MemLp (fun ω ↦ gx (x ω) (strongConcaveArgmax univ f (x ω))) 2 ℙ ∧
      Integrable (fun ω ↦ sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ)) ℙ ∧
      Integrable (fun ω ↦ sSup ((f (x ω)) '' univ) - f (x ω) (y ω)) ℙ ∧
      Integrable (fun ω ↦ stocAGDAPotential univ f xStar (x ω) (y ω)) ℙ := by
  let L_P : ℝ := ℓ + ℓ ^ 2 / μ_y
  have hcont_f := continuous_saddle_obj hℓ.le hdx hdy hlip
  have hsm_P : TauCeti.HasLipschitzGrad L_P (fun x' ↦ sSup ((f x') '' univ))
      (fun x' ↦ gx x' (strongConcaveArgmax univ f x')) :=
    hasLipschitzGrad_sSup_of_strongConcaveOn univ_nonempty isClosed_univ hμy hℓ.le hconc hdx
      (fun x' y' _ ↦ hdy x' y') (fun x₁ x₂ y₁ _ y₂ _ ↦ hlip x₁ x₂ y₁ y₂)
  have hcont_gx := continuous_of_lip_prod hℓ (lip_gx_of_saddle hℓ.le hlip)
  have hcont_gy := continuous_of_lip_prod hℓ (lip_gy_of_saddle hℓ.le hlip)
  have hcont_gP := continuous_of_lip (by positivity : 0 < L_P) hsm_P.lipschitz
  have hcont_P : Continuous (fun x' ↦ sSup ((f x') '' univ)) :=
    continuous_iff_continuousAt.2 fun x' ↦ (hsm_P.hasFDerivAt x').continuousAt
  have hMem_gx : MemLp (fun ω ↦ gx (x ω) (y ω)) 2 ℙ :=
    memLp_two_of_norm_le_affine (hcont_gx.measurable.comp (hx_m.prodMk hy_m)).aestronglyMeasurable
      hx hy (C := ‖gx 0 0‖) (c₁ := ℓ) (c₂ := ℓ) fun ω ↦ by
        have hl := lip_gx_of_saddle hℓ.le hlip (x ω) 0 (y ω) 0
        simp only [sub_zero] at hl; linarith [norm_sub_norm_le (gx (x ω) (y ω)) (gx 0 0)]
  have hMem_gy : MemLp (fun ω ↦ gy (x ω) (y ω)) 2 ℙ :=
    memLp_two_of_norm_le_affine (hcont_gy.measurable.comp (hx_m.prodMk hy_m)).aestronglyMeasurable
      hx hy (C := ‖gy 0 0‖) (c₁ := ℓ) (c₂ := ℓ) fun ω ↦ by
        have hl := lip_gy_of_saddle hℓ.le hlip (x ω) 0 (y ω) 0
        simp only [sub_zero] at hl; linarith [norm_sub_norm_le (gy (x ω) (y ω)) (gy 0 0)]
  have hMem_gP : MemLp (fun ω ↦ gx (x ω) (strongConcaveArgmax univ f (x ω))) 2 ℙ :=
    memLp_two_of_norm_le_affine (hcont_gP.measurable.comp hx_m).aestronglyMeasurable
      hx hy (C := ‖gx 0 (strongConcaveArgmax univ f 0)‖) (c₁ := L_P) (c₂ := 0) fun ω ↦ by
        have hl := hsm_P.lipschitz (x ω) 0
        simp only [sub_zero, zero_mul, add_zero] at hl ⊢
        linarith [norm_sub_norm_le (gx (x ω) (strongConcaveArgmax univ f (x ω)))
          (gx 0 (strongConcaveArgmax univ f 0))]
  have hint_P : Integrable (fun ω ↦ sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ)) ℙ := by
    have hgP_star : gx xStar (strongConcaveArgmax univ f xStar) = 0 :=
      (grad_eq_zero_iff_eq_of_isPolyakLojasiewicz hsm_P hpl xStar).2 rfl
    refine (((hx.sub (memLp_const xStar)).norm.integrable_sq).const_mul (L_P / 2)).mono'
      ((hcont_P.measurable.comp hx_m).sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hdesc := inexact_descent_step_le hsm_P 1 xStar (xStar - x ω)
    simp only [one_smul, sub_sub_cancel, one_mul, one_pow, mul_one, hgP_star, inner_zero_left,
      sub_zero, norm_sub_rev xStar (x ω)] at hdesc
    rw [Real.norm_of_nonneg (hpl.sub_nonneg (x ω))]; dsimp only [Pi.sub_apply]; linarith
  have hint_D : Integrable (fun ω ↦ sSup ((f (x ω)) '' univ) - f (x ω) (y ω)) ℙ := by
    have hyHat_lip : ∀ x₁ x₂, ‖strongConcaveArgmax univ f x₁ - strongConcaveArgmax univ f x₂‖ ≤
        (ℓ / μ_y) * ‖x₁ - x₂‖ := fun x₁ x₂ ↦
      norm_strongConcaveArgmax_sub_le univ_nonempty isClosed_univ hμy (hconc x₁) (hconc x₂)
        (fun y' _ ↦ (hdy x₁ y').continuousAt.continuousWithinAt)
        (fun y' _ ↦ (hdy x₂ y').continuousAt.continuousWithinAt)
        (fun y' _ ↦ hdy x₁ y') (fun y' _ ↦ hdy x₂ y') fun y' _ ↦ by
          simpa [sub_self] using lip_gy_of_saddle hℓ.le hlip x₁ x₂ y' y'
    have hcont_yHat := continuous_of_lip (by positivity : 0 < ℓ / μ_y) hyHat_lip
    have hMem_yHat : MemLp (fun ω ↦ strongConcaveArgmax univ f (x ω)) 2 ℙ :=
      memLp_two_of_norm_le_affine (hcont_yHat.measurable.comp hx_m).aestronglyMeasurable
        hx hy (C := ‖strongConcaveArgmax univ f 0‖) (c₁ := ℓ / μ_y) (c₂ := 0) fun ω ↦ by
          have hl := hyHat_lip (x ω) 0
          simp only [sub_zero, zero_mul, add_zero] at hl ⊢
          linarith [norm_sub_norm_le (strongConcaveArgmax univ f (x ω))
            (strongConcaveArgmax univ f 0)]
    refine (((hy.sub hMem_yHat).norm.integrable_sq).const_mul (ℓ / 2)).mono'
      ((hcont_P.measurable.comp hx_m).sub
        (hcont_f.measurable.comp (hx_m.prodMk hy_m))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hc : ContinuousOn (f (x ω)) univ :=
      fun y' _ ↦ (hdy (x ω) y').continuousAt.continuousWithinAt
    set yH := strongConcaveArgmax univ f (x ω)
    have hmax := isMaxOn_strongConcaveArgmax univ_nonempty isClosed_univ hc (hconc (x ω)) hμy
    have hP_eq : sSup ((f (x ω)) '' univ) = f (x ω) yH :=
      sSup_eq_apply_strongConcaveArgmax univ_nonempty isClosed_univ hc (hconc (x ω)) hμy
    have hloc : IsLocalMax (f (x ω)) yH := Eventually.of_forall fun y' ↦ hmax (mem_univ y')
    have hgy_yH : gy (x ω) yH = 0 := eq_zero_of_innerSL_zero (hloc.hasFDerivAt_eq_zero (hdy _ yH))
    have hdesc := inexact_descent_step_le (hasLipschitzGrad_y_of_saddle hℓ.le hdy hlip (x ω)).neg
      1 yH (yH - y ω)
    simp only [one_smul, sub_sub_cancel, one_mul, one_pow, mul_one, Pi.neg_apply, hgy_yH, neg_zero,
      inner_zero_left, sub_zero, norm_sub_rev yH (y ω)] at hdesc
    rw [hP_eq, Real.norm_of_nonneg (sub_nonneg.2 (hmax (mem_univ (y ω))))]
    dsimp only [Pi.sub_apply]; linarith
  have hint_pot : Integrable (fun ω ↦ stocAGDAPotential univ f xStar (x ω) (y ω)) ℙ := by
    simp only [stocAGDAPotential_apply]
    exact hint_P.add (hint_D.const_mul (1 / 10 : ℝ))
  exact ⟨hMem_gx, hMem_gy, hMem_gP, hint_P, hint_D, hint_pot⟩

end RegularityAndParams

/-! ### 3. One-Step Potential Contraction -/

section OneStepDescent

private lemma coeff_G_nonpos {c τ₁ ℓ L_P : ℝ} (hc_nn : 0 ≤ c) (hc_le : c ≤ 1 / 10)
    (hτ₁_nn : 0 ≤ τ₁) (hℓ_nn : 0 ≤ ℓ) (hℓτ₁ : ℓ * τ₁ ≤ 1 / 24) (hLPτ₁ : L_P * τ₁ ≤ 1 / 12) :
    -(1 + c) * (τ₁ / 2) * (1 - L_P * τ₁) + c * (τ₁ + (ℓ / 2) * τ₁ ^ 2) ≤ 0 := by
  have h1 : (1 / 2 : ℝ) ≤ (1 + c) * (1 - L_P * τ₁) := by nlinarith
  have h2 : c * (τ₁ + (ℓ / 2) * τ₁ ^ 2) ≤ (1 / 10 : ℝ) * ((5 / 4 : ℝ) * τ₁) := by
    have hsq : ℓ * τ₁ ^ 2 ≤ (1 / 24 : ℝ) * τ₁ := by
      calc ℓ * τ₁ ^ 2 = (ℓ * τ₁) * τ₁ := by ring
        _ ≤ (1 / 24 : ℝ) * τ₁ := mul_le_mul_of_nonneg_right hℓτ₁ hτ₁_nn
    exact mul_le_mul hc_le (by linarith) (add_nonneg hτ₁_nn
      (mul_nonneg (div_nonneg hℓ_nn (by norm_num)) (sq_nonneg τ₁))) (by norm_num)
  nlinarith

private lemma coeff_sigma_le {σ ℓ μ_y τ₁ τ₂ L_P c : ℝ}
    (hℓ : 0 < ℓ) (hμy : 0 < μ_y) (hμy_le : μ_y ≤ ℓ) (hc_le : c ≤ 1 / 10)
    (hLP_eq : L_P = ℓ + ℓ ^ 2 / μ_y) (hτ₁_eq : τ₁ = (μ_y ^ 2 / (24 * ℓ ^ 2)) * τ₂) :
    (((1 + c) * (L_P / 2) + c * (ℓ / 2)) * τ₁ ^ 2 + (ℓ / 20) * τ₂ ^ 2) * σ ^ 2 ≤
      (ℓ / 10) * τ₂ ^ 2 * σ ^ 2 := by
  have hℓ_le_sq : ℓ ≤ ℓ ^ 2 / μ_y := by
    rw [le_div_iff₀ hμy]; nlinarith [mul_le_mul_of_nonneg_left hμy_le hℓ.le]
  have hLP_half : L_P / 2 ≤ ℓ ^ 2 / μ_y := by rw [hLP_eq]; linarith only [hℓ_le_sq]
  have ha : (1 + c) * (L_P / 2) ≤ (11 / 10 : ℝ) * (ℓ ^ 2 / μ_y) :=
    mul_le_mul (by linarith only [hc_le]) hLP_half (by rw [hLP_eq]; positivity) (by norm_num)
  have hb : c * (ℓ / 2) ≤ (1 / 10 : ℝ) * (ℓ ^ 2 / μ_y) :=
    mul_le_mul hc_le (by linarith only [hℓ_le_sq, hℓ])
      (div_nonneg hℓ.le (by norm_num)) (by norm_num)
  have hsum : (1 + c) * (L_P / 2) + c * (ℓ / 2) ≤ 2 * ℓ ^ 2 / μ_y := by
    linarith only [ha, hb, show 2 * ℓ ^ 2 / μ_y = ℓ ^ 2 / μ_y + ℓ ^ 2 / μ_y by ring,
      show (0 : ℝ) ≤ ℓ ^ 2 / μ_y from div_nonneg (sq_nonneg ℓ) hμy.le]
  have h1 := mul_le_mul_of_nonneg_right hsum (sq_nonneg τ₁)
  have h2 : (2 * ℓ ^ 2 / μ_y) * τ₁ ^ 2 = (μ_y ^ 3 / (288 * ℓ ^ 2)) * τ₂ ^ 2 := by
    rw [hτ₁_eq]; field_simp [hℓ.ne', hμy.ne']; ring
  have h3 : μ_y ^ 3 / (288 * ℓ ^ 2) ≤ ℓ / 20 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [pow_le_pow_left₀ hμy.le hμy_le 3, pow_nonneg hℓ.le 3,
      show ℓ * (288 * ℓ ^ 2) = 288 * ℓ ^ 3 by ring]
  have h14 := (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg τ₂))
  have h5 : ((1 + c) * (L_P / 2) + c * (ℓ / 2)) * τ₁ ^ 2 + (ℓ / 20) * τ₂ ^ 2 ≤ (ℓ / 10) * τ₂ ^ 2 :=
    by linarith only [h14]
  exact (mul_le_mul_of_nonneg_right h5 (sq_nonneg σ)).trans_eq (by ring)

private lemma combine_one_step_potential_algebra
    {σ ℓ μ_y μ τ₁ τ₂ L_P a_t a_next b_t b_half b_next G_sq : ℝ}
    (hℓ : 0 < ℓ) (hμy : 0 < μ_y) (hμ : 0 < μ) (hμy_le : μ_y ≤ ℓ) (hμ_le : μ ≤ 2 * ℓ ^ 2 / μ_y)
    (hτ₂_nn : 0 ≤ τ₂) (hτ₂_le : τ₂ ≤ 1 / ℓ) (ha_t_nn : 0 ≤ a_t) (hb_t_nn : 0 ≤ b_t)
    (hG_sq_nn : 0 ≤ G_sq) (hLP_eq : L_P = ℓ + ℓ ^ 2 / μ_y)
    (hτ₁_eq : τ₁ = (μ_y ^ 2 / (24 * ℓ ^ 2)) * τ₂)
    (hstep1 : a_next - a_t ≤ -μ * τ₁ * a_t - (τ₁ / 2) * (1 - L_P * τ₁) * G_sq +
      (τ₁ * ℓ ^ 2 / μ_y) * b_t + (L_P / 2) * τ₁ ^ 2 * σ ^ 2)
    (hstep2 : b_next ≤ (1 - μ_y * τ₂) * b_half + (ℓ / 2) * τ₂ ^ 2 * σ ^ 2)
    (hstep3 : b_half ≤ (a_next - a_t) + b_t + (τ₁ + (ℓ / 2) * τ₁ ^ 2) * G_sq +
      (ℓ / 2) * τ₁ ^ 2 * σ ^ 2) :
    a_next + (1 / 10 : ℝ) * b_next ≤
      (1 - (μ * (μ_y ^ 2 / (24 * ℓ ^ 2))) * τ₂) * (a_t + (1 / 10 : ℝ) * b_t) +
        (ℓ / 10) * τ₂ ^ 2 * σ ^ 2 := by
  let r : ℝ := μ_y ^ 2 / (24 * ℓ ^ 2)
  let c : ℝ := (1 / 10 : ℝ) * (1 - μ_y * τ₂)
  have hℓτ₂ : ℓ * τ₂ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hτ₂_le hℓ.le).trans_eq (by field_simp [hℓ.ne'])
  have hμyτ₂ : μ_y * τ₂ ≤ 1 := (mul_le_mul_of_nonneg_right hμy_le hτ₂_nn).trans hℓτ₂
  have hc_nn : 0 ≤ c := mul_nonneg (by norm_num) (sub_nonneg.2 hμyτ₂)
  have hc_le : c ≤ 1 / 10 := by dsimp only [c]; linarith only [mul_nonneg hμy.le hτ₂_nn]
  have hr_nn : 0 ≤ r := by positivity
  have hτ₁_nn : 0 ≤ τ₁ := by rw [hτ₁_eq]; exact mul_nonneg hr_nn hτ₂_nn
  have hLP_le : L_P ≤ 2 * ℓ ^ 2 / μ_y := by
    have hℓ_sq : ℓ ≤ ℓ ^ 2 / μ_y := by
      rw [le_div_iff₀ hμy]; nlinarith [mul_le_mul_of_nonneg_left hμy_le hℓ.le]
    rw [hLP_eq]; linarith only [hℓ_sq, show 2 * ℓ ^ 2 / μ_y = ℓ ^ 2 / μ_y + ℓ ^ 2 / μ_y by ring]
  have hr_le : r ≤ 1 / 24 := by
    dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [pow_le_pow_left₀ hμy.le hμy_le 2]
  have hℓτ₁ : ℓ * τ₁ ≤ 1 / 24 := by
    have h1 := mul_le_mul hr_le hℓτ₂ (mul_nonneg hℓ.le hτ₂_nn) (by norm_num)
    rw [hτ₁_eq]; linarith only [h1, show ℓ * (r * τ₂) = r * (ℓ * τ₂) by ring]
  have hLPτ₁ : L_P * τ₁ ≤ 1 / 12 := by
    have h1 : L_P * τ₁ ≤ (2 * ℓ ^ 2 / μ_y) * (r * (1 / ℓ)) := by
      rw [hτ₁_eq]; exact mul_le_mul hLP_le (mul_le_mul_of_nonneg_left hτ₂_le hr_nn)
        (mul_nonneg hr_nn hτ₂_nn) (by positivity)
    have h2 : (2 * ℓ ^ 2 / μ_y) * (r * (1 / ℓ)) = μ_y / (12 * ℓ) := by
      dsimp only [r]; field_simp [hℓ.ne', hμy.ne']; ring
    have h3 : μ_y / (12 * ℓ) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hμy_le]
    exact (h1.trans_eq h2).trans h3
  have hcomb : a_next + (1 / 10 : ℝ) * b_next ≤ (1 - (1 + c) * μ * τ₁) * a_t +
      (c + (1 + c) * (τ₁ * ℓ ^ 2 / μ_y)) * b_t +
      (-(1 + c) * (τ₁ / 2) * (1 - L_P * τ₁) + c * (τ₁ + (ℓ / 2) * τ₁ ^ 2)) * G_sq +
      (((1 + c) * (L_P / 2) + c * (ℓ / 2)) * τ₁ ^ 2 + (ℓ / 20) * τ₂ ^ 2) * σ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hstep1 (by linarith only [hc_nn] : 0 ≤ 1 + c)
    have h3 := mul_le_mul_of_nonneg_left hstep3 hc_nn
    have h2 : (1 / 10 : ℝ) * b_next ≤ c * b_half + (ℓ / 20) * τ₂ ^ 2 * σ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      dsimp only [c]; linarith only [hm]
    have hring : (1 + c) * (-μ * τ₁ * a_t - (τ₁ / 2) * (1 - L_P * τ₁) * G_sq +
        (τ₁ * ℓ ^ 2 / μ_y) * b_t + (L_P / 2) * τ₁ ^ 2 * σ ^ 2) + a_t +
        c * (b_t + (τ₁ + (ℓ / 2) * τ₁ ^ 2) * G_sq + (ℓ / 2) * τ₁ ^ 2 * σ ^ 2) +
        (ℓ / 20) * τ₂ ^ 2 * σ ^ 2 =
        (1 - (1 + c) * μ * τ₁) * a_t + (c + (1 + c) * (τ₁ * ℓ ^ 2 / μ_y)) * b_t +
        (-(1 + c) * (τ₁ / 2) * (1 - L_P * τ₁) + c * (τ₁ + (ℓ / 2) * τ₁ ^ 2)) * G_sq +
        (((1 + c) * (L_P / 2) + c * (ℓ / 2)) * τ₁ ^ 2 + (ℓ / 20) * τ₂ ^ 2) * σ ^ 2 := by ring
    have hring2 : (1 + c) * (a_next - a_t) = a_next - a_t + c * (a_next - a_t) := by ring
    linarith only [h1, h2, h3, hring, hring2]
  have hcoeff_a : (1 - (1 + c) * μ * τ₁) * a_t ≤ (1 - (μ * r) * τ₂) * a_t := by
    have hle : 1 - (1 + c) * μ * τ₁ ≤ 1 - (μ * r) * τ₂ := by
      have hm : 0 ≤ c * (μ * (r * τ₂)) :=
        mul_nonneg hc_nn (mul_nonneg hμ.le (mul_nonneg hr_nn hτ₂_nn))
      rw [hτ₁_eq]
      linarith only [hm,
        show (1 + c) * μ * (r * τ₂) = (μ * r) * τ₂ + c * (μ * (r * τ₂)) by ring]
    exact mul_le_mul_of_nonneg_right hle ha_t_nn
  have hcoeff_b : (c + (1 + c) * (τ₁ * ℓ ^ 2 / μ_y)) * b_t ≤
      (1 - (μ * r) * τ₂) * ((1 / 10 : ℝ) * b_t) := by
    have hτ₁_id : τ₁ * ℓ ^ 2 / μ_y = (1 / 24 : ℝ) * (μ_y * τ₂) := by
      rw [hτ₁_eq]; field_simp [hℓ.ne', hμy.ne']
    have hα_le : (μ * r) * τ₂ ≤ (1 / 12 : ℝ) * (μ_y * τ₂) := by
      have hα : μ * r ≤ μ_y / 12 := (mul_le_mul_of_nonneg_right hμ_le hr_nn).trans_eq (by
        dsimp only [r]; field_simp [hℓ.ne', hμy.ne']; ring)
      exact (mul_le_mul_of_nonneg_right hα hτ₂_nn).trans_eq (by ring)
    have h1 : (1 + c) * ((1 / 24 : ℝ) * (μ_y * τ₂)) ≤ (11 / 10 : ℝ) * ((1 / 24 : ℝ) * (μ_y * τ₂)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc_le])
        (mul_nonneg (by norm_num) (mul_nonneg hμy.le hτ₂_nn))
    have hle : c + (1 + c) * (τ₁ * ℓ ^ 2 / μ_y) ≤ (1 - (μ * r) * τ₂) * (1 / 10 : ℝ) := by
      rw [hτ₁_id]
      linarith only [h1, hα_le, mul_nonneg hμy.le hτ₂_nn,
        show c = (1 / 10 : ℝ) * (1 - μ_y * τ₂) from rfl]
    exact (mul_le_mul_of_nonneg_right hle hb_t_nn).trans_eq (by ring)
  have hcoeff_G : (-(1 + c) * (τ₁ / 2) * (1 - L_P * τ₁) + c * (τ₁ + (ℓ / 2) * τ₁ ^ 2)) * G_sq ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (coeff_G_nonpos hc_nn hc_le hτ₁_nn hℓ.le hℓτ₁ hLPτ₁) hG_sq_nn
  have hcoeff_σ := coeff_sigma_le (σ := σ) hℓ hμy hμy_le hc_le hLP_eq hτ₁_eq
  have hdist : (1 - (μ * r) * τ₂) * (a_t + (1 / 10 : ℝ) * b_t) =
      (1 - (μ * r) * τ₂) * a_t + (1 - (μ * r) * τ₂) * ((1 / 10 : ℝ) * b_t) := by ring
  linarith only [hcomb, hcoeff_a, hcoeff_b, hcoeff_G, hcoeff_σ, hdist]

private lemma one_step_x_descent_le
    {Ω Ξ E₁ E₂ : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {Gx : E₁ → E₂ → Ξ → E₁}
    {ξx : Ω → Ξ} {σ ℓ μ_y μ τ₁ L_P : ℝ} {xStar : E₁} {x : Ω → E₁} {y : Ω → E₂}
    (hℓ : 0 < ℓ) (hμy : 0 < μ_y) (hτ₁_nn : 0 ≤ τ₁) (hLP_nn : 0 ≤ L_P)
    (hsm_P : TauCeti.HasLipschitzGrad L_P (fun x' ↦ sSup ((f x') '' univ))
      (fun x' ↦ gx x' (strongConcaveArgmax univ f x')))
    (hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
      saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
      ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖)
    (hconc : ∀ x', StrongConcaveOn univ μ_y (f x'))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (sSup ((f xStar) '' univ))
      (fun x' ↦ sSup ((f x') '' univ)) (fun x' ↦ gx x' (strongConcaveArgmax univ f x')))
    (hint_Pt : Integrable (fun ω ↦ sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ)) ℙ)
    (hint_Pnext : Integrable (fun ω ↦
      sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) - sSup ((f xStar) '' univ)) ℙ)
    (hint_Dt : Integrable (fun ω ↦ sSup ((f (x ω)) '' univ) - f (x ω) (y ω)) ℙ)
    (hint_gP_Gx : Integrable (fun ω ↦
      ⟪gx (x ω) (strongConcaveArgmax univ f (x ω)), Gx (x ω) (y ω) (ξx ω)⟫_ℝ) ℙ)
    (hint_gP_gx : Integrable (fun ω ↦
      ⟪gx (x ω) (strongConcaveArgmax univ f (x ω)), gx (x ω) (y ω)⟫_ℝ) ℙ)
    (hint_Gx_sq : Integrable (fun ω ↦ ‖Gx (x ω) (y ω) (ξx ω)‖ ^ 2) ℙ)
    (hint_gx_sq : Integrable (fun ω ↦ ‖gx (x ω) (y ω)‖ ^ 2) ℙ)
    (heq_gP_Gx : (∫ ω, ⟪gx (x ω) (strongConcaveArgmax univ f (x ω)),
        Gx (x ω) (y ω) (ξx ω)⟫_ℝ ∂ℙ) =
      ∫ ω, ⟪gx (x ω) (strongConcaveArgmax univ f (x ω)), gx (x ω) (y ω)⟫_ℝ ∂ℙ)
    (hGx_sq : (∫ ω, ‖Gx (x ω) (y ω) (ξx ω)‖ ^ 2 ∂ℙ) ≤ (∫ ω, ‖gx (x ω) (y ω)‖ ^ 2 ∂ℙ) + σ ^ 2) :
    (∫ ω, (sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) -
        sSup ((f xStar) '' univ)) ∂ℙ) -
      (∫ ω, (sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ)) ∂ℙ) ≤
      -μ * τ₁ * (∫ ω, (sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ)) ∂ℙ) -
        (τ₁ / 2) * (1 - L_P * τ₁) * (∫ ω, ‖gx (x ω) (y ω)‖ ^ 2 ∂ℙ) +
        (τ₁ * ℓ ^ 2 / μ_y) * (∫ ω, (sSup ((f (x ω)) '' univ) - f (x ω) (y ω)) ∂ℙ) +
        (L_P / 2) * τ₁ ^ 2 * σ ^ 2 := by
  let P : E₁ → ℝ := fun x' ↦ sSup ((f x') '' univ)
  let gP : E₁ → E₁ := fun x' ↦ gx x' (strongConcaveArgmax univ f x')
  let xNext : Ω → E₁ := fun ω ↦ x ω - τ₁ • Gx (x ω) (y ω) (ξx ω)
  have hpt : ∀ ω, P (xNext ω) - P xStar ≤ (P (x ω) - P xStar) -
      τ₁ * ⟪gP (x ω), Gx (x ω) (y ω) (ξx ω)⟫_ℝ +
      (L_P / 2) * τ₁ ^ 2 * ‖Gx (x ω) (y ω) (ξx ω)‖ ^ 2 := fun ω ↦ by
    linarith [inexact_descent_step_le hsm_P τ₁ (x ω) (Gx (x ω) (y ω) (ξx ω))]
  have hsum1 : Integrable (fun ω ↦
      (P (x ω) - P xStar) - τ₁ * ⟪gP (x ω), Gx (x ω) (y ω) (ξx ω)⟫_ℝ) ℙ :=
    hint_Pt.sub (hint_gP_Gx.const_mul τ₁)
  have hsum2 : Integrable (fun ω ↦
      ((P (x ω) - P xStar) - τ₁ * ⟪gP (x ω), Gx (x ω) (y ω) (ξx ω)⟫_ℝ) +
        (L_P / 2) * τ₁ ^ 2 * ‖Gx (x ω) (y ω) (ξx ω)‖ ^ 2) ℙ :=
    hsum1.add (hint_Gx_sq.const_mul ((L_P / 2) * τ₁ ^ 2))
  have hE := integral_mono hint_Pnext hsum2 hpt
  rw [integral_add hsum1 (hint_Gx_sq.const_mul ((L_P / 2) * τ₁ ^ 2)),
    integral_sub hint_Pt (hint_gP_Gx.const_mul τ₁),
    integral_const_mul, integral_const_mul, heq_gP_Gx] at hE
  have hinner_bd : ∀ ω, -⟪gP (x ω), gx (x ω) (y ω)⟫_ℝ ≤
      -μ * (P (x ω) - P xStar) - (1 / 2 : ℝ) * ‖gx (x ω) (y ω)‖ ^ 2 +
        (ℓ ^ 2 / μ_y) * (P (x ω) - f (x ω) (y ω)) := fun ω ↦ by
    have hid : -⟪gP (x ω), gx (x ω) (y ω)⟫_ℝ = -(1 / 2 : ℝ) * ‖gP (x ω)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖gx (x ω) (y ω)‖ ^ 2 + (1 / 2 : ℝ) * ‖gP (x ω) - gx (x ω) (y ω)‖ ^ 2 := by
      rw [norm_sub_sq_real]; ring
    have hpl_w := hpl.two_mul_sub_le_norm_sq (x ω)
    have hc : ContinuousOn (f (x ω)) univ := fun y' _ ↦ (hdy _ y').continuousAt.continuousWithinAt
    have hmax := isMaxOn_strongConcaveArgmax univ_nonempty isClosed_univ hc (hconc (x ω)) hμy
    have hP_eq : P (x ω) = f (x ω) (strongConcaveArgmax univ f (x ω)) :=
      sSup_eq_apply_strongConcaveArgmax univ_nonempty isClosed_univ hc (hconc (x ω)) hμy
    have hqg := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn (hconc (x ω)) hmax
      (mem_univ _) (mem_univ (y ω))
    have hdiff_n : ‖gP (x ω) - gx (x ω) (y ω)‖ ≤ ℓ * ‖strongConcaveArgmax univ f (x ω) - y ω‖ := by
      simpa [gP, sub_self] using lip_gx_of_saddle hℓ.le hlip (x ω) (x ω)
        (strongConcaveArgmax univ f (x ω)) (y ω)
    have h1 : ‖gP (x ω) - gx (x ω) (y ω)‖ ^ 2 ≤
        ℓ ^ 2 * ‖y ω - strongConcaveArgmax univ f (x ω)‖ ^ 2 := by
      rw [norm_sub_rev (y ω)]; exact (pow_le_pow_left₀ (norm_nonneg _) hdiff_n 2).trans_eq (by ring)
    have h2 : ‖y ω - strongConcaveArgmax univ f (x ω)‖ ^ 2 ≤
        (2 / μ_y) * (P (x ω) - f (x ω) (y ω)) := by
      rw [hP_eq, show (2 / μ_y) * (f (x ω) (strongConcaveArgmax univ f (x ω)) - f (x ω) (y ω)) =
        2 * (f (x ω) (strongConcaveArgmax univ f (x ω)) - f (x ω) (y ω)) / μ_y by ring,
        le_div_iff₀ hμy]; linarith
    have hdiff_sq : (1 / 2 : ℝ) * ‖gP (x ω) - gx (x ω) (y ω)‖ ^ 2 ≤
        (ℓ ^ 2 / μ_y) * (P (x ω) - f (x ω) (y ω)) :=
      (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg ℓ)))
        (by norm_num)).trans_eq (by ring)
    dsimp only [P, gP] at *; linarith
  have hin1 : Integrable (fun ω ↦ (-μ) * (P (x ω) - P xStar) -
    (1 / 2 : ℝ) * ‖gx (x ω) (y ω)‖ ^ 2) ℙ :=
    (hint_Pt.const_mul (-μ)).sub (hint_gx_sq.const_mul (1 / 2 : ℝ))
  have hin2 : Integrable (fun ω ↦
      ((-μ) * (P (x ω) - P xStar) - (1 / 2 : ℝ) * ‖gx (x ω) (y ω)‖ ^ 2) +
        (ℓ ^ 2 / μ_y) * (P (x ω) - f (x ω) (y ω))) ℙ := hin1.add (hint_Dt.const_mul (ℓ ^ 2 / μ_y))
  have hE_in := integral_mono hint_gP_gx.neg hin2 hinner_bd
  simp only [Pi.neg_apply] at hE_in
  rw [integral_neg, integral_add hin1 (hint_Dt.const_mul (ℓ ^ 2 / μ_y)),
    integral_sub (hint_Pt.const_mul (-μ)) (hint_gx_sq.const_mul (1 / 2 : ℝ)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hE_in
  have hmul_in := mul_le_mul_of_nonneg_left hE_in hτ₁_nn
  have hmul_sq := mul_le_mul_of_nonneg_left hGx_sq (by positivity : 0 ≤ (L_P / 2) * τ₁ ^ 2)
  set I_P := ∫ ω, (sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ)) ∂ℙ
  set I_D := ∫ ω, (sSup ((f (x ω)) '' univ) - f (x ω) (y ω)) ∂ℙ
  set I_g := ∫ ω, ‖gx (x ω) (y ω)‖ ^ 2 ∂ℙ
  have hring : τ₁ * (-μ * I_P - (1 / 2 : ℝ) * I_g + (ℓ ^ 2 / μ_y) * I_D) +
      (L_P / 2) * τ₁ ^ 2 * (I_g + σ ^ 2) =
      -μ * τ₁ * I_P - (τ₁ / 2) * (1 - L_P * τ₁) * I_g + (τ₁ * ℓ ^ 2 / μ_y) * I_D +
      (L_P / 2) * τ₁ ^ 2 * σ ^ 2 := by ring
  linarith only [hE, hmul_in, hmul_sq, hring]

private lemma one_step_y_ascent_le
    {Ω Ξ E₁ E₂ : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {f : E₁ → E₂ → ℝ} {gy : E₁ → E₂ → E₂} {Gy : E₁ → E₂ → Ξ → E₂}
    {ξy : Ω → Ξ} {σ ℓ μ_y τ₂ : ℝ} {xNext : Ω → E₁} {y : Ω → E₂}
    (hℓ : 0 < ℓ) (hμy : 0 < μ_y) (hτ₂_nn : 0 ≤ τ₂) (hτ₂_le : τ₂ ≤ 1 / ℓ)
    (hsm_y : ∀ x', TauCeti.HasLipschitzGrad ℓ (f x') (gy x'))
    (hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hconc : ∀ x', StrongConcaveOn univ μ_y (f x'))
    (hint_Dhalf : Integrable (fun ω ↦ sSup ((f (xNext ω)) '' univ) - f (xNext ω) (y ω)) ℙ)
    (hint_Dnext : Integrable (fun ω ↦
      sSup ((f (xNext ω)) '' univ) - f (xNext ω) (y ω + τ₂ • Gy (xNext ω) (y ω) (ξy ω))) ℙ)
    (hint_gy_Gy : Integrable (fun ω ↦ ⟪gy (xNext ω) (y ω), Gy (xNext ω) (y ω) (ξy ω)⟫_ℝ) ℙ)
    (hint_Gy_sq : Integrable (fun ω ↦ ‖Gy (xNext ω) (y ω) (ξy ω)‖ ^ 2) ℙ)
    (hint_gy_sq : Integrable (fun ω ↦ ‖gy (xNext ω) (y ω)‖ ^ 2) ℙ)
    (heq_gy_Gy : (∫ ω, ⟪gy (xNext ω) (y ω), Gy (xNext ω) (y ω) (ξy ω)⟫_ℝ ∂ℙ) =
      ∫ ω, ⟪gy (xNext ω) (y ω), gy (xNext ω) (y ω)⟫_ℝ ∂ℙ)
    (hGy_sq : (∫ ω, ‖Gy (xNext ω) (y ω) (ξy ω)‖ ^ 2 ∂ℙ) ≤
      (∫ ω, ‖gy (xNext ω) (y ω)‖ ^ 2 ∂ℙ) + σ ^ 2) :
    (∫ ω, (sSup ((f (xNext ω)) '' univ) -
        f (xNext ω) (y ω + τ₂ • Gy (xNext ω) (y ω) (ξy ω))) ∂ℙ) ≤
      (1 - μ_y * τ₂) * (∫ ω, (sSup ((f (xNext ω)) '' univ) - f (xNext ω) (y ω)) ∂ℙ) +
        (ℓ / 2) * τ₂ ^ 2 * σ ^ 2 := by
  let P : E₁ → ℝ := fun x' ↦ sSup ((f x') '' univ)
  let yNext : Ω → E₂ := fun ω ↦ y ω + τ₂ • Gy (xNext ω) (y ω) (ξy ω)
  have hpt : ∀ ω, P (xNext ω) - f (xNext ω) (yNext ω) ≤ (P (xNext ω) - f (xNext ω) (y ω)) -
      τ₂ * ⟪gy (xNext ω) (y ω), Gy (xNext ω) (y ω) (ξy ω)⟫_ℝ +
      (ℓ / 2) * τ₂ ^ 2 * ‖Gy (xNext ω) (y ω) (ξy ω)‖ ^ 2 := fun ω ↦ by
    have h := inexact_descent_step_le (hsm_y (xNext ω)).neg τ₂ (y ω) (-Gy (xNext ω) (y ω) (ξy ω))
    simp only [smul_neg, sub_neg_eq_add, Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg,
      norm_neg] at h; linarith
  have hsum1 : Integrable (fun ω ↦
      (P (xNext ω) - f (xNext ω) (y ω)) -
        τ₂ * ⟪gy (xNext ω) (y ω), Gy (xNext ω) (y ω) (ξy ω)⟫_ℝ) ℙ :=
    hint_Dhalf.sub (hint_gy_Gy.const_mul τ₂)
  have hsum2 : Integrable (fun ω ↦
      ((P (xNext ω) - f (xNext ω) (y ω)) -
        τ₂ * ⟪gy (xNext ω) (y ω), Gy (xNext ω) (y ω) (ξy ω)⟫_ℝ) +
        (ℓ / 2) * τ₂ ^ 2 * ‖Gy (xNext ω) (y ω) (ξy ω)‖ ^ 2) ℙ :=
    hsum1.add (hint_Gy_sq.const_mul ((ℓ / 2) * τ₂ ^ 2))
  have hE := integral_mono hint_Dnext hsum2 hpt
  rw [integral_add hsum1 (hint_Gy_sq.const_mul ((ℓ / 2) * τ₂ ^ 2)),
    integral_sub hint_Dhalf (hint_gy_Gy.const_mul τ₂),
    integral_const_mul, integral_const_mul, heq_gy_Gy] at hE
  have heq_sq : (∫ ω, ⟪gy (xNext ω) (y ω), gy (xNext ω) (y ω)⟫_ℝ ∂ℙ) =
      ∫ ω, ‖gy (xNext ω) (y ω)‖ ^ 2 ∂ℙ := by congr 1; ext ω; exact real_inner_self_eq_norm_sq _
  rw [heq_sq] at hE
  have hpl_y : 2 * μ_y * (∫ ω, (P (xNext ω) - f (xNext ω) (y ω)) ∂ℙ) ≤
      ∫ ω, ‖gy (xNext ω) (y ω)‖ ^ 2 ∂ℙ := by
    have hm := integral_mono (hint_Dhalf.const_mul (2 * μ_y)) hint_gy_sq fun ω ↦ by
      have hc : ContinuousOn (f (xNext ω)) univ :=
        fun y' _ ↦ (hdy _ y').continuousAt.continuousWithinAt
      set yH := strongConcaveArgmax univ f (xNext ω)
      have hmax := isMaxOn_strongConcaveArgmax univ_nonempty isClosed_univ hc (hconc _) hμy
      have hloc : IsLocalMax (f (xNext ω)) yH := Eventually.of_forall fun y' ↦ hmax (mem_univ y')
      have hgy_yH : gy (xNext ω) yH = 0 :=
        eq_zero_of_innerSL_zero (hloc.hasFDerivAt_eq_zero (hdy _ yH))
      have hpl_w := (isPolyakLojasiewicz_neg_of_strongConcaveOn (hconc (xNext ω)) hμy
        (hdy (xNext ω)) hgy_yH).two_mul_sub_le_norm_sq (y ω)
      simp only [Pi.neg_apply, norm_neg, sub_neg_eq_add] at hpl_w
      rw [← sSup_eq_apply_strongConcaveArgmax univ_nonempty isClosed_univ hc (hconc _) hμy] at hpl_w
      linarith
    rwa [integral_const_mul] at hm
  have hℓτ₂ : ℓ * τ₂ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hτ₂_le hℓ.le).trans_eq (by field_simp [hℓ.ne'])
  have hmul_Gy := mul_le_mul_of_nonneg_left hGy_sq (by positivity : 0 ≤ (ℓ / 2) * τ₂ ^ 2)
  have hgy_nn : 0 ≤ ∫ ω, ‖gy (xNext ω) (y ω)‖ ^ 2 ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
  dsimp only [P] at hpl_y
  have hτ_pl := mul_le_mul_of_nonneg_left hpl_y hτ₂_nn
  have hτ_ell := mul_le_mul_of_nonneg_right hℓτ₂ (mul_nonneg hτ₂_nn hgy_nn)
  nlinarith

private lemma one_step_half_gap_le
    {Ω Ξ E₁ E₂ : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {Gx : E₁ → E₂ → Ξ → E₁}
    {ξx : Ω → Ξ} {σ ℓ τ₁ : ℝ} {xStar : E₁} {x : Ω → E₁} {y : Ω → E₂} (hℓ : 0 ≤ ℓ)
    (hsm_x : ∀ y', TauCeti.HasLipschitzGrad ℓ (fun x' ↦ f x' y') (fun x' ↦ gx x' y'))
    (hint_Pt : Integrable (fun ω ↦ sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ)) ℙ)
    (hint_Pnext : Integrable (fun ω ↦
      sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) - sSup ((f xStar) '' univ)) ℙ)
    (hint_Dt : Integrable (fun ω ↦ sSup ((f (x ω)) '' univ) - f (x ω) (y ω)) ℙ)
    (hint_Dhalf : Integrable (fun ω ↦
      sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) -
        f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω)) (y ω)) ℙ)
    (hint_gx_Gx : Integrable (fun ω ↦ ⟪gx (x ω) (y ω), Gx (x ω) (y ω) (ξx ω)⟫_ℝ) ℙ)
    (hint_Gx_sq : Integrable (fun ω ↦ ‖Gx (x ω) (y ω) (ξx ω)‖ ^ 2) ℙ)
    (heq_gx_Gx : (∫ ω, ⟪gx (x ω) (y ω), Gx (x ω) (y ω) (ξx ω)⟫_ℝ ∂ℙ) =
      ∫ ω, ⟪gx (x ω) (y ω), gx (x ω) (y ω)⟫_ℝ ∂ℙ)
    (hGx_sq : (∫ ω, ‖Gx (x ω) (y ω) (ξx ω)‖ ^ 2 ∂ℙ) ≤ (∫ ω, ‖gx (x ω) (y ω)‖ ^ 2 ∂ℙ) + σ ^ 2) :
    (∫ ω, (sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) -
        f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω)) (y ω)) ∂ℙ) ≤
      ((∫ ω, (sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) -
          sSup ((f xStar) '' univ)) ∂ℙ) -
        (∫ ω, (sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ)) ∂ℙ)) +
        (∫ ω, (sSup ((f (x ω)) '' univ) - f (x ω) (y ω)) ∂ℙ) +
        (τ₁ + (ℓ / 2) * τ₁ ^ 2) * (∫ ω, ‖gx (x ω) (y ω)‖ ^ 2 ∂ℙ) + (ℓ / 2) * τ₁ ^ 2 * σ ^ 2 := by
  let P : E₁ → ℝ := fun x' ↦ sSup ((f x') '' univ)
  let xNext : Ω → E₁ := fun ω ↦ x ω - τ₁ • Gx (x ω) (y ω) (ξx ω)
  have hdiff_int : Integrable (fun ω ↦ f (x ω) (y ω) - f (xNext ω) (y ω)) ℙ := by
    have hid : (fun ω ↦ f (x ω) (y ω) - f (xNext ω) (y ω)) =
        fun ω ↦ ((P (xNext ω) - f (xNext ω) (y ω)) - (P (x ω) - f (x ω) (y ω))) +
          ((P (x ω) - P xStar) - (P (xNext ω) - P xStar)) := by ext ω; ring
    rw [hid]; exact (hint_Dhalf.sub hint_Dt).add (hint_Pt.sub hint_Pnext)
  have hb_eq : (∫ ω, (P (xNext ω) - f (xNext ω) (y ω)) ∂ℙ) =
      ((∫ ω, (P (xNext ω) - P xStar) ∂ℙ) - (∫ ω, (P (x ω) - P xStar) ∂ℙ)) +
        (∫ ω, (P (x ω) - f (x ω) (y ω)) ∂ℙ) + ∫ ω, (f (x ω) (y ω) - f (xNext ω) (y ω)) ∂ℙ := by
    have hid : (fun ω ↦ sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) -
        f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω)) (y ω)) = fun ω ↦
        (((sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) - sSup ((f xStar) '' univ)) -
          (sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ))) +
          (sSup ((f (x ω)) '' univ) - f (x ω) (y ω))) +
          (f (x ω) (y ω) - f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω)) (y ω)) := by ext ω; ring
    have hs0 : Integrable (fun ω ↦
        (sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) - sSup ((f xStar) '' univ)) -
          (sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ))) ℙ := hint_Pnext.sub hint_Pt
    have hs1 : Integrable (fun ω ↦
        ((sSup ((f (x ω - τ₁ • Gx (x ω) (y ω) (ξx ω))) '' univ) - sSup ((f xStar) '' univ)) -
          (sSup ((f (x ω)) '' univ) - sSup ((f xStar) '' univ))) +
          (sSup ((f (x ω)) '' univ) - f (x ω) (y ω))) ℙ := hs0.add hint_Dt
    dsimp only [P, xNext]
    rw [hid, integral_add hs1 hdiff_int, integral_add hs0 hint_Dt,
      integral_sub hint_Pnext hint_Pt]
  have hs3 : Integrable (fun ω ↦
      τ₁ * ⟪gx (x ω) (y ω), Gx (x ω) (y ω) (ξx ω)⟫_ℝ +
        (ℓ / 2) * τ₁ ^ 2 * ‖Gx (x ω) (y ω) (ξx ω)‖ ^ 2) ℙ :=
    (hint_gx_Gx.const_mul τ₁).add (hint_Gx_sq.const_mul ((ℓ / 2) * τ₁ ^ 2))
  have hE := integral_mono hdiff_int hs3 fun ω ↦ by
    have h := inexact_descent_step_le (hsm_x (y ω)).neg τ₁ (x ω) (Gx (x ω) (y ω) (ξx ω))
    simp only [Pi.neg_apply, inner_neg_left] at h; linarith
  rw [integral_add (hint_gx_Gx.const_mul τ₁) (hint_Gx_sq.const_mul ((ℓ / 2) * τ₁ ^ 2)),
    integral_const_mul, integral_const_mul, heq_gx_Gx] at hE
  have heq_sq : (∫ ω, ⟪gx (x ω) (y ω), gx (x ω) (y ω)⟫_ℝ ∂ℙ) = ∫ ω, ‖gx (x ω) (y ω)‖ ^ 2 ∂ℙ := by
    congr 1; ext ω; exact real_inner_self_eq_norm_sq _
  rw [heq_sq] at hE
  have hmul_sq := mul_le_mul_of_nonneg_left hGx_sq (by positivity : 0 ≤ (ℓ / 2) * τ₁ ^ 2)
  dsimp only [P, xNext] at hb_eq; linarith

/-- **One-step expected potential contraction for Stoc-AGDA**: for a single two-timescale step
`xNext = x - τ₁ • Gx x y ξx`, `yNext = y + τ₂ • Gy xNext y ξy` with `τ₁ = (μ_y² / (24 ℓ²)) * τ₂`,
`0 ≤ τ₂ ≤ 1 / ℓ`, and independent unbiased `σ²`-bounded-variance oracle draws `ξx, ξy`, the
expected potential contracts as
`E[Φ(xNext, yNext)] ≤ (1 - α * τ₂) * E[Φ(x, y)] + (ℓ / 10) * τ₂ ^ 2 * σ ^ 2`,
where `α = μ * μ_y ^ 2 / (24 * ℓ ^ 2)`. -/
theorem stocAGDA_one_step_potential_le
    {Ω Ξ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    {Gx : E₁ → E₂ → Ξ → E₁} {Gy : E₁ → E₂ → Ξ → E₂}
    {ξx ξy : Ω → Ξ} {σ ℓ μ_y μ τ₂ : ℝ} {xStar : E₁} {x : Ω → E₁} {y : Ω → E₂}
    (hℓ : 0 < ℓ) (hμy : 0 < μ_y) (hμ : 0 < μ)
    (hμy_le : μ_y ≤ ℓ) (hμ_le : μ ≤ 2 * ℓ ^ 2 / μ_y)
    (hτ₂_nn : 0 ≤ τ₂) (hτ₂_le : τ₂ ≤ 1 / ℓ)
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hlip : ∀ x₁ x₂ y₁ y₂,
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖)
    (hconc : ∀ x', StrongConcaveOn univ μ_y (f x'))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (sSup ((f xStar) '' univ))
      (fun x' ↦ sSup ((f x') '' univ)) (fun x' ↦ gx x' (strongConcaveArgmax univ f x')))
    (hGx_m : Measurable (fun p : E₁ × E₂ × Ξ ↦ Gx p.1 p.2.1 p.2.2))
    (hGy_m : Measurable (fun p : E₁ × E₂ × Ξ ↦ Gy p.1 p.2.1 p.2.2))
    (hξx_m : Measurable ξx) (hξy_m : Measurable ξy)
    (hx_m : Measurable x) (hy_m : Measurable y)
    (hx_lp : MemLp x 2 ℙ) (hy_lp : MemLp y 2 ℙ)
    (hind_x : IndepFun (fun ω ↦ (x ω, y ω)) ξx ℙ)
    (hind_y : IndepFun (fun ω ↦
      (x ω - ((μ_y ^ 2 / (24 * ℓ ^ 2)) * τ₂) • Gx (x ω) (y ω) (ξx ω), y ω)) ξy ℙ)
    (hor_x : ∀ x' y',
      MemLp (fun ω ↦ Gx x' y' (ξx ω)) 2 ℙ ∧
      (∫ ω, Gx x' y' (ξx ω) ∂ℙ) = gx x' y' ∧
      (∫ ω, ‖Gx x' y' (ξx ω) - gx x' y'‖ ^ 2 ∂ℙ) ≤ σ ^ 2)
    (hor_y : ∀ x' y',
      MemLp (fun ω ↦ Gy x' y' (ξy ω)) 2 ℙ ∧
      (∫ ω, Gy x' y' (ξy ω) ∂ℙ) = gy x' y' ∧
      (∫ ω, ‖Gy x' y' (ξy ω) - gy x' y'‖ ^ 2 ∂ℙ) ≤ σ ^ 2) :
    let r : ℝ := μ_y ^ 2 / (24 * ℓ ^ 2)
    let τ₁ : ℝ := r * τ₂
    let xNext : Ω → E₁ := fun ω ↦ x ω - τ₁ • Gx (x ω) (y ω) (ξx ω)
    let yNext : Ω → E₂ := fun ω ↦ y ω + τ₂ • Gy (xNext ω) (y ω) (ξy ω)
    MemLp xNext 2 ℙ ∧ MemLp yNext 2 ℙ ∧
      Integrable (fun ω ↦ stocAGDAPotential univ f xStar (x ω) (y ω)) ℙ ∧
      Integrable (fun ω ↦ stocAGDAPotential univ f xStar (xNext ω) (yNext ω)) ℙ ∧
      (∫ ω, stocAGDAPotential univ f xStar (xNext ω) (yNext ω) ∂ℙ) ≤
        (1 - (μ * r) * τ₂) * (∫ ω, stocAGDAPotential univ f xStar (x ω) (y ω) ∂ℙ) +
          (ℓ / 10) * τ₂ ^ 2 * σ ^ 2 := by
  intro r τ₁ xNext yNext
  let L_P : ℝ := ℓ + ℓ ^ 2 / μ_y
  let P : E₁ → ℝ := fun x' ↦ sSup ((f x') '' univ)
  let gP : E₁ → E₁ := fun x' ↦ gx x' (strongConcaveArgmax univ f x')
  have hsm_P : TauCeti.HasLipschitzGrad L_P P gP :=
    hasLipschitzGrad_sSup_of_strongConcaveOn univ_nonempty isClosed_univ hμy hℓ.le hconc hdx
      (fun x' y' _ ↦ hdy x' y') (fun x₁ x₂ y₁ _ y₂ _ ↦ hlip x₁ x₂ y₁ y₂)
  have hsm_x := hasLipschitzGrad_x_of_saddle hℓ.le hdx hlip
  have hsm_y := hasLipschitzGrad_y_of_saddle hℓ.le hdy hlip
  have hgx_m : Measurable (fun p : E₁ × E₂ ↦ gx p.1 p.2) :=
    (continuous_of_lip_prod hℓ (lip_gx_of_saddle hℓ.le hlip)).measurable
  have hgy_m : Measurable (fun p : E₁ × E₂ ↦ gy p.1 p.2) :=
    (continuous_of_lip_prod hℓ (lip_gy_of_saddle hℓ.le hlip)).measurable
  have hgP_m : Measurable (fun p : E₁ × E₂ ↦ gP p.1) :=
    (continuous_of_lip (by positivity : 0 < L_P) hsm_P.lipschitz).measurable.comp measurable_fst
  have ⟨hMem_gx, _, hMem_gP, hint_Pt, hint_Dt, hint_pot_t⟩ :=
    regularity_bundle_of_memLp hℓ hμy hdx hdy hlip hconc hpl hx_m hy_m hx_lp hy_lp
  have ⟨hMem_Gx, hGx_sq, hGx_in⟩ :=
    oracle_moments_of_indepFun (hx_m.prodMk hy_m) hξx_m hind_x hGx_m hgx_m hMem_gx hor_x
  have hxNext_m : Measurable xNext :=
    hx_m.sub ((hGx_m.comp (hx_m.prodMk (hy_m.prodMk hξx_m))).const_smul τ₁)
  have hxNext_lp : MemLp xNext 2 ℙ := hx_lp.sub (hMem_Gx.const_smul τ₁)
  have ⟨_, hMem_gy_half, _, hint_Pnext, hint_Dhalf, _⟩ :=
    regularity_bundle_of_memLp hℓ hμy hdx hdy hlip hconc hpl hxNext_m hy_m hxNext_lp hy_lp
  have ⟨hMem_Gy, hGy_sq, hGy_in⟩ :=
    oracle_moments_of_indepFun (hxNext_m.prodMk hy_m) hξy_m hind_y hGy_m hgy_m hMem_gy_half hor_y
  have hyNext_m : Measurable yNext :=
    hy_m.add ((hGy_m.comp (hxNext_m.prodMk (hy_m.prodMk hξy_m))).const_smul τ₂)
  have hyNext_lp : MemLp yNext 2 ℙ := hy_lp.add (hMem_Gy.const_smul τ₂)
  have ⟨_, _, _, _, hint_Dnext, hint_pot_next⟩ :=
    regularity_bundle_of_memLp hℓ hμy hdx hdy hlip hconc hpl hxNext_m hyNext_m hxNext_lp hyNext_lp
  refine ⟨hxNext_lp, hyNext_lp, hint_pot_t, hint_pot_next, ?_⟩
  have ha_t_nn : 0 ≤ ∫ ω, (P (x ω) - P xStar) ∂ℙ := integral_nonneg fun ω ↦ hpl.sub_nonneg (x ω)
  have hb_t_nn : 0 ≤ ∫ ω, (P (x ω) - f (x ω) (y ω)) ∂ℙ := integral_nonneg fun ω ↦ by
    have hc : ContinuousOn (f (x ω)) univ :=
      fun y' _ ↦ (hdy (x ω) y').continuousAt.continuousWithinAt
    rw [show P (x ω) = f (x ω) (strongConcaveArgmax univ f (x ω)) from
      sSup_eq_apply_strongConcaveArgmax univ_nonempty isClosed_univ hc (hconc (x ω)) hμy]
    exact sub_nonneg.2
      (isMaxOn_strongConcaveArgmax univ_nonempty isClosed_univ hc (hconc (x ω)) hμy (mem_univ _))
  have hG_sq_nn : 0 ≤ ∫ ω, ‖gx (x ω) (y ω)‖ ^ 2 ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
  have ⟨hint_gP_Gx, hint_gP_gx, heq_gP_Gx⟩ := hGx_in hgP_m hMem_gP
  have ⟨hint_gx_Gx, _, heq_gx_Gx⟩ := hGx_in hgx_m hMem_gx
  have ⟨hint_gy_Gy, _, heq_gy_Gy⟩ := hGy_in hgy_m hMem_gy_half
  have hstep1 := one_step_x_descent_le hℓ hμy (by positivity) (by positivity) hsm_P hdy hlip
    hconc hpl hint_Pt hint_Pnext hint_Dt hint_gP_Gx hint_gP_gx hMem_Gx.norm.integrable_sq
    hMem_gx.norm.integrable_sq heq_gP_Gx hGx_sq
  have hstep2 := one_step_y_ascent_le hℓ hμy hτ₂_nn hτ₂_le hsm_y hdy hconc hint_Dhalf hint_Dnext
    hint_gy_Gy hMem_Gy.norm.integrable_sq hMem_gy_half.norm.integrable_sq heq_gy_Gy hGy_sq
  have hstep3 := one_step_half_gap_le hℓ.le hsm_x hint_Pt hint_Pnext hint_Dt
    hint_Dhalf hint_gx_Gx hMem_Gx.norm.integrable_sq heq_gx_Gx hGx_sq
  have hpot_t_eq : (∫ ω, stocAGDAPotential univ f xStar (x ω) (y ω) ∂ℙ) =
      (∫ ω, (P (x ω) - P xStar) ∂ℙ) + (1 / 10 : ℝ) * (∫ ω, (P (x ω) - f (x ω) (y ω)) ∂ℙ) := by
    simp only [stocAGDAPotential_apply]
    rw [integral_add hint_Pt (hint_Dt.const_mul (1 / 10 : ℝ)), integral_const_mul]
  have hpot_next_eq : (∫ ω, stocAGDAPotential univ f xStar (xNext ω) (yNext ω) ∂ℙ) =
      (∫ ω, (P (xNext ω) - P xStar) ∂ℙ) +
        (1 / 10 : ℝ) * (∫ ω, (P (xNext ω) - f (xNext ω) (yNext ω)) ∂ℙ) := by
    simp only [stocAGDAPotential_apply]
    rw [integral_add hint_Pnext (hint_Dnext.const_mul (1 / 10 : ℝ)), integral_const_mul]
  rw [hpot_t_eq, hpot_next_eq]
  exact combine_one_step_potential_algebra hℓ hμy hμ hμy_le hμ_le hτ₂_nn hτ₂_le
    ha_t_nn hb_t_nn hG_sq_nn rfl rfl hstep1 hstep2 hstep3

end OneStepDescent

/-! ### 4. Diminishing-Stepsize Telescoping Recurrence -/

section Recurrence

/-- **Weighted telescoping recurrence for `O(1 / t)` diminishing stepsizes**: if `P : ℕ → ℝ` is
nonnegative and satisfies `P (t + 1) ≤ (1 - 2 / (t + t₀)) * P t + B / (t + t₀) ^ 2` for all `t`,
with `2 ≤ t₀` and `0 ≤ B`, then for every `T : ℕ`,
`((T : ℝ) + t₀ - 1) * ((T : ℝ) + t₀) * P T ≤ ((t₀ : ℝ) - 1) * t₀ * P 0 + (T : ℝ) * (2 * B)`
and `P T ≤ ((t₀ : ℝ) / ((T : ℝ) + t₀)) * P 0 + (2 * B) / ((T : ℝ) + t₀)`. -/
theorem stocAGDA_diminishing_recurrence_le {P : ℕ → ℝ} {t₀ : ℕ} {B : ℝ}
    (ht₀ : 2 ≤ t₀) (hB : 0 ≤ B) (hP_nn : ∀ t, 0 ≤ P t)
    (hstep : ∀ t, P (t + 1) ≤
      (1 - 2 / ((t : ℝ) + t₀)) * P t + B / ((t : ℝ) + t₀) ^ 2) (T : ℕ) :
    ((T : ℝ) + t₀ - 1) * ((T : ℝ) + t₀) * P T ≤
        ((t₀ : ℝ) - 1) * t₀ * P 0 + (T : ℝ) * (2 * B) ∧
      P T ≤ ((t₀ : ℝ) / ((T : ℝ) + t₀)) * P 0 + (2 * B) / ((T : ℝ) + t₀) := by
  have ht₀_real : (2 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht₀
  have hweight : ∀ k : ℕ, ((k : ℝ) + t₀ - 1) * ((k : ℝ) + t₀) * P k ≤
      ((t₀ : ℝ) - 1) * t₀ * P 0 + (k : ℝ) * (2 * B) := by
    intro k
    induction k with
    | zero => simp
    | succ t ih =>
      set n : ℝ := (t : ℝ) + t₀
      have hn_ge : (2 : ℝ) ≤ n := by dsimp only [n]; linarith [Nat.cast_nonneg (α := ℝ) t]
      have hn_pos : 0 < n := by linarith
      have hmul := mul_le_mul_of_nonneg_left (hstep t) (by positivity : 0 ≤ n * (n + 1))
      have h1 : n * (n + 1) * ((1 - 2 / n) * P t + B / n ^ 2) =
          (n - 2) * (n + 1) * P t + B * ((n + 1) / n) := by field_simp [hn_pos.ne']
      have h2 : (n - 2) * (n + 1) * P t ≤ (n - 1) * n * P t :=
        mul_le_mul_of_nonneg_right (by nlinarith) (hP_nn t)
      have h3 : B * ((n + 1) / n) ≤ 2 * B := by
        have hfrac : (n + 1) / n ≤ 2 := by rw [div_le_iff₀ hn_pos]; linarith
        nlinarith
      have hcast : (((t + 1 : ℕ) : ℝ) + t₀ - 1) * (((t + 1 : ℕ) : ℝ) + t₀) = n * (n + 1) := by
        push_cast; dsimp only [n]; ring
      have hcast_k : ((t + 1 : ℕ) : ℝ) * (2 * B) = (t : ℝ) * (2 * B) + 2 * B := by push_cast; ring
      rw [hcast, hcast_k]; linarith
  refine ⟨hweight T, ?_⟩
  set N : ℝ := (T : ℝ) + t₀
  have hN1_pos : 0 < N - 1 := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hN_pos : 0 < N := by linarith
  have hdenom_pos : 0 < (N - 1) * N := mul_pos hN1_pos hN_pos
  have hdiv : P T ≤ (((t₀ : ℝ) - 1) * t₀ * P 0 + (T : ℝ) * (2 * B)) / ((N - 1) * N) := by
    rw [le_div_iff₀ hdenom_pos]; have hw := hweight T; dsimp only [N]; linarith
  have hterm1 : (((t₀ : ℝ) - 1) * t₀ * P 0) / ((N - 1) * N) ≤ ((t₀ : ℝ) / N) * P 0 := by
    rw [div_le_iff₀ hdenom_pos,
      show ((t₀ : ℝ) / N) * P 0 * ((N - 1) * N) = (N - 1) * (t₀ : ℝ) * P 0 by
        field_simp [hN_pos.ne']]
    have hle : (t₀ : ℝ) - 1 ≤ N - 1 := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) T]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (hP_nn 0)
  have hterm2 : ((T : ℝ) * (2 * B)) / ((N - 1) * N) ≤ (2 * B) / N := by
    rw [div_le_div_iff₀ hdenom_pos hN_pos]
    have hle : (T : ℝ) ≤ N - 1 := by dsimp only [N]; linarith
    linarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * B * N)]
  rw [add_div] at hdiv; linarith

end Recurrence

/-! ### 5. Unconditional Global Convergence of Stoc-AGDA -/

section MainTheorem

universe u v

/-- **Unconditional potential convergence and iteration complexity of Stoc-AGDA**
(Yang, Kiyavash, and He, 2020, Theorem 3.3): under smooth nonconvex-strongly concave minimax
structure on `univ` with nontrivial dual dimension `0 < d'`, `μ`-PL primal envelope with
nonconstant value, and unbiased `σ^2`-bounded-variance i.i.d. stochastic gradient oracles, there
exists an absolute constant `C > 0` such that Stoc-AGDA reaches expected potential `≤ εHat` in at
most `C * (ℓ^5 / (μ^2 * μ_y^4 * εHat)) * (σ^2 + ℓ * ε₀)` iterations. -/
theorem stocAGDA_potential_convergence :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d d' : ℕ} {Ω : Type u} {Ξ : Type v} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
        {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
        {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
        {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
        {Gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → Ξ → EuclideanSpace ℝ (Fin d)}
        {Gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → Ξ → EuclideanSpace ℝ (Fin d')}
        {ξ : ℕ × ℕ → Ω → Ξ}
        {σ ℓ μ_y μ ε₀ εHat : ℝ} {xStar x₀ : EuclideanSpace ℝ (Fin d)}
        {y₀ : EuclideanSpace ℝ (Fin d')},
        0 < d' →
        0 < σ → 0 < ℓ → 0 < μ_y → 0 < μ → 0 ≤ ε₀ → 0 < εHat →
        (∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x) →
        (∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y) →
        (∀ (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : EuclideanSpace ℝ (Fin d')),
          ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
            saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
            ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖) →
        (∀ x, StrongConcaveOn univ μ_y (f x)) →
        TauCeti.IsPolyakLojasiewicz μ (sSup ((f xStar) '' univ))
          (fun x ↦ sSup ((f x) '' univ)) (fun x ↦ gx x (strongConcaveArgmax univ f x)) →
        (∃ x, sSup ((f x) '' univ) ≠ sSup ((f xStar) '' univ)) →
        Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') × Ξ ↦
          Gx p.1 p.2.1 p.2.2) →
        Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') × Ξ ↦
          Gy p.1 p.2.1 p.2.2) →
        (∀ idx, Measurable (ξ idx)) →
        iIndepFun ξ ℙ →
        (∀ (idx : ℕ × ℕ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d')),
          MemLp (fun ω ↦ Gx x y (ξ idx ω)) 2 ℙ ∧
          MemLp (fun ω ↦ Gy x y (ξ idx ω)) 2 ℙ ∧
          (∫ ω, Gx x y (ξ idx ω) ∂ℙ) = gx x y ∧
          (∫ ω, Gy x y (ξ idx ω) ∂ℙ) = gy x y ∧
          (∫ ω, ‖Gx x y (ξ idx ω) - gx x y‖ ^ 2 ∂ℙ) ≤ σ ^ 2 ∧
          (∫ ω, ‖Gy x y (ξ idx ω) - gy x y‖ ^ 2 ∂ℙ) ≤ σ ^ 2) →
        stocAGDAPotential univ f xStar x₀ y₀ ≤ ε₀ →
        ∃ τ₁ τ₂ : ℕ → ℝ, ∃ T : ℕ,
          (T : ℝ) ≤ C * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * (σ ^ 2 + ℓ * ε₀)) ∧
          (let z : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') :=
            fun ω ↦ stocAGDASeq Gx Gy x₀ y₀ τ₁ τ₂ (fun idx ↦ ξ idx ω) T
          Measurable z ∧
          MemLp (fun ω ↦ (z ω).1) 2 ℙ ∧
          MemLp (fun ω ↦ (z ω).2) 2 ℙ ∧
          Integrable (fun ω ↦ stocAGDAPotential univ f xStar (z ω).1 (z ω).2) ℙ ∧
          (∫ ω, stocAGDAPotential univ f xStar (z ω).1 (z ω).2 ∂ℙ) ≤ εHat) := by
  refine ⟨1500, by norm_num, fun {d d' Ω Ξ _ _ ℙ _ f gx gy Gx Gy ξ σ ℓ μ_y μ ε₀ εHat
      xStar x₀ y₀} hd' hσ hℓ hμy hμ hε₀ hεHat hdx hdy hlip hconc hpl hne hGx_m hGy_m
      hξ_m hξ_ind hor hinit ↦ ?_⟩
  by_cases htriv : ε₀ ≤ εHat
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Nat.cast_zero]; positivity
    · simp [stocAGDASeq_zero]
    · simpa [stocAGDASeq_zero] using memLp_const x₀
    · simpa [stocAGDASeq_zero] using memLp_const y₀
    · simp [stocAGDASeq_zero]
    · simpa [stocAGDASeq_zero, integral_const, probReal_univ] using hinit.trans htriv
  push Not at htriv
  have : Nontrivial (EuclideanSpace ℝ (Fin d')) := by
    refine ⟨⟨0, WithLp.toLp 2 (fun _ : Fin d' ↦ (1 : ℝ)), fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d') ↦ v ⟨0, hd'⟩) h
    norm_num at h0
  have hμy_le : μ_y ≤ ℓ := mu_y_le_ell_of_nontrivial hℓ.le hμy hdy hlip hconc
  let L_P : ℝ := ℓ + ℓ ^ 2 / μ_y
  have hsm_P := hasLipschitzGrad_sSup_of_strongConcaveOn univ_nonempty isClosed_univ hμy hℓ.le
    hconc hdx (fun x' y' _ ↦ hdy x' y') (fun x₁ x₂ y₁ _ y₂ _ ↦ hlip x₁ x₂ y₁ y₂)
  have hLP_le : L_P ≤ 2 * ℓ ^ 2 / μ_y := by
    have h1 : ℓ ≤ ℓ ^ 2 / μ_y := by rw [le_div_iff₀ hμy]; nlinarith
    dsimp only [L_P]
    linarith [show 2 * ℓ ^ 2 / μ_y = ℓ ^ 2 / μ_y + ℓ ^ 2 / μ_y by ring]
  have hμ_le : μ ≤ 2 * ℓ ^ 2 / μ_y :=
    (le_of_isPolyakLojasiewicz_of_ne hsm_P hpl rfl hne).trans hLP_le
  let r : ℝ := μ_y ^ 2 / (24 * ℓ ^ 2)
  let α : ℝ := μ * r
  have hr_pos : 0 < r := by positivity
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ ℓ / 12 := by
    have h1 : α ≤ μ_y / 12 := (mul_le_mul_of_nonneg_right hμ_le hr_pos.le).trans_eq (by
      dsimp only [r]; field_simp [hℓ.ne', hμy.ne']; ring)
    linarith
  let t₀ : ℕ := ⌈2 * ℓ / α⌉₊
  have ht₀_ge_real : 2 * ℓ / α ≤ (t₀ : ℝ) := Nat.le_ceil _
  have h24_le : (24 : ℝ) ≤ 2 * ℓ / α := by rw [le_div_iff₀ hα_pos]; linarith
  have ht₀_ge2 : 2 ≤ t₀ := by exact_mod_cast (show (2 : ℝ) ≤ (t₀ : ℝ) by linarith)
  have ht₀_le : (t₀ : ℝ) ≤ 3 * ℓ / α := by
    have hlt : (t₀ : ℝ) < 2 * ℓ / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ ℓ / α := by rw [one_le_div hα_pos]; linarith
    linarith [show 3 * ℓ / α = 2 * ℓ / α + ℓ / α by ring]
  let τ₂ : ℕ → ℝ := fun t ↦ 2 / (α * ((t : ℝ) + t₀))
  let τ₁ : ℕ → ℝ := fun t ↦ r * τ₂ t
  let zSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') :=
    fun t ω ↦ stocAGDASeq Gx Gy x₀ y₀ τ₁ τ₂ (fun idx ↦ ξ idx ω) t
  let PSeq : ℕ → ℝ := fun t ↦ ∫ ω, stocAGDAPotential univ f xStar (zSeq t ω).1 (zSeq t ω).2 ∂ℙ
  let S : ℕ → Set (ℕ × ℕ) := fun t ↦ {idx : ℕ × ℕ | idx.1 < t}
  let B : ℝ := 2 * ℓ * σ ^ 2 / (5 * α ^ 2)
  have hτ₂_bound : ∀ t : ℕ, 0 ≤ τ₂ t ∧ τ₂ t ≤ 1 / ℓ := fun t ↦ by
    have hden_pos : 0 < α * ((t : ℝ) + t₀) := by positivity
    refine ⟨by positivity, ?_⟩
    dsimp only [τ₂]; rw [div_le_div_iff₀ hden_pos hℓ]
    have h1 : 2 * ℓ / α ≤ (t : ℝ) + t₀ := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have h2 := mul_le_mul_of_nonneg_left h1 hα_pos.le
    rw [mul_div_cancel₀ _ hα_pos.ne'] at h2; linarith
  have hstep_pack : ∀ t : ℕ,
      Measurable[stocAGDAFilt ξ (S t)] (zSeq t) →
      MemLp (fun ω ↦ (zSeq t ω).1) 2 ℙ → MemLp (fun ω ↦ (zSeq t ω).2) 2 ℙ →
      Measurable[stocAGDAFilt ξ (S (t + 1))] (zSeq (t + 1)) ∧
      MemLp (fun ω ↦ (zSeq (t + 1) ω).1) 2 ℙ ∧ MemLp (fun ω ↦ (zSeq (t + 1) ω).2) 2 ℙ ∧
      Integrable (fun ω ↦ stocAGDAPotential univ f xStar (zSeq (t + 1) ω).1 (zSeq (t + 1) ω).2) ℙ ∧
      PSeq (t + 1) ≤ (1 - 2 / ((t : ℝ) + t₀)) * PSeq t + B / ((t : ℝ) + t₀) ^ 2 := by
    intro t hz_filt hx_lp hy_lp
    have hz_m : Measurable (zSeq t) := hz_filt.mono (stocAGDAFilt_le hξ_m (S t)) le_rfl
    have hind_x : IndepFun (zSeq t) (ξ (t, 0)) ℙ :=
      indepFun_of_measurable_stocAGDAFilt hξ_m hξ_ind (by simp [S]) hz_filt
    let S' : Set (ℕ × ℕ) := insert (t, 0) (S t)
    have hz' : Measurable[stocAGDAFilt ξ S'] (zSeq t) :=
      hz_filt.mono (stocAGDAFilt_mono ξ (subset_insert _ _)) le_rfl
    have hxNext_filt : Measurable[stocAGDAFilt ξ S']
        (fun ω ↦ (zSeq t ω).1 - τ₁ t • Gx (zSeq t ω).1 (zSeq t ω).2 (ξ (t, 0) ω)) :=
      (measurable_fst.comp hz').sub
        ((hGx_m.comp ((measurable_fst.comp hz').prodMk ((measurable_snd.comp hz').prodMk
          (measurable_stocAGDAFilt_eval ξ (mem_insert _ _))))).const_smul (τ₁ t))
    have hy_filt' : Measurable[stocAGDAFilt ξ S'] (fun ω ↦ (zSeq t ω).2) := measurable_snd.comp hz'
    have hind_y : IndepFun (fun ω ↦
        ((zSeq t ω).1 - τ₁ t • Gx (zSeq t ω).1 (zSeq t ω).2 (ξ (t, 0) ω), (zSeq t ω).2))
        (ξ (t, 1)) ℙ :=
      indepFun_of_measurable_stocAGDAFilt hξ_m hξ_ind (by simp [S',
        S]) (hxNext_filt.prodMk hy_filt')
    have hstep := stocAGDA_one_step_potential_le hℓ hμy hμ hμy_le hμ_le
      (hτ₂_bound t).1 (hτ₂_bound t).2 hdx hdy hlip hconc hpl hGx_m hGy_m
      (hξ_m (t, 0)) (hξ_m (t, 1)) (measurable_fst.comp hz_m) (measurable_snd.comp hz_m)
      hx_lp hy_lp hind_x hind_y
      (fun x' y' ↦ ⟨(hor (t, 0) x' y').1, (hor (t, 0) x' y').2.2.1, (hor (t, 0) x' y').2.2.2.2.1⟩)
      (fun x' y' ↦ ⟨(hor (t, 1) x' y').2.1, (hor (t, 1) x' y').2.2.2.1, (hor (t,
        1) x' y').2.2.2.2.2⟩)
    have hz_succ_eq : zSeq (t + 1) = fun ω ↦
        let xN := (zSeq t ω).1 - τ₁ t • Gx (zSeq t ω).1 (zSeq t ω).2 (ξ (t, 0) ω)
        (xN, (zSeq t ω).2 + τ₂ t • Gy xN (zSeq t ω).2 (ξ (t, 1) ω)) := by
      ext ω <;> simp [zSeq, stocAGDASeq_succ]
    have hsub_S' : S' ⊆ S (t + 1) := fun idx hidx ↦
      (mem_insert_iff.1 hidx).elim (fun h ↦ by simp [S, h]) Nat.lt_succ_of_lt
    have hz_succ_filt : Measurable[stocAGDAFilt ξ (S (t + 1))] (zSeq (t + 1)) := by
      rw [hz_succ_eq]
      have hxN_m := hxNext_filt.mono (stocAGDAFilt_mono ξ hsub_S') le_rfl
      have hy_m' := hy_filt'.mono (stocAGDAFilt_mono ξ hsub_S') le_rfl
      have hξ1 := measurable_stocAGDAFilt_eval ξ (show (t, 1) ∈ S (t + 1) by simp [S])
      exact hxN_m.prodMk
        (hy_m'.add ((hGy_m.comp (hxN_m.prodMk (hy_m'.prodMk hξ1))).const_smul (τ₂ t)))
    have hnt_pos : (0 : ℝ) < (t : ℝ) + t₀ := by
      have : (2 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht₀_ge2
      linarith [Nat.cast_nonneg (α := ℝ) t]
    have hPnext : PSeq (t + 1) ≤ (1 - α * τ₂ t) * PSeq t + (ℓ / 10) * (τ₂ t) ^ 2 * σ ^ 2 := by
      simpa [PSeq, hz_succ_eq, α, τ₁] using hstep.2.2.2.2
    rw [show α * τ₂ t = 2 / ((t : ℝ) + t₀) by dsimp only [τ₂]; field_simp [hα_pos.ne', hnt_pos.ne'],
      show (ℓ / 10) * (τ₂ t) ^ 2 * σ ^ 2 = B / ((t : ℝ) + t₀) ^ 2 by
        dsimp only [τ₂, B]; field_simp [hα_pos.ne', hnt_pos.ne']; ring] at hPnext
    exact ⟨hz_succ_filt, by simpa [hz_succ_eq] using hstep.1,
      by simpa [hz_succ_eq] using hstep.2.1,
      by simpa [hz_succ_eq] using hstep.2.2.2.1, hPnext⟩
  have hiter : ∀ t : ℕ, Measurable[stocAGDAFilt ξ (S t)] (zSeq t) ∧
      MemLp (fun ω ↦ (zSeq t ω).1) 2 ℙ ∧ MemLp (fun ω ↦ (zSeq t ω).2) 2 ℙ ∧
      Integrable (fun ω ↦ stocAGDAPotential univ f xStar (zSeq t ω).1 (zSeq t ω).2) ℙ := by
    intro t; induction t with
    | zero => exact ⟨by simp [zSeq, stocAGDASeq_zero],
        by simpa [zSeq, stocAGDASeq_zero] using memLp_const x₀,
        by simpa [zSeq, stocAGDASeq_zero] using memLp_const y₀, by simp [zSeq, stocAGDASeq_zero]⟩
    | succ t ih =>
      have hp := hstep_pack t ih.1 ih.2.1 ih.2.2.1
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hPSeq_nn : ∀ t, 0 ≤ PSeq t := fun t ↦ integral_nonneg fun ω ↦ by
    have hc : ContinuousOn (f (zSeq t ω).1) univ :=
      fun y' _ ↦ (hdy _ y').continuousAt.continuousWithinAt
    have hbdd : BddAbove ((f (zSeq t ω).1) '' univ) :=
      ⟨f (zSeq t ω).1 (strongConcaveArgmax univ f (zSeq t ω).1), by
        rintro _ ⟨y', _, rfl⟩
        exact isMaxOn_strongConcaveArgmax univ_nonempty isClosed_univ hc (hconc _) hμy (mem_univ _)⟩
    exact stocAGDAPotential_nonneg (mem_univ _) hbdd fun x' ↦ by linarith [hpl.sub_nonneg x']
  let T : ℕ := ⌈2 * (t₀ : ℝ) * ε₀ / εHat + 8 * ℓ * σ ^ 2 / (5 * α ^ 2 * εHat)⌉₊
  have hrec := (stocAGDA_diminishing_recurrence_le ht₀_ge2 (by positivity) hPSeq_nn
    (fun t ↦ (hstep_pack t (hiter t).1 (hiter t).2.1 (hiter t).2.2.1).2.2.2.2) T).2
  have hP0_le : PSeq 0 ≤ ε₀ := by
    simpa [PSeq, zSeq, stocAGDASeq_zero, integral_const, probReal_univ] using hinit
  have hNT_pos : (0 : ℝ) < (T : ℝ) + t₀ := by
    have : (2 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht₀_ge2
    linarith [Nat.cast_nonneg (α := ℝ) T]
  have hT_ge : 2 * (t₀ : ℝ) * ε₀ / εHat + 8 * ℓ * σ ^ 2 / (5 * α ^ 2 * εHat) ≤ (T : ℝ) :=
    Nat.le_ceil _
  have hPT_le : PSeq T ≤ εHat := by
    have h1 : ((t₀ : ℝ) / ((T : ℝ) + t₀)) * PSeq 0 ≤ εHat / 2 := by
      have ha := mul_le_mul_of_nonneg_left hP0_le (by positivity : 0 ≤ (t₀ : ℝ) / ((T : ℝ) + t₀))
      have hb : 2 * (t₀ : ℝ) * ε₀ / εHat ≤ (T : ℝ) + t₀ := by
        linarith [show (0 : ℝ) ≤ (t₀ : ℝ) by positivity,
        show 0 ≤ 8 * ℓ * σ ^ 2 / (5 * α ^ 2 * εHat) by positivity]
      refine ha.trans ?_
      rw [show ((t₀ : ℝ) / ((T : ℝ) + t₀)) * ε₀ = ((t₀ : ℝ) * ε₀) / ((T : ℝ) + t₀) by ring,
        div_le_div_iff₀ hNT_pos (by norm_num)]
      linarith [(div_le_iff₀ hεHat).1 hb]
    have h2 : (2 * B) / ((T : ℝ) + t₀) ≤ εHat / 2 := by
      rw [div_le_div_iff₀ hNT_pos (by norm_num)]
      have hb : 8 * ℓ * σ ^ 2 / (5 * α ^ 2 * εHat) ≤ (T : ℝ) + t₀ := by
        linarith [show (0 : ℝ) ≤ (t₀ : ℝ) by positivity,
        show 0 ≤ 2 * (t₀ : ℝ) * ε₀ / εHat by positivity]
      have hd := (div_le_iff₀ (by positivity : 0 < 5 * α ^ 2 * εHat)).1 hb
      rw [show 2 * B * 2 = 8 * ℓ * σ ^ 2 / (5 * α ^ 2) by dsimp only [B]; ring,
        div_le_iff₀ (by positivity : 0 < 5 * α ^ 2)]; linarith
    linarith
  have hT_le : (T : ℝ) ≤ 1500 * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * (σ ^ 2 + ℓ * ε₀)) := by
    have hT_lt := Nat.ceil_lt_add_one
      (show 0 ≤ 2 * (t₀ : ℝ) * ε₀ / εHat + 8 * ℓ * σ ^ 2 / (5 * α ^ 2 * εHat) by positivity)
    have hprod_le : μ * μ_y ^ 2 ≤ 2 * ℓ ^ 3 := by
      have h1 : μ * μ_y ^ 2 ≤ 2 * ℓ ^ 2 * μ_y :=
        (mul_le_mul_of_nonneg_right hμ_le (sq_nonneg μ_y)).trans_eq (by field_simp [hμy.ne'])
      linarith [mul_le_mul_of_nonneg_left hμy_le (by positivity : 0 ≤ 2 * ℓ ^ 2)]
    have h1_le_ratio : (1 : ℝ) ≤ 2 * ℓ ^ 3 / (μ * μ_y ^ 2) :=
      (one_le_div (by positivity)).2 hprod_le
    have hterm1 : 2 * (t₀ : ℝ) * ε₀ / εHat ≤
      288 * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * (ℓ * ε₀)) := by
      have ha : 2 * (t₀ : ℝ) * ε₀ / εHat ≤ 2 * (3 * ℓ / α) * ε₀ / εHat := by gcongr
      have hc : 144 * (ℓ ^ 3 / (μ * μ_y ^ 2)) * (ε₀ / εHat) ≤
          144 * (ℓ ^ 3 / (μ * μ_y ^ 2)) * (ε₀ / εHat) * (2 * ℓ ^ 3 / (μ * μ_y ^ 2)) := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left h1_le_ratio
          (by positivity : 0 ≤ 144 * (ℓ ^ 3 / (μ * μ_y ^ 2)) * (ε₀ / εHat))
      rw [show 2 * (3 * ℓ / α) * ε₀ / εHat = 144 * (ℓ ^ 3 / (μ * μ_y ^ 2)) * (ε₀ / εHat) by
        dsimp only [α, r]; field_simp [hℓ.ne', hμ.ne', hμy.ne', hεHat.ne']; ring] at ha
      rw [show 144 * (ℓ ^ 3 / (μ * μ_y ^ 2)) * (ε₀ / εHat) * (2 * ℓ ^ 3 / (μ * μ_y ^ 2)) =
        288 * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * (ℓ * ε₀)) by
        field_simp [hμ.ne', hμy.ne', hεHat.ne']; ring] at hc; linarith
    have hterm2 : 8 * ℓ * σ ^ 2 / (5 * α ^ 2 * εHat) ≤
      922 * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * σ ^ 2) := by
      rw [show 8 * ℓ * σ ^ 2 / (5 * α ^ 2 * εHat) =
        (4608 / 5 : ℝ) * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * σ ^ 2) by
        dsimp only [α, r]; field_simp [hℓ.ne', hμ.ne', hμy.ne', hεHat.ne']; ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hterm3 : (1 : ℝ) ≤ 4 * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * (ℓ * ε₀)) := by
      have hε : (1 : ℝ) ≤ ε₀ / εHat := (one_le_div hεHat).2 htriv.le
      have hmul : (1 : ℝ) ≤ (2 * ℓ ^ 3 / (μ * μ_y ^ 2)) ^ 2 * (ε₀ / εHat) := by nlinarith
      rw [show (2 * ℓ ^ 3 / (μ * μ_y ^ 2)) ^ 2 * (ε₀ / εHat) =
        4 * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * (ℓ * ε₀)) by
        field_simp [hμ.ne', hμy.ne', hεHat.ne']; ring] at hmul; linarith
    have hA : 0 ≤ (ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * σ ^ 2 := by positivity
    have hB' : 0 ≤ (ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * (ℓ * ε₀) := by positivity
    have hexp : 1500 * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * (σ ^ 2 + ℓ * ε₀)) =
        1500 * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * σ ^ 2) +
        1500 * ((ℓ ^ 5 / (μ ^ 2 * μ_y ^ 4 * εHat)) * (ℓ * ε₀)) := by ring
    linarith
  obtain ⟨hzT_filt, hxT_lp, hyT_lp, hintT⟩ := hiter T
  exact ⟨τ₁, τ₂, T, hT_le, hzT_filt.mono (stocAGDAFilt_le hξ_m (S T)) le_rfl,
    hxT_lp, hyT_lp, hintT, hPT_le⟩

end MainTheorem

/-! ### 6. Concrete Non-Degenerate Quadratic Witness -/

section Witness

private lemma hasFDerivAt_eucl_fin1 {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    {v x : EuclideanSpace ℝ (Fin 1)}
    (h : HasDerivAt (fun t : ℝ ↦ g (WithLp.toLp 2 fun _ : Fin 1 ↦ t)) (v 0) (x 0)) :
    HasFDerivAt g (innerSL ℝ v) x := by
  let e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
      g (WithLp.toLp 2 fun _ : Fin 1 ↦ z 0)) ((v 0) • e) x := by
    have hf := (h.hasFDerivAt).comp x e.hasFDerivAt
    exact hf.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [e, mul_comm])
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (WithLp.toLp 2 fun _ : Fin 1 ↦ z 0)) = g := by
    ext z; congr 1; ext i; fin_cases i; rfl
  rw [heq] at hcomp
  exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
    simp [e, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm])

/-- Concrete non-degenerate quadratic witness instantiating
`Optimization.stocAGDA_potential_convergence` on `ℝ¹ × ℝ¹` with
`f(x, y) = x₀² / 2 + x₀ y₀ - y₀² / 2`, `μ_y = 1`, `μ = 2`, `ℓ = 2`,
`xStar = 0`, `x₀ = 1`, `y₀ = 2`, `ε₀ = 21 / 20`, and target accuracy `εHat = 1 / 10`. -/
theorem stocAGDA_potential_convergence_quadratic_witness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x y ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (x 0) * (y 0) - (1 / 2 : ℝ) * (y 0) ^ 2
    let Gx : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Bool →
        EuclideanSpace ℝ (Fin 1) := fun x y _ ↦ WithLp.toLp 2 fun _ ↦ x 0 + y 0
    let Gy : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Bool →
        EuclideanSpace ℝ (Fin 1) := fun x y _ ↦ WithLp.toLp 2 fun _ ↦ x 0 - y 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ τ₁ τ₂ : ℕ → ℝ, ∃ T : ℕ,
      (T : ℝ) ≤ C * ((2 ^ 5 / (2 ^ 2 * 1 ^ 4 * (1 / 10 : ℝ))) * (1 ^ 2 + 2 * (21 / 20 : ℝ))) ∧
      (let z := stocAGDASeq Gx Gy x₀ y₀ τ₁ τ₂ (fun _ ↦ true) T
       stocAGDAPotential univ f 0 z.1 z.2 ≤ (1 / 10 : ℝ)) := by
  intro f Gx Gy x₀ y₀
  obtain ⟨C, hC_pos, hconv⟩ := stocAGDA_potential_convergence.{0, 0}
  let gx : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x y ↦ WithLp.toLp 2 fun _ ↦ x 0 + y 0
  let gy : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x y ↦ WithLp.toLp 2 fun _ ↦ x 0 - y 0
  have hnorm_sq_fin1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = (v 0) ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hconc : ∀ x, StrongConcaveOn univ (1 : ℝ) (f x) := fun x ↦ by
    rw [strongConcaveOn_iff_convex,
      show (fun y : EuclideanSpace ℝ (Fin 1) ↦ f x y + 1 / (2 : ℝ) * ‖y‖ ^ 2) =
        fun y ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (x 0) * (y 0) by
          ext y; simp only [f, hnorm_sq_fin1]; ring]
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [show a * ((1 / 2 : ℝ) * (x 0) ^ 2) + b * ((1 / 2 : ℝ) * (x 0) ^ 2) =
      (a + b) * ((1 / 2 : ℝ) * (x 0) ^ 2) by ring]
  have hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x := fun x y ↦
    hasFDerivAt_eucl_fin1 ((((hasDerivAt_pow 2 (x 0)).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_id (x 0)).mul_const (y 0))).sub_const ((1 / 2 : ℝ) * (y 0) ^ 2) |>.congr_deriv
      (by simp only [gx]; ring))
  have hdy : ∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y := fun x y ↦
    hasFDerivAt_eucl_fin1 (((hasDerivAt_const (y 0) ((1 / 2 : ℝ) * (x 0) ^ 2)).add
      ((hasDerivAt_id (y 0)).const_mul (x 0))).sub
      ((hasDerivAt_pow 2 (y 0)).const_mul (1 / 2 : ℝ)) |>.congr_deriv (by simp only [gy]; ring))
  have hlip : ∀ (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 1)),
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        2 * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ := fun x₁ x₂ y₁ y₂ ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, saddleGradOp_fst, saddleGradOp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, neg_sub_neg, hnorm_sq_fin1, WithLp.ofLp_sub,
      Pi.sub_apply, gx, gy]
    nlinarith [sq_nonneg ((x₁ 0 - x₂ 0) - (y₁ 0 - y₂ 0)),
      sq_nonneg ((x₁ 0 - x₂ 0) + (y₁ 0 - y₂ 0))]
  have harg : ∀ x, strongConcaveArgmax univ f x = x := fun x ↦
    strongConcaveArgmax_eq_of_isMaxOn univ_nonempty isClosed_univ
      (fun y _ ↦ (hdy x y).continuousAt.continuousWithinAt) (hconc x) one_pos (mem_univ x)
      fun y _ ↦ by
        change (1 / 2 : ℝ) * (x 0) ^ 2 + (x 0) * (y 0) - (1 / 2 : ℝ) * (y 0) ^ 2 ≤
          (1 / 2 : ℝ) * (x 0) ^ 2 + (x 0) * (x 0) - (1 / 2 : ℝ) * (x 0) ^ 2
        nlinarith [sq_nonneg (x 0 - y 0)]
  have hP_val : ∀ x, sSup ((f x) '' univ) = (x 0) ^ 2 := fun x ↦ by
    rw [sSup_eq_apply_strongConcaveArgmax univ_nonempty isClosed_univ
      (fun y _ ↦ (hdy x y).continuousAt.continuousWithinAt) (hconc x) one_pos, harg x]
    dsimp only [f]; ring
  have hpl : TauCeti.IsPolyakLojasiewicz (2 : ℝ) (sSup ((f 0) '' univ))
      (fun x ↦ sSup ((f x) '' univ)) (fun x ↦ gx x (strongConcaveArgmax univ f x)) := by
    refine ⟨by norm_num, fun x ↦ ?_⟩
    dsimp only; rw [hP_val x, hP_val 0, harg x, hnorm_sq_fin1]
    simp only [WithLp.ofLp_zero, Pi.zero_apply, gx]; exact ⟨by nlinarith, by nlinarith⟩
  have hne : ∃ x : EuclideanSpace ℝ (Fin 1), sSup ((f x) '' univ) ≠ sSup ((f 0) '' univ) :=
    ⟨x₀, by rw [hP_val x₀, hP_val 0]; norm_num [x₀]⟩
  have hGx_m : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Bool ↦
      Gx p.1 p.2.1 p.2.2) :=
    ((continuous_of_lip_prod (by norm_num : (0 : ℝ) < 2) (lip_gx_of_saddle (by norm_num) hlip)).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).measurable
  have hGy_m : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Bool ↦
      Gy p.1 p.2.1 p.2.2) :=
    ((continuous_of_lip_prod (by norm_num : (0 : ℝ) < 2) (lip_gy_of_saddle (by norm_num) hlip)).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).measurable
  have hind : iIndepFun (fun (_ : ℕ × ℕ) (_ : Bool) ↦ true) (Measure.dirac true) := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    simp only [Measure.dirac_apply]
    by_cases h : ∀ i ∈ S, true ∈ sets i
    · have h1 : true ∈ ⋂ i ∈ S, (fun _ : Bool ↦ true) ⁻¹' sets i := mem_iInter₂.2 fun i hi ↦ h i hi
      rw [Set.indicator_of_mem h1, Pi.one_apply, Finset.prod_eq_one fun i hi ↦ by simp [h i hi]]
    · push Not at h; obtain ⟨i, hiS, hi_not⟩ := h
      have h1 : true ∉ ⋂ j ∈ S, (fun _ : Bool ↦ true) ⁻¹' sets j := fun hm ↦
        hi_not (mem_iInter₂.1 hm i hiS)
      rw [Set.indicator_of_notMem h1, Finset.prod_eq_zero hiS (by simp [hi_not])]
  have hinit : stocAGDAPotential univ f 0 x₀ y₀ ≤ (21 / 20 : ℝ) := by
    rw [stocAGDAPotential_apply, hP_val x₀, hP_val 0]; norm_num [f, x₀, y₀]
  obtain ⟨τ₁, τ₂, T, hT_le, _, _, _, _, hpot_le⟩ :=
    hconv (ℙ := Measure.dirac true) (f := f) (gx := gx) (gy := gy) (Gx := Gx) (Gy := Gy)
      (ξ := fun _ _ ↦ true) (σ := 1) (ℓ := 2) (μ_y := 1) (μ := 2) (ε₀ := 21 / 20)
      (εHat := 1 / 10) (xStar := 0) (x₀ := x₀) (y₀ := y₀) Nat.one_pos one_pos (by norm_num)
      one_pos (by norm_num) (by norm_num) (by norm_num) hdx hdy hlip hconc hpl hne hGx_m hGy_m
      (fun _ ↦ measurable_const) hind (fun _ x y ↦ ⟨memLp_const _, memLp_const _, by simp [Gx, gx],
        by simp [Gy, gy], by simp [Gx, gx], by simp [Gy, gy]⟩) hinit
  exact ⟨C, hC_pos, τ₁, τ₂, T, hT_le, by simpa using hpot_le⟩

end Witness

end Optimization
