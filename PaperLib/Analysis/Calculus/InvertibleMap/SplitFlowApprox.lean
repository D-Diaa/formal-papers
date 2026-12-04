/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.InvertibleMap.RidgeSplittingFlow
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Split-Coupling Flow Approximation via Shallow Ridge Networks

Combines smooth non-polynomial universal approximation
(`NeuralNetwork.exists_singleHiddenLayerZeroBias_smooth_approx_compact`) with $P$-fold coordinate
ridge splitting (`PaperLib.Analysis.coordNetSplitHomeo`) to approximate general compact-trajectory
time-1 flows of locally Lipschitz continuous vector fields on `Fin (d₁ + d₂) → ℝ` uniformly in
both forward and inverse directions by generalized affine coupling compositions
(`PaperLib.Analysis.SplitAffineCouplingGen d₁ d₂`):

1. **Non-degenerate `arctan` ridge approximation on closed balls**
   (`PaperLib.Analysis.exists_evalRidgeList_approx_closedBall`): perturbs any vanishing `k`-th
   input weight in a shallow `Real.arctan` network so every neuron satisfies `w_k ≠ 0` while
   preserving uniform approximation on `Metric.closedBall 0 R`.
2. **Full coordinate-sweep splitting flows** (`PaperLib.Analysis.evalVectorRidge`,
   `PaperLib.Analysis.evalVectorRidge_apply`, `PaperLib.Analysis.fullSplitStepHomeo`,
   `PaperLib.Analysis.splitAffineCouplingGen_fullSplitStep_approx`,
   `PaperLib.Analysis.fullSplitStepHomeo_bounds`):
   left-to-right composition of `coordNetSplitHomeo` across all coordinates `Fin (d₁ + d₂)`,
   approximable in both directions by `SplitAffineCouplingGen d₁ d₂` with global $O(\Delta t)$ shift
   bounds and $O(\Delta t^2)$ forward and inverse Euler accuracy.
3. **Bidirectional flow universal approximation**
   (`PaperLib.Analysis.splitAffineCouplingGen_flow_approx`):
   iterates $M$ small splitting steps with discrete Gronwall control along compact forward and
   backward ODE trajectories to approximate both `fwdFlow` on `K₁` and `invFlow` on `K₂`.

## Main declarations

* `PaperLib.Analysis.exists_evalRidgeList_approx_closedBall`
* `PaperLib.Analysis.evalVectorRidge`, `PaperLib.Analysis.evalVectorRidge_apply`,
  `PaperLib.Analysis.fullSplitStepHomeo`
* `PaperLib.Analysis.splitAffineCouplingGen_fullSplitStep_approx`
* `PaperLib.Analysis.fullSplitStepHomeo_bounds`
* `PaperLib.Analysis.splitAffineCouplingGen_flow_approx`
-/

public section

open Metric Set
open scoped BigOperators Pointwise

namespace PaperLib.Analysis

/-! ### 1. Non-Degenerate Shallow `arctan` Approximation on Closed Balls -/

private lemma abs_arctan_sub_le_of_le {s t : ℝ} (hst : s ≤ t) :
    |Real.arctan s - Real.arctan t| ≤ t - s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ (1 + x ^ 2)⁻¹) hlt
      Real.continuous_arctan.continuousOn (fun x _ ↦ Real.hasDerivAt_arctan' x)
    have hden : 1 ≤ 1 + ξ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hpos : 0 < (1 + ξ ^ 2)⁻¹ := by positivity
    have hle1 : (1 + ξ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
    rw [hξ, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos
    rw [hξ, div_le_one (sub_pos.mpr hlt)] at hle1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

private lemma abs_arctan_sub_le (s t : ℝ) : |Real.arctan s - Real.arctan t| ≤ |s - t| := by
  rcases le_total s t with hst | hts
  · exact (abs_arctan_sub_le_of_le hst).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (by linarith)])
  · rw [abs_sub_comm s t, abs_sub_comm (Real.arctan s) (Real.arctan t)]
    exact (abs_arctan_sub_le_of_le hts).trans_eq
      ((abs_sub_comm t s).trans (abs_of_nonneg (sub_nonneg.mpr hts))).symm

private lemma not_isPolynomialFun_arctan : ¬ NeuralNetwork.IsPolynomialFun Real.arctan := by
  rintro ⟨p, hp⟩
  by_cases hnat : p.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hnat
    obtain ⟨c, rfl⟩ := hnat
    have h0 : c = Real.arctan 0 := by simpa using hp 0
    have h1 : c = Real.arctan 1 := by simpa using hp 1
    have hpos : 0 < Real.arctan 1 := Real.arctan_pos.mpr zero_lt_one
    rw [Real.arctan_zero] at h0
    linarith
  · have hdeg : 0 < p.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hnat)
    have hlim : Filter.Tendsto (fun x : ℝ ↦ |p.eval x|) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_abv_atTop abs p hdeg Filter.tendsto_abs_atTop_atTop
    obtain ⟨x, hx⟩ := (Filter.eventually_gt_atTop (Real.pi / 2)).and
      (hlim.eventually (Filter.eventually_gt_atTop (Real.pi / 2))) |>.exists
    have hbd : |Real.arctan x| < Real.pi / 2 :=
      abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
    rw [hp x] at hx
    linarith

private lemma evalRidgeList_finRange_map {n N : ℕ} (w₂ : Fin N → ℝ)
    (w₁ : Fin N → Fin n → ℝ) (b₁ : Fin N → ℝ) (x : Fin n → ℝ) :
    evalRidgeList ((List.finRange N).map fun r ↦ (w₂ r, w₁ r, b₁ r)) x =
      ∑ r : Fin N, w₂ r * Real.arctan ((∑ i, w₁ r i * x i) + b₁ r) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, evalRidgeList_cons, Fin.sum_univ_succ, List.map_map]
    congr 1
    exact ih (fun r ↦ w₂ r.succ) (fun r ↦ w₁ r.succ) (fun r ↦ b₁ r.succ)

/-- Every continuous scalar function on a closed ball in `Fin d → ℝ` is uniformly approximated
within any `ε > 0` by a shallow `Real.arctan` ridge network whose `k`-th input weights are all
nonzero. -/
theorem exists_evalRidgeList_approx_closedBall {d : ℕ} (k : Fin d)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ neurons : List (ℝ × (Fin d → ℝ) × ℝ),
      (∀ t ∈ neurons, t.2.1 k ≠ 0) ∧
        ∀ x ∈ Metric.closedBall (0 : Fin d → ℝ) R, |evalRidgeList neurons x - f x| < ε := by
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 '' Metric.closedBall (0 : Fin d → ℝ) R
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : Fin d → ℝ) R).image (PiLp.continuous_toLp 2 _)
  have hfE : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) ↦ f z.ofLp) K :=
    (hf.comp (PiLp.continuous_ofLp 2 _)).continuousOn
  obtain ⟨N, W₁, b₁, w₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerZeroBias_smooth_approx_compact
      Real.contDiff_arctan not_isPolynomialFun_arctan hK hfE (half_pos hε)
  let S : ℝ := ∑ r : Fin N, |w₂ r|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hden_pos : 0 < S * (R + 1) + 1 := by positivity
  let δ : ℝ := (ε / 2) / (S * (R + 1) + 1)
  have hδ_pos : 0 < δ := div_pos (half_pos hε) hden_pos
  let w' : Fin N → Fin d → ℝ := fun r i ↦ if i = k ∧ W₁ r k = 0 then δ else W₁ r i
  refine ⟨(List.finRange N).map fun r ↦ (w₂ r, w' r, b₁ r), ?_, ?_⟩
  · intro t ht
    simp only [List.mem_map, List.mem_finRange, true_and] at ht
    obtain ⟨r, rfl⟩ := ht
    dsimp only [w']
    split_ifs with h
    · exact hδ_pos.ne'
    · push Not at h; exact h rfl
  · intro x hx
    have hnet0 := happrox (WithLp.toLp 2 x) ⟨x, hx, rfl⟩
    rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias] at hnet0
    have hxR : |x k| ≤ R := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact (norm_le_pi_norm x k).trans hx
    have hpert :
        |evalRidgeList ((List.finRange N).map fun r ↦ (w₂ r, w' r, b₁ r)) x -
          ∑ r : Fin N, w₂ r * Real.arctan ((W₁.mulVec x) r + b₁ r)| < ε / 2 := by
      rw [evalRidgeList_finRange_map, ← Finset.sum_sub_distrib]
      have hterm : ∀ r : Fin N,
          |w₂ r * Real.arctan ((∑ i, w' r i * x i) + b₁ r) -
            w₂ r * Real.arctan ((W₁.mulVec x) r + b₁ r)| ≤ |w₂ r| * (δ * R) := by
        intro r
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_arctan_sub_le _ _).trans ?_) (abs_nonneg _)
        have harg :
            ((∑ i, w' r i * x i) + b₁ r) - ((W₁.mulVec x) r + b₁ r) =
              (w' r k - W₁ r k) * x k := by
          simp only [Matrix.mulVec, dotProduct]
          have hsub : ∑ i, (w' r i - W₁ r i) * x i = (w' r k - W₁ r k) * x k :=
            Finset.sum_eq_single k (fun i _ hik ↦ by simp [w', hik]) (by simp)
          calc (∑ i, w' r i * x i) + b₁ r - ((∑ i, W₁ r i * x i) + b₁ r)
              = (∑ i, w' r i * x i) - (∑ i, W₁ r i * x i) := by ring
            _ = ∑ i, (w' r i * x i - W₁ r i * x i) := (Finset.sum_sub_distrib _ _).symm
            _ = ∑ i, (w' r i - W₁ r i) * x i := Finset.sum_congr rfl fun i _ ↦ by ring
            _ = (w' r k - W₁ r k) * x k := hsub
        rw [harg, abs_mul]
        have hw_diff : |w' r k - W₁ r k| ≤ δ := by
          dsimp only [w']; split_ifs with h
          · rw [h.2, sub_zero, abs_of_pos hδ_pos]
          · simp [hδ_pos.le]
        exact mul_le_mul hw_diff hxR (abs_nonneg _) hδ_pos.le
      calc |∑ r : Fin N, (w₂ r * Real.arctan ((∑ i, w' r i * x i) + b₁ r) -
              w₂ r * Real.arctan ((W₁.mulVec x) r + b₁ r))|
          ≤ ∑ r : Fin N, |w₂ r * Real.arctan ((∑ i, w' r i * x i) + b₁ r) -
              w₂ r * Real.arctan ((W₁.mulVec x) r + b₁ r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin N, |w₂ r| * (δ * R) := Finset.sum_le_sum fun r _ ↦ hterm r
        _ = δ * (S * R) := by rw [← Finset.sum_mul]; dsimp only [S]; ring
        _ < δ * (S * (R + 1) + 1) := mul_lt_mul_of_pos_left (by nlinarith) hδ_pos
        _ = ε / 2 := by dsimp only [δ]; exact div_mul_cancel₀ _ hden_pos.ne'
    calc |evalRidgeList ((List.finRange N).map fun r ↦ (w₂ r, w' r, b₁ r)) x - f x|
        ≤ |evalRidgeList ((List.finRange N).map fun r ↦ (w₂ r, w' r, b₁ r)) x -
            ∑ r : Fin N, w₂ r * Real.arctan ((W₁.mulVec x) r + b₁ r)| +
          |(∑ r : Fin N, w₂ r * Real.arctan ((W₁.mulVec x) r + b₁ r)) - f x| :=
          abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hpert (by simpa using hnet0)
      _ = ε := add_halves ε

/-! ### 2. Full Coordinate-Sweep Splitting Flows and Euler Bounds -/

/-- Vector-valued shallow `Real.arctan` ridge network evaluated at `x : Fin n → ℝ`. -/
@[expose] noncomputable def evalVectorRidge {n : ℕ}
    (nets : Fin n → List (ℝ × (Fin n → ℝ) × ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ evalRidgeList (nets k) x

@[simp]
theorem evalVectorRidge_apply {n : ℕ}
    (nets : Fin n → List (ℝ × (Fin n → ℝ) × ℝ)) (x : Fin n → ℝ) (k : Fin n) :
    evalVectorRidge nets x k = evalRidgeList (nets k) x :=
  rfl

/-- One full coordinate-sweep splitting step of a shallow `Real.arctan` vector field on
`Fin (d₁ + d₂) → ℝ`, composed left-to-right over all coordinates. -/
@[expose] noncomputable def fullSplitStepHomeo {d₁ d₂ : ℕ}
    (nets : Fin (d₁ + d₂) → List (ℝ × (Fin (d₁ + d₂) → ℝ) × ℝ))
    (hk : ∀ k, ∀ t ∈ nets k, t.2.1 k ≠ 0) (Δt : ℝ) (hΔt : 0 ≤ Δt) :
    (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ) :=
  composeHomeomorphList
    ((List.finRange (d₁ + d₂)).map fun k ↦ coordNetSplitHomeo (nets k) k (hk k) Δt hΔt)

/-- Every `fullSplitStepHomeo` map is uniformly approximated in both forward and inverse directions
on compact sets by `SplitAffineCouplingGen d₁ d₂`. -/
theorem splitAffineCouplingGen_fullSplitStep_approx {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (nets : Fin (d₁ + d₂) → List (ℝ × (Fin (d₁ + d₂) → ℝ) × ℝ))
    (hk : ∀ k, ∀ t ∈ nets k, t.2.1 k ≠ 0) (Δt : ℝ) (hΔt : 0 ≤ Δt)
    {K₁ K₂ : Set (Fin (d₁ + d₂) → ℝ)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧
        (∀ x ∈ K₁, ‖H x - fullSplitStepHomeo nets hk Δt hΔt x‖ < η) ∧
        (∀ y ∈ K₂, ‖H.symm y - (fullSplitStepHomeo nets hk Δt hΔt).symm y‖ < η) := by
  refine composeHomeomorphList_approx SplitAffineCouplingGen.refl
    (fun hA hB ↦ SplitAffineCouplingGen.trans hA hB) _ ?_ hK₁ hK₂ hη
  intro T hT K₁' K₂' hK₁' hK₂' η' hη'
  simp only [List.mem_map, List.mem_finRange, true_and] at hT
  obtain ⟨k, rfl⟩ := hT
  exact splitAffineCouplingGen_coordNetSplit_approx hd₁ hd₂ (nets k) k (hk k) Δt hΔt hK₁' hK₂' hη'

private def ridgeFullLip {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) : ℝ :=
  (neurons.map fun t ↦ |t.1| * ∑ i : Fin n, |t.2.1 i|).sum

private lemma ridgeFullLip_nonneg {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) :
    0 ≤ ridgeFullLip neurons := by
  induction neurons with
  | nil => simp [ridgeFullLip]
  | cons a t ih =>
    simp only [ridgeFullLip, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) ih

private lemma ridgeCoordLip_le_ridgeFullLip {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n) :
    (neurons.map fun t ↦ |t.1 * t.2.1 k|).sum ≤ ridgeFullLip neurons := by
  induction neurons with
  | nil => simp [ridgeFullLip]
  | cons a t ih =>
    simp only [ridgeFullLip, List.map_cons, List.sum_cons, abs_mul] at ih ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (a.2.1 i)) (Finset.mem_univ k)) (abs_nonneg _)) ih

private lemma abs_evalRidgeList_sub_le {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (x y : Fin n → ℝ) :
    |evalRidgeList neurons x - evalRidgeList neurons y| ≤ ridgeFullLip neurons * ‖x - y‖ := by
  induction neurons with
  | nil => simp [ridgeFullLip]
  | cons t ts ih =>
    rcases t with ⟨c, w, b⟩
    simp only [evalRidgeList_cons, ridgeFullLip, List.map_cons, List.sum_cons] at ih ⊢
    have hterm : |c * Real.arctan (∑ i, w i * x i + b) - c * Real.arctan (∑ i, w i * y i + b)| ≤
        (|c| * ∑ i, |w i|) * ‖x - y‖ := by
      rw [← mul_sub, abs_mul]
      have harc := abs_arctan_sub_le (∑ i, w i * x i + b) (∑ i, w i * y i + b)
      have hdiff : (∑ i, w i * x i + b) - (∑ i, w i * y i + b) = ∑ i, w i * (x i - y i) := by
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hlin : |∑ i, w i * x i + b - (∑ i, w i * y i + b)| ≤ (∑ i, |w i|) * ‖x - y‖ := by
        rw [hdiff]
        calc |∑ i, w i * (x i - y i)|
            ≤ ∑ i, |w i * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |w i| * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x -
                y) i) (abs_nonneg _)
          _ = (∑ i, |w i|) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
      exact (mul_le_mul_of_nonneg_left (harc.trans hlin) (abs_nonneg c)).trans_eq (by ring)
    calc |(c * Real.arctan (∑ i, w i * x i + b) + evalRidgeList ts x) -
          (c * Real.arctan (∑ i, w i * y i + b) + evalRidgeList ts y)|
        ≤ |c * Real.arctan (∑ i, w i * x i + b) - c * Real.arctan (∑ i, w i * y i + b)| +
            |evalRidgeList ts x - evalRidgeList ts y| := by
          rw [show (c * Real.arctan (∑ i, w i * x i + b) + evalRidgeList ts x) -
                (c * Real.arctan (∑ i, w i * y i + b) + evalRidgeList ts y) =
              (c * Real.arctan (∑ i, w i * x i + b) - c * Real.arctan (∑ i, w i * y i + b)) +
                (evalRidgeList ts x - evalRidgeList ts y) by ring]
          exact abs_add_le _ _
      _ ≤ (|c| * ∑ i, |w i|) * ‖x - y‖ + ridgeFullLip ts * ‖x - y‖ := add_le_add hterm ih
      _ = (|c| * ∑ i, |w i| + ridgeFullLip ts) * ‖x - y‖ := by ring

private lemma norm_pi_single_le_one {n : ℕ} (k : Fin n) :
    ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; by_cases hi : i = k <;> simp [hi]

private noncomputable def partialEulerVec {n : ℕ}
    (nets : Fin n → List (ℝ × (Fin n → ℝ) × ℝ)) (L : List (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  (L.map fun k ↦ (evalRidgeList (nets k) x) • Pi.single k (1 : ℝ)).sum

private lemma partialEulerVec_lip {n : ℕ}
    (nets : Fin n → List (ℝ × (Fin n → ℝ) × ℝ)) (L : List (Fin n)) :
    ∃ L_lip : ℝ, 0 ≤ L_lip ∧
      ∀ x y : Fin n → ℝ,
        ‖partialEulerVec nets L x - partialEulerVec nets L y‖ ≤ L_lip * ‖x - y‖ := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun x y ↦ by simp [partialEulerVec]⟩
  | cons k ks ih =>
    obtain ⟨L_ks, hL_ks, hlip_ks⟩ := ih
    refine ⟨ridgeFullLip (nets k) + L_ks, add_nonneg (ridgeFullLip_nonneg _) hL_ks, fun x y ↦ ?_⟩
    simp only [partialEulerVec, List.map_cons, List.sum_cons] at hlip_ks ⊢
    rw [add_sub_add_comm, ← sub_smul]
    let u : Fin n → ℝ :=
      (evalRidgeList (nets k) x - evalRidgeList (nets k) y) • Pi.single k (1 : ℝ)
    let v : Fin n → ℝ := partialEulerVec nets ks x - partialEulerVec nets ks y
    have h1 : ‖u‖ ≤ ridgeFullLip (nets k) * ‖x - y‖ := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs]
      calc |evalRidgeList (nets k) x - evalRidgeList (nets k) y| *
            ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖
          ≤ (ridgeFullLip (nets k) * ‖x - y‖) * 1 :=
            mul_le_mul (abs_evalRidgeList_sub_le (nets k) x y) (norm_pi_single_le_one k)
              (norm_nonneg _) (mul_nonneg (ridgeFullLip_nonneg _) (norm_nonneg _))
        _ = ridgeFullLip (nets k) * ‖x - y‖ := mul_one _
    calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ ≤ ridgeFullLip (nets k) * ‖x - y‖ + L_ks * ‖x - y‖ := add_le_add h1 (hlip_ks x y)
      _ = (ridgeFullLip (nets k) + L_ks) * ‖x - y‖ := by ring

private lemma partialSplit_bounds {n : ℕ}
    (nets : Fin n → List (ℝ × (Fin n → ℝ) × ℝ))
    (hk : ∀ k, ∀ t ∈ nets k, t.2.1 k ≠ 0) (L : List (Fin n)) :
    ∃ C_s C_e : ℝ, 0 ≤ C_s ∧ 0 ≤ C_e ∧
      (∀ (Δt : ℝ) (hΔt : 0 ≤ Δt) (x : Fin n → ℝ),
        ‖composeHomeomorphList
            (L.map fun k ↦ coordNetSplitHomeo (nets k) k (hk k) Δt hΔt) x - x‖ ≤
          Δt * C_s) ∧
      (∀ (Δt : ℝ) (hΔt : 0 ≤ Δt) (y : Fin n → ℝ),
        ‖(composeHomeomorphList
            (L.map fun k ↦ coordNetSplitHomeo (nets k) k (hk k) Δt hΔt)).symm y - y‖ ≤
          Δt * C_s) ∧
      (∀ (Δt : ℝ) (hΔt : 0 ≤ Δt) (x : Fin n → ℝ),
        ‖composeHomeomorphList
            (L.map fun k ↦ coordNetSplitHomeo (nets k) k (hk k) Δt hΔt) x -
            (x + Δt • partialEulerVec nets L x)‖ ≤ Δt ^ 2 * C_e) := by
  induction L with
  | nil =>
    refine ⟨0, 0, le_rfl, le_rfl,
      fun _ _ _ ↦ by simp [composeHomeomorphList_nil],
      fun _ _ _ ↦ by simp [composeHomeomorphList_nil],
      fun _ _ _ ↦ by simp [composeHomeomorphList_nil, partialEulerVec]⟩
  | cons k ks ih =>
    obtain ⟨Cs', Ce', hCs', hCe', hfwd', hinv', heul'⟩ := ih
    obtain ⟨L_ks, hL_ks, hlip_ks⟩ := partialEulerVec_lip nets ks
    let Wk : ℝ := (Real.pi / 2) * ((nets k).map fun t ↦ |t.1|).sum
    have hWk : 0 ≤ Wk := mul_nonneg (by positivity) (List.sum_nonneg fun r hr ↦ by
      simp only [List.mem_map] at hr; obtain ⟨t, _, rfl⟩ := hr; exact abs_nonneg _)
    let Lipk : ℝ := ridgeFullLip (nets k)
    have hLipk : 0 ≤ Lipk := ridgeFullLip_nonneg (nets k)
    refine ⟨Cs' + Wk, Ce' + Wk * Lipk + L_ks * Wk, add_nonneg hCs' hWk, by positivity, ?_, ?_, ?_⟩
    · intro Δt hΔt x
      let Tk := coordNetSplitHomeo (nets k) k (hk k) Δt hΔt
      let Gks := composeHomeomorphList
        (ks.map fun j ↦ coordNetSplitHomeo (nets j) j (hk j) Δt hΔt)
      have h2 : ‖Tk x - x‖ ≤ Δt * Wk := by
        simpa [Tk, Wk, mul_assoc] using norm_coordNetSplitHomeo_sub_le (nets k) k (hk k) Δt hΔt x
      simp only [List.map_cons, composeHomeomorphList_cons, Homeomorph.trans_apply]
      calc ‖Gks (Tk x) - x‖ ≤ ‖Gks (Tk x) - Tk x‖ + ‖Tk x - x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ Δt * Cs' + Δt * Wk := add_le_add (hfwd' Δt hΔt (Tk x)) h2
        _ = Δt * (Cs' + Wk) := by ring
    · intro Δt hΔt y
      let Tk := coordNetSplitHomeo (nets k) k (hk k) Δt hΔt
      let Gks := composeHomeomorphList
        (ks.map fun j ↦ coordNetSplitHomeo (nets j) j (hk j) Δt hΔt)
      have h1 : ‖Tk.symm (Gks.symm y) - Gks.symm y‖ ≤ Δt * Wk := by
        simpa [Tk, Wk, mul_assoc] using
          norm_coordNetSplitHomeo_symm_sub_le (nets k) k (hk k) Δt hΔt (Gks.symm y)
      simp only [List.map_cons, composeHomeomorphList_cons, Homeomorph.symm_trans_apply]
      calc ‖Tk.symm (Gks.symm y) - y‖ ≤ ‖Tk.symm (Gks.symm y) - Gks.symm y‖ + ‖Gks.symm y - y‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ Δt * Wk + Δt * Cs' := add_le_add h1 (hinv' Δt hΔt y)
        _ = Δt * (Cs' + Wk) := by ring
    · intro Δt hΔt x
      let Tk := coordNetSplitHomeo (nets k) k (hk k) Δt hΔt
      let Gks := composeHomeomorphList
        (ks.map fun j ↦ coordNetSplitHomeo (nets j) j (hk j) Δt hΔt)
      have hTk_shift : ‖Tk x - x‖ ≤ Δt * Wk := by
        simpa [Tk, Wk, mul_assoc] using norm_coordNetSplitHomeo_sub_le (nets k) k (hk k) Δt hΔt x
      have hTk_eul : ‖Tk x - (x + (Δt * evalRidgeList (nets k) x) • Pi.single k 1)‖ ≤
          Δt ^ 2 * (Wk * Lipk) := by
        calc ‖Tk x - (x + (Δt * evalRidgeList (nets k) x) • Pi.single k 1)‖
            ≤ Δt ^ 2 * (Real.pi / 2) * ((nets k).map fun t ↦ |t.1|).sum *
                ((nets k).map fun t ↦ |t.1 * t.2.1 k|).sum :=
              norm_coordNetSplitHomeo_sub_euler_le (nets k) k (hk k) Δt hΔt x
          _ ≤ Δt ^ 2 * (Real.pi / 2) * ((nets k).map fun t ↦ |t.1|).sum * Lipk :=
              mul_le_mul_of_nonneg_left (ridgeCoordLip_le_ridgeFullLip (nets k) k)
                (by rw [mul_assoc]; exact mul_nonneg (sq_nonneg Δt) hWk)
          _ = Δt ^ 2 * (Wk * Lipk) := by dsimp only [Wk]; ring
      have hdiff_lip : ‖Δt • (partialEulerVec nets ks (Tk x) - partialEulerVec nets ks x)‖ ≤
          Δt ^ 2 * (L_ks * Wk) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt]
        calc Δt * ‖partialEulerVec nets ks (Tk x) - partialEulerVec nets ks x‖
            ≤ Δt * (L_ks * ‖Tk x - x‖) := mul_le_mul_of_nonneg_left (hlip_ks (Tk x) x) hΔt
          _ ≤ Δt * (L_ks * (Δt * Wk)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTk_shift hL_ks) hΔt
          _ = Δt ^ 2 * (L_ks * Wk) := by ring
      let e1 := Gks (Tk x) - (Tk x + Δt • partialEulerVec nets ks (Tk x))
      let e2 := Tk x - (x + (Δt * evalRidgeList (nets k) x) • Pi.single k 1)
      let e3 := Δt • (partialEulerVec nets ks (Tk x) - partialEulerVec nets ks x)
      have hsplit : Gks (Tk x) - (x + Δt • partialEulerVec nets (k :: ks) x) = e1 + e2 + e3 := by
        dsimp only [e1, e2, e3]
        simp only [partialEulerVec, List.map_cons, List.sum_cons, smul_add, smul_sub, mul_smul]
        abel
      simp only [List.map_cons, composeHomeomorphList_cons, Homeomorph.trans_apply]
      calc ‖Gks (Tk x) - (x + Δt • partialEulerVec nets (k :: ks) x)‖
          = ‖e1 + e2 + e3‖ := by rw [hsplit]
        _ ≤ ‖e1‖ + ‖e2‖ + ‖e3‖ :=
            (norm_add_le (e1 + e2) e3).trans (add_le_add_left (norm_add_le e1 e2) _)
        _ ≤ Δt ^ 2 * Ce' + Δt ^ 2 * (Wk * Lipk) + Δt ^ 2 * (L_ks * Wk) :=
            add_le_add (add_le_add (heul' Δt hΔt (Tk x)) hTk_eul) hdiff_lip
        _ = Δt ^ 2 * (Ce' + Wk * Lipk + L_ks * Wk) := by ring

private lemma partialEulerVec_finRange_eq {n : ℕ}
    (nets : Fin n → List (ℝ × (Fin n → ℝ) × ℝ)) (x : Fin n → ℝ) :
    partialEulerVec nets (List.finRange n) x = evalVectorRidge nets x := by
  ext j
  simp only [partialEulerVec, evalVectorRidge_apply]
  rw [← List.ofFn_eq_map, Fin.sum_ofFn]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Global linear-in-`Δt` shift bound and quadratic-in-`Δt` forward and inverse Euler accuracy
bounds for `fullSplitStepHomeo`. -/
theorem fullSplitStepHomeo_bounds {d₁ d₂ : ℕ}
    (nets : Fin (d₁ + d₂) → List (ℝ × (Fin (d₁ + d₂) → ℝ) × ℝ))
    (hk : ∀ k, ∀ t ∈ nets k, t.2.1 k ≠ 0) :
    ∃ C_shift C_euler C_inv : ℝ, 0 ≤ C_shift ∧ 0 ≤ C_euler ∧ 0 ≤ C_inv ∧
      (∀ (Δt : ℝ) (hΔt : 0 ≤ Δt) (x : Fin (d₁ + d₂) → ℝ),
        ‖fullSplitStepHomeo nets hk Δt hΔt x - x‖ ≤ Δt * C_shift) ∧
      (∀ (Δt : ℝ) (hΔt : 0 ≤ Δt) (x : Fin (d₁ + d₂) → ℝ),
        ‖fullSplitStepHomeo nets hk Δt hΔt x -
            (x + Δt • evalVectorRidge nets x)‖ ≤ Δt ^ 2 * C_euler) ∧
      (∀ (Δt : ℝ) (hΔt : 0 ≤ Δt) (y : Fin (d₁ + d₂) → ℝ),
        ‖(fullSplitStepHomeo nets hk Δt hΔt).symm y -
            (y - Δt • evalVectorRidge nets y)‖ ≤ Δt ^ 2 * C_inv) := by
  obtain ⟨Cs, Ce, hCs, hCe, hfwd, hinv, heul⟩ :=
    partialSplit_bounds nets hk (List.finRange (d₁ + d₂))
  obtain ⟨L_v, hL_v, hlip_v⟩ := partialEulerVec_lip nets (List.finRange (d₁ + d₂))
  refine ⟨Cs, Ce, Ce + L_v * Cs, hCs, hCe, add_nonneg hCe (mul_nonneg hL_v hCs), hfwd, ?_, ?_⟩
  · intro Δt hΔt x
    simpa only [fullSplitStepHomeo, partialEulerVec_finRange_eq] using heul Δt hΔt x
  · intro Δt hΔt y
    let F := fullSplitStepHomeo nets hk Δt hΔt
    let x := F.symm y
    have hFx : F x = y := F.apply_symm_apply y
    have hsplit : x - (y - Δt • evalVectorRidge nets y) =
        -(F x - (x + Δt • evalVectorRidge nets x)) +
          Δt • (evalVectorRidge nets y - evalVectorRidge nets x) := by rw [hFx, smul_sub]; abel
    have h1 : ‖-(F x - (x + Δt • evalVectorRidge nets x))‖ ≤ Δt ^ 2 * Ce := by
      rw [norm_neg]; dsimp only [F, fullSplitStepHomeo]
      simpa only [partialEulerVec_finRange_eq] using heul Δt hΔt x
    have h2 : ‖Δt • (evalVectorRidge nets y - evalVectorRidge nets x)‖ ≤ Δt ^ 2 * (L_v * Cs) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt]
      have hvl : ‖evalVectorRidge nets y - evalVectorRidge nets x‖ ≤ L_v * ‖y - x‖ := by
        simpa only [partialEulerVec_finRange_eq] using hlip_v y x
      have hyx : ‖y - x‖ ≤ Δt * Cs := by rw [norm_sub_rev]; exact hinv Δt hΔt y
      calc Δt * ‖evalVectorRidge nets y - evalVectorRidge nets x‖
          ≤ Δt * (L_v * ‖y - x‖) := mul_le_mul_of_nonneg_left hvl hΔt
        _ ≤ Δt * (L_v * (Δt * Cs)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyx hL_v) hΔt
        _ = Δt ^ 2 * (L_v * Cs) := by ring
    calc ‖x - (y - Δt • evalVectorRidge nets y)‖
        ≤ ‖-(F x - (x + Δt • evalVectorRidge nets x))‖ +
            ‖Δt • (evalVectorRidge nets y - evalVectorRidge nets x)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ Δt ^ 2 * Ce + Δt ^ 2 * (L_v * Cs) := add_le_add h1 h2
      _ = Δt ^ 2 * (Ce + L_v * Cs) := by ring

/-! ### 3. Time-1 Flow Approximation by Generalized Affine Couplings -/

private lemma ode_trajectory_euler_defect {n : ℕ}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} (hW_cont : Continuous W)
    {R₀ M_W L_W : ℝ} (hM_W : 0 ≤ M_W) (hL_W : 0 ≤ L_W)
    (hW_bound : ∀ u ∈ Metric.closedBall 0 (R₀ + 1), ‖W u‖ ≤ M_W)
    (hW_lip : ∀ u ∈ Metric.closedBall 0 (R₀ + 1), ∀ v ∈ Metric.closedBall 0 (R₀ + 1),
      ‖W u - W v‖ ≤ L_W * ‖u - v‖)
    {γ : ℝ → (Fin n → ℝ)} (hγ_cont : Continuous γ)
    (hγ_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall 0 R₀)
    (hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (W (γ s)) s)
    {t Δt : ℝ} (ht0 : 0 ≤ t) (hΔt : 0 ≤ Δt) (ht1 : t + Δt ≤ 1) :
    ‖γ (t + Δt) - (γ t + Δt • W (γ t))‖ ≤ Δt ^ 2 * (L_W * M_W) := by
  have hsub_Icc : Set.Icc t (t + Δt) ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨ht0.trans hs.1, hs.2.trans ht1⟩
  have h_in_ball : ∀ s ∈ Set.Icc t (t + Δt), γ s ∈ Metric.closedBall 0 (R₀ + 1) := fun s hs ↦ by
    have h0 := hγ_ball s (hsub_Icc hs); rw [Metric.mem_closedBall,
      dist_zero_right] at h0 ⊢; linarith
  have h_lip_traj : ∀ s ∈ Set.Icc t (t + Δt), ‖γ s - γ t‖ ≤ M_W * Δt := by
    intro s hs
    have hmv := (convex_Icc t (t + Δt)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hγ_deriv u (hsub_Icc hu)).hasDerivWithinAt)
      (fun u hu ↦ hW_bound (γ u) (h_in_ball u hu)) ⟨le_rfl, by linarith⟩ hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM_W)
  have hint_W : IntervalIntegrable (fun u ↦ W (γ u)) MeasureTheory.volume t (t + Δt) :=
    (hW_cont.comp hγ_cont).intervalIntegrable t (t + Δt)
  have hftc : (∫ u in t..(t + Δt), W (γ u)) = γ (t + Δt) - γ t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hγ_deriv u (hsub_Icc (by rwa [Set.uIcc_of_le (by linarith)] at hu))) hint_W
  have hint_sub : (∫ u in t..(t + Δt), (W (γ u) - W (γ t))) =
      γ (t + Δt) - (γ t + Δt • W (γ t)) := by
    rw [intervalIntegral.integral_sub hint_W intervalIntegrable_const,
      hftc, intervalIntegral.integral_const]
    simp [sub_add_eq_sub_sub]
  rw [← hint_sub]
  have h_integrand : ∀ u ∈ Set.uIoc t (t + Δt), ‖W (γ u) - W (γ t)‖ ≤ L_W * M_W * Δt := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hu_Icc : u ∈ Set.Icc t (t + Δt) := Set.Ioc_subset_Icc_self hu
    calc ‖W (γ u) - W (γ t)‖
        ≤ L_W * ‖γ u - γ t‖ :=
          hW_lip (γ u) (h_in_ball u hu_Icc) (γ t) (h_in_ball t ⟨le_rfl, by linarith⟩)
      _ ≤ L_W * (M_W * Δt) := mul_le_mul_of_nonneg_left (h_lip_traj u hu_Icc) hL_W
      _ = L_W * M_W * Δt := by ring
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const h_integrand
  rw [abs_of_nonneg (by linarith)] at hint_bound
  exact hint_bound.trans_eq (by ring)

private lemma discrete_gronwall_euler {n : ℕ}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {R₀ L_W E_step : ℝ} (hL_W : 0 ≤ L_W) (hE : 0 ≤ E_step)
    (hW_lip : ∀ u ∈ Metric.closedBall 0 (R₀ + 1), ∀ v ∈ Metric.closedBall 0 (R₀ + 1),
      ‖W u - W v‖ ≤ L_W * ‖u - v‖)
    {M : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) (hMΔt : (M : ℝ) * Δt = 1)
    (h_step_err : ∀ u ∈ Metric.closedBall 0 (R₀ + 1), ‖Φ u - (u + Δt • W u)‖ ≤ E_step)
    {γ : ℝ → (Fin n → ℝ)}
    (hγ_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall 0 R₀)
    (hγ_euler : ∀ m < M,
      ‖γ (((m + 1 : ℕ) : ℝ) * Δt) - (γ ((m : ℝ) * Δt) + Δt • W (γ ((m : ℝ) * Δt)))‖ ≤ E_step)
    (hbudget : Real.exp L_W * (M : ℝ) * (2 * E_step) ≤ 1) :
    ∀ m ≤ M,
      ‖Φ^[m] (γ 0) - γ ((m : ℝ) * Δt)‖ ≤
        Real.exp ((m : ℝ) * Δt * L_W) * (m : ℝ) * (2 * E_step) := by
  intro m hm
  induction m with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ M := Nat.le_of_succ_le hm
    have hk_lt : k < M := Nat.lt_of_succ_le hm
    have hk_err := ih hk_le
    have hkΔt : (k : ℝ) * Δt ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hΔt).trans_eq hMΔt
    have h_exp_le : Real.exp ((k : ℝ) * Δt * L_W) ≤ Real.exp L_W :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h_le_one : ‖Φ^[k] (γ 0) - γ ((k : ℝ) * Δt)‖ ≤ 1 :=
      hk_err.trans ((mul_le_mul (mul_le_mul h_exp_le (Nat.cast_le.mpr hk_le) (Nat.cast_nonneg _)
        (Real.exp_nonneg _)) le_rfl (by positivity) (by positivity)).trans hbudget)
    have hγk_mem : γ ((k : ℝ) * Δt) ∈ Metric.closedBall 0 R₀ :=
      hγ_ball _ ⟨mul_nonneg (Nat.cast_nonneg _) hΔt, hkΔt⟩
    have hΦk_ball : Φ^[k] (γ 0) ∈ Metric.closedBall 0 (R₀ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hγk_mem ⊢
      calc ‖Φ^[k] (γ 0)‖ = ‖γ ((k : ℝ) * Δt) + (Φ^[k] (γ 0) - γ ((k : ℝ) * Δt))‖ := by
            congr 1; abel
        _ ≤ ‖γ ((k : ℝ) * Δt)‖ + ‖Φ^[k] (γ 0) - γ ((k : ℝ) * Δt)‖ := norm_add_le _ _
        _ ≤ R₀ + 1 := add_le_add hγk_mem h_le_one
    have hγk_ball : γ ((k : ℝ) * Δt) ∈ Metric.closedBall 0 (R₀ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hγk_mem ⊢; linarith
    let xk := Φ^[k] (γ 0); let gk := γ ((k : ℝ) * Δt); let gk1 := γ (((k + 1 : ℕ) : ℝ) * Δt)
    let d1 := Φ xk - (xk + Δt • W xk); let d2 := xk - gk
    let d3 := Δt • (W xk - W gk); let d4 := (gk + Δt • W gk) - gk1
    have hsplit : Φ xk - gk1 = d1 + d2 + d3 + d4 := by
      dsimp only [d1, d2, d3, d4]; rw [smul_sub]; abel
    have h2 : ‖d3‖ ≤ Δt * L_W * ‖xk - gk‖ := by
      dsimp only [d3]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt]
      calc Δt * ‖W xk - W gk‖ ≤ Δt * (L_W * ‖xk - gk‖) :=
            mul_le_mul_of_nonneg_left (hW_lip xk hΦk_ball gk hγk_ball) hΔt
        _ = Δt * L_W * ‖xk - gk‖ := by ring
    have h3 : ‖d4‖ ≤ E_step := by dsimp only [d4]; rw [norm_sub_rev]; exact hγ_euler k hk_lt
    have hone_add : 1 + Δt * L_W ≤ Real.exp (Δt * L_W) := by
      simpa [add_comm] using Real.add_one_le_exp (Δt * L_W)
    have hone_le_exp : (1 : ℝ) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * Δt * L_W) :=
      Real.one_le_exp (by positivity)
    rw [Function.iterate_succ_apply']
    calc ‖Φ xk - gk1‖ = ‖d1 + d2 + d3 + d4‖ := by rw [hsplit]
      _ ≤ ‖d1‖ + ‖d2‖ + ‖d3‖ + ‖d4‖ := by
          have := norm_add_le d1 d2; have := norm_add_le (d1 + d2) d3
          have := norm_add_le (d1 + d2 + d3) d4; linarith
      _ ≤ E_step + ‖xk - gk‖ + Δt * L_W * ‖xk - gk‖ + E_step :=
          add_le_add (add_le_add (add_le_add (h_step_err xk hΦk_ball) le_rfl) h2) h3
      _ = (1 + Δt * L_W) * ‖xk - gk‖ + 2 * E_step := by ring
      _ ≤ Real.exp (Δt * L_W) * (Real.exp ((k : ℝ) * Δt * L_W) * (k : ℝ) * (2 * E_step)) +
            Real.exp (((k + 1 : ℕ) : ℝ) * Δt * L_W) * (2 * E_step) :=
          add_le_add (mul_le_mul hone_add hk_err (norm_nonneg _) (Real.exp_nonneg _))
            (le_mul_of_one_le_left (by positivity) hone_le_exp)
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * Δt * L_W) * ((k + 1 : ℕ) : ℝ) * (2 * E_step) := by
          have hexp_mul : Real.exp (Δt * L_W) * Real.exp ((k : ℝ) * Δt * L_W) =
              Real.exp (((k + 1 : ℕ) : ℝ) * Δt * L_W) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc Real.exp (Δt * L_W) * (Real.exp ((k : ℝ) * Δt * L_W) * (k : ℝ) * (2 * E_step)) +
                Real.exp (((k + 1 : ℕ) : ℝ) * Δt * L_W) * (2 * E_step)
              = (Real.exp (Δt * L_W) * Real.exp ((k : ℝ) * Δt * L_W)) * (k : ℝ) * (2 * E_step) +
                  Real.exp (((k + 1 : ℕ) : ℝ) * Δt * L_W) * (2 * E_step) := by ring
            _ = Real.exp (((k + 1 : ℕ) : ℝ) * Δt * L_W) * ((k + 1 : ℕ) : ℝ) * (2 * E_step) := by
                rw [hexp_mul]; push_cast; ring

private lemma composeHomeomorphList_replicate_apply {E : Type*} [TopologicalSpace E]
    (Φ : E ≃ₜ E) (M : ℕ) (x : E) : composeHomeomorphList (List.replicate M Φ) x = Φ^[M] x := by
  induction M generalizing x with
  | zero => simp [composeHomeomorphList_nil]
  | succ m ih =>
    simp only [List.replicate_succ, composeHomeomorphList_cons, Homeomorph.trans_apply,
      Function.iterate_succ_apply]; exact ih (Φ x)

private lemma composeHomeomorphList_replicate_symm_apply {E : Type*} [TopologicalSpace E]
    (Φ : E ≃ₜ E) (M : ℕ) (y : E) :
    (composeHomeomorphList (List.replicate M Φ)).symm y = (Φ.symm)^[M] y := by
  induction M with
  | zero => simp [composeHomeomorphList_nil]
  | succ m ih =>
    simp only [List.replicate_succ, composeHomeomorphList_cons, Homeomorph.symm_trans_apply,
      Function.iterate_succ_apply', ih]

/-- Every time-1 flow of a continuous locally Lipschitz vector field `V` on `Fin (d₁ + d₂) → ℝ`
whose forward trajectories from `K₁` and backward trajectories from `K₂` remain inside
`Metric.closedBall 0 R₀` is uniformly approximated in both forward and inverse directions on
`K₁` and `K₂` by a generalized affine coupling composition `SplitAffineCouplingGen d₁ d₂`. -/
theorem splitAffineCouplingGen_flow_approx {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {V : (Fin (d₁ + d₂) → ℝ) → (Fin (d₁ + d₂) → ℝ)} (hV_cont : Continuous V)
    {K₁ K₂ : Set (Fin (d₁ + d₂) → ℝ)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (fwdFlow invFlow : (Fin (d₁ + d₂) → ℝ) → (Fin (d₁ + d₂) → ℝ))
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hfwd : ∀ x ∈ K₁, ∃ γ : ℝ → (Fin (d₁ + d₂) → ℝ),
      Continuous γ ∧ γ 0 = x ∧ γ 1 = fwdFlow x ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall 0 R₀) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (V (γ s)) s))
    (hinv : ∀ y ∈ K₂, ∃ η : ℝ → (Fin (d₁ + d₂) → ℝ),
      Continuous η ∧ η 0 = y ∧ η 1 = invFlow y ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, η s ∈ Metric.closedBall 0 R₀) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt η (-V (η s)) s))
    {L_V : ℝ} (hL_V_nn : 0 ≤ L_V)
    (hL_V : ∀ u ∈ Metric.closedBall 0 (R₀ + 1), ∀ v ∈ Metric.closedBall 0 (R₀ + 1),
      ‖V u - V v‖ ≤ L_V * ‖u - v‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧
        (∀ x ∈ K₁, ‖H x - fwdFlow x‖ < ε) ∧
        (∀ y ∈ K₂, ‖H.symm y - invFlow y‖ < ε) := by
  obtain ⟨B_V, hB_V⟩ := ((isCompact_closedBall (0 : Fin (d₁ + d₂) → ℝ) (R₀ + 1)).image
    hV_cont.norm).isBounded.subset_closedBall 0
  let M_V : ℝ := max B_V 0
  have hM_V_nn : 0 ≤ M_V := le_max_right _ _
  have hV_bound : ∀ u ∈ Metric.closedBall (0 : Fin (d₁ + d₂) → ℝ) (R₀ + 1), ‖V u‖ ≤ M_V := by
    intro u hu; have hmem := hB_V ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at hmem
    exact hmem.trans (le_max_left _ _)
  let τ : ℝ := min 1 (ε / 2); have hτ_pos : 0 < τ := lt_min zero_lt_one (half_pos hε)
  let δ_net : ℝ := τ / (4 * Real.exp L_V)
  have hδ_net_pos : 0 < δ_net := div_pos hτ_pos (by positivity)
  choose nets hk hnets_approx using fun k : Fin (d₁ + d₂) ↦
    exists_evalRidgeList_approx_closedBall k ((continuous_apply k).comp hV_cont)
      (R := R₀ + 1) (by linarith) hδ_net_pos
  have hnets_vec : ∀ u ∈ Metric.closedBall (0 : Fin (d₁ + d₂) → ℝ) (R₀ + 1),
      ‖evalVectorRidge nets u - V u‖ ≤ δ_net := fun u hu ↦
    (pi_norm_le_iff_of_nonneg hδ_net_pos.le).mpr fun k ↦ (hnets_approx k u hu).le
  obtain ⟨_, C_euler, C_inv, _, hCe_nn, hCi_nn, _, heul_fwd, heul_inv⟩ :=
    fullSplitStepHomeo_bounds nets hk
  let C_tot : ℝ := max C_euler C_inv + L_V * M_V + 1
  have hC_tot_pos : 0 < C_tot := by
    have : 0 ≤ max C_euler C_inv := le_max_of_le_left hCe_nn; positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((4 * Real.exp L_V * C_tot) / τ)
  let M : ℕ := M₀ + 1; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos _)
  let Δt : ℝ := 1 / (M : ℝ); have hΔt_pos : 0 < Δt := one_div_pos.mpr hM_pos
  have hMΔt : (M : ℝ) * Δt = 1 := mul_one_div_cancel hM_pos.ne'
  let Φ := fullSplitStepHomeo nets hk Δt hΔt_pos.le
  let E_step : ℝ := Δt ^ 2 * C_tot + Δt * δ_net; have hE_nn : 0 ≤ E_step := by positivity
  have hLVMV_le : L_V * M_V ≤ C_tot := by
    have : 0 ≤ max C_euler C_inv := le_max_of_le_left hCe_nn; dsimp only [C_tot]; linarith
  have hCe_le : C_euler ≤ C_tot := by
    have := le_max_left C_euler C_inv; have := mul_nonneg hL_V_nn hM_V_nn
    dsimp only [C_tot]; linarith
  have hCi_le : C_inv ≤ C_tot := by
    have := le_max_right C_euler C_inv; have := mul_nonneg hL_V_nn hM_V_nn
    dsimp only [C_tot]; linarith
  have hbudget_lt : Real.exp L_V * (M : ℝ) * (2 * E_step) < τ := by
    have hM_gt : (4 * Real.exp L_V * C_tot) / τ < M := by dsimp only [M]; push_cast; linarith
    have hΔt_lt : Δt * C_tot < τ / (4 * Real.exp L_V) := by
      dsimp only [Δt]; rw [one_div_mul_eq_div, div_lt_div_iff₀ hM_pos (by positivity)]
      have h1 : 4 * Real.exp L_V * C_tot < (M : ℝ) * τ := (div_lt_iff₀ hτ_pos).mp hM_gt; linarith
    have hE_eq : (M : ℝ) * (2 * E_step) = 2 * (Δt * C_tot + δ_net) := by
      calc (M : ℝ) * (2 * E_step) =
            2 * (((M : ℝ) * Δt) * (Δt * C_tot) + ((M : ℝ) * Δt) * δ_net) := by
              dsimp only [E_step]; ring
        _ = 2 * (Δt * C_tot + δ_net) := by rw [hMΔt]; ring
    rw [mul_assoc (Real.exp L_V), hE_eq]
    calc Real.exp L_V * (2 * (Δt * C_tot + δ_net))
        < Real.exp L_V * (2 * (τ / (4 * Real.exp L_V) + τ / (4 * Real.exp L_V))) :=
          mul_lt_mul_of_pos_left (by dsimp only [δ_net]; linarith) (Real.exp_pos _)
      _ = τ := by field_simp [Real.exp_ne_zero L_V]; ring
  have hbudget_le : Real.exp L_V * (M : ℝ) * (2 * E_step) ≤ 1 :=
    hbudget_lt.le.trans (min_le_left _ _)
  have hΦ_step_err : ∀ u ∈ Metric.closedBall (0 : Fin (d₁ + d₂) → ℝ) (R₀ + 1),
      ‖Φ u - (u + Δt • V u)‖ ≤ E_step := by
    intro u hu
    have hsplit : Φ u - (u + Δt • V u) =
        (Φ u - (u + Δt • evalVectorRidge nets u)) + Δt • (evalVectorRidge nets u - V u) := by
      rw [smul_sub]; abel
    have h1 : ‖Φ u - (u + Δt • evalVectorRidge nets u)‖ ≤ Δt ^ 2 * C_tot :=
      (heul_fwd Δt hΔt_pos.le u).trans (mul_le_mul_of_nonneg_left hCe_le (sq_nonneg Δt))
    have h2 : ‖Δt • (evalVectorRidge nets u - V u)‖ ≤ Δt * δ_net := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt_pos.le]
      exact mul_le_mul_of_nonneg_left (hnets_vec u hu) hΔt_pos.le
    calc ‖Φ u - (u + Δt • V u)‖
        ≤ ‖Φ u - (u + Δt • evalVectorRidge nets u)‖ +
            ‖Δt • (evalVectorRidge nets u - V u)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ Δt ^ 2 * C_tot + Δt * δ_net := add_le_add h1 h2
  have hΦinv_step_err : ∀ u ∈ Metric.closedBall (0 : Fin (d₁ + d₂) → ℝ) (R₀ + 1),
      ‖Φ.symm u - (u + Δt • (-V u))‖ ≤ E_step := by
    intro u hu
    have hsplit : Φ.symm u - (u + Δt • (-V u)) =
        (Φ.symm u - (u - Δt • evalVectorRidge nets u)) - Δt • (evalVectorRidge nets u - V u) := by
      rw [smul_neg, smul_sub]; abel
    have h1 : ‖Φ.symm u - (u - Δt • evalVectorRidge nets u)‖ ≤ Δt ^ 2 * C_tot :=
      (heul_inv Δt hΔt_pos.le u).trans (mul_le_mul_of_nonneg_left hCi_le (sq_nonneg Δt))
    have h2 : ‖Δt • (evalVectorRidge nets u - V u)‖ ≤ Δt * δ_net := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt_pos.le]
      exact mul_le_mul_of_nonneg_left (hnets_vec u hu) hΔt_pos.le
    calc ‖Φ.symm u - (u + Δt • (-V u))‖
        ≤ ‖Φ.symm u - (u - Δt • evalVectorRidge nets u)‖ +
            ‖Δt • (evalVectorRidge nets u - V u)‖ := by rw [hsplit]; exact norm_sub_le _ _
      _ ≤ Δt ^ 2 * C_tot + Δt * δ_net := add_le_add h1 h2
  obtain ⟨H, hH_gen, hH_fwd, hH_inv⟩ := composeHomeomorphList_approx SplitAffineCouplingGen.refl
    (fun hA hB ↦ SplitAffineCouplingGen.trans hA hB) (List.replicate M Φ)
    (fun T hT K₁' K₂' hK₁' hK₂' η' hη' ↦ by
      rw [List.mem_replicate] at hT; rcases hT with ⟨_, rfl⟩
      exact splitAffineCouplingGen_fullSplitStep_approx hd₁ hd₂ nets hk Δt hΔt_pos.le
        hK₁' hK₂' hη')
    hK₁ hK₂ (half_pos hε)
  refine ⟨H, hH_gen, ?_, ?_⟩
  · intro x hx
    obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_ball, hγ_deriv⟩ := hfwd x hx
    have hγ_euler : ∀ m < M,
        ‖γ (((m + 1 : ℕ) : ℝ) * Δt) - (γ ((m : ℝ) * Δt) + Δt • V (γ ((m : ℝ) * Δt)))‖ ≤
          E_step := by
      intro m hm; rw [show (((m + 1 : ℕ) : ℝ) * Δt) = (m : ℝ) * Δt + Δt by push_cast; ring]
      have hdef := ode_trajectory_euler_defect hV_cont hM_V_nn hL_V_nn hV_bound hL_V
        hγ_cont hγ_ball hγ_deriv (mul_nonneg (Nat.cast_nonneg m) hΔt_pos.le) hΔt_pos.le
        (by
          calc (m : ℝ) * Δt + Δt = ((m + 1 : ℕ) : ℝ) * Δt := by push_cast; ring
            _ ≤ (M : ℝ) * Δt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hΔt_pos.le
            _ = 1 := hMΔt)
      exact hdef.trans (by
        dsimp only [E_step]; nlinarith [sq_nonneg Δt, hΔt_pos.le, hδ_net_pos.le, hLVMV_le])
    have hgron := discrete_gronwall_euler hL_V_nn hE_nn hL_V hΔt_pos.le hMΔt
      hΦ_step_err hγ_ball hγ_euler hbudget_le M le_rfl
    rw [hγ0, hMΔt, one_mul, hγ1] at hgron
    have hΦM_err : ‖composeHomeomorphList (List.replicate M Φ) x - fwdFlow x‖ < ε / 2 := by
      rw [composeHomeomorphList_replicate_apply]
      exact hgron.trans_lt (hbudget_lt.trans_le (min_le_right _ _))
    calc ‖H x - fwdFlow x‖
        ≤ ‖H x - composeHomeomorphList (List.replicate M Φ) x‖ +
            ‖composeHomeomorphList (List.replicate M Φ) x - fwdFlow x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hH_fwd x hx) hΦM_err
      _ = ε := add_halves ε
  · intro y hy
    obtain ⟨η, hη_cont, hη0, hη1, hη_ball, hη_deriv⟩ := hinv y hy
    have hnegV_bound : ∀ u ∈ Metric.closedBall (0 : Fin (d₁ + d₂) → ℝ) (R₀ + 1), ‖-V u‖ ≤ M_V :=
      fun u hu ↦ by rw [norm_neg]; exact hV_bound u hu
    have hnegV_lip : ∀ u ∈ Metric.closedBall (0 : Fin (d₁ + d₂) → ℝ) (R₀ + 1),
        ∀ v ∈ Metric.closedBall (0 : Fin (d₁ + d₂) → ℝ) (R₀ + 1),
        ‖-V u - (-V v)‖ ≤ L_V * ‖u - v‖ := fun u hu v hv ↦ by
      rw [neg_sub_neg, norm_sub_rev]; exact hL_V u hu v hv
    have hη_euler : ∀ m < M,
        ‖η (((m + 1 : ℕ) : ℝ) * Δt) - (η ((m : ℝ) * Δt) + Δt • (-V (η ((m : ℝ) * Δt))))‖ ≤
          E_step := by
      intro m hm; rw [show (((m + 1 : ℕ) : ℝ) * Δt) = (m : ℝ) * Δt + Δt by push_cast; ring]
      have hdef := ode_trajectory_euler_defect hV_cont.neg hM_V_nn hL_V_nn hnegV_bound hnegV_lip
        hη_cont hη_ball hη_deriv (mul_nonneg (Nat.cast_nonneg m) hΔt_pos.le) hΔt_pos.le
        (by
          calc (m : ℝ) * Δt + Δt = ((m + 1 : ℕ) : ℝ) * Δt := by push_cast; ring
            _ ≤ (M : ℝ) * Δt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hΔt_pos.le
            _ = 1 := hMΔt)
      exact hdef.trans (by
        dsimp only [E_step]; nlinarith [sq_nonneg Δt, hΔt_pos.le, hδ_net_pos.le, hLVMV_le])
    have hgron := discrete_gronwall_euler hL_V_nn hE_nn hnegV_lip hΔt_pos.le hMΔt
      hΦinv_step_err hη_ball hη_euler hbudget_le M le_rfl
    rw [hη0, hMΔt, one_mul, hη1] at hgron
    have hΦM_err :
        ‖(composeHomeomorphList (List.replicate M Φ)).symm y - invFlow y‖ < ε / 2 := by
      rw [composeHomeomorphList_replicate_symm_apply]
      exact hgron.trans_lt (hbudget_lt.trans_le (min_le_right _ _))
    calc ‖H.symm y - invFlow y‖
        ≤ ‖H.symm y - (composeHomeomorphList (List.replicate M Φ)).symm y‖ +
            ‖(composeHomeomorphList (List.replicate M Φ)).symm y - invFlow y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hH_inv y hy) hΦM_err
      _ = ε := add_halves ε

end PaperLib.Analysis
