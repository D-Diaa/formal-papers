/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.ChainFactor

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shifted Simplex Brackets and `ε → 0⁺` Dominated Convergence

Defines the `δ`-shifted simplex brackets `shiftBracket` and `shiftDiracBracket` along
`D_s = D + s V`, establishes their continuity, uniform bounds, multilinearity, cyclic invariance,
pointwise `ε → 0⁺` convergence for boundary-multiplied terms, and dominated convergence over
`s ∈ [0, 1]`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open PaperLib.Analysis.KasparovAssembly.ConnesMoscovici
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder

namespace TauCeti
namespace ConnesMoscovici

section ShiftBracket

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma continuous_snoc {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → Fin n → ℝ} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) (f x) (g x)) :=
  continuous_pi fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; exact hg)
    (fun j ↦ by simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp hf) i

/-! ### 1. Definitions, Continuity, Bounds, Multilinearity, and Cyclic Invariance -/

/-- `δ`-shifted simplex bracket along `D_s = D + s V`. At `δ = 0`, equals `rawJloBracket`. -/
def shiftBracket {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (δ : Fin (m + 1) → ℝ) : ℂ :=
  simplexIntegral m (fun σ ↦
    hilbertTrace (rawHeatChainS hD hcomp hV s X (fun i ↦ t * σ i + δ i))) 1

/-- `δ`-shifted Dirac-slot simplex bracket along `D_s = D + s V`. -/
def shiftDiracBracket {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (δ : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℂ :=
  simplexIntegral m (fun σ ↦
    hilbertTrace (rawHeatChainSlotS hD hcomp hV s X (fun i ↦ t * σ i + δ i) j
      (diracHeatS hD hcomp hV s (t * σ j + δ j)))) 1

theorem shiftBracket_def {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (δ : Fin (m + 1) → ℝ) :
    shiftBracket hD hcomp hV s t X δ =
      simplexIntegral m (fun σ ↦
        hilbertTrace (rawHeatChainS hD hcomp hV s X (fun i ↦ t * σ i + δ i))) 1 := by
  rw [shiftBracket]

theorem shiftDiracBracket_def {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (δ : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    shiftDiracBracket hD hcomp hV s t X δ j =
      simplexIntegral m (fun σ ↦
        hilbertTrace (rawHeatChainSlotS hD hcomp hV s X (fun i ↦ t * σ i + δ i) j
          (diracHeatS hD hcomp hV s (t * σ j + δ j)))) 1 := by
  rw [shiftDiracBracket]

@[simp] theorem shiftBracket_zero_shift {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) :
    shiftBracket hD hcomp hV s t X (fun _ ↦ 0) = shiftBracket hD hcomp hV s t X 0 :=
  rfl

theorem shiftBracket_zero_eq_rawJloBracket {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) :
    shiftBracket hD hcomp hV s t X 0 =
      rawJloBracket (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) X t := by
  rw [shiftBracket_def, rawJloBracket_def]
  simp only [Pi.zero_apply, add_zero, rawHeatChainS_def]

/-- Continuity of the `shiftBracket` simplex integrand for any `|s| ≤ 2`, `t > 0`, `δ ≥ 0`. -/
theorem continuousOn_shiftBracket_integrand {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (_hs : |s| ≤ 2) (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 ≤ δ i) :
    ContinuousOn (fun σ ↦ hilbertTrace (rawHeatChainS hD hcomp hV s X (fun i ↦ t * σ i + δ i)))
      (simplexSet m 1) := by
  obtain ⟨hfin', hsumm'⟩ :=
    perturbEig_summable hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV s
  have hc := continuousOn_rawHeatChainTrace (perturbBasis hD hcomp hV s)
    (perturbEig hD hcomp hV s) hfin' (by linarith : 0 ≤ s₀ + 2) hsumm' X
  have hmap : Continuous (fun σ : Fin (m + 1) → ℝ ↦ fun i ↦ t * σ i + δ i) :=
    continuous_pi fun i ↦ (continuous_const.mul (continuous_apply i)).add continuous_const
  refine (hc.comp (hmap.continuousOn (s := simplexSet m 1)) fun σ hσ ↦ ?_).congr fun σ _ ↦ by
    rw [rawHeatChainS_def]; rfl
  have hσ' := mem_simplexSet.mp hσ
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ht.le (hσ'.1 i)) (hδ i), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hσ'.2, mul_one]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hδ i]

/-- Continuity in `s ∈ [-2, 2]` of `s ↦ shiftBracket s t X δ` when `∀ i, 0 < δ i`. -/
theorem continuousOn_shiftBracket {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {t : ℝ} (ht : 0 ≤ t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i) :
    ContinuousOn (fun s ↦ shiftBracket hD hcomp hV s t X δ) (Set.Icc (-2 : ℝ) 2) := by
  set S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (-2 : ℝ) 2 ×ˢ simplexSet m 1
  have hmap : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (p.1, fun i ↦ t * p.2 i + δ i)) :=
    continuous_fst.prodMk (continuous_pi fun i ↦
      (continuous_const.mul ((continuous_apply i).comp continuous_snd)).add continuous_const)
  have hc :=
    (continuousOn_hilbertTrace_rawHeatChainS hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV X).comp
      (hmap.continuousOn (s := S)) fun p (hp : p ∈ S) ↦ ⟨trivial, fun i ↦ by
        linarith [mul_nonneg ht ((mem_simplexSet.mp hp.2).1 i), hδ i]⟩
  exact continuousOn_simplexIntegral_fixed zero_le_one hc

/-- Continuity in `s ∈ [-2, 2]` of `s ↦ shiftDiracBracket s t X δ j` when `∀ i, 0 < δ i`. -/
theorem continuousOn_shiftDiracBracket {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {t : ℝ} (ht : 0 ≤ t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i)
    (j : Fin (m + 1)) :
    ContinuousOn (fun s ↦ shiftDiracBracket hD hcomp hV s t X δ j) (Set.Icc (-2 : ℝ) 2) := by
  set S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (-2 : ℝ) 2 ×ˢ simplexSet m 1
  have hmap : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (p.1, fun i ↦ t * p.2 i + δ i)) :=
    continuous_fst.prodMk (continuous_pi fun i ↦
      (continuous_const.mul ((continuous_apply i).comp continuous_snd)).add continuous_const)
  have hc := (continuousOn_hilbertTrace_rawHeatChainSlotS_diracHeatS
      hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV X j).comp (hmap.continuousOn (s := S))
    fun p (hp : p ∈ S) ↦
      ⟨trivial, fun i ↦ by linarith [mul_nonneg ht ((mem_simplexSet.mp hp.2).1 i), hδ i]⟩
  exact continuousOn_simplexIntegral_fixed zero_le_one hc

private abbrev shiftBracketBase {κ : Type*} (lam₀ : κ → ℝ) (hfin : {k : κ | lam₀ k = 0}.Finite)
    (s₀ : ℝ) (V : H →L[ℂ] H) : ℝ :=
  2 * ((hfin.toFinset.card : ℝ) +
    (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
      ((2 + 2 * ‖(2 : ℝ) • V‖ ^ 2) * 2) ^ (s₀ / 2))

omit [CompleteSpace H] in
private lemma shiftBracketBase_nonneg {κ : Type*} (lam₀ : κ → ℝ)
    (hfin : {k : κ | lam₀ k = 0}.Finite) (s₀ : ℝ) (V : H →L[ℂ] H) :
    0 ≤ shiftBracketBase lam₀ hfin s₀ V :=
  mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (tsum_nonneg fun k ↦ by split_ifs <;> positivity) (by positivity)))

/-- Uniform bound for `shiftBracket s t X δ` on `|s| ≤ 2`, `0 < t`, `δ ≥ 0`. -/
theorem norm_shiftBracket_le {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 ≤ δ i) :
    let q₀ : ℝ := s₀ / 2 + 1
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
        ((2 + 2 * ‖(2 : ℝ) • V‖ ^ 2) * 2) ^ (s₀ / 2))
    ‖shiftBracket hD hcomp hV s t X δ‖ ≤
      1 / (m.factorial : ℝ) * ((∏ i : Fin (m + 1), ‖X i‖) *
        ((1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp (t + ∑ i, δ i) *
          (t / ((m + 1 : ℕ) : ℝ)) ^ (-q₀))) := by
  set q₀ : ℝ := s₀ / 2 + 1
  set B : ℝ := shiftBracketBase lam₀ hfin s₀ V
  have hB_nn : 0 ≤ B := shiftBracketBase_nonneg lam₀ hfin s₀ V
  have hcont := continuousOn_shiftBracket_integrand hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
    hs ht X hδ
  have hM_nn : 0 ≤ (∏ i : Fin (m + 1), ‖X i‖) * ((1 + ((Nat.ceil q₀).factorial : ℝ)) * B *
      Real.exp (t + ∑ i, δ i) * (t / ((m + 1 : ℕ) : ℝ)) ^ (-q₀)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  rw [shiftBracket_def]
  have hle := norm_simplexIntegral_le zero_le_one hM_nn hcont fun σ hσ ↦ by
    have hσ' := mem_simplexSet.mp hσ
    have hu : ∀ i, 0 ≤ t * σ i + δ i := fun i ↦ add_nonneg (mul_nonneg ht.le (hσ'.1 i)) (hδ i)
    have hsum_eq : ∑ i, (t * σ i + δ i) = t + ∑ i, δ i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hσ'.2, mul_one]
    have hsum_pos : 0 < ∑ i, (t * σ i + δ i) := by
      rw [hsum_eq]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hδ i]
    have hbd := (norm_hilbertTrace_rawHeatChainS_le hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
      (by norm_num : (0 : ℝ) < 2) hs X hu hsum_pos).2
    rw [hsum_eq] at hbd
    refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (div_pos ht (by positivity))
      (div_le_div_of_nonneg_right
        (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hδ i]) (by positivity))
      (by dsimp [q₀]; linarith : -q₀ ≤ 0)
  simpa only [one_pow] using hle

/-- Multilinearity of `shiftBracket`: zero in one slot. -/
theorem shiftBracket_update_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (δ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    shiftBracket hD hcomp hV s t (Function.update X i 0) δ = 0 := by
  rw [shiftBracket_def]
  have hz : (fun σ : Fin (m + 1) → ℝ ↦ hilbertTrace (rawHeatChainS hD hcomp hV s
      (Function.update X i 0) (fun k ↦ t * σ k + δ k))) = fun _ ↦ 0 := by
    ext σ; rw [rawHeatChainS_def, rawHeatChain_update_zero, hilbertTrace_zero]
  rw [hz, simplexIntegral_zero]

/-- Multilinearity of `shiftBracket`: additivity in one slot. -/
theorem shiftBracket_update_add {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (i : Fin (m + 1)) (A B : H →L[ℂ] H) :
    shiftBracket hD hcomp hV s t (Function.update X i (A + B)) δ =
      shiftBracket hD hcomp hV s t (Function.update X i A) δ +
        shiftBracket hD hcomp hV s t (Function.update X i B) δ := by
  rw [shiftBracket_def, shiftBracket_def, shiftBracket_def, ← simplexIntegral_add zero_le_one
    (continuousOn_shiftBracket_integrand hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht _ hδ)
    (continuousOn_shiftBracket_integrand hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht _ hδ)]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  have hu : ∀ k, 0 ≤ t * σ k + δ k := fun k ↦ add_nonneg (mul_nonneg ht.le (hσ'.1 k)) (hδ k)
  have hsum : 0 < ∑ k, (t * σ k + δ k) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hσ'.2, mul_one]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hδ k]
  have hA := (norm_hilbertTrace_rawHeatChainS_le hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
    (by norm_num : (0 : ℝ) < 2) hs (Function.update X i A) hu hsum).1
  have hB := (norm_hilbertTrace_rawHeatChainS_le hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
    (by norm_num : (0 : ℝ) < 2) hs (Function.update X i B) hu hsum).1
  rw [rawHeatChainS_def, rawHeatChain_update_add, ← rawHeatChainS_def, ← rawHeatChainS_def,
    hilbertTrace_add hA hB]

/-- Multilinearity of `shiftBracket`: scalar homogeneity in one slot. -/
theorem shiftBracket_update_smul {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (δ : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (c : ℂ) (A : H →L[ℂ] H) :
    shiftBracket hD hcomp hV s t (Function.update X i (c • A)) δ =
      c * shiftBracket hD hcomp hV s t (Function.update X i A) δ := by
  rw [shiftBracket_def, shiftBracket_def, ← simplexIntegral_const_mul]
  refine simplexIntegral_congr zero_le_one fun σ _ ↦ ?_
  rw [rawHeatChainS_def, rawHeatChain_update_smul, ← rawHeatChainS_def, hilbertTrace_smul]

/-- Cyclic invariance of `shiftBracket` under powers of `finRotate`. -/
theorem shiftBracket_comp_finRotate_pow {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (k : ℕ) :
    shiftBracket hD hcomp hV s t
        (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm _) i))
        (fun i ↦ δ ((finRotate (m + 1) ^ k : Equiv.Perm _) i)) =
      shiftBracket hD hcomp hV s t X δ := by
  obtain ⟨hfin', hsumm'⟩ :=
    perturbEig_summable hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV s
  have hcont := continuousOn_shiftBracket_integrand hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht
    (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm _) i))
    (δ := fun i ↦ δ ((finRotate (m + 1) ^ k : Equiv.Perm _) i)) (fun i ↦ hδ _)
  rw [shiftBracket_def, shiftBracket_def,
    ← simplexIntegral_comp_finRotate_pow zero_le_one k hcont]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  have hu : ∀ i, 0 ≤ t * σ i + δ i := fun i ↦ add_nonneg (mul_nonneg ht.le (hσ'.1 i)) (hδ i)
  have hsum : 0 < ∑ i, (t * σ i + δ i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hσ'.2, mul_one]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hδ i]
  simpa only [rawHeatChainS_def, Function.comp_apply] using
    rawHeatChain_hilbertTrace_finRotate_pow (perturbBasis hD hcomp hV s)
      (perturbEig hD hcomp hV s) hfin' (by linarith : 0 ≤ s₀ + 2) hsumm' X hu hsum k

/-- Cyclic invariance of `shiftDiracBracket` under powers of `finRotate`. -/
theorem shiftDiracBracket_comp_finRotate_pow {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 ≤ t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i)
    (j : Fin (m + 1)) (k : ℕ) :
    shiftDiracBracket hD hcomp hV s t
        (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm _) i))
        (fun i ↦ δ ((finRotate (m + 1) ^ k : Equiv.Perm _) i))
        ((finRotate (m + 1) ^ k : Equiv.Perm _).symm j) =
      shiftDiracBracket hD hcomp hV s t X δ j := by
  set ρ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ k
  have hcont : ContinuousOn (fun σ ↦ hilbertTrace (rawHeatChainSlotS hD hcomp hV s
      (fun i ↦ X (ρ i)) (fun i ↦ t * σ i + δ (ρ i)) (ρ.symm j)
      (diracHeatS hD hcomp hV s (t * σ (ρ.symm j) + δ (ρ (ρ.symm j)))))) (simplexSet m 1) := by
    have hmap : Continuous (fun σ : Fin (m + 1) → ℝ ↦ (s, fun i ↦ t * σ i + δ (ρ i))) :=
      continuous_const.prodMk (continuous_pi fun i ↦
        (continuous_const.mul (continuous_apply i)).add continuous_const)
    exact (continuousOn_hilbertTrace_rawHeatChainSlotS_diracHeatS hD hcomp b₀ lam₀ heig₀ hfin
      hs₀ hsumm hV (fun i ↦ X (ρ i)) (ρ.symm j)).comp (hmap.continuousOn (s := simplexSet m 1))
      fun σ hσ ↦
        ⟨trivial, fun i ↦ by linarith [mul_nonneg ht ((mem_simplexSet.mp hσ).1 i), hδ (ρ i)]⟩
  rw [shiftDiracBracket_def, shiftDiracBracket_def,
    ← simplexIntegral_comp_finRotate_pow zero_le_one k hcont]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  have hj_pos : 0 < t * σ j + δ j := by linarith [mul_nonneg ht (hσ'.1 j), hδ j]
  have hM : IsTraceClass (diracHeatS hD hcomp hV s (t * σ j + δ j)) :=
    (uniform_nuclearENorm_diracHeatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs hj_pos).1
  simpa only [ρ, rawHeatChainSlotS_def, Function.comp_apply, Equiv.apply_symm_apply] using
    rawHeatChainSlot_hilbertTrace_finRotate_pow (perturbBasis hD hcomp hV s)
      (perturbEig hD hcomp hV s) X (fun i ↦ t * σ i + δ i) j hM k

/-! ### 2. Shortcut 2: `ε → 0⁺` Continuity and Dominated Convergence for Boundary Terms -/

/-- Exact `(m + 2)`-slot representation of `update X (Fin.last m) (X last * H_s(a) * A)` inside
`rawHeatChainS`. -/
theorem rawHeatChainS_update_last_mul_heatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (A : H →L[ℂ] H) (a : ℝ) :
    rawHeatChainS hD hcomp hV s
        (Function.update X (Fin.last m) (X (Fin.last m) * heatS hD hcomp hV s a * A)) u =
      rawHeatChainS hD hcomp hV s (Fin.snoc X A)
        (Fin.snoc (Fin.snoc (fun i : Fin m ↦ u i.castSucc) a) (u (Fin.last m))) := by
  cases m with
  | zero =>
      rw [rawHeatChainS_succ, rawHeatChainS_zero, rawHeatChainS_zero]
      simp [Fin.snoc, mul_assoc]
  | succ m =>
      rw [rawHeatChainS_succ, rawHeatChainS_succ, rawHeatChainS_succ]
      have hX1 : (fun i : Fin (m + 1) ↦ Function.update X (Fin.last (m + 1))
          (X (Fin.last (m + 1)) * heatS hD hcomp hV s a * A) i.castSucc) =
          fun i ↦ X i.castSucc :=
        funext fun i ↦ Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
      have hX2 : (fun i : Fin (m + 1) ↦ (Fin.snoc (α := fun _ ↦ H →L[ℂ] H) X A)
          i.castSucc.castSucc) = fun i ↦ X i.castSucc :=
        funext fun i ↦ by simp
      have hu2 : (fun i : Fin (m + 1) ↦
          (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (fun k : Fin (m + 1) ↦ u k.castSucc) a)
            (u (Fin.last (m + 1)))) i.castSucc.castSucc) = fun i ↦ u i.castSucc :=
        funext fun i ↦ by simp
      have hsnoc1 : Fin.snoc (α := fun _ ↦ H →L[ℂ] H) X A (Fin.last (m + 1)).castSucc =
          X (Fin.last (m + 1)) := by simp
      have hsnoc2 : Fin.snoc (α := fun _ ↦ H →L[ℂ] H) X A (Fin.last (m + 2)) = A := by simp
      have hsnocu1 : (Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.snoc (fun k : Fin (m + 1) ↦ u k.castSucc) a) (u (Fin.last (m + 1))))
          (Fin.last (m + 1)).castSucc = a := by simp
      have hsnocu2 : (Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.snoc (fun k : Fin (m + 1) ↦ u k.castSucc) a) (u (Fin.last (m + 1))))
          (Fin.last (m + 2)) = u (Fin.last (m + 1)) := by simp
      rw [hX1, Function.update_self, hX2, hu2, hsnoc1, hsnoc2, hsnocu1, hsnocu2]
      noncomm_ring

/-- Exact `(m + 2)`-slot representation of `update X 0 (A * H_s(a) * X 0)` inside
`rawHeatChainS`. -/
theorem rawHeatChainS_update_zero_mul_heatS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (A : H →L[ℂ] H) (a : ℝ) :
    rawHeatChainS hD hcomp hV s
        (Function.update X 0 (A * heatS hD hcomp hV s a * X 0)) u =
      rawHeatChainS hD hcomp hV s (Fin.cons A X) (Fin.cons a u) := by
  rw [rawHeatChainS_def, rawHeatChainS_def, rawHeatChain_eq_head_mul_tail]
  simp only [Fin.cons_zero, Fin.cons_succ]
  cases m with
  | zero =>
      rw [rawHeatChain_zero, rawHeatChain_zero, Function.update_self, heatS_def, mul_assoc]
  | succ m =>
      rw [rawHeatChain_eq_head_mul_tail, rawHeatChain_eq_head_mul_tail, Function.update_self]
      have hX : (fun i : Fin (m + 1) ↦
          Function.update X 0 (A * heatS hD hcomp hV s a * X 0) i.succ) = fun i ↦ X i.succ :=
        funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [hX, heatS_def]
      noncomm_ring

/-- Pointwise `ε → 0⁺` convergence of `shiftBracket s t X (fun i ↦ c i * ε)` to
`shiftBracket s t X 0`. -/
theorem tendsto_shiftBracket_linear_nhdsGT_zero {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (_hs : |s| ≤ 2) (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {c : Fin (m + 1) → ℝ} (hc : ∀ i, 0 ≤ c i) :
    Tendsto (fun ε ↦ shiftBracket hD hcomp hV s t X (fun i ↦ c i * ε)) (𝓝[>] 0)
      (𝓝 (shiftBracket hD hcomp hV s t X 0)) := by
  obtain ⟨hfin', hsumm'⟩ :=
    perturbEig_summable hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV s
  have htr := continuousOn_rawHeatChainTrace (perturbBasis hD hcomp hV s)
    (perturbEig hD hcomp hV s) hfin' (by linarith : 0 ≤ s₀ + 2) hsumm' X
  let S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ simplexSet m 1
  have hmap : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ fun i ↦ t * p.2 i + c i * p.1) :=
    continuous_pi fun i ↦
      (continuous_const.mul ((continuous_apply i).comp continuous_snd)).add
        (continuous_const.mul continuous_fst)
  have hcont : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
      hilbertTrace (rawHeatChainS hD hcomp hV s X (fun i ↦ t * p.2 i + c i * p.1))) S := by
    refine (htr.comp (hmap.continuousOn (s := S)) fun p (hp : p ∈ S) ↦ ?_).congr fun p _ ↦ by
      rw [rawHeatChainS_def]; rfl
    have hσ := mem_simplexSet.mp hp.2
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ht.le (hσ.1 i)) (mul_nonneg (hc i) hp.1.1), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hσ.2, mul_one]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hc i) hp.1.1]
  have hc_eps := continuousOn_simplexIntegral_fixed (S := Set.Icc (0 : ℝ) 1)
    (F := fun ε σ ↦ hilbertTrace (rawHeatChainS hD hcomp hV s X (fun i ↦ t * σ i + c i * ε)))
    zero_le_one hcont
  have h0 : shiftBracket hD hcomp hV s t X (fun i ↦ c i * 0) =
      shiftBracket hD hcomp hV s t X 0 := by
    simp only [mul_zero, shiftBracket_zero_shift]
  rw [← h0]
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self
  exact (hc_eps 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)

/-- Pointwise `ε → 0⁺` convergence of a right-multiplied boundary bracket
`shiftBracket s t (update X j (X j * H_s(c_L * ε) * A)) (fun i ↦ c i * ε)`. -/
theorem tendsto_shiftBracket_mul_right_nhdsGT_zero {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (A : H →L[ℂ] H)
    {c : Fin (m + 1) → ℝ} (hc : ∀ i, 0 ≤ c i) {cL : ℝ} (hcL : 0 ≤ cL) :
    Tendsto (fun ε ↦ shiftBracket hD hcomp hV s t
        (Function.update X j (X j * heatS hD hcomp hV s (cL * ε) * A)) (fun i ↦ c i * ε))
      (𝓝[>] 0) (𝓝 (shiftBracket hD hcomp hV s t (Function.update X j (X j * A)) 0)) := by
  set ρ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ (j.val + 1)
  have hρ_last : ρ (Fin.last m) = j := by
    ext
    have hval := val_finRotate_pow (Nat.succ_pos m) (j.val + 1) (Fin.last m)
    change (ρ (Fin.last m)).val = j.val
    rw [hval, Fin.val_last]
    have hmod : (m + (j.val + 1)) % (m + 1) = j.val % (m + 1) := by
      have : m + (j.val + 1) = j.val + (m + 1) := by omega
      rw [this, Nat.add_mod_right]
    rw [hmod, Nat.mod_eq_of_lt j.isLt]
  have hrot_eq : ∀ ε ≥ 0,
      shiftBracket hD hcomp hV s t
          (Function.update X j (X j * heatS hD hcomp hV s (cL * ε) * A)) (fun i ↦ c i * ε) =
        shiftBracket hD hcomp hV s t
          (Function.update (fun i ↦ X (ρ i)) (Fin.last m)
            ((X (ρ (Fin.last m))) * heatS hD hcomp hV s (cL * ε) * A))
          (fun i ↦ c (ρ i) * ε) := by
    intro ε hε
    rw [← shiftBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht _
      (fun i ↦ mul_nonneg (hc i) hε) (j.val + 1)]
    congr 1
    funext i
    by_cases hi : i = Fin.last m
    · subst hi; rw [hρ_last, Function.update_self, Function.update_self]
    · have hne : ρ i ≠ j := fun h ↦ hi (ρ.injective (h.trans hρ_last.symm))
      rw [Function.update_of_ne hne, Function.update_of_ne hi]
  have hrot0 : shiftBracket hD hcomp hV s t (Function.update X j (X j * A)) 0 =
      shiftBracket hD hcomp hV s t
        (Function.update (fun i ↦ X (ρ i)) (Fin.last m) (X (ρ (Fin.last m)) * A)) 0 := by
    have h := hrot_eq 0 le_rfl
    simpa only [mul_zero, heatS_zero_time, mul_one, shiftBracket_zero_shift] using h
  rw [hrot0]
  refine Tendsto.congr' (f₁ := fun ε ↦ shiftBracket hD hcomp hV s t
      (Function.update (fun i ↦ X (ρ i)) (Fin.last m)
        (X (ρ (Fin.last m)) * heatS hD hcomp hV s (cL * ε) * A))
      (fun i ↦ c (ρ i) * ε)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hrot_eq ε (le_of_lt hε)).symm
  · set Y : Fin (m + 1) → (H →L[ℂ] H) := fun i ↦ X (ρ i)
    set d : Fin (m + 1) → ℝ := fun i ↦ c (ρ i)
    obtain ⟨hfin', hsumm'⟩ :=
      perturbEig_summable hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV s
    have htr := continuousOn_rawHeatChainTrace (perturbBasis hD hcomp hV s)
      (perturbEig hD hcomp hV s) hfin' (by linarith : 0 ≤ s₀ + 2) hsumm' (Fin.snoc Y A)
    let S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ simplexSet m 1
    let uMap : ℝ × (Fin (m + 1) → ℝ) → Fin (m + 2) → ℝ := fun p ↦
      Fin.snoc (Fin.snoc (fun i : Fin m ↦ t * p.2 i.castSucc + d i.castSucc * p.1) (cL * p.1))
        (t * p.2 (Fin.last m) + d (Fin.last m) * p.1)
    have hmap : Continuous uMap :=
      continuous_snoc (continuous_snoc (continuous_pi fun i ↦
        (continuous_const.mul ((continuous_apply i.castSucc).comp continuous_snd)).add
          (continuous_const.mul continuous_fst)) (continuous_const.mul continuous_fst))
        ((continuous_const.mul ((continuous_apply (Fin.last m)).comp continuous_snd)).add
          (continuous_const.mul continuous_fst))
    have hcont : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        hilbertTrace (rawHeatChainS hD hcomp hV s
          (Function.update Y (Fin.last m) (Y (Fin.last m) * heatS hD hcomp hV s (cL * p.1) * A))
          (fun i ↦ t * p.2 i + d i * p.1))) S := by
      refine (htr.comp (hmap.continuousOn (s := S)) fun p (hp : p ∈ S) ↦ ?_).congr fun p _ ↦ by
        rw [rawHeatChainS_update_last_mul_heatS, rawHeatChainS_def]; rfl
      have hσ := mem_simplexSet.mp hp.2
      refine ⟨fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun i'' ↦ ?_) i') i
        · simp only [uMap, Fin.snoc_last]
          exact add_nonneg (mul_nonneg ht.le (hσ.1 _)) (mul_nonneg (hc _) hp.1.1)
        · simp only [uMap, Fin.snoc_castSucc, Fin.snoc_last]
          exact mul_nonneg hcL hp.1.1
        · simp only [uMap, Fin.snoc_castSucc]
          exact add_nonneg (mul_nonneg ht.le (hσ.1 _)) (mul_nonneg (hc _) hp.1.1)
      · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [uMap, Fin.snoc_last, Fin.snoc_castSucc]
        have hsum_σ : (∑ i : Fin m, (t * p.2 i.castSucc + d i.castSucc * p.1)) +
            (t * p.2 (Fin.last m) + d (Fin.last m) * p.1) = t + ∑ i, d i * p.1 := by
          rw [← Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ t * p.2 i + d i * p.1),
            Finset.sum_add_distrib, ← Finset.mul_sum, hσ.2, mul_one]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hc (ρ i)) hp.1.1,
          mul_nonneg hcL hp.1.1]
    have hc_eps := continuousOn_simplexIntegral_fixed (S := Set.Icc (0 : ℝ) 1)
      (F := fun ε σ ↦ hilbertTrace (rawHeatChainS hD hcomp hV s
        (Function.update Y (Fin.last m) (Y (Fin.last m) * heatS hD hcomp hV s (cL * ε) * A))
        (fun i ↦ t * σ i + d i * ε)))
      zero_le_one hcont
    have h0 : shiftBracket hD hcomp hV s t
        (Function.update Y (Fin.last m) (Y (Fin.last m) * heatS hD hcomp hV s (cL * 0) * A))
        (fun i ↦ d i * 0) =
        shiftBracket hD hcomp hV s t (Function.update Y (Fin.last m) (Y (Fin.last m) * A)) 0 := by
      simp only [mul_zero, heatS_zero_time, mul_one, shiftBracket_zero_shift]
    rw [← h0]
    have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self
    exact (hc_eps 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)

/-- Pointwise `ε → 0⁺` convergence of a left-multiplied boundary bracket
`shiftBracket s t (update X j (A * H_s(c_R * ε) * X j)) (fun i ↦ c i * ε)`. -/
theorem tendsto_shiftBracket_mul_left_nhdsGT_zero {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (A : H →L[ℂ] H)
    {c : Fin (m + 1) → ℝ} (hc : ∀ i, 0 ≤ c i) {cR : ℝ} (hcR : 0 ≤ cR) :
    Tendsto (fun ε ↦ shiftBracket hD hcomp hV s t
        (Function.update X j (A * heatS hD hcomp hV s (cR * ε) * X j)) (fun i ↦ c i * ε))
      (𝓝[>] 0) (𝓝 (shiftBracket hD hcomp hV s t (Function.update X j (A * X j)) 0)) := by
  set ρ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ j.val
  have hρ_zero : ρ 0 = j := by
    ext
    have hval := val_finRotate_pow (Nat.succ_pos m) j.val (0 : Fin (m + 1))
    change (ρ 0).val = j.val
    rw [hval, Fin.val_zero, zero_add, Nat.mod_eq_of_lt j.isLt]
  have hrot_eq : ∀ ε ≥ 0,
      shiftBracket hD hcomp hV s t
          (Function.update X j (A * heatS hD hcomp hV s (cR * ε) * X j)) (fun i ↦ c i * ε) =
        shiftBracket hD hcomp hV s t
          (Function.update (fun i ↦ X (ρ i)) 0
            (A * heatS hD hcomp hV s (cR * ε) * X (ρ 0)))
          (fun i ↦ c (ρ i) * ε) := by
    intro ε hε
    rw [← shiftBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht _
      (fun i ↦ mul_nonneg (hc i) hε) j.val]
    congr 1
    funext i
    by_cases hi : i = 0
    · subst hi; rw [hρ_zero, Function.update_self, Function.update_self]
    · have hne : ρ i ≠ j := fun h ↦ hi (ρ.injective (h.trans hρ_zero.symm))
      rw [Function.update_of_ne hne, Function.update_of_ne hi]
  have hrot0 : shiftBracket hD hcomp hV s t (Function.update X j (A * X j)) 0 =
      shiftBracket hD hcomp hV s t
        (Function.update (fun i ↦ X (ρ i)) 0 (A * X (ρ 0))) 0 := by
    have h := hrot_eq 0 le_rfl
    simpa only [mul_zero, heatS_zero_time, mul_one, shiftBracket_zero_shift] using h
  rw [hrot0]
  refine Tendsto.congr' (f₁ := fun ε ↦ shiftBracket hD hcomp hV s t
      (Function.update (fun i ↦ X (ρ i)) 0
        (A * heatS hD hcomp hV s (cR * ε) * X (ρ 0)))
      (fun i ↦ c (ρ i) * ε)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hrot_eq ε (le_of_lt hε)).symm
  · set Y : Fin (m + 1) → (H →L[ℂ] H) := fun i ↦ X (ρ i)
    set d : Fin (m + 1) → ℝ := fun i ↦ c (ρ i)
    obtain ⟨hfin', hsumm'⟩ :=
      perturbEig_summable hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV s
    have htr := continuousOn_rawHeatChainTrace (perturbBasis hD hcomp hV s)
      (perturbEig hD hcomp hV s) hfin' (by linarith : 0 ≤ s₀ + 2) hsumm' (Fin.cons A Y)
    let S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ simplexSet m 1
    let uMap : ℝ × (Fin (m + 1) → ℝ) → Fin (m + 2) → ℝ := fun p ↦
      Fin.cons (cR * p.1) (fun i ↦ t * p.2 i + d i * p.1)
    have hmap : Continuous uMap :=
      continuous_pi fun i ↦ Fin.cases (continuous_const.mul continuous_fst)
        (fun k ↦ (continuous_const.mul ((continuous_apply k).comp continuous_snd)).add
          (continuous_const.mul continuous_fst)) i
    have hcont : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        hilbertTrace (rawHeatChainS hD hcomp hV s
          (Function.update Y 0 (A * heatS hD hcomp hV s (cR * p.1) * Y 0))
          (fun i ↦ t * p.2 i + d i * p.1))) S := by
      refine (htr.comp (hmap.continuousOn (s := S)) fun p (hp : p ∈ S) ↦ ?_).congr fun p _ ↦ by
        rw [rawHeatChainS_update_zero_mul_heatS, rawHeatChainS_def]; rfl
      have hσ := mem_simplexSet.mp hp.2
      refine ⟨fun i ↦ Fin.cases (mul_nonneg hcR hp.1.1)
        (fun k ↦ add_nonneg (mul_nonneg ht.le (hσ.1 k)) (mul_nonneg (hc _) hp.1.1)) i, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [uMap, Fin.cons_zero, Fin.cons_succ]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hσ.2, mul_one]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hc (ρ i)) hp.1.1,
        mul_nonneg hcR hp.1.1]
    have hc_eps := continuousOn_simplexIntegral_fixed (S := Set.Icc (0 : ℝ) 1)
      (F := fun ε σ ↦ hilbertTrace (rawHeatChainS hD hcomp hV s
        (Function.update Y 0 (A * heatS hD hcomp hV s (cR * ε) * Y 0))
        (fun i ↦ t * σ i + d i * ε)))
      zero_le_one hcont
    have h0 : shiftBracket hD hcomp hV s t
        (Function.update Y 0 (A * heatS hD hcomp hV s (cR * 0) * Y 0))
        (fun i ↦ d i * 0) =
        shiftBracket hD hcomp hV s t (Function.update Y 0 (A * Y 0)) 0 := by
      simp only [mul_zero, heatS_zero_time, mul_one, shiftBracket_zero_shift]
    rw [← h0]
    have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self
    exact (hc_eps 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)

private lemma tendsto_intervalIntegral_mul_of_bound {w : ℝ → ℂ} {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (hw : ContinuousOn w (Set.Icc 0 1)) (M0 : ℝ)
    (hcont : ∀ ε > 0, ContinuousOn (f ε) (Set.Icc 0 1))
    (hbd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f ε s‖ ≤ M0)
    (hpt : ∀ s ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun ε ↦ f ε s) (𝓝[>] 0) (𝓝 (g s))) :
    Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..1, w s * f ε s)
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1, w s * g s)) := by
  obtain ⟨Cw, hCw⟩ := (isCompact_Icc.image_of_continuousOn hw.norm).bddAbove
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ max Cw 0 * M0) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((hw.mul (hcont ε hε)).mono
      (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
      ).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
    rw [norm_mul]
    exact mul_le_mul ((hCw ⟨s, hs_icc, rfl⟩).trans (le_max_left _ _))
      (hbd ε hε s hs_icc) (norm_nonneg _) (le_max_right _ _)
  · refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact tendsto_const_nhds.mul (hpt s hs)

omit [CompleteSpace H] in
private lemma prod_norm_update_le {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1))
    (T : H →L[ℂ] H) {C : ℝ} (hT : ‖T‖ ≤ ‖X j‖ * C) :
    (∏ i : Fin (m + 1), ‖Function.update X j T i‖) ≤ (∏ i : Fin (m + 1), ‖X i‖) * C := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
    show (∏ i : Fin (m + 1), ‖X i‖) * C = (‖X j‖ * C) * ∏ i ∈ Finset.univ.erase j, ‖X i‖ by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]; ring]
  have herase : (∏ i ∈ Finset.univ.erase j, ‖Function.update X j T i‖) =
      ∏ i ∈ Finset.univ.erase j, ‖X i‖ :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [herase]
  exact mul_le_mul_of_nonneg_right hT (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Dominated convergence over `s ∈ [0, 1]` for weighted `shiftBracket` with linear shifts. -/
theorem tendsto_intervalIntegral_shiftBracket_linear {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {c : Fin (m + 1) → ℝ} (hc : ∀ i, 0 < c i)
    {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..1, w s * shiftBracket hD hcomp hV s t X (fun i ↦ c i * ε))
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1, w s * shiftBracket hD hcomp hV s t X 0)) := by
  set q₀ : ℝ := s₀ / 2 + 1
  set B : ℝ := shiftBracketBase lam₀ hfin s₀ V
  have hB_nn : 0 ≤ B := shiftBracketBase_nonneg lam₀ hfin s₀ V
  set M0 : ℝ := 1 / (m.factorial : ℝ) * ((∏ i : Fin (m + 1), ‖X i‖) *
    ((1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp (t + ∑ i, c i) *
      (t / ((m + 1 : ℕ) : ℝ)) ^ (-q₀)))
  refine tendsto_intervalIntegral_mul_of_bound hw M0 ?_ ?_ ?_
  · intro ε hε
    exact (continuousOn_shiftBracket hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV ht.le X
      (fun i ↦ mul_pos (hc i) hε)).mono
      (Set.Icc_subset_Icc (by norm_num : (-2 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 2))
  · intro ε hε s hs
    have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hb := norm_shiftBracket_le hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs2 ht X
      (fun i ↦ mul_nonneg (hc i).le hε.1.le)
    have hsum_le : ∑ i, c i * ε ≤ ∑ i, c i :=
      Finset.sum_le_sum fun i _ ↦ by nlinarith [hc i, hε.2]
    refine hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
      (by positivity)
  · intro s hs
    have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact tendsto_shiftBracket_linear_nhdsGT_zero hD hcomp b₀ lam₀ heig₀
      hfin hs₀ hsumm hV hs2 ht X (fun i ↦ (hc i).le)

/-- Dominated convergence over `s ∈ [0, 1]` for weighted right-multiplied boundary brackets. -/
theorem tendsto_intervalIntegral_shiftBracket_mul_right {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (A : H →L[ℂ] H)
    {c : Fin (m + 1) → ℝ} (hc : ∀ i, 0 < c i) {cL : ℝ} (hcL : 0 < cL)
    {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..1, w s * shiftBracket hD hcomp hV s t
        (Function.update X j (X j * heatS hD hcomp hV s (cL * ε) * A)) (fun i ↦ c i * ε))
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1,
        w s * shiftBracket hD hcomp hV s t (Function.update X j (X j * A)) 0)) := by
  set q₀ : ℝ := s₀ / 2 + 1
  set B : ℝ := shiftBracketBase lam₀ hfin s₀ V
  have hB_nn : 0 ≤ B := shiftBracketBase_nonneg lam₀ hfin s₀ V
  set Pbd : ℝ := (∏ i : Fin (m + 1), ‖X i‖) * ‖A‖
  set M0 : ℝ := 1 / (m.factorial : ℝ) * (Pbd * ((1 + ((Nat.ceil q₀).factorial : ℝ)) * B *
    Real.exp (t + ∑ i, c i) * (t / ((m + 1 : ℕ) : ℝ)) ^ (-q₀)))
  have hPbd_nn : 0 ≤ Pbd := mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  refine tendsto_intervalIntegral_mul_of_bound hw M0 ?_ ?_ ?_
  · intro ε hε
    set ρ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ (j.val + 1)
    have hρ_last : ρ (Fin.last m) = j := by
      ext
      have hval := val_finRotate_pow (Nat.succ_pos m) (j.val + 1) (Fin.last m)
      change (ρ (Fin.last m)).val = j.val
      rw [hval, Fin.val_last]
      have hmod : (m + (j.val + 1)) % (m + 1) = j.val % (m + 1) := by
        have : m + (j.val + 1) = j.val + (m + 1) := by omega
        rw [this, Nat.add_mod_right]
      rw [hmod, Nat.mod_eq_of_lt j.isLt]
    set Y : Fin (m + 1) → (H →L[ℂ] H) := fun i ↦ X (ρ i)
    set d : Fin (m + 1) → ℝ := fun i ↦ c (ρ i) * ε
    have hd_pos : ∀ i, 0 < d i := fun i ↦ mul_pos (hc (ρ i)) hε
    let S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ simplexSet m 1
    let uMap : ℝ × (Fin (m + 1) → ℝ) → ℝ × (Fin (m + 2) → ℝ) := fun p ↦
      (p.1, Fin.snoc (Fin.snoc (fun i : Fin m ↦ t * p.2 i.castSucc + d i.castSucc) (cL * ε))
        (t * p.2 (Fin.last m) + d (Fin.last m)))
    have hmap : Continuous uMap :=
      continuous_fst.prodMk (continuous_snoc (continuous_snoc (continuous_pi fun i ↦
        (continuous_const.mul ((continuous_apply i.castSucc).comp continuous_snd)).add
          continuous_const) continuous_const)
        ((continuous_const.mul ((continuous_apply (Fin.last m)).comp continuous_snd)).add
          continuous_const))
    have hhc : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        hilbertTrace (rawHeatChainS hD hcomp hV p.1 (Fin.snoc Y A) (uMap p).2)) S :=
      (continuousOn_hilbertTrace_rawHeatChainS hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
        (Fin.snoc Y A)).comp (hmap.continuousOn (s := S)) fun p (hp : p ∈ S) ↦ by
          refine ⟨trivial, fun i ↦ ?_⟩
          have hσ := (mem_simplexSet.mp hp.2).1
          refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun i'' ↦ ?_) i') i
          · simp only [uMap, Fin.snoc_last]
            linarith [mul_nonneg ht.le (hσ (Fin.last m)), hd_pos (Fin.last m)]
          · simp only [uMap, Fin.snoc_castSucc, Fin.snoc_last]; exact mul_pos hcL hε
          · simp only [uMap, Fin.snoc_castSucc]
            linarith [mul_nonneg ht.le (hσ i''.castSucc), hd_pos i''.castSucc]
    refine (continuousOn_simplexIntegral_fixed (S := Set.Icc (0 : ℝ) 1)
      (F := fun s σ ↦ hilbertTrace (rawHeatChainS hD hcomp hV s (Fin.snoc Y A) (uMap (s, σ)).2))
      zero_le_one hhc).congr fun s hs ↦ ?_
    have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← shiftBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs2 ht _
      (fun i ↦ mul_nonneg (hc i).le hε.le) (j.val + 1)]
    have hupd : (fun i ↦ Function.update X j
        (X j * heatS hD hcomp hV s (cL * ε) * A) (ρ i)) =
        Function.update Y (Fin.last m) (Y (Fin.last m) * heatS hD hcomp hV s (cL * ε) * A) := by
      funext i
      by_cases hi : i = Fin.last m
      · subst hi; simp [Y, hρ_last]
      · have hne : ρ i ≠ j := fun h ↦ hi (ρ.injective (h.trans hρ_last.symm))
        simp [Y, hi, hne]
    rw [hupd, shiftBracket_def]
    refine simplexIntegral_congr zero_le_one fun σ _ ↦ ?_
    rw [rawHeatChainS_update_last_mul_heatS]
  · intro ε hε s hs
    have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hb := norm_shiftBracket_le hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs2 ht
      (Function.update X j (X j * heatS hD hcomp hV s (cL * ε) * A))
      (fun i ↦ mul_nonneg (hc i).le hε.1.le)
    have hprod_le := prod_norm_update_le X j (X j * heatS hD hcomp hV s (cL * ε) * A) (C := ‖A‖) <|
      calc ‖X j * heatS hD hcomp hV s (cL * ε) * A‖
          ≤ ‖X j‖ * ‖heatS hD hcomp hV s (cL * ε)‖ * ‖A‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖X j‖ * 1 * ‖A‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_heatS_le_one hD hcomp hV s _) (norm_nonneg _))
            (norm_nonneg _)
        _ = ‖X j‖ * ‖A‖ := by rw [mul_one]
    have hsum_le : ∑ i, c i * ε ≤ ∑ i, c i :=
      Finset.sum_le_sum fun i _ ↦ by nlinarith [hc i, hε.2]
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul hprod_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
      (by positivity)) (by positivity) hPbd_nn
  · intro s hs
    have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact tendsto_shiftBracket_mul_right_nhdsGT_zero hD hcomp b₀ lam₀ heig₀
      hfin hs₀ hsumm hV hs2 ht X j A (fun i ↦ (hc i).le) hcL.le

/-- Dominated convergence over `s ∈ [0, 1]` for weighted left-multiplied boundary brackets. -/
theorem tendsto_intervalIntegral_shiftBracket_mul_left {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (A : H →L[ℂ] H)
    {c : Fin (m + 1) → ℝ} (hc : ∀ i, 0 < c i) {cR : ℝ} (hcR : 0 < cR)
    {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..1, w s * shiftBracket hD hcomp hV s t
        (Function.update X j (A * heatS hD hcomp hV s (cR * ε) * X j)) (fun i ↦ c i * ε))
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1,
        w s * shiftBracket hD hcomp hV s t (Function.update X j (A * X j)) 0)) := by
  set q₀ : ℝ := s₀ / 2 + 1
  set B : ℝ := shiftBracketBase lam₀ hfin s₀ V
  have hB_nn : 0 ≤ B := shiftBracketBase_nonneg lam₀ hfin s₀ V
  set Pbd : ℝ := (∏ i : Fin (m + 1), ‖X i‖) * ‖A‖
  set M0 : ℝ := 1 / (m.factorial : ℝ) * (Pbd * ((1 + ((Nat.ceil q₀).factorial : ℝ)) * B *
    Real.exp (t + ∑ i, c i) * (t / ((m + 1 : ℕ) : ℝ)) ^ (-q₀)))
  have hPbd_nn : 0 ≤ Pbd := mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  refine tendsto_intervalIntegral_mul_of_bound hw M0 ?_ ?_ ?_
  · intro ε hε
    set ρ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ j.val
    have hρ_zero : ρ 0 = j := by
      ext
      have hval := val_finRotate_pow (Nat.succ_pos m) j.val (0 : Fin (m + 1))
      change (ρ 0).val = j.val
      rw [hval, Fin.val_zero, zero_add, Nat.mod_eq_of_lt j.isLt]
    set Y : Fin (m + 1) → (H →L[ℂ] H) := fun i ↦ X (ρ i)
    set d : Fin (m + 1) → ℝ := fun i ↦ c (ρ i) * ε
    have hd_pos : ∀ i, 0 < d i := fun i ↦ mul_pos (hc (ρ i)) hε
    let S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ simplexSet m 1
    let uMap : ℝ × (Fin (m + 1) → ℝ) → ℝ × (Fin (m + 2) → ℝ) := fun p ↦
      (p.1, Fin.cons (cR * ε) (fun i ↦ t * p.2 i + d i))
    have hmap : Continuous uMap :=
      continuous_fst.prodMk (continuous_pi fun i ↦ Fin.cases continuous_const
        (fun k ↦ (continuous_const.mul ((continuous_apply k).comp continuous_snd)).add
          continuous_const) i)
    have hhc : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        hilbertTrace (rawHeatChainS hD hcomp hV p.1 (Fin.cons A Y) (uMap p).2)) S :=
      (continuousOn_hilbertTrace_rawHeatChainS hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
        (Fin.cons A Y)).comp (hmap.continuousOn (s := S)) fun p (hp : p ∈ S) ↦ by
          refine ⟨trivial, fun i ↦ ?_⟩
          have hσ := (mem_simplexSet.mp hp.2).1
          refine Fin.cases (mul_pos hcR hε) (fun k ↦ ?_) i
          simp only [uMap, Fin.cons_succ]; linarith [mul_nonneg ht.le (hσ k), hd_pos k]
    refine (continuousOn_simplexIntegral_fixed (S := Set.Icc (0 : ℝ) 1)
      (F := fun s σ ↦ hilbertTrace (rawHeatChainS hD hcomp hV s (Fin.cons A Y) (uMap (s, σ)).2))
      zero_le_one hhc).congr fun s hs ↦ ?_
    have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← shiftBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs2 ht _
      (fun i ↦ mul_nonneg (hc i).le hε.le) j.val]
    have hupd : (fun i ↦ Function.update X j
        (A * heatS hD hcomp hV s (cR * ε) * X j) (ρ i)) =
        Function.update Y 0 (A * heatS hD hcomp hV s (cR * ε) * Y 0) := by
      funext i
      by_cases hi : i = 0
      · subst hi; simp [Y, hρ_zero]
      · have hne : ρ i ≠ j := fun h ↦ hi (ρ.injective (h.trans hρ_zero.symm))
        simp [Y, hi, hne]
    rw [hupd, shiftBracket_def]
    refine simplexIntegral_congr zero_le_one fun σ _ ↦ ?_
    rw [rawHeatChainS_update_zero_mul_heatS]
  · intro ε hε s hs
    have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hb := norm_shiftBracket_le hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs2 ht
      (Function.update X j (A * heatS hD hcomp hV s (cR * ε) * X j))
      (fun i ↦ mul_nonneg (hc i).le hε.1.le)
    have hprod_le := prod_norm_update_le X j (A * heatS hD hcomp hV s (cR * ε) * X j) (C := ‖A‖) <|
      calc ‖A * heatS hD hcomp hV s (cR * ε) * X j‖
          ≤ ‖A‖ * ‖heatS hD hcomp hV s (cR * ε)‖ * ‖X j‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖A‖ * 1 * ‖X j‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_heatS_le_one hD hcomp hV s _) (norm_nonneg _))
            (norm_nonneg _)
        _ = ‖X j‖ * ‖A‖ := by ring
    have hsum_le : ∑ i, c i * ε ≤ ∑ i, c i :=
      Finset.sum_le_sum fun i _ ↦ by nlinarith [hc i, hε.2]
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul hprod_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
      (by positivity)) (by positivity) hPbd_nn
  · intro s hs
    have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact tendsto_shiftBracket_mul_left_nhdsGT_zero hD hcomp b₀ lam₀ heig₀
      hfin hs₀ hsumm hV hs2 ht X j A (fun i ↦ (hc i).le) hcR.le

end ShiftBracket

end ConnesMoscovici
end TauCeti
end
