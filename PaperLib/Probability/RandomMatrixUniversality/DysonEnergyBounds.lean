/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BeyDysonMoser

/-!
# High-Probability Adapted Martingales and Weighted `L¹` Evolution along `dysonChain`

This file combines the adapted martingale maximal inequalities (`DysonEnergy`), the unified
`C^{1,1}` semigroup expansion (`DysonCutoffs`), and the spatial drift-Itô inequalities
(`DysonCaccioppoli`, `DysonBump`, `DysonMoser`) into reusable high-probability evolution tools
for solutions `v_m = dysonProp (dysonRate ∘ z) h k₀ (k₀ + m) *ᵥ f₀` on `dysonChainMeasure N K`:

1. Adaptedness and measurability of `dysonChain`, `dysonProp`, `oscBounds`, and `oscHalfSet`,
   plus a trajectory operator-norm union bound and Doob `L²` maximal inequalities for the `O(h)`
   centered diagonal-square and off-diagonal fluctuation martingales.
2. Trajectory regularity predicate `dysonGoodTraj`, Weyl/Lipschitz step bounds, and the unified
   `C^{2,1}`-weight × `C^{1,1}`-test step expansion and martingale concentration
   (`sum_weight_test_step_expansion`, `prob_step_expansion_martingales_compl_le`).
3. High-probability two-sided weighted `L¹` energy evolution (`prob_energy1_bounds_compl_le`).
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate Topology
open scoped Matrix.Norms.L2Operator

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Adaptedness, measurability, and centered `O(h)` martingale bounds -/

section AdaptedAndMartingales

/-- `dysonChain δ (extendNoise g) x₀ n` depends only on coordinates `r.val < n` of `g`. -/
theorem dysonChain_adapted_fin {N K : ℕ} (δ : ℝ) (x₀ : Fin N → ℝ) (n : ℕ)
    {g₁ g₂ : Fin K → Fin N × Fin N → ℝ}
    (h12 : ∀ r : Fin K, r.val < n → g₁ r = g₂ r) :
    dysonChain δ (extendNoise g₁) x₀ n = dysonChain δ (extendNoise g₂) x₀ n := by
  refine dysonChain_congr_lt δ x₀ n fun r hr ↦ ?_
  by_cases hK : r < K
  · simp only [extendNoise_of_lt _ hK]; exact h12 ⟨r, hK⟩ hr
  · simp only [extendNoise_of_ge _ (not_lt.mp hK)]

/-- `dysonProp` with `dysonRate ∘ dysonChain` up to step `k₂ ≤ n + 1` depends only on coordinates
`r.val < n` of `g`. -/
theorem dysonProp_rate_adapted {N K : ℕ} (δ h : ℝ) (x₀ : Fin N → ℝ) (k₁ : ℕ) :
    ∀ (k₂ n : ℕ), k₁ ≤ k₂ → k₂ ≤ n + 1 →
      ∀ {g₁ g₂ : Fin K → Fin N × Fin N → ℝ},
        (∀ r : Fin K, r.val < n → g₁ r = g₂ r) →
        dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g₁) x₀ j)) h k₁ k₂ =
          dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g₂) x₀ j)) h k₁ k₂ := by
  intro k₂
  induction k₂ with
  | zero =>
    intro n hk12 _ g₁ g₂ _
    have hk0 : k₁ = 0 := Nat.le_zero.mp hk12
    subst hk0; rw [dysonProp_self, dysonProp_self]
  | succ m ih =>
    intro n hk12 hle g₁ g₂ h12
    rcases eq_or_lt_of_le hk12 with rfl | hlt
    · rw [dysonProp_self, dysonProp_self]
    · have hk : k₁ ≤ m := Nat.lt_succ_iff.mp hlt
      rw [dysonProp_succ_right _ h hk, dysonProp_succ_right _ h hk]
      have hz : dysonChain δ (extendNoise g₁) x₀ m = dysonChain δ (extendNoise g₂) x₀ m :=
        dysonChain_adapted_fin δ x₀ m fun r hr ↦ h12 r (by omega)
      rw [hz, ih n hk (by omega) h12]

/-- Convexity preservation for `dysonProp`: if `f x ∈ [lo, hi]` and `|f x| ≤ F` for all `x`,
then `(dysonProp B h k₁ k₂ *ᵥ f) x ∈ [lo, hi]` and `|(dysonProp B h k₁ k₂ *ᵥ f) x| ≤ F`. -/
theorem dysonProp_mulVec_mem_Icc_and_abs_le {N : ℕ} {B : ℕ → Fin N → Fin N → ℝ} {h lo hi F : ℝ}
    (hh : 0 ≤ h) (hB_nn : ∀ j u v, 0 ≤ B j u v) (k₁ k₂ : ℕ) {f : Fin N → ℝ}
    (hf_mem : ∀ x, f x ∈ Set.Icc lo hi) (hf_abs : ∀ x, |f x| ≤ F) (x : Fin N) :
    (dysonProp B h k₁ k₂ *ᵥ f) x ∈ Set.Icc lo hi ∧ |(dysonProp B h k₁ k₂ *ᵥ f) x| ≤ F := by
  have hrow : ∑ y : Fin N, dysonProp B h k₁ k₂ x y = 1 := dysonProp_row_sum B h k₁ k₂ x
  have hnn : ∀ y, 0 ≤ dysonProp B h k₁ k₂ x y := fun y ↦ dysonProp_nonneg hh hB_nn k₁ k₂ x y
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc lo = ∑ y : Fin N, dysonProp B h k₁ k₂ x y * lo := by rw [← Finset.sum_mul, hrow, one_mul]
      _ ≤ ∑ y : Fin N, dysonProp B h k₁ k₂ x y * f y :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hf_mem y).1 (hnn y)
  · calc ∑ y : Fin N, dysonProp B h k₁ k₂ x y * f y
        ≤ ∑ y : Fin N, dysonProp B h k₁ k₂ x y * hi :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hf_mem y).2 (hnn y)
      _ = hi := by rw [← Finset.sum_mul, hrow, one_mul]
  · calc |∑ y : Fin N, dysonProp B h k₁ k₂ x y * f y|
        ≤ ∑ y : Fin N, |dysonProp B h k₁ k₂ x y * f y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Fin N, dysonProp B h k₁ k₂ x y * F := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hnn y)]
          exact mul_le_mul_of_nonneg_left (hf_abs y) (hnn y)
      _ = F := by rw [← Finset.sum_mul, hrow, one_mul]

/-- Predictable adaptedness of `oscBounds` and `oscHalfSet` along `dysonProp (dysonRate ∘ z)`:
when `t` is monotone on `0..k`, both depend only on coordinates `r.val < t k`. -/
theorem oscBounds_and_oscHalfSet_adapted {N K : ℕ} (δ h : ℝ) (x₀ u₀ : Fin N → ℝ)
    (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ) (U_max δ₀ : ℝ) :
    ∀ k : ℕ, (∀ r < k, t r ≤ t (r + 1)) →
      ∀ {g₁ g₂ : Fin K → Fin N × Fin N → ℝ},
        (∀ r : Fin K, r.val < t k → g₁ r = g₂ r) →
        let u : (Fin K → Fin N × Fin N → ℝ) → ℕ → Fin N → ℝ := fun g s ↦
          dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h 0 s *ᵥ u₀
        oscBounds i R t (u g₁) U_max δ₀ k = oscBounds i R t (u g₂) U_max δ₀ k ∧
        oscHalfSet i R t (u g₁) U_max δ₀ k = oscHalfSet i R t (u g₂) U_max δ₀ k := by
  intro k
  induction k with
  | zero =>
    intro _ g₁ g₂ h12 uSol
    have hu0 : uSol g₁ (t 0) = uSol g₂ (t 0) := by
      dsimp only [uSol]
      rw [dysonProp_rate_adapted δ h x₀ 0 (t 0) (t 0) (Nat.zero_le _) (Nat.le_succ _) h12]
    refine ⟨by simp only [oscBounds_zero], ?_⟩
    simp only [oscHalfSet_def, oscBounds_zero, hu0]
  | succ k ih =>
    intro hmono g₁ g₂ h12 uSol
    have htk : t k ≤ t (k + 1) := hmono k (Nat.lt_succ_self k)
    have h12k : ∀ r : Fin K, r.val < t k → g₁ r = g₂ r :=
      fun r hr ↦ h12 r (lt_of_lt_of_le hr htk)
    have hprev : oscBounds i R t (uSol g₁) U_max δ₀ k = oscBounds i R t (uSol g₂) U_max δ₀ k :=
      (ih (fun r hr ↦ hmono r (Nat.lt_succ_of_lt hr)) h12k).1
    have huk : uSol g₁ (t k) = uSol g₂ (t k) := by
      dsimp only [uSol]
      rw [dysonProp_rate_adapted δ h x₀ 0 (t k) (t k) (Nat.zero_le _) (Nat.le_succ _) h12k]
    have huk1 : uSol g₁ (t (k + 1)) = uSol g₂ (t (k + 1)) := by
      dsimp only [uSol]
      rw [dysonProp_rate_adapted δ h x₀ 0 (t (k + 1)) (t (k + 1)) (Nat.zero_le _) (Nat.le_succ _)
        h12]
    have hbd : oscBounds i R t (uSol g₁) U_max δ₀ (k + 1) =
        oscBounds i R t (uSol g₂) U_max δ₀ (k + 1) := by
      simp only [oscBounds_succ, hprev, huk]
    refine ⟨hbd, ?_⟩
    simp only [oscHalfSet_def, hbd, huk1]

/-- Measurability of `oscBounds` and the indicator of `oscHalfSet` under `dysonChainMeasure`. -/
theorem measurable_oscBounds_and_oscHalfSet {N K : ℕ} {δ h : ℝ} (hh : 0 ≤ h)
    (x₀ u₀ : Fin N → ℝ) (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ) (U_max δ₀ : ℝ) :
    let uSol : (Fin K → Fin N × Fin N → ℝ) → ℕ → Fin N → ℝ := fun g s ↦
      dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h 0 s *ᵥ u₀
    ∀ k : ℕ,
      Measurable (fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ k).1) ∧
      Measurable (fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ k).2) ∧
      ∀ y : Fin N, Measurable (fun g ↦
        if y ∈ oscHalfSet i R t (uSol g) U_max δ₀ k then (1 : ℝ) else 0) := by
  intro uSol
  have hu_meas : ∀ (s : ℕ) (y : Fin N), Measurable (fun g ↦ uSol g s y) := fun s y ↦ by
    dsimp only [uSol]
    simp_rw [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
    refine (measurable_dysonProp_of_nonneg hh (fun g _ u' v' ↦ dysonRate_nonneg _ u' v')
      (fun j u' v' ↦ measurable_dysonRate (measurable_dysonChain K δ x₀ j) u' v')
      (Nat.zero_le s) y c).mul measurable_const
  have hcard_meas : ∀ (B' : Finset (Fin N)) (c : (Fin K → Fin N × Fin N → ℝ) → ℝ) (s : ℕ),
      Measurable c →
      MeasurableSet {g | B'.card ≤ 2 * (B'.filter fun y ↦ c g ≤ uSol g s y).card} := by
    intro B' c s hc
    have hset : {g | B'.card ≤ 2 * (B'.filter fun y ↦ c g ≤ uSol g s y).card} =
        {g | (B'.card : ℝ) ≤ 2 * ∑ y ∈ B', if c g ≤ uSol g s y then (1 : ℝ) else 0} := by
      ext g
      simp only [Set.mem_ofPred_eq, Finset.sum_boole]
      exact_mod_cast Iff.rfl
    rw [hset]
    refine measurableSet_le measurable_const
      (measurable_const.mul (Finset.measurable_sum B' fun y _ ↦ ?_))
    exact Measurable.ite (measurableSet_le hc (hu_meas s y)) measurable_const measurable_const
  have hstep_half : ∀ (k : ℕ),
      Measurable (fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ k).1) →
      ∀ y : Fin N, Measurable (fun g ↦
        if y ∈ oscHalfSet i R t (uSol g) U_max δ₀ k then (1 : ℝ) else 0) := by
    intro k hlo y
    let c : (Fin K → Fin N × Fin N → ℝ) → ℝ :=
      fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ k).1 + 2 * U_max * (1 - δ₀ / 4) ^ k / 2
    have hc : Measurable c := hlo.add measurable_const
    let B' := idxBall i (2 * R (k + 1))
    let A := {g | B'.card ≤ 2 * (B'.filter fun z ↦ c g ≤ uSol g (t k) z).card}
    have hA : MeasurableSet A := hcard_meas B' c (t k) hc
    have hfun : (fun g ↦ if y ∈ oscHalfSet i R t (uSol g) U_max δ₀ k then (1 : ℝ) else 0) =
        fun g ↦ if y ∈ B' then
          (if g ∈ A then (if c g ≤ uSol g (t k) y then 1 else 0)
           else (if uSol g (t k) y ≤ c g then 1 else 0)) else 0 := by
      ext g
      simp only [oscHalfSet_def, A, Set.mem_ofPred_eq, B', c]
      by_cases hcond : (idxBall i (2 * R (k + 1))).card ≤
          2 * ((idxBall i (2 * R (k + 1))).filter fun z ↦
            (oscBounds i R t (uSol g) U_max δ₀ k).1 + 2 * U_max * (1 - δ₀ / 4) ^ k / 2 ≤
              uSol g (t k) z).card
      · simp only [hcond, ↓reduceIte, Finset.mem_filter]
        by_cases hy : y ∈ idxBall i (2 * R (k + 1)) <;> simp [hy]
      · simp only [hcond, ↓reduceIte, Finset.mem_filter]
        by_cases hy : y ∈ idxBall i (2 * R (k + 1)) <;> simp [hy]
    rw [hfun]
    by_cases hy : y ∈ B'
    · simp only [hy, ↓reduceIte]
      exact Measurable.ite hA
        (Measurable.ite (measurableSet_le hc (hu_meas (t k) y)) measurable_const measurable_const)
        (Measurable.ite (measurableSet_le (hu_meas (t k) y) hc) measurable_const measurable_const)
    · simp only [hy, ↓reduceIte]; exact measurable_const
  intro k
  induction k with
  | zero =>
    have h0_1 : Measurable (fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ 0).1) := by
      simp only [oscBounds_zero]; exact measurable_const
    have h0_2 : Measurable (fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ 0).2) := by
      simp only [oscBounds_zero]; exact measurable_const
    exact ⟨h0_1, h0_2, hstep_half 0 h0_1⟩
  | succ k ih =>
    obtain ⟨hlo, hhi, _⟩ := ih
    let Ak : ℝ := 2 * U_max * (1 - δ₀ / 4) ^ k
    let c : (Fin K → Fin N × Fin N → ℝ) → ℝ :=
      fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ k).1 + Ak / 2
    have hc : Measurable c := hlo.add measurable_const
    let S1 := {g | (oscBounds i R t (uSol g) U_max δ₀ k).2 -
      (oscBounds i R t (uSol g) U_max δ₀ k).1 ≤ (1 - δ₀ / 4) * Ak}
    let S2 := {g | (idxBall i (2 * R (k + 1))).card ≤
      2 * ((idxBall i (2 * R (k + 1))).filter fun y ↦ c g ≤ uSol g (t k) y).card}
    have hS1 : MeasurableSet S1 := measurableSet_le (hhi.sub hlo) measurable_const
    have hS2 : MeasurableSet S2 := hcard_meas _ c (t k) hc
    have hlo1 : Measurable (fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ (k + 1)).1) := by
      have hfun : (fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ (k + 1)).1) =
          fun g ↦ if g ∈ S1 then (oscBounds i R t (uSol g) U_max δ₀ k).1
            else if g ∈ S2 then (oscBounds i R t (uSol g) U_max δ₀ k).1 + (δ₀ / 4) * Ak
            else (oscBounds i R t (uSol g) U_max δ₀ k).1 := by
        ext g; simp only [oscBounds_succ, S1, S2, c, Ak, Set.mem_ofPred_eq]; split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hS1 hlo (Measurable.ite hS2 (hlo.add measurable_const) hlo)
    have hhi1 : Measurable (fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ (k + 1)).2) := by
      have hfun : (fun g ↦ (oscBounds i R t (uSol g) U_max δ₀ (k + 1)).2) =
          fun g ↦ if g ∈ S1 then (oscBounds i R t (uSol g) U_max δ₀ k).2
            else if g ∈ S2 then (oscBounds i R t (uSol g) U_max δ₀ k).2
            else min (oscBounds i R t (uSol g) U_max δ₀ k).2
              ((oscBounds i R t (uSol g) U_max δ₀ k).1 + (1 - δ₀ / 4) * Ak) := by
        ext g; simp only [oscBounds_succ, S1, S2, c, Ak, Set.mem_ofPred_eq]; split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hS1 hhi
        (Measurable.ite hS2 hhi (hhi.min (hlo.add measurable_const)))
    exact ⟨hlo1, hhi1, hstep_half (k + 1) hlo1⟩

/-- Union-bound operator-norm tail for all `K` steps of `dysonChainMeasure N K`. -/
theorem prob_exists_opNorm_gaussianEnsemble_gt_le {N K : ℕ} (hN : 1 ≤ N)
    {R_G : ℝ} (hRG : 0 ≤ R_G) :
    (dysonChainMeasure N K).real {g | ∃ m : Fin K, R_G < ‖gaussianEnsemble 2 N (g m)‖} ≤
      (K : ℝ) * (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) * R_G ^ 2) / 4) := by
  have heq : {g : Fin K → Fin N × Fin N → ℝ | ∃ m : Fin K, R_G < ‖gaussianEnsemble 2 N (g m)‖} =
      ⋃ m : Fin K, (fun g : Fin K → Fin N × Fin N → ℝ ↦ g m) ⁻¹'
        {x | R_G < ‖gaussianEnsemble 2 N x‖} := by
    ext g; simp
  rw [heq]
  have hsingle : ∀ m : Fin K,
      (dysonChainMeasure N K).real ((fun g : Fin K → Fin N × Fin N → ℝ ↦ g m) ⁻¹'
        {x | R_G < ‖gaussianEnsemble 2 N x‖}) ≤
      (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) * R_G ^ 2) / 4) := fun m ↦ by
    have hmp : MeasurePreserving (fun g : Fin K → Fin N × Fin N → ℝ ↦ g m)
        (dysonChainMeasure N K) (gaussianMatrixMeasure N) := by
      rw [dysonChainMeasure_def]
      exact MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ gaussianMatrixMeasure N) m
    have hmeas : MeasurableSet {x : Fin N × Fin N → ℝ | R_G < ‖gaussianEnsemble 2 N x‖} :=
      measurableSet_lt measurable_const
        (continuous_norm.measurable.comp (measurable_gaussianEnsemble_two N))
    rw [hmp.measureReal_preimage hmeas.nullMeasurableSet]
    exact prob_opNorm_gaussianEnsemble_two_gt_le hN hRG
  calc (dysonChainMeasure N K).real (⋃ m : Fin K, _)
      ≤ ∑ m : Fin K, (dysonChainMeasure N K).real _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _m : Fin K, ((Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) * R_G ^ 2) / 4)) :=
        Finset.sum_le_sum fun m _ ↦ hsingle m
    _ = (K : ℝ) * (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) * R_G ^ 2) / 4) := by
        simp [mul_assoc]

/-- Doob `L²` maximal inequality for adapted diagonal-square fluctuation martingales
`∑ m < n, ∑ p, a m g p * (g (k₀ + m) (p, p)^2 - 1)` on `dysonChainMeasure N K`. -/
theorem prob_exists_abs_diag_sq_martingale_ge_le {N K k₀ L : ℕ} (hkL : k₀ + L ≤ K)
    (a : Fin L → (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ) {C_a lam : ℝ}
    (hCa : 0 ≤ C_a) (hlam : 0 < lam)
    (ha_meas : ∀ (m : Fin L) (p : Fin N), Measurable fun g ↦ a m g p)
    (ha_bd : ∀ (m : Fin L) (g : Fin K → Fin N × Fin N → ℝ) (p : Fin N), |a m g p| ≤ C_a)
    (ha_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → a m g₁ = a m g₂) :
    let S : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
      ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
        ∑ p : Fin N, a m g p * (g ⟨k₀ + m.val, by omega⟩ (p, p) ^ 2 - 1)
    (dysonChainMeasure N K).real {g | ∃ n ≤ L, lam ≤ |S n g|} ≤
      (2 * (L : ℝ) * (N : ℝ) ^ 2 * C_a ^ 2) / lam ^ 2 := by
  intro S
  let idx : Fin L → Fin K := fun m ↦ ⟨k₀ + m.val, by omega⟩
  let ψ : Fin N → (Fin N × Fin N → ℝ) → ℝ := fun p x ↦ x (p, p) ^ 2 - 1
  let X : Fin L → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun m g ↦
    ∑ p : Fin N, a m g p * ψ p (g (idx m))
  have hmp : ∀ m : Fin L, MeasurePreserving (fun g : Fin K → Fin N × Fin N → ℝ ↦ g (idx m))
      (dysonChainMeasure N K) (gaussianMatrixMeasure N) := fun m ↦ by
    rw [dysonChainMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ gaussianMatrixMeasure N) (idx m)
  have hψ_meas : ∀ p : Fin N, Measurable (ψ p) := fun p ↦
    ((measurable_pi_apply (p, p)).pow_const 2).sub measurable_const
  have hX_meas : ∀ m : Fin L, Measurable (X m) := fun m ↦
    Finset.measurable_sum Finset.univ fun p _ ↦
      (ha_meas m p).mul ((hψ_meas p).comp (measurable_pi_apply (idx m)))
  have hX_lp : ∀ m : Fin L, MemLp (X m) 2 (dysonChainMeasure N K) := fun m ↦ by
    refine memLp_finsetSum Finset.univ fun p _ ↦ ?_
    have h1 : MemLp (fun g : Fin K → Fin N × Fin N → ℝ ↦ ψ p (g (idx m))) 2
        (dysonChainMeasure N K) :=
      (memLp_and_moments_diag_sq_sub_one N p).1.comp_measurePreserving (hmp m)
    refine (h1.const_mul C_a).mono
      (((ha_meas m p).mul ((hψ_meas p).comp (measurable_pi_apply (idx m)))).aestronglyMeasurable)
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hCa]
    exact mul_le_mul_of_nonneg_right (ha_bd m g p) (abs_nonneg _)
  have hX_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val + 1 → g₁ r = g₂ r) → X m g₁ = X m g₂ := fun m g₁ g₂ h12 ↦ by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have ha := congrFun (ha_adapt m g₁ g₂ fun r hr ↦ h12 r (by omega)) p
    have hg : g₁ (idx m) = g₂ (idx m) := h12 (idx m) (by dsimp only [idx]; omega)
    rw [ha, hg]
  have hX_orth : ∀ (m : Fin L) (F : (Fin K → Fin N × Fin N → ℝ) → ℝ),
      MemLp F 2 (dysonChainMeasure N K) →
      (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
        (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → F g₁ = F g₂) →
      ∫ g, F g * X m g ∂dysonChainMeasure N K = 0 := fun m F hFlp hF_adapt ↦ by
    have hmul_eq : (fun g ↦ F g * X m g) =
        fun g ↦ ∑ p : Fin N, F g * (a m g p * ψ p (g (idx m))) := by
      ext g; dsimp only [X]; rw [Finset.mul_sum]
    rw [hmul_eq, integral_finsetSum]
    · refine Finset.sum_eq_zero fun p _ ↦ ?_
      exact integral_adapted_mul_centered_eq_zero (idx m)
        (fun g₁ g₂ h12 ↦ hF_adapt g₁ g₂ h12)
        (fun g₁ g₂ h12 ↦ congrFun (ha_adapt m g₁ g₂ h12) p)
        (memLp_and_moments_diag_sq_sub_one N p).2.1
    · intro p _
      have h1 : MemLp (fun g : Fin K → Fin N × Fin N → ℝ ↦ a m g p * ψ p (g (idx m))) 2
          (dysonChainMeasure N K) := by
        have hψlp : MemLp (fun g : Fin K → Fin N × Fin N → ℝ ↦ ψ p (g (idx m))) 2
            (dysonChainMeasure N K) :=
          (memLp_and_moments_diag_sq_sub_one N p).1.comp_measurePreserving (hmp m)
        refine (hψlp.const_mul C_a).mono
          ((ha_meas m p).mul
            ((hψ_meas p).comp (measurable_pi_apply (idx m)))).aestronglyMeasurable
          (ae_of_all _ fun g ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hCa]
        exact mul_le_mul_of_nonneg_right (ha_bd m g p) (abs_nonneg _)
      exact hFlp.integrable_mul h1
  have hdoob := prob_exists_abs_adapted_martingale_ge_le X hlam hX_meas hX_lp hX_adapt hX_orth
  have hvar : ∀ m : Fin L,
      ∫ g, (X m g) ^ 2 ∂dysonChainMeasure N K ≤ 2 * (N : ℝ) ^ 2 * C_a ^ 2 := fun m ↦ by
    have hpt : ∀ g, (X m g) ^ 2 ≤
        (N : ℝ) * C_a ^ 2 * ∑ p : Fin N, ψ p (g (idx m)) ^ 2 := fun g ↦ by
      have hcs : (X m g) ^ 2 ≤ (N : ℝ) * ∑ p : Fin N, (a m g p * ψ p (g (idx m))) ^ 2 := by
        simpa [X] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun _ ↦ (1 : ℝ)) (fun p ↦ a m g p * ψ p (g (idx m)))
      have hterm : ∑ p : Fin N, (a m g p * ψ p (g (idx m))) ^ 2 ≤
          C_a ^ 2 * ∑ p : Fin N, ψ p (g (idx m)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [mul_pow]
        have hsq : a m g p ^ 2 ≤ C_a ^ 2 := by
          rw [← sq_abs (a m g p)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_bd m g p) 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      calc (X m g) ^ 2 ≤ (N : ℝ) * ∑ p : Fin N, (a m g p * ψ p (g (idx m))) ^ 2 := hcs
        _ ≤ (N : ℝ) * (C_a ^ 2 * ∑ p : Fin N, ψ p (g (idx m)) ^ 2) :=
            mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg N)
        _ = (N : ℝ) * C_a ^ 2 * ∑ p : Fin N, ψ p (g (idx m)) ^ 2 := by ring
    have hint_p : ∀ p : Fin N,
        Integrable (fun g : Fin K → Fin N × Fin N → ℝ ↦ ψ p (g (idx m)) ^ 2)
          (dysonChainMeasure N K) := fun p ↦
      ((memLp_and_moments_diag_sq_sub_one N p).1.comp_measurePreserving (hmp m)).integrable_sq
    have hint_rhs : Integrable (fun g ↦ (N : ℝ) * C_a ^ 2 * ∑ p : Fin N, ψ p (g (idx m)) ^ 2)
        (dysonChainMeasure N K) :=
      (integrable_finsetSum Finset.univ fun p _ ↦ hint_p p).const_mul _
    calc ∫ g, (X m g) ^ 2 ∂dysonChainMeasure N K
        ≤ ∫ g, (N : ℝ) * C_a ^ 2 * ∑ p : Fin N, ψ p (g (idx m)) ^ 2 ∂dysonChainMeasure N K :=
          integral_mono (hX_lp m).integrable_sq hint_rhs hpt
      _ = (N : ℝ) * C_a ^ 2 * ∑ p : Fin N, ∫ g, ψ p (g (idx m)) ^ 2 ∂dysonChainMeasure N K := by
          rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hint_p p]
      _ = (N : ℝ) * C_a ^ 2 * ∑ p : Fin N, (2 : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
          exact ((hmp m).hasLaw.integral_comp (f := fun x ↦ ψ p x ^ 2)
            ((hψ_meas p).pow_const 2).aestronglyMeasurable).trans
            (memLp_and_moments_diag_sq_sub_one N p).2.2
      _ = 2 * (N : ℝ) ^ 2 * C_a ^ 2 := by simp; ring
  calc (dysonChainMeasure N K).real {g | ∃ n ≤ L, lam ≤ |S n g|}
      ≤ (∑ m : Fin L, ∫ g, (X m g) ^ 2 ∂dysonChainMeasure N K) / lam ^ 2 := hdoob
    _ ≤ (∑ _m : Fin L, (2 * (N : ℝ) ^ 2 * C_a ^ 2)) / lam ^ 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ hvar m) (sq_nonneg _)
    _ = (2 * (L : ℝ) * (N : ℝ) ^ 2 * C_a ^ 2) / lam ^ 2 := by simp; ring

/-- Doob `L²` maximal inequality for adapted off-diagonal fluctuation martingales
`∑ m < n, ∑ p, ∑ q ≠ p, b m g p q * (‖H_m p q‖^2 - N⁻¹)` on `dysonChainMeasure N K`. -/
theorem prob_exists_abs_offdiag_sq_martingale_ge_le {N K k₀ L : ℕ} (hN : 1 ≤ N)
    (hkL : k₀ + L ≤ K)
    (b : Fin L → (Fin K → Fin N × Fin N → ℝ) → Fin N → Fin N → ℝ) {C_b lam : ℝ}
    (hCb : 0 ≤ C_b) (hlam : 0 < lam)
    (hb_meas : ∀ (m : Fin L) (p q : Fin N), Measurable fun g ↦ b m g p q)
    (hb_bd : ∀ (m : Fin L) (g : Fin K → Fin N × Fin N → ℝ) (p q : Fin N),
      p ≠ q → |b m g p q| ≤ C_b)
    (hb_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → b m g₁ = b m g₂) :
    let S : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
      ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
        ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
          b m g p q * (‖gaussianEnsemble 2 N (g ⟨k₀ + m.val, by omega⟩) p q‖ ^ 2 - (N : ℝ)⁻¹)
    (dysonChainMeasure N K).real {g | ∃ n ≤ L, lam ≤ |S n g|} ≤
      (2 * (L : ℝ) * (N : ℝ) ^ 2 * C_b ^ 2) / lam ^ 2 := by
  intro S
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let idx : Fin L → Fin K := fun m ↦ ⟨k₀ + m.val, by omega⟩
  let ψ : Fin N → Fin N → (Fin N × Fin N → ℝ) → ℝ :=
    fun p q x ↦ ‖gaussianEnsemble 2 N x p q‖ ^ 2 - (N : ℝ)⁻¹
  let X : Fin L → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun m g ↦
    ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, b m g p q * ψ p q (g (idx m))
  have hmp : ∀ m : Fin L, MeasurePreserving (fun g : Fin K → Fin N × Fin N → ℝ ↦ g (idx m))
      (dysonChainMeasure N K) (gaussianMatrixMeasure N) := fun m ↦ by
    rw [dysonChainMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ gaussianMatrixMeasure N) (idx m)
  have hψ_meas : ∀ p q : Fin N, Measurable (ψ p q) := fun p q ↦
    ((continuous_norm.measurable.comp
      (measurable_gaussianEnsemble_two_apply N p q)).pow_const 2).sub measurable_const
  have hX_meas : ∀ m : Fin L, Measurable (X m) := fun m ↦
    Finset.measurable_sum Finset.univ fun p _ ↦
      Finset.measurable_sum (Finset.univ.erase p) fun q _ ↦
        (hb_meas m p q).mul ((hψ_meas p q).comp (measurable_pi_apply (idx m)))
  have hterm_lp : ∀ (m : Fin L) (p : Fin N) (q : Fin N), p ≠ q →
      MemLp (fun g : Fin K → Fin N × Fin N → ℝ ↦ b m g p q * ψ p q (g (idx m))) 2
        (dysonChainMeasure N K) := fun m p q hpq ↦ by
    have hψlp : MemLp (fun g : Fin K → Fin N × Fin N → ℝ ↦ ψ p q (g (idx m))) 2
        (dysonChainMeasure N K) :=
      (memLp_norm_sq_gaussianEnsemble_two_sub hpq).comp_measurePreserving (hmp m)
    refine (hψlp.const_mul C_b).mono
      ((hb_meas m p q).mul
        ((hψ_meas p q).comp (measurable_pi_apply (idx m)))).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hCb]
    exact mul_le_mul_of_nonneg_right (hb_bd m g p q hpq) (abs_nonneg _)
  have hX_lp : ∀ m : Fin L, MemLp (X m) 2 (dysonChainMeasure N K) := fun m ↦
    memLp_finsetSum Finset.univ fun p _ ↦
      memLp_finsetSum (Finset.univ.erase p) fun q hq ↦
        hterm_lp m p q (Finset.ne_of_mem_erase hq).symm
  have hX_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val + 1 → g₁ r = g₂ r) → X m g₁ = X m g₂ := fun m g₁ g₂ h12 ↦ by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hb := congrFun (congrFun (hb_adapt m g₁ g₂ fun r hr ↦ h12 r (by omega)) p) q
    have hg : g₁ (idx m) = g₂ (idx m) := h12 (idx m) (by dsimp only [idx]; omega)
    rw [hb, hg]
  have hψ_zero : ∀ p q : Fin N, p ≠ q → ∫ x, ψ p q x ∂gaussianMatrixMeasure N = 0 := by
    intro p q hpq
    have hint : Integrable (fun x : Fin N × Fin N → ℝ ↦ ‖gaussianEnsemble 2 N x p q‖ ^ 2)
        (gaussianMatrixMeasure N) :=
      ((memLp_norm_sq_gaussianEnsemble_two_sub hpq).integrable one_le_two |>.add
        (integrable_const ((N : ℝ)⁻¹))).congr (ae_of_all _ fun x ↦ by
          dsimp only [Pi.add_apply]; ring)
    dsimp only [ψ]
    rw [integral_sub hint (integrable_const _), integral_norm_sq_gaussianEnsemble_two_ne hN hpq,
      integral_const, probReal_univ, one_smul, sub_self]
  have hX_orth : ∀ (m : Fin L) (F : (Fin K → Fin N × Fin N → ℝ) → ℝ),
      MemLp F 2 (dysonChainMeasure N K) →
      (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
        (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → F g₁ = F g₂) →
      ∫ g, F g * X m g ∂dysonChainMeasure N K = 0 := fun m F hFlp hF_adapt ↦ by
    have hmul_eq : (fun g ↦ F g * X m g) =
        fun g ↦ ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
          F g * (b m g p q * ψ p q (g (idx m))) := by
      ext g; dsimp only [X]; simp_rw [Finset.mul_sum]
    rw [hmul_eq, integral_finsetSum]
    · refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
        exact integral_adapted_mul_centered_eq_zero (idx m)
          (fun g₁ g₂ h12 ↦ hF_adapt g₁ g₂ h12)
          (fun g₁ g₂ h12 ↦ congrFun (congrFun (hb_adapt m g₁ g₂ h12) p) q)
          (hψ_zero p q hpq)
      · intro q hq
        exact hFlp.integrable_mul (hterm_lp m p q (Finset.ne_of_mem_erase hq).symm)
    · intro p _
      exact integrable_finsetSum (Finset.univ.erase p) fun q hq ↦
        hFlp.integrable_mul (hterm_lp m p q (Finset.ne_of_mem_erase hq).symm)
  have hdoob := prob_exists_abs_adapted_martingale_ge_le X hlam hX_meas hX_lp hX_adapt hX_orth
  have hvar : ∀ m : Fin L,
      ∫ g, (X m g) ^ 2 ∂dysonChainMeasure N K ≤ 2 * (N : ℝ) ^ 2 * C_b ^ 2 := fun m ↦ by
    have hpt : ∀ g, (X m g) ^ 2 ≤
        (N : ℝ) ^ 2 * C_b ^ 2 * ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, ψ p q (g (idx m)) ^ 2 :=
      fun g ↦ by
        have hcs1 : (X m g) ^ 2 ≤ (N : ℝ) * ∑ p : Fin N,
            (∑ q ∈ Finset.univ.erase p, b m g p q * ψ p q (g (idx m))) ^ 2 := by
          simpa [X] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
            (fun _ ↦ (1 : ℝ))
            (fun p ↦ ∑ q ∈ Finset.univ.erase p, b m g p q * ψ p q (g (idx m)))
        have hcs2 : ∀ p : Fin N,
            (∑ q ∈ Finset.univ.erase p, b m g p q * ψ p q (g (idx m))) ^ 2 ≤
              (N : ℝ) * C_b ^ 2 * ∑ q ∈ Finset.univ.erase p, ψ p q (g (idx m)) ^ 2 := fun p ↦ by
          have h1 : (∑ q ∈ Finset.univ.erase p, b m g p q * ψ p q (g (idx m))) ^ 2 ≤
              ((Finset.univ.erase p).card : ℝ) *
                ∑ q ∈ Finset.univ.erase p, (b m g p q * ψ p q (g (idx m))) ^ 2 := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase p)
              (fun _ ↦ (1 : ℝ)) (fun q ↦ b m g p q * ψ p q (g (idx m)))
          have hcard : ((Finset.univ.erase p).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
          have h2 : ∑ q ∈ Finset.univ.erase p, (b m g p q * ψ p q (g (idx m))) ^ 2 ≤
              C_b ^ 2 * ∑ q ∈ Finset.univ.erase p, ψ p q (g (idx m)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun q hq ↦ ?_
            rw [mul_pow]
            have hsq : b m g p q ^ 2 ≤ C_b ^ 2 := by
              rw [← sq_abs (b m g p q)]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (hb_bd m g p q (Finset.ne_of_mem_erase hq).symm) 2
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          calc (∑ q ∈ Finset.univ.erase p, b m g p q * ψ p q (g (idx m))) ^ 2
              ≤ ((Finset.univ.erase p).card : ℝ) *
                  ∑ q ∈ Finset.univ.erase p, (b m g p q * ψ p q (g (idx m))) ^ 2 := h1
            _ ≤ (N : ℝ) * (C_b ^ 2 * ∑ q ∈ Finset.univ.erase p, ψ p q (g (idx m)) ^ 2) :=
                mul_le_mul hcard h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
            _ = (N : ℝ) * C_b ^ 2 * ∑ q ∈ Finset.univ.erase p, ψ p q (g (idx m)) ^ 2 := by ring
        calc (X m g) ^ 2
            ≤ (N : ℝ) * ∑ p : Fin N,
                (∑ q ∈ Finset.univ.erase p, b m g p q * ψ p q (g (idx m))) ^ 2 := hcs1
          _ ≤ (N : ℝ) * ∑ p : Fin N,
                ((N : ℝ) * C_b ^ 2 * ∑ q ∈ Finset.univ.erase p, ψ p q (g (idx m)) ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hcs2 p) (Nat.cast_nonneg N)
          _ = (N : ℝ) ^ 2 * C_b ^ 2 *
                ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, ψ p q (g (idx m)) ^ 2 := by
              rw [← Finset.mul_sum]; ring
    have hint_pq : ∀ (p q : Fin N), p ≠ q →
        Integrable (fun g : Fin K → Fin N × Fin N → ℝ ↦ ψ p q (g (idx m)) ^ 2)
          (dysonChainMeasure N K) := fun p q hpq ↦
      ((memLp_norm_sq_gaussianEnsemble_two_sub hpq).comp_measurePreserving (hmp m)).integrable_sq
    have hint_rhs : Integrable (fun g ↦ (N : ℝ) ^ 2 * C_b ^ 2 *
        ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, ψ p q (g (idx m)) ^ 2)
        (dysonChainMeasure N K) :=
      (integrable_finsetSum Finset.univ fun p _ ↦
        integrable_finsetSum (Finset.univ.erase p) fun q hq ↦
          hint_pq p q (Finset.ne_of_mem_erase hq).symm).const_mul _
    calc ∫ g, (X m g) ^ 2 ∂dysonChainMeasure N K
        ≤ ∫ g, (N : ℝ) ^ 2 * C_b ^ 2 *
            ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, ψ p q (g (idx m)) ^ 2
            ∂dysonChainMeasure N K := integral_mono (hX_lp m).integrable_sq hint_rhs hpt
      _ = (N : ℝ) ^ 2 * C_b ^ 2 *
            ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
              ∫ g, ψ p q (g (idx m)) ^ 2 ∂dysonChainMeasure N K := by
          rw [integral_const_mul, integral_finsetSum]
          · congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
            exact integral_finsetSum _ fun q hq ↦ hint_pq p q (Finset.ne_of_mem_erase hq).symm
          · intro p _
            exact integrable_finsetSum _ fun q hq ↦ hint_pq p q (Finset.ne_of_mem_erase hq).symm
      _ ≤ (N : ℝ) ^ 2 * C_b ^ 2 * ∑ p : Fin N, ∑ _q ∈ Finset.univ.erase p, (2 / (N : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
            Finset.sum_le_sum fun q hq ↦ ?_) (by positivity)
          have heq := (hmp m).hasLaw.integral_comp (f := fun x ↦ ψ p q x ^ 2)
            ((hψ_meas p q).pow_const 2).aestronglyMeasurable
          dsimp only [Function.comp_def] at heq
          rw [heq]
          exact integral_sq_norm_sq_gaussianEnsemble_two_sub_le hN (Finset.ne_of_mem_erase hq).symm
      _ ≤ (N : ℝ) ^ 2 * C_b ^ 2 * ((N : ℝ) ^ 2 * (2 / (N : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcard : ∀ p : Fin N, ((Finset.univ.erase p).card : ℝ) ≤ (N : ℝ) := fun p ↦ by
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
          calc ∑ p : Fin N, ∑ _q ∈ Finset.univ.erase p, (2 / (N : ℝ) ^ 2)
              = ∑ p : Fin N, ((Finset.univ.erase p).card : ℝ) * (2 / (N : ℝ) ^ 2) := by
                simp
            _ ≤ ∑ _p : Fin N, (N : ℝ) * (2 / (N : ℝ) ^ 2) :=
                Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hcard p) (by positivity)
            _ = (N : ℝ) ^ 2 * (2 / (N : ℝ) ^ 2) := by simp; ring
      _ = 2 * (N : ℝ) ^ 2 * C_b ^ 2 := by field_simp [hN_pos.ne']
  calc (dysonChainMeasure N K).real {g | ∃ n ≤ L, lam ≤ |S n g|}
      ≤ (∑ m : Fin L, ∫ g, (X m g) ^ 2 ∂dysonChainMeasure N K) / lam ^ 2 := hdoob
    _ ≤ (∑ _m : Fin L, (2 * (N : ℝ) ^ 2 * C_b ^ 2)) / lam ^ 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ hvar m) (sq_nonneg _)
    _ = (2 * (L : ℝ) * (N : ℝ) ^ 2 * C_b ^ 2) / lam ^ 2 := by simp; ring

end AdaptedAndMartingales

/-! ### Section 2: Unified `C^{2,1}`-weight × `C^{1,1}`-test step expansion and concentration -/

section UnifiedStepExpansion

/-- High-probability trajectory regularity predicate on the window `[k₀, k₀ + L]`: uniform
noncollision gap `r_gap`, global spectral edge bound `|z| ≤ 5`, bulk rigidity `δ_rig` on
`[κ'/4, 1 - κ'/4]`, and noise operator-norm bound `R_G`. -/
def dysonGoodTraj {N K : ℕ} (k₀ L : ℕ) (hkL : k₀ + L ≤ K) (δ : ℝ) (x₀ : Fin N → ℝ)
    (κ' δ_rig r_gap R_G : ℝ) (g : Fin K → Fin N × Fin N → ℝ) : Prop :=
  (∀ m ≤ L, ∀ p q : Fin N, p < q →
    r_gap ≤ dysonChain δ (extendNoise g) x₀ (k₀ + m) q -
      dysonChain δ (extendNoise g) x₀ (k₀ + m) p) ∧
  (∀ m ≤ L, ∀ a : Fin N, |dysonChain δ (extendNoise g) x₀ (k₀ + m) a| ≤ 5) ∧
  (∀ m ≤ L, ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
    (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
    |dysonChain δ (extendNoise g) x₀ (k₀ + m) a - semicircleClassicalLocation N a.rev| ≤ δ_rig) ∧
  (∀ m : Fin L, ‖gaussianEnsemble 2 N (g ⟨k₀ + m.val, by omega⟩)‖ ≤ R_G)

/-- Definitional expansion of `dysonGoodTraj`. -/
@[simp] theorem dysonGoodTraj_def {N K : ℕ} (k₀ L : ℕ) (hkL : k₀ + L ≤ K) (δ : ℝ)
    (x₀ : Fin N → ℝ) (κ' δ_rig r_gap R_G : ℝ) (g : Fin K → Fin N × Fin N → ℝ) :
    dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g ↔
      ((∀ m ≤ L, ∀ p q : Fin N, p < q →
          r_gap ≤ dysonChain δ (extendNoise g) x₀ (k₀ + m) q -
            dysonChain δ (extendNoise g) x₀ (k₀ + m) p) ∧
        (∀ m ≤ L, ∀ a : Fin N, |dysonChain δ (extendNoise g) x₀ (k₀ + m) a| ≤ 5) ∧
        (∀ m ≤ L, ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
          (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
          |dysonChain δ (extendNoise g) x₀ (k₀ + m) a -
            semicircleClassicalLocation N a.rev| ≤ δ_rig) ∧
        (∀ m : Fin L, ‖gaussianEnsemble 2 N (g ⟨k₀ + m.val, by omega⟩)‖ ≤ R_G)) :=
  Iff.rfl

/-- Restricting `dysonGoodTraj` from `[0, J]` to any subinterval `[k₀, k₀ + L] ⊆ [0, J]`. -/
theorem dysonGoodTraj_subinterval {N K J k₀ L : ℕ} (hJK : 0 + J ≤ K) (hsub : k₀ + L ≤ J)
    {δ : ℝ} {x₀ : Fin N → ℝ} {κ' δ_rig r_gap R_G : ℝ} {g : Fin K → Fin N × Fin N → ℝ}
    (hg : dysonGoodTraj 0 J hJK δ x₀ κ' δ_rig r_gap R_G g) :
    dysonGoodTraj k₀ L (by omega) δ x₀ κ' δ_rig r_gap R_G g := by
  rw [dysonGoodTraj_def] at hg ⊢
  refine ⟨fun m hm p q hpq ↦ ?_, fun m hm a ↦ ?_, fun m hm a ha1 ha2 ↦ ?_, fun m ↦ ?_⟩
  · have h := hg.1 (k₀ + m) (by omega) p q hpq; rwa [zero_add] at h
  · have h := hg.2.1 (k₀ + m) (by omega) a; rwa [zero_add] at h
  · have h := hg.2.2.1 (k₀ + m) (by omega) a ha1 ha2; rwa [zero_add] at h
  · have hidx : (⟨0 + (k₀ + m.val), by omega⟩ : Fin K) = ⟨k₀ + m.val, by omega⟩ :=
      Fin.ext (zero_add _)
    rw [← hidx]; exact hg.2.2.2 ⟨k₀ + m.val, by omega⟩

/-- Weyl one-step displacement bound `|dysonStep (1 - exp (-h)) g z p - z p| ≤ √h * (R_G + M_z)`. -/
theorem abs_dysonStep_sub_self_le {N : ℕ} {h M_z R_G : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hMz : 0 ≤ M_z) {z : Fin N → ℝ} (hz_mono : Monotone z)
    (hz_bd : ∀ p : Fin N, |z p| ≤ M_z) {g : Fin N × Fin N → ℝ}
    (hH : ‖gaussianEnsemble 2 N g‖ ≤ R_G) (p : Fin N) :
    |dysonStep (1 - Real.exp (-h)) g z p - z p| ≤ Real.sqrt h * (R_G + M_z) := by
  set δ : ℝ := 1 - Real.exp (-h)
  have h1d : 1 - δ = Real.exp (-h) := by dsimp only [δ]; ring
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh0)]
  have hδ_le_h : δ ≤ h := by
    dsimp only [δ]; linarith [Real.add_one_le_exp (-h)]
  have h1d_nn : 0 ≤ 1 - δ := by rw [h1d]; exact (Real.exp_pos _).le
  have h1d_le1 : 1 - δ ≤ 1 := by linarith
  have hsqrt_le1 : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr h1d_le1
  have h1d_le_sqrt : 1 - δ ≤ Real.sqrt (1 - δ) := by
    nlinarith [Real.sq_sqrt h1d_nn, Real.sqrt_nonneg (1 - δ), hsqrt_le1]
  have hcoef : |Real.sqrt (1 - δ) - 1| ≤ Real.sqrt h := by
    rw [abs_of_nonpos (by linarith)]
    have hh_le_sq : h ≤ Real.sqrt h := by
      have hsq1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      nlinarith [Real.sq_sqrt hh0.le, Real.sqrt_nonneg h, hsq1]
    linarith
  have hweyl := abs_eigAsc_sub_le_norm
    (isHermitian_matrixOUMix δ (isHermitian_diagReal z) g) (isHermitian_diagReal z) p
  rw [eigAsc_diagReal_of_monotone hz_mono] at hweyl
  have hdiff : matrixOUMix δ (diagReal z) g - diagReal z =
      ((Real.sqrt (1 - δ) - 1 : ℝ) : ℂ) • diagReal z +
        ((Real.sqrt δ : ℝ) : ℂ) • gaussianEnsemble 2 N g := by
    rw [matrixOUMix_def]; ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hnorm_le : ‖matrixOUMix δ (diagReal z) g - diagReal z‖ ≤
      Real.sqrt h * (R_G + M_z) := by
    rw [hdiff]
    calc ‖((Real.sqrt (1 - δ) - 1 : ℝ) : ℂ) • diagReal z +
            ((Real.sqrt δ : ℝ) : ℂ) • gaussianEnsemble 2 N g‖
        ≤ ‖((Real.sqrt (1 - δ) - 1 : ℝ) : ℂ) • diagReal z‖ +
            ‖((Real.sqrt δ : ℝ) : ℂ) • gaussianEnsemble 2 N g‖ := norm_add_le _ _
      _ = |Real.sqrt (1 - δ) - 1| * ‖diagReal z‖ +
            |Real.sqrt δ| * ‖gaussianEnsemble 2 N g‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ Real.sqrt h * M_z + Real.sqrt h * R_G := by
          refine add_le_add
            (mul_le_mul hcoef (norm_diagReal_le hMz hz_bd) (norm_nonneg _) (Real.sqrt_nonneg h))
            (mul_le_mul ?_ hH (norm_nonneg _) (Real.sqrt_nonneg h))
          rw [abs_of_nonneg (Real.sqrt_nonneg δ)]
          exact Real.sqrt_le_sqrt hδ_le_h
      _ = Real.sqrt h * (R_G + M_z) := by ring
  exact hweyl.trans hnorm_le

/-- Uniform row-sum bound for `dysonRate z` when consecutive eigenvalues have gap `r_gap`. -/
theorem sum_dysonRate_erase_le_inv_sq {N : ℕ} (hN : 1 ≤ N) {r_gap : ℝ} (hr : 0 < r_gap)
    {z : Fin N → ℝ} (hgap : ∀ p q : Fin N, p < q → r_gap ≤ z q - z p) (x : Fin N) :
    ∑ y ∈ Finset.univ.erase x, dysonRate z x y ≤ 1 / r_gap ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm : ∀ y ∈ Finset.univ.erase x, dysonRate z x y ≤ ((N : ℝ) * r_gap ^ 2)⁻¹ := by
    intro y hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    rw [dysonRate_of_ne z hxy]
    refine inv_anti₀ (mul_pos hN_pos (sq_pos_of_pos hr))
      (mul_le_mul_of_nonneg_left ?_ hN_pos.le)
    have habs : r_gap ≤ |z x - z y| := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hr (hgap x y hlt))]; exact hgap x y hlt
      · rw [abs_of_pos (lt_of_lt_of_le hr (hgap y x hgt))]; exact hgap y x hgt
    rw [← sq_abs (z x - z y)]
    exact pow_le_pow_left₀ hr.le habs 2
  have hcard : ((Finset.univ.erase x).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_erase_le.trans (by simp))
  calc ∑ y ∈ Finset.univ.erase x, dysonRate z x y
      ≤ ∑ _y ∈ Finset.univ.erase x, ((N : ℝ) * r_gap ^ 2)⁻¹ := Finset.sum_le_sum hterm
    _ = ((Finset.univ.erase x).card : ℝ) * ((N : ℝ) * r_gap ^ 2)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * ((N : ℝ) * r_gap ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 1 / r_gap ^ 2 := by field_simp [hN_pos.ne', hr.ne']

/-- First-order Lipschitz displacement bound for a single `dysonStepMat h B` step. -/
theorem abs_dysonStepMat_mulVec_sub_le {N : ℕ} {B : Fin N → Fin N → ℝ}
    (hB_nn : ∀ u v, 0 ≤ B u v) {h M F : ℝ} (hh : 0 ≤ h) (hF : 0 ≤ F)
    (hB_sum : ∀ u : Fin N, ∑ v ∈ Finset.univ.erase u, B u v ≤ M)
    {v : Fin N → ℝ} (hv_bd : ∀ x, |v x| ≤ F) (x : Fin N) :
    |(dysonStepMat h B *ᵥ v) x - v x| ≤ 2 * (h * M) * F := by
  have hstep_abs : ∀ t : ℝ, 0 ≤ t → ∀ u : Fin N, |(dysonStepMat t B *ᵥ v) u| ≤ F :=
    fun t ht u ↦ by
      have hrow : ∑ y : Fin N, dysonStepMat t B u y = 1 := dysonStepMat_row_sum t B u
      have hnn : ∀ y, 0 ≤ dysonStepMat t B u y := fun y ↦ dysonStepMat_nonneg ht hB_nn u y
      calc |∑ y : Fin N, dysonStepMat t B u y * v y|
          ≤ ∑ y : Fin N, |dysonStepMat t B u y * v y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : Fin N, dysonStepMat t B u y * F := Finset.sum_le_sum fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (hnn y)]
            exact mul_le_mul_of_nonneg_left (hv_bd y) (hnn y)
        _ = F := by rw [← Finset.sum_mul, hrow, one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ (dysonStepMat t B *ᵥ v) x)
    (f' := fun t ↦ (dysonGenerator B *ᵥ (dysonStepMat t B *ᵥ v)) x)
    (fun t _ ↦ (hasDerivAt_dysonStepMat_mulVec B v t x).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact abs_dysonGenerator_mulVec_le hB_nn hF hB_sum (hstep_abs t ht.1) x)
    (convex_Icc 0 h) (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh)
  simp only [dysonStepMat_zero, Matrix.one_mulVec, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg hh] at hmvt
  linarith only [hmvt]

/-- Unified one-step expansion of `∑ x, φ (z' x) * Φ (v' x) - ∑ x, φ (z x) * Φ (v x)` combining
`abs_apply_dysonStepMat_sub_le`, `dysonStep_weight_expansion`, and Weyl's inequality. -/
theorem sum_weight_test_step_expansion {N : ℕ} (hN : 1 ≤ N)
    {h r_gap R_G K₁ K₂ L₂ lo hi B_Φ D₁ D₂ F : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hr : 0 < r_gap) (hRG : 0 ≤ R_G)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hL₂ : 0 ≤ L₂)
    (hBΦ : 0 ≤ B_Φ) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hF : 0 ≤ F)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ0 : ∀ u, |φ u| ≤ 1)
    (hφ1 : ∀ u, HasDerivAt φ (φ' u) u) (hφ2 : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hφ'bd : ∀ u, |φ' u| ≤ K₁) (hφ''bd : ∀ u, |φ'' u| ≤ K₂)
    (hφ''lip : ∀ a b, |φ'' a - φ'' b| ≤ L₂ * |a - b|)
    {Φ Φ' : ℝ → ℝ}
    (hΦ_deriv : ∀ u ∈ Set.Icc lo hi, HasDerivWithinAt Φ (Φ' u) (Set.Icc lo hi) u)
    (hΦ_bd : ∀ u ∈ Set.Icc lo hi, |Φ u| ≤ B_Φ)
    (hΦ'_bd : ∀ u ∈ Set.Icc lo hi, |Φ' u| ≤ D₁)
    (hΦ'_lip : ∀ u₁ ∈ Set.Icc lo hi, ∀ u₂ ∈ Set.Icc lo hi, |Φ' u₁ - Φ' u₂| ≤ D₂ * |u₁ - u₂|)
    {z : Fin N → ℝ} (hgap : ∀ p q : Fin N, p < q → r_gap ≤ z q - z p)
    (hz_bd : ∀ p : Fin N, |z p| ≤ 5)
    {v : Fin N → ℝ} (hv_range : ∀ x, v x ∈ Set.Icc lo hi) (hv_bd : ∀ x, |v x| ≤ F)
    {g_step : Fin N × Fin N → ℝ} (hH_bd : ‖gaussianEnsemble 2 N g_step‖ ≤ R_G)
    (hsmall : Real.sqrt (1 - Real.exp (-h)) * R_G ≤
      Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8) :
    let δ : ℝ := 1 - Real.exp (-h)
    let z' : Fin N → ℝ := dysonStep δ g_step z
    let v' : Fin N → ℝ := dysonStepMat h (dysonRate z) *ᵥ v
    let H := gaussianEnsemble 2 N g_step
    let B_det : ℝ := 5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
    |((∑ x : Fin N, φ (z' x) * Φ (v' x)) - ∑ x : Fin N, φ (z x) * Φ (v x)) -
      (h * ∑ x : Fin N, (φ (z x) * Φ' (v x) * (dysonGenerator (dysonRate z) *ᵥ v) x +
          (-(1 / 2 : ℝ) * z x +
            (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * φ' (z x) * Φ (v x) +
          (1 / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) +
        ∑ x : Fin N, (Real.sqrt (δ / (N : ℝ)) * φ' (z x) * Φ (v x)) * g_step (x, x) +
        ∑ x : Fin N, ((δ / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) * (g_step (x, x) ^ 2 - 1) +
        ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
          ((δ / Real.sqrt (1 - δ)) * φ' (z x) * Φ (v x) / (z x - z y)) *
            (‖H x y‖ ^ 2 - (N : ℝ)⁻¹))| ≤
      (N : ℝ) * (4 * (D₁ * F + D₂ * F ^ 2) * (h / r_gap ^ 2) ^ 2 +
        B_Φ * (K₁ * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap)) +
          K₂ * (h ^ 2 / (2 * (N : ℝ)) + h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          L₂ * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * K₁ * D₁ * F * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) := by
  intro δ z' v' H B_det
  have hB_sum : ∀ u : Fin N, ∑ y ∈ Finset.univ.erase u, dysonRate z u y ≤ 1 / r_gap ^ 2 :=
    sum_dysonRate_erase_le_inv_sq hN hr hgap
  have hz_mono : Monotone z := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · linarith [hgap a b hlt]
  have hv'_range : ∀ x : Fin N, v' x ∈ Set.Icc lo hi := fun x ↦ by
    have hrow := dysonStepMat_row_sum h (dysonRate z) x
    have hnn : ∀ y, 0 ≤ dysonStepMat h (dysonRate z) x y :=
      fun y ↦ dysonStepMat_nonneg hh0.le (dysonRate_nonneg z) x y
    refine ⟨?_, ?_⟩
    · calc lo = ∑ y : Fin N, dysonStepMat h (dysonRate z) x y * lo := by
            rw [← Finset.sum_mul, hrow, one_mul]
        _ ≤ ∑ y : Fin N, dysonStepMat h (dysonRate z) x y * v y :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hv_range y).1 (hnn y)
    · calc ∑ y : Fin N, dysonStepMat h (dysonRate z) x y * v y
          ≤ ∑ y : Fin N, dysonStepMat h (dysonRate z) x y * hi :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hv_range y).2 (hnn y)
        _ = hi := by rw [← Finset.sum_mul, hrow, one_mul]
  have hhr32 : Real.sqrt h * h = h ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hh0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hpt : ∀ x : Fin N,
      |φ (z' x) * Φ (v' x) - φ (z x) * Φ (v x) -
        (h * (φ (z x) * Φ' (v x) * (dysonGenerator (dysonRate z) *ᵥ v) x +
            (-(1 / 2 : ℝ) * z x +
              (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * φ' (z x) * Φ (v x) +
            (1 / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) +
          (Real.sqrt (δ / (N : ℝ)) * φ' (z x) * Φ (v x)) * g_step (x, x) +
          ((δ / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) * (g_step (x, x) ^ 2 - 1) +
          ∑ y ∈ Finset.univ.erase x,
            ((δ / Real.sqrt (1 - δ)) * φ' (z x) * Φ (v x) / (z x - z y)) *
              (‖H x y‖ ^ 2 - (N : ℝ)⁻¹))| ≤
        4 * (D₁ * F + D₂ * F ^ 2) * (h / r_gap ^ 2) ^ 2 +
        B_Φ * (K₁ * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap)) +
          K₂ * (h ^ 2 / (2 * (N : ℝ)) + h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          L₂ * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * K₁ * D₁ * F * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := fun x ↦ by
    have hp1 : |φ (z x) * (Φ (v' x) - Φ (v x) - h * Φ' (v x) *
        (dysonGenerator (dysonRate z) *ᵥ v) x)| ≤
        4 * (D₁ * F + D₂ * F ^ 2) * (h / r_gap ^ 2) ^ 2 := by
      rw [abs_mul]
      have h1 := abs_apply_dysonStepMat_sub_le (dysonRate_nonneg z) hh0.le
        (by positivity : 0 ≤ 1 / r_gap ^ 2) hF hD₁ hD₂ hB_sum hΦ_deriv hΦ'_bd hΦ'_lip
        hv_range hv_bd x
      rw [show h * (1 / r_gap ^ 2) = h / r_gap ^ 2 by ring] at h1
      calc |φ (z x)| * |Φ (v' x) - Φ (v x) - h * Φ' (v x) *
              (dysonGenerator (dysonRate z) *ᵥ v) x|
          ≤ 1 * (4 * (D₁ * F + D₂ * F ^ 2) * (h / r_gap ^ 2) ^ 2) :=
            mul_le_mul (hφ0 (z x)) h1 (abs_nonneg _) zero_le_one
        _ = 4 * (D₁ * F + D₂ * F ^ 2) * (h / r_gap ^ 2) ^ 2 := one_mul _
    have hp2 : |(φ (z' x) - φ (z x) -
          (Real.sqrt (δ / (N : ℝ)) * φ' (z x) * g_step (x, x) +
            (h / (N : ℝ)) * φ' (z x) * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹ +
            h * (-(1 / 2 : ℝ) * z x * φ' (z x) + (1 / (2 * (N : ℝ))) * φ'' (z x)) +
            (δ / (2 * (N : ℝ))) * φ'' (z x) * (g_step (x, x) ^ 2 - 1) +
            (δ / Real.sqrt (1 - δ)) * φ' (z x) *
              ∑ y ∈ Finset.univ.erase x, (‖H x y‖ ^ 2 - (N : ℝ)⁻¹) / (z x - z y))) *
          Φ (v x)| ≤
        B_Φ * (K₁ * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap)) +
          K₂ * (h ^ 2 / (2 * (N : ℝ)) + h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          L₂ * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) := by
      have hw := dysonStep_weight_expansion hN hh0 hh1 hr (by norm_num : (0 : ℝ) ≤ 5) hRG
        hK₁ hK₂ hL₂ hφ1 hφ2 hφ'bd hφ''bd hφ''lip hgap hz_bd hH_bd hsmall x
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hΦ_bd (v x) (hv_range x)) hw (abs_nonneg _) hBΦ
    have hp3 : |(φ (z' x) - φ (z x)) * (Φ (v' x) - Φ (v x))| ≤
        2 * K₁ * D₁ * F * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := by
      have hφ_diff : |φ (z' x) - φ (z x)| ≤ K₁ * (Real.sqrt h * (R_G + 5)) := by
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ ↦ (hφ1 u).hasDerivWithinAt)
          (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hφ'bd u)
          convex_univ (Set.mem_univ (z x)) (Set.mem_univ (z' x))
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left
          (abs_dysonStep_sub_self_le hh0 hh1 (by norm_num) hz_mono hz_bd hH_bd x) hK₁)
      have hΦ_diff : |Φ (v' x) - Φ (v x)| ≤ D₁ * (2 * (h / r_gap ^ 2) * F) := by
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          hΦ_deriv (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hΦ'_bd u hu)
          (convex_Icc lo hi) (hv_range x) (hv'_range x)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
        have hstep := abs_dysonStepMat_mulVec_sub_le (dysonRate_nonneg z) hh0.le hF hB_sum hv_bd x
        rw [show h * (1 / r_gap ^ 2) = h / r_gap ^ 2 by ring] at hstep
        exact hm.trans (mul_le_mul_of_nonneg_left hstep hD₁)
      rw [abs_mul]
      calc |φ (z' x) - φ (z x)| * |Φ (v' x) - Φ (v x)|
          ≤ (K₁ * (Real.sqrt h * (R_G + 5))) * (D₁ * (2 * (h / r_gap ^ 2) * F)) :=
            mul_le_mul hφ_diff hΦ_diff (abs_nonneg _) (by positivity)
        _ = 2 * K₁ * D₁ * F * (R_G + 5) * (Real.sqrt h * h) / r_gap ^ 2 := by ring
        _ = 2 * K₁ * D₁ * F * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := by rw [hhr32]
    have hsplit : φ (z' x) * Φ (v' x) - φ (z x) * Φ (v x) -
          (h * (φ (z x) * Φ' (v x) * (dysonGenerator (dysonRate z) *ᵥ v) x +
              (-(1 / 2 : ℝ) * z x +
                (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * φ' (z x) * Φ (v x) +
              (1 / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) +
            (Real.sqrt (δ / (N : ℝ)) * φ' (z x) * Φ (v x)) * g_step (x, x) +
            ((δ / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) * (g_step (x, x) ^ 2 - 1) +
            ∑ y ∈ Finset.univ.erase x,
              ((δ / Real.sqrt (1 - δ)) * φ' (z x) * Φ (v x) / (z x - z y)) *
                (‖H x y‖ ^ 2 - (N : ℝ)⁻¹)) =
        φ (z x) * (Φ (v' x) - Φ (v x) - h * Φ' (v x) * (dysonGenerator (dysonRate z) *ᵥ v) x) +
        (φ (z' x) - φ (z x) -
          (Real.sqrt (δ / (N : ℝ)) * φ' (z x) * g_step (x, x) +
            (h / (N : ℝ)) * φ' (z x) * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹ +
            h * (-(1 / 2 : ℝ) * z x * φ' (z x) + (1 / (2 * (N : ℝ))) * φ'' (z x)) +
            (δ / (2 * (N : ℝ))) * φ'' (z x) * (g_step (x, x) ^ 2 - 1) +
            (δ / Real.sqrt (1 - δ)) * φ' (z x) *
              ∑ y ∈ Finset.univ.erase x, (‖H x y‖ ^ 2 - (N : ℝ)⁻¹) / (z x - z y))) *
          Φ (v x) +
        (φ (z' x) - φ (z x)) * (Φ (v' x) - Φ (v x)) := by
      have hoff : ∑ y ∈ Finset.univ.erase x,
            ((δ / Real.sqrt (1 - δ)) * φ' (z x) * Φ (v x) / (z x - z y)) *
              (‖H x y‖ ^ 2 - (N : ℝ)⁻¹) =
          (δ / Real.sqrt (1 - δ)) * φ' (z x) *
            (∑ y ∈ Finset.univ.erase x, (‖H x y‖ ^ 2 - (N : ℝ)⁻¹) / (z x - z y)) *
            Φ (v x) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hoff]; ring
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith only [hp1, hp2, hp3])
  have hsum_eq : ((∑ x : Fin N, φ (z' x) * Φ (v' x)) - ∑ x : Fin N, φ (z x) * Φ (v x)) -
        (h * ∑ x : Fin N, (φ (z x) * Φ' (v x) * (dysonGenerator (dysonRate z) *ᵥ v) x +
            (-(1 / 2 : ℝ) * z x +
              (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * φ' (z x) * Φ (v x) +
            (1 / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) +
          ∑ x : Fin N, (Real.sqrt (δ / (N : ℝ)) * φ' (z x) * Φ (v x)) * g_step (x, x) +
          ∑ x : Fin N, ((δ / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) * (g_step (x, x) ^ 2 - 1) +
          ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
            ((δ / Real.sqrt (1 - δ)) * φ' (z x) * Φ (v x) / (z x - z y)) *
              (‖H x y‖ ^ 2 - (N : ℝ)⁻¹)) =
      ∑ x : Fin N, (φ (z' x) * Φ (v' x) - φ (z x) * Φ (v x) -
        (h * (φ (z x) * Φ' (v x) * (dysonGenerator (dysonRate z) *ᵥ v) x +
            (-(1 / 2 : ℝ) * z x +
              (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * φ' (z x) * Φ (v x) +
            (1 / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) +
          (Real.sqrt (δ / (N : ℝ)) * φ' (z x) * Φ (v x)) * g_step (x, x) +
          ((δ / (2 * (N : ℝ))) * φ'' (z x) * Φ (v x)) * (g_step (x, x) ^ 2 - 1) +
          ∑ y ∈ Finset.univ.erase x,
            ((δ / Real.sqrt (1 - δ)) * φ' (z x) * Φ (v x) / (z x - z y)) *
              (‖H x y‖ ^ 2 - (N : ℝ)⁻¹))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hsum_eq]
  calc |∑ x : Fin N, _|
      ≤ ∑ x : Fin N, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Fin N, _ := Finset.sum_le_sum fun x _ ↦ hpt x
    _ = (N : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma fin_filter_lt_succ_sum {L : ℕ} (f : Fin L → ℝ) {m : ℕ} (hm : m < L) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ r.val < m + 1), f r) -
      (∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ r.val < m), f r) = f ⟨m, hm⟩ := by
  have hset : Finset.univ.filter (fun r : Fin L ↦ r.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun r : Fin L ↦ r.val < m)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨m, hm⟩ : Fin L) ∉ Finset.univ.filter (fun r : Fin L ↦ r.val < m) := by simp
  rw [hset, Finset.sum_insert hnotmem, add_sub_cancel_right]

private lemma fin_filter_lt_sum_eq_range {L : ℕ} (f : ℕ → ℝ) {n : ℕ} (hn : n ≤ L) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ r.val < n), f r.val) =
      ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : m < L := Nat.lt_of_succ_le hn
    have h1 := fin_filter_lt_succ_sum (fun r : Fin L ↦ f r.val) hm
    rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hn)]
    linarith only [h1]

/-- Unified high-probability martingale concentration for the one-step expansion of
`E m = ∑ x, φ (z m x) * Φ (v m x)` along `dysonChain` and `dysonProp`: bundles the diagonal
Gaussian martingale (controlled under quadratic variation `≤ V_cap`) and the two `O(h)` Doob-`L²`
centered fluctuation martingales into a single bad set `Bad`. -/
theorem prob_step_expansion_martingales_compl_le {N K k₀ L : ℕ} (hN : 1 ≤ N) (hkL : k₀ + L ≤ K)
    {h r_gap R_G K₁ K₂ L₂ lo hi B_Φ D₁ D₂ F V_cap lam_diag lam_err : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hr : 0 < r_gap) (hRG : 0 ≤ R_G)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hL₂ : 0 ≤ L₂)
    (hBΦ : 0 ≤ B_Φ) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hF : 0 ≤ F)
    (hV : 0 < V_cap) (hlam_d : 0 ≤ lam_diag) (hlam_e : 0 < lam_err)
    (hsmall : Real.sqrt (1 - Real.exp (-h)) * R_G ≤
      Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8)
    (x₀ : Fin N → ℝ)
    {f₀ : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ}
    (hf₀_meas : ∀ x : Fin N, Measurable fun g ↦ f₀ g x)
    (hf₀_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → f₀ g₁ = f₀ g₂)
    (hf₀_mem : ∀ g x, f₀ g x ∈ Set.Icc lo hi) (hf₀_abs : ∀ g x, |f₀ g x| ≤ F)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ0 : ∀ u, |φ u| ≤ 1)
    (hφ1 : ∀ u, HasDerivAt φ (φ' u) u) (hφ2 : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hφ'bd : ∀ u, |φ' u| ≤ K₁) (hφ''bd : ∀ u, |φ'' u| ≤ K₂)
    (hφ''lip : ∀ a b, |φ'' a - φ'' b| ≤ L₂ * |a - b|)
    {Φ Φ' : ℝ → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_deriv : ∀ u ∈ Set.Icc lo hi, HasDerivWithinAt Φ (Φ' u) (Set.Icc lo hi) u)
    (hΦ_bd : ∀ u ∈ Set.Icc lo hi, |Φ u| ≤ B_Φ)
    (hΦ'_bd : ∀ u ∈ Set.Icc lo hi, |Φ' u| ≤ D₁)
    (hΦ'_lip : ∀ u₁ ∈ Set.Icc lo hi, ∀ u₂ ∈ Set.Icc lo hi, |Φ' u₁ - Φ' u₂| ≤ D₂ * |u₁ - u₂|) :
    let δ : ℝ := 1 - Real.exp (-h)
    let z : (Fin K → Fin N × Fin N → ℝ) → ℕ → Fin N → ℝ :=
      fun g m ↦ dysonChain δ (extendNoise g) x₀ (k₀ + m)
    let v : (Fin K → Fin N × Fin N → ℝ) → ℕ → Fin N → ℝ :=
      fun g m ↦ dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ
        f₀ g
    let B_det : ℝ := 5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
    let Rem_step : ℝ :=
      (N : ℝ) * (4 * (D₁ * F + D₂ * F ^ 2) * (h / r_gap ^ 2) ^ 2 +
        B_Φ * (K₁ * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap)) +
          K₂ * (h ^ 2 / (2 * (N : ℝ)) + h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          L₂ * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * K₁ * D₁ * F * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
    ∃ Bad : Set (Fin K → Fin N × Fin N → ℝ),
      (dysonChainMeasure N K).real Bad ≤
        2 * Real.exp (-(lam_diag ^ 2) / (2 * V_cap)) +
          ((L : ℝ) * h ^ 2 * ((K₂ * B_Φ) ^ 2 / 2 + 8 * (N : ℝ) ^ 2 * (K₁ * B_Φ / r_gap) ^ 2)) /
            lam_err ^ 2 ∧
      ∀ g, g ∉ Bad →
        (∀ m < L, ∀ p q : Fin N, p < q → r_gap ≤ z g m q - z g m p) →
        (∀ m < L, ∀ a : Fin N, |z g m a| ≤ 5) →
        (∀ m : Fin L, ‖gaussianEnsemble 2 N (g ⟨k₀ + m.val, by omega⟩)‖ ≤ R_G) →
        ∃ M S_err : ℕ → ℝ, M 0 = 0 ∧ S_err 0 = 0 ∧
          (∀ n ≤ L, |S_err n| ≤ 2 * lam_err) ∧
          (∀ n ≤ L,
            (∑ m ∈ Finset.range n, (h / (N : ℝ)) * ∑ x : Fin N,
              (φ' (z g m x) * Φ (v g m x)) ^ 2) ≤ V_cap → |M n| ≤ lam_diag) ∧
          (∀ m < L,
            |((∑ x : Fin N, φ (z g (m + 1) x) * Φ (v g (m + 1) x)) -
                ∑ x : Fin N, φ (z g m x) * Φ (v g m x)) -
              (h * ∑ x : Fin N,
                (φ (z g m x) * Φ' (v g m x) * (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x +
                  (-(1 / 2 : ℝ) * z g m x +
                    (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z g m x - z g m y)⁻¹) *
                    φ' (z g m x) * Φ (v g m x) +
                  (1 / (2 * (N : ℝ))) * φ'' (z g m x) * Φ (v g m x)) +
                (M (m + 1) - M m) + (S_err (m + 1) - S_err m))| ≤ Rem_step) := by
  intro δ z v B_det Rem_step
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh0)]
  have hδ_le_h : δ ≤ h := by
    dsimp only [δ]; linarith [Real.add_one_le_exp (-h)]
  have h1d_ge : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
  have hsqrt1d_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - δ) := by
    have : (1 / 4 : ℝ) ≤ 1 - δ := by linarith
    have h1 : Real.sqrt (1 / 4) ≤ Real.sqrt (1 - δ) := Real.sqrt_le_sqrt this
    have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hδ_div_le : δ / Real.sqrt (1 - δ) ≤ 2 * h := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsqrt1d_ge)]; nlinarith
  have hφ'_meas : Measurable φ' :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hφ2 u).continuousAt).measurable
  have hφ''_meas : Measurable φ'' := by
    refine (continuous_iff_continuousAt.mpr fun u ↦ ?_).measurable
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (L₂ + 1), by positivity, fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    calc |φ'' x - φ'' u| ≤ L₂ * |x - u| := hφ''lip x u
      _ ≤ (L₂ + 1) * |x - u| := by nlinarith [abs_nonneg (x - u)]
      _ < (L₂ + 1) * (ε / (L₂ + 1)) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hz_meas : ∀ (m : ℕ) (x : Fin N), Measurable fun g ↦ z g m x := fun m x ↦
    (measurable_pi_apply x).comp (measurable_dysonChain K δ x₀ (k₀ + m))
  have hv_meas : ∀ (m : ℕ) (x : Fin N), Measurable fun g ↦ v g m x := fun m x ↦ by
    dsimp only [v]; simp_rw [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun c _ ↦
      (measurable_dysonProp_of_nonneg hh0.le (fun _ _ u' v' ↦ dysonRate_nonneg _ u' v')
        (fun j u' v' ↦ measurable_dysonRate (measurable_dysonChain K δ x₀ j) u' v')
        (Nat.le_add_right k₀ m) x c).mul (hf₀_meas c)
  have hz_adapt : ∀ (m : ℕ) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m → g₁ r = g₂ r) → z g₁ m = z g₂ m := fun m _ _ h12 ↦
    dysonChain_adapted_fin δ x₀ (k₀ + m) h12
  have hv_adapt : ∀ (m : ℕ) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m → g₁ r = g₂ r) → v g₁ m = v g₂ m := fun m g₁ g₂ h12 ↦ by
    dsimp only [v]
    rw [dysonProp_rate_adapted δ h x₀ k₀ (k₀ + m) (k₀ + m) (Nat.le_add_right k₀ m)
      (Nat.le_succ _) h12, hf₀_adapt g₁ g₂ fun r hr ↦ h12 r (by omega)]
  have hv_mem : ∀ (g : Fin K → Fin N × Fin N → ℝ) (m : ℕ) (x : Fin N),
      v g m x ∈ Set.Icc lo hi ∧ |v g m x| ≤ F := fun g m x ↦
    dysonProp_mulVec_mem_Icc_and_abs_le hh0.le (fun _ u' v' ↦ dysonRate_nonneg _ u' v')
      k₀ (k₀ + m) (hf₀_mem g) (hf₀_abs g) x
  let c : Fin L → (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ :=
    fun m g x ↦ Real.sqrt (δ / (N : ℝ)) * φ' (z g m.val x) * Φ (v g m.val x)
  let a₂ : Fin L → (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ :=
    fun m g x ↦ (δ / (2 * (N : ℝ))) * φ'' (z g m.val x) * Φ (v g m.val x)
  let b_off : Fin L → (Fin K → Fin N × Fin N → ℝ) → Fin N → Fin N → ℝ :=
    fun m g x y ↦ if r_gap ≤ |z g m.val x - z g m.val y| then
      (δ / Real.sqrt (1 - δ)) * φ' (z g m.val x) * Φ (v g m.val x) / (z g m.val x - z g m.val y)
    else 0
  let M_fn : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
      ∑ x : Fin N, c m g x * g ⟨k₀ + m.val, by omega⟩ (x, x)
  let Q_fn : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n), ∑ x : Fin N, (c m g x) ^ 2
  let S₂_fn : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
      ∑ x : Fin N, a₂ m g x * (g ⟨k₀ + m.val, by omega⟩ (x, x) ^ 2 - 1)
  let S_off_fn : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
      ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
        b_off m g x y * (‖gaussianEnsemble 2 N (g ⟨k₀ + m.val, by omega⟩) x y‖ ^ 2 - (N : ℝ)⁻¹)
  let Bad₁ := {g | ∃ n ≤ L, lam_diag ≤ |M_fn n g| ∧ Q_fn n g ≤ V_cap}
  let Bad₂ := {g | ∃ n ≤ L, lam_err ≤ |S₂_fn n g|}
  let Bad₃ := {g | ∃ n ≤ L, lam_err ≤ |S_off_fn n g|}
  have hBad₁ : (dysonChainMeasure N K).real Bad₁ ≤ 2 * Real.exp (-(lam_diag ^ 2) / (2 * V_cap)) :=
    prob_exists_abs_adapted_diag_martingale_ge_le hkL c hV hlam_d
      (fun m x ↦ (measurable_const.mul (hφ'_meas.comp (hz_meas m.val x))).mul
        (hΦ_meas.comp (hv_meas m.val x)))
      (fun m g₁ g₂ h12 ↦ by
        ext x; dsimp only [c]; rw [hz_adapt m.val g₁ g₂ h12, hv_adapt m.val g₁ g₂ h12])
  have hBad₂ : (dysonChainMeasure N K).real Bad₂ ≤
      (2 * (L : ℝ) * (N : ℝ) ^ 2 * ((h / (2 * (N : ℝ))) * K₂ * B_Φ) ^ 2) / lam_err ^ 2 :=
    prob_exists_abs_diag_sq_martingale_ge_le hkL a₂ (by positivity) hlam_e
      (fun m x ↦ (measurable_const.mul (hφ''_meas.comp (hz_meas m.val x))).mul
        (hΦ_meas.comp (hv_meas m.val x)))
      (fun m g x ↦ by
        dsimp only [a₂]; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hδ_le_h (by positivity))
          (hφ''bd _) (abs_nonneg _) (by positivity))
          (hΦ_bd _ (hv_mem g m.val x).1) (abs_nonneg _) (by positivity))
      (fun m g₁ g₂ h12 ↦ by
        ext x; dsimp only [a₂]; rw [hz_adapt m.val g₁ g₂ h12, hv_adapt m.val g₁ g₂ h12])
  have hBad₃ : (dysonChainMeasure N K).real Bad₃ ≤
      (2 * (L : ℝ) * (N : ℝ) ^ 2 * (2 * h * K₁ * B_Φ / r_gap) ^ 2) / lam_err ^ 2 :=
    prob_exists_abs_offdiag_sq_martingale_ge_le hN hkL b_off (by positivity) hlam_e
      (fun m x y ↦ Measurable.ite
        (measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((hz_meas m.val x).sub (hz_meas m.val y))))
        (((measurable_const.mul (hφ'_meas.comp (hz_meas m.val x))).mul
          (hΦ_meas.comp (hv_meas m.val x))).div ((hz_meas m.val x).sub (hz_meas m.val y)))
        measurable_const)
      (fun m g x y _ ↦ by
        dsimp only [b_off]; split_ifs with hxy
        · rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          refine div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul hδ_div_le (hφ'bd _) (abs_nonneg _) (by positivity))
              (hΦ_bd _ (hv_mem g m.val x).1) (abs_nonneg _) (by positivity)) hr hxy
        · rw [abs_zero]; positivity)
      (fun m g₁ g₂ h12 ↦ by
        ext x y; dsimp only [b_off]; rw [hz_adapt m.val g₁ g₂ h12, hv_adapt m.val g₁ g₂ h12])
  refine ⟨Bad₁ ∪ (Bad₂ ∪ Bad₃), ?_, ?_⟩
  · have h1 := measureReal_union_le (μ := dysonChainMeasure N K) Bad₁ (Bad₂ ∪ Bad₃)
    have h2 := measureReal_union_le (μ := dysonChainMeasure N K) Bad₂ Bad₃
    have halg : (2 * (L : ℝ) * (N : ℝ) ^ 2 * ((h / (2 * (N : ℝ))) * K₂ * B_Φ) ^ 2) / lam_err ^ 2 +
        (2 * (L : ℝ) * (N : ℝ) ^ 2 * (2 * h * K₁ * B_Φ / r_gap) ^ 2) / lam_err ^ 2 =
        ((L : ℝ) * h ^ 2 * ((K₂ * B_Φ) ^ 2 / 2 + 8 * (N : ℝ) ^ 2 * (K₁ * B_Φ / r_gap) ^ 2)) /
          lam_err ^ 2 := by field_simp [hN_pos.ne', hlam_e.ne', hr.ne']; ring
    linarith only [h1, h2, hBad₁, hBad₂, hBad₃, halg]
  · intro g hg hgap hedge hH
    have hg1 : g ∉ Bad₁ := fun h1 ↦ hg (Or.inl h1)
    have hg2 : g ∉ Bad₂ := fun h2 ↦ hg (Or.inr (Or.inl h2))
    have hg3 : g ∉ Bad₃ := fun h3 ↦ hg (Or.inr (Or.inr h3))
    refine ⟨fun n ↦ M_fn n g, fun n ↦ S₂_fn n g + S_off_fn n g, by simp [M_fn],
      by simp [S₂_fn, S_off_fn], ?_, ?_, ?_⟩
    · intro n hn
      have h2 : |S₂_fn n g| ≤ lam_err := le_of_not_ge fun hge ↦ hg2 ⟨n, hn, hge⟩
      have h3 : |S_off_fn n g| ≤ lam_err := le_of_not_ge fun hge ↦ hg3 ⟨n, hn, hge⟩
      exact (abs_add_le _ _).trans (by linarith only [h2, h3])
    · intro n hn hQ_le
      have hQ_cmp : Q_fn n g ≤ V_cap := by
        have hterm : ∀ m : Fin L, ∑ x : Fin N, (c m g x) ^ 2 ≤
            (h / (N : ℝ)) * ∑ x : Fin N, (φ' (z g m.val x) * Φ (v g m.val x)) ^ 2 := fun m ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          dsimp only [c]; rw [mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ_le_h hN_pos.le)
            (sq_nonneg _)
        calc Q_fn n g ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
                (h / (N : ℝ)) * ∑ x : Fin N, (φ' (z g m.val x) * Φ (v g m.val x)) ^ 2 :=
              Finset.sum_le_sum fun m _ ↦ hterm m
          _ = ∑ m ∈ Finset.range n,
                (h / (N : ℝ)) * ∑ x : Fin N, (φ' (z g m x) * Φ (v g m x)) ^ 2 :=
              fin_filter_lt_sum_eq_range
                (fun m ↦ (h / (N : ℝ)) * ∑ x : Fin N, (φ' (z g m x) * Φ (v g m x)) ^ 2) hn
          _ ≤ V_cap := hQ_le
      exact le_of_not_ge fun hge ↦ hg1 ⟨n, hn, hge, hQ_cmp⟩
    · intro m hm
      have hzm1 : z g (m + 1) = dysonStep δ (g ⟨k₀ + m, by omega⟩) (z g m) := by
        dsimp only [z]
        rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, dysonChain_succ,
          extendNoise_of_lt g (by omega)]
      have hvm1 : v g (m + 1) = dysonStepMat h (dysonRate (z g m)) *ᵥ v g m := by
        dsimp only [v, z]
        rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega,
          dysonProp_succ_right _ h (Nat.le_add_right k₀ m), Matrix.mulVec_mulVec]
      have hM_inc : M_fn (m + 1) g - M_fn m g =
          ∑ x : Fin N, (Real.sqrt (δ / (N : ℝ)) * φ' (z g m x) * Φ (v g m x)) *
            g ⟨k₀ + m, by omega⟩ (x, x) :=
        fin_filter_lt_succ_sum (fun r : Fin L ↦
          ∑ x : Fin N, c r g x * g ⟨k₀ + r.val, by omega⟩ (x, x)) hm
      have hS2_inc : S₂_fn (m + 1) g - S₂_fn m g =
          ∑ x : Fin N, ((δ / (2 * (N : ℝ))) * φ'' (z g m x) * Φ (v g m x)) *
            (g ⟨k₀ + m, by omega⟩ (x, x) ^ 2 - 1) :=
        fin_filter_lt_succ_sum (fun r : Fin L ↦
          ∑ x : Fin N, a₂ r g x * (g ⟨k₀ + r.val, by omega⟩ (x, x) ^ 2 - 1)) hm
      have hSoff_inc : S_off_fn (m + 1) g - S_off_fn m g =
          ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
            ((δ / Real.sqrt (1 - δ)) * φ' (z g m x) * Φ (v g m x) / (z g m x - z g m y)) *
              (‖gaussianEnsemble 2 N (g ⟨k₀ + m, by omega⟩) x y‖ ^ 2 - (N : ℝ)⁻¹) := by
        rw [fin_filter_lt_succ_sum (fun r : Fin L ↦
          ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
            b_off r g x y *
              (‖gaussianEnsemble 2 N (g ⟨k₀ + r.val, by omega⟩) x y‖ ^ 2 - (N : ℝ)⁻¹)) hm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
        have hxy_gap : r_gap ≤ |z g m x - z g m y| := by
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hy) with hlt | hgt
          · rw [abs_of_pos (lt_of_lt_of_le hr (hgap m hm y x hlt))]; exact hgap m hm y x hlt
          · rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hr (hgap m hm x y hgt))]
            exact hgap m hm x y hgt
        simp only [b_off, hxy_gap, ↓reduceIte]
      have hexp := sum_weight_test_step_expansion hN hh0 hh1 hr hRG hK₁ hK₂ hL₂ hBΦ hD₁ hD₂ hF
        hφ0 hφ1 hφ2 hφ'bd hφ''bd hφ''lip hΦ_deriv hΦ_bd hΦ'_bd hΦ'_lip
        (hgap m hm) (hedge m hm) (fun x ↦ (hv_mem g m x).1) (fun x ↦ (hv_mem g m x).2)
        (hH ⟨m, hm⟩) hsmall
      have hS_inc : (S₂_fn (m + 1) g + S_off_fn (m + 1) g) - (S₂_fn m g + S_off_fn m g) =
          (S₂_fn (m + 1) g - S₂_fn m g) + (S_off_fn (m + 1) g - S_off_fn m g) := by ring
      rw [hzm1, hvm1, hM_inc, hS_inc, hS2_inc, hSoff_inc]
      rw [← add_assoc (h * _ + _)]; exact hexp

end UnifiedStepExpansion

/-! ### Section 3: High-probability weighted `L¹` (two-sided) and weighted `L²` energy bounds -/

section WeightedEnergyBounds

/-- Deterministic strong-induction Grönwall upper bound for a discrete energy `E` driven by
martingale increments `M, S_err` with quadratic-variation stopping condition `∑ Q ≤ V_cap`. -/
theorem discrete_gronwall_martingale_upper {L : ℕ}
    {α E₀ V_cap lam_diag lam_err Rem_add Q_max : ℝ}
    (hα : 0 ≤ α) (hE₀ : 0 ≤ E₀) (hlam_d : 0 ≤ lam_diag) (hlam_e : 0 ≤ lam_err)
    (hRem : 0 ≤ Rem_add) (hQmax : 0 ≤ Q_max) (hV_ge : (L : ℝ) * Q_max ≤ V_cap)
    {E Q M S_err : ℕ → ℝ} (hE_nn : 0 ≤ E 0) (hE0_le : E 0 ≤ E₀)
    (hM0 : M 0 = 0) (hS0 : S_err 0 = 0)
    (hS_bd : ∀ k ≤ L, |S_err k| ≤ 2 * lam_err)
    (hM_bd : ∀ k ≤ L, (∑ m ∈ Finset.range k, Q m) ≤ V_cap → |M k| ≤ lam_diag)
    (hQ_step : ∀ m < L,
      E m ≤ Real.exp ((L : ℝ) * α) * (E₀ + (lam_diag + 2 * lam_err + (L : ℝ) * Rem_add)) →
      Q m ≤ Q_max)
    (hstep : ∀ m < L,
      E (m + 1) - E m ≤ α * E m + (M (m + 1) - M m) + (S_err (m + 1) - S_err m) + Rem_add) :
    ∀ n ≤ L, E n ≤
      Real.exp ((L : ℝ) * α) * (E₀ + (lam_diag + 2 * lam_err + (L : ℝ) * Rem_add)) := by
  set M_pert : ℝ := lam_diag + 2 * lam_err + (L : ℝ) * Rem_add
  set E_cap : ℝ := Real.exp ((L : ℝ) * α) * (E₀ + M_pert)
  have hMpert_nn : 0 ≤ M_pert := by dsimp only [M_pert]; positivity
  have haux : ∀ n ≤ L, ∀ r ≤ n, E r ≤ E_cap := fun n ↦ by
    induction n with
    | zero =>
      intro _ r hr0; obtain rfl : r = 0 := Nat.le_zero.mp hr0
      have hexp1 : 1 ≤ Real.exp ((L : ℝ) * α) := Real.one_le_exp (by positivity)
      calc E 0 ≤ E₀ + M_pert := by linarith only [hE0_le, hMpert_nn]
        _ ≤ Real.exp ((L : ℝ) * α) * (E₀ + M_pert) := by nlinarith only [hexp1, hE₀, hMpert_nn]
    | succ n ih =>
      intro hn1 r hr_le
      have hprev := ih (Nat.le_of_succ_le hn1)
      rcases Nat.lt_or_eq_of_le hr_le with hlt | rfl
      · exact hprev r (Nat.le_of_lt_succ hlt)
      · have hMk : ∀ k ≤ n + 1, |M k| ≤ lam_diag := fun k hk ↦ hM_bd k (le_trans hk hn1) <|
          calc ∑ m ∈ Finset.range k, Q m
              ≤ ∑ _m ∈ Finset.range k, Q_max := Finset.sum_le_sum fun m hm ↦ hQ_step m
                (lt_of_lt_of_le (Finset.mem_range.mp hm) (le_trans hk hn1))
                (hprev m (by have := Finset.mem_range.mp hm; omega))
            _ = (k : ℝ) * Q_max := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ (L : ℝ) * Q_max := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_trans hk hn1))
                hQmax
            _ ≤ V_cap := hV_ge
        let S_up : ℕ → ℝ := fun k ↦ M k + S_err k + (k : ℝ) * Rem_add
        have hSup_bd : ∀ k ≤ n + 1, S_up k ≤ M_pert := fun k hk ↦ by
          have h3 : (k : ℝ) * Rem_add ≤ (L : ℝ) * Rem_add :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_trans hk hn1)) hRem
          dsimp only [S_up, M_pert]
          linarith only [(abs_le.mp (hMk k hk)).2, (abs_le.mp (hS_bd k (le_trans hk hn1))).2, h3]
        have hstep_up : ∀ m < n + 1, E (m + 1) - E m ≤ α * E m + (S_up (m + 1) - S_up m) :=
          fun m hm ↦ by
            have h1 := hstep m (lt_of_lt_of_le hm hn1)
            have hS : S_up (m + 1) - S_up m = (M (m + 1) - M m) + (S_err (m + 1) - S_err m) +
                Rem_add := by dsimp only [S_up]; push_cast; ring
            linarith only [h1, hS]
        have hgr := discrete_gronwall_upper hα (by simp [S_up, hM0, hS0]) hSup_bd
          (by linarith only [hE_nn, hMpert_nn]) hstep_up
        have hexp_le : Real.exp (((n + 1 : ℕ) : ℝ) * α) ≤ Real.exp ((L : ℝ) * α) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn1) hα)
        exact hgr.trans (mul_le_mul hexp_le (by linarith only [hE0_le])
          (by linarith only [hE_nn, hMpert_nn]) (Real.exp_pos _).le)
  exact fun n hn ↦ haux L le_rfl n hn

private lemma discrete_gronwall_martingale_lower {L : ℕ}
    {α V_cap lam_diag lam_err Rem_step Q_max : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hlam_d : 0 ≤ lam_diag) (hlam_e : 0 ≤ lam_err)
    (hRem : 0 ≤ Rem_step) (hQmax : 0 ≤ Q_max) (hV_ge : (L : ℝ) * Q_max ≤ V_cap)
    {E Q M S_err : ℕ → ℝ} (hE_nn : 0 ≤ E 0) (hM0 : M 0 = 0) (hS0 : S_err 0 = 0)
    (hS_bd : ∀ k ≤ L, |S_err k| ≤ 2 * lam_err)
    (hM_bd : ∀ k ≤ L, (∑ m ∈ Finset.range k, Q m) ≤ V_cap → |M k| ≤ lam_diag)
    (hQ_all : ∀ m < L, Q m ≤ Q_max)
    (hstep : ∀ m < L,
      -α * E m + (M (m + 1) - M m) + (S_err (m + 1) - S_err m) - Rem_step ≤ E (m + 1) - E m) :
    ∀ n ≤ L,
      Real.exp (-2 * (L : ℝ) * α) * E 0 - 2 * (lam_diag + 2 * lam_err + (L : ℝ) * Rem_step) ≤
        E n := by
  set M_pert : ℝ := lam_diag + 2 * lam_err + (L : ℝ) * Rem_step
  have hMpert_nn : 0 ≤ M_pert := by dsimp only [M_pert]; positivity
  have hMk_all : ∀ k ≤ L, |M k| ≤ lam_diag := fun k hk ↦ hM_bd k hk <|
    calc ∑ m ∈ Finset.range k, Q m
        ≤ ∑ _m ∈ Finset.range k, Q_max :=
          Finset.sum_le_sum fun m hm ↦ hQ_all m (lt_of_lt_of_le (Finset.mem_range.mp hm) hk)
      _ = (k : ℝ) * Q_max := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (L : ℝ) * Q_max := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hQmax
      _ ≤ V_cap := hV_ge
  intro n hn
  let S_lo : ℕ → ℝ := fun k ↦ M k + S_err k - (k : ℝ) * Rem_step
  have hSlo_bd : ∀ k ≤ n, |S_lo k| ≤ M_pert := fun k hk ↦ by
    have hkL' : k ≤ L := le_trans hk hn
    have htri : |S_lo k| ≤ |M k| + |S_err k| + |(k : ℝ) * Rem_step| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h3 : |(k : ℝ) * Rem_step| ≤ (L : ℝ) * Rem_step := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hRem)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkL') hRem
    dsimp only [M_pert]; linarith only [htri, hMk_all k hkL', hS_bd k hkL', h3]
  have hstep_lo : ∀ m < n, -α * E m + (S_lo (m + 1) - S_lo m) ≤ E (m + 1) - E m := fun m hm ↦ by
    have h1 := hstep m (lt_of_lt_of_le hm hn)
    have hS : S_lo (m + 1) - S_lo m = (M (m + 1) - M m) + (S_err (m + 1) - S_err m) - Rem_step := by
      dsimp only [S_lo]; push_cast; ring
    linarith only [h1, hS]
  have hgr := discrete_gronwall_lower hα0 hα1 hMpert_nn (by simp [S_lo, hM0, hS0]) hSlo_bd hE_nn
    hstep_lo
  have hexp_le : Real.exp (-2 * (L : ℝ) * α) ≤ Real.exp (-2 * (n : ℝ) * α) := Real.exp_le_exp.mpr <|
    by linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hα0]
  linarith only [hgr, mul_le_mul_of_nonneg_right hexp_le hE_nn]

/-- High-probability two-sided evolution bound for the weighted `L¹` energy
`E1 m = ∑ x, polyWeight (γ_i) d (z m x) * v m x` along `dysonChain` and `dysonProp`. -/
theorem prob_energy1_bounds_compl_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_w > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N K k₀ L : ℕ), N₀ ≤ N → ∀ (hkL : k₀ + L ≤ K),
      ∀ {h δ_rig d r_gap R_G M_v E₀ V_cap lam_diag lam_err : ℝ},
        0 < h → h ≤ 1 / 2 → 0 ≤ δ_rig → δ_rig ≤ κ' / 32 →
        0 < d → d ≤ 1 → 1 ≤ (N : ℝ) * d → 8 * δ_rig ≤ d →
        0 < r_gap → 0 ≤ R_G → 0 ≤ M_v → 0 ≤ E₀ →
        0 < V_cap → 0 ≤ lam_diag → 0 < lam_err →
        Real.sqrt (1 - Real.exp (-h)) * R_G ≤
          Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8 →
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 → (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
          ∀ {f₀ : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ},
            (∀ x : Fin N, Measurable fun g ↦ f₀ g x) →
            (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
              (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → f₀ g₁ = f₀ g₂) →
            (∀ g x, 0 ≤ f₀ g x ∧ f₀ g x ≤ M_v) →
            let δ : ℝ := 1 - Real.exp (-h)
            let z₀ : ℝ := semicircleClassicalLocation N i.rev
            let w := polyWeight z₀ d
            let z : (Fin K → Fin N × Fin N → ℝ) → ℕ → Fin N → ℝ :=
              fun g m ↦ dysonChain δ (extendNoise g) x₀ (k₀ + m)
            let v : (Fin K → Fin N × Fin N → ℝ) → ℕ → Fin N → ℝ :=
              fun g m ↦ dysonProp
                (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀ g
            let B_det : ℝ :=
              5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
            let Rem_step : ℝ :=
              (N : ℝ) * (4 * (1 * M_v + 0 * M_v ^ 2) * (h / r_gap ^ 2) ^ 2 +
                M_v * ((1 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
                    h ^ 2 * (5 / 2 + 2 / r_gap)) +
                  (6 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
                    h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
                  (24 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
                2 * (1 / d) * 1 * M_v * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
            let M_pert : ℝ := lam_diag + 2 * lam_err + (L : ℝ) * Rem_step
            let E_cap : ℝ := Real.exp (C_w * (L : ℝ) * h / d) * (E₀ + M_pert)
            ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) * M_v * E_cap ≤ V_cap →
            ∃ Bad : Set (Fin K → Fin N × Fin N → ℝ),
              (dysonChainMeasure N K).real Bad ≤
                2 * Real.exp (-(lam_diag ^ 2) / (2 * V_cap)) +
                  ((L : ℝ) * h ^ 2 * (((6 / d ^ 2) * M_v) ^ 2 / 2 +
                    8 * (N : ℝ) ^ 2 * ((1 / d) * M_v / r_gap) ^ 2)) / lam_err ^ 2 ∧
              ∀ g, g ∉ Bad →
                dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g →
                (∑ x : Fin N, w (z g 0 x) * v g 0 x) ≤ E₀ →
                (∀ n ≤ L, ∑ x : Fin N, w (z g n x) * v g n x ≤ E_cap) ∧
                (C_w * h / d ≤ 1 / 2 → ∀ n ≤ L,
                  Real.exp (-2 * C_w * (L : ℝ) * h / d) *
                      (∑ x : Fin N, w (z g 0 x) * v g 0 x) - 2 * M_pert ≤
                    ∑ x : Fin N, w (z g n x) * v g n x) := by
  obtain ⟨C_w, hCw_pos, N₀, hN₀, hop⟩ := polyWeight_operator_drift_ito_le hκ'
  refine ⟨C_w, hCw_pos, N₀, hN₀, ?_⟩
  intro N K k₀ L hN hkL h δ_rig d r_gap R_G M_v E₀ V_cap lam_diag lam_err
    hh0 hh1 hδ0 hδκ hd hd1 hNd hδd hr hRG hMv hE₀ hV hlam_d hlam_e hsmall x₀ i hi1 hi2
    f₀ hf₀_meas hf₀_adapt hf₀_bd δ z₀ w z v B_det Rem_step M_pert E_cap hV_ge
  have hN1 : 1 ≤ N := le_trans hN₀ hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  obtain ⟨hw1, hw2, hw'bd, hw''bd, hw''lip⟩ := polyWeight_c21 (z₀ := z₀) hd
  have hw0 : ∀ u, |w u| ≤ 1 := fun u ↦ by
    rw [abs_of_pos (polyWeight_pos z₀ d u)]; exact polyWeight_le_one z₀ d u
  have hw'bd' : ∀ u, |polyWeightDeriv z₀ d u| ≤ 1 / d := fun u ↦
    (hw'bd u).trans (div_le_div_of_nonneg_right (polyWeight_le_one z₀ d u) hd.le)
  have hw''bd' : ∀ u, |polyWeightDeriv2 z₀ d u| ≤ 6 / d ^ 2 := fun u ↦
    (hw''bd u).trans (by
      calc 6 * w u / d ^ 2 ≤ 6 * 1 / d ^ 2 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (polyWeight_le_one z₀ d u) (by norm_num)) (sq_nonneg d)
        _ = 6 / d ^ 2 := by ring)
  obtain ⟨Bad, hBad_prob, hBad_good⟩ := prob_step_expansion_martingales_compl_le hN1 hkL hh0 hh1
    hr hRG (by positivity : (0 : ℝ) ≤ 1 / d) (by positivity : (0 : ℝ) ≤ 6 / d ^ 2)
    (by positivity : (0 : ℝ) ≤ 24 / d ^ 3) hMv zero_le_one le_rfl hMv hV hlam_d hlam_e hsmall x₀
    hf₀_meas hf₀_adapt (fun g x ↦ hf₀_bd g x)
    (fun g x ↦ by rw [abs_of_nonneg (hf₀_bd g x).1]; exact (hf₀_bd g x).2)
    hw0 hw1 hw2 hw'bd' hw''bd' hw''lip measurable_id
    (fun u _ ↦ (hasDerivAt_id u).hasDerivWithinAt)
    (fun u hu ↦ by dsimp only [id]; rw [abs_of_nonneg hu.1]; exact hu.2)
    (fun _ _ ↦ by norm_num) (fun _ _ _ _ ↦ by simp)
  refine ⟨Bad, hBad_prob, fun g hg htraj hE0_le ↦ ?_⟩
  rw [dysonGoodTraj_def] at htraj
  obtain ⟨hgap_all, hedge_all, hrig_all, hH_all⟩ := htraj
  obtain ⟨M, S_err, hM0, hS0, hS_bd, hM_bd, hstep_exp⟩ := hBad_good g hg
    (fun m hm ↦ hgap_all m (Nat.le_of_lt hm)) (fun m hm ↦ hedge_all m (Nat.le_of_lt hm)) hH_all
  let E : ℕ → ℝ := fun n ↦ ∑ x : Fin N, w (z g n x) * v g n x
  let Q : ℕ → ℝ := fun m ↦ (h / (N : ℝ)) *
    ∑ x : Fin N, (polyWeightDeriv z₀ d (z g m x) * v g m x) ^ 2
  let D : ℕ → ℝ := fun m ↦ ∑ x : Fin N,
    (w (z g m x) * 1 * (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x +
      (-(1 / 2 : ℝ) * z g m x +
        (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z g m x - z g m y)⁻¹) *
        polyWeightDeriv z₀ d (z g m x) * v g m x +
      (1 / (2 * (N : ℝ))) * polyWeightDeriv2 z₀ d (z g m x) * v g m x)
  have hstep_exp' : ∀ m < L,
      |(E (m + 1) - E m) - (h * D m + (M (m + 1) - M m) + (S_err (m + 1) - S_err m))| ≤
        Rem_step := fun m hm ↦ hstep_exp m hm
  have hv_mem : ∀ m x, 0 ≤ v g m x ∧ v g m x ≤ M_v := fun m x ↦
    (dysonProp_mulVec_mem_Icc_and_abs_le hh0.le (fun _ u' v' ↦ dysonRate_nonneg _ u' v')
      k₀ (k₀ + m) (fun a ↦ hf₀_bd g a)
      (fun a ↦ by rw [abs_of_nonneg (hf₀_bd g a).1]; exact (hf₀_bd g a).2) x).1
  have hE_nn : 0 ≤ E 0 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (polyWeight_pos z₀ d _).le (hv_mem 0 x).1
  have hRem_nn : 0 ≤ Rem_step := by dsimp only [Rem_step, B_det]; positivity
  have hdrift_bd : ∀ m < L, |D m| ≤ (C_w / d) * E m := fun m hm ↦ by
    have hsm : StrictMono (z g m) := fun a b hab ↦ by
      linarith only [hr, hgap_all m (Nat.le_of_lt hm) a b hab]
    have hgen_sym : ∑ x : Fin N, w (z g m x) * 1 *
          (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x =
        ∑ x : Fin N, (dysonGenerator (dysonRate (z g m)) *ᵥ (fun a ↦ w (z g m a))) x *
          v g m x := by
      have h1 := neg_sum_mul_dysonGenerator_mulVec (dysonRate_symm (z g m))
        (fun a ↦ w (z g m a)) (v g m)
      have h2 := neg_sum_mul_dysonGenerator_mulVec (dysonRate_symm (z g m))
        (v g m) (fun a ↦ w (z g m a))
      have h3 : ∑ x : Fin N, ∑ y : Fin N, dysonRate (z g m) x y * (w (z g m x) - w (z g m y)) *
            (v g m x - v g m y) =
          ∑ x : Fin N, ∑ y : Fin N, dysonRate (z g m) x y * (v g m x - v g m y) *
            (w (z g m x) - w (z g m y)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      calc ∑ x : Fin N, w (z g m x) * 1 * (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x
          = ∑ x : Fin N, w (z g m x) * (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ x : Fin N, v g m x *
              (dysonGenerator (dysonRate (z g m)) *ᵥ (fun a ↦ w (z g m a))) x := by
            linarith only [h1, h2, h3]
        _ = ∑ x : Fin N, (dysonGenerator (dysonRate (z g m)) *ᵥ (fun a ↦ w (z g m a))) x *
              v g m x := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hre : D m = ∑ x : Fin N, ((dysonGenerator (dysonRate (z g m)) *ᵥ (fun a ↦ w (z g m a))) x +
          (-(1 / 2 : ℝ) * z g m x +
            (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z g m x - z g m y)⁻¹) *
            polyWeightDeriv z₀ d (z g m x) +
          (1 / (2 * (N : ℝ))) * polyWeightDeriv2 z₀ d (z g m x)) * v g m x := by
      dsimp only [D]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hgen_sym, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hre]
    calc |∑ x : Fin N, _| ≤ ∑ x : Fin N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin N, (C_w * w (z g m x) / d) * v g m x := Finset.sum_le_sum fun x _ ↦ by
          rw [abs_mul, abs_of_nonneg (hv_mem m x).1]
          exact mul_le_mul_of_nonneg_right
            (hop N hN (z g m) hsm (hedge_all m (Nat.le_of_lt hm)) δ_rig d hδ0 hδκ hd hd1 hNd hδd
              (hrig_all m (Nat.le_of_lt hm)) i hi1 hi2 x) (hv_mem m x).1
      _ = (C_w / d) * E m := by
          dsimp only [E]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hQ_step : ∀ m, E m ≤ E_cap → Q m ≤ (h / ((N : ℝ) * d ^ 2)) * M_v * E_cap := fun m hEm ↦ by
    have hsum : ∑ x : Fin N, (polyWeightDeriv z₀ d (z g m x) * v g m x) ^ 2 ≤
        (M_v / d ^ 2) * E m := by
      dsimp only [E]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
      have h1 : |polyWeightDeriv z₀ d (z g m x) * v g m x| ≤ (w (z g m x) / d) * v g m x := by
        rw [abs_mul, abs_of_nonneg (hv_mem m x).1]
        exact mul_le_mul_of_nonneg_right (hw'bd (z g m x)) (hv_mem m x).1
      have hprod : w (z g m x) * v g m x ≤ M_v :=
        (mul_le_mul (polyWeight_le_one z₀ d _) (hv_mem m x).2 (hv_mem m x).1 zero_le_one).trans_eq
          (one_mul _)
      calc (polyWeightDeriv z₀ d (z g m x) * v g m x) ^ 2
          ≤ ((w (z g m x) / d) * v g m x) ^ 2 := by
            rw [← sq_abs (polyWeightDeriv z₀ d (z g m x) * v g m x)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (w (z g m x) * v g m x) * (w (z g m x) * v g m x) / d ^ 2 := by ring
        _ ≤ M_v * (w (z g m x) * v g m x) / d ^ 2 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hprod
                (mul_nonneg (polyWeight_pos z₀ d _).le (hv_mem m x).1)) (sq_nonneg d)
        _ = (M_v / d ^ 2) * (w (z g m x) * v g m x) := by ring
    calc Q m ≤ (h / (N : ℝ)) * ((M_v / d ^ 2) * E m) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (h / (N : ℝ)) * ((M_v / d ^ 2) * E_cap) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEm (by positivity)) (by positivity)
      _ = (h / ((N : ℝ) * d ^ 2)) * M_v * E_cap := by ring
  have hα_nn : 0 ≤ C_w * h / d := by positivity
  have hEcap_eq : Real.exp ((L : ℝ) * (C_w * h / d)) * (E₀ + M_pert) = E_cap := by
    dsimp only [E_cap]; congr 2; ring
  have hQmax_nn : 0 ≤ (h / ((N : ℝ) * d ^ 2)) * M_v * E_cap := by
    have : 0 ≤ E_cap := by dsimp only [E_cap, M_pert]; positivity
    positivity
  have hV_ge' : (L : ℝ) * ((h / ((N : ℝ) * d ^ 2)) * M_v * E_cap) ≤ V_cap := by
    linarith only [hV_ge, show (L : ℝ) * ((h / ((N : ℝ) * d ^ 2)) * M_v * E_cap) =
      ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) * M_v * E_cap by ring]
  have hupper : ∀ n ≤ L, E n ≤ E_cap := fun n hn ↦ by
    rw [← hEcap_eq]
    exact discrete_gronwall_martingale_upper hα_nn hE₀ hlam_d hlam_e.le hRem_nn hQmax_nn hV_ge'
      hE_nn hE0_le hM0 hS0 hS_bd hM_bd (fun m _ hEm ↦ hQ_step m (hEcap_eq ▸ hEm)) (fun m hm ↦ by
        have h1 := (abs_le.mp (hstep_exp' m hm)).2
        have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hdrift_bd m hm)).2 hh0.le
        linarith only [h1, h2, show h * ((C_w / d) * E m) = (C_w * h / d) * E m by ring]) n hn
  refine ⟨hupper, fun hα1 n hn ↦ ?_⟩
  have hlo := discrete_gronwall_martingale_lower hα_nn hα1 hlam_d hlam_e.le hRem_nn hQmax_nn hV_ge'
    hE_nn hM0 hS0 hS_bd hM_bd (fun m hm ↦ hQ_step m (hupper m (Nat.le_of_lt hm))) (fun m hm ↦ by
      have h1 := (abs_le.mp (hstep_exp' m hm)).1
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hdrift_bd m hm)).1 hh0.le
      linarith only [h1, h2, show h * -((C_w / d) * E m) = -(C_w * h / d) * E m by ring]) n hn
  rwa [show -2 * (L : ℝ) * (C_w * h / d) = -2 * C_w * (L : ℝ) * h / d by ring] at hlo

end WeightedEnergyBounds
end ProbabilityTheory
