/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.OutputGain
public import PaperLib.Optimization.Control.TransferFunction

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Polynomial

/-!
# Causal Duhamel SISO Output-to-Output Gain, Resolvent Bounds, and Blowup Criteria

This module instantiates the abstract quadratic output-to-output gain framework of
`PaperLib.Optimization.Control.OutputGain` on causal zero-initial-condition state-space
trajectories $x(t) = \int_0^t e^{(t - s) A} (u(s) b)\,ds$ driven by extended $\mathcal{L}_2$ inputs
$u \in \mathcal{L}_{2e}[0, \infty)$. It establishes full-period sinusoidal cutoff lower bounds at
nonzero frequencies, imaginary-axis $H_\infty$ lower bounds, high-frequency relative-degree
necessity ($r_1 < r_2 \implies \mathcal{G} = \infty$), and strict open-right-half-plane
invariant-zero blowup ($\mathrm{Re}\,\mu > 0 \implies \mathcal{G} = \infty$).

## Main declarations

- **Causal Duhamel trajectories and concrete SISO output-to-output gain (`namespace Dynamics`)**:
  `Dynamics.causalDuhamelState`, `Dynamics.causalDuhamelStateLinearMap`,
  `Dynamics.IsExtendedL2Signal.continuous_causalDuhamelState`,
  `Dynamics.IsExtendedL2Signal.causalDuhamelState_eq_exp_mulVec_add`,
  `Dynamics.IsForcedLinearTrajectory.eq_causalDuhamelState_of_nonneg`,
  `Dynamics.sisoOutputEnergy`, `Dynamics.isQuadraticEnergy_sisoOutputEnergy`,
  `Dynamics.sisoOutputToOutputGain`, `Dynamics.sisoOutputToOutputGain_eq_dualOutputGain`,
  `Dynamics.sisoOutputEnergy_le_mul_of_lt_top`.
- **Hurwitz matrix-exponential vector decay (`namespace Matrix`)**:
  `Matrix.IsHurwitzStable.exists_exp_mulVec_decay`.
- **Resolvent lower bounds and relative-degree / open-RHP blowup (`namespace Dynamics`)**:
  `Dynamics.le_sisoOutputToOutputGain_of_resolvent`,
  `Dynamics.le_sisoOutputToOutputGain_of_resolvent_ne_zero`,
  `Dynamics.iSup_numerRatioSq_le_sisoOutputToOutputGain`,
  `Dynamics.sisoOutputToOutputGain_eq_top_of_hasRelativeDegree_lt`,
  `Dynamics.sisoOutputToOutputGain_eq_top_of_openRHP_zero`.
- **Non-vacuity and sharpness witnesses (under standard Lean axioms)**:
  `Dynamics.fin2_causalDuhamel_and_blowup_witnesses`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial
open scoped ENNReal Matrix Topology Matrix.Norms.Operator

namespace Matrix

/-- For any Hurwitz-stable matrix $A \in M_V(\mathbb{R})$, there exist uniform constants $K > 0$
and $\alpha > 0$ such that $\|e^{t A} w\| \le (K \|w\|) e^{-\alpha t}$ for all $w \in \mathbb{R}^V$
and $t \ge 0$. -/
theorem IsHurwitzStable.exists_exp_mulVec_decay {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsHurwitzStable A) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ (w : V → ℝ) (t : ℝ), 0 ≤ t →
      ‖NormedSpace.exp (t • A) *ᵥ w‖ ≤ (K * ‖w‖) * Real.exp (-α * t) := by
  obtain ⟨K, α, hK, hα, hdec⟩ := hA.exists_exp_decay
  refine ⟨K, α, hK, hα, fun w t ht ↦ ?_⟩
  have hsol : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • A) *ᵥ w)
      (A *ᵥ (NormedSpace.exp (s • A) *ᵥ w)) s := fun s ↦ by
    simpa [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A w s
  have hb := hdec t ht (fun τ ↦ NormedSpace.exp (τ • A) *ᵥ w) hsol
  simpa [mul_right_comm K _ ‖w‖] using hb

end Matrix

namespace Dynamics

/-! ### Section 1: Causal Duhamel Trajectories and SISO Time-Domain Output-to-Output Gain -/

section CausalDuhamel
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Causal zero-initial-condition Duhamel state response on $[0, \infty)$:
$x(t) = \int_0^t e^{(t - s) A} (u(s) b)\,ds$ for $t \ge 0$, extended by $0$ for $t < 0$. -/
noncomputable def causalDuhamelState (A : Matrix V V ℝ) (b : V → ℝ) (u : ℝ → ℝ) (t : ℝ) : V → ℝ :=
  if 0 ≤ t then ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b) else 0

theorem causalDuhamelState_def (A : Matrix V V ℝ) (b : V → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    causalDuhamelState A b u t =
      if 0 ≤ t then ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b) else 0 := rfl

@[simp, grind =]
theorem causalDuhamelState_zero_right (A : Matrix V V ℝ) (b : V → ℝ) (u : ℝ → ℝ) :
    causalDuhamelState A b u 0 = 0 := by
  simp [causalDuhamelState]

/-- `causalDuhamelState` vanishes strictly prior to `t = 0`. -/
theorem causalDuhamelState_of_neg (A : Matrix V V ℝ) (b : V → ℝ) (u : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    causalDuhamelState A b u t = 0 := by
  simp [causalDuhamelState, not_le.mpr ht]

/-- On `0 ≤ t`, `causalDuhamelState` evaluates to the causal Duhamel interval integral. -/
theorem causalDuhamelState_of_nonneg (A : Matrix V V ℝ) (b : V → ℝ) (u : ℝ → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    causalDuhamelState A b u t =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b) := by
  simp [causalDuhamelState, ht]

@[simp, grind =]
theorem causalDuhamelState_zero_input (A : Matrix V V ℝ) (b : V → ℝ) (t : ℝ) :
    causalDuhamelState A b 0 t = 0 := by
  by_cases ht : 0 ≤ t <;> simp [causalDuhamelState, ht]

private lemma causalDuhamelState_eq_linearVariationOfConstants (A : Matrix V V ℝ) (b : V → ℝ)
    (u : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    causalDuhamelState A b u t = Matrix.linearVariationOfConstants A (fun s ↦ u s • b) 0 0 t := by
  simp [causalDuhamelState, ht, Matrix.linearVariationOfConstants_def]

omit [DecidableEq V] in
private lemma intervalIntegrable_smul_vec {u : ℝ → ℝ} (b : V → ℝ) {a c : ℝ}
    (hu : IntervalIntegrable u volume a c) :
    IntervalIntegrable (fun s ↦ u s • b) volume a c := by
  let L : ℝ →L[ℝ] (V → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) b
  exact ⟨L.integrable_comp hu.1, L.integrable_comp hu.2⟩

private lemma intervalIntegrable_exp_sub_smul_vec (A : Matrix V V ℝ) (b : V → ℝ) {u : ℝ → ℝ}
    {a c t : ℝ} (hu : IntervalIntegrable u volume a c) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) volume a c := by
  have hcont : Continuous fun s : ℝ ↦ (NormedSpace.exp ((t - s) • A)) *ᵥ b := by
    let : NormedAlgebra ℚ (Matrix V V ℝ) := .restrictScalars ℚ ℝ _
    have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) :=
      NormedSpace.exp_continuous.comp (f := fun s : ℝ ↦ (t - s) • A)
        ((continuous_const.sub continuous_id).smul continuous_const)
    exact continuous_pi fun i ↦ by
      change Continuous fun s : ℝ ↦ ∑ j : V, NormedSpace.exp ((t - s) • A) i j * b j
      fun_prop
  have hpi : ∀ i : V,
      IntervalIntegrable (fun s ↦ u s * (NormedSpace.exp ((t - s) • A) *ᵥ b) i) volume a c :=
    fun i ↦ hu.mul_continuousOn ((continuous_apply i).comp hcont).continuousOn
  have hsum : (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) =
      ∑ i : V, fun s ↦ (u s * (NormedSpace.exp ((t - s) • A) *ᵥ b) i) • Pi.single i (1 : ℝ) := by
    ext s i
    simp [Matrix.mulVec_smul, Pi.single_apply]
  rw [hsum]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  let L : ℝ →L[ℝ] (V → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single i 1)
  exact ⟨L.integrable_comp (hpi i).1, L.integrable_comp (hpi i).2⟩

/-- For every $u \in \mathcal{L}_{2e}[0, \infty)$, `causalDuhamelState A b u` is continuous on all
of $\mathbb{R}$. -/
theorem IsExtendedL2Signal.continuous_causalDuhamelState {u : ℝ → ℝ} (hu : IsExtendedL2Signal u)
    (A : Matrix V V ℝ) (b : V → ℝ) : Continuous (causalDuhamelState A b u) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : V → ℝ)) t).congr ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    exact (causalDuhamelState_of_neg A b u hs).symm
  · have hleft : ContinuousWithinAt (causalDuhamelState A b u) (Set.Iic 0) 0 := by
      refine (continuousWithinAt_const :
        ContinuousWithinAt (fun _ : ℝ ↦ (0 : V → ℝ)) (Set.Iic 0) 0).congr (fun s hs ↦ ?_)
          (causalDuhamelState_zero_right A b u)
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact causalDuhamelState_zero_right A b u
      · exact causalDuhamelState_of_neg A b u hlt
    have hright_Icc : ContinuousOn (causalDuhamelState A b u) (Set.Icc 0 1) := by
      refine (Matrix.continuousOn_linearVariationOfConstants A 0 zero_le_one
        (intervalIntegrable_smul_vec b (hu.intervalIntegrable zero_le_one))).congr fun s hs ↦ ?_
      exact causalDuhamelState_eq_linearVariationOfConstants A b u hs.1
    have hmem_Icc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
    have hright : ContinuousWithinAt (causalDuhamelState A b u) (Set.Ici 0) 0 :=
      (hright_Icc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hmem_Icc
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · set T : ℝ := t + 1
    have hT : 0 ≤ T := by linarith
    have hIcc : ContinuousOn (causalDuhamelState A b u) (Set.Icc 0 T) := by
      refine (Matrix.continuousOn_linearVariationOfConstants A 0 hT
        (intervalIntegrable_smul_vec b (hu.intervalIntegrable hT))).congr fun s hs ↦ ?_
      exact causalDuhamelState_eq_linearVariationOfConstants A b u hs.1
    exact hIcc.continuousAt (Icc_mem_nhds ht (by dsimp [T]; linarith))

/-- Semigroup splitting of `causalDuhamelState` across $0 \le T \le t$. -/
theorem IsExtendedL2Signal.causalDuhamelState_eq_exp_mulVec_add {u : ℝ → ℝ}
    (hu : IsExtendedL2Signal u) (A : Matrix V V ℝ) (b : V → ℝ) {T t : ℝ}
    (hT : 0 ≤ T) (hTt : T ≤ t) :
    causalDuhamelState A b u t =
      NormedSpace.exp ((t - T) • A) *ᵥ causalDuhamelState A b u T +
        ∫ s in T..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b) := by
  have ht : 0 ≤ t := hT.trans hTt
  rw [causalDuhamelState_of_nonneg A b u ht, causalDuhamelState_of_nonneg A b u hT]
  have hint : IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (u s • b))
      volume 0 t :=
    intervalIntegrable_exp_sub_smul_vec A b (hu.intervalIntegrable ht)
  have hint1 : IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (u s • b))
      volume 0 T :=
    hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le ht]; exact ⟨hT, hTt⟩))
  have hint2 : IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (u s • b))
      volume T t :=
    hint.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le ht]; exact ⟨hT, hTt⟩) Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  have hintT : IntervalIntegrable (fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ (u s • b))
      volume 0 T :=
    intervalIntegrable_exp_sub_smul_vec A b (hu.intervalIntegrable hT)
  let L_exp : (V → ℝ) →L[ℝ] (V → ℝ) :=
    (NormedSpace.exp ((t - T) • A)).mulVecLin.toContinuousLinearMap
  have hcomm_int : (∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((t - T) • A) *ᵥ (NormedSpace.exp ((T - s) • A) *ᵥ (u s • b))) =
      NormedSpace.exp ((t - T) • A) *ᵥ
        ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ (u s • b) :=
    L_exp.intervalIntegral_comp_comm hintT
  refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans hcomm_int
  rw [Matrix.mulVec_mulVec]
  have hcomm : Commute ((t - T) • A) ((T - s) • A) :=
    ((Commute.refl A).smul_left (t - T)).smul_right (T - s)
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, sub_add_sub_cancel]

/-- Every classical zero-initial-condition forced ODE trajectory driven by $u \in
\mathcal{L}_{2e}[0, \infty)$ coincides with `causalDuhamelState A b u` for all $t \ge 0$. -/
theorem IsForcedLinearTrajectory.eq_causalDuhamelState_of_nonneg {A : Matrix V V ℝ} {b : V → ℝ}
    {u : ℝ → ℝ} {x : ℝ → V → ℝ} (hx : IsForcedLinearTrajectory A b u x)
    (hu : IsExtendedL2Signal u) {t : ℝ} (ht : 0 ≤ t) :
    x t = causalDuhamelState A b u t := by
  have hx_cont : Continuous x :=
    continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun s ↦ (hx.2 s i).continuousAt
  have hx_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt x (A *ᵥ x s + u s • b) s :=
    fun s _ ↦ hasDerivAt_pi.mpr fun i ↦ hx.2 s i
  have heq := Matrix.eq_linearVariationOfConstants_of_hasDerivAt ht hx_cont.continuousOn
    (intervalIntegrable_smul_vec b (hu.intervalIntegrable ht)) hx_deriv t ⟨ht, le_rfl⟩
  rw [hx.1] at heq
  rwa [causalDuhamelState_eq_linearVariationOfConstants A b u ht]

/-- Pointwise $\mathbb{R}$-linear map $\mathcal{L}_{2e}[0, \infty) \to (\mathbb{R} \to V \to
\mathbb{R})$ sending an extended $\mathcal{L}_2$ input $u$ to `causalDuhamelState A b u`. -/
noncomputable def causalDuhamelStateLinearMap (A : Matrix V V ℝ) (b : V → ℝ) :
    ExtendedL2Signal →ₗ[ℝ] (ℝ → V → ℝ) where
  toFun u := causalDuhamelState A b u.1
  map_add' u₁ u₂ := by
    ext t i
    by_cases ht : 0 ≤ t
    · have h1 := intervalIntegrable_exp_sub_smul_vec A b (u₁.2.intervalIntegrable ht) (t := t)
      have h2 := intervalIntegrable_exp_sub_smul_vec A b (u₂.2.intervalIntegrable ht) (t := t)
      have heq : ∀ s : ℝ, NormedSpace.exp ((t - s) • A) *ᵥ ((u₁.1 s + u₂.1 s) • b) =
          NormedSpace.exp ((t - s) • A) *ᵥ (u₁.1 s • b) +
            NormedSpace.exp ((t - s) • A) *ᵥ (u₂.1 s • b) :=
        fun s ↦ by simp [add_smul, Matrix.mulVec_add]
      have hlhs : causalDuhamelState A b (u₁.1 + u₂.1) t =
          causalDuhamelState A b u₁.1 t + causalDuhamelState A b u₂.1 t := by
        rw [causalDuhamelState_of_nonneg A b _ ht, causalDuhamelState_of_nonneg A b _ ht,
          causalDuhamelState_of_nonneg A b _ ht]
        simp only [Pi.add_apply, heq]
        exact intervalIntegral.integral_add h1 h2
      exact congrFun hlhs i
    · simp [causalDuhamelState, ht]
  map_smul' c u := by
    ext t i
    by_cases ht : 0 ≤ t
    · have heq : ∀ s : ℝ, NormedSpace.exp ((t - s) • A) *ᵥ ((c * u.1 s) • b) =
          c • (NormedSpace.exp ((t - s) • A) *ᵥ (u.1 s • b)) :=
        fun s ↦ by simp [mul_smul, Matrix.mulVec_smul]
      have hlhs : causalDuhamelState A b (c • u.1) t = c • causalDuhamelState A b u.1 t := by
        rw [causalDuhamelState_of_nonneg A b _ ht, causalDuhamelState_of_nonneg A b _ ht]
        simp only [Pi.smul_apply, smul_eq_mul, heq]
        exact intervalIntegral.integral_smul c _
      exact congrFun hlhs i
    · simp [causalDuhamelState, ht]

@[simp, grind =]
theorem causalDuhamelStateLinearMap_apply (A : Matrix V V ℝ) (b : V → ℝ) (u : ExtendedL2Signal) :
    causalDuhamelStateLinearMap A b u = causalDuhamelState A b u.1 := rfl

/-- Infinite-horizon squared $\mathcal{L}_2[0, \infty)$ output energy of the SISO system $(A, b, c)$
under zero initial state and input $u \in \mathcal{L}_{2e}[0, \infty)$. -/
noncomputable def sisoOutputEnergy (A : Matrix V V ℝ) (b c : V → ℝ) (u : ExtendedL2Signal) :
    ℝ≥0∞ :=
  l2EnergySq (fun t ↦ dotProduct c (causalDuhamelState A b u.1 t))

theorem sisoOutputEnergy_def (A : Matrix V V ℝ) (b c : V → ℝ) (u : ExtendedL2Signal) :
    sisoOutputEnergy A b c u =
      l2EnergySq (fun t ↦ dotProduct c (causalDuhamelState A b u.1 t)) := rfl

@[simp, grind =]
theorem sisoOutputEnergy_zero (A : Matrix V V ℝ) (b c : V → ℝ) :
    sisoOutputEnergy A b c 0 = 0 := by
  have h0 : (fun t ↦ dotProduct c (causalDuhamelState A b (0 : ExtendedL2Signal).1 t)) = 0 := by
    ext t; simp [causalDuhamelState_zero_input]
  rw [sisoOutputEnergy_def, h0, l2EnergySq_zero]

/-- `Dynamics.sisoOutputEnergy A b c` is a quadratic energy functional on `ExtendedL2Signal`. -/
theorem isQuadraticEnergy_sisoOutputEnergy (A : Matrix V V ℝ) (b c : V → ℝ) :
    IsQuadraticEnergy (sisoOutputEnergy A b c) := by
  let T : ExtendedL2Signal →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun u t ↦ dotProduct c (causalDuhamelStateLinearMap A b u t)
      map_add' := fun u₁ u₂ ↦ by ext t; rw [map_add, Pi.add_apply, dotProduct_add]; rfl
      map_smul' := fun r u ↦ by ext t; rw [map_smul, Pi.smul_apply, dotProduct_smul]; rfl }
  exact isQuadraticEnergy_l2EnergySq_linearMap T

/-- Concrete time-domain unit-threshold SISO output-to-output gain from readout $c_2$ to readout
$c_1$ over inputs $u \in \mathcal{L}_{2e}[0, \infty)$ with zero initial state. -/
noncomputable def sisoOutputToOutputGain (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) : ℝ≥0∞ :=
  unitPrimalOutputGain (sisoOutputEnergy A b c₁) (sisoOutputEnergy A b c₂)

theorem sisoOutputToOutputGain_def (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) :
    sisoOutputToOutputGain A b c₁ c₂ =
      unitPrimalOutputGain (sisoOutputEnergy A b c₁) (sisoOutputEnergy A b c₂) := rfl

/-- Strong primal-dual equivalence for `Dynamics.sisoOutputToOutputGain`. -/
theorem sisoOutputToOutputGain_eq_dualOutputGain (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) :
    sisoOutputToOutputGain A b c₁ c₂ =
      dualOutputGain (sisoOutputEnergy A b c₁) (sisoOutputEnergy A b c₂) :=
  unitPrimalOutputGain_eq_dualOutputGain (isQuadraticEnergy_sisoOutputEnergy A b c₁)
    (isQuadraticEnergy_sisoOutputEnergy A b c₂)

/-- Whenever `sisoOutputToOutputGain A b c₁ c₂ < ⊤`, every input $u \in \mathcal{L}_{2e}[0, \infty)$
with finite monitor energy satisfies the tight gain inequality
$E_1(u) \le J(A, b, c_1, c_2) \cdot E_2(u)$. -/
theorem sisoOutputEnergy_le_mul_of_lt_top {A : Matrix V V ℝ} {b c₁ c₂ : V → ℝ}
    (hfin : sisoOutputToOutputGain A b c₁ c₂ < ⊤) {u : ExtendedL2Signal}
    (hu : sisoOutputEnergy A b c₂ u < ⊤) :
    sisoOutputEnergy A b c₁ u ≤ sisoOutputToOutputGain A b c₁ c₂ * sisoOutputEnergy A b c₂ u := by
  have hleast := isLeast_outputGainDualFeasible (isQuadraticEnergy_sisoOutputEnergy A b c₁)
    (isQuadraticEnergy_sisoOutputEnergy A b c₂) hfin
  have hmem := hleast.1.2 u hu
  rw [← sisoOutputToOutputGain_def] at hmem
  rwa [ENNReal.ofReal_toReal (ne_of_lt hfin)] at hmem

/-! ### Section 2: Resolvent Lower Bounds and Relative-Degree / Open-RHP Blowup -/

private lemma exp_map_ofReal_mulVec_re (A : Matrix V V ℝ) (v : V → ℂ) (t : ℝ) (i : V) :
    ((NormedSpace.exp (t • A.map Complex.ofReal)).mulVec v i).re =
      ((NormedSpace.exp (t • A)) *ᵥ fun j ↦ (v j).re) i := by
  let : NormedAlgebra ℚ (Matrix V V ℝ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Matrix V V ℂ) := .restrictScalars ℚ ℂ _
  let φ : Matrix V V ℝ →+* Matrix V V ℂ := RingHom.mapMatrix Complex.ofRealHom
  have hφ_cont : Continuous φ :=
    Continuous.matrix_map continuous_id Complex.continuous_ofReal
  have hmap : NormedSpace.exp (t • A.map Complex.ofReal) =
      (NormedSpace.exp (t • A)).map Complex.ofReal := by
    have harg : t • A.map Complex.ofReal = φ (t • A) := by
      ext p q; simp [φ, Complex.real_smul]
    rw [harg]
    exact (NormedSpace.map_exp φ hφ_cont (t • A)).symm
  rw [hmap]
  simp [Matrix.mulVec, dotProduct]

omit [DecidableEq V] in
private lemma abs_dotProduct_le_sum_abs_mul_norm (c w : V → ℝ) :
    |dotProduct c w| ≤ (∑ i : V, |c i|) * ‖w‖ := by
  calc |dotProduct c w|
      = |∑ i : V, c i * w i| := rfl
    _ ≤ ∑ i : V, |c i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : V, |c i| * |w i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : V, |c i| * ‖w‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (abs_nonneg _)
    _ = (∑ i : V, |c i|) * ‖w‖ := (Finset.sum_mul _ _ _).symm

omit [DecidableEq V] in
private lemma lintegral_Ioi_sq_le_of_exp_decay (c : V → ℝ) {f : ℝ → V → ℝ} {T₀ C α : ℝ}
    (hα : 0 < α)
    (hdec : ∀ t ∈ Set.Ioi T₀, ‖f t‖ ≤ C * Real.exp (-α * (t - T₀))) :
    (∫⁻ t in Set.Ioi T₀, ENNReal.ofReal ((dotProduct c (f t)) ^ 2)) ≤
      ENNReal.ofReal (((∑ i : V, |c i|) * C) ^ 2 / (2 * α)) := by
  set Lc : ℝ := ∑ i : V, |c i|
  set B : ℝ := (Lc * C) ^ 2 / (2 * α)
  have hLc : 0 ≤ Lc := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpt : ∀ t ∈ Set.Ioi T₀,
      (dotProduct c (f t)) ^ 2 ≤ (Lc * C) ^ 2 * Real.exp (-(2 * α) * (t - T₀)) := by
    intro t ht
    have habs : |dotProduct c (f t)| ≤ Lc * (C * Real.exp (-α * (t - T₀))) :=
      (abs_dotProduct_le_sum_abs_mul_norm c (f t)).trans
        (mul_le_mul_of_nonneg_left (hdec t ht) hLc)
    have hsq : (dotProduct c (f t)) ^ 2 ≤ (Lc * (C * Real.exp (-α * (t - T₀)))) ^ 2 := by
      rw [← sq_abs (dotProduct c (f t))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have hdom_int : IntegrableOn
      (fun t : ℝ ↦ (Lc * C) ^ 2 * Real.exp (-(2 * α) * (t - T₀))) (Set.Ioi T₀) volume := by
    have h1 : IntegrableOn
        (fun t : ℝ ↦ (Lc * C) ^ 2 * Real.exp (-(2 * α) * t)) (Set.Ioi T₀) volume :=
      (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) T₀).const_mul ((Lc * C) ^ 2)
    have h2 : IntegrableOn
        (fun t : ℝ ↦ ((Lc * C) ^ 2 * Real.exp (-(2 * α) * t)) * Real.exp ((2 * α) * T₀))
        (Set.Ioi T₀) volume :=
      h1.mul_const _
    refine h2.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hval_int : ∫ t in Set.Ioi T₀,
      (Lc * C) ^ 2 * Real.exp (-(2 * α) * (t - T₀)) = B := by
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ ↦ -B * Real.exp (-(2 * α) * (s - T₀)))
        ((Lc * C) ^ 2 * Real.exp (-(2 * α) * (t - T₀))) t := fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -(2 * α) * (s - T₀)) (-(2 * α)) t := by
        simpa using ((hasDerivAt_id t).sub_const T₀).const_mul (-(2 * α))
      have hd2 := ((Real.hasDerivAt_exp _).comp t hd1).const_mul (-B)
      refine hd2.congr_deriv ?_
      dsimp [B]; field_simp [hα.ne']
    have hlim_top : Tendsto
        (fun s : ℝ ↦ -B * Real.exp (-(2 * α) * (s - T₀))) atTop (𝓝 0) := by
      have harg : Tendsto (fun s : ℝ ↦ -(2 * α) * (s - T₀)) atTop atBot :=
        (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (by linarith)
      simpa using ((Real.tendsto_exp_atBot.comp harg).const_mul B).neg
    simpa [B] using integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hderiv t) hdom_int hlim_top
  rw [← hval_int, ofReal_integral_eq_lintegral_ofReal hdom_int
    (Eventually.of_forall fun _ ↦ by positivity)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ENNReal.ofReal_le_ofReal (hpt t ht)

private lemma causalDuhamel_truncated_sinusoid_props {A : Matrix V V ℝ} {b : V → ℝ} {ω : ℝ}
    {v : V → ℂ} (hω : 0 < ω)
    (hres : ((Complex.I * ω) • (1 : Matrix V V ℂ) - A.map Complex.ofReal) *ᵥ v =
      Complex.ofReal ∘ b)
    {C₀ α : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 < α) (hdec₀ : ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • A) *ᵥ fun i ↦ (v i).re‖ ≤ C₀ * Real.exp (-α * s))
    (k : ℕ) :
    let T : ℝ := (2 * Real.pi * ((k : ℝ) + 1)) / ω
    let u_raw : ℝ → ℝ := Set.indicator (Set.Icc 0 T) (Dynamics.forcedExpInput (Complex.I * ω))
    IsExtendedL2Signal u_raw ∧
      (∀ {t : ℝ}, t ∈ Set.Icc 0 T →
        causalDuhamelState A b u_raw t = Dynamics.forcedExpState A (Complex.I * ω) v t) ∧
      (∀ {t : ℝ}, T < t →
        ‖causalDuhamelState A b u_raw t‖ ≤ (2 * C₀) * Real.exp (-α * (t - T))) := by
  intro T u_raw
  have hT_nonneg : 0 ≤ T := by dsimp [T]; positivity
  have hcont_in : Continuous (Dynamics.forcedExpInput (Complex.I * ω)) :=
    Complex.continuous_re.comp
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hu_ext : IsExtendedL2Signal u_raw := by
    refine ⟨(hcont_in.measurable.indicator measurableSet_Icc).aestronglyMeasurable, fun S hS ↦ ?_⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hS]
    have hdom : IntegrableOn (fun t ↦ (Dynamics.forcedExpInput (Complex.I * ω) t) ^ 2)
        (Set.Ioc 0 S) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mp
        ((hcont_in.pow 2).intervalIntegrable 0 S)
    refine hdom.mono'
      (((hcont_in.measurable.indicator measurableSet_Icc).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with t
    by_cases ht : t ∈ Set.Icc 0 T
    · simp [u_raw, ht]
    · simp only [u_raw, Set.indicator_of_notMem ht, zero_pow two_ne_zero, norm_zero]
      exact sq_nonneg _
  have hx_on_Icc : ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      causalDuhamelState A b u_raw t = Dynamics.forcedExpState A (Complex.I * ω) v t := by
    intro t ht
    have htraj := isForcedLinearTrajectory_forcedExpState hres
    have heq_f :=
      htraj.eq_causalDuhamelState_of_nonneg (Continuous.isExtendedL2Signal hcont_in) ht.1
    rw [heq_f, causalDuhamelState_of_nonneg _ _ _ ht.1, causalDuhamelState_of_nonneg _ _ _ ht.1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    simp [u_raw, show s ∈ Set.Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩]
  have hx_T : causalDuhamelState A b u_raw T =
      (1 - NormedSpace.exp (T • A)) *ᵥ fun i ↦ (v i).re := by
    rw [hx_on_Icc ⟨hT_nonneg, le_rfl⟩]
    have hexp1 : Complex.exp ((Complex.I * ω) * T) = 1 := by
      have harg : (Complex.I * ω) * (T : ℂ) = ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
        dsimp [T]; push_cast; field_simp [hωc]
      rw [harg]; exact Complex.exp_nat_mul_two_pi_mul_I (k + 1)
    ext i
    simp [Dynamics.forcedExpState_def, hexp1, exp_map_ofReal_mulVec_re A v T i, Matrix.sub_mulVec]
  refine ⟨hu_ext, @hx_on_Icc, fun {t} ht ↦ ?_⟩
  have hx_after : causalDuhamelState A b u_raw t =
      NormedSpace.exp ((t - T) • A) *ᵥ ((1 - NormedSpace.exp (T • A)) *ᵥ fun i ↦ (v i).re) := by
    rw [hu_ext.causalDuhamelState_eq_exp_mulVec_add A b hT_nonneg ht.le, hx_T]
    have hzero : ∫ s in T..t, NormedSpace.exp ((t - s) • A) *ᵥ (u_raw s • b) = 0 := by
      rw [intervalIntegral.integral_of_le ht.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hnot : s ∉ Set.Icc 0 T := fun hm ↦ not_lt_of_ge hm.2 hs.1
      simp [u_raw, hnot]
    rw [hzero, add_zero]
  have hsub : NormedSpace.exp ((t - T) • A) *ᵥ
      ((1 - NormedSpace.exp (T • A)) *ᵥ fun i ↦ (v i).re) =
    NormedSpace.exp ((t - T) • A) *ᵥ (fun i ↦ (v i).re) -
      NormedSpace.exp (((t - T) + T) • A) *ᵥ (fun i ↦ (v i).re) := by
    have hcomm : Commute ((t - T) • A) (T • A) := ((Commute.refl A).smul_left _).smul_right T
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  rw [hx_after, hsub]
  have hs0 : 0 ≤ t - T := sub_nonneg.mpr ht.le
  have h1 := hdec₀ (t - T) hs0
  have h2 := hdec₀ ((t - T) + T) (add_nonneg hs0 hT_nonneg)
  have hexp_le : Real.exp (-α * ((t - T) + T)) ≤ Real.exp (-α * (t - T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖NormedSpace.exp ((t - T) • A) *ᵥ (fun i ↦ (v i).re) -
          NormedSpace.exp (((t - T) + T) • A) *ᵥ (fun i ↦ (v i).re)‖
      ≤ ‖NormedSpace.exp ((t - T) • A) *ᵥ (fun i ↦ (v i).re)‖ +
          ‖NormedSpace.exp (((t - T) + T) • A) *ᵥ (fun i ↦ (v i).re)‖ := norm_sub_le _ _
    _ ≤ C₀ * Real.exp (-α * (t - T)) + C₀ * Real.exp (-α * ((t - T) + T)) := add_le_add h1 h2
    _ ≤ C₀ * Real.exp (-α * (t - T)) + C₀ * Real.exp (-α * (t - T)) := by gcongr
    _ = (2 * C₀) * Real.exp (-α * (t - T)) := by ring

private lemma tendsto_truncated_sinusoid_energy_div {A : Matrix V V ℝ} {b : V → ℝ} {ω : ℝ}
    {v : V → ℂ} (hω : 0 < ω)
    (hres : ((Complex.I * ω) • (1 : Matrix V V ℂ) - A.map Complex.ofReal) *ᵥ v =
      Complex.ofReal ∘ b)
    {C₀ α : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 < α) (hdec₀ : ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • A) *ᵥ fun i ↦ (v i).re‖ ≤ C₀ * Real.exp (-α * s))
    (c : V → ℝ) :
    let T : ℕ → ℝ := fun k ↦ (2 * Real.pi * ((k : ℝ) + 1)) / ω
    let u : (k : ℕ) → ExtendedL2Signal := fun k ↦
      ⟨_, (causalDuhamel_truncated_sinusoid_props hω hres hC₀ hα hdec₀ k).1⟩
    (∀ k : ℕ, sisoOutputEnergy A b c (u k) < ⊤) ∧
      Tendsto (fun k : ℕ ↦ (sisoOutputEnergy A b c (u k)).toReal / T k)
        atTop (𝓝 (‖dotProduct (Complex.ofReal ∘ c) v‖ ^ 2 / 2)) := by
  intro T u
  have hT_nonneg : ∀ k : ℕ, 0 ≤ T k := fun k ↦ by dsimp [T]; positivity
  have hT_tendsto : Tendsto T atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi / ω) h1).congr fun k ↦ by
      dsimp [T]; ring
  have htrans : Tendsto (fun t : ℝ ↦
      dotProduct c (fun i ↦ ((NormedSpace.exp (t • A.map Complex.ofReal)).mulVec v i).re))
      atTop (𝓝 0) := by
    let Lc : ℝ := ∑ i : V, |c i|
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ Lc * (C₀ * Real.exp (-α * t))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have heq : (fun i ↦ ((NormedSpace.exp (t • A.map Complex.ofReal)).mulVec v i).re) =
          NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re := funext (exp_map_ofReal_mulVec_re A v t)
      rw [heq, Real.norm_eq_abs]
      exact (abs_dotProduct_le_sum_abs_mul_norm c _).trans
        (mul_le_mul_of_nonneg_left (hdec₀ t ht) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa [mul_zero] using ((Real.tendsto_exp_atBot.comp harg).const_mul C₀).const_mul Lc
  let B : ℝ := ((∑ i : V, |c i|) * (2 * C₀)) ^ 2 / (2 * α)
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have htail_bound : ∀ k : ℕ,
      (∫⁻ t in Set.Ioi (T k),
        ENNReal.ofReal ((dotProduct c (causalDuhamelState A b (u k).1 t)) ^ 2)) ≤
        ENNReal.ofReal B := fun k ↦
    lintegral_Ioi_sq_le_of_exp_decay c hα fun t ht ↦
      (causalDuhamel_truncated_sinusoid_props hω hres hC₀ hα hdec₀ k).2.2 ht
  have hsplit_energy : ∀ k : ℕ,
      sisoOutputEnergy A b c (u k) =
        ENNReal.ofReal
          (truncatedL2EnergySq
            (fun t ↦ dotProduct c (Dynamics.forcedExpState A (Complex.I * ω) v t)) (T k)) +
        ∫⁻ t in Set.Ioi (T k),
          ENNReal.ofReal ((dotProduct c (causalDuhamelState A b (u k).1 t)) ^ 2) := by
    intro k
    have hset : Set.Ici (0 : ℝ) = Set.Icc 0 (T k) ∪ Set.Ioi (T k) :=
      (Set.Icc_union_Ioi_eq_Ici (hT_nonneg k)).symm
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (T k)) (Set.Ioi (T k)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
    rw [sisoOutputEnergy_def, l2EnergySq_def, hset, lintegral_union measurableSet_Ioi hdisj]
    congr 1
    have hcont_y : Continuous
        fun t ↦ dotProduct c (Dynamics.forcedExpState A (Complex.I * ω) v t) := by
      have htr_f := isForcedLinearTrajectory_forcedExpState hres
      have hcont_x : Continuous (Dynamics.forcedExpState A (Complex.I * ω) v) :=
        continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun s ↦ (htr_f.2 s i).continuousAt
      exact Continuous.dotProduct continuous_const hcont_x
    have hlhs_congr : (∫⁻ t in Set.Icc 0 (T k),
        ENNReal.ofReal ((dotProduct c (causalDuhamelState A b (u k).1 t)) ^ 2)) =
      ∫⁻ t in Set.Icc 0 (T k),
        ENNReal.ofReal
          ((dotProduct c (Dynamics.forcedExpState A (Complex.I * ω) v t)) ^ 2) :=
      setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
        rw [(causalDuhamel_truncated_sinusoid_props hω hres hC₀ hα hdec₀ k).2.1 ht]
    have hint_y_sq : IntegrableOn
        (fun t : ℝ ↦ (dotProduct c (Dynamics.forcedExpState A (Complex.I * ω) v t)) ^ 2)
        (Set.Ioc 0 (T k)) volume := (hcont_y.pow 2).integrableOn_Ioc
    rw [hlhs_congr, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal hint_y_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← intervalIntegral.integral_of_le (hT_nonneg k), ← truncatedL2EnergySq_def]
  have hfin_k : ∀ k : ℕ, sisoOutputEnergy A b c (u k) < ⊤ := fun k ↦ by
    rw [hsplit_energy k]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, lt_of_le_of_lt (htail_bound k) ENNReal.ofReal_lt_top⟩
  refine ⟨hfin_k, ?_⟩
  have htrunc_lim : Tendsto (fun k : ℕ ↦
      truncatedL2EnergySq
        (fun t ↦ dotProduct c (Dynamics.forcedExpState A (Complex.I * ω) v t)) (T k) / T k)
      atTop (𝓝 (‖dotProduct (Complex.ofReal ∘ c) v‖ ^ 2 / 2)) :=
    (tendsto_truncatedL2EnergySq_div_forcedExpState hω.ne' htrans).comp hT_tendsto
  have hrem_lim : Tendsto (fun k : ℕ ↦
      ((sisoOutputEnergy A b c (u k)).toReal -
        truncatedL2EnergySq
          (fun t ↦ dotProduct c (Dynamics.forcedExpState A (Complex.I * ω) v t)) (T k)) / T k)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ B / T k) ?_ ?_
    · filter_upwards with k
      have htrunc_nn := truncatedL2EnergySq_nonneg
        (fun t ↦ dotProduct c (Dynamics.forcedExpState A (Complex.I * ω) v t)) (hT_nonneg k)
      have htail_fin : (∫⁻ t in Set.Ioi (T k),
          ENNReal.ofReal ((dotProduct c (causalDuhamelState A b (u k).1 t)) ^ 2)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (htail_bound k) ENNReal.ofReal_lt_top)
      have htoReal : (sisoOutputEnergy A b c (u k)).toReal =
          truncatedL2EnergySq
            (fun t ↦ dotProduct c (Dynamics.forcedExpState A (Complex.I * ω) v t)) (T k) +
          (∫⁻ t in Set.Ioi (T k),
            ENNReal.ofReal ((dotProduct c (causalDuhamelState A b (u k).1 t)) ^ 2)).toReal := by
        rw [hsplit_energy k, ENNReal.toReal_add ENNReal.ofReal_ne_top htail_fin,
          ENNReal.toReal_ofReal htrunc_nn]
      rw [htoReal, add_sub_cancel_left, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (hT_nonneg k))]
      refine div_le_div_of_nonneg_right ?_ (hT_nonneg k)
      calc (∫⁻ t in Set.Ioi (T k),
            ENNReal.ofReal ((dotProduct c (causalDuhamelState A b (u k).1 t)) ^ 2)).toReal
          ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail_bound k)
        _ = B := ENNReal.toReal_ofReal hB_nonneg
    · simpa using tendsto_const_nhds.div_atTop hT_tendsto
  have hsum_lim := htrunc_lim.add hrem_lim
  rw [add_zero] at hsum_lim
  exact hsum_lim.congr fun _ ↦ by ring

/-- **Full-period sinusoidal cutoff time-domain lower bound ($\omega > 0$)**: if
$(i\omega I - A) v = b$, $c_2 \cdot v \neq 0$, and $e^{s A}\,\mathrm{Re}\,v$ decays exponentially
for $s \ge 0$, then $|c_1 \cdot v / c_2 \cdot v|^2 \le \mathrm{sisoOutputToOutputGain}(A, b, c_1,
c_2)$. -/
theorem le_sisoOutputToOutputGain_of_resolvent {A : Matrix V V ℝ} {b c₁ c₂ : V → ℝ} {ω : ℝ}
    {v : V → ℂ} (hω : 0 < ω)
    (hres : ((Complex.I * ω) • (1 : Matrix V V ℂ) - A.map Complex.ofReal) *ᵥ v =
      Complex.ofReal ∘ b)
    (hc₂ : dotProduct (Complex.ofReal ∘ c₂) v ≠ 0)
    (hdecay : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • A) *ᵥ fun i ↦ (v i).re‖ ≤ C * Real.exp (-α * s)) :
    ENNReal.ofReal (‖dotProduct (Complex.ofReal ∘ c₁) v /
        dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2) ≤
      sisoOutputToOutputGain A b c₁ c₂ := by
  by_cases hfin : sisoOutputToOutputGain A b c₁ c₂ = ⊤
  · rw [hfin]; exact le_top
  have hlt_top : sisoOutputToOutputGain A b c₁ c₂ < ⊤ := lt_top_iff_ne_top.mpr hfin
  obtain ⟨C₀, α, hC₀, hα, hdec₀⟩ := hdecay
  let T : ℕ → ℝ := fun k ↦ (2 * Real.pi * ((k : ℝ) + 1)) / ω
  let u : ℕ → ExtendedL2Signal := fun k ↦
    ⟨_, (causalDuhamel_truncated_sinusoid_props hω hres hC₀ hα hdec₀ k).1⟩
  have hT_pos : ∀ k : ℕ, 0 < T k := fun k ↦ by dsimp [T]; positivity
  obtain ⟨_, hlim₁⟩ := tendsto_truncated_sinusoid_energy_div hω hres hC₀ hα hdec₀ c₁
  obtain ⟨hfin₂, hlim₂⟩ := tendsto_truncated_sinusoid_energy_div hω hres hC₀ hα hdec₀ c₂
  have hlim₂_pos : 0 < ‖dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2 / 2 := by
    have hnorm_pos : 0 < ‖dotProduct (Complex.ofReal ∘ c₂) v‖ := norm_pos_iff.mpr hc₂
    positivity
  have hquot_lim : Tendsto (fun k : ℕ ↦
      ((sisoOutputEnergy A b c₁ (u k)).toReal / T k) /
        ((sisoOutputEnergy A b c₂ (u k)).toReal / T k)) atTop
      (𝓝 (‖dotProduct (Complex.ofReal ∘ c₁) v / dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2)) := by
    have hq := hlim₁.div hlim₂ hlim₂_pos.ne'
    have htarget : (‖dotProduct (Complex.ofReal ∘ c₁) v‖ ^ 2 / 2) /
        (‖dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2 / 2) =
        ‖dotProduct (Complex.ofReal ∘ c₁) v / dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2 := by
      rw [norm_div, div_pow]; field_simp
    rwa [htarget] at hq
  have hev_le : ∀ᶠ k : ℕ in atTop,
      ((sisoOutputEnergy A b c₁ (u k)).toReal / T k) /
        ((sisoOutputEnergy A b c₂ (u k)).toReal / T k) ≤
      (sisoOutputToOutputGain A b c₁ c₂).toReal := by
    filter_upwards [(tendsto_order.mp hlim₂).1 0 hlim₂_pos] with k hk_pos
    have hk_pos' : 0 < (sisoOutputEnergy A b c₂ (u k)).toReal / T k := hk_pos
    have hE₂_pos : 0 < (sisoOutputEnergy A b c₂ (u k)).toReal := by
      by_contra hle; push Not at hle
      have : (sisoOutputEnergy A b c₂ (u k)).toReal / T k ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (hT_pos k).le
      linarith
    rw [div_div_div_cancel_right₀ (hT_pos k).ne', div_le_iff₀ hE₂_pos]
    have hfin₂_k : sisoOutputEnergy A b c₂ (u k) < ⊤ := hfin₂ k
    have hineq := sisoOutputEnergy_le_mul_of_lt_top hlt_top hfin₂_k
    have hmul_ne_top : sisoOutputToOutputGain A b c₁ c₂ * sisoOutputEnergy A b c₂ (u k) ≠ ⊤ :=
      ne_of_lt (ENNReal.mul_lt_top hlt_top hfin₂_k)
    have htr := ENNReal.toReal_mono hmul_ne_top hineq
    rwa [ENNReal.toReal_mul] at htr
  calc ENNReal.ofReal (‖dotProduct (Complex.ofReal ∘ c₁) v /
          dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2)
      ≤ ENNReal.ofReal (sisoOutputToOutputGain A b c₁ c₂).toReal :=
        ENNReal.ofReal_le_ofReal (le_of_tendsto hquot_lim hev_le)
    _ = sisoOutputToOutputGain A b c₁ c₂ := ENNReal.ofReal_toReal hfin

/-- **Two-sided nonzero-frequency resolvent lower bound ($\omega \neq 0$)**: deduced from
`le_sisoOutputToOutputGain_of_resolvent` via complex conjugation $v \mapsto \bar{v}$ for
$\omega < 0$. -/
theorem le_sisoOutputToOutputGain_of_resolvent_ne_zero {A : Matrix V V ℝ} {b c₁ c₂ : V → ℝ}
    {ω : ℝ} {v : V → ℂ} (hω : ω ≠ 0)
    (hres : ((Complex.I * ω) • (1 : Matrix V V ℂ) - A.map Complex.ofReal) *ᵥ v =
      Complex.ofReal ∘ b)
    (hc₂ : dotProduct (Complex.ofReal ∘ c₂) v ≠ 0)
    (hdecay : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • A) *ᵥ fun i ↦ (v i).re‖ ≤ C * Real.exp (-α * s)) :
    ENNReal.ofReal (‖dotProduct (Complex.ofReal ∘ c₁) v /
        dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2) ≤
      sisoOutputToOutputGain A b c₁ c₂ := by
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · let v' : V → ℂ := fun i ↦ starRingEnd ℂ (v i)
    have hres' : ((Complex.I * ((-ω : ℝ) : ℂ)) • (1 : Matrix V V ℂ) - A.map Complex.ofReal) *ᵥ v' =
        Complex.ofReal ∘ b := by
      ext i
      have hi := congrArg (starRingEnd ℂ) (congrFun hres i)
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul,
        Complex.conj_ofReal] at hi ⊢
      rw [← hi]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j <;> simp [v', hij, Complex.ofReal_neg, mul_neg, neg_mul]
    have hdot_conj : ∀ c : V → ℝ,
        dotProduct (Complex.ofReal ∘ c) v' = starRingEnd ℂ (dotProduct (Complex.ofReal ∘ c) v) := by
      intro c
      simp [v', dotProduct, map_sum, map_mul, Complex.conj_ofReal]
    have hc₂' : dotProduct (Complex.ofReal ∘ c₂) v' ≠ 0 := by
      rw [hdot_conj c₂]
      exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hc₂
    have hre_eq : (fun i ↦ (v' i).re) = fun i ↦ (v i).re := by
      ext i; simp [v']
    have hdec' : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ s : ℝ, 0 ≤ s →
        ‖NormedSpace.exp (s • A) *ᵥ fun i ↦ (v' i).re‖ ≤ C * Real.exp (-α * s) := by
      simpa [hre_eq] using hdecay
    have hle :=
      le_sisoOutputToOutputGain_of_resolvent (c₁ := c₁) (neg_pos.mpr hneg) hres' hc₂' hdec'
    have hnorm_eq : ‖dotProduct (Complex.ofReal ∘ c₁) v' / dotProduct (Complex.ofReal ∘ c₂) v'‖ =
        ‖dotProduct (Complex.ofReal ∘ c₁) v / dotProduct (Complex.ofReal ∘ c₂) v‖ := by
      rw [hdot_conj c₁, hdot_conj c₂, ← map_div₀ (starRingEnd ℂ), Complex.norm_conj]
    rwa [hnorm_eq] at hle
  · exact le_sisoOutputToOutputGain_of_resolvent hpos hres hc₂ hdecay

/-- **Imaginary-axis $H_\infty$ lower bound**: if $A$ has no nonzero purely imaginary eigenvalues,
$P_2(i\omega) \neq 0$ for all $\omega \in \mathbb{R}$, and $e^{s A}\,\mathrm{Re}((i\omega I -
A_{\mathbb{C}})^{-1} b_{\mathbb{C}})$ decays exponentially for each $\omega \neq 0$, then
$\sup_{\omega \in \mathbb{R}} |P_1(i\omega) / P_2(i\omega)|^2 \le
\mathrm{sisoOutputToOutputGain}(A, b, c_1, c_2)$. -/
theorem iSup_numerRatioSq_le_sisoOutputToOutputGain {A : Matrix V V ℝ} {b c₁ c₂ : V → ℝ}
    (hno_imag_eig : ∀ ω : ℝ, ω ≠ 0 →
      ((Matrix.sisoDenomPoly A).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0)
    (hP₂_imag : ∀ ω : ℝ,
      ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0)
    (hdecay : ∀ ω : ℝ, ω ≠ 0 → ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • A) *ᵥ fun i ↦
        ((((Complex.I * ω) • (1 : Matrix V V ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
          (Complex.ofReal ∘ b)) i).re‖ ≤ C * Real.exp (-α * s)) :
    (⨆ ω : ℝ, ENNReal.ofReal
      (‖((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
        ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω)‖ ^ 2)) ≤
      sisoOutputToOutputGain A b c₁ c₂ := by
  have hle_ne_zero : ∀ {ω : ℝ}, ω ≠ 0 →
      ENNReal.ofReal
        (‖((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
          ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω)‖ ^ 2) ≤
        sisoOutputToOutputGain A b c₁ c₂ := by
    intro ω hω
    set s : ℂ := Complex.I * ω
    set M : Matrix V V ℂ := s • (1 : Matrix V V ℂ) - A.map Complex.ofReal
    set v : V → ℂ := M⁻¹ *ᵥ (Complex.ofReal ∘ b)
    have hA_map : A.map Complex.ofReal = A.map Complex.ofRealHom := rfl
    have hden_s : (Matrix.sisoDenomPoly (A.map Complex.ofReal)).eval s ≠ 0 := by
      rw [hA_map, Matrix.sisoDenomPoly_map]
      exact hno_imag_eig ω hω
    have hdet_u : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
      rwa [← Matrix.sisoDenomPoly_eval (A.map Complex.ofReal) s])
    have hres : M *ᵥ v = Complex.ofReal ∘ b := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet_u, Matrix.one_mulVec]
    have hdot_eq : ∀ c : V → ℝ, dotProduct (Complex.ofReal ∘ c) v =
        ((Matrix.sisoNumerPoly A b c).map Complex.ofRealHom).eval s /
          (Matrix.sisoDenomPoly (A.map Complex.ofReal)).eval s := by
      intro c
      have hc_map : (Complex.ofReal ∘ c) = (Complex.ofRealHom ∘ c) := rfl
      have hb_map : (Complex.ofReal ∘ b) = (Complex.ofRealHom ∘ b) := rfl
      change Matrix.sisoTransferFun (A.map Complex.ofReal) (Complex.ofReal ∘ b)
        (Complex.ofReal ∘ c) s = _
      rw [Matrix.sisoTransferFun_eq_div _ _ _ hden_s, hA_map, hb_map, hc_map,
        Matrix.sisoNumerPoly_map]
    have hc₂_ne : dotProduct (Complex.ofReal ∘ c₂) v ≠ 0 := by
      rw [hdot_eq c₂]
      exact div_ne_zero (hP₂_imag ω) hden_s
    have hrat_eq : dotProduct (Complex.ofReal ∘ c₁) v / dotProduct (Complex.ofReal ∘ c₂) v =
        ((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval s /
          ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval s := by
      rw [hdot_eq c₁, hdot_eq c₂, div_div_div_cancel_right₀ hden_s]
    have hbound := le_sisoOutputToOutputGain_of_resolvent_ne_zero (c₁ := c₁) hω hres hc₂_ne
      (hdecay ω hω)
    rwa [hrat_eq] at hbound
  refine iSup_le fun ω ↦ ?_
  by_cases hω : ω = 0
  · subst hω
    let ωn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hωn_ne : ∀ n : ℕ, ωn n ≠ 0 := fun n ↦ by dsimp [ωn]; positivity
    have hωn_lim : Tendsto ωn atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let f : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal
      (‖((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * w) /
        ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * w)‖ ^ 2)
    have hf_cont : ContinuousAt f 0 := by
      have hnum_cont : Continuous fun w : ℝ ↦
          ((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * w) :=
        ((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).continuous.comp
          (continuous_const.mul Complex.continuous_ofReal)
      have hden_cont : Continuous fun w : ℝ ↦
          ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * w) :=
        ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).continuous.comp
          (continuous_const.mul Complex.continuous_ofReal)
      have hdiv_cont : ContinuousAt (fun w : ℝ ↦
          ((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * w) /
            ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * w)) 0 :=
        hnum_cont.continuousAt.div hden_cont.continuousAt (by simpa using hP₂_imag 0)
      exact ENNReal.continuous_ofReal.continuousAt.comp (hdiv_cont.norm.pow 2)
    have hf0 : f (0 : ℝ) ≤ sisoOutputToOutputGain A b c₁ c₂ :=
      le_of_tendsto (hf_cont.tendsto.comp hωn_lim)
        (Eventually.of_forall fun n ↦ hle_ne_zero (hωn_ne n))
    simpa [f] using hf0
  · exact hle_ne_zero hω

/-- **High-frequency relative-degree blowup**: if $(A, b, c_1)$ has relative degree $r_1$,
$(A, b, c_2)$ has relative degree $r_2$, $r_1 < r_2$, and the sinusoidal steady-state transient
$e^{s A}\,\mathrm{Re}((i\omega I - A_{\mathbb{C}})^{-1} b_{\mathbb{C}})$ decays exponentially for
sufficiently large $\omega > 0$, then `sisoOutputToOutputGain A b c₁ c₂ = ⊤`. -/
theorem sisoOutputToOutputGain_eq_top_of_hasRelativeDegree_lt {A : Matrix V V ℝ} {b c₁ c₂ : V → ℝ}
    {r₁ r₂ : ℕ} (h₁ : Matrix.HasRelativeDegree A b c₁ r₁)
    (h₂ : Matrix.HasRelativeDegree A b c₂ r₂) (hlt : r₁ < r₂)
    (hdecay : ∀ᶠ ω : ℝ in atTop, ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • A) *ᵥ fun i ↦
        ((((Complex.I * ω) • (1 : Matrix V V ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
          (Complex.ofReal ∘ b)) i).re‖ ≤ C * Real.exp (-α * s)) :
    sisoOutputToOutputGain A b c₁ c₂ = ⊤ := by
  by_contra hne_top
  set J : ℝ := (sisoOutputToOutputGain A b c₁ c₂).toReal
  have h₁ℂ : Matrix.HasRelativeDegree (A.map Complex.ofReal) (Complex.ofReal ∘ b)
      (Complex.ofReal ∘ c₁) r₁ :=
    (Matrix.hasRelativeDegree_map_iff (f := Complex.ofRealHom) Complex.ofReal_injective
      A b c₁ r₁).mpr h₁
  have h₂ℂ : Matrix.HasRelativeDegree (A.map Complex.ofReal) (Complex.ofReal ∘ b)
      (Complex.ofReal ∘ c₂) r₂ :=
    (Matrix.hasRelativeDegree_map_iff (f := Complex.ofRealHom) Complex.ofReal_injective
      A b c₂ r₂).mpr h₂
  have hdiv_top := Matrix.tendsto_sisoGainRatioSq_imagAxis_atTop_of_lt h₁ℂ h₂ℂ hlt
  have hcob : Tendsto (fun ω : ℝ ↦ Complex.I * (ω : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_id.congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun ω hω ↦ by simp [abs_of_nonneg hω]
  have hev_poly_ne : ∀ {P : ℂ[X]}, P ≠ 0 → ∀ᶠ ω : ℝ in atTop, P.eval (Complex.I * ω) ≠ 0 := by
    intro P hP
    have hmem : {z : ℂ | P.eval z ≠ 0} ∈ Bornology.cobounded ℂ :=
      Bornology.isBounded_compl_iff.mp <|
        (P.roots.toFinset.finite_toSet.subset fun z hz ↦ by
          simpa [Polynomial.mem_roots hP, Polynomial.IsRoot.def] using hz).isBounded
    exact hcob.eventually hmem
  have hev_den := hev_poly_ne (Matrix.sisoDenomPoly_monic (A.map Complex.ofReal)).ne_zero
  have hev_num₂ := hev_poly_ne h₂ℂ.sisoNumerPoly_ne_zero
  have hev_gt := hdiv_top.eventually (eventually_ge_atTop (max J 0 + 1))
  obtain ⟨ω, ⟨⟨⟨hω_pos, hdec_ω⟩, hden_ω⟩, hnum₂_ω⟩, hgt_ω⟩ :=
    ((((eventually_gt_atTop (0 : ℝ)).and hdecay).and hev_den).and hev_num₂).and hev_gt |>.exists
  set s : ℂ := Complex.I * ω
  set M : Matrix V V ℂ := s • (1 : Matrix V V ℂ) - A.map Complex.ofReal
  set v : V → ℂ := M⁻¹ *ᵥ (Complex.ofReal ∘ b)
  have hdet_u : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
    rwa [← Matrix.sisoDenomPoly_eval (A.map Complex.ofReal) s])
  have hres : M *ᵥ v = Complex.ofReal ∘ b := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet_u, Matrix.one_mulVec]
  have hc₂_ne : dotProduct (Complex.ofReal ∘ c₂) v ≠ 0 := by
    change Matrix.sisoTransferFun (A.map Complex.ofReal) (Complex.ofReal ∘ b)
      (Complex.ofReal ∘ c₂) s ≠ 0
    rw [Matrix.sisoTransferFun_eq_div _ _ _ hden_ω]
    exact div_ne_zero hnum₂_ω hden_ω
  have hle_gain := le_sisoOutputToOutputGain_of_resolvent (c₁ := c₁) hω_pos hres hc₂_ne hdec_ω
  have hratio_eq : ‖dotProduct (Complex.ofReal ∘ c₁) v / dotProduct (Complex.ofReal ∘ c₂) v‖ ^ 2 =
      Matrix.sisoGainRatioSq (A.map Complex.ofReal) (Complex.ofReal ∘ b)
        (Complex.ofReal ∘ c₁) (Complex.ofReal ∘ c₂) s := rfl
  rw [hratio_eq] at hle_gain
  have htoReal := ENNReal.toReal_mono hne_top hle_gain
  rw [ENNReal.toReal_ofReal (Matrix.sisoGainRatioSq_nonneg _ _ _ _ _)] at htoReal
  have hJ_le : J ≤ max J 0 := le_max_left J 0
  dsimp [s] at htoReal
  linarith

private lemma isForcedLinearTrajectory_openRHP_sub_exp {A : Matrix V V ℝ} {b : V → ℝ}
    {μ g : ℂ} {v : V → ℂ}
    (hzero_eq : (μ • (1 : Matrix V V ℂ) - A.map Complex.ofReal) *ᵥ v = g • (Complex.ofReal ∘ b)) :
    IsForcedLinearTrajectory A b (fun t ↦ (g * Complex.exp (μ * t)).re)
      (fun t i ↦ (Complex.exp (μ * t) * v i).re -
        (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re) i) := by
  refine ⟨by ext i; simp, fun t i ↦ ?_⟩
  have hμv : μ • v = (A.map Complex.ofReal) *ᵥ v + g • (Complex.ofReal ∘ b) := by
    have heq := hzero_eq
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add'] at heq
  have hcoord : μ * v i = ∑ j : V, (A i j : ℂ) * v j + g * (b i : ℂ) := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hμv i
  have hd_exp : HasDerivAt (fun s : ℝ ↦ (Complex.exp (μ * s) * v i).re)
      (Complex.exp (μ * t) * (μ * v i)).re t := by
    have hd_arg : HasDerivAt (fun w : ℂ ↦ μ * w) μ (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul μ
    have hd_c : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * s) * v i)
        ((Complex.exp (μ * t) * μ) * v i) t :=
      (((Complex.hasDerivAt_exp _).comp (t : ℂ) hd_arg).comp_ofReal).mul_const (v i)
    have hd_re : HasDerivAt (Complex.reCLM ∘ fun s : ℝ ↦ Complex.exp (μ * s) * v i)
        (Complex.reCLM ((Complex.exp (μ * t) * μ) * v i)) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_c
    exact hd_re.congr_deriv (by simp [mul_assoc])
  have hd_mat : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ fun j ↦ (v j).re)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re)) t := by
    simpa [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A (fun j ↦ (v j).re) t
  have hd_mat_i : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) *ᵥ fun j ↦ (v j).re) i)
      ((A *ᵥ (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re)) i) t :=
    (hasDerivAt_pi.mp hd_mat) i
  refine (hd_exp.sub hd_mat_i).congr_deriv ?_
  rw [hcoord, mul_add, Complex.add_re]
  have hsum_re : (Complex.exp (μ * t) * ∑ j : V, (A i j : ℂ) * v j).re =
      ∑ j : V, A i j * (Complex.exp (μ * t) * v j).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : Complex.exp (μ * t) * ((A i j : ℂ) * v j) =
        (A i j : ℂ) * (Complex.exp (μ * t) * v j) := by ring
    rw [this, Complex.re_ofReal_mul]
  have hg_re : (Complex.exp (μ * t) * (g * (b i : ℂ))).re =
      (g * Complex.exp (μ * t)).re * b i := by
    have : Complex.exp (μ * t) * (g * (b i : ℂ)) =
        (b i : ℂ) * (g * Complex.exp (μ * t)) := by ring
    rw [this, Complex.re_ofReal_mul, mul_comm]
  rw [hsum_re, hg_re]
  simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma l2EnergySq_re_exp_mul_eq_top {μ z₁ : ℂ} (hμ : 0 < μ.re) (hz₁ : z₁ ≠ 0)
    (hz₁_real : μ.im = 0 → z₁.re ≠ 0) :
    l2EnergySq (fun t ↦ (Complex.exp (μ * t) * z₁).re) = ⊤ := by
  by_contra hmode_ne
  set M_mode : ℝ := (l2EnergySq (fun t ↦ (Complex.exp (μ * t) * z₁).re)).toReal
  have hcont_m : Continuous fun t : ℝ ↦ (Complex.exp (μ * t) * z₁).re :=
    Complex.continuous_re.comp
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)
  have htrunc_le : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, ((Complex.exp (μ * t) * z₁).re) ^ 2) ≤ M_mode := by
    intro T hT
    have hint_m_sq : IntegrableOn (fun x : ℝ ↦ ((Complex.exp (μ * x) * z₁).re) ^ 2)
        (Set.Ioc 0 T) volume := (hcont_m.pow 2).integrableOn_Ioc
    have hle_enn : ENNReal.ofReal (∫ t in (0 : ℝ)..T, ((Complex.exp (μ * t) * z₁).re) ^ 2) ≤
        l2EnergySq (fun t ↦ (Complex.exp (μ * t) * z₁).re) := by
      rw [intervalIntegral.integral_of_le hT,
        ofReal_integral_eq_lintegral_ofReal hint_m_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _),
        l2EnergySq_def]
      exact lintegral_mono_set fun _ ht ↦ ht.1.le
    have htr := ENNReal.toReal_mono hmode_ne hle_enn
    rwa [ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)] at htr
  by_cases him : μ.im = 0
  · have hz_re : z₁.re ≠ 0 := hz₁_real him
    have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him
    have hfun_eq : ∀ t : ℝ, (Complex.exp (μ * t) * z₁).re = Real.exp (μ.re * t) * z₁.re := by
      intro t
      conv_lhs => rw [hμ_eq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
    have hdiv : Tendsto
        (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ((Complex.exp (μ * t) * z₁).re) ^ 2) atTop atTop := by
      let x₁ : Fin 1 → ℝ := fun _ ↦ z₁.re
      let c_one : Fin 1 → ℝ := fun _ ↦ 1
      have hdot1 : dotProduct c_one x₁ ≠ 0 := by simp [c_one, x₁, dotProduct, hz_re]
      have hlim1 := Matrix.tendsto_intervalIntegral_sq_dotProduct_zeroDynamicsState_atTop
        hdot1 hμ
      refine hlim1.congr fun T ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hfun_eq t]
      simp [c_one, x₁, dotProduct]
    obtain ⟨T, hT0, hgt⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and
        (hdiv.eventually (eventually_ge_atTop (M_mode + 1)))).exists
    linarith [htrunc_le T hT0]
  · have hsin_lim := tendsto_truncatedL2EnergySq_div_sinusoid him z₁
    have hcont_s : Continuous fun t : ℝ ↦ (Complex.exp (Complex.I * μ.im * t) * z₁).re :=
      Complex.continuous_re.comp
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)
    have hev_le_M : ∀ᶠ T : ℝ in atTop,
        truncatedL2EnergySq (fun t ↦ (Complex.exp (Complex.I * μ.im * t) * z₁).re) T / T ≤
          M_mode / T := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine div_le_div_of_nonneg_right ?_ hT.le
      refine (?_ : _ ≤ ∫ t in (0 : ℝ)..T, ((Complex.exp (μ * t) * z₁).re) ^ 2).trans
        (htrunc_le T hT.le)
      rw [truncatedL2EnergySq_def]
      refine intervalIntegral.integral_mono_on hT.le
        ((hcont_s.pow 2).intervalIntegrable 0 T)
        ((hcont_m.pow 2).intervalIntegrable 0 T) fun t ht ↦ ?_
      have hsplit : μ * (t : ℂ) = (μ.re * t : ℝ) + Complex.I * μ.im * t := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      have hre_eq : (Complex.exp (μ * t) * z₁).re =
          Real.exp (μ.re * t) * (Complex.exp (Complex.I * μ.im * t) * z₁).re := by
        rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, mul_assoc, Complex.re_ofReal_mul]
      rw [hre_eq, mul_pow]
      have hexp_ge : 1 ≤ Real.exp (μ.re * t) ^ 2 := by
        have h1 : 1 ≤ Real.exp (μ.re * t) := Real.one_le_exp (mul_nonneg hμ.le ht.1)
        nlinarith
      nlinarith [sq_nonneg ((Complex.exp (Complex.I * μ.im * t) * z₁).re)]
    have hzero_lim : Tendsto (fun T : ℝ ↦ M_mode / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hle_zero : ‖z₁‖ ^ 2 / 2 ≤ 0 := le_of_tendsto_of_tendsto hsin_lim hzero_lim hev_le_M
    have hpos_z₁ : 0 < ‖z₁‖ ^ 2 / 2 := by
      have : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
      positivity
    linarith

/-- **Open right-half-plane invariant-zero blowup**: if $\mathrm{Re}\,\mu > 0$,
$(\mu I - A_{\mathbb{C}}) v = g b_{\mathbb{C}}$, $c_{2,\mathbb{C}} \cdot v = 0$,
$c_{1,\mathbb{C}} \cdot v \neq 0$ (with nonzero real part if $\mathrm{Im}\,\mu = 0$), and the
zero-initial-state transient $e^{t A}\,\mathrm{Re}\,v$ decays exponentially, then the smooth input
$u(t) = \mathrm{Re}(g e^{\mu t}) \in \mathcal{L}_{2e}[0, \infty)$ yields finite monitor energy
`sisoOutputEnergy A b c₂ u < ⊤`, infinite target energy `sisoOutputEnergy A b c₁ u = ⊤`, and hence
`sisoOutputToOutputGain A b c₁ c₂ = ⊤`. -/
theorem sisoOutputToOutputGain_eq_top_of_openRHP_zero {A : Matrix V V ℝ} {b c₁ c₂ : V → ℝ}
    {μ g : ℂ} {v : V → ℂ} (hμ : 0 < μ.re)
    (hzero_eq : (μ • (1 : Matrix V V ℂ) - A.map Complex.ofReal) *ᵥ v = g • (Complex.ofReal ∘ b))
    (hc₂ : dotProduct (Complex.ofReal ∘ c₂) v = 0)
    (hc₁ : dotProduct (Complex.ofReal ∘ c₁) v ≠ 0)
    (hc₁_real : μ.im = 0 → (dotProduct (Complex.ofReal ∘ c₁) v).re ≠ 0)
    (hdecay : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • A) *ᵥ fun i ↦ (v i).re‖ ≤ C * Real.exp (-α * t)) :
    sisoOutputToOutputGain A b c₁ c₂ = ⊤ := by
  obtain ⟨C, α, -, hα, hdec⟩ := hdecay
  let u_raw : ℝ → ℝ := fun t ↦ (g * Complex.exp (μ * t)).re
  have hu_cont : Continuous u_raw :=
    Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  let u : ExtendedL2Signal := ⟨u_raw, Continuous.isExtendedL2Signal hu_cont⟩
  let x_traj : ℝ → V → ℝ := fun t i ↦
    (Complex.exp (μ * t) * v i).re - (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re) i
  have hx_eq : ∀ {t : ℝ}, 0 ≤ t → causalDuhamelState A b u_raw t = x_traj t := fun ht ↦
    ((isForcedLinearTrajectory_openRHP_sub_exp hzero_eq).eq_causalDuhamelState_of_nonneg
      u.2 ht).symm
  have hdot_exp : ∀ (c : V → ℝ) (t : ℝ),
      dotProduct c (fun i ↦ (Complex.exp (μ * t) * v i).re) =
        (Complex.exp (μ * t) * dotProduct (Complex.ofReal ∘ c) v).re := fun c t ↦ by
    simp only [dotProduct, Function.comp_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : Complex.exp (μ * t) * ((c i : ℂ) * v i) =
        (c i : ℂ) * (Complex.exp (μ * t) * v i) := by ring
    rw [this, Complex.re_ofReal_mul]
  have htrans_fin : ∀ c : V → ℝ,
      l2EnergySq (fun t ↦ dotProduct c (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re)) < ⊤ := by
    intro c
    rw [l2EnergySq_def, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact lt_of_le_of_lt
      (lintegral_Ioi_sq_le_of_exp_decay c hα fun t ht ↦ by
        simpa using hdec t (le_of_lt ht))
      ENNReal.ofReal_lt_top
  have hE₂_fin : sisoOutputEnergy A b c₂ u < ⊤ := by
    have hcongr : sisoOutputEnergy A b c₂ u =
        l2EnergySq (fun t ↦ dotProduct c₂ (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re)) := by
      rw [sisoOutputEnergy_def, l2EnergySq_def, l2EnergySq_def]
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
      have hy₂ : dotProduct c₂ (causalDuhamelState A b u_raw t) =
          -dotProduct c₂ (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re) := by
        rw [hx_eq ht]
        have hsub : x_traj t = (fun i ↦ (Complex.exp (μ * t) * v i).re) -
            NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re := rfl
        rw [hsub, dotProduct_sub, hdot_exp c₂ t, hc₂, mul_zero, Complex.zero_re, zero_sub]
      rw [hy₂, neg_sq]
    rw [hcongr]
    exact htrans_fin c₂
  set z₁ : ℂ := dotProduct (Complex.ofReal ∘ c₁) v
  have hmode_top : l2EnergySq (fun t ↦ (Complex.exp (μ * t) * z₁).re) = ⊤ :=
    l2EnergySq_re_exp_mul_eq_top hμ hc₁ hc₁_real
  have hE₁_top : sisoOutputEnergy A b c₁ u = ⊤ := by
    by_contra hE₁_ne
    have hE₁_lt : sisoOutputEnergy A b c₁ u < ⊤ := lt_top_iff_ne_top.mpr hE₁_ne
    have hle_sum : l2EnergySq (fun t ↦ (Complex.exp (μ * t) * z₁).re) ≤
        2 * sisoOutputEnergy A b c₁ u +
          2 * l2EnergySq (fun t ↦ dotProduct c₁ (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re)) := by
      have htwo_int : ∀ f : ℝ → ℝ, Measurable f →
          2 * l2EnergySq f = ∫⁻ t in Set.Ici 0, ENNReal.ofReal (2 * (f t) ^ 2) := by
        intro f hf
        rw [l2EnergySq_def, ← lintegral_const_mul _ ((hf.pow_const 2).ennreal_ofReal)]
        refine setLIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      have hm1 : Measurable fun t ↦ dotProduct c₁ (causalDuhamelState A b u_raw t) :=
        (Continuous.dotProduct continuous_const
          (u.2.continuous_causalDuhamelState A b)).measurable
      have hm2 : Measurable fun t ↦
          dotProduct c₁ (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re) :=
        (Continuous.dotProduct continuous_const
          (continuous_iff_continuousAt.mpr fun t ↦
            (Matrix.hasDerivAt_exp_smul_mulVec A (fun j ↦ (v j).re) t).continuousAt)).measurable
      rw [sisoOutputEnergy_def, htwo_int _ hm1, htwo_int _ hm2,
        ← lintegral_add_left ((hm1.pow_const 2 |>.const_mul 2).ennreal_ofReal), l2EnergySq_def]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdecomp : (Complex.exp (μ * t) * z₁).re =
          dotProduct c₁ (causalDuhamelState A b u_raw t) +
            dotProduct c₁ (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re) := by
        rw [hx_eq ht]
        have hsub : x_traj t = (fun i ↦ (Complex.exp (μ * t) * v i).re) -
            NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re := rfl
        rw [hsub, dotProduct_sub, ← hdot_exp c₁ t]
        ring
      rw [hdecomp]
      nlinarith [sq_nonneg (dotProduct c₁ (causalDuhamelState A b u_raw t) -
        dotProduct c₁ (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re))]
    have hlt_rhs : 2 * sisoOutputEnergy A b c₁ u +
        2 * l2EnergySq
          (fun t ↦ dotProduct c₁ (NormedSpace.exp (t • A) *ᵥ fun j ↦ (v j).re)) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hE₁_lt,
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top (htrans_fin c₁)⟩
    exact absurd (lt_of_le_of_lt hle_sum hlt_rhs) (by rw [hmode_top]; simp)
  by_contra hgain_ne
  have hgain_lt : sisoOutputToOutputGain A b c₁ c₂ < ⊤ := lt_top_iff_ne_top.mpr hgain_ne
  have hineq := sisoOutputEnergy_le_mul_of_lt_top hgain_lt hE₂_fin
  have hlt_prod : sisoOutputToOutputGain A b c₁ c₂ * sisoOutputEnergy A b c₂ u < ⊤ :=
    ENNReal.mul_lt_top hgain_lt hE₂_fin
  exact absurd (lt_of_le_of_lt hineq hlt_prod) (by rw [hE₁_top]; simp)

end CausalDuhamel

/-! ### Section 3: Standard Lean axioms Non-Vacuity and Blowup Sharpness Witnesses -/

section Witnesses

private lemma fin2_diag_self_sisoOutputToOutputGain_eq_one
    {K α : ℝ} (hα : 0 < α)
    (hdecA : ∀ (w : Fin 2 → ℝ) (t : ℝ), 0 ≤ t →
      ‖NormedSpace.exp (t • Matrix.diagonal (![-1, -2] : Fin 2 → ℝ)) *ᵥ w‖ ≤
        (K * ‖w‖) * Real.exp (-α * t)) :
    sisoOutputToOutputGain (Matrix.diagonal ![-1, -2]) ![1, 1] ![1, 0] ![1, 0] = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
  let b : Fin 2 → ℝ := ![1, 1]
  refine unitPrimalOutputGain_self_eq_one (isQuadraticEnergy_sisoOutputEnergy A b ![1, 0]) ?_
  let u_step_raw : ℝ → ℝ := Set.indicator (Set.Icc 0 1) (fun _ ↦ (1 : ℝ))
  have hu_step : IsExtendedL2Signal u_step_raw := by
    refine ⟨(measurable_const.indicator measurableSet_Icc).aestronglyMeasurable, fun S hS ↦ ?_⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hS]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      (((measurable_const.indicator measurableSet_Icc).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with t
    by_cases ht : t ∈ Set.Icc 0 1 <;> simp [u_step_raw, ht]
  let u_step : ExtendedL2Signal := ⟨u_step_raw, hu_step⟩
  refine ⟨u_step, ?_, ?_⟩
  · have hcont_y : Continuous fun t ↦ dotProduct ![1, 0] (causalDuhamelState A b u_step_raw t) :=
      Continuous.dotProduct continuous_const (hu_step.continuous_causalDuhamelState A b)
    have hy_half : dotProduct ![1, 0] (causalDuhamelState A b u_step_raw 1) > 0 := by
      have htraj : IsForcedLinearTrajectory A b (fun _ ↦ (1 : ℝ))
          (fun t ↦ ![1 - Real.exp (-t), (1 - Real.exp (-2 * t)) / 2]) := by
        refine ⟨by ext i; fin_cases i <;> simp, fun t i ↦ ?_⟩
        fin_cases i
        · have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
            simpa using ((hasDerivAt_id t).neg.exp).const_sub 1
          refine hd.congr_deriv ?_
          simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · have hd : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2)
              (Real.exp (-2 * t)) t := by
            have hd1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
              simpa using (hasDerivAt_id t).const_mul (-2)
            have hd2 := ((hd1.exp).const_sub 1).div_const 2
            exact hd2.congr_deriv (by ring)
          refine hd.congr_deriv ?_
          simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have heq1 := htraj.eq_causalDuhamelState_of_nonneg isExtendedL2Signal_const_one zero_le_one
      have hcongr : causalDuhamelState A b u_step_raw 1 =
          causalDuhamelState A b (fun _ ↦ (1 : ℝ)) 1 := by
        rw [causalDuhamelState_of_nonneg _ _ _ zero_le_one,
          causalDuhamelState_of_nonneg _ _ _ zero_le_one]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        simp [u_step_raw, hs]
      rw [hcongr, ← heq1]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero, sub_pos]
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_y.continuousAt
      (dotProduct ![1, 0] (causalDuhamelState A b u_step_raw 1) / 2) (half_pos hy_half)
    set a₀ : ℝ := max (1 / 2 : ℝ) (1 - δ / 2)
    have ha₀_nn : 0 ≤ a₀ := le_trans (by norm_num) (le_max_left _ _)
    have ha₀_lt : a₀ < 1 := max_lt (by norm_num) (by linarith)
    set c_pos : ℝ := dotProduct ![1, 0] (causalDuhamelState A b u_step_raw 1) / 2
    have hc_pos : 0 < c_pos := half_pos hy_half
    have hge_on : ∀ t ∈ Set.Icc a₀ 1,
        c_pos ^ 2 ≤ (dotProduct ![1, 0] (causalDuhamelState A b u_step_raw t)) ^ 2 := by
      intro t ht
      have hdist : dist t 1 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        have : 1 - δ / 2 ≤ t := le_trans (le_max_right _ _) ht.1
        linarith
      have hlt := hδ_ball hdist
      rw [Real.dist_eq] at hlt
      have hgt : c_pos ≤ dotProduct ![1, 0] (causalDuhamelState A b u_step_raw t) := by
        dsimp [c_pos] at hlt ⊢
        linarith [(abs_lt.mp hlt).1]
      exact pow_le_pow_left₀ hc_pos.le hgt 2
    have hpos_int : (0 : ℝ≥0∞) <
        ∫⁻ _ in Set.Icc a₀ 1, ENNReal.ofReal (c_pos ^ 2) := by
      rw [setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc_pos)).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha₀_lt)).ne'
    refine hpos_int.trans_le ?_
    calc (∫⁻ _ in Set.Icc a₀ 1, ENNReal.ofReal (c_pos ^ 2))
        ≤ ∫⁻ t in Set.Icc a₀ 1,
            ENNReal.ofReal ((dotProduct ![1, 0] (causalDuhamelState A b u_step_raw t)) ^ 2) := by
          refine setLIntegral_mono
            (((hcont_y.pow 2).measurable).ennreal_ofReal) fun t ht ↦
            ENNReal.ofReal_le_ofReal (hge_on t ht)
      _ ≤ sisoOutputEnergy A b ![1, 0] u_step := by
          rw [sisoOutputEnergy_def, l2EnergySq_def]
          exact lintegral_mono_set (fun t ht ↦ ha₀_nn.trans ht.1)
  · have hset : Set.Ici (0 : ℝ) = Set.Icc 0 1 ∪ Set.Ioi 1 :=
      (Set.Icc_union_Ioi_eq_Ici zero_le_one).symm
    have hdisj : Disjoint (Set.Icc (0 : ℝ) 1) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
    rw [sisoOutputEnergy_def, l2EnergySq_def, hset, lintegral_union measurableSet_Ioi hdisj]
    have hcont_y : Continuous fun t ↦ dotProduct ![1, 0] (causalDuhamelState A b u_step_raw t) :=
      Continuous.dotProduct continuous_const (hu_step.continuous_causalDuhamelState A b)
    have hIcc_lt : (∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal ((dotProduct ![1, 0] (causalDuhamelState A b u_step_raw t)) ^ 2)) < ⊤ := by
      have hint_sq : IntegrableOn
          (fun t : ℝ ↦ (dotProduct ![1, 0] (causalDuhamelState A b u_step_raw t)) ^ 2)
          (Set.Ioc 0 1) volume := (hcont_y.pow 2).integrableOn_Ioc
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← ofReal_integral_eq_lintegral_ofReal hint_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    have hIoi_lt : (∫⁻ t in Set.Ioi (1 : ℝ),
        ENNReal.ofReal ((dotProduct ![1, 0] (causalDuhamelState A b u_step_raw t)) ^ 2)) < ⊤ := by
      set x₁_val := causalDuhamelState A b u_step_raw 1
      refine lt_of_le_of_lt
        (lintegral_Ioi_sq_le_of_exp_decay ![1, 0] (C := K * ‖x₁_val‖) hα fun t ht ↦ ?_)
        ENNReal.ofReal_lt_top
      have hafter : causalDuhamelState A b u_step_raw t =
          NormedSpace.exp ((t - 1) • A) *ᵥ x₁_val := by
        rw [hu_step.causalDuhamelState_eq_exp_mulVec_add A b zero_le_one (le_of_lt ht)]
        have hz : ∫ s in (1 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u_step_raw s • b) = 0 := by
          rw [intervalIntegral.integral_of_le (le_of_lt ht)]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          have hnot : s ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦ not_lt_of_ge hm.2 hs.1
          simp [u_step_raw, hnot]
        rw [hz, add_zero]
      rw [hafter]
      exact hdecA x₁_val (t - 1) (sub_nonneg.mpr (le_of_lt ht))
    exact ENNReal.add_lt_top.mpr ⟨hIcc_lt, hIoi_lt⟩

/-- Positive and sharpness witnesses on `Fin 2` for `sisoOutputToOutputGain`:
for the diagonal Hurwitz state matrix $A = \mathrm{diag}(-1, -2)$ and input $b = [1, 1]^\top$,
identical readouts satisfy `sisoOutputToOutputGain A b ![1, 0] ![1, 0] = 1`, whereas the
non-minimum-phase readout $c_{\mathrm{rhp}} = [2, -3]^\top$ has an open-RHP zero at $\mu = 1$
($v = [1/2, 1/3]^\top$) and satisfies `sisoOutputToOutputGain A b ![1, 0] ![2, -3] = ⊤`. -/
theorem fin2_causalDuhamel_and_blowup_witnesses :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let b : Fin 2 → ℝ := ![1, 1]
    sisoOutputToOutputGain A b ![1, 0] ![1, 0] = 1 ∧
      sisoOutputToOutputGain A b ![1, 0] ![2, -3] = ⊤ := by
  intro A b
  have hhurw : Matrix.IsHurwitzStable A := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv heig
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      have h1 := congrFun heig 1
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ Fin.zero_ne_one.symm, map_zero,
        zero_mul, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero, map_neg, map_ofNat,
        Pi.smul_apply, smul_eq_mul] at h1
      have hz : z = -2 := mul_right_cancel₀ hv1 (by linear_combination -h1)
      rw [hz]; norm_num
    · have h0 := congrFun heig 0
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ Fin.zero_ne_one, map_zero,
        zero_mul, add_zero, Matrix.cons_val_zero, map_neg, map_one,
        Pi.smul_apply, smul_eq_mul] at h0
      have hz : z = -1 := mul_right_cancel₀ hv0 (by linear_combination -h0)
      rw [hz]; norm_num
  obtain ⟨K, α, hK, hα, hdecA⟩ := hhurw.exists_exp_mulVec_decay
  have hself : sisoOutputToOutputGain A b ![1, 0] ![1, 0] = 1 :=
    fin2_diag_self_sisoOutputToOutputGain_eq_one hα hdecA
  have hblowup : sisoOutputToOutputGain A b ![1, 0] ![2, -3] = ⊤ := by
    let v : Fin 2 → ℂ := ![1 / 2, 1 / 3]
    have hzero_eq : ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map Complex.ofReal) *ᵥ v =
        (1 : ℂ) • (Complex.ofReal ∘ b) := by
      ext i; fin_cases i <;>
        simp [A, b, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
    have hc₂ : dotProduct (Complex.ofReal ∘ ![2, -3]) v = 0 := by
      simp [v, dotProduct, Fin.sum_univ_two]
    have hc₁ : dotProduct (Complex.ofReal ∘ ![1, 0]) v ≠ 0 := by
      simp [v, dotProduct, Fin.sum_univ_two]
    have hc₁_re : (1 : ℂ).im = 0 → (dotProduct (Complex.ofReal ∘ ![1, 0]) v).re ≠ 0 := by
      simp [v, dotProduct, Fin.sum_univ_two]
    exact sisoOutputToOutputGain_eq_top_of_openRHP_zero (μ := 1) (g := 1) (by simp)
      hzero_eq hc₂ hc₁ hc₁_re ⟨K * ‖fun i ↦ (v i).re‖, α, by positivity, hα,
        fun t ht ↦ hdecA _ t ht⟩
  exact ⟨hself, hblowup⟩

end Witnesses

end Dynamics
