/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DifferenceEquation.FractionalDifference.CausalWiener

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Discrete Exponential Dichotomy, Poincaré–Perron Persistence, and Volterra Resolvent Stability

This module establishes the Banach-space dichotomy perturbation theory and causal `ℓ¹` convolution
resolvent stability theory for difference equations on `ℕ`, proved completely under standard Lean
axioms:

1. **Discrete exponential dichotomy and `ℓ^∞`/`c_0` persistence (Poincaré-type growth)**:
   `PaperLib.Analysis.DifferenceCalculus.DiscreteExpDichotomy`, the discrete Green operator
   `PaperLib.Analysis.DifferenceCalculus.DiscreteExpDichotomy.greenOp`, persistence and uniqueness
   of bounded and exponentially decaying solutions under small `ℓ^∞` perturbations via Banach
   contraction
   (`PaperLib.Analysis.DifferenceCalculus.discreteDichotomy_lInf_perturbation_expDecay`), and
   tail exponential decay under `c_0` perturbations
   (`PaperLib.Analysis.DifferenceCalculus.poincarePerron_c0_perturbation_expDecay`).
2. **Discrete Volterra convolution equations and Paley–Wiener `ℓ¹`-resolvent stability**:
   built directly on the canonical causal Banach algebra
   `PaperLib.DiscreteConvolution.CausalLpOneAlgebra`
   (`PaperLib.Analysis.DifferenceEquation.FractionalDifference.CausalWiener`), establishing
   exact resolvent variation of constants
   (`PaperLib.Analysis.DifferenceCalculus.volterra_variationOfConstants`), solution producers
   (`PaperLib.Analysis.DifferenceCalculus.isVolterraDiffSol_volterraResolvent` and
   `PaperLib.Analysis.DifferenceCalculus.isVolterraDiffSol_variationOfConstants`), the full
   bidirectional resolvent stability theorem
   `PaperLib.Analysis.DifferenceCalculus.volterraDifference_l1_resolvent_stability`, `ℓ¹`/BIBO
   bounds, and private non-vacuity and sharpness witnesses.
-/

public section

open scoped BigOperators Topology BoundedContinuousFunction
open Filter Finset

namespace PaperLib.Analysis.DifferenceCalculus

/-! ### Discrete exponential dichotomy and `ℓ^∞` / `c_0` persistence (Poincaré-type growth) -/

section ExponentialDichotomy

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private def opTransitionAux (A : ℕ → E →L[𝕜] E) (m : ℕ) : ℕ → E →L[𝕜] E
  | 0 => ContinuousLinearMap.id 𝕜 E
  | d + 1 => (A (m + d)).comp (opTransitionAux A m d)

/-- Operator state-transition cocycle `Φ(n, m) = A(n - 1) ∘ ⋯ ∘ A(m)` for `m ≤ n`. -/
def opTransition (A : ℕ → E →L[𝕜] E) (n m : ℕ) : E →L[𝕜] E := opTransitionAux A m (n - m)

@[simp]
theorem opTransition_self (A : ℕ → E →L[𝕜] E) (m : ℕ) :
    opTransition A m m = ContinuousLinearMap.id 𝕜 E := by simp [opTransition, opTransitionAux]

theorem opTransition_succ_left (A : ℕ → E →L[𝕜] E) {m n : ℕ} (hmn : m ≤ n) :
    opTransition A (n + 1) m = (A n).comp (opTransition A n m) := by
  unfold opTransition
  rw [show n + 1 - m = (n - m) + 1 by omega, opTransitionAux, show m + (n - m) = n by omega]

/-- A discrete exponential dichotomy on `ℕ` for `x(n + 1) = A(n) x(n)`. -/
structure DiscreteExpDichotomy (A : ℕ → E →L[𝕜] E) where
  /-- Dichotomy projections `P(n)` onto the stable subspace at time `n`. -/
  proj : ℕ → E →L[𝕜] E
  /-- Backward unstable propagators `U(m, n)` mapping time `n` back to time `m ≤ n`. -/
  unstableBack : ℕ → ℕ → E →L[𝕜] E
  /-- Uniform exponential-bound prefactor `K > 0`. -/
  const : ℝ
  /-- Forward stable exponential decay rate `α ∈ (0, 1)`. -/
  decayRate : ℝ
  /-- Backward unstable contraction rate `β ∈ (0, 1)`. -/
  growthInvRate : ℝ
  const_pos : 0 < const
  decayRate_mem : decayRate ∈ Set.Ioo (0 : ℝ) 1
  growthInvRate_mem : growthInvRate ∈ Set.Ioo (0 : ℝ) 1
  proj_idem : ∀ n, (proj n).comp (proj n) = proj n
  proj_invar : ∀ n, (A n).comp (proj n) = (proj (n + 1)).comp (A n)
  unstableBack_self : ∀ n, unstableBack n n = ContinuousLinearMap.id 𝕜 E - proj n
  unstableBack_step : ∀ ⦃m n⦄, m < n → (A m).comp (unstableBack m n) = unstableBack (m + 1) n
  proj_unstableBack : ∀ ⦃m n⦄, m ≤ n → (proj m).comp (unstableBack m n) = 0
  unstableBack_opTransition : ∀ ⦃m n⦄, m ≤ n →
    (unstableBack m n).comp (opTransition A n m) = ContinuousLinearMap.id 𝕜 E - proj m
  stable_bound : ∀ ⦃m n⦄, m ≤ n →
    ‖(opTransition A n m).comp (proj m)‖ ≤ const * decayRate ^ (n - m)
  unstable_bound : ∀ ⦃m n⦄, m ≤ n →
    ‖unstableBack m n‖ ≤ const * growthInvRate ^ (n - m)

private lemma opTransition_shift (A : ℕ → E →L[𝕜] E) (N : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    opTransition (fun k ↦ A (N + k)) n m = opTransition A (N + n) (N + m) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [opTransition_succ_left _ hk, ih, show N + (k + 1) = (N + k) + 1 by omega,
      opTransition_succ_left A (by omega)]

/-- Shifted exponential dichotomy for `k ↦ A (N + k)`. -/
def DiscreteExpDichotomy.shift {A : ℕ → E →L[𝕜] E} (D : DiscreteExpDichotomy A) (N : ℕ) :
    DiscreteExpDichotomy (fun k ↦ A (N + k)) where
  proj k := D.proj (N + k); unstableBack m n := D.unstableBack (N + m) (N + n)
  const := D.const; decayRate := D.decayRate; growthInvRate := D.growthInvRate
  const_pos := D.const_pos; decayRate_mem := D.decayRate_mem
  growthInvRate_mem := D.growthInvRate_mem; proj_idem k := D.proj_idem (N + k)
  proj_invar k := by simpa [Nat.add_assoc] using D.proj_invar (N + k)
  unstableBack_self k := D.unstableBack_self (N + k)
  unstableBack_step m n hmn := by
    simpa [Nat.add_assoc] using D.unstableBack_step (m := N + m) (n := N + n) (by omega)
  proj_unstableBack m n hmn := D.proj_unstableBack (by omega)
  unstableBack_opTransition m n hmn := by
    rw [opTransition_shift A N hmn]; exact D.unstableBack_opTransition (by omega)
  stable_bound m n hmn := by
    rw [opTransition_shift A N hmn]
    simpa [show N + n - (N + m) = n - m by omega] using
      D.stable_bound (m := N + m) (n := N + n) (by omega)
  unstable_bound m n hmn := by
    simpa [show N + n - (N + m) = n - m by omega] using
      D.unstable_bound (m := N + m) (n := N + n) (by omega)

/-- Weighted Green constant `K * (1 / (γ - α) + β / (1 - β * γ))` at weight `γ ∈ (α, 1]`. -/
noncomputable def DiscreteExpDichotomy.weightedGreenConst {A : ℕ → E →L[𝕜] E}
    (D : DiscreteExpDichotomy A) (γ : ℝ) : ℝ :=
  D.const * ((γ - D.decayRate)⁻¹ + D.growthInvRate * (1 - D.growthInvRate * γ)⁻¹)

private lemma growthInvRate_mul_lt_one {A : ℕ → E →L[𝕜] E} (D : DiscreteExpDichotomy A)
    {γ : ℝ} (hγ1 : γ ≤ 1) : D.growthInvRate * γ < 1 := by
  nlinarith [D.growthInvRate_mem.1, D.growthInvRate_mem.2]

theorem DiscreteExpDichotomy.weightedGreenConst_pos {A : ℕ → E →L[𝕜] E}
    (D : DiscreteExpDichotomy A) {γ : ℝ} (hγ_lo : D.decayRate < γ) (hγ_hi : γ ≤ 1) :
    0 < D.weightedGreenConst γ := by
  have h1 : 0 < γ - D.decayRate := sub_pos.mpr hγ_lo
  have h2 : 0 < 1 - D.growthInvRate * γ := sub_pos.mpr (growthInvRate_mul_lt_one D hγ_hi)
  exact mul_pos D.const_pos
    (add_pos (inv_pos.mpr h1) (mul_pos D.growthInvRate_mem.1 (inv_pos.mpr h2)))

private lemma norm_unstable_tail_le {A : ℕ → E →L[𝕜] E} (D : DiscreteExpDichotomy A) {γ : ℝ}
    {g : ℕ → E} {M : ℝ} (hg : ∀ k, ‖g k‖ ≤ M * γ ^ k) (n j : ℕ) :
    ‖D.unstableBack n (n + 1 + j) (g (n + j))‖ ≤
      (D.const * D.growthInvRate * M * γ ^ n) * (D.growthInvRate * γ) ^ j :=
  ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (D.unstable_bound (by omega)) (hg (n + j)) (norm_nonneg _)
      (mul_nonneg D.const_pos.le (pow_nonneg D.growthInvRate_mem.1.le _)))).trans_eq <| by
    rw [show n + 1 + j - n = j + 1 by omega, pow_succ', pow_add, mul_pow]; ring

private lemma summable_norm_unstable_tail {A : ℕ → E →L[𝕜] E}
    (D : DiscreteExpDichotomy A) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {g : ℕ → E} {M : ℝ} (hg : ∀ k, ‖g k‖ ≤ M * γ ^ k) (n : ℕ) :
    Summable fun j : ℕ ↦ ‖D.unstableBack n (n + 1 + j) (g (n + j))‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_unstable_tail_le D hg n)
    ((summable_geometric_of_lt_one (mul_nonneg D.growthInvRate_mem.1.le hγ0.le)
      (growthInvRate_mul_lt_one D hγ1)).mul_left _)

/-- Discrete Green's operator `Γ f` associated with an exponential dichotomy `D`. -/
noncomputable def DiscreteExpDichotomy.greenOp {A : ℕ → E →L[𝕜] E}
    (D : DiscreteExpDichotomy A) (f : ℕ → E) (n : ℕ) : E :=
  (∑ k ∈ range n, opTransition A n (k + 1) (D.proj (k + 1) (f k))) -
    ∑' j : ℕ, D.unstableBack n (n + 1 + j) (f (n + j))

/-- Weighted norm bound on `D.greenOp`: `‖(Γ f)(n)‖ ≤ weightedGreenConst γ * M * γ^n`. -/
theorem DiscreteExpDichotomy.norm_greenOp_le {A : ℕ → E →L[𝕜] E}
    (D : DiscreteExpDichotomy A) {γ M : ℝ} (hγ_lo : D.decayRate < γ) (hγ_hi : γ ≤ 1)
    (hM : 0 ≤ M) {f : ℕ → E} (hf : ∀ k, ‖f k‖ ≤ M * γ ^ k) (n : ℕ) :
    ‖D.greenOp f n‖ ≤ D.weightedGreenConst γ * M * γ ^ n := by
  have hγ0 : 0 < γ := D.decayRate_mem.1.trans hγ_lo
  have hα_div : D.decayRate / γ < 1 := (div_lt_one hγ0).mpr hγ_lo
  have hα_nn : 0 ≤ D.decayRate / γ := div_nonneg D.decayRate_mem.1.le hγ0.le
  have hβγ : D.growthInvRate * γ < 1 := growthInvRate_mul_lt_one D hγ_hi
  have hS1 : ‖∑ k ∈ range n, opTransition A n (k + 1) (D.proj (k + 1) (f k))‖ ≤
      D.const * (γ - D.decayRate)⁻¹ * M * γ ^ n := by
    calc
      ‖∑ k ∈ range n, opTransition A n (k + 1) (D.proj (k + 1) (f k))‖
          ≤ ∑ k ∈ range n, D.const * D.decayRate ^ (n - (k + 1)) * (M * γ ^ k) :=
            (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦
              (ContinuousLinearMap.le_opNorm
                ((opTransition A n (k + 1)).comp (D.proj (k + 1))) _).trans
                (mul_le_mul (D.stable_bound (Nat.succ_le_of_lt (mem_range.mp hk))) (hf k)
                  (norm_nonneg _)
                  (mul_nonneg D.const_pos.le (pow_nonneg D.decayRate_mem.1.le _))))
      _ = D.const * M * γ ^ n * γ⁻¹ * ∑ k ∈ range n, (D.decayRate / γ) ^ (n - 1 - k) := by
            rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
            have hkn : k < n := mem_range.mp hk
            have hexp : γ ^ n = γ ^ (n - 1 - k) * γ ^ k * γ := by
              conv_lhs => rw [show n = (n - 1 - k) + k + 1 by omega, pow_add, pow_add, pow_one]
            rw [show n - (k + 1) = n - 1 - k by omega, div_pow, hexp]
            have hγpne : γ ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ hγ0.ne'
            field_simp [hγ0.ne', hγpne]
      _ ≤ D.const * M * γ ^ n * γ⁻¹ * (1 - D.decayRate / γ)⁻¹ := by
            have hgeom :
                ∑ k ∈ range n, (D.decayRate / γ) ^ (n - 1 - k) ≤ (1 - D.decayRate / γ)⁻¹ := by
              rw [show ∑ k ∈ range n, (D.decayRate / γ) ^ (n - 1 - k) =
                    ∑ j ∈ range n, (D.decayRate / γ) ^ j by
                simpa using Finset.sum_range_reflect (fun j ↦ (D.decayRate / γ) ^ j) n]
              exact ((summable_geometric_of_lt_one hα_nn hα_div).sum_le_tsum (range n)
                fun j _ ↦ pow_nonneg hα_nn j).trans_eq (tsum_geometric_of_lt_one hα_nn hα_div)
            exact mul_le_mul_of_nonneg_left hgeom (mul_nonneg (mul_nonneg
              (mul_nonneg D.const_pos.le hM) (pow_nonneg hγ0.le n)) (inv_nonneg.mpr hγ0.le))
      _ = D.const * (γ - D.decayRate)⁻¹ * M * γ ^ n := by
            rw [show 1 - D.decayRate / γ = (γ - D.decayRate) / γ by field_simp [hγ0.ne'], inv_div]
            have hne1 : γ - D.decayRate ≠ 0 := by linarith
            field_simp [hγ0.ne', hne1]
  have hS2 : ‖∑' j : ℕ, D.unstableBack n (n + 1 + j) (f (n + j))‖ ≤
      D.const * D.growthInvRate * (1 - D.growthInvRate * γ)⁻¹ * M * γ ^ n := by
    have hsum_norm := summable_norm_unstable_tail D hγ0 hγ_hi hf n
    have hgeom : Summable fun j : ℕ ↦
        (D.const * D.growthInvRate * M * γ ^ n) * (D.growthInvRate * γ) ^ j :=
      (summable_geometric_of_lt_one (mul_nonneg D.growthInvRate_mem.1.le hγ0.le) hβγ).mul_left _
    refine (norm_tsum_le_tsum_norm hsum_norm).trans <|
      (hsum_norm.tsum_le_tsum (norm_unstable_tail_le D hf n) hgeom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg D.growthInvRate_mem.1.le hγ0.le) hβγ]
    ring
  exact (norm_sub_le _ _).trans <| (add_le_add hS1 hS2).trans_eq <| by
    unfold DiscreteExpDichotomy.weightedGreenConst; ring

/-- Algebraic step identity: `(Γ f)(n + 1) = A(n) ((Γ f)(n)) + f(n)`. -/
theorem DiscreteExpDichotomy.greenOp_step [CompleteSpace E] {A : ℕ → E →L[𝕜] E}
    (D : DiscreteExpDichotomy A) {γ M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {f : ℕ → E} (hf : ∀ k, ‖f k‖ ≤ M * γ ^ k) (n : ℕ) :
    D.greenOp f (n + 1) = A n (D.greenOp f n) + f n := by
  have hsum_n := (summable_norm_unstable_tail D hγ0 hγ1 hf n).of_norm
  have hS1 : ∑ k ∈ range (n + 1), opTransition A (n + 1) (k + 1) (D.proj (k + 1) (f k)) =
      A n (∑ k ∈ range n, opTransition A n (k + 1) (D.proj (k + 1) (f k))) +
        D.proj (n + 1) (f n) := by
    rw [sum_range_succ, opTransition_self, ContinuousLinearMap.id_apply, map_sum]
    congr 1; exact sum_congr rfl fun k hk ↦ by
      rw [opTransition_succ_left A (Nat.succ_le_of_lt (mem_range.mp hk)),
        ContinuousLinearMap.comp_apply]
  have hS2 : A n (∑' j : ℕ, D.unstableBack n (n + 1 + j) (f (n + j))) =
      (f n - D.proj (n + 1) (f n)) +
        ∑' j : ℕ, D.unstableBack (n + 1) (n + 1 + 1 + j) (f (n + 1 + j)) := by
    rw [hsum_n.tsum_eq_zero_add, map_add]
    have h0 : A n (D.unstableBack n (n + 1 + 0) (f (n + 0))) = f n - D.proj (n + 1) (f n) := by
      have hstep := ContinuousLinearMap.ext_iff.mp
        (D.unstableBack_step (m := n) (n := n + 1) (Nat.lt_succ_self n)) (f n)
      simp only [Nat.add_zero, ContinuousLinearMap.comp_apply] at hstep ⊢
      rw [hstep, D.unstableBack_self (n + 1), sub_apply, ContinuousLinearMap.id_apply]
    have htail : A n (∑' j : ℕ, D.unstableBack n (n + 1 + (j + 1)) (f (n + (j + 1)))) =
        ∑' j : ℕ, D.unstableBack (n + 1) (n + 1 + 1 + j) (f (n + 1 + j)) := by
      have hshift : Summable fun j : ℕ ↦ D.unstableBack n (n + 1 + (j + 1)) (f (n + (j + 1))) :=
        hsum_n.comp_injective Nat.succ_injective
      rw [(A n).map_tsum hshift]
      refine tsum_congr fun j ↦ ?_
      rw [show n + 1 + (j + 1) = n + 1 + 1 + j by omega, show n + (j + 1) = n + 1 + j by omega]
      exact ContinuousLinearMap.ext_iff.mp
        (D.unstableBack_step (m := n) (n := n + 1 + 1 + j) (by omega)) (f (n + 1 + j))
    rw [h0, htail]
  unfold DiscreteExpDichotomy.greenOp; rw [map_sub, hS1, hS2]; abel

/-- `D.proj 0 (D.greenOp f 0) = 0` for every `O(γ^n)` forcing `f`. -/
theorem DiscreteExpDichotomy.proj_zero_greenOp [CompleteSpace E] {A : ℕ → E →L[𝕜] E}
    (D : DiscreteExpDichotomy A) {γ M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {f : ℕ → E} (hf : ∀ k, ‖f k‖ ≤ M * γ ^ k) : D.proj 0 (D.greenOp f 0) = 0 := by
  unfold DiscreteExpDichotomy.greenOp; simp only [range_zero, sum_empty, zero_sub, map_neg]
  rw [(D.proj 0).map_tsum (summable_norm_unstable_tail D hγ0 hγ1 hf 0).of_norm]
  have hterm : ∀ j : ℕ, D.proj 0 (D.unstableBack 0 (0 + 1 + j) (f (0 + j))) = 0 := fun j ↦
    ContinuousLinearMap.ext_iff.mp (D.proj_unstableBack (by omega)) (f (0 + j))
  simp_rw [hterm]; simp

/-- Linearity of `D.greenOp` on differences of `O(γ^n)` sequences. -/
theorem DiscreteExpDichotomy.greenOp_sub [CompleteSpace E] {A : ℕ → E →L[𝕜] E}
    (D : DiscreteExpDichotomy A) {γ M₁ M₂ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {f₁ f₂ : ℕ → E} (hf₁ : ∀ k, ‖f₁ k‖ ≤ M₁ * γ ^ k) (hf₂ : ∀ k, ‖f₂ k‖ ≤ M₂ * γ ^ k) (n : ℕ) :
    D.greenOp (fun k ↦ f₁ k - f₂ k) n = D.greenOp f₁ n - D.greenOp f₂ n := by
  have hs1 := (summable_norm_unstable_tail D hγ0 hγ1 hf₁ n).of_norm
  have hs2 := (summable_norm_unstable_tail D hγ0 hγ1 hf₂ n).of_norm
  unfold DiscreteExpDichotomy.greenOp
  have h1 : ∑ k ∈ range n, opTransition A n (k + 1) (D.proj (k + 1) (f₁ k - f₂ k)) =
      (∑ k ∈ range n, opTransition A n (k + 1) (D.proj (k + 1) (f₁ k))) -
        ∑ k ∈ range n, opTransition A n (k + 1) (D.proj (k + 1) (f₂ k)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ ↦ by rw [map_sub, map_sub]
  have h2 : (∑' j : ℕ, D.unstableBack n (n + 1 + j) (f₁ (n + j) - f₂ (n + j))) =
      (∑' j : ℕ, D.unstableBack n (n + 1 + j) (f₁ (n + j))) -
        ∑' j : ℕ, D.unstableBack n (n + 1 + j) (f₂ (n + j)) := by
    simp_rw [map_sub]; exact hs1.tsum_sub hs2
  rw [h1, h2]; abel

/-- Every bounded solution of `x(n + 1) = A(n) x(n) + f(n)` satisfies
`x(n) = Φ(n, 0) P(0) x(0) + (Γ f)(n)`. -/
theorem DiscreteExpDichotomy.eq_hom_add_greenOp_of_bounded [CompleteSpace E]
    {A : ℕ → E →L[𝕜] E} (D : DiscreteExpDichotomy A)
    {f x : ℕ → E} {Mf Mx : ℝ} (hf : ∀ k, ‖f k‖ ≤ Mf) (hx_bdd : ∀ k, ‖x k‖ ≤ Mx)
    (hx : ∀ n, x (n + 1) = A n (x n) + f n) (n : ℕ) :
    x n = opTransition A n 0 (D.proj 0 (x 0)) + D.greenOp f n := by
  have hMf : 0 ≤ Mf := (norm_nonneg (f 0)).trans (hf 0)
  let y : ℕ → E := fun m ↦ opTransition A m 0 (D.proj 0 (x 0)) + D.greenOp f m
  let z : ℕ → E := fun m ↦ x m - y m
  have hz_step : ∀ m, z (m + 1) = A m (z m) := fun m ↦ by
    have hg := D.greenOp_step (γ := 1) zero_lt_one le_rfl (fun k ↦ by simpa using hf k) m
    dsimp only [z, y]; rw [hx m, opTransition_succ_left A (Nat.zero_le m),
      ContinuousLinearMap.comp_apply, hg, map_sub, map_add]; abel
  have hz_proj : ∀ m, D.proj m (z m) = 0 := fun m ↦ by
    induction m with
    | zero =>
      dsimp only [z, y]; rw [opTransition_self, ContinuousLinearMap.id_apply, map_sub, map_add,
        D.proj_zero_greenOp (γ := 1) zero_lt_one le_rfl (fun k ↦ by simpa using hf k), add_zero]
      have hidem := ContinuousLinearMap.ext_iff.mp (D.proj_idem 0) (x 0)
      simp only [ContinuousLinearMap.comp_apply] at hidem; rw [hidem, sub_self]
    | succ m ih =>
      rw [hz_step m]; have hinv := ContinuousLinearMap.ext_iff.mp (D.proj_invar m) (z m)
      simp only [ContinuousLinearMap.comp_apply] at hinv; rw [← hinv, ih, map_zero]
  have hz_trans : ∀ ⦃m N⦄, m ≤ N → z N = opTransition A N m (z m) := fun m N hle ↦ by
    induction N, hle using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [hz_step k, ih, opTransition_succ_left A hk, ContinuousLinearMap.comp_apply]
  let Mz : ℝ := Mx + D.const * ‖x 0‖ + D.weightedGreenConst 1 * Mf
  have hMz : ∀ m, ‖z m‖ ≤ Mz := fun m ↦ by
    have h1 : ‖opTransition A m 0 (D.proj 0 (x 0))‖ ≤ D.const * ‖x 0‖ :=
      (ContinuousLinearMap.le_opNorm ((opTransition A m 0).comp (D.proj 0)) _).trans <|
        (mul_le_mul_of_nonneg_right (D.stable_bound (Nat.zero_le m)) (norm_nonneg _)).trans <| by
          have hpow := pow_le_one₀ D.decayRate_mem.1.le D.decayRate_mem.2.le (n := m - 0)
          simpa using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow D.const_pos.le) (norm_nonneg (x 0))
    have h2 : ‖D.greenOp f m‖ ≤ D.weightedGreenConst 1 * Mf := by
      simpa using D.norm_greenOp_le (γ := 1) D.decayRate_mem.2 le_rfl hMf
        (fun k ↦ by simpa using hf k) m
    have hz_le := (norm_sub_le (x m) (y m)).trans
      (add_le_add (hx_bdd m) ((norm_add_le _ _).trans (add_le_add h1 h2)))
    dsimp only [Mz]; linarith
  have hle_tail : ∀ d : ℕ, ‖z n‖ ≤ D.const * Mz * D.growthInvRate ^ d := fun d ↦ by
    have hback := ContinuousLinearMap.ext_iff.mp
      (D.unstableBack_opTransition (m := n) (n := n + d) (by omega)) (z n)
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, hz_proj n, sub_zero] at hback
    rw [← hz_trans (by omega)] at hback; rw [← hback]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (D.unstable_bound (by omega))
      (hMz (n + d)) (norm_nonneg _)
      (mul_nonneg D.const_pos.le (pow_nonneg D.growthInvRate_mem.1.le _)))).trans_eq
      (by rw [show n + d - n = d by omega]; ring)
  exact sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
    (ge_of_tendsto (by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one D.growthInvRate_mem.1.le
        D.growthInvRate_mem.2).const_mul (D.const * Mz)) (Eventually.of_forall hle_tail))
    (norm_nonneg _)

/-- **Persistence of bounded and exponentially decaying solutions under small `ℓ^∞`
perturbations**: for `γ ∈ (α, 1]` and `‖B k‖ ≤ δ` with `δ * weightedGreenConst γ < 1` and
`δ * weightedGreenConst 1 < 1`, every `ξ : E` yields a unique bounded solution `x` of
`x(n + 1) = (A n + B n) (x n)` with `D.proj 0 (x 0) = D.proj 0 ξ`, decaying at rate `γ`. -/
theorem discreteDichotomy_lInf_perturbation_expDecay [CompleteSpace E]
    {A B : ℕ → E →L[𝕜] E} (D : DiscreteExpDichotomy A)
    {γ δ : ℝ} (hγ_lo : D.decayRate < γ) (hγ_hi : γ ≤ 1) (hB : ∀ k, ‖B k‖ ≤ δ)
    (hcontr_γ : δ * D.weightedGreenConst γ < 1) (hcontr_1 : δ * D.weightedGreenConst 1 < 1)
    (ξ : E) :
    ∃ x : ℕ → E, (∃ M : ℝ, ∀ k, ‖x k‖ ≤ M) ∧ (∀ n, x (n + 1) = (A n + B n) (x n)) ∧
      D.proj 0 (x 0) = D.proj 0 ξ ∧
      (∀ n, ‖x n‖ ≤ (D.const / (1 - δ * D.weightedGreenConst γ)) * ‖ξ‖ * γ ^ n) ∧
      ∀ y : ℕ → E, (∃ M : ℝ, ∀ k, ‖y k‖ ≤ M) →
        (∀ n, y (n + 1) = (A n + B n) (y n)) → D.proj 0 (y 0) = D.proj 0 ξ → y = x := by
  have hδ0 : 0 ≤ δ := (norm_nonneg (B 0)).trans (hB 0)
  have hγ0 : 0 < γ := D.decayRate_mem.1.trans hγ_lo
  have hL_nn : 0 ≤ δ * D.weightedGreenConst γ :=
    mul_nonneg hδ0 (D.weightedGreenConst_pos hγ_lo hγ_hi).le
  let K_nn : NNReal := ⟨δ * D.weightedGreenConst γ, hL_nn⟩
  let sc : ℝ → 𝕜 := algebraMap ℝ 𝕜
  have hsc_norm : ∀ r : ℝ, 0 ≤ r → ‖sc r‖ = r := fun r hr ↦ by simp [sc, abs_of_nonneg hr]
  let Tfun : (ℕ →ᵇ E) → ℕ → E := fun w n ↦
    sc (γ ^ n)⁻¹ • (opTransition A n 0 (D.proj 0 ξ) +
      D.greenOp (fun k ↦ B k (sc (γ ^ k) • w k)) n)
  have hfb : ∀ (w : ℕ →ᵇ E) (k : ℕ), ‖B k (sc (γ ^ k) • w k)‖ ≤ (δ * ‖w‖) * γ ^ k := fun w k ↦ by
    have h1 := ContinuousLinearMap.le_opNorm (B k) (sc (γ ^ k) • w k)
    rw [norm_smul, hsc_norm _ (pow_nonneg hγ0.le k)] at h1
    exact h1.trans <| (mul_le_mul (hB k) (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm k)
      (pow_nonneg hγ0.le k)) (mul_nonneg (pow_nonneg hγ0.le k) (norm_nonneg _)) hδ0).trans_eq
      (by ring)
  have hT_le : ∀ (w : ℕ →ᵇ E) (n : ℕ),
      ‖Tfun w n‖ ≤ D.const * ‖ξ‖ + D.weightedGreenConst γ * (δ * ‖w‖) := fun w n ↦ by
    have hpow_pos : 0 < γ ^ n := pow_pos hγ0 n
    have h1 : ‖opTransition A n 0 (D.proj 0 ξ)‖ ≤ D.const * ‖ξ‖ * γ ^ n := by
      have h0 : ‖opTransition A n 0 (D.proj 0 ξ)‖ ≤ D.const * D.decayRate ^ n * ‖ξ‖ :=
        (ContinuousLinearMap.le_opNorm ((opTransition A n 0).comp (D.proj 0)) ξ).trans
          (mul_le_mul_of_nonneg_right (by simpa using D.stable_bound (Nat.zero_le n))
            (norm_nonneg _))
      exact h0.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ D.decayRate_mem.1.le hγ_lo.le n) D.const_pos.le)
        (norm_nonneg ξ)).trans_eq (by ring)
    have h2 := D.norm_greenOp_le hγ_lo hγ_hi (mul_nonneg hδ0 (norm_nonneg w)) (hfb w) n
    dsimp only [Tfun]; rw [norm_smul, hsc_norm _ (inv_nonneg.mpr hpow_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
      (inv_nonneg.mpr hpow_pos.le)).trans_eq (by field_simp [hpow_pos.ne'])
  let T : (ℕ →ᵇ E) → (ℕ →ᵇ E) := fun w ↦
    BoundedContinuousFunction.mkOfBound ⟨Tfun w, continuous_of_discreteTopology⟩
      (2 * (D.const * ‖ξ‖ + D.weightedGreenConst γ * (δ * ‖w‖))) fun m k ↦ by
        rw [dist_eq_norm]
        exact (norm_sub_le (Tfun w m) (Tfun w k)).trans (by linarith [hT_le w m, hT_le w k])
  have hT_contr : ContractingWith K_nn T := by
    refine ⟨by exact_mod_cast hcontr_γ, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hL_nn (norm_nonneg _))).mpr fun n ↦ ?_
    have hpow_pos : 0 < γ ^ n := pow_pos hγ0 n
    have hdiff_eq : (T w₁ - T w₂) n =
        sc (γ ^ n)⁻¹ • D.greenOp (fun k ↦ B k (sc (γ ^ k) • (w₁ - w₂) k)) n := by
      change Tfun w₁ n - Tfun w₂ n = _; dsimp only [Tfun]; rw [← smul_sub]; congr 1
      rw [add_sub_add_left_eq_sub, ← D.greenOp_sub hγ0 hγ_hi (hfb w₁) (hfb w₂) n]
      congr 1; ext k; simp [map_sub, smul_sub]
    rw [hdiff_eq, norm_smul, hsc_norm _ (inv_nonneg.mpr hpow_pos.le)]
    have hgb := D.norm_greenOp_le hγ_lo hγ_hi (mul_nonneg hδ0 (norm_nonneg (w₁ - w₂)))
      (hfb (w₁ - w₂)) n
    exact (mul_le_mul_of_nonneg_left hgb (inv_nonneg.mpr hpow_pos.le)).trans_eq
      (by change _ = (δ * D.weightedGreenConst γ) * ‖w₁ - w₂‖; field_simp [hpow_pos.ne'])
  let wstar : ℕ →ᵇ E := hT_contr.fixedPoint T
  have hwstar_fix : T wstar = wstar := hT_contr.fixedPoint_isFixedPt
  let xstar : ℕ → E := fun n ↦ sc (γ ^ n) • wstar n
  have hxstar_eq : ∀ n, xstar n = opTransition A n 0 (D.proj 0 ξ) +
      D.greenOp (fun k ↦ B k (xstar k)) n := fun n ↦ by
    have hfn : Tfun wstar n = wstar n := congrArg (fun g : ℕ →ᵇ E ↦ g n) hwstar_fix
    dsimp only [xstar, Tfun] at hfn ⊢
    rw [← hfn, smul_smul, ← map_mul, mul_inv_cancel₀ (pow_pos hγ0 n).ne', map_one, one_smul]
  have hwstar_norm_le : ‖wstar‖ ≤ D.const / (1 - δ * D.weightedGreenConst γ) * ‖ξ‖ := by
    have h1 : ‖wstar‖ ≤ D.const * ‖ξ‖ + δ * D.weightedGreenConst γ * ‖wstar‖ := by
      nth_rw 1 [← hwstar_fix]
      refine (BoundedContinuousFunction.norm_le (add_nonneg (mul_nonneg D.const_pos.le
        (norm_nonneg ξ)) (mul_nonneg hL_nn (norm_nonneg wstar)))).mpr fun n ↦ ?_
      change ‖Tfun wstar n‖ ≤ _; linarith [hT_le wstar n]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - δ * D.weightedGreenConst γ)]
    linarith
  have hxstar_decay : ∀ n, ‖xstar n‖ ≤ (D.const / (1 - δ * D.weightedGreenConst γ)) * ‖ξ‖ * γ ^ n :=
    fun n ↦ by
      dsimp only [xstar]; rw [norm_smul, hsc_norm _ (pow_nonneg hγ0.le n)]
      exact (mul_le_mul_of_nonneg_left ((wstar.norm_coe_le_norm n).trans hwstar_norm_le)
        (pow_nonneg hγ0.le n)).trans_eq (by ring)
  have hxstar_bdd : ∃ M : ℝ, ∀ k, ‖xstar k‖ ≤ M :=
    ⟨D.const / (1 - δ * D.weightedGreenConst γ) * ‖ξ‖, fun k ↦
      (hxstar_decay k).trans <| by
        simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hγ0.le hγ_hi)
          (mul_nonneg (div_nonneg D.const_pos.le (by linarith)) (norm_nonneg ξ))⟩
  have hxstar_sol : ∀ n, xstar (n + 1) = (A n + B n) (xstar n) := fun n ↦ by
    have hfb_x : ∀ k, ‖B k (xstar k)‖ ≤ (δ * ‖wstar‖) * γ ^ k := hfb wstar
    rw [hxstar_eq (n + 1), opTransition_succ_left A (Nat.zero_le n), ContinuousLinearMap.comp_apply,
      D.greenOp_step hγ0 hγ_hi hfb_x n, add_apply]
    have hA := congrArg (A n) (hxstar_eq n); rw [map_add] at hA; rw [hA]; abel
  have hxstar_proj : D.proj 0 (xstar 0) = D.proj 0 ξ := by
    rw [hxstar_eq 0, opTransition_self, ContinuousLinearMap.id_apply, map_add,
      D.proj_zero_greenOp hγ0 hγ_hi (hfb wstar), add_zero]
    exact ContinuousLinearMap.ext_iff.mp (D.proj_idem 0) ξ
  refine ⟨xstar, hxstar_bdd, hxstar_sol, hxstar_proj, hxstar_decay, ?_⟩
  rintro y ⟨My, hMy⟩ hy_sol hy_proj; obtain ⟨Mx, hMx⟩ := hxstar_bdd
  let M : ℝ := max 0 (My + Mx)
  have hM : ∀ k, ‖y k - xstar k‖ ≤ M := fun k ↦
    (norm_sub_le _ _).trans ((add_le_add (hMy k) (hMx k)).trans (le_max_right _ _))
  have hdiff_eq : ∀ n, y n - xstar n = D.greenOp (fun k ↦ B k (y k - xstar k)) n := fun n ↦ by
    have hstep : ∀ m, (y (m + 1) - xstar (m + 1)) = A m (y m - xstar m) + B m (y m - xstar m) :=
      fun m ↦ by
        have hy1 : y (m + 1) = A m (y m) + B m (y m) := by simpa [add_apply] using hy_sol m
        have hx1 : xstar (m + 1) = A m (xstar m) + B m (xstar m) := by
          simpa [add_apply] using hxstar_sol m
        rw [hy1, hx1, map_sub, map_sub]; abel
    have hBf : ∀ k, ‖B k (y k - xstar k)‖ ≤ δ * M := fun k ↦
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hB k) (hM k) (norm_nonneg _) hδ0)
    have hrep := D.eq_hom_add_greenOp_of_bounded hBf hM hstep n
    have hp0 : D.proj 0 (y 0 - xstar 0) = 0 := by rw [map_sub, hy_proj, hxstar_proj, sub_self]
    rw [hp0, map_zero, zero_add] at hrep; exact hrep
  have hL1_nn : 0 ≤ δ * D.weightedGreenConst 1 :=
    mul_nonneg hδ0 (D.weightedGreenConst_pos D.decayRate_mem.2 le_rfl).le
  have hiter : ∀ m k, ‖y k - xstar k‖ ≤ (δ * D.weightedGreenConst 1) ^ m * M := fun m ↦ by
    induction m with
    | zero => simpa using hM
    | succ m ih =>
      intro k; rw [hdiff_eq k]
      have hBf : ∀ j, ‖B j (y j - xstar j)‖ ≤
          (δ * ((δ * D.weightedGreenConst 1) ^ m * M)) * (1 : ℝ) ^ j := fun j ↦ by
        rw [one_pow, mul_one]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hB j) (ih j) (norm_nonneg _) hδ0)
      have hbound := D.norm_greenOp_le (γ := 1) D.decayRate_mem.2 le_rfl
        (mul_nonneg hδ0 (mul_nonneg (pow_nonneg hL1_nn m) (le_max_left _ _))) hBf k
      rw [one_pow, mul_one] at hbound; exact hbound.trans_eq (by rw [pow_succ']; ring)
  ext n
  exact sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
    (ge_of_tendsto (by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hL1_nn hcontr_1).mul_const M)
      (Eventually.of_forall fun m ↦ hiter m n)) (norm_nonneg _)

/-- **Poincaré-type `c_0` perturbation exponential decay theorem**: if `D` is an exponential
dichotomy for `A` with stable rate `α` and `‖B n‖ → 0`, then for every `γ ∈ (α, 1)` and every
bounded solution `x` of `x(n + 1) = (A n + B n) (x n)`, there exists `C ≥ 0` with
`‖x n‖ ≤ C * γ ^ n` for all `n`. -/
theorem poincarePerron_c0_perturbation_expDecay [CompleteSpace E]
    {A B : ℕ → E →L[𝕜] E} (D : DiscreteExpDichotomy A)
    (hB_c0 : Tendsto (fun n : ℕ ↦ ‖B n‖) atTop (𝓝 0))
    {γ : ℝ} (hγ_lo : D.decayRate < γ) (hγ_hi : γ < 1)
    {x : ℕ → E} (hx_bdd : ∃ M : ℝ, ∀ k, ‖x k‖ ≤ M)
    (hx_sol : ∀ n, x (n + 1) = (A n + B n) (x n)) :
    ∃ C ≥ 0, ∀ n : ℕ, ‖x n‖ ≤ C * γ ^ n := by
  have hγ0 : 0 < γ := D.decayRate_mem.1.trans hγ_lo
  have hWγ : 0 < D.weightedGreenConst γ := D.weightedGreenConst_pos hγ_lo hγ_hi.le
  have hW1 : 0 < D.weightedGreenConst 1 := D.weightedGreenConst_pos D.decayRate_mem.2 le_rfl
  let δ : ℝ := min ((2 * D.weightedGreenConst γ)⁻¹) ((2 * D.weightedGreenConst 1)⁻¹)
  have hδ_pos : 0 < δ := lt_min (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith))
  have hcontr_γ : δ * D.weightedGreenConst γ < 1 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left _ _ : δ ≤ (2 * D.weightedGreenConst γ)⁻¹)
      hWγ.le
    have h2 : (2 * D.weightedGreenConst γ)⁻¹ * D.weightedGreenConst γ = 1 / 2 := by
      field_simp [hWγ.ne']
    linarith
  have hcontr_1 : δ * D.weightedGreenConst 1 < 1 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right _ _ : δ ≤ (2 * D.weightedGreenConst 1)⁻¹)
      hW1.le
    have h2 : (2 * D.weightedGreenConst 1)⁻¹ * D.weightedGreenConst 1 = 1 / 2 := by
      field_simp [hW1.ne']
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB_c0.eventually (Iio_mem_nhds hδ_pos))
  let D' := D.shift N
  have hW_eq : ∀ r, D'.weightedGreenConst r = D.weightedGreenConst r := fun _ ↦ rfl
  obtain ⟨y, -, -, -, hy_decay, hy_uniq⟩ :=
    discreteDichotomy_lInf_perturbation_expDecay D' hγ_lo hγ_hi.le
      (fun k ↦ (hN (N + k) (by omega)).le) (by rwa [hW_eq]) (by rwa [hW_eq]) (x N)
  have hshift_eq : (fun k ↦ x (N + k)) = y := hy_uniq (fun k ↦ x (N + k))
    (by obtain ⟨M, hM⟩ := hx_bdd; exact ⟨M, fun k ↦ hM (N + k)⟩)
    (fun k ↦ by simpa [Nat.add_assoc] using hx_sol (N + k)) rfl
  let C_tail : ℝ := D'.const / (1 - δ * D'.weightedGreenConst γ) * ‖x N‖ / γ ^ N
  have hC_tail_nn : 0 ≤ C_tail :=
    div_nonneg (mul_nonneg (div_nonneg D'.const_pos.le (by rw [hW_eq]; linarith)) (norm_nonneg _))
      (pow_nonneg hγ0.le N)
  have hsum_nn : 0 ≤ ∑ k ∈ range N, ‖x k‖ / γ ^ k :=
    sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hγ0.le k)
  let C : ℝ := C_tail + ∑ k ∈ range N, ‖x k‖ / γ ^ k
  refine ⟨C, add_nonneg hC_tail_nn hsum_nn, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hterm : ‖x n‖ / γ ^ n ≤ ∑ k ∈ range N, ‖x k‖ / γ ^ k :=
      Finset.single_le_sum (f := fun k ↦ ‖x k‖ / γ ^ k)
        (fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hγ0.le k)) (mem_range.mpr hn)
    exact (div_le_iff₀ (pow_pos hγ0 n)).mp (by linarith)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    have hxk : ‖x (N + k)‖ ≤ D'.const / (1 - δ * D'.weightedGreenConst γ) * ‖x N‖ * γ ^ k := by
      simpa [← hshift_eq] using hy_decay k
    exact hxk.trans <| (by
      dsimp only [C_tail]; rw [pow_add]; field_simp [(pow_pos hγ0 N).ne'] :
      D'.const / (1 - δ * D'.weightedGreenConst γ) * ‖x N‖ * γ ^ k = C_tail * γ ^ (N + k)).le.trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (pow_nonneg hγ0.le _))

end ExponentialDichotomy

/-! ### Discrete Volterra convolution equations and Paley–Wiener `ℓ¹`-resolvent stability -/

section VolterraPaleyWiener

open PaperLib.DiscreteConvolution

/-- Solution predicate for the scalar convolution Volterra difference equation
`x(n + 1) = a * x(n) + ∑_{j=0}^n K(n - j) * x(j) + f(n)`. -/
def IsVolterraDiffSol (a : ℂ) (K f x : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, x (n + 1) = a * x n + ∑ j ∈ range (n + 1), K (n - j) * x j + f n

theorem isVolterraDiffSol_def (a : ℂ) (K f x : ℕ → ℂ) :
    IsVolterraDiffSol a K f x =
      ∀ n : ℕ, x (n + 1) = a * x n + ∑ j ∈ range (n + 1), K (n - j) * x j + f n := (rfl)

theorem isVolterraDiffSol_iff {a : ℂ} {K f x : ℕ → ℂ} :
    IsVolterraDiffSol a K f x ↔
      ∀ n : ℕ, x (n + 1) = a * x n + ∑ j ∈ range (n + 1), K (n - j) * x j + f n := Iff.rfl

/-- The fundamental resolvent sequence `r(0) = 1`, `r(n + 1) = a r(n) + ∑_{j=0}^n K(n - j) r(j)`. -/
def volterraResolvent (a : ℂ) (K : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    a * volterraResolvent a K n +
      ∑ j : Fin (n + 1), K (n - j.1) * volterraResolvent a K j.1

@[simp]
theorem volterraResolvent_zero (a : ℂ) (K : ℕ → ℂ) :
    volterraResolvent a K 0 = 1 := by rw [volterraResolvent]

theorem volterraResolvent_succ (a : ℂ) (K : ℕ → ℂ) (n : ℕ) :
    volterraResolvent a K (n + 1) =
      a * volterraResolvent a K n + ∑ j ∈ range (n + 1), K (n - j) * volterraResolvent a K j := by
  rw [volterraResolvent]; congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ K (n - j) * volterraResolvent a K j) (n + 1)]

/-- The fundamental resolvent solves the homogeneous convolution Volterra difference equation. -/
theorem isVolterraDiffSol_volterraResolvent (a : ℂ) (K : ℕ → ℂ) :
    IsVolterraDiffSol a K 0 (volterraResolvent a K) := fun n ↦ by
  rw [volterraResolvent_succ, Pi.zero_apply, add_zero]

private lemma sum_conv_volterraResolvent_swap (a : ℂ) (K f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ range (m + 1), ∑ j ∈ range k,
        K (m - k) * (volterraResolvent a K (k - 1 - j) * f j) =
      ∑ j ∈ range m,
        (∑ k ∈ Ico (j + 1) (m + 1), K (m - k) * volterraResolvent a K (k - 1 - j)) * f j := by
  have hswap : ∑ k ∈ range (m + 1), ∑ j ∈ range k,
        K (m - k) * (volterraResolvent a K (k - 1 - j) * f j) =
      ∑ j ∈ range m, ∑ k ∈ Ico (j + 1) (m + 1),
        K (m - k) * (volterraResolvent a K (k - 1 - j) * f j) := calc
    _ = ∑ k ∈ range (m + 1), ∑ j ∈ range m,
          if j < k then K (m - k) * (volterraResolvent a K (k - 1 - j) * f j) else 0 :=
        sum_congr rfl fun k hk ↦ by
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
          rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [mem_filter, mem_range]; omega
    _ = ∑ j ∈ range m, ∑ k ∈ range (m + 1),
          if j < k then K (m - k) * (volterraResolvent a K (k - 1 - j) * f j) else 0 := sum_comm
    _ = _ := sum_congr rfl fun j _ ↦ by
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hswap]
  exact sum_congr rfl fun j _ ↦ by rw [sum_mul]; exact sum_congr rfl fun k _ ↦ by ring

private lemma sum_volterraResolvent_step (a : ℂ) (K f : ℕ → ℂ) (m : ℕ) :
    (∑ j ∈ range m, a * (volterraResolvent a K (m - 1 - j) * f j)) +
      (∑ j ∈ range m,
        (∑ k ∈ Ico (j + 1) (m + 1), K (m - k) * volterraResolvent a K (k - 1 - j)) * f j) =
      ∑ j ∈ range m, volterraResolvent a K (m - j) * f j := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := mem_range.mp hj
  rw [show m - j = (m - 1 - j) + 1 by omega, volterraResolvent_succ]
  have hreindex :
      ∑ k ∈ Ico (j + 1) (m + 1), K (m - k) * volterraResolvent a K (k - 1 - j) =
        ∑ l ∈ range (m - 1 - j + 1), K (m - 1 - j - l) * volterraResolvent a K l := by
    rw [sum_Ico_eq_sum_range, show m + 1 - (j + 1) = m - 1 - j + 1 by omega]
    exact sum_congr rfl fun l _ ↦ by
      rw [show m - (j + 1 + l) = m - 1 - j - l by omega, show j + 1 + l - 1 - j = l by omega]
  rw [hreindex]; ring

/-- **Exact Volterra resolvent variation-of-constants formula**. -/
theorem volterra_variationOfConstants {a : ℂ} {K f x : ℕ → ℂ}
    (hx : IsVolterraDiffSol a K f x) (n : ℕ) :
    x n = volterraResolvent a K n * x 0 +
      ∑ j ∈ range n, volterraResolvent a K (n - 1 - j) * f j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [hx m, ih m (Nat.lt_succ_self m)]
      have hconv : ∑ k ∈ range (m + 1), K (m - k) * x k =
          (∑ k ∈ range (m + 1), K (m - k) * volterraResolvent a K k) * x 0 +
            ∑ j ∈ range m,
              (∑ k ∈ Ico (j + 1) (m + 1), K (m - k) * volterraResolvent a K (k - 1 - j)) * f j := by
        have hstep : ∑ k ∈ range (m + 1), K (m - k) * x k =
            (∑ k ∈ range (m + 1), K (m - k) * (volterraResolvent a K k * x 0)) +
              ∑ k ∈ range (m + 1),
                ∑ j ∈ range k, K (m - k) * (volterraResolvent a K (k - 1 - j) * f j) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun k hk ↦ by rw [ih k (mem_range.mp hk), mul_add, mul_sum]
        rw [hstep, sum_conv_volterraResolvent_swap]; congr 1
        rw [sum_mul]; exact sum_congr rfl fun k _ ↦ by ring
      have htail_rhs : ∑ j ∈ range (m + 1), volterraResolvent a K (m + 1 - 1 - j) * f j =
          (∑ j ∈ range m, volterraResolvent a K (m - j) * f j) + f m := by
        rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, volterraResolvent_zero, one_mul]
      rw [hconv, mul_add, mul_sum, htail_rhs, volterraResolvent_succ,
        ← sum_volterraResolvent_step a K f m]
      ring

/-- Constructive converse of `volterra_variationOfConstants`: for every initial datum `x₀` and
forcing `f`, the resolvent formula defines a solution of `IsVolterraDiffSol a K f`. -/
theorem isVolterraDiffSol_variationOfConstants (a : ℂ) (K f : ℕ → ℂ) (x₀ : ℂ) :
    IsVolterraDiffSol a K f (fun n ↦ volterraResolvent a K n * x₀ +
      ∑ j ∈ range n, volterraResolvent a K (n - 1 - j) * f j) := fun m ↦ by
  have hconv : ∑ k ∈ range (m + 1), K (m - k) *
        (volterraResolvent a K k * x₀ + ∑ j ∈ range k, volterraResolvent a K (k - 1 - j) * f j) =
      (∑ k ∈ range (m + 1), K (m - k) * volterraResolvent a K k) * x₀ +
        ∑ j ∈ range m,
          (∑ k ∈ Ico (j + 1) (m + 1), K (m - k) * volterraResolvent a K (k - 1 - j)) * f j := by
    have hstep : ∑ k ∈ range (m + 1), K (m - k) *
          (volterraResolvent a K k * x₀ + ∑ j ∈ range k, volterraResolvent a K (k - 1 - j) * f j) =
        (∑ k ∈ range (m + 1), K (m - k) * (volterraResolvent a K k * x₀)) +
          ∑ k ∈ range (m + 1),
            ∑ j ∈ range k, K (m - k) * (volterraResolvent a K (k - 1 - j) * f j) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ ↦ by rw [mul_add, mul_sum]
    rw [hstep, sum_conv_volterraResolvent_swap]; congr 1
    rw [sum_mul]; exact sum_congr rfl fun k _ ↦ by ring
  have htail : ∑ j ∈ range (m + 1), volterraResolvent a K (m + 1 - 1 - j) * f j =
      (∑ j ∈ range m, volterraResolvent a K (m - j) * f j) + f m := by
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, volterraResolvent_zero, one_mul]
  dsimp only
  rw [hconv, mul_add, mul_sum, htail, volterraResolvent_succ, ← sum_volterraResolvent_step a K f m]
  ring

/-- The causal `ℓ¹(ℕ, ℂ)` Volterra convolution symbol in
`PaperLib.DiscreteConvolution.CausalLpOneAlgebra`. -/
noncomputable def volterraSymbol (a : ℂ) (K : ℕ → ℂ) (hK : Summable fun m : ℕ ↦ ‖K m‖) :
    CausalLpOneAlgebra :=
  CausalLpOneAlgebra.ofCoeff
    (fun n : ℕ ↦ match n with | 0 => 1 | m + 1 => (if m = 0 then -a else 0) - K m) <| by
    rw [← summable_nat_add_iff 1]
    have h1 : Summable fun m : ℕ ↦ ‖(if m = 0 then -a else (0 : ℂ))‖ :=
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        simp [show m ≠ 0 from fun h ↦ hm (mem_singleton.mpr h)]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ norm_sub_le _ _) (h1.add hK)

/-- Closed-disk evaluation (`CausalLpOneAlgebra.evalDisk`) of `volterraSymbol a K hK`. -/
theorem evalDisk_volterraSymbol (a : ℂ) (K : ℕ → ℂ) (hK : Summable fun m : ℕ ↦ ‖K m‖)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (volterraSymbol a K hK).evalDisk z = 1 - a * z - z * ∑' m : ℕ, K m * z ^ m := by
  have hsum := (volterraSymbol a K hK).summable_coeff_mul_pow hz
  rw [CausalLpOneAlgebra.evalDisk_def, hsum.tsum_eq_zero_add]
  have h0 : (volterraSymbol a K hK).coeff 0 * z ^ 0 = 1 := by
    unfold volterraSymbol; rw [CausalLpOneAlgebra.coeff_ofCoeff]; simp
  have hK_z : Summable fun m : ℕ ↦ K m * z ^ m :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [norm_mul, norm_pow]
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _)) hK
  have htail_eq :
      (fun m : ℕ ↦ (volterraSymbol a K hK).coeff (m + 1) * z ^ (m + 1)) =
        fun m : ℕ ↦ (if m = 0 then -a * z else 0) - z * (K m * z ^ m) := by
    ext m; unfold volterraSymbol; rw [CausalLpOneAlgebra.coeff_ofCoeff]
    by_cases hm : m = 0
    · subst hm; simp [sub_mul]; ring
    · simp [hm, pow_succ']; ring
  have h1 : Summable fun m : ℕ ↦ if m = 0 then -a * z else (0 : ℂ) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp [show m ≠ 0 from fun h ↦ hm (mem_singleton.mpr h)]
  rw [h0, htail_eq, h1.tsum_sub (hK_z.mul_left z), tsum_ite_eq, tsum_mul_left]; ring

/-- **Discrete Paley–Wiener `ℓ¹`-resolvent stability theorem for convolution Volterra difference
equations**: for `a : ℂ` and `K ∈ ℓ¹(ℕ, ℂ)`, `volterraResolvent a K ∈ ℓ¹(ℕ, ℂ)` if and only if
`1 - a z - z ∑' m, K m z^m ≠ 0` for every `z : ℂ` with `‖z‖ ≤ 1`. -/
theorem volterraDifference_l1_resolvent_stability (a : ℂ) (K : ℕ → ℂ)
    (hK : Summable fun m : ℕ ↦ ‖K m‖) :
    Summable (fun n : ℕ ↦ ‖volterraResolvent a K n‖) ↔
      ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - a * z - z * (∑' m : ℕ, K m * z ^ m) ≠ 0 := by
  have hconv_eq : ∀ (r : CausalLpOneAlgebra) (n : ℕ),
      (volterraSymbol a K hK * r).coeff (n + 1) =
        r.coeff (n + 1) - a * r.coeff n - ∑ j ∈ range (n + 1), K (n - j) * r.coeff j := fun r n ↦ by
    rw [CausalLpOneAlgebra.coeff_mul_eq_sum_range_swap, sum_range_succ']
    have h0 : (volterraSymbol a K hK).coeff 0 * r.coeff (n + 1 - 0) = r.coeff (n + 1) := by
      unfold volterraSymbol; rw [CausalLpOneAlgebra.coeff_ofCoeff]; simp
    have hterm : ∑ k ∈ range (n + 1),
        (volterraSymbol a K hK).coeff (k + 1) * r.coeff (n + 1 - (k + 1)) =
        (∑ k ∈ range (n + 1), (if k = 0 then -a else 0) * r.coeff (n - k)) -
          ∑ k ∈ range (n + 1), K k * r.coeff (n - k) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by
        unfold volterraSymbol; rw [CausalLpOneAlgebra.coeff_ofCoeff, Nat.add_sub_add_right, sub_mul]
    have hfirst : ∑ k ∈ range (n + 1), (if k = 0 then -a else 0) * r.coeff (n - k) =
        -a * r.coeff n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h; exact absurd (mem_range.mpr (Nat.zero_lt_succ n)) h
    have hrev : ∑ k ∈ range (n + 1), K k * r.coeff (n - k) =
        ∑ j ∈ range (n + 1), K (n - j) * r.coeff j := by
      rw [← Finset.sum_range_reflect (fun j ↦ K (n - j) * r.coeff j) (n + 1)]
      exact sum_congr rfl fun k hk ↦ by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn]
    rw [h0, hterm, hfirst, hrev]; ring
  have hpw_iff : (∀ z : ℂ, ‖z‖ ≤ 1 → 1 - a * z - z * (∑' m : ℕ, K m * z ^ m) ≠ 0) ↔
      IsUnit (volterraSymbol a K hK) := by
    rw [CausalLpOneAlgebra.isUnit_iff_forall_norm_le_one_evalDisk_ne_zero]
    exact forall_congr' fun z ↦ imp_congr_right fun hz ↦ by rw [evalDisk_volterraSymbol a K hK hz]
  rw [hpw_iff]
  constructor
  · intro hr_sum
    let R : CausalLpOneAlgebra := CausalLpOneAlgebra.ofCoeff (volterraResolvent a K) hr_sum
    have hmul : volterraSymbol a K hK * R = 1 := by
      apply CausalLpOneAlgebra.coeff_injective; ext n
      cases n with
      | zero =>
        rw [CausalLpOneAlgebra.coeff_mul_eq_sum_range_swap, CausalLpOneAlgebra.coeff_one_apply]
        simp only [Nat.zero_add, range_one, sum_singleton, Nat.sub_zero, Pi.single_eq_same, R,
          CausalLpOneAlgebra.coeff_ofCoeff, volterraResolvent_zero, mul_one]
        unfold volterraSymbol; rw [CausalLpOneAlgebra.coeff_ofCoeff]
      | succ m =>
        rw [hconv_eq R m, CausalLpOneAlgebra.coeff_one_of_ne (Nat.succ_ne_zero m)]
        simp only [R, CausalLpOneAlgebra.coeff_ofCoeff, volterraResolvent_succ]; ring
    exact ⟨⟨volterraSymbol a K hK, R, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  · rintro ⟨u, hu⟩
    let R : CausalLpOneAlgebra := ↑u⁻¹
    have hmul : volterraSymbol a K hK * R = 1 := by dsimp only [R]; rw [← hu]; exact Units.mul_inv u
    have hcoeff : ∀ n : ℕ, R.coeff n = volterraResolvent a K n := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        cases n with
        | zero =>
          have h0 := congrArg (fun x : CausalLpOneAlgebra ↦ x.coeff 0) hmul
          rw [CausalLpOneAlgebra.coeff_mul_eq_sum_range_swap, CausalLpOneAlgebra.coeff_one_apply]
            at h0
          simp only [Nat.zero_add, range_one, sum_singleton, Nat.sub_zero, Pi.single_eq_same] at h0
          have hv0 : (volterraSymbol a K hK).coeff 0 = 1 := by
            unfold volterraSymbol; rw [CausalLpOneAlgebra.coeff_ofCoeff]
          rw [hv0, one_mul] at h0; simpa using h0
        | succ m =>
          have hm := congrArg (fun x : CausalLpOneAlgebra ↦ x.coeff (m + 1)) hmul
          rw [hconv_eq R m, CausalLpOneAlgebra.coeff_one_of_ne (Nat.succ_ne_zero m)] at hm
          rw [volterraResolvent_succ]
          have hsum_eq : ∑ j ∈ range (m + 1), K (m - j) * R.coeff j =
              ∑ j ∈ range (m + 1), K (m - j) * volterraResolvent a K j :=
            sum_congr rfl fun j hj ↦ by rw [ih j (mem_range.mp hj)]
          rw [ih m (Nat.lt_succ_self m), hsum_eq] at hm
          exact eq_of_sub_eq_zero (by rw [← hm]; ring)
    exact R.summable_norm_coeff.congr fun n ↦ by rw [hcoeff n]

/-- Homogeneous Volterra `ℓ¹`-stability and asymptotic decay to `0`. -/
theorem volterraDifference_hom_l1_and_tendsto_zero {a : ℂ} {K x : ℕ → ℂ}
    (hK : Summable fun m : ℕ ↦ ‖K m‖)
    (hPW : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - a * z - z * (∑' m : ℕ, K m * z ^ m) ≠ 0)
    (hx : IsVolterraDiffSol a K 0 x) :
    Summable (fun n : ℕ ↦ ‖x n‖) ∧ Tendsto x atTop (𝓝 0) := by
  have hr := (volterraDifference_l1_resolvent_stability a K hK).mpr hPW
  have hx_eq : ∀ n, x n = volterraResolvent a K n * x 0 := fun n ↦ by
    have h := volterra_variationOfConstants hx n; simpa using h
  have hx_sum : Summable fun n : ℕ ↦ ‖x n‖ :=
    (hr.mul_right ‖x 0‖).congr fun n ↦ by rw [hx_eq n, norm_mul]
  exact ⟨hx_sum, tendsto_zero_iff_norm_tendsto_zero.mpr hx_sum.tendsto_atTop_zero⟩

/-- Bounded-input bounded-output (BIBO) stability bound for forced Volterra equations. -/
theorem volterraDifference_bibo_bound {a : ℂ} {K f x : ℕ → ℂ} {M : ℝ}
    (hK : Summable fun m : ℕ ↦ ‖K m‖)
    (hPW : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - a * z - z * (∑' m : ℕ, K m * z ^ m) ≠ 0)
    (hx : IsVolterraDiffSol a K f x) (hf : ∀ k, ‖f k‖ ≤ M) (n : ℕ) :
    ‖x n‖ ≤ (∑' k : ℕ, ‖volterraResolvent a K k‖) * (‖x 0‖ + M) := by
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hf 0)
  have hr := (volterraDifference_l1_resolvent_stability a K hK).mpr hPW
  rw [volterra_variationOfConstants hx n]
  have h1 : ‖volterraResolvent a K n * x 0‖ ≤ (∑' k : ℕ, ‖volterraResolvent a K k‖) * ‖x 0‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hr.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  have h2 : ‖∑ j ∈ range n, volterraResolvent a K (n - 1 - j) * f j‖ ≤
      (∑' k : ℕ, ‖volterraResolvent a K k‖) * M := by
    calc
      ‖∑ j ∈ range n, volterraResolvent a K (n - 1 - j) * f j‖
          ≤ ∑ j ∈ range n, ‖volterraResolvent a K (n - 1 - j)‖ * M :=
            (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _))
      _ = (∑ k ∈ range n, ‖volterraResolvent a K k‖) * M := by
            rw [← sum_mul]; congr 1
            simpa using Finset.sum_range_reflect (fun k ↦ ‖volterraResolvent a K k‖) n
      _ ≤ (∑' k : ℕ, ‖volterraResolvent a K k‖) * M :=
            mul_le_mul_of_nonneg_right (hr.sum_le_tsum (range n) fun _ _ ↦ norm_nonneg _) hM
  exact (norm_add_le _ _).trans <| (add_le_add h1 h2).trans_eq (by ring)

/-- Explicit contraction criterion: `‖a‖ + ∑' m, ‖K m‖ < 1` implies `volterraResolvent a K ∈ ℓ¹`. -/
theorem volterraDifference_l1_of_norm_sum_lt_one {a : ℂ} {K : ℕ → ℂ}
    (hK : Summable fun m : ℕ ↦ ‖K m‖) (hlt : ‖a‖ + ∑' m : ℕ, ‖K m‖ < 1) :
    Summable fun n : ℕ ↦ ‖volterraResolvent a K n‖ := by
  rw [volterraDifference_l1_resolvent_stability a K hK]
  intro z hz hzero
  have h1 : (1 : ℂ) = a * z + z * ∑' m : ℕ, K m * z ^ m := eq_of_sub_eq_zero (by rw [← hzero]; ring)
  have hsum_Kz : Summable fun m : ℕ ↦ ‖K m * z ^ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [norm_mul, norm_pow]
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _)) hK
  have hA : ‖a * z‖ ≤ ‖a‖ := by
    rw [norm_mul]; simpa using mul_le_mul_of_nonneg_left hz (norm_nonneg a)
  have hB : ‖z * ∑' m : ℕ, K m * z ^ m‖ ≤ ∑' m : ℕ, ‖K m‖ := by
    rw [norm_mul]
    exact (mul_le_mul hz (norm_tsum_le_tsum_norm hsum_Kz) (norm_nonneg _) zero_le_one).trans <| by
      rw [one_mul]
      exact hsum_Kz.tsum_le_tsum (fun m ↦ by
        rw [norm_mul, norm_pow]
        simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _)) hK
  have hnorm1 : (1 : ℝ) ≤ ‖a‖ + ∑' m : ℕ, ‖K m‖ := by
    simpa [← h1] using (norm_add_le _ _).trans (add_le_add hA hB)
  linarith

end VolterraPaleyWiener

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for `DiscreteExpDichotomy`: the hyperbolic `2 × 2` saddle
`A = diag(1/2, 2)` on `ℝ × ℝ` admits a discrete exponential dichotomy with `α = β = 1/2`. -/
private theorem witness_hyperbolic_saddle_dichotomy :
    let A0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearMap.prod ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    Nonempty (DiscreteExpDichotomy (fun _ : ℕ ↦ A0)) := by
  intro A0
  let P0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
  let U0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hU_eq : U0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) - P0 := by
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [U0, P0]
  have htrans : ∀ (n m : ℕ), m ≤ n → ∀ p : ℝ × ℝ,
      opTransition (fun _ : ℕ ↦ A0) n m p =
        ((1 / 2 : ℝ) ^ (n - m) * p.1, (2 : ℝ) ^ (n - m) * p.2) := by
    intro n m hmn p; induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [opTransition_succ_left _ hk, ContinuousLinearMap.comp_apply, ih,
        show k + 1 - m = (k - m) + 1 by omega, pow_succ', pow_succ']
      ext <;> simp [A0, mul_assoc]
  refine ⟨{
    proj := fun _ ↦ P0, unstableBack := fun m n ↦ ((1 / 2 : ℝ) ^ (n - m)) • U0
    const := 1, decayRate := 1 / 2, growthInvRate := 1 / 2, const_pos := zero_lt_one
    decayRate_mem := ⟨by norm_num, by norm_num⟩, growthInvRate_mem := ⟨by norm_num, by norm_num⟩
    proj_idem := fun _ ↦ by apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [P0]
    proj_invar := fun _ ↦ by apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [A0, P0]
    unstableBack_self := fun _ ↦ by simp [hU_eq]
    unstableBack_step := fun m n hmn ↦ by
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
      apply Prod.ext
      · simp [A0, U0]
      · simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_snd', smul_eq_mul, A0, U0, Prod.smul_snd]
        rw [show n - m = (n - (m + 1)) + 1 by omega, pow_succ']; ring
    proj_unstableBack := fun _ _ _ ↦ by
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [P0, U0]
    unstableBack_opTransition := fun m n hmn ↦ by
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
      rw [ContinuousLinearMap.comp_apply, htrans n m hmn]
      apply Prod.ext
      · simp [U0, P0]
      · simp only [smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
          sub_apply, ContinuousLinearMap.id_apply, smul_eq_mul, U0, P0,
          Prod.smul_snd, Prod.snd_sub, zero_apply, sub_zero]
        rw [← mul_assoc, ← mul_pow]; norm_num
    stable_bound := fun m n hmn ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
      rw [ContinuousLinearMap.comp_apply, htrans n m hmn]
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - m) := by positivity
      have h1 : ‖(((1 / 2 : ℝ) ^ (n - m) * (P0 p).1, (2 : ℝ) ^ (n - m) * (P0 p).2) : ℝ × ℝ)‖ =
          (1 / 2 : ℝ) ^ (n - m) * ‖p.1‖ := by simp [P0, Prod.norm_def, Real.norm_eq_abs]
      rw [h1]; exact mul_le_mul_of_nonneg_left (norm_fst_le p) hpos
    unstable_bound := fun m n _ ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - m) := by positivity
      have h1 : ‖(((1 / 2 : ℝ) ^ (n - m) • U0) p)‖ = (1 / 2 : ℝ) ^ (n - m) * ‖p.2‖ := by
        simp [U0, Prod.norm_def, Real.norm_eq_abs]
      rw [h1]; exact mul_le_mul_of_nonneg_left (norm_snd_le p) hpos
  }⟩

/-- Positive witness for `volterraDifference_l1_resolvent_stability` jointly instantiating
`IsVolterraDiffSol` and `volterraDifference_hom_l1_and_tendsto_zero`. -/
private theorem witness_volterra_l1_stable :
    let a : ℂ := 1 / 4
    let K : ℕ → ℂ := fun m ↦ (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ m
    let r := volterraResolvent a K
    IsVolterraDiffSol a K 0 r ∧ Summable (fun n : ℕ ↦ ‖r n‖) ∧ Tendsto r atTop (𝓝 0) := by
  intro a K r
  have hK_norm : ∀ m : ℕ, ‖K m‖ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := fun m ↦ by simp [K, norm_pow]
  have hK : Summable fun m : ℕ ↦ ‖K m‖ := by
    simp_rw [hK_norm]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum : ∑' m : ℕ, ‖K m‖ = 1 / 2 := by
    simp_rw [hK_norm]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hr_sum : Summable fun n : ℕ ↦ ‖r n‖ :=
    volterraDifference_l1_of_norm_sum_lt_one hK (by rw [hsum]; simp [a]; norm_num)
  have hPW := (volterraDifference_l1_resolvent_stability a K hK).mp hr_sum
  have hsol : IsVolterraDiffSol a K 0 r := isVolterraDiffSol_volterraResolvent a K
  exact ⟨hsol, volterraDifference_hom_l1_and_tendsto_zero hK hPW hsol⟩

/-- Sharpness witness for `volterraDifference_l1_resolvent_stability`: for `a = 1`, `K = 0`,
`1 - z` vanishes at `z = 1` and `volterraResolvent 1 0 ∉ ℓ¹`. -/
private theorem witness_volterra_l1_unstable_sharpness :
    ¬ Summable fun n : ℕ ↦ ‖volterraResolvent (1 : ℂ) 0 n‖ := by
  have hK : Summable fun m : ℕ ↦ ‖(0 : ℕ → ℂ) m‖ := by simp
  rw [volterraDifference_l1_resolvent_stability 1 0 hK]
  push Not; exact ⟨1, by norm_num, by simp⟩

end Witnesses

end PaperLib.Analysis.DifferenceCalculus

end
