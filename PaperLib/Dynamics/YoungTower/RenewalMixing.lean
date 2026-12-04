module

public import PaperLib.Dynamics.YoungTower.TowerTransfer

import PaperLib.Dynamics.YoungTower.HyperbolicTower
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Renewal Equations, Word Lower Bounds, and Block Lasota–Yorke Contraction on Gibbs–Markov Towers

Establishes the level-descent and base renewal equations for iterates of `towerTransferOp`,
positivity lower bounds along finite-word inverse branches, the `fewOp` / `manyFrozen` renewal
splitting, and the `N`-step block Lasota–Yorke contraction inequality on weighted Lipschitz cones
under standard Lean axioms.

## Main declarations

- `Dynamics.IsFullBranchGibbsMarkov.towerTransferOp_iterate_exp_le`
- `Dynamics.IsFullBranchGibbsMarkov.hasWeightedBounds_iterate`
- `Dynamics.IsFullBranchGibbsMarkov.integral_towerTransferOp_iterate_mul`
- `Dynamics.IsFullBranchGibbsMarkov.towerTransferOp_iterate_of_le_level`
- `Dynamics.IsFullBranchGibbsMarkov.towerTransferOp_iterate_of_level_le`
- `Dynamics.IsFullBranchGibbsMarkov.towerTransferOp_iterate_renewal`
- `Dynamics.IsFullBranchGibbsMarkov.word_lower_bound_towerTransferOp`
- `Dynamics.IsFullBranchGibbsMarkov.exists_lasota_yorke_block`
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

private lemma abs_tsum_le_tsum_abs {J : Type*} {f : J → ℝ} (hf : Summable f) :
    |∑' j : J, f j| ≤ ∑' j : J, |f j| :=
  abs_le.mpr
    ⟨by rw [← tsum_neg]; exact hf.abs.neg.tsum_le_tsum (fun j ↦ neg_abs_le (f j)) hf,
      hf.tsum_le_tsum (fun j ↦ le_abs_self (f j)) hf.abs⟩

namespace IsFullBranchGibbsMarkov

open PaperLib.Dynamics.IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

/-! ### Section 0: Iterated Transfer Operator, Lyapunov Drift, and Iterated Duality -/

/-- Lyapunov drift bound for `V_θ(p) = exp(θ₀ * p.level)` under iterates of `towerTransferOp`. -/
theorem towerTransferOp_iterate_exp_le (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₁ : ℝ} (hθ₀ : 0 < θ₀) (hM₁ : 1 ≤ M₁)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁) :
    ∀ (n : ℕ) (p : YoungTower Rbar),
      (towerTransferOp h hRj1 hRj_eq)^[n] (fun q ↦ Real.exp (θ₀ * (q.level : ℝ))) p ≤
        (1 + M₁ / (1 - Real.exp (-θ₀))) * Real.exp (θ₀ * (p.level : ℝ)) := by
  let V : YoungTower Rbar → ℝ := fun q ↦ Real.exp (θ₀ * (q.level : ℝ))
  let P_op := towerTransferOp h hRj1 hRj_eq
  have hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
    fun y ↦ (hM₁_bound y).1
  set γ : ℝ := Real.exp (-θ₀)
  have hγ_pos : 0 < γ := Real.exp_pos _
  have hγ_lt1 : γ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1_sub_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  set K : ℝ := M₁ / (1 - γ)
  have hstep_V : ∀ p : YoungTower Rbar, P_op V p ≤ γ * V p + M₁ := fun p ↦ by
    have habs := abs_towerTransferOp_le h hRj1 hRj_eq hM₁_bound zero_le_one
      (φ := V) (fun q ↦ by simp [V, abs_of_pos (Real.exp_pos _)]) p
    have hle := (le_abs_self _).trans habs
    split_ifs at hle with hp
    · rw [one_mul, hp, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hle
      have : 0 ≤ γ * V p := mul_nonneg hγ_pos.le (Real.exp_pos _).le
      linarith
    · rw [one_mul] at hle
      have : 0 ≤ M₁ := by linarith
      linarith
  have hind : ∀ n : ℕ, (∃ An Bn : ℝ, HasWeightedBounds θ₀ (P_op^[n] V) An Bn) ∧
      ∀ p : YoungTower Rbar, P_op^[n] V p ≤ γ ^ n * V p + (1 - γ ^ n) * K := by
    intro n; induction n with
    | zero =>
      refine ⟨⟨1, 0, zero_le_one, le_rfl, fun q ↦ by simp [V, abs_of_pos (Real.exp_pos _)],
        fun p q hpq ↦ by simp [V, hpq]⟩, fun p ↦ ?_⟩
      simp
    | succ n ih =>
      rcases ih with ⟨⟨An, Bn, hwb_n⟩, hle_n⟩
      refine ⟨⟨_, _, by
          rw [Function.iterate_succ_apply']
          exact hasWeightedBounds_step h hRj1 hRj_eq hθ₀.le hM₁ hM₁_bound hwb_n⟩, fun p ↦ ?_⟩
      rw [Function.iterate_succ_apply']
      set c_n : ℝ := (1 - γ ^ n) * K
      have hc_n0 : 0 ≤ c_n :=
        mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hγ_pos.le hγ_lt1.le)) (by positivity)
      have hrhs_bound : ∀ q : YoungTower Rbar,
          |γ ^ n * V q + c_n| ≤ (γ ^ n + c_n) * Real.exp (θ₀ * (q.level : ℝ)) := fun q ↦ by
        have hV1 : 1 ≤ V q := Real.one_le_exp (by positivity)
        rw [abs_of_nonneg (by positivity)]
        change γ ^ n * V q + c_n ≤ (γ ^ n + c_n) * V q
        nlinarith
      have hmono := towerTransferOp_mono h hRj1 hRj_eq hsum_θ₀ hwb_n.2.2.1 hrhs_bound hle_n p
      have hadd := towerTransferOp_add h hRj1 hRj_eq hsum_θ₀
        (φ₁ := fun q ↦ γ ^ n * V q) (φ₂ := fun _ ↦ c_n) (A₁ := γ ^ n) (A₂ := c_n)
        (fun q ↦ by rw [abs_mul, abs_of_pos (pow_pos hγ_pos n), abs_of_pos (Real.exp_pos _)])
        (fun q ↦ by
          rw [abs_of_nonneg hc_n0]
          exact le_mul_of_one_le_right hc_n0 (Real.one_le_exp (by positivity))) p
      rw [hadd, towerTransferOp_const_mul h hRj1 hRj_eq (γ ^ n) V p,
        show (fun _ : YoungTower Rbar ↦ c_n) = fun _ ↦ c_n * (1 : ℝ) from
          funext fun _ ↦ (mul_one c_n).symm,
        towerTransferOp_const_mul h hRj1 hRj_eq c_n (fun _ ↦ 1) p,
        towerTransferOp_const_one h hRj1 hRj_eq] at hmono
      calc P_op (P_op^[n] V) p
          ≤ γ ^ n * P_op V p + c_n * 1 := hmono
        _ ≤ γ ^ n * (γ * V p + M₁) + c_n :=
            add_le_add (mul_le_mul_of_nonneg_left (hstep_V p) (pow_nonneg hγ_pos.le n))
              (by linarith)
        _ = γ ^ (n + 1) * V p + (1 - γ ^ (n + 1)) * K := by
            have hM₁_eq : M₁ = (1 - γ) * K := by dsimp only [K]; field_simp [h1_sub_pos.ne']
            dsimp only [c_n]
            rw [hM₁_eq, pow_succ']; ring
  intro n p
  have h1 := (hind n).2 p
  have hγn : γ ^ n ≤ 1 := pow_le_one₀ hγ_pos.le hγ_lt1.le
  have hV1 : 1 ≤ V p := Real.one_le_exp (by positivity)
  have hK0 : 0 ≤ K := by positivity
  change P_op^[n] V p ≤ (1 + K) * V p
  nlinarith [pow_nonneg hγ_pos.le n]

/-- Uniform weighted bounds across all iterates of `towerTransferOp`. -/
theorem hasWeightedBounds_iterate (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₁ : ℝ} (hθ₀ : 0 < θ₀) (hM₁ : 1 ≤ M₁)
    (hβM₁ : β₁ * M₁ < 1)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) (n : ℕ) :
    let CV := 1 + M₁ / (1 - Real.exp (-θ₀))
    let α₁ := max (Real.exp (-θ₀)) (β₁ * M₁)
    let KB := (h.normWeightLip * M₁ * CV) / (1 - α₁)
    (∀ p, |(towerTransferOp h hRj1 hRj_eq)^[n] φ p| ≤
        (towerTransferOp h hRj1 hRj_eq)^[n] (fun q ↦ |φ q|) p) ∧
      HasWeightedBounds θ₀ ((towerTransferOp h hRj1 hRj_eq)^[n] φ)
        (CV * A) (α₁ ^ n * B + KB * A) := by
  set CV : ℝ := 1 + M₁ / (1 - Real.exp (-θ₀))
  set α₁ : ℝ := max (Real.exp (-θ₀)) (β₁ * M₁)
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hα₁_lt1 : α₁ < 1 := max_lt (Real.exp_lt_one_iff.mpr (by linarith)) hβM₁
  have h1_sub_α₁ : 0 < 1 - α₁ := sub_pos.mpr hα₁_lt1
  have hCV_ge1 : 1 ≤ CV :=
    le_add_of_nonneg_right (div_nonneg (by positivity)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le)
  set KB : ℝ := (h.normWeightLip * M₁ * CV) / (1 - α₁)
  have hKB0 : 0 ≤ KB :=
    div_nonneg (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by positivity)) (by positivity))
      h1_sub_α₁.le
  let P_op := towerTransferOp h hRj1 hRj_eq
  let V : YoungTower Rbar → ℝ := fun q ↦ Real.exp (θ₀ * (q.level : ℝ))
  have hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
    fun y ↦ (hM₁_bound y).1
  have hV_wb : ∀ k : ℕ, ∃ Ak Bk : ℝ, HasWeightedBounds θ₀ (P_op^[k] V) Ak Bk := by
    intro k; induction k with
    | zero => exact ⟨1, 0, zero_le_one, le_rfl,
        fun q ↦ by simp [V, abs_of_pos (Real.exp_pos _)], fun p q hpq ↦ by simp [V, hpq]⟩
    | succ k ih =>
      rcases ih with ⟨Ak, Bk, hk⟩
      exact ⟨_, _, by
        rw [Function.iterate_succ_apply']
        exact hasWeightedBounds_step h hRj1 hRj_eq hθ₀.le hM₁ hM₁_bound hk⟩
  have habs_wb : ∀ k : ℕ, ∃ Ak Bk : ℝ, HasWeightedBounds θ₀ (P_op^[k] (fun q ↦ |φ q|)) Ak Bk := by
    intro k; induction k with
    | zero => exact ⟨A, B, hφ.abs⟩
    | succ k ih =>
      rcases ih with ⟨Ak, Bk, hk⟩
      exact ⟨_, _, by
        rw [Function.iterate_succ_apply']
        exact hasWeightedBounds_step h hRj1 hRj_eq hθ₀.le hM₁ hM₁_bound hk⟩
  have habs_le_AV : ∀ (k : ℕ) (p : YoungTower Rbar),
      P_op^[k] (fun q ↦ |φ q|) p ≤ A * P_op^[k] V p := by
    intro k; induction k with
    | zero => intro p; exact hφ.2.2.1 p
    | succ k ih =>
      intro p
      rcases habs_wb k with ⟨Ak, Bk, hAk⟩
      rcases hV_wb k with ⟨Av, Bv, hAv⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hAV : ∀ q : YoungTower Rbar, |A * P_op^[k] V q| ≤ (A * Av) * V q := fun q ↦ by
        rw [abs_mul, abs_of_nonneg hφ.1, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hAv.2.2.1 q) hφ.1
      exact (towerTransferOp_mono h hRj1 hRj_eq hsum_θ₀ hAk.2.2.1 hAV ih p).trans_eq
        (towerTransferOp_const_mul h hRj1 hRj_eq A (P_op^[k] V) p)
  induction n with
  | zero =>
    refine ⟨fun p ↦ le_rfl, mul_nonneg (by positivity) hφ.1,
      add_nonneg (by simpa using hφ.2.1) (mul_nonneg hKB0 hφ.1), fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · exact (hφ.2.2.1 p).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hφ.1]) (Real.exp_pos _).le)
    · simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      exact (hφ.2.2.2 p q hpq).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hKB0 hφ.1))
          (Real.exp_pos _).le) dist_nonneg)
  | succ n ih =>
    rcases ih with ⟨habs_n, hwb_n⟩
    rcases habs_wb n with ⟨An, Bn, hAn⟩
    have habs_succ : ∀ p, |P_op^[n + 1] φ p| ≤ P_op^[n + 1] (fun q ↦ |φ q|) p := fun p ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [abs_le]
      constructor
      · have hneg := towerTransferOp_mono h hRj1 hRj_eq hsum_θ₀
          (φ₁ := fun q ↦ -(P_op^[n] (fun r ↦ |φ r|) q)) (φ₂ := P_op^[n] φ)
          (fun q ↦ by simpa using hAn.2.2.1 q) hwb_n.2.2.1
          (fun q ↦ neg_le.mpr ((le_abs_self _).trans (by simpa only [abs_neg] using habs_n q))) p
        have hcm := towerTransferOp_const_mul h hRj1 hRj_eq (-1) (P_op^[n] (fun r ↦ |φ r|)) p
        simp only [neg_one_mul] at hcm
        linarith
      · exact towerTransferOp_mono h hRj1 hRj_eq hsum_θ₀ hwb_n.2.2.1 hAn.2.2.1
          (fun q ↦ (le_abs_self _).trans (habs_n q)) p
    refine ⟨habs_succ, mul_nonneg (by positivity) hφ.1,
      add_nonneg (mul_nonneg (pow_nonneg hα₁_pos.le _) hφ.2.1) (mul_nonneg hKB0 hφ.1),
      fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · calc |P_op^[n + 1] φ p|
          ≤ P_op^[n + 1] (fun q ↦ |φ q|) p := habs_succ p
        _ ≤ A * P_op^[n + 1] V p := habs_le_AV (n + 1) p
        _ ≤ A * (CV * V p) := mul_le_mul_of_nonneg_left
            (h.towerTransferOp_iterate_exp_le hRj1 hRj_eq hθ₀ hM₁ hM₁_bound (n + 1) p) hφ.1
        _ = (CV * A) * Real.exp (θ₀ * (p.level : ℝ)) := by ring
    · rw [Function.iterate_succ_apply']
      have hstep := abs_towerTransferOp_sub_le h hRj1 hRj_eq hM₁ hM₁_bound
        hwb_n.1 hwb_n.2.1 hwb_n.2.2.1 hwb_n.2.2.2 hpq
      have hcoef : α₁ * (α₁ ^ n * B + KB * A) + h.normWeightLip * M₁ * (CV * A) =
          α₁ ^ (n + 1) * B + KB * A := by
        have hKB_id : α₁ * KB + h.normWeightLip * M₁ * CV = KB := by
          dsimp only [KB]; field_simp [h1_sub_α₁.ne']; ring
        rw [pow_succ']; linear_combination A * hKB_id
      exact hstep.trans_eq (by dsimp only [α₁] at hcoef; rw [hcoef])

/-- Iterated `YoungTower.measure`-duality and `L^1`-contraction of `towerTransferOp`. -/
theorem integral_towerTransferOp_iterate_mul (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {θ₀ M₁ : ℝ} (hθ₀ : 0 < θ₀) (hM₁ : 1 ≤ M₁) (hβM₁ : β₁ * M₁ < 1)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    (hint_2θ₀ : Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar))
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) (n : ℕ) :
    (∀ {ψ : YoungTower Rbar → ℝ} {Bψ : ℝ}, Measurable ψ → (∀ p, |ψ p| ≤ Bψ) →
      ∫ p, (towerTransferOp h hRj1 hRj_eq)^[n] φ p * ψ p ∂(YoungTower.measure νbar Rbar) =
        ∫ p, φ p * ψ ((YoungTower.map fbar hR)^[n] p) ∂(YoungTower.measure νbar Rbar)) ∧
      ∫ p, |(towerTransferOp h hRj1 hRj_eq)^[n] φ p| ∂(YoungTower.measure νbar Rbar) ≤
        ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
  have hduality : ∀ k : ℕ, ∀ {ψ : YoungTower Rbar → ℝ} {Bψ : ℝ},
      Measurable ψ → (∀ p, |ψ p| ≤ Bψ) →
      ∫ p, (towerTransferOp h hRj1 hRj_eq)^[k] φ p * ψ p ∂(YoungTower.measure νbar Rbar) =
        ∫ p, φ p * ψ ((YoungTower.map fbar hR)^[k] p) ∂(YoungTower.measure νbar Rbar) := by
    intro k; induction k with
    | zero => intro ψ _ _ _; simp
    | succ k ih =>
      intro ψ Bψ hψm hψb
      have hwb_k := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ k).2
      have h1 : ∫ p, (towerTransferOp h hRj1 hRj_eq)^[k + 1] φ p * ψ p
          ∂(YoungTower.measure νbar Rbar) =
          ∫ p, (towerTransferOp h hRj1 hRj_eq)^[k] φ p * ψ (YoungTower.map fbar hR p)
            ∂(YoungTower.measure νbar Rbar) := by
        simp_rw [Function.iterate_succ_apply']
        exact integral_towerTransferOp_mul h hRm hR hRj1 hRj_eq hθ₀.le hM₁ hM₁_bound hint_2θ₀
          hwb_k hψm hψb
      rw [h1, ih (ψ := fun p ↦ ψ (YoungTower.map fbar hR p))
        (hψm.comp (YoungTower.measurable_map h.measurable_f hRm hR)) fun p ↦ hψb _]
      simp_rw [Function.iterate_succ_apply']
  refine ⟨hduality n, ?_⟩
  obtain ⟨habs_pt, hwb_n⟩ := h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ n
  obtain ⟨_, hwb_abs_n⟩ := h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ.abs n
  have hle_int := integral_mono (hwb_n.abs.integrable hRm hθ₀.le hint_2θ₀)
    (hwb_abs_n.integrable hRm hθ₀.le hint_2θ₀) habs_pt
  have h1_abs : ∫ p, (towerTransferOp h hRj1 hRj_eq)^[n] (fun q ↦ |φ q|) p
      ∂(YoungTower.measure νbar Rbar) = ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
    have hind : ∀ k : ℕ, ∫ p, (towerTransferOp h hRj1 hRj_eq)^[k] (fun q ↦ |φ q|) p
        ∂(YoungTower.measure νbar Rbar) = ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        have hw_k := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ.abs k).2
        have hstep := integral_towerTransferOp_mul h hRm hR hRj1 hRj_eq hθ₀.le hM₁ hM₁_bound
          hint_2θ₀ hw_k (ψ := fun _ ↦ 1) (Bψ := 1) measurable_const (fun _ ↦ by simp)
        simp only [mul_one] at hstep
        simp_rw [Function.iterate_succ_apply']
        exact hstep.trans ih
    exact hind n
  exact hle_int.trans_eq h1_abs

/-! ### Section 1: Level-Descent, Renewal Identity, and Word-Branch Positivity Lower Bound -/

lemma towerTransferOp_iterate_of_le_level (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) (φ : YoungTower Rbar → ℝ) :
    ∀ {n : ℕ} {p : YoungTower Rbar} (_hn : n ≤ p.level),
      (towerTransferOp h hRj1 hRj_eq)^[n] φ p =
        φ ⟨p.baseProj, p.level - n, lt_of_le_of_lt (Nat.sub_le _ _) p.level_lt⟩
  | 0, p, _ => by
    simp only [Function.iterate_zero_apply, Nat.sub_zero]
  | n + 1, p, hn => by
    rw [Function.iterate_succ_apply',
      towerTransferOp_of_level_pos h hRj1 hRj_eq _ (by omega : p.level ≠ 0),
      h.towerTransferOp_iterate_of_le_level hRj1 hRj_eq φ (by simp; omega)]
    exact congrArg φ (YoungTower.ext rfl (by simp; omega))

lemma towerTransferOp_iterate_of_level_le (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hR : ∀ y, 1 ≤ Rbar y) {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) (φ : YoungTower Rbar → ℝ)
    {n : ℕ} {p : YoungTower Rbar} (hn : p.level ≤ n) :
    (towerTransferOp h hRj1 hRj_eq)^[n] φ p =
      (towerTransferOp h hRj1 hRj_eq)^[n - p.level] φ (YoungTower.baseIncl hR p.baseProj) := by
  have hadd : n = p.level + (n - p.level) := (Nat.add_sub_of_le hn).symm
  conv_lhs => rw [hadd, Function.iterate_add_apply]
  rw [h.towerTransferOp_iterate_of_le_level hRj1 hRj_eq _ le_rfl]
  exact congrArg ((towerTransferOp h hRj1 hRj_eq)^[n - p.level] φ)
    (YoungTower.ext rfl (Nat.sub_self p.level))

/-- Renewal equation at level `0` for `towerTransferOp^[k]`. -/
theorem towerTransferOp_iterate_renewal (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hR : ∀ y, 1 ≤ Rbar y) {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) (φ : YoungTower Rbar → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (y : Q) :
    (towerTransferOp h hRj1 hRj_eq)^[k] φ (YoungTower.baseIncl hR y) =
      ∑' j : J, h.normWeight j y *
        (if hlt : Rj j < k then
          (towerTransferOp h hRj1 hRj_eq)^[k - Rj j] φ
            (YoungTower.baseIncl hR (h.inverseBranch j y))
        else
          φ ⟨h.inverseBranch j y, Rj j - k, by
            rw [hRj_eq j _ (h.inverseBranch_mem j y)]; omega⟩) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk_eq, Function.iterate_succ_apply']
  rw [towerTransferOp_of_level_zero h hRj1 hRj_eq _ rfl]
  simp only [YoungTower.baseProj_baseIncl]
  refine tsum_congr fun j ↦ congrArg (h.normWeight j y * ·) ?_
  split_ifs with hlt
  · have hle : (towerBranchTop h hRj1 hRj_eq j y).level ≤ k - 1 := by
      rw [towerBranchTop_level]; omega
    rw [h.towerTransferOp_iterate_of_level_le hR hRj1 hRj_eq φ hle]
    have hsub : (k - 1) - (towerBranchTop h hRj1 hRj_eq j y).level = k - Rj j := by
      rw [towerBranchTop_level]; have := hRj1 j; omega
    rw [hsub, towerBranchTop_baseProj]
  · have hle : k - 1 ≤ (towerBranchTop h hRj1 hRj_eq j y).level := by
      rw [towerBranchTop_level]; omega
    rw [h.towerTransferOp_iterate_of_le_level hRj1 hRj_eq φ hle]
    refine congrArg φ (YoungTower.ext (towerBranchTop_baseProj h hRj1 hRj_eq j y) ?_)
    simp only [towerBranchTop_level]
    have := hRj1 j; omega

private lemma single_part_lower_bound (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hR : ∀ y, 1 ≤ Rbar y) {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₁ : ℝ} (hθ₀ : 0 < θ₀) (hM₁ : 1 ≤ M₁)
    (hβM₁ : β₁ * M₁ < 1)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    {f₀ : YoungTower Rbar → ℝ} {Af Bf : ℝ} (hf₀ : HasWeightedBounds θ₀ f₀ Af Bf)
    (hf₀0 : ∀ p, 0 ≤ f₀ p) (j : J) {l : ℕ} (hl : l < Rj j) (z : Q) :
    h.normWeight j z * f₀ ⟨h.inverseBranch j z, l, by
      rwa [hRj_eq j _ (h.inverseBranch_mem j z)]⟩ ≤
      (towerTransferOp h hRj1 hRj_eq)^[Rj j - l] f₀ (YoungTower.baseIncl hR z) := by
  let P_op := towerTransferOp h hRj1 hRj_eq
  have hk : 1 ≤ Rj j - l := by omega
  rw [h.towerTransferOp_iterate_renewal hR hRj1 hRj_eq f₀ hk z]
  have hwb_iter := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hf₀
    (Rj j - l - 1)).2
  have hsum_ren : Summable (fun i : J ↦ h.normWeight i z *
      (if hlt : Rj i < Rj j - l then
        P_op^[Rj j - l - Rj i] f₀ (YoungTower.baseIncl hR (h.inverseBranch i z))
      else f₀ ⟨h.inverseBranch i z, Rj i - (Rj j - l), by
        rw [hRj_eq i _ (h.inverseBranch_mem i z)]; omega⟩)) := by
    have hs := summable_branch_of_weightedBound h hRj1 hRj_eq (fun q ↦ (hM₁_bound q).1)
      hwb_iter.2.2.1 z
    refine hs.congr fun i ↦ congrArg (h.normWeight i z * ·) ?_
    split_ifs with hlt
    · have hle : (towerBranchTop h hRj1 hRj_eq i z).level ≤ Rj j - l - 1 := by
        rw [towerBranchTop_level]; omega
      rw [h.towerTransferOp_iterate_of_level_le hR hRj1 hRj_eq f₀ hle]
      have hsub : (Rj j - l - 1) - (towerBranchTop h hRj1 hRj_eq i z).level = Rj j - l - Rj i := by
        rw [towerBranchTop_level]; have := hRj1 i; omega
      rw [hsub, towerBranchTop_baseProj]
    · have hle : Rj j - l - 1 ≤ (towerBranchTop h hRj1 hRj_eq i z).level := by
        rw [towerBranchTop_level]; omega
      rw [h.towerTransferOp_iterate_of_le_level hRj1 hRj_eq f₀ hle]
      refine congrArg f₀ (YoungTower.ext (towerBranchTop_baseProj h hRj1 hRj_eq i z) ?_)
      simp only [towerBranchTop_level]; have := hRj1 i; omega
  have hle := hsum_ren.le_tsum j fun i _ ↦ by
    refine mul_nonneg (h.normWeight_pos i z).le ?_
    split_ifs
    · exact towerTransferOp_iterate_nonneg h hRj1 hRj_eq _ hf₀0 _
    · exact hf₀0 _
  have hnot : ¬ Rj j < Rj j - l := by omega
  simp only [hnot, ↓reduceDIte] at hle
  have hpt : (⟨h.inverseBranch j z, l, by rwa [hRj_eq j _ (h.inverseBranch_mem j z)]⟩ :
      YoungTower Rbar) = ⟨h.inverseBranch j z, Rj j - (Rj j - l), by
        rw [hRj_eq j _ (h.inverseBranch_mem j z)]; omega⟩ :=
    YoungTower.ext rfl (by dsimp; omega)
  rw [hpt]; exact hle

/-- Positivity lower bound along a backward cylinder path `(w ++ u)` for `towerTransferOp`. -/
theorem word_lower_bound_towerTransferOp (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hR : ∀ y, 1 ≤ Rbar y) {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₁ : ℝ} (hθ₀ : 0 < θ₀) (hM₁ : 1 ≤ M₁)
    (hβM₁ : β₁ * M₁ < 1)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    {g : YoungTower Rbar → ℝ} {A B : ℝ} (hg : HasWeightedBounds θ₀ g A B) (hg0 : ∀ p, 0 ≤ g p)
    (j₀ : J) (w' u : List J) {ℓ : ℕ} (hℓ : ℓ < Rj j₀) (y : Q) :
    let w := j₀ :: w'
    let M := (w.map Rj).sum + (u.map Rj).sum - ℓ
    h.normWordWeight (w ++ u) y *
        g ⟨h.wordBranch (w ++ u) y, ℓ, by
          dsimp only [w]
          rw [List.cons_append]
          have hmem := h.wordBranch_mem (j₀ :: (w' ++ u)) y
          rw [wordPiece_cons] at hmem
          rwa [hRj_eq j₀ _ hmem.1]⟩ ≤
      (towerTransferOp h hRj1 hRj_eq)^[M] g (YoungTower.baseIncl hR y) := by
  let P_op := towerTransferOp h hRj1 hRj_eq
  have hword_full : ∀ (v : List J), ∀ {f₀ : YoungTower Rbar → ℝ} {Af Bf : ℝ},
      HasWeightedBounds θ₀ f₀ Af Bf → (∀ p, 0 ≤ f₀ p) → ∀ z : Q,
        h.normWordWeight v z * f₀ (YoungTower.baseIncl hR (h.wordBranch v z)) ≤
          P_op^[(v.map Rj).sum] f₀ (YoungTower.baseIncl hR z) := by
    intro v; induction v with
    | nil => intro f₀ _ _ _ _ z; simp
    | cons a v ih =>
      intro f₀ Af Bf hf₀ hf₀0 z
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_comm (Rj a) (v.map Rj).sum, Function.iterate_add_apply]
      have hwb_a := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hf₀ (Rj a)).2
      have hnn_a := towerTransferOp_iterate_nonneg h hRj1 hRj_eq (Rj a) hf₀0
      have h1 := ih hwb_a hnn_a z
      have h2 := h.single_part_lower_bound hR hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hf₀ hf₀0 a
        (l := 0) (hRj1 a) (h.wordBranch v z)
      simp only [Nat.sub_zero] at h2
      calc h.normWordWeight (a :: v) z * f₀ (YoungTower.baseIncl hR (h.wordBranch (a :: v) z))
          = h.normWordWeight v z *
              (h.normWeight a (h.wordBranch v z) *
                f₀ (YoungTower.baseIncl hR (h.inverseBranch a (h.wordBranch v z)))) := by
            rw [h.normWordWeight_cons, wordBranch_cons]; ring
        _ ≤ h.normWordWeight v z * P_op^[Rj a] f₀ (YoungTower.baseIncl hR (h.wordBranch v z)) :=
            mul_le_mul_of_nonneg_left h2 (h.normWordWeight_pos v z).le
        _ ≤ P_op^[(v.map Rj).sum] (P_op^[Rj a] f₀) (YoungTower.baseIncl hR z) := h1
  dsimp only
  set v_tail := w' ++ u
  have hM_eq : ((j₀ :: w').map Rj).sum + (u.map Rj).sum - ℓ =
      (v_tail.map Rj).sum + (Rj j₀ - ℓ) := by
    simp only [v_tail, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    omega
  rw [hM_eq, Function.iterate_add_apply]
  have hwb_part := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hg
    (Rj j₀ - ℓ)).2
  have hnn_part := towerTransferOp_iterate_nonneg h hRj1 hRj_eq (Rj j₀ - ℓ) hg0
  have h1 := hword_full v_tail hwb_part hnn_part y
  have h2 := h.single_part_lower_bound hR hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hg hg0 j₀ hℓ
    (h.wordBranch v_tail y)
  calc h.normWordWeight ((j₀ :: w') ++ u) y *
          g ⟨h.wordBranch ((j₀ :: w') ++ u) y, ℓ, _⟩
      = h.normWordWeight v_tail y *
          (h.normWeight j₀ (h.wordBranch v_tail y) *
            g ⟨h.inverseBranch j₀ (h.wordBranch v_tail y), ℓ, by
              rwa [hRj_eq j₀ _ (h.inverseBranch_mem j₀ _)]⟩) := by
        simp only [v_tail, List.cons_append, h.normWordWeight_cons, wordBranch_cons]; ring
    _ ≤ h.normWordWeight v_tail y *
          P_op^[Rj j₀ - ℓ] g (YoungTower.baseIncl hR (h.wordBranch v_tail y)) :=
        mul_le_mul_of_nonneg_left h2 (h.normWordWeight_pos v_tail y).le
    _ ≤ P_op^[(v_tail.map Rj).sum] (P_op^[Rj j₀ - ℓ] g) (YoungTower.baseIncl hR y) := h1

/-! ### Section 2: `fewOp` / `manyFrozen` Decomposition and `N`-Step Lasota–Yorke Inequality -/

private noncomputable def fewOp (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) :
    ℕ → ℕ → (YoungTower Rbar → ℝ) → Q → ℝ
  | 0, _, _, _ => 0
  | r + 1, k, φ, x =>
    if hk0 : k = 0 then 0 else
    ∑' j : J, h.normWeight j x *
      (if hlt : Rj j < k then
        h.fewOp hRj1 hRj_eq r (k - Rj j) φ (h.inverseBranch j x)
      else
        φ ⟨h.inverseBranch j x, Rj j - k, by
          rw [hRj_eq j _ (h.inverseBranch_mem j x)]; have := hRj1 j; omega⟩)

private noncomputable def manyFrozen (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hR : ∀ y, 1 ≤ Rbar y) {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) :
    ℕ → ℕ → (YoungTower Rbar → ℝ) → Q → Q → ℝ
  | 0, k, φ, _, z => (towerTransferOp h hRj1 hRj_eq)^[k] φ (YoungTower.baseIncl hR z)
  | r + 1, k, φ, x, z =>
    ∑' j : J, h.normWeight j x *
      (if Rj j < k then
        h.manyFrozen hR hRj1 hRj_eq r (k - Rj j) φ (h.inverseBranch j x) (h.inverseBranch j z)
      else 0)

private noncomputable def fewConst (M₂ θ₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => Real.exp θ₀ * M₂ * (1 + fewConst M₂ θ₀ r)

private lemma fewConst_nonneg {M₂ : ℝ} (hM₂ : 0 ≤ M₂) (θ₀ : ℝ) : ∀ r : ℕ, 0 ≤ fewConst M₂ θ₀ r
  | 0 => le_rfl
  | r + 1 => mul_nonneg (mul_nonneg (Real.exp_pos _).le hM₂)
      (add_nonneg zero_le_one (fewConst_nonneg hM₂ θ₀ r))

private lemma fewOp_bound_only (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₂ : ℝ}
    (hθ₀ : 0 < θ₀) (hM₂0 : 0 ≤ M₂)
    (hM₂_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₂)
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) :
    ∀ (r : ℕ) {k : ℕ} (_hk : 1 ≤ k) (x : Q),
      (r = 0 ∨ Summable (fun j : J ↦ h.normWeight j x *
        (if hlt : Rj j < k then h.fewOp hRj1 hRj_eq (r - 1) (k - Rj j) φ (h.inverseBranch j x)
        else φ ⟨h.inverseBranch j x, Rj j - k, by
          rw [hRj_eq j _ (h.inverseBranch_mem j x)]; omega⟩))) ∧
        |h.fewOp hRj1 hRj_eq r k φ x| ≤ fewConst M₂ θ₀ r * Real.exp (-θ₀ * (k : ℝ)) * A
  | 0, _, _, _ => ⟨Or.inl rfl, by simp [fewOp, fewConst]⟩
  | r + 1, k, _hk, x => by
    have hfew_bound : ∀ j : J,
        |h.normWeight j x * (if hlt : Rj j < k then
          h.fewOp hRj1 hRj_eq r (k - Rj j) φ (h.inverseBranch j x)
        else φ ⟨h.inverseBranch j x, Rj j - k, by
          rw [hRj_eq j _ (h.inverseBranch_mem j x)]; omega⟩)| ≤
        (Real.exp θ₀ * (1 + fewConst M₂ θ₀ r) * Real.exp (-θ₀ * (k : ℝ)) * A) *
          (h.normWeight j x * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) := fun j ↦ by
      rw [abs_mul, abs_of_pos (h.normWeight_pos j x)]
      have hj1 := hRj1 j
      split_ifs with hlt
      · have hih := (h.fewOp_bound_only hRj1 hRj_eq hθ₀ hM₂0 hM₂_bound hφ r
          (k := k - Rj j) (by omega) (h.inverseBranch j x)).2
        have hexp_le : Real.exp (-θ₀ * ((k - Rj j : ℕ) : ℝ)) ≤
            Real.exp θ₀ * Real.exp (-θ₀ * (k : ℝ)) *
              Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, Nat.cast_sub hlt.le, Nat.cast_sub hj1, Nat.cast_one]
          refine Real.exp_le_exp.mpr ?_
          have : 0 ≤ θ₀ * ((Rj j : ℝ) - 1) :=
            mul_nonneg hθ₀.le (sub_nonneg.mpr (by exact_mod_cast hj1))
          linarith
        calc h.normWeight j x * |h.fewOp hRj1 hRj_eq r (k - Rj j) φ (h.inverseBranch j x)|
            ≤ h.normWeight j x * (fewConst M₂ θ₀ r * Real.exp (-θ₀ * ((k - Rj j : ℕ) : ℝ)) * A) :=
              mul_le_mul_of_nonneg_left hih (h.normWeight_pos j x).le
          _ ≤ h.normWeight j x * (fewConst M₂ θ₀ r *
                (Real.exp θ₀ * Real.exp (-θ₀ * (k : ℝ)) *
                  Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) * A) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le (fewConst_nonneg hM₂0 θ₀ r)) hφ.1)
                (h.normWeight_pos j x).le
          _ ≤ (Real.exp θ₀ * (1 + fewConst M₂ θ₀ r) * Real.exp (-θ₀ * (k : ℝ)) * A) *
                (h.normWeight j x * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) := by
              have hw0 : 0 ≤ h.normWeight j x * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ)) *
                  Real.exp θ₀ * Real.exp (-θ₀ * (k : ℝ)) * A := by
                have := (h.normWeight_pos j x).le; have := hφ.1; positivity
              nlinarith
      · have hk_le : k ≤ Rj j := not_lt.mp hlt
        have hexp_le : Real.exp (θ₀ * ((Rj j - k : ℕ) : ℝ)) ≤
            Real.exp θ₀ * Real.exp (-θ₀ * (k : ℝ)) *
              Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, Nat.cast_sub hk_le, Nat.cast_sub hj1, Nat.cast_one]
          refine Real.exp_le_exp.mpr ?_
          have : 0 ≤ θ₀ * ((Rj j : ℝ) - 1) :=
            mul_nonneg hθ₀.le (sub_nonneg.mpr (by exact_mod_cast hj1))
          linarith
        calc h.normWeight j x * |φ ⟨h.inverseBranch j x, Rj j - k, _⟩|
            ≤ h.normWeight j x * (A * Real.exp (θ₀ * ((Rj j - k : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left (hφ.2.2.1 _) (h.normWeight_pos j x).le
          _ ≤ h.normWeight j x * (A * (Real.exp θ₀ * Real.exp (-θ₀ * (k : ℝ)) *
                Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hφ.1)
                (h.normWeight_pos j x).le
          _ ≤ (Real.exp θ₀ * (1 + fewConst M₂ θ₀ r) * Real.exp (-θ₀ * (k : ℝ)) * A) *
                (h.normWeight j x * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) := by
              have hf0 := fewConst_nonneg hM₂0 θ₀ r
              have hw0 : 0 ≤ h.normWeight j x * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ)) *
                  Real.exp θ₀ * Real.exp (-θ₀ * (k : ℝ)) * A := by
                have := (h.normWeight_pos j x).le; have := hφ.1; positivity
              nlinarith
    have hfew_sum : Summable (fun j : J ↦ h.normWeight j x *
        (if hlt : Rj j < k then h.fewOp hRj1 hRj_eq r (k - Rj j) φ (h.inverseBranch j x)
        else φ ⟨h.inverseBranch j x, Rj j - k, by
          rw [hRj_eq j _ (h.inverseBranch_mem j x)]; omega⟩)) :=
      Summable.of_norm_bounded ((hM₂_bound x).1.mul_left _) fun j ↦ by
        simpa [Real.norm_eq_abs] using hfew_bound j
    refine ⟨Or.inr hfew_sum, ?_⟩
    have hk0 : k ≠ 0 := by omega
    dsimp only [fewOp]; simp only [hk0, ↓reduceDIte]
    calc |∑' j : J, _| ≤ ∑' j : J, |h.normWeight j x * _| := abs_tsum_le_tsum_abs hfew_sum
      _ ≤ ∑' j : J, (Real.exp θ₀ * (1 + fewConst M₂ θ₀ r) * Real.exp (-θ₀ * (k : ℝ)) * A) *
            (h.normWeight j x * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
          hfew_sum.abs.tsum_le_tsum hfew_bound ((hM₂_bound x).1.mul_left _)
      _ = (Real.exp θ₀ * (1 + fewConst M₂ θ₀ r) * Real.exp (-θ₀ * (k : ℝ)) * A) *
            ∑' j : J, h.normWeight j x * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ)) := tsum_mul_left
      _ ≤ (Real.exp θ₀ * (1 + fewConst M₂ θ₀ r) * Real.exp (-θ₀ * (k : ℝ)) * A) * M₂ :=
          mul_le_mul_of_nonneg_left (hM₂_bound x).2
            (by have := fewConst_nonneg hM₂0 θ₀ r; have := hφ.1; positivity)
      _ = fewConst M₂ θ₀ (r + 1) * Real.exp (-θ₀ * (k : ℝ)) * A := by dsimp [fewConst]; ring

private lemma manyFrozen_estimates (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hR : ∀ y, 1 ≤ Rbar y) {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₁ M₂ : ℝ}
    (hθ₀ : 0 < θ₀) (hM₁ : 1 ≤ M₁) (hM₁_le : M₁ ≤ M₂) (hβM₁ : β₁ * M₁ < 1)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    (hM₂_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₂)
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) :
    let CV := 1 + M₁ / (1 - Real.exp (-θ₀))
    let α₁ := max (Real.exp (-θ₀)) (β₁ * M₁)
    let KB := (h.normWeightLip * M₁ * CV) / (1 - α₁)
    let D₁ := Real.exp (h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip)
    ∀ (r : ℕ) {k : ℕ} (_hk : 1 ≤ k) (x z₁ z₂ : Q),
      |h.manyFrozen hR hRj1 hRj_eq r k φ x z₁| ≤
        D₁ ^ r * (towerTransferOp h hRj1 hRj_eq)^[k] (fun q ↦ |φ q|)
          (YoungTower.baseIncl hR z₁) ∧
      |h.manyFrozen hR hRj1 hRj_eq r k φ x z₁ - h.manyFrozen hR hRj1 hRj_eq r k φ x z₂| ≤
        β₁ ^ r * (B + KB * A) * dist z₁ z₂ ∧
      (towerTransferOp h hRj1 hRj_eq)^[k] φ (YoungTower.baseIncl hR x) =
        h.fewOp hRj1 hRj_eq r k φ x + h.manyFrozen hR hRj1 hRj_eq r k φ x x := by
  set CV : ℝ := 1 + M₁ / (1 - Real.exp (-θ₀))
  set α₁ : ℝ := max (Real.exp (-θ₀)) (β₁ * M₁)
  set KB : ℝ := (h.normWeightLip * M₁ * CV) / (1 - α₁)
  set D₁ : ℝ := Real.exp (h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip)
  have hD₁_pos : 0 < D₁ := Real.exp_pos _
  have hM₂0 : 0 ≤ M₂ := le_trans zero_le_one (hM₁.trans hM₁_le)
  have hratio_w : ∀ (j : J) (u v : Q), h.normWeight j u ≤ D₁ * h.normWeight j v := fun j u v ↦ by
    have hlog := (abs_le.mp (h.abs_log_normWeight_sub_le j u v)).2
    have hL0 : 0 ≤ h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip := by
      have := h.jacFun_spec.2.1; have := h.invDensityLip_nonneg; have := h.beta_pos.le; positivity
    have hle := mul_le_of_le_one_right hL0 (h.dist_le_one u v)
    calc h.normWeight j u = Real.exp (Real.log (h.normWeight j u)) :=
          (Real.exp_log (h.normWeight_pos j u)).symm
      _ ≤ Real.exp ((h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip) +
            Real.log (h.normWeight j v)) := Real.exp_le_exp.mpr (by linarith)
      _ = D₁ * h.normWeight j v := by rw [Real.exp_add, Real.exp_log (h.normWeight_pos j v)]
  dsimp only
  intro r; induction r with
  | zero =>
    intro k _ x z₁ z₂
    obtain ⟨habs_k, hwb_k⟩ := h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ k
    refine ⟨by simpa [manyFrozen] using habs_k (YoungTower.baseIncl hR z₁), ?_,
      by simp [fewOp, manyFrozen]⟩
    have hlip := hwb_k.2.2.2 (YoungTower.baseIncl hR z₁) (YoungTower.baseIncl hR z₂) rfl
    simp only [YoungTower.level_baseIncl, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
      YoungTower.baseProj_baseIncl] at hlip
    have hα_le : α₁ ^ k ≤ 1 := pow_le_one₀
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).le
      (max_lt (Real.exp_lt_one_iff.mpr (by linarith)) hβM₁).le
    refine hlip.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    rw [pow_zero, one_mul]; nlinarith [hφ.2.1]
  | succ r ih =>
    intro k hk x z₁ z₂
    have hmany_dom : ∀ z : Q, ∀ j : J,
        |h.normWeight j x * (if Rj j < k then
          h.manyFrozen hR hRj1 hRj_eq r (k - Rj j) φ (h.inverseBranch j x) (h.inverseBranch j z)
        else 0)| ≤
        D₁ ^ (r + 1) * (h.normWeight j z *
          (if hlt : Rj j < k then
            (towerTransferOp h hRj1 hRj_eq)^[k - Rj j] (fun q ↦ |φ q|)
              (YoungTower.baseIncl hR (h.inverseBranch j z))
          else |φ ⟨h.inverseBranch j z, Rj j - k, by
            rw [hRj_eq j _ (h.inverseBranch_mem j z)]; omega⟩|)) := fun z j ↦ by
      rw [abs_mul, abs_of_pos (h.normWeight_pos j x)]
      split_ifs with hlt
      · have hih_m := (ih (k := k - Rj j) (by omega) (h.inverseBranch j x)
          (h.inverseBranch j z) z).1
        calc h.normWeight j x *
                |h.manyFrozen hR hRj1 hRj_eq r (k - Rj j) φ
                  (h.inverseBranch j x) (h.inverseBranch j z)|
            ≤ (D₁ * h.normWeight j z) *
                (D₁ ^ r * (towerTransferOp h hRj1 hRj_eq)^[k - Rj j] (fun q ↦ |φ q|)
                  (YoungTower.baseIncl hR (h.inverseBranch j z))) :=
              mul_le_mul (hratio_w j x z) hih_m (abs_nonneg _)
                (mul_nonneg hD₁_pos.le (h.normWeight_pos j z).le)
          _ = D₁ ^ (r + 1) * (h.normWeight j z *
                (towerTransferOp h hRj1 hRj_eq)^[k - Rj j] (fun q ↦ |φ q|)
                  (YoungTower.baseIncl hR (h.inverseBranch j z))) := by rw [pow_succ']; ring
      · rw [abs_zero, mul_zero]
        exact mul_nonneg (pow_nonneg hD₁_pos.le _)
          (mul_nonneg (h.normWeight_pos j z).le (abs_nonneg _))
    have hren_abs_sum : ∀ z : Q, Summable (fun j : J ↦ h.normWeight j z *
        (if hlt : Rj j < k then
          (towerTransferOp h hRj1 hRj_eq)^[k - Rj j] (fun q ↦ |φ q|)
            (YoungTower.baseIncl hR (h.inverseBranch j z))
        else |φ ⟨h.inverseBranch j z, Rj j - k, by
          rw [hRj_eq j _ (h.inverseBranch_mem j z)]; omega⟩|)) := fun z ↦ by
      have hwb_km1 := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ.abs
        (k - 1)).2
      refine (summable_branch_of_weightedBound h hRj1 hRj_eq (fun q ↦ (hM₁_bound q).1)
        hwb_km1.2.2.1 z).congr fun j ↦ congrArg (h.normWeight j z * ·) ?_
      split_ifs with hlt
      · have hle : (towerBranchTop h hRj1 hRj_eq j z).level ≤ k - 1 := by
          rw [towerBranchTop_level]; omega
        rw [h.towerTransferOp_iterate_of_level_le hR hRj1 hRj_eq _ hle]
        have hsub : (k - 1) - (towerBranchTop h hRj1 hRj_eq j z).level = k - Rj j := by
          rw [towerBranchTop_level]; have := hRj1 j; omega
        rw [hsub, towerBranchTop_baseProj]
      · have hle : k - 1 ≤ (towerBranchTop h hRj1 hRj_eq j z).level := by
          rw [towerBranchTop_level]; omega
        rw [h.towerTransferOp_iterate_of_le_level hRj1 hRj_eq _ hle]
        refine congrArg (fun p ↦ |φ p|) (YoungTower.ext
          (towerBranchTop_baseProj h hRj1 hRj_eq j z) ?_)
        simp only [towerBranchTop_level]; have := hRj1 j; omega
    have hmany_sum : ∀ z : Q, Summable (fun j : J ↦ h.normWeight j x *
        (if Rj j < k then
          h.manyFrozen hR hRj1 hRj_eq r (k - Rj j) φ (h.inverseBranch j x) (h.inverseBranch j z)
        else 0)) := fun z ↦
      Summable.of_norm_bounded ((hren_abs_sum z).mul_left (D₁ ^ (r + 1))) fun j ↦ by
        simpa [Real.norm_eq_abs] using hmany_dom z j
    have hmany_est : |h.manyFrozen hR hRj1 hRj_eq (r + 1) k φ x z₁| ≤
        D₁ ^ (r + 1) * (towerTransferOp h hRj1 hRj_eq)^[k] (fun q ↦ |φ q|)
          (YoungTower.baseIncl hR z₁) := by
      dsimp only [manyFrozen]
      calc |∑' j : J, _| ≤ ∑' j : J, |h.normWeight j x * _| := abs_tsum_le_tsum_abs (hmany_sum z₁)
        _ ≤ ∑' j : J, D₁ ^ (r + 1) * (h.normWeight j z₁ * _) :=
            (hmany_sum z₁).abs.tsum_le_tsum (hmany_dom z₁)
              ((hren_abs_sum z₁).mul_left (D₁ ^ (r + 1)))
        _ = D₁ ^ (r + 1) * (towerTransferOp h hRj1 hRj_eq)^[k] (fun q ↦ |φ q|)
              (YoungTower.baseIncl hR z₁) := by
            rw [tsum_mul_left,
              ← h.towerTransferOp_iterate_renewal hR hRj1 hRj_eq (fun q ↦ |φ q|) hk z₁]
    have hmany_lip : |h.manyFrozen hR hRj1 hRj_eq (r + 1) k φ x z₁ -
        h.manyFrozen hR hRj1 hRj_eq (r + 1) k φ x z₂| ≤
        β₁ ^ (r + 1) * (B + KB * A) * dist z₁ z₂ := by
      dsimp only [manyFrozen]
      rw [← (hmany_sum z₁).tsum_sub (hmany_sum z₂)]
      have hterm_lip : ∀ j : J,
          |h.normWeight j x * (if Rj j < k then
              h.manyFrozen hR hRj1 hRj_eq r (k - Rj j) φ
                (h.inverseBranch j x) (h.inverseBranch j z₁) else 0) -
            h.normWeight j x * (if Rj j < k then
              h.manyFrozen hR hRj1 hRj_eq r (k - Rj j) φ
                (h.inverseBranch j x) (h.inverseBranch j z₂) else 0)| ≤
          (β₁ ^ (r + 1) * (B + KB * A) * dist z₁ z₂) * h.normWeight j x := fun j ↦ by
        rw [← mul_sub, abs_mul, abs_of_pos (h.normWeight_pos j x)]
        split_ifs with hlt
        · have hih_l := (ih (k := k - Rj j) (by omega) (h.inverseBranch j x)
            (h.inverseBranch j z₁) (h.inverseBranch j z₂)).2.1
          rw [h.dist_inverseBranch j z₁ z₂] at hih_l
          calc h.normWeight j x * _
              ≤ h.normWeight j x * (β₁ ^ r * (B + KB * A) * (β₁ * dist z₁ z₂)) :=
                mul_le_mul_of_nonneg_left hih_l (h.normWeight_pos j x).le
            _ = (β₁ ^ (r + 1) * (B + KB * A) * dist z₁ z₂) * h.normWeight j x := by
                rw [pow_succ']; ring
        · rw [sub_zero, abs_zero, mul_zero]
          have hCV0 : 0 ≤ CV := le_trans zero_le_one
            (le_add_of_nonneg_right (div_nonneg (by positivity)
              (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le))
          have hKB0 : 0 ≤ KB := div_nonneg
            (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by positivity)) hCV0)
            (sub_pos.mpr (max_lt (Real.exp_lt_one_iff.mpr (by linarith)) hβM₁)).le
          have := h.beta_pos.le; have := hφ.1; have := hφ.2.1; have := (h.normWeight_pos j x).le
          positivity
      calc |∑' j : J, _| ≤ ∑' j : J, |_| :=
            abs_tsum_le_tsum_abs ((hmany_sum z₁).sub (hmany_sum z₂))
        _ ≤ ∑' j : J, (β₁ ^ (r + 1) * (B + KB * A) * dist z₁ z₂) * h.normWeight j x :=
            ((hmany_sum z₁).sub (hmany_sum z₂)).abs.tsum_le_tsum hterm_lip
              ((h.summable_normWeight x).mul_left _)
        _ = β₁ ^ (r + 1) * (B + KB * A) * dist z₁ z₂ := by
            rw [tsum_mul_left, h.tsum_normWeight x, mul_one]
    have hfew_sum :=
      ((h.fewOp_bound_only hRj1 hRj_eq hθ₀ hM₂0 hM₂_bound hφ (r + 1) hk x).1).resolve_left
        (Nat.succ_ne_zero r)
    simp only [Nat.add_sub_cancel] at hfew_sum
    refine ⟨hmany_est, hmany_lip, ?_⟩
    have hk0 : k ≠ 0 := by omega
    dsimp only [fewOp, manyFrozen]; simp only [hk0, ↓reduceDIte]
    rw [← hfew_sum.tsum_add (hmany_sum x), h.towerTransferOp_iterate_renewal hR hRj1 hRj_eq φ hk x]
    refine tsum_congr fun j ↦ ?_
    rw [← mul_add]; congr 1
    split_ifs with hlt
    · exact (ih (k := k - Rj j) (by omega) (h.inverseBranch j x) x x).2.2
    · exact (add_zero _).symm

private lemma integral_baseIncl_le_tower (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hint_2θ₀ : Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar))
    {g : YoungTower Rbar → ℝ} {A B : ℝ} (hg : HasWeightedBounds θ₀ g A B) (hg0 : ∀ p, 0 ≤ g p) :
    ∫ z, g (YoungTower.baseIncl hR z) ∂νbar ≤
      (∫ y, (Rbar y : ℝ) ∂νbar) * ∫ p, g p ∂(YoungTower.measure νbar Rbar) := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let μΔ := YoungTower.measure νbar Rbar
  set ZR : ℝ := ∫ y, (Rbar y : ℝ) ∂νbar
  have hZR_pos : 0 < ZR :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _y, (1 : ℝ) ∂νbar).trans_le
      (integral_mono (integrable_const 1) hInt fun y ↦ by exact_mod_cast hR y)
  have hg_int : Integrable g μΔ := hg.integrable hRm hθ₀ hint_2θ₀
  have hbase_int : Integrable (fun z ↦ g (YoungTower.baseIncl hR z)) νbar :=
    Integrable.of_bound
      ((hg.measurable hRm).comp (YoungTower.measurable_baseIncl hR)).aestronglyMeasurable A
      (ae_of_all _ fun z ↦ by
        have hb := hg.2.2.1 (YoungTower.baseIncl hR z)
        simpa [Real.norm_eq_abs] using hb)
  have hlin_le : ∫⁻ z, ENNReal.ofReal (g (YoungTower.baseIncl hR z)) ∂νbar ≤
      ENNReal.ofReal ZR * ∫⁻ p, ENNReal.ofReal (g p) ∂μΔ := by
    dsimp only [μΔ]
    rw [YoungTower.measure_def, lintegral_smul_measure, smul_eq_mul]
    have hZR_lin : ∫⁻ y, (Rbar y : ℝ≥0∞) ∂νbar = ENNReal.ofReal ZR := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
      simp [ENNReal.ofReal_natCast]
    rw [hZR_lin, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hZR_pos).ne' ENNReal.ofReal_ne_top, one_mul,
      lintegral_rawMeasure_eq νbar hRm (g := fun p ↦ ENNReal.ofReal (g p))
        (ENNReal.measurable_ofReal.comp (hg.measurable hRm))]
    refine le_trans ?_ (le_tsum _ 0)
    have huniv : { x : Q | 0 < Rbar x } = Set.univ :=
      Set.ext fun x ↦ by simp [Nat.lt_of_lt_of_le zero_lt_one (hR x)]
    rw [huniv, Measure.restrict_univ]
    refine le_of_eq (lintegral_congr fun z ↦ ?_)
    have hz0 : 0 < Rbar z := hR z
    simp only [hz0, ↓reduceDIte]
    exact congrArg (ENNReal.ofReal ∘ g) (YoungTower.ext rfl rfl).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hbase_int (ae_of_all _ fun z ↦ hg0 _),
    ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg0),
    ← ENNReal.ofReal_mul hZR_pos.le] at hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hZR_pos.le (integral_nonneg hg0))).mp hlin_le

private lemma exists_pow_le_of_lt_one {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ n : ℕ, α ^ n ≤ ε := by
  rcases Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).eventually (gt_mem_nhds hε)) with ⟨n, hn⟩
  exact ⟨n, (hn n le_rfl).le⟩

private lemma exists_lasota_yorke_one_block (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {θ₀ M₁ M₂ : ℝ} (hθ₀ : 0 < θ₀) (hM₁ : 1 ≤ M₁) (hM₁_le : M₁ ≤ M₂) (hβM₁ : β₁ * M₁ < 1)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    (hM₂_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₂)
    (hint_2θ₀ : Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar)) :
    ∃ (δB CL : ℝ) (N : ℕ), 0 < δB ∧ δB ≤ 1 ∧ 0 < CL ∧ 1 ≤ N ∧
      ∀ {φ : YoungTower Rbar → ℝ} {A B : ℝ}, HasWeightedBounds θ₀ φ A B →
        ∃ A₁ B₁ : ℝ,
          HasWeightedBounds θ₀ ((towerTransferOp h hRj1 hRj_eq)^[N] φ) A₁ B₁ ∧
            A₁ + δB * B₁ ≤
              (1 / 2 : ℝ) * (A + δB * B) + CL * ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  set CV : ℝ := 1 + M₁ / (1 - Real.exp (-θ₀))
  have hCV_pos : 0 < CV := by
    have := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ₀)); positivity
  set α₁ : ℝ := max (Real.exp (-θ₀)) (β₁ * M₁)
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hα₁_lt1 : α₁ < 1 := max_lt (Real.exp_lt_one_iff.mpr (by linarith)) hβM₁
  set KB : ℝ := (h.normWeightLip * M₁ * CV) / (1 - α₁)
  have hKB0 : 0 ≤ KB := div_nonneg
    (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by positivity)) hCV_pos.le)
    (sub_pos.mpr hα₁_lt1).le
  set δB : ℝ := min 1 (1 / (8 * (KB + 1)))
  have hδB_pos : 0 < δB := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
  have hδB_KB : δB * KB ≤ 1 / 8 := calc
    δB * KB ≤ (1 / (8 * (KB + 1))) * (KB + 1) :=
      mul_le_mul (min_le_right _ _) (by linarith) hKB0 (by positivity)
    _ = 1 / 8 := by field_simp [show (KB + 1 : ℝ) ≠ 0 by positivity]
  obtain ⟨r₁, hr₁⟩ := exists_pow_le_of_lt_one h.beta_pos.le h.beta_lt_one
    (show 0 < min (δB / 4) (1 / (16 * (KB + 1))) by positivity)
  have hr₁_δB : β₁ ^ r₁ ≤ δB / 4 := hr₁.trans (min_le_left _ _)
  have hr₁_KB : β₁ ^ r₁ * KB ≤ 1 / 16 := calc
    β₁ ^ r₁ * KB ≤ (1 / (16 * (KB + 1))) * (KB + 1) :=
      mul_le_mul (hr₁.trans (min_le_right _ _)) (by linarith) hKB0 (by positivity)
    _ = 1 / 16 := by field_simp [show (KB + 1 : ℝ) ≠ 0 by positivity]
  obtain ⟨L₀, hL₀⟩ := exists_pow_le_of_lt_one (Real.exp_pos (-θ₀)).le
    (Real.exp_lt_one_iff.mpr (by linarith)) (show 0 < 1 / (8 * CV) by positivity)
  have hL₀_CV : (Real.exp (-θ₀)) ^ L₀ * CV ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right hL₀ hCV_pos.le).trans_eq (by field_simp [hCV_pos.ne'])
  have hM₂0 : 0 ≤ M₂ := le_trans zero_le_one (hM₁.trans hM₁_le)
  obtain ⟨n_few, hn_few⟩ := exists_pow_le_of_lt_one (Real.exp_pos (-θ₀)).le
    (Real.exp_lt_one_iff.mpr (by linarith))
    (show 0 < 1 / (16 * (fewConst M₂ θ₀ r₁ + 1)) by have := fewConst_nonneg hM₂0 θ₀ r₁; positivity)
  obtain ⟨n_α, hn_α⟩ := exists_pow_le_of_lt_one hα₁_pos.le hα₁_lt1 (by norm_num : (0 : ℝ) < 1 / 4)
  set N : ℕ := L₀ + n_few + n_α + 1
  set D₁ : ℝ := Real.exp (h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip)
  set ZR : ℝ := ∫ y, (Rbar y : ℝ) ∂νbar
  have hZR_pos : 0 < ZR :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _y, (1 : ℝ) ∂νbar).trans_le
      (integral_mono (integrable_const 1) hInt fun y ↦ by exact_mod_cast hR y)
  set CL : ℝ := D₁ ^ r₁ * ZR
  have hCL_pos : 0 < CL := mul_pos (pow_pos (Real.exp_pos _) r₁) hZR_pos
  refine ⟨δB, CL, N, hδB_pos, min_le_left _ _, hCL_pos, by omega, fun {φ A B} hφ ↦ ?_⟩
  set I₁ : ℝ := ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar)
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  set A₁ : ℝ := (1 / 8 : ℝ) * A + (δB / 4) * B + CL * I₁
  set B₁ : ℝ := α₁ ^ N * B + KB * A
  have hwb_N := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ N).2
  refine ⟨A₁, B₁, ⟨by have := hφ.1; have := hφ.2.1; positivity, hwb_N.2.1, fun p ↦ ?_,
    hwb_N.2.2.2⟩, ?_⟩
  · by_cases hpL : L₀ ≤ p.level
    · by_cases hpN : N ≤ p.level
      · rw [h.towerTransferOp_iterate_of_le_level hRj1 hRj_eq φ hpN]
        have hsub : Real.exp (θ₀ * ((p.level - N : ℕ) : ℝ)) =
            (Real.exp (-θ₀)) ^ N * Real.exp (θ₀ * (p.level : ℝ)) := by
          rw [Nat.cast_sub hpN, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        have hCV_ge1 : 1 ≤ CV := le_add_of_nonneg_right
          (div_nonneg (by positivity)
            (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ₀))).le)
        have hpow_le : (Real.exp (-θ₀)) ^ N ≤ 1 / 8 :=
          ((pow_le_pow_of_le_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith)).le (by omega : L₀ ≤ N)).trans
            (le_mul_of_one_le_right (pow_nonneg (Real.exp_pos _).le _) hCV_ge1)).trans hL₀_CV
        calc |φ ⟨p.baseProj, p.level - N, _⟩|
            ≤ A * Real.exp (θ₀ * ((p.level - N : ℕ) : ℝ)) := hφ.2.2.1 _
          _ = (A * (Real.exp (-θ₀)) ^ N) * Real.exp (θ₀ * (p.level : ℝ)) := by rw [hsub]; ring
          _ ≤ A₁ * Real.exp (θ₀ * (p.level : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (by dsimp only [A₁]; nlinarith [hφ.1, hφ.2.1, hδB_pos.le, hCL_pos.le, hI₁_nn])
                (Real.exp_pos _).le
      · have hp_lt_N : p.level ≤ N := (not_le.mp hpN).le
        rw [h.towerTransferOp_iterate_of_level_le hR hRj1 hRj_eq φ hp_lt_N]
        have hwb_rem := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ
          (N - p.level)).2
        have hbase_le := hwb_rem.2.2.1 (YoungTower.baseIncl hR p.baseProj)
        simp only [YoungTower.level_baseIncl, Nat.cast_zero, mul_zero, Real.exp_zero,
          mul_one] at hbase_le
        have hexp_L₀ : CV ≤ (1 / 8 : ℝ) * Real.exp (θ₀ * (p.level : ℝ)) := by
          have h1 : (Real.exp (-θ₀)) ^ p.level * CV ≤ 1 / 8 :=
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (Real.exp_pos _).le
                (Real.exp_lt_one_iff.mpr (by linarith)).le hpL) hCV_pos.le).trans hL₀_CV
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (θ₀ * (p.level : ℝ))).le
          have hid : Real.exp (θ₀ * (p.level : ℝ)) * ((Real.exp (-θ₀)) ^ p.level * CV) = CV := by
            rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
            have : θ₀ * (p.level : ℝ) + (p.level : ℝ) * (-θ₀) = 0 := by ring
            rw [this, Real.exp_zero, one_mul]
          rw [hid] at h2; linarith
        calc |(towerTransferOp h hRj1 hRj_eq)^[N - p.level] φ
                (YoungTower.baseIncl hR p.baseProj)|
            ≤ CV * A := hbase_le
          _ ≤ ((1 / 8 : ℝ) * Real.exp (θ₀ * (p.level : ℝ))) * A :=
              mul_le_mul_of_nonneg_right hexp_L₀ hφ.1
          _ ≤ A₁ * Real.exp (θ₀ * (p.level : ℝ)) := by
              rw [mul_right_comm]
              exact mul_le_mul_of_nonneg_right
                (by dsimp only [A₁]; linarith [mul_nonneg hδB_pos.le hφ.2.1,
                  mul_nonneg hCL_pos.le hI₁_nn]) (Real.exp_pos _).le
    · have hp_lt : p.level < L₀ := not_le.mp hpL
      have hp_le_N : p.level ≤ N := by omega
      set k : ℕ := N - p.level
      have hk1 : 1 ≤ k := by omega
      have hkn_few : n_few ≤ k := by omega
      rw [h.towerTransferOp_iterate_of_level_le hR hRj1 hRj_eq φ hp_le_N]
      have hpt_z : ∀ z : Q, |(towerTransferOp h hRj1 hRj_eq)^[k] φ
          (YoungTower.baseIncl hR p.baseProj)| ≤
          ((1 / 8 : ℝ) * A + (δB / 4) * B) +
            D₁ ^ r₁ * (towerTransferOp h hRj1 hRj_eq)^[k] (fun q ↦ |φ q|)
              (YoungTower.baseIncl hR z) := fun z ↦ by
        have hf_est := (h.fewOp_bound_only hRj1 hRj_eq hθ₀ hM₂0 hM₂_bound hφ r₁ hk1
          p.baseProj).2
        obtain ⟨_, hm_lip, hsplit⟩ := h.manyFrozen_estimates hR hRj1 hRj_eq hθ₀ hM₁ hM₁_le hβM₁
          hM₁_bound hM₂_bound hφ r₁ hk1 p.baseProj p.baseProj z
        have hm_z := (h.manyFrozen_estimates hR hRj1 hRj_eq hθ₀ hM₁ hM₁_le hβM₁
          hM₁_bound hM₂_bound hφ r₁ hk1 p.baseProj z z).1
        have hfew_16 : fewConst M₂ θ₀ r₁ * Real.exp (-θ₀ * (k : ℝ)) ≤ 1 / 16 := by
          have hexp_k : Real.exp (-θ₀ * (k : ℝ)) ≤ (Real.exp (-θ₀)) ^ n_few := by
            rw [show -θ₀ * (k : ℝ) = (k : ℝ) * (-θ₀) by ring, Real.exp_nat_mul]
            exact pow_le_pow_of_le_one (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (by linarith)).le hkn_few
          calc fewConst M₂ θ₀ r₁ * Real.exp (-θ₀ * (k : ℝ))
              ≤ (fewConst M₂ θ₀ r₁ + 1) * (Real.exp (-θ₀)) ^ n_few :=
                mul_le_mul (by linarith) hexp_k (Real.exp_pos _).le
                  (by linarith [fewConst_nonneg hM₂0 θ₀ r₁])
            _ ≤ (fewConst M₂ θ₀ r₁ + 1) * (1 / (16 * (fewConst M₂ θ₀ r₁ + 1))) :=
                mul_le_mul_of_nonneg_left hn_few (by linarith [fewConst_nonneg hM₂0 θ₀ r₁])
            _ = 1 / 16 := by
                field_simp [show (fewConst M₂ θ₀ r₁ + 1 : ℝ) ≠ 0 by
                  linarith [fewConst_nonneg hM₂0 θ₀ r₁]]
        have hf_le : |h.fewOp hRj1 hRj_eq r₁ k φ p.baseProj| ≤ (1 / 16 : ℝ) * A :=
          hf_est.trans (mul_le_mul_of_nonneg_right hfew_16 hφ.1)
        have hml_le : |h.manyFrozen hR hRj1 hRj_eq r₁ k φ p.baseProj p.baseProj -
            h.manyFrozen hR hRj1 hRj_eq r₁ k φ p.baseProj z| ≤
            (δB / 4) * B + (1 / 16 : ℝ) * A := by
          have h1 := hm_lip.trans
            (mul_le_of_le_one_right
              (mul_nonneg (pow_nonneg h.beta_pos.le _) (add_nonneg hφ.2.1 (mul_nonneg hKB0 hφ.1)))
              (h.dist_le_one _ _))
          nlinarith [hφ.1, hφ.2.1, hr₁_δB, hr₁_KB]
        have htri1 := abs_add_le (h.fewOp hRj1 hRj_eq r₁ k φ p.baseProj)
          (h.manyFrozen hR hRj1 hRj_eq r₁ k φ p.baseProj p.baseProj)
        have htri2 := abs_sub_le (h.manyFrozen hR hRj1 hRj_eq r₁ k φ p.baseProj p.baseProj)
          (h.manyFrozen hR hRj1 hRj_eq r₁ k φ p.baseProj z) 0
        simp only [sub_zero] at htri2
        rw [hsplit]; linarith
      have hwb_k_abs := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound
        hφ.abs k).2
      have hg_int_base : Integrable (fun z ↦
          (towerTransferOp h hRj1 hRj_eq)^[k] (fun q ↦ |φ q|) (YoungTower.baseIncl hR z)) νbar :=
        Integrable.of_bound
          ((hwb_k_abs.measurable hRm).comp
            (YoungTower.measurable_baseIncl hR)).aestronglyMeasurable (CV * A)
          (ae_of_all _ fun z ↦ by
            simpa [Real.norm_eq_abs] using hwb_k_abs.2.2.1 (YoungTower.baseIncl hR z))
      have hint_ineq := integral_mono
        (f := fun _ : Q ↦ |(towerTransferOp h hRj1 hRj_eq)^[k] φ
          (YoungTower.baseIncl hR p.baseProj)|)
        (g := fun z : Q ↦ ((1 / 8 : ℝ) * A + (δB / 4) * B) +
          D₁ ^ r₁ * (towerTransferOp h hRj1 hRj_eq)^[k] (fun q ↦ |φ q|)
            (YoungTower.baseIncl hR z))
        (integrable_const _)
        ((integrable_const _).add (hg_int_base.const_mul (D₁ ^ r₁))) hpt_z
      rw [integral_const, probReal_univ, one_smul, integral_add (integrable_const _)
        (hg_int_base.const_mul _), integral_const, probReal_univ, one_smul,
        integral_const_mul] at hint_ineq
      have hbase_le := h.integral_baseIncl_le_tower hRm hR hInt hθ₀.le hint_2θ₀ hwb_k_abs
        (towerTransferOp_iterate_nonneg h hRj1 hRj_eq k fun _ ↦ abs_nonneg _)
      have hl1_contr := (h.integral_towerTransferOp_iterate_mul hRm hR hRj1 hRj_eq hθ₀ hM₁
        hβM₁ hM₁_bound hint_2θ₀ hφ.abs k).2
      simp only [abs_abs] at hl1_contr
      rw [integral_congr_ae (ae_of_all _ fun q ↦ abs_of_nonneg
        (towerTransferOp_iterate_nonneg h hRj1 hRj_eq k (fun _ ↦ abs_nonneg _) q))] at hl1_contr
      have hA₁_le : |(towerTransferOp h hRj1 hRj_eq)^[k] φ (YoungTower.baseIncl hR p.baseProj)| ≤
          A₁ := by
        dsimp only [A₁, CL, I₁]
        have := mul_le_mul_of_nonneg_left (hbase_le.trans
          (mul_le_mul_of_nonneg_left hl1_contr hZR_pos.le))
          (show 0 ≤ D₁ ^ r₁ from pow_nonneg (Real.exp_pos _).le r₁)
        linarith
      exact hA₁_le.trans (le_mul_of_one_le_right (by have := hφ.1; have := hφ.2.1; positivity)
        (Real.one_le_exp (by positivity)))
  · have hα_N : α₁ ^ N ≤ 1 / 4 :=
      (pow_le_pow_of_le_one hα₁_pos.le hα₁_lt1.le (by omega : n_α ≤ N)).trans hn_α
    have h1 : δB * (α₁ ^ N * B) ≤ (δB / 4) * B := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hα_N hδB_pos.le]) hφ.2.1
    have h2 : δB * (KB * A) ≤ (1 / 8 : ℝ) * A := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδB_KB hφ.1
    dsimp only [A₁, B₁]; rw [mul_add]; linarith [hφ.1, h1, h2]

/-- Multi-block Lasota–Yorke contraction inequality on weighted Lipschitz observables. -/
theorem exists_lasota_yorke_block (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {θ₀ M₁ M₂ : ℝ} (hθ₀ : 0 < θ₀) (hM₁ : 1 ≤ M₁) (hM₁_le : M₁ ≤ M₂) (hβM₁ : β₁ * M₁ < 1)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    (hM₂_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₂)
    (hint_2θ₀ : Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar)) :
    ∃ (δB CL : ℝ) (N : ℕ), 0 < δB ∧ δB ≤ 1 ∧ 0 < CL ∧ 1 ≤ N ∧
      ∀ {φ : YoungTower Rbar → ℝ} {A B : ℝ}, HasWeightedBounds θ₀ φ A B →
        ∀ m₁ : ℕ, 1 ≤ m₁ →
          ∃ A' B' : ℝ,
            HasWeightedBounds θ₀ ((towerTransferOp h hRj1 hRj_eq)^[m₁ * N] φ) A' B' ∧
              A' + δB * B' ≤
                (1 / 2 : ℝ) * (A + δB * B) +
                  (2 * CL) * ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
  obtain ⟨δB, CL, N, hδB_pos, hδB_le1, hCL_pos, hN1, hone_block⟩ :=
    h.exists_lasota_yorke_one_block hRm hR hInt hRj1 hRj_eq hθ₀ hM₁ hM₁_le hβM₁
      hM₁_bound hM₂_bound hint_2θ₀
  refine ⟨δB, CL, N, hδB_pos, hδB_le1, hCL_pos, hN1, fun {φ A B} hφ m₁ hm₁ ↦ ?_⟩
  have hind : ∀ j : ℕ, 1 ≤ j →
      ∃ Aj Bj : ℝ,
        HasWeightedBounds θ₀ ((towerTransferOp h hRj1 hRj_eq)^[j * N] φ) Aj Bj ∧
          Aj + δB * Bj ≤
            (1 / 2 : ℝ) ^ j * (A + δB * B) +
              (2 - (1 / 2 : ℝ) ^ (j - 1)) * CL *
                ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
    intro j; induction j with
    | zero => intro hj; omega
    | succ j ih =>
      intro _
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · obtain ⟨A₁, B₁, hwb₁, hle₁⟩ := hone_block hφ
        exact ⟨A₁, B₁, by simpa using hwb₁, by norm_num; linarith [hle₁]⟩
      · obtain ⟨Aj, Bj, hwb_j, hle_j⟩ := ih hj_pos
        obtain ⟨A', B', hwb', hle'⟩ := hone_block hwb_j
        rw [show (j + 1) * N = N + j * N by ring, Function.iterate_add_apply]
        have hl1_j := (h.integral_towerTransferOp_iterate_mul hRm hR hRj1 hRj_eq hθ₀ hM₁ hβM₁
          hM₁_bound hint_2θ₀ hφ (j * N)).2
        refine ⟨A', B', hwb', ?_⟩
        have hstep1 : A' + δB * B' ≤
            (1 / 2 : ℝ) * (Aj + δB * Bj) + CL * ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
          linarith [hle', mul_le_mul_of_nonneg_left hl1_j hCL_pos.le]
        have hpow_id : (1 / 2 : ℝ) * (2 - (1 / 2 : ℝ) ^ (j - 1)) + 1 =
            2 - (1 / 2 : ℝ) ^ j := by
          have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj_pos).symm
          conv_rhs => rw [hj_eq, pow_succ']
          ring
        set CI : ℝ := CL * ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar)
        calc A' + δB * B'
            ≤ (1 / 2 : ℝ) * (Aj + δB * Bj) + CI := hstep1
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (A + δB * B) +
                (2 - (1 / 2 : ℝ) ^ (j - 1)) * CI) + CI := by
              have : (2 - (1 / 2 : ℝ) ^ (j - 1)) * CL *
                  ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) =
                  (2 - (1 / 2 : ℝ) ^ (j - 1)) * CI := mul_assoc _ _ _
              linarith [hle_j]
          _ = (1 / 2 : ℝ) ^ (j + 1) * (A + δB * B) +
                ((1 / 2 : ℝ) * (2 - (1 / 2 : ℝ) ^ (j - 1)) + 1) * CI := by
              rw [pow_succ']; ring
          _ = (1 / 2 : ℝ) ^ (j + 1) * (A + δB * B) +
                (2 - (1 / 2 : ℝ) ^ (j + 1 - 1)) * CL *
                  ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
              rw [Nat.add_sub_cancel, hpow_id]; dsimp only [CI]; ring
  obtain ⟨Am, Bm, hwbm, hlem⟩ := hind m₁ hm₁
  refine ⟨Am, Bm, hwbm, hlem.trans ?_⟩
  have hpow_m₁ : (1 / 2 : ℝ) ^ m₁ ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm₁
  have h2_le : 2 - (1 / 2 : ℝ) ^ (m₁ - 1) ≤ 2 := by
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m₁ - 1)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right hpow_m₁ (add_nonneg hφ.1 (mul_nonneg hδB_pos.le hφ.2.1)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hCL_pos.le)
      (integral_nonneg fun p ↦ abs_nonneg (φ p)))


end IsFullBranchGibbsMarkov

end Dynamics

end
