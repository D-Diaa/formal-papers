module

public import PaperLib.Dynamics.YoungTower.BranchOperator
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# `C^2` Regularity of the Two-Parameter Tilted Transfer Operator Family

Constructs the general two-parameter tilted operator family `generalTiltedCLM` and `tiltedFamily`
on `WeightedHolder` over `BranchOperator` for observables satisfying Sinai–Bowen roof-envelope
bounds `|Φbar(g_j y)| ≤ C₀ * (Rj j + V y)`, and proves `C^2` Fréchet regularity on open balls
around `(0, 0)` under standard Lean axioms.

## Main declarations

- `Dynamics.IsFullBranchGibbsMarkov.IsPolyBranch`,
  `Dynamics.IsFullBranchGibbsMarkov.IsSinaiBowenObs`
- `Dynamics.IsFullBranchGibbsMarkov.generalBranchCLM`,
  `Dynamics.IsFullBranchGibbsMarkov.generalTiltedCLM`,
  `Dynamics.IsFullBranchGibbsMarkov.branchTwistedCLM`,
  `Dynamics.IsFullBranchGibbsMarkov.tiltedFinCLM`,
  `Dynamics.IsFullBranchGibbsMarkov.tiltedFamily`
- `Dynamics.IsFullBranchGibbsMarkov.summable_generalBranchCLM`,
  `Dynamics.IsFullBranchGibbsMarkov.hasFDerivAt_generalTiltedCLM`,
  `Dynamics.IsFullBranchGibbsMarkov.contDiffAt_two_tiltedFamily`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace Dynamics

section TiltedFamilyC2

private lemma hasFDerivAt_of_quad_bound_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hbound : ∀ d : E, ‖d‖ < r → ‖f (x + d) - f x - f' d‖ ≤ C * ‖d‖ ^ 2) :
    HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := min r (c / (C + 1))
  have hδ : 0 < δ := lt_min hr (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds x hδ] with x' hx'
  rw [Metric.mem_ball, dist_eq_norm] at hx'
  set d : E := x' - x
  have hx'_eq : x' = x + d := (add_sub_cancel x x').symm
  have hdr : ‖d‖ < r := hx'.trans_le (min_le_left _ _)
  have hdc : ‖d‖ ≤ c / (C + 1) := hx'.le.trans (min_le_right _ _)
  have h1 : C * ‖d‖ ≤ c := calc
    C * ‖d‖ ≤ (C + 1) * (c / (C + 1)) :=
      mul_le_mul (by linarith) hdc (norm_nonneg d) (by linarith)
    _ = c := mul_div_cancel₀ c (by linarith)
  rw [hx'_eq]
  calc ‖f (x + d) - f x - f' d‖ ≤ C * ‖d‖ ^ 2 := hbound d hdr
    _ = (C * ‖d‖) * ‖d‖ := by ring
    _ ≤ c * ‖d‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg d)

private lemma norm_le_tiltedRadius_bounds {ρ α δ₀ C₀ : ℝ} (hC₀ : 0 < C₀) {q : ℝ × ℝ}
    (hq : ‖q‖ ≤ tiltedRadius ρ α δ₀ C₀) :
    |q.1| ≤ tiltedRadius ρ α δ₀ C₀ ∧
      |q.1| * C₀ + |q.2| ≤ δ₀ / 4 ∧
      |q.1| * (C₀ + 1) ≤ α * (1 - ρ) / 8 := by
  have hq1 : |q.1| ≤ tiltedRadius ρ α δ₀ C₀ := (Real.norm_eq_abs q.1 ▸ norm_fst_le q).trans hq
  have hq2 : |q.2| ≤ tiltedRadius ρ α δ₀ C₀ := (Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans hq
  have hδ : |q.1| * C₀ + |q.2| ≤ δ₀ / 4 := by
    calc |q.1| * C₀ + |q.2|
      _ ≤ tiltedRadius ρ α δ₀ C₀ * (C₀ + 1) := by nlinarith [hC₀.le]
      _ ≤ (δ₀ / (4 * (C₀ + 1))) * (C₀ + 1) :=
          mul_le_mul_of_nonneg_right (tiltedRadius_le_delta _ _ _ _) (by positivity)
      _ = δ₀ / 4 := by field_simp [show (C₀ + 1 : ℝ) ≠ 0 by positivity]
  have hα_b : |q.1| * (C₀ + 1) ≤ α * (1 - ρ) / 8 := by
    calc |q.1| * (C₀ + 1)
      _ ≤ tiltedRadius ρ α δ₀ C₀ * (C₀ + 1) := mul_le_mul_of_nonneg_right hq1 (by positivity)
      _ ≤ (α * (1 - ρ) / (8 * (C₀ + 1))) * (C₀ + 1) :=
          mul_le_mul_of_nonneg_right (tiltedRadius_le_alpha _ _ _ _) (by positivity)
      _ = α * (1 - ρ) / 8 := by field_simp [show (C₀ + 1 : ℝ) ≠ 0 by positivity]
  exact ⟨hq1, hδ, hα_b⟩

private lemma absorb_prod_step {A R_val z κ K E V_exp D_pow : ℝ} {k m_deg : ℕ}
    (hkm : k ≤ m_deg) (hR1 : 1 ≤ R_val) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hV : 0 ≤ V_exp) (hD : 0 ≤ D_pow) (hK : 0 ≤ K)
    (habs : (R_val + z) ^ k * Real.exp (-κ * z) ≤ K * R_val ^ k) :
    A * ((R_val + z) ^ k * Real.exp (-κ * z)) * E * V_exp * D_pow ≤
      A * K * R_val ^ m_deg * E * V_exp * D_pow := by
  have hRk : R_val ^ k ≤ R_val ^ m_deg := pow_le_pow_right₀ hR1 hkm
  have h1 : (R_val + z) ^ k * Real.exp (-κ * z) ≤ K * R_val ^ m_deg :=
    habs.trans (mul_le_mul_of_nonneg_left hRk hK)
  calc A * ((R_val + z) ^ k * Real.exp (-κ * z)) * E * V_exp * D_pow
    _ ≤ A * (K * R_val ^ m_deg) * E * V_exp * D_pow :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hA) hE) hV) hD
    _ = A * K * R_val ^ m_deg * E * V_exp * D_pow := by ring

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

/-- Polynomial-in-`(Rj j + V y)` Hölder multiplier bounds on `GoodRoofSet`. -/
@[expose] def IsPolyBranch (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rbar : Q → ℕ) (Rj : J → ℕ) (ρ γ : ℝ)
    (μ : J → Q → ℝ) (d_deg : ℕ) (Aμ Lμ : ℝ) : Prop :=
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  0 ≤ Aμ ∧ 0 ≤ Lμ ∧
    (∀ (j : J) (y : S), |μ j (h.inverseBranch j y.1)| ≤
      Aμ * ((Rj j : ℝ) + V y.1) ^ d_deg) ∧
    (∀ (j : J) (a b : S), V a.1 ≤ V b.1 →
      |μ j (h.inverseBranch j a.1) - μ j (h.inverseBranch j b.1)| ≤
        Lμ * ((Rj j : ℝ) + V b.1) ^ d_deg * dist a.1 b.1 ^ γ)

/-- Sinai–Bowen roof-envelope boundedness and Hölder regularity predicate for `Φbar`. -/
@[expose] def IsSinaiBowenObs (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rbar : Q → ℕ) (Rj : J → ℕ) (ρ γ C₀ : ℝ) (Φbar : Q → ℝ) : Prop :=
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  0 < C₀ ∧
    (∀ (j : J) (y : S), |Φbar (h.inverseBranch j y.1)| ≤ C₀ * ((Rj j : ℝ) + V y.1)) ∧
    (∀ (j : J) (a b : S), V a.1 ≤ V b.1 →
      |Φbar (h.inverseBranch j a.1) - Φbar (h.inverseBranch j b.1)| ≤
        C₀ * ((Rj j : ℝ) + V b.1) * dist a.1 b.1 ^ γ)

lemma isPolyBranch_const_one (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rbar : Q → ℕ) (Rj : J → ℕ) (ρ γ : ℝ) :
    h.IsPolyBranch Rbar Rj ρ γ (fun _ _ ↦ 1) 0 1 0 :=
  ⟨zero_le_one, le_rfl, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

lemma isPolyBranch_mul_obs (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} {ρ γ C₀ : ℝ} {Φbar : Q → ℝ}
    (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {μ : J → Q → ℝ} {d_deg : ℕ} {Aμ Lμ : ℝ}
    (hμ : h.IsPolyBranch Rbar Rj ρ γ μ d_deg Aμ Lμ) :
    h.IsPolyBranch Rbar Rj ρ γ (fun j x ↦ μ j x * Φbar x)
      (d_deg + 1) (Aμ * C₀) (Lμ * C₀ + Aμ * C₀) := by
  rcases hΦ with ⟨hC₀, hΦ_b, hΦ_h⟩
  rcases hμ with ⟨hA0, hL0, hμ_b, hμ_h⟩
  refine ⟨mul_nonneg hA0 hC₀.le, by positivity, fun j y ↦ ?_, fun j a b hVab ↦ ?_⟩
  · have hRV_y : 0 ≤ (Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1 :=
      add_nonneg (Nat.cast_nonneg _) (roofEnvelope_nonneg _ _ _ _)
    rw [abs_mul, pow_succ]
    exact (mul_le_mul (hμ_b j y) (hΦ_b j y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · let ga := h.inverseBranch j a.1; let gb := h.inverseBranch j b.1
    have hRV_b : 0 ≤ (Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1 :=
      add_nonneg (Nat.cast_nonneg _) (roofEnvelope_nonneg _ _ _ _)
    have hRV_le : (Rj j : ℝ) + roofEnvelope fbar Rbar ρ a.1 ≤
        (Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1 := by linarith
    have hΦ_a : |Φbar ga| ≤ C₀ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1) :=
      (hΦ_b j a).trans (mul_le_mul_of_nonneg_left hRV_le hC₀.le)
    rw [show μ j ga * Φbar ga - μ j gb * Φbar gb =
      (μ j ga - μ j gb) * Φbar ga + μ j gb * (Φbar ga - Φbar gb) by ring, pow_succ]
    calc |(μ j ga - μ j gb) * Φbar ga + μ j gb * (Φbar ga - Φbar gb)|
      _ ≤ |μ j ga - μ j gb| * |Φbar ga| + |μ j gb| * |Φbar ga - Φbar gb| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (Lμ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1) ^ d_deg * dist a.1 b.1 ^ γ) *
            (C₀ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1)) +
          (Aμ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1) ^ d_deg) *
            (C₀ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1) * dist a.1 b.1 ^ γ) :=
          add_le_add
            (mul_le_mul (hμ_h j a b hVab) hΦ_a (abs_nonneg _) (by positivity))
            (mul_le_mul (hμ_b j b) (hΦ_h j a b hVab) (abs_nonneg _) (by positivity))
      _ = (Lμ * C₀ + Aμ * C₀) *
            (((Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1) ^ d_deg *
              ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1)) * dist a.1 b.1 ^ γ := by ring

lemma isPolyBranch_mul_neg_roof (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} {ρ γ : ℝ}
    {μ : J → Q → ℝ} {d_deg : ℕ} {Aμ Lμ : ℝ}
    (hμ : h.IsPolyBranch Rbar Rj ρ γ μ d_deg Aμ Lμ) :
    h.IsPolyBranch Rbar Rj ρ γ (fun j x ↦ μ j x * (-(Rj j : ℝ))) (d_deg + 1) Aμ Lμ := by
  rcases hμ with ⟨hA0, hL0, hμ_b, hμ_h⟩
  refine ⟨hA0, hL0, fun j y ↦ ?_, fun j a b hVab ↦ ?_⟩
  · have hRV_y : 0 ≤ (Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1 :=
      add_nonneg (Nat.cast_nonneg _) (roofEnvelope_nonneg _ _ _ _)
    have hR_le : (Rj j : ℝ) ≤ (Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1 :=
      le_add_of_nonneg_right (roofEnvelope_nonneg _ _ _ _)
    simp only [abs_mul, abs_neg, Nat.abs_cast]
    rw [pow_succ]
    exact (mul_le_mul (hμ_b j y) hR_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  · have hRV_b : 0 ≤ (Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1 :=
      add_nonneg (Nat.cast_nonneg _) (roofEnvelope_nonneg _ _ _ _)
    have hR_le : (Rj j : ℝ) ≤ (Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1 :=
      le_add_of_nonneg_right (roofEnvelope_nonneg _ _ _ _)
    rw [← sub_mul]
    simp only [abs_mul, abs_neg, Nat.abs_cast]
    rw [pow_succ]
    exact (mul_le_mul (hμ_h j a b hVab) hR_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by ring)

/-- Parameter-free single-branch general tilted operator. -/
@[expose] noncomputable def generalBranchCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) (μ : J → Q → ℝ) (j : J) (p : ℝ × ℝ) :
    WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →L[ℝ]
      WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ :=
  h.branchOp hRj_eq hρ0 hα0 hγ0 hγ1 j
    (fun x ↦ μ j x * Real.exp (p.1 * Φbar x - p.2 * (Rj j : ℝ)))

/-- Parameter-free general weighted tilted operator `p ↦ ∑' j : J, generalBranchCLM Φbar μ j p`. -/
noncomputable def generalTiltedCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) (μ : J → Q → ℝ) (p : ℝ × ℝ) :
    WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →L[ℝ]
      WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ :=
  ∑' j : J, h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j p

lemma generalTiltedCLM_eq_tsum (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) (μ : J → Q → ℝ) (p : ℝ × ℝ) :
    h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ p =
      ∑' j : J, h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j p := by
  rfl

/-- Parameter-free single-branch tilted transfer operator at `(t, s) : ℝ × ℝ`. -/
noncomputable def branchTwistedCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) (j : J) (p : ℝ × ℝ) :
    WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →L[ℝ]
      WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ :=
  h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun _ _ ↦ 1) j p

/-- Parameter-free finite-branch tilted transfer operator `∑ j ∈ F, branchTwistedCLM Φbar j p`. -/
noncomputable def tiltedFinCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) (F : Finset J) (p : ℝ × ℝ) :
    WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →L[ℝ]
      WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ :=
  ∑ j ∈ F, h.branchTwistedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar j p

lemma tiltedFinCLM_eq_sum (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) (F : Finset J) (p : ℝ × ℝ) :
    h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar F p =
      ∑ j ∈ F, h.branchTwistedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar j p := by
  rfl

@[simp] lemma tiltedFinCLM_empty (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) (p : ℝ × ℝ) :
    h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar ∅ p = 0 := by
  simp [tiltedFinCLM_eq_sum]

/-- Parameter-free two-parameter tilted transfer operator family
`L(t, s) = ∑' j : J, branchTwistedCLM Φbar j (t, s)`. -/
noncomputable def tiltedFamily (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) (p : ℝ × ℝ) :
    WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →L[ℝ]
      WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ :=
  h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun _ _ ↦ 1) p

lemma tiltedFamily_eq_generalTiltedCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) :
    h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar =
      h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun _ _ ↦ 1) := by
  rfl

lemma tiltedFamily_eq_tsum (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Φbar : Q → ℝ) (p : ℝ × ℝ) :
    h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar p =
      ∑' j : J, h.branchTwistedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar j p := by
  rfl

/-- Explicit branch multiplier bounds for `generalBranchCLM` when `|p.1| * C₀ ≤ α * (1 - ρ) / 2`. -/
lemma hasBranchBounds_generalBranch (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α)
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {μ : J → Q → ℝ} {d_deg : ℕ} {Aμ Lμ : ℝ}
    (hμ : h.IsPolyBranch Rbar Rj ρ γ μ d_deg Aμ Lμ)
    {p : ℝ × ℝ} (ht_dom : |p.1| * C₀ ≤ α * (1 - ρ) / 2) :
    ∃ (K_b K_l : ℝ), 0 ≤ K_b ∧ 0 ≤ K_l ∧ ∀ j : J,
      h.HasBranchBounds Rbar ρ α γ j
        (fun x ↦ μ j x * Real.exp (p.1 * Φbar x - p.2 * (Rj j : ℝ)))
        (K_b * (Rj j : ℝ) ^ (d_deg + 1) * Real.exp ((α + |p.1| * C₀ - p.2) * (Rj j : ℝ)))
        (K_l * (Rj j : ℝ) ^ (d_deg + 1) * Real.exp ((α + |p.1| * C₀ - p.2) * (Rj j : ℝ))) := by
  rcases hΦ with ⟨hC₀, hΦ_b, hΦ_h⟩
  rcases hμ with ⟨hA0, hL0, hμ_b, hμ_h⟩
  set κ : ℝ := α * (1 - ρ) / 2
  have hκ_def : κ = α * (1 - ρ) / 2 := rfl
  have hκ : 0 < κ := by rw [hκ_def]; have := sub_pos.mpr hρ1; positivity
  obtain ⟨K0, hK0, habs0⟩ := add_pow_mul_exp_neg_le hκ d_deg
  obtain ⟨K1, hK1, habs1⟩ := add_pow_mul_exp_neg_le hκ (d_deg + 1)
  refine ⟨Aμ * K0, Lμ * K0 + Aμ * |p.1| * C₀ * K1, by positivity, by positivity, fun j ↦ ?_⟩
  have hR1 : (1 : ℝ) ≤ (Rj j : ℝ) := by exact_mod_cast hRj1 j
  set E_j : ℝ := Real.exp ((α + |p.1| * C₀ - p.2) * (Rj j : ℝ))
  have hEj0 : 0 < E_j := Real.exp_pos _
  have hexp_pt : ∀ (a b : GoodRoofSet fbar Rbar ρ),
      roofEnvelope fbar Rbar ρ a.1 ≤ roofEnvelope fbar Rbar ρ b.1 →
      ∀ u_pt : GoodRoofSet fbar Rbar ρ,
        roofEnvelope fbar Rbar ρ u_pt.1 ≤ roofEnvelope fbar Rbar ρ b.1 →
        Real.exp (p.1 * Φbar (h.inverseBranch j u_pt.1) - p.2 * (Rj j : ℝ)) *
          Real.exp (α * roofEnvelope fbar Rbar ρ (h.inverseBranch j a.1)) ≤
        E_j * (Real.exp (-κ * roofEnvelope fbar Rbar ρ b.1) *
          Real.exp (α * roofEnvelope fbar Rbar ρ b.1)) := by
    intro a b hVab u_pt hu_le
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      h.roofEnvelope_inverseBranch hRj_eq hρ0 j a.2]
    refine Real.exp_le_exp.mpr ?_
    have hb : p.1 * Φbar (h.inverseBranch j u_pt.1) ≤
        |p.1| * (C₀ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ b.1)) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left
          ((hΦ_b j u_pt).trans (mul_le_mul_of_nonneg_left (by linarith) hC₀.le))
          (abs_nonneg _)))
    have hVb0 : 0 ≤ roofEnvelope fbar Rbar ρ b.1 := roofEnvelope_nonneg _ _ _ _
    have hρ_le : ρ * roofEnvelope fbar Rbar ρ a.1 ≤ ρ * roofEnvelope fbar Rbar ρ b.1 :=
      mul_le_mul_of_nonneg_left hVab hρ0.le
    nlinarith [ht_dom, hκ_def]
  refine ⟨by positivity, by positivity, fun y ↦ ?_, fun a b hVab ↦ ?_⟩
  · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
    have hVy0 : 0 ≤ roofEnvelope fbar Rbar ρ y.1 := roofEnvelope_nonneg _ _ _ _
    have hRV_y : 0 ≤ (Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1 :=
      add_nonneg (Nat.cast_nonneg _) hVy0
    have h1 := (mul_le_mul (hμ_b j y) (hexp_pt y y le_rfl y le_rfl)
      (by positivity) (by positivity)).trans_eq
      (show (Aμ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) ^ d_deg) *
          (E_j * (Real.exp (-κ * roofEnvelope fbar Rbar ρ y.1) *
            Real.exp (α * roofEnvelope fbar Rbar ρ y.1))) =
        Aμ * (((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) ^ d_deg *
          Real.exp (-κ * roofEnvelope fbar Rbar ρ y.1)) *
          E_j * Real.exp (α * roofEnvelope fbar Rbar ρ y.1) * 1 by ring)
    exact h1.trans ((absorb_prod_step (m_deg := d_deg + 1) (Nat.le_add_right d_deg 1) hR1 hA0
      hEj0.le (Real.exp_pos _).le zero_le_one hK0.le (habs0 hR1 hVy0)).trans_eq (by ring))
  · let ga := h.inverseBranch j a.1; let gb := h.inverseBranch j b.1
    set Vb := roofEnvelope fbar Rbar ρ b.1
    have hVb0 : 0 ≤ Vb := roofEnvelope_nonneg _ _ _ _
    have hRV_b : 0 ≤ (Rj j : ℝ) + Vb := add_nonneg (Nat.cast_nonneg _) hVb0
    have hexp_a := hexp_pt a b hVab a hVab
    have hexp_b := hexp_pt a b hVab b le_rfl
    have hdiff_exp : |Real.exp (p.1 * Φbar ga - p.2 * (Rj j : ℝ)) -
        Real.exp (p.1 * Φbar gb - p.2 * (Rj j : ℝ))| *
        Real.exp (α * roofEnvelope fbar Rbar ρ ga) ≤
        |p.1| * C₀ * ((Rj j : ℝ) + Vb) * E_j *
          (Real.exp (-κ * Vb) * Real.exp (α * Vb)) * dist a.1 b.1 ^ γ := by
      have h1 := abs_exp_sub_le_max (p.1 * Φbar ga - p.2 * (Rj j : ℝ))
        (p.1 * Φbar gb - p.2 * (Rj j : ℝ))
      rw [show (p.1 * Φbar ga - p.2 * (Rj j : ℝ)) - (p.1 * Φbar gb - p.2 * (Rj j : ℝ)) =
        p.1 * (Φbar ga - Φbar gb) by ring, abs_mul] at h1
      have hmax_mul : max (Real.exp (p.1 * Φbar ga - p.2 * (Rj j : ℝ)))
          (Real.exp (p.1 * Φbar gb - p.2 * (Rj j : ℝ))) *
          Real.exp (α * roofEnvelope fbar Rbar ρ ga) ≤
          E_j * (Real.exp (-κ * Vb) * Real.exp (α * Vb)) := by
        rcases max_choice (Real.exp (p.1 * Φbar ga - p.2 * (Rj j : ℝ)))
          (Real.exp (p.1 * Φbar gb - p.2 * (Rj j : ℝ))) with hm | hm <;> rw [hm]
        · exact hexp_a
        · exact hexp_b
      exact ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
        (mul_assoc _ _ _)).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_h j a b hVab) (abs_nonneg _))
          hmax_mul (by positivity) (by positivity)).trans_eq (by ring))
    have ht1 : |(μ j ga - μ j gb) * Real.exp (p.1 * Φbar ga - p.2 * (Rj j : ℝ))| *
        Real.exp (α * roofEnvelope fbar Rbar ρ ga) ≤
        Lμ * K0 * (Rj j : ℝ) ^ (d_deg + 1) * E_j * Real.exp (α * Vb) * dist a.1 b.1 ^ γ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      have hm := (mul_le_mul (hμ_h j a b hVab) hexp_a (by positivity) (by positivity)).trans_eq
        (show (Lμ * ((Rj j : ℝ) + Vb) ^ d_deg * dist a.1 b.1 ^ γ) *
            (E_j * (Real.exp (-κ * Vb) * Real.exp (α * Vb))) =
          Lμ * (((Rj j : ℝ) + Vb) ^ d_deg * Real.exp (-κ * Vb)) *
            E_j * Real.exp (α * Vb) * dist a.1 b.1 ^ γ by ring)
      exact hm.trans (absorb_prod_step (m_deg := d_deg + 1) (Nat.le_add_right d_deg 1) hR1 hL0
        hEj0.le (Real.exp_pos _).le (Real.rpow_nonneg dist_nonneg γ) hK0.le (habs0 hR1 hVb0))
    have ht2 : |μ j gb * (Real.exp (p.1 * Φbar ga - p.2 * (Rj j : ℝ)) -
        Real.exp (p.1 * Φbar gb - p.2 * (Rj j : ℝ)))| *
        Real.exp (α * roofEnvelope fbar Rbar ρ ga) ≤
        (Aμ * |p.1| * C₀) * K1 * (Rj j : ℝ) ^ (d_deg + 1) *
          E_j * Real.exp (α * Vb) * dist a.1 b.1 ^ γ := by
      rw [abs_mul, mul_assoc]
      have hm := (mul_le_mul (hμ_b j b) hdiff_exp (by positivity) (by positivity)).trans_eq
        (show (Aμ * ((Rj j : ℝ) + Vb) ^ d_deg) *
            (|p.1| * C₀ * ((Rj j : ℝ) + Vb) * E_j *
              (Real.exp (-κ * Vb) * Real.exp (α * Vb)) * dist a.1 b.1 ^ γ) =
          (Aμ * |p.1| * C₀) * (((Rj j : ℝ) + Vb) ^ (d_deg + 1) * Real.exp (-κ * Vb)) *
            E_j * Real.exp (α * Vb) * dist a.1 b.1 ^ γ by rw [pow_succ]; ring)
      exact hm.trans (absorb_prod_step le_rfl hR1 (by positivity) hEj0.le
        (Real.exp_pos _).le (Real.rpow_nonneg dist_nonneg γ) hK1.le (habs1 hR1 hVb0))
    rw [show μ j ga * Real.exp (p.1 * Φbar ga - p.2 * (Rj j : ℝ)) -
        μ j gb * Real.exp (p.1 * Φbar gb - p.2 * (Rj j : ℝ)) =
      (μ j ga - μ j gb) * Real.exp (p.1 * Φbar ga - p.2 * (Rj j : ℝ)) +
        μ j gb * (Real.exp (p.1 * Φbar ga - p.2 * (Rj j : ℝ)) -
          Real.exp (p.1 * Φbar gb - p.2 * (Rj j : ℝ))) by ring]
    exact ((mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le).trans_eq
      (add_mul _ _ _)).trans ((add_le_add ht1 ht2).trans_eq (by ring))

/-- Operator-norm summability of `generalBranchCLM` on the half-space
`|p.1| * C₀ ≤ α * (1 - ρ) / 2` and `|p.1| * C₀ - p.2 ≤ δ₀`. -/
lemma summable_generalBranchCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {μ : J → Q → ℝ} {d_deg : ℕ} {Aμ Lμ : ℝ}
    (hμ : h.IsPolyBranch Rbar Rj ρ γ μ d_deg Aμ Lμ)
    {p : ℝ × ℝ} (ht_dom : |p.1| * C₀ ≤ α * (1 - ρ) / 2) (hp_dom : |p.1| * C₀ - p.2 ≤ δ₀) :
    Summable (fun j : J ↦ h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j p) := by
  obtain ⟨K_b, K_l, hKb0, hKl0, hbb⟩ :=
    h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0 hΦ hμ ht_dom
  have hsum_d := summable_piece_pow_mul_exp (fun _ ↦ measureReal_nonneg) hδ₀ hSum_high (d_deg + 1)
  have hw0 := h.weightUpperConst_pos
  have hlip0 := h.normWeightLip_nonneg
  set K_front : ℝ := h.weightUpperConst * ((2 + h.normWeightLip) * K_b + K_l)
  have hKf0 : 0 ≤ K_front := by positivity
  refine Summable.of_norm_bounded (hsum_d.mul_left K_front) fun j ↦ ?_
  have hexp_le : Real.exp ((α + |p.1| * C₀ - p.2) * (Rj j : ℝ)) ≤
      Real.exp ((α + δ₀) * (Rj j : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  refine (h.norm_branchOp_le_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb j)).trans ?_
  have hnu0 : 0 ≤ νbar.real (P j) := measureReal_nonneg
  calc h.weightUpperConst * νbar.real (P j) *
        ((2 + h.normWeightLip) *
          (K_b * (Rj j : ℝ) ^ (d_deg + 1) * Real.exp ((α + |p.1| * C₀ - p.2) * (Rj j : ℝ))) +
          K_l * (Rj j : ℝ) ^ (d_deg + 1) * Real.exp ((α + |p.1| * C₀ - p.2) * (Rj j : ℝ)))
    _ = (K_front * νbar.real (P j) * (Rj j : ℝ) ^ (d_deg + 1)) *
          Real.exp ((α + |p.1| * C₀ - p.2) * (Rj j : ℝ)) := by dsimp only [K_front]; ring
    _ ≤ (K_front * νbar.real (P j) * (Rj j : ℝ) ^ (d_deg + 1)) *
          Real.exp ((α + δ₀) * (Rj j : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = K_front * (νbar.real (P j) * ((Rj j : ℝ) ^ (d_deg + 1) *
          Real.exp ((α + δ₀) * (Rj j : ℝ)))) := by ring

lemma summable_branchTwistedCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {p : ℝ × ℝ} (ht_dom : |p.1| * C₀ ≤ α * (1 - ρ) / 2) (hp_dom : |p.1| * C₀ - p.2 ≤ δ₀) :
    Summable (fun j : J ↦ h.branchTwistedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar j p) :=
  h.summable_generalBranchCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
    (h.isPolyBranch_const_one Rbar Rj ρ γ) ht_dom hp_dom

lemma tiltedFamily_apply (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {p : ℝ × ℝ} (ht_dom : |p.1| * C₀ ≤ α * (1 - ρ) / 2) (hp_dom : |p.1| * C₀ - p.2 ≤ δ₀)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    (y : GoodRoofSet fbar Rbar ρ) :
    h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar p v y =
      ∑' j : J, h.normWeight j y.1 *
        Real.exp (p.1 * Φbar (h.inverseBranch j y.1) - p.2 * (Rj j : ℝ)) *
        v ⟨h.inverseBranch j y.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2⟩ := by
  obtain ⟨_, _, _, _, hbb⟩ := h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0 hΦ
    (h.isPolyBranch_const_one Rbar Rj ρ γ) ht_dom
  have hsum := h.summable_branchTwistedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
    ht_dom hp_dom
  have hm := ((WeightedHolder.evalCLM y).comp (applyCLM v)).map_tsum hsum
  simp only [ContinuousLinearMap.comp_apply, applyCLM_apply, WeightedHolder.evalCLM_apply] at hm
  refine (show h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar p v y =
      ((∑' j : J, h.branchTwistedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar j p) v) y from rfl).trans
    (hm.trans (tsum_congr fun j ↦ ?_))
  unfold branchTwistedCLM generalBranchCLM
  rw [h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb j) v y, one_mul]

lemma summable_tiltedFamily_terms (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {p : ℝ × ℝ} (ht_dom : |p.1| * C₀ ≤ α * (1 - ρ) / 2) (hp_dom : |p.1| * C₀ - p.2 ≤ δ₀)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    (y : GoodRoofSet fbar Rbar ρ) :
    Summable (fun j : J ↦ h.normWeight j y.1 *
      Real.exp (p.1 * Φbar (h.inverseBranch j y.1) - p.2 * (Rj j : ℝ)) *
      v ⟨h.inverseBranch j y.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2⟩) := by
  obtain ⟨_, _, _, _, hbb⟩ := h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0 hΦ
    (h.isPolyBranch_const_one Rbar Rj ρ γ) ht_dom
  have hs_op := h.summable_branchTwistedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
    ht_dom hp_dom
  exact (((WeightedHolder.evalCLM y).comp (applyCLM v)).summable hs_op).congr fun j ↦ by
    simp only [ContinuousLinearMap.comp_apply, applyCLM_apply, WeightedHolder.evalCLM_apply]
    unfold branchTwistedCLM generalBranchCLM
    rw [h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb j) v y, one_mul]

lemma tiltedFinCLM_apply (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    (F : Finset J) {p : ℝ × ℝ} (ht_dom : |p.1| * C₀ ≤ α * (1 - ρ) / 2)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    (y : GoodRoofSet fbar Rbar ρ) :
    h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar F p v y =
      ∑ j ∈ F, h.normWeight j y.1 *
        Real.exp (p.1 * Φbar (h.inverseBranch j y.1) - p.2 * (Rj j : ℝ)) *
        v ⟨h.inverseBranch j y.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2⟩ := by
  obtain ⟨_, _, _, _, hbb⟩ := h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0 hΦ
    (h.isPolyBranch_const_one Rbar Rj ρ γ) ht_dom
  have hm := map_sum ((WeightedHolder.evalCLM y).comp (applyCLM v))
    (fun j : J ↦ h.branchTwistedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar j p) F
  simp only [ContinuousLinearMap.comp_apply, applyCLM_apply, WeightedHolder.evalCLM_apply] at hm
  refine (show h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar F p v y =
      ((∑ j ∈ F, h.branchTwistedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar j p) v) y from rfl).trans
    (hm.trans (Finset.sum_congr rfl fun j _ ↦ ?_))
  unfold branchTwistedCLM generalBranchCLM
  rw [h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb j) v y, one_mul]

lemma tiltedFamily_zero (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar) :
    h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (0, 0) =
      h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α := by
  have ht0 : |(0 : ℝ)| * C₀ ≤ α * (1 - ρ) / 2 := by
    rw [abs_zero, zero_mul]; have := sub_pos.mpr hρ1; positivity
  ext v : 1
  refine WeightedHolder.ext fun y ↦ ?_
  rw [h.tiltedFamily_apply hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ ht0
    (by simp [hδ₀.le]) v y, h.baseTransferCLM_apply]
  exact tsum_congr fun _ ↦ by simp

lemma tiltedFamily_mono (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {t s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (ht_dom : |t| * C₀ ≤ α * (1 - ρ) / 2)
    (hp₁ : |t| * C₀ - s₁ ≤ δ₀)
    {u v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ}
    (hu0 : ∀ z, 0 ≤ u z) (huv : ∀ z, u z ≤ v z)
    (y : GoodRoofSet fbar Rbar ρ) :
    0 ≤ h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, s₂) u y ∧
      h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, s₂) u y ≤
        h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, s₁) v y := by
  have hp₂ : |t| * C₀ - s₂ ≤ δ₀ := by linarith
  have h1_p := h.isPolyBranch_const_one Rbar Rj ρ γ
  obtain ⟨_, _, _, _, hbb₂⟩ :=
    h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0 hΦ h1_p (p := (t, s₂)) ht_dom
  obtain ⟨_, _, _, _, hbb₁⟩ :=
    h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0 hΦ h1_p (p := (t, s₁)) ht_dom
  rw [h.tiltedFamily_apply hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ ht_dom hp₂ u y,
    h.tiltedFamily_apply hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ ht_dom hp₁ v y]
  have hsum_u : Summable (fun j : J ↦ h.normWeight j y.1 *
      Real.exp (t * Φbar (h.inverseBranch j y.1) - s₂ * (Rj j : ℝ)) *
      u ⟨h.inverseBranch j y.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2⟩) := by
    have hs_op := h.summable_branchTwistedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
      (p := (t, s₂)) ht_dom hp₂
    exact (((WeightedHolder.evalCLM y).comp (applyCLM u)).summable hs_op).congr fun j ↦ by
      simp only [ContinuousLinearMap.comp_apply, applyCLM_apply, WeightedHolder.evalCLM_apply]
      unfold branchTwistedCLM generalBranchCLM
      rw [h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb₂ j) u y, one_mul]
  have hsum_v : Summable (fun j : J ↦ h.normWeight j y.1 *
      Real.exp (t * Φbar (h.inverseBranch j y.1) - s₁ * (Rj j : ℝ)) *
      v ⟨h.inverseBranch j y.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2⟩) := by
    have hs_op := h.summable_branchTwistedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
      (p := (t, s₁)) ht_dom hp₁
    exact (((WeightedHolder.evalCLM y).comp (applyCLM v)).summable hs_op).congr fun j ↦ by
      simp only [ContinuousLinearMap.comp_apply, applyCLM_apply, WeightedHolder.evalCLM_apply]
      unfold branchTwistedCLM generalBranchCLM
      rw [h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb₁ j) v y, one_mul]
  refine ⟨tsum_nonneg fun j ↦ mul_nonneg
    (mul_nonneg (h.normWeight_pos j y.1).le (Real.exp_pos _).le) (hu0 _),
    hsum_u.tsum_le_tsum (fun j ↦ ?_) hsum_v⟩
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sub_le_sub_left
        (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) _))
      (h.normWeight_pos j y.1).le)
    (huv _) (hu0 _) (mul_nonneg (h.normWeight_pos j y.1).le (Real.exp_pos _).le)

private lemma hasBranchBounds_taylor_rem (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hδ₀ : 0 < δ₀)
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {μ : J → Q → ℝ} {d_deg : ℕ} {Aμ Lμ : ℝ}
    (hμ : h.IsPolyBranch Rbar Rj ρ γ μ d_deg Aμ Lμ)
    {K2 K3 : ℝ} (hK2 : 0 < K2) (hK3 : 0 < K3)
    (habs2 : ∀ {R_val z : ℝ}, 1 ≤ R_val → 0 ≤ z →
      (R_val + z) ^ (d_deg + 2) * Real.exp (-(α * (1 - ρ) / 2) * z) ≤ K2 * R_val ^ (d_deg + 2))
    (habs3 : ∀ {R_val z : ℝ}, 1 ≤ R_val → 0 ≤ z →
      (R_val + z) ^ (d_deg + 3) * Real.exp (-(α * (1 - ρ) / 2) * z) ≤ K3 * R_val ^ (d_deg + 3))
    {p d : ℝ × ℝ} (hp : ‖p‖ ≤ tiltedRadius ρ α δ₀ C₀) (hd : ‖d‖ ≤ tiltedRadius ρ α δ₀ C₀)
    (j : J) :
    let r_par := tiltedRadius ρ α δ₀ C₀
    let K_B := 4 * Aμ * (C₀ + 1) ^ 2 * K2
    let K_L := (4 * Lμ * (C₀ + 1) ^ 2 + 4 * Aμ * r_par * C₀ * (C₀ + 1) ^ 2 +
      2 * Aμ * C₀ * (C₀ + 1)) * K3
    let E_rem := Real.exp ((α + δ₀) * (Rj j : ℝ))
    h.HasBranchBounds Rbar ρ α γ j
      (fun x ↦ μ j x * (Real.exp (p.1 * Φbar x - p.2 * (Rj j : ℝ)) *
        (Real.exp (d.1 * Φbar x - d.2 * (Rj j : ℝ)) - 1 - (d.1 * Φbar x - d.2 * (Rj j : ℝ)))))
      (K_B * ‖d‖ ^ 2 * (Rj j : ℝ) ^ (d_deg + 3) * E_rem)
      (K_L * ‖d‖ ^ 2 * (Rj j : ℝ) ^ (d_deg + 3) * E_rem) := by
  intro r_par K_B K_L E_rem
  have hC₀ : 0 < C₀ := hΦ.1
  have hr_par : 0 < r_par := tiltedRadius_pos hρ1 hα0 hδ₀ hC₀
  rcases hμ with ⟨hA0, hL0, hμ_b, hμ_h⟩
  rcases norm_le_tiltedRadius_bounds hC₀ hp with ⟨hp_norm1, hp_δ, hp_α⟩
  rcases norm_le_tiltedRadius_bounds hC₀ hd with ⟨_, hd_δ, hd_α⟩
  have hd1 : |d.1| ≤ ‖d‖ := Real.norm_eq_abs d.1 ▸ norm_fst_le d
  have hd2 : |d.2| ≤ ‖d‖ := Real.norm_eq_abs d.2 ▸ norm_snd_le d
  have hR1 : (1 : ℝ) ≤ (Rj j : ℝ) := by exact_mod_cast hRj1 j
  have hEr0 : 0 < E_rem := Real.exp_pos _
  let aFun : Q → ℝ := fun x ↦ p.1 * Φbar x - p.2 * (Rj j : ℝ)
  let ηFun : Q → ℝ := fun x ↦ d.1 * Φbar x - d.2 * (Rj j : ℝ)
  let φ₁ : ℝ → ℝ := fun u ↦ Real.exp u - 1 - u
  let remFun : Q → ℝ := fun x ↦ μ j x * (Real.exp (aFun x) * φ₁ (ηFun x))
  have ha_R_V : ∀ y : GoodRoofSet fbar Rbar ρ,
      |aFun (h.inverseBranch j y.1)| ≤
        (δ₀ / 4) * (Rj j : ℝ) + (α * (1 - ρ) / 8) * roofEnvelope fbar Rbar ρ y.1 := fun y ↦ by
    have h1 : |aFun (h.inverseBranch j y.1)| ≤
        |p.1| * |Φbar (h.inverseBranch j y.1)| + |p.2| * (Rj j : ℝ) := by
      dsimp only [aFun]
      simpa [sub_eq_add_neg, abs_mul, Nat.abs_cast] using
        abs_add_le (p.1 * Φbar (h.inverseBranch j y.1)) (-(p.2 * (Rj j : ℝ)))
    have h2 : |p.1| * |Φbar (h.inverseBranch j y.1)| ≤
        (|p.1| * C₀) * (Rj j : ℝ) + (|p.1| * C₀) * roofEnvelope fbar Rbar ρ y.1 :=
      (mul_le_mul_of_nonneg_left (hΦ.2.1 j y) (abs_nonneg p.1)).trans_eq (by ring)
    have h3 : (|p.1| * C₀ + |p.2|) * (Rj j : ℝ) ≤ (δ₀ / 4) * (Rj j : ℝ) :=
      mul_le_mul_of_nonneg_right hp_δ (Nat.cast_nonneg _)
    have h4 : (|p.1| * C₀) * roofEnvelope fbar Rbar ρ y.1 ≤
        (α * (1 - ρ) / 8) * roofEnvelope fbar Rbar ρ y.1 :=
      mul_le_mul_of_nonneg_right
        ((show |p.1| * C₀ ≤ |p.1| * (C₀ + 1) by linarith [abs_nonneg p.1]).trans hp_α)
        (roofEnvelope_nonneg fbar Rbar ρ y.1)
    linarith
  have hη_R_V : ∀ y : GoodRoofSet fbar Rbar ρ,
      |ηFun (h.inverseBranch j y.1)| ≤
        (δ₀ / 4) * (Rj j : ℝ) + (α * (1 - ρ) / 8) * roofEnvelope fbar Rbar ρ y.1 := fun y ↦ by
    have h1 : |ηFun (h.inverseBranch j y.1)| ≤
        |d.1| * |Φbar (h.inverseBranch j y.1)| + |d.2| * (Rj j : ℝ) := by
      dsimp only [ηFun]
      simpa [sub_eq_add_neg, abs_mul, Nat.abs_cast] using
        abs_add_le (d.1 * Φbar (h.inverseBranch j y.1)) (-(d.2 * (Rj j : ℝ)))
    have h2 : |d.1| * |Φbar (h.inverseBranch j y.1)| ≤
        (|d.1| * C₀) * (Rj j : ℝ) + (|d.1| * C₀) * roofEnvelope fbar Rbar ρ y.1 :=
      (mul_le_mul_of_nonneg_left (hΦ.2.1 j y) (abs_nonneg d.1)).trans_eq (by ring)
    have h3 : (|d.1| * C₀ + |d.2|) * (Rj j : ℝ) ≤ (δ₀ / 4) * (Rj j : ℝ) :=
      mul_le_mul_of_nonneg_right hd_δ (Nat.cast_nonneg _)
    have h4 : (|d.1| * C₀) * roofEnvelope fbar Rbar ρ y.1 ≤
        (α * (1 - ρ) / 8) * roofEnvelope fbar Rbar ρ y.1 :=
      mul_le_mul_of_nonneg_right
        ((show |d.1| * C₀ ≤ |d.1| * (C₀ + 1) by linarith [abs_nonneg d.1]).trans hd_α)
        (roofEnvelope_nonneg fbar Rbar ρ y.1)
    linarith
  have hη_norm : ∀ y : GoodRoofSet fbar Rbar ρ,
      |ηFun (h.inverseBranch j y.1)| ≤
        2 * ‖d‖ * (C₀ + 1) * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) := fun y ↦ by
    have h1 : |ηFun (h.inverseBranch j y.1)| ≤
        |d.1| * |Φbar (h.inverseBranch j y.1)| + |d.2| * (Rj j : ℝ) := by
      dsimp only [ηFun]
      simpa [sub_eq_add_neg, abs_mul, Nat.abs_cast] using
        abs_add_le (d.1 * Φbar (h.inverseBranch j y.1)) (-(d.2 * (Rj j : ℝ)))
    have h2 : |d.1| * |Φbar (h.inverseBranch j y.1)| ≤
        ‖d‖ * C₀ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) :=
      (mul_le_mul hd1 (hΦ.2.1 j y) (abs_nonneg _) (norm_nonneg d)).trans_eq (by ring)
    have h3 : |d.2| * (Rj j : ℝ) ≤ ‖d‖ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) :=
      mul_le_mul hd2 (le_add_of_nonneg_right (roofEnvelope_nonneg fbar Rbar ρ y.1))
        (Nat.cast_nonneg _) (norm_nonneg d)
    have h4 : 0 ≤ ‖d‖ * C₀ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) := by
      have := roofEnvelope_nonneg fbar Rbar ρ y.1; positivity
    have h5 : 0 ≤ ‖d‖ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) := by
      have := roofEnvelope_nonneg fbar Rbar ρ y.1; positivity
    linarith
  set κ : ℝ := α * (1 - ρ) / 2
  have hexp_sum_le : ∀ (a b : GoodRoofSet fbar Rbar ρ),
      roofEnvelope fbar Rbar ρ a.1 ≤ roofEnvelope fbar Rbar ρ b.1 →
      ∀ (u_pt v_pt : GoodRoofSet fbar Rbar ρ),
        roofEnvelope fbar Rbar ρ u_pt.1 ≤ roofEnvelope fbar Rbar ρ b.1 →
        roofEnvelope fbar Rbar ρ v_pt.1 ≤ roofEnvelope fbar Rbar ρ b.1 →
        Real.exp (aFun (h.inverseBranch j u_pt.1)) *
          Real.exp |ηFun (h.inverseBranch j v_pt.1)| *
          Real.exp (α * roofEnvelope fbar Rbar ρ (h.inverseBranch j a.1)) ≤
          E_rem * (Real.exp (-κ * roofEnvelope fbar Rbar ρ b.1) *
            Real.exp (α * roofEnvelope fbar Rbar ρ b.1)) := by
    intro a b hVab u_pt v_pt hu_le hv_le
    dsimp only [E_rem]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      h.roofEnvelope_inverseBranch hRj_eq hρ0 j a.2]
    refine Real.exp_le_exp.mpr ?_
    have ha1 := (le_abs_self _).trans (ha_R_V u_pt)
    have hη1 := hη_R_V v_pt
    have h1r : 0 ≤ α * (1 - ρ) / 8 := by have := sub_pos.mpr hρ1; positivity
    have hu_m := mul_le_mul_of_nonneg_left hu_le h1r
    have hv_m := mul_le_mul_of_nonneg_left hv_le h1r
    have hρ_le : α * (ρ * roofEnvelope fbar Rbar ρ a.1) ≤
        α * (ρ * roofEnvelope fbar Rbar ρ b.1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVab hρ0.le) hα0.le
    have hVb_ident : (α * (1 - ρ) / 8) * roofEnvelope fbar Rbar ρ b.1 +
        (α * (1 - ρ) / 8) * roofEnvelope fbar Rbar ρ b.1 +
        α * (ρ * roofEnvelope fbar Rbar ρ b.1) ≤
        -κ * roofEnvelope fbar Rbar ρ b.1 + α * roofEnvelope fbar Rbar ρ b.1 := by
      dsimp only [κ]
      have h0 : 0 ≤ (α * (1 - ρ) / 4) * roofEnvelope fbar Rbar ρ b.1 :=
        mul_nonneg (by have := sub_pos.mpr hρ1; positivity) (roofEnvelope_nonneg _ _ _ _)
      linarith
    have hR_ident : (δ₀ / 4) * (Rj j : ℝ) + (δ₀ / 4) * (Rj j : ℝ) + α * (Rj j : ℝ) ≤
        (α + δ₀) * (Rj j : ℝ) := by
      have hfl : (δ₀ / 4) * (Rj j : ℝ) + (δ₀ / 4) * (Rj j : ℝ) + α * (Rj j : ℝ) =
          (α + δ₀ / 2) * (Rj j : ℝ) := by ring
      rw [hfl]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hexp_a : α * ((Rj j : ℝ) + ρ * roofEnvelope fbar Rbar ρ a.1) =
        α * (Rj j : ℝ) + α * (ρ * roofEnvelope fbar Rbar ρ a.1) := by ring
    linarith
  change h.HasBranchBounds Rbar ρ α γ j remFun _ _
  refine ⟨by positivity, by positivity, fun y ↦ ?_, fun a b hVab ↦ ?_⟩
  · dsimp only [remFun]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hVy0 : 0 ≤ roofEnvelope fbar Rbar ρ y.1 := roofEnvelope_nonneg _ _ _ _
    have hRV_y : 0 ≤ (Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1 :=
      add_nonneg (Nat.cast_nonneg _) hVy0
    have h1 := abs_exp_taylor1_zero_le (ηFun (h.inverseBranch j y.1))
    have hsq : (ηFun (h.inverseBranch j y.1)) ^ 2 ≤
        4 * (C₀ + 1) ^ 2 * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) ^ 2 * ‖d‖ ^ 2 := by
      have hsq0 := mul_self_le_mul_self (abs_nonneg _) (hη_norm y)
      rw [abs_mul_abs_self, ← sq] at hsq0
      exact hsq0.trans_eq (by ring)
    have hm1 := (mul_le_mul_of_nonneg_right
      (mul_le_mul (hμ_b j y)
        (mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le))
          (Real.exp_pos _).le)
        (by positivity) (by positivity))
      (Real.exp_pos _).le).trans_eq
      (show (Aμ * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) ^ d_deg) *
          (Real.exp (aFun (h.inverseBranch j y.1)) *
            ((4 * (C₀ + 1) ^ 2 * ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) ^ 2 * ‖d‖ ^ 2) *
              Real.exp |ηFun (h.inverseBranch j y.1)|)) *
          Real.exp (α * roofEnvelope fbar Rbar ρ (h.inverseBranch j y.1)) =
        (4 * Aμ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2) *
          ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) ^ (d_deg + 2) *
          (Real.exp (aFun (h.inverseBranch j y.1)) *
            Real.exp |ηFun (h.inverseBranch j y.1)| *
            Real.exp (α * roofEnvelope fbar Rbar ρ (h.inverseBranch j y.1))) by
        rw [pow_add]; ring)
    have hm2 := (hm1.trans (mul_le_mul_of_nonneg_left
      (hexp_sum_le y y le_rfl y y le_rfl le_rfl) (by positivity))).trans_eq
      (show (4 * Aμ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2) *
          ((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) ^ (d_deg + 2) *
          (E_rem * (Real.exp (-κ * roofEnvelope fbar Rbar ρ y.1) *
            Real.exp (α * roofEnvelope fbar Rbar ρ y.1))) =
        (4 * Aμ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2) *
          (((Rj j : ℝ) + roofEnvelope fbar Rbar ρ y.1) ^ (d_deg + 2) *
            Real.exp (-κ * roofEnvelope fbar Rbar ρ y.1)) *
          E_rem * Real.exp (α * roofEnvelope fbar Rbar ρ y.1) * 1 by ring)
    exact hm2.trans ((absorb_prod_step (m_deg := d_deg + 3) (by omega) hR1 (by positivity)
      hEr0.le (Real.exp_pos _).le zero_le_one hK2.le (habs2 hR1 hVy0)).trans_eq
      (by dsimp only [K_B]; ring))
  · let ga := h.inverseBranch j a.1; let gb := h.inverseBranch j b.1
    set Vb := roofEnvelope fbar Rbar ρ b.1
    have hVb0 : 0 ≤ Vb := roofEnvelope_nonneg _ _ _ _
    have hRV_b : 0 ≤ (Rj j : ℝ) + Vb := add_nonneg (Nat.cast_nonneg _) hVb0
    have hRV_le : (Rj j : ℝ) + roofEnvelope fbar Rbar ρ a.1 ≤ (Rj j : ℝ) + Vb := by linarith
    have habs_b := habs3 hR1 hVb0
    have hpow_RV23 : ((Rj j : ℝ) + Vb) ^ (d_deg + 2) ≤ ((Rj j : ℝ) + Vb) ^ (d_deg + 3) := by
      rw [show d_deg + 3 = (d_deg + 2) + 1 by omega, pow_succ]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    have hφ_a : |φ₁ (ηFun ga)| ≤
        4 * (C₀ + 1) ^ 2 * ((Rj j : ℝ) + Vb) ^ 2 * ‖d‖ ^ 2 * Real.exp |ηFun ga| := by
      have hab := (hη_norm a).trans (mul_le_mul_of_nonneg_left hRV_le (by positivity))
      have hsq0 := mul_self_le_mul_self (abs_nonneg _) hab
      rw [abs_mul_abs_self, ← sq] at hsq0
      have hsq : (ηFun ga) ^ 2 ≤ 4 * (C₀ + 1) ^ 2 * ((Rj j : ℝ) + Vb) ^ 2 * ‖d‖ ^ 2 :=
        hsq0.trans_eq (by ring)
      exact (abs_exp_taylor1_zero_le (ηFun ga)).trans
        (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le)
    have ht1 : |(μ j ga - μ j gb) * (Real.exp (aFun ga) * φ₁ (ηFun ga))| *
        Real.exp (α * roofEnvelope fbar Rbar ρ ga) ≤
        (4 * Lμ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2) * K3 * (Rj j : ℝ) ^ (d_deg + 3) *
          E_rem * Real.exp (α * Vb) * dist a.1 b.1 ^ γ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hm1 := (mul_le_mul_of_nonneg_right
        (mul_le_mul (hμ_h j a b hVab) (mul_le_mul_of_nonneg_left hφ_a (Real.exp_pos _).le)
          (by positivity) (by positivity))
        (Real.exp_pos _).le).trans_eq
        (show (Lμ * ((Rj j : ℝ) + Vb) ^ d_deg * dist a.1 b.1 ^ γ) *
            (Real.exp (aFun ga) *
              (4 * (C₀ + 1) ^ 2 * ((Rj j : ℝ) + Vb) ^ 2 * ‖d‖ ^ 2 * Real.exp |ηFun ga|)) *
            Real.exp (α * roofEnvelope fbar Rbar ρ ga) =
          (4 * Lμ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2 * dist a.1 b.1 ^ γ) *
            ((Rj j : ℝ) + Vb) ^ (d_deg + 2) *
            (Real.exp (aFun ga) * Real.exp |ηFun ga| *
              Real.exp (α * roofEnvelope fbar Rbar ρ ga)) by rw [pow_add]; ring)
      have hm2 := (hm1.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hpow_RV23 (by positivity))
        (hexp_sum_le a b hVab a a hVab hVab)
        (by positivity) (by positivity))).trans_eq
        (show (4 * Lμ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2 * dist a.1 b.1 ^ γ) *
            ((Rj j : ℝ) + Vb) ^ (d_deg + 3) *
            (E_rem * (Real.exp (-κ * Vb) * Real.exp (α * Vb))) =
          (4 * Lμ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2) *
            (((Rj j : ℝ) + Vb) ^ (d_deg + 3) * Real.exp (-κ * Vb)) *
            E_rem * Real.exp (α * Vb) * dist a.1 b.1 ^ γ by ring)
      exact hm2.trans (absorb_prod_step le_rfl hR1 (by positivity) hEr0.le
        (Real.exp_pos _).le (Real.rpow_nonneg dist_nonneg γ) hK3.le habs_b)
    have ht2a : |μ j gb * ((Real.exp (aFun ga) - Real.exp (aFun gb)) * φ₁ (ηFun ga))| *
        Real.exp (α * roofEnvelope fbar Rbar ρ ga) ≤
        (4 * Aμ * r_par * C₀ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2) * K3 * (Rj j : ℝ) ^ (d_deg + 3) *
          E_rem * Real.exp (α * Vb) * dist a.1 b.1 ^ γ := by
      rw [abs_mul, abs_mul]
      have ha_diff : |Real.exp (aFun ga) - Real.exp (aFun gb)| ≤
          r_par * C₀ * ((Rj j : ℝ) + Vb) * dist a.1 b.1 ^ γ *
            max (Real.exp (aFun ga)) (Real.exp (aFun gb)) := by
        have h2 : |aFun ga - aFun gb| ≤
            r_par * C₀ * ((Rj j : ℝ) + Vb) * dist a.1 b.1 ^ γ := by
          dsimp only [aFun]
          rw [show (p.1 * Φbar ga - p.2 * (Rj j : ℝ)) - (p.1 * Φbar gb - p.2 * (Rj j : ℝ)) =
            p.1 * (Φbar ga - Φbar gb) by ring, abs_mul]
          exact (mul_le_mul hp_norm1 (hΦ.2.2 j a b hVab) (abs_nonneg _) hr_par.le).trans_eq
            (by ring)
        exact (abs_exp_sub_le_max (aFun ga) (aFun gb)).trans
          (mul_le_mul_of_nonneg_right h2
            (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).le)
      have hmax_exp : max (Real.exp (aFun ga)) (Real.exp (aFun gb)) * Real.exp |ηFun ga| *
          Real.exp (α * roofEnvelope fbar Rbar ρ ga) ≤
          E_rem * (Real.exp (-κ * Vb) * Real.exp (α * Vb)) := by
        rcases max_choice (Real.exp (aFun ga)) (Real.exp (aFun gb)) with hm | hm <;> rw [hm]
        · exact hexp_sum_le a b hVab a a hVab hVab
        · exact hexp_sum_le a b hVab b a le_rfl hVab
      have hm1 := (mul_le_mul_of_nonneg_right
        (mul_le_mul (hμ_b j b) (mul_le_mul ha_diff hφ_a (abs_nonneg _) (by positivity))
          (by positivity) (by positivity))
        (Real.exp_pos _).le).trans_eq
        (show (Aμ * ((Rj j : ℝ) + Vb) ^ d_deg) *
            ((r_par * C₀ * ((Rj j : ℝ) + Vb) * dist a.1 b.1 ^ γ *
                max (Real.exp (aFun ga)) (Real.exp (aFun gb))) *
              (4 * (C₀ + 1) ^ 2 * ((Rj j : ℝ) + Vb) ^ 2 * ‖d‖ ^ 2 * Real.exp |ηFun ga|)) *
            Real.exp (α * roofEnvelope fbar Rbar ρ ga) =
          (4 * Aμ * r_par * C₀ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2 * dist a.1 b.1 ^ γ) *
            ((Rj j : ℝ) + Vb) ^ (d_deg + 3) *
            (max (Real.exp (aFun ga)) (Real.exp (aFun gb)) * Real.exp |ηFun ga| *
              Real.exp (α * roofEnvelope fbar Rbar ρ ga)) by
          rw [show d_deg + 3 = d_deg + 1 + 2 by omega, pow_add, pow_succ]; ring)
      have hm2 := (hm1.trans (mul_le_mul_of_nonneg_left hmax_exp (by positivity))).trans_eq
        (show (4 * Aμ * r_par * C₀ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2 * dist a.1 b.1 ^ γ) *
            ((Rj j : ℝ) + Vb) ^ (d_deg + 3) *
            (E_rem * (Real.exp (-κ * Vb) * Real.exp (α * Vb))) =
          (4 * Aμ * r_par * C₀ * (C₀ + 1) ^ 2 * ‖d‖ ^ 2) *
            (((Rj j : ℝ) + Vb) ^ (d_deg + 3) * Real.exp (-κ * Vb)) *
            E_rem * Real.exp (α * Vb) * dist a.1 b.1 ^ γ by ring)
      exact hm2.trans (absorb_prod_step le_rfl hR1 (by positivity) hEr0.le
        (Real.exp_pos _).le (Real.rpow_nonneg dist_nonneg γ) hK3.le habs_b)
    have ht2b : |μ j gb * (Real.exp (aFun gb) * (φ₁ (ηFun ga) - φ₁ (ηFun gb)))| *
        Real.exp (α * roofEnvelope fbar Rbar ρ ga) ≤
        (2 * Aμ * C₀ * (C₀ + 1) * ‖d‖ ^ 2) * K3 * (Rj j : ℝ) ^ (d_deg + 3) *
          E_rem * Real.exp (α * Vb) * dist a.1 b.1 ^ γ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hη_sub : |ηFun ga - ηFun gb| ≤
          ‖d‖ * C₀ * ((Rj j : ℝ) + Vb) * dist a.1 b.1 ^ γ := by
        dsimp only [ηFun]
        rw [show (d.1 * Φbar ga - d.2 * (Rj j : ℝ)) - (d.1 * Φbar gb - d.2 * (Rj j : ℝ)) =
          d.1 * (Φbar ga - Φbar gb) by ring, abs_mul]
        exact (mul_le_mul hd1 (hΦ.2.2 j a b hVab) (abs_nonneg _) (norm_nonneg d)).trans_eq
          (by ring)
      have hmax_η : max |ηFun ga| |ηFun gb| ≤ 2 * ‖d‖ * (C₀ + 1) * ((Rj j : ℝ) + Vb) :=
        max_le ((hη_norm a).trans (mul_le_mul_of_nonneg_left hRV_le (by positivity)))
          (hη_norm b)
      have hφ_sub : |φ₁ (ηFun ga) - φ₁ (ηFun gb)| ≤
          2 * C₀ * (C₀ + 1) * ‖d‖ ^ 2 * ((Rj j : ℝ) + Vb) ^ 2 * dist a.1 b.1 ^ γ *
            Real.exp (max |ηFun ga| |ηFun gb|) :=
        (abs_exp_taylor1_sub_le (ηFun ga) (ηFun gb)).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul hη_sub hmax_η (by positivity) (by positivity))
          (Real.exp_pos _).le).trans_eq (by ring))
      have hexp_max_η : Real.exp (aFun gb) * Real.exp (max |ηFun ga| |ηFun gb|) *
          Real.exp (α * roofEnvelope fbar Rbar ρ ga) ≤
          E_rem * (Real.exp (-κ * Vb) * Real.exp (α * Vb)) := by
        rcases max_choice |ηFun ga| |ηFun gb| with hm | hm <;> rw [hm]
        · exact hexp_sum_le a b hVab b a le_rfl hVab
        · exact hexp_sum_le a b hVab b b le_rfl le_rfl
      have hm1 := (mul_le_mul_of_nonneg_right
        (mul_le_mul (hμ_b j b) (mul_le_mul_of_nonneg_left hφ_sub (Real.exp_pos _).le)
          (by positivity) (by positivity))
        (Real.exp_pos _).le).trans_eq
        (show (Aμ * ((Rj j : ℝ) + Vb) ^ d_deg) *
            (Real.exp (aFun gb) *
              (2 * C₀ * (C₀ + 1) * ‖d‖ ^ 2 * ((Rj j : ℝ) + Vb) ^ 2 * dist a.1 b.1 ^ γ *
                Real.exp (max |ηFun ga| |ηFun gb|))) *
            Real.exp (α * roofEnvelope fbar Rbar ρ ga) =
          (2 * Aμ * C₀ * (C₀ + 1) * ‖d‖ ^ 2 * dist a.1 b.1 ^ γ) *
            ((Rj j : ℝ) + Vb) ^ (d_deg + 2) *
            (Real.exp (aFun gb) * Real.exp (max |ηFun ga| |ηFun gb|) *
              Real.exp (α * roofEnvelope fbar Rbar ρ ga)) by rw [pow_add]; ring)
      have hm2 := (hm1.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hpow_RV23 (by positivity))
        hexp_max_η (by positivity) (by positivity))).trans_eq
        (show (2 * Aμ * C₀ * (C₀ + 1) * ‖d‖ ^ 2 * dist a.1 b.1 ^ γ) *
            ((Rj j : ℝ) + Vb) ^ (d_deg + 3) *
            (E_rem * (Real.exp (-κ * Vb) * Real.exp (α * Vb))) =
          (2 * Aμ * C₀ * (C₀ + 1) * ‖d‖ ^ 2) *
            (((Rj j : ℝ) + Vb) ^ (d_deg + 3) * Real.exp (-κ * Vb)) *
            E_rem * Real.exp (α * Vb) * dist a.1 b.1 ^ γ by ring)
      exact hm2.trans (absorb_prod_step le_rfl hR1 (by positivity) hEr0.le
        (Real.exp_pos _).le (Real.rpow_nonneg dist_nonneg γ) hK3.le habs_b)
    have hsplit : remFun ga - remFun gb =
        (μ j ga - μ j gb) * (Real.exp (aFun ga) * φ₁ (ηFun ga)) +
        (μ j gb * ((Real.exp (aFun ga) - Real.exp (aFun gb)) * φ₁ (ηFun ga)) +
          μ j gb * (Real.exp (aFun gb) * (φ₁ (ηFun ga) - φ₁ (ηFun gb)))) := by
      dsimp only [remFun]; ring
    rw [hsplit]
    have htri : |(μ j ga - μ j gb) * (Real.exp (aFun ga) * φ₁ (ηFun ga)) +
        (μ j gb * ((Real.exp (aFun ga) - Real.exp (aFun gb)) * φ₁ (ηFun ga)) +
          μ j gb * (Real.exp (aFun gb) * (φ₁ (ηFun ga) - φ₁ (ηFun gb))))| ≤
        |(μ j ga - μ j gb) * (Real.exp (aFun ga) * φ₁ (ηFun ga))| +
        (|μ j gb * ((Real.exp (aFun ga) - Real.exp (aFun gb)) * φ₁ (ηFun ga))| +
          |μ j gb * (Real.exp (aFun gb) * (φ₁ (ηFun ga) - φ₁ (ηFun gb)))|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    exact ((mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le).trans_eq
      (by ring)).trans ((add_le_add ht1 (add_le_add ht2a ht2b)).trans_eq
      (by dsimp only [K_L]; ring))

/-- Term-by-term Fréchet differentiability of `generalTiltedCLM` on
`Metric.ball 0 (tiltedRadius ρ α δ₀ C₀)`. -/
lemma hasFDerivAt_generalTiltedCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {μ : J → Q → ℝ} {d_deg : ℕ} {Aμ Lμ : ℝ}
    (hμ : h.IsPolyBranch Rbar Rj ρ γ μ d_deg Aμ Lμ)
    {p : ℝ × ℝ} (hp : p ∈ Metric.ball (0 : ℝ × ℝ) (tiltedRadius ρ α δ₀ C₀)) :
    HasFDerivAt
      (h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j x ↦ μ j x * Φbar x) p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j x ↦ μ j x * (-(Rj j : ℝ))) p))
      p := by
  have hC₀ : 0 < C₀ := hΦ.1
  have hr_par : 0 < tiltedRadius ρ α δ₀ C₀ := tiltedRadius_pos hρ1 hα0 hδ₀ hC₀
  rw [Metric.mem_ball, dist_zero_right] at hp
  rcases norm_le_tiltedRadius_bounds hC₀ hp.le with ⟨_, hp_δ, hp_α⟩
  have ht_dom_p : |p.1| * C₀ ≤ α * (1 - ρ) / 2 := by
    have h0 : 0 ≤ |p.1| := abs_nonneg p.1
    have h1 : 0 ≤ α * (1 - ρ) / 8 := by have := sub_pos.mpr hρ1; positivity
    linarith [show |p.1| * C₀ + |p.1| = |p.1| * (C₀ + 1) by ring]
  have hp_dom : |p.1| * C₀ - p.2 ≤ δ₀ := by linarith [neg_abs_le p.2, hδ₀]
  have hκ : 0 < α * (1 - ρ) / 2 := by have := sub_pos.mpr hρ1; positivity
  obtain ⟨K2, hK2, habs2⟩ := add_pow_mul_exp_neg_le hκ (d_deg + 2)
  obtain ⟨K3, hK3, habs3⟩ := add_pow_mul_exp_neg_le hκ (d_deg + 3)
  have hA0 := hμ.1; have hL0 := hμ.2.1
  have hsum_deg3 :=
    summable_piece_pow_mul_exp (fun _ ↦ measureReal_nonneg) hδ₀ hSum_high (d_deg + 3)
  let r_par : ℝ := tiltedRadius ρ α δ₀ C₀
  let K_B : ℝ := 4 * Aμ * (C₀ + 1) ^ 2 * K2
  let K_L : ℝ := (4 * Lμ * (C₀ + 1) ^ 2 + 4 * Aμ * r_par * C₀ * (C₀ + 1) ^ 2 +
    2 * Aμ * C₀ * (C₀ + 1)) * K3
  have hw0 := h.weightUpperConst_pos
  have hlip0 := h.normWeightLip_nonneg
  let K_rem_const : ℝ := h.weightUpperConst * ((2 + h.normWeightLip) * K_B + K_L)
  have hK_rem0 : 0 ≤ K_rem_const := by positivity
  let C_tot : ℝ := K_rem_const * ∑' j : J, νbar.real (P j) *
    ((Rj j : ℝ) ^ (d_deg + 3) * Real.exp ((α + δ₀) * (Rj j : ℝ)))
  have hC_tot0 : 0 ≤ C_tot :=
    mul_nonneg hK_rem0 (tsum_nonneg fun _ ↦
      mul_nonneg measureReal_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (Real.exp_pos _).le))
  refine hasFDerivAt_of_quad_bound_aux hr_par hC_tot0 fun d hd ↦ ?_
  rcases norm_le_tiltedRadius_bounds hC₀ hd.le with ⟨_, hd_δ, hd_α⟩
  have ht_dom_pd : |(p + d).1| * C₀ ≤ α * (1 - ρ) / 2 := by
    have h1 : |(p + d).1| * C₀ ≤ |p.1| * C₀ + |d.1| * C₀ :=
      (mul_le_mul_of_nonneg_right (abs_add_le p.1 d.1) hC₀.le).trans_eq (add_mul _ _ _)
    have hp0 : |p.1| * C₀ ≤ α * (1 - ρ) / 8 :=
      (show |p.1| * C₀ ≤ |p.1| * (C₀ + 1) by linarith [abs_nonneg p.1]).trans hp_α
    have hd0 : |d.1| * C₀ ≤ α * (1 - ρ) / 8 :=
      (show |d.1| * C₀ ≤ |d.1| * (C₀ + 1) by linarith [abs_nonneg d.1]).trans hd_α
    have h2 : 0 ≤ α * (1 - ρ) / 4 := by have := sub_pos.mpr hρ1; positivity
    linarith
  have hpd_dom : |(p + d).1| * C₀ - (p + d).2 ≤ δ₀ := by
    have h1 : |(p + d).1| * C₀ ≤ |p.1| * C₀ + |d.1| * C₀ :=
      (mul_le_mul_of_nonneg_right (abs_add_le p.1 d.1) hC₀.le).trans_eq (add_mul _ _ _)
    have h2 : -(p + d).2 ≤ |p.2| + |d.2| := by
      change -(p.2 + d.2) ≤ |p.2| + |d.2|
      linarith [neg_abs_le p.2, neg_abs_le d.2]
    linarith [hδ₀]
  have hS_pd := h.summable_generalBranchCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
    hΦ hμ ht_dom_pd hpd_dom
  have hS_p := h.summable_generalBranchCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
    hΦ hμ ht_dom_p hp_dom
  have hS_t := h.summable_generalBranchCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
    hΦ (h.isPolyBranch_mul_obs hΦ hμ) ht_dom_p hp_dom
  have hS_s := h.summable_generalBranchCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
    hΦ (h.isPolyBranch_mul_neg_roof hμ) ht_dom_p hp_dom
  obtain ⟨_, _, _, _, hbb_pd⟩ :=
    h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0 hΦ hμ ht_dom_pd
  obtain ⟨_, _, _, _, hbb_p⟩ :=
    h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0 hΦ hμ ht_dom_p
  obtain ⟨_, _, _, _, hbb_t⟩ := h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0
    hΦ (h.isPolyBranch_mul_obs hΦ hμ) ht_dom_p
  obtain ⟨_, _, _, _, hbb_s⟩ := h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0
    hΦ (h.isPolyBranch_mul_neg_roof hμ) ht_dom_p
  change ‖h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ (p + d) -
      h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ p -
      (d.1 • h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j x ↦ μ j x * Φbar x) p +
        d.2 • h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
          (fun j x ↦ μ j x * (-(Rj j : ℝ))) p)‖ ≤ C_tot * ‖d‖ ^ 2
  unfold generalTiltedCLM
  rw [← hS_t.tsum_const_smul d.1, ← hS_s.tsum_const_smul d.2,
    ← (hS_t.const_smul d.1).tsum_add (hS_s.const_smul d.2),
    ← hS_pd.tsum_sub hS_p,
    ← (hS_pd.sub hS_p).tsum_sub ((hS_t.const_smul d.1).add (hS_s.const_smul d.2))]
  have hrem_norm : ∀ j : J,
      ‖(h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j (p + d) -
          h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j p) -
        (d.1 • h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j x ↦ μ j x * Φbar x) j p +
          d.2 • h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
            (fun j x ↦ μ j x * (-(Rj j : ℝ))) j p)‖ ≤
      (K_rem_const * ‖d‖ ^ 2) *
        (νbar.real (P j) * ((Rj j : ℝ) ^ (d_deg + 3) * Real.exp ((α + δ₀) * (Rj j : ℝ)))) := by
    intro j
    have hbb_rem := h.hasBranchBounds_taylor_rem hRj1 hRj_eq hρ0 hρ1 hα0 hδ₀ hΦ hμ hK2 hK3
      habs2 habs3 hp.le hd.le j
    let remFun : Q → ℝ := fun x ↦ μ j x * (Real.exp (p.1 * Φbar x - p.2 * (Rj j : ℝ)) *
      (Real.exp (d.1 * Φbar x - d.2 * (Rj j : ℝ)) - 1 - (d.1 * Φbar x - d.2 * (Rj j : ℝ))))
    have heq_op :
        (h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j (p + d) -
          h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j p) -
        (d.1 • h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j x ↦ μ j x * Φbar x) j p +
          d.2 • h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
            (fun j x ↦ μ j x * (-(Rj j : ℝ))) j p) =
        h.branchOp hRj_eq hρ0 hα0 hγ0 hγ1 j remFun := by
      ext v : 1
      refine WeightedHolder.ext fun y ↦ ?_
      change ((h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j (p + d) v y -
          h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j p v y) -
        (d.1 * h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j x ↦ μ j x * Φbar x) j p v y +
          d.2 * h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
            (fun j x ↦ μ j x * (-(Rj j : ℝ))) j p v y)) =
        h.branchOp hRj_eq hρ0 hα0 hγ0 hγ1 j remFun v y
      unfold generalBranchCLM
      rw [h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb_pd j) v y,
        h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb_p j) v y,
        h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb_t j) v y,
        h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 (hbb_s j) v y,
        h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hbb_rem v y]
      have hexp_split :
          Real.exp ((p + d).1 * Φbar (h.inverseBranch j y.1) - (p + d).2 * (Rj j : ℝ)) =
            Real.exp (p.1 * Φbar (h.inverseBranch j y.1) - p.2 * (Rj j : ℝ)) *
              Real.exp (d.1 * Φbar (h.inverseBranch j y.1) - d.2 * (Rj j : ℝ)) := by
        rw [← Real.exp_add]; congr 1
        simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hexp_split]; ring
    rw [heq_op]
    refine (h.norm_branchOp_le_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hbb_rem).trans_eq ?_
    change h.weightUpperConst * νbar.real (P j) *
      ((2 + h.normWeightLip) *
        (K_B * ‖d‖ ^ 2 * (Rj j : ℝ) ^ (d_deg + 3) * Real.exp ((α + δ₀) * (Rj j : ℝ))) +
        K_L * ‖d‖ ^ 2 * (Rj j : ℝ) ^ (d_deg + 3) * Real.exp ((α + δ₀) * (Rj j : ℝ))) =
      (K_rem_const * ‖d‖ ^ 2) *
        (νbar.real (P j) * ((Rj j : ℝ) ^ (d_deg + 3) * Real.exp ((α + δ₀) * (Rj j : ℝ))))
    ring
  have hsum_rem_norm : Summable (fun j : J ↦
      ‖(h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j (p + d) -
          h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j p) -
        (d.1 • h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j x ↦ μ j x * Φbar x) j p +
          d.2 • h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
            (fun j x ↦ μ j x * (-(Rj j : ℝ))) j p)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hrem_norm
      (hsum_deg3.mul_left (K_rem_const * ‖d‖ ^ 2))
  calc ‖∑' j : J, _‖ ≤ ∑' j : J, ‖_‖ := norm_tsum_le_tsum_norm hsum_rem_norm
    _ ≤ ∑' j : J, (K_rem_const * ‖d‖ ^ 2) *
          (νbar.real (P j) * ((Rj j : ℝ) ^ (d_deg + 3) * Real.exp ((α + δ₀) * (Rj j : ℝ)))) :=
        hsum_rem_norm.tsum_le_tsum hrem_norm (hsum_deg3.mul_left _)
    _ = C_tot * ‖d‖ ^ 2 := by rw [tsum_mul_left]; dsimp only [C_tot]; ring

/-- `C^2` regularity of `tiltedFamily` on the open ball `Metric.ball 0 (tiltedRadius ρ α δ₀ C₀)`. -/
theorem contDiffAt_two_tiltedFamily (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Metric.ball (0 : ℝ × ℝ) (tiltedRadius ρ α δ₀ C₀)) :
    ContDiffAt ℝ 2 (h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar) p₀ := by
  set B_ball : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) (tiltedRadius ρ α δ₀ C₀)
  have hB_nhds : B_ball ∈ 𝓝 p₀ := Metric.isOpen_ball.mem_nhds hp₀
  have hC1_gen : ∀ {μ : J → Q → ℝ} {d_deg : ℕ} {Aμ Lμ : ℝ},
      h.IsPolyBranch Rbar Rj ρ γ μ d_deg Aμ Lμ →
      ∀ {q : ℝ × ℝ}, q ∈ B_ball →
      ContDiffAt ℝ 1 (h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ) q := by
    intro μ d_deg Aμ Lμ hμ q hq
    let Gt := h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j x ↦ μ j x * Φbar x)
    let Gs := h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j x ↦ μ j x * (-(Rj j : ℝ)))
    rw [contDiffAt_one_iff]
    refine ⟨fun r ↦ smulRightCLM (ContinuousLinearMap.fst ℝ ℝ ℝ) (Gt r) +
      smulRightCLM (ContinuousLinearMap.snd ℝ ℝ ℝ) (Gs r),
      B_ball, Metric.isOpen_ball.mem_nhds hq, ?_, fun r hr ↦ ?_⟩
    · refine ContinuousOn.add
        ((smulRightCLM (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp_continuousOn
          fun r hr ↦ (h.hasFDerivAt_generalTiltedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀
            hSum_high hΦ (h.isPolyBranch_mul_obs hΦ hμ) hr).continuousAt.continuousWithinAt)
        ((smulRightCLM (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp_continuousOn
          fun r hr ↦ (h.hasFDerivAt_generalTiltedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀
            hSum_high hΦ (h.isPolyBranch_mul_neg_roof hμ) hr).continuousAt.continuousWithinAt)
    · simpa only [smulRightCLM_apply] using
        h.hasFDerivAt_generalTiltedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ hμ hr
  have h2_eq : (2 : ℕ∞ω) = (1 : ℕ) + 1 := rfl
  have h1_poly := h.isPolyBranch_const_one Rbar Rj ρ γ
  rw [show h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar =
      h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun _ _ ↦ 1) from rfl,
    h2_eq, contDiffAt_succ_iff_hasFDerivAt]
  let L_t := h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun _ x ↦ (1 : ℝ) * Φbar x)
  let L_s := h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j _ ↦ (1 : ℝ) * (-(Rj j : ℝ)))
  refine ⟨fun q ↦ smulRightCLM (ContinuousLinearMap.fst ℝ ℝ ℝ) (L_t q) +
    smulRightCLM (ContinuousLinearMap.snd ℝ ℝ ℝ) (L_s q),
    ⟨B_ball, hB_nhds, fun q hq ↦ by
      simpa only [smulRightCLM_apply] using
        h.hasFDerivAt_generalTiltedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ h1_poly hq⟩,
    ?_⟩
  change ContDiffAt ℝ 1 (fun q ↦ smulRightCLM (ContinuousLinearMap.fst ℝ ℝ ℝ) (L_t q) +
    smulRightCLM (ContinuousLinearMap.snd ℝ ℝ ℝ) (L_s q)) p₀
  exact (((smulRightCLM (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.contDiffAt).comp p₀
    (hC1_gen (h.isPolyBranch_mul_obs hΦ h1_poly) hp₀)).add
    (((smulRightCLM (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contDiffAt).comp p₀
      (hC1_gen (h.isPolyBranch_mul_neg_roof h1_poly) hp₀))

end IsFullBranchGibbsMarkov

end TiltedFamilyC2

end Dynamics

end
