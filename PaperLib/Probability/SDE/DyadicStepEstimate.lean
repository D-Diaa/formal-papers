/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicDirichlet.DoublePenalizedLimit
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.SDE.PenalizedSemigroupEst

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ParabolicDirichlet.CylinderSchauder
import PaperLib.Analysis.ParabolicDirichlet.LeviSeed
import PaperLib.Probability.SDE.ParabolicIncrementEst

/-!
# Dyadic One-Step Feynman–Kac Error Estimate for Penalized Parabolic Solutions

This module establishes the pathwise localized-SDE increment identity on dyadic grids and the
quantitative `O(h^{1 + θ})` one-step Feynman–Kac martingale error estimate for the penalized
semigroup solution `penalizedVal Q b k m t φ` evaluated along a filtered drift-diffusion stopped
upon exiting `midExhaustion Q k`.

## Main definitions

* `PaperLib.ProbabilityTheory.dyadicPt`: the dyadic grid point `j * t₁ / 2^n` in `ℝ≥0`.

## Main results

* `PaperLib.ProbabilityTheory.dyadicPt_coe`, `PaperLib.ProbabilityTheory.dyadicPt_zero`,
  `PaperLib.ProbabilityTheory.dyadicPt_pow`, `PaperLib.ProbabilityTheory.dyadicPt_mono`,
  `PaperLib.ProbabilityTheory.dyadicPt_le`, `PaperLib.ProbabilityTheory.dyadicPt_succ_sub`:
  elementary properties of dyadic grid points.
* `PaperLib.ProbabilityTheory.one_step_feynman_kac_error`: uniform `O((t₁ / 2^n)^{1 + θ})` bound
  on the expectation of each stopped dyadic increment of the exponentially discounted penalized
  semigroup value.

## References

* A. Friedman, *Stochastic Differential Equations and Applications*, Vol. 1, Academic Press,
  New York (1975), Ch. 6.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland Mathematical Library **24**, North-Holland, Amsterdam (1989), Ch. IV & Ch. VI.
* D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren der
  mathematischen Wissenschaften **233**, Springer-Verlag, Berlin (1979), Ch. 3 & Ch. 7.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.PDE TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime TauCeti.Probability
  Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Dyadic Grid and Pathwise Localized-SDE Increments -/

section DyadicGrid

/-- The `j`-th dyadic grid point `j * t₁ / 2^n` on `[0, t₁]`. -/
@[expose] def dyadicPt (t₁ : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  ⟨((j : ℝ) * (t₁ : ℝ)) / (2 : ℝ) ^ n, by positivity⟩

/-- Real coercion of `dyadicPt t₁ n j`. -/
theorem dyadicPt_coe (t₁ : ℝ≥0) (n j : ℕ) :
    (dyadicPt t₁ n j : ℝ) = ((j : ℝ) * (t₁ : ℝ)) / (2 : ℝ) ^ n := rfl

/-- Zero index gives `0`. -/
theorem dyadicPt_zero (t₁ : ℝ≥0) (n : ℕ) : dyadicPt t₁ n 0 = 0 := by
  ext
  change ((0 : ℕ) * (t₁ : ℝ)) / (2 : ℝ) ^ n = (0 : ℝ)
  simp

/-- Terminal index `2^n` gives `t₁`. -/
theorem dyadicPt_pow (t₁ : ℝ≥0) (n : ℕ) : dyadicPt t₁ n (2 ^ n) = t₁ := by
  ext
  change (((2 ^ n : ℕ) : ℝ) * (t₁ : ℝ)) / (2 : ℝ) ^ n = (t₁ : ℝ)
  push_cast
  exact mul_div_cancel_left₀ (t₁ : ℝ) (by positivity)

/-- Monotonicity of `dyadicPt t₁ n` in the step index. -/
theorem dyadicPt_mono (t₁ : ℝ≥0) (n : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    dyadicPt t₁ n j₁ ≤ dyadicPt t₁ n j₂ := by
  change ((j₁ : ℝ) * (t₁ : ℝ)) / (2 : ℝ) ^ n ≤ ((j₂ : ℝ) * (t₁ : ℝ)) / (2 : ℝ) ^ n
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (NNReal.coe_nonneg t₁)) (by positivity)

/-- Upper bound `dyadicPt t₁ n j ≤ t₁` for `j ≤ 2^n`. -/
theorem dyadicPt_le (t₁ : ℝ≥0) (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) :
    dyadicPt t₁ n j ≤ t₁ := by
  simpa only [dyadicPt_pow] using dyadicPt_mono t₁ n hj

/-- Constant step size `dyadicPt t₁ n (j + 1) - dyadicPt t₁ n j = t₁ / 2^n`. -/
theorem dyadicPt_succ_sub (t₁ : ℝ≥0) (n j : ℕ) :
    (dyadicPt t₁ n (j + 1) : ℝ) - (dyadicPt t₁ n j : ℝ) = (t₁ : ℝ) / (2 : ℝ) ^ n := by
  simp only [dyadicPt_coe, Nat.cast_add, Nat.cast_one]
  ring

private lemma ae_pathwise_sde_on_dyadic {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι}
    {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ)
    {T t₁ : ℝ≥0} (ht₁T : t₁ ≤ T)
    (hX_cont : ∀ ω, Continuous (X ω))
    (hB_cont : ∀ i : ι, ∀ᵐ ω ∂P, Continuous (B i · ω))
    (hSDE : ∀ (i : ι) (s : ℝ≥0), s ≤ T → ∀ᵐ ω ∂P,
      IntervalIntegrable (fun u : ℝ ↦ b u (X ω u.toNNReal) i) volume 0 (s : ℝ) ∧
      X ω s i - X ω 0 i = B i s ω + ∫ u in (0 : ℝ)..(s : ℝ), b u (X ω u.toNNReal) i) :
    ∀ᵐ ω ∂P, (∀ i : ι, Continuous (B i · ω)) ∧
      ∀ (n j : ℕ), j ≤ 2 ^ n → ∀ r ∈ Icc (dyadicPt t₁ n j) t₁,
        (∀ u ∈ Ico (dyadicPt t₁ n j : ℝ) (r : ℝ),
          (u, X ω u.toNNReal) ∈ domainExhaustion Q (2 * k + 2)) →
        X ω r - X ω (dyadicPt t₁ n j) =
          (brownianVec B r ω - brownianVec B (dyadicPt t₁ n j) ω) +
            ∫ u in (dyadicPt t₁ n j : ℝ)..(r : ℝ), localizedDrift Q b k u (X ω u.toNNReal) := by
  have hB_all : ∀ᵐ ω ∂P, ∀ i : ι, Continuous (B i · ω) := ae_all_iff.mpr hB_cont
  have hSDE_dyn : ∀ᵐ ω ∂P, ∀ (i : ι) (p : ℕ × ℕ), p.2 ≤ 2 ^ p.1 →
      IntervalIntegrable (fun u : ℝ ↦ b u (X ω u.toNNReal) i) volume 0
        (dyadicPt t₁ p.1 p.2 : ℝ) ∧
      X ω (dyadicPt t₁ p.1 p.2) i - X ω 0 i =
        B i (dyadicPt t₁ p.1 p.2) ω +
          ∫ u in (0 : ℝ)..(dyadicPt t₁ p.1 p.2 : ℝ), b u (X ω u.toNNReal) i := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro p
    by_cases hp : p.2 ≤ 2 ^ p.1
    · filter_upwards [hSDE i (dyadicPt t₁ p.1 p.2) ((dyadicPt_le t₁ p.1 hp).trans ht₁T)]
        with ω hω _ using hω
    · exact Eventually.of_forall fun _ h ↦ (hp h).elim
  have hSDE_rat : ∀ᵐ ω ∂P, ∀ (i : ι) (q : ℚ), (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (t₁ : ℝ) →
      IntervalIntegrable (fun u : ℝ ↦ b u (X ω u.toNNReal) i) volume 0 (q : ℝ) ∧
      X ω (q : ℝ).toNNReal i - X ω 0 i =
        B i (q : ℝ).toNNReal ω + ∫ u in (0 : ℝ)..(q : ℝ), b u (X ω u.toNNReal) i := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro q
    by_cases hq : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t₁ : ℝ)
    · have hq_le : (q : ℝ).toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr hq.2).trans ht₁T
      filter_upwards [hSDE i (q : ℝ).toNNReal hq_le] with ω hω _ _
      simpa only [Real.coe_toNNReal (q : ℝ) hq.1] using hω
    · exact Eventually.of_forall fun _ h1 h2 ↦ (hq ⟨h1, h2⟩).elim
  obtain ⟨_, _, hglob0, _⟩ := exists_stage_drift_pot hb k
  have hbk_cont : Continuous (Function.uncurry (localizedDrift Q b k)) := hglob0.continuous_drift
  filter_upwards [hB_all, hSDE_dyn, hSDE_rat] with ω hBω hdyn hrat
  refine ⟨hBω, fun n j hj r hr hstay ↦ ?_⟩
  set s₀ : ℝ≥0 := dyadicPt t₁ n j
  have hbk_path_cont : Continuous (fun u : ℝ ↦ localizedDrift Q b k u (X ω u.toNNReal)) := by
    change Continuous (Function.uncurry (localizedDrift Q b k) ∘ fun u : ℝ ↦ (u, X ω u.toNNReal))
    exact hbk_cont.comp (continuous_id.prodMk ((hX_cont ω).comp continuous_real_toNNReal))
  rcases eq_or_lt_of_le hr.1 with heq | hlt
  · subst heq; simp
  · have hstep_q : ∀ (q : ℚ), (s₀ : ℝ) < (q : ℝ) → (q : ℝ) < (r : ℝ) → ∀ i : ι,
        X ω (q : ℝ).toNNReal i - X ω s₀ i =
          (B i (q : ℝ).toNNReal ω - B i s₀ ω) +
            ∫ u in (s₀ : ℝ)..(q : ℝ), localizedDrift Q b k u (X ω u.toNNReal) i := by
      intro q hsq hqr i
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := (NNReal.coe_nonneg s₀).trans hsq.le
      have hqt₁ : (q : ℝ) ≤ (t₁ : ℝ) := hqr.le.trans (NNReal.coe_le_coe.mpr hr.2)
      obtain ⟨hint_s, heq_s⟩ := hdyn i (n, j) hj
      obtain ⟨hint_q, heq_q⟩ := hrat i q hq0 hqt₁
      have hsplit :=
        intervalIntegral.integral_add_adjacent_intervals hint_s (hint_s.symm.trans hint_q)
      have hsub_eq : X ω (q : ℝ).toNNReal i - X ω s₀ i =
          (B i (q : ℝ).toNNReal ω - B i s₀ ω) +
            ∫ u in (s₀ : ℝ)..(q : ℝ), b u (X ω u.toNNReal) i := by
        linarith only [heq_s, heq_q, hsplit]
      rw [hsub_eq]; congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hsq.le] at hu
      rw [localizedDrift_eq_of_mem_domainExhaustion b k (hstay u ⟨hu.1, hu.2.trans_lt hqr⟩)]
    have hlt_real : (s₀ : ℝ) < (r : ℝ) := NNReal.coe_lt_coe.mpr hlt
    have hex_seq : ∃ q : ℕ → ℚ, (∀ l, (s₀ : ℝ) < (q l : ℝ) ∧ (q l : ℝ) < (r : ℝ)) ∧
        Tendsto (fun l ↦ (q l : ℝ)) atTop (𝓝 (r : ℝ)) := by
      have hpick : ∀ l : ℕ, ∃ q : ℚ,
          max (s₀ : ℝ) ((r : ℝ) - 1 / ((l : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < (r : ℝ) := fun l ↦
        exists_rat_btwn (max_lt hlt_real
          (by linarith only [show (0 : ℝ) < 1 / ((l : ℝ) + 1) by positivity]))
      choose q hq using hpick
      refine ⟨q, fun l ↦ ⟨(le_max_left _ _).trans_lt (hq l).1, (hq l).2⟩, ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun l : ℕ ↦ (r : ℝ) - 1 / ((l : ℝ) + 1)) (h := fun _ ↦ (r : ℝ)) ?_ tendsto_const_nhds
        (fun l ↦ ((le_max_right _ _).trans_lt (hq l).1).le) (fun l ↦ (hq l).2.le)
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨q, hq_btwn, hq_tend⟩ := hex_seq
    ext i
    have hcoord_int : (∫ u in (s₀ : ℝ)..(r : ℝ), localizedDrift Q b k u (X ω u.toNNReal)) i =
        ∫ u in (s₀ : ℝ)..(r : ℝ), localizedDrift Q b k u (X ω u.toNNReal) i :=
      ((EuclideanSpace.proj i).intervalIntegral_comp_comm
        (hbk_path_cont.intervalIntegrable (s₀ : ℝ) (r : ℝ))).symm
    simp only [PiLp.add_apply, PiLp.sub_apply, brownianVec_apply]
    rw [hcoord_int]
    have hq_nn : Tendsto (fun l ↦ (q l : ℝ).toNNReal) atTop (𝓝 r) := by
      simpa only [Function.comp_def, Real.toNNReal_coe] using
        (continuous_real_toNNReal.tendsto (r : ℝ)).comp hq_tend
    have hlhs : Tendsto (fun l ↦ X ω (q l : ℝ).toNNReal i - X ω s₀ i) atTop
        (𝓝 (X ω r i - X ω s₀ i)) :=
      ((((EuclideanSpace.proj i).continuous.comp (hX_cont ω)).tendsto r).comp hq_nn).sub
        tendsto_const_nhds
    have hrhs_B : Tendsto (fun l ↦ B i (q l : ℝ).toNNReal ω - B i s₀ ω) atTop
        (𝓝 (B i r ω - B i s₀ ω)) :=
      (((hBω i).tendsto r).comp hq_nn).sub tendsto_const_nhds
    have hbk_i_cont : Continuous (fun u : ℝ ↦ localizedDrift Q b k u (X ω u.toNNReal) i) :=
      (EuclideanSpace.proj i).continuous.comp hbk_path_cont
    have hrhs_int : Tendsto
        (fun l ↦ ∫ u in (s₀ : ℝ)..(q l : ℝ), localizedDrift Q b k u (X ω u.toNNReal) i) atTop
        (𝓝 (∫ u in (s₀ : ℝ)..(r : ℝ), localizedDrift Q b k u (X ω u.toNNReal) i)) :=
      ((intervalIntegral.continuous_primitive
        (fun a b ↦ hbk_i_cont.intervalIntegrable a b) (s₀ : ℝ)).tendsto (r : ℝ)).comp hq_tend
    have heq_l : (fun l ↦ X ω (q l : ℝ).toNNReal i - X ω s₀ i) =
        fun l ↦ (B i (q l : ℝ).toNNReal ω - B i s₀ ω) +
          ∫ u in (s₀ : ℝ)..(q l : ℝ), localizedDrift Q b k u (X ω u.toNNReal) i :=
      funext fun l ↦ hstep_q (q l) (hq_btwn l).1 (hq_btwn l).2 i
    rw [heq_l] at hlhs
    exact tendsto_nhds_unique hlhs (hrhs_B.add hrhs_int)

private lemma bad_step_implies_large_brownian {ι Ω : Type*} [Fintype ι]
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} {B : ι → ℝ≥0 → Ω → ℝ}
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ)
    {t₁ : ℝ≥0} {n j : ℕ} (hj : j < 2 ^ n)
    (hstep_lt : (t₁ : ℝ) / (2 : ℝ) ^ n < (1 / 2 : ℝ) * (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)))
    (hstep_M : M * ((t₁ : ℝ) / (2 : ℝ) ^ n) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)))
    {ω : Ω} (hX_cont : Continuous (X ω))
    (hsde : ∀ r ∈ Icc (dyadicPt t₁ n j) t₁,
      (∀ u ∈ Ico (dyadicPt t₁ n j : ℝ) (r : ℝ),
        (u, X ω u.toNNReal) ∈ domainExhaustion Q (2 * k + 2)) →
      X ω r - X ω (dyadicPt t₁ n j) =
        (brownianVec B r ω - brownianVec B (dyadicPt t₁ n j) ω) +
          ∫ u in (dyadicPt t₁ n j : ℝ)..(r : ℝ), localizedDrift Q b k u (X ω u.toNNReal))
    (hin : ((dyadicPt t₁ n j : ℝ), X ω (dyadicPt t₁ n j)) ∈ midExhaustion Q k)
    (hout : ∃ r ∈ Icc (dyadicPt t₁ n j) (dyadicPt t₁ n (j + 1)),
      ((r : ℝ), X ω r) ∉ domainExhaustion Q (2 * k + 2)) :
    ∃ r ∈ Icc (dyadicPt t₁ n j) (dyadicPt t₁ n (j + 1)),
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)) ≤
        ‖brownianVec B r ω - brownianVec B (dyadicPt t₁ n j) ω‖ := by
  set s₀ : ℝ≥0 := dyadicPt t₁ n j
  set s₁ : ℝ≥0 := dyadicPt t₁ n (j + 1)
  set r_k : ℝ := (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ))
  have hs₁t₁ : s₁ ≤ t₁ := dyadicPt_le t₁ n (Nat.succ_le_of_lt hj)
  set E_exit : Set ℝ≥0 := {r ∈ Icc s₀ s₁ | ((r : ℝ), X ω r) ∉ domainExhaustion Q (2 * k + 2)}
  have hE_ne : E_exit.Nonempty := by obtain ⟨r, hr, hnot⟩ := hout; exact ⟨r, hr, hnot⟩
  have hE_closed : IsClosed E_exit := by
    have hopen : IsOpen (domainExhaustion Q (2 * k + 2)) :=
      (isBoundedOpenSpaceTime_domainExhaustion hQ (2 * k + 2)).isOpen
    exact isClosed_Icc.inter
      (hopen.isClosed_compl.preimage (NNReal.continuous_coe.prodMk hX_cont))
  have hE_bdd : BddBelow E_exit := ⟨s₀, fun r hr ↦ hr.1.1⟩
  set r_star : ℝ≥0 := sInf E_exit
  have hr_mem : r_star ∈ E_exit := hE_closed.csInf_mem hE_ne hE_bdd
  have hstay_lt : ∀ u ∈ Ico (s₀ : ℝ) (r_star : ℝ),
      (u, X ω u.toNNReal) ∈ domainExhaustion Q (2 * k + 2) := by
    intro u hu
    by_contra hnot
    have hu_nn : 0 ≤ u := (NNReal.coe_nonneg s₀).trans hu.1
    have hu_mem : u.toNNReal ∈ E_exit := by
      refine ⟨⟨(Real.le_toNNReal_iff_coe_le hu_nn).mpr hu.1,
        Real.toNNReal_le_iff_le_coe.mpr (hu.2.le.trans (NNReal.coe_le_coe.mpr hr_mem.1.2))⟩, ?_⟩
      simpa only [Real.coe_toNNReal u hu_nn] using hnot
    have hle_r : (r_star : ℝ) ≤ u := by
      have h1 : (r_star : ℝ) ≤ (u.toNNReal : ℝ) := NNReal.coe_le_coe.mpr (csInf_le hE_bdd hu_mem)
      rwa [Real.coe_toNNReal u hu_nn] at h1
    linarith only [hu.2, hle_r]
  have heq := hsde r_star ⟨hr_mem.1.1, hr_mem.1.2.trans hs₁t₁⟩ hstay_lt
  obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
  have hM_drift : ∀ u z, ‖localizedDrift Q b k u z‖ ≤ M := (hglob 0).norm_drift_le
  have hint_bd : ‖∫ u in (s₀ : ℝ)..(r_star : ℝ), localizedDrift Q b k u (X ω u.toNNReal)‖ ≤
      M * ((t₁ : ℝ) / (2 : ℝ) ^ n) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := (s₀ : ℝ)) (b := (r_star : ℝ))
      (f := fun u : ℝ ↦ localizedDrift Q b k u (X ω u.toNNReal))
      fun u _ ↦ hM_drift u (X ω u.toNNReal)
    have h2 : |(r_star : ℝ) - (s₀ : ℝ)| ≤ (t₁ : ℝ) / (2 : ℝ) ^ n := by
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr_mem.1.1))]
      have hle : (r_star : ℝ) ≤ (s₁ : ℝ) := NNReal.coe_le_coe.mpr hr_mem.1.2
      linarith only [hle, dyadicPt_succ_sub t₁ n j]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hb.2.2.1)
  have hdist_ge : (1 / 2 : ℝ) * r_k ≤
      dist ((s₀ : ℝ), X ω s₀) ((r_star : ℝ), X ω r_star) := by
    have hinf_in : (3 / 2 : ℝ) * r_k < Metric.infDist ((s₀ : ℝ), X ω s₀) Qᶜ := hin.2
    have hinf_out : Metric.infDist ((r_star : ℝ), X ω r_star) Qᶜ ≤ r_k := by
      by_cases hQ_r : ((r_star : ℝ), X ω r_star) ∈ Q
      · by_contra hgt; push Not at hgt; exact hr_mem.2 ⟨hQ_r, hgt⟩
      · rw [Metric.infDist_zero_of_mem hQ_r]; positivity
    have hlip := Metric.infDist_le_infDist_add_dist (x := ((s₀ : ℝ), X ω s₀))
      (y := ((r_star : ℝ), X ω r_star)) (s := Qᶜ)
    linarith only [hinf_in, hinf_out, hlip]
  have htime_lt : dist (s₀ : ℝ) (r_star : ℝ) < (1 / 2 : ℝ) * r_k := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hr_mem.1.1)), neg_sub]
    have hle : (r_star : ℝ) ≤ (s₁ : ℝ) := NNReal.coe_le_coe.mpr hr_mem.1.2
    linarith only [hle, dyadicPt_succ_sub t₁ n j, hstep_lt]
  have hnormX_ge : (1 / 2 : ℝ) * r_k ≤ ‖X ω r_star - X ω s₀‖ := by
    rw [Prod.dist_eq] at hdist_ge
    have hsp : (1 / 2 : ℝ) * r_k ≤ dist (X ω s₀) (X ω r_star) := by
      rcases le_total (dist (s₀ : ℝ) (r_star : ℝ)) (dist (X ω s₀) (X ω r_star)) with h | h
      · rwa [max_eq_right h] at hdist_ge
      · rw [max_eq_left h] at hdist_ge; linarith only [hdist_ge, htime_lt]
    rwa [dist_comm, dist_eq_norm] at hsp
  refine ⟨r_star, hr_mem.1, ?_⟩
  have htri : ‖X ω r_star - X ω s₀‖ ≤
      ‖brownianVec B r_star ω - brownianVec B s₀ ω‖ +
        ‖∫ u in (s₀ : ℝ)..(r_star : ℝ), localizedDrift Q b k u (X ω u.toNNReal)‖ := by
    rw [heq]; exact norm_add_le _ _
  linarith only [hnormX_ge, htri, hint_bd, hstep_M]

end DyadicGrid

/-! ### 2. Martingale Main Term, Moment Bounds, and One-Step Error Estimate -/

section OneStepDecomposition

private lemma bilinear_expand_brownianVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L2 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ ι) :
    L2 v v = ∑ i : ι, ∑ l : ι,
      L2 (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) * (v i * v l) := by
  have hv : v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : L2 v = ∑ i : ι, v i • L2 (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul L2 (v i) _
  rw [h1, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  conv_lhs => arg 2; rw [hv]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  ring

private lemma opNorm_spatialSecondFDerivL_apply {ι : Type*} [Fintype ι]
    {γ : ℝ≥0} {a b_end : ℝ} {hab : a < b_end}
    (U : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ ι) a b_end) (v w : EuclideanSpace ℝ ι) :
    |spatialSecondFDerivL U p v w| ≤ ‖spatialSecondFDerivL U‖ * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  have h1 := ContinuousLinearMap.le_opNorm (spatialSecondFDerivL U p v) w
  have h2 := ContinuousLinearMap.le_opNorm (spatialSecondFDerivL U p) v
  exact h1.trans (mul_le_mul_of_nonneg_right
    (h2.trans (mul_le_mul_of_nonneg_right
      (HolderSpace.norm_apply_le (spatialSecondFDerivL U) p) (norm_nonneg v)))
    (norm_nonneg w))

private lemma abs_martingale_main_term_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ≥0} {a b_end : ℝ} {hab : a < b_end}
    (U : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hab)
    {s₀ s₁ : ℝ≥0} (hs₀₁ : s₀ ≤ s₁) (s₀_I : Icc a b_end)
    {A_j : Set Ω} {E0 : Ω → ℝ} (hE0_bd : ∀ ω, 0 ≤ E0 ω ∧ E0 ω ≤ 1)
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} {B : ι → ℝ≥0 → Ω → ℝ} (ω : Ω) :
    let h : ℝ := (s₁ : ℝ) - (s₀ : ℝ)
    let ΔB : EuclideanSpace ℝ ι := brownianVec B s₁ ω - brownianVec B s₀ ω
    |Set.indicator A_j (fun ω ↦
        E0 ω *
          (spatialFDerivL U (slabMk (X ω s₀) s₀_I) (brownianVec B s₁ ω - brownianVec B s₀ ω) +
            (1 / 2 : ℝ) * (spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
                (brownianVec B s₁ ω - brownianVec B s₀ ω)
                (brownianVec B s₁ ω - brownianVec B s₀ ω) -
              h * ∑ i : ι, spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
                (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)))) ω| ≤
      ‖spatialFDerivL U‖ * ‖ΔB‖ + ‖spatialSecondFDerivL U‖ * ‖ΔB‖ ^ 2 +
        ‖spatialSecondFDerivL U‖ * (Fintype.card ι : ℝ) * h := by
  intro h ΔB
  have hh_nn : 0 ≤ h := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs₀₁)
  by_cases hω : ω ∈ A_j
  · simp only [Set.indicator_of_mem hω, abs_mul, abs_of_nonneg (hE0_bd ω).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hE0_bd ω).2).trans ?_
    have hb1 : |spatialFDerivL U (slabMk (X ω s₀) s₀_I) ΔB| ≤ ‖spatialFDerivL U‖ * ‖ΔB‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right
          (BoundedContinuousFunction.norm_coe_le_norm (spatialFDerivL U) _) (norm_nonneg _))
    have hb2 : |spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I) ΔB ΔB| ≤
        ‖spatialSecondFDerivL U‖ * ‖ΔB‖ ^ 2 := by
      have h1 := opNorm_spatialSecondFDerivL_apply U (slabMk (X ω s₀) s₀_I) ΔB ΔB
      linarith only [h1, show ‖spatialSecondFDerivL U‖ * ‖ΔB‖ * ‖ΔB‖ =
        ‖spatialSecondFDerivL U‖ * ‖ΔB‖ ^ 2 by ring]
    have hb3 : |∑ i : ι, spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| ≤
        (Fintype.card ι : ℝ) * ‖spatialSecondFDerivL U‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i : ι, ‖spatialSecondFDerivL U‖ := Finset.sum_le_sum fun i _ ↦ by
          have h1 := opNorm_spatialSecondFDerivL_apply U (slabMk (X ω s₀) s₀_I)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
          have hsn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
          rw [hsn, mul_one, mul_one] at h1; exact h1
        _ = (Fintype.card ι : ℝ) * ‖spatialSecondFDerivL U‖ := by simp
    have htri1 := abs_add_le (spatialFDerivL U (slabMk (X ω s₀) s₀_I) ΔB)
      ((1 / 2 : ℝ) * (spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I) ΔB ΔB -
        h * ∑ i : ι, spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)))
    have htri2 := abs_sub (spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I) ΔB ΔB)
      (h * ∑ i : ι, spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at htri1
    rw [abs_mul, abs_of_nonneg hh_nn] at htri2
    have hmul3 : h * |∑ i : ι, spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| ≤
        ‖spatialSecondFDerivL U‖ * (Fintype.card ι : ℝ) * h := by
      exact (mul_le_mul_of_nonneg_left hb3 hh_nn).trans_eq (by ring)
    have h4 : 0 ≤ ‖spatialSecondFDerivL U‖ * ‖ΔB‖ ^ 2 := by positivity
    have h5 : 0 ≤ ‖spatialSecondFDerivL U‖ * (Fintype.card ι : ℝ) * h := by positivity
    linarith only [htri1, htri2, hb1, hb2, hmul3, h4, h5]
  · simp only [Set.indicator_of_notMem hω, abs_zero]
    positivity

private lemma martingale_main_term_integral_zero {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {γ : ℝ≥0} {a b_end : ℝ} {hab : a < b_end}
    (U : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hab)
    {s₀ s₁ : ℝ≥0} (hs₀₁ : s₀ ≤ s₁) (s₀_I : Icc a b_end)
    {A_j : Set Ω} (hAj_meas : MeasurableSet[ℱ s₀] A_j)
    {E0 : Ω → ℝ} (hE0_meas : Measurable[ℱ s₀] E0) (hE0_bd : ∀ ω, 0 ≤ E0 ω ∧ E0 ω ≤ 1)
    (hX_s₀ : Measurable[ℱ s₀] (fun ω ↦ X ω s₀))
    (hB_filt : IsFilteredIndepPreBrownian ℱ B P) :
    let h : ℝ := (s₁ : ℝ) - (s₀ : ℝ)
    let M_main : Ω → ℝ := fun ω ↦
      Set.indicator A_j (fun ω ↦
        E0 ω *
          (spatialFDerivL U (slabMk (X ω s₀) s₀_I) (brownianVec B s₁ ω - brownianVec B s₀ ω) +
            (1 / 2 : ℝ) * (spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
                (brownianVec B s₁ ω - brownianVec B s₀ ω)
                (brownianVec B s₁ ω - brownianVec B s₀ ω) -
              h * ∑ i : ι, spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
                (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)))) ω
    Integrable M_main P ∧ ∫ ω, M_main ω ∂P = 0 := by
  intro h M_main
  have := hB_filt.isProbabilityMeasure
  have hh_nn : 0 ≤ h := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs₀₁)
  set N_1 : ℝ := ‖spatialFDerivL U‖
  set N_2 : ℝ := ‖spatialSecondFDerivL U‖
  let c1 : ι → Ω → ℝ := fun i ω ↦ Set.indicator A_j (fun ω ↦
    E0 ω * spatialFDerivL U (slabMk (X ω s₀) s₀_I) (EuclideanSpace.single i 1)) ω
  let c2 : ι → ι → Ω → ℝ := fun i l ω ↦ Set.indicator A_j (fun ω ↦
    (1 / 2 : ℝ) * (E0 ω * spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
      (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) ω
  have hc1_meas : ∀ i : ι, Measurable[ℱ s₀] (c1 i) := fun i ↦ by
    refine Measurable.indicator ?_ hAj_meas
    have hc : Continuous (fun z : EuclideanSpace ℝ ι ↦
        spatialFDerivL U (slabMk z s₀_I) (EuclideanSpace.single i 1)) :=
      ((spatialFDerivL U).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).clm_apply continuous_const
    exact hE0_meas.mul (hc.measurable.comp hX_s₀)
  have hc2_meas : ∀ i l : ι, Measurable[ℱ s₀] (c2 i l) := fun i l ↦ by
    refine Measurable.indicator ?_ hAj_meas
    have hc : Continuous (fun z : EuclideanSpace ℝ ι ↦
        spatialSecondFDerivL U (slabMk z s₀_I)
          (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) :=
      (((spatialSecondFDerivL U).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).clm_apply
        continuous_const).clm_apply continuous_const
    exact (hE0_meas.mul (hc.measurable.comp hX_s₀)).const_mul (1 / 2 : ℝ)
  have h1_bd : ∀ i ω, |c1 i ω| ≤ N_1 := fun i ω ↦ by
    dsimp only [c1]
    by_cases hω : ω ∈ A_j
    · rw [Set.indicator_of_mem hω, abs_mul, abs_of_nonneg (hE0_bd ω).1]
      have hle := ContinuousLinearMap.le_opNorm (spatialFDerivL U (slabMk (X ω s₀) s₀_I))
        (EuclideanSpace.single i (1 : ℝ))
      have hsn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [hsn, mul_one, Real.norm_eq_abs] at hle
      exact (mul_le_of_le_one_left (abs_nonneg _) (hE0_bd ω).2).trans
        (hle.trans (BoundedContinuousFunction.norm_coe_le_norm (spatialFDerivL U) _))
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact norm_nonneg _
  have h2_bd : ∀ i l ω, |c2 i l ω| ≤ N_2 := fun i l ω ↦ by
    dsimp only [c2]
    by_cases hω : ω ∈ A_j
    · rw [Set.indicator_of_mem hω, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_mul, abs_of_nonneg (hE0_bd ω).1]
      have h1 := opNorm_spatialSecondFDerivL_apply U (slabMk (X ω s₀) s₀_I)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))
      have hs1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      have hs2 : ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := by simp
      rw [hs1, hs2, mul_one, mul_one] at h1
      have h3 := (mul_le_of_le_one_left (abs_nonneg _) (hE0_bd ω).2).trans h1
      linarith only [h3, norm_nonneg (spatialSecondFDerivL U)]
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact norm_nonneg _
  have hdecomp : M_main = fun ω ↦
      (∑ i : ι, c1 i ω * (B i s₁ ω - B i s₀ ω)) +
      (∑ i : ι, ∑ l : ι, c2 i l ω * ((B i s₁ ω - B i s₀ ω) * (B l s₁ ω - B l s₀ ω))) -
      (∑ i : ι, h * c2 i i ω) := by
    ext ω
    by_cases hω : ω ∈ A_j
    · simp only [M_main, c1, c2, Set.indicator_of_mem hω]
      set v : EuclideanSpace ℝ ι := brownianVec B s₁ ω - brownianVec B s₀ ω
      have hvec : v = ∑ i : ι, (B i s₁ ω - B i s₀ ω) • EuclideanSpace.single i (1 : ℝ) := by
        ext l; simp [v, brownianVec_apply, Finset.sum_apply, Pi.single_apply]
      have hlin1 : E0 ω * spatialFDerivL U (slabMk (X ω s₀) s₀_I) v =
          ∑ i : ι, E0 ω * spatialFDerivL U (slabMk (X ω s₀) s₀_I) (EuclideanSpace.single i 1) *
            (B i s₁ ω - B i s₀ ω) := by
        rw [hvec, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]; ring
      have hlin2 : E0 ω * ((1 / 2 : ℝ) * spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I) v v) =
          ∑ i : ι, ∑ l : ι, (1 / 2 : ℝ) * (E0 ω * spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
            (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) *
            ((B i s₁ ω - B i s₀ ω) * (B l s₁ ω - B l s₀ ω)) := by
        have hbil : spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I) v v =
            ∑ i : ι, ∑ l : ι, spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
              (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) *
              ((B i s₁ ω - B i s₀ ω) * (B l s₁ ω - B l s₀ ω)) := by
          simpa only [v, PiLp.sub_apply, brownianVec_apply] using
            bilinear_expand_brownianVec (spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)) v
        rw [hbil, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hlin3 : E0 ω * ((1 / 2 : ℝ) * (h * ∑ i : ι,
            spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) =
          ∑ i : ι, h * ((1 / 2 : ℝ) * (E0 ω * spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) := by
        rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [mul_add, mul_sub, mul_sub, hlin1, hlin2, hlin3]
      ring
    · simp [M_main, c1, c2, Set.indicator_of_notMem hω]
  have hint1 : ∀ i : ι, Integrable (fun ω ↦ c1 i ω * (B i s₁ ω - B i s₀ ω)) P := fun i ↦ by
    have hi := hB_filt.coord_isFilteredPreBrownianReal i
    have hBi : Integrable (fun ω ↦ B i s₁ ω - B i s₀ ω) P :=
      (hi.integrable_eval s₁).sub (hi.integrable_eval s₀)
    exact hBi.bdd_mul ((hc1_meas i).mono (ℱ.le s₀) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact h1_bd i ω)
  have hint2 : ∀ i l : ι,
      Integrable (fun ω ↦ c2 i l ω * ((B i s₁ ω - B i s₀ ω) * (B l s₁ ω - B l s₀ ω))) P :=
    fun i l ↦ by
      have hsq_i := (hB_filt.2.1 i).integrable_pow_sub s₀ s₁ 2
      have hsq_l := (hB_filt.2.1 l).integrable_pow_sub s₀ s₁ 2
      have hm_i : Measurable (fun ω ↦ B i s₁ ω - B i s₀ ω) :=
        ((hB_filt.2.2.1 i s₁).mono (ℱ.le s₁) le_rfl).sub
          ((hB_filt.2.2.1 i s₀).mono (ℱ.le s₀) le_rfl)
      have hm_l : Measurable (fun ω ↦ B l s₁ ω - B l s₀ ω) :=
        ((hB_filt.2.2.1 l s₁).mono (ℱ.le s₁) le_rfl).sub
          ((hB_filt.2.2.1 l s₀).mono (ℱ.le s₀) le_rfl)
      have hprod : Integrable (fun ω ↦ (B i s₁ ω - B i s₀ ω) * (B l s₁ ω - B l s₀ ω)) P :=
        (hsq_i.add hsq_l).mono' (hm_i.mul hm_l).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_mul]
          have h0 := sq_nonneg (|B i s₁ ω - B i s₀ ω| - |B l s₁ ω - B l s₀ ω|)
          have h1 := sq_abs (B i s₁ ω - B i s₀ ω)
          have h2 := sq_abs (B l s₁ ω - B l s₀ ω)
          nlinarith only [h0, h1, h2])
      exact hprod.bdd_mul ((hc2_meas i l).mono (ℱ.le s₀) le_rfl).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact h2_bd i l ω)
  have hint3 : ∀ i : ι, Integrable (fun ω ↦ h * c2 i i ω) P := fun i ↦
    (integrable_const (h * N_2)).mono'
      (((hc2_meas i i).mono (ℱ.le s₀) le_rfl).const_mul h).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hh_nn]
        exact mul_le_mul_of_nonneg_left (h2_bd i i ω) hh_nn)
  have hs1 : Integrable (fun ω ↦ ∑ i : ι, c1 i ω * (B i s₁ ω - B i s₀ ω)) P :=
    integrable_finsetSum _ fun i _ ↦ hint1 i
  have hs2 : Integrable (fun ω ↦ ∑ i : ι, ∑ l : ι,
      c2 i l ω * ((B i s₁ ω - B i s₀ ω) * (B l s₁ ω - B l s₀ ω))) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦ hint2 i l
  have hs3 : Integrable (fun ω ↦ ∑ i : ι, h * c2 i i ω) P :=
    integrable_finsetSum _ fun i _ ↦ hint3 i
  have hs12 : Integrable (fun ω ↦ (∑ i : ι, c1 i ω * (B i s₁ ω - B i s₀ ω)) +
      (∑ i : ι, ∑ l : ι, c2 i l ω * ((B i s₁ ω - B i s₀ ω) * (B l s₁ ω - B l s₀ ω)))) P :=
    hs1.add hs2
  have hM_int : Integrable M_main P := by
    rw [hdecomp]
    exact hs12.sub hs3
  refine ⟨hM_int, ?_⟩
  rw [hdecomp]
  dsimp only
  rw [integral_sub hs12 hs3, integral_add hs1 hs2,
    integral_finsetSum _ fun i _ ↦ hint1 i,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦ hint2 i l,
    integral_finsetSum _ fun i _ ↦ hint3 i]
  have hsum1 : ∑ i : ι, ∫ ω, c1 i ω * (B i s₁ ω - B i s₀ ω) ∂P = 0 :=
    Finset.sum_eq_zero fun i _ ↦ integral_mul_brownian_sub_eq_zero hB_filt hs₀₁ (hc1_meas i) i
  have hsum2 : ∑ i : ι, ∫ ω, ∑ l : ι,
      c2 i l ω * ((B i s₁ ω - B i s₀ ω) * (B l s₁ ω - B l s₀ ω)) ∂P =
      ∑ i : ι, ∫ ω, h * c2 i i ω ∂P := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint2 i l, integral_const_mul]
    rw [Finset.sum_eq_single i]
    · rw [integral_mul_brownian_sub_mul_sub hB_filt hs₀₁ (hc2_meas i i) i i]; simp [h]
    · intro l _ hli
      rw [integral_mul_brownian_sub_mul_sub hB_filt hs₀₁ (hc2_meas i l) i l]; simp [hli.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum1, hsum2]; ring

private lemma integral_err_bad_good_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {α γ_r θ h M L_k d N_t N_1 N_2 C_bad : ℝ} {m : ℕ}
    (hh_pos : 0 < h) (hh_le1 : h ≤ 1)
    (hθ_le_γ2 : θ ≤ γ_r / 2) (hθ_le_α : θ ≤ α) (hθ_le_half : θ ≤ 1 / 2)
    (hM_nn : 0 ≤ M) (hLk : 0 ≤ L_k) (hd_nn : 0 ≤ d)
    (hNt_nn : 0 ≤ N_t) (hN1_nn : 0 ≤ N_1) (hN2_nn : 0 ≤ N_2) (hCbad_nn : 0 ≤ C_bad)
    {B_rat : Set Ω} (hBrat_meas : MeasurableSet B_rat) (hP_Brat : P.real B_rat ≤ C_bad * h ^ 2)
    {S : Ω → ℝ} (hS_int : Integrable S P) (hS_le : ∫ ω, S ω ∂P ≤ (5 / 2 : ℝ) * d * Real.sqrt h)
    {nB : Ω → ℝ} (hB2_int : Integrable (fun ω ↦ nB ω ^ 2) P)
    (hB4_int : Integrable (fun ω ↦ nB ω ^ 4) P)
    (hB2_eq : ∫ ω, nB ω ^ 2 ∂P = d * h) (hB4_le : ∫ ω, nB ω ^ 4 ∂P ≤ 3 * d ^ 2 * h ^ 2) :
    let C_main : ℝ := N_1 + N_2 * (1 + d)
    let C_S : ℝ := (5 / 2 : ℝ) * d
    let Err_bad : Ω → ℝ := fun ω ↦
      Set.indicator B_rat (fun _ ↦ 2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) ω +
      N_1 * Real.sqrt h * nB ω ^ 2 + N_2 * nB ω ^ 4
    let Err_good : Ω → ℝ := fun ω ↦
      (m : ℝ) ^ 2 * h ^ 2 +
      (m : ℝ) * h * (2 * N_t * h + N_1 * (S ω + M * h)) +
      (m : ℝ) * h * max L_k 1 * (S ω + M * h + h ^ α) +
      N_t * h ^ (1 + γ_r / 2) +
      N_t * (h ^ (1 + γ_r / 2) + h ^ (γ_r / 2) * (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2)) +
      N_2 * (h ^ (γ_r / 2) * (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) +
        h ^ (γ_r / 2 - 1) * (8 * nB ω ^ 4 + 8 * M ^ 4 * h ^ 4)) +
      N_1 * L_k * h * (S ω + M * h + h ^ α) +
      N_2 * M * h * (S ω + M * h)
    Integrable Err_bad P ∧ Integrable Err_good P ∧
      ∫ ω, Err_bad ω ∂P + ∫ ω, Err_good ω ∂P ≤
        ((2 + C_main) * C_bad + C_main * (d + 3 * d ^ 2) +
          (m : ℝ) ^ 2 + (m : ℝ) * max L_k 1 * (C_S + M + 1) +
          (m : ℝ) * (2 * N_t + N_1 * (C_S + M)) +
          N_t * (1 + (1 + 2 * d + 2 * M ^ 2)) +
          N_2 * (2 * d + 2 * M ^ 2 + 24 * d ^ 2 + 8 * M ^ 4) +
          N_1 * L_k * (C_S + M + 1) +
          N_2 * M * (C_S + M)) * h ^ (1 + θ) := by
  intro C_main C_S Err_bad Err_good
  have hS_add : Integrable (fun ω ↦ S ω + M * h) P := hS_int.add (integrable_const _)
  have hS_add3 : Integrable (fun ω ↦ S ω + M * h + h ^ α) P := hS_add.add (integrable_const _)
  have h2i : Integrable (fun ω ↦ 2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) P :=
    (hB2_int.const_mul 2).add (integrable_const _)
  have h4i : Integrable (fun ω ↦ 8 * nB ω ^ 4 + 8 * M ^ 4 * h ^ 4) P :=
    (hB4_int.const_mul 8).add (integrable_const _)
  have hErr_bad_int : Integrable Err_bad P :=
    (((integrable_const _).indicator hBrat_meas).add (hB2_int.const_mul _)).add
      (hB4_int.const_mul _)
  have hint_a := integrable_const (μ := P) ((m : ℝ) ^ 2 * h ^ 2)
  have hint_b : Integrable (fun ω ↦ (m : ℝ) * h * (2 * N_t * h + N_1 * (S ω + M * h))) P :=
    ((integrable_const _).add (hS_add.const_mul _)).const_mul _
  have hint_c : Integrable (fun ω ↦ (m : ℝ) * h * max L_k 1 * (S ω + M * h + h ^ α)) P :=
    hS_add3.const_mul _
  have hint_d := integrable_const (μ := P) (N_t * h ^ (1 + γ_r / 2))
  have hint_e : Integrable (fun ω ↦ N_t * (h ^ (1 + γ_r / 2) +
      h ^ (γ_r / 2) * (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2))) P :=
    ((integrable_const _).add (h2i.const_mul _)).const_mul _
  have hint_f : Integrable (fun ω ↦ N_2 * (h ^ (γ_r / 2) * (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) +
      h ^ (γ_r / 2 - 1) * (8 * nB ω ^ 4 + 8 * M ^ 4 * h ^ 4))) P :=
    ((h2i.const_mul _).add (h4i.const_mul _)).const_mul _
  have hint_g : Integrable (fun ω ↦ N_1 * L_k * h * (S ω + M * h + h ^ α)) P :=
    hS_add3.const_mul _
  have hint_h : Integrable (fun ω ↦ N_2 * M * h * (S ω + M * h)) P := hS_add.const_mul _
  have hErr_good_int : Integrable Err_good P :=
    ((((((hint_a.add hint_b).add hint_c).add hint_d).add hint_e).add hint_f).add hint_g).add hint_h
  refine ⟨hErr_bad_int, hErr_good_int, ?_⟩
  have hpow_le : ∀ {p : ℝ}, θ ≤ p → h ^ (1 + p) ≤ h ^ (1 + θ) := fun hp ↦
    Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 (by linarith only [hp])
  have hh_half_eq : h * Real.sqrt h = h ^ (1 + (1 / 2 : ℝ)) := by
    rw [Real.rpow_add hh_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hh_2_le : h ^ 2 ≤ h ^ (1 + θ) := by
    have h2eq : h ^ (2 : ℕ) = h ^ (1 + (1 : ℝ)) := by
      rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2eq]; exact hpow_le (by linarith only [hθ_le_half])
  have hh_32_le : h * Real.sqrt h ≤ h ^ (1 + θ) := by rw [hh_half_eq]; exact hpow_le hθ_le_half
  have hh_1g_le : h ^ (1 + γ_r / 2) ≤ h ^ (1 + θ) := hpow_le hθ_le_γ2
  have hh_1a_le : h ^ (1 + α) ≤ h ^ (1 + θ) := hpow_le hθ_le_α
  have hsq_mul_h2 : (Real.sqrt h)⁻¹ * h ^ 2 = h * Real.sqrt h := by
    have hsp : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
    field_simp [hsp.ne']
    exact (Real.sq_sqrt hh_pos.le).symm
  have hInt_bad : ∫ ω, Err_bad ω ∂P ≤
      ((2 + C_main) * C_bad + C_main * (d + 3 * d ^ 2)) * h ^ (1 + θ) := by
    have hI1 : ∫ ω, Set.indicator B_rat
        (fun _ ↦ 2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) ω ∂P =
        P.real B_rat * (2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) := by
      rw [integral_indicator_const _ hBrat_meas, smul_eq_mul]
    have hInt_eq : ∫ ω, Err_bad ω ∂P =
        P.real B_rat * (2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) +
        N_1 * Real.sqrt h * ∫ ω, nB ω ^ 2 ∂P + N_2 * ∫ ω, nB ω ^ 4 ∂P := by
      dsimp only [Err_bad]
      have hbi1 : Integrable (fun ω ↦ Set.indicator B_rat
          (fun _ ↦ 2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) ω) P :=
        (integrable_const _).indicator hBrat_meas
      have hbi2 : Integrable (fun ω ↦ N_1 * Real.sqrt h * nB ω ^ 2) P := hB2_int.const_mul _
      have hbi12 : Integrable (fun ω ↦ Set.indicator B_rat
          (fun _ ↦ 2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) ω +
          N_1 * Real.sqrt h * nB ω ^ 2) P := hbi1.add hbi2
      rw [integral_add hbi12 (hB4_int.const_mul _), integral_add hbi1 hbi2,
        hI1, integral_const_mul, integral_const_mul]
    rw [hInt_eq, hB2_eq]
    have hterm1 : P.real B_rat * (2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) ≤
        (2 + C_main) * C_bad * h ^ (1 + θ) := by
      have h1 := mul_le_mul_of_nonneg_right hP_Brat (by positivity :
        0 ≤ 2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹)
      have h2 : C_bad * h ^ 2 * (2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) =
          (2 + N_2 * (1 + d)) * C_bad * h ^ 2 + N_1 * C_bad * ((Real.sqrt h)⁻¹ * h ^ 2) := by ring
      rw [h2, hsq_mul_h2] at h1
      have ha := mul_le_mul_of_nonneg_left hh_2_le (by positivity :
        0 ≤ (2 + N_2 * (1 + d)) * C_bad)
      have hb' := mul_le_mul_of_nonneg_left hh_32_le (by positivity : 0 ≤ N_1 * C_bad)
      have hsum : (2 + N_2 * (1 + d)) * C_bad * h ^ (1 + θ) + N_1 * C_bad * h ^ (1 + θ) =
          (2 + C_main) * C_bad * h ^ (1 + θ) := by dsimp only [C_main]; ring
      linarith only [h1, ha, hb', hsum]
    have hterm2 : N_1 * Real.sqrt h * (d * h) ≤ C_main * d * h ^ (1 + θ) := by
      have h1 : N_1 * Real.sqrt h * (d * h) = N_1 * d * (h * Real.sqrt h) := by ring
      rw [h1]
      have hN1_le : N_1 ≤ C_main := by
        dsimp only [C_main]; linarith only [show 0 ≤ N_2 * (1 + d) by positivity]
      exact (mul_le_mul_of_nonneg_left hh_32_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN1_le hd_nn)
          (Real.rpow_nonneg hh_pos.le _))
    have hterm3 : N_2 * ∫ ω, nB ω ^ 4 ∂P ≤ C_main * (3 * d ^ 2) * h ^ (1 + θ) := by
      have h1 := mul_le_mul_of_nonneg_left hB4_le hN2_nn
      have h2 : N_2 * (3 * d ^ 2 * h ^ 2) = N_2 * (3 * d ^ 2) * h ^ 2 := by ring
      rw [h2] at h1
      have hN2_le : N_2 ≤ C_main := by
        dsimp only [C_main]
        have : 0 ≤ N_2 * d := mul_nonneg hN2_nn hd_nn
        linarith only [hN1_nn, this]
      exact h1.trans ((mul_le_mul_of_nonneg_left hh_2_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2_le (by positivity))
          (Real.rpow_nonneg hh_pos.le _)))
    have htot : (2 + C_main) * C_bad * h ^ (1 + θ) + C_main * d * h ^ (1 + θ) +
        C_main * (3 * d ^ 2) * h ^ (1 + θ) =
        ((2 + C_main) * C_bad + C_main * (d + 3 * d ^ 2)) * h ^ (1 + θ) := by ring
    linarith only [hterm1, hterm2, hterm3, htot]
  have hInt_S_add : ∫ ω, (S ω + M * h) ∂P ≤ (C_S + M) * Real.sqrt h := by
    rw [integral_add hS_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hM_le : M * h ≤ M * Real.sqrt h := by
      refine mul_le_mul_of_nonneg_left ?_ hM_nn
      have hsq : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hh_le1
      have hself : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh_pos.le
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg h)
      linarith only [hself, hmul]
    have hCS : (C_S + M) * Real.sqrt h = (5 / 2 : ℝ) * d * Real.sqrt h + M * Real.sqrt h := by
      dsimp only [C_S]; ring
    linarith only [hS_le, hM_le, hCS]
  have hInt_hS2 : h * ∫ ω, (S ω + M * h) ∂P ≤ (C_S + M) * h ^ (1 + θ) := by
    have h1 := mul_le_mul_of_nonneg_left hInt_S_add hh_pos.le
    have h2 : h * ((C_S + M) * Real.sqrt h) = (C_S + M) * (h * Real.sqrt h) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hh_32_le (by positivity))
  have hInt_hS3 : h * ∫ ω, (S ω + M * h + h ^ α) ∂P ≤ (C_S + M + 1) * h ^ (1 + θ) := by
    rw [integral_add hS_add (integrable_const _), integral_const, probReal_univ, one_smul]
    have h1 : h * (∫ ω, (S ω + M * h) ∂P + h ^ α) ≤ h * ((C_S + M) * Real.sqrt h + h ^ α) :=
      mul_le_mul_of_nonneg_left (add_le_add hInt_S_add le_rfl) hh_pos.le
    have h2 : h * ((C_S + M) * Real.sqrt h + h ^ α) =
        (C_S + M) * (h * Real.sqrt h) + h ^ (1 + α) := by
      rw [mul_add, Real.rpow_add hh_pos, Real.rpow_one]; ring
    have h3 : (C_S + M) * (h * Real.sqrt h) ≤ (C_S + M) * h ^ (1 + θ) :=
      mul_le_mul_of_nonneg_left hh_32_le (by positivity)
    have h4 : (C_S + M) * h ^ (1 + θ) + h ^ (1 + θ) = (C_S + M + 1) * h ^ (1 + θ) := by ring
    linarith only [h1, h2, h3, hh_1a_le, h4]
  have hInt_2 : ∫ ω, (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) ∂P ≤ (2 * d + 2 * M ^ 2) * h := by
    rw [integral_add (hB2_int.const_mul 2) (integrable_const _), integral_const_mul,
      hB2_eq, integral_const, probReal_univ, one_smul]
    have hh_sq : h ^ 2 ≤ h := by
      have := mul_le_mul_of_nonneg_left hh_le1 hh_pos.le
      linarith only [this, show h ^ 2 = h * h by ring]
    have hM2 := mul_le_mul_of_nonneg_left hh_sq (show 0 ≤ 2 * M ^ 2 by positivity)
    linarith only [hM2, show 2 * (d * h) + 2 * M ^ 2 * h = (2 * d + 2 * M ^ 2) * h by ring]
  have hInt_4 : ∫ ω, (8 * nB ω ^ 4 + 8 * M ^ 4 * h ^ 4) ∂P ≤
      (24 * d ^ 2 + 8 * M ^ 4) * h ^ 2 := by
    rw [integral_add (hB4_int.const_mul 8) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    have hh4_le : h ^ 4 ≤ h ^ 2 := by
      have hsq : h ^ 2 ≤ 1 := by
        have := mul_le_mul hh_le1 hh_le1 hh_pos.le zero_le_one
        linarith only [this, show h ^ 2 = h * h by ring]
      have := mul_le_mul_of_nonneg_left hsq (sq_nonneg h)
      linarith only [this, show h ^ 4 = h ^ 2 * h ^ 2 by ring]
    have hM4 := mul_le_mul_of_nonneg_left hh4_le (show 0 ≤ 8 * M ^ 4 by positivity)
    have hB4' := mul_le_mul_of_nonneg_left hB4_le (by norm_num : (0 : ℝ) ≤ 8)
    linarith only [hB4', hM4, show 8 * (3 * d ^ 2 * h ^ 2) + 8 * M ^ 4 * h ^ 2 =
      (24 * d ^ 2 + 8 * M ^ 4) * h ^ 2 by ring]
  have hsplit : ∫ ω, Err_good ω ∂P =
      (m : ℝ) ^ 2 * h ^ 2 +
      (m : ℝ) * h * (2 * N_t * h + N_1 * ∫ ω, (S ω + M * h) ∂P) +
      (m : ℝ) * max L_k 1 * (h * ∫ ω, (S ω + M * h + h ^ α) ∂P) +
      N_t * h ^ (1 + γ_r / 2) +
      N_t * (h ^ (1 + γ_r / 2) + h ^ (γ_r / 2) *
        ∫ ω, (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) ∂P) +
      N_2 * (h ^ (γ_r / 2) * ∫ ω, (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) ∂P +
        h ^ (γ_r / 2 - 1) * ∫ ω, (8 * nB ω ^ 4 + 8 * M ^ 4 * h ^ 4) ∂P) +
      N_1 * L_k * (h * ∫ ω, (S ω + M * h + h ^ α) ∂P) +
      N_2 * M * (h * ∫ ω, (S ω + M * h) ∂P) := by
    dsimp only [Err_good]
    have h2 : Integrable (fun ω ↦ (m : ℝ) ^ 2 * h ^ 2 +
        (m : ℝ) * h * (2 * N_t * h + N_1 * (S ω + M * h))) P := hint_a.add hint_b
    have h3 : Integrable (fun ω ↦ ((m : ℝ) ^ 2 * h ^ 2 +
        (m : ℝ) * h * (2 * N_t * h + N_1 * (S ω + M * h))) +
        (m : ℝ) * h * max L_k 1 * (S ω + M * h + h ^ α)) P := h2.add hint_c
    have h4 : Integrable (fun ω ↦ (((m : ℝ) ^ 2 * h ^ 2 +
        (m : ℝ) * h * (2 * N_t * h + N_1 * (S ω + M * h))) +
        (m : ℝ) * h * max L_k 1 * (S ω + M * h + h ^ α)) +
        N_t * h ^ (1 + γ_r / 2)) P := h3.add hint_d
    have h5 : Integrable (fun ω ↦ ((((m : ℝ) ^ 2 * h ^ 2 +
        (m : ℝ) * h * (2 * N_t * h + N_1 * (S ω + M * h))) +
        (m : ℝ) * h * max L_k 1 * (S ω + M * h + h ^ α)) +
        N_t * h ^ (1 + γ_r / 2)) +
        N_t * (h ^ (1 + γ_r / 2) + h ^ (γ_r / 2) * (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2))) P :=
      h4.add hint_e
    have h6 : Integrable (fun ω ↦ (((((m : ℝ) ^ 2 * h ^ 2 +
        (m : ℝ) * h * (2 * N_t * h + N_1 * (S ω + M * h))) +
        (m : ℝ) * h * max L_k 1 * (S ω + M * h + h ^ α)) +
        N_t * h ^ (1 + γ_r / 2)) +
        N_t * (h ^ (1 + γ_r / 2) + h ^ (γ_r / 2) * (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2))) +
        N_2 * (h ^ (γ_r / 2) * (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) +
          h ^ (γ_r / 2 - 1) * (8 * nB ω ^ 4 + 8 * M ^ 4 * h ^ 4))) P := h5.add hint_f
    have h7 : Integrable (fun ω ↦ ((((((m : ℝ) ^ 2 * h ^ 2 +
        (m : ℝ) * h * (2 * N_t * h + N_1 * (S ω + M * h))) +
        (m : ℝ) * h * max L_k 1 * (S ω + M * h + h ^ α)) +
        N_t * h ^ (1 + γ_r / 2)) +
        N_t * (h ^ (1 + γ_r / 2) + h ^ (γ_r / 2) * (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2))) +
        N_2 * (h ^ (γ_r / 2) * (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) +
          h ^ (γ_r / 2 - 1) * (8 * nB ω ^ 4 + 8 * M ^ 4 * h ^ 4))) +
        N_1 * L_k * h * (S ω + M * h + h ^ α)) P := h6.add hint_g
    rw [integral_add h7 hint_h, integral_add h6 hint_g, integral_add h5 hint_f,
      integral_add h4 hint_e, integral_add h3 hint_d, integral_add h2 hint_c,
      integral_add hint_a hint_b,
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_const_mul, integral_add (integrable_const _) (hS_add.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) (h2i.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, integral_add (h2i.const_mul _) (h4i.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hpow_g1 : h ^ (γ_r / 2) * h = h ^ (1 + γ_r / 2) := by
    rw [Real.rpow_add hh_pos, Real.rpow_one, mul_comm]
  have hpow_g2 : h ^ (γ_r / 2 - 1) * h ^ 2 = h ^ (1 + γ_r / 2) := by
    rw [show h ^ (2 : ℕ) = h ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hh_pos]; congr 1; ring
  have hg1 : (m : ℝ) ^ 2 * h ^ 2 ≤ (m : ℝ) ^ 2 * h ^ (1 + θ) :=
    mul_le_mul_of_nonneg_left hh_2_le (by positivity)
  have hg2 : (m : ℝ) * h * (2 * N_t * h + N_1 * ∫ ω, (S ω + M * h) ∂P) ≤
      (m : ℝ) * (2 * N_t + N_1 * (C_S + M)) * h ^ (1 + θ) := by
    have heq : (m : ℝ) * h * (2 * N_t * h + N_1 * ∫ ω, (S ω + M * h) ∂P) =
        (m : ℝ) * (2 * N_t) * h ^ 2 + (m : ℝ) * N_1 * (h * ∫ ω, (S ω + M * h) ∂P) := by ring
    have ha := mul_le_mul_of_nonneg_left hh_2_le (by positivity : 0 ≤ (m : ℝ) * (2 * N_t))
    have hb' := mul_le_mul_of_nonneg_left hInt_hS2 (by positivity : 0 ≤ (m : ℝ) * N_1)
    have hr : (m : ℝ) * (2 * N_t) * h ^ (1 + θ) + (m : ℝ) * N_1 * ((C_S + M) * h ^ (1 + θ)) =
        (m : ℝ) * (2 * N_t + N_1 * (C_S + M)) * h ^ (1 + θ) := by ring
    linarith only [heq, ha, hb', hr]
  have hg3 : (m : ℝ) * max L_k 1 * (h * ∫ ω, (S ω + M * h + h ^ α) ∂P) ≤
      (m : ℝ) * max L_k 1 * (C_S + M + 1) * h ^ (1 + θ) :=
    (mul_le_mul_of_nonneg_left hInt_hS3 (by positivity)).trans_eq (by ring)
  have hg4 : N_t * h ^ (1 + γ_r / 2) ≤ N_t * h ^ (1 + θ) :=
    mul_le_mul_of_nonneg_left hh_1g_le hNt_nn
  have hg5 : N_t * (h ^ (1 + γ_r / 2) +
      h ^ (γ_r / 2) * ∫ ω, (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) ∂P) ≤
      N_t * (1 + 2 * d + 2 * M ^ 2) * h ^ (1 + θ) := by
    have h1 := mul_le_mul_of_nonneg_left hInt_2 (Real.rpow_nonneg hh_pos.le (γ_r / 2))
    have h2 : h ^ (γ_r / 2) * ((2 * d + 2 * M ^ 2) * h) =
        (2 * d + 2 * M ^ 2) * h ^ (1 + γ_r / 2) := by rw [← hpow_g1]; ring
    have h3 : h ^ (1 + γ_r / 2) + h ^ (γ_r / 2) * ∫ ω, (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) ∂P ≤
        (1 + 2 * d + 2 * M ^ 2) * h ^ (1 + θ) := by
      have h4 := mul_le_mul_of_nonneg_left hh_1g_le (by positivity : 0 ≤ 1 + 2 * d + 2 * M ^ 2)
      linarith only [h1, h2, h4]
    exact (mul_le_mul_of_nonneg_left h3 hNt_nn).trans_eq (by ring)
  have hg6 : N_2 * (h ^ (γ_r / 2) * ∫ ω, (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) ∂P +
      h ^ (γ_r / 2 - 1) * ∫ ω, (8 * nB ω ^ 4 + 8 * M ^ 4 * h ^ 4) ∂P) ≤
      N_2 * (2 * d + 2 * M ^ 2 + 24 * d ^ 2 + 8 * M ^ 4) * h ^ (1 + θ) := by
    have h1 := mul_le_mul_of_nonneg_left hInt_2 (Real.rpow_nonneg hh_pos.le (γ_r / 2))
    have h2 := mul_le_mul_of_nonneg_left hInt_4 (Real.rpow_nonneg hh_pos.le (γ_r / 2 - 1))
    have he1 : h ^ (γ_r / 2) * ((2 * d + 2 * M ^ 2) * h) =
        (2 * d + 2 * M ^ 2) * h ^ (1 + γ_r / 2) := by rw [← hpow_g1]; ring
    have he2 : h ^ (γ_r / 2 - 1) * ((24 * d ^ 2 + 8 * M ^ 4) * h ^ 2) =
        (24 * d ^ 2 + 8 * M ^ 4) * h ^ (1 + γ_r / 2) := by rw [← hpow_g2]; ring
    have h3 : h ^ (γ_r / 2) * ∫ ω, (2 * nB ω ^ 2 + 2 * M ^ 2 * h ^ 2) ∂P +
        h ^ (γ_r / 2 - 1) * ∫ ω, (8 * nB ω ^ 4 + 8 * M ^ 4 * h ^ 4) ∂P ≤
        (2 * d + 2 * M ^ 2 + 24 * d ^ 2 + 8 * M ^ 4) * h ^ (1 + θ) := by
      have h4 := mul_le_mul_of_nonneg_left hh_1g_le
        (by positivity : 0 ≤ 2 * d + 2 * M ^ 2 + 24 * d ^ 2 + 8 * M ^ 4)
      linarith only [h1, h2, he1, he2, h4]
    exact (mul_le_mul_of_nonneg_left h3 hN2_nn).trans_eq (by ring)
  have hg7 : N_1 * L_k * (h * ∫ ω, (S ω + M * h + h ^ α) ∂P) ≤
      N_1 * L_k * (C_S + M + 1) * h ^ (1 + θ) :=
    (mul_le_mul_of_nonneg_left hInt_hS3 (by positivity)).trans_eq (by ring)
  have hg8 : N_2 * M * (h * ∫ ω, (S ω + M * h) ∂P) ≤ N_2 * M * (C_S + M) * h ^ (1 + θ) :=
    (mul_le_mul_of_nonneg_left hInt_hS2 (by positivity)).trans_eq (by ring)
  have hsum_rhs : ((2 + C_main) * C_bad + C_main * (d + 3 * d ^ 2)) * h ^ (1 + θ) +
      ((m : ℝ) ^ 2 * h ^ (1 + θ) + (m : ℝ) * (2 * N_t + N_1 * (C_S + M)) * h ^ (1 + θ) +
        (m : ℝ) * max L_k 1 * (C_S + M + 1) * h ^ (1 + θ) + N_t * h ^ (1 + θ) +
        N_t * (1 + 2 * d + 2 * M ^ 2) * h ^ (1 + θ) +
        N_2 * (2 * d + 2 * M ^ 2 + 24 * d ^ 2 + 8 * M ^ 4) * h ^ (1 + θ) +
        N_1 * L_k * (C_S + M + 1) * h ^ (1 + θ) + N_2 * M * (C_S + M) * h ^ (1 + θ)) =
      ((2 + C_main) * C_bad + C_main * (d + 3 * d ^ 2) +
        (m : ℝ) ^ 2 + (m : ℝ) * max L_k 1 * (C_S + M + 1) +
        (m : ℝ) * (2 * N_t + N_1 * (C_S + M)) +
        N_t * (1 + (1 + 2 * d + 2 * M ^ 2)) +
        N_2 * (2 * d + 2 * M ^ 2 + 24 * d ^ 2 + 8 * M ^ 4) +
        N_1 * L_k * (C_S + M + 1) + N_2 * M * (C_S + M)) * h ^ (1 + θ) := by ring
  linarith only [hInt_bad, hsplit, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hsum_rhs]

private lemma bad_event_young_bound {h N_1 N_2 d x : ℝ}
    (hh_pos : 0 < h) (hh_le1 : h ≤ 1) (hN1 : 0 ≤ N_1) (hN2 : 0 ≤ N_2) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    2 + N_1 * x + N_2 * x ^ 2 + N_2 * d * h ≤
      (2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) +
        N_1 * Real.sqrt h * x ^ 2 + N_2 * x ^ 4 := by
  have hsq_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have ha : 0 < Real.sqrt (Real.sqrt h) := Real.sqrt_pos.mpr hsq_pos
  have hy1 : x ≤ (Real.sqrt h)⁻¹ + Real.sqrt h * x ^ 2 := by
    have h0 := sq_nonneg ((Real.sqrt (Real.sqrt h))⁻¹ - Real.sqrt (Real.sqrt h) * x)
    have hsq1 : (Real.sqrt (Real.sqrt h)) ^ 2 = Real.sqrt h := Real.sq_sqrt hsq_pos.le
    have hsq2 : ((Real.sqrt (Real.sqrt h))⁻¹) ^ 2 = (Real.sqrt h)⁻¹ := by rw [inv_pow, hsq1]
    have hmul : (Real.sqrt (Real.sqrt h))⁻¹ * Real.sqrt (Real.sqrt h) = 1 := inv_mul_cancel₀ ha.ne'
    have hexp : ((Real.sqrt (Real.sqrt h))⁻¹ - Real.sqrt (Real.sqrt h) * x) ^ 2 =
        (Real.sqrt h)⁻¹ - 2 * x + Real.sqrt h * x ^ 2 := by
      calc
        _ = ((Real.sqrt (Real.sqrt h))⁻¹) ^ 2 -
            2 * ((Real.sqrt (Real.sqrt h))⁻¹ * Real.sqrt (Real.sqrt h)) * x +
            (Real.sqrt (Real.sqrt h)) ^ 2 * x ^ 2 := by ring
        _ = (Real.sqrt h)⁻¹ - 2 * x + Real.sqrt h * x ^ 2 := by rw [hsq1, hsq2, hmul]; ring
    linarith only [h0, hexp, hx]
  have hy2 : x ^ 2 ≤ 1 + x ^ 4 := by
    have h0 := sq_nonneg (1 - x ^ 2)
    have hexp : (1 - x ^ 2) ^ 2 = 1 - 2 * x ^ 2 + x ^ 4 := by ring
    linarith only [h0, hexp, sq_nonneg x]
  have h1 := mul_le_mul_of_nonneg_left hy1 hN1
  have h2 := mul_le_mul_of_nonneg_left hy2 hN2
  have h3 : N_2 * d * h ≤ N_2 * d := mul_le_of_le_one_right (mul_nonneg hN2 hd) hh_le1
  linarith only [h1, h2, h3]

/-- Uniform `O((t₁ / 2^n)^{1 + θ})` one-step Feynman–Kac error estimate for the exponentially
discounted penalized semigroup value along dyadic steps inside `midExhaustion Q k`. -/
theorem one_step_feynman_kac_error {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ)
    {T t₁ t : ℝ≥0} (ht₁0 : 0 < t₁) (ht₁t : t₁ < t) (htT : t ≤ T)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ)
    (hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hφ_supp : ∃ k₀ : ℕ, ∀ y, φ y ≠ 0 → ((t : ℝ), y) ∈ domainExhaustion Q (2 * k₀ + 1))
    (hX_cont : ∀ ω, Continuous (X ω))
    (hX_meas : ∀ u : ℝ≥0, Measurable[ℱ u] (fun ω ↦ X ω u))
    (hB_cont : ∀ i : ι, ∀ᵐ ω ∂P, Continuous (B i · ω))
    (hB_filt : IsFilteredIndepPreBrownian ℱ B P)
    (hSDE : ∀ (i : ι) (s : ℝ≥0), s ≤ T → ∀ᵐ ω ∂P,
      IntervalIntegrable (fun u : ℝ ↦ b u (X ω u.toNNReal) i) volume 0 (s : ℝ) ∧
      X ω s i - X ω 0 i = B i s ω + ∫ u in (0 : ℝ)..(s : ℝ), b u (X ω u.toNNReal) i)
    {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    let E_exp : ℝ≥0 → Ω → ℝ := fun s ω ↦
      Real.exp (-((m : ℝ) * ∫ r in (0 : ℝ)..(s : ℝ), killingProfile Q k r (X ω r.toNNReal)))
    let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦
      E_exp s ω * penalizedVal Q b k m (t : ℝ) φ (s : ℝ) (X ω s)
    ∃ (C_step θ : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 ≤ C_step ∧
      ∀ n ≥ N₀, ∀ j < 2 ^ n,
        let A_j : Set Ω := {ω | X ω 0 ∈ A ∧
          ∀ r ≤ j, ((dyadicPt t₁ n r : ℝ), X ω (dyadicPt t₁ n r)) ∈ midExhaustion Q k}
        |∫ ω, Set.indicator A_j (fun ω ↦ Z (dyadicPt t₁ n (j + 1)) ω -
            Z (dyadicPt t₁ n j) ω) ω ∂P| ≤
          C_step * ((t₁ : ℝ) / (2 : ℝ) ^ n) ^ (1 + θ) := by
  classical
  intro E_exp Z
  have := hB_filt.isProbabilityMeasure
  have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by exact_mod_cast ht₁0
  have ht₁t_r : (t₁ : ℝ) < (t : ℝ) := by exact_mod_cast ht₁t
  obtain ⟨U, hU_eq, hU_pde⟩ :=
    exists_parabolicC2Holder_penalizedVal hQ hb k m ht₁_pos ht₁t_r hφ_cont hφ_01 hφ_supp
  let γ : ℝ≥0 := parabolicDriftExponent α
  have hα0 : 0 < α := hb.1
  have hM_nn : 0 ≤ M := hb.2.2.1
  have hγ_pos : 0 < (γ : ℝ) := by exact_mod_cast parabolicDriftExponent_pos hα0
  obtain ⟨L_k, hLk, hg0, hglob⟩ := exists_stage_drift_pot hb k
  have hg1 := hglob 1
  have hV_bd : ∀ r z, 0 ≤ killingProfile Q k r z ∧ killingProfile Q k r z ≤ 1 := fun r z ↦ by
    simpa only [Nat.cast_one, one_mul] using (isGlobalDriftPot_iff.mp hg1).2.2.2.2.2.2.2.2.1 r z
  have hV_cont : Continuous (Function.uncurry (killingProfile Q k)) := by
    have heq : Function.uncurry (killingProfile Q k) =
        Function.uncurry (fun r w ↦ ((1 : ℕ) : ℝ) * killingProfile Q k r w) := by
      ext ⟨r, w⟩; simp
    rw [heq]; exact hg1.continuous_pot
  set r_k : ℝ := (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ))
  have hrk_pos : 0 < r_k := by positivity
  set θ : ℝ := min ((γ : ℝ) / 2) (min α (1 / 2))
  have hθ_pos : 0 < θ := lt_min (half_pos hγ_pos) (lt_min hα0 (by norm_num))
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (t₁ : ℝ) / (2 : ℝ) ^ n ≤ 1 ∧
      (t₁ : ℝ) / (2 : ℝ) ^ n < (1 / 2 : ℝ) * r_k ∧
      M * ((t₁ : ℝ) / (2 : ℝ) ^ n) ≤ (1 / 4 : ℝ) * r_k := by
    have htend : Tendsto (fun n : ℕ ↦ (t₁ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : (fun n : ℕ ↦ (t₁ : ℝ) / (2 : ℝ) ^ n) = fun n ↦ (t₁ : ℝ) * ((2 : ℝ)⁻¹) ^ n := by
        ext n; rw [div_eq_mul_inv, inv_pow]
      rw [heq]; simpa only [mul_zero] using h2.const_mul (t₁ : ℝ)
    set ε₀ : ℝ := min 1 (min ((1 / 2 : ℝ) * r_k) (((1 / 4 : ℝ) * r_k) / (M + 1)))
    have hε₀ : 0 < ε₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ε₀ hε₀
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hlt : (t₁ : ℝ) / (2 : ℝ) ^ n < ε₀ := by
      have hd := hN₀ n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
    refine ⟨hlt.le.trans (min_le_left _ _),
      hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    have hle_div : (t₁ : ℝ) / (2 : ℝ) ^ n ≤ ((1 / 4 : ℝ) * r_k) / (M + 1) :=
      hlt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      M * ((t₁ : ℝ) / (2 : ℝ) ^ n)
        ≤ (M + 1) * ((t₁ : ℝ) / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
      _ ≤ (M + 1) * (((1 / 4 : ℝ) * r_k) / (M + 1)) :=
          mul_le_mul_of_nonneg_left hle_div (by positivity)
      _ = (1 / 4 : ℝ) * r_k := mul_div_cancel₀ _ (by positivity)
  set d : ℝ := (Fintype.card ι : ℝ)
  set N_t : ℝ := ‖timeDerivL U‖
  set N_1 : ℝ := ‖spatialFDerivL U‖
  set N_2 : ℝ := ‖spatialSecondFDerivL U‖
  set C_bad : ℝ := 3 * d ^ 3 / ((1 / 8 : ℝ) * r_k) ^ 4
  set C_main : ℝ := N_1 + N_2 * (1 + d)
  set C_S : ℝ := (5 / 2 : ℝ) * d
  set C_step : ℝ :=
    (2 + C_main) * C_bad + C_main * (d + 3 * d ^ 2) +
    (m : ℝ) ^ 2 + (m : ℝ) * max L_k 1 * (C_S + M + 1) +
    (m : ℝ) * (2 * N_t + N_1 * (C_S + M)) +
    N_t * (1 + (1 + 2 * d + 2 * M ^ 2)) +
    N_2 * (2 * d + 2 * M ^ 2 + 24 * d ^ 2 + 8 * M ^ 4) +
    N_1 * L_k * (C_S + M + 1) + N_2 * M * (C_S + M)
  have hae_sde := ae_pathwise_sde_on_dyadic hb k (ht₁t.le.trans htT) hX_cont hB_cont hSDE
  refine ⟨C_step, θ, N₀, hθ_pos, by positivity, fun n hn j hj ↦ ?_⟩
  intro A_j
  set s₀ : ℝ≥0 := dyadicPt t₁ n j
  set s₁ : ℝ≥0 := dyadicPt t₁ n (j + 1)
  set h : ℝ := (t₁ : ℝ) / (2 : ℝ) ^ n
  have hh_pos : 0 < h := by positivity
  have hdiff_s : (s₁ : ℝ) - (s₀ : ℝ) = h := dyadicPt_succ_sub t₁ n j
  have hs₀₁ : s₀ < s₁ := by change (s₀ : ℝ) < (s₁ : ℝ); linarith only [hdiff_s, hh_pos]
  have hs₁t₁ : s₁ ≤ t₁ := dyadicPt_le t₁ n (Nat.succ_le_of_lt hj)
  have hs₀t₁ : s₀ ≤ t₁ := hs₀₁.le.trans hs₁t₁
  obtain ⟨hh_le1, hh_rk, hh_M⟩ := hN₀ n hn
  have hAj_meas : MeasurableSet[ℱ s₀] A_j := by
    have h0 : MeasurableSet[ℱ s₀] {ω | X ω 0 ∈ A} :=
      ((hX_meas 0).mono (ℱ.mono zero_le) le_rfl) hA
    have hall : MeasurableSet[ℱ s₀] (⋂ r ∈ Finset.range (j + 1),
        {ω | ((dyadicPt t₁ n r : ℝ), X ω (dyadicPt t₁ n r)) ∈ midExhaustion Q k}) := by
      refine Finset.measurableSet_biInter _ fun r hr ↦ ?_
      have hsr : dyadicPt t₁ n r ≤ s₀ :=
        dyadicPt_mono t₁ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      exact (measurable_const.prodMk ((hX_meas _).mono (ℱ.mono hsr) le_rfl))
        (isOpen_midExhaustion hQ k).measurableSet
    have heq : A_j = {ω | X ω 0 ∈ A} ∩ ⋂ r ∈ Finset.range (j + 1),
        {ω | ((dyadicPt t₁ n r : ℝ), X ω (dyadicPt t₁ n r)) ∈ midExhaustion Q k} := by
      ext ω; simp [A_j]
    rw [heq]; exact h0.inter hall
  have hE0_meas : Measurable[ℱ s₀] (E_exp s₀) :=
    ((measurable_intervalIntegral_of_continuous_adapted hX_cont hX_meas hV_cont s₀).const_mul
      (m : ℝ)).neg.exp
  have hE_bd : ∀ s ω, 0 ≤ E_exp s ω ∧ E_exp s ω ≤ 1 := fun s ω ↦ by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..(s : ℝ), killingProfile Q k r (X ω r.toNNReal) :=
      intervalIntegral.integral_nonneg (NNReal.coe_nonneg s) fun r _ ↦ (hV_bd r _).1
    linarith only [mul_nonneg (Nat.cast_nonneg m) hint_nn]
  have hZ_bd : ∀ s ω, 0 ≤ Z s ω ∧ Z s ω ≤ 1 := fun s ω ↦ by
    have h1 := hE_bd s ω
    have h2 := penalizedVal_bounds hb k m (u := (t : ℝ)) hφ_cont hφ_01 (s : ℝ) (X ω s)
    exact ⟨mul_nonneg h1.1 h2.1,
      (mul_le_mul_of_nonneg_left h2.2 h1.1).trans (by simpa using h1.2)⟩
  have hZ_meas : ∀ s : ℝ≥0, s ≤ t₁ → Measurable[ℱ s] (Z s) := fun s hs ↦ by
    have hE_m : Measurable[ℱ s] (E_exp s) :=
      ((measurable_intervalIntegral_of_continuous_adapted hX_cont hX_meas hV_cont s).const_mul
        (m : ℝ)).neg.exp
    have hv_cont : Continuous (fun z ↦ penalizedVal Q b k m (t : ℝ) φ (s : ℝ) z) :=
      (continuousOn_penalizedVal hb k m (a := 0) (u := (t : ℝ)) hφ_cont hφ_01).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦
          ⟨⟨NNReal.coe_nonneg s, (NNReal.coe_le_coe.mpr hs).trans ht₁t_r.le⟩, trivial⟩
    exact hE_m.mul (hv_cont.measurable.comp (hX_meas s))
  set s₀_I : Icc (-1 : ℝ) (t₁ : ℝ) :=
    ⟨(s₀ : ℝ), by linarith only [NNReal.coe_nonneg s₀], NNReal.coe_le_coe.mpr hs₀t₁⟩
  obtain ⟨hM_int, hM_zero⟩ := martingale_main_term_integral_zero U hs₀₁.le s₀_I hAj_meas
    hE0_meas (hE_bd s₀) (hX_meas s₀) hB_filt
  set ΔB : Ω → EuclideanSpace ℝ ι := fun ω ↦ brownianVec B s₁ ω - brownianVec B s₀ ω
  set M_main : Ω → ℝ := fun ω ↦
    Set.indicator A_j (fun ω ↦
      E_exp s₀ ω *
        (spatialFDerivL U (slabMk (X ω s₀) s₀_I) (ΔB ω) +
          (1 / 2 : ℝ) * (spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I) (ΔB ω) (ΔB ω) -
            ((s₁ : ℝ) - (s₀ : ℝ)) * ∑ i : ι, spatialSecondFDerivL U (slabMk (X ω s₀) s₀_I)
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)))) ω
  obtain ⟨hB2_int, hB4_int, hB2_eq, hB4_le⟩ :=
    integrable_norm_pow_brownianVec_sub hB_filt hs₀₁.le
  rw [hdiff_s] at hB2_eq hB4_le
  obtain ⟨S, hS_int, hS_nn, hS_ae, hS_le⟩ :=
    exists_sup_norm_brownianVec_sub_bound hB_cont hB_filt hs₀₁
  rw [hdiff_s] at hS_le
  set B_rat : Set Ω := ⋃ (q : ℚ) (_ : (s₀ : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s₁ : ℝ)),
    {ω | (1 / 8 : ℝ) * r_k < ‖brownianVec B (q : ℝ).toNNReal ω - brownianVec B s₀ ω‖}
  have hBvec_meas : ∀ r : ℝ≥0, Measurable (brownianVec B r) := fun r ↦
    (WithLp.measurable_toLp 2 (ι → ℝ)).comp
      (Measurable.of_eval fun i ↦ (hB_filt.2.2.1 i r).mono (ℱ.le r) le_rfl)
  have hBrat_meas : MeasurableSet B_rat :=
    MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_lt measurable_const (((hBvec_meas _).sub (hBvec_meas s₀)).norm)
  have hP_Brat : P.real B_rat ≤ C_bad * h ^ 2 := by
    have hsub : B_rat ⊆ {ω | ∃ r ∈ Icc s₀ s₁,
        (1 / 8 : ℝ) * r_k ≤ ‖brownianVec B r ω - brownianVec B s₀ ω‖} := by
      intro ω hω
      simp only [B_rat, mem_iUnion, mem_ofPred_eq] at hω
      obtain ⟨q, ⟨hq0, hq1⟩, hgt⟩ := hω
      have hq_nn : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg s₀).trans hq0
      exact ⟨(q : ℝ).toNNReal, ⟨(Real.le_toNNReal_iff_coe_le hq_nn).mpr hq0,
        Real.toNNReal_le_iff_le_coe.mpr hq1⟩, hgt.le⟩
    have h1 := (measure_mono hsub).trans
      (measure_exists_norm_brownianVec_sub_ge_le hB_cont hB_filt hs₀₁.le (by positivity))
    rw [hdiff_s] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2.trans_eq (by dsimp only [C_bad]; ring)
  have hBad_imp_Brat : ∀ ω, (∀ i : ι, Continuous (B i · ω)) →
      (∃ r ∈ Icc s₀ s₁, (1 / 4 : ℝ) * r_k ≤ ‖brownianVec B r ω - brownianVec B s₀ ω‖) →
      ω ∈ B_rat := by
    intro ω hBω ⟨r, hr, hge⟩
    have hf_cont : Continuous (fun τ : ℝ ↦ ‖brownianVec B τ.toNNReal ω - brownianVec B s₀ ω‖) :=
      (((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
        (continuous_pi fun i ↦ (hBω i).comp continuous_real_toNNReal)).sub continuous_const).norm
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := (r : ℝ)))
      ((1 / 8 : ℝ) * r_k) (by positivity)
    have hlt_ab : max (s₀ : ℝ) ((r : ℝ) - δ) < min (s₁ : ℝ) ((r : ℝ) + δ) := by
      have hs_lt : (s₀ : ℝ) < (s₁ : ℝ) := NNReal.coe_lt_coe.mpr hs₀₁
      have hr0 : (s₀ : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.mpr hr.1
      have hr1 : (r : ℝ) ≤ (s₁ : ℝ) := NNReal.coe_le_coe.mpr hr.2
      exact lt_min (max_lt hs_lt (by linarith only [hr1, hδ]))
        (max_lt (by linarith only [hr0, hδ]) (by linarith only [hδ]))
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt_ab
    have hnear_q := hnear (x := (q : ℝ)) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith only [(le_max_right _ _).trans_lt hq_lo],
        by linarith only [hq_hi.trans_le (min_le_right _ _)]⟩)
    rw [Real.dist_eq, Real.toNNReal_coe] at hnear_q
    simp only [B_rat, mem_iUnion, mem_ofPred_eq]
    exact ⟨q, ⟨((le_max_left _ _).trans_lt hq_lo).le, (hq_hi.trans_le (min_le_left _ _)).le⟩,
      by linarith only [(abs_lt.mp hnear_q).1, hge]⟩
  obtain ⟨hErr_bad_int, hErr_good_int, hInt_tot⟩ :=
    integral_err_bad_good_le (α := α) (γ_r := (γ : ℝ)) (θ := θ) (h := h) (M := M) (L_k := L_k)
      (d := d) (N_t := N_t) (N_1 := N_1) (N_2 := N_2) (C_bad := C_bad) (m := m)
      hh_pos hh_le1 (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) hM_nn hLk (Nat.cast_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by positivity)
      hBrat_meas hP_Brat hS_int hS_le hB2_int hB4_int hB2_eq hB4_le
  set Err_bad : Ω → ℝ := fun ω ↦
    Set.indicator B_rat (fun _ ↦ 2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) ω +
    N_1 * Real.sqrt h * ‖ΔB ω‖ ^ 2 + N_2 * ‖ΔB ω‖ ^ 4
  set Err_good : Ω → ℝ := fun ω ↦
    (m : ℝ) ^ 2 * h ^ 2 +
    (m : ℝ) * h * (2 * N_t * h + N_1 * (S ω + M * h)) +
    (m : ℝ) * h * max L_k 1 * (S ω + M * h + h ^ α) +
    N_t * h ^ (1 + (γ : ℝ) / 2) +
    N_t * (h ^ (1 + (γ : ℝ) / 2) + h ^ ((γ : ℝ) / 2) * (2 * ‖ΔB ω‖ ^ 2 + 2 * M ^ 2 * h ^ 2)) +
    N_2 * (h ^ ((γ : ℝ) / 2) * (2 * ‖ΔB ω‖ ^ 2 + 2 * M ^ 2 * h ^ 2) +
      h ^ ((γ : ℝ) / 2 - 1) * (8 * ‖ΔB ω‖ ^ 4 + 8 * M ^ 4 * h ^ 4)) +
    N_1 * L_k * h * (S ω + M * h + h ^ α) + N_2 * M * h * (S ω + M * h)
  have hErr_bad_nn : ∀ ω, 0 ≤ Err_bad ω := fun ω ↦ by
    have h1 := Set.indicator_nonneg (s := B_rat)
      (f := fun _ : Ω ↦ 2 + N_2 * (1 + d) + N_1 * (Real.sqrt h)⁻¹) (fun _ _ ↦ by positivity) ω
    dsimp only [Err_bad]; positivity
  have hErr_good_nn : ∀ ω, 0 ≤ Err_good ω := fun ω ↦ by
    have hS0 := hS_nn ω; dsimp only [Err_good]; positivity
  have hZ_diff_int : Integrable (Set.indicator A_j (fun ω ↦ Z s₁ ω - Z s₀ ω)) P := by
    refine (integrable_const (2 : ℝ)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact ((((hZ_meas s₁ hs₁t₁).mono (ℱ.le s₁) le_rfl).sub
        ((hZ_meas s₀ hs₀t₁).mono (ℱ.le s₀) le_rfl)).indicator
        ((ℱ.le s₀) A_j hAj_meas)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ A_j
      · rw [Set.indicator_of_mem hω, abs_le]
        exact ⟨by linarith only [(hZ_bd s₁ ω).1, (hZ_bd s₀ ω).2],
          by linarith only [(hZ_bd s₁ ω).2, (hZ_bd s₀ ω).1]⟩
      · rw [Set.indicator_of_notMem hω, abs_zero]; positivity
  have hpt_ae : ∀ᵐ ω ∂P,
      |Set.indicator A_j (fun ω ↦ Z s₁ ω - Z s₀ ω) ω - M_main ω| ≤ Err_bad ω + Err_good ω := by
    filter_upwards [hae_sde, hS_ae] with ω ⟨hBω, hsde_ω⟩ hS_ω
    by_cases hAj : ω ∈ A_j
    · by_cases hBrat : ω ∈ B_rat
      · refine le_trans ?_ (le_add_of_nonneg_right (hErr_good_nn ω))
        have hZ2 : |Z s₁ ω - Z s₀ ω| ≤ 2 := by
          rw [abs_le]; exact ⟨by linarith only [(hZ_bd s₁ ω).1, (hZ_bd s₀ ω).2],
            by linarith only [(hZ_bd s₁ ω).2, (hZ_bd s₀ ω).1]⟩
        rw [Set.indicator_of_mem hAj]
        have hM := abs_martingale_main_term_le (A_j := A_j) (X := X) (B := B) U hs₀₁.le s₀_I
          (hE_bd s₀) ω
        dsimp only at hM
        rw [hdiff_s] at hM
        have htri : |Z s₁ ω - Z s₀ ω - M_main ω| ≤
            2 + N_1 * ‖ΔB ω‖ + N_2 * ‖ΔB ω‖ ^ 2 + N_2 * d * h := by
          have hsub := abs_sub (Z s₁ ω - Z s₀ ω) (M_main ω)
          dsimp only [M_main, ΔB, N_1, N_2, d] at hsub ⊢
          rw [hdiff_s] at hsub ⊢
          linarith only [hsub, hZ2, hM]
        have hy := bad_event_young_bound hh_pos hh_le1 (norm_nonneg (spatialFDerivL U))
          (norm_nonneg (spatialSecondFDerivL U)) (Nat.cast_nonneg (Fintype.card ι))
          (norm_nonneg (ΔB ω))
        dsimp only [Err_bad]; rw [Set.indicator_of_mem hBrat]
        exact htri.trans hy
      · refine le_trans ?_ (le_add_of_nonneg_left (hErr_bad_nn ω))
        have hstay_all : ∀ r ∈ Icc s₀ s₁, ((r : ℝ), X ω r) ∈ domainExhaustion Q (2 * k + 2) := by
          by_contra hnot; push Not at hnot
          exact hBrat (hBad_imp_Brat ω hBω (bad_step_implies_large_brownian hQ hb k hj hh_rk hh_M
            (hX_cont ω) (hsde_ω n j hj.le) (hAj.2 j le_rfl) hnot))
        have hsde_step : ∀ r ∈ Icc s₀ s₁, X ω r - X ω s₀ =
            (brownianVec B r ω - brownianVec B s₀ ω) +
            ∫ u in (s₀ : ℝ)..(r : ℝ), localizedDrift Q b k u (X ω u.toNNReal) := fun r hr ↦ by
          refine hsde_ω n j hj.le r ⟨hr.1, hr.2.trans hs₁t₁⟩ fun u hu ↦ ?_
          have hu_nn : 0 ≤ u := (NNReal.coe_nonneg s₀).trans hu.1
          have hu_mem : u.toNNReal ∈ Icc s₀ s₁ :=
            ⟨(Real.le_toNNReal_iff_coe_le hu_nn).mpr hu.1,
              Real.toNNReal_le_iff_le_coe.mpr (hu.2.le.trans (NNReal.coe_le_coe.mpr hr.2))⟩
          simpa only [Real.coe_toNNReal u hu_nn] using hstay_all u.toNNReal hu_mem
        have hg1' : IsGlobalDriftPot α M (max L_k 1) 1 (localizedDrift Q b k)
            (fun r w ↦ ((1 : ℕ) : ℝ) * killingProfile Q k r w) := by
          simpa only [Nat.cast_one] using hg1
        have hgood := good_step_pointwise_error (U := U) hb k m hLk hg0 hg1' ht₁0 hφ_cont hφ_01
          hU_eq hU_pde hs₀₁ hs₁t₁ (hdiff_s.symm ▸ hh_le1) (hX_cont ω) hS_ω hsde_step
        rw [Set.indicator_of_mem hAj]
        simpa only [M_main, Set.indicator_of_mem hAj, Z, E_exp, ΔB, hdiff_s, Err_good,
          N_t, N_1, N_2, γ] using hgood
    · simp only [Set.indicator_of_notMem hAj, M_main, sub_self, abs_zero]
      exact add_nonneg (hErr_bad_nn ω) (hErr_good_nn ω)
  have hsub_eq : ∫ ω, Set.indicator A_j (fun ω ↦ Z s₁ ω - Z s₀ ω) ω ∂P =
      ∫ ω, (Set.indicator A_j (fun ω ↦ Z s₁ ω - Z s₀ ω) ω - M_main ω) ∂P := by
    rw [integral_sub hZ_diff_int hM_int, hM_zero, sub_zero]
  rw [hsub_eq]
  calc
    |∫ ω, (Set.indicator A_j (fun ω ↦ Z s₁ ω - Z s₀ ω) ω - M_main ω) ∂P|
      ≤ ∫ ω, |Set.indicator A_j (fun ω ↦ Z s₁ ω - Z s₀ ω) ω - M_main ω| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (Err_bad ω + Err_good ω) ∂P :=
        integral_mono_ae (hZ_diff_int.sub hM_int).abs (hErr_bad_int.add hErr_good_int) hpt_ae
    _ = ∫ ω, Err_bad ω ∂P + ∫ ω, Err_good ω ∂P := integral_add hErr_bad_int hErr_good_int
    _ ≤ C_step * h ^ (1 + θ) := hInt_tot

end OneStepDecomposition

end PaperLib.ProbabilityTheory
