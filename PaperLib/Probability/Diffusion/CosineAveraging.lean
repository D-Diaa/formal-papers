/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.Diffusion.MartingaleTightness
public import PaperLib.Probability.FunctionalLimit.PathConvergence

import PaperLib.Probability.MarkovProcess.PathLawFamily
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Cosine-Mode Approximation and Averaged Martingale Identification

This module establishes the cosine-mode Stone–Weierstrass approximation and the weak-limit
martingale identification step for fast–slow diffusions whose fast coordinate evolves on a
reflecting interval `[0, τ]` with diffusivity `a_n → +∞` (Pavliotis–Stuart 2008, Ch. 10 & §17.4):

1. `PaperLib.ProbabilityTheory.exists_cosine_mode_approx`: any continuous function on
   `[0, τ] × ℝ^d` supported in `‖y‖ ≤ R₀` with zero `[0, τ]`-average can be uniformly approximated
   by finite sums of positive-frequency Neumann cosine modes `cos((k + 1) π u / τ) * c_k(y)` with
   `c_k ∈ CompactSupportC2Domain (Fin d → ℝ)`.
2. `PaperLib.ProbabilityTheory.isMartingaleProblemSolution_averaged_of_weak_limit`: every weak
   limit point `Q` on `C(ℝ≥0, Fin d → ℝ)` of the slow component `Y_n` solves the averaged
   martingale problem over `CompactSupportC2Domain (Fin d → ℝ)`.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_cosine_mode_approx`
* `PaperLib.ProbabilityTheory.isMartingaleProblemSolution_averaged_of_weak_limit`

* `\label{ca:sec}`: section overview.
* `\label{ca:thm-cosine-averaging}`:
  `PaperLib.ProbabilityTheory.exists_cosine_mode_approx`,
  `PaperLib.ProbabilityTheory.isMartingaleProblemSolution_averaged_of_weak_limit`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Interval Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Positive-Frequency Cosine-Mode Approximation -/

section CosineModeApproximation

private lemma integral_cos_nat_mul_pi_div_eq_zero {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hk : 0 < k) :
    ∫ u in (0 : ℝ)..τ, Real.cos ((k : ℝ) * Real.pi * u / τ) = 0 := by
  let ω : ℝ := (k : ℝ) * Real.pi / τ
  have hω : ω ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x) / ω)
        (Real.cos ((k : ℝ) * Real.pi * u / τ)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ω * x) ω u := by
      simpa using (hasDerivAt_id u).const_mul ω
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * u) * ω) u :=
      (Real.hasDerivAt_sin (ω * u)).comp u h1
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x) / ω)
        (Real.cos (ω * u) * ω / ω) u := h2.div_const ω
    have hsimp : Real.cos (ω * u) * ω / ω = Real.cos ((k : ℝ) * Real.pi * u / τ) := by
      rw [mul_div_cancel_right₀ _ hω]
      congr 1; dsimp only [ω]; ring
    rwa [hsimp] at h3
  have hcont : Continuous (fun u : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * u / τ)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const τ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 τ)]
  have hωτ : ω * τ = (k : ℝ) * Real.pi := by dsimp only [ω]; field_simp [hτ.ne']
  rw [hωτ, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero]
  simp

private lemma cos_mul_cos_eq (a b : ℝ) :
    Real.cos a * Real.cos b = (1 / 2 : ℝ) * Real.cos (a + b) + (1 / 2 : ℝ) * Real.cos (a - b) := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- **Positive-frequency cosine-mode Stone–Weierstrass approximation**: every continuous function
`h : ℝ → (Fin d → ℝ) → ℝ` on `[0, τ] × ℝ^d` that vanishes outside `‖y‖ ≤ R₀` and has zero
`[0, τ]`-average in its first variable can be uniformly approximated on `[0, τ] × ℝ^d` by a finite
sum `∑ k, cos((k + 1) π u / τ) * c k y` with `c k ∈ CompactSupportC2Domain (Fin d → ℝ)`. -/
theorem exists_cosine_mode_approx {d : ℕ} {τ R₀ : ℝ} (hτ : 0 < τ) (hR₀ : 0 < R₀)
    {h : ℝ → (Fin d → ℝ) → ℝ}
    (hh_cont : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ h p.1 p.2) (Icc 0 τ ×ˢ Set.univ))
    (hh_supp : ∀ u ∈ Icc 0 τ, ∀ y, R₀ < ‖y‖ → h u y = 0)
    (hh_mean : ∀ y, ∫ u in (0 : ℝ)..τ, h u y = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (c : Fin N → (Fin d → ℝ) → ℝ),
      (∀ k, c k ∈ CompactSupportC2Domain (Fin d → ℝ)) ∧
      ∀ u ∈ Icc 0 τ, ∀ y : Fin d → ℝ,
        |h u y - ∑ k : Fin N, Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * c k y| ≤ δ := by
  let K : Set (ℝ × (Fin d → ℝ)) := Icc 0 τ ×ˢ Metric.closedBall (0 : Fin d → ℝ) (R₀ + 2)
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 (R₀ + 2))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let isCosSum (F : C(K, ℝ)) : Prop :=
    ∃ (m : ℕ) (g : ℕ → (Fin d → ℝ) → ℝ),
      (∀ k, ContDiff ℝ 2 (g k)) ∧
      ∀ p : K, F p = ∑ k ∈ Finset.range m,
        Real.cos ((k : ℝ) * Real.pi * p.1.1 / τ) * g k p.1.2
  have hadd : ∀ {F₁ F₂ : C(K, ℝ)}, isCosSum F₁ → isCosSum F₂ → isCosSum (F₁ + F₂) := by
    rintro F₁ F₂ ⟨m₁, g₁, hg₁, hF₁⟩ ⟨m₂, g₂, hg₂, hF₂⟩
    refine ⟨max m₁ m₂, fun k y ↦ (if k < m₁ then g₁ k y else 0) + (if k < m₂ then g₂ k y else 0),
      fun k ↦ ?_, fun p ↦ ?_⟩
    · have h1 : ContDiff ℝ 2 (fun y ↦ if k < m₁ then g₁ k y else 0) := by
        split_ifs
        · exact hg₁ k
        · exact contDiff_const
      have h2 : ContDiff ℝ 2 (fun y ↦ if k < m₂ then g₂ k y else 0) := by
        split_ifs
        · exact hg₂ k
        · exact contDiff_const
      exact h1.add h2
    · simp only [ContinuousMap.add_apply, hF₁ p, hF₂ p, mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ k ∈ Finset.range (max m₁ m₂),
          Real.cos ((k : ℝ) * Real.pi * p.1.1 / τ) * (if k < m₁ then g₁ k p.1.2 else 0) =
          ∑ k ∈ Finset.range m₁, Real.cos ((k : ℝ) * Real.pi * p.1.1 / τ) * g₁ k p.1.2 := by
        rw [← Finset.sum_subset (Finset.range_mono (le_max_left m₁ m₂))]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk; simp [hk]
        · intro k _ hk; rw [Finset.mem_range] at hk; simp [hk]
      have hs2 : ∑ k ∈ Finset.range (max m₁ m₂),
          Real.cos ((k : ℝ) * Real.pi * p.1.1 / τ) * (if k < m₂ then g₂ k p.1.2 else 0) =
          ∑ k ∈ Finset.range m₂, Real.cos ((k : ℝ) * Real.pi * p.1.1 / τ) * g₂ k p.1.2 := by
        rw [← Finset.sum_subset (Finset.range_mono (le_max_right m₁ m₂))]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk; simp [hk]
        · intro k _ hk; rw [Finset.mem_range] at hk; simp [hk]
      rw [hs1, hs2]
  have hzero : isCosSum (0 : C(K, ℝ)) := ⟨0, fun _ _ ↦ 0, fun _ ↦ contDiff_const, fun p ↦ by simp⟩
  have hsingle (k : ℕ) (g : (Fin d → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) :
      isCosSum ⟨fun p : K ↦ Real.cos ((k : ℝ) * Real.pi * p.1.1 / τ) * g p.1.2,
        (Real.continuous_cos.comp
          ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).div_const τ)).mul
          (hg.continuous.comp (continuous_snd.comp continuous_subtype_val))⟩ := by
    refine ⟨k + 1, fun j y ↦ if j = k then g y else 0, fun j ↦ ?_, fun p ↦ ?_⟩
    · by_cases hjk : j = k
      · simp [hjk, hg]
      · simp [hjk, contDiff_const]
    · simp only [ContinuousMap.coe_mk]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb]
      · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
  have hmul_single (a b : ℕ) (fa fb : (Fin d → ℝ) → ℝ)
      (hfa : ContDiff ℝ 2 fa) (hfb : ContDiff ℝ 2 fb) :
      isCosSum ⟨fun p : K ↦
          (Real.cos ((a : ℝ) * Real.pi * p.1.1 / τ) * fa p.1.2) *
          (Real.cos ((b : ℝ) * Real.pi * p.1.1 / τ) * fb p.1.2),
        ((Real.continuous_cos.comp
          ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).div_const τ)).mul
          (hfa.continuous.comp (continuous_snd.comp continuous_subtype_val))).mul
        ((Real.continuous_cos.comp
          ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).div_const τ)).mul
          (hfb.continuous.comp (continuous_snd.comp continuous_subtype_val)))⟩ := by
    let g_half : (Fin d → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (fa y * fb y)
    have hg_half : ContDiff ℝ 2 g_half := contDiff_const.mul (hfa.mul hfb)
    let c_diff : ℕ := Int.natAbs ((a : ℤ) - (b : ℤ))
    have hsum := hadd (hsingle (a + b) g_half hg_half) (hsingle c_diff g_half hg_half)
    convert hsum using 1
    ext p
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, g_half]
    have hcos_add : Real.cos (((a + b : ℕ) : ℝ) * Real.pi * p.1.1 / τ) =
        Real.cos ((a : ℝ) * Real.pi * p.1.1 / τ + (b : ℝ) * Real.pi * p.1.1 / τ) := by
      congr 1; push_cast; ring
    have hcos_diff : Real.cos ((c_diff : ℝ) * Real.pi * p.1.1 / τ) =
        Real.cos ((a : ℝ) * Real.pi * p.1.1 / τ - (b : ℝ) * Real.pi * p.1.1 / τ) := by
      rcases le_total b a with hba | hab
      · have hcd : (c_diff : ℝ) = (a : ℝ) - (b : ℝ) := by
          have : c_diff = a - b := by omega
          rw [this, Nat.cast_sub hba]
        rw [hcd]; congr 1; ring
      · have hcd : (c_diff : ℝ) = (b : ℝ) - (a : ℝ) := by
          have : c_diff = b - a := by omega
          rw [this, Nat.cast_sub hab]
        rw [hcd, ← Real.cos_neg]; congr 1; ring
    rw [hcos_add, hcos_diff]
    have hcc := cos_mul_cos_eq ((a : ℝ) * Real.pi * p.1.1 / τ) ((b : ℝ) * Real.pi * p.1.1 / τ)
    linear_combination fa p.1.2 * fb p.1.2 * hcc
  have hsum_mem : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → C(K, ℝ)),
      (∀ i ∈ s, isCosSum (F i)) → isCosSum (∑ i ∈ s, F i) := by
    intro s F
    refine Finset.induction_on s (fun _ ↦ by simpa using hzero) fun a s ha ih hF ↦ ?_
    rw [Finset.sum_insert ha]
    exact hadd (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  let 𝒜 : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {F | isCosSum F}
      mul_mem' := by
        rintro F₁ F₂ ⟨m₁, g₁, hg₁, hF₁⟩ ⟨m₂, g₂, hg₂, hF₂⟩
        let term : ℕ × ℕ → C(K, ℝ) := fun q ↦
          ⟨fun p : K ↦
            (Real.cos ((q.1 : ℝ) * Real.pi * p.1.1 / τ) * g₁ q.1 p.1.2) *
            (Real.cos ((q.2 : ℝ) * Real.pi * p.1.1 / τ) * g₂ q.2 p.1.2),
          ((Real.continuous_cos.comp
            ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).div_const τ)).mul
            ((hg₁ q.1).continuous.comp (continuous_snd.comp continuous_subtype_val))).mul
          ((Real.continuous_cos.comp
            ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).div_const τ)).mul
            ((hg₂ q.2).continuous.comp (continuous_snd.comp continuous_subtype_val)))⟩
        have heq : F₁ * F₂ = ∑ q ∈ Finset.range m₁ ×ˢ Finset.range m₂, term q := by
          ext p
          simp only [ContinuousMap.mul_apply, hF₁ p, hF₂ p, ContinuousMap.coe_sum,
            Finset.sum_apply, term, ContinuousMap.coe_mk]
          rw [Finset.sum_product, Finset.sum_mul_sum]
        rw [heq]
        exact hsum_mem _ term fun q _ ↦ hmul_single q.1 q.2 (g₁ q.1) (g₂ q.2) (hg₁ q.1) (hg₂ q.2)
      add_mem' := fun h1 h2 ↦ hadd h1 h2
      algebraMap_mem' := fun r ↦ by
        refine ⟨1, fun _ _ ↦ r, fun _ ↦ contDiff_const, fun p ↦ ?_⟩
        simp [Algebra.algebraMap_eq_smul_one] }
  have hsep : 𝒜.SeparatesPoints := by
    intro p q hpq
    have hne : p.1 ≠ q.1 := fun h' ↦ hpq (Subtype.ext h')
    by_cases hu : p.1.1 ≠ q.1.1
    · refine ⟨_, ⟨⟨fun x : K ↦ Real.cos (Real.pi * x.1.1 / τ),
        Real.continuous_cos.comp
          ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).div_const τ)⟩,
        ?_, rfl⟩, ?_⟩
      · have hs := hsingle 1 (fun _ ↦ 1) contDiff_const
        change isCosSum _
        convert hs using 1; ext x; simp
      · dsimp only
        have hp_mem : Real.pi * p.1.1 / τ ∈ Icc 0 Real.pi :=
          ⟨by have := p.2.1.1; positivity,
            (div_le_iff₀ hτ).mpr (by nlinarith [p.2.1.2, Real.pi_pos])⟩
        have hq_mem : Real.pi * q.1.1 / τ ∈ Icc 0 Real.pi :=
          ⟨by have := q.2.1.1; positivity,
            (div_le_iff₀ hτ).mpr (by nlinarith [q.2.1.2, Real.pi_pos])⟩
        intro hcos
        have heq := Real.strictAntiOn_cos.injOn hp_mem hq_mem hcos
        have hmul : p.1.1 = q.1.1 := by
          have := congrArg (· * τ) heq
          field_simp [hτ.ne', Real.pi_ne_zero] at this
          exact this
        exact hu hmul
    · push Not at hu
      have hy : p.1.2 ≠ q.1.2 := fun hy' ↦ hne (Prod.ext hu hy')
      obtain ⟨i, hi⟩ : ∃ i : Fin d, p.1.2 i ≠ q.1.2 i := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      refine ⟨_, ⟨⟨fun x : K ↦ x.1.2 i,
        (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)⟩,
        ?_, rfl⟩, hi⟩
      have hs := hsingle 0 (fun y : Fin d → ℝ ↦ y i) (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
      change isCosSum _
      convert hs using 1; ext x; simp
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints 𝒜 hsep
  have hK_sub : K ⊆ Icc 0 τ ×ˢ Set.univ := fun p hp ↦ ⟨hp.1, trivial⟩
  let hK : C(K, ℝ) :=
    ⟨fun p : K ↦ h p.1.1 p.1.2,
      (hh_cont.mono hK_sub).comp_continuous continuous_subtype_val fun p ↦ p.2⟩
  have hmem_clos : hK ∈ (𝒜.topologicalClosure : Set C(K, ℝ)) := by
    rw [hdense]; trivial
  obtain ⟨F, hF_mem, hF_dist⟩ := Metric.mem_closure_iff.mp hmem_clos (δ / 3) (by positivity)
  rcases hF_mem with ⟨m, g, hg_c2, hF_eq⟩
  have hF_pt : ∀ u ∈ Icc 0 τ, ∀ y ∈ Metric.closedBall (0 : Fin d → ℝ) (R₀ + 2),
      |h u y - ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * Real.pi * u / τ) * g k y| ≤ δ / 3 := by
    intro u hu y hy
    have h1 := ContinuousMap.dist_apply_le_dist (f := hK) (g := F) ⟨(u, y), hu, hy⟩
    rw [Real.dist_eq, hF_eq ⟨(u, y), hu, hy⟩] at h1
    exact h1.trans hF_dist.le
  let g0 : (Fin d → ℝ) → ℝ := if 0 < m then g 0 else 0
  have hg0_bound : ∀ y ∈ Metric.closedBall (0 : Fin d → ℝ) (R₀ + 2), |g0 y| ≤ δ / 3 := by
    intro y hy
    by_cases hm : 0 < m
    · simp only [g0, hm, ↓reduceIte]
      have hterm_ii (k : ℕ) : IntervalIntegrable
          (fun u : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * u / τ) * g k y) volume 0 τ :=
        ((Real.continuous_cos.comp
          ((continuous_const.mul continuous_id).div_const τ)).mul
            continuous_const).intervalIntegrable 0 τ
      have hsum_int : ∫ u in (0 : ℝ)..τ,
          (∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * Real.pi * u / τ) * g k y) = τ * g 0 y := by
        rw [intervalIntegral.integral_finsetSum fun k _ ↦ hterm_ii k]
        rw [Finset.sum_eq_single 0]
        · simp [smul_eq_mul]
        · intro k _ hk0
          rw [intervalIntegral.integral_mul_const,
            integral_cos_nat_mul_pi_div_eq_zero hτ (Nat.pos_of_ne_zero hk0), zero_mul]
        · intro h0; exact (h0 (Finset.mem_range.mpr hm)).elim
      have hdiff_int : ∫ u in (0 : ℝ)..τ,
          (h u y - ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * Real.pi * u / τ) * g k y) =
          -(τ * g 0 y) := by
        have hch : IntervalIntegrable (fun u : ℝ ↦ h u y) volume 0 τ := by
          have hc : ContinuousOn (fun u : ℝ ↦ h u y) (Icc 0 τ) :=
            hh_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu ↦
              ⟨hu, trivial⟩
          exact hc.intervalIntegrable_of_Icc hτ.le
        have hcs : IntervalIntegrable (fun u : ℝ ↦
            ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * Real.pi * u / τ) * g k y) volume 0 τ := by
          have heq_s : (fun u : ℝ ↦
              ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * Real.pi * u / τ) * g k y) =
              ∑ k ∈ Finset.range m, fun u : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * u / τ) * g k y := by
            ext u; simp
          rw [heq_s]
          exact IntervalIntegrable.sum _ fun k _ ↦ hterm_ii k
        rw [intervalIntegral.integral_sub hch hcs, hh_mean y, hsum_int, zero_sub]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
        (f := fun u ↦ h u y - ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * Real.pi * u / τ) * g k y)
        (C := δ / 3) fun u hu ↦ by
          rw [Set.uIoc_of_le hτ.le] at hu
          exact (Real.norm_eq_abs _).trans_le (hF_pt u ⟨hu.1.le, hu.2⟩ y hy)
      rw [hdiff_int, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hτ, sub_zero,
        abs_of_pos hτ] at hnorm
      nlinarith
    · simp only [g0, hm, ↓reduceIte, Pi.zero_apply, abs_zero]
      positivity
  let N : ℕ := m - 1
  let b0 : ContDiffBump (0 : ℝ) :=
    { rIn := R₀ + 1, rOut := R₀ + 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let ψ : (Fin d → ℝ) → ℝ := fun y ↦ ∏ i : Fin d, b0 (y i)
  have hψ_nn (y : Fin d → ℝ) : 0 ≤ ψ y := Finset.prod_nonneg fun _ _ ↦ b0.nonneg
  have hψ_le1 (y : Fin d → ℝ) : ψ y ≤ 1 :=
    (Finset.prod_induction (fun i : Fin d ↦ b0 (y i)) (fun r : ℝ ↦ 0 ≤ r ∧ r ≤ 1)
      (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩) ⟨zero_le_one, le_rfl⟩
      (fun _ _ ↦ ⟨b0.nonneg, b0.le_one⟩)).2
  have hψ_one {y : Fin d → ℝ} (hy : ‖y‖ ≤ R₀ + 1) : ψ y = 1 :=
    Finset.prod_eq_one fun i _ ↦ b0.one_of_mem_closedBall <| by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_pi_norm y i).trans hy
  have hψ_zero {y : Fin d → ℝ} (hy : R₀ + 2 < ‖y‖) : ψ y = 0 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, R₀ + 2 < ‖y i‖ := by
      by_contra hall; push Not at hall
      exact hy.not_ge ((pi_norm_le_iff_of_nonneg (by linarith)).mpr hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (b0.zero_of_le_dist (by rw [dist_zero_right]; exact hi.le))
  have hψ_dom : ψ ∈ CompactSupportC2Domain (Fin d → ℝ) := by
    rw [mem_compactSupportC2Domain_iff]
    refine ⟨?_, ?_⟩
    · have hprod : ContDiff ℝ 2 (∏ i : Fin d, fun y : Fin d → ℝ ↦ b0 (y i)) :=
        Finset.prod_induction (fun i (y : Fin d → ℝ) ↦ b0 (y i)) (fun q ↦ ContDiff ℝ 2 q)
          (fun _ _ hf hg ↦ hf.mul hg) contDiff_const fun i _ ↦
            b0.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
      convert hprod using 1; ext y; simp [ψ]
    · refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin d → ℝ) (R₀ + 2)) fun y hy ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      exact hy (hψ_zero hlt)
  let c : Fin N → (Fin d → ℝ) → ℝ := fun k y ↦ g (k.1 + 1) y * ψ y
  refine ⟨N, c, fun k ↦ ?_, fun u hu y ↦ ?_⟩
  · rw [mem_compactSupportC2Domain_iff] at hψ_dom ⊢
    exact ⟨(hg_c2 (k.1 + 1)).mul hψ_dom.1, hψ_dom.2.mul_left⟩
  · have hsum_split : ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * Real.pi * u / τ) * g k y =
        g0 y + ∑ k : Fin N, Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y := by
      rcases m with _ | m'
      · simp [g0, N]
      · simp only [g0, Nat.succ_pos, ↓reduceIte, N]
        rw [Finset.sum_range_succ', Fin.sum_univ_eq_sum_range
          (fun j ↦ Real.cos (((j : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (j + 1) y)]
        simp [add_comm]
    have hsum_c : ∑ k : Fin N, Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * c k y =
        ψ y * ∑ k : Fin N, Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [c]; ring
    rw [hsum_c]
    by_cases hy1 : ‖y‖ ≤ R₀
    · have hyB : y ∈ Metric.closedBall (0 : Fin d → ℝ) (R₀ + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [hψ_one (by linarith), one_mul]
      have h1 := hF_pt u hu y hyB
      rw [hsum_split] at h1
      have h2 := hg0_bound y hyB
      have htri : |h u y - ∑ k : Fin N,
          Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y| ≤
          |h u y - (g0 y + ∑ k : Fin N,
            Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y)| + |g0 y| := by
        have heq : h u y - ∑ k : Fin N,
            Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y =
            (h u y - (g0 y + ∑ k : Fin N,
              Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y)) + g0 y := by ring
        rw [heq]; exact abs_add_le _ _
      linarith
    · push Not at hy1
      rw [hh_supp u hu y hy1, zero_sub, abs_neg]
      by_cases hy2 : ‖y‖ ≤ R₀ + 2
      · have hyB : y ∈ Metric.closedBall (0 : Fin d → ℝ) (R₀ + 2) := by
          rwa [Metric.mem_closedBall, dist_zero_right]
        have h1 := hF_pt u hu y hyB
        rw [hh_supp u hu y hy1, zero_sub, abs_neg, hsum_split] at h1
        have h2 := hg0_bound y hyB
        have hpos_sum : |∑ k : Fin N,
            Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y| ≤ 2 * (δ / 3) := by
          have heq : ∑ k : Fin N,
              Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y =
              (g0 y + ∑ k : Fin N,
                Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y) - g0 y := by ring
          rw [heq]
          exact (abs_sub _ _).trans (by linarith)
        rw [abs_mul, abs_of_nonneg (hψ_nn y)]
        have hle1 : ψ y ≤ 1 := hψ_le1 y
        nlinarith [abs_nonneg (∑ k : Fin N,
          Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * u / τ) * g (k.1 + 1) y)]
      · push Not at hy2
        rw [hψ_zero hy2, zero_mul, abs_zero]
        exact hδ.le

end CosineModeApproximation

/-! ### 2. Weak-Limit Averaged Martingale Problem Identification -/

section WeakLimitAveraging

private lemma integral_mul_martingale_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t)
    {H : Ω → ℝ} (hH_meas : StronglyMeasurable[ℱ s] H) {CH : ℝ} (hH_bdd : ∀ ω, |H ω| ≤ CH) :
    ∫ ω, H ω * (M t ω - M s ω) ∂P = 0 := by
  have hH_ae : AEStronglyMeasurable H P := (hH_meas.mono (ℱ.le s)).aestronglyMeasurable
  have hH_bound : ∀ᵐ ω ∂P, ‖H ω‖ ≤ CH :=
    ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hH_bdd ω)
  have hHMt : Integrable (fun ω ↦ H ω * M t ω) P := (hM.integrable t).bdd_mul hH_ae hH_bound
  have hHMs : Integrable (fun ω ↦ H ω * M s ω) P := (hM.integrable s).bdd_mul hH_ae hH_bound
  have hce : P[fun ω ↦ H ω * M t ω | ℱ s] =ᵐ[P] fun ω ↦ H ω * M s ω := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hH_meas hHMt (hM.integrable t)
    filter_upwards [h1, hM.condExp_ae_eq hst] with ω hω1 hω2
    change P[H * M t | ℱ s] ω = H ω * M s ω
    rw [hω1, Pi.mul_apply, hω2]
  have heq : ∫ ω, H ω * M t ω ∂P = ∫ ω, H ω * M s ω ∂P := by
    calc ∫ ω, H ω * M t ω ∂P
        = ∫ ω, P[fun ω ↦ H ω * M t ω | ℱ s] ω ∂P := (integral_condExp (ℱ.le s)).symm
      _ = ∫ ω, H ω * M s ω ∂P := integral_congr_ae hce
  have hsub : (fun ω ↦ H ω * (M t ω - M s ω)) = fun ω ↦ H ω * M t ω - H ω * M s ω :=
    funext fun ω ↦ mul_sub _ _ _
  rw [hsub, integral_sub hHMt hHMs, heq, sub_self]

private lemma continuous_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_intervalIntegral_path {S : Type*} [TopologicalSpace S]
    [FirstCountableTopology C(ℝ≥0, S)] {g : S → ℝ}
    (hg : Continuous g) {Mg : ℝ} (hMg : ∀ y, |g y| ≤ Mg) (s t : ℝ≥0) :
    Continuous (fun γ : C(ℝ≥0, S) ↦ ∫ r in (s : ℝ)..(t : ℝ), g (γ r.toNNReal)) := by
  rw [continuous_iff_seqContinuous]
  intro v γ hv
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ max 0 Mg) volume (s : ℝ) (t : ℝ) :=
    intervalIntegrable_const
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ max 0 Mg) ?_ ?_ hdom ?_
  · exact Eventually.of_forall fun n ↦
      ((hg.comp ((v n).continuous.comp continuous_real_toNNReal)).aestronglyMeasurable)
  · exact Eventually.of_forall fun n ↦ ae_of_all _ fun r _ ↦
      (Real.norm_eq_abs _).trans_le ((hMg _).trans (le_max_right _ _))
  · exact ae_of_all _ fun r _ ↦
      (hg.tendsto _).comp ((continuous_eval_const r.toNNReal).tendsto γ |>.comp hv)

private lemma stronglyMeasurable_intervalIntegral_fin {S : Type*}
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {g : S → ℝ} (hg : Continuous g) {Mg : ℝ} (hMg : ∀ y, |g y| ≤ Mg) (t : ℝ≥0) :
    StronglyMeasurable[pathFiltration S t]
      (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) := by
  have heq : (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) =
      (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) ∘
        pathStop t := by
    ext γ
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hr
    have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp [pathStop_apply, min_eq_left hr_le]
  rw [heq]
  exact ((continuous_intervalIntegral_path hg hMg 0 t).measurable.comp
    (measurable_pathStop_pathFiltration t)).stronglyMeasurable

/-- **Weak-limit identification for fast–slow cosine averaging**: if `a_n → +∞`, `θ_n ∈ [0, τ]`
a.s., `(θ_n, Y_n)` solves the joint fast–slow martingale problem on all cosine-mode products
`cos(k π u / τ) * c(y)` (`k : ℕ`, `c ∈ CompactSupportC2Domain (Fin d → ℝ)`), and the slow path
laws `(P n).map (continuousPathOf (Y n))` converge weakly to `Q`, then the canonical coordinate
process under `Q` solves the averaged martingale problem over `CompactSupportC2Domain (Fin d → ℝ)`
for any `(b_bar, A_bar)` equal to the uniform `[0, τ]`-averages of `(b, A)`. -/
theorem isMartingaleProblemSolution_averaged_of_weak_limit {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b_bar : (Fin d → ℝ) → Fin d → ℝ}
    {A_bar : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hb_cont : ∀ i, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i))
    (hA_cont : ∀ i j, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ A p.1 p.2 i j))
    {Cb CA : ℝ} (hCb : 0 ≤ Cb) (hCA : 0 ≤ CA)
    (hb_bdd : ∀ u y i, |b u y i| ≤ Cb) (hA_bdd : ∀ u y i j, |A u y i j| ≤ CA)
    (hb_bar : ∀ y i, b_bar y i = τ⁻¹ * ∫ u in (0 : ℝ)..τ, b u y i)
    (hA_bar : ∀ y i j, A_bar y i j = τ⁻¹ * ∫ u in (0 : ℝ)..τ, A u y i j)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {θ : ∀ n, ℝ≥0 → Ω n → ℝ} {Y : ∀ n, ℝ≥0 → Ω n → Fin d → ℝ}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hθ_adp : ∀ n, Adapted (ℱ n) (θ n))
    (hθ_cont : ∀ n, ∀ᵐ om ∂(P n), Continuous (fun t ↦ θ n t om))
    (hθ_mem : ∀ n, ∀ᵐ om ∂(P n), ∀ t : ℝ≥0, θ n t om ∈ Icc 0 τ)
    (hY_adp : ∀ n, Adapted (ℱ n) (Y n))
    (hY_cont : ∀ n, ∀ᵐ om ∂(P n), Continuous (fun t ↦ Y n t om))
    (hmart_cos : ∀ n, ∀ k : ℕ, ∀ c ∈ CompactSupportC2Domain (Fin d → ℝ),
      Martingale (fun t om ↦
        Real.cos ((k : ℝ) * Real.pi * θ n t om / τ) * c (Y n t om) -
        Real.cos ((k : ℝ) * Real.pi * θ n 0 om / τ) * c (Y n 0 om) -
        ∫ r in (0 : ℝ)..(t : ℝ),
          (Real.cos ((k : ℝ) * Real.pi * θ n r.toNNReal om / τ) *
            (-(1 / 2 : ℝ) * (a n) ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2 * c (Y n r.toNNReal om) +
              multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
                c (Y n r.toNNReal om)))) (ℱ n) (P n))
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (hweak : Tendsto (fun n ↦ ((P n).map (continuousPathOf (Y n))).toProbabilityMeasure)
      atTop (𝓝 Q.toProbabilityMeasure)) :
    IsMartingaleProblemSolution
      (multivariateDiffusionGenerator b_bar A_bar)
      (CompactSupportC2Domain (Fin d → ℝ)) (pathFiltration (Fin d → ℝ))
      (fun t (γ : C(ℝ≥0, Fin d → ℝ)) ↦ γ t) Q := by
  have hb_bar_cont (i : Fin d) : Continuous (fun y : Fin d → ℝ ↦ b_bar y i) := by
    have heq : (fun y : Fin d → ℝ ↦ b_bar y i) =
        fun y ↦ τ⁻¹ * ∫ u in (0 : ℝ)..τ, b u y i := funext fun y ↦ hb_bar y i
    rw [heq]
    refine continuous_const.mul ?_
    rw [continuous_iff_seqContinuous]
    intro v y hv
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Cb)
      (Eventually.of_forall fun n ↦
        ((hb_cont i).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun u _ ↦
        (Real.norm_eq_abs _).trans_le (hb_bdd _ _ _))
      intervalIntegrable_const
      (ae_of_all _ fun u _ ↦ by
        have hv' : Tendsto (fun n ↦ (u, v n)) atTop (𝓝 (u, y)) := tendsto_const_nhds.prodMk_nhds hv
        exact ((hb_cont i).tendsto (u, y)).comp hv')
  have hA_bar_cont (i j : Fin d) : Continuous (fun y : Fin d → ℝ ↦ A_bar y i j) := by
    have heq : (fun y : Fin d → ℝ ↦ A_bar y i j) =
        fun y ↦ τ⁻¹ * ∫ u in (0 : ℝ)..τ, A u y i j := funext fun y ↦ hA_bar y i j
    rw [heq]
    refine continuous_const.mul ?_
    rw [continuous_iff_seqContinuous]
    intro v y hv
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ CA)
      (Eventually.of_forall fun n ↦
        ((hA_cont i j).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun u _ ↦
        (Real.norm_eq_abs _).trans_le (hA_bdd _ _ _ _))
      intervalIntegrable_const
      (ae_of_all _ fun u _ ↦ by
        have hv' : Tendsto (fun n ↦ (u, v n)) atTop (𝓝 (u, y)) := tendsto_const_nhds.prodMk_nhds hv
        exact ((hA_cont i j).tendsto (u, y)).comp hv')
  have hb_bar_bdd (y : Fin d → ℝ) (i : Fin d) : |b_bar y i| ≤ Cb := by
    rw [hb_bar, abs_mul, abs_of_pos (inv_pos.mpr hτ)]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
      (f := fun u ↦ b u y i) (C := Cb) fun u _ ↦ (Real.norm_eq_abs _).trans_le (hb_bdd u y i)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hτ] at hi
    calc τ⁻¹ * |∫ u in (0 : ℝ)..τ, b u y i| ≤ τ⁻¹ * (Cb * τ) :=
          mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hτ.le)
      _ = Cb := by field_simp [hτ.ne']
  have hA_bar_bdd (y : Fin d → ℝ) (i j : Fin d) : |A_bar y i j| ≤ CA := by
    rw [hA_bar, abs_mul, abs_of_pos (inv_pos.mpr hτ)]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
      (f := fun u ↦ A u y i j) (C := CA) fun u _ ↦ (Real.norm_eq_abs _).trans_le (hA_bdd u y i j)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hτ] at hi
    calc τ⁻¹ * |∫ u in (0 : ℝ)..τ, A u y i j| ≤ τ⁻¹ * (CA * τ) :=
          mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hτ.le)
      _ = CA := by field_simp [hτ.ne']
  intro f hf
  have hf_cont : Continuous f := (mem_compactSupportC2Domain_iff.mp hf).1.continuous
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℝ, ∀ y, |f y| ≤ Mf := by
    obtain ⟨C, hC⟩ := (mem_compactSupportC2Domain_iff.mp hf).2.exists_bound_of_continuous hf_cont
    exact ⟨max 0 C, fun y ↦ ((Real.norm_eq_abs _).symm.trans_le (hC y)).trans (le_max_right _ _)⟩
  have hMf_nn : 0 ≤ Mf := (abs_nonneg (f 0)).trans (hMf 0)
  obtain ⟨hLf_cont, MLf, hMLf⟩ :=
    contDiff_and_bounded_multivariateDiffusionGenerator hb_cont hA_cont hCb hCA hb_bdd hA_bdd hf
  obtain ⟨hLbar_cont', MLbar, hMLbar'⟩ :=
    contDiff_and_bounded_multivariateDiffusionGenerator
      (b := fun (_ : ℝ) ↦ b_bar) (A := fun (_ : ℝ) ↦ A_bar)
      (fun i ↦ (hb_bar_cont i).comp continuous_snd)
      (fun i j ↦ (hA_bar_cont i j).comp continuous_snd)
      hCb hCA (fun _ y i ↦ hb_bar_bdd y i) (fun _ y i j ↦ hA_bar_bdd y i j) hf
  have hLbar_cont : Continuous (multivariateDiffusionGenerator b_bar A_bar f) :=
    hLbar_cont'.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  have hMLbar : ∀ y, |multivariateDiffusionGenerator b_bar A_bar f y| ≤ MLbar :=
    fun y ↦ hMLbar' (0, y)
  have hMLbar_nn : 0 ≤ MLbar := (abs_nonneg _).trans (hMLbar 0)
  refine ⟨fun t ↦ ae_of_all _ fun γ ↦
    (hLbar_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ), ?_⟩
  let Mbar : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ :=
    dynkinProcess (multivariateDiffusionGenerator b_bar A_bar) (fun t γ ↦ γ t) f
  have hMbar_adp : StronglyAdapted (pathFiltration (Fin d → ℝ)) Mbar := fun t ↦ by
    have h1 : StronglyMeasurable[pathFiltration (Fin d → ℝ) t]
        (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ f (γ t)) :=
      (hf_cont.measurable.comp (measurable_eval_pathFiltration t)).stronglyMeasurable
    have h2 : StronglyMeasurable[pathFiltration (Fin d → ℝ) t]
        (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ f (γ 0)) :=
      (hf_cont.measurable.comp ((measurable_eval_pathFiltration 0).mono
        ((pathFiltration (Fin d → ℝ)).mono zero_le) le_rfl)).stronglyMeasurable
    exact (h1.sub h2).sub (stronglyMeasurable_intervalIntegral_fin hLbar_cont hMLbar t)
  have hMbar_bdd (t : ℝ≥0) : ∃ C : ℝ, ∀ γ, |Mbar t γ| ≤ C := by
    refine ⟨2 * Mf + MLbar * (t : ℝ), fun γ ↦ ?_⟩
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
      (f := fun r ↦ multivariateDiffusionGenerator b_bar A_bar f (γ r.toNNReal)) (C := MLbar)
      fun r _ ↦ (Real.norm_eq_abs _).trans_le (hMLbar _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hi
    calc |Mbar t γ| ≤ |f (γ t) - f (γ 0)| +
            |∫ r in (0 : ℝ)..(t : ℝ),
              multivariateDiffusionGenerator b_bar A_bar f (γ r.toNNReal)| := abs_sub _ _
      _ ≤ (|f (γ t)| + |f (γ 0)|) + MLbar * (t : ℝ) := add_le_add (abs_sub _ _) hi
      _ ≤ (Mf + Mf) + MLbar * (t : ℝ) := add_le_add (add_le_add (hMf _) (hMf _)) le_rfl
      _ = 2 * Mf + MLbar * (t : ℝ) := by ring
  refine martingale_of_cylinder_integral_eq_zero hMbar_adp hMbar_bdd ?_
  intro s t hst m ts hts G hG_cont ⟨CG, hCG⟩
  have hCG_nn : 0 ≤ CG := (abs_nonneg (G (fun _ ↦ 0))).trans (hCG _)
  have hMbar_diff (γ : C(ℝ≥0, Fin d → ℝ)) :
      Mbar t γ - Mbar s γ = f (γ t) - f (γ s) -
        ∫ r in (s : ℝ)..(t : ℝ), multivariateDiffusionGenerator b_bar A_bar f (γ r.toNNReal) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hLbar_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 (s : ℝ))
      ((hLbar_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable
        (s : ℝ) (t : ℝ))
    dsimp only [Function.comp_apply] at h1
    simp only [Mbar, dynkinProcess_apply]; linarith
  let Φ_fun : C(ℝ≥0, Fin d → ℝ) → ℝ := fun γ ↦ G (fun j ↦ γ (ts j)) * (Mbar t γ - Mbar s γ)
  have hΦ_cont : Continuous Φ_fun := by
    have hGγ : Continuous (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ G (fun j ↦ γ (ts j))) :=
      hG_cont.comp (continuous_pi fun j ↦ continuous_eval_const (ts j))
    have hMdiff_cont : Continuous (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ Mbar t γ - Mbar s γ) := by
      simp_rw [hMbar_diff]
      exact ((hf_cont.comp (continuous_eval_const t)).sub
        (hf_cont.comp (continuous_eval_const s))).sub
        (continuous_intervalIntegral_path hLbar_cont hMLbar s t)
    exact hGγ.mul hMdiff_cont
  have hΦ_bdd : ∃ CΦ : ℝ, ∀ γ, |Φ_fun γ| ≤ CΦ := by
    refine ⟨CG * (2 * Mf + MLbar * ((t : ℝ) - (s : ℝ))), fun γ ↦ ?_⟩
    rw [show Φ_fun γ = G (fun j ↦ γ (ts j)) * (Mbar t γ - Mbar s γ) from rfl, abs_mul, hMbar_diff]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
      (f := fun r ↦ multivariateDiffusionGenerator b_bar A_bar f (γ r.toNNReal)) (C := MLbar)
      fun r _ ↦ (Real.norm_eq_abs _).trans_le (hMLbar _)
    have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hstR)] at hi
    have hmd : |f (γ t) - f (γ s) -
        ∫ r in (s : ℝ)..(t : ℝ), multivariateDiffusionGenerator b_bar A_bar f (γ r.toNNReal)| ≤
        2 * Mf + MLbar * ((t : ℝ) - (s : ℝ)) := by
      calc |f (γ t) - f (γ s) - _| ≤ |f (γ t) - f (γ s)| + |_| := abs_sub _ _
        _ ≤ (|f (γ t)| + |f (γ s)|) + MLbar * ((t : ℝ) - (s : ℝ)) := add_le_add (abs_sub _ _) hi
        _ ≤ (Mf + Mf) + MLbar * ((t : ℝ) - (s : ℝ)) :=
            add_le_add (add_le_add (hMf _) (hMf _)) le_rfl
        _ = 2 * Mf + MLbar * ((t : ℝ) - (s : ℝ)) := by ring
    exact mul_le_mul (hCG _) hmd (abs_nonneg _) hCG_nn
  obtain ⟨CΦ, hCΦ⟩ := hΦ_bdd
  let Φ_bcf : BoundedContinuousFunction C(ℝ≥0, Fin d → ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨Φ_fun, hΦ_cont⟩ (2 * max 0 CΦ) fun x y ↦ by
      rw [Real.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      exact (abs_sub _ _).trans (by linarith [hCΦ x, hCΦ y, le_max_right 0 CΦ])
  have hlim_Q : Tendsto (fun n ↦ ∫ γ, Φ_fun γ ∂((P n).map (continuousPathOf (Y n))))
      atTop (𝓝 (∫ γ, Φ_fun γ ∂Q)) := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) Φ_bcf
    simpa [Φ_bcf] using ht
  have hlim_zero : Tendsto (fun n ↦ ∫ γ, Φ_fun γ ∂((P n).map (continuousPathOf (Y n))))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    -- Define the mean-zero residual `h(u, y) = L_u f(y) - L_bar f(y)`.
    let h_res : ℝ → (Fin d → ℝ) → ℝ := fun u y ↦
      multivariateDiffusionGenerator (b u) (A u) f y -
        multivariateDiffusionGenerator b_bar A_bar f y
    have hh_cont : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ h_res p.1 p.2) (Icc 0 τ ×ˢ Set.univ) :=
      (hLf_cont.sub (hLbar_cont.comp continuous_snd)).continuousOn
    obtain ⟨R₀', hR₀'⟩ :=
      (mem_compactSupportC2Domain_iff.mp hf).2.isBounded.subset_closedBall (0 : Fin d → ℝ)
    let R₀ : ℝ := max 1 (R₀' + 1)
    have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hh_supp : ∀ u ∈ Icc 0 τ, ∀ y, R₀ < ‖y‖ → h_res u y = 0 := by
      intro u _ y hy
      have hnotmem : y ∉ tsupport f := fun hmem ↦ by
        have hb := Metric.mem_closedBall.mp (hR₀' hmem)
        rw [dist_zero_right] at hb
        have : R₀' + 1 ≤ R₀ := le_max_right _ _
        linarith
      have hev0 : f =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnotmem
      have hcp0 (j : Fin d) : coordPartial j f =ᶠ[𝓝 y] 0 := by
        filter_upwards [hev0.eventually_nhds] with z hz
        rw [coordPartial_eq_deriv_update]
        have hc : Continuous (fun r : ℝ ↦ Function.update z j r) :=
          continuous_pi fun k ↦ by
            by_cases hkj : k = j
            · subst hkj
              simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hkj]; exact continuous_const
        have hz' : ∀ᶠ w in 𝓝 (Function.update z j (z j)), f w = 0 := by
          rwa [Function.update_eq_self]
        have hupd : (fun r : ℝ ↦ f (Function.update z j r)) =ᶠ[𝓝 (z j)] fun _ ↦ 0 :=
          hc.continuousAt.tendsto.eventually hz'
        rw [hupd.deriv_eq, deriv_const]; rfl
      have hcp2 (i j : Fin d) : coordPartial i (coordPartial j f) y = 0 := by
        have hz : ∀ᶠ w in 𝓝 (Function.update y i (y i)), coordPartial j f w = 0 := by
          rw [Function.update_eq_self]; exact hcp0 j
        rw [coordPartial_eq_deriv_update]
        have hc : Continuous (fun r : ℝ ↦ Function.update y i r) :=
          continuous_pi fun k ↦ by
            by_cases hki : k = i
            · subst hki
              simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hki]; exact continuous_const
        have hupd : (fun r : ℝ ↦ coordPartial j f (Function.update y i r)) =ᶠ[𝓝 (y i)]
            fun _ ↦ 0 :=
          hc.continuousAt.tendsto.eventually hz
        rw [hupd.deriv_eq, deriv_const]
      have hcp1 (i : Fin d) : coordPartial i f y = 0 := (hcp0 i).self_of_nhds
      simp [h_res, multivariateDiffusionGenerator_apply, hcp1, hcp2]
    have hh_mean : ∀ y, ∫ u in (0 : ℝ)..τ, h_res u y = 0 := by
      intro y
      have hLb_int : IntervalIntegrable
          (fun u : ℝ ↦ multivariateDiffusionGenerator (b u) (A u) f y) volume 0 τ :=
        (hLf_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 τ
      rw [intervalIntegral.integral_sub hLb_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      have hL_avg : ∫ u in (0 : ℝ)..τ, multivariateDiffusionGenerator (b u) (A u) f y =
          τ * multivariateDiffusionGenerator b_bar A_bar f y := by
        simp_rw [multivariateDiffusionGenerator_apply]
        have hb_ii (i : Fin d) : IntervalIntegrable
            (fun u : ℝ ↦ b u y i * coordPartial i f y) volume 0 τ :=
          (((hb_cont i).comp (continuous_id.prodMk continuous_const)).mul
            continuous_const).intervalIntegrable 0 τ
        have hA_ii (i j : Fin d) : IntervalIntegrable
            (fun u : ℝ ↦ A u y i j * coordPartial i (coordPartial j f) y) volume 0 τ :=
          (((hA_cont i j).comp (continuous_id.prodMk continuous_const)).mul
            continuous_const).intervalIntegrable 0 τ
        have hAi_ii (i : Fin d) : IntervalIntegrable
            (fun u : ℝ ↦ ∑ j : Fin d, A u y i j * coordPartial i (coordPartial j f) y)
              volume 0 τ :=
          (continuous_sum' _ fun j _ ↦
            ((hA_cont i j).comp (continuous_id.prodMk continuous_const)).mul
              continuous_const).intervalIntegrable 0 τ
        have hsum1_int : IntervalIntegrable
            (fun u : ℝ ↦ ∑ i : Fin d, b u y i * coordPartial i f y) volume 0 τ :=
          (continuous_sum' _ fun i _ ↦
            ((hb_cont i).comp (continuous_id.prodMk continuous_const)).mul
              continuous_const).intervalIntegrable 0 τ
        have hsum2_int : IntervalIntegrable
            (fun u : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              A u y i j * coordPartial i (coordPartial j f) y) volume 0 τ :=
          (continuous_const.mul (continuous_sum' _ fun i _ ↦
            continuous_sum' _ fun j _ ↦
              ((hA_cont i j).comp (continuous_id.prodMk continuous_const)).mul
                continuous_const)).intervalIntegrable 0 τ
        have hI1 : ∫ u in (0 : ℝ)..τ, (∑ i : Fin d, b u y i * coordPartial i f y) =
            ∑ i : Fin d, (∫ u in (0 : ℝ)..τ, b u y i) * coordPartial i f y := by
          rw [intervalIntegral.integral_finsetSum fun i _ ↦ hb_ii i]
          simp_rw [intervalIntegral.integral_mul_const]
        have hI2 : ∫ u in (0 : ℝ)..τ,
            (∑ i : Fin d, ∑ j : Fin d, A u y i j * coordPartial i (coordPartial j f) y) =
            ∑ i : Fin d, ∑ j : Fin d,
              (∫ u in (0 : ℝ)..τ, A u y i j) * coordPartial i (coordPartial j f) y := by
          rw [intervalIntegral.integral_finsetSum fun i _ ↦ hAi_ii i]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [intervalIntegral.integral_finsetSum fun j _ ↦ hA_ii i j]
          simp_rw [intervalIntegral.integral_mul_const]
        rw [intervalIntegral.integral_add hsum1_int hsum2_int,
          intervalIntegral.integral_const_mul, hI1, hI2]
        simp_rw [hb_bar, hA_bar]
        have hmul_b (i : Fin d) :
            (∫ u in (0 : ℝ)..τ, b u y i) * coordPartial i f y =
              τ * (τ⁻¹ * (∫ u in (0 : ℝ)..τ, b u y i) * coordPartial i f y) := by
          field_simp [hτ.ne']
        have hmul_A (i j : Fin d) :
            (∫ u in (0 : ℝ)..τ, A u y i j) * coordPartial i (coordPartial j f) y =
              τ * (τ⁻¹ * (∫ u in (0 : ℝ)..τ, A u y i j) *
                coordPartial i (coordPartial j f) y) := by
          field_simp [hτ.ne']
        simp_rw [hmul_b, hmul_A, ← Finset.mul_sum]; ring
      rw [hL_avg, sub_zero, sub_self]
    let δ : ℝ := ε / (2 * (CG + 1) * ((t : ℝ) - (s : ℝ) + 1))
    have hδ_pos : 0 < δ := by
      have h1 : 0 < CG + 1 := by linarith
      have h2 : 0 < (t : ℝ) - (s : ℝ) + 1 := by linarith
      positivity
    obtain ⟨N, c, hc_dom, hc_approx⟩ :=
      exists_cosine_mode_approx hτ hR₀ hh_cont hh_supp hh_mean hδ_pos
    -- For each mode `k : Fin N`, obtain uniform bounds on `c k` and `L_u (c k)`.
    have hc_bounds : ∀ k : Fin N, ∃ Mc MLc : ℝ, 0 ≤ Mc ∧ 0 ≤ MLc ∧
        (∀ y, |c k y| ≤ Mc) ∧
        (∀ u y, |multivariateDiffusionGenerator (b u) (A u) (c k) y| ≤ MLc) := fun k ↦ by
      have hck_cont : Continuous (c k) :=
        (mem_compactSupportC2Domain_iff.mp (hc_dom k)).1.continuous
      obtain ⟨Mc', hMc'⟩ :=
        (mem_compactSupportC2Domain_iff.mp (hc_dom k)).2.exists_bound_of_continuous hck_cont
      obtain ⟨_, MLc', hMLc'⟩ := contDiff_and_bounded_multivariateDiffusionGenerator
        hb_cont hA_cont hCb hCA hb_bdd hA_bdd (hc_dom k)
      exact ⟨max 0 Mc', max 0 MLc', le_max_left _ _, le_max_left _ _,
        fun y ↦ ((Real.norm_eq_abs _).symm.trans_le (hMc' y)).trans (le_max_right _ _),
        fun u y ↦ (hMLc' (u, y)).trans (le_max_right _ _)⟩
    choose Mc MLc hMc_nn hMLc_nn hMc hMLc using hc_bounds
    -- Bound the sum of mode-error constants.
    let K_modes : ℝ := ∑ k : Fin N,
      2 * τ ^ 2 / (((k : ℕ) + 1 : ℝ) * Real.pi) ^ 2 *
        (CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))))
    have hK_modes_nn : 0 ≤ K_modes := Finset.sum_nonneg fun k _ ↦ by
      have h1 : 0 ≤ 2 * τ ^ 2 / (((k : ℕ) + 1 : ℝ) * Real.pi) ^ 2 := by positivity
      have h2 : 0 ≤ CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))) :=
        mul_nonneg hCG_nn (add_nonneg (by linarith [hMc_nn k])
          (mul_nonneg (hMLc_nn k) (sub_nonneg.mpr hstR)))
      exact mul_nonneg h1 h2
    -- Choose `N₀` so that for `n ≥ N₀`, `a n > 0` and `K_modes / (a n)^2 < ε / 2`.
    let B : ℝ := max 1 (Real.sqrt (2 * (K_modes + 1) / ε))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp ha_top) B)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have han_ge : B ≤ a n := hN₀ n hn
    have han_pos : 0 < a n := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) han_ge
    have hY_ae : AEMeasurable (continuousPathOf (Y n)) (P n) :=
      aemeasurable_continuousPathOf (fun r ↦ (hY_adp n r).mono ((ℱ n).le r) le_rfl) (hY_cont n)
    rw [Real.dist_eq, sub_zero,
      integral_map hY_ae hΦ_cont.aestronglyMeasurable]
    -- Rewrite the path integral on `Ω n` using `hY_cont n` and `hmart_cos n 0 f hf`.
    let Hn : Ω n → ℝ := fun om ↦ G (fun j ↦ Y n (ts j) om)
    have hHn_meas : StronglyMeasurable[ℱ n s] Hn := by
      have hpi : Measurable[ℱ n s] (fun om j ↦ Y n (ts j) om) :=
        (@measurable_pi_iff _ _ _ (ℱ n s) _ _).mpr fun j ↦
          (hY_adp n (ts j)).mono ((ℱ n).mono (hts j)) le_rfl
      exact (hG_cont.measurable.comp hpi).stronglyMeasurable
    have hHn_bdd : ∀ om, |Hn om| ≤ CG := fun om ↦ hCG _
    have h0_mart := integral_mul_martingale_sub_eq_zero (hmart_cos n 0 f hf) hst hHn_meas hHn_bdd
    let Xn : ℝ≥0 → Ω n → ℝ × (Fin d → ℝ) := fun r om ↦ (θ n r om, Y n r om)
    have hXn_adp (r : ℝ≥0) : Measurable (Xn r) :=
      ((hθ_adp n r).mono ((ℱ n).le r) le_rfl).prodMk ((hY_adp n r).mono ((ℱ n).le r) le_rfl)
    have hXn_cont : ∀ᵐ om ∂(P n), Continuous (fun r ↦ Xn r om) := by
      filter_upwards [hθ_cont n, hY_cont n] with om h1 h2
      exact h1.prodMk h2
    have hXn_ae : AEMeasurable (continuousPathOf Xn) (P n) :=
      aemeasurable_continuousPathOf hXn_adp hXn_cont
    have h_int_pair : ∀ {F : ℝ × (Fin d → ℝ) → ℝ}, Continuous F →
        ∀ {MF : ℝ}, 0 ≤ MF → (∀ p, |F p| ≤ MF) →
        Integrable (fun om ↦ Hn om * ∫ r in (s : ℝ)..(t : ℝ), F (Xn r.toNNReal om)) (P n) := by
      intro F hF_cont MF hMF_nn hMF
      have hF_path : Continuous (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦
          ∫ r in (s : ℝ)..(t : ℝ), F (γ r.toNNReal)) :=
        continuous_intervalIntegral_path hF_cont hMF s t
      have h_ae_eq : (fun om ↦ Hn om * ∫ r in (s : ℝ)..(t : ℝ), F (Xn r.toNNReal om)) =ᵐ[P n]
          fun om ↦ Hn om * ∫ r in (s : ℝ)..(t : ℝ), F (continuousPathOf Xn om r.toNNReal) := by
        filter_upwards [hXn_cont] with om hom
        congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [continuousPathOf_apply_of_continuous hom]
      have h_aem : AEStronglyMeasurable
          (fun om ↦ Hn om * ∫ r in (s : ℝ)..(t : ℝ), F (Xn r.toNNReal om)) (P n) := by
        refine AEStronglyMeasurable.congr ?_ h_ae_eq.symm
        exact ((hHn_meas.mono ((ℱ n).le s)).aestronglyMeasurable).mul
          ((hF_path.measurable.comp_aemeasurable hXn_ae).aestronglyMeasurable)
      refine Integrable.of_bound h_aem (CG * (MF * ((t : ℝ) - (s : ℝ)))) (ae_of_all _ fun om ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
        (f := fun r ↦ F (Xn r.toNNReal om)) (C := MF) fun r _ ↦
          (Real.norm_eq_abs _).trans_le (hMF _)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hstR)] at hi
      exact mul_le_mul (hHn_bdd om) hi (abs_nonneg _) hCG_nn
    have h_int_eval : ∀ {F : ℝ × (Fin d → ℝ) → ℝ}, Continuous F →
        ∀ {MF : ℝ}, 0 ≤ MF → (∀ p, |F p| ≤ MF) → ∀ r : ℝ≥0,
        Integrable (fun om ↦ Hn om * F (Xn r om)) (P n) := by
      intro F hF_cont MF hMF_nn hMF r
      have h_aem : AEStronglyMeasurable (fun om ↦ Hn om * F (Xn r om)) (P n) :=
        ((hHn_meas.mono ((ℱ n).le s)).aestronglyMeasurable).mul
          ((hF_cont.measurable.comp (hXn_adp r)).aestronglyMeasurable)
      refine Integrable.of_bound h_aem (CG * MF) (ae_of_all _ fun om ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hHn_bdd om) (hMF _) (abs_nonneg _) hCG_nn
    have hMLf_nn : 0 ≤ MLf := (abs_nonneg _).trans (hMLf (0, 0))
    have hphi_eq : ∫ om, Φ_fun (continuousPathOf (Y n) om) ∂P n =
        ∫ om, Hn om * (∫ r in (s : ℝ)..(t : ℝ), h_res (θ n r.toNNReal om) (Y n r.toNNReal om))
          ∂P n := by
      have hae1 : (fun om ↦ Φ_fun (continuousPathOf (Y n) om)) =ᵐ[P n]
          fun om ↦ Hn om * (f (Y n t om) - f (Y n s om) -
            ∫ r in (s : ℝ)..(t : ℝ),
              multivariateDiffusionGenerator b_bar A_bar f (Y n r.toNNReal om)) := by
        filter_upwards [hY_cont n] with om hom
        simp only [Φ_fun, Hn, hMbar_diff, continuousPathOf_apply_of_continuous hom]
      have h0_ae : (fun om ↦ Hn om *
          ((Real.cos ((0 : ℝ) * Real.pi * θ n t om / τ) * f (Y n t om) -
            Real.cos ((0 : ℝ) * Real.pi * θ n 0 om / τ) * f (Y n 0 om) -
            ∫ r in (0 : ℝ)..(t : ℝ),
              (Real.cos ((0 : ℝ) * Real.pi * θ n r.toNNReal om / τ) *
                (-(1 / 2 : ℝ) * (a n) ^ 2 * ((0 : ℝ) * Real.pi / τ) ^ 2 * f (Y n r.toNNReal om) +
                  multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
                    f (Y n r.toNNReal om)))) -
           (Real.cos ((0 : ℝ) * Real.pi * θ n s om / τ) * f (Y n s om) -
            Real.cos ((0 : ℝ) * Real.pi * θ n 0 om / τ) * f (Y n 0 om) -
            ∫ r in (0 : ℝ)..(s : ℝ),
              (Real.cos ((0 : ℝ) * Real.pi * θ n r.toNNReal om / τ) *
                (-(1 / 2 : ℝ) * (a n) ^ 2 * ((0 : ℝ) * Real.pi / τ) ^ 2 * f (Y n r.toNNReal om) +
                  multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
                    f (Y n r.toNNReal om)))))) =ᵐ[P n]
          fun om ↦ Hn om * (f (Y n t om) - f (Y n s om) -
            ∫ r in (s : ℝ)..(t : ℝ),
              multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
                f (Y n r.toNNReal om)) := by
        filter_upwards [hXn_cont] with om hom
        simp only [zero_mul, zero_div, Real.cos_zero, one_mul, zero_pow (by norm_num : 2 ≠ 0),
          mul_zero, zero_add]
        have hcomp_cont : Continuous (fun r : ℝ ↦
            multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
              f (Y n r.toNNReal om)) :=
          hLf_cont.comp (hom.comp continuous_real_toNNReal)
        have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcomp_cont.intervalIntegrable 0 (s : ℝ))
          (hcomp_cont.intervalIntegrable (s : ℝ) (t : ℝ))
        congr 1; linarith
      have hint_ft : Integrable (fun om ↦ Hn om * f (Y n t om)) (P n) :=
        h_int_eval (hf_cont.comp continuous_snd) hMf_nn (fun p ↦ hMf p.2) t
      have hint_fs : Integrable (fun om ↦ Hn om * f (Y n s om)) (P n) :=
        h_int_eval (hf_cont.comp continuous_snd) hMf_nn (fun p ↦ hMf p.2) s
      have hint_Lbar : Integrable (fun om ↦ Hn om *
          ∫ r in (s : ℝ)..(t : ℝ),
            multivariateDiffusionGenerator b_bar A_bar f (Y n r.toNNReal om)) (P n) :=
        h_int_pair (hLbar_cont.comp continuous_snd) hMLbar_nn (fun p ↦ hMLbar p.2)
      have hint_Lf : Integrable (fun om ↦ Hn om *
          ∫ r in (s : ℝ)..(t : ℝ),
            multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
              f (Y n r.toNNReal om)) (P n) :=
        h_int_pair hLf_cont hMLf_nn hMLf
      have hint_1 : Integrable (fun om ↦ Hn om * (f (Y n t om) - f (Y n s om) -
          ∫ r in (s : ℝ)..(t : ℝ),
            multivariateDiffusionGenerator b_bar A_bar f (Y n r.toNNReal om))) (P n) := by
        have heq : (fun om ↦ Hn om * (f (Y n t om) - f (Y n s om) -
            ∫ r in (s : ℝ)..(t : ℝ),
              multivariateDiffusionGenerator b_bar A_bar f (Y n r.toNNReal om))) =
            fun om ↦ (Hn om * f (Y n t om) - Hn om * f (Y n s om)) -
              Hn om * ∫ r in (s : ℝ)..(t : ℝ),
                multivariateDiffusionGenerator b_bar A_bar f (Y n r.toNNReal om) :=
          funext fun om ↦ by ring
        rw [heq]; exact (hint_ft.sub hint_fs).sub hint_Lbar
      have hint_2 : Integrable (fun om ↦ Hn om * (f (Y n t om) - f (Y n s om) -
          ∫ r in (s : ℝ)..(t : ℝ),
            multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
              f (Y n r.toNNReal om))) (P n) := by
        have heq : (fun om ↦ Hn om * (f (Y n t om) - f (Y n s om) -
            ∫ r in (s : ℝ)..(t : ℝ),
              multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
                f (Y n r.toNNReal om))) =
            fun om ↦ (Hn om * f (Y n t om) - Hn om * f (Y n s om)) -
              Hn om * ∫ r in (s : ℝ)..(t : ℝ),
                multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
                  f (Y n r.toNNReal om) :=
          funext fun om ↦ by ring
        rw [heq]; exact (hint_ft.sub hint_fs).sub hint_Lf
      have h0_zero : ∫ om, Hn om * (f (Y n t om) - f (Y n s om) -
          ∫ r in (s : ℝ)..(t : ℝ),
            multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
              f (Y n r.toNNReal om)) ∂P n = 0 := by
        rw [← integral_congr_ae h0_ae]
        simpa only [Nat.cast_zero] using h0_mart
      rw [integral_congr_ae hae1, ← sub_zero (∫ om, _ ∂P n), ← h0_zero,
        ← integral_sub hint_1 hint_2]
      refine integral_congr_ae ?_
      filter_upwards [hXn_cont] with om hom
      have h1 : IntervalIntegrable (fun r : ℝ ↦
          multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
            f (Y n r.toNNReal om)) volume (s : ℝ) (t : ℝ) :=
        (hLf_cont.comp (hom.comp continuous_real_toNNReal)).intervalIntegrable (s : ℝ) (t : ℝ)
      have h2 : IntervalIntegrable (fun r : ℝ ↦
          multivariateDiffusionGenerator b_bar A_bar f (Y n r.toNNReal om))
          volume (s : ℝ) (t : ℝ) :=
        ((hLbar_cont.comp continuous_snd).comp
          (hom.comp continuous_real_toNNReal)).intervalIntegrable (s : ℝ) (t : ℝ)
      have hsub := intervalIntegral.integral_sub h1 h2
      dsimp only [h_res]
      rw [hsub]; ring
    -- Split `h_res` into approximation remainder plus positive-frequency cosine modes.
    let F_mode : Fin N → ℝ × (Fin d → ℝ) → ℝ := fun k p ↦
      Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * p.1 / τ) * c k p.2
    have hFm_cont (k : Fin N) : Continuous (F_mode k) :=
      (Real.continuous_cos.comp
        (((continuous_const.mul continuous_fst).div_const τ))).mul
        ((mem_compactSupportC2Domain_iff.mp (hc_dom k)).1.continuous.comp continuous_snd)
    have hFm_bdd (k : Fin N) (p : ℝ × (Fin d → ℝ)) : |F_mode k p| ≤ Mc k := by
      dsimp only [F_mode]
      rw [abs_mul]
      calc |Real.cos _| * |c k p.2| ≤ 1 * Mc k :=
            mul_le_mul (Real.abs_cos_le_one _) (hMc k p.2) (abs_nonneg _) zero_le_one
        _ = Mc k := one_mul _
    let F_rem : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ h_res p.1 p.2 - ∑ k : Fin N, F_mode k p
    have hFr_cont : Continuous F_rem :=
      (hLf_cont.sub (hLbar_cont.comp continuous_snd)).sub
        (continuous_sum' _ fun k _ ↦ hFm_cont k)
    have hFr_bdd : ∀ p, |F_rem p| ≤ MLf + MLbar + ∑ k : Fin N, Mc k := fun p ↦ by
      have h1 : |h_res p.1 p.2| ≤ MLf + MLbar :=
        (abs_sub _ _).trans (add_le_add (hMLf p) (hMLbar p.2))
      have h2 : |∑ k : Fin N, F_mode k p| ≤ ∑ k : Fin N, Mc k :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hFm_bdd k p)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hFr_int : Integrable (fun om ↦ Hn om *
        ∫ r in (s : ℝ)..(t : ℝ), F_rem (Xn r.toNNReal om)) (P n) :=
      h_int_pair hFr_cont (add_nonneg (add_nonneg hMLf_nn hMLbar_nn)
        (Finset.sum_nonneg fun k _ ↦ hMc_nn k)) hFr_bdd
    have hFm_int (k : Fin N) : Integrable (fun om ↦ Hn om *
        ∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) (P n) :=
      h_int_pair (hFm_cont k) (hMc_nn k) (hFm_bdd k)
    have h_int_sum : ∀ S : Finset (Fin N),
        Integrable (fun om ↦ ∑ k ∈ S, Hn om *
          (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om))) (P n) ∧
        (∫ om, (∑ k ∈ S, Hn om *
            (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om))) ∂P n) =
          ∑ k ∈ S, ∫ om, Hn om *
            (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · simp
      · intro k S hk ⟨hiS, heqS⟩
        have hfun : (fun om ↦ ∑ j ∈ insert k S, Hn om *
              (∫ r in (s : ℝ)..(t : ℝ), F_mode j (Xn r.toNNReal om))) =
            fun om ↦ (Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om))) +
              (∑ j ∈ S, Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_mode j (Xn r.toNNReal om))) :=
          funext fun om ↦ Finset.sum_insert hk
        rw [hfun, Finset.sum_insert hk]
        exact ⟨(hFm_int k).add hiS, by rw [integral_add (hFm_int k) hiS, heqS]⟩
    have hsplit : ∫ om, Φ_fun (continuousPathOf (Y n) om) ∂P n =
        (∫ om, Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_rem (Xn r.toNNReal om)) ∂P n) +
          ∑ k : Fin N, ∫ om, Hn om *
            (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n := by
      rw [hphi_eq, ← (h_int_sum Finset.univ).2, ← integral_add hFr_int (h_int_sum Finset.univ).1]
      refine integral_congr_ae ?_
      filter_upwards [hXn_cont] with om hom
      have hFr_ii : IntervalIntegrable (fun r : ℝ ↦ F_rem (Xn r.toNNReal om))
          volume (s : ℝ) (t : ℝ) :=
        (hFr_cont.comp (hom.comp continuous_real_toNNReal)).intervalIntegrable (s : ℝ) (t : ℝ)
      have hFm_ii (k : Fin N) : IntervalIntegrable (fun r : ℝ ↦ F_mode k (Xn r.toNNReal om))
          volume (s : ℝ) (t : ℝ) :=
        ((hFm_cont k).comp (hom.comp continuous_real_toNNReal)).intervalIntegrable (s : ℝ) (t : ℝ)
      have hsum_ii : IntervalIntegrable (fun r : ℝ ↦ ∑ k : Fin N, F_mode k (Xn r.toNNReal om))
          volume (s : ℝ) (t : ℝ) :=
        ((continuous_sum' _ fun k _ ↦ hFm_cont k).comp
          (hom.comp continuous_real_toNNReal)).intervalIntegrable (s : ℝ) (t : ℝ)
      have hadd := intervalIntegral.integral_add hFr_ii hsum_ii
      have hsum_eq := intervalIntegral.integral_finsetSum (a := (s : ℝ)) (b := (t : ℝ))
        (μ := volume) fun k (_ : k ∈ Finset.univ) ↦ hFm_ii k
      have hpoint : (fun r : ℝ ↦ F_rem (Xn r.toNNReal om) +
          ∑ k : Fin N, F_mode k (Xn r.toNNReal om)) =
          fun r : ℝ ↦ h_res (θ n r.toNNReal om) (Y n r.toNNReal om) :=
        funext fun r ↦ by dsimp only [F_rem, Xn]; ring
      rw [← hpoint, hadd, hsum_eq, mul_add, Finset.mul_sum]
    -- Bound the remainder integral by `ε / 2`.
    have hrem_bound :
        |∫ om, Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_rem (Xn r.toNNReal om)) ∂P n| < ε / 2 := by
      have hae_le : ∀ᵐ om ∂(P n),
          ‖Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_rem (Xn r.toNNReal om))‖ ≤
            CG * (δ * ((t : ℝ) - (s : ℝ))) := by
        filter_upwards [hθ_mem n] with om hom
        rw [Real.norm_eq_abs, abs_mul]
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
          (f := fun r ↦ F_rem (Xn r.toNNReal om)) (C := δ) fun r _ ↦ by
            rw [Real.norm_eq_abs]
            exact hc_approx (θ n r.toNNReal om) (hom r.toNNReal) (Y n r.toNNReal om)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hstR)] at hi
        exact mul_le_mul (hHn_bdd om) hi (abs_nonneg _) hCG_nn
      have hnorm_int : ‖∫ om, Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_rem (Xn r.toNNReal om)) ∂P n‖ ≤
          CG * (δ * ((t : ℝ) - (s : ℝ))) := by
        calc ‖∫ om, Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_rem (Xn r.toNNReal om)) ∂P n‖
            ≤ ∫ om, ‖Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_rem (Xn r.toNNReal om))‖ ∂P n :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _, CG * (δ * ((t : ℝ) - (s : ℝ))) ∂P n :=
              integral_mono_ae hFr_int.norm (integrable_const _) hae_le
          _ = CG * (δ * ((t : ℝ) - (s : ℝ))) := by simp
      rw [Real.norm_eq_abs] at hnorm_int
      have hCG_lt : CG < CG + 1 := by linarith
      have hts_lt : (t : ℝ) - (s : ℝ) < (t : ℝ) - (s : ℝ) + 1 := by linarith
      have hprod_lt : CG * ((t : ℝ) - (s : ℝ)) < (CG + 1) * ((t : ℝ) - (s : ℝ) + 1) := by
        nlinarith [sub_nonneg.mpr hstR]
      have hstrict : CG * (δ * ((t : ℝ) - (s : ℝ))) < ε / 2 := by
        have hpos1 : 0 < CG + 1 := by linarith
        have hpos2 : 0 < (t : ℝ) - (s : ℝ) + 1 := by linarith
        have heq : (CG + 1) * (δ * ((t : ℝ) - (s : ℝ) + 1)) = ε / 2 := by
          dsimp only [δ]; field_simp [hpos1.ne', hpos2.ne']
        nlinarith
      exact hnorm_int.trans_lt hstrict
    -- Bound each positive cosine mode `k : Fin N` using `hmart_cos n (k.1 + 1) (c k)`.
    have hmode_bound (k : Fin N) :
        |∫ om, Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n| ≤
          (2 * τ ^ 2 / (((k : ℕ) + 1 : ℝ) * Real.pi) ^ 2 *
            (CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))))) / (a n) ^ 2 := by
      let lam : ℝ := (1 / 2 : ℝ) * (a n) ^ 2 * (((k : ℕ) + 1 : ℝ) * Real.pi / τ) ^ 2
      have hlam_pos : 0 < lam := by positivity
      let FL : ℝ × (Fin d → ℝ) → ℝ := fun p ↦
        Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi * p.1 / τ) *
          multivariateDiffusionGenerator (b p.1) (A p.1) (c k) p.2
      obtain ⟨hLck_cont, _, _⟩ := contDiff_and_bounded_multivariateDiffusionGenerator
        hb_cont hA_cont hCb hCA hb_bdd hA_bdd (hc_dom k)
      have hFL_cont : Continuous FL :=
        (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const τ)).mul hLck_cont
      have hFL_bdd (p : ℝ × (Fin d → ℝ)) : |FL p| ≤ MLc k := by
        dsimp only [FL]
        rw [abs_mul]
        calc |Real.cos _| * |multivariateDiffusionGenerator (b p.1) (A p.1) (c k) p.2|
            ≤ 1 * MLc k := mul_le_mul (Real.abs_cos_le_one _) (hMLc k p.1 p.2) (abs_nonneg _)
              zero_le_one
          _ = MLc k := one_mul _
      have hk_mart := integral_mul_martingale_sub_eq_zero
        (hmart_cos n (k.1 + 1) (c k) (hc_dom k)) hst hHn_meas hHn_bdd
      have hk_ae : (fun om ↦ Hn om *
          ((Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * θ n t om / τ) * c k (Y n t om) -
            Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * θ n 0 om / τ) * c k (Y n 0 om) -
            ∫ r in (0 : ℝ)..(t : ℝ),
              (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * θ n r.toNNReal om / τ) *
                (-(1 / 2 : ℝ) * (a n) ^ 2 * (((k.1 + 1 : ℕ) : ℝ) * Real.pi / τ) ^ 2 *
                    c k (Y n r.toNNReal om) +
                  multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
                    (c k) (Y n r.toNNReal om)))) -
           (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * θ n s om / τ) * c k (Y n s om) -
            Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * θ n 0 om / τ) * c k (Y n 0 om) -
            ∫ r in (0 : ℝ)..(s : ℝ),
              (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * θ n r.toNNReal om / τ) *
                (-(1 / 2 : ℝ) * (a n) ^ 2 * (((k.1 + 1 : ℕ) : ℝ) * Real.pi / τ) ^ 2 *
                    c k (Y n r.toNNReal om) +
                  multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
                    (c k) (Y n r.toNNReal om)))))) =ᵐ[P n]
          fun om ↦ lam * (Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om))) +
            (Hn om * F_mode k (Xn t om) - Hn om * F_mode k (Xn s om) -
              Hn om * (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))) := by
        filter_upwards [hXn_cont] with om hom
        have hF_mode_ii (u v : ℝ) : IntervalIntegrable (fun r : ℝ ↦ F_mode k (Xn r.toNNReal om))
            volume u v :=
          ((hFm_cont k).comp (hom.comp continuous_real_toNNReal)).intervalIntegrable u v
        have hFL_ii (u v : ℝ) : IntervalIntegrable (fun r : ℝ ↦ FL (Xn r.toNNReal om))
            volume u v :=
          (hFL_cont.comp (hom.comp continuous_real_toNNReal)).intervalIntegrable u v
        have hcomb_eq (r : ℝ) :
            Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * θ n r.toNNReal om / τ) *
              (-(1 / 2 : ℝ) * (a n) ^ 2 * (((k.1 + 1 : ℕ) : ℝ) * Real.pi / τ) ^ 2 *
                  c k (Y n r.toNNReal om) +
                multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
                  (c k) (Y n r.toNNReal om)) =
              (-lam) * F_mode k (Xn r.toNNReal om) + FL (Xn r.toNNReal om) := by
          simp only [Nat.cast_add, Nat.cast_one, lam, F_mode, FL, Xn]; ring
        simp_rw [hcomb_eq]
        have htot_ii (u v : ℝ) : IntervalIntegrable (fun r : ℝ ↦
            (-lam) * F_mode k (Xn r.toNNReal om) + FL (Xn r.toNNReal om)) volume u v :=
          ((hF_mode_ii u v).const_mul (-lam)).add (hFL_ii u v)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (htot_ii 0 (s : ℝ)) (htot_ii (s : ℝ) (t : ℝ))
        have hsplit_st : ∫ r in (s : ℝ)..(t : ℝ),
            ((-lam) * F_mode k (Xn r.toNNReal om) + FL (Xn r.toNNReal om)) =
            (-lam) * (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) +
              ∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om) := by
          rw [intervalIntegral.integral_add ((hF_mode_ii _ _).const_mul (-lam)) (hFL_ii _ _),
            intervalIntegral.integral_const_mul]
        have hcast : ((k.1 + 1 : ℕ) : ℝ) = ((k : ℕ) + 1 : ℝ) := by push_cast; rfl
        rw [← hadj, hsplit_st]
        simp only [hcast, F_mode, Xn]
        ring
      have hterm_t : Integrable (fun om ↦ Hn om * F_mode k (Xn t om)) (P n) :=
        h_int_eval (hFm_cont k) (hMc_nn k) (hFm_bdd k) t
      have hterm_s : Integrable (fun om ↦ Hn om * F_mode k (Xn s om)) (P n) :=
        h_int_eval (hFm_cont k) (hMc_nn k) (hFm_bdd k) s
      have hterm_FL : Integrable (fun om ↦ Hn om *
          (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))) (P n) :=
        h_int_pair hFL_cont (hMLc_nn k) hFL_bdd
      have hrest_int : Integrable (fun om ↦ Hn om * F_mode k (Xn t om) -
          Hn om * F_mode k (Xn s om) -
          Hn om * (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))) (P n) :=
        (hterm_t.sub hterm_s).sub hterm_FL
      have hlam_eq : lam * (∫ om, Hn om *
            (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n) =
          -(∫ om, (Hn om * F_mode k (Xn t om) - Hn om * F_mode k (Xn s om) -
            Hn om * (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))) ∂P n) := by
        rw [integral_congr_ae hk_ae,
          integral_add ((hFm_int k).const_mul lam) hrest_int,
          integral_const_mul] at hk_mart
        linarith
      have hrest_bound :
          |∫ om, (Hn om * F_mode k (Xn t om) - Hn om * F_mode k (Xn s om) -
            Hn om * (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))) ∂P n| ≤
            CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))) := by
        have hpt : ∀ om, ‖Hn om * F_mode k (Xn t om) - Hn om * F_mode k (Xn s om) -
            Hn om * (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))‖ ≤
            CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))) := fun om ↦ by
          rw [Real.norm_eq_abs]
          have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ))
            (b := (t : ℝ)) (f := fun r ↦ FL (Xn r.toNNReal om)) (C := MLc k) fun r _ ↦
              (Real.norm_eq_abs _).trans_le (hFL_bdd _)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hstR)] at hi
          have h1 : |Hn om * F_mode k (Xn t om)| ≤ CG * Mc k := by
            rw [abs_mul]; exact mul_le_mul (hHn_bdd om) (hFm_bdd k _) (abs_nonneg _) hCG_nn
          have h2 : |Hn om * F_mode k (Xn s om)| ≤ CG * Mc k := by
            rw [abs_mul]; exact mul_le_mul (hHn_bdd om) (hFm_bdd k _) (abs_nonneg _) hCG_nn
          have h3 : |Hn om * (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))| ≤
              CG * (MLc k * ((t : ℝ) - (s : ℝ))) := by
            rw [abs_mul]; exact mul_le_mul (hHn_bdd om) hi (abs_nonneg _) hCG_nn
          have htri : |Hn om * F_mode k (Xn t om) - Hn om * F_mode k (Xn s om) -
              Hn om * (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))| ≤
              |Hn om * F_mode k (Xn t om)| + |Hn om * F_mode k (Xn s om)| +
                |Hn om * (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))| :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          linarith
        calc |∫ om, _ ∂P n| = ‖∫ om, _ ∂P n‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ om, ‖Hn om * F_mode k (Xn t om) - Hn om * F_mode k (Xn s om) -
                Hn om * (∫ r in (s : ℝ)..(t : ℝ), FL (Xn r.toNNReal om))‖ ∂P n :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _, CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))) ∂P n :=
              integral_mono_ae hrest_int.norm (integrable_const _) (ae_of_all _ hpt)
          _ = CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))) := by simp
      have habs_lam : lam * |∫ om, Hn om *
            (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n| ≤
          CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))) := by
        rw [← abs_of_pos hlam_pos, ← abs_mul, hlam_eq, abs_neg]
        exact hrest_bound
      have hdiv := (le_div_iff₀' hlam_pos).mpr habs_lam
      have hlam_inv : CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))) / lam =
          (2 * τ ^ 2 / (((k : ℕ) + 1 : ℝ) * Real.pi) ^ 2 *
            (CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))))) / (a n) ^ 2 := by
        dsimp only [lam]
        have hkpi : (((k : ℕ) + 1 : ℝ) * Real.pi) ≠ 0 := by positivity
        field_simp [hτ.ne', han_pos.ne', hkpi]
      rwa [hlam_inv] at hdiv
    -- Sum mode bounds and combine with the remainder bound.
    have hmodes_sum :
        |∑ k : Fin N, ∫ om, Hn om *
            (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n| < ε / 2 := by
      have hle1 : |∑ k : Fin N, ∫ om, Hn om *
            (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n| ≤
          K_modes / (a n) ^ 2 := by
        calc |∑ k : Fin N, _| ≤ ∑ k : Fin N, |∫ om, Hn om *
                (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin N, (2 * τ ^ 2 / (((k : ℕ) + 1 : ℝ) * Real.pi) ^ 2 *
                (CG * (2 * Mc k + MLc k * ((t : ℝ) - (s : ℝ))))) / (a n) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hmode_bound k
          _ = K_modes / (a n) ^ 2 := by rw [← Finset.sum_div]
      have hsq_ge : 2 * (K_modes + 1) / ε ≤ (a n) ^ 2 := by
        have hsqrt_le : Real.sqrt (2 * (K_modes + 1) / ε) ≤ a n :=
          (le_max_right _ _).trans han_ge
        have harg_nn : 0 ≤ 2 * (K_modes + 1) / ε := by positivity
        calc 2 * (K_modes + 1) / ε = (Real.sqrt (2 * (K_modes + 1) / ε)) ^ 2 :=
              (Real.sq_sqrt harg_nn).symm
          _ ≤ (a n) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * (K_modes + 1) / ε)]
      have hstrict : K_modes / (a n) ^ 2 < ε / 2 := by
        rw [div_lt_iff₀ (sq_pos_of_pos han_pos)]
        have h1 : 2 * (K_modes + 1) ≤ ε * (a n) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq_ge hε.le
          rwa [mul_div_cancel₀ _ hε.ne'] at this
        linarith
      exact hle1.trans_lt hstrict
    rw [hsplit]
    calc |(∫ om, Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_rem (Xn r.toNNReal om)) ∂P n) +
            ∑ k : Fin N, ∫ om, Hn om *
              (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n|
        ≤ |∫ om, Hn om * (∫ r in (s : ℝ)..(t : ℝ), F_rem (Xn r.toNNReal om)) ∂P n| +
            |∑ k : Fin N, ∫ om, Hn om *
              (∫ r in (s : ℝ)..(t : ℝ), F_mode k (Xn r.toNNReal om)) ∂P n| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hrem_bound hmodes_sum
      _ = ε := add_halves ε
  exact tendsto_nhds_unique hlim_Q hlim_zero

end WeakLimitAveraging

end PaperLib.ProbabilityTheory
