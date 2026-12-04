/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Data.Finset.Max
import PaperLib.Analysis.FormalizedPaper.XuRecurrence

/-!
# Maingé–He–Yang Subsequence-Controlled Contraction-Perturbation Recurrence

Non-monotone two-inequality scalar convergence lemma (Maingé 2008; He–Yang 2013) governing
Halpern, viscosity, and self-adaptive projection algorithms in Hilbert spaces when the Lyapunov
error sequence `θ n` does not decay monotonically:

`θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n` and `θ (n + 1) ≤ θ n - η n + ζ n`,

where `θ n ≥ 0`, `η n ≥ 0`, `δ n ∈ (0, 1]` with `∑ δ n = ∞`, `ζ n → 0`, and every strictly
increasing subsequence along which `η (φ k) → 0` satisfies `limsup (τ ∘ φ) ≤ 0` (guarded by
upper boundedness `IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ)`).

## Main declarations

- `PaperLib.Optimization.mainge_tendsto_zero_of_forall_pos`: eventual form with the threshold
  relative error condition `∀ ε > 0, ∀ᶠ k, τ (φ k) ≤ ε`.
- `PaperLib.Optimization.mainge_tendsto_zero_eventually`: eventual `limsup`-guarded form matching
  the standard Banach/Hilbert Halpern–viscosity reduction.
- `PaperLib.Optimization.mainge_tendsto_zero`: global `∀ n` form (`0 < δ n < 1`, `∑ δ n = ∞`,
  `ζ n → 0`, and `η (φ k) → 0 → IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0`).
-/

public section

open Filter Finset Topology

namespace PaperLib.Optimization

section MaingeConvergence

private lemma exists_last_ascend_bound {θ : ℕ → ℝ} {n₀ : ℕ} (hn₀ : θ n₀ < θ (n₀ + 1)) :
    ∀ n ≥ n₀, ∃ m, n₀ ≤ m ∧ m ≤ n ∧ θ m < θ (m + 1) ∧ θ n ≤ θ (m + 1) := by
  classical
  intro n hn
  let s : Finset ℕ := (Finset.Icc n₀ n).filter (fun k ↦ θ k < θ (k + 1))
  have hmem₀ : n₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, hn₀⟩
  let m : ℕ := s.max' ⟨n₀, hmem₀⟩
  have hm_mem : m ∈ s := Finset.max'_mem s ⟨n₀, hmem₀⟩
  have hm_icc := (Finset.mem_filter.mp hm_mem).1
  have hm_lt : θ m < θ (m + 1) := (Finset.mem_filter.mp hm_mem).2
  have hm_ge : n₀ ≤ m := (Finset.mem_Icc.mp hm_icc).1
  have hm_le : m ≤ n := (Finset.mem_Icc.mp hm_icc).2
  refine ⟨m, hm_ge, hm_le, hm_lt, ?_⟩
  rcases eq_or_lt_of_le hm_le with heq | hmlt
  · rw [← heq]
    exact hm_lt.le
  · have hdown : ∀ d, m + 1 + d ≤ n → θ (m + 1 + d) ≤ θ (m + 1) := by
      intro d hd
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have hk_not : m + 1 + d ∉ s := fun hk_mem ↦
          Nat.not_lt_of_ge (Finset.le_max' s (m + 1 + d) hk_mem) (by omega)
        have hk_icc : m + 1 + d ∈ Finset.Icc n₀ n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hle_step : θ (m + 1 + d + 1) ≤ θ (m + 1 + d) := by
          by_contra! hgt
          exact hk_not (Finset.mem_filter.mpr ⟨hk_icc, hgt⟩)
        exact hle_step.trans (ih (by omega))
    have hres := hdown (n - (m + 1)) (by omega)
    simpa only [Nat.add_sub_of_le hmlt] using hres

/-- Eventual threshold form of Maingé's non-monotone contraction-perturbation lemma: if eventually
`0 ≤ θ n`, `0 ≤ η n`, `0 < δ n ≤ 1`, `θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n`, and
`θ (n + 1) ≤ θ n - η n + ζ n`, with `∑ δ n = ∞`, `ζ n → 0`, and every strictly increasing
subsequence satisfying `η (φ k) → 0` having `τ (φ k)` eventually below every `ε > 0`, then
`θ n → 0`. -/
theorem mainge_tendsto_zero_of_forall_pos {θ η δ τ ζ : ℕ → ℝ}
    (hθ : ∀ᶠ n in atTop, 0 ≤ θ n) (hη : ∀ᶠ n in atTop, 0 ≤ η n)
    (hδ₀ : ∀ᶠ n in atTop, 0 < δ n) (hδ₁ : ∀ᶠ n in atTop, δ n ≤ 1)
    (hrec₁ : ∀ᶠ n in atTop, θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n)
    (hrec₂ : ∀ᶠ n in atTop, θ (n + 1) ≤ θ n - η n + ζ n)
    (hδ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, δ n) atTop atTop)
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ k in atTop, τ (φ k) ≤ ε) :
    Tendsto θ atTop (𝓝 0) := by
  by_cases hmono : ∃ N, ∀ n ≥ N, θ (n + 1) ≤ θ n
  · obtain ⟨N, hN⟩ := hmono
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hθ.and (hη.and hrec₂))
    let M : ℕ := max N N₁
    have hanti : Antitone (fun k ↦ θ (k + M)) :=
      antitone_nat_of_succ_le fun k ↦ by
        rw [Nat.add_right_comm k 1 M]
        exact hN (k + M) (Nat.le_trans (le_max_left N N₁) (Nat.le_add_left M k))
    have hbdd : BddBelow (Set.range fun k ↦ θ (k + M)) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact (hN₁ (k + M) ((le_max_right N N₁).trans
        (Nat.le_add_left M k))).1⟩
    have hlim_shift : Tendsto (fun k ↦ θ (k + M)) atTop (𝓝 (⨅ k, θ (k + M))) :=
      tendsto_atTop_ciInf hanti hbdd
    have hlim : Tendsto θ atTop (𝓝 (⨅ k, θ (k + M))) :=
      (tendsto_add_atTop_iff_nat M).mp hlim_shift
    have hη_lim : Tendsto η atTop (𝓝 0) := by
      have hrhs : Tendsto (fun n ↦ θ n - θ (n + 1) + ζ n) atTop (𝓝 0) := by
        have hsub_lim : Tendsto (fun n ↦ θ n - θ (n + 1)) atTop (𝓝 0) := by
          simpa only [sub_self] using hlim.sub ((tendsto_add_atTop_iff_nat 1).mpr hlim)
        simpa only [add_zero] using hsub_lim.add hζ
      refine squeeze_zero' hη ?_ hrhs
      filter_upwards [hrec₂] with n hn
      linarith
    exact xu_tendsto_zero_of_eventually_mul hθ (hδ₀.mono fun _ h ↦ h.le) hδ₁ hrec₁ hδ_div
      (hsub id strictMono_id hη_lim)
  · push Not at hmono
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hθ.and (hη.and (hδ₀.and (hrec₁.and hrec₂))))
    have hasc_lt : ∀ ε > 0, ∀ᶠ m in atTop, θ m < θ (m + 1) → θ (m + 1) < ε := by
      intro ε hε
      by_contra hnot
      rw [not_eventually] at hnot
      have hfreq_bad : ∃ᶠ m in atTop, N₀ ≤ m ∧ θ m < θ (m + 1) ∧ ε ≤ θ (m + 1) := by
        rw [frequently_atTop] at hnot ⊢
        intro N
        obtain ⟨m, hm, hbad⟩ := hnot (max N N₀)
        rw [not_imp, not_lt] at hbad
        exact ⟨m, (le_max_left N N₀).trans hm, (le_max_right N N₀).trans hm, hbad.1, hbad.2⟩
      obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq_bad
      have hη_sub : Tendsto (η ∘ φ) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun k ↦ (hN₀ (φ k) (hφ_prop k).1).2.1) ?_
          (hζ.comp hφ_mono.tendsto_atTop)
        refine Eventually.of_forall fun k ↦ ?_
        have hlt := (hφ_prop k).2.1
        have hr₂ := (hN₀ (φ k) (hφ_prop k).1).2.2.2.2
        change η (φ k) ≤ ζ (φ k)
        linarith
      have hτ_ev : ∀ᶠ k in atTop, τ (φ k) ≤ ε / 3 :=
        hsub φ hφ_mono hη_sub (ε / 3) (by positivity)
      have hζ_ev : ∀ᶠ k in atTop, ζ (φ k) < ε / 3 :=
        (tendsto_order.mp (hζ.comp hφ_mono.tendsto_atTop)).2 (ε / 3) (by positivity)
      obtain ⟨k, hkτ, hkζ⟩ := (hτ_ev.and hζ_ev).exists
      have hlt := (hφ_prop k).2.1
      have hδ_pos := (hN₀ (φ k) (hφ_prop k).1).2.2.1
      have hr₁ := (hN₀ (φ k) (hφ_prop k).1).2.2.2.1
      have hr₂ := (hN₀ (φ k) (hφ_prop k).1).2.2.2.2
      have hη_nonneg := (hN₀ (φ k) (hφ_prop k).1).2.1
      have hθ_lt_τ : θ (φ k) < τ (φ k) := by
        have hmul : δ (φ k) * θ (φ k) < δ (φ k) * τ (φ k) := by nlinarith
        exact lt_of_mul_lt_mul_left hmul hδ_pos.le
      have hbad := (hφ_prop k).2.2
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hasc_lt ε hε)
    obtain ⟨n₀, hn₀_ge, hn₀_asc⟩ := hmono (max N₀ N₁)
    refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
    have hn_ge_n₀ : n₀ ≤ n := Nat.le_of_succ_le hn
    obtain ⟨m, hm_ge, _, hm_asc, hn_le⟩ := exists_last_ascend_bound hn₀_asc n hn_ge_n₀
    have hm_ge_N₁ : N₁ ≤ m := (le_max_right N₀ N₁).trans (hn₀_ge.trans hm_ge)
    have hn_ge_N₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans (hn₀_ge.trans hn_ge_n₀)
    have hθn_nonneg : 0 ≤ θ n := (hN₀ n hn_ge_N₀).1
    have hlt_ε : θ (m + 1) < ε := hN₁ m hm_ge_N₁ hm_asc
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hθn_nonneg]
    exact hn_le.trans_lt hlt_ε

/-- Eventual `limsup`-guarded form of Maingé's non-monotone contraction-perturbation lemma. -/
theorem mainge_tendsto_zero_eventually {θ η δ τ ζ : ℕ → ℝ}
    (hθ : ∀ᶠ n in atTop, 0 ≤ θ n) (hη : ∀ᶠ n in atTop, 0 ≤ η n)
    (hδ₀ : ∀ᶠ n in atTop, 0 < δ n) (hδ₁ : ∀ᶠ n in atTop, δ n ≤ 1)
    (hrec₁ : ∀ᶠ n in atTop, θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n)
    (hrec₂ : ∀ᶠ n in atTop, θ (n + 1) ≤ θ n - η n + ζ n)
    (hδ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, δ n) atTop atTop)
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 0) →
      IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0) :
    Tendsto θ atTop (𝓝 0) :=
  mainge_tendsto_zero_of_forall_pos hθ hη hδ₀ hδ₁ hrec₁ hrec₂ hδ_div hζ
    fun φ hφ hηφ ε hε ↦ by
      obtain ⟨hbdd, hls⟩ := hsub φ hφ hηφ
      exact (eventually_lt_of_limsup_lt (hls.trans_lt hε) hbdd).mono fun _ h ↦ h.le

/-- Global Maingé–He–Yang convergence theorem (`0 < δ n < 1`, `∑ δ n = ∞`, `ζ n → 0`, and
`η (φ k) → 0 → IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0`). -/
theorem mainge_tendsto_zero {θ η δ τ ζ : ℕ → ℝ}
    (hθ : ∀ n, 0 ≤ θ n) (hη : ∀ n, 0 ≤ η n)
    (hδ₀ : ∀ n, 0 < δ n) (hδ₁ : ∀ n, δ n < 1)
    (hrec₁ : ∀ n, θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n)
    (hrec₂ : ∀ n, θ (n + 1) ≤ θ n - η n + ζ n)
    (hδ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, δ n) atTop atTop)
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 0) →
      IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0) :
    Tendsto θ atTop (𝓝 0) :=
  mainge_tendsto_zero_eventually (Eventually.of_forall hθ) (Eventually.of_forall hη)
    (Eventually.of_forall hδ₀) (Eventually.of_forall fun n ↦ (hδ₁ n).le)
    (Eventually.of_forall hrec₁) (Eventually.of_forall hrec₂) hδ_div hζ hsub

end MaingeConvergence

section Witnesses

/-- Positive witness for `mainge_tendsto_zero`: `θ n = 1 / (n + 1)`, `η n = 0`, `δ n = 1 / (n + 2)`,
`τ n = 0`, and `ζ n = 0` satisfy all hypotheses and `θ n → 0`. -/
private theorem mainge_positive_witness :
    let θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let η : ℕ → ℝ := fun _ ↦ 0
    let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let τ : ℕ → ℝ := fun _ ↦ 0
    let ζ : ℕ → ℝ := fun _ ↦ 0
    (∀ n, 0 ≤ θ n) ∧ (∀ n, 0 ≤ η n) ∧ (∀ n, 0 < δ n) ∧ (∀ n, δ n < 1) ∧
      (∀ n, θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n) ∧
      (∀ n, θ (n + 1) ≤ θ n - η n + ζ n) ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, δ n) atTop atTop ∧
      Tendsto ζ atTop (𝓝 0) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 0) →
        IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0) ∧
      Tendsto θ atTop (𝓝 0) := by
  intro θ η δ τ ζ
  obtain ⟨-, hδ₀, hδ₁, hrec_xu, hδ_div, _, hθ_lim⟩ := xu_positive_witness
  have hθ_nonneg : ∀ n, 0 ≤ θ n := fun n ↦ by dsimp only [θ]; positivity
  have hrec₁ : ∀ n, θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n := fun n ↦ by
    have h := hrec_xu n
    dsimp only [θ, δ, τ] at h ⊢
    linarith
  have hrec₂ : ∀ n, θ (n + 1) ≤ θ n - η n + ζ n := fun n ↦ by
    dsimp only [θ, η, ζ]
    simp only [sub_zero, add_zero]
    gcongr
    linarith
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 0) →
      IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0 := fun φ _ _ ↦ by
    refine ⟨isBoundedUnder_of ⟨0, fun _ ↦ le_rfl⟩, ?_⟩
    change limsup (fun _ ↦ (0 : ℝ)) atTop ≤ 0
    rw [limsup_const]
  exact ⟨hθ_nonneg, fun _ ↦ le_rfl, hδ₀, hδ₁, hrec₁, hrec₂, hδ_div, tendsto_const_nhds, hsub,
    hθ_lim⟩

/-- Sharpness witness for `∑ δ n = ∞` in `mainge_tendsto_zero`: with `δ n = (1 / 2) ^ (n + 1)`
(summable), `θ n = ∏ i ∈ range n, (1 - δ i)`, `η n = 0`, `τ n = 0`, and `ζ n = 0`, all other
hypotheses hold yet `1 / 4 ≤ θ n` and `¬ Tendsto θ atTop (𝓝 0)`. -/
private theorem mainge_sharpness_divergent_sum :
    let δ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    let θ : ℕ → ℝ := fun n ↦ ∏ i ∈ Finset.range n, (1 - δ i)
    let η : ℕ → ℝ := fun _ ↦ 0
    let τ : ℕ → ℝ := fun _ ↦ 0
    let ζ : ℕ → ℝ := fun _ ↦ 0
    (∀ n, 0 ≤ θ n) ∧ (∀ n, 0 ≤ η n) ∧ (∀ n, 0 < δ n) ∧ (∀ n, δ n < 1) ∧
      (∀ n, θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n) ∧
      (∀ n, θ (n + 1) ≤ θ n - η n + ζ n) ∧
      Summable δ ∧ Tendsto ζ atTop (𝓝 0) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 0) →
        IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0) ∧
      (∀ n, (1 / 4 : ℝ) ≤ θ n) ∧ ¬ Tendsto θ atTop (𝓝 0) := by
  intro δ θ η τ ζ
  obtain ⟨hδ₀, hδ₁, hδ_sum, hrec_xu, _, hθ_ge, hnot_lim⟩ := xu_sharpness_divergent_sum
  have hθ_nonneg : ∀ n, 0 ≤ θ n := fun n ↦ by linarith [hθ_ge n]
  have hrec₁ : ∀ n, θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n := fun n ↦ by
    have h := hrec_xu n
    dsimp only [θ, δ, τ] at h ⊢
    linarith
  have hrec₂ : ∀ n, θ (n + 1) ≤ θ n - η n + ζ n := fun n ↦ by
    have h := hrec_xu n
    have h1 : 0 ≤ δ n * θ n := mul_nonneg (hδ₀ n).le (hθ_nonneg n)
    dsimp only [θ, δ, η, ζ] at h ⊢
    linarith
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 0) →
      IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0 := fun φ _ _ ↦ by
    refine ⟨isBoundedUnder_of ⟨0, fun _ ↦ le_rfl⟩, ?_⟩
    change limsup (fun _ ↦ (0 : ℝ)) atTop ≤ 0
    rw [limsup_const]
  exact ⟨hθ_nonneg, fun _ ↦ le_rfl, hδ₀, hδ₁, hrec₁, hrec₂, hδ_sum, tendsto_const_nhds, hsub,
    hθ_ge, hnot_lim⟩

/-- Sharpness witness for `ζ n → 0` in `mainge_tendsto_zero`: with `θ n = 1`, `η n = 1`,
`δ n = 1 / 2`, `τ n = 1`, and `ζ n = 1`, `η (φ k) = 1` never tends to `0` (so the subsequence
implication holds vacuously) and `∑ δ n = ∞`, yet `ζ n = 1 ↛ 0` and `θ n = 1 ↛ 0`. -/
private theorem mainge_sharpness_additive_tendsto_zero :
    let θ : ℕ → ℝ := fun _ ↦ 1
    let η : ℕ → ℝ := fun _ ↦ 1
    let δ : ℕ → ℝ := fun _ ↦ 1 / 2
    let τ : ℕ → ℝ := fun _ ↦ 1
    let ζ : ℕ → ℝ := fun _ ↦ 1
    (∀ n, 0 ≤ θ n) ∧ (∀ n, 0 ≤ η n) ∧ (∀ n, 0 < δ n) ∧ (∀ n, δ n < 1) ∧
      (∀ n, θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n) ∧
      (∀ n, θ (n + 1) ≤ θ n - η n + ζ n) ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, δ n) atTop atTop ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 0) →
        IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0) ∧
      ¬ Tendsto ζ atTop (𝓝 0) ∧ ¬ Tendsto θ atTop (𝓝 0) := by
  intro θ η δ τ ζ
  have hδ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, δ n) atTop atTop := by
    have heq : (fun N ↦ ∑ n ∈ Finset.range N, δ n) = fun N : ℕ ↦ (N : ℝ) * (1 / 2 : ℝ) := by
      ext N; simp [δ]
    rw [heq]
    exact Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
      tendsto_natCast_atTop_atTop
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 0) →
      IsBoundedUnder (· ≤ ·) atTop (τ ∘ φ) ∧ limsup (τ ∘ φ) atTop ≤ 0 := fun φ _ hlim ↦ by
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h1
  have hnot : ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := fun hlim ↦ by
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h1
  exact ⟨fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by dsimp only [θ, δ, τ]; norm_num, fun _ ↦ by dsimp only [θ, η, ζ]; norm_num,
    hδ_div, hsub, hnot, hnot⟩

/-- Sharpness witness for the subsequence `limsup` condition in `mainge_tendsto_zero`: with
`θ n = 1`, `η n = 0`, `δ n = 1 / 2`, `τ n = 1`, and `ζ n = 0`, all other hypotheses hold yet
`limsup (τ ∘ φ) = 1 > 0` and `θ n = 1 ↛ 0`. -/
private theorem mainge_sharpness_subseq_limsup :
    let θ : ℕ → ℝ := fun _ ↦ 1
    let η : ℕ → ℝ := fun _ ↦ 0
    let δ : ℕ → ℝ := fun _ ↦ 1 / 2
    let τ : ℕ → ℝ := fun _ ↦ 1
    let ζ : ℕ → ℝ := fun _ ↦ 0
    (∀ n, 0 ≤ θ n) ∧ (∀ n, 0 ≤ η n) ∧ (∀ n, 0 < δ n) ∧ (∀ n, δ n < 1) ∧
      (∀ n, θ (n + 1) ≤ (1 - δ n) * θ n + δ n * τ n) ∧
      (∀ n, θ (n + 1) ≤ θ n - η n + ζ n) ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, δ n) atTop atTop ∧
      Tendsto ζ atTop (𝓝 0) ∧ ¬ Tendsto θ atTop (𝓝 0) := by
  intro θ η δ τ ζ
  obtain ⟨-, hδ₀, hδ₁, _, hδ_div, _, hnot_lim⟩ := xu_sharpness_quotient_tendsto_zero
  exact ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, hδ₀, hδ₁,
    fun _ ↦ by norm_num [θ, δ, τ], fun _ ↦ by norm_num [θ, η, ζ],
    hδ_div, tendsto_const_nhds, hnot_lim⟩

end Witnesses

end PaperLib.Optimization
