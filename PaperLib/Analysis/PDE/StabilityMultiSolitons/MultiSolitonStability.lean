/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StabilityMultiSolitons.BarrierBootstrap
public import PaperLib.Analysis.PDE.StabilityMultiSolitons.LocalizedDecoupling
public import PaperLib.Analysis.PDE.StabilityMultiSolitons.Modulation
public import PaperLib.Analysis.PDE.StabilityMultiSolitons.OrbitalStability

/-!
# Martel–Merle–Tsai Quantitative Multi-Soliton Orbital Stability

Around a modulated multi-soliton trajectory `u(t) = Φ_prof(p(t)) + ε(t)` (`p(t) ∈ Ω`, `t ≥ 0`) in a
real inner product space `H`, orbital stability follows from combining four quantitative mechanisms
under standard Lean axioms:

1. **Localized multi-soliton linearized coercivity**
   (`PaperLib.ContinuousLinearMap.lowerFormBoundOn_iInf_ker_of_isOperatorPartition` /
   `PaperLib.ContinuousLinearMap.inner_apply_self_ge_of_isOperatorPartition`): at each `t ≥ 0`, an
   isometric operator partition `Φ(t)` and localized single-soliton lower form bounds `c > 0` on
   `ker (Λ(t, i))` with right inverses `R(t, i)` yield a global net coercivity gap
   `c_net = c / 2 - δ_loc - δ_tail > 0` on the joint orthogonality subspace
   `⨅ i, ker (Λ(t, i))`.
2. **Tubular Taylor expansion and Euler–Lagrange overlap control**: inside the `r₀`-tube
   `‖ε(t)‖ ≤ r₀`, the localized Weinstein functional `W(t)` approximates
   `⟪G(t), ε(t)⟫_ℝ + (1 / 2) * ⟪L(t) ε(t), ε(t)⟫_ℝ` up to a cubic remainder `C_nl * ‖ε(t)‖ ^ 3`,
   with linear overlap bounded by `‖G(t)‖ ≤ δ_Euler`.
3. **Exponential separation almost-monotonicity** (`PaperLib.Real.integral_exp_neg_separation_le`):
   while the residual remains inside the `r₀`-tube on `[0, t]`, `W(t)` grows over `W(0)` by at most
   `C_int * ∫ s in 0..t, Real.exp (-γ * (L₀ + σ * s)) ≤ (C_int / (γ * σ)) * Real.exp (-γ * L₀)`.
4. **Compact first-hitting-time and quadratic–cubic barrier bootstrap**
   (`PaperLib.Metric.le_and_sq_le_of_quadratic_cubic_Icc`): starting below half the barrier radius
   `PaperLib.Metric.barrierRadius r₀ c_net C_nl / 2` with small total energy and Euler–Lagrange
   defect budget traps `‖ε(t)‖` globally for all `t ≥ 0` and controls
   `Metric.infDist (u t) (Φ_prof '' Ω) ^ 2`.

Specializing to the zero-defect regime (`δ₀ = δ_Euler = C_int = 0`) yields qualitative `ε`–`δ`
forward set-orbital stability `PaperLib.Flow.IsSetOrbitallyStable φ (Φ_prof '' Ω)` and
symmetry-orbit stability `PaperLib.Flow.IsOrbitallyStableAt G φ q` whenever initial states near the
profile manifold admit linearly controlled modulated decompositions, bridged directly to the
implicit-function-theorem decomposition via
`PaperLib.HasStrictFDerivAt.exists_initial_modulation_decomposition`.

## Main results

* `PaperLib.Flow.martel_merle_stability_of_lowerFormBoundOn`: abstract quantitative global-in-time
  stability and residual bound under a time-dependent constrained lower form bound `c_net > 0` on
  `⨅ i, ker (Λ t i)`.
* `PaperLib.Flow.martel_merle_multi_soliton_stability`: the full Martel–Merle–Tsai quantitative
  multi-soliton orbital stability theorem under localized isometric operator partitions and tail
  orthogonality defects.
* `PaperLib.Flow.isSetOrbitallyStable_of_zero_defect_modulation`: forward set-orbital stability
  `PaperLib.Flow.IsSetOrbitallyStable φ (Φ_prof '' Ω)` in the zero-defect limit
  (`δ₀ = δ_Euler = C_int = 0`).
* `PaperLib.Flow.isOrbitallyStableAt_of_zero_defect_modulation`: symmetry-orbit specialization
  proving `PaperLib.Flow.IsOrbitallyStableAt G φ q` in the zero-defect limit.
* `PaperLib.HasStrictFDerivAt.exists_initial_modulation_decomposition`: neighborhood initialization
  bridge producing `p₀' ∈ Ω` and `ε₀` with `u₀ = Φ_prof p₀' + ε₀`, `Λ p₀' ε₀ = 0`, and
  `‖ε₀‖ ≤ C_mod * ‖u₀ - Φ_prof p₀‖` from `PaperLib.HasStrictFDerivAt.modulationParam` and
  `PaperLib.HasStrictFDerivAt.modulationResidual`.

## References

* Y. Martel, F. Merle, and T.-P. Tsai, *Stability and asymptotic stability in the energy space of
  the sum of N solitons for subcritical gKdV equations*, Communications in Mathematical Physics
  (2002).
* M. I. Weinstein, *Lyapunov stability of ground states of nonlinear dispersive evolution
  equations*, Communications on Pure and Applied Mathematics (1986).
* [W. Rudin, *Functional analysis*][rudin1991] (1991), 2nd ed., New York, NY: McGraw-Hill,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), 2nd ed.,
  Springer, New York, Ch. 1 & Ch. 2, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1,
  MR2744150.

## Tags

multi-soliton, orbital stability, Martel-Merle-Tsai, Weinstein functional, barrier bootstrap,
modulation decomposition
-/

public section

open Set Filter
open scoped InnerProductSpace Topology

namespace PaperLib

namespace Flow

/-! ### Quantitative Martel–Merle–Tsai multi-soliton orbital stability -/

section QuantitativeStability

private lemma martel_merle_stability_core
    {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Set P} {Φ_prof : P → H} {u : ℝ → H} {p : ℝ → P} {ε : ℝ → H}
    {L : ℝ → H →L[ℝ] H} {G : ℝ → H} {W : ℝ → ℝ}
    {c_net C_nl r₀ δ_Euler M₀ δ₀ C_int γ σ L₀ : ℝ}
    (hdecomp : ∀ t ≥ 0, u t = Φ_prof (p t) + ε t)
    (hp : ∀ t ≥ 0, p t ∈ Ω)
    (hcont : ContinuousOn (fun t ↦ ‖ε t‖) (Ici 0))
    (hcoer_pt : ∀ t ≥ 0, c_net * ‖ε t‖ ^ 2 ≤ ⟪L t (ε t), ε t⟫_ℝ)
    (hcnet : 0 < c_net) (hCnl : 0 < C_nl) (hr₀ : 0 < r₀)
    (hCint : 0 ≤ C_int) (hγ : 0 < γ) (hσ : 0 < σ)
    (hG : ∀ t ≥ 0, ‖G t‖ ≤ δ_Euler)
    (htaylor : ∀ t ≥ 0, ‖ε t‖ ≤ r₀ →
      |W t - ⟪G t, ε t⟫_ℝ - (1 / 2) * ⟪L t (ε t), ε t⟫_ℝ| ≤ C_nl * ‖ε t‖ ^ 3)
    (hW0 : W 0 ≤ M₀ * ‖ε 0‖ ^ 2 + δ₀)
    (hmon : ∀ t ≥ 0, (∀ s ∈ Icc 0 t, ‖ε s‖ ≤ r₀) →
      W t ≤ W 0 + C_int * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (L₀ + σ * s)))
    (hinit : ‖ε 0‖ ≤ Metric.barrierRadius r₀ c_net C_nl / 2)
    (hbudget :
      (8 / c_net) * (M₀ * ‖ε 0‖ ^ 2 + δ₀ + C_int * (1 / (γ * σ) * Real.exp (-γ * L₀))) +
        (16 / c_net ^ 2) * δ_Euler ^ 2 ≤ (Metric.barrierRadius r₀ c_net C_nl / 2) ^ 2) :
    ∀ t ≥ 0,
      ‖ε t‖ ≤ Metric.barrierRadius r₀ c_net C_nl / 2 ∧
        Metric.infDist (u t) (Φ_prof '' Ω) ^ 2 ≤ ‖ε t‖ ^ 2 ∧
        ‖ε t‖ ^ 2 ≤
          (8 / c_net) * (M₀ * ‖ε 0‖ ^ 2 + δ₀ + C_int * (1 / (γ * σ) * Real.exp (-γ * L₀))) +
            (16 / c_net ^ 2) * δ_Euler ^ 2 := by
  let A_tot : ℝ := M₀ * ‖ε 0‖ ^ 2 + δ₀ + C_int * (1 / (γ * σ) * Real.exp (-γ * L₀))
  let r_bar : ℝ := Metric.barrierRadius r₀ c_net C_nl
  have hr_bar_pos : 0 < r_bar := Metric.barrierRadius_pos hr₀ hcnet hCnl
  -- Step 1: Compact-interval quadratic–cubic trap whenever `‖ε s‖ ≤ r₀` on `[0, τ]`.
  have htrap_tau : ∀ τ ≥ 0, (∀ s ∈ Icc 0 τ, ‖ε s‖ ≤ r₀) →
      ∀ s ∈ Icc 0 τ, ‖ε s‖ ≤ r_bar / 2 ∧
        ‖ε s‖ ^ 2 ≤ (8 / c_net) * A_tot + (16 / c_net ^ 2) * δ_Euler ^ 2 := by
    intro τ hτ htube
    refine Metric.le_and_sq_le_of_quadratic_cubic_Icc hτ (hcont.mono Icc_subset_Ici_self)
      hcnet hCnl hr₀ ?_ hinit hbudget
    intro s hs _
    have hs0 : 0 ≤ s := hs.1
    have hs_r₀ : ‖ε s‖ ≤ r₀ := htube s hs
    have hcoer_s : (c_net / 2) * ‖ε s‖ ^ 2 ≤ (1 / 2) * ⟪L s (ε s), ε s⟫_ℝ := by
      linarith [hcoer_pt s hs0]
    have htay_s : (1 / 2) * ⟪L s (ε s), ε s⟫_ℝ - C_nl * ‖ε s‖ ^ 3 ≤ W s - ⟪G s, ε s⟫_ℝ := by
      linarith [(abs_le.mp (htaylor s hs0 hs_r₀)).1]
    have hcs_s : |⟪G s, ε s⟫_ℝ| ≤ δ_Euler * ‖ε s‖ :=
      (abs_real_inner_le_norm (G s) (ε s)).trans
        (mul_le_mul_of_nonneg_right (hG s hs0) (norm_nonneg (ε s)))
    have hinner_s : -⟪G s, ε s⟫_ℝ ≤ δ_Euler * ‖ε s‖ := by
      linarith [(abs_le.mp hcs_s).1]
    have htube_s : ∀ u_s ∈ Icc 0 s, ‖ε u_s‖ ≤ r₀ := fun u_s hu_s ↦
      htube u_s ⟨hu_s.1, hu_s.2.trans hs.2⟩
    have hint_s : C_int * (∫ u_s in (0 : ℝ)..s, Real.exp (-γ * (L₀ + σ * u_s))) ≤
        C_int * (1 / (γ * σ) * Real.exp (-γ * L₀)) :=
      mul_le_mul_of_nonneg_left (Real.integral_exp_neg_separation_le hγ hσ L₀ s) hCint
    have hW_s : W s ≤ A_tot := by
      dsimp only [A_tot]
      linarith [hmon s hs0 htube_s, hW0, hint_s]
    linarith
  -- Step 2: Compact first-hitting-time bootstrap proving `‖ε s‖ ≤ r₀` for all `s ∈ [0, t]`.
  intro t ht
  have htube_t : ∀ s ∈ Icc 0 t, ‖ε s‖ ≤ r₀ := by
    by_contra! hex
    obtain ⟨s₁, hs₁, hs₁_gt⟩ := hex
    let r_mid : ℝ := (r_bar / 2 + r₀) / 2
    have hr_half_lt_mid : r_bar / 2 < r_mid := by
      dsimp only [r_mid]
      linarith [half_lt_self hr_bar_pos, Metric.barrierRadius_le_left r₀ c_net C_nl]
    have hr_mid_lt_r₀ : r_mid < r₀ := by
      dsimp only [r_mid]
      linarith [half_lt_self hr_bar_pos, Metric.barrierRadius_le_left r₀ c_net C_nl]
    let E : Set ℝ := Icc 0 t ∩ (fun s ↦ ‖ε s‖) ⁻¹' Ici r_mid
    have hE_closed : IsClosed E :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hE_comp : IsCompact E := isCompact_Icc.of_isClosed_subset hE_closed inter_subset_left
    have hE_ne : E.Nonempty := ⟨s₁, hs₁, hr_mid_lt_r₀.le.trans hs₁_gt.le⟩
    obtain ⟨τ, hτ_mem, hτ_min⟩ := hE_comp.exists_isMinOn hE_ne continuousOn_id
    have hτ_le_mid : ‖ε τ‖ ≤ r_mid := by
      by_contra! hτ_gt
      have hmem : r_mid ∈ Icc ‖ε 0‖ ‖ε τ‖ := ⟨hinit.trans hr_half_lt_mid.le, hτ_gt.le⟩
      obtain ⟨s', hs', hfs'⟩ :=
        intermediate_value_Icc hτ_mem.1.1 (hcont.mono Icc_subset_Ici_self) hmem
      have hs'_mem : s' ∈ E := ⟨⟨hs'.1, hs'.2.trans hτ_mem.1.2⟩, hfs'.ge⟩
      have hτ_le_s' : τ ≤ s' := hτ_min hs'_mem
      have hs'_eq_τ : s' = τ := le_antisymm hs'.2 hτ_le_s'
      exact hτ_gt.ne (hs'_eq_τ ▸ hfs').symm
    have htube_τ : ∀ s ∈ Icc 0 τ, ‖ε s‖ ≤ r₀ := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact hτ_le_mid.trans hr_mid_lt_r₀.le
      · by_contra! hs_gt
        have hs_mem : s ∈ E := ⟨⟨hs.1, hs_lt.le.trans hτ_mem.1.2⟩, hr_mid_lt_r₀.le.trans hs_gt.le⟩
        exact hs_lt.not_ge (hτ_min hs_mem)
    have hτ_le_half : ‖ε τ‖ ≤ r_bar / 2 :=
      (htrap_tau τ hτ_mem.1.1 htube_τ τ ⟨hτ_mem.1.1, le_rfl⟩).1
    exact hr_half_lt_mid.not_ge (hτ_mem.2.trans hτ_le_half)
  -- Step 3: Deduce the sub-barrier, orbital distance, and quantitative energy bounds at time `t`.
  obtain ⟨hε_le, hε_sq⟩ := htrap_tau t ht htube_t t ⟨ht, le_rfl⟩
  have hdist_le : Metric.infDist (u t) (Φ_prof '' Ω) ≤ ‖ε t‖ := by
    have hmem_img : Φ_prof (p t) ∈ Φ_prof '' Ω := mem_image_of_mem Φ_prof (hp t ht)
    calc
      Metric.infDist (u t) (Φ_prof '' Ω) ≤ dist (u t) (Φ_prof (p t)) :=
        Metric.infDist_le_dist_of_mem hmem_img
      _ = ‖u t - Φ_prof (p t)‖ := dist_eq_norm (u t) (Φ_prof (p t))
      _ = ‖ε t‖ := by rw [hdecomp t ht, add_sub_cancel_left]
  have hdist_sq : Metric.infDist (u t) (Φ_prof '' Ω) ^ 2 ≤ ‖ε t‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
  exact ⟨hε_le, hdist_sq, hε_sq⟩

/-- **Abstract Quantitative Constrained Orbital Stability.**
Consider a trajectory `u : ℝ → H` in a real inner product space `H` admitting on `[0, ∞)` a
modulated decomposition `u t = Φ_prof (p t) + ε t` (`p t ∈ Ω`, `∀ i, Λ t i (ε t) = 0`, and
`t ↦ ‖ε t‖` continuous on `[0, ∞)`). Suppose the linearized operators `L t` satisfy the uniform
constrained lower quadratic-form bound `(L t).LowerFormBoundOn (⨅ i, ker (Λ t i)) c_net` with
`0 < c_net`, the localized Weinstein functional `W` satisfies the `r₀`-tubular Taylor expansion with
Euler–Lagrange overlap `‖G t‖ ≤ δ_Euler` and cubic constant `0 < C_nl`, and `W` obeys exponential
separation almost-monotonicity (`0 ≤ C_int`, `0 < γ`, `0 < σ`). If `‖ε 0‖` and the total
energy/defect budget lie below `PaperLib.Metric.barrierRadius r₀ c_net C_nl / 2`, then `‖ε t‖`
remains below half the barrier radius for all `t ≥ 0` and satisfies the quantitative global-in-time
orbital stability bound. -/
theorem martel_merle_stability_of_lowerFormBoundOn
    {ι H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {Ω : Set P} {Φ_prof : P → H} {u : ℝ → H} {p : ℝ → P} {ε : ℝ → H}
    {L : ℝ → H →L[ℝ] H} {Λ : ℝ → ∀ i, H →L[ℝ] F i} {G : ℝ → H} {W : ℝ → ℝ}
    {c_net C_nl r₀ δ_Euler M₀ δ₀ C_int γ σ L₀ : ℝ}
    (hdecomp : ∀ t ≥ 0, u t = Φ_prof (p t) + ε t)
    (hp : ∀ t ≥ 0, p t ∈ Ω)
    (horth : ∀ t ≥ 0, ∀ i, Λ t i (ε t) = 0)
    (hcont : ContinuousOn (fun t ↦ ‖ε t‖) (Ici 0))
    (hcoer : ∀ t ≥ 0,
      (L t).LowerFormBoundOn (⨅ i, LinearMap.ker (Λ t i : H →ₗ[ℝ] F i)) c_net)
    (hcnet : 0 < c_net) (hCnl : 0 < C_nl) (hr₀ : 0 < r₀)
    (hCint : 0 ≤ C_int) (hγ : 0 < γ) (hσ : 0 < σ)
    (hG : ∀ t ≥ 0, ‖G t‖ ≤ δ_Euler)
    (htaylor : ∀ t ≥ 0, ‖ε t‖ ≤ r₀ →
      |W t - ⟪G t, ε t⟫_ℝ - (1 / 2) * ⟪L t (ε t), ε t⟫_ℝ| ≤ C_nl * ‖ε t‖ ^ 3)
    (hW0 : W 0 ≤ M₀ * ‖ε 0‖ ^ 2 + δ₀)
    (hmon : ∀ t ≥ 0, (∀ s ∈ Icc 0 t, ‖ε s‖ ≤ r₀) →
      W t ≤ W 0 + C_int * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (L₀ + σ * s)))
    (hinit : ‖ε 0‖ ≤ Metric.barrierRadius r₀ c_net C_nl / 2)
    (hbudget :
      (8 / c_net) * (M₀ * ‖ε 0‖ ^ 2 + δ₀ + C_int * (1 / (γ * σ) * Real.exp (-γ * L₀))) +
        (16 / c_net ^ 2) * δ_Euler ^ 2 ≤ (Metric.barrierRadius r₀ c_net C_nl / 2) ^ 2) :
    ∀ t ≥ 0,
      ‖ε t‖ ≤ Metric.barrierRadius r₀ c_net C_nl / 2 ∧
        Metric.infDist (u t) (Φ_prof '' Ω) ^ 2 ≤ ‖ε t‖ ^ 2 ∧
        ‖ε t‖ ^ 2 ≤
          (8 / c_net) * (M₀ * ‖ε 0‖ ^ 2 + δ₀ + C_int * (1 / (γ * σ) * Real.exp (-γ * L₀))) +
            (16 / c_net ^ 2) * δ_Euler ^ 2 := by
  refine martel_merle_stability_core hdecomp hp hcont ?_ hcnet hCnl hr₀ hCint hγ hσ hG htaylor
    hW0 hmon hinit hbudget
  intro t ht
  have hmem : ε t ∈ ⨅ i, LinearMap.ker (Λ t i : H →ₗ[ℝ] F i) :=
    (Submodule.mem_iInf _).mpr fun i ↦ LinearMap.mem_ker.mpr (horth t ht i)
  have hbound := ((L t).lowerFormBoundOn_iff _ c_net).mp (hcoer t ht) (ε t) hmem
  simpa only [RCLike.re_to_real] using hbound

/-- **Martel–Merle–Tsai Quantitative Multi-Soliton Orbital Stability.**
Let `ι` be a finite index type, let `H` be a real inner product space, let `Ω : Set P` be an
admissible parameter set with profile map `Φ_prof : P → H`, and let `u : ℝ → H` admit on
`[0, ∞)` a modulated decomposition `u t = Φ_prof (p t) + ε t` (`p t ∈ Ω`, `∀ i, Λ t i (ε t) = 0`)
with `t ↦ ‖ε t‖` continuous on `[0, ∞)`. Assume that at each `t ≥ 0`:
1. `Φ t` is an isometric operator partition on `H`, `L t` dominates `∑ i, L_loc t i` on `Φ t` up to
   localization error `δ_loc`, each `L_loc t i` has lower form bound `c > 0` on `ker (Λ t i)` with
   right inverse `R t i`, the tail orthogonality-defect sum is at most `δ_tail`, and the net
   multi-soliton coercivity gap `c / 2 - δ_loc - δ_tail` is strictly positive;
2. `‖G t‖ ≤ δ_Euler`, and whenever `‖ε t‖ ≤ r₀`, `W t` expands as
   `⟪G t, ε t⟫_ℝ + (1 / 2) * ⟪L t (ε t), ε t⟫_ℝ` up to `C_nl * ‖ε t‖ ^ 3`;
3. `W 0 ≤ M₀ * ‖ε 0‖ ^ 2 + δ₀`, and `W t` obeys exponential separation almost-monotonicity on any
   `r₀`-tubular history `[0, t]`;
4. `‖ε 0‖` and the total initial/separation/Euler–Lagrange budget lie below half the barrier
   radius `PaperLib.Metric.barrierRadius r₀ (c / 2 - δ_loc - δ_tail) C_nl / 2`.

Then for every `t ≥ 0`, setting `c_net = c / 2 - δ_loc - δ_tail`, both
`‖ε t‖ ≤ PaperLib.Metric.barrierRadius r₀ c_net C_nl / 2` and the quantitative orbital stability
bound
`Metric.infDist (u t) (Φ_prof '' Ω) ^ 2 ≤ ‖ε t‖ ^ 2 ≤
  (8 / c_net) * A_tot + (16 / c_net ^ 2) * δ_Euler ^ 2`
hold globally in forward time. -/
theorem martel_merle_multi_soliton_stability
    {ι H P : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {Ω : Set P} {Φ_prof : P → H} {u : ℝ → H} {p : ℝ → P} {ε : ℝ → H}
    {L : ℝ → H →L[ℝ] H} {L_loc Φ : ℝ → ι → H →L[ℝ] H}
    {Λ : ℝ → ∀ i, H →L[ℝ] F i} {R : ℝ → ∀ i, F i →L[ℝ] H}
    {G : ℝ → H} {W : ℝ → ℝ}
    {c δ_loc δ_tail C_nl r₀ δ_Euler M₀ δ₀ C_int γ σ L₀ : ℝ}
    (hdecomp : ∀ t ≥ 0, u t = Φ_prof (p t) + ε t)
    (hp : ∀ t ≥ 0, p t ∈ Ω)
    (horth : ∀ t ≥ 0, ∀ i, Λ t i (ε t) = 0)
    (hcont : ContinuousOn (fun t ↦ ‖ε t‖) (Ici 0))
    (hpart : ∀ t ≥ 0, ContinuousLinearMap.IsOperatorPartition (Φ t))
    (hR : ∀ t ≥ 0, ∀ i, (Λ t i).comp (R t i) = ContinuousLinearMap.id ℝ (F i))
    (hc : 0 < c)
    (hloc : ∀ t ≥ 0, ∀ v : H,
      (∑ i, ⟪L_loc t i (Φ t i v), Φ t i v⟫_ℝ) - δ_loc * ‖v‖ ^ 2 ≤ ⟪L t v, v⟫_ℝ)
    (hcoer : ∀ t ≥ 0, ∀ i, (L_loc t i).LowerFormBoundOn (LinearMap.ker (Λ t i : H →ₗ[ℝ] F i)) c)
    (htail : ∀ t ≥ 0,
      ∑ i, ContinuousLinearMap.orthogonalityDefectConst (L_loc t i) (R t i) c *
        ‖(Λ t i).comp (Φ t i - ContinuousLinearMap.id ℝ H)‖ ^ 2 ≤ δ_tail)
    (hcnet : 0 < c / 2 - δ_loc - δ_tail)
    (hCnl : 0 < C_nl) (hr₀ : 0 < r₀) (hCint : 0 ≤ C_int) (hγ : 0 < γ) (hσ : 0 < σ)
    (hG : ∀ t ≥ 0, ‖G t‖ ≤ δ_Euler)
    (htaylor : ∀ t ≥ 0, ‖ε t‖ ≤ r₀ →
      |W t - ⟪G t, ε t⟫_ℝ - (1 / 2) * ⟪L t (ε t), ε t⟫_ℝ| ≤ C_nl * ‖ε t‖ ^ 3)
    (hW0 : W 0 ≤ M₀ * ‖ε 0‖ ^ 2 + δ₀)
    (hmon : ∀ t ≥ 0, (∀ s ∈ Icc 0 t, ‖ε s‖ ≤ r₀) →
      W t ≤ W 0 + C_int * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (L₀ + σ * s)))
    (hinit : ‖ε 0‖ ≤ Metric.barrierRadius r₀ (c / 2 - δ_loc - δ_tail) C_nl / 2)
    (hbudget :
      (8 / (c / 2 - δ_loc - δ_tail)) *
          (M₀ * ‖ε 0‖ ^ 2 + δ₀ + C_int * (1 / (γ * σ) * Real.exp (-γ * L₀))) +
        (16 / (c / 2 - δ_loc - δ_tail) ^ 2) * δ_Euler ^ 2 ≤
          (Metric.barrierRadius r₀ (c / 2 - δ_loc - δ_tail) C_nl / 2) ^ 2) :
    ∀ t ≥ 0,
      ‖ε t‖ ≤ Metric.barrierRadius r₀ (c / 2 - δ_loc - δ_tail) C_nl / 2 ∧
        Metric.infDist (u t) (Φ_prof '' Ω) ^ 2 ≤ ‖ε t‖ ^ 2 ∧
        ‖ε t‖ ^ 2 ≤
          (8 / (c / 2 - δ_loc - δ_tail)) *
              (M₀ * ‖ε 0‖ ^ 2 + δ₀ + C_int * (1 / (γ * σ) * Real.exp (-γ * L₀))) +
            (16 / (c / 2 - δ_loc - δ_tail) ^ 2) * δ_Euler ^ 2 :=
  martel_merle_stability_of_lowerFormBoundOn hdecomp hp horth hcont
    (fun t ht ↦ ContinuousLinearMap.lowerFormBoundOn_iInf_ker_of_isOperatorPartition
      (hpart t ht) (hR t ht) hc (hloc t ht) (hcoer t ht) (htail t ht))
    hcnet hCnl hr₀ hCint hγ hσ hG htaylor hW0 hmon hinit hbudget

end QuantitativeStability

/-! ### Zero-defect qualitative set-orbital and single-orbit stability -/

section ZeroDefectStability

/-- **Forward Set-Orbital Stability in the Zero-Defect Limit.**
Let `φ : Flow ℝ H` be a continuous real flow on a real inner product space `H`, let `Ω : Set P` be
nonempty, and let `Φ_prof : P → H` be a profile map. Suppose there exist universal constants
`c_net > 0`, `C_nl > 0`, `r₀ > 0`, `M₀ : ℝ`, `δ_mod > 0`, and `C_mod > 0` such that every initial
state `u₀ : H` satisfying `Metric.infDist u₀ (Φ_prof '' Ω) < δ_mod` and
`C_mod * Metric.infDist u₀ (Φ_prof '' Ω) ≤ PaperLib.Metric.barrierRadius r₀ c_net C_nl / 2` admits a
modulated trajectory decomposition `φ t u₀ = Φ_prof (p t) + ε t` (`p t ∈ Ω`, `t ≥ 0`) with
`‖ε 0‖ ≤ C_mod * Metric.infDist u₀ (Φ_prof '' Ω)` satisfying the localized coercivity, tubular
Taylor, and tubular monotonicity hypotheses of
`PaperLib.Flow.martel_merle_multi_soliton_stability` with zero asymptotic/overlap defects
(`δ₀ = 0`, `δ_Euler = 0`, `C_int = 0`). Then `Φ_prof '' Ω` is forward set-orbitally stable under
`φ`. -/
theorem isSetOrbitallyStable_of_zero_defect_modulation
    {ι H P : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : _root_.Flow ℝ H} {Ω : Set P} {Φ_prof : P → H}
    {c_net C_nl r₀ M₀ δ_mod C_mod : ℝ}
    (hΩ : Ω.Nonempty)
    (hcnet : 0 < c_net) (hCnl : 0 < C_nl) (hr₀ : 0 < r₀)
    (hδmod : 0 < δ_mod) (hCmod : 0 < C_mod)
    (hmod : ∀ u₀ : H,
      Metric.infDist u₀ (Φ_prof '' Ω) < δ_mod →
      C_mod * Metric.infDist u₀ (Φ_prof '' Ω) ≤ Metric.barrierRadius r₀ c_net C_nl / 2 →
      ∃ (p : ℝ → P) (ε : ℝ → H) (L : ℝ → H →L[ℝ] H) (L_loc Φ : ℝ → ι → H →L[ℝ] H)
        (Λ : ℝ → ∀ i, H →L[ℝ] F i) (R : ℝ → ∀ i, F i →L[ℝ] H)
        (W : ℝ → ℝ) (c δ_loc δ_tail : ℝ),
        (∀ t ≥ 0, φ t u₀ = Φ_prof (p t) + ε t) ∧
        (∀ t ≥ 0, p t ∈ Ω) ∧
        (∀ t ≥ 0, ∀ i, Λ t i (ε t) = 0) ∧
        ContinuousOn (fun t ↦ ‖ε t‖) (Ici 0) ∧
        ‖ε 0‖ ≤ C_mod * Metric.infDist u₀ (Φ_prof '' Ω) ∧
        0 < c ∧
        c / 2 - δ_loc - δ_tail = c_net ∧
        (∀ t ≥ 0, ContinuousLinearMap.IsOperatorPartition (Φ t)) ∧
        (∀ t ≥ 0, ∀ i, (Λ t i).comp (R t i) = ContinuousLinearMap.id ℝ (F i)) ∧
        (∀ t ≥ 0, ∀ v : H,
          (∑ i, ⟪L_loc t i (Φ t i v), Φ t i v⟫_ℝ) - δ_loc * ‖v‖ ^ 2 ≤ ⟪L t v, v⟫_ℝ) ∧
        (∀ t ≥ 0, ∀ i,
          (L_loc t i).LowerFormBoundOn (LinearMap.ker (Λ t i : H →ₗ[ℝ] F i)) c) ∧
        (∀ t ≥ 0,
          ∑ i, ContinuousLinearMap.orthogonalityDefectConst (L_loc t i) (R t i) c *
            ‖(Λ t i).comp (Φ t i - ContinuousLinearMap.id ℝ H)‖ ^ 2 ≤ δ_tail) ∧
        (∀ t ≥ 0, ‖ε t‖ ≤ r₀ →
          |W t - (1 / 2) * ⟪L t (ε t), ε t⟫_ℝ| ≤ C_nl * ‖ε t‖ ^ 3) ∧
        W 0 ≤ M₀ * ‖ε 0‖ ^ 2 ∧
        (∀ t ≥ 0, (∀ s ∈ Icc 0 t, ‖ε s‖ ≤ r₀) → W t ≤ W 0)) :
    IsSetOrbitallyStable φ (Φ_prof '' Ω) := by
  rw [isSetOrbitallyStable_iff]
  refine ⟨hΩ.image Φ_prof, fun ε_tol hε_tol ↦ ?_⟩
  -- Step 1: Choose `δ > 0` keeping initial states inside both the modulation and barrier regimes.
  let r_bar : ℝ := Metric.barrierRadius r₀ c_net C_nl
  have hr_bar_pos : 0 < r_bar := Metric.barrierRadius_pos hr₀ hcnet hCnl
  let K : ℝ := 8 * (max M₀ 0 + 1) / c_net
  have hK_pos : 0 < K := div_pos (by positivity) hcnet
  have hM_le_K : (8 / c_net) * M₀ ≤ K := by
    dsimp only [K]
    have h1 : M₀ ≤ max M₀ 0 + 1 := by linarith [le_max_left M₀ 0]
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hcnet.le)
    linarith [show (8 / c_net) * (max M₀ 0 + 1) = 8 * (max M₀ 0 + 1) / c_net by ring]
  have hsqrtK_pos : 0 < √K := Real.sqrt_pos_of_pos hK_pos
  have hCsqrtK_pos : 0 < C_mod * √K := mul_pos hCmod hsqrtK_pos
  let δ₁ : ℝ := min δ_mod (r_bar / (2 * C_mod))
  let δ₂ : ℝ := min (r_bar / (2 * (C_mod * √K))) (ε_tol / (C_mod * √K))
  let δ : ℝ := min δ₁ δ₂
  have hδ₁_pos : 0 < δ₁ := lt_min hδmod (div_pos hr_bar_pos (by positivity))
  have hδ₂_pos : 0 < δ₂ := lt_min (div_pos hr_bar_pos (by positivity)) (div_pos hε_tol hCsqrtK_pos)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  -- Step 2: Obtain the modulated decomposition and verify the zero-defect energy budget.
  refine ⟨δ, hδ_pos, fun u₀ hu₀ t ht ↦ ?_⟩
  have hu₀_δ₁ : Metric.infDist u₀ (Φ_prof '' Ω) < δ₁ := hu₀.trans_le (min_le_left δ₁ δ₂)
  have hu₀_δ₂ : Metric.infDist u₀ (Φ_prof '' Ω) < δ₂ := hu₀.trans_le (min_le_right δ₁ δ₂)
  have hu₀_mod : Metric.infDist u₀ (Φ_prof '' Ω) < δ_mod := hu₀_δ₁.trans_le (min_le_left _ _)
  have hu₀_rbar : C_mod * Metric.infDist u₀ (Φ_prof '' Ω) < r_bar / 2 := by
    have hlt : Metric.infDist u₀ (Φ_prof '' Ω) < r_bar / (2 * C_mod) :=
      hu₀_δ₁.trans_le (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_left hlt hCmod
    have hrhs : C_mod * (r_bar / (2 * C_mod)) = r_bar / 2 := by
      field_simp [hCmod.ne']
    rwa [hrhs] at hmul
  obtain ⟨p, ε, L, L_loc, Φ, Λ, R, W, c, δ_loc, δ_tail,
    hdecomp, hp, horth, hcont, hε0_le, hc, hc_eq, hpart, hR, hloc, hcoer, htail,
    htaylor, hW0, hmon⟩ := hmod u₀ hu₀_mod hu₀_rbar.le
  have hinit : ‖ε 0‖ ≤ Metric.barrierRadius r₀ (c / 2 - δ_loc - δ_tail) C_nl / 2 := by
    rw [hc_eq]
    exact hε0_le.trans hu₀_rbar.le
  have hε0_sq_le : ‖ε 0‖ ^ 2 ≤ C_mod ^ 2 * Metric.infDist u₀ (Φ_prof '' Ω) ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg (ε 0)) hε0_le 2
    linarith [hpow, show (C_mod * Metric.infDist u₀ (Φ_prof '' Ω)) ^ 2 =
      C_mod ^ 2 * Metric.infDist u₀ (Φ_prof '' Ω) ^ 2 by ring]
  have hK_ε0_le : K * ‖ε 0‖ ^ 2 ≤ (C_mod * √K * Metric.infDist u₀ (Φ_prof '' Ω)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε0_sq_le hK_pos.le
    have hsqK : √K ^ 2 = K := Real.sq_sqrt hK_pos.le
    have hrhs : (C_mod * √K * Metric.infDist u₀ (Φ_prof '' Ω)) ^ 2 =
        K * (C_mod ^ 2 * Metric.infDist u₀ (Φ_prof '' Ω) ^ 2) := by
      calc
        (C_mod * √K * Metric.infDist u₀ (Φ_prof '' Ω)) ^ 2 =
            √K ^ 2 * (C_mod ^ 2 * Metric.infDist u₀ (Φ_prof '' Ω) ^ 2) := by ring
        _ = K * (C_mod ^ 2 * Metric.infDist u₀ (Φ_prof '' Ω) ^ 2) := by rw [hsqK]
    rwa [← hrhs] at hmul
  have hCsqrt_rbar : C_mod * √K * Metric.infDist u₀ (Φ_prof '' Ω) < r_bar / 2 := by
    have hlt : Metric.infDist u₀ (Φ_prof '' Ω) < r_bar / (2 * (C_mod * √K)) :=
      hu₀_δ₂.trans_le (min_le_left _ _)
    have hmul := mul_lt_mul_of_pos_left hlt hCsqrtK_pos
    have hrhs : C_mod * √K * (r_bar / (2 * (C_mod * √K))) = r_bar / 2 := by
      field_simp [hCsqrtK_pos.ne']
    rwa [hrhs] at hmul
  have hCsqrt_tol : C_mod * √K * Metric.infDist u₀ (Φ_prof '' Ω) < ε_tol := by
    have hlt : Metric.infDist u₀ (Φ_prof '' Ω) < ε_tol / (C_mod * √K) :=
      hu₀_δ₂.trans_le (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_left hlt hCsqrtK_pos
    rwa [mul_div_cancel₀ ε_tol hCsqrtK_pos.ne'] at hmul
  have hnonneg_Csqrt : 0 ≤ C_mod * √K * Metric.infDist u₀ (Φ_prof '' Ω) :=
    mul_nonneg hCsqrtK_pos.le Metric.infDist_nonneg
  have hzero_simp :
      (8 / c_net) * (M₀ * ‖ε 0‖ ^ 2 + 0 + 0 * (1 / (1 * 1) * Real.exp (-1 * 0))) +
        (16 / c_net ^ 2) * 0 ^ 2 = ((8 / c_net) * M₀) * ‖ε 0‖ ^ 2 := by
    ring
  have hbudget :
      (8 / (c / 2 - δ_loc - δ_tail)) *
          (M₀ * ‖ε 0‖ ^ 2 + 0 + 0 * (1 / (1 * 1) * Real.exp (-1 * 0))) +
        (16 / (c / 2 - δ_loc - δ_tail) ^ 2) * 0 ^ 2 ≤
          (Metric.barrierRadius r₀ (c / 2 - δ_loc - δ_tail) C_nl / 2) ^ 2 := by
    rw [hc_eq, hzero_simp]
    have h1 : ((8 / c_net) * M₀) * ‖ε 0‖ ^ 2 ≤ K * ‖ε 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hM_le_K (sq_nonneg ‖ε 0‖)
    have h2 : (C_mod * √K * Metric.infDist u₀ (Φ_prof '' Ω)) ^ 2 ≤ (r_bar / 2) ^ 2 :=
      pow_le_pow_left₀ hnonneg_Csqrt hCsqrt_rbar.le 2
    exact h1.trans (hK_ε0_le.trans h2)
  -- Step 3: Apply quantitative multi-soliton stability and convert the squared-distance bound.
  have hstab := martel_merle_multi_soliton_stability
    (G := fun _ ↦ 0) (δ_Euler := 0) (δ₀ := 0) (C_int := 0) (γ := 1) (σ := 1) (L₀ := 0)
    hdecomp hp horth hcont hpart hR hc hloc hcoer htail
    (hc_eq.symm ▸ hcnet) hCnl hr₀ le_rfl zero_lt_one zero_lt_one
    (fun _ _ ↦ by simp)
    (fun s hs hs_r₀ ↦ by simpa only [inner_zero_left, sub_zero] using htaylor s hs hs_r₀)
    (by simpa only [add_zero] using hW0)
    (fun s hs htube ↦ by simpa only [zero_mul, add_zero] using hmon s hs htube)
    hinit hbudget t ht
  rcases hstab with ⟨_, hdist_sq, hε_sq⟩
  rw [hc_eq, hzero_simp] at hε_sq
  have h1 : ((8 / c_net) * M₀) * ‖ε 0‖ ^ 2 ≤ K * ‖ε 0‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hM_le_K (sq_nonneg ‖ε 0‖)
  have hlt_sq : (C_mod * √K * Metric.infDist u₀ (Φ_prof '' Ω)) ^ 2 < ε_tol ^ 2 :=
    pow_lt_pow_left₀ hCsqrt_tol hnonneg_Csqrt two_ne_zero
  have htot_sq : Metric.infDist (φ t u₀) (Φ_prof '' Ω) ^ 2 < ε_tol ^ 2 :=
    (hdist_sq.trans (hε_sq.trans (h1.trans hK_ε0_le))).trans_lt hlt_sq
  by_contra! hge
  exact htot_sq.not_ge (pow_le_pow_left₀ hε_tol.le hge 2)

/-- **Single-Orbit Stability in the Zero-Defect Limit.**
Specializing `PaperLib.Flow.isSetOrbitallyStable_of_zero_defect_modulation` to the symmetry-orbit
profile map `g ↦ g • q` over `Set.univ : Set G` establishes forward orbital stability
`PaperLib.Flow.IsOrbitallyStableAt` of a solitary wave profile `q : H` relative to a monoid action
of `G` on `H`. -/
theorem isOrbitallyStableAt_of_zero_defect_modulation
    (G : Type*) {ι H : Type*} [Monoid G] [MulAction G H] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : _root_.Flow ℝ H} {q : H}
    {c_net C_nl r₀ M₀ δ_mod C_mod : ℝ}
    (hcnet : 0 < c_net) (hCnl : 0 < C_nl) (hr₀ : 0 < r₀)
    (hδmod : 0 < δ_mod) (hCmod : 0 < C_mod)
    (hmod : ∀ u₀ : H,
      Metric.infDist u₀ (MulAction.orbit G q) < δ_mod →
      C_mod * Metric.infDist u₀ (MulAction.orbit G q) ≤ Metric.barrierRadius r₀ c_net C_nl / 2 →
      ∃ (p : ℝ → G) (ε : ℝ → H) (L : ℝ → H →L[ℝ] H) (L_loc Φ : ℝ → ι → H →L[ℝ] H)
        (Λ : ℝ → ∀ i, H →L[ℝ] F i) (R : ℝ → ∀ i, F i →L[ℝ] H)
        (W : ℝ → ℝ) (c δ_loc δ_tail : ℝ),
        (∀ t ≥ 0, φ t u₀ = p t • q + ε t) ∧
        (∀ t ≥ 0, ∀ i, Λ t i (ε t) = 0) ∧
        ContinuousOn (fun t ↦ ‖ε t‖) (Ici 0) ∧
        ‖ε 0‖ ≤ C_mod * Metric.infDist u₀ (MulAction.orbit G q) ∧
        0 < c ∧
        c / 2 - δ_loc - δ_tail = c_net ∧
        (∀ t ≥ 0, ContinuousLinearMap.IsOperatorPartition (Φ t)) ∧
        (∀ t ≥ 0, ∀ i, (Λ t i).comp (R t i) = ContinuousLinearMap.id ℝ (F i)) ∧
        (∀ t ≥ 0, ∀ v : H,
          (∑ i, ⟪L_loc t i (Φ t i v), Φ t i v⟫_ℝ) - δ_loc * ‖v‖ ^ 2 ≤ ⟪L t v, v⟫_ℝ) ∧
        (∀ t ≥ 0, ∀ i,
          (L_loc t i).LowerFormBoundOn (LinearMap.ker (Λ t i : H →ₗ[ℝ] F i)) c) ∧
        (∀ t ≥ 0,
          ∑ i, ContinuousLinearMap.orthogonalityDefectConst (L_loc t i) (R t i) c *
            ‖(Λ t i).comp (Φ t i - ContinuousLinearMap.id ℝ H)‖ ^ 2 ≤ δ_tail) ∧
        (∀ t ≥ 0, ‖ε t‖ ≤ r₀ →
          |W t - (1 / 2) * ⟪L t (ε t), ε t⟫_ℝ| ≤ C_nl * ‖ε t‖ ^ 3) ∧
        W 0 ≤ M₀ * ‖ε 0‖ ^ 2 ∧
        (∀ t ≥ 0, (∀ s ∈ Icc 0 t, ‖ε s‖ ≤ r₀) → W t ≤ W 0)) :
    IsOrbitallyStableAt G φ q := by
  have horb : ((fun g : G ↦ g • q) '' (univ : Set G)) = MulAction.orbit G q := by
    ext u
    simp [MulAction.mem_orbit_iff]
  rw [isOrbitallyStableAt_iff_isSetOrbitallyStable, ← horb]
  refine isSetOrbitallyStable_of_zero_defect_modulation (F := F) (M₀ := M₀) (Ω := (univ : Set G))
    (Φ_prof := fun g : G ↦ g • q) univ_nonempty hcnet hCnl hr₀ hδmod hCmod ?_
  intro u₀ hu₀_mod hu₀_rbar
  rw [horb] at hu₀_mod hu₀_rbar
  obtain ⟨p, ε, L, L_loc, Φ, Λ, R, W, c, δ_loc, δ_tail,
    hdecomp, horth, hcont, hε0_le, hc, hc_eq, hpart, hR, hloc, hcoer, htail,
    htaylor, hW0, hmon⟩ := hmod u₀ hu₀_mod hu₀_rbar
  exact ⟨p, ε, L, L_loc, Φ, Λ, R, W, c, δ_loc, δ_tail,
    hdecomp, fun _ _ ↦ mem_univ _, horth, hcont, horb.symm ▸ hε0_le,
    hc, hc_eq, hpart, hR, hloc, hcoer, htail, htaylor, hW0, hmon⟩

end ZeroDefectStability

/-! ### Domain-authentic planar trajectory example on `EuclideanSpace ℝ (Fin 2)` -/

section Examples

-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the translating-damped planar trajectory
-- `u t = (t, (1 / 32) * exp (-t))` decomposed into `p t = t` along the first axis and strictly
-- positive orthogonal residual `ε t = (0, (1 / 32) * exp (-t))` satisfies all hypotheses of
-- `PaperLib.Flow.martel_merle_multi_soliton_stability` (`c = 2`, `δ_loc = 0`, `δ_tail = 0`,
-- `c_net = 1`, `C_nl = 1`, `r₀ = 1`, `M₀ = 1`) and yields the global sub-barrier and orbital
-- distance bounds on `[0, ∞)`.
example :
    let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![t, (1 / 32) * Real.exp (-t)]
    let p : ℝ → ℝ := fun t ↦ t
    let ε : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![0, (1 / 32) * Real.exp (-t)]
    let Φ_prof : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, 0]
    let Φ : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let Λ : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun _ _ ↦ EuclideanSpace.proj (0 : Fin 2)
    0 < Metric.barrierRadius 1 1 1 ∧
      (∀ t ≥ 0, u t = Φ_prof (p t) + ε t) ∧
      (∀ t ≥ 0, 0 < ‖ε t‖) ∧
      (∀ t ≥ 0, ∀ i : Fin 1, Λ t i (ε t) = 0) ∧
      (∀ t ≥ 0, ContinuousLinearMap.IsOperatorPartition (Φ t)) ∧
      ∀ t ≥ 0,
        ‖ε t‖ ≤ Metric.barrierRadius 1 1 1 / 2 ∧
          Metric.infDist (u t) (Φ_prof '' univ) ^ 2 ≤ ‖ε t‖ ^ 2 ∧
          ‖ε t‖ ^ 2 ≤ 8 * ‖ε 0‖ ^ 2 := by
  dsimp only
  let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![t, (1 / 32) * Real.exp (-t)]
  let p : ℝ → ℝ := fun t ↦ t
  let ε : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![0, (1 / 32) * Real.exp (-t)]
  let Φ_prof : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, 0]
  let L : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let L_loc : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let Φ : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let Λ : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun _ _ ↦ EuclideanSpace.proj (0 : Fin 2)
  let R : ℝ → Fin 1 → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) 1)
  let G : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let W : ℝ → ℝ := fun t ↦ ‖ε t‖ ^ 2
  have hε_eq : ∀ t : ℝ, ε t = ((1 / 32) * Real.exp (-t)) • EuclideanSpace.single (1 : Fin 2) 1 := by
    intro t
    ext j
    fin_cases j <;> simp [ε]
  have hε_norm : ∀ t : ℝ, ‖ε t‖ = (1 / 32) * Real.exp (-t) := by
    intro t
    rw [hε_eq t, norm_smul, Real.norm_eq_abs, PiLp.norm_single, Real.norm_eq_abs, abs_one,
      mul_one, abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
  have hdecomp : ∀ t ≥ (0 : ℝ), u t = Φ_prof (p t) + ε t := by
    intro t _
    ext j
    fin_cases j <;> simp [u, Φ_prof, p, ε]
  have hpos : ∀ t ≥ (0 : ℝ), 0 < ‖ε t‖ := by
    intro t _
    rw [hε_norm t]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  have horth : ∀ t ≥ (0 : ℝ), ∀ i : Fin 1, Λ t i (ε t) = 0 := by
    intro t _ _
    simp [Λ, ε]
  have hcont : ContinuousOn (fun t ↦ ‖ε t‖) (Ici 0) := by
    have heq : (fun t ↦ ‖ε t‖) = fun t ↦ (1 / 32) * Real.exp (-t) := funext hε_norm
    rw [heq]
    exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hpart : ∀ t ≥ (0 : ℝ), ContinuousLinearMap.IsOperatorPartition (Φ t) :=
    fun _ _ ↦ ContinuousLinearMap.isOperatorPartition_unique_id
  have hR : ∀ t ≥ (0 : ℝ), ∀ i : Fin 1, (Λ t i).comp (R t i) = ContinuousLinearMap.id ℝ ℝ := by
    intro _ _ _
    ext
    simp [Λ, R]
  have hloc : ∀ t ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin 2),
      (∑ i : Fin 1, ⟪L_loc t i (Φ t i v), Φ t i v⟫_ℝ) - 0 * ‖v‖ ^ 2 ≤ ⟪L t v, v⟫_ℝ := by
    intro t _ v
    simp [L_loc, Φ, L, real_inner_smul_left]
  have hcoer : ∀ t ≥ (0 : ℝ), ∀ i : Fin 1,
      (L_loc t i).LowerFormBoundOn
        (LinearMap.ker (Λ t i : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) 2 := by
    intro t _ i
    rw [ContinuousLinearMap.lowerFormBoundOn_iff]
    intro v _
    simp [L_loc, real_inner_smul_left]
  have htail : ∀ t ≥ (0 : ℝ),
      ∑ i : Fin 1, ContinuousLinearMap.orthogonalityDefectConst (L_loc t i) (R t i) 2 *
        ‖(Λ t i).comp (Φ t i - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))‖ ^ 2 ≤ 0 := by
    intro t _
    simp [Φ]
  have htaylor : ∀ t ≥ (0 : ℝ), ‖ε t‖ ≤ 1 →
      |W t - ⟪G t, ε t⟫_ℝ - (1 / 2) * ⟪L t (ε t), ε t⟫_ℝ| ≤ 1 * ‖ε t‖ ^ 3 := by
    intro t _ _
    have hinner : ⟪L t (ε t), ε t⟫_ℝ = 2 * ‖ε t‖ ^ 2 := by
      simp [L, real_inner_smul_left]
    have hcub : 0 ≤ 1 * ‖ε t‖ ^ 3 := by positivity
    simp only [W, G, inner_zero_left, sub_zero, hinner]
    have hzero : ‖ε t‖ ^ 2 - 1 / 2 * (2 * ‖ε t‖ ^ 2) = 0 := by ring
    rw [hzero, abs_zero]
    exact hcub
  have hW0 : W 0 ≤ 1 * ‖ε 0‖ ^ 2 + 0 := by
    simp [W]
  have hmon : ∀ t ≥ (0 : ℝ), (∀ s ∈ Icc 0 t, ‖ε s‖ ≤ 1) →
      W t ≤ W 0 + 0 * ∫ s in (0 : ℝ)..t, Real.exp (-1 * (0 + 1 * s)) := by
    intro t ht _
    simp only [W, hε_norm, neg_zero, Real.exp_zero, mul_one, zero_mul, add_zero]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hr_le : (1 / 32) * Real.exp (-t) ≤ 1 / 32 := by linarith
    exact pow_le_pow_left₀ (by positivity) hr_le 2
  have hbar : Metric.barrierRadius 1 1 1 = 1 / 4 := by
    rw [Metric.barrierRadius_def]
    norm_num
  have hinit : ‖ε 0‖ ≤ Metric.barrierRadius 1 (2 / 2 - 0 - 0) 1 / 2 := by
    rw [show (2 : ℝ) / 2 - 0 - 0 = 1 by norm_num, hbar, hε_norm 0, neg_zero, Real.exp_zero]
    norm_num
  have hbudget :
      (8 / (2 / 2 - 0 - 0)) * (1 * ‖ε 0‖ ^ 2 + 0 + 0 * (1 / (1 * 1) * Real.exp (-1 * 0))) +
        (16 / (2 / 2 - 0 - 0) ^ 2) * 0 ^ 2 ≤
          (Metric.barrierRadius 1 (2 / 2 - 0 - 0) 1 / 2) ^ 2 := by
    rw [show (2 : ℝ) / 2 - 0 - 0 = 1 by norm_num, hbar, hε_norm 0, neg_zero, Real.exp_zero]
    norm_num
  have hstab := martel_merle_multi_soliton_stability
    (Ω := univ) hdecomp (fun _ _ ↦ mem_univ _) horth hcont hpart hR
    (by norm_num) hloc hcoer htail (by norm_num) (by norm_num) (by norm_num)
    le_rfl zero_lt_one zero_lt_one (fun _ _ ↦ by simp [G]) htaylor hW0 hmon hinit hbudget
  refine ⟨Metric.barrierRadius_pos one_pos one_pos one_pos, hdecomp, hpos, horth, hpart, ?_⟩
  intro t ht
  have hstab_t := hstab t ht
  rw [show (2 : ℝ) / 2 - 0 - 0 = 1 by norm_num] at hstab_t
  rcases hstab_t with ⟨h1, h2, h3⟩
  have h3' : ‖ε t‖ ^ 2 ≤ 8 * ‖ε 0‖ ^ 2 := by
    linarith [h3]
  exact ⟨h1, h2, h3'⟩

end Examples

end Flow

namespace HasStrictFDerivAt

/-! ### Implicit modulation initialization bridge -/

section ModulationBridge

variable {H P F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Implicit Modulation Initialization in Admissible Parameter Neighborhoods.**
Let `Φ_prof : P → H` and `Λ : P → H →L[ℝ] F` have strict Fréchet derivatives `Φ'` and `Λ'` at a
reference parameter `p₀` inside a neighborhood `Ω ∈ 𝓝 p₀` between real Banach spaces, and assume
the linearized modulation coupling operator
`PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ'` is invertible. Then there exist radii
and Lipschitz constants `δ_mod > 0` and `C_mod > 0` such that every initial state `u₀ : H` with
`‖u₀ - Φ_prof p₀‖ < δ_mod` admits an admissible modulation parameter `p₀' ∈ Ω` and orthogonal
residual `ε₀ : H` satisfying `u₀ = Φ_prof p₀' + ε₀`, `Λ p₀' ε₀ = 0`, and
`‖ε₀‖ ≤ C_mod * ‖u₀ - Φ_prof p₀‖`. -/
theorem exists_initial_modulation_decomposition
    {Ω : Set P} {Φ_prof : P → H} {Φ' : P →L[ℝ] H}
    {Λ : P → H →L[ℝ] F} {Λ' : P →L[ℝ] H →L[ℝ] F} {p₀ : P}
    (hΩ : Ω ∈ 𝓝 p₀)
    (hΦ : _root_.HasStrictFDerivAt Φ_prof Φ' p₀)
    (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible) :
    ∃ δ_mod > 0, ∃ C_mod > 0, ∀ u₀ : H, ‖u₀ - Φ_prof p₀‖ < δ_mod →
      ∃ p₀' ∈ Ω, ∃ ε₀ : H,
        u₀ = Φ_prof p₀' + ε₀ ∧ Λ p₀' ε₀ = 0 ∧ ‖ε₀‖ ≤ C_mod * ‖u₀ - Φ_prof p₀‖ := by
  obtain ⟨r_Ω, hr_Ω_pos, hr_Ω_sub⟩ := Metric.mem_nhds_iff.mp hΩ
  obtain ⟨C_mod, hC_pos, h_ev_bound⟩ := exists_pos_eventually_norm_modulation_le hΦ hΛ hM
  have h_ev_orth := eventually_orthogonality_modulationResidual hΦ hΛ hM
  obtain ⟨r_ev, hr_ev_pos, hr_ev_sub⟩ := Metric.mem_nhds_iff.mp (h_ev_bound.and h_ev_orth)
  let δ_mod : ℝ := min r_ev (r_Ω / C_mod)
  have hδ_pos : 0 < δ_mod := lt_min hr_ev_pos (div_pos hr_Ω_pos hC_pos)
  refine ⟨δ_mod, hδ_pos, C_mod, hC_pos, fun u₀ hu₀ ↦ ?_⟩
  have hu₀_ball : u₀ ∈ Metric.ball (Φ_prof p₀) r_ev := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hu₀.trans_le (min_le_left _ _)
  obtain ⟨⟨hp_le, hε_le⟩, horth⟩ := hr_ev_sub hu₀_ball
  let p₀' : P := modulationParam hΦ hΛ hM u₀
  let ε₀ : H := modulationResidual hΦ hΛ hM u₀
  have hp₀'_mem : p₀' ∈ Ω := by
    apply hr_Ω_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt : ‖u₀ - Φ_prof p₀‖ < r_Ω / C_mod := hu₀.trans_le (min_le_right _ _)
    have hmul : C_mod * ‖u₀ - Φ_prof p₀‖ < r_Ω := by
      have h1 := mul_lt_mul_of_pos_left hlt hC_pos
      rwa [mul_div_cancel₀ r_Ω hC_pos.ne'] at h1
    exact hp_le.trans_lt hmul
  have hdecomp_u₀ : u₀ = Φ_prof p₀' + ε₀ := by
    dsimp only [p₀', ε₀]
    rw [modulationResidual_def hΦ hΛ hM u₀, add_sub_cancel]
  exact ⟨p₀', hp₀'_mem, ε₀, hdecomp_u₀, horth, hε_le⟩

end ModulationBridge

end HasStrictFDerivAt

end PaperLib
