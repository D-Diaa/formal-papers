/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Orientation.Basic
import PaperLib.KnotTheory.FloerHomology.MorseCancel
import PaperLib.KnotTheory.FloerHomology.SaddleSign
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Derivative

/-!
# Two-Critical-Point Morse Functions on Orientable Surfaces with `b₁ ≤ 1`

Given a compact connected orientable smooth 2-manifold `S` with first rational Betti number
`b₁(S; ℚ) ≤ 1`, we produce a Morse function `f : S → ℝ` with exactly two critical points:
one index-`0` minimum, zero index-`1` saddles, and one index-`2` maximum.

## Proof outline

1. `MorseCancel.exists_isMorse_criticalCount_zero_two_eq_one` yields a Morse function `f` with
   `c₀ = 1` and `c₂ = 1`.
2. `SaddleSign.criticalCount_one_eq_betti_one` gives `c₁ = b₁ ≤ 1`.
3. If `c₁ = 1`, let `m, q, M` be the unique critical points of indices `0, 1, 2`, and let `X` be
   an adapted pseudo-gradient. By `SaddleSign.deriv_stable_mul_neg_of_orientable`, the stable
   coordinate `s(θ)` of the lower level circle `L_a = {f = f q - ε}` crosses `0` with opposite
   derivatives at the two unstable-branch hits `x_+, x_- ∈ L_a`. Flowing `L_a \ {x_+, x_-}` up to
   `L_b \ {y_+, y_-}` sends both ends of one open arc to `y_+` and both ends of the other to `y_-`,
   contradicting connectedness of `L_b`.

## Main result

* `TauCeti.exists_isMorse_two_criticalPoints_of_orientable`: existence of a Morse function with
  `c₀ = 1`, `c₁ = 0`, `c₂ = 1`.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 4: Saddle hyperbola transition and level-set disconnection -/

private lemma strictAnti_comp_flow_of_not_crit
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S]
    {f : S → ℝ} (_hf : IsMorse (𝓡 2) f) {X : (x : S) → TangentSpace (𝓡 2) x}
    (hX : IsAdaptedPseudoGradient f X) {y : S}
    (hreg : ∀ t : ℝ, mfderiv (𝓡 2) 𝓘(ℝ) f (hX.flow t y) ≠ 0) :
    StrictAnti (fun t : ℝ => f (hX.flow t y)) := by
  exact strictAnti_of_deriv_neg fun t => by
    rw [(hX.hasDerivAt_comp_flow y t).deriv]
    exact hX.mvfderiv_apply_lt_zero _ (hreg t)

private lemma eventually_sign_of_hasDerivAt_zero {g : ℝ → ℝ} {t₀ d α β : ℝ}
    {l : Filter ℝ} (hl : l ≤ 𝓝[≠] t₀) (h0 : g t₀ = 0) (hd : HasDerivAt g d t₀)
    (hdir : ∀ᶠ t in l, 0 < α * (t - t₀)) (hβd : 0 < β * d) :
    ∀ᶠ t in l, 0 < (α * β) * g t := by
  have hslope : Tendsto (fun t => g t / (t - t₀)) l (𝓝 d) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left hl
    refine h1.congr fun t => ?_
    simp [slope, h0, div_eq_inv_mul]
  have hmul : Tendsto (fun t => β * (g t / (t - t₀))) l (𝓝 (β * d)) :=
    tendsto_const_nhds.mul hslope
  have hpos : ∀ᶠ t in l, 0 < β * (g t / (t - t₀)) := hmul.eventually (Ioi_mem_nhds hβd)
  filter_upwards [hdir, hpos] with t ht1 ht2
  have hne : t - t₀ ≠ 0 := fun h => by rw [h, mul_zero] at ht1; exact lt_irrefl 0 ht1
  have hprod : 0 < (α * (t - t₀)) * (β * (g t / (t - t₀))) := mul_pos ht1 ht2
  have heq : (α * (t - t₀)) * (β * (g t / (t - t₀))) = (α * β) * g t := by
    field_simp [hne]
  linarith only [hprod, heq]

private lemma stableSet_inter_level_eq_pair
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f) {X : (x : S) → TangentSpace (𝓡 2) x}
    (hX : IsAdaptedPseudoGradient f X)
    {q : S} (φq : MorseChart E2 f q)
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart y (X y)) =
        fun i => -(φq.weight i * φq.coord (φq.toChart y) i))
    {i_u i_s : Fin (finrank ℝ E2)} (hi_ne : i_u ≠ i_s)
    (hwu : φq.weight i_u = -1) (hws : φq.weight i_s = 1)
    (hi_all : ∀ i, i = i_u ∨ i = i_s)
    {r_q ε_s ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_r : 2 * ρ < r_q) (hρ_ε : ρ < ε_s)
    (hr_qT : ∀ z, ‖z‖ < r_q → φq.coord.symm z ∈ φq.toChart.target)
    (hstab_loc : ∀ y ∈ φq.toChart.source, ‖φq.coord (φq.toChart y)‖ < ε_s →
      (y ∈ hX.flow.stableSet q ↔ ∀ i, φq.weight i < 0 → φq.coord (φq.toChart y) i = 0)) :
    {y : S | y ∈ hX.flow.stableSet q ∧ f y = f q + ρ ^ 2 / 2} =
      {φq.toChart.symm (φq.coord.symm (ρ • Pi.single i_s (1 : ℝ))),
        φq.toChart.symm (φq.coord.symm ((-ρ) • Pi.single i_s (1 : ℝ)))} := by
  have hpt_props : ∀ c : ℝ, |c| = ρ →
      φq.coord.symm (c • Pi.single i_s (1 : ℝ)) ∈ φq.toChart.target ∧
      φq.toChart.symm (φq.coord.symm (c • Pi.single i_s (1 : ℝ))) ∈ hX.flow.stableSet q ∧
      f (φq.toChart.symm (φq.coord.symm (c • Pi.single i_s (1 : ℝ)))) = f q + ρ ^ 2 / 2 := by
    intro c hc
    have hnorm : ‖c • Pi.single i_s (1 : ℝ)‖ = ρ := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg hρ_pos.le).2 fun i => ?_) ?_
      · rcases hi_all i with rfl | rfl
        · simp [Pi.single_eq_of_ne hi_ne, hρ_pos.le]
        · simp [Pi.single_eq_same, hc]
      · have := norm_le_pi_norm (c • Pi.single i_s (1 : ℝ)) i_s
        simpa [Pi.single_eq_same, hc] using this
    have htgt : φq.coord.symm (c • Pi.single i_s (1 : ℝ)) ∈ φq.toChart.target :=
      hr_qT _ (by rw [hnorm]; linarith)
    have hsrc :
        φq.toChart.symm (φq.coord.symm (c • Pi.single i_s (1 : ℝ))) ∈ φq.toChart.source :=
      φq.toChart.map_target htgt
    have hcr :
        φq.coord (φq.toChart (φq.toChart.symm
          (φq.coord.symm (c • Pi.single i_s (1 : ℝ))))) =
        c • Pi.single i_s (1 : ℝ) := by
      rw [φq.toChart.right_inv htgt, LinearEquiv.apply_symm_apply]
    refine ⟨htgt, (hstab_loc _ hsrc (by rw [hcr, hnorm]; exact hρ_ε)).2 fun i hi => ?_, ?_⟩
    · rcases hi_all i with rfl | rfl
      · rw [hcr]; simp [Pi.single_eq_of_ne hi_ne]
      · rw [hws] at hi; norm_num at hi
    · rw [φq.eq_quadratic _ hsrc, hcr, pair_sum_eq hi_ne hi_all]
      simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi_ne, smul_eq_mul,
        mul_one, mul_zero, zero_pow two_ne_zero, hws, one_mul, zero_add]
      have hsq : c ^ 2 = ρ ^ 2 := by rw [← sq_abs c, hc]
      linarith only [hsq]
  ext y
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hys, hfy⟩
    have hreg : ∀ t : ℝ, mfderiv (𝓡 2) 𝓘(ℝ) f (hX.flow t y) ≠ 0 := by
      intro t hcrit
      have hfix : ∀ s, hX.flow s (hX.flow t y) = hX.flow t y :=
        hX.flow_apply_of_mfderiv_eq_zero hcrit
      have htend : Tendsto (fun s => hX.flow s (hX.flow t y)) atTop (𝓝 q) :=
        Flow.mem_stableSet.1 (Flow.isInvariant_stableSet hX.flow q t hys)
      have heq : hX.flow t y = q :=
        tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (hfix s).symm) htend
      have hyq : y = q := by
        have := congrArg (hX.flow (-t)) heq
        rw [← hX.flow.map_add, neg_add_cancel, hX.flow.map_zero_apply,
          hX.flow_apply_of_mfderiv_eq_zero (heq ▸ hcrit)] at this
        exact this
      rw [hyq] at hfy; nlinarith only [hfy, sq_pos_of_pos hρ_pos]
    have hstrict := strictAnti_comp_flow_of_not_crit hf hX hreg
    let V : Set S := {z ∈ φq.toChart.source | ‖φq.coord (φq.toChart z)‖ < ρ}
    have hV_open : IsOpen V :=
      ((continuous_norm.comp
          φq.coord.toLinearMap.continuous_of_finiteDimensional).comp_continuousOn
        φq.toChart.continuousOn).isOpen_inter_preimage φq.toChart.open_source isOpen_Iio
    have hqV : q ∈ V :=
      ⟨φq.mem_source, by rw [φq.apply_self, map_zero, norm_zero]; exact hρ_pos⟩
    obtain ⟨T, hT⟩ :=
      eventually_atTop.1 ((Flow.mem_stableSet.1 hys).eventually (hV_open.mem_nhds hqV))
    let T₀ := max T 0
    have hT₀_mem : hX.flow T₀ y ∈ V := hT T₀ (le_max_left _ _)
    have hy1_st : hX.flow T₀ y ∈ hX.flow.stableSet q :=
      Flow.isInvariant_stableSet hX.flow q T₀ hys
    set z₁ := φq.coord (φq.toChart (hX.flow T₀ y))
    have hzu : z₁ i_u = 0 :=
      (hstab_loc _ hT₀_mem.1 (hT₀_mem.2.trans hρ_ε)).1 hy1_st i_u (by rw [hwu]; norm_num)
    set s₁ := z₁ i_s
    have hs₁_ne : s₁ ≠ 0 := by
      intro h0
      have hz0 : z₁ = 0 := by
        ext i; rcases hi_all i with rfl | rfl
        · exact hzu
        · exact h0
      have hchart0 : φq.toChart (hX.flow T₀ y) = 0 :=
        φq.coord.injective (by rw [map_zero]; exact hz0)
      have hflq : hX.flow T₀ y = q := (φq.toChart_eq_zero_iff hT₀_mem.1).1 hchart0
      have hq_crit := hX.mfderiv_eq_zero_of_mem_stableSet hys
      exact hreg T₀ (hflq.symm ▸ hq_crit)
    have hs₁_lt : |s₁| < ρ := by
      have := (norm_le_pi_norm z₁ i_s).trans_lt hT₀_mem.2
      rwa [Real.norm_eq_abs] at this
    have hz₁_eq : z₁ = s₁ • Pi.single i_s (1 : ℝ) := by
      ext i; rcases hi_all i with rfl | rfl
      · simp [Pi.single_eq_of_ne hi_ne, hzu]
      · simp [Pi.single_eq_same, s₁]
    set τ := Real.log (ρ / |s₁|)
    have hτ_pos : 0 < τ := Real.log_pos ((one_lt_div (abs_pos.2 hs₁_ne)).2 hs₁_lt)
    have hstay : ∀ σ ∈ uIcc 0 (-τ),
        φq.coord.symm (φq.linearFlow σ z₁) ∈ φq.toChart.target := by
      intro σ hσ
      rw [← Icc_min_max, min_eq_right (by linarith : -τ ≤ 0),
        max_eq_left (by linarith : -τ ≤ 0)] at hσ
      refine hr_qT _ ((pi_norm_lt_iff (by linarith)).2 fun i => ?_)
      rcases hi_all i with rfl | rfl
      · rw [φq.linearFlow_of_weight_eq_neg_one hwu, hzu, mul_zero, norm_zero]; linarith
      · rw [φq.linearFlow_of_weight_eq_one hws]
        simp only [Real.norm_eq_abs, abs_mul, Real.abs_exp]
        have hexp : Real.exp (-σ) ≤ ρ / |s₁| := by
          calc Real.exp (-σ) ≤ Real.exp τ := Real.exp_le_exp.2 (by linarith [hσ.1])
            _ = ρ / |s₁| := Real.exp_log (div_pos hρ_pos (abs_pos.2 hs₁_ne))
        have hmul : Real.exp (-σ) * |s₁| ≤ ρ := by
          have := mul_le_mul_of_nonneg_right hexp (abs_nonneg s₁)
          rwa [div_mul_cancel₀ _ (abs_pos.2 hs₁_ne).ne'] at this
        linarith
    have hfl := hX.flow_toChart_symm_of_forall_mem_uIcc φq hφq hstay
    rw [φq.toChart_symm_coord_symm_coord hT₀_mem.1, ← hX.flow.map_add] at hfl
    have hlin : φq.linearFlow (-τ) z₁ =
        ((if 0 < s₁ then ρ else -ρ) • Pi.single i_s (1 : ℝ)) := by
      ext i; rcases hi_all i with rfl | rfl
      · rw [φq.linearFlow_of_weight_eq_neg_one hwu, hzu, mul_zero]
        simp [Pi.single_eq_of_ne hi_ne]
      · rw [φq.linearFlow_of_weight_eq_one hws, neg_neg,
          Real.exp_log (div_pos hρ_pos (abs_pos.2 hs₁_ne))]
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        split_ifs with hs
        · rw [abs_of_pos hs]; exact div_mul_cancel₀ _ hs.ne'
        · have hneg : s₁ < 0 := lt_of_le_of_ne (not_lt.1 hs) hs₁_ne
          change ρ / |s₁| * s₁ = -ρ
          rw [abs_of_neg hneg]; field_simp [hneg.ne]
    rw [hlin] at hfl
    have habs : |if 0 < s₁ then ρ else -ρ| = ρ := by
      split_ifs <;> simp [abs_of_pos hρ_pos]
    have hf2 : f (hX.flow (-τ + T₀) y) = f q + ρ ^ 2 / 2 := by
      rw [hfl]; exact (hpt_props _ habs).2.2
    have ht0 : -τ + T₀ = 0 := hstrict.injective (by rw [hf2, hX.flow.map_zero_apply, hfy])
    rw [ht0, hX.flow.map_zero_apply] at hfl
    rw [hfl]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(hpt_props ρ (abs_of_pos hρ_pos)).2.1, (hpt_props ρ (abs_of_pos hρ_pos)).2.2⟩
    · exact ⟨(hpt_props (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos])).2.1,
        (hpt_props (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos])).2.2⟩

private lemma unstableSet_inter_level_eq_pair
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f) {X : (x : S) → TangentSpace (𝓡 2) x}
    (hX : IsAdaptedPseudoGradient f X)
    {q : S} (hq_crit : mfderiv (𝓡 2) 𝓘(ℝ) f q = 0) (φq : MorseChart E2 f q)
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart y (X y)) =
        fun i => -(φq.weight i * φq.coord (φq.toChart y) i))
    {i_u i_s : Fin (finrank ℝ E2)} (hi_ne : i_u ≠ i_s)
    (hwu : φq.weight i_u = -1) (hws : φq.weight i_s = 1)
    (hi_all : ∀ i, i = i_u ∨ i = i_s)
    {r_q : ℝ} (hr_qT : ∀ z, ‖z‖ < r_q → φq.coord.symm z ∈ φq.toChart.target) :
    ∃ ε_u > 0, ∀ ρ : ℝ, 0 < ρ → 2 * ρ < r_q → ρ < ε_u →
      {x : S | x ∈ hX.flow.unstableSet q ∧ f x = f q - ρ ^ 2 / 2} =
        {φq.toChart.symm (φq.coord.symm (ρ • Pi.single i_u (1 : ℝ))),
          φq.toChart.symm (φq.coord.symm ((-ρ) • Pi.single i_u (1 : ℝ)))} := by
  let hnd := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hq_crit
  let φneg := φq.neg hnd
  have hφneg : ∀ y ∈ φneg.toChart.source,
      φneg.coord (mfderiv (𝓡 2) (𝓡 2) φneg.toChart y ((-X) y)) =
        fun i => -(φneg.weight i * φneg.coord (φneg.toChart y) i) :=
    φq.coord_mfderiv_neg hφq hnd
  obtain ⟨ε_u, hε_u, hstab_neg⟩ :=
    (hX.neg hf).exists_forall_mem_stableSet_iff φneg hφneg
  refine ⟨ε_u, hε_u, fun ρ hρ h2ρ hρε => ?_⟩
  have hset := stableSet_inter_level_eq_pair hf.neg (hX.neg hf) φneg hφneg hi_ne.symm
    (by simp [φneg, hws]) (by simp [φneg, hwu]) (fun i => (hi_all i).symm)
    hρ h2ρ hρε (fun z hz => by simpa [φneg] using hr_qT z hz) hstab_neg
  have hconv : {x : S | x ∈ hX.flow.unstableSet q ∧ f x = f q - ρ ^ 2 / 2} =
      {x : S | x ∈ (hX.neg hf).flow.stableSet q ∧ (-f) x = (-f) q + ρ ^ 2 / 2} := by
    ext x
    rw [hX.unstableSet_eq_stableSet_neg hf q]
    simp only [mem_ofPred_eq, Pi.neg_apply]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hconv]
  simpa [φneg] using hset

private lemma hyperbola_hit_level
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S]
    {f : S → ℝ} {X : (x : S) → TangentSpace (𝓡 2) x}
    (hX : IsAdaptedPseudoGradient f X)
    {q : S} (φq : MorseChart E2 f q)
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart y (X y)) =
        fun i => -(φq.weight i * φq.coord (φq.toChart y) i))
    {i_u i_s : Fin (finrank ℝ E2)} (hi_ne : i_u ≠ i_s)
    (hwu : φq.weight i_u = -1) (hws : φq.weight i_s = 1)
    (hi_all : ∀ i, i = i_u ∨ i = i_s)
    {r_q ρ : ℝ} (hρ_pos : 0 < ρ) (h2ρ : 2 * ρ < r_q)
    (hr_qT : ∀ z, ‖z‖ < r_q → φq.coord.symm z ∈ φq.toChart.target)
    {x : S} (hx_src : x ∈ φq.toChart.source) (hfx : f x = f q - ρ ^ 2 / 2)
    (hs_ne : φq.coord (φq.toChart x) i_s ≠ 0)
    (hs_lt : |φq.coord (φq.toChart x) i_s| < ρ / 2) :
    let u₀ := φq.coord (φq.toChart x) i_u
    let s₀ := φq.coord (φq.toChart x) i_s
    let t_hit := Real.log (|u₀| / |s₀|)
    0 < t_hit ∧ f (hX.flow (-t_hit) x) = f q + ρ ^ 2 / 2 ∧
      hX.flow (-t_hit) x = φq.toChart.symm (φq.coord.symm
        (((|s₀| / |u₀|) * u₀) • Pi.single i_u (1 : ℝ) +
          ((|u₀| / |s₀|) * s₀) • Pi.single i_s (1 : ℝ))) := by
  set z₀ := φq.coord (φq.toChart x)
  set u₀ := z₀ i_u
  set s₀ := z₀ i_s
  have hquad : u₀ ^ 2 - s₀ ^ 2 = ρ ^ 2 := by
    have hq := φq.eq_quadratic x hx_src
    rw [pair_sum_eq hi_ne hi_all, hwu, hws] at hq
    linarith only [hq, hfx]
  have hs_pos : 0 < |s₀| := abs_pos.2 hs_ne
  have hu_ge : ρ ≤ |u₀| := by
    have hsq : ρ ^ 2 ≤ |u₀| ^ 2 := by rw [sq_abs]; nlinarith only [hquad, sq_nonneg s₀]
    nlinarith only [hsq, hρ_pos, abs_nonneg u₀]
  have hu_lt : |u₀| < 2 * ρ := by
    have hs2 : s₀ ^ 2 < (ρ / 2) ^ 2 := by
      rw [← sq_abs s₀]; nlinarith only [hs_lt, hs_pos, hρ_pos]
    have hu2 : |u₀| ^ 2 < (2 * ρ) ^ 2 := by
      rw [sq_abs]; nlinarith only [hquad, hs2, sq_pos_of_pos hρ_pos]
    nlinarith only [hu2, abs_nonneg u₀, hρ_pos]
  have hu_pos : 0 < |u₀| := hρ_pos.trans_le hu_ge
  set t_hit := Real.log (|u₀| / |s₀|)
  have ht_pos : 0 < t_hit := Real.log_pos ((one_lt_div hs_pos).2 (by linarith))
  have hstay : ∀ τ ∈ uIcc 0 (-t_hit),
      φq.coord.symm (φq.linearFlow τ z₀) ∈ φq.toChart.target := by
    intro τ hτ
    rw [← Icc_min_max, min_eq_right (by linarith : -t_hit ≤ 0),
      max_eq_left (by linarith : -t_hit ≤ 0)] at hτ
    refine hr_qT _ ((pi_norm_lt_iff (by linarith)).2 fun i => ?_)
    rcases hi_all i with rfl | rfl
    · rw [φq.linearFlow_of_weight_eq_neg_one hwu]
      simp only [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      have hexp : Real.exp τ ≤ 1 := Real.exp_le_one_iff.2 hτ.2
      nlinarith only [hexp, hu_lt, hu_pos, h2ρ]
    · rw [φq.linearFlow_of_weight_eq_one hws]
      simp only [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      have hexp : Real.exp (-τ) ≤ |u₀| / |s₀| := by
        calc Real.exp (-τ) ≤ Real.exp t_hit := Real.exp_le_exp.2 (by linarith [hτ.1])
          _ = |u₀| / |s₀| := Real.exp_log (div_pos hu_pos hs_pos)
      have hmul : Real.exp (-τ) * |s₀| ≤ |u₀| := by
        have := mul_le_mul_of_nonneg_right hexp hs_pos.le
        rwa [div_mul_cancel₀ _ hs_pos.ne'] at this
      linarith
  have hfl := hX.flow_toChart_symm_of_forall_mem_uIcc φq hφq hstay
  rw [φq.toChart_symm_coord_symm_coord hx_src] at hfl
  have hexp_pos : Real.exp t_hit = |u₀| / |s₀| := Real.exp_log (div_pos hu_pos hs_pos)
  have hexp_neg : Real.exp (-t_hit) = |s₀| / |u₀| := by
    rw [Real.exp_neg, hexp_pos, inv_div]
  have hlin : φq.linearFlow (-t_hit) z₀ =
      ((|s₀| / |u₀|) * u₀) • Pi.single i_u (1 : ℝ) +
        ((|u₀| / |s₀|) * s₀) • Pi.single i_s (1 : ℝ) := by
    ext i; rcases hi_all i with rfl | rfl
    · rw [φq.linearFlow_of_weight_eq_neg_one hwu, hexp_neg]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hi_ne, u₀]
    · rw [φq.linearFlow_of_weight_eq_one hws, neg_neg, hexp_pos]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hi_ne.symm, s₀]
  have htgt_end : φq.coord.symm (φq.linearFlow (-t_hit) z₀) ∈ φq.toChart.target :=
    hstay (-t_hit) right_mem_uIcc
  have hf_end : f (hX.flow (-t_hit) x) = f q + ρ ^ 2 / 2 := by
    rw [hfl, φq.eq_quadratic _ (φq.toChart.map_target htgt_end),
      φq.toChart.right_inv htgt_end, LinearEquiv.apply_symm_apply, hlin,
      pair_sum_eq hi_ne hi_all, hwu, hws]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi_ne,
      Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    have h1 : ((|s₀| / |u₀|) * u₀) ^ 2 = s₀ ^ 2 := by
      have : (|s₀| / |u₀| * u₀) ^ 2 = |s₀| ^ 2 / |u₀| ^ 2 * u₀ ^ 2 := by ring
      rw [this, sq_abs, sq_abs]; field_simp [abs_ne_zero.1 hu_pos.ne']
    have h2 : ((|u₀| / |s₀|) * s₀) ^ 2 = u₀ ^ 2 := by
      have : (|u₀| / |s₀| * s₀) ^ 2 = |u₀| ^ 2 / |s₀| ^ 2 * s₀ ^ 2 := by ring
      rw [this, sq_abs, sq_abs]; field_simp [abs_ne_zero.1 hs_pos.ne']
    rw [h1, h2]; linarith only [hquad]
  exact ⟨ht_pos, hf_end, hlin ▸ hfl⟩

private lemma false_of_criticalCount_one_eq_one_orientable
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hO : Orientable (𝓡 2) S) {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (hc0 : criticalCount (𝓡 2) f 0 = 1) (hc1 : criticalCount (𝓡 2) f 1 = 1)
    (hc2 : criticalCount (𝓡 2) f 2 = 1) : False := by
  classical
  obtain ⟨o⟩ := hO.nonempty_orientation
  -- Step 1: Extract the unique critical points `m, q, M` of indices `0, 1, 2`.
  obtain ⟨m, hm_set⟩ := Set.encard_eq_one.1 (by rwa [criticalCount_def] at hc0)
  obtain ⟨q, hq_set⟩ := Set.encard_eq_one.1 (by rwa [criticalCount_def] at hc1)
  obtain ⟨M, hM_set⟩ := Set.encard_eq_one.1 (by rwa [criticalCount_def] at hc2)
  have hm_mem : m ∈ criticalPoints (𝓡 2) f ∧ manifoldMorseIndex (𝓡 2) f m = 0 := by
    have : m ∈ {x ∈ criticalPoints (𝓡 2) f | manifoldMorseIndex (𝓡 2) f x = 0} := by
      rw [hm_set]; exact mem_singleton m
    exact this
  have hq_mem : q ∈ criticalPoints (𝓡 2) f ∧ manifoldMorseIndex (𝓡 2) f q = 1 := by
    have : q ∈ {x ∈ criticalPoints (𝓡 2) f | manifoldMorseIndex (𝓡 2) f x = 1} := by
      rw [hq_set]; exact mem_singleton q
    exact this
  have hM_mem : M ∈ criticalPoints (𝓡 2) f ∧ manifoldMorseIndex (𝓡 2) f M = 2 := by
    have : M ∈ {x ∈ criticalPoints (𝓡 2) f | manifoldMorseIndex (𝓡 2) f x = 2} := by
      rw [hM_set]; exact mem_singleton M
    exact this
  have hcrit_all : ∀ x, mfderiv (𝓡 2) 𝓘(ℝ) f x = 0 → x = m ∨ x = q ∨ x = M := by
    intro x hx
    have hx' : x ∈ criticalPoints (𝓡 2) f := mem_criticalPoints_iff_mfderiv_eq_zero.2 hx
    have hle : manifoldMorseIndex (𝓡 2) f x ≤ 2 := by
      have := manifoldMorseIndex_le_finrank (I := 𝓡 2) (f := f) (x := x)
      rwa [finrank_euclideanSpace_fin] at this
    interval_cases h : manifoldMorseIndex (𝓡 2) f x
    · left; have : x ∈ ({m} : Set S) := hm_set ▸ ⟨hx', h⟩; exact this
    · right; left; have : x ∈ ({q} : Set S) := hq_set ▸ ⟨hx', h⟩; exact this
    · right; right; have : x ∈ ({M} : Set S) := hM_set ▸ ⟨hx', h⟩; exact this
  have hmin_isMin : IsMinOn f univ m := by
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMinOn univ_nonempty hf.contMDiff.continuous.continuousOn
    have hx₀_crit : x₀ ∈ criticalPoints (𝓡 2) f :=
      (hx₀.isLocalMin univ_mem).mem_criticalPoints
    have hx₀_idx : manifoldMorseIndex (𝓡 2) f x₀ = 0 :=
      manifoldMorseIndex_eq_zero_of_isLocalMin ((hf.contMDiff x₀).of_le (by norm_cast))
        (hx₀.isLocalMin univ_mem)
    have hx₀_eq : x₀ = m := by
      have : x₀ ∈ ({m} : Set S) := hm_set ▸ ⟨hx₀_crit, hx₀_idx⟩; exact this
    exact hx₀_eq ▸ hx₀
  have hmin_strict : ∀ x, x ≠ m → f m < f x := fun x hx =>
    (hmin_isMin (mem_univ x)).lt_of_ne fun heq => by
      have hx_min : IsMinOn f univ x := fun y hy => heq ▸ hmin_isMin hy
      have hx_idx : manifoldMorseIndex (𝓡 2) f x = 0 :=
        manifoldMorseIndex_eq_zero_of_isLocalMin ((hf.contMDiff x).of_le (by norm_cast))
          (hx_min.isLocalMin univ_mem)
      have : x ∈ ({m} : Set S) :=
        hm_set ▸ ⟨(hx_min.isLocalMin univ_mem).mem_criticalPoints, hx_idx⟩
      exact hx this
  have hmax_isMax : IsMaxOn f univ M := by
    obtain ⟨x₁, _, hx₁⟩ :=
      isCompact_univ.exists_isMaxOn univ_nonempty hf.contMDiff.continuous.continuousOn
    have hx₁_neg : IsMinOn (-f) univ x₁ := fun y hy => neg_le_neg (hx₁ hy)
    have hx₁_crit : x₁ ∈ criticalPoints (𝓡 2) f :=
      (hx₁.isLocalMax univ_mem).mem_criticalPoints
    have hx₁_neg0 : manifoldMorseIndex (𝓡 2) (-f) x₁ = 0 :=
      manifoldMorseIndex_eq_zero_of_isLocalMin ((hf.neg.contMDiff x₁).of_le (by norm_cast))
        (hx₁_neg.isLocalMin univ_mem)
    have hx₁_idx : manifoldMorseIndex (𝓡 2) f x₁ = 2 := by
      have hsum := (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
        (mem_criticalPoints_iff_mfderiv_eq_zero.1
          hx₁_crit)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
      rw [finrank_euclideanSpace_fin] at hsum
      omega
    have hx₁_eq : x₁ = M := by
      have : x₁ ∈ ({M} : Set S) := hM_set ▸ ⟨hx₁_crit, hx₁_idx⟩; exact this
    exact hx₁_eq ▸ hx₁
  have hmax_strict : ∀ x, x ≠ M → f x < f M := fun x hx =>
    (hmax_isMax (mem_univ x)).lt_of_ne fun heq => by
      have hx_max : IsMaxOn f univ x := fun y hy => heq ▸ hmax_isMax hy
      have hx_neg : IsMinOn (-f) univ x := fun y hy => neg_le_neg (hx_max hy)
      have hx_crit : x ∈ criticalPoints (𝓡 2) f :=
        (hx_max.isLocalMax univ_mem).mem_criticalPoints
      have hx_neg0 : manifoldMorseIndex (𝓡 2) (-f) x = 0 :=
        manifoldMorseIndex_eq_zero_of_isLocalMin ((hf.neg.contMDiff x).of_le (by norm_cast))
          (hx_neg.isLocalMin univ_mem)
      have hx_idx : manifoldMorseIndex (𝓡 2) f x = 2 := by
        have hsum := (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
          (mem_criticalPoints_iff_mfderiv_eq_zero.1
            hx_crit)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
        rw [finrank_euclideanSpace_fin] at hsum
        omega
      have : x ∈ ({M} : Set S) := hM_set ▸ ⟨hx_crit, hx_idx⟩
      exact hx this
  have hqm : q ≠ m := fun h => by rw [h] at hq_mem; omega
  have hqM : q ≠ M := fun h => by rw [h] at hq_mem; omega
  have hfmq : f m < f q := hmin_strict q hqm
  have hfqM : f q < f M := hmax_strict q hqM
  -- Step 2: Adapted pseudo-gradient, Morse chart at `q`, and levels `a < f q < b`.
  obtain ⟨X, hX⟩ := hf.exists_isAdaptedPseudoGradient
  have hq_mf : mfderiv (𝓡 2) 𝓘(ℝ) f q = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.1 hq_mem.1
  have hm_mf : mfderiv (𝓡 2) 𝓘(ℝ) f m = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.1 hm_mem.1
  have hM_mf : mfderiv (𝓡 2) 𝓘(ℝ) f M = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.1 hM_mem.1
  obtain ⟨φq, hφq⟩ := hX.exists_morseChart q hq_mf
  obtain ⟨i_u, i_s, hi_ne, hwu, hws, hi_all⟩ := exists_saddle_indices_om φq hq_mem.2
  obtain ⟨r_q, hr_q, hr_qT⟩ := φq.exists_pos_forall_norm_lt_mem_target
  obtain ⟨ε_s, hε_s, hstab_loc⟩ := hX.exists_forall_mem_stableSet_iff φq hφq
  obtain ⟨ε_u, hε_u, hunstab_pair⟩ :=
    unstableSet_inter_level_eq_pair hf hX hq_mf φq hφq hi_ne hwu hws hi_all hr_qT
  let ρ : ℝ := min (min (r_q / 4) (min (ε_s / 2) (ε_u / 2)))
    (Real.sqrt (min (f q - f m) (f M - f q)))
  have hρ_pos : 0 < ρ := lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    (Real.sqrt_pos.2 (lt_min (sub_pos.2 hfmq) (sub_pos.2 hfqM)))
  have h2ρ : 2 * ρ < r_q := by
    have : ρ ≤ r_q / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hρ_εs : ρ < ε_s := by
    have : ρ ≤ ε_s / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hρ_εu : ρ < ε_u := by
    have : ρ ≤ ε_u / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hρ_sq_lt : ρ ^ 2 / 2 < min (f q - f m) (f M - f q) := by
    have hle : ρ ≤ Real.sqrt (min (f q - f m) (f M - f q)) := min_le_right _ _
    have hsq : ρ ^ 2 ≤ min (f q - f m) (f M - f q) := by
      calc ρ ^ 2 ≤ Real.sqrt (min (f q - f m) (f M - f q)) ^ 2 := sq_le_sq' (by linarith) hle
        _ = min (f q - f m) (f M - f q) :=
          Real.sq_sqrt (lt_min (sub_pos.2 hfmq) (sub_pos.2 hfqM)).le
    linarith [sq_pos_of_pos hρ_pos]
  let a : ℝ := f q - ρ ^ 2 / 2
  let b : ℝ := f q + ρ ^ 2 / 2
  have hma : f m < a := by
    have : ρ ^ 2 / 2 < f q - f m := hρ_sq_lt.trans_le (min_le_left _ _)
    dsimp only [a]; linarith
  have hbM : b < f M := by
    have : ρ ^ 2 / 2 < f M - f q := hρ_sq_lt.trans_le (min_le_right _ _)
    dsimp only [b]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith [sq_pos_of_pos hρ_pos]
  have hno_crit_lo : ∀ x, f m < f x → f x ≤ a → mfderiv (𝓡 2) 𝓘(ℝ) f x ≠ 0 := by
    intro x h1 h2 h0
    rcases hcrit_all x h0 with rfl | rfl | rfl
    · linarith
    · dsimp only [a] at h2; linarith [sq_pos_of_pos hρ_pos]
    · linarith
  have hno_crit_hi : ∀ x, b ≤ f x → f x < f M → mfderiv (𝓡 2) 𝓘(ℝ) f x ≠ 0 := by
    intro x h1 h2 h0
    rcases hcrit_all x h0 with rfl | rfl | rfl
    · linarith
    · dsimp only [b] at h1; linarith [sq_pos_of_pos hρ_pos]
    · linarith
  -- Step 3: Level circle `γ` on `L_a`, connectedness of `L_b`, and unstable/stable branch pairs.
  obtain ⟨γ, hγ_cd, hγ_per, hγ_val, hγ_surj, hγ_inj, hγ_deriv⟩ :=
    exists_level_circle_param hf hX hm_mf hm_mem.2 hmin_strict hma hno_crit_lo
  have hLb_conn : ConnectedSpace {y : S // f y = b} :=
    connectedSpace_level_of_unique_max hf hX hM_mf hM_mem.2 hmax_strict hbM hno_crit_hi
  let x_p : S := φq.toChart.symm (φq.coord.symm (ρ • Pi.single i_u (1 : ℝ)))
  let x_m : S := φq.toChart.symm (φq.coord.symm ((-ρ) • Pi.single i_u (1 : ℝ)))
  let y_p : S := φq.toChart.symm (φq.coord.symm (ρ • Pi.single i_s (1 : ℝ)))
  let y_m : S := φq.toChart.symm (φq.coord.symm ((-ρ) • Pi.single i_s (1 : ℝ)))
  have hpair_u : {x : S | x ∈ hX.flow.unstableSet q ∧ f x = a} = {x_p, x_m} :=
    hunstab_pair ρ hρ_pos h2ρ hρ_εu
  have hpair_s : {y : S | y ∈ hX.flow.stableSet q ∧ f y = b} = {y_p, y_m} :=
    stableSet_inter_level_eq_pair hf hX φq hφq hi_ne hwu hws hi_all hρ_pos h2ρ hρ_εs hr_qT
      hstab_loc
  have hxp_mem : x_p ∈ hX.flow.unstableSet q ∧ f x_p = a := by
    have : x_p ∈ ({x_p, x_m} : Set S) := Or.inl rfl
    rwa [← hpair_u] at this
  have hxm_mem : x_m ∈ hX.flow.unstableSet q ∧ f x_m = a := by
    have : x_m ∈ ({x_p, x_m} : Set S) := Or.inr rfl
    rwa [← hpair_u] at this
  have hyp_mem : y_p ∈ hX.flow.stableSet q ∧ f y_p = b := by
    have : y_p ∈ ({y_p, y_m} : Set S) := Or.inl rfl
    rwa [← hpair_s] at this
  have hym_mem : y_m ∈ hX.flow.stableSet q ∧ f y_m = b := by
    have : y_m ∈ ({y_p, y_m} : Set S) := Or.inr rfl
    rwa [← hpair_s] at this
  have hytgt : ∀ c : ℝ, |c| = ρ →
      φq.coord.symm (c • Pi.single i_s (1 : ℝ)) ∈ φq.toChart.target := fun c hc =>
    hr_qT _ ((pi_norm_lt_iff (by linarith)).2 fun i => by
      rcases hi_all i with rfl | rfl
      · simp [Pi.single_eq_of_ne hi_ne]; linarith
      · simp [Pi.single_eq_same, hc]; linarith)
  have hyp_ne_ym : y_p ≠ y_m := by
    intro h
    have heq := φq.coord.symm.injective (φq.toChart.symm.injOn
      (hytgt ρ (abs_of_pos hρ_pos)) (hytgt (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos])) h)
    have h1 := congrFun heq i_s
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    linarith
  -- Step 4: Flow transition `Φ_ab : (L_a \ {x_p, x_m}) → (L_b \ {y_p, y_m})`.
  have horbit_reg : ∀ x, f x = a → x ≠ x_p → x ≠ x_m →
      ∀ t, mfderiv (𝓡 2) 𝓘(ℝ) f (hX.flow t x) ≠ 0 := by
    intro x hfx h1 h2 t hcrit
    have hfix := hX.flow_apply_of_mfderiv_eq_zero hcrit
    have hx_eq : x = hX.flow t x := by
      have := hfix (-t)
      rwa [← hX.flow.map_add, neg_add_cancel, hX.flow.map_zero_apply] at this
    exact hno_crit_lo x (hfx ▸ hma) hfx.le (hx_eq ▸ hcrit)
  have hex_hit : ∀ x, f x = a → x ≠ x_p → x ≠ x_m →
      ∃ τ : ℝ, 0 < τ ∧ f (hX.flow (-τ) x) = b := by
    intro x hfx h1 h2
    obtain ⟨c, hc_crit, htend⟩ := hX.exists_tendsto_atBot hf x
    have hc_M : c = M := by
      rcases hcrit_all c hc_crit with rfl | rfl | rfl
      · exfalso
        have hle : f c ≥ a :=
          ge_of_tendsto (hf.contMDiff.continuous.continuousAt.tendsto.comp htend)
          (eventually_atBot.2 ⟨(0 : ℝ), fun t (ht : t ≤ 0) => by
            have := hX.antitone_flow x ht
            dsimp only at this
            rwa [hX.flow.map_zero_apply, hfx] at this⟩)
        linarith
      · exfalso
        have hmem : x ∈ ({x_p, x_m} : Set S) :=
          hpair_u ▸ ⟨Flow.mem_unstableSet.2 htend, hfx⟩
        rcases hmem with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
      · rfl
    rw [hc_M] at htend
    have htend_top : Tendsto (fun t : ℝ => f (hX.flow (-t) x)) atTop (𝓝 (f M)) :=
      (hf.contMDiff.continuous.continuousAt.tendsto.comp htend).comp tendsto_neg_atTop_atBot
    obtain ⟨T, hT⟩ := eventually_atTop.1 (htend_top.eventually (Ioi_mem_nhds hbM))
    let T₀ := max T 0
    have hT₀_ge : b < f (hX.flow (-T₀) x) := hT T₀ (le_max_left _ _)
    have hcont : ContinuousOn (fun t : ℝ => f (hX.flow (-t) x)) (Icc 0 T₀) :=
      (hf.contMDiff.continuous.comp
        (hX.flow.continuous continuous_neg continuous_const)).continuousOn
    have hmem_Icc : b ∈ Icc (f (hX.flow (-0) x)) (f (hX.flow (-T₀) x)) := by
      rw [neg_zero, hX.flow.map_zero_apply, hfx]; exact ⟨hab.le, hT₀_ge.le⟩
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc (le_max_right T 0) hcont hmem_Icc
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 fun h0 => by
      dsimp only at hτ_eq
      rw [← h0, neg_zero, hX.flow.map_zero_apply, hfx] at hτ_eq; linarith
    exact ⟨τ, hτ_pos, hτ_eq⟩
  let τ_ab : S → ℝ := fun x =>
    if h : f x = a ∧ x ≠ x_p ∧ x ≠ x_m then
      Classical.choose (hex_hit x h.1 h.2.1 h.2.2)
    else 0
  let Φ_ab : S → S := fun x => hX.flow (-τ_ab x) x
  have hΦ_val : ∀ x, f x = a → x ≠ x_p → x ≠ x_m →
      0 < τ_ab x ∧ f (Φ_ab x) = b ∧ Φ_ab x ≠ y_p ∧ Φ_ab x ≠ y_m := by
    intro x hfx h1 h2
    have hspec := Classical.choose_spec (hex_hit x hfx h1 h2)
    have hτ_eq : τ_ab x = Classical.choose (hex_hit x hfx h1 h2) := by
      simp [τ_ab, hfx, h1, h2]
    have hfb : f (Φ_ab x) = b := by dsimp only [Φ_ab]; rw [hτ_eq]; exact hspec.2
    have hnot_s : Φ_ab x ∉ hX.flow.stableSet q := by
      intro hs
      have hge := Flow.le_of_mem_stableSet_of_antitone (Flow.isInvariant_stableSet _ _ (τ_ab x) hs)
        hf.contMDiff.continuous.continuousAt (hX.antitone_flow _)
      dsimp only [Φ_ab] at hge
      rw [← hX.flow.map_add, add_neg_cancel, hX.flow.map_zero_apply, hfx] at hge
      dsimp only [a] at hge; linarith [sq_pos_of_pos hρ_pos]
    exact ⟨hτ_eq ▸ hspec.1, hfb,
      fun h => hnot_s (h ▸ hyp_mem.1), fun h => hnot_s (h ▸ hym_mem.1)⟩
  have hτ_uniq : ∀ x, f x = a → x ≠ x_p → x ≠ x_m →
      ∀ t : ℝ, f (hX.flow (-t) x) = b → t = τ_ab x := by
    intro x hfx h1 h2 t ht
    have hstrict := strictAnti_comp_flow_of_not_crit hf hX (horbit_reg x hfx h1 h2)
    have hneg := hstrict.injective (ht.trans (hΦ_val x hfx h1 h2).2.1.symm)
    linarith
  have hΦ_inj : ∀ x₁ x₂, f x₁ = a → x₁ ≠ x_p → x₁ ≠ x_m →
      f x₂ = a → x₂ ≠ x_p → x₂ ≠ x_m → Φ_ab x₁ = Φ_ab x₂ → x₁ = x₂ := by
    intro x₁ x₂ hfx₁ h11 h12 hfx₂ h21 h22 heq
    have hreg : ∀ t, mfderiv (𝓡 2) 𝓘(ℝ) f (hX.flow t (Φ_ab x₁)) ≠ 0 := fun t => by
      dsimp only [Φ_ab]; rw [← hX.flow.map_add]; exact horbit_reg x₁ hfx₁ h11 h12 _
    have hstrict := strictAnti_comp_flow_of_not_crit hf hX hreg
    have h1 : hX.flow (τ_ab x₁) (Φ_ab x₁) = x₁ := by
      dsimp only [Φ_ab]; rw [← hX.flow.map_add, add_neg_cancel, hX.flow.map_zero_apply]
    have h2 : hX.flow (τ_ab x₂) (Φ_ab x₁) = x₂ := by
      rw [heq]; dsimp only [Φ_ab]; rw [← hX.flow.map_add, add_neg_cancel, hX.flow.map_zero_apply]
    have hτeq : τ_ab x₁ = τ_ab x₂ := hstrict.injective (by rw [h1, h2, hfx₁, hfx₂])
    rw [← h1, hτeq, h2]
  have hΦ_surj : ∀ y, f y = b → y ≠ y_p → y ≠ y_m →
      ∃ x, f x = a ∧ x ≠ x_p ∧ x ≠ x_m ∧ Φ_ab x = y := by
    intro y hfy h1 h2
    obtain ⟨c, hc_crit, htend⟩ := hX.exists_tendsto_atTop hf y
    have hc_m : c = m := by
      rcases hcrit_all c hc_crit with rfl | rfl | rfl
      · rfl
      · exfalso
        have hmem : y ∈ ({y_p, y_m} : Set S) := hpair_s ▸ ⟨Flow.mem_stableSet.2 htend, hfy⟩
        rcases hmem with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
      · exfalso
        have hle : f c ≤ b :=
          le_of_tendsto (hf.contMDiff.continuous.continuousAt.tendsto.comp htend)
          (eventually_atTop.2 ⟨(0 : ℝ), fun t (ht : 0 ≤ t) => by
            have := hX.antitone_flow y ht
            dsimp only at this
            rwa [hX.flow.map_zero_apply, hfy] at this⟩)
        linarith
    rw [hc_m] at htend
    have htend_f : Tendsto (fun t : ℝ => f (hX.flow t y)) atTop (𝓝 (f m)) :=
      hf.contMDiff.continuous.continuousAt.tendsto.comp htend
    obtain ⟨T, hT⟩ := eventually_atTop.1 (htend_f.eventually (Iio_mem_nhds hma))
    let T₀ := max T 0
    have hcont : ContinuousOn (fun t : ℝ => f (hX.flow t y)) (Icc 0 T₀) :=
      (hf.contMDiff.continuous.comp
        (hX.flow.continuous continuous_id continuous_const)).continuousOn
    have hmem_Icc : a ∈ Icc (f (hX.flow T₀ y)) (f (hX.flow 0 y)) := by
      rw [hX.flow.map_zero_apply, hfy]; exact ⟨(hT T₀ (le_max_left _ _)).le, hab.le⟩
    obtain ⟨τ, _, hτ_eq⟩ := intermediate_value_Icc' (le_max_right T 0) hcont hmem_Icc
    let x := hX.flow τ y
    have hnot_u : x ∉ hX.flow.unstableSet q := by
      intro hu
      have hle := Flow.le_of_mem_unstableSet_of_antitone
        (Flow.isInvariant_unstableSet _ _ (-τ) hu) hf.contMDiff.continuous.continuousAt
        (hX.antitone_flow _)
      dsimp only [x] at hle
      rw [← hX.flow.map_add, neg_add_cancel, hX.flow.map_zero_apply, hfy] at hle
      dsimp only [b] at hle; linarith [sq_pos_of_pos hρ_pos]
    have hx1 : x ≠ x_p := fun h => hnot_u (h ▸ hxp_mem.1)
    have hx2 : x ≠ x_m := fun h => hnot_u (h ▸ hxm_mem.1)
    have hback : hX.flow (-τ) x = y := by
      dsimp only [x]; rw [← hX.flow.map_add, neg_add_cancel, hX.flow.map_zero_apply]
    have hτeq : τ = τ_ab x := hτ_uniq x hτ_eq hx1 hx2 τ (hback ▸ hfy)
    exact ⟨x, hτ_eq, hx1, hx2, by dsimp only [Φ_ab]; rw [← hτeq, hback]⟩
  have hΦ_cont_at : ∀ θ : ℝ, γ θ ≠ x_p → γ θ ≠ x_m →
      ContinuousAt (fun t => Φ_ab (γ t)) θ := by
    intro θ h1 h2
    have hτ_cont : ContinuousAt (fun t => τ_ab (γ t)) θ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hstrict := strictAnti_comp_flow_of_not_crit hf hX (horbit_reg (γ θ) (hγ_val θ) h1 h2)
      have hlt1 : f (hX.flow (-(τ_ab (γ θ) - ε)) (γ θ)) < b := by
        have := hstrict (by linarith : -τ_ab (γ θ) < -(τ_ab (γ θ) - ε))
        dsimp only at this
        rwa [(hΦ_val (γ θ) (hγ_val θ) h1 h2).2.1] at this
      have hgt2 : b < f (hX.flow (-(τ_ab (γ θ) + ε)) (γ θ)) := by
        have := hstrict (by linarith : -(τ_ab (γ θ) + ε) < -τ_ab (γ θ))
        dsimp only at this
        rwa [(hΦ_val (γ θ) (hγ_val θ) h1 h2).2.1] at this
      have hc1 : Continuous (fun t => f (hX.flow (-(τ_ab (γ θ) - ε)) (γ t))) :=
        hf.contMDiff.continuous.comp (hX.flow.continuous continuous_const hγ_cd.continuous)
      have hc2 : Continuous (fun t => f (hX.flow (-(τ_ab (γ θ) + ε)) (γ t))) :=
        hf.contMDiff.continuous.comp (hX.flow.continuous continuous_const hγ_cd.continuous)
      have hopen : IsOpen ({t | f (hX.flow (-(τ_ab (γ θ) - ε)) (γ t)) < b} ∩
          {t | b < f (hX.flow (-(τ_ab (γ θ) + ε)) (γ t))} ∩
          {t | γ t ≠ x_p} ∩ {t | γ t ≠ x_m}) :=
        (((isOpen_Iio.preimage hc1).inter (isOpen_Ioi.preimage hc2)).inter
          (isOpen_ne.preimage hγ_cd.continuous)).inter (isOpen_ne.preimage hγ_cd.continuous)
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.isOpen_iff.1 hopen θ ⟨⟨⟨hlt1, hgt2⟩, h1⟩, h2⟩
      refine ⟨δ, hδ_pos, fun t ht => ?_⟩
      obtain ⟨⟨⟨hl, hg⟩, ht1⟩, ht2⟩ := hδ ht
      simp only [mem_ofPred_eq] at hl hg
      have hst := strictAnti_comp_flow_of_not_crit hf hX (horbit_reg (γ t) (hγ_val t) ht1 ht2)
      have hfb := (hΦ_val (γ t) (hγ_val t) ht1 ht2).2.1
      have hlb : τ_ab (γ θ) - ε < τ_ab (γ t) := by
        by_contra hle; push Not at hle
        have := hst.antitone (by linarith : -(τ_ab (γ θ) - ε) ≤ -τ_ab (γ t))
        dsimp only [Φ_ab] at hfb; linarith
      have hub : τ_ab (γ t) < τ_ab (γ θ) + ε := by
        by_contra hge; push Not at hge
        have := hst.antitone (by linarith : -τ_ab (γ t) ≤ -(τ_ab (γ θ) + ε))
        dsimp only [Φ_ab] at hfb; linarith
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact (hX.flow.continuous continuous_fst continuous_snd).continuousAt.comp
      (hτ_cont.neg.prodMk hγ_cd.continuous.continuousAt)
  -- Step 5: Pick `θ₁ < θ₂ < θ₁ + 2π` with `s'(θ₁) > 0, s'(θ₂) < 0` and take limits.
  let s_fun : ℝ → ℝ := fun θ => φq.coord (φq.toChart (γ θ)) i_s
  obtain ⟨α_p, hα_p⟩ := hγ_surj x_p hxp_mem.2
  obtain ⟨α_m, hα_m⟩ := hγ_surj x_m hxm_mem.2
  have hprod_neg : deriv s_fun α_p * deriv s_fun α_m < 0 :=
    deriv_stable_mul_neg_of_orientable o hf hX φq hφq hi_ne hwu hws hi_all hρ_pos h2ρ hr_qT
      hγ_cd hγ_val (fun θ => hno_crit_lo (γ θ) (hγ_val θ ▸ hma) (hγ_val θ).le)
      hγ_deriv hα_p hα_m
  have hγ_per_int : ∀ (k : ℤ) (θ : ℝ), γ (θ + k * (2 * Real.pi)) = γ θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      rw [show θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi by
        push_cast; ring, hγ_per, ih]
    | pred n ih =>
      intro θ
      have := ih (θ - 2 * Real.pi)
      rw [show θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ - 2 * Real.pi) + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, this]
      have h := hγ_per (θ - 2 * Real.pi)
      rw [sub_add_cancel] at h
      exact h.symm
  have hderiv_per :
      ∀ (k : ℤ) (θ : ℝ), deriv s_fun (θ + k * (2 * Real.pi)) = deriv s_fun θ := by
    intro k θ
    have heq : (fun t => s_fun (t + k * (2 * Real.pi))) = s_fun := funext fun t => by
      simp [s_fun, hγ_per_int]
    have h1 := deriv_comp_add_const (f := s_fun) (k * (2 * Real.pi)) θ
    rw [heq] at h1; exact h1.symm
  obtain ⟨θ₁, θ₂, hθ₁₂, hθ₂_lt, hθ_cases, hd₁_pos, hd₂_neg⟩ :
      ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi ∧
        ((γ θ₁ = x_p ∧ γ θ₂ = x_m) ∨ (γ θ₁ = x_m ∧ γ θ₂ = x_p)) ∧
        0 < deriv s_fun θ₁ ∧ deriv s_fun θ₂ < 0 := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hshift : ∀ a₀ b₀ : ℝ, γ a₀ ≠ γ b₀ →
        ∃ b₁ : ℝ, a₀ < b₁ ∧ b₁ < a₀ + 2 * Real.pi ∧
          ∃ k : ℤ, b₁ = b₀ + k * (2 * Real.pi) := by
      intro a₀ b₀ hne
      let k : ℤ := ⌊(a₀ - b₀) / (2 * Real.pi)⌋ + 1
      let b₁ : ℝ := b₀ + k * (2 * Real.pi)
      have h1 : (a₀ - b₀) / (2 * Real.pi) < (k : ℝ) := by
        dsimp only [k]; push_cast; exact Int.lt_floor_add_one _
      have h2 : (k : ℝ) - 1 ≤ (a₀ - b₀) / (2 * Real.pi) := by
        dsimp only [k]; push_cast; simp [Int.floor_le]
      have hlt1 : a₀ < b₁ := by
        have := (div_lt_iff₀ h2pi_pos).1 h1; dsimp only [b₁]; linarith
      have hle2 : b₁ ≤ a₀ + 2 * Real.pi := by
        have := (le_div_iff₀ h2pi_pos).1 h2; dsimp only [b₁]; linarith
      have hlt2 : b₁ < a₀ + 2 * Real.pi := lt_of_le_of_ne hle2 fun heq => by
        apply hne
        have : γ (b₀ + (k - 1 : ℤ) * (2 * Real.pi)) = γ a₀ := by
          have : b₀ + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) = a₀ := by
            push_cast; dsimp only [b₁] at heq; linarith
          rw [this]
        rw [hγ_per_int] at this; exact this.symm
      exact ⟨b₁, hlt1, hlt2, k, rfl⟩
    have hxp_ne_xm : x_p ≠ x_m := by
      intro h
      have hxtgt : ∀ c : ℝ, |c| = ρ →
          φq.coord.symm (c • Pi.single i_u (1 : ℝ)) ∈ φq.toChart.target := fun c hc =>
        hr_qT _ ((pi_norm_lt_iff (by linarith)).2 fun i => by
          rcases hi_all i with rfl | rfl
          · simp [Pi.single_eq_same, hc]; linarith
          · simp [Pi.single_eq_of_ne hi_ne.symm]; linarith)
      have heq := φq.coord.symm.injective (φq.toChart.symm.injOn
        (hxtgt ρ (abs_of_pos hρ_pos)) (hxtgt (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos])) h)
      have h1 := congrFun heq i_u
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
      linarith
    have hdp_ne : deriv s_fun α_p ≠ 0 := fun h => by
      rw [h, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    rcases lt_or_gt_of_ne hdp_ne
      with hneg | hpos
    · have hm_pos : 0 < deriv s_fun α_m := by nlinarith only [hprod_neg, hneg]
      obtain ⟨θ₂, h1, h2, k, rfl⟩ :=
        hshift α_m α_p (by rw [hα_m, hα_p]; exact hxp_ne_xm.symm)
      exact ⟨α_m, α_p + k * (2 * Real.pi), h1, h2,
        Or.inr ⟨hα_m, by rw [hγ_per_int, hα_p]⟩, hm_pos, by rw [hderiv_per]; exact hneg⟩
    · have hm_neg : deriv s_fun α_m < 0 := by nlinarith only [hprod_neg, hpos]
      obtain ⟨θ₂, h1, h2, k, rfl⟩ :=
        hshift α_p α_m (by rw [hα_p, hα_m]; exact hxp_ne_xm)
      exact ⟨α_p, α_m + k * (2 * Real.pi), h1, h2,
        Or.inl ⟨hα_p, by rw [hγ_per_int, hα_m]⟩, hpos, by rw [hderiv_per]; exact hm_neg⟩
  -- Helper: endpoint limit of `Φ_ab ∘ γ` at any crossing `θ₀` with known sign of `s_fun`.
  have hlim_end : ∀ (θ₀ σ : ℝ) (l : Filter ℝ), l ≤ 𝓝[≠] θ₀ →
      (σ = 1 ∨ σ = -1) → (γ θ₀ = x_p ∨ γ θ₀ = x_m) →
      (∀ᶠ θ in l, 0 < σ * s_fun θ) →
      (∀ᶠ θ in l, γ θ ≠ x_p ∧ γ θ ≠ x_m) →
      Tendsto (fun θ => Φ_ab (γ θ)) l
        (𝓝 (φq.toChart.symm (φq.coord.symm ((σ * ρ) • Pi.single i_s (1 : ℝ))))) := by
    intro θ₀ σ l hl hσ hγ0 hs_sign hne_x
    have hxtgt : ∀ c : ℝ, |c| = ρ →
        φq.coord.symm (c • Pi.single i_u (1 : ℝ)) ∈ φq.toChart.target := fun c hc =>
      hr_qT _ ((pi_norm_lt_iff (by linarith)).2 fun i => by
        rcases hi_all i with rfl | rfl
        · simp [Pi.single_eq_same, hc]; linarith
        · simp [Pi.single_eq_of_ne hi_ne.symm]; linarith)
    have hγ0_src : γ θ₀ ∈ φq.toChart.source := by
      rcases hγ0 with h | h <;> rw [h]
      · exact φq.toChart.map_target (hxtgt ρ (abs_of_pos hρ_pos))
      · exact φq.toChart.map_target (hxtgt (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos]))
    have hs0 : s_fun θ₀ = 0 := by
      rcases hγ0 with h | h <;> dsimp only [s_fun] <;> rw [h]
      · rw [φq.toChart.right_inv (hxtgt ρ (abs_of_pos hρ_pos)), LinearEquiv.apply_symm_apply]
        simp [Pi.single_eq_of_ne hi_ne.symm]
      · rw [φq.toChart.right_inv (hxtgt (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos])),
          LinearEquiv.apply_symm_apply]
        simp [Pi.single_eq_of_ne hi_ne.symm]
    let u_fun : ℝ → ℝ := fun θ => φq.coord (φq.toChart (γ θ)) i_u
    have hu0_abs : |u_fun θ₀| = ρ := by
      rcases hγ0 with h | h <;> dsimp only [u_fun] <;> rw [h]
      · rw [φq.toChart.right_inv (hxtgt ρ (abs_of_pos hρ_pos)), LinearEquiv.apply_symm_apply]
        simp [Pi.single_eq_same, abs_of_pos hρ_pos]
      · rw [φq.toChart.right_inv (hxtgt (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos])),
          LinearEquiv.apply_symm_apply]
        simp [Pi.single_eq_same, abs_of_pos hρ_pos]
    have hcont_c : ContinuousAt (fun θ => φq.coord (φq.toChart (γ θ))) θ₀ :=
      (φq.coord.toLinearMap.continuous_of_finiteDimensional.continuousAt).comp
        ((φq.toChart.continuousOn.continuousAt (φq.toChart.open_source.mem_nhds hγ0_src)).comp
          hγ_cd.continuous.continuousAt)
    have hu_t : Tendsto u_fun l (𝓝 (u_fun θ₀)) :=
      ((continuous_apply i_u).continuousAt.tendsto.comp hcont_c.tendsto).mono_left
        (hl.trans nhdsWithin_le_nhds)
    have hs_t : Tendsto s_fun l (𝓝 0) := by
      rw [← hs0]
      exact ((continuous_apply i_s).continuousAt.tendsto.comp hcont_c.tendsto).mono_left
        (hl.trans nhdsWithin_le_nhds)
    have hev_src : ∀ᶠ θ in l, γ θ ∈ φq.toChart.source :=
      (hγ_cd.continuous.continuousAt.eventually
        (φq.toChart.open_source.mem_nhds hγ0_src)).filter_mono
        (hl.trans nhdsWithin_le_nhds)
    have hev_slt : ∀ᶠ θ in l, |s_fun θ| < ρ / 2 :=
      (continuous_abs.continuousAt.tendsto.comp hs_t).eventually (by
        rw [abs_zero]; exact Iio_mem_nhds (half_pos hρ_pos))
    have hcoord_t : Tendsto (fun θ =>
        ((|s_fun θ| / |u_fun θ|) * u_fun θ) • Pi.single i_u (1 : ℝ) +
          (σ * |u_fun θ|) • Pi.single i_s (1 : ℝ))
        l (𝓝 ((σ * ρ) • Pi.single i_s (1 : ℝ))) := by
      have h1 : Tendsto (fun θ => (|s_fun θ| / |u_fun θ|) * u_fun θ) l (𝓝 0) := by
        have := ((continuous_abs.continuousAt.tendsto.comp hs_t).div
          (continuous_abs.continuousAt.tendsto.comp hu_t)
          (by rw [hu0_abs]; exact hρ_pos.ne')).mul hu_t
        simpa [hu0_abs] using this
      have h2 : Tendsto (fun θ => σ * |u_fun θ|) l (𝓝 (σ * ρ)) := by
        simpa [hu0_abs] using tendsto_const_nhds.mul (continuous_abs.continuousAt.tendsto.comp hu_t)
      simpa [zero_smul, zero_add] using (h1.smul_const (Pi.single i_u (1 : ℝ))).add
        (h2.smul_const (Pi.single i_s (1 : ℝ)))
    have htarget_lim :
        φq.coord.symm ((σ * ρ) • Pi.single i_s (1 : ℝ)) ∈ φq.toChart.target :=
      hytgt (σ * ρ) (by rcases hσ with rfl | rfl <;> simp [abs_of_pos hρ_pos])
    have hsym_cont : ContinuousAt (fun z => φq.toChart.symm (φq.coord.symm z))
        ((σ * ρ) • Pi.single i_s (1 : ℝ)) :=
      (φq.toChart.continuousOn_symm.continuousAt
        (φq.toChart.open_target.mem_nhds htarget_lim)).comp
        φq.coord.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt
    refine (hsym_cont.tendsto.comp hcoord_t).congr' ?_
    filter_upwards [hev_src, hev_slt, hs_sign, hne_x] with θ hsrc hslt hss hne
    have hs_ne : s_fun θ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hss; exact lt_irrefl 0 hss
    have hhyp := hyperbola_hit_level hX φq hφq hi_ne hwu hws hi_all hρ_pos h2ρ hr_qT hsrc
      (hγ_val θ) hs_ne hslt
    have hτeq : Real.log (|u_fun θ| / |s_fun θ|) = τ_ab (γ θ) :=
      hτ_uniq (γ θ) (hγ_val θ) hne.1 hne.2 _ hhyp.2.1
    have hs_sign_eq : (|u_fun θ| / |s_fun θ|) * s_fun θ = σ * |u_fun θ| := by
      rcases hσ with rfl | rfl
      · have hspos : 0 < s_fun θ := by linarith only [hss]
        rw [abs_of_pos hspos, one_mul, div_mul_cancel₀ _ hspos.ne']
      · have hsneg : s_fun θ < 0 := by linarith only [hss]
        rw [abs_of_neg hsneg]; field_simp [hsneg.ne]
    change φq.toChart.symm (φq.coord.symm
      (((|s_fun θ| / |u_fun θ|) * u_fun θ) • Pi.single i_u (1 : ℝ) +
        (σ * |u_fun θ|) • Pi.single i_s (1 : ℝ))) = Φ_ab (γ θ)
    dsimp only [Φ_ab]
    rw [← hτeq, hhyp.2.2, hs_sign_eq]
  -- Helper: non-crossing on `(θ₁, θ₂)` and `(θ₂, θ₁ + 2π)`.
  have hno_cross : ∀ θ, θ ∈ Ioo θ₁ θ₂ ∨ θ ∈ Ioo θ₂ (θ₁ + 2 * Real.pi) →
      γ θ ≠ x_p ∧ γ θ ≠ x_m := by
    intro θ hθ
    have hneq : ∀ α, (α = θ₁ ∨ α = θ₂) → γ θ ≠ γ α := by
      intro α hα heq
      obtain ⟨k, hk⟩ := hγ_inj θ α heq
      have hpi : 0 < 2 * Real.pi := by positivity
      have hno_int : ∀ m : ℤ, (0 : ℝ) < (m : ℝ) * (2 * Real.pi) →
          (m : ℝ) * (2 * Real.pi) < 2 * Real.pi → False := fun m h1 h2 => by
        have hm1 : 0 < m := by
          have : (0 : ℝ) < m := pos_of_mul_pos_left h1 hpi.le
          exact_mod_cast this
        have hm2 : m < 1 := by
          have : (m : ℝ) < 1 := by nlinarith only [h2, hpi]
          exact_mod_cast this
        omega
      rcases hα with rfl | rfl <;> rcases hθ with h | h
      · exact hno_int k (by linarith [h.1, hk]) (by linarith [h.2, hθ₂_lt, hk])
      · exact hno_int k (by linarith [h.1, hθ₁₂, hk]) (by linarith [h.2, hk])
      · exact hno_int (-k) (by push_cast; linarith [h.2, hk])
          (by push_cast; linarith [h.1, hθ₂_lt, hk])
      · exact hno_int k (by linarith [h.1, hk]) (by linarith [h.2, hθ₁₂, hk])
    rcases hθ_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hneq θ₁ (Or.inl rfl), h2 ▸ hneq θ₂ (Or.inr rfl)⟩
    · exact ⟨h2 ▸ hneq θ₂ (Or.inr rfl), h1 ▸ hneq θ₁ (Or.inl rfl)⟩
  -- Differentiability of `s_fun` at crossing points.
  have hs_diff_at : ∀ θ₀, (γ θ₀ = x_p ∨ γ θ₀ = x_m) →
      s_fun θ₀ = 0 ∧ DifferentiableAt ℝ s_fun θ₀ := by
    intro θ₀ hγ0
    have hxtgt : ∀ c : ℝ, |c| = ρ →
        φq.coord.symm (c • Pi.single i_u (1 : ℝ)) ∈ φq.toChart.target := fun c hc =>
      hr_qT _ ((pi_norm_lt_iff (by linarith)).2 fun i => by
        rcases hi_all i with rfl | rfl
        · simp [Pi.single_eq_same, hc]; linarith
        · simp [Pi.single_eq_of_ne hi_ne.symm]; linarith)
    have hsrc : γ θ₀ ∈ φq.toChart.source := by
      rcases hγ0 with h | h <;> rw [h]
      · exact φq.toChart.map_target (hxtgt ρ (abs_of_pos hρ_pos))
      · exact φq.toChart.map_target (hxtgt (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos]))
    refine ⟨?_, ?_⟩
    · rcases hγ0 with h | h <;> dsimp only [s_fun] <;> rw [h]
      · rw [φq.toChart.right_inv (hxtgt ρ (abs_of_pos hρ_pos)), LinearEquiv.apply_symm_apply]
        simp [Pi.single_eq_of_ne hi_ne.symm]
      · rw [φq.toChart.right_inv (hxtgt (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos])),
          LinearEquiv.apply_symm_apply]
        simp [Pi.single_eq_of_ne hi_ne.symm]
    · have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φq.toChart (γ θ₀) :=
        (contMDiffOn_of_mem_maximalAtlas φq.mem_maximalAtlas).contMDiffAt
          (φq.toChart.open_source.mem_nhds hsrc)
      have h2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ s_fun θ₀ :=
        ((ContinuousLinearMap.proj (R := ℝ) i_s).comp
          φq.coord.toContinuousLinearEquiv.toContinuousLinearMap
          ).contDiff.contMDiff.contMDiffAt.comp
          θ₀ (h1.comp θ₀ (hγ_cd θ₀))
      exact (h2.mdifferentiableAt (by simp)).differentiableAt
  have hγθ₁ : γ θ₁ = x_p ∨ γ θ₁ = x_m := hθ_cases.imp And.left And.left
  have hγθ₂ : γ θ₂ = x_p ∨ γ θ₂ = x_m := (hθ_cases.imp And.right And.right).symm
  have hγθ₃ : γ (θ₁ + 2 * Real.pi) = x_p ∨ γ (θ₁ + 2 * Real.pi) = x_m := by
    rw [hγ_per]; exact hγθ₁
  -- Step 6: Build continuous maps `F₁`, `F₂` from the two arcs into `L_b`.
  let F₁ : Icc θ₁ θ₂ → {y : S // f y = b} := fun t =>
    if h : t.1 = θ₁ ∨ t.1 = θ₂ then ⟨y_p, hyp_mem.2⟩
    else ⟨Φ_ab (γ t.1), by
      have ht : t.1 ∈ Ioo θ₁ θ₂ :=
        ⟨lt_of_le_of_ne t.2.1 (fun heq => h (Or.inl heq.symm)),
          lt_of_le_of_ne t.2.2 (fun heq => h (Or.inr heq))⟩
      have hne := hno_cross t.1 (Or.inl ht)
      exact (hΦ_val (γ t.1) (hγ_val t.1) hne.1 hne.2).2.1⟩
  let F₂ : Icc θ₂ (θ₁ + 2 * Real.pi) → {y : S // f y = b} := fun t =>
    if h : t.1 = θ₂ ∨ t.1 = θ₁ + 2 * Real.pi then ⟨y_m, hym_mem.2⟩
    else ⟨Φ_ab (γ t.1), by
      have ht : t.1 ∈ Ioo θ₂ (θ₁ + 2 * Real.pi) :=
        ⟨lt_of_le_of_ne t.2.1 (fun heq => h (Or.inl heq.symm)),
          lt_of_le_of_ne t.2.2 (fun heq => h (Or.inr heq))⟩
      have hne := hno_cross t.1 (Or.inr ht)
      exact (hΦ_val (γ t.1) (hγ_val t.1) hne.1 hne.2).2.1⟩
  have hF₁_cont : Continuous F₁ := by
    rw [continuous_iff_continuousAt]
    intro ⟨t, ht⟩
    rw [ContinuousAt, tendsto_subtype_rng]
    by_cases h1 : t = θ₁
    · subst h1
      have hval : (F₁ ⟨t, ht⟩ : S) = y_p := by simp [F₁]
      rw [hval]
      have hlim := hlim_end t 1 (𝓝[>] t) (nhdsWithin_mono t fun _ hx => ne_of_gt hx) (Or.inl rfl)
        hγθ₁ (by
          have hsd := hs_diff_at t hγθ₁
          simpa [one_mul] using eventually_sign_of_hasDerivAt_zero
            (nhdsWithin_mono t fun _ hx => ne_of_gt hx) hsd.1 hsd.2.hasDerivAt
            (α := 1) (β := 1) (eventually_nhdsWithin_of_forall fun s hs => by
              simp only [mem_Ioi] at hs; linarith) (by linarith))
        (eventually_nhdsWithin_iff.2
          (Filter.Eventually.mono (Iio_mem_nhds hθ₁₂) fun s hs hgt =>
            hno_cross s (Or.inl ⟨hgt, hs⟩)))
      simp only [one_mul] at hlim
      have hmap : Tendsto (Subtype.val : Icc t θ₂ → ℝ) (𝓝 ⟨t, ht⟩) (𝓝[≥] t) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          continuous_subtype_val.continuousAt (Filter.Eventually.of_forall fun u => u.2.1)
      have hsub : Filter.map (fun u : Icc t θ₂ => (F₁ u : S)) (𝓝 ⟨t, ht⟩) ≤
          Filter.map (fun s => if s = t then y_p else Φ_ab (γ s)) (𝓝[≥] t) := by
        refine le_trans ?_ (Filter.map_mono hmap)
        rw [Filter.map_map]
        refine le_of_eq (Filter.map_congr ?_)
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (Iio_mem_nhds hθ₁₂)] with u hu
        dsimp only [Function.comp_apply, F₁]
        by_cases hu1 : u.1 = t
        · simp [hu1]
        · have hu2 : u.1 ≠ θ₂ := ne_of_lt hu
          simp [hu1, hu2]
      refine hsub.trans ?_
      have hIci : Ici t = Ioi t ∪ {t} := by ext x; simp [le_iff_lt_or_eq, or_comm]
      rw [hIci, nhdsWithin_union, nhdsWithin_singleton, Filter.map_sup]
      refine sup_le ?_ (by simp)
      exact hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => by
        simp only [mem_Ioi] at hs; simp [ne_of_gt hs])
    · by_cases h2 : t = θ₂
      · subst h2
        have hval : (F₁ ⟨t, ht⟩ : S) = y_p := by simp [F₁]
        rw [hval]
        have hlim := hlim_end t 1 (𝓝[<] t) (nhdsWithin_mono t fun _ hx => ne_of_lt hx)
          (Or.inl rfl) hγθ₂ (by
            have hsd := hs_diff_at t hγθ₂
            simpa using eventually_sign_of_hasDerivAt_zero
              (nhdsWithin_mono t fun _ hx => ne_of_lt hx) hsd.1 hsd.2.hasDerivAt
              (α := -1) (β := -1) (eventually_nhdsWithin_of_forall fun s hs => by
                simp only [mem_Iio] at hs; linarith) (by linarith))
          (eventually_nhdsWithin_iff.2
            (Filter.Eventually.mono (Ioi_mem_nhds hθ₁₂) fun s hs hlt =>
              hno_cross s (Or.inl ⟨hs, hlt⟩)))
        simp only [one_mul] at hlim
        have hmap : Tendsto (Subtype.val : Icc θ₁ t → ℝ) (𝓝 ⟨t, ht⟩) (𝓝[≤] t) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            continuous_subtype_val.continuousAt (Filter.Eventually.of_forall fun u => u.2.2)
        have hsub : Filter.map (fun u : Icc θ₁ t => (F₁ u : S)) (𝓝 ⟨t, ht⟩) ≤
            Filter.map (fun s => if s = t then y_p else Φ_ab (γ s)) (𝓝[≤] t) := by
          refine le_trans ?_ (Filter.map_mono hmap)
          rw [Filter.map_map]
          refine le_of_eq (Filter.map_congr ?_)
          filter_upwards [continuous_subtype_val.continuousAt.eventually
            (Ioi_mem_nhds hθ₁₂)] with u hu
          dsimp only [Function.comp_apply, F₁]
          by_cases hu2 : u.1 = t
          · simp [hu2]
          · have hu1 : u.1 ≠ θ₁ := ne_of_gt hu
            simp [hu1, hu2]
        refine hsub.trans ?_
        have hIic : Iic t = Iio t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
        rw [hIic, nhdsWithin_union, nhdsWithin_singleton, Filter.map_sup]
        refine sup_le ?_ (by simp)
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => by
          simp only [mem_Iio] at hs; simp [ne_of_lt hs])
      · have hmem : t ∈ Ioo θ₁ θ₂ :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
        have hne := hno_cross t (Or.inl hmem)
        have hc : ContinuousAt (fun u : Icc θ₁ θ₂ => Φ_ab (γ u.1)) ⟨t, ht⟩ :=
          ContinuousAt.comp (g := fun s => Φ_ab (γ s)) (hΦ_cont_at t hne.1 hne.2)
            continuous_subtype_val.continuousAt
        have hev : (fun u : Icc θ₁ θ₂ => (F₁ u : S)) =ᶠ[𝓝 ⟨t, ht⟩]
            fun u => Φ_ab (γ u.1) := by
          filter_upwards [continuous_subtype_val.continuousAt.eventually
            (isOpen_Ioo.mem_nhds hmem)] with u hu
          simp [F₁, ne_of_gt hu.1, ne_of_lt hu.2]
        have hval : (F₁ ⟨t, ht⟩ : S) = Φ_ab (γ t) := by simp [F₁, h1, h2]
        rw [hval]
        exact hc.tendsto.congr' hev.symm
  have hF₂_cont : Continuous F₂ := by
    rw [continuous_iff_continuousAt]
    intro ⟨t, ht⟩
    rw [ContinuousAt, tendsto_subtype_rng]
    by_cases h1 : t = θ₂
    · subst h1
      have hval : (F₂ ⟨t, ht⟩ : S) = y_m := by simp [F₂]
      rw [hval]
      have hlim := hlim_end t (-1) (𝓝[>] t) (nhdsWithin_mono t fun _ hx => ne_of_gt hx)
        (Or.inr rfl) hγθ₂ (by
          have hsd := hs_diff_at t hγθ₂
          simpa using eventually_sign_of_hasDerivAt_zero
            (nhdsWithin_mono t fun _ hx => ne_of_gt hx) hsd.1 hsd.2.hasDerivAt
            (α := 1) (β := -1) (eventually_nhdsWithin_of_forall fun s hs => by
              simp only [mem_Ioi] at hs; linarith) (by linarith))
        (eventually_nhdsWithin_iff.2
          (Filter.Eventually.mono (Iio_mem_nhds hθ₂_lt) fun s hs hgt =>
            hno_cross s (Or.inr ⟨hgt, hs⟩)))
      simp only [neg_one_mul] at hlim
      have hmap : Tendsto (Subtype.val : Icc t (θ₁ + 2 * Real.pi) → ℝ)
          (𝓝 ⟨t, ht⟩) (𝓝[≥] t) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          continuous_subtype_val.continuousAt (Filter.Eventually.of_forall fun u => u.2.1)
      have hsub :
          Filter.map (fun u : Icc t (θ₁ + 2 * Real.pi) => (F₂ u : S)) (𝓝 ⟨t, ht⟩) ≤
          Filter.map (fun s => if s = t then y_m else Φ_ab (γ s)) (𝓝[≥] t) := by
        refine le_trans ?_ (Filter.map_mono hmap)
        rw [Filter.map_map]
        refine le_of_eq (Filter.map_congr ?_)
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (Iio_mem_nhds hθ₂_lt)] with u hu
        dsimp only [Function.comp_apply, F₂]
        by_cases hu1 : u.1 = t
        · simp [hu1]
        · have hu2 : u.1 ≠ θ₁ + 2 * Real.pi := ne_of_lt hu
          simp [hu1, hu2]
      refine hsub.trans ?_
      have hIci : Ici t = Ioi t ∪ {t} := by ext x; simp [le_iff_lt_or_eq, or_comm]
      rw [hIci, nhdsWithin_union, nhdsWithin_singleton, Filter.map_sup]
      refine sup_le ?_ (by simp)
      exact hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => by
        simp only [mem_Ioi] at hs; simp [ne_of_gt hs])
    · by_cases h2 : t = θ₁ + 2 * Real.pi
      · subst h2
        have hval : (F₂ ⟨θ₁ + 2 * Real.pi, ht⟩ : S) = y_m := by simp [F₂]
        rw [hval]
        have hd3 : 0 < deriv s_fun (θ₁ + 2 * Real.pi) := by
          have := hderiv_per 1 θ₁
          simp only [Int.cast_one, one_mul] at this
          rwa [this]
        have hlim := hlim_end (θ₁ + 2 * Real.pi) (-1) (𝓝[<] (θ₁ + 2 * Real.pi))
          (nhdsWithin_mono _ fun _ hx => ne_of_lt hx) (Or.inr rfl) hγθ₃ (by
            have hsd := hs_diff_at (θ₁ + 2 * Real.pi) hγθ₃
            simpa using eventually_sign_of_hasDerivAt_zero
              (nhdsWithin_mono _ fun _ hx => ne_of_lt hx) hsd.1 hsd.2.hasDerivAt
              (α := -1) (β := 1) (eventually_nhdsWithin_of_forall fun s hs => by
                simp only [mem_Iio] at hs; linarith) (by linarith))
          (eventually_nhdsWithin_iff.2
            (Filter.Eventually.mono (Ioi_mem_nhds hθ₂_lt) fun s hs hlt =>
              hno_cross s (Or.inr ⟨hs, hlt⟩)))
        simp only [neg_one_mul] at hlim
        have hmap : Tendsto (Subtype.val : Icc θ₂ (θ₁ + 2 * Real.pi) → ℝ)
            (𝓝 ⟨θ₁ + 2 * Real.pi, ht⟩) (𝓝[≤] (θ₁ + 2 * Real.pi)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            continuous_subtype_val.continuousAt (Filter.Eventually.of_forall fun u => u.2.2)
        have hsub : Filter.map (fun u : Icc θ₂ (θ₁ + 2 * Real.pi) => (F₂ u : S))
              (𝓝 ⟨θ₁ + 2 * Real.pi, ht⟩) ≤
            Filter.map (fun s => if s = θ₁ + 2 * Real.pi then y_m else Φ_ab (γ s))
              (𝓝[≤] (θ₁ + 2 * Real.pi)) := by
          refine le_trans ?_ (Filter.map_mono hmap)
          rw [Filter.map_map]
          refine le_of_eq (Filter.map_congr ?_)
          filter_upwards [continuous_subtype_val.continuousAt.eventually
            (Ioi_mem_nhds hθ₂_lt)] with u hu
          dsimp only [Function.comp_apply, F₂]
          by_cases hu2 : u.1 = θ₁ + 2 * Real.pi
          · simp [hu2]
          · have hu1 : u.1 ≠ θ₂ := ne_of_gt hu
            simp [hu1, hu2]
        refine hsub.trans ?_
        have hIic : Iic (θ₁ + 2 * Real.pi) = Iio (θ₁ + 2 * Real.pi) ∪ {θ₁ + 2 * Real.pi} := by
          ext x; simp [le_iff_lt_or_eq]
        rw [hIic, nhdsWithin_union, nhdsWithin_singleton, Filter.map_sup]
        refine sup_le ?_ (by simp)
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => by
          simp only [mem_Iio] at hs; simp [ne_of_lt hs])
      · have hmem : t ∈ Ioo θ₂ (θ₁ + 2 * Real.pi) :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
        have hne := hno_cross t (Or.inr hmem)
        have hc : ContinuousAt
            (fun u : Icc θ₂ (θ₁ + 2 * Real.pi) => Φ_ab (γ u.1)) ⟨t, ht⟩ :=
          ContinuousAt.comp (g := fun s => Φ_ab (γ s)) (hΦ_cont_at t hne.1 hne.2)
            continuous_subtype_val.continuousAt
        have hev : (fun u : Icc θ₂ (θ₁ + 2 * Real.pi) => (F₂ u : S)) =ᶠ[𝓝 ⟨t, ht⟩]
            fun u => Φ_ab (γ u.1) := by
          filter_upwards [continuous_subtype_val.continuousAt.eventually
            (isOpen_Ioo.mem_nhds hmem)] with u hu
          simp [F₂, ne_of_gt hu.1, ne_of_lt hu.2]
        have hval : (F₂ ⟨t, ht⟩ : S) = Φ_ab (γ t) := by simp [F₂, h1, h2]
        rw [hval]
        exact hc.tendsto.congr' hev.symm
  -- Step 7: `range F₁` and `range F₂` partition `L_b` into two nonempty closed sets.
  let K₁ : Set {y : S // f y = b} := range F₁
  let K₂ : Set {y : S // f y = b} := range F₂
  have hK₁_closed : IsClosed K₁ :=
    (isCompact_range hF₁_cont).isClosed
  have hK₂_closed : IsClosed K₂ :=
    (isCompact_range hF₂_cont).isClosed
  have hK₁_ne : K₁.Nonempty :=
    ⟨F₁ ⟨θ₁, ⟨le_rfl, hθ₁₂.le⟩⟩, mem_range_self _⟩
  have hK₂_ne : K₂.Nonempty :=
    ⟨F₂ ⟨θ₂, ⟨le_rfl, hθ₂_lt.le⟩⟩, mem_range_self _⟩
  have hcover : K₁ ∪ K₂ = univ := by
    refine eq_univ_of_forall fun ⟨y, hy⟩ => ?_
    by_cases h1 : y = y_p
    · left; subst h1
      exact ⟨⟨θ₁, ⟨le_rfl, hθ₁₂.le⟩⟩, Subtype.ext (by simp [F₁])⟩
    · by_cases h2 : y = y_m
      · right; subst h2
        exact ⟨⟨θ₂, ⟨le_rfl, hθ₂_lt.le⟩⟩, Subtype.ext (by simp [F₂])⟩
      · obtain ⟨x, hfx, hx1, hx2, hΦx⟩ := hΦ_surj y hy h1 h2
        obtain ⟨θ₀, hθ₀⟩ := hγ_surj x hfx
        have h2pi : 0 < 2 * Real.pi := by positivity
        let k : ℤ := ⌊(θ₀ - θ₁) / (2 * Real.pi)⌋
        let θ : ℝ := θ₀ - k * (2 * Real.pi)
        have hγθ : γ θ = x := by
          have := hγ_per_int (-k) θ₀
          rw [show θ₀ + (-k : ℤ) * (2 * Real.pi) = θ by
            dsimp only [θ]; push_cast; ring] at this
          rw [this, hθ₀]
        have hθ_ge : θ₁ ≤ θ := by
          have := (le_div_iff₀ h2pi).1 (Int.floor_le ((θ₀ - θ₁) / (2 * Real.pi)))
          dsimp only [θ, k]; linarith
        have hθ_lt : θ < θ₁ + 2 * Real.pi := by
          have := (div_lt_iff₀ h2pi).1 (Int.lt_floor_add_one ((θ₀ - θ₁) / (2 * Real.pi)))
          dsimp only [θ, k]; linarith
        have hne1 : θ ≠ θ₁ := fun h => by
          rcases hγθ₁ with hp | hm
          · exact hx1 (by rw [← hγθ, h, hp])
          · exact hx2 (by rw [← hγθ, h, hm])
        have hne2 : θ ≠ θ₂ := fun h => by
          rcases hγθ₂ with hp | hm
          · exact hx1 (by rw [← hγθ, h, hp])
          · exact hx2 (by rw [← hγθ, h, hm])
        rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · left
          refine ⟨⟨θ, ⟨hθ_ge, hlt2.le⟩⟩, Subtype.ext ?_⟩
          simp [F₁, hne1, hne2, hγθ, hΦx]
        · right
          refine ⟨⟨θ, ⟨hgt2.le, hθ_lt.le⟩⟩, Subtype.ext ?_⟩
          simp [F₂, hne2, ne_of_lt hθ_lt, hγθ, hΦx]
  have hdisj : Disjoint K₁ K₂ := by
    rw [disjoint_left]
    rintro ⟨y, hy⟩ ⟨⟨t₁, ht₁⟩, hF1⟩ ⟨⟨t₂, ht₂⟩, hF2⟩
    have hF1v : (F₁ ⟨t₁, ht₁⟩ : S) = y := congrArg Subtype.val hF1
    have hF2v : (F₂ ⟨t₂, ht₂⟩ : S) = y := congrArg Subtype.val hF2
    by_cases he1 : t₁ = θ₁ ∨ t₁ = θ₂
    · simp only [F₁, he1, ↓reduceDIte] at hF1v
      by_cases he2 : t₂ = θ₂ ∨ t₂ = θ₁ + 2 * Real.pi
      · simp only [F₂, he2, ↓reduceDIte] at hF2v
        exact hyp_ne_ym (hF1v.trans hF2v.symm)
      · simp only [F₂, he2, ↓reduceDIte] at hF2v
        have ht2o : t₂ ∈ Ioo θ₂ (θ₁ + 2 * Real.pi) :=
          ⟨lt_of_le_of_ne ht₂.1 (fun h => he2 (Or.inl h.symm)),
            lt_of_le_of_ne ht₂.2 (fun h => he2 (Or.inr h))⟩
        have hne := hno_cross t₂ (Or.inr ht2o)
        exact (hΦ_val (γ t₂) (hγ_val t₂) hne.1 hne.2).2.2.1 (hF2v.trans hF1v.symm)
    · simp only [F₁, he1, ↓reduceDIte] at hF1v
      have ht1o : t₁ ∈ Ioo θ₁ θ₂ :=
        ⟨lt_of_le_of_ne ht₁.1 (fun h => he1 (Or.inl h.symm)),
          lt_of_le_of_ne ht₁.2 (fun h => he1 (Or.inr h))⟩
      have hne1 := hno_cross t₁ (Or.inl ht1o)
      by_cases he2 : t₂ = θ₂ ∨ t₂ = θ₁ + 2 * Real.pi
      · simp only [F₂, he2, ↓reduceDIte] at hF2v
        exact (hΦ_val (γ t₁) (hγ_val t₁) hne1.1 hne1.2).2.2.2 (hF1v.trans hF2v.symm)
      · simp only [F₂, he2, ↓reduceDIte] at hF2v
        have ht2o : t₂ ∈ Ioo θ₂ (θ₁ + 2 * Real.pi) :=
          ⟨lt_of_le_of_ne ht₂.1 (fun h => he2 (Or.inl h.symm)),
            lt_of_le_of_ne ht₂.2 (fun h => he2 (Or.inr h))⟩
        have hne2 := hno_cross t₂ (Or.inr ht2o)
        have hγeq : γ t₁ = γ t₂ := hΦ_inj (γ t₁) (γ t₂) (hγ_val t₁) hne1.1 hne1.2
          (hγ_val t₂) hne2.1 hne2.2 (hF1v.trans hF2v.symm)
        obtain ⟨k, hk⟩ := hγ_inj t₂ t₁ hγeq.symm
        have hpi : 0 < 2 * Real.pi := by positivity
        have h1 : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := by linarith [ht1o.2, ht2o.1, hk]
        have h2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [ht1o.1, ht2o.2, hk]
        have hk1 : 0 < k := by
          have : (0 : ℝ) < k := pos_of_mul_pos_left h1 hpi.le
          exact_mod_cast this
        have hk2 : k < 1 := by
          have : (k : ℝ) < 1 := by nlinarith only [h2, hpi]
          exact_mod_cast this
        omega
  have hK₁_open : IsOpen K₁ := by
    have hcompl : K₁ᶜ = K₂ := by
      ext x; constructor
      · intro hx
        rcases (hcover.symm ▸ mem_univ x : x ∈ K₁ ∪ K₂) with h | h
        · exact absurd h hx
        · exact h
      · exact fun hx h1 => disjoint_left.1 hdisj h1 hx
    rw [← isClosed_compl_iff, hcompl]; exact hK₂_closed
  rcases isClopen_iff.1 ⟨hK₁_closed, hK₁_open⟩ with hemp | huniv
  · exact hK₁_ne.ne_empty hemp
  · obtain ⟨y, hy⟩ := hK₂_ne
    exact disjoint_left.1 hdisj (huniv.symm ▸ mem_univ y) hy

/-! ### Section 5: Existence of a two-critical-point Morse function -/

/-- Every compact connected orientable smooth 2-manifold with `b₁(S; ℚ) ≤ 1` admits a Morse
function with exactly two critical points: one index-`0` minimum, zero index-`1` saddles, and one
index-`2` maximum. -/
public theorem exists_isMorse_two_criticalPoints_of_orientable
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hO : Orientable (𝓡 2) S)
    (hb1 : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)) ≤ 1) :
    ∃ f : S → ℝ, IsMorse (𝓡 2) f ∧
      criticalCount (𝓡 2) f 0 = 1 ∧
      criticalCount (𝓡 2) f 1 = 0 ∧
      criticalCount (𝓡 2) f 2 = 1 := by
  obtain ⟨f₀, hf₀⟩ := exists_isMorse (I := 𝓡 2) (M := S)
  obtain ⟨f, hf, hc0, hc2⟩ := exists_isMorse_criticalCount_zero_two_eq_one hf₀
  have hc1_le : (criticalCount (𝓡 2) f 1).toNat ≤ 1 := by
    rw [criticalCount_one_eq_betti_one hO hf hc0 hc2]; exact hb1
  have hnetop : criticalCount (𝓡 2) f 1 ≠ ⊤ := hf.criticalCount_ne_top 1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc1_le with h0 | h1
  · refine ⟨f, hf, hc0, ?_, hc2⟩
    rw [← ENat.natCast_toNat hnetop, h0]; rfl
  · exfalso
    have hc1 : criticalCount (𝓡 2) f 1 = 1 := by rw [← ENat.natCast_toNat hnetop, h1]; rfl
    exact false_of_criticalCount_one_eq_one_orientable hO hf hc0 hc1 hc2

end TauCeti
