/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import PaperLib.Optimization.Minimax.InfEnvelopeSensitivity
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Generalized Danskin's Theorem for Compact Envelopes with Constant Active Derivative

Fréchet differentiability and gradient formulas for compact supremum and infimum envelopes
`Optimization.supEnvelope` and `Optimization.infEnvelope` when the active optimizer set is not
necessarily a singleton, provided all active optimizers share the same partial Fréchet derivative
(or gradient) at the base point. All results are proved under standard Lean axioms without
countability, finite-dimensionality, or convexity assumptions.

1. **Cluster-point membership (`Optimization.clusterPt_mem_activeSupSet`)**: on an arbitrary
   topological parameter space `Y` and topological decision space `X`, any cluster point in a
   compact set `K ⊆ Y` of a net of active maximizers `y i ∈ activeSupSet K Φ (x i)` along
   `x i → x₀` belongs to `activeSupSet K Φ x₀`.
2. **Generalized Danskin's theorem for `supEnvelope`**: on any real normed space `X` and
   topological space `Y`, if `K ⊆ Y` is nonempty and compact, `Φ` and its partial Fréchet
   derivative `D` are jointly continuous on `K ×ˢ univ`, and `D y x₀ = L` for every
   `y ∈ activeSupSet K Φ x₀`, then `HasFDerivAt (supEnvelope K Φ) L x₀`. Corollaries cover
   pairwise agreement on the active set and Hilbert-space gradients (`HasGradientAt`).
3. **Generalized Danskin's theorem for `infEnvelope`**: exact infimum counterparts derived from
   the supremum theorem via `infEnvelope K φ x = -supEnvelope K (fun y z ↦ -φ z y) x` and
   `activeInfSet K φ x = activeSupSet K (fun y z ↦ -φ z y) x`.
4. **Non-degenerate witness and sharpness**: a smooth family on `[-1, 1]` whose active maximizer
   set at `0` is the entire interval `[-1, 1]` yet whose envelope is Fréchet differentiable with
   gradient `1`, contrasted with the kink `|x| = sup_{y ∈ [-1, 1]} y * x` where non-constant
   active derivatives destroy differentiability at `0`.

## Main declarations

* `Optimization.clusterPt_mem_activeSupSet`
* `Optimization.hasFDerivAt_supEnvelope_of_const_fderiv`
* `Optimization.hasFDerivAt_supEnvelope_of_active_eq`
* `Optimization.hasGradientAt_supEnvelope_of_const_grad`
* `Optimization.hasGradientAt_supEnvelope_of_active_eq`
* `Optimization.infEnvelope_eq_neg_supEnvelope`
* `Optimization.activeInfSet_eq_activeSupSet_neg`
* `Optimization.hasFDerivAt_infEnvelope_of_const_fderiv`
* `Optimization.hasFDerivAt_infEnvelope_of_active_eq`
* `Optimization.hasGradientAt_infEnvelope_of_const_grad`
* `Optimization.hasGradientAt_infEnvelope_of_active_eq`
* `Optimization.nonunique_activeSupSet_hasFDerivAt_witness`
* `Optimization.nonunique_activeSupSet_hasGradientAt_witness`
* `Optimization.nonconst_activeSupSet_not_differentiableAt_witness`
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Optimization

/-! ### Private continuity and envelope helpers -/

section PrivateHelpers

private lemma continuousOn_slice_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {K : Set Y} {f : Y → X → Z}
    (hf : ContinuousOn (fun p : Y × X ↦ f p.1 p.2) (K ×ˢ Set.univ)) (x : X) :
    ContinuousOn (fun y ↦ f y x) K := by
  have hmap : MapsTo (fun y : Y ↦ (y, x)) K (K ×ˢ Set.univ) :=
    fun y hy ↦ ⟨hy, mem_univ x⟩
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn hmap

private lemma continuousOn_slice_right_inf {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {K : Set Y} {f : X → Y → Z}
    (hf : ContinuousOn (fun p : X × Y ↦ f p.1 p.2) (Set.univ ×ˢ K)) (x : X) :
    ContinuousOn (fun y ↦ f x y) K := by
  have hmap : MapsTo (fun y : Y ↦ (x, y)) K (Set.univ ×ˢ K) :=
    fun y hy ↦ ⟨mem_univ x, hy⟩
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn hmap

private lemma continuousOn_swap_neg {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [Neg Z] [ContinuousNeg Z] {K : Set Y} {f : X → Y → Z}
    (hf : ContinuousOn (fun p : X × Y ↦ f p.1 p.2) (Set.univ ×ˢ K)) :
    ContinuousOn (fun p : Y × X ↦ -f p.2 p.1) (K ×ˢ Set.univ) := by
  have hmap : MapsTo (Prod.swap : Y × X → X × Y) (K ×ˢ Set.univ) (Set.univ ×ˢ K) :=
    fun p hp ↦ ⟨mem_univ p.2, hp.1⟩
  exact (hf.comp continuous_swap.continuousOn hmap).neg

end PrivateHelpers

/-! ### Cluster-point membership for active maximizers -/

section ClusterPointSup

/-- Any cluster point `y₀ ∈ K` of a net of active maximizers `y i ∈ activeSupSet K Φ (x i)` along
`x i → x₀` belongs to `activeSupSet K Φ x₀`, provided `K` is compact and `Φ` is jointly continuous
on `K ×ˢ univ`. -/
theorem clusterPt_mem_activeSupSet {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter ι} {K : Set Y} (hK_comp : IsCompact K) {Φ : Y → X → ℝ} {x₀ : X}
    {x : ι → X} {y : ι → Y} (hx : Tendsto x l (𝓝 x₀))
    (hy_act : ∀ᶠ i in l, y i ∈ activeSupSet K Φ (x i))
    (hΦ_cont : ContinuousOn (fun p : Y × X ↦ Φ p.1 p.2) (K ×ˢ Set.univ))
    {y₀ : Y} (hy₀K : y₀ ∈ K) (hcl : ClusterPt y₀ (Filter.map y l)) :
    y₀ ∈ activeSupSet K Φ x₀ := by
  let 𝓖 : Filter ι := l ⊓ Filter.comap y (𝓝 y₀)
  have hG_ne : 𝓖.NeBot := by
    rw [← Filter.map_neBot_iff y]
    dsimp only [𝓖]
    rw [inf_comm, Filter.push_pull']
    exact hcl
  have hG_y : Tendsto y 𝓖 (𝓝 y₀) := Filter.tendsto_comap.mono_left inf_le_right
  have hG_x : Tendsto x 𝓖 (𝓝 x₀) := hx.mono_left inf_le_left
  have hG_act : ∀ᶠ i in 𝓖, y i ∈ activeSupSet K Φ (x i) := hy_act.filter_mono inf_le_left
  have hG_pair : Tendsto (fun i ↦ (y i, x i)) 𝓖 (𝓝[K ×ˢ Set.univ] (y₀, x₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hG_y.prodMk_nhds hG_x) ?_
    exact hG_act.mono fun i hi ↦ ⟨(mem_activeSupSet_iff.1 hi).1, mem_univ _⟩
  have hlim_y : Tendsto (fun i ↦ Φ (y i) (x i)) 𝓖 (𝓝 (Φ y₀ x₀)) :=
    (hΦ_cont (y₀, x₀) ⟨hy₀K, mem_univ x₀⟩).tendsto.comp hG_pair
  have hmax : IsMaxOn (fun z ↦ Φ z x₀) K y₀ := by
    intro z hzK
    have hG_zpair : Tendsto (fun i ↦ (z, x i)) 𝓖 (𝓝[K ×ˢ Set.univ] (z, x₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds hG_x) ?_
      exact Filter.Eventually.of_forall fun i ↦ ⟨hzK, mem_univ _⟩
    have hlim_z : Tendsto (fun i ↦ Φ z (x i)) 𝓖 (𝓝 (Φ z x₀)) :=
      (hΦ_cont (z, x₀) ⟨hzK, mem_univ x₀⟩).tendsto.comp hG_zpair
    refine le_of_tendsto_of_tendsto hlim_z hlim_y (hG_act.mono fun i hi ↦ ?_)
    have hle : Φ z (x i) ≤ supEnvelope K Φ (x i) :=
      le_supEnvelope hK_comp (continuousOn_slice_left hΦ_cont (x i)) hzK
    rwa [← (mem_activeSupSet_iff.1 hi).2] at hle
  exact (mem_activeSupSet_iff_isMaxOn ⟨y₀, hy₀K⟩ hK_comp
    (continuousOn_slice_left hΦ_cont x₀)).2 ⟨hy₀K, hmax⟩

end ClusterPointSup

/-! ### Generalized Danskin's theorem for supremum envelopes -/

section SupEnvelopeDanskin

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]

/-- **Generalized Danskin's theorem for supremum envelopes**: if `K` is nonempty and compact,
`Φ` and its partial Fréchet derivative `D` are jointly continuous on `K ×ˢ univ`, and `D y x₀`
takes the constant value `L` on `activeSupSet K Φ x₀`, then `supEnvelope K Φ` has Fréchet
derivative `L` at `x₀`. -/
theorem hasFDerivAt_supEnvelope_of_const_fderiv
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {Φ : Y → X → ℝ} {D : Y → X → (X →L[ℝ] ℝ)} {x₀ : X} {L : X →L[ℝ] ℝ}
    (hΦ_cont : ContinuousOn (fun p : Y × X ↦ Φ p.1 p.2) (K ×ˢ Set.univ))
    (hΦ_diff : ∀ y ∈ K, ∀ x, HasFDerivAt (Φ y) (D y x) x)
    (hD_cont : ContinuousOn (fun p : Y × X ↦ D p.1 p.2) (K ×ˢ Set.univ))
    (hconst : ∀ y ∈ activeSupSet K Φ x₀, D y x₀ = L) :
    HasFDerivAt (supEnvelope K Φ) L x₀ := by
  classical
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hlower : ∀ᶠ x in 𝓝 x₀,
      -(c * ‖x - x₀‖) ≤ supEnvelope K Φ x - supEnvelope K Φ x₀ - L (x - x₀) := by
    obtain ⟨y₀, hy₀_act⟩ :=
      nonempty_activeSupSet hK_ne hK_comp (continuousOn_slice_left hΦ_cont x₀)
    obtain ⟨hy₀K, hy₀_eq⟩ := mem_activeSupSet_iff.1 hy₀_act
    have hdiff₀ : HasFDerivAt (Φ y₀) L x₀ := by
      rw [← hconst y₀ hy₀_act]
      exact hΦ_diff y₀ hy₀K x₀
    have ho₀ := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hdiff₀) hc
    filter_upwards [ho₀] with x hx
    rw [Real.norm_eq_abs, abs_le] at hx
    have hle : Φ y₀ x ≤ supEnvelope K Φ x :=
      le_supEnvelope hK_comp (continuousOn_slice_left hΦ_cont x) hy₀K
    linarith [hx.1, hy₀_eq, hle]
  have hupper : ∀ᶠ x in 𝓝 x₀,
      supEnvelope K Φ x - supEnvelope K Φ x₀ - L (x - x₀) ≤ c * ‖x - x₀‖ := by
    by_contra hnot
    rw [Metric.eventually_nhds_iff] at hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ x : X, dist x x₀ < 1 / ((n : ℝ) + 1) ∧
        c * ‖x - x₀‖ < supEnvelope K Φ x - supEnvelope K Φ x₀ - L (x - x₀) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hnot (1 / ((n : ℝ) + 1)) hpos
    choose x hx_dist hx_bad using hex
    have hx_tendsto : Tendsto x atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ lt_trans (hx_dist n) (lt_of_le_of_lt ?_ hN)⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hy_ex : ∀ n : ℕ, ∃ y : Y, y ∈ activeSupSet K Φ (x n) :=
      fun n ↦ nonempty_activeSupSet hK_ne hK_comp (continuousOn_slice_left hΦ_cont (x n))
    choose y hy_act using hy_ex
    have hy_memK : ∀ n : ℕ, y n ∈ K := fun n ↦ (mem_activeSupSet_iff.1 (hy_act n)).1
    have hmap_le : Filter.map y atTop ≤ 𝓟 K :=
      Filter.tendsto_principal.2 (Filter.Eventually.of_forall hy_memK)
    obtain ⟨yLim, hyLimK, hcl⟩ := hK_comp.exists_clusterPt (f := Filter.map y atTop) hmap_le
    have hyLim_act : yLim ∈ activeSupSet K Φ x₀ :=
      clusterPt_mem_activeSupSet hK_comp hx_tendsto
        (Filter.Eventually.of_forall hy_act) hΦ_cont hyLimK hcl
    have hD_lim : Tendsto (fun p : Y × X ↦ D p.1 p.2) (𝓝[K ×ˢ Set.univ] (yLim, x₀)) (𝓝 L) := by
      simpa [hconst yLim hyLim_act] using (hD_cont (yLim, x₀) ⟨hyLimK, mem_univ x₀⟩).tendsto
    have hD_ev : ∀ᶠ p : Y × X in 𝓝[K ×ˢ Set.univ] (yLim, x₀), ‖D p.1 p.2 - L‖ ≤ c / 2 := by
      have hcb : Metric.closedBall L (c / 2) ∈ 𝓝 L := Metric.closedBall_mem_nhds L (half_pos hc)
      filter_upwards [hD_lim hcb] with p hp
      simpa [Metric.mem_closedBall, dist_eq_norm] using hp
    rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.eventually_prod_iff] at hD_ev
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hD_ev
    rw [eventually_nhdsWithin_iff] at hP
    obtain ⟨V, hV_sub, hV_open, hyLimV⟩ := mem_nhds_iff.1 hP
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.eventually_nhds_iff.1 hQ
    have hfreq : ∃ᶠ n in atTop, y n ∈ V := by
      rw [clusterPt_iff_frequently] at hcl
      exact hcl V (hV_open.mem_nhds hyLimV)
    have hev_ball : ∀ᶠ n in atTop, x n ∈ Metric.ball x₀ δ :=
      hx_tendsto (Metric.ball_mem_nhds x₀ hδ)
    obtain ⟨n, hynV, hxn_ball⟩ := (hfreq.and_eventually hev_ball).exists
    have hynK : y n ∈ K := hy_memK n
    have hdiff_g : ∀ z ∈ Metric.ball x₀ δ,
        HasFDerivWithinAt (fun w ↦ Φ (y n) w - L w) (D (y n) z - L) (Metric.ball x₀ δ) z := by
      intro z _
      exact ((hΦ_diff (y n) hynK z).sub L.hasFDerivAt).hasFDerivWithinAt
    have hbound_g : ∀ z ∈ Metric.ball x₀ δ, ‖D (y n) z - L‖ ≤ c / 2 := by
      intro z hz
      exact hPQ (hV_sub hynV hynK) (hball_sub (Metric.mem_ball.1 hz))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdiff_g hbound_g (convex_ball x₀ δ) (Metric.mem_ball_self hδ) hxn_ball
    have hval_diff : (Φ (y n) (x n) - L (x n)) - (Φ (y n) x₀ - L x₀) =
        Φ (y n) (x n) - Φ (y n) x₀ - L (x n - x₀) := by
      rw [map_sub]
      ring
    rw [hval_diff, Real.norm_eq_abs] at hmvt
    have hle_abs : Φ (y n) (x n) - Φ (y n) x₀ - L (x n - x₀) ≤ (c / 2) * ‖x n - x₀‖ :=
      le_trans (le_abs_self _) hmvt
    have heq_xn : Φ (y n) (x n) = supEnvelope K Φ (x n) := (mem_activeSupSet_iff.1 (hy_act n)).2
    have hle_x₀ : Φ (y n) x₀ ≤ supEnvelope K Φ x₀ :=
      le_supEnvelope hK_comp (continuousOn_slice_left hΦ_cont x₀) hynK
    have hbad := hx_bad n
    have hnn : 0 ≤ ‖x n - x₀‖ := norm_nonneg _
    nlinarith
  filter_upwards [hlower, hupper] with x hl hu
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hl, hu⟩

/-- Corollary of generalized Danskin's theorem for `supEnvelope`: if all active maximizers at `x₀`
have the same partial Fréchet derivative, then `supEnvelope K Φ` has Fréchet derivative
`D yStar x₀` at `x₀` for any active maximizer `yStar ∈ activeSupSet K Φ x₀`. -/
theorem hasFDerivAt_supEnvelope_of_active_eq
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {Φ : Y → X → ℝ} {D : Y → X → (X →L[ℝ] ℝ)} {x₀ : X} {yStar : Y}
    (hΦ_cont : ContinuousOn (fun p : Y × X ↦ Φ p.1 p.2) (K ×ˢ Set.univ))
    (hΦ_diff : ∀ y ∈ K, ∀ x, HasFDerivAt (Φ y) (D y x) x)
    (hD_cont : ContinuousOn (fun p : Y × X ↦ D p.1 p.2) (K ×ˢ Set.univ))
    (heq : ∀ y₁ ∈ activeSupSet K Φ x₀, ∀ y₂ ∈ activeSupSet K Φ x₀, D y₁ x₀ = D y₂ x₀)
    (hyStar : yStar ∈ activeSupSet K Φ x₀) :
    HasFDerivAt (supEnvelope K Φ) (D yStar x₀) x₀ :=
  hasFDerivAt_supEnvelope_of_const_fderiv hK_ne hK_comp hΦ_cont hΦ_diff hD_cont
    (fun y hy ↦ heq y hy yStar hyStar)

/-- Hilbert-space gradient form of generalized Danskin's theorem for `supEnvelope`: if the partial
gradients `g y x₀` take the constant value `g₀` on `activeSupSet K Φ x₀`, then `supEnvelope K Φ`
has gradient `g₀` at `x₀`. -/
theorem hasGradientAt_supEnvelope_of_const_grad
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {Φ : Y → H → ℝ} {g : Y → H → H} {x₀ g₀ : H}
    (hΦ_cont : ContinuousOn (fun p : Y × H ↦ Φ p.1 p.2) (K ×ˢ Set.univ))
    (hΦ_grad : ∀ y ∈ K, ∀ x, HasGradientAt (Φ y) (g y x) x)
    (hg_cont : ContinuousOn (fun p : Y × H ↦ g p.1 p.2) (K ×ˢ Set.univ))
    (hconst : ∀ y ∈ activeSupSet K Φ x₀, g y x₀ = g₀) :
    HasGradientAt (supEnvelope K Φ) g₀ x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  refine hasFDerivAt_supEnvelope_of_const_fderiv hK_ne hK_comp hΦ_cont
    (fun y hy x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 (hΦ_grad y hy x))
    ((innerSL ℝ).continuous.comp_continuousOn hg_cont)
    (fun y hy ↦ congrArg (innerSL ℝ) (hconst y hy))

/-- Hilbert-space gradient corollary for `supEnvelope`: if all active maximizers at `x₀` share the
same partial gradient, then `supEnvelope K Φ` has gradient `g yStar x₀` at `x₀` for any
`yStar ∈ activeSupSet K Φ x₀`. -/
theorem hasGradientAt_supEnvelope_of_active_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {Φ : Y → H → ℝ} {g : Y → H → H} {x₀ : H} {yStar : Y}
    (hΦ_cont : ContinuousOn (fun p : Y × H ↦ Φ p.1 p.2) (K ×ˢ Set.univ))
    (hΦ_grad : ∀ y ∈ K, ∀ x, HasGradientAt (Φ y) (g y x) x)
    (hg_cont : ContinuousOn (fun p : Y × H ↦ g p.1 p.2) (K ×ˢ Set.univ))
    (heq : ∀ y₁ ∈ activeSupSet K Φ x₀, ∀ y₂ ∈ activeSupSet K Φ x₀, g y₁ x₀ = g y₂ x₀)
    (hyStar : yStar ∈ activeSupSet K Φ x₀) :
    HasGradientAt (supEnvelope K Φ) (g yStar x₀) x₀ :=
  hasGradientAt_supEnvelope_of_const_grad hK_ne hK_comp hΦ_cont hΦ_grad hg_cont
    (fun y hy ↦ heq y hy yStar hyStar)

end SupEnvelopeDanskin

/-! ### Duality and generalized Danskin's theorem for infimum envelopes -/

section InfEnvelopeDanskin

/-- Pointwise duality between `infEnvelope` and `supEnvelope` via negation and argument swap. -/
theorem infEnvelope_eq_neg_supEnvelope {X Y : Type*} (K : Set Y) (φ : X → Y → ℝ) (x : X) :
    infEnvelope K φ x = -supEnvelope K (fun y z ↦ -φ z y) x := by
  rw [infEnvelope_def, supEnvelope_def, Real.sInf_def]
  congr 2
  ext r
  simp [Set.mem_neg, Set.mem_image, eq_neg_iff_add_eq_zero, neg_eq_iff_eq_neg]

/-- Over a nonempty compact set `K` on which `φ x` is continuous, the active minimizer set
`activeInfSet K φ x` coincides with the active maximizer set of the negated objective. -/
theorem activeInfSet_eq_activeSupSet_neg {X Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {φ : X → Y → ℝ} {x : X} (hcont : ContinuousOn (φ x) K) :
    activeInfSet K φ x = activeSupSet K (fun y z ↦ -φ z y) x := by
  ext y
  rw [mem_activeInfSet_iff, mem_activeSupSet_iff_isMaxOn hK_ne hK_comp hcont.neg]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin z hz
    exact neg_le_neg (hmin hz)
  · intro hmax z hz
    exact neg_le_neg_iff.1 (hmax hz)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]

/-- **Generalized Danskin's theorem for infimum envelopes**: if `K` is nonempty and compact,
`φ` and its partial Fréchet derivative `D` are jointly continuous on `univ ×ˢ K`, and `D x₀ y`
takes the constant value `L` on `activeInfSet K φ x₀`, then `infEnvelope K φ` has Fréchet
derivative `L` at `x₀`. -/
theorem hasFDerivAt_infEnvelope_of_const_fderiv
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {φ : X → Y → ℝ} {D : X → Y → (X →L[ℝ] ℝ)} {x₀ : X} {L : X →L[ℝ] ℝ}
    (hφ_cont : ContinuousOn (fun p : X × Y ↦ φ p.1 p.2) (Set.univ ×ˢ K))
    (hφ_diff : ∀ y ∈ K, ∀ x, HasFDerivAt (fun z ↦ φ z y) (D x y) x)
    (hD_cont : ContinuousOn (fun p : X × Y ↦ D p.1 p.2) (Set.univ ×ˢ K))
    (hconst : ∀ y ∈ activeInfSet K φ x₀, D x₀ y = L) :
    HasFDerivAt (infEnvelope K φ) L x₀ := by
  have hact_eq : activeInfSet K φ x₀ = activeSupSet K (fun y z ↦ -φ z y) x₀ :=
    activeInfSet_eq_activeSupSet_neg hK_ne hK_comp (continuousOn_slice_right_inf hφ_cont x₀)
  have hsup : HasFDerivAt (supEnvelope K (fun y z ↦ -φ z y)) (-L) x₀ :=
    hasFDerivAt_supEnvelope_of_const_fderiv hK_ne hK_comp
      (continuousOn_swap_neg hφ_cont)
      (fun y hy x ↦ (hφ_diff y hy x).neg)
      (continuousOn_swap_neg hD_cont)
      (fun y hy ↦ by rw [← hact_eq] at hy; exact congrArg Neg.neg (hconst y hy))
  have hfun : infEnvelope K φ = -supEnvelope K (fun y z ↦ -φ z y) := by
    ext x
    exact infEnvelope_eq_neg_supEnvelope K φ x
  rw [hfun]
  simpa using hsup.neg

/-- Corollary of generalized Danskin's theorem for `infEnvelope`: if all active minimizers at `x₀`
have the same partial Fréchet derivative, then `infEnvelope K φ` has Fréchet derivative
`D x₀ yStar` at `x₀` for any active minimizer `yStar ∈ activeInfSet K φ x₀`. -/
theorem hasFDerivAt_infEnvelope_of_active_eq
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {φ : X → Y → ℝ} {D : X → Y → (X →L[ℝ] ℝ)} {x₀ : X} {yStar : Y}
    (hφ_cont : ContinuousOn (fun p : X × Y ↦ φ p.1 p.2) (Set.univ ×ˢ K))
    (hφ_diff : ∀ y ∈ K, ∀ x, HasFDerivAt (fun z ↦ φ z y) (D x y) x)
    (hD_cont : ContinuousOn (fun p : X × Y ↦ D p.1 p.2) (Set.univ ×ˢ K))
    (heq : ∀ y₁ ∈ activeInfSet K φ x₀, ∀ y₂ ∈ activeInfSet K φ x₀, D x₀ y₁ = D x₀ y₂)
    (hyStar : yStar ∈ activeInfSet K φ x₀) :
    HasFDerivAt (infEnvelope K φ) (D x₀ yStar) x₀ :=
  hasFDerivAt_infEnvelope_of_const_fderiv hK_ne hK_comp hφ_cont hφ_diff hD_cont
    (fun y hy ↦ heq y hy yStar hyStar)

/-- Hilbert-space gradient form of generalized Danskin's theorem for `infEnvelope`: if the partial
gradients `g x₀ y` take the constant value `g₀` on `activeInfSet K φ x₀`, then `infEnvelope K φ`
has gradient `g₀` at `x₀`. -/
theorem hasGradientAt_infEnvelope_of_const_grad
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {φ : H → Y → ℝ} {g : H → Y → H} {x₀ g₀ : H}
    (hφ_cont : ContinuousOn (fun p : H × Y ↦ φ p.1 p.2) (Set.univ ×ˢ K))
    (hφ_grad : ∀ y ∈ K, ∀ x, HasGradientAt (fun z ↦ φ z y) (g x y) x)
    (hg_cont : ContinuousOn (fun p : H × Y ↦ g p.1 p.2) (Set.univ ×ˢ K))
    (hconst : ∀ y ∈ activeInfSet K φ x₀, g x₀ y = g₀) :
    HasGradientAt (infEnvelope K φ) g₀ x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  refine hasFDerivAt_infEnvelope_of_const_fderiv hK_ne hK_comp hφ_cont
    (fun y hy x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 (hφ_grad y hy x))
    ((innerSL ℝ).continuous.comp_continuousOn hg_cont)
    (fun y hy ↦ congrArg (innerSL ℝ) (hconst y hy))

/-- Hilbert-space gradient corollary for `infEnvelope`: if all active minimizers at `x₀` share the
same partial gradient, then `infEnvelope K φ` has gradient `g x₀ yStar` at `x₀` for any
`yStar ∈ activeInfSet K φ x₀`. -/
theorem hasGradientAt_infEnvelope_of_active_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {φ : H → Y → ℝ} {g : H → Y → H} {x₀ : H} {yStar : Y}
    (hφ_cont : ContinuousOn (fun p : H × Y ↦ φ p.1 p.2) (Set.univ ×ˢ K))
    (hφ_grad : ∀ y ∈ K, ∀ x, HasGradientAt (fun z ↦ φ z y) (g x y) x)
    (hg_cont : ContinuousOn (fun p : H × Y ↦ g p.1 p.2) (Set.univ ×ˢ K))
    (heq : ∀ y₁ ∈ activeInfSet K φ x₀, ∀ y₂ ∈ activeInfSet K φ x₀, g x₀ y₁ = g x₀ y₂)
    (hyStar : yStar ∈ activeInfSet K φ x₀) :
    HasGradientAt (infEnvelope K φ) (g x₀ yStar) x₀ :=
  hasGradientAt_infEnvelope_of_const_grad hK_ne hK_comp hφ_cont hφ_grad hg_cont
    (fun y hy ↦ heq y hy yStar hyStar)

end InfEnvelopeDanskin

/-! ### Non-degenerate witness and sharpness counterexample -/

section Witnesses

private lemma activeSupSet_quadratic_zero :
    activeSupSet (Set.Icc (-1 : ℝ) 1) (fun y x : ℝ ↦ x + y * x ^ 2) 0 = Set.Icc (-1 : ℝ) 1 := by
  have hK_ne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hK_comp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  have hcont : ContinuousOn (fun y : ℝ ↦ (0 : ℝ) + y * (0 : ℝ) ^ 2) (Set.Icc (-1 : ℝ) 1) := by
    fun_prop
  ext y
  rw [mem_activeSupSet_iff_isMaxOn hK_ne hK_comp hcont]
  constructor
  · exact fun h ↦ h.1
  · intro hy
    refine ⟨hy, fun z _ ↦ ?_⟩
    simp

private lemma hasDerivAt_quadratic_family (y x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z + y * z ^ 2) (1 + 2 * y * x) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun z : ℝ ↦ y * z ^ 2) (y * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul y
  convert h1.add h2 using 1
  ring

private lemma not_differentiableAt_abs_zero_aux : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro hd
  have h0 : HasDerivAt (abs : ℝ → ℝ) (deriv abs 0) 0 := hd.hasDerivAt
  have hpos : HasDerivWithinAt (abs : ℝ → ℝ) (1 : ℝ) (Set.Ici (0 : ℝ)) 0 := by
    refine (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun x hx ↦ abs_of_nonneg hx) ?_
    simp
  have hneg : HasDerivWithinAt (abs : ℝ → ℝ) (-1 : ℝ) (Set.Iic (0 : ℝ)) 0 := by
    refine (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr (fun x hx ↦ abs_of_nonpos hx) ?_
    simp
  have h1 : deriv (abs : ℝ → ℝ) 0 = (1 : ℝ) :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici (0 : ℝ)) h0.hasDerivWithinAt hpos
  have h2 : deriv (abs : ℝ → ℝ) 0 = (-1 : ℝ) :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Set.Iic (0 : ℝ)) h0.hasDerivWithinAt hneg
  linarith

/-- Non-degenerate witness with non-unique active maximizers: for `K = [-1, 1]` and
`Φ y x = x + y * x ^ 2`, the active set at `0` is the entire interval `[-1, 1]` (containing both
`-1` and `1`), yet every active maximizer has derivative `id` at `0` and `supEnvelope K Φ` is
Fréchet differentiable at `0` with derivative `id`. -/
theorem nonunique_activeSupSet_hasFDerivAt_witness :
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Φ : ℝ → ℝ → ℝ := fun y x ↦ x + y * x ^ 2
    activeSupSet K Φ 0 = K ∧ (-1 : ℝ) ∈ activeSupSet K Φ 0 ∧ (1 : ℝ) ∈ activeSupSet K Φ 0 ∧
      HasFDerivAt (supEnvelope K Φ) (ContinuousLinearMap.id ℝ ℝ) 0 := by
  dsimp only
  set K : Set ℝ := Set.Icc (-1 : ℝ) 1
  set Φ : ℝ → ℝ → ℝ := fun y x ↦ x + y * x ^ 2
  have hact : activeSupSet K Φ 0 = K := activeSupSet_quadratic_zero
  have hm1 : (-1 : ℝ) ∈ activeSupSet K Φ 0 := by rw [hact]; exact ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ activeSupSet K Φ 0 := by rw [hact]; exact ⟨by norm_num, le_rfl⟩
  have hK_ne : K.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hK_comp : IsCompact K := isCompact_Icc
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (K ×ˢ Set.univ) := by
    have : Continuous (fun p : ℝ × ℝ ↦ p.2 + p.1 * p.2 ^ 2) := by fun_prop
    exact this.continuousOn
  let D : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun y x ↦ (1 + 2 * y * x) • ContinuousLinearMap.id ℝ ℝ
  have hΦ_diff : ∀ y ∈ K, ∀ x, HasFDerivAt (Φ y) (D y x) x := by
    intro y _ x
    have hd := (hasDerivAt_quadratic_family y x).hasFDerivAt
    convert hd using 1
    ext
    simp [D]
  have hD_cont : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1 p.2) (K ×ˢ Set.univ) := by
    have hscal : Continuous (fun p : ℝ × ℝ ↦ (1 : ℝ) + 2 * p.1 * p.2) := by fun_prop
    exact (hscal.smul continuous_const).continuousOn
  have hconst : ∀ y ∈ activeSupSet K Φ 0, D y 0 = ContinuousLinearMap.id ℝ ℝ := by
    intro y _
    simp [D]
  exact ⟨hact, hm1, hp1,
    hasFDerivAt_supEnvelope_of_const_fderiv hK_ne hK_comp hΦ_cont hΦ_diff hD_cont hconst⟩

/-- Gradient form of the non-unique active maximizer witness: for `K = [-1, 1]` and
`Φ y x = x + y * x ^ 2`, `supEnvelope K Φ` has gradient `1` at `0`. -/
theorem nonunique_activeSupSet_hasGradientAt_witness :
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Φ : ℝ → ℝ → ℝ := fun y x ↦ x + y * x ^ 2
    HasGradientAt (supEnvelope K Φ) 1 0 := by
  dsimp only
  set K : Set ℝ := Set.Icc (-1 : ℝ) 1
  set Φ : ℝ → ℝ → ℝ := fun y x ↦ x + y * x ^ 2
  have hK_ne : K.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hK_comp : IsCompact K := isCompact_Icc
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (K ×ˢ Set.univ) := by
    have : Continuous (fun p : ℝ × ℝ ↦ p.2 + p.1 * p.2 ^ 2) := by fun_prop
    exact this.continuousOn
  let g : ℝ → ℝ → ℝ := fun y x ↦ 1 + 2 * y * x
  have hΦ_grad : ∀ y ∈ K, ∀ x, HasGradientAt (Φ y) (g y x) x := by
    intro y _ x
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hd := (hasDerivAt_quadratic_family y x).hasFDerivAt
    convert hd using 1
    ext
    simp [g, mul_comm]
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (K ×ˢ Set.univ) := by
    have : Continuous (fun p : ℝ × ℝ ↦ (1 : ℝ) + 2 * p.1 * p.2) := by fun_prop
    exact this.continuousOn
  have hconst : ∀ y ∈ activeSupSet K Φ 0, g y 0 = 1 := by
    intro y _
    simp [g]
  exact hasGradientAt_supEnvelope_of_const_grad hK_ne hK_comp hΦ_cont hΦ_grad hg_cont hconst

/-- Sharpness counterexample: when the partial derivatives on the active maximizer set are not
constant, `supEnvelope K Φ` need not be differentiable. For `K = [-1, 1]` and `Φ y x = y * x`,
`supEnvelope K Φ x = |x|` is not differentiable at `0`. -/
theorem nonconst_activeSupSet_not_differentiableAt_witness :
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Φ : ℝ → ℝ → ℝ := fun y x ↦ y * x
    (∀ x : ℝ, supEnvelope K Φ x = |x|) ∧ ¬ DifferentiableAt ℝ (supEnvelope K Φ) 0 := by
  dsimp only
  set K : Set ℝ := Set.Icc (-1 : ℝ) 1
  set Φ : ℝ → ℝ → ℝ := fun y x ↦ y * x
  have hK_ne : K.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hK_comp : IsCompact K := isCompact_Icc
  have hval : ∀ x : ℝ, supEnvelope K Φ x = |x| := by
    intro x
    have hcont : ContinuousOn (fun y : ℝ ↦ y * x) K := by fun_prop
    apply le_antisymm
    · rw [supEnvelope_le_iff hK_ne hK_comp hcont]
      intro y hy
      calc
        y * x ≤ |y * x| := le_abs_self _
        _ = |y| * |x| := abs_mul y x
        _ ≤ 1 * |x| := by
          gcongr
          rw [abs_le]
          exact hy
        _ = |x| := one_mul _
    · by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
        have h1 : (1 : ℝ) ∈ K := ⟨by norm_num, le_rfl⟩
        have hle := le_supEnvelope hK_comp hcont h1
        simpa [Φ] using hle
      · rw [abs_of_neg (lt_of_not_ge hx)]
        have hm1 : (-1 : ℝ) ∈ K := ⟨le_rfl, by norm_num⟩
        have hle := le_supEnvelope hK_comp hcont hm1
        simpa [Φ] using hle
  refine ⟨hval, ?_⟩
  have hfun : supEnvelope K Φ = abs := funext hval
  rw [hfun]
  exact not_differentiableAt_abs_zero_aux

end Witnesses

end Optimization
