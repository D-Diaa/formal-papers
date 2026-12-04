/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Constructions.BergeMaximum

import PaperLib.Topology.Semicontinuity.ObstaclePenalty
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Half-Berge Semicontinuity, Cluster-Point Hausdorff Convergence, and Superlevel Continuity

This module develops half-Berge semicontinuity and continuity for correspondence infima and
compact suprema, singleton cluster-point Hausdorff convergence, Dyckerhoff (2016) Theorems 3.2,
4.4, and 4.5 on strict monotonicity and uniform Hausdorff continuity of superlevel sets, and
nontrivial positive and negative witnesses on `Set.Icc (0 : ℝ) 1`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Topology.IsStrictlyMonotoneLevels`: strict level-monotonicity condition
  `{x | α ≤ D x} = closure {x | α < D x}` for all `α ∈ Set.Ioo m M`.
* `Topology.flatPlateauIccZeroOne`: continuous piecewise-linear plateau function on
  `Set.Icc (0 : ℝ) 1` witnessing failure of `Topology.IsStrictlyMonotoneLevels`.

## Main results

* `Topology.upperSemicontinuous_sInf_image_of_lowerHemicontinuous`,
  `Topology.lowerSemicontinuousAt_sInf_image_of_upperHemicontinuous`,
  `Topology.continuousAt_sInf_image_of_isContinuousCorrespondence`: half-Berge semicontinuity
  and continuity for correspondence infima.
* `Topology.continuousAt_iSup_of_continuousAt`, `Topology.mem_argmax_of_tendsto_of_continuousAt`:
  continuity of compact suprema and limit-point maximality of argmax sequences.
* `Metric.tendsto_hausdorffDist_singleton_of_forall_subset_nhds`,
  `Metric.tendsto_hausdorffDist_singleton_of_clusterPoints`: Hausdorff convergence to a singleton
  via neighborhood absorption and unique cluster points.
* `Metric.hausdorffDist_le_max_of_subset`,
  `Metric.tendsto_hausdorffDist_superlevel_of_isStrictlyMonotoneLevels`,
  `Metric.tendsto_uniform_hausdorffDist_superlevel`: sandwich bound, pointwise Hausdorff
  continuity of superlevel sets, and uniform Hausdorff convergence under uniform perturbations.
* `Topology.isStrictlyMonotoneLevels_coe_iccZeroOne`,
  `Topology.exists_isStrictlyMonotoneLevels_iccZeroOne`,
  `Topology.not_isStrictlyMonotoneLevels_flatPlateauIccZeroOne`,
  `Metric.tendsto_uniform_hausdorffDist_superlevel_coe_iccZeroOne`,
  `Metric.not_tendsto_hausdorffDist_superlevel_flatPlateauIccZeroOne`,
  `Topology.exists_not_isStrictlyMonotoneLevels_iccZeroOne`: sharp positive and negative
  witnesses on `Set.Icc (0 : ℝ) 1`.

## References

* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  3rd ed., Springer, 2006, Ch. 17 (`doi:10.1007/3-540-29587-9`, ISBN `3540295860`).
* R. Dyckerhoff, "Convergence of depths and depth-trimmed regions", `arXiv:1611.08721` (2016),
  Theorems 3.2, 4.4, and 4.5 (`doi:10.48550/arxiv.1611.08721`).
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998
  (`doi:10.1007/978-3-642-02431-3`, ISBN `9783642024313`).

## Tags

semicontinuity, correspondence, Hausdorff distance, superlevel set, Berge maximum
-/

public section

open Filter Set

section HalfBergeInfimum

open scoped Topology

namespace Topology

/-- If $\Gamma : X \to \mathcal{P}(A)$ is lower hemicontinuous with nonempty fibers,
$F : X \to A \to \mathbb{R}$ is jointly upper semicontinuous on $X \times A$, and each fiber image
$F(x, \Gamma(x))$ is bounded below, then $x \mapsto \inf \{F(x, a) \mid a \in \Gamma(x)\}$ is
upper semicontinuous on $X$. -/
theorem upperSemicontinuous_sInf_image_of_lowerHemicontinuous
    {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {Γ : X → Set A} {F : X → A → ℝ}
    (hΓ_ne : ∀ x, (Γ x).Nonempty) (hbdd : ∀ x, BddBelow (F x '' Γ x))
    (hΓ : LowerHemicontinuous Γ) (hF : UpperSemicontinuous (Function.uncurry F)) :
    UpperSemicontinuous (fun x ↦ sInf (F x '' Γ x)) := by
  intro x₀ b hb
  obtain ⟨_, ⟨a₀, ha₀Γ, rfl⟩, ha₀_lt⟩ := (csInf_lt_iff (hbdd x₀) ((hΓ_ne x₀).image (F x₀))).mp hb
  obtain ⟨V, U, hV_open, hx₀V, hU_open, ha₀U, hVU⟩ := mem_nhds_prod_iff'.mp (hF (x₀, a₀) b ha₀_lt)
  have hΓ_ev : ∀ᶠ x in 𝓝 x₀, (Γ x ∩ U).Nonempty :=
    (lowerHemicontinuousAt_iff.mp (hΓ x₀)) U hU_open ⟨a₀, ha₀Γ, ha₀U⟩
  filter_upwards [hV_open.mem_nhds hx₀V, hΓ_ev] with x hxV ⟨a, haΓ, haU⟩
  exact (csInf_le (hbdd x) (mem_image_of_mem (F x) haΓ)).trans_lt (hVU (Set.mk_mem_prod hxV haU))

/-- If $\Gamma : X \to \mathcal{P}(A)$ is upper hemicontinuous with nonempty fibers and compact
fiber $\Gamma(x_0)$, each image $F(x, \Gamma(x))$ is bounded below, and
$(x, a) \mapsto F(x, a)$ is jointly continuous at $(x_0, a)$ for every $a \in \Gamma(x_0)$, then
$x \mapsto \inf \{F(x, a) \mid a \in \Gamma(x)\}$ is lower semicontinuous at $x_0$. -/
theorem lowerSemicontinuousAt_sInf_image_of_upperHemicontinuous
    {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {Γ : X → Set A} {F : X → A → ℝ} {x₀ : X}
    (hΓ_ne : ∀ x, (Γ x).Nonempty) (hΓ_comp : IsCompact (Γ x₀))
    (hΓ : UpperHemicontinuous Γ) (hbdd : ∀ x, BddBelow (F x '' Γ x))
    (hF : ∀ a ∈ Γ x₀, ContinuousAt (Function.uncurry F) (x₀, a)) :
    LowerSemicontinuousAt (fun x ↦ sInf (F x '' Γ x)) x₀ := by
  intro b hb
  have hb' : b < sInf (F x₀ '' Γ x₀) := hb
  let c : ℝ := (b + sInf (F x₀ '' Γ x₀)) / 2
  have hbc : b < c := by dsimp only [c]; linarith
  have hc_lt : c < sInf (F x₀ '' Γ x₀) := by dsimp only [c]; linarith
  have h_local : ∀ a : A, ∃ (Vx : Set X) (Ua : Set A), IsOpen Vx ∧ x₀ ∈ Vx ∧ IsOpen Ua ∧
      (a ∈ Γ x₀ → a ∈ Ua ∧ ∀ x ∈ Vx, ∀ y ∈ Ua, c < F x y) := fun a ↦ by
    by_cases ha : a ∈ Γ x₀
    · obtain ⟨Vx, Ua, hVx, hx₀, hUa, haUa, hsub⟩ := mem_nhds_prod_iff'.mp
        ((hF a ha) (isOpen_Ioi.mem_nhds (hc_lt.trans_le (csInf_le (hbdd x₀)
          (mem_image_of_mem (F x₀) ha)))))
      exact ⟨Vx, Ua, hVx, hx₀, hUa, fun _ ↦ ⟨haUa, fun x hx y hy ↦ hsub (Set.mk_mem_prod hx hy)⟩⟩
    · exact ⟨univ, univ, isOpen_univ, mem_univ x₀, isOpen_univ, fun h ↦ (ha h).elim⟩
  choose Vx Ua hVx_open hx₀Vx hUa_open h_bound using h_local
  obtain ⟨t, ht_sub, ht_fin, ht_cover⟩ := hΓ_comp.elim_finite_subcover_image
    (fun a _ ↦ hUa_open a) (fun a ha ↦ mem_biUnion ha (h_bound a ha).1)
  filter_upwards [hΓ.forall_isOpen x₀ _ (_root_.isOpen_biUnion fun a _ ↦ hUa_open a) ht_cover,
    (biInter_mem ht_fin).mpr fun a _ ↦ (hVx_open a).mem_nhds (hx₀Vx a)] with x hx_sub hx_inter
  refine hbc.trans_le (le_csInf ((hΓ_ne x).image (F x)) ?_)
  rintro _ ⟨y, hyΓ, rfl⟩
  obtain ⟨a, hat, hyUa⟩ := mem_iUnion₂.mp (hx_sub hyΓ)
  exact ((h_bound a (ht_sub hat)).2 x (mem_iInter₂.mp hx_inter a hat) y hyUa).le

/-- If $\Gamma : X \to \mathcal{P}(A)$ is a continuous correspondence in the sense of
`MeasureTheory.IsContinuousCorrespondence`, each image $F(x, \Gamma(x))$ is bounded below,
$F : X \to A \to \mathbb{R}$ is jointly upper semicontinuous on $X \times A$, and $F$ is jointly
continuous at $(x_0, a)$ for every $a \in \Gamma(x_0)$, then
$x \mapsto \inf \{F(x, a) \mid a \in \Gamma(x)\}$ is continuous at $x_0$. -/
theorem continuousAt_sInf_image_of_isContinuousCorrespondence
    {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {Γ : X → Set A} {F : X → A → ℝ} {x₀ : X}
    (hΓ : MeasureTheory.IsContinuousCorrespondence Γ)
    (hbdd : ∀ x, BddBelow (F x '' Γ x))
    (hF_usc : UpperSemicontinuous (Function.uncurry F))
    (hF_cont : ∀ a ∈ Γ x₀, ContinuousAt (Function.uncurry F) (x₀, a)) :
    ContinuousAt (fun x ↦ sInf (F x '' Γ x)) x₀ :=
  continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨lowerSemicontinuousAt_sInf_image_of_upperHemicontinuous hΓ.nonempty (hΓ.isCompact x₀)
        hΓ.upperHemicontinuous hbdd hF_cont,
      (upperSemicontinuous_sInf_image_of_lowerHemicontinuous hΓ.nonempty hbdd
        hΓ.lowerHemicontinuous hF_usc).upperSemicontinuousAt x₀⟩

/-- If $A$ is a nonempty compact space and $F : X \to A \to \mathbb{R}$ is jointly continuous at
$(x_0, a)$ for every $a \in A$, then $x \mapsto \sup_{a \in A} F(x, a)$ is continuous at $x_0$. -/
theorem continuousAt_iSup_of_continuousAt
    {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : X → A → ℝ} {x₀ : X}
    (hF : ∀ a, ContinuousAt (Function.uncurry F) (x₀, a)) :
    ContinuousAt (fun x ↦ ⨆ a, F x a) x₀ := by
  refine Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  have hbdd₀ : BddAbove (range (F x₀)) := image_univ ▸ isCompact_univ.bddAbove_image
    (continuous_iff_continuousAt.mpr fun a ↦
      (hF a).comp (continuousAt_const.prodMk continuousAt_id)).continuousOn
  have h_local : ∀ a : A, ∃ (Vx : Set X) (Ua : Set A), IsOpen Vx ∧ x₀ ∈ Vx ∧ IsOpen Ua ∧
      a ∈ Ua ∧ ∀ x ∈ Vx, ∀ y ∈ Ua, F x y < (⨆ b, F x₀ b) + ε / 2 := fun a ↦ by
    obtain ⟨Vx, Ua, hVx, hx₀, hUa, haUa, hsub⟩ := mem_nhds_prod_iff'.mp
      ((hF a) (isOpen_Iio.mem_nhds ((le_ciSup hbdd₀ a).trans_lt (lt_add_of_pos_right _
        (half_pos hε)))))
    exact ⟨Vx, Ua, hVx, hx₀, hUa, haUa, fun x hx y hy ↦ hsub (Set.mk_mem_prod hx hy)⟩
  choose Vx Ua hVx_open hx₀Vx hUa_open haUa h_lt using h_local
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover Ua hUa_open fun a _ ↦
    mem_iUnion.mpr ⟨a, haUa a⟩
  obtain ⟨a₁, ha₁⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ b, F x₀ b) hε)
  filter_upwards [(biInter_mem t.finite_toSet).mpr fun a _ ↦ (hVx_open a).mem_nhds (hx₀Vx a),
    (hF a₁).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
      (isOpen_Ioi.mem_nhds ha₁)] with x hx_inter hx_low
  have h_all_lt : ∀ y : A, F x y < (⨆ b, F x₀ b) + ε / 2 := fun y ↦ by
    obtain ⟨a, hat, hyUa⟩ := mem_iUnion₂.mp (ht_cover (mem_univ y))
    exact h_lt a x (mem_iInter₂.mp hx_inter a hat) y hyUa
  have hbdd_x : BddAbove (range (F x)) :=
    ⟨(⨆ b, F x₀ b) + ε / 2, forall_mem_range.mpr fun y ↦ (h_all_lt y).le⟩
  have h_up : ⨆ b, F x b ≤ (⨆ b, F x₀ b) + ε / 2 := ciSup_le fun y ↦ (h_all_lt y).le
  have h_dn : (⨆ b, F x₀ b) - ε < ⨆ b, F x b := hx_low.trans_le (le_ciSup hbdd_x a₁)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- If $A$ is compact, $F : X \to A \to \mathbb{R}$ is jointly continuous at $(x_0, a)$ for
every $a \in A$, $V(x) = \sup_{a \in A} F(x, a)$ for all $x \in X$, and sequences $x_n \to x_0$
and $a_n \to a_0$ satisfy $F(x_n, a_n) = V(x_n)$ for all $n$, then $F(x_0, a_0) = V(x_0)$. -/
theorem mem_argmax_of_tendsto_of_continuousAt
    {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A]
    {F : X → A → ℝ} {V : X → ℝ} {x₀ : X} {a₀ : A} {x : ℕ → X} {a : ℕ → A}
    (hF : ∀ y, ContinuousAt (Function.uncurry F) (x₀, y)) (hV : ∀ y, V y = ⨆ b, F y b)
    (hx : Tendsto x atTop (𝓝 x₀)) (ha : Tendsto a atTop (𝓝 a₀))
    (hmax : ∀ n, F (x n) (a n) = V (x n)) : F x₀ a₀ = V x₀ := by
  have : Nonempty A := ⟨a₀⟩
  have hV_cont : ContinuousAt V x₀ := by
    rw [show V = fun y ↦ ⨆ b, F y b from funext hV]; exact continuousAt_iSup_of_continuousAt hF
  exact tendsto_nhds_unique ((hF a₀).tendsto.comp (hx.prodMk_nhds ha))
    ((hV_cont.tendsto.comp hx).congr fun n ↦ (hmax n).symm)

end Topology
end HalfBergeInfimum

section SingletonHausdorff
open scoped Topology
namespace Metric

/-- If a sequence of sets `S : ℕ → Set K` in a pseudometric space is eventually nonempty and
eventually contained in every neighborhood of `x₀ : K`, then `S n` converges to `{x₀}` in
Hausdorff distance. -/
theorem tendsto_hausdorffDist_singleton_of_forall_subset_nhds
    {K : Type*} [PseudoMetricSpace K] {S : ℕ → Set K} {x₀ : K}
    (hne : ∀ᶠ n in atTop, (S n).Nonempty) (hsub : ∀ U ∈ 𝓝 x₀, ∀ᶠ n in atTop, S n ⊆ U) :
    Tendsto (fun n ↦ Metric.hausdorffDist (S n) {x₀}) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hne.and (hsub (Metric.ball x₀ (ε / 2)) (Metric.ball_mem_nhds x₀ (half_pos hε))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨y₀, hy₀⟩, hSn⟩ := hN n hn
  have hle : Metric.hausdorffDist (S n) {x₀} ≤ ε / 2 :=
    Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
      (fun y hy ↦ ⟨x₀, mem_singleton x₀, (Metric.mem_ball.mp (hSn hy)).le⟩)
      fun y hy ↦ mem_singleton_iff.mp hy ▸ ⟨y₀, hy₀, (Metric.mem_ball'.mp (hSn hy₀)).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]; linarith

/-- If a sequence of sets `S : ℕ → Set K` in a compact metric space is eventually nonempty and
every convergent subsequence `y k ∈ S (φ k)` (`StrictMono φ`) converges to `x₀`, then `S n`
converges to `{x₀}` in Hausdorff distance. -/
theorem tendsto_hausdorffDist_singleton_of_clusterPoints
    {K : Type*} [MetricSpace K] [CompactSpace K] {S : ℕ → Set K} {x₀ : K}
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (h_cl : ∀ (φ : ℕ → ℕ) (y : ℕ → K) (y₀ : K),
      StrictMono φ → (∀ k, y k ∈ S (φ k)) → Tendsto y atTop (𝓝 y₀) → y₀ = x₀) :
    Tendsto (fun n ↦ Metric.hausdorffDist (S n) {x₀}) atTop (𝓝 0) := by
  refine tendsto_hausdorffDist_singleton_of_forall_subset_nhds hne fun U hU ↦ ?_
  obtain ⟨V, hVU, hV_open, hx₀V⟩ := _root_.mem_nhds_iff.mp hU
  by_contra hnot; rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ n in atTop, ∃ y ∈ S n, y ∉ V := hnot.mono fun n hn ↦ by
    obtain ⟨y, hyS, hyU⟩ := Set.not_subset.mp hn; exact ⟨y, hyS, fun hyV ↦ hyU (hVU hyV)⟩
  obtain ⟨φ, hφ_mono, hφ_ex⟩ := extraction_of_frequently_atTop hfreq
  choose y hyS hyV using hφ_ex
  obtain ⟨y₀, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.isSeqCompact fun k ↦ mem_univ (y k)
  have hy₀ : y₀ = x₀ := h_cl (φ ∘ ψ) (y ∘ ψ) y₀ (hφ_mono.comp hψ_mono) (fun k ↦ hyS (ψ k)) hψ_lim
  subst hy₀
  obtain ⟨k, hk⟩ := (hψ_lim.eventually (hV_open.mem_nhds hx₀V)).exists
  exact hyV (ψ k) hk

end Metric
end SingletonHausdorff

section DyckerhoffSuperlevel
open Bornology
open scoped Topology
namespace Topology

/-- A real-valued function $D : K \to \mathbb{R}$ on a topological space $K$ has *strictly
monotone levels* on $(m, M)$ if every superlevel set $\{x \mid \alpha \le D(x)\}$ with
$\alpha \in (m, M)$ coincides with the closure of the strict superlevel set
$\{x \mid \alpha < D(x)\}$. -/
@[expose] def IsStrictlyMonotoneLevels {K : Type*} [TopologicalSpace K]
    (D : K → ℝ) (m M : ℝ) : Prop :=
  ∀ α ∈ Set.Ioo m M, {x : K | α ≤ D x} = closure {x : K | α < D x}

/-- Definitional unfolding of `Topology.IsStrictlyMonotoneLevels`. -/
lemma isStrictlyMonotoneLevels_def {K : Type*} [TopologicalSpace K]
    (D : K → ℝ) (m M : ℝ) :
    IsStrictlyMonotoneLevels D m M =
      (∀ α ∈ Set.Ioo m M, {x : K | α ≤ D x} = closure {x : K | α < D x}) :=
  rfl

/-- Characterization of `Topology.IsStrictlyMonotoneLevels`. -/
@[simp, grind =]
lemma isStrictlyMonotoneLevels_iff {K : Type*} [TopologicalSpace K]
    {D : K → ℝ} {m M : ℝ} :
    IsStrictlyMonotoneLevels D m M ↔
      ∀ α ∈ Set.Ioo m M, {x : K | α ≤ D x} = closure {x : K | α < D x} :=
  Iff.rfl

end Topology

namespace Metric

/-- Sandwich estimate for Hausdorff distance: if $A \subseteq B \subseteq C$ with $A$ and $T$
nonempty and $C$ and $T$ bounded, then
`Metric.hausdorffDist B T ≤ max (Metric.hausdorffDist A T) (Metric.hausdorffDist C T)`. -/
theorem hausdorffDist_le_max_of_subset
    {K : Type*} [PseudoMetricSpace K] {A B C T : Set K}
    (hAB : A ⊆ B) (hBC : B ⊆ C) (hA_ne : A.Nonempty) (hT_ne : T.Nonempty)
    (hC_bdd : IsBounded C) (hT_bdd : IsBounded T) :
    Metric.hausdorffDist B T ≤ max (Metric.hausdorffDist A T) (Metric.hausdorffDist C T) := by
  have hAT := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hT_ne hA_ne hT_bdd
    (hC_bdd.subset (hAB.trans hBC))
  have hCT := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    ((hA_ne.mono hAB).mono hBC) hT_ne hC_bdd hT_bdd
  refine Metric.hausdorffDist_le_of_infDist (le_max_of_le_left Metric.hausdorffDist_nonneg)
    (fun x hxB ↦ (Metric.infDist_le_hausdorffDist_of_mem (hBC hxB) hCT).trans (le_max_right _ _))
    fun x hxT ↦ ?_
  calc Metric.infDist x B ≤ Metric.infDist x A := Metric.infDist_le_infDist_of_subset hAB hA_ne
    _ ≤ Metric.hausdorffDist T A := Metric.infDist_le_hausdorffDist_of_mem hxT hAT
    _ = Metric.hausdorffDist A T := Metric.hausdorffDist_comm
    _ ≤ max (Metric.hausdorffDist A T) (Metric.hausdorffDist C T) := le_max_left _ _

private lemma nonempty_superlevel_of_lt {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {D : K → ℝ} (hD : UpperSemicontinuous D) {M β : ℝ}
    (hM : M ≤ ⨆ x, D x) (hβ : β < M) : {x : K | β ≤ D x}.Nonempty :=
  let ⟨x_max, hx_max⟩ := hD.exists_iSup_eq
  ⟨x_max, (hβ.trans_le (hM.trans_eq hx_max)).le⟩

/-- **Dyckerhoff (2016), Theorem 3.2**: on a nonempty compact metric space $K$, if
$D : K \to \mathbb{R}$ is upper semicontinuous, satisfies `Topology.IsStrictlyMonotoneLevels D m M`,
and $M \le \sup_{x \in K} D(x)$, then $\beta \mapsto \{x \mid \beta \le D(x)\}$ is continuous in
the Hausdorff metric at every $\alpha \in (m, M)$. -/
theorem tendsto_hausdorffDist_superlevel_of_isStrictlyMonotoneLevels
    {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    {D : K → ℝ} {m M : ℝ}
    (hD : UpperSemicontinuous D) (hMono : Topology.IsStrictlyMonotoneLevels D m M)
    (hM : M ≤ ⨆ x, D x) :
    ∀ α ∈ Set.Ioo m M,
      Tendsto (fun β ↦ Metric.hausdorffDist {x | β ≤ D x} {x | α ≤ D x}) (𝓝 α) (𝓝 0) := by
  intro α hα; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hLα_ne : {x : K | α ≤ D x}.Nonempty := nonempty_superlevel_of_lt hD hM hα.2
  -- Step 1: cover compact `{x | α ≤ D x}` by finitely many `ε/2`-balls around strict points `y x`.
  have h_local : ∀ x : K, ∃ y : K, (α ≤ D x → α < D y ∧ dist x y < ε / 2) := fun x ↦ by
    by_cases hx : α ≤ D x
    · have hx_cl : x ∈ closure {z : K | α < D z} := by rw [← hMono α hα]; exact hx
      obtain ⟨y, hy_gt, hy_dist⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 2) (half_pos hε)
      exact ⟨y, fun _ ↦ ⟨hy_gt, hy_dist⟩⟩
    · exact ⟨x, fun h ↦ (hx h).elim⟩
  choose y hy_spec using h_local
  obtain ⟨t, ht_sub, ht_fin, ht_cover⟩ :=
    (hD.isClosed_preimage α).isCompact.elim_finite_subcover_image
      (fun x _ ↦ Metric.isOpen_ball (x := y x) (ε := ε / 2))
      (fun x hx ↦ mem_biUnion hx (by simpa [Metric.mem_ball, dist_comm] using (hy_spec x hx).2))
  have hVR : (⋂ x ∈ t, Iio (D (y x))) ∈ 𝓝 α :=
    (biInter_mem ht_fin).mpr fun x hx ↦ isOpen_Iio.mem_nhds (hy_spec x (ht_sub hx)).1
  -- Step 2: trap `{x | β ≤ D x}` inside the `ε/2`-thickening `U` of `{x | α ≤ D x}` near `α`.
  let U : Set K := {z : K | Metric.infDist z {x : K | α ≤ D x} < ε / 2}
  have hLα_sub_U : {x : K | α ≤ D x} ⊆ U := fun z hz ↦ by
    simpa [U, Metric.infDist_zero_of_mem hz] using half_pos hε
  have hVL : ∃ V_L ∈ 𝓝 α, ∀ β ∈ V_L, ∀ z, β ≤ D z → z ∈ U := by
    rcases Uᶜ.eq_empty_or_nonempty with hUc_empty | hUc_ne
    · exact ⟨univ, univ_mem, fun _ _ z _ ↦ by
        by_contra hz; have hmem : z ∈ Uᶜ := hz; rw [hUc_empty] at hmem; exact hmem⟩
    · obtain ⟨z₀, hz₀_Uc, hz₀_max⟩ := (hD.upperSemicontinuousOn Uᶜ).exists_isMaxOn hUc_ne
        (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).isClosed_compl.isCompact
      refine ⟨Ioi (D z₀), isOpen_Ioi.mem_nhds (not_le.mp fun hle ↦ hz₀_Uc (hLα_sub_U hle)),
        fun β hβ z hz ↦ ?_⟩
      by_contra hzU; exact (lt_of_lt_of_le hβ hz).not_ge (isMaxOn_iff.mp hz₀_max z hzU)
  obtain ⟨V_L, hVL_nhds, hVL_spec⟩ := hVL
  -- Step 3: combine both one-sided `ε/2`-bounds on `V_L ∩ V_R`.
  filter_upwards [hVL_nhds, hVR] with β hβL hβR
  have hle : Metric.hausdorffDist {x | β ≤ D x} {x | α ≤ D x} ≤ ε / 2 :=
    Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
      (fun z hz ↦ by
        obtain ⟨w, hw, hzw⟩ := (Metric.infDist_lt_iff hLα_ne).mp (hVL_spec β hβL z hz)
        exact ⟨w, hw, hzw.le⟩)
      fun z hz ↦ by
        obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht_cover hz)
        exact ⟨y x, (mem_iInter₂.mp hβR x hxt).le, (Metric.mem_ball.mp hzx).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]; linarith

private lemma eventually_hausdorffDist_superlevel_lt
    {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    {D_n : ℕ → K → ℝ} {D : K → ℝ} {m M α₁ α₂ : ℝ}
    (h_unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : K, |D_n n x - D x| ≤ ε)
    (hD : UpperSemicontinuous D) (hMono : Topology.IsStrictlyMonotoneLevels D m M)
    (hM : M ≤ ⨆ x, D x) (hIcc : Set.Icc α₁ α₂ ⊆ Set.Ioo m M) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ α ∈ Set.Icc α₁ α₂,
      Metric.hausdorffDist {x | α ≤ D_n n x} {x | α ≤ D x} < ε := by
  intro ε hε
  by_cases hle : α₁ ≤ α₂
  swap; · exact Eventually.of_forall fun _ α hα ↦ (hle (hα.1.trans hα.2)).elim
  -- Step 1: extract a uniform level-continuity modulus `δ > 0` across compact `[α₁, α₂]`.
  have h_local : ∀ c : ℝ, ∃ δ : ℝ, 0 < δ ∧ (c ∈ Set.Icc α₁ α₂ →
      ∀ β : ℝ, |β - c| < δ → Metric.hausdorffDist {x | β ≤ D x} {x | c ≤ D x} < ε / 2) :=
    fun c ↦ by
    by_cases hc : c ∈ Set.Icc α₁ α₂
    · have ht :=
        tendsto_hausdorffDist_superlevel_of_isStrictlyMonotoneLevels hD hMono hM c (hIcc hc)
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε))
      refine ⟨δ, hδ, fun _ β hβ ↦ ?_⟩
      simpa only [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
        using hball (by simpa [Metric.mem_ball, Real.dist_eq] using hβ)
    · exact ⟨1, one_pos, fun h ↦ (hc h).elim⟩
  choose δ_fn hδ_pos hδ_spec using h_local
  obtain ⟨t, ht_sub, ht_fin, ht_cover⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun c _ ↦ Metric.isOpen_ball (x := c) (ε := δ_fn c / 2))
    (fun c hc ↦ mem_biUnion hc (Metric.mem_ball_self (half_pos (hδ_pos c))))
  let t_fin : Finset ℝ := ht_fin.toFinset
  have ht_fin_ne : t_fin.Nonempty := by
    obtain ⟨c, hct, _⟩ := mem_iUnion₂.mp (ht_cover (left_mem_Icc.mpr hle))
    exact ⟨c, ht_fin.mem_toFinset.mpr hct⟩
  let δ : ℝ := min ((M - α₂) / 2) (t_fin.inf' ht_fin_ne fun c ↦ δ_fn c / 3)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr (hIcc (right_mem_Icc.mpr hle)).2))
    ((Finset.lt_inf'_iff ht_fin_ne).mpr fun c _ ↦ by linarith [hδ_pos c])
  -- Step 2: deduce uniform `ε`-closeness of `D`-superlevels within `|β - α| ≤ δ`.
  have h_level_lt : ∀ α ∈ Set.Icc α₁ α₂, ∀ β : ℝ, |β - α| ≤ δ →
      Metric.hausdorffDist {x | β ≤ D x} {x | α ≤ D x} < ε := fun α hα β hβα ↦ by
    obtain ⟨c, hct, hαc⟩ := mem_iUnion₂.mp (ht_cover hα)
    have hc_Icc : c ∈ Set.Icc α₁ α₂ := ht_sub hct
    have hδ_le : δ ≤ δ_fn c / 3 :=
      (min_le_right _ _).trans (Finset.inf'_le _ (ht_fin.mem_toFinset.mpr hct))
    have hαc_lt : |α - c| < δ_fn c / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hαc
    have hβc_lt : |β - c| < δ_fn c := by linarith [abs_sub_le β α c, hδ_pos c]
    have h_tri := Metric.hausdorffDist_triangle' (s := {x | β ≤ D x}) (t := {x | c ≤ D x})
      (u := {x | α ≤ D x}) (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (nonempty_superlevel_of_lt hD hM (hIcc hc_Icc).2)
        (nonempty_superlevel_of_lt hD hM (hIcc hα).2)
        (isCompact_univ.isBounded.subset (subset_univ _))
        (isCompact_univ.isBounded.subset (subset_univ _)))
    rw [Metric.hausdorffDist_comm (s := {x | c ≤ D x}) (t := {x | α ≤ D x})] at h_tri
    linarith [hδ_spec c hc_Icc β hβc_lt, hδ_spec c hc_Icc α (by linarith [hδ_pos c])]
  -- Step 3: sandwich `{x | α ≤ D_n n x}` between `{x | α + δ ≤ D x}` and `{x | α - δ ≤ D x}`.
  filter_upwards [h_unif δ hδ] with n hn α hα
  have hAB : {x : K | α + δ ≤ D x} ⊆ {x : K | α ≤ D_n n x} := fun x hx ↦ by
    have : α + δ ≤ D x := hx; change α ≤ D_n n x; linarith [(abs_le.mp (hn x)).1]
  have hBC : {x : K | α ≤ D_n n x} ⊆ {x : K | α - δ ≤ D x} := fun x hx ↦ by
    have : α ≤ D_n n x := hx; change α - δ ≤ D x; linarith [(abs_le.mp (hn x)).2]
  have hA_lt : α + δ < M := by
    have : δ ≤ (M - α₂) / 2 := min_le_left _ _
    linarith [hα.2, (hIcc (right_mem_Icc.mpr hle)).2]
  exact (Metric.hausdorffDist_le_max_of_subset hAB hBC (nonempty_superlevel_of_lt hD hM hA_lt)
    (nonempty_superlevel_of_lt hD hM (hIcc hα).2) (isCompact_univ.isBounded.subset (subset_univ _))
    (isCompact_univ.isBounded.subset (subset_univ _))).trans_lt (max_lt
      (h_level_lt α hα (α + δ) (by simp [abs_of_pos hδ]))
      (h_level_lt α hα (α - δ) (by simp [abs_neg, abs_of_pos hδ])))

/-- **Dyckerhoff (2016), Theorems 4.4 and 4.5**: on a nonempty compact metric space $K$, if
$D_n \to D$ uniformly on $K$, $D$ is upper semicontinuous with strictly monotone levels on
$(m, M)$, $M \le \sup_{x \in K} D(x)$, and $[\alpha_1, \alpha_2] \subseteq (m, M)$, then the
superlevel sets $\{x \mid \alpha \le D_n(x)\}$ converge to $\{x \mid \alpha \le D(x)\}$ in
Hausdorff distance uniformly over $\alpha \in [\alpha_1, \alpha_2]$. -/
theorem tendsto_uniform_hausdorffDist_superlevel
    {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    {D_n : ℕ → K → ℝ} {D : K → ℝ} {m M α₁ α₂ : ℝ}
    (h_unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : K, |D_n n x - D x| ≤ ε)
    (hD : UpperSemicontinuous D) (hMono : Topology.IsStrictlyMonotoneLevels D m M)
    (hM : M ≤ ⨆ x, D x) (hIcc : Set.Icc α₁ α₂ ⊆ Set.Ioo m M) :
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ α ∈ Set.Icc α₁ α₂,
      Metric.hausdorffDist {x | α ≤ D_n n x} {x | α ≤ D x} < ε) ∧
    Tendsto (fun n ↦ ⨆ α ∈ Set.Icc α₁ α₂,
      Metric.hausdorffDist {x | α ≤ D_n n x} {x | α ≤ D x}) atTop (𝓝 0) := by
  have h_ev := eventually_hausdorffDist_superlevel_lt h_unif hD hMono hM hIcc
  refine ⟨h_ev, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_ev (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h_nonneg : 0 ≤ ⨆ α ∈ Set.Icc α₁ α₂,
      Metric.hausdorffDist {x | α ≤ D_n n x} {x | α ≤ D x} :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ Metric.hausdorffDist_nonneg
  have h_le : (⨆ α ∈ Set.Icc α₁ α₂,
      Metric.hausdorffDist {x | α ≤ D_n n x} {x | α ≤ D x}) ≤ ε / 2 :=
    ciSup_le fun α ↦ by
      by_cases hα : α ∈ Set.Icc α₁ α₂
      · simpa [hα] using (hN n hn α hα).le
      · simpa [hα] using (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg]; linarith

end Metric
end DyckerhoffSuperlevel

section Witnesses
open Bornology
open scoped Topology
namespace Topology

/-- Nontriviality of the compact metric interval `[0, 1] ⊆ ℝ`. -/
scoped instance instNontrivialIccZeroOne : Nontrivial (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ by
    have hv : (0 : ℝ) = 1 := congr_arg Subtype.val h; norm_num at hv⟩

/-- Positive witness: `x ↦ (x : ℝ)` on `Set.Icc (0 : ℝ) 1` has strictly monotone levels on
`(0, 1)`. -/
theorem isStrictlyMonotoneLevels_coe_iccZeroOne :
    IsStrictlyMonotoneLevels (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) 0 1 := by
  intro α hα; ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases lt_or_eq_of_le (show α ≤ (x : ℝ) from hx) with hlt | heq
    · exact subset_closure hlt
    · rw [Metric.mem_closure_iff]; intro r hr
      let t : ℝ := min 1 (α + min ((1 - α) / 2) (r / 2))
      have ht_gt : α < t := lt_min hα.2 (lt_add_of_pos_right α
        (lt_min (half_pos (sub_pos.mpr hα.2)) (half_pos hr)))
      refine ⟨⟨t, le_trans hα.1.le ht_gt.le, min_le_left _ _⟩, ht_gt, ?_⟩
      have h_le : t ≤ α + r / 2 :=
        (min_le_right _ _).trans (by linarith [min_le_right ((1 - α) / 2) (r / 2)])
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  · exact (isClosed_Ici.preimage continuous_subtype_val).closure_subset_iff.mpr
      (fun _ hy ↦ le_of_lt hy) hx

/-- Existence of an upper semicontinuous function on the nontrivial compact interval
`Set.Icc (0 : ℝ) 1` satisfying `Topology.IsStrictlyMonotoneLevels` on `(0, 1)` with supremum at
least `1`. -/
theorem exists_isStrictlyMonotoneLevels_iccZeroOne :
    ∃ D : Set.Icc (0 : ℝ) 1 → ℝ,
      UpperSemicontinuous D ∧ IsStrictlyMonotoneLevels D 0 1 ∧ 1 ≤ ⨆ x, D x :=
  ⟨Subtype.val, continuous_subtype_val.upperSemicontinuous, isStrictlyMonotoneLevels_coe_iccZeroOne,
    le_ciSup_of_le ⟨1, forall_mem_range.mpr fun x ↦ x.2.2⟩ ⟨1, by norm_num⟩ le_rfl⟩

/-- Continuous piecewise-linear function on `[0, 1]` with a flat plateau of height `1 / 2` on
`[1 / 3, 2 / 3]`, witnessing failure of `Topology.IsStrictlyMonotoneLevels`. -/
@[expose] noncomputable def flatPlateauIccZeroOne (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  max (min (3 / 2 * (x : ℝ)) (1 / 2)) (3 / 2 * (x : ℝ) - 1 / 2)

/-- Definitional unfolding of `Topology.flatPlateauIccZeroOne`. -/
lemma flatPlateauIccZeroOne_def (x : Set.Icc (0 : ℝ) 1) :
    flatPlateauIccZeroOne x = max (min (3 / 2 * (x : ℝ)) (1 / 2)) (3 / 2 * (x : ℝ) - 1 / 2) := rfl

/-- Evaluation formula for `Topology.flatPlateauIccZeroOne`. -/
@[simp, grind =] lemma flatPlateauIccZeroOne_apply (x : Set.Icc (0 : ℝ) 1) :
    flatPlateauIccZeroOne x = max (min (3 / 2 * (x : ℝ)) (1 / 2)) (3 / 2 * (x : ℝ) - 1 / 2) := rfl

private lemma upperSemicontinuous_flatPlateauIccZeroOne :
    UpperSemicontinuous flatPlateauIccZeroOne :=
  (((continuous_const.mul continuous_subtype_val).min continuous_const).max
    ((continuous_const.mul continuous_subtype_val).sub continuous_const) :
    Continuous flatPlateauIccZeroOne).upperSemicontinuous

/-- Negative witness: `Topology.flatPlateauIccZeroOne` fails `Topology.IsStrictlyMonotoneLevels`
on `(0, 1)` at level `α = 1 / 2`. -/
theorem not_isStrictlyMonotoneLevels_flatPlateauIccZeroOne :
    ¬ IsStrictlyMonotoneLevels flatPlateauIccZeroOne 0 1 := by
  intro h
  have hx₀ : (⟨1 / 3, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
      {x : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ flatPlateauIccZeroOne x} := by
    simp only [mem_ofPred_eq, flatPlateauIccZeroOne_apply]; norm_num
  rw [h (1 / 2) ⟨by norm_num, by norm_num⟩] at hx₀
  have hx₀_ge : (2 / 3 : ℝ) ≤ (1 / 3 : ℝ) :=
    ((isClosed_Ici.preimage continuous_subtype_val).closure_subset_iff.mpr fun y hy ↦ by
      simp only [mem_ofPred_eq, flatPlateauIccZeroOne_apply, lt_max_iff, lt_min_iff] at hy
      change (2 / 3 : ℝ) ≤ (y : ℝ); rcases hy with ⟨_, hlt⟩ | hy_sub <;> linarith) hx₀
  norm_num at hx₀_ge

end Topology
namespace Metric

/-- Active witness on `Set.Icc (0 : ℝ) 1` of `Metric.tendsto_uniform_hausdorffDist_superlevel` for
`D_n n x = (x : ℝ) + 1 / (n + 1)` and `D x = (x : ℝ)`. -/
theorem tendsto_uniform_hausdorffDist_superlevel_coe_iccZeroOne :
    Tendsto (fun n : ℕ ↦ ⨆ α ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), Metric.hausdorffDist
      {x : Set.Icc (0 : ℝ) 1 | α ≤ (x : ℝ) + 1 / ((n : ℝ) + 1)}
      {x : Set.Icc (0 : ℝ) 1 | α ≤ (x : ℝ)}) atTop (𝓝 0) := by
  have h_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : Set.Icc (0 : ℝ) 1,
      |((x : ℝ) + 1 / ((n : ℝ) + 1)) - (x : ℝ)| ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N, fun n hn _ ↦ ?_⟩
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
  exact (tendsto_uniform_hausdorffDist_superlevel h_unif continuous_subtype_val.upperSemicontinuous
    Topology.isStrictlyMonotoneLevels_coe_iccZeroOne
    (le_ciSup_of_le ⟨1, forall_mem_range.mpr fun x ↦ x.2.2⟩ ⟨1, by norm_num⟩ le_rfl)
    (fun α hα ↦ ⟨by linarith [hα.1], by linarith [hα.2]⟩)).2

/-- Negative witness on `Set.Icc (0 : ℝ) 1`: without `Topology.IsStrictlyMonotoneLevels`,
superlevel-set Hausdorff continuity fails for `Topology.flatPlateauIccZeroOne` at `α = 1 / 2`. -/
theorem not_tendsto_hausdorffDist_superlevel_flatPlateauIccZeroOne :
    ¬ Tendsto (fun β ↦ Metric.hausdorffDist
      {x : Set.Icc (0 : ℝ) 1 | β ≤ Topology.flatPlateauIccZeroOne x}
      {x : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ Topology.flatPlateauIccZeroOne x})
      (𝓝 (1 / 2)) (𝓝 0) := by
  intro ht
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp ht (1 / 6) (by norm_num))
  let β : ℝ := min (3 / 4) (1 / 2 + δ / 2)
  have hβ_gt : 1 / 2 < β := lt_min (by norm_num) (by linarith)
  have hhd_lt : Metric.hausdorffDist
      {x : Set.Icc (0 : ℝ) 1 | β ≤ Topology.flatPlateauIccZeroOne x}
      {x : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ Topology.flatPlateauIccZeroOne x} < 1 / 6 := by
    have hβ_mem : β ∈ Metric.ball (1 / 2 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hβ_gt)]
      linarith [min_le_right (3 / 4 : ℝ) (1 / 2 + δ / 2)]
    simpa only [mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg Metric.hausdorffDist_nonneg] using hball hβ_mem
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hx₀_mem : x₀ ∈ {x : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ Topology.flatPlateauIccZeroOne x} := by
    simp only [mem_ofPred_eq, Topology.flatPlateauIccZeroOne_apply, x₀]; norm_num
  have hx₁_mem : x₁ ∈ {x : Set.Icc (0 : ℝ) 1 | β ≤ Topology.flatPlateauIccZeroOne x} := by
    rw [mem_ofPred_eq]; have : Topology.flatPlateauIccZeroOne x₁ = 1 := by
      simp only [Topology.flatPlateauIccZeroOne_apply, x₁]; norm_num
    linarith [((min_le_left (3 / 4 : ℝ) (1 / 2 + δ / 2)).trans_lt (by norm_num) : β < 1)]
  have h_inf_ge : 1 / 3 ≤ Metric.infDist x₀
      {x : Set.Icc (0 : ℝ) 1 | β ≤ Topology.flatPlateauIccZeroOne x} :=
    (Metric.le_infDist ⟨x₁, hx₁_mem⟩).mpr fun y hy ↦ by
      have hy_gt : 1 / 2 < Topology.flatPlateauIccZeroOne y := hβ_gt.trans_le hy
      simp only [Topology.flatPlateauIccZeroOne_apply, lt_max_iff, lt_min_iff] at hy_gt
      have hy_val : 2 / 3 < (y : ℝ) := by rcases hy_gt with ⟨_, hlt⟩ | hy_sub <;> linarith
      rw [Subtype.dist_eq, Real.dist_eq, show (x₀ : ℝ) = 1 / 3 from rfl,
        abs_of_nonpos (by linarith)]
      linarith
  have h_le_hd := Metric.infDist_le_hausdorffDist_of_mem hx₀_mem
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨x₀, hx₀_mem⟩ ⟨x₁, hx₁_mem⟩
      (isCompact_univ.isBounded.subset (subset_univ _))
      (isCompact_univ.isBounded.subset (subset_univ _)))
  rw [Metric.hausdorffDist_comm] at h_le_hd; linarith

end Metric
namespace Topology

/-- Existence of a continuous (hence upper semicontinuous) function on `Set.Icc (0 : ℝ) 1` with
supremum at least `1` failing both `Topology.IsStrictlyMonotoneLevels` and superlevel-set
Hausdorff continuity at `α = 1 / 2`. -/
theorem exists_not_isStrictlyMonotoneLevels_iccZeroOne :
    ∃ D : Set.Icc (0 : ℝ) 1 → ℝ,
      UpperSemicontinuous D ∧ 1 ≤ ⨆ x, D x ∧ ¬ IsStrictlyMonotoneLevels D 0 1 ∧
        ¬ Tendsto (fun β ↦ Metric.hausdorffDist {x | β ≤ D x} {x | (1 / 2 : ℝ) ≤ D x})
          (𝓝 (1 / 2)) (𝓝 0) :=
  ⟨flatPlateauIccZeroOne, upperSemicontinuous_flatPlateauIccZeroOne,
    le_ciSup_of_le (image_univ ▸
      (upperSemicontinuous_flatPlateauIccZeroOne.upperSemicontinuousOn univ).bddAbove_of_isCompact
        isCompact_univ) ⟨1, by norm_num⟩ (by simp only [flatPlateauIccZeroOne_apply]; norm_num),
    not_isStrictlyMonotoneLevels_flatPlateauIccZeroOne,
    Metric.not_tendsto_hausdorffDist_superlevel_flatPlateauIccZeroOne⟩

end Topology
end Witnesses
