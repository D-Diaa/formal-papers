/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Infimum Envelope Sensitivity, Danskin Directional Derivatives, and Clarke Pullback

Sensitivity analysis and first-order nonsmooth calculus for parametric infimum value functions
`Optimization.infEnvelope Y φ θ = sInf ((fun y ↦ φ θ y) '' Y)` over a closed (not necessarily
compact) feasible set `Y` whose optimal solution sets `Optimization.activeInfSet Y φ θ` are
nonempty and uniformly contained in a common compact set `K` near a reference point `θ₀`:

1. **Envelope primitives and continuity**: `infEnvelope`, `activeInfSet`, attainment/compactness
   of the active minimizer set, continuity of `infEnvelope Y φ` at `θ₀`, and convergence of
   active selections to a unique minimizer without requiring Hausdorffness of the decision space.
2. **Danskin directional derivative and singleton Fréchet differentiability**: for a uniformly
   Fréchet-differentiable family `φ : Θ → E → ℝ` on `K`, the one-sided directional derivative at
   `θ₀` along `h` attains its minimum over `activeInfSet Y φ θ₀`. When `activeInfSet Y φ θ₀` is a
   singleton `{y⋆}` and `dφ` is continuous at `y⋆`, `infEnvelope Y φ` is Fréchet differentiable at
   `θ₀` with derivative `dφ y⋆`.
3. **Inner-product conic sensitivity and Clarke generalized gradients**: specialization to
   `φ θ y = ⟪c θ, y⟫_ℝ`, deriving local Lipschitzness, the exact Clarke directional derivative
   formula `v°(θ₀; h) = max_{y ∈ Y⋆(θ₀)} ⟪c' h, y⟫_ℝ`, the finite-dimensional Hilbert-space Clarke
   subdifferential `clarkeGradSubdiff v θ₀ = convexHull ℝ (c'.adjoint '' Y⋆(θ₀))`, and the scalar
   pullback chain rule for `ψ ∘ v`.

## Main declarations

* `Optimization.infEnvelope`, `Optimization.activeInfSet`,
  `Optimization.isCompact_activeInfSet`, `Optimization.continuousAt_infEnvelope`,
  `Optimization.tendsto_activeInfSet_of_eq_singleton`.
* `Optimization.isLeast_dirDeriv_infEnvelope`,
  `Optimization.tendsto_dirDeriv_infEnvelope_eq_sInf`,
  `Optimization.hasFDerivAt_infEnvelope_of_singleton`,
  `Optimization.hasFDerivAt_comp_infEnvelope_of_singleton`.
* `Optimization.isLeast_dirDeriv_infEnvelope_inner`,
  `Optimization.tendsto_dirDeriv_infEnvelope_inner_eq_sInf`,
  `Optimization.hasFDerivAt_infEnvelope_inner_of_singleton`,
  `Optimization.hasGradientAt_infEnvelope_inner_of_singleton`,
  `Optimization.hasFDerivAt_comp_infEnvelope_inner_of_singleton`,
  `Optimization.hasGradientAt_comp_infEnvelope_inner_of_singleton`.
* `Optimization.isLocallyLipschitzAt_infEnvelope_inner`,
  `Optimization.isGreatest_clarkeDirDeriv_infEnvelope_inner`,
  `Optimization.clarkeDirDeriv_infEnvelope_inner_eq_sSup`,
  `Optimization.mem_clarkeSubdiff_infEnvelope_inner`,
  `Optimization.mem_clarkeGradSubdiff_infEnvelope_inner`,
  `Optimization.clarkeGradSubdiff_infEnvelope_inner_eq_convexHull`,
  `Optimization.mem_clarkeSubdiff_comp_of_hasStrictDerivAt`,
  `Optimization.mem_clarkeGradSubdiff_comp_of_hasStrictDerivAt`,
  `Optimization.mem_clarkeSubdiff_comp_infEnvelope_inner`,
  `Optimization.mem_clarkeGradSubdiff_comp_infEnvelope_inner`,
  `Optimization.clarkeSubdiff_infEnvelope_inner_eq_convexHull`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Private filter, compactness, and separation helpers -/

section PrivateHelpers

private lemma neBot_inf_comap_of_clusterPt' {ι α : Type*} [TopologicalSpace α] {l : Filter ι}
    {f : ι → α} {a : α} (h : ClusterPt a (Filter.map f l)) :
    (l ⊓ Filter.comap f (𝓝 a)).NeBot := by
  have : (𝓝 a ⊓ Filter.map f l).NeBot := h
  refine Filter.inf_neBot_iff.2 fun {U} hU {V} hV ↦ ?_
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : U ⊆ f ⁻¹' Wᶜ := fun x hx hfx ↦ by
    have hmem : x ∈ U ∩ V := ⟨hx, hWV hfx⟩
    rwa [hemp] at hmem
  have hWc : Wᶜ ∈ Filter.map f l := Filter.mem_map.2 (Filter.mem_of_superset hU hdisj)
  exact Filter.empty_notMem (𝓝 a ⊓ Filter.map f l)
    (by simpa [Set.inter_compl_self] using Filter.inter_mem_inf hW hWc)

private lemma inf_principal_neBot_of_not_eventually_gt {α : Type*} {l : Filter α}
    {f : α → ℝ} {b : ℝ} (hnot : ¬ ∀ᶠ x in l, b < f x) :
    (l ⊓ 𝓟 {x : α | f x ≤ b}).NeBot := by
  refine Filter.inf_principal_neBot_iff.2 fun V hV ↦ ?_
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  refine hnot (Filter.mem_of_superset hV fun x hxV ↦ ?_)
  by_contra hle
  rw [Set.mem_ofPred_eq, not_lt] at hle
  have : x ∈ V ∩ {x : α | f x ≤ b} := ⟨hxV, hle⟩
  rwa [hdisj] at this

private lemma tendsto_nhds_of_isCompact_of_clusterPt_eq {ι E : Type*} [TopologicalSpace E]
    {l : Filter ι} {K : Set E} (hK : IsCompact K) {f : ι → E} {y₀ : E}
    (hfK : ∀ᶠ i in l, f i ∈ K)
    (huniq : ∀ z ∈ K, ClusterPt z (Filter.map f l) → z = y₀) :
    Tendsto f l (𝓝 y₀) := by
  refine tendsto_nhds.2 fun U hU_open hy₀U ↦ ?_
  by_contra hnot
  have hne : (l ⊓ 𝓟 (f ⁻¹' Uᶜ)).NeBot := by
    refine Filter.inf_principal_neBot_iff.2 fun V hV ↦ ?_
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : V ⊆ f ⁻¹' U := fun i hiV ↦ by
      by_contra hiU
      have : i ∈ V ∩ f ⁻¹' Uᶜ := ⟨hiV, hiU⟩
      rwa [hdisj] at this
    exact hnot (Filter.mem_of_superset hV hsub)
  let m := l ⊓ 𝓟 (f ⁻¹' Uᶜ)
  have hm_sub : ∀ᶠ i in m, f i ∈ K \ U := by
    filter_upwards [hfK.filter_mono inf_le_left,
      (Filter.mem_inf_of_right (Filter.mem_principal_self (f ⁻¹' Uᶜ)))] with i hiK hiUc
    exact ⟨hiK, hiUc⟩
  have hKU : IsCompact (K \ U) := hK.diff hU_open
  obtain ⟨z, hzKU, hcl⟩ := hKU (f := Filter.map f m) (Filter.tendsto_principal.2 hm_sub)
  have hcl_l : ClusterPt z (Filter.map f l) :=
    hcl.mono (Filter.map_mono inf_le_left)
  have hzeq : z = y₀ := huniq z hzKU.1 hcl_l
  exact hzKU.2 (hzeq ▸ hy₀U)

private lemma exists_strict_sep_margin_of_notMem_compact_convex' {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Set H} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {g : H} (hg : g ∉ K) :
    ∃ v : H, ∃ ε > 0, ∀ u ∈ K, ⟪u, v⟫_ℝ ≤ ⟪g, v⟫_ℝ - ε := by
  obtain ⟨y₀, hy₀K, hmin⟩ := hK_comp.exists_isMinOn hK_ne
    ((continuous_const.sub continuous_id).norm.pow 2).continuousOn
  have hv_pos : 0 < ‖g - y₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hg (h ▸ hy₀K)))
  refine ⟨g - y₀, ‖g - y₀‖ ^ 2, hv_pos, fun u huK ↦ ?_⟩
  have hproj : ⟪g - y₀, u - y₀⟫_ℝ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set t := min (1 : ℝ) (⟪g - y₀, u - y₀⟫_ℝ / (‖u - y₀‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hle : ‖g - y₀‖ ^ 2 ≤ ‖g - ((1 - t) • y₀ + t • u)‖ ^ 2 :=
      hmin (hK_conv hy₀K huK (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring))
    rw [show g - ((1 - t) • y₀ + t • u) = (g - y₀) - t • (u - y₀) by module,
      norm_sub_sq_real (g - y₀) (t • (u - y₀)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow] at hle
    have htb : t * (‖u - y₀‖ ^ 2 + 1) ≤ ⟪g - y₀, u - y₀⟫_ℝ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [sq_nonneg ‖u - y₀‖]
  have hid : ⟪g, g - y₀⟫_ℝ - ⟪u, g - y₀⟫_ℝ = ‖g - y₀‖ ^ 2 - ⟪g - y₀, u - y₀⟫_ℝ := by
    rw [← inner_sub_left, show g - u = (g - y₀) - (u - y₀) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm (u - y₀) (g - y₀)]
  linarith

private lemma ereal_limsup_le_of_eventually_le' {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_le_limsup_of_eventually_le' {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma limsup_comp_le_of_tendsto' {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma isCompact_bound_norm {E : Type*} [NormedAddCommGroup E] {K : Set E}
    (hK : IsCompact K) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, ‖y‖ ≤ M := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine ⟨max R 0, le_max_right R 0, fun y hyK ↦ ?_⟩
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hyK
  exact hyR.trans (le_max_left R 0)

private lemma inner_unif_fderiv_on_compact {Θ E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ}
    (hc : HasFDerivAt c c' θ₀) :
    ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ y ∈ K,
      |⟪c θ, y⟫_ℝ - ⟪c θ₀, y⟫_ℝ - ((innerSL ℝ y).comp c') (θ - θ₀)| ≤ ε * ‖θ - θ₀‖ := by
  obtain ⟨M, hM, hKM⟩ := isCompact_bound_norm hK
  intro ε hε
  set δ : ℝ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hrem := (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hc)) hδ
  filter_upwards [hrem] with θ hθ y hyK
  have hid : ⟪c θ, y⟫_ℝ - ⟪c θ₀, y⟫_ℝ - ((innerSL ℝ y).comp c') (θ - θ₀) =
      ⟪c θ - c θ₀ - c' (θ - θ₀), y⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_left, inner_sub_left,
      real_inner_comm y (c θ), real_inner_comm y (c' (θ - θ₀))]
  rw [hid]
  have hcs : |⟪c θ - c θ₀ - c' (θ - θ₀), y⟫_ℝ| ≤ ‖c θ - c θ₀ - c' (θ - θ₀)‖ * ‖y‖ :=
    abs_real_inner_le_norm _ _
  have hmul : ‖c θ - c θ₀ - c' (θ - θ₀)‖ * ‖y‖ ≤ (δ * ‖θ - θ₀‖) * M :=
    mul_le_mul hθ (hKM y hyK) (norm_nonneg _) (by positivity)
  have hMle : (δ * ‖θ - θ₀‖) * M ≤ ε * ‖θ - θ₀‖ := by
    have hδM : δ * M ≤ ε := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc (δ * ‖θ - θ₀‖) * M = (δ * M) * ‖θ - θ₀‖ := by ring
      _ ≤ ε * ‖θ - θ₀‖ := mul_le_mul_of_nonneg_right hδM (norm_nonneg _)
  exact hcs.trans (hmul.trans hMle)

end PrivateHelpers

/-! ### Infimum envelope and active minimizer set -/

section BasicPrimitives

variable {Θ E : Type*}

/-- Pointwise infimum value envelope `θ ↦ sInf ((fun y ↦ φ θ y) '' Y)` over a feasible set
`Y ⊆ E`. -/
@[expose] noncomputable def infEnvelope (Y : Set E) (φ : Θ → E → ℝ) (θ : Θ) : ℝ :=
  sInf ((fun y ↦ φ θ y) '' Y)

/-- Definitional unfolding of `Optimization.infEnvelope`. -/
theorem infEnvelope_def (Y : Set E) (φ : Θ → E → ℝ) (θ : Θ) :
    infEnvelope Y φ θ = sInf ((fun y ↦ φ θ y) '' Y) := rfl

/-- On a singleton feasible set `{y}`, `infEnvelope {y} φ θ = φ θ y`. -/
@[simp, grind =] theorem infEnvelope_singleton (y : E) (φ : Θ → E → ℝ) (θ : Θ) :
    infEnvelope {y} φ θ = φ θ y := by
  rw [infEnvelope_def, Set.image_singleton, csInf_singleton]

/-- Active minimizer set `{y ∈ Y | IsMinOn (φ θ) Y y}` of optimal feasible points at `θ`. -/
@[expose] def activeInfSet (Y : Set E) (φ : Θ → E → ℝ) (θ : Θ) : Set E :=
  {y ∈ Y | IsMinOn (φ θ) Y y}

/-- Definitional unfolding of `Optimization.activeInfSet`. -/
theorem activeInfSet_def (Y : Set E) (φ : Θ → E → ℝ) (θ : Θ) :
    activeInfSet Y φ θ = {y ∈ Y | IsMinOn (φ θ) Y y} := rfl

/-- Membership characterization for `Optimization.activeInfSet`. -/
@[simp, grind =] theorem mem_activeInfSet_iff {Y : Set E} {φ : Θ → E → ℝ} {θ : Θ} {y : E} :
    y ∈ activeInfSet Y φ θ ↔ y ∈ Y ∧ IsMinOn (φ θ) Y y := Iff.rfl

/-- Every active minimizer belongs to `Y`. -/
theorem activeInfSet_subset (Y : Set E) (φ : Θ → E → ℝ) (θ : Θ) :
    activeInfSet Y φ θ ⊆ Y := fun _ hy ↦ (mem_activeInfSet_iff.1 hy).1

/-- An active minimizer achieves `infEnvelope Y φ θ`. -/
theorem eq_infEnvelope_of_mem_activeInfSet {Y : Set E} {φ : Θ → E → ℝ} {θ : Θ} {y : E}
    (hy : y ∈ activeInfSet Y φ θ) : φ θ y = infEnvelope Y φ θ := by
  obtain ⟨hyY, hymin⟩ := mem_activeInfSet_iff.1 hy
  refine (IsLeast.csInf_eq ?_).symm
  refine ⟨⟨y, hyY, rfl⟩, fun x hx ↦ ?_⟩
  rcases hx with ⟨z, hz, rfl⟩
  exact hymin hz

/-- If `activeInfSet Y φ θ` is nonempty, `(fun y ↦ φ θ y) '' Y` is bounded below. -/
theorem bddBelow_image_of_nonempty_activeInfSet {Y : Set E} {φ : Θ → E → ℝ} {θ : Θ}
    (hne : (activeInfSet Y φ θ).Nonempty) : BddBelow ((fun y ↦ φ θ y) '' Y) := by
  obtain ⟨y, hy⟩ := hne
  exact ⟨φ θ y, fun _ ⟨_, hz, hzx⟩ ↦ hzx ▸ (mem_activeInfSet_iff.1 hy).2 hz⟩

/-- When `activeInfSet Y φ θ` is nonempty, `infEnvelope Y φ θ ≤ φ θ y` for every `y ∈ Y`. -/
theorem infEnvelope_le_of_mem {Y : Set E} {φ : Θ → E → ℝ} {θ : Θ}
    (hne : (activeInfSet Y φ θ).Nonempty) {y : E} (hy : y ∈ Y) :
    infEnvelope Y φ θ ≤ φ θ y :=
  csInf_le (bddBelow_image_of_nonempty_activeInfSet hne) ⟨y, hy, rfl⟩

/-- Lower-bound equivalence for `infEnvelope Y φ θ` when `Y` is nonempty. -/
theorem le_infEnvelope_iff {Y : Set E} (hY_ne : Y.Nonempty) {φ : Θ → E → ℝ} {θ : Θ} {b : ℝ} :
    b ≤ infEnvelope Y φ θ ↔ (BddBelow ((fun y ↦ φ θ y) '' Y) ∨ b ≤ 0) ∧
      (BddBelow ((fun y ↦ φ θ y) '' Y) → ∀ y ∈ Y, b ≤ φ θ y) := by
  by_cases hbdd : BddBelow ((fun y ↦ φ θ y) '' Y)
  · simp [hbdd, infEnvelope_def, le_csInf_iff hbdd (hY_ne.image _)]
  · rw [infEnvelope_def, Real.sInf_of_not_bddBelow hbdd]
    simp [hbdd]

/-- Lower-bound equivalence when `activeInfSet Y φ θ` is nonempty. -/
theorem le_infEnvelope_iff_of_nonempty {Y : Set E} {φ : Θ → E → ℝ} {θ : Θ}
    (hne : (activeInfSet Y φ θ).Nonempty) {b : ℝ} :
    b ≤ infEnvelope Y φ θ ↔ ∀ y ∈ Y, b ≤ φ θ y := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀Y := (mem_activeInfSet_iff.1 hy₀).1
  have hbdd := bddBelow_image_of_nonempty_activeInfSet ⟨y₀, hy₀⟩
  rw [infEnvelope_def, le_csInf_iff hbdd ⟨φ θ y₀, y₀, hy₀Y, rfl⟩]
  exact ⟨fun h y hy ↦ h _ ⟨y, hy, rfl⟩, fun h _ ⟨y, hy, hxy⟩ ↦ hxy ▸ h y hy⟩

/-- When `Y` is closed, `activeInfSet Y φ θ ⊆ K` for compact `K`, and `φ θ` is continuous on `K`,
`activeInfSet Y φ θ` is compact (requiring no `T2Space`). -/
theorem isCompact_activeInfSet [TopologicalSpace E] {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {φ : Θ → E → ℝ} {θ : Θ} (hsub : activeInfSet Y φ θ ⊆ K)
    (hcont : ContinuousOn (φ θ) K) : IsCompact (activeInfSet Y φ θ) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcl_Y : IsClosed {p : K | p.1 ∈ Y} := hY.preimage continuous_subtype_val
  have hcl_val : IsClosed {p : K | φ θ p.1 = infEnvelope Y φ θ} :=
    isClosed_singleton.preimage hcont.domRestrict
  have hcl : IsClosed {p : K | p.1 ∈ activeInfSet Y φ θ} := by
    by_cases hne : (activeInfSet Y φ θ).Nonempty
    · have heq : {p : K | p.1 ∈ activeInfSet Y φ θ} =
          {p : K | p.1 ∈ Y} ∩ {p : K | φ θ p.1 = infEnvelope Y φ θ} := by
        ext p
        refine ⟨fun hp ↦ ⟨(mem_activeInfSet_iff.1 hp).1, eq_infEnvelope_of_mem_activeInfSet hp⟩,
          fun ⟨hpY, hp_eq⟩ ↦ mem_activeInfSet_iff.2 ⟨hpY, fun z hz ↦ ?_⟩⟩
        change φ θ p.1 = infEnvelope Y φ θ at hp_eq
        rw [hp_eq]
        exact infEnvelope_le_of_mem hne hz
      rw [heq]
      exact hcl_Y.inter hcl_val
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have himg : Subtype.val '' {p : K | p.1 ∈ activeInfSet Y φ θ} = activeInfSet Y φ θ := by
    ext y
    refine ⟨fun ⟨_, hp, hpy⟩ ↦ hpy ▸ hp, fun hy ↦ ⟨⟨y, hsub hy⟩, hy, rfl⟩⟩
  exact himg ▸ hcl.isCompact.image continuous_subtype_val

end BasicPrimitives

/-! ### Cluster points, value continuity, and unique-minimizer convergence -/

section ContinuityAndConvergence

variable {Θ E : Type*} [TopologicalSpace Θ] [TopologicalSpace E]

/-- Any cluster point in `K` of a net of optimal points `y i ∈ activeInfSet Y φ (θ i)` lies in
`activeInfSet Y φ θ₀`, provided `Y` is closed, `(θ, y) ↦ φ θ y` is continuous at `{θ₀} × K`, and
each `θ ↦ φ θ z` (`z ∈ Y`) is continuous at `θ₀`. -/
theorem clusterPt_mem_activeInfSet {ι : Type*} {l : Filter ι}
    {Y K : Set E} (hY : IsClosed Y) {φ : Θ → E → ℝ} {θ₀ : Θ}
    {θ : ι → Θ} {y : ι → E} (hθ : Tendsto θ l (𝓝 θ₀))
    (hy_act : ∀ᶠ i in l, y i ∈ activeInfSet Y φ (θ i))
    (hcont_prod : ∀ z ∈ K, ContinuousAt (fun p : Θ × E ↦ φ p.1 p.2) (θ₀, z))
    (hcont_slice : ∀ z ∈ Y, ContinuousAt (fun x ↦ φ x z) θ₀)
    {y₀ : E} (hy₀K : y₀ ∈ K) (hcl : ClusterPt y₀ (Filter.map y l)) :
    y₀ ∈ activeInfSet Y φ θ₀ := by
  let 𝓖 : Filter ι := l ⊓ Filter.comap y (𝓝 y₀)
  have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt' hcl
  have hG_y : Tendsto y 𝓖 (𝓝 y₀) := Filter.tendsto_comap.mono_left inf_le_right
  have hG_θ : Tendsto θ 𝓖 (𝓝 θ₀) := hθ.mono_left inf_le_left
  have hG_act : ∀ᶠ i in 𝓖, y i ∈ activeInfSet Y φ (θ i) := hy_act.filter_mono inf_le_left
  have hy₀Y : y₀ ∈ Y := hY.mem_of_tendsto hG_y
    (hG_act.mono fun _ hi ↦ (mem_activeInfSet_iff.1 hi).1)
  refine mem_activeInfSet_iff.2 ⟨hy₀Y, fun z hzY ↦ ?_⟩
  have hlim_y : Tendsto (fun i ↦ φ (θ i) (y i)) 𝓖 (𝓝 (φ θ₀ y₀)) :=
    (hcont_prod y₀ hy₀K).tendsto.comp (hG_θ.prodMk_nhds hG_y)
  have hlim_z : Tendsto (fun i ↦ φ (θ i) z) 𝓖 (𝓝 (φ θ₀ z)) :=
    (hcont_slice z hzY).tendsto.comp hG_θ
  exact le_of_tendsto_of_tendsto hlim_y hlim_z
    (hG_act.mono fun i hi ↦ (mem_activeInfSet_iff.1 hi).2 hzY)

/-- **Continuity of the infimum envelope**: if `Y` is closed, `K` is compact, `activeInfSet Y φ θ`
is eventually nonempty and contained in `K` near `θ₀`, `(θ, y) ↦ φ θ y` is continuous at every
`(θ₀, y)` with `y ∈ K`, and `θ ↦ φ θ y` is continuous at `θ₀` for all `y ∈ Y`, then
`infEnvelope Y φ` is continuous at `θ₀`. -/
theorem continuousAt_infEnvelope {Y K : Set E} (hY : IsClosed Y) (hK : IsCompact K)
    {φ : Θ → E → ℝ} {θ₀ : Θ}
    (hact : ∀ᶠ θ in 𝓝 θ₀, (activeInfSet Y φ θ).Nonempty ∧ activeInfSet Y φ θ ⊆ K)
    (hcont_prod : ∀ y ∈ K, ContinuousAt (fun p : Θ × E ↦ φ p.1 p.2) (θ₀, y))
    (hcont_slice : ∀ y ∈ Y, ContinuousAt (fun θ ↦ φ θ y) θ₀) :
    ContinuousAt (infEnvelope Y φ) θ₀ := by
  classical
  have hact₀ : (activeInfSet Y φ θ₀).Nonempty ∧ activeInfSet Y φ θ₀ ⊆ K := hact.self_of_nhds
  obtain ⟨y₀, hy₀_act⟩ := hact₀.1
  have hy₀_eq : φ θ₀ y₀ = infEnvelope Y φ θ₀ := eq_infEnvelope_of_mem_activeInfSet hy₀_act
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun m hm ↦ ?_⟩
  · have hlt : l < infEnvelope Y φ θ₀ := hl
    by_contra hnot
    have hne : (𝓝 θ₀ ⊓ 𝓟 {θ : Θ | infEnvelope Y φ θ ≤ l}).NeBot :=
      inf_principal_neBot_of_not_eventually_gt hnot
    let 𝓕 : Filter Θ := 𝓝 θ₀ ⊓ 𝓟 {θ : Θ | infEnvelope Y φ θ ≤ l}
    have hF_act : ∀ᶠ θ in 𝓕, (activeInfSet Y φ θ).Nonempty ∧ activeInfSet Y φ θ ⊆ K :=
      hact.filter_mono inf_le_left
    have hF_le : ∀ᶠ θ in 𝓕, infEnvelope Y φ θ ≤ l :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    let sel : Θ → E := fun θ ↦ if h : (activeInfSet Y φ θ).Nonempty then h.some else y₀
    have hsel_act : ∀ᶠ θ in 𝓕, sel θ ∈ activeInfSet Y φ θ :=
      hF_act.mono fun θ hθ ↦ by
        dsimp only [sel]
        split_ifs with h'
        · exact h'.some_mem
        · exact absurd hθ.1 h'
    have hsel_K : ∀ᶠ θ in 𝓕, sel θ ∈ K :=
      (hF_act.and hsel_act).mono fun θ ⟨hθ, hs⟩ ↦ hθ.2 hs
    obtain ⟨z, hzK, hcl⟩ := hK (f := Filter.map sel 𝓕) (Filter.tendsto_principal.2 hsel_K)
    have hz_act : z ∈ activeInfSet Y φ θ₀ :=
      clusterPt_mem_activeInfSet hY (tendsto_id.mono_left inf_le_left) hsel_act hcont_prod
        hcont_slice hzK hcl
    let 𝓖 : Filter Θ := 𝓕 ⊓ Filter.comap sel (𝓝 z)
    have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt' hcl
    have hlim : Tendsto (fun θ ↦ φ θ (sel θ)) 𝓖 (𝓝 (φ θ₀ z)) :=
      (hcont_prod z hzK).tendsto.comp
        (((tendsto_id.mono_left inf_le_left).mono_left inf_le_left).prodMk_nhds
          (Filter.tendsto_comap.mono_left inf_le_right))
    have hev_le : ∀ᶠ θ in 𝓖, φ θ (sel θ) ≤ l :=
      ((hsel_act.filter_mono inf_le_left).and (hF_le.filter_mono inf_le_left)).mono
        fun θ ⟨hs, hθl⟩ ↦ (eq_infEnvelope_of_mem_activeInfSet hs).symm ▸ hθl
    have hz_le : φ θ₀ z ≤ l := le_of_tendsto hlim hev_le
    rw [eq_infEnvelope_of_mem_activeInfSet hz_act] at hz_le
    linarith
  · have hm' : φ θ₀ y₀ < m := hy₀_eq.symm ▸ hm
    have hev : ∀ᶠ θ in 𝓝 θ₀, φ θ y₀ < m :=
      (hcont_slice y₀ (mem_activeInfSet_iff.1 hy₀_act).1).eventually (isOpen_Iio.mem_nhds hm')
    filter_upwards [hact, hev] with θ hθ_act hθ_lt
    exact (infEnvelope_le_of_mem hθ_act.1 (mem_activeInfSet_iff.1 hy₀_act).1).trans_lt hθ_lt

/-- **Convergence to a unique minimizer**: under the hypotheses of `continuousAt_infEnvelope`, if
`activeInfSet Y φ θ₀ = {ystar}`, then every local optimal selection `sel θ ∈ activeInfSet Y φ θ`
converges to `ystar` as `θ → θ₀`. -/
theorem tendsto_activeInfSet_of_eq_singleton {Y K : Set E} (hY : IsClosed Y) (hK : IsCompact K)
    {φ : Θ → E → ℝ} {θ₀ : Θ}
    (hact : ∀ᶠ θ in 𝓝 θ₀, (activeInfSet Y φ θ).Nonempty ∧ activeInfSet Y φ θ ⊆ K)
    (hcont_prod : ∀ y ∈ K, ContinuousAt (fun p : Θ × E ↦ φ p.1 p.2) (θ₀, y))
    (hcont_slice : ∀ y ∈ Y, ContinuousAt (fun θ ↦ φ θ y) θ₀)
    {ystar : E} (huniq : activeInfSet Y φ θ₀ = {ystar}) {sel : Θ → E}
    (hsel : ∀ᶠ θ in 𝓝 θ₀, sel θ ∈ activeInfSet Y φ θ) :
    Tendsto sel (𝓝 θ₀) (𝓝 ystar) := by
  refine tendsto_nhds_of_isCompact_of_clusterPt_eq hK
    ((hact.and hsel).mono fun _ ⟨hθ, hs⟩ ↦ hθ.2 hs) fun z hzK hcl ↦ ?_
  have hz_act : z ∈ activeInfSet Y φ θ₀ :=
    clusterPt_mem_activeInfSet hY tendsto_id hsel hcont_prod hcont_slice hzK hcl
  rwa [huniq, Set.mem_singleton_iff] at hz_act

end ContinuityAndConvergence

/-! ### Danskin directional derivative and singleton Fréchet differentiability -/

section DanskinDirectionalAndSingleton

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [TopologicalSpace E]

/-- **Danskin directional derivative theorem (`IsLeast` form)** for parametric infimum envelopes
over a closed feasible set `Y` with locally uniformly compact optimal sets `activeInfSet Y φ θ ⊆ K`
and uniform Fréchet approximation `dφ` on `K`. -/
theorem isLeast_dirDeriv_infEnvelope {Y K : Set E} (hY : IsClosed Y) (hK : IsCompact K)
    {φ : Θ → E → ℝ} {dφ : E → (Θ →L[ℝ] ℝ)} {θ₀ : Θ}
    (hact : ∀ᶠ θ in 𝓝 θ₀, (activeInfSet Y φ θ).Nonempty ∧ activeInfSet Y φ θ ⊆ K)
    (hcont_prod : ∀ y ∈ K, ContinuousAt (fun p : Θ × E ↦ φ p.1 p.2) (θ₀, y))
    (hcont_slice : ∀ y ∈ Y, ContinuousAt (fun θ ↦ φ θ y) θ₀)
    (hunif : ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ y ∈ K,
      |φ θ y - φ θ₀ y - dφ y (θ - θ₀)| ≤ ε * ‖θ - θ₀‖)
    (hdφ_cont : ∀ h : Θ, ContinuousOn (fun y ↦ dφ y h) K) (h : Θ) :
    ∃ m : ℝ, IsLeast ((fun y ↦ dφ y h) '' activeInfSet Y φ θ₀) m ∧
      Tendsto (fun t : ℝ ↦ (infEnvelope Y φ (θ₀ + t • h) - infEnvelope Y φ θ₀) / t)
        (𝓝[>] 0) (𝓝 m) := by
  classical
  have hact₀ : (activeInfSet Y φ θ₀).Nonempty ∧ activeInfSet Y φ θ₀ ⊆ K := hact.self_of_nhds
  have hY₀_comp : IsCompact (activeInfSet Y φ θ₀) :=
    isCompact_activeInfSet hY hK hact₀.2
      (fun y hy ↦ (hcont_prod y hy).comp (continuousAt_const.prodMk continuousAt_id)
        |>.continuousWithinAt)
  obtain ⟨y_min, hy_min_act, hy_min_isMin⟩ :=
    hY₀_comp.exists_isMinOn hact₀.1 ((hdφ_cont h).mono hact₀.2)
  have hm_least : IsLeast ((fun y ↦ dφ y h) '' activeInfSet Y φ θ₀) (dφ y_min h) :=
    ⟨⟨y_min, hy_min_act, rfl⟩, fun _ ⟨_, hy, hyx⟩ ↦ hyx ▸ hy_min_isMin hy⟩
  refine ⟨dφ y_min h, hm_least, tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩⟩
  · by_contra hnot
    let 𝓕 : Filter ℝ := 𝓝[>] 0 ⊓ 𝓟 {t : ℝ | (infEnvelope Y φ (θ₀ + t • h) -
      infEnvelope Y φ θ₀) / t ≤ l}
    have hF_ne : 𝓕.NeBot := inf_principal_neBot_of_not_eventually_gt hnot
    have hF_pos : ∀ᶠ t in 𝓕, 0 < t :=
      Filter.Eventually.filter_mono inf_le_left (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
    have hF_le : ∀ᶠ t in 𝓕, (infEnvelope Y φ (θ₀ + t • h) - infEnvelope Y φ θ₀) / t ≤ l :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    have hF_tend : Tendsto (fun t : ℝ ↦ θ₀ + t • h) 𝓕 (𝓝 θ₀) := by
      have h0 : Tendsto (fun t : ℝ ↦ θ₀ + t • h) (𝓝[>] (0 : ℝ)) (𝓝 θ₀) := by
        simpa using (tendsto_const_nhds (x := θ₀)).add
          ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))))
            |>.smul_const h)
      exact h0.mono_left inf_le_left
    have hF_act : ∀ᶠ t in 𝓕,
        (activeInfSet Y φ (θ₀ + t • h)).Nonempty ∧ activeInfSet Y φ (θ₀ + t • h) ⊆ K :=
      hF_tend.eventually hact
    obtain ⟨y₀_dummy, _⟩ := hact₀.1
    let sel : ℝ → E := fun t ↦
      if ht : (activeInfSet Y φ (θ₀ + t • h)).Nonempty then ht.some else y₀_dummy
    have hsel_act : ∀ᶠ t in 𝓕, sel t ∈ activeInfSet Y φ (θ₀ + t • h) :=
      hF_act.mono fun t ht ↦ by
        dsimp only [sel]
        split_ifs with h'
        · exact h'.some_mem
        · exact absurd ht.1 h'
    have hsel_K : ∀ᶠ t in 𝓕, sel t ∈ K :=
      (hF_act.and hsel_act).mono fun t ⟨ht, hs⟩ ↦ ht.2 hs
    obtain ⟨ystar, hystarK, hcl⟩ := hK (f := Filter.map sel 𝓕) (Filter.tendsto_principal.2 hsel_K)
    have hystar_act : ystar ∈ activeInfSet Y φ θ₀ :=
      clusterPt_mem_activeInfSet hY hF_tend hsel_act hcont_prod hcont_slice hystarK hcl
    let 𝓖 : Filter ℝ := 𝓕 ⊓ Filter.comap sel (𝓝 ystar)
    have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt' hcl
    have hG_selK : Tendsto sel 𝓖 (𝓝[K] ystar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sel
        (Filter.tendsto_comap.mono_left inf_le_right) (hsel_K.filter_mono inf_le_left)
    have hd_lim : Tendsto (fun t ↦ dφ (sel t) h) 𝓖 (𝓝 (dφ ystar h)) :=
      ((hdφ_cont h ystar hystarK).tendsto).comp hG_selK
    have hgap : 0 < dφ ystar h - l := by
      have h1 : dφ y_min h ≤ dφ ystar h := hy_min_isMin hystar_act
      linarith
    set δ : ℝ := (dφ ystar h - l) / 2
    have hδ_pos : 0 < δ := by positivity
    set ε : ℝ := δ / (‖h‖ + 1)
    have hε_pos : 0 < ε := by positivity
    have hG_unif : ∀ᶠ t in 𝓖, ∀ y ∈ K,
        |φ (θ₀ + t • h) y - φ θ₀ y - dφ y (t • h)| ≤ ε * ‖t • h‖ := by
      filter_upwards [(hF_tend.mono_left inf_le_left).eventually (hunif ε hε_pos)] with t ht y hy
      simpa [add_sub_cancel_left] using ht y hy
    have hG_d : ∀ᶠ t in 𝓖, dφ ystar h - δ < dφ (sel t) h :=
      hd_lim.eventually (isOpen_Ioi.mem_nhds (sub_lt_self _ hδ_pos))
    have hcontra : ∀ᶠ _ in 𝓖, False := by
      filter_upwards [hF_pos.filter_mono inf_le_left, hF_le.filter_mono inf_le_left,
        hsel_act.filter_mono inf_le_left, hsel_K.filter_mono inf_le_left, hG_unif, hG_d] with
        t ht_pos ht_le hact_t hK_t hunif_t hd_t
      have heq_t : infEnvelope Y φ (θ₀ + t • h) = φ (θ₀ + t • h) (sel t) :=
        (eq_infEnvelope_of_mem_activeInfSet hact_t).symm
      have hle_0 : infEnvelope Y φ θ₀ ≤ φ θ₀ (sel t) :=
        infEnvelope_le_of_mem hact₀.1 (mem_activeInfSet_iff.1 hact_t).1
      have hrem_lo := (abs_le.1 (by
        simpa [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] using
          hunif_t (sel t) hK_t :
          |φ (θ₀ + t • h) (sel t) - φ θ₀ (sel t) - t * dφ (sel t) h| ≤ ε * (t * ‖h‖))).1
      have hq_ge : dφ (sel t) h - ε * ‖h‖ ≤
          (infEnvelope Y φ (θ₀ + t • h) - infEnvelope Y φ θ₀) / t := by
        rw [le_div_iff₀ ht_pos, heq_t, sub_mul]
        linarith [show ε * ‖h‖ * t = ε * (t * ‖h‖) by ring]
      have hεh : ε * ‖h‖ ≤ δ := by
        dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg h]
      dsimp only [δ] at hd_t hεh; linarith
    obtain ⟨_, hfalse⟩ := hcontra.exists
    exact hfalse
  · have hu_gt : dφ y_min h < u := hu
    set ε : ℝ := (u - dφ y_min h) / (2 * (‖h‖ + 1))
    have hε_pos : 0 < ε := by positivity
    have h_tend : Tendsto (fun t : ℝ ↦ θ₀ + t • h) (𝓝[>] 0) (𝓝 θ₀) := by
      simpa using (tendsto_const_nhds (x := θ₀)).add
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))))
          |>.smul_const h)
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi 0), h_tend.eventually hact,
      h_tend.eventually (hunif ε hε_pos)] with t (ht_pos : 0 < t) ht_act ht_unif
    have hle_t : infEnvelope Y φ (θ₀ + t • h) ≤ φ (θ₀ + t • h) y_min :=
      infEnvelope_le_of_mem ht_act.1 (mem_activeInfSet_iff.1 hy_min_act).1
    have heq_0 : infEnvelope Y φ θ₀ = φ θ₀ y_min :=
      (eq_infEnvelope_of_mem_activeInfSet hy_min_act).symm
    have hrem := ht_unif y_min (hact₀.2 hy_min_act)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hrem
    have hrem_hi := (abs_le.1 hrem).2
    have hq_le : (infEnvelope Y φ (θ₀ + t • h) - infEnvelope Y φ θ₀) / t ≤
        dφ y_min h + ε * ‖h‖ := by
      rw [div_le_iff₀ ht_pos]
      linarith
    have hεh : ε * ‖h‖ < u - dφ y_min h := by
      have hbd : ε * ‖h‖ ≤ (u - dφ y_min h) / 2 := by
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg h]
      linarith
    linarith

/-- **Danskin directional derivative identity (`sInf` form)** for `infEnvelope Y φ`. -/
theorem tendsto_dirDeriv_infEnvelope_eq_sInf {Y K : Set E} (hY : IsClosed Y) (hK : IsCompact K)
    {φ : Θ → E → ℝ} {dφ : E → (Θ →L[ℝ] ℝ)} {θ₀ : Θ}
    (hact : ∀ᶠ θ in 𝓝 θ₀, (activeInfSet Y φ θ).Nonempty ∧ activeInfSet Y φ θ ⊆ K)
    (hcont_prod : ∀ y ∈ K, ContinuousAt (fun p : Θ × E ↦ φ p.1 p.2) (θ₀, y))
    (hcont_slice : ∀ y ∈ Y, ContinuousAt (fun θ ↦ φ θ y) θ₀)
    (hunif : ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ y ∈ K,
      |φ θ y - φ θ₀ y - dφ y (θ - θ₀)| ≤ ε * ‖θ - θ₀‖)
    (hdφ_cont : ∀ h : Θ, ContinuousOn (fun y ↦ dφ y h) K) (h : Θ) :
    Tendsto (fun t : ℝ ↦ (infEnvelope Y φ (θ₀ + t • h) - infEnvelope Y φ θ₀) / t)
      (𝓝[>] 0) (𝓝 (sInf ((fun y ↦ dφ y h) '' activeInfSet Y φ θ₀))) := by
  obtain ⟨m, hm_least, hm_lim⟩ :=
    isLeast_dirDeriv_infEnvelope hY hK hact hcont_prod hcont_slice hunif hdφ_cont h
  rwa [hm_least.csInf_eq]

/-- **Singleton Fréchet differentiability of infimum envelopes**: if `activeInfSet Y φ θ₀ = {ystar}`
and `dφ` is continuous within `K` at `ystar` in operator norm, then `infEnvelope Y φ` is Fréchet
differentiable at `θ₀` with derivative `dφ ystar`. -/
theorem hasFDerivAt_infEnvelope_of_singleton {Y K : Set E} (hY : IsClosed Y) (hK : IsCompact K)
    {φ : Θ → E → ℝ} {dφ : E → (Θ →L[ℝ] ℝ)} {θ₀ : Θ}
    (hact : ∀ᶠ θ in 𝓝 θ₀, (activeInfSet Y φ θ).Nonempty ∧ activeInfSet Y φ θ ⊆ K)
    (hcont_prod : ∀ y ∈ K, ContinuousAt (fun p : Θ × E ↦ φ p.1 p.2) (θ₀, y))
    (hcont_slice : ∀ y ∈ Y, ContinuousAt (fun θ ↦ φ θ y) θ₀)
    (hunif : ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ y ∈ K,
      |φ θ y - φ θ₀ y - dφ y (θ - θ₀)| ≤ ε * ‖θ - θ₀‖)
    {ystar : E} (huniq : activeInfSet Y φ θ₀ = {ystar})
    (hdφ_norm : ContinuousWithinAt dφ K ystar) :
    HasFDerivAt (infEnvelope Y φ) (dφ ystar) θ₀ := by
  classical
  have hact₀ := hact.self_of_nhds
  have hystar_act : ystar ∈ activeInfSet Y φ θ₀ := by rw [huniq]; exact Set.mem_singleton ystar
  have hystar_K : ystar ∈ K := hact₀.2 hystar_act
  let sel : Θ → E := fun θ ↦ if h : (activeInfSet Y φ θ).Nonempty then h.some else ystar
  have hsel_act : ∀ᶠ θ in 𝓝 θ₀, sel θ ∈ activeInfSet Y φ θ :=
    hact.mono fun θ hθ ↦ by
      dsimp only [sel]
      split_ifs with h'
      · exact h'.some_mem
      · exact absurd hθ.1 h'
  have hsel_tend : Tendsto sel (𝓝 θ₀) (𝓝 ystar) :=
    tendsto_activeInfSet_of_eq_singleton hY hK hact hcont_prod hcont_slice huniq hsel_act
  have hsel_K : Tendsto sel (𝓝 θ₀) (𝓝[K] ystar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sel hsel_tend
      ((hact.and hsel_act).mono fun _ ⟨hθ, hs⟩ ↦ hθ.2 hs)
  have hd_tend : Tendsto (fun θ ↦ dφ (sel θ)) (𝓝 θ₀) (𝓝 (dφ ystar)) :=
    hdφ_norm.tendsto.comp hsel_K
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hd_close : ∀ᶠ θ in 𝓝 θ₀, ‖dφ (sel θ) - dφ ystar‖ < ε / 2 :=
    (hd_tend.eventually (Metric.ball_mem_nhds _ hε2)).mono fun _ h ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using h
  filter_upwards [hact, hsel_act, hunif (ε / 2) hε2, hd_close] with
    θ hθ_act hsel_θ hunif_θ hd_θ
  have hK_θ : sel θ ∈ K := hθ_act.2 hsel_θ
  have hrem_y := hunif_θ ystar hystar_K
  have hrem_sel := hunif_θ (sel θ) hK_θ
  have hhi : infEnvelope Y φ θ - infEnvelope Y φ θ₀ - dφ ystar (θ - θ₀) ≤ ε * ‖θ - θ₀‖ := by
    have h1 : infEnvelope Y φ θ ≤ φ θ ystar :=
      infEnvelope_le_of_mem hθ_act.1 (mem_activeInfSet_iff.1 hystar_act).1
    have h2 : infEnvelope Y φ θ₀ = φ θ₀ ystar :=
      (eq_infEnvelope_of_mem_activeInfSet hystar_act).symm
    have h3 := (abs_le.1 hrem_y).2
    have hle2 : (ε / 2) * ‖θ - θ₀‖ ≤ ε * ‖θ - θ₀‖ := by nlinarith [norm_nonneg (θ - θ₀)]
    linarith
  have hlo : -(ε * ‖θ - θ₀‖) ≤ infEnvelope Y φ θ - infEnvelope Y φ θ₀ - dφ ystar (θ - θ₀) := by
    have h1 : infEnvelope Y φ θ = φ θ (sel θ) := (eq_infEnvelope_of_mem_activeInfSet hsel_θ).symm
    have h2 : infEnvelope Y φ θ₀ ≤ φ θ₀ (sel θ) :=
      infEnvelope_le_of_mem hact₀.1 (mem_activeInfSet_iff.1 hsel_θ).1
    have h3 := (abs_le.1 hrem_sel).1
    have hdiff : |(dφ (sel θ) - dφ ystar) (θ - θ₀)| ≤ (ε / 2) * ‖θ - θ₀‖ :=
      ((dφ (sel θ) - dφ ystar).le_opNorm (θ - θ₀)).trans
        (mul_le_mul_of_nonneg_right hd_θ.le (norm_nonneg _))
    have hdiff_lo := (abs_le.1 hdiff).1
    rw [sub_apply] at hdiff_lo
    linarith
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨hlo, hhi⟩

/-- **Scalar composition Fréchet derivative** at a unique minimizer `ystar`. -/
theorem hasFDerivAt_comp_infEnvelope_of_singleton {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {φ : Θ → E → ℝ} {dφ : E → (Θ →L[ℝ] ℝ)} {θ₀ : Θ}
    (hact : ∀ᶠ θ in 𝓝 θ₀, (activeInfSet Y φ θ).Nonempty ∧ activeInfSet Y φ θ ⊆ K)
    (hcont_prod : ∀ y ∈ K, ContinuousAt (fun p : Θ × E ↦ φ p.1 p.2) (θ₀, y))
    (hcont_slice : ∀ y ∈ Y, ContinuousAt (fun θ ↦ φ θ y) θ₀)
    (hunif : ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ y ∈ K,
      |φ θ y - φ θ₀ y - dφ y (θ - θ₀)| ≤ ε * ‖θ - θ₀‖)
    {ystar : E} (huniq : activeInfSet Y φ θ₀ = {ystar})
    (hdφ_norm : ContinuousWithinAt dφ K ystar) {ψ : ℝ → ℝ} {g : ℝ}
    (hψ : HasDerivAt ψ g (infEnvelope Y φ θ₀)) :
    HasFDerivAt (ψ ∘ infEnvelope Y φ) (g • dφ ystar) θ₀ := by
  have hv := hasFDerivAt_infEnvelope_of_singleton hY hK hact hcont_prod hcont_slice hunif huniq
    hdφ_norm
  exact (hψ.hasFDerivAt.comp θ₀ hv).congr_fderiv
    (by ext h; simp [smul_eq_mul, mul_comm])

end DanskinDirectionalAndSingleton

/-! ### Inner-product conic sensitivity (`φ θ y = ⟪c θ, y⟫_ℝ`) -/

section InnerProductEnvelope

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Danskin directional derivative (`IsLeast`) for linear-inner-product conic objectives**
`v θ = infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ`. -/
theorem isLeast_dirDeriv_infEnvelope_inner {Y K : Set E} (hY : IsClosed Y) (hK : IsCompact K)
    {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ} (hc : HasFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    (h : Θ) :
    ∃ m : ℝ,
      IsLeast ((fun y : E ↦ ⟪c' h, y⟫_ℝ) '' activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) m ∧
      Tendsto (fun t : ℝ ↦ (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) (θ₀ + t • h) -
        infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) / t) (𝓝[>] 0) (𝓝 m) := by
  have hcont_prod : ∀ z ∈ K, ContinuousAt (fun p : Θ × E ↦ ⟪c p.1, p.2⟫_ℝ) (θ₀, z) :=
    fun z _ ↦ (hc.continuousAt.comp continuousAt_fst).inner continuousAt_snd
  have hcont_slice : ∀ z ∈ Y, ContinuousAt (fun θ ↦ ⟪c θ, z⟫_ℝ) θ₀ :=
    fun z _ ↦ hc.continuousAt.inner continuousAt_const
  have hunif := inner_unif_fderiv_on_compact hK hc
  have hdφ_cont : ∀ v : Θ, ContinuousOn (fun y : E ↦ ((innerSL ℝ y).comp c') v) K := fun v ↦ by
    simpa [innerSL_apply_apply, real_inner_comm] using
      (continuous_const.inner continuous_id : Continuous fun y : E ↦ ⟪c' v, y⟫_ℝ).continuousOn
  simpa [innerSL_apply_apply, real_inner_comm] using
    isLeast_dirDeriv_infEnvelope hY hK hact hcont_prod hcont_slice hunif hdφ_cont h

/-- **Danskin directional derivative (`sInf`) for linear-inner-product conic objectives**. -/
theorem tendsto_dirDeriv_infEnvelope_inner_eq_sInf {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ} (hc : HasFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    (h : Θ) :
    Tendsto (fun t : ℝ ↦ (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) (θ₀ + t • h) -
      infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) / t) (𝓝[>] 0)
      (𝓝 (sInf ((fun y : E ↦ ⟪c' h, y⟫_ℝ) '' activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀))) := by
  obtain ⟨m, hm_least, hm_lim⟩ := isLeast_dirDeriv_infEnvelope_inner hY hK hc hact h
  rwa [hm_least.csInf_eq]

/-- **Singleton Fréchet differentiability for linear-inner-product conic objectives**: if
`activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀ = {ystar}`, then `v` is Fréchet differentiable at `θ₀`
with derivative `(innerSL ℝ ystar).comp c'`. -/
theorem hasFDerivAt_infEnvelope_inner_of_singleton {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ} (hc : HasFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    {ystar : E} (huniq : activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀ = {ystar}) :
    HasFDerivAt (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) ((innerSL ℝ ystar).comp c') θ₀ := by
  have hcont_prod : ∀ z ∈ K, ContinuousAt (fun p : Θ × E ↦ ⟪c p.1, p.2⟫_ℝ) (θ₀, z) :=
    fun z _ ↦ (hc.continuousAt.comp continuousAt_fst).inner continuousAt_snd
  have hcont_slice : ∀ z ∈ Y, ContinuousAt (fun θ ↦ ⟪c θ, z⟫_ℝ) θ₀ :=
    fun z _ ↦ hc.continuousAt.inner continuousAt_const
  have hunif := inner_unif_fderiv_on_compact hK hc
  have hdφ_norm : ContinuousWithinAt (fun y : E ↦ (innerSL ℝ y).comp c') K ystar := by
    have hc_op : Continuous (fun f : E →L[ℝ] ℝ ↦ f.comp c') :=
      (ContinuousLinearMap.compL ℝ Θ E ℝ).flip c' |>.continuous
    exact (hc_op.comp (innerSL ℝ).continuous).continuousAt.continuousWithinAt
  exact hasFDerivAt_infEnvelope_of_singleton hY hK hact hcont_prod hcont_slice hunif huniq hdφ_norm

/-- **Singleton scalar pullback rule** (Fréchet form) for `ψ ∘ v`. -/
theorem hasFDerivAt_comp_infEnvelope_inner_of_singleton {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ} (hc : HasFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    {ystar : E} (huniq : activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀ = {ystar})
    {ψ : ℝ → ℝ} {g : ℝ}
    (hψ : HasDerivAt ψ g (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀)) :
    HasFDerivAt (ψ ∘ infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ))
      (g • ((innerSL ℝ ystar).comp c')) θ₀ := by
  have hv := hasFDerivAt_infEnvelope_inner_of_singleton hY hK hc hact huniq
  exact (hψ.hasFDerivAt.comp θ₀ hv).congr_fderiv
    (by ext h; simp [smul_eq_mul, mul_comm])

end InnerProductEnvelope

section InnerProductEnvelopeHilbert

variable {Θ E : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Singleton gradient formula** on Hilbert spaces: `HasGradientAt v (c'.adjoint ystar) θ₀`. -/
theorem hasGradientAt_infEnvelope_inner_of_singleton {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ} (hc : HasFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    {ystar : E} (huniq : activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀ = {ystar}) :
    HasGradientAt (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) (c'.adjoint ystar) θ₀ := by
  have hf := hasFDerivAt_infEnvelope_inner_of_singleton hY hK hc hact huniq
  rw [ContinuousLinearMap.innerSL_apply_comp] at hf
  exact hasGradientAt_iff_hasFDerivAt.2 hf

/-- **Singleton scalar pullback rule** (Hilbert gradient form):
`∇(ψ ∘ v)(θ₀) = g • c'.adjoint ystar`. -/
theorem hasGradientAt_comp_infEnvelope_inner_of_singleton {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ} (hc : HasFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    {ystar : E} (huniq : activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀ = {ystar})
    {ψ : ℝ → ℝ} {g : ℝ}
    (hψ : HasDerivAt ψ g (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀)) :
    HasGradientAt (ψ ∘ infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) (g • c'.adjoint ystar) θ₀ := by
  have hf := hasFDerivAt_comp_infEnvelope_inner_of_singleton hY hK hc hact huniq hψ
  rw [ContinuousLinearMap.innerSL_apply_comp, ← map_smul] at hf
  exact hasGradientAt_iff_hasFDerivAt.2 hf

end InnerProductEnvelopeHilbert

/-! ### Local Lipschitzness, Clarke subdifferentials, and scalar pullback chain rule -/

section ClarkeSensitivity

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Local Lipschitzness of `infEnvelope` under strict differentiability of `c`**: when `c` has
strict Fréchet derivative `c'` at `θ₀` and `activeInfSet` stays nonempty inside compact `K`,
`v` is locally Lipschitz at `θ₀`. -/
theorem isLocallyLipschitzAt_infEnvelope_inner {K : Set E} (hK : IsCompact K)
    {Y : Set E} {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ} (hc : HasStrictFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ := by
  obtain ⟨M, hM, hKM⟩ := isCompact_bound_norm hK
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hc.isLittleO.bound zero_lt_one)
  let U : Set Θ := {θ | (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
    activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K}
  have hU_nhds : U ∈ 𝓝 θ₀ := hact
  let W : Set Θ := U ∩ Metric.ball θ₀ r
  have hW_nhds : W ∈ 𝓝 θ₀ := Filter.inter_mem hU_nhds (Metric.ball_mem_nhds θ₀ hr)
  refine ⟨M * (‖c'‖ + 1), by positivity, W, hW_nhds, fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
  have h_lip_c : ‖c θ₁ - c θ₂‖ ≤ (‖c'‖ + 1) * ‖θ₁ - θ₂‖ := by
    have hmem : (θ₁, θ₂) ∈ Metric.ball (θ₀, θ₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.1 h₁.2) (Metric.mem_ball.1 h₂.2)
    have hbd0 := hball hmem
    change ‖c θ₁ - c θ₂ - c' (θ₁ - θ₂)‖ ≤ 1 * ‖θ₁ - θ₂‖ at hbd0
    rw [one_mul] at hbd0
    have h1 : ‖c θ₁ - c θ₂‖ ≤ ‖c θ₁ - c θ₂ - c' (θ₁ - θ₂)‖ + ‖c' (θ₁ - θ₂)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (c θ₁ - c θ₂ - c' (θ₁ - θ₂)) (c' (θ₁ - θ₂))
    have h2 : ‖c' (θ₁ - θ₂)‖ ≤ ‖c'‖ * ‖θ₁ - θ₂‖ := c'.le_opNorm (θ₁ - θ₂)
    linarith
  obtain ⟨y₁, hy₁⟩ := h₁.1.1
  obtain ⟨y₂, hy₂⟩ := h₂.1.1
  have hy₁K : y₁ ∈ K := h₁.1.2 hy₁
  have hy₂K : y₂ ∈ K := h₂.1.2 hy₂
  have h12 : infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₁ -
      infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₂ ≤ M * (‖c'‖ + 1) * ‖θ₁ - θ₂‖ := by
    have ha : infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₁ ≤ ⟪c θ₁, y₂⟫_ℝ :=
      infEnvelope_le_of_mem h₁.1.1 (mem_activeInfSet_iff.1 hy₂).1
    have hb : infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₂ = ⟪c θ₂, y₂⟫_ℝ :=
      (eq_infEnvelope_of_mem_activeInfSet hy₂).symm
    have hc_diff : ⟪c θ₁, y₂⟫_ℝ - ⟪c θ₂, y₂⟫_ℝ = ⟪c θ₁ - c θ₂, y₂⟫_ℝ := by
      rw [inner_sub_left]
    have hcs : |⟪c θ₁ - c θ₂, y₂⟫_ℝ| ≤ ‖c θ₁ - c θ₂‖ * ‖y₂‖ := abs_real_inner_le_norm _ _
    have hbd : ‖c θ₁ - c θ₂‖ * ‖y₂‖ ≤ ((‖c'‖ + 1) * ‖θ₁ - θ₂‖) * M :=
      mul_le_mul h_lip_c (hKM y₂ hy₂K) (norm_nonneg _) (by positivity)
    linarith [(abs_le.1 hcs).2]
  have h21 : infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₂ -
      infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₁ ≤ M * (‖c'‖ + 1) * ‖θ₁ - θ₂‖ := by
    have ha : infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₂ ≤ ⟪c θ₂, y₁⟫_ℝ :=
      infEnvelope_le_of_mem h₂.1.1 (mem_activeInfSet_iff.1 hy₁).1
    have hb : infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₁ = ⟪c θ₁, y₁⟫_ℝ :=
      (eq_infEnvelope_of_mem_activeInfSet hy₁).symm
    have hc_diff : ⟪c θ₂, y₁⟫_ℝ - ⟪c θ₁, y₁⟫_ℝ = ⟪c θ₂ - c θ₁, y₁⟫_ℝ := by
      rw [inner_sub_left]
    have hcs : |⟪c θ₂ - c θ₁, y₁⟫_ℝ| ≤ ‖c θ₂ - c θ₁‖ * ‖y₁‖ := abs_real_inner_le_norm _ _
    have hsym : ‖c θ₂ - c θ₁‖ = ‖c θ₁ - c θ₂‖ := norm_sub_rev _ _
    have hbd : ‖c θ₂ - c θ₁‖ * ‖y₁‖ ≤ ((‖c'‖ + 1) * ‖θ₁ - θ₂‖) * M := by
      rw [hsym]
      exact mul_le_mul h_lip_c (hKM y₁ hy₁K) (norm_nonneg _) (by positivity)
    linarith [(abs_le.1 hcs).2]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Exact Clarke directional derivative (`IsGreatest`) of `infEnvelope`** for strictly
differentiable `c`: `v°(θ₀; h) = max_{y ∈ Y⋆(θ₀)} ⟪c' h, y⟫_ℝ`. -/
theorem isGreatest_clarkeDirDeriv_infEnvelope_inner {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ}
    (hc : HasStrictFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    (h : Θ) :
    ∃ M : ℝ,
      IsGreatest ((fun y : E ↦ ⟪c' h, y⟫_ℝ) '' activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) M ∧
      VariationalAnalysis.clarkeDirDeriv (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ h =
        (M : EReal) := by
  classical
  let φ : Θ → E → ℝ := fun θ y ↦ ⟪c θ, y⟫_ℝ
  let v := infEnvelope Y φ
  have hact₀ := hact.self_of_nhds
  have hcont_prod : ∀ z ∈ K, ContinuousAt (fun p : Θ × E ↦ φ p.1 p.2) (θ₀, z) :=
    fun z _ ↦ (hc.continuousAt.comp continuousAt_fst).inner continuousAt_snd
  have hcont_slice : ∀ z ∈ Y, ContinuousAt (fun θ ↦ φ θ z) θ₀ :=
    fun z _ ↦ hc.continuousAt.inner continuousAt_const
  have hY₀_comp : IsCompact (activeInfSet Y φ θ₀) :=
    isCompact_activeInfSet hY hK hact₀.2
      (fun _ _ ↦ (continuous_const.inner continuous_id : Continuous fun y : E ↦ ⟪c θ₀, y⟫_ℝ)
        |>.continuousWithinAt)
  have hmax_cont : ContinuousOn (fun y : E ↦ ⟪c' h, y⟫_ℝ) (activeInfSet Y φ θ₀) :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨y_max, hy_max_act, hy_max_isMax⟩ := hY₀_comp.exists_isMaxOn hact₀.1 hmax_cont
  have hM_great : IsGreatest ((fun y : E ↦ ⟪c' h, y⟫_ℝ) '' activeInfSet Y φ θ₀)
      ⟪c' h, y_max⟫_ℝ :=
    ⟨⟨y_max, hy_max_act, rfl⟩, fun _ ⟨_, hy, hyx⟩ ↦ hyx ▸ hy_max_isMax hy⟩
  refine ⟨⟪c' h, y_max⟫_ℝ, hM_great, le_antisymm ?_ ?_⟩
  · have hle_all : ∀ ε > 0, VariationalAnalysis.clarkeDirDeriv v θ₀ h ≤
        ((⟪c' h, y_max⟫_ℝ + ε : ℝ) : EReal) := fun ε hε ↦ by
      obtain ⟨N, hN, hKN⟩ := isCompact_bound_norm hK
      set η : ℝ := ε / (2 * (N + 1) * (‖h‖ + 1))
      have hη_pos : 0 < η := by positivity
      have h_le_c : ∀ᶠ p : Θ × ℝ in 𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ),
          ‖c (p.1 + p.2 • h) - c p.1 - p.2 • c' h‖ ≤ η * p.2 * ‖h‖ := by
        have hψ : Tendsto (fun p : Θ × ℝ ↦ (p.1 + p.2 • h, p.1))
            (𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (θ₀, θ₀)) := by
          have hcont : Continuous (fun p : Θ × ℝ ↦ (p.1 + p.2 • h, p.1)) :=
            (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
          have h0 : Tendsto (fun p : Θ × ℝ ↦ (p.1 + p.2 • h, p.1)) (𝓝 (θ₀, (0 : ℝ)))
              (𝓝 (θ₀, θ₀)) := by simpa using hcont.tendsto (θ₀, (0 : ℝ))
          exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
        filter_upwards [hψ.eventually (hc.isLittleO.bound hη_pos),
          prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))] with p hbd hp_pos
        have ht_pos : 0 < p.2 := hp_pos.2
        change ‖c (p.1 + p.2 • h) - c p.1 - c' (p.1 + p.2 • h - p.1)‖ ≤
          η * ‖p.1 + p.2 • h - p.1‖ at hbd
        rw [add_sub_cancel_left, c'.map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hbd
        linarith
      by_contra hnot
      rw [not_le] at hnot
      let L : Filter (Θ × ℝ) := 𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ) ⊓
        𝓟 {p : Θ × ℝ | ((⟪c' h, y_max⟫_ℝ + ε : ℝ) : EReal) <
          (((v (p.1 + p.2 • h) - v p.1) / p.2 : ℝ) : EReal)}
      have hL_ne : L.NeBot := by
        refine Filter.inf_principal_neBot_iff.2 fun V hV ↦ ?_
        by_contra hdisj
        rw [Set.not_nonempty_iff_eq_empty] at hdisj
        have hsub : V ⊆ {p : Θ × ℝ | (((v (p.1 + p.2 • h) - v p.1) / p.2 : ℝ) : EReal) ≤
            ((⟪c' h, y_max⟫_ℝ + ε : ℝ) : EReal)} := fun p hpV ↦ by
          by_contra hgt
          rw [Set.mem_ofPred_eq, not_le] at hgt
          have : p ∈ V ∩ {p : Θ × ℝ | ((⟪c' h, y_max⟫_ℝ + ε : ℝ) : EReal) <
              (((v (p.1 + p.2 • h) - v p.1) / p.2 : ℝ) : EReal)} := ⟨hpV, hgt⟩
          rwa [hdisj] at this
        have hle' : VariationalAnalysis.clarkeDirDeriv v θ₀ h ≤
            ((⟪c' h, y_max⟫_ℝ + ε : ℝ) : EReal) := by
          rw [VariationalAnalysis.clarkeDirDeriv_def]
          exact ereal_limsup_le_of_eventually_le' (Filter.mem_of_superset hV hsub)
        exact hnot.not_ge hle'
      have hL_fst : Tendsto Prod.fst L (𝓝 θ₀) := tendsto_fst.mono_left inf_le_left
      have hL_snd : Tendsto Prod.snd L (𝓝[>] 0) := tendsto_snd.mono_left inf_le_left
      have hL_act_fst : ∀ᶠ p in L,
          (activeInfSet Y φ p.1).Nonempty ∧ activeInfSet Y φ p.1 ⊆ K :=
        hL_fst.eventually hact
      have hL_act_sum : ∀ᶠ p in L,
          (activeInfSet Y φ (p.1 + p.2 • h)).Nonempty := by
        have hsum : Tendsto (fun p : Θ × ℝ ↦ p.1 + p.2 • h) L (𝓝 θ₀) := by
          simpa using hL_fst.add ((hL_snd.mono_right nhdsWithin_le_nhds).smul_const h)
        exact (hsum.eventually hact).mono fun _ hp ↦ hp.1
      obtain ⟨y₀_dummy, _⟩ := hact₀.1
      let sel : Θ × ℝ → E := fun p ↦
        if hp : (activeInfSet Y φ p.1).Nonempty then hp.some else y₀_dummy
      have hsel_act : ∀ᶠ p in L, sel p ∈ activeInfSet Y φ p.1 :=
        hL_act_fst.mono fun p hp ↦ by
          dsimp only [sel]
          split_ifs with h'
          · exact h'.some_mem
          · exact absurd hp.1 h'
      have hsel_K : ∀ᶠ p in L, sel p ∈ K :=
        (hL_act_fst.and hsel_act).mono fun p ⟨hp, hs⟩ ↦ hp.2 hs
      obtain ⟨ystar, hystarK, hcl⟩ := hK (f := Filter.map sel L) (Filter.tendsto_principal.2 hsel_K)
      have hystar_act : ystar ∈ activeInfSet Y φ θ₀ :=
        clusterPt_mem_activeInfSet hY hL_fst hsel_act hcont_prod hcont_slice hystarK hcl
      let 𝓖 : Filter (Θ × ℝ) := L ⊓ Filter.comap sel (𝓝 ystar)
      have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt' hcl
      have hG_sel : Tendsto sel 𝓖 (𝓝 ystar) := Filter.tendsto_comap.mono_left inf_le_right
      have hG_inn : Tendsto (fun p ↦ ⟪c' h, sel p⟫_ℝ) 𝓖 (𝓝 ⟪c' h, ystar⟫_ℝ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp hG_sel
      have hG_c : ∀ᶠ p in 𝓖,
          ‖c (p.1 + p.2 • h) - c p.1 - p.2 • c' h‖ ≤ η * p.2 * ‖h‖ :=
        h_le_c.filter_mono (inf_le_left.trans inf_le_left)
      have hG_pos : ∀ᶠ p in 𝓖, 0 < p.2 :=
        (hL_snd.eventually (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).filter_mono inf_le_left
      have hG_act_sum : ∀ᶠ p in 𝓖, (activeInfSet Y φ (p.1 + p.2 • h)).Nonempty :=
        hL_act_sum.filter_mono inf_le_left
      have hG_sel_act : ∀ᶠ p in 𝓖, sel p ∈ activeInfSet Y φ p.1 :=
        hsel_act.filter_mono inf_le_left
      have hG_sel_K : ∀ᶠ p in 𝓖, sel p ∈ K := hsel_K.filter_mono inf_le_left
      have hG_gt : ∀ᶠ p in 𝓖, ⟪c' h, y_max⟫_ℝ + ε < (v (p.1 + p.2 • h) - v p.1) / p.2 := by
        have hmem : ∀ᶠ p in L, ((⟪c' h, y_max⟫_ℝ + ε : ℝ) : EReal) <
            (((v (p.1 + p.2 • h) - v p.1) / p.2 : ℝ) : EReal) :=
          Filter.mem_inf_of_right (Filter.mem_principal_self _)
        exact (hmem.filter_mono inf_le_left).mono fun p hp ↦ EReal.coe_lt_coe_iff.1 hp
      have hG_close : ∀ᶠ p in 𝓖, ⟪c' h, sel p⟫_ℝ < ⟪c' h, ystar⟫_ℝ + ε / 2 :=
        hG_inn.eventually (isOpen_Iio.mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
      have hcontra : ∀ᶠ _ in 𝓖, False := by
        filter_upwards [hG_pos, hG_act_sum, hG_sel_act, hG_sel_K, hG_c, hG_gt, hG_close] with
          p hp_pos hact_sum hsel_a hsel_k hc_p hgt_p hclose_p
        have hle_sum : v (p.1 + p.2 • h) ≤ ⟪c (p.1 + p.2 • h), sel p⟫_ℝ :=
          infEnvelope_le_of_mem hact_sum (mem_activeInfSet_iff.1 hsel_a).1
        have heq_p : v p.1 = ⟪c p.1, sel p⟫_ℝ := (eq_infEnvelope_of_mem_activeInfSet hsel_a).symm
        have hdiff_eq : ⟪c (p.1 + p.2 • h), sel p⟫_ℝ - ⟪c p.1, sel p⟫_ℝ =
            p.2 * ⟪c' h, sel p⟫_ℝ + ⟪c (p.1 + p.2 • h) - c p.1 - p.2 • c' h, sel p⟫_ℝ := by
          rw [← inner_sub_left, ← real_inner_smul_left, ← inner_add_left]
          congr 1; abel
        have hrem_bd : ⟪c (p.1 + p.2 • h) - c p.1 - p.2 • c' h, sel p⟫_ℝ ≤ p.2 * (ε / 2) := by
          have h1 := (abs_le.1 (abs_real_inner_le_norm
            (c (p.1 + p.2 • h) - c p.1 - p.2 • c' h) (sel p))).2
          have h2 : ‖c (p.1 + p.2 • h) - c p.1 - p.2 • c' h‖ * ‖sel p‖ ≤ p.2 * ((η * ‖h‖) * N) := by
            calc ‖c (p.1 + p.2 • h) - c p.1 - p.2 • c' h‖ * ‖sel p‖
                ≤ (η * p.2 * ‖h‖) * N :=
                  mul_le_mul hc_p (hKN (sel p) hsel_k) (norm_nonneg _) (by positivity)
              _ = p.2 * ((η * ‖h‖) * N) := by ring
          have hηN : (η * ‖h‖) * N ≤ ε / 2 := by
            dsimp only [η]
            have h1' : ‖h‖ * N ≤ (N + 1) * (‖h‖ + 1) := by nlinarith [norm_nonneg h]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hηN hp_pos.le]
        have hq_le : (v (p.1 + p.2 • h) - v p.1) / p.2 ≤ ⟪c' h, sel p⟫_ℝ + ε / 2 := by
          rw [div_le_iff₀ hp_pos]; linarith
        have hystar_le : ⟪c' h, ystar⟫_ℝ ≤ ⟪c' h, y_max⟫_ℝ := hy_max_isMax hystar_act
        linarith
      obtain ⟨_, hfalse⟩ := hcontra.exists
      exact hfalse
    generalize z_def : VariationalAnalysis.clarkeDirDeriv v θ₀ h = z at hle_all ⊢
    induction z with
    | bot => exact bot_le
    | top =>
      exfalso
      exact not_le_of_gt (EReal.coe_lt_top _) (hle_all 1 zero_lt_one)
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (hle_all ε hε)
  · have hge_all : ∀ ε > 0, ((⟪c' h, y_max⟫_ℝ - ε : ℝ) : EReal) ≤
        VariationalAnalysis.clarkeDirDeriv v θ₀ h := fun ε hε ↦ by
      let q : ℝ → Θ × ℝ := fun t ↦ (θ₀ - t • h, t)
      have hq_fst : Tendsto (fun t : ℝ ↦ θ₀ - t • h) (𝓝[>] (0 : ℝ)) (𝓝 θ₀) := by
        simpa using (tendsto_const_nhds (x := θ₀)).sub
          ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))))
            |>.smul_const h)
      have hq_tend : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ)) :=
        hq_fst.prodMk tendsto_id
      have hcmp := limsup_comp_le_of_tendsto' hq_tend
        (fun p : Θ × ℝ ↦ (((v (p.1 + p.2 • h) - v p.1) / p.2 : ℝ) : EReal))
      rw [← VariationalAnalysis.clarkeDirDeriv_def] at hcmp
      refine le_trans ?_ hcmp
      refine ereal_le_limsup_of_eventually_le' ?_
      set δ : ℝ := ε / ((‖y_max‖ + 1) * (‖h‖ + 1))
      have hδ_pos : 0 < δ := by positivity
      have hrem_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ‖c (θ₀ - t • h) - c θ₀ - c' (-(t • h))‖ ≤ δ * ‖-(t • h)‖ := by
        have hrem0 := (Asymptotics.isLittleO_iff.1
          (hasFDerivAt_iff_isLittleO.1 hc.hasFDerivAt)) hδ_pos
        exact hq_fst.eventually hrem0 |>.mono fun t ht ↦ by
          simpa only [sub_sub_cancel_left] using ht
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi 0), hq_fst.eventually hact, hrem_ev] with
        t (ht_pos : 0 < t) ht_act hrem_t
      have h_plus : θ₀ - t • h + t • h = θ₀ := sub_add_cancel θ₀ (t • h)
      have heq_0 : v (θ₀ - t • h + t • h) = ⟪c θ₀, y_max⟫_ℝ := by
        rw [h_plus]
        exact (eq_infEnvelope_of_mem_activeInfSet hy_max_act).symm
      have hle_t : v (θ₀ - t • h) ≤ ⟪c (θ₀ - t • h), y_max⟫_ℝ :=
        infEnvelope_le_of_mem ht_act.1 (mem_activeInfSet_iff.1 hy_max_act).1
      have hid : ⟪c θ₀, y_max⟫_ℝ - ⟪c (θ₀ - t • h), y_max⟫_ℝ =
          t * ⟪c' h, y_max⟫_ℝ - ⟪c (θ₀ - t • h) - c θ₀ + t • c' h, y_max⟫_ℝ := by
        rw [← inner_sub_left, ← real_inner_smul_left, ← inner_sub_left]
        congr 1
        abel
      have hcs : |⟪c (θ₀ - t • h) - c θ₀ + t • c' h, y_max⟫_ℝ| ≤
          ‖c (θ₀ - t • h) - c θ₀ + t • c' h‖ * ‖y_max‖ := abs_real_inner_le_norm _ _
      have hnorm_bd : ‖c (θ₀ - t • h) - c θ₀ + t • c' h‖ ≤ δ * t * ‖h‖ := by
        rw [c'.map_neg, c'.map_smul, sub_neg_eq_add, norm_neg, norm_smul,
          Real.norm_of_nonneg ht_pos.le] at hrem_t
        linarith
      have hδy : (δ * ‖h‖) * ‖y_max‖ ≤ ε := by
        dsimp only [δ]
        have h1 : ‖h‖ * ‖y_max‖ ≤ (‖y_max‖ + 1) * (‖h‖ + 1) := by
          nlinarith [norm_nonneg h, norm_nonneg y_max]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have hbd_mul : ⟪c (θ₀ - t • h) - c θ₀ + t • c' h, y_max⟫_ℝ ≤ t * ε := by
        have h1 := (abs_le.1 hcs).2
        have h2 : ‖c (θ₀ - t • h) - c θ₀ + t • c' h‖ * ‖y_max‖ ≤ (δ * t * ‖h‖) * ‖y_max‖ :=
          mul_le_mul_of_nonneg_right hnorm_bd (norm_nonneg _)
        have h3 : (δ * t * ‖h‖) * ‖y_max‖ = t * ((δ * ‖h‖) * ‖y_max‖) := by ring
        have h4 : t * ((δ * ‖h‖) * ‖y_max‖) ≤ t * ε := mul_le_mul_of_nonneg_left hδy ht_pos.le
        linarith
      rw [EReal.coe_le_coe_iff, le_div_iff₀ ht_pos]
      change (⟪c' h, y_max⟫_ℝ - ε) * t ≤ v ((q t).1 + (q t).2 • h) - v (q t).1
      dsimp only [q]
      linarith
    generalize z_def : VariationalAnalysis.clarkeDirDeriv v θ₀ h = z at hge_all ⊢
    induction z with
    | bot =>
      exfalso
      exact not_le_of_gt (EReal.bot_lt_coe _) (hge_all 1 zero_lt_one)
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      linarith [EReal.coe_le_coe_iff.1 (hge_all ε hε)]

/-- **Clarke directional derivative (`sSup` form)** of `infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)`. -/
theorem clarkeDirDeriv_infEnvelope_inner_eq_sSup {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ}
    (hc : HasStrictFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    (h : Θ) :
    VariationalAnalysis.clarkeDirDeriv (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ h =
      ((sSup ((fun y : E ↦ ⟪c' h, y⟫_ℝ) ''
        activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) : ℝ) : EReal) := by
  obtain ⟨M, hM_great, hM_eq⟩ :=
    isGreatest_clarkeDirDeriv_infEnvelope_inner hY hK hc hact h
  rw [hM_eq, hM_great.csSup_eq]

/-- **Optimal coordinate subdifferential membership**: every optimal coordinate
`y ∈ activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀` produces a Clarke subgradient
`(innerSL ℝ y).comp c' ∈ clarkeSubdiff v θ₀`. -/
theorem mem_clarkeSubdiff_infEnvelope_inner {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ}
    (hc : HasStrictFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    {y : E} (hy : y ∈ activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) :
    (innerSL ℝ y).comp c' ∈
      VariationalAnalysis.clarkeSubdiff (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ := by
  rw [VariationalAnalysis.mem_clarkeSubdiff_iff]
  intro h
  obtain ⟨M, hM_great, hM_eq⟩ := isGreatest_clarkeDirDeriv_infEnvelope_inner hY hK hc hact h
  rw [hM_eq, EReal.coe_le_coe_iff, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_comm]
  exact hM_great.2 ⟨y, hy, rfl⟩

private lemma tendsto_add_smul_nhds_prod_gt (θ₀ h : Θ) :
    Tendsto (fun p : Θ × ℝ ↦ p.1 + p.2 • h) (𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 θ₀) := by
  have hcont : Continuous (fun p : Θ × ℝ ↦ p.1 + p.2 • h) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have h0 : Tendsto (fun p : Θ × ℝ ↦ p.1 + p.2 • h) (𝓝 (θ₀, (0 : ℝ))) (𝓝 θ₀) := by
    simpa using hcont.tendsto (θ₀, (0 : ℝ))
  exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)

private lemma mem_clarkeSubdiff_comp_of_hasStrictDerivAt_nonneg {v : Θ → ℝ} {θ₀ : Θ}
    (hv : VariationalAnalysis.IsLocallyLipschitzAt v θ₀) {ψ : ℝ → ℝ} {g : ℝ}
    (hg : 0 ≤ g) (hψ : HasStrictDerivAt ψ g (v θ₀)) {ξ : Θ →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.clarkeSubdiff v θ₀) :
    g • ξ ∈ VariationalAnalysis.clarkeSubdiff (ψ ∘ v) θ₀ := by
  obtain ⟨Lv, hLv⟩ := hv
  have hLv_nn : 0 ≤ Lv := hLv.nonneg
  have hv_cont : ContinuousAt v θ₀ := hLv.continuousAt
  rw [VariationalAnalysis.mem_clarkeSubdiff_iff] at hξ ⊢
  intro h
  have h_quot_all : ∀ ε > 0, ∀ᶠ p : Θ × ℝ in 𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ),
      g * ((v (p.1 + p.2 • h) - v p.1) / p.2) - ε * Lv * ‖h‖ ≤
        (ψ (v (p.1 + p.2 • h)) - ψ (v p.1)) / p.2 := fun ε hε ↦ by
    have hψ_fderiv : HasStrictFDerivAt ψ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g)
        (v θ₀) := hψ.hasStrictFDerivAt
    obtain ⟨U, hU_nhds, hU_lip⟩ := hLv.2
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1 (hψ_fderiv.isLittleO.bound hε)
    have hsum_tend := tendsto_add_smul_nhds_prod_gt θ₀ h
    have hV1 : ∀ᶠ θ in 𝓝 θ₀, v θ ∈ Metric.ball (v θ₀) δ :=
      hv_cont.eventually (Metric.ball_mem_nhds _ hδ_pos)
    filter_upwards [prod_mem_prod hV1 (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))),
      hsum_tend.eventually hV1, tendsto_fst.eventually hU_nhds,
      hsum_tend.eventually hU_nhds] with p hp1 hv2 hpU hsumU
    have hp_pos : 0 < p.2 := hp1.2
    have hbd := hδ_ball (show (v (p.1 + p.2 • h), v p.1) ∈ Metric.ball (v θ₀, v θ₀) δ by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hv2 hp1.1)
    change ‖ψ (v (p.1 + p.2 • h)) - ψ (v p.1) -
        (v (p.1 + p.2 • h) - v p.1) * g‖ ≤ ε * ‖v (p.1 + p.2 • h) - v p.1‖ at hbd
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbd
    have hlip : |v (p.1 + p.2 • h) - v p.1| ≤ Lv * (p.2 * ‖h‖) := by
      simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp_pos.le] using
        hU_lip (p.1 + p.2 • h) hsumU p.1 hpU
    have hprod : ε * |v (p.1 + p.2 • h) - v p.1| ≤ p.2 * (ε * Lv * ‖h‖) := by
      have h1 := mul_le_mul_of_nonneg_left hlip hε.le
      linarith [show ε * (Lv * (p.2 * ‖h‖)) = p.2 * (ε * Lv * ‖h‖) by ring]
    have hlo := (abs_le.1 hbd).1
    rw [le_div_iff₀ hp_pos]
    have hmul : g * ((v (p.1 + p.2 • h) - v p.1) / p.2) * p.2 =
        g * (v (p.1 + p.2 • h) - v p.1) := by field_simp
    nlinarith
  have h_le : ∀ ε > 0, ((g * ξ h - ε * Lv * ‖h‖ : ℝ) : EReal) ≤
      VariationalAnalysis.clarkeDirDeriv (ψ ∘ v) θ₀ h := fun ε hε ↦ by
    have h_quot := h_quot_all ε hε
    rcases eq_or_lt_of_le hg with rfl | hg_pos
    · rw [VariationalAnalysis.clarkeDirDeriv_def]
      refine ereal_le_limsup_of_eventually_le' (h_quot.mono fun p hp ↦ ?_)
      rw [EReal.coe_le_coe_iff]
      simp only [zero_mul, zero_sub, Function.comp_apply] at hp ⊢
      linarith
    · by_contra hnot
      rw [not_le] at hnot
      have hnot_str : ∃ η > 0, VariationalAnalysis.clarkeDirDeriv (ψ ∘ v) θ₀ h <
          ((g * ξ h - ε * Lv * ‖h‖ - g * η : ℝ) : EReal) := by
        generalize z0_def : VariationalAnalysis.clarkeDirDeriv (ψ ∘ v) θ₀ h = z0 at hnot
        induction z0 with
        | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
        | top => exact False.elim (not_lt_of_ge le_top hnot)
        | coe s =>
          rw [EReal.coe_lt_coe_iff] at hnot
          refine ⟨(g * ξ h - ε * Lv * ‖h‖ - s) / (2 * g), by positivity, ?_⟩
          rw [EReal.coe_lt_coe_iff]
          have hmul : g * ((g * ξ h - ε * Lv * ‖h‖ - s) / (2 * g)) =
              (g * ξ h - ε * Lv * ‖h‖ - s) / 2 := by field_simp
          linarith
      obtain ⟨η, hη_pos, hη_lt⟩ := hnot_str
      have hlt_ev2 : ∀ᶠ p : Θ × ℝ in 𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ),
          (((ψ (v (p.1 + p.2 • h)) - ψ (v p.1)) / p.2 : ℝ) : EReal) <
            ((g * ξ h - ε * Lv * ‖h‖ - g * η : ℝ) : EReal) :=
        eventually_lt_of_limsup_lt (by simpa [VariationalAnalysis.clarkeDirDeriv_def] using hη_lt)
      have hv_le2 : VariationalAnalysis.clarkeDirDeriv v θ₀ h ≤ ((ξ h - η : ℝ) : EReal) := by
        rw [VariationalAnalysis.clarkeDirDeriv_def]
        refine ereal_limsup_le_of_eventually_le' ?_
        filter_upwards [hlt_ev2, h_quot] with p hp_lt hp_quot
        rw [EReal.coe_le_coe_iff]
        have hp_lt' : (ψ (v (p.1 + p.2 • h)) - ψ (v p.1)) / p.2 <
            g * ξ h - ε * Lv * ‖h‖ - g * η := EReal.coe_lt_coe_iff.1 hp_lt
        nlinarith
      have hcontra_v := (hξ h).trans hv_le2
      rw [EReal.coe_le_coe_iff] at hcontra_v
      linarith
  generalize z_def : VariationalAnalysis.clarkeDirDeriv (ψ ∘ v) θ₀ h = z at h_le ⊢
  induction z with
  | bot =>
    exfalso
    exact not_le_of_gt (EReal.bot_lt_coe _) (h_le 1 zero_lt_one)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    change g * ξ h ≤ r
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hε := EReal.coe_le_coe_iff.1 (h_le (δ / (Lv * ‖h‖ + 1)) (by positivity))
    have hbd : δ / (Lv * ‖h‖ + 1) * Lv * ‖h‖ ≤ δ := by
      have hnn : Lv * ‖h‖ ≤ Lv * ‖h‖ + 1 := by linarith
      calc δ / (Lv * ‖h‖ + 1) * Lv * ‖h‖
          = δ * ((Lv * ‖h‖) / (Lv * ‖h‖ + 1)) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hnn) hδ.le
        _ = δ := mul_one δ
    linarith

/-- **General Clarke scalar pullback chain rule**: if `v : Θ → ℝ` is locally Lipschitz at `θ₀`
and `ψ : ℝ → ℝ` has strict derivative `g` at `v θ₀`, then `ξ ∈ clarkeSubdiff v θ₀` implies
`g • ξ ∈ clarkeSubdiff (ψ ∘ v) θ₀`. -/
theorem mem_clarkeSubdiff_comp_of_hasStrictDerivAt {v : Θ → ℝ} {θ₀ : Θ}
    (hv : VariationalAnalysis.IsLocallyLipschitzAt v θ₀) {ψ : ℝ → ℝ} {g : ℝ}
    (hψ : HasStrictDerivAt ψ g (v θ₀)) {ξ : Θ →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.clarkeSubdiff v θ₀) :
    g • ξ ∈ VariationalAnalysis.clarkeSubdiff (ψ ∘ v) θ₀ := by
  rcases le_total 0 g with hg | hg
  · exact mem_clarkeSubdiff_comp_of_hasStrictDerivAt_nonneg hv hg hψ hξ
  · have hng : 0 ≤ -g := neg_nonneg.2 hg
    have hneg_ψ : HasStrictDerivAt (-ψ) (-g) (v θ₀) := hψ.neg
    have hmem := mem_clarkeSubdiff_comp_of_hasStrictDerivAt_nonneg hv hng hneg_ψ hξ
    have hfun : (-ψ) ∘ v = -(ψ ∘ v) := rfl
    rw [hfun, VariationalAnalysis.clarkeSubdiff_neg, Set.mem_neg, neg_smul, neg_neg] at hmem
    exact hmem

/-- **Clarke scalar pullback for conic inner-product envelopes**: for every optimal coordinate
`y ∈ activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀` and strictly differentiable `ψ` at `v θ₀`,
`g • ((innerSL ℝ y).comp c') ∈ clarkeSubdiff (ψ ∘ v) θ₀`. -/
theorem mem_clarkeSubdiff_comp_infEnvelope_inner {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ}
    (hc : HasStrictFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    {ψ : ℝ → ℝ} {g : ℝ}
    (hψ : HasStrictDerivAt ψ g (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀))
    {y : E} (hy : y ∈ activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) :
    g • ((innerSL ℝ y).comp c') ∈
      VariationalAnalysis.clarkeSubdiff (ψ ∘ infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ :=
  mem_clarkeSubdiff_comp_of_hasStrictDerivAt
    (isLocallyLipschitzAt_infEnvelope_inner hK hc hact) hψ
    (mem_clarkeSubdiff_infEnvelope_inner hY hK hc hact hy)

end ClarkeSensitivity

section ClarkeSensitivityHilbertGrad

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- **Hilbert-space Clarke scalar pullback chain rule**: if `v : Θ → ℝ` is locally Lipschitz at
`θ₀` and `ψ : ℝ → ℝ` has strict derivative `g` at `v θ₀`, then `w ∈ clarkeGradSubdiff v θ₀`
implies `g • w ∈ clarkeGradSubdiff (ψ ∘ v) θ₀`. -/
theorem mem_clarkeGradSubdiff_comp_of_hasStrictDerivAt {v : Θ → ℝ} {θ₀ : Θ}
    (hv : VariationalAnalysis.IsLocallyLipschitzAt v θ₀) {ψ : ℝ → ℝ} {g : ℝ}
    (hψ : HasStrictDerivAt ψ g (v θ₀)) {w : Θ}
    (hw : w ∈ VariationalAnalysis.clarkeGradSubdiff v θ₀) :
    g • w ∈ VariationalAnalysis.clarkeGradSubdiff (ψ ∘ v) θ₀ := by
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, map_smul]
  exact mem_clarkeSubdiff_comp_of_hasStrictDerivAt hv hψ hw

end ClarkeSensitivityHilbertGrad

section ClarkeSensitivityHilbertConic

variable {Θ E : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Optimal coordinate gradient subdifferential membership** on Hilbert spaces: every
optimal coordinate `y` produces `c'.adjoint y ∈ clarkeGradSubdiff v θ₀`. -/
theorem mem_clarkeGradSubdiff_infEnvelope_inner {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ} (hc : HasStrictFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    {y : E} (hy : y ∈ activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) :
    c'.adjoint y ∈
      VariationalAnalysis.clarkeGradSubdiff (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ := by
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, ← ContinuousLinearMap.innerSL_apply_comp]
  exact mem_clarkeSubdiff_infEnvelope_inner hY hK hc hact hy

/-- **Hilbert-space Clarke scalar pullback for conic inner-product envelopes**: for every optimal
coordinate `y ∈ activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀`,
`g • c'.adjoint y ∈ clarkeGradSubdiff (ψ ∘ v) θ₀`. -/
theorem mem_clarkeGradSubdiff_comp_infEnvelope_inner {Y K : Set E} (hY : IsClosed Y)
    (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ} (hc : HasStrictFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K)
    {ψ : ℝ → ℝ} {g : ℝ}
    (hψ : HasStrictDerivAt ψ g (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀))
    {y : E} (hy : y ∈ activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) :
    g • c'.adjoint y ∈
      VariationalAnalysis.clarkeGradSubdiff (ψ ∘ infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ :=
  mem_clarkeGradSubdiff_comp_of_hasStrictDerivAt
    (isLocallyLipschitzAt_infEnvelope_inner hK hc hact) hψ
    (mem_clarkeGradSubdiff_infEnvelope_inner hY hK hc hact hy)

/-- **Exact Clarke generalized gradient of `infEnvelope` in finite dimensions**:
`clarkeGradSubdiff v θ₀ = convexHull ℝ (c'.adjoint '' activeInfSet Y ... θ₀)`. -/
theorem clarkeGradSubdiff_infEnvelope_inner_eq_convexHull [FiniteDimensional ℝ Θ]
    {Y K : Set E} (hY : IsClosed Y) (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ}
    (hc : HasStrictFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K) :
    VariationalAnalysis.clarkeGradSubdiff (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ =
      convexHull ℝ (c'.adjoint '' activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) := by
  let φ : Θ → E → ℝ := fun θ y ↦ ⟪c θ, y⟫_ℝ
  let v := infEnvelope Y φ
  let S : Set Θ := c'.adjoint '' activeInfSet Y φ θ₀
  have hact₀ := hact.self_of_nhds
  have hY₀_comp : IsCompact (activeInfSet Y φ θ₀) :=
    isCompact_activeInfSet hY hK hact₀.2
      (fun _ _ ↦ (continuous_const.inner continuous_id : Continuous fun y : E ↦ ⟪c θ₀, y⟫_ℝ)
        |>.continuousWithinAt)
  have hS_ne : S.Nonempty := hact₀.1.image _
  have hS_comp : IsCompact S := hY₀_comp.image c'.adjoint.continuous
  have hK_comp : IsCompact (convexHull ℝ S) := IsCompact.convexHull hS_comp
  refine Set.Subset.antisymm ?_
    (convexHull_min ?_ (VariationalAnalysis.convex_clarkeGradSubdiff v θ₀))
  · intro g hg
    by_contra hg_not
    obtain ⟨h, ε, hε_pos, hsep⟩ :=
      exists_strict_sep_margin_of_notMem_compact_convex' hS_ne.convexHull hK_comp
        (convex_convexHull ℝ S) hg_not
    obtain ⟨M, hM_great, hM_eq⟩ := isGreatest_clarkeDirDeriv_infEnvelope_inner hY hK hc hact h
    have hM_le : M ≤ ⟪g, h⟫_ℝ - ε := by
      obtain ⟨y, hy_act, hy_eq⟩ := hM_great.1
      dsimp only at hy_eq
      calc M = ⟪c' h, y⟫_ℝ := hy_eq.symm
        _ = ⟪y, c' h⟫_ℝ := real_inner_comm _ _
        _ = ⟪c'.adjoint y, h⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left c' h y).symm
        _ ≤ ⟪g, h⟫_ℝ - ε := hsep (c'.adjoint y) (subset_convexHull ℝ S ⟨y, hy_act, rfl⟩)
    have hgh : (⟪g, h⟫_ℝ : EReal) ≤ VariationalAnalysis.clarkeDirDeriv v θ₀ h :=
      (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.1 hg) h
    rw [hM_eq, EReal.coe_le_coe_iff] at hgh
    linarith
  · rintro _ ⟨y, hy_act, rfl⟩
    exact mem_clarkeGradSubdiff_infEnvelope_inner hY hK hc hact hy_act

/-- **Finite-dimensional dual-space Clarke subdifferential identity**:
`clarkeSubdiff v θ₀ = convexHull ℝ ((fun y ↦ (innerSL ℝ y).comp c') '' activeInfSet Y ... θ₀)`. -/
theorem clarkeSubdiff_infEnvelope_inner_eq_convexHull [FiniteDimensional ℝ Θ]
    {Y K : Set E} (hY : IsClosed Y) (hK : IsCompact K) {c : Θ → E} {c' : Θ →L[ℝ] E} {θ₀ : Θ}
    (hc : HasStrictFDerivAt c c' θ₀)
    (hact : ∀ᶠ θ in 𝓝 θ₀,
      (activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ).Nonempty ∧
      activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ ⊆ K) :
    VariationalAnalysis.clarkeSubdiff (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ =
      convexHull ℝ ((fun y : E ↦ (innerSL ℝ y).comp c') ''
        activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀) := by
  let S : Set Θ := c'.adjoint '' activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀
  have hgrad := clarkeGradSubdiff_infEnvelope_inner_eq_convexHull hY hK hc hact
  have himg : (innerSL ℝ : Θ → Θ →L[ℝ] ℝ) '' S =
      (fun y : E ↦ (innerSL ℝ y).comp c') '' activeInfSet Y (fun θ y ↦ ⟪c θ, y⟫_ℝ) θ₀ := by
    ext ξ
    simp only [Set.mem_image, S]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, ContinuousLinearMap.innerSL_apply_comp y c'⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨c'.adjoint y, ⟨y, hy, rfl⟩, (ContinuousLinearMap.innerSL_apply_comp y c').symm⟩
  have hpre : VariationalAnalysis.clarkeSubdiff (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ =
      (innerSL ℝ : Θ → Θ →L[ℝ] ℝ) ''
        VariationalAnalysis.clarkeGradSubdiff (infEnvelope Y (fun θ y ↦ ⟪c θ, y⟫_ℝ)) θ₀ := by
    ext ξ
    refine ⟨fun hξ ↦ ?_, ?_⟩
    · refine ⟨(InnerProductSpace.toDual ℝ Θ).symm ξ, ?_, ?_⟩
      · rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
        simpa [ContinuousLinearMap.ext_iff] using hξ
      · ext x; simp [InnerProductSpace.toDual_symm_apply]
    · rintro ⟨g, hg, rfl⟩
      exact hg
  rw [hpre, hgrad, ← himg]
  exact (innerSL ℝ : Θ →L⋆[ℝ] Θ →L[ℝ] ℝ).toLinearMap.image_convexHull S

end ClarkeSensitivityHilbertConic

end Optimization
