/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Danskin–Bonnans–Shapiro Envelope Differentiability

Optimal value functions `optValueFn L Φ u = sInf ((fun x ↦ L x u) '' Φ)` and minimizer sets
`argminSetOn L Φ u = {x ∈ Φ | IsMinOn (fun y ↦ L y u) Φ x}` over compact subsets `Φ` of a
topological space `X`, parameterized by a real normed space `U`:

- Nonemptiness, compactness, continuity, and concavity preservation of `optValueFn` and
  `argminSetOn` over nonempty compact sets `Φ`.
- Topological upper hemicontinuity (`PaperLib.Optimization.exists_nhds_argminSetOn_subset`) without
  requiring Hausdorff separation on `X`.
- Danskin–Bonnans–Shapiro Hadamard directional differentiability
  (`PaperLib.Optimization.tendsto_hadamard_optValueFn`).
- Full Fréchet differentiability (`PaperLib.Optimization.hasFDerivAt_optValueFn_of_unique_min`) and
  one-dimensional differentiability (`PaperLib.Optimization.hasDerivAt_optValueFn_of_unique_min`) at
  unique minimizers.

## Main declarations

- `PaperLib.Optimization.optValueFn`, `PaperLib.Optimization.argminSetOn`,
  `PaperLib.Optimization.argminSetOn_nonempty`, `PaperLib.Optimization.isCompact_argminSetOn`,
  `PaperLib.Optimization.continuous_optValueFn`, `PaperLib.Optimization.concaveOn_optValueFn`,
  `PaperLib.Optimization.exists_nhds_argminSetOn_subset`.
- `PaperLib.Optimization.tendsto_hadamard_optValueFn`,
  `PaperLib.Optimization.hasFDerivAt_optValueFn_of_unique_min`,
  `PaperLib.Optimization.hasDerivAt_optValueFn_of_unique_min`.
-/

public section

noncomputable section

open Filter Set Topology Metric

namespace PaperLib.Optimization

section RawDefs

variable {X U : Type*}

/-- Parametric optimal value function `u ↦ sInf ((fun x ↦ L x u) '' Φ)`. -/
@[expose] def optValueFn (L : X → U → ℝ) (Φ : Set X) (u : U) : ℝ :=
  sInf ((fun x ↦ L x u) '' Φ)

theorem optValueFn_def (L : X → U → ℝ) (Φ : Set X) (u : U) :
    optValueFn L Φ u = sInf ((fun x ↦ L x u) '' Φ) := rfl

/-- Set of global minimizers of `x ↦ L x u` on `Φ`. -/
@[expose] def argminSetOn (L : X → U → ℝ) (Φ : Set X) (u : U) : Set X :=
  {x ∈ Φ | IsMinOn (fun y ↦ L y u) Φ x}

theorem argminSetOn_def (L : X → U → ℝ) (Φ : Set X) (u : U) :
    argminSetOn L Φ u = {x ∈ Φ | IsMinOn (fun y ↦ L y u) Φ x} := rfl

@[simp, grind =]
theorem mem_argminSetOn_iff {L : X → U → ℝ} {Φ : Set X} {u : U} {x : X} :
    x ∈ argminSetOn L Φ u ↔ x ∈ Φ ∧ IsMinOn (fun y ↦ L y u) Φ x := Iff.rfl

theorem argminSetOn_subset (L : X → U → ℝ) (Φ : Set X) (u : U) : argminSetOn L Φ u ⊆ Φ :=
  fun _ hx ↦ hx.1

theorem optValueFn_le {L : X → U → ℝ} {Φ : Set X} {u : U}
    (hbdd : BddBelow ((fun x ↦ L x u) '' Φ)) {x : X} (hx : x ∈ Φ) :
    optValueFn L Φ u ≤ L x u :=
  csInf_le hbdd (mem_image_of_mem _ hx)

theorem le_optValueFn {L : X → U → ℝ} {Φ : Set X} {u : U} (hne : Φ.Nonempty)
    {c : ℝ} (hc : ∀ x ∈ Φ, c ≤ L x u) : c ≤ optValueFn L Φ u :=
  le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hc x hx)

theorem optValueFn_eq_of_mem_argminSetOn {L : X → U → ℝ} {Φ : Set X} {u : U} {x : X}
    (hx : x ∈ argminSetOn L Φ u) : optValueFn L Φ u = L x u :=
  le_antisymm (csInf_le ⟨L x u, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 hy⟩
    (mem_image_of_mem _ hx.1)) (le_csInf ⟨L x u, mem_image_of_mem _ hx.1⟩
    (by rintro _ ⟨y, hy, rfl⟩; exact hx.2 hy))

/-- Pointwise infimum over nonempty `Φ` preserves concavity on convex `s` when bounded below. -/
theorem concaveOn_optValueFn [AddCommMonoid U] [Module ℝ U] {L : X → U → ℝ} {Φ : Set X}
    {s : Set U} (hne : Φ.Nonempty) (hconc : ∀ x ∈ Φ, ConcaveOn ℝ s (L x))
    (hbdd : ∀ u ∈ s, BddBelow ((fun x ↦ L x u) '' Φ)) :
    ConcaveOn ℝ s (optValueFn L Φ) := by
  refine ⟨?_, fun u hu v hv a b ha hb hab ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    exact (hconc x₀ hx₀).1
  · simp only [smul_eq_mul]
    refine le_optValueFn hne fun x hx ↦ ?_
    have h1 := optValueFn_le (hbdd u hu) hx
    have h2 := optValueFn_le (hbdd v hv) hx
    have hcx := (hconc x hx).2 hu hv ha hb hab
    simp only [smul_eq_mul] at hcx
    nlinarith

end RawDefs

section Setup

variable {X U : Type*} [TopologicalSpace X]

/-- Nonemptiness of `argminSetOn L Φ u` when `Φ` is nonempty compact and `x ↦ L x u` is continuous
on `Φ`. -/
theorem argminSetOn_nonempty {L : X → U → ℝ} {Φ : Set X} {u : U}
    (hne : Φ.Nonempty) (hΦ : IsCompact Φ) (hL : ContinuousOn (fun x ↦ L x u) Φ) :
    (argminSetOn L Φ u).Nonempty :=
  hΦ.exists_isMinOn hne hL

/-- Compactness of `argminSetOn L Φ u` when `Φ` is compact and `x ↦ L x u` is continuous. -/
theorem isCompact_argminSetOn {L : X → U → ℝ} {Φ : Set X} {u : U}
    (hΦ : IsCompact Φ) (hL : Continuous (fun x ↦ L x u)) :
    IsCompact (argminSetOn L Φ u) := by
  rcases Φ.eq_empty_or_nonempty with rfl | _hne
  · simp [argminSetOn]
  have heq : argminSetOn L Φ u = Φ ∩ {x : X | L x u ≤ optValueFn L Φ u} := by
    ext x
    refine ⟨fun hx ↦ ⟨hx.1, (optValueFn_eq_of_mem_argminSetOn hx).ge⟩, fun ⟨hxΦ, hle⟩ ↦ ?_⟩
    refine ⟨hxΦ, fun y hy ↦ hle.trans (optValueFn_le (hΦ.image_of_continuousOn
      hL.continuousOn).bddBelow hy)⟩
  rw [heq]
  exact hΦ.inter_right (isClosed_le hL continuous_const)

private lemma compact_fiber_open_cover [TopologicalSpace U] {β : Type*} [PseudoMetricSpace β]
    {F : X × U → β} {K : Set X} (u₀ : U) (hK : IsCompact K) (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Set X) (W : Set U), IsOpen V ∧ IsOpen W ∧ K ⊆ V ∧ u₀ ∈ W ∧
      ∀ x' ∈ V, ∀ u ∈ W, ∃ x ∈ K,
        dist (F (x', u)) (F (x, u₀)) < ε ∧ dist (F (x', u₀)) (F (x, u₀)) < ε := by
  have hcover : ∀ x : K, ∃ (Vx : Set X) (Wx : Set U),
      IsOpen Vx ∧ IsOpen Wx ∧ x.1 ∈ Vx ∧ u₀ ∈ Wx ∧
      ∀ x' ∈ Vx, ∀ u ∈ Wx, dist (F (x', u)) (F (x.1, u₀)) < ε := by
    intro x
    have hmem : F ⁻¹' ball (F (x.1, u₀)) ε ∈ 𝓝 (x.1, u₀) :=
      (isOpen_ball.preimage hF).mem_nhds (mem_ball_self hε)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨V₀, hV₀, W₀, hW₀, hsub⟩ := hmem
    obtain ⟨Vx, hVx_sub, hVx_open, hxVx⟩ := mem_nhds_iff.mp hV₀
    obtain ⟨Wx, hWx_sub, hWx_open, huWx⟩ := mem_nhds_iff.mp hW₀
    exact ⟨Vx, Wx, hVx_open, hWx_open, hxVx, huWx, fun x' hx' u hu ↦
      hsub (mk_mem_prod (hVx_sub hx') (hWx_sub hu))⟩
  choose Vx Wx hVx_open hWx_open hxVx huWx hdist using hcover
  have hKsub : K ⊆ ⋃ x : K, Vx x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxVx ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Vx x) hVx_open hKsub
  refine ⟨⋃ x ∈ s, Vx x, ⋂ x ∈ s, Wx x, isOpen_biUnion fun x _ ↦ hVx_open x,
    s.finite_toSet.isOpen_biInter fun x _ ↦ hWx_open x, hs,
    mem_iInter₂.mpr fun x _ ↦ huWx x, fun x' hx' u hu ↦ ?_⟩
  rw [mem_iUnion₂] at hx'
  obtain ⟨x, hxs, hx'V⟩ := hx'
  exact ⟨x.1, x.2, hdist x x' hx'V u (mem_iInter₂.mp hu x hxs), hdist x x' hx'V u₀ (huWx x)⟩

private lemma tube_uniform_close [TopologicalSpace U] {L : X → U → ℝ} {Φ : Set X} {u₀ : U}
    (hΦ : IsCompact Φ) (hL : Continuous (Function.uncurry L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 u₀, ∀ u ∈ W, ∀ x ∈ Φ, |L x u - L x u₀| < ε := by
  obtain ⟨V, W, -, hWopen, hΦV, huW, hdist⟩ :=
    compact_fiber_open_cover (F := Function.uncurry L) u₀ hΦ hL (half_pos hε)
  refine ⟨W, hWopen.mem_nhds huW, fun u hu x hx ↦ ?_⟩
  obtain ⟨x₁, -, h1, h2⟩ := hdist x (hΦV hx) u hu
  simp only [Function.uncurry_apply_pair] at h1 h2
  rw [← Real.dist_eq]
  exact (dist_triangle_right (L x u) (L x u₀) (L x₁ u₀)).trans_lt (by linarith)

/-- Continuity of `optValueFn L Φ` when `Φ` is nonempty compact and `L` is jointly continuous. -/
theorem continuous_optValueFn [TopologicalSpace U] {L : X → U → ℝ} {Φ : Set X}
    (hne : Φ.Nonempty) (hΦ : IsCompact Φ) (hL : Continuous (Function.uncurry L)) :
    Continuous (optValueFn L Φ) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨W, hW, hclose⟩ := tube_uniform_close hΦ hL (half_pos hε)
  filter_upwards [hW] with u hu
  have hLu_cont : Continuous (fun x ↦ L x u) := hL.comp (continuous_id.prodMk continuous_const)
  have hLu₀_cont : Continuous (fun x ↦ L x u₀) := hL.comp (continuous_id.prodMk continuous_const)
  obtain ⟨x_u, hx_u⟩ := argminSetOn_nonempty hne hΦ hLu_cont.continuousOn
  obtain ⟨x_u₀, hx_u₀⟩ := argminSetOn_nonempty hne hΦ hLu₀_cont.continuousOn
  have h1 : optValueFn L Φ u - optValueFn L Φ u₀ ≤ ε / 2 := by
    have hle : optValueFn L Φ u ≤ L x_u₀ u :=
      optValueFn_le (hΦ.image_of_continuousOn hLu_cont.continuousOn).bddBelow hx_u₀.1
    have heq : optValueFn L Φ u₀ = L x_u₀ u₀ := optValueFn_eq_of_mem_argminSetOn hx_u₀
    have hcl := (abs_lt.mp (hclose u hu x_u₀ hx_u₀.1)).2
    linarith
  have h2 : optValueFn L Φ u₀ - optValueFn L Φ u ≤ ε / 2 := by
    have hle : optValueFn L Φ u₀ ≤ L x_u u₀ :=
      optValueFn_le (hΦ.image_of_continuousOn hLu₀_cont.continuousOn).bddBelow hx_u.1
    have heq : optValueFn L Φ u = L x_u u := optValueFn_eq_of_mem_argminSetOn hx_u
    have hcl := (abs_lt.mp (hclose u hu x_u hx_u.1)).1
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Upper hemicontinuity of `argminSetOn L Φ` on compact `Φ` without requiring Hausdorff
separation on `X`. -/
theorem exists_nhds_argminSetOn_subset [TopologicalSpace U] {L : X → U → ℝ} {Φ : Set X}
    (hΦ : IsCompact Φ) (hL : Continuous (Function.uncurry L)) {u₀ : U} {V : Set X}
    (hV : IsOpen V) (hsub : argminSetOn L Φ u₀ ⊆ V) :
    ∃ W ∈ 𝓝 u₀, ∀ u ∈ W, argminSetOn L Φ u ⊆ V := by
  rcases Φ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨univ, univ_mem, fun u _ x hx ↦ (False.elim hx.1)⟩
  by_cases hK_empty : (Φ \ V).Nonempty
  · have hK : IsCompact (Φ \ V) := hΦ.diff hV
    have hLu₀ : Continuous (fun x ↦ L x u₀) := hL.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x₁, hx₁K, hx₁min⟩ := hK.exists_isMinOn hK_empty hLu₀.continuousOn
    obtain ⟨x₀, hx₀⟩ := argminSetOn_nonempty hne hΦ hLu₀.continuousOn
    have hx₁_not : x₁ ∉ argminSetOn L Φ u₀ := fun h ↦ hx₁K.2 (hsub h)
    have hopt : optValueFn L Φ u₀ < L x₁ u₀ := by
      have hle : optValueFn L Φ u₀ ≤ L x₁ u₀ :=
        optValueFn_le (hΦ.image_of_continuousOn hLu₀.continuousOn).bddBelow hx₁K.1
      refine lt_of_le_of_ne hle fun heq ↦ hx₁_not ⟨hx₁K.1, fun y hy ↦ ?_⟩
      change L x₁ u₀ ≤ L y u₀
      rw [← heq]
      exact optValueFn_le (hΦ.image_of_continuousOn hLu₀.continuousOn).bddBelow hy
    set ε : ℝ := (L x₁ u₀ - optValueFn L Φ u₀) / 3
    have hε : 0 < ε := by positivity
    obtain ⟨W, hW, hclose⟩ := tube_uniform_close hΦ hL hε
    refine ⟨W, hW, fun u hu x hx ↦ ?_⟩
    by_contra hxV
    have hxK : x ∈ Φ \ V := ⟨hx.1, hxV⟩
    have hm : L x₁ u₀ ≤ L x u₀ := hx₁min hxK
    have h1 := (abs_lt.mp (hclose u hu x hx.1)).1
    have h2 := (abs_lt.mp (hclose u hu x₀ hx₀.1)).2
    have hmin_u : L x u ≤ L x₀ u := hx.2 hx₀.1
    have heq₀ : optValueFn L Φ u₀ = L x₀ u₀ := optValueFn_eq_of_mem_argminSetOn hx₀
    have hopt_le : optValueFn L Φ u₀ + 3 * ε = L x₁ u₀ := by dsimp only [ε]; ring
    linarith
  · rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hK_empty
    exact ⟨univ, univ_mem, fun u _ x hx ↦ hK_empty hx.1⟩

end Setup

section Danskin

variable {X U : Type*} [TopologicalSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Danskin–Bonnans–Shapiro Hadamard directional differentiability**: for nonempty compact `Φ`
and jointly continuous `L` and `DuL`, the Hadamard difference quotient of `optValueFn L Φ` at
`u₀` along `(t, d') → (0⁺, d)` converges to `sInf ((fun x ↦ DuL x u₀ d) '' argminSetOn L Φ u₀)`. -/
theorem tendsto_hadamard_optValueFn {L : X → U → ℝ} {DuL : X → U → (U →L[ℝ] ℝ)}
    {Φ : Set X} (hne : Φ.Nonempty) (hΦ : IsCompact Φ)
    (hL : Continuous (Function.uncurry L)) (hDuL : Continuous (Function.uncurry DuL))
    (hderiv : ∀ x ∈ Φ, ∀ u : U, HasFDerivAt (fun v ↦ L x v) (DuL x u) u)
    (u₀ d : U) :
    Tendsto (fun p : ℝ × U ↦ (optValueFn L Φ (u₀ + p.1 • p.2) - optValueFn L Φ u₀) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d)
      (𝓝 (sInf ((fun x ↦ DuL x u₀ d) '' argminSetOn L Φ u₀))) := by
  have hLu₀ : Continuous (fun x ↦ L x u₀) := hL.comp (continuous_id.prodMk continuous_const)
  set M₀ : Set X := argminSetOn L Φ u₀
  set s₀ : ℝ := sInf ((fun x ↦ DuL x u₀ d) '' M₀)
  have hM₀_ne : M₀.Nonempty := argminSetOn_nonempty hne hΦ hLu₀.continuousOn
  have hM₀_comp : IsCompact M₀ := isCompact_argminSetOn hΦ hLu₀
  have hDuL_cont_x : Continuous (fun x ↦ DuL x u₀ d) :=
    (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp
      (hDuL.comp (continuous_id.prodMk continuous_const))
  have hM₀_bdd : BddBelow ((fun x ↦ DuL x u₀ d) '' M₀) :=
    (hM₀_comp.image_of_continuousOn hDuL_cont_x.continuousOn).bddBelow
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Upper bound: pick `x₁ ∈ M₀` nearly achieving `s₀`
  have hlt : s₀ < s₀ + ε / 2 := by linarith
  obtain ⟨y₁, ⟨x₁, hx₁M, rfl⟩, hx₁lt⟩ := exists_lt_of_csInf_lt (hM₀_ne.image _) hlt
  have hd_x₁ : HasFDerivAt (fun v ↦ L x₁ v) (DuL x₁ u₀) u₀ := hderiv x₁ hx₁M.1 u₀
  have h_upper : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d,
      (optValueFn L Φ (u₀ + p.1 • p.2) - optValueFn L Φ u₀) / p.1 < s₀ + ε := by
    have hrem : Tendsto (fun p : ℝ × U ↦
        (L x₁ (u₀ + p.1 • p.2) - L x₁ u₀ - DuL x₁ u₀ (p.1 • p.2)) / p.1)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 0) := by
      have h_littleO := hd_x₁.isLittleO
      rw [Asymptotics.isLittleO_iff] at h_littleO
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hC : 0 < ‖d‖ + 1 := by positivity
      have hev := h_littleO (c := δ / (‖d‖ + 1)) (div_pos hδ hC)
      have hp_small : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d,
          0 < p.1 ∧ ‖p.2‖ < ‖d‖ + 1 ∧ u₀ + p.1 • p.2 ∈ {v | ‖L x₁ v - L x₁ u₀ -
            DuL x₁ u₀ (v - u₀)‖ ≤ δ / (‖d‖ + 1) * ‖v - u₀‖} := by
        have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
        have hbd : ∀ᶠ d' : U in 𝓝 d, ‖d'‖ < ‖d‖ + 1 :=
          (continuous_norm.continuousAt.tendsto).eventually (gt_mem_nhds (by linarith))
        have htend : Tendsto (fun p : ℝ × U ↦ u₀ + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 u₀) := by
          have h0 : Tendsto (fun p : ℝ × U ↦ p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 0) := by
            simpa using (tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)).smul
              (tendsto_snd : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 d))
          simpa using tendsto_const_nhds.add h0
        have hev_p := htend.eventually hev
        have hfst : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, 0 < p.1 :=
          tendsto_fst.eventually hpos
        have hsnd : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, ‖p.2‖ < ‖d‖ + 1 :=
          tendsto_snd.eventually hbd
        exact hfst.and (hsnd.and hev_p)
      filter_upwards [hp_small] with p ⟨ht0, hd'bd, hest⟩
      simp only [add_sub_cancel_left] at hest
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
      have hnorm : ‖p.1 • p.2‖ = p.1 * ‖p.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
      rw [hnorm] at hest
      have hmul : δ / (‖d‖ + 1) * (p.1 * ‖p.2‖) < δ * p.1 := by
        have h1 : δ / (‖d‖ + 1) * ‖p.2‖ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
          nlinarith
        nlinarith
      exact hest.trans_lt (by simpa [Real.norm_eq_abs] using hmul)
    have hlin : Tendsto (fun p : ℝ × U ↦ DuL x₁ u₀ p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 (DuL x₁ u₀ d)) :=
      (DuL x₁ u₀).continuous.continuousAt.tendsto.comp tendsto_snd
    have hsum : Tendsto (fun p : ℝ × U ↦
        (L x₁ (u₀ + p.1 • p.2) - L x₁ u₀) / p.1)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 (0 + DuL x₁ u₀ d)) := by
      have hpos_p : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, 0 < p.1 :=
        tendsto_fst.eventually self_mem_nhdsWithin
      have h_eq : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d,
          (L x₁ (u₀ + p.1 • p.2) - L x₁ u₀ - DuL x₁ u₀ (p.1 • p.2)) / p.1 + DuL x₁ u₀ p.2 =
          (L x₁ (u₀ + p.1 • p.2) - L x₁ u₀) / p.1 := by
        filter_upwards [hpos_p] with p ht
        rw [map_smul, smul_eq_mul]
        field_simp [ht.ne']
        ring
      exact (hrem.add hlin).congr' h_eq
    rw [zero_add] at hsum
    have hlt_ev := hsum.eventually (gt_mem_nhds (by linarith : DuL x₁ u₀ d < s₀ + ε))
    have hpos_p : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, 0 < p.1 :=
      tendsto_fst.eventually self_mem_nhdsWithin
    filter_upwards [hlt_ev, hpos_p] with p hp ht
    have hL_cont : Continuous (fun x ↦ L x (u₀ + p.1 • p.2)) :=
      hL.comp (continuous_id.prodMk continuous_const)
    have hle1 : optValueFn L Φ (u₀ + p.1 • p.2) ≤ L x₁ (u₀ + p.1 • p.2) :=
      optValueFn_le (hΦ.image_of_continuousOn hL_cont.continuousOn).bddBelow hx₁M.1
    have heq1 : optValueFn L Φ u₀ = L x₁ u₀ := optValueFn_eq_of_mem_argminSetOn hx₁M
    have hdiv : (optValueFn L Φ (u₀ + p.1 • p.2) - optValueFn L Φ u₀) / p.1 ≤
        (L x₁ (u₀ + p.1 • p.2) - L x₁ u₀) / p.1 :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    exact hdiv.trans_lt hp
  -- Lower bound: compactness cover of `M₀` for `DuL` + upper hemicontinuity of `argminSetOn` + MVT
  set η : ℝ := ε / (2 * (‖d‖ + 1))
  have hη : 0 < η := by positivity
  obtain ⟨V, W₁, hVopen, hW₁open, hM₀V, huW₁, hDuL_close⟩ :=
    compact_fiber_open_cover u₀ hM₀_comp hDuL hη
  obtain ⟨W₂, hW₂, hargmin_sub⟩ := exists_nhds_argminSetOn_subset hΦ hL hVopen hM₀V
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hW₁open.mem_nhds huW₁)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hW₂
  have h_lower : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d,
      s₀ - ε < (optValueFn L Φ (u₀ + p.1 • p.2) - optValueFn L Φ u₀) / p.1 := by
    have hC_op : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ M₀, ‖DuL x u₀‖ ≤ C := by
      have hcont_norm : Continuous (fun x ↦ ‖DuL x u₀‖) :=
        continuous_norm.comp (hDuL.comp (continuous_id.prodMk continuous_const))
      obtain ⟨xm, -, hxm⟩ := hM₀_comp.exists_isMaxOn hM₀_ne hcont_norm.continuousOn
      refine ⟨max ‖DuL xm u₀‖ 1, by positivity, fun x hx ↦ (hxm hx).trans (le_max_left _ _)⟩
    obtain ⟨C, hCpos, hCbd⟩ := hC_op
    have hp_good : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d,
        0 < p.1 ∧ ‖p.2‖ < ‖d‖ + 1 ∧ p.1 * ‖p.2‖ < min δ₁ δ₂ ∧
        C * ‖p.2 - d‖ < ε / 2 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      have hbd : ∀ᶠ d' : U in 𝓝 d, ‖d'‖ < ‖d‖ + 1 :=
        (continuous_norm.continuousAt.tendsto).eventually (gt_mem_nhds (by linarith))
      have hdiff : ∀ᶠ d' : U in 𝓝 d, C * ‖d' - d‖ < ε / 2 := by
        have ht : Tendsto (fun d' : U ↦ C * ‖d' - d‖) (𝓝 d) (𝓝 (C * ‖d - d‖)) :=
          tendsto_const_nhds.mul
            (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto
        rw [sub_self, norm_zero, mul_zero] at ht
        exact ht.eventually (gt_mem_nhds (half_pos hε))
      have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (‖d‖ + 1) < min δ₁ δ₂ := by
        have ht : Tendsto (fun t : ℝ ↦ t * (‖d‖ + 1)) (𝓝[>] 0) (𝓝 (0 * (‖d‖ + 1))) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
        rw [zero_mul] at ht
        exact ht.eventually (gt_mem_nhds (lt_min hδ₁ hδ₂))
      have hfst : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d,
          0 < p.1 ∧ p.1 * (‖d‖ + 1) < min δ₁ δ₂ :=
        tendsto_fst.eventually (hpos.and hsmall)
      have hsnd : ∀ᶠ p : ℝ × U in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d,
          ‖p.2‖ < ‖d‖ + 1 ∧ C * ‖p.2 - d‖ < ε / 2 :=
        tendsto_snd.eventually (hbd.and hdiff)
      filter_upwards [hfst, hsnd] with p ⟨ht0, hsm⟩ ⟨hdb, hdf⟩
      exact ⟨ht0, hdb, (mul_lt_mul_of_pos_left hdb ht0).trans hsm, hdf⟩
    filter_upwards [hp_good] with p ⟨ht0, hd'bd, hnorm_lt, hCdiff⟩
    set u₁ := u₀ + p.1 • p.2
    have hu₁_ball₂ : u₁ ∈ ball u₀ δ₂ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      exact hnorm_lt.trans_le (min_le_right _ _)
    have hL_u₁ : Continuous (fun x ↦ L x u₁) := hL.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x_p, hx_p⟩ := argminSetOn_nonempty hne hΦ hL_u₁.continuousOn
    have hx_pV : x_p ∈ V := hargmin_sub u₁ (hball₂ hu₁_ball₂) hx_p
    have hline_diff : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ L x_p (u₀ + (s * p.1) • p.2))
          (DuL x_p (u₀ + (s * p.1) • p.2) (p.1 • p.2)) s := by
      intro s _
      have hf1 : HasFDerivAt (fun v ↦ L x_p v) (DuL x_p (u₀ + (s * p.1) • p.2))
          (u₀ + (s * p.1) • p.2) :=
        hderiv x_p hx_p.1 (u₀ + (s * p.1) • p.2)
      have hf2 : HasDerivAt (fun t : ℝ ↦ u₀ + (t * p.1) • p.2) (p.1 • p.2) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * p.1) p.1 s := by
          simpa using (hasDerivAt_id s).mul_const p.1
        simpa [one_smul] using (h1.smul_const p.2).const_add u₀
      exact HasFDerivAt.comp_hasDerivAt s hf1 hf2
    have hcont_line : ContinuousOn (fun s : ℝ ↦ L x_p (u₀ + (s * p.1) • p.2)) (Icc 0 1) := by
      refine (hL.comp (continuous_const.prodMk ?_)).continuousOn
      exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    obtain ⟨θ, hθmem, hθeq⟩ := exists_hasDerivAt_eq_slope
      (fun s : ℝ ↦ L x_p (u₀ + (s * p.1) • p.2))
      (fun s ↦ DuL x_p (u₀ + (s * p.1) • p.2) (p.1 • p.2))
      zero_lt_one hcont_line hline_diff
    simp only [sub_zero, div_one, zero_mul, zero_smul, add_zero, one_mul] at hθeq
    set vθ := u₀ + (θ * p.1) • p.2
    have hvθ_ball₁ : vθ ∈ ball u₀ δ₁ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (mul_nonneg hθmem.1.le ht0.le)]
      have hle : θ * p.1 * ‖p.2‖ ≤ p.1 * ‖p.2‖ := by
        rw [mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg ht0.le (norm_nonneg _)) hθmem.2.le
      exact hle.trans_lt (hnorm_lt.trans_le (min_le_left _ _))
    obtain ⟨x_m, hx_mM, hdist_m, -⟩ := hDuL_close x_p hx_pV vθ (hball₁ hvθ_ball₁)
    have h_op_close : |DuL x_p vθ p.2 - DuL x_m u₀ p.2| < ε / 2 := by
      have h1 : |DuL x_p vθ p.2 - DuL x_m u₀ p.2| ≤ ‖DuL x_p vθ - DuL x_m u₀‖ * ‖p.2‖ := by
        simpa using (DuL x_p vθ - DuL x_m u₀).le_opNorm p.2
      have h2 : ‖DuL x_p vθ - DuL x_m u₀‖ < η := by
        simpa [dist_eq_norm] using hdist_m
      have h3 : ‖DuL x_p vθ - DuL x_m u₀‖ * ‖p.2‖ < η * (‖d‖ + 1) := by
        rcases eq_or_ne ‖p.2‖ 0 with hp0 | hp0
        · rw [hp0, mul_zero]; positivity
        · have : 0 < ‖p.2‖ := lt_of_le_of_ne (norm_nonneg _) hp0.symm
          exact (mul_lt_mul_of_pos_right h2 this).trans (mul_lt_mul_of_pos_left hd'bd hη)
      have h4 : η * (‖d‖ + 1) = ε / 2 := by
        dsimp only [η]; field_simp [(by positivity : ‖d‖ + 1 ≠ 0)]
      exact h1.trans_lt (h3.trans_eq h4)
    have h_d_close : |DuL x_m u₀ p.2 - DuL x_m u₀ d| < ε / 2 := by
      have h1 : |DuL x_m u₀ p.2 - DuL x_m u₀ d| ≤ ‖DuL x_m u₀‖ * ‖p.2 - d‖ := by
        simpa [← map_sub] using (DuL x_m u₀).le_opNorm (p.2 - d)
      exact h1.trans_lt
        ((mul_le_mul_of_nonneg_right (hCbd x_m hx_mM) (norm_nonneg _)).trans_lt hCdiff)
    have hs₀_le : s₀ ≤ DuL x_m u₀ d := csInf_le hM₀_bdd (mem_image_of_mem _ hx_mM)
    have h_val_ge : L x_p u₁ - L x_p u₀ ≤ optValueFn L Φ u₁ - optValueFn L Φ u₀ := by
      have heq : optValueFn L Φ u₁ = L x_p u₁ := optValueFn_eq_of_mem_argminSetOn hx_p
      have hle : optValueFn L Φ u₀ ≤ L x_p u₀ :=
        optValueFn_le (hΦ.image_of_continuousOn hLu₀.continuousOn).bddBelow hx_p.1
      linarith
    have h_slope_eq : (L x_p u₁ - L x_p u₀) / p.1 = DuL x_p vθ p.2 := by
      have h := hθeq.symm
      rw [map_smul, smul_eq_mul] at h
      rw [h]
      field_simp [ht0.ne']
    have h_div_ge : DuL x_p vθ p.2 ≤ (optValueFn L Φ u₁ - optValueFn L Φ u₀) / p.1 :=
      h_slope_eq ▸ div_le_div_of_nonneg_right h_val_ge ht0.le
    linarith [(abs_lt.mp h_op_close).1, (abs_lt.mp h_d_close).1]
  filter_upwards [h_upper, h_lower] with p hup hlo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Danskin–Bonnans–Shapiro Fréchet differentiability at unique minimizers**: if `x₀ ∈ Φ` is
the unique minimizer of `L · u₀` on compact `Φ`, then `optValueFn L Φ` is Fréchet
differentiable at `u₀` with derivative `DuL x₀ u₀`. -/
theorem hasFDerivAt_optValueFn_of_unique_min {L : X → U → ℝ} {DuL : X → U → (U →L[ℝ] ℝ)}
    {Φ : Set X} (hΦ : IsCompact Φ) (hL : Continuous (Function.uncurry L))
    (hDuL : Continuous (Function.uncurry DuL))
    (hderiv : ∀ x ∈ Φ, ∀ u : U, HasFDerivAt (fun v ↦ L x v) (DuL x u) u)
    {u₀ : U} {x₀ : X} (hx₀ : x₀ ∈ Φ)
    (hmin : IsMinOn (fun x ↦ L x u₀) Φ x₀)
    (huniq : ∀ x ∈ Φ, IsMinOn (fun y ↦ L y u₀) Φ x → x = x₀) :
    HasFDerivAt (optValueFn L Φ) (DuL x₀ u₀) u₀ := by
  have hne : Φ.Nonempty := ⟨x₀, hx₀⟩
  have hLu₀ : Continuous (fun x ↦ L x u₀) := hL.comp (continuous_id.prodMk continuous_const)
  have hx₀_opt : optValueFn L Φ u₀ = L x₀ u₀ := optValueFn_eq_of_mem_argminSetOn ⟨hx₀, hmin⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  have h_upper := (hderiv x₀ hx₀ u₀).isLittleO
  rw [Asymptotics.isLittleO_iff] at h_upper
  have h_up_nhds : ∀ᶠ h : U in 𝓝 0,
      optValueFn L Φ (u₀ + h) - optValueFn L Φ u₀ - DuL x₀ u₀ h ≤ c * ‖h‖ := by
    have htend : Tendsto (fun h : U ↦ u₀ + h) (𝓝 0) (𝓝 u₀) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : U ↦ u₀) (𝓝 0) (𝓝 u₀)).add tendsto_id
    filter_upwards [htend.eventually (h_upper hc_pos)] with h hh
    simp only [add_sub_cancel_left] at hh
    have hL_cont : Continuous (fun x ↦ L x (u₀ + h)) :=
      hL.comp (continuous_id.prodMk continuous_const)
    have hle : optValueFn L Φ (u₀ + h) ≤ L x₀ (u₀ + h) :=
      optValueFn_le (hΦ.image_of_continuousOn hL_cont.continuousOn).bddBelow hx₀
    have hle2 := (le_abs_self _).trans hh
    linarith
  -- Lower bound via continuity of `DuL` at `(x₀, u₀)` + upper hemicontinuity + MVT
  have hmem_DuL : (Function.uncurry DuL) ⁻¹' ball (DuL x₀ u₀) c ∈ 𝓝 (x₀, u₀) :=
    (isOpen_ball.preimage hDuL).mem_nhds (mem_ball_self hc_pos)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_DuL
  obtain ⟨V₀, hV₀, W₀, hW₀, hsub_DuL⟩ := hmem_DuL
  obtain ⟨V, hVsub, hVopen, hx₀V⟩ := mem_nhds_iff.mp hV₀
  have hM₀_sub : argminSetOn L Φ u₀ ⊆ V := fun x hx ↦ (huniq x hx.1 hx.2) ▸ hx₀V
  obtain ⟨W₁, hW₁, hargmin_sub⟩ := exists_nhds_argminSetOn_subset hΦ hL hVopen hM₀_sub
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hW₀
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hW₁
  have h_lo_nhds : ∀ᶠ h : U in 𝓝 0,
      -(c * ‖h‖) ≤ optValueFn L Φ (u₀ + h) - optValueFn L Φ u₀ - DuL x₀ u₀ h := by
    have hball_h : ∀ᶠ h : U in 𝓝 0, ‖h‖ < min δ₁ δ₂ := by
      have ht : Tendsto (norm : U → ℝ) (𝓝 0) (𝓝 ‖(0 : U)‖) := continuous_norm.continuousAt.tendsto
      rw [norm_zero] at ht
      exact ht.eventually (gt_mem_nhds (lt_min hδ₁ hδ₂))
    filter_upwards [hball_h] with h hh
    have hu_ball₂ : u₀ + h ∈ ball u₀ δ₂ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hh.trans_le (min_le_right _ _)
    have hL_uh : Continuous (fun x ↦ L x (u₀ + h)) :=
      hL.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x_h, hx_h⟩ := argminSetOn_nonempty hne hΦ hL_uh.continuousOn
    have hx_hV : x_h ∈ V := hargmin_sub (u₀ + h) (hball₂ hu_ball₂) hx_h
    have hline_diff : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ L x_h (u₀ + s • h)) (DuL x_h (u₀ + s • h) h) s := by
      intro s _
      have hf1 : HasFDerivAt (fun v ↦ L x_h v) (DuL x_h (u₀ + s • h)) (u₀ + s • h) :=
        hderiv x_h hx_h.1 (u₀ + s • h)
      have hf2 : HasDerivAt (fun t : ℝ ↦ u₀ + t • h) h s := by
        simpa [one_smul] using ((hasDerivAt_id s).smul_const h).const_add u₀
      exact HasFDerivAt.comp_hasDerivAt s hf1 hf2
    have hcont_line : ContinuousOn (fun s : ℝ ↦ L x_h (u₀ + s • h)) (Icc 0 1) := by
      refine (hL.comp (continuous_const.prodMk ?_)).continuousOn
      exact continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨θ, hθmem, hθeq⟩ := exists_hasDerivAt_eq_slope
      (fun s : ℝ ↦ L x_h (u₀ + s • h)) (fun s ↦ DuL x_h (u₀ + s • h) h)
      zero_lt_one hcont_line hline_diff
    simp only [sub_zero, div_one, zero_smul, add_zero, one_smul] at hθeq
    have hvθ_W₀ : u₀ + θ • h ∈ W₀ := by
      refine hball₁ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hθmem.1.le]
      have hle : θ * ‖h‖ ≤ ‖h‖ := mul_le_of_le_one_left (norm_nonneg _) hθmem.2.le
      exact hle.trans_lt (hh.trans_le (min_le_left _ _))
    have hDuL_dist : ‖DuL x_h (u₀ + θ • h) - DuL x₀ u₀‖ < c := by
      simpa [Function.uncurry, dist_eq_norm] using
        hsub_DuL (mk_mem_prod (hVsub hx_hV) hvθ_W₀)
    have h_op : |DuL x_h (u₀ + θ • h) h - DuL x₀ u₀ h| ≤ c * ‖h‖ := by
      have h1 : |DuL x_h (u₀ + θ • h) h - DuL x₀ u₀ h| ≤
          ‖DuL x_h (u₀ + θ • h) - DuL x₀ u₀‖ * ‖h‖ := by
        simpa using (DuL x_h (u₀ + θ • h) - DuL x₀ u₀).le_opNorm h
      exact h1.trans (mul_le_mul_of_nonneg_right hDuL_dist.le (norm_nonneg _))
    have h_val : L x_h (u₀ + h) - L x_h u₀ ≤ optValueFn L Φ (u₀ + h) - optValueFn L Φ u₀ := by
      have heq1 : optValueFn L Φ (u₀ + h) = L x_h (u₀ + h) :=
        optValueFn_eq_of_mem_argminSetOn hx_h
      have hle0 : optValueFn L Φ u₀ ≤ L x_h u₀ :=
        optValueFn_le (hΦ.image_of_continuousOn hLu₀.continuousOn).bddBelow hx_h.1
      linarith
    have h1 := (abs_le.mp h_op).1
    linarith
  filter_upwards [h_up_nhds, h_lo_nhds] with h hup hlo
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hlo, hup⟩

/-- One-dimensional specialization of Danskin–Bonnans–Shapiro differentiability (`U = ℝ`): if
`x₀ ∈ Φ` is the unique minimizer of `L · u₀` on compact `Φ`, then `optValueFn L Φ` has scalar
derivative `DuL x₀ u₀` at `u₀`. -/
theorem hasDerivAt_optValueFn_of_unique_min {L : X → ℝ → ℝ} {DuL : X → ℝ → ℝ}
    {Φ : Set X} (hΦ : IsCompact Φ) (hL : Continuous (Function.uncurry L))
    (hDuL : Continuous (Function.uncurry DuL))
    (hderiv : ∀ x ∈ Φ, ∀ u : ℝ, HasDerivAt (fun t ↦ L x t) (DuL x u) u)
    {u₀ : ℝ} {x₀ : X} (hx₀ : x₀ ∈ Φ)
    (hmin : IsMinOn (fun x ↦ L x u₀) Φ x₀)
    (huniq : ∀ x ∈ Φ, IsMinOn (fun y ↦ L y u₀) Φ x → x = x₀) :
    HasDerivAt (optValueFn L Φ) (DuL x₀ u₀) u₀ := by
  let fDuL : X → ℝ → (ℝ →L[ℝ] ℝ) := fun x u ↦ (DuL x u) • ContinuousLinearMap.id ℝ ℝ
  have hfDuL_cont : Continuous (Function.uncurry fDuL) :=
    hDuL.smul continuous_const
  have hfd : ∀ x ∈ Φ, ∀ u : ℝ, HasFDerivAt (fun v ↦ L x v) (fDuL x u) u := by
    intro x hx u
    have h1 := (hderiv x hx u).hasFDerivAt
    convert h1 using 1
    ext
    simp [fDuL]
  simpa [fDuL] using (hasFDerivAt_optValueFn_of_unique_min hΦ hL hfDuL_cont hfd
    hx₀ hmin huniq).hasDerivAt

end Danskin

end PaperLib.Optimization

end
