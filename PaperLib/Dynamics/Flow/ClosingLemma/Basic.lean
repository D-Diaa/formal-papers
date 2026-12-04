/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ClosingLemma.PoincareClosing
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Pugh's $C^1$ Closing Lemma on Smooth Manifolds

This module assembles Pugh's $C^1$ Closing Lemma for complete $C^\infty$ vector fields on
boundaryless finite-dimensional manifolds from `PoincareClosing` and the flowbox infrastructure:

1. **$\omega$-limit sets and nonwandering orbits**: any point `p ∈ ω⁺(x)` is nonwandering
   (`Dynamics.ClosingLemma.isNonwandering_of_mem_omegaLimit`), and whenever the forward orbit of
   `x` is precompact its orbit closure is compact
   (`Dynamics.ClosingLemma.isCompact_orbit_closure_of_mem_omegaLimit`).
2. **One-dimensional flows**: a nonwandering point of a complete $C^\infty$ vector field with
   compact orbit closure on a `1`-dimensional manifold is either an equilibrium or periodic
   (`Dynamics.ClosingLemma.periodic_or_eq_zero_of_isNonwandering_of_finrank_eq_one`).
3. **Pugh's $C^1$ Closing Lemma**: both the arc-localized compact-support formulation
   (`Dynamics.ClosingLemma.exists_c1_closing_around_arc_of_isNonwandering`,
   `Dynamics.ClosingLemma.exists_c1_closing_around_arc_of_mem_omegaLimit`) and the standard
   $\omega$-limit formulation (`Dynamics.ClosingLemma.exists_c1_closing_of_mem_omegaLimit`,
   `Dynamics.ClosingLemma.exists_c1_closing_of_mem_omegaLimit_compact`).

## Main declarations

* `Dynamics.ClosingLemma.isNonwandering_of_mem_omegaLimit`,
  `Dynamics.ClosingLemma.isCompact_orbit_closure_of_mem_omegaLimit`.
* `Dynamics.ClosingLemma.periodic_or_eq_zero_of_isNonwandering_of_finrank_eq_one`.
* `Dynamics.ClosingLemma.exists_c1_closing_around_arc_of_isNonwandering`,
  `Dynamics.ClosingLemma.exists_c1_closing_around_arc_of_mem_omegaLimit`,
  `Dynamics.ClosingLemma.exists_c1_closing_of_mem_omegaLimit`,
  `Dynamics.ClosingLemma.exists_c1_closing_of_mem_omegaLimit_compact`.
-/

@[expose] public section

noncomputable section

open Metric Set Filter
open scoped Manifold Topology ContDiff

namespace Dynamics.ClosingLemma

/-! ### 1. $\omega$-limit points are nonwandering with compact orbit closures -/

section OmegaLimit

/-- Every point `p` in the positive $\omega$-limit set
`omegaLimit atTop (fun t z ↦ φ t z) {x}` of a continuous flow `φ : Flow ℝ M` is nonwandering
(`IsNonwandering φ p`). -/
theorem isNonwandering_of_mem_omegaLimit
    {M : Type*} [TopologicalSpace M] (φ : Flow ℝ M) {x p : M}
    (hp : p ∈ omegaLimit atTop (fun t z ↦ φ t z) {x}) :
    IsNonwandering φ p := by
  rw [isNonwandering_def]
  intro U hU T
  rw [mem_omegaLimit_iff_frequently] at hp
  have hfreq : ∃ᶠ t in atTop, φ t x ∈ U := by
    refine (hp U hU).mono fun t ht ↦ ?_
    obtain ⟨y, hy_eq, hyU⟩ := ht
    rw [mem_singleton_iff] at hy_eq
    rwa [hy_eq] at hyU
  obtain ⟨t₁, _, ht₁⟩ := hfreq.forall_exists_of_atTop 0
  obtain ⟨t₂, ht₂_ge, ht₂⟩ := hfreq.forall_exists_of_atTop (t₁ + max T 0)
  refine ⟨φ t₁ x, ht₁, t₂ - t₁, ?_, ?_⟩
  · linarith [le_max_left T 0]
  · rw [← Flow.map_add, sub_add_cancel]
    exact ht₂

/-- If `p ∈ omegaLimit atTop (fun t z ↦ φ t z) {x}` for a continuous flow `φ` on a topological
space `M` and the forward orbit closure `closure ((fun t : ℝ ↦ φ t x) '' Ici 0)` is compact,
then the full orbit closure `closure (Set.range (fun t : ℝ ↦ φ t p))` is compact. -/
theorem isCompact_orbit_closure_of_mem_omegaLimit
    {M : Type*} [TopologicalSpace M] (φ : Flow ℝ M) {x p : M}
    (hp : p ∈ omegaLimit atTop (fun t z ↦ φ t z) {x})
    (hK_fwd : IsCompact (closure ((fun t : ℝ ↦ φ t x) '' Ici 0))) :
    IsCompact (closure (Set.range (fun t : ℝ ↦ φ t p))) := by
  let Ω : Set M := omegaLimit atTop (fun t z ↦ φ t z) {x}
  have hΩ_closed : IsClosed Ω := isClosed_omegaLimit _ _ _
  have hΩ_sub : Ω ⊆ closure ((fun t : ℝ ↦ φ t x) '' Ici 0) := by
    refine (omegaLimit_subset_closure_image2 atTop (fun t z ↦ φ t z) {x}
      (Ici_mem_atTop 0)).trans (closure_mono ?_)
    rintro y ⟨t, ht, z, hz, rfl⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact ⟨t, ht, rfl⟩
  have hΩ_comp : IsCompact Ω := hK_fwd.of_isClosed_subset hΩ_closed hΩ_sub
  have hΩ_inv : IsInvariant φ Ω :=
    Flow.isInvariant_omegaLimit atTop φ {x} fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id
  have h_range_sub : Set.range (fun t : ℝ ↦ φ t p) ⊆ Ω := by
    rintro y ⟨t, rfl⟩
    exact hΩ_inv t hp
  exact hΩ_comp.of_isClosed_subset isClosed_closure (closure_minimal h_range_sub hΩ_closed)

end OmegaLimit

/-! ### 2. Self-$C^1$-closeness and `dim M = 1` closing -/

section Helpers

/-- On a boundaryless $1$-dimensional $C^\infty$ manifold, every nonwandering point `p` with
compact orbit closure for a complete $C^\infty$ vector field `f` is either an equilibrium
(`f p = 0`) or periodic (`∃ P > 0, φ P p = p`). -/
theorem periodic_or_eq_zero_of_isNonwandering_of_finrank_eq_one
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (hdim : Module.finrank ℝ E' = 1)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {p : M}
    (hnw : IsNonwandering
      (TauCeti.globalFlow f (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc) p)
    (hK_p : IsCompact (closure (Set.range (fun t : ℝ ↦
      TauCeti.globalFlow f
        (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t p)))) :
    f p = 0 ∨
      ∃ P > (0 : ℝ),
        TauCeti.globalFlow f
          (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc P p = p := by
  classical
  by_cases hp0 : f p = 0
  · exact Or.inl hp0
  by_cases hper : ∃ P > (0 : ℝ),
      TauCeti.globalFlow f
        (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc P p = p
  · exact Or.inr hper
  exfalso
  have hnonper : ∀ t > (0 : ℝ),
      TauCeti.globalFlow f
        (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t p ≠ p :=
    fun t ht heq ↦ hper ⟨t, ht, heq⟩
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  let φ := TauCeti.globalFlow f (hf.of_le h1inf) hfc
  obtain ⟨m_cov, e_cov, K_cov, L_cov, τ₀, _, B_φ, B_φ_inv, _,
    he_cov, _, _, hKL_cov, hLe_cov, hτ₀, _, hB_φ, hB_φ_inv, _, hcov_Kp, hstep_cov,
    hB_bounds, _, _⟩ :=
    exists_finite_flow_chart_cover hf hfc hK_p (Empty.elim : Empty → OpenPartialHomeomorph M H)
      (fun j ↦ Empty.elim j) (fun j ↦ Empty.elim j) (fun j ↦ Empty.elim j)
      (fun j ↦ Empty.elim j)
  obtain ⟨a, ha⟩ := hcov_Kp p (subset_closure ⟨0, by simp⟩)
  let τ_box : ℝ := (4 / 5 : ℝ) * τ₀
  have hτ_box : 0 < τ_box := by positivity
  have hstep_box : ∀ t ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
      ∀ y ∈ K_cov a, φ t y ∈ interior (L_cov a) := fun t ht y hy ↦
    hstep_cov a t ⟨by dsimp [τ_box] at ht; linarith [ht.1],
      by dsimp [τ_box] at ht; linarith [ht.2]⟩ y hy
  have hB_box : ∀ t ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
      ∀ z ∈ (e_cov a).extend I '' K_cov a,
        ‖fderiv ℝ
            (fun w : E' ↦ (e_cov a).extend I (φ t ((e_cov a).extend I |>.symm w))) z‖ ≤
          B_φ ∧
        ‖fderiv ℝ (fun w : E' ↦ (e_cov a).extend I (φ (-t) ((e_cov a).extend I |>.symm w)))
          ((e_cov a).extend I (φ t ((e_cov a).extend I |>.symm z)))‖ ≤ B_φ_inv :=
    fun t ht z hz ↦ hB_bounds a t ⟨by dsimp [τ_box] at ht; linarith [ht.1],
      by dsimp [τ_box] at ht; linarith [ht.2]⟩ z hz
  have harc_inj : ∀ t₁ ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
      ∀ t₂ ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
        t₁ ≠ t₂ → φ t₁ p ≠ φ t₂ p := by
    intro t₁ _ t₂ _ hne heq
    have hlt : ∀ u v : ℝ, u < v → φ u p ≠ φ v p := fun u v huv h_uv ↦ by
      have hback := congrArg (φ (-u)) h_uv
      rw [← Flow.map_add, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply,
        show -u + v = v - u by ring] at hback
      exact hnonper (v - u) (sub_pos.2 huv) hback.symm
    rcases lt_trichotomy t₁ t₂ with h1 | rfl | h2
    · exact hlt t₁ t₂ h1 heq
    · exact hne rfl
    · exact hlt t₂ t₁ h2 heq.symm
  obtain ⟨Q, Φ, R_box, _, _, _, hR_box, _, _, _, hΦ_src, _, hΦ_inv, hΦ_expr, _, _, _⟩ :=
    exists_flowbox_around_arc hf hfc (he_cov a) (hKL_cov a) (hLe_cov a) hτ_box hstep_box
      hB_φ hB_φ_inv hB_box ha hp0 isOpen_univ (fun _ _ ↦ trivial) harc_inj
  have hd0 : Module.finrank ℝ E' - 1 = 0 := by omega
  let E_perp := EuclideanSpace ℝ (Fin (Module.finrank ℝ E' - 1))
  have hsub_ep : Subsingleton E_perp := by
    rw [← Module.finrank_zero_iff (R := ℝ)]
    simp [E_perp, hd0]
  have hΦ_zero : ∀ t ∈ Ioo (-τ_box / 8) (9 * τ_box / 8), Φ (t, (0 : E_perp)) = φ t p := by
    intro t ht
    rw [hΦ_expr t ht 0 (mem_ball_self hR_box), map_zero, add_zero]
    have hp_src : p ∈ ((e_cov a).extend I).source := by
      rw [(e_cov a).extend_source]
      exact hLe_cov a (interior_subset (hKL_cov a (interior_subset ha)))
    rw [((e_cov a).extend I).left_inv hp_src]
  let W_pre : Set (ℝ × E_perp) := Ioo (-τ_box / 16) (τ_box / 16) ×ˢ ball (0 : E_perp) R_box
  have hW_pre_open : IsOpen W_pre := isOpen_Ioo.prod isOpen_ball
  have hW_pre_sub : W_pre ⊆ Φ.source := fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ by
    rw [hΦ_src]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hy⟩
  let W : Set M := Φ '' W_pre
  have hW_eq : W = Φ.target ∩ Φ.symm ⁻¹' W_pre := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Φ.map_source (hW_pre_sub hq), ?_⟩
      change Φ.symm (Φ q) ∈ W_pre
      rwa [Φ.left_inv (hW_pre_sub hq)]
    · rintro ⟨hx, hmem⟩
      exact ⟨Φ.symm x, hmem, Φ.right_inv hx⟩
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target hW_pre_open
  have hp_W : p ∈ W := by
    have h0_in : (0 : ℝ) ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := ⟨by linarith, by linarith⟩
    have h0_eq : Φ (0, (0 : E_perp)) = p := by
      rw [hΦ_zero 0 h0_in, Flow.map_zero_apply]
    rw [← h0_eq]
    exact ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, mem_ball_self hR_box⟩, rfl⟩
  rw [isNonwandering_iff] at hnw
  obtain ⟨z, hzW, t₀, ht₀, htzW⟩ := hnw W hW_open hp_W τ_box
  obtain ⟨⟨s₁, y₁⟩, ⟨hs₁, _⟩, rfl⟩ := hzW
  obtain ⟨⟨s₂, y₂⟩, ⟨hs₂, _⟩, h_eq⟩ := htzW
  have hy₁0 : y₁ = 0 := Subsingleton.elim y₁ 0
  have hy₂0 : y₂ = 0 := Subsingleton.elim y₂ 0
  subst hy₁0; subst hy₂0
  have hs₁_in : s₁ ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) :=
    ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  have hs₂_in : s₂ ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) :=
    ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  rw [hΦ_zero s₁ hs₁_in, hΦ_zero s₂ hs₂_in] at h_eq
  have hper_eq : φ (t₀ + s₁ - s₂) p = p := by
    calc φ (t₀ + s₁ - s₂) p
        = φ (-s₂ + (t₀ + s₁)) p := by congr 1; ring
      _ = φ (-s₂) (φ t₀ (φ s₁ p)) := by rw [Flow.map_add, Flow.map_add]
      _ = φ (-s₂) (φ s₂ p) := by rw [← h_eq]
      _ = p := by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  exact hnonper (t₀ + s₁ - s₂) (by linarith [hs₁.1, hs₂.2]) hper_eq

end Helpers

/-! ### 3. Pugh's $C^1$ Closing Lemma (arc-localized and $\omega$-limit forms) -/

section ClosingLemma

/-- **Pugh's $C^1$ Closing Lemma (arc-localized nonwandering form)**:
given a complete $C^\infty$ vector field `f` on a boundaryless finite-dimensional manifold `M`, a
finite `C^2` chart family `(Ψ, K_Ψ)`, a nonwandering point `p` whose orbit closure
`closure (Set.range (fun t ↦ φ t p))` is compact, and any `δ > 0`, there exists a localization
horizon `T_loc ≥ 0` (independent of `U_arc`) such that for every open neighborhood `U_arc` of
the compact orbit arc `φ([-T_loc, T_loc], p)`, there exist a complete $C^\infty$ vector field `g'`
and a compact support `L_supp ⊆ U_arc` such that `g'` is `δ`-close to `f` in `C^1` on
`(Ψ, K_Ψ)`, `g' = f` outside `L_supp`, and `p` is periodic of period `P > 0` under the flow of
`g'`. -/
theorem exists_c1_closing_around_arc_of_isNonwandering
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {κ : Type*} [Finite κ]
    (Ψ : κ → OpenPartialHomeomorph M H) (hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : κ → Set M) (hK_Ψ_comp : ∀ j, IsCompact (K_Ψ j))
    (hK_Ψ_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source)
    {p : M}
    (hnw : IsNonwandering
      (TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc) p)
    (hK_p : IsCompact (closure (Set.range (fun t : ℝ ↦
      TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc t p))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T_loc ≥ (0 : ℝ), ∀ U_arc : Set M, IsOpen U_arc →
      (∀ t ∈ Icc (-T_loc) T_loc,
        TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc t p ∈ U_arc) →
      ∃ (g' : (x : M) → TangentSpace I x)
        (hg' : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, g' x⟩ : TangentBundle I M)))
        (hgc' : TauCeti.IsCompleteVectorField g')
        (L_supp : Set M),
        IsCompact L_supp ∧ L_supp ⊆ U_arc ∧
        IsC1Close I Ψ K_Ψ δ f g' ∧
        (∀ y ∉ L_supp, g' y = f y) ∧
        ∃ P > (0 : ℝ),
          (∀ t : ℝ,
            TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' (t + P) p =
              TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' t p) ∧
          TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' P p = p := by
  classical
  let h1inf : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  let φ := TauCeti.globalFlow f (hf.of_le h1inf) hfc
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  by_cases hp0 : f p = 0
  · refine ⟨0, le_rfl, fun U_arc _ _ ↦ ⟨f, hf, hfc, ∅, isCompact_empty, empty_subset U_arc,
      isC1Close_self Ψ K_Ψ hδ.le f, fun _ _ ↦ rfl, 1, one_pos, ?_⟩⟩
    have hfix : ∀ t : ℝ, φ t p = p := (TauCeti.forall_globalFlow_eq_self_iff _ _ _).2 hp0
    exact ⟨fun t ↦ by rw [hfix (t + 1), hfix t], hfix 1⟩
  by_cases hper : ∃ P > (0 : ℝ), φ P p = p
  · obtain ⟨P, hP_pos, hP_eq⟩ := hper
    refine ⟨0, le_rfl, fun U_arc _ _ ↦ ⟨f, hf, hfc, ∅, isCompact_empty, empty_subset U_arc,
      isC1Close_self Ψ K_Ψ hδ.le f, fun _ _ ↦ rfl, P, hP_pos, ?_, hP_eq⟩⟩
    intro t
    rw [Flow.map_add, hP_eq]
  have hnonper : ∀ t > (0 : ℝ), φ t p ≠ p := fun t ht heq ↦ hper ⟨t, ht, heq⟩
  have hdim2 : 2 ≤ Module.finrank ℝ E' := by
    by_contra hlt
    push Not at hlt
    by_cases h0 : Module.finrank ℝ E' = 0
    · have hsubE : Subsingleton E' := Module.finrank_zero_iff.1 h0
      exact hp0 (@Subsingleton.elim (TangentSpace I p) hsubE (f p) 0)
    · have h1' : Module.finrank ℝ E' = 1 := by omega
      rcases periodic_or_eq_zero_of_isNonwandering_of_finrank_eq_one h1' hf hfc hnw hK_p with
        h_eq0 | h_per
      · exact hp0 h_eq0
      · exact hper h_per
  obtain ⟨T_loc, hT_loc, h_close⟩ :=
    exists_c1_closing_perturbation_of_nonperiodic hdim2 hf hfc Ψ hΨ K_Ψ hK_Ψ_comp hK_Ψ_sub
      hnonper hnw hK_p hδ
  refine ⟨T_loc, hT_loc, fun U_arc hU_open hU_cov ↦ ?_⟩
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K_arc : Set M := (fun t : ℝ ↦ φ t p) '' Icc (-T_loc) T_loc
  have hK_arc_comp : IsCompact K_arc :=
    isCompact_Icc.image (φ.continuous continuous_id continuous_const)
  have hK_arc_sub : K_arc ⊆ U_arc := by
    rintro y ⟨t, ht, rfl⟩
    exact hU_cov t ht
  obtain ⟨L_supp, hL_comp, hK_int, hL_sub⟩ :=
    exists_compact_between hK_arc_comp hU_open hK_arc_sub
  obtain ⟨g', hg', hgc', hg'_c1, hg'_out, P, hP_pos, hP_per, hP_pt⟩ :=
    h_close (interior L_supp) isOpen_interior fun t ht ↦ hK_int ⟨t, ht, rfl⟩
  exact ⟨g', hg', hgc', L_supp, hL_comp, hL_sub, hg'_c1,
    fun y hy ↦ hg'_out y fun hy_int ↦ hy (interior_subset hy_int), P, hP_pos, hP_per, hP_pt⟩

/-- **Pugh's $C^1$ Closing Lemma (arc-localized $\omega$-limit form)**:
given a complete $C^\infty$ vector field `f` on a boundaryless finite-dimensional manifold `M`,
a finite `C^2` chart family `(Ψ, K_Ψ)`, a point `p ∈ omegaLimit atTop (fun t z ↦ φ t z) {x}`
whose forward orbit `φ([0, ∞), x)` has compact closure, and any `δ > 0`, there exists a
localization horizon `T_loc ≥ 0` (independent of `U_arc`) such that for every open neighborhood
`U_arc` of `φ([-T_loc, T_loc], p)`, there exist a complete $C^\infty$ vector field `g'` and a
compact support `L_supp ⊆ U_arc` such that `g'` is `δ`-close to `f` in `C^1` on `(Ψ, K_Ψ)`,
`g' = f` outside `L_supp`, and `p` is periodic of period `P > 0` under the flow of `g'`. -/
theorem exists_c1_closing_around_arc_of_mem_omegaLimit
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {κ : Type*} [Finite κ]
    (Ψ : κ → OpenPartialHomeomorph M H) (hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : κ → Set M) (hK_Ψ_comp : ∀ j, IsCompact (K_Ψ j))
    (hK_Ψ_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source)
    {x p : M}
    (hp : p ∈ omegaLimit atTop (fun t z ↦
      TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc t z) {x})
    (hK_fwd : IsCompact (closure ((fun t : ℝ ↦
      TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc t x) ''
        Ici 0)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T_loc ≥ (0 : ℝ), ∀ U_arc : Set M, IsOpen U_arc →
      (∀ t ∈ Icc (-T_loc) T_loc,
        TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc t p ∈ U_arc) →
      ∃ (g' : (x : M) → TangentSpace I x)
        (hg' : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, g' x⟩ : TangentBundle I M)))
        (hgc' : TauCeti.IsCompleteVectorField g')
        (L_supp : Set M),
        IsCompact L_supp ∧ L_supp ⊆ U_arc ∧
        IsC1Close I Ψ K_Ψ δ f g' ∧
        (∀ y ∉ L_supp, g' y = f y) ∧
        ∃ P > (0 : ℝ),
          (∀ t : ℝ,
            TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' (t + P) p =
              TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' t p) ∧
          TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' P p = p :=
  exists_c1_closing_around_arc_of_isNonwandering hf hfc Ψ hΨ K_Ψ hK_Ψ_comp hK_Ψ_sub
    (isNonwandering_of_mem_omegaLimit _ hp)
    (isCompact_orbit_closure_of_mem_omegaLimit _ hp hK_fwd) hδ

/-- **Pugh's $C^1$ Closing Lemma ($\omega$-limit form)**:
given a complete $C^\infty$ vector field `f` on a boundaryless finite-dimensional manifold `M`,
a finite `C^2` chart family `(Ψ, K_Ψ)`, a point `p ∈ omegaLimit atTop (fun t z ↦ φ t z) {x}`
whose forward orbit `φ([0, ∞), x)` has compact closure, and any `δ > 0`, there exist a complete
$C^\infty$ vector field `g'` and a compact support `L_supp : Set M` such that `g'` is `δ`-close
to `f` in `C^1` on `(Ψ, K_Ψ)`, `g' = f` outside `L_supp`, and `p` is periodic of period `P > 0`
under the flow of `g'`. -/
theorem exists_c1_closing_of_mem_omegaLimit
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {κ : Type*} [Finite κ]
    (Ψ : κ → OpenPartialHomeomorph M H) (hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : κ → Set M) (hK_Ψ_comp : ∀ j, IsCompact (K_Ψ j))
    (hK_Ψ_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source)
    {x p : M}
    (hp : p ∈ omegaLimit atTop (fun t z ↦
      TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc t z) {x})
    (hK_fwd : IsCompact (closure ((fun t : ℝ ↦
      TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc t x) ''
        Ici 0)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g' : (x : M) → TangentSpace I x)
      (hg' : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, g' x⟩ : TangentBundle I M)))
      (hgc' : TauCeti.IsCompleteVectorField g')
      (L_supp : Set M),
      IsCompact L_supp ∧
      IsC1Close I Ψ K_Ψ δ f g' ∧
      (∀ y ∉ L_supp, g' y = f y) ∧
      ∃ P > (0 : ℝ),
        (∀ t : ℝ,
          TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' (t + P) p =
            TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' t p) ∧
        TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' P p = p := by
  obtain ⟨_, _, h_univ⟩ :=
    exists_c1_closing_around_arc_of_mem_omegaLimit hf hfc Ψ hΨ K_Ψ hK_Ψ_comp hK_Ψ_sub
      hp hK_fwd hδ
  obtain ⟨g', hg', hgc', L_supp, hL_comp, _, hg'_c1, hg'_out, P, hP_pos, hP_per, hP_pt⟩ :=
    h_univ univ isOpen_univ (fun _ _ ↦ trivial)
  exact ⟨g', hg', hgc', L_supp, hL_comp, hg'_c1, hg'_out, P, hP_pos, hP_per, hP_pt⟩

/-- **Pugh's $C^1$ Closing Lemma on compact manifolds ($\omega$-limit form)**:
specialization of `exists_c1_closing_of_mem_omegaLimit` to `[CompactSpace M]`, where compactness of
the forward orbit closure is automatic. -/
theorem exists_c1_closing_of_mem_omegaLimit_compact
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    {κ : Type*} [Finite κ]
    (Ψ : κ → OpenPartialHomeomorph M H) (hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : κ → Set M) (hK_Ψ_comp : ∀ j, IsCompact (K_Ψ j))
    (hK_Ψ_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source)
    {x p : M}
    (hp : p ∈ omegaLimit atTop (fun t z ↦
      TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top))
        (TauCeti.isCompleteVectorField_of_compactSpace
          (hf.of_le (WithTop.coe_le_coe.2 le_top)))
        t z) {x})
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g' : (x : M) → TangentSpace I x)
      (hg' : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, g' x⟩ : TangentBundle I M)))
      (hgc' : TauCeti.IsCompleteVectorField g')
      (L_supp : Set M),
      IsCompact L_supp ∧
      IsC1Close I Ψ K_Ψ δ f g' ∧
      (∀ y ∉ L_supp, g' y = f y) ∧
      ∃ P > (0 : ℝ),
        (∀ t : ℝ,
          TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' (t + P) p =
            TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' t p) ∧
        TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' P p = p :=
  exists_c1_closing_of_mem_omegaLimit hf
    (TauCeti.isCompleteVectorField_of_compactSpace
      (hf.of_le (WithTop.coe_le_coe.2 le_top)))
    Ψ hΨ K_Ψ hK_Ψ_comp hK_Ψ_sub hp isClosed_closure.isCompact hδ

end ClosingLemma

/-! ### 4. `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Euclidean `ℝ²`-charted structure on `ModelProd ℝ¹ ℝ¹` via
`EuclideanSpace.finAddEquivProd.symm`. -/
@[instance_reducible]
def modelProdEuclideanChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 2))
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).symm.toHomeomorph
    |>.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

/-- Euclidean `ℝ²`-charted structure on the $2$-torus `Circle × Circle`, obtained by composing
the product circle charts with `EuclideanSpace.finAddEquivProd.symm`. -/
@[instance_reducible]
def torusEuclideanChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
  let := modelProdEuclideanChartedSpace
  ChartedSpace.comp _ (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    (Circle × Circle)

@[simp]
theorem torusEuclideanChartedSpace_chartAt (x : Circle × Circle) :
    @chartAt _ _ _ _ torusEuclideanChartedSpace x =
      ((chartAt (EuclideanSpace ℝ (Fin 1)) x.1).prod
        (chartAt (EuclideanSpace ℝ (Fin 1)) x.2)).trans
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)
          ).symm.toHomeomorph.toOpenPartialHomeomorph :=
  rfl

/-- The Euclidean `ℝ²`-charted torus `Circle × Circle` is a smooth `C^∞` manifold. -/
theorem isManifold_torusEuclideanChartedSpace :
    let := torusEuclideanChartedSpace
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (Circle × Circle) := by
  let X := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let E₁₂ := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)
      ).symm.toHomeomorph.toOpenPartialHomeomorph
  let := modelProdEuclideanChartedSpace
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ X :=
    c.isManifold_singleton (by simp [c])
  have : HasGroupoid (Circle × Circle)
      (TauCeti.contMDiffGroupoid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ X) := by
    refine { compatible := fun {e₁ e₂} he₁ he₂ ↦ ?_ }
    have he_mem := (inferInstance : HasGroupoid (Circle × Circle)
      (contDiffGroupoid ∞ ((𝓡 1).prod (𝓡 1)))).compatible he₁ he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he_mem
    simp only [contDiffPregroupoid] at he_mem
    let J := (𝓡 1).prod (𝓡 1)
    let L_fwd : E₁₂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).symm.toContinuousLinearMap
    let L_bwd : EuclideanSpace ℝ (Fin 2) →L[ℝ] E₁₂ :=
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).toContinuousLinearMap
    have hchart : ∀ z : X, chartAt (EuclideanSpace ℝ (Fin 2)) z = c := fun _ ↦ rfl
    have hcd_iff : ∀ (g : OpenPartialHomeomorph X X),
        ContDiffOn ℝ ∞ (J ∘ g ∘ J.symm) (J.symm ⁻¹' g.source ∩ range J) →
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          g g.source := by
      intro g hg
      rw [contMDiffOn_iff]
      refine ⟨g.continuousOn, fun x y ↦ ?_⟩
      simp only [extChartAt, OpenPartialHomeomorph.extend, hchart x, hchart y]
      have heq : (↑(c.toPartialEquiv ≫
            ModelWithCorners.toPartialEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∘
            ↑g ∘ ↑(c.toPartialEquiv ≫
              ModelWithCorners.toPartialEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).symm) =
          L_fwd ∘ (J ∘ g ∘ J.symm) ∘ L_bwd := rfl
      rw [heq]
      refine (L_fwd.contDiff.contDiffOn (s := univ)).comp (hg.comp L_bwd.contDiff.contDiffOn ?_)
        (fun _ _ ↦ mem_univ _)
      intro z hz
      exact ⟨hz.2.1, ⟨L_bwd z, rfl⟩⟩
    rw [TauCeti.mem_contMDiffGroupoid_iff]
    exact ⟨hcd_iff _ he_mem.1, hcd_iff _ he_mem.2⟩
  rw [show torusEuclideanChartedSpace =
      (let := modelProdEuclideanChartedSpace; ChartedSpace.comp _ X (Circle × Circle)) from rfl]
  exact TauCeti.isManifold_of_hasGroupoid_contMDiffGroupoid
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (Circle × Circle)

/-- The irrational linear rotation flow on the $2$-torus `Circle × Circle` with slope `(1, √2)`:
`irrationalTorusFlow t (z₁, z₂) = (Circle.exp t * z₁, Circle.exp (Real.sqrt 2 * t) * z₂)`.
-/
def irrationalTorusFlow : Flow ℝ (Circle × Circle) where
  toFun t z := (Circle.exp t * z.1, Circle.exp (Real.sqrt 2 * t) * z.2)
  cont' := by
    refine Continuous.prodMk ?_ ?_
    · exact (Circle.exp.continuous.comp continuous_fst).mul (continuous_fst.comp continuous_snd)
    · exact (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).mul
        (continuous_snd.comp continuous_snd)
  map_add' t₁ t₂ z := by
    ext <;> simp [Circle.exp_add, mul_add, mul_assoc]
  map_zero' z := by
    ext <;> simp

@[simp]
theorem irrationalTorusFlow_apply (t : ℝ) (z : Circle × Circle) :
    irrationalTorusFlow t z = (Circle.exp t * z.1, Circle.exp (Real.sqrt 2 * t) * z.2) :=
  rfl

/-- Every point on `Circle × Circle` is nonperiodic under `irrationalTorusFlow` because `√2` is
irrational. -/
theorem irrationalTorusFlow_nonperiodic (z : Circle × Circle) :
    ∀ t > (0 : ℝ), irrationalTorusFlow t z ≠ z := by
  intro t ht heq
  have h1 : Circle.exp t * z.1 = z.1 := congrArg Prod.fst heq
  have h2 : Circle.exp (Real.sqrt 2 * t) * z.2 = z.2 := congrArg Prod.snd heq
  have he1 : Circle.exp t = 1 := mul_right_cancel (b := z.1) (by simpa using h1)
  have he2 : Circle.exp (Real.sqrt 2 * t) = 1 := mul_right_cancel (b := z.2) (by simpa using h2)
  rw [← Circle.exp_zero] at he1 he2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he1
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he2
  rw [zero_add] at hm hn
  have hm0 : (m : ℝ) ≠ 0 := by
    intro hm_z
    rw [hm_z, zero_mul] at hm
    linarith
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hrat : Real.sqrt 2 = ((n : ℚ) / (m : ℚ) : ℝ) := by
    push_cast
    have hmul : Real.sqrt 2 * ((m : ℝ) * (2 * Real.pi)) = (n : ℝ) * (2 * Real.pi) := by
      rw [← hm]; exact hn
    have hmul' : Real.sqrt 2 * (m : ℝ) = (n : ℝ) :=
      mul_right_cancel₀ hpi (by linarith)
    exact eq_div_of_mul_eq hm0 hmul'
  exact irrational_sqrt_two ⟨(n : ℚ) / (m : ℚ), by push_cast; exact hrat.symm⟩

/-- Every point `z : Circle × Circle` belongs to its own positive $\omega$-limit set under
`irrationalTorusFlow`. -/
theorem mem_omegaLimit_irrationalTorusFlow (z : Circle × Circle) :
    z ∈ omegaLimit atTop (fun t w ↦ irrationalTorusFlow t w) {z} := by
  let g : Circle := Circle.exp (Real.sqrt 2 * (2 * Real.pi))
  obtain ⟨c, -, hc⟩ := isCompact_univ.exists_mapClusterPt_of_frequently
    (l := atTop) (f := fun n : ℕ ↦ g ^ n) (Eventually.of_forall fun _ ↦ mem_univ _).frequently
  rw [mem_omegaLimit_iff_frequently]
  intro U hU
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 hU
  rw [frequently_atTop]
  intro T
  have hc_freq : ∃ᶠ n : ℕ in atTop, g ^ n ∈ ball c (r / 2) :=
    (mapClusterPt_iff_frequently.1 hc) _ (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))
  obtain ⟨n₁, _, hn₁⟩ := hc_freq.forall_exists_of_atTop 0
  obtain ⟨N₀ : ℕ, hN₀⟩ := exists_nat_gt (max T 0 / (2 * Real.pi))
  obtain ⟨n₂, hn₂_ge, hn₂⟩ := hc_freq.forall_exists_of_atTop (n₁ + N₀ + 1)
  let d : ℕ := n₂ - n₁
  have hd_gt : (N₀ : ℝ) < d := by
    have : N₀ < d := by omega
    exact_mod_cast this
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht_ge : T ≤ 2 * Real.pi * d := by
    have h1 : max T 0 / (2 * Real.pi) < d := hN₀.trans hd_gt
    have h2 : max T 0 < 2 * Real.pi * d := by
      calc max T 0 = (2 * Real.pi) * (max T 0 / (2 * Real.pi)) := by
            field_simp [hpi_pos.ne']
        _ < (2 * Real.pi) * d := mul_lt_mul_of_pos_left h1 hpi_pos
        _ = 2 * Real.pi * d := rfl
    exact (le_max_left T 0).trans h2.le
  refine ⟨2 * Real.pi * d, ht_ge, z, mem_singleton z, hr_sub ?_⟩
  have h_exp1 : Circle.exp (2 * Real.pi * d) = 1 := by
    rw [← Circle.exp_zero]
    exact Circle.exp_eq_exp.2 ⟨(d : ℤ), by push_cast; ring⟩
  have h_exp2 : Circle.exp (Real.sqrt 2 * (2 * Real.pi * d)) = g ^ d := by
    have hmul : Real.sqrt 2 * (2 * Real.pi * d) = (d : ℕ) • (Real.sqrt 2 * (2 * Real.pi)) := by
      simp [nsmul_eq_mul]; ring
    rw [hmul]
    clear hmul
    induction d with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, Circle.exp_add, ih, pow_succ]
  have h_dist_g : dist (g ^ d) 1 < r := by
    have hn₁₂ : n₁ + d = n₂ := by omega
    have h_norm : ‖((g ^ d : Circle) : ℂ) - 1‖ =
        ‖((g ^ n₂ : Circle) : ℂ) - ((g ^ n₁ : Circle) : ℂ)‖ := by
      have h_eq : ((g ^ n₁ : Circle) : ℂ) * (((g ^ d : Circle) : ℂ) - 1) =
          ((g ^ n₂ : Circle) : ℂ) - ((g ^ n₁ : Circle) : ℂ) := by
        rw [mul_sub, mul_one, ← Circle.coe_mul, ← pow_add, hn₁₂]
      calc ‖((g ^ d : Circle) : ℂ) - 1‖
          = 1 * ‖((g ^ d : Circle) : ℂ) - 1‖ := (one_mul _).symm
        _ = ‖((g ^ n₁ : Circle) : ℂ)‖ * ‖((g ^ d : Circle) : ℂ) - 1‖ := by
            rw [(g ^ n₁).norm_coe]
        _ = ‖((g ^ n₁ : Circle) : ℂ) * (((g ^ d : Circle) : ℂ) - 1)‖ :=
            (norm_mul _ _).symm
        _ = ‖((g ^ n₂ : Circle) : ℂ) - ((g ^ n₁ : Circle) : ℂ)‖ := by rw [h_eq]
    have h_d1 : dist (g ^ n₁) c < r / 2 := hn₁
    have h_d2 : dist (g ^ n₂) c < r / 2 := hn₂
    have h_gd1 : dist (g ^ d) 1 = ‖((g ^ d : Circle) : ℂ) - 1‖ :=
      Complex.dist_eq ((g ^ d : Circle) : ℂ) (1 : ℂ)
    have h_gn :
        ‖((g ^ n₂ : Circle) : ℂ) - ((g ^ n₁ : Circle) : ℂ)‖ =
          dist (g ^ n₂) (g ^ n₁) :=
      (Complex.dist_eq ((g ^ n₂ : Circle) : ℂ) ((g ^ n₁ : Circle) : ℂ)).symm
    calc dist (g ^ d) 1
        = ‖((g ^ d : Circle) : ℂ) - 1‖ := h_gd1
      _ = ‖((g ^ n₂ : Circle) : ℂ) - ((g ^ n₁ : Circle) : ℂ)‖ := h_norm
      _ = dist (g ^ n₂) (g ^ n₁) := h_gn
      _ ≤ dist (g ^ n₂) c + dist c (g ^ n₁) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add h_d2 (dist_comm (g ^ n₁) c ▸ h_d1)
      _ = r := add_halves r
  simp only [irrationalTorusFlow_apply, h_exp1, one_mul, h_exp2]
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨by simpa using hr, ?_⟩
  have h_dist_mul : dist (g ^ d * z.2) z.2 = dist (g ^ d) 1 := by
    have hz_norm : ‖(z.2 : ℂ)‖ = 1 := z.2.norm_coe
    have h1 : dist (g ^ d * z.2) z.2 = ‖((g ^ d * z.2 : Circle) : ℂ) - (z.2 : ℂ)‖ :=
      Complex.dist_eq ((g ^ d * z.2 : Circle) : ℂ) (z.2 : ℂ)
    have h2 : dist (g ^ d) 1 = ‖((g ^ d : Circle) : ℂ) - 1‖ :=
      Complex.dist_eq ((g ^ d : Circle) : ℂ) (1 : ℂ)
    calc dist (g ^ d * z.2) z.2
        = ‖((g ^ d * z.2 : Circle) : ℂ) - (z.2 : ℂ)‖ := h1
      _ = ‖((g ^ d : Circle) : ℂ) * (z.2 : ℂ) - (z.2 : ℂ)‖ := by rw [Circle.coe_mul]
      _ = ‖(((g ^ d : Circle) : ℂ) - 1) * (z.2 : ℂ)‖ := by ring_nf
      _ = ‖((g ^ d : Circle) : ℂ) - 1‖ * ‖(z.2 : ℂ)‖ := norm_mul _ _
      _ = dist (g ^ d) 1 := by rw [hz_norm, mul_one, h2]
  rwa [h_dist_mul]

private lemma contMDiff_irrationalTorusFlow :
    let := torusEuclideanChartedSpace
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (Function.uncurry irrationalTorusFlow) := by
  have hprod : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      (Function.uncurry irrationalTorusFlow) := by
    refine ContMDiff.prodMk ?_ ?_
    · exact ((contMDiff_circleExp (m := ∞)).comp contMDiff_fst).mul
        (contMDiff_fst.comp contMDiff_snd)
    · have hmul : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ) ∞
          (fun p : ℝ × Circle × Circle ↦ Real.sqrt 2 * p.1) :=
        ((contDiff_const.mul contDiff_id).contMDiff).comp contMDiff_fst
      exact ((contMDiff_circleExp (m := ∞)).comp hmul).mul (contMDiff_snd.comp contMDiff_snd)
  dsimp only
  let := torusEuclideanChartedSpace
  have := isManifold_torusEuclideanChartedSpace
  intro ⟨t₀, z₀⟩
  rw [contMDiffAt_iff]
  refine ⟨irrationalTorusFlow.cont'.continuousAt, ?_⟩
  have hprod_at := (contMDiffAt_iff.1 (hprod (t₀, z₀))).2
  let L := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)
  have h_eq : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Function.uncurry irrationalTorusFlow (t₀, z₀)) ∘
        Function.uncurry irrationalTorusFlow ∘
        (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (t₀, z₀)).symm) =
      fun x : ModelProd ℝ (EuclideanSpace ℝ (Fin 2)) ↦
        L.symm ((extChartAt ((𝓡 1).prod (𝓡 1))
          (Function.uncurry irrationalTorusFlow (t₀, z₀)) ∘
          Function.uncurry irrationalTorusFlow ∘
          (extChartAt (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) (t₀, z₀)).symm)
            (x.1, L x.2)) := by
    funext x
    rfl
  rw [h_eq]
  have hL_symm : ContDiff ℝ ∞ (L.symm : ModelProd (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2)) :=
    L.symm.toContinuousLinearMap.contDiff
  have hL_arg : ContDiff ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (x.1, (L x.2 : ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) :=
    contDiff_fst.prodMk (L.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hpt : (fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (x.1, L x.2))
      (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (t₀, z₀)
        (t₀, z₀)) =
      extChartAt (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) (t₀, z₀) (t₀, z₀) :=
    Prod.ext rfl (L.apply_symm_apply ((extChartAt ((𝓡 1).prod (𝓡 1)) z₀) z₀))
  have hprod_at' : ContDiffWithinAt ℝ ∞
      (extChartAt ((𝓡 1).prod (𝓡 1)) (Function.uncurry irrationalTorusFlow (t₀, z₀)) ∘
        Function.uncurry irrationalTorusFlow ∘
        (extChartAt (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) (t₀, z₀)).symm)
      (range (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))))
      ((fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (x.1, L x.2))
        (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (t₀, z₀) (t₀, z₀))) := by
    rw [hpt]
    exact hprod_at
  have h1 : ContDiffWithinAt ℝ ∞
      ((extChartAt ((𝓡 1).prod (𝓡 1)) (Function.uncurry irrationalTorusFlow (t₀, z₀)) ∘
          Function.uncurry irrationalTorusFlow ∘
          (extChartAt (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) (t₀, z₀)).symm) ∘
        fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (x.1, L x.2))
      (range (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))))
      (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (t₀, z₀) (t₀, z₀)) :=
    ContDiffWithinAt.comp _ hprod_at'
      (hL_arg.contDiffWithinAt (s := range (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))))
      (fun x _ ↦ ⟨(x.1, L x.2), rfl⟩)
  exact hL_symm.contDiffAt.comp_contDiffWithinAt _ h1

/-- **Positive `[Nontrivial]` witness (irrational rotation flow on `Circle × Circle`)**:
the nonperiodic irrational rotation flow `irrationalTorusFlow` with slope `(1, √2)` on the
$2$-torus `Circle × Circle` (`Nontrivial (Circle × Circle)`) is generated by a smooth complete
vector field, admits a full finite `C^2` chart cover of `Circle × Circle`, and for any `δ > 0`
can be `C^1`-perturbed to a smooth complete vector field `g'` making `(1, 1)` periodic. -/
theorem exists_c1_closing_irrationalTorusFlow {δ : ℝ} (hδ : 0 < δ) :
    let := torusEuclideanChartedSpace
    have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (Circle × Circle) :=
      isManifold_torusEuclideanChartedSpace
    ∃ (f : (z : Circle × Circle) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z)
      (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
        (fun z ↦ (⟨z, f z⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Circle × Circle))))
      (hfc : TauCeti.IsCompleteVectorField f)
      (κ : Type) (_ : Finite κ) (_ : Nonempty κ)
      (Ψ : κ → OpenPartialHomeomorph (Circle × Circle) (EuclideanSpace ℝ (Fin 2)))
      (_ : ∀ j,
        Ψ j ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 (Circle × Circle))
      (K_Ψ : κ → Set (Circle × Circle)) (_ : ∀ j, IsCompact (K_Ψ j))
      (_ : ∀ j, K_Ψ j ⊆ (Ψ j).source) (_ : ⋃ j, K_Ψ j = univ)
      (g' : (z : Circle × Circle) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z)
      (hg' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
        (fun z ↦ (⟨z, g' z⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Circle × Circle))))
      (hgc' : TauCeti.IsCompleteVectorField g'),
      (∀ t > (0 : ℝ),
        TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc t
          ((1, 1) : Circle × Circle) ≠ (1, 1)) ∧
      IsC1Close 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Ψ K_Ψ δ f g' ∧
      ∃ P > (0 : ℝ),
        TauCeti.globalFlow g' (hg'.of_le (WithTop.coe_le_coe.2 le_top)) hgc' P
          ((1, 1) : Circle × Circle) = (1, 1) := by
  let := torusEuclideanChartedSpace
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (Circle × Circle) :=
    isManifold_torusEuclideanChartedSpace
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let I₂ := 𝓘(ℝ, E₂)
  let F : ℝ × (Circle × Circle) → Circle × Circle := Function.uncurry irrationalTorusFlow
  have hF : ContMDiff (𝓘(ℝ).prod I₂) I₂ ∞ F := contMDiff_irrationalTorusFlow
  let f : (z : Circle × Circle) → TangentSpace I₂ z :=
    fun z ↦ mfderiv 𝓘(ℝ) I₂ (fun t : ℝ ↦ irrationalTorusFlow t z) 0 (1 : ℝ)
  have hF_deriv : ∀ z : Circle × Circle,
      f z = mfderiv (𝓘(ℝ).prod I₂) I₂ F (0, z) ((1 : ℝ), (0 : E₂)) := by
    intro z
    have h_line : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod I₂) (fun t : ℝ ↦ (t, z)) 0
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] TangentSpace I₂ z)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ)) 0).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I₂) z 0)
    have hF_md : MDifferentiableAt (𝓘(ℝ).prod I₂) I₂ F (0, z) :=
      (hF.mdifferentiable (by simp)) (0, z)
    have h_mfd := (hF_md.hasMFDerivAt.comp 0 h_line).mfderiv
    change mfderiv 𝓘(ℝ) I₂ (F ∘ fun t : ℝ ↦ (t, z)) 0 (1 : ℝ) = _
    rw [h_mfd]
    rfl
  have hf : ContMDiff I₂ I₂.tangent ∞
      (fun z ↦ (⟨z, f z⟩ : TangentBundle I₂ (Circle × Circle))) := by
    let s : Circle × Circle → TangentBundle (𝓘(ℝ).prod I₂) (ℝ × (Circle × Circle)) :=
      fun z ↦ (equivTangentBundleProd
          (I := 𝓘(ℝ)) (M := ℝ) (I' := I₂) (M' := Circle × Circle)).symm
        (⟨(0 : ℝ), (1 : ℝ)⟩, ⟨z, (0 : TangentSpace I₂ z)⟩)
    have hs : ContMDiff I₂ (𝓘(ℝ).prod I₂).tangent ∞ s :=
      (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ) (I' := I₂)
        (M' := Circle × Circle) (n := ∞)).comp
        (contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace I₂)))
    have hTF : ContMDiff (𝓘(ℝ).prod I₂).tangent I₂.tangent ∞
        (tangentMap (𝓘(ℝ).prod I₂) I₂ F) :=
      hF.contMDiff_tangentMap (by simp)
    refine (hTF.comp hs).congr fun z ↦ ?_
    have hz0 : F (0, z) = z := congrFun irrationalTorusFlow.map_zero z
    have hs_proj : ((equivTangentBundleProd (I := 𝓘(ℝ)) (M := ℝ) (I' := I₂)
        (M' := Circle × Circle)).symm
          (⟨(0 : ℝ), (1 : ℝ)⟩, ⟨z, (0 : TangentSpace I₂ z)⟩)).proj = (0, z) := rfl
    refine Bundle.TotalSpace.ext hz0.symm ?_
    refine heq_of_eq ?_
    rw [Function.comp_apply, tangentMap]
    dsimp [s]
    rw [hs_proj]
    exact hF_deriv z
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hfc : TauCeti.IsCompleteVectorField f :=
    TauCeti.isCompleteVectorField_of_compactSpace (hf.of_le h1inf)
  have hflow_eq : TauCeti.globalFlow f (hf.of_le h1inf) hfc = irrationalTorusFlow := by
    refine Flow.ext fun t z ↦ ?_
    have hγ : IsMIntegralCurve (fun s : ℝ ↦ irrationalTorusFlow s z) f := by
      intro t₀
      have hshift : (fun s : ℝ ↦ irrationalTorusFlow s z) =
          (fun u : ℝ ↦ irrationalTorusFlow u (irrationalTorusFlow t₀ z)) ∘
            (fun s : ℝ ↦ s - t₀) := by
        funext s
        simp only [Function.comp_apply, ← Flow.map_add, sub_add_cancel]
      have h_u0 : MDifferentiableAt 𝓘(ℝ) I₂
          (fun u : ℝ ↦ irrationalTorusFlow u (irrationalTorusFlow t₀ z)) (t₀ - t₀) := by
        rw [sub_self]
        exact (hF.mdifferentiable (by simp) (0, irrationalTorusFlow t₀ z)).comp 0
          ((mdifferentiableAt_id).prodMk mdifferentiableAt_const)
      have h_sub : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s - t₀) t₀
          (ContinuousLinearMap.id ℝ ℝ) := by
        have hsub0 := (hasDerivAt_id t₀ |>.sub_const t₀).hasFDerivAt.hasMFDerivAt
        rwa [show
          ContinuousLinearMap.id ℝ ℝ = ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) from
          by ext; simp]
      have h_res := h_u0.hasMFDerivAt.comp (f := fun s : ℝ ↦ s - t₀) t₀ h_sub
      rw [← hshift, sub_self] at h_res
      rw [show (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (f ((fun s : ℝ ↦ irrationalTorusFlow s z) t₀))) =
          ((mfderiv 𝓘(ℝ) I₂
              (fun u : ℝ ↦ irrationalTorusFlow u (irrationalTorusFlow t₀ z)) 0).comp
            (ContinuousLinearMap.id ℝ ℝ)) from by
        ext
        dsimp [f]
        exact one_smul ℝ _]
      exact h_res
    simpa using TauCeti.globalFlow_eq_of_isMIntegralCurve (hf.of_le h1inf) hfc hγ t
  have hcov : ∀ z : Circle × Circle,
      ∃ K : Set (Circle × Circle), IsCompact K ∧ z ∈ interior K ∧
        K ⊆ (chartAt E₂ z).source :=
    fun z ↦ exists_compact_subset (chartAt E₂ z).open_source (mem_chart_source E₂ z)
  choose K_pt hK_comp hK_int hK_sub using hcov
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun z ↦ interior (K_pt z))
    (fun z ↦ isOpen_interior) (fun z _ ↦ mem_iUnion.2 ⟨z, hK_int z⟩)
  have hs_ne : s.Nonempty := by
    by_contra hs_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
    have h11 : ((1, 1) : Circle × Circle) ∈ (univ : Set (Circle × Circle)) := mem_univ _
    have hmem := hs_cov h11
    simp [hs_empty] at hmem
  let κ := { z : Circle × Circle // z ∈ s }
  have : Nonempty κ := ⟨⟨hs_ne.choose, hs_ne.choose_spec⟩⟩
  let Ψ : κ → OpenPartialHomeomorph (Circle × Circle) E₂ := fun j ↦ chartAt E₂ j.1
  let K_Ψ : κ → Set (Circle × Circle) := fun j ↦ K_pt j.1
  have hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I₂ 2 (Circle × Circle) :=
    fun j ↦ IsManifold.chart_mem_maximalAtlas j.1
  have hK_Ψ_comp : ∀ j, IsCompact (K_Ψ j) := fun j ↦ hK_comp j.1
  have hK_Ψ_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source := fun j ↦ hK_sub j.1
  have h_univ : (⋃ j, K_Ψ j) = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨z₀, hz₀, hz_int⟩ := mem_iUnion₂.1 (hs_cov (mem_univ z))
    exact mem_iUnion.2 ⟨⟨z₀, hz₀⟩, interior_subset hz_int⟩
  have hp_omega : ((1, 1) : Circle × Circle) ∈
      omegaLimit atTop (fun t z ↦ TauCeti.globalFlow f (hf.of_le h1inf) hfc t z)
        {((1, 1) : Circle × Circle)} := by
    rw [hflow_eq]
    exact mem_omegaLimit_irrationalTorusFlow (1, 1)
  obtain ⟨g', hg', hgc', _, _, hg'_c1, _, P, hP_pos, _, hP_pt⟩ :=
    exists_c1_closing_of_mem_omegaLimit_compact hf Ψ hΨ K_Ψ hK_Ψ_comp hK_Ψ_sub hp_omega hδ
  refine ⟨f, hf, hfc, κ, inferInstance, inferInstance, Ψ, hΨ, K_Ψ, hK_Ψ_comp, hK_Ψ_sub,
    h_univ, g', hg', hgc', ?_, hg'_c1, P, hP_pos, hP_pt⟩
  intro t ht
  rw [hflow_eq]
  exact irrationalTorusFlow_nonperiodic (1, 1) t ht

/-- **Negative `[Nontrivial]` witness (wandering translation flow on `ℝ`)**:
the unit constant vector field on `ℝ` (`[Nontrivial ℝ]`) generates `φ t x = x + t`, which has
empty $\omega$-limit set and is everywhere wandering (`¬ IsNonwandering φ x`). -/
theorem exists_nontrivial_not_isNonwandering :
    ∃ (φ : Flow ℝ ℝ) (x : ℝ),
      ¬ IsNonwandering φ x ∧ omegaLimit atTop (fun t z ↦ φ t z) {x} = ∅ := by
  let φ : Flow ℝ ℝ :=
    { toFun := fun t x ↦ t + x
      cont' := continuous_fst.add continuous_snd
      map_add' := fun t₁ t₂ x ↦ add_assoc t₁ t₂ x
      map_zero' := fun x ↦ zero_add x }
  refine ⟨φ, (0 : ℝ), fun hnw ↦ ?_, ?_⟩
  · rw [isNonwandering_iff] at hnw
    obtain ⟨y, hy, t, ht, hty⟩ :=
      hnw (Ioo (-1 / 2) (1 / 2)) isOpen_Ioo ⟨by norm_num, by norm_num⟩ 2
    change t + y ∈ Ioo (-1 / 2 : ℝ) (1 / 2) at hty
    linarith [hy.1, hty.2]
  · ext y
    simp only [mem_empty_iff_false, iff_false]
    intro hy
    rw [mem_omegaLimit_iff_frequently] at hy
    have hfreq := hy (ball y 1) (ball_mem_nhds y zero_lt_one)
    obtain ⟨t, ht_ge, ⟨z, hz_eq, htz⟩⟩ := hfreq.forall_exists_of_atTop (|y| + 2)
    rw [mem_singleton_iff] at hz_eq
    subst hz_eq
    change t + 0 ∈ ball y 1 at htz
    rw [add_zero, mem_ball, Real.dist_eq] at htz
    linarith [abs_lt.1 htz, le_abs_self y]

/-- **Negative `[Nontrivial]` equilibrium witness**:
on the nontrivial $2$-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)`, the zero vector
field vanishes everywhere, is nonwandering with compact orbit closure `{0}`, and closes trivially
via `exists_c1_closing_around_arc_of_isNonwandering` with `g' = 0` and `L_supp = ∅`. -/
theorem exists_nontrivial_equilibrium_closing :
    ∃ (f : (x : EuclideanSpace ℝ (Fin 2)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
      (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
        (fun x ↦ (⟨x, f x⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)))))
      (hfc : TauCeti.IsCompleteVectorField f)
      (p : EuclideanSpace ℝ (Fin 2)),
      f p = 0 ∧
      IsNonwandering
        (TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc) p ∧
      IsCompact (closure (Set.range (fun t : ℝ ↦
        TauCeti.globalFlow f (hf.of_le (WithTop.coe_le_coe.2 le_top)) hfc t p))) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let f : (x : E₂) → TangentSpace 𝓘(ℝ, E₂) x := fun _ ↦ 0
  have hf : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₂).tangent ∞
      (fun x ↦ (⟨x, f x⟩ : TangentBundle 𝓘(ℝ, E₂) E₂)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E₂))
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hfc : TauCeti.IsCompleteVectorField f := by
    rw [TauCeti.isCompleteVectorField_iff_maximalIntegralCurveInterval]
    intro x
    have hcurve : IsMIntegralCurve (fun _ : ℝ ↦ x) f := fun t ↦ by
      change HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E₂) (fun _ : ℝ ↦ x) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (f x))
      rw [show (ContinuousLinearMap.id ℝ ℝ).smulRight (f x) = 0 from by ext; simp [f]]
      exact hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E₂)) x t
    exact hcurve.maximalIntegralCurveInterval_eq_univ rfl
  have hfix : ∀ t : ℝ, TauCeti.globalFlow f (hf.of_le h1inf) hfc t 0 = 0 :=
    (TauCeti.forall_globalFlow_eq_self_iff (hf.of_le h1inf) hfc 0).2 rfl
  refine ⟨f, hf, hfc, 0, rfl, ?_, ?_⟩
  · rw [isNonwandering_iff]
    intro U _ h0U T
    exact ⟨0, h0U, max T 0, le_max_left T 0, by rw [hfix]; exact h0U⟩
  · have hr : Set.range (fun t : ℝ ↦ TauCeti.globalFlow f (hf.of_le h1inf) hfc t 0) = {0} := by
      ext y
      simp only [TauCeti.globalFlow_apply] at hfix
      simp [hfix]
    rw [hr, isClosed_singleton.closure_eq]
    exact isCompact_singleton

end Witnesses

end Dynamics.ClosingLemma
