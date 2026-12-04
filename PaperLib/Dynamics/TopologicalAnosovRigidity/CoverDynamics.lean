module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.CoverMetric
public import PaperLib.Dynamics.TopologicalAnosovRigidity.DeckRank

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Lifted Hyperbolic Dynamics and Small-Diameter Local Product Charts

This module develops Stage 1 lifted dynamics on the universal cover `(E, d̃)` of a compact
connected metric topological `n`-manifold `M` (`n ≥ 2`) equipped with a hyperbolic metric
homeomorphism `f : M ≃ₜ M` having uniform local product structure of split `(r, u)`:

1. **Lifted homeomorphism and deck equivariance**: `f : M ≃ₜ M` lifts to `f̃ : E ≃ₜ E` with
   `P ∘ f̃ = f ∘ P`, conjugating deck transformations via an automorphism of `deck P`. Hence no
   nontrivial deck transformation maps any point `u : E` into `W^s(f̃, u)` or `W^u(f̃, u)`.
2. **Lifted contraction and small-diameter local product charts**: uniform local product charts
   on `M` at a small scale `ε > 0` lift isometrically to centered charts `h̃_u : ℝ^r × ℝ^u → E`
   with `B(u, r₀) ⊆ range(h̃_u) ⊆ B(u, ε / 4)` and exponential `λ`-contraction on `ε`-local
   plaques.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Lifting homeomorphisms and no deck fixed leaves -/

section LiftAndDeck

/-- Any homeomorphism `f : M ≃ₜ M` of a connected base lifts along a covering map `P : E → M`
from a simply connected, locally path-connected total space `E` to `f̃ : E ≃ₜ E`
satisfying `P ∘ f̃ = f ∘ P`. -/
theorem exists_lift_homeomorph {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [ConnectedSpace M]
    {P : E → M} (hP : IsCoveringMap P) (f : M ≃ₜ M) :
    ∃ ftilde : E ≃ₜ E, ∀ u : E, P (ftilde u) = f (P u) := by
  have : Nonempty E := PathConnectedSpace.nonempty
  obtain ⟨u₀⟩ := ‹Nonempty E›
  have hP_surj : Function.Surjective P := by
    have hopen : IsOpen (Set.range P) := hP.isOpenMap.isOpen_range
    have hclosed : IsClosed (Set.range P) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨_, U, hxU, hU, _, H, _⟩ := hP x
      refine Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy hyR ↦ ?_)
      obtain ⟨e, rfl⟩ := hyR
      exact hx ⟨(H ⟨e, hy⟩).2.1, (H ⟨e, hy⟩).2.2⟩
    have hne : (Set.range P).Nonempty := ⟨P u₀, u₀, rfl⟩
    have huniv : Set.range P = Set.univ :=
      (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
    exact Set.range_eq_univ.mp huniv
  obtain ⟨u₁, hu₁⟩ := hP_surj (f (P u₀))
  let fp : C(E, M) := ⟨fun u ↦ f (P u), f.continuous.comp hP.continuous⟩
  let fsp : C(E, M) := ⟨fun u ↦ f.symm (P u), f.symm.continuous.comp hP.continuous⟩
  obtain ⟨g, ⟨hg₀, hgc⟩, -⟩ := hP.existsUnique_continuousMap_lifts fp u₀ u₁ hu₁
  have hu₀_eq : P u₀ = fsp u₁ := by
    change P u₀ = f.symm (P u₁)
    rw [hu₁, f.symm_apply_apply]
  obtain ⟨k, ⟨hk₁, hkc⟩, -⟩ := hP.existsUnique_continuousMap_lifts fsp u₁ u₀ hu₀_eq
  have hkg : ∀ u : E, k (g u) = u := by
    have hcomp : (P ∘ fun u ↦ k (g u)) = P ∘ id := by
      funext u
      have h1 : P (k (g u)) = f.symm (P (g u)) := congrFun hkc (g u)
      have h2 : P (g u) = f (P u) := congrFun hgc u
      simp only [Function.comp_apply, id_eq, h1, h2, f.symm_apply_apply]
    exact congrFun (hP.eq_of_comp_eq (k.continuous.comp g.continuous) continuous_id hcomp u₀
      (by simp [hg₀, hk₁]))
  have hgk : ∀ u : E, g (k u) = u := by
    have hcomp : (P ∘ fun u ↦ g (k u)) = P ∘ id := by
      funext u
      have h1 : P (g (k u)) = f (P (k u)) := congrFun hgc (k u)
      have h2 : P (k u) = f.symm (P u) := congrFun hkc u
      simp only [Function.comp_apply, id_eq, h1, h2, f.apply_symm_apply]
    exact congrFun (hP.eq_of_comp_eq (g.continuous.comp k.continuous) continuous_id hcomp u₁
      (by simp [hk₁, hg₀]))
  refine ⟨⟨⟨g, k, hkg, hgk⟩, g.continuous, k.continuous⟩, fun u ↦ congrFun hgc u⟩

/-- Conjugating a deck transformation by a lifted homeomorphism `f̃` yields a deck transformation,
preserving nontriviality for all integer iterates `f̃ ^ m`. -/
theorem exists_deck_conj_zpow {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    {P : E → M} {f : M ≃ₜ M} {ftilde : E ≃ₜ E} (hsem : ∀ u : E, P (ftilde u) = f (P u))
    (m : ℤ) (g : deck P) :
    ∃ h : deck P, (g ≠ 1 → h ≠ 1) ∧
      ∀ u : E, (ftilde ^ m) (g • u) = h • (ftilde ^ m) u := by
  have hsem_symm : ∀ u : E, P (ftilde.symm u) = f.symm (P u) := fun u ↦ by
    apply f.injective
    rw [← hsem, ftilde.apply_symm_apply, f.apply_symm_apply]
  have hsem_zpow : ∀ (k : ℤ) (u : E), P ((ftilde ^ k) u) = (f ^ k) (P u) := fun k u ↦ by
    induction k using Int.induction_on generalizing u with
    | zero => simp
    | succ j ih =>
      rw [add_comm (j : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
        Homeomorph.mul_apply, Homeomorph.mul_apply, hsem, ih]
    | pred j ih =>
      rw [sub_eq_add_neg, add_comm (-(j : ℤ)), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Homeomorph.mul_apply, Homeomorph.mul_apply]
      change P (ftilde.symm ((ftilde ^ (-(j : ℤ))) u)) = f.symm ((f ^ (-(j : ℤ))) (P u))
      rw [hsem_symm, ih]
  have hg_P : ∀ v : E, P (g.1 v) = P v := fun v ↦ congrFun g.2 v
  let φ : E ≃ₜ E := (ftilde ^ (-m)).trans (g.1.trans (ftilde ^ m))
  have hφ_comp : P ∘ φ = P := by
    funext u
    simp only [Function.comp_apply, φ, Homeomorph.trans_apply, hsem_zpow]
    rw [hg_P ((ftilde ^ (-m)) u), hsem_zpow, ← Homeomorph.mul_apply, ← zpow_add,
      add_neg_cancel, zpow_zero, Homeomorph.one_apply]
  let h : deck P := ⟨φ, hφ_comp⟩
  refine ⟨h, fun hg h1 ↦ hg ?_, fun u ↦ ?_⟩
  · apply Subtype.ext
    ext u
    have h1_u : φ ((ftilde ^ m) u) = (ftilde ^ m) u := by
      have := congrArg (fun d : deck P ↦ d.1 ((ftilde ^ m) u)) h1
      simpa only [h, Subgroup.coe_one, Homeomorph.one_apply] using this
    simp only [φ, Homeomorph.trans_apply] at h1_u
    have hinv : (ftilde ^ (-m)) ((ftilde ^ m) u) = u := by
      rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
    rw [hinv] at h1_u
    exact (ftilde ^ m).injective h1_u
  · change (ftilde ^ m) (g.1 u) = (ftilde ^ m) (g.1 ((ftilde ^ (-m)) ((ftilde ^ m) u)))
    have hinv : (ftilde ^ (-m)) ((ftilde ^ m) u) = u := by
      rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
    rw [hinv]

/-- No nontrivial deck transformation maps any point `u : E` into its global stable leaf
`W^s(f̃, u)`. -/
theorem deck_smul_notMem_stableSet {E M : Type*} [MetricSpace E] [TopologicalSpace M]
    {P : E → M} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hdeck_sep : ∀ g : deck P, g ≠ 1 → ∀ u : E, r₁ ≤ dist u (g • u))
    {f : M ≃ₜ M} {ftilde : E ≃ₜ E} (hsem : ∀ u : E, P (ftilde u) = f (P u))
    {g : deck P} (hg : g ≠ 1) (u : E) : g • u ∉ stableSet ftilde u := by
  intro hmem
  rw [mem_stableSet_iff, Metric.tendsto_atTop] at hmem
  obtain ⟨N, hN⟩ := hmem r₁ hr₁
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
  obtain ⟨h, hh_ne, hh_eq⟩ := exists_deck_conj_zpow hsem (N : ℤ) g
  rw [hh_eq] at hlt
  exact not_lt_of_ge (hdeck_sep h (hh_ne hg) ((ftilde ^ (N : ℤ)) u)) hlt

/-- No nontrivial deck transformation maps any point `u : E` into its global unstable leaf
`W^u(f̃, u)`. -/
theorem deck_smul_notMem_unstableSet {E M : Type*} [MetricSpace E] [TopologicalSpace M]
    {P : E → M} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hdeck_sep : ∀ g : deck P, g ≠ 1 → ∀ u : E, r₁ ≤ dist u (g • u))
    {f : M ≃ₜ M} {ftilde : E ≃ₜ E} (hsem : ∀ u : E, P (ftilde u) = f (P u))
    {g : deck P} (hg : g ≠ 1) (u : E) : g • u ∉ unstableSet ftilde u := by
  intro hmem
  rw [mem_unstableSet_iff, Metric.tendsto_atTop] at hmem
  obtain ⟨N, hN⟩ := hmem r₁ hr₁
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
  obtain ⟨h, hh_ne, hh_eq⟩ := exists_deck_conj_zpow hsem (-(N : ℤ)) g
  rw [hh_eq] at hlt
  exact not_lt_of_ge (hdeck_sep h (hh_ne hg) ((ftilde ^ (-(N : ℤ))) u)) hlt

end LiftAndDeck

/-! ### 2. Lifting metric contraction and small-diameter uniform local product charts -/

section CoverPlaqueContractionAndCharts

/-- Local isometric inverse of `P : E → M` centered at `u : E` on `Metric.ball (P u) r₁`. -/
private noncomputable def localLiftAt {E M : Type*} [MetricSpace E] [MetricSpace M]
    {P : E → M} {r₁ : ℝ}
    (hP_lift : ∀ (u : E) (y : M), dist (P u) y < r₁ → ∃! v : E, dist u v < r₁ ∧ P v = y)
    (u : E) (y : Metric.ball (P u) r₁) : E :=
  (hP_lift u y.1 (by simpa only [Metric.mem_ball, dist_comm] using y.2)).choose

private lemma localLiftAt_spec {E M : Type*} [MetricSpace E] [MetricSpace M]
    {P : E → M} {r₁ : ℝ}
    (hP_lift : ∀ (u : E) (y : M), dist (P u) y < r₁ → ∃! v : E, dist u v < r₁ ∧ P v = y)
    (u : E) (y : Metric.ball (P u) r₁) :
    dist u (localLiftAt hP_lift u y) < r₁ ∧ P (localLiftAt hP_lift u y) = y.1 :=
  (hP_lift u y.1 (by simpa only [Metric.mem_ball, dist_comm] using y.2)).choose_spec.1

private lemma localLiftAt_unique {E M : Type*} [MetricSpace E] [MetricSpace M]
    {P : E → M} {r₁ : ℝ}
    (hP_lift : ∀ (u : E) (y : M), dist (P u) y < r₁ → ∃! v : E, dist u v < r₁ ∧ P v = y)
    (u : E) (y : Metric.ball (P u) r₁) {w : E} (hw_lt : dist u w < r₁) (hw_P : P w = y.1) :
    w = localLiftAt hP_lift u y :=
  (hP_lift u y.1 (by simpa only [Metric.mem_ball, dist_comm] using y.2)).choose_spec.2 w
    ⟨hw_lt, hw_P⟩

private lemma localLiftAt_self {E M : Type*} [MetricSpace E] [MetricSpace M]
    {P : E → M} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hP_lift : ∀ (u : E) (y : M), dist (P u) y < r₁ → ∃! v : E, dist u v < r₁ ∧ P v = y)
    (u : E) : localLiftAt hP_lift u ⟨P u, Metric.mem_ball_self hr₁⟩ = u :=
  (localLiftAt_unique hP_lift u ⟨P u, Metric.mem_ball_self hr₁⟩
    (by simpa using hr₁) rfl).symm

private lemma localLiftAt_isometry_half {E M : Type*} [MetricSpace E] [MetricSpace M]
    {P : E → M} {r₁ : ℝ}
    (hP_lift : ∀ (u : E) (y : M), dist (P u) y < r₁ → ∃! v : E, dist u v < r₁ ∧ P v = y)
    (hP_loc_iso : ∀ u v : E, dist u v < r₁ → dist u v = dist (P u) (P v))
    (u : E) {y₁ y₂ : Metric.ball (P u) r₁}
    (hy₁ : dist (P u) y₁.1 < r₁ / 2) (hy₂ : dist (P u) y₂.1 < r₁ / 2) :
    dist (localLiftAt hP_lift u y₁) (localLiftAt hP_lift u y₂) = dist y₁.1 y₂.1 := by
  have h1 := localLiftAt_spec hP_lift u y₁
  have h2 := localLiftAt_spec hP_lift u y₂
  have hd1 : dist u (localLiftAt hP_lift u y₁) < r₁ / 2 := by
    rw [hP_loc_iso _ _ h1.1, h1.2]; exact hy₁
  have hd2 : dist u (localLiftAt hP_lift u y₂) < r₁ / 2 := by
    rw [hP_loc_iso _ _ h2.1, h2.2]; exact hy₂
  have hd12 : dist (localLiftAt hP_lift u y₁) (localLiftAt hP_lift u y₂) < r₁ := by
    have := dist_triangle_left (localLiftAt hP_lift u y₁) (localLiftAt hP_lift u y₂) u
    linarith
  rw [hP_loc_iso _ _ hd12, h1.2, h2.2]

private lemma localLiftAt_isOpenEmbedding_half {E M : Type*} [MetricSpace E] [MetricSpace M]
    {P : E → M} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hP_lip : ∀ u v : E, dist (P u) (P v) ≤ dist u v)
    (hP_lift : ∀ (u : E) (y : M), dist (P u) y < r₁ → ∃! v : E, dist u v < r₁ ∧ P v = y)
    (hP_loc_iso : ∀ u v : E, dist u v < r₁ → dist u v = dist (P u) (P v))
    (u : E) :
    Topology.IsOpenEmbedding (fun y : Metric.ball (P u) (r₁ / 2) ↦
      localLiftAt hP_lift u ⟨y.1, Metric.ball_subset_ball (half_le_self hr₁.le) y.2⟩) := by
  let g : Metric.ball (P u) (r₁ / 2) → E := fun y ↦
    localLiftAt hP_lift u ⟨y.1, Metric.ball_subset_ball (half_le_self hr₁.le) y.2⟩
  have hg_iso : Isometry g := isometry_iff_dist_eq.mpr fun y₁ y₂ ↦
    localLiftAt_isometry_half hP_lift hP_loc_iso u
      (by simpa only [Metric.mem_ball, dist_comm] using y₁.2)
      (by simpa only [Metric.mem_ball, dist_comm] using y₂.2)
  have hrange : Set.range g = Metric.ball u (r₁ / 2) := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      have hs := localLiftAt_spec hP_lift u
        ⟨y.1, Metric.ball_subset_ball (half_le_self hr₁.le) y.2⟩
      rw [Metric.mem_ball, dist_comm, hP_loc_iso _ _ hs.1, hs.2, dist_comm]
      exact y.2
    · intro hv
      have hv_r₁ : dist u v < r₁ := by
        rw [Metric.mem_ball, dist_comm] at hv; linarith
      have hPv : P v ∈ Metric.ball (P u) (r₁ / 2) := by
        rw [Metric.mem_ball] at hv ⊢
        exact (hP_lip v u).trans_lt hv
      refine ⟨⟨P v, hPv⟩, ?_⟩
      exact (localLiftAt_unique hP_lift u
        ⟨P v, Metric.ball_subset_ball (half_le_self hr₁.le) hPv⟩ hv_r₁ rfl).symm
  exact ⟨hg_iso.isEmbedding, hrange ▸ Metric.isOpen_ball⟩

/-- Uniform path-connected ball lemma on a compact metric topological `n`-manifold: for every
`η > 0`, there is `δ ∈ (0, η)` such that any two points at distance `< δ` are joined by a path
staying inside the open `η`-ball around the starting point. -/
theorem exists_path_in_ball_of_chartedSpace {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ < η ∧ ∀ x y : M, dist x y < δ →
      ∃ γ : Path x y, ∀ t : unitInterval, dist (γ t) x < η := by
  have hLPC : LocallyPathConnectedSpace M :=
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).locallyPathConnectedSpace_of_chartedSpace
      M
  have hcov_ball : ∀ p : M, ∃ (W V : Set M), IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      IsPathConnected V ∧ V ⊆ Metric.ball p (η / 2) := fun p ↦ by
    obtain ⟨V, ⟨hV_nhds, hV_pc⟩, hV_sub⟩ :=
      (hLPC.path_connected_basis p).mem_iff.mp (Metric.ball_mem_nhds p (half_pos hη))
    obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp hV_nhds
    exact ⟨W, V, hW_open, hpW, hW_sub, hV_pc, hV_sub⟩
  choose W V hW_open hpW hWV hV_pc hV_sub using hcov_ball
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := lebesgue_number_lemma_of_metric isCompact_univ hW_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hpW x⟩)
  let δ : ℝ := min δ₀ (η / 2)
  refine ⟨δ, lt_min hδ₀_pos (half_pos hη),
    (min_le_right _ _).trans_lt (half_lt_self hη), fun x y hxy ↦ ?_⟩
  obtain ⟨p, hp⟩ := hδ₀ x (Set.mem_univ x)
  have hxV : x ∈ V p := hWV p (hp (Metric.mem_ball_self hδ₀_pos))
  have hyV : y ∈ V p := hWV p
    (hp (Metric.mem_ball.mpr (by rw [dist_comm]; exact hxy.trans_le (min_le_left _ _))))
  obtain ⟨γ, hγ⟩ := (hV_pc p).joinedIn x hxV y hyV
  refine ⟨γ, fun t ↦ ?_⟩
  have htp : dist (γ t) p < η / 2 := Metric.mem_ball.mp (hV_sub p (hγ t))
  have hxp : dist x p < η / 2 := Metric.mem_ball.mp (hV_sub p hxV)
  have htri := dist_triangle_right (γ t) x p
  linarith

/-- On the locally isometric universal cover `(E, d̃)`, there is `η_f ∈ (0, r₁ / 2)` at which
both `f̃` and `f̃.symm` preserve projected distances identically and map `η_f`-close pairs
into `< r₁ / 2` pairs. -/
theorem exists_small_dist_lift_eq {n : ℕ} {E M : Type*} [MetricSpace E] [MetricSpace M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {P : E → M} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hP_lip : ∀ u v : E, dist (P u) (P v) ≤ dist u v)
    (hP_lift : ∀ (u : E) (y : M), dist (P u) y < r₁ → ∃! v : E, dist u v < r₁ ∧ P v = y)
    (hP_loc_iso : ∀ u v : E, dist u v < r₁ → dist u v = dist (P u) (P v))
    {f : M ≃ₜ M} {ftilde : E ≃ₜ E} (hsem : ∀ u : E, P (ftilde u) = f (P u)) :
    ∃ η_f > 0, η_f < r₁ / 2 ∧ ∀ a b : E, dist a b < η_f →
      (dist (ftilde a) (ftilde b) = dist (f (P a)) (f (P b)) ∧
        dist (ftilde a) (ftilde b) < r₁ / 2) ∧
      (dist (ftilde.symm a) (ftilde.symm b) = dist (f.symm (P a)) (f.symm (P b)) ∧
        dist (ftilde.symm a) (ftilde.symm b) < r₁ / 2) := by
  have hsem_symm : ∀ u : E, P (ftilde.symm u) = f.symm (P u) := fun u ↦ by
    apply f.injective
    rw [← hsem, ftilde.apply_symm_apply, f.apply_symm_apply]
  have huc_f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have huc_fs := CompactSpace.uniformContinuous_of_continuous f.symm.continuous
  obtain ⟨η₁, hη₁_pos, hη₁_f⟩ :=
    Metric.uniformContinuous_iff.mp huc_f (r₁ / 2) (half_pos hr₁)
  obtain ⟨η₂, hη₂_pos, hη₂_fs⟩ :=
    Metric.uniformContinuous_iff.mp huc_fs (r₁ / 2) (half_pos hr₁)
  let η : ℝ := min (min η₁ η₂) (r₁ / 2)
  have hη_pos : 0 < η := lt_min (lt_min hη₁_pos hη₂_pos) (half_pos hr₁)
  obtain ⟨η_f, hηf_pos, hηf_lt, hpath⟩ :=
    exists_path_in_ball_of_chartedSpace (n := n) (M := M) hη_pos
  have hstep : ∀ {g : M ≃ₜ M} {gt : E ≃ₜ E} (_ : ∀ u, P (gt u) = g (P u))
      (_ : ∀ x y : M, dist x y < η → dist (g x) (g y) < r₁ / 2)
      {a b : E}, dist a b < η_f →
      dist (gt a) (gt b) = dist (g (P a)) (g (P b)) ∧ dist (gt a) (gt b) < r₁ / 2 := by
    intro g gt hgt_sem hgt_uc a b hab
    have hPab : dist (P a) (P b) < η_f := (hP_lip a b).trans_lt hab
    obtain ⟨γ, hγ⟩ := hpath (P a) (P b) hPab
    have hγ_r₁ : ∀ t : unitInterval, dist (γ t) (P a) < r₁ / 2 := fun t ↦
      (hγ t).trans_le (min_le_right _ _)
    let γt : unitInterval → E := fun t ↦
      localLiftAt hP_lift a
        ⟨γ t, Metric.mem_ball.mpr ((hγ_r₁ t).trans (half_lt_self hr₁))⟩
    have hγt_cont : Continuous γt := by
      have hsub_cont : Continuous (fun t : unitInterval ↦
          (⟨γ t, Metric.mem_ball.mpr (hγ_r₁ t)⟩ : Metric.ball (P a) (r₁ / 2))) :=
        γ.continuous.subtype_mk (fun t ↦ Metric.mem_ball.mpr (hγ_r₁ t))
      exact (localLiftAt_isOpenEmbedding_half hr₁ hP_lip hP_lift hP_loc_iso a).continuous.comp
        hsub_cont
    have hγt_0 : γt 0 = a := by
      have h0 : γ 0 = P a := γ.source
      exact (localLiftAt_unique hP_lift a _ (by simpa using hr₁) h0.symm).symm
    have hγt_1 : γt 1 = b := by
      have h1 : γ 1 = P b := γ.target
      have hab_r₁ : dist a b < r₁ :=
        hab.trans (hηf_lt.trans ((min_le_right _ _).trans_lt (half_lt_self hr₁)))
      exact (localLiftAt_unique hP_lift a _ hab_r₁ h1.symm).symm
    let S : Set unitInterval := {t : unitInterval | dist (gt a) (gt (γt t)) < r₁ / 2}
    have hS_open : IsOpen S :=
      isOpen_lt (continuous_const.dist (gt.continuous.comp hγt_cont)) continuous_const
    have hS_closed : IsClosed S := by
      rw [← closure_subset_iff_isClosed]
      intro t ht
      have hle : dist (gt a) (gt (γt t)) ≤ r₁ / 2 := by
        have hcl : IsClosed {s : unitInterval | dist (gt a) (gt (γt s)) ≤ r₁ / 2} :=
          isClosed_le (continuous_const.dist (gt.continuous.comp hγt_cont)) continuous_const
        have hsub : S ⊆ {s : unitInterval | dist (gt a) (gt (γt s)) ≤ r₁ / 2} := by
          intro s hs
          change dist (gt a) (gt (γt s)) < r₁ / 2 at hs
          exact le_of_lt hs
        exact closure_minimal hsub hcl ht
      have hlt_r₁ : dist (gt a) (gt (γt t)) < r₁ := hle.trans_lt (half_lt_self hr₁)
      change dist (gt a) (gt (γt t)) < r₁ / 2
      rw [hP_loc_iso _ _ hlt_r₁, hgt_sem, hgt_sem, (localLiftAt_spec hP_lift a _).2]
      exact hgt_uc (P a) (γ t) (by rw [dist_comm]; exact hγ t)
    have h0S : (0 : unitInterval) ∈ S := by
      change dist (gt a) (gt (γt 0)) < r₁ / 2
      rw [hγt_0, dist_self]; exact half_pos hr₁
    have hS_eq : S = Set.univ :=
      (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨0, h0S⟩)
    have h1S : (1 : unitInterval) ∈ S := hS_eq.symm ▸ Set.mem_univ 1
    change dist (gt a) (gt (γt 1)) < r₁ / 2 at h1S
    rw [hγt_1] at h1S
    have heq := hP_loc_iso (gt a) (gt b) (h1S.trans (half_lt_self hr₁))
    rw [hgt_sem, hgt_sem] at heq
    exact ⟨heq, h1S⟩
  refine ⟨η_f, hηf_pos, hηf_lt.trans_le (min_le_right _ _), fun a b hab ↦ ⟨?_, ?_⟩⟩
  · exact hstep hsem
      (fun x y hxy ↦ hη₁_f (hxy.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
      hab
  · exact hstep hsem_symm
      (fun x y hxy ↦ hη₂_fs (hxy.trans_le ((min_le_left _ _).trans (min_le_right _ _)))) hab

/-- On a compact space `M`, given `HasUniformLocalProductSplit r u f` and a two-sided `c`-expansive
constant, for every `ε > 0` with `2 * ε ≤ c` and every `R > 0`, there exists `r₀ > 0` such that
every `x : M` admits a centered local product chart of scale `ε` with
`Metric.ball x r₀ ⊆ Set.range h ⊆ Metric.ball x R`. -/
theorem exists_shrunk_uniform_charts {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    {r u : ℕ} {c ε R : ℝ} {f : M ≃ₜ M} (hf_exp : IsTwoSidedExpansiveWith c f)
    (hf_lp : HasUniformLocalProductSplit r u f) (hε_pos : 0 < ε) (h2ε : 2 * ε ≤ c)
    (hR : 0 < R) :
    ∃ r₀ > 0, ∀ x : M, ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → M,
      IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧
        Metric.ball x r₀ ⊆ Set.range h ∧ Set.range h ⊆ Metric.ball x R := by
  classical
  have hpoint : ∀ p : M, ∃ (U : Set M) (_ : IsOpen U)
      (φ : ↥U ≃ₜ EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) (ρ : ℝ),
      0 < ρ ∧ (∃ hpU : p ∈ U, φ ⟨p, hpU⟩ = (0, 0)) ∧
      (∀ z : ↥U, (φ z).1 ∈ Metric.ball 0 ρ → (φ z).2 ∈ Metric.ball 0 ρ →
        (z : M) ∈ Metric.ball p (R / 2)) ∧
      (∀ (z w : ↥U),
        (φ z).1 ∈ Metric.ball 0 ρ → (φ z).2 ∈ Metric.ball 0 ρ →
        (φ w).1 ∈ Metric.ball 0 ρ → (φ w).2 ∈ Metric.ball 0 ρ →
          (((w : M) ∈ localStableSet f ε z ↔ (φ w).2 = (φ z).2) ∧
            ((w : M) ∈ localUnstableSet f ε z ↔ (φ w).1 = (φ z).1))) := fun p ↦ by
    have hp : HasLocalProductAt r u f p := by
      have hmem : p ∈ localProductLocus r u f := hf_lp.1.symm ▸ Set.mem_univ p
      exact hmem
    obtain ⟨U, hU, φ, ρ₀, hρ₀_pos, ⟨hpU, hφ0⟩, hslice⟩ :=
      exists_local_box_chart_at_point hf_exp hε_pos h2ε hp
    have hpre_open : IsOpen ((fun q ↦ (φ.symm q : M)) ⁻¹' Metric.ball p (R / 2)) :=
      Metric.isOpen_ball.preimage (continuous_subtype_val.comp φ.symm.continuous)
    have h0_mem : ((0 : EuclideanSpace ℝ (Fin r)), (0 : EuclideanSpace ℝ (Fin u))) ∈
        (fun q ↦ (φ.symm q : M)) ⁻¹' Metric.ball p (R / 2) := by
      rw [Set.mem_preimage, Metric.mem_ball,
        show φ.symm (0, 0) = ⟨p, hpU⟩ from
          φ.injective (by rw [φ.apply_symm_apply, hφ0]), dist_self]
      exact half_pos hR
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hpre_open (0, 0) h0_mem
    let ρ : ℝ := min ρ₀ ρ₁
    have hρ_pos : 0 < ρ := lt_min hρ₀_pos hρ₁_pos
    refine ⟨U, hU, φ, ρ, hρ_pos, ⟨hpU, hφ0⟩, fun z hz1 hz2 ↦ ?_,
      fun z w hz1 hz2 hw1 hw2 ↦ hslice z w
        (Metric.ball_subset_ball (min_le_left _ _) hz1)
        (Metric.ball_subset_ball (min_le_left _ _) hz2)
        (Metric.ball_subset_ball (min_le_left _ _) hw1)
        (Metric.ball_subset_ball (min_le_left _ _) hw2)⟩
    have hpre := hρ₁_sub (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.ball_subset_ball (min_le_right _ _) hz1)
        (Metric.ball_subset_ball (min_le_right _ _) hz2))
    simpa only [Set.mem_preimage, φ.symm_apply_apply] using hpre
  choose U hU φ ρ hρ_pos hp0 hboxR hslice using hpoint
  let V : M → Set M := fun p ↦ Subtype.val '' {z : ↥(U p) |
    ((φ p) z).1 ∈ Metric.ball 0 (ρ p / 4) ∧ ((φ p) z).2 ∈ Metric.ball 0 (ρ p / 4)}
  have hV_open : ∀ p : M, IsOpen (V p) := fun p ↦
    (hU p).isOpenMap_subtype_val _
      ((Metric.isOpen_ball.preimage (continuous_fst.comp (φ p).continuous)).inter
        (Metric.isOpen_ball.preimage (continuous_snd.comp (φ p).continuous)))
  have hcov : (Set.univ : Set M) ⊆ ⋃ p : M, V p := fun x _ ↦ by
    rw [Set.mem_iUnion]
    obtain ⟨hxU, hx0⟩ := hp0 x
    refine ⟨x, ⟨x, hxU⟩, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, hx0]
    exact ⟨Metric.mem_ball_self (by linarith [hρ_pos x]),
      Metric.mem_ball_self (by linarith [hρ_pos x])⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := lebesgue_number_lemma_of_metric isCompact_univ hV_open hcov
  refine ⟨r₀, hr₀_pos, fun x ↦ ?_⟩
  obtain ⟨p, hball_Vp⟩ := hr₀ x (Set.mem_univ x)
  obtain ⟨xSub, ⟨hx1_4, hx2_4⟩, hx_eq⟩ := hball_Vp (Metric.mem_ball_self hr₀_pos)
  have hx1_2 : ((φ p) xSub).1 ∈ Metric.ball 0 (ρ p / 2) := by
    rw [Metric.mem_ball] at hx1_4 ⊢; linarith [hρ_pos p]
  have hx2_2 : ((φ p) xSub).2 ∈ Metric.ball 0 (ρ p / 2) := by
    rw [Metric.mem_ball] at hx2_4 ⊢; linarith [hρ_pos p]
  obtain ⟨h, hh, hh0, hrange⟩ :=
    exists_centered_chart_in_box (hU p) (hρ_pos p) (hslice p) hx1_2 hx2_2
  refine ⟨h, hh, hh0.trans hx_eq, ?_, ?_⟩
  · rw [← hrange]
    intro y hy
    obtain ⟨zSub, ⟨hz1_4, hz2_4⟩, rfl⟩ := hball_Vp hy
    rw [Metric.mem_ball] at hx1_4 hx2_4 hz1_4 hz2_4
    refine ⟨zSub, ⟨Metric.mem_ball.mpr ?_, Metric.mem_ball.mpr ?_⟩, rfl⟩
    · linarith [dist_triangle_right ((φ p) zSub).1 ((φ p) xSub).1 0]
    · linarith [dist_triangle_right ((φ p) zSub).2 ((φ p) xSub).2 0]
  · rw [← hrange]
    rintro y ⟨zSub, ⟨hz1, hz2⟩, rfl⟩
    have hz1_ρ : ((φ p) zSub).1 ∈ Metric.ball 0 (ρ p) := by
      rw [Metric.mem_ball] at hz1 hx1_2 ⊢
      linarith [dist_triangle ((φ p) zSub).1 ((φ p) xSub).1 0]
    have hz2_ρ : ((φ p) zSub).2 ∈ Metric.ball 0 (ρ p) := by
      rw [Metric.mem_ball] at hz2 hx2_2 ⊢
      linarith [dist_triangle ((φ p) zSub).2 ((φ p) xSub).2 0]
    have hx1_ρ : ((φ p) xSub).1 ∈ Metric.ball 0 (ρ p) :=
      Metric.ball_subset_ball (half_le_self (hρ_pos p).le) hx1_2
    have hx2_ρ : ((φ p) xSub).2 ∈ Metric.ball 0 (ρ p) :=
      Metric.ball_subset_ball (half_le_self (hρ_pos p).le) hx2_2
    have hz_R2 : dist (zSub : M) p < R / 2 := Metric.mem_ball.mp (hboxR p zSub hz1_ρ hz2_ρ)
    have hx_R2 : dist x p < R / 2 := by
      rw [← hx_eq]; exact Metric.mem_ball.mp (hboxR p xSub hx1_ρ hx2_ρ)
    rw [Metric.mem_ball]
    linarith [dist_triangle_right (zSub : M) x p]

/-- Main Stage 1 metric lifting theorem: lifts uniform small-diameter centered local product charts
and exponential `λ`-contraction on `ε`-local plaques from `(M, f)` to the universal cover
`(E, f̃)`. -/
theorem exists_lifted_uniform_charts_and_contraction {n r u : ℕ} {E M : Type*}
    [MetricSpace E] [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {P : E → M} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hP_lip : ∀ a b : E, dist (P a) (P b) ≤ dist a b)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    {f : M ≃ₜ M} (hf_hyp : IsHyperbolicMetric f) (hf_lp : HasUniformLocalProductSplit r u f)
    {ftilde : E ≃ₜ E} (hsem : ∀ a : E, P (ftilde a) = f (P a)) :
    ∃ (lam : ℝ) (_ : lam ∈ Set.Ioo (0 : ℝ) 1) (ε : ℝ) (_ : 0 < ε)
      (r₀ : ℝ) (_ : 0 < r₀),
      (∀ a : E, ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → E,
        IsLocalProductChart r u ftilde ε h ∧ h (0, 0) = a ∧
          Metric.ball a r₀ ⊆ Set.range h ∧ Set.range h ⊆ Metric.ball a (ε / 4)) ∧
      (∀ a b : E, b ∈ localStableSet ftilde ε a →
        ∀ k : ℕ,
          dist ((ftilde ^ (k : ℤ)) a) ((ftilde ^ (k : ℤ)) b) ≤ lam ^ k * dist a b) ∧
      (∀ a b : E, b ∈ localUnstableSet ftilde ε a →
        ∀ k : ℕ,
          dist ((ftilde ^ (-(k : ℤ))) a) ((ftilde ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b) := by
  obtain ⟨lam, hlam, ε_hyp, hε_hyp, _, _, hcon_s, hcon_u, -⟩ := hf_hyp
  obtain ⟨c, hf_exp⟩ := hf_lp.isTwoSidedExpansive
  obtain ⟨η_f, hηf_pos, hηf_lt, hlift_eq⟩ :=
    exists_small_dist_lift_eq (n := n) hr₁ hP_lip hP_lift hP_loc_iso hsem
  let ε : ℝ := min (min (η_f / 2) ε_hyp) (c / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hηf_pos) hε_hyp) (half_pos hf_exp.1)
  have hε_ηf : ε < η_f :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hηf_pos))
  have hε_hyp_le : ε ≤ ε_hyp := (min_le_left _ _).trans (min_le_right _ _)
  have h2ε_c : 2 * ε ≤ c := by linarith [min_le_right (min (η_f / 2) ε_hyp) (c / 2)]
  have hε_r₁ : ε < r₁ / 2 := hε_ηf.trans hηf_lt
  -- Inductive distance preservation on local plaques.
  have hsem_zpow : ∀ (m : ℤ) (a : E), P ((ftilde ^ m) a) = (f ^ m) (P a) := fun m a ↦ by
    have hsem_s : ∀ w : E, P (ftilde.symm w) = f.symm (P w) := fun w ↦ by
      apply f.injective; rw [← hsem, ftilde.apply_symm_apply, f.apply_symm_apply]
    induction m using Int.induction_on generalizing a with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
        Homeomorph.mul_apply, Homeomorph.mul_apply, hsem, ih]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-(k : ℤ)), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Homeomorph.mul_apply, Homeomorph.mul_apply]
      change P (ftilde.symm ((ftilde ^ (-(k : ℤ))) a)) = f.symm ((f ^ (-(k : ℤ))) (P a))
      rw [hsem_s, ih]
  have hs_iff : ∀ a b : E, dist a b < η_f →
      (b ∈ localStableSet ftilde ε a ↔ P b ∈ localStableSet f ε (P a)) := fun a b hab ↦ by
    constructor
    · intro h k
      rw [← hsem_zpow, ← hsem_zpow]
      exact (hP_lip _ _).trans (h k)
    · intro h k
      have hdist_eq : dist ((ftilde ^ (k : ℤ)) a) ((ftilde ^ (k : ℤ)) b) =
          dist ((f ^ (k : ℤ)) (P a)) ((f ^ (k : ℤ)) (P b)) := by
        induction k with
        | zero =>
          simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply]
          exact hP_loc_iso a b (hab.trans (hηf_lt.trans (half_lt_self hr₁)))
        | succ k ih =>
          have hstep_ft (w : E) :
              (ftilde ^ ((k + 1 : ℕ) : ℤ)) w = ftilde ((ftilde ^ (k : ℤ)) w) := by
            rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
          have hstep_f (x : M) : (f ^ ((k + 1 : ℕ) : ℤ)) x = f ((f ^ (k : ℤ)) x) := by
            rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
          rw [hstep_ft, hstep_ft, hstep_f, hstep_f]
          have hlt_k : dist ((ftilde ^ (k : ℤ)) a) ((ftilde ^ (k : ℤ)) b) < η_f :=
            (ih.trans_le (h k)).trans_lt hε_ηf
          have h1 := (hlift_eq _ _ hlt_k).1.1
          rwa [hsem_zpow, hsem_zpow] at h1
      rw [hdist_eq]; exact h k
  have hu_iff : ∀ a b : E, dist a b < η_f →
      (b ∈ localUnstableSet ftilde ε a ↔ P b ∈ localUnstableSet f ε (P a)) :=
    fun a b hab ↦ by
    constructor
    · intro h k
      rw [← hsem_zpow, ← hsem_zpow]
      exact (hP_lip _ _).trans (h k)
    · intro h k
      have hdist_eq : dist ((ftilde ^ (-(k : ℤ))) a) ((ftilde ^ (-(k : ℤ))) b) =
          dist ((f ^ (-(k : ℤ))) (P a)) ((f ^ (-(k : ℤ))) (P b)) := by
        induction k with
        | zero =>
          simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
          exact hP_loc_iso a b (hab.trans (hηf_lt.trans (half_lt_self hr₁)))
        | succ k ih =>
          have hstep_ft (w : E) :
              (ftilde ^ (-((k + 1 : ℕ) : ℤ))) w = ftilde.symm ((ftilde ^ (-(k : ℤ))) w) := by
            rw [Nat.cast_add, Nat.cast_one, neg_add, add_comm, zpow_add, zpow_neg_one,
              Homeomorph.mul_apply]; rfl
          have hstep_f (x : M) :
              (f ^ (-((k + 1 : ℕ) : ℤ))) x = f.symm ((f ^ (-(k : ℤ))) x) := by
            rw [Nat.cast_add, Nat.cast_one, neg_add, add_comm, zpow_add, zpow_neg_one,
              Homeomorph.mul_apply]; rfl
          rw [hstep_ft, hstep_ft, hstep_f, hstep_f]
          have hlt_k : dist ((ftilde ^ (-(k : ℤ))) a) ((ftilde ^ (-(k : ℤ))) b) < η_f :=
            (ih.trans_le (h k)).trans_lt hε_ηf
          have h1 := (hlift_eq _ _ hlt_k).2.1
          rwa [hsem_zpow, hsem_zpow] at h1
      rw [hdist_eq]; exact h k
  -- Exponential contraction on `localStableSet ftilde ε` and `localUnstableSet ftilde ε`.
  have hcon_ft_s : ∀ a b : E, b ∈ localStableSet ftilde ε a →
      ∀ k : ℕ,
        dist ((ftilde ^ (k : ℤ)) a) ((ftilde ^ (k : ℤ)) b) ≤ lam ^ k * dist a b := by
    intro a b hab k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep_ft (w : E) :
          (ftilde ^ ((k + 1 : ℕ) : ℤ)) w = ftilde ((ftilde ^ (k : ℤ)) w) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
      rw [hstep_ft, hstep_ft]
      have hlt_k : dist ((ftilde ^ (k : ℤ)) a) ((ftilde ^ (k : ℤ)) b) < η_f :=
        (hab k).trans_lt hε_ηf
      have hmem_k :
          (ftilde ^ (k : ℤ)) b ∈ localStableSet ftilde ε ((ftilde ^ (k : ℤ)) a) := by
        intro j
        have hadd (w : E) : (ftilde ^ (j : ℤ)) ((ftilde ^ (k : ℤ)) w) =
            (ftilde ^ ((k + j : ℕ) : ℤ)) w := by
          rw [← Homeomorph.mul_apply, ← zpow_add, Nat.cast_add, add_comm]
        rw [hadd, hadd]; exact hab (k + j)
      have hP_mem_k :
          P ((ftilde ^ (k : ℤ)) b) ∈ localStableSet f ε_hyp (P ((ftilde ^ (k : ℤ)) a)) :=
        localStableSet_mono hε_hyp_le _ ((hs_iff _ _ hlt_k).mp hmem_k)
      have hstep_le : dist (ftilde ((ftilde ^ (k : ℤ)) a)) (ftilde ((ftilde ^ (k : ℤ)) b)) ≤
          lam * dist ((ftilde ^ (k : ℤ)) a) ((ftilde ^ (k : ℤ)) b) := by
        rw [(hlift_eq _ _ hlt_k).1.1]
        have h1 := hcon_s _ _ hP_mem_k
        have h2 := hP_loc_iso _ _ (hlt_k.trans (hηf_lt.trans (half_lt_self hr₁)))
        rwa [← h2] at h1
      calc dist (ftilde ((ftilde ^ (k : ℤ)) a)) (ftilde ((ftilde ^ (k : ℤ)) b))
          ≤ lam * dist ((ftilde ^ (k : ℤ)) a) ((ftilde ^ (k : ℤ)) b) := hstep_le
        _ ≤ lam * (lam ^ k * dist a b) := mul_le_mul_of_nonneg_left ih hlam.1.le
        _ = lam ^ (k + 1) * dist a b := by rw [pow_succ']; ring
  have hcon_ft_u : ∀ a b : E, b ∈ localUnstableSet ftilde ε a →
      ∀ k : ℕ,
        dist ((ftilde ^ (-(k : ℤ))) a) ((ftilde ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b := by
    intro a b hab k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep_ft (w : E) :
          (ftilde ^ (-((k + 1 : ℕ) : ℤ))) w = ftilde.symm ((ftilde ^ (-(k : ℤ))) w) := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, add_comm, zpow_add, zpow_neg_one,
          Homeomorph.mul_apply]; rfl
      rw [hstep_ft, hstep_ft]
      have hlt_k : dist ((ftilde ^ (-(k : ℤ))) a) ((ftilde ^ (-(k : ℤ))) b) < η_f :=
        (hab k).trans_lt hε_ηf
      have hmem_k :
          (ftilde ^ (-(k : ℤ))) b ∈ localUnstableSet ftilde ε ((ftilde ^ (-(k : ℤ))) a) := by
        intro j
        have hadd (w : E) : (ftilde ^ (-(j : ℤ))) ((ftilde ^ (-(k : ℤ))) w) =
            (ftilde ^ (-((k + j : ℕ) : ℤ))) w := by
          rw [← Homeomorph.mul_apply, ← zpow_add, Nat.cast_add, neg_add, add_comm]
        rw [hadd, hadd]; exact hab (k + j)
      have hP_mem_k : P ((ftilde ^ (-(k : ℤ))) b) ∈
          localUnstableSet f ε_hyp (P ((ftilde ^ (-(k : ℤ))) a)) :=
        localUnstableSet_mono hε_hyp_le _ ((hu_iff _ _ hlt_k).mp hmem_k)
      have hstep_le : dist (ftilde.symm ((ftilde ^ (-(k : ℤ))) a))
          (ftilde.symm ((ftilde ^ (-(k : ℤ))) b)) ≤
          lam * dist ((ftilde ^ (-(k : ℤ))) a) ((ftilde ^ (-(k : ℤ))) b) := by
        rw [(hlift_eq _ _ hlt_k).2.1]
        have h1 := hcon_u _ _ hP_mem_k
        have h2 := hP_loc_iso _ _ (hlt_k.trans (hηf_lt.trans (half_lt_self hr₁)))
        rwa [← h2] at h1
      calc dist (ftilde.symm ((ftilde ^ (-(k : ℤ))) a)) (ftilde.symm ((ftilde ^ (-(k : ℤ))) b))
          ≤ lam * dist ((ftilde ^ (-(k : ℤ))) a) ((ftilde ^ (-(k : ℤ))) b) := hstep_le
        _ ≤ lam * (lam ^ k * dist a b) := mul_le_mul_of_nonneg_left ih hlam.1.le
        _ = lam ^ (k + 1) * dist a b := by rw [pow_succ']; ring
  -- Obtain small-diameter uniform charts on `M` with range inside `B(x, ε / 4)` and lift them.
  obtain ⟨r₀, hr₀_pos, hchartsM⟩ :=
    exists_shrunk_uniform_charts hf_exp hf_lp hε_pos h2ε_c (by positivity : 0 < ε / 4)
  refine ⟨lam, hlam, ε, hε_pos, min r₀ (ε / 4), lt_min hr₀_pos (by positivity),
    fun a ↦ ?_, hcon_ft_s, hcon_ft_u⟩
  obtain ⟨hM, hhM, hhM0, hballM, hsubM⟩ := hchartsM (P a)
  have hsubM_half : ∀ p, hM p ∈ Metric.ball (P a) (r₁ / 2) := fun p ↦
    Metric.ball_subset_ball (by linarith) (hsubM ⟨p, rfl⟩)
  let σ := fun y : Metric.ball (P a) (r₁ / 2) ↦
    localLiftAt hP_lift a ⟨y.1, Metric.ball_subset_ball (half_le_self hr₁.le) y.2⟩
  have hσ_open := localLiftAt_isOpenEmbedding_half hr₁ hP_lip hP_lift hP_loc_iso a
  let hM_sub :
      EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → Metric.ball (P a) (r₁ / 2) :=
    fun p ↦ ⟨hM p, hsubM_half p⟩
  have hhM_sub_open : Topology.IsOpenEmbedding hM_sub := by
    have hcomp : Topology.IsOpenEmbedding (Subtype.val ∘ hM_sub) := hhM.1
    refine ⟨Topology.IsEmbedding.of_comp (hhM.1.continuous.subtype_mk hsubM_half)
        continuous_subtype_val hcomp.isEmbedding,
      isOpen_induced_iff.mpr ⟨Set.range hM, hhM.1.isOpen_range, ?_⟩⟩
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, Set.mem_range, hM_sub]
    constructor
    · rintro ⟨p, hp⟩; exact ⟨p, Subtype.ext hp⟩
    · rintro ⟨p, hp⟩; exact ⟨p, congrArg Subtype.val hp⟩
  let ht : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → E := σ ∘ hM_sub
  have hht_open : Topology.IsOpenEmbedding ht := hσ_open.comp hhM_sub_open
  have hht_P : ∀ p, P (ht p) = hM p := fun p ↦ (localLiftAt_spec hP_lift a _).2
  have hht_0 : ht (0, 0) = a := by
    dsimp only [ht, σ, hM_sub, Function.comp_apply]
    have : (⟨hM (0, 0), Metric.ball_subset_ball (half_le_self hr₁.le) (hsubM_half (0, 0))⟩ :
        Metric.ball (P a) r₁) = ⟨P a, Metric.mem_ball_self hr₁⟩ := Subtype.ext hhM0
    rw [this]; exact localLiftAt_self hr₁ hP_lift a
  have hht_sub : Set.range ht ⊆ Metric.ball a (ε / 4) := by
    rintro z ⟨p, rfl⟩
    have hs := localLiftAt_spec hP_lift a
      ⟨hM p, Metric.ball_subset_ball (half_le_self hr₁.le) (hsubM_half p)⟩
    rw [Metric.mem_ball, dist_comm]
    dsimp only [ht, σ, hM_sub, Function.comp_apply]
    rw [hP_loc_iso _ _ hs.1, hs.2, dist_comm]
    exact hsubM ⟨p, rfl⟩
  have hht_ball : Metric.ball a (min r₀ (ε / 4)) ⊆ Set.range ht := by
    intro z hz
    have hz_r₁ : dist a z < r₁ := by
      rw [Metric.mem_ball, dist_comm] at hz; linarith [min_le_right r₀ (ε / 4)]
    have hPz : P z ∈ Metric.ball (P a) r₀ := by
      rw [Metric.mem_ball] at hz ⊢
      exact (hP_lip z a).trans_lt (hz.trans_le (min_le_left _ _))
    obtain ⟨p, hp⟩ := hballM hPz
    refine ⟨p, ?_⟩
    have hz_eq := localLiftAt_unique hP_lift a
      ⟨hM p, Metric.ball_subset_ball (half_le_self hr₁.le) (hsubM_half p)⟩ hz_r₁ hp.symm
    exact hz_eq.symm
  have hht_diam : ∀ p q, dist (ht p) (ht q) < η_f := fun p q ↦ by
    have hp : dist (ht p) a < ε / 4 := Metric.mem_ball.mp (hht_sub ⟨p, rfl⟩)
    have hq : dist (ht q) a < ε / 4 := Metric.mem_ball.mp (hht_sub ⟨q, rfl⟩)
    linarith [dist_triangle_right (ht p) (ht q) a]
  refine ⟨ht, ⟨hht_open, fun x₁ x₂ ↦ ⟨?_, ?_⟩⟩, hht_0, hht_ball, hht_sub⟩
  · ext z
    constructor
    · rintro ⟨⟨a', b'⟩, ⟨-, hb'⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at hb'
      refine ⟨(hs_iff _ _ (hht_diam (x₁, x₂) (a', b'))).mpr ?_, ⟨(a', b'), rfl⟩⟩
      rw [hht_P, hht_P]
      have hmem : hM (a', b') ∈ hM '' (Set.univ ×ˢ {x₂}) :=
        ⟨(a', b'), ⟨Set.mem_univ _, hb'⟩, rfl⟩
      rw [(hhM.2 x₁ x₂).1] at hmem; exact hmem.1
    · rintro ⟨hzs, ⟨a', b'⟩, rfl⟩
      have hPmem : hM (a', b') ∈ localStableSet f ε (hM (x₁, x₂)) ∩ Set.range hM :=
        ⟨by rw [← hht_P, ← hht_P]; exact (hs_iff _ _ (hht_diam (x₁, x₂) (a', b'))).mp hzs,
          ⟨(a', b'), rfl⟩⟩
      rw [← (hhM.2 x₁ x₂).1] at hPmem
      obtain ⟨⟨a'', b''⟩, ⟨-, hb''⟩, hM_eq⟩ := hPmem
      have heq := hhM.1.injective hM_eq
      exact ⟨(a', b'),
        ⟨Set.mem_univ _, by rw [← (Prod.ext_iff.mp heq).2]; exact hb''⟩, rfl⟩
  · ext z
    constructor
    · rintro ⟨⟨a', b'⟩, ⟨ha', -⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at ha'
      refine ⟨(hu_iff _ _ (hht_diam (x₁, x₂) (a', b'))).mpr ?_, ⟨(a', b'), rfl⟩⟩
      rw [hht_P, hht_P]
      have hmem : hM (a', b') ∈ hM '' ({x₁} ×ˢ Set.univ) :=
        ⟨(a', b'), ⟨ha', Set.mem_univ _⟩, rfl⟩
      rw [(hhM.2 x₁ x₂).2] at hmem; exact hmem.1
    · rintro ⟨hzu, ⟨a', b'⟩, rfl⟩
      have hPmem : hM (a', b') ∈ localUnstableSet f ε (hM (x₁, x₂)) ∩ Set.range hM :=
        ⟨by rw [← hht_P, ← hht_P]; exact (hu_iff _ _ (hht_diam (x₁, x₂) (a', b'))).mp hzu,
          ⟨(a', b'), rfl⟩⟩
      rw [← (hhM.2 x₁ x₂).2] at hPmem
      obtain ⟨⟨a'', b''⟩, ⟨ha'', -⟩, hM_eq⟩ := hPmem
      have heq := hhM.1.injective hM_eq
      exact ⟨(a', b'),
        ⟨by rw [← (Prod.ext_iff.mp heq).1]; exact ha'', Set.mem_univ _⟩, rfl⟩

/-- Immediate consequence of `λ`-contraction: `localStableSet ⊆ stableSet`. -/
theorem localStableSet_subset_stableSet_of_exp {E : Type*} [MetricSpace E]
    {f : E ≃ₜ E} {lam ε : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hcon : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (a : E) : localStableSet f ε a ⊆ stableSet f a := fun b hb ↦ by
  rw [mem_stableSet_iff]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (hcon a b hb) ?_
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const
    (dist a b)

/-- Immediate consequence of `λ`-contraction: `localUnstableSet ⊆ unstableSet`. -/
theorem localUnstableSet_subset_unstableSet_of_exp {E : Type*} [MetricSpace E]
    {f : E ≃ₜ E} {lam ε : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hcon : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (a : E) : localUnstableSet f ε a ⊆ unstableSet f a := fun b hb ↦ by
  rw [mem_unstableSet_iff]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (hcon a b hb) ?_
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const
    (dist a b)

/-- Immediate consequence of two-sided `λ`-contraction: a point in both `localStableSet f ε a`
and `localUnstableSet f ε a` equals `a`. -/
theorem eq_of_mem_localStableSet_and_localUnstableSet_of_exp {E : Type*} [MetricSpace E]
    {f : E ≃ₜ E} {lam ε : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    {a b : E} (hs : b ∈ localStableSet f ε a) (hu : b ∈ localUnstableSet f ε a) : b = a := by
  have h1 : dist (f a) (f b) ≤ lam * dist a b := by
    simpa only [Nat.cast_one, zpow_one, pow_one] using hcon_s a b hs 1
  have hfb_u : f b ∈ localUnstableSet f ε (f a) := by
    intro k
    cases k with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
      have h0 : dist a b ≤ ε := by simpa using hs 0
      nlinarith [hlam.1, hlam.2, dist_nonneg (x := a) (y := b)]
    | succ k =>
      have hstep (w : E) : (f ^ (-((k + 1 : ℕ) : ℤ))) (f w) = (f ^ (-(k : ℤ))) w := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add, Homeomorph.mul_apply, zpow_neg_one]
        exact congrArg (f ^ (-(k : ℤ))) (f.symm_apply_apply w)
      rw [hstep, hstep]; exact hu k
  have h2 : dist a b ≤ lam * dist (f a) (f b) := by
    have := hcon_u (f a) (f b) hfb_u 1
    simp only [Nat.cast_one, zpow_neg_one, pow_one] at this
    change dist (f.symm (f a)) (f.symm (f b)) ≤ lam * dist (f a) (f b) at this
    rwa [f.symm_apply_apply, f.symm_apply_apply] at this
  have h3 : dist a b ≤ lam * (lam * dist a b) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 hlam.1.le)
  have hlam2 : lam * lam < 1 := by nlinarith [hlam.1, hlam.2]
  have hd0 : dist a b = 0 := by nlinarith [dist_nonneg (x := a) (y := b)]
  exact (dist_eq_zero.mp hd0).symm

end CoverPlaqueContractionAndCharts

end Dynamics
