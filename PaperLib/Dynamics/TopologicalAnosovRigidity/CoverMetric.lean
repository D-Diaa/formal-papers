module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicMetric
public import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.IndexConstancy
public import PaperLib.Dynamics.TopologicalAnosovRigidity.MonotoneCellUnion
public import TauCeti.AlgebraicTopology.UniversalCover.Covering
public import TauCeti.Geometry.Manifold.Topology

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed

/-!
# Hyperbolic Metric Compatibility and Locally Isometric Universal Cover Metric

This module builds the Stage 1 metric and covering-space infrastructure for the
Franks–Newhouse–Hiraide codimension-one global-product cover theorem:

1. **Metric compatibility**: On a compact space `M`, `HasUniformLocalProductSplit r u f` is
   invariant under changing to any topology-compatible metric. In particular, every compact
   homeomorphism with `HasUniformLocalProductSplit r u f` admits a compatible Reddy–Fathi
   hyperbolic metric (`IsHyperbolicMetric f`) that simultaneously satisfies
   `HasUniformLocalProductSplit r u f`.
2. **Locally isometric complete metric on the universal cover**: For a compact connected metric
   topological `n`-manifold `M` and basepoint `x₀ : M`, we equip `TauCeti.UniversalCover x₀`
   with a canonical complete chain metric `d̃` inducing the covering topology such that:
   - `P : M̃ → M` is `1`-Lipschitz and is a local isometry at a uniform scale `r₁ > 0`,
   - every deck transformation `g : deck P` is an isometry of `(M̃, d̃)`, and
   - every nontrivial deck transformation moves every point by at least `r₁`.
-/

@[expose] public section

namespace Dynamics

open Metric Set Topology

/-! ### 1. Metric compatibility for `HasUniformLocalProductSplit` -/

section MetricCompatibility

/-- On a compact space, `HasUniformLocalProductSplit r u f` is invariant under replacing the metric
by any topology-compatible metric. -/
theorem hasUniformLocalProductSplit_of_compatible_metric {M : Type*} [tM : TopologicalSpace M]
    [CompactSpace M] (m₁ m₂ : MetricSpace M)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = tM)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = tM)
    {r u : ℕ} {f : M ≃ₜ M}
    (hf : @HasUniformLocalProductSplit M
      (m₁.replaceTopology hm₁.symm).toPseudoMetricSpace r u f) :
    @HasUniformLocalProductSplit M
      (m₂.replaceTopology hm₂.symm).toPseudoMetricSpace r u f :=
  (@hasUniformLocalProductSplit_iff_of_homeomorph_compactSpace M M
    (m₁.replaceTopology hm₁.symm) ‹CompactSpace M›
    (m₂.replaceTopology hm₂.symm) ‹CompactSpace M›
    r u (Homeomorph.refl M) f f (fun _ ↦ rfl)).mp hf

/-- On a compact metric space, any homeomorphism with `HasUniformLocalProductSplit r u f` admits a
topology-compatible metric that is simultaneously a Reddy–Fathi hyperbolic metric and satisfies
`HasUniformLocalProductSplit r u f`. -/
theorem exists_hyperbolicMetric_of_hasUniformLocalProductSplit {M : Type*} [m₀ : MetricSpace M]
    [hcM : CompactSpace M] {r u : ℕ} {f : M ≃ₜ M} (hf : HasUniformLocalProductSplit r u f) :
    ∃ (m : MetricSpace M) (hm : m.toUniformSpace.toTopologicalSpace =
        m₀.toUniformSpace.toTopologicalSpace),
      @IsHyperbolicMetric M
        (@MetricSpace.replaceTopology M m₀.toUniformSpace.toTopologicalSpace m hm.symm) f ∧
      @HasUniformLocalProductSplit M
        (@MetricSpace.replaceTopology M m₀.toUniformSpace.toTopologicalSpace m
          hm.symm).toPseudoMetricSpace r u f := by
  obtain ⟨m, hm, hhyp⟩ := hf.isTopologicalAnosov.admitsHyperbolicMetric
  refine ⟨m, hm, hhyp, ?_⟩
  exact @hasUniformLocalProductSplit_of_compatible_metric M m₀.toUniformSpace.toTopologicalSpace
    hcM m₀ m rfl hm r u f hf

end MetricCompatibility

/-! ### 2. Locally isometric complete metric on `TauCeti.UniversalCover x₀` -/

section UniversalCoverMetric

/-- A metric topological `n`-manifold is semilocally simply connected. -/
theorem semilocallySimplyConnectedSpace_of_chartedSpace {n : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    TauCeti.SemilocallySimplyConnectedSpace M :=
  (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).semilocallySimplyConnectedSpace M

/-- Auxiliary step relation on a covering space `P : E → M`: `u` and `v` are joined by a path
whose projection stays inside some open ball `B(c, r)` of radius `r`. -/
private def CoverNearStep {E M : Type*} [TopologicalSpace E] [MetricSpace M]
    (P : E → M) (r : ℝ) (u v : E) : Prop :=
  ∃ (c : M) (γ : Path u v), ∀ t : unitInterval, dist (P (γ t)) c < r

/-- Valid `CoverNearStep`-chain from `u` to `v` via intermediate vertices `l`. -/
private def IsCoverChain {E M : Type*} [TopologicalSpace E] [MetricSpace M]
    (P : E → M) (r : ℝ) : E → List E → E → Prop
  | u, [], v => u = v
  | u, w :: rest, v => CoverNearStep P r u w ∧ IsCoverChain P r w rest v

/-- Total projected step length of a chain starting at `u`. -/
private def coverChainLen {E M : Type*} [MetricSpace M] (P : E → M) : E → List E → ℝ
  | _, [] => 0
  | u, w :: rest => dist (P u) (P w) + coverChainLen P w rest

private lemma coverNearStep_refl {E M : Type*} [TopologicalSpace E] [MetricSpace M]
    (P : E → M) {r : ℝ} (hr : 0 < r) (u : E) : CoverNearStep P r u u :=
  ⟨P u, Path.refl u, fun _ ↦ by simpa using hr⟩

private lemma coverNearStep_symm {E M : Type*} [TopologicalSpace E] [MetricSpace M]
    {P : E → M} {r : ℝ} {u v : E} (h : CoverNearStep P r u v) : CoverNearStep P r v u := by
  obtain ⟨c, γ, hγ⟩ := h
  exact ⟨c, γ.symm, fun t ↦ hγ (unitInterval.symm t)⟩

private lemma coverChainLen_nonneg {E M : Type*} [MetricSpace M] (P : E → M)
    (u : E) (l : List E) : 0 ≤ coverChainLen P u l := by
  induction l generalizing u with
  | nil => exact le_rfl
  | cons w rest ih => exact add_nonneg dist_nonneg (ih w)

private lemma isCoverChain_append {E M : Type*} [TopologicalSpace E] [MetricSpace M]
    {P : E → M} {r : ℝ} {u v w : E} {l₁ l₂ : List E}
    (h₁ : IsCoverChain P r u l₁ v) (h₂ : IsCoverChain P r v l₂ w) :
    IsCoverChain P r u (l₁ ++ l₂) w := by
  induction l₁ generalizing u with
  | nil => cases h₁; exact h₂
  | cons z rest ih => exact ⟨h₁.1, ih h₁.2⟩

private lemma coverChainLen_append {E M : Type*} [MetricSpace M]
    {P : E → M} {r : ℝ} [TopologicalSpace E] {u v : E} {l₁ l₂ : List E}
    (h₁ : IsCoverChain P r u l₁ v) :
    coverChainLen P u (l₁ ++ l₂) = coverChainLen P u l₁ + coverChainLen P v l₂ := by
  induction l₁ generalizing u with
  | nil => cases h₁; simp [coverChainLen]
  | cons z rest ih =>
    simp only [List.cons_append, coverChainLen, ih h₁.2]
    ring

private lemma isCoverChain_reverse_aux {E M : Type*} [TopologicalSpace E] [MetricSpace M]
    {P : E → M} {r : ℝ} {u v : E} {l : List E} (h : IsCoverChain P r u l v) :
    ∃ l' : List E, IsCoverChain P r v l' u ∧ coverChainLen P v l' = coverChainLen P u l := by
  induction l generalizing u with
  | nil =>
    cases h
    exact ⟨[], rfl, rfl⟩
  | cons w rest ih =>
    obtain ⟨l', hl', hlen'⟩ := ih h.2
    refine ⟨l' ++ [u], isCoverChain_append hl' ⟨coverNearStep_symm h.1, rfl⟩, ?_⟩
    rw [coverChainLen_append hl', hlen']
    simp only [coverChainLen, add_zero, dist_comm (P u) (P w)]
    ring

private lemma dist_le_coverChainLen {E M : Type*} [TopologicalSpace E] [MetricSpace M]
    {P : E → M} {r : ℝ} {u v : E} {l : List E} (h : IsCoverChain P r u l v) :
    dist (P u) (P v) ≤ coverChainLen P u l := by
  induction l generalizing u with
  | nil => cases h; simp [coverChainLen]
  | cons w rest ih =>
    simp only [coverChainLen]
    linarith [dist_triangle (P u) (P w) (P v), ih h.2]

/-- **Existence of a canonical locally isometric complete metric on a covering space of a compact
locally path-connected metric space**:
Given a covering map `P : E → M` from a path-connected space `E` onto a compact locally
path-connected metric space `M`, there exist a topology-compatible complete metric `mE` on `E` and a
uniform local-isometry scale `r₁ > 0` such that:
1. `P` is `1`-Lipschitz (`dist (P u) (P v) ≤ dist u v`),
2. every ball `Metric.ball u r₁` maps bijectively and isometrically onto `Metric.ball (P u) r₁`
   under `P`,
3. every deck transformation `g : deck P` is an isometry of `(E, mE)`, and
4. every nontrivial deck transformation moves every point by at least `r₁`. -/
theorem exists_locallyIsometric_coverMetric {E M : Type*} [tE : TopologicalSpace E]
    [PathConnectedSpace E] [MetricSpace M] [CompactSpace M] [LocallyPathConnectedSpace M]
    {P : E → M} (hP : IsCoveringMap P) :
    ∃ (mE : MetricSpace E) (hmE : mE.toUniformSpace.toTopologicalSpace = tE) (r₁ : ℝ),
      0 < r₁ ∧
      @CompleteSpace E (mE.replaceTopology hmE.symm).toUniformSpace ∧
      (∀ u v : E, dist (P u) (P v) ≤
        @dist E (mE.replaceTopology hmE.symm).toPseudoMetricSpace.toDist u v) ∧
      (∀ u : E, ∀ y : M, dist (P u) y < r₁ →
        ∃! v : E, @dist E (mE.replaceTopology hmE.symm).toPseudoMetricSpace.toDist u v < r₁ ∧
          P v = y) ∧
      (∀ u v : E, @dist E (mE.replaceTopology hmE.symm).toPseudoMetricSpace.toDist u v < r₁ →
        @dist E (mE.replaceTopology hmE.symm).toPseudoMetricSpace.toDist u v = dist (P u) (P v)) ∧
      (∀ (g : deck P), @Isometry E E (mE.replaceTopology hmE.symm).toPseudoEMetricSpace
        (mE.replaceTopology hmE.symm).toPseudoEMetricSpace (fun x ↦ g • x)) ∧
      (∀ (g : deck P), g ≠ 1 → ∀ u : E,
        r₁ ≤ @dist E (mE.replaceTopology hmE.symm).toPseudoMetricSpace.toDist u (g • u)) := by
  -- Step 1: Cover `M` by evenly covered open sets `U x` and extract Lebesgue number `4 * r_cov`.
  have hev : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ IsOpen (P ⁻¹' U) ∧
      ∃ H : P ⁻¹' U ≃ₜ U × (P ⁻¹' {x}), ∀ e, (H e).1.1 = P e := fun x ↦ by
    obtain ⟨_, U, hxU, hU, hPU, H, hH⟩ := hP x
    exact ⟨U, hU, hxU, hPU, H, hH⟩
  choose U hU_open hU_mem hPU_open hH_ex using hev
  choose H hH_proj using hH_ex
  have hdisc : ∀ x : M, DiscreteTopology (P ⁻¹' {x}) := fun x ↦ (hP x).discreteTopology_fiber
  obtain ⟨R_cov, hR_cov_pos, hR_cov⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hU_mem x⟩)
  let r_cov : ℝ := R_cov / 4
  have hr_cov_pos : 0 < r_cov := by positivity
  -- Every ball `B(x, 3 * r_cov)` is contained in some evenly covered `U (idx x)`.
  have hU_ball : ∀ x : M, ∃ y : M, Metric.ball x (3 * r_cov) ⊆ U y := fun x ↦ by
    obtain ⟨y, hy⟩ := hR_cov x (Set.mem_univ x)
    exact ⟨y, (Metric.ball_subset_ball (by dsimp only [r_cov]; linarith)).trans hy⟩
  choose idx hidx_sub using hU_ball
  -- Step 2: By local path-connectedness + compactness, pick `r₁ ∈ (0, r_cov / 2)` so any two
  -- points at distance `< r₁` are joined by a path inside `B(x, r_cov / 2)`.
  have hpc_open : ∀ x : M, IsOpen (pathComponentIn (Metric.ball x (r_cov / 2)) x) := fun x ↦
    Metric.isOpen_ball.pathComponentIn x
  have hpc_mem : ∀ x : M, x ∈ pathComponentIn (Metric.ball x (r_cov / 2)) x := fun x ↦
    mem_pathComponentIn_self (Metric.mem_ball_self (half_pos hr_cov_pos))
  obtain ⟨R_pc, hR_pc_pos, hR_pc⟩ := lebesgue_number_lemma_of_metric isCompact_univ hpc_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hpc_mem x⟩)
  let r₁ : ℝ := min (r_cov / 2) (R_pc / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr_cov_pos) (half_pos hR_pc_pos)
  have hr₁_lt_rcov : r₁ < r_cov := (min_le_left _ _).trans_lt (half_lt_self hr_cov_pos)
  have hjoin_small : ∀ x y : M, dist x y < r₁ →
      ∃ α : Path x y, ∀ t : unitInterval, dist (α t) x < r_cov := by
    intro x y hxy
    obtain ⟨z, hz⟩ := hR_pc x (Set.mem_univ x)
    have hx_pc : x ∈ pathComponentIn (Metric.ball z (r_cov / 2)) z :=
      hz (Metric.mem_ball_self hR_pc_pos)
    have hy_pc : y ∈ pathComponentIn (Metric.ball z (r_cov / 2)) z :=
      hz (Metric.mem_ball.mpr ((dist_comm y x ▸ hxy).trans_le
        ((min_le_right _ _).trans (by linarith))))
    have hpc_z : IsPathConnected (pathComponentIn (Metric.ball z (r_cov / 2)) z) :=
      isPathConnected_pathComponentIn (Metric.mem_ball_self (half_pos hr_cov_pos))
    obtain ⟨α, hα⟩ := hpc_z.joinedIn x hx_pc y hy_pc
    refine ⟨α, fun t ↦ ?_⟩
    have h1 : dist (α t) z < r_cov / 2 := Metric.mem_ball.mp (pathComponentIn_subset (hα t))
    have h2 : dist x z < r_cov / 2 := Metric.mem_ball.mp (pathComponentIn_subset hx_pc)
    calc dist (α t) x ≤ dist (α t) z + dist z x := dist_triangle _ _ _
      _ < r_cov / 2 + r_cov / 2 := by rw [dist_comm z x]; linarith
      _ = r_cov := add_halves r_cov
  -- Step 3: Sheet fiber invariance for any `CoverNearStep P r_cov` inside `B(x, 3 * r_cov)`.
  have hsheet_step : ∀ {x : M} {u v : E}
      (hu : dist (P u) x < r_cov) (hv : dist (P v) x < r_cov)
      (hstep : CoverNearStep P r_cov u v),
      (H (idx x) ⟨u, hidx_sub x (Metric.mem_ball.mpr (by linarith))⟩).2 =
        (H (idx x) ⟨v, hidx_sub x (Metric.mem_ball.mpr (by linarith))⟩).2 := by
    intro x u v hu _ ⟨c, γ, hγ⟩
    have hcu : dist (P u) c < r_cov := by simpa only [γ.source] using hγ 0
    have hγU : ∀ t : unitInterval, P (γ t) ∈ U (idx x) := fun t ↦ by
      refine hidx_sub x (Metric.mem_ball.mpr ?_)
      calc dist (P (γ t)) x
          ≤ dist (P (γ t)) c + dist c (P u) + dist (P u) x := dist_triangle4 _ _ _ _
        _ < r_cov + r_cov + r_cov := by rw [dist_comm c (P u)]; linarith [hγ t]
        _ = 3 * r_cov := by ring
    let f_fib : unitInterval → (P ⁻¹' {idx x}) :=
      fun t ↦ (H (idx x) ⟨γ t, hγU t⟩).2
    have hf_cont : Continuous f_fib :=
      continuous_snd.comp ((H (idx x)).continuous.comp
        (Continuous.subtype_mk γ.continuous hγU))
    have hloc : IsLocallyConstant f_fib :=
      (@IsLocallyConstant.iff_continuous _ _ _ _ (hdisc (idx x)) f_fib).mpr hf_cont
    have hconst : f_fib 0 = f_fib 1 := hloc.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 0) (Set.mem_univ 1)
    simpa only [f_fib, γ.source, γ.target] using hconst
  -- Step 4: Every two points in `E` are joined by a `CoverNearStep P r_cov`-chain.
  have hex_chain : ∀ u v : E, ∃ l : List E, IsCoverChain P r_cov u l v := by
    intro u v
    let γ : Path u v := PathConnectedSpace.somePath u v
    have huc := isCompact_univ.uniformContinuousOn_of_continuous
      (hP.continuous.comp γ.continuous).continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc r_cov hr_cov_pos
    obtain ⟨N, hN_pos, hN_lt⟩ : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / N < δ := by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
      exact ⟨m + 1, Nat.succ_pos m, by simpa using hm⟩
    let tPt (k : ℕ) (hk : k ≤ N) : unitInterval :=
      ⟨(k : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)⟩
    have hstep_k : ∀ (k : ℕ) (hk : k < N),
        CoverNearStep P r_cov (γ (tPt k hk.le)) (γ (tPt (k + 1) hk)) := by
      intro k hk
      let seg : Path (γ (tPt k hk.le)) (γ (tPt (k + 1) hk)) :=
        { toFun := fun s ↦ γ ⟨((k : ℝ) + (s : ℝ)) / N,
            div_nonneg (add_nonneg (Nat.cast_nonneg _) s.2.1) (Nat.cast_nonneg _),
            div_le_one_of_le₀ (by
              have hkR : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
              linarith [s.2.2]) (Nat.cast_nonneg _)⟩
          continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
            ((continuous_const.add continuous_subtype_val).div_const _) _)
          source' := by congr 1; ext; simp [tPt]
          target' := by congr 1; ext; simp [tPt] }
      refine ⟨P (γ (tPt k hk.le)), seg, fun s ↦ ?_⟩
      apply hδ _ (Set.mem_univ _) (tPt k hk.le) (Set.mem_univ _)
      rw [Subtype.dist_eq, Real.dist_eq]
      have hsub : ((k : ℝ) + (s : ℝ)) / N - (k : ℝ) / N = (s : ℝ) / N := by ring
      change |((k : ℝ) + (s : ℝ)) / N - (k : ℝ) / N| < δ
      rw [hsub, abs_of_nonneg (div_nonneg s.2.1 (Nat.cast_nonneg _))]
      exact (div_le_div_of_nonneg_right s.2.2 (Nat.cast_nonneg _)).trans_lt hN_lt
    -- Build chain inductively from `tPt 0` to `tPt m` for `m ≤ N`.
    have hbuild : ∀ (m : ℕ) (hm : m ≤ N), ∃ l : List E,
        IsCoverChain P r_cov (γ (tPt 0 (Nat.zero_le N))) l (γ (tPt m hm)) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨[], rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨l, hl⟩ := ih (Nat.le_of_succ_le hk)
        exact ⟨l ++ [γ (tPt (k + 1) hk)], isCoverChain_append hl ⟨hstep_k k hk, rfl⟩⟩
    obtain ⟨l, hl⟩ := hbuild N le_rfl
    have h0 : tPt 0 (Nat.zero_le N) = 0 := Subtype.ext (by simp [tPt])
    have h1 : tPt N le_rfl = 1 := Subtype.ext (by
      simp only [tPt, Set.Icc.coe_one]
      exact div_self (Nat.cast_ne_zero.mpr hN_pos.ne'))
    rw [h0, h1, γ.source, γ.target] at hl
    exact ⟨l, hl⟩
  -- Step 5: Define the chain distance `d̃ u v`.
  let lenSet (u v : E) : Set ℝ :=
    {L : ℝ | ∃ l : List E, IsCoverChain P r_cov u l v ∧ L = coverChainLen P u l}
  have hlenSet_ne : ∀ u v : E, (lenSet u v).Nonempty := fun u v ↦ by
    obtain ⟨l, hl⟩ := hex_chain u v
    exact ⟨coverChainLen P u l, l, hl, rfl⟩
  have hlenSet_bdd : ∀ u v : E, BddBelow (lenSet u v) := fun u v ↦
    ⟨0, by rintro L ⟨l, _, rfl⟩; exact coverChainLen_nonneg P u l⟩
  let d : E → E → ℝ := fun u v ↦ sInf (lenSet u v)
  have hd_nonneg : ∀ u v : E, 0 ≤ d u v := fun u v ↦
    le_csInf (hlenSet_ne u v) (by rintro L ⟨l, _, rfl⟩; exact coverChainLen_nonneg P u l)
  have hd_le_len : ∀ {u v : E} {l : List E}, IsCoverChain P r_cov u l v →
      d u v ≤ coverChainLen P u l := fun hl ↦
    csInf_le (hlenSet_bdd _ _) ⟨_, hl, rfl⟩
  have hd_self : ∀ u : E, d u u = 0 := fun u ↦
    le_antisymm (hd_le_len (l := []) rfl) (hd_nonneg u u)
  have hd_comm : ∀ u v : E, d u v = d v u := by
    have hle : ∀ u v : E, d u v ≤ d v u := fun u v ↦
      le_csInf (hlenSet_ne v u) <| by
        rintro L ⟨l, hl, rfl⟩
        obtain ⟨l', hl', hlen'⟩ := isCoverChain_reverse_aux hl
        rw [← hlen']
        exact hd_le_len hl'
    exact fun u v ↦ le_antisymm (hle u v) (hle v u)
  have hd_tri : ∀ u v w : E, d u w ≤ d u v + d v w := by
    intro u v w
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨L₁, ⟨l₁, hl₁, rfl⟩, hL₁⟩ :=
      exists_lt_of_csInf_lt (hlenSet_ne u v) (lt_add_of_pos_right (d u v) (half_pos hε))
    obtain ⟨L₂, ⟨l₂, hl₂, rfl⟩, hL₂⟩ :=
      exists_lt_of_csInf_lt (hlenSet_ne v w) (lt_add_of_pos_right (d v w) (half_pos hε))
    have hcat := hd_le_len (isCoverChain_append hl₁ hl₂)
    rw [coverChainLen_append hl₁] at hcat
    linarith
  have hd_proj_le : ∀ u v : E, dist (P u) (P v) ≤ d u v := fun u v ↦
    le_csInf (hlenSet_ne u v) <| by
      rintro L ⟨l, hl, rfl⟩; exact dist_le_coverChainLen hl
  -- Step 6: Key sheet-escape lemma: any chain from `u` to `v` of length `< r_cov` stays inside
  -- `B(P u, r_cov)` and hence keeps the exact same fiber coordinate in `H (idx (P u))`.
  have hchain_same_sheet : ∀ {u v : E} {l : List E} (hl : IsCoverChain P r_cov u l v),
      coverChainLen P u l < r_cov →
      ∃ (hvU : P v ∈ U (idx (P u))),
        (H (idx (P u)) ⟨u, hidx_sub (P u) (Metric.mem_ball_self (by positivity))⟩).2 =
          (H (idx (P u)) ⟨v, hvU⟩).2 := by
    intro u v l hl hlen
    have haux : ∀ (a : E) (rest : List E) (b : E),
        IsCoverChain P r_cov a rest b →
        dist (P a) (P u) + coverChainLen P a rest < r_cov →
        ∀ (haU : P a ∈ U (idx (P u))),
          ∃ (hbU : P b ∈ U (idx (P u))),
            (H (idx (P u)) ⟨a, haU⟩).2 = (H (idx (P u)) ⟨b, hbU⟩).2 := by
      intro a rest
      induction rest generalizing a with
      | nil =>
        intro b h _ haU
        cases h
        exact ⟨haU, rfl⟩
      | cons w rest ih =>
        intro b h hsum haU
        have ha_lt : dist (P a) (P u) < r_cov :=
          lt_of_le_of_lt (le_add_of_nonneg_right (coverChainLen_nonneg P a (w :: rest))) hsum
        have hw_lt : dist (P w) (P u) < r_cov := by
          have htri : dist (P w) (P u) ≤ dist (P a) (P u) + dist (P a) (P w) := by
            linarith [dist_triangle (P w) (P a) (P u), dist_comm (P w) (P a)]
          have hlen_w : 0 ≤ coverChainLen P w rest := coverChainLen_nonneg P w rest
          simp only [coverChainLen] at hsum
          linarith
        have hwU : P w ∈ U (idx (P u)) := hidx_sub (P u) (Metric.mem_ball.mpr (by linarith))
        have hstep_eq : (H (idx (P u)) ⟨a, haU⟩).2 = (H (idx (P u)) ⟨w, hwU⟩).2 :=
          hsheet_step ha_lt hw_lt h.1
        have hsum' : dist (P w) (P u) + coverChainLen P w rest < r_cov := by
          have htri : dist (P w) (P u) ≤ dist (P a) (P u) + dist (P a) (P w) := by
            linarith [dist_triangle (P w) (P a) (P u), dist_comm (P w) (P a)]
          simp only [coverChainLen] at hsum
          linarith
        obtain ⟨hbU, hwb⟩ := ih w b h.2 hsum' hwU
        exact ⟨hbU, hstep_eq.trans hwb⟩
    exact haux u l v hl (by simpa only [dist_self, zero_add] using hlen)
      (hidx_sub (P u) (Metric.mem_ball_self (by positivity)))
  -- Corollary: `d u v < r_cov` implies `u, v` share their fiber coordinate in `H (idx (P u))`.
  have hd_lt_rcov_sheet : ∀ {u v : E}, d u v < r_cov →
      ∃ (hvU : P v ∈ U (idx (P u))),
        (H (idx (P u)) ⟨u, hidx_sub (P u) (Metric.mem_ball_self (by positivity))⟩).2 =
          (H (idx (P u)) ⟨v, hvU⟩).2 := by
    intro u v huv
    obtain ⟨L, ⟨l, hl, rfl⟩, hL⟩ := exists_lt_of_csInf_lt (hlenSet_ne u v) huv
    exact hchain_same_sheet hl hL
  -- Step 7: Separation (`d u v = 0 → u = v`).
  have hd_eq0 : ∀ u v : E, d u v = 0 → u = v := by
    intro u v h0
    have hproj : P u = P v :=
      dist_eq_zero.mp (le_antisymm ((hd_proj_le u v).trans_eq h0) dist_nonneg)
    obtain ⟨hvU, hfib⟩ := hd_lt_rcov_sheet (h0.symm ▸ hr_cov_pos)
    have huU : P u ∈ U (idx (P u)) := hidx_sub (P u) (Metric.mem_ball_self (by positivity))
    have hH_eq : H (idx (P u)) ⟨u, huU⟩ = H (idx (P u)) ⟨v, hvU⟩ :=
      Prod.ext (Subtype.ext ((hH_proj (idx (P u)) ⟨u, huU⟩).trans
        (hproj.trans (hH_proj (idx (P u)) ⟨v, hvU⟩).symm))) hfib
    exact congrArg Subtype.val ((H (idx (P u))).injective hH_eq)
  -- Step 8: Exact local isometry at scale `r₁`!
  -- Given `u` and `y ∈ B(P u, r₁)`, the sheet lift `v` of `y` satisfies `d u v = dist (P u) y`.
  have hlift_same_sheet : ∀ (u : E) (y : M) (hxy : dist (P u) y < r₁),
      let huU : P u ∈ U (idx (P u)) := hidx_sub (P u) (Metric.mem_ball_self (by positivity))
      let hyU : y ∈ U (idx (P u)) :=
        hidx_sub (P u) (Metric.mem_ball.mpr (by rw [dist_comm]; linarith [hxy, hr₁_lt_rcov]))
      let v : E := ((H (idx (P u))).symm (⟨y, hyU⟩, (H (idx (P u)) ⟨u, huU⟩).2)).1
      P v = y ∧ d u v = dist (P u) y := by
    intro u y hxy huU hyU v
    have hPv : P v = y := by
      have hproj := hH_proj (idx (P u))
        ((H (idx (P u))).symm (⟨y, hyU⟩, (H (idx (P u)) ⟨u, huU⟩).2))
      simpa only [Homeomorph.apply_symm_apply] using hproj.symm
    refine ⟨hPv, le_antisymm ?_ (hPv ▸ hd_proj_le u v)⟩
    -- Build a 1-step `CoverNearStep P r_cov` from `u` to `v` via `hjoin_small` in the sheet.
    obtain ⟨α, hα⟩ := hjoin_small (P u) y hxy
    have hαU : ∀ t : unitInterval, α t ∈ U (idx (P u)) := fun t ↦
      hidx_sub (P u) (Metric.mem_ball.mpr (by linarith [hα t]))
    let γ : Path u v :=
      { toFun := fun t ↦
          ((H (idx (P u))).symm (⟨α t, hαU t⟩, (H (idx (P u)) ⟨u, huU⟩).2)).1
        continuous_toFun := continuous_subtype_val.comp ((H (idx (P u))).symm.continuous.comp
          ((Continuous.subtype_mk α.continuous hαU).prodMk continuous_const))
        source' := by
          have h0 : (⟨α 0, hαU 0⟩ : U (idx (P u))) = (H (idx (P u)) ⟨u, huU⟩).1 :=
            Subtype.ext (α.source.trans (hH_proj (idx (P u)) ⟨u, huU⟩).symm)
          simp only [h0, Prod.mk.eta, Homeomorph.symm_apply_apply]
        target' := by
          have h1 : (⟨α 1, hαU 1⟩ : U (idx (P u))) = ⟨y, hyU⟩ := Subtype.ext α.target
          simp only [v, h1] }
    have hPγ : ∀ t : unitInterval, P (γ t) = α t := fun t ↦ by
      have hproj := hH_proj (idx (P u))
        ((H (idx (P u))).symm (⟨α t, hαU t⟩, (H (idx (P u)) ⟨u, huU⟩).2))
      change P ((H (idx (P u))).symm (⟨α t, hαU t⟩, (H (idx (P u)) ⟨u, huU⟩).2)).1 = α t
      simpa only [Homeomorph.apply_symm_apply] using hproj.symm
    have hstep : CoverNearStep P r_cov u v := ⟨P u, γ, fun t ↦ by rw [hPγ t]; exact hα t⟩
    have hlen := hd_le_len (l := [v]) ⟨hstep, rfl⟩
    simpa only [coverChainLen, add_zero, hPv] using hlen
  -- Any `v` with `d u v < r₁` equals that unique sheet lift, hence `d u v = dist (P u) (P v)`.
  have hd_eq_dist_of_lt : ∀ u v : E, d u v < r₁ → d u v = dist (P u) (P v) := by
    intro u v huv
    have hproj_lt : dist (P u) (P v) < r₁ := (hd_proj_le u v).trans_lt huv
    obtain ⟨hvU, hfib⟩ := hd_lt_rcov_sheet (huv.trans hr₁_lt_rcov)
    have huU : P u ∈ U (idx (P u)) := hidx_sub (P u) (Metric.mem_ball_self (by positivity))
    have hlift := hlift_same_sheet u (P v) hproj_lt
    -- `v` coincides with the sheet lift `v'` by projection + fiber coordinate uniqueness.
    let v' : E := ((H (idx (P u))).symm (⟨P v, hvU⟩, (H (idx (P u)) ⟨u, huU⟩).2)).1
    have hv_eq : v = v' := by
      have hH_eq : H (idx (P u)) ⟨v, hvU⟩ = (⟨P v, hvU⟩, (H (idx (P u)) ⟨u, huU⟩).2) :=
        Prod.ext (Subtype.ext (hH_proj (idx (P u)) ⟨v, hvU⟩)) hfib.symm
      have := congrArg (fun p ↦ ((H (idx (P u))).symm p).1) hH_eq
      simpa only [Homeomorph.symm_apply_apply] using this
    exact (congrArg (d u) hv_eq).trans hlift.2
  -- Step 9: Topology induced by `d` matches `tE`.
  have hopen_iff : ∀ s : Set E,
      IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
    intro s
    constructor
    · intro hs x hx
      have huU : P x ∈ U (idx (P x)) := hidx_sub (P x) (Metric.mem_ball_self (by positivity))
      let fib := (H (idx (P x)) ⟨x, huU⟩).2
      let σ : U (idx (P x)) → E := fun z ↦ ((H (idx (P x))).symm (z, fib)).1
      have hσ_cont : Continuous σ :=
        continuous_subtype_val.comp ((H (idx (P x))).symm.continuous.comp
          (continuous_id.prodMk continuous_const))
      have hσ_x : σ ⟨P x, huU⟩ = x := by
        have h1 : (⟨P x, huU⟩, fib) = H (idx (P x)) ⟨x, huU⟩ :=
          Prod.ext (Subtype.ext (hH_proj (idx (P x)) ⟨x, huU⟩).symm) rfl
        simp [σ, h1]
      have hpre_open : IsOpen (σ ⁻¹' s) := hs.preimage hσ_cont
      have hmem_pre : (⟨P x, huU⟩ : U (idx (P x))) ∈ σ ⁻¹' s := by
        change σ ⟨P x, huU⟩ ∈ s; rwa [hσ_x]
      rw [Metric.isOpen_iff] at hpre_open
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hpre_open ⟨P x, huU⟩ hmem_pre
      refine ⟨min δ r₁, lt_min hδ_pos hr₁_pos, fun y hy ↦ ?_⟩
      have hy_r₁ : d x y < r₁ := hy.trans_le (min_le_right _ _)
      have hy_δ : dist (P y) (P x) < δ := by
        rw [dist_comm]
        exact (hd_proj_le x y).trans_lt (hy.trans_le (min_le_left _ _))
      obtain ⟨hyU, hfib_y⟩ := hd_lt_rcov_sheet (hy_r₁.trans hr₁_lt_rcov)
      have hy_eq : σ ⟨P y, hyU⟩ = y := by
        have h1 : (⟨P y, hyU⟩, fib) = H (idx (P x)) ⟨y, hyU⟩ :=
          Prod.ext (Subtype.ext (hH_proj (idx (P x)) ⟨y, hyU⟩).symm) hfib_y
        simp [σ, h1]
      have hball_mem : (⟨P y, hyU⟩ : U (idx (P x))) ∈ Metric.ball ⟨P x, huU⟩ δ := hy_δ
      have hmem_s : σ ⟨P y, hyU⟩ ∈ s := hδ_sub hball_mem
      rwa [hy_eq] at hmem_s
    · intro h
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨ε, hε_pos, hε⟩ := h x hx
      have huU : P x ∈ U (idx (P x)) := hidx_sub (P x) (Metric.mem_ball_self (by positivity))
      let fib := (H (idx (P x)) ⟨x, huU⟩).2
      let r_loc : ℝ := min ε r₁
      have hr_loc_pos : 0 < r_loc := lt_min hε_pos hr₁_pos
      let V : Set E :=
        {y : E | ∃ hyU : P y ∈ U (idx (P x)),
          (H (idx (P x)) ⟨y, hyU⟩).2 = fib ∧ dist (P y) (P x) < r_loc}
      have hV_sub_s : V ⊆ s := by
        rintro y ⟨hyU, hfib_y, hdist⟩
        have hlift := hlift_same_sheet x (P y)
          (by rw [dist_comm]; exact hdist.trans_le (min_le_right _ _))
        let y' : E := ((H (idx (P x))).symm (⟨P y, hyU⟩, fib)).1
        have hy_eq : y = y' := by
          have h1 : H (idx (P x)) ⟨y, hyU⟩ = (⟨P y, hyU⟩, fib) :=
            Prod.ext (Subtype.ext (hH_proj (idx (P x)) ⟨y, hyU⟩)) hfib_y
          have := congrArg (fun p ↦ ((H (idx (P x))).symm p).1) h1
          simpa only [Homeomorph.symm_apply_apply] using this
        have hdx : d x y < ε := by
          rw [hy_eq, hlift.2, dist_comm]
          exact hdist.trans_le (min_le_left _ _)
        exact hε y hdx
      have hV_open : IsOpen V := by
        let W_prod : Set (U (idx (P x)) × (P ⁻¹' {idx (P x)})) :=
          {p : U (idx (P x)) | dist p.1 (P x) < r_loc} ×ˢ {fib}
        have hW_open : IsOpen W_prod := by
          refine IsOpen.prod ?_ (@isOpen_discrete _ _ (hdisc (idx (P x))) _)
          exact (Metric.isOpen_ball (x := P x) (ε := r_loc)).preimage continuous_subtype_val
        have hpre : IsOpen ((H (idx (P x))) ⁻¹' W_prod) :=
          hW_open.preimage (H (idx (P x))).continuous
        have hV_eq : V = Subtype.val '' ((H (idx (P x))) ⁻¹' W_prod) := by
          ext y
          simp only [V, W_prod, Set.mem_ofPred, Set.mem_image, Set.mem_preimage, Set.mem_prod,
            Set.mem_singleton_iff, Subtype.exists]
          constructor
          · rintro ⟨hyU, hfib_y, hdist⟩
            refine ⟨y, hyU, ⟨?_, hfib_y⟩, rfl⟩
            change dist (H (idx (P x)) ⟨y, hyU⟩).1.1 (P x) < r_loc
            rwa [hH_proj]
          · rintro ⟨y', hyU, ⟨hdist, hfib_y⟩, rfl⟩
            refine ⟨hyU, hfib_y, ?_⟩
            change dist (H (idx (P x)) ⟨y', hyU⟩).1.1 (P x) < r_loc at hdist
            rwa [hH_proj] at hdist
        rw [hV_eq]
        exact (hPU_open (idx (P x))).isOpenMap_subtype_val _ hpre
      exact ⟨V, hV_sub_s, hV_open, ⟨huU, rfl, by simpa using hr_loc_pos⟩⟩
  let mE : MetricSpace E := MetricSpace.ofDistTopology d hd_self hd_comm hd_tri hopen_iff hd_eq0
  have hmE : mE.toUniformSpace.toTopologicalSpace = tE := rfl
  let pmE : MetricSpace E := mE.replaceTopology hmE.symm
  -- Step 10: Completeness of `(E, pmE)`.
  have hcomp : @CompleteSpace E pmE.toUniformSpace := by
    let _ : MetricSpace E := pmE
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (r₁ / 2) (half_pos hr₁_pos)
    have hP_cauchy : CauchySeq (fun k ↦ P (u k)) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
        exact ⟨K, fun m hm n hn ↦ (hd_proj_le (u m) (u n)).trans_lt (hK m hm n hn)⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hP_cauchy
    have hy_dist : dist (P (u N)) y ≤ r₁ / 2 := by
      refine le_of_tendsto (continuous_const.dist continuous_id |>.continuousAt.tendsto.comp hy)
        (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      exact ((hd_proj_le (u N) (u k)).trans_lt (hN N le_rfl k hk)).le
    have hy_lt : dist (P (u N)) y < r₁ := hy_dist.trans_lt (half_lt_self hr₁_pos)
    let huU : P (u N) ∈ U (idx (P (u N))) :=
      hidx_sub (P (u N)) (Metric.mem_ball_self (by positivity))
    let hyU : y ∈ U (idx (P (u N))) :=
      hidx_sub (P (u N)) (Metric.mem_ball.mpr (by rw [dist_comm]; linarith [hy_lt, hr₁_lt_rcov]))
    let v : E := ((H (idx (P (u N)))).symm (⟨y, hyU⟩, (H (idx (P (u N))) ⟨u N, huU⟩).2)).1
    have hlift_v := hlift_same_sheet (u N) y hy_lt
    refine ⟨v, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ :=
      Metric.tendsto_atTop.mp hy (min ε (r₁ / 2)) (lt_min hε (half_pos hr₁_pos))
    refine ⟨max N K, fun k hk ↦ ?_⟩
    have hkN : N ≤ k := le_of_max_le_left hk
    have hkK : K ≤ k := le_of_max_le_right hk
    have hdukv : d (u k) v < r₁ := by
      have h1 : d (u k) (u N) < r₁ / 2 := hN k hkN N le_rfl
      have h2 : d (u N) v ≤ r₁ / 2 := by rw [hlift_v.2]; exact hy_dist
      calc d (u k) v ≤ d (u k) (u N) + d (u N) v := hd_tri _ _ _
        _ < r₁ / 2 + r₁ / 2 := by linarith
        _ = r₁ := add_halves r₁
    change d (u k) v < ε
    rw [hd_eq_dist_of_lt (u k) v hdukv, hlift_v.1]
    exact (hK k hkK).trans_le (min_le_left _ _)
  -- Step 11: Deck transformations act by isometries with displacement `≥ r₁` for `g ≠ 1`.
  have hdeck_step : ∀ (g : deck P) {u v : E},
      CoverNearStep P r_cov u v → CoverNearStep P r_cov (g • u) (g • v) := by
    rintro g u v ⟨c, γ, hγ⟩
    refine ⟨c, γ.map g.1.continuous, fun t ↦ ?_⟩
    change dist (P (g • γ t)) c < r_cov
    rw [deck.proj_smul g (γ t)]
    exact hγ t
  have hdeck_chain : ∀ (g : deck P) {u v : E} {l : List E},
      IsCoverChain P r_cov u l v →
      IsCoverChain P r_cov (g • u) (l.map (fun z ↦ g • z)) (g • v) ∧
        coverChainLen P (g • u) (l.map (fun z ↦ g • z)) = coverChainLen P u l := by
    intro g u v l hl
    induction l generalizing u with
    | nil => cases hl; exact ⟨rfl, rfl⟩
    | cons w rest ih =>
      obtain ⟨hrest, hlen⟩ := ih hl.2
      refine ⟨⟨hdeck_step g hl.1, hrest⟩, ?_⟩
      simp only [List.map_cons, coverChainLen, deck.proj_smul g, hlen]
  have hdeck_iso : ∀ g : deck P,
      @Isometry E E pmE.toPseudoEMetricSpace pmE.toPseudoEMetricSpace (fun x ↦ g • x) := by
    intro g
    refine isometry_iff_dist_eq.mpr fun u v ↦ ?_
    change d (g • u) (g • v) = d u v
    have hle : ∀ (h : deck P) (a b : E), d (h • a) (h • b) ≤ d a b := fun h a b ↦
      le_csInf (hlenSet_ne a b) <| by
        rintro L ⟨l, hl, rfl⟩
        obtain ⟨hl', hlen'⟩ := hdeck_chain h hl
        rw [← hlen']
        exact hd_le_len hl'
    exact le_antisymm (hle g u v) (by
      have := hle g⁻¹ (g • u) (g • v)
      simpa only [inv_smul_smul] using this)
  have hdeck_sep : ∀ (g : deck P), g ≠ 1 → ∀ u : E, r₁ ≤ d u (g • u) := by
    intro g hg u
    by_contra hlt
    push Not at hlt
    have h0 : d u (g • u) = 0 := by
      rw [hd_eq_dist_of_lt u (g • u) hlt, deck.proj_smul g u, dist_self]
    have hfix : g • u = u := (hd_eq0 u (g • u) h0).symm
    have hgeq : g = 1 := Subtype.ext (Homeomorph.ext (congrFun
      (hP.eq_of_comp_eq g.1.continuous continuous_id (deck.comp_eq g) u hfix)))
    exact hg hgeq
  -- Assemble all conclusions!
  refine ⟨mE, hmE, r₁, hr₁_pos, hcomp, hd_proj_le, fun u y hy ↦ ?_, hd_eq_dist_of_lt,
    hdeck_iso, hdeck_sep⟩
  let huU : P u ∈ U (idx (P u)) := hidx_sub (P u) (Metric.mem_ball_self (by positivity))
  let hyU : y ∈ U (idx (P u)) :=
    hidx_sub (P u) (Metric.mem_ball.mpr (by rw [dist_comm]; linarith [hy, hr₁_lt_rcov]))
  let v : E := ((H (idx (P u))).symm (⟨y, hyU⟩, (H (idx (P u)) ⟨u, huU⟩).2)).1
  have hlift := hlift_same_sheet u y hy
  refine ⟨v, ⟨by change d u v < r₁; rw [hlift.2]; exact hy, hlift.1⟩,
    fun w ⟨hw_lt, hw_P⟩ ↦ ?_⟩
  obtain ⟨hwU, hfib_w⟩ := hd_lt_rcov_sheet (hw_lt.trans hr₁_lt_rcov)
  have hH_eq : H (idx (P u)) ⟨w, hwU⟩ = (⟨y, hyU⟩, (H (idx (P u)) ⟨u, huU⟩).2) :=
    Prod.ext (Subtype.ext ((hH_proj (idx (P u)) ⟨w, hwU⟩).trans hw_P)) hfib_w.symm
  have := congrArg (fun p ↦ ((H (idx (P u))).symm p).1) hH_eq
  simpa only [v, Homeomorph.symm_apply_apply] using this

end UniversalCoverMetric

end Dynamics
