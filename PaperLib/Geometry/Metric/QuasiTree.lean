module

public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Topology.MetricSpace.GeodesicPath

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Quasi-Trees, Manning's Bottleneck Property, and Gromov-Product Exponential Angles

Metric geometry of quasi-trees, Manning's bottleneck characterization of geodesic quasi-trees,
Gromov-product exponential angles, and orbit quasi-convexity for finitely generated isometric
group actions.

## Main declarations

- `SimpleGraph.IsTree.isGromovHyperbolicWith_zero`, `SimpleGraph.IsTree.isGromovHyperbolic`,
  `SimpleGraph.IsTree.isQuasiTree`
- `Metric.IsQuasiTree`, `Metric.isQuasiTree_iff`, `Metric.IsQuasiTree.nonempty`,
  `Metric.IsQuasiTree.of_isQuasiIsometric`, `Metric.IsQuasiTree.of_isQuasiIsometry`,
  `Metric.IsQuasiIsometric.isQuasiTree_iff`
- `Metric.HasBottleneckProperty`, `Metric.IsBottleneckSpace`, `Metric.HasChainBottleneckProperty`,
  `Metric.HasBottleneckProperty.hasChainBottleneckProperty`,
  `Metric.HasChainBottleneckProperty.hasBottleneckProperty`,
  `Metric.HasBottleneckProperty.exists_dist_le_of_geodesic`,
  `Metric.HasBottleneckProperty.exists_dist_le_of_chain`,
  `Metric.HasBottleneckProperty.orbit_quasiConvex_of_fg`
- `Metric.IsQuasiIsometricEmbedding.hasBottleneckProperty_of_isTree`,
  `Metric.IsQuasiTree.isBottleneckSpace`, `Metric.HasBottleneckProperty.exists_roughIsometry_tree`,
  `Metric.HasBottleneckProperty.isQuasiTree`, `Metric.IsBottleneckSpace.isQuasiTree`,
  `Metric.isQuasiTree_iff_isBottleneckSpace`, `Metric.HasBottleneckProperty.isGromovHyperbolicWith`,
  `Metric.IsBottleneckSpace.isGromovHyperbolic`
- `Metric.gromovAngle`, `Metric.IsGromovHyperbolicWith.gromovAngle_le_mul_max`,
  `Metric.IsGromovHyperbolicWith.gromovAngle_le_max_of_zero`, `Metric.gromovAngle_le_exp_sub`,
  `Metric.gromovAngle_le_of_dist_le`,
  `Metric.HasBottleneckProperty.le_gromovProduct_of_geodesic_avoid`,
  `Metric.HasBottleneckProperty.gromovAngle_le_of_geodesic_avoid`,
  `Metric.IsGromovHyperbolicWith.gromovProduct_le_add_of_le_of_lt`,
  `Metric.IsGromovHyperbolicWith.sub_gromovAngle_ge`
- `Metric.hasBottleneckProperty_zero_real`, `Real.instIsBottleneckSpace`, `Real.instIsQuasiTree`,
  `Metric.not_hasBottleneckProperty_euclideanSpace_fin_two`,
  `Metric.not_isBottleneckSpace_euclideanSpace_fin_two`,
  `Metric.not_isQuasiTree_euclideanSpace_fin_two`
-/

@[expose] public section

universe u

open Set
open scoped unitInterval

/-! ### Section 1: Simplicial Trees — Branch Points, 0-Hyperbolicity, and Tree Bottleneck -/

section SimplicialTreeGeometry

variable {V : Type*} {T : SimpleGraph V}

private lemma walk_support_eq_cons_tail {u v : V} (p : T.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private lemma isTree_exists_branchPoint (hT : T.IsTree) (u v q : V) :
    ∃ w : V, w ∈ (hT.uniquePath u v).support ∧ w ∈ (hT.uniquePath u q).support ∧
      w ∈ (hT.uniquePath v q).support := by
  classical
  let S : Finset V := hT.ancestorFinset u v ∩ hT.ancestorFinset u q
  have huS : u ∈ S := Finset.mem_inter.mpr
    ⟨hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root u v),
     hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root u q)⟩
  obtain ⟨w, hwS, hw_max⟩ := Finset.exists_max_image S (T.dist u) ⟨u, huS⟩
  have hw_uv : hT.IsAncestor u w v := hT.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hwS).1
  have hw_uq : hT.IsAncestor u w q := hT.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hwS).2
  refine ⟨w, hw_uv, hw_uq, ?_⟩
  have hcat : ((hT.uniquePath v w).append (hT.uniquePath w q)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath v w).support_nodup,
      (hT.uniquePath_isPath w q).support_nodup.tail, fun x hx₁ y hy₂ hxy ↦ ?_⟩
    subst hxy
    have hne : x ≠ w := by
      rintro rfl; have hnd := (hT.uniquePath_isPath x q).support_nodup
      rw [walk_support_eq_cons_tail] at hnd; exact (List.nodup_cons.mp hnd).1 hy₂
    have hx_wv : x ∈ (hT.uniquePath w v).support := by
      rw [← hT.uniquePath_reverse v w]
      exact SimpleGraph.Walk.support_reverse (hT.uniquePath v w) ▸ List.mem_reverse.mpr hx₁
    have hpos : 0 < T.dist w x :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (hT.connected.dist_eq_zero_iff.mp h0).symm
    have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_uv
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_uq
    have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_wv
    have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support (List.mem_of_mem_tail hy₂)
    have ht1 := hT.connected.dist_triangle (u := u) (v := w) (w := x)
    have ht2 := hT.connected.dist_triangle (u := u) (v := x) (w := v)
    have ht3 := hT.connected.dist_triangle (u := u) (v := x) (w := q)
    have hle := hw_max x (Finset.mem_inter.mpr
      ⟨hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)),
       hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega))⟩)
    omega
  rw [← hT.uniquePath_eq_of_isPath hcat, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl (hT.uniquePath v w).end_mem_support

private lemma isTree_chain_bottleneck (hT : T.IsTree) {u v w : V}
    (hw : w ∈ (hT.uniquePath u v).support) {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (z : ℕ → V)
    (h0 : z 0 = u) (hN : z N = v) (hstep : ∀ i < N, (T.dist (z i) (z (i + 1)) : ℝ) ≤ K) :
    ∃ i ≤ N, (T.dist w (z i) : ℝ) ≤ K / 2 := by
  classical
  have hex : ∀ n : ℕ, (∀ i < n, (T.dist (z i) (z (i + 1)) : ℝ) ≤ K) →
      ∃ q : T.Walk (z 0) (z n), ∀ x ∈ q.support, ∃ i ≤ n, (T.dist x (z i) : ℝ) ≤ K / 2 := by
    intro n; induction n with
    | zero => exact fun _ ↦ ⟨.nil, fun x hx ↦ ⟨0, le_rfl, by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        rw [hx, SimpleGraph.dist_self, Nat.cast_zero]; linarith⟩⟩
    | succ n ih =>
      intro hs; obtain ⟨q, hq⟩ := ih fun i hi ↦ hs i (Nat.lt_succ_of_lt hi)
      refine ⟨q.append (hT.uniquePath (z n) (z (n + 1))), fun x hx ↦ ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with hxq | hxp
      · obtain ⟨i, hi, hdi⟩ := hq x hxq; exact ⟨i, Nat.le_succ_of_le hi, hdi⟩
      · have hadd : (T.dist (z n) x : ℝ) + T.dist x (z (n + 1)) = T.dist (z n) (z (n + 1)) := by
          exact_mod_cast hT.dist_add_dist_eq_of_mem_uniquePath_support hxp
        rw [SimpleGraph.dist_comm (G := T) (u := z n) (v := x)] at hadd
        rcases le_total (T.dist x (z n) : ℝ) (T.dist x (z (n + 1)) : ℝ) with h | h
        · exact ⟨n, Nat.le_succ n, by linarith [hs n (Nat.lt_succ_self n)]⟩
        · exact ⟨n + 1, le_rfl, by linarith [hs n (Nat.lt_succ_self n)]⟩
  obtain ⟨q, hq⟩ := hex N hstep; subst h0; subst hN
  exact hq w (q.support_toPath_subset_support (hT.uniquePath_eq_of_isPath q.toPath.2 ▸ hw))

/-- Every simplicial tree equipped with its graph edge-path metric `SimpleGraph.WithGraphDist` is
Gromov $0$-hyperbolic. -/
theorem SimpleGraph.IsTree.isGromovHyperbolicWith_zero (hT : T.IsTree) [Fact T.Connected] :
    Metric.IsGromovHyperbolicWith 0 T.WithGraphDist := by
  refine Metric.isGromovHyperbolicWith_iff.mpr ⟨le_rfl, fun w x y z ↦ ?_⟩
  rw [sub_zero]
  obtain ⟨c₁, hc₁_wx, hc₁_wy, hc₁_xy⟩ := isTree_exists_branchPoint hT w.toVert x.toVert y.toVert
  obtain ⟨c₂, hc₂_wy, hc₂_wz, hc₂_yz⟩ := isTree_exists_branchPoint hT w.toVert y.toVert z.toVert
  have hadd : ∀ {a b c : V}, c ∈ (hT.uniquePath a b).support →
      (T.dist a c : ℝ) + T.dist c b = T.dist a b := fun h ↦ by
    exact_mod_cast hT.dist_add_dist_eq_of_mem_uniquePath_support h
  have hgp_eq : ∀ (a b c : V), c ∈ (hT.uniquePath w.toVert a).support →
      c ∈ (hT.uniquePath w.toVert b).support → c ∈ (hT.uniquePath a b).support →
      Metric.gromovProduct w (.ofVert a) (.ofVert b) = (T.dist w.toVert c : ℝ) := by
    intro a b c ha hb hab
    rw [Metric.gromovProduct_eq]
    simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    have h3 := hadd hab; rw [SimpleGraph.dist_comm (G := T) (u := a) (v := c)] at h3
    linarith [hadd ha, hadd hb]
  have hbound : ∀ (c : V), c ∈ (hT.uniquePath w.toVert x.toVert).support →
      c ∈ (hT.uniquePath w.toVert z.toVert).support →
      (T.dist w.toVert c : ℝ) ≤ Metric.gromovProduct w x z := fun c hcx hcz ↦ by
    rw [Metric.gromovProduct_eq]
    simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    have htri : (T.dist x.toVert z.toVert : ℝ) ≤ T.dist x.toVert c + T.dist c z.toVert := by
      exact_mod_cast hT.connected.dist_triangle (u := x.toVert) (v := c) (w := z.toVert)
    rw [SimpleGraph.dist_comm (G := T) (u := x.toVert) (v := c)] at htri
    linarith [hadd hcx, hadd hcz]
  have hprefix : ∀ (a b : V), a ∈ (hT.uniquePath w.toVert y.toVert).support →
      b ∈ (hT.uniquePath w.toVert y.toVert).support → T.dist w.toVert a ≤ T.dist w.toVert b →
      hT.IsAncestor w.toVert a b := fun a b ha hb hle ↦ by
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp
      ((hT.uniquePath_append_of_mem_support hb).symm ▸ ha) with h | h
    · exact h
    · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hb
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support h
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha
      exact (hT.connected.dist_eq_zero_iff.mp (by omega) : b = a) ▸ hT.isAncestor_refl w.toVert b
  rw [hgp_eq _ _ _ hc₁_wx hc₁_wy hc₁_xy, hgp_eq _ _ _ hc₂_wy hc₂_wz hc₂_yz]
  rcases le_total (T.dist w.toVert c₁) (T.dist w.toVert c₂) with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle)]
    exact hbound c₁ hc₁_wx (hT.isAncestor_trans (hprefix c₁ c₂ hc₁_wy hc₂_wy hle) hc₂_wz)
  · rw [min_eq_right (Nat.cast_le.mpr hle)]
    exact hbound c₂ (hT.isAncestor_trans (hprefix c₂ c₁ hc₂_wy hc₁_wy hle) hc₁_wx) hc₂_wz

/-- Every simplicial tree equipped with its graph edge-path metric is Gromov hyperbolic. -/
theorem SimpleGraph.IsTree.isGromovHyperbolic (hT : T.IsTree) [Fact T.Connected] :
    Metric.IsGromovHyperbolic T.WithGraphDist :=
  hT.isGromovHyperbolicWith_zero.isGromovHyperbolic

end SimplicialTreeGeometry

/-! ### Section 2: Quasi-Trees (`Metric.IsQuasiTree`) -/

namespace Metric

section QuasiTree

/-- A pseudometric space $X$ is a quasi-tree if it is quasi-isometric to `SimpleGraph.WithGraphDist`
of some simplicial tree `T : SimpleGraph V`. -/
class IsQuasiTree (X : Type u) [PseudoMetricSpace X] : Prop where
  /-- Existence of a simplicial tree $T$ quasi-isometric to $X$. -/
  exists_isQuasiIsometric_tree :
    ∃ (V : Type u) (T : SimpleGraph V) (hT : T.IsTree),
      have : Fact T.Connected := ⟨hT.connected⟩
      IsQuasiIsometric X T.WithGraphDist

variable {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]

variable (X) in
/-- Logical characterization of `Metric.IsQuasiTree`. -/
theorem isQuasiTree_iff :
    IsQuasiTree X ↔ ∃ (V : Type u) (T : SimpleGraph V) (hT : T.IsTree),
      have : Fact T.Connected := ⟨hT.connected⟩; IsQuasiIsometric X T.WithGraphDist :=
  ⟨fun h ↦ h.exists_isQuasiIsometric_tree, fun h ↦ ⟨h⟩⟩

variable (X) in
/-- Every quasi-tree is nonempty (since simplicial trees are connected, hence nonempty). -/
theorem IsQuasiTree.nonempty [hX : IsQuasiTree X] : Nonempty X := by
  obtain ⟨V, T, hT, L, C, f, hf⟩ := hX.exists_isQuasiIsometric_tree
  have : Fact T.Connected := ⟨hT.connected⟩
  exact ⟨(hf.exists_dist_le (.ofVert hT.connected.nonempty.some)).choose⟩

/-- Quasi-tree structure transfers along any quasi-isometric equivalence. -/
theorem IsQuasiTree.of_isQuasiIsometric (hXY : IsQuasiIsometric X Y) [hY : IsQuasiTree Y] :
    IsQuasiTree X := by
  obtain ⟨V, T, hT, hYT⟩ := hY.exists_isQuasiIsometric_tree
  have : Fact T.Connected := ⟨hT.connected⟩; exact ⟨⟨V, T, hT, hXY.trans hYT⟩⟩

/-- Quasi-tree structure transfers along any $(L, C)$-quasi-isometry. -/
theorem IsQuasiTree.of_isQuasiIsometry {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f)
    [IsQuasiTree Y] : IsQuasiTree X := IsQuasiTree.of_isQuasiIsometric hf.isQuasiIsometric

/-- Two quasi-isometric pseudometric spaces are simultaneously quasi-trees. -/
theorem IsQuasiIsometric.isQuasiTree_iff (hXY : IsQuasiIsometric X Y) :
    IsQuasiTree X ↔ IsQuasiTree Y :=
  ⟨fun _ ↦ IsQuasiTree.of_isQuasiIsometric hXY.symm, fun _ ↦ IsQuasiTree.of_isQuasiIsometric hXY⟩

/-- Every simplicial tree with its graph edge-path metric is a quasi-tree. -/
theorem _root_.SimpleGraph.IsTree.isQuasiTree {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    [Fact T.Connected] : IsQuasiTree T.WithGraphDist := ⟨⟨V, T, hT, IsQuasiIsometric.refl _⟩⟩

end QuasiTree

/-! ### Section 3: Manning's Bottleneck Property, Chains, and Orbit Quasi-Convexity -/

section Bottleneck

/-- Manning's bottleneck property with constant $\Delta \ge 0$: every pair $x, y \in X$ admits a
metric midpoint $m$ such that every continuous path from $x$ to $y$ passes within distance $\Delta$
of $m$. -/
def HasBottleneckProperty (Δ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ Δ ∧ ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 ∧
    ∀ γ : Path x y, ∃ t : I, dist m (γ t) ≤ Δ

/-- Mixin class asserting that $X$ satisfies Manning's bottleneck property for some $\Delta$. -/
class IsBottleneckSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a bottleneck constant $\Delta \in \mathbb{R}$ for $X$. -/
  exists_hasBottleneckProperty : ∃ Δ : ℝ, HasBottleneckProperty Δ X

/-- Discrete $C$-chain variant of Manning's bottleneck property: $0 \le \Delta$ and every pair
$x, y \in X$ admits a metric midpoint $m$ such that every discrete $C$-chain from $x$ to $y$
passes within distance $\Delta$ of $m$. -/
def HasChainBottleneckProperty (C Δ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ Δ ∧ ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 ∧
    ∀ (N : ℕ) (z : ℕ → X), z 0 = x → z N = y →
      (∀ i < N, dist (z i) (z (i + 1)) ≤ C) → ∃ i ≤ N, dist m (z i) ≤ Δ

/-- Definitional unfolding of `Metric.HasBottleneckProperty`. -/
theorem hasBottleneckProperty_def (Δ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    HasBottleneckProperty Δ X = (0 ≤ Δ ∧ ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧
      dist m y = dist x y / 2 ∧ ∀ γ : Path x y, ∃ t : I, dist m (γ t) ≤ Δ) := rfl

/-- Definitional unfolding of `Metric.HasChainBottleneckProperty`. -/
theorem hasChainBottleneckProperty_def (C Δ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    HasChainBottleneckProperty C Δ X = (0 ≤ Δ ∧ ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧
      dist m y = dist x y / 2 ∧ ∀ (N : ℕ) (z : ℕ → X), z 0 = x → z N = y →
        (∀ i < N, dist (z i) (z (i + 1)) ≤ C) → ∃ i ≤ N, dist m (z i) ≤ Δ) := rfl

variable {C Δ Δ' : ℝ} {X : Type*} [PseudoMetricSpace X]

@[simp, grind =]
theorem hasBottleneckProperty_iff :
    HasBottleneckProperty Δ X ↔ 0 ≤ Δ ∧ ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧
      dist m y = dist x y / 2 ∧ ∀ γ : Path x y, ∃ t : I, dist m (γ t) ≤ Δ := Iff.rfl

@[simp, grind =]
theorem hasChainBottleneckProperty_iff :
    HasChainBottleneckProperty C Δ X ↔ 0 ≤ Δ ∧ ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧
      dist m y = dist x y / 2 ∧ ∀ (N : ℕ) (z : ℕ → X), z 0 = x → z N = y →
        (∀ i < N, dist (z i) (z (i + 1)) ≤ C) → ∃ i ≤ N, dist m (z i) ≤ Δ := Iff.rfl

variable (X) in
/-- Logical characterization of `Metric.IsBottleneckSpace`. -/
theorem isBottleneckSpace_iff : IsBottleneckSpace X ↔ ∃ Δ : ℝ, HasBottleneckProperty Δ X :=
  ⟨fun h ↦ h.exists_hasBottleneckProperty, fun h ↦ ⟨h⟩⟩

theorem HasBottleneckProperty.nonneg (h : HasBottleneckProperty Δ X) : 0 ≤ Δ := h.1

theorem HasBottleneckProperty.mono (h : HasBottleneckProperty Δ X) (hΔ : Δ ≤ Δ') :
    HasBottleneckProperty Δ' X :=
  ⟨h.1.trans hΔ, fun x y ↦ let ⟨m, h1, h2, h3⟩ := h.2 x y
    ⟨m, h1, h2, fun γ ↦ let ⟨t, ht⟩ := h3 γ; ⟨t, ht.trans hΔ⟩⟩⟩

theorem HasBottleneckProperty.isBottleneckSpace (h : HasBottleneckProperty Δ X) :
    IsBottleneckSpace X := ⟨⟨Δ, h⟩⟩

variable (X) in
/-- No pseudometric space satisfies `Metric.HasBottleneckProperty` for a negative constant. -/
theorem not_hasBottleneckProperty_of_lt_zero (hΔ : Δ < 0) : ¬ HasBottleneckProperty Δ X :=
  fun h ↦ hΔ.not_ge h.nonneg

theorem HasChainBottleneckProperty.nonneg (h : HasChainBottleneckProperty C Δ X) : 0 ≤ Δ := h.1

theorem HasChainBottleneckProperty.mono (h : HasChainBottleneckProperty C Δ X) (hΔ : Δ ≤ Δ') :
    HasChainBottleneckProperty C Δ' X :=
  ⟨h.1.trans hΔ, fun x y ↦ let ⟨m, h1, h2, h3⟩ := h.2 x y
    ⟨m, h1, h2, fun N z h0 hN hs ↦ let ⟨i, hi, hdi⟩ := h3 N z h0 hN hs; ⟨i, hi, hdi.trans hΔ⟩⟩⟩

private lemma path_forall_ge {x₀ x y z : X} {k : ℝ} {γ₁ : Path x y} {γ₂ : Path y z}
    (h₁ : ∀ t : I, k ≤ dist x₀ (γ₁ t)) (h₂ : ∀ t : I, k ≤ dist x₀ (γ₂ t)) :
    ∀ t : I, k ≤ dist x₀ ((γ₁.trans γ₂) t) := fun t ↦ by
  rw [Path.trans_apply]; split_ifs <;> [exact h₁ _; exact h₂ _]

private def geodesicToPath {g : ℝ → X} {x y : X} (hg : TauCeti.IsGeodesicSegment g x y) :
    Path x y :=
  ⟨⟨fun t ↦ g t, hg.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
    hg.source, hg.target⟩

private lemma geodesicToPath_dist_le {g : ℝ → X} {x y : X} (hg : TauCeti.IsGeodesicSegment g x y)
    (t : I) :
    dist x (geodesicToPath hg t) ≤ dist x y ∧ dist (geodesicToPath hg t) y ≤ dist x y := by
  change dist x (g t) ≤ dist x y ∧ dist (g t) y ≤ dist x y
  rw [hg.dist_source_apply t.2, hg.dist_apply_target t.2]
  exact ⟨by nlinarith [t.2.2, dist_nonneg (x := x) (y := y)],
    by nlinarith [t.2.1, dist_nonneg (x := x) (y := y)]⟩

private lemma exists_chain_of_path {x y : X} (γ : Path x y) {C : ℝ} (hC : 0 < C) :
    ∃ (N : ℕ) (τ : ℕ → I), τ 0 = 0 ∧ τ N = 1 ∧
      ∀ i < N, dist (γ (τ i)) (γ (τ (i + 1))) ≤ C := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous γ.continuous) C hC
  let N : ℕ := ⌈δ⁻¹⌉₊ + 1; have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]; have h1 : δ⁻¹ < (N : ℝ) := by push_cast [N]; linarith [Nat.le_ceil δ⁻¹]
    calc (1 : ℝ) = δ * δ⁻¹ := (mul_inv_cancel₀ hδ_pos.ne').symm
      _ < δ * (N : ℝ) := mul_lt_mul_of_pos_left h1 hδ_pos
  let τ : ℕ → I := fun i ↦ ⟨min 1 ((i : ℝ) / (N : ℝ)),
    le_min zero_le_one (div_nonneg (Nat.cast_nonneg i) hN_pos.le), min_le_left _ _⟩
  refine ⟨N, τ, by ext; simp [τ], by ext; simp [τ], fun i hi ↦ (hδ ?_).le⟩
  have hi_le : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hi.le)
  have hi1_le : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hi)
  rw [Subtype.dist_eq, Real.dist_eq]; simp only [τ, min_eq_right hi_le, min_eq_right hi1_le]
  rw [show (i : ℝ) / (N : ℝ) - ((i + 1 : ℕ) : ℝ) / (N : ℝ) = -((1 : ℝ) / (N : ℝ)) by
    push_cast; ring, abs_neg, abs_of_pos (div_pos one_pos hN_pos)]
  exact hinv_lt

private lemma exists_path_near_chain [TauCeti.IsGeodesicSpace X] {C : ℝ} (hC : 0 ≤ C)
    {N : ℕ} (z : ℕ → X) (hstep : ∀ i < N, dist (z i) (z (i + 1)) ≤ C) :
    ∃ γ : Path (z 0) (z N), ∀ t : I, ∃ i ≤ N, dist (γ t) (z i) ≤ C / 2 := by
  induction N with
  | zero => exact ⟨Path.refl (z 0), fun _ ↦ ⟨0, le_rfl, by simp; linarith⟩⟩
  | succ n ih =>
    obtain ⟨γ₁, hγ₁⟩ := ih fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    obtain ⟨g, hg⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (z n) (z (n + 1))
    refine ⟨γ₁.trans (geodesicToPath hg), fun t ↦ ?_⟩
    rw [Path.trans_apply]; split_ifs with ht
    · obtain ⟨i, hi, hdi⟩ := hγ₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
      exact ⟨i, Nat.le_succ_of_le hi, hdi⟩
    · set u : ℝ := 2 * (t : ℝ) - 1
      have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
      have hst := hstep n (Nat.lt_succ_self n)
      rcases le_total u (1 / 2) with hu_half | hu_half
      · exact ⟨n, Nat.le_succ n, by
          change dist (g u) (z n) ≤ C / 2; rw [dist_comm, hg.dist_source_apply hu]
          nlinarith [dist_nonneg (x := z n) (y := z (n + 1))]⟩
      · exact ⟨n + 1, le_rfl, by
          change dist (g u) (z (n + 1)) ≤ C / 2; rw [hg.dist_apply_target hu]
          nlinarith [dist_nonneg (x := z n) (y := z (n + 1))]⟩

/-- In a geodesic space, `HasBottleneckProperty Δ X` implies
`HasChainBottleneckProperty C (Δ + C / 2) X` for every $C \ge 0$. -/
theorem HasBottleneckProperty.hasChainBottleneckProperty [TauCeti.IsGeodesicSpace X]
    {Δ C : ℝ} (hB : HasBottleneckProperty Δ X) (hC : 0 ≤ C) :
    HasChainBottleneckProperty C (Δ + C / 2) X := by
  refine ⟨by linarith [hB.nonneg], fun x y ↦ ?_⟩
  obtain ⟨m, hm1, hm2, hm3⟩ := hB.2 x y
  refine ⟨m, hm1, hm2, fun N z h0 hN hstep ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := exists_path_near_chain hC z hstep; subst h0; subst hN
  obtain ⟨t, ht⟩ := hm3 γ; obtain ⟨i, hi, hdi⟩ := hγ t
  exact ⟨i, hi, (dist_triangle m (γ t) (z i)).trans (by linarith)⟩

/-- Conversely, `HasChainBottleneckProperty C Δ X` for any $C > 0$ implies
`HasBottleneckProperty Δ X`. -/
theorem HasChainBottleneckProperty.hasBottleneckProperty {C Δ : ℝ} (hC : 0 < C)
    (hB : HasChainBottleneckProperty C Δ X) : HasBottleneckProperty Δ X := by
  refine ⟨hB.nonneg, fun x y ↦ ?_⟩
  obtain ⟨m, hm1, hm2, hm3⟩ := hB.2 x y
  refine ⟨m, hm1, hm2, fun γ ↦ ?_⟩
  obtain ⟨N, τ, hτ0, hτN, hstep⟩ := exists_chain_of_path γ hC
  obtain ⟨i, _, hdi⟩ := hm3 N (fun k ↦ γ (τ k)) (by simp [hτ0]) (by simp [hτN]) hstep
  exact ⟨τ i, hdi⟩

private lemma hasBottleneckProperty_geodesic_midpoint {Δ : ℝ} (hB : HasBottleneckProperty Δ X)
    {g : ℝ → X} {x y : X} (hg : TauCeti.IsGeodesicSegment g x y) (γ : Path x y) :
    ∃ t : I, dist (g (1 / 2)) (γ t) ≤ 3 * Δ := by
  obtain ⟨m, hm1, _, hm3⟩ := hB.2 x y
  obtain ⟨t₀, ht₀⟩ := hm3 (geodesicToPath hg); obtain ⟨t, ht⟩ := hm3 γ
  have ht₀' : dist m (g t₀) ≤ Δ := ht₀
  have hsub : |((t₀ : ℝ) - 1 / 2) * dist x y| ≤ Δ := by
    rw [show ((t₀ : ℝ) - 1 / 2) * dist x y = dist x (g t₀) - dist x m by
      rw [hg.dist_source_apply t₀.2, hm1]; ring]
    exact abs_sub_le_iff.mpr ⟨by linarith [dist_triangle x m (g t₀)],
      by linarith [dist_triangle x (g t₀) m, dist_comm (g t₀) m]⟩
  rw [abs_mul, abs_of_nonneg (dist_nonneg (x := x) (y := y))] at hsub
  have hmid : dist (g (1 / 2)) (g t₀) ≤ Δ := by
    rwa [hg.dist_eq (1 / 2) ⟨by norm_num, by norm_num⟩ t₀ t₀.2, abs_sub_comm]
  exact ⟨t, (dist_triangle4 (g (1 / 2)) (g t₀) m (γ t)).trans (by linarith [dist_comm (g t₀) m])⟩

/-- In a geodesic space with `HasBottleneckProperty Δ X`, every continuous path between $x$ and
$y$ passes within distance $9\Delta$ of every point on every geodesic segment from $x$ to $y$. -/
theorem HasBottleneckProperty.exists_dist_le_of_geodesic [TauCeti.IsGeodesicSpace X] {Δ : ℝ}
    (hB : HasBottleneckProperty Δ X) {g : ℝ → X} {x y : X} (hg : TauCeti.IsGeodesicSegment g x y)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (γ : Path x y) :
    ∃ t : I, dist (g s) (γ t) ≤ 9 * Δ := by
  have hΔ : 0 ≤ Δ := hB.nonneg
  have hfor_eps : ∀ ε > 0, ∃ t : I, dist (g s) (γ t) ≤ 9 * Δ + ε := fun ε hε ↦ by
    have hbisect : ∀ (k : ℕ) (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1),
        a ≤ s → s ≤ b → (b - a) * dist x y ≤ (2 : ℝ) ^ k * ε →
        (∃ τa : I, dist (g a) (γ τa) ≤ 3 * Δ) → (∃ τb : I, dist (g b) (γ τb) ≤ 3 * Δ) →
        ∃ t : I, dist (g s) (γ t) ≤ 9 * Δ + ε := by
      intro k; induction k with
      | zero =>
        intro a b ha _ has _ hlen ⟨τa, hτa⟩ _; rw [pow_zero, one_mul] at hlen
        have hds : dist (g s) (g a) ≤ ε := by
          rw [hg.dist_eq s hs a ha, abs_of_nonneg (sub_nonneg.mpr has)]
          nlinarith [dist_nonneg (x := x) (y := y)]
        exact ⟨τa, (dist_triangle _ _ _).trans (by linarith)⟩
      | succ k ih =>
        intro a b ha hb has hsb hlen ⟨τa, hτa⟩ ⟨τb, hτb⟩
        set c : ℝ := (a + b) / 2 with hc_def
        have hc : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
        obtain ⟨η₁, hη₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (g a) (γ τa)
        let φ : I → I := fun t ↦ ⟨(1 - (t : ℝ)) * (τa : ℝ) + (t : ℝ) * (τb : ℝ),
          by nlinarith [t.2.1, t.2.2, τa.2.1, τb.2.1], by nlinarith [t.2.1, t.2.2, τa.2.2, τb.2.2]⟩
        let η₂ : Path (γ τa) (γ τb) := {
          toFun := fun t ↦ γ (φ t)
          continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
          source' := by congr 1; ext; simp [φ]
          target' := by congr 1; ext; simp [φ] }
        obtain ⟨η₃, hη₃⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (γ τb) (g b)
        let p : Path (g a) (g b) := ((geodesicToPath hη₁).trans η₂).trans (geodesicToPath hη₃)
        obtain ⟨u, hu⟩ := hasBottleneckProperty_geodesic_midpoint hB (hg.comp_lineMap ha hb) p
        rw [show g (AffineMap.lineMap a b (1 / 2 : ℝ)) = g c by
          congr 1; simp [AffineMap.lineMap_apply_ring', hc_def]; ring] at hu
        have hfinish : (c - a) * dist x y ≤ 6 * Δ → ∃ t : I, dist (g s) (γ t) ≤ 9 * Δ + ε := by
          intro hac
          rcases le_total s c with hsc | hcs
          · have : dist (g s) (g a) ≤ 6 * Δ := by
              rw [hg.dist_eq s hs a ha, abs_of_nonneg (sub_nonneg.mpr has)]
              nlinarith [dist_nonneg (x := x) (y := y)]
            exact ⟨τa, (dist_triangle _ _ _).trans (by linarith)⟩
          · have : dist (g s) (g b) ≤ 6 * Δ := by
              rw [hg.dist_eq s hs b hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsb)]
              nlinarith [dist_nonneg (x := x) (y := y), hc_def]
            exact ⟨τb, (dist_triangle _ _ _).trans (by linarith)⟩
        simp only [p, Path.trans_apply] at hu; split_ifs at hu with h1 h2
        · apply hfinish
          set q := geodesicToPath hη₁ ⟨2 * (2 * (u : ℝ)), by constructor <;> linarith [u.2.1]⟩
          have hq : dist (g a) q ≤ dist (g a) (γ τa) := (geodesicToPath_dist_le hη₁ _).1
          have hd : dist (g a) (g c) ≤ 6 * Δ := by
            linarith [dist_triangle (g a) q (g c), dist_comm (g c) q]
          rwa [hg.dist_eq a ha c hc, abs_sub_comm, abs_of_nonneg (by linarith)] at hd
        · rcases le_total s c with hsc | hcs
          · exact ih a c ha hc has hsc (by
              have : (c - a) * dist x y = (b - a) * dist x y / 2 := by rw [hc_def]; ring
              rw [pow_succ] at hlen; linarith) ⟨τa, hτa⟩ ⟨φ _, hu⟩
          · exact ih c b hc hb hcs hsb (by
              have : (b - c) * dist x y = (b - a) * dist x y / 2 := by rw [hc_def]; ring
              rw [pow_succ] at hlen; linarith) ⟨φ _, hu⟩ ⟨τb, hτb⟩
        · apply hfinish
          set q := geodesicToPath hη₃ ⟨2 * (u : ℝ) - 1, by constructor <;> linarith [u.2.2]⟩
          have hq : dist q (g b) ≤ dist (γ τb) (g b) := (geodesicToPath_dist_le hη₃ _).2
          have hd : dist (g b) (g c) ≤ 6 * Δ := by
            linarith [dist_triangle (g b) q (g c), dist_comm (g b) q, dist_comm (g c) q,
              dist_comm (γ τb) (g b)]
          rw [hg.dist_eq b hb c hc, abs_of_nonneg (by linarith)] at hd
          have : (c - a) * dist x y = (b - c) * dist x y := by rw [hc_def]; ring
          linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x y / ε)
    have hpow : dist x y / ε < (2 : ℝ) ^ k := hk.trans (by exact_mod_cast Nat.lt_two_pow_self)
    exact hbisect k 0 1 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hs.1 hs.2
      (by rw [sub_zero, one_mul]; exact ((div_lt_iff₀ hε).mp hpow).le)
      ⟨0, by rw [hg.source, γ.source, dist_self]; linarith⟩
      ⟨1, by rw [hg.target, γ.target, dist_self]; linarith⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn ⟨(0 : I), mem_univ _⟩
    (continuous_const.dist γ.continuous).continuousOn
  exact ⟨t₀, le_of_forall_pos_le_add fun ε hε ↦
    let ⟨t, ht⟩ := hfor_eps ε hε; (ht₀ (mem_univ t)).trans ht⟩

/-- In a geodesic space with `HasBottleneckProperty Δ X`, every discrete $C$-chain ($C \ge 0$)
between $x$ and $y$ passes within $9\Delta + C / 2$ of every point on every geodesic segment from
$x$ to $y$. -/
theorem HasBottleneckProperty.exists_dist_le_of_chain [TauCeti.IsGeodesicSpace X] {Δ C : ℝ}
    (hB : HasBottleneckProperty Δ X) (hC : 0 ≤ C) {g : ℝ → X} {x y : X}
    (hg : TauCeti.IsGeodesicSegment g x y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {N : ℕ} (z : ℕ → X)
    (h0 : z 0 = x) (hN : z N = y) (hstep : ∀ i < N, dist (z i) (z (i + 1)) ≤ C) :
    ∃ i ≤ N, dist (g s) (z i) ≤ 9 * Δ + C / 2 := by
  obtain ⟨γ, hγ⟩ := exists_path_near_chain hC z hstep; subst h0; subst hN
  obtain ⟨t, ht⟩ := hB.exists_dist_le_of_geodesic hg hs γ; obtain ⟨i, hi, hdi⟩ := hγ t
  exact ⟨i, hi, (dist_triangle (g s) (γ t) (z i)).trans (by linarith)⟩

/-- Orbit quasi-convexity in geodesic bottleneck spaces: for any finitely generated group $G$
acting by isometries on a geodesic space $X$ with `HasBottleneckProperty Δ X` and any basepoint
$x_0 \in X$, every geodesic segment between two points of $G \cdot x_0$ stays within a uniform
distance $R \ge 0$ of $G \cdot x_0$. -/
theorem HasBottleneckProperty.orbit_quasiConvex_of_fg [TauCeti.IsGeodesicSpace X] {Δ : ℝ}
    (hB : HasBottleneckProperty Δ X) {G : Type*} [Group G] [Group.FG G] [MulAction G X]
    [IsIsometricSMul G X] (x₀ : X) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (g₁ g₂ : G) (g : ℝ → X),
      TauCeti.IsGeodesicSegment g (g₁ • x₀) (g₂ • x₀) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ h : G, dist (g s) (h • x₀) ≤ R := by
  classical
  obtain ⟨S, hS⟩ := IsMulFG.out G
  let M : ℝ := (insert (1 : G) S).sup' (Finset.insert_nonempty 1 S) fun a ↦ dist x₀ (a • x₀)
  have hM_nonneg : 0 ≤ M := by
    simpa using Finset.le_sup' (f := fun a : G ↦ dist x₀ (a • x₀)) (Finset.mem_insert_self 1 S)
  have hM_le : ∀ a ∈ S, dist x₀ (a • x₀) ≤ M := fun a ha ↦
    Finset.le_sup' (f := fun b : G ↦ dist x₀ (b • x₀)) (Finset.mem_insert_of_mem ha)
  have hword : ∀ k : G, ∃ l : List G, l.prod = k ∧ ∀ a ∈ l, a ∈ S := fun k ↦ by
    induction (hS ▸ Subsemigroup.mem_top k : k ∈ Subsemigroup.closure (S : Set G)) using
      Subsemigroup.closure_induction with
    | mem a ha => exact ⟨[a], by simp, by simpa using ha⟩
    | mul _ _ _ _ iha ihb =>
      obtain ⟨l₁, rfl, h₁⟩ := iha; obtain ⟨l₂, rfl, h₂⟩ := ihb
      exact ⟨l₁ ++ l₂, List.prod_append, fun a ha ↦ (List.mem_append.mp ha).elim (h₁ a) (h₂ a)⟩
  refine ⟨9 * Δ + M / 2, by linarith [hB.nonneg], fun g₁ g₂ g hg s hs ↦ ?_⟩
  obtain ⟨l, hl_prod, hl_mem⟩ := hword (g₁⁻¹ * g₂)
  let w : ℕ → G := fun i ↦ g₁ * (l.take i).prod
  obtain ⟨i, _, hdi⟩ := hB.exists_dist_le_of_chain hM_nonneg hg hs (N := l.length)
    (fun k ↦ w k • x₀) (by simp [w]) (by simp [w, hl_prod]) fun i hi ↦ by
      have hsucc : w (i + 1) = w i * l[i] := by
        simp only [w, List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton,
          mul_assoc]
      change dist (w i • x₀) (w (i + 1) • x₀) ≤ M
      rw [hsucc, mul_smul (w i) l[i] x₀, dist_smul]; exact hM_le _ (hl_mem _ (List.getElem_mem hi))
  exact ⟨w i, hdi⟩

end Bottleneck

/-! ### Section 4: Manning's Characterization of Geodesic Quasi-Trees -/

section ManningForward

variable {X : Type*} [PseudoMetricSpace X]

/-- Forward direction of Manning's characterization: every geodesic pseudometric space admitting
an $(L, C)$-quasi-isometric embedding into a simplicial tree satisfies `HasBottleneckProperty`
with explicit constant $(L^3 (L + 2 C) + 2 L^2 + 6 L C) / 2$. -/
theorem IsQuasiIsometricEmbedding.hasBottleneckProperty_of_isTree [TauCeti.IsGeodesicSpace X]
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) [Fact T.Connected] {L C : ℝ}
    {f : X → T.WithGraphDist} (hf : IsQuasiIsometricEmbedding L C f) :
    HasBottleneckProperty ((L ^ 3 * (L + 2 * C) + 2 * L ^ 2 + 6 * L * C) / 2) X := by
  have hL : 1 ≤ L := hf.one_le; have hL_pos : 0 < L := hf.pos
  have hC : 0 ≤ C := hf.nonneg; have hLC : 0 ≤ L + C := by linarith
  refine ⟨by positivity, fun x y ↦ ?_⟩
  obtain ⟨g, hg⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set m : X := g (1 / 2)
  refine ⟨m, by rw [hg.dist_source_apply h12]; ring, by rw [hg.dist_apply_target h12]; ring,
    fun γ ↦ ?_⟩
  obtain ⟨w, hw_uv, hw_uq, hw_vq⟩ :=
    isTree_exists_branchPoint hT (f x).toVert (f y).toVert (f m).toVert
  set w' : T.WithGraphDist := .ofVert w
  have hpath_hit : ∀ {a b : X} (p : Path a b),
      w ∈ (hT.uniquePath (f a).toVert (f b).toVert).support →
      ∃ t : I, dist w' (f (p t)) ≤ (L + C) / 2 := fun p hwp ↦ by
    obtain ⟨N, τ, hτ0, hτN, hstep⟩ := exists_chain_of_path p zero_lt_one
    obtain ⟨i, _, hdi⟩ := isTree_chain_bottleneck hT hwp hLC (fun k ↦ (f (p (τ k))).toVert)
      (by rw [hτ0, p.source]) (by rw [hτN, p.target]) fun i hi ↦ by
        have h1' := hf.dist_le (p (τ i)) (p (τ (i + 1)))
        have h2' := mul_le_mul_of_nonneg_left (hstep i hi) hL_pos.le
        simpa [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] using
          h1'.trans (by linarith)
    exact ⟨τ i, hdi⟩
  have hg1 : TauCeti.IsGeodesicSegment (fun t ↦ g (AffineMap.lineMap 0 (1 / 2) t)) x m := by
    simpa only [hg.source] using hg.comp_lineMap h0 h12
  have hg2 : TauCeti.IsGeodesicSegment (fun t ↦ g (AffineMap.lineMap (1 / 2) 1 t)) m y := by
    simpa only [hg.target] using hg.comp_lineMap h12 h1
  obtain ⟨t₁, ht₁⟩ := hpath_hit (geodesicToPath hg1) hw_uq
  obtain ⟨t₂, ht₂⟩ := hpath_hit (geodesicToPath hg2) (by
    rw [← hT.uniquePath_reverse (f y).toVert (f m).toVert, SimpleGraph.Walk.support_reverse,
      List.mem_reverse]; exact hw_vq)
  set s₁ : ℝ := AffineMap.lineMap (0 : ℝ) (1 / 2) (t₁ : ℝ)
  set s₂ : ℝ := AffineMap.lineMap (1 / 2 : ℝ) 1 (t₂ : ℝ)
  have hs₁ : s₁ ∈ Icc (0 : ℝ) (1 / 2) := by
    simp only [s₁, AffineMap.lineMap_apply_ring', mem_Icc]
    constructor <;> nlinarith [t₁.2.1, t₁.2.2]
  have hs₂ : s₂ ∈ Icc (1 / 2 : ℝ) 1 := by
    simp only [s₂, AffineMap.lineMap_apply_ring', mem_Icc]
    constructor <;> nlinarith [t₂.2.1, t₂.2.2]
  set a : X := g s₁; set b : X := g s₂; set r : ℝ := dist w' (f m)
  have ha' : dist w' (f a) ≤ (L + C) / 2 := ht₁; have hb' : dist w' (f b) ≤ (L + C) / 2 := ht₂
  have hda : r - (L + C) / 2 ≤ L * dist a m + C := by
    linarith [dist_triangle w' (f a) (f m), hf.dist_le a m]
  have hdb : r - (L + C) / 2 ≤ L * dist b m + C := by
    linarith [dist_triangle w' (f b) (f m), hf.dist_le b m]
  have hab_add : dist a b = dist a m + dist b m := by
    have hs₁' : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁.1, hs₁.2.trans (by norm_num)⟩
    have hs₂' : s₂ ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs₂.1, hs₂.2⟩
    rw [hg.dist_eq s₁ hs₁' s₂ hs₂', hg.dist_eq s₁ hs₁' (1 / 2) h12, hg.dist_eq s₂ hs₂' (1 / 2) h12,
      abs_sub_comm s₁ s₂, abs_of_nonneg (by linarith [hs₁.2, hs₂.1]),
      abs_sub_comm s₁ (1 / 2), abs_of_nonneg (by linarith [hs₁.2]),
      abs_of_nonneg (by linarith [hs₂.1])]
    ring
  have hab_le : dist a b ≤ L * (L + 2 * C) := by
    have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * dist a b ≤ L + 2 * C by
      linarith [hf.le_dist a b, dist_triangle (f a) w' (f b), dist_comm (f a) w']) hL_pos.le
    rwa [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
  have hr_le : 2 * r ≤ L ^ 2 * (L + 2 * C) + L + 3 * C := by
    have := mul_le_mul_of_nonneg_left hab_le hL_pos.le; nlinarith
  obtain ⟨t, ht⟩ := hpath_hit γ hw_uv; refine ⟨t, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * dist m (γ t) ≤ r + (L + C) / 2 + C by
    linarith [hf.le_dist m (γ t), dist_triangle (f m) w' (f (γ t)), dist_comm (f m) w', ht])
    hL_pos.le
  rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul; nlinarith

/-- Every geodesic quasi-tree satisfies Manning's bottleneck property (`IsBottleneckSpace`). -/
theorem IsQuasiTree.isBottleneckSpace [TauCeti.IsGeodesicSpace X] [hX : IsQuasiTree X] :
    IsBottleneckSpace X := by
  obtain ⟨V, T, hT, L, C, f, hf⟩ := hX.exists_isQuasiIsometric_tree
  have : Fact T.Connected := ⟨hT.connected⟩
  exact (hf.isQuasiIsometricEmbedding.hasBottleneckProperty_of_isTree hT).isBottleneckSpace

end ManningForward

section ManningConverse

variable {X : Type u} [PseudoMetricSpace X]

private def ManningAnnulus (x₀ : X) (n : ℕ) : Type u :=
  { x : X // (n : ℝ) ≤ dist x₀ x ∧ dist x₀ x < (n + 1 : ℝ) }

private def ManningRel (x₀ : X) (n : ℕ) (a b : ManningAnnulus x₀ n) : Prop :=
  ∃ γ : Path a.1 b.1, ∀ t : I, (n : ℝ) ≤ dist x₀ (γ t)

private def manningSetoid (x₀ : X) (n : ℕ) : Setoid (ManningAnnulus x₀ n) where
  r := ManningRel x₀ n
  iseqv := ⟨fun a ↦ ⟨Path.refl a.1, fun _ ↦ a.2.1⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨γ.symm, fun t ↦ hγ (unitInterval.symm t)⟩,
    fun ⟨_, hγ₁⟩ ⟨_, hγ₂⟩ ↦ ⟨_, path_forall_ge hγ₁ hγ₂⟩⟩

private abbrev ManningVertex (x₀ : X) : Type u := Σ n : ℕ, Quotient (manningSetoid x₀ n)

private def manningRoot (x₀ : X) : ManningVertex x₀ :=
  ⟨0, Quotient.mk (manningSetoid x₀ 0) ⟨x₀, by simp⟩⟩

private lemma manningVertex_eq_root [TauCeti.IsGeodesicSpace X] (x₀ : X)
    {v : ManningVertex x₀} (hv : v.1 = 0) : v = manningRoot x₀ := by
  rcases v with ⟨n, q⟩; dsimp only at hv; subst hv
  refine Sigma.ext rfl (heq_of_eq (Quotient.inductionOn q fun a ↦ Quotient.sound ?_))
  obtain ⟨_, hg⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a.1 x₀
  exact ⟨geodesicToPath hg, fun _ ↦ by simp [dist_nonneg]⟩

private lemma exists_geodesic_to_level [TauCeti.IsGeodesicSpace X] (x₀ z : X) (k : ℕ)
    (hk : (k : ℝ) ≤ dist x₀ z) :
    ∃ p : X, dist x₀ p = k ∧ dist z p = dist x₀ z - k ∧
      ∃ γ : Path z p, ∀ t : I, (k : ℝ) ≤ dist x₀ (γ t) := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x₀) (y := z)) with hd0 | hd_pos
  · have hk0 : (k : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg k)
    exact ⟨z, by linarith, by simp [← hd0, hk0], Path.refl z, fun _ ↦ by simp [← hd0, hk0]⟩
  · obtain ⟨g, hg⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ z
    set s₀ : ℝ := (k : ℝ) / dist x₀ z
    have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hd_pos.le, (div_le_one hd_pos).mpr hk⟩
    have hdp : dist x₀ (g s₀) = k := by
      rw [hg.dist_source_apply hs₀]; exact div_mul_cancel₀ _ hd_pos.ne'
    have hseg : TauCeti.IsGeodesicSegment (fun t ↦ g (AffineMap.lineMap 1 s₀ t)) z (g s₀) := by
      simpa only [hg.target] using hg.comp_lineMap (right_mem_Icc.mpr zero_le_one) hs₀
    refine ⟨g s₀, hdp, by rw [dist_comm, hg.dist_apply_target hs₀, sub_mul, one_mul,
      div_mul_cancel₀ _ hd_pos.ne'], geodesicToPath hseg, fun t ↦ ?_⟩
    set u : ℝ := AffineMap.lineMap (1 : ℝ) s₀ (t : ℝ)
    have hu : u ∈ Icc (0 : ℝ) 1 := by
      simp only [u, AffineMap.lineMap_apply_ring', mem_Icc]
      constructor <;> nlinarith [t.2.1, t.2.2, hs₀.1, hs₀.2]
    change (k : ℝ) ≤ dist x₀ (g u)
    rw [hg.dist_source_apply hu, ← hdp, hg.dist_source_apply hs₀]
    exact mul_le_mul_of_nonneg_right (by
      simp only [u, AffineMap.lineMap_apply_ring']; nlinarith [t.2.1, t.2.2, hs₀.2]) hd_pos.le

private lemma exists_manning_parent_point [TauCeti.IsGeodesicSpace X] (x₀ : X) {n : ℕ}
    (a : ManningAnnulus x₀ (n + 1)) :
    ∃ b : ManningAnnulus x₀ n, ∃ γ : Path a.1 b.1, ∀ t : I, (n : ℝ) ≤ dist x₀ (γ t) := by
  have ha1 : ((n + 1 : ℕ) : ℝ) ≤ dist x₀ a.1 := a.2.1; push_cast at ha1
  obtain ⟨p, hdp, _, γ, hγ⟩ := exists_geodesic_to_level x₀ a.1 n (by linarith)
  exact ⟨⟨p, by linarith, by linarith⟩, γ, hγ⟩

private noncomputable def manningParent [TauCeti.IsGeodesicSpace X] (x₀ : X) :
    ManningVertex x₀ → ManningVertex x₀
  | ⟨0, _⟩ => manningRoot x₀
  | ⟨n + 1, q⟩ => ⟨n, Quotient.lift
      (fun a ↦ Quotient.mk (manningSetoid x₀ n) (exists_manning_parent_point x₀ a).choose)
      (fun a₁ a₂ (h : ManningRel x₀ (n + 1) a₁ a₂) ↦ Quotient.sound
        (let ⟨γ, hγ⟩ := h
         let ⟨γ₁, hγ₁⟩ := (exists_manning_parent_point x₀ a₁).choose_spec
         let ⟨γ₂, hγ₂⟩ := (exists_manning_parent_point x₀ a₂).choose_spec
         ⟨(γ₁.symm.trans γ).trans γ₂, path_forall_ge (path_forall_ge (fun t ↦ hγ₁ _)
           fun t ↦ by have := hγ t; push_cast at this; linarith) hγ₂⟩)) q⟩

private lemma manningParent_iter_fst [TauCeti.IsGeodesicSpace X] (x₀ : X) (k : ℕ)
    (v : ManningVertex x₀) : ((manningParent x₀)^[k] v).1 = v.1 - k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]; rcases v with ⟨_ | n, q⟩
    · simp [manningParent, manningRoot]
    · change n - k = n + 1 - (k + 1); omega

private noncomputable def manningGraph [TauCeti.IsGeodesicSpace X] (x₀ : X) :
    SimpleGraph (ManningVertex x₀) where
  Adj u v := (u ≠ manningRoot x₀ ∧ manningParent x₀ u = v) ∨
    (v ≠ manningRoot x₀ ∧ manningParent x₀ v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    have hne : u ≠ manningRoot x₀ → manningParent x₀ u ≠ u := fun hu heq ↦ by
      have := congrArg Sigma.fst heq; have := manningParent_iter_fst x₀ 1 u
      exact hu (manningVertex_eq_root x₀ (by simp at this; omega))
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;> exact hne hu heq⟩

private lemma manningParent_iter_walk [TauCeti.IsGeodesicSpace X] (x₀ : X) (k : ℕ)
    (v : ManningVertex x₀) (hk : k ≤ v.1) :
    ∃ p : (manningGraph x₀).Walk v ((manningParent x₀)^[k] v),
      p.IsPath ∧ p.length = k ∧ ∀ u ∈ p.support, ∃ j ≤ k, u = (manningParent x₀)^[j] v := by
  induction k generalizing v with
  | zero => exact ⟨.nil, .nil, rfl, fun u hu ↦ ⟨0, le_rfl, by simpa using hu⟩⟩
  | succ k ih =>
    have hv_ne : v ≠ manningRoot x₀ := fun h ↦ by have : v.1 = 0 := congrArg Sigma.fst h; omega
    have hpf : (manningParent x₀ v).1 = v.1 - 1 := by simpa using manningParent_iter_fst x₀ 1 v
    obtain ⟨p, hp, hlen, hsupp⟩ := ih (manningParent x₀ v) (by omega)
    have hv_notMem : v ∉ p.support := fun hv ↦ by
      obtain ⟨j, _, hj⟩ := hsupp v hv
      have := congrArg Sigma.fst hj; rw [manningParent_iter_fst, hpf] at this; omega
    have hadj : (manningGraph x₀).Adj v (manningParent x₀ v) := Or.inl ⟨hv_ne, rfl⟩
    rw [Function.iterate_succ_apply]
    refine ⟨.cons hadj p, hp.cons hv_notMem,
      by rw [SimpleGraph.Walk.length_cons, hlen], fun u hu ↦ ?_⟩
    rcases List.mem_cons.mp (SimpleGraph.Walk.support_cons _ _ ▸ hu) with rfl | hup
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := hsupp u hup
      exact ⟨j + 1, Nat.succ_le_succ hj, (Function.iterate_succ_apply _ j v).symm⟩

private lemma manningGraph_isTree [TauCeti.IsGeodesicSpace X] (x₀ : X) :
    (manningGraph x₀).IsTree := by
  classical
  have : Nonempty (ManningVertex x₀) := ⟨manningRoot x₀⟩
  have hconn : (manningGraph x₀).Connected := SimpleGraph.Connected.mk fun u v ↦ by
    have hreach : ∀ z : ManningVertex x₀, (manningGraph x₀).Reachable z (manningRoot x₀) := fun z ↦
      let ⟨p, _, _, _⟩ := manningParent_iter_walk x₀ z.1 z le_rfl
      ⟨p.copy rfl (manningVertex_eq_root x₀ (by rw [manningParent_iter_fst, Nat.sub_self]))⟩
    exact (hreach u).trans (hreach v).symm
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image c.support.toFinset Sigma.fst
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hw_supp : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' := c.rotate w hw_supp; have hc' : c'.IsCycle := hc.rotate hw_supp
  have hpar : ∀ u : ManningVertex x₀, (manningGraph x₀).Adj w u → u.1 ≤ w.1 →
      manningParent x₀ w = u := fun u hadj hu_le ↦ by
    rcases hadj with ⟨_, h⟩ | ⟨hu_ne, h⟩
    · exact h
    · have := congrArg Sigma.fst h; have h1 := manningParent_iter_fst x₀ 1 u; simp at h1
      have : 0 < u.1 := Nat.pos_of_ne_zero fun h0 ↦ hu_ne (manningVertex_eq_root x₀ h0)
      omega
  have hsnd := (c.mem_support_rotate_iff w hw_supp).mp (c'.getVert_mem_support 1)
  have hpen := (c.mem_support_rotate_iff w hw_supp).mp (c'.getVert_mem_support (c'.length - 1))
  exact hc'.snd_ne_penultimate
    ((hpar _ (c'.adj_snd hc'.not_nil) (hw_max _ (List.mem_toFinset.mpr hsnd))).symm.trans
      (hpar _ (c'.adj_penultimate hc'.not_nil).symm (hw_max _ (List.mem_toFinset.mpr hpen))))

private lemma manningGraph_exists_lca [TauCeti.IsGeodesicSpace X] (x₀ : X)
    (u v : ManningVertex x₀) :
    ∃ k : ℕ, k ≤ u.1 ∧ k ≤ v.1 ∧
      (manningParent x₀)^[u.1 - k] u = (manningParent x₀)^[v.1 - k] v ∧
      (manningGraph x₀).dist u v = (u.1 - k) + (v.1 - k) := by
  have hT := manningGraph_isTree x₀
  obtain ⟨w, hw_ru, hw_rv, hw_uv⟩ := isTree_exists_branchPoint hT (manningRoot x₀) u v
  have hroot : ∀ z : ManningVertex x₀,
      (manningGraph x₀).dist (manningRoot x₀) z = z.1 ∧
      (w ∈ (hT.uniquePath (manningRoot x₀) z).support →
        w.1 ≤ z.1 ∧ (manningParent x₀)^[z.1 - w.1] z = w) := by
    intro z; obtain ⟨p, hp, hlen, hsupp⟩ := manningParent_iter_walk x₀ z.1 z le_rfl
    have heq := manningVertex_eq_root x₀ (v := (manningParent x₀)^[z.1] z)
      (by rw [manningParent_iter_fst, Nat.sub_self])
    let q : (manningGraph x₀).Walk z (manningRoot x₀) := p.copy rfl heq
    have hp' : q.reverse.IsPath := ((SimpleGraph.Walk.isPath_copy p rfl heq).mpr hp).reverse
    refine ⟨by rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp']
               simp [q, hlen], fun hwz ↦ ?_⟩
    rw [← hT.uniquePath_eq_of_isPath hp', SimpleGraph.Walk.support_reverse] at hwz
    obtain ⟨j, hj, hzw⟩ := hsupp w (by simpa [q, SimpleGraph.Walk.support_copy] using hwz)
    have hwf : w.1 = z.1 - j := by rw [hzw, manningParent_iter_fst]
    exact ⟨by omega, by rw [show z.1 - w.1 = j by omega, ← hzw]⟩
  have hdu := (hroot u).1; obtain ⟨hku, hwu⟩ := (hroot u).2 hw_ru
  have hdv := (hroot v).1; obtain ⟨hkv, hwv⟩ := (hroot v).2 hw_rv
  have hdw := (hroot w).1
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_ru
  have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_rv
  have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_uv
  rw [SimpleGraph.dist_comm (G := manningGraph x₀) (u := u) (v := w)] at h3
  exact ⟨w.1, hku, hkv, hwu.trans hwv.symm, by omega⟩

private lemma manning_anc_path [TauCeti.IsGeodesicSpace X] (x₀ : X) :
    ∀ (d n k : ℕ), n = k + d → ∀ (a : ManningAnnulus x₀ n) (b : ManningAnnulus x₀ k),
      (manningParent x₀)^[d] ⟨n, Quotient.mk (manningSetoid x₀ n) a⟩ =
        ⟨k, Quotient.mk (manningSetoid x₀ k) b⟩ →
      ∃ γ : Path a.1 b.1, ∀ t : I, (k : ℝ) ≤ dist x₀ (γ t) := by
  intro d; induction d with
  | zero =>
    intro n k hnk a b heq; subst hnk; exact Quotient.exact (eq_of_heq (Sigma.mk.inj heq).2)
  | succ d ih =>
    intro n k hnk a b heq; subst hnk; rw [Function.iterate_succ_apply] at heq
    set b₁ := (exists_manning_parent_point x₀ a).choose
    obtain ⟨γ₁, hγ₁⟩ := (exists_manning_parent_point x₀ a).choose_spec
    have heq' : (manningParent x₀)^[d] ⟨k + d, Quotient.mk (manningSetoid x₀ (k + d)) b₁⟩ =
        ⟨k, Quotient.mk (manningSetoid x₀ k) b⟩ := heq
    obtain ⟨γ₂, hγ₂⟩ := ih (k + d) k rfl b₁ b heq'
    exact ⟨γ₁.trans γ₂, path_forall_ge
      (fun t ↦ (Nat.cast_le.mpr (Nat.le_add_right k d)).trans (hγ₁ t)) hγ₂⟩

/-- Converse direction of Manning's theorem (Manning 2005, Theorem 4.6): every nonempty geodesic
pseudometric space satisfying `HasBottleneckProperty Δ X` admits a surjective
$(1, 4 + 6\Delta)$-quasi-isometry onto a simplicial tree `SimpleGraph.WithGraphDist`. -/
theorem HasBottleneckProperty.exists_roughIsometry_tree [TauCeti.IsGeodesicSpace X] [Nonempty X]
    {Δ : ℝ} (hB : HasBottleneckProperty Δ X) :
    ∃ (V : Type u) (T : SimpleGraph V) (hT : T.IsTree),
      have : Fact T.Connected := ⟨hT.connected⟩
      ∃ f : X → T.WithGraphDist, IsQuasiIsometry 1 (4 + 6 * Δ) f := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let T := manningGraph x₀; have hT : T.IsTree := manningGraph_isTree x₀
  have : Fact T.Connected := ⟨hT.connected⟩
  have hdiam : ∀ {k : ℕ} {a b : ManningAnnulus x₀ k}, ManningRel x₀ k a b →
      dist a.1 b.1 ≤ 2 + 6 * Δ := by
    intro k a b ⟨γ, hγ⟩
    obtain ⟨m, hm1, hm2, hm3⟩ := hB.2 a.1 b.1; obtain ⟨t₁, ht₁⟩ := hm3 γ
    have hxm : (k : ℝ) - Δ ≤ dist x₀ m := by linarith [hγ t₁, dist_triangle x₀ m (γ t₁)]
    have hside : ∀ (c : ManningAnnulus x₀ k) (g : ℝ → X), TauCeti.IsGeodesicSegment g c.1 x₀ →
        ∀ u : I, dist m (g u) ≤ Δ → dist a.1 b.1 / 2 ≤ dist c.1 m → dist a.1 b.1 ≤ 2 + 6 * Δ := by
      intro c g hg u hu hcm
      have hadd : dist c.1 (g u) + dist (g u) x₀ = dist c.1 x₀ := by
        rw [hg.dist_source_apply u.2, hg.dist_apply_target u.2]; ring
      have hca : dist c.1 x₀ < (k : ℝ) + 1 := by rw [dist_comm]; exact c.2.2
      linarith [dist_triangle x₀ (g u) m, dist_comm x₀ (g u), dist_comm (g u) m,
        dist_triangle c.1 (g u) m]
    obtain ⟨g₁, hg₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a.1 x₀
    obtain ⟨g₂, hg₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment b.1 x₀
    obtain ⟨t₂, ht₂⟩ := hm3 ((geodesicToPath hg₁).trans (geodesicToPath hg₂).symm)
    rw [Path.trans_apply] at ht₂; split_ifs at ht₂
    · exact hside a g₁ hg₁ _ ht₂ (by linarith)
    · exact hside b g₂ hg₂ _ ht₂ (by rw [dist_comm b.1 m]; linarith)
  let mkAnn : ∀ x : X, ManningAnnulus x₀ ⌊dist x₀ x⌋₊ := fun x ↦
    ⟨x, Nat.floor_le dist_nonneg, Nat.lt_floor_add_one (dist x₀ x)⟩
  let f : X → T.WithGraphDist := fun x ↦
    .ofVert ⟨⌊dist x₀ x⌋₊, Quotient.mk (manningSetoid x₀ ⌊dist x₀ x⌋₊) (mkAnn x)⟩
  have hanc : ∀ (z : X) (k : ℕ), k ≤ ⌊dist x₀ z⌋₊ →
      ∃ (b : ManningAnnulus x₀ k) (γ : Path z b.1),
        (manningParent x₀)^[⌊dist x₀ z⌋₊ - k] (f z).toVert =
          ⟨k, Quotient.mk (manningSetoid x₀ k) b⟩ ∧ ∀ t : I, (k : ℝ) ≤ dist x₀ (γ t) := by
    intro z k hk
    set v := (manningParent x₀)^[⌊dist x₀ z⌋₊ - k] (f z).toVert with hv_def
    have hv : v.1 = k := by rw [hv_def, manningParent_iter_fst]; change ⌊dist x₀ z⌋₊ - _ = k; omega
    obtain ⟨b, hb⟩ : ∃ b : ManningAnnulus x₀ k, v = ⟨k, Quotient.mk (manningSetoid x₀ k) b⟩ := by
      rcases v with ⟨m, q⟩; dsimp only at hv; subst hv
      exact Quotient.inductionOn q fun b ↦ ⟨b, rfl⟩
    obtain ⟨γ, hγ⟩ := manning_anc_path x₀ (⌊dist x₀ z⌋₊ - k) ⌊dist x₀ z⌋₊ k (by omega)
      (mkAnn z) b (hv_def.symm.trans hb)
    exact ⟨b, γ, hv_def.symm.trans hb, hγ⟩
  refine ⟨ManningVertex x₀, T, hT, f, ⟨⟨le_rfl, by linarith [hB.nonneg], fun x y ↦ ?_⟩, fun v ↦ ?_⟩⟩
  · rw [inv_one, one_mul]; set nx : ℕ := ⌊dist x₀ x⌋₊; set ny : ℕ := ⌊dist x₀ y⌋₊; constructor
    · obtain ⟨k, hkx, hky, hlca, hdist⟩ := manningGraph_exists_lca x₀ (f x).toVert (f y).toVert
      have hkx' : k ≤ nx := hkx; have hky' : k ≤ ny := hky
      obtain ⟨px, hpx_d0, hpx_dz, γx, hγx⟩ := exists_geodesic_to_level x₀ x k
        ((Nat.cast_le.mpr hkx').trans (Nat.floor_le dist_nonneg))
      obtain ⟨py, hpy_d0, hpy_dz, γy, hγy⟩ := exists_geodesic_to_level x₀ y k
        ((Nat.cast_le.mpr hky').trans (Nat.floor_le dist_nonneg))
      obtain ⟨bw, γxw, hbw, hγxw⟩ := hanc x k hkx'
      obtain ⟨γyw, hγyw⟩ :=
        manning_anc_path x₀ (ny - k) ny k (by omega) (mkAnn y) bw (hlca.symm.trans hbw)
      have hdiam_xy : dist px py ≤ 2 + 6 * Δ := hdiam
        (a := ⟨px, by linarith, by linarith⟩) (b := ⟨py, by linarith, by linarith⟩)
        ⟨((γx.symm.trans γxw).trans γyw.symm).trans γy,
          path_forall_ge (path_forall_ge (path_forall_ge (fun _ ↦ hγx _) hγxw)
            (fun _ ↦ hγyw _)) hγy⟩
      have htri := dist_triangle4 x px py y; rw [dist_comm py y] at htri
      have hdist_cast : dist (f x) (f y) = ((nx - k : ℕ) : ℝ) + ((ny - k : ℕ) : ℝ) := by
        change (T.dist (f x).toVert (f y).toVert : ℝ) = _; rw [hdist]
        change (((nx - k) + (ny - k) : ℕ) : ℝ) = _; push_cast; rfl
      rw [hdist_cast, Nat.cast_sub hkx', Nat.cast_sub hky']
      linarith [Nat.lt_floor_add_one (dist x₀ x), Nat.lt_floor_add_one (dist x₀ y)]
    · obtain ⟨g, hg⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
      obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn ⟨(0 : I), mem_univ _⟩
        (continuous_const.dist (geodesicToPath hg).continuous).continuousOn
      set z : X := g t₀; set k : ℕ := ⌊dist x₀ z⌋₊
      have hkx : k ≤ nx := Nat.floor_mono (by
        have h := ht₀ (mem_univ 0); change dist x₀ z ≤ dist x₀ (g (0 : ℝ)) at h
        rwa [hg.source] at h)
      have hky : k ≤ ny := Nat.floor_mono (by
        have h := ht₀ (mem_univ 1); change dist x₀ z ≤ dist x₀ (g (1 : ℝ)) at h
        rwa [hg.target] at h)
      obtain ⟨bx, γx, hbx, hγx⟩ := hanc x k hkx; obtain ⟨by_, γy, hby, hγy⟩ := hanc y k hky
      have hwx_eq_wy : (manningParent x₀)^[nx - k] (f x).toVert =
          (manningParent x₀)^[ny - k] (f y).toVert := by
        rw [hbx, hby]
        exact Sigma.ext rfl (heq_of_eq (Quotient.sound
          ⟨(γx.symm.trans (geodesicToPath hg)).trans γy, path_forall_ge
            (path_forall_ge (fun _ ↦ hγx _) fun t ↦
              (Nat.floor_le dist_nonneg).trans (ht₀ (mem_univ t))) hγy⟩))
      obtain ⟨px, _, hpx_len, _⟩ :=
        manningParent_iter_walk x₀ (nx - k) (f x).toVert (Nat.sub_le _ _)
      obtain ⟨py, _, hpy_len, _⟩ :=
        manningParent_iter_walk x₀ (ny - k) (f y).toVert (Nat.sub_le _ _)
      have hTdist_le : (T.dist (f x).toVert (f y).toVert : ℝ) ≤
          ((nx - k : ℕ) : ℝ) + ((ny - k : ℕ) : ℝ) := by
        exact_mod_cast (SimpleGraph.dist_le
          (px.append (py.copy rfl hwx_eq_wy.symm).reverse)).trans_eq (by simp [hpx_len, hpy_len])
      have hadd_xy : dist x z + dist z y = dist x y := by
        rw [hg.dist_source_apply t₀.2, hg.dist_apply_target t₀.2]; ring
      change (T.dist (f x).toVert (f y).toVert : ℝ) ≤ dist x y + (4 + 6 * Δ)
      rw [Nat.cast_sub hkx, Nat.cast_sub hky] at hTdist_le
      linarith [dist_triangle x₀ z x, dist_comm x z, dist_triangle x₀ z y,
        Nat.floor_le (dist_nonneg (x := x₀) (y := x)),
        Nat.floor_le (dist_nonneg (x := x₀) (y := y)),
        Nat.lt_floor_add_one (dist x₀ z), hB.nonneg]
  · rcases v with ⟨⟨n, q⟩⟩
    refine Quotient.inductionOn q fun a ↦ ⟨a.1, ?_⟩
    have hfl : ⌊dist x₀ a.1⌋₊ = n := (Nat.floor_eq_iff dist_nonneg).mpr ⟨a.2.1, a.2.2⟩
    have hmk : ∀ (m : ℕ) (hm : m = n) (h₁ : (m : ℝ) ≤ dist x₀ a.1) (h₂ : dist x₀ a.1 < m + 1),
        (⟨m, Quotient.mk (manningSetoid x₀ m) ⟨a.1, h₁, h₂⟩⟩ : ManningVertex x₀) =
          ⟨n, Quotient.mk (manningSetoid x₀ n) a⟩ := by rintro _ rfl _ _; rfl
    have hfeq : f a.1 = .ofVert ⟨n, Quotient.mk (manningSetoid x₀ n) a⟩ :=
      SimpleGraph.WithGraphDist.ext
        (hmk _ hfl (Nat.floor_le dist_nonneg) (Nat.lt_floor_add_one (dist x₀ a.1)))
    rw [hfeq, dist_self]; linarith [hB.nonneg]

/-- Every nonempty geodesic pseudometric space with `HasBottleneckProperty Δ X` is a quasi-tree. -/
theorem HasBottleneckProperty.isQuasiTree [TauCeti.IsGeodesicSpace X] [Nonempty X] {Δ : ℝ}
    (hB : HasBottleneckProperty Δ X) : IsQuasiTree X := by
  obtain ⟨V, T, hT, f, hf⟩ := hB.exists_roughIsometry_tree
  have : Fact T.Connected := ⟨hT.connected⟩; exact ⟨⟨V, T, hT, hf.isQuasiIsometric⟩⟩

/-- Every nonempty geodesic bottleneck space is a quasi-tree. -/
theorem IsBottleneckSpace.isQuasiTree [TauCeti.IsGeodesicSpace X] [Nonempty X]
    [hX : IsBottleneckSpace X] : IsQuasiTree X :=
  let ⟨_, hΔ⟩ := hX.exists_hasBottleneckProperty; hΔ.isQuasiTree

/-- Manning's bottleneck characterization (Manning 2005, Theorem 4.6): a nonempty geodesic
pseudometric space is a quasi-tree if and only if it satisfies Manning's bottleneck property. -/
theorem isQuasiTree_iff_isBottleneckSpace [TauCeti.IsGeodesicSpace X] [Nonempty X] :
    IsQuasiTree X ↔ IsBottleneckSpace X :=
  ⟨fun _ ↦ IsQuasiTree.isBottleneckSpace, fun _ ↦ IsBottleneckSpace.isQuasiTree⟩

/-- Every geodesic space satisfying `HasBottleneckProperty Δ X` is Gromov
$(8 + 12\Delta)$-hyperbolic. -/
theorem HasBottleneckProperty.isGromovHyperbolicWith [TauCeti.IsGeodesicSpace X] {Δ : ℝ}
    (hB : HasBottleneckProperty Δ X) : IsGromovHyperbolicWith (8 + 12 * Δ) X := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨by linarith [hB.nonneg], fun w ↦ hE.elim w⟩
  · obtain ⟨V, T, hT, f, hf⟩ := hB.exists_roughIsometry_tree
    have : Fact T.Connected := ⟨hT.connected⟩
    have hhyp := IsRoughIsometricEmbedding.isGromovHyperbolicWith
      hf.isQuasiIsometricEmbedding hT.isGromovHyperbolicWith_zero
    rwa [show 0 + 2 * (4 + 6 * Δ) = 8 + 12 * Δ by ring] at hhyp

/-- Every geodesic bottleneck space is Gromov hyperbolic. -/
theorem IsBottleneckSpace.isGromovHyperbolic [TauCeti.IsGeodesicSpace X]
    [hX : IsBottleneckSpace X] : IsGromovHyperbolic X :=
  let ⟨_, hΔ⟩ := hX.exists_hasBottleneckProperty; hΔ.isGromovHyperbolicWith.isGromovHyperbolic

end ManningConverse

/-! ### Section 5: Gromov-Product Exponential Angle and Exponential Decay -/

section GromovAngle

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The Gromov-product exponential angle $\sphericalangle_a(x, y) := e^{-(x \mid y)_a}$ at
basepoint $a \in X$. -/
noncomputable def gromovAngle (a x y : X) : ℝ := Real.exp (-gromovProduct a x y)

/-- Definitional unfolding of `Metric.gromovAngle`. -/
theorem gromovAngle_def (a x y : X) : gromovAngle a x y = Real.exp (-gromovProduct a x y) := rfl

theorem gromovAngle_pos (a x y : X) : 0 < gromovAngle a x y := Real.exp_pos _

theorem gromovAngle_nonneg (a x y : X) : 0 ≤ gromovAngle a x y := (gromovAngle_pos a x y).le

theorem gromovAngle_le_one (a x y : X) : gromovAngle a x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (gromovProduct_nonneg a x y))

theorem gromovAngle_comm (a x y : X) : gromovAngle a x y = gromovAngle a y x := by
  simp only [gromovAngle_def, gromovProduct_comm]

@[simp, grind =]
theorem gromovAngle_self_left (a x : X) : gromovAngle a a x = 1 := by simp [gromovAngle_def]

@[simp, grind =]
theorem gromovAngle_self_right (a x : X) : gromovAngle a x a = 1 := by simp [gromovAngle_def]

@[simp]
theorem gromovAngle_self (a x : X) : gromovAngle a x x = Real.exp (-dist a x) := by
  simp [gromovAngle_def]

/-- Every isometry preserves `Metric.gromovAngle`. -/
theorem _root_.Isometry.gromovAngle_eq {f : X → Y} (hf : Isometry f) (a x y : X) :
    gromovAngle (f a) (f x) (f y) = gromovAngle a x y := by
  simp only [gromovAngle_def, hf.gromovProduct_eq]

/-- Quasi-ultrametric inequality for `Metric.gromovAngle` in any $\delta$-hyperbolic space:
$\sphericalangle_a(x, z) \le e^\delta \max(\sphericalangle_a(x, y), \sphericalangle_a(y, z))$. -/
theorem IsGromovHyperbolicWith.gromovAngle_le_mul_max {δ : ℝ} (h : IsGromovHyperbolicWith δ X)
    (a x y z : X) :
    gromovAngle a x z ≤ Real.exp δ * max (gromovAngle a x y) (gromovAngle a y z) := by
  have hgp := h.le_gromovProduct a x y z; rw [sub_le_iff_le_add, min_le_iff] at hgp
  have hneg : -gromovProduct a x z ≤ δ + max (-gromovProduct a x y) (-gromovProduct a y z) := by
    rcases hgp with h1 | h2
    · linarith [le_max_left (-gromovProduct a x y) (-gromovProduct a y z)]
    · linarith [le_max_right (-gromovProduct a x y) (-gromovProduct a y z)]
  calc gromovAngle a x z = Real.exp (-gromovProduct a x z) := rfl
    _ ≤ Real.exp (δ + max (-gromovProduct a x y) (-gromovProduct a y z)) := Real.exp_le_exp.mpr hneg
    _ = Real.exp δ * max (gromovAngle a x y) (gromovAngle a y z) := by
        rw [Real.exp_add, Monotone.map_max Real.exp_monotone]; rfl

/-- In any $0$-hyperbolic space, `Metric.gromovAngle` satisfies the exact ultrametric inequality. -/
theorem IsGromovHyperbolicWith.gromovAngle_le_max_of_zero (h : IsGromovHyperbolicWith 0 X)
    (a x y z : X) : gromovAngle a x z ≤ max (gromovAngle a x y) (gromovAngle a y z) := by
  simpa using h.gromovAngle_le_mul_max a x y z

/-- Universal exponential decay of `Metric.gromovAngle`: in every pseudometric space,
$\sphericalangle_a(x, y) \le e^{\mathrm{dist}(x, y)} e^{-\mathrm{dist}(a, x)}$. -/
theorem gromovAngle_le_exp_sub (a x y : X) :
    gromovAngle a x y ≤ Real.exp (dist x y) * Real.exp (-dist a x) := by
  have htri : dist a x ≤ dist a y + dist x y := by rw [dist_comm x y]; exact dist_triangle a y x
  rw [gromovAngle_def, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by rw [gromovProduct_eq]; linarith)

/-- Exponential decay of `Metric.gromovAngle` for bounded-distance pairs: if
$\mathrm{dist}(x, y) \le C$, then $\sphericalangle_a(x, y) \le e^C e^{-\mathrm{dist}(a, x)}$. -/
theorem gromovAngle_le_of_dist_le {C : ℝ} {a x y : X} (hxy : dist x y ≤ C) :
    gromovAngle a x y ≤ Real.exp C * Real.exp (-dist a x) :=
  (gromovAngle_le_exp_sub a x y).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxy) (Real.exp_pos _).le)

/-- Geodesic-avoidance lower bound on the Gromov product in a geodesic bottleneck space: if a
geodesic segment $g$ from $x$ to $y$ stays at distance at least $r$ from $a$, then
$(x \mid y)_a \ge r - 18\Delta$. -/
theorem HasBottleneckProperty.le_gromovProduct_of_geodesic_avoid [TauCeti.IsGeodesicSpace X]
    {Δ r : ℝ} (hB : HasBottleneckProperty Δ X) {a x y : X} {g : ℝ → X}
    (hg : TauCeti.IsGeodesicSegment g x y) (havoid : ∀ s ∈ Icc (0 : ℝ) 1, r ≤ dist a (g s)) :
    r - 18 * Δ ≤ gromovProduct a x y := by
  obtain ⟨gx, hgx⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a x
  obtain ⟨gy, hgy⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a y
  have hclosed : ∀ {z : X} {h : ℝ → X} (hh : TauCeti.IsGeodesicSegment h a z),
      IsClosed (Prod.fst '' { p : I × I | dist (g p.1) (h p.2) ≤ 9 * Δ }) := fun hh ↦
    ((isClosed_le (((geodesicToPath hg).continuous.comp continuous_fst).dist
      ((geodesicToPath hh).continuous.comp continuous_snd)) continuous_const).isCompact.image
      continuous_fst).isClosed
  let A := Prod.fst '' { p : I × I | dist (g p.1) (gx p.2) ≤ 9 * Δ }
  let B := Prod.fst '' { p : I × I | dist (g p.1) (gy p.2) ≤ 9 * Δ }
  have h0A : (0 : I) ∈ A := ⟨(0, 1), by
    change dist (g (0 : ℝ)) (gx (1 : ℝ)) ≤ 9 * Δ
    rw [hg.source, hgx.target, dist_self]; linarith [hB.nonneg], rfl⟩
  have h1B : (1 : I) ∈ B := ⟨(1, 1), by
    change dist (g (1 : ℝ)) (gy (1 : ℝ)) ≤ 9 * Δ
    rw [hg.target, hgy.target, dist_self]; linarith [hB.nonneg], rfl⟩
  have huniv : A ∪ B = Set.univ := by
    ext s; simp only [mem_union, mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hB.exists_dist_le_of_geodesic hg s.2
      ((geodesicToPath hgx).symm.trans (geodesicToPath hgy))
    rw [Path.trans_apply] at ht; split_ifs at ht
    · exact Or.inl ⟨(s, unitInterval.symm _), ht, rfl⟩
    · exact Or.inr ⟨(s, _), ht, rfl⟩
  have hinter : (A ∩ B).Nonempty := by
    by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hcompl : Aᶜ = B := by
      ext s; constructor
      · intro hs; exact ((huniv ▸ mem_univ s : s ∈ A ∪ B)).resolve_left hs
      · intro hs hm; exact Set.notMem_empty s (hdisj ▸ (⟨hm, hs⟩ : s ∈ A ∩ B))
    have hclopen : IsClopen A := ⟨hclosed hgx, isClosed_compl_iff.mp (hcompl.symm ▸ hclosed hgy)⟩
    rcases isClopen_iff.mp hclopen with h | h
    · exact Set.notMem_empty (0 : I) (h ▸ h0A)
    · exact Set.notMem_empty (1 : I) (hdisj ▸ (⟨h.symm ▸ mem_univ (1 : I), h1B⟩ : (1 : I) ∈ A ∩ B))
  obtain ⟨s₀, ⟨⟨⟨s₁, u⟩, hdu, hs₁⟩, ⟨⟨s₂, v⟩, hdv, hs₂⟩⟩⟩ := hinter
  dsimp only at hs₁ hs₂; rw [hs₁] at hdu; rw [hs₂] at hdv
  have hdu' : dist (g s₀) (gx u) ≤ 9 * Δ := hdu; have hdv' : dist (g s₀) (gy v) ≤ 9 * Δ := hdv
  have hdx : dist a x = dist a (gx u) + dist (gx u) x := by
    rw [hgx.dist_source_apply u.2, hgx.dist_apply_target u.2]; ring
  have hdy : dist a y = dist a (gy v) + dist (gy v) y := by
    rw [hgy.dist_source_apply v.2, hgy.dist_apply_target v.2]; ring
  have hxy : dist x (g s₀) + dist (g s₀) y = dist x y := by
    rw [hg.dist_source_apply s₀.2, hg.dist_apply_target s₀.2]; ring
  rw [gromovProduct_eq]
  linarith [havoid s₀ s₀.2, dist_triangle a (gx u) (g s₀), dist_comm (gx u) (g s₀),
    dist_triangle x (gx u) (g s₀), dist_comm x (gx u),
    dist_triangle a (gy v) (g s₀), dist_comm (gy v) (g s₀), dist_triangle (g s₀) (gy v) y]

/-- Geodesic-avoidance exponential decay of `Metric.gromovAngle` in a geodesic bottleneck space:
if a geodesic segment $g$ from $x$ to $y$ stays at distance at least $r$ from $a$, then
$\sphericalangle_a(x, y) \le e^{18\Delta} e^{-r}$. -/
theorem HasBottleneckProperty.gromovAngle_le_of_geodesic_avoid [TauCeti.IsGeodesicSpace X]
    {Δ r : ℝ} (hB : HasBottleneckProperty Δ X) {a x y : X} {g : ℝ → X}
    (hg : TauCeti.IsGeodesicSegment g x y) (havoid : ∀ s ∈ Icc (0 : ℝ) 1, r ≤ dist a (g s)) :
    gromovAngle a x y ≤ Real.exp (18 * Δ) * Real.exp (-r) := by
  rw [gromovAngle_def, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hB.le_gromovProduct_of_geodesic_avoid hg havoid])

/-- Ultrametric upper bound on `(y | z)_a` in a $\delta$-hyperbolic space: if $(x \mid y)_a \le R$
and $(x \mid z)_a > R + \delta$, then $(y \mid z)_a \le R + \delta$. -/
theorem IsGromovHyperbolicWith.gromovProduct_le_add_of_le_of_lt {δ R : ℝ}
    (h : IsGromovHyperbolicWith δ X) {a x y z : X} (hxy : gromovProduct a x y ≤ R)
    (hxz : R + δ < gromovProduct a x z) : gromovProduct a y z ≤ R + δ := by
  have hgp := h.le_gromovProduct a x z y
  rw [gromovProduct_comm a z y, sub_le_iff_le_add, min_le_iff] at hgp
  rcases hgp with h1 | h2 <;> linarith

/-- Ultrametric separation lower bound for `Metric.gromovAngle` in a $\delta$-hyperbolic space:
if $(x \mid y)_a \le R$ and $(x \mid z)_a \ge R + 1 + \delta$, then
$(1 - e^{-1}) e^{-(R + \delta)} \le \sphericalangle_a(y, z) - \sphericalangle_a(x, z)$. -/
theorem IsGromovHyperbolicWith.sub_gromovAngle_ge {δ R : ℝ} (h : IsGromovHyperbolicWith δ X)
    {a x y z : X} (hxy : gromovProduct a x y ≤ R) (hxz : R + 1 + δ ≤ gromovProduct a x z) :
    (1 - Real.exp (-1)) * Real.exp (-(R + δ)) ≤ gromovAngle a y z - gromovAngle a x z := by
  have h1 : Real.exp (-(R + δ)) ≤ gromovAngle a y z :=
    Real.exp_le_exp.mpr (by linarith [h.gromovProduct_le_add_of_le_of_lt hxy (by linarith)])
  have h2 : gromovAngle a x z ≤ Real.exp (-1) * Real.exp (-(R + δ)) := by
    rw [gromovAngle_def, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  linarith

end GromovAngle

/-! ### Section 6: Canonical Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the real line $\mathbb{R}$ satisfies Manning's bottleneck property with
constant $0$. -/
theorem hasBottleneckProperty_zero_real : HasBottleneckProperty 0 ℝ := by
  refine ⟨le_rfl, fun x y ↦ ⟨(x + y) / 2, ?_, ?_, fun γ ↦ ?_⟩⟩
  · rw [Real.dist_eq, Real.dist_eq, show x - (x + y) / 2 = (x - y) / 2 by ring, abs_div, abs_two]
  · rw [Real.dist_eq, Real.dist_eq, show (x + y) / 2 - y = (x - y) / 2 by ring, abs_div, abs_two]
  · have hcont : ContinuousOn γ.extend (Icc (0 : ℝ) 1) := γ.continuous_extend.continuousOn
    rcases le_total x y with hxy | hyx
    · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hcont
        (show (x + y) / 2 ∈ Icc (γ.extend 0) (γ.extend 1) by
          rw [γ.extend_zero, γ.extend_one]; exact ⟨by linarith, by linarith⟩)
      exact ⟨⟨t, ht⟩, by rw [← γ.extend_apply ht, hgt, dist_self]⟩
    · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hcont
        (show (x + y) / 2 ∈ Icc (γ.extend 1) (γ.extend 0) by
          rw [γ.extend_zero, γ.extend_one]; exact ⟨by linarith, by linarith⟩)
      exact ⟨⟨t, ht⟩, by rw [← γ.extend_apply ht, hgt, dist_self]⟩

/-- The real line $\mathbb{R}$ is a bottleneck space. -/
instance _root_.Real.instIsBottleneckSpace : IsBottleneckSpace ℝ :=
  hasBottleneckProperty_zero_real.isBottleneckSpace

/-- The real line $\mathbb{R}$ is a quasi-tree. -/
instance _root_.Real.instIsQuasiTree : IsQuasiTree ℝ :=
  hasBottleneckProperty_zero_real.isQuasiTree

/-- Negative witness: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` is not a bottleneck space. -/
theorem not_isBottleneckSpace_euclideanSpace_fin_two :
    ¬ IsBottleneckSpace (EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ not_isGromovHyperbolic_euclideanSpace_fin_two IsBottleneckSpace.isGromovHyperbolic

/-- Negative witness: for every $\Delta \in \mathbb{R}$, the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` fails Manning's bottleneck property with constant $\Delta$. -/
theorem not_hasBottleneckProperty_euclideanSpace_fin_two (Δ : ℝ) :
    ¬ HasBottleneckProperty Δ (EuclideanSpace ℝ (Fin 2)) :=
  fun h ↦ not_isBottleneckSpace_euclideanSpace_fin_two h.isBottleneckSpace

/-- Negative witness: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` is not a quasi-tree. -/
theorem not_isQuasiTree_euclideanSpace_fin_two :
    ¬ IsQuasiTree (EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ not_isBottleneckSpace_euclideanSpace_fin_two IsQuasiTree.isBottleneckSpace

end Witnesses

end Metric
