module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates

/-!
# Gromov's Equivariant Narrow Filling Disks in Hyperbolic Graphs

This module proves Gromov's equivariant narrow filling-disk extension theorem
(`SimpleGraph.exists_equivariant_narrow_filling`): given a connected $\delta$-hyperbolic graph `X`
with an isometric `G`-action, a Rips scale `d ≥ 2 * (⌊2 * δ⌋₊ + 1)`, an `m`-dimensional abstract
simplicial complex `L` with a free simplicial `G`-action, and a `G`-equivariant vertex map
`φ : W → V`, there exists a continuous `G`-equivariant map
`Φ : L.Realization → (X.ripsComplex d).Realization` extending `φ` on vertices whose support on
every point `x ∈ L.Realization` stays within graph distance `2 * m * ⌊4 * δ⌋₊` of geodesics
connecting `φ a` and `φ b` for vertices `a, b ∈ x.1.support`.

## Main declarations

- `SimpleGraph.exists_equivariant_narrow_filling`: proved under standard Lean axioms, equivariant
  narrow filling-disk
  extension into `(X.ripsComplex d).Realization`, proved via thin triangles, radial-barycenter
  cone extensions of metric-interval nullhomotopies, and equivariant skeletal induction.
-/

@[expose] public section

open Finset Set Topology TauCeti TauCeti.SetLike
open scoped ContinuousMap Topology

namespace SimpleGraph

section NarrowFilling

attribute [local instance] Classical.decEq

variable {V : Type*}

private lemma continuous_standardSimplex_coord {W : Type*} (σ : Finset W) (w : W) :
    Continuous (fun x : AbstractSimplicialComplex.StandardSimplex σ ↦ x.1 w) :=
  (continuous_apply w).comp
    (continuous_induced_dom (f := fun x : AbstractSimplicialComplex.StandardSimplex σ ↦
      (x.1 : W → ℝ)))

private lemma realizationMulAction_val {W G : Type*} [Group G] [MulAction G W]
    {L : AbstractSimplicialComplex W} [L.IsSimplicialAction G] (g : G) (x : L.Realization) :
    let _ : MulAction G L.Realization := AbstractSimplicialComplex.realizationMulAction L G
    (g • x).1 = Finsupp.mapDomain (g • ·) x.1 := by
  let _ : MulAction G L.Realization := AbstractSimplicialComplex.realizationMulAction L G
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val (L.smulSimplicialMap g) x

private lemma support_mapDomain_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (x : α →₀ ℝ) : (Finsupp.mapDomain f x).support = x.support.map ⟨f, hf⟩ := by
  ext b; simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun hb ↦ ?_, fun ⟨a, ha, h⟩ ↦ h ▸ by rwa [Finsupp.mapDomain_apply_of_injective hf]⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hb))
  exact ⟨a, Finsupp.mem_support_iff.mp ha, rfl⟩

private lemma dist_getVert_add_le' {X : SimpleGraph V} (hconn : X.Connected) {u v : V}
    (p : X.Walk u v) (i : ℕ) :
    ∀ k : ℕ, i + k ≤ p.length → X.dist (p.getVert i) (p.getVert (i + k)) ≤ k
  | 0, _ => by simp
  | k + 1, hik => by
    have hadj : X.Adj (p.getVert (i + k)) (p.getVert (i + k + 1)) := p.adj_getVert_succ (by omega)
    have htri := hconn.dist_triangle (u := p.getVert i) (v := p.getVert (i + k))
      (w := p.getVert (i + k + 1))
    have h1 : X.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) = 1 :=
      dist_eq_one_iff_adj.mpr hadj
    have ih := dist_getVert_add_le' hconn p i k (by omega)
    rw [← Nat.add_assoc]; omega

private lemma dist_getVert_eq' {X : SimpleGraph V} (hconn : X.Connected) {u v : V} {p : X.Walk u v}
    (hp : p.length = X.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    X.dist u (p.getVert i) = i ∧ X.dist (p.getVert i) v = p.length - i := by
  have h1 := dist_getVert_add_le' hconn p 0 i (by simpa using hi)
  rw [p.getVert_zero, Nat.zero_add] at h1
  have h2 := dist_getVert_add_le' hconn p i (p.length - i) (by omega)
  rw [Nat.add_sub_of_le hi, p.getVert_length] at h2
  have htri := hconn.dist_triangle (u := u) (v := p.getVert i) (w := v)
  omega

/-- Thin-triangle lemma in a connected `δ`-hyperbolic graph. -/
private lemma exists_geodesic_point_le {X : SimpleGraph V} [hconn : Fact X.Connected] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (a b c p : V)
    (hp : X.dist a p + X.dist p b = X.dist a b) :
    ∃ q : V,
      (X.dist a q + X.dist q c = X.dist a c ∨ X.dist b q + X.dist q c = X.dist b c) ∧
      X.dist p q ≤ ⌊4 * δ⌋₊ := by
  let wv : V → X.WithGraphDist := WithGraphDist.ofVert
  have hside : ∀ (x y z u : V), X.dist x u + X.dist u y = X.dist x y →
      (X.dist x u : ℝ) ≤ Metric.gromovProduct (wv x) (wv y) (wv z) →
      ∃ q : V, X.dist x q + X.dist q z = X.dist x z ∧ X.dist u q ≤ ⌊4 * δ⌋₊ := by
    intro x y z u hu hgp
    have hxz : X.dist x u ≤ X.dist x z := by
      have ht := hconn.out.dist_triangle (u := x) (v := z) (w := y)
      rw [SimpleGraph.dist_comm (u := z) (v := y)] at ht
      have htri : (X.dist x y : ℝ) ≤ X.dist x z + X.dist y z := by exact_mod_cast ht
      rw [Metric.gromovProduct_eq] at hgp
      simp only [wv, dist_withGraphDist, realDist_def] at hgp
      exact (Nat.cast_le (α := ℝ)).mp (by linarith)
    obtain ⟨γ, hγ⟩ := hconn.out.exists_walk_length_eq_dist x z
    let q := γ.getVert (X.dist x u)
    have hq := dist_getVert_eq' hconn.out hγ (i := X.dist x u) (by omega)
    have hq_geod : X.dist x q + X.dist q z = X.dist x z := by dsimp only [q]; omega
    have hgp_uy : Metric.gromovProduct (wv x) (wv u) (wv y) = (X.dist x u : ℝ) := by
      rw [Metric.gromovProduct_eq]; simp only [wv, dist_withGraphDist, realDist_def]
      have : (X.dist x u : ℝ) + X.dist u y = X.dist x y := by exact_mod_cast hu
      linarith
    have hgp_zq : Metric.gromovProduct (wv x) (wv z) (wv q) = (X.dist x u : ℝ) := by
      rw [Metric.gromovProduct_eq]; simp only [wv, dist_withGraphDist, realDist_def]
      rw [SimpleGraph.dist_comm (u := z) (v := q)]
      have h1 : (X.dist x q : ℝ) = X.dist x u := by exact_mod_cast hq.1
      have h2 : (X.dist x q : ℝ) + X.dist q z = X.dist x z := by exact_mod_cast hq_geod
      linarith
    have h1 := hδ.le_gromovProduct (wv x) (wv u) (wv y) (wv z)
    have h2 := hδ.le_gromovProduct (wv x) (wv u) (wv z) (wv q)
    have h3 : (X.dist x u : ℝ) - δ ≤ Metric.gromovProduct (wv x) (wv u) (wv z) := by
      rw [hgp_uy] at h1; exact (sub_le_sub_right (le_min le_rfl hgp) δ).trans h1
    have h4 : (X.dist x u : ℝ) - 2 * δ ≤ Metric.gromovProduct (wv x) (wv u) (wv q) := by
      rw [hgp_zq] at h2
      have hmin : (X.dist x u : ℝ) - δ ≤
          min (Metric.gromovProduct (wv x) (wv u) (wv z)) (X.dist x u : ℝ) :=
        le_min h3 (by linarith [hδ.nonneg])
      linarith
    rw [Metric.gromovProduct_eq] at h4; simp only [wv, dist_withGraphDist, realDist_def] at h4
    have hxq : (X.dist x q : ℝ) = X.dist x u := by exact_mod_cast hq.1
    exact ⟨q, hq_geod, Nat.le_floor (by linarith : (X.dist u q : ℝ) ≤ 4 * δ)⟩
  by_cases hcase : (X.dist a p : ℝ) ≤ Metric.gromovProduct (wv a) (wv b) (wv c)
  · obtain ⟨q, hq, hd⟩ := hside a b c p hp hcase; exact ⟨q, Or.inl hq, hd⟩
  · push Not at hcase
    have hbp : X.dist b p + X.dist p a = X.dist b a := by
      rw [SimpleGraph.dist_comm (u := b) (v := p), SimpleGraph.dist_comm (u := p) (v := a),
        SimpleGraph.dist_comm (u := b) (v := a)]; omega
    have hcase' : (X.dist b p : ℝ) ≤ Metric.gromovProduct (wv b) (wv a) (wv c) := by
      rw [Metric.gromovProduct_eq] at hcase ⊢
      simp only [wv, dist_withGraphDist, realDist_def] at hcase ⊢
      rw [SimpleGraph.dist_comm (u := b) (v := a), SimpleGraph.dist_comm (u := b) (v := p)]
      have : (X.dist a p : ℝ) + X.dist p b = X.dist a b := by exact_mod_cast hp
      linarith
    obtain ⟨q, hq, hd⟩ := hside b a c p hbp hcase'; exact ⟨q, Or.inr hq, hd⟩

private lemma metricInterval_dist_geodesic_le {X : SimpleGraph V} [hconn : Fact X.Connected]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {W : Type*} (φ : W → V)
    {σ : Finset W} {u₀ : W} (hu₀ : u₀ ∈ σ) {S : Finset V} {r : ℕ}
    (hS : ∀ y ∈ S, ∃ a ∈ σ, ∃ b ∈ σ, ∃ q : V,
      X.dist (φ a) q + X.dist q (φ b) = X.dist (φ a) (φ b) ∧ X.dist y q ≤ r)
    {w : V} (hw : w ∈ metricInterval X (φ u₀) S) :
    ∃ a ∈ σ, ∃ b ∈ σ, ∃ q' : V,
      X.dist (φ a) q' + X.dist q' (φ b) = X.dist (φ a) (φ b) ∧
      X.dist w q' ≤ r + 2 * ⌊4 * δ⌋₊ := by
  obtain ⟨y, hyS, hwy⟩ := hw
  obtain ⟨a, ha, b, hb, q, hq_geod, hyq⟩ := hS y hyS
  obtain ⟨p, hp_or, hwp⟩ := exists_geodesic_point_le hδ (φ u₀) y q w hwy
  rcases hp_or with hp1 | hp2
  · obtain ⟨q', hq'_or, hpq'⟩ := exists_geodesic_point_le hδ (φ u₀) q (φ a) p hp1
    have hwq' : X.dist w q' ≤ r + 2 * ⌊4 * δ⌋₊ := by
      have ht := hconn.out.dist_triangle (u := w) (v := p) (w := q'); omega
    rcases hq'_or with h1 | h2
    · exact ⟨u₀, hu₀, a, ha, q', h1, hwq'⟩
    · have hq'_ab : X.dist (φ a) q' + X.dist q' (φ b) = X.dist (φ a) (φ b) := by
        have ht1 := hconn.out.dist_triangle (u := φ a) (v := q') (w := φ b)
        have ht2 := hconn.out.dist_triangle (u := q') (v := q) (w := φ b)
        rw [SimpleGraph.dist_comm (u := q) (v := q'), SimpleGraph.dist_comm (u := q') (v := φ a),
          SimpleGraph.dist_comm (u := q) (v := φ a)] at h2
        omega
      exact ⟨a, ha, b, hb, q', hq'_ab, hwq'⟩
  · have hwq : X.dist w q ≤ r + 2 * ⌊4 * δ⌋₊ := by
      have ht := hconn.out.dist_triangle (u := w) (v := p) (w := q); omega
    exact ⟨a, ha, b, hb, q, hq_geod, hwq⟩

/-- Straight-line path along a `1`-simplex `{p, q}` in an abstract simplicial complex `K`. -/
private noncomputable def edgePath {W : Type*} (K : AbstractSimplicialComplex W) {p q : W}
    (hpq : ({p, q} : Finset W) ∈ K) : _root_.Path (K.vertex p) (K.vertex q) := by
  let g : unitInterval → AbstractSimplicialComplex.StandardSimplex ({p, q} : Finset W) :=
    fun t ↦ ⟨(1 - (t : ℝ)) • Finsupp.single p (1 : ℝ) + (t : ℝ) • Finsupp.single q (1 : ℝ), by
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun w ↦ ?_, ?_, fun w hw ↦ ?_⟩
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        split_ifs <;> linarith [t.2.1, t.2.2]
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
        simp
      · rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h))]
          exact Finset.mem_insert_self p {q}
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h))]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩
  have hg : Continuous g := by
    apply continuous_induced_rng.mpr; apply continuous_pi; intro w
    have hc : Continuous (fun t : unitInterval ↦
        (1 - (t : ℝ)) * (Finsupp.single p (1 : ℝ) w) + (t : ℝ) * (Finsupp.single q (1 : ℝ) w)) := by
      fun_prop
    exact hc.congr fun t ↦ by
      simp only [Function.comp_apply, g, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨⟨fun t ↦ AbstractSimplicialComplex.faceInclusion K ⟨{p, q}, hpq⟩ (g t),
    (AbstractSimplicialComplex.continuous_faceInclusion _ _).comp hg⟩,
    Subtype.ext (by simp [g, AbstractSimplicialComplex.vertex_val]),
    Subtype.ext (by simp [g, AbstractSimplicialComplex.vertex_val])⟩

private lemma support_edgePath_subset {W : Type*} (K : AbstractSimplicialComplex W) {p q : W}
    (hpq : ({p, q} : Finset W) ∈ K) (t : unitInterval) :
    (edgePath K hpq t).1.support ⊆ ({p, q} : Finset W) := by
  intro w hw
  have hval : (edgePath K hpq t).1 =
      (1 - (t : ℝ)) • Finsupp.single p (1 : ℝ) + (t : ℝ) • Finsupp.single q (1 : ℝ) :=
    AbstractSimplicialComplex.faceInclusion_val _ _ _
  rw [hval] at hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h))]
    exact Finset.mem_insert_self p {q}
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h))]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)

private lemma mem_ripsComplex_pair_of_adj {X : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) {u v : V}
    (hadj : X.Adj u v) : ({u, v} : Finset V) ∈ X.ripsComplex d := by
  rw [mem_ripsComplex_iff]
  refine ⟨Finset.insert_nonempty u {v}, fun a ha b hb ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨Reachable.refl _, by simp⟩
  · exact ⟨hadj.reachable, by rw [dist_eq_one_iff_adj.mpr hadj]; exact hd⟩
  · exact ⟨hadj.symm.reachable, by rw [dist_eq_one_iff_adj.mpr hadj.symm]; exact hd⟩
  · exact ⟨Reachable.refl _, by simp⟩

/-- Path in `(X.ripsComplex d).Realization` following a graph walk `p : X.Walk u v`. -/
private noncomputable def ripsWalkPath {X : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) :
    ∀ {u v : V}, X.Walk u v → _root_.Path ((X.ripsComplex d).vertex u) ((X.ripsComplex d).vertex v)
  | _, _, .nil => _root_.Path.refl _
  | _, _, .cons hadj q =>
      (edgePath (X.ripsComplex d) (mem_ripsComplex_pair_of_adj hd hadj)).trans (ripsWalkPath hd q)

private lemma support_ripsWalkPath_subset {X : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) :
    ∀ {u v : V} (p : X.Walk u v) (t : unitInterval) (w : V),
      w ∈ (ripsWalkPath hd p t).1.support → w ∈ p.support
  | u, _, .nil, _, w, hw => by
    have : w = u := by simpa [ripsWalkPath, AbstractSimplicialComplex.vertex_val] using hw
    simp [this]
  | u, _, .cons hadj q, t, w, hw => by
    change w ∈ ((edgePath (X.ripsComplex d) (mem_ripsComplex_pair_of_adj hd hadj)).trans
      (ripsWalkPath hd q) t).1.support at hw
    rw [_root_.Path.trans_apply] at hw
    split_ifs at hw
    · have hsub := support_edgePath_subset (X.ripsComplex d)
        (mem_ripsComplex_pair_of_adj hd hadj) _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with rfl | rfl
      · exact SimpleGraph.Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)
    · exact List.mem_cons_of_mem _ (support_ripsWalkPath_subset hd q _ w hw)

/-- Radial-barycenter cone extension: any nullhomotopic continuous map on `∂Δ(σ)` (`2 ≤ σ.card`)
extends continuously to `StandardSimplex σ` with range inside `Set.range H`. -/
private lemma exists_extension_standardSimplex_of_nullhomotopic {W : Type*} {σ : Finset W}
    (hcard : 2 ≤ σ.card) {Z : Type*} [TopologicalSpace Z]
    {f : C({x : AbstractSimplicialComplex.StandardSimplex σ // x.1.support ≠ σ}, Z)} {c : Z}
    (H : f.Homotopy (ContinuousMap.const _ c)) :
    ∃ F : C(AbstractSimplicialComplex.StandardSimplex σ, Z),
      (∀ x : {x : AbstractSimplicialComplex.StandardSimplex σ // x.1.support ≠ σ}, F x.1 = f x) ∧
      ∀ x : AbstractSimplicialComplex.StandardSimplex σ, F x ∈ Set.range H := by
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_pos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr (by omega)
  let mFun (x : AbstractSimplicialComplex.StandardSimplex σ) : ℝ := σ.inf' hne (fun w ↦ x.1 w)
  have hm_nonneg : ∀ x, 0 ≤ mFun x := fun x ↦
    Finset.le_inf' hne _ fun w _ ↦ AbstractSimplicialComplex.StandardSimplex.nonneg x w
  have hm_le : ∀ x (w : W), w ∈ σ → mFun x ≤ x.1 w := fun x w hw ↦
    Finset.inf'_le (fun w ↦ x.1 w) hw
  have hm_exists : ∀ x, ∃ w ∈ σ, x.1 w = mFun x := fun x ↦ by
    obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hne (fun w ↦ x.1 w); exact ⟨w, hw, heq.symm⟩
  have hsum_σ : ∀ x : AbstractSimplicialComplex.StandardSimplex σ, ∑ w ∈ σ, x.1 w = 1 := fun x ↦ by
    have hs := AbstractSimplicialComplex.StandardSimplex.sum_eq_one x
    rwa [Finsupp.sum_of_support_subset _
      (AbstractSimplicialComplex.StandardSimplex.support_subset x) _ (fun _ _ ↦ rfl)] at hs
  have htm_le : ∀ x, (σ.card : ℝ) * mFun x ≤ 1 := fun x ↦ by
    calc (σ.card : ℝ) * mFun x = ∑ _w ∈ σ, mFun x := by simp
      _ ≤ ∑ w ∈ σ, x.1 w := Finset.sum_le_sum fun w hw ↦ hm_le x w hw
      _ = 1 := hsum_σ x
  have hm_eq_zero_iff : ∀ x : AbstractSimplicialComplex.StandardSimplex σ,
      mFun x = 0 ↔ x.1.support ≠ σ := fun x ↦ by
    refine ⟨fun h0 hsupp ↦ ?_, fun hne_supp ↦ ?_⟩
    · obtain ⟨w, hw, hxw⟩ := hm_exists x
      exact (Finsupp.mem_support_iff.mp (hsupp.symm ▸ hw)) (hxw.trans h0)
    · obtain ⟨w, hwσ, hwn⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨AbstractSimplicialComplex.StandardSimplex.support_subset x, hne_supp⟩)
      exact le_antisymm ((hm_le x w hwσ).trans (Finsupp.notMem_support_iff.mp hwn).le) (hm_nonneg x)
  let tVal (x : AbstractSimplicialComplex.StandardSimplex σ) : unitInterval :=
    ⟨(σ.card : ℝ) * mFun x, mul_nonneg hcard_pos.le (hm_nonneg x), htm_le x⟩
  have hcont_m : Continuous mFun := by
    suffices h : ∀ (s : Finset W) (hs : s.Nonempty),
        Continuous (fun x : AbstractSimplicialComplex.StandardSimplex σ ↦
          s.inf' hs (fun w ↦ x.1 w)) from h σ hne
    intro s; induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hne_s
      · simpa using continuous_standardSimplex_coord σ a
      · have heq : (fun x : AbstractSimplicialComplex.StandardSimplex σ ↦
            (insert a s).inf' hs (fun w ↦ x.1 w)) =
            fun x ↦ min (x.1 a) (s.inf' hne_s (fun w ↦ x.1 w)) :=
          funext fun x ↦ Finset.inf'_insert hne_s _
        rw [heq]; exact (continuous_standardSimplex_coord σ a).min (ih hne_s)
  have hcont_t : Continuous tVal := Continuous.subtype_mk (continuous_const.mul hcont_m) _
  let rFinsupp (x : AbstractSimplicialComplex.StandardSimplex σ) : W →₀ ℝ :=
    Finsupp.onFinset σ (fun w ↦ if w ∈ σ then (x.1 w - mFun x) / (1 - (tVal x : ℝ)) else 0)
      (fun w hw ↦ by by_contra h; simp [h] at hw)
  have hr_mem : ∀ x : AbstractSimplicialComplex.StandardSimplex σ, (tVal x : ℝ) < 1 →
      rFinsupp x ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (W →₀ ℝ)) ∧
      (rFinsupp x).support ≠ σ := fun x hlt ↦ by
    have hden : 0 < 1 - (tVal x : ℝ) := sub_pos.mpr hlt
    have hsupp_r : (rFinsupp x).support ⊆ σ := fun w hw ↦ by
      by_contra h; simp [rFinsupp, h] at hw
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun w ↦ ?_, ?_, hsupp_r⟩
      · simp only [rFinsupp, Finsupp.onFinset_apply]
        split_ifs with hw
        · exact div_nonneg (sub_nonneg.mpr (hm_le x w hw)) hden.le
        · exact le_rfl
      · rw [Finsupp.sum_of_support_subset (rFinsupp x) hsupp_r _ (fun _ _ ↦ rfl)]
        have hcalc : ∑ w ∈ σ, rFinsupp x w =
            (∑ w ∈ σ, (x.1 w - mFun x)) / (1 - (tVal x : ℝ)) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun w hw ↦ by simp [rFinsupp, hw]
        rw [hcalc, Finset.sum_sub_distrib, hsum_σ x, Finset.sum_const, nsmul_eq_mul]
        exact div_self hden.ne'
    · obtain ⟨w, hwσ, hxw⟩ := hm_exists x
      intro heq
      have hmem : w ∈ (rFinsupp x).support := heq.symm ▸ hwσ
      simp [rFinsupp, hwσ, hxw] at hmem
  let bd := {x : AbstractSimplicialComplex.StandardSimplex σ // x.1.support ≠ σ}
  have hclosed_bd :
      IsClosed {x : AbstractSimplicialComplex.StandardSimplex σ | x.1.support ≠ σ} := by
    rw [show {x : AbstractSimplicialComplex.StandardSimplex σ | x.1.support ≠ σ} = mFun ⁻¹' {0}
      from Set.ext fun x ↦ (hm_eq_zero_iff x).symm]
    exact isClosed_singleton.preimage hcont_m
  have _ : CompactSpace bd := isCompact_iff_compactSpace.mp hclosed_bd.isCompact
  let Ffun (x : AbstractSimplicialComplex.StandardSimplex σ) : Z :=
    if h : (tVal x : ℝ) < 1 then H (tVal x, ⟨⟨rFinsupp x, (hr_mem x h).1⟩, (hr_mem x h).2⟩) else c
  have hFfun_pos : ∀ (x : AbstractSimplicialComplex.StandardSimplex σ) (hlt : (tVal x : ℝ) < 1),
      Ffun x = H (tVal x, ⟨⟨rFinsupp x, (hr_mem x hlt).1⟩, (hr_mem x hlt).2⟩) := fun x hlt ↦ by
    dsimp only [Ffun]; split_ifs; rfl
  have hFfun_neg : ∀ (x : AbstractSimplicialComplex.StandardSimplex σ),
      ¬ (tVal x : ℝ) < 1 → Ffun x = c := fun x hlt ↦ by
    dsimp only [Ffun]; split_ifs; rfl
  have hbd_eq : ∀ x : bd, Ffun x.1 = f x := fun x ↦ by
    have hm0 : mFun x.1 = 0 := (hm_eq_zero_iff x.1).mpr x.2
    have ht0 : (tVal x.1 : ℝ) = 0 := by simp [tVal, hm0]
    have hlt : (tVal x.1 : ℝ) < 1 := by linarith
    have ht_eq : tVal x.1 = 0 := Subtype.ext ht0
    have hr_eq : (⟨⟨rFinsupp x.1, (hr_mem x.1 hlt).1⟩, (hr_mem x.1 hlt).2⟩ : bd) = x := by
      refine Subtype.ext (Subtype.ext (Finsupp.ext fun w ↦ ?_))
      simp only [rFinsupp, Finsupp.onFinset_apply, hm0, ht0, sub_zero, div_one]
      split_ifs with hw
      · rfl
      · exact (Finsupp.notMem_support_iff.mp fun h ↦
          hw (AbstractSimplicialComplex.StandardSimplex.support_subset x.1 h)).symm
    rw [hFfun_pos x.1 hlt, ht_eq, hr_eq, ContinuousMap.Homotopy.apply_zero]
  have hcont_F : Continuous Ffun := by
    rw [continuous_iff_continuousAt]; intro x₀
    by_cases hlt : (tVal x₀ : ℝ) < 1
    · let U := {x : AbstractSimplicialComplex.StandardSimplex σ | (tVal x : ℝ) < 1}
      have hU_open : IsOpen U :=
        isOpen_lt (continuous_subtype_val.comp hcont_t) continuous_const
      have hr_cont : Continuous (fun x : U ↦
          (⟨⟨rFinsupp x.1, (hr_mem x.1 x.2).1⟩, (hr_mem x.1 x.2).2⟩ : bd)) := by
        refine Continuous.subtype_mk (continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)) _
        change Continuous (fun x : U ↦ rFinsupp x.1 w)
        by_cases hw : w ∈ σ
        · have h1 : Continuous (fun x : U ↦ x.1.1 w) :=
            (continuous_standardSimplex_coord σ w).comp continuous_subtype_val
          have h2 : Continuous (fun x : U ↦ mFun x.1) := hcont_m.comp continuous_subtype_val
          have h3 : Continuous (fun x : U ↦ 1 - (tVal x.1 : ℝ)) :=
            continuous_const.sub ((continuous_subtype_val.comp hcont_t).comp continuous_subtype_val)
          exact ((h1.sub h2).div h3 fun x ↦ (sub_pos.mpr x.2).ne').congr fun x ↦ by
            simp [rFinsupp, hw]
        · exact (continuous_const (y := (0 : ℝ))).congr fun x ↦ by simp [rFinsupp, hw]
      have hcomp_cont : Continuous (fun x : U ↦
          H (tVal x.1, ⟨⟨rFinsupp x.1, (hr_mem x.1 x.2).1⟩, (hr_mem x.1 x.2).2⟩)) :=
        H.continuous.comp ((hcont_t.comp continuous_subtype_val).prodMk hr_cont)
      have hOn : ContinuousOn Ffun U :=
        (continuousOn_iff_continuous_domRestrict (f := Ffun)).mpr
          (hcomp_cont.congr fun x ↦ (hFfun_pos x.1 x.2).symm)
      exact hOn.continuousAt (hU_open.mem_nhds hlt)
    · have ht1 : tVal x₀ = 1 := Subtype.ext (le_antisymm (tVal x₀).2.2 (not_lt.mp hlt))
      rw [ContinuousAt, hFfun_neg x₀ hlt, tendsto_nhds]
      intro W hW hcW
      have hsub : ({1} : Set unitInterval) ×ˢ (Set.univ : Set bd) ⊆ H ⁻¹' W := by
        rintro ⟨t, y⟩ ⟨ht, _⟩
        dsimp only at ht
        rw [Set.mem_singleton_iff.mp ht, Set.mem_preimage, ContinuousMap.Homotopy.apply_one]
        exact hcW
      obtain ⟨V₁, V₂, hV₁, _, h1V₁, hV₂, hprod⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ (hW.preimage H.continuous) hsub
      filter_upwards [(hV₁.preimage hcont_t).mem_nhds
        (by simpa [ht1] using h1V₁ (Set.mem_singleton 1))] with x hx
      change Ffun x ∈ W
      by_cases hlt' : (tVal x : ℝ) < 1
      · rw [hFfun_pos x hlt']; exact hprod ⟨hx, hV₂ (Set.mem_univ _)⟩
      · rw [hFfun_neg x hlt']; exact hcW
  have hrange : ∀ x, Ffun x ∈ Set.range H := fun x ↦ by
    by_cases hlt : (tVal x : ℝ) < 1
    · exact ⟨(tVal x, ⟨⟨rFinsupp x, (hr_mem x hlt).1⟩, (hr_mem x hlt).2⟩), (hFfun_pos x hlt).symm⟩
    · obtain ⟨w, hw⟩ := hne
      have hne_w : ({w} : Finset W) ≠ σ := fun heq ↦ by
        have : σ.card = 1 := by rw [← heq, Finset.card_singleton]
        omega
      let y₀ : bd := ⟨⟨Finsupp.single w (1 : ℝ), subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw))⟩, by
        simpa [Finsupp.support_single w one_ne_zero] using hne_w⟩
      exact ⟨(1, y₀), (H.apply_one y₀).trans (hFfun_neg x hlt).symm⟩
  exact ⟨⟨Ffun, hcont_F⟩, hbd_eq, hrange⟩

/-- Coordinate shift `g • x` on `StandardSimplex`. -/
private noncomputable def smulStandardSimplex {G W : Type*} [Group G] [MulAction G W] (g : G)
    (σ : Finset W) (x : AbstractSimplicialComplex.StandardSimplex σ) :
    AbstractSimplicialComplex.StandardSimplex (σ.map ⟨(g • ·), MulAction.injective g⟩) := by
  refine ⟨Finsupp.mapDomain (g • ·) x.1, ?_⟩
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  refine ⟨fun w ↦ ?_, ?_, ?_⟩
  · have h := Finsupp.mapDomain_apply_of_injective (MulAction.injective g) x.1 (g⁻¹ • w)
    rw [smul_inv_smul] at h; rw [h]
    exact AbstractSimplicialComplex.StandardSimplex.nonneg x (g⁻¹ • w)
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact AbstractSimplicialComplex.StandardSimplex.sum_eq_one x
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    exact Finset.mem_map.mpr ⟨u, AbstractSimplicialComplex.StandardSimplex.support_subset x hu, rfl⟩

/-- Boundary point of `StandardSimplex σ` (`σ ∈ L`, `σ.card = k + 2`) viewed in
`(L.skeleton k).Realization`. -/
private noncomputable def toSkeletonOfNe {W : Type*} {L : AbstractSimplicialComplex W} {k : ℕ}
    {σ : Finset W} (hσ : σ ∈ L) (hc : σ.card = k + 2)
    (x : AbstractSimplicialComplex.StandardSimplex σ) (hne : x.1.support ≠ σ) :
    (L.skeleton k).Realization :=
  ⟨x.1, TauCeti.mem_standardGeometricComplex_space_iff.mpr
    ⟨AbstractSimplicialComplex.StandardSimplex.nonneg x,
      AbstractSimplicialComplex.StandardSimplex.sum_eq_one x,
      AbstractSimplicialComplex.mem_skeleton.mpr
        ⟨L.isRelLowerSet_faces.mem_of_le hσ
          (AbstractSimplicialComplex.StandardSimplex.support_subset x)
          (Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
            have := AbstractSimplicialComplex.StandardSimplex.sum_eq_one x; simp [h0] at this),
          by
            have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨AbstractSimplicialComplex.StandardSimplex.support_subset x, hne⟩)
            omega⟩⟩⟩

/-- Equivariant skeletal extension step from `L.skeleton k` to `L.skeleton (k + 1)`. -/
private lemma exists_equivariant_skeleton_step {G W : Type*} [Group G] [MulAction G W]
    (L : AbstractSimplicialComplex W) [L.IsFreeSimplicialAction G]
    {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
    (k : ℕ) (Φk : C((L.skeleton k).Realization, Z))
    (hΦk_eq : let _ : MulAction G (L.skeleton k).Realization :=
        AbstractSimplicialComplex.realizationMulAction (L.skeleton k) G
      ∀ (g : G) (x : (L.skeleton k).Realization), Φk (g • x) = g • Φk x)
    (P : Finset W → Z → Prop)
    (hP_equiv : ∀ (g : G) (σ : Finset W) (z : Z),
      P σ z → P (σ.map ⟨(g • ·), MulAction.injective g⟩) (g • z))
    (hexP : ∀ (σ : Finset W) (hσ : σ ∈ L) (hc : σ.card = k + 2),
      ∃ F : C(AbstractSimplicialComplex.StandardSimplex σ, Z),
        (∀ (x : AbstractSimplicialComplex.StandardSimplex σ) (hne : x.1.support ≠ σ),
          F x = Φk (toSkeletonOfNe hσ hc x hne)) ∧
        ∀ x : AbstractSimplicialComplex.StandardSimplex σ, P σ (F x)) :
    let _ : MulAction G (L.skeleton (k + 1)).Realization :=
      AbstractSimplicialComplex.realizationMulAction (L.skeleton (k + 1)) G
    ∃ Φ : C((L.skeleton (k + 1)).Realization, Z),
      (∀ x : (L.skeleton k).Realization,
        Φ (AbstractSimplicialComplex.realizationMap (L.skeleton_mono le_rfl (Nat.le_succ k)) x) =
          Φk x) ∧
      (∀ (g : G) (x : (L.skeleton (k + 1)).Realization), Φ (g • x) = g • Φ x) ∧
      (∀ x : (L.skeleton (k + 1)).Realization, x.1.support.card = k + 2 → P x.1.support (Φ x)) := by
  let _ : MulAction G (L.skeleton k).Realization :=
    AbstractSimplicialComplex.realizationMulAction (L.skeleton k) G
  let _ : MulAction G (L.skeleton (k + 1)).Realization :=
    AbstractSimplicialComplex.realizationMulAction (L.skeleton (k + 1)) G
  let _ : MulAction G (Face L) := AbstractSimplicialComplex.faceMulAction L G
  let rep (σ : Face L) : Face L := (Quotient.mk (MulAction.orbitRel G (Face L)) σ).out
  have hrep_rel : ∀ σ : Face L, ∃ g : G, g • rep σ = σ := fun σ ↦ by
    obtain ⟨g, hg⟩ :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G (Face L)) σ))
    change g • σ = rep σ at hg
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  let gOf (σ : Face L) : G := (hrep_rel σ).choose
  have hgOf : ∀ σ : Face L, gOf σ • rep σ = σ := fun σ ↦ (hrep_rel σ).choose_spec
  have hgOf_unique : ∀ (σ : Face L) (h : G), h • rep σ = σ → h = gOf σ := fun σ h hh ↦ by
    have hstab : ((gOf σ)⁻¹ * h) • rep σ = rep σ := by
      rw [mul_smul, hh]; exact inv_smul_eq_iff.mpr (hgOf σ).symm
    have h1 := AbstractSimplicialComplex.IsFreeSimplicialAction.eq_one_of_smul_face_eq (rep σ).2
      (congrArg Subtype.val hstab)
    calc h = gOf σ * ((gOf σ)⁻¹ * h) := by group
      _ = gOf σ := by rw [h1, mul_one]
  have hrep_smul : ∀ (h : G) (σ : Face L), rep (h • σ) = rep σ := fun h σ ↦
    congrArg Quotient.out (Quotient.sound (s := MulAction.orbitRel G (Face L)) ⟨h, rfl⟩)
  have hgOf_smul : ∀ (h : G) (σ : Face L), gOf (h • σ) = h * gOf σ := fun h σ ↦
    (hgOf_unique (h • σ) (h * gOf σ) (by rw [hrep_smul, mul_smul, hgOf])).symm
  have hrep_card : ∀ σ : Face L, (rep σ).1.card = σ.1.card := fun σ ↦ by
    have h := congrArg (fun τ : Face L ↦ τ.1.card) (hgOf σ)
    change ((rep σ).1.map ⟨(gOf σ • ·), MulAction.injective _⟩).card = σ.1.card at h
    simpa [Finset.card_map] using h
  let F_rep (τ : Face L) (hc : τ.1.card = k + 2) :
      C(AbstractSimplicialComplex.StandardSimplex τ.1, Z) := (hexP τ.1 τ.2 hc).choose
  have hF_rep_bd : ∀ (τ : Face L) (hc : τ.1.card = k + 2)
      (x : AbstractSimplicialComplex.StandardSimplex τ.1) (hne : x.1.support ≠ τ.1),
      F_rep τ hc x = Φk (toSkeletonOfNe τ.2 hc x hne) := fun τ hc ↦ (hexP τ.1 τ.2 hc).choose_spec.1
  have hF_rep_P : ∀ (τ : Face L) (hc : τ.1.card = k + 2)
      (x : AbstractSimplicialComplex.StandardSimplex τ.1), P τ.1 (F_rep τ hc x) :=
    fun τ hc ↦ (hexP τ.1 τ.2 hc).choose_spec.2
  let pullPoint (σ : Face L) (x : AbstractSimplicialComplex.StandardSimplex σ.1) :
      AbstractSimplicialComplex.StandardSimplex (rep σ).1 :=
    ⟨(smulStandardSimplex (gOf σ)⁻¹ σ.1 x).1, by
      have heq : σ.1.map ⟨((gOf σ)⁻¹ • ·), MulAction.injective _⟩ = (rep σ).1 := by
        have h := congrArg Subtype.val (hgOf σ)
        change ((rep σ).1.map ⟨(gOf σ • ·), MulAction.injective _⟩) = σ.1 at h
        rw [← h, Finset.map_map]; ext w; simp
      rw [← heq]; exact (smulStandardSimplex (gOf σ)⁻¹ σ.1 x).2⟩
  have hcont_pull : ∀ σ : Face L, Continuous (pullPoint σ) := fun σ ↦ by
    apply continuous_induced_rng.mpr; apply continuous_pi; intro w
    exact (continuous_standardSimplex_coord σ.1 (gOf σ • w)).congr fun x ↦ by
      change x.1 (gOf σ • w) = Finsupp.mapDomain ((gOf σ)⁻¹ • ·) x.1 w
      have h := Finsupp.mapDomain_apply_of_injective (MulAction.injective (gOf σ)⁻¹) x.1 (gOf σ • w)
      simpa [inv_smul_smul] using h.symm
  let topVal (σ : Face L) (hc : σ.1.card = k + 2)
      (x : AbstractSimplicialComplex.StandardSimplex σ.1) : Z :=
    gOf σ • F_rep (rep σ) ((hrep_card σ).trans hc) (pullPoint σ x)
  have htop_congr : ∀ {σ₁ σ₂ : Face L} (h : σ₁ = σ₂) (hc₁ : σ₁.1.card = k + 2)
      (hc₂ : σ₂.1.card = k + 2) (a : AbstractSimplicialComplex.StandardSimplex σ₁.1)
      (b : AbstractSimplicialComplex.StandardSimplex σ₂.1),
      a.1 = b.1 → topVal σ₁ hc₁ a = topVal σ₂ hc₂ b := by
    rintro σ₁ _ rfl hc₁ _ a b hab; exact congrArg (topVal σ₁ hc₁) (Subtype.ext hab)
  let toSkelLe (x : (L.skeleton (k + 1)).Realization) (h : x.1.support.card ≤ k + 1) :
      (L.skeleton k).Realization :=
    ⟨x.1, TauCeti.mem_standardGeometricComplex_space_iff.mpr
      ⟨(TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).1,
        (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.1,
        AbstractSimplicialComplex.mem_skeleton.mpr
          ⟨L.skeleton_le (k + 1) (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2, h⟩⟩⟩
  have mem_self_simplex : ∀ (x : (L.skeleton (k + 1)).Realization),
      x.1 ∈ convexHull ℝ
        (x.1.support.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (W →₀ ℝ)) := fun x ↦ by
    have h := AbstractSimplicialComplex.mem_convexHull_carrier (L.skeleton (k + 1)) x
    rwa [AbstractSimplicialComplex.carrier_val] at h
  have hface_card : ∀ (x : (L.skeleton (k + 1)).Realization),
      ¬ x.1.support.card ≤ k + 1 → x.1.support.card = k + 2 := fun x hnot ↦ by
    have hle := (AbstractSimplicialComplex.mem_skeleton.mp
      (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2).2
    omega
  let Φfun (x : (L.skeleton (k + 1)).Realization) : Z :=
    if h : x.1.support.card ≤ k + 1 then Φk (toSkelLe x h)
    else topVal ⟨x.1.support,
        L.skeleton_le (k + 1) (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2⟩
      (hface_card x h) ⟨x.1, mem_self_simplex x⟩
  have hΦfun_pos : ∀ (x : (L.skeleton (k + 1)).Realization) (h : x.1.support.card ≤ k + 1),
      Φfun x = Φk (toSkelLe x h) := fun x h ↦ by dsimp only [Φfun]; split_ifs; rfl
  have hΦfun_neg : ∀ (x : (L.skeleton (k + 1)).Realization) (h : ¬ x.1.support.card ≤ k + 1),
      Φfun x = topVal ⟨x.1.support,
          L.skeleton_le (k + 1) (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2⟩
        (hface_card x h) ⟨x.1, mem_self_simplex x⟩ := fun x h ↦ by
    dsimp only [Φfun]; split_ifs; rfl
  have hface_top : ∀ (τ : Face L) (hc : τ.1.card = k + 2)
      (x : AbstractSimplicialComplex.StandardSimplex τ.1),
      Φfun (AbstractSimplicialComplex.faceInclusion (L.skeleton (k + 1))
        ⟨τ.1, AbstractSimplicialComplex.mem_skeleton.mpr ⟨τ.2, by omega⟩⟩ x) =
      topVal τ hc x := by
    intro τ hc x
    set fx := AbstractSimplicialComplex.faceInclusion (L.skeleton (k + 1))
      ⟨τ.1, AbstractSimplicialComplex.mem_skeleton.mpr ⟨τ.2, by omega⟩⟩ x
    have hfx_val : fx.1 = x.1 := AbstractSimplicialComplex.faceInclusion_val _ _ _
    by_cases hle : fx.1.support.card ≤ k + 1
    · rw [hΦfun_pos fx hle]
      have hne_rep : (pullPoint τ x).1.support ≠ (rep τ).1 := fun heq ↦ by
        have hcard1 : (pullPoint τ x).1.support.card = x.1.support.card := by
          change (Finsupp.mapDomain ((gOf τ)⁻¹ • ·) x.1).support.card = x.1.support.card
          rw [support_mapDomain_injective (MulAction.injective _), Finset.card_map]
        have hcard2 : (rep τ).1.card = k + 2 := (hrep_card τ).trans hc
        rw [heq, hcard2, ← hfx_val] at hcard1; omega
      dsimp only [topVal]
      rw [hF_rep_bd (rep τ) ((hrep_card τ).trans hc) (pullPoint τ x) hne_rep, ← hΦk_eq (gOf τ)]
      congr 1; apply Subtype.ext
      rw [realizationMulAction_val]
      change fx.1 = Finsupp.mapDomain (gOf τ • ·) (Finsupp.mapDomain ((gOf τ)⁻¹ • ·) x.1)
      rw [← Finsupp.mapDomain_comp, show ((gOf τ • ·) ∘ ((gOf τ)⁻¹ • ·) : W → W) = id from
        funext fun w ↦ by simp, Finsupp.mapDomain_id, hfx_val]
    · rw [hΦfun_neg fx hle]
      have hsupp_eq : fx.1.support = τ.1 :=
        Finset.eq_of_subset_of_card_le
          (hfx_val ▸ AbstractSimplicialComplex.StandardSimplex.support_subset x) (by omega)
      exact htop_congr (Subtype.ext hsupp_eq) (hface_card fx hle) hc _ x hfx_val
  have hcont_Φ : Continuous Φfun := by
    rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]; intro σ
    obtain ⟨hσL, hσ_card⟩ := AbstractSimplicialComplex.mem_skeleton.mp σ.2
    by_cases hle : σ.1.card ≤ k + 1
    · let τk : Face (L.skeleton k) := ⟨σ.1, AbstractSimplicialComplex.mem_skeleton.mpr ⟨hσL, hle⟩⟩
      have hcont_lo : Continuous (Φk ∘ AbstractSimplicialComplex.faceInclusion (L.skeleton k) τk) :=
        Φk.continuous.comp (AbstractSimplicialComplex.continuous_faceInclusion (L.skeleton k) τk)
      exact hcont_lo.congr fun x ↦ by
        have hxcard :
            (AbstractSimplicialComplex.faceInclusion (L.skeleton (k + 1)) σ x).1.support.card ≤
              k + 1 := by
          rw [AbstractSimplicialComplex.faceInclusion_val]
          exact (Finset.card_le_card
            (AbstractSimplicialComplex.StandardSimplex.support_subset x)).trans hle
        change Φk (AbstractSimplicialComplex.faceInclusion (L.skeleton k) τk x) =
          Φfun (AbstractSimplicialComplex.faceInclusion (L.skeleton (k + 1)) σ x)
        rw [hΦfun_pos _ hxcard]
        congr 1; apply Subtype.ext
        change (AbstractSimplicialComplex.faceInclusion (L.skeleton k) τk x).1 =
          (AbstractSimplicialComplex.faceInclusion (L.skeleton (k + 1)) σ x).1
        rw [AbstractSimplicialComplex.faceInclusion_val,
          AbstractSimplicialComplex.faceInclusion_val]
    · have hc : σ.1.card = k + 2 := by omega
      have hcont_top : Continuous (topVal ⟨σ.1, hσL⟩ hc) :=
        (continuous_const_smul _).comp ((F_rep _ _).continuous.comp (hcont_pull _))
      exact hcont_top.congr fun x ↦ (hface_top ⟨σ.1, hσL⟩ hc x).symm
  refine ⟨⟨Φfun, hcont_Φ⟩, ?_, ?_, ?_⟩
  · intro x
    have hle : (AbstractSimplicialComplex.realizationMap
        (L.skeleton_mono le_rfl (Nat.le_succ k)) x).1.support.card ≤ k + 1 := by
      rw [AbstractSimplicialComplex.realizationMap_val]
      exact (AbstractSimplicialComplex.mem_skeleton.mp
        (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2).2
    change Φfun _ = Φk x
    rw [hΦfun_pos _ hle]
    congr 1; exact Subtype.ext (AbstractSimplicialComplex.realizationMap_val _ _)
  · intro h x
    have hsupp_smul : (h • x).1.support = x.1.support.map ⟨(h • ·), MulAction.injective h⟩ := by
      rw [realizationMulAction_val]; exact support_mapDomain_injective (MulAction.injective h) x.1
    have hcard_smul : (h • x).1.support.card = x.1.support.card := by
      rw [hsupp_smul, Finset.card_map]
    by_cases hle : x.1.support.card ≤ k + 1
    · have hle' : (h • x).1.support.card ≤ k + 1 := hcard_smul ▸ hle
      change Φfun (h • x) = h • Φfun x
      rw [hΦfun_pos (h • x) hle', hΦfun_pos x hle, ← hΦk_eq h]
      congr 1; apply Subtype.ext
      change (h • x).1 = (h • toSkelLe x hle).1
      rw [realizationMulAction_val, realizationMulAction_val]
    · have hle' : ¬ (h • x).1.support.card ≤ k + 1 := hcard_smul ▸ hle
      change Φfun (h • x) = h • Φfun x
      rw [hΦfun_neg (h • x) hle', hΦfun_neg x hle]
      set σ : Face L := ⟨x.1.support,
        L.skeleton_le (k + 1) (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2⟩
      set σ' : Face L := ⟨(h • x).1.support,
        L.skeleton_le (k + 1) (TauCeti.mem_standardGeometricComplex_space_iff.mp (h • x).2).2.2⟩
      have hσ' : σ' = h • σ := Subtype.ext hsupp_smul
      have hg_eq : gOf σ' = h * gOf σ := hσ' ▸ hgOf_smul h σ
      dsimp only [topVal]
      rw [hg_eq, mul_smul]; congr 2
      have hcast : ∀ (τ₁ τ₂ : Face L) (heq : τ₁ = τ₂) (hc₁ : τ₁.1.card = k + 2)
          (hc₂ : τ₂.1.card = k + 2) (a : AbstractSimplicialComplex.StandardSimplex τ₁.1)
          (b : AbstractSimplicialComplex.StandardSimplex τ₂.1),
          a.1 = b.1 → F_rep τ₁ hc₁ a = F_rep τ₂ hc₂ b := by
        rintro τ₁ _ rfl hc₁ _ a b hab; exact congrArg (F_rep τ₁ hc₁) (Subtype.ext hab)
      refine hcast (rep σ') (rep σ) (hσ' ▸ hrep_smul h σ) _ _ _ _ ?_
      change Finsupp.mapDomain ((gOf σ')⁻¹ • ·) (h • x).1 = Finsupp.mapDomain ((gOf σ)⁻¹ • ·) x.1
      rw [realizationMulAction_val, ← Finsupp.mapDomain_comp, hg_eq, mul_inv_rev]
      congr 1; funext w; simp [mul_smul]
  · intro x hcard
    have hnot : ¬ x.1.support.card ≤ k + 1 := by omega
    change P x.1.support (Φfun x)
    rw [hΦfun_neg x hnot]
    set σ : Face L := ⟨x.1.support,
      L.skeleton_le (k + 1) (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2⟩
    have hmap : (rep σ).1.map ⟨(gOf σ • ·), MulAction.injective _⟩ = σ.1 :=
      congrArg Subtype.val (hgOf σ)
    let z : Z := topVal σ (hface_card x hnot) ⟨x.1, mem_self_simplex x⟩
    change P σ.1 z
    rw [← hmap]
    exact hP_equiv (gOf σ) (rep σ).1 _
      (hF_rep_P (rep σ) ((hrep_card σ).trans (hface_card x hnot))
        (pullPoint σ ⟨x.1, mem_self_simplex x⟩))

/-- **Gromov's Narrow Filling Disks**: given a connected `δ`-hyperbolic graph `X` with an isometric
`G`-action, a scale `d ≥ 2 * (⌊2 * δ⌋₊ + 1)`, an `m`-dimensional abstract simplicial complex `L`
with a free simplicial `G`-action, and a `G`-equivariant vertex map `φ : W → V`, there exists a
continuous `G`-equivariant map `Φ : L.Realization → (X.ripsComplex d).Realization` extending `φ` on
vertices whose image on every point `x` is supported on vertices within distance `2 * m * ⌊4 * δ⌋₊`
of geodesics connecting `φ a` and `φ b` for vertices `a, b ∈ x.1.support`. -/
theorem exists_equivariant_narrow_filling
    (X : SimpleGraph V) [hconn : Fact X.Connected] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist)
    {d : ℕ} (hd : 2 * (⌊2 * δ⌋₊ + 1) ≤ d)
    {G : Type*} [Group G] [MulAction G V] [X.IsIsometricAction G]
    {W : Type*} [MulAction G W] (L : AbstractSimplicialComplex W)
    [L.IsFreeSimplicialAction G] {m : ℕ} (hdim : L.dimension ≤ (m : WithBot ℕ∞))
    (φ : W → V) (hφ : ∀ (g : G) (w : W), φ (g • w) = g • φ w) :
    let _ : MulAction G L.Realization := AbstractSimplicialComplex.realizationMulAction L G
    let _ : MulAction G (X.ripsComplex d).Realization :=
      AbstractSimplicialComplex.realizationMulAction (X.ripsComplex d) G
    ∃ Φ : C(L.Realization, (X.ripsComplex d).Realization),
      (∀ w : W, Φ (L.vertex w) = (X.ripsComplex d).vertex (φ w)) ∧
      (∀ (g : G) (x : L.Realization), Φ (g • x) = g • Φ x) ∧
      (∀ (x : L.Realization) (v : V), v ∈ (Φ x).1.support →
        ∃ a ∈ x.1.support, ∃ b ∈ x.1.support, ∃ q : V,
          X.dist (φ a) q + X.dist q (φ b) = X.dist (φ a) (φ b) ∧
          X.dist v q ≤ 2 * m * ⌊4 * δ⌋₊) := by
  let _ : MulAction G L.Realization := AbstractSimplicialComplex.realizationMulAction L G
  let _ : MulAction G (X.ripsComplex d).Realization :=
    AbstractSimplicialComplex.realizationMulAction (X.ripsComplex d) G
  have _ : ContinuousConstSMul G (X.ripsComplex d).Realization :=
    AbstractSimplicialComplex.continuousConstSMul_realization (X.ripsComplex d) G
  have hd1 : 1 ≤ d := by omega
  have hbuild : ∀ k : ℕ,
      let _ : MulAction G (L.skeleton k).Realization :=
        AbstractSimplicialComplex.realizationMulAction (L.skeleton k) G
      ∃ Φ : C((L.skeleton k).Realization, (X.ripsComplex d).Realization),
        (∀ w : W, Φ ((L.skeleton k).vertex w) = (X.ripsComplex d).vertex (φ w)) ∧
        (∀ (g : G) (x : (L.skeleton k).Realization), Φ (g • x) = g • Φ x) ∧
        (∀ (x : (L.skeleton k).Realization) (v : V), v ∈ (Φ x).1.support →
          ∃ a ∈ x.1.support, ∃ b ∈ x.1.support, ∃ q : V,
            X.dist (φ a) q + X.dist q (φ b) = X.dist (φ a) (φ b) ∧
            X.dist v q ≤ 2 * k * ⌊4 * δ⌋₊) := by
    intro k; induction k with
    | zero =>
      let _ : MulAction G (L.skeleton 0).Realization :=
        AbstractSimplicialComplex.realizationMulAction (L.skeleton 0) G
      let f0 : PreAbstractSimplicialComplex.SimplicialMap
          (L.skeleton 0).toPreAbstractSimplicialComplex
          (X.ripsComplex d).toPreAbstractSimplicialComplex :=
        { toFun := φ
          map_face' := fun σ hσ ↦ by
            obtain ⟨hσL, hcard⟩ := AbstractSimplicialComplex.mem_skeleton.mp hσ
            obtain ⟨w, hw⟩ := (L.isRelLowerSet_faces hσL).1
            have hσ_eq : σ = {w} :=
              (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw)
                (by simpa using hcard)).symm
            rw [hσ_eq, Finset.image_singleton]
            exact (X.ripsComplex d).singleton_mem (φ w) }
      refine ⟨f0.realizationMap, fun w ↦ ?_, fun g x ↦ ?_, fun x v hv ↦ ?_⟩
      · exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex f0 w
      · apply Subtype.ext
        simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
          realizationMulAction_val]
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        congr 1; funext w; exact hφ g w
      · rw [PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap f0 x] at hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨w, hw, w, hw, φ w, by simp, by simp [f0]⟩
    | succ k ih =>
      let _ : MulAction G (L.skeleton k).Realization :=
        AbstractSimplicialComplex.realizationMulAction (L.skeleton k) G
      let _ : MulAction G (L.skeleton (k + 1)).Realization :=
        AbstractSimplicialComplex.realizationMulAction (L.skeleton (k + 1)) G
      obtain ⟨Φk, hΦk_vert, hΦk_eq, hΦk_narrow⟩ := ih
      let P (σ : Finset W) (z : (X.ripsComplex d).Realization) : Prop :=
        ∀ v ∈ z.1.support, ∃ a ∈ σ, ∃ b ∈ σ, ∃ q : V,
          X.dist (φ a) q + X.dist q (φ b) = X.dist (φ a) (φ b) ∧
          X.dist v q ≤ 2 * (k + 1) * ⌊4 * δ⌋₊
      have hP_equiv : ∀ (g : G) (σ : Finset W) (z : (X.ripsComplex d).Realization),
          P σ z → P (σ.map ⟨(g • ·), MulAction.injective g⟩) (g • z) := by
        intro g σ z hz v hv
        have hsupp : (g • z).1.support = z.1.support.map ⟨(g • ·), MulAction.injective g⟩ := by
          rw [realizationMulAction_val]
          exact support_mapDomain_injective (MulAction.injective g) z.1
        rw [hsupp] at hv
        obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv
        obtain ⟨a, ha, b, hb, q, hq, hdist⟩ := hz v₀ hv₀
        exact ⟨g • a, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
          g • b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, g • q,
          by simpa [hφ, dist_smul] using hq, by simpa [dist_smul] using hdist⟩
      have hexP : ∀ (σ : Finset W) (hσ : σ ∈ L) (hc : σ.card = k + 2),
          ∃ F : C(AbstractSimplicialComplex.StandardSimplex σ, (X.ripsComplex d).Realization),
            (∀ (x : AbstractSimplicialComplex.StandardSimplex σ) (hne : x.1.support ≠ σ),
              F x = Φk (toSkeletonOfNe hσ hc x hne)) ∧
            ∀ x : AbstractSimplicialComplex.StandardSimplex σ, P σ (F x) := by
        intro σ hσ hcard_σ
        cases k with
        | zero =>
          obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard_σ
          obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist (φ u) (φ w)
          let γ := ripsWalkPath hd1 p
          have hx_memI : ∀ x : AbstractSimplicialComplex.StandardSimplex ({u, w} : Finset W),
              x.1 w ∈ unitInterval := fun x ↦ by
            have hsum := AbstractSimplicialComplex.StandardSimplex.sum_eq_one x
            rw [Finsupp.sum_of_support_subset _
              (AbstractSimplicialComplex.StandardSimplex.support_subset x) _ (fun _ _ ↦ rfl),
              Finset.sum_pair huw] at hsum
            exact ⟨AbstractSimplicialComplex.StandardSimplex.nonneg x w,
              by linarith [AbstractSimplicialComplex.StandardSimplex.nonneg x u]⟩
          let Ffun (x : AbstractSimplicialComplex.StandardSimplex ({u, w} : Finset W)) :
              (X.ripsComplex d).Realization := γ ⟨x.1 w, hx_memI x⟩
          have hcont_F : Continuous Ffun :=
            γ.continuous.comp (Continuous.subtype_mk (continuous_standardSimplex_coord _ w) _)
          refine ⟨⟨Ffun, hcont_F⟩, ?_, ?_⟩
          · intro x hne
            have hsum := AbstractSimplicialComplex.StandardSimplex.sum_eq_one x
            rw [Finsupp.sum_of_support_subset _
              (AbstractSimplicialComplex.StandardSimplex.support_subset x) _ (fun _ _ ↦ rfl),
              Finset.sum_pair huw] at hsum
            obtain ⟨z, hz, hzn⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
              ⟨AbstractSimplicialComplex.StandardSimplex.support_subset x, hne⟩)
            have hz0 : x.1 z = 0 := Finsupp.notMem_support_iff.mp hzn
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzu | hzw
            · have hxu : x.1 u = 0 := hzu ▸ hz0
              have hxw : x.1 w = 1 := by linarith
              have hx_vert : toSkeletonOfNe hσ hcard_σ x hne = (L.skeleton 0).vertex w :=
                Subtype.ext (Finsupp.ext fun y ↦ by
                  by_cases hyw : y = w
                  · subst hyw; simp [toSkeletonOfNe, AbstractSimplicialComplex.vertex_val, hxw]
                  · by_cases hyu : y = u
                    · subst hyu
                      simp [toSkeletonOfNe, AbstractSimplicialComplex.vertex_val, hyw, hxu]
                    · have hyn : y ∉ ({u, w} : Finset W) := by simp [hyu, hyw]
                      have hy0 := Finsupp.notMem_support_iff.mp fun h ↦
                        hyn (AbstractSimplicialComplex.StandardSimplex.support_subset x h)
                      simp [toSkeletonOfNe, AbstractSimplicialComplex.vertex_val, hyw, hy0])
              rw [hx_vert, hΦk_vert w]
              change γ ⟨x.1 w, hx_memI x⟩ = (X.ripsComplex d).vertex (φ w)
              rw [show (⟨x.1 w, hx_memI x⟩ : unitInterval) = 1 from Subtype.ext hxw]; exact γ.target
            · have hxw : x.1 w = 0 := hzw ▸ hz0
              have hxu : x.1 u = 1 := by linarith
              have hx_vert : toSkeletonOfNe hσ hcard_σ x hne = (L.skeleton 0).vertex u :=
                Subtype.ext (Finsupp.ext fun y ↦ by
                  by_cases hyu : y = u
                  · subst hyu; simp [toSkeletonOfNe, AbstractSimplicialComplex.vertex_val, hxu]
                  · by_cases hyw : y = w
                    · subst hyw
                      simp [toSkeletonOfNe, AbstractSimplicialComplex.vertex_val, hyu, hxw]
                    · have hyn : y ∉ ({u, w} : Finset W) := by simp [hyu, hyw]
                      have hy0 := Finsupp.notMem_support_iff.mp fun h ↦
                        hyn (AbstractSimplicialComplex.StandardSimplex.support_subset x h)
                      simp [toSkeletonOfNe, AbstractSimplicialComplex.vertex_val, hyu, hy0])
              rw [hx_vert, hΦk_vert u]
              change γ ⟨x.1 w, hx_memI x⟩ = (X.ripsComplex d).vertex (φ u)
              rw [show (⟨x.1 w, hx_memI x⟩ : unitInterval) = 0 from Subtype.ext hxw]; exact γ.source
          · intro x v hv
            obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
              (support_ripsWalkPath_subset hd1 p _ v hv)
            have hdi := dist_getVert_eq' hconn.out hp hi
            exact ⟨u, Finset.mem_insert_self u {w}, w,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self w), p.getVert i,
              by omega, by simp⟩
        | succ k' =>
          let bd := {x : AbstractSimplicialComplex.StandardSimplex σ // x.1.support ≠ σ}
          have hclosed_bd : IsClosed {x : AbstractSimplicialComplex.StandardSimplex σ |
              x.1.support ≠ σ} := by
            have heq : {x : AbstractSimplicialComplex.StandardSimplex σ | x.1.support ≠ σ} =
                ⋃ w ∈ σ, {x : AbstractSimplicialComplex.StandardSimplex σ | x.1 w = 0} := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
              refine ⟨fun hne ↦ ?_, fun ⟨w, hwσ, hw0⟩ heq ↦
                Finsupp.mem_support_iff.mp (heq.symm ▸ hwσ) hw0⟩
              obtain ⟨w, hwσ, hwn⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
                ⟨AbstractSimplicialComplex.StandardSimplex.support_subset x, hne⟩)
              exact ⟨w, hwσ, Finsupp.notMem_support_iff.mp hwn⟩
            rw [heq]
            exact σ.finite_toSet.isClosed_biUnion fun w _ ↦
              isClosed_eq (continuous_standardSimplex_coord σ w) continuous_const
          have _ : CompactSpace bd := isCompact_iff_compactSpace.mp hclosed_bd.isCompact
          let inclBd : C(bd, (L.skeleton (k' + 1)).Realization) :=
            ⟨fun x ↦ toSkeletonOfNe hσ hcard_σ x.1 x.2, by
              have hle := L.skeleton_le (k' + 1)
              rw [(AbstractSimplicialComplex.isClosedEmbedding_realizationMap
                hle).isInducing.continuous_iff]
              exact ((AbstractSimplicialComplex.continuous_faceInclusion L ⟨σ, hσ⟩).comp
                continuous_subtype_val).congr fun x ↦ Subtype.ext (by
                  simp [AbstractSimplicialComplex.realizationMap_val,
                    AbstractSimplicialComplex.faceInclusion_val, toSkeletonOfNe])⟩
          let fBd : C(bd, (X.ripsComplex d).Realization) := Φk.comp inclBd
          obtain ⟨S₀, hS₀⟩ := AbstractSimplicialComplex.exists_finset_support_subset_of_isCompact
            (isCompact_range fBd.continuous)
          classical
          let S : Finset V := S₀.filter (fun y ↦
            ∃ a ∈ σ, ∃ b ∈ σ, ∃ q : V,
              X.dist (φ a) q + X.dist q (φ b) = X.dist (φ a) (φ b) ∧
              X.dist y q ≤ 2 * (k' + 1) * ⌊4 * δ⌋₊)
          have hfBd_sub : ∀ x : bd, ((fBd x).1.support : Set V) ⊆ (S : Set V) := fun x v hv ↦ by
            have hv0 : v ∈ S₀ := hS₀ (fBd x) (Set.mem_range_self x) hv
            obtain ⟨a, ha, b, hb, q, hq, hdist⟩ := hΦk_narrow (inclBd x) v hv
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hv0,
              a, AbstractSimplicialComplex.StandardSimplex.support_subset x.1 ha,
              b, AbstractSimplicialComplex.StandardSimplex.support_subset x.1 hb, q, hq, hdist⟩)
          obtain ⟨u₀, hu₀⟩ := (L.isRelLowerSet_faces hσ).1
          have hS_ne : S.Nonempty := by
            have hne_u0 : ({u₀} : Finset W) ≠ σ := fun heq ↦ by
              have : σ.card = 1 := by rw [← heq, Finset.card_singleton]
              omega
            let x₀ : bd := ⟨⟨Finsupp.single u₀ (1 : ℝ), subset_convexHull ℝ _
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu₀))⟩, by
              simpa [Finsupp.support_single u₀ one_ne_zero] using hne_u0⟩
            have hinc0 : inclBd x₀ = (L.skeleton (k' + 1)).vertex u₀ :=
              Subtype.ext (by
                simp [inclBd, toSkeletonOfNe, x₀, AbstractSimplicialComplex.vertex_val])
            have hf0 : fBd x₀ = (X.ripsComplex d).vertex (φ u₀) := by
              change Φk (inclBd x₀) = _; rw [hinc0, hΦk_vert u₀]
            exact ⟨φ u₀, Finset.mem_coe.mp (hfBd_sub x₀ (by rw [hf0]; simp))⟩
          let eS := (X.ripsComplex d).restrictRealizationHomeomorph (S : Set V)
          let gBd : C(bd, ((X.ripsComplex d).restrict (S : Set V)).Realization) :=
            ⟨fun x ↦ eS.symm ⟨fBd x, hfBd_sub x⟩,
              eS.symm.continuous.comp (fBd.continuous.subtype_mk hfBd_sub)⟩
          have hgBd_eq : ((X.ripsComplex d).restrictInclusion (S : Set V)).realizationMap.comp gBd =
              fBd := ContinuousMap.ext fun x ↦ by
            simp only [ContinuousMap.comp_apply, gBd, ContinuousMap.coe_mk,
              ← AbstractSimplicialComplex.restrictRealizationHomeomorph_apply]
            exact congrArg Subtype.val (eS.apply_symm_apply ⟨fBd x, hfBd_sub x⟩)
          obtain ⟨cM, ⟨HM⟩⟩ :=
            exists_nullhomotopic_restrict_metricInterval X hδ (φ u₀) S hS_ne hd
          let ιM := (X.ripsComplex d).restrictInclusion (metricInterval X (φ u₀) S)
          let H : fBd.Homotopy (ContinuousMap.const bd (ιM.realizationMap cM)) :=
            { toFun := fun p ↦ ιM.realizationMap (HM (p.1, gBd p.2))
              continuous_toFun := ιM.realizationMap.continuous.comp
                (HM.continuous.comp (continuous_fst.prodMk (gBd.continuous.comp continuous_snd)))
              map_zero_left := fun x ↦ by
                dsimp only; rw [HM.apply_zero (gBd x)]
                have hfac : ιM.comp (AbstractSimplicialComplex.restrictInclusionOfSubset
                    (X.ripsComplex d) (subset_metricInterval_self (φ u₀) S)) =
                    (X.ripsComplex d).restrictInclusion (S : Set V) :=
                  AbstractSimplicialComplex.restrictInclusion_comp_restrictInclusionOfSubset
                    (X.ripsComplex d) (subset_metricInterval_self (φ u₀) S)
                rw [← ContinuousMap.comp_apply,
                  ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, hfac,
                  ← ContinuousMap.comp_apply, hgBd_eq]
              map_one_left := fun x ↦ by dsimp only; rw [HM.apply_one (gBd x)]; rfl }
          obtain ⟨F, hF_bd, hF_range⟩ :=
            exists_extension_standardSimplex_of_nullhomotopic (by omega : 2 ≤ σ.card) H
          refine ⟨F, fun x hne ↦ hF_bd ⟨x, hne⟩, fun x v hv ↦ ?_⟩
          obtain ⟨p, hp⟩ := hF_range x
          have hv_mem : v ∈ metricInterval X (φ u₀) S :=
            (AbstractSimplicialComplex.mem_range_restrictInclusion_realizationMap
              (X.ripsComplex d) (metricInterval X (φ u₀) S) (F x)).mp
              ⟨HM (p.1, gBd p.2), hp⟩ hv
          obtain ⟨a, ha, b, hb, q', hq', hdist⟩ :=
            metricInterval_dist_geodesic_le hδ φ hu₀ (fun y hy ↦ (Finset.mem_filter.mp hy).2) hv_mem
          exact ⟨a, ha, b, hb, q', hq', hdist.trans (by ring_nf; exact le_rfl)⟩
      obtain ⟨Φ, hΦ_ext, hΦ_eq, hΦ_P⟩ :=
        exists_equivariant_skeleton_step L k Φk hΦk_eq P hP_equiv hexP
      refine ⟨Φ, fun w ↦ ?_, hΦ_eq, fun x v hv ↦ ?_⟩
      · have hv_eq : (L.skeleton (k + 1)).vertex w =
            AbstractSimplicialComplex.realizationMap (L.skeleton_mono le_rfl (Nat.le_succ k))
              ((L.skeleton k).vertex w) := Subtype.ext (by simp)
        rw [hv_eq, hΦ_ext, hΦk_vert w]
      · by_cases hle : x.1.support.card ≤ k + 1
        · let xk : (L.skeleton k).Realization :=
            ⟨x.1, TauCeti.mem_standardGeometricComplex_space_iff.mpr
              ⟨(TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).1,
                (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.1,
                AbstractSimplicialComplex.mem_skeleton.mpr
                  ⟨L.skeleton_le (k + 1)
                    (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2, hle⟩⟩⟩
          have hx_eq : x =
              AbstractSimplicialComplex.realizationMap (L.skeleton_mono le_rfl (Nat.le_succ k))
                xk := Subtype.ext
            (AbstractSimplicialComplex.realizationMap_val
              (L.skeleton_mono le_rfl (Nat.le_succ k)) xk).symm
          rw [hx_eq, hΦ_ext] at hv
          obtain ⟨a, ha, b, hb, q, hq, hd'⟩ := hΦk_narrow xk v hv
          exact ⟨a, ha, b, hb, q, hq, hd'.trans (by nlinarith)⟩
        · have hc : x.1.support.card = k + 2 := by
            have hle' := (AbstractSimplicialComplex.mem_skeleton.mp
              (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2).2
            omega
          exact hΦ_P x hc v hv
  obtain ⟨Φm, hΦm_vert, hΦm_eq, hΦm_narrow⟩ := hbuild m
  have hsk : L ≤ L.skeleton m :=
    (AbstractSimplicialComplex.skeleton_eq_self_iff.mpr fun σ hσ ↦ by
      have hc : σ.card - 1 ≤ m := by
        exact_mod_cast (AbstractSimplicialComplex.dimension_le_iff.mp hdim) σ hσ
      omega).ge
  let ι : C(L.Realization, (L.skeleton m).Realization) :=
    ⟨AbstractSimplicialComplex.realizationMap hsk,
      AbstractSimplicialComplex.continuous_realizationMap hsk⟩
  let _ : MulAction G (L.skeleton m).Realization :=
    AbstractSimplicialComplex.realizationMulAction (L.skeleton m) G
  refine ⟨Φm.comp ι, fun w ↦ ?_, fun g x ↦ ?_, fun x v hv ↦ ?_⟩
  · have hvw : ι (L.vertex w) = (L.skeleton m).vertex w := Subtype.ext (by
      simp [ι, AbstractSimplicialComplex.realizationMap_val])
    change Φm (ι (L.vertex w)) = _; rw [hvw, hΦm_vert w]
  · have hιg : ι (g • x) = g • ι x := Subtype.ext (by
      rw [realizationMulAction_val]
      change (AbstractSimplicialComplex.realizationMap hsk (g • x)).1 =
        Finsupp.mapDomain (g • ·) (AbstractSimplicialComplex.realizationMap hsk x).1
      rw [AbstractSimplicialComplex.realizationMap_val,
        AbstractSimplicialComplex.realizationMap_val, realizationMulAction_val])
    change Φm (ι (g • x)) = g • Φm (ι x); rw [hιg, hΦm_eq g]
  · obtain ⟨a, ha, b, hb, q, hq, hdist⟩ := hΦm_narrow (ι x) v hv
    have hval : (ι x).1 = x.1 := AbstractSimplicialComplex.realizationMap_val hsk x
    exact ⟨a, hval ▸ ha, b, hval ▸ hb, q, hq, hdist⟩

end NarrowFilling

end SimpleGraph
