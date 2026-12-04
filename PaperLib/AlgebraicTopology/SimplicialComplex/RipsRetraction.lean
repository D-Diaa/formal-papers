module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import PaperLib.AlgebraicTopology.SimplicialComplex.RealizationMetric
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.Topology.Homotopy.Cube.Sphere

/-!
# Vietoris–Rips Metric Bridges, Sphere-to-Ball Extension, and Bounded-Displacement Retractions

This module develops three reusable results under standard Lean axioms:

1. **Vietoris–Rips graph, metric, and proper-cocompact bridges**: connectedness, local finiteness,
   quasi-isometry with `X.WithGraphDist`, Gromov hyperbolicity transfer, simplicial action and
   finite face-orbit quotient for `X.ripsComplex d`, together with `Y ≤ Y.oneSkeleton.ripsComplex d`
   and local finiteness of `Y.oneSkeleton` under proper cocompact simplicial actions (finitely many
   `G`-orbits of faces and finite vertex stabilizers).
2. **Sphere-to-ball and simplex-boundary continuous extensions from `IsConnBelow`**: extending
   continuous maps `S^k → Z` to `D^{k+1} → Z` and `∂Δ^{k+1} → Z` to `Δ^{k+1} → Z` whenever
   `TopologicalSpace.IsConnBelow m Z` and `k < m`.
3. **Bounded-displacement continuous retraction from the Rips `m`-skeleton**: for an `m`-dimensional
   `(m - 1)`-connected complex `Y` with connected locally finite `1`-skeleton and a proper cocompact
   simplicial `G`-action (allowing torsion / finite vertex stabilizers), constructing a continuous
   quasi-isometric-embedding retraction
   `((Y.oneSkeleton.ripsComplex d).skeleton m).SimplicialMetric → Y.SimplicialMetric` by skeletal
   induction with a finite-prototype invariant.

## Main declarations

- `SimpleGraph.oneSkeleton_ripsComplex_connected`,
  `SimpleGraph.locallyFiniteOneSkeletonRipsComplex`,
  `SimpleGraph.isQuasiIsometry_withGraphDist_ripsOneSkeleton`,
  `SimpleGraph.isQuasiIsometry_withGraphDist_ripsComplex`,
  `SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex`,
  `SimpleGraph.isSimplicialAction_ripsComplex`,
  `SimpleGraph.finite_faceOrbit_ripsComplex`,
  `SimpleGraph.finite_quotient_ripsComplex`:
  graph, metric, hyperbolicity, and quotient-finiteness bridges for `X.ripsComplex d`.
- `AbstractSimplicialComplex.IsSimplicialAction.oneSkeleton`,
  `AbstractSimplicialComplex.le_ripsComplex_oneSkeleton`,
  `AbstractSimplicialComplex.finite_neighborSet_of_proper_cocompact`,
  `AbstractSimplicialComplex.locallyFiniteOneSkeletonOfProperCocompact`:
  isometric `1`-skeleton action, inclusion into the `1`-skeleton Rips complex, and local finiteness
  under finite vertex stabilizers and finitely many `G`-orbits of faces.
- `TopologicalSpace.IsConnBelow.exists_continuous_extend_closedBall`,
  `TopologicalSpace.IsConnBelow.exists_continuous_extend_standardSimplex`:
  continuous sphere-to-ball and simplex-boundary extensions from `IsConnBelow m Z` (`k < m`).
- `AbstractSimplicialComplex.exists_isQuasiIsometricEmbedding_retraction_ripsSkeleton`:
  unconditional bounded-displacement continuous quasi-isometric-embedding retraction from the
  `m`-skeleton of `Y.oneSkeleton.ripsComplex d` onto `Y`.
- `AbstractSimplicialComplex.witness_retraction_ripsSkeleton_top_fin_two`,
  `AbstractSimplicialComplex.not_locallyFinite_oneSkeleton_top_int`:
  `[Nontrivial]` witness on `⊤ : AbstractSimplicialComplex (Fin 2)` and sharpness witness showing
  vertex-orbit finiteness alone does not force local finiteness.
-/

@[expose] public section

open Finset Set Topology TauCeti TauCeti.SetLike
open scoped ContinuousMap Topology Topology.Homotopy

/-! ### 1. Reusable Rips Graph, Metric, and Proper-Cocompact Lemmas -/

namespace SimpleGraph
section RipsMetricAndAction
variable {V : Type*}

private lemma adj_oneSkeleton_ripsComplex_of_adj {X : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d)
    {a b : V} (hadj : X.Adj a b) : (X.ripsComplex d).oneSkeleton.Adj a b := by
  classical
  rw [AbstractSimplicialComplex.oneSkeleton_adj]
  refine ⟨hadj.ne, (mem_ripsComplex_iff X d {a, b}).mpr ⟨Finset.insert_nonempty a {b}, ?_⟩⟩
  intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨Reachable.refl _, by simp⟩
  · exact ⟨hadj.reachable, by rw [dist_eq_one_iff_adj.mpr hadj]; exact hd⟩
  · exact ⟨hadj.symm.reachable, by rw [dist_eq_one_iff_adj.mpr hadj.symm]; exact hd⟩
  · exact ⟨Reachable.refl _, by simp⟩

/-- If `X` is a connected simple graph and `1 ≤ d`, then `(X.ripsComplex d).oneSkeleton` is
connected. -/
theorem oneSkeleton_ripsComplex_connected (X : SimpleGraph V) (hconn : X.Connected)
    {d : ℕ} (hd : 1 ≤ d) : (X.ripsComplex d).oneSkeleton.Connected := by
  have _ : Nonempty V := hconn.nonempty
  refine ⟨fun u v ↦ ?_⟩; obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => exact Reachable.refl _
  | @cons _ _ _ hadj _ ih => exact (adj_oneSkeleton_ripsComplex_of_adj hd hadj).reachable.trans ih

/-- If `X` is connected and locally finite, then `(X.ripsComplex d).oneSkeleton` is locally
finite. -/
@[instance_reducible]
noncomputable def locallyFiniteOneSkeletonRipsComplex (X : SimpleGraph V)
    (hconn : X.Connected) [X.LocallyFinite] (d : ℕ) :
    (X.ripsComplex d).oneSkeleton.LocallyFinite := fun v ↦ by
  classical
  refine ((hconn.finite_dist_le v d).subset fun w hw ↦ ?_).fintype
  obtain ⟨_, hmem⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hw
  exact ((mem_ripsComplex_iff X d {v, w}).mp hmem).2 v (Finset.mem_insert_self v {w}) w
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) |>.2

private lemma dist_rips_le_dist_graph {X : SimpleGraph V} (hconn : X.Connected)
    {d : ℕ} (hd : 1 ≤ d) (u v : V) :
    (X.ripsComplex d).oneSkeleton.dist u v ≤ X.dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v; rw [← hp]; clear hp
  have hconnR := oneSkeleton_ripsComplex_connected X hconn hd
  induction p with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have htri := hconnR.dist_triangle (u := a) (v := b) (w := c)
    rw [dist_eq_one_iff_adj.mpr (adj_oneSkeleton_ripsComplex_of_adj hd hadj)] at htri
    simp only [Walk.length_cons]; omega

private lemma dist_graph_le_mul_dist_rips {X : SimpleGraph V} (hconn : X.Connected)
    {d : ℕ} (hd : 1 ≤ d) (u v : V) :
    X.dist u v ≤ d * (X.ripsComplex d).oneSkeleton.dist u v := by
  classical
  obtain ⟨q, hq⟩ := (oneSkeleton_ripsComplex_connected X hconn hd).exists_walk_length_eq_dist u v
  rw [← hq]; clear hq
  induction q with
  | nil => simp
  | @cons a b c hadjR _ ih =>
    obtain ⟨_, hmem⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hadjR
    have hle : X.dist a b ≤ d := ((mem_ripsComplex_iff X d {a, b}).mp hmem).2 a
      (Finset.mem_insert_self a {b}) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) |>.2
    have htri := hconn.dist_triangle (u := a) (v := b) (w := c)
    simp only [Walk.length_cons, Nat.mul_add, Nat.mul_one]; omega

/-- Vertex inclusion `X.WithGraphDist → (X.ripsComplex d).oneSkeleton.WithGraphDist` is a
`(d, 1)`-quasi-isometry for any connected `X` and `1 ≤ d`. -/
theorem isQuasiIsometry_withGraphDist_ripsOneSkeleton (X : SimpleGraph V)
    [hconn : Fact X.Connected] {d : ℕ} (hd : 1 ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected] :
    Metric.IsQuasiIsometry (d : ℝ) 1
      (fun w : X.WithGraphDist ↦
        WithGraphDist.ofVert (Γ := (X.ripsComplex d).oneSkeleton) w.toVert) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine ⟨⟨hd_one, zero_le_one, fun a b ↦ ?_⟩, fun y ↦ ⟨WithGraphDist.ofVert y.toVert, by simp⟩⟩
  rw [dist_withGraphDist, dist_withGraphDist, realDist_def, realDist_def]
  have h1r : ((X.ripsComplex d).oneSkeleton.dist a.toVert b.toVert : ℝ) ≤
      (X.dist a.toVert b.toVert : ℝ) := by
    exact_mod_cast dist_rips_le_dist_graph hconn.out hd a.toVert b.toVert
  have h2r : (X.dist a.toVert b.toVert : ℝ) ≤
      (d : ℝ) * ((X.ripsComplex d).oneSkeleton.dist a.toVert b.toVert : ℝ) := by
    exact_mod_cast dist_graph_le_mul_dist_rips hconn.out hd a.toVert b.toVert
  have hlo := (inv_mul_le_iff₀ hd_pos).mpr h2r
  have hhi := h1r.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hd_one)
  exact ⟨by linarith, by linarith⟩

/-- Vertex inclusion `X.WithGraphDist → (X.ripsComplex d).SimplicialMetric` is a
`(d, 3)`-quasi-isometry for any connected `X` and `1 ≤ d`. -/
theorem isQuasiIsometry_withGraphDist_ripsComplex (X : SimpleGraph V)
    [Fact X.Connected] {d : ℕ} (hd : 1 ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected] :
    Metric.IsQuasiIsometry (d : ℝ) 3
      (fun w : X.WithGraphDist ↦
        AbstractSimplicialComplex.SimplicialMetric.vertex (X.ripsComplex d) w.toVert) := by
  have hcomp :=
    (AbstractSimplicialComplex.isQuasiIsometry_withGraphDist_to_simplicialMetric
      (X.ripsComplex d)).comp (isQuasiIsometry_withGraphDist_ripsOneSkeleton X hd)
  rw [mul_one, show (1 : ℝ) * 1 + 2 * 1 = 3 by norm_num] at hcomp; exact hcomp

/-- Gromov hyperbolicity transfers from `X.WithGraphDist` to
`(X.ripsComplex d).oneSkeleton.WithGraphDist` for `1 ≤ d`. -/
theorem isGromovHyperbolic_oneSkeleton_ripsComplex (X : SimpleGraph V)
    [Fact X.Connected] {d : ℕ} (hd : 1 ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic X.WithGraphDist] :
    Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
  (Metric.IsQuasiIsometry.isGromovHyperbolic_iff
    (isQuasiIsometry_withGraphDist_ripsOneSkeleton X hd)).mp inferInstance

/-- An isometric `G`-action on `X` induces a simplicial `G`-action on `X.ripsComplex d`. -/
theorem isSimplicialAction_ripsComplex (X : SimpleGraph V) (G : Type*) [Group G] [MulAction G V]
    [X.IsIsometricAction G] (d : ℕ) : (X.ripsComplex d).IsSimplicialAction G := inferInstance

/-- If `X` is connected and locally finite and `G` acts isometrically on `X` with finitely many
vertex orbits, then `X.ripsComplex d` has finitely many `G`-orbits of faces. -/
theorem finite_faceOrbit_ripsComplex (X : SimpleGraph V) (hconn : X.Connected)
    [X.LocallyFinite] (G : Type*) [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hfin : Finite (MulAction.orbitRel.Quotient G V)) (d : ℕ) :
    let _ : MulAction G (Face (X.ripsComplex d)) :=
      AbstractSimplicialComplex.faceMulAction (X.ripsComplex d) G
    Finite (MulAction.orbitRel.Quotient G (Face (X.ripsComplex d))) := by
  classical
  let _ : MulAction G (Face (X.ripsComplex d)) :=
    AbstractSimplicialComplex.faceMulAction (X.ripsComplex d) G
  let ballFin (q : MulAction.orbitRel.Quotient G V) : Finset V :=
    (hconn.finite_dist_le q.out d).toFinset
  have hrep : ∀ o : MulAction.orbitRel.Quotient G (Face (X.ripsComplex d)),
      ∃ (q : MulAction.orbitRel.Quotient G V) (τ : (ballFin q).powerset) (g : G),
        o.out.1.map ⟨(g • ·), MulAction.injective g⟩ = τ.1 := fun o ↦ by
    obtain ⟨u, hu⟩ := (mem_ripsComplex_iff X d o.out.1).mp o.out.2 |>.1
    let q := Quotient.mk (MulAction.orbitRel G V) u
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q); change g • u = q.out at hg
    refine ⟨q, ⟨o.out.1.map ⟨(g • ·), MulAction.injective g⟩, Finset.mem_powerset.mpr ?_⟩, g, rfl⟩
    intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    rw [Set.Finite.mem_toFinset]; change X.dist q.out (g • v) ≤ d; rw [← hg, dist_smul]
    exact ((mem_ripsComplex_iff X d o.out.1).mp o.out.2).2 u hu v hv |>.2
  let encode : MulAction.orbitRel.Quotient G (Face (X.ripsComplex d)) →
      Σ q : MulAction.orbitRel.Quotient G V, (ballFin q).powerset :=
    fun o ↦ ⟨(hrep o).choose, (hrep o).choose_spec.choose⟩
  refine Finite.of_injective encode fun o₁ o₂ h ↦ ?_
  have hsnd : (encode o₁).2.1 = (encode o₂).2.1 :=
    congrArg (fun p : Σ q : MulAction.orbitRel.Quotient G V, (ballFin q).powerset ↦
      (p.2 : Finset V)) h
  obtain ⟨g₁, hg₁⟩ := (hrep o₁).choose_spec.choose_spec
  obtain ⟨g₂, hg₂⟩ := (hrep o₂).choose_spec.choose_spec
  have h12 : o₂.out.1.map ⟨(g₂ • ·), MulAction.injective g₂⟩ =
      o₁.out.1.map ⟨(g₁ • ·), MulAction.injective g₁⟩ := hg₂.trans (hsnd.symm.trans hg₁.symm)
  have heq : (g₁⁻¹ * g₂) • o₂.out = o₁.out := Subtype.ext <| by
    change o₂.out.1.map ⟨((g₁⁻¹ * g₂) • ·), MulAction.injective _⟩ = o₁.out.1
    ext v; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mul_smul]
    refine ⟨fun ⟨w, hw, hvw⟩ ↦ ?_, fun hv ↦ ?_⟩
    · obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp (h12 ▸ Finset.mem_map.mpr ⟨w, hw, rfl⟩)
      change g₁ • a = g₂ • w at hae
      have hwa : g₁⁻¹ • (g₂ • w) = a := by rw [← hae, inv_smul_smul]
      rwa [← hvw, hwa]
    · obtain ⟨w, hw, hwe⟩ := Finset.mem_map.mp (h12.symm ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩)
      change g₂ • w = g₁ • v at hwe; exact ⟨w, hw, by rw [hwe, inv_smul_smul]⟩
  rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]; exact Quotient.sound ⟨g₁⁻¹ * g₂, heq⟩

/-- Under a cocompact isometric `G`-action on a connected locally finite graph `X`, the simplicial
quotient `(X.ripsComplex d).quotient G` has finitely many faces. -/
theorem finite_quotient_ripsComplex (X : SimpleGraph V) (hconn : X.Connected)
    [X.LocallyFinite] (G : Type*) [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hfin : Finite (MulAction.orbitRel.Quotient G V)) (d : ℕ) :
    ((X.ripsComplex d).quotient G).faces.Finite := by
  classical
  let _ : MulAction G (Face (X.ripsComplex d)) :=
    AbstractSimplicialComplex.faceMulAction (X.ripsComplex d) G
  have _ := finite_faceOrbit_ripsComplex X hconn G hfin d
  let toQuot (o : MulAction.orbitRel.Quotient G (Face (X.ripsComplex d))) :
      Finset (MulAction.orbitRel.Quotient G V) :=
    o.out.1.image (AbstractSimplicialComplex.orbitQuotMk G)
  refine (Set.finite_range toQuot).subset fun s hs ↦ ?_
  obtain ⟨σ, hσ, rfl⟩ := AbstractSimplicialComplex.mem_quotient_iff_image.mp hs
  let o := Quotient.mk (MulAction.orbitRel G (Face (X.ripsComplex d))) ⟨σ, hσ⟩
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq o)
  have hval : σ.map ⟨(g • ·), MulAction.injective g⟩ = o.out.1 := congrArg Subtype.val hg
  refine ⟨o, ?_⟩; ext q
  simp only [toQuot, ← hval, Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hq⟩ ↦
      ⟨a, ha, hq ▸ Quotient.sound (s := MulAction.orbitRel G V) ⟨g⁻¹, by simp⟩⟩,
    fun ⟨a, ha, hq⟩ ↦
      ⟨g • a, ⟨a, ha, rfl⟩, hq ▸ Quotient.sound (s := MulAction.orbitRel G V) ⟨g, rfl⟩⟩⟩

end RipsMetricAndAction
end SimpleGraph

namespace AbstractSimplicialComplex
section OneSkeletonRipsAndProper
variable {V : Type*}

/-- A simplicial `G`-action on `Y` restricts to an isometric action on `Y.oneSkeleton`. -/
instance IsSimplicialAction.oneSkeleton (Y : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [Y.IsSimplicialAction G] : Y.oneSkeleton.IsIsometricAction G where
  adj_smul_iff g {u v} := by
    classical
    rw [oneSkeleton_adj, oneSkeleton_adj]
    refine and_congr (MulAction.injective g).ne_iff ?_
    have hpair : ({g • u, g • v} : Finset V) = ({u, v} : Finset V).image (g • ·) := by
      simp [Finset.image_insert]
    rw [hpair, IsSimplicialAction.image_smul_mem_iff]

/-- Every abstract simplicial complex `Y` is a subcomplex of `Y.oneSkeleton.ripsComplex d` for
every scale `d ≥ 1`. -/
theorem le_ripsComplex_oneSkeleton (Y : AbstractSimplicialComplex V) {d : ℕ} (hd : 1 ≤ d) :
    Y ≤ Y.oneSkeleton.ripsComplex d := by
  classical
  intro σ hσ
  refine (SimpleGraph.mem_ripsComplex_iff Y.oneSkeleton d σ).mpr
    ⟨(Y.isRelLowerSet_faces hσ).1, fun u hu v hv ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
  · have hadj : Y.oneSkeleton.Adj u v := oneSkeleton_adj.mpr ⟨huv,
      Y.isRelLowerSet_faces.mem_of_le hσ
        (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
        (Finset.insert_nonempty u {v})⟩
    exact ⟨hadj.reachable, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; exact hd⟩

private lemma finite_smul_eq_vertex {G : Type*} [Group G] [MulAction G V]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v)) (u v : V) :
    {g : G | g • u = v}.Finite := by
  by_cases hne : ∃ g₀ : G, g₀ • u = v
  · obtain ⟨g₀, hg₀⟩ := hne; have _ : Finite (MulAction.stabilizer G u) := hprop u
    refine ((Set.finite_univ (α := MulAction.stabilizer G u)).image
      (fun s ↦ g₀ * s.1)).subset fun g hg ↦ ?_
    exact ⟨⟨g₀⁻¹ * g, by rw [MulAction.mem_stabilizer_iff, mul_smul, hg, ← hg₀, inv_smul_smul]⟩,
      Set.mem_univ _, by group⟩
  · push Not at hne
    have hemp : {g : G | g • u = v} = ∅ := Set.eq_empty_of_forall_notMem fun g hg ↦ hne g hg
    rw [hemp]; exact Set.finite_empty

private lemma finite_smul_finset_eq {G : Type*} [Group G] [MulAction G V]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v)) {τ₀ τ : Finset V} (hne : τ₀.Nonempty) :
    {s : G | τ₀.map ⟨(s • ·), MulAction.injective s⟩ = τ}.Finite := by
  obtain ⟨u, hu⟩ := hne
  refine (τ.finite_toSet.biUnion fun v _ ↦ finite_smul_eq_vertex hprop u v).subset fun s hs ↦ ?_
  exact Set.mem_biUnion (hs ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩) rfl

/-- Under a proper cocompact simplicial `G`-action (finite vertex stabilizers and finitely many
`G`-orbits of faces), every vertex has a finite `1`-skeleton neighborhood. -/
theorem finite_neighborSet_of_proper_cocompact {G : Type*}
    (Y : AbstractSimplicialComplex V) [Group G] [MulAction G V] [Y.IsSimplicialAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hfin : let _ : MulAction G (Face Y) := faceMulAction Y G
      Finite (MulAction.orbitRel.Quotient G (Face Y))) (v : V) :
    (Y.oneSkeleton.neighborSet v).Finite := by
  classical
  let _ : MulAction G (Face Y) := faceMulAction Y G
  have _ : Finite (MulAction.orbitRel.Quotient G (Face Y)) := hfin
  let piece (o : MulAction.orbitRel.Quotient G (Face Y)) : Set V :=
    ⋃ u ∈ o.out.1, ⋃ g ∈ {g : G | g • u = v}, (fun u' ↦ g • u') '' (o.out.1 : Set V)
  have hfin_piece : ∀ o, (piece o).Finite := fun o ↦
    o.out.1.finite_toSet.biUnion fun u _ ↦
      (finite_smul_eq_vertex hprop u v).biUnion fun _ _ ↦ o.out.1.finite_toSet.image _
  refine (Set.finite_iUnion hfin_piece).subset fun w hw ↦ ?_
  obtain ⟨_, hvw⟩ := oneSkeleton_adj.mp hw
  let o := Quotient.mk (MulAction.orbitRel G (Face Y)) ⟨{v, w}, hvw⟩
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq o)
  have hval : ({v, w} : Finset V).map ⟨(g • ·), MulAction.injective g⟩ = o.out.1 :=
    congrArg Subtype.val hg
  have hv_mem : g • v ∈ o.out.1 := hval ▸ Finset.mem_map.mpr ⟨v, Finset.mem_insert_self v {w}, rfl⟩
  have hw_mem : g • w ∈ o.out.1 :=
    hval ▸ Finset.mem_map.mpr ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self w), rfl⟩
  refine Set.mem_iUnion.mpr ⟨o, Set.mem_biUnion hv_mem ?_⟩
  exact Set.mem_biUnion (x := g⁻¹) (by change g⁻¹ • (g • v) = v; simp) ⟨g • w, hw_mem, by simp⟩

/-- Under a proper cocompact simplicial `G`-action (finite vertex stabilizers and finitely many
`G`-orbits of faces), `Y.oneSkeleton` is locally finite. -/
@[instance_reducible]
noncomputable def locallyFiniteOneSkeletonOfProperCocompact {G : Type*}
    (Y : AbstractSimplicialComplex V) [Group G] [MulAction G V] [Y.IsSimplicialAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hfin : let _ : MulAction G (Face Y) := faceMulAction Y G
      Finite (MulAction.orbitRel.Quotient G (Face Y))) :
    Y.oneSkeleton.LocallyFinite := fun v ↦
  (finite_neighborSet_of_proper_cocompact Y hprop hfin v).fintype

end OneSkeletonRipsAndProper
end AbstractSimplicialComplex

/-! ### 2. Sphere-to-Ball and Simplex-Boundary Continuous Extension from `IsConnBelow` -/

namespace TopologicalSpace
section ExtensionFromIsConnBelow

private lemma norm_euclideanSpace_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma exists_continuous_extend_closedBall_zero {Z : Type*} [TopologicalSpace Z]
    {m : ℕ} (hconn : IsConnBelow m Z) (hm : 0 < m)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, Z)) :
    ∃ F : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, Z),
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x := by
  have hpc : PathConnectedSpace Z := ((isConnBelow_one_iff Z).mp (hconn.mono hm)).2
  let ePos : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let sPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨ePos, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let sNeg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-ePos, by rw [mem_sphere_zero_iff_norm, norm_neg, PiLp.norm_single, norm_one]⟩
  obtain ⟨γ⟩ := hpc.joined (f sNeg) (f sPos)
  have ht_mem : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (x.1 0 + 1) / 2 ∈ unitInterval := fun x ↦ by
    have hnorm : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    rw [norm_euclideanSpace_fin_one] at hnorm
    obtain ⟨h1, h2⟩ := abs_le.mp hnorm; exact ⟨by linarith, by linarith⟩
  let tMap : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, unitInterval) :=
    ⟨fun x ↦ ⟨(x.1 0 + 1) / 2, ht_mem x⟩,
      (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).add
        continuous_const).div_const 2 |>.subtype_mk _⟩
  refine ⟨γ.toContinuousMap.comp tMap, fun x ↦ ?_⟩
  have hx_abs : |x.1 0| = 1 :=
    (norm_euclideanSpace_fin_one x.1).symm ▸ mem_sphere_zero_iff_norm.mp x.2
  rcases (abs_eq zero_le_one).mp hx_abs with hx1 | hxm1
  · have hxeq : x = sPos := Subtype.ext <| PiLp.ext fun i ↦ by
      rw [Fin.fin_one_eq_zero i, hx1]; simp [sPos, ePos]
    have ht1 : tMap ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = 1 :=
      Subtype.ext (by change (x.1 0 + 1) / 2 = 1; linarith)
    rw [ContinuousMap.comp_apply, ht1, Path.coe_toContinuousMap, γ.target, hxeq]
  · have hxeq : x = sNeg := Subtype.ext <| PiLp.ext fun i ↦ by
      rw [Fin.fin_one_eq_zero i, hxm1]; simp [sNeg, ePos]
    have ht0 : tMap ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = 0 :=
      Subtype.ext (by change (x.1 0 + 1) / 2 = 0; linarith)
    rw [ContinuousMap.comp_apply, ht0, Path.coe_toContinuousMap, γ.source, hxeq]

private lemma exists_nullhomotopy_sphere_succ {Z : Type*} [TopologicalSpace Z] {m n : ℕ}
    (hconn : IsConnBelow m Z) (hk : n + 1 < m)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, Z)) :
    ∃ (c : Z) (HS : C(unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, Z)),
      (∀ u, HS (0, u) = f u) ∧ (∀ u, HS (1, u) = c) := by
  classical
  let s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let q := TauCeti.sphereCollapse (n + 1) s₀
  have hq_surj : Function.Surjective q := TauCeti.sphereCollapse_surjective (n + 1) s₀
  let γ : Ω^ (Fin (n + 1)) Z (f s₀) :=
    ⟨f.comp q, fun z hz ↦ by
      simp only [ContinuousMap.comp_apply]
      rw [(TauCeti.sphereCollapse_eq_basepoint_iff (n + 1) s₀ z).mpr hz]⟩
  obtain ⟨H⟩ := Quotient.exact ((hconn.2 (f s₀) (n + 1) hk).elim ⟦γ⟧ ⟦GenLoop.const⟧)
  let HSfun : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → Z :=
    fun p ↦ H (p.1, (hq_surj p.2).choose)
  have hHS_comp : ∀ (r : unitInterval) (z : Fin (n + 1) → unitInterval),
      HSfun (r, q z) = H (r, z) := fun r z ↦ by
    dsimp only [HSfun]
    rcases TauCeti.eq_or_mem_boundary_of_sphereCollapse_eq (n + 1) s₀
        (hq_surj (q z)).choose_spec with heq | ⟨h1, h2⟩
    · rw [heq]
    · exact ((H.2 r _ h1).trans (γ.2 _ h1)).trans ((H.2 r z h2).trans (γ.2 z h2)).symm
  have hcont_HS : Continuous HSfun := by
    rw [continuous_iff_isClosed]; intro t ht
    have heq : HSfun ⁻¹' t = (Prod.map (id : unitInterval → unitInterval) q) '' (H ⁻¹' t) := by
      ext ⟨r, u⟩; obtain ⟨z, rfl⟩ := hq_surj u
      refine ⟨fun h ↦ ⟨(r, z), by simpa [hHS_comp] using h, rfl⟩, ?_⟩
      rintro ⟨⟨r', z'⟩, h', he⟩; obtain ⟨rfl, hqz⟩ := Prod.mk.inj he
      change q z' = q z at hqz; change HSfun (r', q z) ∈ t; rw [← hqz, hHS_comp]; exact h'
    rw [heq]; exact (continuous_id.prodMap q.continuous).isClosedMap _ (ht.preimage H.continuous)
  refine ⟨f s₀, ⟨HSfun, hcont_HS⟩, fun u ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hq_surj u
    change HSfun (0, q z) = f (q z); rw [hHS_comp]; exact H.apply_zero z
  · obtain ⟨z, rfl⟩ := hq_surj u
    change HSfun (1, q z) = f s₀; rw [hHS_comp]; exact H.apply_one z

/-- Any continuous map from the unit `k`-sphere `S^k` into an `(m - 1)`-connected space `Z`
(`k < m`) extends continuously to the closed unit `(k + 1)`-ball. -/
theorem IsConnBelow.exists_continuous_extend_closedBall
    {Z : Type*} [TopologicalSpace Z] {m k : ℕ}
    (hconn : IsConnBelow m Z) (hk : k < m)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Z)) :
    ∃ F : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Z),
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x := by
  classical
  cases k with
  | zero => exact exists_continuous_extend_closedBall_zero hconn hk f
  | succ n =>
    obtain ⟨c, HS, hHS_zero, hHS_one⟩ := exists_nullhomotopy_sphere_succ hconn hk f
    let rad (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) : unitInterval :=
      ⟨1 - ‖x.1‖, sub_nonneg.mpr (mem_closedBall_zero_iff.mp x.2),
        sub_le_self 1 (norm_nonneg x.1)⟩
    have hcont_rad : Continuous rad :=
      (continuous_const.sub (continuous_norm.comp continuous_subtype_val)).subtype_mk _
    have hunit_mem : ∀ {x : EuclideanSpace ℝ (Fin (n + 2))}, x ≠ 0 →
        ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := fun {x} hx ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    let Ffun (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) : Z :=
      if hx : x.1 = 0 then c else HS (rad x, ⟨‖x.1‖⁻¹ • x.1, hunit_mem hx⟩)
    have hcont_F : Continuous Ffun := by
      rw [continuous_iff_continuousAt]; intro x₀
      by_cases hx₀ : x₀.1 = 0
      · have hrad1 : rad x₀ = 1 := Subtype.ext (by simp [rad, hx₀])
        rw [ContinuousAt, show Ffun x₀ = c by dsimp only [Ffun]; split_ifs; rfl, tendsto_nhds]
        intro W hW hfW
        have _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
          isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
        have hsub : ({1} : Set unitInterval) ×ˢ
            (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) ⊆ HS ⁻¹' W := by
          rintro ⟨r, u⟩ ⟨hr, _⟩
          have hr1 : r = 1 := Set.mem_singleton_iff.mp hr
          change HS (r, u) ∈ W; rw [hr1, hHS_one u]; exact hfW
        obtain ⟨V₁, V₂, hV₁, _, h1V₁, hV₂, hprod⟩ :=
          generalized_tube_lemma isCompact_singleton isCompact_univ (hW.preimage HS.continuous) hsub
        filter_upwards [(hV₁.preimage hcont_rad).mem_nhds
          (by simpa [hrad1] using h1V₁ (Set.mem_singleton 1))] with x hx
        by_cases hxz : x.1 = 0
        · change Ffun x ∈ W; rw [show Ffun x = c by dsimp only [Ffun]; split_ifs; rfl]; exact hfW
        · change Ffun x ∈ W
          rw [show Ffun x = HS (rad x, ⟨‖x.1‖⁻¹ • x.1, hunit_mem hxz⟩) by
            dsimp only [Ffun]; split_ifs; rfl]
          exact hprod (Set.mk_mem_prod hx (hV₂ (Set.mem_univ _)))
      · let U : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := {x | x.1 ≠ 0}
        have hU_open : IsOpen U :=
          (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin (n + 2))))).isOpen_compl.preimage
            continuous_subtype_val
        have hunit_cont : Continuous (fun x : U ↦ (⟨‖x.1.1‖⁻¹ • x.1.1, hunit_mem x.2⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :=
          Continuous.subtype_mk
            (((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
              fun x ↦ norm_ne_zero_iff.mpr x.2).smul
                (continuous_subtype_val.comp continuous_subtype_val)) _
        have hOn : ContinuousOn Ffun U :=
          (continuousOn_iff_continuous_domRestrict (f := Ffun)).mpr <|
            (HS.continuous.comp ((hcont_rad.comp continuous_subtype_val).prodMk
              hunit_cont)).congr fun x ↦
                (show Ffun x.1 = HS (rad x.1, ⟨‖x.1.1‖⁻¹ • x.1.1, hunit_mem x.2⟩) by
                  dsimp only [Ffun]; split_ifs with h
                  · exact absurd h x.2
                  · rfl).symm
        exact hOn.continuousAt (hU_open.mem_nhds hx₀)
    refine ⟨⟨Ffun, hcont_F⟩, fun x ↦ ?_⟩
    have hnorm1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hne0 : x.1 ≠ 0 := by intro h; simp [h] at hnorm1
    have hrad0 : rad ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = 0 :=
      Subtype.ext (by simp [rad, hnorm1])
    have hu_eq : (⟨‖x.1‖⁻¹ • x.1, hunit_mem hne0⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) = x := Subtype.ext (by simp [hnorm1])
    change Ffun ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x
    rw [show Ffun ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ =
      HS (rad ⟨x.1, Metric.sphere_subset_closedBall x.2⟩, ⟨‖x.1‖⁻¹ • x.1, hunit_mem hne0⟩) by
        dsimp only [Ffun]; split_ifs with h
        · exact absurd h hne0
        · rfl, hrad0, hu_eq, hHS_zero]

/-- Any continuous map from the boundary of a `(k + 1)`-dimensional standard simplex into an
`(m - 1)`-connected space `Z` (`k < m`) extends continuously to the entire standard simplex. -/
theorem IsConnBelow.exists_continuous_extend_standardSimplex
    {V Z : Type*} [TopologicalSpace Z] {m k : ℕ}
    (hconn : IsConnBelow m Z) (hk : k < m) {σ : Finset V} (hcard : σ.card = k + 2)
    (f : C({x : AbstractSimplicialComplex.StandardSimplex σ | x.1.support ≠ σ}, Z)) :
    ∃ F : C(AbstractSimplicialComplex.StandardSimplex σ, Z),
      ∀ x : {x : AbstractSimplicialComplex.StandardSimplex σ | x.1.support ≠ σ}, F x.1 = f x := by
  classical
  let e : Fin (k + 2) ≃ σ := Fintype.equivOfCardEq (by simp [hcard])
  let emb : Fin (k + 2) ↪ V := ⟨fun i ↦ (e i).1, Subtype.val_injective.comp e.injective⟩
  have himg : Finset.univ.image emb = σ := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
  let K : AbstractSimplicialComplex V := ⊤
  have hσK : σ ∈ K := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by omega))
  let h1 := K.simplexRealizationHomeomorph σ hσK
  let h2 := AbstractSimplicialComplex.realizationTopHomeomorphFace K emb (himg.symm ▸ hσK)
  let h3 := AbstractSimplicialComplex.realizationTopHomeomorphClosedBall (k + 1)
  have hset : {x : K.Realization | x.1.support ∈ PreAbstractSimplicialComplex.simplex σ} =
      {x : K.Realization | x.1.support ⊆ Finset.univ.image emb} := by
    ext x
    change x.1.support ∈ PreAbstractSimplicialComplex.simplex σ ↔
      x.1.support ⊆ Finset.univ.image emb
    rw [PreAbstractSimplicialComplex.mem_simplex, himg]
    exact and_iff_right (K.isRelLowerSet_faces.prop_of_mem (K.support_mem x))
  let Φ : AbstractSimplicialComplex.StandardSimplex σ ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    h1.trans ((Homeomorph.setCongr hset).trans (h2.symm.trans h3))
  have hbd_iff : ∀ x : AbstractSimplicialComplex.StandardSimplex σ,
      ‖(Φ x).1‖ = 1 ↔ x.1.support ≠ σ := fun x ↦ by
    set y : (⊤ : AbstractSimplicialComplex (Fin (k + 2))).Realization :=
      h2.symm (Homeomorph.setCongr hset (h1 x))
    change ‖(h3 y).1‖ = 1 ↔ x.1.support ≠ σ
    rw [AbstractSimplicialComplex.realizationTopHomeomorphClosedBall_norm_eq_one_iff]
    have h2y : (h2 y).1.1 = x.1 := by
      rw [h2.apply_symm_apply]; exact K.simplexRealizationHomeomorph_val σ hσK x
    have hsupp : x.1.support = y.1.support.image emb := by
      rw [← h2y, AbstractSimplicialComplex.realizationTopHomeomorphFace_val]
      exact Finsupp.mapDomain_support_of_injective (s := y.1) emb.injective
    rw [hsupp, ← himg, ne_eq, ne_eq, Finset.image_inj emb.injective]
  let inclS : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun u ↦ ⟨u.1, Metric.sphere_subset_closedBall u.2⟩,
      (continuous_subtype_val (p := fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦
        y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).subtype_mk _⟩
  have hψ_mem : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      (Φ.symm (inclS u)).1.support ≠ σ := fun u ↦ by
    rw [← hbd_iff, Φ.apply_symm_apply]; exact mem_sphere_zero_iff_norm.mp u.2
  let ψ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      {x : AbstractSimplicialComplex.StandardSimplex σ | x.1.support ≠ σ}) :=
    ⟨fun u ↦ ⟨Φ.symm (inclS u), hψ_mem u⟩,
      (Φ.symm.continuous.comp inclS.continuous).subtype_mk hψ_mem⟩
  obtain ⟨Fball, hFball⟩ := hconn.exists_continuous_extend_closedBall hk (f.comp ψ)
  refine ⟨Fball.comp ⟨Φ, Φ.continuous⟩, fun x ↦ ?_⟩
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    ⟨(Φ x.1).1, mem_sphere_zero_iff_norm.mpr ((hbd_iff x.1).mpr x.2)⟩
  have hball_eq : inclS u = Φ x.1 := Subtype.ext rfl
  have hψ_eq : ψ u = x := Subtype.ext (by change Φ.symm (inclS u) = x.1; rw [hball_eq]; simp)
  change Fball (Φ x.1) = f x; rw [← hball_eq]
  exact (hFball u).trans (by rw [ContinuousMap.comp_apply, hψ_eq])

end ExtensionFromIsConnBelow
end TopologicalSpace

/-! ### 3. Bounded-Displacement Continuous Retraction from the Rips `m`-Skeleton -/

namespace AbstractSimplicialComplex
section RipsSkeletonRetraction
variable {V : Type*}

private lemma support_mapDomain_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (x : α →₀ ℝ) : (Finsupp.mapDomain f x).support = x.support.map ⟨f, hf⟩ := by
  classical
  ext b; simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun hb ↦ ?_, fun ⟨a, ha, h⟩ ↦ h ▸ by rwa [Finsupp.mapDomain_apply_of_injective hf]⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hb))
  exact ⟨a, Finsupp.mem_support_iff.mp ha, rfl⟩

private lemma realizationMulAction_val {G : Type*} [Group G] [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] (g : G) (x : K.Realization) :
    let _ : MulAction G K.Realization := realizationMulAction K G
    (g • x).1 = Finsupp.mapDomain (g • ·) x.1 := by
  classical
  let _ : MulAction G K.Realization := realizationMulAction K G
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val (K.smulSimplicialMap g) x

private noncomputable def pushSimplex {G : Type*} [Group G] [MulAction G V] (g : G)
    {σ₀ σ : Finset V} (heq : σ₀.map ⟨(g • ·), MulAction.injective g⟩ = σ)
    (x : StandardSimplex σ₀) : StandardSimplex σ := by
  refine ⟨Finsupp.mapDomain (g • ·) x.1, ?_⟩; classical
  rw [Finset.coe_image, mem_standardSimplex_iff]
  refine ⟨fun w ↦ ?_, ?_, fun w hw ↦ ?_⟩
  · have h := Finsupp.mapDomain_apply_of_injective (MulAction.injective g) x.1 (g⁻¹ • w)
    rw [smul_inv_smul] at h; rw [h]; exact StandardSimplex.nonneg x (g⁻¹ • w)
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact StandardSimplex.sum_eq_one x
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    exact heq ▸ Finset.mem_map.mpr ⟨u, StandardSimplex.support_subset x hu, rfl⟩

private lemma continuous_pushSimplex {G : Type*} [Group G] [MulAction G V] (g : G)
    {σ₀ σ : Finset V} (heq : σ₀.map ⟨(g • ·), MulAction.injective g⟩ = σ) :
    Continuous (pushSimplex g heq) := by
  refine continuous_induced_rng.mpr <| continuous_pi fun w ↦ ?_
  have hc : Continuous (fun x : StandardSimplex σ₀ ↦ x.1 (g⁻¹ • w)) :=
    (continuous_apply (g⁻¹ • w)).comp
      (continuous_induced_dom (f := fun x : StandardSimplex σ₀ ↦ (x.1 : V → ℝ)))
  exact hc.congr fun x ↦ by
    change x.1 (g⁻¹ • w) = Finsupp.mapDomain (g • ·) x.1 w
    have h := Finsupp.mapDomain_apply_of_injective (MulAction.injective g) x.1 (g⁻¹ • w)
    simpa [smul_inv_smul] using h.symm

private lemma map_inv_smul_eq {G : Type*} [Group G] [MulAction G V] {g : G}
    {σ₀ σ : Finset V} (heq : σ₀.map ⟨(g • ·), MulAction.injective g⟩ = σ) :
    σ.map ⟨(g⁻¹ • ·), MulAction.injective g⁻¹⟩ = σ₀ := by rw [← heq, Finset.map_map]; ext w; simp

private noncomputable def pullSimplex {G : Type*} [Group G] [MulAction G V] (g : G)
    {σ₀ σ : Finset V} (heq : σ₀.map ⟨(g • ·), MulAction.injective g⟩ = σ)
    (x : StandardSimplex σ) : StandardSimplex σ₀ := pushSimplex g⁻¹ (map_inv_smul_eq heq) x

private lemma pullSimplex_pushSimplex {G : Type*} [Group G] [MulAction G V] (g : G)
    {σ₀ σ : Finset V} (heq : σ₀.map ⟨(g • ·), MulAction.injective g⟩ = σ)
    (x : StandardSimplex σ₀) : pullSimplex g heq (pushSimplex g heq x) = x := Subtype.ext <| by
  change Finsupp.mapDomain (g⁻¹ • ·) (Finsupp.mapDomain (g • ·) x.1) = x.1
  rw [← Finsupp.mapDomain_comp,
    show ((g⁻¹ • ·) ∘ (g • ·) : V → V) = id from funext (inv_smul_smul g), Finsupp.mapDomain_id]

private lemma pushSimplex_pullSimplex {G : Type*} [Group G] [MulAction G V] (g : G)
    {σ₀ σ : Finset V} (heq : σ₀.map ⟨(g • ·), MulAction.injective g⟩ = σ)
    (x : StandardSimplex σ) : pushSimplex g heq (pullSimplex g heq x) = x := Subtype.ext <| by
  change Finsupp.mapDomain (g • ·) (Finsupp.mapDomain (g⁻¹ • ·) x.1) = x.1
  rw [← Finsupp.mapDomain_comp,
    show ((g • ·) ∘ (g⁻¹ • ·) : V → V) = id from funext (smul_inv_smul g), Finsupp.mapDomain_id]

private noncomputable def toSkelOfNe {R : AbstractSimplicialComplex V} {n : ℕ}
    {σ : Finset V} (hσ : σ ∈ R) (hc : σ.card = n + 2)
    (x : StandardSimplex σ) (hne : x.1.support ≠ σ) : (R.skeleton n).Realization :=
  ⟨x.1, TauCeti.mem_standardGeometricComplex_space_iff.mpr
    ⟨StandardSimplex.nonneg x, StandardSimplex.sum_eq_one x,
      mem_skeleton.mpr ⟨R.isRelLowerSet_faces.mem_of_le hσ (StandardSimplex.support_subset x)
        (Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
          have hs := StandardSimplex.sum_eq_one x; simp [h0] at hs),
        by have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨StandardSimplex.support_subset x, hne⟩); omega⟩⟩⟩

private def HasFinitePrototypes {G : Type*} [Group G] [MulAction G V]
    (Y R : AbstractSimplicialComplex V) [IsSimplicialAction Y G] (n : ℕ)
    (r : C((R.skeleton n).Realization, Y.Realization)) : Prop :=
  let _ : MulAction G Y.Realization := realizationMulAction Y G
  ∃ P : Set (Σ σ₀ : Face (R.skeleton n), C(StandardSimplex σ₀.1, Y.Realization)),
    P.Finite ∧ ∀ σ : Face (R.skeleton n), ∃ p ∈ P, ∃ (g : G)
      (heq : p.1.1.map ⟨(g • ·), MulAction.injective g⟩ = σ.1),
      ∀ x : StandardSimplex p.1.1,
        r (faceInclusion (R.skeleton n) σ (pushSimplex g heq x)) = g • p.2 x

private noncomputable def bdPullMap {G : Type*} [Group G] [MulAction G V]
    (Y R : AbstractSimplicialComplex V) [IsSimplicialAction Y G] {n : ℕ}
    (rn : C((R.skeleton n).Realization, Y.Realization))
    (σ₀ : Face R) (hc₀ : σ₀.1.card = n + 2) (σ : Face R) (g : G)
    (heq : σ₀.1.map ⟨(g • ·), MulAction.injective g⟩ = σ.1) :
    C({x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1}, Y.Realization) := by
  let _ : MulAction G Y.Realization := realizationMulAction Y G
  have _ : ContinuousConstSMul G Y.Realization := continuousConstSMul_realization Y G
  have hcσ : σ.1.card = n + 2 := by rw [← heq, Finset.card_map]; exact hc₀
  have hne_push : ∀ x : {x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1},
      (pushSimplex g heq x.1).1.support ≠ σ.1 := fun x hsupp ↦ by
    change (Finsupp.mapDomain (g • ·) x.1.1).support = σ.1 at hsupp
    rw [support_mapDomain_injective (MulAction.injective g), ← heq] at hsupp
    exact x.2 (Finset.map_injective ⟨(g • ·), MulAction.injective g⟩ hsupp)
  have hcont_toSkel : Continuous
      (fun x : {x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1} ↦
        toSkelOfNe σ.2 hcσ (pushSimplex g heq x.1) (hne_push x)) := by
    rw [(isClosedEmbedding_realizationMap (R.skeleton_le n)).isInducing.continuous_iff]
    exact ((continuous_faceInclusion R σ).comp
      ((continuous_pushSimplex g heq).comp continuous_subtype_val)).congr fun x ↦
        Subtype.ext (by simp [toSkelOfNe, realizationMap_val, faceInclusion_val])
  exact ⟨fun x ↦ g⁻¹ • rn (toSkelOfNe σ.2 hcσ (pushSimplex g heq x.1) (hne_push x)),
    (continuous_const_smul g⁻¹).comp (rn.continuous.comp hcont_toSkel)⟩

private lemma finite_bdPullMapSet {G : Type*} [Group G] [MulAction G V]
    (Y R : AbstractSimplicialComplex V) [IsSimplicialAction Y G] [IsSimplicialAction R G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v)) {n : ℕ}
    (rn : C((R.skeleton n).Realization, Y.Realization))
    (hproto : HasFinitePrototypes (G := G) Y R n rn) (σ₀ : Face R) (hc₀ : σ₀.1.card = n + 2) :
    {b : C({x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1}, Y.Realization) |
      ∃ (σ : Face R) (g : G) (heq : σ₀.1.map ⟨(g • ·), MulAction.injective g⟩ = σ.1),
        b = bdPullMap Y R rn σ₀ hc₀ σ g heq}.Finite := by
  classical
  let _ : MulAction G Y.Realization := realizationMulAction Y G
  obtain ⟨P, hPfin, hPcov⟩ := hproto
  let Proper := {τ : Finset V // τ.Nonempty ∧ τ ⊂ σ₀.1}
  have _ : Finite Proper :=
    Finite.of_injective (fun τ : Proper ↦ (⟨τ.1, Finset.mem_powerset.mpr τ.2.2.subset⟩ :
      σ₀.1.powerset)) fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : σ₀.1.powerset → Finset V) h)
  have _ : Finite P := hPfin.to_subtype
  let S (τ : Proper) (p : P) := {s : G // p.1.1.1.map ⟨(s • ·), MulAction.injective s⟩ = τ.1}
  have _ : ∀ (τ : Proper) (p : P), Finite (S τ p) := fun τ p ↦
    (finite_smul_finset_eq hprop (R.isRelLowerSet_faces (R.skeleton_le n p.1.1.2)).1).to_subtype
  let Tuple := (τ : Proper) → Σ p : P, S τ p
  have _ : Finite Tuple := inferInstance
  let BSet := {b : C({x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1}, Y.Realization) |
    ∃ (σ : Face R) (g : G) (heq : σ₀.1.map ⟨(g • ·), MulAction.injective g⟩ = σ.1),
      b = bdPullMap Y R rn σ₀ hc₀ σ g heq}
  let evalT (t : Tuple) (x : {x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1}) : Y.Realization :=
    let τx : Proper := ⟨x.1.1.support,
      Finsupp.support_nonempty_iff.mpr (fun h0 ↦ by
        have hs := StandardSimplex.sum_eq_one x.1; simp [h0] at hs),
      Finset.ssubset_iff_subset_ne.mpr ⟨StandardSimplex.support_subset x.1, x.2⟩⟩
    (t τx).2.1 • (t τx).1.1.2 (pullSimplex (t τx).2.1 (t τx).2.2
      ⟨x.1.1, StandardSimplex.mem_convexHull_support x.1⟩)
  have htuple : ∀ b : BSet, ∃ t : Tuple, ∀ x, b.1 x = evalT t x := fun b ↦ by
    obtain ⟨σ, g, heq, hb⟩ := b.2
    have hτ_choice : ∀ τ : Proper, ∃ p : P, ∃ s : S τ p,
        ∀ (x : {x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1}) (hxτ : x.1.1.support = τ.1),
          b.1 x = s.1 • p.1.2 (pullSimplex s.1 s.2
            ⟨x.1.1, hxτ ▸ StandardSimplex.mem_convexHull_support x.1⟩) := fun τ ↦ by
      have hτR : τ.1 ∈ R := R.isRelLowerSet_faces.mem_of_le σ₀.2 τ.2.2.subset τ.2.1
      have hτ_card : τ.1.card ≤ n + 1 := by have := Finset.card_lt_card τ.2.2; omega
      let gτ : Face (R.skeleton n) := ⟨τ.1.map ⟨(g • ·), MulAction.injective g⟩,
        mem_skeleton.mpr ⟨IsSimplicialAction.smul_mem g hτR, by simpa using hτ_card⟩⟩
      obtain ⟨p, hpP, h, hh, hmatch⟩ := hPcov gτ
      let s : G := g⁻¹ * h
      have hs : p.1.1.map ⟨(s • ·), MulAction.injective s⟩ = τ.1 := by
        ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, s, mul_smul]
        refine ⟨fun ⟨a, ha, hwa⟩ ↦ ?_, fun hw ↦ ?_⟩
        · obtain ⟨u, hu, hue⟩ := Finset.mem_map.mp (hh ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩)
          change g • u = h • a at hue
          have hua : g⁻¹ • (h • a) = u := by rw [← hue, inv_smul_smul]
          rwa [← hwa, hua]
        · have hmem : g • w ∈ gτ.1 := Finset.mem_map.mpr ⟨w, hw, rfl⟩
          rw [← hh] at hmem; obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hmem
          change h • a = g • w at hae; exact ⟨a, ha, by rw [hae, inv_smul_smul]⟩
      refine ⟨⟨p, hpP⟩, ⟨s, hs⟩, fun x hxτ ↦ ?_⟩
      let y := pullSimplex s hs ⟨x.1.1, hxτ ▸ StandardSimplex.mem_convexHull_support x.1⟩
      have hval_eq : (pushSimplex h hh y).1 = (pushSimplex g heq x.1).1 := by
        change Finsupp.mapDomain (h • ·) (Finsupp.mapDomain (s⁻¹ • ·) x.1.1) =
          Finsupp.mapDomain (g • ·) x.1.1
        rw [← Finsupp.mapDomain_comp]; congr 1; funext w; simp [s, mul_smul]
      have hne_push : (pushSimplex g heq x.1).1.support ≠ σ.1 := fun hsupp ↦ by
        change (Finsupp.mapDomain (g • ·) x.1.1).support = σ.1 at hsupp
        rw [support_mapDomain_injective (MulAction.injective g), ← heq] at hsupp
        exact x.2 (Finset.map_injective ⟨(g • ·), MulAction.injective g⟩ hsupp)
      have hskel_eq : toSkelOfNe σ.2 (by rw [← heq, Finset.card_map]; exact hc₀)
          (pushSimplex g heq x.1) hne_push = faceInclusion (R.skeleton n) gτ (pushSimplex h hh y) :=
        Subtype.ext (by simp [toSkelOfNe, faceInclusion_val, hval_eq])
      rw [hb]
      change g⁻¹ • rn (toSkelOfNe σ.2 (by rw [← heq, Finset.card_map]; exact hc₀)
        (pushSimplex g heq x.1) hne_push) = s • p.2 y
      rw [hskel_eq, hmatch y, ← mul_smul]
    exact ⟨fun τ ↦ ⟨(hτ_choice τ).choose, (hτ_choice τ).choose_spec.choose⟩, fun x ↦
      (hτ_choice _).choose_spec.choose_spec x rfl⟩
  refine Finite.of_injective (fun b : BSet ↦ (htuple b).choose) fun b₁ b₂ h ↦
    Subtype.ext <| ContinuousMap.ext fun x ↦ ?_
  rw [(htuple b₁).choose_spec x, (htuple b₂).choose_spec x]; exact congrArg (fun t ↦ evalT t x) h

private lemma glue_skeleton_extension {R : AbstractSimplicialComplex V} {Z : Type*}
    [TopologicalSpace Z] (n : ℕ) (rn : C((R.skeleton n).Realization, Z))
    (topMap : (σ : Face R) → σ.1.card = n + 2 → C(StandardSimplex σ.1, Z))
    (htop_bd : ∀ (σ : Face R) (hc : σ.1.card = n + 2) (x : StandardSimplex σ.1)
      (hne : x.1.support ≠ σ.1), topMap σ hc x = rn (toSkelOfNe σ.2 hc x hne)) :
    ∃ r1 : C((R.skeleton (n + 1)).Realization, Z),
      (∀ (σ : Face (R.skeleton n)) (x : StandardSimplex σ.1),
        r1 (faceInclusion (R.skeleton (n + 1)) ⟨σ.1, skeleton_mono le_rfl (Nat.le_succ n) σ.2⟩ x) =
          rn (faceInclusion (R.skeleton n) σ x)) ∧
      (∀ (σ : Face R) (hc : σ.1.card = n + 2) (x : StandardSimplex σ.1),
        r1 (faceInclusion (R.skeleton (n + 1)) ⟨σ.1, mem_skeleton.mpr ⟨σ.2, by omega⟩⟩ x) =
          topMap σ hc x) := by
  classical
  have htop_congr : ∀ {σ₁ σ₂ : Face R} (_ : σ₁ = σ₂) (hc₁ : σ₁.1.card = n + 2)
      (hc₂ : σ₂.1.card = n + 2) (a : StandardSimplex σ₁.1) (b : StandardSimplex σ₂.1),
      a.1 = b.1 → topMap σ₁ hc₁ a = topMap σ₂ hc₂ b := by
    rintro σ₁ _ rfl hc₁ _ a b hab; exact congrArg (topMap σ₁ hc₁) (Subtype.ext hab)
  let toSkelLe (x : (R.skeleton (n + 1)).Realization) (h : x.1.support.card ≤ n + 1) :
      (R.skeleton n).Realization :=
    ⟨x.1, TauCeti.mem_standardGeometricComplex_space_iff.mpr
      ⟨(TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).1,
        (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.1,
        mem_skeleton.mpr
          ⟨R.skeleton_le (n + 1) (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2, h⟩⟩⟩
  have hface_card : ∀ (x : (R.skeleton (n + 1)).Realization),
      ¬ x.1.support.card ≤ n + 1 → x.1.support.card = n + 2 := fun x hnot ↦ by
    have := (mem_skeleton.mp (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2).2; omega
  let rFun (x : (R.skeleton (n + 1)).Realization) : Z :=
    if h : x.1.support.card ≤ n + 1 then rn (toSkelLe x h)
    else topMap ⟨x.1.support, R.skeleton_le (n + 1) (support_mem _ x)⟩ (hface_card x h)
      ⟨x.1, by simpa only [carrier_val] using mem_convexHull_carrier _ x⟩
  have hface_lo : ∀ (σ : Face (R.skeleton n)) (x : StandardSimplex σ.1),
      rFun (faceInclusion (R.skeleton (n + 1)) ⟨σ.1, skeleton_mono le_rfl (Nat.le_succ n) σ.2⟩ x) =
        rn (faceInclusion (R.skeleton n) σ x) := fun σ x ↦ by
    have hxcard : (faceInclusion (R.skeleton (n + 1))
        ⟨σ.1, skeleton_mono le_rfl (Nat.le_succ n) σ.2⟩ x).1.support.card ≤ n + 1 := by
      rw [faceInclusion_val]
      exact (Finset.card_le_card (StandardSimplex.support_subset x)).trans (mem_skeleton.mp σ.2).2
    simp only [rFun, hxcard, ↓reduceDIte]
    exact congrArg rn (Subtype.ext (by simp [toSkelLe, faceInclusion_val]))
  have hface_top : ∀ (τ : Face R) (hc : τ.1.card = n + 2) (x : StandardSimplex τ.1),
      rFun (faceInclusion (R.skeleton (n + 1)) ⟨τ.1, mem_skeleton.mpr ⟨τ.2, by omega⟩⟩ x) =
        topMap τ hc x := fun τ hc x ↦ by
    set fx := faceInclusion (R.skeleton (n + 1)) ⟨τ.1, mem_skeleton.mpr ⟨τ.2, by omega⟩⟩ x
    have hfx : fx.1 = x.1 := faceInclusion_val _ _ _
    by_cases hle : fx.1.support.card ≤ n + 1
    · simp only [rFun, hle, ↓reduceDIte]
      have hne : x.1.support ≠ τ.1 := fun hq ↦ by rw [hfx, hq, hc] at hle; omega
      rw [htop_bd τ hc x hne]; exact congrArg rn (Subtype.ext (by simp [toSkelLe, toSkelOfNe, hfx]))
    · simp only [rFun, hle, ↓reduceDIte]
      have hsupp : fx.1.support = τ.1 :=
        Finset.eq_of_subset_of_card_le (hfx ▸ StandardSimplex.support_subset x) (by omega)
      exact htop_congr (Subtype.ext hsupp) (hface_card fx hle) hc _ x hfx
  have hcont_r : Continuous rFun := by
    rw [continuous_iff_faceInclusion]; intro σ; obtain ⟨hσR, hσ_card⟩ := mem_skeleton.mp σ.2
    by_cases hle : σ.1.card ≤ n + 1
    · let τn : Face (R.skeleton n) := ⟨σ.1, mem_skeleton.mpr ⟨hσR, hle⟩⟩
      exact (rn.continuous.comp (continuous_faceInclusion (R.skeleton n) τn)).congr
        fun x ↦ (hface_lo τn x).symm
    · have hc : σ.1.card = n + 2 := by omega
      exact (topMap ⟨σ.1, hσR⟩ hc).continuous.congr fun x ↦ (hface_top ⟨σ.1, hσR⟩ hc x).symm
  exact ⟨⟨rFun, hcont_r⟩, hface_lo, hface_top⟩

private lemma retraction_skeleton_step {G : Type*} [Group G] [MulAction G V]
    (Y R : AbstractSimplicialComplex V) [IsSimplicialAction Y G] [IsSimplicialAction R G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hfinR : let _ : MulAction G (Face R) := faceMulAction R G
      Finite (MulAction.orbitRel.Quotient G (Face R)))
    {m n : ℕ} (hnm : n < m) (hconnY : TopologicalSpace.IsConnBelow m Y.Realization)
    (rn : C((R.skeleton n).Realization, Y.Realization))
    (hrn_fix : ∀ x : (R.skeleton n).Realization, x.1.support ∈ Y → (rn x).1 = x.1)
    (hproto : HasFinitePrototypes (G := G) Y R n rn) :
    ∃ r1 : C((R.skeleton (n + 1)).Realization, Y.Realization),
      (∀ x : (R.skeleton (n + 1)).Realization, x.1.support ∈ Y → (r1 x).1 = x.1) ∧
      HasFinitePrototypes (G := G) Y R (n + 1) r1 := by
  classical
  let _ : MulAction G Y.Realization := realizationMulAction Y G
  have _ : ContinuousConstSMul G Y.Realization := continuousConstSMul_realization Y G
  let _ : MulAction G (Face R) := faceMulAction R G
  have _ : Finite (MulAction.orbitRel.Quotient G (Face R)) := hfinR
  obtain ⟨P, hPfin, hPcov⟩ := hproto
  let rep (σ : Face R) : Face R := (Quotient.mk (MulAction.orbitRel G (Face R)) σ).out
  have hrep_rel : ∀ σ : Face R, ∃ g : G, g • rep σ = σ := fun σ ↦ by
    obtain ⟨g, hg⟩ :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G (Face R)) σ))
    change g • σ = rep σ at hg; exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  let gOf (σ : Face R) : G := (hrep_rel σ).choose
  have hgOf_eq : ∀ σ : Face R,
      (rep σ).1.map ⟨(gOf σ • ·), MulAction.injective (gOf σ)⟩ = σ.1 := fun σ ↦
    congrArg Subtype.val (hrep_rel σ).choose_spec
  have hrep_card : ∀ σ : Face R, (rep σ).1.card = σ.1.card := fun σ ↦ by
    rw [← hgOf_eq σ, Finset.card_map]
  let extOf (σ₀ : Face R) (hc₀ : σ₀.1.card = n + 2)
      (b : C({x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1}, Y.Realization)) :
      C(StandardSimplex σ₀.1, Y.Realization) :=
    (hconnY.exists_continuous_extend_standardSimplex hnm hc₀ b).choose
  have hextOf : ∀ (σ₀ : Face R) (hc₀ : σ₀.1.card = n + 2)
      (b : C({x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1}, Y.Realization))
      (x : {x : StandardSimplex σ₀.1 | x.1.support ≠ σ₀.1}), extOf σ₀ hc₀ b x.1 = b x :=
    fun σ₀ hc₀ b ↦ (hconnY.exists_continuous_extend_standardSimplex hnm hc₀ b).choose_spec
  let topMap (σ : Face R) (hc : σ.1.card = n + 2) : C(StandardSimplex σ.1, Y.Realization) :=
    if hY : σ.1 ∈ Y then ⟨faceInclusion Y ⟨σ.1, hY⟩, continuous_faceInclusion Y _⟩
    else ⟨fun x ↦ gOf σ • extOf (rep σ) ((hrep_card σ).trans hc)
        (bdPullMap Y R rn (rep σ) ((hrep_card σ).trans hc) σ (gOf σ) (hgOf_eq σ))
        (pullSimplex (gOf σ) (hgOf_eq σ) x),
      (continuous_const_smul _).comp ((extOf (rep σ) ((hrep_card σ).trans hc) _).continuous.comp
        (continuous_pushSimplex (gOf σ)⁻¹ (map_inv_smul_eq (hgOf_eq σ))))⟩
  have htop_bd : ∀ (σ : Face R) (hc : σ.1.card = n + 2) (x : StandardSimplex σ.1)
      (hne : x.1.support ≠ σ.1), topMap σ hc x = rn (toSkelOfNe σ.2 hc x hne) := fun σ hc x hne ↦ by
    by_cases hY : σ.1 ∈ Y
    · have hval : topMap σ hc x = faceInclusion Y ⟨σ.1, hY⟩ x := by
        dsimp only [topMap]; split_ifs; rfl
      have hxY : (toSkelOfNe σ.2 hc x hne).1.support ∈ Y :=
        Y.isRelLowerSet_faces.mem_of_le hY (StandardSimplex.support_subset x)
          (Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
            have hs := StandardSimplex.sum_eq_one x; change x.1 = 0 at h0; simp [h0] at hs)
      rw [hval]
      exact Subtype.ext <| (faceInclusion_val Y ⟨σ.1, hY⟩ x).trans
        (hrn_fix (toSkelOfNe σ.2 hc x hne) hxY).symm
    · have hval : topMap σ hc x = gOf σ • extOf (rep σ) ((hrep_card σ).trans hc)
          (bdPullMap Y R rn (rep σ) ((hrep_card σ).trans hc) σ (gOf σ) (hgOf_eq σ))
          (pullSimplex (gOf σ) (hgOf_eq σ) x) := by dsimp only [topMap]; split_ifs; rfl
      have hne_pull : (pullSimplex (gOf σ) (hgOf_eq σ) x).1.support ≠ (rep σ).1 := fun hq ↦ by
        have h1 : (pullSimplex (gOf σ) (hgOf_eq σ) x).1.support.card = x.1.support.card := by
          change (Finsupp.mapDomain ((gOf σ)⁻¹ • ·) x.1).support.card = x.1.support.card
          rw [support_mapDomain_injective (MulAction.injective _), Finset.card_map]
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨StandardSimplex.support_subset x, hne⟩)
        rw [hq, (hrep_card σ).trans hc] at h1; omega
      rw [hval, hextOf (rep σ) ((hrep_card σ).trans hc) _
        ⟨pullSimplex (gOf σ) (hgOf_eq σ) x, hne_pull⟩]
      change gOf σ • ((gOf σ)⁻¹ • rn _) = rn _; rw [smul_inv_smul]
      exact congrArg rn (Subtype.ext (by simp [toSkelOfNe, pushSimplex_pullSimplex]))
  obtain ⟨r1, hlo, htop⟩ := glue_skeleton_extension n rn topMap htop_bd
  have hr1_fix : ∀ x : (R.skeleton (n + 1)).Realization, x.1.support ∈ Y → (r1 x).1 = x.1 := by
    intro x hxY
    let σ := carrier (R.skeleton (n + 1)) x
    let xz : StandardSimplex σ.1 := ⟨x.1, mem_convexHull_carrier _ x⟩
    have hfx : faceInclusion (R.skeleton (n + 1)) σ xz = x := Subtype.ext (faceInclusion_val _ _ _)
    obtain ⟨hσR, hσ_card⟩ := mem_skeleton.mp σ.2
    by_cases hle : σ.1.card ≤ n + 1
    · have h1 := congrArg (fun z : Y.Realization ↦ z.1) <|
        (congrArg r1 hfx.symm).trans (hlo ⟨σ.1, mem_skeleton.mpr ⟨hσR, hle⟩⟩ xz)
      rw [h1]
      exact (hrn_fix (faceInclusion (R.skeleton n) ⟨σ.1, mem_skeleton.mpr ⟨hσR, hle⟩⟩ xz)
        (by simpa [faceInclusion_val] using hxY)).trans (faceInclusion_val _ _ _)
    · have hc : σ.1.card = n + 2 := by omega
      have hσY : σ.1 ∈ Y := by simpa [σ, carrier_val] using hxY
      have h1 := congrArg (fun z : Y.Realization ↦ z.1) <|
        (congrArg r1 hfx.symm).trans (htop ⟨σ.1, hσR⟩ hc xz)
      have hval : topMap ⟨σ.1, hσR⟩ hc xz = faceInclusion Y ⟨σ.1, hσY⟩ xz := by
        dsimp only [topMap]; split_ifs; rfl
      rw [h1, hval, faceInclusion_val]
  let Proto := Σ σ₀ : Face (R.skeleton (n + 1)), C(StandardSimplex σ₀.1, Y.Realization)
  let P₁ : Set Proto :=
    (fun p : Σ σ₀ : Face (R.skeleton n), C(StandardSimplex σ₀.1, Y.Realization) ↦
      (⟨⟨p.1.1, skeleton_mono le_rfl (Nat.le_succ n) p.1.2⟩, p.2⟩ : Proto)) '' P
  let TopQ := {q : MulAction.orbitRel.Quotient G (Face R) // q.out.1.card = n + 2}
  let P₂ : Set Proto := (fun q : {q : TopQ // q.1.out.1 ∈ Y} ↦
    (⟨⟨q.1.1.out.1, mem_skeleton.mpr ⟨q.1.1.out.2, by have := q.1.2; omega⟩⟩,
      ⟨faceInclusion Y ⟨q.1.1.out.1, q.2⟩, continuous_faceInclusion Y _⟩⟩ : Proto)) '' Set.univ
  let P₃ : Set Proto := ⋃ q : TopQ, (fun b ↦
    (⟨⟨q.1.out.1, mem_skeleton.mpr ⟨q.1.out.2, by omega⟩⟩, extOf q.1.out q.2 b⟩ : Proto)) ''
      {b | ∃ (σ : Face R) (g : G) (heq : q.1.out.1.map ⟨(g • ·), MulAction.injective g⟩ = σ.1),
        b = bdPullMap Y R rn q.1.out q.2 σ g heq}
  have hPnew_fin : (P₁ ∪ P₂ ∪ P₃).Finite :=
    ((hPfin.image _).union ((Set.toFinite _).image _)).union <| Set.finite_iUnion fun q ↦
      (finite_bdPullMapSet Y R hprop rn ⟨P, hPfin, hPcov⟩ q.1.out q.2).image _
  refine ⟨r1, hr1_fix, P₁ ∪ P₂ ∪ P₃, hPnew_fin, fun σ ↦ ?_⟩
  obtain ⟨hσR, hσ_card⟩ := mem_skeleton.mp σ.2
  by_cases hle : σ.1.card ≤ n + 1
  · obtain ⟨p, hpP, g, heq, hmatch⟩ := hPcov ⟨σ.1, mem_skeleton.mpr ⟨hσR, hle⟩⟩
    exact ⟨⟨⟨p.1.1, skeleton_mono le_rfl (Nat.le_succ n) p.1.2⟩, p.2⟩,
      Or.inl (Or.inl ⟨p, hpP, rfl⟩), g, heq, fun x ↦
        (hlo ⟨σ.1, mem_skeleton.mpr ⟨hσR, hle⟩⟩ (pushSimplex g heq x)).trans (hmatch x)⟩
  · have hc : σ.1.card = n + 2 := by omega
    let σR : Face R := ⟨σ.1, hσR⟩
    let q : TopQ := ⟨Quotient.mk (MulAction.orbitRel G (Face R)) σR, (hrep_card σR).trans hc⟩
    by_cases hY : σ.1 ∈ Y
    · have hrepY : q.1.out.1 ∈ Y := by
        have hinv := IsSimplicialAction.smul_mem (K := Y) (gOf σR)⁻¹ hY
        rwa [map_inv_smul_eq (hgOf_eq σR)] at hinv
      refine ⟨⟨⟨q.1.out.1, mem_skeleton.mpr ⟨q.1.out.2, by omega⟩⟩,
          ⟨faceInclusion Y ⟨q.1.out.1, hrepY⟩, continuous_faceInclusion Y _⟩⟩,
        Or.inl (Or.inr ⟨⟨q, hrepY⟩, Set.mem_univ _, rfl⟩), gOf σR, hgOf_eq σR, fun x ↦ ?_⟩
      rw [htop σR hc]
      have htopY : topMap σR hc (pushSimplex (gOf σR) (hgOf_eq σR) x) =
          faceInclusion Y ⟨σR.1, hY⟩ (pushSimplex (gOf σR) (hgOf_eq σR) x) := by
        dsimp only [topMap]; split_ifs with h
        · rfl
        · exact absurd hY h
      rw [htopY]; apply Subtype.ext; rw [faceInclusion_val, realizationMulAction_val]
      change (pushSimplex (gOf σR) (hgOf_eq σR) x).1 =
        Finsupp.mapDomain (gOf σR • ·) (faceInclusion Y ⟨q.1.out.1, hrepY⟩ x).1
      rw [faceInclusion_val]; rfl
    · let bσ := bdPullMap Y R rn q.1.out q.2 σR (gOf σR) (hgOf_eq σR)
      refine ⟨⟨⟨q.1.out.1, mem_skeleton.mpr ⟨q.1.out.2, by omega⟩⟩, extOf q.1.out q.2 bσ⟩,
        Or.inr (Set.mem_iUnion.mpr ⟨q, bσ, ⟨σR, gOf σR, hgOf_eq σR, rfl⟩, rfl⟩),
        gOf σR, hgOf_eq σR, fun x ↦ ?_⟩
      rw [htop σR hc]
      have htopN : topMap σR hc (pushSimplex (gOf σR) (hgOf_eq σR) x) =
          gOf σR • extOf (rep σR) ((hrep_card σR).trans hc)
            (bdPullMap Y R rn (rep σR) ((hrep_card σR).trans hc) σR (gOf σR) (hgOf_eq σR))
            (pullSimplex (gOf σR) (hgOf_eq σR) (pushSimplex (gOf σR) (hgOf_eq σR) x)) := by
        dsimp only [topMap]; split_ifs with h
        · exact absurd h hY
        · rfl
      rw [htopN, pullSimplex_pushSimplex]

private lemma exists_finitePrototype_retraction {G : Type*} [Group G] [MulAction G V]
    (Y R : AbstractSimplicialComplex V) [IsSimplicialAction Y G] [IsSimplicialAction R G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hfinV : Finite (MulAction.orbitRel.Quotient G V))
    (hfinR : let _ : MulAction G (Face R) := faceMulAction R G
      Finite (MulAction.orbitRel.Quotient G (Face R)))
    {m : ℕ} (hconnY : TopologicalSpace.IsConnBelow m Y.Realization) :
    ∀ n ≤ m, ∃ r : C((R.skeleton n).Realization, Y.Realization),
      (∀ x : (R.skeleton n).Realization, x.1.support ∈ Y → (r x).1 = x.1) ∧
      HasFinitePrototypes (G := G) Y R n r := by
  classical
  let _ : MulAction G Y.Realization := realizationMulAction Y G
  intro n; induction n with
  | zero =>
    intro _
    have h0 : R.skeleton 0 ≤ Y := fun σ hσ ↦ by
      obtain ⟨hσR, hcard⟩ := mem_skeleton.mp hσ; obtain ⟨v, hv⟩ := (R.isRelLowerSet_faces hσR).1
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hv)
        (by simpa using hcard)).symm ▸ Y.singleton_mem v
    let r0 : C((R.skeleton 0).Realization, Y.Realization) :=
      ⟨realizationMap h0, continuous_realizationMap h0⟩
    let mkProto (q : MulAction.orbitRel.Quotient G V) :
        Σ σ₀ : Face (R.skeleton 0), C(StandardSimplex σ₀.1, Y.Realization) :=
      let σ₀ : Face (R.skeleton 0) := ⟨{q.out}, mem_skeleton.mpr ⟨R.singleton_mem q.out, by simp⟩⟩
      ⟨σ₀, r0.comp ⟨faceInclusion (R.skeleton 0) σ₀, continuous_faceInclusion _ σ₀⟩⟩
    refine ⟨r0, fun x _ ↦ realizationMap_val h0 x, Set.range mkProto, Set.finite_range mkProto,
      fun σ ↦ ?_⟩
    obtain ⟨hσR, hcard⟩ := mem_skeleton.mp σ.2; obtain ⟨v, hv⟩ := (R.isRelLowerSet_faces hσR).1
    have hσ_eq : σ.1 = {v} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hv)
      (by simpa using hcard)).symm
    let q := Quotient.mk (MulAction.orbitRel G V) v
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
    have heq : ({q.out} : Finset V).map ⟨(g⁻¹ • ·), MulAction.injective g⁻¹⟩ = σ.1 := by
      rw [hσ_eq]; simp [inv_smul_eq_iff.mpr hg.symm]
    refine ⟨mkProto q, Set.mem_range_self q, g⁻¹, heq, fun x ↦ Subtype.ext ?_⟩
    change (r0 (faceInclusion (R.skeleton 0) σ (pushSimplex g⁻¹ heq x))).1 =
      (g⁻¹ • r0 (faceInclusion (R.skeleton 0) _ x)).1
    rw [realizationMulAction_val]
    simp only [r0, ContinuousMap.coe_mk, realizationMap_val, faceInclusion_val]; rfl
  | succ n ih =>
    intro hle; obtain ⟨rn, hrn_fix, hproto⟩ := ih (Nat.le_of_succ_le hle)
    exact retraction_skeleton_step Y R hprop hfinR hle hconnY rn hrn_fix hproto

private lemma dist_le_mul_simplicialMetricMap_ripsSkeleton (Y : AbstractSimplicialComplex V)
    [hconnY1 : Fact Y.oneSkeleton.Connected] {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hdimY : Y.dimension ≤ (m : WithBot ℕ∞))
    [Fact ((Y.oneSkeleton.ripsComplex d).skeleton m).oneSkeleton.Connected]
    (y₁ y₂ : Y.SimplicialMetric) :
    let hYRm := le_skeleton_of_dimension_le (Y.le_ripsComplex_oneSkeleton hd) hdimY
    dist y₁ y₂ ≤ (d : ℝ) * dist (simplicialMetricMap hYRm y₁) (simplicialMetricMap hYRm y₂) +
      (2 * (d : ℝ) + 2) := by
  let R := Y.oneSkeleton.ripsComplex d
  let hYRm := le_skeleton_of_dimension_le (Y.le_ripsComplex_oneSkeleton hd) hdimY
  obtain ⟨u₁, _, hy₁⟩ := exists_vertex_dist_le_one Y y₁
  obtain ⟨u₂, _, hy₂⟩ := exists_vertex_dist_le_one Y y₂
  have hι₁ :
      dist (simplicialMetricMap hYRm y₁) (SimplicialMetric.vertex (R.skeleton m) u₁) ≤ 1 := by
    rw [← simplicialMetricMap_vertex hYRm]; exact (dist_simplicialMetricMap_le hYRm y₁ _).trans hy₁
  have hι₂ :
      dist (simplicialMetricMap hYRm y₂) (SimplicialMetric.vertex (R.skeleton m) u₂) ≤ 1 := by
    rw [← simplicialMetricMap_vertex hYRm]; exact (dist_simplicialMetricMap_le hYRm y₂ _).trans hy₂
  have hv_rel : (Y.oneSkeleton.dist u₁ u₂ : ℝ) ≤
      (d : ℝ) * ((R.skeleton m).oneSkeleton.dist u₁ u₂ : ℝ) := by
    rw [oneSkeleton_skeleton R hm]
    exact_mod_cast SimpleGraph.dist_graph_le_mul_dist_rips hconnY1.out hd u₁ u₂
  have htY := dist_triangle4 y₁ (SimplicialMetric.vertex Y u₁) (SimplicialMetric.vertex Y u₂) y₂
  rw [dist_comm (SimplicialMetric.vertex Y u₂) y₂, dist_vertex] at htY
  have htR := dist_triangle4 (SimplicialMetric.vertex (R.skeleton m) u₁)
    (simplicialMetricMap hYRm y₁) (simplicialMetricMap hYRm y₂)
    (SimplicialMetric.vertex (R.skeleton m) u₂)
  rw [dist_comm (SimplicialMetric.vertex (R.skeleton m) u₁) (simplicialMetricMap hYRm y₁),
    dist_vertex] at htR
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

/-- **Bounded-Displacement Rips Retraction**: for an `m`-dimensional `(m - 1)`-connected
simplicial complex `Y` with connected locally finite `1`-skeleton and a proper cocompact simplicial
`G`-action (allowing torsion / finite vertex stabilizers), the `m`-skeleton of
`Y.oneSkeleton.ripsComplex d` (`m, d ≥ 1`) admits a continuous retraction onto `Y` that is a
quasi-isometric embedding on `SimplicialMetric`. -/
theorem exists_isQuasiIsometricEmbedding_retraction_ripsSkeleton
    {G : Type*} (Y : AbstractSimplicialComplex V)
    [hconnY1 : Fact Y.oneSkeleton.Connected] [Y.oneSkeleton.LocallyFinite]
    [Group G] [MulAction G V] [Y.IsSimplicialAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hfin : (Y.quotient G).faces.Finite)
    {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hdimY : Y.dimension ≤ (m : WithBot ℕ∞))
    (hconnY : TopologicalSpace.IsConnBelow m Y.Realization) :
    let R := Y.oneSkeleton.ripsComplex d
    have _ : Fact R.oneSkeleton.Connected :=
      ⟨SimpleGraph.oneSkeleton_ripsComplex_connected Y.oneSkeleton hconnY1.out hd⟩
    have _ : Fact (R.skeleton m).oneSkeleton.Connected := by
      rwa [oneSkeleton_skeleton R hm]
    ∃ (L₀ C₀ : ℝ) (r : C((R.skeleton m).SimplicialMetric, Y.SimplicialMetric)),
      Metric.IsQuasiIsometricEmbedding L₀ C₀ r ∧
      r.comp (simplicialMetricMap (le_skeleton_of_dimension_le
        (Y.le_ripsComplex_oneSkeleton hd) hdimY)) = ContinuousMap.id _ := by
  classical
  let R := Y.oneSkeleton.ripsComplex d
  have hconnR := SimpleGraph.oneSkeleton_ripsComplex_connected Y.oneSkeleton hconnY1.out hd
  have _ : Fact R.oneSkeleton.Connected := ⟨hconnR⟩
  have hsk1 : (R.skeleton m).oneSkeleton = R.oneSkeleton := oneSkeleton_skeleton R hm
  have _ : Fact (R.skeleton m).oneSkeleton.Connected := ⟨by rwa [hsk1]⟩
  have hlfR := SimpleGraph.locallyFiniteOneSkeletonRipsComplex Y.oneSkeleton hconnY1.out d
  have _ : (R.skeleton m).oneSkeleton.LocallyFinite := by rwa [hsk1]
  have hfinV := finite_orbitRel_quotient_of_finite_quotient Y G hfin
  have hfinR := SimpleGraph.finite_faceOrbit_ripsComplex Y.oneSkeleton hconnY1.out G hfinV d
  obtain ⟨rm, hrm_fix, P, hPfin, hPcov⟩ :=
    exists_finitePrototype_retraction Y R hprop hfinV hfinR hconnY m le_rfl
  let eY := Y.simplicialMetricHomeomorph (finite_faces_closedStar_of_locallyFinite Y)
  let eRm := (R.skeleton m).simplicialMetricHomeomorph
    (finite_faces_closedStar_of_locallyFinite (R.skeleton m))
  let r : C((R.skeleton m).SimplicialMetric, Y.SimplicialMetric) :=
    ⟨fun z ↦ eY (rm (eRm.symm z)), eY.continuous.comp (rm.continuous.comp eRm.symm.continuous)⟩
  let hYRm : Y ≤ R.skeleton m :=
    le_skeleton_of_dimension_le (Y.le_ripsComplex_oneSkeleton hd) hdimY
  let ι : C(Y.SimplicialMetric, (R.skeleton m).SimplicialMetric) := simplicialMetricMap hYRm
  have hret : r.comp ι = ContinuousMap.id _ := ContinuousMap.ext fun y ↦
    SimplicialMetric.ext <| Subtype.ext <| by
      have hsupp : (ι y).toRealization.1.support ∈ Y := by
        simpa [ι, simplicialMetricMap_apply, realizationMap_val] using support_mem Y y.toRealization
      change (rm (ι y).toRealization).1 = y.toRealization.1
      exact (hrm_fix (ι y).toRealization hsupp).trans (realizationMap_val hYRm y.toRealization)
  have hbound_p : ∀ p : Σ σ₀ : Face (R.skeleton m), C(StandardSimplex σ₀.1, Y.Realization),
      ∃ Dp : ℝ, 0 ≤ Dp ∧ ∀ x : StandardSimplex p.1.1,
        dist (ι (SimplicialMetric.ofRealization (p.2 x)))
          (SimplicialMetric.ofRealization (faceInclusion (R.skeleton m) p.1 x)) ≤ Dp := fun p ↦ by
    have hcont : Continuous (fun x : StandardSimplex p.1.1 ↦
        dist (ι (SimplicialMetric.ofRealization (p.2 x)))
          (SimplicialMetric.ofRealization (faceInclusion (R.skeleton m) p.1 x))) :=
      (ι.continuous.comp ((continuous_ofRealization Y).comp p.2.continuous)).dist
        ((continuous_ofRealization (R.skeleton m)).comp (continuous_faceInclusion _ p.1))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x ↦
      have habs : |dist (ι (SimplicialMetric.ofRealization (p.2 x)))
          (SimplicialMetric.ofRealization (faceInclusion (R.skeleton m) p.1 x))| ≤ M := by
        simpa [Real.norm_eq_abs] using hM x (Set.mem_univ x)
      (le_abs_self _).trans (habs.trans (le_max_left _ _))⟩
  let D : ℝ := ∑ p ∈ hPfin.toFinset, (hbound_p p).choose
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun p _ ↦ (hbound_p p).choose_spec.1
  have hdisp : ∀ z : (R.skeleton m).SimplicialMetric, dist (ι (r z)) z ≤ D := fun z ↦ by
    let σ := carrier (R.skeleton m) z.toRealization
    let xz : StandardSimplex σ.1 := ⟨z.toRealization.1, mem_convexHull_carrier _ z.toRealization⟩
    obtain ⟨p, hpP, g, heq, hmatch⟩ := hPcov σ
    let x₀ := pullSimplex g heq xz
    have hz_eq : z = (R.skeleton m).simplicialActionIso G g
        (SimplicialMetric.ofRealization (faceInclusion (R.skeleton m) p.1 x₀)) :=
      SimplicialMetric.ext <| Subtype.ext <| by
        rw [simplicialActionIso_apply, SimplicialMetric.toRealization_ofRealization]
        let _ : MulAction G (R.skeleton m).Realization := realizationMulAction (R.skeleton m) G
        change z.toRealization.1 = (g • faceInclusion (R.skeleton m) p.1 x₀).1
        rw [realizationMulAction_val (R.skeleton m) g, faceInclusion_val]
        change z.toRealization.1 = (pushSimplex g heq x₀).1; rw [pushSimplex_pullSimplex]
    have hιrz_eq : ι (r z) = (R.skeleton m).simplicialActionIso G g
        (ι (SimplicialMetric.ofRealization (p.2 x₀))) :=
      SimplicialMetric.ext <| Subtype.ext <| by
        rw [simplicialActionIso_apply, SimplicialMetric.toRealization_ofRealization]
        let _ : MulAction G (R.skeleton m).Realization := realizationMulAction (R.skeleton m) G
        change (ι (r z)).toRealization.1 =
          (g • (ι (SimplicialMetric.ofRealization (p.2 x₀))).toRealization).1
        rw [realizationMulAction_val (R.skeleton m) g]
        simp only [ι, simplicialMetricMap_apply, SimplicialMetric.toRealization_ofRealization,
          realizationMap_val]
        have hfz : faceInclusion (R.skeleton m) σ (pushSimplex g heq x₀) = z.toRealization :=
          Subtype.ext (by rw [faceInclusion_val, pushSimplex_pullSimplex])
        have hrmz := hmatch x₀; rw [hfz] at hrmz
        change (rm z.toRealization).1 = _; rw [hrmz, realizationMulAction_val Y g]
    rw [hιrz_eq, hz_eq, ((R.skeleton m).simplicialActionIso G g).dist_eq]
    exact ((hbound_p p).choose_spec.2 x₀).trans
      (Finset.single_le_sum (fun q _ ↦ (hbound_p q).choose_spec.1) (hPfin.mem_toFinset.mpr hpP))
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let C₀ : ℝ := (d : ℝ) * (2 * D) + 2 * (d : ℝ) + 2
  refine ⟨(d : ℝ), C₀, r, ⟨hd_one, by positivity, fun z₁ z₂ ↦ ?_⟩, hret⟩
  have h1 : dist (ι (r z₁)) z₁ ≤ D := hdisp z₁
  have h2 : dist (ι (r z₂)) z₂ ≤ D := hdisp z₂
  have hlip : dist (ι (r z₁)) (ι (r z₂)) ≤ dist (r z₁) (r z₂) :=
    dist_simplicialMetricMap_le hYRm (r z₁) (r z₂)
  have htri_lo :
      dist z₁ z₂ ≤ dist (ι (r z₁)) z₁ + dist (ι (r z₁)) (ι (r z₂)) + dist (ι (r z₂)) z₂ := by
    have h := dist_triangle4 z₁ (ι (r z₁)) (ι (r z₂)) z₂; rwa [dist_comm z₁ (ι (r z₁))] at h
  have htri_hi :
      dist (ι (r z₁)) (ι (r z₂)) ≤ dist (ι (r z₁)) z₁ + dist z₁ z₂ + dist (ι (r z₂)) z₂ := by
    have h := dist_triangle4 (ι (r z₁)) z₁ z₂ (ι (r z₂)); rwa [dist_comm z₂ (ι (r z₂))] at h
  have hinv_le : (d : ℝ)⁻¹ * dist z₁ z₂ ≤ dist z₁ z₂ :=
    mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ hd_one)
  have hstep : dist (r z₁) (r z₂) ≤ (d : ℝ) * dist (ι (r z₁)) (ι (r z₂)) + (2 * (d : ℝ) + 2) :=
    dist_le_mul_simplicialMetricMap_ripsSkeleton Y hm hd hdimY (r z₁) (r z₂)
  have hlo : (d : ℝ)⁻¹ * dist z₁ z₂ - C₀ ≤ dist (r z₁) (r z₂) := by
    have h2D : 2 * D ≤ C₀ := by dsimp only [C₀]; nlinarith
    linarith
  have hhi : dist (r z₁) (r z₂) ≤ (d : ℝ) * dist z₁ z₂ + C₀ := by
    have hmul : (d : ℝ) * dist (ι (r z₁)) (ι (r z₂)) ≤ (d : ℝ) * (dist z₁ z₂ + 2 * D) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
    dsimp only [C₀]; linarith
  exact ⟨hlo, hhi⟩

end RipsSkeletonRetraction

/-! ### 4. `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Unconditional `[Nontrivial]` witness: `exists_isQuasiIsometricEmbedding_retraction_ripsSkeleton`
instantiated on `⊤ : AbstractSimplicialComplex (Fin 2)` with the trivial `PUnit` action at
`m = 1, d = 2`. -/
theorem witness_retraction_ripsSkeleton_top_fin_two :
    let Y : AbstractSimplicialComplex (Fin 2) := ⊤
    let R := Y.oneSkeleton.ripsComplex 2
    have _ : Fact Y.oneSkeleton.Connected := ⟨connected_oneSkeleton_top_fin_two⟩
    have _ : Fact R.oneSkeleton.Connected :=
      ⟨SimpleGraph.oneSkeleton_ripsComplex_connected Y.oneSkeleton
        connected_oneSkeleton_top_fin_two (by decide)⟩
    have _ : Fact (R.skeleton 1).oneSkeleton.Connected := by
      rwa [oneSkeleton_skeleton R (le_refl 1)]
    have hdim : Y.dimension ≤ (1 : WithBot ℕ∞) := by
      rw [dimension_le_iff]; intro σ _
      have hc : σ.card ≤ 2 := (Finset.card_le_univ σ).trans (by simp)
      exact_mod_cast (by omega : σ.card - 1 ≤ 1)
    Nontrivial Y.SimplicialMetric ∧
      ∃ (L₀ C₀ : ℝ) (r : C((R.skeleton 1).SimplicialMetric, Y.SimplicialMetric)),
        Metric.IsQuasiIsometricEmbedding L₀ C₀ r ∧
        r.comp (simplicialMetricMap (le_skeleton_of_dimension_le
          (Y.le_ripsComplex_oneSkeleton (by decide : 1 ≤ 2)) hdim)) = ContinuousMap.id _ := by
  let Y : AbstractSimplicialComplex (Fin 2) := ⊤
  have _ : Fact Y.oneSkeleton.Connected := ⟨connected_oneSkeleton_top_fin_two⟩
  let _ : Y.oneSkeleton.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let _ : MulAction PUnit.{1} (Fin 2) :=
    { smul := fun _ v ↦ v, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have _ : Y.IsSimplicialAction PUnit.{1} := ⟨fun _ σ hσ ↦ by
    have hmap : σ.map ⟨fun v ↦ v, Function.injective_id⟩ = σ := by ext v; simp
    simpa [SMul.smul, hmap] using hσ⟩
  have hcone : PreAbstractSimplicialComplex.IsCone Y.toPreAbstractSimplicialComplex (0 : Fin 2) :=
    ⟨Y.singleton_mem 0, fun σ _ ↦
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty 0 σ)⟩
  have _ : ContractibleSpace Y.Realization := contractibleSpace_realization_of_isCone hcone
  have hdim : Y.dimension ≤ (1 : WithBot ℕ∞) := by
    rw [dimension_le_iff]; intro σ _
    have hc : σ.card ≤ 2 := (Finset.card_le_univ σ).trans (by simp)
    exact_mod_cast (by omega : σ.card - 1 ≤ 1)
  exact ⟨inferInstance, exists_isQuasiIsometricEmbedding_retraction_ripsSkeleton (G := PUnit.{1}) Y
    (fun _ ↦ inferInstance) (Set.toFinite _) le_rfl (by decide) hdim
    (TopologicalSpace.IsConnBelow.of_contractibleSpace 1)⟩

/-- Sharpness witness for `locallyFiniteOneSkeletonOfProperCocompact`: on
`⊤ : AbstractSimplicialComplex ℤ` under left translation by `Multiplicative ℤ`, every vertex
stabilizer is trivial (hence finite) and `(Y.quotient (Multiplicative ℤ)).faces` is finite, yet
`Y.oneSkeleton` is not locally finite (showing that finitely many `G`-orbits of faces, rather than
merely finitely many vertex orbits, is needed). -/
theorem not_locallyFinite_oneSkeleton_top_int :
    let Y : AbstractSimplicialComplex ℤ := ⊤
    let _ : MulAction (Multiplicative ℤ) ℤ :=
      { smul := fun g v ↦ Multiplicative.toAdd g + v
        one_smul := fun v ↦ zero_add v
        mul_smul := fun g h v ↦ by
          change Multiplicative.toAdd (g * h) + v =
            Multiplicative.toAdd g + (Multiplicative.toAdd h + v)
          rw [toAdd_mul, add_assoc] }
    Y.IsSimplicialAction (Multiplicative ℤ) ∧
      (∀ v : ℤ, Finite (MulAction.stabilizer (Multiplicative ℤ) v)) ∧
      (Y.quotient (Multiplicative ℤ)).faces.Finite ∧
      IsEmpty Y.oneSkeleton.LocallyFinite := by
  let Y : AbstractSimplicialComplex ℤ := ⊤
  let _ : MulAction (Multiplicative ℤ) ℤ :=
    { smul := fun g v ↦ Multiplicative.toAdd g + v
      one_smul := fun v ↦ zero_add v
      mul_smul := fun g h v ↦ by
        change Multiplicative.toAdd (g * h) + v =
          Multiplicative.toAdd g + (Multiplicative.toAdd h + v)
        rw [toAdd_mul, add_assoc] }
  refine ⟨⟨fun _ _ hσ ↦ Finset.Nonempty.map hσ⟩, fun v ↦ ?_, ?_, ⟨fun hlf ↦ ?_⟩⟩
  · have : Subsingleton (MulAction.stabilizer (Multiplicative ℤ) v) :=
      ⟨fun a b ↦ Subtype.ext <| Multiplicative.toAdd.injective <| by
        have h1 : Multiplicative.toAdd a.1 + v = v := a.2
        have h2 : Multiplicative.toAdd b.1 + v = v := b.2; linarith⟩
    exact Finite.of_subsingleton
  · have : Subsingleton (MulAction.orbitRel.Quotient (Multiplicative ℤ) ℤ) :=
      ⟨fun q₁ q₂ ↦ by
        induction q₁ using Quotient.inductionOn with | h a =>
        induction q₂ using Quotient.inductionOn with | h b =>
        exact Quotient.sound ⟨Multiplicative.ofAdd (a - b), by
          change Multiplicative.toAdd (Multiplicative.ofAdd (a - b)) + b = a; simp⟩⟩
    have _ : Finite (Finset (MulAction.orbitRel.Quotient (Multiplicative ℤ) ℤ)) := inferInstance
    exact Set.toFinite _
  · have _ : Fintype (Y.oneSkeleton.neighborSet 0) := hlf 0
    have _ : Infinite (Y.oneSkeleton.neighborSet 0) :=
      Infinite.of_injective (fun n : ℕ ↦ (⟨(n : ℤ) + 1, by
        change (⊤ : AbstractSimplicialComplex ℤ).oneSkeleton.Adj 0 ((n : ℤ) + 1)
        rw [oneSkeleton_top, SimpleGraph.top_adj]; omega⟩ : Y.oneSkeleton.neighborSet 0))
        fun a b h ↦ by have hv : ((a : ℤ) + 1) = (b : ℤ) + 1 := congrArg Subtype.val h; omega
    exact not_finite (Y.oneSkeleton.neighborSet 0)

end Witnesses
end AbstractSimplicialComplex
