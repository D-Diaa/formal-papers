module

public import PaperLib.Geometry.Group.HyperbolicBoundaryAction
public import PaperLib.Geometry.Hyperbolic.ClosedManifold
public import PaperLib.GroupTheory.GeometricHyperbolic.GroupEnds
public import PaperLib.GroupTheory.GeometricHyperbolic.RipsHomology
public import PaperLib.GroupTheory.Index.FiniteIndexRigidity
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Cannon's Conjecture, Surface Separation, and One-Ended Boundaries

This module formalizes geometric actions on metric spaces, closed hyperbolic surface subgroups,
codimension-one subgroups, topological point separation, Cannon's conjecture, connectedness of the
Gromov boundary of a one-ended word-hyperbolic group under standard Lean axioms, the published
Markovic (2013) / Kahn--Markovic (2012) criterion for Cannon's conjecture, and unconditional
finite-group, two-ended, and free-group boundary results.

## Main definitions

- `PaperLib.TopologicalSpace.SeparatesPoints`: topological point separation in a complement.
- `PaperLib.MulAction.IsGeometricAction`, `PaperLib.Group.AdmitsGeometricAction`: proper cobounded
  isometric actions.
- `PaperLib.Subgroup.IsClosedHyperbolicSurfaceSubgroup`: closed orientable hyperbolic surface
  subgroups.
- `PaperLib.Subgroup.IsCodimensionOne`: codimension-one subgroups (`1 < e(G, H)`).
- `PaperLib.Group.HasEnoughQuasiconvexSurfaceSubgroups`,
  `PaperLib.Group.HasEnoughCodimOneSurfaceSubgroups`:
  quasiconvex (and codimension-one) surface separation on the Gromov boundary.
- `PaperLib.Group.CannonConjecture`: Cannon's conjecture for a word-hyperbolic group.

## Main results

- `PaperLib.Group.connectedSpace_gromovBoundary_of_isOneEnded`: one-ended hyperbolic groups have
  connected Gromov boundary.
- `PaperLib.Group.not_isOneEnded_int`: `Multiplicative ℤ` is two-ended, hence not one-ended.
- `PaperLib.Group.not_connectedSpace_gromovBoundary_freeGroup_fin2`: `FreeGroup (Fin 2)` has
  disconnected Gromov boundary for every finite symmetric generating set.
- `PaperLib.Group.markovic_kahn_cannon_criterion`: published Markovic--Kahn criterion for Cannon's
  conjecture (`megatheorem`), with unconditional finite-group base case
  `PaperLib.Group.markovic_kahn_cannon_criterion_of_finite`.
- `PaperLib.Group.beeker_lazarovich_sphere_boundary_criterion_of_finite`: unconditional
  finite-group sphere-boundary equivalence under standard Lean axioms.

## References

- V. Markovic, *Criterion for Cannon's conjecture*, Geom. Funct. Anal. 23 (2013), no. 3,
  1035--1061, DOI: `10.1007/s00039-013-0228-5`, Theorem 1.1.
- J. Kahn and V. Markovic, *Immersing almost geodesic surfaces in a closed hyperbolic three
  manifold*, Ann. of Math. (2) 175 (2012), no. 3, 1127--1190,
  DOI: `10.4007/annals.2012.175.3.4`, Theorem 1.1.
-/

public section
open PaperLib.Geometry.Hyperbolic

open Filter Function Metric Set Topology

universe u

namespace PaperLib

/-! ### 1. Topological Separation, Geometric Actions, and Surface Subgroup Predicates -/

section Carriers

/-- A subset `J ⊆ B` **separates** `x` and `y` in `B` if `x ∉ J`, `y ∉ J`, and `⟨x, hx⟩` and
`⟨y, hy⟩` lie in distinct connected components of `↥Jᶜ`. -/
@[expose] def TopologicalSpace.SeparatesPoints {B : Type*} [TopologicalSpace B]
    (J : Set B) (x y : B) : Prop :=
  ∃ (hx : x ∉ J) (hy : y ∉ J),
    connectedComponent (⟨x, hx⟩ : ↥Jᶜ) ≠ connectedComponent (⟨y, hy⟩ : ↥Jᶜ)

/-- An action of `G` on a pseudo-metric space `X` is **geometric** if it is isometric, metrically
proper on closed balls, and cobounded. -/
@[expose] def MulAction.IsGeometricAction (G X : Type*) [Group G] [PseudoMetricSpace X]
    [MulAction G X] : Prop :=
  IsIsometricSMul G X ∧
  (∀ (x₀ : X) (R : ℝ),
    {g : G | ((g • ·) '' Metric.closedBall x₀ R ∩ Metric.closedBall x₀ R).Nonempty}.Finite) ∧
  (∃ (x₀ : X) (R : ℝ), 0 ≤ R ∧ ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ R)

/-- A group `G` **admits a geometric action** on a pseudo-metric space `X` if there exists a
`MulAction G X` satisfying `PaperLib.MulAction.IsGeometricAction G X`. -/
@[expose] def Group.AdmitsGeometricAction (G X : Type*) [Group G] [PseudoMetricSpace X] : Prop :=
  ∃ (act : MulAction G X), @PaperLib.MulAction.IsGeometricAction G X _ _ act

/-- A subgroup `H ≤ G` is a **closed hyperbolic surface subgroup** if it is isomorphic to the
holonomy fundamental group `M.subgroup` of a closed orientable hyperbolic surface
`M : TauCeti.ClosedHypManifold 1`. -/
@[expose] def Subgroup.IsClosedHyperbolicSurfaceSubgroup {G : Type u} [Group G] (H : Subgroup G) :
    Prop :=
  ∃ M : TauCeti.ClosedHypManifold 1, Nonempty (H ≃* M.subgroup)

/-- A subgroup `H ≤ G` is **codimension-one** if the relative end count `Group.pairEndCount G H`
exceeds `1` (`1 < e(G, H)`). -/
@[expose] def Subgroup.IsCodimensionOne {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  1 < _root_.Group.pairEndCount G H

@[simp]
theorem Subgroup.isCodimensionOne_iff {G : Type u} [Group G] {H : Subgroup G} :
    PaperLib.Subgroup.IsCodimensionOne H ↔ 1 < _root_.Group.pairEndCount G H :=
  Iff.rfl

@[simp]
theorem TopologicalSpace.not_separatesPoints_self {B : Type*} [TopologicalSpace B]
    (J : Set B) (x : B) : ¬ PaperLib.TopologicalSpace.SeparatesPoints J x x := by
  rintro ⟨_, _, hne⟩
  exact hne rfl

/-- A word-hyperbolic group `G` (equipped with `hS : IsFiniteSymmGenSet S`) **contains enough
quasiconvex surface subgroups** if every pair of distinct points `ξ ≠ η` in `∂_∞(G, d_S)` is
separated in `∂_∞(G, d_S)` by the limit set `Λ(H)` of a word-quasiconvex closed hyperbolic surface
subgroup `H ≤ G`. -/
@[expose] def Group.HasEnoughQuasiconvexSurfaceSubgroups {G : Type u} [Group G] {S : Set G}
    (hS : _root_.Group.IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) : Prop :=
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  ∀ ξ η : Metric.GromovBoundary (1 : G), ξ ≠ η →
    ∃ H : Subgroup G, H.IsWordQuasiconvex ∧
      PaperLib.Subgroup.IsClosedHyperbolicSurfaceSubgroup H ∧
      let actHG : MulAction H G := MulAction.compHom G H.subtype
      PaperLib.TopologicalSpace.SeparatesPoints
        (@MulAction.limitSet H G _ hS.wordMetricSpace.toPseudoMetricSpace actHG
          (hG.isGromovHyperbolic hS) (1 : G)) ξ η

/-- A word-hyperbolic group `G` **contains enough quasiconvex codimension-one surface subgroups**
if every pair of distinct points `ξ ≠ η` in `∂_∞(G, d_S)` is separated in `∂_∞(G, d_S)` by the
limit set `Λ(H)` of a codimension-one word-quasiconvex closed hyperbolic surface subgroup
`H ≤ G`. -/
@[expose] def Group.HasEnoughCodimOneSurfaceSubgroups {G : Type u} [Group G] {S : Set G}
    (hS : _root_.Group.IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) : Prop :=
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  ∀ ξ η : Metric.GromovBoundary (1 : G), ξ ≠ η →
    ∃ H : Subgroup G, H.IsWordQuasiconvex ∧ PaperLib.Subgroup.IsCodimensionOne H ∧
      PaperLib.Subgroup.IsClosedHyperbolicSurfaceSubgroup H ∧
      let actHG : MulAction H G := MulAction.compHom G H.subtype
      PaperLib.TopologicalSpace.SeparatesPoints
        (@MulAction.limitSet H G _ hS.wordMetricSpace.toPseudoMetricSpace actHG
          (hG.isGromovHyperbolic hS) (1 : G)) ξ η

/-- **Cannon's Conjecture** for a word-hyperbolic group `G` (with generating set `hS`): if the
Gromov boundary `∂_∞(G, d_S)` is homeomorphic to `S²`, then `G` admits a geometric action on
hyperbolic `3`-space `TauCeti.HypSpace 2`. -/
@[expose] def Group.CannonConjecture {G : Type u} [Group G] {S : Set G}
    (hS : _root_.Group.IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) : Prop :=
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  Nonempty (Metric.GromovBoundary (1 : G) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    PaperLib.Group.AdmitsGeometricAction G (TauCeti.HypSpace 2)

end Carriers

/-! ### 2. Connectedness of the Gromov Boundary of a One-Ended Hyperbolic Group -/

namespace Group

open _root_.Group

private lemma dist_le_one_of_mulCayley_adj {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {x y : G} (hadj : (SimpleGraph.mulCayley S).Adj x y) :
    @dist G hS.wordMetricSpace.toDist x y ≤ 1 := by
  rw [hS.wordMetricSpace_dist, ← hS.dist_mulCayley_eq_cayleyWordDist]
  have hd : (SimpleGraph.mulCayley S).dist x y ≤ 1 :=
    SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
  exact_mod_cast hd

/-- **One-Ended Boundary Connectedness Theorem**: for any one-ended word-hyperbolic group `G`
with finite symmetric generating set `S ∋ 1`, the Gromov boundary `∂_∞(G, d_S)` is a connected
topological space (`ConnectedSpace`), proved unconditionally under standard Lean axioms. -/
theorem connectedSpace_gromovBoundary_of_isOneEnded {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (hone : IsOneEnded G) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    ConnectedSpace (Metric.GromovBoundary (1 : G)) := by
  classical
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : ProperSpace G := hS.properSpace_wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  let _ : Metric.IsRoughlyGeodesicFrom (1 : G) := hS.isRoughlyGeodesicFrom (1 : G)
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := G)
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  have hfg : Group.FG G := Group.fg_iff.mpr ⟨S, hS.closure_eq_top, hS.finite⟩
  have hinfG : Infinite G := by
    refine ⟨fun hfin ↦ ?_⟩
    have h0 : groupEndCount G = 0 := (groupEndCount_eq_zero_iff_finite (G := G)).mpr hfin
    rw [groupEndCount_def, isOneEnded_iff.mp hone] at h0
    exact one_ne_zero h0
  -- Step 1: Nonemptiness of `∂_∞(G, d_S)`
  have hneBd : Nonempty (Metric.GromovBoundary (1 : G)) := by
    have hex_far : ∀ n : ℕ, ∃ g : G, (n : ℝ) < dist (1 : G) g := fun n ↦ by
      have hdiff : ((Set.univ : Set G) \ Metric.closedBall (1 : G) (n : ℝ)).Infinite :=
        Set.infinite_univ.sdiff (hS.finite_closedBall_wordMetricSpace 1 n)
      obtain ⟨g, -, hg⟩ := hdiff.nonempty
      rw [Metric.mem_closedBall, dist_comm, not_le] at hg
      exact ⟨g, hg⟩
    choose g hg using hex_far
    have htend : Tendsto (fun n ↦ dist (1 : G) (g n)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge M
        exact ⟨N, fun n hn ↦ (hN.trans (Nat.cast_le.mpr hn)).trans (hg n).le⟩
    obtain ⟨φ, -, hseq⟩ :=
      Metric.exists_isGromovSeq_subseq_of_tendsto_dist
        (hS.isRoughlyGeodesicFromWith_one (1 : G)) htend
    exact ⟨Metric.GromovBoundary.mk (g ∘ φ) hseq⟩
  -- Step 2: Preconnectedness of `∂_∞(G, d_S)` via one-endedness of `mulCayley S`
  refine @ConnectedSpace.mk _ _ ⟨fun U V hUo hVo hcov ⟨ξ₀, _, hξ₀U⟩ ⟨η₀, _, hη₀V⟩ ↦ ?_⟩ hneBd
  by_contra hdisj
  have hUV_empty : ∀ ζ, ¬ (ζ ∈ U ∧ ζ ∈ V) := fun ζ hζ ↦ hdisj ⟨ζ, mem_univ ζ, hζ⟩
  have hUc : IsClosed U := by
    have hUeq : U = Vᶜ := Set.ext fun ζ ↦
      ⟨fun hU hV ↦ hUV_empty ζ ⟨hU, hV⟩,
       fun hnV ↦ (hcov (mem_univ ζ)).resolve_right hnV⟩
    rw [hUeq]; exact hVo.isClosed_compl
  have hVc : IsClosed V := by
    have hVeq : V = Uᶜ := Set.ext fun ζ ↦
      ⟨fun hV hU ↦ hUV_empty ζ ⟨hU, hV⟩,
       fun hnU ↦ (hcov (mem_univ ζ)).resolve_left hnU⟩
    rw [hVeq]; exact hUo.isClosed_compl
  -- Subclaim 2a: Bounded Gromov product between `U` and `V`
  have hprod_bdd : ∃ M₀ : ℝ, ∀ ξ ∈ U, ∀ η ∈ V,
      Metric.boundaryGromovProduct (1 : G) ξ η ≤ ENNReal.ofReal M₀ := by
    by_contra! hunb
    choose ξ hξU η hηV hgt using fun n : ℕ ↦ hunb (n : ℝ)
    obtain ⟨ζ, -, φ, hφ, hlimξ⟩ :=
      (Metric.seqCompactSpace_gromovBoundary
        (hS.isRoughlyGeodesicFromWith_one (1 : G))).isSeqCompact_univ
        (x := ξ) (fun _ ↦ mem_univ _)
    have hζU : ζ ∈ U := hUc.mem_of_tendsto hlimξ (Eventually.of_forall fun k ↦ hξU (φ k))
    have hlimη : Tendsto (η ∘ φ) atTop (𝓝 ζ) := by
      refine Metric.tendsto_gromovBoundary_iff.mpr
        (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_)
      let r' : NNReal := ⟨(r : ℝ) + 2 * δ + 1, by linarith [r.coe_nonneg]⟩
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        ((ENNReal.tendsto_nhds_top_iff_nnreal.mp
          (Metric.tendsto_gromovBoundary_iff.mp hlimξ)) r')
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((r : ℝ) + 2 * δ + 1)
      refine eventually_atTop.mpr ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have h1 : ENNReal.ofReal ((r : ℝ) + 2 * δ + 1) <
          Metric.boundaryGromovProduct (1 : G) (ξ (φ k)) ζ := by
        rw [show (r : ℝ) + 2 * δ + 1 = (r' : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
        exact hN₁ k ((le_max_left _ _).trans hk)
      have h2 : ENNReal.ofReal ((r : ℝ) + 2 * δ + 1) <
          Metric.boundaryGromovProduct (1 : G) (η (φ k)) (ξ (φ k)) := by
        rw [Metric.boundaryGromovProduct_comm]
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
          (hN₂.trans (Nat.cast_le.mpr (((le_max_right N₁ N₂).trans hk).trans (hφ.id_le k)))))
          (hgt (φ k))
      have htri := Metric.min_extGromovProduct_le hδ (1 : G)
        (.inr 1 (η (φ k))) (.inr 1 (ξ (φ k))) (.inr 1 ζ)
      simp only [Metric.extGromovProduct_inr_inr] at htri
      have hmin : ENNReal.ofReal ((r : ℝ) + 1) + ENNReal.ofReal (2 * δ) <
          Metric.boundaryGromovProduct (1 : G) (η (φ k)) ζ + ENNReal.ofReal (2 * δ) := by
        rw [← ENNReal.ofReal_add (by linarith [r.coe_nonneg]) (by positivity),
          show (r : ℝ) + 1 + 2 * δ = (r : ℝ) + 2 * δ + 1 by ring]
        exact lt_of_lt_of_le (lt_min h2 h1) htri
      refine lt_trans ?_ ((ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hmin)
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [r.coe_nonneg])).mpr
        (by linarith [r.coe_nonneg])
    have hζV : ζ ∈ V := hVc.mem_of_tendsto hlimη (Eventually.of_forall fun k ↦ hηV (φ k))
    exact hUV_empty ζ ⟨hζU, hζV⟩
  obtain ⟨M₀, hM₀⟩ := hprod_bdd
  -- Subclaim 2b: Open neighborhoods `U_ext, V_ext` in `GromovCompactification (1 : G)`
  let R₀ : ℝ := max M₀ 0 + 2 * δ + 3
  have hR₀_gt1 : 1 < R₀ := by dsimp only [R₀]; linarith [le_max_right M₀ 0]
  let U_ext : Set (Metric.GromovCompactification (1 : G)) :=
    ⋃ ξ ∈ U, interior (Metric.gromovNbhd (1 : G) ξ R₀)
  let V_ext : Set (Metric.GromovCompactification (1 : G)) :=
    ⋃ η ∈ V, interior (Metric.gromovNbhd (1 : G) η R₀)
  have hU_open : IsOpen U_ext := isOpen_biUnion fun _ _ ↦ isOpen_interior
  have hV_open : IsOpen V_ext := isOpen_biUnion fun _ _ ↦ isOpen_interior
  have hcov_inr : Set.range (Metric.GromovCompactification.inr (1 : G)) ⊆ U_ext ∪ V_ext := by
    rintro _ ⟨ζ, rfl⟩
    rcases hcov (mem_univ ζ) with hζU | hζV
    · exact Or.inl (Set.mem_biUnion hζU
        (mem_interior_iff_mem_nhds.mpr (Metric.gromovNbhd_mem_nhds (1 : G) ζ R₀)))
    · exact Or.inr (Set.mem_biUnion hζV
        (mem_interior_iff_mem_nhds.mpr (Metric.gromovNbhd_mem_nhds (1 : G) ζ R₀)))
  obtain ⟨ξ_rad, hξ_rad_pos, hcompl_sub⟩ :=
    Metric.exists_ball_compl_subset_of_isOpen_gromovCompactification (1 : G)
      (hU_open.union hV_open) hcov_inr
  let N₀ : ℕ := ⌊ξ_rad⌋₊ + 1
  let K : Finset G := (hS.finite_closedBall_wordMetricSpace 1 N₀).toFinset
  have hmemK : ∀ g : G, g ∈ (K : Set G) ↔ dist (1 : G) g ≤ (N₀ : ℝ) := fun g ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Metric.mem_closedBall, dist_comm]
  have hout_mem : ∀ g : G, g ∉ (K : Set G) →
      Metric.GromovCompactification.inl (1 : G) g ∈ U_ext ∪ V_ext := fun g hgK ↦ by
    apply hcompl_sub
    refine ⟨g, ?_, rfl⟩
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_comm, not_lt]
    rw [hmemK, not_le] at hgK
    have hN₀_gt : ξ_rad < (N₀ : ℝ) := by dsimp only [N₀]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  -- Subclaim 2c: No Cayley edge outside `K` crosses between `U_ext` and `V_ext`
  have hno_cross : ∀ x y : G, dist x y ≤ 1 →
      Metric.GromovCompactification.inl (1 : G) x ∈ U_ext →
      Metric.GromovCompactification.inl (1 : G) y ∉ V_ext := by
    intro x y hdxy hxU hyV
    obtain ⟨ξ, hξU, hxξ⟩ := Set.mem_iUnion₂.mp hxU
    obtain ⟨η, hηV, hyη⟩ := Set.mem_iUnion₂.mp hyV
    have hxξ' : ENNReal.ofReal R₀ < Metric.extGromovProduct (1 : G) (.inl 1 x) (.inr 1 ξ) :=
      Metric.mem_gromovNbhd_iff.mp (interior_subset hxξ)
    have hyη' : ENNReal.ofReal R₀ < Metric.extGromovProduct (1 : G) (.inl 1 y) (.inr 1 η) :=
      Metric.mem_gromovNbhd_iff.mp (interior_subset hyη)
    have hstep := Metric.extGromovProduct_inl_le_add_dist (1 : G) x y (.inr 1 ξ)
    have hyξ' : ENNReal.ofReal (R₀ - 1) <
        Metric.extGromovProduct (1 : G) (.inl 1 y) (.inr 1 ξ) := by
      refine (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal (dist x y))
        ENNReal.ofReal_ne_top).mp ?_
      rw [← ENNReal.ofReal_add (by linarith) dist_nonneg]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) (hxξ'.trans_le hstep)
    have htri := Metric.min_extGromovProduct_le hδ (1 : G) (.inr 1 ξ) (.inl 1 y) (.inr 1 η)
    rw [Metric.extGromovProduct_comm (1 : G) (.inr 1 ξ) (.inl 1 y),
      Metric.extGromovProduct_inr_inr] at htri
    have hyη_wk : ENNReal.ofReal (R₀ - 1) <
        Metric.extGromovProduct (1 : G) (.inl 1 y) (.inr 1 η) :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hyη'
    have hupper := (lt_of_lt_of_le (lt_min hyξ' hyη_wk) htri).trans_le
      (add_le_add (hM₀ ξ hξU η hηV) le_rfl)
    have hsum : ENNReal.ofReal M₀ + ENNReal.ofReal (2 * δ) ≤
        ENNReal.ofReal (max M₀ 0 + 2 * δ) :=
      (add_le_add (ENNReal.ofReal_le_ofReal (le_max_left M₀ 0)) le_rfl).trans_eq
        (ENNReal.ofReal_add (le_max_right M₀ 0) (by positivity)).symm
    have hlt := lt_of_lt_of_le hupper hsum
    have hge : ENNReal.ofReal (max M₀ 0 + 2 * δ) ≤ ENNReal.ofReal (R₀ - 1) :=
      ENNReal.ofReal_le_ofReal (by dsimp only [R₀]; linarith)
    exact not_lt_of_ge hge hlt
  let Γ := SimpleGraph.mulCayley S
  have hside_inv : ∀ ⦃x y : G⦄ (hx : x ∉ (K : Set G)) (hy : y ∉ (K : Set G)),
      Γ.Adj x y →
        (Metric.GromovCompactification.inl (1 : G) x ∈ U_ext) =
          (Metric.GromovCompactification.inl (1 : G) y ∈ U_ext) := by
    intro x y hx hy hadj
    have hd1 : dist x y ≤ 1 := dist_le_one_of_mulCayley_adj hS hadj
    have hd2 : dist y x ≤ 1 := by rw [dist_comm]; exact hd1
    refine propext ⟨fun hxU ↦ ?_, fun hyU ↦ ?_⟩
    · exact (hout_mem y hy).resolve_right (hno_cross x y hd1 hxU)
    · exact (hout_mem x hx).resolve_right (hno_cross y x hd2 hyU)
  let sideOf : Γ.ComponentCompl (K : Set G) → Prop :=
    SimpleGraph.ComponentCompl.lift
      (fun x _ ↦ Metric.GromovCompactification.inl (1 : G) x ∈ U_ext) hside_inv
  -- Subclaim 2d: Finiteness of `Γ.ComponentCompl (K : Set G)`
  have h1K : ((1 : G) : G) ∈ (K : Set G) := by rw [hmemK, dist_self]; positivity
  have hFinComp : Finite (Γ.ComponentCompl (K : Set G)) := by
    have hbnd := SimpleGraph.ComponentCompl.exists_adj_boundary_pair
      hS.connected_mulCayley.preconnected ⟨1, h1K⟩
    choose ck hck using hbnd
    let B1 : Set G := Metric.closedBall (1 : G) ((N₀ : ℝ) + 1)
    have hB1_fin : B1.Finite := hS.finite_closedBall_wordMetricSpace 1 ((N₀ : ℝ) + 1)
    have hmem_B1 : ∀ C : Γ.ComponentCompl (K : Set G), (ck C).1 ∈ B1 := fun C ↦ by
      rw [Metric.mem_closedBall, dist_comm]
      have hk := (hmemK (ck C).2).mp (hck C).2.1
      have hadj := dist_le_one_of_mulCayley_adj hS (hck C).2.2.symm
      linarith [dist_triangle (1 : G) (ck C).2 (ck C).1]
    let _ : Finite B1 := hB1_fin.to_subtype
    refine Finite.of_injective (fun C : Γ.ComponentCompl (K : Set G) ↦ (⟨(ck C).1, hmem_B1 C⟩ : B1))
      fun C₁ C₂ heq ↦ ?_
    have hv : (ck C₁).1 = (ck C₂).1 := Subtype.mk.inj heq
    by_contra hne
    exact Set.disjoint_left.mp (SimpleGraph.ComponentCompl.pairwise_disjoint hne)
      (hck C₁).1 (hv ▸ (hck C₂).1)
  -- Subclaim 2e: Produce infinite components `C_U` (in `U_ext`) and `C_V` (in `V_ext`)
  have hex_inf_comp : ∀ (W : Set (Metric.GromovCompactification (1 : G)))
      (ζ₀ : Metric.GromovBoundary (1 : G)),
      IsOpen W → Metric.GromovCompactification.inr (1 : G) ζ₀ ∈ W →
      ∃ C : Γ.ComponentCompl (K : Set G), (C : Set G).Infinite ∧
        ∃ x : G, ∃ hx : x ∉ (K : Set G), Γ.componentComplMk hx = C ∧
          Metric.GromovCompactification.inl (1 : G) x ∈ W := by
    intro W ζ₀ hWo hζW
    obtain ⟨w, hw, rfl⟩ := ζ₀.exists_rep
    have htendW := Metric.tendsto_inl_mk hw
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htendW (hWo.mem_nhds hζW))
    obtain ⟨M₂, hM₂⟩ := hw ((N₀ : ℝ) + 1)
    let M := max M₁ M₂
    let A : Set G := Set.range fun k : ℕ ↦ w (M + k)
    have hA_out : ∀ x ∈ A, x ∉ (K : Set G) := by
      rintro _ ⟨k, rfl⟩
      rw [hmemK, not_le]
      have hgp := hM₂ (M + k) ((le_max_right _ _).trans (Nat.le_add_right M k))
        (M + k) ((le_max_right _ _).trans (Nat.le_add_right M k))
      rw [Metric.gromovProduct_self] at hgp
      linarith
    have hA_W : ∀ x ∈ A, Metric.GromovCompactification.inl (1 : G) x ∈ W := by
      rintro _ ⟨k, rfl⟩
      exact hM₁ (M + k) ((le_max_left _ _).trans (Nat.le_add_right M k))
    have hA_inf : A.Infinite := by
      by_contra hAfin
      let FA : Finset G := Set.Finite.toFinset (Set.not_infinite.mp hAfin)
      let B : ℕ := FA.sup (cayleyWordLength S)
      obtain ⟨M₃, hM₃⟩ := hw ((B : ℝ) + 1)
      let k := M₃
      have hmemFA : w (M + k) ∈ FA :=
        (Set.Finite.mem_toFinset _).mpr ⟨k, rfl⟩
      have hle : dist (1 : G) (w (M + k)) ≤ (B : ℝ) := by
        rw [hS.wordMetricSpace_dist, cayleyWordDist_one_left]
        exact_mod_cast Finset.le_sup hmemFA
      have hgp := hM₃ (M + k) (Nat.le_add_left k M) (M + k) (Nat.le_add_left k M)
      rw [Metric.gromovProduct_self] at hgp
      linarith
    let fComp : A → Γ.ComponentCompl (K : Set G) :=
      fun a ↦ Γ.componentComplMk (hA_out a.1 a.2)
    have _ : Infinite A := hA_inf.to_subtype
    obtain ⟨C, hC_inf⟩ := Finite.exists_infinite_fiber fComp
    obtain ⟨a₀, ha₀⟩ := hC_inf.nonempty
    have ha₀C : Γ.componentComplMk (hA_out a₀.1 a₀.2) = C := ha₀
    refine ⟨C, ?_, a₀.1, hA_out a₀.1 a₀.2, ha₀C, hA_W a₀.1 a₀.2⟩
    have hsub : Subtype.val '' (fComp ⁻¹' {C}) ⊆ (C : Set G) := by
      rintro _ ⟨a, ha, rfl⟩
      have hmk : Γ.componentComplMk (hA_out a.1 a.2) = C := ha
      exact hmk ▸ Γ.componentComplMk_mem (hA_out a.1 a.2)
    exact ((Set.infinite_coe_iff.mp hC_inf).image Subtype.val_injective.injOn).mono hsub
  obtain ⟨CU, hCU_inf, xU, hxUK, rfl, hxU_mem⟩ := hex_inf_comp U_ext ξ₀ hU_open
    (Set.mem_biUnion hξ₀U
      (mem_interior_iff_mem_nhds.mpr (Metric.gromovNbhd_mem_nhds (1 : G) ξ₀ R₀)))
  obtain ⟨CV, hCV_inf, xV, hxVK, rfl, hxV_mem⟩ := hex_inf_comp V_ext η₀ hV_open
    (Set.mem_biUnion hη₀V
      (mem_interior_iff_mem_nhds.mpr (Metric.gromovNbhd_mem_nhds (1 : G) η₀ R₀)))
  have hCU_ne_CV : Γ.componentComplMk hxUK ≠ Γ.componentComplMk hxVK := by
    intro heq
    have hs : sideOf (Γ.componentComplMk hxUK) = sideOf (Γ.componentComplMk hxVK) :=
      congrArg sideOf heq
    have hsU : sideOf (Γ.componentComplMk hxUK) =
        (Metric.GromovCompactification.inl (1 : G) xU ∈ U_ext) := rfl
    have hsV : sideOf (Γ.componentComplMk hxVK) =
        (Metric.GromovCompactification.inl (1 : G) xV ∈ U_ext) := rfl
    rw [hsU, hsV] at hs
    have hxV_notU : Metric.GromovCompactification.inl (1 : G) xV ∉ U_ext := fun hxVU ↦
      hno_cross xV xV (by rw [dist_self]; exact zero_le_one) hxVU hxV_mem
    exact hxV_notU (hs ▸ hxU_mem)
  -- Contradict `(SimpleGraph.mulCayley S).endCount = 1`
  have hend1 : Γ.endCount = 1 := (isOneEnded_iff_endCount_mulCayley hS).mp hone
  have hcard_le := SimpleGraph.card_infinite_componentCompl_le_endCount Γ K
  rw [hend1] at hcard_le
  let c₁ : {C : Γ.ComponentCompl (K : Set G) // (C : Set G).Infinite} :=
    ⟨Γ.componentComplMk hxUK, hCU_inf⟩
  let c₂ : {C : Γ.ComponentCompl (K : Set G) // (C : Set G).Infinite} :=
    ⟨Γ.componentComplMk hxVK, hCV_inf⟩
  have hc_ne : c₁ ≠ c₂ := fun h ↦ hCU_ne_CV (Subtype.mk.inj h)
  have htwo : (2 : ℕ∞) ≤ ENat.card
      {C : Γ.ComponentCompl (K : Set G) // (C : Set G).Infinite} := by
    have hinj : Function.Injective (fun b : Bool ↦ if b then c₁ else c₂) := by
      intro b₁ b₂ hb; cases b₁ <;> cases b₂ <;> simp_all
    simpa using ENat.card_le_card_of_injective hinj
  exact absurd (htwo.trans hcard_le) (by decide)

/-! ### 3. Markovic--Kahn Criterion and Unconditional Base/Sharpness Cases -/

/-- **Markovic--Kahn Criterion for Cannon's Conjecture** (V. Markovic, *Criterion for Cannon's
conjecture*, Geom. Funct. Anal. 23 (2013), no. 3, 1035--1061, DOI: 10.1007/s00039-013-0228-5,
Theorem 1.1; J. Kahn and V. Markovic, *Immersing almost geodesic surfaces in a closed hyperbolic
three manifold*, Ann. of Math. (2) 175 (2012), no. 3, 1127--1190,
DOI: 10.4007/annals.2012.175.3.4, Theorem 1.1): a word-hyperbolic group `G` admits a geometric
action on `ℍ³` (`TauCeti.HypSpace 2`) if and only if `∂_∞(G, d_S) ≃ₜ S²` and `G` contains enough
quasiconvex surface subgroups. -/
megatheorem markovic_kahn_cannon_criterion {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    AdmitsGeometricAction G (TauCeti.HypSpace 2) ↔
      (Nonempty (Metric.GromovBoundary (1 : G) ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        HasEnoughQuasiconvexSurfaceSubgroups hS hG)

private lemma isEmpty_gromovBoundary_of_finite {G : Type u} [Group G] [Finite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    IsEmpty (Metric.GromovBoundary (1 : G)) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  refine ⟨fun ξ ↦ ?_⟩
  obtain ⟨u, hu, -⟩ := Metric.GromovBoundary.exists_rep ξ
  let F : Finset G := Set.Finite.toFinset (Set.finite_univ (α := G))
  let B : ℕ := F.sup (cayleyWordLength S)
  obtain ⟨N, hN⟩ := hu ((B : ℝ) + 1)
  have hprod := hN N le_rfl N le_rfl
  have hle : Metric.gromovProduct (1 : G) (u N) (u N) ≤ (B : ℝ) := by
    rw [Metric.gromovProduct_self, hS.wordMetricSpace_dist, cayleyWordDist_one_left]
    exact_mod_cast Finset.le_sup (Set.Finite.mem_toFinset _ |>.mpr (mem_univ (u N)))
  linarith

private lemma nonempty_sphere_fin3 :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0)
  refine ⟨⟨v, ?_⟩⟩
  rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L2]
  simp [v]

/-- Unmarked base case of `markovic_kahn_cannon_criterion` proved unconditionally under standard
Lean axioms for every finite group `G`. -/
theorem markovic_kahn_cannon_criterion_of_finite {G : Type u} [Group G] [Finite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    AdmitsGeometricAction G (TauCeti.HypSpace 2) ↔
      (Nonempty (Metric.GromovBoundary (1 : G) ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        HasEnoughQuasiconvexSurfaceSubgroups hS hG) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have hEmpty : IsEmpty (Metric.GromovBoundary (1 : G)) := isEmpty_gromovBoundary_of_finite hS hG
  have hnot_sphere : ¬ Nonempty (Metric.GromovBoundary (1 : G) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rintro ⟨e⟩
    obtain ⟨s₀⟩ := nonempty_sphere_fin3
    exact hEmpty.elim (e.symm s₀)
  have hnot_geom : ¬ AdmitsGeometricAction G (TauCeti.HypSpace 2) := by
    rintro ⟨act, _, _, x₀, R, hR0, hcov⟩
    let _ : MulAction G (TauCeti.HypSpace 2) := act
    let _ : Fintype G := Fintype.ofFinite G
    let o : TauCeti.HypSpace 2 := HyperboloidSpace.origin
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun g : G ↦ dist o (g • x₀)
    have hM0 : 0 ≤ M :=
      le_trans dist_nonneg (Finset.le_sup' (fun g : G ↦ dist o (g • x₀)) (Finset.mem_univ 1))
    let T : ℝ := M + R + 1
    let x : TauCeti.HypSpace 2 :=
      TauCeti.lorentzBoost (E := EuclideanSpace ℝ (Fin 2)) T • o
    have hdist_xo : dist x o = T := by
      refine Real.cosh_injOn (Set.mem_Ici.mpr dist_nonneg)
        (Set.mem_Ici.mpr (by dsimp only [T]; linarith)) ?_
      rw [dist_comm, HyperboloidSpace.cosh_dist, HyperboloidSpace.val_origin,
        TauCeti.HyperboloidSpace.toHyperboloid_smul,
        TauCeti.OrthochronousLorentz.coe_smul_hyperboloid,
        HyperboloidSpace.val_origin, TauCeti.lorentzBoost_apply_base,
        TauCeti.lorentzForm_apply]
      simp
    obtain ⟨g, hg⟩ := hcov x
    have hgo : dist o (g • x₀) ≤ M :=
      Finset.le_sup' (fun h : G ↦ dist o (h • x₀)) (Finset.mem_univ g)
    linarith [dist_triangle x (g • x₀) o, dist_comm o (g • x₀)]
  exact ⟨fun h ↦ absurd h hnot_geom, fun h ↦ absurd h.1 hnot_sphere⟩

/-- Unconditional finite-group sphere-boundary equivalence under standard Lean axioms: for every
finite word-hyperbolic group `G` and Rips scale `4δ + 4 < t`, both sides of the sphere-boundary
separation equivalence fail. -/
theorem beeker_lazarovich_sphere_boundary_criterion_of_finite {G : Type u} [Group G] [Finite G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G)
    {δ t : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    let ht : 0 < t := pos_of_hyperbolic_scale hS hδ ht_scale
    (Nonempty (Metric.GromovBoundary (1 : G) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      HasEnoughQuasiconvexSurfaceSubgroups hS hG) ↔
      (IsOneEnded G ∧
        Subsingleton (ReducedCohomologyAtInfinity hS t ht (ZMod 2) 1) ∧
        HasEnoughCodimOneSurfaceSubgroups hS hG) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have hEmpty : IsEmpty (Metric.GromovBoundary (1 : G)) := isEmpty_gromovBoundary_of_finite hS hG
  have hnot_sphere : ¬ Nonempty (Metric.GromovBoundary (1 : G) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rintro ⟨e⟩
    obtain ⟨s₀⟩ := nonempty_sphere_fin3
    exact hEmpty.elim (e.symm s₀)
  have hnot_one : ¬ IsOneEnded G := by
    intro hone
    have hfg : Group.FG G := Group.fg_iff.mpr ⟨S, hS.closure_eq_top, hS.finite⟩
    have h0 : groupEndCount G = 0 := (groupEndCount_eq_zero_iff_finite (G := G)).mpr ‹Finite G›
    rw [groupEndCount_def, isOneEnded_iff.mp hone] at h0
    exact one_ne_zero h0
  exact ⟨fun h ↦ absurd h.1 hnot_sphere, fun h ↦ absurd h.1 hnot_one⟩

/-- Sharpness of `IsOneEnded` on `Multiplicative ℤ`: `Multiplicative ℤ` has `groupEndCount = 2`,
so `¬ IsOneEnded (Multiplicative ℤ)`. -/
theorem not_isOneEnded_int : ¬ IsOneEnded (Multiplicative ℤ) := by
  rw [isOneEnded_iff, ← groupEndCount_def, groupEndCount_int]
  decide

private lemma cayleyWordLength_freeGroupFin2 (w : FreeGroup (Fin 2)) :
    cayleyWordLength freeGroupFin2SymmGenSet w = w.toWord.length := by
  refine le_antisymm ?_ ?_
  · have hm : ∀ L : List (Fin 2 × Bool),
        FreeGroup.mk L ∈ cayleyBall freeGroupFin2SymmGenSet L.length := fun L ↦ by
      induction L with
      | nil => exact one_mem_cayleyBall one_mem_freeGroupFin2SymmGenSet 0
      | cons p L' ih =>
        have hp : FreeGroup.mk [p] ∈ freeGroupFin2SymmGenSet := by
          rcases p with ⟨i, b⟩
          fin_cases i <;> cases b <;>
            exact mem_freeGroupFin2SymmGenSet_iff.mpr (by simp [FreeGroup.of, FreeGroup.invRev])
        rw [List.length_cons, add_comm]
        change FreeGroup.mk [p] * FreeGroup.mk L' ∈
          cayleyBall freeGroupFin2SymmGenSet (1 + L'.length)
        rw [cayleyBall_add]
        exact ⟨FreeGroup.mk [p], by simpa using hp, FreeGroup.mk L', ih, rfl⟩
    have hmk := hm w.toWord
    rw [FreeGroup.mk_toWord] at hmk
    exact cayleyWordLength_le_of_mem hmk
  · have hb : ∀ (n : ℕ) (u : FreeGroup (Fin 2)),
        u ∈ cayleyBall freeGroupFin2SymmGenSet n → u.toWord.length ≤ n := fun n ↦ by
      induction n with
      | zero => intro u hu; rw [cayleyBall_zero, Set.mem_singleton_iff] at hu; subst hu; simp
      | succ n ih =>
        intro u hu; rw [cayleyBall_succ] at hu; obtain ⟨a, ha, s, hs, rfl⟩ := hu
        have hs_len : s.toWord.length ≤ 1 := by
          rcases mem_freeGroupFin2SymmGenSet_iff.mp hs with ⟨_, rfl⟩ | ⟨_, h⟩ | rfl <;>
            [simp; (rw [← inv_inv s, ← h]; simp); simp]
        rw [FreeGroup.toWord_mul]
        exact FreeGroup.reduce.red.length_le.trans
          (by rw [List.length_append]; have := ih a ha; omega)
    exact hb _ w (isFiniteSymmGenSet_freeGroupFin2SymmGenSet.mem_cayleyBall_cayleyWordLength w)

private lemma toWord_mk_replicate {α : Type*} [DecidableEq α] (a : α) (b : Bool) (n : ℕ) :
    (FreeGroup.mk (List.replicate n (a, b))).toWord = List.replicate n (a, b) := by
  rw [FreeGroup.toWord_mk]
  exact FreeGroup.IsReduced.reduce_eq (List.isChain_replicate_of_rel n (by simp))

private lemma gromovProduct_freeGroupFin2 (u v : FreeGroup (Fin 2)) :
    @Metric.gromovProduct (FreeGroup (Fin 2))
        isFiniteSymmGenSet_freeGroupFin2SymmGenSet.wordMetricSpace.toPseudoMetricSpace
        (1 : FreeGroup (Fin 2)) u v =
      (List.commonPrefixLength u.toWord v.toWord : ℝ) := by
  let _ : MetricSpace (FreeGroup (Fin 2)) :=
    isFiniteSymmGenSet_freeGroupFin2SymmGenSet.wordMetricSpace
  have hdist : ∀ x y : FreeGroup (Fin 2), dist x y = ((x⁻¹ * y).toWord.length : ℝ) := fun x y ↦ by
    change (cayleyWordDist freeGroupFin2SymmGenSet x y : ℝ) = _
    rw [cayleyWordDist_def, cayleyWordLength_freeGroupFin2]
  rw [Metric.gromovProduct_eq, hdist 1 u, hdist 1 v, hdist u v, inv_one, one_mul, one_mul]
  have hlenR : ((u⁻¹ * v).toWord.length : ℝ) +
      2 * (List.commonPrefixLength u.toWord v.toWord : ℝ) =
      (u.toWord.length : ℝ) + (v.toWord.length : ℝ) := by
    exact_mod_cast FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength u v
  linarith

private lemma isGromovHyperbolicWith_zero_freeGroupFin2 :
    @Metric.IsGromovHyperbolicWith 0 (FreeGroup (Fin 2))
      isFiniteSymmGenSet_freeGroupFin2SymmGenSet.wordMetricSpace.toPseudoMetricSpace := by
  let _ : MetricSpace (FreeGroup (Fin 2)) :=
    isFiniteSymmGenSet_freeGroupFin2SymmGenSet.wordMetricSpace
  rw [← mul_zero 2]
  refine Metric.IsGromovHyperbolicWith.of_basepoint le_rfl (1 : FreeGroup (Fin 2)) fun x y z ↦ ?_
  rw [sub_zero, gromovProduct_freeGroupFin2 x y, gromovProduct_freeGroupFin2 y z,
    gromovProduct_freeGroupFin2 x z]
  exact_mod_cast List.min_commonPrefixLength_le x.toWord y.toWord z.toWord

private lemma commonPrefixLength_replicate_eq {α : Type*} [DecidableEq α] (a : α) (m n : ℕ) :
    List.commonPrefixLength (List.replicate m a) (List.replicate n a) = min m n := by
  induction m generalizing n with
  | zero => simp [List.commonPrefixLength_nil_left]
  | succ m ih =>
    cases n with
    | zero => simp [List.commonPrefixLength_nil_right]
    | succ n =>
      simp only [List.replicate_succ, List.commonPrefixLength_cons_cons, ↓reduceIte, ih]
      omega

/-- Disconnectedness of the Gromov boundary of `FreeGroup (Fin 2)` for every finite symmetric
generating set `S ∋ 1`, proved unconditionally under standard Lean axioms. -/
theorem not_connectedSpace_gromovBoundary_freeGroup_fin2 {S : Set (FreeGroup (Fin 2))}
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2))) :
    let _ : MetricSpace (FreeGroup (Fin 2)) := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic (FreeGroup (Fin 2)) := hG.isGromovHyperbolic hS
    ¬ ConnectedSpace (Metric.GromovBoundary (1 : FreeGroup (Fin 2))) := by
  let hS₀ := isFiniteSymmGenSet_freeGroupFin2SymmGenSet
  let m₀ : PseudoMetricSpace (FreeGroup (Fin 2)) := hS₀.wordMetricSpace.toPseudoMetricSpace
  let h0 : @Metric.IsGromovHyperbolicWith 0 (FreeGroup (Fin 2)) m₀ :=
    isGromovHyperbolicWith_zero_freeGroupFin2
  let hyp₀ : @Metric.IsGromovHyperbolic (FreeGroup (Fin 2)) m₀ := h0.isGromovHyperbolic
  have hnot_std : ¬ @ConnectedSpace
      (@Metric.GromovBoundary (FreeGroup (Fin 2)) m₀ (1 : FreeGroup (Fin 2)) hyp₀)
      (@Metric.instTopologicalSpaceGromovBoundary (FreeGroup (Fin 2)) m₀ hyp₀ 1) := by
    let _ : PseudoMetricSpace (FreeGroup (Fin 2)) := m₀
    let _ : Metric.IsGromovHyperbolic (FreeGroup (Fin 2)) := hyp₀
    intro hconn
    let u₀ : ℕ → FreeGroup (Fin 2) := fun n ↦ FreeGroup.mk (List.replicate n ((0 : Fin 2), true))
    let v₀ : ℕ → FreeGroup (Fin 2) := fun n ↦ FreeGroup.mk (List.replicate n ((1 : Fin 2), true))
    have hu₀ : Metric.IsGromovSeq (1 : FreeGroup (Fin 2)) u₀ := fun M ↦ by
      refine ⟨Nat.ceil M + 1, fun m hm n hn ↦ ?_⟩
      rw [gromovProduct_freeGroupFin2, toWord_mk_replicate, toWord_mk_replicate,
        commonPrefixLength_replicate_eq]
      have hle : (Nat.ceil M : ℝ) + 1 ≤ ((min m n : ℕ) : ℝ) := by
        exact_mod_cast le_min hm hn
      linarith [Nat.le_ceil M]
    have hv₀ : Metric.IsGromovSeq (1 : FreeGroup (Fin 2)) v₀ := fun M ↦ by
      refine ⟨Nat.ceil M + 1, fun m hm n hn ↦ ?_⟩
      rw [gromovProduct_freeGroupFin2, toWord_mk_replicate, toWord_mk_replicate,
        commonPrefixLength_replicate_eq]
      have hle : (Nat.ceil M : ℝ) + 1 ≤ ((min m n : ℕ) : ℝ) := by
        exact_mod_cast le_min hm hn
      linarith [Nat.le_ceil M]
    let ξ₀ := Metric.GromovBoundary.mk u₀ hu₀
    let η₀ := Metric.GromovBoundary.mk v₀ hv₀
    have hprod0 : ∀ m n : ℕ, Metric.gromovProduct (1 : FreeGroup (Fin 2)) (u₀ m) (v₀ n) = 0 := by
      intro m n
      rw [gromovProduct_freeGroupFin2, toWord_mk_replicate, toWord_mk_replicate]
      cases m with
      | zero => simp [List.commonPrefixLength_nil_left]
      | succ m =>
        cases n with
        | zero => simp [List.commonPrefixLength_nil_right]
        | succ n =>
          simp [List.replicate_succ, List.commonPrefixLength_cons_cons]
    have hlim0 : Metric.seqPairLiminf (1 : FreeGroup (Fin 2)) u₀ v₀ = 0 := by
      refine le_antisymm (iSup_le fun N ↦ ?_) bot_le
      refine (iInf_le _ N).trans ((iInf_le _ le_rfl).trans ?_)
      refine (iInf_le _ N).trans ((iInf_le _ le_rfl).trans ?_)
      simp [hprod0]
    have hb0 : Metric.boundaryGromovProduct (1 : FreeGroup (Fin 2)) ξ₀ η₀ = 0 := by
      refine le_antisymm ?_ bot_le
      have hup := Metric.boundaryGromovProduct_le_seqPairLiminf_add h0 hu₀ hv₀
      simpa [hlim0, ξ₀, η₀] using hup
    have hd_ξη : Metric.visualDist (1 : FreeGroup (Fin 2)) 1 ξ₀ η₀ = 1 := by
      rw [Metric.visualDist_eq_visualPremetric_of_zero h0 (1 : FreeGroup (Fin 2)) zero_le_one,
        Metric.visualPremetric_def, hb0, Metric.expNegMulENNReal_zero]
    let r : ℝ := Real.exp (-(1 / 2 : ℝ))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    let U : Set (Metric.GromovBoundary (1 : FreeGroup (Fin 2))) :=
      { ζ | Metric.visualDist (1 : FreeGroup (Fin 2)) 1 ξ₀ ζ < r }
    have hvis := Metric.isVisualMetricWith_visualDist_of_zero h0 (1 : FreeGroup (Fin 2)) zero_lt_one
    have hultra : ∀ α β γ : Metric.GromovBoundary (1 : FreeGroup (Fin 2)),
        Metric.visualDist (1 : FreeGroup (Fin 2)) 1 α γ ≤
          max (Metric.visualDist (1 : FreeGroup (Fin 2)) 1 α β)
            (Metric.visualDist (1 : FreeGroup (Fin 2)) 1 β γ) := by
      intro α β γ
      simp only
        [Metric.visualDist_eq_visualPremetric_of_zero h0 (1 : FreeGroup (Fin 2)) zero_le_one]
      exact Metric.visualPremetric_ultrametric_of_zero h0 (1 : FreeGroup (Fin 2)) zero_le_one α β γ
    have hUo : IsOpen U := (hvis.isOpen_iff U).mpr fun ζ hζ ↦ ⟨r, hr_pos, fun ω hω ↦
      lt_of_le_of_lt (hultra ξ₀ ζ ω) (max_lt hζ hω)⟩
    have hUc : IsOpen Uᶜ := (hvis.isOpen_iff Uᶜ).mpr fun ζ hζ ↦ ⟨r, hr_pos, fun ω hω hωU ↦ by
      have hlt : Metric.visualDist (1 : FreeGroup (Fin 2)) 1 ξ₀ ζ < r := by
        refine lt_of_le_of_lt (hultra ξ₀ ω ζ) (max_lt hωU ?_)
        rwa [Metric.visualDist_comm]
      exact hζ hlt⟩
    have hξU : ξ₀ ∈ U := by simpa [U, Metric.visualDist_self] using hr_pos
    have hηUc : η₀ ∈ Uᶜ := by simp [U, hd_ξη, not_lt.mpr hr_lt.le]
    have hpre := hconn.isPreconnected_univ U Uᶜ hUo hUc (fun ζ _ ↦ em (ζ ∈ U))
      ⟨ξ₀, Set.mem_univ _, hξU⟩ ⟨η₀, Set.mem_univ _, hηUc⟩
    rcases hpre with ⟨ζ, -, hζU, hζUc⟩
    exact hζUc hζU
  intro _ _ hconn
  let e := hS₀.gromovBoundaryHomeomorph hS hG (1 : FreeGroup (Fin 2)) (1 : FreeGroup (Fin 2))
  exact hnot_std (e.connectedSpace_iff.mpr hconn)

example {S : Set (FreeGroup (Fin 2))} (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)))
    {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ (FreeGroup (Fin 2))
      hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) :
    let _ : MetricSpace (FreeGroup (Fin 2)) := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic (FreeGroup (Fin 2)) := hG.isGromovHyperbolic hS
    let ht : 0 < t := pos_of_hyperbolic_scale hS hδ ht_scale
    (Nonempty (Metric.GromovBoundary (1 : FreeGroup (Fin 2)) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      HasEnoughQuasiconvexSurfaceSubgroups hS hG) ↔
      (IsOneEnded (FreeGroup (Fin 2)) ∧
        Subsingleton (ReducedCohomologyAtInfinity hS t ht (ZMod 2) 1) ∧
        HasEnoughCodimOneSurfaceSubgroups hS hG) := by
  let _ : MetricSpace (FreeGroup (Fin 2)) := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic (FreeGroup (Fin 2)) := hG.isGromovHyperbolic hS
  have hnot_sphere : ¬ Nonempty (Metric.GromovBoundary (1 : FreeGroup (Fin 2)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rintro ⟨e⟩
    have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have hconnS2 : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
    exact not_connectedSpace_gromovBoundary_freeGroup_fin2 hS hG (e.connectedSpace_iff.mpr hconnS2)
  have hnot_one : ¬ IsOneEnded (FreeGroup (Fin 2)) := by
    rw [isOneEnded_iff, ← groupEndCount_def, groupEndCount_freeGroup_fin2]
    decide
  exact ⟨fun h ↦ absurd h.1 hnot_sphere, fun h ↦ absurd h.1 hnot_one⟩

end Group

end PaperLib
