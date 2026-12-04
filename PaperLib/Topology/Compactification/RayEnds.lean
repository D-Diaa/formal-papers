/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.GeodesicQuasiIsometry
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.Connected.Ends.Map

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Topology.Compactification.EndSpace
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Proper Rays and the Equivalence Between Ray Ends and Freudenthal Ends

This module develops the ray formulation of topological ends (`TopologicalSpace.RayEnd X`) on
proper continuous rays $r : \mathbb{R}_{\ge 0} \to X$, proves unconditionally under standard Lean
axioms that it coincides naturally with `TauCeti.EndComponents X` on locally path-connected,
$\sigma$-compact, weakly locally compact Hausdorff spaces (and in particular on proper geodesic
metric spaces), and supplies the supporting geometric topology bridges for geodesic spaces and
locally finite metric graphs.

## Main definitions

- `TopologicalSpace.ProperRay`: bundled proper continuous rays $\mathbb{R}_{\ge 0} \to X$.
- `TopologicalSpace.ProperRay.SameEnd`, `TopologicalSpace.ProperRay.setoid`,
  `TopologicalSpace.RayEnd`: equivalence of proper rays at infinity and the quotient space of ray
  ends.
- `TopologicalSpace.ProperRay.component`: the eventual connected component of a proper ray outside
  a compact set.
- `TopologicalSpace.rayEndEquivEndComponents`,
  `TopologicalSpace.rayEndEquivEndComponentsOfGeodesic`: natural bijection
  `RayEnd X ≃ TauCeti.EndComponents X` and its specialization to proper geodesic metric spaces.

## Main results

- `TauCeti.IsGeodesicSpace.locallyPathConnectedSpace`: every geodesic pseudometric space is
  locally path-connected.
- `SimpleGraph.properSpace_toUnitMetricGraph`: the unit-edge metric graph realization of a
  connected locally finite simple graph is a proper metric space.
- `TopologicalSpace.ProperRay.isProperMap`, `TopologicalSpace.ProperRay.ofIsProperMap`,
  `TopologicalSpace.ProperRay.comp`, `TopologicalSpace.ProperRay.exists_nat_image_Ici_subset_compl`:
  Bourbaki-properness, composition, and escape from compact sets for proper rays.
- `TopologicalSpace.ProperRay.sameEnd_iff_exists_joinedIn`, `TopologicalSpace.RayEnd.map`,
  `TopologicalSpace.RayEnd.map_id`, `TopologicalSpace.RayEnd.map_comp`, `Homeomorph.rayEndEquiv`:
  characterization of ray equivalence at infinity and proper functoriality of `RayEnd`.
- `TopologicalSpace.rayEndEquivEndComponents_map`: naturality of `rayEndEquivEndComponents` under
  Bourbaki-proper maps.
- `TopologicalSpace.natCard_rayEnd_real`, `TopologicalSpace.isEmpty_rayEnd_of_compactSpace`:
  witnesses showing `Nat.card (RayEnd ℝ) = 2` and `IsEmpty (RayEnd X)` for compact spaces.

## References

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*,
  Springer-Verlag, Berlin, 1999 (`doi:10.1007/978-3-662-12494-9`).
- Reinhard Diestel and Daniela Kühn, *Graph-theoretical versus topological ends of graphs*,
  J. Combin. Theory Ser. B (2003) (`doi:10.1016/s0095-8956(02)00034-5`).
- Ryszard Engelking, *General Topology*, Heldermann Verlag, Berlin, 1989 (`ISBN 3-88538-006-4`).
- Hans Freudenthal, *Über die Enden topologischer Räume und Gruppen*,
  Math. Z. (1931) (`Zbl 0002.05603`).
-/

universe u v w

public section

open Filter Set Topology
open scoped NNReal unitInterval

/-! ### 1. Local path-connectedness of geodesic spaces and properness of unit metric graphs -/

namespace TauCeti.IsGeodesicSpace

/-- Every geodesic pseudometric space is locally path-connected: open metric balls are
path-connected via geodesic segments from the center. -/
theorem locallyPathConnectedSpace {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] : LocallyPathConnectedSpace X := by
  refine LocallyPathConnectedSpace.of_bases (fun x ↦ Metric.nhds_basis_ball) fun x r hr ↦ ?_
  refine ⟨x, Metric.mem_ball_self hr, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  refine JoinedIn.ofLine hγ.continuousOn hγ.source hγ.target ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_ball, dist_comm, hγ.dist_source_apply ht]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hy

end TauCeti.IsGeodesicSpace

namespace SimpleGraph

/-- The unit-edge metric graph realization of a connected locally finite simple graph is a proper
metric space: every closed ball is covered by finitely many vertices from a combinatorial metric
ball and finitely many compact closed edges. -/
theorem properSpace_toUnitMetricGraph {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    [hconn : Fact Γ.Connected] : ProperSpace Γ.toUnitMetricGraph.Point where
  isCompact_closedBall x r := by
    classical
    let G := Γ.toUnitMetricGraph
    obtain ⟨v₀, hv₀⟩ := Γ.exists_vertex_dist_le_half x
    let N : ℕ := ⌈r + 1 / 2⌉₊
    have hN : r + 1 / 2 ≤ N := Nat.le_ceil _
    let E : Set { p : Sym2 V // p ∈ Γ.edgeSet } :=
      { e | ∃ u ∈ e.1, u ∈ Γ.metricBall v₀ N }
    have hfinV : (Γ.metricBall v₀ N).Finite := Γ.finite_metricBall v₀ N
    have hfinE : E.Finite := by
      let E₀ : Finset (Sym2 V) :=
        hfinV.toFinset.biUnion fun u ↦ (Γ.neighborFinset u).image fun w ↦ s(u, w)
      refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
      refine E₀.finite_toSet.subset ?_
      rintro _ ⟨e, ⟨u, hu, hub⟩, rfl⟩
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hu
      have he : Γ.Adj u w := Γ.mem_edgeSet.mp (hw ▸ e.2)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u, hfinV.mem_toFinset.mpr hub,
        Finset.mem_image.mpr ⟨w, (Γ.mem_neighborFinset u w).mpr he, hw.symm⟩⟩)
    let K : Set G.Point :=
      (MetricGraph.Point.vertex '' Γ.metricBall v₀ N) ∪ ⋃ e ∈ E, G.closedEdgeSet e
    have hK : IsCompact K :=
      (hfinV.image MetricGraph.Point.vertex).isCompact.union
        (hfinE.isCompact_biUnion fun e _ ↦ G.isCompact_closedEdgeSet e)
    refine hK.of_isClosed_subset Metric.isClosed_closedBall fun y hy ↦ ?_
    have hdy : Dist.dist (MetricGraph.Point.vertex v₀ : G.Point) y ≤ r + 1 / 2 := by
      linarith [dist_triangle (MetricGraph.Point.vertex v₀ : G.Point) x y, hv₀,
        Metric.mem_closedBall'.1 hy]
    have hdist_mem : ∀ {u : V}, (Γ.dist v₀ u : ℝ) ≤ N → u ∈ Γ.metricBall v₀ N := fun {u} hdu ↦ by
      rw [mem_metricBall_iff, ← (hconn.out.preconnected v₀ u).coe_dist_eq_edist]
      exact_mod_cast hdu
    cases y with
    | ray r' _ => exact Empty.elim r'
    | vertex u =>
      rw [Γ.dist_toUnitMetricGraph_vertex_vertex v₀ u] at hdy
      exact Or.inl ⟨u, hdist_mem (hdy.trans hN), rfl⟩
    | edge e t =>
      rw [Γ.dist_toUnitMetricGraph_vertex_edge v₀ e t] at hdy
      have ht0 : 0 < (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) < 1 := t.2.2
      have heE : e ∈ E := by
        rcases min_le_iff.mp (hdy.trans hN) with hsrc | htgt
        · refine ⟨G.src e, ?_, hdist_mem (by linarith)⟩
          rw [← Γ.toUnitMetricGraph_endpoints e]
          exact Sym2.mem_mk_left _ _
        · refine ⟨G.tgt e, ?_, hdist_mem (by linarith)⟩
          rw [← Γ.toUnitMetricGraph_endpoints e]
          exact Sym2.mem_mk_right _ _
      exact Or.inr (Set.mem_biUnion heE
        ⟨t.1, ⟨t.2.1.le, t.2.2.le⟩, G.edgeMap_coe_Ioo e t⟩)

end SimpleGraph

/-! ### 2. Proper rays and ray equivalence at infinity -/

namespace TopologicalSpace

section ProperRaySection

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (X) in
/-- A **proper ray** in `X`: a continuous map `r : C(ℝ≥0, X)` such that the preimage of every
compact subset of `X` is compact in `ℝ≥0`. -/
structure ProperRay where
  /-- The underlying continuous map from `ℝ≥0` to `X`. -/
  toContinuousMap : C(ℝ≥0, X)
  /-- Preimages of compact subsets of `X` under the ray are compact in `ℝ≥0`. -/
  isCompact_preimage' : ∀ ⦃K : Set X⦄, IsCompact K → IsCompact (toContinuousMap ⁻¹' K)

namespace ProperRay

instance : FunLike (ProperRay X) ℝ≥0 X where
  coe r := r.toContinuousMap
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by congr 1; exact DFunLike.coe_injective h

@[ext]
theorem ext {r₀ r₁ : ProperRay X} (h : ∀ t, r₀ t = r₁ t) : r₀ = r₁ :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toContinuousMap (r : ProperRay X) : (r.toContinuousMap : ℝ≥0 → X) = r :=
  rfl

@[continuity, fun_prop]
protected theorem continuous (r : ProperRay X) : Continuous r :=
  r.toContinuousMap.continuous

/-- The preimage of any compact set under a proper ray is compact. -/
theorem isCompact_preimage (r : ProperRay X) {K : Set X} (hK : IsCompact K) :
    IsCompact (r ⁻¹' K) :=
  r.isCompact_preimage' hK

/-- When `X` is Hausdorff and compactly coherent (for example weakly locally compact or metric),
every proper ray is a Bourbaki-proper map. -/
theorem isProperMap (r : ProperRay X) [T2Space X] [CompactlyCoherentSpace X] : IsProperMap r :=
  isProperMap_iff_isCompact_preimage.2 ⟨r.continuous, fun _ hK ↦ r.isCompact_preimage hK⟩

/-- Construct a `ProperRay` from a continuous map `ℝ≥0 → X` that is Bourbaki-proper. -/
@[expose] def ofIsProperMap (f : C(ℝ≥0, X)) (hf : IsProperMap f) : ProperRay X where
  toContinuousMap := f
  isCompact_preimage' _ hK := hf.isCompact_preimage hK

@[simp]
theorem ofIsProperMap_apply (f : C(ℝ≥0, X)) (hf : IsProperMap f) (t : ℝ≥0) :
    ofIsProperMap f hf t = f t :=
  rfl

/-- Postcomposition of a proper ray with a Bourbaki-proper continuous map. -/
@[expose] def comp (r : ProperRay X) (f : C(X, Y)) (hf : IsProperMap f) : ProperRay Y where
  toContinuousMap := f.comp r.toContinuousMap
  isCompact_preimage' _ hK := r.isCompact_preimage (hf.isCompact_preimage hK)

@[simp]
theorem comp_apply (r : ProperRay X) (f : C(X, Y)) (hf : IsProperMap f) (t : ℝ≥0) :
    r.comp f hf t = f (r t) :=
  rfl

@[simp]
theorem comp_id (r : ProperRay X) (hid : IsProperMap (ContinuousMap.id X) := by simp) :
    r.comp (ContinuousMap.id X) hid = r :=
  ext fun _ ↦ rfl

@[simp]
theorem comp_comp (r : ProperRay X) (f : C(X, Y)) (hf : IsProperMap f)
    (g : C(Y, Z)) (hg : IsProperMap g) (hgf : IsProperMap (g ∘ f) := hg.comp hf) :
    (r.comp f hf).comp g hg = r.comp (g.comp f) hgf :=
  ext fun _ ↦ rfl

/-- Every proper ray eventually leaves every compact subset of `X`. -/
theorem exists_nat_image_Ici_subset_compl (r : ProperRay X) {K : Set X} (hK : IsCompact K) :
    ∃ N : ℕ, r '' Set.Ici (N : ℝ≥0) ⊆ Kᶜ := by
  obtain ⟨b, hb⟩ := (r.isCompact_preimage hK).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (b : ℝ)
  refine ⟨N, Set.image_subset_iff.2 fun t ht htK ↦ ?_⟩
  have htb : t ≤ b := hb htK
  have hNb : (N : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ht.trans htb : (N : ℝ≥0) ≤ b)
  exact not_lt_of_ge hNb hN

/-- Any segment `[a, b]` along a proper ray staying inside `s` joins `r a` to `r b` in `s`. -/
private lemma joinedIn_of_le (r : ProperRay X) {s : Set X} {a b : ℝ≥0} (hab : a ≤ b)
    (hs : r '' Set.Ici a ⊆ s) : JoinedIn s (r a) (r b) := by
  let φ : I → ℝ≥0 := fun t ↦
    ⟨(1 - t.1) * a + t.1 * b,
      add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) a.2) (mul_nonneg t.2.1 b.2)⟩
  have hφ_cont : Continuous φ := Continuous.subtype_mk (by fun_prop) _
  refine ⟨⟨⟨fun t ↦ r (φ t), r.continuous.comp hφ_cont⟩,
    congrArg r (Subtype.ext (by simp [φ])), congrArg r (Subtype.ext (by simp [φ]))⟩,
    fun t ↦ hs ⟨φ t, ?_, rfl⟩⟩
  change (a : ℝ) ≤ (1 - t.1) * (a : ℝ) + t.1 * (b : ℝ)
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  nlinarith [t.2.1, t.2.2]

/-- Two proper rays **converge to the same end** if, outside every compact subset `K ⊆ X`, their
tails eventually lie in the same path-connected component of `X \ K`. -/
@[expose] def SameEnd (r₀ r₁ : ProperRay X) : Prop :=
  ∀ K : Set X, IsCompact K →
    ∃ N : ℕ, r₀ '' Set.Ici (N : ℝ≥0) ⊆ Kᶜ ∧ r₁ '' Set.Ici (N : ℝ≥0) ⊆ Kᶜ ∧
      JoinedIn Kᶜ (r₀ (N : ℝ≥0)) (r₁ (N : ℝ≥0))

/-- Definitional unfolding of `TopologicalSpace.ProperRay.SameEnd`. -/
theorem sameEnd_def (r₀ r₁ : ProperRay X) :
    r₀.SameEnd r₁ ↔
      ∀ K : Set X, IsCompact K →
        ∃ N : ℕ, r₀ '' Set.Ici (N : ℝ≥0) ⊆ Kᶜ ∧ r₁ '' Set.Ici (N : ℝ≥0) ⊆ Kᶜ ∧
          JoinedIn Kᶜ (r₀ (N : ℝ≥0)) (r₁ (N : ℝ≥0)) :=
  Iff.rfl

/-- Characterization of `SameEnd` in terms of all tail times `s, t ≥ N`. -/
theorem sameEnd_iff_exists_joinedIn (r₀ r₁ : ProperRay X) :
    r₀.SameEnd r₁ ↔
      ∀ K : Set X, IsCompact K →
        ∃ N : ℕ, ∀ s ≥ (N : ℝ≥0), ∀ t ≥ (N : ℝ≥0), JoinedIn Kᶜ (r₀ s) (r₁ t) := by
  refine ⟨fun h K hK ↦ ?_, fun h K hK ↦ ?_⟩
  · obtain ⟨N, hr₀, hr₁, hjoin⟩ := h K hK
    refine ⟨N, fun s hs t ht ↦ ?_⟩
    exact (r₀.joinedIn_of_le hs hr₀).symm.trans (hjoin.trans (r₁.joinedIn_of_le ht hr₁))
  · obtain ⟨N, hN⟩ := h K hK
    refine ⟨N, ?_, ?_, hN N le_rfl N le_rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact (hN s hs N le_rfl).source_mem
    · rintro _ ⟨t, ht, rfl⟩
      exact (hN N le_rfl t ht).target_mem

end ProperRay

end ProperRaySection

namespace ProperRay

/-- Equivalence relation on `ProperRay X` given by converging to the same end. -/
instance setoid (X : Type u) [TopologicalSpace X] : Setoid (ProperRay X) where
  r := SameEnd
  iseqv :=
    { refl r K hK := by
        obtain ⟨N, hr⟩ := r.exists_nat_image_Ici_subset_compl hK
        exact ⟨N, hr, hr, JoinedIn.refl (hr ⟨N, le_rfl, rfl⟩)⟩
      symm h K hK := by
        obtain ⟨N, hr₀, hr₁, hjoin⟩ := h K hK
        exact ⟨N, hr₁, hr₀, hjoin.symm⟩
      trans {r₀ r₁ r₂} h₀₁ h₁₂ K hK := by
        obtain ⟨N₁, hr₀, hr₁₁, hj₀₁⟩ := h₀₁ K hK
        obtain ⟨N₂, hr₁₂, hr₂, hj₁₂⟩ := h₁₂ K hK
        let N : ℕ := max N₁ N₂
        have hN₁ : (N₁ : ℝ≥0) ≤ N := Nat.cast_le.2 (le_max_left _ _)
        have hN₂ : (N₂ : ℝ≥0) ≤ N := Nat.cast_le.2 (le_max_right _ _)
        refine ⟨N, (Set.image_mono (Set.Ici_subset_Ici.2 hN₁)).trans hr₀,
          (Set.image_mono (Set.Ici_subset_Ici.2 hN₂)).trans hr₂, ?_⟩
        exact (r₀.joinedIn_of_le hN₁ hr₀).symm.trans
          (hj₀₁.trans ((r₁.joinedIn_of_le hN₁ hr₁₁).trans
            ((r₁.joinedIn_of_le hN₂ hr₁₂).symm.trans (hj₁₂.trans (r₂.joinedIn_of_le hN₂ hr₂))))) }

end ProperRay

/-- The **ray ends** of a topological space `X`: equivalence classes of proper rays
`ℝ≥0 → X` up to `ProperRay.SameEnd`. -/
@[expose] def RayEnd (X : Type u) [TopologicalSpace X] : Type u :=
  Quotient (ProperRay.setoid X)

section RayEndSection

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace RayEnd

/-- The ray end represented by a proper ray. -/
@[expose] def mk (r : ProperRay X) : RayEnd X :=
  Quotient.mk _ r

/-- Every ray end is represented by some proper ray. -/
theorem mk_surjective : Function.Surjective (mk : ProperRay X → RayEnd X) :=
  Quotient.mk_surjective

@[simp]
theorem mk_eq_mk_iff {r₀ r₁ : ProperRay X} : mk r₀ = mk r₁ ↔ r₀.SameEnd r₁ :=
  Quotient.eq

/-- Functorial action on ray ends induced by a Bourbaki-proper continuous map. -/
@[expose] def map (f : C(X, Y)) (hf : IsProperMap f) : RayEnd X → RayEnd Y :=
  Quotient.map (fun r ↦ r.comp f hf) fun r₀ r₁ h K hK ↦ by
    obtain ⟨N, hr₀, hr₁, hjoin⟩ := h (f ⁻¹' K) (hf.isCompact_preimage hK)
    refine ⟨N, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hr₀ ⟨t, ht, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hr₁ ⟨t, ht, rfl⟩
    · exact (hjoin.map f.continuous.continuousOn).mono (Set.image_preimage_subset f Kᶜ)

@[simp]
theorem map_mk (f : C(X, Y)) (hf : IsProperMap f) (r : ProperRay X) :
    map f hf (mk r) = mk (r.comp f hf) :=
  rfl

@[simp]
theorem map_id (hid : IsProperMap (ContinuousMap.id X) := by simp) (e : RayEnd X) :
    map (ContinuousMap.id X) hid e = e := by
  obtain ⟨r, rfl⟩ := mk_surjective e
  rfl

@[simp]
theorem map_comp (f : C(X, Y)) (hf : IsProperMap f) (g : C(Y, Z)) (hg : IsProperMap g)
    (hgf : IsProperMap (g ∘ f) := hg.comp hf) (e : RayEnd X) :
    map g hg (map f hf e) = map (g.comp f) hgf e := by
  obtain ⟨r, rfl⟩ := mk_surjective e
  rfl

end RayEnd

end RayEndSection

end TopologicalSpace

namespace Homeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Equivalence on `RayEnd` induced by a homeomorphism. -/
@[expose] def rayEndEquiv (h : X ≃ₜ Y) : TopologicalSpace.RayEnd X ≃ TopologicalSpace.RayEnd Y where
  toFun := TopologicalSpace.RayEnd.map ⟨h, h.continuous⟩ h.isProperMap
  invFun := TopologicalSpace.RayEnd.map ⟨h.symm, h.symm.continuous⟩ h.symm.isProperMap
  left_inv e := by
    obtain ⟨r, rfl⟩ := TopologicalSpace.RayEnd.mk_surjective e
    simp only [TopologicalSpace.RayEnd.map_mk]
    exact congrArg TopologicalSpace.RayEnd.mk
      (TopologicalSpace.ProperRay.ext fun t ↦ h.symm_apply_apply (r t))
  right_inv e := by
    obtain ⟨r, rfl⟩ := TopologicalSpace.RayEnd.mk_surjective e
    simp only [TopologicalSpace.RayEnd.map_mk]
    exact congrArg TopologicalSpace.RayEnd.mk
      (TopologicalSpace.ProperRay.ext fun t ↦ h.apply_symm_apply (r t))

@[simp]
theorem rayEndEquiv_apply (h : X ≃ₜ Y) (e : TopologicalSpace.RayEnd X) :
    h.rayEndEquiv e = TopologicalSpace.RayEnd.map ⟨h, h.continuous⟩ h.isProperMap e :=
  rfl

@[simp]
theorem rayEndEquiv_symm_apply (h : X ≃ₜ Y) (e : TopologicalSpace.RayEnd Y) :
    h.rayEndEquiv.symm e =
      TopologicalSpace.RayEnd.map ⟨h.symm, h.symm.continuous⟩ h.symm.isProperMap e :=
  rfl

end Homeomorph

namespace TopologicalSpace

/-! ### 3. Equivalence between ray ends and Freudenthal end components -/

namespace ProperRay

variable {X : Type u} [TopologicalSpace X]

/-- The connected component of `X \ L` in which a proper ray eventually lies. -/
@[expose] noncomputable def component (r : ProperRay X) {L : Set X} (hL : IsCompact L) :
    ConnectedComponents ↥Lᶜ :=
  let N := (r.exists_nat_image_Ici_subset_compl hL).choose
  let hN := (r.exists_nat_image_Ici_subset_compl hL).choose_spec
  ConnectedComponents.mk ⟨r (N : ℝ≥0), hN ⟨(N : ℝ≥0), le_rfl, rfl⟩⟩

private lemma component_eq_mk_of_mem_Ici (r : ProperRay X) {L : Set X} (hL : IsCompact L)
    {N : ℕ} (hN : r '' Set.Ici (N : ℝ≥0) ⊆ Lᶜ) {t : ℝ≥0} (ht : (N : ℝ≥0) ≤ t) :
    r.component hL = ConnectedComponents.mk ⟨r t, hN ⟨t, ht, rfl⟩⟩ := by
  let N₀ := (r.exists_nat_image_Ici_subset_compl hL).choose
  have hN₀ : r '' Set.Ici (N₀ : ℝ≥0) ⊆ Lᶜ :=
    (r.exists_nat_image_Ici_subset_compl hL).choose_spec
  let M : ℝ≥0 := max (N₀ : ℝ≥0) t
  have hjoin₀ : JoinedIn Lᶜ (r (N₀ : ℝ≥0)) (r M) := r.joinedIn_of_le (le_max_left _ _) hN₀
  have hjoint : JoinedIn Lᶜ (r t) (r M) :=
    r.joinedIn_of_le (le_max_right _ _) ((Set.image_mono (Set.Ici_subset_Ici.2 ht)).trans hN)
  have hjoin : JoinedIn Lᶜ (r (N₀ : ℝ≥0)) (r t) := hjoin₀.trans hjoint.symm
  have hj : Joined (⟨r (N₀ : ℝ≥0), hN₀ ⟨(N₀ : ℝ≥0), le_rfl, rfl⟩⟩ : ↥Lᶜ)
      ⟨r t, hN ⟨t, ht, rfl⟩⟩ :=
    (joinedIn_iff_joined _ _).1 hjoin
  exact ConnectedComponents.coe_eq_coe'.2 (pathComponent_subset_component _ hj.symm)

private lemma connectedComponentsMap_component (r : ProperRay X) {L₁ L₂ : Set X}
    (hL₁ : IsCompact L₁) (hL₂ : IsCompact L₂) (h : L₁ ⊆ L₂) :
    (continuous_inclusion (Set.compl_subset_compl.2 h)).connectedComponentsMap
        (r.component hL₂) =
      r.component hL₁ := by
  obtain ⟨N, hN⟩ := r.exists_nat_image_Ici_subset_compl hL₂
  have hN₁ : r '' Set.Ici (N : ℝ≥0) ⊆ L₁ᶜ := hN.trans (Set.compl_subset_compl.2 h)
  rw [r.component_eq_mk_of_mem_Ici hL₂ hN le_rfl,
    r.component_eq_mk_of_mem_Ici hL₁ hN₁ le_rfl,
    Continuous.connectedComponentsMap_mk]

private lemma SameEnd.component_eq {r₀ r₁ : ProperRay X} (h : r₀.SameEnd r₁) {L : Set X}
    (hL : IsCompact L) : r₀.component hL = r₁.component hL := by
  obtain ⟨N, hr₀, hr₁, hjoin⟩ := h L hL
  rw [r₀.component_eq_mk_of_mem_Ici hL hr₀ le_rfl,
    r₁.component_eq_mk_of_mem_Ici hL hr₁ le_rfl]
  have hj : Joined (⟨r₀ (N : ℝ≥0), hr₀ ⟨(N : ℝ≥0), le_rfl, rfl⟩⟩ : ↥Lᶜ)
      ⟨r₁ (N : ℝ≥0), hr₁ ⟨(N : ℝ≥0), le_rfl, rfl⟩⟩ :=
    (joinedIn_iff_joined _ _).1 hjoin
  exact ConnectedComponents.coe_eq_coe'.2 (pathComponent_subset_component _ hj.symm)

end ProperRay

section Equivalence

variable {X : Type u} [TopologicalSpace X]

private lemma component_endComponentsOfRay [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]
    (r : ProperRay X) {L : Set X} (hL : IsCompact L) :
    ((CompactExhaustion.choice X).endComponentsEquivSections.symm
      ⟨fun n ↦ r.component ((CompactExhaustion.choice X).isCompact n.unop), fun {m n} f ↦
        r.connectedComponentsMap_component ((CompactExhaustion.choice X).isCompact n.unop)
          ((CompactExhaustion.choice X).isCompact m.unop)
          ((CompactExhaustion.choice X).subset (CategoryTheory.leOfHom f.unop))⟩).component hL =
      r.component hL := by
  let K := CompactExhaustion.choice X
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
  rw [← TauCeti.EndComponents.connectedComponentsMap_component _ hL (K.isCompact n) hn,
    ← r.connectedComponentsMap_component hL (K.isCompact n) hn]
  congr 1
  simp only [CompactExhaustion.endComponentsEquivSections_symm_apply,
    TauCeti.EndComponents.component_mk]
  exact TauCeti.EndSequence.component_ofSections _ _ _ _ n

private lemma continuous_glueNatPaths {x : ℕ → X} (γ : ∀ n, Path (x n) (x (n + 1))) :
    Continuous (fun t : ℝ≥0 ↦ (γ ⌊(t : ℝ)⌋₊).extend ((t : ℝ) - ⌊(t : ℝ)⌋₊)) := by
  let g : ℝ≥0 → X := fun t ↦ (γ ⌊(t : ℝ)⌋₊).extend ((t : ℝ) - ⌊(t : ℝ)⌋₊)
  have hg_eq (n : ℕ) {t : ℝ≥0} (ht : t ∈ Set.Icc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0)) :
      g t = (γ n).extend ((t : ℝ) - n) := by
    have htR : (n : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (n + 1 : ℕ) :=
      ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
    have hcongr (k : ℕ) (hk : ⌊(t : ℝ)⌋₊ = k) : g t = (γ k).extend ((t : ℝ) - k) := by
      dsimp only [g]
      cases hk
      rfl
    rcases eq_or_lt_of_le htR.2 with htop | hlt
    · have hfloor : ⌊(t : ℝ)⌋₊ = n + 1 := by
        rw [htop]
        exact_mod_cast Nat.floor_natCast (n + 1)
      rw [hcongr (n + 1) hfloor, htop]
      have hsub0 : ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 0 := sub_self _
      have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hsub0, hsub1, Path.extend_zero, Path.extend_one]
    · have hfloor : ⌊(t : ℝ)⌋₊ = n :=
        (Nat.floor_eq_iff (by positivity)).2 ⟨htR.1, by exact_mod_cast hlt⟩
      exact hcongr n hfloor
  have hIcc : ∀ N : ℕ, ContinuousOn g (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) := by
    intro N
    induction N with
    | zero =>
      rw [Nat.cast_zero, Set.Icc_self]
      exact continuousOn_singleton (f := g) (a := (0 : ℝ≥0))
    | succ N ih =>
      have hunion : Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0) =
          Set.Icc (0 : ℝ≥0) (N : ℝ≥0) ∪ Set.Icc (N : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0) := by
        ext t
        simp only [Set.mem_Icc, Set.mem_union]
        refine ⟨fun ⟨ht0, ht1⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases le_total t (N : ℝ≥0) with hle | hge
          · exact Or.inl ⟨ht0, hle⟩
          · exact Or.inr ⟨hge, ht1⟩
        · rcases h with ⟨ht0, htN⟩ | ⟨htN, ht1⟩
          · exact ⟨ht0, htN.trans (Nat.cast_le.2 N.le_succ)⟩
          · exact ⟨(show (0 : ℝ≥0) ≤ N from bot_le).trans htN, ht1⟩
      have hseg : ContinuousOn g (Set.Icc (N : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0)) := by
        have hcont : Continuous fun t : ℝ≥0 ↦ (γ N).extend ((t : ℝ) - N) :=
          (γ N).continuous_extend.comp (NNReal.continuous_coe.sub continuous_const)
        exact hcont.continuousOn.congr fun t ht ↦ hg_eq N ht
      rw [hunion]
      exact ih.union_of_isClosed hseg isClosed_Icc isClosed_Icc
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  let N : ℕ := ⌊(t₀ : ℝ)⌋₊ + 1
  have hlt : t₀ < (N : ℝ≥0) := by
    change (t₀ : ℝ) < ((⌊(t₀ : ℝ)⌋₊ + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one (t₀ : ℝ)
  have hnhds : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) ∈ 𝓝 t₀ :=
    mem_of_superset (Iio_mem_nhds hlt) fun t ht ↦ ⟨bot_le, ht.le⟩
  exact (hIcc N).continuousAt hnhds

private lemma exhaustionPath [T2Space X] [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]
    [LocallyPathConnectedSpace X] (e : TauCeti.EndComponents X) (n : ℕ) :
    JoinedIn (e.componentSet ((CompactExhaustion.choice X).isCompact n))
      (e.componentSet_nonempty ((CompactExhaustion.choice X).isCompact n)).choose
      (e.componentSet_nonempty ((CompactExhaustion.choice X).isCompact (n + 1))).choose := by
  let K := CompactExhaustion.choice X
  have hx0 := (e.componentSet_nonempty (K.isCompact n)).choose_spec
  have hx1 := e.componentSet_anti (K.isCompact n) (K.isCompact (n + 1)) (K.subset_succ n)
    (e.componentSet_nonempty (K.isCompact (n + 1))).choose_spec
  have hjoin := (K.isCompact n).isClosed.isOpen_compl.joinedIn_of_mem_connectedComponentIn
    ((e.componentSet_eq_connectedComponentIn (K.isCompact n) hx0) ▸ hx1)
  exact hjoin.mono (e.componentSet_eq_connectedComponentIn (K.isCompact n) hx0).symm.subset

private lemma glued_mem_componentSet [T2Space X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [LocallyPathConnectedSpace X] (e : TauCeti.EndComponents X)
    {n : ℕ} {t : ℝ≥0} (ht : (n : ℝ≥0) ≤ t) :
    ((exhaustionPath e ⌊(t : ℝ)⌋₊).somePath).extend ((t : ℝ) - ⌊(t : ℝ)⌋₊) ∈
      e.componentSet ((CompactExhaustion.choice X).isCompact n) := by
  let K := CompactExhaustion.choice X
  let m : ℕ := ⌊(t : ℝ)⌋₊
  have hnm : n ≤ m := Nat.le_floor (by exact_mod_cast ht)
  have hfloor_le : (m : ℝ) ≤ (t : ℝ) := Nat.floor_le t.2
  have hlt_succ : (t : ℝ) < m + 1 := Nat.lt_floor_add_one (t : ℝ)
  have hmemI : (t : ℝ) - m ∈ I := ⟨sub_nonneg.2 hfloor_le, by linarith⟩
  change (exhaustionPath e m).somePath.extend ((t : ℝ) - m) ∈ e.componentSet (K.isCompact n)
  rw [Path.extend_apply _ hmemI]
  exact e.componentSet_anti (K.isCompact n) (K.isCompact m) (K.subset hnm)
    ((exhaustionPath e m).somePath_mem ⟨(t : ℝ) - m, hmemI⟩)

private noncomputable def gluedProperRay [T2Space X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [LocallyPathConnectedSpace X] (e : TauCeti.EndComponents X) :
    ProperRay X :=
  let γ := fun k ↦ (exhaustionPath e k).somePath
  let g : ℝ≥0 → X := fun t ↦ (γ ⌊(t : ℝ)⌋₊).extend ((t : ℝ) - ⌊(t : ℝ)⌋₊)
  { toContinuousMap := ⟨g, continuous_glueNatPaths γ⟩
    isCompact_preimage' := fun L hL ↦ by
      let K := CompactExhaustion.choice X
      obtain ⟨N, hLN⟩ := K.exists_superset_of_isCompact hL
      change IsCompact (g ⁻¹' L)
      refine (isCompact_Icc (a := (0 : ℝ≥0)) (b := (N : ℝ≥0))).of_isClosed_subset
        (hL.isClosed.preimage (continuous_glueNatPaths γ)) fun t htL ↦ ⟨bot_le, ?_⟩
      by_contra! hNt
      exact (e.disjoint_componentSet (K.isCompact N)).notMem_of_mem_left
        (glued_mem_componentSet e hNt.le) (hLN htL) }

/-- **Ray ends coincide with Freudenthal end components** on every locally path-connected,
$\sigma$-compact, weakly locally compact Hausdorff space. -/
noncomputable def rayEndEquivEndComponents [T2Space X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [LocallyPathConnectedSpace X] :
    RayEnd X ≃ TauCeti.EndComponents X where
  toFun := Quotient.lift
    (fun r ↦ let K := CompactExhaustion.choice X
      K.endComponentsEquivSections.symm
        ⟨fun n ↦ r.component (K.isCompact n.unop), fun {m n} f ↦
          r.connectedComponentsMap_component (K.isCompact n.unop) (K.isCompact m.unop)
            (K.subset (CategoryTheory.leOfHom f.unop))⟩)
    fun r₀ r₁ h ↦ TauCeti.EndComponents.ext_component fun L hL ↦ by
      rw [component_endComponentsOfRay r₀ hL, component_endComponentsOfRay r₁ hL,
        h.component_eq hL]
  invFun e := RayEnd.mk (gluedProperRay e)
  left_inv e' := by
    obtain ⟨r₀, rfl⟩ := RayEnd.mk_surjective e'
    refine RayEnd.mk_eq_mk_iff.2 fun L hL ↦ ?_
    let K := CompactExhaustion.choice X
    let e := K.endComponentsEquivSections.symm
      ⟨fun n ↦ r₀.component (K.isCompact n.unop), fun {m n} f ↦
        r₀.connectedComponentsMap_component (K.isCompact n.unop) (K.isCompact m.unop)
          (K.subset (CategoryTheory.leOfHom f.unop))⟩
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
    obtain ⟨M, hr₀⟩ := r₀.exists_nat_image_Ici_subset_compl (K.isCompact n)
    let N : ℕ := max n M
    have hnN : (n : ℝ≥0) ≤ N := Nat.cast_le.2 (le_max_left _ _)
    have hMN : (M : ℝ≥0) ≤ N := Nat.cast_le.2 (le_max_right _ _)
    let r₁ := gluedProperRay e
    have hr₁_comp : ∀ t ≥ (N : ℝ≥0), r₁ t ∈ e.componentSet (K.isCompact n) :=
      fun t ht ↦ glued_mem_componentSet e (hnN.trans ht)
    have hr₁_sub : r₁ '' Set.Ici (N : ℝ≥0) ⊆ Lᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact (Set.compl_subset_compl.2 hn)
        ((e.disjoint_componentSet (K.isCompact n)).subset_compl_right (hr₁_comp t ht))
    have hr₀_sub : r₀ '' Set.Ici (N : ℝ≥0) ⊆ Lᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact (Set.compl_subset_compl.2 hn) (hr₀ ⟨t, hMN.trans ht, rfl⟩)
    refine ⟨N, hr₁_sub, hr₀_sub, ?_⟩
    have hr₁N_compl : r₁ (N : ℝ≥0) ∈ (K n)ᶜ :=
      (e.disjoint_componentSet (K.isCompact n)).subset_compl_right (hr₁_comp N le_rfl)
    have hr₀N_compl : r₀ (N : ℝ≥0) ∈ (K n)ᶜ := hr₀ ⟨(N : ℝ≥0), hMN, rfl⟩
    have hcomp₁ : e.component (K.isCompact n) =
        ConnectedComponents.mk ⟨r₁ (N : ℝ≥0), hr₁N_compl⟩ :=
      (TauCeti.EndComponents.mem_componentSet_iff.1 (hr₁_comp N le_rfl)).2.symm
    have hcomp₀ : e.component (K.isCompact n) =
        ConnectedComponents.mk ⟨r₀ (N : ℝ≥0), hr₀N_compl⟩ := by
      rw [show e.component (K.isCompact n) = r₀.component (K.isCompact n) from
        component_endComponentsOfRay r₀ (K.isCompact n)]
      exact r₀.component_eq_mk_of_mem_Ici (K.isCompact n) hr₀ hMN
    have hcc : connectedComponentIn (K n)ᶜ (r₁ (N : ℝ≥0)) =
        connectedComponentIn (K n)ᶜ (r₀ (N : ℝ≥0)) :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hr₁N_compl hr₀N_compl).1
        (hcomp₁.symm.trans hcomp₀)
    have hmem_cc : r₀ (N : ℝ≥0) ∈ connectedComponentIn (K n)ᶜ (r₁ (N : ℝ≥0)) :=
      hcc ▸ mem_connectedComponentIn hr₀N_compl
    exact ((K.isCompact n).isClosed.isOpen_compl.joinedIn_of_mem_connectedComponentIn
      hmem_cc).mono ((connectedComponentIn_subset _ _).trans (Set.compl_subset_compl.2 hn))
  right_inv e := by
    refine TauCeti.EndComponents.ext_component fun L hL ↦ ?_
    let K := CompactExhaustion.choice X
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
    change (K.endComponentsEquivSections.symm _).component hL = e.component hL
    rw [← TauCeti.EndComponents.connectedComponentsMap_component _ hL (K.isCompact n) hn,
      ← e.connectedComponentsMap_component hL (K.isCompact n) hn]
    congr 1
    rw [component_endComponentsOfRay (gluedProperRay e) (K.isCompact n)]
    have hsub : gluedProperRay e '' Set.Ici (n : ℝ≥0) ⊆ (K n)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact (e.disjoint_componentSet (K.isCompact n)).subset_compl_right
        (glued_mem_componentSet e ht)
    rw [(gluedProperRay e).component_eq_mk_of_mem_Ici (K.isCompact n) hsub le_rfl]
    exact (TauCeti.EndComponents.mem_componentSet_iff.1
      (glued_mem_componentSet e le_rfl)).2

/-- The `L`-component of `rayEndEquivEndComponents (RayEnd.mk r)` agrees with `r.component hL`. -/
@[simp]
theorem component_rayEndEquivEndComponents [T2Space X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [LocallyPathConnectedSpace X] (r : ProperRay X) {L : Set X}
    (hL : IsCompact L) :
    (rayEndEquivEndComponents (RayEnd.mk r)).component hL = r.component hL :=
  component_endComponentsOfRay r hL

/-- Naturality of `rayEndEquivEndComponents` under Bourbaki-proper continuous maps. -/
theorem rayEndEquivEndComponents_map {Y : Type v} [TopologicalSpace Y]
    [T2Space X] [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [LocallyPathConnectedSpace X]
    [T2Space Y] [WeaklyLocallyCompactSpace Y] [SigmaCompactSpace Y] [LocallyPathConnectedSpace Y]
    (f : C(X, Y)) (hf : IsProperMap f) (e : RayEnd X) :
    rayEndEquivEndComponents (RayEnd.map f hf e) = (rayEndEquivEndComponents e).map f hf := by
  obtain ⟨r, rfl⟩ := RayEnd.mk_surjective e
  refine TauCeti.EndComponents.ext_component fun L hL ↦ ?_
  rw [RayEnd.map_mk, component_rayEndEquivEndComponents,
    TauCeti.EndComponents.component_map _ f hf hL, component_rayEndEquivEndComponents]
  obtain ⟨N, hN⟩ := r.exists_nat_image_Ici_subset_compl (hf.isCompact_preimage hL)
  have hNf : r.comp f hf '' Set.Ici (N : ℝ≥0) ⊆ Lᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hN ⟨t, ht, rfl⟩
  rw [(r.comp f hf).component_eq_mk_of_mem_Ici hL hNf le_rfl,
    r.component_eq_mk_of_mem_Ici (hf.isCompact_preimage hL) hN le_rfl,
    Continuous.connectedComponentsMap_mk]
  rfl

end Equivalence

section GeodesicSpecialization

/-- Specialization of `rayEndEquivEndComponents` to proper geodesic metric spaces. -/
noncomputable def rayEndEquivEndComponentsOfGeodesic {X : Type u} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] : RayEnd X ≃ TauCeti.EndComponents X :=
  @rayEndEquivEndComponents X _ _ _ _ TauCeti.IsGeodesicSpace.locallyPathConnectedSpace

end GeodesicSpecialization

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- The real line has exactly two ray ends. -/
theorem natCard_rayEnd_real : Nat.card (RayEnd ℝ) = 2 := by
  rw [Nat.card_congr (rayEndEquivEndComponentsOfGeodesic (X := ℝ))]
  exact TauCeti.natCard_endComponents_real

/-- Every compact topological space has an empty space of ray ends. -/
theorem isEmpty_rayEnd_of_compactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X] :
    IsEmpty (RayEnd X) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨r, rfl⟩ := RayEnd.mk_surjective e
  obtain ⟨N, hN⟩ := r.exists_nat_image_Ici_subset_compl isCompact_univ
  exact hN ⟨(N : ℝ≥0), le_rfl, rfl⟩ (Set.mem_univ _)

end Witnesses

end TopologicalSpace

end
