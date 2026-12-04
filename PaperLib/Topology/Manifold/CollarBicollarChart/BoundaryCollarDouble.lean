/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.Geometry.Manifold.Boundary.Collar.Euclidean

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
import TauCeti.Geometry.Manifold.Boundary.Collar.Local
import TauCeti.Geometry.Manifold.Boundary.Model

/-!
# Boundary Invariance, Collars, Doubles, and Regular Precompact Exhaustions

This module develops four core foundational constructions for topological and smooth manifolds
with boundary, proved under standard Lean axioms without additional axioms:

1. **Topological and smooth invariance of boundary versus interior**: characterization of
   interior and boundary points in `EuclideanHalfSpace (n + 1)` and in manifolds with boundary
   (`isInteriorPoint_iff_chart_pos`, `isBoundaryPoint_iff_chart_zero`, `isOpen_manifoldInterior`,
   `isClosed_manifoldBoundary`), general-dimension topological invariance of boundary and interior
   under arbitrary homeomorphisms between open subsets of `EuclideanHalfSpace (n + 1)` via
   Brouwer's invariance of domain, and an elementary punctured-neighborhood connectedness proof in
   dimension one.
2. **Brown's topological boundary collar theorem**: every `C^k` manifold with boundary has a
   locally collared boundary inclusion (`isLocallyCollared_manifoldBoundary`); when the manifold is
   Hausdorff and its boundary is compact, Brown's theorem yields a global open boundary collar
   (`exists_boundaryCollar_of_compactBoundary`) sending positive normal coordinates into the
   manifold interior (`boundaryCollar_image_interior`), witnessed concretely on
   `EuclideanHalfSpace (n + 1)` (`euclideanHalfSpace_boundaryCollar_witness`).
3. **Canonical boundary double, reflection involution, and collared bicollar**: the boundary
   double `ManifoldDouble M B` obtained by gluing two copies of `M` along a subset `B`, its sheet
   inclusions, Hausdorff/compactness/local-compactness inheritance, the canonical reflection
   involution `doubleSwap` (`manifoldBoundaryDouble_involution`) with exact fixed-point locus
   `doubleInl B '' B`, the equivariant two-sided open bicollar embedding induced by a boundary
   collar (`isOpenEmbedding_doubleBicollar`), and the concrete identification of the double of
   `[0, ∞)` with `ℝ` (`halfLineDoubleHomeomorph`).
4. **Regular precompact exhaustions and σ-compactness**: the structure
   `RegularPrecompactExhaustion`, its equivalence with `SigmaCompactSpace` for weakly locally
   compact Hausdorff spaces (`nonempty_regularPrecompactExhaustion_iff`), permanence under
   forming the boundary double (`exists_regularPrecompactExhaustion_manifoldDouble`), an explicit
   exhaustion on `EuclideanHalfSpace (n + 1)`, and a non-existence witness for uncountable
   discrete spaces.
-/

public section

noncomputable section

open Function Set Topology

open scoped Manifold

namespace Geometry.FlowCurrentManifold

/-! ## 1. Half-Space Manifolds with Boundary and Boundary/Interior Invariance -/

/-- A point of `EuclideanHalfSpace (n + 1)` is a manifold interior point if and only if its
zeroth coordinate is strictly positive. -/
theorem euclideanHalfSpace_isInteriorPoint_iff {n : ℕ} (y : EuclideanHalfSpace (n + 1)) :
    (𝓡∂ (n + 1)).IsInteriorPoint y ↔ 0 < y.1 0 := by
  simpa using
    TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
      (e := OpenPartialHomeomorph.refl (EuclideanHalfSpace (n + 1))) (mem_univ y)

/-- A point of `EuclideanHalfSpace (n + 1)` is a manifold boundary point if and only if its
zeroth coordinate vanishes. -/
theorem euclideanHalfSpace_isBoundaryPoint_iff {n : ℕ} (y : EuclideanHalfSpace (n + 1)) :
    (𝓡∂ (n + 1)).IsBoundaryPoint y ↔ y.1 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    euclideanHalfSpace_isInteriorPoint_iff]
  constructor
  · intro h
    exact le_antisymm (not_lt.mp h) y.2
  · intro h
    simp [h]

private lemma mem_interior_val_image_iff_pos {n : ℕ} {U : Set (EuclideanHalfSpace (n + 1))}
    (hU : IsOpen U) {y : EuclideanHalfSpace (n + 1)} (hy : y ∈ U) :
    y.1 ∈ interior ((Subtype.val : EuclideanHalfSpace (n + 1) →
      EuclideanSpace ℝ (Fin (n + 1))) '' U) ↔ 0 < y.1 0 := by
  constructor
  · intro hmem
    by_contra hnpos
    have hy0 : y.1 0 = 0 := le_antisymm (not_lt.mp hnpos) y.2
    have hnhds : ((Subtype.val : EuclideanHalfSpace (n + 1) →
        EuclideanSpace ℝ (Fin (n + 1))) '' U) ∈ 𝓝 y.1 :=
      mem_interior_iff_mem_nhds.mp hmem
    obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.mp hnhds
    let v : EuclideanSpace ℝ (Fin (n + 1)) := y.1 - (r / 2) • EuclideanSpace.single 0 (1 : ℝ)
    have hv_dist : dist v y.1 < r := by
      rw [dist_eq_norm]
      have hsub : v - y.1 = -(r / 2) • EuclideanSpace.single 0 (1 : ℝ) := by
        simp [v, sub_eq_add_neg, add_comm, neg_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hrpos),
        EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
      linarith
    have hv_mem : v ∈ Subtype.val '' U := hrball hv_dist
    obtain ⟨z, _, hzv⟩ := hv_mem
    have hv0 : v 0 = -(r / 2) := by
      simp [v, hy0]
    have hz0 : 0 ≤ z.1 0 := z.2
    rw [hzv, hv0] at hz0
    linarith
  · intro hpos
    rw [isOpen_induced_iff] at hU
    obtain ⟨W, hWopen, hWU⟩ := hU
    let W' : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      W ∩ {v : EuclideanSpace ℝ (Fin (n + 1)) | 0 < v 0}
    have hW'open : IsOpen W' :=
      hWopen.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
    have hW'sub : W' ⊆ Subtype.val '' U := by
      intro v hv
      refine ⟨⟨v, le_of_lt hv.2⟩, ?_, rfl⟩
      rw [← hWU]
      exact hv.1
    have hyW' : y.1 ∈ W' := by
      refine ⟨?_, hpos⟩
      have : y ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hy
      exact this
    exact interior_maximal hW'sub hW'open hyW'

private def halfSpaceSubHomeomorph {n : ℕ} (U : Set (EuclideanHalfSpace (n + 1))) :
    U ≃ₜ (Subtype.val '' U : Set (EuclideanSpace ℝ (Fin (n + 1)))) where
  toFun u := ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
  invFun a :=
    let ha0 : 0 ≤ a.1 0 := by
      rcases a.2 with ⟨y, _, hy⟩
      rw [← hy]
      exact y.2
    ⟨⟨a.1, ha0⟩, by
      rcases a.2 with ⟨y, hy, heq⟩
      have : (⟨a.1, ha0⟩ : EuclideanHalfSpace (n + 1)) = y := Subtype.ext heq.symm
      rwa [this]⟩
  left_inv u := Subtype.ext (Subtype.ext rfl)
  right_inv a := Subtype.ext rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

/-- **General-dimension topological invariance of the half-space interior**: any homeomorphism
between open subsets of `EuclideanHalfSpace (n + 1)` preserves the strict positivity of the
zeroth coordinate, with no differentiability hypothesis. -/
theorem euclideanHalfSpace_homeomorph_preserves_interior {n : ℕ}
    {U V : Set (EuclideanHalfSpace (n + 1))} (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (x : U) :
    0 < (e x).1.1 0 ↔ 0 < x.1.1 0 := by
  let eU := halfSpaceSubHomeomorph U
  let eV := halfSpaceSubHomeomorph V
  let e' := eU.symm.trans (e.trans eV)
  have h1 : (e' (eU x) : EuclideanSpace ℝ (Fin (n + 1))) = (e x).1.1 := by
    simp [e', eV, halfSpaceSubHomeomorph]
  have h2 : (eU x : EuclideanSpace ℝ (Fin (n + 1))) = x.1.1 := rfl
  have hinv := Homeomorph.coe_apply_mem_interior_iff
    (E := EuclideanSpace ℝ (Fin (n + 1))) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (M := EuclideanSpace ℝ (Fin (n + 1))) (N := EuclideanSpace ℝ (Fin (n + 1)))
    e' rfl (eU x)
  rw [h1, h2] at hinv
  rw [← mem_interior_val_image_iff_pos hV (e x).2, ← mem_interior_val_image_iff_pos hU x.2]
  exact hinv

/-- **General-dimension topological invariance of the half-space boundary**: any homeomorphism
between open subsets of `EuclideanHalfSpace (n + 1)` preserves the vanishing of the zeroth
coordinate, with no differentiability hypothesis. -/
theorem euclideanHalfSpace_homeomorph_preserves_boundary {n : ℕ}
    {U V : Set (EuclideanHalfSpace (n + 1))} (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (x : U) :
    (e x).1.1 0 = 0 ↔ x.1.1 0 = 0 := by
  have h := euclideanHalfSpace_homeomorph_preserves_interior hU hV e x
  constructor
  · intro he0
    have hnot : ¬ 0 < (e x).1.1 0 := by simp [he0]
    exact le_antisymm (not_lt.mp (fun hxpos => hnot (h.mpr hxpos))) x.1.2
  · intro hx0
    have hnot : ¬ 0 < x.1.1 0 := by simp [hx0]
    exact le_antisymm (not_lt.mp (fun hepos => hnot (h.mp hepos))) (e x).1.2

private lemma halfLine_homeomorph_not_zero_to_pos
    {U V : Set (Set.Ici (0 : ℝ))} (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (x : U) (hx0 : (x.1 : ℝ) = 0) (ht : 0 < ((e x).1 : ℝ)) : False := by
  set t : ℝ := ((e x).1 : ℝ)
  obtain ⟨W, hWopen, hWV⟩ := isOpen_induced_iff.mp hV
  have htW : t ∈ W := by
    have : (e x).1 ∈ Subtype.val ⁻¹' W := hWV.symm ▸ (e x).2
    exact this
  obtain ⟨δ₀, hδ₀pos, hδ₀sub⟩ := Metric.isOpen_iff.mp hWopen t htW
  set δ : ℝ := min δ₀ t
  have hδpos : 0 < δ := lt_min hδ₀pos ht
  have hIoo_mem_V : ∀ s ∈ Set.Ioo (t - δ) (t + δ),
      ∃ hv : 0 ≤ s, (⟨s, hv⟩ : Set.Ici (0 : ℝ)) ∈ V := by
    intro s hs
    have hs0 : 0 ≤ s := by
      have : t - δ ≥ 0 := sub_nonneg.mpr (min_le_right δ₀ t)
      linarith [hs.1]
    refine ⟨hs0, ?_⟩
    rw [← hWV]
    apply hδ₀sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδle : δ ≤ δ₀ := min_le_left δ₀ t
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨O, hOopen, hOU⟩ := isOpen_induced_iff.mp hU
  have h0O : (0 : ℝ) ∈ O := by
    have : x.1 ∈ Subtype.val ⁻¹' O := hOU.symm ▸ x.2
    simpa [hx0] using this
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hOopen 0 h0O
  have hIco_mem_U : ∀ s ∈ Set.Ico (0 : ℝ) ε,
      ∃ hs : 0 ≤ s, (⟨s, hs⟩ : Set.Ici (0 : ℝ)) ∈ U := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    rw [← hOU]
    apply hεsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2
  let T : Set U := {u : U | (u.1 : ℝ) < ε}
  have hTopen : IsOpen T :=
    isOpen_Iio.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hxT : x ∈ T := by
    change (x.1 : ℝ) < ε
    rwa [hx0]
  have h_punct_conn : IsPreconnected (T \ {x}) := by
    let φ : Set.Ioo (0 : ℝ) ε → U := fun s =>
      let h := hIco_mem_U s.1 ⟨le_of_lt s.2.1, s.2.2⟩
      ⟨⟨s.1, h.1⟩, h.2⟩
    have hφ_cont : Continuous φ :=
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
    have hφ_range : range φ = T \ {x} := by
      ext u
      constructor
      · rintro ⟨s, rfl⟩
        refine ⟨s.2.2, ?_⟩
        intro hux
        have hval : (s : ℝ) = (x.1 : ℝ) := congrArg (fun z : U => (z.1 : ℝ)) hux
        rw [hx0] at hval
        linarith [s.2.1]
      · rintro ⟨huT, hux⟩
        have hupos : 0 < (u.1 : ℝ) := by
          rcases eq_or_lt_of_le u.1.2 with h0 | hpos
          · exfalso
            apply hux
            exact Subtype.ext (Subtype.ext (by linarith))
          · exact hpos
        exact ⟨⟨(u.1 : ℝ), hupos, huT⟩, Subtype.ext (Subtype.ext rfl)⟩
    rw [← hφ_range]
    have : PreconnectedSpace (Set.Ioo (0 : ℝ) ε) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    simpa [image_univ] using (isPreconnected_univ (α := Set.Ioo (0 : ℝ) ε)).image φ
      hφ_cont.continuousOn
  let valR : V → ℝ := fun v => (v.1 : ℝ)
  have hvalR_cont : Continuous valR := continuous_subtype_val.comp continuous_subtype_val
  have hImg_conn : IsPreconnected (valR '' (e '' (T \ {x}))) :=
    (h_punct_conn.image e e.continuous.continuousOn).image valR hvalR_cont.continuousOn
  have heT_nhds : e '' T ∈ 𝓝 (e x) := (e.isOpenMap T hTopen).mem_nhds ⟨x, hxT, rfl⟩
  rw [nhds_induced, nhds_induced] at heT_nhds
  obtain ⟨N, hNnhds, hNsub⟩ := Filter.mem_comap.mp heT_nhds
  obtain ⟨N', hN'nhds, hN'sub⟩ := Filter.mem_comap.mp hNnhds
  obtain ⟨η₀, hη₀pos, hη₀sub⟩ := Metric.mem_nhds_iff.mp hN'nhds
  set η : ℝ := min η₀ δ
  have hηpos : 0 < η := lt_min hη₀pos hδpos
  have hmem_img : ∀ s : ℝ, |s - t| < η → s ≠ t → s ∈ valR '' (e '' (T \ {x})) := by
    intro s hs hst
    have hsδ : s ∈ Set.Ioo (t - δ) (t + δ) := by
      have hlt := lt_of_lt_of_le hs (min_le_right η₀ δ)
      rw [abs_lt] at hlt
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hs0, hsV⟩ := hIoo_mem_V s hsδ
    let v : V := ⟨⟨s, hs0⟩, hsV⟩
    have hv_in : v ∈ e '' T := by
      apply hNsub
      apply hN'sub
      apply hη₀sub
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hs (min_le_left η₀ δ)
    obtain ⟨u, huT, huv⟩ := hv_in
    have hux : u ≠ x := by
      intro h
      subst h
      exact hst (congrArg valR huv).symm
    exact ⟨v, ⟨u, ⟨huT, hux⟩, huv⟩, rfl⟩
  have hleft : t - η / 2 ∈ valR '' (e '' (T \ {x})) := by
    apply hmem_img
    · rw [show t - η / 2 - t = -(η / 2) by ring, abs_neg, abs_of_pos (half_pos hηpos)]
      linarith
    · linarith
  have hright : t + η / 2 ∈ valR '' (e '' (T \ {x})) := by
    apply hmem_img
    · rw [show t + η / 2 - t = η / 2 by ring, abs_of_pos (half_pos hηpos)]
      linarith
    · linarith
  have ht_mem : t ∈ valR '' (e '' (T \ {x})) :=
    hImg_conn.Icc_subset hleft hright ⟨by linarith, by linarith⟩
  obtain ⟨v, ⟨u, ⟨_, hux⟩, huv⟩, hvt⟩ := ht_mem
  have hv_eq : v = e x := Subtype.ext (Subtype.ext hvt)
  exact hux (e.injective (huv.trans hv_eq))

/-- **Elementary 1-dimensional boundary invariance**: any homeomorphism between open subsets of
the half-line `[0, ∞)` preserves the boundary point `0`, proved via connectedness of punctured
neighborhoods without homology. -/
theorem halfLine_homeomorph_boundary_invariance
    {U V : Set (Set.Ici (0 : ℝ))} (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (x : U) :
    ((e x).1 : ℝ) = 0 ↔ (x.1 : ℝ) = 0 := by
  constructor
  · intro he0
    rcases eq_or_lt_of_le x.1.2 with hx0 | hxpos
    · exact hx0.symm
    · exfalso
      exact halfLine_homeomorph_not_zero_to_pos hV hU e.symm (e x) he0 (by simpa using hxpos)
  · intro hx0
    rcases eq_or_lt_of_le (e x).1.2 with he0 | hepos
    · exact he0.symm
    · exfalso
      exact halfLine_homeomorph_not_zero_to_pos hU hV e x hx0 hepos

/-- Chart characterization of interior points in a charted space modeled on
`EuclideanHalfSpace (n + 1)`. -/
theorem isInteriorPoint_iff_chart_pos {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))}
    {x : M} (hx : x ∈ e.source) :
    (𝓡∂ (n + 1)).IsInteriorPoint x ↔ 0 < (e x).1 0 :=
  TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff hx

/-- Chart characterization of boundary points in a charted space modeled on
`EuclideanHalfSpace (n + 1)`. -/
theorem isBoundaryPoint_iff_chart_zero {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))}
    {x : M} (hx : x ∈ e.source) :
    (𝓡∂ (n + 1)).IsBoundaryPoint x ↔ (e x).1 0 = 0 :=
  TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hx

/-- The interior of a `C^k` (`k ≠ 0`) manifold with boundary is open. -/
theorem isOpen_manifoldInterior {n : ℕ} {k : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) k M] (hk : k ≠ 0) :
    IsOpen ((𝓡∂ (n + 1)).interior M) :=
  ModelWithCorners.isOpen_interior hk

/-- The boundary of a `C^k` (`k ≠ 0`) manifold with boundary is closed. -/
theorem isClosed_manifoldBoundary {n : ℕ} {k : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) k M] (hk : k ≠ 0) :
    IsClosed ((𝓡∂ (n + 1)).boundary M) :=
  ModelWithCorners.isClosed_boundary hk

/-! ## 2. Brown's Topological Boundary Collar Theorem -/

private def scaleIcoHomeomorph {ε : ℝ} (hε : 0 < ε) :
    Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) ε where
  toFun t := ⟨ε * t.1, mul_nonneg hε.le t.2.1, by nlinarith [t.2.2]⟩
  invFun s := ⟨s.1 / ε, div_nonneg s.2.1 hε.le, (div_lt_one hε).mpr s.2.2⟩
  left_inv t := Subtype.ext (by field_simp [hε.ne'])
  right_inv s := Subtype.ext (by field_simp [hε.ne'])
  continuous_toFun :=
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_subtype_val.div_const ε) _

/-- Every `C^k` manifold with boundary modeled on `EuclideanHalfSpace (n + 1)` has a locally
collared boundary inclusion. -/
theorem isLocallyCollared_manifoldBoundary {n : ℕ} {k : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) k M] :
    TauCeti.IsLocallyCollared ((↑) : (𝓡∂ (n + 1)).boundary M → M) := by
  rw [TauCeti.isLocallyCollared_iff]
  intro x
  obtain ⟨φ, V, ε, hxφ, h⟩ := TauCeti.exists_isProductCollarChart_of_mem_boundary (k := k) x.2
  let U : Set ((𝓡∂ (n + 1)).boundary M) := h.sourceBoundaryOpens.carrier
  have hUopen : IsOpen U := h.sourceBoundaryOpens.isOpen
  have hxU : x ∈ U := h.mem_sourceBoundaryOpens.mpr hxφ
  let eOpen : ↥(TauCeti.EuclideanHalfSpace.normalIio ε) ≃ₜ
      TauCeti.EuclideanHalfSpace.normalIioOpens ε :=
    { toFun := fun t => ⟨t.1, TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mpr
        (TauCeti.EuclideanHalfSpace.mem_normalIio.mp t.2)⟩
      invFun := fun t => ⟨t.1, TauCeti.EuclideanHalfSpace.mem_normalIio.mpr
        (TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp t.2)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
  let eNorm : Set.Ico (0 : ℝ) 1 ≃ₜ TauCeti.EuclideanHalfSpace.normalIioOpens ε :=
    ((scaleIcoHomeomorph h.height_pos).trans
      (TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε).symm).trans eOpen
  have heNorm_coe : ∀ t : Set.Ico (0 : ℝ) 1, ((eNorm t : EuclideanHalfSpace 1).1 0) = ε * t.1 := by
    intro t
    have h1 := TauCeti.EuclideanHalfSpace.coe_homeomorphNormalIio
      ((TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε).symm (scaleIcoHomeomorph h.height_pos t))
    simpa [eNorm, eOpen, scaleIcoHomeomorph] using h1.symm
  have heNorm_zero : (eNorm ⟨0, by norm_num⟩ : EuclideanHalfSpace 1) = 0 := by
    apply TauCeti.EuclideanHalfSpace.eq_zero_iff.mpr
    simp [heNorm_coe]
  let c : U × Set.Ico (0 : ℝ) 1 → M := fun p =>
    (h.homeomorphProdOpens.symm (p.1, eNorm p.2) : M)
  have hc_openEmb : Topology.IsOpenEmbedding c := by
    have h1 : Topology.IsOpenEmbedding (Subtype.val : h.sourceOpens → M) :=
      h.sourceOpens.isOpen.isOpenEmbedding_subtypeVal
    have h2 : Topology.IsOpenEmbedding
        ((Homeomorph.refl U).prodCongr eNorm :
          U × Set.Ico (0 : ℝ) 1 →
            h.sourceBoundaryOpens × TauCeti.EuclideanHalfSpace.normalIioOpens ε) :=
      ((Homeomorph.refl U).prodCongr eNorm).isOpenEmbedding
    exact (h1.comp h.homeomorphProdOpens.symm.isOpenEmbedding).comp h2
  have hc_zero : ∀ u : U, c (u, ⟨0, by norm_num⟩) = (u.1 : M) := by
    intro u
    have huφ : (u.1 : M) ∈ φ.source := h.mem_sourceBoundaryOpens.mp u.2
    let u' : h.sourceOpens := ⟨(u.1 : M), h.mem_sourceOpens.mpr huφ⟩
    have hφu'2 : (φ u'.1).2 = 0 := by
      have hmem : φ u'.1 ∈ φ '' (φ.source ∩ (𝓡∂ (n + 1)).boundary M) :=
        ⟨u'.1, ⟨huφ, u.1.2⟩, rfl⟩
      rw [h.image_source_inter_boundary] at hmem
      exact mem_singleton_iff.mp hmem.2
    have hprod_snd : ((h.homeomorphProdOpens u').2 : EuclideanHalfSpace 1) = 0 := by
      rw [h.coe_homeomorphProdOpens_snd, hφu'2]
    have hprod_fst : (h.homeomorphProdOpens u').1 = u := by
      apply Subtype.ext
      apply Subtype.ext
      have hfst_src : (((h.homeomorphProdOpens u').1 : (𝓡∂ (n + 1)).boundary M) : M) ∈ φ.source :=
        h.mem_sourceBoundaryOpens.mp (h.homeomorphProdOpens u').1.2
      have hφeq : φ (((h.homeomorphProdOpens u').1 : (𝓡∂ (n + 1)).boundary M) : M) = φ u'.1 := by
        rw [h.map_homeomorphProdOpens_fst]
        exact Prod.ext rfl hφu'2.symm
      exact φ.injOn hfst_src huφ hφeq
    have hpair : h.homeomorphProdOpens u' = (u, eNorm ⟨0, by norm_num⟩) := by
      apply Prod.ext
      · exact hprod_fst
      · apply Subtype.ext
        rw [hprod_snd, heNorm_zero]
    have hsymm : h.homeomorphProdOpens.symm (u, eNorm ⟨0, by norm_num⟩) = u' := by
      rw [← hpair]
      exact h.homeomorphProdOpens.symm_apply_apply u'
    change (h.homeomorphProdOpens.symm (u, eNorm ⟨0, by norm_num⟩) : M) = (u.1 : M)
    rw [hsymm]
  have hc_range : ∀ p : U × Set.Ico (0 : ℝ) 1,
      c p ∈ range ((↑) : (𝓡∂ (n + 1)).boundary M → M) → (p.2 : ℝ) = 0 := by
    intro p hp
    have hcb : c p ∈ (𝓡∂ (n + 1)).boundary M := by simpa [Subtype.range_coe] using hp
    let y : h.sourceOpens := h.homeomorphProdOpens.symm (p.1, eNorm p.2)
    have hyφ : y.1 ∈ φ.source := h.mem_sourceOpens.mp y.2
    have hφ2 : (φ y.1).2 = 0 := by
      have hmem : φ y.1 ∈ φ '' (φ.source ∩ (𝓡∂ (n + 1)).boundary M) := ⟨y.1, ⟨hyφ, hcb⟩, rfl⟩
      rw [h.image_source_inter_boundary] at hmem
      exact mem_singleton_iff.mp hmem.2
    have hsnd : ((h.homeomorphProdOpens y).2 : EuclideanHalfSpace 1) = (φ y.1).2 :=
      h.coe_homeomorphProdOpens_snd y
    have hy_apply : h.homeomorphProdOpens y = (p.1, eNorm p.2) :=
      h.homeomorphProdOpens.apply_symm_apply (p.1, eNorm p.2)
    rw [hy_apply, hφ2] at hsnd
    have hmul : ε * (p.2 : ℝ) = 0 := by
      rw [← heNorm_coe p.2]
      exact congrArg (fun z : EuclideanHalfSpace 1 => z.1 0) hsnd
    exact (mul_eq_zero.mp hmul).resolve_left h.height_pos.ne'
  exact ⟨U, hUopen, hxU, c, ⟨hc_openEmb, hc_zero⟩, hc_range⟩

/-- **Brown's topological boundary collar theorem** for manifolds with compact boundary:
every Hausdorff `C^k` manifold with compact boundary admits a global open collar embedding of
`∂M × [0, 1)`. -/
theorem exists_boundaryCollar_of_compactBoundary {n : ℕ} {k : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) k M]
    [CompactSpace ((𝓡∂ (n + 1)).boundary M)] [T2Space M] :
    ∃ c : (𝓡∂ (n + 1)).boundary M × Set.Ico (0 : ℝ) 1 → M,
      TauCeti.IsCollar ((↑) : (𝓡∂ (n + 1)).boundary M → M) c :=
  TauCeti.isCollared_iff.mp
    ((isLocallyCollared_manifoldBoundary (k := k)).isCollared Subtype.val_injective)

/-- Any boundary collar maps points with strictly positive normal coordinate into the manifold
interior. -/
theorem boundaryCollar_image_interior {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {c : (𝓡∂ (n + 1)).boundary M × Set.Ico (0 : ℝ) 1 → M}
    (hc : TauCeti.IsCollar ((↑) : (𝓡∂ (n + 1)).boundary M → M) c)
    (x : (𝓡∂ (n + 1)).boundary M) (t : Set.Ico (0 : ℝ) 1) (ht : 0 < (t : ℝ)) :
    c (x, t) ∈ (𝓡∂ (n + 1)).interior M := by
  rw [← ModelWithCorners.compl_boundary]
  intro hmem
  have hpre : (x, t) ∈ c ⁻¹' range ((↑) : (𝓡∂ (n + 1)).boundary M → M) := by
    simpa [Subtype.range_coe] using hmem
  rw [hc.preimage_range] at hpre
  have ht0 : t = ⟨0, by norm_num⟩ := mem_singleton_iff.mp hpre.2
  have : (t : ℝ) = 0 := congrArg Subtype.val ht0
  linarith

/-- Concrete boundary collar witness on `EuclideanHalfSpace (n + 1)` given by splitting off the
zeroth normal coordinate via `TauCeti.EuclideanHalfSpace.boundaryCollar`. -/
theorem euclideanHalfSpace_boundaryCollar_witness (n : ℕ) :
    TauCeti.IsCollar (TauCeti.EuclideanHalfSpace.boundaryParam n)
      (TauCeti.EuclideanHalfSpace.boundaryCollar n) :=
  TauCeti.EuclideanHalfSpace.isCollar_boundaryParam n

/-! ## 3. Canonical Boundary Double, Reflection Involution, and Collared Bicollar -/

/-- The gluing equivalence relation on `Bool × M` identifying the two copies of each point in
`B ⊆ M`. -/
def doubleRel {M : Type*} (B : Set M) (p q : Bool × M) : Prop :=
  p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 ∈ B)

/-- Definitional unfolding lemma for `doubleRel`. -/
@[simp]
theorem doubleRel_iff {M : Type*} (B : Set M) (p q : Bool × M) :
    doubleRel B p q ↔ p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 ∈ B) := Iff.rfl

/-- The setoid on `Bool × M` induced by `doubleRel B`. -/
def doubleSetoid {M : Type*} (B : Set M) : Setoid (Bool × M) where
  r := doubleRel B
  iseqv :=
    { refl := fun p => ⟨rfl, Or.inl rfl⟩
      symm := fun {p q} h => ⟨h.1.symm, h.2.imp Eq.symm (fun hb => h.1 ▸ hb)⟩
      trans := fun {p q r} hpq hqr => by
        refine ⟨hpq.1.trans hqr.1, ?_⟩
        rcases hpq.2 with h1 | hb
        · rcases hqr.2 with h2 | hb'
          · exact Or.inl (h1.trans h2)
          · exact Or.inr (hpq.1 ▸ hb')
        · exact Or.inr hb }

/-- The canonical boundary double `D(M, B)` obtained by gluing two copies of `M` along `B`. -/
def ManifoldDouble (M : Type*) (B : Set M) : Type _ :=
  Quotient (doubleSetoid B)

/-- The quotient topology on `ManifoldDouble M B`. -/
instance instTopologicalSpaceManifoldDouble {M : Type*} [TopologicalSpace M] {B : Set M} :
    TopologicalSpace (ManifoldDouble M B) :=
  inferInstanceAs (TopologicalSpace (Quotient (doubleSetoid B)))

/-- The canonical quotient projection `Bool × M → ManifoldDouble M B`. -/
def doubleMk {M : Type*} (B : Set M) (p : Bool × M) : ManifoldDouble M B :=
  Quotient.mk (doubleSetoid B) p

/-- Equality criterion in `ManifoldDouble M B`. -/
theorem doubleMk_eq_iff {M : Type*} (B : Set M) (p q : Bool × M) :
    doubleMk B p = doubleMk B q ↔ p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 ∈ B) :=
  Quotient.eq (r := doubleSetoid B)

/-- The canonical quotient map `doubleMk B` is a topological quotient map. -/
theorem isQuotientMap_doubleMk {M : Type*} [TopologicalSpace M] (B : Set M) :
    Topology.IsQuotientMap (doubleMk B) :=
  ⟨⟨rfl⟩, Quotient.mk_surjective⟩

/-- The canonical quotient map `doubleMk B` is continuous. -/
theorem continuous_doubleMk {M : Type*} [TopologicalSpace M] (B : Set M) :
    Continuous (doubleMk B) :=
  (isQuotientMap_doubleMk B).continuous

/-- The canonical quotient map `doubleMk B` is surjective. -/
theorem surjective_doubleMk {M : Type*} (B : Set M) : Surjective (doubleMk B) :=
  Quotient.mk_surjective

/-- The canonical continuous folding projection `ManifoldDouble M B → M` sending both sheets to
their underlying point in `M`. -/
def doubleProj {M : Type*} {B : Set M} : ManifoldDouble M B → M :=
  Quotient.lift Prod.snd (fun _ _ h => h.1)

/-- Action of `doubleProj` on quotient representatives. -/
@[simp]
theorem doubleProj_doubleMk {M : Type*} (B : Set M) (p : Bool × M) :
    doubleProj (doubleMk B p) = p.2 := by rfl

/-- The folding projection `doubleProj` is continuous. -/
theorem continuous_doubleProj {M : Type*} [TopologicalSpace M] {B : Set M} :
    Continuous (doubleProj (M := M) (B := B)) :=
  continuous_coinduced_dom.mpr continuous_snd

/-- The first (`false`) sheet inclusion `M → ManifoldDouble M B`. -/
def doubleInl {M : Type*} (B : Set M) (x : M) : ManifoldDouble M B :=
  doubleMk B (false, x)

/-- The second (`true`) sheet inclusion `M → ManifoldDouble M B`. -/
def doubleInr {M : Type*} (B : Set M) (x : M) : ManifoldDouble M B :=
  doubleMk B (true, x)

/-- `doubleProj` is a left inverse to `doubleInl`. -/
@[simp]
theorem doubleProj_doubleInl {M : Type*} (B : Set M) (x : M) :
    doubleProj (doubleInl B x) = x := by rfl

/-- `doubleProj` is a left inverse to `doubleInr`. -/
@[simp]
theorem doubleProj_doubleInr {M : Type*} (B : Set M) (x : M) :
    doubleProj (doubleInr B x) = x := by rfl

/-- The first sheet inclusion `doubleInl B` is continuous. -/
theorem doubleInl_continuous {M : Type*} [TopologicalSpace M] (B : Set M) :
    Continuous (doubleInl B) :=
  (continuous_doubleMk B).comp (continuous_const.prodMk continuous_id)

/-- The second sheet inclusion `doubleInr B` is continuous. -/
theorem doubleInr_continuous {M : Type*} [TopologicalSpace M] (B : Set M) :
    Continuous (doubleInr B) :=
  (continuous_doubleMk B).comp (continuous_const.prodMk continuous_id)

/-- The first sheet inclusion `doubleInl B` is injective. -/
theorem doubleInl_injective {M : Type*} (B : Set M) : Injective (doubleInl B) := by
  intro x y h
  exact congrArg doubleProj h

/-- The second sheet inclusion `doubleInr B` is injective. -/
theorem doubleInr_injective {M : Type*} (B : Set M) : Injective (doubleInr B) := by
  intro x y h
  exact congrArg doubleProj h

/-- Two points on opposite sheets coincide in `ManifoldDouble M B` if and only if they represent
the same point of `B`. -/
theorem doubleInl_eq_doubleInr_iff {M : Type*} (B : Set M) (x y : M) :
    doubleInl B x = doubleInr B y ↔ x = y ∧ x ∈ B := by
  rw [doubleInl, doubleInr, doubleMk_eq_iff]
  simp

/-- The ranges of the two sheet inclusions cover `ManifoldDouble M B`. -/
theorem range_doubleInl_union_range_doubleInr {M : Type*} (B : Set M) :
    range (doubleInl B) ∪ range (doubleInr B) = univ := by
  ext p
  refine ⟨fun _ => mem_univ p, fun _ => ?_⟩
  obtain ⟨⟨b, x⟩, rfl⟩ := surjective_doubleMk B p
  cases b
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

/-- The first sheet inclusion `doubleInl B : M → ManifoldDouble M B` is a topological embedding. -/
theorem isEmbedding_doubleInl {M : Type*} [TopologicalSpace M] (B : Set M) :
    Topology.IsEmbedding (doubleInl B) :=
  Topology.IsEmbedding.of_leftInverse (doubleProj_doubleInl B) continuous_doubleProj
    (doubleInl_continuous B)

/-- The second sheet inclusion `doubleInr B : M → ManifoldDouble M B` is a topological
embedding. -/
theorem isEmbedding_doubleInr {M : Type*} [TopologicalSpace M] (B : Set M) :
    Topology.IsEmbedding (doubleInr B) :=
  Topology.IsEmbedding.of_leftInverse (doubleProj_doubleInr B) continuous_doubleProj
    (doubleInr_continuous B)

/-- When `B` is closed in `M`, the first sheet inclusion `doubleInl B` is a closed embedding. -/
theorem isClosedEmbedding_doubleInl {M : Type*} [TopologicalSpace M] {B : Set M}
    (hB : IsClosed B) : Topology.IsClosedEmbedding (doubleInl B) := by
  refine ⟨isEmbedding_doubleInl B, ?_⟩
  rw [← (isQuotientMap_doubleMk B).isClosed_preimage]
  have hpre : doubleMk B ⁻¹' range (doubleInl B) =
      ({false} ×ˢ (univ : Set M)) ∪ ({true} ×ˢ B) := by
    ext ⟨b, x⟩
    cases b
    · simp [doubleInl, doubleMk_eq_iff]
    · simp only [mem_preimage, mem_range, doubleInl, doubleMk_eq_iff, mem_union, mem_prod,
        mem_singleton_iff, Bool.true_eq_false, false_and, false_or, true_and, mem_univ]
      constructor
      · rintro ⟨y, rfl, hcase⟩
        exact hcase.resolve_left (by decide)
      · intro hxB
        exact ⟨x, rfl, Or.inr hxB⟩
  rw [hpre]
  exact (isClosed_singleton.prod isClosed_univ).union (isClosed_singleton.prod hB)

/-- When `B` is closed in `M`, the second sheet inclusion `doubleInr B` is a closed embedding. -/
theorem isClosedEmbedding_doubleInr {M : Type*} [TopologicalSpace M] {B : Set M}
    (hB : IsClosed B) : Topology.IsClosedEmbedding (doubleInr B) := by
  refine ⟨isEmbedding_doubleInr B, ?_⟩
  rw [← (isQuotientMap_doubleMk B).isClosed_preimage]
  have hpre : doubleMk B ⁻¹' range (doubleInr B) =
      ({true} ×ˢ (univ : Set M)) ∪ ({false} ×ˢ B) := by
    ext ⟨b, x⟩
    cases b
    · simp only [mem_preimage, mem_range, doubleInr, doubleMk_eq_iff, mem_union, mem_prod,
        mem_singleton_iff, Bool.false_eq_true, false_and, false_or, true_and, mem_univ]
      constructor
      · rintro ⟨y, rfl, hcase⟩
        exact hcase.resolve_left (by decide)
      · intro hxB
        exact ⟨x, rfl, Or.inr hxB⟩
    · simp [doubleInr, doubleMk_eq_iff]
  rw [hpre]
  exact (isClosed_singleton.prod isClosed_univ).union (isClosed_singleton.prod hB)

/-- When `M` is Hausdorff and `B` is closed, the boundary double `ManifoldDouble M B` is
Hausdorff. -/
theorem t2Space_manifoldDouble {M : Type*} [TopologicalSpace M] [T2Space M] {B : Set M}
    (hB : IsClosed B) : T2Space (ManifoldDouble M B) := by
  refine ⟨fun p q hpq => ?_⟩
  by_cases hproj : doubleProj p = doubleProj q
  · obtain ⟨⟨bp, x⟩, rfl⟩ := surjective_doubleMk B p
    obtain ⟨⟨bq, y⟩, rfl⟩ := surjective_doubleMk B q
    have hxy : x = y := hproj
    subst hxy
    have hnotB : x ∉ B := fun hxB => hpq ((doubleMk_eq_iff B _ _).mpr ⟨rfl, Or.inr hxB⟩)
    have hne : bp ≠ bq := fun h => hpq (by rw [h])
    have hclL : IsClosed (range (doubleInl B)) := (isClosedEmbedding_doubleInl hB).isClosed_range
    have hclR : IsClosed (range (doubleInr B)) := (isClosedEmbedding_doubleInr hB).isClosed_range
    have hdisj : Disjoint (range (doubleInr B))ᶜ (range (doubleInl B))ᶜ := by
      rw [Set.disjoint_compl_left_iff_subset]
      intro z hz
      have hcov : z ∈ range (doubleInl B) ∨ z ∈ range (doubleInr B) := by
        rw [← mem_union, range_doubleInl_union_range_doubleInr]
        exact mem_univ z
      exact hcov.resolve_left hz
    cases bp <;> cases bq
    · exact (hne rfl).elim
    · refine ⟨(range (doubleInr B))ᶜ, (range (doubleInl B))ᶜ, hclR.isOpen_compl,
        hclL.isOpen_compl, ?_, ?_, hdisj⟩
      · rintro ⟨z, hz⟩
        have h := (doubleInl_eq_doubleInr_iff B x z).mp hz.symm
        exact hnotB h.2
      · rintro ⟨z, hz⟩
        have h := (doubleInl_eq_doubleInr_iff B z x).mp hz
        exact hnotB (h.1 ▸ h.2)
    · refine ⟨(range (doubleInl B))ᶜ, (range (doubleInr B))ᶜ, hclL.isOpen_compl,
        hclR.isOpen_compl, ?_, ?_, hdisj.symm⟩
      · rintro ⟨z, hz⟩
        have h := (doubleInl_eq_doubleInr_iff B z x).mp hz
        exact hnotB (h.1 ▸ h.2)
      · rintro ⟨z, hz⟩
        have h := (doubleInl_eq_doubleInr_iff B x z).mp hz.symm
        exact hnotB h.2
    · exact (hne rfl).elim
  · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hproj
    exact ⟨doubleProj ⁻¹' U, doubleProj ⁻¹' V, hU.preimage continuous_doubleProj,
      hV.preimage continuous_doubleProj, hpU, hqV, hUV.preimage doubleProj⟩

/-- When `M` is compact, the boundary double `ManifoldDouble M B` is compact. -/
theorem compactSpace_manifoldDouble {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (B : Set M) : CompactSpace (ManifoldDouble M B) := by
  refine ⟨?_⟩
  rw [← (surjective_doubleMk B).range_eq, ← image_univ]
  exact isCompact_univ.image (continuous_doubleMk B)

/-- When `M` is weakly locally compact, the boundary double `ManifoldDouble M B` is weakly
locally compact. -/
theorem weaklyLocallyCompactSpace_manifoldDouble {M : Type*} [TopologicalSpace M]
    [WeaklyLocallyCompactSpace M] (B : Set M) :
    WeaklyLocallyCompactSpace (ManifoldDouble M B) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds (doubleProj p)
  refine ⟨doubleProj ⁻¹' K, ?_, continuous_doubleProj.continuousAt.preimage_mem_nhds hKnhds⟩
  have hpre : doubleProj ⁻¹' K = doubleMk B '' (univ ×ˢ K) := by
    ext q
    constructor
    · intro hq
      obtain ⟨⟨b, x⟩, rfl⟩ := surjective_doubleMk B q
      exact ⟨(b, x), ⟨mem_univ b, hq⟩, rfl⟩
    · rintro ⟨⟨b, x⟩, ⟨_, hx⟩, rfl⟩
      exact hx
  rw [hpre]
  exact (isCompact_univ.prod hKcomp).image (continuous_doubleMk B)

private def doubleSwapFun {M : Type*} {B : Set M} :
    ManifoldDouble M B → ManifoldDouble M B :=
  Quotient.lift (fun p => doubleMk B (!p.1, p.2)) (fun _ _ h => by
    apply (doubleMk_eq_iff B _ _).mpr
    refine ⟨h.1, h.2.imp (fun hb => congrArg (!·) hb) id⟩)

private lemma doubleSwapFun_involutive {M : Type*} {B : Set M} (p : ManifoldDouble M B) :
    doubleSwapFun (doubleSwapFun p) = p := by
  obtain ⟨⟨b, x⟩, rfl⟩ := surjective_doubleMk B p
  change doubleMk B (!!b, x) = doubleMk B (b, x)
  simp

private lemma continuous_doubleSwapFun {M : Type*} [TopologicalSpace M] {B : Set M} :
    Continuous (doubleSwapFun (M := M) (B := B)) := by
  refine continuous_coinduced_dom.mpr ?_
  have hswap : Continuous (fun p : Bool × M => (!p.1, p.2)) :=
    (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd
  exact (continuous_doubleMk B).comp hswap

/-- The canonical reflection homeomorphism of `ManifoldDouble M B` exchanging the two sheets. -/
def doubleSwap {M : Type*} [TopologicalSpace M] {B : Set M} :
    ManifoldDouble M B ≃ₜ ManifoldDouble M B where
  toFun := doubleSwapFun
  invFun := doubleSwapFun
  left_inv := doubleSwapFun_involutive
  right_inv := doubleSwapFun_involutive
  continuous_toFun := continuous_doubleSwapFun
  continuous_invFun := continuous_doubleSwapFun

/-- The reflection `doubleSwap` is an involution. -/
@[simp]
theorem doubleSwap_doubleSwap {M : Type*} [TopologicalSpace M] {B : Set M}
    (p : ManifoldDouble M B) : doubleSwap (doubleSwap p) = p :=
  doubleSwapFun_involutive p

/-- `doubleSwap` sends the first sheet to the second sheet. -/
@[simp]
theorem doubleSwap_doubleInl {M : Type*} [TopologicalSpace M] (B : Set M) (x : M) :
    doubleSwap (doubleInl B x) = doubleInr B x := by rfl

/-- `doubleSwap` sends the second sheet to the first sheet. -/
@[simp]
theorem doubleSwap_doubleInr {M : Type*} [TopologicalSpace M] (B : Set M) (x : M) :
    doubleSwap (doubleInr B x) = doubleInl B x := by rfl

/-- The exact fixed-point set of `doubleSwap` is the glued boundary locus `doubleInl B '' B`. -/
theorem fixedPoints_doubleSwap {M : Type*} [TopologicalSpace M] (B : Set M) :
    {p : ManifoldDouble M B | doubleSwap p = p} = doubleInl B '' B := by
  ext p
  obtain ⟨⟨b, x⟩, rfl⟩ := surjective_doubleMk B p
  constructor
  · intro hp
    have hrel := (doubleMk_eq_iff B (!b, x) (b, x)).mp hp
    have hxB : x ∈ B := by
      rcases hrel.2 with hbb | hxB
      · cases b <;> cases hbb
      · exact hxB
    refine ⟨x, hxB, ?_⟩
    exact (doubleMk_eq_iff B (false, x) (b, x)).mpr ⟨rfl, Or.inr hxB⟩
  · rintro ⟨y, hyB, hy⟩
    have hxy := (doubleMk_eq_iff B (false, y) (b, x)).mp hy
    dsimp at hxy
    have hxB : x ∈ B := hxy.1 ▸ hyB
    exact (doubleMk_eq_iff B (!b, x) (b, x)).mpr ⟨rfl, Or.inr hxB⟩

/-- **Canonical boundary double reflection involution**: `doubleSwap` is an involutive
homeomorphism of `ManifoldDouble M B` exchanging the two sheet inclusions with exact fixed-point
set `doubleInl B '' B`. -/
theorem manifoldBoundaryDouble_involution {M : Type*} [TopologicalSpace M] (B : Set M) :
    (∀ p : ManifoldDouble M B, doubleSwap (doubleSwap p) = p) ∧
    (∀ x : M, doubleSwap (doubleInl B x) = doubleInr B x) ∧
    (∀ x : M, doubleSwap (doubleInr B x) = doubleInl B x) ∧
    {p : ManifoldDouble M B | doubleSwap p = p} = doubleInl B '' B :=
  ⟨doubleSwap_doubleSwap, doubleSwap_doubleInl B, doubleSwap_doubleInr B, fixedPoints_doubleSwap B⟩

/-- The two-sided bicollar map `B × (-1, 1) → ManifoldDouble M B` induced by a one-sided collar
`c : B × [0, 1) → M` of `B`. -/
def doubleBicollar {M : Type*} {B : Set M}
    (c : B × Set.Ico (0 : ℝ) 1 → M) (p : B × Set.Ioo (-1 : ℝ) 1) : ManifoldDouble M B :=
  if h : 0 ≤ (p.2 : ℝ) then
    doubleInl B (c (p.1, ⟨p.2.1, h, p.2.2.2⟩))
  else
    doubleInr B (c (p.1, ⟨-p.2.1, by linarith, by linarith [p.2.2.1]⟩))

/-- Value of `doubleBicollar` on nonnegative normal coordinates. -/
theorem doubleBicollar_of_nonneg {M : Type*} {B : Set M}
    (c : B × Set.Ico (0 : ℝ) 1 → M) (x : B) (t : Set.Ioo (-1 : ℝ) 1) (ht : 0 ≤ (t : ℝ)) :
    doubleBicollar c (x, t) = doubleInl B (c (x, ⟨t.1, ht, t.2.2⟩)) := by
  simp [doubleBicollar, ht]

/-- Value of `doubleBicollar` on nonpositive normal coordinates for any collar `c` of `B`. -/
theorem doubleBicollar_of_nonpos {M : Type*} [TopologicalSpace M] {B : Set M}
    {c : B × Set.Ico (0 : ℝ) 1 → M} (hc : TauCeti.IsCollar ((↑) : B → M) c)
    (x : B) (t : Set.Ioo (-1 : ℝ) 1) (ht : (t : ℝ) ≤ 0) :
    doubleBicollar c (x, t) = doubleInr B (c (x, ⟨-t.1, by linarith, by linarith [t.2.1]⟩)) := by
  by_cases h0 : 0 ≤ (t : ℝ)
  · have ht0 : (t : ℝ) = 0 := le_antisymm ht h0
    rw [doubleBicollar_of_nonneg c x t h0]
    have h1 : (⟨t.1, h0, t.2.2⟩ : Set.Ico (0 : ℝ) 1) = ⟨0, by norm_num⟩ := Subtype.ext ht0
    have h2 : (⟨-t.1, by linarith, by linarith [t.2.1]⟩ : Set.Ico (0 : ℝ) 1) =
        ⟨0, by norm_num⟩ := Subtype.ext (by linarith)
    rw [h1, h2, hc.apply_zero x]
    exact (doubleInl_eq_doubleInr_iff B x.1 x.1).mpr ⟨rfl, x.2⟩
  · simp [doubleBicollar, h0]

/-- The reflection involution `doubleSwap` reverses the normal coordinate of `doubleBicollar c`. -/
theorem doubleSwap_doubleBicollar {M : Type*} [TopologicalSpace M] {B : Set M}
    {c : B × Set.Ico (0 : ℝ) 1 → M} (hc : TauCeti.IsCollar ((↑) : B → M) c)
    (x : B) (t : Set.Ioo (-1 : ℝ) 1) :
    doubleSwap (doubleBicollar c (x, t)) =
      doubleBicollar c (x, ⟨-t.1, by linarith [t.2.2], by linarith [t.2.1]⟩) := by
  by_cases ht : 0 ≤ (t : ℝ)
  · rw [doubleBicollar_of_nonneg c x t ht, doubleSwap_doubleInl,
      doubleBicollar_of_nonpos hc x _ (by simpa using neg_nonpos.mpr ht)]
    congr 1
    exact congrArg c (Prod.ext rfl (Subtype.ext (neg_neg t.1).symm))
  · have htle : (t : ℝ) ≤ 0 := le_of_not_ge ht
    rw [doubleBicollar_of_nonpos hc x t htle, doubleSwap_doubleInr,
      doubleBicollar_of_nonneg c x _ (by simpa using neg_nonneg.mpr htle)]

/-- The two-sided bicollar map induced by a boundary collar is continuous. -/
theorem continuous_doubleBicollar {M : Type*} [TopologicalSpace M] {B : Set M}
    {c : B × Set.Ico (0 : ℝ) 1 → M} (hc : TauCeti.IsCollar ((↑) : B → M) c) :
    Continuous (doubleBicollar c) := by
  let Spos : Set (B × Set.Ioo (-1 : ℝ) 1) := {p | 0 ≤ (p.2 : ℝ)}
  let Sneg : Set (B × Set.Ioo (-1 : ℝ) 1) := {p | (p.2 : ℝ) ≤ 0}
  have hSpos : IsClosed Spos :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have hSneg : IsClosed Sneg :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have hunion : Spos ∪ Sneg = univ := by
    ext p
    simp [Spos, Sneg, le_total]
  have hcont_pos : ContinuousOn (doubleBicollar c) Spos := by
    let g : B × Set.Ioo (-1 : ℝ) 1 → ManifoldDouble M B := fun p =>
      doubleInl B (c (p.1, ⟨max (p.2 : ℝ) 0, le_max_right _ _,
        max_lt p.2.2.2 (by norm_num)⟩))
    have hg : Continuous g := by
      refine (doubleInl_continuous B).comp (hc.isOpenEmbedding.continuous.comp ?_)
      refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
      exact (continuous_subtype_val.comp continuous_snd).max continuous_const
    refine hg.continuousOn.congr (fun p hp => ?_)
    rw [doubleBicollar_of_nonneg c p.1 p.2 hp]
    dsimp [g]
    exact congrArg (doubleInl B ∘ c) (Prod.ext rfl (Subtype.ext (max_eq_left hp).symm))
  have hcont_neg : ContinuousOn (doubleBicollar c) Sneg := by
    let g : B × Set.Ioo (-1 : ℝ) 1 → ManifoldDouble M B := fun p =>
      doubleInr B (c (p.1, ⟨max (-(p.2 : ℝ)) 0, le_max_right _ _,
        max_lt (by linarith [p.2.2.1]) (by norm_num)⟩))
    have hg : Continuous g := by
      refine (doubleInr_continuous B).comp (hc.isOpenEmbedding.continuous.comp ?_)
      refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
      exact (continuous_subtype_val.comp continuous_snd).neg.max continuous_const
    refine hg.continuousOn.congr (fun p hp => ?_)
    rw [doubleBicollar_of_nonpos hc p.1 p.2 hp]
    dsimp [g]
    exact congrArg (doubleInr B ∘ c)
      (Prod.ext rfl (Subtype.ext (max_eq_left (neg_nonneg.mpr hp)).symm))
  rw [← continuousOn_univ, ← hunion]
  exact hcont_pos.union_of_isClosed hcont_neg hSpos hSneg

private lemma collar_mem_eq_zero {M : Type*} [TopologicalSpace M] {B : Set M}
    {c : B × Set.Ico (0 : ℝ) 1 → M} (hc : TauCeti.IsCollar ((↑) : B → M) c)
    {x : B} {t : Set.Ico (0 : ℝ) 1} (hB : c (x, t) ∈ B) : (t : ℝ) = 0 := by
  have hpre : (x, t) ∈ c ⁻¹' range ((↑) : B → M) := by simpa [Subtype.range_coe] using hB
  rw [hc.preimage_range] at hpre
  exact congrArg Subtype.val (mem_singleton_iff.mp hpre.2)

/-- The two-sided bicollar map induced by a boundary collar is injective. -/
theorem injective_doubleBicollar {M : Type*} [TopologicalSpace M] {B : Set M}
    {c : B × Set.Ico (0 : ℝ) 1 → M} (hc : TauCeti.IsCollar ((↑) : B → M) c) :
    Injective (doubleBicollar c) := by
  rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ h
  by_cases h1 : 0 ≤ (t₁ : ℝ) <;> by_cases h2 : 0 ≤ (t₂ : ℝ)
  · rw [doubleBicollar_of_nonneg c x₁ t₁ h1, doubleBicollar_of_nonneg c x₂ t₂ h2] at h
    have hc_eq := hc.isOpenEmbedding.injective (doubleInl_injective B h)
    have hsnd : (t₁ : ℝ) = (t₂ : ℝ) :=
      congrArg (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) (Prod.mk.inj hc_eq).2
    exact Prod.ext (Prod.mk.inj hc_eq).1 (Subtype.ext hsnd)
  · rw [doubleBicollar_of_nonneg c x₁ t₁ h1,
      doubleBicollar_of_nonpos hc x₂ t₂ (le_of_not_ge h2)] at h
    have hlr := (doubleInl_eq_doubleInr_iff B _ _).mp h
    have ht10 : (t₁ : ℝ) = 0 := collar_mem_eq_zero hc hlr.2
    have ht20 : (t₁ : ℝ) = -(t₂ : ℝ) :=
      congrArg Subtype.val (Prod.mk.inj (hc.isOpenEmbedding.injective hlr.1)).2
    linarith
  · rw [doubleBicollar_of_nonpos hc x₁ t₁ (le_of_not_ge h1),
      doubleBicollar_of_nonneg c x₂ t₂ h2] at h
    have hlr := (doubleInl_eq_doubleInr_iff B _ _).mp h.symm
    have ht20 : (t₂ : ℝ) = 0 := collar_mem_eq_zero hc hlr.2
    have ht10 : (t₂ : ℝ) = -(t₁ : ℝ) :=
      congrArg Subtype.val (Prod.mk.inj (hc.isOpenEmbedding.injective hlr.1)).2
    linarith
  · rw [doubleBicollar_of_nonpos hc x₁ t₁ (le_of_not_ge h1),
      doubleBicollar_of_nonpos hc x₂ t₂ (le_of_not_ge h2)] at h
    have hc_eq := hc.isOpenEmbedding.injective (doubleInr_injective B h)
    have hneg : -(t₁ : ℝ) = -(t₂ : ℝ) :=
      congrArg Subtype.val (Prod.mk.inj hc_eq).2
    exact Prod.ext (Prod.mk.inj hc_eq).1 (Subtype.ext (by linarith))

/-- **Collared bicollar theorem**: any boundary collar `c : B × [0, 1) → M` induces a two-sided
open embedding `B × (-1, 1) → ManifoldDouble M B` into the boundary double. -/
theorem isOpenEmbedding_doubleBicollar {M : Type*} [TopologicalSpace M] {B : Set M}
    {c : B × Set.Ico (0 : ℝ) 1 → M} (hc : TauCeti.IsCollar ((↑) : B → M) c) :
    Topology.IsOpenEmbedding (doubleBicollar c) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_doubleBicollar hc) (injective_doubleBicollar hc) ?_
  intro W hW
  rw [← (isQuotientMap_doubleMk B).isOpen_preimage]
  let ιPos : B × Set.Ico (0 : ℝ) 1 → B × Set.Ioo (-1 : ℝ) 1 :=
    fun p => (p.1, ⟨p.2.1, by linarith [p.2.2.1], p.2.2.2⟩)
  let ιNeg : B × Set.Ico (0 : ℝ) 1 → B × Set.Ioo (-1 : ℝ) 1 :=
    fun p => (p.1, ⟨-p.2.1, by linarith [p.2.2.2], by linarith [p.2.2.1]⟩)
  have hLopen : IsOpen (c '' (ιPos ⁻¹' W)) := hc.isOpenEmbedding.isOpenMap _
    (hW.preimage (continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_snd) _)))
  have hRopen : IsOpen (c '' (ιNeg ⁻¹' W)) := hc.isOpenEmbedding.isOpenMap _
    (hW.preimage (continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_snd).neg _)))
  have hpre : doubleMk B ⁻¹' (doubleBicollar c '' W) =
      ({false} ×ˢ (c '' (ιPos ⁻¹' W))) ∪ ({true} ×ˢ (c '' (ιNeg ⁻¹' W))) := by
    ext ⟨b, y⟩
    cases b
    · simp only [mem_preimage, mem_image, mem_union, mem_prod, mem_singleton_iff, true_and,
        Bool.false_eq_true, false_and, or_false]
      constructor
      · rintro ⟨⟨x, t⟩, hxtW, hxy⟩
        by_cases ht : 0 ≤ (t : ℝ)
        · rw [doubleBicollar_of_nonneg c x t ht] at hxy
          exact ⟨(x, ⟨t.1, ht, t.2.2⟩), by simpa [ιPos] using hxtW, doubleInl_injective B hxy⟩
        · rw [doubleBicollar_of_nonpos hc x t (le_of_not_ge ht)] at hxy
          have hlr := (doubleInl_eq_doubleInr_iff B y _).mp hxy.symm
          have ht0 : -(t : ℝ) = 0 := collar_mem_eq_zero hc (hlr.1 ▸ hlr.2)
          linarith
      · rintro ⟨⟨x, t⟩, hxtW, rfl⟩
        exact ⟨ιPos (x, t), hxtW, by rw [doubleBicollar_of_nonneg c x _ t.2.1]; rfl⟩
    · simp only [mem_preimage, mem_image, mem_union, mem_prod, mem_singleton_iff,
        Bool.true_eq_false, false_and, false_or, true_and]
      constructor
      · rintro ⟨⟨x, t⟩, hxtW, hxy⟩
        by_cases ht : (t : ℝ) ≤ 0
        · rw [doubleBicollar_of_nonpos hc x t ht] at hxy
          have heq : ιNeg (x, ⟨-t.1, by linarith, by linarith [t.2.1]⟩) = (x, t) :=
            Prod.ext rfl (Subtype.ext (neg_neg t.1))
          exact ⟨(x, ⟨-t.1, by linarith, by linarith [t.2.1]⟩), by simpa [heq] using hxtW,
            doubleInr_injective B hxy⟩
        · have htpos : 0 < (t : ℝ) := lt_of_not_ge ht
          rw [doubleBicollar_of_nonneg c x t htpos.le] at hxy
          have ht0 : (t : ℝ) = 0 :=
            collar_mem_eq_zero hc ((doubleInl_eq_doubleInr_iff B _ y).mp hxy).2
          linarith
      · rintro ⟨⟨x, t⟩, hxtW, rfl⟩
        refine ⟨ιNeg (x, t), hxtW, ?_⟩
        rw [doubleBicollar_of_nonpos hc x _ (by simpa [ιNeg] using neg_nonpos.mpr t.2.1)]
        exact congrArg (doubleInr B ∘ c) (Prod.ext rfl (Subtype.ext (neg_neg t.1)))
  rw [hpre]
  exact (isOpen_discrete {false} |>.prod hLopen).union (isOpen_discrete {true} |>.prod hRopen)

private def halfLineDoubleToReal :
    ManifoldDouble (Set.Ici (0 : ℝ)) {(⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))} → ℝ :=
  Quotient.lift (fun p => if p.1 then -(p.2 : ℝ) else (p.2 : ℝ)) (fun p q h => by
    rcases h with ⟨hxy, hcase⟩
    rcases hcase with hbb | hx0
    · rw [hxy, hbb]
    · have hp0 : (p.2 : ℝ) = 0 := congrArg Subtype.val (mem_singleton_iff.mp hx0)
      have hq0 : (q.2 : ℝ) = 0 := hxy ▸ hp0
      cases p.1 <;> cases q.1 <;> simp [hp0, hq0])

private def realToHalfLineDouble (t : ℝ) :
    ManifoldDouble (Set.Ici (0 : ℝ)) {(⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))} :=
  if h : 0 ≤ t then
    doubleInl _ ⟨t, h⟩
  else
    doubleInr _ ⟨-t, neg_nonneg.mpr (le_of_not_ge h)⟩

/-- Concrete witness: the boundary double of the closed half-line `[0, ∞)` glued at `0` is
canonically homeomorphic to `ℝ`. -/
def halfLineDoubleHomeomorph :
    ManifoldDouble (Set.Ici (0 : ℝ)) {(⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))} ≃ₜ ℝ where
  toFun := halfLineDoubleToReal
  invFun := realToHalfLineDouble
  left_inv p := by
    obtain ⟨⟨b, x⟩, rfl⟩ := surjective_doubleMk _ p
    cases b
    · have hx : 0 ≤ (x : ℝ) := x.2
      change realToHalfLineDouble (x : ℝ) = doubleMk _ (false, x)
      simp [realToHalfLineDouble, hx, doubleInl]
    · change realToHalfLineDouble (-(x : ℝ)) = doubleMk _ (true, x)
      by_cases hx0 : (x : ℝ) = 0
      · have hxzero : x = ⟨0, le_rfl⟩ := Subtype.ext hx0
        subst hxzero
        simp only [realToHalfLineDouble, neg_zero, le_refl, ↓reduceDIte]
        exact (doubleInl_eq_doubleInr_iff _ _ _).mpr ⟨rfl, rfl⟩
      · have hneg : ¬ 0 ≤ -(x : ℝ) := by
          have : 0 < (x : ℝ) := lt_of_le_of_ne x.2 (Ne.symm hx0)
          linarith
        simp [realToHalfLineDouble, hneg, doubleInr]
  right_inv t := by
    by_cases ht : 0 ≤ t
    · simp [realToHalfLineDouble, ht, halfLineDoubleToReal, doubleInl, doubleMk]
    · simp [realToHalfLineDouble, ht, halfLineDoubleToReal, doubleInr, doubleMk]
  continuous_toFun := by
    refine continuous_coinduced_dom.mpr ?_
    have hcont : Continuous (fun p : Bool × Set.Ici (0 : ℝ) =>
        if p.1 then -(p.2 : ℝ) else (p.2 : ℝ)) := by
      refine Continuous.if ?_ (continuous_subtype_val.comp continuous_snd).neg
        (continuous_subtype_val.comp continuous_snd)
      intro p hp
      exfalso
      have hfr : frontier {q : Bool × Set.Ici (0 : ℝ) | q.1 = true} = ∅ := by
        have hcl : IsClosed {q : Bool × Set.Ici (0 : ℝ) | q.1 = true} :=
          isClosed_discrete {true} |>.preimage continuous_fst
        have hop : IsOpen {q : Bool × Set.Ici (0 : ℝ) | q.1 = true} :=
          isOpen_discrete {true} |>.preimage continuous_fst
        rw [frontier, hcl.closure_eq, hop.interior_eq, sdiff_self]
      rw [hfr] at hp
      exact hp
    exact hcont
  continuous_invFun := by
    have hunion : Set.Ici (0 : ℝ) ∪ Set.Iic (0 : ℝ) = univ := by
      ext t
      simp
    rw [← continuousOn_univ, ← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Ici isClosed_Iic
    · let g : ℝ → ManifoldDouble (Set.Ici (0 : ℝ)) {(⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))} :=
        fun t => doubleInl _ ⟨max t 0, le_max_right t 0⟩
      have hg : Continuous g :=
        (doubleInl_continuous _).comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)
      refine hg.continuousOn.congr (fun t ht => ?_)
      have ht' : 0 ≤ t := ht
      simp [realToHalfLineDouble, ht', g]
    · let g : ℝ → ManifoldDouble (Set.Ici (0 : ℝ)) {(⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))} :=
        fun t => doubleInr _ ⟨max (-t) 0, le_max_right (-t) 0⟩
      have hg : Continuous g :=
        (doubleInr_continuous _).comp
          (Continuous.subtype_mk (continuous_neg.max continuous_const) _)
      refine hg.continuousOn.congr (fun t ht => ?_)
      by_cases h0 : 0 ≤ t
      · have ht0 : t = 0 := le_antisymm ht h0
        subst ht0
        simp only [realToHalfLineDouble, le_refl, ↓reduceDIte, g, neg_zero, max_self]
        exact (doubleInl_eq_doubleInr_iff _ _ _).mpr ⟨rfl, rfl⟩
      · have hneg : 0 ≤ -t := by linarith
        simp [realToHalfLineDouble, h0, g, max_eq_left hneg]

/-- Under `halfLineDoubleHomeomorph`, the reflection involution `doubleSwap` corresponds to
negation `x ↦ -x` on `ℝ`. -/
theorem halfLineDoubleHomeomorph_doubleSwap
    (p : ManifoldDouble (Set.Ici (0 : ℝ)) {(⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))}) :
    halfLineDoubleHomeomorph (doubleSwap p) = -halfLineDoubleHomeomorph p := by
  obtain ⟨⟨b, x⟩, rfl⟩ := surjective_doubleMk _ p
  change halfLineDoubleToReal (doubleSwapFun (doubleMk _ (b, x))) =
    -halfLineDoubleToReal (doubleMk _ (b, x))
  cases b
  · change -(x : ℝ) = -(x : ℝ)
    rfl
  · change (x : ℝ) = -(-(x : ℝ))
    exact (neg_neg _).symm

/-! ## 4. σ-Compact Precompact Regular Exhaustion Criteria -/

/-- A regular precompact exhaustion of a topological space `X`: an increasing sequence of
precompact open sets whose closures are nested inside the next open set and whose union is
all of `X`. -/
structure RegularPrecompactExhaustion (X : Type*) [TopologicalSpace X] where
  /-- The `n`-th open set in the exhaustion. -/
  openSet : ℕ → Set X
  /-- Each `openSet n` is open. -/
  isOpen : ∀ n, IsOpen (openSet n)
  /-- Each `openSet n` is precompact (its closure is compact). -/
  isCompact_closure : ∀ n, IsCompact (closure (openSet n))
  /-- The closure of `openSet n` is contained in `openSet (n + 1)`. -/
  closure_subset_succ : ∀ n, closure (openSet n) ⊆ openSet (n + 1)
  /-- The open sets cover the entire space `X`. -/
  iUnion_eq_univ : ⋃ n, openSet n = univ

namespace RegularPrecompactExhaustion

variable {X : Type*} [TopologicalSpace X] (E : RegularPrecompactExhaustion X)

/-- Each stage of a regular precompact exhaustion is contained in the next stage. -/
theorem subset_succ (n : ℕ) : E.openSet n ⊆ E.openSet (n + 1) :=
  subset_closure.trans (E.closure_subset_succ n)

/-- The sequence of open sets in a regular precompact exhaustion is monotone. -/
theorem monotone : Monotone E.openSet :=
  monotone_nat_of_le_succ E.subset_succ

/-- Every compact subset of `X` is contained in some stage of a regular precompact exhaustion. -/
theorem exists_subset_of_isCompact {K : Set X} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ E.openSet n := by
  have hcov : K ⊆ ⋃ n, E.openSet n := by
    rw [E.iUnion_eq_univ]
    exact subset_univ K
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover E.openSet E.isOpen hcov
  refine ⟨s.sup id, hs.trans ?_⟩
  refine iUnion₂_subset (fun n hn => E.monotone (Finset.le_sup (f := id) hn))

/-- Any topological space admitting a regular precompact exhaustion is σ-compact. -/
theorem sigmaCompactSpace (E : RegularPrecompactExhaustion X) : SigmaCompactSpace X := by
  rw [SigmaCompactSpace_iff_exists_compact_covering]
  refine ⟨fun n => closure (E.openSet n), E.isCompact_closure, ?_⟩
  apply eq_univ_of_univ_subset
  rw [← E.iUnion_eq_univ]
  exact iUnion_mono (fun n => subset_closure)

end RegularPrecompactExhaustion

/-- **Bidirectional exhaustion criterion**: a weakly locally compact Hausdorff space admits a
regular precompact exhaustion if and only if it is σ-compact. -/
theorem nonempty_regularPrecompactExhaustion_iff (X : Type*) [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] :
    Nonempty (RegularPrecompactExhaustion X) ↔ SigmaCompactSpace X := by
  constructor
  · rintro ⟨E⟩
    exact E.sigmaCompactSpace
  · intro _
    let K : CompactExhaustion X := CompactExhaustion.choice X
    refine ⟨{
      openSet := fun n => interior (K (n + 1))
      isOpen := fun _ => isOpen_interior
      isCompact_closure := fun n => by
        have hsub : closure (interior (K (n + 1))) ⊆ K (n + 1) :=
          closure_minimal interior_subset (K.isCompact (n + 1)).isClosed
        exact (K.isCompact (n + 1)).of_isClosed_subset isClosed_closure hsub
      closure_subset_succ := fun n => by
        have hsub : closure (interior (K (n + 1))) ⊆ K (n + 1) :=
          closure_minimal interior_subset (K.isCompact (n + 1)).isClosed
        exact hsub.trans (K.subset_interior_succ (n + 1))
      iUnion_eq_univ := by
        ext x
        simp only [mem_iUnion, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := K.exists_mem x
        exact ⟨n, K.subset_interior_succ n hn⟩
    }⟩

/-- Every second-countable locally compact Hausdorff space admits a regular precompact
exhaustion. -/
theorem exists_regularPrecompactExhaustion_of_secondCountable (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] :
    Nonempty (RegularPrecompactExhaustion X) :=
  (nonempty_regularPrecompactExhaustion_iff X).mpr inferInstance

/-- The boundary double of a σ-compact space is σ-compact. -/
theorem sigmaCompactSpace_manifoldDouble {M : Type*} [TopologicalSpace M] [SigmaCompactSpace M]
    (B : Set M) : SigmaCompactSpace (ManifoldDouble M B) := by
  rw [← isSigmaCompact_univ_iff, ← (surjective_doubleMk B).range_eq, ← image_univ]
  exact isSigmaCompact_univ.image (continuous_doubleMk B)

/-- The boundary double of a weakly locally compact, Hausdorff, σ-compact space along a closed
subset admits a regular precompact exhaustion. -/
theorem exists_regularPrecompactExhaustion_manifoldDouble {M : Type*} [TopologicalSpace M]
    [WeaklyLocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M] {B : Set M}
    (hB : IsClosed B) : Nonempty (RegularPrecompactExhaustion (ManifoldDouble M B)) := by
  have _ : WeaklyLocallyCompactSpace (ManifoldDouble M B) :=
    weaklyLocallyCompactSpace_manifoldDouble B
  have _ : T2Space (ManifoldDouble M B) := t2Space_manifoldDouble hB
  have _ : SigmaCompactSpace (ManifoldDouble M B) := sigmaCompactSpace_manifoldDouble B
  exact (nonempty_regularPrecompactExhaustion_iff (ManifoldDouble M B)).mpr inferInstance

/-- Concrete regular precompact exhaustion of `EuclideanHalfSpace (n + 1)` by open balls of
radius `k + 1`. -/
def euclideanHalfSpaceRegularPrecompactExhaustion (n : ℕ) :
    RegularPrecompactExhaustion (EuclideanHalfSpace (n + 1)) where
  openSet k := {y : EuclideanHalfSpace (n + 1) | ‖y.1‖ < (k + 1 : ℝ)}
  isOpen k := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  isCompact_closure k := by
    have hcl_half : IsClosed {v : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ v 0} :=
      isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
    have hcl_ball : IsClosed {y : EuclideanHalfSpace (n + 1) | ‖y.1‖ ≤ (k + 1 : ℝ)} :=
      isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    have hsub : closure {y : EuclideanHalfSpace (n + 1) | ‖y.1‖ < (k + 1 : ℝ)} ⊆
        {y : EuclideanHalfSpace (n + 1) | ‖y.1‖ ≤ (k + 1 : ℝ)} :=
      closure_minimal (fun _ (hy : ‖_‖ < _) => le_of_lt hy) hcl_ball
    have hcomp_ball : IsCompact {y : EuclideanHalfSpace (n + 1) | ‖y.1‖ ≤ (k + 1 : ℝ)} := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' {y : EuclideanHalfSpace (n + 1) | ‖y.1‖ ≤ (k + 1 : ℝ)} =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (k + 1 : ℝ) ∩
            {v : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ v 0} := by
        ext v
        simp only [mem_image, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨hy, y.2⟩
        · rintro ⟨hvnorm, hv0⟩
          exact ⟨⟨v, hv0⟩, hvnorm, rfl⟩
      rw [himg]
      exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (k + 1 : ℝ)).inter_right
        hcl_half
    exact hcomp_ball.of_isClosed_subset isClosed_closure hsub
  closure_subset_succ k := by
    have hcl_ball : IsClosed {y : EuclideanHalfSpace (n + 1) | ‖y.1‖ ≤ (k + 1 : ℝ)} :=
      isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    have hsub : closure {y : EuclideanHalfSpace (n + 1) | ‖y.1‖ < (k + 1 : ℝ)} ⊆
        {y : EuclideanHalfSpace (n + 1) | ‖y.1‖ ≤ (k + 1 : ℝ)} :=
      closure_minimal (fun _ (hy : ‖_‖ < _) => le_of_lt hy) hcl_ball
    refine hsub.trans (fun y (hy : ‖y.1‖ ≤ (k + 1 : ℝ)) => ?_)
    change ‖y.1‖ < ((k + 1 : ℕ) + 1 : ℝ)
    push_cast
    linarith
  iUnion_eq_univ := by
    ext y
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨⌊‖y.1‖⌋₊, Nat.lt_floor_add_one ‖y.1‖⟩

/-- Sharpness witness: no uncountable discrete space admits a regular precompact exhaustion. -/
theorem isEmpty_regularPrecompactExhaustion_of_discrete_uncountable {X : Type*}
    [TopologicalSpace X] [DiscreteTopology X] (hX : ¬ Countable X) :
    IsEmpty (RegularPrecompactExhaustion X) := by
  refine ⟨fun E => hX ?_⟩
  have hcnt : (univ : Set X).Countable := by
    rw [← E.iUnion_eq_univ]
    refine Set.countable_iUnion (fun n => ?_)
    have hfin : (closure (E.openSet n)).Finite := (E.isCompact_closure n).finite_of_discrete
    exact (hfin.subset subset_closure).countable
  exact Set.countable_univ_iff.mp hcnt

/-- Concrete non-existence witness: the uncountable space `ℕ → Bool` equipped with the discrete
topology admits no regular precompact exhaustion. -/
theorem not_nonempty_regularPrecompactExhaustion_discreteCantor :
    ¬ @Nonempty (@RegularPrecompactExhaustion (ℕ → Bool) ⊥) := by
  let _ : TopologicalSpace (ℕ → Bool) := ⊥
  have _ : DiscreteTopology (ℕ → Bool) := ⟨rfl⟩
  have hnot : ¬ Countable (ℕ → Bool) := by
    intro h
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    let g : ℕ → Bool := fun n => !(f n n)
    obtain ⟨n, hn⟩ := hf g
    have hnn := congrFun hn n
    dsimp [g] at hnn
    cases hfn : f n n <;> simp [hfn] at hnn
  exact not_nonempty_iff.mpr (isEmpty_regularPrecompactExhaustion_of_discrete_uncountable hnot)

end Geometry.FlowCurrentManifold

end

end
