module

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Slicing Numbers, Signed-Cube Equivalence, Subadditivity, and Partial Slicing Bounds

This module develops the quantitative theory of hypercube edge slicing on top of
`PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane` and
`PaperLib.Combinatorics.SimpleGraph.HammingGraph`:

1. **Affine transport and minimum slicing number**:
   `PaperLib.BooleanCube.isHyperplane_map_equiv_iff`,
   `PaperLib.BooleanCube.slicesEdge_map_equiv_iff`, the edge-slicing number
   `PaperLib.BooleanCube.slicingNumber` (with `Fin n` specialization
   `PaperLib.BooleanCube.slicingNumberNat`), trivial upper bound
   `PaperLib.BooleanCube.slicingNumber_le_card`, small-dimension values ($n \in \{0, 1, 2\}$),
   coordinate relabeling invariance `PaperLib.BooleanCube.slicingNumber_eq_of_equiv`, and direct
   bridge to `PaperLib.BooleanCube.EdgeSlicingLinearConjectureFor`.
2. **Signed hypercube $\{-1, 1\}^\iota$ equivalence**: `PaperLib.BooleanCube.signedVertex`,
   `PaperLib.BooleanCube.signedHypercubeVertices`, `PaperLib.BooleanCube.IsSignedHypercubeEdge`,
   `PaperLib.BooleanCube.SlicesAllSignedEdges`, and the canonical affine equivalence
   `PaperLib.BooleanCube.unitToSignedEquiv` ($x \mapsto 2x - \mathbf{1}$) proving equality of
   slicing numbers on $\{0, 1\}^\iota$ and $\{-1, 1\}^\iota$.
3. **Saks subadditivity**: `PaperLib.BooleanCube.slicingNumber_sum_le` and
   `PaperLib.BooleanCube.slicingNumberNat_add_le` ($S(m + n) \le S(m) + S(n)$) via orthogonal
   hyperplane lifts under `AffineSubspace.comap`.
4. **Partial edge-slicing counts**: `PaperLib.BooleanCube.slicedHypercubeEdges`,
   `PaperLib.BooleanCube.slicedEdgeCount`, `PaperLib.BooleanCube.maxSlicedEdges` ($S(Q_\iota, k)$),
   monotonicity, full-slicing threshold equivalence, product superadditivity
   `PaperLib.BooleanCube.maxSlicedEdges_sum_ge`, and the sharp witness
   `PaperLib.BooleanCube.maxSlicedEdges_fin_two_one` ($S(2, 1) = 2$).

## Main declarations

- `PaperLib.BooleanCube.slicingNumber`, `PaperLib.BooleanCube.slicingNumberNat`: minimum
  cardinality of a family of affine hyperplanes slicing all edges of $[0, 1]^\iota$ / $[0, 1]^n$.
- `PaperLib.BooleanCube.unitToSignedEquiv`, `PaperLib.BooleanCube.SlicesAllSignedEdges`,
  `PaperLib.BooleanCube.slicingNumber_eq_sInf_slicesAllSignedEdges`: affine isomorphism
  $\{0, 1\}^\iota \simeq \{-1, 1\}^\iota$ preserving hyperplanes and edge slicing.
- `PaperLib.BooleanCube.slicingNumber_sum_le`, `PaperLib.BooleanCube.slicingNumberNat_add_le`:
  subadditivity of the hypercube edge-slicing number.
- `PaperLib.BooleanCube.slicedEdgeCount`, `PaperLib.BooleanCube.maxSlicedEdges`,
  `PaperLib.BooleanCube.maxSlicedEdges_eq_total_iff`,
  `PaperLib.BooleanCube.maxSlicedEdges_sum_ge`: maximum number of hypercube edges sliceable by
  $k$ affine hyperplanes.
-/

public section

namespace PaperLib.BooleanCube

open PaperLib.AffineSubspace
open scoped RealInnerProductSpace

/-! ### 1. Affine Transport and Minimum Edge-Slicing Number -/

section AffineTransport

/-- Mapping an affine subspace along an affine equivalence preserves
`PaperLib.AffineSubspace.IsHyperplane`. -/
lemma isHyperplane_map_equiv_iff {K V₁ P₁ V₂ P₂ : Type*} [DivisionRing K] [AddCommGroup V₁]
    [Module K V₁] [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module K V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[K] P₂) (H : AffineSubspace K P₁) :
    IsHyperplane (H.map e.toAffineMap) ↔ IsHyperplane H := by
  have hnon : ((H.map e.toAffineMap : AffineSubspace K P₂) : Set P₂).Nonempty ↔
      (H : Set P₁).Nonempty := by
    rw [_root_.AffineSubspace.coe_map]
    exact Set.image_nonempty
  have hdir : (H.map e.toAffineMap).direction = H.direction.map e.linear.toLinearMap :=
    _root_.AffineSubspace.map_direction e.toAffineMap H
  let iso : Submodule K V₁ ≃o Submodule K V₂ :=
    Submodule.orderIsoMapComap e.linear
  have hiso_apply : ∀ W : Submodule K V₁, iso W = W.map e.linear.toLinearMap := fun _ ↦ rfl
  rw [isHyperplane_iff, isHyperplane_iff, hnon, hdir, ← hiso_apply, iso.isCoatom_iff]

/-- Mapping an affine subspace and endpoints by an affine equivalence preserves `SlicesEdge`. -/
lemma slicesEdge_map_equiv_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ κ)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) (v v' : EuclideanSpace ℝ ι) :
    SlicesEdge (H.map e.toAffineMap) (e v) (e v') ↔ SlicesEdge H v v' := by
  have himg : (e : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) '' openSegment ℝ v v' =
      openSegment ℝ (e v) (e v') :=
    image_openSegment ℝ e.toAffineMap v v'
  simp only [slicesEdge_iff]
  constructor
  · rintro ⟨y, ⟨hy_seg, hyH⟩, huniq⟩
    rw [← himg] at hy_seg
    rcases hy_seg with ⟨x, hx_seg, rfl⟩
    rw [_root_.AffineSubspace.mem_map] at hyH
    rcases hyH with ⟨x', hx', hxx'⟩
    have hxeq : x' = x := e.injective hxx'
    rw [hxeq] at hx'
    refine ⟨x, ⟨hx_seg, hx'⟩, fun z ⟨hz_seg, hzH⟩ ↦ e.injective (huniq (e z) ⟨?_, ?_⟩)⟩
    · rw [← himg]
      exact Set.mem_image_of_mem _ hz_seg
    · exact _root_.AffineSubspace.mem_map.mpr ⟨z, hzH, rfl⟩
  · rintro ⟨x, ⟨hx_seg, hxH⟩, huniq⟩
    refine ⟨e x, ⟨?_, ?_⟩, fun y ⟨hy_seg, hyH⟩ ↦ ?_⟩
    · rw [← himg]
      exact Set.mem_image_of_mem _ hx_seg
    · exact _root_.AffineSubspace.mem_map.mpr ⟨x, hxH, rfl⟩
    · rw [← himg] at hy_seg
      rcases hy_seg with ⟨z, hz_seg, rfl⟩
      rw [_root_.AffineSubspace.mem_map] at hyH
      rcases hyH with ⟨z', hz', hzz'⟩
      have hzeq : z' = z := e.injective hzz'
      rw [hzeq] at hz'
      exact congrArg e (huniq z ⟨hz_seg, hz'⟩)

end AffineTransport

section SlicingNumber

/-- The edge-slicing number $S(Q_\iota)$: the minimum number of affine hyperplanes in
$\mathbb{R}^\iota$ needed to slice every edge of the Boolean hypercube $[0, 1]^\iota$. -/
noncomputable def slicingNumber (ι : Type*) [Fintype ι] : ℕ :=
  sInf {k : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
    SlicesAllEdges ℋ ∧ ℋ.card = k}

/-- Definitional unfolding of `PaperLib.BooleanCube.slicingNumber`. -/
lemma slicingNumber_def (ι : Type*) [Fintype ι] :
    slicingNumber ι = sInf {k : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      SlicesAllEdges ℋ ∧ ℋ.card = k} := by
  rfl

/-- The $n$-dimensional hypercube edge-slicing number $S(n) := S(Q_{\mathrm{Fin}\,n})$. -/
noncomputable def slicingNumberNat (n : ℕ) : ℕ :=
  slicingNumber (Fin n)

/-- Definitional unfolding of `PaperLib.BooleanCube.slicingNumberNat`. -/
lemma slicingNumberNat_def (n : ℕ) :
    slicingNumberNat n = slicingNumber (Fin n) := by
  rfl

private lemma slicingNumber_set_nonempty (ι : Type*) [Fintype ι] :
    ({k : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      SlicesAllEdges ℋ ∧ ℋ.card = k}).Nonempty :=
  let ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq (ι := ι)
  ⟨Fintype.card ι, ℋ, hℋ, hcard⟩

/-- There exists an affine hyperplane family of exact cardinality `slicingNumber ι` that slices
all edges of $[0, 1]^\iota$. -/
theorem exists_slicesAllEdges_card_eq_slicingNumber (ι : Type*) [Fintype ι] :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      SlicesAllEdges ℋ ∧ ℋ.card = slicingNumber ι :=
  Nat.sInf_mem (slicingNumber_set_nonempty ι)

/-- Every finite family slicing all edges of $[0, 1]^\iota$ has size at least `slicingNumber ι`.
-/
lemma slicingNumber_le_of_slicesAllEdges {ι : Type*} [Fintype ι]
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} (h : SlicesAllEdges ℋ) :
    slicingNumber ι ≤ ℋ.card :=
  Nat.sInf_le ⟨ℋ, h, rfl⟩

/-- Trivial coordinate-hyperplane upper bound: `slicingNumber ι ≤ Fintype.card ι`. -/
theorem slicingNumber_le_card (ι : Type*) [Fintype ι] :
    slicingNumber ι ≤ Fintype.card ι :=
  let ⟨_, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq (ι := ι)
  hcard ▸ slicingNumber_le_of_slicesAllEdges hℋ

/-- Trivial upper bound $S(n) \le n$ in dimension $n$. -/
theorem slicingNumberNat_le (n : ℕ) : slicingNumberNat n ≤ n := by
  simpa [slicingNumberNat_def] using slicingNumber_le_card (Fin n)

/-- Lower bound `2 ≤ slicingNumber ι` whenever `2 ≤ Fintype.card ι`. -/
theorem two_le_slicingNumber {ι : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) :
    2 ≤ slicingNumber ι :=
  let ⟨_, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq_slicingNumber ι
  hcard ▸ two_le_card_of_slicesAllEdges hι hℋ

/-- When `ι` is empty, `slicingNumber ι = 0`. -/
@[simp] lemma slicingNumber_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] :
    slicingNumber ι = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using slicingNumber_le_card ι)

/-- When `Fintype.card ι = 1`, `slicingNumber ι = 1`. -/
lemma slicingNumber_eq_one_of_card_eq_one {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 1) :
    slicingNumber ι = 1 := by
  refine le_antisymm (hι ▸ slicingNumber_le_card ι) ?_
  obtain ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq_slicingNumber ι
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  obtain ⟨H, hH, _⟩ := hℋ.2 _ _ (isHypercubeEdge_flipCoord zero_mem_hypercubeVertices i₀)
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨H, hH⟩

/-- Base case $S(0) = 0$. -/
@[simp] lemma slicingNumberNat_zero : slicingNumberNat 0 = 0 := by
  simp [slicingNumberNat_def]

/-- Base case $S(1) = 1$. -/
@[simp] lemma slicingNumberNat_one : slicingNumberNat 1 = 1 :=
  slicingNumber_eq_one_of_card_eq_one (by simp)

/-- Base case $S(2) = 2$. -/
@[simp] lemma slicingNumberNat_two : slicingNumberNat 2 = 2 :=
  le_antisymm (slicingNumberNat_le 2) (two_le_slicingNumber (by simp))

/-- Equivalence between `EdgeSlicingLinearConjectureFor c n` and `c * n ≤ slicingNumberNat n`. -/
theorem edgeSlicingLinearConjectureFor_iff_slicingNumberNat (c : ℝ) (n : ℕ) :
    EdgeSlicingLinearConjectureFor c n ↔ c * (n : ℝ) ≤ (slicingNumberNat n : ℝ) := by
  rw [edgeSlicingLinearConjectureFor_iff, slicingNumberNat_def]
  constructor
  · intro h
    obtain ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq_slicingNumber (Fin n)
    exact hcard ▸ h ℋ hℋ
  · intro h ℋ hℋ
    exact h.trans (by exact_mod_cast slicingNumber_le_of_slicesAllEdges hℋ)

private noncomputable def coordAffineEquiv {ι κ : Type*} (e : ι ≃ κ) :
    EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ κ where
  toFun v := WithLp.toLp 2 (fun k ↦ v (e.symm k))
  invFun w := WithLp.toLp 2 (fun i ↦ w (e i))
  left_inv v := by ext i; simp
  right_inv w := by ext k; simp
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun k ↦ v (e.symm k))
      invFun := fun w ↦ WithLp.toLp 2 (fun i ↦ w (e i))
      left_inv := fun v ↦ by ext i; simp
      right_inv := fun w ↦ by ext k; simp
      map_add' := fun u v ↦ by ext k; simp
      map_smul' := fun r u ↦ by ext k; simp }
  map_vadd' v p := by ext k; simp

private lemma coordAffineEquiv_apply {ι κ : Type*} (e : ι ≃ κ)
    (v : EuclideanSpace ℝ ι) (k : κ) :
    coordAffineEquiv e v k = v (e.symm k) := by
  rfl

private lemma coordAffineEquiv_symm_apply {ι κ : Type*} (e : ι ≃ κ)
    (w : EuclideanSpace ℝ κ) (i : ι) :
    (coordAffineEquiv e).symm w i = w (e i) := by
  rfl

private lemma coordAffineEquiv_mem_hypercubeVertices_iff {ι κ : Type*} (e : ι ≃ κ)
    (v : EuclideanSpace ℝ ι) :
    coordAffineEquiv e v ∈ hypercubeVertices κ ↔ v ∈ hypercubeVertices ι := by
  simp only [mem_hypercubeVertices_iff, coordAffineEquiv_apply]
  exact ⟨fun h i ↦ by simpa using h (e i), fun h k ↦ h (e.symm k)⟩

private lemma isHypercubeEdge_coordAffineEquiv_iff {ι κ : Type*} (e : ι ≃ κ)
    (v v' : EuclideanSpace ℝ ι) :
    IsHypercubeEdge (coordAffineEquiv e v) (coordAffineEquiv e v') ↔ IsHypercubeEdge v v' := by
  simp only [isHypercubeEdge_iff, coordAffineEquiv_mem_hypercubeVertices_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, hk, huniq⟩
    refine ⟨e.symm k, hk, fun j hj ↦ ?_⟩
    have hj' : e j = k := huniq (e j) (by simpa [coordAffineEquiv_apply] using hj)
    exact (e.symm_apply_eq.mpr hj'.symm).symm
  · rintro ⟨i, hi, huniq⟩
    refine ⟨e i, by simpa [coordAffineEquiv_apply] using hi, fun k hk ↦ ?_⟩
    have hk' : e.symm k = i := huniq (e.symm k) hk
    exact e.symm_apply_eq.mp hk'

private lemma slicingNumber_le_of_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    slicingNumber κ ≤ slicingNumber ι := by
  classical
  obtain ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq_slicingNumber ι
  let eAff := coordAffineEquiv e
  let ℋ' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ κ)) :=
    ℋ.image (fun H ↦ H.map eAff.toAffineMap)
  have hℋ' : SlicesAllEdges ℋ' := by
    refine ⟨fun H' hH' ↦ ?_, fun w w' hedge ↦ ?_⟩
    · obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hH'
      exact (isHyperplane_map_equiv_iff eAff H).mpr (hℋ.1 H hH)
    · have hedge' : IsHypercubeEdge (eAff.symm w) (eAff.symm w') := by
        refine (isHypercubeEdge_coordAffineEquiv_iff e (eAff.symm w) (eAff.symm w')).mp ?_
        have hw : coordAffineEquiv e (eAff.symm w) = w := eAff.apply_symm_apply w
        have hw' : coordAffineEquiv e (eAff.symm w') = w' := eAff.apply_symm_apply w'
        rwa [hw, hw']
      obtain ⟨H, hH, hslice⟩ := hℋ.2 _ _ hedge'
      refine ⟨H.map eAff.toAffineMap, Finset.mem_image_of_mem _ hH, ?_⟩
      have hmap := (slicesEdge_map_equiv_iff eAff H (eAff.symm w) (eAff.symm w')).mpr hslice
      simpa [eAff] using hmap
  exact (slicingNumber_le_of_slicesAllEdges hℋ').trans (Finset.card_image_le.trans hcard.le)

/-- Reindexing coordinates by a bijection preserves `PaperLib.BooleanCube.slicingNumber`. -/
theorem slicingNumber_eq_of_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    slicingNumber ι = slicingNumber κ :=
  le_antisymm (slicingNumber_le_of_equiv e.symm) (slicingNumber_le_of_equiv e)

end SlicingNumber

/-! ### 2. Signed Hypercube $\{-1, 1\}^\iota$ and Affine Equivalence with $[0, 1]^\iota$ -/

section SignedCube

/-- Canonical vertex embedding $\{-1, 1\}^\iota \subseteq \mathbb{R}^\iota$ sending `true` to
`1` and `false` to `-1`. -/
def signedVertex {ι : Type*} (x : ι → Bool) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ if x j then 1 else -1)

/-- Definitional unfolding of `PaperLib.BooleanCube.signedVertex`. -/
lemma signedVertex_def {ι : Type*} (x : ι → Bool) :
    signedVertex x = WithLp.toLp 2 (fun j ↦ if x j then 1 else -1) := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.BooleanCube.signedVertex`. -/
@[simp, grind =] lemma signedVertex_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    signedVertex x i = if x i then 1 else -1 := by
  rfl

/-- `PaperLib.BooleanCube.signedVertex` is injective. -/
lemma signedVertex_injective {ι : Type*} : Function.Injective (signedVertex (ι := ι)) := by
  intro x y hxy
  ext i
  have hi := congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i) hxy
  rw [signedVertex_apply, signedVertex_apply] at hi
  cases hx : x i <;> cases hy : y i <;>
    simp only [hx, hy, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hi ⊢
  · norm_num at hi
  · norm_num at hi

/-- The signed hypercube vertex set $\{-1, 1\}^\iota \subseteq \mathbb{R}^\iota$. -/
def signedHypercubeVertices (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {v | ∀ i, v i = -1 ∨ v i = 1}

/-- Definitional unfolding of `PaperLib.BooleanCube.signedHypercubeVertices`. -/
lemma signedHypercubeVertices_def (ι : Type*) :
    signedHypercubeVertices ι = {v | ∀ i, v i = -1 ∨ v i = 1} := by
  rfl

/-- Membership characterization for `PaperLib.BooleanCube.signedHypercubeVertices`. -/
@[grind =] lemma mem_signedHypercubeVertices_iff {ι : Type*} {v : EuclideanSpace ℝ ι} :
    v ∈ signedHypercubeVertices ι ↔ ∀ i, v i = -1 ∨ v i = 1 := by
  rw [signedHypercubeVertices_def]
  rfl

/-- Every `signedVertex x` belongs to `signedHypercubeVertices ι`. -/
lemma signedVertex_mem_signedHypercubeVertices {ι : Type*} (x : ι → Bool) :
    signedVertex x ∈ signedHypercubeVertices ι := fun i ↦ by
  rw [signedVertex_apply]
  cases x i <;> simp

/-- A vector belongs to `signedHypercubeVertices ι` iff it is `signedVertex x` for some
`x : ι → Bool`. -/
lemma mem_signedHypercubeVertices_iff_exists_signedVertex {ι : Type*}
    {v : EuclideanSpace ℝ ι} :
    v ∈ signedHypercubeVertices ι ↔ ∃ x : ι → Bool, signedVertex x = v := by
  classical
  refine ⟨fun hv ↦ ⟨fun i ↦ decide (v i = 1), by
    ext i; rw [signedVertex_apply]; rcases hv i with h | h <;> simp [h]; norm_num⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact signedVertex_mem_signedHypercubeVertices x

/-- Predicate for two vectors `v, v' : EuclideanSpace ℝ ι` forming an edge of $\{-1, 1\}^\iota$.
-/
def IsSignedHypercubeEdge {ι : Type*} (v v' : EuclideanSpace ℝ ι) : Prop :=
  v ∈ signedHypercubeVertices ι ∧ v' ∈ signedHypercubeVertices ι ∧ ∃! i : ι, v i ≠ v' i

/-- Definitional unfolding of `PaperLib.BooleanCube.IsSignedHypercubeEdge`. -/
lemma isSignedHypercubeEdge_def {ι : Type*} (v v' : EuclideanSpace ℝ ι) :
    IsSignedHypercubeEdge v v' =
      (v ∈ signedHypercubeVertices ι ∧ v' ∈ signedHypercubeVertices ι ∧ ∃! i : ι, v i ≠ v' i) := by
  rfl

/-- Characterization of `PaperLib.BooleanCube.IsSignedHypercubeEdge`. -/
@[grind =] lemma isSignedHypercubeEdge_iff {ι : Type*} {v v' : EuclideanSpace ℝ ι} :
    IsSignedHypercubeEdge v v' ↔
      v ∈ signedHypercubeVertices ι ∧ v' ∈ signedHypercubeVertices ι ∧ ∃! i : ι, v i ≠ v' i := by
  rw [isSignedHypercubeEdge_def]

/-- A finite family `ℋ` of affine subspaces **slices all signed edges** of $[-1, 1]^\iota$ if
every `H ∈ ℋ` is an affine hyperplane and every edge of $\{-1, 1\}^\iota$ is sliced by at least
one `H ∈ ℋ`. -/
def SlicesAllSignedEdges {ι : Type*} [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) : Prop :=
  (∀ H ∈ ℋ, IsHyperplane H) ∧
    ∀ v v' : EuclideanSpace ℝ ι, IsSignedHypercubeEdge v v' → ∃ H ∈ ℋ, SlicesEdge H v v'

/-- Definitional unfolding of `PaperLib.BooleanCube.SlicesAllSignedEdges`. -/
lemma slicesAllSignedEdges_def {ι : Type*} [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    SlicesAllSignedEdges ℋ = ((∀ H ∈ ℋ, IsHyperplane H) ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsSignedHypercubeEdge v v' → ∃ H ∈ ℋ, SlicesEdge H v v') := by
  rfl

/-- Characterization of `PaperLib.BooleanCube.SlicesAllSignedEdges`. -/
@[grind =] lemma slicesAllSignedEdges_iff {ι : Type*} [Fintype ι]
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} :
    SlicesAllSignedEdges ℋ ↔ (∀ H ∈ ℋ, IsHyperplane H) ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsSignedHypercubeEdge v v' → ∃ H ∈ ℋ, SlicesEdge H v v' := by
  rw [slicesAllSignedEdges_def]

/-- Canonical affine isomorphism `EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ ι` sending
$x \mapsto 2x - \mathbf{1}$, mapping $[0, 1]^\iota$ onto $[-1, 1]^\iota$. -/
noncomputable def unitToSignedEquiv (ι : Type*) :
    EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ ι where
  toFun v := WithLp.toLp 2 (fun i ↦ 2 * v i - 1)
  invFun w := WithLp.toLp 2 (fun i ↦ (w i + 1) / 2)
  left_inv v := by ext i; simp only; ring
  right_inv w := by ext i; simp only; ring
  linear :=
    { toFun := fun v ↦ (2 : ℝ) • v
      invFun := fun w ↦ (1 / 2 : ℝ) • w
      left_inv := fun v ↦ by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      right_inv := fun w ↦ by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      map_add' := fun u v ↦ smul_add (2 : ℝ) u v
      map_smul' := fun r u ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' p v := by
    ext i
    change (WithLp.toLp 2 (fun j ↦ 2 * (v + p) j - 1)) i =
      ((2 : ℝ) • v + WithLp.toLp 2 (fun j ↦ 2 * p j - 1)) i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Coordinatewise evaluation of `PaperLib.BooleanCube.unitToSignedEquiv`. -/
@[simp, grind =] lemma unitToSignedEquiv_apply {ι : Type*} (v : EuclideanSpace ℝ ι) (i : ι) :
    unitToSignedEquiv ι v i = 2 * v i - 1 := by
  rfl

/-- Coordinatewise evaluation of `(PaperLib.BooleanCube.unitToSignedEquiv ι).symm`. -/
@[simp, grind =] lemma unitToSignedEquiv_symm_apply {ι : Type*} (w : EuclideanSpace ℝ ι) (i : ι) :
    (unitToSignedEquiv ι).symm w i = (w i + 1) / 2 := by
  rfl

/-- `PaperLib.BooleanCube.unitToSignedEquiv` carries `euclidVertex x` to `signedVertex x`. -/
@[simp] lemma unitToSignedEquiv_euclidVertex {ι : Type*} (x : ι → Bool) :
    unitToSignedEquiv ι (euclidVertex x) = signedVertex x := by
  ext i
  rw [unitToSignedEquiv_apply, signedVertex_apply, euclidVertex_apply]
  cases x i <;> norm_num

/-- Membership in `signedHypercubeVertices ι` corresponds under `unitToSignedEquiv` to
membership in `hypercubeVertices ι`. -/
lemma mem_signedHypercubeVertices_unitToSignedEquiv_iff {ι : Type*}
    {v : EuclideanSpace ℝ ι} :
    unitToSignedEquiv ι v ∈ signedHypercubeVertices ι ↔ v ∈ hypercubeVertices ι := by
  simp only [mem_signedHypercubeVertices_iff, mem_hypercubeVertices_iff, unitToSignedEquiv_apply]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h <;> [left; right] <;> linarith
  · rcases h with h | h <;> [left; right] <;> linarith

/-- `unitToSignedEquiv` preserves hypercube edges between $\{0, 1\}^\iota$ and $\{-1, 1\}^\iota$.
-/
lemma isSignedHypercubeEdge_unitToSignedEquiv_iff {ι : Type*} {v v' : EuclideanSpace ℝ ι} :
    IsSignedHypercubeEdge (unitToSignedEquiv ι v) (unitToSignedEquiv ι v') ↔
      IsHypercubeEdge v v' := by
  simp only [isSignedHypercubeEdge_iff, isHypercubeEdge_iff,
    mem_signedHypercubeVertices_unitToSignedEquiv_iff, unitToSignedEquiv_apply]
  have hne : ∀ i : ι, (2 * v i - 1 ≠ 2 * v' i - 1) ↔ v i ≠ v' i := fun i ↦ by
    constructor <;> intro h heq <;> apply h <;> linarith
  simp only [hne]

/-- Transporting a hyperplane family by `unitToSignedEquiv` characterizes `SlicesAllSignedEdges`
in terms of `SlicesAllEdges`. -/
theorem slicesAllSignedEdges_image_unitToSignedEquiv_iff {ι : Type*} [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    SlicesAllSignedEdges
        (@Finset.image _ _ (Classical.decEq _)
          (fun H : AffineSubspace ℝ (EuclideanSpace ℝ ι) ↦
            H.map (unitToSignedEquiv ι).toAffineMap) ℋ) ↔
      SlicesAllEdges ℋ := by
  classical
  let e := unitToSignedEquiv ι
  have himg : (@Finset.image _ _ (Classical.decEq _)
        (fun H : AffineSubspace ℝ (EuclideanSpace ℝ ι) ↦ H.map e.toAffineMap) ℋ) =
      ℋ.image (fun H ↦ H.map e.toAffineMap) := by
    convert rfl
  rw [himg]
  constructor
  · intro h
    refine ⟨fun H hH ↦ ?_, fun v v' hedge ↦ ?_⟩
    · exact (isHyperplane_map_equiv_iff e H).mp (h.1 _ (Finset.mem_image_of_mem _ hH))
    · obtain ⟨H', hH', hslice⟩ :=
        h.2 _ _ (isSignedHypercubeEdge_unitToSignedEquiv_iff.mpr hedge)
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hH'
      exact ⟨H, hH, (slicesEdge_map_equiv_iff e H v v').mp hslice⟩
  · intro h
    refine ⟨fun H' hH' ↦ ?_, fun w w' hedge ↦ ?_⟩
    · obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hH'
      exact (isHyperplane_map_equiv_iff e H).mpr (h.1 H hH)
    · have hedge' : IsHypercubeEdge (e.symm w) (e.symm w') := by
        refine isSignedHypercubeEdge_unitToSignedEquiv_iff.mp ?_
        have hw : unitToSignedEquiv ι (e.symm w) = w := e.apply_symm_apply w
        have hw' : unitToSignedEquiv ι (e.symm w') = w' := e.apply_symm_apply w'
        rwa [hw, hw']
      obtain ⟨H, hH, hslice⟩ := h.2 _ _ hedge'
      refine ⟨H.map e.toAffineMap, Finset.mem_image_of_mem _ hH, ?_⟩
      simpa [e] using (slicesEdge_map_equiv_iff e H (e.symm w) (e.symm w')).mpr hslice

/-- The minimum number of affine hyperplanes needed to slice all edges of $[-1, 1]^\iota$ equals
`PaperLib.BooleanCube.slicingNumber ι`. -/
theorem slicingNumber_eq_sInf_slicesAllSignedEdges (ι : Type*) [Fintype ι] :
    slicingNumber ι =
      sInf {k : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
        SlicesAllSignedEdges ℋ ∧ ℋ.card = k} := by
  classical
  let e := unitToSignedEquiv ι
  have h1 : sInf {k : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      SlicesAllSignedEdges ℋ ∧ ℋ.card = k} ≤ slicingNumber ι := by
    obtain ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq_slicingNumber ι
    let ℋ' := @Finset.image _ _ (Classical.decEq _)
      (fun H : AffineSubspace ℝ (EuclideanSpace ℝ ι) ↦ H.map e.toAffineMap) ℋ
    have hℋ' : SlicesAllSignedEdges ℋ' :=
      (slicesAllSignedEdges_image_unitToSignedEquiv_iff ℋ).mpr hℋ
    have hc' : ℋ'.card ≤ ℋ.card := by
      have himg : ℋ' = ℋ.image (fun H ↦ H.map e.toAffineMap) := by convert rfl
      rw [himg]
      exact Finset.card_image_le
    have hle : sInf {k : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
        SlicesAllSignedEdges ℋ ∧ ℋ.card = k} ≤ ℋ'.card :=
      Nat.sInf_le ⟨ℋ', hℋ', rfl⟩
    exact hle.trans (hc'.trans hcard.le)
  have h2 : slicingNumber ι ≤
      sInf {k : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
        SlicesAllSignedEdges ℋ ∧ ℋ.card = k} := by
    have hnon : ({k : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
        SlicesAllSignedEdges ℋ ∧ ℋ.card = k}).Nonempty := by
      obtain ⟨ℋ, hℋ, _⟩ := exists_slicesAllEdges_card_eq (ι := ι)
      exact ⟨_, @Finset.image _ _ (Classical.decEq _)
        (fun H : AffineSubspace ℝ (EuclideanSpace ℝ ι) ↦ H.map e.toAffineMap) ℋ,
        (slicesAllSignedEdges_image_unitToSignedEquiv_iff ℋ).mpr hℋ, rfl⟩
    have hmem : ∃ ℋ' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
        SlicesAllSignedEdges ℋ' ∧ ℋ'.card =
          sInf {k : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
            SlicesAllSignedEdges ℋ ∧ ℋ.card = k} :=
      Nat.sInf_mem hnon
    obtain ⟨ℋ', hℋ', hcard⟩ := hmem
    let ℋ := ℋ'.image (fun H ↦ H.map e.symm.toAffineMap)
    have hℋ : SlicesAllEdges ℋ := by
      refine ⟨fun H hH ↦ ?_, fun v v' hedge ↦ ?_⟩
      · obtain ⟨H', hH', rfl⟩ := Finset.mem_image.mp hH
        exact (isHyperplane_map_equiv_iff e.symm H').mpr (hℋ'.1 H' hH')
      · obtain ⟨H', hH', hslice⟩ :=
          hℋ'.2 (e v) (e v') (isSignedHypercubeEdge_unitToSignedEquiv_iff.mpr hedge)
        refine ⟨H'.map e.symm.toAffineMap, Finset.mem_image_of_mem _ hH', ?_⟩
        simpa [e] using (slicesEdge_map_equiv_iff e.symm H' (e v) (e v')).mpr hslice
    exact (slicingNumber_le_of_slicesAllEdges hℋ).trans
      (Finset.card_image_le.trans hcard.le)
  exact le_antisymm h2 h1

end SignedCube

/-! ### 3. Saks Subadditivity for `slicingNumber` -/

section Subadditivity

private noncomputable def projLeftAffine (ι κ : Type*) :
    EuclideanSpace ℝ (ι ⊕ κ) →ᵃ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (x ∘ Sum.inl)
  linear :=
    { toFun := fun x ↦ WithLp.toLp 2 (x ∘ Sum.inl)
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun r x ↦ by ext i; rfl }
  map_vadd' x y := by ext i; rfl

private noncomputable def projRightAffine (ι κ : Type*) :
    EuclideanSpace ℝ (ι ⊕ κ) →ᵃ[ℝ] EuclideanSpace ℝ κ where
  toFun x := WithLp.toLp 2 (x ∘ Sum.inr)
  linear :=
    { toFun := fun x ↦ WithLp.toLp 2 (x ∘ Sum.inr)
      map_add' := fun x y ↦ by ext k; rfl
      map_smul' := fun r x ↦ by ext k; rfl }
  map_vadd' x y := by ext k; rfl

private noncomputable def liftNormalLeft (ι κ : Type*) (a : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim a.ofLp 0)

private noncomputable def liftNormalRight (ι κ : Type*) (a : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim 0 a.ofLp)

private lemma inner_liftNormalLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    ⟪liftNormalLeft ι κ a, x⟫ = ⟪a, projLeftAffine ι κ x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, Fintype.sum_sum_type]
  have hright : ∑ k : κ, x (.inr k) * liftNormalLeft ι κ a (.inr k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [liftNormalLeft]
  rw [hright, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [liftNormalLeft, projLeftAffine]

private lemma inner_liftNormalRight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    ⟪liftNormalRight ι κ a, x⟫ = ⟪a, projRightAffine ι κ x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, Fintype.sum_sum_type]
  have hleft : ∑ i : ι, x (.inl i) * liftNormalRight ι κ a (.inl i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [liftNormalRight]
  rw [hleft, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [liftNormalRight, projRightAffine]

private lemma isHyperplane_comap_projLeft {ι κ : Type*} [Fintype ι] [Finite κ]
    {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hH : IsHyperplane H) :
    IsHyperplane (H.comap (projLeftAffine ι κ)) := by
  let _ := Fintype.ofFinite κ
  obtain ⟨a, ha0, b, rfl⟩ := hH.exists_isNormalVec
  have hlift0 : liftNormalLeft ι κ a ≠ 0 := fun h0 ↦ ha0 (by
    ext i
    have hi := congr_arg (fun w : EuclideanSpace ℝ (ι ⊕ κ) ↦ w (.inl i)) h0
    simpa [liftNormalLeft] using hi)
  have hEq : (innerEqHyperplane a b).comap (projLeftAffine ι κ) =
      innerEqHyperplane (liftNormalLeft ι κ a) b := by
    ext x
    simp [_root_.AffineSubspace.mem_comap, mem_innerEqHyperplane_iff, inner_liftNormalLeft]
  rw [hEq]
  exact isHyperplane_innerEqHyperplane hlift0 b

private lemma isHyperplane_comap_projRight {ι κ : Type*} [Finite ι] [Fintype κ]
    {H : AffineSubspace ℝ (EuclideanSpace ℝ κ)} (hH : IsHyperplane H) :
    IsHyperplane (H.comap (projRightAffine ι κ)) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨a, ha0, b, rfl⟩ := hH.exists_isNormalVec
  have hlift0 : liftNormalRight ι κ a ≠ 0 := fun h0 ↦ ha0 (by
    ext k
    have hk := congr_arg (fun w : EuclideanSpace ℝ (ι ⊕ κ) ↦ w (.inr k)) h0
    simpa [liftNormalRight] using hk)
  have hEq : (innerEqHyperplane a b).comap (projRightAffine ι κ) =
      innerEqHyperplane (liftNormalRight ι κ a) b := by
    ext x
    simp [_root_.AffineSubspace.mem_comap, mem_innerEqHyperplane_iff, inner_liftNormalRight]
  rw [hEq]
  exact isHyperplane_innerEqHyperplane hlift0 b

private lemma slicesEdge_comap_projLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hH : IsHyperplane H)
    {v v' : EuclideanSpace ℝ (ι ⊕ κ)}
    (hne : projLeftAffine ι κ v ≠ projLeftAffine ι κ v')
    (hs : SlicesEdge H (projLeftAffine ι κ v) (projLeftAffine ι κ v')) :
    SlicesEdge (H.comap (projLeftAffine ι κ)) v v' := by
  obtain ⟨a, _, b, rfl⟩ := hH.exists_isNormalVec
  have hEq : (innerEqHyperplane a b).comap (projLeftAffine ι κ) =
      innerEqHyperplane (liftNormalLeft ι κ a) b := by
    ext x; simp [_root_.AffineSubspace.mem_comap, mem_innerEqHyperplane_iff, inner_liftNormalLeft]
  have hvne : v ≠ v' := fun h ↦ hne (congrArg (projLeftAffine ι κ) h)
  rw [hEq, slicesEdge_innerEqHyperplane_iff hvne, inner_liftNormalLeft, inner_liftNormalLeft]
  exact (slicesEdge_innerEqHyperplane_iff hne).mp hs

private lemma slicesEdge_comap_projRight {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : AffineSubspace ℝ (EuclideanSpace ℝ κ)} (hH : IsHyperplane H)
    {v v' : EuclideanSpace ℝ (ι ⊕ κ)}
    (hne : projRightAffine ι κ v ≠ projRightAffine ι κ v')
    (hs : SlicesEdge H (projRightAffine ι κ v) (projRightAffine ι κ v')) :
    SlicesEdge (H.comap (projRightAffine ι κ)) v v' := by
  obtain ⟨a, _, b, rfl⟩ := hH.exists_isNormalVec
  have hEq : (innerEqHyperplane a b).comap (projRightAffine ι κ) =
      innerEqHyperplane (liftNormalRight ι κ a) b := by
    ext x; simp [_root_.AffineSubspace.mem_comap, mem_innerEqHyperplane_iff, inner_liftNormalRight]
  have hvne : v ≠ v' := fun h ↦ hne (congrArg (projRightAffine ι κ) h)
  rw [hEq, slicesEdge_innerEqHyperplane_iff hvne, inner_liftNormalRight, inner_liftNormalRight]
  exact (slicesEdge_innerEqHyperplane_iff hne).mp hs

/-- **Saks Subadditivity**: the hypercube edge-slicing number satisfies
$S(Q_{\iota \oplus \kappa}) \le S(Q_\iota) + S(Q_\kappa)$. -/
theorem slicingNumber_sum_le (ι κ : Type*) [Fintype ι] [Fintype κ] :
    slicingNumber (ι ⊕ κ) ≤ slicingNumber ι + slicingNumber κ := by
  classical
  obtain ⟨ℋ₁, hℋ₁, hc₁⟩ := exists_slicesAllEdges_card_eq_slicingNumber ι
  obtain ⟨ℋ₂, hℋ₂, hc₂⟩ := exists_slicesAllEdges_card_eq_slicingNumber κ
  let L₁ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (ι ⊕ κ))) :=
    ℋ₁.image (·.comap (projLeftAffine ι κ))
  let L₂ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (ι ⊕ κ))) :=
    ℋ₂.image (·.comap (projRightAffine ι κ))
  have hslice : SlicesAllEdges (L₁ ∪ L₂) := by
    refine ⟨fun H hH ↦ ?_, fun v v' hedge ↦ ?_⟩
    · rcases Finset.mem_union.mp hH with h1 | h2
      · obtain ⟨H₁, hH₁, rfl⟩ := Finset.mem_image.mp h1
        exact isHyperplane_comap_projLeft (hℋ₁.1 H₁ hH₁)
      · obtain ⟨H₂, hH₂, rfl⟩ := Finset.mem_image.mp h2
        exact isHyperplane_comap_projRight (hℋ₂.1 H₂ hH₂)
    · rcases hedge with ⟨hv, hv', s, hs_ne, hs_uniq⟩
      rcases s with i | k
      · have hproj_edge : IsHypercubeEdge (projLeftAffine ι κ v) (projLeftAffine ι κ v') := by
          refine ⟨fun j ↦ hv (.inl j), fun j ↦ hv' (.inl j), i, hs_ne, fun j hj ↦ ?_⟩
          have heq := hs_uniq (.inl j) hj
          exact Sum.inl.inj heq
        obtain ⟨H₁, hH₁, hs₁⟩ := hℋ₁.2 _ _ hproj_edge
        refine ⟨H₁.comap (projLeftAffine ι κ),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hH₁), ?_⟩
        exact slicesEdge_comap_projLeft (hℋ₁.1 H₁ hH₁) hproj_edge.ne hs₁
      · have hproj_edge : IsHypercubeEdge (projRightAffine ι κ v) (projRightAffine ι κ v') := by
          refine ⟨fun j ↦ hv (.inr j), fun j ↦ hv' (.inr j), k, hs_ne, fun j hj ↦ ?_⟩
          have heq := hs_uniq (.inr j) hj
          exact Sum.inr.inj heq
        obtain ⟨H₂, hH₂, hs₂⟩ := hℋ₂.2 _ _ hproj_edge
        refine ⟨H₂.comap (projRightAffine ι κ),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hH₂), ?_⟩
        exact slicesEdge_comap_projRight (hℋ₂.1 H₂ hH₂) hproj_edge.ne hs₂
  calc
    slicingNumber (ι ⊕ κ) ≤ (L₁ ∪ L₂).card := slicingNumber_le_of_slicesAllEdges hslice
    _ ≤ L₁.card + L₂.card := Finset.card_union_le _ _
    _ ≤ ℋ₁.card + ℋ₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = slicingNumber ι + slicingNumber κ := by rw [hc₁, hc₂]

/-- Subadditivity of the hypercube edge-slicing number in dimension:
$S(m + n) \le S(m) + S(n)$. -/
theorem slicingNumberNat_add_le (m n : ℕ) :
    slicingNumberNat (m + n) ≤ slicingNumberNat m + slicingNumberNat n := by
  rw [slicingNumberNat_def, slicingNumberNat_def, slicingNumberNat_def]
  rw [← slicingNumber_eq_of_equiv (finSumFinEquiv (m := m) (n := n))]
  exact slicingNumber_sum_le (Fin m) (Fin n)

end Subadditivity

/-! ### 4. Partial Slicing Counts and $S(Q_\iota, k)$ -/

section PartialSlicing

/-- The finite set of undirected edges of `SimpleGraph.indexedHypercubeGraph ι` sliced by at
least one hyperplane in `ℋ`. -/
noncomputable def slicedHypercubeEdges (ι : Type*) [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) : Finset (Sym2 (ι → Bool)) :=
  let _ := Classical.propDecidable
  (SimpleGraph.indexedHypercubeGraph ι).edgeFinset.filter
    (Sym2.lift ⟨fun x y ↦ ∃ H ∈ ℋ, SlicesEdge H (euclidVertex x) (euclidVertex y),
      fun _ _ ↦ propext ⟨fun ⟨H, hH, hs⟩ ↦ ⟨H, hH, hs.symm⟩,
        fun ⟨H, hH, hs⟩ ↦ ⟨H, hH, hs.symm⟩⟩⟩)

/-- Definitional unfolding of `PaperLib.BooleanCube.slicedHypercubeEdges`. -/
lemma slicedHypercubeEdges_def (ι : Type*) [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    slicedHypercubeEdges ι ℋ =
      let _ := Classical.propDecidable
      (SimpleGraph.indexedHypercubeGraph ι).edgeFinset.filter
        (Sym2.lift ⟨fun x y ↦ ∃ H ∈ ℋ, SlicesEdge H (euclidVertex x) (euclidVertex y),
          fun _ _ ↦ propext ⟨fun ⟨H, hH, hs⟩ ↦ ⟨H, hH, hs.symm⟩,
            fun ⟨H, hH, hs⟩ ↦ ⟨H, hH, hs.symm⟩⟩⟩) := by
  rfl

/-- Membership characterization in `PaperLib.BooleanCube.slicedHypercubeEdges` on `s(x, y)`. -/
lemma mem_slicedHypercubeEdges_iff {ι : Type*} [Fintype ι]
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} {x y : ι → Bool} :
    s(x, y) ∈ slicedHypercubeEdges ι ℋ ↔
      (SimpleGraph.indexedHypercubeGraph ι).Adj x y ∧
        ∃ H ∈ ℋ, SlicesEdge H (euclidVertex x) (euclidVertex y) := by
  classical
  rw [slicedHypercubeEdges_def]
  simp [SimpleGraph.mem_edgeFinset]

/-- The number of undirected edges of `Q_ι` sliced by `ℋ`. -/
noncomputable def slicedEdgeCount (ι : Type*) [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) : ℕ :=
  (slicedHypercubeEdges ι ℋ).card

/-- Definitional unfolding of `PaperLib.BooleanCube.slicedEdgeCount`. -/
lemma slicedEdgeCount_def (ι : Type*) [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    slicedEdgeCount ι ℋ = (slicedHypercubeEdges ι ℋ).card := by
  rfl

private lemma card_edgeFinset_indexedHypercubeGraph (ι : Type*) [Fintype ι] :
    (by classical exact (SimpleGraph.indexedHypercubeGraph ι).edgeFinset.card) =
      Fintype.card ι * 2 ^ (Fintype.card ι - 1) := by
  classical
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let iso : SimpleGraph.indexedHypercubeGraph ι ≃g SimpleGraph.hypercubeGraph (Fintype.card ι) :=
    SimpleGraph.hammingGraphCongr eι (Equiv.refl Bool)
  have hcard : (SimpleGraph.indexedHypercubeGraph ι).edgeFinset.card =
      (SimpleGraph.hypercubeGraph (Fintype.card ι)).edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map iso e) ?_ ?_ ?_
    · intro e he
      rcases e with ⟨x, y⟩
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact (iso.map_rel_iff).mpr he
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective iso.injective heq
    · intro e' he'
      rcases e' with ⟨x', y'⟩
      refine ⟨s(iso.symm x', iso.symm y'), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset] at he' ⊢
        exact (iso.symm.map_rel_iff).mpr he'
      · simp
  rw [hcard, SimpleGraph.card_edgeFinset_hypercubeGraph]

/-- Every hyperplane family slices at most $|\iota| 2^{|\iota| - 1}$ edges of $Q_\iota$. -/
lemma slicedEdgeCount_le_total (ι : Type*) [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    slicedEdgeCount ι ℋ ≤ Fintype.card ι * 2 ^ (Fintype.card ι - 1) := by
  classical
  rw [slicedEdgeCount_def, ← card_edgeFinset_indexedHypercubeGraph ι, slicedHypercubeEdges_def]
  convert Finset.card_filter_le _ _

private lemma indexedHypercubeGraph_adj_iff_isHypercubeEdge {ι : Type*} {x y : ι → Bool} :
    (SimpleGraph.indexedHypercubeGraph ι).Adj x y ↔
      IsHypercubeEdge (euclidVertex x) (euclidVertex y) := by
  rw [SimpleGraph.indexedHypercubeGraph_adj, isHypercubeEdge_iff]
  simp only [euclidVertex_mem_hypercubeVertices, true_and]
  have hne : ∀ i : ι, (euclidVertex x i ≠ euclidVertex y i) ↔ x i ≠ y i := fun i ↦ by
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
  simp only [hne]
  refine ⟨fun ⟨i, hi, huniq⟩ ↦ ⟨i, hi, fun j hj ↦ ?_⟩,
    fun ⟨i, hi, huniq⟩ ↦ ⟨i, hi, fun j hj ↦ ?_⟩⟩
  · by_contra hne_eq
    exact hj (huniq j hne_eq)
  · by_contra hne_eq
    exact hj (huniq j hne_eq)

/-- A hyperplane family slices all edges of $Q_\iota$ iff `slicedEdgeCount ι ℋ` equals
$|\iota| 2^{|\iota| - 1}$. -/
theorem slicedEdgeCount_eq_total_iff {ι : Type*} [Fintype ι]
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} (hH : ∀ H ∈ ℋ, IsHyperplane H) :
    slicedEdgeCount ι ℋ = Fintype.card ι * 2 ^ (Fintype.card ι - 1) ↔ SlicesAllEdges ℋ := by
  classical
  rw [slicedEdgeCount_def, ← card_edgeFinset_indexedHypercubeGraph ι]
  have hsub : slicedHypercubeEdges ι ℋ ⊆ (SimpleGraph.indexedHypercubeGraph ι).edgeFinset := by
    intro e he
    rcases e with ⟨x, y⟩
    rw [mem_slicedHypercubeEdges_iff] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact he.1
  constructor
  · intro hcard
    have hcard_ge : (SimpleGraph.indexedHypercubeGraph ι).edgeFinset.card ≤
        (slicedHypercubeEdges ι ℋ).card := by
      convert hcard.ge
    have heq : slicedHypercubeEdges ι ℋ = (SimpleGraph.indexedHypercubeGraph ι).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub hcard_ge
    refine ⟨hH, fun v v' hedge ↦ ?_⟩
    obtain ⟨hv, i, rfl⟩ := isHypercubeEdge_iff_exists_flipCoord.mp hedge
    obtain ⟨x, rfl⟩ := mem_hypercubeVertices_iff_exists_euclidVertex.mp hv
    let y : ι → Bool := Function.update x i (!x i)
    have hflip : flipCoord (euclidVertex x) i = euclidVertex y := by
      ext j; by_cases hj : j = i
      · subst hj; rw [flipCoord_apply_self]; cases hx : x j <;> simp [y, hx]
      · rw [flipCoord_apply_of_ne _ hj]; simp [y, hj]
    have hadj : (SimpleGraph.indexedHypercubeGraph ι).Adj x y :=
      SimpleGraph.indexedHypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩
    have hmem : s(x, y) ∈ slicedHypercubeEdges ι ℋ := by
      rw [heq, SimpleGraph.mem_edgeFinset]
      exact hadj
    rw [mem_slicedHypercubeEdges_iff] at hmem
    simpa [hflip] using hmem.2
  · intro hslices
    have heq : slicedHypercubeEdges ι ℋ = (SimpleGraph.indexedHypercubeGraph ι).edgeFinset := by
      refine Finset.Subset.antisymm hsub fun e he ↦ ?_
      rcases e with ⟨x, y⟩
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [mem_slicedHypercubeEdges_iff]
      exact ⟨he, hslices.2 _ _ (indexedHypercubeGraph_adj_iff_isHypercubeEdge.mp he)⟩
    rw [heq]

/-- The maximum number $S(Q_\iota, k)$ of hypercube edges of $Q_\iota$ that can be sliced by a
family of at most `k` affine hyperplanes. -/
noncomputable def maxSlicedEdges (ι : Type*) [Fintype ι] (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
    (∀ H ∈ ℋ, IsHyperplane H) ∧ ℋ.card ≤ k ∧ slicedEdgeCount ι ℋ = m}

/-- Definitional unfolding of `PaperLib.BooleanCube.maxSlicedEdges`. -/
lemma maxSlicedEdges_def (ι : Type*) [Fintype ι] (k : ℕ) :
    maxSlicedEdges ι k = sSup {m : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      (∀ H ∈ ℋ, IsHyperplane H) ∧ ℋ.card ≤ k ∧ slicedEdgeCount ι ℋ = m} := by
  rfl

private lemma maxSlicedEdges_set_nonempty (ι : Type*) [Fintype ι] (k : ℕ) :
    ({m : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      (∀ H ∈ ℋ, IsHyperplane H) ∧ ℋ.card ≤ k ∧ slicedEdgeCount ι ℋ = m}).Nonempty := by
  refine ⟨0, ∅, fun _ h ↦ absurd h (Finset.notMem_empty _), Nat.zero_le k, ?_⟩
  rw [slicedEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rcases e with ⟨x, y⟩
  rw [mem_slicedHypercubeEdges_iff] at he
  rcases he.2 with ⟨H, hH, _⟩
  exact Finset.notMem_empty H hH

private lemma maxSlicedEdges_set_bddAbove (ι : Type*) [Fintype ι] (k : ℕ) :
    BddAbove {m : ℕ | ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      (∀ H ∈ ℋ, IsHyperplane H) ∧ ℋ.card ≤ k ∧ slicedEdgeCount ι ℋ = m} := by
  refine ⟨Fintype.card ι * 2 ^ (Fintype.card ι - 1), ?_⟩
  rintro m ⟨ℋ, _, _, rfl⟩
  exact slicedEdgeCount_le_total ι ℋ

/-- Every family of at most `k` affine hyperplanes slices at most `maxSlicedEdges ι k` edges. -/
lemma slicedEdgeCount_le_maxSlicedEdges {ι : Type*} [Fintype ι] {k : ℕ}
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} (hH : ∀ H ∈ ℋ, IsHyperplane H)
    (hcard : ℋ.card ≤ k) : slicedEdgeCount ι ℋ ≤ maxSlicedEdges ι k :=
  le_csSup (maxSlicedEdges_set_bddAbove ι k) ⟨ℋ, hH, hcard, rfl⟩

/-- There exists a family of at most `k` affine hyperplanes slicing `maxSlicedEdges ι k` edges. -/
theorem exists_slicedEdgeCount_eq_maxSlicedEdges (ι : Type*) [Fintype ι] (k : ℕ) :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      (∀ H ∈ ℋ, IsHyperplane H) ∧ ℋ.card ≤ k ∧ slicedEdgeCount ι ℋ = maxSlicedEdges ι k :=
  Nat.sSup_mem (maxSlicedEdges_set_nonempty ι k) (maxSlicedEdges_set_bddAbove ι k)

/-- Upper bound `maxSlicedEdges ι k ≤ |ι| * 2 ^ (|ι| - 1)`. -/
theorem maxSlicedEdges_le_total (ι : Type*) [Fintype ι] (k : ℕ) :
    maxSlicedEdges ι k ≤ Fintype.card ι * 2 ^ (Fintype.card ι - 1) := by
  obtain ⟨ℋ, _, _, hEq⟩ := exists_slicedEdgeCount_eq_maxSlicedEdges ι k
  exact hEq ▸ slicedEdgeCount_le_total ι ℋ

/-- Monotonicity of `PaperLib.BooleanCube.maxSlicedEdges` in the hyperplane budget `k`. -/
theorem maxSlicedEdges_mono {ι : Type*} [Fintype ι] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    maxSlicedEdges ι k₁ ≤ maxSlicedEdges ι k₂ := by
  obtain ⟨ℋ, hH, hcard, hEq⟩ := exists_slicedEdgeCount_eq_maxSlicedEdges ι k₁
  exact hEq ▸ slicedEdgeCount_le_maxSlicedEdges hH (hcard.trans hk)

/-- `maxSlicedEdges ι k` achieves the full edge count `|ι| * 2 ^ (|ι| - 1)` if and only if
`slicingNumber ι ≤ k`. -/
theorem maxSlicedEdges_eq_total_iff (ι : Type*) [Fintype ι] (k : ℕ) :
    maxSlicedEdges ι k = Fintype.card ι * 2 ^ (Fintype.card ι - 1) ↔ slicingNumber ι ≤ k := by
  constructor
  · intro h
    obtain ⟨ℋ, hH, hcard, hEq⟩ := exists_slicedEdgeCount_eq_maxSlicedEdges ι k
    have hs : SlicesAllEdges ℋ := (slicedEdgeCount_eq_total_iff hH).mp (hEq.trans h)
    exact (slicingNumber_le_of_slicesAllEdges hs).trans hcard
  · intro hk
    obtain ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq_slicingNumber ι
    refine le_antisymm (maxSlicedEdges_le_total ι k) ?_
    have hfull := (slicedEdgeCount_eq_total_iff hℋ.1).mpr hℋ
    exact hfull ▸ slicedEdgeCount_le_maxSlicedEdges hℋ.1 (hcard.symm ▸ hk)

/-- Product superadditivity for partial edge slicing:
$2^{|\kappa|} S(Q_\iota, k_1) + 2^{|\iota|} S(Q_\kappa, k_2) \le
S(Q_{\iota \oplus \kappa}, k_1 + k_2)$. -/
theorem maxSlicedEdges_sum_ge (ι κ : Type*) [Fintype ι] [Fintype κ] (k₁ k₂ : ℕ) :
    2 ^ Fintype.card κ * maxSlicedEdges ι k₁ + 2 ^ Fintype.card ι * maxSlicedEdges κ k₂ ≤
      maxSlicedEdges (ι ⊕ κ) (k₁ + k₂) := by
  classical
  obtain ⟨ℋ₁, hH₁, hc₁, hEq₁⟩ := exists_slicedEdgeCount_eq_maxSlicedEdges ι k₁
  obtain ⟨ℋ₂, hH₂, hc₂, hEq₂⟩ := exists_slicedEdgeCount_eq_maxSlicedEdges κ k₂
  let L₁ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (ι ⊕ κ))) :=
    ℋ₁.image (·.comap (projLeftAffine ι κ))
  let L₂ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (ι ⊕ κ))) :=
    ℋ₂.image (·.comap (projRightAffine ι κ))
  have hH : ∀ H ∈ L₁ ∪ L₂, IsHyperplane H := fun H hH' ↦ by
    rcases Finset.mem_union.mp hH' with h1 | h2
    · obtain ⟨H₁, h1m, rfl⟩ := Finset.mem_image.mp h1
      exact isHyperplane_comap_projLeft (hH₁ H₁ h1m)
    · obtain ⟨H₂, h2m, rfl⟩ := Finset.mem_image.mp h2
      exact isHyperplane_comap_projRight (hH₂ H₂ h2m)
  have hcard : (L₁ ∪ L₂).card ≤ k₁ + k₂ :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hc₁)
      (Finset.card_image_le.trans hc₂))
  let leftLift : Sym2 (ι → Bool) × (κ → Bool) → Sym2 ((ι ⊕ κ) → Bool) := fun ⟨e, z⟩ ↦
    Sym2.map (fun x ↦ Sum.elim x z) e
  let rightLift : Sym2 (κ → Bool) × (ι → Bool) → Sym2 ((ι ⊕ κ) → Bool) := fun ⟨e, z⟩ ↦
    Sym2.map (fun y ↦ Sum.elim z y) e
  let S₁ := (slicedHypercubeEdges ι ℋ₁ ×ˢ (Finset.univ : Finset (κ → Bool))).image leftLift
  let S₂ := (slicedHypercubeEdges κ ℋ₂ ×ˢ (Finset.univ : Finset (ι → Bool))).image rightLift
  have hS₁_sub : S₁ ⊆ slicedHypercubeEdges (ι ⊕ κ) (L₁ ∪ L₂) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨⟨x₁, x₂⟩, z⟩, hmem, rfl⟩
    obtain ⟨hmem_edge, hz⟩ := Finset.mem_product.mp hmem
    rw [mem_slicedHypercubeEdges_iff] at hmem_edge
    rcases hmem_edge with ⟨hadj, H₁, hH₁_mem, hslice⟩
    change s(Sum.elim x₁ z, Sum.elim x₂ z) ∈ slicedHypercubeEdges (ι ⊕ κ) (L₁ ∪ L₂)
    rw [mem_slicedHypercubeEdges_iff]
    refine ⟨?_, H₁.comap (projLeftAffine ι κ),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hH₁_mem), ?_⟩
    · rw [SimpleGraph.indexedHypercubeGraph_adj] at hadj ⊢
      obtain ⟨i, hne, heq⟩ := hadj
      refine ⟨.inl i, hne, fun s hs ↦ ?_⟩
      rcases s with j | k
      · exact heq j fun h ↦ hs (congrArg Sum.inl h)
      · rfl
    · have hproj₁ : projLeftAffine ι κ (euclidVertex (Sum.elim x₁ z)) = euclidVertex x₁ := by
        ext i; rfl
      have hproj₂ : projLeftAffine ι κ (euclidVertex (Sum.elim x₂ z)) = euclidVertex x₂ := by
        ext i; rfl
      have hne : euclidVertex x₁ ≠ euclidVertex x₂ := by
        rw [indexedHypercubeGraph_adj_iff_isHypercubeEdge] at hadj; exact hadj.ne
      exact slicesEdge_comap_projLeft (hH₁ H₁ hH₁_mem) (by simpa [hproj₁, hproj₂] using hne)
        (by simpa [hproj₁, hproj₂] using hslice)
  have hS₂_sub : S₂ ⊆ slicedHypercubeEdges (ι ⊕ κ) (L₁ ∪ L₂) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨⟨y₁, y₂⟩, z⟩, hmem, rfl⟩
    obtain ⟨hmem_edge, hz⟩ := Finset.mem_product.mp hmem
    rw [mem_slicedHypercubeEdges_iff] at hmem_edge
    rcases hmem_edge with ⟨hadj, H₂, hH₂_mem, hslice⟩
    change s(Sum.elim z y₁, Sum.elim z y₂) ∈ slicedHypercubeEdges (ι ⊕ κ) (L₁ ∪ L₂)
    rw [mem_slicedHypercubeEdges_iff]
    refine ⟨?_, H₂.comap (projRightAffine ι κ),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hH₂_mem), ?_⟩
    · rw [SimpleGraph.indexedHypercubeGraph_adj] at hadj ⊢
      obtain ⟨k, hne, heq⟩ := hadj
      refine ⟨.inr k, hne, fun s hs ↦ ?_⟩
      rcases s with i | l
      · rfl
      · exact heq l fun h ↦ hs (congrArg Sum.inr h)
    · have hproj₁ : projRightAffine ι κ (euclidVertex (Sum.elim z y₁)) = euclidVertex y₁ := by
        ext k; rfl
      have hproj₂ : projRightAffine ι κ (euclidVertex (Sum.elim z y₂)) = euclidVertex y₂ := by
        ext k; rfl
      have hne : euclidVertex y₁ ≠ euclidVertex y₂ := by
        rw [indexedHypercubeGraph_adj_iff_isHypercubeEdge] at hadj; exact hadj.ne
      exact slicesEdge_comap_projRight (hH₂ H₂ hH₂_mem) (by simpa [hproj₁, hproj₂] using hne)
        (by simpa [hproj₁, hproj₂] using hslice)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨⟨⟨x₁, x₂⟩, z₁⟩, hm₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨⟨y₁, y₂⟩, z₂⟩, _, heq⟩
    have hadj₁ : (SimpleGraph.indexedHypercubeGraph ι).Adj x₁ x₂ := by
      have := (Finset.mem_product.mp hm₁).1
      rw [mem_slicedHypercubeEdges_iff] at this; exact this.1
    obtain ⟨i, hne₁, _⟩ := (SimpleGraph.indexedHypercubeGraph_adj).mp hadj₁
    change s(Sum.elim z₂ y₁, Sum.elim z₂ y₂) = s(Sum.elim x₁ z₁, Sum.elim x₂ z₁) at heq
    rcases Sym2.eq_iff.mp heq with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have h1 := congrFun hL (.inl i)
      have h2 := congrFun hR (.inl i)
      simp only [Sum.elim_inl] at h1 h2
      exact hne₁ (h1.symm.trans h2)
    · have h1 := congrFun hL (.inl i)
      have h2 := congrFun hR (.inl i)
      simp only [Sum.elim_inl] at h1 h2
      exact hne₁ (h2.symm.trans h1)
  have hleft_inj : ∀ a ∈ slicedHypercubeEdges ι ℋ₁ ×ˢ (Finset.univ : Finset (κ → Bool)),
      ∀ b ∈ slicedHypercubeEdges ι ℋ₁ ×ˢ (Finset.univ : Finset (κ → Bool)),
      leftLift a = leftLift b → a = b := by
    rintro ⟨⟨x₁, x₂⟩, z₁⟩ _ ⟨⟨x₁', x₂'⟩, z₂⟩ _ heq
    have hz : z₁ = z₂ := funext fun k ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨hL, _⟩ | ⟨hL, _⟩ <;> exact congrFun hL (.inr k)
    subst hz
    ext1
    · change s(x₁, x₂) = s(x₁', x₂')
      rcases Sym2.eq_iff.mp heq with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · have hx1 : x₁ = x₁' := funext fun i ↦ congrFun hL (.inl i)
        have hx2 : x₂ = x₂' := funext fun i ↦ congrFun hR (.inl i)
        rw [hx1, hx2]
      · have hx1 : x₁ = x₂' := funext fun i ↦ congrFun hL (.inl i)
        have hx2 : x₂ = x₁' := funext fun i ↦ congrFun hR (.inl i)
        rw [hx1, hx2, Sym2.eq_swap]
    · rfl
  have hright_inj : ∀ a ∈ slicedHypercubeEdges κ ℋ₂ ×ˢ (Finset.univ : Finset (ι → Bool)),
      ∀ b ∈ slicedHypercubeEdges κ ℋ₂ ×ˢ (Finset.univ : Finset (ι → Bool)),
      rightLift a = rightLift b → a = b := by
    rintro ⟨⟨y₁, y₂⟩, z₁⟩ _ ⟨⟨y₁', y₂'⟩, z₂⟩ _ heq
    have hz : z₁ = z₂ := funext fun i ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨hL, _⟩ | ⟨hL, _⟩ <;> exact congrFun hL (.inl i)
    subst hz
    ext1
    · change s(y₁, y₂) = s(y₁', y₂')
      rcases Sym2.eq_iff.mp heq with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · have hy1 : y₁ = y₁' := funext fun k ↦ congrFun hL (.inr k)
        have hy2 : y₂ = y₂' := funext fun k ↦ congrFun hR (.inr k)
        rw [hy1, hy2]
      · have hy1 : y₁ = y₂' := funext fun k ↦ congrFun hL (.inr k)
        have hy2 : y₂ = y₁' := funext fun k ↦ congrFun hR (.inr k)
        rw [hy1, hy2, Sym2.eq_swap]
    · rfl
  have hcS₁ : S₁.card = 2 ^ Fintype.card κ * slicedEdgeCount ι ℋ₁ := by
    rw [Finset.card_image_of_injOn hleft_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, mul_comm, slicedEdgeCount_def]
  have hcS₂ : S₂.card = 2 ^ Fintype.card ι * slicedEdgeCount κ ℋ₂ := by
    rw [Finset.card_image_of_injOn hright_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, mul_comm, slicedEdgeCount_def]
  have hle_total : (S₁ ∪ S₂).card ≤ slicedEdgeCount (ι ⊕ κ) (L₁ ∪ L₂) :=
    Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcS₁, hcS₂, hEq₁, hEq₂] at hle_total
  exact hle_total.trans (slicedEdgeCount_le_maxSlicedEdges hH hcard)

private lemma sum_cycle_four_lt_zero_le_two {p q r s : ℝ} (hsum : p + r = q + s) :
    (if p * q < 0 then 1 else 0) + (if q * r < 0 then 1 else 0) +
      (if r * s < 0 then 1 else 0) + (if s * p < 0 then 1 else 0) ≤ 2 := by
  by_contra hgt
  have hp0 : p ≠ 0 := by
    rintro rfl; simp only [zero_mul, lt_irrefl, ↓reduceIte, mul_zero] at hgt
    split_ifs at hgt <;> omega
  have hq0 : q ≠ 0 := by
    rintro rfl; simp only [mul_zero, zero_mul, lt_irrefl, ↓reduceIte] at hgt
    split_ifs at hgt <;> omega
  have hr0 : r ≠ 0 := by
    rintro rfl; simp only [mul_zero, zero_mul, lt_irrefl, ↓reduceIte] at hgt
    split_ifs at hgt <;> omega
  have hs0 : s ≠ 0 := by
    rintro rfl; simp only [mul_zero, zero_mul, lt_irrefl, ↓reduceIte] at hgt
    split_ifs at hgt <;> omega
  have hpq : p * q < 0 := by
    by_contra h
    have h1 : q * r < 0 := by by_contra h'; split_ifs at hgt <;> omega
    have h2 : r * s < 0 := by by_contra h'; split_ifs at hgt <;> omega
    have h3 : s * p < 0 := by by_contra h'; split_ifs at hgt; omega
    have hsq : 0 < (p * q * r * s) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp0 hq0) hr0) hs0)
    have hprod : (p * q) * ((q * r) * (r * s) * (s * p)) = (p * q * r * s) ^ 2 := by ring
    have hge : 0 ≤ p * q := not_lt.mp h
    have hneg : (q * r) * (r * s) * (s * p) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3
    linarith [hsq, hprod, mul_nonpos_of_nonneg_of_nonpos hge hneg.le]
  have hqr : q * r < 0 := by
    by_contra h
    have h1 : r * s < 0 := by by_contra h'; split_ifs at hgt <;> omega
    have h2 : s * p < 0 := by by_contra h'; split_ifs at hgt; omega
    have hsq : 0 < (p * q * r * s) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp0 hq0) hr0) hs0)
    have hprod : (q * r) * ((p * q) * (r * s) * (s * p)) = (p * q * r * s) ^ 2 := by ring
    have hge : 0 ≤ q * r := not_lt.mp h
    have hneg : (p * q) * (r * s) * (s * p) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hpq h1) h2
    linarith [hsq, hprod, mul_nonpos_of_nonneg_of_nonpos hge hneg.le]
  have hrs : r * s < 0 := by
    by_contra h
    have h1 : s * p < 0 := by by_contra h'; split_ifs at hgt; omega
    have hsq : 0 < (p * q * r * s) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp0 hq0) hr0) hs0)
    have hprod : (r * s) * ((p * q) * (q * r) * (s * p)) = (p * q * r * s) ^ 2 := by ring
    have hge : 0 ≤ r * s := not_lt.mp h
    have hneg : (p * q) * (q * r) * (s * p) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hpq hqr) h1
    linarith [hsq, hprod, mul_nonpos_of_nonneg_of_nonpos hge hneg.le]
  rcases lt_or_gt_of_ne hp0 with hp | hp
  · have hq : 0 < q := by nlinarith
    have hr : r < 0 := by nlinarith
    have hs : 0 < s := by nlinarith
    linarith
  · have hq : q < 0 := by nlinarith
    have hr : 0 < r := by nlinarith
    have hs : s < 0 := by nlinarith
    linarith

private lemma fin_two_bool_cases (x : Fin 2 → Bool) :
    x = (fun _ ↦ false) ∨ x = (fun i ↦ decide (i = 0)) ∨
      x = (fun i ↦ decide (i = 1)) ∨ x = (fun _ ↦ true) := by
  cases h0 : x 0 <;> cases h1 : x 1
  · left; ext i; fin_cases i <;> assumption
  · right; right; left; ext i; fin_cases i <;> assumption
  · right; left; ext i; fin_cases i <;> assumption
  · right; right; right; ext i; fin_cases i <;> assumption

private lemma fin_two_adj_mem_cycle {x y : Fin 2 → Bool}
    (hadj : (SimpleGraph.indexedHypercubeGraph (Fin 2)).Adj x y) :
    s(x, y) ∈ ({s(fun _ ↦ false, fun i ↦ decide (i = 0)),
        s(fun i ↦ decide (i = 0), fun _ ↦ true),
        s(fun _ ↦ true, fun i ↦ decide (i = 1)),
        s(fun i ↦ decide (i = 1), fun _ ↦ false)} : Finset (Sym2 (Fin 2 → Bool))) := by
  rw [SimpleGraph.indexedHypercubeGraph_adj] at hadj
  obtain ⟨i, hne, heq⟩ := hadj
  have hxy : (x 0 ≠ y 0 ∧ x 1 = y 1) ∨ (x 1 ≠ y 1 ∧ x 0 = y 0) := by
    fin_cases i
    · left; exact ⟨hne, heq 1 (by decide)⟩
    · right; exact ⟨hne, heq 0 (by decide)⟩
  rcases fin_two_bool_cases x with rfl | rfl | rfl | rfl <;>
    rcases fin_two_bool_cases y with rfl | rfl | rfl | rfl
  all_goals
    first
    | (simp [Sym2.eq_swap]; done)
    | (exfalso; revert hxy; decide)

/-- Sharp witness in dimension `2`: `maxSlicedEdges (Fin 2) 1 = 2` (a single hyperplane
`x₀ = 1/2` slices 2 edges of $Q_2$, and no single hyperplane can slice 3 or 4 edges). -/
theorem maxSlicedEdges_fin_two_one : maxSlicedEdges (Fin 2) 1 = 2 := by
  classical
  let f00 : Fin 2 → Bool := fun _ ↦ false
  let f10 : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let f01 : Fin 2 → Bool := fun i ↦ decide (i = 1)
  let f11 : Fin 2 → Bool := fun _ ↦ true
  have hadj₁ : (SimpleGraph.indexedHypercubeGraph (Fin 2)).Adj f00 f10 := by
    rw [SimpleGraph.indexedHypercubeGraph_adj]; refine ⟨0, by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all [f00, f10]
  have hadj₂ : (SimpleGraph.indexedHypercubeGraph (Fin 2)).Adj f10 f11 := by
    rw [SimpleGraph.indexedHypercubeGraph_adj]; refine ⟨1, by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all [f10, f11]
  have hadj₃ : (SimpleGraph.indexedHypercubeGraph (Fin 2)).Adj f11 f01 := by
    rw [SimpleGraph.indexedHypercubeGraph_adj]; refine ⟨0, by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all [f11, f01]
  have hadj₄ : (SimpleGraph.indexedHypercubeGraph (Fin 2)).Adj f01 f00 := by
    rw [SimpleGraph.indexedHypercubeGraph_adj]; refine ⟨1, by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all [f01, f00]
  refine le_antisymm ?_ ?_
  · obtain ⟨ℋ, hH, hc, hEq⟩ := exists_slicedEdgeCount_eq_maxSlicedEdges (Fin 2) 1
    rw [← hEq, slicedEdgeCount_def]
    rcases Finset.eq_empty_or_nonempty ℋ with rfl | hne
    · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        rcases e with ⟨x, y⟩; rw [mem_slicedHypercubeEdges_iff] at he
        rcases he.2 with ⟨H, hHm, _⟩; exact Finset.notMem_empty H hHm)]
      decide
    · obtain ⟨H₀, hH₀_mem⟩ := hne
      have hℋ_eq : ℋ = {H₀} := by
        rw [Finset.card_le_one] at hc
        ext H
        exact ⟨fun hHm ↦ Finset.mem_singleton.mpr (hc H hHm H₀ hH₀_mem),
          fun hHm ↦ (Finset.mem_singleton.mp hHm) ▸ hH₀_mem⟩
      subst hℋ_eq
      obtain ⟨a, _, b, rfl⟩ := (hH H₀ hH₀_mem).exists_isNormalVec
      let S := slicedHypercubeEdges (Fin 2) {innerEqHyperplane a b}
      have hsub_union : S ⊆
          (if s(f00, f10) ∈ S then {s(f00, f10)} else ∅) ∪
            ((if s(f10, f11) ∈ S then {s(f10, f11)} else ∅) ∪
              ((if s(f11, f01) ∈ S then {s(f11, f01)} else ∅) ∪
                (if s(f01, f00) ∈ S then {s(f01, f00)} else ∅))) := by
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          have hadj_xy : (SimpleGraph.indexedHypercubeGraph (Fin 2)).Adj x y :=
            (mem_slicedHypercubeEdges_iff.mp he).1
          have hmem := fin_two_adj_mem_cycle hadj_xy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3 | h4
          · rw [h1] at he ⊢; simp [f00, f10, he]
          · rw [h2] at he ⊢; simp [f10, f11, he]
          · rw [h3] at he ⊢; simp [f11, f01, he]
          · rw [h4] at he ⊢; simp [f01, f00, he]
      have hcard_le : S.card ≤ (if s(f00, f10) ∈ S then 1 else 0) +
          (if s(f10, f11) ∈ S then 1 else 0) + (if s(f11, f01) ∈ S then 1 else 0) +
          (if s(f01, f00) ∈ S then 1 else 0) := by
        have h1 := Finset.card_le_card hsub_union
        have h2 := h1.trans (Finset.card_union_le _ _)
        have h3 := h2.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
        have h4 := h3.trans
          (Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _)
        have hc : ∀ e : Sym2 (Fin 2 → Bool),
            (if e ∈ S then ({e} : Finset (Sym2 (Fin 2 → Bool))) else ∅).card =
              if e ∈ S then 1 else 0 := fun e ↦ by split_ifs <;> simp
        rw [hc, hc, hc, hc] at h4
        omega
      have hs_iff : ∀ {x y : Fin 2 → Bool},
          (SimpleGraph.indexedHypercubeGraph (Fin 2)).Adj x y →
          (s(x, y) ∈ S ↔ (⟪a, euclidVertex x⟫ - b) * (⟪a, euclidVertex y⟫ - b) < 0) := by
        intro x y hadj
        dsimp only [S]
        rw [mem_slicedHypercubeEdges_iff]
        have hne' : euclidVertex x ≠ euclidVertex y :=
          (indexedHypercubeGraph_adj_iff_isHypercubeEdge.mp hadj).ne
        simp only [hadj, true_and, Finset.mem_singleton, exists_eq_left,
          slicesEdge_innerEqHyperplane_iff hne']
      have hsum : (⟪a, euclidVertex f00⟫ - b) + (⟪a, euclidVertex f11⟫ - b) =
          (⟪a, euclidVertex f10⟫ - b) + (⟪a, euclidVertex f01⟫ - b) := by
        have hv : euclidVertex f00 + euclidVertex f11 = euclidVertex f10 + euclidVertex f01 := by
          ext i; fin_cases i <;> simp [f00, f10, f01, f11]
        have hin : ⟪a, euclidVertex f00 + euclidVertex f11⟫ =
            ⟪a, euclidVertex f10 + euclidVertex f01⟫ := by rw [hv]
        rw [inner_add_right, inner_add_right] at hin
        linarith
      simp only [hs_iff hadj₁, hs_iff hadj₂, hs_iff hadj₃, hs_iff hadj₄] at hcard_le
      exact hcard_le.trans (sum_cycle_four_lt_zero_le_two hsum)
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : e₀ ≠ 0 := fun h0 ↦ by
      have h1 : e₀ 0 = 0 := by simp [h0]
      simp [e₀] at h1
    let H₀ := innerEqHyperplane e₀ (1 / 2 : ℝ)
    have hH₀ : ∀ H ∈ ({H₀} : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
        IsHyperplane H := by
      intro H hH; rw [Finset.mem_singleton.mp hH]
      exact isHyperplane_innerEqHyperplane he₀ (1 / 2)
    have htwo : 2 ≤ slicedEdgeCount (Fin 2) {H₀} := by
      have hm1 : s(f00, f10) ∈ slicedHypercubeEdges (Fin 2) {H₀} := by
        rw [mem_slicedHypercubeEdges_iff]
        refine ⟨hadj₁, H₀, Finset.mem_singleton_self H₀, ?_⟩
        rw [slicesEdge_innerEqHyperplane_iff
          (indexedHypercubeGraph_adj_iff_isHypercubeEdge.mp hadj₁).ne]
        have hin00 : ⟪e₀, euclidVertex f00⟫ = 0 := by
          simp [e₀, f00]
        have hin10 : ⟪e₀, euclidVertex f10⟫ = 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
          simp [e₀, f10]
        rw [hin00, hin10]; norm_num
      have hm2 : s(f01, f11) ∈ slicedHypercubeEdges (Fin 2) {H₀} := by
        rw [mem_slicedHypercubeEdges_iff]
        refine ⟨hadj₃.symm, H₀, Finset.mem_singleton_self H₀, ?_⟩
        rw [slicesEdge_innerEqHyperplane_iff
          (indexedHypercubeGraph_adj_iff_isHypercubeEdge.mp hadj₃.symm).ne]
        have hin01 : ⟪e₀, euclidVertex f01⟫ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
          simp [e₀, f01]
        have hin11 : ⟪e₀, euclidVertex f11⟫ = 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
          simp [e₀, f11]
        rw [hin01, hin11]; norm_num
      have hne12 : s(f00, f10) ≠ s(f01, f11) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨hL, _⟩ | ⟨hL, _⟩
        · exact absurd (congrFun hL 1) (by simp [f00, f01])
        · exact absurd (congrFun hL 1) (by simp [f00, f11])
      calc 2 = ({s(f00, f10), s(f01, f11)} : Finset (Sym2 (Fin 2 → Bool))).card :=
            (Finset.card_pair hne12).symm
        _ ≤ slicedEdgeCount (Fin 2) {H₀} :=
            Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨hm1, Finset.singleton_subset_iff.mpr hm2⟩)
    exact htwo.trans (slicedEdgeCount_le_maxSlicedEdges hH₀ (by simp))

end PartialSlicing

end PaperLib.BooleanCube

