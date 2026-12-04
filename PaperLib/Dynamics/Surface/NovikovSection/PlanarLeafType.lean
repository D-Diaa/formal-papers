module

public import PaperLib.Dynamics.Surface.NovikovSection.Basic

/-!
# Canonical Planar Leaf Discs and Electron/Hole Leaf Types

Coordinate-free planar regions bounded by compact planar leaves in `ℝ³`, together with both the
differential projected-gradient normal leaf type and the topological collar leaf type for level sets
`{F = 0}`:

1. **Canonical planar leaf disc and interior**: for a plane normal `H : EuclideanSpace ℝ (Fin 3)`
   and a subset `γ ⊆ ℝ³`, `planarLeafDisc H γ` is the union of `γ` with all bounded connected
   components of `orthoPlane H y \ γ` in planes `orthoPlane H x` meeting `γ`, and
   `planarLeafInterior H γ = planarLeafDisc H γ \ γ`. Both commute strictly with arbitrary
   translations `(· + u)` and are invariant under nonzero rescalings of `H`.
2. **Differential normal leaf type**: `IsElectronLikeLeaf`, `IsHoleLikeLeaf`, and
   `normalLeafType : ℤ` (`+1`, `-1`, or `0`) via `Function.planeGradient H F` and
   `Set.IsOutwardNormalAt (planarLeafDisc H γ)`.
3. **Topological collar leaf type**: `IsTopologicalElectronLeaf`, `IsTopologicalHoleLeaf`, and
   `topologicalLeafType : ℤ` (`+1`, `-1`, or `0`) determined by the sign of `F` on
   `planarLeafInterior H γ` in a neighborhood of `γ` (immune to horizontal inflection circles and
   applicable to piecewise-linear surfaces), together with mutual-exclusivity and compatibility
   lemmas against `IsElectronLikeLeaf` / `IsHoleLikeLeaf`.
4. **Lattice equivariance and sign reversal**: translating `γ` by a period of `F` preserves both
   `normalLeafType` and `topologicalLeafType`, while translating `γ` by an antiperiod reverses sign.
5. **Concrete witnesses (under standard Lean axioms)**: explicit computation of `planarLeafDisc` and
   `planarLeafInterior` for the horizontal unit circle in `ℝ³`, realizing both electron-like (`+1`)
   and hole-like (`-1`) differential and topological leaf types.

## Main definitions

- `PaperLib.Dynamics.planarLeafDisc`, `PaperLib.Dynamics.planarLeafInterior`
- `PaperLib.Dynamics.IsElectronLikeLeaf`, `PaperLib.Dynamics.IsHoleLikeLeaf`,
  `PaperLib.Dynamics.normalLeafType`
- `PaperLib.Dynamics.IsTopologicalElectronLeaf`, `PaperLib.Dynamics.IsTopologicalHoleLeaf`,
  `PaperLib.Dynamics.topologicalLeafType`

## Main results

- `PaperLib.Dynamics.subset_planarLeafDisc`, `PaperLib.Dynamics.planarLeafDisc_translate`,
  `PaperLib.Dynamics.planarLeafInterior_translate`, `PaperLib.Dynamics.planarLeafDisc_smul_left`,
  `PaperLib.Dynamics.planarLeafInterior_smul_left`
- `PaperLib.Dynamics.not_isElectronLikeLeaf_and_isHoleLikeLeaf`,
  `PaperLib.Dynamics.normalLeafType_translate_of_periodic`
- `PaperLib.Dynamics.not_isTopologicalElectronLeaf_and_isTopologicalHoleLeaf`,
  `PaperLib.Dynamics.not_isTopologicalElectronLeaf_and_isHoleLikeLeaf`,
  `PaperLib.Dynamics.not_isTopologicalHoleLeaf_and_isElectronLikeLeaf`,
  `PaperLib.Dynamics.topologicalLeafType_translate_of_periodic`
- `PaperLib.Dynamics.planarLeafDisc_horizontalUnitCircle`,
  `PaperLib.Dynamics.normalLeafType_horizontalUnitCircle`,
  `PaperLib.Dynamics.topologicalLeafType_horizontalUnitCircle`
-/

public section

namespace PaperLib.Dynamics

open Filter Set
open scoped Topology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Coordinate-Free Planar Leaf Disc and Interior -/

section PlanarLeafDisc

/-- Canonical planar region bounded by `γ` in the affine planes orthogonal to `H`: `γ` together
with every point `y` lying in `orthoPlane H x` (for some `x ∈ γ`) whose connected component in
`orthoPlane H y \ γ` is bounded. For a Jordan curve `γ ⊆ orthoPlane H x₀`, this is the closed
planar topological disc bounded by `γ`. -/
def planarLeafDisc (H : E₃) (γ : Set E₃) : Set E₃ :=
  γ ∪ {y : E₃ | (∃ x ∈ γ, y ∈ orthoPlane H x) ∧
    Bornology.IsBounded (connectedComponentIn (orthoPlane H y \ γ) y)}

lemma planarLeafDisc_def (H : E₃) (γ : Set E₃) :
    planarLeafDisc H γ =
      (γ ∪ {y : E₃ | (∃ x ∈ γ, y ∈ orthoPlane H x) ∧
        Bornology.IsBounded (connectedComponentIn (orthoPlane H y \ γ) y)}) := by rfl

/-- Open planar interior `planarLeafDisc H γ \ γ` bounded by `γ`. -/
def planarLeafInterior (H : E₃) (γ : Set E₃) : Set E₃ :=
  planarLeafDisc H γ \ γ

lemma planarLeafInterior_def (H : E₃) (γ : Set E₃) :
    planarLeafInterior H γ = planarLeafDisc H γ \ γ := by rfl

/-- `γ` is always contained in `planarLeafDisc H γ`. -/
theorem subset_planarLeafDisc (H : E₃) (γ : Set E₃) : γ ⊆ planarLeafDisc H γ :=
  subset_union_left

/-- Direct membership characterization of `planarLeafInterior H γ`. -/
theorem mem_planarLeafInterior_iff {H : E₃} {γ : Set E₃} {y : E₃} :
    y ∈ planarLeafInterior H γ ↔
      y ∉ γ ∧ (∃ x ∈ γ, y ∈ orthoPlane H x) ∧
        Bornology.IsBounded (connectedComponentIn (orthoPlane H y \ γ) y) := by
  rw [planarLeafInterior_def, planarLeafDisc_def, Set.mem_sdiff, mem_union, mem_ofPred_eq]
  exact ⟨fun ⟨h, hny⟩ ↦ ⟨hny, h.resolve_left hny⟩, fun ⟨hny, h⟩ ↦ ⟨Or.inr h, hny⟩⟩

/-- If `γ ⊆ orthoPlane H x₀`, then `planarLeafDisc H γ ⊆ orthoPlane H x₀`. -/
theorem planarLeafDisc_subset_orthoPlane {H x₀ : E₃} {γ : Set E₃} (hγ : γ ⊆ orthoPlane H x₀) :
    planarLeafDisc H γ ⊆ orthoPlane H x₀ := by
  rintro y (hy | ⟨⟨x, hx, hyx⟩, -⟩)
  · exact hγ hy
  · rw [orthoPlane_eq_of_mem (hγ hx)] at hyx
    exact hyx

/-- `planarLeafInterior H γ` is disjoint from `γ`. -/
theorem disjoint_planarLeafInterior (H : E₃) (γ : Set E₃) :
    Disjoint (planarLeafInterior H γ) γ :=
  disjoint_sdiff_self_left

private lemma homeomorph_image_connectedComponentIn_plane (u : E₃) (s : Set E₃) (y : E₃) :
    (· + u) '' connectedComponentIn s y = connectedComponentIn ((· + u) '' s) (y + u) := by
  let e := Homeomorph.addRight u
  have he : (e : E₃ → E₃) = (· + u) := rfl
  by_cases hy : y ∈ s
  · apply Subset.antisymm
    · rw [← he]
      exact ((isConnected_connectedComponentIn_iff.mpr hy).image e
        e.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
        ⟨y, mem_connectedComponentIn hy, rfl⟩ (image_mono (connectedComponentIn_subset s y))
    · have hy' : e y ∈ e '' s := ⟨y, hy, rfl⟩
      have hsub := ((isConnected_connectedComponentIn_iff.mpr hy').image e.symm
        e.symm.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
        ⟨e y, mem_connectedComponentIn hy', e.symm_apply_apply y⟩
        ((image_mono (connectedComponentIn_subset (e '' s) (e y))).trans (e.symm_image_image s).le)
      rw [← he]
      calc connectedComponentIn (e '' s) (e y)
          = e '' (e.symm '' connectedComponentIn (e '' s) (e y)) := (e.image_symm_image _).symm
        _ ⊆ e '' connectedComponentIn s y := image_mono hsub
  · have hy' : y + u ∉ (· + u) '' s := fun ⟨z, hz, hzy⟩ ↦ hy (add_right_cancel hzy ▸ hz)
    rw [connectedComponentIn_eq_empty hy, connectedComponentIn_eq_empty hy', image_empty]

private lemma isBounded_translate_iff (u : E₃) (s : Set E₃) :
    Bornology.IsBounded ((· + u) '' s) ↔ Bornology.IsBounded s := by
  simp only [Metric.isBounded_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, dist_add_right]

/-- **Exact translation covariance of `planarLeafDisc`**: translating `γ` by any vector `u ∈ ℝ³`
translates `planarLeafDisc H γ` by `u`. -/
theorem planarLeafDisc_translate (H u : E₃) (γ : Set E₃) :
    planarLeafDisc H ((· + u) '' γ) = (· + u) '' planarLeafDisc H γ := by
  let e := Homeomorph.addRight u
  have hshift : ∀ z : E₃,
      orthoPlane H (z + u) \ ((· + u) '' γ) = (· + u) '' (orthoPlane H z \ γ) := fun z ↦ by
    rw [← orthoPlane_translate H z u]
    exact (Set.image_sdiff e.injective (orthoPlane H z) γ).symm
  ext w
  refine ⟨?_, ?_⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨⟨x', ⟨x, hx, rfl⟩, hwx⟩, hbdd⟩)
    · exact ⟨y, Or.inl hy, rfl⟩
    · refine ⟨w - u, Or.inr ⟨⟨x, hx, ?_⟩, ?_⟩, sub_add_cancel w u⟩
      · rw [mem_orthoPlane, inner_sub_right]
        have hw' : inner ℝ H w = inner ℝ H x + inner ℝ H u := by
          simpa [inner_add_right] using mem_orthoPlane.mp hwx
        linarith
      · rw [← isBounded_translate_iff u, homeomorph_image_connectedComponentIn_plane,
          ← hshift (w - u), sub_add_cancel]
        exact hbdd
  · rintro ⟨y, hy | ⟨⟨x, hx, hyx⟩, hbdd⟩, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · refine Or.inr ⟨⟨x + u, ⟨x, hx, rfl⟩, ?_⟩, ?_⟩
      · rw [← orthoPlane_translate]; exact ⟨y, hyx, rfl⟩
      · rw [hshift y, ← homeomorph_image_connectedComponentIn_plane, isBounded_translate_iff]
        exact hbdd

/-- **Exact translation covariance of `planarLeafInterior`**. -/
theorem planarLeafInterior_translate (H u : E₃) (γ : Set E₃) :
    planarLeafInterior H ((· + u) '' γ) = (· + u) '' planarLeafInterior H γ := by
  rw [planarLeafInterior_def, planarLeafDisc_translate]
  exact (Set.image_sdiff (add_left_injective u) (planarLeafDisc H γ) γ).symm

/-- Scaling `H` by a nonzero real `c` leaves `planarLeafDisc` unchanged. -/
theorem planarLeafDisc_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (γ : Set E₃) :
    planarLeafDisc (c • H) γ = planarLeafDisc H γ := by
  simp only [planarLeafDisc_def, orthoPlane_smul_left hc]

/-- Negating `H` leaves `planarLeafDisc` unchanged. -/
@[simp] theorem planarLeafDisc_neg_left (H : E₃) (γ : Set E₃) :
    planarLeafDisc (-H) γ = planarLeafDisc H γ := by
  simpa using planarLeafDisc_smul_left (neg_ne_zero.mpr one_ne_zero) H γ

/-- Scaling `H` by a nonzero real `c` leaves `planarLeafInterior` unchanged. -/
theorem planarLeafInterior_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (γ : Set E₃) :
    planarLeafInterior (c • H) γ = planarLeafInterior H γ := by
  simp only [planarLeafInterior_def, planarLeafDisc_smul_left hc]

/-- Negating `H` leaves `planarLeafInterior` unchanged. -/
@[simp] theorem planarLeafInterior_neg_left (H : E₃) (γ : Set E₃) :
    planarLeafInterior (-H) γ = planarLeafInterior H γ := by
  simpa using planarLeafInterior_smul_left (neg_ne_zero.mpr one_ne_zero) H γ

end PlanarLeafDisc

/-! ### Section 2: Differential Normal Leaf Type (`planeGradient` & `IsOutwardNormalAt`) -/

section NormalLeafType

/-- Differential *electron-like* leaf predicate: `γ` is nonempty and at every `x ∈ γ`, the
projected gradient `Function.planeGradient H F x` is an outward normal to `planarLeafDisc H γ`. -/
def IsElectronLikeLeaf (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) : Prop :=
  γ.Nonempty ∧ ∀ x ∈ γ, Set.IsOutwardNormalAt (planarLeafDisc H γ) x (Function.planeGradient H F x)

/-- Differential *hole-like* leaf predicate: `γ` is nonempty and at every `x ∈ γ`, the projected
gradient `Function.planeGradient H F x` is an inward normal to `planarLeafDisc H γ`. -/
def IsHoleLikeLeaf (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) : Prop :=
  γ.Nonempty ∧ ∀ x ∈ γ, Set.IsInwardNormalAt (planarLeafDisc H γ) x (Function.planeGradient H F x)

lemma isElectronLikeLeaf_def (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) :
    IsElectronLikeLeaf H F γ =
      (γ.Nonempty ∧
        ∀ x ∈ γ, Set.IsOutwardNormalAt (planarLeafDisc H γ) x (Function.planeGradient H F x)) := by
  rfl

lemma isHoleLikeLeaf_def (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) :
    IsHoleLikeLeaf H F γ =
      (γ.Nonempty ∧
        ∀ x ∈ γ, Set.IsInwardNormalAt (planarLeafDisc H γ) x (Function.planeGradient H F x)) := by
  rfl

/-- Signed differential normal leaf type of `γ` with respect to `(H, F)`: `+1` if electron-like,
`-1` if hole-like, and `0` otherwise. -/
noncomputable def normalLeafType (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) : ℤ := by
  classical exact if IsElectronLikeLeaf H F γ then 1 else if IsHoleLikeLeaf H F γ then -1 else 0

/-- No leaf `γ` can be simultaneously `IsElectronLikeLeaf` and `IsHoleLikeLeaf`. -/
theorem not_isElectronLikeLeaf_and_isHoleLikeLeaf (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) :
    ¬ (IsElectronLikeLeaf H F γ ∧ IsHoleLikeLeaf H F γ) := by
  rintro ⟨⟨⟨x, hx⟩, hout⟩, ⟨-, hin⟩⟩
  exact Set.not_isOutwardNormalAt_and_isInwardNormalAt (planarLeafDisc H γ) x
    (Function.planeGradient H F x) ⟨hout x hx, hin x hx⟩

@[simp] theorem normalLeafType_eq_one_iff {H : E₃} {F : E₃ → ℝ} {γ : Set E₃} :
    normalLeafType H F γ = 1 ↔ IsElectronLikeLeaf H F γ := by
  classical unfold normalLeafType; split_ifs with he hh <;> simp [he]

@[simp] theorem normalLeafType_eq_neg_one_iff {H : E₃} {F : E₃ → ℝ} {γ : Set E₃} :
    normalLeafType H F γ = -1 ↔ IsHoleLikeLeaf H F γ := by
  classical unfold normalLeafType; split_ifs with he hh
  · exact ⟨fun h ↦ absurd h (by decide),
      fun h ↦ (not_isElectronLikeLeaf_and_isHoleLikeLeaf H F γ ⟨he, h⟩).elim⟩
  · simp [hh]
  · simp [hh]

@[simp] theorem normalLeafType_eq_zero_iff {H : E₃} {F : E₃ → ℝ} {γ : Set E₃} :
    normalLeafType H F γ = 0 ↔ ¬ IsElectronLikeLeaf H F γ ∧ ¬ IsHoleLikeLeaf H F γ := by
  classical unfold normalLeafType; split_ifs with he hh <;> simp [*]

/-- Negating `F` swaps `IsElectronLikeLeaf` and `IsHoleLikeLeaf`. -/
theorem isElectronLikeLeaf_neg_fun_iff (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) :
    IsElectronLikeLeaf H (-F) γ ↔ IsHoleLikeLeaf H F γ := by
  have hpg : ∀ x : E₃, Function.planeGradient H (-F) x = -Function.planeGradient H F x := fun x ↦ by
    have hf : fderiv ℝ (-F) x = -fderiv ℝ F x := fderiv_neg
    have hg : gradient (-F) x = -gradient F x := by simp [gradient, hf]
    rw [Function.planeGradient_def, Function.planeGradient_def, hg, inner_neg_right, neg_smul,
      sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]
  simp only [isElectronLikeLeaf_def, isHoleLikeLeaf_def, hpg, Set.isOutwardNormalAt_neg_iff]

/-- Negating `F` swaps `IsHoleLikeLeaf` and `IsElectronLikeLeaf`. -/
theorem isHoleLikeLeaf_neg_fun_iff (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) :
    IsHoleLikeLeaf H (-F) γ ↔ IsElectronLikeLeaf H F γ := by
  rw [← isElectronLikeLeaf_neg_fun_iff, neg_neg]

/-- Negating `F` negates `normalLeafType`. -/
@[simp] theorem normalLeafType_neg_fun (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) :
    normalLeafType H (-F) γ = -normalLeafType H F γ := by
  classical
  unfold normalLeafType
  rw [isElectronLikeLeaf_neg_fun_iff, isHoleLikeLeaf_neg_fun_iff]
  by_cases he : IsElectronLikeLeaf H F γ
  · have hnh : ¬ IsHoleLikeLeaf H F γ :=
      fun hh ↦ not_isElectronLikeLeaf_and_isHoleLikeLeaf H F γ ⟨he, hh⟩
    simp [he, hnh]
  · by_cases hh : IsHoleLikeLeaf H F γ <;> simp [he, hh]

/-- **Property (D2) for `IsElectronLikeLeaf`**: translating `γ` by a period `z` of `F` preserves
`IsElectronLikeLeaf`. -/
theorem isElectronLikeLeaf_translate_of_periodic {H z : E₃} {F : E₃ → ℝ}
    (hF : Function.Periodic F z) (γ : Set E₃) :
    IsElectronLikeLeaf H F ((· + z) '' γ) ↔ IsElectronLikeLeaf H F γ := by
  simp only [isElectronLikeLeaf_def, planarLeafDisc_translate, image_nonempty, forall_mem_image,
    hF.planeGradient_add H, Set.isOutwardNormalAt_translate_iff]

/-- **Property (D2) for `IsHoleLikeLeaf`**: translating `γ` by a period `z` of `F` preserves
`IsHoleLikeLeaf`. -/
theorem isHoleLikeLeaf_translate_of_periodic {H z : E₃} {F : E₃ → ℝ}
    (hF : Function.Periodic F z) (γ : Set E₃) :
    IsHoleLikeLeaf H F ((· + z) '' γ) ↔ IsHoleLikeLeaf H F γ := by
  simp only [isHoleLikeLeaf_def, planarLeafDisc_translate, image_nonempty, forall_mem_image,
    hF.planeGradient_add H, Set.isInwardNormalAt_translate_iff]

/-- **Property (D2) for `normalLeafType`**: translating `γ` by a period `z` of `F` leaves
`normalLeafType` invariant. -/
theorem normalLeafType_translate_of_periodic {H z : E₃} {F : E₃ → ℝ}
    (hF : Function.Periodic F z) (γ : Set E₃) :
    normalLeafType H F ((· + z) '' γ) = normalLeafType H F γ := by
  classical unfold normalLeafType
  rw [isElectronLikeLeaf_translate_of_periodic hF, isHoleLikeLeaf_translate_of_periodic hF]

end NormalLeafType

/-! ### Section 3: Topological Collar Leaf Type (Sign of `F` on `planarLeafInterior`) -/

section TopologicalLeafType

/-- Topological *electron-like* leaf predicate: `γ` is nonempty, lies in the closure of
`planarLeafInterior H γ`, and admits an open neighborhood `U ⊇ γ` in `ℝ³` such that `F y < 0` for
every `y ∈ planarLeafInterior H γ ∩ U`. -/
def IsTopologicalElectronLeaf (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) : Prop :=
  γ.Nonempty ∧ γ ⊆ closure (planarLeafInterior H γ) ∧
    ∃ U : Set E₃, IsOpen U ∧ γ ⊆ U ∧ ∀ y ∈ planarLeafInterior H γ ∩ U, F y < 0

/-- Topological *hole-like* leaf predicate: `γ` is nonempty, lies in the closure of
`planarLeafInterior H γ`, and admits an open neighborhood `U ⊇ γ` in `ℝ³` such that `0 < F y` for
every `y ∈ planarLeafInterior H γ ∩ U`. -/
def IsTopologicalHoleLeaf (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) : Prop :=
  γ.Nonempty ∧ γ ⊆ closure (planarLeafInterior H γ) ∧
    ∃ U : Set E₃, IsOpen U ∧ γ ⊆ U ∧ ∀ y ∈ planarLeafInterior H γ ∩ U, 0 < F y

lemma isTopologicalElectronLeaf_def (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) :
    IsTopologicalElectronLeaf H F γ =
      (γ.Nonempty ∧ γ ⊆ closure (planarLeafInterior H γ) ∧
        ∃ U : Set E₃, IsOpen U ∧ γ ⊆ U ∧ ∀ y ∈ planarLeafInterior H γ ∩ U, F y < 0) := by rfl

lemma isTopologicalHoleLeaf_def (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) :
    IsTopologicalHoleLeaf H F γ =
      (γ.Nonempty ∧ γ ⊆ closure (planarLeafInterior H γ) ∧
        ∃ U : Set E₃, IsOpen U ∧ γ ⊆ U ∧ ∀ y ∈ planarLeafInterior H γ ∩ U, 0 < F y) := by rfl

/-- Signed topological collar leaf type of `γ` with respect to `(H, F)`: `+1` if topologically
electron-like, `-1` if topologically hole-like, and `0` otherwise. -/
noncomputable def topologicalLeafType (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) : ℤ := by
  classical
  exact if IsTopologicalElectronLeaf H F γ then 1
    else if IsTopologicalHoleLeaf H F γ then -1 else 0

/-- Mutual exclusivity of `IsTopologicalElectronLeaf` and `IsTopologicalHoleLeaf`. -/
theorem not_isTopologicalElectronLeaf_and_isTopologicalHoleLeaf (H : E₃) (F : E₃ → ℝ)
    (γ : Set E₃) :
    ¬ (IsTopologicalElectronLeaf H F γ ∧ IsTopologicalHoleLeaf H F γ) := by
  rintro ⟨⟨⟨x, hx⟩, hcl, U₁, hU₁, hx₁, hneg⟩, ⟨-, -, U₂, hU₂, hx₂, hpos⟩⟩
  have hmem : x ∈ closure (planarLeafInterior H γ) := hcl hx
  have hopen : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  obtain ⟨y, hyU, hyI⟩ := mem_closure_iff.mp hmem (U₁ ∩ U₂) hopen ⟨hx₁ hx, hx₂ hx⟩
  exact lt_asymm (hneg y ⟨hyI, hyU.1⟩) (hpos y ⟨hyI, hyU.2⟩)

@[simp] theorem topologicalLeafType_eq_one_iff {H : E₃} {F : E₃ → ℝ} {γ : Set E₃} :
    topologicalLeafType H F γ = 1 ↔ IsTopologicalElectronLeaf H F γ := by
  classical unfold topologicalLeafType; split_ifs with he hh <;> simp [he]

@[simp] theorem topologicalLeafType_eq_neg_one_iff {H : E₃} {F : E₃ → ℝ} {γ : Set E₃} :
    topologicalLeafType H F γ = -1 ↔ IsTopologicalHoleLeaf H F γ := by
  classical unfold topologicalLeafType; split_ifs with he hh
  · exact ⟨fun h ↦ absurd h (by decide),
      fun h ↦ (not_isTopologicalElectronLeaf_and_isTopologicalHoleLeaf H F γ ⟨he, h⟩).elim⟩
  · simp [hh]
  · simp [hh]

@[simp] theorem topologicalLeafType_eq_zero_iff {H : E₃} {F : E₃ → ℝ} {γ : Set E₃} :
    topologicalLeafType H F γ = 0 ↔
      ¬ IsTopologicalElectronLeaf H F γ ∧ ¬ IsTopologicalHoleLeaf H F γ := by
  classical unfold topologicalLeafType; split_ifs with he hh <;> simp [*]

/-- **Differential–topological compatibility**: if `‖H‖ = 1` and `γ ⊆ {F = 0}` contains a point
`x₀` where `F` is differentiable with `planeGradient H F x₀ ≠ 0`, then `γ` cannot be topologically
electron-like (`F < 0` inside) while differentially hole-like. -/
theorem not_isTopologicalElectronLeaf_and_isHoleLikeLeaf {H : E₃} (hH : ‖H‖ = 1) {F : E₃ → ℝ}
    {γ : Set E₃} (hzero : ∀ x ∈ γ, F x = 0) {x₀ : E₃} (hx₀ : x₀ ∈ γ)
    (hdiff : DifferentiableAt ℝ F x₀) (hgrad : Function.planeGradient H F x₀ ≠ 0) :
    ¬ (IsTopologicalElectronLeaf H F γ ∧ IsHoleLikeLeaf H F γ) := by
  rintro ⟨⟨-, -, U, hUo, hγU, hneg⟩, ⟨-, hhole⟩⟩
  have hin_disc := (Set.isInwardNormalAt_iff _ _ _).mp (hhole x₀ hx₀)
  have hin_sup := (Set.isInwardNormalAt_iff _ _ _).mp
    (Set.isInwardNormalAt_superlevel_planeGradient hH (hzero x₀ hx₀) hdiff hgrad)
  have hcont : Tendsto (fun t : ℝ ↦ x₀ + t • Function.planeGradient H F x₀) (𝓝[>] 0) (𝓝 x₀) := by
    have hc : Continuous (fun t : ℝ ↦ x₀ + t • Function.planeGradient H F x₀) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hU_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x₀ + t • Function.planeGradient H F x₀ ∈ U :=
    hcont.eventually (hUo.mem_nhds (hγU hx₀))
  obtain ⟨t, ht_disc, ht_sup, htU⟩ := (hin_disc.and (hin_sup.and hU_ev)).exists
  have hnot_γ : x₀ + t • Function.planeGradient H F x₀ ∉ γ := fun hm ↦
    (ne_of_lt (ht_sup.1 : 0 < F _)) (hzero _ hm).symm
  exact lt_asymm (hneg _ ⟨⟨ht_disc.1, hnot_γ⟩, htU⟩) ht_sup.1

/-- **Differential–topological compatibility**: under the same hypotheses, `γ` cannot be
topologically hole-like (`0 < F` inside) while differentially electron-like. -/
theorem not_isTopologicalHoleLeaf_and_isElectronLikeLeaf {H : E₃} (hH : ‖H‖ = 1) {F : E₃ → ℝ}
    {γ : Set E₃} (hzero : ∀ x ∈ γ, F x = 0) {x₀ : E₃} (hx₀ : x₀ ∈ γ)
    (hdiff : DifferentiableAt ℝ F x₀) (hgrad : Function.planeGradient H F x₀ ≠ 0) :
    ¬ (IsTopologicalHoleLeaf H F γ ∧ IsElectronLikeLeaf H F γ) := by
  rintro ⟨⟨-, -, U, hUo, hγU, hpos⟩, ⟨-, helec⟩⟩
  have hout_disc := helec x₀ hx₀
  have hout_sub := Set.isOutwardNormalAt_sublevel_planeGradient hH (hzero x₀ hx₀) hdiff hgrad
  rw [Set.isOutwardNormalAt_def] at hout_disc hout_sub
  have hcont : Tendsto (fun t : ℝ ↦ x₀ - t • Function.planeGradient H F x₀) (𝓝[>] 0) (𝓝 x₀) := by
    have hc : Continuous (fun t : ℝ ↦ x₀ - t • Function.planeGradient H F x₀) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hU_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x₀ - t • Function.planeGradient H F x₀ ∈ U :=
    hcont.eventually (hUo.mem_nhds (hγU hx₀))
  obtain ⟨t, ht_disc, ht_sub, htU⟩ := (hout_disc.and (hout_sub.and hU_ev)).exists
  have hnot_γ : x₀ - t • Function.planeGradient H F x₀ ∉ γ := fun hm ↦
    (ne_of_lt (ht_sub.1 : F _ < 0)) (hzero _ hm)
  exact lt_asymm ht_sub.1 (hpos _ ⟨⟨ht_disc.1, hnot_γ⟩, htU⟩)

/-- **Agreement of `normalLeafType` and `topologicalLeafType`** whenever both are nonzero along a
leaf containing a nondegenerate projected-gradient point `x₀ ∈ γ`. -/
theorem normalLeafType_eq_topologicalLeafType {H : E₃} (hH : ‖H‖ = 1) {F : E₃ → ℝ} {γ : Set E₃}
    (hzero : ∀ x ∈ γ, F x = 0) {x₀ : E₃} (hx₀ : x₀ ∈ γ) (hdiff : DifferentiableAt ℝ F x₀)
    (hgrad : Function.planeGradient H F x₀ ≠ 0) (hn : normalLeafType H F γ ≠ 0)
    (ht : topologicalLeafType H F γ ≠ 0) :
    normalLeafType H F γ = topologicalLeafType H F γ := by
  rw [Ne, normalLeafType_eq_zero_iff, not_and_or, not_not, not_not] at hn
  rw [Ne, topologicalLeafType_eq_zero_iff, not_and_or, not_not, not_not] at ht
  rcases hn with he | hh <;> rcases ht with hte | hth
  · rw [normalLeafType_eq_one_iff.mpr he, topologicalLeafType_eq_one_iff.mpr hte]
  · exact (not_isTopologicalHoleLeaf_and_isElectronLikeLeaf hH hzero hx₀ hdiff hgrad ⟨hth, he⟩).elim
  · exact (not_isTopologicalElectronLeaf_and_isHoleLikeLeaf hH hzero hx₀ hdiff hgrad ⟨hte, hh⟩).elim
  · rw [normalLeafType_eq_neg_one_iff.mpr hh, topologicalLeafType_eq_neg_one_iff.mpr hth]

/-- Scaling `H` by a nonzero real `c` preserves `IsTopologicalElectronLeaf`. -/
theorem isTopologicalElectronLeaf_smul_left_iff {c : ℝ} (hc : c ≠ 0) (H : E₃) (F : E₃ → ℝ)
    (γ : Set E₃) :
    IsTopologicalElectronLeaf (c • H) F γ ↔ IsTopologicalElectronLeaf H F γ := by
  simp only [isTopologicalElectronLeaf_def, planarLeafInterior_smul_left hc]

/-- Scaling `H` by a nonzero real `c` preserves `IsTopologicalHoleLeaf`. -/
theorem isTopologicalHoleLeaf_smul_left_iff {c : ℝ} (hc : c ≠ 0) (H : E₃) (F : E₃ → ℝ)
    (γ : Set E₃) :
    IsTopologicalHoleLeaf (c • H) F γ ↔ IsTopologicalHoleLeaf H F γ := by
  simp only [isTopologicalHoleLeaf_def, planarLeafInterior_smul_left hc]

/-- Scaling `H` by a nonzero real `c` preserves `topologicalLeafType`. -/
theorem topologicalLeafType_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (F : E₃ → ℝ) (γ : Set E₃) :
    topologicalLeafType (c • H) F γ = topologicalLeafType H F γ := by
  classical unfold topologicalLeafType
  rw [isTopologicalElectronLeaf_smul_left_iff hc, isTopologicalHoleLeaf_smul_left_iff hc]

private lemma closure_translate_eq (u : E₃) (s : Set E₃) :
    closure ((· + u) '' s) = (· + u) '' closure s :=
  ((Homeomorph.addRight u).image_closure s).symm

private lemma mem_translate_image_iff (u y : E₃) (s : Set E₃) :
    y + u ∈ (· + u) '' s ↔ y ∈ s :=
  ⟨fun ⟨_w, hw, hwy⟩ ↦ add_right_cancel hwy ▸ hw, fun hy ↦ ⟨y, hy, rfl⟩⟩

/-- **Property (D2) for `IsTopologicalElectronLeaf`**: translating `γ` by a period `z` of `F`
preserves `IsTopologicalElectronLeaf`. -/
theorem isTopologicalElectronLeaf_translate_of_periodic {H z : E₃} {F : E₃ → ℝ}
    (hF : Function.Periodic F z) (γ : Set E₃) :
    IsTopologicalElectronLeaf H F ((· + z) '' γ) ↔ IsTopologicalElectronLeaf H F γ := by
  let e := Homeomorph.addRight z
  refine ⟨fun ⟨hne, hcl, U', hU'o, hγU', hneg'⟩ ↦ ?_, fun ⟨hne, hcl, U, hUo, hγU, hneg⟩ ↦ ?_⟩
  · refine ⟨image_nonempty.mp hne, ?_, (· + z) ⁻¹' U', hU'o.preimage e.continuous,
      image_subset_iff.mp hγU', fun y ⟨hyI, hyU⟩ ↦ ?_⟩
    · rw [planarLeafInterior_translate, closure_translate_eq,
        Set.image_subset_image_iff (add_left_injective z)] at hcl
      exact hcl
    · rw [← hF y]
      exact hneg' (y + z) ⟨by rw [planarLeafInterior_translate]; exact ⟨y, hyI, rfl⟩, hyU⟩
  · refine ⟨image_nonempty.mpr hne, ?_, (· + z) '' U, e.isOpenMap U hUo, image_mono hγU, ?_⟩
    · rw [planarLeafInterior_translate, closure_translate_eq]
      exact image_mono hcl
    · rintro _ ⟨hyI', y, hyU, rfl⟩
      rw [planarLeafInterior_translate, mem_translate_image_iff] at hyI'
      rw [hF y]
      exact hneg y ⟨hyI', hyU⟩

/-- **Property (D2) for `IsTopologicalHoleLeaf`**: translating `γ` by a period `z` of `F` preserves
`IsTopologicalHoleLeaf`. -/
theorem isTopologicalHoleLeaf_translate_of_periodic {H z : E₃} {F : E₃ → ℝ}
    (hF : Function.Periodic F z) (γ : Set E₃) :
    IsTopologicalHoleLeaf H F ((· + z) '' γ) ↔ IsTopologicalHoleLeaf H F γ := by
  let e := Homeomorph.addRight z
  refine ⟨fun ⟨hne, hcl, U', hU'o, hγU', hpos'⟩ ↦ ?_, fun ⟨hne, hcl, U, hUo, hγU, hpos⟩ ↦ ?_⟩
  · refine ⟨image_nonempty.mp hne, ?_, (· + z) ⁻¹' U', hU'o.preimage e.continuous,
      image_subset_iff.mp hγU', fun y ⟨hyI, hyU⟩ ↦ ?_⟩
    · rw [planarLeafInterior_translate, closure_translate_eq,
        Set.image_subset_image_iff (add_left_injective z)] at hcl
      exact hcl
    · rw [← hF y]
      exact hpos' (y + z) ⟨by rw [planarLeafInterior_translate]; exact ⟨y, hyI, rfl⟩, hyU⟩
  · refine ⟨image_nonempty.mpr hne, ?_, (· + z) '' U, e.isOpenMap U hUo, image_mono hγU, ?_⟩
    · rw [planarLeafInterior_translate, closure_translate_eq]
      exact image_mono hcl
    · rintro _ ⟨hyI', y, hyU, rfl⟩
      rw [planarLeafInterior_translate, mem_translate_image_iff] at hyI'
      rw [hF y]
      exact hpos y ⟨hyI', hyU⟩

/-- **Property (D2) for `topologicalLeafType`**: translating `γ` by a period `z` of `F` leaves
`topologicalLeafType` invariant. -/
theorem topologicalLeafType_translate_of_periodic {H z : E₃} {F : E₃ → ℝ}
    (hF : Function.Periodic F z) (γ : Set E₃) :
    topologicalLeafType H F ((· + z) '' γ) = topologicalLeafType H F γ := by
  classical unfold topologicalLeafType
  rw [isTopologicalElectronLeaf_translate_of_periodic hF,
    isTopologicalHoleLeaf_translate_of_periodic hF]

end TopologicalLeafType

/-! ### Section 4: Concrete Standard Lean axioms Horizontal Unit Circle Witnesses -/

section HorizontalUnitCircleWitness

/-- Horizontal unit circle `{x ∈ ℝ³ | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1}`. -/
def horizontalUnitCircle : Set E₃ :=
  {x : E₃ | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1}

/-- Explicit computation of `planarLeafDisc` and `planarLeafInterior` for `horizontalUnitCircle`
with vertical normal `e₂ = intVec ![0, 0, 1]`. -/
theorem planarLeafDisc_horizontalUnitCircle :
    planarLeafDisc (intVec ![0, 0, 1]) horizontalUnitCircle =
      {y : E₃ | y 2 = 0 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∧
    planarLeafInterior (intVec ![0, 0, 1]) horizontalUnitCircle =
      {y : E₃ | y 2 = 0 ∧ y 0 ^ 2 + y 1 ^ 2 < 1} := by
  set H : E₃ := intVec ![0, 0, 1]
  set γ := horizontalUnitCircle
  have hp0 : WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ) ∈ γ := by simp [γ, horizontalUnitCircle]
  have hplane : ∀ x y : E₃, y ∈ orthoPlane H x ↔ y 2 = x 2 := fun x y ↦ by
    simp [H, mem_orthoPlane, inner_intVec_left, Fin.sum_univ_three]
  have hplane0 : ∀ y : E₃, y 2 = 0 → orthoPlane H y = {w : E₃ | w 2 = 0} := fun y hy ↦ by
    ext w; rw [hplane, hy]; rfl
  have hdisc : planarLeafDisc H γ = {y : E₃ | y 2 = 0 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ 1} := by
    apply Subset.antisymm
    · rintro y (⟨hy2, hysq⟩ | ⟨⟨x, hx, hyx⟩, hbdd⟩)
      · exact ⟨hy2, hysq.le⟩
      · have hy2 : y 2 = 0 := (hplane x y).mp hyx |>.trans hx.1
        refine ⟨hy2, ?_⟩
        by_contra! hgt
        have hray : ∀ s : ℝ, 0 ≤ s → (1 + s) • y ∈ connectedComponentIn (orthoPlane H y \ γ) y := by
          intro s hs
          let g : ℝ → E₃ := fun t ↦ (1 + t * s) • y
          have hg_cont : Continuous g := by fun_prop
          have hg_pre : IsPreconnected (g '' Icc (0 : ℝ) 1) :=
            isPreconnected_Icc.image g hg_cont.continuousOn
          have hg_sub : g '' Icc (0 : ℝ) 1 ⊆ orthoPlane H y \ γ := by
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨?_, fun hmem ↦ ?_⟩
            · rw [hplane0 y hy2, mem_ofPred_eq]; simp [g, hy2]
            · have h1ts : 1 ≤ 1 + t * s := le_add_of_nonneg_right (mul_nonneg ht.1 hs)
              have h1sq : 1 ≤ (1 + t * s) ^ 2 := by nlinarith
              have hsq : (1 + t * s) ^ 2 * (y 0 ^ 2 + y 1 ^ 2) = 1 := by
                have := hmem.2
                simp only [g, PiLp.smul_apply, smul_eq_mul] at this
                linarith
              nlinarith
          exact hg_pre.subset_connectedComponentIn
            ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩ hg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [g]⟩
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hy0 ↦ by simp [hy0] at hgt; norm_num at hgt
        obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
        set s₀ : ℝ := max 0 R / ‖y‖
        have hs₀ : 0 ≤ s₀ := div_nonneg (le_max_left 0 R) hy_pos.le
        have hmem_ball := Metric.mem_closedBall.mp (hR (hray s₀ hs₀))
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)] at hmem_ball
        have hmul : (1 + s₀) * ‖y‖ = ‖y‖ + max 0 R := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ hy_pos.ne']
        linarith [le_max_right 0 R]
    · rintro y ⟨hy2, hyle⟩
      rcases eq_or_lt_of_le hyle with hyeq | hylt
      · exact Or.inl ⟨hy2, hyeq⟩
      · refine Or.inr ⟨⟨WithLp.toLp 2 ![1, 0, 0], hp0, (hplane _ _).mpr hy2⟩, ?_⟩
        have hU₁ : IsOpen {w : E₃ | w 0 ^ 2 + w 1 ^ 2 < 1} :=
          isOpen_lt (by fun_prop) continuous_const
        have hU₂ : IsOpen {w : E₃ | 1 < w 0 ^ 2 + w 1 ^ 2} :=
          isOpen_lt continuous_const (by fun_prop)
        have hunion : connectedComponentIn (orthoPlane H y \ γ) y ⊆
            {w : E₃ | w 0 ^ 2 + w 1 ^ 2 < 1} ∪ {w : E₃ | 1 < w 0 ^ 2 + w 1 ^ 2} := fun w hw ↦ by
          have hw_sub := connectedComponentIn_subset _ _ hw
          have hw2 : w 2 = 0 := (by rwa [hplane0 y hy2] at hw_sub : w ∈ {w : E₃ | w 2 = 0} \ γ).1
          exact lt_or_gt_of_ne fun heq ↦ hw_sub.2 ⟨hw2, heq⟩
        have hdisj : Disjoint {w : E₃ | w 0 ^ 2 + w 1 ^ 2 < 1} {w : E₃ | 1 < w 0 ^ 2 + w 1 ^ 2} :=
          disjoint_left.mpr fun w (h1 : w 0 ^ 2 + w 1 ^ 2 < 1) (h2 : 1 < w 0 ^ 2 + w 1 ^ 2) ↦
            not_lt.mpr h1.le h2
        have hy_in : y ∈ connectedComponentIn (orthoPlane H y \ γ) y :=
          mem_connectedComponentIn ⟨self_mem_orthoPlane H y, fun hyγ ↦ (ne_of_lt hylt) hyγ.2⟩
        have hsub_ball : connectedComponentIn (orthoPlane H y \ γ) y ⊆ Metric.closedBall 0 1 := by
          intro w hw
          have hw_lt : w 0 ^ 2 + w 1 ^ 2 < 1 :=
            isPreconnected_connectedComponentIn.subset_left_of_subset_union hU₁ hU₂ hdisj hunion
              ⟨y, hy_in, hylt⟩ hw
          have hw2 : w 2 = 0 := by
            have hw_sub := connectedComponentIn_subset _ _ hw
            exact (by rwa [hplane0 y hy2] at hw_sub : w ∈ {w : E₃ | w 2 = 0} \ γ).1
          rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
            EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hw2]
          linarith
        exact Metric.isBounded_closedBall.subset hsub_ball
  refine ⟨hdisc, ?_⟩
  rw [planarLeafInterior_def, hdisc]
  ext y; simp only [Set.mem_sdiff, mem_ofPred_eq, γ, horizontalUnitCircle]
  exact ⟨fun ⟨⟨hy2, hle⟩, hnot⟩ ↦ ⟨hy2, lt_of_le_of_ne hle fun heq ↦ hnot ⟨hy2, heq⟩⟩,
    fun ⟨hy2, hlt⟩ ↦ ⟨⟨hy2, hlt.le⟩, fun ⟨_, heq⟩ ↦ (ne_of_lt hlt) heq⟩⟩

/-- Concrete witness (under standard Lean axioms): on `horizontalUnitCircle`, the quadratic cylinder
  potential
`F x = x 0 ^ 2 + x 1 ^ 2 - 1` has `normalLeafType = 1` and its negation `-F` has
`normalLeafType = -1`. -/
theorem normalLeafType_horizontalUnitCircle :
    normalLeafType (intVec ![0, 0, 1]) (fun x : E₃ ↦ x 0 ^ 2 + x 1 ^ 2 - 1)
      horizontalUnitCircle = 1 ∧
    normalLeafType (intVec ![0, 0, 1]) (-(fun x : E₃ ↦ x 0 ^ 2 + x 1 ^ 2 - 1))
      horizontalUnitCircle = -1 := by
  set H : E₃ := intVec ![0, 0, 1]
  set F : E₃ → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2 - 1
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  have hF_eq : F = fun x : E₃ ↦ p₀ x * p₀ x + p₁ x * p₁ x - 1 := by
    ext x; simp [F, p₀, p₁, sq]
  have hH_norm : ‖H‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [H, Fin.sum_univ_three]
  have hF_fderiv : ∀ x : E₃,
      HasFDerivAt F ((p₀ x • p₀ + p₀ x • p₀) + (p₁ x • p₁ + p₁ x • p₁)) x := fun x ↦ by
    rw [hF_eq]
    exact ((p₀.hasFDerivAt.mul p₀.hasFDerivAt).add
      (p₁.hasFDerivAt.mul p₁.hasFDerivAt)).sub_const 1
  have hF_diff : Differentiable ℝ F := fun x ↦ (hF_fderiv x).differentiableAt
  have helec : IsElectronLikeLeaf H F horizontalUnitCircle := by
    refine ⟨⟨WithLp.toLp 2 ![1, 0, 0], by simp [horizontalUnitCircle]⟩, fun x ⟨hx2, hxsq⟩ ↦ ?_⟩
    have hgrad_ne : Function.planeGradient H F x ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := (Function.planeGradient_eq_zero_iff hH_norm).mp h0
      have hderiv_at : ∀ u : E₃, inner ℝ (gradient F x) u = 2 * x 0 * u 0 + 2 * x 1 * u 1 := by
        intro u
        have hlin := (hF_diff x).hasGradientAt.hasFDerivAt.unique (hF_fderiv x)
        have happ := congr_arg (fun L : E₃ →L[ℝ] ℝ ↦ L u) hlin
        have hrhs : ((p₀ x • p₀ + p₀ x • p₀) + (p₁ x • p₁ + p₁ x • p₁)) u =
            2 * x 0 * u 0 + 2 * x 1 * u 1 := by simp [p₀, p₁]; ring
        rwa [InnerProductSpace.toDual_apply_apply, hrhs] at happ
      have hx0 : x 0 = 0 := by
        have := hderiv_at (WithLp.toLp 2 ![1, 0, 0])
        rw [hc, inner_smul_left] at this
        simp [H, inner_intVec_left, Fin.sum_univ_three] at this
        linarith
      have hx1 : x 1 = 0 := by
        have := hderiv_at (WithLp.toLp 2 ![0, 1, 0])
        rw [hc, inner_smul_left] at this
        simp [H, inner_intVec_left, Fin.sum_univ_three] at this
        linarith
      linarith [hxsq, sq_eq_zero_iff.mpr hx0, sq_eq_zero_iff.mpr hx1]
    have hsub := Set.isOutwardNormalAt_sublevel_planeGradient hH_norm
      (show F x = 0 by simp [F, hxsq]) (hF_diff x) hgrad_ne
    have hsup := (Set.isInwardNormalAt_iff _ _ _).mp
      (Set.isInwardNormalAt_superlevel_planeGradient hH_norm
        (show F x = 0 by simp [F, hxsq]) (hF_diff x) hgrad_ne)
    have hpg2 : Function.planeGradient H F x 2 = 0 := by
      have hi := Function.inner_planeGradient_eq_zero hH_norm F x
      simpa [H, inner_intVec_left, Fin.sum_univ_three] using hi
    rw [planarLeafDisc_horizontalUnitCircle.1, Set.isOutwardNormalAt_def]
    rw [Set.isOutwardNormalAt_def] at hsub
    filter_upwards [hsub, hsup] with t ⟨ht_in, _⟩ ⟨ht_pos, _⟩
    refine ⟨⟨by simp [hx2, hpg2], ?_⟩, fun ⟨_, hle⟩ ↦ ?_⟩
    · change F (x - t • Function.planeGradient H F x) < 0 at ht_in
      dsimp only [F] at ht_in; linarith
    · change 0 < F (x + t • Function.planeGradient H F x) at ht_pos
      dsimp only [F] at ht_pos; linarith [hle]
  have h1 : normalLeafType H F horizontalUnitCircle = 1 := normalLeafType_eq_one_iff.mpr helec
  exact ⟨h1, by rw [normalLeafType_neg_fun, h1]⟩

/-- Concrete witness (under standard Lean axioms): on `horizontalUnitCircle`, `F x = x 0 ^ 2 + x 1 ^
  2 - 1` has
`topologicalLeafType = 1` and its negation `-F` has `topologicalLeafType = -1`. -/
theorem topologicalLeafType_horizontalUnitCircle :
    topologicalLeafType (intVec ![0, 0, 1]) (fun x : E₃ ↦ x 0 ^ 2 + x 1 ^ 2 - 1)
      horizontalUnitCircle = 1 ∧
    topologicalLeafType (intVec ![0, 0, 1]) (-(fun x : E₃ ↦ x 0 ^ 2 + x 1 ^ 2 - 1))
      horizontalUnitCircle = -1 := by
  set H : E₃ := intVec ![0, 0, 1]
  set F : E₃ → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2 - 1
  have hcl : horizontalUnitCircle ⊆ closure (planarLeafInterior H horizontalUnitCircle) := by
    intro x ⟨hx2, hxsq⟩
    rw [planarLeafDisc_horizontalUnitCircle.2, mem_closure_iff_nhds]
    intro U hU
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x) := by fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 - t) • x ∈ U := by
      have hc0 : Tendsto (fun t : ℝ ↦ (1 - t) • x) (𝓝 0) (𝓝 x) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact hc0.eventually hU
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set t₀ : ℝ := min (1 / 2) (δ / 2)
    have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (half_pos hδ)
    have ht₀_lt1 : t₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht₀_δ : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    refine ⟨(1 - t₀) • x, hball ht₀_δ, by simp [hx2], ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hsq : ((1 - t₀) * x 0) ^ 2 + ((1 - t₀) * x 1) ^ 2 = (1 - t₀) ^ 2 := by
      calc ((1 - t₀) * x 0) ^ 2 + ((1 - t₀) * x 1) ^ 2
          = (1 - t₀) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = (1 - t₀) ^ 2 := by rw [hxsq, mul_one]
    rw [hsq]
    nlinarith
  have hne : horizontalUnitCircle.Nonempty :=
    ⟨WithLp.toLp 2 ![1, 0, 0], by simp [horizontalUnitCircle]⟩
  have helec : IsTopologicalElectronLeaf H F horizontalUnitCircle := by
    refine ⟨hne, hcl, univ, isOpen_univ, subset_univ _, fun y ⟨hyI, _⟩ ↦ ?_⟩
    rw [planarLeafDisc_horizontalUnitCircle.2] at hyI
    dsimp only [F]; linarith [hyI.2]
  have hhole : IsTopologicalHoleLeaf H (-F) horizontalUnitCircle := by
    refine ⟨hne, hcl, univ, isOpen_univ, subset_univ _, fun y ⟨hyI, _⟩ ↦ ?_⟩
    rw [planarLeafDisc_horizontalUnitCircle.2] at hyI
    simp only [Pi.neg_apply, F]; linarith [hyI.2]
  exact ⟨topologicalLeafType_eq_one_iff.mpr helec, topologicalLeafType_eq_neg_one_iff.mpr hhole⟩

end HorizontalUnitCircleWitness

end PaperLib.Dynamics
