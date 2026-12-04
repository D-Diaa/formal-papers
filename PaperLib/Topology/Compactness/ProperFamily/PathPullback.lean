module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Path

import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Proper-Map Pullbacks, Path Pullbacks, and Open-Dense Baire Transfer

This module develops foundational topological infrastructure for proper maps $\pi : M \to P$
parametrized by a base space $P$, focusing on subset-indexed and path pullbacks and on open-dense
transfer of comeagre (`residual`) subsets:

1. **Proper-map fibers and subset-indexed pullbacks**: compactness of fibers
   (`PaperLib.IsProperMap.isCompact_fiber`) and compact-range preimages
   (`PaperLib.IsProperMap.isCompact_preimage_range`), the subset-indexed pullback
   `PaperLib.TopologicalSpace.setPullback π K φ = {z : T × M | z.1 ∈ K ∧ φ z.1 = π z.2}` and total
   pullback `PaperLib.TopologicalSpace.mapPullback π φ = {z : K × M | φ z.1 = π z.2}`,
   monotonicity, nonempty intersection preservation
   (`PaperLib.TopologicalSpace.iInter_setPullback`),
   closedness (`PaperLib.TopologicalSpace.isClosed_setPullback`,
   `PaperLib.TopologicalSpace.isClosed_mapPullback`), compactness without Hausdorff hypotheses on
   the parameter space (`PaperLib.TopologicalSpace.isCompact_setPullback`,
   `PaperLib.TopologicalSpace.isCompact_mapPullback`), singleton-base identification
   (`PaperLib.TopologicalSpace.setPullbackSingletonHomeomorph`), and functorial subset and fiber
   inclusions.
2. **Path pullbacks**: for any continuous path $\gamma : [0, 1] \to P$ from $p$ to $q$, the path
   pullback `PaperLib.TopologicalSpace.pathPullback π γ` over the unit interval `I`, its closedness
   and compactness (`PaperLib.TopologicalSpace.isClosed_pathPullback`,
   `PaperLib.TopologicalSpace.isCompact_pathPullback`), slice and endpoint closed embeddings
   (`PaperLib.TopologicalSpace.pathPullbackSlice`, `PaperLib.TopologicalSpace.pathPullbackInclZero`,
   `PaperLib.TopologicalSpace.pathPullbackInclOne`) with disjoint endpoint images, and the canonical
   product trivialization and fiber retraction for constant paths
   (`PaperLib.TopologicalSpace.pathPullbackReflHomeomorph`,
   `PaperLib.TopologicalSpace.pathPullbackReflProj`).
3. **Open-dense Baire transfer**: exact equivalences transferring `IsMeagre` and `residual` between
   an ambient space $P$ and any open dense subspace $U \subseteq P$
   (`PaperLib.TopologicalSpace.isMeagre_subtype_iff_of_isOpen_dense`,
   `PaperLib.TopologicalSpace.mem_residual_subtype_iff_of_isOpen_dense`,
   `PaperLib.TopologicalSpace.mem_residual_of_mem_residual_subtype`,
   `PaperLib.TopologicalSpace.dense_of_mem_residual_subtype`).
4. **Nontrivial witnesses**: compact and non-compact path-pullback witnesses on `ℝ × I → ℝ` and
   `ℝ × ℝ → ℝ`, together with an open-dense comeagre transfer witness on `ℝ \ {0} ⊆ ℝ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.IsProperMap.isCompact_fiber`, `PaperLib.IsProperMap.isCompact_preimage_range`
- `PaperLib.TopologicalSpace.setPullback`, `PaperLib.TopologicalSpace.mapPullback`,
  `PaperLib.TopologicalSpace.iInter_setPullback`, `PaperLib.TopologicalSpace.isClosed_setPullback`,
  `PaperLib.TopologicalSpace.isClosed_mapPullback`,
  `PaperLib.TopologicalSpace.isCompact_setPullback`,
  `PaperLib.TopologicalSpace.isCompact_mapPullback`,
  `PaperLib.TopologicalSpace.setPullbackSingletonHomeomorph`,
  `PaperLib.TopologicalSpace.setPullbackIncl`, `PaperLib.TopologicalSpace.setPullbackFiberIncl`
- `PaperLib.TopologicalSpace.pathPullback`, `PaperLib.TopologicalSpace.isClosed_pathPullback`,
  `PaperLib.TopologicalSpace.isCompact_pathPullback`,
  `PaperLib.TopologicalSpace.pathPullbackSlice`, `PaperLib.TopologicalSpace.pathPullbackInclZero`,
  `PaperLib.TopologicalSpace.pathPullbackInclOne`,
  `PaperLib.TopologicalSpace.disjoint_range_pathPullbackInclZero_pathPullbackInclOne`,
  `PaperLib.TopologicalSpace.pathPullbackReflHomeomorph`,
  `PaperLib.TopologicalSpace.pathPullbackReflProj`
- `PaperLib.TopologicalSpace.isMeagre_subtype_iff_of_isOpen_dense`,
  `PaperLib.TopologicalSpace.mem_residual_subtype_iff_of_isOpen_dense`,
  `PaperLib.TopologicalSpace.mem_residual_of_mem_residual_subtype`,
  `PaperLib.TopologicalSpace.dense_of_mem_residual_subtype`
-/

public section

open Filter Function Set Topology unitInterval

namespace PaperLib

/-! ### Proper map fibers and compact-range preimages -/

section ProperFibers

variable {M P K : Type*} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace K]

/-- Every fiber `π ⁻¹' {p}` of a proper map `π : M → P` is compact. -/
theorem IsProperMap.isCompact_fiber {π : M → P} (hπ : IsProperMap π) (p : P) :
    IsCompact (π ⁻¹' {p}) :=
  hπ.isCompact_preimage isCompact_singleton

/-- The preimage of the range of a continuous map from a compact space under a proper map
`π : M → P` is compact. -/
theorem IsProperMap.isCompact_preimage_range {π : M → P} [CompactSpace K] {φ : K → P}
    (hπ : IsProperMap π) (hφ : Continuous φ) : IsCompact (π ⁻¹' range φ) :=
  hπ.isCompact_preimage (isCompact_range hφ)

end ProperFibers

namespace TopologicalSpace

/-! ### Subset-indexed and total pullbacks -/

section PullbackDefs

variable {T M P K : Type*}

/-- The subset-indexed pullback of `π : M → P` along `φ : T → P` restricted to `K : Set T`,
consisting of pairs `(t, m) ∈ T × M` with `t ∈ K` and `φ t = π m`. -/
@[expose]
def setPullback (π : M → P) (K : Set T) (φ : T → P) : Set (T × M) :=
  {z | z.1 ∈ K ∧ φ z.1 = π z.2}

/-- The total pullback of `π : M → P` along `φ : K → P`, consisting of pairs `(t, m) ∈ K × M`
with `φ t = π m`. -/
@[expose]
def mapPullback (π : M → P) (φ : K → P) : Set (K × M) :=
  {z | φ z.1 = π z.2}

theorem setPullback_def (π : M → P) (K : Set T) (φ : T → P) :
    setPullback π K φ = {z | z.1 ∈ K ∧ φ z.1 = π z.2} :=
  rfl

@[simp, grind =]
theorem mem_setPullback_iff {π : M → P} {K : Set T} {φ : T → P} {z : T × M} :
    z ∈ setPullback π K φ ↔ z.1 ∈ K ∧ φ z.1 = π z.2 :=
  Iff.rfl

theorem mapPullback_def (π : M → P) (φ : K → P) :
    mapPullback π φ = {z | φ z.1 = π z.2} :=
  rfl

@[simp, grind =]
theorem mem_mapPullback_iff {π : M → P} {φ : K → P} {z : K × M} :
    z ∈ mapPullback π φ ↔ φ z.1 = π z.2 :=
  Iff.rfl

@[simp]
theorem setPullback_univ (π : M → P) (φ : K → P) :
    setPullback π univ φ = mapPullback π φ := by
  ext z
  simp

@[simp]
theorem setPullback_empty (π : M → P) (φ : T → P) :
    setPullback π ∅ φ = ∅ := by
  ext z
  simp

theorem setPullback_mono {π : M → P} {K₁ K₂ : Set T} {φ : T → P} (h : K₁ ⊆ K₂) :
    setPullback π K₁ φ ⊆ setPullback π K₂ φ :=
  fun _ hz ↦ ⟨h hz.1, hz.2⟩

theorem setPullback_union (π : M → P) (K₁ K₂ : Set T) (φ : T → P) :
    setPullback π (K₁ ∪ K₂) φ = setPullback π K₁ φ ∪ setPullback π K₂ φ := by
  ext z
  simp only [mem_setPullback_iff, mem_union]
  tauto

theorem setPullback_inter (π : M → P) (K₁ K₂ : Set T) (φ : T → P) :
    setPullback π (K₁ ∩ K₂) φ = setPullback π K₁ φ ∩ setPullback π K₂ φ := by
  ext z
  simp only [mem_setPullback_iff, mem_inter_iff]
  tauto

theorem setPullback_congr {π : M → P} {K : Set T} {φ₁ φ₂ : T → P} (h : EqOn φ₁ φ₂ K) :
    setPullback π K φ₁ = setPullback π K φ₂ := by
  ext z
  simp only [mem_setPullback_iff]
  exact ⟨fun hz ↦ ⟨hz.1, (h hz.1).symm.trans hz.2⟩, fun hz ↦ ⟨hz.1, (h hz.1).trans hz.2⟩⟩

/-- Nonempty indexed intersections commute with subset-indexed pullbacks. -/
theorem iInter_setPullback {ι : Type*} [Nonempty ι] {π : M → P} {K : ι → Set T} {K₀ : Set T}
    {φ : T → P} (hK : (⋂ i, K i) = K₀) :
    (⋂ i, setPullback π (K i) φ) = setPullback π K₀ φ := by
  ext z
  simp only [mem_iInter, mem_setPullback_iff]
  constructor
  · intro hz
    have hmem : z.1 ∈ ⋂ i, K i := mem_iInter.mpr fun i ↦ (hz i).1
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨hK ▸ hmem, (hz i₀).2⟩
  · intro ⟨hzK₀, heq⟩ i
    have hmem : z.1 ∈ ⋂ j, K j := hK.symm ▸ hzK₀
    exact ⟨mem_iInter.mp hmem i, heq⟩

@[simp]
theorem setPullback_snd_image (π : M → P) (K : Set T) (φ : T → P) :
    Prod.snd '' setPullback π K φ = π ⁻¹' (φ '' K) := by
  ext m
  simp only [mem_image, mem_setPullback_iff, mem_preimage, Prod.exists]
  constructor
  · rintro ⟨t, m', ⟨ht, hEq⟩, rfl⟩
    exact ⟨t, ht, hEq⟩
  · rintro ⟨t, ht, hEq⟩
    exact ⟨t, m, ⟨ht, hEq⟩, rfl⟩

@[simp]
theorem mapPullback_snd_image (π : M → P) (φ : K → P) :
    Prod.snd '' mapPullback π φ = π ⁻¹' range φ := by
  simpa [image_univ] using setPullback_snd_image π univ φ

/-- Inclusion between subset-indexed pullbacks induced by an inclusion `K₁ ⊆ K₂`. -/
@[expose]
def setPullbackIncl {π : M → P} {K₁ K₂ : Set T} {φ : T → P} (h : K₁ ⊆ K₂)
    (z : setPullback π K₁ φ) : setPullback π K₂ φ :=
  ⟨z.1, setPullback_mono h z.2⟩

theorem setPullbackIncl_def {π : M → P} {K₁ K₂ : Set T} {φ : T → P} (h : K₁ ⊆ K₂)
    (z : setPullback π K₁ φ) : setPullbackIncl h z = ⟨z.1, setPullback_mono h z.2⟩ :=
  rfl

@[simp, grind =]
theorem coe_setPullbackIncl {π : M → P} {K₁ K₂ : Set T} {φ : T → P} (h : K₁ ⊆ K₂)
    (z : setPullback π K₁ φ) : (setPullbackIncl h z : T × M) = z.1 :=
  rfl

theorem injective_setPullbackIncl {π : M → P} {K₁ K₂ : Set T} {φ : T → P} (h : K₁ ⊆ K₂) :
    Injective (setPullbackIncl (π := π) (φ := φ) h) :=
  fun _ _ hEq ↦ Subtype.ext (congrArg (Subtype.val : setPullback π K₂ φ → T × M) hEq)

/-- Canonical inclusion of the fiber `π ⁻¹' {φ t₀}` into `setPullback π K φ` for `t₀ ∈ K`. -/
@[expose]
def setPullbackFiberIncl (π : M → P) {K : Set T} (φ : T → P) {t₀ : T} (ht₀ : t₀ ∈ K)
    (y : π ⁻¹' {φ t₀}) : setPullback π K φ :=
  ⟨(t₀, y.1), ⟨ht₀, y.2.symm⟩⟩

theorem setPullbackFiberIncl_def (π : M → P) {K : Set T} (φ : T → P) {t₀ : T} (ht₀ : t₀ ∈ K)
    (y : π ⁻¹' {φ t₀}) : setPullbackFiberIncl π φ ht₀ y = ⟨(t₀, y.1), ⟨ht₀, y.2.symm⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_setPullbackFiberIncl_fst (π : M → P) {K : Set T} (φ : T → P) {t₀ : T}
    (ht₀ : t₀ ∈ K) (y : π ⁻¹' {φ t₀}) : (setPullbackFiberIncl π φ ht₀ y).1.1 = t₀ :=
  rfl

@[simp, grind =]
theorem coe_setPullbackFiberIncl_snd (π : M → P) {K : Set T} (φ : T → P) {t₀ : T}
    (ht₀ : t₀ ∈ K) (y : π ⁻¹' {φ t₀}) : (setPullbackFiberIncl π φ ht₀ y).1.2 = y.1 :=
  rfl

theorem injective_setPullbackFiberIncl (π : M → P) {K : Set T} (φ : T → P) {t₀ : T}
    (ht₀ : t₀ ∈ K) : Injective (setPullbackFiberIncl π φ ht₀) :=
  fun _ _ hEq ↦ Subtype.ext (congrArg (fun z : setPullback π K φ ↦ z.1.2) hEq)

end PullbackDefs

section PullbackSubspaceMaps

variable {T M P : Type*} [TopologicalSpace T] [TopologicalSpace M]

/-- Continuity of the subset-pullback inclusion induced by `K₁ ⊆ K₂`. -/
theorem continuous_setPullbackIncl {π : M → P} {K₁ K₂ : Set T} {φ : T → P} (h : K₁ ⊆ K₂) :
    Continuous (setPullbackIncl (π := π) (φ := φ) h) :=
  continuous_subtype_val.subtype_mk _

/-- The subset-pullback inclusion induced by `K₁ ⊆ K₂` is a topological embedding. -/
theorem isInducing_setPullbackIncl {π : M → P} {K₁ K₂ : Set T} {φ : T → P} (h : K₁ ⊆ K₂) :
    IsInducing (setPullbackIncl (π := π) (φ := φ) h) := by
  refine IsInducing.of_comp (continuous_setPullbackIncl h) continuous_subtype_val ?_
  simpa [Function.comp_def] using IsInducing.subtypeVal

/-- Continuity of the fiber inclusion `π ⁻¹' {φ t₀} → setPullback π K φ`. -/
theorem continuous_setPullbackFiberIncl (π : M → P) {K : Set T} (φ : T → P) {t₀ : T}
    (ht₀ : t₀ ∈ K) : Continuous (setPullbackFiberIncl π φ ht₀) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The fiber inclusion `π ⁻¹' {φ t₀} → setPullback π K φ` is a closed embedding whenever
`{t₀}` is closed in `T` (in particular, in any `T1Space T`). -/
theorem isClosedEmbedding_setPullbackFiberIncl (π : M → P) {K : Set T} (φ : T → P) {t₀ : T}
    (ht₀ : t₀ ∈ K) (ht₀_closed : IsClosed ({t₀} : Set T)) :
    IsClosedEmbedding (setPullbackFiberIncl π φ ht₀) := by
  refine ⟨⟨?_, injective_setPullbackFiberIncl π φ ht₀⟩, ?_⟩
  · refine IsInducing.of_comp (continuous_setPullbackFiberIncl π φ ht₀)
      (continuous_snd.comp continuous_subtype_val) ?_
    simpa [Function.comp_def] using IsInducing.subtypeVal
  · have hrange : range (setPullbackFiberIncl π φ ht₀) =
        (fun z : setPullback π K φ ↦ z.1.1) ⁻¹' {t₀} := by
      ext ⟨⟨t, m⟩, htm⟩
      simp only [mem_range, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨y, hy⟩
        exact (congrArg (fun z : setPullback π K φ ↦ z.1.1) hy).symm
      · rintro rfl
        exact ⟨⟨m, htm.2.symm⟩, rfl⟩
    rw [hrange]
    exact ht₀_closed.preimage (continuous_fst.comp continuous_subtype_val)

/-- Canonical homeomorphism identifying the singleton-base pullback `setPullback π {t₀} φ` with the
fiber `π ⁻¹' {φ t₀}`. -/
@[expose]
def setPullbackSingletonHomeomorph (π : M → P) (φ : T → P) (t₀ : T) :
    setPullback π {t₀} φ ≃ₜ π ⁻¹' {φ t₀} where
  toFun z := ⟨z.1.2, z.2.2.symm.trans (congrArg φ z.2.1)⟩
  invFun y := ⟨(t₀, y.1), ⟨rfl, y.2.symm⟩⟩
  left_inv z := Subtype.ext (Prod.ext z.2.1.symm rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_setPullbackSingletonHomeomorph_apply (π : M → P) (φ : T → P) (t₀ : T)
    (z : setPullback π {t₀} φ) : (setPullbackSingletonHomeomorph π φ t₀ z : M) = z.1.2 :=
  rfl

@[simp, grind =]
theorem coe_setPullbackSingletonHomeomorph_symm_apply (π : M → P) (φ : T → P) (t₀ : T)
    (y : π ⁻¹' {φ t₀}) : ((setPullbackSingletonHomeomorph π φ t₀).symm y : T × M) = (t₀, y.1) :=
  rfl

end PullbackSubspaceMaps

section PullbackClosedCompact

variable {T M P K : Type*} [TopologicalSpace T] [TopologicalSpace M] [TopologicalSpace P]
  [TopologicalSpace K]

/-- When `K` is closed, `φ` is continuous on `K`, `π` is continuous, and `P` is Hausdorff, the
subset-indexed pullback `setPullback π K φ` is closed in `T × M`. -/
theorem isClosed_setPullback [T2Space P] {π : M → P} {K : Set T} {φ : T → P}
    (hK : IsClosed K) (hφ : ContinuousOn φ K) (hπ : Continuous π) :
    IsClosed (setPullback π K φ) := by
  have hprod : IsClosed (K ×ˢ (univ : Set M)) := hK.prod isClosed_univ
  have heq : setPullback π K φ =
      Subtype.val '' {z : ↥(K ×ˢ (univ : Set M)) | φ z.1.1 = π z.1.2} := by
    ext ⟨t, m⟩
    simp only [mem_setPullback_iff, mem_image, mem_ofPred_eq, Subtype.exists, mem_prod, mem_univ,
      and_true]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨(t, m), ht, h, rfl⟩
    · rintro ⟨⟨t', m'⟩, ht, h, hEq⟩
      cases hEq
      exact ⟨ht, h⟩
  rw [heq]
  have hcont1 : Continuous (fun z : ↥(K ×ˢ (univ : Set M)) ↦ φ z.1.1) :=
    hφ.comp_continuous (continuous_fst.comp continuous_subtype_val) fun z ↦ z.2.1
  have hcont2 : Continuous (fun z : ↥(K ×ˢ (univ : Set M)) ↦ π z.1.2) :=
    hπ.comp (continuous_snd.comp continuous_subtype_val)
  exact hprod.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq hcont1 hcont2)

/-- When `φ` and `π` are continuous and `P` is Hausdorff, the total pullback `mapPullback π φ` is
closed in `K × M`. -/
theorem isClosed_mapPullback [T2Space P] {π : M → P} {φ : K → P}
    (hφ : Continuous φ) (hπ : Continuous π) : IsClosed (mapPullback π φ) :=
  isClosed_eq (hφ.comp continuous_fst) (hπ.comp continuous_snd)

/-- When `K` is compact, `φ` is continuous on `K`, `π` is proper, and `P` is Hausdorff, the
subset-indexed pullback `setPullback π K φ` is compact in `T × M`. No separation hypothesis on `T`
is required. -/
theorem isCompact_setPullback [T2Space P] {π : M → P} {K : Set T} {φ : T → P}
    (hK : IsCompact K) (hφ : ContinuousOn φ K) (hπ : IsProperMap π) :
    IsCompact (setPullback π K φ) := by
  let B : Set (T × M) := K ×ˢ (π ⁻¹' (φ '' K))
  have hB : IsCompact B := hK.prod (hπ.isCompact_preimage (hK.image_of_continuousOn hφ))
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let S : Set B := {z : B | φ z.1.1 = π z.1.2}
  have hcont1 : Continuous (fun z : B ↦ φ z.1.1) :=
    hφ.comp_continuous (continuous_fst.comp continuous_subtype_val) fun z ↦ z.2.1
  have hcont2 : Continuous (fun z : B ↦ π z.1.2) :=
    hπ.continuous.comp (continuous_snd.comp continuous_subtype_val)
  have hS_compact : IsCompact S := (isClosed_eq hcont1 hcont2).isCompact
  have himg : Subtype.val '' S = setPullback π K φ := by
    ext ⟨t, m⟩
    simp only [S, B, mem_image, mem_ofPred_eq, Subtype.exists, mem_prod, mem_preimage,
      mem_setPullback_iff]
    constructor
    · rintro ⟨⟨t', m'⟩, ⟨ht, _⟩, hEq, hval⟩
      cases hval
      exact ⟨ht, hEq⟩
    · rintro ⟨ht, hEq⟩
      exact ⟨(t, m), ⟨ht, ⟨t, ht, hEq⟩⟩, hEq, rfl⟩
  rw [← himg]
  exact hS_compact.image continuous_subtype_val

/-- When `K` is compact, `φ : K → P` is continuous, `π : M → P` is proper, and `P` is Hausdorff,
the total pullback `mapPullback π φ` is compact in `K × M`. -/
theorem isCompact_mapPullback [CompactSpace K] [T2Space P] {π : M → P} {φ : K → P}
    (hφ : Continuous φ) (hπ : IsProperMap π) : IsCompact (mapPullback π φ) := by
  rw [← setPullback_univ]
  exact isCompact_setPullback isCompact_univ hφ.continuousOn hπ

end PullbackClosedCompact

/-! ### Path pullbacks, slice embeddings, and constant-path trivialization -/

section PathPullbackDefs

variable {M P : Type*} [TopologicalSpace P]

/-- The path pullback of `π : M → P` along a continuous path `γ : Path p q`, defined as the set
`{z : I × M | γ z.1 = π z.2}`. -/
@[expose]
def pathPullback (π : M → P) {p q : P} (γ : Path p q) : Set (I × M) :=
  mapPullback π γ

theorem pathPullback_def (π : M → P) {p q : P} (γ : Path p q) :
    pathPullback π γ = {z : I × M | γ z.1 = π z.2} :=
  rfl

@[simp, grind =]
theorem mem_pathPullback_iff {π : M → P} {p q : P} {γ : Path p q} {z : I × M} :
    z ∈ pathPullback π γ ↔ γ z.1 = π z.2 :=
  Iff.rfl

/-- The second-coordinate image of `pathPullback π γ` is the preimage `π ⁻¹' range γ`. -/
@[simp]
theorem pathPullback_snd_image (π : M → P) {p q : P} (γ : Path p q) :
    Prod.snd '' pathPullback π γ = π ⁻¹' range γ :=
  mapPullback_snd_image π γ

/-- Canonical slice inclusion of the fiber `π ⁻¹' {γ t}` into `pathPullback π γ` at time `t : I`. -/
@[expose]
def pathPullbackSlice (π : M → P) {p q : P} (γ : Path p q) (t : I) (y : π ⁻¹' {γ t}) :
    pathPullback π γ :=
  ⟨(t, y.1), y.2.symm⟩

theorem pathPullbackSlice_def (π : M → P) {p q : P} (γ : Path p q) (t : I) (y : π ⁻¹' {γ t}) :
    pathPullbackSlice π γ t y = ⟨(t, y.1), y.2.symm⟩ :=
  rfl

@[simp, grind =]
theorem coe_pathPullbackSlice_fst (π : M → P) {p q : P} (γ : Path p q) (t : I)
    (y : π ⁻¹' {γ t}) : (pathPullbackSlice π γ t y).1.1 = t :=
  rfl

@[simp, grind =]
theorem coe_pathPullbackSlice_snd (π : M → P) {p q : P} (γ : Path p q) (t : I)
    (y : π ⁻¹' {γ t}) : (pathPullbackSlice π γ t y).1.2 = y.1 :=
  rfl

theorem injective_pathPullbackSlice (π : M → P) {p q : P} (γ : Path p q) (t : I) :
    Injective (pathPullbackSlice π γ t) :=
  fun _ _ hEq ↦ Subtype.ext (congrArg (fun z : pathPullback π γ ↦ z.1.2) hEq)

/-- Slices of `pathPullback π γ` at distinct times `t₁ ≠ t₂` have disjoint ranges. -/
theorem disjoint_range_pathPullbackSlice (π : M → P) {p q : P} (γ : Path p q) {t₁ t₂ : I}
    (ht : t₁ ≠ t₂) :
    Disjoint (range (pathPullbackSlice π γ t₁)) (range (pathPullbackSlice π γ t₂)) := by
  rw [disjoint_left]
  rintro _ ⟨y₁, rfl⟩ ⟨y₂, hy₂⟩
  exact ht (congrArg (fun z : pathPullback π γ ↦ z.1.1) hy₂).symm

/-- Canonical inclusion of the initial fiber `π ⁻¹' {p}` into `pathPullback π γ` at `t = 0`. -/
@[expose]
def pathPullbackInclZero (π : M → P) {p q : P} (γ : Path p q) (y : π ⁻¹' {p}) :
    pathPullback π γ :=
  ⟨(0, y.1), by simpa [γ.source] using y.2.symm⟩

/-- Canonical inclusion of the terminal fiber `π ⁻¹' {q}` into `pathPullback π γ` at `t = 1`. -/
@[expose]
def pathPullbackInclOne (π : M → P) {p q : P} (γ : Path p q) (y : π ⁻¹' {q}) :
    pathPullback π γ :=
  ⟨(1, y.1), by simpa [γ.target] using y.2.symm⟩

theorem pathPullbackInclZero_def (π : M → P) {p q : P} (γ : Path p q) (y : π ⁻¹' {p}) :
    pathPullbackInclZero π γ y = ⟨(0, y.1), by simpa [γ.source] using y.2.symm⟩ :=
  rfl

theorem pathPullbackInclOne_def (π : M → P) {p q : P} (γ : Path p q) (y : π ⁻¹' {q}) :
    pathPullbackInclOne π γ y = ⟨(1, y.1), by simpa [γ.target] using y.2.symm⟩ :=
  rfl

@[simp, grind =]
theorem coe_pathPullbackInclZero_fst (π : M → P) {p q : P} (γ : Path p q) (y : π ⁻¹' {p}) :
    (pathPullbackInclZero π γ y).1.1 = 0 :=
  rfl

@[simp, grind =]
theorem coe_pathPullbackInclZero_snd (π : M → P) {p q : P} (γ : Path p q) (y : π ⁻¹' {p}) :
    (pathPullbackInclZero π γ y).1.2 = y.1 :=
  rfl

@[simp, grind =]
theorem coe_pathPullbackInclOne_fst (π : M → P) {p q : P} (γ : Path p q) (y : π ⁻¹' {q}) :
    (pathPullbackInclOne π γ y).1.1 = 1 :=
  rfl

@[simp, grind =]
theorem coe_pathPullbackInclOne_snd (π : M → P) {p q : P} (γ : Path p q) (y : π ⁻¹' {q}) :
    (pathPullbackInclOne π γ y).1.2 = y.1 :=
  rfl

theorem injective_pathPullbackInclZero (π : M → P) {p q : P} (γ : Path p q) :
    Injective (pathPullbackInclZero π γ) :=
  fun _ _ hEq ↦ Subtype.ext (congrArg (fun z : pathPullback π γ ↦ z.1.2) hEq)

theorem injective_pathPullbackInclOne (π : M → P) {p q : P} (γ : Path p q) :
    Injective (pathPullbackInclOne π γ) :=
  fun _ _ hEq ↦ Subtype.ext (congrArg (fun z : pathPullback π γ ↦ z.1.2) hEq)

/-- The initial and terminal fiber inclusions into `pathPullback π γ` have disjoint images. -/
theorem disjoint_range_pathPullbackInclZero_pathPullbackInclOne (π : M → P) {p q : P}
    (γ : Path p q) :
    Disjoint (range (pathPullbackInclZero π γ)) (range (pathPullbackInclOne π γ)) := by
  rw [disjoint_left]
  rintro _ ⟨y₀, rfl⟩ ⟨y₁, hy₁⟩
  have h01 : (1 : I) = 0 := congrArg (fun z : pathPullback π γ ↦ z.1.1) hy₁
  exact one_ne_zero (congrArg Subtype.val h01)

/-- Canonical fiber projection `pathPullback π (Path.refl p) → π ⁻¹' {p}` retracting the constant
path pullback onto the fiber over `p`. -/
@[expose]
def pathPullbackReflProj (π : M → P) (p : P) (z : pathPullback π (Path.refl p)) : π ⁻¹' {p} :=
  ⟨z.1.2, z.2.symm⟩

theorem pathPullbackReflProj_def (π : M → P) (p : P) (z : pathPullback π (Path.refl p)) :
    pathPullbackReflProj π p z = ⟨z.1.2, z.2.symm⟩ :=
  rfl

@[simp, grind =]
theorem coe_pathPullbackReflProj (π : M → P) (p : P) (z : pathPullback π (Path.refl p)) :
    (pathPullbackReflProj π p z : M) = z.1.2 :=
  rfl

@[simp, grind =]
theorem pathPullbackReflProj_inclZero (π : M → P) (p : P) (y : π ⁻¹' {p}) :
    pathPullbackReflProj π p (pathPullbackInclZero π (Path.refl p) y) = y :=
  rfl

@[simp, grind =]
theorem pathPullbackReflProj_inclOne (π : M → P) (p : P) (y : π ⁻¹' {p}) :
    pathPullbackReflProj π p (pathPullbackInclOne π (Path.refl p) y) = y :=
  rfl

/-- Retracting the constant path pullback recovers the identity on the initial fiber inclusion. -/
theorem pathPullbackReflProj_comp_inclZero (π : M → P) (p : P) :
    pathPullbackReflProj π p ∘ pathPullbackInclZero π (Path.refl p) = id :=
  rfl

/-- Retracting the constant path pullback recovers the identity on the terminal fiber inclusion. -/
theorem pathPullbackReflProj_comp_inclOne (π : M → P) (p : P) :
    pathPullbackReflProj π p ∘ pathPullbackInclOne π (Path.refl p) = id :=
  rfl

end PathPullbackDefs

section PathPullbackTopology

variable {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]

/-- The path pullback `pathPullback π γ` is closed in `I × M` whenever `π` is continuous and `P` is
Hausdorff. -/
theorem isClosed_pathPullback [T2Space P] {π : M → P} {p q : P} (γ : Path p q)
    (hπ : Continuous π) : IsClosed (pathPullback π γ) :=
  isClosed_mapPullback γ.continuous hπ

/-- The path pullback `pathPullback π γ` is compact in `I × M` whenever `π` is proper and `P` is
Hausdorff. -/
theorem isCompact_pathPullback [T2Space P] {π : M → P} {p q : P} (γ : Path p q)
    (hπ : IsProperMap π) : IsCompact (pathPullback π γ) :=
  isCompact_mapPullback γ.continuous hπ

theorem continuous_pathPullbackSlice (π : M → P) {p q : P} (γ : Path p q) (t : I) :
    Continuous (pathPullbackSlice π γ t) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- Each slice map `pathPullbackSlice π γ t : π ⁻¹' {γ t} → pathPullback π γ` is a closed
embedding. -/
theorem isClosedEmbedding_pathPullbackSlice (π : M → P) {p q : P} (γ : Path p q) (t : I) :
    IsClosedEmbedding (pathPullbackSlice π γ t) := by
  refine ⟨⟨?_, injective_pathPullbackSlice π γ t⟩, ?_⟩
  · refine IsInducing.of_comp (continuous_pathPullbackSlice π γ t)
      (continuous_snd.comp continuous_subtype_val) ?_
    simpa [Function.comp_def] using IsInducing.subtypeVal
  · have hrange : range (pathPullbackSlice π γ t) =
        (fun z : pathPullback π γ ↦ z.1.1) ⁻¹' {t} := by
      ext ⟨⟨s, m⟩, hsm⟩
      simp only [mem_range, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨y, hy⟩
        exact (congrArg (fun z : pathPullback π γ ↦ z.1.1) hy).symm
      · rintro rfl
        exact ⟨⟨m, hsm.symm⟩, rfl⟩
    rw [hrange]
    exact isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)

theorem continuous_pathPullbackInclZero (π : M → P) {p q : P} (γ : Path p q) :
    Continuous (pathPullbackInclZero π γ) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

theorem continuous_pathPullbackInclOne (π : M → P) {p q : P} (γ : Path p q) :
    Continuous (pathPullbackInclOne π γ) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The initial endpoint inclusion `π ⁻¹' {p} → pathPullback π γ` is a closed embedding. -/
theorem isClosedEmbedding_pathPullbackInclZero (π : M → P) {p q : P} (γ : Path p q) :
    IsClosedEmbedding (pathPullbackInclZero π γ) := by
  have hcomp : pathPullbackInclZero π γ =
      pathPullbackSlice π γ 0 ∘ Homeomorph.setCongr (by rw [γ.source]) := by
    ext y <;> rfl
  rw [hcomp]
  exact (isClosedEmbedding_pathPullbackSlice π γ 0).comp
    (Homeomorph.setCongr _).isClosedEmbedding

/-- The terminal endpoint inclusion `π ⁻¹' {q} → pathPullback π γ` is a closed embedding. -/
theorem isClosedEmbedding_pathPullbackInclOne (π : M → P) {p q : P} (γ : Path p q) :
    IsClosedEmbedding (pathPullbackInclOne π γ) := by
  have hcomp : pathPullbackInclOne π γ =
      pathPullbackSlice π γ 1 ∘ Homeomorph.setCongr (by rw [γ.target]) := by
    ext y <;> rfl
  rw [hcomp]
  exact (isClosedEmbedding_pathPullbackSlice π γ 1).comp
    (Homeomorph.setCongr _).isClosedEmbedding

/-- Canonical homeomorphism `pathPullback π (Path.refl p) ≃ₜ I × (π ⁻¹' {p})` trivializing the
pullback along a constant path. -/
@[expose]
def pathPullbackReflHomeomorph (π : M → P) (p : P) :
    pathPullback π (Path.refl p) ≃ₜ I × (π ⁻¹' {p}) where
  toFun z := (z.1.1, ⟨z.1.2, z.2.symm⟩)
  invFun w := ⟨(w.1, w.2.1), w.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp, grind =]
theorem pathPullbackReflHomeomorph_apply_fst (π : M → P) (p : P)
    (z : pathPullback π (Path.refl p)) : (pathPullbackReflHomeomorph π p z).1 = z.1.1 :=
  rfl

@[simp, grind =]
theorem coe_pathPullbackReflHomeomorph_apply_snd (π : M → P) (p : P)
    (z : pathPullback π (Path.refl p)) : ((pathPullbackReflHomeomorph π p z).2 : M) = z.1.2 :=
  rfl

@[simp, grind =]
theorem coe_pathPullbackReflHomeomorph_symm_apply (π : M → P) (p : P) (w : I × (π ⁻¹' {p})) :
    ((pathPullbackReflHomeomorph π p).symm w : I × M) = (w.1, w.2.1) :=
  rfl

theorem continuous_pathPullbackReflProj (π : M → P) (p : P) :
    Continuous (pathPullbackReflProj π p) :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk _

end PathPullbackTopology

/-! ### Open-dense subspace transfer for meagre and comeagre (`residual`) sets -/

section BaireOpenDense

variable {P : Type*} [TopologicalSpace P]

/-- For an open dense subspace `U ⊆ P`, a subset `S ⊆ P` is meagre in `P` if and only if its
trace `((↑) : U → P) ⁻¹' S` is meagre in `U`. -/
theorem isMeagre_subtype_iff_of_isOpen_dense {U S : Set P} (hU : IsOpen U) (hd : Dense U) :
    IsMeagre (((↑) : U → P) ⁻¹' S) ↔ IsMeagre S := by
  constructor
  · intro hSub
    have hU_compl_meagre : IsMeagre Uᶜ :=
      ((isClosed_compl_and_isNowhereDense_compl (s := U)).2 ⟨hU, hd⟩).2.isMeagre
    have hImg_meagre : IsMeagre ((Subtype.val : U → P) '' (((↑) : U → P) ⁻¹' S)) :=
      hSub.image_val
    refine (hU_compl_meagre.union hImg_meagre).mono fun x hx ↦ ?_
    by_cases hxU : x ∈ U
    · exact Or.inr ⟨⟨x, hxU⟩, hx, rfl⟩
    · exact Or.inl hxU
  · intro hS
    exact hS.preimage_of_isOpenMap continuous_subtype_val hU.isOpenMap_subtype_val

/-- For an open dense subspace `U ⊆ P`, a subset `S ⊆ P` is comeagre (`S ∈ residual P`) if and
only if its trace `((↑) : U → P) ⁻¹' S` is comeagre in `U`. -/
theorem mem_residual_subtype_iff_of_isOpen_dense {U S : Set P} (hU : IsOpen U) (hd : Dense U) :
    ((↑) : U → P) ⁻¹' S ∈ residual U ↔ S ∈ residual P := by
  have hiff := isMeagre_subtype_iff_of_isOpen_dense (S := Sᶜ) hU hd
  simpa [IsMeagre, preimage_compl] using hiff

/-- If `U ⊆ P` is open and dense and the trace `{x : U | (x : P) ∈ S}` is comeagre in `U`, then
`S` is comeagre in `P`. -/
theorem mem_residual_of_mem_residual_subtype {U S : Set P} (hU : IsOpen U) (hd : Dense U)
    (hS : {x : U | (x : P) ∈ S} ∈ residual U) : S ∈ residual P :=
  (mem_residual_subtype_iff_of_isOpen_dense hU hd).1 hS

/-- In a Baire space `P`, any subset `S ⊆ P` whose trace on an open dense subspace `U ⊆ P` is
comeagre in `U` is dense in `P`. -/
theorem dense_of_mem_residual_subtype [BaireSpace P] {U S : Set P} (hU : IsOpen U) (hd : Dense U)
    (hS : {x : U | (x : P) ∈ S} ∈ residual U) : Dense S :=
  dense_of_mem_residual (mem_residual_of_mem_residual_subtype hU hd hS)

end BaireOpenDense

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

/-- Positive witness: `Prod.fst : ℝ × I → ℝ` is proper, so its path pullback over any path in `ℝ`
is compact. -/
theorem isCompact_pathPullback_prodFst_unitInterval {p q : ℝ} (γ : Path p q) :
    IsCompact (pathPullback (Prod.fst : ℝ × I → ℝ) γ) := by
  have hπ : IsProperMap (Prod.fst : ℝ × I → ℝ) := isProperMap_fst_of_compactSpace
  exact isCompact_pathPullback γ hπ

/-- Negative witness: `Prod.fst : ℝ × ℝ → ℝ` is not proper, and its path pullback over the
constant path `Path.refl (0 : ℝ)` is not compact. -/
theorem not_isCompact_pathPullback_prodFst_real :
    ¬ IsCompact (pathPullback (Prod.fst : ℝ × ℝ → ℝ) (Path.refl (0 : ℝ))) := by
  intro hC
  have hImg : IsCompact ((Prod.snd ∘ Prod.snd) ''
      pathPullback (Prod.fst : ℝ × ℝ → ℝ) (Path.refl (0 : ℝ))) :=
    hC.image (continuous_snd.comp continuous_snd)
  have hEq : (Prod.snd ∘ Prod.snd) ''
      pathPullback (Prod.fst : ℝ × ℝ → ℝ) (Path.refl (0 : ℝ)) = (univ : Set ℝ) := by
    ext y
    simp only [mem_image, mem_pathPullback_iff, Path.refl_apply, Function.comp_apply, mem_univ,
      iff_true, Prod.exists]
    exact ⟨0, 0, y, rfl, rfl⟩
  rw [hEq] at hImg
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ) (isCompact_univ_iff.mp hImg)

private theorem isOpen_compl_zero_real : IsOpen ({(0 : ℝ)}ᶜ : Set ℝ) :=
  isClosed_singleton.isOpen_compl

private theorem dense_compl_zero_real : Dense ({(0 : ℝ)}ᶜ : Set ℝ) := by
  rw [dense_iff_closure_eq]
  refine subset_antisymm (subset_univ _) fun x _ ↦ ?_
  by_cases hx : x = 0
  · subst hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨ε / 2, ?_, ?_⟩
    · simp [ne_of_gt (half_pos hε)]
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
      linarith
  · exact subset_closure (by simpa using hx)

private theorem mem_residual_compl_zero_one_real_trace :
    {x : ({(0 : ℝ)}ᶜ : Set ℝ) | (x : ℝ) ∈ ({(0 : ℝ), 1} : Set ℝ)ᶜ} ∈
      residual ({(0 : ℝ)}ᶜ : Set ℝ) := by
  let U : Set ℝ := {(0 : ℝ)}ᶜ
  let S : Set ℝ := {(0 : ℝ), 1}ᶜ
  have htrace_open : IsOpen {x : U | (x : ℝ) ∈ S} := by
    have hS_open : IsOpen S := (isClosed_singleton.union isClosed_singleton).isOpen_compl
    exact hS_open.preimage continuous_subtype_val
  have htrace_dense : Dense {x : U | (x : ℝ) ∈ S} := by
    rw [dense_iff_inter_open]
    intro V hV_open ⟨⟨x, hx0⟩, hxV⟩
    obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hV_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open x hxV
    by_cases hx1 : x = 1
    · subst hx1
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hy0 : (1 + δ : ℝ) ∈ U := by
        simp only [U, mem_compl_iff, mem_singleton_iff]
        linarith
      refine ⟨⟨1 + δ, hy0⟩, ?_, ?_⟩
      · exact hball (by
          rw [Metric.mem_ball, Real.dist_eq]
          simpa [abs_of_pos hδ_pos] using hδ_lt)
      · simp only [S, mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
        push Not
        exact ⟨by linarith, by linarith⟩
    · refine ⟨⟨x, hx0⟩, hxV, ?_⟩
      simp only [S, mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
      push Not
      exact ⟨hx0, hx1⟩
  exact residual_of_dense_open htrace_open htrace_dense

/-- Nontrivial witness of open-dense comeagre transfer on `ℝ \ {0} ⊆ ℝ`: the complement of
`{0, 1}` has comeagre trace on `ℝ \ {0}`, hence is comeagre in `ℝ`. -/
theorem mem_residual_compl_zero_one_real : ({(0 : ℝ), 1} : Set ℝ)ᶜ ∈ residual ℝ :=
  mem_residual_of_mem_residual_subtype isOpen_compl_zero_real dense_compl_zero_real
    mem_residual_compl_zero_one_real_trace

/-- Nontrivial witness of Baire density transfer from an open dense subspace `ℝ \ {0} ⊆ ℝ`: the
complement of `{0, 1}` is dense in `ℝ`. -/
theorem dense_compl_zero_one_real : Dense ({(0 : ℝ), 1} : Set ℝ)ᶜ :=
  dense_of_mem_residual_subtype isOpen_compl_zero_real dense_compl_zero_real
    mem_residual_compl_zero_one_real_trace

end Witnesses

end TopologicalSpace

end PaperLib
