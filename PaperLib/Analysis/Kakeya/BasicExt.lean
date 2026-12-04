module

public import PaperLib.Analysis.Kakeya.Defs

/-!
# Convex Packing Density, Typical Multiplicity, Affine Invariance, and Kakeya Conjectures

Measure-theoretic packing densities, multiplicity bounds, affine and linear-isometric invariance,
the convex-Wolff Kakeya property, and the open Kakeya volume conjecture in
`EuclideanSpace ℝ (Fin n)`:

1. **Convex packing density and typical multiplicity**: `MeasureTheory.unionTubeSet`,
   `MeasureTheory.convexPackDensity`, `MeasureTheory.typicalMultiplicity`,
   `MeasureTheory.maxConvexDensity`, and `MeasureTheory.IsConvexFrostman` on finite-dimensional
   real normed spaces with additive Haar measure, including subadditivity and disjoint-union bounds.
2. **Affine and linear-isometric invariance**: invariance of `convexPackDensity`,
   `maxConvexDensity`, and `typicalMultiplicity` under `E ≃ᵃ[ℝ] E` and `E ≃ₗᵢ[ℝ] F`.
3. **Convex-Wolff property vs. open Kakeya volume conjecture**: separates
   `MeasureTheory.HasConvexWolffKakeyaAt` (valid for `n ≤ 3`, false for `n ≥ 4`) from the open
   `MeasureTheory.KakeyaVolumeConjectureAt` / `MeasureTheory.KakeyaVolumeConjecture` (with
   projective `δ`-separation via `Metric.dirSine` and cardinality lower bound
   `c₀ * δ ^ (-((n : ℝ) - 1))`, proved for `n ≤ 3` and open for `n ≥ 4`), with base cases
   `n = 0, 1` and the 3-dimensional witness `MeasureTheory.stdBasisTube3`.

## Main declarations

- **Densities and Frostman**: `MeasureTheory.unionTubeSet`, `MeasureTheory.convexPackDensity`,
  `MeasureTheory.typicalMultiplicity`, `MeasureTheory.maxConvexDensity`,
  `MeasureTheory.IsConvexFrostman`, `MeasureTheory.typicalMultiplicity_le_sum_biUnion`,
  `MeasureTheory.typicalMultiplicity_le_max_of_pairwiseDisjoint`,
  `MeasureTheory.IsConvexFrostman.maxConvexDensity_le`,
  `MeasureTheory.isConvexFrostman_univ_iff_maxConvexDensity_le`.
- **Invariance**: `MeasureTheory.convexPackDensity_image_affineEquiv`,
  `MeasureTheory.maxConvexDensity_image_affineEquiv`,
  `MeasureTheory.typicalMultiplicity_image_affineEquiv`,
  `MeasureTheory.convexPackDensity_image_linearIsometryEquiv`,
  `MeasureTheory.maxConvexDensity_image_linearIsometryEquiv`,
  `MeasureTheory.typicalMultiplicity_image_linearIsometryEquiv`.
- **Convex-Wolff and Kakeya conjecture**: `MeasureTheory.HasConvexWolffKakeyaAt`,
  `MeasureTheory.hasConvexWolffKakeyaAt_iff_isConvexFrostman`,
  `MeasureTheory.HasConvexWolffKakeyaAt.typicalMultiplicity_le_of_le`,
  `MeasureTheory.hasConvexWolffKakeyaAt_zero`, `MeasureTheory.hasConvexWolffKakeyaAt_one`,
  `MeasureTheory.KakeyaVolumeConjectureAt`, `MeasureTheory.KakeyaVolumeConjecture`,
  `MeasureTheory.kakeyaVolumeConjectureAt_zero`, `MeasureTheory.kakeyaVolumeConjectureAt_one`,
  `MeasureTheory.stdBasisTube3`, `MeasureTheory.volume_real_stdBasisTube3`,
  `MeasureTheory.one_le_maxConvexDensity_stdBasisTube3`,
  `MeasureTheory.one_le_typicalMultiplicity_stdBasisTube3`,
  `MeasureTheory.pairwise_dirSine_stdBasisTube3`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Convex packing density, typical multiplicity, and Frostman condition -/

section UnionAndDensity

variable {ι E : Type*}

/-- The union of a finite indexed family of sets `toSet` over `𝕋 : Finset ι`. -/
def unionTubeSet (𝕋 : Finset ι) (toSet : ι → Set E) : Set E := ⋃ T ∈ 𝕋, toSet T

/-- Definitional unfolding of `MeasureTheory.unionTubeSet`. -/
lemma unionTubeSet_def (𝕋 : Finset ι) (toSet : ι → Set E) :
    unionTubeSet 𝕋 toSet = ⋃ T ∈ 𝕋, toSet T := rfl

@[simp, grind =]
lemma mem_unionTubeSet_iff {𝕋 : Finset ι} {toSet : ι → Set E} {x : E} :
    x ∈ unionTubeSet 𝕋 toSet ↔ ∃ T ∈ 𝕋, x ∈ toSet T := by simp [unionTubeSet_def]

@[simp] lemma unionTubeSet_empty (toSet : ι → Set E) :
    unionTubeSet (∅ : Finset ι) toSet = ∅ := by ext; simp [unionTubeSet_def]

/-- Every member of `𝕋` is contained in `MeasureTheory.unionTubeSet 𝕋 toSet`. -/
lemma subset_unionTubeSet {𝕋 : Finset ι} {toSet : ι → Set E} {T : ι} (hT : T ∈ 𝕋) :
    toSet T ⊆ unionTubeSet 𝕋 toSet := Set.subset_biUnion_of_mem hT

/-- `MeasureTheory.unionTubeSet` is monotone under `Finset` inclusion. -/
lemma unionTubeSet_mono {𝕋₁ 𝕋₂ : Finset ι} (h : 𝕋₁ ⊆ 𝕋₂) (toSet : ι → Set E) :
    unionTubeSet 𝕋₁ toSet ⊆ unionTubeSet 𝕋₂ toSet := Set.biUnion_subset_biUnion_left h

end UnionAndDensity

section MeasureDensity

variable {ι E : Type*} [MeasureSpace E]

/-- Convex packing density of `(𝕋, toSet)` in `K`:
`(∑ T ∈ 𝕋 with toSet T ⊆ K, volume.real (toSet T)) / volume.real K`. -/
noncomputable def convexPackDensity (𝕋 : Finset ι) (toSet : ι → Set E) (K : Set E) : ℝ :=
  (∑ T ∈ 𝕋, Set.indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T) / volume.real K

/-- Definitional unfolding of `MeasureTheory.convexPackDensity`. -/
lemma convexPackDensity_def (𝕋 : Finset ι) (toSet : ι → Set E) (K : Set E) :
    convexPackDensity 𝕋 toSet K =
      (∑ T ∈ 𝕋, Set.indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T) /
        volume.real K := rfl

/-- `MeasureTheory.convexPackDensity` is always nonnegative. -/
lemma convexPackDensity_nonneg (𝕋 : Finset ι) (toSet : ι → Set E) (K : Set E) :
    0 ≤ convexPackDensity 𝕋 toSet K :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) _)
    measureReal_nonneg

/-- The convex packing density in any set `K` is bounded above by `𝕋.card`. -/
theorem convexPackDensity_le_card (𝕋 : Finset ι) (toSet : ι → Set E) (K : Set E) :
    convexPackDensity 𝕋 toSet K ≤ (𝕋.card : ℝ) := by
  rw [convexPackDensity_def]
  rcases le_or_gt (volume.real K) 0 with hK0 | hKpos
  · rw [le_antisymm hK0 measureReal_nonneg, div_zero]; exact Nat.cast_nonneg _
  · have hKfin : volume K ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hKpos).2.ne
    rw [div_le_iff₀ hKpos]
    refine (Finset.sum_le_sum fun T _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    by_cases hTK : toSet T ⊆ K
    · rw [Set.indicator_of_mem hTK]; exact measureReal_mono hTK hKfin
    · rw [Set.indicator_of_notMem hTK]; exact hKpos.le

/-- Typical multiplicity of `(𝕋, toSet)`:
`(∑ T ∈ 𝕋, volume.real (toSet T)) / volume.real (unionTubeSet 𝕋 toSet)`. -/
noncomputable def typicalMultiplicity (𝕋 : Finset ι) (toSet : ι → Set E) : ℝ :=
  (∑ T ∈ 𝕋, volume.real (toSet T)) / volume.real (unionTubeSet 𝕋 toSet)

/-- Definitional unfolding of `MeasureTheory.typicalMultiplicity`. -/
lemma typicalMultiplicity_def (𝕋 : Finset ι) (toSet : ι → Set E) :
    typicalMultiplicity 𝕋 toSet =
      (∑ T ∈ 𝕋, volume.real (toSet T)) / volume.real (unionTubeSet 𝕋 toSet) := rfl

/-- `MeasureTheory.typicalMultiplicity` is always nonnegative. -/
lemma typicalMultiplicity_nonneg (𝕋 : Finset ι) (toSet : ι → Set E) :
    0 ≤ typicalMultiplicity 𝕋 toSet :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) measureReal_nonneg

@[simp] lemma typicalMultiplicity_empty (toSet : ι → Set E) :
    typicalMultiplicity (∅ : Finset ι) toSet = 0 := by simp [typicalMultiplicity_def]

/-- Sum-volume identity relating `∑ T ∈ 𝕋, volume.real (toSet T)` to `typicalMultiplicity`. -/
theorem sum_volume_real_eq_typicalMultiplicity_mul_volume_real_union
    {𝕋 : Finset ι} {toSet : ι → Set E} (hfin : ∀ T ∈ 𝕋, volume (toSet T) < ⊤) :
    ∑ T ∈ 𝕋, volume.real (toSet T) =
      typicalMultiplicity 𝕋 toSet * volume.real (unionTubeSet 𝕋 toSet) := by
  rw [typicalMultiplicity_def]
  rcases eq_or_ne (volume.real (unionTubeSet 𝕋 toSet)) 0 with h0 | hne
  · rw [h0, mul_zero]
    have hunion_lt : volume (unionTubeSet 𝕋 toSet) < ⊤ :=
      (measure_biUnion_finset_le 𝕋 toSet).trans_lt (ENNReal.sum_lt_top.mpr hfin)
    have hunion0 : volume (unionTubeSet 𝕋 toSet) = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0; exact h0.resolve_right hunion_lt.ne
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hT0 : volume (toSet T) = 0 :=
      le_antisymm ((measure_mono (subset_unionTubeSet hT)).trans_eq hunion0) bot_le
    simp [Measure.real, hT0]
  · exact (div_mul_cancel₀ _ hne).symm

/-- A nonempty family of positive finite-volume sets has typical multiplicity at least `1`. -/
theorem one_le_typicalMultiplicity {𝕋 : Finset ι} {toSet : ι → Set E} (h𝕋 : 𝕋.Nonempty)
    (hpos : ∀ T ∈ 𝕋, 0 < volume.real (toSet T)) : 1 ≤ typicalMultiplicity 𝕋 toSet := by
  rcases h𝕋 with ⟨T₀, hT₀⟩
  have hfin : ∀ T ∈ 𝕋, volume (toSet T) < ⊤ := fun T hT ↦ (ENNReal.toReal_pos_iff.mp (hpos T hT)).2
  have hunion_pos : 0 < volume (unionTubeSet 𝕋 toSet) :=
    lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp (hpos T₀ hT₀)).1
      (measure_mono (subset_unionTubeSet hT₀))
  have hunion_lt : volume (unionTubeSet 𝕋 toSet) < ⊤ :=
    (measure_biUnion_finset_le 𝕋 toSet).trans_lt (ENNReal.sum_lt_top.mpr hfin)
  have hreal_pos : 0 < volume.real (unionTubeSet 𝕋 toSet) :=
    ENNReal.toReal_pos hunion_pos.ne' hunion_lt.ne
  have hsum_le : volume.real (unionTubeSet 𝕋 toSet) ≤ ∑ T ∈ 𝕋, volume.real (toSet T) := by
    have hle :=
      ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr hfin).ne (measure_biUnion_finset_le 𝕋 toSet)
    rwa [ENNReal.toReal_sum fun T hT ↦ (hfin T hT).ne] at hle
  rw [typicalMultiplicity_def, one_le_div hreal_pos]; exact hsum_le

/-- The typical multiplicity of any finite family `(𝕋, toSet)` is at most `𝕋.card`. -/
theorem typicalMultiplicity_le_card (𝕋 : Finset ι) (toSet : ι → Set E) :
    typicalMultiplicity 𝕋 toSet ≤ (𝕋.card : ℝ) := by
  rw [typicalMultiplicity_def]
  rcases le_or_gt (volume.real (unionTubeSet 𝕋 toSet)) 0 with h0 | hpos
  · rw [le_antisymm h0 measureReal_nonneg, div_zero]; exact Nat.cast_nonneg _
  · have hfin : volume (unionTubeSet 𝕋 toSet) ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hpos).2.ne
    rw [div_le_iff₀ hpos]
    exact (Finset.sum_le_sum fun T hT ↦
      measureReal_mono (subset_unionTubeSet hT) hfin).trans_eq (by simp)

private lemma sum_biUnion_measureReal_le {κ : Type*} [DecidableEq ι]
    (𝕊 : Finset κ) (g : κ → Finset ι) (toSet : ι → Set E) :
    ∑ T ∈ 𝕊.biUnion g, volume.real (toSet T) ≤
      ∑ s ∈ 𝕊, ∑ T ∈ g s, volume.real (toSet T) := by
  classical
  induction 𝕊 using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has, ← Finset.sdiff_union_self_eq_union,
      Finset.sum_union disjoint_sdiff_self_left]
    exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun _ _ _ ↦ measureReal_nonneg) ih

/-- Subadditivity of typical multiplicity under finite `Finset.biUnion`. -/
theorem typicalMultiplicity_le_sum_biUnion {κ : Type*} [DecidableEq ι]
    (𝕊 : Finset κ) (g : κ → Finset ι) (toSet : ι → Set E) :
    typicalMultiplicity (𝕊.biUnion g) toSet ≤ ∑ s ∈ 𝕊, typicalMultiplicity (g s) toSet := by
  rw [typicalMultiplicity_def]
  rcases le_or_gt (volume.real (unionTubeSet (𝕊.biUnion g) toSet)) 0 with h0 | hpos
  · rw [le_antisymm h0 measureReal_nonneg, div_zero]
    exact Finset.sum_nonneg fun _ _ ↦ typicalMultiplicity_nonneg _ _
  · have hunion_fin : volume (unionTubeSet (𝕊.biUnion g) toSet) ≠ ⊤ :=
      (ENNReal.toReal_pos_iff.mp hpos).2.ne
    rw [div_le_iff₀ hpos]
    refine (sum_biUnion_measureReal_le 𝕊 g toSet).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsub_union := unionTubeSet_mono (Finset.subset_biUnion_of_mem g hs) toSet
    have hfin_s : ∀ T ∈ g s, volume (toSet T) < ⊤ := fun T hT ↦
      lt_of_le_of_lt (measure_mono ((subset_unionTubeSet hT).trans hsub_union)) hunion_fin.lt_top
    rw [sum_volume_real_eq_typicalMultiplicity_mul_volume_real_union hfin_s]
    exact mul_le_mul_of_nonneg_left (measureReal_mono hsub_union hunion_fin)
      (typicalMultiplicity_nonneg _ _)

/-- If the union sets `unionTubeSet (g s) toSet` are pairwise disjoint, measurable, and of finite
volume, and each sub-family `(g s, toSet)` has typical multiplicity at most `M ≥ 0`, then their
union `𝕊.biUnion g` also has typical multiplicity at most `M`. -/
theorem typicalMultiplicity_le_max_of_pairwiseDisjoint {κ : Type*} [DecidableEq ι]
    (𝕊 : Finset κ) (g : κ → Finset ι) (toSet : ι → Set E) {M : ℝ}
    (hdisj : (𝕊 : Set κ).PairwiseDisjoint (fun s ↦ unionTubeSet (g s) toSet))
    (hmeas : ∀ s ∈ 𝕊, MeasurableSet (unionTubeSet (g s) toSet))
    (hfin : ∀ s ∈ 𝕊, volume (unionTubeSet (g s) toSet) < ⊤)
    (hM_nonneg : 0 ≤ M) (hM : ∀ s ∈ 𝕊, typicalMultiplicity (g s) toSet ≤ M) :
    typicalMultiplicity (𝕊.biUnion g) toSet ≤ M := by
  rw [typicalMultiplicity_def]
  rcases le_or_gt (volume.real (unionTubeSet (𝕊.biUnion g) toSet)) 0 with h0 | hpos
  · rw [le_antisymm h0 measureReal_nonneg, div_zero]; exact hM_nonneg
  · rw [div_le_iff₀ hpos]
    have hunion_eq : unionTubeSet (𝕊.biUnion g) toSet =
        ⋃ s ∈ 𝕊, unionTubeSet (g s) toSet := by
      ext x
      simp only [mem_unionTubeSet_iff, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨T, ⟨s, hs, hT⟩, hx⟩ ↦ ⟨s, hs, T, hT, hx⟩,
        fun ⟨s, hs, T, hT, hx⟩ ↦ ⟨T, ⟨s, hs, hT⟩, hx⟩⟩
    have hvol_union : volume.real (unionTubeSet (𝕊.biUnion g) toSet) =
        ∑ s ∈ 𝕊, volume.real (unionTubeSet (g s) toSet) := by
      rw [Measure.real, hunion_eq, measure_biUnion_finset hdisj hmeas,
        ENNReal.toReal_sum fun s hs ↦ (hfin s hs).ne]
      rfl
    refine (sum_biUnion_measureReal_le 𝕊 g toSet).trans ?_
    rw [hvol_union, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hfin_s : ∀ T ∈ g s, volume (toSet T) < ⊤ := fun T hT ↦
      lt_of_le_of_lt (measure_mono (subset_unionTubeSet hT)) (hfin s hs)
    rw [sum_volume_real_eq_typicalMultiplicity_mul_volume_real_union hfin_s]
    exact mul_le_mul_of_nonneg_right (hM s hs) measureReal_nonneg

end MeasureDensity

section MaxConvexDensity

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- Maximum convex packing density of `(𝕋, toSet)` over positive finite-volume convex sets. -/
noncomputable def maxConvexDensity (𝕋 : Finset ι) (toSet : ι → Set E) : ℝ :=
  sSup {d : ℝ | ∃ K : Set E, Convex ℝ K ∧ 0 < volume.real K ∧ d = convexPackDensity 𝕋 toSet K}

/-- Definitional unfolding of `MeasureTheory.maxConvexDensity`. -/
lemma maxConvexDensity_def (𝕋 : Finset ι) (toSet : ι → Set E) :
    maxConvexDensity 𝕋 toSet =
      sSup {d : ℝ | ∃ K : Set E, Convex ℝ K ∧ 0 < volume.real K ∧
        d = convexPackDensity 𝕋 toSet K} := rfl

/-- The set of admissible convex packing densities is bounded above by `𝕋.card`. -/
theorem bddAbove_convexPackDensity (𝕋 : Finset ι) (toSet : ι → Set E) :
    BddAbove {d : ℝ | ∃ K : Set E, Convex ℝ K ∧ 0 < volume.real K ∧
      d = convexPackDensity 𝕋 toSet K} :=
  ⟨(𝕋.card : ℝ), by rintro _ ⟨K, _, _, rfl⟩; exact convexPackDensity_le_card 𝕋 toSet K⟩

/-- Every admissible convex test set `K` has convex packing density at most `maxConvexDensity`. -/
theorem convexPackDensity_le_maxConvexDensity {𝕋 : Finset ι} {toSet : ι → Set E} {K : Set E}
    (hK : Convex ℝ K) (hvol : 0 < volume.real K) :
    convexPackDensity 𝕋 toSet K ≤ maxConvexDensity 𝕋 toSet :=
  le_csSup (bddAbove_convexPackDensity 𝕋 toSet) ⟨K, hK, hvol, rfl⟩

/-- If `𝕋` contains a convex member of positive finite volume, then `1 ≤ maxConvexDensity`. -/
theorem one_le_maxConvexDensity {𝕋 : Finset ι} {toSet : ι → Set E} {T₀ : ι} (hT₀ : T₀ ∈ 𝕋)
    (hconv : Convex ℝ (toSet T₀)) (hvol : 0 < volume.real (toSet T₀)) :
    1 ≤ maxConvexDensity 𝕋 toSet := by
  have h1 : 1 ≤ convexPackDensity 𝕋 toSet (toSet T₀) := by
    rw [convexPackDensity_def, one_le_div hvol]
    have hle := Finset.single_le_sum (f := fun T ↦
        Set.indicator ({T | toSet T ⊆ toSet T₀} : Set ι) (fun T ↦ volume.real (toSet T)) T)
      (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) _) hT₀
    rwa [Set.indicator_of_mem (Subset.refl (toSet T₀))] at hle
  exact h1.trans (convexPackDensity_le_maxConvexDensity hconv hvol)

/-- Convex Frostman condition: `(𝕋, toSet)` lies inside a convex container `C ⊆ E` and has
convex packing density at most `M ≥ 0` on every positive finite-volume convex subset `K ⊆ C`. -/
def IsConvexFrostman (𝕋 : Finset ι) (toSet : ι → Set E) (C : Set E) (M : ℝ) : Prop :=
  Convex ℝ C ∧ unionTubeSet 𝕋 toSet ⊆ C ∧ 0 ≤ M ∧
    ∀ K : Set E, K ⊆ C → Convex ℝ K → 0 < volume.real K → convexPackDensity 𝕋 toSet K ≤ M

/-- Definitional unfolding of `MeasureTheory.IsConvexFrostman`. -/
lemma isConvexFrostman_def (𝕋 : Finset ι) (toSet : ι → Set E) (C : Set E) (M : ℝ) :
    IsConvexFrostman 𝕋 toSet C M =
      (Convex ℝ C ∧ unionTubeSet 𝕋 toSet ⊆ C ∧ 0 ≤ M ∧
        ∀ K : Set E, K ⊆ C → Convex ℝ K → 0 < volume.real K →
          convexPackDensity 𝕋 toSet K ≤ M) := rfl

@[simp, grind =]
lemma isConvexFrostman_iff {𝕋 : Finset ι} {toSet : ι → Set E} {C : Set E} {M : ℝ} :
    IsConvexFrostman 𝕋 toSet C M ↔
      Convex ℝ C ∧ unionTubeSet 𝕋 toSet ⊆ C ∧ 0 ≤ M ∧
        ∀ K : Set E, K ⊆ C → Convex ℝ K → 0 < volume.real K →
          convexPackDensity 𝕋 toSet K ≤ M := Iff.rfl

variable [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The set of admissible convex packing densities is nonempty (witnessed by the closed unit
ball). -/
theorem nonempty_convexPackDensity (𝕋 : Finset ι) (toSet : ι → Set E) :
    {d : ℝ | ∃ K : Set E, Convex ℝ K ∧ 0 < volume.real K ∧
      d = convexPackDensity 𝕋 toSet K}.Nonempty := by
  have hpos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos (volume : Measure E) 0 zero_lt_one).ne'
      (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  exact ⟨convexPackDensity 𝕋 toSet (Metric.closedBall 0 1), Metric.closedBall 0 1,
    convex_closedBall 0 1, hpos, rfl⟩

/-- `MeasureTheory.maxConvexDensity` is always nonnegative. -/
lemma maxConvexDensity_nonneg (𝕋 : Finset ι) (toSet : ι → Set E) :
    0 ≤ maxConvexDensity 𝕋 toSet := by
  obtain ⟨_, K, hK, hvol, rfl⟩ := nonempty_convexPackDensity 𝕋 toSet
  exact (convexPackDensity_nonneg 𝕋 toSet K).trans (convexPackDensity_le_maxConvexDensity hK hvol)

/-- `MeasureTheory.maxConvexDensity` is bounded above by `𝕋.card`. -/
theorem maxConvexDensity_le_card (𝕋 : Finset ι) (toSet : ι → Set E) :
    maxConvexDensity 𝕋 toSet ≤ (𝕋.card : ℝ) :=
  csSup_le (nonempty_convexPackDensity 𝕋 toSet)
    (by rintro _ ⟨K, _, _, rfl⟩; exact convexPackDensity_le_card 𝕋 toSet K)

/-- `MeasureTheory.maxConvexDensity` is monotone under `Finset` inclusion. -/
theorem maxConvexDensity_mono_subset {𝕋₁ 𝕋₂ : Finset ι} (h : 𝕋₁ ⊆ 𝕋₂) (toSet : ι → Set E) :
    maxConvexDensity 𝕋₁ toSet ≤ maxConvexDensity 𝕋₂ toSet := by
  refine csSup_le (nonempty_convexPackDensity 𝕋₁ toSet) ?_
  rintro _ ⟨K, hK, hvol, rfl⟩
  have hdens : convexPackDensity 𝕋₁ toSet K ≤ convexPackDensity 𝕋₂ toSet K := by
    rw [convexPackDensity_def, convexPackDensity_def]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) _) hvol.le
  exact hdens.trans (convexPackDensity_le_maxConvexDensity hK hvol)

/-- A convex Frostman bound on a convex container `C` implies `maxConvexDensity 𝕋 toSet ≤ M`. -/
theorem IsConvexFrostman.maxConvexDensity_le {𝕋 : Finset ι} {toSet : ι → Set E} {C : Set E}
    {M : ℝ} (h : IsConvexFrostman 𝕋 toSet C M) : maxConvexDensity 𝕋 toSet ≤ M := by
  obtain ⟨hC, hunion, hM, hbound⟩ := h
  refine csSup_le (nonempty_convexPackDensity 𝕋 toSet) ?_
  rintro _ ⟨K, hK, hvol, rfl⟩
  have hKfin : volume K ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hvol).2.ne
  let K' := K ∩ C
  have hK'fin : volume K' < ⊤ := (measure_mono Set.inter_subset_left).trans_lt hKfin.lt_top
  have hsub_ind : ∀ T ∈ 𝕋,
      Set.indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T =
        Set.indicator {T | toSet T ⊆ K'} (fun T ↦ volume.real (toSet T)) T := fun T hT ↦ by
    have hiff : toSet T ⊆ K ↔ toSet T ⊆ K' := ⟨fun hTK ↦ Set.subset_inter hTK
      ((subset_unionTubeSet hT).trans hunion), fun hTK' ↦ hTK'.trans Set.inter_subset_left⟩
    by_cases hTK : toSet T ⊆ K
    · rw [Set.indicator_of_mem hTK, Set.indicator_of_mem (hiff.mp hTK)]
    · rw [Set.indicator_of_notMem hTK, Set.indicator_of_notMem (hiff.not.mp hTK)]
  rcases le_or_gt (volume.real K') 0 with hK'0 | hK'pos
  · have hK'eq : volume K' = 0 := by
      have hr : volume.real K' = 0 := le_antisymm hK'0 measureReal_nonneg
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr; exact hr.resolve_right hK'fin.ne
    have hsum0 :
        ∑ T ∈ 𝕋, Set.indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_; rw [hsub_ind T hT]
      by_cases hTK' : toSet T ⊆ K'
      · rw [Set.indicator_of_mem hTK']
        simp [Measure.real, le_antisymm ((measure_mono hTK').trans_eq hK'eq) bot_le]
      · rw [Set.indicator_of_notMem hTK']
    rw [convexPackDensity_def, hsum0, zero_div]; exact hM
  · have hK'bound := hbound K' Set.inter_subset_right (hK.inter hC) hK'pos
    rw [convexPackDensity_def, div_le_iff₀ hK'pos] at hK'bound
    rw [convexPackDensity_def, div_le_iff₀ hvol, Finset.sum_congr rfl hsub_ind]
    exact hK'bound.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono Set.inter_subset_left hKfin) hM)

/-- Every finite family satisfies `IsConvexFrostman` on `Set.univ` with constant
`maxConvexDensity`. -/
theorem isConvexFrostman_univ_maxConvexDensity (𝕋 : Finset ι) (toSet : ι → Set E) :
    IsConvexFrostman 𝕋 toSet Set.univ (maxConvexDensity 𝕋 toSet) :=
  ⟨convex_univ, Set.subset_univ _, maxConvexDensity_nonneg 𝕋 toSet,
    fun _ _ hK hvol ↦ convexPackDensity_le_maxConvexDensity hK hvol⟩

/-- `IsConvexFrostman 𝕋 toSet Set.univ M` holds iff `maxConvexDensity 𝕋 toSet ≤ M`. -/
theorem isConvexFrostman_univ_iff_maxConvexDensity_le (𝕋 : Finset ι) (toSet : ι → Set E) (M : ℝ) :
    IsConvexFrostman 𝕋 toSet Set.univ M ↔ maxConvexDensity 𝕋 toSet ≤ M :=
  ⟨fun h ↦ h.maxConvexDensity_le, fun hM ↦
    ⟨convex_univ, Set.subset_univ _, (maxConvexDensity_nonneg 𝕋 toSet).trans hM,
      fun _ _ hK hvol ↦ (convexPackDensity_le_maxConvexDensity hK hvol).trans hM⟩⟩

end MaxConvexDensity

/-! ### 2. Affine and linear-isometric invariance -/

section ScaleInvarianceHelpers

private lemma convexPackDensity_image_of_scale {ι E F : Type*} [MeasureSpace E] [MeasureSpace F]
    (𝕋 : Finset ι) (toSet : ι → Set E) (K : Set E) (e : E ≃ F) {c : ℝ} (hc : 0 < c)
    (hvol : ∀ s : Set E, volume.real (e '' s) = c * volume.real s) :
    convexPackDensity 𝕋 (fun T ↦ e '' toSet T) (e '' K) = convexPackDensity 𝕋 toSet K := by
  simp only [convexPackDensity_def]
  have hsub (T : ι) : e '' toSet T ⊆ e '' K ↔ toSet T ⊆ K := Set.image_subset_image_iff e.injective
  have hnum : (∑ T ∈ 𝕋, Set.indicator {T | e '' toSet T ⊆ e '' K}
      (fun T ↦ volume.real (e '' toSet T)) T) =
      c * ∑ T ∈ 𝕋, Set.indicator {T | toSet T ⊆ K} (fun T ↦ volume.real (toSet T)) T := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hTK : toSet T ⊆ K
    · rw [Set.indicator_of_mem ((hsub T).mpr hTK), Set.indicator_of_mem hTK, hvol]
    · rw [Set.indicator_of_notMem ((hsub T).not.mpr hTK), Set.indicator_of_notMem hTK, mul_zero]
  rw [hnum, hvol, mul_div_mul_left _ _ hc.ne']

private lemma maxConvexDensity_image_of_scale {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
    (𝕋 : Finset ι) (toSet : ι → Set E) (e : E ≃ F) {c : ℝ} (hc : 0 < c)
    (hvol : ∀ s : Set E, volume.real (e '' s) = c * volume.real s)
    (hconv : ∀ K : Set E, Convex ℝ K → Convex ℝ (e '' K))
    (hconv_symm : ∀ K : Set F, Convex ℝ K → Convex ℝ (e.symm '' K)) :
    maxConvexDensity 𝕋 (fun T ↦ e '' toSet T) = maxConvexDensity 𝕋 toSet := by
  have hvol_symm (s : Set F) : volume.real (e.symm '' s) = c⁻¹ * volume.real s := by
    have he : e '' (e.symm '' s) = s := by ext y; simp
    have h1 := hvol (e.symm '' s); rw [he] at h1; rw [h1, inv_mul_cancel_left₀ hc.ne']
  rw [maxConvexDensity_def, maxConvexDensity_def]; congr 1; ext d; constructor
  · rintro ⟨K, hK, hv, rfl⟩
    have hv' : 0 < volume.real (e.symm '' K) := by rw [hvol_symm]; exact mul_pos (inv_pos.mpr hc) hv
    refine ⟨e.symm '' K, hconv_symm K hK, hv', ?_⟩
    have he : e '' (e.symm '' K) = K := by ext y; simp
    conv_lhs => rw [← he]
    exact convexPackDensity_image_of_scale 𝕋 toSet (e.symm '' K) e hc hvol
  · rintro ⟨K, hK, hv, rfl⟩
    exact ⟨e '' K, hconv K hK, hvol K ▸ mul_pos hc hv,
      (convexPackDensity_image_of_scale 𝕋 toSet K e hc hvol).symm⟩

private lemma typicalMultiplicity_image_of_scale {ι E F : Type*} [MeasureSpace E] [MeasureSpace F]
    (𝕋 : Finset ι) (toSet : ι → Set E) (e : E ≃ F) {c : ℝ} (hc : 0 < c)
    (hvol : ∀ s : Set E, volume.real (e '' s) = c * volume.real s) :
    typicalMultiplicity 𝕋 (fun T ↦ e '' toSet T) = typicalMultiplicity 𝕋 toSet := by
  rw [typicalMultiplicity_def, typicalMultiplicity_def]
  have hunion : unionTubeSet 𝕋 (fun T ↦ e '' toSet T) = e '' unionTubeSet 𝕋 toSet := by
    ext y; simp only [mem_unionTubeSet_iff, Set.mem_image]
    exact ⟨fun ⟨T, hT, x, hx, hxy⟩ ↦ ⟨x, ⟨T, hT, hx⟩, hxy⟩,
      fun ⟨x, ⟨T, hT, hx⟩, hxy⟩ ↦ ⟨T, hT, x, hx, hxy⟩⟩
  have hnum : (∑ T ∈ 𝕋, volume.real (e '' toSet T)) = c * ∑ T ∈ 𝕋, volume.real (toSet T) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ ↦ hvol (toSet T)
  rw [hunion, hnum, hvol, mul_div_mul_left _ _ hc.ne']

end ScaleInvarianceHelpers

section AffineInvariance

private lemma abs_det_affineEquiv_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) : 0 < |LinearMap.det e.linear.toLinearMap| :=
  abs_pos.mpr (LinearEquiv.isUnit_det' e.linear).ne_zero

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

private lemma measureReal_image_affineEquiv (e : E ≃ᵃ[ℝ] E) (s : Set E) :
    volume.real (e '' s) = |LinearMap.det e.linear.toLinearMap| * volume.real s := by
  have hpt (x : E) : e x = e.linear x + e 0 := by
    simpa [vadd_eq_add, add_comm] using e.map_vadd (0 : E) x
  have himg : e '' s = (fun y ↦ -(e 0) + y) ⁻¹' ((e.linear : E →ₗ[ℝ] E) '' s) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, LinearEquiv.coe_coe]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩⟩
    · rw [← hxy, hpt x]; abel
    · rw [hpt x, hxy]; abel
  have hm : volume (e '' s) = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| * volume s := by
    rw [himg, measure_preimage_add, Measure.addHaar_image_linearMap]
  simp [Measure.real, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Convex packing density is invariant under arbitrary affine automorphisms `e : E ≃ᵃ[ℝ] E`. -/
theorem convexPackDensity_image_affineEquiv (𝕋 : Finset ι) (toSet : ι → Set E) (K : Set E)
    (e : E ≃ᵃ[ℝ] E) :
    convexPackDensity 𝕋 (fun T ↦ e '' toSet T) (e '' K) = convexPackDensity 𝕋 toSet K :=
  convexPackDensity_image_of_scale 𝕋 toSet K e.toEquiv (abs_det_affineEquiv_pos e)
    (measureReal_image_affineEquiv e)

/-- Maximum convex packing density is invariant under arbitrary affine automorphisms
`e : E ≃ᵃ[ℝ] E`. -/
theorem maxConvexDensity_image_affineEquiv (𝕋 : Finset ι) (toSet : ι → Set E) (e : E ≃ᵃ[ℝ] E) :
    maxConvexDensity 𝕋 (fun T ↦ e '' toSet T) = maxConvexDensity 𝕋 toSet :=
  maxConvexDensity_image_of_scale 𝕋 toSet e.toEquiv (abs_det_affineEquiv_pos e)
    (measureReal_image_affineEquiv e) (fun _ hK ↦ hK.affine_image e.toAffineMap)
    (fun _ hK ↦ hK.affine_image e.symm.toAffineMap)

/-- Typical multiplicity is invariant under arbitrary affine automorphisms `e : E ≃ᵃ[ℝ] E`. -/
theorem typicalMultiplicity_image_affineEquiv (𝕋 : Finset ι) (toSet : ι → Set E)
    (e : E ≃ᵃ[ℝ] E) :
    typicalMultiplicity 𝕋 (fun T ↦ e '' toSet T) = typicalMultiplicity 𝕋 toSet :=
  typicalMultiplicity_image_of_scale 𝕋 toSet e.toEquiv (abs_det_affineEquiv_pos e)
    (measureReal_image_affineEquiv e)

end AffineInvariance

section LinearIsometryInvariance

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private lemma measureReal_image_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (s : Set E) :
    volume.real (U '' s) = 1 * volume.real s := by
  rw [one_mul, Measure.real, LinearIsometryEquiv.image_eq_preimage_symm,
    U.symm.measurePreserving.measure_preimage_emb U.symm.toHomeomorph.measurableEmbedding,
    ← Measure.real]

/-- Convex packing density is invariant under linear isometry equivalences `U : E ≃ₗᵢ[ℝ] F`. -/
theorem convexPackDensity_image_linearIsometryEquiv (𝕋 : Finset ι) (toSet : ι → Set E) (K : Set E)
    (U : E ≃ₗᵢ[ℝ] F) :
    convexPackDensity 𝕋 (fun T ↦ U '' toSet T) (U '' K) = convexPackDensity 𝕋 toSet K :=
  convexPackDensity_image_of_scale 𝕋 toSet K U.toEquiv one_pos
    (measureReal_image_linearIsometryEquiv U)

/-- Maximum convex packing density is invariant under linear isometry equivalences
`U : E ≃ₗᵢ[ℝ] F`. -/
theorem maxConvexDensity_image_linearIsometryEquiv (𝕋 : Finset ι) (toSet : ι → Set E)
    (U : E ≃ₗᵢ[ℝ] F) :
    maxConvexDensity 𝕋 (fun T ↦ U '' toSet T) = maxConvexDensity 𝕋 toSet :=
  maxConvexDensity_image_of_scale 𝕋 toSet U.toEquiv one_pos
    (measureReal_image_linearIsometryEquiv U) (fun _ hK ↦ hK.linear_image U.toLinearMap)
    (fun _ hK ↦ hK.linear_image U.symm.toLinearMap)

/-- Typical multiplicity is invariant under linear isometry equivalences `U : E ≃ₗᵢ[ℝ] F`. -/
theorem typicalMultiplicity_image_linearIsometryEquiv (𝕋 : Finset ι) (toSet : ι → Set E)
    (U : E ≃ₗᵢ[ℝ] F) :
    typicalMultiplicity 𝕋 (fun T ↦ U '' toSet T) = typicalMultiplicity 𝕋 toSet :=
  typicalMultiplicity_image_of_scale 𝕋 toSet U.toEquiv one_pos
    (measureReal_image_linearIsometryEquiv U)

end LinearIsometryInvariance

/-! ### 3. Convex-Wolff property, Kakeya volume conjecture, and 3-dimensional witness -/

section ConvexWolffKakeya

/-- The **convex-Wolff Kakeya property** in dimension `n`: for every `ε > 0` there exists `C > 0`
such that every finite collection `𝕋` of unit-length `δ`-tubes (`0 < δ ≤ 1`) in `ℝ^n` satisfies
`typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε) * maxConvexDensity 𝕋 toSet`.
This holds for `n ≤ 3` (Wang–Zahl for `n = 3`) and fails for `n ≥ 4`. -/
def HasConvexWolffKakeyaAt (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ 𝕋 : Finset (EuclideanTube n),
        (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
        typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
          C * δ ^ (-ε) * maxConvexDensity 𝕋 EuclideanTube.toSet

/-- Definitional unfolding of `MeasureTheory.HasConvexWolffKakeyaAt`. -/
lemma hasConvexWolffKakeyaAt_def (n : ℕ) :
    HasConvexWolffKakeyaAt n =
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ 𝕋 : Finset (EuclideanTube n),
            (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
            typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
              C * δ ^ (-ε) * maxConvexDensity 𝕋 EuclideanTube.toSet) := rfl

@[simp, grind =]
lemma hasConvexWolffKakeyaAt_iff {n : ℕ} :
    HasConvexWolffKakeyaAt n ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ 𝕋 : Finset (EuclideanTube n),
            (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
            typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
              C * δ ^ (-ε) * maxConvexDensity 𝕋 EuclideanTube.toSet := Iff.rfl

/-- Equivalence between `MeasureTheory.HasConvexWolffKakeyaAt n` and the universal
`MeasureTheory.IsConvexFrostman` formulation. -/
theorem hasConvexWolffKakeyaAt_iff_isConvexFrostman (n : ℕ) :
    HasConvexWolffKakeyaAt n ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ 𝕋 : Finset (EuclideanTube n),
            (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
            ∀ S : Set (EuclideanSpace ℝ (Fin n)), ∀ M : ℝ,
              IsConvexFrostman 𝕋 EuclideanTube.toSet S M →
              typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε) * M := by
  constructor
  · intro h ε hε; obtain ⟨C, hC, hbound⟩ := h ε hε
    exact ⟨C, hC, fun δ hδ hδ1 𝕋 h𝕋 S M hF ↦ (hbound δ hδ hδ1 𝕋 h𝕋).trans
      (mul_le_mul_of_nonneg_left hF.maxConvexDensity_le
        (mul_nonneg hC.le (Real.rpow_nonneg hδ.le _)))⟩
  · intro h ε hε; obtain ⟨C, hC, hbound⟩ := h ε hε
    exact ⟨C, hC, fun δ hδ hδ1 𝕋 h𝕋 ↦ hbound δ hδ hδ1 𝕋 h𝕋 Set.univ
      (maxConvexDensity 𝕋 EuclideanTube.toSet)
      (isConvexFrostman_univ_maxConvexDensity 𝕋 EuclideanTube.toSet)⟩

/-- Applying `MeasureTheory.HasConvexWolffKakeyaAt n` to a finite family of unit-length `δ`-tubes
whose maximum convex packing density is bounded above by `M`. -/
theorem HasConvexWolffKakeyaAt.typicalMultiplicity_le_of_le {n : ℕ}
    (h : HasConvexWolffKakeyaAt n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∀ 𝕋 : Finset (EuclideanTube n),
          (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
          ∀ M : ℝ, maxConvexDensity 𝕋 EuclideanTube.toSet ≤ M →
            typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε) * M := by
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C, hC, fun δ hδ hδ1 𝕋 h𝕋 M hM ↦ (hbound δ hδ hδ1 𝕋 h𝕋).trans ?_⟩
  exact mul_le_mul_of_nonneg_left hM (mul_nonneg hC.le (Real.rpow_nonneg hδ.le _))

/-- Unconditional 0-dimensional case of `MeasureTheory.HasConvexWolffKakeyaAt`. -/
theorem hasConvexWolffKakeyaAt_zero : HasConvexWolffKakeyaAt 0 := by
  intro ε _
  refine ⟨1, one_pos, fun δ hδ _ 𝕋 _ ↦ ?_⟩
  have h𝕋 : 𝕋 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun T _ ↦ by
    have := T.one_le_dim; omega
  subst h𝕋; simp only [typicalMultiplicity_empty]
  exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hδ.le _)) (maxConvexDensity_nonneg _ _)

private lemma tube_one_subset_slab {T : EuclideanTube 1} (hlen : T.length = 1) :
    T.toSet ⊆ {x : EuclideanSpace ℝ (Fin 1) |
      ((⌊T.center 0 - 1 / 2⌋ : ℤ) : ℝ) ≤ x 0 ∧
        x 0 ≤ ((⌊T.center 0 - 1 / 2⌋ : ℤ) : ℝ) + 2} := by
  intro x hx; rw [EuclideanTube.mem_toSet_iff] at hx
  have hdir_sq : T.dir 0 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) T.norm_dir
    simpa only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, one_pow,
      Real.sq_sqrt (sq_nonneg _)] using h
  have hdir_abs : |T.dir 0| = 1 := by rw [← Real.sqrt_sq_eq_abs, hdir_sq, Real.sqrt_one]
  have hinner : |⟪x - T.center, T.dir⟫_ℝ| = |x 0 - T.center 0| := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, abs_mul, hdir_abs, one_mul]
  have habs : |x 0 - T.center 0| ≤ 1 / 2 := by rw [← hinner, ← hlen]; exact hx.2
  rw [abs_le] at habs
  exact ⟨by linarith [Int.floor_le (T.center 0 - 1 / 2)],
    by linarith [Int.lt_floor_add_one (T.center 0 - 1 / 2)]⟩

private lemma slab_one_convex (k : ℤ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | (k : ℝ) ≤ x 0 ∧ x 0 ≤ (k : ℝ) + 2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have hk0 : a * (k : ℝ) + b * (k : ℝ) = k := by rw [← add_mul, hab, one_mul]
  have hk2 : a * ((k : ℝ) + 2) + b * ((k : ℝ) + 2) = (k : ℝ) + 2 := by
    rw [← add_mul, hab, one_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb],
    by linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]⟩

private lemma slab_one_volume_real (k : ℤ) :
    volume.real {x : EuclideanSpace ℝ (Fin 1) | (k : ℝ) ≤ x 0 ∧ x 0 ≤ (k : ℝ) + 2} = 2 := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | (k : ℝ) ≤ x 0 ∧ x 0 ≤ (k : ℝ) + 2}
  have hpre : S = (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (k : ℝ) ((k : ℝ) + 2)) := by
    ext x; simp [S, Pi.le_def]
  have hv : volume S = ENNReal.ofReal 2 := by
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc]
    norm_num
  simp [S, Measure.real, hv]

private lemma even_odd_slab_sum_le {U : Set (EuclideanSpace ℝ (Fin 1))} (hU_meas : MeasurableSet U)
    (hU_fin : volume U ≠ ⊤) (S : Finset ℤ) (r : ℤ) :
    ∑ k ∈ S.filter (fun k ↦ k % 2 = r),
      volume.real (U ∩ {x : EuclideanSpace ℝ (Fin 1) | (k : ℝ) ≤ x 0 ∧ x 0 ≤ (k : ℝ) + 2}) ≤
      volume.real U := by
  let slab (k : ℤ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | (k : ℝ) ≤ x 0 ∧ x 0 ≤ (k : ℝ) + 2}
  let oslab (k : ℤ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | (k : ℝ) < x 0 ∧ x 0 < (k : ℝ) + 2}
  have hoslab_meas (k : ℤ) : MeasurableSet (oslab k) :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet.inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
  have hnull (k : ℤ) : volume (slab k \ oslab k) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_singleton (WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ))))
        (measure_singleton (WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 2))))
    simp only [slab, oslab, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt, Set.mem_union,
      Set.mem_singleton_iff] at hx ⊢
    rcases eq_or_lt_of_le hx.1.1 with hk | hgt
    · left; ext i; fin_cases i; exact hk.symm
    · right; ext i; fin_cases i; exact le_antisymm hx.1.2 (hx.2 hgt)
  have heq (k : ℤ) : volume (U ∩ slab k) = volume (U ∩ oslab k) := by
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right U
      fun x ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩))
    have hsub : U ∩ slab k ⊆ (U ∩ oslab k) ∪ (slab k \ oslab k) := fun x ⟨hxU, hxs⟩ ↦
      if hxo : x ∈ oslab k then Or.inl ⟨hxU, hxo⟩ else Or.inr ⟨hxs, hxo⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull k, add_zero]))
  have hdisj : Set.Pairwise (S.filter (fun k ↦ k % 2 = r) : Set ℤ)
      (fun k₁ k₂ ↦ Disjoint (U ∩ oslab k₁) (U ∩ oslab k₂)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    rw [Set.disjoint_left]; intro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
    have hmod : k₁ % 2 = k₂ % 2 := hk₁.2.trans hk₂.2.symm
    have hk₁_lt : k₁ < k₂ + 2 := by exact_mod_cast hx₁.1.trans hx₂.2
    have hk₂_lt : k₂ < k₁ + 2 := by exact_mod_cast hx₂.1.trans hx₁.2
    omega
  have hsum : ∑ k ∈ S.filter (fun k ↦ k % 2 = r), volume (U ∩ slab k) ≤ volume U := by
    rw [Finset.sum_congr rfl fun k _ ↦ heq k,
      ← measure_biUnion_finset hdisj fun k _ ↦ hU_meas.inter (hoslab_meas k)]
    exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
  have hto := ENNReal.toReal_mono hU_fin hsum
  rwa [ENNReal.toReal_sum fun k _ ↦ ne_top_of_le_ne_top hU_fin (measure_mono Set.inter_subset_left)]
    at hto

/-- Unconditional 1-dimensional case of `MeasureTheory.HasConvexWolffKakeyaAt`. -/
theorem hasConvexWolffKakeyaAt_one : HasConvexWolffKakeyaAt 1 := by
  classical
  intro ε hε
  refine ⟨4, by norm_num, fun δ hδ hδ1 𝕋 h𝕋 ↦ ?_⟩
  rcases 𝕋.eq_empty_or_nonempty with rfl | h𝕋ne
  · simp only [typicalMultiplicity_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hδ.le _))
      (maxConvexDensity_nonneg _ _)
  · let k (T : EuclideanTube 1) : ℤ := ⌊T.center 0 - 1 / 2⌋
    let slab (m : ℤ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | (m : ℝ) ≤ x 0 ∧ x 0 ≤ (m : ℝ) + 2}
    let S : Finset ℤ := 𝕋.image k
    let U : Set (EuclideanSpace ℝ (Fin 1)) := unionTubeSet 𝕋 EuclideanTube.toSet
    have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion 𝕋 fun T _ ↦ T.measurableSet_toSet
    have hU_fin : volume U ≠ ⊤ := ((measure_biUnion_finset_le 𝕋 EuclideanTube.toSet).trans_lt
      (ENNReal.sum_lt_top.mpr fun T _ ↦ T.volume_toSet_lt_top)).ne
    have hU_pos : 0 < volume.real U := by
      rcases h𝕋ne with ⟨T₀, hT₀⟩
      exact ENNReal.toReal_pos (lt_of_lt_of_le T₀.volume_toSet_pos
        (measure_mono (subset_unionTubeSet hT₀))).ne' hU_fin
    have hslab_ge : ∀ m ∈ S, (1 : ℝ) ≤ volume.real (U ∩ slab m) := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨T, hT, rfl⟩
      rw [← show volume.real T.toSet = 1 by rw [T.volume_real_toSet_one, (h𝕋 T hT).2]]
      exact measureReal_mono (Set.subset_inter (subset_unionTubeSet hT)
        (tube_one_subset_slab (h𝕋 T hT).2))
        (ne_top_of_le_ne_top hU_fin (measure_mono Set.inter_subset_left))
    have hS_le : (S.card : ℝ) ≤ 2 * volume.real U := by
      have hcard_le : (S.card : ℝ) ≤ ((S.filter (fun m ↦ m % 2 = 0)).card : ℝ) +
          ((S.filter (fun m ↦ m % 2 = 1)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card fun m hm ↦ by
          simp only [Finset.mem_union, Finset.mem_filter]
          exact (Int.emod_two_eq_zero_or_one m).elim (fun h ↦ Or.inl ⟨hm, h⟩)
            (fun h ↦ Or.inr ⟨hm, h⟩)).trans (Finset.card_union_le _ _)
      have hparity (r : ℤ) : ((S.filter (fun m ↦ m % 2 = r)).card : ℝ) ≤ volume.real U := by
        rw [show ((S.filter (fun m ↦ m % 2 = r)).card : ℝ) =
            ∑ _m ∈ S.filter (fun m ↦ m % 2 = r), (1 : ℝ) by simp]
        exact (Finset.sum_le_sum fun m hm ↦ hslab_ge m (Finset.filter_subset _ _ hm)).trans
          (even_odd_slab_sum_le hU_meas hU_fin S r)
      linarith [hparity 0, hparity 1]
    have hsum_le : ∑ T ∈ 𝕋, volume.real T.toSet ≤
        (S.card : ℝ) * (2 * maxConvexDensity 𝕋 EuclideanTube.toSet) := by
      have hcov : ∑ T ∈ 𝕋, volume.real T.toSet ≤ ∑ m ∈ S, ∑ T ∈ 𝕋,
          Set.indicator {T | T.toSet ⊆ slab m} (fun T ↦ volume.real T.toSet) T := by
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun T hT ↦ ?_
        have hsing := Finset.single_le_sum (f := fun m ↦
          Set.indicator {T | T.toSet ⊆ slab m} (fun T ↦ volume.real T.toSet) T)
          (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) _)
          (Finset.mem_image_of_mem k hT)
        rwa [Set.indicator_of_mem (tube_one_subset_slab (h𝕋 T hT).2)] at hsing
      refine hcov.trans ((Finset.sum_le_card_nsmul S _
          (2 * maxConvexDensity 𝕋 EuclideanTube.toSet) fun m _ ↦ ?_).trans_eq (nsmul_eq_mul _ _))
      have hdens := convexPackDensity_le_maxConvexDensity (𝕋 := 𝕋) (toSet := EuclideanTube.toSet)
        (slab_one_convex m) (by rw [slab_one_volume_real m]; norm_num)
      rw [convexPackDensity_def, slab_one_volume_real m, div_le_iff₀ (by norm_num)] at hdens
      linarith
    have hmult : typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
        4 * maxConvexDensity 𝕋 EuclideanTube.toSet := by
      rw [typicalMultiplicity_def, div_le_iff₀ hU_pos]
      calc ∑ T ∈ 𝕋, volume.real T.toSet
          ≤ (S.card : ℝ) * (2 * maxConvexDensity 𝕋 EuclideanTube.toSet) := hsum_le
        _ ≤ (2 * volume.real U) * (2 * maxConvexDensity 𝕋 EuclideanTube.toSet) :=
            mul_le_mul_of_nonneg_right hS_le
              (mul_nonneg (by norm_num) (maxConvexDensity_nonneg _ _))
        _ = 4 * maxConvexDensity 𝕋 EuclideanTube.toSet * volume.real U := by ring
    have hrpow : (1 : ℝ) ≤ δ ^ (-ε) := by
      rw [Real.rpow_neg hδ.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ _)]
      exact Real.rpow_le_one hδ.le hδ1 hε.le
    calc typicalMultiplicity 𝕋 EuclideanTube.toSet
        ≤ 4 * maxConvexDensity 𝕋 EuclideanTube.toSet := hmult
      _ = 4 * 1 * maxConvexDensity 𝕋 EuclideanTube.toSet := by ring
      _ ≤ 4 * δ ^ (-ε) * maxConvexDensity 𝕋 EuclideanTube.toSet := by
          gcongr; exact maxConvexDensity_nonneg _ _

end ConvexWolffKakeya

section Conjecture

/-- The **Kakeya Volume Conjecture** in dimension `n`: for every `ε > 0` and `c₀ > 0`, there
exists `c > 0` such that every finite collection `𝕋` of unit-length `δ`-tubes (`0 < δ ≤ 1`) in
`ℝ^n` whose directions are projectively `δ`-separated (`δ ≤ Metric.dirSine T₁.dir T₂.dir` for
distinct `T₁, T₂ ∈ 𝕋`) and whose cardinality satisfies `c₀ * δ ^ (-((n : ℝ) - 1)) ≤ 𝕋.card` obeys
`c * δ ^ ε ≤ volume.real (unionTubeSet 𝕋 EuclideanTube.toSet)`. -/
def KakeyaVolumeConjectureAt (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ 𝕋 : Finset (EuclideanTube n),
        (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
        (𝕋 : Set (EuclideanTube n)).Pairwise
          (fun T₁ T₂ ↦ δ ≤ Metric.dirSine T₁.dir T₂.dir) →
        c₀ * δ ^ (-((n : ℝ) - 1)) ≤ (𝕋.card : ℝ) →
        c * δ ^ ε ≤ volume.real (unionTubeSet 𝕋 EuclideanTube.toSet)

/-- Definitional unfolding of `MeasureTheory.KakeyaVolumeConjectureAt`. -/
lemma kakeyaVolumeConjectureAt_def (n : ℕ) :
    KakeyaVolumeConjectureAt n =
      (∀ ε : ℝ, 0 < ε → ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ 𝕋 : Finset (EuclideanTube n),
            (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
            (𝕋 : Set (EuclideanTube n)).Pairwise
              (fun T₁ T₂ ↦ δ ≤ Metric.dirSine T₁.dir T₂.dir) →
            c₀ * δ ^ (-((n : ℝ) - 1)) ≤ (𝕋.card : ℝ) →
            c * δ ^ ε ≤ volume.real (unionTubeSet 𝕋 EuclideanTube.toSet)) := rfl

@[simp, grind =]
lemma kakeyaVolumeConjectureAt_iff {n : ℕ} :
    KakeyaVolumeConjectureAt n ↔
      ∀ ε : ℝ, 0 < ε → ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ 𝕋 : Finset (EuclideanTube n),
            (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
            (𝕋 : Set (EuclideanTube n)).Pairwise
              (fun T₁ T₂ ↦ δ ≤ Metric.dirSine T₁.dir T₂.dir) →
            c₀ * δ ^ (-((n : ℝ) - 1)) ≤ (𝕋.card : ℝ) →
            c * δ ^ ε ≤ volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) := Iff.rfl

/-- The global **Kakeya Volume Conjecture** across all dimensions `n : ℕ`. -/
def KakeyaVolumeConjecture : Prop := ∀ n : ℕ, KakeyaVolumeConjectureAt n

/-- Definitional unfolding of `MeasureTheory.KakeyaVolumeConjecture`. -/
lemma kakeyaVolumeConjecture_def :
    KakeyaVolumeConjecture = ∀ n : ℕ, KakeyaVolumeConjectureAt n := rfl

@[simp, grind =]
lemma kakeyaVolumeConjecture_iff :
    KakeyaVolumeConjecture ↔ ∀ n : ℕ, KakeyaVolumeConjectureAt n := Iff.rfl

/-- Unconditional 0-dimensional case of `MeasureTheory.KakeyaVolumeConjectureAt` (no tube exists in
dimension `0`, contradicting `c₀ * δ ^ 1 ≤ 0`). -/
theorem kakeyaVolumeConjectureAt_zero : KakeyaVolumeConjectureAt 0 := by
  intro ε _ c₀ hc₀
  refine ⟨1, one_pos, fun δ hδ _ 𝕋 _ _ hcard ↦ ?_⟩
  have h𝕋 : 𝕋 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun T _ ↦ by
    have := T.one_le_dim; omega
  subst h𝕋
  simp only [Finset.card_empty, Nat.cast_zero] at hcard
  linarith [mul_pos hc₀ (Real.rpow_pos_of_pos hδ (-((0 : ℝ) - 1)))]

/-- Unconditional 1-dimensional case of `MeasureTheory.KakeyaVolumeConjectureAt` (`c = 1`). -/
theorem kakeyaVolumeConjectureAt_one : KakeyaVolumeConjectureAt 1 := by
  intro ε hε c₀ hc₀
  refine ⟨1, one_pos, fun δ hδ hδ1 𝕋 h𝕋 _ hcard ↦ ?_⟩
  simp only [Nat.cast_one, sub_self, neg_zero, Real.rpow_zero, mul_one] at hcard
  obtain ⟨T₀, hT₀⟩ := Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (hc₀.trans_le hcard))
  have hT₀_vol : volume.real T₀.toSet = 1 := by rw [T₀.volume_real_toSet_one, (h𝕋 T₀ hT₀).2]
  have hunion_fin : volume (unionTubeSet 𝕋 EuclideanTube.toSet) ≠ ⊤ :=
    ((measure_biUnion_finset_le 𝕋 EuclideanTube.toSet).trans_lt
      (ENNReal.sum_lt_top.mpr fun T _ ↦ T.volume_toSet_lt_top)).ne
  have h1_le : 1 ≤ volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) := by
    rw [← hT₀_vol]
    exact measureReal_mono (subset_unionTubeSet hT₀) hunion_fin
  linarith [Real.rpow_le_one hδ.le hδ1 hε.le]

end Conjecture

section Witness

/-- Non-degenerate 3-dimensional witness family of three orthogonal tubes of radius `1 / 4` and
length `1` centered at the origin along the standard basis vectors in `ℝ^3`. -/
noncomputable def stdBasisTube3 (i : Fin 3) : EuclideanTube 3 where
  center := 0
  dir := EuclideanSpace.single i 1
  radius := 1 / 4
  length := 1
  norm_dir := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 i
  radius_pos := by norm_num
  length_pos := one_pos

/-- `MeasureTheory.stdBasisTube3` is injective on `Fin 3`. -/
lemma stdBasisTube3_injective : Function.Injective stdBasisTube3 := by
  intro i j hij
  have hval := congrArg (fun T : EuclideanTube 3 ↦ T.dir i) hij
  simp only [stdBasisTube3, EuclideanSpace.single, PiLp.single_apply] at hval
  by_contra hne; simp [hne] at hval

/-- Exact 3-dimensional volume of each tube in `MeasureTheory.stdBasisTube3`. -/
theorem volume_real_stdBasisTube3 (i : Fin 3) :
    volume.real (stdBasisTube3 i).toSet = Real.pi / 16 := by
  rw [(stdBasisTube3 i).volume_real_toSet_three]; simp only [stdBasisTube3]; ring

/-- The 3-tube standard-basis witness family has maximum convex packing density at least `1`. -/
theorem one_le_maxConvexDensity_stdBasisTube3 :
    1 ≤ maxConvexDensity (Finset.univ.map ⟨stdBasisTube3, stdBasisTube3_injective⟩)
      EuclideanTube.toSet :=
  one_le_maxConvexDensity
    (Finset.mem_map_of_mem ⟨stdBasisTube3, stdBasisTube3_injective⟩ (Finset.mem_univ (0 : Fin 3)))
    (stdBasisTube3 0).convex_toSet (stdBasisTube3 0).volume_real_toSet_pos

/-- The 3-tube standard-basis witness family has typical multiplicity at least `1`. -/
theorem one_le_typicalMultiplicity_stdBasisTube3 :
    1 ≤ typicalMultiplicity (Finset.univ.map ⟨stdBasisTube3, stdBasisTube3_injective⟩)
      EuclideanTube.toSet :=
  one_le_typicalMultiplicity ⟨stdBasisTube3 0,
    Finset.mem_map_of_mem ⟨stdBasisTube3, stdBasisTube3_injective⟩ (Finset.mem_univ (0 : Fin 3))⟩
    fun T _ ↦ T.volume_real_toSet_pos

/-- The 3-tube standard-basis witness family has pairwise projective direction sine at least
`1 / 4` (in fact `1`, as distinct standard basis vectors are orthogonal). -/
theorem pairwise_dirSine_stdBasisTube3 :
    (↑(Finset.univ.map ⟨stdBasisTube3, stdBasisTube3_injective⟩) :
      Set (EuclideanTube 3)).Pairwise
      (fun T₁ T₂ ↦ (1 / 4 : ℝ) ≤ Metric.dirSine T₁.dir T₂.dir) := by
  intro T₁ hT₁ T₂ hT₂ hne
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.coe_univ,
    Set.mem_univ, true_and] at hT₁ hT₂
  rcases hT₁ with ⟨i, rfl⟩; rcases hT₂ with ⟨j, rfl⟩
  have hij : i ≠ j := fun h ↦ hne (congrArg stdBasisTube3 h)
  rw [Metric.dirSine_of_norm_eq_one (stdBasisTube3 i).norm_dir (stdBasisTube3 j).norm_dir]
  simp [stdBasisTube3, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 hij]
  norm_num

end Witness

end MeasureTheory
