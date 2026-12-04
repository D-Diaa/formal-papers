module

public import PaperLib.MeasureTheory.Geometric.TubeBound

import PaperLib.MeasureTheory.Geometric.GraphArea
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Euclidean `k`-Rectifiability and Explicit Bi-Lipschitz Coordinate-Cap Atlas on Unit Spheres

This module formalizes Euclidean `k`-rectifiability with Borel measurable parameter domains and
constructs an explicit, calculus-free bi-Lipschitz coordinate-cap atlas on unit spheres
`Metric.sphere (0 : F) 1` in any finite-dimensional real inner product space `F` with
`1 ≤ Module.finrank ℝ F`.

A subset `S` of a Borel extended metric space `X` is **Euclidean `k`-rectifiable**
(`MeasureTheory.IsEuclideanRectifiable k S`) if `μH[(k : ℝ)] S < ⊤` and `S` is covered up to
`μH[(k : ℝ)]`-measure zero by countably many Lipschitz maps `f n : E n → X` defined on Borel
measurable subsets `E n ⊆ EuclideanSpace ℝ (Fin k)`. In any finite-dimensional real normed space
`V`, Lipschitz extension (`TauCeti.CountablyRectifiable.exists_lipschitzWith_cover`) identifies
`IsEuclideanRectifiable k S` with `μH[(k : ℝ)] S < ⊤ ∧ TauCeti.CountablyRectifiable k S`.

On `Metric.sphere (0 : F) 1` (`d = Module.finrank ℝ F ≥ 1`), using `stdOrthonormalBasis ℝ F`, we
define `2 * d` coordinate caps indexed by `Fin d × Bool` over the closed ball of radius
`r = √(1 - 1 / (4 * d))` in `EuclideanSpace ℝ (Fin (d - 1))`:
- `MeasureTheory.sphereCapProj i` omits the `i`-th basis coordinate and is globally `1`-Lipschitz;
- `MeasureTheory.sphereCapChart i s` reconstructs the `i`-th coordinate as `± √(1 - ‖z‖²)` and is
  `√(4 * d + 1)`-Lipschitz on `closedBall 0 r` by elementary square-root rationalization;
- any two unit vectors `p, q ∈ Metric.sphere (0 : F) 1` within distance `1 / (2 * √d)` lie in a
  single coordinate cap, and in particular the `2 * d` caps cover `Metric.sphere (0 : F) 1`.

Combining this atlas with `MeasureTheory.hausdorffMeasure_graph_prod_le_add_one_mul` and
`MeasureTheory.IsFiniteFedererRectifiable.exists_hausdorffMeasure_cthickening_le` yields countable
and Euclidean `(d - 1)`-rectifiability of `Metric.sphere (0 : F) 1`, linear `(K + 1)` Hausdorff
measure bounds for Lipschitz pushforwards of graphs over subsets of `Metric.sphere (0 : F) 1`, and
`O(δ ^ k)` spherical upper Minkowski content bounds around finitely Federer
`(d - 1 - k)`-rectifiable subsets `Z ⊆ Metric.sphere (0 : F) 1`.

## Main declarations

* `MeasureTheory.IsEuclideanRectifiable`, `MeasureTheory.isEuclideanRectifiable_def`,
  `MeasureTheory.isEuclideanRectifiable_iff`, `MeasureTheory.isEuclideanRectifiable_empty`,
  `MeasureTheory.isEuclideanRectifiable_iff_countablyRectifiable`: Euclidean `k`-rectifiability
  and its characterization on finite-dimensional real normed spaces.
* `MeasureTheory.IsEuclideanRectifiable.mono`, `MeasureTheory.IsEuclideanRectifiable.union`,
  `MeasureTheory.IsEuclideanRectifiable.iUnion_of_hausdorffMeasure_lt_top`,
  `MeasureTheory.IsEuclideanRectifiable.image_lipschitzOnWith`,
  `MeasureTheory.IsEuclideanRectifiable.biLipschitzOn_image_iff`,
  `MeasureTheory.IsEuclideanRectifiable.biLipschitz_image_iff`: closure and invariance properties.
* `MeasureTheory.sphereCapRadius`, `MeasureTheory.sphereCapLipschitz`,
  `MeasureTheory.sphereCapLebesgueNumber`, `MeasureTheory.sphereCapProj`,
  `MeasureTheory.sphereCapChart`: explicit coordinate-cap atlas on `Metric.sphere (0 : F) 1`.
* `MeasureTheory.exists_sphereCapChart_mem_of_dist_le`,
  `MeasureTheory.iUnion_sphereCapChart_closedBall_eq_unitSphere`: simultaneous-cap Lebesgue
  separation property and full sphere covering.
* `MeasureTheory.countablyRectifiable_of_subset_unitSphere`,
  `MeasureTheory.exists_hausdorffMeasure_image_graph_unitSphere_le`,
  `MeasureTheory.exists_hausdorffMeasure_unitSphere_cthickening_le`,
  `MeasureTheory.exists_hausdorffMeasure_unitSphere_infDist_le`: spherical countable rectifiability,
  pushed-forward graph area bound, and spherical upper Minkowski content bounds.
* `MeasureTheory.isEuclideanRectifiable_unitSphere`,
  `MeasureTheory.isEuclideanRectifiable_unitSphere_fin_two`,
  `MeasureTheory.hausdorffMeasure_unitSphere_infDist_singleton_fin_two`,
  `MeasureTheory.not_exists_hausdorffMeasure_unitSphere_infDist_empty_le`: unit-sphere witnesses
  and sharpness of `Z.Nonempty` for `Metric.infDist`.

## Source correspondence

* H. Federer, *Geometric Measure Theory*, Springer, 1996, §§3.2.14–3.2.39.
-/

@[expose] public section

open Function MeasureTheory MeasureTheory.Measure Metric Module Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Euclidean `k`-Rectifiability -/

section EuclideanRectifiable

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A subset `S` of a Borel extended metric space `X` is **Euclidean `k`-rectifiable** if it has
finite `k`-dimensional Hausdorff measure `μH[(k : ℝ)] S < ⊤` and is covered up to `μH[(k : ℝ)]`-null
set by countably many Lipschitz maps defined on Borel measurable subsets of
`EuclideanSpace ℝ (Fin k)`. -/
def IsEuclideanRectifiable (k : ℕ) (S : Set X) : Prop :=
  μH[(k : ℝ)] S < ⊤ ∧
    ∃ (E : ℕ → Set (EuclideanSpace ℝ (Fin k))) (f : ∀ n, E n → X),
      (∀ n, MeasurableSet (E n)) ∧
        (∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n)) ∧
        μH[(k : ℝ)] (S \ ⋃ n, Set.range (f n)) = 0

/-- Definitional unfolding of `MeasureTheory.IsEuclideanRectifiable`. -/
theorem isEuclideanRectifiable_def (k : ℕ) (S : Set X) :
    IsEuclideanRectifiable k S =
      (μH[(k : ℝ)] S < ⊤ ∧
        ∃ (E : ℕ → Set (EuclideanSpace ℝ (Fin k))) (f : ∀ n, E n → X),
          (∀ n, MeasurableSet (E n)) ∧
            (∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n)) ∧
            μH[(k : ℝ)] (S \ ⋃ n, Set.range (f n)) = 0) := rfl

/-- Unfolding equivalence for `MeasureTheory.IsEuclideanRectifiable`. -/
@[grind =]
theorem isEuclideanRectifiable_iff {k : ℕ} {S : Set X} :
    IsEuclideanRectifiable k S ↔
      μH[(k : ℝ)] S < ⊤ ∧
        ∃ (E : ℕ → Set (EuclideanSpace ℝ (Fin k))) (f : ∀ n, E n → X),
          (∀ n, MeasurableSet (E n)) ∧
            (∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n)) ∧
            μH[(k : ℝ)] (S \ ⋃ n, Set.range (f n)) = 0 := Iff.rfl

/-- Every `μH[(k : ℝ)]`-null set is Euclidean `k`-rectifiable. -/
theorem IsEuclideanRectifiable.of_hausdorffMeasure_eq_zero {k : ℕ} {S : Set X}
    (hS : μH[(k : ℝ)] S = 0) : IsEuclideanRectifiable k S :=
  ⟨by simp [hS], fun _ ↦ ∅, fun _ x ↦ False.elim x.2, fun _ ↦ MeasurableSet.empty,
    fun _ ↦ ⟨0, fun x ↦ False.elim x.2⟩,
    by simpa only [Set.range_eq_empty, iUnion_empty, sdiff_empty] using hS⟩

/-- The empty set is Euclidean `k`-rectifiable for every `k`. -/
@[simp, grind .]
theorem isEuclideanRectifiable_empty (k : ℕ) : IsEuclideanRectifiable k (∅ : Set X) :=
  IsEuclideanRectifiable.of_hausdorffMeasure_eq_zero measure_empty

/-- A Euclidean `k`-rectifiable set has finite raw `k`-dimensional Hausdorff measure. -/
theorem IsEuclideanRectifiable.hausdorffMeasure_lt_top {k : ℕ} {S : Set X}
    (hS : IsEuclideanRectifiable k S) : μH[(k : ℝ)] S < ⊤ := hS.1

/-- A Euclidean `k`-rectifiable set has finite normalized Euclidean Hausdorff measure `μHE[k]`. -/
theorem IsEuclideanRectifiable.euclideanHausdorffMeasure_lt_top {k : ℕ} {S : Set X}
    (hS : IsEuclideanRectifiable k S) : μHE[k] S < ⊤ := by
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure k, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (EuclideanSpace.volume_ball_div_two_pow_ne_top k)) hS.1

/-- Every Euclidean `k`-rectifiable set is countably `k`-rectifiable in the sense of
`TauCeti.CountablyRectifiable`. -/
theorem IsEuclideanRectifiable.countablyRectifiable {k : ℕ} {S : Set X}
    (hS : IsEuclideanRectifiable k S) : TauCeti.CountablyRectifiable k S := by
  rcases hS with ⟨-, E, f, -, hf, hnull⟩
  refine TauCeti.countablyRectifiable_iff.mpr ⟨E, f, hf, ?_⟩
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure k, smul_apply, smul_eq_mul, hnull,
    mul_zero]

/-- Arbitrary subsets of Euclidean `k`-rectifiable sets are Euclidean `k`-rectifiable. -/
theorem IsEuclideanRectifiable.mono {k : ℕ} {S T : Set X}
    (hS : IsEuclideanRectifiable k S) (hTS : T ⊆ S) : IsEuclideanRectifiable k T := by
  rcases hS with ⟨hfin, E, f, hEm, hf, hnull⟩
  exact ⟨(measure_mono hTS).trans_lt hfin, E, f, hEm, hf,
    measure_mono_null (sdiff_subset_sdiff_left hTS) hnull⟩

/-- Binary unions of Euclidean `k`-rectifiable sets are Euclidean `k`-rectifiable. -/
theorem IsEuclideanRectifiable.union {k : ℕ} {S₁ S₂ : Set X}
    (h₁ : IsEuclideanRectifiable k S₁) (h₂ : IsEuclideanRectifiable k S₂) :
    IsEuclideanRectifiable k (S₁ ∪ S₂) := by
  rcases h₁ with ⟨hfin₁, E₁, f₁, hEm₁, hf₁, hnull₁⟩
  rcases h₂ with ⟨hfin₂, E₂, f₂, hEm₂, hf₂, hnull₂⟩
  let e : ℕ ≃ ℕ ⊕ ℕ := Equiv.natSumNatEquivNat.symm
  let domSum : ℕ ⊕ ℕ → Set (EuclideanSpace ℝ (Fin k)) := Sum.elim E₁ E₂
  let mapSum : ∀ p, domSum p → X := fun p ↦ Sum.casesOn p f₁ f₂
  have hmeas : ∀ p, MeasurableSet (domSum p) := fun p ↦ by
    rcases p with i | j; exacts [hEm₁ i, hEm₂ j]
  have hmap : ∀ p, ∃ K : ℝ≥0, LipschitzWith K (mapSum p) := fun p ↦ by
    rcases p with i | j; exacts [hf₁ i, hf₂ j]
  refine ⟨(measure_union_le S₁ S₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin₁, hfin₂⟩),
    fun n ↦ domSum (e n), fun n ↦ mapSum (e n),
    fun n ↦ hmeas (e n), fun n ↦ hmap (e n), ?_⟩
  refine measure_mono_null ?_ (measure_union_null hnull₁ hnull₂)
  rintro x ⟨hx₁ | hx₂, hnot⟩
  · refine Or.inl ⟨hx₁, fun hi ↦ hnot ?_⟩
    rcases mem_iUnion.mp hi with ⟨i, y, rfl⟩
    exact mem_iUnion.mpr
      ⟨e.symm (Sum.inl i), by dsimp only; rw [e.apply_symm_apply]; exact ⟨y, rfl⟩⟩
  · refine Or.inr ⟨hx₂, fun hj ↦ hnot ?_⟩
    rcases mem_iUnion.mp hj with ⟨j, y, rfl⟩
    exact mem_iUnion.mpr
      ⟨e.symm (Sum.inr j), by dsimp only; rw [e.apply_symm_apply]; exact ⟨y, rfl⟩⟩

/-- Countable unions of Euclidean `k`-rectifiable sets with finite total `μH[(k : ℝ)]`-measure are
Euclidean `k`-rectifiable. -/
theorem IsEuclideanRectifiable.iUnion_of_hausdorffMeasure_lt_top {ι : Type*} [Countable ι]
    {k : ℕ} {S : ι → Set X} (hS : ∀ i, IsEuclideanRectifiable k (S i))
    (hfin : μH[(k : ℝ)] (⋃ i, S i) < ⊤) :
    IsEuclideanRectifiable k (⋃ i, S i) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  choose E f hEm hf hnull using fun n ↦ (hS (g n)).2
  refine ⟨hfin, fun m ↦ E (Nat.unpair m).1 (Nat.unpair m).2,
    fun m ↦ f (Nat.unpair m).1 (Nat.unpair m).2,
    fun m ↦ hEm (Nat.unpair m).1 (Nat.unpair m).2,
    fun m ↦ hf (Nat.unpair m).1 (Nat.unpair m).2,
    measure_mono_null ?_ (measure_iUnion_null hnull)⟩
  rintro x ⟨hx, hnot⟩
  rcases mem_iUnion.mp hx with ⟨i, hxi⟩
  obtain ⟨n, rfl⟩ := hg i
  refine mem_iUnion.mpr ⟨n, hxi, fun hj ↦ hnot ?_⟩
  rcases mem_iUnion.mp hj with ⟨j, y, rfl⟩
  exact mem_iUnion.mpr ⟨Nat.pair n j, by dsimp only; rw [Nat.unpair_pair]; exact ⟨y, rfl⟩⟩

/-- Adding a `μH[(k : ℝ)]`-null exceptional set preserves Euclidean `k`-rectifiability. -/
theorem IsEuclideanRectifiable.of_sdiff_eq_zero {k : ℕ} {S T : Set X}
    (hT : IsEuclideanRectifiable k T) (hfin : μH[(k : ℝ)] S < ⊤)
    (hdiff : μH[(k : ℝ)] (S \ T) = 0) : IsEuclideanRectifiable k S := by
  have hunion := (hT.mono (inter_subset_right (s := S))).union (.of_hausdorffMeasure_eq_zero hdiff)
  exact ⟨hfin, (inter_union_sdiff S T ▸ hunion).2⟩

end EuclideanRectifiable

section EuclideanRectifiableFiniteDim

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- In a finite-dimensional real normed space, Euclidean `k`-rectifiability is equivalent to having
finite `k`-dimensional Hausdorff measure and being countably `k`-rectifiable in the sense of
`TauCeti.CountablyRectifiable`. -/
theorem isEuclideanRectifiable_iff_countablyRectifiable {k : ℕ} {S : Set V} :
    IsEuclideanRectifiable k S ↔ μH[(k : ℝ)] S < ⊤ ∧ TauCeti.CountablyRectifiable k S := by
  refine ⟨fun h ↦ ⟨h.hausdorffMeasure_lt_top, h.countablyRectifiable⟩, ?_⟩
  rintro ⟨hfin, hrect⟩
  obtain ⟨F, hF, hnull⟩ := hrect.exists_lipschitzWith_cover
  refine ⟨hfin, fun _ ↦ Set.univ, fun n ↦ (Set.univ).domRestrict (F n),
    fun _ ↦ MeasurableSet.univ,
    fun n ↦ let ⟨K, hK⟩ := hF n; ⟨K, hK.lipschitzOnWith.to_restrict⟩, ?_⟩
  have hrange : (⋃ n, Set.range ((Set.univ).domRestrict (F n))) = ⋃ n, Set.range (F n) := by
    simp [Set.range_domRestrict]
  rwa [hrange, ← Measure.euclideanHausdorffMeasure_eq_zero_iff]

/-- The image of a Euclidean `k`-rectifiable set in a Borel extended metric space under a map
Lipschitz on that set into a finite-dimensional real normed space is Euclidean `k`-rectifiable. -/
theorem IsEuclideanRectifiable.image_lipschitzOnWith {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ} {S : Set X}
    (hS : IsEuclideanRectifiable k S) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {g : X → W} {K : ℝ≥0} (hg : LipschitzOnWith K g S) :
    IsEuclideanRectifiable k (g '' S) := by
  refine isEuclideanRectifiable_iff_countablyRectifiable.mpr ⟨?_, hS.countablyRectifiable.image hg⟩
  refine (hg.hausdorffMeasure_image_le k.cast_nonneg).trans_lt ?_
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hS.hausdorffMeasure_lt_top

/-- Subset-localized bi-Lipschitz maps between finite-dimensional real normed spaces preserve and
reflect Euclidean `k`-rectifiability. -/
theorem IsEuclideanRectifiable.biLipschitzOn_image_iff {k : ℕ} {S : Set U}
    {g : U → V} {K₁ K₂ : ℝ≥0} (hg_lip : LipschitzOnWith K₁ g S)
    (hg_anti : AntilipschitzWith K₂ (S.domRestrict g)) :
    IsEuclideanRectifiable k (g '' S) ↔ IsEuclideanRectifiable k S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  · let inv : V → U := fun y ↦ if hy : y ∈ g '' S then hy.choose else u₀
    have hinv_mem {y : V} (hy : y ∈ g '' S) : inv y ∈ S := by
      dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true hy)]; exact hy.choose_spec.1
    have hginv {y : V} (hy : y ∈ g '' S) : g (inv y) = y := by
      dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true hy)]; exact hy.choose_spec.2
    have hinj : S.InjOn g := fun x₁ hx₁ x₂ hx₂ heq ↦
      congrArg Subtype.val (hg_anti.injective (a₁ := ⟨x₁, hx₁⟩) (a₂ := ⟨x₂, hx₂⟩) heq)
    have hinvg {x : U} (hx : x ∈ S) : inv (g x) = x :=
      hinj (hinv_mem (mem_image_of_mem g hx)) hx (hginv (mem_image_of_mem g hx))
    have hinv_lip : LipschitzOnWith K₂ inv (g '' S) := fun y₁ hy₁ y₂ hy₂ ↦ by
      simpa only [Subtype.edist_eq, Set.domRestrict_apply, hginv hy₁, hginv hy₂] using
        hg_anti ⟨inv y₁, hinv_mem hy₁⟩ ⟨inv y₂, hinv_mem hy₂⟩
    have himg_inv : inv '' (g '' S) = S := Set.ext fun x ↦
      ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [hinvg hz],
        fun hx ↦ ⟨g x, mem_image_of_mem g hx, hinvg hx⟩⟩
    exact ⟨fun h ↦ himg_inv ▸ h.image_lipschitzOnWith hinv_lip,
      fun h ↦ h.image_lipschitzOnWith hg_lip⟩

/-- Globally bi-Lipschitz maps between finite-dimensional real normed spaces preserve and reflect
Euclidean `k`-rectifiability. -/
theorem IsEuclideanRectifiable.biLipschitz_image_iff {k : ℕ} {S : Set U}
    {g : U → V} {K₁ K₂ : ℝ≥0} (hg_lip : LipschitzWith K₁ g) (hg_anti : AntilipschitzWith K₂ g) :
    IsEuclideanRectifiable k (g '' S) ↔ IsEuclideanRectifiable k S :=
  IsEuclideanRectifiable.biLipschitzOn_image_iff hg_lip.lipschitzOnWith
    (hg_anti.comp isometry_subtype_coe.antilipschitzWith)

end EuclideanRectifiableFiniteDim

/-! ### Explicit Bi-Lipschitz Coordinate-Cap Atlas on Unit Spheres -/

section SphereAtlas

private def skipFin {d : ℕ} (i : Fin d) (j : Fin (d - 1)) : Fin d :=
  if h : (j : ℕ) < (i : ℕ) then ⟨j, lt_trans h i.isLt⟩
  else ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩

private lemma skipFin_ne {d : ℕ} (i : Fin d) (j : Fin (d - 1)) : skipFin i j ≠ i := by
  dsimp only [skipFin]; split_ifs <;> simp [Fin.ext_iff] <;> omega

private lemma sum_fin_eq_add_sum_skipFin {M : Type*} [AddCommMonoid M] {d : ℕ}
    (i : Fin d) (g : Fin d → M) :
    ∑ k : Fin d, g k = g i + ∑ j : Fin (d - 1), g (skipFin i j) := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ ↦ skipFin i j)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨skipFin_ne i j, Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ h ↦ by
      dsimp only [skipFin] at h; split_ifs at h <;> simp [Fin.ext_iff] at h ⊢ <;> omega)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  have hne : (k : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1
  by_cases hlt : (k : ℕ) < (i : ℕ)
  · exact ⟨⟨k, by have := i.isLt; omega⟩, Finset.mem_univ _, by simp [skipFin, hlt]⟩
  · refine ⟨⟨k - 1, by have := k.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    have hnot : ¬ (k : ℕ) - 1 < (i : ℕ) := by omega
    dsimp only [skipFin]
    ext; simp [hnot]; omega

/-- Parameter-ball radius `r = √(1 - 1 / (4 * finrank ℝ F))` for the coordinate-cap atlas on the
unit sphere of `F`. -/
noncomputable def sphereCapRadius (F : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F] : ℝ :=
  Real.sqrt (1 - 1 / (4 * (Module.finrank ℝ F : ℝ)))

/-- Definitional unfolding of `MeasureTheory.sphereCapRadius`. -/
theorem sphereCapRadius_def (F : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    sphereCapRadius F = Real.sqrt (1 - 1 / (4 * (Module.finrank ℝ F : ℝ))) := rfl

/-- Explicit Lipschitz constant `√(4 * finrank ℝ F + 1)` of each coordinate-cap parameterization on
`closedBall 0 (sphereCapRadius F)`. -/
noncomputable def sphereCapLipschitz (F : Type*) [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] : ℝ≥0 :=
  ⟨Real.sqrt (4 * (Module.finrank ℝ F : ℝ) + 1), Real.sqrt_nonneg _⟩

/-- Definitional unfolding of `MeasureTheory.sphereCapLipschitz`. -/
theorem sphereCapLipschitz_def (F : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    sphereCapLipschitz F = ⟨Real.sqrt (4 * (Module.finrank ℝ F : ℝ) + 1), Real.sqrt_nonneg _⟩ := rfl

@[simp, grind =]
theorem coe_sphereCapLipschitz (F : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    ((sphereCapLipschitz F : ℝ≥0) : ℝ) = Real.sqrt (4 * (Module.finrank ℝ F : ℝ) + 1) := rfl

/-- Explicit Lebesgue separation radius `1 / (2 * √(finrank ℝ F))` ensuring any two points of
`Metric.sphere (0 : F) 1` within `sphereCapLebesgueNumber F` belong to a common coordinate cap. -/
noncomputable def sphereCapLebesgueNumber (F : Type*) [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] : ℝ :=
  1 / (2 * Real.sqrt (Module.finrank ℝ F : ℝ))

/-- Definitional unfolding of `MeasureTheory.sphereCapLebesgueNumber`. -/
theorem sphereCapLebesgueNumber_def (F : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    sphereCapLebesgueNumber F = 1 / (2 * Real.sqrt (Module.finrank ℝ F : ℝ)) := rfl

section CapConstants

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positivity of `sphereCapRadius F` when `1 ≤ Module.finrank ℝ F`. -/
theorem sphereCapRadius_pos (hF : 1 ≤ Module.finrank ℝ F) : 0 < sphereCapRadius F := by
  rw [sphereCapRadius_def, Real.sqrt_pos]
  have hd : (1 : ℝ) ≤ (Module.finrank ℝ F : ℝ) := Nat.one_le_cast.mpr hF
  have hdiv : 1 / (4 * (Module.finrank ℝ F : ℝ)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- Upper bound `sphereCapRadius F < 1` when `1 ≤ Module.finrank ℝ F`. -/
theorem sphereCapRadius_lt_one (hF : 1 ≤ Module.finrank ℝ F) : sphereCapRadius F < 1 := by
  have hd : (1 : ℝ) ≤ (Module.finrank ℝ F : ℝ) := Nat.one_le_cast.mpr hF
  have hdiv_pos : 0 < 1 / (4 * (Module.finrank ℝ F : ℝ)) := by positivity
  have hdiv_le : 1 / (4 * (Module.finrank ℝ F : ℝ)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [sphereCapRadius_def]
  exact (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one

/-- Exact square of `sphereCapRadius F` when `1 ≤ Module.finrank ℝ F`. -/
theorem sq_sphereCapRadius (hF : 1 ≤ Module.finrank ℝ F) :
    sphereCapRadius F ^ 2 = 1 - 1 / (4 * (Module.finrank ℝ F : ℝ)) := by
  rw [sphereCapRadius_def, Real.sq_sqrt]
  have hd : (1 : ℝ) ≤ (Module.finrank ℝ F : ℝ) := Nat.one_le_cast.mpr hF
  have hdiv : 1 / (4 * (Module.finrank ℝ F : ℝ)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- Lower bound `1 ≤ sphereCapLipschitz F`. -/
theorem one_le_sphereCapLipschitz : (1 : ℝ≥0) ≤ sphereCapLipschitz F := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_sphereCapLipschitz]
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))

/-- Positivity of `sphereCapLebesgueNumber F` when `1 ≤ Module.finrank ℝ F`. -/
theorem sphereCapLebesgueNumber_pos (hF : 1 ≤ Module.finrank ℝ F) :
    0 < sphereCapLebesgueNumber F := by
  rw [sphereCapLebesgueNumber_def]
  have hd : (0 : ℝ) < (Module.finrank ℝ F : ℝ) := Nat.cast_pos.mpr hF
  positivity

end CapConstants

section InnerProductAtlas

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Orthogonal coordinate projection from `F` onto `EuclideanSpace ℝ (Fin (finrank ℝ F - 1))`
obtained by omitting the `i`-th coordinate in `stdOrthonormalBasis ℝ F`. -/
noncomputable def sphereCapProj (i : Fin (Module.finrank ℝ F)) (x : F) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1)) :=
  WithLp.toLp 2 fun j : Fin (Module.finrank ℝ F - 1) ↦
    (stdOrthonormalBasis ℝ F).repr x
      (if h : (j : ℕ) < (i : ℕ) then ⟨j, lt_trans h i.isLt⟩
       else ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩)

/-- Definitional unfolding of `MeasureTheory.sphereCapProj`. -/
theorem sphereCapProj_def (i : Fin (Module.finrank ℝ F)) (x : F) :
    sphereCapProj i x =
      WithLp.toLp 2 fun j : Fin (Module.finrank ℝ F - 1) ↦
        (stdOrthonormalBasis ℝ F).repr x
          (if h : (j : ℕ) < (i : ℕ) then ⟨j, lt_trans h i.isLt⟩
           else ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩) := rfl

@[simp, grind =]
theorem sphereCapProj_zero (i : Fin (Module.finrank ℝ F)) :
    sphereCapProj (F := F) i 0 = 0 := by ext j; simp [sphereCapProj_def]

/-- Coordinate-cap parameterization mapping `z : EuclideanSpace ℝ (Fin (finrank ℝ F - 1))` into `F`
by setting the `i`-th coordinate in `stdOrthonormalBasis ℝ F` to
`(if s then 1 else -1) * √(1 - ‖z‖²)` and placing `z` in the remaining `finrank ℝ F - 1`
coordinates. -/
noncomputable def sphereCapChart (i : Fin (Module.finrank ℝ F)) (s : Bool)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))) : F :=
  (stdOrthonormalBasis ℝ F).repr.symm <|
    WithLp.toLp 2 fun k : Fin (Module.finrank ℝ F) ↦
      if hk : k = i then (if s then (1 : ℝ) else -1) * Real.sqrt (1 - ‖z‖ ^ 2)
      else if hlt : (k : ℕ) < (i : ℕ) then z ⟨k, by have := i.isLt; omega⟩
      else z ⟨k - 1, by have := Fin.val_ne_of_ne hk; have := k.isLt; omega⟩

/-- Definitional unfolding of `MeasureTheory.sphereCapChart`. -/
theorem sphereCapChart_def (i : Fin (Module.finrank ℝ F)) (s : Bool)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))) :
    sphereCapChart i s z =
      (stdOrthonormalBasis ℝ F).repr.symm
        (WithLp.toLp 2 fun k : Fin (Module.finrank ℝ F) ↦
          if hk : k = i then (if s then (1 : ℝ) else -1) * Real.sqrt (1 - ‖z‖ ^ 2)
          else if hlt : (k : ℕ) < (i : ℕ) then z ⟨k, by have := i.isLt; omega⟩
          else z ⟨k - 1, by have := Fin.val_ne_of_ne hk; have := k.isLt; omega⟩) := rfl

private lemma repr_sphereCapChart_eq (i : Fin (Module.finrank ℝ F)) (s : Bool)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))) :
    (stdOrthonormalBasis ℝ F).repr (sphereCapChart i s z) i =
      (if s then (1 : ℝ) else -1) * Real.sqrt (1 - ‖z‖ ^ 2) := by
  rw [sphereCapChart_def, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    dite_eq_left_of_eq_true (eq_true rfl)]

private lemma repr_sphereCapChart_skipFin (i : Fin (Module.finrank ℝ F)) (s : Bool)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1)))
    (j : Fin (Module.finrank ℝ F - 1)) :
    (stdOrthonormalBasis ℝ F).repr (sphereCapChart i s z) (skipFin i j) = z j := by
  have hne : skipFin i j ≠ i := skipFin_ne i j
  rw [sphereCapChart_def, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    dite_eq_right_of_eq_false (eq_false hne)]
  dsimp only [skipFin]
  by_cases hlt : (j : ℕ) < (i : ℕ)
  · simp [hlt]
  · have hnot : ¬ (j : ℕ) + 1 < (i : ℕ) := by omega
    simp [hlt, hnot]

/-- Left-inverse identity: `sphereCapProj i` retracts `sphereCapChart i s` on the entire parameter
space `EuclideanSpace ℝ (Fin (finrank ℝ F - 1))`. -/
@[simp, grind =]
theorem sphereCapProj_sphereCapChart (i : Fin (Module.finrank ℝ F)) (s : Bool)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))) :
    sphereCapProj i (sphereCapChart i s z) = z := by
  ext j; exact repr_sphereCapChart_skipFin i s z j

private lemma norm_sphereCapProj_sq_add_coord_sq (i : Fin (Module.finrank ℝ F)) (x : F) :
    ‖sphereCapProj i x‖ ^ 2 + ((stdOrthonormalBasis ℝ F).repr x i) ^ 2 = ‖x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ F
  have hnorm : ‖x‖ ^ 2 = ∑ k : Fin (Module.finrank ℝ F), (b.repr x k) ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, sum_fin_eq_add_sum_skipFin i (fun k ↦ (b.repr x k) ^ 2), add_comm,
    EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖b.repr x (skipFin i j)‖ ^ 2 = (b.repr x (skipFin i j)) ^ 2
  rw [Real.norm_eq_abs, sq_abs]

/-- Each coordinate projection `sphereCapProj i` is globally `1`-Lipschitz. -/
theorem lipschitzWith_sphereCapProj (i : Fin (Module.finrank ℝ F)) :
    LipschitzWith 1 (sphereCapProj (F := F) i) := by
  let b := stdOrthonormalBasis ℝ F
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg,
    EuclideanSpace.dist_sq_eq, dist_eq_norm, ← b.repr.norm_map (x - y), map_sub,
    EuclideanSpace.norm_sq_eq, sum_fin_eq_add_sum_skipFin i]
  have hsum :
      (∑ j : Fin (Module.finrank ℝ F - 1), dist (sphereCapProj i x j) (sphereCapProj i y j) ^ 2) =
        ∑ j : Fin (Module.finrank ℝ F - 1), ‖(b.repr x - b.repr y) (skipFin i j)‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      change dist (b.repr x (skipFin i j)) (b.repr y (skipFin i j)) ^ 2 =
        ‖b.repr x (skipFin i j) - b.repr y (skipFin i j)‖ ^ 2
      rw [dist_eq_norm]
  rw [hsum]
  linarith [sq_nonneg ‖(b.repr x - b.repr y) i‖]

/-- Each coordinate-cap chart `sphereCapChart i s` is globally `1`-antilipschitz. -/
theorem antilipschitzWith_sphereCapChart (i : Fin (Module.finrank ℝ F)) (s : Bool) :
    AntilipschitzWith 1 (sphereCapChart (F := F) i s) :=
  AntilipschitzWith.of_le_mul_dist fun z₁ z₂ ↦ by
    simpa only [sphereCapProj_sphereCapChart] using
      (lipschitzWith_sphereCapProj (F := F) i).dist_le_mul
        (sphereCapChart i s z₁) (sphereCapChart i s z₂)

/-- Every point `z` in the closed unit ball of `ℝ^(finrank ℝ F - 1)` is mapped by
`sphereCapChart i s` into the unit sphere `Metric.sphere (0 : F) 1`. -/
theorem sphereCapChart_mem_unitSphere {i : Fin (Module.finrank ℝ F)} {s : Bool}
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))}
    (hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))) 1) :
    sphereCapChart (F := F) i s z ∈ Metric.sphere (0 : F) 1 := by
  have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
  have hsign : ((if s then (1 : ℝ) else -1)) ^ 2 = 1 := by cases s <;> norm_num
  have hsq : ‖sphereCapChart (F := F) i s z‖ ^ 2 = 1 := by
    rw [← norm_sphereCapProj_sq_add_coord_sq i (sphereCapChart i s z),
      sphereCapProj_sphereCapChart, repr_sphereCapChart_eq, mul_pow, hsign, one_mul,
      Real.sq_sqrt (by linarith)]
    ring
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (sphereCapChart (F := F) i s z)]

/-- The cap image `sphereCapChart i s '' closedBall 0 (sphereCapRadius F)` lies in the unit sphere
`Metric.sphere (0 : F) 1`. -/
theorem sphereCapChart_image_closedBall_subset_unitSphere (hF : 1 ≤ Module.finrank ℝ F)
    (i : Fin (Module.finrank ℝ F)) (s : Bool) :
    sphereCapChart (F := F) i s '' closedBall 0 (sphereCapRadius F) ⊆ Metric.sphere (0 : F) 1 := by
  rintro _ ⟨z, hz, rfl⟩
  exact sphereCapChart_mem_unitSphere
    (closedBall_subset_closedBall (sphereCapRadius_lt_one hF).le hz)

/-- Right-inverse reconstruction on each cap: if `x ∈ sphereCapChart i s '' closedBall 0 r`, then
`sphereCapProj i x ∈ closedBall 0 r` and `sphereCapChart i s (sphereCapProj i x) = x`. -/
theorem sphereCapChart_sphereCapProj_of_mem_image {i : Fin (Module.finrank ℝ F)} {s : Bool}
    {r : ℝ} {x : F} (hx : x ∈ sphereCapChart (F := F) i s '' closedBall 0 r) :
    sphereCapProj i x ∈ closedBall 0 r ∧ sphereCapChart i s (sphereCapProj i x) = x := by
  rcases hx with ⟨z, hz, rfl⟩
  exact ⟨by simpa using hz, by simp⟩

/-- Algebraic-rationalization Lipschitz bound: `sphereCapChart i s` is
`sphereCapLipschitz F`-Lipschitz on `closedBall 0 (sphereCapRadius F)`. -/
theorem lipschitzOnWith_sphereCapChart (hF : 1 ≤ Module.finrank ℝ F)
    (i : Fin (Module.finrank ℝ F)) (s : Bool) :
    LipschitzOnWith (sphereCapLipschitz F) (sphereCapChart (F := F) i s)
      (closedBall 0 (sphereCapRadius F)) := by
  let b := stdOrthonormalBasis ℝ F
  let d : ℝ := (Module.finrank ℝ F : ℝ)
  have hd0 : 0 < d := Nat.cast_pos.mpr hF
  have hsqrt_d : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hr_lt : sphereCapRadius F < 1 := sphereCapRadius_lt_one hF
  have hr_sq : sphereCapRadius F ^ 2 = 1 - 1 / (4 * d) := sq_sphereCapRadius hF
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hz₁_le : ‖z₁‖ ≤ sphereCapRadius F := mem_closedBall_zero_iff.mp hz₁
  have hz₂_le : ‖z₂‖ ≤ sphereCapRadius F := mem_closedBall_zero_iff.mp hz₂
  have hz₁_sq : ‖z₁‖ ^ 2 ≤ 1 - 1 / (4 * d) :=
    (pow_le_pow_left₀ (norm_nonneg z₁) hz₁_le 2).trans_eq hr_sq
  have hz₂_sq : ‖z₂‖ ^ 2 ≤ 1 - 1 / (4 * d) :=
    (pow_le_pow_left₀ (norm_nonneg z₂) hz₂_le 2).trans_eq hr_sq
  let a₁ : ℝ := 1 - ‖z₁‖ ^ 2
  let a₂ : ℝ := 1 - ‖z₂‖ ^ 2
  have ha₁ : 1 / (4 * d) ≤ a₁ := by dsimp only [a₁]; linarith
  have ha₂ : 1 / (4 * d) ≤ a₂ := by dsimp only [a₂]; linarith
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le (by positivity) ha₁
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le (by positivity) ha₂
  have hsq_bound : (1 / (2 * Real.sqrt d)) ^ 2 = 1 / (4 * d) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hd0.le]; ring
  have hsqrt₁ : 1 / (2 * Real.sqrt d) ≤ Real.sqrt a₁ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * Real.sqrt d)), hsq_bound]
    exact Real.sqrt_le_sqrt ha₁
  have hsqrt₂ : 1 / (2 * Real.sqrt d) ≤ Real.sqrt a₂ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * Real.sqrt d)), hsq_bound]
    exact Real.sqrt_le_sqrt ha₂
  have htwo : 1 / (2 * Real.sqrt d) + 1 / (2 * Real.sqrt d) = 1 / Real.sqrt d := by ring
  have hsum_lb : 1 / Real.sqrt d ≤ Real.sqrt a₁ + Real.sqrt a₂ := by linarith
  have hsum_pos : 0 < Real.sqrt a₁ + Real.sqrt a₂ := lt_of_lt_of_le (by positivity) hsum_lb
  have hprod :
      (Real.sqrt a₁ - Real.sqrt a₂) * (Real.sqrt a₁ + Real.sqrt a₂) = ‖z₂‖ ^ 2 - ‖z₁‖ ^ 2 := by
    calc
      (Real.sqrt a₁ - Real.sqrt a₂) * (Real.sqrt a₁ + Real.sqrt a₂)
          = Real.sqrt a₁ ^ 2 - Real.sqrt a₂ ^ 2 := by ring
      _ = ‖z₂‖ ^ 2 - ‖z₁‖ ^ 2 := by
          rw [Real.sq_sqrt ha₁_pos.le, Real.sq_sqrt ha₂_pos.le]; dsimp only [a₁, a₂]; ring
  have hdiff_abs : |‖z₂‖ ^ 2 - ‖z₁‖ ^ 2| ≤ 2 * dist z₁ z₂ := by
    rw [show ‖z₂‖ ^ 2 - ‖z₁‖ ^ 2 = (‖z₂‖ + ‖z₁‖) * (‖z₂‖ - ‖z₁‖) by ring, abs_mul,
      abs_of_nonneg (by positivity), abs_sub_comm]
    exact mul_le_mul (by linarith) (dist_eq_norm z₁ z₂ ▸ abs_norm_sub_norm_le z₁ z₂)
      (abs_nonneg _) zero_le_two
  have hsqrt_diff : |Real.sqrt a₁ - Real.sqrt a₂| ≤ 2 * Real.sqrt d * dist z₁ z₂ := by
    have hmul : |Real.sqrt a₁ - Real.sqrt a₂| * (1 / Real.sqrt d) ≤ 2 * dist z₁ z₂ :=
      (mul_le_mul_of_nonneg_left hsum_lb (abs_nonneg _)).trans <| by
        rw [← abs_of_pos hsum_pos, ← abs_mul, hprod]; exact hdiff_abs
    exact (le_div_iff₀ (one_div_pos.mpr hsqrt_d)).mpr hmul |>.trans_eq (by field_simp)
  have hdist_sq :
      dist (sphereCapChart (F := F) i s z₁) (sphereCapChart (F := F) i s z₂) ^ 2 =
        (Real.sqrt a₁ - Real.sqrt a₂) ^ 2 + dist z₁ z₂ ^ 2 := by
    rw [dist_eq_norm, ← b.repr.norm_map (sphereCapChart i s z₁ - sphereCapChart i s z₂), map_sub,
      EuclideanSpace.norm_sq_eq, sum_fin_eq_add_sum_skipFin i]
    have hsign_sq : ((if s then (1 : ℝ) else -1)) ^ 2 = 1 := by cases s <;> norm_num
    have hhead :
        ‖(b.repr (sphereCapChart i s z₁) - b.repr (sphereCapChart i s z₂)) i‖ ^ 2 =
          (Real.sqrt a₁ - Real.sqrt a₂) ^ 2 := by
      change ‖b.repr (sphereCapChart i s z₁) i - b.repr (sphereCapChart i s z₂) i‖ ^ 2 = _
      rw [repr_sphereCapChart_eq, repr_sphereCapChart_eq, Real.norm_eq_abs, sq_abs, ← mul_sub,
        mul_pow, hsign_sq, one_mul]
    have htail :
        (∑ j : Fin (Module.finrank ℝ F - 1),
          ‖(b.repr (sphereCapChart i s z₁) - b.repr (sphereCapChart i s z₂)) (skipFin i j)‖ ^ 2) =
          dist z₁ z₂ ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖b.repr (sphereCapChart i s z₁) (skipFin i j) -
        b.repr (sphereCapChart i s z₂) (skipFin i j)‖ ^ 2 = dist (z₁ j) (z₂ j) ^ 2
      rw [repr_sphereCapChart_skipFin, repr_sphereCapChart_skipFin, dist_eq_norm]
    rw [hhead, htail]
  have hbound_sq :
      dist (sphereCapChart (F := F) i s z₁) (sphereCapChart (F := F) i s z₂) ^ 2 ≤
        ((sphereCapLipschitz F : ℝ) * dist z₁ z₂) ^ 2 := by
    have hsq1 : (Real.sqrt a₁ - Real.sqrt a₂) ^ 2 ≤ (2 * Real.sqrt d * dist z₁ z₂) ^ 2 := by
      rw [← sq_abs (Real.sqrt a₁ - Real.sqrt a₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsqrt_diff 2
    rw [hdist_sq, coe_sphereCapLipschitz, mul_pow, Real.sq_sqrt (by positivity)]
    have hsq_d : (2 * Real.sqrt d * dist z₁ z₂) ^ 2 = 4 * d * dist z₁ z₂ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd0.le]; ring
    linarith
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hbound_sq

private lemma mem_sphereCapChart_closedBall_of_coord_ge (hF : 1 ≤ Module.finrank ℝ F)
    {i : Fin (Module.finrank ℝ F)} {s : Bool} {x : F}
    (hx : x ∈ Metric.sphere (0 : F) 1)
    (hcoord : 1 / (2 * Real.sqrt (Module.finrank ℝ F : ℝ)) ≤
      (if s then (1 : ℝ) else -1) * (stdOrthonormalBasis ℝ F).repr x i) :
    x ∈ sphereCapChart (F := F) i s '' closedBall 0 (sphereCapRadius F) := by
  let b := stdOrthonormalBasis ℝ F
  let d : ℝ := (Module.finrank ℝ F : ℝ)
  have hd0 : 0 < d := Nat.cast_pos.mpr hF
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hsign_sq : ((if s then (1 : ℝ) else -1)) ^ 2 = 1 := by cases s <;> norm_num
  have hcoord_sq : 1 / (4 * d) ≤ (b.repr x i) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hcoord 2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hd0.le, mul_pow, hsign_sq, one_mul] at hsq
    linarith
  have hz_sq : ‖sphereCapProj i x‖ ^ 2 ≤ sphereCapRadius F ^ 2 := by
    have hparseval := norm_sphereCapProj_sq_add_coord_sq i x
    rw [hx_norm, one_pow] at hparseval
    rw [sq_sphereCapRadius hF]; linarith
  have hz_mem : sphereCapProj i x ∈ closedBall 0 (sphereCapRadius F) :=
    mem_closedBall_zero_iff.mpr ((sq_le_sq₀ (norm_nonneg _) (sphereCapRadius_pos hF).le).mp hz_sq)
  refine ⟨sphereCapProj i x, hz_mem, b.repr.injective <| ?_⟩
  ext k
  by_cases hki : k = i
  · subst hki
    rw [repr_sphereCapChart_eq]
    have h1 : 1 - ‖sphereCapProj k x‖ ^ 2 = (b.repr x k) ^ 2 := by
      have hp := norm_sphereCapProj_sq_add_coord_sq k x
      rw [hx_norm, one_pow] at hp; linarith
    rw [h1, Real.sqrt_sq_eq_abs]
    have hnonneg : 0 ≤ (if s then (1 : ℝ) else -1) * b.repr x k :=
      le_trans (by positivity) hcoord
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnonneg ⊢
      rw [abs_of_nonpos (by linarith)]; ring
    · simp only [↓reduceIte] at hnonneg ⊢
      rw [abs_of_nonneg (by linarith)]; ring
  · let j : Fin (Module.finrank ℝ F - 1) :=
      if hlt : (k : ℕ) < (i : ℕ) then ⟨k, by omega⟩ else ⟨k - 1, by omega⟩
    have hskip : skipFin i j = k := by
      have hne : (k : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hki
      dsimp only [j, skipFin]
      by_cases hlt : (k : ℕ) < (i : ℕ)
      · simp [hlt]
      · have hnot : ¬ (k : ℕ) - 1 < (i : ℕ) := by omega
        ext; simp [hlt, hnot]; omega
    rw [← hskip, repr_sphereCapChart_skipFin]; rfl

/-- **Simultaneous-cap Lebesgue separation property**: any two points `p, q` on
`Metric.sphere (0 : F) 1` at distance at most `sphereCapLebesgueNumber F = 1 / (2 * √(finrank ℝ F))`
lie inside a single coordinate cap `sphereCapChart idx.1 idx.2 '' closedBall 0 (sphereCapRadius F)`.
-/
theorem exists_sphereCapChart_mem_of_dist_le (hF : 1 ≤ Module.finrank ℝ F)
    {p q : F} (hp : p ∈ Metric.sphere (0 : F) 1) (hq : q ∈ Metric.sphere (0 : F) 1)
    (hpq : dist p q ≤ sphereCapLebesgueNumber F) :
    ∃ idx : Fin (Module.finrank ℝ F) × Bool,
      p ∈ sphereCapChart (F := F) idx.1 idx.2 '' closedBall 0 (sphereCapRadius F) ∧
        q ∈ sphereCapChart (F := F) idx.1 idx.2 '' closedBall 0 (sphereCapRadius F) := by
  let b := stdOrthonormalBasis ℝ F
  let d : ℝ := (Module.finrank ℝ F : ℝ)
  have hd0 : 0 < d := Nat.cast_pos.mpr hF
  have hp_sum : ∑ k : Fin (Module.finrank ℝ F), (b.repr p k) ^ 2 = 1 := by
    have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
    have hnorm : ‖p‖ ^ 2 = ∑ k : Fin (Module.finrank ℝ F), (b.repr p k) ^ 2 := by
      rw [← b.repr.norm_map p, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hp1, one_pow] at hnorm; exact hnorm.symm
  obtain ⟨i, hi_sq⟩ : ∃ i : Fin (Module.finrank ℝ F), 1 / d ≤ (b.repr p i) ^ 2 := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hF⟩, Finset.mem_univ _⟩ fun k _ ↦ hlt k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    linarith [mul_one_div_cancel hd0.ne']
  have hi_abs : 1 / Real.sqrt d ≤ |b.repr p i| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt d),
      div_pow, one_pow, Real.sq_sqrt hd0.le]
    exact Real.sqrt_le_sqrt hi_sq
  let s : Bool := decide (0 ≤ b.repr p i)
  have hp_sign : (if s then (1 : ℝ) else -1) * b.repr p i = |b.repr p i| := by
    by_cases h0 : 0 ≤ b.repr p i
    · simp [s, h0, abs_of_nonneg h0]
    · push Not at h0; simp [s, not_le_of_gt h0, abs_of_neg h0]
  have h1 : 1 / Real.sqrt d - 1 / (2 * Real.sqrt d) = 1 / (2 * Real.sqrt d) := by ring
  have hp_coord : 1 / (2 * Real.sqrt d) ≤ (if s then (1 : ℝ) else -1) * b.repr p i := by
    have : 0 < 1 / (2 * Real.sqrt d) := by positivity
    linarith
  have hdiff : |b.repr p i - b.repr q i| ≤ 1 / (2 * Real.sqrt d) := by
    have hle1 : |b.repr p i - b.repr q i| ≤ ‖b.repr (p - q)‖ := by
      rw [map_sub]; exact PiLp.norm_apply_le (b.repr p - b.repr q) i
    rw [b.repr.norm_map, ← dist_eq_norm] at hle1
    rw [sphereCapLebesgueNumber_def] at hpq
    exact hle1.trans hpq
  have hq_coord : 1 / (2 * Real.sqrt d) ≤ (if s then (1 : ℝ) else -1) * b.repr q i := by
    have hprod_diff :
        |(if s then (1 : ℝ) else -1) * (b.repr p i - b.repr q i)| ≤ 1 / (2 * Real.sqrt d) := by
      rw [abs_mul, show |(if s then (1 : ℝ) else -1)| = 1 by cases s <;> norm_num, one_mul]
      exact hdiff
    have hupp := (abs_le.mp hprod_diff).2
    have hlin :
        (if s then (1 : ℝ) else -1) * b.repr q i =
          (if s then (1 : ℝ) else -1) * b.repr p i -
            (if s then (1 : ℝ) else -1) * (b.repr p i - b.repr q i) := by ring
    linarith [hi_abs, hp_sign]
  exact ⟨(i, s), mem_sphereCapChart_closedBall_of_coord_ge hF hp hp_coord,
    mem_sphereCapChart_closedBall_of_coord_ge hF hq hq_coord⟩

/-- The `2 * finrank ℝ F` coordinate caps cover the unit sphere `Metric.sphere (0 : F) 1`. -/
theorem iUnion_sphereCapChart_closedBall_eq_unitSphere (hF : 1 ≤ Module.finrank ℝ F) :
    (⋃ idx : Fin (Module.finrank ℝ F) × Bool,
      sphereCapChart (F := F) idx.1 idx.2 '' closedBall 0 (sphereCapRadius F)) =
      Metric.sphere (0 : F) 1 := by
  refine Subset.antisymm (iUnion_subset fun idx ↦
    sphereCapChart_image_closedBall_subset_unitSphere hF idx.1 idx.2) fun p hp ↦ ?_
  obtain ⟨idx, hp_mem, -⟩ := exists_sphereCapChart_mem_of_dist_le hF hp hp
    (by rw [dist_self]; exact (sphereCapLebesgueNumber_pos hF).le)
  exact mem_iUnion.mpr ⟨idx, hp_mem⟩

private lemma unitSphere_cthickening_subset_iUnion_cap
    (hF : 1 ≤ Module.finrank ℝ F) {Z : Set F} (hZ_sub : Z ⊆ Metric.sphere (0 : F) 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (h2δ_lt : 2 * δ < sphereCapLebesgueNumber F) :
    let B := closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))) (sphereCapRadius F)
    let Ccap : Fin (Module.finrank ℝ F) × Bool → Set F :=
      fun idx ↦ sphereCapChart (F := F) idx.1 idx.2 '' B
    {p ∈ Metric.sphere (0 : F) 1 | p ∈ Metric.cthickening δ Z} ⊆
      ⋃ idx : Fin (Module.finrank ℝ F) × Bool,
        sphereCapChart (F := F) idx.1 idx.2 ''
          (B ∩ Metric.cthickening (2 * δ) (sphereCapProj idx.1 '' (Z ∩ Ccap idx))) := by
  intro B Ccap p ⟨hp_sph, hp_th⟩
  have h2δ_pos : 0 < 2 * δ := by positivity
  have hinf_lt : Metric.infEDist p Z < ENNReal.ofReal (2 * δ) :=
    (Metric.mem_cthickening_iff.mp hp_th).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff h2δ_pos).mpr (by linarith))
  obtain ⟨q, hqZ, hpq_edist⟩ := Metric.infEDist_lt_iff.mp hinf_lt
  have hpq_dist : dist p q ≤ 2 * δ := by
    rw [edist_dist] at hpq_edist
    exact ((ENNReal.ofReal_lt_ofReal_iff h2δ_pos).mp hpq_edist).le
  obtain ⟨idx, hp_cap, hq_cap⟩ := exists_sphereCapChart_mem_of_dist_le hF hp_sph (hZ_sub hqZ)
    (hpq_dist.trans h2δ_lt.le)
  obtain ⟨hp_proj_B, hp_eq⟩ := sphereCapChart_sphereCapProj_of_mem_image hp_cap
  refine mem_iUnion.mpr ⟨idx, sphereCapProj idx.1 p, ⟨hp_proj_B, ?_⟩, hp_eq⟩
  have hq_mem : sphereCapProj idx.1 q ∈ sphereCapProj idx.1 '' (Z ∩ Ccap idx) :=
    mem_image_of_mem (sphereCapProj idx.1) (show q ∈ Z ∩ Ccap idx from ⟨hqZ, hq_cap⟩)
  rw [Metric.mem_cthickening_iff]
  refine (Metric.infEDist_le_edist_of_mem hq_mem).trans ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (((lipschitzWith_sphereCapProj idx.1).dist_le_mul p q).trans
    (by simpa only [NNReal.coe_one, one_mul] using hpq_dist))

end InnerProductAtlas

end SphereAtlas

/-! ### Spherical Rectifiability, Graph Area, and Upper Minkowski Content Consequences -/

section Consequences

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma hausdorffMeasure_graph_unitSphere_inter_cap_le [FiniteDimensional ℝ F]
    (hF : 1 ≤ Module.finrank ℝ F) {E : Set F} {u : F → ℝ} {K : ℝ≥0}
    (hu_lip : LipschitzOnWith K u E) (idx : Fin (Module.finrank ℝ F) × Bool) :
    let m := Module.finrank ℝ F - 1
    let Ccap := sphereCapChart (F := F) idx.1 idx.2 '' closedBall 0 (sphereCapRadius F)
    μH[(m : ℝ)] {WithLp.toLp 2 (x, u x) | x ∈ E ∩ Ccap} ≤
      (sphereCapLipschitz F : ℝ≥0∞) ^ (Module.finrank ℝ F) *
        ((K : ℝ≥0∞) + 1) * μH[(m : ℝ)] E := by
  intro m Ccap
  have hmd : m + 1 = Module.finrank ℝ F := Nat.sub_add_cancel hF
  let B : Set (EuclideanSpace ℝ (Fin m)) := closedBall 0 (sphereCapRadius F)
  let L₂ : ℝ≥0 := sphereCapLipschitz F
  have h1L₂ : (1 : ℝ≥0) ≤ L₂ := one_le_sphereCapLipschitz
  let h := sphereCapChart (F := F) idx.1 idx.2
  let π := sphereCapProj (F := F) idx.1
  let A : Set (EuclideanSpace ℝ (Fin m)) := π '' (E ∩ Ccap)
  have hA_sub : A ⊆ B := by
    rintro _ ⟨x, ⟨-, hxC⟩, rfl⟩; exact (sphereCapChart_sphereCapProj_of_mem_image hxC).1
  have hhA : h '' A = E ∩ Ccap := by
    ext x; simp only [A, mem_image]
    refine ⟨?_, fun hx ↦ ⟨π x, ⟨x, hx, rfl⟩, (sphereCapChart_sphereCapProj_of_mem_image hx.2).2⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    dsimp only [h, π]; rwa [(sphereCapChart_sphereCapProj_of_mem_image hy.2).2]
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := u ∘ h
  have hh_lip_A : LipschitzOnWith L₂ h A :=
    (lipschitzOnWith_sphereCapChart hF idx.1 idx.2).mono hA_sub
  have hψ_lip : LipschitzOnWith (K * L₂) ψ A :=
    (hu_lip.mono inter_subset_left).comp hh_lip_A (hhA ▸ mapsTo_image h A)
  let Ψ : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) → WithLp 2 (F × ℝ) := fun q ↦
    WithLp.toLp 2 (h q.fst, q.snd)
  let grA : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) := {WithLp.toLp 2 (z, ψ z) | z ∈ A}
  have hΨ_img : Ψ '' grA = {WithLp.toLp 2 (x, u x) | x ∈ E ∩ Ccap} := by
    ext q; simp only [Ψ, grA, ψ, Function.comp_apply, mem_image, mem_ofPred_eq]
    refine ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨h z, hhA ▸ mem_image_of_mem h hz, rfl⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩; rw [← hhA] at hx; rcases hx with ⟨z, hz, rfl⟩
    exact ⟨WithLp.toLp 2 (z, u (h z)), ⟨z, hz, rfl⟩, rfl⟩
  have hΨ_lip : LipschitzOnWith L₂ Ψ grA := by
    refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
    rcases hq₁ with ⟨z₁, hz₁, rfl⟩
    rcases hq₂ with ⟨z₂, hz₂, rfl⟩
    have hz_dist := hh_lip_A.dist_le_mul z₁ hz₁ z₂ hz₂
    have h1L₂_sq : (1 : ℝ) ≤ (L₂ : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (L₂ : ℝ) from NNReal.coe_le_coe.mpr h1L₂]
    refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, dist_eq_norm (WithLp.toLp 2 (z₁, ψ z₁)),
      mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    have hfst : ‖(Ψ (WithLp.toLp 2 (z₁, ψ z₁)) - Ψ (WithLp.toLp 2 (z₂, ψ z₂))).fst‖ ^ 2 ≤
        (L₂ : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
      change ‖h z₁ - h z₂‖ ^ 2 ≤ (L₂ : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2
      rw [← dist_eq_norm, ← dist_eq_norm, ← mul_pow]
      exact pow_le_pow_left₀ dist_nonneg hz_dist 2
    have hsnd : ‖(Ψ (WithLp.toLp 2 (z₁, ψ z₁)) - Ψ (WithLp.toLp 2 (z₂, ψ z₂))).snd‖ ^ 2 ≤
        (L₂ : ℝ) ^ 2 * ‖ψ z₁ - ψ z₂‖ ^ 2 := by
      change ‖ψ z₁ - ψ z₂‖ ^ 2 ≤ (L₂ : ℝ) ^ 2 * ‖ψ z₁ - ψ z₂‖ ^ 2
      nlinarith [sq_nonneg ‖ψ z₁ - ψ z₂‖]
    change _ ≤ (L₂ : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 + (L₂ : ℝ) ^ 2 * ‖ψ z₁ - ψ z₂‖ ^ 2
    linarith
  have hgr_bound : μH[(m : ℝ)] grA ≤ (((K * L₂ : ℝ≥0) : ℝ≥0∞) + 1) * μH[(m : ℝ)] A := by
    simpa only [finrank_euclideanSpace_fin] using hausdorffMeasure_graph_prod_le_add_one_mul hψ_lip
  have hA_meas : μH[(m : ℝ)] A ≤ μH[(m : ℝ)] E :=
    ((lipschitzWith_sphereCapProj idx.1).lipschitzOnWith.hausdorffMeasure_image_le
      m.cast_nonneg).trans (by simpa using measure_mono (inter_subset_left (t := Ccap)))
  have hKL₂ : (((K * L₂ : ℝ≥0) : ℝ≥0∞) + 1) ≤ (L₂ : ℝ≥0∞) * ((K : ℝ≥0∞) + 1) := by
    rw [ENNReal.coe_mul, mul_add, mul_one, mul_comm (K : ℝ≥0∞)]
    gcongr; exact ENNReal.one_le_coe_iff.mpr h1L₂
  calc
    μH[(m : ℝ)] {WithLp.toLp 2 (x, u x) | x ∈ E ∩ Ccap} = μH[(m : ℝ)] (Ψ '' grA) := by rw [hΨ_img]
    _ ≤ (L₂ : ℝ≥0∞) ^ m * ((((K * L₂ : ℝ≥0) : ℝ≥0∞) + 1) * μH[(m : ℝ)] A) := by
        rw [← ENNReal.rpow_natCast]
        exact (hΨ_lip.hausdorffMeasure_image_le m.cast_nonneg).trans
          (mul_le_mul_right hgr_bound _)
    _ ≤ (L₂ : ℝ≥0∞) ^ m * (((L₂ : ℝ≥0∞) * ((K : ℝ≥0∞) + 1)) * μH[(m : ℝ)] E) := by gcongr
    _ = (L₂ : ℝ≥0∞) ^ (Module.finrank ℝ F) * ((K : ℝ≥0∞) + 1) * μH[(m : ℝ)] E := by
        rw [← hmd, pow_succ]; ring

/-- Every subset `E` of the unit sphere `Metric.sphere (0 : F) 1` (`1 ≤ finrank ℝ F`) is countably
`(finrank ℝ F - 1)`-rectifiable. -/
theorem countablyRectifiable_of_subset_unitSphere (hF : 1 ≤ Module.finrank ℝ F)
    {E : Set F} (hE : E ⊆ Metric.sphere (0 : F) 1) :
    TauCeti.CountablyRectifiable (Module.finrank ℝ F - 1) E := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (by omega))
  have hsph : TauCeti.CountablyRectifiable (Module.finrank ℝ F - 1) (Metric.sphere (0 : F) 1) := by
    rw [← iUnion_sphereCapChart_closedBall_eq_unitSphere hF]
    exact TauCeti.CountablyRectifiable.iUnion fun idx ↦
      TauCeti.CountablyRectifiable.of_lipschitzOnWith
        (lipschitzOnWith_sphereCapChart hF idx.1 idx.2)
  exact hsph.mono hE

/-- **Spherical pushed-forward graph area bound**: if `Φ : WithLp 2 (F × ℝ) → Y` is `L₁`-Lipschitz
on `sphere (0 : F) 1 × [a, b]`, there exists `C₂ > 0` such that for every subset `E` of the unit
sphere and every `K`-Lipschitz function `u : F → ℝ` on `E` taking values in `[a, b]`, the
`(finrank ℝ F - 1)`-dimensional Hausdorff measure of `(fun x ↦ Φ (x, u x)) '' E` is bounded by
`C₂ * (K + 1) * μH[finrank ℝ F - 1] E`. -/
theorem exists_hausdorffMeasure_image_graph_unitSphere_le (hF : 1 ≤ Module.finrank ℝ F)
    {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {a b : ℝ} {Φ : WithLp 2 (F × ℝ) → Y} {L₁ : ℝ≥0}
    (hΦ : LipschitzOnWith L₁ Φ
      {WithLp.toLp 2 (x, t) | (x ∈ Metric.sphere (0 : F) 1) (t ∈ Icc a b)}) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ⦃E : Set F⦄, E ⊆ Metric.sphere (0 : F) 1 →
      ∀ ⦃u : F → ℝ⦄, (∀ x ∈ E, u x ∈ Icc a b) →
      ∀ ⦃K : ℝ≥0⦄, LipschitzOnWith K u E →
        μH[((Module.finrank ℝ F - 1 : ℕ) : ℝ)]
          ((fun x ↦ Φ (WithLp.toLp 2 (x, u x))) '' E) ≤
          ENNReal.ofReal C₂ * ((K : ℝ≥0∞) + 1) *
            μH[((Module.finrank ℝ F - 1 : ℕ) : ℝ)] E := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (by omega))
  let d : ℕ := Module.finrank ℝ F
  let m : ℕ := d - 1
  let L₂ : ℝ≥0 := sphereCapLipschitz F
  have hL₂_pos : 0 < (L₂ : ℝ) :=
    lt_of_lt_of_le one_pos (NNReal.coe_le_coe.mpr one_le_sphereCapLipschitz)
  let L₁' : ℝ≥0 := max L₁ 1
  have hL₁'_pos : 0 < (L₁' : ℝ) :=
    lt_of_lt_of_le one_pos (NNReal.coe_le_coe.mpr (le_max_right L₁ 1))
  let C₂ : ℝ := (2 * (d : ℝ)) * (L₁' : ℝ) ^ m * (L₂ : ℝ) ^ d
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hF
  refine ⟨C₂, by positivity, fun E hE u hu_mem K hu_lip ↦ ?_⟩
  let G : Set (WithLp 2 (F × ℝ)) := {WithLp.toLp 2 (x, u x) | x ∈ E}
  have himg_eq : ((fun x ↦ Φ (WithLp.toLp 2 (x, u x))) '' E) = Φ '' G := by
    ext y; simp [G, mem_image]
  have hG_sub : G ⊆ {WithLp.toLp 2 (x, t) | (x ∈ Metric.sphere (0 : F) 1) (t ∈ Icc a b)} := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hE hx, u x, hu_mem x hx, rfl⟩
  have hΦ_bound : μH[(m : ℝ)] (Φ '' G) ≤ (L₁' : ℝ≥0∞) ^ m * μH[(m : ℝ)] G := by
    refine ((hΦ.mono hG_sub).hausdorffMeasure_image_le m.cast_nonneg).trans ?_
    rw [ENNReal.rpow_natCast]
    gcongr; exact le_max_left L₁ 1
  let Ccap : Fin d × Bool → Set F := fun idx ↦
    sphereCapChart (F := F) idx.1 idx.2 '' closedBall 0 (sphereCapRadius F)
  have hE_cover : E = ⋃ idx : Fin d × Bool, E ∩ Ccap idx := by
    rw [← inter_iUnion, iUnion_sphereCapChart_closedBall_eq_unitSphere hF, inter_eq_left.mpr hE]
  have hG_cover : G = ⋃ idx : Fin d × Bool, {WithLp.toLp 2 (x, u x) | x ∈ E ∩ Ccap idx} := by
    ext q; simp only [G, mem_ofPred_eq, mem_iUnion]
    refine ⟨?_, fun ⟨idx, x, hx_idx, hq⟩ ↦ ⟨x, hx_idx.1, hq⟩⟩
    rintro ⟨x, hx, rfl⟩; rw [hE_cover, mem_iUnion] at hx
    rcases hx with ⟨idx, hx_idx⟩; exact ⟨idx, x, hx_idx, rfl⟩
  have hG_bound :
      μH[(m : ℝ)] G ≤
        ((2 * d : ℕ) : ℝ≥0∞) * ((L₂ : ℝ≥0∞) ^ d * ((K : ℝ≥0∞) + 1) * μH[(m : ℝ)] E) := by
    rw [hG_cover]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun idx _ ↦
      hausdorffMeasure_graph_unitSphere_inter_cap_le hF hu_lip idx).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast [d, m, L₂]; ring
  have hconst_eq :
      (L₁' : ℝ≥0∞) ^ m * ((2 * d : ℕ) : ℝ≥0∞) * (L₂ : ℝ≥0∞) ^ d = ENNReal.ofReal C₂ := by
    dsimp only [C₂]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hL₁'_pos.le, ENNReal.ofReal_pow hL₂_pos.le, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal, show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
    ring
  rw [himg_eq]
  calc
    μH[(m : ℝ)] (Φ '' G) ≤ (L₁' : ℝ≥0∞) ^ m * μH[(m : ℝ)] G := hΦ_bound
    _ ≤ (L₁' : ℝ≥0∞) ^ m *
          (((2 * d : ℕ) : ℝ≥0∞) * ((L₂ : ℝ≥0∞) ^ d * ((K : ℝ≥0∞) + 1) * μH[(m : ℝ)] E)) := by
        gcongr
    _ = ENNReal.ofReal C₂ * ((K : ℝ≥0∞) + 1) * μH[(m : ℝ)] E := by rw [← hconst_eq]; ring

/-- Finiteness of `(finrank ℝ F - 1)`-dimensional Hausdorff measure of the unit sphere
`Metric.sphere (0 : F) 1`. -/
theorem hausdorffMeasure_unitSphere_lt_top (hF : 1 ≤ Module.finrank ℝ F) :
    μH[((Module.finrank ℝ F - 1 : ℕ) : ℝ)] (Metric.sphere (0 : F) 1) < ⊤ := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (by omega))
  let m := Module.finrank ℝ F - 1
  let B : Set (EuclideanSpace ℝ (Fin m)) := closedBall 0 (sphereCapRadius F)
  have hB_fin : μH[(m : ℝ)] B < ⊤ := by
    rw [← Measure.euclideanHausdorffMeasure_lt_top_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact measure_closedBall_lt_top
  rw [← iUnion_sphereCapChart_closedBall_eq_unitSphere hF]
  refine (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun idx _ ↦ ?_)
  refine ((lipschitzOnWith_sphereCapChart hF idx.1 idx.2).hausdorffMeasure_image_le
    m.cast_nonneg).trans_lt ?_
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hB_fin

/-- Positivity of `(finrank ℝ F - 1)`-dimensional Hausdorff measure of the unit sphere
`Metric.sphere (0 : F) 1` when `1 ≤ finrank ℝ F`. -/
theorem hausdorffMeasure_unitSphere_pos (hF : 1 ≤ Module.finrank ℝ F) :
    0 < μH[((Module.finrank ℝ F - 1 : ℕ) : ℝ)] (Metric.sphere (0 : F) 1) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (by omega))
  let m := Module.finrank ℝ F - 1
  let B : Set (EuclideanSpace ℝ (Fin m)) := closedBall 0 (sphereCapRadius F)
  let i₀ : Fin (Module.finrank ℝ F) := ⟨0, hF⟩
  have hB_pos : 0 < μH[(m : ℝ)] B := by
    by_contra! hzero
    have hvol0 : volume B = 0 := by
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        Measure.euclideanHausdorffMeasure_eq_zero_iff]
      exact nonpos_iff_eq_zero.mp hzero
    exact ((measure_ball_pos volume 0 (sphereCapRadius_pos hF)).trans_le
      (measure_mono ball_subset_closedBall)).ne' hvol0
  have himg : sphereCapProj (F := F) i₀ '' (sphereCapChart (F := F) i₀ true '' B) = B := by
    ext z; simp [mem_image]
  have hle : μH[(m : ℝ)] B ≤ μH[(m : ℝ)] (sphereCapChart (F := F) i₀ true '' B) := by
    nth_rw 1 [← himg]
    exact ((lipschitzWith_sphereCapProj i₀).lipschitzOnWith.hausdorffMeasure_image_le
      m.cast_nonneg).trans_eq (by simp)
  exact (hB_pos.trans_le hle).trans_le
    (measure_mono (sphereCapChart_image_closedBall_subset_unitSphere hF i₀ true))

/-- **Spherical upper Minkowski content bound** (`Metric.cthickening` form): if `Z` is a finitely
Federer `(finrank ℝ F - 1 - k)`-rectifiable subset of `Metric.sphere (0 : F) 1` with
`k ≤ finrank ℝ F - 1`, there exists `C > 0` such that the `(finrank ℝ F - 1)`-dimensional Hausdorff
measure of `{p ∈ sphere 0 1 | p ∈ cthickening δ Z}` is at most `C * δ ^ k` for all `δ ∈ (0, 1)`. -/
theorem exists_hausdorffMeasure_unitSphere_cthickening_le (hF : 1 ≤ Module.finrank ℝ F)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ F - 1) {Z : Set F}
    (hZ_sub : Z ⊆ Metric.sphere (0 : F) 1)
    (hZ_rect : IsFiniteFedererRectifiable (Module.finrank ℝ F - 1 - k) Z) :
    ∃ C > 0, ∀ δ ∈ Ioo (0 : ℝ) 1,
      μH[((Module.finrank ℝ F - 1 : ℕ) : ℝ)]
        {p ∈ Metric.sphere (0 : F) 1 | p ∈ Metric.cthickening δ Z} ≤
        ENNReal.ofReal (C * δ ^ k) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (by omega))
  rcases Z.eq_empty_or_nonempty with rfl | _hZne
  · exact ⟨1, one_pos, fun δ _ ↦ by simp⟩
  let d := Module.finrank ℝ F
  let m := d - 1
  let B : Set (EuclideanSpace ℝ (Fin m)) := closedBall 0 (sphereCapRadius F)
  let Ccap : Fin d × Bool → Set F := fun idx ↦ sphereCapChart (F := F) idx.1 idx.2 '' B
  let L₂ : ℝ≥0 := sphereCapLipschitz F
  let δ₀ : ℝ := sphereCapLebesgueNumber F
  have hδ₀_pos : 0 < δ₀ := sphereCapLebesgueNumber_pos hF
  have hk_m : k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by rwa [finrank_euclideanSpace_fin]
  have hchart_tube (idx : Fin d × Bool) :
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < δ₀ →
        μH[(m : ℝ)] (Metric.cthickening ε (sphereCapProj idx.1 '' (Z ∩ Ccap idx))) ≤
          ENNReal.ofReal (c * ε ^ k) := by
    have hrect_idx :
        IsFiniteFedererRectifiable (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) - k)
          (sphereCapProj idx.1 '' (Z ∩ Ccap idx)) := by
      rw [finrank_euclideanSpace_fin]
      exact (hZ_rect.subset inter_subset_left).image_lipschitzWith
        (lipschitzWith_sphereCapProj idx.1)
    simpa only [finrank_euclideanSpace_fin] using
      hrect_idx.exists_hausdorffMeasure_cthickening_le hk_m hδ₀_pos
  choose c hc_pos hc_bound using hchart_tube
  let C_small : ℝ := 1 + ∑ idx : Fin d × Bool, (L₂ : ℝ) ^ m * c idx * (2 : ℝ) ^ k
  have hC_small_pos : 0 < C_small := by
    have : 0 ≤ ∑ idx : Fin d × Bool, (L₂ : ℝ) ^ m * c idx * (2 : ℝ) ^ k :=
      Finset.sum_nonneg fun idx _ ↦ by have := (hc_pos idx).le; positivity
    linarith
  let δ₁ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀_pos) (by norm_num)
  let M_sph : ℝ := (μH[(m : ℝ)] (Metric.sphere (0 : F) 1)).toReal
  have hM_nonneg : 0 ≤ M_sph := ENNReal.toReal_nonneg
  have hM_eq : μH[(m : ℝ)] (Metric.sphere (0 : F) 1) = ENNReal.ofReal M_sph :=
    (ENNReal.ofReal_toReal (hausdorffMeasure_unitSphere_lt_top hF).ne).symm
  let C : ℝ := max C_small (M_sph / δ₁ ^ k + 1)
  refine ⟨C, lt_of_lt_of_le hC_small_pos (le_max_left _ _), fun δ hδ ↦ ?_⟩
  rcases lt_or_ge δ δ₁ with hδ_lt | hδ_ge
  · have h2δ_pos : 0 < 2 * δ := by linarith [hδ.1]
    have h2δ_lt : 2 * δ < δ₀ := by linarith [lt_of_lt_of_le hδ_lt (min_le_left _ _)]
    calc
      μH[(m : ℝ)] {p ∈ Metric.sphere (0 : F) 1 | p ∈ Metric.cthickening δ Z}
          ≤ ∑ idx : Fin d × Bool,
              μH[(m : ℝ)] (sphereCapChart (F := F) idx.1 idx.2 ''
                (B ∩ Metric.cthickening (2 * δ) (sphereCapProj idx.1 '' (Z ∩ Ccap idx)))) :=
            (measure_mono (unitSphere_cthickening_subset_iUnion_cap hF hZ_sub hδ.1 h2δ_lt)).trans
              (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ idx : Fin d × Bool,
            ENNReal.ofReal (((L₂ : ℝ) ^ m * c idx * (2 : ℝ) ^ k) * δ ^ k) := by
            refine Finset.sum_le_sum fun idx _ ↦ ?_
            let T_idx : Set (EuclideanSpace ℝ (Fin m)) :=
              Metric.cthickening (2 * δ) (sphereCapProj idx.1 '' (Z ∩ Ccap idx))
            have hlip := (lipschitzOnWith_sphereCapChart hF idx.1 idx.2).mono
              (inter_subset_left (s := B) (t := T_idx))
            have h1 := (hlip.hausdorffMeasure_image_le m.cast_nonneg).trans
              (mul_le_mul_right (measure_mono (inter_subset_right (s := B) (t := T_idx))) _)
            rw [ENNReal.rpow_natCast] at h1
            refine h1.trans ?_
            calc
              (L₂ : ℝ≥0∞) ^ m * μH[(m : ℝ)] T_idx
                  ≤ ENNReal.ofReal ((L₂ : ℝ) ^ m) * ENNReal.ofReal (c idx * (2 * δ) ^ k) := by
                    rw [ENNReal.ofReal_pow L₂.coe_nonneg, ENNReal.ofReal_coe_nnreal]
                    exact mul_le_mul_right (hc_bound idx (2 * δ) h2δ_pos h2δ_lt) _
              _ = ENNReal.ofReal (((L₂ : ℝ) ^ m * c idx * (2 : ℝ) ^ k) * δ ^ k) := by
                    rw [← ENNReal.ofReal_mul (by positivity), mul_pow]; ring_nf
      _ = ENNReal.ofReal
            (∑ idx : Fin d × Bool, ((L₂ : ℝ) ^ m * c idx * (2 : ℝ) ^ k) * δ ^ k) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro idx _; have := (hc_pos idx).le; have := hδ.1.le; positivity
      _ ≤ ENNReal.ofReal (C * δ ^ k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.sum_mul]
            have hleC : (∑ idx : Fin d × Bool, (L₂ : ℝ) ^ m * c idx * (2 : ℝ) ^ k) ≤ C :=
              (show _ ≤ C_small by dsimp only [C_small]; linarith).trans (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right hleC (pow_nonneg hδ.1.le k)
  · have hM_le : M_sph ≤ C * δ ^ k := by
      calc
        M_sph = (M_sph / δ₁ ^ k) * δ₁ ^ k :=
          (div_mul_cancel₀ _ (pow_ne_zero k hδ₁_pos.ne')).symm
        _ ≤ (M_sph / δ₁ ^ k) * δ ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₁_pos.le hδ_ge k) (by positivity)
        _ ≤ C * δ ^ k :=
          mul_le_mul_of_nonneg_right ((by linarith : M_sph / δ₁ ^ k ≤ M_sph / δ₁ ^ k + 1).trans
            (le_max_right _ _)) (pow_nonneg hδ.1.le k)
    exact (measure_mono (sep_subset (Metric.sphere (0 : F) 1) _)).trans
      (hM_eq.trans_le (ENNReal.ofReal_le_ofReal hM_le))

/-- **Spherical upper Minkowski content bound** (`Metric.infDist` form): for any nonempty finitely
Federer `(finrank ℝ F - 1 - k)`-rectifiable subset `Z ⊆ Metric.sphere (0 : F) 1` with
`k ≤ finrank ℝ F - 1`, there exists `C > 0` such that the `(finrank ℝ F - 1)`-dimensional Hausdorff
measure of `{p ∈ sphere 0 1 | infDist p Z ≤ δ}` is at most `C * δ ^ k` for all `δ ∈ (0, 1)`. -/
theorem exists_hausdorffMeasure_unitSphere_infDist_le (hF : 1 ≤ Module.finrank ℝ F)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ F - 1) {Z : Set F}
    (hZ_sub : Z ⊆ Metric.sphere (0 : F) 1)
    (hZ_rect : IsFiniteFedererRectifiable (Module.finrank ℝ F - 1 - k) Z)
    (hZne : Z.Nonempty) :
    ∃ C > 0, ∀ δ ∈ Ioo (0 : ℝ) 1,
      μH[((Module.finrank ℝ F - 1 : ℕ) : ℝ)]
        {p ∈ Metric.sphere (0 : F) 1 | Metric.infDist p Z ≤ δ} ≤
        ENNReal.ofReal (C * δ ^ k) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_hausdorffMeasure_unitSphere_cthickening_le hF hk hZ_sub hZ_rect
  refine ⟨C, hC_pos, fun δ hδ ↦ ?_⟩
  have heq :
      {p ∈ Metric.sphere (0 : F) 1 | Metric.infDist p Z ≤ δ} =
        {p ∈ Metric.sphere (0 : F) 1 | p ∈ Metric.cthickening δ Z} := by
    ext p
    simp only [mem_ofPred_eq, Metric.mem_cthickening_iff, Metric.infDist, and_congr_right_iff]
    exact fun _ ↦
      ⟨fun h ↦ (ENNReal.ofReal_toReal (Metric.infEDist_ne_top hZne)).symm.trans_le
        (ENNReal.ofReal_le_ofReal h),
       fun h ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal hδ.1.le)⟩
  rw [heq]; exact hC δ hδ

/-- The unit sphere `Metric.sphere (0 : F) 1` in any finite-dimensional real inner product space `F`
with `1 ≤ finrank ℝ F` is Euclidean `(finrank ℝ F - 1)`-rectifiable. -/
theorem isEuclideanRectifiable_unitSphere (hF : 1 ≤ Module.finrank ℝ F) :
    IsEuclideanRectifiable (Module.finrank ℝ F - 1) (Metric.sphere (0 : F) 1) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (by omega))
  exact isEuclideanRectifiable_iff_countablyRectifiable.mpr
    ⟨hausdorffMeasure_unitSphere_lt_top hF,
      countablyRectifiable_of_subset_unitSphere hF Subset.rfl⟩

/-- Every subset of `Metric.sphere (0 : F) 1` (`1 ≤ finrank ℝ F`) is Euclidean
`(finrank ℝ F - 1)`-rectifiable. -/
theorem IsEuclideanRectifiable.of_subset_unitSphere (hF : 1 ≤ Module.finrank ℝ F)
    {E : Set F} (hE : E ⊆ Metric.sphere (0 : F) 1) :
    IsEuclideanRectifiable (Module.finrank ℝ F - 1) E :=
  (isEuclideanRectifiable_unitSphere hF).mono hE

end Consequences

/-! ### Concrete Unit-Circle Witnesses and `Z.Nonempty` Sharpness -/

section Witness

/-- Concrete witness in `EuclideanSpace ℝ (Fin 2)`: the planar unit circle `S¹` has strictly
positive and finite `1`-dimensional Hausdorff measure and is Euclidean `1`-rectifiable. -/
theorem isEuclideanRectifiable_unitSphere_fin_two :
    let F := EuclideanSpace ℝ (Fin 2)
    0 < μH[(1 : ℝ)] (Metric.sphere (0 : F) 1) ∧
      μH[(1 : ℝ)] (Metric.sphere (0 : F) 1) < ⊤ ∧
      IsEuclideanRectifiable 1 (Metric.sphere (0 : F) 1) := by
  dsimp only
  let F := EuclideanSpace ℝ (Fin 2)
  have hF : 1 ≤ Module.finrank ℝ F := by rw [finrank_euclideanSpace_fin]; omega
  have hm : Module.finrank ℝ F - 1 = 1 := by rw [finrank_euclideanSpace_fin]
  have hpos := hausdorffMeasure_unitSphere_pos hF
  have hfin := hausdorffMeasure_unitSphere_lt_top hF
  have hrect := isEuclideanRectifiable_unitSphere hF
  rw [hm, Nat.cast_one] at hpos hfin
  rw [hm] at hrect
  exact ⟨hpos, hfin, hrect⟩

/-- Concrete spherical tube-bound witness on `S¹ ⊆ EuclideanSpace ℝ (Fin 2)`: the singleton
`{(1, 0)}` on `S¹` is finitely Federer `0`-rectifiable (`k = 1`) and nonempty, and its `δ`-cap on
`S¹` has positive `1`-dimensional Hausdorff measure bounded by `C * δ` for all `δ ∈ (0, 1)`. -/
theorem hausdorffMeasure_unitSphere_infDist_singleton_fin_two :
    let F := EuclideanSpace ℝ (Fin 2)
    let e₀ : F := EuclideanSpace.single 0 1
    let Z : Set F := {e₀}
    Z ⊆ Metric.sphere (0 : F) 1 ∧
      IsFiniteFedererRectifiable (Module.finrank ℝ F - 1 - 1) Z ∧
      Z.Nonempty ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1,
        0 < μH[(1 : ℝ)] {p ∈ Metric.sphere (0 : F) 1 | Metric.infDist p Z ≤ δ}) ∧
      ∃ C > 0, ∀ δ ∈ Ioo (0 : ℝ) 1,
        μH[(1 : ℝ)] {p ∈ Metric.sphere (0 : F) 1 | Metric.infDist p Z ≤ δ} ≤
          ENNReal.ofReal (C * δ ^ 1) := by
  dsimp only
  let F := EuclideanSpace ℝ (Fin 2)
  let e₀ : F := EuclideanSpace.single 0 1
  let Z : Set F := {e₀}
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl, PiLp.norm_single, norm_one]
  have hZ_sub : Z ⊆ Metric.sphere (0 : F) 1 := by
    rintro x rfl; exact mem_sphere_zero_iff_norm.mpr he₀_norm
  have hF : 1 ≤ Module.finrank ℝ F := by rw [finrank_euclideanSpace_fin]; omega
  have hk : (1 : ℕ) ≤ Module.finrank ℝ F - 1 := by rw [finrank_euclideanSpace_fin]
  have hZ_rect : IsFiniteFedererRectifiable (Module.finrank ℝ F - 1 - 1) Z := by
    rw [finrank_euclideanSpace_fin]; exact isFiniteFedererRectifiable_singleton 0 e₀
  have hZne : Z.Nonempty := singleton_nonempty e₀
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_hausdorffMeasure_unitSphere_infDist_le hF hk hZ_sub hZ_rect hZne
  have hm : ((Module.finrank ℝ F - 1 : ℕ) : ℝ) = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [hm] at hC
  refine ⟨hZ_sub, hZ_rect, hZne, fun δ hδ ↦ ?_, C, hC_pos, hC⟩
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ.1
  have hη_lt_one : η < 1 := by dsimp only [η]; linarith [hδ.2]
  let γ : ℝ → F := fun t ↦ WithLp.toLp 2 ![Real.sqrt (1 - t ^ 2), t]
  have hγ_mem {t : ℝ} (ht : t ∈ Icc 0 η) :
      γ t ∈ {p ∈ Metric.sphere (0 : F) 1 | Metric.infDist p Z ≤ δ} := by
    have ht_le : t ≤ η := ht.2
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t ^ 2 := by nlinarith
    have hγ0 : γ t 0 = Real.sqrt (1 - t ^ 2) := rfl
    have hγ1 : γ t 1 = t := rfl
    have hnorm_sq : ‖γ t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hγ0, hγ1, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt ht1]
      ring
    refine ⟨mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg (γ t)]), ?_⟩
    rw [Metric.infDist_singleton]
    refine (sq_le_sq₀ dist_nonneg hδ.1.le).mp ?_
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    have h0 : e₀ 0 = 1 := by simp [e₀]
    have h1 : e₀ 1 = 0 := by simp [e₀]
    have hle1 : Real.sqrt (1 - t ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
    have hfst : dist (γ t 0) (e₀ 0) = 1 - Real.sqrt (1 - t ^ 2) := by
      rw [hγ0, h0, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    have hsnd : dist (γ t 1) (e₀ 1) = t := by
      rw [hγ1, h1, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    rw [hfst, hsnd]
    have hsqrt_ge : 1 - t ^ 2 ≤ Real.sqrt (1 - t ^ 2) :=
      (Real.le_sqrt ht1 ht1).mpr (by nlinarith)
    have hsq1 : (1 - Real.sqrt (1 - t ^ 2)) ^ 2 ≤ (t ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [show t ≤ δ / 2 from ht_le, hδ.2]
  let π₁ : F → ℝ := fun p ↦ p 1
  have hπ₁_lip : LipschitzWith 1 π₁ :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [NNReal.coe_one, one_mul]; exact PiLp.norm_apply_le (p - q) 1
  have hIcc_sub : Icc 0 η ⊆ π₁ '' {p ∈ Metric.sphere (0 : F) 1 | Metric.infDist p Z ≤ δ} :=
    fun t ht ↦ ⟨γ t, hγ_mem ht, rfl⟩
  have hIcc_pos : 0 < μH[(1 : ℝ)] (Icc (0 : ℝ) η) := by
    rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_pos]
    exact hη_pos
  exact (hIcc_pos.trans_le (measure_mono hIcc_sub)).trans_le <|
    (hπ₁_lip.lipschitzOnWith.hausdorffMeasure_image_le zero_le_one).trans_eq
      (by dsimp only [Z, e₀]; simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul]; rfl)

/-- Sharpness of `(hZne : Z.Nonempty)` in `exists_hausdorffMeasure_unitSphere_infDist_le`:
because `Metric.infDist p ∅ = 0`, `{p ∈ S¹ | Metric.infDist p ∅ ≤ δ}` equals the full unit circle
`S¹` of positive `1`-dimensional Hausdorff measure and cannot be `O(δ)` as `δ → 0⁺`. -/
theorem not_exists_hausdorffMeasure_unitSphere_infDist_empty_le :
    let F := EuclideanSpace ℝ (Fin 2)
    ¬ ∃ C > 0, ∀ δ ∈ Ioo (0 : ℝ) 1,
      μH[(1 : ℝ)]
        {p ∈ Metric.sphere (0 : F) 1 | Metric.infDist p (∅ : Set F) ≤ δ} ≤
        ENNReal.ofReal (C * δ ^ 1) := by
  dsimp only
  let F := EuclideanSpace ℝ (Fin 2)
  rintro ⟨C, hC_pos, hC⟩
  have hsph := isEuclideanRectifiable_unitSphere_fin_two
  let M : ℝ := (μH[(1 : ℝ)] (Metric.sphere (0 : F) 1)).toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hsph.1.ne' hsph.2.1.ne
  let δ : ℝ := min (1 / 2) (M / (2 * C))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hset :
      {p ∈ Metric.sphere (0 : F) 1 | Metric.infDist p (∅ : Set F) ≤ δ} =
        Metric.sphere (0 : F) 1 := by ext p; simp [Metric.infDist_empty, hδ_pos.le]
  have hbound := hC δ ⟨hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  rw [hset, pow_one] at hbound
  have hreal : M ≤ C * δ := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ C * δ)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  have hCδ : C * δ ≤ M / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq (by field_simp)
  linarith

end Witness

end MeasureTheory

end
