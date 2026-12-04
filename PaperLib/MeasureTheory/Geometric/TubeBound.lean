module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Federer `m`-Rectifiability and Upper Minkowski Content Tube Bounds

This module formalizes Federer's finite-parameterization notion of `m`-rectifiability
(H. Federer, *Geometric Measure Theory*, Springer, 1996, Definition 3.2.14) and the upper
Minkowski content tube estimate (Federer, Theorem 3.2.39).

A subset `S` of a pseudometric space `E` is **Federer `m`-rectifiable** (`IsFedererRectifiable m S`)
if `S = ∅` or `S = f '' A` for a bounded subset `A ⊆ EuclideanSpace ℝ (Fin m)` and a globally
Lipschitz map `f : EuclideanSpace ℝ (Fin m) → E`. Taking finite unions gives
`IsFiniteFedererRectifiable m S`, which coincides with `IsFedererRectifiable m S` whenever `1 ≤ m`
(in finite-dimensional normed spaces, separated bounded domains in `ℝ^m` glue via componentwise
Lipschitz extension), whereas for `m = 0` the single-patch notion characterizes subsingletons
(`S.Subsingleton`) and the finite-union notion characterizes finite sets (`S.Finite`).

For any finite union `S` of Federer `(n - k)`-rectifiable subsets of an `n`-dimensional real inner
product space `E` (`k ≤ n`) and any scale cutoff `ε₀ > 0`, covering the closure of each bounded
parameter domain by a cubic grid of mesh `O(ε)` yields a cover of the closed `ε`-thickening
`Metric.cthickening ε S` by `O(ε ^ (-(n - k)))` balls of radius `2 * ε` in `E`, giving volume and
Hausdorff measure bounds `O(ε ^ k)` for all `0 < ε < ε₀`.

For `S.Nonempty`, `Metric.cthickening ε S` equals `{x : E | Metric.infDist x S ≤ ε}`. Because
Mathlib totalizes `Metric.infDist x ∅ = 0`, `{x : E | Metric.infDist x ∅ ≤ ε} = Set.univ` has
infinite `n`-dimensional measure when `0 < n` and `0 < ε`; hence the `Metric.infDist` tube
theorems require `S.Nonempty`, while the `Metric.cthickening` theorems hold unconditionally.

## Main declarations

* `MeasureTheory.IsFedererRectifiable`, `MeasureTheory.isFedererRectifiable_def`,
  `MeasureTheory.isFedererRectifiable_iff`, `MeasureTheory.isFedererRectifiable_empty`,
  `MeasureTheory.IsFedererRectifiable.image_lipschitzOnWith`,
  `MeasureTheory.isFedererRectifiable_iff_exists_subtype`.
* `MeasureTheory.IsFiniteFedererRectifiable`, `MeasureTheory.isFiniteFedererRectifiable_def`,
  `MeasureTheory.IsFedererRectifiable.isFiniteFedererRectifiable`,
  `MeasureTheory.IsFiniteFedererRectifiable.union`,
  `MeasureTheory.IsFiniteFedererRectifiable.image_lipschitzOnWith`,
  `MeasureTheory.isFiniteFedererRectifiable_iff_isFedererRectifiable`.
* `MeasureTheory.IsFiniteFedererRectifiable.exists_hausdorffMeasure_cthickening_le`,
  `MeasureTheory.IsFiniteFedererRectifiable.exists_euclideanHausdorffMeasure_cthickening_le`,
  `MeasureTheory.IsFiniteFedererRectifiable.exists_volume_cthickening_le`: unconditional
  `O(ε ^ k)` upper Minkowski content bounds for closed `ε`-thickenings (with
  `IsFedererRectifiable.*` counterparts).
* `MeasureTheory.IsFiniteFedererRectifiable.exists_hausdorffMeasure_tube_le`,
  `MeasureTheory.IsFiniteFedererRectifiable.exists_euclideanHausdorffMeasure_tube_le`,
  `MeasureTheory.IsFiniteFedererRectifiable.exists_volume_tube_le`: `Metric.infDist` tube bounds
  for nonempty sets (with `IsFedererRectifiable.*` counterparts).
* `MeasureTheory.hausdorffMeasure_tube_empty_eq_top`: guard witness for `Metric.infDist x ∅ = 0`.
* `MeasureTheory.hausdorffMeasure_tube_segment_fin_two`,
  `MeasureTheory.hausdorffMeasure_tube_singleton_fin_two`,
  `MeasureTheory.isFiniteFedererRectifiable_pair_not_isFedererRectifiable`,
  `MeasureTheory.hausdorffMeasure_tube_closedBall_fin_two`: concrete witnesses in `ℝ²` for
  `k = 1`, `k = 2`, and `k = 0`.

## Source correspondence

* H. Federer, *Geometric Measure Theory*, Springer, 1996, Definition 3.2.14 and Theorem 3.2.39.
-/

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Module Set
open scoped ENNReal NNReal

namespace MeasureTheory

section FedererRectifiable

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- A subset `S` of a pseudometric space `E` is **Federer `m`-rectifiable** if it is empty or the
image of a bounded subset of `EuclideanSpace ℝ (Fin m)` under a globally Lipschitz map. -/
def IsFedererRectifiable (m : ℕ) (S : Set E) : Prop :=
  S = ∅ ∨ ∃ (A : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → E)
    (K : ℝ≥0), Bornology.IsBounded A ∧ LipschitzWith K f ∧ S = f '' A

/-- Definitional unfolding of `MeasureTheory.IsFedererRectifiable`. -/
theorem isFedererRectifiable_def (m : ℕ) (S : Set E) :
    IsFedererRectifiable m S =
      (S = ∅ ∨ ∃ (A : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → E)
        (K : ℝ≥0), Bornology.IsBounded A ∧ LipschitzWith K f ∧ S = f '' A) :=
  rfl

/-- Unfolding equivalence for `MeasureTheory.IsFedererRectifiable`. -/
theorem isFedererRectifiable_iff {m : ℕ} {S : Set E} :
    IsFedererRectifiable m S ↔
      S = ∅ ∨ ∃ (A : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → E)
        (K : ℝ≥0), Bornology.IsBounded A ∧ LipschitzWith K f ∧ S = f '' A :=
  Iff.rfl

/-- The empty set is Federer `m`-rectifiable for every `m`. -/
@[simp]
theorem isFedererRectifiable_empty (m : ℕ) : IsFedererRectifiable m (∅ : Set E) :=
  Or.inl rfl

/-- Every singleton is Federer `m`-rectifiable for every `m`. -/
theorem isFedererRectifiable_singleton (m : ℕ) (x : E) : IsFedererRectifiable m ({x} : Set E) :=
  Or.inr ⟨{0}, fun _ ↦ x, 0, Bornology.isBounded_singleton, LipschitzWith.const' x, by simp⟩

/-- In a nonempty pseudometric space, Federer `m`-rectifiability is equivalent to being the image
of a bounded subset of `ℝ^m` under a globally Lipschitz map. -/
theorem isFedererRectifiable_iff_exists_of_nonempty [Nonempty E] {m : ℕ} {S : Set E} :
    IsFedererRectifiable m S ↔
      ∃ (A : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → E) (K : ℝ≥0),
        Bornology.IsBounded A ∧ LipschitzWith K f ∧ S = f '' A := by
  refine ⟨?_, Or.inr⟩
  rintro (rfl | h)
  · refine ⟨∅, fun _ ↦ Classical.arbitrary E, 0, Bornology.isBounded_empty,
      LipschitzWith.const' _, by simp⟩
  · exact h

/-- Any subset of a Federer `m`-rectifiable set is Federer `m`-rectifiable. -/
theorem IsFedererRectifiable.subset {m : ℕ} {S T : Set E}
    (hS : IsFedererRectifiable m S) (hTS : T ⊆ S) : IsFedererRectifiable m T := by
  rcases hS with rfl | ⟨A, f, K, hA, hf, rfl⟩
  · simp [subset_empty_iff.mp hTS]
  · refine Or.inr ⟨A ∩ f ⁻¹' T, f, K, hA.subset inter_subset_left, hf, ?_⟩
    rw [image_inter_preimage, inter_eq_right.mpr hTS]

/-- Every Federer `m`-rectifiable set is bounded. -/
theorem IsFedererRectifiable.isBounded {m : ℕ} {S : Set E} (hS : IsFedererRectifiable m S) :
    Bornology.IsBounded S := by
  rcases hS with rfl | ⟨A, f, K, hA, hf, rfl⟩
  · exact Bornology.isBounded_empty
  · exact hf.isBounded_image hA

/-- The image of a Federer `m`-rectifiable set under a globally Lipschitz map is Federer
`m`-rectifiable. -/
theorem IsFedererRectifiable.image_lipschitzWith {m : ℕ} {S : Set E}
    (hS : IsFedererRectifiable m S) {g : E → F} {L : ℝ≥0} (hg : LipschitzWith L g) :
    IsFedererRectifiable m (g '' S) := by
  rcases hS with rfl | ⟨A, f, K, hA, hf, rfl⟩
  · simp
  · refine Or.inr ⟨A, g ∘ f, L * K, hA, hg.comp hf, ?_⟩
    rw [image_image]
    rfl

/-- A set is Federer `0`-rectifiable if and only if it is a subsingleton. -/
theorem isFedererRectifiable_zero_iff {S : Set E} :
    IsFedererRectifiable 0 S ↔ S.Subsingleton := by
  constructor
  · rintro (rfl | ⟨A, f, -, -, -, rfl⟩)
    · exact subsingleton_empty
    · exact (subsingleton_univ.anti (subset_univ A)).image f
  · intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact isFedererRectifiable_empty 0
    · rw [hS.eq_singleton_of_mem hx]
      exact isFedererRectifiable_singleton 0 x

private lemma lipschitzWith_castLE {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin m₂) ↦
      WithLp.toLp 2 fun i : Fin m₁ ↦ y (Fin.castLE hm i)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg,
    EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  have hle : ∑ i : Fin m₁, dist (x (Fin.castLE hm i)) (y (Fin.castLE hm i)) ^ 2 ≤
      ∑ j : Fin m₂, dist (x j) (y j) ^ 2 :=
    (Finset.sum_image (f := fun j : Fin m₂ ↦ dist (x j) (y j) ^ 2)
      fun _ _ _ _ h ↦ Fin.castLE_injective hm h).symm.trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
  simpa using hle

private lemma lipschitzWith_padZero {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin m₁) ↦
      WithLp.toLp 2 fun j : Fin m₂ ↦ if h : (j : ℕ) < m₁ then x ⟨j, h⟩ else 0) := by
  classical
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · exact LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Subsingleton.elim x y]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg,
    EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  have hsum :
      (∑ j : Fin m₂,
          dist (if h : (j : ℕ) < m₁ then x ⟨j, h⟩ else 0)
            (if h : (j : ℕ) < m₁ then y ⟨j, h⟩ else 0) ^ 2) =
        ∑ i : Fin m₁, dist (x i) (y i) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : Fin m₂ ↦ (j : ℕ) < m₁)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin m₂ ↦ ¬(j : ℕ) < m₁),
        dist (if h : (j : ℕ) < m₁ then x ⟨j, h⟩ else 0)
          (if h : (j : ℕ) < m₁ then y ⟨j, h⟩ else 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
    rw [hz, add_zero]
    refine Finset.sum_nbij' (fun j ↦ if h : (j : ℕ) < m₁ then ⟨j, h⟩ else ⟨0, hm₁⟩)
      (Fin.castLE hm) (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩)
      (fun j hj ↦ by ext; simp [(Finset.mem_filter.1 hj).2])
      (fun i _ ↦ by ext; simp [i.isLt]) (fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2])
  simpa using hsum.le

/-- Federer `m`-rectifiability is monotone in the dimension `m`. -/
theorem IsFedererRectifiable.mono_dim {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {S : Set E}
    (hS : IsFedererRectifiable m₁ S) : IsFedererRectifiable m₂ S := by
  rcases hS with rfl | ⟨A, f, K, hA, hf, rfl⟩
  · exact isFedererRectifiable_empty m₂
  · refine Or.inr ⟨(fun x ↦ WithLp.toLp 2 fun j ↦
        if h : (j : ℕ) < m₁ then x ⟨j, h⟩ else 0) '' A,
      f ∘ fun y ↦ WithLp.toLp 2 fun i ↦ y (Fin.castLE hm i),
      K * 1, (lipschitzWith_padZero hm).isBounded_image hA,
      hf.comp (lipschitzWith_castLE hm), ?_⟩
    rw [image_image]
    exact (image_congr fun x _ ↦ congrArg f (by ext i; simp [i.isLt])).symm

end FedererRectifiable

section FiniteDimensional

/-- The image of a Federer `m`-rectifiable set under a map Lipschitz on that set (into a
finite-dimensional real normed space) is Federer `m`-rectifiable. -/
theorem IsFedererRectifiable.image_lipschitzOnWith {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {S : Set E} (hS : IsFedererRectifiable m S) {g : E → F} {L : ℝ≥0}
    (hg : LipschitzOnWith L g S) : IsFedererRectifiable m (g '' S) := by
  rcases hS with rfl | ⟨A, f, K, hA, hf, rfl⟩
  · simp
  · have hcomp : LipschitzOnWith (L * K) (g ∘ f) A :=
      hg.comp hf.lipschitzOnWith (mapsTo_image f A)
    obtain ⟨h, hh, heq⟩ := hcomp.extend_finite_dimension
    refine Or.inr ⟨A, h, _, hA, hh, ?_⟩
    rw [← heq.image_eq, image_image]
    rfl

/-- In a finite-dimensional real normed space, Federer `m`-rectifiability is equivalent to being the
range of a Lipschitz map defined on a bounded subset `A : Set (EuclideanSpace ℝ (Fin m))`. -/
theorem isFedererRectifiable_iff_exists_subtype {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {S : Set E} :
    IsFedererRectifiable m S ↔
      ∃ (A : Set (EuclideanSpace ℝ (Fin m))) (g : A → E) (K : ℝ≥0),
        Bornology.IsBounded A ∧ LipschitzWith K g ∧ S = Set.range g := by
  constructor
  · rintro (rfl | ⟨A, f, K, hA, hf, rfl⟩)
    · refine ⟨∅, fun x ↦ False.elim x.2, 0, Bornology.isBounded_empty,
        fun x ↦ False.elim x.2, by ext; simp⟩
    · refine ⟨A, A.domRestrict f, K, hA, hf.lipschitzOnWith.to_restrict, ?_⟩
      rw [Set.range_domRestrict]
  · rintro ⟨A, g, K, hA, hg, rfl⟩
    let g₀ : EuclideanSpace ℝ (Fin m) → E := Function.extend Subtype.val g (fun _ ↦ 0)
    have hg₀ : ∀ x : A, g₀ x = g x := Subtype.val_injective.extend_apply g (fun _ ↦ 0)
    have hlip : LipschitzOnWith K g₀ A := fun x hx y hy ↦ by
      simpa only [hg₀ ⟨x, hx⟩, hg₀ ⟨y, hy⟩, Subtype.edist_eq] using hg ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨f, hf, hfeq⟩ := hlip.extend_finite_dimension
    refine Or.inr ⟨A, f, _, hA, hf, ?_⟩
    ext y
    simp only [mem_range, mem_image, Subtype.exists]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ (hfeq hx).symm.trans (hg₀ ⟨x, hx⟩)⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ (hg₀ ⟨x, hx⟩).symm.trans (hfeq hx)⟩⟩

/-- For `1 ≤ m` in a finite-dimensional real normed space, binary unions of Federer
`m`-rectifiable sets are Federer `m`-rectifiable. -/
theorem IsFedererRectifiable.union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m) {S₁ S₂ : Set E}
    (h₁ : IsFedererRectifiable m S₁) (h₂ : IsFedererRectifiable m S₂) :
    IsFedererRectifiable m (S₁ ∪ S₂) := by
  classical
  rcases h₁ with rfl | ⟨A₁, f₁, K₁, hA₁, hf₁, rfl⟩
  · rwa [empty_union]
  rcases h₂ with rfl | ⟨A₂, f₂, K₂, hA₂, hf₂, rfl⟩
  · rw [union_empty]
    exact Or.inr ⟨A₁, f₁, K₁, hA₁, hf₁, rfl⟩
  obtain ⟨R₁, hR₁⟩ := hA₁.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hA₂.subset_closedBall 0
  let R : ℝ := max (max R₁ R₂) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hAR₁ : A₁ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
    hR₁.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _)))
  have hAR₂ : A₂ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
    hR₂.trans (closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_left _ _)))
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let v : EuclideanSpace ℝ (Fin m) := (2 * R + 1) • e₀
  have hv : ‖v‖ = 2 * R + 1 := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  let B₂ : Set (EuclideanSpace ℝ (Fin m)) := (fun x ↦ x + v) '' A₂
  have hB₂ : Bornology.IsBounded B₂ := (isometry_add_right v).lipschitzWith.isBounded_image hA₂
  have hsep : ∀ x ∈ A₁, ∀ y ∈ B₂, 1 ≤ dist x y := by
    rintro x hx _ ⟨z, hz, rfl⟩
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hAR₁ hx)
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hAR₂ hz)
    have htri : ‖x - z‖ ≤ 2 * R := (norm_sub_le x z).trans (by linarith)
    calc
      (1 : ℝ) ≤ (2 * R + 1) - ‖x - z‖ := by linarith
      _ = ‖v‖ - ‖x - z‖ := by rw [hv]
      _ ≤ ‖v - (x - z)‖ := norm_sub_norm_le _ _
      _ = dist x (z + v) := by rw [dist_eq_norm, norm_sub_rev]; congr 1; abel
  have hdisj : ∀ y ∈ B₂, y ∉ A₁ := fun y hyB hyA ↦ by
    have hle := hsep y hyA y hyB; rw [dist_self] at hle; linarith
  let g : EuclideanSpace ℝ (Fin m) → E := fun x ↦ if x ∈ A₁ then f₁ x else f₂ (x - v)
  have himg : g '' (A₁ ∪ B₂) = f₁ '' A₁ ∪ f₂ '' A₂ := by
    rw [image_union]
    congr 1
    · exact image_congr fun x hx ↦ by simp [g, hx]
    · rw [image_image]
      exact image_congr fun z hz ↦ by simp [g, hdisj _ ⟨z, hz, rfl⟩]
  let D : ℝ := (K₁ : ℝ) * R + dist (f₁ 0) (f₂ 0) + (K₂ : ℝ) * R
  have hD0 : 0 ≤ D := by positivity
  have hcross : ∀ x ∈ A₁, ∀ z ∈ A₂, dist (f₁ x) (f₂ z) ≤ D := fun x hx z hz ↦ by
    have hxR : dist x 0 ≤ R := mem_closedBall.1 (hAR₁ hx)
    have hzR : dist 0 z ≤ R := by rw [dist_comm]; exact mem_closedBall.1 (hAR₂ hz)
    calc
      dist (f₁ x) (f₂ z) ≤ dist (f₁ x) (f₁ 0) + dist (f₁ 0) (f₂ 0) + dist (f₂ 0) (f₂ z) :=
        dist_triangle4 _ _ _ _
      _ ≤ K₁ * dist x 0 + dist (f₁ 0) (f₂ 0) + K₂ * dist 0 z := by
        gcongr <;> [exact hf₁.dist_le_mul x 0; exact hf₂.dist_le_mul 0 z]
      _ ≤ D := by dsimp [D]; gcongr
  let K : ℝ≥0 := max K₁ (max K₂ D.toNNReal)
  have hK₁ : (K₁ : ℝ) ≤ K := by exact_mod_cast le_max_left K₁ (max K₂ D.toNNReal)
  have hK₂ : (K₂ : ℝ) ≤ K := by
    exact_mod_cast (le_max_left K₂ D.toNNReal).trans (le_max_right K₁ _)
  have hKD : D ≤ K := by
    calc
      D = (D.toNNReal : ℝ) := (Real.coe_toNNReal D hD0).symm
      _ ≤ K := by exact_mod_cast (le_max_right K₂ D.toNNReal).trans (le_max_right K₁ _)
  have hglip : LipschitzOnWith K g (A₁ ∪ B₂) := by
    have hAB : ∀ p ∈ A₁, ∀ q ∈ B₂, dist (g p) (g q) ≤ K * dist p q := by
      rintro p hpA _ ⟨z, hz, rfl⟩
      have hnot : z + v ∉ A₁ := hdisj _ ⟨z, hz, rfl⟩
      simp only [g, hpA, hnot, ↓reduceIte, add_sub_cancel_right]
      calc
        dist (f₁ p) (f₂ z) ≤ D := hcross p hpA z hz
        _ ≤ K * 1 := by linarith
        _ ≤ K * dist p (z + v) :=
          mul_le_mul_of_nonneg_left (hsep p hpA _ ⟨z, hz, rfl⟩) K.coe_nonneg
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rcases hp with hpA | hpB <;> rcases hq with hqA | hqB
    · simp only [g, hpA, hqA, ↓reduceIte]
      exact (hf₁.dist_le_mul p q).trans (mul_le_mul_of_nonneg_right hK₁ dist_nonneg)
    · exact hAB p hpA q hqB
    · rw [dist_comm (g p), dist_comm p]
      exact hAB q hqA p hpB
    · rcases hpB with ⟨z₁, hz₁, rfl⟩
      rcases hqB with ⟨z₂, hz₂, rfl⟩
      simp only [g, hdisj _ ⟨z₁, hz₁, rfl⟩, hdisj _ ⟨z₂, hz₂, rfl⟩, ↓reduceIte,
        add_sub_cancel_right]
      exact (hf₂.dist_le_mul z₁ z₂).trans_eq (by simp) |>.trans
        (mul_le_mul_of_nonneg_right hK₂ dist_nonneg)
  obtain ⟨f, hf, hfeq⟩ := hglip.extend_finite_dimension
  exact Or.inr ⟨A₁ ∪ B₂, f, _, hA₁.union hB₂, hf, by rw [← hfeq.image_eq, himg]⟩

end FiniteDimensional

section CountableRectifiability

/-- Every Federer `m`-rectifiable subset of a Borel metric space is countably `m`-rectifiable in the
sense of `TauCeti.CountablyRectifiable`. -/
theorem IsFedererRectifiable.countablyRectifiable {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} {S : Set E}
    (hS : IsFedererRectifiable m S) : TauCeti.CountablyRectifiable m S := by
  rcases hS with rfl | ⟨A, f, K, -, hf, rfl⟩
  · exact TauCeti.CountablyRectifiable.empty
  · exact TauCeti.CountablyRectifiable.of_lipschitzOnWith hf.lipschitzOnWith

end CountableRectifiability

section FiniteFedererRectifiable

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- A subset `S` of a pseudometric space `E` is **finitely Federer `m`-rectifiable** if it is a
finite union of Federer `m`-rectifiable subsets. -/
def IsFiniteFedererRectifiable (m : ℕ) (S : Set E) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Set E), (∀ i, IsFedererRectifiable m (T i)) ∧ S = ⋃ i, T i

/-- Definitional unfolding of `MeasureTheory.IsFiniteFedererRectifiable`. -/
theorem isFiniteFedererRectifiable_def (m : ℕ) (S : Set E) :
    IsFiniteFedererRectifiable m S =
      (∃ (n : ℕ) (T : Fin n → Set E), (∀ i, IsFedererRectifiable m (T i)) ∧ S = ⋃ i, T i) :=
  rfl

/-- Unfolding equivalence for `MeasureTheory.IsFiniteFedererRectifiable`. -/
theorem isFiniteFedererRectifiable_iff {m : ℕ} {S : Set E} :
    IsFiniteFedererRectifiable m S ↔
      ∃ (n : ℕ) (T : Fin n → Set E), (∀ i, IsFedererRectifiable m (T i)) ∧ S = ⋃ i, T i :=
  Iff.rfl

/-- The empty set is finitely Federer `m`-rectifiable for every `m`. -/
@[simp]
theorem isFiniteFedererRectifiable_empty (m : ℕ) :
    IsFiniteFedererRectifiable m (∅ : Set E) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- Every singleton is finitely Federer `m`-rectifiable for every `m`. -/
theorem isFiniteFedererRectifiable_singleton (m : ℕ) (x : E) :
    IsFiniteFedererRectifiable m ({x} : Set E) :=
  ⟨1, fun _ ↦ {x}, fun _ ↦ isFedererRectifiable_singleton m x, by simp⟩

/-- Every Federer `m`-rectifiable set is finitely Federer `m`-rectifiable. -/
theorem IsFedererRectifiable.isFiniteFedererRectifiable {m : ℕ} {S : Set E}
    (hS : IsFedererRectifiable m S) : IsFiniteFedererRectifiable m S :=
  ⟨1, fun _ ↦ S, fun _ ↦ hS, by ext; simp⟩

/-- Finite unions preserve `IsFiniteFedererRectifiable`. -/
theorem IsFiniteFedererRectifiable.union {m : ℕ} {S₁ S₂ : Set E}
    (h₁ : IsFiniteFedererRectifiable m S₁) (h₂ : IsFiniteFedererRectifiable m S₂) :
    IsFiniteFedererRectifiable m (S₁ ∪ S₂) := by
  classical
  rcases h₁ with ⟨n₁, T₁, hT₁, rfl⟩
  rcases h₂ with ⟨n₂, T₂, hT₂, rfl⟩
  let T : Fin (n₁ + n₂) → Set E := fun k ↦
    if hk : (k : ℕ) < n₁ then T₁ ⟨k, hk⟩ else T₂ ⟨k - n₁, by omega⟩
  refine ⟨n₁ + n₂, T, fun k ↦ by by_cases hk : (k : ℕ) < n₁ <;> simp [T, hk, hT₁, hT₂], ?_⟩
  ext x
  simp only [mem_union, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨⟨i, by omega⟩, by simpa [T, i.isLt] using hi⟩
    · exact ⟨⟨n₁ + j, by omega⟩, by simpa [T, show ¬(n₁ + (j : ℕ)) < n₁ by omega] using hj⟩
  · rintro ⟨k, hk⟩
    by_cases hlt : (k : ℕ) < n₁
    · exact Or.inl ⟨⟨k, hlt⟩, by simpa [T, hlt] using hk⟩
    · exact Or.inr ⟨⟨k - n₁, by omega⟩, by simpa [T, hlt] using hk⟩

/-- Finite indexed unions over a `Finset` preserve `IsFiniteFedererRectifiable`. -/
theorem IsFiniteFedererRectifiable.biUnion_finset {ι : Type*} {m : ℕ} (s : Finset ι)
    {T : ι → Set E} (hT : ∀ i ∈ s, IsFiniteFedererRectifiable m (T i)) :
    IsFiniteFedererRectifiable m (⋃ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert]
    exact (hT a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

/-- Unions over any finite type preserve `IsFiniteFedererRectifiable`. -/
theorem IsFiniteFedererRectifiable.iUnion {ι : Type*} [Finite ι] {m : ℕ} {T : ι → Set E}
    (hT : ∀ i, IsFiniteFedererRectifiable m (T i)) :
    IsFiniteFedererRectifiable m (⋃ i, T i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  simpa using IsFiniteFedererRectifiable.biUnion_finset Finset.univ fun i _ ↦ hT i

/-- Any subset of a finitely Federer `m`-rectifiable set is finitely Federer `m`-rectifiable. -/
theorem IsFiniteFedererRectifiable.subset {m : ℕ} {S T : Set E}
    (hS : IsFiniteFedererRectifiable m S) (hTS : T ⊆ S) : IsFiniteFedererRectifiable m T := by
  rcases hS with ⟨n, U, hU, rfl⟩
  refine ⟨n, fun i ↦ T ∩ U i, fun i ↦ (hU i).subset inter_subset_right, ?_⟩
  rw [← inter_iUnion, inter_eq_left.mpr hTS]

/-- Every finitely Federer `m`-rectifiable set is bounded. -/
theorem IsFiniteFedererRectifiable.isBounded {m : ℕ} {S : Set E}
    (hS : IsFiniteFedererRectifiable m S) : Bornology.IsBounded S := by
  rcases hS with ⟨n, T, hT, rfl⟩
  exact Bornology.isBounded_iUnion.mpr fun i ↦ (hT i).isBounded

/-- The image of a finitely Federer `m`-rectifiable set under a globally Lipschitz map is finitely
Federer `m`-rectifiable. -/
theorem IsFiniteFedererRectifiable.image_lipschitzWith {m : ℕ} {S : Set E}
    (hS : IsFiniteFedererRectifiable m S) {g : E → F} {L : ℝ≥0} (hg : LipschitzWith L g) :
    IsFiniteFedererRectifiable m (g '' S) := by
  rcases hS with ⟨n, T, hT, rfl⟩
  refine ⟨n, fun i ↦ g '' T i, fun i ↦ (hT i).image_lipschitzWith hg, ?_⟩
  rw [image_iUnion]

/-- Finitely Federer `m`-rectifiability is monotone in the dimension `m`. -/
theorem IsFiniteFedererRectifiable.mono_dim {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {S : Set E}
    (hS : IsFiniteFedererRectifiable m₁ S) : IsFiniteFedererRectifiable m₂ S := by
  rcases hS with ⟨n, T, hT, rfl⟩
  exact ⟨n, T, fun i ↦ (hT i).mono_dim hm, rfl⟩

/-- A set is finitely Federer `0`-rectifiable if and only if it is finite. -/
theorem isFiniteFedererRectifiable_zero_iff {S : Set E} :
    IsFiniteFedererRectifiable 0 S ↔ S.Finite := by
  constructor
  · rintro ⟨n, T, hT, rfl⟩
    exact finite_iUnion fun i ↦ (isFedererRectifiable_zero_iff.1 (hT i)).finite
  · intro hS
    have : Finite S := hS
    rw [show S = ⋃ x : S, ({(x : E)} : Set E) by ext; simp]
    exact IsFiniteFedererRectifiable.iUnion fun x ↦ isFiniteFedererRectifiable_singleton 0 (x : E)

private lemma iUnion_fin_succ {α : Type*} {n : ℕ} (T : Fin (n + 1) → Set α) :
    (⋃ i, T i) = T 0 ∪ ⋃ i : Fin n, T i.succ := by
  ext x
  simp [Fin.exists_fin_succ]

end FiniteFedererRectifiable

/-- The image of a finitely Federer `m`-rectifiable set under a map Lipschitz on that set (into a
finite-dimensional real normed space) is finitely Federer `m`-rectifiable. -/
theorem IsFiniteFedererRectifiable.image_lipschitzOnWith {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {S : Set E} (hS : IsFiniteFedererRectifiable m S) {g : E → F} {L : ℝ≥0}
    (hg : LipschitzOnWith L g S) : IsFiniteFedererRectifiable m (g '' S) := by
  rcases hS with ⟨n, T, hT, rfl⟩
  refine ⟨n, fun i ↦ g '' T i, ?_, image_iUnion⟩
  exact fun i ↦ (hT i).image_lipschitzOnWith (hg.mono (subset_iUnion T i))

/-- For `1 ≤ m` in a finite-dimensional real normed space, finite unions of Federer `m`-rectifiable
sets coincide with Federer `m`-rectifiable sets. -/
theorem isFiniteFedererRectifiable_iff_isFedererRectifiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m) {S : Set E} :
    IsFiniteFedererRectifiable m S ↔ IsFedererRectifiable m S := by
  refine ⟨?_, IsFedererRectifiable.isFiniteFedererRectifiable⟩
  rintro ⟨n, T, hT, rfl⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iUnion_fin_succ]
    exact (hT 0).union hm (ih (fun i ↦ T i.succ) (fun i ↦ hT i.succ))

/-- Every finitely Federer `m`-rectifiable subset of a Borel metric space is countably
`m`-rectifiable in the sense of `TauCeti.CountablyRectifiable`. -/
theorem IsFiniteFedererRectifiable.countablyRectifiable {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} {S : Set E}
    (hS : IsFiniteFedererRectifiable m S) : TauCeti.CountablyRectifiable m S := by
  rcases hS with ⟨n, T, hT, rfl⟩
  exact TauCeti.CountablyRectifiable.iUnion fun i ↦ (hT i).countablyRectifiable

section TubeBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Grid covering lemma for `closedBall (0 : EuclideanSpace ℝ (Fin m)) R`: with grid spacing
`s > 0` and `M = ⌊2 * R / s⌋₊ + 1` subdivisions per coordinate, every point of the closed ball lies
within distance `√m * (s / 2)` of one of the `M ^ m` grid centers. -/
private lemma exists_grid_center_closedBall {m : ℕ} {R s : ℝ} (hs0 : 0 < s)
    (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :
    let M : ℕ := Nat.floor (2 * R / s) + 1
    let center : (Fin m → Fin M) → EuclideanSpace ℝ (Fin m) := fun α ↦
      WithLp.toLp 2 fun j ↦ -R + ((α j : ℝ) + 1 / 2) * s
    ∃ α : Fin m → Fin M, dist y (center α) ≤ Real.sqrt m * (s / 2) := by
  intro M center
  have hcoord (j : Fin m) : |y j| ≤ R :=
    (PiLp.norm_apply_le y j).trans (mem_closedBall_zero_iff.1 hy)
  have hlt (j : Fin m) : Nat.floor ((y j + R) / s) < M := by
    have hnonneg : 0 ≤ (y j + R) / s := div_nonneg (by linarith [(abs_le.1 (hcoord j)).1]) hs0.le
    have hle2R : (y j + R) / s ≤ 2 * R / s :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.1 (hcoord j)).2]) hs0.le
    have hltM : 2 * R / s < (M : ℝ) := by
      push_cast [M]
      exact Nat.lt_floor_add_one _
    exact (Nat.floor_lt hnonneg).2 (hle2R.trans_lt hltM)
  let α : Fin m → Fin M := fun j ↦ ⟨Nat.floor ((y j + R) / s), hlt j⟩
  refine ⟨α, ?_⟩
  have hcdist (j : Fin m) : dist (y j) (center α j) ≤ s / 2 := by
    have hnonneg : 0 ≤ (y j + R) / s := div_nonneg (by linarith [(abs_le.1 (hcoord j)).1]) hs0.le
    have hlow : ((α j : ℝ)) * s ≤ y j + R := (le_div_iff₀ hs0).1 (Nat.floor_le hnonneg)
    have hupp : y j + R < ((α j : ℝ) + 1) * s :=
      (div_lt_iff₀ hs0).1 (Nat.lt_floor_add_one ((y j + R) / s))
    rw [Real.dist_eq, abs_le]
    simp only [center]
    constructor <;> linarith
  have hsq : dist y (center α) ^ 2 ≤ (Real.sqrt m * (s / 2)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      ∑ j : Fin m, dist (y j) (center α j) ^ 2
          ≤ ∑ _ : Fin m, (s / 2) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (hcdist j) 2
      _ = (Real.sqrt m * (s / 2)) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  exact (sq_le_sq₀ dist_nonneg (by positivity)).1 hsq

/-- Core cubic-grid covering bound for the volume of the closed `ε`-thickening of a Lipschitz
image `f '' A` of a bounded subset `A ⊆ EuclideanSpace ℝ (Fin (finrank ℝ E - k))`. -/
private lemma exists_volume_cthickening_image_le {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {A : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - k)))}
    (hA : Bornology.IsBounded A) {f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - k)) → E}
    {K : ℝ≥0} (hf : LipschitzWith K f) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      volume (Metric.cthickening ε (f '' A)) ≤ ENNReal.ofReal (c * ε ^ k) := by
  let n := Module.finrank ℝ E
  let m := n - k
  have hmk : m + k = n := Nat.sub_add_cancel hk
  obtain ⟨R₀, hR₀⟩ := hA.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hAbar : closure A ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
    closure_minimal (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))) isClosed_closedBall
  have hSbar_cpt : IsCompact (f '' closure A) :=
    (isCompact_of_isClosed_isBounded isClosed_closure hA.closure).image hf.continuous
  let L : ℝ := max (K : ℝ) 1
  have hL0 : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKL : (K : ℝ) ≤ L := le_max_left _ _
  let ω : ℝ := volume.real (ball (0 : E) 1)
  have hω0 : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hω_eq : volume (ball (0 : E) 1) = ENNReal.ofReal ω :=
    (ofReal_measureReal measure_ball_lt_top.ne).symm
  let C₁ : ℝ := 2 * R * L * (Real.sqrt m + 1) + ε₀
  have hC₁ : 0 < C₁ := by positivity
  let c : ℝ := C₁ ^ m * ω * 2 ^ n
  refine ⟨c, by positivity, fun ε hε0 hε1 ↦ ?_⟩
  let s : ℝ := ε / (L * (Real.sqrt m + 1))
  have hs0 : 0 < s := by positivity
  let M : ℕ := Nat.floor (2 * R / s) + 1
  have hM_bound : (M : ℝ) ≤ C₁ / ε := by
    have h1 : (M : ℝ) ≤ 2 * R / s + 1 := by
      push_cast [M]
      linarith [Nat.floor_le (div_nonneg (mul_nonneg zero_le_two hR0) hs0.le)]
    have h2 : 2 * R / s + 1 = (2 * R * L * (Real.sqrt m + 1) + ε) / ε := by
      dsimp [s]
      field_simp
    calc
      (M : ℝ) ≤ (2 * R * L * (Real.sqrt m + 1) + ε) / ε := h1.trans_eq h2
      _ ≤ C₁ / ε := by dsimp [C₁]; gcongr
  let center : (Fin m → Fin M) → EuclideanSpace ℝ (Fin m) := fun α ↦
    WithLp.toLp 2 fun j ↦ -R + ((α j : ℝ) + 1 / 2) * s
  have hcover_tube :
      Metric.cthickening ε (f '' A) ⊆
        ⋃ α : Fin m → Fin M, closedBall (f (center α)) (2 * ε) := by
    refine (Metric.cthickening_subset_of_subset ε (image_mono subset_closure)).trans ?_
    rw [hSbar_cpt.cthickening_eq_biUnion_closedBall hε0.le]
    intro z hz
    simp only [mem_iUnion, mem_image] at hz
    rcases hz with ⟨_, ⟨y, hy, rfl⟩, hzy⟩
    obtain ⟨α, hyα⟩ := exists_grid_center_closedBall hs0 y (hAbar hy)
    refine mem_iUnion.2 ⟨α, mem_closedBall.2 ?_⟩
    have hfyα : dist (f y) (f (center α)) ≤ ε := by
      have h1 : dist (f y) (f (center α)) ≤ L * (Real.sqrt m * (s / 2)) :=
        (hf.dist_le_mul y (center α)).trans (mul_le_mul hKL hyα dist_nonneg hL0.le)
      have h2 : L * (Real.sqrt m * (s / 2)) =
          (Real.sqrt m / (Real.sqrt m + 1)) * (ε / 2) := by dsimp [s]; field_simp
      have h3 : Real.sqrt m / (Real.sqrt m + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      calc
        dist (f y) (f (center α)) ≤ (Real.sqrt m / (Real.sqrt m + 1)) * (ε / 2) := h1.trans_eq h2
        _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ ε := by linarith
    exact (dist_triangle z (f y) (f (center α))).trans (by linarith [mem_closedBall.1 hzy])
  have hball (α : Fin m → Fin M) :
      volume (closedBall (f (center α)) (2 * ε)) = ENNReal.ofReal ((2 * ε) ^ n * ω) := by
    rw [Measure.addHaar_closedBall volume (f (center α)) (by positivity), hω_eq,
      ← ENNReal.ofReal_mul (by positivity)]
  have hle_sum :
      volume (⋃ α : Fin m → Fin M, closedBall (f (center α)) (2 * ε)) ≤
        ((M : ℝ≥0∞) ^ m) * ENNReal.ofReal ((2 * ε) ^ n * ω) := by
    refine (measure_iUnion_fintype_le _ _).trans_eq ?_
    simp [hball, Finset.sum_const, nsmul_eq_mul]
  have hreal : (M : ℝ) ^ m * ((2 * ε) ^ n * ω) ≤ c * ε ^ k := by
    calc
      (M : ℝ) ^ m * ((2 * ε) ^ n * ω)
          ≤ (C₁ / ε) ^ m * ((2 * ε) ^ n * ω) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_bound m)
              (by positivity)
      _ = C₁ ^ m * ω * 2 ^ n * ((ε ^ n) / (ε ^ m)) := by rw [div_pow, mul_pow]; ring
      _ = c * ε ^ k := by
          dsimp [c]
          rw [← hmk, pow_add, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero m hε0.ne')]
  calc
    volume (Metric.cthickening ε (f '' A))
        ≤ volume (⋃ α : Fin m → Fin M, closedBall (f (center α)) (2 * ε)) :=
          measure_mono hcover_tube
    _ ≤ ((M : ℝ≥0∞) ^ m) * ENNReal.ofReal ((2 * ε) ^ n * ω) := hle_sum
    _ = ENNReal.ofReal ((M : ℝ) ^ m * ((2 * ε) ^ n * ω)) := by
        rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_pow (Nat.cast_nonneg M),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (c * ε ^ k) := ENNReal.ofReal_le_ofReal hreal

/-- **Upper Minkowski content tube bound** (volume form) for a single Federer `(dim E - k)`-
rectifiable set: for any `ε₀ > 0`, `volume (cthickening ε S) ≤ c * ε ^ k` for `0 < ε < ε₀`. -/
theorem IsFedererRectifiable.exists_volume_cthickening_le {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {S : Set E} (hS : IsFedererRectifiable (Module.finrank ℝ E - k) S) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      volume (Metric.cthickening ε S) ≤ ENNReal.ofReal (c * ε ^ k) := by
  rcases hS with rfl | ⟨A, f, K, hA, hf, rfl⟩
  · exact ⟨1, one_pos, fun ε _ _ ↦ by simp⟩
  · exact exists_volume_cthickening_image_le hk hA hf hε₀

private lemma cthickening_iUnion_fin {E' : Type*} [PseudoEMetricSpace E'] {n : ℕ}
    (ε : ℝ) (T : Fin n → Set E') :
    Metric.cthickening ε (⋃ i, T i) = ⋃ i, Metric.cthickening ε (T i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iUnion_fin_succ, iUnion_fin_succ, Metric.cthickening_union, ih]

/-- **Upper Minkowski content tube bound** (volume form) for a finitely Federer
`(dim E - k)`-rectifiable set: for any `ε₀ > 0`, `volume (cthickening ε S) ≤ c * ε ^ k` for
`0 < ε < ε₀`. -/
theorem IsFiniteFedererRectifiable.exists_volume_cthickening_le {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsFiniteFedererRectifiable (Module.finrank ℝ E - k) S) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      volume (Metric.cthickening ε S) ≤ ENNReal.ofReal (c * ε ^ k) := by
  rcases hS with ⟨n, T, hT, rfl⟩
  choose c hcpos hc using fun i ↦ (hT i).exists_volume_cthickening_le hk hε₀
  have hsum_nonneg : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ ↦ (hcpos i).le
  refine ⟨1 + ∑ i, c i, by linarith, fun ε hε0 hε1 ↦ ?_⟩
  rw [cthickening_iUnion_fin]
  calc
    volume (⋃ i, Metric.cthickening ε (T i))
        ≤ ∑ i, volume (Metric.cthickening ε (T i)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, ENNReal.ofReal (c i * ε ^ k) := Finset.sum_le_sum fun i _ ↦ hc i ε hε0 hε1
    _ = ENNReal.ofReal (∑ i, c i * ε ^ k) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact mul_nonneg (hcpos i).le (pow_nonneg hε0.le k)
    _ ≤ ENNReal.ofReal ((1 + ∑ i, c i) * ε ^ k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (pow_nonneg hε0.le k)

/-- Helper transferring an `O(ε ^ k)` volume bound on a family of sets `T ε` to normalized
Euclidean Hausdorff measure `μHE[finrank ℝ E]` and raw Hausdorff measure `μH[finrank ℝ E]`. -/
private lemma exists_hausdorffMeasure_le_of_volume_le {T : ℝ → Set E} {k : ℕ} {ε₀ : ℝ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      volume (T ε) ≤ ENNReal.ofReal (c * ε ^ k)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μH[(Module.finrank ℝ E : ℝ)] (T ε) ≤ ENNReal.ofReal (c * ε ^ k) := by
  rcases h with ⟨c₀, hc₀, hbound⟩
  let n := Module.finrank ℝ E
  let κ : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n
  have hκ0 : κ ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero n
  have hκtop : κ ≠ ∞ := EuclideanSpace.volume_ball_div_two_pow_ne_top n
  have hκr : 0 < κ.toReal := ENNReal.toReal_pos hκ0 hκtop
  have hκinv : κ⁻¹ = ENNReal.ofReal κ.toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hκr, ENNReal.ofReal_toReal hκtop]
  refine ⟨κ.toReal⁻¹ * c₀, by positivity, fun ε hε0 hε1 ↦ ?_⟩
  have hμHE : μHE[n] (T ε) = κ * μH[(n : ℝ)] (T ε) := by
    rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure n, smul_apply, smul_eq_mul]
  have hvol : κ * μH[(n : ℝ)] (T ε) ≤ ENNReal.ofReal (c₀ * ε ^ k) := by
    rw [← hμHE, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact hbound ε hε0 hε1
  calc
    μH[(n : ℝ)] (T ε) = κ⁻¹ * (κ * μH[(n : ℝ)] (T ε)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκtop, one_mul]
    _ ≤ κ⁻¹ * ENNReal.ofReal (c₀ * ε ^ k) := mul_le_mul_right hvol _
    _ = ENNReal.ofReal ((κ.toReal⁻¹ * c₀) * ε ^ k) := by
      rw [hκinv, ← ENNReal.ofReal_mul (inv_nonneg.2 hκr.le), mul_assoc]

/-- **Upper Minkowski content tube bound** (Euclidean Hausdorff measure form) for a single
Federer `(dim E - k)`-rectifiable set. -/
theorem IsFedererRectifiable.exists_euclideanHausdorffMeasure_cthickening_le {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsFedererRectifiable (Module.finrank ℝ E - k) S) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μHE[Module.finrank ℝ E] (Metric.cthickening ε S) ≤ ENNReal.ofReal (c * ε ^ k) :=
  InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E).symm ▸
    hS.exists_volume_cthickening_le hk hε₀

/-- **Upper Minkowski content tube bound** (Euclidean Hausdorff measure form) for a finitely Federer
`(dim E - k)`-rectifiable set. -/
theorem IsFiniteFedererRectifiable.exists_euclideanHausdorffMeasure_cthickening_le {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsFiniteFedererRectifiable (Module.finrank ℝ E - k) S) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μHE[Module.finrank ℝ E] (Metric.cthickening ε S) ≤ ENNReal.ofReal (c * ε ^ k) :=
  InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E).symm ▸
    hS.exists_volume_cthickening_le hk hε₀

/-- **Upper Minkowski content tube bound** (raw Hausdorff measure form) for a single Federer
`(dim E - k)`-rectifiable set. -/
theorem IsFedererRectifiable.exists_hausdorffMeasure_cthickening_le {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsFedererRectifiable (Module.finrank ℝ E - k) S) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μH[(Module.finrank ℝ E : ℝ)] (Metric.cthickening ε S) ≤ ENNReal.ofReal (c * ε ^ k) :=
  exists_hausdorffMeasure_le_of_volume_le (hS.exists_volume_cthickening_le hk hε₀)

/-- **Upper Minkowski content tube bound** (raw Hausdorff measure form) for a finitely Federer
`(dim E - k)`-rectifiable set. -/
theorem IsFiniteFedererRectifiable.exists_hausdorffMeasure_cthickening_le {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsFiniteFedererRectifiable (Module.finrank ℝ E - k) S) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μH[(Module.finrank ℝ E : ℝ)] (Metric.cthickening ε S) ≤ ENNReal.ofReal (c * ε ^ k) :=
  exists_hausdorffMeasure_le_of_volume_le (hS.exists_volume_cthickening_le hk hε₀)

private lemma setOf_infDist_le_eq_cthickening {E' : Type*} [PseudoMetricSpace E']
    {S : Set E'} (hS : S.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    {x : E' | Metric.infDist x S ≤ ε} = Metric.cthickening ε S := by
  ext x
  simp only [mem_ofPred_eq, Metric.mem_cthickening_iff, Metric.infDist]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (ENNReal.ofReal_toReal (Metric.infEDist_ne_top hS)).symm.trans_le
      (ENNReal.ofReal_le_ofReal h)
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hε)

/-- **Upper Minkowski content tube bound** (volume form, `Metric.infDist`) for a nonempty Federer
`(dim E - k)`-rectifiable set. -/
theorem IsFedererRectifiable.exists_volume_tube_le {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {S : Set E} (hS : IsFedererRectifiable (Module.finrank ℝ E - k) S) (hSne : S.Nonempty)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      volume {x : E | Metric.infDist x S ≤ ε} ≤ ENNReal.ofReal (c * ε ^ k) :=
  let ⟨c, hcpos, hc⟩ := hS.exists_volume_cthickening_le hk hε₀
  ⟨c, hcpos, fun ε hε0 hε1 ↦
    (setOf_infDist_le_eq_cthickening hSne hε0.le).symm ▸ hc ε hε0 hε1⟩

/-- **Upper Minkowski content tube bound** (volume form, `Metric.infDist`) for a nonempty finitely
Federer `(dim E - k)`-rectifiable set. -/
theorem IsFiniteFedererRectifiable.exists_volume_tube_le {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {S : Set E} (hS : IsFiniteFedererRectifiable (Module.finrank ℝ E - k) S) (hSne : S.Nonempty)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      volume {x : E | Metric.infDist x S ≤ ε} ≤ ENNReal.ofReal (c * ε ^ k) :=
  let ⟨c, hcpos, hc⟩ := hS.exists_volume_cthickening_le hk hε₀
  ⟨c, hcpos, fun ε hε0 hε1 ↦
    (setOf_infDist_le_eq_cthickening hSne hε0.le).symm ▸ hc ε hε0 hε1⟩

/-- **Upper Minkowski content tube bound** (`μHE` form, `Metric.infDist`) for a nonempty Federer
`(dim E - k)`-rectifiable set. -/
theorem IsFedererRectifiable.exists_euclideanHausdorffMeasure_tube_le {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsFedererRectifiable (Module.finrank ℝ E - k) S) (hSne : S.Nonempty)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μHE[Module.finrank ℝ E] {x : E | Metric.infDist x S ≤ ε} ≤ ENNReal.ofReal (c * ε ^ k) :=
  InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E).symm ▸
    hS.exists_volume_tube_le hk hSne hε₀

/-- **Upper Minkowski content tube bound** (`μHE` form, `Metric.infDist`) for a nonempty finitely
Federer `(dim E - k)`-rectifiable set. -/
theorem IsFiniteFedererRectifiable.exists_euclideanHausdorffMeasure_tube_le {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsFiniteFedererRectifiable (Module.finrank ℝ E - k) S) (hSne : S.Nonempty)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μHE[Module.finrank ℝ E] {x : E | Metric.infDist x S ≤ ε} ≤ ENNReal.ofReal (c * ε ^ k) :=
  InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E).symm ▸
    hS.exists_volume_tube_le hk hSne hε₀

/-- **Upper Minkowski content tube bound** (raw Hausdorff measure `μH` form, `Metric.infDist`) for
a nonempty Federer `(dim E - k)`-rectifiable set. -/
theorem IsFedererRectifiable.exists_hausdorffMeasure_tube_le {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {S : Set E} (hS : IsFedererRectifiable (Module.finrank ℝ E - k) S) (hSne : S.Nonempty)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μH[(Module.finrank ℝ E : ℝ)] {x : E | Metric.infDist x S ≤ ε} ≤
        ENNReal.ofReal (c * ε ^ k) :=
  exists_hausdorffMeasure_le_of_volume_le (hS.exists_volume_tube_le hk hSne hε₀)

/-- **Upper Minkowski content tube bound** (raw Hausdorff measure `μH` form, `Metric.infDist`) for
a nonempty finitely Federer `(dim E - k)`-rectifiable set. -/
theorem IsFiniteFedererRectifiable.exists_hausdorffMeasure_tube_le {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsFiniteFedererRectifiable (Module.finrank ℝ E - k) S) (hSne : S.Nonempty)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μH[(Module.finrank ℝ E : ℝ)] {x : E | Metric.infDist x S ≤ ε} ≤
        ENNReal.ofReal (c * ε ^ k) :=
  exists_hausdorffMeasure_le_of_volume_le (hS.exists_volume_tube_le hk hSne hε₀)

/-- Guard witness for Mathlib's totalized `Metric.infDist x ∅ = 0`: when `0 < finrank ℝ E` and
`0 < ε`, the `Metric.infDist` tube around `∅` is all of `E` and has infinite Hausdorff measure,
showing why `S.Nonempty` is necessary in `exists_hausdorffMeasure_tube_le` (unlike
`exists_hausdorffMeasure_cthickening_le`). -/
theorem hausdorffMeasure_tube_empty_eq_top (hdim : 0 < Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μH[(Module.finrank ℝ E : ℝ)] {x : E | Metric.infDist x (∅ : Set E) ≤ ε} = ⊤ := by
  have ht : {x : E | Metric.infDist x (∅ : Set E) ≤ ε} = Set.univ := by
    ext x
    simp [Metric.infDist_empty, hε]
  rw [ht]
  have hn : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  exact measure_univ_of_isAddLeftInvariant (μH[(Module.finrank ℝ E : ℝ)] : Measure E)

end TubeBound

section Witness

/-- Concrete witness in `ℝ²` (`k = 1`, `m = 1`): the unit segment from `0` to `(1, 0)` is
Federer `1`-rectifiable and nonempty, so its `ε`-tube has positive `2`-dimensional Hausdorff
measure bounded by `c * ε` for `0 < ε < 1`. -/
theorem hausdorffMeasure_tube_segment_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let S : Set E := segment ℝ (0 : E) (EuclideanSpace.single 0 1)
    IsFedererRectifiable (Module.finrank ℝ E - 1) S ∧
      S.Nonempty ∧
      (∀ ε : ℝ, 0 < ε → 0 < μH[(Module.finrank ℝ E : ℝ)] {x : E | Metric.infDist x S ≤ ε}) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
        μH[(Module.finrank ℝ E : ℝ)] {x : E | Metric.infDist x S ≤ ε} ≤
          ENNReal.ofReal (c * ε ^ 1) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  let S : Set E := segment ℝ (0 : E) e₀
  have hS_eq : S = (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) • e₀) ''
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
    ext y
    simp only [S, segment_eq_image, smul_zero, zero_add, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t), ht, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x 0, hx, rfl⟩
  have hA_bdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
    refine isBounded_iff_subset_closedBall 0 |>.2 ⟨1, fun x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (sq_le_sq₀ (norm_nonneg x) zero_le_one).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl, PiLp.norm_single, norm_one]
  have hf_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) • e₀) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← sub_smul, norm_smul, he₀_norm, mul_one]
    exact PiLp.norm_apply_le (x - y) 0
  have hrect : IsFedererRectifiable (Module.finrank ℝ E - 1) S := by
    rw [finrank_euclideanSpace_fin]; exact Or.inr ⟨_, _, 1, hA_bdd, hf_lip, hS_eq⟩
  have hSne : S.Nonempty := ⟨0, left_mem_segment ℝ 0 e₀⟩
  have hk : (1 : ℕ) ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  refine ⟨hrect, hSne, fun ε hε ↦ ?_, hrect.exists_hausdorffMeasure_tube_le hk hSne one_pos⟩
  have hsub : ball (0 : E) ε ⊆ {x : E | Metric.infDist x S ≤ ε} := fun x hx ↦
    (Metric.infDist_le_dist_of_mem (left_mem_segment ℝ 0 e₀)).trans
      (by rw [dist_zero_right]; exact (mem_ball_zero_iff.1 hx).le)
  exact (isOpen_ball.measure_pos _ (nonempty_ball.2 hε)).trans_le (measure_mono hsub)

/-- Concrete witness in `ℝ²` (`k = 2`, `m = 0`): the origin `{0}` is Federer `0`-rectifiable and
nonempty, so its `ε`-tube has positive `2`-dimensional Hausdorff measure bounded by `c * ε ^ 2` for
`0 < ε < 1`. -/
theorem hausdorffMeasure_tube_singleton_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let S : Set E := {0}
    IsFedererRectifiable (Module.finrank ℝ E - 2) S ∧
      S.Nonempty ∧
      (∀ ε : ℝ, 0 < ε → 0 < μH[(Module.finrank ℝ E : ℝ)] {x : E | Metric.infDist x S ≤ ε}) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
        μH[(Module.finrank ℝ E : ℝ)] {x : E | Metric.infDist x S ≤ ε} ≤
          ENNReal.ofReal (c * ε ^ 2) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let S : Set E := {0}
  have hrect : IsFedererRectifiable (Module.finrank ℝ E - 2) S := by
    rw [finrank_euclideanSpace_fin]; exact isFedererRectifiable_singleton 0 0
  have hSne : S.Nonempty := singleton_nonempty 0
  have hk : (2 : ℕ) ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]
  refine ⟨hrect, hSne, fun ε hε ↦ ?_, hrect.exists_hausdorffMeasure_tube_le hk hSne one_pos⟩
  have hsub : ball (0 : E) ε ⊆ {x : E | Metric.infDist x S ≤ ε} := fun x hx ↦ by
    simp only [S, mem_ofPred_eq, Metric.infDist_singleton, dist_zero_right]
    exact (mem_ball_zero_iff.1 hx).le
  exact (isOpen_ball.measure_pos _ (nonempty_ball.2 hε)).trans_le (measure_mono hsub)

/-- Separation witness for `m = 0`: a two-point set in `ℝ²` is finitely Federer `0`-rectifiable
and satisfies the `O(ε ^ 2)` tube bound, even though it is not single-patch Federer
`0`-rectifiable. -/
theorem isFiniteFedererRectifiable_pair_not_isFedererRectifiable :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1
    let S : Set E := {0, e₀}
    IsFiniteFedererRectifiable (Module.finrank ℝ E - 2) S ∧
      ¬ IsFedererRectifiable (Module.finrank ℝ E - 2) S ∧
      S.Nonempty ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
        μH[(Module.finrank ℝ E : ℝ)] {x : E | Metric.infDist x S ≤ ε} ≤
          ENNReal.ofReal (c * ε ^ 2) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  let S : Set E := {0, e₀}
  have he₀ : (0 : E) ≠ e₀ := fun h ↦ by
    have h0 := congrArg (fun x : E ↦ x 0) h; simp [e₀] at h0
  have hfin : IsFiniteFedererRectifiable (Module.finrank ℝ E - 2) S := by
    rw [finrank_euclideanSpace_fin, Nat.sub_self,
      show S = ({0} : Set E) ∪ {e₀} by ext; simp [S]; tauto]
    exact (isFedererRectifiable_singleton 0 0).isFiniteFedererRectifiable.union
      (isFedererRectifiable_singleton 0 e₀).isFiniteFedererRectifiable
  have hnot : ¬ IsFedererRectifiable (Module.finrank ℝ E - 2) S := by
    rw [finrank_euclideanSpace_fin, Nat.sub_self, isFedererRectifiable_zero_iff]
    exact fun hsub ↦ he₀ (hsub (by simp [S]) (by simp [S]))
  have hSne : S.Nonempty := ⟨0, by simp [S]⟩
  have hk : (2 : ℕ) ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]
  exact ⟨hfin, hnot, hSne, hfin.exists_hausdorffMeasure_tube_le hk hSne one_pos⟩

/-- Concrete witness in `ℝ²` (`k = 0`, `m = 2`): the closed unit ball is Federer `2`-rectifiable
and nonempty, satisfying the `O(ε ^ 0)` tube bound for `0 < ε < 1`. -/
theorem hausdorffMeasure_tube_closedBall_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let S : Set E := closedBall (0 : E) 1
    IsFedererRectifiable (Module.finrank ℝ E - 0) S ∧
      S.Nonempty ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
        μH[(Module.finrank ℝ E : ℝ)] {x : E | Metric.infDist x S ≤ ε} ≤
          ENNReal.ofReal (c * ε ^ 0) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let S : Set E := closedBall (0 : E) 1
  have hrect : IsFedererRectifiable (Module.finrank ℝ E - 0) S := by
    rw [finrank_euclideanSpace_fin, Nat.sub_zero]
    exact Or.inr ⟨S, id, 1, isBounded_closedBall, LipschitzWith.id, by simp⟩
  have hSne : S.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨hrect, hSne, hrect.exists_hausdorffMeasure_tube_le (Nat.zero_le _) hSne one_pos⟩

end Witness

end MeasureTheory

end
