/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Bounded

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Extreme

/-!
# Milman's Partial Converse to the Krein–Milman Theorem

Milman's partial converse to the Krein–Milman theorem in Hausdorff locally convex real topological
vector spaces, together with supporting finite-union convex hull compactness lemmas, Krein–Milman
generating-set characterizations, and concrete examples:

1. **Extreme-point absorption and finite convex unions**: any positive-weight finite convex
   combination equal to an extreme point of a convex set has every participating vertex equal to
   that extreme point (`Convex.eq_of_mem_extremePoints_of_sum_smul`); the convex hull of a finite
   union of nonempty convex sets consists of convex combinations picking one point from each set
   (`Convex.mem_convexHull_biUnion_iff`), and in a real topological vector space the convex hull of
   a finite union of compact convex sets is compact (`Convex.isCompact_convexHull_biUnion`,
   `Convex.isCompact_convexHull_union`).
2. **Milman's partial converse**: if `S` is a subset of a Hausdorff locally convex real topological
   vector space `E` whose closed convex hull `closure (convexHull ℝ S)` is compact, then every
   extreme point of `closure (convexHull ℝ S)` lies in `closure S`
   (`Convex.extremePoints_closure_convexHull_subset_closure_of_isCompact`,
   `Convex.extremePoints_closedConvexHull_subset_closure`). In particular, if `S` is closed or
   compact (or contained in a compact convex set `K`, or `E` is quasi-complete or finite
   dimensional), then `closure (convexHull ℝ S)` is compact and
   `(closure (convexHull ℝ S)).extremePoints ℝ ⊆ S`
   (`Convex.extremePoints_closure_convexHull_subset_of_isClosed`,
   `Convex.extremePoints_closure_convexHull_subset_of_isCompact`,
   `Convex.extremePoints_closedConvexHull_subset_of_isCompact`,
   `Convex.extremePoints_closure_convexHull_subset_of_isClosed_of_subset`,
   `Convex.extremePoints_closure_convexHull_subset_of_subset`,
   `Convex.isCompact_closure_convexHull_of_quasiComplete`,
   `Convex.extremePoints_closure_convexHull_subset_of_quasiComplete`,
   `Convex.isCompact_closure_convexHull_of_finiteDimensional`,
   `Convex.extremePoints_closure_convexHull_subset_finiteDimensional`).
3. **Krein–Milman characterization of closed generating sets**: for a compact convex set `K` and a
   subset `S ⊆ K`, `closure (convexHull ℝ S) = K` holds if and only if
   `K.extremePoints ℝ ⊆ closure S`
   (`Convex.closure_convexHull_eq_iff_extremePoints_subset_closure`),
   and when `S` is closed, if and only if `K.extremePoints ℝ ⊆ S`
   (`Convex.closure_convexHull_eq_iff_extremePoints_subset`); hence `closure (K.extremePoints ℝ)`
   is the smallest closed subset of `K` with closed convex hull `K`.
4. **Examples and sharpness**: the unit sphere in `EuclideanSpace ℝ (Fin 2)`
   (`Convex.extremePoints_closure_convexHull_sphere_fin2`) and the non-closed interval
   `Set.Ioo (0 : ℝ) 1` (`Convex.not_extremePoints_closure_convexHull_Ioo_subset`).

## Main declarations

* `Convex.eq_of_mem_extremePoints_of_sum_smul`,
  `Convex.mem_convexHull_biUnion_iff`, `Convex.isCompact_convexHull_biUnion`,
  `Convex.isCompact_convexHull_union`.
* `Convex.extremePoints_closure_convexHull_subset_closure_of_isCompact`,
  `Convex.extremePoints_closedConvexHull_subset_closure`,
  `Convex.extremePoints_closure_convexHull_subset_of_isClosed`,
  `Convex.extremePoints_closure_convexHull_subset_of_isCompact`,
  `Convex.extremePoints_closedConvexHull_subset_of_isCompact`,
  `Convex.extremePoints_closure_convexHull_subset_closure_of_isCompact_of_subset`,
  `Convex.extremePoints_closure_convexHull_subset_of_isClosed_of_subset`,
  `Convex.extremePoints_closure_convexHull_subset_of_subset`,
  `Convex.isCompact_closure_convexHull_of_quasiComplete`,
  `Convex.extremePoints_closure_convexHull_subset_of_quasiComplete`,
  `Convex.isCompact_closure_convexHull_of_finiteDimensional`,
  `Convex.extremePoints_closure_convexHull_subset_finiteDimensional`.
* `Convex.closure_convexHull_eq_iff_extremePoints_subset_closure`,
  `Convex.closure_convexHull_eq_iff_extremePoints_subset`,
  `Convex.closure_extremePoints_subset_of_closure_convexHull_eq`.
* `Convex.extremePoints_closure_convexHull_sphere_fin2`,
  `Convex.not_extremePoints_closure_convexHull_Ioo_subset`.
-/

public section

open Filter Finset Set TopologicalSpace
open scoped Pointwise Topology

namespace Convex

/-! ### Section 1: Extreme-Point Convex Combinations and Finite Unions -/

section FiniteConvexUnions

/-- If a finite convex combination of points of a convex set `K` equals an extreme point `x` of `K`,
then every summand carrying nonzero weight equals `x`. -/
theorem eq_of_mem_extremePoints_of_sum_smul {𝕜 E ι : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {K : Set E} (hK : Convex 𝕜 K) {x : E} (hx : x ∈ K.extremePoints 𝕜)
    {t : Finset ι} {w : ι → 𝕜} {z : ι → E}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, z i ∈ K)
    (hxsum : ∑ i ∈ t, w i • z i = x) {i : ι} (hi : i ∈ t) (hwi : w i ≠ 0) :
    z i = x := by
  classical
  let t' : Finset ι := {j ∈ t | w j ≠ 0}
  have hwpos : ∀ j ∈ t', 0 < w j := fun j hj =>
    (hw₀ j (Finset.mem_filter.mp hj).1).lt_of_ne' (Finset.mem_filter.mp hj).2
  have hcm : t'.centerMass w z = x := by
    rw [centerMass_filter_ne_zero, centerMass_eq_of_sum_1 _ _ hw₁, hxsum]
  have hzK : convexHull 𝕜 (z '' t') ⊆ K :=
    convexHull_min (Set.image_subset_iff.mpr fun j hj => hz j (Finset.mem_filter.mp hj).1) hK
  have hmem : z i ∈ ({x} : Set E) :=
    (isExtreme_singleton.mpr hx).mem_of_centerMass_mem hwpos hzK
      (hcm ▸ Set.mem_singleton x) (Finset.mem_filter.mpr ⟨hi, hwi⟩)
  exact Set.mem_singleton_iff.mp hmem

/-- A point lies in the convex hull of a finite union of nonempty convex sets `K i` (`i ∈ F`) if
and only if it can be written as a convex combination `∑ i ∈ F, w i • k i` with `k i ∈ K i`. -/
theorem mem_convexHull_biUnion_iff {𝕜 E ι : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {F : Finset ι} {K : ι → Set E}
    (hK_ne : ∀ i ∈ F, (K i).Nonempty) (hK_conv : ∀ i ∈ F, Convex 𝕜 (K i)) {x : E} :
    x ∈ convexHull 𝕜 (⋃ i ∈ F, K i) ↔
      ∃ (w : ι → 𝕜) (k : ι → E),
        (∀ i ∈ F, 0 ≤ w i) ∧ ∑ i ∈ F, w i = 1 ∧ (∀ i ∈ F, k i ∈ K i) ∧
          ∑ i ∈ F, w i • k i = x := by
  classical
  let C : Set E := { y | ∃ (w : ι → 𝕜) (k : ι → E),
    (∀ i ∈ F, 0 ≤ w i) ∧ ∑ i ∈ F, w i = 1 ∧ (∀ i ∈ F, k i ∈ K i) ∧ ∑ i ∈ F, w i • k i = y }
  change x ∈ convexHull 𝕜 (⋃ i ∈ F, K i) ↔ x ∈ C
  suffices h : convexHull 𝕜 (⋃ i ∈ F, K i) = C by rw [h]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro y hy
      simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨i₀, hi₀, hyi₀⟩ := hy
      have hchoice : ∀ i : ι, ∃ z : E, i ∈ F → z ∈ K i := fun i =>
        if hi : i ∈ F then let ⟨z, hz⟩ := hK_ne i hi; ⟨z, fun _ => hz⟩
        else ⟨0, fun h => False.elim (hi h)⟩
      choose k₀ hk₀ using hchoice
      refine ⟨fun i => if i = i₀ then 1 else 0,
        fun i => if i = i₀ then y else k₀ i, ?_, ?_, ?_, ?_⟩
      · intro i _
        dsimp only
        split_ifs <;> norm_num
      · simp [sum_ite_eq', hi₀]
      · intro i hi
        dsimp only
        split_ifs with hii₀
        · exact hii₀ ▸ hyi₀
        · exact hk₀ i hi
      · have hterm : ∀ i ∈ F, (if i = i₀ then (1 : 𝕜) else 0) •
            (if i = i₀ then y else k₀ i) = if i = i₀ then y else 0 := by
          intro i _
          split_ifs <;> simp
        rw [sum_congr rfl hterm]
        simp [sum_ite_eq', hi₀]
    · rintro x ⟨w₁, k₁, hw₁0, hw₁1, hk₁, rfl⟩ y ⟨w₂, k₂, hw₂0, hw₂1, hk₂, rfl⟩ a b ha hb hab
      let u : ι → 𝕜 := fun i => a * w₁ i + b * w₂ i
      have hchoice : ∀ i : ι, ∃ z : E, i ∈ F → z ∈ K i := fun i =>
        if hi : i ∈ F then let ⟨z, hz⟩ := hK_ne i hi; ⟨z, fun _ => hz⟩
        else ⟨0, fun h => False.elim (hi h)⟩
      choose k₀ hk₀ using hchoice
      let k' : ι → E := fun i =>
        if hu : u i = 0 then k₀ i else ((a * w₁ i) / u i) • k₁ i + ((b * w₂ i) / u i) • k₂ i
      refine ⟨u, k', ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact add_nonneg (mul_nonneg ha (hw₁0 i hi)) (mul_nonneg hb (hw₂0 i hi))
      · simp only [u, sum_add_distrib, ← mul_sum, hw₁1, hw₂1, mul_one, hab]
      · intro i hi
        dsimp [k']
        split_ifs with hu
        · exact hk₀ i hi
        · have hu_pos : 0 < u i :=
            (add_nonneg (mul_nonneg ha (hw₁0 i hi)) (mul_nonneg hb (hw₂0 i hi))).lt_of_ne' hu
          refine hK_conv i hi (hk₁ i hi) (hk₂ i hi)
            (div_nonneg (mul_nonneg ha (hw₁0 i hi)) hu_pos.le)
            (div_nonneg (mul_nonneg hb (hw₂0 i hi)) hu_pos.le) ?_
          rw [← add_div, div_self hu]
      · have hterm : ∀ i ∈ F, u i • k' i = (a * w₁ i) • k₁ i + (b * w₂ i) • k₂ i := by
          intro i hi
          dsimp [k']
          split_ifs with hu
          · have hnon1 : 0 ≤ a * w₁ i := mul_nonneg ha (hw₁0 i hi)
            have hnon2 : 0 ≤ b * w₂ i := mul_nonneg hb (hw₂0 i hi)
            have h1 : a * w₁ i = 0 := by linarith [show a * w₁ i + b * w₂ i = 0 from hu]
            have h2 : b * w₂ i = 0 := by linarith [show a * w₁ i + b * w₂ i = 0 from hu]
            simp [hu, h1, h2]
          · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hu, mul_div_cancel₀ _ hu]
        rw [sum_congr rfl hterm, sum_add_distrib, smul_sum, smul_sum]
        congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;> rw [smul_smul]
  · rintro _ ⟨w, k, hw₀, hw₁, hk, rfl⟩
    refine (convex_convexHull 𝕜 _).sum_mem hw₀ hw₁ fun i hi => subset_convexHull 𝕜 _ ?_
    exact mem_iUnion₂.mpr ⟨i, hi, hk i hi⟩

/-- In a real topological vector space, the convex hull of a finite union of compact convex sets
is compact. -/
private theorem isCompact_convexHull_biUnion {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {F : Finset ι} {K : ι → Set E}
    (hK_comp : ∀ i ∈ F, IsCompact (K i)) (hK_conv : ∀ i ∈ F, Convex ℝ (K i)) :
    IsCompact (convexHull ℝ (⋃ i ∈ F, K i)) := by
  classical
  let F' : Finset ι := {i ∈ F | (K i).Nonempty}
  have hunion : (⋃ i ∈ F, K i) = ⋃ i ∈ F', K i := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, hi, hxi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, ⟨x, hxi⟩⟩, hxi⟩
    · rintro ⟨i, hi, hxi⟩
      exact ⟨i, (Finset.mem_filter.mp hi).1, hxi⟩
  rw [hunion]
  by_cases hF' : F' = ∅
  · simp [hF']
  have hK_ne' : ∀ i ∈ F', (K i).Nonempty := fun i hi => (Finset.mem_filter.mp hi).2
  have hK_comp' : ∀ i ∈ F', IsCompact (K i) := fun i hi => hK_comp i (Finset.mem_filter.mp hi).1
  have hK_conv' : ∀ i ∈ F', Convex ℝ (K i) := fun i hi => hK_conv i (Finset.mem_filter.mp hi).1
  let Δ : Set (F' → ℝ) := (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ∩ { t | ∑ i, t i = 1 }
  let PK : Set (F' → E) := Set.univ.pi fun i => K i.1
  have hΔ : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have hPK : IsCompact PK := isCompact_univ_pi fun i => hK_comp' i.1 i.2
  let φ : (F' → ℝ) × (F' → E) → E := fun p => ∑ i : F', p.1 i • p.2 i
  have himg : convexHull ℝ (⋃ i ∈ F', K i) = φ '' (Δ ×ˢ PK) := by
    ext x
    rw [mem_convexHull_biUnion_iff hK_ne' hK_conv']
    constructor
    · rintro ⟨w, k, hw₀, hw₁, hk, rfl⟩
      have hw_le : ∀ i ∈ F', w i ≤ 1 := fun i hi => by
        rw [← hw₁]
        exact single_le_sum hw₀ hi
      refine ⟨(fun i : F' => w i.1, fun i : F' => k i.1),
        ⟨⟨fun i _ => ⟨hw₀ i.1 i.2, hw_le i.1 i.2⟩, ?_⟩, fun i _ => hk i.1 i.2⟩, ?_⟩
      · change (∑ i ∈ F'.attach, w i.1) = 1
        rw [Finset.sum_attach F' w]
        exact hw₁
      · change (∑ i ∈ F'.attach, w i.1 • k i.1) = ∑ i ∈ F', w i • k i
        exact Finset.sum_attach F' (fun i => w i • k i)
    · rintro ⟨⟨t, k⟩, ⟨⟨ht₀, ht₁⟩, hk⟩, rfl⟩
      have hchoice : ∀ i : ι, ∃ z : E, i ∈ F' → z ∈ K i := fun i =>
        if hi : i ∈ F' then let ⟨z, hz⟩ := hK_ne' i hi; ⟨z, fun _ => hz⟩
        else ⟨0, fun h => False.elim (hi h)⟩
      choose k₀ hk₀ using hchoice
      refine ⟨fun i => if hi : i ∈ F' then t ⟨i, hi⟩ else 0,
        fun i => if hi : i ∈ F' then k ⟨i, hi⟩ else k₀ i, ?_, ?_, ?_, ?_⟩
      · intro i hi
        simpa [hi] using (ht₀ ⟨i, hi⟩ (mem_univ _)).1
      · rw [← Finset.sum_attach F' (fun i => if hi : i ∈ F' then t ⟨i, hi⟩ else 0)]
        have hcongr : ∑ x ∈ F'.attach, (if hi : x.1 ∈ F' then t ⟨x.1, hi⟩ else 0) =
            ∑ x ∈ F'.attach, t x :=
          Finset.sum_congr rfl fun x _ => by simp [x.2]
        rw [hcongr]
        exact ht₁
      · intro i hi
        simpa [hi] using hk ⟨i, hi⟩ (mem_univ _)
      · have hterm : ∀ i ∈ F',
            (if hi : i ∈ F' then t ⟨i, hi⟩ else 0) •
              (if hi : i ∈ F' then k ⟨i, hi⟩ else k₀ i) =
              if hi : i ∈ F' then t ⟨i, hi⟩ • k ⟨i, hi⟩ else 0 := by
          intro i hi
          simp [hi]
        rw [sum_congr rfl hterm,
          ← Finset.sum_attach F' (fun i => if hi : i ∈ F' then t ⟨i, hi⟩ • k ⟨i, hi⟩ else 0)]
        exact Finset.sum_congr rfl fun x _ => by simp [x.2]
  rw [himg]
  exact (hΔ.prod hPK).image (by fun_prop)

/-- In a real topological vector space, the convex hull of the union of two compact convex sets is
compact. -/
theorem isCompact_convexHull_union {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hc₁ : Convex ℝ K₁)
    (hK₂ : IsCompact K₂) (hc₂ : Convex ℝ K₂) :
    IsCompact (convexHull ℝ (K₁ ∪ K₂)) := by
  let K : Bool → Set E := fun b => if b then K₁ else K₂
  have hunion : K₁ ∪ K₂ = ⋃ b ∈ (Finset.univ : Finset Bool), K b := by
    ext x
    simp [K, or_comm]
  rw [hunion]
  refine isCompact_convexHull_biUnion ?_ ?_
  · rintro (_ | _) _ <;> simp [K, hK₁, hK₂]
  · rintro (_ | _) _ <;> simp [K, hc₁, hc₂]

end FiniteConvexUnions

/-! ### Section 2: Milman's Partial Converse to the Krein–Milman Theorem -/

section MilmanConverse

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Milman's partial converse (closure form)**: in a Hausdorff locally convex real topological
vector space, if the closed convex hull `closure (convexHull ℝ S)` is compact, then all of its
extreme points lie in `closure S`. -/
theorem extremePoints_closure_convexHull_subset_closure_of_isCompact {S : Set E}
    (hK : IsCompact (closure (convexHull ℝ S))) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ closure S := by
  classical
  intro x hx
  have hxK : x ∈ closure (convexHull ℝ S) := hx.1
  let S' : Set E := closure S
  have hS'_sub : S' ⊆ closure (convexHull ℝ S) := closure_mono (subset_convexHull ℝ S)
  have hS'_comp : IsCompact S' := hK.of_isClosed_subset isClosed_closure hS'_sub
  have hcl_eq : closure (convexHull ℝ S') = closure (convexHull ℝ S) := by
    rw [← closedConvexHull_eq_closure_convexHull, ← closedConvexHull_eq_closure_convexHull,
      closedConvexHull_closure_eq_closedConvexHull]
  rw [mem_closure_iff]
  intro U hU_open hxU
  have hU_nhds : U ∈ 𝓝 x := hU_open.mem_nhds hxU
  have h0_nhds : (fun z : E => x + z) ⁻¹' U ∈ 𝓝 (0 : E) := by
    have hcont : Continuous (fun z : E => x + z) := continuous_const_add x
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
  obtain ⟨W, ⟨hW_nhds, hW_closed, hW_abs⟩, hWU⟩ :=
    (nhds_hasBasis_absConvex_closed ℝ E).mem_iff.mp h0_nhds
  have h0_intW : (0 : E) ∈ interior W := mem_interior_iff_mem_nhds.mpr hW_nhds
  let cover : E → Set E := fun y => y +ᵥ interior W
  have hcover_open : ∀ y, IsOpen (cover y) := fun y => isOpen_interior.vadd y
  have hcover_mem : ∀ y, y ∈ cover y := fun y => ⟨0, h0_intW, by simp⟩
  have hsubcover : S' ⊆ ⋃ y ∈ S', cover y := fun y hy => mem_iUnion₂.mpr ⟨y, hy, hcover_mem y⟩
  obtain ⟨F₀, hF₀S', hF₀_fin, hS'_cover₀⟩ :=
    hS'_comp.elim_finite_subcover_image (fun y _ => hcover_open y) hsubcover
  let F : Finset E := hF₀_fin.toFinset
  have hFS' : ∀ y ∈ F, y ∈ S' := fun y hy => hF₀S' (hF₀_fin.mem_toFinset.mp hy)
  have hS'_cover : S' ⊆ ⋃ y ∈ F, cover y := by
    intro s hs
    obtain ⟨y, hyF₀, hsy⟩ := mem_iUnion₂.mp (hS'_cover₀ hs)
    exact mem_iUnion₂.mpr ⟨y, hF₀_fin.mem_toFinset.mpr hyF₀, hsy⟩
  let K : E → Set E := fun y => closure (convexHull ℝ (S' ∩ (y +ᵥ W)))
  have hK_ne : ∀ y ∈ F, (K y).Nonempty := fun y hy =>
    ⟨y, subset_closure <| subset_convexHull ℝ _ ⟨hFS' y hy, ⟨0, interior_subset h0_intW, by simp⟩⟩⟩
  have hK_conv : ∀ y ∈ F, Convex ℝ (K y) := fun y _ => (convex_convexHull ℝ _).closure
  have hK_sub_K : ∀ y ∈ F, K y ⊆ closure (convexHull ℝ S) := by
    intro y _
    rw [← hcl_eq]
    exact closure_mono (convexHull_mono inter_subset_left)
  have hK_comp : ∀ y ∈ F, IsCompact (K y) := fun y hy =>
    hK.of_isClosed_subset isClosed_closure (hK_sub_K y hy)
  have hK_sub_W : ∀ y ∈ F, K y ⊆ y +ᵥ W := fun y _ =>
    closure_minimal (convexHull_min inter_subset_right (hW_abs.2.vadd y)) (hW_closed.vadd y)
  let C : Set E := convexHull ℝ (⋃ y ∈ F, K y)
  have hC_comp : IsCompact C := isCompact_convexHull_biUnion hK_comp hK_conv
  have hS_sub_C : S ⊆ C := by
    intro s hs
    have hs' : s ∈ S' := subset_closure hs
    obtain ⟨y, hyF, hsy⟩ := mem_iUnion₂.mp (hS'_cover hs')
    have hsyW : s ∈ y +ᵥ W := (vadd_set_mono interior_subset) hsy
    refine subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨y, hyF, ?_⟩)
    exact subset_closure (subset_convexHull ℝ _ ⟨hs', hsyW⟩)
  have hK_sub_C : closure (convexHull ℝ S) ⊆ C :=
    closure_minimal (convexHull_min hS_sub_C (convex_convexHull ℝ _)) hC_comp.isClosed
  have hxC : x ∈ C := hK_sub_C hxK
  rw [mem_convexHull_biUnion_iff hK_ne hK_conv] at hxC
  obtain ⟨w, k, hw₀, hw₁, hk, hsum⟩ := hxC
  have hex_ne : ∃ y₀ ∈ F, w y₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hsum0 : ∑ y ∈ F, w y = 0 := sum_eq_zero hzero
    linarith
  obtain ⟨y₀, hy₀F, hwy₀⟩ := hex_ne
  have hky₀_eq : k y₀ = x :=
    (convex_convexHull ℝ S).closure.eq_of_mem_extremePoints_of_sum_smul hx hw₀ hw₁
      (fun y hy => hK_sub_K y hy (hk y hy)) hsum hy₀F hwy₀
  have hxy₀W : x ∈ y₀ +ᵥ W := hky₀_eq ▸ hK_sub_W y₀ hy₀F (hk y₀ hy₀F)
  obtain ⟨v, hvW, hvy₀⟩ := hxy₀W
  change y₀ + v = x at hvy₀
  have hvneg : -v ∈ W := hW_abs.1.neg_mem_iff.mpr hvW
  have hy₀U : y₀ ∈ U := by
    have hxU' : x + -v ∈ U := hWU hvneg
    have heq : x + -v = y₀ := by rw [← hvy₀]; abel
    rwa [heq] at hxU'
  exact mem_closure_iff.mp (hFS' y₀ hy₀F) U hU_open hy₀U

/-- **Milman's partial converse (`closedConvexHull` closure form)**: if `closedConvexHull ℝ S` is
compact in a Hausdorff locally convex real topological vector space, then its extreme points lie
in `closure S`. -/
theorem extremePoints_closedConvexHull_subset_closure {S : Set E}
    (hK : IsCompact (closedConvexHull ℝ S)) :
    (closedConvexHull ℝ S).extremePoints ℝ ⊆ closure S := by
  rw [closedConvexHull_eq_closure_convexHull] at hK ⊢
  exact extremePoints_closure_convexHull_subset_closure_of_isCompact hK

/-- **Milman's partial converse (closed subset form)**: if `S` is closed and
`closure (convexHull ℝ S)` is compact in a Hausdorff locally convex real topological vector space,
then every extreme point of `closure (convexHull ℝ S)` belongs to `S`. -/
theorem extremePoints_closure_convexHull_subset_of_isClosed {S : Set E}
    (hS : IsClosed S) (hK : IsCompact (closure (convexHull ℝ S))) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ S :=
  (extremePoints_closure_convexHull_subset_closure_of_isCompact hK).trans hS.closure_eq.subset

/-- **Milman's partial converse (compact subset form)**: if `S` and `closure (convexHull ℝ S)` are
compact in a Hausdorff locally convex real topological vector space, then every extreme point of
`closure (convexHull ℝ S)` belongs to `S`. -/
theorem extremePoints_closure_convexHull_subset_of_isCompact {S : Set E}
    (hS : IsCompact S) (hK : IsCompact (closure (convexHull ℝ S))) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ S :=
  extremePoints_closure_convexHull_subset_of_isClosed hS.isClosed hK

/-- **Milman's partial converse (`closedConvexHull` compact form)**: if `S` and
`closedConvexHull ℝ S` are compact in a Hausdorff locally convex real topological vector space, then
every extreme point of `closedConvexHull ℝ S` belongs to `S`. -/
theorem extremePoints_closedConvexHull_subset_of_isCompact {S : Set E}
    (hS : IsCompact S) (hK : IsCompact (closedConvexHull ℝ S)) :
    (closedConvexHull ℝ S).extremePoints ℝ ⊆ S := by
  rw [closedConvexHull_eq_closure_convexHull] at hK ⊢
  exact extremePoints_closure_convexHull_subset_of_isCompact hS hK

/-- **Milman's partial converse inside a compact convex ambient set (closure form)**: if `S ⊆ K`
with `K` compact and convex, then `(closure (convexHull ℝ S)).extremePoints ℝ ⊆ closure S`. -/
theorem extremePoints_closure_convexHull_subset_closure_of_isCompact_of_subset {K S : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hSK : S ⊆ K) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ closure S := by
  have hcl_sub : closure (convexHull ℝ S) ⊆ K :=
    closure_minimal (convexHull_min hSK hK_conv) hK_comp.isClosed
  have hcl_comp : IsCompact (closure (convexHull ℝ S)) :=
    hK_comp.of_isClosed_subset isClosed_closure hcl_sub
  exact extremePoints_closure_convexHull_subset_closure_of_isCompact hcl_comp

/-- **Milman's partial converse inside a compact convex ambient set (closed subset form)**: if `S`
is closed and `S ⊆ K` for a compact convex set `K`, then
`(closure (convexHull ℝ S)).extremePoints ℝ ⊆ S`. -/
theorem extremePoints_closure_convexHull_subset_of_isClosed_of_subset {K S : Set E}
    (hS : IsClosed S) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hSK : S ⊆ K) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ S :=
  (extremePoints_closure_convexHull_subset_closure_of_isCompact_of_subset
    hK_comp hK_conv hSK).trans hS.closure_eq.subset

/-- **Milman's partial converse inside a compact convex ambient set**: if `S` is compact and
`S ⊆ K` for a compact convex set `K`, then `(closure (convexHull ℝ S)).extremePoints ℝ ⊆ S`. -/
theorem extremePoints_closure_convexHull_subset_of_subset {K S : Set E}
    (hS : IsCompact S) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hSK : S ⊆ K) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ S :=
  extremePoints_closure_convexHull_subset_of_isClosed_of_subset hS.isClosed hK_comp hK_conv hSK

end MilmanConverse

section QuasiCompleteAndFiniteDimensional

/-- **Compactness of closed convex hull in quasi-complete spaces**: in a quasi-complete locally
convex real topological vector space, the closed convex hull `closure (convexHull ℝ S)` of any
compact set `S` is compact. -/
theorem isCompact_closure_convexHull_of_quasiComplete {E : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (closure (convexHull ℝ S)) :=
  isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := ℝ) hS.totallyBounded.convexHull

/-- **Milman's partial converse in quasi-complete spaces**: in a quasi-complete Hausdorff locally
convex real topological vector space (in particular, any complete locally convex or Banach space),
the extreme points of the closed convex hull of any compact set `S` belong to `S`. -/
theorem extremePoints_closure_convexHull_subset_of_quasiComplete {E : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [T2Space E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [QuasiCompleteSpace ℝ E] {S : Set E} (hS : IsCompact S) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ S :=
  extremePoints_closure_convexHull_subset_of_isCompact hS
    (isCompact_closure_convexHull_of_quasiComplete hS)

/-- **Compactness of closed convex hull in finite-dimensional spaces**: in a finite-dimensional
Hausdorff real topological vector space, the closed convex hull `closure (convexHull ℝ S)` of any
compact set `S` is compact (and equals `convexHull ℝ S`). -/
theorem isCompact_closure_convexHull_of_finiteDimensional {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsCompact S) :
    IsCompact (closure (convexHull ℝ S)) := by
  rw [hS.convexHull.isClosed.closure_eq]
  exact hS.convexHull

/-- **Milman's partial converse in finite-dimensional spaces**: in a finite-dimensional Hausdorff
real topological vector space, the convex hull of a compact set `S` is already compact and closed,
and all extreme points of `closure (convexHull ℝ S)` belong to `S`. -/
theorem extremePoints_closure_convexHull_subset_finiteDimensional {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsCompact S) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ S := by
  rw [hS.convexHull.isClosed.closure_eq]
  exact extremePoints_convexHull_subset

end QuasiCompleteAndFiniteDimensional

/-! ### Section 3: Krein–Milman Characterization of Closed Generating Sets -/

section KreinMilmanCharacterization

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Milman's converse to Krein–Milman (closure form)**: for a compact convex set `K` and a
subset `S ⊆ K`, `closure (convexHull ℝ S) = K` if and only if `K.extremePoints ℝ ⊆ closure S`. -/
theorem closure_convexHull_eq_iff_extremePoints_subset_closure {K S : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hSK : S ⊆ K) :
    closure (convexHull ℝ S) = K ↔ K.extremePoints ℝ ⊆ closure S := by
  constructor
  · intro hEq
    rw [← hEq]
    exact extremePoints_closure_convexHull_subset_closure_of_isCompact_of_subset hK_comp hK_conv hSK
  · intro hext
    apply (closure_minimal (convexHull_min hSK hK_conv) hK_comp.isClosed).antisymm
    calc
      K = closure (convexHull ℝ (K.extremePoints ℝ)) :=
        (closure_convexHull_extremePoints hK_comp hK_conv).symm
      _ ⊆ closure (convexHull ℝ (closure S)) := closure_mono (convexHull_mono hext)
      _ = closure (convexHull ℝ S) := by
        rw [← closedConvexHull_eq_closure_convexHull, ← closedConvexHull_eq_closure_convexHull,
          closedConvexHull_closure_eq_closedConvexHull]

/-- **Milman's converse to Krein–Milman (closed generating set)**: for a compact convex set `K`
and a closed subset `S ⊆ K`, `closure (convexHull ℝ S) = K` if and only if
`K.extremePoints ℝ ⊆ S`. -/
theorem closure_convexHull_eq_iff_extremePoints_subset {K S : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hS : IsClosed S) (hSK : S ⊆ K) :
    closure (convexHull ℝ S) = K ↔ K.extremePoints ℝ ⊆ S := by
  simpa [hS.closure_eq] using
    closure_convexHull_eq_iff_extremePoints_subset_closure hK_comp hK_conv hSK

/-- Minimal closed generating property: `closure (K.extremePoints ℝ)` is contained in every closed
subset `S ⊆ K` whose closed convex hull equals `K`. -/
theorem closure_extremePoints_subset_of_closure_convexHull_eq {K S : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hS : IsClosed S) (hSK : S ⊆ K)
    (hEq : closure (convexHull ℝ S) = K) :
    closure (K.extremePoints ℝ) ⊆ S :=
  closure_minimal
    ((closure_convexHull_eq_iff_extremePoints_subset hK_comp hK_conv hS hSK).mp hEq) hS

end KreinMilmanCharacterization

/-! ### Section 4: Examples and Sharpness -/

section Examples

/-- On `EuclideanSpace ℝ (Fin 2)`, the closed convex hull of the unit sphere
`S = Metric.sphere 0 1` equals the closed unit ball, its extreme points equal `S` by Milman's
converse together with strict convexity, the origin is a non-extreme point of the closed convex
hull, and `(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]` is an extreme point in `S`. -/
theorem extremePoints_closure_convexHull_sphere_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let S : Set E := Metric.sphere (0 : E) 1
    let e₀ : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    IsCompact S ∧
      IsCompact (closure (convexHull ℝ S)) ∧
      closure (convexHull ℝ S) = Metric.closedBall (0 : E) 1 ∧
      (closure (convexHull ℝ S)).extremePoints ℝ = S ∧
      (0 : E) ∈ closure (convexHull ℝ S) ∧
      (0 : E) ∉ (closure (convexHull ℝ S)).extremePoints ℝ ∧
      e₀ ∈ (closure (convexHull ℝ S)).extremePoints ℝ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let S : Set E := Metric.sphere (0 : E) 1
  let e₀ : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  have hS_comp : IsCompact S := isCompact_sphere (0 : E) 1
  have hconv_eq : convexHull ℝ S = Metric.closedBall (0 : E) 1 :=
    convexHull_sphere_eq_closedBall (0 : E) 1
  have hcl_eq : closure (convexHull ℝ S) = Metric.closedBall (0 : E) 1 := by
    rw [hconv_eq, Metric.isClosed_closedBall.closure_eq]
  have hK_comp : IsCompact (closure (convexHull ℝ S)) := by
    rw [hcl_eq]
    exact isCompact_closedBall (0 : E) 1
  have hext_eq : (closure (convexHull ℝ S)).extremePoints ℝ = S := by
    refine Subset.antisymm (extremePoints_closure_convexHull_subset_of_isCompact hS_comp hK_comp) ?_
    rw [hcl_eq]
    exact StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : E) 1
  have h0_mem : (0 : E) ∈ closure (convexHull ℝ S) := by
    rw [hcl_eq]
    exact Metric.mem_closedBall_self zero_le_one
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have he₀_sphere : e₀ ∈ S := by
    simpa [S] using he₀_norm
  have h0_not_ext : (0 : E) ∉ (closure (convexHull ℝ S)).extremePoints ℝ := by
    rw [hext_eq]
    simp [S]
  have he₀_ext : e₀ ∈ (closure (convexHull ℝ S)).extremePoints ℝ := by
    rw [hext_eq]
    exact he₀_sphere
  exact ⟨hS_comp, hK_comp, hcl_eq, hext_eq, h0_mem, h0_not_ext, he₀_ext⟩

/-- Sharpness of closedness of `S`: for the open interval `S = Set.Ioo (0 : ℝ) 1`, the closed
convex hull `Set.Icc (0 : ℝ) 1` is compact and satisfies Milman's closure inclusion
`(closure (convexHull ℝ S)).extremePoints ℝ ⊆ closure S`, yet `(0 : ℝ)` and `(1 : ℝ)` are extreme
points lying outside `S`. -/
theorem not_extremePoints_closure_convexHull_Ioo_subset :
    let S : Set ℝ := Set.Ioo (0 : ℝ) 1
    IsCompact (closure (convexHull ℝ S)) ∧
      (closure (convexHull ℝ S)).extremePoints ℝ = {0, 1} ∧
      (closure (convexHull ℝ S)).extremePoints ℝ ⊆ closure S ∧
      ¬ ((closure (convexHull ℝ S)).extremePoints ℝ ⊆ S) := by
  dsimp only
  let S : Set ℝ := Set.Ioo (0 : ℝ) 1
  have hconv : convexHull ℝ S = S := (convex_Ioo (0 : ℝ) 1).convexHull_eq
  have hcl : closure (convexHull ℝ S) = Set.Icc (0 : ℝ) 1 := by
    rw [hconv, closure_Ioo zero_ne_one]
  have hK : IsCompact (closure (convexHull ℝ S)) := by
    rw [hcl]
    exact isCompact_Icc
  have hext : (closure (convexHull ℝ S)).extremePoints ℝ = {0, 1} := by
    rw [hcl]
    exact Set.extremePoints_Icc zero_le_one
  have hsub_cl : (closure (convexHull ℝ S)).extremePoints ℝ ⊆ closure S :=
    extremePoints_closure_convexHull_subset_closure_of_isCompact hK
  have hnot : ¬ ((closure (convexHull ℝ S)).extremePoints ℝ ⊆ S) := by
    intro h
    have h0 : (0 : ℝ) ∈ S := h (by rw [hext]; simp)
    norm_num [S] at h0
  exact ⟨hK, hext, hsub_cl, hnot⟩

end Examples

end Convex
