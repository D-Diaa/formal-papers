module

public import PaperLib.Optimization.NonlinearProgramming.DirectSearch.Mesh

import Mathlib.Algebra.BigOperators.Pi

/-!
# Positive Spanning Sets, Coordinate Positive Bases, and Diagonal Step Scaling

Domain-agnostic theory of positive spanning sets (building on
`PaperLib.DirectSearch.IsPositiveSpanningSet` and `PaperLib.DirectSearch.signedBasisSet` from
`PaperLib.Optimization.NonlinearProgramming.DirectSearch.Mesh`), standard real and integer
coordinate positive bases, and diagonally scaled poll vectors with Euclidean box-norm bounds for
direct search optimization (Audet–Dennis 2006; Audet–Hare 2017):

1. **Positive spanning sets**: finite-combination equivalence
   `PaperLib.DirectSearch.isPositiveSpanningSet_iff_exists_finset_sum`, `Set.univ` / `∅`
   characterizations, `LinearEquiv` bidirectional invariance, linear span, dual functional
   vanishing, and inner-product stationarity / descent-direction guarantees.
2. **Coordinate positive bases**: `PaperLib.DirectSearch.coordDirPos`,
   `PaperLib.DirectSearch.coordDirNeg`, `PaperLib.DirectSearch.coordPositiveBasis` (`Fin d → ℝ`),
   `PaperLib.DirectSearch.intCoordPositiveBasis` (`Fin d → ℤ`), `Finset` realization
   `PaperLib.DirectSearch.signedBasisFinset`, and exact cast bridges to
   `PaperLib.DirectSearch.signedBasisSet`.
3. **Diagonal step scaling**: `PaperLib.DirectSearch.diagScale`,
   `PaperLib.DirectSearch.diagScaleEuclidean`, coordinate evaluation, linearity, positive-spanning
   preservation, and box-norm bounds.
4. **Witnesses**: private positive, minimal, separation, and sharpness witnesses on
   `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.DirectSearch.isPositiveSpanningSet_iff_exists_finset_sum`,
  `PaperLib.DirectSearch.isPositiveSpanningSet_univ`,
  `PaperLib.DirectSearch.isPositiveSpanningSet_empty_iff`,
  `PaperLib.DirectSearch.not_isPositiveSpanningSet_empty`,
  `PaperLib.DirectSearch.isPositiveSpanningSet_image_linearEquiv`,
  `PaperLib.DirectSearch.IsPositiveSpanningSet.span_eq_top`,
  `PaperLib.DirectSearch.IsPositiveSpanningSet.linearMap_eq_zero_of_forall_nonpos`,
  `PaperLib.DirectSearch.IsPositiveSpanningSet.linearMap_eq_zero_of_forall_nonneg`,
  `PaperLib.DirectSearch.IsPositiveSpanningSet.eq_zero_of_forall_inner_nonneg`,
  `PaperLib.DirectSearch.IsPositiveSpanningSet.exists_inner_lt_zero`.
- `PaperLib.DirectSearch.coordDirPos`, `PaperLib.DirectSearch.coordDirNeg`,
  `PaperLib.DirectSearch.coordPositiveBasis`,
  `PaperLib.DirectSearch.isPositiveSpanningSet_coordPositiveBasis`,
  `PaperLib.DirectSearch.signedBasisFinset`, `PaperLib.DirectSearch.ncard_signedBasisSet`,
  `PaperLib.DirectSearch.signedBasisSet_eq_image_coordPositiveBasis`,
  `PaperLib.DirectSearch.norm_eq_one_of_mem_signedBasisSet`,
  `PaperLib.DirectSearch.abs_apply_le_one_of_mem_signedBasisSet`,
  `PaperLib.DirectSearch.intCoordPositiveBasis`,
  `PaperLib.DirectSearch.image_intCoordPositiveBasis_eq_coordPositiveBasis`,
  `PaperLib.DirectSearch.isPositiveSpanningSet_intCoordPositiveBasis_real`,
  `PaperLib.DirectSearch.image_intCoordPositiveBasis_eq_signedBasisSet`,
  `PaperLib.DirectSearch.isPositiveSpanningSet_intCoordPositiveBasis_euclidean`.
- `PaperLib.DirectSearch.diagScale`, `PaperLib.DirectSearch.diagScaleLinearMap`,
  `PaperLib.DirectSearch.diagScaleLinearEquiv`,
  `PaperLib.DirectSearch.isPositiveSpanningSet_diagScale_iff`,
  `PaperLib.DirectSearch.diagScaleEuclidean`, `PaperLib.DirectSearch.diagScaleEuclideanLinearMap`,
  `PaperLib.DirectSearch.diagScaleEuclideanLinearEquiv`,
  `PaperLib.DirectSearch.isPositiveSpanningSet_diagScaleEuclidean_iff`,
  `PaperLib.DirectSearch.norm_diagScaleEuclidean_le`,
  `PaperLib.DirectSearch.norm_diagScaleEuclidean_le_of_mem_signedBasisSet`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.DirectSearch

/-! ### Positive Spanning Sets -/

section PositiveSpanningSet

section Module

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Characterization of `PaperLib.DirectSearch.IsPositiveSpanningSet` via finite nonnegative
linear combinations. -/
theorem isPositiveSpanningSet_iff_exists_finset_sum {D : Set E} :
    IsPositiveSpanningSet D ↔
      ∀ v : E, ∃ s : Finset E, (↑s ⊆ D) ∧ ∃ c : E → ℝ,
        (∀ d ∈ s, 0 ≤ c d) ∧ v = ∑ d ∈ s, c d • d := by
  constructor
  · intro h v
    obtain ⟨c, hc_supp, hc_nonneg, hc_sum⟩ :=
      PointedCone.mem_hull_set.mp ((isPositiveSpanningSet_iff_mem_hull D).mp h v)
    exact ⟨c.support, hc_supp, c, fun d _ ↦ hc_nonneg d,
      by simpa [Finsupp.sum] using hc_sum.symm⟩
  · intro h
    rw [isPositiveSpanningSet_iff_mem_hull]
    intro v
    obtain ⟨s, hs, c, hc, rfl⟩ := h v
    exact Submodule.sum_mem _ fun d hd ↦
      PointedCone.smul_mem _ (hc d hd) (PointedCone.subset_hull (hs hd))

/-- The whole space `Set.univ` positively spans `E`. -/
theorem isPositiveSpanningSet_univ : IsPositiveSpanningSet (Set.univ : Set E) :=
  isPositiveSpanningSet_iff_exists_finset_sum.mpr fun v ↦
    ⟨{v}, Set.subset_univ _, fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp⟩

/-- The empty set positively spans `E` if and only if `E` is a subsingleton. -/
theorem isPositiveSpanningSet_empty_iff : IsPositiveSpanningSet (∅ : Set E) ↔ Subsingleton E := by
  rw [isPositiveSpanningSet_iff_exists_finset_sum]
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun v ↦ ?_, fun _ v ↦ ?_⟩
  · obtain ⟨s, hs, _, _, hv⟩ := h v
    simpa [Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hs)] using hv
  · exact ⟨∅, by simp, fun _ ↦ 0, fun _ hmem ↦ by simp at hmem,
      by simp [Subsingleton.elim v 0]⟩

/-- In a nontrivial real module `E`, the empty set cannot positively span `E`. -/
theorem not_isPositiveSpanningSet_empty [Nontrivial E] :
    ¬ IsPositiveSpanningSet (∅ : Set E) :=
  fun h ↦ not_subsingleton E (isPositiveSpanningSet_empty_iff.mp h)

/-- Bidirectional invariance of `PaperLib.DirectSearch.IsPositiveSpanningSet` under linear
equivalences. -/
theorem isPositiveSpanningSet_image_linearEquiv {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (D : Set E) :
    IsPositiveSpanningSet (e '' D) ↔ IsPositiveSpanningSet D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have himg : e.symm '' (e '' D) = D := by ext x; simp
  simpa [himg] using h.map_linearEquiv e.symm

/-- Any positive spanning set spans `E` as a real module. -/
theorem IsPositiveSpanningSet.span_eq_top {D : Set E} (h : IsPositiveSpanningSet D) :
    Submodule.span ℝ D = ⊤ :=
  eq_top_iff.mpr fun v _ ↦
    PointedCone.hull_le_span ℝ D ((isPositiveSpanningSet_iff_mem_hull D).mp h v)

end Module

section Group

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear functional nonpositive on a positive spanning set `D` vanishes identically. -/
theorem IsPositiveSpanningSet.linearMap_eq_zero_of_forall_nonpos {D : Set E}
    (h : IsPositiveSpanningSet D) (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ d ∈ D, φ d ≤ 0) : φ = 0 := by
  have hcomb := isPositiveSpanningSet_iff_exists_finset_sum.mp h
  have hle : ∀ v : E, φ v ≤ 0 := fun v ↦ by
    obtain ⟨s, hs, c, hc, rfl⟩ := hcomb v
    rw [map_sum]
    exact Finset.sum_nonpos fun d hd ↦ by
      rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hc d hd) (hφ d (hs hd))
  ext v
  have hv1 := hle v
  have hv2 := hle (-v)
  rw [map_neg] at hv2
  rw [LinearMap.zero_apply]
  linarith

/-- A linear functional nonnegative on a positive spanning set `D` vanishes identically. -/
theorem IsPositiveSpanningSet.linearMap_eq_zero_of_forall_nonneg {D : Set E}
    (h : IsPositiveSpanningSet D) (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ d ∈ D, 0 ≤ φ d) : φ = 0 := by
  have hneg : (-φ) = 0 :=
    h.linearMap_eq_zero_of_forall_nonpos (-φ) fun d hd ↦ by simpa using hφ d hd
  simpa using congrArg Neg.neg hneg

end Group

end PositiveSpanningSet

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner-product stationarity: if `D` positively spans `H` and `0 ≤ ⟪g, d⟫_ℝ` for all `d ∈ D`,
then `g = 0`. -/
theorem IsPositiveSpanningSet.eq_zero_of_forall_inner_nonneg {D : Set H}
    (h : IsPositiveSpanningSet D) {g : H} (hg : ∀ d ∈ D, 0 ≤ ⟪g, d⟫_ℝ) : g = 0 := by
  let φ : H →ₗ[ℝ] ℝ := (innerSL ℝ g).toLinearMap
  have hφ : φ = 0 := h.linearMap_eq_zero_of_forall_nonneg φ fun d hd ↦ by simpa [φ] using hg d hd
  simpa [φ] using LinearMap.congr_fun hφ g

/-- Descent-direction guarantee: if `D` positively spans `H` and `g ≠ 0`, then some `d ∈ D`
satisfies `⟪g, d⟫_ℝ < 0`. -/
theorem IsPositiveSpanningSet.exists_inner_lt_zero {D : Set H}
    (h : IsPositiveSpanningSet D) {g : H} (hg : g ≠ 0) : ∃ d ∈ D, ⟪g, d⟫_ℝ < 0 := by
  by_contra hno
  push Not at hno
  exact hg (h.eq_zero_of_forall_inner_nonneg hno)

end InnerProduct

/-! ### Standard Coordinate and Integer Positive Spanning Sets -/

section CoordinatePositiveBasis

/-- Positive `i`-th standard coordinate direction `eᵢ = Pi.single i 1` in `Fin d → ℝ`. -/
def coordDirPos {d : ℕ} (i : Fin d) : Fin d → ℝ := Pi.single i 1

theorem coordDirPos_def {d : ℕ} (i : Fin d) : coordDirPos i = Pi.single i 1 := by rfl

@[simp, grind =]
theorem coordDirPos_apply {d : ℕ} (i j : Fin d) :
    coordDirPos i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

/-- Negative `i`-th standard coordinate direction `-eᵢ = Pi.single i (-1)` in `Fin d → ℝ`. -/
def coordDirNeg {d : ℕ} (i : Fin d) : Fin d → ℝ := Pi.single i (-1)

theorem coordDirNeg_def {d : ℕ} (i : Fin d) : coordDirNeg i = Pi.single i (-1) := by rfl

@[simp, grind =]
theorem coordDirNeg_apply {d : ℕ} (i j : Fin d) :
    coordDirNeg i j = if j = i then -1 else 0 := Pi.single_apply i (-1) j

theorem coordDirNeg_eq_neg_coordDirPos {d : ℕ} (i : Fin d) :
    coordDirNeg i = -coordDirPos i := by ext j; simp [apply_ite]

@[simp]
theorem coordDirPos_inj {d : ℕ} {i j : Fin d} : coordDirPos i = coordDirPos j ↔ i = j :=
  ⟨fun h ↦ by_contra fun hne ↦ by have hi := congrFun h i; simp [hne] at hi, congrArg _⟩

@[simp]
theorem coordDirNeg_inj {d : ℕ} {i j : Fin d} : coordDirNeg i = coordDirNeg j ↔ i = j :=
  ⟨fun h ↦ by_contra fun hne ↦ by have hi := congrFun h i; simp [hne] at hi, congrArg _⟩

theorem coordDirPos_ne_coordDirNeg {d : ℕ} (i j : Fin d) : coordDirPos i ≠ coordDirNeg j := by
  intro h
  have hi := congrFun h i
  simp only [coordDirPos_apply, ↓reduceIte, coordDirNeg_apply] at hi
  split_ifs at hi <;> norm_num at hi

/-- The standard `2 * d`-element coordinate positive spanning set `{±e₀, ..., ±e_{d-1}}` in
`Fin d → ℝ`. -/
noncomputable def coordPositiveBasis (d : ℕ) : Finset (Fin d → ℝ) := by
  classical exact Finset.univ.image coordDirPos ∪ Finset.univ.image coordDirNeg

theorem coordPositiveBasis_def (d : ℕ) :
    coordPositiveBasis d = by
      classical exact Finset.univ.image coordDirPos ∪ Finset.univ.image coordDirNeg := by rfl

@[grind =]
theorem mem_coordPositiveBasis_iff {d : ℕ} {v : Fin d → ℝ} :
    v ∈ coordPositiveBasis d ↔
      (∃ i : Fin d, v = coordDirPos i) ∨ (∃ i : Fin d, v = coordDirNeg i) := by
  classical simp [coordPositiveBasis, eq_comm]

/-- Cardinality of `PaperLib.DirectSearch.coordPositiveBasis d` equals `2 * d`. -/
theorem card_coordPositiveBasis (d : ℕ) : (coordPositiveBasis d).card = 2 * d := by
  classical
  have hdisj : Disjoint (Finset.univ.image (coordDirPos (d := d)))
      (Finset.univ.image (coordDirNeg (d := d))) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv₂
    exact coordDirPos_ne_coordDirNeg i j hj.symm
  rw [coordPositiveBasis, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ coordDirPos_inj.mp h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ coordDirNeg_inj.mp h), Finset.card_fin]
  omega

/-- Summation splitting over `PaperLib.DirectSearch.coordPositiveBasis d`. -/
theorem sum_coordPositiveBasis {d : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin d → ℝ) → M) :
    ∑ u ∈ coordPositiveBasis d, f u =
      ∑ i : Fin d, f (coordDirPos i) + ∑ i : Fin d, f (coordDirNeg i) := by
  classical
  have hdisj : Disjoint (Finset.univ.image (coordDirPos (d := d)))
      (Finset.univ.image (coordDirNeg (d := d))) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv₂
    exact coordDirPos_ne_coordDirNeg i j hj.symm
  rw [coordPositiveBasis, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ coordDirPos_inj.mp h),
    Finset.sum_image (fun _ _ _ _ h ↦ coordDirNeg_inj.mp h)]

/-- The standard coordinate directions `coordPositiveBasis d` positively span `Fin d → ℝ`. -/
theorem isPositiveSpanningSet_coordPositiveBasis (d : ℕ) :
    IsPositiveSpanningSet (coordPositiveBasis d : Set (Fin d → ℝ)) := by
  classical
  rw [isPositiveSpanningSet_iff_exists_finset_sum]
  intro v
  let c : (Fin d → ℝ) → ℝ := fun u ↦
    (∑ i : Fin d, if u = coordDirPos i then max (v i) 0 else 0) +
      (∑ i : Fin d, if u = coordDirNeg i then max (-v i) 0 else 0)
  refine ⟨coordPositiveBasis d, Set.Subset.rfl, c, fun u _ ↦ ?_, ?_⟩
  · exact add_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity)
      (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity)
  · rw [sum_coordPositiveBasis]
    have hc_pos : ∀ i : Fin d, c (coordDirPos i) = max (v i) 0 := fun i ↦ by
      simp [c, coordDirPos_ne_coordDirNeg]
    have hc_neg : ∀ i : Fin d, c (coordDirNeg i) = max (-v i) 0 := fun i ↦ by
      simp [c, Ne.symm (coordDirPos_ne_coordDirNeg _ _)]
    have hcoord : ∀ i : Fin d,
        v i • coordDirPos i = max (v i) 0 • coordDirPos i + max (-v i) 0 • coordDirNeg i := by
      intro i
      have hsplit : max (v i) 0 - max (-v i) 0 = v i := by
        rcases le_total 0 (v i) with hv | hv <;> simp [hv]
      calc v i • coordDirPos i
          = (max (v i) 0 - max (-v i) 0) • coordDirPos i := by rw [hsplit]
        _ = max (v i) 0 • coordDirPos i + max (-v i) 0 • coordDirNeg i := by
          rw [sub_smul, coordDirNeg_eq_neg_coordDirPos, smul_neg, sub_eq_add_neg]
    calc v = ∑ i : Fin d, v i • Pi.single (M := fun _ ↦ ℝ) i 1 := pi_eq_sum_univ' v
      _ = ∑ i : Fin d, (max (v i) 0 • coordDirPos i + max (-v i) 0 • coordDirNeg i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← coordDirPos_def, hcoord i]
      _ = (∑ i : Fin d, c (coordDirPos i) • coordDirPos i) +
            (∑ i : Fin d, c (coordDirNeg i) • coordDirNeg i) := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp [hc_pos, hc_neg]

private lemma mem_signedBasisSet_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ signedBasisSet d ↔
      (∃ i : Fin d, v = EuclideanSpace.single i (1 : ℝ)) ∨
        (∃ i : Fin d, v = -EuclideanSpace.single i (1 : ℝ)) := by
  rw [← mem_signedBasisList_iff, signedBasisList_def]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun h ↦ h.imp (fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩) (fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩),
    fun h ↦ h.imp (fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩) (fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩)⟩

/-- `Finset` realization of `PaperLib.DirectSearch.signedBasisSet d` in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def signedBasisFinset (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact Finset.univ.image (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) ∪
    Finset.univ.image (fun i : Fin d ↦ -EuclideanSpace.single i (1 : ℝ))

theorem signedBasisFinset_def (d : ℕ) :
    signedBasisFinset d = by
      classical
      exact Finset.univ.image (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) ∪
        Finset.univ.image (fun i : Fin d ↦ -EuclideanSpace.single i (1 : ℝ)) := by rfl

@[grind =]
theorem mem_signedBasisFinset_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ signedBasisFinset d ↔ v ∈ signedBasisSet d := by
  classical
  rw [signedBasisFinset, mem_signedBasisSet_iff]
  simp [eq_comm]

/-- Coercion of `PaperLib.DirectSearch.signedBasisFinset d` to `Set` equals
`PaperLib.DirectSearch.signedBasisSet d`. -/
theorem coe_signedBasisFinset (d : ℕ) :
    (signedBasisFinset d : Set (EuclideanSpace ℝ (Fin d))) = signedBasisSet d := by
  ext v
  exact mem_signedBasisFinset_iff

/-- Cardinality of `PaperLib.DirectSearch.signedBasisFinset d` equals `2 * d`. -/
theorem card_signedBasisFinset (d : ℕ) : (signedBasisFinset d).card = 2 * d := by
  classical
  have hinj1 : Function.Injective (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) :=
    fun i j h ↦ coordDirPos_inj.mp (congrArg WithLp.ofLp h)
  have hinj2 : Function.Injective (fun i : Fin d ↦ -EuclideanSpace.single i (1 : ℝ)) :=
    fun i j h ↦ by
      have h' : EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single j (1 : ℝ) := neg_inj.mp h
      exact hinj1 h'
  have hdisj : Disjoint (Finset.univ.image (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)))
      (Finset.univ.image (fun i : Fin d ↦ -EuclideanSpace.single i (1 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv₂
    have hcoord : (EuclideanSpace.single i (1 : ℝ)) i =
        (-EuclideanSpace.single j (1 : ℝ)) i := congrArg (fun x ↦ x i) hj.symm
    simp only [PiLp.single_apply, ↓reduceIte, PiLp.neg_apply] at hcoord
    split_ifs at hcoord <;> norm_num at hcoord
  rw [signedBasisFinset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_fin]
  omega

/-- The set cardinality `(signedBasisSet d).ncard` equals `2 * d`. -/
theorem ncard_signedBasisSet (d : ℕ) : (signedBasisSet d).ncard = 2 * d := by
  rw [← coe_signedBasisFinset, Set.ncard_coe_finset, card_signedBasisFinset]

/-- Set-level correspondence between `PaperLib.DirectSearch.signedBasisSet d` and
`PaperLib.DirectSearch.coordPositiveBasis d` via `WithLp.toLp 2`. -/
theorem signedBasisSet_eq_image_coordPositiveBasis (d : ℕ) :
    signedBasisSet d = WithLp.toLp 2 '' (coordPositiveBasis d : Set (Fin d → ℝ)) := by
  ext v
  simp only [mem_signedBasisSet_iff, Set.mem_image, Finset.mem_coe, mem_coordPositiveBasis_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨coordDirPos i, Or.inl ⟨i, rfl⟩, rfl⟩
    · refine ⟨coordDirNeg i, Or.inr ⟨i, rfl⟩, ?_⟩
      ext j
      simp only [coordDirNeg_apply, PiLp.neg_apply, PiLp.single_apply]
      split_ifs <;> simp
  · rintro ⟨u, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · refine Or.inr ⟨i, ?_⟩
      ext j
      simp only [coordDirNeg_apply, PiLp.neg_apply, PiLp.single_apply]
      split_ifs <;> simp

/-- Every element of `PaperLib.DirectSearch.signedBasisSet d` has unit Euclidean norm. -/
theorem norm_eq_one_of_mem_signedBasisSet {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ signedBasisSet d) : ‖v‖ = 1 := by
  rcases mem_signedBasisSet_iff.mp hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp

/-- Every coordinate of an element of `PaperLib.DirectSearch.signedBasisSet d` has absolute value
at most `1`. -/
theorem abs_apply_le_one_of_mem_signedBasisSet {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ signedBasisSet d) (i : Fin d) : |v i| ≤ 1 := by
  rcases mem_signedBasisSet_iff.mp hv with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [PiLp.single_apply] <;> split_ifs <;> norm_num

/-- The standard `2 * d`-element integer coordinate positive basis `{±e₀, ..., ±e_{d-1}}` in
`Fin d → ℤ`. -/
def intCoordPositiveBasis (d : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (fun i : Fin d ↦ (Pi.single i (1 : ℤ) : Fin d → ℤ)) ∪
    Finset.univ.image (fun i : Fin d ↦ (Pi.single i (-1 : ℤ) : Fin d → ℤ))

theorem intCoordPositiveBasis_def (d : ℕ) :
    intCoordPositiveBasis d =
      Finset.univ.image (fun i : Fin d ↦ (Pi.single i (1 : ℤ) : Fin d → ℤ)) ∪
        Finset.univ.image (fun i : Fin d ↦ (Pi.single i (-1 : ℤ) : Fin d → ℤ)) := by rfl

@[grind =]
theorem mem_intCoordPositiveBasis_iff {d : ℕ} {z : Fin d → ℤ} :
    z ∈ intCoordPositiveBasis d ↔
      (∃ i : Fin d, z = Pi.single i (1 : ℤ)) ∨ (∃ i : Fin d, z = Pi.single i (-1 : ℤ)) := by
  simp [intCoordPositiveBasis_def, eq_comm]

/-- Cardinality of `PaperLib.DirectSearch.intCoordPositiveBasis d` equals `2 * d`. -/
theorem card_intCoordPositiveBasis (d : ℕ) : (intCoordPositiveBasis d).card = 2 * d := by
  have hinj1 : Function.Injective (fun i : Fin d ↦ (Pi.single i (1 : ℤ) : Fin d → ℤ)) :=
    fun i j h ↦ by_contra fun hne ↦ by have hi := congrFun h i; simp [hne] at hi
  have hinj2 : Function.Injective (fun i : Fin d ↦ (Pi.single i (-1 : ℤ) : Fin d → ℤ)) :=
    fun i j h ↦ by_contra fun hne ↦ by have hi := congrFun h i; simp [hne] at hi
  have hdisj : Disjoint (Finset.univ.image (fun i : Fin d ↦ (Pi.single i (1 : ℤ) : Fin d → ℤ)))
      (Finset.univ.image (fun i : Fin d ↦ (Pi.single i (-1 : ℤ) : Fin d → ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz₂
    have hi := congrFun hj i
    by_cases hij : i = j <;> simp [hij] at hi
  rw [intCoordPositiveBasis_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_fin]
  omega

/-- Coordinatewise real cast sends `PaperLib.DirectSearch.intCoordPositiveBasis d` onto
`PaperLib.DirectSearch.coordPositiveBasis d`. -/
theorem image_intCoordPositiveBasis_eq_coordPositiveBasis (d : ℕ) :
    (fun z : Fin d → ℤ ↦ fun i ↦ (z i : ℝ)) ''
        (intCoordPositiveBasis d : Set (Fin d → ℤ)) =
      (coordPositiveBasis d : Set (Fin d → ℝ)) := by
  ext v
  simp only [Set.mem_image, Finset.mem_coe, mem_intCoordPositiveBasis_iff,
    mem_coordPositiveBasis_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, by ext j; simp [Pi.single_apply, apply_ite]⟩
    · exact Or.inr ⟨i, by ext j; simp [Pi.single_apply, apply_ite]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Pi.single i 1, Or.inl ⟨i, rfl⟩, by ext j; simp [Pi.single_apply, apply_ite]⟩
    · exact ⟨Pi.single i (-1), Or.inr ⟨i, rfl⟩, by ext j; simp [Pi.single_apply, apply_ite]⟩

/-- The real coercion of `PaperLib.DirectSearch.intCoordPositiveBasis d` positively spans
`Fin d → ℝ`. -/
theorem isPositiveSpanningSet_intCoordPositiveBasis_real (d : ℕ) :
    IsPositiveSpanningSet
      ((fun z : Fin d → ℤ ↦ fun i ↦ (z i : ℝ)) ''
        (intCoordPositiveBasis d : Set (Fin d → ℤ))) := by
  rw [image_intCoordPositiveBasis_eq_coordPositiveBasis]
  exact isPositiveSpanningSet_coordPositiveBasis d

/-- Real `L²` coercion sends `PaperLib.DirectSearch.intCoordPositiveBasis d` onto
`PaperLib.DirectSearch.signedBasisSet d`. -/
theorem image_intCoordPositiveBasis_eq_signedBasisSet (d : ℕ) :
    (fun z : Fin d → ℤ ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ)) ''
        (intCoordPositiveBasis d : Set (Fin d → ℤ)) =
      signedBasisSet d := by
  change (WithLp.toLp 2 ∘ fun z : Fin d → ℤ ↦ fun i ↦ (z i : ℝ)) '' _ = _
  rw [Set.image_comp, image_intCoordPositiveBasis_eq_coordPositiveBasis,
    ← signedBasisSet_eq_image_coordPositiveBasis]

/-- The real `L²` coercion of `PaperLib.DirectSearch.intCoordPositiveBasis d` positively spans
`EuclideanSpace ℝ (Fin d)`. -/
theorem isPositiveSpanningSet_intCoordPositiveBasis_euclidean (d : ℕ) :
    IsPositiveSpanningSet
      ((fun z : Fin d → ℤ ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ)) ''
        (intCoordPositiveBasis d : Set (Fin d → ℤ))) := by
  rw [image_intCoordPositiveBasis_eq_signedBasisSet]
  exact isPositiveSpanningSet_signedBasisSet d

end CoordinatePositiveBasis

/-! ### Diagonal Step Scaling and Box-Bounded Poll Vectors -/

section DiagonalScaling

/-- Coordinatewise diagonal scaling `v ↦ fun i ↦ δ i * v i` on `Fin d → ℝ`. -/
def diagScale {d : ℕ} (δ v : Fin d → ℝ) : Fin d → ℝ := fun i ↦ δ i * v i

theorem diagScale_def {d : ℕ} (δ v : Fin d → ℝ) :
    diagScale δ v = fun i ↦ δ i * v i := by rfl

@[simp, grind =]
theorem diagScale_apply {d : ℕ} (δ v : Fin d → ℝ) (i : Fin d) :
    diagScale δ v i = δ i * v i := by rfl

@[simp, grind =]
theorem diagScale_zero {d : ℕ} (δ : Fin d → ℝ) : diagScale δ 0 = 0 := by ext i; simp

@[simp, grind =]
theorem diagScale_zero_left {d : ℕ} (v : Fin d → ℝ) : diagScale 0 v = 0 := by ext i; simp

@[simp, grind =]
theorem diagScale_one_left {d : ℕ} (v : Fin d → ℝ) : diagScale 1 v = v := by ext i; simp

theorem diagScale_add {d : ℕ} (δ u v : Fin d → ℝ) :
    diagScale δ (u + v) = diagScale δ u + diagScale δ v := by ext i; simp [mul_add]

theorem diagScale_smul {d : ℕ} (δ : Fin d → ℝ) (c : ℝ) (v : Fin d → ℝ) :
    diagScale δ (c • v) = c • diagScale δ v := by ext i; simp [mul_left_comm]

/-- Diagonal scaling `PaperLib.DirectSearch.diagScale δ` bundled as an `ℝ`-linear map on
`Fin d → ℝ`. -/
def diagScaleLinearMap {d : ℕ} (δ : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := diagScale δ
  map_add' := diagScale_add δ
  map_smul' := diagScale_smul δ

@[simp, grind =]
theorem diagScaleLinearMap_apply {d : ℕ} (δ v : Fin d → ℝ) :
    diagScaleLinearMap δ v = diagScale δ v := by rfl

/-- When all `δ i ≠ 0`, `PaperLib.DirectSearch.diagScale δ` forms an `ℝ`-linear equivalence on
`Fin d → ℝ`. -/
noncomputable def diagScaleLinearEquiv {d : ℕ} (δ : Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  __ := diagScaleLinearMap δ
  invFun := diagScale fun i ↦ (δ i)⁻¹
  left_inv v := by ext i; simp [inv_mul_cancel_left₀ (hδ i)]
  right_inv v := by ext i; simp [mul_inv_cancel_left₀ (hδ i)]

@[simp, grind =]
theorem diagScaleLinearEquiv_apply {d : ℕ} (δ : Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0) (v : Fin d → ℝ) :
    diagScaleLinearEquiv δ hδ v = diagScale δ v := by rfl

@[simp, grind =]
theorem diagScaleLinearEquiv_symm_apply {d : ℕ} (δ : Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0)
    (v : Fin d → ℝ) :
    (diagScaleLinearEquiv δ hδ).symm v = diagScale (fun i ↦ (δ i)⁻¹) v := by rfl

/-- Nonzero diagonal scaling preserves `PaperLib.DirectSearch.IsPositiveSpanningSet` on
`Fin d → ℝ`. -/
theorem isPositiveSpanningSet_diagScale_iff {d : ℕ} (δ : Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0)
    (D : Set (Fin d → ℝ)) : IsPositiveSpanningSet (diagScale δ '' D) ↔ IsPositiveSpanningSet D :=
  isPositiveSpanningSet_image_linearEquiv (diagScaleLinearEquiv δ hδ) D

/-- Coordinatewise diagonal scaling on `EuclideanSpace ℝ (Fin d)` via `WithLp.toLp 2`. -/
def diagScaleEuclidean {d : ℕ} (δ : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ δ i * v i

theorem diagScaleEuclidean_def {d : ℕ} (δ : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    diagScaleEuclidean δ v = WithLp.toLp 2 fun i ↦ δ i * v i := by rfl

@[simp, grind =]
theorem diagScaleEuclidean_apply {d : ℕ} (δ : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : diagScaleEuclidean δ v i = δ i * v i := by rfl

@[simp, grind =]
theorem diagScaleEuclidean_zero {d : ℕ} (δ : Fin d → ℝ) :
    diagScaleEuclidean δ 0 = 0 := by ext i; simp

@[simp, grind =]
theorem diagScaleEuclidean_zero_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    diagScaleEuclidean 0 v = 0 := by ext i; simp

@[simp, grind =]
theorem diagScaleEuclidean_one_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    diagScaleEuclidean 1 v = v := by ext i; simp

theorem diagScaleEuclidean_add {d : ℕ} (δ : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagScaleEuclidean δ (u + v) = diagScaleEuclidean δ u + diagScaleEuclidean δ v := by
  ext i; simp [mul_add]

theorem diagScaleEuclidean_smul {d : ℕ} (δ : Fin d → ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    diagScaleEuclidean δ (c • v) = c • diagScaleEuclidean δ v := by ext i; simp [mul_left_comm]

theorem diagScaleEuclidean_toLp {d : ℕ} (δ v : Fin d → ℝ) :
    diagScaleEuclidean δ (WithLp.toLp 2 v) = WithLp.toLp 2 (diagScale δ v) := by rfl

theorem diagScaleEuclidean_single {d : ℕ} (δ : Fin d → ℝ) (i : Fin d) (a : ℝ) :
    diagScaleEuclidean δ (EuclideanSpace.single i a) = EuclideanSpace.single i (δ i * a) := by
  ext j
  simp only [diagScaleEuclidean_apply, PiLp.single_apply]
  split_ifs with h <;> simp [h]

/-- Diagonal scaling `PaperLib.DirectSearch.diagScaleEuclidean δ` bundled as an `ℝ`-linear map on
`EuclideanSpace ℝ (Fin d)`. -/
def diagScaleEuclideanLinearMap {d : ℕ} (δ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := diagScaleEuclidean δ
  map_add' := diagScaleEuclidean_add δ
  map_smul' := diagScaleEuclidean_smul δ

@[simp, grind =]
theorem diagScaleEuclideanLinearMap_apply {d : ℕ} (δ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    diagScaleEuclideanLinearMap δ v = diagScaleEuclidean δ v := by rfl

/-- When all `δ i ≠ 0`, `PaperLib.DirectSearch.diagScaleEuclidean δ` forms an `ℝ`-linear
equivalence on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def diagScaleEuclideanLinearEquiv {d : ℕ} (δ : Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  __ := diagScaleEuclideanLinearMap δ
  invFun := diagScaleEuclidean fun i ↦ (δ i)⁻¹
  left_inv v := by ext i; simp [inv_mul_cancel_left₀ (hδ i)]
  right_inv v := by ext i; simp [mul_inv_cancel_left₀ (hδ i)]

@[simp, grind =]
theorem diagScaleEuclideanLinearEquiv_apply {d : ℕ} (δ : Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    diagScaleEuclideanLinearEquiv δ hδ v = diagScaleEuclidean δ v := by rfl

@[simp, grind =]
theorem diagScaleEuclideanLinearEquiv_symm_apply {d : ℕ} (δ : Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    (diagScaleEuclideanLinearEquiv δ hδ).symm v =
      diagScaleEuclidean (fun i ↦ (δ i)⁻¹) v := by rfl

/-- Nonzero diagonal scaling preserves `PaperLib.DirectSearch.IsPositiveSpanningSet` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isPositiveSpanningSet_diagScaleEuclidean_iff {d : ℕ} (δ : Fin d → ℝ) (hδ : ∀ i, δ i ≠ 0)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    IsPositiveSpanningSet (diagScaleEuclidean δ '' D) ↔ IsPositiveSpanningSet D :=
  isPositiveSpanningSet_image_linearEquiv (diagScaleEuclideanLinearEquiv δ hδ) D

/-- Box-norm bound for diagonally scaled vectors: if `|δ i * v i| ≤ Δ i` and `0 ≤ Δ i` for
every coordinate `i`, then `‖diagScaleEuclidean δ v‖ ≤ ‖WithLp.toLp 2 Δ‖`. -/
theorem norm_diagScaleEuclidean_le {d : ℕ} {δ Δ : Fin d → ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hbound : ∀ i, |δ i * v i| ≤ Δ i) (hΔ : ∀ i, 0 ≤ Δ i) :
    ‖diagScaleEuclidean δ v‖ ≤ ‖WithLp.toLp 2 Δ‖ := by
  refine norm_le_norm_of_abs_le_abs fun i ↦ ?_
  change |(diagScaleEuclidean δ v) i| ≤ |(WithLp.toLp 2 Δ) i|
  simpa only [diagScaleEuclidean_apply, WithLp.ofLp_toLp, abs_of_nonneg (hΔ i)] using hbound i

/-- Box-norm bound when `|v i| ≤ 1` and `|δ i| ≤ Δ i` with `0 ≤ Δ i` coordinatewise. -/
theorem norm_diagScaleEuclidean_le_of_abs_le_one {d : ℕ} {δ Δ : Fin d → ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i, |v i| ≤ 1) (hδ : ∀ i, |δ i| ≤ Δ i)
    (hΔ : ∀ i, 0 ≤ Δ i) : ‖diagScaleEuclidean δ v‖ ≤ ‖WithLp.toLp 2 Δ‖ := by
  refine norm_diagScaleEuclidean_le (fun i ↦ ?_) hΔ
  calc |δ i * v i| = |δ i| * |v i| := abs_mul _ _
    _ ≤ |δ i| * 1 := mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ ≤ Δ i := by simpa using hδ i

/-- Box-norm bound specialized to any standard coordinate poll direction
`v ∈ signedBasisSet d`. -/
theorem norm_diagScaleEuclidean_le_of_mem_signedBasisSet {d : ℕ} {δ Δ : Fin d → ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ signedBasisSet d)
    (hδ : ∀ i, |δ i| ≤ Δ i) (hΔ : ∀ i, 0 ≤ Δ i) :
    ‖diagScaleEuclidean δ v‖ ≤ ‖WithLp.toLp 2 Δ‖ :=
  norm_diagScaleEuclidean_le_of_abs_le_one (abs_apply_le_one_of_mem_signedBasisSet hv) hδ hΔ

end DiagonalScaling

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `signedBasisSet 2` positively spans `EuclideanSpace ℝ (Fin 2)`. -/
private theorem isPositiveSpanningSet_signedBasisSet_fin2 :
    IsPositiveSpanningSet (signedBasisSet 2) :=
  isPositiveSpanningSet_signedBasisSet 2

/-- Negative witness: `{EuclideanSpace.single 0 (1 : ℝ)}` does not positively span
`EuclideanSpace ℝ (Fin 1)`. -/
private theorem not_isPositiveSpanningSet_singleton_fin1 :
    ¬ IsPositiveSpanningSet
      ({EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro h
  let g : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hg : g = 0 := h.eq_zero_of_forall_inner_nonneg fun d hd ↦ by
    obtain rfl : d = EuclideanSpace.single 0 1 := Set.mem_singleton_iff.mp hd
    simp [g]
  have hg0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hg
  simp [g] at hg0

/-- Nontrivial `(d + 1)`-direction positive basis witness on `EuclideanSpace ℝ (Fin 2)`:
`{e₀, e₁, -(e₀ + e₁)}` positively spans `ℝ²`. -/
private theorem isPositiveSpanningSet_minimal_fin2 :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let e2 : EuclideanSpace ℝ (Fin 2) := -(e0 + e1)
    IsPositiveSpanningSet ({e0, e1, e2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  intro e0 e1 e2
  rw [isPositiveSpanningSet_iff_exists_finset_sum]
  intro v
  let m : ℝ := max (-v 0) (max (-v 1) 0)
  have hm : 0 ≤ m := le_max_of_le_right (le_max_right _ _)
  have hm0 : 0 ≤ v 0 + m := by have : -v 0 ≤ m := le_max_left _ _; linarith
  have hm1 : 0 ≤ v 1 + m := by have : -v 1 ≤ m := le_max_of_le_right (le_max_left _ _); linarith
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun d ↦
    (if d = e0 then v 0 + m else 0) + (if d = e1 then v 1 + m else 0) + (if d = e2 then m else 0)
  have he01 : e0 ≠ e1 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [e0, e1] at h0
  have he02 : e0 ≠ e2 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [e0, e1, e2] at h0
    linarith
  have he12 : e1 ≠ e2 := fun h ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp [e0, e1, e2] at h1
    linarith
  refine ⟨({e0, e1, e2} : Finset _), by simp, c, fun d _ ↦ ?_, ?_⟩
  · exact add_nonneg (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
      (by split_ifs <;> linarith)
  · have hc0 : c e0 = v 0 + m := by simp [c, he01, he02]
    have hc1 : c e1 = v 1 + m := by simp [c, he01.symm, he12]
    have hc2 : c e2 = m := by simp [c, he02.symm, he12.symm]
    rw [Finset.sum_insert (by simp [he01, he02]), Finset.sum_insert (by simp [he12]),
      Finset.sum_singleton, hc0, hc1, hc2]
    ext i
    fin_cases i <;> simp [e0, e1, e2]

/-- Separation between linear spanning and positive spanning in `EuclideanSpace ℝ (Fin 2)`:
`{e₀, e₁, -e₀}` spans `ℝ²` linearly yet does not positively span `ℝ²`. -/
private theorem span_threeDir_fin2_eq_top_and_not_isPositiveSpanningSet :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    Submodule.span ℝ ({e0, e1, -e0} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ ∧
      ¬ IsPositiveSpanningSet ({e0, e1, -e0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro e0 e1
  refine ⟨?_, ?_⟩
  · rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • e0 + v 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro h
    have he10 : e1 = 0 := h.eq_zero_of_forall_inner_nonneg fun d hd ↦ by
      rcases hd with rfl | rfl | rfl
      · simp [e0, e1, EuclideanSpace.inner_single_left]
      · simp [e1]
      · simp [e0, e1, inner_neg_right, EuclideanSpace.inner_single_left]
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) he10
    simp [e1] at h1

/-- Concrete diagonal scaling and box-norm witness on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem diagScaleEuclidean_boxBound_fin2_witness :
    let δ : Fin 2 → ℝ := ![2, -3]
    let Δ : Fin 2 → ℝ := ![2, 3]
    let v : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 1 1
    v ∈ signedBasisSet 2 ∧
      ‖diagScaleEuclidean δ v‖ = 3 ∧
      ‖diagScaleEuclidean δ v‖ ≤ ‖WithLp.toLp 2 Δ‖ := by
  intro δ Δ v
  refine ⟨mem_signedBasisSet_iff.mpr (Or.inr ⟨1, rfl⟩), ?_, ?_⟩
  · have hnorm : ‖diagScaleEuclidean δ v‖ ^ 2 = (3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [δ, v]
    nlinarith [norm_nonneg (diagScaleEuclidean δ v)]
  · refine norm_diagScaleEuclidean_le_of_mem_signedBasisSet
      (mem_signedBasisSet_iff.mpr (Or.inr ⟨1, rfl⟩)) ?_ ?_
    · intro i; fin_cases i <;> simp [δ, Δ]
    · intro i; fin_cases i <;> simp [Δ]

/-- Sharpness witness for `PaperLib.DirectSearch.isPositiveSpanningSet_diagScaleEuclidean_iff`:
zero step size `δ 1 = 0` destroys positive spanning of `signedBasisSet 2`. -/
private theorem not_isPositiveSpanningSet_diagScaleEuclidean_degen_fin2 :
    let δ : Fin 2 → ℝ := ![1, 0]
    ¬ IsPositiveSpanningSet (diagScaleEuclidean δ '' signedBasisSet 2) := by
  intro δ h
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1 : e1 = 0 := h.eq_zero_of_forall_inner_nonneg fun w hw ↦ by
    obtain ⟨u, _, rfl⟩ := hw
    have hw1 : (diagScaleEuclidean δ u) 1 = 0 := by simp [δ]
    simp only [e1, EuclideanSpace.inner_single_left, map_one, one_mul, hw1, le_refl]
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) he1
  simp [e1] at h1

end Witnesses

end PaperLib.DirectSearch
