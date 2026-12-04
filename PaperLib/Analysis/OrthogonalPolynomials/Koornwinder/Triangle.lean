module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Proriol–Koornwinder Polynomials, Standard Right Triangle, and Duffy Calculus

Develops the standard planar right triangle `MvPolynomial.rightTriangle`, its open interior
`MvPolynomial.openRightTriangle`, affine reference equivalences from arbitrary non-degenerate
planar triangles (`MvPolynomial.triangleRefAffineEquiv`), the Duffy collapsed-coordinate map
`MvPolynomial.duffyMap` and Fubini–Duffy integration formulas on the right triangle, shifted
`[0, 1]` Jacobi squared norms and orthogonality (`Polynomial.shiftedJacobiNormH`), and the
bivariate Proriol–Koornwinder polynomials `MvPolynomial.koornwinderBasisPoly` with their Duffy
collapsed evaluation identities, exact total degree, and total-degree polynomial span.

## Main declarations

* `MvPolynomial.rightTriangle`, `MvPolynomial.rightTriangle_def`,
  `MvPolynomial.mem_rightTriangle_iff`, `MvPolynomial.openRightTriangle`,
  `MvPolynomial.openRightTriangle_def`, `MvPolynomial.mem_openRightTriangle_iff`,
  `MvPolynomial.openRightTriangle_subset_rightTriangle`, `MvPolynomial.isClosed_rightTriangle`,
  `MvPolynomial.isCompact_rightTriangle`, `MvPolynomial.convex_rightTriangle`,
  `MvPolynomial.measurableSet_rightTriangle`, `MvPolynomial.isOpen_openRightTriangle`,
  `MvPolynomial.measurableSet_openRightTriangle`, `MvPolynomial.interior_rightTriangle`,
  `MvPolynomial.closure_openRightTriangle`, `MvPolynomial.frontier_rightTriangle`,
  `MvPolynomial.openRightTriangle_ae_eq_rightTriangle`, `MvPolynomial.zero_mem_rightTriangle`,
  `MvPolynomial.one_zero_mem_rightTriangle`, `MvPolynomial.zero_one_mem_rightTriangle`,
  `MvPolynomial.rightTriangle_eq_convexHull`.
* `MvPolynomial.triangleOrientDet`, `MvPolynomial.triangleOrientDet_def`,
  `MvPolynomial.triangleToRightTriangle`, `MvPolynomial.rightTriangleToTriangle`,
  `MvPolynomial.triangleRefAffineEquiv`, `MvPolynomial.triangleRefAffineEquiv_apply`,
  `MvPolynomial.triangleRefAffineEquiv_symm_apply`, `MvPolynomial.triangleRefAffineEquiv_v0`,
  `MvPolynomial.triangleRefAffineEquiv_v1`, `MvPolynomial.triangleRefAffineEquiv_v2`,
  `MvPolynomial.image_convexHull_triangleRefAffineEquiv`.
* `MvPolynomial.duffyMap`, `MvPolynomial.duffyMap_def`, `MvPolynomial.duffyMap_fst`,
  `MvPolynomial.duffyMap_snd`, `MvPolynomial.duffyMap_mapsTo_Icc`,
  `MvPolynomial.duffyMap_bijOn_Ioo`, `MvPolynomial.integral_rightTriangle_eq_iterated`,
  `MvPolynomial.integrableOn_rightTriangle_iff_duffy`,
  `MvPolynomial.integrableOn_rightTriangle_iff_duffy_Icc`,
  `MvPolynomial.integral_rightTriangle_eq_duffy`, `MvPolynomial.volume_real_rightTriangle`.
* `Polynomial.shiftedJacobiNormH`, `Polynomial.shiftedJacobiNormH_def`,
  `Polynomial.intervalIntegrable_shiftedJacobiWeight_mul_eval`,
  `Polynomial.integral_shiftedJacobiWeight_mul_eval_mul_eval`,
  `Polynomial.integral_shiftedJacobiWeight_mul_poly_eq_zero`,
  `Polynomial.shiftedJacobiNormH_eq_jacobiNormSq`, `Polynomial.shiftedJacobiNormH_pos`,
  `Polynomial.shiftedJacobiNormH_eq_gamma`.
* `MvPolynomial.koornwinderYFactor`, `MvPolynomial.koornwinderYFactor_def`,
  `MvPolynomial.koornwinderYFactor_zero`, `MvPolynomial.koornwinderBasisPoly`,
  `MvPolynomial.koornwinderBasisPoly_def`, `MvPolynomial.koornwinderBasisPoly_zero_zero`,
  `MvPolynomial.aeval_koornwinderYFactor_duffy`,
  `MvPolynomial.aeval_koornwinderBasisPoly_duffy`,
  `MvPolynomial.aeval_koornwinderBasisPoly_of_ne_one`,
  `MvPolynomial.totalDegree_koornwinderBasisPoly_le`,
  `MvPolynomial.totalDegree_koornwinderBasisPoly`,
  `MvPolynomial.mem_span_koornwinderBasisPoly_of_totalDegree_le`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped Affine Matrix Nat Polynomial

namespace MvPolynomial

/-! ### Standard right triangle and topology -/

section RightTriangle

/-- The closed standard planar right triangle `{(x, y) ∈ ℝ × ℝ | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1}`. -/
def rightTriangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- Definitional unfolding of `MvPolynomial.rightTriangle`. -/
theorem rightTriangle_def :
    rightTriangle = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := rfl

/-- Membership characterization for `MvPolynomial.rightTriangle`. -/
@[simp, grind =]
theorem mem_rightTriangle_iff {p : ℝ × ℝ} :
    p ∈ rightTriangle ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := Iff.rfl

/-- The open standard planar right triangle `{(x, y) ∈ ℝ × ℝ | 0 < x ∧ 0 < y ∧ x + y < 1}`. -/
def openRightTriangle : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- Definitional unfolding of `MvPolynomial.openRightTriangle`. -/
theorem openRightTriangle_def :
    openRightTriangle = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := rfl

/-- Membership characterization for `MvPolynomial.openRightTriangle`. -/
@[simp, grind =]
theorem mem_openRightTriangle_iff {p : ℝ × ℝ} :
    p ∈ openRightTriangle ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 := Iff.rfl

/-- `openRightTriangle` is contained in `rightTriangle`. -/
theorem openRightTriangle_subset_rightTriangle : openRightTriangle ⊆ rightTriangle :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

/-- `rightTriangle` is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_rightTriangle : IsClosed rightTriangle :=
  (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

/-- `rightTriangle` is a compact subset of `ℝ × ℝ`. -/
theorem isCompact_rightTriangle : IsCompact rightTriangle :=
  IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    isClosed_rightTriangle fun _ hp ↦ ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩,
      ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩

/-- `rightTriangle` is convex over `ℝ`. -/
theorem convex_rightTriangle : Convex ℝ rightTriangle := by
  intro p hp q hq a b ha hb hab
  rw [mem_rightTriangle_iff] at hp hq ⊢
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  calc (a • p + b • q).1 + (a • p + b • q).2
      = a * (p.1 + p.2) + b * (q.1 + q.2) := by simp [Prod.smul_fst, Prod.smul_snd]; ring
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha)
          (mul_le_mul_of_nonneg_left hq.2.2 hb)
    _ = 1 := by linarith

/-- `rightTriangle` is measurable in `ℝ × ℝ`. -/
theorem measurableSet_rightTriangle : MeasurableSet rightTriangle :=
  isClosed_rightTriangle.measurableSet

/-- `openRightTriangle` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_openRightTriangle : IsOpen openRightTriangle :=
  (isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)

/-- `openRightTriangle` is measurable in `ℝ × ℝ`. -/
theorem measurableSet_openRightTriangle : MeasurableSet openRightTriangle :=
  isOpen_openRightTriangle.measurableSet

/-- The closure of `openRightTriangle` is `rightTriangle`. -/
theorem closure_openRightTriangle : closure openRightTriangle = rightTriangle := by
  refine subset_antisymm (isClosed_rightTriangle.closure_subset_iff.mpr
    openRightTriangle_subset_rightTriangle) fun p hp ↦ ?_
  rw [mem_rightTriangle_iff] at hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 2) (ε / 4)
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_eps : t ≤ ε / 4 := min_le_right _ _
  refine ⟨((1 - t) * p.1 + t / 3, (1 - t) * p.2 + t / 3), ?_, ?_⟩
  · rw [mem_openRightTriangle_iff]; dsimp only
    have h1t : 0 ≤ 1 - t := by linarith
    exact ⟨by nlinarith [hp.1], by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩
  · rw [Prod.dist_eq, max_lt_iff]
    have hp1 : p.1 ≤ 1 := by linarith [hp.2.1, hp.2.2]
    have hp2 : p.2 ≤ 1 := by linarith [hp.1, hp.2.2]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, show p.1 - ((1 - t) * p.1 + t / 3) = t * (p.1 - 1 / 3) by ring,
        abs_mul, abs_of_pos ht0]
      have habs : |p.1 - 1 / 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    · rw [Real.dist_eq, show p.2 - ((1 - t) * p.2 + t / 3) = t * (p.2 - 1 / 3) by ring,
        abs_mul, abs_of_pos ht0]
      have habs : |p.2 - 1 / 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith

/-- The topological interior of `rightTriangle` is `openRightTriangle`. -/
theorem interior_rightTriangle : interior rightTriangle = openRightTriangle := by
  refine subset_antisymm ?_
    (interior_maximal openRightTriangle_subset_rightTriangle isOpen_openRightTriangle)
  intro p hp
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  rcases hp with ⟨ε, hε, hsub⟩
  have hmem (q : ℝ × ℝ) (hq1 : |q.1 - p.1| < ε) (hq2 : |q.2 - p.2| < ε) : q ∈ rightTriangle :=
    hsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact
      ⟨by simpa [Real.dist_eq] using hq1, by simpa [Real.dist_eq] using hq2⟩)
  have hx0 := (mem_rightTriangle_iff.mp (hmem (p.1 - ε / 2, p.2)
    (by rw [show p.1 - ε / 2 - p.1 = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by positivity)]; linarith) (by simp [hε]))).1
  have hy0 := (mem_rightTriangle_iff.mp (hmem (p.1, p.2 - ε / 2) (by simp [hε])
    (by rw [show p.2 - ε / 2 - p.2 = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by positivity)]; linarith))).2.1
  have hxy := (mem_rightTriangle_iff.mp (hmem (p.1 + ε / 3, p.2 + ε / 3)
    (by rw [show p.1 + ε / 3 - p.1 = ε / 3 by ring, abs_of_pos (by positivity)]; linarith)
    (by rw [show p.2 + ε / 3 - p.2 = ε / 3 by ring, abs_of_pos (by positivity)]; linarith))).2.2
  exact ⟨by dsimp at hx0; linarith, by dsimp at hy0; linarith, by dsimp at hxy; linarith⟩

/-- The topological frontier of `rightTriangle` consists of the three boundary edges. -/
theorem frontier_rightTriangle :
    frontier rightTriangle = {p ∈ rightTriangle | p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1} := by
  rw [frontier, isClosed_rightTriangle.closure_eq, interior_rightTriangle]
  ext p
  simp only [Set.mem_sdiff, mem_rightTriangle_iff, mem_openRightTriangle_iff, mem_ofPred_eq]
  refine ⟨fun ⟨⟨hx, hy, hxy⟩, hnot⟩ ↦ ⟨⟨hx, hy, hxy⟩, ?_⟩,
    fun ⟨hp, hbd⟩ ↦ ⟨hp, fun ⟨hx, hy, hxy⟩ ↦ by rcases hbd with h0 | h0 | h1 <;> linarith⟩⟩
  by_contra hnone; push Not at hnone
  exact hnot ⟨lt_of_le_of_ne hx hnone.1.symm, lt_of_le_of_ne hy hnone.2.1.symm,
    lt_of_le_of_ne hxy hnone.2.2⟩

/-- The vertex `(0, 0)` belongs to `rightTriangle`. -/
theorem zero_mem_rightTriangle : ((0 : ℝ), (0 : ℝ)) ∈ rightTriangle := by simp

/-- The vertex `(1, 0)` belongs to `rightTriangle`. -/
theorem one_zero_mem_rightTriangle : ((1 : ℝ), (0 : ℝ)) ∈ rightTriangle := by simp

/-- The vertex `(0, 1)` belongs to `rightTriangle`. -/
theorem zero_one_mem_rightTriangle : ((0 : ℝ), (1 : ℝ)) ∈ rightTriangle := by simp

/-- `rightTriangle` equals the convex hull of its three vertices `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
theorem rightTriangle_eq_convexHull :
    rightTriangle = convexHull ℝ {(0, 0), (1, 0), (0, 1)} := by
  refine subset_antisymm ?_ (convex_rightTriangle.convexHull_subset_iff.mpr ?_)
  · intro p hp
    rw [mem_rightTriangle_iff] at hp
    let S : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
    let w : ℝ × ℝ → ℝ :=
      fun q ↦ if q = (1, 0) then p.1 else if q = (0, 1) then p.2 else 1 - p.1 - p.2
    have hmem1 : ((0 : ℝ), (0 : ℝ)) ∉ ({(1, 0), (0, 1)} : Finset (ℝ × ℝ)) := by simp
    have hmem2 : ((1 : ℝ), (0 : ℝ)) ∉ ({(0, 1)} : Finset (ℝ × ℝ)) := by simp
    have hw0 : w (0, 0) = 1 - p.1 - p.2 := by simp [w]
    have hw1 : w (1, 0) = p.1 := by simp [w]
    have hw2 : w (0, 1) = p.2 := by simp [w]
    have hsum : ∑ q ∈ S, w q = 1 := by
      dsimp only [S]; rw [sum_insert hmem1, sum_insert hmem2, sum_singleton, hw0, hw1, hw2]; ring
    have hS_coe : (S : Set (ℝ × ℝ)) = {(0, 0), (1, 0), (0, 1)} := by simp [S]
    rw [← hS_coe, Finset.convexHull_eq]
    refine ⟨w, fun q _ ↦ by dsimp only [w]; split_ifs <;> linarith [hp.1, hp.2.1, hp.2.2],
      hsum, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
    dsimp only [S, id_eq]
    rw [sum_insert hmem1, sum_insert hmem2, sum_singleton, hw0, hw1, hw2]
    ext <;> simp
  · rintro p (rfl | rfl | rfl) <;> simp

private lemma volume_graph_eq_zero (f : ℝ → ℝ) (hf : Measurable f) :
    volume {p : ℝ × ℝ | p.2 = f p.1} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 = f p.1} :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas) |>.mpr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.zero_apply]
  have hsing : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = f p.1} = {f x} := by ext y; simp
  rw [hsing, Real.volume_singleton]

/-- `openRightTriangle` is equal almost everywhere under planar Lebesgue measure to
`rightTriangle`. -/
theorem openRightTriangle_ae_eq_rightTriangle :
    (openRightTriangle : Set (ℝ × ℝ)) =ᵐ[volume] rightTriangle := by
  refine MeasureTheory.ae_eq_of_subset_of_measure_ge openRightTriangle_subset_rightTriangle ?_
    measurableSet_openRightTriangle.nullMeasurableSet isCompact_rightTriangle.measure_lt_top.ne
  have hdiff : rightTriangle \ openRightTriangle = frontier rightTriangle := by
    rw [frontier, isClosed_rightTriangle.closure_eq, interior_rightTriangle]
  have hnull : volume (rightTriangle \ openRightTriangle) = 0 := by
    rw [hdiff, frontier_rightTriangle]
    let E1 : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Set.univ
    let E2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = 0}
    let E3 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = 1 - p.1}
    have hsub : {p ∈ rightTriangle | p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1} ⊆ E1 ∪ E2 ∪ E3 := by
      rintro ⟨x, y⟩ ⟨_, h0 | h0 | h1⟩
      · exact Or.inl (Or.inl ⟨h0, trivial⟩)
      · exact Or.inl (Or.inr h0)
      · exact Or.inr (by dsimp [E3] at h1 ⊢; linarith)
    have hE1 : volume E1 = 0 := by
      dsimp only [E1]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton,
        zero_mul]
    exact measure_mono_null hsub (measure_union_null
      (measure_union_null hE1 (volume_graph_eq_zero (fun _ ↦ 0) measurable_const))
      (volume_graph_eq_zero (fun x ↦ 1 - x) (measurable_const.sub measurable_id)))
  have hunion : rightTriangle = openRightTriangle ∪ (rightTriangle \ openRightTriangle) :=
    (Set.union_sdiff_cancel openRightTriangle_subset_rightTriangle).symm
  calc volume rightTriangle
      ≤ volume openRightTriangle + volume (rightTriangle \ openRightTriangle) := by
        simpa [← hunion] using
          measure_union_le openRightTriangle (rightTriangle \ openRightTriangle)
    _ = volume openRightTriangle := by rw [hnull, add_zero]

end RightTriangle

/-! ### Affine reference map for general planar triangles -/

section AffineTriangle

/-- Signed orientation determinant `(x₁ - x₀)(y₂ - y₀) - (x₂ - x₀)(y₁ - y₀)` of three planar
vertices `v₀, v₁, v₂ ∈ ℝ × ℝ` (twice the signed area of `△(v₀, v₁, v₂)`). -/
def triangleOrientDet (v₀ v₁ v₂ : ℝ × ℝ) : ℝ :=
  v₀.1 * (v₂.2 - v₁.2) - v₁.1 * (v₂.2 - v₀.2) + v₂.1 * (v₁.2 - v₀.2)

/-- Definitional unfolding of `MvPolynomial.triangleOrientDet`. -/
theorem triangleOrientDet_def (v₀ v₁ v₂ : ℝ × ℝ) :
    triangleOrientDet v₀ v₁ v₂ =
      v₀.1 * (v₂.2 - v₁.2) - v₁.1 * (v₂.2 - v₀.2) + v₂.1 * (v₁.2 - v₀.2) := rfl

/-- Affine map `(ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)` sending `v₀ ↦ (0, 0)`, `v₁ ↦ (1, 0)`, and `v₂ ↦ (0, 1)`
whenever `triangleOrientDet v₀ v₁ v₂ ≠ 0`. -/
def triangleToRightTriangle (v₀ v₁ v₂ : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun p :=
    ((v₀.1 * v₂.2 - v₂.1 * v₀.2 - (v₂.2 - v₀.2) * p.1 + (v₂.1 - v₀.1) * p.2) /
        triangleOrientDet v₀ v₁ v₂,
      (-(v₀.1 * v₁.2 - v₁.1 * v₀.2) + (v₁.2 - v₀.2) * p.1 - (v₁.1 - v₀.1) * p.2) /
        triangleOrientDet v₀ v₁ v₂)
  linear :=
    { toFun := fun u ↦
        ((-(v₂.2 - v₀.2) * u.1 + (v₂.1 - v₀.1) * u.2) / triangleOrientDet v₀ v₁ v₂,
          ((v₁.2 - v₀.2) * u.1 - (v₁.1 - v₀.1) * u.2) / triangleOrientDet v₀ v₁ v₂)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  map_vadd' _ _ := by ext <;> simp [vadd_eq_add] <;> ring

/-- Coordinate formula for `MvPolynomial.triangleToRightTriangle`. -/
@[simp]
theorem triangleToRightTriangle_apply (v₀ v₁ v₂ p : ℝ × ℝ) :
    triangleToRightTriangle v₀ v₁ v₂ p =
      ((v₀.1 * v₂.2 - v₂.1 * v₀.2 - (v₂.2 - v₀.2) * p.1 + (v₂.1 - v₀.1) * p.2) /
          triangleOrientDet v₀ v₁ v₂,
        (-(v₀.1 * v₁.2 - v₁.1 * v₀.2) + (v₁.2 - v₀.2) * p.1 - (v₁.1 - v₀.1) * p.2) /
          triangleOrientDet v₀ v₁ v₂) := rfl

/-- Affine map `(ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)` parametrizing `△(v₀, v₁, v₂)` from `rightTriangle` via
`(x, y) ↦ v₀ + x • (v₁ - v₀) + y • (v₂ - v₀)`. -/
def rightTriangleToTriangle (v₀ v₁ v₂ : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun q := v₀ + q.1 • (v₁ - v₀) + q.2 • (v₂ - v₀)
  linear :=
    { toFun := fun u ↦ u.1 • (v₁ - v₀) + u.2 • (v₂ - v₀)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  map_vadd' _ _ := by ext <;> simp [vadd_eq_add] <;> ring

/-- Coordinate formula for `MvPolynomial.rightTriangleToTriangle`. -/
@[simp]
theorem rightTriangleToTriangle_apply (v₀ v₁ v₂ q : ℝ × ℝ) :
    rightTriangleToTriangle v₀ v₁ v₂ q = v₀ + q.1 • (v₁ - v₀) + q.2 • (v₂ - v₀) := rfl

/-- Affine equivalence `(ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)` mapping a non-degenerate planar triangle
`△(v₀, v₁, v₂)` onto `rightTriangle`. -/
def triangleRefAffineEquiv {v₀ v₁ v₂ : ℝ × ℝ} (hΔ : triangleOrientDet v₀ v₁ v₂ ≠ 0) :
    (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) where
  toFun := triangleToRightTriangle v₀ v₁ v₂
  invFun := rightTriangleToTriangle v₀ v₁ v₂
  left_inv p := by
    ext <;>
    · simp only [triangleToRightTriangle_apply, rightTriangleToTriangle_apply, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      field_simp [hΔ]; rw [triangleOrientDet_def]; ring
  right_inv q := by
    ext <;>
    · simp only [triangleToRightTriangle_apply, rightTriangleToTriangle_apply, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      field_simp [hΔ]; rw [triangleOrientDet_def]; ring
  linear :=
    { toFun := (triangleToRightTriangle v₀ v₁ v₂).linear
      invFun := (rightTriangleToTriangle v₀ v₁ v₂).linear
      left_inv := fun u ↦ by
        ext <;>
        · dsimp [triangleToRightTriangle, rightTriangleToTriangle]
          field_simp [hΔ]; rw [triangleOrientDet_def]; ring
      right_inv := fun u ↦ by
        ext <;>
        · dsimp [triangleToRightTriangle, rightTriangleToTriangle]
          field_simp [hΔ]; rw [triangleOrientDet_def]; ring
      map_add' := (triangleToRightTriangle v₀ v₁ v₂).linear.map_add'
      map_smul' := (triangleToRightTriangle v₀ v₁ v₂).linear.map_smul' }
  map_vadd' := (triangleToRightTriangle v₀ v₁ v₂).map_vadd'

/-- Coordinate formula for `MvPolynomial.triangleRefAffineEquiv`. -/
@[simp]
theorem triangleRefAffineEquiv_apply {v₀ v₁ v₂ : ℝ × ℝ}
    (hΔ : triangleOrientDet v₀ v₁ v₂ ≠ 0) (p : ℝ × ℝ) :
    triangleRefAffineEquiv hΔ p =
      ((v₀.1 * v₂.2 - v₂.1 * v₀.2 - (v₂.2 - v₀.2) * p.1 + (v₂.1 - v₀.1) * p.2) /
          triangleOrientDet v₀ v₁ v₂,
        (-(v₀.1 * v₁.2 - v₁.1 * v₀.2) + (v₁.2 - v₀.2) * p.1 - (v₁.1 - v₀.1) * p.2) /
          triangleOrientDet v₀ v₁ v₂) := rfl

/-- Inverse coordinate formula for `MvPolynomial.triangleRefAffineEquiv`. -/
@[simp]
theorem triangleRefAffineEquiv_symm_apply {v₀ v₁ v₂ : ℝ × ℝ}
    (hΔ : triangleOrientDet v₀ v₁ v₂ ≠ 0) (q : ℝ × ℝ) :
    (triangleRefAffineEquiv hΔ).symm q = v₀ + q.1 • (v₁ - v₀) + q.2 • (v₂ - v₀) := rfl

/-- `triangleRefAffineEquiv` maps the first vertex `v₀` to `(0, 0)`. -/
theorem triangleRefAffineEquiv_v0 {v₀ v₁ v₂ : ℝ × ℝ} (hΔ : triangleOrientDet v₀ v₁ v₂ ≠ 0) :
    triangleRefAffineEquiv hΔ v₀ = (0, 0) := by
  ext
  · simp only [triangleRefAffineEquiv_apply]; field_simp [hΔ]; ring
  · simp only [triangleRefAffineEquiv_apply]; field_simp [hΔ]; ring

/-- `triangleRefAffineEquiv` maps the second vertex `v₁` to `(1, 0)`. -/
theorem triangleRefAffineEquiv_v1 {v₀ v₁ v₂ : ℝ × ℝ} (hΔ : triangleOrientDet v₀ v₁ v₂ ≠ 0) :
    triangleRefAffineEquiv hΔ v₁ = (1, 0) := by
  ext
  · simp only [triangleRefAffineEquiv_apply]; field_simp [hΔ]; rw [triangleOrientDet_def]; ring
  · simp only [triangleRefAffineEquiv_apply]; field_simp [hΔ]; ring

/-- `triangleRefAffineEquiv` maps the third vertex `v₂` to `(0, 1)`. -/
theorem triangleRefAffineEquiv_v2 {v₀ v₁ v₂ : ℝ × ℝ} (hΔ : triangleOrientDet v₀ v₁ v₂ ≠ 0) :
    triangleRefAffineEquiv hΔ v₂ = (0, 1) := by
  ext
  · simp only [triangleRefAffineEquiv_apply]; field_simp [hΔ]; ring
  · simp only [triangleRefAffineEquiv_apply]; field_simp [hΔ]; rw [triangleOrientDet_def]; ring

/-- `triangleRefAffineEquiv` maps `convexHull ℝ {v₀, v₁, v₂}` onto `rightTriangle`. -/
theorem image_convexHull_triangleRefAffineEquiv {v₀ v₁ v₂ : ℝ × ℝ}
    (hΔ : triangleOrientDet v₀ v₁ v₂ ≠ 0) :
    triangleRefAffineEquiv hΔ '' convexHull ℝ {v₀, v₁, v₂} = rightTriangle := by
  have himg := (triangleRefAffineEquiv hΔ).toAffineMap.image_convexHull {v₀, v₁, v₂}
  simp only [AffineEquiv.coe_toAffineMap, image_insert_eq, image_singleton] at himg
  rw [triangleRefAffineEquiv_v0, triangleRefAffineEquiv_v1, triangleRefAffineEquiv_v2] at himg
  rw [himg, ← rightTriangle_eq_convexHull]

end AffineTriangle

/-! ### Duffy collapsed coordinates and Fubini–Duffy integration -/

section Duffy

/-- The Duffy collapsed-coordinate map `(x, t) ↦ (x, (1 - x) * t)` from `[0, 1]²` onto
`rightTriangle`. -/
def duffyMap (q : ℝ × ℝ) : ℝ × ℝ := (q.1, (1 - q.1) * q.2)

/-- Definitional unfolding of `MvPolynomial.duffyMap`. -/
theorem duffyMap_def (q : ℝ × ℝ) : duffyMap q = (q.1, (1 - q.1) * q.2) := rfl

/-- First coordinate of `MvPolynomial.duffyMap`. -/
@[simp] theorem duffyMap_fst (q : ℝ × ℝ) : (duffyMap q).1 = q.1 := rfl

/-- Second coordinate of `MvPolynomial.duffyMap`. -/
@[simp] theorem duffyMap_snd (q : ℝ × ℝ) : (duffyMap q).2 = (1 - q.1) * q.2 := rfl

/-- `duffyMap` maps the closed unit square `[0, 1] × [0, 1]` into `rightTriangle`. -/
theorem duffyMap_mapsTo_Icc :
    MapsTo duffyMap (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) rightTriangle := by
  rintro ⟨x, t⟩ ⟨⟨hx0, hx1⟩, ⟨ht0, ht1⟩⟩
  exact ⟨hx0, mul_nonneg (sub_nonneg.mpr hx1) ht0, by dsimp [duffyMap]; nlinarith⟩

/-- `duffyMap` restricts to a bijection from `(0, 1) × (0, 1)` onto `openRightTriangle`. -/
theorem duffyMap_bijOn_Ioo :
    BijOn duffyMap (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) openRightTriangle := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨⟨hx0, hx1⟩, ⟨ht0, ht1⟩⟩
    exact ⟨hx0, mul_pos (sub_pos.mpr hx1) ht0, by dsimp [duffyMap]; nlinarith⟩
  · rintro ⟨x₁, t₁⟩ ⟨⟨_, hx₁⟩, _⟩ ⟨x₂, t₂⟩ _ heq
    rw [duffyMap_def, duffyMap_def, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, ht⟩
    exact Prod.ext rfl (mul_left_cancel₀ (sub_pos.mpr hx₁).ne' ht)
  · rintro ⟨x, y⟩ hp
    rw [mem_openRightTriangle_iff] at hp
    have hx1 : x < 1 := by linarith
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    refine ⟨(x, y / (1 - x)),
      ⟨⟨hp.1, hx1⟩, ⟨div_pos hp.2.1 h1x, (div_lt_one h1x).mpr (by linarith)⟩⟩,
      by rw [duffyMap_def, mul_div_cancel₀ _ h1x.ne']⟩

/-- **Fubini reduction on the standard right triangle**: for any `h` integrable on
`rightTriangle`, `∫ p in rightTriangle, h p = ∫ x in 0..1, ∫ y in 0..(1 - x), h (x, y)`. -/
theorem integral_rightTriangle_eq_iterated {h : ℝ × ℝ → ℝ}
    (hint : IntegrableOn h rightTriangle volume) :
    ∫ p in rightTriangle, h p = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), h (x, y) := by
  have hsub : rightTriangle ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p hp ↦
    ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  have hind : IntegrableOn (rightTriangle.indicator h)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, IntegrableOn,
      integrable_indicator_iff measurableSet_rightTriangle]
    simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_rightTriangle,
      inter_eq_self_of_subset_left hsub] using hint
  rw [← integral_indicator measurableSet_rightTriangle,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun p hp ↦ indicator_of_notMem (fun hmem ↦ hp (hsub hmem)) h),
    Measure.volume_eq_prod, setIntegral_prod _ hind,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2), setIntegral_congr_set Ioc_ae_eq_Icc]
  have hslice : ∀ y ∈ Icc (0 : ℝ) 1, rightTriangle.indicator h (x, y) =
      (Set.Icc (0 : ℝ) (1 - x)).indicator (fun y ↦ h (x, y)) y := fun y hy ↦ by
    by_cases hyx : y ≤ 1 - x
    · have hp : (x, y) ∈ rightTriangle := by
        rw [mem_rightTriangle_iff]; exact ⟨hx.1, hy.1, by linarith⟩
      rw [indicator_of_mem hp, indicator_of_mem (Set.mem_Icc.mpr ⟨hy.1, hyx⟩)]
    · have hp : (x, y) ∉ rightTriangle := fun hm ↦ hyx (by
        rw [mem_rightTriangle_iff] at hm; linarith)
      rw [indicator_of_notMem hp, indicator_of_notMem (fun hm ↦ hyx (Set.mem_Icc.mp hm).2)]
  rw [setIntegral_congr_fun measurableSet_Icc hslice, setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right (by linarith [hx.1]))]

private def duffyFDeriv (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (((1 - q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) - (q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ))

private lemma hasFDerivAt_duffyMap (q : ℝ × ℝ) : HasFDerivAt duffyMap (duffyFDeriv q) q := by
  have h1 : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - p.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    have h2' := (hasFDerivAt_const (1 : ℝ) q).sub h1
    rw [zero_sub] at h2'
    exact h2'
  have hmul : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2)
      ((1 - q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ - q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    refine (h2.mul hasFDerivAt_snd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    change (1 - q.1) * w.2 + q.2 * -w.1 = (1 - q.1) * w.2 - q.2 * w.1
    ring
  exact h1.prodMk hmul

private lemma det_duffyFDeriv (q : ℝ × ℝ) : (duffyFDeriv q).det = 1 - q.1 := by
  let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    ((Module.Basis.singleton (Fin 1) ℝ).prod
      (Module.Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  have he0 : e 0 = (1, 0) := by
    rw [Module.Basis.reindex_apply]
    have hs0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
    rw [hs0]; simp
  have he1 : e 1 = (0, 1) := by
    rw [Module.Basis.reindex_apply]
    have hs1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
    rw [hs1]; simp
  have hrepr (p : ℝ × ℝ) : (e.repr p) 0 = p.1 ∧ (e.repr p) 1 = p.2 := by
    have hp : p = p.1 • e 0 + p.2 • e 1 := by rw [he0, he1]; ext <;> simp
    exact ⟨by conv_lhs => rw [hp]; simp, by conv_lhs => rw [hp]; simp⟩
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, he0, he1]
  rw [(hrepr (duffyFDeriv q (1, 0))).1, (hrepr (duffyFDeriv q (1, 0))).2,
    (hrepr (duffyFDeriv q (0, 1))).1, (hrepr (duffyFDeriv q (0, 1))).2]
  simp [duffyFDeriv]

private lemma isAddHaarMeasure_volume_prod :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  have _ : Measure.IsAddHaarMeasure (volume : Measure ℝ) := by
    rw [← MeasureTheory.addHaarMeasure_eq_volume]; infer_instance
  exact Measure.prod.instIsAddHaarMeasure volume volume

private lemma openSquare_ae_eq_closedSquare :
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc

/-- **Duffy integrability equivalence on `(0, 1)²`**: for any function `h` a.e.-strongly
measurable on `rightTriangle`, `h` is integrable on `rightTriangle` if and only if
`q ↦ (1 - q.1) * h (duffyMap q)` is integrable on `Ioo 0 1 ×ˢ Ioo 0 1`. -/
theorem integrableOn_rightTriangle_iff_duffy {h : ℝ × ℝ → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict rightTriangle)) :
    IntegrableOn h rightTriangle volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (1 - q.1) * h (duffyMap q))
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume := by
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_volume_prod
  have hm_open : AEStronglyMeasurable h (volume.restrict openRightTriangle) := by
    rwa [Measure.restrict_congr_set openRightTriangle_ae_eq_rightTriangle]
  have _ := hm_open
  rw [← integrableOn_congr_set_ae openRightTriangle_ae_eq_rightTriangle,
    ← duffyMap_bijOn_Ioo.image_eq,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
      (fun q _ ↦ (hasFDerivAt_duffyMap q).hasFDerivWithinAt) duffyMap_bijOn_Ioo.injOn h]
  refine integrableOn_congr_fun (fun q hq ↦ ?_) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  rw [det_duffyFDeriv, abs_of_pos (sub_pos.mpr hq.1.2), smul_eq_mul]

/-- **Duffy integrability equivalence on `[0, 1]²`**: `h` is integrable on `rightTriangle` if and
only if `q ↦ (1 - q.1) * h (duffyMap q)` is integrable on `Icc 0 1 ×ˢ Icc 0 1`. -/
theorem integrableOn_rightTriangle_iff_duffy_Icc {h : ℝ × ℝ → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict rightTriangle)) :
    IntegrableOn h rightTriangle volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (1 - q.1) * h (duffyMap q))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume :=
  (integrableOn_rightTriangle_iff_duffy hm).trans
    (integrableOn_congr_set_ae openSquare_ae_eq_closedSquare)

/-- **Fubini–Duffy integration formula**: for any `h` integrable on `rightTriangle`,
`∫ p in rightTriangle, h p = ∫ x in 0..1, ∫ t in 0..1, (1 - x) * h (x, (1 - x) * t)`. -/
theorem integral_rightTriangle_eq_duffy {h : ℝ × ℝ → ℝ}
    (hint : IntegrableOn h rightTriangle volume) :
    ∫ p in rightTriangle, h p =
      ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (1 - x) * h (x, (1 - x) * t) := by
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_volume_prod
  have hduffy_int : IntegrableOn (fun q : ℝ × ℝ ↦ (1 - q.1) * h (duffyMap q))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume :=
    (integrableOn_rightTriangle_iff_duffy hint.aestronglyMeasurable).mp hint
  rw [← setIntegral_congr_set openRightTriangle_ae_eq_rightTriangle,
    ← duffyMap_bijOn_Ioo.image_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
      (fun q _ ↦ (hasFDerivAt_duffyMap q).hasFDerivWithinAt) duffyMap_bijOn_Ioo.injOn h,
    setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet (fun q hq ↦ by
      rw [det_duffyFDeriv, abs_of_pos (sub_pos.mpr hq.1.2), smul_eq_mul])]
  rw [Measure.volume_eq_prod] at hduffy_int ⊢
  rw [setIntegral_prod _ hduffy_int, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  rfl

/-- The planar Lebesgue area of `rightTriangle` equals `1 / 2`. -/
theorem volume_real_rightTriangle : volume.real rightTriangle = 1 / 2 := by
  have h1 : volume.real rightTriangle = ∫ _ in rightTriangle, (1 : ℝ) := by simp
  rw [h1,
    integral_rightTriangle_eq_duffy (integrableOn_const isCompact_rightTriangle.measure_ne_top)]
  have hinner : ∀ x : ℝ, (∫ _ in (0 : ℝ)..1, (1 - x) * (1 : ℝ)) = 1 - x := fun _ ↦ by simp
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, integral_id]
  norm_num

end Duffy

end MvPolynomial

/-! ### Shifted `[0, 1]` Jacobi norms and orthogonality -/

namespace Polynomial

section ShiftedJacobiNormH

/-- Squared `L²([0, 1], (1 - x)^α x^β dx)` norm of the shifted Jacobi polynomial
`x ↦ P_m^{(α, β)}(2x - 1)`. -/
def shiftedJacobiNormH (α β : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x) ^ α * x ^ β * ((jacobiPoly ℝ α β m).eval (2 * x - 1)) ^ 2

/-- Definitional unfolding of `Polynomial.shiftedJacobiNormH`. -/
theorem shiftedJacobiNormH_def (α β : ℝ) (m : ℕ) :
    shiftedJacobiNormH α β m =
      ∫ x in (0 : ℝ)..1, (1 - x) ^ α * x ^ β * ((jacobiPoly ℝ α β m).eval (2 * x - 1)) ^ 2 := rfl

private lemma shiftedJacobi_change_of_var (α β : ℝ) (g : ℝ → ℝ) :
    (2 : ℝ) ^ (1 + α + β) * ∫ x in (0 : ℝ)..1, (1 - x) ^ α * x ^ β * g (2 * x - 1) =
      ∫ u in (-1 : ℝ)..1, (1 - u) ^ α * (1 + u) ^ β * g u := by
  have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun u ↦ (1 - u) ^ α * (1 + u) ^ β * g u) 2 1
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  rw [← hsub, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [show 1 - (2 * x - 1) = 2 * (1 - x) by ring, show 1 + (2 * x - 1) = 2 * x by ring,
    Real.mul_rpow two_pos.le (sub_pos.mpr hx.2).le, Real.mul_rpow two_pos.le hx.1.le,
    Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
  ring

/-- Interval integrability on `[0, 1]` of `(1 - x) ^ α * x ^ β * q.eval x` for `-1 < α`,
`-1 < β`, and any polynomial `q : ℝ[X]`. -/
theorem intervalIntegrable_shiftedJacobiWeight_mul_eval {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (q : ℝ[X]) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ α * x ^ β * q.eval x) volume 0 1 := by
  have hw0 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := β + 1) (b := α + 1)
    (by linarith) (by linarith) (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩)
    (mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
  have hw : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ α * x ^ β) volume 0 1 :=
    hw0.congr fun x _ ↦ by simp only [add_sub_cancel_right]; ring
  exact hw.mul_continuousOn (by simpa [Set.uIcc_of_le zero_le_one] using q.continuous.continuousOn)

/-- **Shifted `[0, 1]` Jacobi orthogonality**: for `-1 < α`, `-1 < β`, and `ℓ, k : ℕ`,
`∫ x in 0..1, (1 - x)^α x^β P_ℓ^{(α,β)}(2x - 1) P_k^{(α,β)}(2x - 1)` equals
`shiftedJacobiNormH α β k` if `ℓ = k` and `0` otherwise. -/
theorem integral_shiftedJacobiWeight_mul_eval_mul_eval {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ℓ k : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ α * x ^ β *
      (jacobiPoly ℝ α β ℓ).eval (2 * x - 1) * (jacobiPoly ℝ α β k).eval (2 * x - 1) =
      if ℓ = k then shiftedJacobiNormH α β k else 0 := by
  split_ifs with hℓk
  · subst hℓk; rw [shiftedJacobiNormH_def]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  · have hkey := shiftedJacobi_change_of_var α β
      (fun u ↦ (jacobiPoly ℝ α β ℓ).eval u * (jacobiPoly ℝ α β k).eval u)
    rw [show (fun x : ℝ ↦ (1 - x) ^ α * x ^ β * (jacobiPoly ℝ α β ℓ).eval (2 * x - 1) *
        (jacobiPoly ℝ α β k).eval (2 * x - 1)) = (fun x : ℝ ↦ (1 - x) ^ α * x ^ β *
          ((jacobiPoly ℝ α β ℓ).eval (2 * x - 1) * (jacobiPoly ℝ α β k).eval (2 * x - 1)))
        by ext x; ring]
    refine (mul_eq_zero.mp ?_).resolve_left (Real.rpow_pos_of_pos two_pos (1 + α + β)).ne'
    rw [hkey]; simpa [mul_assoc] using integral_jacobiPoly_mul_eq_zero hα hβ hℓk

/-- **Degree orthogonality on `[0, 1]`**: for `-1 < α`, `-1 < β`, and any `q : ℝ[X]` with
`q.natDegree < m`, `∫ x in 0..1, (1 - x)^α x^β q(x) P_m^{(α,β)}(2x - 1) = 0`. -/
theorem integral_shiftedJacobiWeight_mul_poly_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {q : ℝ[X]} {m : ℕ} (hdeg : q.natDegree < m) :
    ∫ x in (0 : ℝ)..1,
      (1 - x) ^ α * x ^ β * q.eval x * (jacobiPoly ℝ α β m).eval (2 * x - 1) = 0 := by
  let Q : ℝ[X] := q.comp (C (2 : ℝ)⁻¹ * (X + 1))
  have hQdeg : Q.degree < (m : WithBot ℕ) := by
    have hlin : (C (2 : ℝ)⁻¹ * (X + 1)).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add, ← map_one C, natDegree_X_add_C])
    have hQnat : Q.natDegree < m :=
      lt_of_le_of_lt (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)) (by simpa using hdeg)
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hQnat)
  have hkey := shiftedJacobi_change_of_var α β (fun u ↦ Q.eval u * (jacobiPoly ℝ α β m).eval u)
  have hcongr : (fun x : ℝ ↦ (1 - x) ^ α * x ^ β * q.eval x *
        (jacobiPoly ℝ α β m).eval (2 * x - 1)) =
      (fun x : ℝ ↦ (1 - x) ^ α * x ^ β *
        (Q.eval (2 * x - 1) * (jacobiPoly ℝ α β m).eval (2 * x - 1))) := by
    ext x
    have hQx : Q.eval (2 * x - 1) = q.eval x := by
      simp only [Q, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_one]; congr 1; ring
    rw [hQx]; ring
  rw [hcongr]
  refine (mul_eq_zero.mp ?_).resolve_left (Real.rpow_pos_of_pos two_pos (1 + α + β)).ne'
  rw [hkey]; simpa [mul_assoc] using integral_jacobiWeight_mul_poly_eq_zero hα hβ m hQdeg

/-- Relation between `shiftedJacobiNormH` on `[0, 1]` and `jacobiNormSq` on `[-1, 1]`:
`shiftedJacobiNormH α β m = 2 ^ (-(1 + α + β)) * jacobiNormSq α β m`. -/
theorem shiftedJacobiNormH_eq_jacobiNormSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    shiftedJacobiNormH α β m = (2 : ℝ) ^ (-(1 + α + β)) * jacobiNormSq α β m := by
  let P := jacobiPoly ℝ α β m
  have hint := intervalIntegrable_shiftedJacobiWeight_mul_eval hα hβ ((P.comp (C 2 * X - 1)) ^ 2)
  have hkey := shiftedJacobi_change_of_var α β (fun u ↦ (P.eval u) ^ 2)
  have hR : ∫ u in (-1 : ℝ)..1, (1 - u) ^ α * (1 + u) ^ β * (P.eval u) ^ 2 =
      jacobiNormSq α β m := by
    rw [jacobiNormSq_def]; exact intervalIntegral.integral_congr fun _ _ ↦ by rw [jacobiWeight_def]
  have _ : IntegrableOn (fun x ↦ (1 - x) ^ α * x ^ β * ((P.comp (C 2 * X - 1)) ^ 2).eval x)
      (Set.Ioc 0 1) volume := hint.1
  rw [← hR, ← hkey, ← shiftedJacobiNormH_def, ← mul_assoc, ← Real.rpow_add two_pos,
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Strict positivity of `shiftedJacobiNormH α β m` for `-1 < α` and `-1 < β`. -/
theorem shiftedJacobiNormH_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    0 < shiftedJacobiNormH α β m := by
  rw [shiftedJacobiNormH_eq_jacobiNormSq hα hβ m]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (jacobiNormSq_pos hα hβ m)

/-- Closed-form Gamma formula for `shiftedJacobiNormH α β m` when `-1 < α`, `-1 < β`, and
`0 < 1 + α + β + m`. -/
theorem shiftedJacobiNormH_eq_gamma {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ)
    (hsum : 0 < 1 + α + β + (m : ℝ)) :
    shiftedJacobiNormH α β m =
      Real.Gamma (1 + α + m) * Real.Gamma (1 + β + m) /
        ((m.factorial : ℝ) * (1 + α + β + 2 * (m : ℝ)) * Real.Gamma (1 + α + β + m)) := by
  have hn : m ≠ 0 ∨ α + β + 1 ≠ 0 := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact Or.inr (by simp at hsum; linarith)
    · exact Or.inl hm
  rw [shiftedJacobiNormH_eq_jacobiNormSq hα hβ m, jacobiNormSq_eq hα hβ m hn]
  have h2pow : (2 : ℝ) ^ (-(1 + α + β)) * (2 : ℝ) ^ (α + β + 1) = 1 := by
    rw [← Real.rpow_add two_pos, show -(1 + α + β) + (α + β + 1) = 0 by ring, Real.rpow_zero]
  have hden1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hden2 : 1 + α + β + 2 * (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden3 : Real.Gamma (1 + α + β + (m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hsum).ne'
  rw [show (m : ℝ) + α + 1 = 1 + α + m by ring, show (m : ℝ) + β + 1 = 1 + β + m by ring,
    show (m : ℝ) + α + β + 1 = 1 + α + β + m by ring,
    show 2 * (m : ℝ) + α + β + 1 = 1 + α + β + 2 * m by ring]
  calc (2 : ℝ) ^ (-(1 + α + β)) *
        ((2 : ℝ) ^ (α + β + 1) / (1 + α + β + 2 * m) *
          (Real.Gamma (1 + α + m) * Real.Gamma (1 + β + m) /
            (Real.Gamma (1 + α + β + m) * (m ! : ℝ))))
      = ((2 : ℝ) ^ (-(1 + α + β)) * (2 : ℝ) ^ (α + β + 1)) *
          (Real.Gamma (1 + α + m) * Real.Gamma (1 + β + m) /
            ((m ! : ℝ) * (1 + α + β + 2 * m) * Real.Gamma (1 + α + β + m))) := by
        field_simp [hden1, hden2, hden3]
    _ = _ := by rw [h2pow, one_mul]

end ShiftedJacobiNormH

end Polynomial

/-! ### Bivariate Proriol–Koornwinder polynomials -/

namespace MvPolynomial

section KoornwinderAlgebraic

variable (K : Type*) [Field K] [CharZero K]

/-- Homogenized vertical factor `(1 - X₀)^k P_k^{(γ, β)}(2 X₁ / (1 - X₀) - 1)` in
`MvPolynomial (Fin 2) K`. -/
def koornwinderYFactor (γ β : K) (k : ℕ) : MvPolynomial (Fin 2) K :=
  ∑ j ∈ Finset.range (k + 1),
    C (Ring.choose (γ + k) j * Ring.choose (β + k) (k - j)) *
      (X 0 + X 1 - 1) ^ (k - j) * (X 1) ^ j

/-- Definitional unfolding of `MvPolynomial.koornwinderYFactor`. -/
theorem koornwinderYFactor_def (γ β : K) (k : ℕ) :
    koornwinderYFactor K γ β k =
      ∑ j ∈ Finset.range (k + 1),
        C (Ring.choose (γ + k) j * Ring.choose (β + k) (k - j)) *
          (X 0 + X 1 - 1) ^ (k - j) * (X 1) ^ j := rfl

/-- Degree-zero specialization `koornwinderYFactor K γ β 0 = 1`. -/
@[simp] theorem koornwinderYFactor_zero (γ β : K) : koornwinderYFactor K γ β 0 = 1 := by
  simp [koornwinderYFactor_def]

/-- The `(n, k)` bivariate Proriol–Koornwinder polynomial `K_{n, k}^{(α, β, γ)}(X₀, X₁)` in
`MvPolynomial (Fin 2) K`. -/
def koornwinderBasisPoly (α β γ : K) (n k : ℕ) : MvPolynomial (Fin 2) K :=
  Polynomial.aeval (X 0)
    ((Polynomial.jacobiPoly K (β + γ + 2 * (k : K) + 1) α (n - k)).comp
      (Polynomial.C 2 * Polynomial.X - 1)) *
    koornwinderYFactor K γ β k

/-- Definitional unfolding of `MvPolynomial.koornwinderBasisPoly`. -/
theorem koornwinderBasisPoly_def (α β γ : K) (n k : ℕ) :
    koornwinderBasisPoly K α β γ n k =
      Polynomial.aeval (X 0)
        ((Polynomial.jacobiPoly K (β + γ + 2 * (k : K) + 1) α (n - k)).comp
          (Polynomial.C 2 * Polynomial.X - 1)) *
        koornwinderYFactor K γ β k := rfl

/-- Degree-zero specialization `koornwinderBasisPoly K α β γ 0 0 = 1`. -/
@[simp]
theorem koornwinderBasisPoly_zero_zero (α β γ : K) :
    koornwinderBasisPoly K α β γ 0 0 = 1 := by simp [koornwinderBasisPoly_def]

end KoornwinderAlgebraic

section KoornwinderEvalAndDegree

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluation of `koornwinderYFactor K γ β k` along the Duffy map `(x, (1 - x) * t)`. -/
theorem aeval_koornwinderYFactor_duffy (γ β : K) (k : ℕ) (x t : K) :
    aeval ![x, (1 - x) * t] (koornwinderYFactor K γ β k) =
      (1 - x) ^ k * (Polynomial.jacobiPoly K γ β k).eval (2 * t - 1) := by
  rw [koornwinderYFactor_def, Polynomial.jacobiPoly_def, map_sum, Polynomial.eval_finsetSum,
    mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only [map_mul, map_pow, map_sub, map_add, map_one, aeval_C, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have h1 : x + (1 - x) * t - 1 = (1 - x) * ((2 : K)⁻¹ * (2 * t - 1 - 1)) := by
    field_simp [two_ne_zero]; ring
  have h2 : ((1 - x) * t) ^ j = (1 - x) ^ j * ((2 : K)⁻¹ * (2 * t - 1 + 1)) ^ j := by
    rw [← mul_pow]; congr 1; field_simp [two_ne_zero]; ring
  have hpow : (1 - x) ^ (k - j) * (1 - x) ^ j = (1 - x) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  rw [h1, mul_pow, h2]
  linear_combination
    (Ring.choose (γ + k) j * Ring.choose (β + k) (k - j) *
      ((2 : K)⁻¹ * (2 * t - 1 - 1)) ^ (k - j) *
      ((2 : K)⁻¹ * (2 * t - 1 + 1)) ^ j) * hpow

/-- Evaluation of `koornwinderBasisPoly K α β γ n k` along the Duffy map `(x, (1 - x) * t)`. -/
theorem aeval_koornwinderBasisPoly_duffy (α β γ : K) (n k : ℕ) (x t : K) :
    aeval ![x, (1 - x) * t] (koornwinderBasisPoly K α β γ n k) =
      (1 - x) ^ k *
        (Polynomial.jacobiPoly K (β + γ + 2 * (k : K) + 1) α (n - k)).eval (2 * x - 1) *
        (Polynomial.jacobiPoly K γ β k).eval (2 * t - 1) := by
  rw [koornwinderBasisPoly_def, map_mul, aeval_koornwinderYFactor_duffy]
  have hx : ∀ P : K[X],
      aeval ![x, (1 - x) * t] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) P) = P.eval x := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
    | monomial m a => simp
  rw [hx, Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- Evaluation of `koornwinderBasisPoly K α β γ n k` at `(x, y)` away from the apex `x = 1`. -/
theorem aeval_koornwinderBasisPoly_of_ne_one (α β γ : K) (n k : ℕ) {x : K} (hx : x ≠ 1) (y : K) :
    aeval ![x, y] (koornwinderBasisPoly K α β γ n k) =
      (1 - x) ^ k *
        (Polynomial.jacobiPoly K (β + γ + 2 * (k : K) + 1) α (n - k)).eval (2 * x - 1) *
        (Polynomial.jacobiPoly K γ β k).eval (2 * y / (1 - x) - 1) := by
  have hy : y = (1 - x) * (y / (1 - x)) := (mul_div_cancel₀ y (sub_ne_zero.mpr hx.symm)).symm
  conv_lhs => rw [hy]
  rw [aeval_koornwinderBasisPoly_duffy, mul_div_assoc]

private lemma natDegree_two_X_sub_one :
    (Polynomial.C (2 : K) * Polynomial.X - 1).natDegree = 1 := by
  have heq : (Polynomial.C (2 : K) * Polynomial.X - 1 : K[X]) =
      Polynomial.C 2 * Polynomial.X + Polynomial.C (-1) := by simp [sub_eq_add_neg]
  rw [heq, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X 2 two_ne_zero]

private lemma natDegree_comp_two_X_sub_one_le (P : K[X]) :
    (P.comp (Polynomial.C (2 : K) * Polynomial.X - 1)).natDegree ≤ P.natDegree := by
  have h := Polynomial.natDegree_comp_le (p := P) (q := Polynomial.C (2 : K) * Polynomial.X - 1)
  rwa [natDegree_two_X_sub_one, mul_one] at h

omit [CharZero K] in
private lemma totalDegree_aeval_X_le {σ : Type*} (i : σ) (P : K[X]) :
    (Polynomial.aeval (X i : MvPolynomial σ K) P).totalDegree ≤ P.natDegree := by
  let n := P.natDegree
  change (Polynomial.aeval (X i : MvPolynomial σ K) P).totalDegree ≤ n
  rw [P.as_sum_range' (n + 1) (Nat.lt_succ_self n), map_sum]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_eq_C_mul]
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, totalDegree_X_pow, zero_add]; exact hm_le)

private lemma totalDegree_koornwinderYFactor_le (γ β : K) (k : ℕ) :
    (koornwinderYFactor K γ β k).totalDegree ≤ k := by
  rw [koornwinderYFactor_def]
  refine totalDegree_finsetSum_le fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hlin : (X 0 + X 1 - 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← C_1, ← map_neg]
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (by simp)) (by simp))
  have hpow1 : ((X 0 + X 1 - 1 : MvPolynomial (Fin 2) K) ^ (k - j)).totalDegree ≤ k - j :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (k - j) hlin).trans (by omega))
  have hC : (C (Ring.choose (γ + k) j * Ring.choose (β + k) (k - j)) *
      (X 0 + X 1 - 1 : MvPolynomial (Fin 2) K) ^ (k - j)).totalDegree ≤ k - j :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hpow1)
  have hXj : ((X 1 : MvPolynomial (Fin 2) K) ^ j).totalDegree = j := totalDegree_X_pow 1 j
  refine (totalDegree_mul _ _).trans ?_
  rw [hXj]
  exact (Nat.add_le_add_right hC j).trans (Nat.sub_add_cancel hjk).le

/-- Upper bound `(koornwinderBasisPoly K α β γ n k).totalDegree ≤ n` for `k ≤ n`. -/
theorem totalDegree_koornwinderBasisPoly_le (α β γ : K) {n k : ℕ} (hkn : k ≤ n) :
    (koornwinderBasisPoly K α β γ n k).totalDegree ≤ n := by
  rw [koornwinderBasisPoly_def]
  refine (totalDegree_mul _ _).trans ?_
  have hx : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
      ((Polynomial.jacobiPoly K (β + γ + 2 * (k : K) + 1) α (n - k)).comp
        (Polynomial.C 2 * Polynomial.X - 1))).totalDegree ≤ n - k :=
    (totalDegree_aeval_X_le 0 _).trans
      ((natDegree_comp_two_X_sub_one_le
        (Polynomial.jacobiPoly K (β + γ + 2 * (k : K) + 1) α (n - k))).trans
        (Polynomial.natDegree_jacobiPoly_le K (β + γ + 2 * (k : K) + 1) α (n - k)))
  have hy : (koornwinderYFactor K γ β k).totalDegree ≤ k :=
    totalDegree_koornwinderYFactor_le (K := K) γ β k
  exact (Nat.add_le_add hx hy).trans (Nat.sub_add_cancel hkn).le

end KoornwinderEvalAndDegree

section KoornwinderRealBasis

private lemma poly_in_two_X_sub_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ)
    {q : ℝ[X]} (hq : q.natDegree ≤ m) :
    ∃ c : Fin (m + 1) → ℝ,
      q = ∑ j : Fin (m + 1),
        Polynomial.C (c j) *
          (Polynomial.jacobiPoly ℝ α β j).comp (Polynomial.C 2 * Polynomial.X - 1) := by
  let Q : ℝ[X] := q.comp (Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X + 1))
  have hQdeg : Q.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    have hlin : (Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X + 1)).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add, ← map_one Polynomial.C, Polynomial.natDegree_X_add_C])
    have hQnat : Q.natDegree < m + 1 :=
      lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)) (by omega)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hQnat)
  have hexp := Polynomial.poly_eq_sum_jacobiPoly hα hβ (m + 1) hQdeg
  refine ⟨fun j ↦ (Polynomial.jacobiNormSq α β j)⁻¹ *
      ∫ x in (-1 : ℝ)..1,
        Polynomial.jacobiWeight α β x * Q.eval x * (Polynomial.jacobiPoly ℝ α β j).eval x, ?_⟩
  have hcomp := congrArg (fun R : ℝ[X] ↦ R.comp (Polynomial.C 2 * Polynomial.X - 1)) hexp
  have hQcomp : Q.comp (Polynomial.C 2 * Polynomial.X - 1) = q := by
    dsimp only [Q]; rw [Polynomial.comp_assoc]
    have hid : (Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X + 1)).comp
        (Polynomial.C 2 * Polynomial.X - 1) = Polynomial.X := by
      apply Polynomial.funext; intro x
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      ring
    rw [hid, Polynomial.comp_X]
  rw [hQcomp, Polynomial.sum_comp] at hcomp
  simpa [Polynomial.mul_comp, Polynomial.C_comp] using hcomp

private lemma homogenize_jacobi_two_sub_one (γ β : ℝ) (k : ℕ) :
    let P := (Polynomial.jacobiPoly ℝ γ β k).comp (Polynomial.C 2 * Polynomial.X - 1)
    ∑ j ∈ Finset.range (k + 1), C (P.coeff j) * (1 - X 0) ^ (k - j) * (X 1) ^ j =
      koornwinderYFactor ℝ γ β k := by
  intro P
  apply MvPolynomial.funext
  intro v
  by_cases hv0 : v 0 = 1
  · have hsum_eval : eval v (∑ j ∈ Finset.range (k + 1),
        C (P.coeff j) * (1 - X 0) ^ (k - j) * (X 1) ^ j) = P.coeff k * (v 1) ^ k := by
      rw [map_sum, sum_eq_single k]
      · simp
      · intro j hj hjk
        have hjlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjk
        simp [hv0, zero_pow (by omega : k - j ≠ 0)]
      · intro hk; exact absurd (mem_range.mpr (Nat.lt_succ_self k)) hk
    have hy_eval : eval v (koornwinderYFactor ℝ γ β k) =
        (∑ j ∈ Finset.range (k + 1),
          Ring.choose (γ + k) j * Ring.choose (β + k) (k - j)) * (v 1) ^ k := by
      rw [koornwinderYFactor_def, map_sum, sum_mul]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      simp only [map_mul, map_pow, map_sub, map_add, map_one, eval_C, eval_X, hv0,
        add_sub_cancel_left]
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]
    have hcoeff : P.coeff k = ∑ j ∈ Finset.range (k + 1),
        Ring.choose (γ + k) j * Ring.choose (β + k) (k - j) := by
      dsimp only [P]
      rw [Polynomial.jacobiPoly_def, Polynomial.sum_comp, Polynomial.finsetSum_coeff]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h1 : (Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X - 1)).comp
          (Polynomial.C 2 * Polynomial.X - 1) = Polynomial.X - 1 := by
        apply Polynomial.funext; intro x
        simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]; ring
      have h2 : (Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X + 1)).comp
          (Polynomial.C 2 * Polynomial.X - 1) = Polynomial.X := by
        apply Polynomial.funext; intro x
        simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]; ring
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, h1, h2,
        mul_assoc, Polynomial.coeff_C_mul]
      have hm1 : ((Polynomial.X - 1 : ℝ[X]) ^ (k - j)).Monic := by
        rw [← map_one Polynomial.C]; exact (Polynomial.monic_X_sub_C (1 : ℝ)).pow (k - j)
      have hm2 : (Polynomial.X ^ j : ℝ[X]).Monic := Polynomial.monic_X_pow j
      have hmonic : ((Polynomial.X - 1 : ℝ[X]) ^ (k - j) * Polynomial.X ^ j).Monic := hm1.mul hm2
      have hnd : ((Polynomial.X - 1 : ℝ[X]) ^ (k - j) * Polynomial.X ^ j).natDegree = k := by
        rw [hm1.natDegree_mul hm2, Polynomial.natDegree_pow, Polynomial.natDegree_X_pow,
          ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C, mul_one, Nat.sub_add_cancel hjk]
      have hlead : ((Polynomial.X - 1 : ℝ[X]) ^ (k - j) * Polynomial.X ^ j).coeff k = 1 := by
        have hc := hmonic.coeff_natDegree
        rwa [hnd] at hc
      rw [hlead, mul_one]
    rw [hsum_eval, hy_eval, hcoeff]
  · have h1v : 1 - v 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv0)
    let t : ℝ := v 1 / (1 - v 0)
    have haev_eq (R : MvPolynomial (Fin 2) ℝ) :
        eval v R = aeval ![v 0, (1 - v 0) * t] R := by
      have hv_eq : v = ![v 0, (1 - v 0) * t] := by
        ext i; fin_cases i
        · simp
        · simp [t, mul_div_cancel₀ _ h1v]
      rw [hv_eq]; rfl
    rw [haev_eq, haev_eq, aeval_koornwinderYFactor_duffy, map_sum]
    have hP_deg : P.natDegree ≤ k :=
      (natDegree_comp_two_X_sub_one_le _).trans (Polynomial.natDegree_jacobiPoly_le ℝ γ β k)
    have hPt : (Polynomial.jacobiPoly ℝ γ β k).eval (2 * t - 1) =
        ∑ j ∈ Finset.range (k + 1), P.coeff j * t ^ j := by
      have hev : P.eval t = (Polynomial.jacobiPoly ℝ γ β k).eval (2 * t - 1) := by simp [P]
      rw [← hev, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]
    rw [hPt, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [map_mul, map_pow, map_sub, map_one, aeval_C, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply]
    have hpow : (1 - v 0) ^ (k - j) * (1 - v 0) ^ j = (1 - v 0) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [mul_pow]
    linear_combination (P.coeff j * t ^ j) * hpow

/-- **Spanning property of Proriol–Koornwinder polynomials**: for `-1 < α`, `-1 < β`, `-1 < γ`,
every bivariate real polynomial of total degree `≤ N` belongs to the real linear span of
`{koornwinderBasisPoly ℝ α β γ n k | n ≤ N, k ≤ n}`. -/
theorem mem_span_koornwinderBasisPoly_of_totalDegree_le {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) {N : ℕ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : q.totalDegree ≤ N) :
    q ∈ Submodule.span ℝ {p | ∃ n ≤ N, ∃ k ≤ n, p = koornwinderBasisPoly ℝ α β γ n k} := by
  let S : Set (MvPolynomial (Fin 2) ℝ) :=
    {p | ∃ n ≤ N, ∃ k ≤ n, p = koornwinderBasisPoly ℝ α β γ n k}
  have hpolyY : ∀ (k : ℕ) (_ : k ≤ N) (r : ℝ[X]), r.natDegree ≤ N - k →
      Polynomial.aeval (X 0) r * koornwinderYFactor ℝ γ β k ∈ Submodule.span ℝ S := by
    intro k hkN r hr
    rcases poly_in_two_X_sub_one (α := β + γ + 2 * (k : ℝ) + 1) (β := α)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) hα (N - k) hr with ⟨c, rfl⟩
    rw [map_sum, sum_mul]
    refine sum_mem fun m _ ↦ ?_
    have hm_le : m.val ≤ N - k := Nat.lt_succ_iff.mp m.isLt
    have hterm : Polynomial.aeval (X 0)
          (Polynomial.C (c m) *
            (Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α m).comp
              (Polynomial.C 2 * Polynomial.X - 1)) *
        koornwinderYFactor ℝ γ β k =
        c m • koornwinderBasisPoly ℝ α β γ (k + m.val) k := by
      rw [koornwinderBasisPoly_def, Nat.add_sub_cancel_left, map_mul, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨k + m.val, by omega, k, Nat.le_add_right k m.val, rfl⟩)
  have hmon : ∀ (j i : ℕ), i + j ≤ N →
      (X 0 : MvPolynomial (Fin 2) ℝ) ^ i * (X 1) ^ j ∈ Submodule.span ℝ S := by
    intro j i hij
    have hjN : j ≤ N := by omega
    rcases poly_in_two_X_sub_one hγ hβ j
        (by simp : (Polynomial.X ^ j : ℝ[X]).natDegree ≤ j) with ⟨c, hXj⟩
    have hhom : (X 1 : MvPolynomial (Fin 2) ℝ) ^ j =
        ∑ k : Fin (j + 1),
          C (c k) * (1 - X 0) ^ (j - k.val) * koornwinderYFactor ℝ γ β k.val := by
      let H (P : ℝ[X]) : MvPolynomial (Fin 2) ℝ :=
        ∑ r ∈ Finset.range (j + 1), C (P.coeff r) * (1 - X 0) ^ (j - r) * (X 1) ^ r
      have hH_Xj : H (Polynomial.X ^ j) = (X 1) ^ j := by
        dsimp only [H]
        rw [sum_eq_single j]
        · simp
        · intro r _ hrj
          have h0 : (Polynomial.X ^ j : ℝ[X]).coeff r = 0 := by
            rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hrj)]
          rw [h0, map_zero, zero_mul, zero_mul]
        · intro hjmem; exact absurd (mem_range.mpr (Nat.lt_succ_self j)) hjmem
      have hH_lin : H (∑ k : Fin (j + 1),
            Polynomial.C (c k) *
              (Polynomial.jacobiPoly ℝ γ β k).comp (Polynomial.C 2 * Polynomial.X - 1)) =
          ∑ k : Fin (j + 1), c k • H ((Polynomial.jacobiPoly ℝ γ β k).comp
            (Polynomial.C 2 * Polynomial.X - 1)) := by
        dsimp only [H]
        simp_rw [Polynomial.finsetSum_coeff, map_sum, sum_mul,
          Finset.sum_comm (s := range (j + 1)), Polynomial.coeff_C_mul, smul_sum]
        refine sum_congr rfl fun k _ ↦ sum_congr rfl fun r _ ↦ ?_
        rw [map_mul, smul_eq_C_mul]; ring
      have hH_term (k : Fin (j + 1)) :
          H ((Polynomial.jacobiPoly ℝ γ β k).comp (Polynomial.C 2 * Polynomial.X - 1)) =
            (1 - X 0) ^ (j - k.val) * koornwinderYFactor ℝ γ β k.val := by
        have hkj : k.val ≤ j := Nat.lt_succ_iff.mp k.isLt
        let Pk := (Polynomial.jacobiPoly ℝ γ β k).comp (Polynomial.C 2 * Polynomial.X - 1)
        have hPk_deg : Pk.natDegree ≤ k.val :=
          (natDegree_comp_two_X_sub_one_le _).trans (Polynomial.natDegree_jacobiPoly_le ℝ γ β k)
        dsimp only [H]
        change ∑ r ∈ Finset.range (j + 1),
            C (Pk.coeff r) * (1 - X 0) ^ (j - r) * (X 1) ^ r = _
        rw [← sum_subset (range_mono (Nat.succ_le_succ hkj)),
          ← homogenize_jacobi_two_sub_one γ β k.val, mul_sum]
        · refine sum_congr rfl fun r hr ↦ ?_
          have hrk : r ≤ k.val := Nat.lt_succ_iff.mp (mem_range.mp hr)
          have hpow : (1 - X 0 : MvPolynomial (Fin 2) ℝ) ^ (j - r) =
              (1 - X 0) ^ (j - k.val) * (1 - X 0) ^ (k.val - r) := by
            rw [← pow_add, show j - k.val + (k.val - r) = j - r by omega]
          change (C (Pk.coeff r) : MvPolynomial (Fin 2) ℝ) * (1 - X 0) ^ (j - r) * (X 1) ^ r =
            (1 - X 0) ^ (j - k.val) * (C (Pk.coeff r) * (1 - X 0) ^ (k.val - r) * (X 1) ^ r)
          rw [hpow]; ring
        · intro r _ hrnot
          have hklt : k.val < r := Nat.not_le.mp fun hle ↦
            hrnot (mem_range.mpr (Nat.lt_succ_of_le hle))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPk_deg.trans_lt hklt)]; simp
      rw [← hH_Xj, hXj, hH_lin]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hH_term k, smul_eq_C_mul, mul_assoc]
    rw [hhom, mul_sum]
    refine sum_mem fun k _ ↦ ?_
    have hkj : k.val ≤ j := Nat.lt_succ_iff.mp k.isLt
    let r : ℝ[X] := Polynomial.C (c k) * Polynomial.X ^ i * (1 - Polynomial.X) ^ (j - k.val)
    have hr_deg : r.natDegree ≤ N - k.val := by
      dsimp only [r]
      refine (Polynomial.natDegree_mul_le.trans ?_).trans (by omega : i + (j - k.val) ≤ N - k.val)
      refine add_le_add
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le i)) ?_
      have h1X : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
        rw [sub_eq_add_neg, add_comm, ← map_one Polynomial.C, Polynomial.natDegree_add_C,
          Polynomial.natDegree_neg, Polynomial.natDegree_X]
      exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ h1X).trans (by omega))
    have haev : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℝ) r =
        C (c k) * (X 0) ^ i * (1 - X 0) ^ (j - k.val) := by
      simp [r, Polynomial.aeval_C]
    rw [show (X 0 : MvPolynomial (Fin 2) ℝ) ^ i *
        (C (c k) * (1 - X 0) ^ (j - k.val) * koornwinderYFactor ℝ γ β k.val) =
        Polynomial.aeval (X 0) r * koornwinderYFactor ℝ γ β k.val by rw [haev]; ring]
    exact hpolyY k.val (hkj.trans hjN) r hr_deg
  rw [q.as_sum]
  refine sum_mem fun d hd ↦ ?_
  have hd_le : d 0 + d 1 ≤ N := by
    have h1 := (le_totalDegree hd).trans hq
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
  have hmon_eq : monomial d (q.coeff d) =
      q.coeff d • ((X 0 : MvPolynomial (Fin 2) ℝ) ^ d 0 * (X 1) ^ d 1) := by
    have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext a; fin_cases a <;> simp
    rw [smul_eq_C_mul, ← monomial_zero', X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, zero_add, mul_one, mul_one, ← hd_eq]
  rw [hmon_eq]
  exact Submodule.smul_mem _ _ (hmon (d 1) (d 0) hd_le)

private lemma koornwinder_duffy_slice_poly {γ β : ℝ} (hγ : -1 < γ) (hβ : -1 < β)
    (P Q : MvPolynomial (Fin 2) ℝ) :
    ∃ R : ℝ[X], ∀ x : ℝ,
      (∫ t in (0 : ℝ)..1,
        (1 - t) ^ γ * t ^ β * aeval ![x, (1 - x) * t] P * aeval ![x, (1 - x) * t] Q) =
        R.eval x := by
  let PQ := P * Q
  refine ⟨∑ d ∈ PQ.support,
    Polynomial.C (PQ.coeff d * ∫ t in (0 : ℝ)..1, (1 - t) ^ γ * t ^ β * t ^ (d 1)) *
      Polynomial.X ^ (d 0) * (1 - Polynomial.X) ^ (d 1), fun x ↦ ?_⟩
  have haev_sum : ∀ t : ℝ,
      aeval ![x, (1 - x) * t] P * aeval ![x, (1 - x) * t] Q =
        ∑ d ∈ PQ.support, PQ.coeff d * x ^ (d 0) * (1 - x) ^ (d 1) * t ^ (d 1) := fun t ↦ by
    rw [← map_mul, show P * Q = PQ from rfl]
    conv_lhs => rw [PQ.as_sum, map_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext a; fin_cases a <;> simp
    have hmon : monomial d (PQ.coeff d) =
        C (PQ.coeff d) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ d 0 * (X 1) ^ d 1 := by
      rw [← monomial_zero', X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
        monomial_mul_monomial, zero_add, mul_one, mul_one, ← hd_eq]
    rw [hmon]
    simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.algebraMap_self, RingHom.id_apply, mul_pow]
    ring
  have hcongr : (fun t : ℝ ↦ (1 - t) ^ γ * t ^ β *
        aeval ![x, (1 - x) * t] P * aeval ![x, (1 - x) * t] Q) =
      (fun t : ℝ ↦ ∑ d ∈ PQ.support,
        (PQ.coeff d * x ^ (d 0) * (1 - x) ^ (d 1)) * ((1 - t) ^ γ * t ^ β * t ^ (d 1))) := by
    ext t; rw [mul_assoc ((1 - t) ^ γ * t ^ β), haev_sum t, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_finsetSum, Polynomial.eval_finsetSum]
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    ring
  · intro d _
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using
      (Polynomial.intervalIntegrable_shiftedJacobiWeight_mul_eval hγ hβ
        (Polynomial.X ^ (d 1))).const_mul (PQ.coeff d * x ^ (d 0) * (1 - x) ^ (d 1))

private lemma intervalIntegrable_duffy_slice {γ β : ℝ} (hγ : -1 < γ) (hβ : -1 < β)
    (P Q : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦
      (1 - t) ^ γ * t ^ β * aeval ![x, (1 - x) * t] P * aeval ![x, (1 - x) * t] Q)
      volume 0 1 := by
  let S : ℝ[X] := eval₂ Polynomial.C
    ![Polynomial.C x, Polynomial.C (1 - x) * Polynomial.X] (P * Q)
  refine (Polynomial.intervalIntegrable_shiftedJacobiWeight_mul_eval hγ hβ S).congr fun t _ ↦ ?_
  have hSt : ∀ R : MvPolynomial (Fin 2) ℝ,
      (eval₂ Polynomial.C ![Polynomial.C x, Polynomial.C (1 - x) * Polynomial.X] R).eval t =
        aeval ![x, (1 - x) * t] R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, aeval_X, hp]
      fin_cases i <;> simp
  change (1 - t) ^ γ * t ^ β * S.eval t = _
  rw [hSt (P * Q), map_mul]
  ring

/-- **Exact total degree of Proriol–Koornwinder polynomials**: over `ℝ`, for `-1 < α`, `-1 < β`,
`-1 < γ`, and `k ≤ n`, `(koornwinderBasisPoly ℝ α β γ n k).totalDegree = n`. -/
theorem totalDegree_koornwinderBasisPoly {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) {n k : ℕ} (hkn : k ≤ n) :
    (koornwinderBasisPoly ℝ α β γ n k).totalDegree = n := by
  refine le_antisymm (totalDegree_koornwinderBasisPoly_le α β γ hkn) ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Nat.zero_le _
  · by_contra hlt
    push Not at hlt
    have hdeg_le : (koornwinderBasisPoly ℝ α β γ n k).totalDegree ≤ n - 1 := by omega
    have hmem := mem_span_koornwinderBasisPoly_of_totalDegree_le hα hβ hγ hdeg_le
    let K_nk := koornwinderBasisPoly ℝ α β γ n k
    have horth : ∀ m ≤ n - 1, ∀ ℓ ≤ m,
        ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (1 - x) ^ (β + γ + (k : ℝ) + (ℓ : ℝ) + 1) * x ^ α * ((1 - t) ^ γ * t ^ β) *
            ((Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval (2 * x - 1) *
              (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)).eval (2 * x - 1)) *
            ((Polynomial.jacobiPoly ℝ γ β k).eval (2 * t - 1) *
              (Polynomial.jacobiPoly ℝ γ β ℓ).eval (2 * t - 1)) = 0 := by
      intro m hm ℓ hℓm
      have hsep : ∀ x : ℝ,
          ∫ t in (0 : ℝ)..1,
            (1 - x) ^ (β + γ + (k : ℝ) + (ℓ : ℝ) + 1) * x ^ α * ((1 - t) ^ γ * t ^ β) *
              ((Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval (2 * x - 1) *
                (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)).eval (2 * x - 1)) *
              ((Polynomial.jacobiPoly ℝ γ β k).eval (2 * t - 1) *
                (Polynomial.jacobiPoly ℝ γ β ℓ).eval (2 * t - 1)) =
          ((1 - x) ^ (β + γ + (k : ℝ) + (ℓ : ℝ) + 1) * x ^ α *
              ((Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval (2 * x - 1) *
                (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)).eval (2 * x - 1))) *
            ∫ t in (0 : ℝ)..1,
              (1 - t) ^ γ * t ^ β * (Polynomial.jacobiPoly ℝ γ β ℓ).eval (2 * t - 1) *
                (Polynomial.jacobiPoly ℝ γ β k).eval (2 * t - 1) := fun x ↦ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      simp_rw [hsep, Polynomial.integral_shiftedJacobiWeight_mul_eval_mul_eval hγ hβ ℓ k]
      by_cases hℓk : ℓ = k
      · subst hℓk
        simp only [↓reduceIte, intervalIntegral.integral_mul_const]
        let qPoly : ℝ[X] :=
          (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)).comp
            (Polynomial.C 2 * Polynomial.X - 1)
        have hq_deg : qPoly.natDegree < n - ℓ :=
          lt_of_le_of_lt ((natDegree_comp_two_X_sub_one_le _).trans
            (Polynomial.natDegree_jacobiPoly_le ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)))
            (by omega)
        have hx0 : ∫ x in (0 : ℝ)..1,
            (1 - x) ^ (β + γ + (ℓ : ℝ) + (ℓ : ℝ) + 1) * x ^ α *
              ((Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (n - ℓ)).eval (2 * x - 1) *
                (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)).eval (2 * x - 1)) =
            0 := by
          have hrew : (fun x : ℝ ↦ (1 - x) ^ (β + γ + (ℓ : ℝ) + (ℓ : ℝ) + 1) * x ^ α *
                ((Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (n - ℓ)).eval (2 * x - 1) *
                  (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)).eval
                    (2 * x - 1))) =
              (fun x : ℝ ↦ (1 - x) ^ (β + γ + 2 * (ℓ : ℝ) + 1) * x ^ α * qPoly.eval x *
                (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (n - ℓ)).eval
                  (2 * x - 1)) := by
            ext x
            simp only [qPoly, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
              show β + γ + (ℓ : ℝ) + (ℓ : ℝ) + 1 = β + γ + 2 * (ℓ : ℝ) + 1 by ring]
            ring
          rw [hrew]
          exact Polynomial.integral_shiftedJacobiWeight_mul_poly_eq_zero
            (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) hα hq_deg
        rw [hx0, zero_mul]
      · simp [hℓk]
    let Ψlin : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ ∫ x in (0 : ℝ)..1, (1 - x) ^ (β + γ + 1) * x ^ α *
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ γ * t ^ β * aeval ![x, (1 - x) * t] p * aeval ![x, (1 - x) * t] K_nk
        map_add' := fun p₁ p₂ ↦ by
          rcases koornwinder_duffy_slice_poly hγ hβ p₁ K_nk with ⟨R₁, hR₁⟩
          rcases koornwinder_duffy_slice_poly hγ hβ p₂ K_nk with ⟨R₂, hR₂⟩
          have hadd : ∀ x : ℝ,
              (∫ t in (0 : ℝ)..1, (1 - t) ^ γ * t ^ β *
                aeval ![x, (1 - x) * t] (p₁ + p₂) * aeval ![x, (1 - x) * t] K_nk) =
              (R₁ + R₂).eval x := fun x ↦ by
            have hsp : (fun t : ℝ ↦ (1 - t) ^ γ * t ^ β *
                  aeval ![x, (1 - x) * t] (p₁ + p₂) * aeval ![x, (1 - x) * t] K_nk) =
                (fun t : ℝ ↦ (1 - t) ^ γ * t ^ β *
                    aeval ![x, (1 - x) * t] p₁ * aeval ![x, (1 - x) * t] K_nk +
                  (1 - t) ^ γ * t ^ β *
                    aeval ![x, (1 - x) * t] p₂ * aeval ![x, (1 - x) * t] K_nk) := by
              ext t; simp only [map_add]; ring
            rw [hsp, intervalIntegral.integral_add (intervalIntegrable_duffy_slice hγ hβ p₁ K_nk x)
              (intervalIntegrable_duffy_slice hγ hβ p₂ K_nk x), hR₁ x, hR₂ x, Polynomial.eval_add]
          simp_rw [hadd, hR₁, hR₂, Polynomial.eval_add, mul_add]
          exact intervalIntegral.integral_add
            (Polynomial.intervalIntegrable_shiftedJacobiWeight_mul_eval (by linarith) hα R₁)
            (Polynomial.intervalIntegrable_shiftedJacobiWeight_mul_eval (by linarith) hα R₂)
        map_smul' := fun c p ↦ by
          have hsm : ∀ x : ℝ,
              (∫ t in (0 : ℝ)..1, (1 - t) ^ γ * t ^ β *
                aeval ![x, (1 - x) * t] (c • p) * aeval ![x, (1 - x) * t] K_nk) =
              c * ∫ t in (0 : ℝ)..1, (1 - t) ^ γ * t ^ β *
                aeval ![x, (1 - x) * t] p * aeval ![x, (1 - x) * t] K_nk := fun x ↦ by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun t _ ↦ by rw [map_smul, smul_eq_mul]; ring
          dsimp only [RingHom.id_apply, smul_eq_mul]
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [hsm]; ring }
    have hΨ_zero : ∀ p ∈ Submodule.span ℝ {q | ∃ m ≤ n - 1, ∃ ℓ ≤ m,
        q = koornwinderBasisPoly ℝ α β γ m ℓ}, Ψlin p = 0 := by
      intro p hp
      refine Submodule.span_induction ?_ (by simp [Ψlin])
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hp
      rintro q ⟨m, hm, ℓ, hℓm, rfl⟩
      dsimp only [Ψlin, LinearMap.coe_mk, AddHom.coe_mk]
      refine Eq.trans ?_ (horth m hm ℓ hℓm)
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [K_nk]
      rw [aeval_koornwinderBasisPoly_duffy, aeval_koornwinderBasisPoly_duffy]
      have hrp : (1 - x) ^ (β + γ + 1) * ((1 - x) ^ ℓ * (1 - x) ^ k) =
          (1 - x) ^ (β + γ + (k : ℝ) + (ℓ : ℝ) + 1) := by
        rw [← pow_add, ← Real.rpow_natCast (1 - x) (ℓ + k), ← Real.rpow_add h1x]
        congr 1; push_cast; ring
      linear_combination
        (x ^ α * ((1 - t) ^ γ * t ^ β) *
          ((Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval (2 * x - 1) *
            (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)).eval (2 * x - 1)) *
          ((Polynomial.jacobiPoly ℝ γ β k).eval (2 * t - 1) *
            (Polynomial.jacobiPoly ℝ γ β ℓ).eval (2 * t - 1))) * hrp
    have hΨ_self : Ψlin K_nk =
        Polynomial.shiftedJacobiNormH (β + γ + 2 * (k : ℝ) + 1) α (n - k) *
          Polynomial.shiftedJacobiNormH γ β k := by
      dsimp only [Ψlin, LinearMap.coe_mk, AddHom.coe_mk]
      have hcongr : ∫ x in (0 : ℝ)..1,
          (1 - x) ^ (β + γ + 1) * x ^ α *
            (∫ t in (0 : ℝ)..1,
              (1 - t) ^ γ * t ^ β * aeval ![x, (1 - x) * t] K_nk * aeval ![x, (1 - x) * t] K_nk) =
          ∫ x in (0 : ℝ)..1,
            ((1 - x) ^ (β + γ + 2 * (k : ℝ) + 1) * x ^ α *
              ((Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval
                (2 * x - 1)) ^ 2) *
              Polynomial.shiftedJacobiNormH γ β k := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have h1x : 0 < 1 - x := sub_pos.mpr hx.2
        have ht_eq : (∫ t in (0 : ℝ)..1,
            (1 - t) ^ γ * t ^ β * aeval ![x, (1 - x) * t] K_nk * aeval ![x, (1 - x) * t] K_nk) =
            ((1 - x) ^ (2 * k) *
              ((Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval
                (2 * x - 1)) ^ 2) *
              Polynomial.shiftedJacobiNormH γ β k := by
          rw [Polynomial.shiftedJacobiNormH_def, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [K_nk]
          rw [aeval_koornwinderBasisPoly_duffy]
          have hk2 : (1 - x) ^ (2 * k) = (1 - x) ^ k * (1 - x) ^ k := by rw [two_mul, pow_add]
          rw [hk2]; ring
        rw [ht_eq]
        have hrp : (1 - x) ^ (β + γ + 1) * (1 - x) ^ (2 * k) =
            (1 - x) ^ (β + γ + 2 * (k : ℝ) + 1) := by
          rw [← Real.rpow_natCast (1 - x) (2 * k), ← Real.rpow_add h1x]
          congr 1; push_cast; ring
        linear_combination
          (x ^ α * ((Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval
            (2 * x - 1)) ^ 2 * Polynomial.shiftedJacobiNormH γ β k) * hrp
      rw [hcongr, intervalIntegral.integral_mul_const, ← Polynomial.shiftedJacobiNormH_def]
    have hpos : 0 < Ψlin K_nk := by
      rw [hΨ_self]
      exact mul_pos
        (Polynomial.shiftedJacobiNormH_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) hα (n - k))
        (Polynomial.shiftedJacobiNormH_pos hγ hβ k)
    exact hpos.ne' (hΨ_zero K_nk hmem)

end KoornwinderRealBasis

end MvPolynomial
