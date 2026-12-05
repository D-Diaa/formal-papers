module

public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import Mathlib.Geometry.Euclidean.PerpBisector

/-!
# Planar Affine Conics, Polarity, Classification, and Duality

Affine geometry of planar lines and conics in `EuclideanSpace ℝ (Fin 2)` built on homogeneous
projective coordinates `affineToProj` and symmetric-matrix conics (`IsOnConic`,
`IsTangentToConic`) from `PaperLib.Geometry.Euclidean.ProjectiveConic`.

## Main declarations
* Homogeneous affine lines: `homogLineOfPoints`, `homogLineLocus`, `homogLinePerpBisector`,
  `homogLineOrthThrough`, `linePairInter`, with exact correspondences to `line[ℝ, p, q]`,
  `AffineSubspace.perpBisector`, orthogonal lines `⟪x - p, r - q⟫_ℝ = 0`, and unique
  intersections.
* Affine conic loci, quadrics, and classification: `affineConicLocus`, `conicMatrixOfQuad`,
  `conicPrincipalDet`, `IsNondegenerateConic`, `IsConicEllipse`, `IsConicParabola`,
  `IsConicHyperbola`, trichotomy and mutual exclusivity, nonzero scaling invariance, affine
  lifts `affineLiftMatrix` and Euclidean isometry lifts `affineIsometryProjMatrix`, degenerate
  conics `symmRankOneOfLine` and `symmLinePair`, and `conicCenter` with central symmetry.
* Polarity, tangency, and dual conics: `conicPolar`, `isTangentToConic_conicPolar_iff`,
  `conicPolar_dir_ne_zero_of_mem`, `homogLineLocus_conicPolar_inter_affineConicLocus`,
  `isTangentToConic_iff_eq_smul_conicPolar`, and `conicDualWrt` with duality and involution.
* Concrete witnesses: unit circle, standard parabola, unit hyperbola, tangent/non-tangent lines,
  degenerate line pair, and line intersection/bisector witnesses.
-/

public section

open Matrix Set EuclideanGeometry
open scoped Affine EuclideanGeometry InnerProductSpace Matrix

namespace PaperLib.EuclideanGeometry

section InternalHelpers

private lemma fin2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i; exacts [h0, h1]

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma dist_sq_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma eq_of_affineToProj_cross_eq_zero {w : Fin 3 → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : affineToProj p ⨯₃ w = 0) : w = w 2 • affineToProj p := by
  have h0 : p 1 * w 2 - w 1 = 0 := by simpa [cross_apply] using congrFun h 0
  have h1 : w 0 - p 0 * w 2 = 0 := by simpa [cross_apply] using congrFun h 1
  ext i; fin_cases i; exacts [by simp; linarith, by simp; linarith, by simp]

private lemma exists_smul_eq_of_crossProduct_eq_zero {u v : Fin 3 → ℝ}
    (hu : u 0 ≠ 0 ∨ u 1 ≠ 0) (huv : u ⨯₃ v = 0) : ∃ c : ℝ, v = c • u := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [cross_apply] using congrFun huv 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [cross_apply] using congrFun huv 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [cross_apply] using congrFun huv 2
  rcases hu with hu0 | hu1
  · refine ⟨v 0 / u 0, ?_⟩; ext i; fin_cases i
    exacts [by simp [div_mul_cancel₀ _ hu0], by simp; field_simp; linarith,
      by simp; field_simp; linarith]
  · refine ⟨v 1 / u 1, ?_⟩; ext i; fin_cases i
    exacts [by simp; field_simp; linarith, by simp [div_mul_cancel₀ _ hu1],
      by simp; field_simp; linarith]

private lemma mat3_eq_of_mulVec_affineToProj {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA2 : A 2 = ![0, 0, 1]) (hB2 : B 2 = ![0, 0, 1])
    (hmul : ∀ p : EuclideanSpace ℝ (Fin 2), A.mulVec (affineToProj p) = B.mulVec (affineToProj p)) :
    A = B := by
  have h0 := hmul !₂[0, 0]; have h1 := hmul !₂[1, 0]; have h2 := hmul !₂[0, 1]
  have c : ∀ k : Fin 2, A k.castSucc 2 = B k.castSucc 2 ∧
      A k.castSucc 0 = B k.castSucc 0 ∧ A k.castSucc 1 = B k.castSucc 1 := fun k ↦ by
    have e0 := congrFun h0 k.castSucc; have e1 := congrFun h1 k.castSucc
    have e2 := congrFun h2 k.castSucc
    simp only [mulVec, dotProduct, Fin.sum_univ_three, affineToProj_zero, affineToProj_one,
      affineToProj_two, Matrix.cons_val] at e0 e1 e2
    exact ⟨by linarith, by linarith, by linarith⟩
  ext i j; fin_cases i <;> fin_cases j
  exacts [(c 0).2.1, (c 0).2.2, (c 0).1, (c 1).2.1, (c 1).2.2, (c 1).1,
    by simp [hA2, hB2], by simp [hA2, hB2], by simp [hA2, hB2]]

end InternalHelpers

/-! ### Homogeneous Affine Lines in $\mathbb{R}^2$ -/

section HomogeneousLines

/-- Homogeneous covector of the projective join of two planar points `p, q : ℝ²`. -/
def homogLineOfPoints (p q : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  affineToProj p ⨯₃ affineToProj q

/-- Definitional unfolding of `homogLineOfPoints`. -/
theorem homogLineOfPoints_def (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLineOfPoints p q = affineToProj p ⨯₃ affineToProj q := by rfl

/-- First coordinate of `homogLineOfPoints p q`. -/
@[simp, grind =] theorem homogLineOfPoints_zero (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLineOfPoints p q 0 = p 1 - q 1 := by simp [homogLineOfPoints, cross_apply]

/-- Second coordinate of `homogLineOfPoints p q`. -/
@[simp, grind =] theorem homogLineOfPoints_one (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLineOfPoints p q 1 = q 0 - p 0 := by simp [homogLineOfPoints, cross_apply]

/-- Third coordinate of `homogLineOfPoints p q`. -/
@[simp, grind =] theorem homogLineOfPoints_two (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLineOfPoints p q 2 = p 0 * q 1 - p 1 * q 0 := by simp [homogLineOfPoints, cross_apply]

/-- Joining a point to itself gives `0`. -/
@[simp] theorem homogLineOfPoints_self (p : EuclideanSpace ℝ (Fin 2)) :
    homogLineOfPoints p p = 0 := by rw [homogLineOfPoints_def, cross_self]

/-- Swapping endpoints negates `homogLineOfPoints`. -/
theorem homogLineOfPoints_swap (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLineOfPoints p q = -homogLineOfPoints q p := by
  rw [homogLineOfPoints_def, homogLineOfPoints_def, cross_anticomm]

/-- `homogLineOfPoints p q` is nonzero iff `p ≠ q`. -/
theorem homogLineOfPoints_ne_zero_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    homogLineOfPoints p q ≠ 0 ↔ p ≠ q := by
  rw [not_iff_not]; refine ⟨fun h0 ↦ fin2_ext ?_ ?_, fun h ↦ h ▸ homogLineOfPoints_self p⟩
  · have h1 := congrFun h0 1; simp only [homogLineOfPoints_one, Pi.zero_apply] at h1; linarith
  · have h2 := congrFun h0 0; simp only [homogLineOfPoints_zero, Pi.zero_apply] at h2; linarith

/-- The affine direction covector of `homogLineOfPoints p q` is nonzero iff `p ≠ q`. -/
theorem homogLineOfPoints_dir_ne_zero_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    (homogLineOfPoints p q 0 ≠ 0 ∨ homogLineOfPoints p q 1 ≠ 0) ↔ p ≠ q := by
  refine ⟨by rintro (h | h) rfl <;> simp at h, fun hpq ↦ by_contra fun h ↦ ?_⟩; push Not at h
  exact hpq (fin2_ext (by simp only [homogLineOfPoints_one] at h; linarith [h.2])
    (by simp only [homogLineOfPoints_zero] at h; linarith [h.1]))

/-- Affine locus in `EuclideanSpace ℝ (Fin 2)` cut out by a homogeneous line covector `l`. -/
def homogLineLocus (l : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | dotProduct l (affineToProj x) = 0}

/-- Definitional unfolding of `homogLineLocus`. -/
theorem homogLineLocus_def (l : Fin 3 → ℝ) :
    homogLineLocus l = {x | dotProduct l (affineToProj x) = 0} := by rfl

/-- Membership characterization for `homogLineLocus`. -/
@[simp, grind =] theorem mem_homogLineLocus_iff {l : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ homogLineLocus l ↔ dotProduct l (affineToProj x) = 0 := by rfl

/-- Coordinate form of membership in `homogLineLocus`. -/
theorem mem_homogLineLocus_iff_coords {l : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ homogLineLocus l ↔ l 0 * x 0 + l 1 * x 1 + l 2 = 0 := by
  rw [mem_homogLineLocus_iff, dotProduct_affineToProj]

/-- The zero covector cuts out the entire plane. -/
@[simp] theorem homogLineLocus_zero : homogLineLocus 0 = Set.univ := by ext x; simp

/-- Negating a homogeneous covector preserves its affine locus. -/
@[simp] theorem homogLineLocus_neg (l : Fin 3 → ℝ) : homogLineLocus (-l) = homogLineLocus l := by
  ext x; simp

/-- Scaling a homogeneous covector by a nonzero scalar preserves its affine locus. -/
theorem homogLineLocus_smul {c : ℝ} (hc : c ≠ 0) (l : Fin 3 → ℝ) :
    homogLineLocus (c • l) = homogLineLocus l := by ext x; simp [smul_dotProduct, hc]

/-- Every homogeneous line with nonzero affine normal `(l 0, l 1) ≠ (0, 0)` has nonempty locus. -/
theorem homogLineLocus_nonempty_of_dir_ne_zero {l : Fin 3 → ℝ} (hl : l 0 ≠ 0 ∨ l 1 ≠ 0) :
    (homogLineLocus l).Nonempty := by
  rcases hl with h0 | h1
  · exact ⟨!₂[-l 2 / l 0, 0], by rw [mem_homogLineLocus_iff_coords]; simp [mul_div_cancel₀ _ h0]⟩
  · exact ⟨!₂[0, -l 2 / l 1], by rw [mem_homogLineLocus_iff_coords]; simp [mul_div_cancel₀ _ h1]⟩

/-- Pairing `homogLineOfPoints p q` with `affineToProj x` computes `det[p, q, x]`. -/
theorem dotProduct_homogLineOfPoints (p q x : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (homogLineOfPoints p q) (affineToProj x) =
      Matrix.det ![affineToProj p, affineToProj q, affineToProj x] := by
  rw [homogLineOfPoints_def, dotProduct_comm, triple_product_permutation, triple_product_eq_det]

/-- The first endpoint `p` lies on `homogLineOfPoints p q`. -/
theorem left_mem_homogLineLocus_homogLineOfPoints (p q : EuclideanSpace ℝ (Fin 2)) :
    p ∈ homogLineLocus (homogLineOfPoints p q) := by
  rw [mem_homogLineLocus_iff, homogLineOfPoints_def, dotProduct_comm, dot_self_cross]

/-- The second endpoint `q` lies on `homogLineOfPoints p q`. -/
theorem right_mem_homogLineLocus_homogLineOfPoints (p q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ homogLineLocus (homogLineOfPoints p q) := by
  rw [mem_homogLineLocus_iff, homogLineOfPoints_def, dotProduct_comm, dot_cross_self]

/-- `x ∈ homogLineLocus (homogLineOfPoints p q)` iff `{p, q, x}` is collinear. -/
theorem mem_homogLineLocus_homogLineOfPoints_iff_collinear (p q x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ homogLineLocus (homogLineOfPoints p q) ↔
      Collinear ℝ ({p, q, x} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_homogLineLocus_iff, dotProduct_homogLineOfPoints, affineToProj_det_eq_zero_iff_collinear]

/-- For `p ≠ q`, `x ∈ homogLineLocus (homogLineOfPoints p q)` iff `x ∈ line[ℝ, p, q]`. -/
theorem mem_homogLineLocus_homogLineOfPoints_iff {p q x : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) : x ∈ homogLineLocus (homogLineOfPoints p q) ↔ x ∈ line[ℝ, p, q] := by
  rw [mem_homogLineLocus_homogLineOfPoints_iff_collinear]
  refine ⟨fun h ↦ h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq, fun h ↦ ?_⟩
  have hcol : Collinear ℝ ({x, p, q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_of_mem_affineSpan_pair h
  rwa [show ({x, p, q} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, x} by
    ext y; simp [or_comm, or_left_comm]] at hcol

/-- For `p ≠ q`, `homogLineLocus (homogLineOfPoints p q)` equals `(line[ℝ, p, q] : Set _)`. -/
theorem homogLineLocus_homogLineOfPoints_eq_line {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    homogLineLocus (homogLineOfPoints p q) = (line[ℝ, p, q] : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; exact mem_homogLineLocus_homogLineOfPoints_iff hpq

/-- Homogeneous covector of the perpendicular bisector of `[p, q]` in `EuclideanSpace ℝ (Fin 2)`. -/
def homogLinePerpBisector (p q : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![2 * (q 0 - p 0), 2 * (q 1 - p 1), (p 0 ^ 2 + p 1 ^ 2) - (q 0 ^ 2 + q 1 ^ 2)]

/-- Definitional unfolding of `homogLinePerpBisector`. -/
theorem homogLinePerpBisector_def (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLinePerpBisector p q =
      ![2 * (q 0 - p 0), 2 * (q 1 - p 1), (p 0 ^ 2 + p 1 ^ 2) - (q 0 ^ 2 + q 1 ^ 2)] := by rfl

/-- First coordinate of `homogLinePerpBisector p q`. -/
@[simp, grind =] theorem homogLinePerpBisector_zero (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLinePerpBisector p q 0 = 2 * (q 0 - p 0) := by rfl

/-- Second coordinate of `homogLinePerpBisector p q`. -/
@[simp, grind =] theorem homogLinePerpBisector_one (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLinePerpBisector p q 1 = 2 * (q 1 - p 1) := by rfl

/-- Third coordinate of `homogLinePerpBisector p q`. -/
@[simp, grind =] theorem homogLinePerpBisector_two (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLinePerpBisector p q 2 = (p 0 ^ 2 + p 1 ^ 2) - (q 0 ^ 2 + q 1 ^ 2) := by rfl

/-- Swapping `p` and `q` negates `homogLinePerpBisector p q`. -/
theorem homogLinePerpBisector_swap (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLinePerpBisector p q = -homogLinePerpBisector q p := by
  ext i; fin_cases i <;> simp <;> ring

/-- Membership in `homogLineLocus (homogLinePerpBisector p q)` matches `perpBisector p q`. -/
theorem mem_homogLineLocus_homogLinePerpBisector_iff (p q x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ homogLineLocus (homogLinePerpBisector p q) ↔ x ∈ AffineSubspace.perpBisector p q := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq, mem_homogLineLocus_iff_coords,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_fin_two, dist_sq_fin_two]
  simp only [homogLinePerpBisector_zero, homogLinePerpBisector_one, homogLinePerpBisector_two]
  constructor <;> intro h <;> linarith

/-- The affine locus of `homogLinePerpBisector p q` equals `AffineSubspace.perpBisector p q`. -/
theorem homogLineLocus_homogLinePerpBisector (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLineLocus (homogLinePerpBisector p q) =
      (AffineSubspace.perpBisector p q : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; exact mem_homogLineLocus_homogLinePerpBisector_iff p q x

/-- The affine direction covector of `homogLinePerpBisector p q` is nonzero iff `p ≠ q`. -/
theorem homogLinePerpBisector_dir_ne_zero_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    (homogLinePerpBisector p q 0 ≠ 0 ∨ homogLinePerpBisector p q 1 ≠ 0) ↔ p ≠ q := by
  refine ⟨by rintro (h | h) rfl <;> simp at h, fun hpq ↦ by_contra fun h ↦ ?_⟩; push Not at h
  exact hpq (fin2_ext (by simp only [homogLinePerpBisector_zero] at h; linarith [h.1])
    (by simp only [homogLinePerpBisector_one] at h; linarith [h.2]))

/-- Homogeneous covector of the line through `p` orthogonal to `r - q`. -/
def homogLineOrthThrough (p q r : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![r 0 - q 0, r 1 - q 1, -((r 0 - q 0) * p 0 + (r 1 - q 1) * p 1)]

/-- Definitional unfolding of `homogLineOrthThrough`. -/
theorem homogLineOrthThrough_def (p q r : EuclideanSpace ℝ (Fin 2)) :
    homogLineOrthThrough p q r =
      ![r 0 - q 0, r 1 - q 1, -((r 0 - q 0) * p 0 + (r 1 - q 1) * p 1)] := by rfl

/-- First coordinate of `homogLineOrthThrough p q r`. -/
@[simp, grind =] theorem homogLineOrthThrough_zero (p q r : EuclideanSpace ℝ (Fin 2)) :
    homogLineOrthThrough p q r 0 = r 0 - q 0 := by rfl

/-- Second coordinate of `homogLineOrthThrough p q r`. -/
@[simp, grind =] theorem homogLineOrthThrough_one (p q r : EuclideanSpace ℝ (Fin 2)) :
    homogLineOrthThrough p q r 1 = r 1 - q 1 := by rfl

/-- Third coordinate of `homogLineOrthThrough p q r`. -/
@[simp, grind =] theorem homogLineOrthThrough_two (p q r : EuclideanSpace ℝ (Fin 2)) :
    homogLineOrthThrough p q r 2 = -((r 0 - q 0) * p 0 + (r 1 - q 1) * p 1) := by rfl

/-- Evaluating `homogLineOrthThrough p q r` at `affineToProj x` equals `⟪x - p, r - q⟫_ℝ`. -/
theorem dotProduct_homogLineOrthThrough (p q r x : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (homogLineOrthThrough p q r) (affineToProj x) = ⟪x - p, r - q⟫_ℝ := by
  rw [dotProduct_affineToProj, inner_fin_two]
  simp only [homogLineOrthThrough_zero, homogLineOrthThrough_one, homogLineOrthThrough_two,
    PiLp.sub_apply]; ring

/-- Membership in `homogLineLocus (homogLineOrthThrough p q r)` iff `⟪x - p, r - q⟫_ℝ = 0`. -/
theorem mem_homogLineLocus_homogLineOrthThrough_iff (p q r x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ homogLineLocus (homogLineOrthThrough p q r) ↔ ⟪x - p, r - q⟫_ℝ = 0 := by
  rw [mem_homogLineLocus_iff, dotProduct_homogLineOrthThrough]

/-- The anchor point `p` lies on `homogLineLocus (homogLineOrthThrough p q r)`. -/
theorem mem_homogLineLocus_homogLineOrthThrough_self (p q r : EuclideanSpace ℝ (Fin 2)) :
    p ∈ homogLineLocus (homogLineOrthThrough p q r) := by
  rw [mem_homogLineLocus_homogLineOrthThrough_iff, sub_self, inner_zero_left]

/-- The affine direction covector of `homogLineOrthThrough p q r` is nonzero iff `q ≠ r`. -/
theorem homogLineOrthThrough_dir_ne_zero_iff {p q r : EuclideanSpace ℝ (Fin 2)} :
    (homogLineOrthThrough p q r 0 ≠ 0 ∨ homogLineOrthThrough p q r 1 ≠ 0) ↔ q ≠ r := by
  refine ⟨by rintro (h | h) rfl <;> simp at h, fun hqr ↦ by_contra fun h ↦ ?_⟩; push Not at h
  exact hqr (fin2_ext (by simp only [homogLineOrthThrough_zero] at h; linarith [h.1])
    (by simp only [homogLineOrthThrough_one] at h; linarith [h.2]))

/-- The perpendicular bisector covector is twice the orthogonal line through the midpoint. -/
theorem homogLinePerpBisector_eq_two_smul_homogLineOrthThrough (p q : EuclideanSpace ℝ (Fin 2)) :
    homogLinePerpBisector p q = (2 : ℝ) • homogLineOrthThrough (midpoint ℝ p q) p q := by
  ext i; fin_cases i <;>
    simp [midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply]; ring

/-- Affine intersection point of two lines `l₁, l₂`, obtained by dehomogenizing `l₁ ⨯₃ l₂`. -/
noncomputable def linePairInter (l₁ l₂ : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let c := l₁ ⨯₃ l₂; !₂[c 0 / c 2, c 1 / c 2]

/-- Definitional unfolding of `linePairInter`. -/
theorem linePairInter_def (l₁ l₂ : Fin 3 → ℝ) :
    linePairInter l₁ l₂ = !₂[(l₁ ⨯₃ l₂) 0 / (l₁ ⨯₃ l₂) 2, (l₁ ⨯₃ l₂) 1 / (l₁ ⨯₃ l₂) 2] := by rfl

/-- First coordinate of `linePairInter l₁ l₂`. -/
@[simp, grind =] theorem linePairInter_zero (l₁ l₂ : Fin 3 → ℝ) :
    linePairInter l₁ l₂ 0 = (l₁ ⨯₃ l₂) 0 / (l₁ ⨯₃ l₂) 2 := by rfl

/-- Second coordinate of `linePairInter l₁ l₂`. -/
@[simp, grind =] theorem linePairInter_one (l₁ l₂ : Fin 3 → ℝ) :
    linePairInter l₁ l₂ 1 = (l₁ ⨯₃ l₂) 1 / (l₁ ⨯₃ l₂) 2 := by rfl

/-- Line-pair intersection is symmetric in its two homogeneous lines. -/
theorem linePairInter_comm (l₁ l₂ : Fin 3 → ℝ) : linePairInter l₁ l₂ = linePairInter l₂ l₁ := by
  have hc : l₂ ⨯₃ l₁ = -(l₁ ⨯₃ l₂) := (cross_anticomm l₁ l₂).symm
  ext i; fin_cases i <;> simp [hc, neg_div_neg_eq]

/-- Scaling the first line by a nonzero scalar leaves `linePairInter` unchanged. -/
theorem linePairInter_smul_left {c : ℝ} (hc : c ≠ 0) (l₁ l₂ : Fin 3 → ℝ) :
    linePairInter (c • l₁) l₂ = linePairInter l₁ l₂ := by
  ext i; fin_cases i <;> simp [map_smul, mul_div_mul_left _ _ hc]

/-- Scaling the second line by a nonzero scalar leaves `linePairInter` unchanged. -/
theorem linePairInter_smul_right {c : ℝ} (hc : c ≠ 0) (l₁ l₂ : Fin 3 → ℝ) :
    linePairInter l₁ (c • l₂) = linePairInter l₁ l₂ := by
  rw [linePairInter_comm, linePairInter_smul_left hc, linePairInter_comm]

/-- Homogeneous embedding of `linePairInter l₁ l₂` when `(l₁ ⨯₃ l₂) 2 ≠ 0`. -/
theorem affineToProj_linePairInter {l₁ l₂ : Fin 3 → ℝ} (h : (l₁ ⨯₃ l₂) 2 ≠ 0) :
    affineToProj (linePairInter l₁ l₂) = ((l₁ ⨯₃ l₂) 2)⁻¹ • (l₁ ⨯₃ l₂) := by
  ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ h]

/-- When `(l₁ ⨯₃ l₂) 2 ≠ 0`, `linePairInter l₁ l₂` lies on `homogLineLocus l₁`. -/
theorem linePairInter_mem_left {l₁ l₂ : Fin 3 → ℝ} (h : (l₁ ⨯₃ l₂) 2 ≠ 0) :
    linePairInter l₁ l₂ ∈ homogLineLocus l₁ := by
  rw [mem_homogLineLocus_iff, affineToProj_linePairInter h, dotProduct_smul, smul_eq_mul,
    dot_self_cross, mul_zero]

/-- When `(l₁ ⨯₃ l₂) 2 ≠ 0`, `linePairInter l₁ l₂` lies on `homogLineLocus l₂`. -/
theorem linePairInter_mem_right {l₁ l₂ : Fin 3 → ℝ} (h : (l₁ ⨯₃ l₂) 2 ≠ 0) :
    linePairInter l₁ l₂ ∈ homogLineLocus l₂ := by
  rw [mem_homogLineLocus_iff, affineToProj_linePairInter h, dotProduct_smul, smul_eq_mul,
    dot_cross_self, mul_zero]

/-- Uniqueness of `linePairInter l₁ l₂` on `homogLineLocus l₁ ∩ homogLineLocus l₂`. -/
theorem eq_linePairInter_of_mem {l₁ l₂ : Fin 3 → ℝ} (h : (l₁ ⨯₃ l₂) 2 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₁ : x ∈ homogLineLocus l₁)
    (hx₂ : x ∈ homogLineLocus l₂) : x = linePairInter l₁ l₂ := by
  rw [mem_homogLineLocus_iff_coords] at hx₁ hx₂; refine fin2_ext ?_ ?_
  · rw [linePairInter_zero, eq_div_iff h]; simp only [cross_apply, Matrix.cons_val]
    linear_combination l₂ 1 * hx₁ - l₁ 1 * hx₂
  · rw [linePairInter_one, eq_div_iff h]; simp only [cross_apply, Matrix.cons_val]
    linear_combination l₁ 0 * hx₂ - l₂ 0 * hx₁

/-- When `(l₁ ⨯₃ l₂) 2 ≠ 0`, `homogLineLocus l₁ ∩ homogLineLocus l₂ = {linePairInter l₁ l₂}`. -/
theorem homogLineLocus_inter_eq_singleton {l₁ l₂ : Fin 3 → ℝ} (h : (l₁ ⨯₃ l₂) 2 ≠ 0) :
    homogLineLocus l₁ ∩ homogLineLocus l₂ = {linePairInter l₁ l₂} := by
  ext x; refine ⟨fun ⟨hx₁, hx₂⟩ ↦ eq_linePairInter_of_mem h hx₁ hx₂, fun hx ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx; subst hx
  exact ⟨linePairInter_mem_left h, linePairInter_mem_right h⟩

/-- When `(l₁ ⨯₃ l₂) 2 ≠ 0`, `homogLineLocus l₁ ∩ homogLineLocus l₂` has a unique point. -/
theorem existsUnique_mem_homogLineLocus_inter {l₁ l₂ : Fin 3 → ℝ} (h : (l₁ ⨯₃ l₂) 2 ≠ 0) :
    ∃! x, x ∈ homogLineLocus l₁ ∩ homogLineLocus l₂ :=
  ⟨linePairInter l₁ l₂, ⟨linePairInter_mem_left h, linePairInter_mem_right h⟩,
    fun _ hx ↦ eq_linePairInter_of_mem h hx.1 hx.2⟩

/-- When `(l₁ ⨯₃ l₂) 2 ≠ 0`, `det[l₁, l₂, l₃] = 0` iff `linePairInter l₁ l₂ ∈ homogLineLocus l₃`. -/
theorem det_eq_zero_iff_linePairInter_mem {l₁ l₂ l₃ : Fin 3 → ℝ} (h : (l₁ ⨯₃ l₂) 2 ≠ 0) :
    Matrix.det ![l₁, l₂, l₃] = 0 ↔ linePairInter l₁ l₂ ∈ homogLineLocus l₃ := by
  rw [mem_homogLineLocus_iff, affineToProj_linePairInter h, dotProduct_smul, smul_eq_mul,
    mul_eq_zero, or_iff_right (inv_ne_zero h), triple_product_permutation, triple_product_eq_det]

end HomogeneousLines

/-! ### Affine Conic Loci, Quadrics, Classification, Degenerate Conics, and Centers -/

section AffineConics

/-- Affine locus in `EuclideanSpace ℝ (Fin 2)` cut out by a $3 \times 3$ conic matrix `M`. -/
def affineConicLocus (M : Matrix (Fin 3) (Fin 3) ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | IsOnConic M (affineToProj p)}

/-- Definitional unfolding of `affineConicLocus`. -/
theorem affineConicLocus_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    affineConicLocus M = {p | IsOnConic M (affineToProj p)} := by rfl

/-- Membership characterization for `affineConicLocus`. -/
@[simp, grind =] theorem mem_affineConicLocus_iff {M : Matrix (Fin 3) (Fin 3) ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ affineConicLocus M ↔ IsOnConic M (affineToProj p) := by rfl

/-- Negating the conic matrix preserves its affine locus. -/
@[simp] theorem affineConicLocus_neg (M : Matrix (Fin 3) (Fin 3) ℝ) :
    affineConicLocus (-M) = affineConicLocus M := by
  ext p; rw [mem_affineConicLocus_iff, mem_affineConicLocus_iff, ← neg_one_smul ℝ M]
  exact isOnConic_smul_matrix_iff (by norm_num)

/-- Nonzero scaling of the conic matrix preserves its affine locus. -/
theorem affineConicLocus_smul {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    affineConicLocus (c • M) = affineConicLocus M := by
  ext p; exact isOnConic_smul_matrix_iff hc

/-- Symmetric $3 \times 3$ matrix representing `A x^2 + B x y + C y^2 + D x + E y + F = 0`. -/
noncomputable def conicMatrixOfQuad (A B C D E F : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![A, B / 2, D / 2], ![B / 2, C, E / 2], ![D / 2, E / 2, F]]

/-- Definitional unfolding of `conicMatrixOfQuad`. -/
theorem conicMatrixOfQuad_def (A B C D E F : ℝ) :
    conicMatrixOfQuad A B C D E F =
      Matrix.of ![![A, B / 2, D / 2], ![B / 2, C, E / 2], ![D / 2, E / 2, F]] := by rfl

/-- Every quadric matrix `conicMatrixOfQuad A B C D E F` is symmetric. -/
@[simp] theorem conicMatrixOfQuad_isSymm (A B C D E F : ℝ) :
    (conicMatrixOfQuad A B C D E F).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Diagonal specialization `conicMatrixOfQuad A 0 C 0 0 F = Matrix.diagonal ![A, C, F]`. -/
theorem conicMatrixOfQuad_diag (A C F : ℝ) :
    conicMatrixOfQuad A 0 C 0 0 F = Matrix.diagonal ![A, C, F] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conicMatrixOfQuad_def]

/-- Evaluates the quadratic form of `conicMatrixOfQuad A B C D E F` on `affineToProj p`. -/
@[simp, grind =] theorem dotProduct_conicMatrixOfQuad_mulVec (A B C D E F : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (affineToProj p) ((conicMatrixOfQuad A B C D E F).mulVec (affineToProj p)) =
      A * p 0 ^ 2 + B * p 0 * p 1 + C * p 1 ^ 2 + D * p 0 + E * p 1 + F := by
  simp only [conicMatrixOfQuad_def, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val, affineToProj_zero, affineToProj_one, affineToProj_two]; ring

/-- Characterization of `IsOnConic (conicMatrixOfQuad A B C D E F) (affineToProj p)`. -/
theorem isOnConic_conicMatrixOfQuad_iff (A B C D E F : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic (conicMatrixOfQuad A B C D E F) (affineToProj p) ↔
      A * p 0 ^ 2 + B * p 0 * p 1 + C * p 1 ^ 2 + D * p 0 + E * p 1 + F = 0 := by
  rw [isOnConic_iff, dotProduct_conicMatrixOfQuad_mulVec]

/-- Membership characterization for `affineConicLocus (conicMatrixOfQuad A B C D E F)`. -/
theorem mem_affineConicLocus_conicMatrixOfQuad_iff (A B C D E F : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ affineConicLocus (conicMatrixOfQuad A B C D E F) ↔
      A * p 0 ^ 2 + B * p 0 * p 1 + C * p 1 ^ 2 + D * p 0 + E * p 1 + F = 0 := by
  rw [mem_affineConicLocus_iff, isOnConic_conicMatrixOfQuad_iff]

/-- Closed-form determinant of `conicMatrixOfQuad A B C D E F`. -/
theorem conicMatrixOfQuad_det (A B C D E F : ℝ) :
    (conicMatrixOfQuad A B C D E F).det =
      (4 * A * C * F + B * D * E - A * E ^ 2 - C * D ^ 2 - F * B ^ 2) / 4 := by
  rw [conicMatrixOfQuad_def, det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Negated $2 \times 2$ principal minor `M 0 1 * M 1 0 - M 0 0 * M 1 1`. -/
def conicPrincipalDet (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := M 0 1 * M 1 0 - M 0 0 * M 1 1

/-- Definitional unfolding of `conicPrincipalDet`. -/
theorem conicPrincipalDet_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicPrincipalDet M = M 0 1 * M 1 0 - M 0 0 * M 1 1 := by rfl

/-- Scaling `M` by `c` scales `conicPrincipalDet M` by `c ^ 2`. -/
@[simp, grind =] theorem conicPrincipalDet_smul (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicPrincipalDet (c • M) = c ^ 2 * conicPrincipalDet M := by
  rw [conicPrincipalDet_def, conicPrincipalDet_def]
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Negating `M` preserves `conicPrincipalDet M`. -/
@[simp] theorem conicPrincipalDet_neg (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicPrincipalDet (-M) = conicPrincipalDet M := by
  rw [← neg_one_smul ℝ M, conicPrincipalDet_smul]; norm_num

/-- Transposing `M` preserves `conicPrincipalDet M`. -/
@[simp] theorem conicPrincipalDet_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicPrincipalDet Mᵀ = conicPrincipalDet M := by
  rw [conicPrincipalDet_def, conicPrincipalDet_def]; simp only [Matrix.transpose_apply]; ring

/-- Principal determinant of `conicMatrixOfQuad A B C D E F` equals `(B^2 - 4 A C) / 4`. -/
theorem conicPrincipalDet_conicMatrixOfQuad (A B C D E F : ℝ) :
    conicPrincipalDet (conicMatrixOfQuad A B C D E F) = (B ^ 2 - 4 * A * C) / 4 := by
  rw [conicPrincipalDet_def, conicMatrixOfQuad_def]
  simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- A $3 \times 3$ matrix defines a nondegenerate conic if it is symmetric and invertible. -/
def IsNondegenerateConic (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop := M.IsSymm ∧ M.det ≠ 0

/-- Definitional unfolding of `IsNondegenerateConic`. -/
theorem isNondegenerateConic_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsNondegenerateConic M = (M.IsSymm ∧ M.det ≠ 0) := by rfl

/-- Equivalence unfolding of `IsNondegenerateConic`. -/
@[simp, grind =] theorem isNondegenerateConic_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsNondegenerateConic M ↔ M.IsSymm ∧ M.det ≠ 0 := by rfl

/-- Nondegeneracy is invariant under nonzero scalar multiples. -/
theorem isNondegenerateConic_smul_iff {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsNondegenerateConic (c • M) ↔ IsNondegenerateConic M := by
  rw [isNondegenerateConic_iff, isNondegenerateConic_iff]
  refine ⟨fun ⟨hsym, hdet⟩ ↦ ⟨?_, ?_⟩, fun ⟨hsym, hdet⟩ ↦ ⟨hsym.smul c, ?_⟩⟩
  · ext i j; have hij := congrFun (congrFun hsym i) j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hc hij
  · rw [Matrix.det_smul, Fintype.card_fin] at hdet; exact fun h ↦ hdet (by simp [h])
  · rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero 3 hc) hdet

/-- The adjugate of a nondegenerate conic is nondegenerate. -/
theorem IsNondegenerateConic.adjugate {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsNondegenerateConic M) : IsNondegenerateConic M.adjugate := by
  refine ⟨hM.1.adjugate, ?_⟩; rw [Matrix.det_adjugate, Fintype.card_fin]; exact pow_ne_zero 2 hM.2

/-- Nondegeneracy is invariant under invertible congruence `M ↦ Aᵀ * M * A`. -/
theorem isNondegenerateConic_conj_iff {M A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    IsNondegenerateConic (Aᵀ * M * A) ↔ IsNondegenerateConic M := by
  rw [isNondegenerateConic_iff, isNondegenerateConic_iff]
  have hdet_eq : (Aᵀ * M * A).det = A.det ^ 2 * M.det := by
    simp only [Matrix.det_mul, Matrix.det_transpose]; ring
  have hdet_iff : (Aᵀ * M * A).det ≠ 0 ↔ M.det ≠ 0 := by
    rw [hdet_eq]; exact ⟨fun h hm ↦ h (by simp [hm]), fun hm ↦ mul_ne_zero (pow_ne_zero 2 hA) hm⟩
  refine ⟨fun ⟨hsym, hdet⟩ ↦ ⟨?_, hdet_iff.mp hdet⟩, fun ⟨hsym, hdet⟩ ↦ ⟨?_, hdet_iff.mpr hdet⟩⟩
  · have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
    have hsym_conj : ((A⁻¹)ᵀ * (Aᵀ * M * A) * A⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hsym.eq]
      simp only [Matrix.mul_assoc]
    rwa [show (A⁻¹)ᵀ * (Aᵀ * M * A) * A⁻¹ = M by
      calc (A⁻¹)ᵀ * (Aᵀ * M * A) * A⁻¹ = (A * A⁻¹)ᵀ * M * (A * A⁻¹) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = M := by rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]] at hsym_conj
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hsym.eq]
    simp only [Matrix.mul_assoc]

/-- A conic matrix `M` is an ellipse if `IsNondegenerateConic M` and `conicPrincipalDet M < 0`. -/
def IsConicEllipse (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsNondegenerateConic M ∧ conicPrincipalDet M < 0

/-- Definitional unfolding of `IsConicEllipse`. -/
theorem isConicEllipse_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConicEllipse M = (IsNondegenerateConic M ∧ conicPrincipalDet M < 0) := by rfl

/-- Equivalence unfolding of `IsConicEllipse`. -/
@[simp, grind =] theorem isConicEllipse_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsConicEllipse M ↔ IsNondegenerateConic M ∧ conicPrincipalDet M < 0 := by rfl

/-- A conic matrix `M` is a parabola if `IsNondegenerateConic M` and `conicPrincipalDet M = 0`. -/
def IsConicParabola (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsNondegenerateConic M ∧ conicPrincipalDet M = 0

/-- Definitional unfolding of `IsConicParabola`. -/
theorem isConicParabola_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConicParabola M = (IsNondegenerateConic M ∧ conicPrincipalDet M = 0) := by rfl

/-- Equivalence unfolding of `IsConicParabola`. -/
@[simp, grind =] theorem isConicParabola_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsConicParabola M ↔ IsNondegenerateConic M ∧ conicPrincipalDet M = 0 := by rfl

/-- A conic matrix `M` is a hyperbola if `IsNondegenerateConic M` and `conicPrincipalDet M > 0`. -/
def IsConicHyperbola (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsNondegenerateConic M ∧ conicPrincipalDet M > 0

/-- Definitional unfolding of `IsConicHyperbola`. -/
theorem isConicHyperbola_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConicHyperbola M = (IsNondegenerateConic M ∧ conicPrincipalDet M > 0) := by rfl

/-- Equivalence unfolding of `IsConicHyperbola`. -/
@[simp, grind =] theorem isConicHyperbola_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsConicHyperbola M ↔ IsNondegenerateConic M ∧ conicPrincipalDet M > 0 := by rfl

/-- Classification trichotomy: every nondegenerate conic is an ellipse, parabola, or hyperbola. -/
theorem isConicEllipse_or_isConicParabola_or_isConicHyperbola
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsNondegenerateConic M) :
    IsConicEllipse M ∨ IsConicParabola M ∨ IsConicHyperbola M := by
  rcases lt_trichotomy (conicPrincipalDet M) 0 with h | h | h
  exacts [Or.inl ⟨hM, h⟩, Or.inr (Or.inl ⟨hM, h⟩), Or.inr (Or.inr ⟨hM, h⟩)]

/-- Mutual exclusivity of the three nondegenerate conic types. -/
theorem isConic_mutually_exclusive (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ¬ (IsConicEllipse M ∧ IsConicParabola M) ∧
    ¬ (IsConicEllipse M ∧ IsConicHyperbola M) ∧
    ¬ (IsConicParabola M ∧ IsConicHyperbola M) :=
  ⟨fun ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.2], fun ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.2],
    fun ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.2]⟩

/-- Ellipse classification is invariant under nonzero scalar multiples. -/
theorem isConicEllipse_smul_iff {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsConicEllipse (c • M) ↔ IsConicEllipse M := by
  rw [isConicEllipse_iff, isConicEllipse_iff, isNondegenerateConic_smul_iff hc,
    conicPrincipalDet_smul, mul_neg_iff]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc; simp [hc2, hc2.not_gt]

/-- Parabola classification is invariant under nonzero scalar multiples. -/
theorem isConicParabola_smul_iff {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsConicParabola (c • M) ↔ IsConicParabola M := by
  rw [isConicParabola_iff, isConicParabola_iff, isNondegenerateConic_smul_iff hc,
    conicPrincipalDet_smul, mul_eq_zero]; simp [hc]

/-- Hyperbola classification is invariant under nonzero scalar multiples. -/
theorem isConicHyperbola_smul_iff {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsConicHyperbola (c • M) ↔ IsConicHyperbola M := by
  rw [isConicHyperbola_iff, isConicHyperbola_iff, isNondegenerateConic_smul_iff hc,
    conicPrincipalDet_smul, gt_iff_lt, mul_pos_iff]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc; simp [hc2, hc2.not_gt]

/-- Projective lift matrix of an affine map `p ↦ Q p + t` on `EuclideanSpace ℝ (Fin 2)`. -/
def affineLiftMatrix (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (t : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Q 0 0, Q 0 1, t 0], ![Q 1 0, Q 1 1, t 1], ![0, 0, 1]]

/-- Definitional unfolding of `affineLiftMatrix`. -/
theorem affineLiftMatrix_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    affineLiftMatrix Q t =
      Matrix.of ![![Q 0 0, Q 0 1, t 0], ![Q 1 0, Q 1 1, t 1], ![0, 0, 1]] := by rfl

/-- The determinant of `affineLiftMatrix Q t` equals `Q.det`. -/
@[simp] theorem affineLiftMatrix_det (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (t : EuclideanSpace ℝ (Fin 2)) : (affineLiftMatrix Q t).det = Q.det := by
  rw [affineLiftMatrix_def, det_fin_three, det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Action of `affineLiftMatrix Q t` on `affineToProj p`. -/
theorem affineLiftMatrix_mulVec_affineToProj (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (t p : EuclideanSpace ℝ (Fin 2)) :
    (affineLiftMatrix Q t).mulVec (affineToProj p) =
      affineToProj !₂[Q 0 0 * p 0 + Q 0 1 * p 1 + t 0, Q 1 0 * p 0 + Q 1 1 * p 1 + t 1] := by
  ext i; fin_cases i <;> simp [affineLiftMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- Congruence by `affineLiftMatrix Q t` scales `conicPrincipalDet M` by `Q.det ^ 2`. -/
theorem conicPrincipalDet_conj_affineLiftMatrix (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (t : EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicPrincipalDet ((affineLiftMatrix Q t)ᵀ * M * affineLiftMatrix Q t) =
      Q.det ^ 2 * conicPrincipalDet M := by
  rw [conicPrincipalDet_def, conicPrincipalDet_def, affineLiftMatrix_def, det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.cons_val]; ring

/-- Invertible affine lifts preserve ellipse classification. -/
theorem isConicEllipse_conj_affineLiftMatrix_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (t : EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConicEllipse ((affineLiftMatrix Q t)ᵀ * M * affineLiftMatrix Q t) ↔ IsConicEllipse M := by
  rw [isConicEllipse_iff, isConicEllipse_iff, isNondegenerateConic_conj_iff (by simpa using hQ),
    conicPrincipalDet_conj_affineLiftMatrix, mul_neg_iff]
  have hQ2 : 0 < Q.det ^ 2 := sq_pos_of_ne_zero hQ; simp [hQ2, hQ2.not_gt]

/-- Invertible affine lifts preserve parabola classification. -/
theorem isConicParabola_conj_affineLiftMatrix_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (t : EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConicParabola ((affineLiftMatrix Q t)ᵀ * M * affineLiftMatrix Q t) ↔ IsConicParabola M := by
  rw [isConicParabola_iff, isConicParabola_iff, isNondegenerateConic_conj_iff (by simpa using hQ),
    conicPrincipalDet_conj_affineLiftMatrix, mul_eq_zero]; simp [hQ]

/-- Invertible affine lifts preserve hyperbola classification. -/
theorem isConicHyperbola_conj_affineLiftMatrix_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0)
    (t : EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConicHyperbola ((affineLiftMatrix Q t)ᵀ * M * affineLiftMatrix Q t) ↔
      IsConicHyperbola M := by
  rw [isConicHyperbola_iff, isConicHyperbola_iff, isNondegenerateConic_conj_iff (by simpa using hQ),
    conicPrincipalDet_conj_affineLiftMatrix, gt_iff_lt, mul_pos_iff]
  have hQ2 : 0 < Q.det ^ 2 := sq_pos_of_ne_zero hQ; simp [hQ2, hQ2.not_gt]

/-- Projective $3 \times 3$ matrix lift of `e : ℝ² ≃ᵃⁱ[ℝ] ℝ²`. -/
noncomputable def affineIsometryProjMatrix
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let L := e.linearIsometryEquiv
  affineLiftMatrix
    (Matrix.of ![![L !₂[1, 0] 0, L !₂[0, 1] 0], ![L !₂[1, 0] 1, L !₂[0, 1] 1]]) (e 0)

/-- Definitional unfolding of `affineIsometryProjMatrix`. -/
theorem affineIsometryProjMatrix_def
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    affineIsometryProjMatrix e = affineLiftMatrix
      (Matrix.of ![![e.linearIsometryEquiv !₂[1, 0] 0, e.linearIsometryEquiv !₂[0, 1] 0],
                   ![e.linearIsometryEquiv !₂[1, 0] 1, e.linearIsometryEquiv !₂[0, 1] 1]])
      (e 0) := by rfl

/-- `(affineIsometryProjMatrix e).mulVec (affineToProj p) = affineToProj (e p)`. -/
@[simp, grind =] theorem affineIsometryProjMatrix_mulVec_affineToProj
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    (affineIsometryProjMatrix e).mulVec (affineToProj p) = affineToProj (e p) := by
  rw [affineIsometryProjMatrix_def, affineLiftMatrix_mulVec_affineToProj]
  have hp : p = p 0 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      p 1 • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by ext i; fin_cases i <;> simp
  have hep : e p = e.linearIsometryEquiv p + e 0 := by
    simpa [vadd_eq_add] using e.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) p
  rw [hep]; conv_rhs => rw [hp]
  simp only [map_add, map_smul]; congr 1; ext i; fin_cases i <;> simp [Matrix.of_apply] <;> ring

/-- Every `affineIsometryProjMatrix e` has determinant $\pm 1$. -/
theorem affineIsometryProjMatrix_det_sq
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (affineIsometryProjMatrix e).det ^ 2 = 1 := by
  let L := e.linearIsometryEquiv
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![L e₀ 0, L e₁ 0], ![L e₀ 1, L e₁ 1]]
  have h00 : L e₀ 0 ^ 2 + L e₀ 1 ^ 2 = 1 := by
    have h := L.inner_map_map e₀ e₀; rw [inner_fin_two, inner_fin_two] at h; simpa [e₀, sq] using h
  have h01 : L e₀ 0 * L e₁ 0 + L e₀ 1 * L e₁ 1 = 0 := by
    have h := L.inner_map_map e₀ e₁; rw [inner_fin_two, inner_fin_two] at h; simpa [e₀, e₁] using h
  have h11 : L e₁ 0 ^ 2 + L e₁ 1 ^ 2 = 1 := by
    have h := L.inner_map_map e₁ e₁; rw [inner_fin_two, inner_fin_two] at h; simpa [e₁, sq] using h
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa [Q, Matrix.mul_apply, Fin.sum_univ_two, sq] using h00
    · simpa [Q, Matrix.mul_apply, Fin.sum_univ_two] using h01
    · simpa [Q, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h01
    · simpa [Q, Matrix.mul_apply, Fin.sum_univ_two, sq] using h11
  have hdet2 : Q.det ^ 2 = 1 := by
    calc Q.det ^ 2 = (Qᵀ * Q).det := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
      _ = 1 := by rw [hQtQ, Matrix.det_one]
  simpa [affineIsometryProjMatrix_def, Q] using hdet2

/-- Every `affineIsometryProjMatrix e` is invertible. -/
theorem affineIsometryProjMatrix_det_ne_zero
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (affineIsometryProjMatrix e).det ≠ 0 := fun h ↦ by
  have h1 := affineIsometryProjMatrix_det_sq e; rw [h] at h1; norm_num at h1

/-- The identity affine isometry lifts to the $3 \times 3$ identity matrix. -/
@[simp] theorem affineIsometryProjMatrix_refl :
    affineIsometryProjMatrix (AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) = 1 := by
  refine mat3_eq_of_mulVec_affineToProj (by ext j; fin_cases j <;>
    simp [affineIsometryProjMatrix_def, affineLiftMatrix_def])
    (by ext j; fin_cases j <;> simp [Matrix.one_apply]) fun p ↦ by simp

/-- Composition of affine isometries lifts to matrix multiplication. -/
theorem affineIsometryProjMatrix_trans
    (e₁ e₂ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    affineIsometryProjMatrix (e₁.trans e₂) =
      affineIsometryProjMatrix e₂ * affineIsometryProjMatrix e₁ := by
  refine mat3_eq_of_mulVec_affineToProj
    (by ext j; fin_cases j <;> simp [affineIsometryProjMatrix_def, affineLiftMatrix_def])
    (by ext j; fin_cases j <;> simp [affineIsometryProjMatrix_def, affineLiftMatrix_def,
      Matrix.mul_apply, Fin.sum_univ_three])
    fun p ↦ by rw [← mulVec_mulVec]; simp

/-- `affineIsometryProjMatrix e.symm` is the left inverse of `affineIsometryProjMatrix e`. -/
@[simp] theorem affineIsometryProjMatrix_symm_mul
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    affineIsometryProjMatrix e.symm * affineIsometryProjMatrix e = 1 := by
  rw [← affineIsometryProjMatrix_trans, AffineIsometryEquiv.self_trans_symm,
    affineIsometryProjMatrix_refl]

/-- `affineIsometryProjMatrix e.symm` is the right inverse of `affineIsometryProjMatrix e`. -/
@[simp] theorem affineIsometryProjMatrix_mul_symm
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    affineIsometryProjMatrix e * affineIsometryProjMatrix e.symm = 1 := by
  rw [← affineIsometryProjMatrix_trans, AffineIsometryEquiv.symm_trans_self,
    affineIsometryProjMatrix_refl]

/-- Pulling back a conic along `affineIsometryProjMatrix e` pulls back its affine locus by `e`. -/
theorem affineConicLocus_conj_affineIsometryProjMatrix
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    affineConicLocus ((affineIsometryProjMatrix e)ᵀ * M * affineIsometryProjMatrix e) =
      e ⁻¹' affineConicLocus M := by
  ext p; rw [mem_affineConicLocus_iff, ← isOnConic_mulVec,
    affineIsometryProjMatrix_mulVec_affineToProj, Set.mem_preimage, mem_affineConicLocus_iff]

/-- Image of an affine conic locus under an affine isometry equivalence `e`. -/
theorem image_affineConicLocus_affineIsometryEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    e '' affineConicLocus M = affineConicLocus
      ((affineIsometryProjMatrix e.symm)ᵀ * M * affineIsometryProjMatrix e.symm) := by
  rw [affineConicLocus_conj_affineIsometryProjMatrix]; ext p
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ by simpa [← hqp] using hq,
    fun hp ↦ ⟨e.symm p, hp, e.apply_symm_apply p⟩⟩

/-- Congruence by `affineIsometryProjMatrix e` preserves `conicPrincipalDet`. -/
@[simp] theorem conicPrincipalDet_conj_affineIsometryProjMatrix
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicPrincipalDet ((affineIsometryProjMatrix e)ᵀ * M * affineIsometryProjMatrix e) =
      conicPrincipalDet M := by
  have hdet : (Matrix.of ![![e.linearIsometryEquiv !₂[1, 0] 0, e.linearIsometryEquiv !₂[0, 1] 0],
      ![e.linearIsometryEquiv !₂[1, 0] 1, e.linearIsometryEquiv !₂[0, 1] 1]]).det ^ 2 = 1 := by
    simpa [affineIsometryProjMatrix_def] using affineIsometryProjMatrix_det_sq e
  rw [affineIsometryProjMatrix_def, conicPrincipalDet_conj_affineLiftMatrix, hdet, one_mul]

/-- Affine isometries preserve conic nondegeneracy. -/
theorem isNondegenerateConic_conj_affineIsometryProjMatrix_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsNondegenerateConic ((affineIsometryProjMatrix e)ᵀ * M * affineIsometryProjMatrix e) ↔
      IsNondegenerateConic M :=
  isNondegenerateConic_conj_iff (affineIsometryProjMatrix_det_ne_zero e)

/-- Affine isometries preserve ellipse classification. -/
theorem isConicEllipse_conj_affineIsometryProjMatrix_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConicEllipse ((affineIsometryProjMatrix e)ᵀ * M * affineIsometryProjMatrix e) ↔
      IsConicEllipse M := by
  rw [isConicEllipse_iff, isConicEllipse_iff,
    isNondegenerateConic_conj_affineIsometryProjMatrix_iff,
    conicPrincipalDet_conj_affineIsometryProjMatrix]

/-- Affine isometries preserve parabola classification. -/
theorem isConicParabola_conj_affineIsometryProjMatrix_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConicParabola ((affineIsometryProjMatrix e)ᵀ * M * affineIsometryProjMatrix e) ↔
      IsConicParabola M := by
  rw [isConicParabola_iff, isConicParabola_iff,
    isNondegenerateConic_conj_affineIsometryProjMatrix_iff,
    conicPrincipalDet_conj_affineIsometryProjMatrix]

/-- Affine isometries preserve hyperbola classification. -/
theorem isConicHyperbola_conj_affineIsometryProjMatrix_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConicHyperbola ((affineIsometryProjMatrix e)ᵀ * M * affineIsometryProjMatrix e) ↔
      IsConicHyperbola M := by
  rw [isConicHyperbola_iff, isConicHyperbola_iff,
    isNondegenerateConic_conj_affineIsometryProjMatrix_iff,
    conicPrincipalDet_conj_affineIsometryProjMatrix]

/-- Symmetric rank-one matrix `l lᵀ` representing the double line `l`. -/
def symmRankOneOfLine (l : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j ↦ l i * l j)

/-- Definitional unfolding of `symmRankOneOfLine`. -/
theorem symmRankOneOfLine_def (l : Fin 3 → ℝ) :
    symmRankOneOfLine l = Matrix.of (fun i j ↦ l i * l j) := by rfl

/-- Entry evaluation of `symmRankOneOfLine l`. -/
@[simp, grind =] theorem symmRankOneOfLine_apply (l : Fin 3 → ℝ) (i j : Fin 3) :
    symmRankOneOfLine l i j = l i * l j := by rfl

/-- `symmRankOneOfLine l` is always symmetric. -/
@[simp] theorem symmRankOneOfLine_isSymm (l : Fin 3 → ℝ) : (symmRankOneOfLine l).IsSymm := by
  ext i j; simp [mul_comm]

/-- `symmRankOneOfLine l` always has zero determinant. -/
@[simp] theorem symmRankOneOfLine_det (l : Fin 3 → ℝ) : (symmRankOneOfLine l).det = 0 := by
  rw [symmRankOneOfLine_def, det_fin_three]; simp only [Matrix.of_apply]; ring

/-- `symmRankOneOfLine l` always has zero principal determinant. -/
@[simp] theorem conicPrincipalDet_symmRankOneOfLine (l : Fin 3 → ℝ) :
    conicPrincipalDet (symmRankOneOfLine l) = 0 := by
  rw [conicPrincipalDet_def]; simp only [symmRankOneOfLine_apply]; ring

/-- No rank-one line conic is nondegenerate. -/
theorem not_isNondegenerateConic_symmRankOneOfLine (l : Fin 3 → ℝ) :
    ¬ IsNondegenerateConic (symmRankOneOfLine l) := fun h ↦ h.2 (symmRankOneOfLine_det l)

/-- Quadratic form of `symmRankOneOfLine l` equals `(dotProduct l p) ^ 2`. -/
@[simp, grind =] theorem dotProduct_symmRankOneOfLine_mulVec (l p : Fin 3 → ℝ) :
    dotProduct p ((symmRankOneOfLine l).mulVec p) = (dotProduct l p) ^ 2 := by
  simp only [mulVec, dotProduct, symmRankOneOfLine_apply, Fin.sum_univ_three]; ring

/-- Projective incidence on `symmRankOneOfLine l` is equivalent to `dotProduct l p = 0`. -/
theorem isOnConic_symmRankOneOfLine_iff (l p : Fin 3 → ℝ) :
    IsOnConic (symmRankOneOfLine l) p ↔ dotProduct l p = 0 := by
  rw [isOnConic_iff, dotProduct_symmRankOneOfLine_mulVec, sq_eq_zero_iff]

/-- The affine conic locus of `symmRankOneOfLine l` equals `homogLineLocus l`. -/
theorem affineConicLocus_symmRankOneOfLine (l : Fin 3 → ℝ) :
    affineConicLocus (symmRankOneOfLine l) = homogLineLocus l := by
  ext p; rw [mem_affineConicLocus_iff, isOnConic_symmRankOneOfLine_iff, mem_homogLineLocus_iff]

/-- Symmetric matrix `(l₁ l₂ᵀ + l₂ l₁ᵀ) / 2` representing the union of two lines `l₁` and `l₂`. -/
noncomputable def symmLinePair (l₁ l₂ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j ↦ (l₁ i * l₂ j + l₂ i * l₁ j) / 2)

/-- Definitional unfolding of `symmLinePair`. -/
theorem symmLinePair_def (l₁ l₂ : Fin 3 → ℝ) :
    symmLinePair l₁ l₂ = Matrix.of (fun i j ↦ (l₁ i * l₂ j + l₂ i * l₁ j) / 2) := by rfl

/-- Entry evaluation of `symmLinePair l₁ l₂`. -/
@[simp, grind =] theorem symmLinePair_apply (l₁ l₂ : Fin 3 → ℝ) (i j : Fin 3) :
    symmLinePair l₁ l₂ i j = (l₁ i * l₂ j + l₂ i * l₁ j) / 2 := by rfl

/-- `symmLinePair` is symmetric in `l₁` and `l₂`. -/
theorem symmLinePair_comm (l₁ l₂ : Fin 3 → ℝ) : symmLinePair l₁ l₂ = symmLinePair l₂ l₁ := by
  ext i j; simp [add_comm]

/-- A line paired with itself yields `symmRankOneOfLine l`. -/
@[simp] theorem symmLinePair_self (l : Fin 3 → ℝ) : symmLinePair l l = symmRankOneOfLine l := by
  ext i j; simp

/-- `symmLinePair l₁ l₂` is always symmetric. -/
@[simp] theorem symmLinePair_isSymm (l₁ l₂ : Fin 3 → ℝ) : (symmLinePair l₁ l₂).IsSymm := by
  ext i j; simp [mul_comm, add_comm]

/-- `symmLinePair l₁ l₂` always has zero determinant. -/
@[simp] theorem symmLinePair_det (l₁ l₂ : Fin 3 → ℝ) : (symmLinePair l₁ l₂).det = 0 := by
  rw [symmLinePair_def, det_fin_three]; simp only [Matrix.of_apply]; ring

/-- Principal determinant of `symmLinePair l₁ l₂` equals `((l₁ ⨯₃ l₂) 2) ^ 2 / 4`. -/
theorem conicPrincipalDet_symmLinePair (l₁ l₂ : Fin 3 → ℝ) :
    conicPrincipalDet (symmLinePair l₁ l₂) = ((l₁ ⨯₃ l₂) 2) ^ 2 / 4 := by
  rw [conicPrincipalDet_def]; simp only [symmLinePair_apply, cross_apply, Matrix.cons_val]; ring

/-- No line-pair conic is nondegenerate. -/
theorem not_isNondegenerateConic_symmLinePair (l₁ l₂ : Fin 3 → ℝ) :
    ¬ IsNondegenerateConic (symmLinePair l₁ l₂) := fun h ↦ h.2 (symmLinePair_det l₁ l₂)

/-- Quadratic form of `symmLinePair l₁ l₂` equals `(dotProduct l₁ p) * (dotProduct l₂ p)`. -/
@[simp, grind =] theorem dotProduct_symmLinePair_mulVec (l₁ l₂ p : Fin 3 → ℝ) :
    dotProduct p ((symmLinePair l₁ l₂).mulVec p) = dotProduct l₁ p * dotProduct l₂ p := by
  simp only [mulVec, dotProduct, symmLinePair_apply, Fin.sum_univ_three]; ring

/-- Projective incidence on `symmLinePair l₁ l₂` is equivalent to lying on `l₁` or `l₂`. -/
theorem isOnConic_symmLinePair_iff (l₁ l₂ p : Fin 3 → ℝ) :
    IsOnConic (symmLinePair l₁ l₂) p ↔ dotProduct l₁ p = 0 ∨ dotProduct l₂ p = 0 := by
  rw [isOnConic_iff, dotProduct_symmLinePair_mulVec, mul_eq_zero]

/-- The affine conic locus of `symmLinePair l₁ l₂` is `homogLineLocus l₁ ∪ homogLineLocus l₂`. -/
theorem affineConicLocus_symmLinePair (l₁ l₂ : Fin 3 → ℝ) :
    affineConicLocus (symmLinePair l₁ l₂) = homogLineLocus l₁ ∪ homogLineLocus l₂ := by
  ext p; simp only [mem_affineConicLocus_iff, isOnConic_symmLinePair_iff, Set.mem_union,
    mem_homogLineLocus_iff]

/-- Center of a central conic `M`, defined as `linePairInter (M 0) (M 1)`. -/
noncomputable def conicCenter (M : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  linePairInter (M 0) (M 1)

/-- Definitional unfolding of `conicCenter`. -/
theorem conicCenter_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicCenter M = linePairInter (M 0) (M 1) := by rfl

/-- First coordinate of `conicCenter M`. -/
@[simp, grind =] theorem conicCenter_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicCenter M 0 = (M 0 2 * M 1 1 - M 0 1 * M 1 2) / conicPrincipalDet M := by
  rw [conicCenter_def, linePairInter_zero, conicPrincipalDet_def]
  simp only [cross_apply, Matrix.cons_val]; rw [← neg_div_neg_eq]; congr 1 <;> ring

/-- Second coordinate of `conicCenter M`. -/
@[simp, grind =] theorem conicCenter_one (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicCenter M 1 = (M 0 0 * M 1 2 - M 0 2 * M 1 0) / conicPrincipalDet M := by
  rw [conicCenter_def, linePairInter_one, conicPrincipalDet_def]
  simp only [cross_apply, Matrix.cons_val]; rw [← neg_div_neg_eq]; congr 1 <;> ring

/-- Nonzero scaling of `M` leaves `conicCenter M` unchanged. -/
theorem conicCenter_smul {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicCenter (c • M) = conicCenter M := by
  rw [conicCenter_def, conicCenter_def]
  exact (linePairInter_smul_left hc (M 0) (c • M 1)).trans (linePairInter_smul_right hc _ _)

/-- Closed-form center of `conicMatrixOfQuad A B C D E F`. -/
theorem conicCenter_conicMatrixOfQuad (A B C D E F : ℝ) :
    conicCenter (conicMatrixOfQuad A B C D E F) =
      !₂[(B * E - 2 * C * D) / (4 * A * C - B ^ 2),
         (B * D - 2 * A * E) / (4 * A * C - B ^ 2)] := by
  refine fin2_ext ?_ ?_
  · rw [conicCenter_zero, conicPrincipalDet_conicMatrixOfQuad, conicMatrixOfQuad_def]
    simp only [Matrix.of_apply, Matrix.cons_val]
    rw [show (B ^ 2 - 4 * A * C) / 4 = -((4 * A * C - B ^ 2) / 4) by ring,
      div_neg, div_div_eq_mul_div, ← neg_div]; congr 1; ring
  · rw [conicCenter_one, conicPrincipalDet_conicMatrixOfQuad, conicMatrixOfQuad_def]
    simp only [Matrix.of_apply, Matrix.cons_val]
    rw [show (B ^ 2 - 4 * A * C) / 4 = -((4 * A * C - B ^ 2) / 4) by ring,
      div_neg, div_div_eq_mul_div, ← neg_div]; congr 1; ring

/-- When `conicPrincipalDet M ≠ 0`, `M.mulVec (affineToProj (conicCenter M))` vanishes in its
first two coordinates. -/
theorem mulVec_affineToProj_conicCenter {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : conicPrincipalDet M ≠ 0) :
    (M.mulVec (affineToProj (conicCenter M))) 0 = 0 ∧
      (M.mulVec (affineToProj (conicCenter M))) 1 = 0 := by
  have hcross : (M 0 ⨯₃ M 1) 2 ≠ 0 := by
    simpa [cross_apply, conicPrincipalDet_def, neg_eq_zero] using neg_ne_zero.mpr hM
  exact ⟨linePairInter_mem_left hcross, linePairInter_mem_right hcross⟩

/-- Point reflection across `conicCenter M` preserves the quadratic form of symmetric `M`. -/
theorem dotProduct_pointReflection_conicCenter {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hM : conicPrincipalDet M ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (affineToProj (Equiv.pointReflection (conicCenter M) p))
        (M.mulVec (affineToProj (Equiv.pointReflection (conicCenter M) p))) =
      dotProduct (affineToProj p) (M.mulVec (affineToProj p)) := by
  let c := conicCenter M
  have hproj : affineToProj (Equiv.pointReflection c p) =
      (2 : ℝ) • affineToProj c - affineToProj p := by
    ext i; fin_cases i <;> simp [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add] <;> ring
  obtain ⟨hc0, hc1⟩ := mulVec_affineToProj_conicCenter hM
  have hcp : dotProduct (affineToProj c - affineToProj p) (M.mulVec (affineToProj c)) = 0 := by
    rw [dotProduct, Fin.sum_univ_three]
    simp only [Pi.sub_apply, affineToProj_two, sub_self, zero_mul, add_zero]
    rw [show (M.mulVec (affineToProj c)) 0 = 0 from hc0,
      show (M.mulVec (affineToProj c)) 1 = 0 from hc1]; ring
  have hsym_cp : dotProduct (affineToProj p) (M.mulVec (affineToProj c)) =
      dotProduct (affineToProj c) (M.mulVec (affineToProj p)) := by
    conv_lhs => rw [dotProduct_mulVec, ← hMsym.eq, vecMul_transpose, dotProduct_comm]
  have hc_p : dotProduct (affineToProj c) (M.mulVec (affineToProj c)) =
      dotProduct (affineToProj p) (M.mulVec (affineToProj c)) := by
    rw [← sub_eq_zero, ← sub_dotProduct]; exact hcp
  rw [hproj]; simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsym_cp]; linear_combination 4 * hc_p + 4 * hsym_cp

/-- Central symmetry of `affineConicLocus M` under `Equiv.pointReflection (conicCenter M)`. -/
theorem pointReflection_conicCenter_mem_affineConicLocus_iff {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hM : conicPrincipalDet M ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    Equiv.pointReflection (conicCenter M) p ∈ affineConicLocus M ↔ p ∈ affineConicLocus M := by
  rw [mem_affineConicLocus_iff, mem_affineConicLocus_iff, isOnConic_iff, isOnConic_iff,
    dotProduct_pointReflection_conicCenter hMsym hM p]

/-- Under an affine isometry `e`, `conicCenter` pulls back via `e.symm`. -/
theorem conicCenter_conj_affineIsometryProjMatrix {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : conicPrincipalDet M ≠ 0)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    conicCenter ((affineIsometryProjMatrix e)ᵀ * M * affineIsometryProjMatrix e) =
      e.symm (conicCenter M) := by
  let A := affineIsometryProjMatrix e
  have hM' : conicPrincipalDet (Aᵀ * M * A) ≠ 0 := by simpa [A] using hM
  have hcross' : ((Aᵀ * M * A) 0 ⨯₃ (Aᵀ * M * A) 1) 2 ≠ 0 := by
    simpa [cross_apply, conicPrincipalDet_def, neg_eq_zero] using neg_ne_zero.mpr hM'
  obtain ⟨hc0, hc1⟩ := mulVec_affineToProj_conicCenter hM
  have hmul : (Aᵀ * M * A).mulVec (affineToProj (e.symm (conicCenter M))) =
      Aᵀ.mulVec (M.mulVec (affineToProj (conicCenter M))) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      affineIsometryProjMatrix_mulVec_affineToProj, e.apply_symm_apply]
  have hrow2 : ∀ j : Fin 3, Aᵀ j 2 = if j = 2 then 1 else 0 := fun j ↦ by
    fin_cases j <;> simp [A, affineIsometryProjMatrix_def, affineLiftMatrix_def]
  have hmem0 : e.symm (conicCenter M) ∈ homogLineLocus ((Aᵀ * M * A) 0) := by
    rw [mem_homogLineLocus_iff]
    change ((Aᵀ * M * A).mulVec (affineToProj (e.symm (conicCenter M)))) 0 = 0
    rw [hmul, mulVec, dotProduct, Fin.sum_univ_three, hrow2, hc0, hc1]; simp
  have hmem1 : e.symm (conicCenter M) ∈ homogLineLocus ((Aᵀ * M * A) 1) := by
    rw [mem_homogLineLocus_iff]
    change ((Aᵀ * M * A).mulVec (affineToProj (e.symm (conicCenter M)))) 1 = 0
    rw [hmul, mulVec, dotProduct, Fin.sum_univ_three, hrow2, hc0, hc1]; simp
  exact (eq_linePairInter_of_mem hcross' hmem0 hmem1).symm

end AffineConics

/-! ### Polarity, Tangency, and Dual Conics -/

section PolarityAndDuality

/-- Polar covector `M.mulVec p` of a homogeneous point `p : Fin 3 → ℝ` with respect to `M`. -/
def conicPolar (M : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ := M.mulVec p

/-- Definitional unfolding of `conicPolar`. -/
theorem conicPolar_def (M : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    conicPolar M p = M.mulVec p := by rfl

/-- `conicPolar` is linear in the point vector (scalar multiplication). -/
@[simp] theorem conicPolar_smul (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (p : Fin 3 → ℝ) :
    conicPolar M (c • p) = c • conicPolar M p := by rw [conicPolar_def, conicPolar_def, mulVec_smul]

/-- `conicPolar` is linear in the point vector (addition). -/
@[simp] theorem conicPolar_add (M : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3 → ℝ) :
    conicPolar M (p + q) = conicPolar M p + conicPolar M q := by
  rw [conicPolar_def, conicPolar_def, conicPolar_def, mulVec_add]

/-- `conicPolar` scales linearly in the conic matrix. -/
@[simp] theorem conicPolar_smul_matrix (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    conicPolar (c • M) p = c • conicPolar M p := by rw [conicPolar_def, conicPolar_def, smul_mulVec]

/-- `conicPolar` at the zero vector vanishes. -/
@[simp] theorem conicPolar_zero (M : Matrix (Fin 3) (Fin 3) ℝ) : conicPolar M 0 = 0 := by
  rw [conicPolar_def, mulVec_zero]

/-- Polar reciprocity for symmetric conic matrices. -/
theorem dotProduct_conicPolar_comm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (p q : Fin 3 → ℝ) : dotProduct q (conicPolar M p) = dotProduct p (conicPolar M q) := by
  rw [conicPolar_def, conicPolar_def]
  conv_lhs => rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm]

/-- La Hire polar reciprocity: `q` lies on the polar of `p` iff `p` lies on the polar of `q`. -/
theorem mem_homogLineLocus_conicPolar_comm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ homogLineLocus (conicPolar M (affineToProj p)) ↔
      p ∈ homogLineLocus (conicPolar M (affineToProj q)) := by
  rw [mem_homogLineLocus_iff, mem_homogLineLocus_iff, dotProduct_comm (conicPolar M _),
    dotProduct_conicPolar_comm hM, dotProduct_comm]

/-- A point `p` lies on its own polar line iff `p ∈ affineConicLocus M`. -/
theorem mem_homogLineLocus_conicPolar_self_iff (M : Matrix (Fin 3) (Fin 3) ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ homogLineLocus (conicPolar M (affineToProj p)) ↔ p ∈ affineConicLocus M := by
  rw [mem_homogLineLocus_iff, mem_affineConicLocus_iff, isOnConic_iff, conicPolar_def,
    dotProduct_comm]

/-- Applying `conicPolar M` to `M.adjugate.mulVec l` recovers `M.det • l`. -/
theorem conicPolar_adjugate_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3 → ℝ) :
    conicPolar M (M.adjugate.mulVec l) = M.det • l := by
  rw [conicPolar_def, mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec]

/-- For nondegenerate `M`, `conicPolar M p` is tangent to `M` iff `p` lies on `M`. -/
theorem isTangentToConic_conicPolar_iff {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsNondegenerateConic M) (p : Fin 3 → ℝ) :
    IsTangentToConic M (conicPolar M p) ↔ IsOnConic M p := by
  rw [isTangentToConic_iff, isOnConic_iff, conicPolar_def, mulVec_mulVec, Matrix.adjugate_mul,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm (M.mulVec p) p,
    mul_eq_zero, or_iff_right hM.2]

/-- At `p ∈ affineConicLocus M` of nondegenerate `M`, `conicPolar M (affineToProj p)` is not the
line at infinity. -/
theorem conicPolar_dir_ne_zero_of_mem {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsNondegenerateConic M) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ affineConicLocus M) :
    conicPolar M (affineToProj p) 0 ≠ 0 ∨ conicPolar M (affineToProj p) 1 ≠ 0 := by
  by_contra h; push Not at h
  have h2 : conicPolar M (affineToProj p) 2 = 0 := by
    have hself := (mem_homogLineLocus_conicPolar_self_iff M p).mpr hp
    rw [mem_homogLineLocus_iff_coords, h.1, h.2] at hself; simpa using hself
  have hl0 : M.mulVec (affineToProj p) = 0 := by ext i; fin_cases i; exacts [h.1, h.2, h2]
  have hp0 : affineToProj p = 0 := by
    have hmul := congrArg M⁻¹.mulVec hl0
    rwa [mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.2), one_mulVec,
      mulVec_zero] at hmul
  exact affineToProj_ne_zero p hp0

/-- For nondegenerate `M` and `p ∈ affineConicLocus M`, the polar tangent meets
`affineConicLocus M` uniquely at `p`. -/
theorem homogLineLocus_conicPolar_inter_affineConicLocus {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsNondegenerateConic M) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ affineConicLocus M) :
    homogLineLocus (conicPolar M (affineToProj p)) ∩ affineConicLocus M = {p} := by
  ext q; refine ⟨fun ⟨hlq, hq⟩ ↦ ?_, fun hqp ↦ ?_⟩
  · let P := affineToProj p; let Q := affineToProj q; let u := M.mulVec P; let v := M.mulVec Q
    have hPP : dotProduct P u = 0 := isOnConic_iff.mp (mem_affineConicLocus_iff.mp hp)
    have hQQ : dotProduct Q v = 0 := isOnConic_iff.mp (mem_affineConicLocus_iff.mp hq)
    have hQP : dotProduct Q u = 0 := by
      simpa [u, conicPolar_def, dotProduct_comm] using mem_homogLineLocus_iff.mp hlq
    have hPQ : dotProduct P v = 0 := by
      simpa [u, v, conicPolar_def] using (dotProduct_conicPolar_comm hM.1 P Q).symm.trans hQP
    let w := u ⨯₃ v
    have hPw : P ⨯₃ w = 0 := by
      rw [show w = u ⨯₃ v by rfl, cross_cross_eq_smul_sub_smul', hPQ, zero_smul,
        dotProduct_comm u P, hPP, zero_smul, sub_zero]
    have hQw : Q ⨯₃ w = 0 := by
      rw [show w = u ⨯₃ v by rfl, cross_cross_eq_smul_sub_smul', hQQ, zero_smul,
        dotProduct_comm u Q, hQP, zero_smul, sub_zero]
    have hwP := eq_of_affineToProj_cross_eq_zero hPw
    have hwQ := eq_of_affineToProj_cross_eq_zero hQw
    by_cases hw2 : w 2 = 0
    · have hw0 : w = 0 := by rw [hwP, hw2, zero_smul]
      have hadj : M.adjugate.mulVec (P ⨯₃ Q) = 0 := by
        rw [← hM.1.adjugate.eq, ← crossProduct_mulVec M P Q]; exact hw0
      have hdetPQ : M.det • (P ⨯₃ Q) = 0 := by
        calc M.det • (P ⨯₃ Q) = (M * M.adjugate).mulVec (P ⨯₃ Q) := by
              rw [Matrix.mul_adjugate, smul_mulVec, one_mulVec]
          _ = M.mulVec (M.adjugate.mulVec (P ⨯₃ Q)) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hadj, mulVec_zero]
      have hPQ0 := (smul_eq_zero.mp hdetPQ).resolve_left hM.2
      exact affineToProj_injective (by simpa [Q] using eq_of_affineToProj_cross_eq_zero hPQ0)
    · exact (affineToProj_injective
        (smul_right_injective (Fin 3 → ℝ) hw2 (hwP.symm.trans hwQ))).symm
  · rw [Set.mem_singleton_iff] at hqp; subst hqp
    exact ⟨(mem_homogLineLocus_conicPolar_self_iff M q).mpr hp, hp⟩

/-- For nondegenerate `M` and `p ∈ affineConicLocus M`, a nonzero line `l` through `p` is tangent
to `M` iff `l = c • conicPolar M (affineToProj p)` for some `c ≠ 0`. -/
theorem isTangentToConic_iff_eq_smul_conicPolar {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsNondegenerateConic M) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ affineConicLocus M) {l : Fin 3 → ℝ} (hl0 : l ≠ 0) (hpl : p ∈ homogLineLocus l) :
    IsTangentToConic M l ↔ ∃ c : ℝ, c ≠ 0 ∧ l = c • conicPolar M (affineToProj p) := by
  constructor
  · intro htan
    let P := affineToProj p; let q := M.adjugate.mulVec l
    let u := conicPolar M P; let v := M.mulVec q
    have hv_eq : v = M.det • l := conicPolar_adjugate_mulVec M l
    have huP : dotProduct P u = 0 := isOnConic_iff.mp (mem_affineConicLocus_iff.mp hp)
    have hPl : dotProduct P l = 0 := by simpa [dotProduct_comm] using mem_homogLineLocus_iff.mp hpl
    have hvP : dotProduct P v = 0 := by rw [hv_eq, dotProduct_smul, smul_eq_mul, hPl, mul_zero]
    have huq : dotProduct q u = 0 := by
      rw [show u = conicPolar M P by rfl, dotProduct_conicPolar_comm hM.1, conicPolar_def,
        ← show v = M.mulVec q by rfl, hv_eq, dotProduct_smul, smul_eq_mul, hPl, mul_zero]
    have hvq : dotProduct q v = 0 := by
      rw [hv_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm,
        show dotProduct l q = dotProduct l (M.adjugate.mulVec l) by rfl,
        isTangentToConic_iff.mp htan, mul_zero]
    have huv0 : u ⨯₃ v = 0 := by
      by_contra huv
      have hPu : P ⨯₃ (u ⨯₃ v) = 0 := by
        rw [cross_cross_eq_smul_sub_smul', hvP, zero_smul, dotProduct_comm u P, huP, zero_smul,
          sub_zero]
      have hqu : q ⨯₃ (u ⨯₃ v) = 0 := by
        rw [cross_cross_eq_smul_sub_smul', hvq, zero_smul, dotProduct_comm u q, huq, zero_smul,
          sub_zero]
      have hwP := eq_of_affineToProj_cross_eq_zero hPu
      have hw2 : (u ⨯₃ v) 2 ≠ 0 := fun h0 ↦ huv (by rw [hwP, h0, zero_smul])
      have hqP : q ⨯₃ P = 0 := (smul_eq_zero.mp (by
        simpa [map_smul] using (congrArg (q ⨯₃ ·) hwP).symm.trans hqu)).resolve_left hw2
      have hq_smul : q = q 2 • P :=
        eq_of_affineToProj_cross_eq_zero (by rw [← cross_anticomm, hqP, neg_zero])
      have hv_smul : v = q 2 • u := by
        change M.mulVec q = q 2 • conicPolar M P
        conv_lhs => rw [hq_smul]
        rw [mulVec_smul]; rfl
      exact huv (by rw [hv_smul, map_smul, cross_self, smul_zero])
    obtain ⟨c, hc⟩ := exists_smul_eq_of_crossProduct_eq_zero (conicPolar_dir_ne_zero_of_mem hM hp)
      huv0
    have hl_eq : l = (c / M.det) • u := by
      calc l = (M.det⁻¹ * M.det) • l := by rw [inv_mul_cancel₀ hM.2, one_smul]
        _ = M.det⁻¹ • v := by rw [← smul_smul, ← hv_eq]
        _ = (c / M.det) • u := by rw [hc, smul_smul, div_eq_inv_mul, mul_comm]
    exact ⟨c / M.det, fun h0 ↦ hl0 (by rw [hl_eq, h0, zero_smul]), hl_eq⟩
  · rintro ⟨c, hc, rfl⟩
    rw [isTangentToConic_smul_iff hc, isTangentToConic_conicPolar_iff hM]
    exact mem_affineConicLocus_iff.mp hp

/-- Dual conic matrix of `M` with respect to polarity `G`, defined as `G * M.adjugate * G`. -/
def conicDualWrt (G M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := G * M.adjugate * G

/-- Definitional unfolding of `conicDualWrt`. -/
theorem conicDualWrt_def (G M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicDualWrt G M = G * M.adjugate * G := by rfl

/-- Duality with respect to the identity polarity matrix equals `M.adjugate`. -/
@[simp] theorem conicDualWrt_one_left (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicDualWrt 1 M = M.adjugate := by simp [conicDualWrt_def]

/-- Scaling the polarity matrix `G` by `c` scales `conicDualWrt G M` by `c ^ 2`. -/
theorem conicDualWrt_smul_left (c : ℝ) (G M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicDualWrt (c • G) M = c ^ 2 • conicDualWrt G M := by
  rw [conicDualWrt_def, conicDualWrt_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, sq]

/-- Scaling `M` by `c` scales `conicDualWrt G M` by `c ^ 2`. -/
theorem conicDualWrt_smul_right (c : ℝ) (G M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicDualWrt G (c • M) = c ^ 2 • conicDualWrt G M := by
  rw [conicDualWrt_def, conicDualWrt_def, Matrix.adjugate_smul, Fintype.card_fin]; simp [sq]

/-- Symmetry of `conicDualWrt G M` when `G` and `M` are symmetric. -/
theorem conicDualWrt_isSymm {G M : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsSymm) (hM : M.IsSymm) :
    (conicDualWrt G M).IsSymm := by
  rw [conicDualWrt_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hG.eq,
    hM.adjugate.eq, Matrix.mul_assoc]

/-- Determinant formula for `conicDualWrt G M`. -/
theorem conicDualWrt_det (G M : Matrix (Fin 3) (Fin 3) ℝ) :
    (conicDualWrt G M).det = (M.det * G.det) ^ 2 := by
  rw [conicDualWrt_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin]; ring

/-- Nondegeneracy of `conicDualWrt G M` when `G.det ≠ 0` and `M.det ≠ 0`. -/
theorem conicDualWrt_det_ne_zero {G M : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.det ≠ 0)
    (hM : M.det ≠ 0) : (conicDualWrt G M).det ≠ 0 := by
  rw [conicDualWrt_det]; exact pow_ne_zero 2 (mul_ne_zero hM hG)

/-- Nondegeneracy of `conicDualWrt G M` for nondegenerate symmetric `G` and `M`. -/
theorem isNondegenerateConic_conicDualWrt {G M : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : IsNondegenerateConic G) (hM : IsNondegenerateConic M) :
    IsNondegenerateConic (conicDualWrt G M) :=
  ⟨conicDualWrt_isSymm hG.1 hM.1, conicDualWrt_det_ne_zero hG.2 hM.2⟩

/-- Point incidence on `conicDualWrt G M` is equivalent to tangency of `conicPolar G q` to `M`. -/
theorem isOnConic_conicDualWrt_iff {G M : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsSymm)
    (q : Fin 3 → ℝ) : IsOnConic (conicDualWrt G M) q ↔ IsTangentToConic M (conicPolar G q) := by
  rw [isTangentToConic_iff_isOnConic_adjugate, conicPolar_def, isOnConic_mulVec, hG.eq,
    conicDualWrt_def]

/-- Affine incidence on `conicDualWrt G M` iff `conicPolar G (affineToProj p)` is tangent to `M`. -/
theorem mem_affineConicLocus_conicDualWrt_iff {G M : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsSymm)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ affineConicLocus (conicDualWrt G M) ↔
      IsTangentToConic M (conicPolar G (affineToProj p)) := by
  rw [mem_affineConicLocus_iff, isOnConic_conicDualWrt_iff hG]

/-- Involution law: applying `conicDualWrt G` twice scales `M` by `M.det * G.det ^ 2`. -/
theorem conicDualWrt_conicDualWrt (G M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicDualWrt G (conicDualWrt G M) = (M.det * G.det ^ 2) • M := by
  rw [conicDualWrt_def, conicDualWrt_def, adjugate_mul_distrib, adjugate_mul_distrib,
    adjugate_adjugate' M, Fintype.card_fin]
  simp only [Nat.reduceSub, pow_one, Matrix.mul_smul, Matrix.smul_mul]
  calc M.det • (G * (G.adjugate * (M * G.adjugate)) * G)
      = M.det • ((G * G.adjugate) * M * (G.adjugate * G)) := by simp only [Matrix.mul_assoc]
    _ = M.det • ((G.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * M *
          (G.det • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
          rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
    _ = (M.det * G.det ^ 2) • M := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
          ring_nf

end PolarityAndDuality

/-! ### Concrete Witnesses -/

section Witnesses

/-- Unit circle `x^2 + y^2 - 1 = 0`: ellipse classification, center `(0, 0)`, on-conic and
off-conic points, tangent polar line at `(1, 0)`, and non-tangent line witness. -/
private theorem unitCircle_conic_witness :
    let M := conicMatrixOfQuad 1 0 1 0 0 (-1)
    IsConicEllipse M ∧ conicCenter M = !₂[0, 0] ∧
      !₂[1, 0] ∈ affineConicLocus M ∧ !₂[0, 1] ∈ affineConicLocus M ∧
      !₂[0, 0] ∉ affineConicLocus M ∧ !₂[2, 0] ∉ affineConicLocus M ∧
      IsTangentToConic M (conicPolar M (affineToProj !₂[1, 0])) ∧
      ¬ IsTangentToConic M ![1, 0, 0] := by
  intro M
  have hnd : IsNondegenerateConic M := ⟨conicMatrixOfQuad_isSymm _ _ _ _ _ _, by
    rw [show M = conicMatrixOfQuad 1 0 1 0 0 (-1) by rfl, conicMatrixOfQuad_det]; norm_num⟩
  have hp1 : !₂[1, 0] ∈ affineConicLocus M := by
    rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num
  refine ⟨⟨hnd, by rw [show M = conicMatrixOfQuad 1 0 1 0 0 (-1) by rfl,
      conicPrincipalDet_conicMatrixOfQuad]; norm_num⟩,
    fin2_ext (by rw [show M = conicMatrixOfQuad 1 0 1 0 0 (-1) by rfl,
        conicCenter_conicMatrixOfQuad]; simp)
      (by rw [show M = conicMatrixOfQuad 1 0 1 0 0 (-1) by rfl,
        conicCenter_conicMatrixOfQuad]; simp),
    hp1, by rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num,
    by rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num,
    by rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num,
    (isTangentToConic_conicPolar_iff hnd _).mpr (mem_affineConicLocus_iff.mp hp1), ?_⟩
  rw [isTangentToConic_iff, show M = conicMatrixOfQuad 1 0 1 0 0 (-1) by rfl,
    conicMatrixOfQuad_def, adjugate_fin_three]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]; norm_num

/-- Standard parabola `x^2 - y = 0`: parabola classification, on-conic and off-conic points,
tangent polar line at `(1, 1)`, and non-tangent line witness (`x = 0`). -/
private theorem standardParabola_conic_witness :
    let M := conicMatrixOfQuad 1 0 0 0 (-1) 0
    IsConicParabola M ∧ !₂[0, 0] ∈ affineConicLocus M ∧ !₂[1, 1] ∈ affineConicLocus M ∧
      !₂[0, 1] ∉ affineConicLocus M ∧ !₂[1, 2] ∉ affineConicLocus M ∧
      IsTangentToConic M (conicPolar M (affineToProj !₂[1, 1])) ∧
      ¬ IsTangentToConic M ![1, 0, 0] := by
  intro M
  have hnd : IsNondegenerateConic M := ⟨conicMatrixOfQuad_isSymm _ _ _ _ _ _, by
    rw [show M = conicMatrixOfQuad 1 0 0 0 (-1) 0 by rfl, conicMatrixOfQuad_det]; norm_num⟩
  have hp2 : !₂[1, 1] ∈ affineConicLocus M := by
    rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num
  refine ⟨⟨hnd, by rw [show M = conicMatrixOfQuad 1 0 0 0 (-1) 0 by rfl,
      conicPrincipalDet_conicMatrixOfQuad]; norm_num⟩,
    by rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num, hp2,
    by rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num,
    by rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num,
    (isTangentToConic_conicPolar_iff hnd _).mpr (mem_affineConicLocus_iff.mp hp2), ?_⟩
  rw [isTangentToConic_iff, show M = conicMatrixOfQuad 1 0 0 0 (-1) 0 by rfl,
    conicMatrixOfQuad_def, adjugate_fin_three]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]; norm_num

/-- Unit hyperbola `x^2 - y^2 - 1 = 0`: hyperbola classification, center `(0, 0)`, on-conic and
off-conic points, tangent polar line at `(1, 0)`, and non-tangent line witness. -/
private theorem unitHyperbola_conic_witness :
    let M := conicMatrixOfQuad 1 0 (-1) 0 0 (-1)
    IsConicHyperbola M ∧ conicCenter M = !₂[0, 0] ∧
      !₂[1, 0] ∈ affineConicLocus M ∧ !₂[-1, 0] ∈ affineConicLocus M ∧
      !₂[0, 0] ∉ affineConicLocus M ∧ !₂[0, 1] ∉ affineConicLocus M ∧
      IsTangentToConic M (conicPolar M (affineToProj !₂[1, 0])) ∧
      ¬ IsTangentToConic M ![0, 1, 0] := by
  intro M
  have hnd : IsNondegenerateConic M := ⟨conicMatrixOfQuad_isSymm _ _ _ _ _ _, by
    rw [show M = conicMatrixOfQuad 1 0 (-1) 0 0 (-1) by rfl, conicMatrixOfQuad_det]; norm_num⟩
  have hp1 : !₂[1, 0] ∈ affineConicLocus M := by
    rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num
  refine ⟨⟨hnd, by rw [show M = conicMatrixOfQuad 1 0 (-1) 0 0 (-1) by rfl,
      conicPrincipalDet_conicMatrixOfQuad]; norm_num⟩,
    fin2_ext (by rw [show M = conicMatrixOfQuad 1 0 (-1) 0 0 (-1) by rfl,
      conicCenter_conicMatrixOfQuad]; simp)
      (by rw [show M = conicMatrixOfQuad 1 0 (-1) 0 0 (-1) by rfl,
      conicCenter_conicMatrixOfQuad]; simp),
    hp1, by rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num,
    by rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num,
    by rw [mem_affineConicLocus_conicMatrixOfQuad_iff]; norm_num,
    (isTangentToConic_conicPolar_iff hnd _).mpr (mem_affineConicLocus_iff.mp hp1), ?_⟩
  rw [isTangentToConic_iff, show M = conicMatrixOfQuad 1 0 (-1) 0 0 (-1) by rfl,
    conicMatrixOfQuad_def, adjugate_fin_three]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]; norm_num

/-- Degenerate line pair `x * y = 0`: positive `conicPrincipalDet` does not make a degenerate
line pair a hyperbola, and `!₂[0, 0]` lies on the locus while `!₂[1, 1]` does not. -/
private theorem degenerateLinePair_conic_witness :
    let M := symmLinePair ![1, 0, 0] ![0, 1, 0]
    conicPrincipalDet M > 0 ∧ ¬ IsNondegenerateConic M ∧ ¬ IsConicHyperbola M ∧
      !₂[0, 0] ∈ affineConicLocus M ∧ !₂[1, 1] ∉ affineConicLocus M := by
  intro M
  refine ⟨by rw [show M = symmLinePair ![1, 0, 0] ![0, 1, 0] by rfl,
      conicPrincipalDet_symmLinePair]; simp [cross_apply],
    not_isNondegenerateConic_symmLinePair _ _,
    fun h ↦ not_isNondegenerateConic_symmLinePair _ _ h.1, ?_, ?_⟩
  · rw [affineConicLocus_symmLinePair]; left; rw [mem_homogLineLocus_iff_coords]; norm_num
  · rw [affineConicLocus_symmLinePair]
    rintro (h | h) <;> (rw [mem_homogLineLocus_iff_coords] at h; norm_num at h)

/-- Homogeneous line intersection and perpendicular bisector witness. -/
private theorem homogLine_inter_perpBisector_witness :
    linePairInter ![1, 0, -1] ![0, 1, -2] = !₂[1, 2] ∧
      !₂[1, 2] ∈ homogLineLocus ![1, 0, -1] ∩ homogLineLocus ![0, 1, -2] ∧
      !₂[1, 3] ∈ homogLineLocus (homogLinePerpBisector !₂[0, 0] !₂[2, 0]) ∧
      !₂[0, 0] ∉ homogLineLocus (homogLinePerpBisector !₂[0, 0] !₂[2, 0]) := by
  refine ⟨fin2_ext (by simp [cross_apply]) (by simp [cross_apply]),
    ⟨by rw [mem_homogLineLocus_iff_coords]; norm_num,
     by rw [mem_homogLineLocus_iff_coords]; norm_num⟩, ?_, ?_⟩
  · rw [mem_homogLineLocus_iff_coords]; simp; norm_num
  · rw [mem_homogLineLocus_iff_coords]; simp

end Witnesses

end PaperLib.EuclideanGeometry
