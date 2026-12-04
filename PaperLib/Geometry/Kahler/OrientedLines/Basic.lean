module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Oriented Affine Lines in Euclidean 3-Space

Differential-geometric infrastructure for the space $\mathbb{L} \cong TS^2$ of oriented affine
lines in Euclidean $3$-space $\mathbb{R}^3$, equipped with its canonical Guilfoyle–Klingenberg
neutral Kähler structure $(\mathbb{G}, \mathbb{J}, \omega)$ invariant under the Euclidean
rigid-motion group $SE(3)$.

An oriented affine line $L \subset \mathbb{R}^3$ is uniquely determined by its unit direction vector
$u \in S^2 \subset \mathbb{R}^3$ and its closest-point vector $p \in u^\perp \subset \mathbb{R}^3$
to the origin, yielding the global identification $\mathbb{L} \cong TS^2$. Stereographic
projection from the south pole $u = (0, 0, -1)$ endows the open dense chart
$\mathbb{L}_+ = \{ L \in \mathbb{L} \mid u_3 \neq -1 \}$ with complex coordinates
$(\xi, \eta) \in \mathbb{C} \times \mathbb{C}$ corresponding to the tangent vector
$\eta\,\partial_\xi + \bar{\eta}\,\partial_{\bar{\xi}} \in T_\xi S^2$. In these holomorphic
coordinates, the canonical $SE(3)$-invariant neutral Kähler metric $\mathbb{G}$, complex structure
$\mathbb{J}$, and symplectic Kähler form $\omega$ take explicit rational-algebraic form of
signature $(2, 2)$.

## Main definitions

* `PaperLib.Geometry.OrientedLines.OrientedLine3`: canonical global carrier for oriented affine
  lines in $\mathbb{R}^3$ as pairs `(direction, basePoint)` in $TS^2$.
* `PaperLib.Geometry.OrientedLines.OrientedLine3.pointAt`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.lineSet`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.reverse`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.ofPointDirection`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.translate`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.zAxis`: affine parametrization $r \mapsto p + r u$,
  underlying line set, orientation reversal, point-direction constructor, translation, and the
  $x^3$-axis.
* `PaperLib.Geometry.OrientedLines.OrientedLine3.ofHolomorphicCoords`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.toHolomorphicCoords`: stereographic holomorphic
  coordinate chart $(\xi, \eta) \in \mathbb{C} \times \mathbb{C}$.
* `PaperLib.Geometry.OrientedLines.OrientedLine3.complexStruct`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.neutralMetric`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.symplecticForm`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.stdNeutralFrame`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.rotX3Coords`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.rotX3`: neutral Kähler structure
  $(\mathbb{G}, \mathbb{J}, \omega)$, signature $(2, 2)$ frame, and $x^3$-rotational symmetry.

## Main results

* `PaperLib.Geometry.OrientedLines.OrientedLine3.norm_sq_pointAt`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.norm_pointAt_eq_norm_basePoint_iff`: Pythagorean
  norm-squared identity and unique closest-point property at $r = 0$.
* `PaperLib.Geometry.OrientedLines.OrientedLine3.toHolomorphicCoords_ofHolomorphicCoords`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.ofHolomorphicCoords_toHolomorphicCoords`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.norm_sq_basePoint_ofHolomorphicCoords`: mutual
  inverse identities away from the south pole and $\|p(\xi, \eta)\|^2 = 4|\eta|^2/(1 + |\xi|^2)^2$.
* `PaperLib.Geometry.OrientedLines.OrientedLine3.neutralMetric_complexStruct`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.symplecticForm_comm`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.neutralMetric_stdNeutralFrame`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.neutralMetric_rotX3Coords`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.symplecticForm_rotX3Coords`,
  `PaperLib.Geometry.OrientedLines.OrientedLine3.norm_sq_basePoint_rotX3Coords`: neutral Kähler
  compatibility, signature $(2, 2)$ pseudo-orthonormal frame, and $x^3$-rotational invariance.

## References

* B. Guilfoyle and W. Klingenberg, *An indefinite Kähler metric on the space of oriented lines*,
  J. London Math. Soc. **72** (2005), 497–509, DOI `10.1112/S0024610705006605`.
* B. Guilfoyle and W. Klingenberg, *Generalised surfaces in $\mathbb{R}^3$*,
  Math. Proc. R. Ir. Acad. **104A** (2004), 199–209, DOI `10.3318/PRIA.2004.104.2.199`.
* N. J. Hitchin, *Monopoles and geodesics*,
  Comm. Math. Phys. **83** (1982), 579–602, DOI `10.1007/BF01208717`.
-/

public section

noncomputable section

namespace PaperLib.Geometry.OrientedLines

private lemma inner_euclidean3 (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma norm_sq_euclidean3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma sphere3_mem_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg u) zero_le_one, one_pow,
    norm_sq_euclidean3]

/-! ### Canonical global carrier `OrientedLine3` -/

/-- An oriented affine line in Euclidean $3$-space $\mathbb{R}^3$, realized as an element of the
tangent bundle $TS^2$: a unit direction vector `direction` $\in S^2$ together with the unique
point `basePoint` $\in \mathrm{direction}^\perp$ on the line closest to the origin. -/
@[ext]
structure OrientedLine3 where
  /-- Unit direction vector $u \in S^2 \subset \mathbb{R}^3$ specifying the orientation of the
  line. -/
  direction : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Closest point $p \in \mathbb{R}^3$ on the oriented line to the origin, orthogonal to
  `direction`. -/
  basePoint : EuclideanSpace ℝ (Fin 3)
  /-- Orthogonality $\langle u, p \rangle = 0$ characterizing `basePoint` as the orthogonal foot
  from the origin. -/
  inner_direction_basePoint : inner ℝ direction.1 basePoint = 0

namespace OrientedLine3

/-- Extensionality for `OrientedLine3` using equality of ambient vectors in $\mathbb{R}^3$. -/
theorem ext_val {L₁ L₂ : OrientedLine3} (hdir : L₁.direction.1 = L₂.direction.1)
    (hbase : L₁.basePoint = L₂.basePoint) : L₁ = L₂ :=
  OrientedLine3.ext (Subtype.ext hdir) hbase

/-- The direction vector of an oriented line has unit Euclidean norm. -/
theorem norm_direction (L : OrientedLine3) : ‖L.direction.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp L.direction.2

/-- The squared Euclidean norm of the direction vector is `1`. -/
theorem norm_sq_direction (L : OrientedLine3) : ‖L.direction.1‖ ^ 2 = 1 := by
  rw [L.norm_direction, one_pow]

/-- Coordinate sum of squares for the unit direction vector. -/
theorem direction_coord_sq_sum (L : OrientedLine3) :
    L.direction.1 0 ^ 2 + L.direction.1 1 ^ 2 + L.direction.1 2 ^ 2 = 1 :=
  (sphere3_mem_iff L.direction.1).mp L.direction.2

/-- Symmetric orthogonality $\langle p, u \rangle = 0$. -/
@[simp]
theorem inner_basePoint_direction (L : OrientedLine3) :
    inner ℝ L.basePoint L.direction.1 = 0 := by
  rw [real_inner_comm, L.inner_direction_basePoint]

/-- Signed arc-length parametrization $r \mapsto p + r u$ along the oriented line `L`, anchored at
the closest point `L.basePoint` when $r = 0$. -/
def pointAt (L : OrientedLine3) (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  L.basePoint + r • L.direction.1

@[simp]
theorem pointAt_zero (L : OrientedLine3) : L.pointAt 0 = L.basePoint := by
  simp [pointAt]

theorem pointAt_add (L : OrientedLine3) (r s : ℝ) :
    L.pointAt (r + s) = L.pointAt r + s • L.direction.1 := by
  simp [pointAt, add_smul, add_assoc]

theorem pointAt_sub (L : OrientedLine3) (r s : ℝ) :
    L.pointAt (r - s) = L.pointAt r - s • L.direction.1 := by
  simp [pointAt, sub_smul, add_sub_assoc]

/-- The signed parameter $r$ along `L` equals $\langle u, \mathrm{pointAt}\ L\ r \rangle$. -/
@[simp]
theorem inner_direction_pointAt (L : OrientedLine3) (r : ℝ) :
    inner ℝ L.direction.1 (L.pointAt r) = r := by
  simp [pointAt, inner_add_right, inner_smul_right, L.inner_direction_basePoint]

/-- The affine parametrization `L.pointAt` is injective. -/
theorem pointAt_inj (L : OrientedLine3) : Function.Injective L.pointAt := by
  intro r s h
  have h' := congrArg (inner ℝ L.direction.1) h
  simpa using h'

/-- Pythagorean identity $\|p + r u\|^2 = \|p\|^2 + r^2$ along an oriented line. -/
theorem norm_sq_pointAt (L : OrientedLine3) (r : ℝ) :
    ‖L.pointAt r‖ ^ 2 = ‖L.basePoint‖ ^ 2 + r ^ 2 := by
  rw [pointAt, norm_add_sq_real, inner_smul_right, L.inner_basePoint_direction,
    norm_smul, Real.norm_eq_abs, L.norm_direction]
  ring_nf
  rw [sq_abs]

/-- `L.basePoint` minimizes Euclidean distance to the origin among all points of `L`. -/
theorem norm_basePoint_le_norm_pointAt (L : OrientedLine3) (r : ℝ) :
    ‖L.basePoint‖ ≤ ‖L.pointAt r‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), L.norm_sq_pointAt]
  linarith [sq_nonneg r]

/-- `r = 0` is the unique parameter attaining the minimal distance $\|p\|$ to the origin. -/
theorem norm_pointAt_eq_norm_basePoint_iff (L : OrientedLine3) (r : ℝ) :
    ‖L.pointAt r‖ = ‖L.basePoint‖ ↔ r = 0 := by
  constructor
  · intro h
    have hsq : ‖L.pointAt r‖ ^ 2 = ‖L.basePoint‖ ^ 2 := by rw [h]
    rw [L.norm_sq_pointAt] at hsq
    have hr : r ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hr
  · rintro rfl
    simp

/-- Underlying unoriented affine line in $\mathbb{R}^3$ traced by `L`. -/
def lineSet (L : OrientedLine3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range L.pointAt

theorem pointAt_mem_lineSet (L : OrientedLine3) (r : ℝ) : L.pointAt r ∈ L.lineSet :=
  ⟨r, rfl⟩

theorem basePoint_mem_lineSet (L : OrientedLine3) : L.basePoint ∈ L.lineSet :=
  ⟨0, L.pointAt_zero⟩

/-- Orientation reversal $L \mapsto -L$ sending $(u, p)$ to $(-u, p)$. -/
def reverse (L : OrientedLine3) : OrientedLine3 where
  direction := ⟨-L.direction.1, by simp⟩
  basePoint := L.basePoint
  inner_direction_basePoint := by simp [L.inner_direction_basePoint]

@[simp]
theorem reverse_reverse (L : OrientedLine3) : L.reverse.reverse = L := by
  ext <;> simp [reverse]

theorem pointAt_reverse (L : OrientedLine3) (r : ℝ) :
    L.reverse.pointAt r = L.pointAt (-r) := by
  simp [reverse, pointAt, neg_smul]

@[simp]
theorem lineSet_reverse (L : OrientedLine3) : L.reverse.lineSet = L.lineSet := by
  ext x
  simp only [lineSet, Set.mem_range, pointAt_reverse]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨-r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨-r, by simpa using hr⟩⟩

/-- Two oriented lines have the same underlying affine line iff they coincide up to orientation. -/
theorem eq_or_eq_reverse_of_lineSet_eq {L₁ L₂ : OrientedLine3} (h : L₁.lineSet = L₂.lineSet) :
    L₂ = L₁ ∨ L₂ = L₁.reverse := by
  have hbase₂ : L₂.basePoint ∈ L₁.lineSet := h ▸ L₂.basePoint_mem_lineSet
  rcases hbase₂ with ⟨r₀, hr₀⟩
  have hpt₁ : L₁.pointAt (r₀ + 1) ∈ L₂.lineSet := h.symm ▸ L₁.pointAt_mem_lineSet (r₀ + 1)
  rcases hpt₁ with ⟨s₁, hs₁⟩
  have hdir : L₁.direction.1 = s₁ • L₂.direction.1 := by
    have hdiff : L₁.pointAt (r₀ + 1) - L₁.pointAt r₀ = L₂.pointAt s₁ - L₂.basePoint := by
      rw [hr₀, hs₁]
    rw [pointAt_add, add_sub_cancel_left, one_smul] at hdiff
    simpa [pointAt] using hdiff
  have hs₁_sq : s₁ ^ 2 = 1 := by
    have hnorm : ‖L₁.direction.1‖ ^ 2 = ‖s₁ • L₂.direction.1‖ ^ 2 := by rw [hdir]
    rw [L₁.norm_sq_direction, norm_smul, L₂.norm_direction, mul_one, Real.norm_eq_abs,
      sq_abs] at hnorm
    exact hnorm.symm
  have hs₁_cases : s₁ = 1 ∨ s₁ = -1 := sq_eq_one_iff.mp hs₁_sq
  have hL₂_base₁ : inner ℝ L₂.direction.1 L₁.basePoint = 0 := by
    have h0 := L₁.inner_direction_basePoint
    rw [hdir, inner_smul_left, RCLike.conj_to_real] at h0
    rcases mul_eq_zero.mp h0 with hs0 | hinner0
    · exfalso
      rcases hs₁_cases with rfl | rfl <;> norm_num at hs0
    · exact hinner0
  have hr₀_zero : r₀ = 0 := by
    have horth := L₂.inner_direction_basePoint
    rw [← hr₀, pointAt, inner_add_right, inner_smul_right, hL₂_base₁, zero_add, hdir,
      inner_smul_right, real_inner_self_eq_norm_sq, L₂.norm_sq_direction, mul_one] at horth
    rcases mul_eq_zero.mp horth with hr0 | hs0
    · exact hr0
    · exfalso
      rcases hs₁_cases with rfl | rfl <;> norm_num at hs0
  have hbase_eq : L₂.basePoint = L₁.basePoint := by
    rw [← hr₀, hr₀_zero, pointAt_zero]
  rcases hs₁_cases with rfl | rfl
  · left
    exact ext_val (by simpa using hdir.symm) hbase_eq
  · right
    apply ext_val
    · simp [reverse, hdir]
    · exact hbase_eq

/-- Unique oriented affine line passing through $p \in \mathbb{R}^3$ with unit direction $v$. -/
def ofPointDirection (p : EuclideanSpace ℝ (Fin 3))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : OrientedLine3 where
  direction := v
  basePoint := p - inner ℝ v.1 p • v.1
  inner_direction_basePoint := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp v.2, one_pow, mul_one, sub_self]

@[simp]
theorem pointAt_ofPointDirection_self (p : EuclideanSpace ℝ (Fin 3))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (ofPointDirection p v).pointAt (inner ℝ v.1 p) = p := by
  simp [ofPointDirection, pointAt]

/-- Translation of an oriented line by $a \in \mathbb{R}^3$. -/
def translate (L : OrientedLine3) (a : EuclideanSpace ℝ (Fin 3)) : OrientedLine3 :=
  ofPointDirection (L.basePoint + a) L.direction

@[simp]
theorem translate_zero (L : OrientedLine3) : L.translate 0 = L := by
  refine ext_val rfl ?_
  simp [translate, ofPointDirection, L.inner_direction_basePoint]

theorem pointAt_translate (L : OrientedLine3) (a : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    (L.translate a).pointAt r = L.pointAt (r - inner ℝ L.direction.1 a) + a := by
  simp only [translate, ofPointDirection, pointAt, inner_add_right, L.inner_direction_basePoint,
    zero_add]
  module

/-- Canonical oriented line along the positive $x^3$-axis passing through the origin. -/
def zAxis : OrientedLine3 where
  direction := ⟨!₂[0, 0, 1], by rw [sphere3_mem_iff]; simp⟩
  basePoint := 0
  inner_direction_basePoint := inner_zero_right _

/-! ### Holomorphic stereographic chart `(ξ, η) ∈ ℂ × ℂ` -/

/-- Stereographic holomorphic parametrization $(\xi, \eta) \in \mathbb{C} \times \mathbb{C} \mapsto
\mathbb{L}_+ \subset \mathbb{L}$ away from the south pole direction $(0, 0, -1)$. -/
def ofHolomorphicCoords (ξ η : ℂ) : OrientedLine3 where
  direction :=
    ⟨let d := 1 + Complex.normSq ξ
     !₂[2 * ξ.re / d, 2 * ξ.im / d, (1 - Complex.normSq ξ) / d], by
      dsimp only
      rw [sphere3_mem_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply]
      have hd : 1 + (ξ.re * ξ.re + ξ.im * ξ.im) ≠ 0 := by
        nlinarith [sq_nonneg ξ.re, sq_nonneg ξ.im]
      field_simp [hd]
      ring⟩
  basePoint :=
    let d := (1 + Complex.normSq ξ) ^ 2
    let w := η - starRingEnd ℂ η * ξ ^ 2
    let z3 := -2 * (η * starRingEnd ℂ ξ + starRingEnd ℂ η * ξ).re
    !₂[2 * w.re / d, 2 * w.im / d, z3 / d]
  inner_direction_basePoint := by
    dsimp only
    rw [inner_euclidean3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.normSq_apply, sq]
    have hd : 1 + (ξ.re * ξ.re + ξ.im * ξ.im) ≠ 0 := by
      nlinarith [sq_nonneg ξ.re, sq_nonneg ξ.im]
    field_simp [hd]
    ring

@[simp]
theorem ofHolomorphicCoords_direction_zero (ξ η : ℂ) :
    (ofHolomorphicCoords ξ η).direction.1 0 = 2 * ξ.re / (1 + Complex.normSq ξ) := by
  simp [ofHolomorphicCoords]

@[simp]
theorem ofHolomorphicCoords_direction_one (ξ η : ℂ) :
    (ofHolomorphicCoords ξ η).direction.1 1 = 2 * ξ.im / (1 + Complex.normSq ξ) := by
  simp [ofHolomorphicCoords]

@[simp]
theorem ofHolomorphicCoords_direction_two (ξ η : ℂ) :
    (ofHolomorphicCoords ξ η).direction.1 2 =
      (1 - Complex.normSq ξ) / (1 + Complex.normSq ξ) := by
  simp [ofHolomorphicCoords]

@[simp]
theorem ofHolomorphicCoords_basePoint_zero (ξ η : ℂ) :
    (ofHolomorphicCoords ξ η).basePoint 0 =
      2 * (η - starRingEnd ℂ η * ξ ^ 2).re / (1 + Complex.normSq ξ) ^ 2 := by
  simp [ofHolomorphicCoords]

@[simp]
theorem ofHolomorphicCoords_basePoint_one (ξ η : ℂ) :
    (ofHolomorphicCoords ξ η).basePoint 1 =
      2 * (η - starRingEnd ℂ η * ξ ^ 2).im / (1 + Complex.normSq ξ) ^ 2 := by
  simp [ofHolomorphicCoords]

@[simp]
theorem ofHolomorphicCoords_basePoint_two (ξ η : ℂ) :
    (ofHolomorphicCoords ξ η).basePoint 2 =
      -2 * (η * starRingEnd ℂ ξ + starRingEnd ℂ η * ξ).re / (1 + Complex.normSq ξ) ^ 2 := by
  simp [ofHolomorphicCoords]

/-- Every oriented line in the stereographic chart satisfies $u_3 \neq -1$. -/
theorem ofHolomorphicCoords_direction_two_ne_neg_one (ξ η : ℂ) :
    (ofHolomorphicCoords ξ η).direction.1 2 ≠ -1 := by
  rw [ofHolomorphicCoords_direction_two]
  have hd : 0 < 1 + Complex.normSq ξ := by linarith [Complex.normSq_nonneg ξ]
  rw [ne_eq, div_eq_iff hd.ne']
  linarith

@[simp]
theorem ofHolomorphicCoords_zero_zero : ofHolomorphicCoords 0 0 = zAxis := by
  apply ext_val
  · ext i
    fin_cases i <;> simp [zAxis]
  · ext i
    fin_cases i <;> simp [zAxis]

/-- Inverse stereographic coordinate chart $L \mapsto (\xi, \eta) \in \mathbb{C} \times \mathbb{C}$
defined on the north-hemisphere chart $\{ L \in \mathbb{L} \mid u_3 \neq -1 \}$. -/
def toHolomorphicCoords (L : OrientedLine3) : ℂ × ℂ :=
  let u0 := L.direction.1 0
  let u1 := L.direction.1 1
  let u2 := L.direction.1 2
  let ξ : ℂ := ⟨u0, u1⟩ / (1 + (u2 : ℂ))
  let q0 : ℂ := ⟨L.basePoint 0, L.basePoint 1⟩
  let η : ℂ := (1 / 2 : ℂ) * (1 + (Complex.normSq ξ : ℂ)) * (q0 - (L.basePoint 2 : ℂ) * ξ)
  (ξ, η)

/-- Left inverse: `toHolomorphicCoords` recovers $(\xi, \eta)$ on `ofHolomorphicCoords ξ η`. -/
@[simp]
theorem toHolomorphicCoords_ofHolomorphicCoords (ξ η : ℂ) :
    (ofHolomorphicCoords ξ η).toHolomorphicCoords = (ξ, η) := by
  have hdr : 1 + (ξ.re * ξ.re + ξ.im * ξ.im) ≠ 0 := by
    nlinarith [sq_nonneg ξ.re, sq_nonneg ξ.im]
  have hξ : (ofHolomorphicCoords ξ η).toHolomorphicCoords.1 = ξ := by
    simp only [toHolomorphicCoords, ofHolomorphicCoords_direction_zero,
      ofHolomorphicCoords_direction_one, ofHolomorphicCoords_direction_two]
    apply Complex.ext
    · simp only [Complex.div_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.normSq_apply]
      field_simp [hdr]
      ring
    · simp only [Complex.div_im, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.normSq_apply]
      field_simp [hdr]
      ring
  refine Prod.ext hξ ?_
  dsimp only [toHolomorphicCoords] at hξ ⊢
  rw [hξ]
  simp only [ofHolomorphicCoords_basePoint_zero, ofHolomorphicCoords_basePoint_one,
    ofHolomorphicCoords_basePoint_two]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, sq]
    field_simp [hdr]
    norm_num
    ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, sq]
    field_simp [hdr]
    norm_num
    ring

/-- Right inverse: `ofHolomorphicCoords` reconstructs any oriented line with $u_3 \neq -1$. -/
theorem ofHolomorphicCoords_toHolomorphicCoords {L : OrientedLine3}
    (hL : L.direction.1 2 ≠ -1) :
    ofHolomorphicCoords L.toHolomorphicCoords.1 L.toHolomorphicCoords.2 = L := by
  set u0 := L.direction.1 0
  set u1 := L.direction.1 1
  set u2 := L.direction.1 2
  set x0 := L.basePoint 0
  set x1 := L.basePoint 1
  set x2 := L.basePoint 2
  have hu_sq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 := L.direction_coord_sq_sum
  have horth : u0 * x0 + u1 * x1 + u2 * x2 = 0 := by
    have h := L.inner_direction_basePoint
    rw [inner_euclidean3] at h
    exact h
  have hu2 : 1 + u2 ≠ 0 := by
    intro h0
    apply hL
    linarith
  have hξ_def : L.toHolomorphicCoords.1 = (⟨u0, u1⟩ : ℂ) / ((1 + u2 : ℝ) : ℂ) := by
    simp [toHolomorphicCoords, u0, u1, u2]
  have hξ_re : L.toHolomorphicCoords.1.re = u0 / (1 + u2) := by
    rw [hξ_def, Complex.div_ofReal_re]
  have hξ_im : L.toHolomorphicCoords.1.im = u1 / (1 + u2) := by
    rw [hξ_def, Complex.div_ofReal_im]
  have hξ_normSq : Complex.normSq L.toHolomorphicCoords.1 = (1 - u2) / (1 + u2) := by
    rw [Complex.normSq_apply, hξ_re, hξ_im]
    field_simp [hu2]
    linarith
  have h1ξ : 1 + Complex.normSq L.toHolomorphicCoords.1 = 2 / (1 + u2) := by
    rw [hξ_normSq]
    field_simp [hu2]
    ring
  have hη_simp : L.toHolomorphicCoords.2 =
      ((1 / (1 + u2) : ℝ) : ℂ) * ((⟨x0, x1⟩ : ℂ) - (x2 : ℂ) * L.toHolomorphicCoords.1) := by
    have h1ξ_c : (1 + (Complex.normSq L.toHolomorphicCoords.1 : ℂ)) = ((2 / (1 + u2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, h1ξ]
    change (1 / 2 : ℂ) * (1 + (Complex.normSq L.toHolomorphicCoords.1 : ℂ)) *
        ((⟨x0, x1⟩ : ℂ) - (x2 : ℂ) * L.toHolomorphicCoords.1) = _
    rw [h1ξ_c]
    congr 1
    apply Complex.ext
    · simp [Complex.div_re, Complex.div_im]; ring
    · simp [Complex.div_re, Complex.div_im]
  have hη_re : L.toHolomorphicCoords.2.re = (x0 - x2 * (u0 / (1 + u2))) / (1 + u2) := by
    rw [hη_simp, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, hξ_re]
    ring
  have hη_im : L.toHolomorphicCoords.2.im = (x1 - x2 * (u1 / (1 + u2))) / (1 + u2) := by
    rw [hη_simp, Complex.im_ofReal_mul, Complex.sub_im, Complex.im_ofReal_mul, hξ_im]
    ring
  apply ext_val
  · ext i
    fin_cases i
    · change (ofHolomorphicCoords L.toHolomorphicCoords.1 L.toHolomorphicCoords.2).direction.1 0 =
        L.direction.1 0
      rw [ofHolomorphicCoords_direction_zero, hξ_re, h1ξ]
      field_simp [hu2]
      ring
    · change (ofHolomorphicCoords L.toHolomorphicCoords.1 L.toHolomorphicCoords.2).direction.1 1 =
        L.direction.1 1
      rw [ofHolomorphicCoords_direction_one, hξ_im, h1ξ]
      field_simp [hu2]
      ring
    · change (ofHolomorphicCoords L.toHolomorphicCoords.1 L.toHolomorphicCoords.2).direction.1 2 =
        L.direction.1 2
      rw [ofHolomorphicCoords_direction_two, hξ_normSq]
      field_simp [hu2]
      ring
  · ext i
    fin_cases i
    · change (ofHolomorphicCoords L.toHolomorphicCoords.1 L.toHolomorphicCoords.2).basePoint 0 =
        L.basePoint 0
      rw [ofHolomorphicCoords_basePoint_zero, h1ξ]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        sq, hξ_re, hξ_im, hη_re, hη_im]
      field_simp [hu2]
      linear_combination (-2 * u0 * (1 + u2)) * horth + (x0 * (1 + u2) + x2 * u0) * hu_sq
    · change (ofHolomorphicCoords L.toHolomorphicCoords.1 L.toHolomorphicCoords.2).basePoint 1 =
        L.basePoint 1
      rw [ofHolomorphicCoords_basePoint_one, h1ξ]
      simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        sq, hξ_re, hξ_im, hη_re, hη_im]
      field_simp [hu2]
      linear_combination (-2 * u1 * (1 + u2)) * horth + (x1 * (1 + u2) + x2 * u1) * hu_sq
    · change (ofHolomorphicCoords L.toHolomorphicCoords.1 L.toHolomorphicCoords.2).basePoint 2 =
        L.basePoint 2
      rw [ofHolomorphicCoords_basePoint_two, h1ξ]
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        hξ_re, hξ_im, hη_re, hη_im]
      field_simp [hu2]
      linear_combination (-2 * (1 + u2)) * horth + (2 * x2) * hu_sq

/-- `ofHolomorphicCoords` is jointly injective on $\mathbb{C} \times \mathbb{C}$. -/
theorem ofHolomorphicCoords_inj {ξ₁ η₁ ξ₂ η₂ : ℂ}
    (h : ofHolomorphicCoords ξ₁ η₁ = ofHolomorphicCoords ξ₂ η₂) :
    ξ₁ = ξ₂ ∧ η₁ = η₂ := by
  have h' := congrArg toHolomorphicCoords h
  simp only [toHolomorphicCoords_ofHolomorphicCoords, Prod.mk.injEq] at h'
  exact h'

/-- Perpendicular distance-squared from the origin to the oriented line with stereographic
coordinates $(\xi, \eta)$: $\|p(\xi, \eta)\|^2 = 4|\eta|^2 / (1 + |\xi|^2)^2$. -/
theorem norm_sq_basePoint_ofHolomorphicCoords (ξ η : ℂ) :
    ‖(ofHolomorphicCoords ξ η).basePoint‖ ^ 2 =
      4 * Complex.normSq η / (1 + Complex.normSq ξ) ^ 2 := by
  rw [norm_sq_euclidean3]
  simp only [ofHolomorphicCoords_basePoint_zero, ofHolomorphicCoords_basePoint_one,
    ofHolomorphicCoords_basePoint_two, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.normSq_apply, sq]
  have hd : 1 + (ξ.re * ξ.re + ξ.im * ξ.im) ≠ 0 := by
    nlinarith [sq_nonneg ξ.re, sq_nonneg ξ.im]
  field_simp [hd]
  ring

/-- An oriented line in the stereographic chart passes through the origin iff $\eta = 0$. -/
theorem basePoint_ofHolomorphicCoords_eq_zero_iff (ξ η : ℂ) :
    (ofHolomorphicCoords ξ η).basePoint = 0 ↔ η = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_basePoint_ofHolomorphicCoords]
  have hd : 0 < (1 + Complex.normSq ξ) ^ 2 := by
    positivity [Complex.normSq_nonneg ξ]
  rw [div_eq_zero_iff]
  simp [hd.ne']

/-! ### Canonical neutral Kähler structure `(𝔾, 𝕁, ω)` -/

/-- Canonical complex structure $\mathbb{J}(X_1, X_2) = (i X_1, i X_2)$ on
$T_{(\xi, \eta)}(\mathbb{C} \times \mathbb{C}) \cong \mathbb{C} \times \mathbb{C}$. -/
def complexStruct (X : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.I * X.1, Complex.I * X.2)

@[simp]
theorem complexStruct_fst (X : ℂ × ℂ) : (complexStruct X).1 = Complex.I * X.1 := by rfl

@[simp]
theorem complexStruct_snd (X : ℂ × ℂ) : (complexStruct X).2 = Complex.I * X.2 := by rfl

@[simp]
theorem complexStruct_complexStruct (X : ℂ × ℂ) : complexStruct (complexStruct X) = -X := by
  ext <;> simp [complexStruct, ← mul_assoc]

@[simp]
theorem complexStruct_zero : complexStruct 0 = 0 := by
  ext <;> simp [complexStruct]

@[simp]
theorem complexStruct_add (X Y : ℂ × ℂ) :
    complexStruct (X + Y) = complexStruct X + complexStruct Y := by
  ext <;> simp [complexStruct, mul_add]

@[simp]
theorem complexStruct_neg (X : ℂ × ℂ) : complexStruct (-X) = -complexStruct X := by
  ext <;> simp [complexStruct]

@[simp]
theorem complexStruct_sub (X Y : ℂ × ℂ) :
    complexStruct (X - Y) = complexStruct X - complexStruct Y := by
  ext <;> simp [complexStruct, mul_sub]

@[simp]
theorem complexStruct_smul (r : ℝ) (X : ℂ × ℂ) :
    complexStruct (r • X) = r • complexStruct X := by
  ext <;> simp [complexStruct, Algebra.smul_def, mul_left_comm]

/-- Canonical complex structure $\mathbb{J}$ packaged as an $\mathbb{R}$-linear automorphism. -/
def complexStructLinearEquiv : (ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ) where
  toFun := complexStruct
  invFun X := -complexStruct X
  left_inv X := by simp
  right_inv X := by simp
  map_add' := complexStruct_add
  map_smul' := complexStruct_smul

/-- Canonical $SE(3)$-invariant neutral Kähler metric $\mathbb{G}_{(\xi, \eta)}$ of signature
$(2, 2)$ in stereographic holomorphic coordinates $(\xi, \eta)$:
$$\mathbb{G}_{(\xi, \eta)}(X, Y) = \frac{4}{(1 + |\xi|^2)^2}\mathrm{Im}\!\left(
\frac{1}{2}(\overline{X_2}\,Y_1 + \overline{Y_2}\,X_1) +
\frac{\bar{\xi}\eta}{1 + |\xi|^2}(X_1\overline{Y_1} + Y_1\overline{X_1})\right).$$ -/
def neutralMetric (ξ η : ℂ) (X Y : ℂ × ℂ) : ℝ :=
  4 / (1 + Complex.normSq ξ) ^ 2 *
    ((1 / 2 : ℂ) * (starRingEnd ℂ X.2 * Y.1 + starRingEnd ℂ Y.2 * X.1) +
      (starRingEnd ℂ ξ * η / (1 + Complex.normSq ξ)) *
        (X.1 * starRingEnd ℂ Y.1 + Y.1 * starRingEnd ℂ X.1)).im

/-- Definitional unfolding lemma for `neutralMetric`. -/
theorem neutralMetric_def (ξ η : ℂ) (X Y : ℂ × ℂ) :
    neutralMetric ξ η X Y =
      4 / (1 + Complex.normSq ξ) ^ 2 *
        ((1 / 2 : ℂ) * (starRingEnd ℂ X.2 * Y.1 + starRingEnd ℂ Y.2 * X.1) +
          (starRingEnd ℂ ξ * η / (1 + Complex.normSq ξ)) *
            (X.1 * starRingEnd ℂ Y.1 + Y.1 * starRingEnd ℂ X.1)).im := by
  rfl

/-- Symmetry $\mathbb{G}_{(\xi, \eta)}(X, Y) = \mathbb{G}_{(\xi, \eta)}(Y, X)$. -/
theorem neutralMetric_comm (ξ η : ℂ) (X Y : ℂ × ℂ) :
    neutralMetric ξ η X Y = neutralMetric ξ η Y X := by
  simp only [neutralMetric]
  ring_nf

@[simp]
theorem neutralMetric_zero_left (ξ η : ℂ) (Y : ℂ × ℂ) :
    neutralMetric ξ η 0 Y = 0 := by
  simp [neutralMetric]

@[simp]
theorem neutralMetric_zero_right (ξ η : ℂ) (X : ℂ × ℂ) :
    neutralMetric ξ η X 0 = 0 := by
  rw [neutralMetric_comm, neutralMetric_zero_left]

theorem neutralMetric_add_left (ξ η : ℂ) (X₁ X₂ Y : ℂ × ℂ) :
    neutralMetric ξ η (X₁ + X₂) Y = neutralMetric ξ η X₁ Y + neutralMetric ξ η X₂ Y := by
  simp only [neutralMetric, Prod.fst_add, Prod.snd_add, map_add]
  have hrew :
      (1 / 2 : ℂ) * ((starRingEnd ℂ X₁.2 + starRingEnd ℂ X₂.2) * Y.1 +
          starRingEnd ℂ Y.2 * (X₁.1 + X₂.1)) +
        starRingEnd ℂ ξ * η / (1 + (Complex.normSq ξ : ℂ)) *
          ((X₁.1 + X₂.1) * starRingEnd ℂ Y.1 +
            Y.1 * (starRingEnd ℂ X₁.1 + starRingEnd ℂ X₂.1)) =
      ((1 / 2 : ℂ) * (starRingEnd ℂ X₁.2 * Y.1 + starRingEnd ℂ Y.2 * X₁.1) +
        starRingEnd ℂ ξ * η / (1 + (Complex.normSq ξ : ℂ)) *
          (X₁.1 * starRingEnd ℂ Y.1 + Y.1 * starRingEnd ℂ X₁.1)) +
      ((1 / 2 : ℂ) * (starRingEnd ℂ X₂.2 * Y.1 + starRingEnd ℂ Y.2 * X₂.1) +
        starRingEnd ℂ ξ * η / (1 + (Complex.normSq ξ : ℂ)) *
          (X₂.1 * starRingEnd ℂ Y.1 + Y.1 * starRingEnd ℂ X₂.1)) := by
    ring
  rw [hrew, Complex.add_im]
  ring

theorem neutralMetric_add_right (ξ η : ℂ) (X Y₁ Y₂ : ℂ × ℂ) :
    neutralMetric ξ η X (Y₁ + Y₂) = neutralMetric ξ η X Y₁ + neutralMetric ξ η X Y₂ := by
  rw [neutralMetric_comm, neutralMetric_add_left, neutralMetric_comm ξ η Y₁ X,
    neutralMetric_comm ξ η Y₂ X]

theorem neutralMetric_smul_left (ξ η : ℂ) (r : ℝ) (X Y : ℂ × ℂ) :
    neutralMetric ξ η (r • X) Y = r * neutralMetric ξ η X Y := by
  have hconj : starRingEnd ℂ (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [neutralMetric, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul, hconj]
  have hrew :
      (1 / 2 : ℂ) * ((r : ℂ) * starRingEnd ℂ X.2 * Y.1 + starRingEnd ℂ Y.2 * ((r : ℂ) * X.1)) +
        starRingEnd ℂ ξ * η / (1 + (Complex.normSq ξ : ℂ)) *
          ((r : ℂ) * X.1 * starRingEnd ℂ Y.1 + Y.1 * ((r : ℂ) * starRingEnd ℂ X.1)) =
      (r : ℂ) * ((1 / 2 : ℂ) * (starRingEnd ℂ X.2 * Y.1 + starRingEnd ℂ Y.2 * X.1) +
        starRingEnd ℂ ξ * η / (1 + (Complex.normSq ξ : ℂ)) *
          (X.1 * starRingEnd ℂ Y.1 + Y.1 * starRingEnd ℂ X.1)) := by
    ring
  rw [hrew, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

theorem neutralMetric_smul_right (ξ η : ℂ) (r : ℝ) (X Y : ℂ × ℂ) :
    neutralMetric ξ η X (r • Y) = r * neutralMetric ξ η X Y := by
  rw [neutralMetric_comm, neutralMetric_smul_left, neutralMetric_comm]

theorem neutralMetric_neg_left (ξ η : ℂ) (X Y : ℂ × ℂ) :
    neutralMetric ξ η (-X) Y = -neutralMetric ξ η X Y := by
  simpa using neutralMetric_smul_left ξ η (-1) X Y

theorem neutralMetric_neg_right (ξ η : ℂ) (X Y : ℂ × ℂ) :
    neutralMetric ξ η X (-Y) = -neutralMetric ξ η X Y := by
  rw [neutralMetric_comm, neutralMetric_neg_left, neutralMetric_comm]

theorem neutralMetric_sub_left (ξ η : ℂ) (X₁ X₂ Y : ℂ × ℂ) :
    neutralMetric ξ η (X₁ - X₂) Y = neutralMetric ξ η X₁ Y - neutralMetric ξ η X₂ Y := by
  rw [sub_eq_add_neg, neutralMetric_add_left, neutralMetric_neg_left, sub_eq_add_neg]

theorem neutralMetric_sub_right (ξ η : ℂ) (X Y₁ Y₂ : ℂ × ℂ) :
    neutralMetric ξ η X (Y₁ - Y₂) = neutralMetric ξ η X Y₁ - neutralMetric ξ η X Y₂ := by
  rw [sub_eq_add_neg, neutralMetric_add_right, neutralMetric_neg_right, sub_eq_add_neg]

/-- Neutral metric $\mathbb{G}_{(\xi, \eta)}$ packaged as a symmetric $\mathbb{R}$-bilinear
form on $T_{(\xi, \eta)}(\mathbb{C} \times \mathbb{C})$. -/
def neutralMetricBilin (ξ η : ℂ) : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y ↦ neutralMetric ξ η X Y
      map_add' := neutralMetric_add_right ξ η X
      map_smul' := fun r Y ↦ by simp [neutralMetric_smul_right] }
  map_add' X₁ X₂ := by
    refine LinearMap.ext fun Y ↦ ?_
    simp [neutralMetric_add_left]
  map_smul' r X := by
    refine LinearMap.ext fun Y ↦ ?_
    simp [neutralMetric_smul_left]

/-- Hermitian compatibility of $(\mathbb{G}, \mathbb{J})$: $\mathbb{J}$ is an isometry of
$\mathbb{G}_{(\xi, \eta)}$, i.e., $\mathbb{G}(\mathbb{J}X, \mathbb{J}Y) = \mathbb{G}(X, Y)$. -/
theorem neutralMetric_complexStruct (ξ η : ℂ) (X Y : ℂ × ℂ) :
    neutralMetric ξ η (complexStruct X) (complexStruct Y) = neutralMetric ξ η X Y := by
  simp only [neutralMetric, complexStruct, map_mul, Complex.conj_I]
  congr 2
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (-(1 / 2 : ℂ) * (starRingEnd ℂ X.2 * Y.1 + starRingEnd ℂ Y.2 * X.1) -
      (starRingEnd ℂ ξ * η / (1 + (Complex.normSq ξ : ℂ))) *
        (X.1 * starRingEnd ℂ Y.1 + Y.1 * starRingEnd ℂ X.1)) * hI2

theorem neutralMetric_complexStruct_left (ξ η : ℂ) (X Y : ℂ × ℂ) :
    neutralMetric ξ η (complexStruct X) Y = -neutralMetric ξ η X (complexStruct Y) := by
  have h := neutralMetric_complexStruct ξ η (complexStruct X) Y
  rw [complexStruct_complexStruct, neutralMetric_neg_left] at h
  linarith

/-- Canonical Kähler symplectic form $\omega_{(\xi, \eta)}(X, Y) =
\mathbb{G}_{(\xi, \eta)}(\mathbb{J}X, Y)$. -/
def symplecticForm (ξ η : ℂ) (X Y : ℂ × ℂ) : ℝ :=
  neutralMetric ξ η (complexStruct X) Y

theorem symplecticForm_def (ξ η : ℂ) (X Y : ℂ × ℂ) :
    symplecticForm ξ η X Y = neutralMetric ξ η (complexStruct X) Y := by rfl

/-- Skew-symmetry $\omega_{(\xi, \eta)}(X, Y) = -\omega_{(\xi, \eta)}(Y, X)$ of the Kähler
form. -/
theorem symplecticForm_comm (ξ η : ℂ) (X Y : ℂ × ℂ) :
    symplecticForm ξ η X Y = -symplecticForm ξ η Y X := by
  rw [symplecticForm, neutralMetric_complexStruct_left, neutralMetric_comm, ← symplecticForm]

/-- Alternating property $\omega_{(\xi, \eta)}(X, X) = 0$. -/
@[simp]
theorem symplecticForm_self (ξ η : ℂ) (X : ℂ × ℂ) :
    symplecticForm ξ η X X = 0 := by
  have h := symplecticForm_comm ξ η X X
  linarith

theorem symplecticForm_complexStruct (ξ η : ℂ) (X Y : ℂ × ℂ) :
    symplecticForm ξ η (complexStruct X) (complexStruct Y) = symplecticForm ξ η X Y := by
  rw [symplecticForm, neutralMetric_complexStruct, ← symplecticForm]

@[simp]
theorem symplecticForm_zero_left (ξ η : ℂ) (Y : ℂ × ℂ) :
    symplecticForm ξ η 0 Y = 0 := by
  simp [symplecticForm]

@[simp]
theorem symplecticForm_zero_right (ξ η : ℂ) (X : ℂ × ℂ) :
    symplecticForm ξ η X 0 = 0 := by
  simp [symplecticForm]

theorem symplecticForm_add_left (ξ η : ℂ) (X₁ X₂ Y : ℂ × ℂ) :
    symplecticForm ξ η (X₁ + X₂) Y = symplecticForm ξ η X₁ Y + symplecticForm ξ η X₂ Y := by
  simp [symplecticForm, neutralMetric_add_left]

theorem symplecticForm_add_right (ξ η : ℂ) (X Y₁ Y₂ : ℂ × ℂ) :
    symplecticForm ξ η X (Y₁ + Y₂) = symplecticForm ξ η X Y₁ + symplecticForm ξ η X Y₂ := by
  simp [symplecticForm, neutralMetric_add_right]

theorem symplecticForm_smul_left (ξ η : ℂ) (r : ℝ) (X Y : ℂ × ℂ) :
    symplecticForm ξ η (r • X) Y = r * symplecticForm ξ η X Y := by
  simp [symplecticForm, neutralMetric_smul_left]

theorem symplecticForm_smul_right (ξ η : ℂ) (r : ℝ) (X Y : ℂ × ℂ) :
    symplecticForm ξ η X (r • Y) = r * symplecticForm ξ η X Y := by
  simp [symplecticForm, neutralMetric_smul_right]

theorem symplecticForm_neg_left (ξ η : ℂ) (X Y : ℂ × ℂ) :
    symplecticForm ξ η (-X) Y = -symplecticForm ξ η X Y := by
  simp [symplecticForm, neutralMetric_neg_left]

theorem symplecticForm_neg_right (ξ η : ℂ) (X Y : ℂ × ℂ) :
    symplecticForm ξ η X (-Y) = -symplecticForm ξ η X Y := by
  simp [symplecticForm, neutralMetric_neg_right]

/-- Kähler form $\omega_{(\xi, \eta)}$ packaged as an $\mathbb{R}$-bilinear form on
$T_{(\xi, \eta)}(\mathbb{C} \times \mathbb{C})$. -/
def symplecticFormBilin (ξ η : ℂ) : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y ↦ symplecticForm ξ η X Y
      map_add' := symplecticForm_add_right ξ η X
      map_smul' := fun r Y ↦ by simp [symplecticForm_smul_right] }
  map_add' X₁ X₂ := by
    refine LinearMap.ext fun Y ↦ ?_
    simp [symplecticForm_add_left]
  map_smul' r X := by
    refine LinearMap.ext fun Y ↦ ?_
    simp [symplecticForm_smul_left]

/-- Explicit signature $(2, 2)$ pseudo-orthonormal $\mathbb{R}$-frame $(e_0, e_1, e_2, e_3)$ for
$\mathbb{G}_{(\xi, \eta)}$ on $T_{(\xi, \eta)}(\mathbb{C} \times \mathbb{C})$, with
$e_1 = \mathbb{J}e_0$ spacelike ($+1$) and $e_3 = \mathbb{J}e_2$ timelike ($-1$). -/
def stdNeutralFrame (ξ η : ℂ) : Fin 4 → ℂ × ℂ
  | 0 =>
    let s : ℂ := ((1 + Complex.normSq ξ) / 2 : ℝ)
    let b : ℂ := ((2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ)) : ℝ)
    (s, s * (b - 1) * Complex.I)
  | 1 =>
    let s : ℂ := ((1 + Complex.normSq ξ) / 2 : ℝ)
    let b : ℂ := ((2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ)) : ℝ)
    (s * Complex.I, -s * (b - 1))
  | 2 =>
    let s : ℂ := ((1 + Complex.normSq ξ) / 2 : ℝ)
    let b : ℂ := ((2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ)) : ℝ)
    (s, s * (b + 1) * Complex.I)
  | 3 =>
    let s : ℂ := ((1 + Complex.normSq ξ) / 2 : ℝ)
    let b : ℂ := ((2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ)) : ℝ)
    (s * Complex.I, -s * (b + 1))

private lemma stdNeutralFrame_one_eq (ξ η : ℂ) :
    stdNeutralFrame ξ η 1 = complexStruct (stdNeutralFrame ξ η 0) := by
  refine Prod.ext ?_ ?_
  · dsimp [stdNeutralFrame, complexStruct]
    ring
  · dsimp [stdNeutralFrame, complexStruct]
    rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]
    ring

private lemma stdNeutralFrame_three_eq (ξ η : ℂ) :
    stdNeutralFrame ξ η 3 = complexStruct (stdNeutralFrame ξ η 2) := by
  refine Prod.ext ?_ ?_
  · dsimp [stdNeutralFrame, complexStruct]
    ring
  · dsimp [stdNeutralFrame, complexStruct]
    rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]
    ring

private lemma im_half_mul (z : ℂ) : ((1 / 2 : ℂ) * z).im = z.im / 2 := by
  rw [Complex.mul_im]
  norm_num
  ring

private lemma neutralMetric_real_imag_pair (ξ η : ℂ) (y₁ y₂ : ℝ) :
    let s : ℂ := ((1 + Complex.normSq ξ) / 2 : ℝ)
    neutralMetric ξ η (s, s * (y₁ : ℂ) * Complex.I) (s, s * (y₂ : ℂ) * Complex.I) =
      -(y₁ + y₂) / 2 + 2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ) := by
  dsimp only
  have hd : 1 + Complex.normSq ξ ≠ 0 := by linarith [Complex.normSq_nonneg ξ]
  have h1c : (1 + (Complex.normSq ξ : ℂ)) = ((1 + Complex.normSq ξ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
  simp only [neutralMetric, h1c, Complex.add_im, im_half_mul]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero,
    zero_add]
  norm_num
  field_simp [hd]
  ring

private lemma neutralMetric_real_imag_orth (ξ η : ℂ) (y₁ y₂ : ℝ) :
    let s : ℂ := ((1 + Complex.normSq ξ) / 2 : ℝ)
    neutralMetric ξ η (s, s * (y₁ : ℂ) * Complex.I) (s * Complex.I, -s * (y₂ : ℂ)) = 0 := by
  dsimp only [neutralMetric, im_half_mul]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  simp only [mul_eq_zero]
  left
  right
  norm_cast

private lemma neutralMetric_stdNeutralFrame_00 (ξ η : ℂ) :
    neutralMetric ξ η (stdNeutralFrame ξ η 0) (stdNeutralFrame ξ η 0) = 1 := by
  have h := neutralMetric_real_imag_pair ξ η
    (2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ) - 1)
    (2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ) - 1)
  simpa [stdNeutralFrame, Complex.ofReal_sub] using h

private lemma neutralMetric_stdNeutralFrame_22 (ξ η : ℂ) :
    neutralMetric ξ η (stdNeutralFrame ξ η 2) (stdNeutralFrame ξ η 2) = -1 := by
  have h := neutralMetric_real_imag_pair ξ η
    (2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ) + 1)
    (2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ) + 1)
  simpa [stdNeutralFrame, Complex.ofReal_add] using h

private lemma neutralMetric_stdNeutralFrame_02 (ξ η : ℂ) :
    neutralMetric ξ η (stdNeutralFrame ξ η 0) (stdNeutralFrame ξ η 2) = 0 := by
  have h := neutralMetric_real_imag_pair ξ η
    (2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ) - 1)
    (2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ) + 1)
  simpa [stdNeutralFrame, Complex.ofReal_sub, Complex.ofReal_add] using h

private lemma neutralMetric_stdNeutralFrame_03 (ξ η : ℂ) :
    neutralMetric ξ η (stdNeutralFrame ξ η 0) (stdNeutralFrame ξ η 3) = 0 := by
  have h := neutralMetric_real_imag_orth ξ η
    (2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ) - 1)
    (2 * (starRingEnd ℂ ξ * η).im / (1 + Complex.normSq ξ) + 1)
  simpa [stdNeutralFrame, Complex.ofReal_sub, Complex.ofReal_add] using h

/-- Pseudo-orthonormality of `stdNeutralFrame` with exact Lorentzian-neutral signature
$\mathrm{diag}(+1, +1, -1, -1)$ for every $(\xi, \eta) \in \mathbb{C} \times \mathbb{C}$. -/
theorem neutralMetric_stdNeutralFrame (ξ η : ℂ) (i j : Fin 4) :
    neutralMetric ξ η (stdNeutralFrame ξ η i) (stdNeutralFrame ξ η j) =
      if i = j then (if i.val < 2 then 1 else -1) else 0 := by
  have h00 := neutralMetric_stdNeutralFrame_00 ξ η
  have h22 := neutralMetric_stdNeutralFrame_22 ξ η
  have h02 := neutralMetric_stdNeutralFrame_02 ξ η
  have h03 := neutralMetric_stdNeutralFrame_03 ξ η
  have h1 := stdNeutralFrame_one_eq ξ η
  have h3 := stdNeutralFrame_three_eq ξ η
  have h11 : neutralMetric ξ η (stdNeutralFrame ξ η 1) (stdNeutralFrame ξ η 1) = 1 := by
    rw [h1, neutralMetric_complexStruct, h00]
  have h33 : neutralMetric ξ η (stdNeutralFrame ξ η 3) (stdNeutralFrame ξ η 3) = -1 := by
    rw [h3, neutralMetric_complexStruct, h22]
  have h10 : neutralMetric ξ η (stdNeutralFrame ξ η 1) (stdNeutralFrame ξ η 0) = 0 := by
    rw [h1]
    exact symplecticForm_self ξ η (stdNeutralFrame ξ η 0)
  have h32 : neutralMetric ξ η (stdNeutralFrame ξ η 3) (stdNeutralFrame ξ η 2) = 0 := by
    rw [h3]
    exact symplecticForm_self ξ η (stdNeutralFrame ξ η 2)
  have h13 : neutralMetric ξ η (stdNeutralFrame ξ η 1) (stdNeutralFrame ξ η 3) = 0 := by
    rw [h1, h3, neutralMetric_complexStruct, h02]
  have h12 : neutralMetric ξ η (stdNeutralFrame ξ η 1) (stdNeutralFrame ξ η 2) = 0 := by
    rw [h1, neutralMetric_complexStruct_left, ← h3, h03, neg_zero]
  have h01 : neutralMetric ξ η (stdNeutralFrame ξ η 0) (stdNeutralFrame ξ η 1) = 0 := by
    rw [neutralMetric_comm]; exact h10
  have h20 : neutralMetric ξ η (stdNeutralFrame ξ η 2) (stdNeutralFrame ξ η 0) = 0 := by
    rw [neutralMetric_comm]; exact h02
  have h21 : neutralMetric ξ η (stdNeutralFrame ξ η 2) (stdNeutralFrame ξ η 1) = 0 := by
    rw [neutralMetric_comm]; exact h12
  have h23 : neutralMetric ξ η (stdNeutralFrame ξ η 2) (stdNeutralFrame ξ η 3) = 0 := by
    rw [neutralMetric_comm]; exact h32
  have h30 : neutralMetric ξ η (stdNeutralFrame ξ η 3) (stdNeutralFrame ξ η 0) = 0 := by
    rw [neutralMetric_comm]; exact h03
  have h31 : neutralMetric ξ η (stdNeutralFrame ξ η 3) (stdNeutralFrame ξ η 1) = 0 := by
    rw [neutralMetric_comm]; exact h13
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceEq, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Nat.reduceLT, not_lt_of_ge, Nat.le_refl] <;>
    assumption

/-- The four vectors of `stdNeutralFrame ξ η` are $\mathbb{R}$-linearly independent. -/
theorem stdNeutralFrame_linearIndependent (ξ η : ℂ) :
    LinearIndependent ℝ (stdNeutralFrame ξ η) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hinner :
      neutralMetric ξ η (stdNeutralFrame ξ η i) (∑ j, c j • stdNeutralFrame ξ η j) = 0 := by
    rw [hc, neutralMetric_zero_right]
  have hsum :
      neutralMetric ξ η (stdNeutralFrame ξ η i) (∑ j : Fin 4, c j • stdNeutralFrame ξ η j) =
        ∑ j : Fin 4, c j * neutralMetric ξ η (stdNeutralFrame ξ η i) (stdNeutralFrame ξ η j) := by
    induction (Finset.univ : Finset (Fin 4)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, neutralMetric_add_right,
        neutralMetric_smul_right, ih]
  rw [hsum] at hinner
  simp only [neutralMetric_stdNeutralFrame, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hinner
  split_ifs at hinner with hi
  · linarith
  · linarith

private lemma neutralMetric_right_zero_fst (ξ η : ℂ) (X : ℂ × ℂ) (z : ℂ) :
    neutralMetric ξ η X (0, z) =
      4 / (1 + Complex.normSq ξ) ^ 2 * ((starRingEnd ℂ z * X.1).im / 2) := by
  simp only [neutralMetric, map_zero, zero_mul, add_zero, mul_zero, zero_add, im_half_mul]

private lemma neutralMetric_left_zero_fst (ξ η : ℂ) (w : ℂ) (Y : ℂ × ℂ) :
    neutralMetric ξ η (0, w) Y =
      4 / (1 + Complex.normSq ξ) ^ 2 * ((starRingEnd ℂ w * Y.1).im / 2) := by
  simp only [neutralMetric, map_zero, zero_mul, add_zero, mul_zero, im_half_mul]

/-- Nondegeneracy of the neutral metric $\mathbb{G}_{(\xi, \eta)}$ on
$T_{(\xi, \eta)}(\mathbb{C} \times \mathbb{C})$. -/
theorem neutralMetric_nondegenerate (ξ η : ℂ) {X : ℂ × ℂ}
    (hX : ∀ Y : ℂ × ℂ, neutralMetric ξ η X Y = 0) : X = 0 := by
  have hd : 1 + Complex.normSq ξ ≠ 0 := by linarith [Complex.normSq_nonneg ξ]
  have h20 : stdNeutralFrame ξ η 2 - stdNeutralFrame ξ η 0 =
      (0, ((1 + Complex.normSq ξ : ℝ) : ℂ) * Complex.I) := by
    refine Prod.ext (by simp [stdNeutralFrame]) ?_
    simp only [Prod.snd_sub, stdNeutralFrame]
    push_cast
    ring
  have h13 : stdNeutralFrame ξ η 1 - stdNeutralFrame ξ η 3 =
      (0, ((1 + Complex.normSq ξ : ℝ) : ℂ)) := by
    refine Prod.ext (by simp [stdNeutralFrame]) ?_
    simp only [Prod.snd_sub, stdNeutralFrame]
    push_cast
    ring
  have hX1_re : X.1.re = 0 := by
    have h := hX (stdNeutralFrame ξ η 2 - stdNeutralFrame ξ η 0)
    rw [h20, neutralMetric_right_zero_fst] at h
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    field_simp [hd] at h
    nlinarith [Complex.normSq_nonneg ξ]
  have hX1_im : X.1.im = 0 := by
    have h := hX (stdNeutralFrame ξ η 1 - stdNeutralFrame ξ η 3)
    rw [h13, neutralMetric_right_zero_fst] at h
    simp only [Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at h
    field_simp [hd] at h
    nlinarith [Complex.normSq_nonneg ξ]
  have hX1 : X.1 = 0 := Complex.ext hX1_re hX1_im
  have hX0 : X = (0, X.2) := Prod.ext hX1 rfl
  have hX2_im : X.2.im = 0 := by
    have h := hX (stdNeutralFrame ξ η 0)
    rw [hX0, neutralMetric_left_zero_fst] at h
    simp only [stdNeutralFrame, Complex.conj_re, Complex.conj_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at h
    field_simp [hd] at h
    nlinarith [Complex.normSq_nonneg ξ]
  have hX2_re : X.2.re = 0 := by
    have h := hX (stdNeutralFrame ξ η 1)
    rw [hX0, neutralMetric_left_zero_fst] at h
    simp only [stdNeutralFrame, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      add_zero, sub_zero] at h
    field_simp [hd] at h
    nlinarith [Complex.normSq_nonneg ξ]
  exact Prod.ext hX1 (Complex.ext hX2_re hX2_im)

/-- Nondegeneracy of the Kähler symplectic form $\omega_{(\xi, \eta)}$ on
$T_{(\xi, \eta)}(\mathbb{C} \times \mathbb{C})$. -/
theorem symplecticForm_nondegenerate (ξ η : ℂ) {X : ℂ × ℂ}
    (hX : ∀ Y : ℂ × ℂ, symplecticForm ξ η X Y = 0) : X = 0 := by
  have hJ : complexStruct X = 0 := neutralMetric_nondegenerate ξ η hX
  have hJJ := congrArg complexStruct hJ
  simpa using hJJ

/-- The vertical tangent fibers $\{ (0, w) \mid w \in \mathbb{C} \}$ of the projection
$TS^2 \to S^2$ are totally null for $\mathbb{G}$ and Lagrangian for $\omega$. -/
@[simp]
theorem neutralMetric_fiber_isotropic (ξ η w₁ w₂ : ℂ) :
    neutralMetric ξ η (0, w₁) (0, w₂) = 0 := by
  simp [neutralMetric]

@[simp]
theorem symplecticForm_fiber_lagrangian (ξ η w₁ w₂ : ℂ) :
    symplecticForm ξ η (0, w₁) (0, w₂) = 0 := by
  simp [symplecticForm, complexStruct, neutralMetric]

/-! ### Rotational symmetry about the `x³`-axis -/

/-- Counterclockwise rotation by angle $\alpha \in \mathbb{R}$ around the $x^3$-axis in
holomorphic stereographic coordinates $(\xi, \eta) \mapsto (e^{i\alpha}\xi, e^{i\alpha}\eta)$. -/
def rotX3Coords (α : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (α * Complex.I) * p.1, Complex.exp (α * Complex.I) * p.2)

@[simp]
theorem rotX3Coords_zero (p : ℂ × ℂ) : rotX3Coords 0 p = p := by
  simp [rotX3Coords]

theorem rotX3Coords_complexStruct (α : ℝ) (X : ℂ × ℂ) :
    rotX3Coords α (complexStruct X) = complexStruct (rotX3Coords α X) := by
  ext <;> simp [rotX3Coords, complexStruct, mul_left_comm]

private lemma normSq_exp_mul_I (α : ℝ) : Complex.normSq (Complex.exp (α * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma exp_mul_conj_exp (α : ℝ) :
    Complex.exp (α * Complex.I) * starRingEnd ℂ (Complex.exp (α * Complex.I)) = 1 := by
  rw [Complex.mul_conj, normSq_exp_mul_I, Complex.ofReal_one]

private lemma conj_exp_mul_exp (α : ℝ) :
    starRingEnd ℂ (Complex.exp (α * Complex.I)) * Complex.exp (α * Complex.I) = 1 := by
  rw [mul_comm, exp_mul_conj_exp]

/-- The neutral metric $\mathbb{G}$ is invariant under rotations about the $x^3$-axis. -/
theorem neutralMetric_rotX3Coords (α : ℝ) (ξ η : ℂ) (X Y : ℂ × ℂ) :
    neutralMetric (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2
      (rotX3Coords α X) (rotX3Coords α Y) = neutralMetric ξ η X Y := by
  have hnorm : Complex.normSq (Complex.exp (α * Complex.I) * ξ) = Complex.normSq ξ := by
    rw [map_mul, normSq_exp_mul_I, one_mul]
  have hcu := conj_exp_mul_exp α
  have huc := exp_mul_conj_exp α
  simp only [neutralMetric, rotX3Coords, hnorm, map_mul]
  congr 2
  have h1 :
      starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ X.2 *
          (Complex.exp (α * Complex.I) * Y.1) =
        starRingEnd ℂ X.2 * Y.1 := by
    calc
      starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ X.2 *
          (Complex.exp (α * Complex.I) * Y.1)
        = (starRingEnd ℂ (Complex.exp (α * Complex.I)) * Complex.exp (α * Complex.I)) *
            (starRingEnd ℂ X.2 * Y.1) := by ring
      _ = starRingEnd ℂ X.2 * Y.1 := by rw [hcu, one_mul]
  have h2 :
      starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ Y.2 *
          (Complex.exp (α * Complex.I) * X.1) =
        starRingEnd ℂ Y.2 * X.1 := by
    calc
      starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ Y.2 *
          (Complex.exp (α * Complex.I) * X.1)
        = (starRingEnd ℂ (Complex.exp (α * Complex.I)) * Complex.exp (α * Complex.I)) *
            (starRingEnd ℂ Y.2 * X.1) := by ring
      _ = starRingEnd ℂ Y.2 * X.1 := by rw [hcu, one_mul]
  have h3 :
      starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ ξ *
          (Complex.exp (α * Complex.I) * η) =
        starRingEnd ℂ ξ * η := by
    calc
      starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ ξ *
          (Complex.exp (α * Complex.I) * η)
        = (starRingEnd ℂ (Complex.exp (α * Complex.I)) * Complex.exp (α * Complex.I)) *
            (starRingEnd ℂ ξ * η) := by ring
      _ = starRingEnd ℂ ξ * η := by rw [hcu, one_mul]
  have h4 :
      Complex.exp (α * Complex.I) * X.1 *
          (starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ Y.1) =
        X.1 * starRingEnd ℂ Y.1 := by
    calc
      Complex.exp (α * Complex.I) * X.1 *
          (starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ Y.1)
        = (Complex.exp (α * Complex.I) * starRingEnd ℂ (Complex.exp (α * Complex.I))) *
            (X.1 * starRingEnd ℂ Y.1) := by ring
      _ = X.1 * starRingEnd ℂ Y.1 := by rw [huc, one_mul]
  have h5 :
      Complex.exp (α * Complex.I) * Y.1 *
          (starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ X.1) =
        Y.1 * starRingEnd ℂ X.1 := by
    calc
      Complex.exp (α * Complex.I) * Y.1 *
          (starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ X.1)
        = (Complex.exp (α * Complex.I) * starRingEnd ℂ (Complex.exp (α * Complex.I))) *
            (Y.1 * starRingEnd ℂ X.1) := by ring
      _ = Y.1 * starRingEnd ℂ X.1 := by rw [huc, one_mul]
  rw [h1, h2, h3, h4, h5]

/-- The Kähler form $\omega$ is invariant under rotations about the $x^3$-axis. -/
theorem symplecticForm_rotX3Coords (α : ℝ) (ξ η : ℂ) (X Y : ℂ × ℂ) :
    symplecticForm (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2
      (rotX3Coords α X) (rotX3Coords α Y) = symplecticForm ξ η X Y := by
  rw [symplecticForm, ← rotX3Coords_complexStruct, neutralMetric_rotX3Coords, ← symplecticForm]

/-- Perpendicular distance to the origin is invariant under rotations about the $x^3$-axis. -/
theorem norm_sq_basePoint_rotX3Coords (α : ℝ) (ξ η : ℂ) :
    ‖(ofHolomorphicCoords (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2).basePoint‖ ^ 2 =
      ‖(ofHolomorphicCoords ξ η).basePoint‖ ^ 2 := by
  rw [norm_sq_basePoint_ofHolomorphicCoords, norm_sq_basePoint_ofHolomorphicCoords]
  simp only [rotX3Coords, map_mul, normSq_exp_mul_I, one_mul]

/-- Geometric $SO(2)$-action on `OrientedLine3` by rotation around the $x^3$-axis. -/
def rotX3 (α : ℝ) (L : OrientedLine3) : OrientedLine3 where
  direction :=
    ⟨!₂[L.direction.1 0 * Real.cos α - L.direction.1 1 * Real.sin α,
       L.direction.1 0 * Real.sin α + L.direction.1 1 * Real.cos α,
       L.direction.1 2], by
      rw [sphere3_mem_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hsc := Real.sin_sq_add_cos_sq α
      have hu := L.direction_coord_sq_sum
      linear_combination (L.direction.1 0 ^ 2 + L.direction.1 1 ^ 2) * hsc + hu⟩
  basePoint :=
    !₂[L.basePoint 0 * Real.cos α - L.basePoint 1 * Real.sin α,
       L.basePoint 0 * Real.sin α + L.basePoint 1 * Real.cos α,
       L.basePoint 2]
  inner_direction_basePoint := by
    rw [inner_euclidean3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hsc := Real.sin_sq_add_cos_sq α
    have horth := L.inner_direction_basePoint
    rw [inner_euclidean3] at horth
    linear_combination (L.direction.1 0 * L.basePoint 0 + L.direction.1 1 * L.basePoint 1) * hsc +
      horth

/-- Equivariance of the holomorphic stereographic chart under rotations about the $x^3$-axis. -/
theorem ofHolomorphicCoords_rotX3Coords (α : ℝ) (ξ η : ℂ) :
    ofHolomorphicCoords (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2 =
      rotX3 α (ofHolomorphicCoords ξ η) := by
  have hnorm : Complex.normSq (Complex.exp (α * Complex.I) * ξ) = Complex.normSq ξ := by
    rw [map_mul, normSq_exp_mul_I, one_mul]
  have hcu := conj_exp_mul_exp α
  have huc := exp_mul_conj_exp α
  have hexp : Complex.exp (α * Complex.I) = Real.cos α + Real.sin α * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I α
  have hw :
      Complex.exp (α * Complex.I) * η -
          starRingEnd ℂ (Complex.exp (α * Complex.I) * η) *
            (Complex.exp (α * Complex.I) * ξ) ^ 2 =
        Complex.exp (α * Complex.I) * (η - starRingEnd ℂ η * ξ ^ 2) := by
    simp only [map_mul]
    calc
      Complex.exp (α * Complex.I) * η -
          starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ η *
            (Complex.exp (α * Complex.I) * ξ) ^ 2
        = Complex.exp (α * Complex.I) * η -
            (starRingEnd ℂ (Complex.exp (α * Complex.I)) * Complex.exp (α * Complex.I)) *
              (Complex.exp (α * Complex.I) * starRingEnd ℂ η * ξ ^ 2) := by ring
      _ = Complex.exp (α * Complex.I) * (η - starRingEnd ℂ η * ξ ^ 2) := by
            rw [hcu]; ring
  have hz :
      Complex.exp (α * Complex.I) * η *
            starRingEnd ℂ (Complex.exp (α * Complex.I) * ξ) +
          starRingEnd ℂ (Complex.exp (α * Complex.I) * η) *
            (Complex.exp (α * Complex.I) * ξ) =
        η * starRingEnd ℂ ξ + starRingEnd ℂ η * ξ := by
    simp only [map_mul]
    calc
      Complex.exp (α * Complex.I) * η *
            (starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ ξ) +
          starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ η *
            (Complex.exp (α * Complex.I) * ξ)
        = (Complex.exp (α * Complex.I) * starRingEnd ℂ (Complex.exp (α * Complex.I))) *
              (η * starRingEnd ℂ ξ) +
            (starRingEnd ℂ (Complex.exp (α * Complex.I)) * Complex.exp (α * Complex.I)) *
              (starRingEnd ℂ η * ξ) := by ring
      _ = η * starRingEnd ℂ ξ + starRingEnd ℂ η * ξ := by rw [huc, hcu]; ring
  apply ext_val
  · ext i
    fin_cases i
    · change (ofHolomorphicCoords (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2).direction.1 0 =
        (rotX3 α (ofHolomorphicCoords ξ η)).direction.1 0
      simp only [rotX3Coords]
      rw [ofHolomorphicCoords_direction_zero, hnorm, hexp]
      simp only [rotX3, Matrix.cons_val_zero, ofHolomorphicCoords_direction_zero,
        ofHolomorphicCoords_direction_one, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · change (ofHolomorphicCoords (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2).direction.1 1 =
        (rotX3 α (ofHolomorphicCoords ξ η)).direction.1 1
      simp only [rotX3Coords]
      rw [ofHolomorphicCoords_direction_one, hnorm, hexp]
      simp only [rotX3, Matrix.cons_val_one, Matrix.cons_val_zero,
        ofHolomorphicCoords_direction_zero, ofHolomorphicCoords_direction_one, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · change (ofHolomorphicCoords (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2).direction.1 2 =
        (rotX3 α (ofHolomorphicCoords ξ η)).direction.1 2
      simp only [rotX3Coords]
      rw [ofHolomorphicCoords_direction_two, hnorm]
      simp [rotX3]
  · ext i
    fin_cases i
    · change (ofHolomorphicCoords (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2).basePoint 0 =
        (rotX3 α (ofHolomorphicCoords ξ η)).basePoint 0
      simp only [rotX3Coords]
      rw [ofHolomorphicCoords_basePoint_zero, hnorm, hw, hexp]
      simp only [rotX3, Matrix.cons_val_zero, ofHolomorphicCoords_basePoint_zero,
        ofHolomorphicCoords_basePoint_one, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · change (ofHolomorphicCoords (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2).basePoint 1 =
        (rotX3 α (ofHolomorphicCoords ξ η)).basePoint 1
      simp only [rotX3Coords]
      rw [ofHolomorphicCoords_basePoint_one, hnorm, hw, hexp]
      simp only [rotX3, Matrix.cons_val_one, Matrix.cons_val_zero,
        ofHolomorphicCoords_basePoint_zero, ofHolomorphicCoords_basePoint_one, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · change (ofHolomorphicCoords (rotX3Coords α (ξ, η)).1 (rotX3Coords α (ξ, η)).2).basePoint 2 =
        (rotX3 α (ofHolomorphicCoords ξ η)).basePoint 2
      simp only [rotX3Coords]
      rw [ofHolomorphicCoords_basePoint_two, hnorm, hz]
      simp [rotX3]

end OrientedLine3

end PaperLib.Geometry.OrientedLines

end
