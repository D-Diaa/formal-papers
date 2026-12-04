module

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Kippenhahn Support Lines, Flat Portions, and Eigenvector-Minor Criteria

For complex square matrices $A, M \in M_n(\mathbb{C})$, this module develops the Euclidean support
geometry of affine lines in $\mathbb{C}$, flat portions on the boundary of the numerical range
$W(A)$, the two-dimensional convex frontier-segment support theorem, Kippenhahn's eigenvector
characterization of flat boundary portions, and the resulting positive-semidefinite kernel and
principal-minor vanishing identities.

## Main definitions

- `PaperLib.Complex.kippenhahnLine`: Kippenhahn dual line `{z : ℂ | u * z.re + v * z.im + 1 = 0}`.
- `PaperLib.Complex.normalLine`: normal-form affine line
  `{z : ℂ | z.re * cos φ + z.im * sin φ = d}`.
- `PaperLib.Complex.kippenhahnClosestPoint`: Euclidean closest point from `0` to a dual line.
- `PaperLib.Matrix.HasFlatPortionOn`: existence of a non-degenerate boundary segment on a line.
- `PaperLib.Matrix.HasMaxEigenFlatWitness`: maximal-eigenvalue eigenvector flat-portion witness.

## Main results

- **Affine lines and Euclidean closest points in `ℂ`**:
  `PaperLib.Complex.normalLine_add_pi`, `PaperLib.Complex.kippenhahnLine_polar`,
  `PaperLib.Complex.normalLine_eq_kippenhahnLine`,
  `PaperLib.Complex.neg_inv_star_eq_kippenhahnClosestPoint`,
  `PaperLib.Complex.norm_sq_sub_kippenhahnClosestPoint`,
  `PaperLib.Complex.infDist_zero_kippenhahnLine`,
  `PaperLib.Complex.kippenhahnLine_eq_kippenhahnLine_iff`,
  `PaperLib.Complex.infDist_zero_normalLine`.
- **Two-dimensional convex frontier-segment support and flat portions**:
  `PaperLib.Complex.forall_le_or_forall_ge_of_segment_subset_frontier_inter`,
  `PaperLib.Complex.frontier_inter_affineLine_eq_inter_of_segment_subset`,
  `PaperLib.Complex.exists_frontier_inter_eq_segment_of_isCompact`,
  `PaperLib.Matrix.hasFlatPortionOn_conjTranspose_mul_mul_unitary_iff`,
  `PaperLib.Matrix.hasFlatPortionOn_mul_mul_conjTranspose_unitary_iff`,
  `PaperLib.Matrix.hasFlatPortionOn_conjTranspose_iff`,
  `PaperLib.Matrix.hasFlatPortionOn_exp_I_smul_image_iff`,
  `PaperLib.Matrix.HasFlatPortionOn.le_of_zero_mem_normalLine`,
  `PaperLib.Matrix.HasFlatPortionOn.nonneg_of_zero_mem_kippenhahnLine`.
- **Eigenvector flat-portion criterion and sharpness**:
  `PaperLib.Matrix.hasMaxEigenFlatWitness_iff_isGreatest_eigenvalues`,
  `PaperLib.Matrix.hasFlatPortionOn_normalLine_and_le_iff`,
  `PaperLib.Matrix.hasFlatPortionOn_normalLine_of_zero_mem_iff`,
  `PaperLib.Matrix.hasFlatPortionOn_normalLine_iff`,
  `PaperLib.Matrix.hasFlatPortionOn_normalLine_diagonal_fin_three`,
  `PaperLib.Matrix.exists_hasFlatPortionOn_normalLine_and_not_hasMaxEigenFlatWitness`.
- **Positive-semidefinite pencil and principal-minor corollaries**:
  `PaperLib.Matrix.linearIndependent_of_im_inner_ne`,
  `PaperLib.Matrix.HasMaxEigenFlatWitness.exists_linearIndependent`,
  `PaperLib.Matrix.HasMaxEigenFlatWitness.posSemidef_smul_one_sub_realPart`,
  `PaperLib.Matrix.HasMaxEigenFlatWitness.principalMinor_im_eq_zero`,
  `PaperLib.Matrix.HasMaxEigenFlatWitness.principalMinor_re_nonneg`,
  `PaperLib.Matrix.HasMaxEigenFlatWitness.det_smul_one_sub_realPart`,
  `PaperLib.Matrix.HasMaxEigenFlatWitness.principalMinor_eq_zero_of_card_add_one`,
  `PaperLib.Matrix.HasMaxEigenFlatWitness.principalMinor_compl_singleton_eq_zero`,
  `PaperLib.Matrix.HasMaxEigenFlatWitness.principalMinorSum_eq_zero_of_add_one`.

## References

- Rudolf Kippenhahn, *Über den Wertevorrat einer Matrix*, Mathematische Nachrichten 6 (1951),
  193--228. DOI `10.1002/mana.19510060306`.
- Dennis S. Keeler, Leiba Rodman, and Ilya M. Spitkovsky, *The numerical range of $3 \times 3$
  matrices*, Linear Algebra and its Applications 252 (1997), 115--139.
  DOI `10.1016/0024-3795(95)00674-5`.
- Ethan S. Brown and Ilya M. Spitkovsky, *On flat portions on the boundary of the numerical range*,
  Linear Algebra and its Applications 391 (2004), 31--51. DOI `10.1016/j.laa.2004.04.009`.
- Roger A. Horn and Charles R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  1991. DOI `10.1017/cbo9780511840371`.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace ComplexStarModule ComplexOrder

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Affine Lines in `ℂ`, Closest Points, and Euclidean Distances -/

private lemma re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma sq_add_sq_pos {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) : 0 < a ^ 2 + b ^ 2 :=
  lt_of_le_of_ne (by positivity) hab.symm

private lemma exp_I_mul_ofReal_re_im (φ : ℝ) :
    (Complex.exp (Complex.I * φ)).re = Real.cos φ ∧
      (Complex.exp (Complex.I * φ)).im = Real.sin φ := by
  rw [mul_comm Complex.I (φ : ℂ)]
  exact ⟨Complex.exp_ofReal_mul_I_re φ, Complex.exp_ofReal_mul_I_im φ⟩

/-- Real part of `exp (-I * φ) * z`: inner product of `(z.re, z.im)` with `(cos φ, sin φ)`. -/
theorem re_exp_neg_I_mul (φ : ℝ) (z : ℂ) :
    (Complex.exp (-Complex.I * φ) * z).re = z.re * Real.cos φ + z.im * Real.sin φ := by
  have heq : -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.mul_re, (exp_I_mul_ofReal_re_im (-φ)).1, (exp_I_mul_ofReal_re_im (-φ)).2,
    Real.cos_neg, Real.sin_neg]
  ring

/-- The Kippenhahn dual line `{z : ℂ | u * z.re + v * z.im + 1 = 0}` with dual coordinates
`(u, v) ∈ ℝ²`. -/
def kippenhahnLine (u v : ℝ) : Set ℂ :=
  {z : ℂ | u * z.re + v * z.im + 1 = 0}

/-- Definitional expansion of `PaperLib.Complex.kippenhahnLine`. -/
theorem kippenhahnLine_def (u v : ℝ) :
    kippenhahnLine u v = {z : ℂ | u * z.re + v * z.im + 1 = 0} := by rfl

/-- Membership characterization for `PaperLib.Complex.kippenhahnLine`. -/
@[simp, grind =]
theorem mem_kippenhahnLine_iff {u v : ℝ} {z : ℂ} :
    z ∈ kippenhahnLine u v ↔ u * z.re + v * z.im + 1 = 0 := by exact Iff.rfl

/-- The origin never belongs to `kippenhahnLine u v`. -/
theorem zero_notMem_kippenhahnLine (u v : ℝ) : (0 : ℂ) ∉ kippenhahnLine u v := by simp

/-- At `(u, v) = (0, 0)`, the Kippenhahn line `0 * x + 0 * y + 1 = 0` is empty. -/
@[simp]
theorem kippenhahnLine_zero_zero : kippenhahnLine 0 0 = ∅ := by ext z; simp

/-- The normal-form affine line `{z : ℂ | z.re * cos φ + z.im * sin φ = d}` at angle `φ` and
signed offset `d`. -/
def normalLine (φ d : ℝ) : Set ℂ :=
  {z : ℂ | z.re * Real.cos φ + z.im * Real.sin φ = d}

/-- Definitional expansion of `PaperLib.Complex.normalLine`. -/
theorem normalLine_def (φ d : ℝ) :
    normalLine φ d = {z : ℂ | z.re * Real.cos φ + z.im * Real.sin φ = d} := by rfl

/-- Membership characterization for `PaperLib.Complex.normalLine`. -/
@[simp, grind =]
theorem mem_normalLine_iff {φ d : ℝ} {z : ℂ} :
    z ∈ normalLine φ d ↔ z.re * Real.cos φ + z.im * Real.sin φ = d := by exact Iff.rfl

/-- Membership in `normalLine φ d` via rotation by `exp (-I * φ)`. -/
theorem mem_normalLine_iff_re_exp_neg_I_mul {φ d : ℝ} {z : ℂ} :
    z ∈ normalLine φ d ↔ (Complex.exp (-Complex.I * φ) * z).re = d := by
  rw [mem_normalLine_iff, re_exp_neg_I_mul]

/-- At angle `φ = 0`, `normalLine 0 d` is the vertical line `{z : ℂ | z.re = d}`. -/
@[simp]
theorem normalLine_zero (d : ℝ) : normalLine 0 d = {z : ℂ | z.re = d} := by ext z; simp

/-- Reversing the normal direction (`φ ↦ φ + π`, `d ↦ -d`) leaves `normalLine` unchanged. -/
theorem normalLine_add_pi (φ d : ℝ) : normalLine (φ + Real.pi) (-d) = normalLine φ d := by
  ext z; simp only [mem_normalLine_iff, Real.cos_add_pi, Real.sin_add_pi]
  constructor <;> intro h <;> linarith

/-- Polar-to-normal conversion: for `0 < r`, `kippenhahnLine (r * cos θ) (r * sin θ)` coincides
with `normalLine (θ + π) (1 / r)`. -/
theorem kippenhahnLine_polar (r θ : ℝ) (hr : 0 < r) :
    kippenhahnLine (r * Real.cos θ) (r * Real.sin θ) = normalLine (θ + Real.pi) (1 / r) := by
  ext z; simp only [mem_kippenhahnLine_iff, mem_normalLine_iff, Real.cos_add_pi, Real.sin_add_pi]
  field_simp [hr.ne']; constructor <;> intro h <;> linarith

/-- Normal-to-Kippenhahn conversion: for `d ≠ 0`, `normalLine φ d` coincides with
`kippenhahnLine (-cos φ / d) (-sin φ / d)`. -/
theorem normalLine_eq_kippenhahnLine {φ d : ℝ} (hd : d ≠ 0) :
    normalLine φ d = kippenhahnLine (-Real.cos φ / d) (-Real.sin φ / d) := by
  ext z; simp only [mem_normalLine_iff, mem_kippenhahnLine_iff]
  field_simp [hd]; constructor <;> intro h <;> linarith

/-- Rotating `normalLine φ d` by `exp (I * t)` shifts the normal angle to `φ + t`. -/
theorem image_exp_I_mul_normalLine (t φ d : ℝ) :
    (Complex.exp (Complex.I * t) * ·) '' normalLine φ d = normalLine (φ + t) d := by
  ext w; simp only [mem_image, mem_normalLine_iff_re_exp_neg_I_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hexp : Complex.exp (-Complex.I * ((φ + t : ℝ) : ℂ)) * (Complex.exp (Complex.I * t) * z) =
        Complex.exp (-Complex.I * φ) * z := by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hexp, hz]
  · intro hw
    refine ⟨Complex.exp (-Complex.I * t) * w, ?_, ?_⟩
    · have hexp : Complex.exp (-Complex.I * φ) * (Complex.exp (-Complex.I * t) * w) =
          Complex.exp (-Complex.I * ((φ + t : ℝ) : ℂ)) * w := by
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hexp, hw]
    · rw [← mul_assoc, ← Complex.exp_add]
      have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]

/-- Rotating `kippenhahnLine u v` by `exp (I * t)` rotates `(u, v)` by angle `t`. -/
theorem image_exp_I_mul_kippenhahnLine (t u v : ℝ) :
    (Complex.exp (Complex.I * t) * ·) '' kippenhahnLine u v =
      kippenhahnLine (u * Real.cos t - v * Real.sin t) (u * Real.sin t + v * Real.cos t) := by
  ext w; simp only [mem_image, mem_kippenhahnLine_iff]
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Complex.mul_re, Complex.mul_im, (exp_I_mul_ofReal_re_im t).1,
      (exp_I_mul_ofReal_re_im t).2]
    nlinarith [htrig]
  · intro hw
    let z : ℂ := Complex.exp (-Complex.I * t) * w
    have hzw : Complex.exp (Complex.I * t) * z = w := by
      dsimp only [z]; rw [← mul_assoc, ← Complex.exp_add]
      have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    refine ⟨z, ?_, hzw⟩
    have heq : -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
    have hz_re : z.re = Real.cos t * w.re + Real.sin t * w.im := by
      dsimp only [z]; rw [heq, Complex.mul_re, (exp_I_mul_ofReal_re_im (-t)).1,
        (exp_I_mul_ofReal_re_im (-t)).2, Real.cos_neg, Real.sin_neg]; ring
    have hz_im : z.im = -Real.sin t * w.re + Real.cos t * w.im := by
      dsimp only [z]; rw [heq, Complex.mul_im, (exp_I_mul_ofReal_re_im (-t)).1,
        (exp_I_mul_ofReal_re_im (-t)).2, Real.cos_neg, Real.sin_neg]; ring
    rw [hz_re, hz_im]; linear_combination hw

/-- Complex conjugation maps `normalLine φ d` onto `normalLine (-φ) d`. -/
theorem image_star_normalLine (φ d : ℝ) : star '' normalLine φ d = normalLine (-φ) d := by
  ext w; simp only [mem_image, mem_normalLine_iff, Real.cos_neg, Real.sin_neg]
  refine ⟨?_, fun hw ↦ ⟨star w, ?_, star_star w⟩⟩
  · rintro ⟨z, hz, rfl⟩; simp only [star_def, conj_re, conj_im]; linarith
  · simp only [star_def, conj_re, conj_im]; linarith

/-- Complex conjugation maps `kippenhahnLine u v` onto `kippenhahnLine u (-v)`. -/
theorem image_star_kippenhahnLine (u v : ℝ) :
    star '' kippenhahnLine u v = kippenhahnLine u (-v) := by
  ext w; simp only [mem_image, mem_kippenhahnLine_iff]
  refine ⟨?_, fun hw ↦ ⟨star w, ?_, star_star w⟩⟩
  · rintro ⟨z, hz, rfl⟩; simp only [star_def, conj_re, conj_im]; linarith
  · simp only [star_def, conj_re, conj_im]; linarith

/-- The Euclidean closest point `⟨-u / (u² + v²), -v / (u² + v²)⟩` from the origin to
`kippenhahnLine u v`. -/
def kippenhahnClosestPoint (u v : ℝ) : ℂ :=
  ⟨-u / (u ^ 2 + v ^ 2), -v / (u ^ 2 + v ^ 2)⟩

/-- Definitional expansion of `PaperLib.Complex.kippenhahnClosestPoint`. -/
theorem kippenhahnClosestPoint_def (u v : ℝ) :
    kippenhahnClosestPoint u v = ⟨-u / (u ^ 2 + v ^ 2), -v / (u ^ 2 + v ^ 2)⟩ := by rfl

@[simp, grind =]
theorem kippenhahnClosestPoint_re (u v : ℝ) :
    (kippenhahnClosestPoint u v).re = -u / (u ^ 2 + v ^ 2) := by rfl

@[simp, grind =]
theorem kippenhahnClosestPoint_im (u v : ℝ) :
    (kippenhahnClosestPoint u v).im = -v / (u ^ 2 + v ^ 2) := by rfl

/-- Complex-inversion formula `-(star ⟨u, v⟩)⁻¹ = kippenhahnClosestPoint u v`. -/
theorem neg_inv_star_eq_kippenhahnClosestPoint (u v : ℝ) :
    -(star (⟨u, v⟩ : ℂ))⁻¹ = kippenhahnClosestPoint u v := by
  apply Complex.ext <;>
    simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, kippenhahnClosestPoint, sq,
      neg_div]

/-- When `u ^ 2 + v ^ 2 ≠ 0`, `kippenhahnClosestPoint u v` lies on `kippenhahnLine u v`. -/
theorem kippenhahnClosestPoint_mem {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) :
    kippenhahnClosestPoint u v ∈ kippenhahnLine u v := by
  rw [mem_kippenhahnLine_iff, kippenhahnClosestPoint_re, kippenhahnClosestPoint_im]
  field_simp [huv]; ring

/-- `kippenhahnLine u v` is nonempty if and only if `u ^ 2 + v ^ 2 ≠ 0`. -/
@[simp]
theorem kippenhahnLine_nonempty_iff {u v : ℝ} :
    (kippenhahnLine u v).Nonempty ↔ u ^ 2 + v ^ 2 ≠ 0 := by
  refine ⟨fun ⟨z, hz⟩ h0 ↦ ?_, fun huv ↦ ⟨_, kippenhahnClosestPoint_mem huv⟩⟩
  have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
  simp [hu, hv] at hz

/-- Norm of `kippenhahnClosestPoint u v` for `u ^ 2 + v ^ 2 ≠ 0`. -/
theorem norm_kippenhahnClosestPoint {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) :
    ‖kippenhahnClosestPoint u v‖ = 1 / Real.sqrt (u ^ 2 + v ^ 2) := by
  have hpos := sq_add_sq_pos huv
  have hsq : ‖kippenhahnClosestPoint u v‖ ^ 2 = (1 / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
    rw [← re_sq_add_im_sq, kippenhahnClosestPoint_re, kippenhahnClosestPoint_im, div_pow, div_pow,
      div_pow, one_pow, Real.sq_sqrt hpos.le]
    field_simp [huv]
  have hnn : 0 ≤ 1 / Real.sqrt (u ^ 2 + v ^ 2) := by positivity
  nlinarith [norm_nonneg (kippenhahnClosestPoint u v)]

/-- Pythagorean orthogonal-decomposition identity along `kippenhahnLine u v`. -/
theorem norm_sq_sub_kippenhahnClosestPoint {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) {z : ℂ}
    (hz : z ∈ kippenhahnLine u v) :
    ‖z‖ ^ 2 = 1 / (u ^ 2 + v ^ 2) + ‖z - kippenhahnClosestPoint u v‖ ^ 2 := by
  rw [mem_kippenhahnLine_iff] at hz
  rw [← re_sq_add_im_sq z, ← re_sq_add_im_sq (z - kippenhahnClosestPoint u v),
    Complex.sub_re, Complex.sub_im, kippenhahnClosestPoint_re, kippenhahnClosestPoint_im]
  field_simp [huv]; linear_combination -2 * (u ^ 2 + v ^ 2) * hz

/-- Every `z ∈ kippenhahnLine u v` (`u ^ 2 + v ^ 2 ≠ 0`) has norm at least
`1 / √(u ^ 2 + v ^ 2)`. -/
theorem one_div_sqrt_le_norm_of_mem_kippenhahnLine {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) {z : ℂ}
    (hz : z ∈ kippenhahnLine u v) :
    1 / Real.sqrt (u ^ 2 + v ^ 2) ≤ ‖z‖ := by
  have hpos := sq_add_sq_pos huv
  have hsq : (1 / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le, norm_sq_sub_kippenhahnClosestPoint huv hz]
    linarith [sq_nonneg ‖z - kippenhahnClosestPoint u v‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) hsq

/-- A point `z ∈ kippenhahnLine u v` (`u ^ 2 + v ^ 2 ≠ 0`) attains minimum norm
`1 / √(u ^ 2 + v ^ 2)` if and only if `z = kippenhahnClosestPoint u v`. -/
theorem norm_eq_one_div_sqrt_iff_eq_kippenhahnClosestPoint {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0)
    {z : ℂ} (hz : z ∈ kippenhahnLine u v) :
    ‖z‖ = 1 / Real.sqrt (u ^ 2 + v ^ 2) ↔ z = kippenhahnClosestPoint u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ norm_kippenhahnClosestPoint huv⟩
  have hpos := sq_add_sq_pos huv
  have hsq := norm_sq_sub_kippenhahnClosestPoint huv hz
  rw [h, div_pow, one_pow, Real.sq_sqrt hpos.le] at hsq
  have hzero : ‖z - kippenhahnClosestPoint u v‖ = 0 := sq_eq_zero_iff.mp (by linarith)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Euclidean distance from `0` to `kippenhahnLine u v` (`u ^ 2 + v ^ 2 ≠ 0`). -/
theorem infDist_zero_kippenhahnLine {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) :
    Metric.infDist (0 : ℂ) (kippenhahnLine u v) = 1 / Real.sqrt (u ^ 2 + v ^ 2) := by
  refine le_antisymm ?_ ?_
  · exact (Metric.infDist_le_dist_of_mem (kippenhahnClosestPoint_mem huv)).trans_eq
      (by rw [dist_zero_left, norm_kippenhahnClosestPoint huv])
  · exact (Metric.le_infDist ⟨_, kippenhahnClosestPoint_mem huv⟩).mpr fun z hz ↦ by
      rw [dist_zero_left]; exact one_div_sqrt_le_norm_of_mem_kippenhahnLine huv hz

/-- Injectivity of Kippenhahn dual coordinates: non-degenerate Kippenhahn lines coincide if and
only if their `(u, v)` coordinates coincide. -/
theorem kippenhahnLine_eq_kippenhahnLine_iff {u₁ v₁ u₂ v₂ : ℝ}
    (h₁ : u₁ ^ 2 + v₁ ^ 2 ≠ 0) (h₂ : u₂ ^ 2 + v₂ ^ 2 ≠ 0) :
    kippenhahnLine u₁ v₁ = kippenhahnLine u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun hL ↦ ?_, fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩
  have hdist : 1 / Real.sqrt (u₁ ^ 2 + v₁ ^ 2) = 1 / Real.sqrt (u₂ ^ 2 + v₂ ^ 2) := by
    rw [← infDist_zero_kippenhahnLine h₁, ← infDist_zero_kippenhahnLine h₂, hL]
  have hmem₂ : kippenhahnClosestPoint u₁ v₁ ∈ kippenhahnLine u₂ v₂ :=
    hL ▸ kippenhahnClosestPoint_mem h₁
  have hcp : kippenhahnClosestPoint u₁ v₁ = kippenhahnClosestPoint u₂ v₂ :=
    (norm_eq_one_div_sqrt_iff_eq_kippenhahnClosestPoint h₂ hmem₂).mp
      ((norm_kippenhahnClosestPoint h₁).trans hdist)
  have hpos₁ := sq_add_sq_pos h₁
  have hpos₂ := sq_add_sq_pos h₂
  have hsqrt : Real.sqrt (u₁ ^ 2 + v₁ ^ 2) = Real.sqrt (u₂ ^ 2 + v₂ ^ 2) := by
    rw [one_div, one_div] at hdist; exact inv_injective hdist
  have hS : u₁ ^ 2 + v₁ ^ 2 = u₂ ^ 2 + v₂ ^ 2 := by
    rw [← Real.sq_sqrt hpos₁.le, ← Real.sq_sqrt hpos₂.le, hsqrt]
  have hre := congrArg Complex.re hcp
  have him := congrArg Complex.im hcp
  simp only [kippenhahnClosestPoint_re, kippenhahnClosestPoint_im, hS] at hre him
  exact ⟨by field_simp [h₂] at hre; linarith, by field_simp [h₂] at him; linarith⟩

/-- The foot `(d : ℂ) * exp (I * φ)` lies on `normalLine φ d`. -/
theorem mul_exp_I_mem_normalLine (φ d : ℝ) :
    (d : ℂ) * Complex.exp (Complex.I * φ) ∈ normalLine φ d := by
  rw [mem_normalLine_iff, Complex.mul_re, Complex.mul_im, (exp_I_mul_ofReal_re_im φ).1,
    (exp_I_mul_ofReal_re_im φ).2, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination d * Real.cos_sq_add_sin_sq φ

/-- For `0 ≤ d`, the foot `(d : ℂ) * exp (I * φ)` has norm `d`. -/
theorem norm_mul_exp_I_of_nonneg (φ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ‖(d : ℂ) * Complex.exp (Complex.I * φ)‖ = d := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd, mul_comm Complex.I (φ : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Pythagorean orthogonal-decomposition identity along `normalLine φ d`. -/
theorem norm_sq_sub_mul_exp_I_of_mem_normalLine {φ d : ℝ} {z : ℂ} (hz : z ∈ normalLine φ d) :
    ‖z‖ ^ 2 = d ^ 2 + ‖z - (d : ℂ) * Complex.exp (Complex.I * φ)‖ ^ 2 := by
  rw [mem_normalLine_iff] at hz
  rw [← re_sq_add_im_sq z, ← re_sq_add_im_sq (z - (d : ℂ) * Complex.exp (Complex.I * φ)),
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    (exp_I_mul_ofReal_re_im φ).1, (exp_I_mul_ofReal_re_im φ).2, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination 2 * d * hz - d ^ 2 * Real.cos_sq_add_sin_sq φ

/-- Every point `z ∈ normalLine φ d` satisfies `d ≤ ‖z‖`. -/
theorem le_norm_of_mem_normalLine {φ d : ℝ} {z : ℂ} (hz : z ∈ normalLine φ d) :
    d ≤ ‖z‖ := by
  have hsq : d ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_sub_mul_exp_I_of_mem_normalLine hz]
    linarith [sq_nonneg ‖z - (d : ℂ) * Complex.exp (Complex.I * φ)‖]
  by_cases hd : 0 ≤ d
  · exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) hsq
  · linarith [norm_nonneg z]

/-- For `0 ≤ d`, `z ∈ normalLine φ d` attains minimum norm `d` if and only if
`z = (d : ℂ) * exp (I * φ)`. -/
theorem norm_eq_iff_eq_mul_exp_I_of_mem_normalLine {φ d : ℝ} (hd : 0 ≤ d) {z : ℂ}
    (hz : z ∈ normalLine φ d) :
    ‖z‖ = d ↔ z = (d : ℂ) * Complex.exp (Complex.I * φ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ norm_mul_exp_I_of_nonneg φ hd⟩
  have hsq := norm_sq_sub_mul_exp_I_of_mem_normalLine hz
  rw [h] at hsq
  have hzero : ‖z - (d : ℂ) * Complex.exp (Complex.I * φ)‖ = 0 := sq_eq_zero_iff.mp (by linarith)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- For `0 ≤ d`, the Euclidean distance from `0` to `normalLine φ d` equals `d`. -/
theorem infDist_zero_normalLine {φ d : ℝ} (hd : 0 ≤ d) :
    Metric.infDist (0 : ℂ) (normalLine φ d) = d := by
  refine le_antisymm ?_ ?_
  · exact (Metric.infDist_le_dist_of_mem (mul_exp_I_mem_normalLine φ d)).trans_eq
      (by rw [dist_zero_left, norm_mul_exp_I_of_nonneg φ hd])
  · exact (Metric.le_infDist ⟨_, mul_exp_I_mem_normalLine φ d⟩).mpr fun z hz ↦ by
      rw [dist_zero_left]; exact le_norm_of_mem_normalLine hz

/-! ### 2. Two-Dimensional Convex Frontier-Segment Support Lemma -/

private lemma eq_smul_of_ker {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) {v y : ℂ} (hv : v ≠ 0)
    (hfv : a * v.re + b * v.im = 0) (hfy : a * y.re + b * y.im = 0) :
    y = ((v.re * y.re + v.im * y.im) / (v.re ^ 2 + v.im ^ 2)) • v := by
  have hv_sq : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    rw [re_sq_add_im_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hdet_mul : (a ^ 2 + b ^ 2) * (v.re * y.im - v.im * y.re) = 0 := by
    linear_combination (a * y.im - b * y.re) * hfv - (a * v.im - b * v.re) * hfy
  have hdet : v.re * y.im - v.im * y.re = 0 := (mul_eq_zero.mp hdet_mul).resolve_left hab
  apply Complex.ext <;>
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
    field_simp [hv_sq]
  · linear_combination -v.im * hdet
  · linear_combination v.re * hdet

private lemma diam_segment_complex (w₁ w₂ : ℂ) : Metric.diam (segment ℝ w₁ w₂) = dist w₁ w₂ := by
  have hdist_le {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      dist (w₁ + s • (w₂ - w₁)) (w₁ + t • (w₂ - w₁)) ≤ dist w₁ w₂ := by
    have hsub : w₁ + s • (w₂ - w₁) - (w₁ + t • (w₂ - w₁)) = (s - t) • (w₂ - w₁) := by
      rw [sub_smul]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, dist_comm, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [hs.1, ht.2],
      by linarith [hs.2, ht.1]⟩)
  have hbdd : Bornology.IsBounded (segment ℝ w₁ w₂) := by
    rw [segment_eq_image']; refine Metric.isBounded_iff.mpr ⟨dist w₁ w₂, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; exact hdist_le hs ht
  refine le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_)
    (Metric.dist_le_diam_of_mem hbdd (left_mem_segment ℝ w₁ w₂) (right_mem_segment ℝ w₁ w₂))
  rw [segment_eq_image'] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx; obtain ⟨t, ht, rfl⟩ := hy
  exact hdist_le hs ht

/-- **Two-Dimensional Convex Frontier-Segment Support Lemma (half-plane support)**: if a closed
convex set `W ⊆ ℂ` contains a non-degenerate segment `segment ℝ z₁ z₂` (`z₁ ≠ z₂`) inside
`frontier W ∩ {z | a * z.re + b * z.im = c}` (`a ^ 2 + b ^ 2 ≠ 0`), then `W` lies entirely on one
closed side of the affine line `{z | a * z.re + b * z.im = c}`. -/
theorem forall_le_or_forall_ge_of_segment_subset_frontier_inter {W : Set ℂ} (hW_conv : Convex ℝ W)
    (hW_closed : IsClosed W) {a b c : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) {z₁ z₂ : ℂ} (hz : z₁ ≠ z₂)
    (hseg : segment ℝ z₁ z₂ ⊆ frontier W ∩ {z : ℂ | a * z.re + b * z.im = c}) :
    (∀ z ∈ W, a * z.re + b * z.im ≤ c) ∨ (∀ z ∈ W, c ≤ a * z.re + b * z.im) := by
  by_contra! hnot; obtain ⟨⟨p, hpW, hcp⟩, ⟨q, hqW, hqc⟩⟩ := hnot
  have hz₁ := hseg (left_mem_segment ℝ z₁ z₂); have hz₂ := hseg (right_mem_segment ℝ z₁ z₂)
  have hz₁W : z₁ ∈ W := hW_closed.closure_eq ▸ frontier_subset_closure hz₁.1
  have hz₂W : z₂ ∈ W := hW_closed.closure_eq ▸ frontier_subset_closure hz₂.1
  let m : ℂ := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
  have hm_seg : m ∈ segment ℝ z₁ z₂ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm_fr : m ∈ frontier W := (hseg hm_seg).1
  have hm_L : a * m.re + b * m.im = c := (hseg hm_seg).2
  let v : ℂ := z₂ - z₁
  have hv : v ≠ 0 := sub_ne_zero.mpr hz.symm
  have hfv : a * v.re + b * v.im = 0 := by
    simp only [v, Complex.sub_re, Complex.sub_im]
    linarith [show a * z₁.re + b * z₁.im = c from hz₁.2,
      show a * z₂.re + b * z₂.im = c from hz₂.2]
  set fp : ℝ := a * p.re + b * p.im; set fq : ℝ := a * q.re + b * q.im
  have hfpq : 0 < fp - fq := by linarith
  let lam : ℝ := (fp - c) / (fp - fq)
  have hlam0 : 0 < lam := div_pos (by linarith) hfpq
  have hlam1 : 0 < 1 - lam := by
    have : 1 - lam = (c - fq) / (fp - fq) := by dsimp only [lam]; field_simp [hfpq.ne']; ring
    rw [this]; exact div_pos (by linarith) hfpq
  let r : ℂ := (1 - lam) • p + lam • q
  have hfr : a * (r - m).re + b * (r - m).im = 0 := by
    simp only [r, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    have hcomb : (1 - lam) * fp + lam * fq = c := by
      dsimp only [lam]; field_simp [hfpq.ne']; ring
    linarith [hm_L, hcomb]
  set τ : ℝ := (v.re * (r - m).re + v.im * (r - m).im) / (v.re ^ 2 + v.im ^ 2)
  have hrm : r - m = τ • v := eq_smul_of_ker hab hv hfv hfr
  let ε : ℝ := 1 / (8 * (1 + |τ|))
  have hden_pos : 0 < 8 * (1 + |τ|) := by positivity
  have hε_pos : 0 < ε := div_pos zero_lt_one hden_pos
  have hε_le : ε ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg τ])
  have hετ : |ε * τ| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos hε_pos]; dsimp only [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; linarith [abs_nonneg τ]
  let μ : ℝ := min lam (1 - lam) / 2
  have hμ_pos : 0 < μ := half_pos (lt_min hlam0 hlam1)
  let c₂ : ℂ → ℝ := fun z ↦ (a * (z - m).re + b * (z - m).im) / (fp - fq)
  let c₁ : ℂ → ℝ := fun z ↦
    (v.re * (z - m - c₂ z • (p - q)).re + v.im * (z - m - c₂ z • (p - q)).im) /
      (v.re ^ 2 + v.im ^ 2)
  have hc₂_cont : Continuous c₂ := by fun_prop
  have hc₁_cont : Continuous c₁ := by
    dsimp only [c₁]; refine Continuous.div_const ?_ _
    have hsub_cont : Continuous (fun z : ℂ ↦ z - m - c₂ z • (p - q)) :=
      (continuous_id.sub continuous_const).sub (hc₂_cont.smul continuous_const)
    exact (continuous_const.mul (Complex.continuous_re.comp hsub_cont)).add
      (continuous_const.mul (Complex.continuous_im.comp hsub_cont))
  let U : Set ℂ := c₁ ⁻¹' Ioo (-3 / 32 : ℝ) (3 / 32) ∩ c₂ ⁻¹' Ioo (-(ε * μ)) (ε * μ)
  have hm_U : m ∈ U := by
    refine ⟨?_, ?_⟩
    · change c₁ m ∈ Ioo (-3 / 32 : ℝ) (3 / 32)
      have hc₂m : c₂ m = 0 := by simp [c₂]
      simp only [c₁, hc₂m, sub_self, zero_smul, Complex.zero_re, Complex.zero_im, mul_zero,
        add_zero, zero_div, mem_Ioo]; norm_num
    · change c₂ m ∈ Ioo (-(ε * μ)) (ε * μ)
      simp only [c₂, sub_self, Complex.zero_re, Complex.zero_im, mul_zero, add_zero, zero_div,
        mem_Ioo]
      exact ⟨neg_lt_zero.mpr (mul_pos hε_pos hμ_pos), mul_pos hε_pos hμ_pos⟩
  have hU_sub : U ⊆ W := by
    intro z ⟨hz₁_in, hz₂_in⟩; rw [mem_preimage, mem_Ioo] at hz₁_in hz₂_in
    have hker : a * (z - m - c₂ z • (p - q)).re + b * (z - m - c₂ z • (p - q)).im = 0 := by
      simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hfd : a * (p.re - q.re) + b * (p.im - q.im) = fp - fq := by dsimp only [fp, fq]; ring
      have hc₂_eq : c₂ z * (fp - fq) = a * (z.re - m.re) + b * (z.im - m.im) :=
        div_mul_cancel₀ _ hfpq.ne'
      linarith [hfd, hc₂_eq]
    have hz_decomp : z = m + c₁ z • v + c₂ z • (p - q) := by
      calc z = m + (z - m - c₂ z • (p - q)) + c₂ z • (p - q) := by abel
        _ = m + c₁ z • v + c₂ z • (p - q) := by rw [eq_smul_of_ker hab hv hfv hker]
    let δ₁ : ℝ := (c₁ z - ε * τ) / (1 - ε); let δ₂ : ℝ := c₂ z / ε
    have h1ε : 0 < 1 - ε := by linarith
    have hδ₁_abs : |δ₁| ≤ 1 / 4 := by
      dsimp only [δ₁]; rw [abs_div, abs_of_pos h1ε, div_le_iff₀ h1ε]
      have h_abs := abs_sub (c₁ z) (ε * τ)
      have hc₁_abs : |c₁ z| ≤ 3 / 32 := abs_le.mpr ⟨by linarith [hz₁_in.1], hz₁_in.2.le⟩
      linarith
    have hw₁ : m + δ₁ • v ∈ W := by
      have heq : m + δ₁ • v = (1 / 2 - δ₁) • z₁ + (1 / 2 + δ₁) • z₂ := by dsimp only [m, v]; module
      rw [heq]; obtain ⟨h1, h2⟩ := abs_le.mp hδ₁_abs
      exact hW_conv hz₁W hz₂W (by linarith) (by linarith) (by ring)
    have hδ₂_abs : |δ₂| < μ := by
      dsimp only [δ₂]; rw [abs_div, abs_of_pos hε_pos, div_lt_iff₀ hε_pos, mul_comm]
      exact abs_lt.mpr hz₂_in
    have hw₂ : r + δ₂ • (p - q) ∈ W := by
      have heq : r + δ₂ • (p - q) = (1 - lam + δ₂) • p + (lam - δ₂) • q := by
        dsimp only [r]; module
      rw [heq]; obtain ⟨h1, h2⟩ := abs_lt.mp hδ₂_abs
      have hμ_le1 : μ ≤ lam := by dsimp only [μ]; linarith [min_le_left lam (1 - lam)]
      have hμ_le2 : μ ≤ 1 - lam := by dsimp only [μ]; linarith [min_le_right lam (1 - lam)]
      exact hW_conv hpW hqW (by linarith) (by linarith) (by ring)
    have hcomb : (1 - ε) • (m + δ₁ • v) + ε • (r + δ₂ • (p - q)) = z := by
      have hr_eq : r = m + τ • v := eq_add_of_sub_eq' hrm
      have h1 : (1 - ε) * δ₁ + ε * τ = c₁ z := by dsimp only [δ₁]; field_simp [h1ε.ne']; ring
      have h2 : ε * δ₂ = c₂ z := mul_div_cancel₀ (c₂ z) hε_pos.ne'
      rw [hr_eq, hz_decomp]
      calc (1 - ε) • (m + δ₁ • v) + ε • (m + τ • v + δ₂ • (p - q))
          = ((1 - ε) + ε) • m + ((1 - ε) * δ₁ + ε * τ) • v + (ε * δ₂) • (p - q) := by module
        _ = m + c₁ z • v + c₂ z • (p - q) := by rw [sub_add_cancel, one_smul, h1, h2]
    exact hcomb ▸ hW_conv hw₁ hw₂ h1ε.le hε_pos.le (sub_add_cancel 1 ε)
  exact hm_fr.2 (mem_interior.mpr ⟨U, hU_sub,
    (isOpen_Ioo.preimage hc₁_cont).inter (isOpen_Ioo.preimage hc₂_cont), hm_U⟩)

/-- **Two-Dimensional Convex Frontier-Segment Support Lemma (frontier-line equality)**: under the
hypotheses of `forall_le_or_forall_ge_of_segment_subset_frontier_inter`, every point of `W` on the
line `{z | a * z.re + b * z.im = c}` lies in `frontier W`. -/
theorem frontier_inter_affineLine_eq_inter_of_segment_subset {W : Set ℂ} (hW_conv : Convex ℝ W)
    (hW_closed : IsClosed W) {a b c : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) {z₁ z₂ : ℂ} (hz : z₁ ≠ z₂)
    (hseg : segment ℝ z₁ z₂ ⊆ frontier W ∩ {z : ℂ | a * z.re + b * z.im = c}) :
    frontier W ∩ {z : ℂ | a * z.re + b * z.im = c} =
      W ∩ {z : ℂ | a * z.re + b * z.im = c} := by
  have hsupp :=
    forall_le_or_forall_ge_of_segment_subset_frontier_inter hW_conv hW_closed hab hz hseg
  refine Subset.antisymm
    (inter_subset_inter_left _ fun _ hx ↦
      hW_closed.closure_eq ▸ frontier_subset_closure hx)
    fun z ⟨hzW, hzL⟩ ↦ ⟨⟨subset_closure hzW, fun hint ↦ ?_⟩, hzL⟩
  obtain ⟨U, hUW, hU_open, hzU⟩ := mem_interior.mp hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
  let nvec : ℂ := ⟨a, b⟩
  have hn_pos : 0 < ‖nvec‖ := by
    have hsq : ‖nvec‖ ^ 2 = a ^ 2 + b ^ 2 := (re_sq_add_im_sq nvec).symm
    exact norm_pos_iff.mpr fun h0 ↦ hab (by rw [← hsq, h0, norm_zero, zero_pow two_ne_zero])
  let δ : ℝ := r / (2 * ‖nvec‖)
  have hδ_pos : 0 < δ := div_pos hr (mul_pos zero_lt_two hn_pos)
  have hδ_norm : ‖δ • nvec‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]; dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos zero_lt_two hn_pos)]
    nlinarith [hr, hn_pos]
  have hp_mem : z + δ • nvec ∈ W :=
    hUW (hball (by rw [Metric.mem_ball, dist_self_add_left]; exact hδ_norm))
  have hq_mem : z - δ • nvec ∈ W :=
    hUW (hball (by rw [Metric.mem_ball, dist_self_sub_left]; exact hδ_norm))
  have hS := sq_add_sq_pos hab
  have hp_val : a * (z + δ • nvec).re + b * (z + δ • nvec).im = c + δ * (a ^ 2 + b ^ 2) := by
    simp only [nvec, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linarith [show a * z.re + b * z.im = c from hzL]
  have hq_val : a * (z - δ • nvec).re + b * (z - δ • nvec).im = c - δ * (a ^ 2 + b ^ 2) := by
    simp only [nvec, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linarith [show a * z.re + b * z.im = c from hzL]
  rcases hsupp with hle | hge
  · linarith [hle _ hp_mem, hp_val, mul_pos hδ_pos hS]
  · linarith [hge _ hq_mem, hq_val, mul_pos hδ_pos hS]

/-- **Two-Dimensional Convex Frontier-Segment Support Lemma (compact chord characterization)**: if
`W ⊆ ℂ` is compact and convex and contains a non-degenerate segment in
`frontier W ∩ {z | a * z.re + b * z.im = c}` (`a ^ 2 + b ^ 2 ≠ 0`), then both
`frontier W ∩ {z | a * z.re + b * z.im = c}` and `W ∩ {z | a * z.re + b * z.im = c}` equal a single
maximal segment `segment ℝ w₁ w₂` (`w₁ ≠ w₂`) of Euclidean diameter `dist w₁ w₂`. -/
theorem exists_frontier_inter_eq_segment_of_isCompact {W : Set ℂ} (hW_conv : Convex ℝ W)
    (hW_compact : IsCompact W) {a b c : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) {z₁ z₂ : ℂ} (hz : z₁ ≠ z₂)
    (hseg : segment ℝ z₁ z₂ ⊆ frontier W ∩ {z : ℂ | a * z.re + b * z.im = c}) :
    ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
      frontier W ∩ {z : ℂ | a * z.re + b * z.im = c} = segment ℝ w₁ w₂ ∧
      W ∩ {z : ℂ | a * z.re + b * z.im = c} = segment ℝ w₁ w₂ ∧
      Metric.diam (frontier W ∩ {z : ℂ | a * z.re + b * z.im = c}) = dist w₁ w₂ := by
  let L : Set ℂ := {z : ℂ | a * z.re + b * z.im = c}
  have hfr_eq : frontier W ∩ L = W ∩ L :=
    frontier_inter_affineLine_eq_inter_of_segment_subset hW_conv hW_compact.isClosed hab hz hseg
  have hL_closed : IsClosed L := isClosed_eq
    ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
    continuous_const
  have hL_conv : Convex ℝ L := fun x hx y hy s t _ _ hst ↦ by
    simp only [L, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
    linear_combination s * hx + t * hy + c * hst
  let K : Set ℂ := W ∩ L
  have hK_compact : IsCompact K := hW_compact.inter_right hL_closed
  have hK_conv : Convex ℝ K := hW_conv.inter hL_conv
  have hz₁K : z₁ ∈ K := by
    have h := hseg (left_mem_segment ℝ z₁ z₂)
    change z₁ ∈ frontier W ∩ L at h
    rw [hfr_eq] at h; exact h
  have hz₂K : z₂ ∈ K := by
    have h := hseg (right_mem_segment ℝ z₁ z₂)
    change z₂ ∈ frontier W ∩ L at h
    rw [hfr_eq] at h; exact h
  let v : ℂ := z₂ - z₁; have hv : v ≠ 0 := sub_ne_zero.mpr hz.symm
  have hv_sq : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    rw [re_sq_add_im_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hfv : a * v.re + b * v.im = 0 := by
    simp only [v, Complex.sub_re, Complex.sub_im]
    linarith [show a * z₁.re + b * z₁.im = c from hz₁K.2,
      show a * z₂.re + b * z₂.im = c from hz₂K.2]
  let g : ℂ → ℝ := fun z ↦ (v.re * (z - z₁).re + v.im * (z - z₁).im) / (v.re ^ 2 + v.im ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_param {z : ℂ} (hzL : z ∈ L) : z = z₁ + g z • v := by
    have hfy : a * (z - z₁).re + b * (z - z₁).im = 0 := by
      simp only [Complex.sub_re, Complex.sub_im]; linarith [show a * z.re + b * z.im = c from hzL,
        show a * z₁.re + b * z₁.im = c from hz₁K.2]
    exact eq_add_of_sub_eq' (eq_smul_of_ker hab hv hfv hfy)
  have hgz₁ : g z₁ = 0 := by simp [g]
  have hgz₂ : g z₂ = 1 := by
    simp only [g, v, Complex.sub_re, Complex.sub_im]
    have hsq_eq : (z₂.re - z₁.re) * (z₂.re - z₁.re) + (z₂.im - z₁.im) * (z₂.im - z₁.im) =
        (z₂.re - z₁.re) ^ 2 + (z₂.im - z₁.im) ^ 2 := by ring
    rw [hsq_eq]; exact div_self hv_sq
  have hI_compact : IsCompact (g '' K) := hK_compact.image hg_cont
  have hI_ne : (g '' K).Nonempty := ⟨g z₁, mem_image_of_mem g hz₁K⟩
  set t₁ : ℝ := sInf (g '' K); set t₂ : ℝ := sSup (g '' K)
  have ht₁_le : t₁ ≤ 0 := hgz₁ ▸ csInf_le hI_compact.bddBelow (mem_image_of_mem g hz₁K)
  have ht₂_ge : 1 ≤ t₂ := hgz₂ ▸ le_csSup hI_compact.bddAbove (mem_image_of_mem g hz₂K)
  have ht_lt : t₁ < t₂ := by linarith
  obtain ⟨w₁, hw₁K, hgw₁⟩ := hI_compact.sInf_mem hI_ne
  obtain ⟨w₂, hw₂K, hgw₂⟩ := hI_compact.sSup_mem hI_ne
  have hw₁_eq : w₁ = z₁ + t₁ • v := by change g w₁ = t₁ at hgw₁; rw [← hgw₁]; exact hg_param hw₁K.2
  have hw₂_eq : w₂ = z₁ + t₂ • v := by change g w₂ = t₂ at hgw₂; rw [← hgw₂]; exact hg_param hw₂K.2
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ by
    have hsub : (t₂ - t₁) • v = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (by linear_combination hw₂_eq.symm.trans (heq ▸ hw₁_eq))
    exact (sub_ne_zero.mpr ht_lt.ne') ((smul_eq_zero.mp hsub).resolve_right hv)
  have hK_seg : K = segment ℝ w₁ w₂ := by
    refine Subset.antisymm (fun z hzK ↦ ?_) (hK_conv.segment_subset hw₁K hw₂K)
    have hlo : t₁ ≤ g z := csInf_le hI_compact.bddBelow (mem_image_of_mem g hzK)
    have hhi : g z ≤ t₂ := le_csSup hI_compact.bddAbove (mem_image_of_mem g hzK)
    let θ : ℝ := (g z - t₁) / (t₂ - t₁)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : 0 ≤ 1 - θ := by
      have : 1 - θ = (t₂ - g z) / (t₂ - t₁) := by
        dsimp only [θ]; field_simp [(sub_pos.mpr ht_lt).ne']; ring
      rw [this]; exact div_nonneg (by linarith) (by linarith)
    refine ⟨1 - θ, θ, hθ1, hθ0, sub_add_cancel 1 θ, ?_⟩
    rw [hw₁_eq, hw₂_eq, hg_param hzK.2]
    have hlin : (1 - θ) * t₁ + θ * t₂ = g z := by
      dsimp only [θ]; field_simp [(sub_pos.mpr ht_lt).ne']; ring
    calc (1 - θ) • (z₁ + t₁ • v) + θ • (z₁ + t₂ • v)
        = ((1 - θ) + θ) • z₁ + ((1 - θ) * t₁ + θ * t₂) • v := by module
      _ = z₁ + g z • v := by rw [sub_add_cancel, one_smul, hlin]
  exact ⟨w₁, w₂, hw_ne, hfr_eq.trans hK_seg, hK_seg,
    by rw [show frontier W ∩ L = K from hfr_eq, hK_seg, diam_segment_complex]⟩

end PaperLib.Complex

namespace PaperLib.Matrix

open _root_.Matrix
open PaperLib.Complex

/-! ### 3. Flat Portions of `Matrix.numericalRange` and Support Specializations -/

section FlatPortions

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_segment_frontier_image_iff (e : ℂ ≃L[ℝ] ℂ) (W L : Set ℂ) :
    (∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧ segment ℝ w₁ w₂ ⊆ frontier (e '' W) ∩ (e '' L)) ↔
      (∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ segment ℝ z₁ z₂ ⊆ frontier W ∩ L) := by
  have hfr : frontier (e '' W) = e '' frontier W := e.toHomeomorph.image_frontier W |>.symm
  rw [hfr, ← image_inter e.injective]
  let f : ℂ →ᵃ[ℝ] ℂ := e.toLinearEquiv.toLinearMap.toAffineMap
  have hf : (f : ℂ → ℂ) = (e : ℂ → ℂ) := by rfl
  constructor
  · rintro ⟨w₁, w₂, hw, hsub⟩
    refine ⟨e.symm w₁, e.symm w₂, fun h ↦ hw (e.symm.injective h), fun z hz ↦ ?_⟩
    have himg : e z ∈ segment ℝ w₁ w₂ := by
      rw [← show e (e.symm w₁) = w₁ from e.apply_symm_apply w₁,
        ← show e (e.symm w₂) = w₂ from e.apply_symm_apply w₂, ← hf, ← image_segment ℝ f]
      exact mem_image_of_mem f hz
    obtain ⟨u, hu, heu⟩ := hsub himg; rwa [← e.injective heu]
  · rintro ⟨z₁, z₂, hz, hsub⟩
    refine ⟨e z₁, e z₂, fun h ↦ hz (e.injective h), ?_⟩
    rw [← hf, ← image_segment ℝ f]; exact image_mono hsub

/-- A square complex matrix `A` has a **flat portion** on `L : Set ℂ` if a non-degenerate closed
line segment `segment ℝ z₁ z₂` (`z₁ ≠ z₂`) lies in `frontier A.numericalRange ∩ L`. -/
def HasFlatPortionOn (A : Matrix n n ℂ) (L : Set ℂ) : Prop :=
  ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ segment ℝ z₁ z₂ ⊆ frontier A.numericalRange ∩ L

/-- Definitional expansion of `PaperLib.Matrix.HasFlatPortionOn`. -/
theorem hasFlatPortionOn_def (A : Matrix n n ℂ) (L : Set ℂ) :
    HasFlatPortionOn A L =
      (∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ segment ℝ z₁ z₂ ⊆ frontier A.numericalRange ∩ L) := by rfl

/-- Characterization of `PaperLib.Matrix.HasFlatPortionOn`. -/
@[grind =]
theorem hasFlatPortionOn_iff {A : Matrix n n ℂ} {L : Set ℂ} :
    HasFlatPortionOn A L ↔
      ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ segment ℝ z₁ z₂ ⊆ frontier A.numericalRange ∩ L := by exact Iff.rfl

/-- Unitary similarity `Uᴴ * A * U` preserves flat portions on every set `L`. -/
theorem hasFlatPortionOn_conjTranspose_mul_mul_unitary_iff {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {A : Matrix n n ℂ} {L : Set ℂ} :
    HasFlatPortionOn (Uᴴ * A * U) L ↔ HasFlatPortionOn A L := by
  simp only [hasFlatPortionOn_iff, numericalRange_conjTranspose_mul_mul_unitary hU A]

/-- Unitary similarity `U * A * Uᴴ` preserves flat portions on every set `L`. -/
theorem hasFlatPortionOn_mul_mul_conjTranspose_unitary_iff {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {A : Matrix n n ℂ} {L : Set ℂ} :
    HasFlatPortionOn (U * A * Uᴴ) L ↔ HasFlatPortionOn A L := by
  have hU' : Uᴴ ∈ unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  simpa [conjTranspose_conjTranspose] using
    hasFlatPortionOn_conjTranspose_mul_mul_unitary_iff hU' (A := A) (L := L)

/-- Conjugate-transpose symmetry of `PaperLib.Matrix.HasFlatPortionOn`. -/
theorem hasFlatPortionOn_conjTranspose_iff {A : Matrix n n ℂ} {L : Set ℂ} :
    HasFlatPortionOn Aᴴ L ↔ HasFlatPortionOn A (star '' L) := by
  have hL : L = (Complex.conjCLE : ℂ → ℂ) '' (star '' L) := by
    ext z; simp only [mem_image, Complex.conjCLE_apply, Complex.star_def]
    refine ⟨fun hz ↦ ⟨(starRingEnd ℂ) z, ⟨z, hz, rfl⟩, Complex.conj_conj z⟩, ?_⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, hzw⟩
    rw [Complex.conj_conj] at hzw; exact hzw ▸ hw
  have hW : Aᴴ.numericalRange = (Complex.conjCLE : ℂ → ℂ) '' A.numericalRange := by
    ext z
    simp only [A.numericalRange_conjTranspose, mem_image, Complex.conjCLE_apply, Complex.star_def]
  rw [hasFlatPortionOn_iff, hasFlatPortionOn_iff, hW]
  conv_lhs => rw [hL]
  exact exists_segment_frontier_image_iff Complex.conjCLE A.numericalRange (star '' L)

/-- Nonzero complex scalar equivariance of `PaperLib.Matrix.HasFlatPortionOn`. -/
theorem hasFlatPortionOn_smul_image_iff {α : ℂ} (hα : α ≠ 0) {A : Matrix n n ℂ} {L : Set ℂ} :
    HasFlatPortionOn (α • A) ((α * ·) '' L) ↔ HasFlatPortionOn A L := by
  let f : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := (α * ·)
      invFun := (α⁻¹ * ·)
      left_inv := fun z ↦ by simp [hα]
      right_inv := fun z ↦ by simp [hα]
      map_add' := fun x y ↦ mul_add α x y
      map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring }
  let e : ℂ ≃L[ℝ] ℂ := f.toContinuousLinearEquivOfBounds ‖α‖ ‖α⁻¹‖
    (fun z ↦ by simp [f]) (fun z ↦ by simp [f])
  have he : (e : ℂ → ℂ) = (α * ·) := by rfl
  rw [hasFlatPortionOn_iff, hasFlatPortionOn_iff, numericalRange_smul, ← he]
  exact exists_segment_frontier_image_iff e A.numericalRange L

/-- Rotation equivariance of `PaperLib.Matrix.HasFlatPortionOn`: scaling `A` by `exp (I * t)`
rotates flat portions by `exp (I * t)`. -/
theorem hasFlatPortionOn_exp_I_smul_image_iff (t : ℝ) (A : Matrix n n ℂ) (L : Set ℂ) :
    HasFlatPortionOn (Complex.exp (Complex.I * t) • A)
        ((Complex.exp (Complex.I * t) * ·) '' L) ↔ HasFlatPortionOn A L :=
  hasFlatPortionOn_smul_image_iff (Complex.exp_ne_zero _)

/-- Rotation equivariance of `PaperLib.Matrix.HasFlatPortionOn` along
`PaperLib.Complex.normalLine`. -/
theorem hasFlatPortionOn_exp_I_smul_normalLine_iff (t φ d : ℝ) (A : Matrix n n ℂ) :
    HasFlatPortionOn (Complex.exp (Complex.I * t) • A) (Complex.normalLine (φ + t) d) ↔
      HasFlatPortionOn A (Complex.normalLine φ d) := by
  rw [← Complex.image_exp_I_mul_normalLine t φ d]
  exact hasFlatPortionOn_exp_I_smul_image_iff t A (Complex.normalLine φ d)

/-- Rotation equivariance of `PaperLib.Matrix.HasFlatPortionOn` along
`PaperLib.Complex.kippenhahnLine`. -/
theorem hasFlatPortionOn_exp_I_smul_kippenhahnLine_iff (t u v : ℝ) (A : Matrix n n ℂ) :
    HasFlatPortionOn (Complex.exp (Complex.I * t) • A)
        (Complex.kippenhahnLine (u * Real.cos t - v * Real.sin t)
          (u * Real.sin t + v * Real.cos t)) ↔
      HasFlatPortionOn A (Complex.kippenhahnLine u v) := by
  rw [← Complex.image_exp_I_mul_kippenhahnLine t u v]
  exact hasFlatPortionOn_exp_I_smul_image_iff t A (Complex.kippenhahnLine u v)

/-- If `0 ∈ A.numericalRange` and `0 < d`, any flat portion of `A` on
`PaperLib.Complex.normalLine φ d` is an outer support line: `z.re * cos φ + z.im * sin φ ≤ d` for
all `z ∈ A.numericalRange`. -/
theorem HasFlatPortionOn.le_of_zero_mem_normalLine {A : Matrix n n ℂ} {φ d : ℝ}
    (h0 : (0 : ℂ) ∈ A.numericalRange) (hd : 0 < d)
    (hflat : HasFlatPortionOn A (Complex.normalLine φ d)) {z : ℂ} (hz : z ∈ A.numericalRange) :
    z.re * Real.cos φ + z.im * Real.sin φ ≤ d := by
  obtain ⟨z₁, z₂, hne, hseg⟩ := hflat
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 ≠ 0 := by
    rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero
  have hseg' : segment ℝ z₁ z₂ ⊆
      frontier A.numericalRange ∩ {w : ℂ | Real.cos φ * w.re + Real.sin φ * w.im = d} :=
    fun w hw ↦ ⟨(hseg hw).1, by
      have hL := (hseg hw).2; rw [Complex.mem_normalLine_iff] at hL
      simp only [mem_ofPred_eq]; linarith⟩
  rcases Complex.forall_le_or_forall_ge_of_segment_subset_frontier_inter A.convex_numericalRange
      A.isCompact_numericalRange.isClosed htrig hne hseg' with hle | hge
  · linarith [hle z hz]
  · have h0_ge := hge 0 h0
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero] at h0_ge
    linarith

/-- If `0 ∈ A.numericalRange` and `u ^ 2 + v ^ 2 ≠ 0`, any flat portion of `A` on
`PaperLib.Complex.kippenhahnLine u v` supports `A.numericalRange` on the origin side
`0 ≤ u * z.re + v * z.im + 1`. -/
theorem HasFlatPortionOn.nonneg_of_zero_mem_kippenhahnLine {A : Matrix n n ℂ} {u v : ℝ}
    (h0 : (0 : ℂ) ∈ A.numericalRange) (huv : u ^ 2 + v ^ 2 ≠ 0)
    (hflat : HasFlatPortionOn A (Complex.kippenhahnLine u v)) {z : ℂ}
    (hz : z ∈ A.numericalRange) :
    0 ≤ u * z.re + v * z.im + 1 := by
  obtain ⟨z₁, z₂, hne, hseg⟩ := hflat
  have hseg' : segment ℝ z₁ z₂ ⊆
      frontier A.numericalRange ∩ {w : ℂ | u * w.re + v * w.im = -1} :=
    fun w hw ↦ ⟨(hseg hw).1, by
      have hL := (hseg hw).2; rw [Complex.mem_kippenhahnLine_iff] at hL
      simp only [mem_ofPred_eq]; linarith⟩
  rcases Complex.forall_le_or_forall_ge_of_segment_subset_frontier_inter A.convex_numericalRange
      A.isCompact_numericalRange.isClosed huv hne hseg' with hle | hge
  · have h0_le := hle 0 h0
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero] at h0_le
    linarith
  · linarith [hge z hz]

/-- Every flat portion of `A` on `PaperLib.Complex.normalLine φ d` cuts out a unique maximal
boundary chord `segment ℝ w₁ w₂` (`w₁ ≠ w₂`) of diameter `dist w₁ w₂`. -/
theorem HasFlatPortionOn.exists_segment_normalLine {A : Matrix n n ℂ} {φ d : ℝ}
    (hflat : HasFlatPortionOn A (Complex.normalLine φ d)) :
    ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
      frontier A.numericalRange ∩ Complex.normalLine φ d = segment ℝ w₁ w₂ ∧
      A.numericalRange ∩ Complex.normalLine φ d = segment ℝ w₁ w₂ ∧
      Metric.diam (frontier A.numericalRange ∩ Complex.normalLine φ d) = dist w₁ w₂ := by
  obtain ⟨z₁, z₂, hne, hseg⟩ := hflat
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 ≠ 0 := by
    rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero
  have hL : Complex.normalLine φ d = {w : ℂ | Real.cos φ * w.re + Real.sin φ * w.im = d} := by
    ext w; simp only [Complex.mem_normalLine_iff, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hL] at hseg ⊢
  exact Complex.exists_frontier_inter_eq_segment_of_isCompact A.convex_numericalRange
    A.isCompact_numericalRange htrig hne hseg

/-- Every flat portion of `A` on `PaperLib.Complex.kippenhahnLine u v` (`u ^ 2 + v ^ 2 ≠ 0`) cuts
out a unique maximal boundary chord `segment ℝ w₁ w₂` (`w₁ ≠ w₂`) of diameter `dist w₁ w₂`. -/
theorem HasFlatPortionOn.exists_segment_kippenhahnLine {A : Matrix n n ℂ} {u v : ℝ}
    (huv : u ^ 2 + v ^ 2 ≠ 0) (hflat : HasFlatPortionOn A (Complex.kippenhahnLine u v)) :
    ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
      frontier A.numericalRange ∩ Complex.kippenhahnLine u v = segment ℝ w₁ w₂ ∧
      A.numericalRange ∩ Complex.kippenhahnLine u v = segment ℝ w₁ w₂ ∧
      Metric.diam (frontier A.numericalRange ∩ Complex.kippenhahnLine u v) = dist w₁ w₂ := by
  obtain ⟨z₁, z₂, hne, hseg⟩ := hflat
  have hL : Complex.kippenhahnLine u v = {w : ℂ | u * w.re + v * w.im = -1} := by
    ext w; simp only [Complex.mem_kippenhahnLine_iff, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hL] at hseg ⊢
  exact Complex.exists_frontier_inter_eq_segment_of_isCompact A.convex_numericalRange
    A.isCompact_numericalRange huv hne hseg

end FlatPortions

/-! ### 4. Eigenvector Flat-Portion Criterion and Sharpness Counterexample -/

section EigenvectorFlatCriterion

private lemma isHermitian_realPart {n : Type*} (A : Matrix n n ℂ) :
    (ℜ A : Matrix n n ℂ).IsHermitian := by
  simpa only [IsHermitian, ← star_eq_conjTranspose] using (ℜ A).property.star_eq

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_realPart_eq_ofReal_re (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, (ℜ A : Matrix n n ℂ).toEuclideanLin x⟫_ℂ = ((⟪x, A.toEuclideanLin x⟫_ℂ).re : ℂ) := by
  have hlin : (ℜ A : Matrix n n ℂ).toEuclideanLin x =
      (2 : ℂ)⁻¹ • (A.toEuclideanLin x + Aᴴ.toEuclideanLin x) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [realPart_apply_coe, star_eq_conjTranspose, toEuclideanLin, toLpLin_apply,
      Complex.real_smul, smul_mulVec]
  rw [hlin, inner_smul_right, inner_add_right, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]
  have hadj : ⟪A.toEuclideanLin x, x⟫_ℂ = star ⟪x, A.toEuclideanLin x⟫_ℂ := by
    rw [RCLike.star_def, inner_conj_symm]
  set z : ℂ := ⟪x, A.toEuclideanLin x⟫_ℂ
  rw [hadj]
  change (2 : ℂ)⁻¹ * (z + star z) = (z.re : ℂ)
  rw [Complex.star_def]; apply Complex.ext <;> simp; ring

private lemma re_inner_realPart (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (⟪x, (ℜ A : Matrix n n ℂ).toEuclideanLin x⟫_ℂ).re = (⟪x, A.toEuclideanLin x⟫_ℂ).re := by
  rw [inner_realPart_eq_ofReal_re, Complex.ofReal_re]

private lemma repr_eigenvectorBasis_toEuclideanLin {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ n) (i : n) :
    hH.eigenvectorBasis.repr (H.toEuclideanLin x) i =
      (hH.eigenvalues i : ℂ) * hH.eigenvectorBasis.repr x i := by
  set b := hH.eigenvectorBasis
  have hbi : H.toEuclideanLin (b i) = (hH.eigenvalues i : ℂ) • b i :=
    WithLp.ofLp_injective 2 (by simpa [Complex.coe_smul] using hH.mulVec_eigenvectorBasis i)
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  have hadj : ⟪b i, H.toEuclideanLin x⟫_ℂ = ⟪H.toEuclideanLin (b i), x⟫_ℂ := by
    conv_lhs => rw [← hH.eq, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj, hbi, inner_smul_left, Complex.conj_ofReal]

private lemma re_inner_eq_sum_eigenvalues_sq {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    (⟪x, H.toEuclideanLin x⟫_ℂ).re =
      ∑ i : n, hH.eigenvalues i * ‖hH.eigenvectorBasis.repr x i‖ ^ 2 := by
  set b := hH.eigenvectorBasis
  rw [← b.repr.inner_map_map x (H.toEuclideanLin x), PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, repr_eigenvectorBasis_toEuclideanLin hH x i]
  set c : ℂ := b.repr x i
  have hsq : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination hH.eigenvalues i * hsq

private lemma sum_sq_repr_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    ∑ i : n, ‖hH.eigenvectorBasis.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← EuclideanSpace.norm_sq_eq, hH.eigenvectorBasis.repr.norm_map]

private lemma forall_re_inner_le_iff_eigenvalues_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (d : ℝ) :
    (∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → (⟪x, H.toEuclideanLin x⟫_ℂ).re ≤ d) ↔
      ∀ i : n, hH.eigenvalues i ≤ d := by
  set b := hH.eigenvectorBasis
  refine ⟨fun h i ↦ ?_, fun h x hx ↦ ?_⟩
  · have hbi : H.toEuclideanLin (b i) = (hH.eigenvalues i : ℂ) • b i :=
      WithLp.ofLp_injective 2 (by simpa [Complex.coe_smul] using hH.mulVec_eigenvectorBasis i)
    have hnorm : ‖b i‖ = 1 := b.norm_eq_one i
    have hval := h (b i) hnorm
    rw [hbi, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow,
      mul_one, Complex.ofReal_re] at hval
    exact hval
  · rw [re_inner_eq_sum_eigenvalues_sq hH x]
    calc ∑ i : n, hH.eigenvalues i * ‖b.repr x i‖ ^ 2
        ≤ ∑ i : n, d * ‖b.repr x i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
      _ = d * ∑ i : n, ‖b.repr x i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = d := by rw [sum_sq_repr_eigenvectorBasis hH x, hx, one_pow, mul_one]

private lemma re_inner_eq_iff_toEuclideanLin_eq_smul {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {d : ℝ} (hub : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → (⟪x, H.toEuclideanLin x⟫_ℂ).re ≤ d)
    {ξ : EuclideanSpace ℂ n} (hξ : ‖ξ‖ = 1) :
    (⟪ξ, H.toEuclideanLin ξ⟫_ℂ).re = d ↔ H.toEuclideanLin ξ = (d : ℂ) • ξ := by
  set b := hH.eigenvectorBasis
  have heig_le := (forall_re_inner_le_iff_eigenvalues_le hH d).mp hub
  refine ⟨fun hre ↦ b.repr.injective ?_, fun heq ↦ ?_⟩
  · have h1 : ∑ i : n, ‖b.repr ξ i‖ ^ 2 = 1 := by
      have h := sum_sq_repr_eigenvectorBasis hH ξ; rwa [hξ, one_pow] at h
    have h2 : ∑ i : n, hH.eigenvalues i * ‖b.repr ξ i‖ ^ 2 = d :=
      (re_inner_eq_sum_eigenvalues_sq hH ξ).symm.trans hre
    have hsum_zero : ∑ i : n, (d - hH.eigenvalues i) * ‖b.repr ξ i‖ ^ 2 = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, mul_one, sub_self]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (heig_le i)) (sq_nonneg _)).mp hsum_zero
    ext i
    rw [repr_eigenvectorBasis_toEuclideanLin hH ξ i, map_smul, PiLp.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i)) with hdiff | hnorm
    · rw [sub_eq_zero.mp hdiff]
    · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm), mul_zero, mul_zero]
  · rw [heq, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ, RCLike.ofReal_one, one_pow,
      mul_one, Complex.ofReal_re]

/-- Kippenhahn's maximal-eigenvalue flat-portion witness for `M : Matrix n n ℂ` at normal angle `φ`
and offset `d`: `d` bounds `(⟪x, (exp (-I * φ) • M) x⟫_ℂ).re` on the unit sphere, and there exist
two unit `d`-eigenvectors `ξ₁, ξ₂` of `ℜ (exp (-I * φ) • M)` on which the quadratic form of
`exp (-I * φ) • M` takes distinct imaginary parts. -/
def HasMaxEigenFlatWitness (M : Matrix n n ℂ) (φ d : ℝ) : Prop :=
  (∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 →
      (⟪x, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin x⟫_ℂ).re ≤ d) ∧
    ∃ ξ₁ ξ₂ : EuclideanSpace ℂ n,
      ‖ξ₁‖ = 1 ∧ ‖ξ₂‖ = 1 ∧
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).toEuclideanLin ξ₁ = (d : ℂ) • ξ₁ ∧
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).toEuclideanLin ξ₂ = (d : ℂ) • ξ₂ ∧
      (⟪ξ₁, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₁⟫_ℂ).im ≠
        (⟪ξ₂, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₂⟫_ℂ).im

/-- Definitional expansion of `PaperLib.Matrix.HasMaxEigenFlatWitness`. -/
theorem hasMaxEigenFlatWitness_def (M : Matrix n n ℂ) (φ d : ℝ) :
    HasMaxEigenFlatWitness M φ d =
      ((∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 →
          (⟪x, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin x⟫_ℂ).re ≤ d) ∧
        ∃ ξ₁ ξ₂ : EuclideanSpace ℂ n,
          ‖ξ₁‖ = 1 ∧ ‖ξ₂‖ = 1 ∧
          (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).toEuclideanLin ξ₁ = (d : ℂ) • ξ₁ ∧
          (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).toEuclideanLin ξ₂ = (d : ℂ) • ξ₂ ∧
          (⟪ξ₁, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₁⟫_ℂ).im ≠
            (⟪ξ₂, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₂⟫_ℂ).im) := by rfl

/-- Unfolding equivalence for `PaperLib.Matrix.HasMaxEigenFlatWitness`. -/
@[grind =]
theorem hasMaxEigenFlatWitness_iff {M : Matrix n n ℂ} {φ d : ℝ} :
    HasMaxEigenFlatWitness M φ d ↔
      (∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 →
          (⟪x, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin x⟫_ℂ).re ≤ d) ∧
        ∃ ξ₁ ξ₂ : EuclideanSpace ℂ n,
          ‖ξ₁‖ = 1 ∧ ‖ξ₂‖ = 1 ∧
          (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).toEuclideanLin ξ₁ = (d : ℂ) • ξ₁ ∧
          (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).toEuclideanLin ξ₂ = (d : ℂ) • ξ₂ ∧
          (⟪ξ₁, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₁⟫_ℂ).im ≠
            (⟪ξ₂, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₂⟫_ℂ).im := by exact Iff.rfl

/-- Equivalence of `PaperLib.Matrix.HasMaxEigenFlatWitness` with `Nonempty n`, `IsGreatest` of the
eigenvalues of `ℜ (exp (-I * φ) • M)`, and `mulVec` unit eigenvectors. -/
theorem hasMaxEigenFlatWitness_iff_isGreatest_eigenvalues {M : Matrix n n ℂ} {φ d : ℝ}
    (hH : (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).IsHermitian := by
      simpa only [_root_.Matrix.IsHermitian, ← _root_.Matrix.star_eq_conjTranspose] using
        (_root_.realPart _).property.star_eq) :
    HasMaxEigenFlatWitness M φ d ↔
      Nonempty n ∧ IsGreatest (Set.range hH.eigenvalues) d ∧
        ∃ ξ₁ ξ₂ : EuclideanSpace ℂ n,
          ‖ξ₁‖ = 1 ∧ ‖ξ₂‖ = 1 ∧
          (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ) *ᵥ ξ₁.ofLp = (d : ℂ) • ξ₁.ofLp ∧
          (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ) *ᵥ ξ₂.ofLp = (d : ℂ) • ξ₂.ofLp ∧
          (⟪ξ₁, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₁⟫_ℂ).im ≠
            (⟪ξ₂, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₂⟫_ℂ).im := by
  let B : Matrix n n ℂ := Complex.exp (-Complex.I * φ) • M
  let H : Matrix n n ℂ := (ℜ B : Matrix n n ℂ)
  have hmulVec (ξ : EuclideanSpace ℂ n) :
      H.toEuclideanLin ξ = (d : ℂ) • ξ ↔ H *ᵥ ξ.ofLp = (d : ℂ) • ξ.ofLp :=
    ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩
  constructor
  · rintro ⟨hub, ξ₁, ξ₂, hξ₁, hξ₂, he₁, he₂, him⟩
    have hne : Nonempty n := by
      by_contra hn; have : IsEmpty n := not_nonempty_iff.mp hn
      simp [Subsingleton.elim ξ₁ 0] at hξ₁
    have hubH : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → (⟪x, H.toEuclideanLin x⟫_ℂ).re ≤ d :=
      fun x hx ↦ by rw [re_inner_realPart]; exact hub x hx
    have heig_le := (forall_re_inner_le_iff_eigenvalues_le hH d).mp hubH
    have hd_mem : d ∈ Set.range hH.eigenvalues := by
      by_contra hd_not
      have hsum := sum_sq_repr_eigenvectorBasis hH ξ₁; rw [hξ₁, one_pow] at hsum
      have hall0 : ∀ i : n, hH.eigenvectorBasis.repr ξ₁ i = 0 := fun i ↦ by
        have hrepr := repr_eigenvectorBasis_toEuclideanLin hH ξ₁ i
        rw [he₁, map_smul, PiLp.smul_apply, smul_eq_mul] at hrepr
        have hsub : ((hH.eigenvalues i - d : ℝ) : ℂ) * hH.eigenvectorBasis.repr ξ₁ i = 0 := by
          push_cast; linear_combination -hrepr
        exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr fun h0 ↦
          hd_not ⟨i, sub_eq_zero.mp h0⟩)
      simp only [hall0, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero] at hsum
      exact zero_ne_one hsum
    exact ⟨hne, ⟨hd_mem, by rintro _ ⟨i, rfl⟩; exact heig_le i⟩,
      ξ₁, ξ₂, hξ₁, hξ₂, (hmulVec ξ₁).mp he₁, (hmulVec ξ₂).mp he₂, him⟩
  · rintro ⟨_, ⟨_, hupper⟩, ξ₁, ξ₂, hξ₁, hξ₂, he₁, he₂, him⟩
    have hubH : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → (⟪x, H.toEuclideanLin x⟫_ℂ).re ≤ d :=
      (forall_re_inner_le_iff_eigenvalues_le hH d).mpr fun i ↦ hupper ⟨i, rfl⟩
    exact ⟨fun x hx ↦ by rw [← re_inner_realPart]; exact hubH x hx,
      ξ₁, ξ₂, hξ₁, hξ₂, (hmulVec ξ₁).mpr he₁, (hmulVec ξ₂).mpr he₂, him⟩

/-- **Kippenhahn's Eigenvector Flat-Portion Criterion (supporting normal line)**: `M` has a flat
portion on `PaperLib.Complex.normalLine φ d` and `M.numericalRange` lies in the half-plane
`{z | z.re * cos φ + z.im * sin φ ≤ d}` if and only if `M.HasMaxEigenFlatWitness φ d`. -/
theorem hasFlatPortionOn_normalLine_and_le_iff {M : Matrix n n ℂ} {φ d : ℝ} :
    HasFlatPortionOn M (Complex.normalLine φ d) ∧
        (∀ z ∈ M.numericalRange, z.re * Real.cos φ + z.im * Real.sin φ ≤ d) ↔
      HasMaxEigenFlatWitness M φ d := by
  let B : Matrix n n ℂ := Complex.exp (-Complex.I * φ) • M
  let H : Matrix n n ℂ := (ℜ B : Matrix n n ℂ)
  have hH : H.IsHermitian := isHermitian_realPart B
  have hBx_eq (x : EuclideanSpace ℂ n) :
      ⟪x, B.toEuclideanLin x⟫_ℂ = Complex.exp (-Complex.I * φ) * ⟪x, M.toEuclideanLin x⟫_ℂ := by
    simp [B, map_smul, inner_smul_right]
  have hrot_flat : HasFlatPortionOn M (Complex.normalLine φ d) ↔
      HasFlatPortionOn B (Complex.normalLine 0 d) := by
    have h := hasFlatPortionOn_exp_I_smul_normalLine_iff (-φ) φ d M
    have hexp : -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) := by push_cast; ring
    simpa only [add_neg_cancel, ← hexp] using h.symm
  have hrot_le : (∀ z ∈ M.numericalRange, z.re * Real.cos φ + z.im * Real.sin φ ≤ d) ↔
      ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → (⟪x, B.toEuclideanLin x⟫_ℂ).re ≤ d := by
    refine ⟨fun hle x hx ↦ ?_, fun hub z hz ↦ ?_⟩
    · rw [hBx_eq, Complex.re_exp_neg_I_mul]
      exact hle _ (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
      rw [← Complex.re_exp_neg_I_mul, ← hBx_eq]; exact hub x hx
  rw [hrot_flat, hrot_le, hasMaxEigenFlatWitness_iff]
  constructor
  · rintro ⟨⟨w₁, w₂, hw_ne, hseg⟩, hub⟩
    have hubH : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → (⟪x, H.toEuclideanLin x⟫_ℂ).re ≤ d :=
      fun x hx ↦ by rw [re_inner_realPart]; exact hub x hx
    have hw₁_in := hseg (left_mem_segment ℝ w₁ w₂); have hw₂_in := hseg (right_mem_segment ℝ w₁ w₂)
    have hw₁_W : w₁ ∈ B.numericalRange :=
      B.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hw₁_in.1
    have hw₂_W : w₂ ∈ B.numericalRange :=
      B.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hw₂_in.1
    have hw₁_re : w₁.re = d := by
      simpa only [Complex.normalLine_zero, mem_ofPred_eq] using hw₁_in.2
    have hw₂_re : w₂.re = d := by
      simpa only [Complex.normalLine_zero, mem_ofPred_eq] using hw₂_in.2
    have hw_im : w₁.im ≠ w₂.im := fun him ↦ hw_ne (Complex.ext (hw₁_re.trans hw₂_re.symm) him)
    obtain ⟨ξ₁, hξ₁, hBξ₁⟩ := mem_numericalRange_iff.mp hw₁_W
    obtain ⟨ξ₂, hξ₂, hBξ₂⟩ := mem_numericalRange_iff.mp hw₂_W
    have he₁ : H.toEuclideanLin ξ₁ = (d : ℂ) • ξ₁ :=
      (re_inner_eq_iff_toEuclideanLin_eq_smul hH hubH hξ₁).mp
        (by rw [re_inner_realPart, hBξ₁, hw₁_re])
    have he₂ : H.toEuclideanLin ξ₂ = (d : ℂ) • ξ₂ :=
      (re_inner_eq_iff_toEuclideanLin_eq_smul hH hubH hξ₂).mp
        (by rw [re_inner_realPart, hBξ₂, hw₂_re])
    exact ⟨hub, ξ₁, ξ₂, hξ₁, hξ₂, he₁, he₂, by rwa [hBξ₁, hBξ₂]⟩
  · rintro ⟨hub, ξ₁, ξ₂, hξ₁, hξ₂, he₁, he₂, him⟩
    have hubH : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → (⟪x, H.toEuclideanLin x⟫_ℂ).re ≤ d :=
      fun x hx ↦ by rw [re_inner_realPart]; exact hub x hx
    let w₁ : ℂ := ⟪ξ₁, B.toEuclideanLin ξ₁⟫_ℂ; let w₂ : ℂ := ⟪ξ₂, B.toEuclideanLin ξ₂⟫_ℂ
    have hw₁_re : w₁.re = d := by
      rw [← re_inner_realPart]; exact (re_inner_eq_iff_toEuclideanLin_eq_smul hH hubH hξ₁).mpr he₁
    have hw₂_re : w₂.re = d := by
      rw [← re_inner_realPart]; exact (re_inner_eq_iff_toEuclideanLin_eq_smul hH hubH hξ₂).mpr he₂
    refine ⟨⟨w₁, w₂, fun heq ↦ him (congrArg Complex.im heq), fun w hw ↦ ?_⟩, hub⟩
    have hw_W : w ∈ B.numericalRange := B.convex_numericalRange.segment_subset
      (mem_numericalRange_iff.mpr ⟨ξ₁, hξ₁, rfl⟩) (mem_numericalRange_iff.mpr ⟨ξ₂, hξ₂, rfl⟩) hw
    have hw_re : w.re = d := by
      rcases hw with ⟨a, b, _, _, hab, rfl⟩
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hw₁_re, hw₂_re]
      linear_combination d * hab
    refine ⟨⟨subset_closure hw_W, fun hint ↦ ?_⟩, by simpa using hw_re⟩
    obtain ⟨U, hUW, hU_open, hwU⟩ := mem_interior.mp hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open w hwU
    have hmem : w + ((r / 2 : ℝ) : ℂ) ∈ B.numericalRange := hUW (hball (by
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith))
    obtain ⟨x, hx, hBx⟩ := mem_numericalRange_iff.mp hmem
    have hle := hub x hx; rw [hBx, Complex.add_re, Complex.ofReal_re, hw_re] at hle; linarith

/-- **Kippenhahn's Eigenvector Flat-Portion Criterion (`0 ∈ W(M)`, `0 < d`)**: when
`0 ∈ M.numericalRange` and `0 < d`, `M` has a flat portion on `PaperLib.Complex.normalLine φ d`
if and only if `M.HasMaxEigenFlatWitness φ d`. -/
theorem hasFlatPortionOn_normalLine_of_zero_mem_iff {M : Matrix n n ℂ} {φ d : ℝ}
    (h0 : (0 : ℂ) ∈ M.numericalRange) (hd : 0 < d) :
    HasFlatPortionOn M (Complex.normalLine φ d) ↔ HasMaxEigenFlatWitness M φ d :=
  ⟨fun hflat ↦ hasFlatPortionOn_normalLine_and_le_iff.mp
      ⟨hflat, fun _ hz ↦ hflat.le_of_zero_mem_normalLine h0 hd hz⟩,
    fun h ↦ (hasFlatPortionOn_normalLine_and_le_iff.mpr h).1⟩

/-- **Unconditional Eigenvector Flat-Portion Criterion**: for every `M : Matrix n n ℂ` and every
normal line `PaperLib.Complex.normalLine φ d`, `HasFlatPortionOn M (Complex.normalLine φ d)` holds
if and only if `HasMaxEigenFlatWitness M φ d` or `HasMaxEigenFlatWitness M (φ + Real.pi) (-d)`. -/
theorem hasFlatPortionOn_normalLine_iff {M : Matrix n n ℂ} {φ d : ℝ} :
    HasFlatPortionOn M (Complex.normalLine φ d) ↔
      HasMaxEigenFlatWitness M φ d ∨ HasMaxEigenFlatWitness M (φ + Real.pi) (-d) := by
  constructor
  · intro hflat; obtain ⟨z₁, z₂, hne, hseg⟩ := hflat
    have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 ≠ 0 := by
      rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero
    have hseg' : segment ℝ z₁ z₂ ⊆
        frontier M.numericalRange ∩ {w : ℂ | Real.cos φ * w.re + Real.sin φ * w.im = d} :=
      fun w hw ↦ ⟨(hseg hw).1, by
        have hL := (hseg hw).2; rw [Complex.mem_normalLine_iff] at hL
        simp only [mem_ofPred_eq]; linarith⟩
    rcases Complex.forall_le_or_forall_ge_of_segment_subset_frontier_inter M.convex_numericalRange
        M.isCompact_numericalRange.isClosed htrig hne hseg' with hle | hge
    · exact Or.inl (hasFlatPortionOn_normalLine_and_le_iff.mp
        ⟨⟨z₁, z₂, hne, hseg⟩, fun z hz ↦ by linarith [hle z hz]⟩)
    · refine Or.inr (hasFlatPortionOn_normalLine_and_le_iff.mp
        ⟨(Complex.normalLine_add_pi φ d).symm ▸ ⟨z₁, z₂, hne, hseg⟩, fun z hz ↦ ?_⟩)
      rw [Real.cos_add_pi, Real.sin_add_pi]; linarith [hge z hz]
  · rintro (h | h)
    · exact (hasFlatPortionOn_normalLine_and_le_iff.mpr h).1
    · exact Complex.normalLine_add_pi φ d ▸ (hasFlatPortionOn_normalLine_and_le_iff.mpr h).1

/-- Polar Kippenhahn-line specialization of `hasFlatPortionOn_normalLine_of_zero_mem_iff`: when
`0 ∈ M.numericalRange` and `0 < r`, `M` has a flat portion on
`PaperLib.Complex.kippenhahnLine (r * cos θ) (r * sin θ)` iff
`HasMaxEigenFlatWitness M (θ + π) (1 / r)`. -/
theorem hasFlatPortionOn_kippenhahnLine_polar_of_zero_mem_iff {M : Matrix n n ℂ} {r θ : ℝ}
    (h0 : (0 : ℂ) ∈ M.numericalRange) (hr : 0 < r) :
    HasFlatPortionOn M (Complex.kippenhahnLine (r * Real.cos θ) (r * Real.sin θ)) ↔
      HasMaxEigenFlatWitness M (θ + Real.pi) (1 / r) := by
  rw [Complex.kippenhahnLine_polar r θ hr]
  exact hasFlatPortionOn_normalLine_of_zero_mem_iff h0 (one_div_pos.mpr hr)

/-- Concrete `Fin 3` sharpness witness for `0 ∈ M.numericalRange` in
`hasFlatPortionOn_normalLine_of_zero_mem_iff`: `M = diagonal ![3, 1, 1 + I]` has `0 ∉ W(M)` and a
flat portion on `PaperLib.Complex.normalLine 0 1` (`d = 1 > 0`), yet
`¬ HasMaxEigenFlatWitness M 0 1`. -/
theorem hasFlatPortionOn_normalLine_diagonal_fin_three :
    let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(3 : ℂ), 1, 1 + Complex.I]
    (0 : ℂ) ∉ M.numericalRange ∧
      HasFlatPortionOn M (Complex.normalLine 0 1) ∧
      ¬ HasMaxEigenFlatWitness M 0 1 := by
  dsimp only; let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(3 : ℂ), 1, 1 + Complex.I]
  have hre_ge_one {z : ℂ} (hz : z ∈ M.numericalRange) : 1 ≤ z.re := by
    rw [mem_numericalRange_iff_exists_dotProduct] at hz; obtain ⟨x, hx, rfl⟩ := hz
    have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x; rw [hx, one_pow, Fin.sum_univ_three] at h; exact h.symm
    have hmul_conj (w : ℂ) : (star w * w).re = ‖w‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    simp only [M, dotProduct, mulVec_diagonal, Fin.sum_univ_three, Pi.star_apply, cons_val_zero,
      cons_val_one, cons_val_two, Complex.add_re]
    have h0 : (star (x 0) * (3 * x 0)).re = 3 * ‖x 0‖ ^ 2 := by
      rw [show star (x 0) * (3 * x 0) = ((3 : ℝ) : ℂ) * (star (x 0) * x 0) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hmul_conj]
    have h1 : (star (x 1) * (1 * x 1)).re = ‖x 1‖ ^ 2 := by rw [one_mul]; exact hmul_conj (x 1)
    have h2 : (star (x 2) * ((1 + Complex.I) * x 2)).re = ‖x 2‖ ^ 2 := by
      rw [show star (x 2) * ((1 + Complex.I) * x 2) = (1 + Complex.I) * (star (x 2) * x 2) by ring,
        show star (x 2) * x 2 = ((‖x 2‖ ^ 2 : ℝ) : ℂ) by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow],
        Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.add_im,
        Complex.one_im, Complex.I_im, zero_add, Complex.ofReal_re, Complex.ofReal_im, one_mul,
        mul_zero, sub_zero]
    rw [show vecHead (vecTail ![1, 1 + Complex.I]) = 1 + Complex.I from rfl, h0, h1, h2]
    nlinarith [sq_nonneg ‖x 0‖]
  refine ⟨fun h0 ↦ by have := hre_ge_one h0; norm_num at this, ?_, ?_⟩
  · refine ⟨1, 1 + Complex.I, fun h ↦ by simpa using congrArg Complex.im h, fun z hz ↦ ?_⟩
    have hz1 : (1 : ℂ) ∈ M.numericalRange := by simpa [M] using M.diag_mem_numericalRange 1
    have hz2 : (1 + Complex.I : ℂ) ∈ M.numericalRange := by
      simpa [M] using M.diag_mem_numericalRange 2
    have hzW : z ∈ M.numericalRange := M.convex_numericalRange.segment_subset hz1 hz2 hz
    have hz_re : z.re = 1 := by
      rcases hz with ⟨a, b, _, _, hab, rfl⟩
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.I_re, add_zero, mul_one, zero_mul, sub_zero]
      exact hab
    refine ⟨⟨subset_closure hzW, fun hint ↦ ?_⟩, by simpa using hz_re⟩
    obtain ⟨U, hUW, hU_open, hzU⟩ := mem_interior.mp hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
    have hmem : z - ((r / 2 : ℝ) : ℂ) ∈ M.numericalRange := hUW (hball (by
      rw [Metric.mem_ball, dist_self_sub_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith))
    have hge := hre_ge_one hmem; rw [Complex.sub_re, Complex.ofReal_re, hz_re] at hge; linarith
  · intro ⟨hub, _⟩
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hle := hub e₀ he₀
    have hval : ⟪e₀, (Complex.exp (-Complex.I * (0 : ℝ)) • M).toEuclideanLin e₀⟫_ℂ = 3 := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      have hMe₀ : M.toEuclideanLin e₀ = (3 : ℂ) • e₀ := by
        ext i; fin_cases i <;> simp [M, e₀, toLpLin_apply]
      rw [hMe₀, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀]; norm_num
    rw [hval] at hle; norm_num at hle

/-- **Sharpness of `0 ∈ M.numericalRange` in `hasFlatPortionOn_normalLine_of_zero_mem_iff`**: there
exist `M : Matrix (Fin 3) (Fin 3) ℂ` and `φ, d : ℝ` with `0 < d` such that
`M.HasFlatPortionOn (Complex.normalLine φ d)` holds while `¬ M.HasMaxEigenFlatWitness φ d`. -/
theorem exists_hasFlatPortionOn_normalLine_and_not_hasMaxEigenFlatWitness :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℂ) (φ d : ℝ),
      0 < d ∧ HasFlatPortionOn M (Complex.normalLine φ d) ∧ ¬ HasMaxEigenFlatWitness M φ d :=
  ⟨Matrix.diagonal ![(3 : ℂ), 1, 1 + Complex.I], 0, 1, zero_lt_one,
    hasFlatPortionOn_normalLine_diagonal_fin_three.2.1,
    hasFlatPortionOn_normalLine_diagonal_fin_three.2.2⟩

end EigenvectorFlatCriterion

/-! ### 5. Positive-Semidefinite Pencil and Principal-Minor Corollaries -/

section PrincipalMinorCorollaries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two unit vectors `ξ₁, ξ₂` on which the quadratic form of `A` takes distinct imaginary parts are
linearly independent over `ℂ`. -/
theorem linearIndependent_of_im_inner_ne {A : Matrix n n ℂ} {ξ₁ ξ₂ : EuclideanSpace ℂ n}
    (hξ₁ : ‖ξ₁‖ = 1) (hξ₂ : ‖ξ₂‖ = 1)
    (him : (⟪ξ₁, A.toEuclideanLin ξ₁⟫_ℂ).im ≠ (⟪ξ₂, A.toEuclideanLin ξ₂⟫_ℂ).im) :
    LinearIndependent ℂ ![ξ₁, ξ₂] := by
  have hξ₁0 : ξ₁ ≠ 0 := fun h ↦ by simp [h] at hξ₁
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hsum : g 0 • ξ₁ + g 1 • ξ₂ = 0 := by simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    let c : ℂ := -(g 1)⁻¹ * g 0
    have hξ₂_eq : ξ₂ = c • ξ₁ := by
      have hsub : g 1 • ξ₂ = -(g 0 • ξ₁) := eq_neg_of_add_eq_zero_right hsum
      calc ξ₂ = (g 1)⁻¹ • (g 1 • ξ₂) := (inv_smul_smul₀ h1 ξ₂).symm
        _ = (g 1)⁻¹ • (-(g 0 • ξ₁)) := by rw [hsub]
        _ = c • ξ₁ := by dsimp only [c]; rw [smul_neg, smul_smul, neg_mul, neg_smul]
    have hc_norm : ‖c‖ = 1 := by
      have h := congrArg norm hξ₂_eq; rwa [hξ₂, norm_smul, hξ₁, mul_one, eq_comm] at h
    have hcc : star c * c = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
      norm_num
    have heq : ⟪ξ₂, A.toEuclideanLin ξ₂⟫_ℂ = ⟪ξ₁, A.toEuclideanLin ξ₁⟫_ℂ := by
      rw [hξ₂_eq, map_smul, inner_smul_left, inner_smul_right, ← RCLike.star_def, ← mul_assoc,
        hcc, one_mul]
    exact him (congrArg Complex.im heq).symm
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hξ₁0
  intro i; fin_cases i <;> assumption

/-- Every `HasMaxEigenFlatWitness` furnishes two `ℂ`-linearly independent unit `d`-eigenvectors of
`ℜ (exp (-I * φ) • M)` with distinct imaginary parts under `exp (-I * φ) • M`. -/
theorem HasMaxEigenFlatWitness.exists_linearIndependent {M : Matrix n n ℂ} {φ d : ℝ}
    (h : HasMaxEigenFlatWitness M φ d) :
    ∃ ξ₁ ξ₂ : EuclideanSpace ℂ n,
      ‖ξ₁‖ = 1 ∧ ‖ξ₂‖ = 1 ∧ LinearIndependent ℂ ![ξ₁, ξ₂] ∧
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).toEuclideanLin ξ₁ = (d : ℂ) • ξ₁ ∧
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).toEuclideanLin ξ₂ = (d : ℂ) • ξ₂ ∧
      (⟪ξ₁, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₁⟫_ℂ).im ≠
        (⟪ξ₂, (Complex.exp (-Complex.I * φ) • M).toEuclideanLin ξ₂⟫_ℂ).im := by
  obtain ⟨_, ξ₁, ξ₂, hξ₁, hξ₂, he₁, he₂, him⟩ := h
  exact ⟨ξ₁, ξ₂, hξ₁, hξ₂, linearIndependent_of_im_inner_ne hξ₁ hξ₂ him, he₁, he₂, him⟩

/-- Under `M.HasMaxEigenFlatWitness φ d`, the Hermitian support-defect matrix
`(d : ℂ) • 1 - ℜ (exp (-I * φ) • M)` is positive semidefinite. -/
theorem HasMaxEigenFlatWitness.posSemidef_smul_one_sub_realPart {M : Matrix n n ℂ} {φ d : ℝ}
    (h : HasMaxEigenFlatWitness M φ d) :
    ((d : ℂ) • (1 : Matrix n n ℂ) -
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ)).PosSemidef := by
  let B : Matrix n n ℂ := Complex.exp (-Complex.I * φ) • M
  let H : Matrix n n ℂ := (ℜ B : Matrix n n ℂ)
  let P : Matrix n n ℂ := (d : ℂ) • (1 : Matrix n n ℂ) - H
  have hP_herm : P.IsHermitian := by
    have hd_herm : ((d : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    exact hd_herm.sub (isHermitian_realPart B)
  rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨hP_herm, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    let u : EuclideanSpace ℂ n := (‖x‖ : ℂ)⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
        inv_mul_cancel₀ hx_pos.ne']
    have hx_eq : x = (‖x‖ : ℂ) • u :=
      (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne') x).symm
    have hdot : star v ⬝ᵥ P *ᵥ v = ⟪x, P.toEuclideanLin x⟫_ℂ := by
      simp only [x, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
        dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hu_P : ⟪u, P.toEuclideanLin u⟫_ℂ = ((d - (⟪u, B.toEuclideanLin u⟫_ℂ).re : ℝ) : ℂ) := by
      have huu : ⟪u, u⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu_norm, RCLike.ofReal_one, one_pow]
      have h1u : ((d : ℂ) • (1 : Matrix n n ℂ)).toEuclideanLin u = (d : ℂ) • u := by
        ext i; simp [toEuclideanLin, toLpLin_apply, smul_mulVec]
      dsimp only [P]
      rw [map_sub, LinearMap.sub_apply, h1u, inner_sub_right, inner_smul_right, huu, mul_one,
        inner_realPart_eq_ofReal_re, Complex.ofReal_sub]
    rw [hdot, hx_eq, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, ← sq, hu_P, ← Complex.ofReal_mul, Complex.nonneg_iff,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h.1 u hu_norm)), rfl⟩

/-- Every principal minor of `(d : ℂ) • 1 - ℜ (exp (-I * φ) • M)` under
`M.HasMaxEigenFlatWitness φ d` has zero imaginary part. -/
theorem HasMaxEigenFlatWitness.principalMinor_im_eq_zero {M : Matrix n n ℂ} {φ d : ℝ}
    (h : HasMaxEigenFlatWitness M φ d) (S : Finset n) :
    (((d : ℂ) • (1 : Matrix n n ℂ) -
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ)).principalMinor S).im = 0 := by
  have hdet := (h.posSemidef_smul_one_sub_realPart.submatrix (Subtype.val : S → n)).det_nonneg
  rw [principalMinor_def]; exact (Complex.nonneg_iff.mp hdet).2.symm

/-- Every principal minor of `(d : ℂ) • 1 - ℜ (exp (-I * φ) • M)` under
`M.HasMaxEigenFlatWitness φ d` has nonnegative real part. -/
theorem HasMaxEigenFlatWitness.principalMinor_re_nonneg {M : Matrix n n ℂ} {φ d : ℝ}
    (h : HasMaxEigenFlatWitness M φ d) (S : Finset n) :
    0 ≤ (((d : ℂ) • (1 : Matrix n n ℂ) -
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ)).principalMinor S).re := by
  have hdet := (h.posSemidef_smul_one_sub_realPart.submatrix (Subtype.val : S → n)).det_nonneg
  rw [principalMinor_def]; exact (Complex.nonneg_iff.mp hdet).1

/-- Under `M.HasMaxEigenFlatWitness φ d`, `det ((d : ℂ) • 1 - ℜ (exp (-I * φ) • M)) = 0`. -/
theorem HasMaxEigenFlatWitness.det_smul_one_sub_realPart {M : Matrix n n ℂ} {φ d : ℝ}
    (h : HasMaxEigenFlatWitness M φ d) :
    ((d : ℂ) • (1 : Matrix n n ℂ) -
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ)).det = 0 := by
  obtain ⟨_, ξ₁, _, hξ₁, _, he₁, _, _⟩ := h
  have hξ₁_ne : ξ₁.ofLp ≠ 0 := fun h0 ↦ by simp [WithLp.ofLp_injective 2 h0] at hξ₁
  have hmul : ((d : ℂ) • (1 : Matrix n n ℂ) -
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ)) *ᵥ ξ₁.ofLp = 0 := by
    have he₁' : (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ) *ᵥ ξ₁.ofLp =
        (d : ℂ) • ξ₁.ofLp := by simpa [toLpLin_apply] using congrArg WithLp.ofLp he₁
    rw [sub_mulVec, smul_mulVec, one_mulVec, he₁', sub_self]
  exact exists_mulVec_eq_zero_iff.mp ⟨ξ₁.ofLp, hξ₁_ne, hmul⟩

/-- Under `M.HasMaxEigenFlatWitness φ d`, every `(card n - 1) × (card n - 1)` principal minor of
`(d : ℂ) • 1 - ℜ (exp (-I * φ) • M)` (`S.card + 1 = Fintype.card n`) vanishes. -/
theorem HasMaxEigenFlatWitness.principalMinor_eq_zero_of_card_add_one {M : Matrix n n ℂ} {φ d : ℝ}
    (h : HasMaxEigenFlatWitness M φ d) {S : Finset n} (hS : S.card + 1 = Fintype.card n) :
    ((d : ℂ) • (1 : Matrix n n ℂ) -
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ)).principalMinor S = 0 := by
  let P : Matrix n n ℂ :=
    (d : ℂ) • (1 : Matrix n n ℂ) - (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ)
  obtain ⟨ξ₁, ξ₂, hξ₁, _, hli, he₁, he₂, _⟩ := h.exists_linearIndependent
  have hP₁ : P *ᵥ ξ₁.ofLp = 0 := by
    have he₁' : (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ) *ᵥ ξ₁.ofLp =
        (d : ℂ) • ξ₁.ofLp := by simpa [toLpLin_apply] using congrArg WithLp.ofLp he₁
    dsimp only [P]; rw [sub_mulVec, smul_mulVec, one_mulVec, he₁', sub_self]
  have hP₂ : P *ᵥ ξ₂.ofLp = 0 := by
    have he₂' : (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ) *ᵥ ξ₂.ofLp =
        (d : ℂ) • ξ₂.ofLp := by simpa [toLpLin_apply] using congrArg WithLp.ofLp he₂
    dsimp only [P]; rw [sub_mulVec, smul_mulVec, one_mulVec, he₂', sub_self]
  have hcard_compl : Sᶜ.card = 1 := by have hc := Finset.card_compl S; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard_compl
  have hnotMem_iff (k : n) : k ∉ S ↔ k = i₀ := by rw [← Finset.mem_compl, hi₀, Finset.mem_singleton]
  let η : n → ℂ := if ξ₁ i₀ = 0 then ξ₁.ofLp else (ξ₁ i₀) • ξ₂.ofLp - (ξ₂ i₀) • ξ₁.ofLp
  have hη_i₀ : η i₀ = 0 := by
    dsimp only [η]; split_ifs with h0
    · exact h0
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hη_ne : η ≠ 0 := by
    dsimp only [η]; split_ifs with h0
    · exact fun hzero ↦ by simp [WithLp.ofLp_injective 2 hzero] at hξ₁
    · intro hzero
      have hcomb : (-(ξ₂ i₀)) • ξ₁ + (ξ₁ i₀) • ξ₂ = 0 := by
        apply WithLp.ofLp_injective 2; ext k
        have hk := congrFun hzero k
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        linear_combination hk
      exact h0 (Fintype.linearIndependent_iff.mp hli ![-(ξ₂ i₀), ξ₁ i₀]
        (by simpa [Fin.sum_univ_two] using hcomb) 1)
  have hPη : P *ᵥ η = 0 := by
    dsimp only [η]; split_ifs
    · exact hP₁
    · rw [mulVec_sub, mulVec_smul, mulVec_smul, hP₁, hP₂, smul_zero, smul_zero, sub_self]
  let w : S → ℂ := fun j ↦ η j.1
  have hw_ne : w ≠ 0 := fun hw0 ↦ hη_ne <| funext fun k ↦ by
    by_cases hk : k ∈ S
    · exact congrFun hw0 ⟨k, hk⟩
    · rw [(hnotMem_iff k).mp hk]; exact hη_i₀
  have hsub_mul : (P.submatrix (Subtype.val : S → n) Subtype.val) *ᵥ w = 0 := by
    ext j; have hrow : (P *ᵥ η) j.1 = 0 := congrFun hPη j.1
    change ∑ k : S, P j.1 k.1 * η k.1 = 0
    rw [Finset.sum_coe_sort S (fun k ↦ P j.1 k * η k)]
    rw [mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)] at hrow
    have hcompl_zero : ∑ k ∈ Finset.univ with k ∉ S, P j.1 k * η k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [(hnotMem_iff k).mp (Finset.mem_filter.mp hk).2, hη_i₀, mul_zero]
    have hfilt : Finset.univ.filter (· ∈ S) = S := by ext k; simp
    rw [hcompl_zero, add_zero, hfilt] at hrow; exact hrow
  rw [principalMinor_def]; exact exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hsub_mul⟩

/-- Under `M.HasMaxEigenFlatWitness φ d`, deleting row and column `i` from
`(d : ℂ) • 1 - ℜ (exp (-I * φ) • M)` gives principal minor `0`. -/
theorem HasMaxEigenFlatWitness.principalMinor_compl_singleton_eq_zero {M : Matrix n n ℂ}
    {φ d : ℝ} (h : HasMaxEigenFlatWitness M φ d) (i : n) :
    ((d : ℂ) • (1 : Matrix n n ℂ) -
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ)).principalMinor ({i} : Finset n)ᶜ =
      0 := by
  have hcard : (({i} : Finset n)ᶜ).card + 1 = Fintype.card n := by
    have : Nonempty n := ⟨i⟩
    have hpos : 1 ≤ Fintype.card n := Fintype.card_pos
    rw [Finset.card_compl, Finset.card_singleton]; omega
  exact h.principalMinor_eq_zero_of_card_add_one hcard

/-- Under `M.HasMaxEigenFlatWitness φ d`, the order-`k` principal minor sum of
`(d : ℂ) • 1 - ℜ (exp (-I * φ) • M)` vanishes at `k + 1 = Fintype.card n`. -/
theorem HasMaxEigenFlatWitness.principalMinorSum_eq_zero_of_add_one {M : Matrix n n ℂ} {φ d : ℝ}
    (h : HasMaxEigenFlatWitness M φ d) {k : ℕ} (hk : k + 1 = Fintype.card n) :
    ((d : ℂ) • (1 : Matrix n n ℂ) -
      (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ)).principalMinorSum k = 0 := by
  rw [principalMinorSum_def]
  exact Finset.sum_eq_zero fun S hS ↦
    h.principalMinor_eq_zero_of_card_add_one ((Finset.mem_powersetCard.mp hS).2 ▸ hk)

end PrincipalMinorCorollaries

end PaperLib.Matrix
