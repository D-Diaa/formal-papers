module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Chordal Projective Metric, Affine-Chart Comparison, and Diagonal Contraction on $\mathbb{CP}^1$

This module develops the $\mathrm{U}(2)$-invariant chordal projective metric on two-dimensional
complex Euclidean space `EuclideanSpace ℂ (Fin 2)` and its projectivization
`Projectivization ℂ (EuclideanSpace ℂ (Fin 2))`, proves exact algebraic and two-sided norm
comparisons between chordal distance and Euclidean distance on affine hyperplanes
$\{v \in \mathbb{C}^2 : \langle \chi, v \rangle = 1\}$, and establishes projective contraction
together with sharpness witnesses for the uncoupled diagonal model
$M_\gamma = \mathrm{diag}(\gamma, 1)$.

## Main declarations

- Two-dimensional complex determinant (`PaperLib.Gabor`): `complexDet2`, `complexDet2_def`,
  `complexDet2_apply`, `complexDet2_self`, `complexDet2_swap`, `norm_complexDet2_comm`,
  `complexDet2_zero_left`, `complexDet2_zero_right`, `complexDet2_add_left`,
  `complexDet2_add_right`, `complexDet2_smul_left`, `complexDet2_smul_right`,
  `complexDet2_neg_left`, `complexDet2_neg_right`, `complexDet2_sub_left`,
  `complexDet2_sub_right`, `complexDet2_plucker`, `complexDet2_toEuclideanLin`,
  `norm_inner_sq_add_norm_complexDet2_sq`, `complexDet2_eq_zero_iff_exists_smul`.
- Chordal projective distance on vectors and projective lines (`PaperLib.Gabor`): `chordalDist`,
  `chordalDist_def`, `chordalDist_apply`, `chordalDist_nonneg`, `chordalDist_self`,
  `chordalDist_zero_left`, `chordalDist_zero_right`, `chordalDist_comm`, `chordalDist_le_one`,
  `chordalDist_smul_left`, `chordalDist_smul_right`, `chordalDist_eq_zero_iff_exists_smul`,
  `chordalDist_eq_zero_iff`, `chordalDist_triangle`, `projChordalDist`, `projChordalDist_def`,
  `projChordalDist_mk`, `projChordalDist_nonneg`, `projChordalDist_self`, `projChordalDist_comm`,
  `projChordalDist_le_one`, `projChordalDist_triangle`, `projChordalDist_eq_zero_iff`,
  `projChordalMetricSpace`, `norm_det_unitary`, `inner_toEuclideanLin_unitary`,
  `norm_toEuclideanLin_unitary`, `injective_toEuclideanLin_unitary`, `chordalDist_unitary`,
  `projChordalDist_unitary`.
- Affine-chart metric comparison (`PaperLib.Gabor`): `norm_mul_complexDet2_of_inner_eq_one`,
  `chordalDist_eq_of_inner_eq_one`, `inv_norm_le_norm_of_inner_eq_one`,
  `chordalDist_le_norm_mul_sub_of_inner_eq_one`,
  `inv_norm_mul_sq_mul_sub_le_chordalDist_of_inner_eq_one`.
- Uncoupled diagonal contraction model and sharpness witnesses (`PaperLib.Gabor`):
  `diagModelMatrix`, `basisVecTwo`, `det_diagModelMatrix`, `diagModelMatrix_one`,
  `diagModelMatrix_mul`, `basisVecTwo_ne_zero`, `norm_basisVecTwo`,
  `toEuclideanLin_diagModelMatrix_basisVecTwo`, `chordalDist_basisVecTwo_right`,
  `chordalDist_basisVecTwo_left`, `toEuclideanLin_diagModelMatrix_ne_zero`,
  `injective_toEuclideanLin_diagModelMatrix`, `map_diagModelMatrix_basisVecTwo`,
  `chordalDist_diagModelMatrix_basisVecTwo_le`, `chordalDist_diagModelMatrix_basisVecTwo_lt`,
  `chordalDist_diagModelMatrix_le`, `diagModelMatrix_projective_contraction`,
  `chordalDist_one_one_basisVecTwo`, `chordalDist_diagModelMatrix_one_basisVecTwo`,
  `not_chordalDist_diagModelMatrix_one_lt`,
  `chordalDist_diagModelMatrix_basisVecOne_basisVecTwo`.
-/

public section
noncomputable section

namespace PaperLib.Gabor

/-! ### Two-dimensional complex determinant and Lagrange's identity -/

/-- The two-dimensional complex determinant (wedge pairing) `u 0 * w 1 - u 1 * w 0` of vectors
`u, w ∈ EuclideanSpace ℂ (Fin 2)`. -/
def complexDet2 (u w : EuclideanSpace ℂ (Fin 2)) : ℂ := u 0 * w 1 - u 1 * w 0

theorem complexDet2_def (u w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 u w = u 0 * w 1 - u 1 * w 0 := by rfl

@[simp, grind =]
theorem complexDet2_apply (u w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 u w = u 0 * w 1 - u 1 * w 0 := by rfl

/-- Alternation of the two-dimensional complex determinant: `complexDet2 u u = 0`. -/
theorem complexDet2_self (u : EuclideanSpace ℂ (Fin 2)) : complexDet2 u u = 0 := by
  simp only [complexDet2_apply]; ring

/-- Skew-symmetry of `complexDet2` under swapping arguments. -/
theorem complexDet2_swap (u w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 w u = -complexDet2 u w := by
  simp only [complexDet2_apply]; ring

/-- Symmetry of the norm of `complexDet2` under swapping arguments. -/
theorem norm_complexDet2_comm (u w : EuclideanSpace ℂ (Fin 2)) :
    ‖complexDet2 u w‖ = ‖complexDet2 w u‖ := by
  rw [complexDet2_swap, norm_neg]

/-- Evaluating `complexDet2` at `0` on the left yields `0`. -/
theorem complexDet2_zero_left (w : EuclideanSpace ℂ (Fin 2)) : complexDet2 0 w = 0 := by
  simp [complexDet2_apply]

/-- Evaluating `complexDet2` at `0` on the right yields `0`. -/
theorem complexDet2_zero_right (u : EuclideanSpace ℂ (Fin 2)) : complexDet2 u 0 = 0 := by
  simp [complexDet2_apply]

/-- Left additivity of `complexDet2`. -/
theorem complexDet2_add_left (u₁ u₂ w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 (u₁ + u₂) w = complexDet2 u₁ w + complexDet2 u₂ w := by
  simp only [complexDet2_apply, PiLp.add_apply]; ring

/-- Right additivity of `complexDet2`. -/
theorem complexDet2_add_right (u w₁ w₂ : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 u (w₁ + w₂) = complexDet2 u w₁ + complexDet2 u w₂ := by
  simp only [complexDet2_apply, PiLp.add_apply]; ring

/-- Left `ℂ`-linearity of `complexDet2`. -/
theorem complexDet2_smul_left (c : ℂ) (u w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 (c • u) w = c * complexDet2 u w := by
  simp only [complexDet2_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Right `ℂ`-linearity of `complexDet2`. -/
theorem complexDet2_smul_right (c : ℂ) (u w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 u (c • w) = c * complexDet2 u w := by
  simp only [complexDet2_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Left negation law for `complexDet2`. -/
theorem complexDet2_neg_left (u w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 (-u) w = -complexDet2 u w := by
  simp only [complexDet2_apply, PiLp.neg_apply]; ring

/-- Right negation law for `complexDet2`. -/
theorem complexDet2_neg_right (u w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 u (-w) = -complexDet2 u w := by
  simp only [complexDet2_apply, PiLp.neg_apply]; ring

/-- Left subtraction law for `complexDet2`. -/
theorem complexDet2_sub_left (u₁ u₂ w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 (u₁ - u₂) w = complexDet2 u₁ w - complexDet2 u₂ w := by
  simp only [complexDet2_apply, PiLp.sub_apply]; ring

/-- Right subtraction law for `complexDet2`. -/
theorem complexDet2_sub_right (u w₁ w₂ : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 u (w₁ - w₂) = complexDet2 u w₁ - complexDet2 u w₂ := by
  simp only [complexDet2_apply, PiLp.sub_apply]; ring

/-- Plücker's three-term identity in `EuclideanSpace ℂ (Fin 2)`:
`(u₀ w₁ - u₁ w₀) v = (u₀ v₁ - u₁ v₀) w + (v₀ w₁ - v₁ w₀) u`. -/
theorem complexDet2_plucker (u v w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 u w • v = complexDet2 u v • w + complexDet2 v w • u := by
  ext i
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, complexDet2_apply,
        smul_eq_mul]
      ring

private lemma toEuclideanLin_fin2_zero (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toEuclideanLin M u 0 = M 0 0 * u 0 + M 0 1 * u 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanLin_fin2_one (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toEuclideanLin M u 1 = M 1 0 * u 0 + M 1 1 * u 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma norm_sq_fin2 (u : EuclideanSpace ℂ (Fin 2)) :
    ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma inner_fin2 (u w : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ u w = star (u 0) * w 0 + star (u 1) * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
  simp only [starRingEnd_apply, mul_comm]

/-- A `2 × 2` complex matrix acts on `complexDet2` via multiplication by its determinant. -/
theorem complexDet2_toEuclideanLin (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u w : EuclideanSpace ℂ (Fin 2)) :
    complexDet2 (Matrix.toEuclideanLin M u) (Matrix.toEuclideanLin M w) =
      M.det * complexDet2 u w := by
  rw [complexDet2_apply, complexDet2_apply, Matrix.det_fin_two,
    toEuclideanLin_fin2_zero, toEuclideanLin_fin2_one,
    toEuclideanLin_fin2_zero, toEuclideanLin_fin2_one]
  ring

/-- Lagrange's identity on `EuclideanSpace ℂ (Fin 2)`:
`‖⟨u, w⟩‖² + |u₀ w₁ - u₁ w₀|² = ‖u‖² ‖w‖²`. -/
theorem norm_inner_sq_add_norm_complexDet2_sq (u w : EuclideanSpace ℂ (Fin 2)) :
    ‖inner ℂ u w‖ ^ 2 + ‖complexDet2 u w‖ ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [inner_fin2, complexDet2_apply, norm_sq_fin2, norm_sq_fin2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- For nonzero vectors `u, w ∈ EuclideanSpace ℂ (Fin 2)`, the determinant `complexDet2 u w`
vanishes if and only if `u` is a nonzero complex scalar multiple of `w`. -/
theorem complexDet2_eq_zero_iff_exists_smul {u w : EuclideanSpace ℂ (Fin 2)}
    (hu : u ≠ 0) (hw : w ≠ 0) :
    complexDet2 u w = 0 ↔ ∃ c : ℂ, c ≠ 0 ∧ u = c • w := by
  constructor
  · intro hdet
    rw [complexDet2_apply, sub_eq_zero] at hdet
    by_cases hw0 : w 0 ≠ 0
    · have hu_eq : u = (u 0 / w 0) • w := by
        ext i
        fin_cases i
        · simp [Fin.zero_eta, smul_eq_mul, div_mul_cancel₀ _ hw0]
        · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
          calc u 1 = (u 1 * w 0) / w 0 := (mul_div_cancel_right₀ (u 1) hw0).symm
            _ = (u 0 * w 1) / w 0 := by rw [hdet]
            _ = u 0 / w 0 * w 1 := by ring
      refine ⟨u 0 / w 0, ?_, hu_eq⟩
      intro hc
      rw [hc, zero_smul] at hu_eq
      exact hu hu_eq
    · push Not at hw0
      have hw1 : w 1 ≠ 0 := by
        intro hw1
        apply hw
        ext i
        fin_cases i <;> simp [hw0, hw1]
      have hu0 : u 0 = 0 := by
        rw [hw0, mul_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_right hw1
      have hu_eq : u = (u 1 / w 1) • w := by
        ext i
        fin_cases i
        · simp [Fin.zero_eta, hu0, hw0]
        · simp [Fin.mk_one, smul_eq_mul, div_mul_cancel₀ _ hw1]
      refine ⟨u 1 / w 1, ?_, hu_eq⟩
      intro hc
      rw [hc, zero_smul] at hu_eq
      exact hu hu_eq
  · rintro ⟨c, -, rfl⟩
    rw [complexDet2_smul_left, complexDet2_self, mul_zero]

/-! ### Chordal projective distance on `EuclideanSpace ℂ (Fin 2)` -/

/-- The `U(2)`-invariant chordal projective distance `|u₀ w₁ - u₁ w₀| / (‖u‖ ‖w‖)` on
`EuclideanSpace ℂ (Fin 2)`. -/
def chordalDist (u w : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ‖complexDet2 u w‖ / (‖u‖ * ‖w‖)

theorem chordalDist_def (u w : EuclideanSpace ℂ (Fin 2)) :
    chordalDist u w = ‖complexDet2 u w‖ / (‖u‖ * ‖w‖) := by rfl

@[simp, grind =]
theorem chordalDist_apply (u w : EuclideanSpace ℂ (Fin 2)) :
    chordalDist u w = ‖complexDet2 u w‖ / (‖u‖ * ‖w‖) := by rfl

/-- Nonnegativity of `chordalDist`. -/
theorem chordalDist_nonneg (u w : EuclideanSpace ℂ (Fin 2)) : 0 ≤ chordalDist u w :=
  div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Reflexivity of `chordalDist`: `chordalDist u u = 0`. -/
theorem chordalDist_self (u : EuclideanSpace ℂ (Fin 2)) : chordalDist u u = 0 := by
  rw [chordalDist_def, complexDet2_self, norm_zero, zero_div]

/-- Evaluating `chordalDist` at `0` on the left yields `0`. -/
theorem chordalDist_zero_left (w : EuclideanSpace ℂ (Fin 2)) : chordalDist 0 w = 0 := by
  rw [chordalDist_def, complexDet2_zero_left, norm_zero, zero_div]

/-- Evaluating `chordalDist` at `0` on the right yields `0`. -/
theorem chordalDist_zero_right (u : EuclideanSpace ℂ (Fin 2)) : chordalDist u 0 = 0 := by
  rw [chordalDist_def, complexDet2_zero_right, norm_zero, zero_div]

/-- Symmetry of `chordalDist`. -/
theorem chordalDist_comm (u w : EuclideanSpace ℂ (Fin 2)) :
    chordalDist u w = chordalDist w u := by
  rw [chordalDist_def, chordalDist_def, norm_complexDet2_comm, mul_comm]

/-- The chordal projective distance is bounded above by `1` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem chordalDist_le_one (u w : EuclideanSpace ℂ (Fin 2)) : chordalDist u w ≤ 1 := by
  rw [chordalDist_def]
  have hsq : ‖complexDet2 u w‖ ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
    calc ‖complexDet2 u w‖ ^ 2
        ≤ ‖inner ℂ u w‖ ^ 2 + ‖complexDet2 u w‖ ^ 2 :=
          le_add_of_nonneg_left (sq_nonneg _)
      _ = ‖u‖ ^ 2 * ‖w‖ ^ 2 := norm_inner_sq_add_norm_complexDet2_sq u w
      _ = (‖u‖ * ‖w‖) ^ 2 := (mul_pow ‖u‖ ‖w‖ 2).symm
  have hle : ‖complexDet2 u w‖ ≤ ‖u‖ * ‖w‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  exact div_le_one_of_le₀ hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Left scale invariance of `chordalDist` under nonzero complex scalars. -/
theorem chordalDist_smul_left {c : ℂ} (hc : c ≠ 0) (u w : EuclideanSpace ℂ (Fin 2)) :
    chordalDist (c • u) w = chordalDist u w := by
  rw [chordalDist_def, chordalDist_def, complexDet2_smul_left, norm_mul, norm_smul,
    mul_assoc, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- Right scale invariance of `chordalDist` under nonzero complex scalars. -/
theorem chordalDist_smul_right {c : ℂ} (hc : c ≠ 0) (u w : EuclideanSpace ℂ (Fin 2)) :
    chordalDist u (c • w) = chordalDist u w := by
  rw [chordalDist_comm, chordalDist_smul_left hc, chordalDist_comm]

/-- For nonzero vectors `u, w ∈ EuclideanSpace ℂ (Fin 2)`, `chordalDist u w = 0` if and only if
`u` is a nonzero complex scalar multiple of `w`. -/
theorem chordalDist_eq_zero_iff_exists_smul {u w : EuclideanSpace ℂ (Fin 2)}
    (hu : u ≠ 0) (hw : w ≠ 0) :
    chordalDist u w = 0 ↔ ∃ c : ℂ, c ≠ 0 ∧ u = c • w := by
  have hden : ‖u‖ * ‖w‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hw)
  rw [chordalDist_def, div_eq_zero_iff, or_iff_left hden, norm_eq_zero]
  exact complexDet2_eq_zero_iff_exists_smul hu hw

/-- For nonzero vectors `u, w ∈ EuclideanSpace ℂ (Fin 2)`, `chordalDist u w = 0` if and only if
`u` and `w` span the same complex line. -/
theorem chordalDist_eq_zero_iff {u w : EuclideanSpace ℂ (Fin 2)} (hu : u ≠ 0) (hw : w ≠ 0) :
    chordalDist u w = 0 ↔
      Submodule.span ℂ ({u} : Set (EuclideanSpace ℂ (Fin 2))) =
        Submodule.span ℂ ({w} : Set (EuclideanSpace ℂ (Fin 2))) := by
  rw [chordalDist_eq_zero_iff_exists_smul hu hw, Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(Units.mk0 c hc)⁻¹, ?_⟩
    rw [Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨z, rfl⟩
    refine ⟨(z : ℂ)⁻¹, inv_ne_zero z.ne_zero, ?_⟩
    rw [Units.smul_def, smul_smul, inv_mul_cancel₀ z.ne_zero, one_smul]

/-- Triangle inequality for `chordalDist` across any nonzero intermediate vector `v`. -/
theorem chordalDist_triangle {u v w : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    chordalDist u w ≤ chordalDist u v + chordalDist v w := by
  by_cases hu : u = 0
  · subst hu
    rw [chordalDist_zero_left]
    exact add_nonneg (chordalDist_nonneg _ _) (chordalDist_nonneg _ _)
  by_cases hw : w = 0
  · subst hw
    rw [chordalDist_zero_right]
    exact add_nonneg (chordalDist_nonneg _ _) (chordalDist_nonneg _ _)
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hpl : ‖complexDet2 u w‖ * ‖v‖ ≤ ‖complexDet2 u v‖ * ‖w‖ + ‖complexDet2 v w‖ * ‖u‖ := by
    calc ‖complexDet2 u w‖ * ‖v‖
        = ‖complexDet2 u w • v‖ := (norm_smul _ _).symm
      _ = ‖complexDet2 u v • w + complexDet2 v w • u‖ := by rw [complexDet2_plucker u v w]
      _ ≤ ‖complexDet2 u v • w‖ + ‖complexDet2 v w • u‖ := norm_add_le _ _
      _ = ‖complexDet2 u v‖ * ‖w‖ + ‖complexDet2 v w‖ * ‖u‖ := by rw [norm_smul, norm_smul]
  have hden : 0 < ‖u‖ * ‖v‖ * ‖w‖ := mul_pos (mul_pos hun hvn) hwn
  calc chordalDist u w
      = (‖complexDet2 u w‖ * ‖v‖) / (‖u‖ * ‖v‖ * ‖w‖) := by
        rw [chordalDist_def]
        field_simp [hun.ne', hvn.ne', hwn.ne']
    _ ≤ (‖complexDet2 u v‖ * ‖w‖ + ‖complexDet2 v w‖ * ‖u‖) / (‖u‖ * ‖v‖ * ‖w‖) :=
        div_le_div_of_nonneg_right hpl hden.le
    _ = chordalDist u v + chordalDist v w := by
        rw [chordalDist_def, chordalDist_def]
        field_simp [hun.ne', hvn.ne', hwn.ne']

/-! ### Chordal metric on `Projectivization ℂ (EuclideanSpace ℂ (Fin 2))` and `U(2)` invariance -/

/-- The chordal metric descended to complex projective space
`Projectivization ℂ (EuclideanSpace ℂ (Fin 2))`. -/
def projChordalDist (p q : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) : ℝ :=
  chordalDist p.rep q.rep

theorem projChordalDist_def (p q : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) :
    projChordalDist p q = chordalDist p.rep q.rep := by rfl

@[simp, grind =]
theorem projChordalDist_mk {u w : EuclideanSpace ℂ (Fin 2)} (hu : u ≠ 0) (hw : w ≠ 0) :
    projChordalDist (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ w hw) =
      chordalDist u w := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  rw [projChordalDist_def, ← ha, ← hb]
  change chordalDist ((a : ℂ) • u) ((b : ℂ) • w) = chordalDist u w
  rw [chordalDist_smul_left a.ne_zero, chordalDist_smul_right b.ne_zero]

/-- Nonnegativity of `projChordalDist`. -/
theorem projChordalDist_nonneg (p q : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) :
    0 ≤ projChordalDist p q :=
  chordalDist_nonneg _ _

/-- Reflexivity of `projChordalDist`. -/
@[simp]
theorem projChordalDist_self (p : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) :
    projChordalDist p p = 0 :=
  chordalDist_self _

/-- Symmetry of `projChordalDist`. -/
theorem projChordalDist_comm (p q : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) :
    projChordalDist p q = projChordalDist q p :=
  chordalDist_comm _ _

/-- Diameter bound `projChordalDist p q ≤ 1` on $\mathbb{CP}^1$. -/
theorem projChordalDist_le_one (p q : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) :
    projChordalDist p q ≤ 1 :=
  chordalDist_le_one _ _

/-- Triangle inequality for `projChordalDist` on $\mathbb{CP}^1$. -/
theorem projChordalDist_triangle (p q r : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) :
    projChordalDist p r ≤ projChordalDist p q + projChordalDist q r :=
  chordalDist_triangle q.rep_ne_zero

/-- Separation axiom for `projChordalDist`: `projChordalDist p q = 0` iff `p = q`. -/
theorem projChordalDist_eq_zero_iff {p q : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))} :
    projChordalDist p q = 0 ↔ p = q := by
  rw [projChordalDist_def, chordalDist_eq_zero_iff p.rep_ne_zero q.rep_ne_zero,
    ← Projectivization.submodule_eq, ← Projectivization.submodule_eq]
  exact Projectivization.submodule_injective.eq_iff

/-- The metric space structure on `Projectivization ℂ (EuclideanSpace ℂ (Fin 2))` given by the
chordal distance `projChordalDist`. -/
@[instance_reducible]
def projChordalMetricSpace : MetricSpace (Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) where
  dist := projChordalDist
  dist_self := projChordalDist_self
  dist_comm := projChordalDist_comm
  dist_triangle := projChordalDist_triangle
  eq_of_dist_eq_zero h := projChordalDist_eq_zero_iff.mp h

/-- Every unitary `2 × 2` complex matrix has determinant of unit modulus. -/
theorem norm_det_unitary (U : Matrix.unitaryGroup (Fin 2) ℂ) : ‖U.1.det‖ = 1 := by
  have hdet : star U.1.det * U.1.det = 1 := (Matrix.det_of_mem_unitary U.2).1
  have hsq : ‖U.1.det‖ ^ 2 = 1 := by
    calc ‖U.1.det‖ ^ 2 = ‖star U.1.det‖ * ‖U.1.det‖ := by rw [norm_star, sq]
      _ = ‖star U.1.det * U.1.det‖ := (norm_mul _ _).symm
      _ = ‖(1 : ℂ)‖ := by rw [hdet]
      _ = 1 := norm_one
  nlinarith [norm_nonneg U.1.det]

/-- Unitary `2 × 2` complex matrices preserve the Hermitian inner product on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem inner_toEuclideanLin_unitary (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (u w : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (Matrix.toEuclideanLin U.1 u) (Matrix.toEuclideanLin U.1 w) = inner ℂ u w := by
  have hU : star U.1 * U.1 = 1 := U.2.1
  have h00 : star (U.1 0 0) * U.1 0 0 + star (U.1 1 0) * U.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hU 0) 0
  have h01 : star (U.1 0 0) * U.1 0 1 + star (U.1 1 0) * U.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hU 0) 1
  have h10 : star (U.1 0 1) * U.1 0 0 + star (U.1 1 1) * U.1 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hU 1) 0
  have h11 : star (U.1 0 1) * U.1 0 1 + star (U.1 1 1) * U.1 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hU 1) 1
  rw [inner_fin2, inner_fin2,
    toEuclideanLin_fin2_zero, toEuclideanLin_fin2_one,
    toEuclideanLin_fin2_zero, toEuclideanLin_fin2_one]
  simp only [star_add, star_mul']
  calc (star (U.1 0 0) * star (u 0) + star (U.1 0 1) * star (u 1)) *
          (U.1 0 0 * w 0 + U.1 0 1 * w 1) +
        (star (U.1 1 0) * star (u 0) + star (U.1 1 1) * star (u 1)) *
          (U.1 1 0 * w 0 + U.1 1 1 * w 1)
      = star (u 0) * (star (U.1 0 0) * U.1 0 0 + star (U.1 1 0) * U.1 1 0) * w 0 +
        star (u 0) * (star (U.1 0 0) * U.1 0 1 + star (U.1 1 0) * U.1 1 1) * w 1 +
        star (u 1) * (star (U.1 0 1) * U.1 0 0 + star (U.1 1 1) * U.1 1 0) * w 0 +
        star (u 1) * (star (U.1 0 1) * U.1 0 1 + star (U.1 1 1) * U.1 1 1) * w 1 := by ring
    _ = star (u 0) * 1 * w 0 + star (u 0) * 0 * w 1 +
        star (u 1) * 0 * w 0 + star (u 1) * 1 * w 1 := by rw [h00, h01, h10, h11]
    _ = star (u 0) * w 0 + star (u 1) * w 1 := by ring

/-- Unitary `2 × 2` complex matrices preserve the Euclidean norm on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem norm_toEuclideanLin_unitary (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    ‖Matrix.toEuclideanLin U.1 u‖ = ‖u‖ := by
  have hsq : ‖Matrix.toEuclideanLin U.1 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, inner_toEuclideanLin_unitary]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Every unitary `2 × 2` complex matrix acts injectively on `EuclideanSpace ℂ (Fin 2)`. -/
theorem injective_toEuclideanLin_unitary (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Function.Injective (Matrix.toEuclideanLin U.1) := by
  intro u w h
  have hsub : ‖Matrix.toEuclideanLin U.1 (u - w)‖ = 0 := by
    rw [map_sub, h, sub_self, norm_zero]
  rwa [norm_toEuclideanLin_unitary, norm_eq_zero, sub_eq_zero] at hsub

/-- `U(2)`-invariance of `chordalDist` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem chordalDist_unitary (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (u w : EuclideanSpace ℂ (Fin 2)) :
    chordalDist (Matrix.toEuclideanLin U.1 u) (Matrix.toEuclideanLin U.1 w) =
      chordalDist u w := by
  rw [chordalDist_def, chordalDist_def, complexDet2_toEuclideanLin, norm_mul,
    norm_det_unitary U, one_mul, norm_toEuclideanLin_unitary, norm_toEuclideanLin_unitary]

/-- `U(2)`-invariance of `projChordalDist` under the induced projective action. -/
theorem projChordalDist_unitary (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (p q : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) :
    projChordalDist
      (Projectivization.map (Matrix.toEuclideanLin U.1) (injective_toEuclideanLin_unitary U) p)
      (Projectivization.map (Matrix.toEuclideanLin U.1) (injective_toEuclideanLin_unitary U) q) =
      projChordalDist p q := by
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h w hw =>
  rw [Projectivization.map_mk, Projectivization.map_mk, projChordalDist_mk, projChordalDist_mk,
    chordalDist_unitary]

/-! ### Exact affine-chart metric comparison on `{v | inner ℂ χ v = 1}` -/

/-- On the affine hyperplane `{v ∈ EuclideanSpace ℂ (Fin 2) : inner ℂ χ v = 1}`, the product
`‖χ‖ * ‖complexDet2 v v'‖` equals the Euclidean distance `‖v - v'‖`. -/
theorem norm_mul_complexDet2_of_inner_eq_one {χ v v' : EuclideanSpace ℂ (Fin 2)}
    (hv : inner ℂ χ v = 1) (hv' : inner ℂ χ v' = 1) :
    ‖χ‖ * ‖complexDet2 v v'‖ = ‖v - v'‖ := by
  rw [inner_fin2] at hv hv'
  have hc0 : star (χ 0) * complexDet2 v v' = v' 1 - v 1 := by
    rw [complexDet2_apply]
    calc star (χ 0) * (v 0 * v' 1 - v 1 * v' 0)
        = (star (χ 0) * v 0 + star (χ 1) * v 1) * v' 1 -
          (star (χ 0) * v' 0 + star (χ 1) * v' 1) * v 1 := by ring
      _ = 1 * v' 1 - 1 * v 1 := by rw [hv, hv']
      _ = v' 1 - v 1 := by ring
  have hc1 : star (χ 1) * complexDet2 v v' = v 0 - v' 0 := by
    rw [complexDet2_apply]
    calc star (χ 1) * (v 0 * v' 1 - v 1 * v' 0)
        = (star (χ 0) * v' 0 + star (χ 1) * v' 1) * v 0 -
          (star (χ 0) * v 0 + star (χ 1) * v 1) * v' 0 := by ring
      _ = 1 * v 0 - 1 * v' 0 := by rw [hv, hv']
      _ = v 0 - v' 0 := by ring
  have hsq0 : ‖χ 0‖ ^ 2 * ‖complexDet2 v v'‖ ^ 2 = ‖v 1 - v' 1‖ ^ 2 := by
    calc ‖χ 0‖ ^ 2 * ‖complexDet2 v v'‖ ^ 2
        = (‖star (χ 0)‖ * ‖complexDet2 v v'‖) ^ 2 := by rw [norm_star, mul_pow]
      _ = ‖star (χ 0) * complexDet2 v v'‖ ^ 2 := by rw [← norm_mul]
      _ = ‖v' 1 - v 1‖ ^ 2 := by rw [hc0]
      _ = ‖v 1 - v' 1‖ ^ 2 := by rw [norm_sub_rev]
  have hsq1 : ‖χ 1‖ ^ 2 * ‖complexDet2 v v'‖ ^ 2 = ‖v 0 - v' 0‖ ^ 2 := by
    calc ‖χ 1‖ ^ 2 * ‖complexDet2 v v'‖ ^ 2
        = (‖star (χ 1)‖ * ‖complexDet2 v v'‖) ^ 2 := by rw [norm_star, mul_pow]
      _ = ‖star (χ 1) * complexDet2 v v'‖ ^ 2 := by rw [← norm_mul]
      _ = ‖v 0 - v' 0‖ ^ 2 := by rw [hc1]
  have hsq : (‖χ‖ * ‖complexDet2 v v'‖) ^ 2 = ‖v - v'‖ ^ 2 := by
    rw [mul_pow, norm_sq_fin2 χ, norm_sq_fin2 (v - v'), PiLp.sub_apply, PiLp.sub_apply]
    linarith
  exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp hsq

/-- Exact identity relating chordal projective distance and Euclidean distance on the affine
hyperplane `{v ∈ EuclideanSpace ℂ (Fin 2) : inner ℂ χ v = 1}`. -/
theorem chordalDist_eq_of_inner_eq_one {χ v v' : EuclideanSpace ℂ (Fin 2)} (hχ : χ ≠ 0)
    (hv : inner ℂ χ v = 1) (hv' : inner ℂ χ v' = 1) :
    chordalDist v v' = ‖v - v'‖ / (‖χ‖ * ‖v‖ * ‖v'‖) := by
  have hχn : ‖χ‖ ≠ 0 := norm_ne_zero_iff.mpr hχ
  rw [chordalDist_def, ← norm_mul_complexDet2_of_inner_eq_one hv hv', mul_assoc,
    mul_div_mul_left _ _ hχn]

/-- Cauchy–Schwarz lower norm bound `‖χ‖⁻¹ ≤ ‖v‖` on the affine hyperplane `inner ℂ χ v = 1`. -/
theorem inv_norm_le_norm_of_inner_eq_one {χ v : EuclideanSpace ℂ (Fin 2)} (hχ : χ ≠ 0)
    (hv : inner ℂ χ v = 1) :
    ‖χ‖⁻¹ ≤ ‖v‖ := by
  have hχpos : 0 < ‖χ‖ := norm_pos_iff.mpr hχ
  have h1 : 1 ≤ ‖χ‖ * ‖v‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖inner ℂ χ v‖ := by rw [hv]
      _ ≤ ‖χ‖ * ‖v‖ := norm_inner_le_norm χ v
  exact (inv_le_iff_one_le_mul₀' hχpos).mpr h1

/-- Global Lipschitz upper bound `chordalDist v v' ≤ ‖χ‖ * ‖v - v'‖` on the affine hyperplane
`{v ∈ EuclideanSpace ℂ (Fin 2) : inner ℂ χ v = 1}`. -/
theorem chordalDist_le_norm_mul_sub_of_inner_eq_one {χ v v' : EuclideanSpace ℂ (Fin 2)}
    (hv : inner ℂ χ v = 1) (hv' : inner ℂ χ v' = 1) :
    chordalDist v v' ≤ ‖χ‖ * ‖v - v'‖ := by
  have hχ : χ ≠ 0 := by
    rintro rfl
    simp at hv
  have hχpos : 0 < ‖χ‖ := norm_pos_iff.mpr hχ
  have hv_le : ‖χ‖⁻¹ ≤ ‖v‖ := inv_norm_le_norm_of_inner_eq_one hχ hv
  have hv'_le : ‖χ‖⁻¹ ≤ ‖v'‖ := inv_norm_le_norm_of_inner_eq_one hχ hv'
  have h1 : 1 ≤ ‖χ‖ * ‖v‖ := (inv_le_iff_one_le_mul₀' hχpos).mp hv_le
  have hden : ‖χ‖⁻¹ ≤ ‖χ‖ * ‖v‖ * ‖v'‖ := by
    calc ‖χ‖⁻¹ = 1 * ‖χ‖⁻¹ := (one_mul _).symm
      _ ≤ (‖χ‖ * ‖v‖) * ‖v'‖ := mul_le_mul h1 hv'_le (inv_nonneg.mpr hχpos.le)
          (mul_nonneg hχpos.le (norm_nonneg v))
  rw [chordalDist_eq_of_inner_eq_one hχ hv hv']
  calc ‖v - v'‖ / (‖χ‖ * ‖v‖ * ‖v'‖)
      ≤ ‖v - v'‖ / ‖χ‖⁻¹ :=
        div_le_div_of_nonneg_left (norm_nonneg _) (inv_pos.mpr hχpos) hden
    _ = ‖χ‖ * ‖v - v'‖ := by rw [div_inv_eq_mul, mul_comm]

/-- Lower bound `(‖χ‖ * R ^ 2)⁻¹ * ‖v - v'‖ ≤ chordalDist v v'` on bounded subsets of the affine
hyperplane `{v ∈ EuclideanSpace ℂ (Fin 2) : inner ℂ χ v = 1}`. -/
theorem inv_norm_mul_sq_mul_sub_le_chordalDist_of_inner_eq_one
    {χ v v' : EuclideanSpace ℂ (Fin 2)} {R : ℝ}
    (hv : inner ℂ χ v = 1) (hv' : inner ℂ χ v' = 1)
    (hR : 0 < R) (hvR : ‖v‖ ≤ R) (hv'R : ‖v'‖ ≤ R) :
    (‖χ‖ * R ^ 2)⁻¹ * ‖v - v'‖ ≤ chordalDist v v' := by
  have hχ : χ ≠ 0 := by
    rintro rfl
    simp at hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hv'0 : v' ≠ 0 := by
    rintro rfl
    simp at hv'
  have hχpos : 0 < ‖χ‖ := norm_pos_iff.mpr hχ
  have hden_pos : 0 < ‖χ‖ * ‖v‖ * ‖v'‖ :=
    mul_pos (mul_pos hχpos (norm_pos_iff.mpr hv0)) (norm_pos_iff.mpr hv'0)
  have hden_le : ‖χ‖ * ‖v‖ * ‖v'‖ ≤ ‖χ‖ * R ^ 2 := by
    calc ‖χ‖ * ‖v‖ * ‖v'‖ = ‖χ‖ * (‖v‖ * ‖v'‖) := mul_assoc _ _ _
      _ ≤ ‖χ‖ * (R * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hvR hv'R (norm_nonneg _) hR.le) hχpos.le
      _ = ‖χ‖ * R ^ 2 := by rw [sq]
  rw [chordalDist_eq_of_inner_eq_one hχ hv hv', ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le

/-! ### Uncoupled diagonal projective contraction model and sharpness witnesses -/

/-- The uncoupled diagonal model matrix `diag(γ, 1)` on `ℂ²`. -/
def diagModelMatrix (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![γ, 0], ![0, 1]]

theorem diagModelMatrix_def (γ : ℂ) :
    diagModelMatrix γ = Matrix.of ![![γ, 0], ![0, 1]] := by rfl

@[simp, grind =]
theorem diagModelMatrix_zero_zero (γ : ℂ) : diagModelMatrix γ 0 0 = γ := by rfl

@[simp, grind =]
theorem diagModelMatrix_zero_one (γ : ℂ) : diagModelMatrix γ 0 1 = 0 := by rfl

@[simp, grind =]
theorem diagModelMatrix_one_zero (γ : ℂ) : diagModelMatrix γ 1 0 = 0 := by rfl

@[simp, grind =]
theorem diagModelMatrix_one_one (γ : ℂ) : diagModelMatrix γ 1 1 = 1 := by rfl

/-- Determinant of `diagModelMatrix γ`. -/
@[simp]
theorem det_diagModelMatrix (γ : ℂ) : (diagModelMatrix γ).det = γ := by
  simp [Matrix.det_fin_two]

/-- At `γ = 1`, `diagModelMatrix 1` is the `2 × 2` identity matrix. -/
theorem diagModelMatrix_one : diagModelMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Multiplicativity of `diagModelMatrix`. -/
theorem diagModelMatrix_mul (γ₁ γ₂ : ℂ) :
    diagModelMatrix γ₁ * diagModelMatrix γ₂ = diagModelMatrix (γ₁ * γ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem toEuclideanLin_diagModelMatrix_zero (γ : ℂ) (u : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toEuclideanLin (diagModelMatrix γ) u 0 = γ * u 0 := by
  rw [toEuclideanLin_fin2_zero]; simp

@[simp, grind =]
theorem toEuclideanLin_diagModelMatrix_one (γ : ℂ) (u : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toEuclideanLin (diagModelMatrix γ) u 1 = u 1 := by
  rw [toEuclideanLin_fin2_one]; simp

/-- The second standard basis vector `e₂ = (0, 1)` in `EuclideanSpace ℂ (Fin 2)`. -/
def basisVecTwo : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

theorem basisVecTwo_def : basisVecTwo = WithLp.toLp 2 ![0, 1] := by rfl

@[simp, grind =]
theorem basisVecTwo_zero : basisVecTwo 0 = 0 := by rfl

@[simp, grind =]
theorem basisVecTwo_one : basisVecTwo 1 = 1 := by rfl

/-- The second standard basis vector `basisVecTwo` is nonzero. -/
theorem basisVecTwo_ne_zero : basisVecTwo ≠ 0 := by
  intro h
  have h1 : basisVecTwo 1 = 0 := by simp [h]
  norm_num at h1

/-- The Euclidean norm of `basisVecTwo` is `1`. -/
@[simp]
theorem norm_basisVecTwo : ‖basisVecTwo‖ = 1 := by
  have hsq : ‖basisVecTwo‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_fin2]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Every `diagModelMatrix γ` fixes `basisVecTwo`. -/
@[simp]
theorem toEuclideanLin_diagModelMatrix_basisVecTwo (γ : ℂ) :
    Matrix.toEuclideanLin (diagModelMatrix γ) basisVecTwo = basisVecTwo := by
  ext i
  fin_cases i <;> simp

/-- Formula for the chordal distance from `u` to `basisVecTwo`: `‖u 0‖ / ‖u‖`. -/
theorem chordalDist_basisVecTwo_right (u : EuclideanSpace ℂ (Fin 2)) :
    chordalDist u basisVecTwo = ‖u 0‖ / ‖u‖ := by
  rw [chordalDist_def, complexDet2_apply, basisVecTwo_zero, basisVecTwo_one, norm_basisVecTwo,
    mul_one, mul_zero, sub_zero, mul_one]

/-- Formula for the chordal distance from `basisVecTwo` to `u`: `‖u 0‖ / ‖u‖`. -/
theorem chordalDist_basisVecTwo_left (u : EuclideanSpace ℂ (Fin 2)) :
    chordalDist basisVecTwo u = ‖u 0‖ / ‖u‖ := by
  rw [chordalDist_comm, chordalDist_basisVecTwo_right]

private lemma norm_le_sqrt_two_mul_norm_diagModelMatrix {γ : ℂ} {r₀ : ℝ}
    {u : EuclideanSpace ℂ (Fin 2)} (hr₀ : r₀ ≤ 1 / Real.sqrt 2)
    (hu_dist : chordalDist u basisVecTwo ≤ r₀) :
    ‖u‖ ≤ Real.sqrt 2 * ‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  have hr₀_nonneg : 0 ≤ r₀ := (chordalDist_nonneg u basisVecTwo).trans hu_dist
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu0_le : ‖u 0‖ ≤ r₀ * ‖u‖ := by
    rw [chordalDist_basisVecTwo_right] at hu_dist
    exact (div_le_iff₀ hun).mp hu_dist
  have hr₀_sq : r₀ ^ 2 ≤ 1 / 2 := by
    have hsqrt2 : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [← hsqrt2]
    exact sq_le_sq₀ hr₀_nonneg (by positivity) |>.mpr hr₀
  have hu0_sq : ‖u 0‖ ^ 2 ≤ 1 / 2 * ‖u‖ ^ 2 := by
    calc ‖u 0‖ ^ 2 ≤ (r₀ * ‖u‖) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr₀_nonneg hun.le) |>.mpr hu0_le
      _ = r₀ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
      _ ≤ 1 / 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hr₀_sq (sq_nonneg _)
  have hu_sq : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * ‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num),
      norm_sq_fin2 (Matrix.toEuclideanLin (diagModelMatrix γ) u),
      toEuclideanLin_diagModelMatrix_zero, toEuclideanLin_diagModelMatrix_one]
    have h1 : ‖u‖ ^ 2 ≤ 2 * ‖u 1‖ ^ 2 := by
      have hsum := norm_sq_fin2 u
      linarith
    have h2 : 0 ≤ ‖γ * u 0‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hu_sq

/-- For `γ ≠ 0`, `diagModelMatrix γ` maps every nonzero vector to a nonzero vector. -/
theorem toEuclideanLin_diagModelMatrix_ne_zero {γ : ℂ} {u : EuclideanSpace ℂ (Fin 2)}
    (hγ : γ ≠ 0) (hu : u ≠ 0) :
    Matrix.toEuclideanLin (diagModelMatrix γ) u ≠ 0 := by
  intro hMu
  apply hu
  ext i
  fin_cases i
  · have h0 : Matrix.toEuclideanLin (diagModelMatrix γ) u 0 = 0 := by simp [hMu]
    rw [toEuclideanLin_diagModelMatrix_zero, mul_eq_zero] at h0
    simpa [Fin.zero_eta] using h0.resolve_left hγ
  · have h1 : Matrix.toEuclideanLin (diagModelMatrix γ) u 1 = 0 := by simp [hMu]
    rw [toEuclideanLin_diagModelMatrix_one] at h1
    simpa [Fin.mk_one] using h1

/-- For `γ ≠ 0`, `diagModelMatrix γ` acts injectively on `EuclideanSpace ℂ (Fin 2)`. -/
theorem injective_toEuclideanLin_diagModelMatrix {γ : ℂ} (hγ : γ ≠ 0) :
    Function.Injective (Matrix.toEuclideanLin (diagModelMatrix γ)) := by
  intro u w h
  by_contra hne
  exact toEuclideanLin_diagModelMatrix_ne_zero hγ (sub_ne_zero.mpr hne)
    (by rw [map_sub, h, sub_self])

/-- Every `diagModelMatrix γ` (`γ ≠ 0`) fixes the projective line `[basisVecTwo]` in
`Projectivization ℂ (EuclideanSpace ℂ (Fin 2))`. -/
theorem map_diagModelMatrix_basisVecTwo {γ : ℂ} (hγ : γ ≠ 0) :
    Projectivization.map (Matrix.toEuclideanLin (diagModelMatrix γ))
      (injective_toEuclideanLin_diagModelMatrix hγ)
      (Projectivization.mk ℂ basisVecTwo basisVecTwo_ne_zero) =
      Projectivization.mk ℂ basisVecTwo basisVecTwo_ne_zero := by
  rw [Projectivization.map_mk]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨1, by rw [one_smul, toEuclideanLin_diagModelMatrix_basisVecTwo]⟩

/-- Two-vector chordal contraction bound `d_ℙ([M_γ u], [M_γ w]) ≤ 2 ‖γ‖ d_ℙ([u], [w])` on the
`r₀`-tube around `basisVecTwo` for `r₀ ≤ 1 / √2`. -/
theorem chordalDist_diagModelMatrix_le {γ : ℂ} {r₀ : ℝ} {u w : EuclideanSpace ℂ (Fin 2)}
    (hr₀ : r₀ ≤ 1 / Real.sqrt 2) (hu : u ≠ 0) (hw : w ≠ 0)
    (hu_dist : chordalDist u basisVecTwo ≤ r₀)
    (hw_dist : chordalDist w basisVecTwo ≤ r₀) :
    chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u)
      (Matrix.toEuclideanLin (diagModelMatrix γ) w) ≤ 2 * ‖γ‖ * chordalDist u w := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hMu_le := norm_le_sqrt_two_mul_norm_diagModelMatrix (γ := γ) hr₀ hu_dist
  have hMw_le := norm_le_sqrt_two_mul_norm_diagModelMatrix (γ := γ) hr₀ hw_dist
  have hMu_pos : 0 < ‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hMu_le
    linarith
  have hprod : ‖u‖ * ‖w‖ ≤
      2 * (‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖ *
        ‖Matrix.toEuclideanLin (diagModelMatrix γ) w‖) := by
    calc ‖u‖ * ‖w‖
        ≤ (Real.sqrt 2 * ‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖) *
            (Real.sqrt 2 * ‖Matrix.toEuclideanLin (diagModelMatrix γ) w‖) :=
          mul_le_mul hMu_le hMw_le hwn.le (by positivity)
      _ = (Real.sqrt 2 * Real.sqrt 2) *
            (‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖ *
              ‖Matrix.toEuclideanLin (diagModelMatrix γ) w‖) := by ring
      _ = 2 * (‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖ *
            ‖Matrix.toEuclideanLin (diagModelMatrix γ) w‖) := by
          rw [Real.mul_self_sqrt (by norm_num)]
  have hdiv : ‖u‖ * ‖w‖ / 2 ≤
      ‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖ *
        ‖Matrix.toEuclideanLin (diagModelMatrix γ) w‖ := by linarith
  rw [chordalDist_def, chordalDist_def, complexDet2_toEuclideanLin, det_diagModelMatrix, norm_mul]
  calc ‖γ‖ * ‖complexDet2 u w‖ /
        (‖Matrix.toEuclideanLin (diagModelMatrix γ) u‖ *
          ‖Matrix.toEuclideanLin (diagModelMatrix γ) w‖)
      ≤ ‖γ‖ * ‖complexDet2 u w‖ / (‖u‖ * ‖w‖ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdiv
    _ = 2 * ‖γ‖ * (‖complexDet2 u w‖ / (‖u‖ * ‖w‖)) := by ring

/-- Tube shrinkage bound `d_ℙ([M_γ u], [e₂]) ≤ 2 ‖γ‖ r₀` for `r₀ ≤ 1 / √2` and
`d_ℙ([u], [e₂]) ≤ r₀`. -/
theorem chordalDist_diagModelMatrix_basisVecTwo_le {γ : ℂ} {r₀ : ℝ}
    {u : EuclideanSpace ℂ (Fin 2)} (hr₀ : r₀ ≤ 1 / Real.sqrt 2) (hu : u ≠ 0)
    (hu_dist : chordalDist u basisVecTwo ≤ r₀) :
    chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u) basisVecTwo ≤ 2 * ‖γ‖ * r₀ := by
  have hr₀_nonneg : 0 ≤ r₀ := (chordalDist_nonneg u basisVecTwo).trans hu_dist
  have hbase : chordalDist basisVecTwo basisVecTwo ≤ r₀ := by
    rwa [chordalDist_self]
  calc chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u) basisVecTwo
      = chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u)
          (Matrix.toEuclideanLin (diagModelMatrix γ) basisVecTwo) := by
        rw [toEuclideanLin_diagModelMatrix_basisVecTwo]
    _ ≤ 2 * ‖γ‖ * chordalDist u basisVecTwo :=
        chordalDist_diagModelMatrix_le hr₀ hu basisVecTwo_ne_zero hu_dist hbase
    _ ≤ 2 * ‖γ‖ * r₀ :=
        mul_le_mul_of_nonneg_left hu_dist (by positivity)

/-- Strict forward invariance `d_ℙ([M_γ u], [e₂]) < r₀` of the closed `r₀`-tube around `basisVecTwo`
whenever `‖γ‖ < 1` and `0 < r₀ ≤ 1 / √2`. -/
theorem chordalDist_diagModelMatrix_basisVecTwo_lt {γ : ℂ} {r₀ : ℝ}
    {u : EuclideanSpace ℂ (Fin 2)} (hγ₁ : ‖γ‖ < 1) (hr₀_pos : 0 < r₀)
    (hr₀ : r₀ ≤ 1 / Real.sqrt 2) (hu : u ≠ 0) (hu_dist : chordalDist u basisVecTwo ≤ r₀) :
    chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u) basisVecTwo < r₀ := by
  by_cases hu0 : u 0 = 0
  · rw [chordalDist_basisVecTwo_right, toEuclideanLin_diagModelMatrix_zero, hu0, mul_zero,
      norm_zero, zero_div]
    exact hr₀_pos
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hu1_pos : 0 < ‖u 1‖ ^ 2 := by
      have h0 := norm_le_sqrt_two_mul_norm_diagModelMatrix (γ := 0) hr₀ hu_dist
      have hnorm0 : ‖Matrix.toEuclideanLin (diagModelMatrix 0) u‖ ^ 2 = ‖u 1‖ ^ 2 := by
        rw [norm_sq_fin2]
        simp
      have hsq : ‖u‖ ^ 2 ≤ 2 * ‖u 1‖ ^ 2 := by
        have hsq' : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * ‖Matrix.toEuclideanLin (diagModelMatrix 0) u‖) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr h0
        rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm0] at hsq'
        exact hsq'
      have hun_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hun
      linarith
    have hγ_sq : ‖γ‖ ^ 2 < 1 := by
      have h1 : ‖γ‖ ^ 2 < 1 ^ 2 := sq_lt_sq₀ (norm_nonneg γ) zero_le_one |>.mpr hγ₁
      simpa using h1
    have hu0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hlt_sq :
        chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u) basisVecTwo ^ 2 <
          chordalDist u basisVecTwo ^ 2 := by
      rw [chordalDist_basisVecTwo_right, chordalDist_basisVecTwo_right, div_pow, div_pow,
        toEuclideanLin_diagModelMatrix_zero, norm_mul, mul_pow,
        norm_sq_fin2 (Matrix.toEuclideanLin (diagModelMatrix γ) u), norm_sq_fin2 u,
        toEuclideanLin_diagModelMatrix_zero, toEuclideanLin_diagModelMatrix_one, norm_mul, mul_pow]
      have hden1 : 0 < ‖γ‖ ^ 2 * ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by positivity
      have hden2 : 0 < ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by positivity
      rw [div_lt_div_iff₀ hden1 hden2]
      have hdiff : 0 < (1 - ‖γ‖ ^ 2) * (‖u 0‖ ^ 2 * ‖u 1‖ ^ 2) :=
        mul_pos (sub_pos.mpr hγ_sq) (mul_pos hu0_pos hu1_pos)
      nlinarith
    have hlt :
        chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u) basisVecTwo <
          chordalDist u basisVecTwo := by
      by_contra hge
      push Not at hge
      have hsq_ge := sq_le_sq₀ (chordalDist_nonneg _ _) (chordalDist_nonneg _ _) |>.mpr hge
      linarith
    exact hlt.trans_le hu_dist

/-- Complete projective contraction theorem for the uncoupled diagonal model
`diagModelMatrix γ = diag(γ, 1)` on the `r₀`-tube around `basisVecTwo` (`0 < ‖γ‖ < 1`,
`0 < r₀ ≤ 1 / √2`): nonvanishing, strict tube invariance `< r₀`, `2 ‖γ‖ r₀` shrinkage toward
`basisVecTwo`, and `2 ‖γ‖`-Lipschitz projective contraction. -/
theorem diagModelMatrix_projective_contraction {γ : ℂ} {r₀ : ℝ}
    {u w : EuclideanSpace ℂ (Fin 2)} (hγ₀ : 0 < ‖γ‖) (hγ₁ : ‖γ‖ < 1)
    (hr₀_pos : 0 < r₀) (hr₀ : r₀ ≤ 1 / Real.sqrt 2) (hu : u ≠ 0) (hw : w ≠ 0)
    (hu_dist : chordalDist u basisVecTwo ≤ r₀)
    (hw_dist : chordalDist w basisVecTwo ≤ r₀) :
    Matrix.toEuclideanLin (diagModelMatrix γ) u ≠ 0 ∧
      chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u) basisVecTwo < r₀ ∧
      chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u) basisVecTwo ≤ 2 * ‖γ‖ * r₀ ∧
      chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) u)
        (Matrix.toEuclideanLin (diagModelMatrix γ) w) ≤ 2 * ‖γ‖ * chordalDist u w :=
  ⟨toEuclideanLin_diagModelMatrix_ne_zero (norm_pos_iff.mp hγ₀) hu,
    chordalDist_diagModelMatrix_basisVecTwo_lt hγ₁ hr₀_pos hr₀ hu hu_dist,
    chordalDist_diagModelMatrix_basisVecTwo_le hr₀ hu hu_dist,
    chordalDist_diagModelMatrix_le hr₀ hu hw hu_dist hw_dist⟩

/-- The vector `(1, 1) ∈ EuclideanSpace ℂ (Fin 2)` lies at chordal distance `1 / √2` from
`basisVecTwo`. -/
theorem chordalDist_one_one_basisVecTwo :
    chordalDist (WithLp.toLp 2 ![1, 1]) basisVecTwo = 1 / Real.sqrt 2 := by
  rw [chordalDist_basisVecTwo_right]
  have hnorm : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℂ (Fin 2))‖ = Real.sqrt 2 := by
    have hsq : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [norm_sq_fin2, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq
  rw [hnorm]
  simp

/-- Sharpness witness for `‖γ‖ < 1`: at the boundary value `γ = 1`, `diagModelMatrix 1` leaves
`chordalDist (WithLp.toLp 2 ![1, 1]) basisVecTwo = 1 / √2` unchanged rather than contracting it. -/
theorem chordalDist_diagModelMatrix_one_basisVecTwo :
    chordalDist (Matrix.toEuclideanLin (diagModelMatrix 1) (WithLp.toLp 2 ![1, 1]))
      basisVecTwo = 1 / Real.sqrt 2 := by
  have hid : Matrix.toEuclideanLin (diagModelMatrix 1) (WithLp.toLp 2 ![1, 1]) =
      WithLp.toLp 2 ![1, 1] := by
    ext i
    fin_cases i
    · simpa using toEuclideanLin_diagModelMatrix_zero 1 (WithLp.toLp 2 ![1, 1])
    · simpa using toEuclideanLin_diagModelMatrix_one 1 (WithLp.toLp 2 ![1, 1])
  rw [hid]
  exact chordalDist_one_one_basisVecTwo

/-- At `γ = 1`, `diagModelMatrix 1` does not strictly contract chordal distance to `basisVecTwo`. -/
theorem not_chordalDist_diagModelMatrix_one_lt :
    ¬ chordalDist (Matrix.toEuclideanLin (diagModelMatrix 1) (WithLp.toLp 2 ![1, 1]))
        basisVecTwo < chordalDist (WithLp.toLp 2 ![1, 1]) basisVecTwo := by
  rw [chordalDist_diagModelMatrix_one_basisVecTwo, chordalDist_one_one_basisVecTwo]
  exact lt_irrefl _

/-- Radius sharpness witness: outside the `1 / √2` tube, the orthogonal basis vector `(1, 0)` has
`d_ℙ([M_γ (1, 0)], [e₂]) = 1` for every `γ ≠ 0`, so `M_γ` does not contract `(1, 0)` toward
`basisVecTwo`. -/
theorem chordalDist_diagModelMatrix_basisVecOne_basisVecTwo {γ : ℂ} (hγ : γ ≠ 0) :
    chordalDist (Matrix.toEuclideanLin (diagModelMatrix γ) (WithLp.toLp 2 ![1, 0]))
      basisVecTwo = 1 := by
  rw [chordalDist_basisVecTwo_right, toEuclideanLin_diagModelMatrix_zero]
  have hnorm :
      ‖Matrix.toEuclideanLin (diagModelMatrix γ) (WithLp.toLp 2 ![1, 0])‖ = ‖γ‖ := by
    have hsq :
        ‖Matrix.toEuclideanLin (diagModelMatrix γ) (WithLp.toLp 2 ![1, 0])‖ ^ 2 = ‖γ‖ ^ 2 := by
      rw [norm_sq_fin2, toEuclideanLin_diagModelMatrix_zero, toEuclideanLin_diagModelMatrix_one]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm]
  simp [div_self (norm_ne_zero_iff.mpr hγ)]

end PaperLib.Gabor
