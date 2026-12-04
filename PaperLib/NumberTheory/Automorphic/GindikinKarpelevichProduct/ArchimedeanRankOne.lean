module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Calculus.RealCharts

/-!
# Archimedean Rank-One Gindikin–Karpelevich Integrals and Spherical Plancherel Theory

This module develops the archimedean rank-one Gindikin–Karpelevich intertwining evaluation and
spherical Plancherel theory for $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SO}(2)$ and
$\mathrm{SL}(2, \mathbb{C}) / \mathrm{SU}(2)$ on Mathlib's `Matrix.SpecialLinearGroup (Fin 2) ℝ`,
`Matrix.SpecialLinearGroup (Fin 2) ℂ`, Lebesgue Bochner integrals, and Deligne's Gamma factors
`Complex.Gammaℝ` and `Complex.Gammaℂ`, using standard Lean axioms only.

## References

- S. G. Gindikin and F. I. Karpelevich, *Dokl. Akad. Nauk SSSR* **145** (1962), 252–255.
- R. P. Langlands, *Euler Products*, Yale Mathematical Monographs 1, Yale University Press, 1971.
- F. Shahidi, *On certain $L$-functions*, Amer. J. Math. **103** (1981), 297–355.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ComplexConjugate ENNReal Topology

namespace AutomorphicForm.GindikinKarpelevich.Archimedean

/-! ### 1. Concrete `SL(2, ℝ)` Subgroups, Bottom-Row Invariant, and Iwasawa Decomposition -/

private lemma mat_fin_two_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Upper triangular unipotent element `[[1, x], [0, 1]]` in `SL(2, ℝ)`. -/
noncomputable def realUnipotentSL2 (x : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![1, x], ![0, 1]], by simp [Matrix.det_fin_two_of]⟩

/-- Diagonal split-torus element `[[t, 0], [0, t⁻¹]]` in `SL(2, ℝ)`. -/
noncomputable def realTorusSL2 (t : ℝˣ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![(t : ℝ), 0], ![0, ((t⁻¹ : ℝˣ) : ℝ)]], by simp [Matrix.det_fin_two_of]⟩

/-- Maximal compact rotation element `[[cos θ, -sin θ], [sin θ, cos θ]]` in `SL(2, ℝ)`. -/
noncomputable def realRotationSL2 (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]], by
    rw [Matrix.det_fin_two_of]
    linear_combination Real.cos_sq_add_sin_sq θ⟩

/-- Standard long Weyl representative `[[0, -1], [1, 0]]` in `SL(2, ℝ)`. -/
noncomputable def realLongWeylSL2 : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by norm_num [Matrix.det_fin_two_of]⟩

/-- Euclidean squared norm `(g 1 0)^2 + (g 1 1)^2` of the bottom row of `g ∈ SL(2, ℝ)`. -/
noncomputable def realBottomRowSq (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℝ :=
  (g.1 1 0) ^ 2 + (g.1 1 1) ^ 2

/-- Normalized `SO(2)`-spherical principal-series section on `SL(2, ℝ)`. -/
noncomputable def realSphericalSection (s : ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  ((realBottomRowSq g : ℝ) : ℂ) ^ (-(s + 1) / 2)

@[simp] private lemma coe_realUnipotentSL2 (x : ℝ) :
    (realUnipotentSL2 x : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, x], ![0, 1]] := rfl

@[simp] private lemma coe_realTorusSL2 (t : ℝˣ) :
    (realTorusSL2 t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![(t : ℝ), 0], ![0, (t : ℝ)⁻¹]] := by simp [realTorusSL2]

@[simp] private lemma coe_realRotationSL2 (θ : ℝ) :
    (realRotationSL2 θ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := rfl

@[simp] private lemma coe_realLongWeylSL2 :
    (realLongWeylSL2 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, -1], ![1, 0]] := rfl

private lemma realBottomRowSq_eq (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    realBottomRowSq g =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 + ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 := rfl

/-- Evaluating `realUnipotentSL2` at `0` gives the identity of `SL(2, ℝ)`. -/
@[simp]
theorem realUnipotentSL2_zero : realUnipotentSL2 0 = 1 :=
  Subtype.ext (mat_fin_two_ext rfl rfl rfl rfl)

/-- Additivity of `realUnipotentSL2`. -/
theorem realUnipotentSL2_add (x y : ℝ) :
    realUnipotentSL2 (x + y) = realUnipotentSL2 x * realUnipotentSL2 y :=
  Subtype.ext (by simp [add_comm])

/-- Inversion of `realUnipotentSL2`. -/
theorem realUnipotentSL2_neg (x : ℝ) : (realUnipotentSL2 x)⁻¹ = realUnipotentSL2 (-x) := by
  rw [inv_eq_iff_mul_eq_one, ← realUnipotentSL2_add]
  simp

/-- Evaluating `realTorusSL2` at `1` gives the identity of `SL(2, ℝ)`. -/
@[simp]
theorem realTorusSL2_one : realTorusSL2 1 = 1 :=
  Subtype.ext (mat_fin_two_ext rfl rfl rfl (by simp))

/-- Multiplicativity of `realTorusSL2`. -/
theorem realTorusSL2_mul (t₁ t₂ : ℝˣ) :
    realTorusSL2 (t₁ * t₂) = realTorusSL2 t₁ * realTorusSL2 t₂ :=
  Subtype.ext (by simp [mul_comm])

/-- Inversion of `realTorusSL2`. -/
theorem realTorusSL2_inv (t : ℝˣ) : (realTorusSL2 t)⁻¹ = realTorusSL2 t⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← realTorusSL2_mul]
  simp

/-- Conjugating `realUnipotentSL2 x` by `realTorusSL2 t` scales `x` by `t ^ 2`. -/
theorem realTorusSL2_conj_unipotent (t : ℝˣ) (x : ℝ) :
    realTorusSL2 t * realUnipotentSL2 x * (realTorusSL2 t)⁻¹ =
      realUnipotentSL2 ((t : ℝ) ^ 2 * x) := by
  rw [realTorusSL2_inv]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_realTorusSL2, coe_realUnipotentSL2,
    Units.val_inv_eq_inv_val, inv_inv, Matrix.mul_fin_two]
  refine mat_fin_two_ext (by simp [t.ne_zero]) ?_ (by simp) (by simp [t.ne_zero])
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Evaluating `realRotationSL2` at `0` gives the identity of `SL(2, ℝ)`. -/
@[simp]
theorem realRotationSL2_zero : realRotationSL2 0 = 1 :=
  Subtype.ext (mat_fin_two_ext (by simp) (by simp) (by simp) (by simp))

/-- Angle addition for `realRotationSL2`. -/
theorem realRotationSL2_add (θ₁ θ₂ : ℝ) :
    realRotationSL2 (θ₁ + θ₂) = realRotationSL2 θ₁ * realRotationSL2 θ₂ := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_realRotationSL2, Matrix.mul_fin_two]
  refine mat_fin_two_ext ?_ ?_ ?_ ?_
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Real.cos_add]
    ring
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.sin_add]
    ring
  · simp [Real.sin_add]
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_add]
    ring

/-- Inversion of `realRotationSL2`. -/
theorem realRotationSL2_neg (θ : ℝ) : (realRotationSL2 θ)⁻¹ = realRotationSL2 (-θ) := by
  rw [inv_eq_iff_mul_eq_one, ← realRotationSL2_add]
  simp

/-- Every `realRotationSL2 θ` belongs to `Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem realRotationSL2_mem_specialOrthogonalGroup (θ : ℝ) :
    (realRotationSL2 θ).1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [coe_realRotationSL2, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  exact ⟨rfl, rfl, by linear_combination Real.cos_sq_add_sin_sq θ⟩

/-- Every matrix in `SL(2, ℝ) ∩ SO(2)` arises as `realRotationSL2 θ` for some angle `θ : ℝ`. -/
theorem exists_realRotationSL2_of_mem_specialOrthogonalGroup
    {k : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hk : k.1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ∃ θ : ℝ, k = realRotationSL2 θ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hk
  rcases hk with ⟨hdiag, hoff, hunit⟩
  have hunit' : (k.1 0 0) ^ 2 + (k.1 1 0) ^ 2 = 1 := by
    rw [hoff] at hunit
    linear_combination hunit
  let z : ℂ := ⟨k.1 0 0, k.1 1 0⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [show k.1 0 0 * k.1 0 0 + k.1 1 0 * k.1 1 0 = 1 by linear_combination hunit', Real.sqrt_one]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  refine ⟨Complex.arg z, Subtype.ext ?_⟩
  have hcos : Real.cos (Complex.arg z) = k.1 0 0 := by rw [Complex.cos_arg hz, hnorm, div_one]
  have hsin : Real.sin (Complex.arg z) = k.1 1 0 := by rw [Complex.sin_arg z, hnorm, div_one]
  rw [coe_realRotationSL2]
  refine mat_fin_two_ext hcos.symm ?_ hsin.symm ?_
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

/-- The long Weyl element `realLongWeylSL2` equals `realRotationSL2 (π / 2)`. -/
theorem realLongWeylSL2_eq_rotation : realLongWeylSL2 = realRotationSL2 (Real.pi / 2) :=
  Subtype.ext (by simp [coe_realLongWeylSL2, coe_realRotationSL2])

/-- Squaring `realLongWeylSL2` gives the central element `realTorusSL2 (-1)`. -/
theorem realLongWeylSL2_sq : realLongWeylSL2 ^ 2 = realTorusSL2 (-1) :=
  Subtype.ext (by simp [sq])

/-- At the identity of `SL(2, ℝ)`, `realBottomRowSq` evaluates to `1`. -/
@[simp]
theorem realBottomRowSq_one : realBottomRowSq 1 = 1 := by simp [realBottomRowSq]

/-- Because `det g = 1`, `0 < realBottomRowSq g` for every `g ∈ SL(2, ℝ)`. -/
theorem realBottomRowSq_pos (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 < realBottomRowSq g := by
  unfold realBottomRowSq
  by_contra hle
  push Not at hle
  have h10 : g.1 1 0 = 0 := by nlinarith [sq_nonneg (g.1 1 0), sq_nonneg (g.1 1 1)]
  have h11 : g.1 1 1 = 0 := by nlinarith [sq_nonneg (g.1 1 0), sq_nonneg (g.1 1 1)]
  have hdet := g.2
  rw [Matrix.det_fin_two, h10, h11] at hdet
  norm_num at hdet

/-- Right-invariance of `realBottomRowSq` under `SL(2, ℝ) ∩ SO(2)`. -/
theorem realBottomRowSq_mul_specialOrthogonal (g k : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hk : k.1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    realBottomRowSq (g * k) = realBottomRowSq g := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hk
  rcases hk with ⟨hdiag, hoff, hunit⟩
  rw [realBottomRowSq_eq, realBottomRowSq_eq, Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  change (g.1 1 0 * k.1 0 0 + g.1 1 1 * k.1 1 0) ^ 2 +
      (g.1 1 0 * k.1 0 1 + g.1 1 1 * k.1 1 1) ^ 2 = (g.1 1 0) ^ 2 + (g.1 1 1) ^ 2
  rw [← hdiag, hoff]
  have hunit' : (k.1 0 0) ^ 2 + (-k.1 1 0) ^ 2 = 1 := by rwa [← hoff]
  linear_combination ((g.1 1 0) ^ 2 + (g.1 1 1) ^ 2) * hunit'

/-- Right-invariance of `realBottomRowSq` under `realRotationSL2 θ`. -/
@[simp]
theorem realBottomRowSq_mul_rotation (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (θ : ℝ) :
    realBottomRowSq (g * realRotationSL2 θ) = realBottomRowSq g :=
  realBottomRowSq_mul_specialOrthogonal g (realRotationSL2 θ)
    (realRotationSL2_mem_specialOrthogonalGroup θ)

/-- Left-invariance of `realBottomRowSq` under `realUnipotentSL2 x`. -/
@[simp]
theorem realBottomRowSq_unipotent_mul (x : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    realBottomRowSq (realUnipotentSL2 x * g) = realBottomRowSq g := by
  rw [realBottomRowSq_eq, realBottomRowSq_eq]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Left-scaling of `realBottomRowSq` under `realTorusSL2 t` by `(t : ℝ)⁻¹ ^ 2`. -/
@[simp]
theorem realBottomRowSq_torus_mul (t : ℝˣ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    realBottomRowSq (realTorusSL2 t * g) = (t : ℝ)⁻¹ ^ 2 * realBottomRowSq g := by
  rw [realBottomRowSq_eq, realBottomRowSq_eq]
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_realTorusSL2, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, zero_add]
  ring

/-- On `realLongWeylSL2 * realUnipotentSL2 x`, `realBottomRowSq` equals `1 + x ^ 2`. -/
@[simp]
theorem realBottomRowSq_longWeyl_mul_unipotent (x : ℝ) :
    realBottomRowSq (realLongWeylSL2 * realUnipotentSL2 x) = 1 + x ^ 2 := by
  simp [realBottomRowSq_eq]

/-- Explicit real Iwasawa decomposition `SL(2, ℝ) = N A⁺ SO(2)`. -/
theorem exists_real_iwasawa_sl2 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ (u : ℝ) (t : ℝˣ) (θ : ℝ),
      0 < (t : ℝ) ∧ g = realUnipotentSL2 u * realTorusSL2 t * realRotationSL2 θ := by
  let q := realBottomRowSq g
  have hq : 0 < q := realBottomRowSq_pos g
  let r := √q
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hr_ne : r ≠ 0 := hr.ne'
  have hr_sq : r ^ 2 = (g.1 1 0) ^ 2 + (g.1 1 1) ^ 2 := Real.sq_sqrt hq.le
  let z : ℂ := ⟨g.1 1 1 / r, g.1 1 0 / r⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have hz1 : g.1 1 1 / r * (g.1 1 1 / r) + g.1 1 0 / r * (g.1 1 0 / r) = 1 := by
      field_simp [hr_ne]
      linarith [hr_sq]
    rw [hz1, Real.sqrt_one]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  let θ := Complex.arg z
  have hcos : Real.cos θ = g.1 1 1 / r := by rw [Complex.cos_arg hz, hnorm, div_one]
  have hsin : Real.sin θ = g.1 1 0 / r := by rw [Complex.sin_arg z, hnorm, div_one]
  let t : ℝˣ := Units.mk0 r⁻¹ (inv_ne_zero hr_ne)
  let u : ℝ := (g.1 0 0 * g.1 1 0 + g.1 0 1 * g.1 1 1) / q
  refine ⟨u, t, θ, inv_pos.mpr hr, Subtype.ext ?_⟩
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 :=
    (Matrix.det_fin_two g.1).symm.trans g.2
  have hq_eq : q = r ^ 2 := (Real.sq_sqrt hq.le).symm
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_realUnipotentSL2, coe_realTorusSL2,
    coe_realRotationSL2, Matrix.mul_fin_two, t, Units.val_mk0, inv_inv, hcos, hsin, u, hq_eq,
    zero_mul, mul_zero, one_mul, add_zero, zero_add]
  refine mat_fin_two_ext ?_ ?_ ?_ ?_
  · simp only [Matrix.of_apply, Matrix.cons_val_zero]
    change g.1 0 0 = _
    field_simp [hr_ne]
    linear_combination g.1 1 1 * hdet + g.1 0 0 * hr_sq
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change g.1 0 1 = _
    field_simp [hr_ne]
    linear_combination -g.1 1 0 * hdet + g.1 0 1 * hr_sq
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    change g.1 1 0 = _
    field_simp [hr_ne]
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change g.1 1 1 = _
    field_simp [hr_ne]

/-- Uniqueness of the unipotent and positive-torus coordinates in the `SL(2, ℝ)` Iwasawa
decomposition. -/
theorem eq_of_real_iwasawa_sl2 {u₁ u₂ : ℝ} {t₁ t₂ : ℝˣ} {θ₁ θ₂ : ℝ}
    (ht₁ : 0 < (t₁ : ℝ)) (ht₂ : 0 < (t₂ : ℝ))
    (heq : realUnipotentSL2 u₁ * realTorusSL2 t₁ * realRotationSL2 θ₁ =
      realUnipotentSL2 u₂ * realTorusSL2 t₂ * realRotationSL2 θ₂) :
    u₁ = u₂ ∧ t₁ = t₂ := by
  have hsq := congr_arg realBottomRowSq heq
  simp only [realBottomRowSq_mul_rotation, realBottomRowSq_unipotent_mul] at hsq
  rw [← mul_one (realTorusSL2 t₁), ← mul_one (realTorusSL2 t₂),
    realBottomRowSq_torus_mul, realBottomRowSq_torus_mul, realBottomRowSq_one] at hsq
  have ht_inv_eq : (t₁ : ℝ)⁻¹ = (t₂ : ℝ)⁻¹ := by
    have hdiff : ((t₁ : ℝ)⁻¹ - (t₂ : ℝ)⁻¹) * ((t₁ : ℝ)⁻¹ + (t₂ : ℝ)⁻¹) = 0 := by linarith
    have hsum : (t₁ : ℝ)⁻¹ + (t₂ : ℝ)⁻¹ ≠ 0 := (add_pos (inv_pos.mpr ht₁) (inv_pos.mpr ht₂)).ne'
    linarith [(mul_eq_zero.mp hdiff).resolve_right hsum]
  have ht_eq : t₁ = t₂ := Units.ext (inv_inj.mp ht_inv_eq)
  subst ht_eq
  refine ⟨?_, rfl⟩
  have hrot :
      (realTorusSL2 t₁)⁻¹ * ((realUnipotentSL2 u₂)⁻¹ * realUnipotentSL2 u₁) * realTorusSL2 t₁ =
        realRotationSL2 θ₂ * (realRotationSL2 θ₁)⁻¹ := by
    calc
      (realTorusSL2 t₁)⁻¹ * ((realUnipotentSL2 u₂)⁻¹ * realUnipotentSL2 u₁) * realTorusSL2 t₁ =
          (realUnipotentSL2 u₂ * realTorusSL2 t₁)⁻¹ *
            (realUnipotentSL2 u₁ * realTorusSL2 t₁ * realRotationSL2 θ₁) *
            (realRotationSL2 θ₁)⁻¹ := by group
      _ = (realUnipotentSL2 u₂ * realTorusSL2 t₁)⁻¹ *
            (realUnipotentSL2 u₂ * realTorusSL2 t₁ * realRotationSL2 θ₂) *
            (realRotationSL2 θ₁)⁻¹ := by rw [heq]
      _ = realRotationSL2 θ₂ * (realRotationSL2 θ₁)⁻¹ := by group
  rw [realTorusSL2_inv, realUnipotentSL2_neg, ← realUnipotentSL2_add, realRotationSL2_neg,
    ← realRotationSL2_add] at hrot
  have hmat := congr_arg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦
    (M : Matrix (Fin 2) (Fin 2) ℝ)) hrot
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_realTorusSL2, coe_realUnipotentSL2,
    coe_realRotationSL2, Units.val_inv_eq_inv_val, inv_inv, Matrix.mul_fin_two] at hmat
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hmat
  have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hmat
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, mul_zero, mul_one, add_zero, zero_add] at h01 h10
  have hzero : (t₁ : ℝ)⁻¹ * (-u₂ + u₁) * (t₁ : ℝ)⁻¹ = 0 := by linarith
  have hprod_ne : (t₁ : ℝ)⁻¹ ≠ 0 := inv_ne_zero ht₁.ne'
  have h1 : (t₁ : ℝ)⁻¹ * (-u₂ + u₁) = 0 := (mul_eq_zero.mp hzero).resolve_right hprod_ne
  linarith [(mul_eq_zero.mp h1).resolve_left hprod_ne]

/-- Evaluating `realSphericalSection s` at the identity gives `1`. -/
@[simp]
theorem realSphericalSection_one (s : ℂ) : realSphericalSection s 1 = 1 := by
  simp [realSphericalSection]

/-- Left `N(ℝ)`-invariance of `realSphericalSection`. -/
@[simp]
theorem realSphericalSection_unipotent_mul
    (s : ℂ) (x : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    realSphericalSection s (realUnipotentSL2 x * g) = realSphericalSection s g := by
  simp [realSphericalSection]

/-- Right `SO(2)`-invariance of `realSphericalSection`. -/
theorem realSphericalSection_mul_specialOrthogonal
    (s : ℂ) (g k : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hk : k.1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    realSphericalSection s (g * k) = realSphericalSection s g := by
  simp [realSphericalSection, realBottomRowSq_mul_specialOrthogonal g k hk]

/-- Right rotation-invariance of `realSphericalSection`. -/
@[simp]
theorem realSphericalSection_mul_rotation
    (s : ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (θ : ℝ) :
    realSphericalSection s (g * realRotationSL2 θ) = realSphericalSection s g := by
  simp [realSphericalSection]

/-- Left split-torus transformation law for `realSphericalSection`: scaling by `|t| ^ (s + 1)`. -/
theorem realSphericalSection_torus_mul
    (s : ℂ) (t : ℝˣ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    realSphericalSection s (realTorusSL2 t * g) =
      ((|(t : ℝ)| : ℝ) : ℂ) ^ (s + 1) * realSphericalSection s g := by
  unfold realSphericalSection
  rw [realBottomRowSq_torus_mul]
  have ha : 0 < |(t : ℝ)| := abs_pos.mpr t.ne_zero
  have hsq : (t : ℝ)⁻¹ ^ 2 = (|(t : ℝ)|⁻¹) ^ (2 : ℝ) := by
    rw [Real.rpow_two, inv_pow, inv_pow, sq_abs]
  rw [hsq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
    (Real.rpow_nonneg (inv_nonneg.mpr ha.le) _) (realBottomRowSq_pos g).le]
  congr 1
  rw [← Complex.cpow_mul_ofReal_nonneg (inv_nonneg.mpr ha.le), Complex.ofReal_ofNat,
    Complex.ofReal_inv, show (2 : ℂ) * (-(s + 1) / 2) = -(s + 1) by ring,
    Complex.inv_cpow_ofReal_nonneg ha.le, Complex.cpow_neg, inv_inv]

/-- Big-cell evaluation of `realSphericalSection`: `((1 + x ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2)`. -/
@[simp]
theorem realSphericalSection_longWeyl_mul_unipotent (s : ℂ) (x : ℝ) :
    realSphericalSection s (realLongWeylSL2 * realUnipotentSL2 x) =
      ((1 + x ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2) := by
  simp [realSphericalSection]

/-! ### 2. Real Archimedean Gindikin–Karpelevich Integral and Boundary Sharpness -/

/-- Real archimedean rank-one Gindikin–Karpelevich factor `Γ_ℝ(s) / Γ_ℝ(s + 1)`. -/
noncomputable def archimedeanGKFactor (s : ℂ) : ℂ :=
  Complex.Gammaℝ s / Complex.Gammaℝ (s + 1)

/-- Equivalence of `archimedeanGKFactor s` with `π ^ (1 / 2) * Γ(s / 2) / Γ((s + 1) / 2)`. -/
theorem archimedeanGKFactor_eq_pi_cpow_mul_Gamma_div (s : ℂ) :
    archimedeanGKFactor s =
      (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * Complex.Gamma (s / 2) / Complex.Gamma ((s + 1) / 2) := by
  unfold archimedeanGKFactor
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow :
      (Real.pi : ℂ) ^ (-s / 2) =
        (Real.pi : ℂ) ^ (-(s + 1) / 2) * (Real.pi : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hpi]
    congr 1
    ring
  have hpi_ne : (Real.pi : ℂ) ^ (-(s + 1) / 2) ≠ 0 := by simp [hpi]
  rw [hpow, mul_assoc, mul_div_mul_left _ _ hpi_ne]

/-- Identification of `archimedeanGKFactor s` with `Complex.betaIntegral (1 / 2) (s / 2)`. -/
theorem archimedeanGKFactor_eq_betaIntegral {s : ℂ} (hs : 0 < s.re) :
    archimedeanGKFactor s = Complex.betaIntegral ((1 : ℂ) / 2) (s / 2) := by
  have hs2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) hs2,
    archimedeanGKFactor_eq_pi_cpow_mul_Gamma_div, Complex.Gamma_one_half_eq,
    show (1 : ℂ) / 2 + s / 2 = (s + 1) / 2 by ring]

private lemma gammaR_two : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
  rw [Complex.Gammaℝ_def, show (2 : ℂ) / 2 = 1 by ring, show -(2 : ℂ) / 2 = -1 by ring,
    Complex.Gamma_one, mul_one, Complex.cpow_neg_one]

/-- Explicit value `archimedeanGKFactor 1 = π`. -/
@[simp]
theorem archimedeanGKFactor_one : archimedeanGKFactor 1 = Real.pi := by
  unfold archimedeanGKFactor
  rw [Complex.Gammaℝ_one, show (1 : ℂ) + 1 = 2 by ring, gammaR_two, div_inv_eq_mul, one_mul]

/-- Explicit value `archimedeanGKFactor 2 = 2`. -/
@[simp]
theorem archimedeanGKFactor_two : archimedeanGKFactor 2 = 2 := by
  unfold archimedeanGKFactor
  have h3 : Complex.Gammaℝ (2 + 1) = 1 / (2 * (Real.pi : ℂ)) := by
    rw [show (2 : ℂ) + 1 = 1 + 2 by ring, Complex.Gammaℝ_add_two one_ne_zero, Complex.Gammaℝ_one]
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [gammaR_two, h3]
  field_simp [hpi]

/-- Explicit value `archimedeanGKFactor 3 = π / 2`. -/
theorem archimedeanGKFactor_three : archimedeanGKFactor 3 = Real.pi / 2 := by
  unfold archimedeanGKFactor
  have h3 : Complex.Gammaℝ 3 = 1 / (2 * (Real.pi : ℂ)) := by
    rw [show (3 : ℂ) = 1 + 2 by ring, Complex.Gammaℝ_add_two one_ne_zero, Complex.Gammaℝ_one]
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h4 : Complex.Gammaℝ (3 + 1) = 1 / (Real.pi : ℂ) ^ 2 := by
    rw [show (3 : ℂ) + 1 = 2 + 2 by ring, Complex.Gammaℝ_add_two two_ne_zero, gammaR_two]
    field_simp [hpi]
  rw [h3, h4]
  field_simp [hpi]

private lemma norm_realSphericalBigCell (s : ℂ) (x : ℝ) :
    ‖realSphericalSection s (realLongWeylSL2 * realUnipotentSL2 x)‖ =
      (1 + x ^ 2) ^ (-(s.re + 1) / 2) := by
  rw [realSphericalSection_longWeyl_mul_unipotent]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 1 + x ^ 2)]
  congr 1
  simp [Complex.div_ofNat_re, neg_div, add_div]

private lemma continuous_realSphericalBigCell (s : ℂ) :
    Continuous fun x : ℝ ↦ realSphericalSection s (realLongWeylSL2 * realUnipotentSL2 x) := by
  simp_rw [realSphericalSection_longWeyl_mul_unipotent]
  exact Continuous.cpow (Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2)))
    continuous_const (fun _ ↦ Complex.ofReal_mem_slitPlane.mpr (by positivity))

/-- For `0 < s.re`, the big-cell spherical integrand on `SL(2, ℝ)` is Bochner integrable. -/
theorem integrable_realSphericalBigCell {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : ℝ ↦ realSphericalSection s (realLongWeylSL2 * realUnipotentSL2 x))
      MeasureTheory.volume := by
  rw [← integrable_norm_iff (continuous_realSphericalBigCell s).aestronglyMeasurable]
  simp_rw [norm_realSphericalBigCell]
  have hfin : (Module.finrank ℝ ℝ : ℝ) < s.re + 1 := by
    rw [Module.finrank_self]
    push_cast
    linarith
  convert integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := MeasureTheory.volume) hfin using 1
  ext x
  simp [Real.norm_eq_abs, sq_abs]

/-- Whenever `s.re ≤ 0`, the big-cell spherical integrand on `SL(2, ℝ)` is not integrable. -/
theorem not_integrable_realSphericalBigCell_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    ¬ Integrable (fun x : ℝ ↦ realSphericalSection s (realLongWeylSL2 * realUnipotentSL2 x))
      MeasureTheory.volume := by
  intro hint
  have hnorm : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(s.re + 1) / 2)) (Ioi 1) := by
    simpa only [norm_realSphericalBigCell] using hint.norm.integrableOn (s := Ioi 1)
  have hdom : IntegrableOn (fun x : ℝ ↦ (2 : ℝ)⁻¹ * x ^ (-1 : ℝ)) (Ioi 1) := by
    refine hnorm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := mem_Ioi.mp hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _))]
    have hle1 : (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 + x ^ 2) ^ (-(s.re + 1) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) (by linarith)
    have hsqrt : √(1 + x ^ 2) ≤ 2 * x := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hle2 : (2 : ℝ)⁻¹ * x ^ (-1 : ℝ) ≤ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg_one, ← mul_inv, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt
    exact hle2.trans hle1
  have hinv : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi 1) :=
    IntegrableOn.congr_fun (hdom.const_mul 2) (fun x _ ↦ by ring) measurableSet_Ioi
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1 : ℝ)) hinv

/-- Compiled boundary sharpness theorem: at `s = 0`, `(1 + x ^ 2) ^ (-1 / 2)` is not integrable. -/
theorem not_integrable_realSphericalBigCell_zero :
    ¬ Integrable (fun x : ℝ ↦ realSphericalSection 0 (realLongWeylSL2 * realUnipotentSL2 x))
      MeasureTheory.volume :=
  not_integrable_realSphericalBigCell_of_re_nonpos (by simp)

/-- Exact characterization of Bochner integrability of the `SL(2, ℝ)` spherical integrand. -/
theorem integrable_realSphericalBigCell_iff {s : ℂ} :
    Integrable (fun x : ℝ ↦ realSphericalSection s (realLongWeylSL2 * realUnipotentSL2 x))
      MeasureTheory.volume ↔ 0 < s.re := by
  refine ⟨fun hint ↦ ?_, integrable_realSphericalBigCell⟩
  by_contra hle
  push Not at hle
  exact not_integrable_realSphericalBigCell_of_re_nonpos hle hint

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℂ}
    (hint : Integrable f MeasureTheory.volume) (heven : ∀ x : ℝ, f (-x) = f x) :
    (∫ x : ℝ, f x) = 2 * ∫ x : ℝ in Ioi 0, f x := by
  have hsplit : (∫ x : ℝ, f x) = (∫ x in Iic 0, f x) + ∫ x in Ioi 0, f x := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn
  have hneg : (∫ x in Iic (0 : ℝ), f x) = ∫ x in Ioi (0 : ℝ), f x := by
    have h := integral_comp_neg_Iic (0 : ℝ) f
    simp only [neg_zero, heven] at h
    exact h
  rw [hsplit, hneg, two_mul]

private lemma image_sqrt_Ioi_zero : Real.sqrt '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext x
  exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ Real.sqrt_pos.mpr ht, fun hx ↦
    ⟨x ^ 2, mem_Ioi.mpr (pow_pos (mem_Ioi.mp hx) 2), Real.sqrt_sq (mem_Ioi.mp hx).le⟩⟩

private lemma injOn_sqrt_Ioi_zero : InjOn Real.sqrt (Ioi (0 : ℝ)) :=
  fun _ hu _ hv huv ↦ (Real.sqrt_inj (mem_Ioi.mp hu).le (mem_Ioi.mp hv).le).mp huv

private lemma chart_beta_integrand_eq (s : ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |((1 - u) ^ 2)⁻¹| •
      (((u / (1 - u) : ℝ) : ℂ) ^ ((1 : ℂ) / 2 - 1) *
        ((1 + u / (1 - u) : ℝ) : ℂ) ^ (-(s + 1) / 2)) =
      (u : ℂ) ^ ((1 : ℂ) / 2 - 1) * (1 - (u : ℂ)) ^ (s / 2 - 1) := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have h1u_ne : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu1.ne'
  rw [abs_of_pos (by positivity), Complex.real_smul]
  have h_one_add : 1 + u / (1 - u) = (1 - u)⁻¹ := by
    field_simp [hu1.ne']
    ring
  rw [h_one_add, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hu0.le (inv_nonneg.mpr hu1.le)]
  simp_rw [Complex.ofReal_inv]
  rw [Complex.inv_cpow_ofReal_nonneg hu1.le, ← Complex.cpow_neg]
  rw [Complex.inv_cpow_ofReal_nonneg hu1.le, ← Complex.cpow_neg, Complex.ofReal_pow]
  have hjac_c : (((1 - u : ℝ) : ℂ) ^ 2)⁻¹ = ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) := by
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  rw [hjac_c]
  have hRearr : ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) * ((u : ℂ) ^ ((1 : ℂ) / 2 - 1) *
      ((1 - u : ℝ) : ℂ) ^ (-((1 : ℂ) / 2 - 1)) * ((1 - u : ℝ) : ℂ) ^ (-(-(s + 1) / 2))) =
      (u : ℂ) ^ ((1 : ℂ) / 2 - 1) * (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) *
      ((1 - u : ℝ) : ℂ) ^ (-((1 : ℂ) / 2 - 1)) * ((1 - u : ℝ) : ℂ) ^ (-(-(s + 1) / 2))) := by ring
  rw [hRearr, ← Complex.cpow_add _ _ h1u_ne, ← Complex.cpow_add _ _ h1u_ne,
    Complex.ofReal_sub, Complex.ofReal_one]
  congr 2
  ring

/-- **Real Rank-One Gindikin–Karpelevich Formula**: for `0 < s.re`, the intertwining integral on
`SL(2, ℝ) / SO(2)` evaluates to `Complex.Gammaℝ s / Complex.Gammaℝ (s + 1)`. -/
theorem integral_realSphericalBigCell_eq_Gammaℝ_div {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ, realSphericalSection s (realLongWeylSL2 * realUnipotentSL2 x)) =
      Complex.Gammaℝ s / Complex.Gammaℝ (s + 1) := by
  have hint := integrable_realSphericalBigCell hs
  rw [integral_even_eq_two_mul_Ioi hint (fun x ↦ by simp [realSphericalSection])]
  simp_rw [realSphericalSection_longWeyl_mul_unipotent]
  rw [← image_sqrt_Ioi_zero]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht ↦ (Real.hasDerivAt_sqrt (mem_Ioi.mp ht).ne').hasDerivWithinAt) injOn_sqrt_Ioi_zero]
  have hsqrt_step :
      (2 : ℂ) * (∫ x in Ioi (0 : ℝ),
        |1 / (2 * √x)| • ((1 + (√x) ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2)) =
      ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ ((1 : ℂ) / 2 - 1) * ((1 + t : ℝ) : ℂ) ^ (-(s + 1) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [Real.sq_sqrt ht0.le, abs_of_pos (by positivity), Complex.real_smul]
    have h1 : (1 / (2 * √t) : ℝ) = 2⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
      ring
    rw [h1, Complex.ofReal_mul, Complex.ofReal_cpow ht0.le]
    push_cast
    rw [show (-(1 / 2) : ℂ) = (1 : ℂ) / 2 - 1 by ring]
    ring
  rw [hsqrt_step]
  have hchart : (fun u : ℝ ↦ u / (1 - u)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := (0 : ℝ)) zero_lt_one]
    norm_num
  rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu ↦ (TauCeti.hasDerivAt_div_one_sub hu.2.ne).hasDerivWithinAt)
    (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ chart_beta_integrand_eq s hu),
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (archimedeanGKFactor_eq_betaIntegral hs).symm

/-- Reformulation of `integral_realSphericalBigCell_eq_Gammaℝ_div` via `archimedeanGKFactor`. -/
theorem integral_realSphericalBigCell_eq_archimedeanGKFactor {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ, realSphericalSection s (realLongWeylSL2 * realUnipotentSL2 x)) =
      archimedeanGKFactor s :=
  integral_realSphericalBigCell_eq_Gammaℝ_div hs

/-- Classical Gamma-ratio form of the real Gindikin–Karpelevich integral on `SL(2, ℝ)`. -/
theorem integral_realSphericalBigCell_eq_Gamma {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ, realSphericalSection s (realLongWeylSL2 * realUnipotentSL2 x)) =
      (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * Complex.Gamma (s / 2) / Complex.Gamma ((s + 1) / 2) := by
  rw [integral_realSphericalBigCell_eq_archimedeanGKFactor hs]
  exact archimedeanGKFactor_eq_pi_cpow_mul_Gamma_div s

/-! ### 3. Complex `SL(2, ℂ) / SU(2)` Geometry and 2D Gindikin–Karpelevich Evaluation -/

/-- Upper triangular unipotent element `[[1, z], [0, 1]]` in `SL(2, ℂ)`. -/
noncomputable def complexUnipotentSL2 (z : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, z], ![0, 1]], by simp [Matrix.det_fin_two_of]⟩

/-- Diagonal torus element `[[t, 0], [0, t⁻¹]]` in `SL(2, ℂ)`. -/
noncomputable def complexTorusSL2 (t : ℂˣ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(t : ℂ), 0], ![0, ((t⁻¹ : ℂˣ) : ℂ)]], by simp [Matrix.det_fin_two_of]⟩

/-- Standard long Weyl representative `[[0, -1], [1, 0]]` in `SL(2, ℂ)`. -/
noncomputable def complexLongWeylSL2 : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by norm_num [Matrix.det_fin_two_of]⟩

/-- Explicit `SU(2)` matrix `[[α, -conj β], [β, conj α]]` in `SL(2, ℂ)` for `|α|^2 + |β|^2 = 1`. -/
noncomputable def complexSU2SL2 (α β : ℂ) (h : Complex.normSq α + Complex.normSq β = 1) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![α, -conj β], ![β, conj α]], by
    rw [Matrix.det_fin_two_of, show α * conj α - (-conj β) * β = α * conj α + β * conj β by ring]
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, h, Complex.ofReal_one]⟩

/-- Bottom-row Hermitian norm-square `|g 1 0|^2 + |g 1 1|^2` of `g ∈ SL(2, ℂ)`. -/
noncomputable def complexBottomRowNormSq (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℝ :=
  Complex.normSq (g.1 1 0) + Complex.normSq (g.1 1 1)

/-- Normalized `SU(2)`-spherical principal-series section on `SL(2, ℂ)`. -/
noncomputable def complexSphericalSection (s : ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℂ :=
  ((complexBottomRowNormSq g : ℝ) : ℂ) ^ (-(s + 1))

/-- Complex archimedean rank-one Gindikin–Karpelevich factor `Γ_ℂ(s) / Γ_ℂ(s + 1)`. -/
noncomputable def complexArchimedeanGKFactor (s : ℂ) : ℂ :=
  Complex.Gammaℂ s / Complex.Gammaℂ (s + 1)

@[simp] private lemma coe_complexUnipotentSL2 (z : ℂ) :
    (complexUnipotentSL2 z : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![1, z], ![0, 1]] := rfl

@[simp] private lemma coe_complexTorusSL2 (t : ℂˣ) :
    (complexTorusSL2 t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(t : ℂ), 0], ![0, (t : ℂ)⁻¹]] := by simp [complexTorusSL2]

@[simp] private lemma coe_complexLongWeylSL2 :
    (complexLongWeylSL2 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![0, -1], ![1, 0]] := rfl

@[simp] private lemma coe_complexSU2SL2 (α β : ℂ) (h : Complex.normSq α + Complex.normSq β = 1) :
    (complexSU2SL2 α β h : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![α, -conj β], ![β, conj α]] := rfl

private lemma complexBottomRowNormSq_eq (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    complexBottomRowNormSq g =
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
        Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := rfl

/-- Evaluating `complexUnipotentSL2` at `0` gives `1`. -/
@[simp]
theorem complexUnipotentSL2_zero : complexUnipotentSL2 0 = 1 :=
  Subtype.ext (mat_fin_two_ext rfl rfl rfl rfl)

/-- Additivity of `complexUnipotentSL2`. -/
theorem complexUnipotentSL2_add (z₁ z₂ : ℂ) :
    complexUnipotentSL2 (z₁ + z₂) = complexUnipotentSL2 z₁ * complexUnipotentSL2 z₂ :=
  Subtype.ext (by simp [add_comm])

/-- Inversion of `complexUnipotentSL2`. -/
theorem complexUnipotentSL2_neg (z : ℂ) :
    (complexUnipotentSL2 z)⁻¹ = complexUnipotentSL2 (-z) := by
  rw [inv_eq_iff_mul_eq_one, ← complexUnipotentSL2_add]
  simp

/-- Evaluating `complexTorusSL2` at `1` gives `1`. -/
@[simp]
theorem complexTorusSL2_one : complexTorusSL2 1 = 1 :=
  Subtype.ext (mat_fin_two_ext rfl rfl rfl (by simp))

/-- Multiplicativity of `complexTorusSL2`. -/
theorem complexTorusSL2_mul (t₁ t₂ : ℂˣ) :
    complexTorusSL2 (t₁ * t₂) = complexTorusSL2 t₁ * complexTorusSL2 t₂ :=
  Subtype.ext (by simp [mul_comm])

/-- Inversion of `complexTorusSL2`. -/
theorem complexTorusSL2_inv (t : ℂˣ) : (complexTorusSL2 t)⁻¹ = complexTorusSL2 t⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← complexTorusSL2_mul]
  simp

/-- Every `complexSU2SL2 α β h` belongs to `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem complexSU2SL2_mem_specialUnitaryGroup (α β : ℂ)
    (h : Complex.normSq α + Complex.normSq β = 1) :
    (complexSU2SL2 α β h).1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, (complexSU2SL2 α β h).2⟩
  have hmul : α * conj α + conj β * β = 1 := by
    rw [Complex.mul_conj, mul_comm (conj β) β, Complex.mul_conj, ← Complex.ofReal_add, h,
      Complex.ofReal_one]
  have hstar :
      star (complexSU2SL2 α β h : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![conj α, conj β], ![-β, α]] :=
    mat_fin_two_ext (by simp [Matrix.star_apply]) (by simp [Matrix.star_apply])
      (by simp [Matrix.star_apply]) (by simp [Matrix.star_apply])
  change (complexSU2SL2 α β h : Matrix (Fin 2) (Fin 2) ℂ) *
    star (complexSU2SL2 α β h : Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [hstar, coe_complexSU2SL2, Matrix.mul_fin_two]
  refine mat_fin_two_ext (by simp [hmul]) ?_ ?_ ?_
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    linear_combination hmul

/-- The complex long Weyl element `complexLongWeylSL2` belongs to `SU(2)`. -/
theorem complexLongWeylSL2_mem_specialUnitaryGroup :
    complexLongWeylSL2.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h01 : Complex.normSq (0 : ℂ) + Complex.normSq (1 : ℂ) = 1 := by simp
  have heq : complexLongWeylSL2 = complexSU2SL2 0 1 h01 := Subtype.ext (by simp)
  rw [heq]
  exact complexSU2SL2_mem_specialUnitaryGroup 0 1 h01

/-- At the identity of `SL(2, ℂ)`, `complexBottomRowNormSq` evaluates to `1`. -/
@[simp]
theorem complexBottomRowNormSq_one : complexBottomRowNormSq 1 = 1 := by
  simp [complexBottomRowNormSq]

/-- Strict positivity `0 < complexBottomRowNormSq g` for every `g ∈ SL(2, ℂ)`. -/
theorem complexBottomRowNormSq_pos (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    0 < complexBottomRowNormSq g := by
  unfold complexBottomRowNormSq
  by_contra hle
  push Not at hle
  have h10 : g.1 1 0 = 0 := Complex.normSq_eq_zero.mp
    (by linarith [Complex.normSq_nonneg (g.1 1 0), Complex.normSq_nonneg (g.1 1 1)])
  have h11 : g.1 1 1 = 0 := Complex.normSq_eq_zero.mp
    (by linarith [Complex.normSq_nonneg (g.1 1 0), Complex.normSq_nonneg (g.1 1 1)])
  have hdet := g.2
  rw [Matrix.det_fin_two, h10, h11] at hdet
  norm_num at hdet

/-- Right-invariance of `complexBottomRowNormSq` under `SL(2, ℂ) ∩ U(2)`. -/
theorem complexBottomRowNormSq_mul_unitary (g k : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hk : k.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    complexBottomRowNormSq (g * k) = complexBottomRowNormSq g := by
  rw [Matrix.mem_unitaryGroup_iff] at hk
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hk
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hk
  have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hk
  have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hk
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, RCLike.star_def,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
  rw [← Complex.ofReal_inj, complexBottomRowNormSq_eq, complexBottomRowNormSq_eq]
  push_cast
  simp only [← Complex.mul_conj, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, map_add, map_mul]
  change (g.1 1 0 * k.1 0 0 + g.1 1 1 * k.1 1 0) *
      (conj (g.1 1 0) * conj (k.1 0 0) + conj (g.1 1 1) * conj (k.1 1 0)) +
    (g.1 1 0 * k.1 0 1 + g.1 1 1 * k.1 1 1) *
      (conj (g.1 1 0) * conj (k.1 0 1) + conj (g.1 1 1) * conj (k.1 1 1)) =
    g.1 1 0 * conj (g.1 1 0) + g.1 1 1 * conj (g.1 1 1)
  linear_combination
    g.1 1 0 * conj (g.1 1 0) * h00 + g.1 1 0 * conj (g.1 1 1) * h01 +
      g.1 1 1 * conj (g.1 1 0) * h10 + g.1 1 1 * conj (g.1 1 1) * h11

/-- Right-invariance of `complexBottomRowNormSq` under `SU(2)`. -/
theorem complexBottomRowNormSq_mul_specialUnitary (g k : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hk : k.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    complexBottomRowNormSq (g * k) = complexBottomRowNormSq g :=
  complexBottomRowNormSq_mul_unitary g k (Matrix.specialUnitaryGroup_le_unitaryGroup hk)

/-- Left-invariance of `complexBottomRowNormSq` under `complexUnipotentSL2 z`. -/
@[simp]
theorem complexBottomRowNormSq_unipotent_mul (z : ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    complexBottomRowNormSq (complexUnipotentSL2 z * g) = complexBottomRowNormSq g := by
  rw [complexBottomRowNormSq_eq, complexBottomRowNormSq_eq]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Left-scaling of `complexBottomRowNormSq` under `complexTorusSL2 t`. -/
@[simp]
theorem complexBottomRowNormSq_torus_mul (t : ℂˣ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    complexBottomRowNormSq (complexTorusSL2 t * g) =
      (Complex.normSq (t : ℂ))⁻¹ * complexBottomRowNormSq g := by
  rw [complexBottomRowNormSq_eq, complexBottomRowNormSq_eq]
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_complexTorusSL2, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, zero_add, map_mul, map_inv₀]
  ring

/-- On `complexLongWeylSL2 * complexUnipotentSL2 z`, `complexBottomRowNormSq` is `1 + normSq z`. -/
@[simp]
theorem complexBottomRowNormSq_longWeyl_mul_unipotent (z : ℂ) :
    complexBottomRowNormSq (complexLongWeylSL2 * complexUnipotentSL2 z) =
      1 + Complex.normSq z := by
  rw [complexBottomRowNormSq_eq]
  simp

/-- Explicit complex Iwasawa decomposition `SL(2, ℂ) = N(ℂ) A⁺ SU(2)`. -/
theorem exists_complex_iwasawa_sl2 (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ (z : ℂ) (r : ℝˣ) (k : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      0 < (r : ℝ) ∧ k.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        g = complexUnipotentSL2 z *
          complexTorusSL2 (Units.map Complex.ofRealHom.toMonoidHom r) * k := by
  let q := complexBottomRowNormSq g
  have hq : 0 < q := complexBottomRowNormSq_pos g
  let ρ := √q
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hq
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hρ_c_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_ne
  have hρ_sq : ρ ^ 2 = q := Real.sq_sqrt hq.le
  let α : ℂ := conj (g.1 1 1) / ρ
  let β : ℂ := g.1 1 0 / ρ
  have hαβ : Complex.normSq α + Complex.normSq β = 1 := by
    simp only [α, β, map_div₀, Complex.normSq_conj, Complex.normSq_ofReal]
    rw [← add_div, div_eq_one_iff_eq (mul_ne_zero hρ_ne hρ_ne), add_comm, ← sq, hρ_sq]
    rfl
  let k := complexSU2SL2 α β hαβ
  let r : ℝˣ := Units.mk0 ρ⁻¹ (inv_ne_zero hρ_ne)
  let z : ℂ := (g.1 0 0 * conj (g.1 1 0) + g.1 0 1 * conj (g.1 1 1)) / (q : ℂ)
  refine ⟨z, r, k, inv_pos.mpr hρ, complexSU2SL2_mem_specialUnitaryGroup α β hαβ, Subtype.ext ?_⟩
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 :=
    (Matrix.det_fin_two g.1).symm.trans g.2
  have hq_c : (q : ℂ) = g.1 1 0 * conj (g.1 1 0) + g.1 1 1 * conj (g.1 1 1) := by
    unfold q complexBottomRowNormSq
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]
  have hq_ρ : (q : ℂ) = (ρ : ℂ) ^ 2 := by exact_mod_cast hρ_sq.symm
  have htor : ((Units.map Complex.ofRealHom.toMonoidHom r : ℂˣ) : ℂ) = (ρ : ℂ)⁻¹ := by simp [r]
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_complexUnipotentSL2, coe_complexTorusSL2,
    k, coe_complexSU2SL2, Matrix.mul_fin_two, htor, inv_inv, α, β, z, map_div₀,
    Complex.conj_ofReal, Complex.conj_conj, hq_ρ, zero_mul, mul_zero, one_mul, add_zero, zero_add]
  have hq_ρ' : (ρ : ℂ) ^ 2 = g.1 1 0 * conj (g.1 1 0) + g.1 1 1 * conj (g.1 1 1) :=
    hq_ρ.symm.trans hq_c
  refine mat_fin_two_ext ?_ ?_ ?_ ?_
  · simp only [Matrix.of_apply, Matrix.cons_val_zero]
    change g.1 0 0 = _
    field_simp [hρ_c_ne]
    linear_combination conj (g.1 1 1) * hdet + g.1 0 0 * hq_ρ'
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change g.1 0 1 = _
    field_simp [hρ_c_ne]
    linear_combination -conj (g.1 1 0) * hdet + g.1 0 1 * hq_ρ'
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    change g.1 1 0 = _
    field_simp [hρ_c_ne]
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change g.1 1 1 = _
    field_simp [hρ_c_ne]

/-- Evaluating `complexSphericalSection s` at `1` gives `1`. -/
@[simp]
theorem complexSphericalSection_one (s : ℂ) : complexSphericalSection s 1 = 1 := by
  simp [complexSphericalSection]

/-- Left `N(ℂ)`-invariance of `complexSphericalSection`. -/
@[simp]
theorem complexSphericalSection_unipotent_mul
    (s : ℂ) (z : ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    complexSphericalSection s (complexUnipotentSL2 z * g) = complexSphericalSection s g := by
  simp [complexSphericalSection]

/-- Right `SU(2)`-invariance of `complexSphericalSection`. -/
theorem complexSphericalSection_mul_specialUnitary
    (s : ℂ) (g k : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hk : k.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    complexSphericalSection s (g * k) = complexSphericalSection s g := by
  simp [complexSphericalSection, complexBottomRowNormSq_mul_specialUnitary g k hk]

/-- Left torus scaling of `complexSphericalSection` by `(Complex.normSq t) ^ (s + 1)`. -/
theorem complexSphericalSection_torus_mul
    (s : ℂ) (t : ℂˣ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    complexSphericalSection s (complexTorusSL2 t * g) =
      ((Complex.normSq (t : ℂ) : ℝ) : ℂ) ^ (s + 1) * complexSphericalSection s g := by
  unfold complexSphericalSection
  rw [complexBottomRowNormSq_torus_mul, Complex.ofReal_mul]
  have ht_pos : 0 < Complex.normSq (t : ℂ) := Complex.normSq_pos.mpr t.ne_zero
  rw [Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr ht_pos.le) (complexBottomRowNormSq_pos g).le]
  rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ht_pos.le, Complex.cpow_neg, inv_inv]

/-- Big-cell evaluation of `complexSphericalSection` in real coordinates `x + y * I`. -/
@[simp]
theorem complexSphericalSection_longWeyl_mul_unipotent (s : ℂ) (x y : ℝ) :
    complexSphericalSection s (complexLongWeylSL2 * complexUnipotentSL2 (x + y * Complex.I)) =
      ((1 + x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1)) := by
  unfold complexSphericalSection
  rw [complexBottomRowNormSq_longWeyl_mul_unipotent, Complex.normSq_add_mul_I, ← add_assoc]

/-- Closed-form evaluation `complexArchimedeanGKFactor s = 2 * π / s` away from nonpositive
integers. -/
theorem complexArchimedeanGKFactor_eq_two_pi_div {s : ℂ}
    (hs0 : s ≠ 0) (hsn : ∀ m : ℕ, s ≠ -m) :
    complexArchimedeanGKFactor s = 2 * Real.pi / s := by
  unfold complexArchimedeanGKFactor
  rw [Complex.Gammaℂ_add_one hs0]
  have hG : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero hsn)
    simp [Real.pi_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hG, hs0, hpi]

private lemma ne_neg_natCast_of_re_pos {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -m := fun hm ↦ by
  have hre := congr_arg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Explicit value `complexArchimedeanGKFactor 1 = 2 * π`. -/
@[simp]
theorem complexArchimedeanGKFactor_one : complexArchimedeanGKFactor 1 = 2 * Real.pi := by
  rw [complexArchimedeanGKFactor_eq_two_pi_div one_ne_zero (ne_neg_natCast_of_re_pos (by simp))]
  simp

/-- Explicit value `complexArchimedeanGKFactor 2 = π`. -/
@[simp]
theorem complexArchimedeanGKFactor_two : complexArchimedeanGKFactor 2 = Real.pi := by
  rw [complexArchimedeanGKFactor_eq_two_pi_div two_ne_zero (ne_neg_natCast_of_re_pos (by norm_num))]
  exact mul_div_cancel_left₀ (Real.pi : ℂ) two_ne_zero

private lemma norm_complexSphericalBigCell (s : ℂ) (p : ℝ × ℝ) :
    ‖((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-(s + 1))‖ =
      (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-(s.re + 1)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 1 + p.1 ^ 2 + p.2 ^ 2)]
  simp

private lemma continuous_complexSphericalBigCell (s : ℂ) :
    Continuous fun p : ℝ × ℝ ↦ ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-(s + 1)) :=
  Continuous.cpow
    (Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)))
    continuous_const (fun _ ↦ Complex.ofReal_mem_slitPlane.mpr (by positivity))

private lemma polarCoord_symm_sq (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  simp only [polarCoord_symm_apply]
  linear_combination (p.1 ^ 2) * Real.cos_sq_add_sin_sq p.2

/-- For `0 < s.re`, the 2D big-cell spherical integrand on `SL(2, ℂ) / SU(2)` is integrable. -/
theorem integrable_complexSphericalBigCell {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun p : ℝ × ℝ ↦ ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-(s + 1)))
      MeasureTheory.volume := by
  rw [← integrable_norm_iff (continuous_complexSphericalBigCell s).aestronglyMeasurable]
  simp_rw [norm_complexSphericalBigCell]
  have hfin : (Module.finrank ℝ (ℝ × ℝ) : ℝ) < 2 * (s.re + 1) := by
    rw [Module.finrank_prod, Module.finrank_self]
    push_cast
    linarith
  have hdom := (integrable_one_add_norm (E := ℝ × ℝ) (μ := MeasureTheory.volume) hfin).const_mul
    ((2 : ℝ) ^ (s.re + 1))
  have hmeas : Continuous fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-(s.re + 1)) :=
    Continuous.rpow ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
      continuous_const (fun _ ↦ Or.inl (by positivity))
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hnorm_sq : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |p.1| |p.2| with hle | hle
    · rw [max_eq_right hle, sq_abs]
      linarith [sq_nonneg p.1]
    · rw [max_eq_left hle, sq_abs]
      linarith [sq_nonneg p.2]
  have hbase' : (2 : ℝ)⁻¹ * (1 + ‖p‖) ^ (2 : ℝ) ≤ 1 + p.1 ^ 2 + p.2 ^ 2 := by
    rw [Real.rpow_two]
    nlinarith [sq_nonneg (‖p‖ - 1)]
  have hpos_lhs : 0 < (2 : ℝ)⁻¹ * (1 + ‖p‖) ^ (2 : ℝ) := by positivity
  calc
    (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-(s.re + 1)) ≤
        ((2 : ℝ)⁻¹ * (1 + ‖p‖) ^ (2 : ℝ)) ^ (-(s.re + 1)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos_lhs.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos_lhs _)
        (Real.rpow_le_rpow hpos_lhs.le hbase' (by linarith))
    _ = (2 : ℝ) ^ (s.re + 1) * (1 + ‖p‖) ^ (-(2 * (s.re + 1))) := by
      rw [Real.mul_rpow (by positivity) (by positivity), inv_eq_one_div,
        Real.div_rpow zero_le_one zero_le_two, Real.one_rpow, one_div,
        ← Real.rpow_neg zero_le_two, neg_neg, ← Real.rpow_mul (by positivity)]
      ring_nf

/-- Whenever `s.re ≤ 0`, the 2D complex big-cell integrand is not integrable on `ℝ × ℝ`. -/
theorem not_integrable_complexSphericalBigCell_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    ¬ Integrable (fun p : ℝ × ℝ ↦ ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-(s + 1)))
      MeasureTheory.volume := by
  intro hint
  have hlt :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 + p.1 ^ 2 + p.2 ^ 2) ^ (-(s.re + 1)))) < ⊤ := by
    have h1 := hint.norm.2
    rw [hasFiniteIntegral_iff_eNorm] at h1
    refine lt_of_eq_of_lt (lintegral_congr fun p ↦ ?_) h1
    rw [norm_complexSphericalBigCell, Real.eNorm_eq_ofReal (by positivity)]
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target] at hlt
  have hcongr :
      (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 •
          ENNReal.ofReal
            ((1 + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ (-(s.re + 1)))) =
      ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (fun r : ℝ ↦ ENNReal.ofReal (r * (1 + r ^ 2) ^ (-(s.re + 1)))) p.1 *
          (fun _ : ℝ ↦ (1 : ℝ≥0∞)) p.2 := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    rw [add_assoc, polarCoord_symm_sq, smul_eq_mul, mul_one, ← ENNReal.ofReal_mul hp.1.le]
  have hmeas_r : Measurable fun r : ℝ ↦ ENNReal.ofReal (r * (1 + r ^ 2) ^ (-(s.re + 1))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_id.mul ((measurable_const.add (measurable_id.pow_const 2)).pow_const _))
  rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hmeas_r.aemeasurable aemeasurable_const] at hlt
  have h2pi_ne : (∫⁻ _ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) ≠ 0 := by
    simp [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Real.pi_pos]
  have hrad_lt :
      (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r * (1 + r ^ 2) ^ (-(s.re + 1)))) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul h2pi_ne] at hlt
    exact lt_irrefl _ hlt
  have hIoi1 : IntegrableOn (fun r : ℝ ↦ (2 : ℝ)⁻¹ * r ^ (-1 : ℝ)) (Ioi 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt
      (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)) hrad_lt)
    refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
    have hr1 : 1 < r := mem_Ioi.mp hr
    have hr0 : 0 < r := zero_lt_one.trans hr1
    rw [Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 + r ^ 2) ^ (-1 : ℝ) ≤ (1 + r ^ 2) ^ (-(s.re + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg r]) (by linarith)
    have h2 : (2 : ℝ)⁻¹ * r ^ (-1 : ℝ) ≤ r * (1 + r ^ 2) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one, show (2 : ℝ)⁻¹ * r⁻¹ = 1 / (2 * r) by ring,
        show r * (1 + r ^ 2)⁻¹ = r / (1 + r ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 hr0.le)
  have hinv : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioi 1) :=
    IntegrableOn.congr_fun (hIoi1.const_mul 2) (fun r _ ↦ by ring) measurableSet_Ioi
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1 : ℝ)) hinv

/-- Compiled boundary sharpness theorem on `SL(2, ℂ)` at `s = 0`. -/
theorem not_integrable_complexSphericalBigCell_zero :
    ¬ Integrable (fun p : ℝ × ℝ ↦ ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-((0 : ℂ) + 1)))
      MeasureTheory.volume :=
  not_integrable_complexSphericalBigCell_of_re_nonpos (by simp)

/-- Exact characterization of Bochner integrability of the 2D `SL(2, ℂ)` spherical integrand. -/
theorem integrable_complexSphericalBigCell_iff {s : ℂ} :
    Integrable (fun p : ℝ × ℝ ↦ ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-(s + 1)))
      MeasureTheory.volume ↔ 0 < s.re := by
  refine ⟨fun hint ↦ ?_, integrable_complexSphericalBigCell⟩
  by_contra hle
  push Not at hle
  exact not_integrable_complexSphericalBigCell_of_re_nonpos hle hint

private lemma radial_complex_integral_eq {s : ℂ} (hs : 0 < s.re) :
    (∫ r : ℝ in Ioi 0, (r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-(s + 1))) = 1 / (2 * s) := by
  have hs_ne : s ≠ 0 := fun h0 ↦ lt_irrefl 0 (h0 ▸ Complex.zero_re ▸ hs)
  let F : ℝ → ℂ := fun r ↦ -(((1 + r ^ 2 : ℝ) : ℂ) ^ (-s)) / (2 * s)
  have hcont_1r : Continuous fun r : ℝ ↦ ((1 + r ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2))
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    ((ContinuousAt.cpow hcont_1r.continuousAt continuousAt_const
      (Complex.ofReal_mem_slitPlane.mpr (by positivity))).neg.div_const (2 * s)).continuousWithinAt
  have hderiv :
      ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F ((r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-(s + 1))) r := by
    intro r _
    have houter : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s))
        (-s * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-s - 1)) (1 + r ^ 2) :=
      hasDerivAt_ofReal_cpow_const (by positivity) (neg_ne_zero.mpr hs_ne)
    have hinner : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
    refine ((HasDerivAt.scomp r houter hinner).neg.div_const (2 * s)).congr_deriv ?_
    rw [Complex.real_smul, show -s - 1 = -(s + 1) by ring]
    push_cast
    field_simp [hs_ne]
  have hcont_int : Continuous fun r : ℝ ↦ (r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-(s + 1)) :=
    Complex.continuous_ofReal.mul
      (Continuous.cpow hcont_1r continuous_const
        (fun _ ↦ Complex.ofReal_mem_slitPlane.mpr (by positivity)))
  have hint_rad :
      IntegrableOn (fun r : ℝ ↦ (r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-(s + 1))) (Ioi 0) := by
    rw [IntegrableOn, ← integrable_norm_iff hcont_int.aestronglyMeasurable.restrict]
    have hfin : (Module.finrank ℝ ℝ : ℝ) < 2 * s.re + 1 := by
      rw [Module.finrank_self]
      push_cast
      linarith
    have hdom : IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-s.re - 1 / 2)) (Ioi 0) := by
      refine ((integrable_rpow_neg_one_add_norm_sq (E := ℝ)
        (μ := MeasureTheory.volume) hfin).integrableOn (s := Ioi 0)).congr_fun
        (fun r _ ↦ ?_) measurableSet_Ioi
      simp only [Real.norm_eq_abs, sq_abs]
      congr 1
      ring
    refine hdom.mono' hcont_int.norm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hle_r : r ≤ (1 + r ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    calc
      r * (1 + r ^ 2) ^ (-(s + 1)).re ≤
          (1 + r ^ 2) ^ ((1 : ℝ) / 2) * (1 + r ^ 2) ^ (-(s.re + 1)) := by
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        exact mul_le_mul_of_nonneg_right hle_r (by positivity)
      _ = (1 + r ^ 2) ^ (-s.re - 1 / 2) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun r : ℝ ↦ (r ^ 2) ^ (-s.re) / ‖2 * s‖) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hs).comp (tendsto_pow_atTop (by norm_num))).div_const
        ‖2 * s‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [F]
    rw [norm_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hr 2) _)
      (Real.rpow_le_rpow (by positivity) (by linarith) hs.le)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_rad hlim]
  dsimp only [F]
  simp only [sq, mul_zero, add_zero, Complex.ofReal_one, Complex.one_cpow, zero_sub]
  ring

/-- **Complex Rank-One Gindikin–Karpelevich Formula (rational form)**: for `0 < s.re`,
`2 * ∫ p : ℝ × ℝ, (1 + p.1^2 + p.2^2)^(-(s + 1)) = 2 * π / s`. -/
theorem integral_complexSphericalBigCell_eq_two_pi_div {s : ℂ} (hs : 0 < s.re) :
    2 * (∫ p : ℝ × ℝ, ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-(s + 1))) =
      2 * Real.pi / s := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have hprod :
      (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • ((1 + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 : ℝ) : ℂ) ^
          (-(s + 1))) =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (fun r : ℝ ↦ (r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-(s + 1))) p.1 *
          (fun _ : ℝ ↦ (1 : ℂ)) p.2 := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
    rw [add_assoc, polarCoord_symm_sq, Complex.real_smul, mul_one]
  rw [hprod, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ ↦ (r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-(s + 1)))
      (fun _ : ℝ ↦ (1 : ℂ)),
    radial_complex_integral_eq hs]
  have hang : (∫ _ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℂ)) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_one]
    push_cast
    rfl
  rw [hang]
  have hs_ne : s ≠ 0 := fun h0 ↦ lt_irrefl 0 (h0 ▸ Complex.zero_re ▸ hs)
  field_simp [hs_ne]

/-- **Complex Rank-One Gindikin–Karpelevich Formula (Deligne `Gammaℂ` form)**. -/
theorem integral_complexSphericalBigCell_eq_Gammaℂ_div {s : ℂ} (hs : 0 < s.re) :
    2 * (∫ p : ℝ × ℝ, complexSphericalSection s
        (complexLongWeylSL2 * complexUnipotentSL2 (p.1 + p.2 * Complex.I))) =
      Complex.Gammaℂ s / Complex.Gammaℂ (s + 1) := by
  simp_rw [complexSphericalSection_longWeyl_mul_unipotent]
  rw [integral_complexSphericalBigCell_eq_two_pi_div hs]
  have hs0 : s ≠ 0 := fun h0 ↦ lt_irrefl 0 (h0 ▸ Complex.zero_re ▸ hs)
  exact (complexArchimedeanGKFactor_eq_two_pi_div hs0 (ne_neg_natCast_of_re_pos hs)).symm

/-! ### 4. Plancherel Densities on `Re(s) = 0`, Scattering Unitarity, and Edge Residues -/

/-- Schwarz reflection for `archimedeanGKFactor`: `conj (c_ℝ(s)) = c_ℝ(conj s)`. -/
theorem archimedeanGKFactor_conj (s : ℂ) :
    conj (archimedeanGKFactor s) = archimedeanGKFactor (conj s) := by
  unfold archimedeanGKFactor
  rw [map_div₀, ← Complex.Gammaℝ_conj, ← Complex.Gammaℝ_conj, map_add, map_one]

/-- Schwarz reflection for `complexArchimedeanGKFactor`: `conj (c_ℂ(s)) = c_ℂ(conj s)`. -/
theorem complexArchimedeanGKFactor_conj (s : ℂ) :
    conj (complexArchimedeanGKFactor s) = complexArchimedeanGKFactor (conj s) := by
  unfold complexArchimedeanGKFactor
  rw [map_div₀, ← Complex.Gammaℂ_conj, ← Complex.Gammaℂ_conj, map_add, map_one]

/-- Meromorphic product identity `c_ℝ(s) * c_ℝ(-s) = -2 * π * cos(π s / 2) / (s * sin(π s / 2))`. -/
theorem archimedeanGKFactor_mul_neg {s : ℂ} (hs0 : s ≠ 0)
    (hsin : Complex.sin (Real.pi * s / 2) ≠ 0) (hcos : Complex.cos (Real.pi * s / 2) ≠ 0) :
    archimedeanGKFactor s * archimedeanGKFactor (-s) =
      -2 * Real.pi * Complex.cos (Real.pi * s / 2) / (s * Complex.sin (Real.pi * s / 2)) := by
  unfold archimedeanGKFactor
  rw [div_mul_div_comm]
  have hden : Complex.Gammaℝ (s + 1) * Complex.Gammaℝ (-s + 1) =
      (Complex.cos (Real.pi * s / 2))⁻¹ := by
    rw [show s + 1 = 1 + s by ring, show -s + 1 = 1 - s by ring, mul_comm]
    exact Complex.Gammaℝ_one_sub_mul_Gammaℝ_one_add s
  have hnum : Complex.Gammaℝ s * Complex.Gammaℝ (-s) =
      -2 * Real.pi / (s * Complex.sin (Real.pi * s / 2)) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpow : (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(-s) / 2) = 1 := by
      rw [← Complex.cpow_add _ _ hpi, show -s / 2 + -(-s) / 2 = 0 by ring, Complex.cpow_zero]
    have hns2 : -s / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs0) two_ne_zero
    have hrec := Complex.Gamma_add_one (-s / 2) hns2
    rw [show -s / 2 + 1 = 1 - s / 2 by ring] at hrec
    have href := Complex.Gamma_mul_Gamma_one_sub (s / 2)
    rw [show (Real.pi : ℂ) * (s / 2) = Real.pi * s / 2 by ring] at href
    have hGprod : Complex.Gamma (s / 2) * Complex.Gamma (-s / 2) =
        -2 * Real.pi / (s * Complex.sin (Real.pi * s / 2)) := by
      have h1 : (-s / 2) * (Complex.Gamma (s / 2) * Complex.Gamma (-s / 2)) =
          Real.pi / Complex.sin (Real.pi * s / 2) := by
        rw [← mul_left_comm, ← hrec, href]
      rw [← inv_mul_cancel_left₀ hns2 (Complex.Gamma (s / 2) * Complex.Gamma (-s / 2)), h1]
      field_simp [hs0]
    calc
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
          ((Real.pi : ℂ) ^ (-(-s) / 2) * Complex.Gamma (-s / 2)) =
          ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(-s) / 2)) *
            (Complex.Gamma (s / 2) * Complex.Gamma (-s / 2)) := by ring
      _ = -2 * Real.pi / (s * Complex.sin (Real.pi * s / 2)) := by rw [hpow, one_mul, hGprod]
  rw [hnum, hden, div_eq_iff (inv_ne_zero hcos), div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hs0 hsin)]
  field_simp [hs0, hsin, hcos]

/-- **Harish-Chandra `c`-function identity on `Re(s) = 0`**: for `t ≠ 0`,
`‖archimedeanGKFactor (I * t)‖ ^ 2 = 2 * π * cosh(π t / 2) / (t * sinh(π t / 2))`. -/
theorem norm_sq_archimedeanGKFactor_imag {t : ℝ} (ht : t ≠ 0) :
    ‖archimedeanGKFactor (Complex.I * t)‖ ^ 2 =
      2 * Real.pi * Real.cosh (Real.pi * t / 2) / (t * Real.sinh (Real.pi * t / 2)) := by
  rw [← Complex.ofReal_inj]
  have hnorm : ((‖archimedeanGKFactor (Complex.I * t)‖ ^ 2 : ℝ) : ℂ) =
      archimedeanGKFactor (Complex.I * t) * archimedeanGKFactor (-(Complex.I * t)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, archimedeanGKFactor_conj]
    simp
  rw [hnorm]
  have hs0 : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have harg : (Real.pi : ℂ) * (Complex.I * (t : ℂ)) / 2 =
      ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hcos_eq : Complex.cos ((Real.pi : ℂ) * (Complex.I * t) / 2) =
      (Real.cosh (Real.pi * t / 2) : ℂ) := by
    rw [harg, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * (Complex.I * t) / 2) =
      (Real.sinh (Real.pi * t / 2) : ℂ) * Complex.I := by
    rw [harg, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * (Complex.I * t) / 2) ≠ 0 := by
    rw [hcos_eq]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hsinh_ne : (Real.sinh (Real.pi * t / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr fun h0 ↦
      div_ne_zero (mul_ne_zero Real.pi_ne_zero ht) two_ne_zero (Real.sinh_eq_zero.mp h0)
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * (Complex.I * t) / 2) ≠ 0 := by
    rw [hsin_eq]
    exact mul_ne_zero hsinh_ne Complex.I_ne_zero
  rw [archimedeanGKFactor_mul_neg hs0 hsin_ne hcos_ne, hcos_eq, hsin_eq]
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hI : Complex.I * (t : ℂ) * ((Real.sinh (Real.pi * t / 2) : ℂ) * Complex.I) =
      -(t : ℂ) * (Real.sinh (Real.pi * t / 2) : ℂ) := by
    rw [show Complex.I * (t : ℂ) * ((Real.sinh (Real.pi * t / 2) : ℂ) * Complex.I) =
      (Complex.I * Complex.I) * (t : ℂ) * (Real.sinh (Real.pi * t / 2) : ℂ) by ring,
      Complex.I_mul_I]
    ring
  rw [hI]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [ht_c, hsinh_ne]

/-- **Harish-Chandra Spherical Plancherel Density for `SL(2, ℝ) / SO(2)`**. -/
theorem inv_norm_sq_archimedeanGKFactor_imag {t : ℝ} (ht : t ≠ 0) :
    (‖archimedeanGKFactor (Complex.I * t)‖ ^ 2)⁻¹ =
      t / (2 * Real.pi) * Real.tanh (Real.pi * t / 2) := by
  rw [norm_sq_archimedeanGKFactor_imag ht, Real.tanh_eq_sinh_div_cosh]
  field_simp [Real.pi_ne_zero, (Real.cosh_pos (Real.pi * t / 2)).ne']

/-- Strict positivity `0 < ‖archimedeanGKFactor (I * t)‖ ^ 2` for `t ≠ 0`. -/
theorem norm_sq_archimedeanGKFactor_imag_pos {t : ℝ} (ht : t ≠ 0) :
    0 < ‖archimedeanGKFactor (Complex.I * t)‖ ^ 2 := by
  rw [norm_sq_archimedeanGKFactor_imag ht]
  have hnum : 0 < 2 * Real.pi * Real.cosh (Real.pi * t / 2) :=
    mul_pos (by positivity) (Real.cosh_pos _)
  have hden : 0 < t * Real.sinh (Real.pi * t / 2) := by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have h1 : Real.pi * t / 2 < 0 := by nlinarith [Real.pi_pos]
      have h2 : 0 < Real.sinh (-(Real.pi * t / 2)) := Real.sinh_pos_iff.mpr (neg_pos.mpr h1)
      rw [Real.sinh_neg] at h2
      exact mul_pos_of_neg_of_neg hneg (by linarith)
    · exact mul_pos hpos (Real.sinh_pos_iff.mpr (by positivity))
  exact div_pos hnum hden

/-- Squared modulus of `complexArchimedeanGKFactor (I * t)` for `t ≠ 0`. -/
theorem norm_sq_complexArchimedeanGKFactor_imag {t : ℝ} (ht : t ≠ 0) :
    ‖complexArchimedeanGKFactor (Complex.I * t)‖ ^ 2 = 4 * Real.pi ^ 2 / t ^ 2 := by
  have hs0 : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have hsn : ∀ m : ℕ, Complex.I * (t : ℂ) ≠ -m := fun m hm ↦
    ht (by simpa using congr_arg Complex.im hm)
  rw [complexArchimedeanGKFactor_eq_two_pi_div hs0 hsn, norm_div,
    norm_mul (2 : ℂ) (Real.pi : ℂ), norm_mul Complex.I (t : ℂ),
    Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  ring

/-- Polynomial spherical Plancherel density `(‖c_ℂ(I * t)‖ ^ 2)⁻¹ = t ^ 2 / (4 * π ^ 2)`. -/
theorem inv_norm_sq_complexArchimedeanGKFactor_imag {t : ℝ} (ht : t ≠ 0) :
    (‖complexArchimedeanGKFactor (Complex.I * t)‖ ^ 2)⁻¹ = t ^ 2 / (4 * Real.pi ^ 2) := by
  rw [norm_sq_complexArchimedeanGKFactor_imag ht, inv_div]

/-- Unitarity of the real local scattering phase `Γ_ℝ(1 + i t) / Γ_ℝ(1 - i t)` on `Re(s) = 0`. -/
theorem norm_Gammaℝ_one_add_div_one_sub_imag (t : ℝ) :
    ‖Complex.Gammaℝ (1 + Complex.I * t) / Complex.Gammaℝ (1 - Complex.I * t)‖ = 1 := by
  have hconj : conj (1 + Complex.I * (t : ℂ)) = 1 - Complex.I * (t : ℂ) := by simp [sub_eq_add_neg]
  have hne : Complex.Gammaℝ (1 + Complex.I * (t : ℂ)) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
  rw [norm_div, ← hconj, Complex.Gammaℝ_conj, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr hne)

/-- Unitarity of the complex local scattering phase `Γ_ℂ(1 + i t) / Γ_ℂ(1 - i t)` on `Re(s) = 0`. -/
theorem norm_Gammaℂ_one_add_div_one_sub_imag (t : ℝ) :
    ‖Complex.Gammaℂ (1 + Complex.I * t) / Complex.Gammaℂ (1 - Complex.I * t)‖ = 1 := by
  have hconj : conj (1 + Complex.I * (t : ℂ)) = 1 - Complex.I * (t : ℂ) := by simp [sub_eq_add_neg]
  have hne : Complex.Gammaℂ (1 + Complex.I * (t : ℂ)) ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos (by simp))
    simp [Real.pi_ne_zero]
  rw [norm_div, ← hconj, Complex.Gammaℂ_conj, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr hne)

/-- Shift-duplication bridge `c_ℝ(s) * c_ℝ(s + 1) = c_ℂ(s)` away from nonpositive integers. -/
theorem archimedeanGKFactor_mul_shift_one {s : ℂ}
    (hs0 : s ≠ 0) (hsn : ∀ m : ℕ, s ≠ -m) :
    archimedeanGKFactor s * archimedeanGKFactor (s + 1) = complexArchimedeanGKFactor s := by
  unfold archimedeanGKFactor
  have hs_even : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    have hcast : (-((2 * n : ℕ) : ℂ)) = -(2 * (n : ℂ)) := by
      push_cast
      ring
    exact hsn (2 * n) hcast.symm
  have hs1 : Complex.Gammaℝ (s + 1) ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h2 : s = -((2 * n + 1 : ℕ) : ℂ) := by
      push_cast
      linear_combination hn
    exact hsn (2 * n + 1) h2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_mul_div_cancel₀ hs1, show s + 1 + 1 = s + 2 by ring]
  rw [Complex.Gammaℝ_add_two hs0, complexArchimedeanGKFactor_eq_two_pi_div hs0 hsn]
  field_simp [hs_even, hs0, hpi]

/-- Simple-pole residue `lim_{s → 0, s ≠ 0} s * archimedeanGKFactor s = 2` at `s = 0`. -/
theorem tendsto_mul_archimedeanGKFactor_zero :
    Tendsto (fun s : ℂ ↦ s * archimedeanGKFactor s) (𝓝[≠] 0) (𝓝 2) := by
  have hinv : Tendsto (fun s : ℂ ↦ (Complex.Gammaℝ (s + 1))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous fun s : ℂ ↦ (Complex.Gammaℝ (s + 1))⁻¹ :=
      Complex.differentiable_Gammaℝ_inv.continuous.comp (continuous_id.add continuous_const)
    have h0 := hcont.continuousAt (x := (0 : ℂ))
    rw [ContinuousAt, zero_add, Complex.Gammaℝ_one, inv_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hprod := Complex.Gammaℝ_residue_zero.mul hinv
  rw [mul_one] at hprod
  exact hprod.congr fun s ↦ by
    unfold archimedeanGKFactor
    ring

/-- Simple-pole residue `lim_{s → 0, s ≠ 0} s * complexArchimedeanGKFactor s = 2 * π` at `s = 0`. -/
theorem tendsto_mul_complexArchimedeanGKFactor_zero :
    Tendsto (fun s : ℂ ↦ s * complexArchimedeanGKFactor s) (𝓝[≠] 0) (𝓝 (2 * Real.pi)) := by
  have hinv : Tendsto (fun s : ℂ ↦ (Complex.Gammaℂ (s + 1))⁻¹) (𝓝[≠] 0) (𝓝 (Real.pi : ℂ)) := by
    have hcont : Continuous fun s : ℂ ↦ (Complex.Gammaℂ (s + 1))⁻¹ :=
      Complex.differentiable_Gammaℂ_inv.continuous.comp (continuous_id.add continuous_const)
    have h0 := hcont.continuousAt (x := (0 : ℂ))
    rw [ContinuousAt, zero_add, Complex.Gammaℂ_one, one_div, inv_inv] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hprod := Complex.Gammaℂ_residue_zero.mul hinv
  exact hprod.congr fun s ↦ by
    unfold complexArchimedeanGKFactor
    ring

/-- Unconditional joint non-vacuity witness simultaneously instantiating positive-half-plane
Bochner convergence and Gamma evaluation on `SL(2, ℝ)` and `SL(2, ℂ)`, Plancherel positivity on
`Re(s) = 0`, and boundary non-integrability at `s = 0`. -/
theorem exists_archimedean_rank_one_witness :
    ∃ (s₀ : ℂ) (t₀ : ℝ),
      0 < s₀.re ∧ t₀ ≠ 0 ∧
      (∫ x : ℝ, realSphericalSection s₀ (realLongWeylSL2 * realUnipotentSL2 x)) = Real.pi ∧
      2 * (∫ p : ℝ × ℝ, complexSphericalSection s₀
          (complexLongWeylSL2 * complexUnipotentSL2 (p.1 + p.2 * Complex.I))) = 2 * Real.pi ∧
      0 < ‖archimedeanGKFactor (Complex.I * t₀)‖ ^ 2 ∧
      ¬ Integrable (fun x : ℝ ↦ realSphericalSection 0 (realLongWeylSL2 * realUnipotentSL2 x))
        MeasureTheory.volume := by
  refine ⟨1, 1, zero_lt_one, one_ne_zero, ?_, ?_, ?_, not_integrable_realSphericalBigCell_zero⟩
  · rw [integral_realSphericalBigCell_eq_archimedeanGKFactor zero_lt_one, archimedeanGKFactor_one]
  · rw [integral_complexSphericalBigCell_eq_Gammaℂ_div zero_lt_one]
    exact complexArchimedeanGKFactor_one
  · exact norm_sq_archimedeanGKFactor_imag_pos one_ne_zero

end AutomorphicForm.GindikinKarpelevich.Archimedean

end
