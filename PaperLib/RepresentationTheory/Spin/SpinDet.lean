module

public import PaperLib.RepresentationTheory.Spin.ChiralCharacter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.RepresentationTheory.Spin.Dimension

/-!
# Orthogonal Torus Determinants, Positivity, and the Chiral Spin Determinant Formula

This module establishes the positivity of `det(id - A)` for linear isometries `A : V ≃ₗᵢ[ℝ] V` on
finite-dimensional real inner product spaces, computes the block-diagonal torus determinant
`det(id - b.orthogonalTorusEnd θ) = ∏ j, 4 sin²(θ_j / 2)`, defines the integrated torus action
and traces `chiralSpinPlusTrace θ`, `chiralSpinMinusTrace θ` on the chiral half-spin modules
`S⁺(m)` and `S⁻(m)` of the standard split polarization (connected to `NormedSpace.exp` of the
Type-D half-spin Lie representations), and proves the spin determinant identity
`det(id - b.orthogonalTorusEnd θ) = (-1)^m * (chiralSpinPlusTrace θ - chiralSpinMinusTrace θ)^2`.

## Main declarations

- `Matrix.planeRotation`, `Matrix.det_one_sub_planeRotation`,
  `Matrix.det_one_sub_planeRotation_eq_four_mul_sin_sq`,
  `Matrix.four_mul_sin_half_sq_coe_complex`: `2 × 2` rotation block and complex half-angle
  formula.
- `LinearIsometryEquiv.det_id_sub_nonneg`: nonnegativity `0 ≤ det(id - A)` for every linear
  isometric equivalence `A : V ≃ₗᵢ[ℝ] V` on a finite-dimensional real inner product space `V`.
- `OrthonormalBasis.orthogonalTorusEnd`, `OrthonormalBasis.det_id_sub_orthogonalTorusEnd`,
  `OrthonormalBasis.det_id_sub_orthogonalTorusEnd_nonneg`,
  `OrthonormalBasis.det_id_sub_orthogonalTorusEnd_pos_iff`: block-diagonal orthogonal torus action
  on `OrthonormalBasis (Fin m ⊕ Fin m) ℝ V` and its determinant product formula.
- `SpinRepresentation.chiralSpinPlusSpace`, `SpinRepresentation.chiralSpinMinusSpace`,
  `SpinRepresentation.chiralSpinEigenvalue`, `SpinRepresentation.chiralCartanElem`,
  `SpinRepresentation.chiralSpinPlusTorusEnd`, `SpinRepresentation.chiralSpinMinusTorusEnd`,
  `SpinRepresentation.toMatrix_chiralSpinPlusTorusEnd_eq_exp`,
  `SpinRepresentation.toMatrix_chiralSpinMinusTorusEnd_eq_exp`: chiral half-spin torus
  endomorphisms and their matrix-exponential bridge to `typeDSpinPlusLieRep` and
  `typeDSpinMinusLieRep`.
- `SpinRepresentation.chiralSpinPlusTrace`, `SpinRepresentation.chiralSpinMinusTrace`,
  `SpinRepresentation.chiralSpinPlusTrace_sub_chiralSpinMinusTrace`,
  `SpinRepresentation.det_id_sub_orthogonalTorusEnd_eq_chiralSpinTrace_sq`: Weyl product formula
  for the half-spin character difference and the spin determinant identity.
- `SpinRepresentation.finrank_chiralSpinPlusSpace`,
  `SpinRepresentation.finrank_chiralSpinMinusSpace`,
  `SpinRepresentation.chiralSpinPlusTrace_zero_sub_chiralSpinMinusTrace_zero`,
  `SpinRepresentation.det_id_sub_orthogonalTorusEnd_two_pi_div_three`: half-spin dimension formulas
  and positive/edge-case witnesses.
-/

public section

open Filter Matrix Module Set TauCeti
open scoped Topology

namespace Matrix

/-- The `2 × 2` planar rotation matrix `R(θ)` with first column `(cos θ, sin θ)` and second column
`(-sin θ, cos θ)`. -/
noncomputable def planeRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

/-- Defining equation for `Matrix.planeRotation`. -/
theorem planeRotation_def (θ : ℝ) :
    planeRotation θ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) :=
  (rfl)

@[simp, grind =]
theorem planeRotation_zero_zero (θ : ℝ) : planeRotation θ 0 0 = Real.cos θ := by
  simp [planeRotation_def]

@[simp, grind =]
theorem planeRotation_zero_one (θ : ℝ) : planeRotation θ 0 1 = -Real.sin θ := by
  simp [planeRotation_def]

@[simp, grind =]
theorem planeRotation_one_zero (θ : ℝ) : planeRotation θ 1 0 = Real.sin θ := by
  simp [planeRotation_def]

@[simp, grind =]
theorem planeRotation_one_one (θ : ℝ) : planeRotation θ 1 1 = Real.cos θ := by
  simp [planeRotation_def]

@[simp]
theorem planeRotation_zero : planeRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every planar rotation matrix has determinant `1`. -/
@[simp]
theorem det_planeRotation (θ : ℝ) : (planeRotation θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [planeRotation_zero_zero, planeRotation_one_one,
    planeRotation_zero_one, planeRotation_one_zero]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- For every angle `θ : ℝ`, `det(1 - R(θ)) = 2 - 2 cos θ`. -/
theorem det_one_sub_planeRotation (θ : ℝ) :
    (1 - planeRotation θ).det = 2 - 2 * Real.cos θ := by
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, h01, h10, planeRotation_zero_zero,
    planeRotation_one_one, planeRotation_zero_one, planeRotation_one_zero]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Half-angle sine square form of `det(1 - R(θ))`: `(1 - R(θ)).det = 4 * sin(θ / 2)²`. -/
theorem det_one_sub_planeRotation_eq_four_mul_sin_sq (θ : ℝ) :
    (1 - planeRotation θ).det = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [det_one_sub_planeRotation]
  have hcos : Real.cos θ = Real.cos (θ / 2 + θ / 2) := congrArg Real.cos (by ring)
  rw [hcos, Real.cos_add]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- `det(1 - R(θ))` is nonnegative for every `θ : ℝ`. -/
theorem det_one_sub_planeRotation_nonneg (θ : ℝ) :
    0 ≤ (1 - planeRotation θ).det := by
  rw [det_one_sub_planeRotation_eq_four_mul_sin_sq]
  positivity

/-- Complex exponential form of `4 * sin(θ / 2)²`:
`((4 * sin(θ / 2)² : ℝ) : ℂ) = -(exp(i θ / 2) - exp(-i θ / 2))²`. -/
theorem four_mul_sin_half_sq_coe_complex (θ : ℝ) :
    ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) =
      -(Complex.exp (Complex.I * ((θ : ℂ) / 2)) -
        Complex.exp (-Complex.I * ((θ : ℂ) / 2))) ^ 2 := by
  let z : ℂ := (θ : ℂ) / 2
  have hz1 : Complex.I * ((θ : ℂ) / 2) = z * Complex.I := by ring
  have hz2 : -Complex.I * ((θ : ℂ) / 2) = (-z) * Complex.I := by ring
  rw [hz1, hz2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have hdiff : Complex.cos z + Complex.sin z * Complex.I -
      (Complex.cos z + -Complex.sin z * Complex.I) = 2 * Complex.sin z * Complex.I := by ring
  rw [hdiff]
  have hsq : -((2 * Complex.sin z * Complex.I) ^ 2) = 4 * Complex.sin z ^ 2 := by
    calc
      -((2 * Complex.sin z * Complex.I) ^ 2)
        = -(4 * Complex.sin z ^ 2 * Complex.I ^ 2) := by ring
      _ = 4 * Complex.sin z ^ 2 := by rw [Complex.I_sq]; ring
  rw [hsq]
  push_cast
  rfl

end Matrix

namespace LinearIsometryEquiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma det_id_sub_smul_ne_zero {s : ℝ} (hs : |s| < 1) (A : V ≃ₗᵢ[ℝ] V) :
    LinearMap.det (LinearMap.id - s • A.toLinearMap) ≠ 0 := by
  let f : V →ₗ[ℝ] V := LinearMap.id - s • A.toLinearMap
  have hinj : Function.Injective f := by
    intro v₁ v₂ h
    have hv : (v₁ - v₂) - s • A (v₁ - v₂) = 0 := by
      change f (v₁ - v₂) = 0
      rw [_root_.map_sub, h, sub_self]
    rw [sub_eq_zero] at hv
    by_contra hne
    have hpos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hnorm : ‖v₁ - v₂‖ = |s| * ‖v₁ - v₂‖ := by
      calc
        ‖v₁ - v₂‖ = ‖s • A (v₁ - v₂)‖ := congrArg norm hv
        _ = |s| * ‖A (v₁ - v₂)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = |s| * ‖v₁ - v₂‖ := by rw [A.norm_map]
    linarith [mul_lt_mul_of_pos_right hs hpos]
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective f
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact (LinearEquiv.isUnit_det' e).ne_zero

private lemma continuous_det_id_sub_smul (A : V ≃ₗᵢ[ℝ] V) :
    Continuous (fun s : ℝ ↦ LinearMap.det (LinearMap.id - s • A.toLinearMap)) := by
  let B := Module.finBasis ℝ V
  have hmat (s : ℝ) : LinearMap.det (LinearMap.id - s • A.toLinearMap) =
      Matrix.det (1 - s • LinearMap.toMatrix B B A.toLinearMap) := by
    rw [← LinearMap.det_toMatrix B, _root_.map_sub, LinearMap.toMatrix_id, _root_.map_smul]
  simp_rw [hmat, Matrix.det_apply']
  fun_prop

/-- For every linear isometric equivalence `A : V ≃ₗᵢ[ℝ] V` on a finite-dimensional real inner
product space `V`, `0 ≤ LinearMap.det (LinearMap.id - A.toLinearMap)`. -/
theorem det_id_sub_nonneg (A : V ≃ₗᵢ[ℝ] V) :
    0 ≤ LinearMap.det (LinearMap.id - A.toLinearMap) := by
  let g : ℝ → ℝ := fun s ↦ LinearMap.det (LinearMap.id - s • A.toLinearMap)
  have hg : Continuous g := continuous_det_id_sub_smul A
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = LinearMap.det (LinearMap.id - A.toLinearMap) := by simp [g]
  have hpos_Ico {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : 0 < g s := by
    by_contra hle
    push Not at hle
    have hmem : (0 : ℝ) ∈ Icc (g s) (g 0) := ⟨hle, by linarith⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hs0 hg.continuousOn hmem
    have htabs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hs1⟩
    exact det_id_sub_smul_ne_zero htabs A hgt
  let u : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  have hu_lim : Tendsto u atTop (𝓝 1) := by
    simpa [u] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu_pos (n : ℕ) : 0 ≤ g (u n) := by
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn0 : 0 ≤ u n := by
      dsimp only [u]
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    have hn1 : u n < 1 := by
      dsimp only [u]
      have hdiv : 0 < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one (by linarith)
      linarith
    exact (hpos_Ico hn0 hn1).le
  rw [← hg1]
  exact ge_of_tendsto (hg.continuousAt.tendsto.comp hu_lim) (Eventually.of_forall hu_pos)

end LinearIsometryEquiv

namespace OrthonormalBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

/-- Block-diagonal orthogonal torus endomorphism on `V` determined by an orthonormal basis
`b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V` and rotation angles `θ : Fin m → ℝ`, rotating each
2-plane `(b (.inl j), b (.inr j))` by `θ j`. -/
noncomputable def orthogonalTorusEnd (b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V)
    (θ : Fin m → ℝ) : V →ₗ[ℝ] V :=
  b.toBasis.constr ℝ fun a ↦ match a with
    | .inl j => Real.cos (θ j) • b (.inl j) + Real.sin (θ j) • b (.inr j)
    | .inr j => -Real.sin (θ j) • b (.inl j) + Real.cos (θ j) • b (.inr j)

/-- Defining equation for `OrthonormalBasis.orthogonalTorusEnd`. -/
theorem orthogonalTorusEnd_def (b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V) (θ : Fin m → ℝ) :
    orthogonalTorusEnd b θ = b.toBasis.constr ℝ fun a ↦ match a with
      | .inl j => Real.cos (θ j) • b (.inl j) + Real.sin (θ j) • b (.inr j)
      | .inr j => -Real.sin (θ j) • b (.inl j) + Real.cos (θ j) • b (.inr j) :=
  (rfl)

@[simp, grind =]
theorem orthogonalTorusEnd_apply_inl (b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V)
    (θ : Fin m → ℝ) (j : Fin m) :
    orthogonalTorusEnd b θ (b (.inl j)) =
      Real.cos (θ j) • b (.inl j) + Real.sin (θ j) • b (.inr j) := by
  rw [orthogonalTorusEnd_def]
  exact b.toBasis.constr_basis ℝ _ (.inl j)

@[simp, grind =]
theorem orthogonalTorusEnd_apply_inr (b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V)
    (θ : Fin m → ℝ) (j : Fin m) :
    orthogonalTorusEnd b θ (b (.inr j)) =
      -Real.sin (θ j) • b (.inl j) + Real.cos (θ j) • b (.inr j) := by
  rw [orthogonalTorusEnd_def]
  exact b.toBasis.constr_basis ℝ _ (.inr j)

@[simp]
theorem orthogonalTorusEnd_zero (b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V) :
    orthogonalTorusEnd b 0 = LinearMap.id := by
  refine b.toBasis.ext fun a ↦ ?_
  rcases a with j | j <;> simp

/-- **Block-diagonal torus determinant formula**: for any `b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V`
and `θ : Fin m → ℝ`, `det(id - orthogonalTorusEnd b θ) = ∏ j : Fin m, 4 * sin(θ j / 2)²`. -/
theorem det_id_sub_orthogonalTorusEnd (b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V)
    (θ : Fin m → ℝ) :
    LinearMap.det (LinearMap.id - orthogonalTorusEnd b θ) =
      ∏ j : Fin m, (4 * Real.sin (θ j / 2) ^ 2) := by
  let e : Fin 2 × Fin m ≃ Fin m ⊕ Fin m :=
    { toFun := fun p ↦ if p.1 = 0 then .inl p.2 else .inr p.2
      invFun := fun a ↦ match a with
        | .inl j => (0, j)
        | .inr j => (1, j)
      left_inv := fun ⟨p, j⟩ ↦ by fin_cases p <;> rfl
      right_inv := fun a ↦ by cases a <;> rfl }
  let M := LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.id - orthogonalTorusEnd b θ)
  have hdet : LinearMap.det (LinearMap.id - orthogonalTorusEnd b θ) = (M.submatrix e e).det := by
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_submatrix_equiv_self e M]
  have hblock : M.submatrix e e =
      Matrix.blockDiagonal (fun j : Fin m ↦ 1 - Matrix.planeRotation (θ j)) := by
    ext ⟨p, j⟩ ⟨q, j'⟩
    simp only [M, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    fin_cases p <;> fin_cases q
    · dsimp only [e, Fin.isValue, ↓reduceIte]
      rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq]
      change (b.toBasis.repr (b (.inl j') - orthogonalTorusEnd b θ (b (.inl j')))) (.inl j) = _
      rw [orthogonalTorusEnd_apply_inl, map_sub, map_add, map_smul, map_smul]
      change (b.toBasis.repr (b.toBasis (.inl j')) -
        (Real.cos (θ j') • b.toBasis.repr (b.toBasis (.inl j')) +
          Real.sin (θ j') • b.toBasis.repr (b.toBasis (.inr j')))) (.inl j) = _
      simp only [Basis.repr_self, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero,
        Sum.inl.injEq]
      by_cases hjj : j = j'
      · subst hjj; simp
      · have hne : j' ≠ j := Ne.symm hjj
        simp [hjj, hne]
    · dsimp only [e, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte]
      rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq]
      change (b.toBasis.repr (b (.inr j') - orthogonalTorusEnd b θ (b (.inr j')))) (.inl j) = _
      rw [orthogonalTorusEnd_apply_inr, map_sub, map_add, map_smul, map_smul]
      change (b.toBasis.repr (b.toBasis (.inr j')) -
        (-Real.sin (θ j') • b.toBasis.repr (b.toBasis (.inl j')) +
          Real.cos (θ j') • b.toBasis.repr (b.toBasis (.inr j')))) (.inl j) = _
      simp only [Basis.repr_self, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, zero_sub,
        Sum.inl.injEq]
      by_cases hjj : j = j'
      · subst hjj; simp
      · have hne : j' ≠ j := Ne.symm hjj
        simp [hjj, hne]
    · dsimp only [e, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte]
      rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq]
      change (b.toBasis.repr (b (.inl j') - orthogonalTorusEnd b θ (b (.inl j')))) (.inr j) = _
      rw [orthogonalTorusEnd_apply_inl, map_sub, map_add, map_smul, map_smul]
      change (b.toBasis.repr (b.toBasis (.inl j')) -
        (Real.cos (θ j') • b.toBasis.repr (b.toBasis (.inl j')) +
          Real.sin (θ j') • b.toBasis.repr (b.toBasis (.inr j')))) (.inr j) = _
      simp only [Basis.repr_self, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, zero_sub,
        Sum.inr.injEq]
      by_cases hjj : j = j'
      · subst hjj; simp
      · have hne : j' ≠ j := Ne.symm hjj
        simp [hjj, hne]
    · dsimp only [e, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte]
      rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq]
      change (b.toBasis.repr (b (.inr j') - orthogonalTorusEnd b θ (b (.inr j')))) (.inr j) = _
      rw [orthogonalTorusEnd_apply_inr, map_sub, map_add, map_smul, map_smul]
      change (b.toBasis.repr (b.toBasis (.inr j')) -
        (-Real.sin (θ j') • b.toBasis.repr (b.toBasis (.inl j')) +
          Real.cos (θ j') • b.toBasis.repr (b.toBasis (.inr j')))) (.inr j) = _
      simp only [Basis.repr_self, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, zero_add,
        Sum.inr.injEq]
      by_cases hjj : j = j'
      · subst hjj; simp
      · have hne : j' ≠ j := Ne.symm hjj
        simp [hjj, hne]
  rw [hdet, hblock, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact Matrix.det_one_sub_planeRotation_eq_four_mul_sin_sq (θ j)

/-- `det(id - orthogonalTorusEnd b θ)` is nonnegative for every `θ : Fin m → ℝ`. -/
theorem det_id_sub_orthogonalTorusEnd_nonneg (b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V)
    (θ : Fin m → ℝ) :
    0 ≤ LinearMap.det (LinearMap.id - orthogonalTorusEnd b θ) := by
  rw [det_id_sub_orthogonalTorusEnd]
  exact Finset.prod_nonneg fun j _ ↦ by positivity

/-- `det(id - orthogonalTorusEnd b θ)` is strictly positive if and only if `sin(θ j / 2) ≠ 0` for
every coordinate `j : Fin m`. -/
theorem det_id_sub_orthogonalTorusEnd_pos_iff (b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V)
    (θ : Fin m → ℝ) :
    0 < LinearMap.det (LinearMap.id - orthogonalTorusEnd b θ) ↔
      ∀ j : Fin m, Real.sin (θ j / 2) ≠ 0 := by
  rw [det_id_sub_orthogonalTorusEnd]
  constructor
  · intro hpos j hj0
    have hprod0 : (∏ i : Fin m, (4 * Real.sin (θ i / 2) ^ 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0])
    linarith
  · intro hall
    refine Finset.prod_pos fun j _ ↦ ?_
    have hsq : 0 < Real.sin (θ j / 2) ^ 2 := sq_pos_of_ne_zero (hall j)
    linarith

end OrthonormalBasis

namespace SpinRepresentation

/-- The even chiral half-spin module `S⁺(m)` over `ℂ` of the standard split `2m`-dimensional
polarization `splitEvenPolarization ℂ m`. -/
abbrev chiralSpinPlusSpace (m : ℕ) : Type :=
  spinPlus (splitEvenForm ℂ m) (splitEvenPolarization ℂ m)

/-- The odd chiral half-spin module `S⁻(m)` over `ℂ` of the standard split `2m`-dimensional
polarization `splitEvenPolarization ℂ m`. -/
abbrev chiralSpinMinusSpace (m : ℕ) : Type :=
  spinMinus (splitEvenForm ℂ m) (splitEvenPolarization ℂ m)

/-- Canonical even-cardinality exterior basis of `chiralSpinPlusSpace m`. -/
noncomputable def chiralSpinPlusBasis (m : ℕ) :
    Module.Basis {s : Finset (Fin m) // Even s.card} ℂ (chiralSpinPlusSpace m) :=
  (splitEvenPolarization ℂ m).evenExteriorBasis (splitEvenBasis ℂ m)

/-- Defining equation for `SpinRepresentation.chiralSpinPlusBasis`. -/
theorem chiralSpinPlusBasis_def (m : ℕ) :
    chiralSpinPlusBasis m =
      (splitEvenPolarization ℂ m).evenExteriorBasis (splitEvenBasis ℂ m) :=
  (rfl)

/-- Canonical odd-cardinality exterior basis of `chiralSpinMinusSpace m`. -/
noncomputable def chiralSpinMinusBasis (m : ℕ) :
    Module.Basis {s : Finset (Fin m) // Odd s.card} ℂ (chiralSpinMinusSpace m) :=
  (splitEvenPolarization ℂ m).oddExteriorBasis (splitEvenBasis ℂ m)

/-- Defining equation for `SpinRepresentation.chiralSpinMinusBasis`. -/
theorem chiralSpinMinusBasis_def (m : ℕ) :
    chiralSpinMinusBasis m =
      (splitEvenPolarization ℂ m).oddExteriorBasis (splitEvenBasis ℂ m) :=
  (rfl)

instance instFiniteDimensionalChiralSpinPlusSpace (m : ℕ) :
    FiniteDimensional ℂ (chiralSpinPlusSpace m) :=
  Module.Finite.of_basis (chiralSpinPlusBasis m)

instance instFiniteDimensionalChiralSpinMinusSpace (m : ℕ) :
    FiniteDimensional ℂ (chiralSpinMinusSpace m) :=
  Module.Finite.of_basis (chiralSpinMinusBasis m)

/-- Half-spin weight eigenvalue `(∏ j ∈ s, e^{i θ_j / 2}) * (∏ j ∈ sᶜ, e^{-i θ_j / 2})` of the
torus tuple `θ : Fin m → ℝ` on the exterior basis vector indexed by `s : Finset (Fin m)`. -/
noncomputable def chiralSpinEigenvalue {m : ℕ} (θ : Fin m → ℝ) (s : Finset (Fin m)) : ℂ :=
  (∏ j ∈ s, Complex.exp (Complex.I * ((θ j : ℂ) / 2))) *
    ∏ j ∈ sᶜ, Complex.exp (-Complex.I * ((θ j : ℂ) / 2))

/-- Defining equation for `SpinRepresentation.chiralSpinEigenvalue`. -/
theorem chiralSpinEigenvalue_def {m : ℕ} (θ : Fin m → ℝ) (s : Finset (Fin m)) :
    chiralSpinEigenvalue θ s =
      (∏ j ∈ s, Complex.exp (Complex.I * ((θ j : ℂ) / 2))) *
        ∏ j ∈ sᶜ, Complex.exp (-Complex.I * ((θ j : ℂ) / 2)) :=
  (rfl)

@[simp]
theorem chiralSpinEigenvalue_zero {m : ℕ} (s : Finset (Fin m)) :
    chiralSpinEigenvalue (0 : Fin m → ℝ) s = 1 := by
  simp [chiralSpinEigenvalue_def]

/-- Imaginary diagonal Type-D Cartan element `diag(i θ, -i θ)` associated to `θ : Fin m → ℝ`. -/
noncomputable def chiralCartanElem {m : ℕ} (θ : Fin m → ℝ) :
    typeDDiagonalCartan ℂ (Fin m) :=
  typeDDiagonalEquiv (fun j ↦ Complex.I * (θ j : ℂ))

/-- Defining equation for `SpinRepresentation.chiralCartanElem`. -/
theorem chiralCartanElem_def {m : ℕ} (θ : Fin m → ℝ) :
    chiralCartanElem θ = typeDDiagonalEquiv (fun j ↦ Complex.I * (θ j : ℂ)) :=
  (rfl)

/-- Exponentiating the half-spin weight functional `typeDWeightEquiv (spinWeight ℂ s)` on
`chiralCartanElem θ` yields `chiralSpinEigenvalue θ s`. -/
theorem exp_typeDWeightEquiv_spinWeight_chiralCartanElem {m : ℕ} (θ : Fin m → ℝ)
    (s : Finset (Fin m)) :
    Complex.exp (typeDWeightEquiv (spinWeight ℂ s) (chiralCartanElem θ)) =
      chiralSpinEigenvalue θ s := by
  have hhalf : (⅟(2 : ℂ) : ℂ) = 1 / 2 := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    rw [mul_invOf_self]
    norm_num
  have hsum : typeDWeightEquiv (spinWeight ℂ s) (chiralCartanElem θ) =
      (∑ j ∈ s, Complex.I * ((θ j : ℂ) / 2)) +
        ∑ j ∈ sᶜ, (-Complex.I * ((θ j : ℂ) / 2)) := by
    rw [chiralCartanElem_def, typeDWeightEquiv_apply, ← Finset.sum_add_sum_compl s]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [spinWeight_of_mem hj, hhalf, coe_typeDDiagonalEquiv_apply]
      simp only [typeDDiagonalMatrix_apply, ↓reduceIte, typeDDiagonalValue_inl]
      ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [spinWeight_of_notMem (Finset.mem_compl.mp hj), hhalf, coe_typeDDiagonalEquiv_apply]
      simp only [typeDDiagonalMatrix_apply, ↓reduceIte, typeDDiagonalValue_inl]
      ring
  rw [hsum, Complex.exp_add, Complex.exp_sum, Complex.exp_sum, chiralSpinEigenvalue_def]

/-- Integrated spin torus action of `θ : Fin m → ℝ` on `chiralSpinPlusSpace m`. -/
noncomputable def chiralSpinPlusTorusEnd {m : ℕ} (θ : Fin m → ℝ) :
    Module.End ℂ (chiralSpinPlusSpace m) :=
  (chiralSpinPlusBasis m).constr ℂ fun s ↦
    chiralSpinEigenvalue θ s.1 • chiralSpinPlusBasis m s

/-- Defining equation for `SpinRepresentation.chiralSpinPlusTorusEnd`. -/
theorem chiralSpinPlusTorusEnd_def {m : ℕ} (θ : Fin m → ℝ) :
    chiralSpinPlusTorusEnd θ = (chiralSpinPlusBasis m).constr ℂ fun s ↦
      chiralSpinEigenvalue θ s.1 • chiralSpinPlusBasis m s :=
  (rfl)

@[simp, grind =]
theorem chiralSpinPlusTorusEnd_apply_basis {m : ℕ} (θ : Fin m → ℝ)
    (s : {s : Finset (Fin m) // Even s.card}) :
    chiralSpinPlusTorusEnd θ (chiralSpinPlusBasis m s) =
      chiralSpinEigenvalue θ s.1 • chiralSpinPlusBasis m s := by
  rw [chiralSpinPlusTorusEnd_def]
  exact (chiralSpinPlusBasis m).constr_basis ℂ _ s

/-- Integrated spin torus action of `θ : Fin m → ℝ` on `chiralSpinMinusSpace m`. -/
noncomputable def chiralSpinMinusTorusEnd {m : ℕ} (θ : Fin m → ℝ) :
    Module.End ℂ (chiralSpinMinusSpace m) :=
  (chiralSpinMinusBasis m).constr ℂ fun s ↦
    chiralSpinEigenvalue θ s.1 • chiralSpinMinusBasis m s

/-- Defining equation for `SpinRepresentation.chiralSpinMinusTorusEnd`. -/
theorem chiralSpinMinusTorusEnd_def {m : ℕ} (θ : Fin m → ℝ) :
    chiralSpinMinusTorusEnd θ = (chiralSpinMinusBasis m).constr ℂ fun s ↦
      chiralSpinEigenvalue θ s.1 • chiralSpinMinusBasis m s :=
  (rfl)

@[simp, grind =]
theorem chiralSpinMinusTorusEnd_apply_basis {m : ℕ} (θ : Fin m → ℝ)
    (s : {s : Finset (Fin m) // Odd s.card}) :
    chiralSpinMinusTorusEnd θ (chiralSpinMinusBasis m s) =
      chiralSpinEigenvalue θ s.1 • chiralSpinMinusBasis m s := by
  rw [chiralSpinMinusTorusEnd_def]
  exact (chiralSpinMinusBasis m).constr_basis ℂ _ s

private lemma toMatrix_constr_smul_eq_diagonal {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] (B : Module.Basis ι ℂ M) (f : M →ₗ[ℂ] M) (μ : ι → ℂ)
    (hf : ∀ i, f (B i) = μ i • B i) :
    LinearMap.toMatrix B B f = Matrix.diagonal μ := by
  ext i j
  rw [LinearMap.toMatrix_apply, hf j, map_smul, Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- Matrix representation of `chiralSpinPlusTorusEnd θ` in `chiralSpinPlusBasis m` equals the
matrix exponential `NormedSpace.exp` of `typeDSpinPlusLieRep` evaluated at `chiralCartanElem θ`. -/
theorem toMatrix_chiralSpinPlusTorusEnd_eq_exp {m : ℕ} (θ : Fin m → ℝ) :
    LinearMap.toMatrix (chiralSpinPlusBasis m) (chiralSpinPlusBasis m)
        (chiralSpinPlusTorusEnd θ) =
      NormedSpace.exp (LinearMap.toMatrix (chiralSpinPlusBasis m) (chiralSpinPlusBasis m)
        ((splitEvenPolarization ℂ m).typeDSpinPlusLieRep (splitEvenBasis ℂ m)
          (splitEvenPolarization_line ℂ m) (chiralCartanElem θ))) := by
  have hlhs : LinearMap.toMatrix (chiralSpinPlusBasis m) (chiralSpinPlusBasis m)
      (chiralSpinPlusTorusEnd θ) = Matrix.diagonal (fun s ↦ chiralSpinEigenvalue θ s.1) :=
    toMatrix_constr_smul_eq_diagonal (chiralSpinPlusBasis m) (chiralSpinPlusTorusEnd θ) _
      (chiralSpinPlusTorusEnd_apply_basis θ)
  have hrhs : LinearMap.toMatrix (chiralSpinPlusBasis m) (chiralSpinPlusBasis m)
      ((splitEvenPolarization ℂ m).typeDSpinPlusLieRep (splitEvenBasis ℂ m)
        (splitEvenPolarization_line ℂ m) (chiralCartanElem θ)) =
      Matrix.diagonal (fun s ↦ typeDWeightEquiv (spinWeight ℂ s.1) (chiralCartanElem θ)) :=
    toMatrix_constr_smul_eq_diagonal (chiralSpinPlusBasis m) _ _ fun s ↦ by
      rw [chiralSpinPlusBasis_def]
      exact (splitEvenPolarization ℂ m).typeDSpinPlusLieRep_apply_cartan_evenExteriorBasis
        (splitEvenBasis ℂ m) (splitEvenPolarization_line ℂ m) (chiralCartanElem θ) s
  rw [hlhs, hrhs, Matrix.exp_diagonal]
  congr 1
  ext s
  rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  exact (exp_typeDWeightEquiv_spinWeight_chiralCartanElem θ s.1).symm

/-- Matrix representation of `chiralSpinMinusTorusEnd θ` in `chiralSpinMinusBasis m` equals the
matrix exponential `NormedSpace.exp` of `typeDSpinMinusLieRep` evaluated at `chiralCartanElem θ`. -/
theorem toMatrix_chiralSpinMinusTorusEnd_eq_exp {m : ℕ} (θ : Fin m → ℝ) :
    LinearMap.toMatrix (chiralSpinMinusBasis m) (chiralSpinMinusBasis m)
        (chiralSpinMinusTorusEnd θ) =
      NormedSpace.exp (LinearMap.toMatrix (chiralSpinMinusBasis m) (chiralSpinMinusBasis m)
        ((splitEvenPolarization ℂ m).typeDSpinMinusLieRep (splitEvenBasis ℂ m)
          (splitEvenPolarization_line ℂ m) (chiralCartanElem θ))) := by
  have hlhs : LinearMap.toMatrix (chiralSpinMinusBasis m) (chiralSpinMinusBasis m)
      (chiralSpinMinusTorusEnd θ) = Matrix.diagonal (fun s ↦ chiralSpinEigenvalue θ s.1) :=
    toMatrix_constr_smul_eq_diagonal (chiralSpinMinusBasis m) (chiralSpinMinusTorusEnd θ) _
      (chiralSpinMinusTorusEnd_apply_basis θ)
  have hrhs : LinearMap.toMatrix (chiralSpinMinusBasis m) (chiralSpinMinusBasis m)
      ((splitEvenPolarization ℂ m).typeDSpinMinusLieRep (splitEvenBasis ℂ m)
        (splitEvenPolarization_line ℂ m) (chiralCartanElem θ)) =
      Matrix.diagonal (fun s ↦ typeDWeightEquiv (spinWeight ℂ s.1) (chiralCartanElem θ)) :=
    toMatrix_constr_smul_eq_diagonal (chiralSpinMinusBasis m) _ _ fun s ↦ by
      rw [chiralSpinMinusBasis_def]
      exact (splitEvenPolarization ℂ m).typeDSpinMinusLieRep_apply_cartan_oddExteriorBasis
        (splitEvenBasis ℂ m) (splitEvenPolarization_line ℂ m) (chiralCartanElem θ) s
  rw [hlhs, hrhs, Matrix.exp_diagonal]
  congr 1
  ext s
  rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  exact (exp_typeDWeightEquiv_spinWeight_chiralCartanElem θ s.1).symm

/-- Character trace `χ_{S⁺}(θ) = Tr(chiralSpinPlusTorusEnd θ)` on the even half-spin module. -/
noncomputable def chiralSpinPlusTrace {m : ℕ} (θ : Fin m → ℝ) : ℂ :=
  LinearMap.trace ℂ (chiralSpinPlusSpace m) (chiralSpinPlusTorusEnd θ)

/-- Defining equation for `SpinRepresentation.chiralSpinPlusTrace`. -/
theorem chiralSpinPlusTrace_def {m : ℕ} (θ : Fin m → ℝ) :
    chiralSpinPlusTrace θ =
      LinearMap.trace ℂ (chiralSpinPlusSpace m) (chiralSpinPlusTorusEnd θ) :=
  (rfl)

/-- Character trace `χ_{S⁻}(θ) = Tr(chiralSpinMinusTorusEnd θ)` on the odd half-spin module. -/
noncomputable def chiralSpinMinusTrace {m : ℕ} (θ : Fin m → ℝ) : ℂ :=
  LinearMap.trace ℂ (chiralSpinMinusSpace m) (chiralSpinMinusTorusEnd θ)

/-- Defining equation for `SpinRepresentation.chiralSpinMinusTrace`. -/
theorem chiralSpinMinusTrace_def {m : ℕ} (θ : Fin m → ℝ) :
    chiralSpinMinusTrace θ =
      LinearMap.trace ℂ (chiralSpinMinusSpace m) (chiralSpinMinusTorusEnd θ) :=
  (rfl)

/-- Explicit sum expansion of `chiralSpinPlusTrace θ` over even-cardinality subsets of `Fin m`. -/
theorem chiralSpinPlusTrace_eq_sum {m : ℕ} (θ : Fin m → ℝ) :
    chiralSpinPlusTrace θ =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin m) ↦ Even s.card),
        chiralSpinEigenvalue θ s := by
  rw [chiralSpinPlusTrace_def, LinearMap.trace_eq_matrix_trace ℂ (chiralSpinPlusBasis m),
    toMatrix_constr_smul_eq_diagonal (chiralSpinPlusBasis m) (chiralSpinPlusTorusEnd θ) _
      (chiralSpinPlusTorusEnd_apply_basis θ), Matrix.trace_diagonal]
  exact (Finset.sum_subtype (Finset.univ.filter fun s : Finset (Fin m) ↦ Even s.card)
    (fun _ ↦ by simp) (fun s ↦ chiralSpinEigenvalue θ s)).symm

/-- Explicit sum expansion of `chiralSpinMinusTrace θ` over odd-cardinality subsets of `Fin m`. -/
theorem chiralSpinMinusTrace_eq_sum {m : ℕ} (θ : Fin m → ℝ) :
    chiralSpinMinusTrace θ =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin m) ↦ Odd s.card),
        chiralSpinEigenvalue θ s := by
  rw [chiralSpinMinusTrace_def, LinearMap.trace_eq_matrix_trace ℂ (chiralSpinMinusBasis m),
    toMatrix_constr_smul_eq_diagonal (chiralSpinMinusBasis m) (chiralSpinMinusTorusEnd θ) _
      (chiralSpinMinusTorusEnd_apply_basis θ), Matrix.trace_diagonal]
  exact (Finset.sum_subtype (Finset.univ.filter fun s : Finset (Fin m) ↦ Odd s.card)
    (fun _ ↦ by simp) (fun s ↦ chiralSpinEigenvalue θ s)).symm

/-- Unsigned Weyl product factorization of the chiral half-spin trace difference:
`chiralSpinPlusTrace θ - chiralSpinMinusTrace θ = ∏ j : Fin m, (e^{-i θ_j / 2} - e^{i θ_j / 2})`. -/
theorem chiralSpinPlusTrace_sub_chiralSpinMinusTrace_eq_prod {m : ℕ} (θ : Fin m → ℝ) :
    chiralSpinPlusTrace θ - chiralSpinMinusTrace θ =
      ∏ j : Fin m,
        (Complex.exp (-Complex.I * ((θ j : ℂ) / 2)) -
          Complex.exp (Complex.I * ((θ j : ℂ) / 2))) := by
  rw [chiralSpinPlusTrace_eq_sum, chiralSpinMinusTrace_eq_sum]
  have hprod : (∏ j : Fin m,
        (Complex.exp (-Complex.I * ((θ j : ℂ) / 2)) -
          Complex.exp (Complex.I * ((θ j : ℂ) / 2)))) =
      ∑ s : Finset (Fin m), (-1 : ℂ) ^ s.card * chiralSpinEigenvalue θ s := by
    have hsub (j : Fin m) :
        Complex.exp (-Complex.I * ((θ j : ℂ) / 2)) - Complex.exp (Complex.I * ((θ j : ℂ) / 2)) =
          (-Complex.exp (Complex.I * ((θ j : ℂ) / 2))) +
            Complex.exp (-Complex.I * ((θ j : ℂ) / 2)) := by ring
    simp_rw [hsub]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_neg, ← Finset.compl_eq_univ_sdiff, chiralSpinEigenvalue_def, mul_assoc]
  rw [hprod]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin m)))
    (fun s : Finset (Fin m) ↦ Even s.card)
    (fun s ↦ (-1 : ℂ) ^ s.card * chiralSpinEigenvalue θ s)
  rw [← hpart]
  have heven : (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin m) ↦ Even s.card),
      (-1 : ℂ) ^ s.card * chiralSpinEigenvalue θ s) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin m) ↦ Even s.card),
        chiralSpinEigenvalue θ s :=
    Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.neg_one_pow, one_mul]
  have hodd : (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin m) ↦ ¬ Even s.card),
      (-1 : ℂ) ^ s.card * chiralSpinEigenvalue θ s) =
      -(∑ s ∈ Finset.univ.filter (fun s : Finset (Fin m) ↦ Odd s.card),
        chiralSpinEigenvalue θ s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr (by ext s; simp [Nat.not_even_iff_odd]) fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2.neg_one_pow, neg_one_mul]
  rw [heven, hodd, sub_eq_add_neg]

/-- **Signed Weyl denominator formula for the chiral half-spin trace difference**:
`chiralSpinPlusTrace θ - chiralSpinMinusTrace θ` equals
`(-1)^m * ∏ j, (e^{i θ_j / 2} - e^{-i θ_j / 2})`. -/
theorem chiralSpinPlusTrace_sub_chiralSpinMinusTrace {m : ℕ} (θ : Fin m → ℝ) :
    chiralSpinPlusTrace θ - chiralSpinMinusTrace θ =
      (-1 : ℂ) ^ m *
        ∏ j : Fin m,
          (Complex.exp (Complex.I * ((θ j : ℂ) / 2)) -
            Complex.exp (-Complex.I * ((θ j : ℂ) / 2))) := by
  rw [chiralSpinPlusTrace_sub_chiralSpinMinusTrace_eq_prod]
  have hneg (j : Fin m) :
      Complex.exp (-Complex.I * ((θ j : ℂ) / 2)) - Complex.exp (Complex.I * ((θ j : ℂ) / 2)) =
        -(Complex.exp (Complex.I * ((θ j : ℂ) / 2)) -
          Complex.exp (-Complex.I * ((θ j : ℂ) / 2))) := by ring
  simp_rw [hneg]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

/-- **Spin determinant identity**: for every orthonormal basis `b` of a `2m`-dimensional real inner
product space `V` and torus angles `θ : Fin m → ℝ`,
`((det(id - b.orthogonalTorusEnd θ) : ℝ) : ℂ) = (-1)^m * (χ_{S⁺}(θ) - χ_{S⁻}(θ))²`. -/
theorem det_id_sub_orthogonalTorusEnd_eq_chiralSpinTrace_sq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (b : OrthonormalBasis (Fin m ⊕ Fin m) ℝ V) (θ : Fin m → ℝ) :
    ((LinearMap.det (LinearMap.id - b.orthogonalTorusEnd θ) : ℝ) : ℂ) =
      (-1 : ℂ) ^ m * (chiralSpinPlusTrace θ - chiralSpinMinusTrace θ) ^ 2 := by
  rw [b.det_id_sub_orthogonalTorusEnd, chiralSpinPlusTrace_sub_chiralSpinMinusTrace, mul_pow,
    ← mul_assoc]
  have hsign : (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m) ^ 2 = ∏ _j : Fin m, (-1 : ℂ) := by
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  rw [hsign, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [neg_one_mul]
  have hj := Matrix.four_mul_sin_half_sq_coe_complex (θ j)
  push_cast at hj
  exact hj

/-- The even chiral half-spin space `chiralSpinPlusSpace m` has complex dimension `2 ^ (m - 1)`. -/
theorem finrank_chiralSpinPlusSpace (m : ℕ) :
    finrank ℂ (chiralSpinPlusSpace m) = 2 ^ (m - 1) := by
  have : FiniteDimensional ℂ (splitEvenPolarization ℂ m).W :=
    Module.Finite.of_basis (splitEvenBasis ℂ m)
  rw [finrank_spinPlus (splitEvenPolarization ℂ m), finrank_splitEvenPolarization_W]

/-- For `1 ≤ m`, the odd chiral half-spin space `chiralSpinMinusSpace m` has complex dimension
`2 ^ (m - 1)`. -/
theorem finrank_chiralSpinMinusSpace {m : ℕ} (hm : 1 ≤ m) :
    finrank ℂ (chiralSpinMinusSpace m) = 2 ^ (m - 1) := by
  have : FiniteDimensional ℂ (splitEvenPolarization ℂ m).W :=
    Module.Finite.of_basis (splitEvenBasis ℂ m)
  rw [finrank_spinMinus (splitEvenPolarization ℂ m) (splitEvenPolarization_W_ne_bot ℂ (by omega)),
    finrank_splitEvenPolarization_W]

/-- At `θ = 0` in positive rank `1 ≤ m`, the chiral half-spin trace difference vanishes. -/
theorem chiralSpinPlusTrace_zero_sub_chiralSpinMinusTrace_zero {m : ℕ} (hm : 1 ≤ m) :
    chiralSpinPlusTrace (0 : Fin m → ℝ) - chiralSpinMinusTrace (0 : Fin m → ℝ) = 0 := by
  rw [chiralSpinPlusTrace_sub_chiralSpinMinusTrace]
  have hzero : (∏ j : Fin m,
      (Complex.exp (Complex.I * (((0 : Fin m → ℝ) j : ℂ) / 2)) -
        Complex.exp (-Complex.I * (((0 : Fin m → ℝ) j : ℂ) / 2)))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) (by simp)
  rw [hzero, mul_zero]

/-- Edge-case witness in rank `m = 0`: at `θ = 0`,
`chiralSpinPlusTrace 0 - chiralSpinMinusTrace 0 = 1` (showing sharpness of `1 ≤ m` in
`chiralSpinPlusTrace_zero_sub_chiralSpinMinusTrace_zero`). -/
theorem chiralSpinPlusTrace_zero_sub_chiralSpinMinusTrace_zero_rank_zero :
    chiralSpinPlusTrace (0 : Fin 0 → ℝ) - chiralSpinMinusTrace (0 : Fin 0 → ℝ) = 1 := by
  rw [chiralSpinPlusTrace_sub_chiralSpinMinusTrace]
  simp

/-- Positive benchmark in rank `m = 1`: rotating a 2-plane by `2π / 3` gives
`det(id - b.orthogonalTorusEnd ![2 * π / 3]) = 3`. -/
theorem det_id_sub_orthogonalTorusEnd_two_pi_div_three {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin 1 ⊕ Fin 1) ℝ V) :
    LinearMap.det (LinearMap.id - b.orthogonalTorusEnd ![2 * Real.pi / 3]) = 3 := by
  rw [b.det_id_sub_orthogonalTorusEnd, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]
  have hangle : 2 * Real.pi / 3 / 2 = Real.pi / 3 := by ring
  rw [hangle, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Positive benchmark in rank `m = 1`: rotating a 2-plane by `π / 3` gives
`det(id - b.orthogonalTorusEnd ![π / 3]) = 1`. -/
theorem det_id_sub_orthogonalTorusEnd_pi_div_three {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin 1 ⊕ Fin 1) ℝ V) :
    LinearMap.det (LinearMap.id - b.orthogonalTorusEnd ![Real.pi / 3]) = 1 := by
  rw [b.det_id_sub_orthogonalTorusEnd, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]
  have hangle : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  rw [hangle, Real.sin_pi_div_six]
  norm_num

end SpinRepresentation
