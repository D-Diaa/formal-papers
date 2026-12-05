module

public import PaperLib.Analysis.Complex.HardySpace.Clark
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Truncated Toeplitz Operators, $C_\theta$-Symmetry, and the Cima–Ross–Wogen Theorem

Develops truncated Toeplitz operators $A_\varphi^\theta = P_{K_\theta} M_\varphi|_{K_\theta}$ on
arbitrary model spaces `TauCeti.innerModelSpace θ`, their $C_\theta$-symmetry under the canonical
conjugation `ModelSpace.modelSpaceConjugation`, conjugation-real orthonormal bases and symmetric
matrix representations, modified ($C_B$-real) Clark bases and the Cima–Ross–Wogen rank-two
commutator matrix representation theorem on finite-Blaschke model spaces, and the finite
Blaschke characterization of finite-dimensional inner model spaces.

## Main declarations

- `ModelSpace.truncatedToeplitz`, `ModelSpace.truncatedToeplitz_def`,
  `ModelSpace.truncatedToeplitz_eq_comp_multiplicationOperator`,
  `ModelSpace.inner_truncatedToeplitz_right`, `ModelSpace.inner_truncatedToeplitz_left`,
  `ModelSpace.truncatedToeplitz_zero`, `ModelSpace.truncatedToeplitz_add`,
  `ModelSpace.truncatedToeplitz_smul`, `ModelSpace.truncatedToeplitz_one`,
  `ModelSpace.norm_truncatedToeplitz_le`, `ModelSpace.adjoint_truncatedToeplitz`,
  `ModelSpace.IsTruncatedToeplitz`: truncated Toeplitz operators and algebraic closure.
- `ModelSpace.isCSymmetric_truncatedToeplitz`, `ModelSpace.IsTruncatedToeplitz.isCSymmetric`,
  `ModelSpace.isComplexSymmetric_truncatedToeplitz`,
  `ModelSpace.IsConjugationRealBasis`, `ModelSpace.isSymm_toMatrix_of_isCSymmetric`,
  `ModelSpace.isSymm_toMatrix_iff_isCSymmetric`: $C_\theta$-symmetry and symmetric matrix
  characterization in conjugation-real orthonormal bases.
- `ModelSpace.instFiniteDimensionalInnerModelSpaceBlaschkeLp`,
  `ModelSpace.modifiedClarkBasis`, `ModelSpace.modifiedClarkBasis_apply`,
  `ModelSpace.coe_modifiedClarkBasis`, `ModelSpace.isConjugationRealBasis_modifiedClarkBasis`,
  `ModelSpace.exists_isConjugationRealBasis_blaschkeLp`: modified Clark bases and existence of
  $C_B$-real orthonormal bases on finite-Blaschke model spaces.
- `ModelSpace.exists_commutator_vectors_modifiedClarkBasis`,
  `ModelSpace.exists_isConjugationRealBasis_commutator_vectors`: the Cima–Ross–Wogen matrix
  representation theorem $(\zeta_i - \zeta_j) M_{ij} = x_i y_j - y_i x_j$.
- `ModelSpace.isOrtho_innerModelSpace_map_toeplitz`, `ModelSpace.innerModelSpace_mul_eq_sup`,
  `ModelSpace.exists_blaschkeLp_of_finiteDimensional_innerModelSpace`,
  `ModelSpace.finiteDimensional_innerModelSpace_iff`: product model-space decomposition and
  characterization of finite-dimensional inner model spaces.
- `ModelSpace.truncatedToeplitz_one_half_witness`,
  `ModelSpace.truncatedToeplitz_two_zero_shift_witness`: concrete `n = 1` and `n = 2` witnesses.

## References

- D. Sarason, *Algebraic properties of truncated Toeplitz operators*, Oper. Matrices 1 (2007),
  491–526.
- S. R. Garcia, *Conjugation and Clark operators*, Contemp. Math. 393 (2006), 67–111.
- J. A. Cima, W. T. Ross, and W. R. Wogen, *Truncated Toeplitz operators on finite dimensional
  spaces*, Oper. Matrices 2 (2008), 357–369.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and Their Operators*,
  Cambridge University Press (2016).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open PaperLib
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace ModelSpace
open TauCeti

/-! ### Private measure, circle, and operator helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma circle_mul_conj (z : Circle) : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
  rw [Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]

private lemma conj_circle_mul (z : Circle) : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by
  rw [mul_comm, circle_mul_conj]

private lemma exists_circle_sq_eq (w : Circle) : ∃ c : Circle, (c : ℂ) ^ 2 = (w : ℂ) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (w : ℂ)
  have hsq : z ^ 2 = (w : ℂ) := by rw [sq, ← hz]
  have hnorm_sq : ‖z‖ ^ 2 = 1 ^ 2 := by
    rw [← norm_pow, hsq, Circle.norm_coe, one_pow]
  have hnorm : ‖z‖ = 1 := (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp hnorm_sq
  exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr hnorm⟩, hsq⟩

private lemma ae_toC_ne_circle (ζ : Circle) : ∀ᵐ t : UnitAddCircle ∂μT, toC t ≠ (ζ : ℂ) := by
  let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let t₀ : UnitAddCircle := h.symm ζ
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective t₀
  have hpre : (((↑) : ℝ → UnitAddCircle) ⁻¹' {t₀}) =
      Set.range (fun n : ℤ ↦ x₀ + (n : ℝ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, ← hx₀,
      QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩,
      fun ⟨n, hnx⟩ ↦ ⟨-n, by push_cast; linarith⟩⟩
  have hnull : μT {t₀} = 0 := by
    rw [← haar_vol, ← AddCircle.volume_preimage_coe_eq_zero_iff, hpre]
    exact (Set.countable_range _).measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) hnull
  have hcircle : AddCircle.toCircle t = ζ := Circle.ext (by by_contra hne; exact ht hne)
  apply h.injective
  rw [AddCircle.homeomorphCircle_apply, h.apply_symm_apply]
  exact hcircle

private lemma one_sub_conj_circle_mul_ne_zero' {ζ : Circle} {z : ℂ} (hne : z ≠ (ζ : ℂ)) :
    1 - starRingEnd ℂ (ζ : ℂ) * z ≠ 0 := by
  intro h0
  have hmul : starRingEnd ℂ (ζ : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
  apply hne
  calc z = ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * z := by rw [circle_mul_conj, one_mul]
    _ = (ζ : ℂ) * (starRingEnd ℂ (ζ : ℂ) * z) := by ring
    _ = (ζ : ℂ) := by rw [hmul, mul_one]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero, smul_eq_mul,
    mul_one]

private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra)
    (f : HardySpace) : toeplitz (a * b) f = toeplitz a (toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)]

private lemma inner_toeplitz_apply_eq_of_isInner {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (x y : HardySpace) : ⟪toeplitz θ x, toeplitz θ y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (toeplitz θ).toLinearMap).mp
    (norm_toeplitz_apply_eq_of_isInnerMultiplier hθ) x y

/-! ### Section 1: Truncated Toeplitz operators on `innerModelSpace θ` -/

section TruncatedToeplitz

/-- The **truncated Toeplitz operator** $A_\varphi^\theta = P_{K_\theta} T_\varphi|_{K_\theta}$
on `TauCeti.innerModelSpace θ` with symbol `φ ∈ L∞(UnitAddCircle)`. -/
def truncatedToeplitz (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    innerModelSpace θ →L[ℂ] innerModelSpace θ :=
  (innerModelSpace θ).orthogonalProjectionOnto ∘L toeplitz φ ∘L (innerModelSpace θ).subtypeL

/-- Defining formula for `ModelSpace.truncatedToeplitz` in terms of `TauCeti.toeplitz`. -/
theorem truncatedToeplitz_def (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    truncatedToeplitz θ φ =
      (innerModelSpace θ).orthogonalProjectionOnto ∘L toeplitz φ ∘L
        (innerModelSpace θ).subtypeL := by rfl

/-- Ambient `L²`-compression formula for `ModelSpace.truncatedToeplitz` via
`Lp.multiplicationOperator`. -/
theorem truncatedToeplitz_eq_comp_multiplicationOperator
    (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    truncatedToeplitz θ φ =
      (innerModelSpace θ).orthogonalProjectionOnto ∘L
        (hardySubmodule.orthogonalProjectionOnto ∘L
          (Lp.multiplicationOperator φ ∘L
            (hardySubmodule.subtypeL ∘L (innerModelSpace θ).subtypeL))) := by
  rw [truncatedToeplitz_def, toeplitz_apply]
  rfl

/-- Coercing `truncatedToeplitz θ φ f` to `HardySpace` applies `starProjection` to `T_φ f`. -/
theorem coe_truncatedToeplitz_apply (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : innerModelSpace θ) :
    (truncatedToeplitz θ φ f : HardySpace) =
      (innerModelSpace θ).starProjection (toeplitz φ (f : HardySpace)) := by
  rw [truncatedToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply]

/-- Right inner-product characterization of `ModelSpace.truncatedToeplitz`:
$\langle h, A_\varphi^\theta f \rangle_{K_\theta} = \langle h, \varphi f \rangle_{L^2(\mathbb{T})}$.
-/
theorem inner_truncatedToeplitz_right (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (h f : innerModelSpace θ) :
    ⟪h, truncatedToeplitz θ φ f⟫_ℂ =
      ⟪((h : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        φ • ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ := by
  rw [truncatedToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_toeplitz_apply]

@[simp]
theorem inner_coe_truncatedToeplitz_right (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (h f : innerModelSpace θ) :
    ⟪((h : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        ((truncatedToeplitz θ φ f : HardySpace) :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ =
      ⟪((h : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        φ • ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ :=
  inner_truncatedToeplitz_right θ φ h f

/-- Left inner-product characterization of `ModelSpace.truncatedToeplitz`:
$\langle A_\varphi^\theta f, h \rangle_{K_\theta} = \langle \varphi f, h \rangle_{L^2(\mathbb{T})}$.
-/
theorem inner_truncatedToeplitz_left (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f h : innerModelSpace θ) :
    ⟪truncatedToeplitz θ φ f, h⟫_ℂ =
      ⟪φ • ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        ((h : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ := by
  rw [← inner_conj_symm, inner_truncatedToeplitz_right, inner_conj_symm]

@[simp]
theorem inner_coe_truncatedToeplitz_left (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f h : innerModelSpace θ) :
    ⟪((truncatedToeplitz θ φ f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        ((h : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ =
      ⟪φ • ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        ((h : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ :=
  inner_truncatedToeplitz_left θ φ f h

/-- The truncated Toeplitz operator with symbol `0` is `0`. -/
@[simp]
theorem truncatedToeplitz_zero (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    truncatedToeplitz θ 0 = 0 := by
  rw [truncatedToeplitz_def, map_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]

/-- `ModelSpace.truncatedToeplitz θ` preserves addition of symbols. -/
theorem truncatedToeplitz_add (θ φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    truncatedToeplitz θ (φ + ψ) = truncatedToeplitz θ φ + truncatedToeplitz θ ψ := by
  rw [truncatedToeplitz_def, truncatedToeplitz_def, truncatedToeplitz_def, map_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- `ModelSpace.truncatedToeplitz θ` preserves negation of symbols. -/
theorem truncatedToeplitz_neg (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    truncatedToeplitz θ (-φ) = -truncatedToeplitz θ φ := by
  rw [truncatedToeplitz_def, truncatedToeplitz_def, map_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]

/-- `ModelSpace.truncatedToeplitz θ` preserves subtraction of symbols. -/
theorem truncatedToeplitz_sub (θ φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    truncatedToeplitz θ (φ - ψ) = truncatedToeplitz θ φ - truncatedToeplitz θ ψ := by
  rw [sub_eq_add_neg, truncatedToeplitz_add, truncatedToeplitz_neg, sub_eq_add_neg]

/-- `ModelSpace.truncatedToeplitz θ` is `ℂ`-linear in the symbol. -/
theorem truncatedToeplitz_smul (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ℂ)
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    truncatedToeplitz θ (c • φ) = c • truncatedToeplitz θ φ := by
  rw [truncatedToeplitz_def, truncatedToeplitz_def, map_smul,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- The truncated Toeplitz operator with symbol `1` is the identity operator on
`innerModelSpace θ`. -/
@[simp]
theorem truncatedToeplitz_one (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    truncatedToeplitz θ 1 = ContinuousLinearMap.id ℂ (innerModelSpace θ) := by
  apply ContinuousLinearMap.ext
  intro f
  have h1 : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one (algebraMap ℂ LinfT)).symm
  rw [truncatedToeplitz_def, h1, toeplitz_algebraMap, one_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Submodule.subtypeL_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, ContinuousLinearMap.id_apply]

/-- The operator norm of `truncatedToeplitz θ φ` is bounded by `‖φ‖`. -/
theorem norm_truncatedToeplitz_le (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖truncatedToeplitz θ φ‖ ≤ ‖φ‖ := by
  rw [truncatedToeplitz_def]
  calc ‖(innerModelSpace θ).orthogonalProjectionOnto ∘L toeplitz φ ∘L
        (innerModelSpace θ).subtypeL‖
      ≤ ‖(innerModelSpace θ).orthogonalProjectionOnto‖ *
          (‖toeplitz φ‖ * ‖(innerModelSpace θ).subtypeL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖φ‖ * 1) := by
        gcongr
        · exact (innerModelSpace θ).orthogonalProjectionOnto_norm_le
        · exact norm_toeplitz_le φ
        · exact Submodule.norm_subtypeL_le _
    _ = ‖φ‖ := by ring

/-- The Hilbert-space adjoint of `truncatedToeplitz θ φ` is `truncatedToeplitz θ (star φ)`. -/
@[simp]
theorem adjoint_truncatedToeplitz (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (truncatedToeplitz θ φ) = truncatedToeplitz θ (star φ) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f h ↦ ?_).symm
  rw [inner_truncatedToeplitz_left, inner_truncatedToeplitz_right,
    ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_left]

/-- A bounded linear operator `A` on `innerModelSpace θ` is a **truncated Toeplitz operator** if
it arises as `truncatedToeplitz θ φ` for some bounded symbol `φ ∈ L∞(UnitAddCircle)`. -/
def IsTruncatedToeplitz (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (A : innerModelSpace θ →L[ℂ] innerModelSpace θ) : Prop :=
  ∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), A = truncatedToeplitz θ φ

/-- Definitional unfolding of `ModelSpace.IsTruncatedToeplitz`. -/
theorem isTruncatedToeplitz_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (A : innerModelSpace θ →L[ℂ] innerModelSpace θ) :
    IsTruncatedToeplitz θ A =
      ∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), A = truncatedToeplitz θ φ := by rfl

@[simp, grind =]
theorem isTruncatedToeplitz_iff {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {A : innerModelSpace θ →L[ℂ] innerModelSpace θ} :
    IsTruncatedToeplitz θ A ↔
      ∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), A = truncatedToeplitz θ φ := Iff.rfl

/-- Every `truncatedToeplitz θ φ` satisfies `IsTruncatedToeplitz θ`. -/
theorem isTruncatedToeplitz_truncatedToeplitz
    (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsTruncatedToeplitz θ (truncatedToeplitz θ φ) := ⟨φ, rfl⟩

/-- The zero operator on `innerModelSpace θ` is a truncated Toeplitz operator. -/
theorem isTruncatedToeplitz_zero (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsTruncatedToeplitz θ 0 := ⟨0, (truncatedToeplitz_zero θ).symm⟩

/-- The identity `1` on `innerModelSpace θ` is a truncated Toeplitz operator. -/
theorem isTruncatedToeplitz_one (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsTruncatedToeplitz θ 1 := ⟨1, (truncatedToeplitz_one θ).symm⟩

/-- `ContinuousLinearMap.id ℂ (innerModelSpace θ)` is a truncated Toeplitz operator. -/
theorem isTruncatedToeplitz_id (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsTruncatedToeplitz θ (ContinuousLinearMap.id ℂ (innerModelSpace θ)) :=
  isTruncatedToeplitz_one θ

/-- Truncated Toeplitz operators are closed under addition. -/
theorem IsTruncatedToeplitz.add {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {A B : innerModelSpace θ →L[ℂ] innerModelSpace θ}
    (hA : IsTruncatedToeplitz θ A) (hB : IsTruncatedToeplitz θ B) :
    IsTruncatedToeplitz θ (A + B) := by
  rcases hA with ⟨φ, rfl⟩
  rcases hB with ⟨ψ, rfl⟩
  exact ⟨φ + ψ, (truncatedToeplitz_add θ φ ψ).symm⟩

/-- Truncated Toeplitz operators are closed under subtraction. -/
theorem IsTruncatedToeplitz.sub {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {A B : innerModelSpace θ →L[ℂ] innerModelSpace θ}
    (hA : IsTruncatedToeplitz θ A) (hB : IsTruncatedToeplitz θ B) :
    IsTruncatedToeplitz θ (A - B) := by
  rcases hA with ⟨φ, rfl⟩
  rcases hB with ⟨ψ, rfl⟩
  exact ⟨φ - ψ, (truncatedToeplitz_sub θ φ ψ).symm⟩

/-- Truncated Toeplitz operators are closed under scalar multiplication. -/
theorem IsTruncatedToeplitz.smul {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (c : ℂ) {A : innerModelSpace θ →L[ℂ] innerModelSpace θ}
    (hA : IsTruncatedToeplitz θ A) :
    IsTruncatedToeplitz θ (c • A) := by
  rcases hA with ⟨φ, rfl⟩
  exact ⟨c • φ, (truncatedToeplitz_smul θ c φ).symm⟩

/-- Truncated Toeplitz operators are closed under taking Hilbert-space adjoints. -/
theorem IsTruncatedToeplitz.adjoint {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {A : innerModelSpace θ →L[ℂ] innerModelSpace θ}
    (hA : IsTruncatedToeplitz θ A) :
    IsTruncatedToeplitz θ A.adjoint := by
  rcases hA with ⟨φ, rfl⟩
  exact ⟨star φ, adjoint_truncatedToeplitz θ φ⟩

end TruncatedToeplitz

/-! ### Section 2: $C_\theta$-symmetry and conjugation-real orthonormal bases -/

section ConjugationSymmetry

/-- **Sarason's $C_\theta$-symmetry theorem.** Every truncated Toeplitz operator
`truncatedToeplitz θ φ` on the model space of an inner multiplier `θ` is $C_\theta$-symmetric
with respect to `ModelSpace.modelSpaceConjugation θ hθ`. -/
theorem isCSymmetric_truncatedToeplitz
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ)
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.IsCSymmetric (modelSpaceConjugation θ hθ) (truncatedToeplitz θ φ) := by
  rw [(isConjugation_modelSpaceConjugation θ hθ).isCSymmetric_iff_inner]
  intro x y
  rw [inner_truncatedToeplitz_right, inner_truncatedToeplitz_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_modelSpaceConjugation_ae θ hθ x, coe_modelSpaceConjugation_ae θ hθ y,
    Lp.coeFn_lpSMul (r := 2) φ ((y : HardySpace) : L2T),
    Lp.coeFn_lpSMul (r := 2) φ ((x : HardySpace) : L2T)] with t hCx hCy hφy hφx
  rw [hCx, hCy, hφy, hφx, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul,
    RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, starRingEnd_self_apply]
  ring

/-- Every operator satisfying `IsTruncatedToeplitz θ` is $C_\theta$-symmetric when `θ` is an inner
multiplier. -/
theorem IsTruncatedToeplitz.isCSymmetric
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {A : innerModelSpace θ →L[ℂ] innerModelSpace θ} (hA : IsTruncatedToeplitz θ A) :
    ContinuousLinearMap.IsCSymmetric (modelSpaceConjugation θ hθ) A := by
  rcases hA with ⟨φ, rfl⟩
  exact isCSymmetric_truncatedToeplitz θ hθ φ

/-- Every truncated Toeplitz operator on the model space of an inner multiplier is complex
symmetric. -/
theorem isComplexSymmetric_truncatedToeplitz
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ)
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.IsComplexSymmetric (truncatedToeplitz θ φ) :=
  ⟨modelSpaceConjugation θ hθ, isConjugation_modelSpaceConjugation θ hθ,
    isCSymmetric_truncatedToeplitz θ hθ φ⟩

/-- Every operator satisfying `IsTruncatedToeplitz θ` on an inner model space is complex
symmetric. -/
theorem IsTruncatedToeplitz.isComplexSymmetric
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {A : innerModelSpace θ →L[ℂ] innerModelSpace θ} (hA : IsTruncatedToeplitz θ A) :
    ContinuousLinearMap.IsComplexSymmetric A :=
  ⟨modelSpaceConjugation θ hθ, isConjugation_modelSpaceConjugation θ hθ, hA.isCSymmetric hθ⟩

/-- A finite orthonormal basis `b : OrthonormalBasis ι ℂ H` is **$C$-real** (conjugation-real)
with respect to an antiunitary operator `C : H ≃ₗᵢ⋆[ℂ] H` if `C (b i) = b i` for every `i`. -/
def IsConjugationRealBasis {H ι : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (C : H ≃ₗᵢ⋆[ℂ] H) (b : OrthonormalBasis ι ℂ H) : Prop :=
  ∀ i : ι, C (b i) = b i

/-- Definitional unfolding of `ModelSpace.IsConjugationRealBasis`. -/
theorem isConjugationRealBasis_def {H ι : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (C : H ≃ₗᵢ⋆[ℂ] H) (b : OrthonormalBasis ι ℂ H) :
    IsConjugationRealBasis C b = ∀ i : ι, C (b i) = b i := by rfl

@[simp, grind =]
theorem isConjugationRealBasis_iff {H ι : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {C : H ≃ₗᵢ⋆[ℂ] H} {b : OrthonormalBasis ι ℂ H} :
    IsConjugationRealBasis C b ↔ ∀ i : ι, C (b i) = b i := Iff.rfl

/-- In a $C$-real orthonormal basis for an antiunitary equivalence `C`, `C` acts on coordinates by
complex conjugation. -/
theorem repr_apply_of_isConjugationRealBasis {H ι : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {C : H ≃ₗᵢ⋆[ℂ] H}
    {b : OrthonormalBasis ι ℂ H} (hb : IsConjugationRealBasis C b) (x : H) (i : ι) :
    b.repr (C x) i = starRingEnd ℂ (b.repr x i) := by
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  conv_lhs => rw [← hb i, InnerProductSpace.inner_conjLinearIsometryEquiv, ← inner_conj_symm]

/-- **Garcia's symmetric matrix criterion (forward direction).** In any $C$-real orthonormal basis
`b` of a complex Hilbert space `H` for a conjugation `C`, every $C$-symmetric operator `T` has a
complex-symmetric matrix `(LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).IsSymm`. -/
theorem isSymm_toMatrix_of_isCSymmetric {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : InnerProductSpace.IsConjugation C)
    {b : OrthonormalBasis ι ℂ H} (hb : IsConjugationRealBasis C b)
    {T : H →L[ℂ] H} (hT : ContinuousLinearMap.IsCSymmetric C T) :
    (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]
  calc ⟪b j, T (b i)⟫_ℂ
      = ⟪C (b j), T (b i)⟫_ℂ := by rw [hb j]
    _ = ⟪C (b i), T (b j)⟫_ℂ := (hC.isCSymmetric_iff_inner.mp hT) (b j) (b i)
    _ = ⟪b i, T (b j)⟫_ℂ := by rw [hb i]

/-- **Garcia's symmetric matrix criterion (equivalence).** In a $C$-real orthonormal basis `b` for
a conjugation `C`, `(LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).IsSymm` holds if and
only if `T` is $C$-symmetric. -/
theorem isSymm_toMatrix_iff_isCSymmetric {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : InnerProductSpace.IsConjugation C)
    {b : OrthonormalBasis ι ℂ H} (hb : IsConjugationRealBasis C b) (T : H →L[ℂ] H) :
    (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).IsSymm ↔
      ContinuousLinearMap.IsCSymmetric C T := by
  refine ⟨fun hsymm ↦ ?_, isSymm_toMatrix_of_isCSymmetric hC hb⟩
  rw [hC.isCSymmetric_iff_inner]
  have hentry (i j : ι) : ⟪b i, T (b j)⟫_ℂ = ⟪b j, T (b i)⟫_ℂ := by
    have hij := congrArg (fun M ↦ M i j) hsymm.symm
    simpa only [Matrix.transpose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe] using hij
  intro x y
  have hCx : C x = ∑ i, starRingEnd ℂ (b.repr x i) • b i := by
    conv_lhs => rw [← b.sum_repr (C x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [repr_apply_of_isConjugationRealBasis hb x i]
  have hCy : C y = ∑ j, starRingEnd ℂ (b.repr y j) • b j := by
    conv_lhs => rw [← b.sum_repr (C y)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [repr_apply_of_isConjugationRealBasis hb y j]
  have hTy : T y = ∑ j, b.repr y j • T (b j) := by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ T.map_smul (b.repr y j) (b j)
  have hTx : T x = ∑ i, b.repr x i • T (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ T.map_smul (b.repr x i) (b i)
  rw [hCx, hTy, hCy, hTx, sum_inner]
  conv_rhs => rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hentry i j]
  ring

end ConjugationSymmetry

/-! ### Section 3: Modified ($C_B$-real) Clark bases on finite-Blaschke model spaces -/

section ModifiedClarkBasis

/-- Every finite-Blaschke model space `innerModelSpace (blaschkeLp u a)` is finite-dimensional
over `ℂ`. -/
instance instFiniteDimensionalInnerModelSpaceBlaschkeLp (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) :
    FiniteDimensional ℂ (innerModelSpace (blaschkeLp u a)) := by
  rw [innerModelSpace_blaschkeLp_eq_takenakaMalmquistSpan u a, takenakaMalmquistSpan_def]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- **Modified Clark orthonormal basis** of `innerModelSpace (blaschkeLp u a)` obtained by scaling
each vector of `ModelSpace.clarkBasis` by a unimodular phase `c i : Circle`. When
`(c i : ℂ) ^ 2 = conj (ζ i) * α`, this basis is $C_B$-real. -/
def modifiedClarkBasis (u : Circle) {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Metric.ball (0 : ℂ) 1)
    {α : Circle} {ζ : Fin n → Circle} (hζ_inj : Function.Injective ζ)
    (hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = (α : ℂ)) (c : Fin n → Circle) :
    OrthonormalBasis (Fin n) ℂ (innerModelSpace (blaschkeLp u a)) :=
  let b₀ := clarkBasis u hn a hζ_inj hζ_eq
  let v : Fin n → innerModelSpace (blaschkeLp u a) := fun i ↦ (c i : ℂ) • b₀ i
  have hv_on : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [v]
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b₀.orthonormal i j]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, mul_one, conj_circle_mul]
    · rw [ite_eq_right hij, mul_zero, mul_zero]
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) =
        Module.finrank ℂ (innerModelSpace (blaschkeLp u a)) := by
      rw [finrank_span_eq_card hv_on.linearIndependent, Fintype.card_fin,
        finrank_innerModelSpace_blaschkeLp u a]
    exact (Submodule.eq_top_of_finrank_eq hcard).symm.le
  OrthonormalBasis.mk hv_on hv_span

/-- Evaluation of `ModelSpace.modifiedClarkBasis` at index `i`. -/
@[simp]
theorem modifiedClarkBasis_apply (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {ζ : Fin n → Circle}
    (hζ_inj : Function.Injective ζ)
    (hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = (α : ℂ)) (c : Fin n → Circle) (i : Fin n) :
    modifiedClarkBasis u hn a hζ_inj hζ_eq c i =
      (c i : ℂ) • clarkBasis u hn a hζ_inj hζ_eq i := by
  dsimp only [modifiedClarkBasis]
  rw [OrthonormalBasis.coe_mk]

/-- Ambient `HardySpace` formula for each vector of `ModelSpace.modifiedClarkBasis`. -/
theorem coe_modifiedClarkBasis (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {ζ : Fin n → Circle}
    (hζ_inj : Function.Injective ζ)
    (hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = (α : ℂ)) (c : Fin n → Circle) (i : Fin n) :
    (modifiedClarkBasis u hn a hζ_inj hζ_eq c i : HardySpace) =
      (c i : ℂ) • NormedSpace.normalize (clarkKernel a (ζ i)) := by
  rw [modifiedClarkBasis_apply, Submodule.coe_smul, coe_clarkBasis]

/-- When `(c i : ℂ) ^ 2 = conj (ζ i) * α` for every `i`, `ModelSpace.modifiedClarkBasis` is fixed
elementwise by `ModelSpace.modelSpaceConjugation` (`IsConjugationRealBasis`). -/
theorem isConjugationRealBasis_modifiedClarkBasis (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {ζ : Fin n → Circle}
    (hζ_inj : Function.Injective ζ)
    (hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = (α : ℂ)) (c : Fin n → Circle)
    (hc : ∀ i, (c i : ℂ) ^ 2 = starRingEnd ℂ (ζ i : ℂ) * (α : ℂ)) :
    IsConjugationRealBasis
      (modelSpaceConjugation (blaschkeLp u a) (isInnerMultiplier_blaschkeLp u a))
      (modifiedClarkBasis u hn a hζ_inj hζ_eq c) := by
  intro i
  rw [modifiedClarkBasis_apply, map_smulₛₗ, modelSpaceConjugation_clarkBasis, ← hc i, smul_smul]
  have hci : starRingEnd ℂ (c i : ℂ) * (c i : ℂ) ^ 2 = (c i : ℂ) := by
    calc starRingEnd ℂ (c i : ℂ) * (c i : ℂ) ^ 2
        = (starRingEnd ℂ (c i : ℂ) * (c i : ℂ)) * (c i : ℂ) := by ring
      _ = (c i : ℂ) := by rw [conj_circle_mul, one_mul]
  rw [hci]

/-- Every finite-Blaschke model space `innerModelSpace (blaschkeLp u a)` (for all `n : ℕ`,
including `n = 0`) admits a $C_B$-real orthonormal basis indexed by `Fin n`. -/
theorem exists_isConjugationRealBasis_blaschkeLp (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (innerModelSpace (blaschkeLp u a)),
      IsConjugationRealBasis
        (modelSpaceConjugation (blaschkeLp u a) (isInnerMultiplier_blaschkeLp u a)) b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let b₀ : OrthonormalBasis (Fin 0) ℂ (innerModelSpace (blaschkeLp u a)) :=
      (stdOrthonormalBasis ℂ (innerModelSpace (blaschkeLp u a))).reindex
        (finCongr (finrank_innerModelSpace_blaschkeLp u a))
    exact ⟨b₀, fun i ↦ Fin.elim0 i⟩
  · obtain ⟨ζ, hζ_inj, hζ_iff⟩ := exists_injective_circle_preimage_blaschkeDisk hn u a 1
    have hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = ((1 : Circle) : ℂ) := fun i ↦
      (hζ_iff (ζ i : ℂ) (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)).mpr ⟨i, rfl⟩
    have hsq : ∀ i : Fin n,
        ∃ ci : Circle, (ci : ℂ) ^ 2 = starRingEnd ℂ (ζ i : ℂ) * ((1 : Circle) : ℂ) := fun i ↦ by
      obtain ⟨ci, hci⟩ := exists_circle_sq_eq ((ζ i)⁻¹ * 1)
      refine ⟨ci, hci.trans ?_⟩
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
    choose c hc using hsq
    exact ⟨modifiedClarkBasis u hn a hζ_inj hζ_eq c,
      isConjugationRealBasis_modifiedClarkBasis u hn a hζ_inj hζ_eq c hc⟩

end ModifiedClarkBasis

/-! ### Section 4: The Cima–Ross–Wogen matrix representation theorem -/

section CimaRossWogen

private lemma cima_ross_wogen_circle_identity {α ζi ζj : Circle} {z Bt φt γi γj fi fj : ℂ}
    (hzz : z * starRingEnd ℂ z = 1) (hBB : Bt * starRingEnd ℂ Bt = 1)
    (hti_ne : z ≠ (ζi : ℂ)) (htj_ne : z ≠ (ζj : ℂ))
    (hγj_phase : (ζj : ℂ) * γj = (α : ℂ) * starRingEnd ℂ (γj))
    (hbi_form : fi =
      γi * ((1 - starRingEnd ℂ (α : ℂ) * Bt) / (1 - starRingEnd ℂ (ζi : ℂ) * z)))
    (hbj_form : fj =
      γj * ((1 - starRingEnd ℂ (α : ℂ) * Bt) / (1 - starRingEnd ℂ (ζj : ℂ) * z)))
    (hbi_conj : starRingEnd ℂ fi = starRingEnd ℂ Bt * z * fi) :
    ((ζi : ℂ) - (ζj : ℂ)) * (φt * fj * starRingEnd ℂ fi) =
      starRingEnd ℂ γj * (z * φt * (1 - (α : ℂ) * starRingEnd ℂ Bt) * fi) -
        starRingEnd ℂ γi * (z * φt * (1 - (α : ℂ) * starRingEnd ℂ Bt) * fj) := by
  have hαα : (α : ℂ) * starRingEnd ℂ (α : ℂ) = 1 := circle_mul_conj α
  have hζj_conj : (ζj : ℂ) * starRingEnd ℂ (ζj : ℂ) = 1 := circle_mul_conj ζj
  have hden_j : 1 - starRingEnd ℂ (ζj : ℂ) * z ≠ 0 := one_sub_conj_circle_mul_ne_zero' htj_ne
  have hden_i : 1 - (ζi : ℂ) * starRingEnd ℂ z ≠ 0 := by
    simpa only [map_sub, map_one, map_mul, starRingEnd_self_apply] using
      (map_ne_zero (starRingEnd ℂ)).mpr (one_sub_conj_circle_mul_ne_zero' hti_ne)
  have hfj_clear : (1 - starRingEnd ℂ (ζj : ℂ) * z) * fj =
      γj * (1 - starRingEnd ℂ (α : ℂ) * Bt) := by
    rw [hbj_form, ← mul_assoc, mul_comm _ γj, mul_assoc, mul_div_cancel₀ _ hden_j]
  have hfi_clear : (1 - (ζi : ℂ) * starRingEnd ℂ z) * starRingEnd ℂ fi =
      starRingEnd ℂ γi * (1 - (α : ℂ) * starRingEnd ℂ Bt) := by
    have hconj_i := congrArg (starRingEnd ℂ) hbi_form
    simp only [map_mul, map_div₀, map_sub, map_one, starRingEnd_self_apply] at hconj_i
    rw [hconj_i, ← mul_assoc, mul_comm _ (starRingEnd ℂ γi), mul_assoc,
      mul_div_cancel₀ _ hden_i]
  have hsplit_ζ : (ζi : ℂ) - (ζj : ℂ) =
      -(ζj : ℂ) * (1 - starRingEnd ℂ (ζj : ℂ) * z) -
        z * (1 - (ζi : ℂ) * starRingEnd ℂ z) := by
    linear_combination -(ζi : ℂ) * hzz - z * hζj_conj
  have hterm1 :
      -(ζj : ℂ) * ((1 - starRingEnd ℂ (ζj : ℂ) * z) * fj) * starRingEnd ℂ fi * φt =
        starRingEnd ℂ γj * (z * φt * (1 - (α : ℂ) * starRingEnd ℂ Bt) * fi) := by
    rw [hfj_clear, hbi_conj]
    calc -(ζj : ℂ) * (γj * (1 - starRingEnd ℂ (α : ℂ) * Bt)) *
            (starRingEnd ℂ Bt * z * fi) * φt
        = -((ζj : ℂ) * γj) *
            (starRingEnd ℂ Bt - starRingEnd ℂ (α : ℂ) * (Bt * starRingEnd ℂ Bt)) *
            z * φt * fi := by ring
      _ = -((α : ℂ) * starRingEnd ℂ γj) *
            (starRingEnd ℂ Bt - starRingEnd ℂ (α : ℂ)) * z * φt * fi := by
            rw [hγj_phase, hBB, mul_one]
      _ = starRingEnd ℂ γj *
            (((α : ℂ) * starRingEnd ℂ (α : ℂ) - (α : ℂ) * starRingEnd ℂ Bt) *
              z * φt * fi) := by ring
      _ = starRingEnd ℂ γj * (z * φt * (1 - (α : ℂ) * starRingEnd ℂ Bt) * fi) := by
            rw [hαα]; ring
  have hterm2 :
      z * ((1 - (ζi : ℂ) * starRingEnd ℂ z) * starRingEnd ℂ fi) * φt * fj =
        starRingEnd ℂ γi * (z * φt * (1 - (α : ℂ) * starRingEnd ℂ Bt) * fj) := by
    rw [hfi_clear]; ring
  calc ((ζi : ℂ) - (ζj : ℂ)) * (φt * fj * starRingEnd ℂ fi)
      = (-(ζj : ℂ) * (1 - starRingEnd ℂ (ζj : ℂ) * z) -
          z * (1 - (ζi : ℂ) * starRingEnd ℂ z)) * (φt * fj * starRingEnd ℂ fi) := by
            rw [hsplit_ζ]
    _ = -(ζj : ℂ) * ((1 - starRingEnd ℂ (ζj : ℂ) * z) * fj) * starRingEnd ℂ fi * φt -
          z * ((1 - (ζi : ℂ) * starRingEnd ℂ z) * starRingEnd ℂ fi) * φt * fj := by ring
    _ = _ := by rw [hterm1, hterm2]

/-- **Cima–Ross–Wogen Matrix Representation Theorem (modified Clark basis form).**
In any $C_B$-real modified Clark basis `b = modifiedClarkBasis u hn a hζ_inj hζ_eq c` of
`innerModelSpace (blaschkeLp u a)`, the matrix `M` of any truncated Toeplitz operator
`truncatedToeplitz (blaschkeLp u a) φ` is complex symmetric and satisfies the rank-at-most-two
diagonal commutator identity `(ζ_i - ζ_j) M_{i,j} = x_i y_j - y_i x_j` for vectors
`x, y : Fin n → ℂ`. -/
theorem exists_commutator_vectors_modifiedClarkBasis (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {ζ : Fin n → Circle}
    (hζ_inj : Function.Injective ζ)
    (hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = (α : ℂ)) (c : Fin n → Circle)
    (hc : ∀ i, (c i : ℂ) ^ 2 = starRingEnd ℂ (ζ i : ℂ) * (α : ℂ))
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    let b := modifiedClarkBasis u hn a hζ_inj hζ_eq c
    let M := LinearMap.toMatrix b.toBasis b.toBasis
      (truncatedToeplitz (blaschkeLp u a) φ).toLinearMap
    M.IsSymm ∧ ∃ x y : Fin n → ℂ, ∀ i j : Fin n,
      ((ζ i : ℂ) - (ζ j : ℂ)) * M i j = x i * y j - y i * x j := by
  intro b M
  let B := blaschkeLp u a
  have hB : IsInnerMultiplier B := isInnerMultiplier_blaschkeLp u a
  have hb_real : IsConjugationRealBasis (modelSpaceConjugation B hB) b :=
    isConjugationRealBasis_modifiedClarkBasis u hn a hζ_inj hζ_eq c hc
  have hSymm : M.IsSymm :=
    isSymm_toMatrix_of_isCSymmetric (isConjugation_modelSpaceConjugation B hB) hb_real
      (isCSymmetric_truncatedToeplitz B hB φ)
  refine ⟨hSymm, ?_⟩
  let γ : Fin n → ℂ := fun k ↦ (c k : ℂ) * ((‖clarkKernel a (ζ k)‖⁻¹ : ℝ) : ℂ)
  let ψ : LinfT := fourierLp (T := 1) ∞ 1 * φ * (1 - (α : ℂ) • star B)
  let oneL2 : L2T := Lp.const 2 μT (1 : ℂ)
  let x : Fin n → ℂ := fun k ↦ -starRingEnd ℂ (γ k)
  let y : Fin n → ℂ := fun k ↦ ⟪oneL2, ψ • ((b k : HardySpace) : L2T)⟫_ℂ
  have hγ_phase (k : Fin n) : (ζ k : ℂ) * γ k = (α : ℂ) * starRingEnd ℂ (γ k) := by
    have hck : (ζ k : ℂ) * (c k : ℂ) = (α : ℂ) * starRingEnd ℂ (c k : ℂ) := by
      calc (ζ k : ℂ) * (c k : ℂ)
          = (ζ k : ℂ) * ((c k : ℂ) ^ 2 * starRingEnd ℂ (c k : ℂ)) := by
              rw [sq, mul_assoc, circle_mul_conj, mul_one]
        _ = ((ζ k : ℂ) * starRingEnd ℂ (ζ k : ℂ)) * (α : ℂ) * starRingEnd ℂ (c k : ℂ) := by
              rw [hc k]; ring
        _ = (α : ℂ) * starRingEnd ℂ (c k : ℂ) := by rw [circle_mul_conj, one_mul]
    dsimp only [γ]
    rw [map_mul, Complex.conj_ofReal, ← mul_assoc, hck, mul_assoc]
  have hbk_ae (k : Fin n) :
      ∀ᵐ t : UnitAddCircle ∂μT,
        toC t ≠ (ζ k : ℂ) ∧
        (((b k : HardySpace) : L2T) t =
          γ k * ((1 - starRingEnd ℂ (α : ℂ) * blaschkeDisk u a (toC t)) /
            (1 - starRingEnd ℂ (ζ k : ℂ) * toC t))) ∧
        (starRingEnd ℂ (((b k : HardySpace) : L2T) t) =
          starRingEnd ℂ (blaschkeDisk u a (toC t)) * toC t * ((b k : HardySpace) : L2T) t) := by
    have hcoe_bk : (b k : HardySpace) = γ k • clarkKernel a (ζ k) := by
      have hnorm_eq : NormedSpace.normalize (clarkKernel a (ζ k)) =
          ((‖clarkKernel a (ζ k)‖⁻¹ : ℝ) : ℂ) • clarkKernel a (ζ k) :=
        (Complex.coe_smul _ _).symm
      dsimp only [b, γ]
      rw [coe_modifiedClarkBasis, hnorm_eq, smul_smul]
    have hCbk : ((modelSpaceConjugation B hB (b k) : HardySpace) : L2T) =
        ((b k : HardySpace) : L2T) := by rw [hb_real k]
    filter_upwards [ae_toC_ne_circle (ζ k), coeFn_clarkKernel_ae u a (ζ k),
      Lp.coeFn_smul (γ k) ((clarkKernel a (ζ k) : HardySpace) : L2T),
      coe_modelSpaceConjugation_ae B hB (b k), coeFn_blaschkeLp u a]
      with t ht_ne hck hsmul hconj hB_ae
    refine ⟨ht_ne, ?_, ?_⟩
    · have hval : (((b k : HardySpace) : L2T) t) =
          ((γ k • (clarkKernel a (ζ k) : HardySpace) : HardySpace) : L2T) t := by rw [hcoe_bk]
      rw [hval, Submodule.coe_smul, hsmul, Pi.smul_apply, smul_eq_mul, hck, hζ_eq k]
    · rw [hCbk, hB_ae] at hconj
      have hBB : starRingEnd ℂ (blaschkeDisk u a (toC t)) * blaschkeDisk u a (toC t) = 1 := by
        rw [Complex.conj_mul', norm_blaschkeDisk_eq_one u a (Circle.norm_coe _),
          Complex.ofReal_one, one_pow]
      have hzz : toC t * starRingEnd ℂ (toC t) = 1 := circle_mul_conj (AddCircle.toCircle t)
      calc starRingEnd ℂ (((b k : HardySpace) : L2T) t)
          = (starRingEnd ℂ (blaschkeDisk u a (toC t)) * blaschkeDisk u a (toC t)) *
              (toC t * starRingEnd ℂ (toC t)) *
              starRingEnd ℂ (((b k : HardySpace) : L2T) t) := by rw [hBB, hzz, one_mul, one_mul]
        _ = starRingEnd ℂ (blaschkeDisk u a (toC t)) * toC t *
              (blaschkeDisk u a (toC t) * starRingEnd ℂ (toC t) *
                starRingEnd ℂ (((b k : HardySpace) : L2T) t)) := by ring
        _ = starRingEnd ℂ (blaschkeDisk u a (toC t)) * toC t *
              ((b k : HardySpace) : L2T) t := by rw [← hconj]
  have hψ_ae : ∀ᵐ t : UnitAddCircle ∂μT,
      ψ t = toC t * φ t * (1 - (α : ℂ) * starRingEnd ℂ (blaschkeDisk u a (toC t))) := by
    dsimp only [ψ]
    filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ 1 * φ) (1 - (α : ℂ) • star B),
      Lp.coeFn_mul (fourierLp (T := 1) ∞ 1) φ, coeFn_fourierLp (T := 1) ∞ 1,
      Lp.coeFn_sub (1 : LinfT) ((α : ℂ) • star B),
      (Lp.coeFn_one : ((1 : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 1),
      Lp.coeFn_smul (α : ℂ) (star B), Lp.coeFn_star B, coeFn_blaschkeLp u a]
      with t hm1 hm2 hf1 hsub hone hsm hst hB_ae
    rw [hm1, Pi.mul_apply, hm2, Pi.mul_apply, hf1, fourier_apply, one_zsmul, hsub, Pi.sub_apply,
      hone, Pi.one_apply, hsm, Pi.smul_apply, smul_eq_mul, hst, Pi.star_apply, Complex.star_def,
      hB_ae]
  refine ⟨x, y, fun i j ↦ ?_⟩
  have hMij : M i j = ⟪((b i : HardySpace) : L2T), φ • ((b j : HardySpace) : L2T)⟫_ℂ := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply,
      ContinuousLinearMap.coe_coe, inner_truncatedToeplitz_right]
  have hint_yi : Integrable (fun t ↦
      ⟪oneL2 t, (ψ • ((b i : HardySpace) : L2T)) t⟫_ℂ) μT :=
    L2.integrable_inner _ _
  have hint_yj : Integrable (fun t ↦
      ⟪oneL2 t, (ψ • ((b j : HardySpace) : L2T)) t⟫_ℂ) μT :=
    L2.integrable_inner _ _
  have hae_eq :
      (fun t ↦ ((ζ i : ℂ) - (ζ j : ℂ)) *
        ⟪((b i : HardySpace) : L2T) t, (φ • ((b j : HardySpace) : L2T)) t⟫_ℂ) =ᵐ[μT]
      (fun t ↦ starRingEnd ℂ (γ j) * ⟪oneL2 t, (ψ • ((b i : HardySpace) : L2T)) t⟫_ℂ -
        starRingEnd ℂ (γ i) * ⟪oneL2 t, (ψ • ((b j : HardySpace) : L2T)) t⟫_ℂ) := by
    filter_upwards [hbk_ae i, hbk_ae j, hψ_ae, Lp.coeFn_const 2 μT (1 : ℂ),
      Lp.coeFn_lpSMul (r := 2) φ ((b j : HardySpace) : L2T),
      Lp.coeFn_lpSMul (r := 2) ψ ((b i : HardySpace) : L2T),
      Lp.coeFn_lpSMul (r := 2) ψ ((b j : HardySpace) : L2T)]
      with t ⟨hti_ne, hbi_form, hbi_conj⟩ ⟨htj_ne, hbj_form, _⟩ hψt hone hφbj hψbi hψbj
    have hzz : toC t * starRingEnd ℂ (toC t) = 1 := circle_mul_conj (AddCircle.toCircle t)
    have hBB : blaschkeDisk u a (toC t) * starRingEnd ℂ (blaschkeDisk u a (toC t)) = 1 := by
      rw [Complex.mul_conj', norm_blaschkeDisk_eq_one u a (Circle.norm_coe _),
        Complex.ofReal_one, one_pow]
    change ((ζ i : ℂ) - (ζ j : ℂ)) * ⟪((b i : HardySpace) : L2T) t,
        (φ • ((b j : HardySpace) : L2T)) t⟫_ℂ =
      starRingEnd ℂ (γ j) * ⟪oneL2 t, (ψ • ((b i : HardySpace) : L2T)) t⟫_ℂ -
        starRingEnd ℂ (γ i) * ⟪oneL2 t, (ψ • ((b j : HardySpace) : L2T)) t⟫_ℂ
    rw [hφbj, hψbi, hψbj, hone, Function.const_apply, Pi.smul_apply', Pi.smul_apply',
      Pi.smul_apply', smul_eq_mul, smul_eq_mul, smul_eq_mul, hψt, RCLike.inner_apply,
      RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, mul_one]
    exact cima_ross_wogen_circle_identity hzz hBB hti_ne htj_ne (hγ_phase j) hbi_form hbj_form
      hbi_conj
  rw [hMij, L2.inner_def, ← integral_const_mul, integral_congr_ae hae_eq,
    integral_sub (hint_yi.const_mul _) (hint_yj.const_mul _),
    integral_const_mul, integral_const_mul, ← L2.inner_def, ← L2.inner_def]
  dsimp only [x, y]
  ring

/-- **Cima–Ross–Wogen Matrix Representation Theorem (operator form for all `n : ℕ`).**
For any finite-Blaschke model space `innerModelSpace (blaschkeLp u a)` and any operator `A`
satisfying `IsTruncatedToeplitz (blaschkeLp u a) A`, there exist a $C_B$-real orthonormal basis
`b`, an injective circle tuple `ζ : Fin n → Circle`, and vectors `x, y : Fin n → ℂ` such that
the matrix `M` of `A` in `b` is symmetric and satisfies
`((ζ i : ℂ) - (ζ j : ℂ)) * M i j = x i * y j - y i * x j` for all `i, j : Fin n`. -/
theorem exists_isConjugationRealBasis_commutator_vectors (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1)
    {A : innerModelSpace (blaschkeLp u a) →L[ℂ] innerModelSpace (blaschkeLp u a)}
    (hA : IsTruncatedToeplitz (blaschkeLp u a) A) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (innerModelSpace (blaschkeLp u a)))
      (ζ : Fin n → Circle) (x y : Fin n → ℂ),
      IsConjugationRealBasis
        (modelSpaceConjugation (blaschkeLp u a) (isInnerMultiplier_blaschkeLp u a)) b ∧
      Function.Injective ζ ∧
      (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).IsSymm ∧
      ∀ i j : Fin n,
        ((ζ i : ℂ) - (ζ j : ℂ)) *
          LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap i j =
          x i * y j - y i * x j := by
  rcases hA with ⟨φ, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨b, hb⟩ := exists_isConjugationRealBasis_blaschkeLp u a
    refine ⟨b, Fin.elim0, Fin.elim0, Fin.elim0, hb, fun i ↦ Fin.elim0 i, ?_,
      fun i ↦ Fin.elim0 i⟩
    ext i
    exact Fin.elim0 i
  · obtain ⟨ζ, hζ_inj, hζ_iff⟩ := exists_injective_circle_preimage_blaschkeDisk hn u a 1
    have hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = ((1 : Circle) : ℂ) := fun i ↦
      (hζ_iff (ζ i : ℂ) (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)).mpr ⟨i, rfl⟩
    have hsq : ∀ i : Fin n,
        ∃ ci : Circle, (ci : ℂ) ^ 2 = starRingEnd ℂ (ζ i : ℂ) * ((1 : Circle) : ℂ) := fun i ↦ by
      obtain ⟨ci, hci⟩ := exists_circle_sq_eq ((ζ i)⁻¹ * 1)
      refine ⟨ci, hci.trans ?_⟩
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
    choose c hc using hsq
    obtain ⟨hSymm, x, y, hcomm⟩ :=
      exists_commutator_vectors_modifiedClarkBasis u hn a hζ_inj hζ_eq c hc φ
    exact ⟨modifiedClarkBasis u hn a hζ_inj hζ_eq c, ζ, x, y,
      isConjugationRealBasis_modifiedClarkBasis u hn a hζ_inj hζ_eq c hc, hζ_inj, hSymm, hcomm⟩

end CimaRossWogen

/-! ### Section 5: Characterization of finite-dimensional inner model spaces -/

section FiniteDimensionalModelSpace

/-- For any symbol `b ∈ L∞(UnitAddCircle)` and `θ₁`, the model space `innerModelSpace b` is
orthogonal to the image `(innerModelSpace θ₁).map (toeplitz b).toLinearMap`. -/
theorem isOrtho_innerModelSpace_map_toeplitz
    (b θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    innerModelSpace b ⟂ (innerModelSpace θ₁).map (toeplitz b).toLinearMap := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro u hu _ ⟨k, _, rfl⟩
  rw [innerModelSpace_def, Submodule.mem_orthogonal] at hu
  exact inner_eq_zero_symm.mp (hu _ ⟨k, rfl⟩)

/-- **Orthogonal product decomposition of model spaces.** For inner multipliers `b` and `θ₁`,
$K_{b \theta_1} = K_b \oplus T_b K_{\theta_1}$. -/
theorem innerModelSpace_mul_eq_sup
    {b θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : IsInnerMultiplier b) (hθ₁ : IsInnerMultiplier θ₁) :
    innerModelSpace (b * θ₁) =
      innerModelSpace b ⊔ (innerModelSpace θ₁).map (toeplitz b).toLinearMap := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro f hf
    let Mb : Submodule ℂ HardySpace := LinearMap.range (toeplitz b).toLinearMap
    have hMb_closed : IsClosed (Mb : Set HardySpace) :=
      isClosed_range_toeplitz_of_isInnerMultiplier hb
    have hcomp : CompleteSpace Mb := hMb_closed.completeSpace_coe
    let u : HardySpace := Mbᗮ.starProjection f
    let v : HardySpace := Mb.starProjection f
    have hu_mem : u ∈ innerModelSpace b := by
      rw [innerModelSpace_def]
      exact Submodule.starProjection_apply_mem Mbᗮ f
    have hv_mem_range : v ∈ Mb := Submodule.starProjection_apply_mem Mb f
    have hf_decomp : v + u = f := Submodule.starProjection_add_starProjection_orthogonal f
    obtain ⟨k, hk⟩ := hv_mem_range
    have hu_mul : u ∈ innerModelSpace (b * θ₁) := by
      rw [mul_comm b θ₁]
      exact innerModelSpace_le_of_mul hθ₁.mem_hardyMultiplierAlgebra hu_mem
    have hv_mul : v ∈ innerModelSpace (b * θ₁) := by
      have hv_eq : v = f - u := eq_sub_of_add_eq hf_decomp
      rw [hv_eq]
      exact Submodule.sub_mem _ hf hu_mul
    have hk_mem : k ∈ innerModelSpace θ₁ := by
      rw [innerModelSpace_def, Submodule.mem_orthogonal]
      rintro _ ⟨h, rfl⟩
      change ⟪toeplitz θ₁ h, k⟫_ℂ = 0
      rw [← inner_toeplitz_apply_eq_of_isInner hb,
        ← toeplitz_mul_analytic hθ₁.mem_hardyMultiplierAlgebra h]
      have hvk : toeplitz b k = v := hk
      rw [hvk]
      have hv_orth : v ∈ (LinearMap.range (toeplitz (b * θ₁)).toLinearMap)ᗮ := by
        rwa [← innerModelSpace_def]
      exact (Submodule.mem_orthogonal _ _).mp hv_orth (toeplitz (b * θ₁) h) ⟨h, rfl⟩
    rw [← hf_decomp, add_comm]
    exact Submodule.add_mem_sup hu_mem ⟨k, hk_mem, hk⟩
  · rw [mul_comm b θ₁]
    exact innerModelSpace_le_of_mul hθ₁.mem_hardyMultiplierAlgebra
  · rintro _ ⟨k, hk, rfl⟩
    rw [innerModelSpace_def, Submodule.mem_orthogonal]
    rintro _ ⟨h, rfl⟩
    change ⟪toeplitz (b * θ₁) h, toeplitz b k⟫_ℂ = 0
    rw [toeplitz_mul_analytic hθ₁.mem_hardyMultiplierAlgebra h,
      inner_toeplitz_apply_eq_of_isInner hb]
    have hk_orth : k ∈ (LinearMap.range (toeplitz θ₁).toLinearMap)ᗮ := by
      rwa [← innerModelSpace_def]
    exact (Submodule.mem_orthogonal _ _).mp hk_orth (toeplitz θ₁ h) ⟨h, rfl⟩

private lemma blaschkeFactorLp_mul_star (w : Metric.ball (0 : ℂ) 1) :
    blaschkeFactorLp w * star (blaschkeFactorLp w) = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (blaschkeFactorLp w) (star (blaschkeFactorLp w)),
    Lp.coeFn_star (blaschkeFactorLp w),
    (Lp.coeFn_one : ((1 : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 1),
    (isInnerMultiplier_blaschkeFactorLp w).ae_norm_eq_one] with t hmul hst hone hn
  rw [hmul, Pi.mul_apply, hst, Pi.star_apply, Complex.star_def, hone, Pi.one_apply,
    Complex.mul_conj', hn, Complex.ofReal_one, one_pow]

private lemma finrank_innerModelSpace_blaschkeFactorLp (w : Metric.ball (0 : ℂ) 1) :
    Module.finrank ℂ (innerModelSpace (blaschkeFactorLp w)) = 1 := by
  let a₀ : Fin 1 → Metric.ball (0 : ℂ) 1 := ![w]
  have heq : blaschkeFactorLp w = blaschkeLp 1 a₀ := by
    rw [blaschkeLp_def, Circle.coe_one, one_smul, finiteBlaschkeLp_def, Fin.prod_univ_one]
    simp [a₀]
  rw [heq, finrank_innerModelSpace_blaschkeLp]

private lemma eq_blaschkeLp_zero_of_innerModelSpace_eq_bot {θ : LinfT}
    (hθ : IsInnerMultiplier θ) (hbot : innerModelSpace θ = ⊥) :
    ∃ u : Circle, θ = blaschkeLp u Fin.elim0 := by
  let M : Submodule ℂ HardySpace := LinearMap.range (toeplitz θ).toLinearMap
  have hM_comp : CompleteSpace M :=
    (isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
  have hM_top : M = ⊤ := by
    have horth : Mᗮ = ⊥ := by rwa [← innerModelSpace_def]
    rw [eq_top_iff]
    intro x _
    have hx : x - M.starProjection x ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal x
    rw [horth, Submodule.mem_bot, sub_eq_zero] at hx
    rw [hx]
    exact Submodule.starProjection_apply_mem M x
  obtain ⟨f, hf⟩ : hardyBasis 0 ∈ M := hM_top.symm ▸ Submodule.mem_top
  let g : HardySpace := toeplitz θ (hardyBasis 0)
  have hg_norm : ‖g‖ = 1 := by
    dsimp only [g]
    rw [norm_toeplitz_apply_eq_of_isInnerMultiplier hθ, hardyBasis.orthonormal.1 0]
  have hf_norm : ‖f‖ = 1 := by
    have h1 : ‖toeplitz θ f‖ = 1 := by
      change ‖(toeplitz θ).toLinearMap f‖ = 1
      rw [hf, hardyBasis.orthonormal.1 0]
    rwa [norm_toeplitz_apply_eq_of_isInnerMultiplier hθ] at h1
  let c₀ : ℂ := ⟪hardyBasis 0, g⟫_ℂ
  let d₀ : ℂ := ⟪hardyBasis 0, f⟫_ℂ
  have hprod : c₀ * d₀ = 1 := by
    have h0_lt : ‖(0 : ℂ)‖ < 1 := by simp
    have hd := diskFunction_toeplitz_apply hθ.mem_hardyMultiplierAlgebra f h0_lt
    have hfeq : toeplitz θ f = hardyBasis 0 := hf
    rw [hfeq, HardySpace.diskFunction_hardyBasis, pow_zero,
      HardySpace.diskFunction_apply_zero, HardySpace.diskFunction_apply_zero,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, ← hardyBasis_repr, ← hardyBasis_repr,
      HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply] at hd
    exact hd.symm
  have hc₀_le : ‖c₀‖ ≤ 1 := by
    calc ‖⟪hardyBasis 0, g⟫_ℂ‖ ≤ ‖hardyBasis 0‖ * ‖g‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hardyBasis.orthonormal.1 0, hg_norm, one_mul]
  have hd₀_le : ‖d₀‖ ≤ 1 := by
    calc ‖⟪hardyBasis 0, f⟫_ℂ‖ ≤ ‖hardyBasis 0‖ * ‖f‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hardyBasis.orthonormal.1 0, hf_norm, one_mul]
  have hc₀_norm : ‖c₀‖ = 1 := by
    have hmul_norm : ‖c₀‖ * ‖d₀‖ = 1 := by rw [← norm_mul, hprod, norm_one]
    nlinarith [norm_nonneg c₀, norm_nonneg d₀]
  have hg_eq : g = c₀ • hardyBasis 0 := by
    have hinner0 : ⟪g - c₀ • hardyBasis 0, g - c₀ • hardyBasis 0⟫_ℂ = 0 := by
      have hgg : ⟪g, g⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hg_norm]; norm_num
      have he0 : ⟪hardyBasis 0, hardyBasis 0⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hardyBasis.orthonormal.1 0]; norm_num
      have hge0 : ⟪g, hardyBasis 0⟫_ℂ = starRingEnd ℂ c₀ := by rw [← inner_conj_symm]
      have hcc : starRingEnd ℂ c₀ * c₀ = 1 := by
        rw [Complex.conj_mul', hc₀_norm, Complex.ofReal_one, one_pow]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, hgg, he0, hge0]
      change (1 : ℂ) - c₀ * starRingEnd ℂ c₀ -
          (starRingEnd ℂ c₀ * c₀ - starRingEnd ℂ c₀ * (c₀ * 1)) = 0
      linear_combination -hcc
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)
  let u : Circle := ⟨c₀, mem_sphere_zero_iff_norm.mpr hc₀_norm⟩
  refine ⟨u, eq_of_eqOn_diskFunction_toeplitz hθ.mem_hardyMultiplierAlgebra
    (isInnerMultiplier_blaschkeLp u Fin.elim0).mem_hardyMultiplierAlgebra fun z hz ↦ ?_⟩
  change g.diskFunction z = (toeplitz (blaschkeLp u Fin.elim0) (hardyBasis 0)).diskFunction z
  rw [hg_eq, HardySpace.diskFunction_smul,
    diskFunction_toeplitz_blaschkeLp u Fin.elim0 (hardyBasis 0) (mem_ball_zero_iff.mp hz),
    blaschkeDisk_zero]

private lemma exists_zero_of_nontrivial_innerModelSpace {θ : LinfT}
    [FiniteDimensional ℂ (innerModelSpace θ)] [Nontrivial (innerModelSpace θ)]
    (hθ : IsInnerMultiplier θ) :
    ∃ w : Metric.ball (0 : ℂ) 1, (toeplitz θ (hardyBasis 0)).diskFunction (w : ℂ) = 0 := by
  let L : Module.End ℂ (innerModelSpace θ) :=
    (innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra).toLinearMap
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue L
  obtain ⟨v, hv_eigvec⟩ := hμ.exists_hasEigenvector
  obtain ⟨hv_mem, hv_ne⟩ := Module.End.hasEigenvector_iff.mp hv_eigvec
  have hv_eq : innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra v = μ • v :=
    Module.End.mem_eigenspace_iff.mp hv_mem
  let g : HardySpace := (v : HardySpace)
  have hg_ne : g ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
  have hg_shift : ContinuousLinearMap.adjoint hardyShift g = μ • g := by
    have hcoe := congrArg (Subtype.val : innerModelSpace θ → HardySpace) hv_eq
    rwa [coe_innerBackwardShift, Submodule.coe_smul] at hcoe
  have hg_repr : ∀ k : ℕ, hardyBasis.repr g k = μ ^ k * hardyBasis.repr g 0 := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih =>
      rw [HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis k,
        ← ContinuousLinearMap.adjoint_inner_right, hg_shift, inner_smul_right,
        ← HilbertBasis.repr_apply_apply, ih, pow_succ']
      ring
  let g₀ : ℂ := hardyBasis.repr g 0
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    apply hg_ne
    apply hardyBasis.repr.injective
    ext k
    have hgk : hardyBasis.repr g k = 0 := by
      rw [hg_repr k, show hardyBasis.repr g 0 = 0 from h0, mul_zero]
    rw [hgk, map_zero, lp.coeFn_zero, Pi.zero_apply]
  have hμ_lt : ‖μ‖ < 1 := by
    by_contra hge
    push Not at hge
    have hsum : Summable (fun k : ℕ ↦ ⟪hardyBasis.repr g k, hardyBasis.repr g k⟫_ℂ) :=
      (lp.hasSum_inner (hardyBasis.repr g) (hardyBasis.repr g)).summable
    have htend := hsum.tendsto_atTop_zero.norm
    rw [norm_zero] at htend
    have hlower : ∀ k : ℕ, ‖g₀‖ ^ 2 ≤ ‖⟪hardyBasis.repr g k, hardyBasis.repr g k⟫_ℂ‖ := by
      intro k
      rw [RCLike.inner_apply, Complex.mul_conj', norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), hg_repr k, norm_mul, norm_pow, mul_pow]
      have h1 : (1 : ℝ) ≤ (‖μ‖ ^ 2) ^ k := one_le_pow₀ (by nlinarith)
      have hpow : (‖μ‖ ^ k) ^ 2 = (‖μ‖ ^ 2) ^ k := by ring
      have hg₀_eq : ‖hardyBasis.repr g 0‖ = ‖g₀‖ := rfl
      rw [hpow, hg₀_eq]
      nlinarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg₀_ne)]
    have hc_pos : 0 < ‖g₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg₀_ne)
    obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hc_pos)).exists
    linarith [hlower k]
  let w : Metric.ball (0 : ℂ) 1 :=
    ⟨starRingEnd ℂ μ, mem_ball_zero_iff.mpr (by rwa [Complex.norm_conj])⟩
  have hg_rk : g = g₀ • HardySpace.reproducingKernel w := by
    apply hardyBasis.repr.injective
    ext k
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      HardySpace.hardyBasis_repr_reproducingKernel, hg_repr k]
    change μ ^ k * g₀ = g₀ * (starRingEnd ℂ (starRingEnd ℂ μ)) ^ k
    rw [starRingEnd_self_apply, mul_comm]
  have hrk_mem : HardySpace.reproducingKernel w ∈ innerModelSpace θ := by
    have hsm := Submodule.smul_mem (innerModelSpace θ) g₀⁻¹ v.2
    rwa [show (v : HardySpace) = g from rfl, hg_rk, smul_smul, inv_mul_cancel₀ hg₀_ne,
      one_smul] at hsm
  refine ⟨w, ?_⟩
  rw [← HardySpace.inner_reproducingKernel w (toeplitz θ (hardyBasis 0))]
  rw [innerModelSpace_def, Submodule.mem_orthogonal] at hrk_mem
  exact inner_eq_zero_symm.mp (hrk_mem (toeplitz θ (hardyBasis 0)) ⟨hardyBasis 0, rfl⟩)

private lemma exists_blaschkeLp_of_finrank_eq :
    ∀ (m : ℕ) {θ : LinfT} [FiniteDimensional ℂ (innerModelSpace θ)],
      IsInnerMultiplier θ → Module.finrank ℂ (innerModelSpace θ) = m →
      ∃ (u : Circle) (a : Fin m → Metric.ball (0 : ℂ) 1), θ = blaschkeLp u a
  | 0, _, _, hθ, hm => by
      obtain ⟨u, hu⟩ :=
        eq_blaschkeLp_zero_of_innerModelSpace_eq_bot hθ (Submodule.finrank_eq_zero.mp hm)
      exact ⟨u, Fin.elim0, hu⟩
  | m + 1, θ, _, hθ, hm => by
      have hpos : 0 < Module.finrank ℂ (innerModelSpace θ) := by omega
      have hnt : Nontrivial (innerModelSpace θ) := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨w, hzero_w⟩ := exists_zero_of_nontrivial_innerModelSpace hθ
      obtain ⟨h, hh, -⟩ :=
        existsUnique_toeplitz_blaschkeFactorLp_eq_of_diskFunction_eq_zero hzero_w
      let b : LinfT := blaschkeFactorLp w
      have hb_inner : IsInnerMultiplier b := isInnerMultiplier_blaschkeFactorLp w
      let θ₁ : LinfT := θ * star b
      have hbθ₁ : b * θ₁ = θ := by
        dsimp only [b, θ₁]
        calc blaschkeFactorLp w * (θ * star (blaschkeFactorLp w))
            = θ * (blaschkeFactorLp w * star (blaschkeFactorLp w)) := by ring
          _ = θ := by rw [blaschkeFactorLp_mul_star w, mul_one]
      have hh_ae : ((h : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] (θ₁ : UnitAddCircle → ℂ) := by
        have h1 : ((toeplitz b h : HardySpace) : L2T) =ᵐ[μT]
            fun t ↦ b t * ((h : L2T) t) := by
          rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hb_inner.mem_hardyMultiplierAlgebra]
          filter_upwards [Lp.multiplicationOperator_ae b (h : L2T)] with t ht
          rw [ht, smul_eq_mul]
        have h2 : ((toeplitz θ (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT]
            (θ : UnitAddCircle → ℂ) :=
          coe_toeplitz_hardyBasis_zero_ae hθ.mem_hardyMultiplierAlgebra
        rw [hh] at h1
        filter_upwards [h1, h2, hb_inner.ae_norm_eq_one, Lp.coeFn_mul θ (star b),
          Lp.coeFn_star b] with t ht1 ht2 hbn hmul hst
        have hbb : starRingEnd ℂ (b t) * b t = 1 := by
          rw [Complex.conj_mul', hbn, Complex.ofReal_one, one_pow]
        have heq_t : b t * ((h : L2T) t) = θ t := ht1.symm.trans ht2
        rw [hmul, Pi.mul_apply, hst, Pi.star_apply, Complex.star_def, ← heq_t]
        linear_combination -((h : L2T) t) * hbb
      have hθ₁_mult : θ₁ ∈ hardyMultiplierAlgebra := by
        rw [mem_hardyMultiplierAlgebra_iff]
        intro k hk
        rw [← fourierCoeff_congr_ae hh_ae]
        exact HardySpace.fourierCoeff_eq_zero h hk
      have hθ₁_inner : IsInnerMultiplier θ₁ := by
        rw [isInnerMultiplier_iff]
        refine ⟨hθ₁_mult, ?_⟩
        filter_upwards [Lp.coeFn_mul θ (star b), Lp.coeFn_star b, hθ.ae_norm_eq_one,
          hb_inner.ae_norm_eq_one] with t hmul hst hθn hbn
        rw [hmul, Pi.mul_apply, hst, Pi.star_apply, norm_mul, norm_star, hθn, hbn, mul_one]
      have hdecomp : innerModelSpace θ =
          innerModelSpace b ⊔ (innerModelSpace θ₁).map (toeplitz b).toLinearMap := by
        rw [← hbθ₁]
        exact innerModelSpace_mul_eq_sup hb_inner hθ₁_inner
      let U : Submodule ℂ HardySpace := innerModelSpace b
      let V : Submodule ℂ HardySpace := (innerModelSpace θ₁).map (toeplitz b).toLinearMap
      have hU_fd : FiniteDimensional ℂ U :=
        Submodule.finiteDimensional_of_le (hdecomp ▸ le_sup_left)
      have hV_fd : FiniteDimensional ℂ V :=
        Submodule.finiteDimensional_of_le (hdecomp ▸ le_sup_right)
      have hUV_inf : U ⊓ V = ⊥ :=
        (isOrtho_innerModelSpace_map_toeplitz b θ₁).disjoint.eq_bot
      have hTb_inj : Function.Injective (toeplitz b).toLinearMap :=
        (isometry_toeplitz_of_isInnerMultiplier hb_inner).injective
      let eV : innerModelSpace θ₁ ≃ₗ[ℂ] V :=
        Submodule.equivMapOfInjective (toeplitz b).toLinearMap hTb_inj (innerModelSpace θ₁)
      have hθ₁_fd : FiniteDimensional ℂ (innerModelSpace θ₁) :=
        Module.Finite.equiv eV.symm
      have hfin_sum := Submodule.finrank_sup_add_finrank_inf_eq U V
      have hsup_eq : Module.finrank ℂ ↥(U ⊔ V) = m + 1 := by rw [← hdecomp, hm]
      have hinf_eq : Module.finrank ℂ ↥(U ⊓ V) = 0 := by rw [hUV_inf, finrank_bot]
      have hU_dim : Module.finrank ℂ U = 1 := finrank_innerModelSpace_blaschkeFactorLp w
      have hV_dim : Module.finrank ℂ (innerModelSpace θ₁) = m := by
        rw [eV.finrank_eq]; omega
      obtain ⟨u, a', hθ₁_eq⟩ := exists_blaschkeLp_of_finrank_eq m hθ₁_inner hV_dim
      have hfin_eq : θ = blaschkeLp u (Fin.cons w a') := by
        rw [← hbθ₁, hθ₁_eq, blaschkeLp_def, blaschkeLp_def, finiteBlaschkeLp_cons,
          mul_smul_comm]
      exact ⟨u, Fin.cons w a', hfin_eq⟩

/-- **Finite-Dimensional Inner Model Space Theorem (Garcia–Mashreghi–Ross Prop. 5.19).**
Every inner multiplier `θ` whose model space `innerModelSpace θ` is finite-dimensional over `ℂ`
is a unimodular-phase finite Blaschke product `blaschkeLp u a` of degree
`Module.finrank ℂ (innerModelSpace θ)`. -/
theorem exists_blaschkeLp_of_finiteDimensional_innerModelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    [FiniteDimensional ℂ (innerModelSpace θ)] :
    ∃ (u : Circle) (a : Fin (Module.finrank ℂ (innerModelSpace θ)) → Metric.ball (0 : ℂ) 1),
      θ = blaschkeLp u a :=
  exists_blaschkeLp_of_finrank_eq (Module.finrank ℂ (innerModelSpace θ)) hθ rfl

/-- An inner multiplier `θ` has a finite-dimensional model space `innerModelSpace θ` if and only
if `θ` is a unimodular-phase finite Blaschke multiplier `blaschkeLp u a`. -/
theorem finiteDimensional_innerModelSpace_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    FiniteDimensional ℂ (innerModelSpace θ) ↔
      ∃ (n : ℕ) (u : Circle) (a : Fin n → Metric.ball (0 : ℂ) 1), θ = blaschkeLp u a := by
  constructor
  · intro _
    obtain ⟨u, a, hθ_eq⟩ := exists_blaschkeLp_of_finiteDimensional_innerModelSpace hθ
    exact ⟨Module.finrank ℂ (innerModelSpace θ), u, a, hθ_eq⟩
  · rintro ⟨n, u, a, rfl⟩
    exact instFiniteDimensionalInnerModelSpaceBlaschkeLp u a

end FiniteDimensionalModelSpace

/-! ### Section 6: Concrete `n = 1` and `n = 2` witnesses -/

section Witnesses

/-- Concrete `n = 1` truncated Toeplitz witness on `K_{b_{1/2}}` (`u = 1`, `a = ![1 / 2]`):
the compressed forward shift `A = truncatedToeplitz (blaschkeLp 1 a) (fourierLp ∞ 1)` satisfies
`⟪k_{1/2}, A k_{1/2}⟫ = 2 / 3`, hence `A ≠ 0`, `IsCSymmetric`, and satisfies the
Cima–Ross–Wogen commutator identity. -/
theorem truncatedToeplitz_one_half_witness :
    let w : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
    let a : Fin 1 → Metric.ball (0 : ℂ) 1 := ![w]
    let B := blaschkeLp 1 a
    let A := truncatedToeplitz B (fourierLp (T := 1) ∞ 1)
    ∃ k : innerModelSpace B,
      ⟪k, A k⟫_ℂ = (2 / 3 : ℂ) ∧
      A ≠ 0 ∧
      IsTruncatedToeplitz B A ∧
      ContinuousLinearMap.IsCSymmetric (modelSpaceConjugation B (isInnerMultiplier_blaschkeLp 1 a))
        A := by
  intro w a B A
  have hk_mem : HardySpace.reproducingKernel w ∈ innerModelSpace B := by
    rw [innerModelSpace_blaschkeLp_eq_takenakaMalmquistSpan 1 a, takenakaMalmquistSpan_def]
    have htm := takenakaMalmquist_zero_index a
    simp only [a, Matrix.cons_val_zero] at htm
    have hnorm_mem : NormedSpace.normalize (HardySpace.reproducingKernel w) ∈
        Submodule.span ℂ (Set.range (takenakaMalmquist ![w])) := by
      rw [← htm]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [HardySpace.normalize_reproducingKernel] at hnorm_mem
    have hpos : (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact Real.sqrt_ne_zero'.mpr (by dsimp [w]; norm_num)
    change HardySpace.reproducingKernel w ∈
      Submodule.span ℂ (Set.range (takenakaMalmquist ![w]))
    have hsm := Submodule.smul_mem _ (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ)⁻¹ hnorm_mem
    rwa [smul_smul, inv_mul_cancel₀ hpos, one_smul] at hsm
  let k : innerModelSpace B := ⟨HardySpace.reproducingKernel w, hk_mem⟩
  have hinner : ⟪k, A k⟫_ℂ = (2 / 3 : ℂ) := by
    dsimp only [A, k]
    rw [inner_truncatedToeplitz_right, ← inner_toeplitz_apply, ← hardyShift_def,
      HardySpace.inner_reproducingKernel, diskFunction_hardyShift _ (mem_ball_zero_iff.mp w.2),
      HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.mp w.2)]
    dsimp only [w]
    simp only [map_div₀, map_one, Complex.conj_ofNat]
    norm_num
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, zero_apply, inner_zero_right] at hinner
    norm_num at hinner
  exact ⟨k, hinner, hAne, isTruncatedToeplitz_truncatedToeplitz B _,
    isCSymmetric_truncatedToeplitz B (isInnerMultiplier_blaschkeLp 1 a) _⟩

/-- Concrete `n = 2` non-self-adjoint truncated Toeplitz witness on $K_{z^2}$ (`u = 1`,
`a = ![0, 0]`, `ζ = ![1, -1]`, `c = ![1, i]`): the compressed shift `A` satisfies `A ≠ 0` and
`A.adjoint ≠ A` (its matrix in `(e₀, e₁)` has off-diagonal entries `1` and `0`), yet in the
$C_B$-real modified Clark basis its matrix `M` is complex symmetric and satisfies the
Cima–Ross–Wogen commutator identity. -/
theorem truncatedToeplitz_two_zero_shift_witness :
    let a : Fin 2 → Metric.ball (0 : ℂ) 1 := ![0, 0]
    let ζ : Fin 2 → Circle := ![1, -1]
    let c : Fin 2 → Circle := ![1, ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩]
    let B := blaschkeLp 1 a
    let A := truncatedToeplitz B (fourierLp (T := 1) ∞ 1)
    ∃ (hζ_inj : Function.Injective ζ)
      (hζ_eq : ∀ i, blaschkeDisk 1 a (ζ i : ℂ) = ((1 : Circle) : ℂ)),
      let b := modifiedClarkBasis 1 (by omega) a hζ_inj hζ_eq c
      let M := LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
      (∀ i, (c i : ℂ) ^ 2 = starRingEnd ℂ (ζ i : ℂ) * ((1 : Circle) : ℂ)) ∧
      A ≠ 0 ∧ A.adjoint ≠ A ∧
      IsConjugationRealBasis (modelSpaceConjugation B (isInnerMultiplier_blaschkeLp 1 a)) b ∧
      M.IsSymm ∧
      ∃ x y : Fin 2 → ℂ, ∀ i j : Fin 2,
        ((ζ i : ℂ) - (ζ j : ℂ)) * M i j = x i * y j - y i * x j := by
  intro a ζ c B A
  have hB_eq : B = fourierLp (T := 1) ∞ 2 := by
    apply Lp.ext
    filter_upwards [coeFn_blaschkeLp 1 a, coeFn_fourierLp (T := 1) ∞ 2] with t h1 h2
    rw [h1, h2, blaschkeDisk_def, finiteBlaschkeDisk_def, Fin.prod_univ_two,
      show (2 : ℤ) = 1 + 1 from rfl, fourier_add, fourier_apply, one_zsmul]
    simp [a, blaschkeFactorDisk_zero]
  have he0_mem : hardyBasis 0 ∈ innerModelSpace B := by
    rw [hB_eq, innerModelSpace_def, Submodule.mem_orthogonal]
    rintro _ ⟨h, rfl⟩
    change ⟪toeplitz (fourierLp (T := 1) ∞ ((2 : ℕ) : ℤ)) h, hardyBasis 0⟫_ℂ = 0
    rw [← hardyShift_pow 2, pow_two, mul_apply_eq_comp,
      inner_eq_zero_symm, ← HilbertBasis.repr_apply_apply, hardyShift_def,
      hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
    exact HardySpace.fourierCoeff_eq_zero _ (by norm_num)
  have he1_mem : hardyBasis 1 ∈ innerModelSpace B := by
    have hshift_inner (x y : HardySpace) : ⟪hardyShift x, hardyShift y⟫_ℂ = ⟪x, y⟫_ℂ :=
      (LinearMap.norm_map_iff_inner_map_map hardyShift.toLinearMap).mp norm_hardyShift_apply x y
    rw [hB_eq, innerModelSpace_def, Submodule.mem_orthogonal]
    rintro _ ⟨h, rfl⟩
    change ⟪toeplitz (fourierLp (T := 1) ∞ ((2 : ℕ) : ℤ)) h, hardyBasis 1⟫_ℂ = 0
    rw [← hardyShift_pow 2, pow_two, mul_apply_eq_comp, ← hardyShift_hardyBasis 0,
      hshift_inner, inner_eq_zero_symm, ← HilbertBasis.repr_apply_apply, hardyShift_def,
      hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
    exact HardySpace.fourierCoeff_eq_zero _ (by norm_num)
  let e₀ : innerModelSpace B := ⟨hardyBasis 0, he0_mem⟩
  let e₁ : innerModelSpace B := ⟨hardyBasis 1, he1_mem⟩
  have h10 : ⟪e₁, A e₀⟫_ℂ = 1 := by
    dsimp only [A, e₀, e₁]
    rw [inner_truncatedToeplitz_right, ← inner_toeplitz_apply,
      toeplitz_fourierLp_one_hardyBasis, inner_self_eq_norm_sq_to_K, hardyBasis.orthonormal.1 1]
    norm_num
  have h01 : ⟪e₀, A e₁⟫_ℂ = 0 := by
    dsimp only [A, e₀, e₁]
    rw [inner_truncatedToeplitz_right, ← inner_toeplitz_apply,
      toeplitz_fourierLp_one_hardyBasis]
    exact (orthonormal_iff_ite.mp hardyBasis.orthonormal 0 2).trans (by simp)
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, zero_apply, inner_zero_right] at h10
    exact zero_ne_one h10
  have hAadj_ne : A.adjoint ≠ A := by
    intro hself
    have hadj : ⟪e₁, A.adjoint e₀⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, h01, map_zero]
    rw [hself, h10] at hadj
    exact one_ne_zero hadj
  have hζ_inj : Function.Injective ζ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (Circle.neg_ne_self 1).symm
    · exact absurd hij (Circle.neg_ne_self 1)
    · rfl
  have hζ_eq : ∀ i, blaschkeDisk 1 a (ζ i : ℂ) = ((1 : Circle) : ℂ) := fun i ↦ by
    fin_cases i <;> · rw [blaschkeDisk_def, finiteBlaschkeDisk_def, Fin.prod_univ_two]; simp [a, ζ]
  have hc : ∀ i, (c i : ℂ) ^ 2 = starRingEnd ℂ (ζ i : ℂ) * ((1 : Circle) : ℂ) := fun i ↦ by
    fin_cases i <;> simp [c, ζ]
  obtain ⟨hSymm, x, y, hcomm⟩ :=
    exists_commutator_vectors_modifiedClarkBasis 1 (by omega) a hζ_inj hζ_eq c hc
      (fourierLp (T := 1) ∞ 1)
  exact ⟨hζ_inj, hζ_eq, hc, hAne, hAadj_ne,
    isConjugationRealBasis_modifiedClarkBasis 1 (by omega) a hζ_inj hζ_eq c hc,
    hSymm, x, y, hcomm⟩

end Witnesses

end ModelSpace
