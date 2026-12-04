module

public import PaperLib.Analysis.Elasticity.IncompressibleKinematics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Three-Dimensional Compressible Neo-Hookean Hyperelasticity

Three-dimensional isotropic compressible neo-Hookean hyperelasticity on `Matrix (Fin 3) (Fin 3) ℝ`
equipped with the Frobenius inner product (`Matrix.Norms.Frobenius`), building on
`PaperLib.Analysis.Elasticity.IncompressibleKinematics`:

1. **Stored energy density (`Elasticity.compressibleNeoHookeanEnergy`)**:
   $W(F) = \frac{\mu}{2}\bigl((\det F)^{-2/3}\,\mathrm{tr}(F^{\mathsf{T}} F) - 3\bigr)
   + \frac{\chi}{2}(\det F - 1)^2$
   with reference stress-free normalization $W(I) = 0$, parameter scaling and additivity,
   reduction to isochoric neo-Hookean energy on volume-preserving deformations, and proper
   orthogonal frame indifference $W(Q F) = W(F)$ for $Q \in \mathrm{SO}(3)$.
2. **Trace-determinant Hadamard–AM-GM inequality and energy nonnegativity**:
   the 3D Hadamard inequality $(\det F)^2 \le \prod_{i=0}^2 \|r_i\|_2^2$ via the scalar triple
   product $r_0 \cdot (r_1 \times r_2)$ and Lagrange's cross-product identity, 3-term AM-GM
   $(\det F)^2 \le \bigl(\frac{1}{3}\mathrm{tr}(F^{\mathsf{T}} F)\bigr)^3$, the fractional
   trace bound $3(\det F)^{2/3} \le \mathrm{tr}(F^{\mathsf{T}} F)$ for $\det F > 0$, unconditional
   stored-energy nonnegativity $W(F) \ge 0$ for $\mu, \chi \ge 0$ and $\det F > 0$, and exact
   characterization of zero-energy states $W(F) = 0 \iff F^{\mathsf{T}} F = I \wedge \det F = 1$
   for $\mu, \chi > 0$ and $\det F > 0$.
3. **First Piola–Kirchhoff stress tensor (`Elasticity.compressibleNeoHookeanPK1`)**:
   $P(F) = \mu (\det F)^{-2/3} F - \frac{\mu}{3}(\det F)^{-2/3}\mathrm{tr}(F^{\mathsf{T}} F)
   F^{-\mathsf{T}} + \chi \det F (\det F - 1) F^{-\mathsf{T}}$
   with $P(I) = 0$, left $\mathrm{SO}(3)$ equivariance $P(Q F) = Q P(F)$, and uniqueness of
   stress-free configurations up to $\mathrm{SO}(3)$.
4. **First variation and Fréchet derivative**:
   directional derivative of $s \mapsto \mathrm{tr}((F + s H)^{\mathsf{T}}(F + s H))$ at $s = 0$,
   adjugate-trace Frobenius pairing $\mathrm{tr}(\mathrm{adj}(F) H) =
   \det F \, \langle F^{-\mathsf{T}}, H \rangle_{\mathrm{F}}$, directional derivative
   `Elasticity.hasDerivAt_compressibleNeoHookeanEnergy`, and full Fréchet derivative
   `Elasticity.hasFDerivAt_compressibleNeoHookeanEnergy` via `InnerProductSpace.toDual`.
5. **Non-vacuity and sharpness witnesses**:
   non-identity uniaxial stretch $\mathrm{diag}(2, 1, 1)$ with positive energy, nonzero stress,
   and Fréchet differentiability; volume-preserving shear evaluation; orthogonal reflection
   $\mathrm{diag}(-1, 1, 1) \in \mathrm{O}(3) \setminus \mathrm{SO}(3)$ showing failure of
   nonnegativity without $\det F > 0$ and failure of invariance under improper rotations; and
   singular deformation $\mathrm{diag}(0, 1, 1)$ showing failure of differentiability at
   $\det F = 0$.

## Main declarations

- `Elasticity.compressibleNeoHookeanEnergy`, `Elasticity.compressibleNeoHookeanEnergy_def`,
  `Elasticity.compressibleNeoHookeanEnergy_one`,
  `Elasticity.compressibleNeoHookeanEnergy_smul_params`,
  `Elasticity.compressibleNeoHookeanEnergy_add_params`,
  `Elasticity.compressibleNeoHookeanEnergy_of_isVolumePreserving`,
  `Elasticity.compressibleNeoHookeanEnergy_orthogonal_invariant`,
  `Elasticity.compressibleNeoHookeanEnergy_specialOrthogonalGroup_invariant`.
- `Elasticity.sq_det_le_cube_trace_transpose_mul_div_three`,
  `Elasticity.three_mul_det_rpow_two_thirds_le_trace_transpose_mul`,
  `Elasticity.compressibleNeoHookeanEnergy_nonneg`,
  `Elasticity.compressibleNeoHookeanEnergy_eq_zero_of_isOrthogonal`,
  `Elasticity.compressibleNeoHookeanEnergy_eq_zero_iff_of_pos`.
- `Elasticity.compressibleNeoHookeanPK1`, `Elasticity.compressibleNeoHookeanPK1_def`,
  `Elasticity.compressibleNeoHookeanPK1_one`, `Elasticity.compressibleNeoHookeanPK1_smul_params`,
  `Elasticity.compressibleNeoHookeanPK1_orthogonal_equivariant`,
  `Elasticity.compressibleNeoHookeanPK1_specialOrthogonalGroup_equivariant`,
  `Elasticity.frobenius_inner_compressibleNeoHookeanPK1_self`,
  `Elasticity.compressibleNeoHookeanPK1_eq_zero_iff_of_pos`.
- `Elasticity.hasDerivAt_trace_transpose_mul_self`,
  `Elasticity.trace_adjugate_mul_eq_det_frobenius_inner`,
  `Elasticity.hasDerivAt_compressibleNeoHookeanEnergy`,
  `Elasticity.hasFDerivAt_compressibleNeoHookeanEnergy`.
- Witnesses: `Elasticity.diagonal_two_one_one_energy_pos`,
  `Elasticity.diagonal_two_one_one_pk1_ne_zero`,
  `Elasticity.diagonal_two_one_one_hasFDerivAt`,
  `Elasticity.shearDeformation_compressibleNeoHookeanEnergy`,
  `Elasticity.reflection_orthogonal_witness`,
  `Elasticity.singular_diagonal_not_differentiableAt`.
-/

@[expose] public section

section PreFDeriv

open Filter Matrix
open scoped Matrix.Norms.Frobenius

private noncomputable def preEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change |M i j| ≤ 1 * ‖M‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact norm_apply_le_frobenius_norm M i j)

private lemma pre_differentiable_entry (i j : Fin 3) :
    Differentiable ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) :=
  fun x ↦ ((preEntryCLM i j).differentiable x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma pre_differentiable_det_fin3 :
    Differentiable ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.det) := by
  have hfun :
      (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.det) =
        fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
          M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 +
            M 0 2 * M 1 0 * M 2 1 - M 0 0 * M 1 2 * M 2 1 -
            M 0 1 * M 1 0 * M 2 2 - M 0 2 * M 1 1 * M 2 0 := by
    funext M
    rw [det_fin_three]
    ring
  rw [hfun]
  have e := pre_differentiable_entry
  have t1 := ((e 0 0).fun_mul (e 1 1)).fun_mul (e 2 2)
  have t2 := ((e 0 1).fun_mul (e 1 2)).fun_mul (e 2 0)
  have t3 := ((e 0 2).fun_mul (e 1 0)).fun_mul (e 2 1)
  have t4 := ((e 0 0).fun_mul (e 1 2)).fun_mul (e 2 1)
  have t5 := ((e 0 1).fun_mul (e 1 0)).fun_mul (e 2 2)
  have t6 := ((e 0 2).fun_mul (e 1 1)).fun_mul (e 2 0)
  exact ((((t1.fun_add t2).fun_add t3).fun_sub t4).fun_sub t5).fun_sub t6

private lemma pre_differentiable_trace_transpose_mul_self :
    Differentiable ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (Mᵀ * M).trace) := by
  have hfun :
      (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (Mᵀ * M).trace) =
        fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, M j i * M j i := by
    funext M
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [hfun]
  exact Differentiable.fun_sum fun i _ ↦
    Differentiable.fun_sum fun j _ ↦
      (pre_differentiable_entry j i).fun_mul (pre_differentiable_entry j i)

private lemma pre_exists_linear_isLittleO
    (μ χ : ℝ) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (hf_eq : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      f M = (μ / 2) * (M.det ^ (-(2 / 3 : ℝ)) * (Mᵀ * M).trace - 3) +
        (χ / 2) * (M.det - 1) ^ 2)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ → ℝ,
      ((fun x' : Matrix (Fin 3) (Fin 3) ℝ ↦ f x' - f F - L (x' - F)) =o[nhds F]
        (fun x' ↦ x' - F)) ∧
      ∀ H : Matrix (Fin 3) (Fin 3) ℝ, ∀ ε > 0, ∃ δ > 0, ∀ ⦃s : ℝ⦄, s ≠ 0 → |s| < δ →
        |s⁻¹ * (f (Matrix.of fun i j ↦ F i j + s * H i j) - f F) - L H| < ε := by
  have hdet : DifferentiableAt ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.det) F :=
    pre_differentiable_det_fin3 F
  have hrpow : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ))) F.det :=
    (Real.hasDerivAt_rpow_const (Or.inl hF.ne')).differentiableAt
  have hdet_rpow :
      DifferentiableAt ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.det ^ (-(2 / 3 : ℝ))) F :=
    hrpow.comp F hdet
  have htr :
      DifferentiableAt ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (Mᵀ * M).trace) F :=
    pre_differentiable_trace_transpose_mul_self F
  have hiso :
      DifferentiableAt ℝ
        (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
          (μ / 2) * (M.det ^ (-(2 / 3 : ℝ)) * (Mᵀ * M).trace - 3)) F :=
    ((hdet_rpow.mul htr).sub_const 3).const_mul (μ / 2)
  have hvol :
      DifferentiableAt ℝ
        (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (χ / 2) * (M.det - 1) ^ 2) F :=
    ((hdet.sub_const 1).pow 2).const_mul (χ / 2)
  have hd : DifferentiableAt ℝ f F := by
    have hfun :
        f = fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
          (μ / 2) * (M.det ^ (-(2 / 3 : ℝ)) * (Mᵀ * M).trace - 3) +
            (χ / 2) * (M.det - 1) ^ 2 := funext hf_eq
    rw [hfun]
    exact hiso.add hvol
  obtain ⟨L_clm, hL_clm⟩ := hd
  refine ⟨fun H ↦ L_clm H, hL_clm.isLittleO, fun H ↦ ?_⟩
  have hF0 : F + (0 : ℝ) • H = F := by simp
  have hcomp := (hF0 ▸ hL_clm).comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add F)
  have hfun_eq :
      (fun s : ℝ ↦ f (F + s • H)) =
        fun s : ℝ ↦ f (Matrix.of fun i j ↦ F i j + s * H i j) := by
    funext s
    congr 1
  dsimp only [Function.comp_def] at hcomp
  rw [hfun_eq, one_smul] at hcomp
  have hF0' : (Matrix.of fun i j ↦ F i j + (0 : ℝ) * H i j) = F := by
    ext i j
    simp
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcomp.tendsto_slope_zero ε hε
  refine ⟨δ, hδ, fun s hs0 hsd ↦ ?_⟩
  have h := hs hs0 (by simpa only [Real.dist_eq, sub_zero] using hsd)
  simp only [zero_add, smul_eq_mul, hF0', Real.dist_eq] at h
  exact h

end PreFDeriv

namespace Matrix.Norms.Frobenius

/-- Prioritize the Frobenius additive-group instance over `Matrix.addCommGroup` when
`Matrix.Norms.Frobenius` is opened. -/
noncomputable scoped instance (priority := 1100) instFrobeniusAddCommGroup
    {α m n : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α] :
    AddCommGroup (Matrix m n α) :=
  Matrix.frobeniusSeminormedAddCommGroup.toAddCommGroup

/-- Prioritize the Frobenius topological-space instance over `instTopologicalSpaceMatrix` when
`Matrix.Norms.Frobenius` is opened. -/
noncomputable scoped instance (priority := 1100) instFrobeniusTopologicalSpace
    {α m n : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α] :
    TopologicalSpace (Matrix m n α) :=
  Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Prioritize the Frobenius scalar-multiplication instance over `Matrix.module` when
`Matrix.Norms.Frobenius` is opened so `HasFDerivAt` and `InnerProductSpace.toDual` share the same
`Module` instance. -/
noncomputable scoped instance (priority := 1100) instFrobeniusModule
    {R α m n : Type*} [RCLike R] [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] [InnerProductSpace R α] :
    Module R (Matrix m n α) :=
  let _ : SeminormedAddCommGroup (Matrix m n α) := Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusInnerProductSpace.toModule

end Matrix.Norms.Frobenius

namespace Elasticity

open Filter Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

private lemma frobenius_smul_apply (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (c • M) i j = c * M i j :=
  rfl

private lemma frobenius_zero_smul (A : Matrix (Fin 3) (Fin 3) ℝ) : (0 : ℝ) • A = 0 := by
  ext i j
  simp

private lemma transpose_mul_self_eq_one_of_mul_transpose_self_eq_one
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hdet : A.det = 1) :
    Aᵀ * A = 1 := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr (by linarith)
  have hinv : A⁻¹ = Aᵀ := by
    calc A⁻¹ = A⁻¹ * (A * Aᵀ) := by rw [hA, Matrix.mul_one]
      _ = (A⁻¹ * A) * Aᵀ := (Matrix.mul_assoc A⁻¹ A Aᵀ).symm
      _ = Aᵀ := by rw [nonsing_inv_mul A hU, Matrix.one_mul]
  rw [← hinv, nonsing_inv_mul A hU]

/-! ### 1. Compressible Neo-Hookean Stored Energy Density -/

section StoredEnergy

/-- Three-dimensional isotropic compressible neo-Hookean stored energy density
$W(F) = \frac{\mu}{2}\bigl((\det F)^{-2/3}\,\mathrm{tr}(F^{\mathsf{T}} F) - 3\bigr)
+ \frac{\chi}{2}(\det F - 1)^2$
with shear modulus $\mu$ and bulk modulus $\chi$. -/
noncomputable def compressibleNeoHookeanEnergy
    (μ χ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (μ / 2) * (F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace - 3) + (χ / 2) * (F.det - 1) ^ 2

/-- Definitional unfolding of `Elasticity.compressibleNeoHookeanEnergy`. -/
theorem compressibleNeoHookeanEnergy_def (μ χ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    compressibleNeoHookeanEnergy μ χ F =
      (μ / 2) * (F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace - 3) + (χ / 2) * (F.det - 1) ^ 2 :=
  rfl

/-- Reference configuration normalization: `compressibleNeoHookeanEnergy μ χ 1 = 0`. -/
@[simp, grind =]
theorem compressibleNeoHookeanEnergy_one (μ χ : ℝ) :
    compressibleNeoHookeanEnergy μ χ 1 = 0 := by
  simp [compressibleNeoHookeanEnergy_def]

/-- Scaling both constitutive moduli `(μ, χ)` by `c` scales `compressibleNeoHookeanEnergy`
by `c`. -/
theorem compressibleNeoHookeanEnergy_smul_params
    (c μ χ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    compressibleNeoHookeanEnergy (c * μ) (c * χ) F =
      c * compressibleNeoHookeanEnergy μ χ F := by
  simp only [compressibleNeoHookeanEnergy_def]
  ring

/-- Additivity of `compressibleNeoHookeanEnergy` in the constitutive moduli `(μ, χ)`. -/
theorem compressibleNeoHookeanEnergy_add_params
    (μ₁ μ₂ χ₁ χ₂ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    compressibleNeoHookeanEnergy (μ₁ + μ₂) (χ₁ + χ₂) F =
      compressibleNeoHookeanEnergy μ₁ χ₁ F + compressibleNeoHookeanEnergy μ₂ χ₂ F := by
  simp only [compressibleNeoHookeanEnergy_def]
  ring

/-- On a volume-preserving deformation gradient `F` (`F.det = 1`), the volumetric penalty term
vanishes and `compressibleNeoHookeanEnergy μ χ F` reduces to the incompressible neo-Hookean
energy shifted by its reference value. -/
theorem compressibleNeoHookeanEnergy_of_isVolumePreserving
    (μ χ : ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsVolumePreserving F) :
    compressibleNeoHookeanEnergy μ χ F = μ * neoHookeanEnergy F - (3 / 2 : ℝ) * μ := by
  rw [compressibleNeoHookeanEnergy_def, isVolumePreserving_iff.mp hF, Real.one_rpow,
    neoHookeanEnergy_eq_half_trace_rightCauchyGreen, Matrix.rightCauchyGreen_def]
  ring

/-- **Frame indifference (objectivity)** of the compressible neo-Hookean stored energy under proper
orthogonal observer transformations: if `Qᵀ * Q = 1` and `Q.det = 1`, then
`compressibleNeoHookeanEnergy μ χ (Q * F) = compressibleNeoHookeanEnergy μ χ F`. -/
theorem compressibleNeoHookeanEnergy_orthogonal_invariant (μ χ : ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (hdet : Q.det = 1)
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    compressibleNeoHookeanEnergy μ χ (Q * F) = compressibleNeoHookeanEnergy μ χ F := by
  have hC : (Q * F)ᵀ * (Q * F) = Fᵀ * F := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q F, hQ, Matrix.one_mul]
  have hJ : (Q * F).det = F.det := by
    rw [det_mul, hdet, one_mul]
  rw [compressibleNeoHookeanEnergy_def, compressibleNeoHookeanEnergy_def, hC, hJ]

/-- Frame indifference of `compressibleNeoHookeanEnergy` for `Q ∈ Matrix.specialOrthogonalGroup`. -/
theorem compressibleNeoHookeanEnergy_specialOrthogonalGroup_invariant (μ χ : ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    compressibleNeoHookeanEnergy μ χ (Q * F) = compressibleNeoHookeanEnergy μ χ F := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hQ
  exact compressibleNeoHookeanEnergy_orthogonal_invariant μ χ hQ.1 hQ.2 F

end StoredEnergy

/-! ### 2. 3D Hadamard–AM-GM Trace-Determinant Inequality and Nonnegativity -/

section HadamardAMGM

private lemma det_fin_three_eq_dotProduct_crossProduct (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F.det = F 0 ⬝ᵥ (F 1 ⨯₃ F 2) := by
  rw [det_fin_three]
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma det_fin_three_eq_dotProduct_crossProduct_cyclic1 (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F.det = F 1 ⬝ᵥ (F 2 ⨯₃ F 0) := by
  rw [det_fin_three]
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma det_fin_three_eq_dotProduct_crossProduct_cyclic2 (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F.det = F 2 ⬝ᵥ (F 0 ⨯₃ F 1) := by
  rw [det_fin_three]
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma dotProduct_crossProduct_self_add_sq (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) + (u ⬝ᵥ v) ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma dotProduct_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u := by
  simp only [dotProduct, Fin.sum_univ_three, ← sq]
  positivity

private lemma sq_dotProduct_le_dotProduct_mul (u v : Fin 3 → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have hlag := dotProduct_crossProduct_self_add_sq u v
  have hcross := dotProduct_self_nonneg (u ⨯₃ v)
  linarith

private lemma sq_dotProduct_crossProduct_le (r₀ r₁ r₂ : Fin 3 → ℝ) :
    (r₀ ⬝ᵥ (r₁ ⨯₃ r₂)) ^ 2 ≤
      (r₀ ⬝ᵥ r₀) * ((r₁ ⬝ᵥ r₁) * (r₂ ⬝ᵥ r₂) - (r₁ ⬝ᵥ r₂) ^ 2) := by
  have hcs := sq_dotProduct_le_dotProduct_mul r₀ (r₁ ⨯₃ r₂)
  have hlag := dotProduct_crossProduct_self_add_sq r₁ r₂
  have heq : (r₁ ⨯₃ r₂) ⬝ᵥ (r₁ ⨯₃ r₂) = (r₁ ⬝ᵥ r₁) * (r₂ ⬝ᵥ r₂) - (r₁ ⬝ᵥ r₂) ^ 2 := by
    linarith
  rwa [heq] at hcs

private lemma sq_det_le_prod_row_dotProduct (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F.det ^ 2 ≤ (F 0 ⬝ᵥ F 0) * (F 1 ⬝ᵥ F 1) * (F 2 ⬝ᵥ F 2) := by
  rw [det_fin_three_eq_dotProduct_crossProduct]
  have h1 := sq_dotProduct_crossProduct_le (F 0) (F 1) (F 2)
  have hr₀ := dotProduct_self_nonneg (F 0)
  have hsub : (F 1 ⬝ᵥ F 1) * (F 2 ⬝ᵥ F 2) - (F 1 ⬝ᵥ F 2) ^ 2 ≤
      (F 1 ⬝ᵥ F 1) * (F 2 ⬝ᵥ F 2) := by
    linarith [sq_nonneg (F 1 ⬝ᵥ F 2)]
  have h2 := mul_le_mul_of_nonneg_left hsub hr₀
  linarith

private lemma trace_transpose_mul_eq_sum_row_dotProduct (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (Fᵀ * F).trace = (F 0 ⬝ᵥ F 0) + (F 1 ⬝ᵥ F 1) + (F 2 ⬝ᵥ F 2) := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, dotProduct, Fin.sum_univ_three]
  ring

private lemma amgm_three_identity (a b c : ℝ) :
    2 * ((a + b + c) ^ 3 - 27 * (a * b * c)) =
      (a + b + 7 * c) * (a - b) ^ 2 + (7 * a + b + c) * (b - c) ^ 2 +
        (a + 7 * b + c) * (c - a) ^ 2 := by
  ring

private lemma mul_three_le_add_div_three_cube {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  have hid := amgm_three_identity a b c
  have hpos :
      0 ≤ (a + b + 7 * c) * (a - b) ^ 2 + (7 * a + b + c) * (b - c) ^ 2 +
        (a + 7 * b + c) * (c - a) ^ 2 := by
    positivity
  linarith

/-- **3D trace-determinant Hadamard–AM-GM inequality**: for every `3 × 3` real matrix `F`,
`F.det ^ 2 ≤ ((Fᵀ * F).trace / 3) ^ 3`. -/
theorem sq_det_le_cube_trace_transpose_mul_div_three (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F.det ^ 2 ≤ ((Fᵀ * F).trace / 3) ^ 3 := by
  rw [trace_transpose_mul_eq_sum_row_dotProduct]
  exact (sq_det_le_prod_row_dotProduct F).trans
    (mul_three_le_add_div_three_cube
      (dotProduct_self_nonneg (F 0))
      (dotProduct_self_nonneg (F 1))
      (dotProduct_self_nonneg (F 2)))

/-- **Fractional trace-determinant bound**: for every `3 × 3` real matrix `F` with `0 < F.det`,
`3 * F.det ^ (2 / 3 : ℝ) ≤ (Fᵀ * F).trace`. -/
theorem three_mul_det_rpow_two_thirds_le_trace_transpose_mul
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    3 * F.det ^ (2 / 3 : ℝ) ≤ (Fᵀ * F).trace := by
  have hsq : F.det ^ 2 ≤ ((Fᵀ * F).trace / 3) ^ 3 :=
    sq_det_le_cube_trace_transpose_mul_div_three F
  have htr : 0 ≤ (Fᵀ * F).trace / 3 := by
    rw [trace_transpose_mul_eq_sum_row_dotProduct]
    have h0 := dotProduct_self_nonneg (F 0)
    have h1 := dotProduct_self_nonneg (F 1)
    have h2 := dotProduct_self_nonneg (F 2)
    linarith
  have hrpow := Real.rpow_le_rpow (sq_nonneg F.det) hsq (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hlhs : (F.det ^ 2) ^ (1 / 3 : ℝ) = F.det ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast F.det 2, ← Real.rpow_mul hF.le]
    norm_num
  have hrhs : (((Fᵀ * F).trace / 3) ^ 3) ^ (1 / 3 : ℝ) = (Fᵀ * F).trace / 3 := by
    rw [← Real.rpow_natCast ((Fᵀ * F).trace / 3) 3, ← Real.rpow_mul htr]
    norm_num
  rw [hlhs, hrhs] at hrpow
  linarith

/-- **Nonnegativity** of the compressible neo-Hookean stored energy: for nonnegative moduli
`0 ≤ μ` and `0 ≤ χ` and any orientation-preserving deformation gradient `0 < F.det`,
`0 ≤ compressibleNeoHookeanEnergy μ χ F`. -/
theorem compressibleNeoHookeanEnergy_nonneg
    (μ χ : ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ} (hμ : 0 ≤ μ) (hχ : 0 ≤ χ) (hF : 0 < F.det) :
    0 ≤ compressibleNeoHookeanEnergy μ χ F := by
  have htr := three_mul_det_rpow_two_thirds_le_trace_transpose_mul hF
  have hpow_pos : 0 < F.det ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hF _
  have hmul := mul_le_mul_of_nonneg_left htr hpow_pos.le
  have hcancel : F.det ^ (-(2 / 3 : ℝ)) * (3 * F.det ^ (2 / 3 : ℝ)) = 3 := by
    calc F.det ^ (-(2 / 3 : ℝ)) * (3 * F.det ^ (2 / 3 : ℝ))
        = 3 * (F.det ^ (-(2 / 3 : ℝ)) * F.det ^ (2 / 3 : ℝ)) := by ring
      _ = 3 * F.det ^ (-(2 / 3 : ℝ) + (2 / 3 : ℝ)) := by rw [← Real.rpow_add hF]
      _ = 3 := by norm_num
  have hiso : 0 ≤ F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace - 3 := by linarith
  rw [compressibleNeoHookeanEnergy_def]
  have hterm1 : 0 ≤ (μ / 2) * (F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace - 3) :=
    mul_nonneg (by linarith) hiso
  have hterm2 : 0 ≤ (χ / 2) * (F.det - 1) ^ 2 := by positivity
  exact add_nonneg hterm1 hterm2

/-- Every proper orthogonal deformation gradient (`Qᵀ * Q = 1` and `Q.det = 1`) has zero
compressible neo-Hookean stored energy. -/
theorem compressibleNeoHookeanEnergy_eq_zero_of_isOrthogonal (μ χ : ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (hdet : Q.det = 1) :
    compressibleNeoHookeanEnergy μ χ Q = 0 := by
  simp [compressibleNeoHookeanEnergy_def, hQ, hdet]

private lemma eq_one_of_add_eq_three_of_one_le_mul {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 3) (hprod : 1 ≤ a * b * c) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  have hid := amgm_three_identity a b c
  have hle :
      (a + b + 7 * c) * (a - b) ^ 2 + (7 * a + b + c) * (b - c) ^ 2 +
        (a + 7 * b + c) * (c - a) ^ 2 ≤ 0 := by
    rw [← hid, hsum]
    linarith
  have ht1 : 0 ≤ (a + b + 7 * c) * (a - b) ^ 2 := by positivity
  have ht2 : 0 ≤ (7 * a + b + c) * (b - c) ^ 2 := by positivity
  have ht3 : 0 ≤ (a + 7 * b + c) * (c - a) ^ 2 := by positivity
  have hz1 : (a + b + 7 * c) * (a - b) ^ 2 = 0 := by linarith
  have hz2 : (7 * a + b + c) * (b - c) ^ 2 = 0 := by linarith
  have ha_pos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := le_antisymm (not_lt.mp h) ha
    rw [ha0, zero_mul, zero_mul] at hprod
    linarith
  have hb_pos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := le_antisymm (not_lt.mp h) hb
    rw [hb0, mul_zero, zero_mul] at hprod
    linarith
  have hc_pos : 0 < c := by
    by_contra h
    have hc0 : c = 0 := le_antisymm (not_lt.mp h) hc
    rw [hc0, mul_zero] at hprod
    linarith
  have hab : a = b := by
    rcases mul_eq_zero.mp hz1 with h1 | h2
    · linarith
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  have hbc : b = c := by
    rcases mul_eq_zero.mp hz2 with h1 | h2
    · linarith
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Zero-energy characterization**: for strictly positive moduli `0 < μ` and `0 < χ` and
orientation-preserving `0 < F.det`, `compressibleNeoHookeanEnergy μ χ F = 0` if and only if
`Fᵀ * F = 1` and `F.det = 1` (i.e., `F ∈ SO(3)`). -/
theorem compressibleNeoHookeanEnergy_eq_zero_iff_of_pos
    {μ χ : ℝ} (hμ : 0 < μ) (hχ : 0 < χ) {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    compressibleNeoHookeanEnergy μ χ F = 0 ↔ Fᵀ * F = 1 ∧ F.det = 1 := by
  refine ⟨fun hE ↦ ?_,
    fun ⟨hQ, hdet⟩ ↦ compressibleNeoHookeanEnergy_eq_zero_of_isOrthogonal μ χ hQ hdet⟩
  have htr := three_mul_det_rpow_two_thirds_le_trace_transpose_mul hF
  have hpow_pos : 0 < F.det ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hF _
  have hmul := mul_le_mul_of_nonneg_left htr hpow_pos.le
  have hcancel : F.det ^ (-(2 / 3 : ℝ)) * (3 * F.det ^ (2 / 3 : ℝ)) = 3 := by
    calc F.det ^ (-(2 / 3 : ℝ)) * (3 * F.det ^ (2 / 3 : ℝ))
        = 3 * (F.det ^ (-(2 / 3 : ℝ)) * F.det ^ (2 / 3 : ℝ)) := by ring
      _ = 3 * F.det ^ (-(2 / 3 : ℝ) + (2 / 3 : ℝ)) := by rw [← Real.rpow_add hF]
      _ = 3 := by norm_num
  have hiso : 0 ≤ F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace - 3 := by linarith
  have hterm1_nonneg : 0 ≤ (μ / 2) * (F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace - 3) :=
    mul_nonneg (by linarith) hiso
  have hterm2_nonneg : 0 ≤ (χ / 2) * (F.det - 1) ^ 2 := by positivity
  rw [compressibleNeoHookeanEnergy_def] at hE
  have hterm2_zero : (χ / 2) * (F.det - 1) ^ 2 = 0 := by linarith
  have hdet_one : F.det = 1 := by
    rcases mul_eq_zero.mp hterm2_zero with h1 | h2
    · linarith
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  have hterm1_zero : (μ / 2) * (F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace - 3) = 0 := by linarith
  have htr_eq : (Fᵀ * F).trace = 3 := by
    rcases mul_eq_zero.mp hterm1_zero with h1 | h2
    · linarith
    · rw [hdet_one, Real.one_rpow, one_mul] at h2
      linarith
  have hsum : (F 0 ⬝ᵥ F 0) + (F 1 ⬝ᵥ F 1) + (F 2 ⬝ᵥ F 2) = 3 := by
    rw [← trace_transpose_mul_eq_sum_row_dotProduct, htr_eq]
  have hprod : 1 ≤ (F 0 ⬝ᵥ F 0) * (F 1 ⬝ᵥ F 1) * (F 2 ⬝ᵥ F 2) := by
    have hsq := sq_det_le_prod_row_dotProduct F
    rw [hdet_one, one_pow] at hsq
    exact hsq
  obtain ⟨hn0, hn1, hn2⟩ := eq_one_of_add_eq_three_of_one_le_mul
    (dotProduct_self_nonneg (F 0)) (dotProduct_self_nonneg (F 1))
    (dotProduct_self_nonneg (F 2)) hsum hprod
  have hd12 : F 1 ⬝ᵥ F 2 = 0 := by
    have h := sq_dotProduct_crossProduct_le (F 0) (F 1) (F 2)
    rw [← det_fin_three_eq_dotProduct_crossProduct, hdet_one, hn0, hn1, hn2] at h
    have hsq0 : (F 1 ⬝ᵥ F 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hd20 : F 2 ⬝ᵥ F 0 = 0 := by
    have h := sq_dotProduct_crossProduct_le (F 1) (F 2) (F 0)
    rw [← det_fin_three_eq_dotProduct_crossProduct_cyclic1, hdet_one, hn1, hn2, hn0] at h
    have hsq0 : (F 2 ⬝ᵥ F 0) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hd01 : F 0 ⬝ᵥ F 1 = 0 := by
    have h := sq_dotProduct_crossProduct_le (F 2) (F 0) (F 1)
    rw [← det_fin_three_eq_dotProduct_crossProduct_cyclic2, hdet_one, hn2, hn0, hn1] at h
    have hsq0 : (F 0 ⬝ᵥ F 1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hd21 : F 2 ⬝ᵥ F 1 = 0 := by rw [dotProduct_comm]; exact hd12
  have hd02 : F 0 ⬝ᵥ F 2 = 0 := by rw [dotProduct_comm]; exact hd20
  have hd10 : F 1 ⬝ᵥ F 0 = 0 := by rw [dotProduct_comm]; exact hd01
  have hFFT : F * Fᵀ = 1 := by
    ext i j
    have hij : (F * Fᵀ) i j = F i ⬝ᵥ F j := by
      simp only [Matrix.mul_apply, transpose_apply, dotProduct]
    rw [hij]
    fin_cases i <;> fin_cases j <;>
      simp [hn0, hn1, hn2, hd01, hd10, hd12, hd21, hd20, hd02]
  exact ⟨transpose_mul_self_eq_one_of_mul_transpose_self_eq_one hFFT hdet_one, hdet_one⟩

end HadamardAMGM

/-! ### 3. First Piola–Kirchhoff Stress Tensor -/

section PiolaKirchhoff

/-- First Piola–Kirchhoff stress tensor for 3D compressible neo-Hookean elasticity:
$P(F) = \mu (\det F)^{-2/3} F - \frac{\mu}{3}(\det F)^{-2/3}\mathrm{tr}(F^{\mathsf{T}} F)
F^{-\mathsf{T}} + \chi \det F (\det F - 1) F^{-\mathsf{T}}$. -/
noncomputable def compressibleNeoHookeanPK1
    (μ χ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (μ * F.det ^ (-(2 / 3 : ℝ))) • F -
    ((μ / 3) * F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace) • F⁻¹ᵀ +
    (χ * F.det * (F.det - 1)) • F⁻¹ᵀ

/-- Definitional unfolding of `Elasticity.compressibleNeoHookeanPK1`. -/
theorem compressibleNeoHookeanPK1_def (μ χ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    compressibleNeoHookeanPK1 μ χ F =
      (μ * F.det ^ (-(2 / 3 : ℝ))) • F -
        ((μ / 3) * F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace) • F⁻¹ᵀ +
        (χ * F.det * (F.det - 1)) • F⁻¹ᵀ :=
  rfl

/-- Stress-free reference configuration: `compressibleNeoHookeanPK1 μ χ 1 = 0`. -/
@[simp, grind =]
theorem compressibleNeoHookeanPK1_one (μ χ : ℝ) :
    compressibleNeoHookeanPK1 μ χ 1 = 0 := by
  simp [compressibleNeoHookeanPK1_def, frobenius_zero_smul]

/-- Scaling both constitutive moduli `(μ, χ)` by `c` scales `compressibleNeoHookeanPK1`
by `c`. -/
theorem compressibleNeoHookeanPK1_smul_params
    (c μ χ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    compressibleNeoHookeanPK1 (c * μ) (c * χ) F =
      c • compressibleNeoHookeanPK1 μ χ F := by
  ext i j
  simp only [compressibleNeoHookeanPK1_def, Matrix.add_apply, Matrix.sub_apply,
    frobenius_smul_apply]
  ring

/-- **Left-orthogonal equivariance (objectivity)** of the first Piola–Kirchhoff stress tensor:
for any proper orthogonal matrix `Q` (`Qᵀ * Q = 1` and `Q.det = 1`) and any `3 × 3` matrix `F`,
`compressibleNeoHookeanPK1 μ χ (Q * F) = Q * compressibleNeoHookeanPK1 μ χ F`. -/
theorem compressibleNeoHookeanPK1_orthogonal_equivariant (μ χ : ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (hdet : Q.det = 1)
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    compressibleNeoHookeanPK1 μ χ (Q * F) = Q * compressibleNeoHookeanPK1 μ χ F := by
  have hQ_mul : Q * Qᵀ = 1 := by
    have h := transpose_mul_self_eq_one_of_mul_transpose_self_eq_one
      (A := Qᵀ) (by rwa [transpose_transpose]) (by rwa [det_transpose])
    rwa [transpose_transpose] at h
  have hQ_adj : Q.adjugate = Qᵀ := by
    have h := adjugate_eq_det_smul_of_mul_eq_one hQ_mul
    rwa [hdet, one_smul] at h
  have hinvT : (Q * F)⁻¹ᵀ = Q * F⁻¹ᵀ := by
    have hinv : (Q * F)⁻¹ = F⁻¹ * Qᵀ := by
      rw [inv_def, inv_def, det_mul, hdet, one_mul, adjugate_mul_distrib, hQ_adj,
        Matrix.smul_mul]
    rw [hinv, transpose_mul, transpose_transpose]
  have hC : ((Q * F)ᵀ * (Q * F)).trace = (Fᵀ * F).trace := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q F, hQ, Matrix.one_mul]
  have hJ : (Q * F).det = F.det := by
    rw [det_mul, hdet, one_mul]
  rw [compressibleNeoHookeanPK1_def, compressibleNeoHookeanPK1_def, hJ, hC, hinvT,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]

/-- Left-orthogonal equivariance of `compressibleNeoHookeanPK1` for
`Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem compressibleNeoHookeanPK1_specialOrthogonalGroup_equivariant (μ χ : ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    compressibleNeoHookeanPK1 μ χ (Q * F) = Q * compressibleNeoHookeanPK1 μ χ F := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hQ
  exact compressibleNeoHookeanPK1_orthogonal_equivariant μ χ hQ.1 hQ.2 F

/-- Stress–deformation Frobenius pairing identity: at any invertible `3 × 3` matrix `F`,
`⟪compressibleNeoHookeanPK1 μ χ F, F⟫_ℝ = 3 * χ * F.det * (F.det - 1)`, isolating the purely
volumetric pressure response. -/
theorem frobenius_inner_compressibleNeoHookeanPK1_self
    (μ χ : ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F.det) :
    ⟪compressibleNeoHookeanPK1 μ χ F, F⟫_ℝ = 3 * χ * F.det * (F.det - 1) := by
  have h1 : ⟪F, F⟫_ℝ = (Fᵀ * F).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  have h2 : ⟪F⁻¹ᵀ, F⟫_ℝ = 3 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose, nonsing_inv_mul F hF, trace_one, Fintype.card_fin]
    norm_num
  rw [compressibleNeoHookeanPK1_def, inner_add_left, inner_sub_left,
    frobenius_inner_smul_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, h1, h2]
  ring

private lemma eq_one_of_cube_eq_one_real {c : ℝ} (hc : c ^ 3 = 1) : c = 1 := by
  have hfac : (c - 1) * (c ^ 2 + c + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · have hpos : 0 < c ^ 2 + c + 1 := by nlinarith [sq_nonneg (c + 1 / 2)]
    linarith

/-- **Uniqueness of stress-free states up to `SO(3)`**: for `0 < μ`, `0 < χ`, and `0 < F.det`,
`compressibleNeoHookeanPK1 μ χ F = 0` if and only if `Fᵀ * F = 1` and `F.det = 1`. -/
theorem compressibleNeoHookeanPK1_eq_zero_iff_of_pos
    {μ χ : ℝ} (hμ : 0 < μ) (hχ : 0 < χ) {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    compressibleNeoHookeanPK1 μ χ F = 0 ↔ Fᵀ * F = 1 ∧ F.det = 1 := by
  have hU : IsUnit F.det := isUnit_iff_ne_zero.mpr hF.ne'
  refine ⟨fun hP ↦ ?_, fun ⟨hQ, hdet⟩ ↦ ?_⟩
  · have hpair := frobenius_inner_compressibleNeoHookeanPK1_self μ χ hU
    rw [hP, inner_zero_left] at hpair
    have hdet_one : F.det = 1 := by
      rcases mul_eq_zero.mp hpair.symm with h1 | h2
      · rcases mul_eq_zero.mp h1 with h11 | h12
        · linarith
        · linarith
      · exact sub_eq_zero.mp h2
    rw [compressibleNeoHookeanPK1_def, hdet_one, Real.one_rpow, mul_one, mul_one, sub_self,
      mul_zero, frobenius_zero_smul, add_zero, sub_eq_zero] at hP
    set c : ℝ := (Fᵀ * F).trace / 3
    have hF_eq : F = c • F⁻¹ᵀ := by
      ext i j
      have hij : (μ • F) i j = (((μ / 3) * (Fᵀ * F).trace) • F⁻¹ᵀ) i j := by rw [hP]
      rw [frobenius_smul_apply, frobenius_smul_apply] at hij
      rw [frobenius_smul_apply]
      have hmul : μ * F i j = μ * (c * F⁻¹ᵀ i j) := by
        calc μ * F i j = (μ / 3 * (Fᵀ * F).trace) * F⁻¹ᵀ i j := hij
          _ = μ * (c * F⁻¹ᵀ i j) := by dsimp [c]; ring
      exact mul_left_cancel₀ hμ.ne' hmul
    have hmul_inv : Fᵀ * F⁻¹ᵀ = 1 := by
      calc Fᵀ * F⁻¹ᵀ
          = (F⁻¹ * F)ᵀ := (transpose_mul F⁻¹ F).symm
        _ = 1 := by rw [nonsing_inv_mul F hU, transpose_one]
    have hFTF : Fᵀ * F = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      calc Fᵀ * F
          = Fᵀ * (c • F⁻¹ᵀ) := by nth_rw 2 [hF_eq]
        _ = c • (Fᵀ * F⁻¹ᵀ) := mul_smul_comm c Fᵀ F⁻¹ᵀ
        _ = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rw [hmul_inv]
    have hdet_FTF : (Fᵀ * F).det = 1 := by
      rw [det_mul, det_transpose, hdet_one, mul_one]
    have hc_cube : c ^ 3 = 1 := by
      rw [hFTF, det_smul, det_one, Fintype.card_fin, mul_one] at hdet_FTF
      exact hdet_FTF
    have hc_one : c = 1 := eq_one_of_cube_eq_one_real hc_cube
    rw [hc_one, one_smul] at hFTF
    exact ⟨hFTF, hdet_one⟩
  · have hinv : F⁻¹ = Fᵀ := by
      calc F⁻¹ = (Fᵀ * F) * F⁻¹ := by rw [hQ, Matrix.one_mul]
        _ = Fᵀ * (F * F⁻¹) := Matrix.mul_assoc Fᵀ F F⁻¹
        _ = Fᵀ := by rw [mul_nonsing_inv F hU, Matrix.mul_one]
    have hinvT : F⁻¹ᵀ = F := by rw [hinv, transpose_transpose]
    rw [compressibleNeoHookeanPK1_def, hdet, Real.one_rpow, hQ, trace_one, Fintype.card_fin,
      hinvT]
    simp [frobenius_zero_smul]

end PiolaKirchhoff

/-! ### 4. First Variation and Fréchet Derivative Theorems -/

section FirstVariation

/-- First variation of the right Cauchy–Green trace `s ↦ tr((F + s • H)ᵀ (F + s • H))` at `s = 0`
is `2 * ⟪F, H⟫_ℝ`. -/
theorem hasDerivAt_trace_transpose_mul_self (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((F + s • H)ᵀ * (F + s • H)).trace) (2 * ⟪F, H⟫_ℝ) 0 := by
  have hinner1 : (Fᵀ * H).trace = ⟪F, H⟫_ℝ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  have hinner2 : (Hᵀ * F).trace = ⟪F, H⟫_ℝ := by
    rw [real_inner_comm, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
  have hexpand :
      (fun s : ℝ ↦ ((F + s • H)ᵀ * (F + s • H)).trace) =
        fun s : ℝ ↦ (Fᵀ * F).trace + s * (2 * ⟪F, H⟫_ℝ) + s ^ 2 * (Hᵀ * H).trace := by
    funext s
    rw [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      trace_add, trace_add, trace_add, trace_smul, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hinner1, hinner2]
    ring
  rw [hexpand]
  have hlin : HasDerivAt (fun s : ℝ ↦ (Fᵀ * F).trace + s * (2 * ⟪F, H⟫_ℝ))
      (2 * ⟪F, H⟫_ℝ) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * ⟪F, H⟫_ℝ)).const_add (Fᵀ * F).trace
    exact h.congr_deriv (by ring)
  have hquad : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (Hᵀ * H).trace) 0 0 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 (0 : ℝ)
    exact (hsq.mul_const (Hᵀ * H).trace).congr_deriv (by norm_num)
  exact (hlin.add hquad).congr_deriv (by ring)

/-- Adjugate-trace Frobenius inner product identity: at any invertible `3 × 3` matrix `F`,
`(Matrix.adjugate F * H).trace = F.det * ⟪F⁻¹ᵀ, H⟫_ℝ`. -/
theorem trace_adjugate_mul_eq_det_frobenius_inner
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F.det) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.adjugate F * H).trace = F.det * ⟪F⁻¹ᵀ, H⟫_ℝ := by
  have hadj : Matrix.adjugate F = F.det • F⁻¹ :=
    adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv F hF)
  have hinner : ⟪F⁻¹ᵀ, H⟫_ℝ = (F⁻¹ * H).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]
  rw [hadj, Matrix.smul_mul, trace_smul, smul_eq_mul, hinner]

/-- **Directional derivative (first variation)** of the compressible neo-Hookean stored energy:
for `0 < F.det` and any direction `H`,
`HasDerivAt (fun s : ℝ ↦ compressibleNeoHookeanEnergy μ χ (F + s • H))`
`⟪compressibleNeoHookeanPK1 μ χ F, H⟫_ℝ 0`. -/
theorem hasDerivAt_compressibleNeoHookeanEnergy (μ χ : ℝ)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ compressibleNeoHookeanEnergy μ χ (F + s • H))
      ⟪compressibleNeoHookeanPK1 μ χ F, H⟫_ℝ 0 := by
  have hU : IsUnit F.det := isUnit_iff_ne_zero.mpr hF.ne'
  have hdet_raw : HasDerivAt (fun s : ℝ ↦ (F + s • H).det) (F.det * ⟪F⁻¹ᵀ, H⟫_ℝ) 0 := by
    have h := hasDerivAt_det_add_smul_fin3 F H
    rwa [trace_adjugate_mul_eq_det_frobenius_inner hU H] at h
  have hrpow :
      HasDerivAt (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ)))
        ((-(2 / 3 : ℝ)) * F.det ^ (-(2 / 3 : ℝ) - 1)) F.det :=
    Real.hasDerivAt_rpow_const (Or.inl hF.ne')
  have hdet_rpow_raw := hrpow.comp_of_eq (0 : ℝ) hdet_raw (by simp [frobenius_zero_smul])
  have hdet_rpow_deriv :
      (-(2 / 3 : ℝ)) * F.det ^ (-(2 / 3 : ℝ) - 1) * (F.det * ⟪F⁻¹ᵀ, H⟫_ℝ) =
        (-(2 / 3 : ℝ)) * F.det ^ (-(2 / 3 : ℝ)) * ⟪F⁻¹ᵀ, H⟫_ℝ := by
    calc (-(2 / 3 : ℝ)) * F.det ^ (-(2 / 3 : ℝ) - 1) * (F.det * ⟪F⁻¹ᵀ, H⟫_ℝ)
        = (-(2 / 3 : ℝ)) * (F.det ^ (-(2 / 3 : ℝ) - 1) * F.det ^ (1 : ℝ)) * ⟪F⁻¹ᵀ, H⟫_ℝ := by
            rw [Real.rpow_one]; ring
      _ = (-(2 / 3 : ℝ)) * F.det ^ (-(2 / 3 : ℝ) - 1 + 1) * ⟪F⁻¹ᵀ, H⟫_ℝ := by
            rw [← Real.rpow_add hF]
      _ = (-(2 / 3 : ℝ)) * F.det ^ (-(2 / 3 : ℝ)) * ⟪F⁻¹ᵀ, H⟫_ℝ := by norm_num
  have hdet_rpow := hdet_rpow_raw.congr_deriv hdet_rpow_deriv
  have htr := hasDerivAt_trace_transpose_mul_self F H
  have hiso := (((hdet_rpow.mul htr).sub_const 3).const_mul (μ / 2))
  simp only [Function.comp_def, frobenius_zero_smul, add_zero] at hiso
  have hvol_pow : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2)
      ((2 : ℕ) * (F.det - 1) ^ (2 - 1) * 1) F.det :=
    ((hasDerivAt_id' F.det).sub_const 1).pow 2
  have hvol_comp :=
    (hvol_pow.comp_of_eq (0 : ℝ) hdet_raw (by simp [frobenius_zero_smul])).const_mul (χ / 2)
  have htotal :
      HasDerivAt (fun s : ℝ ↦ compressibleNeoHookeanEnergy μ χ (F + s • H))
        ((μ / 2) * ((-(2 / 3 : ℝ)) * F.det ^ (-(2 / 3 : ℝ)) * ⟪F⁻¹ᵀ, H⟫_ℝ * (Fᵀ * F).trace +
          F.det ^ (-(2 / 3 : ℝ)) * (2 * ⟪F, H⟫_ℝ)) +
          (χ / 2) * ((2 : ℕ) * (F.det - 1) ^ (2 - 1) * 1 * (F.det * ⟪F⁻¹ᵀ, H⟫_ℝ))) 0 :=
    (hiso.add hvol_comp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Function.comp_def]
        rfl)
  refine htotal.congr_deriv ?_
  rw [compressibleNeoHookeanPK1_def, inner_add_left, inner_sub_left,
    frobenius_inner_smul_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real]
  norm_num
  ring

/-- **Fréchet derivative** of the compressible neo-Hookean stored energy on
`Matrix (Fin 3) (Fin 3) ℝ` equipped with `Matrix.Norms.Frobenius`: for `0 < F.det`, the Fréchet
derivative of `compressibleNeoHookeanEnergy μ χ` at `F` is the Frobenius dual of
`compressibleNeoHookeanPK1 μ χ F`. -/
theorem hasFDerivAt_compressibleNeoHookeanEnergy (μ χ : ℝ)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    HasFDerivAt (compressibleNeoHookeanEnergy μ χ)
      (InnerProductSpace.toDual ℝ (Matrix (Fin 3) (Fin 3) ℝ)
        (compressibleNeoHookeanPK1 μ χ F)) F := by
  obtain ⟨L, h_littleO, h_deriv⟩ :=
    pre_exists_linear_isLittleO μ χ (compressibleNeoHookeanEnergy μ χ)
      (compressibleNeoHookeanEnergy_def μ χ) hF
  have hL_eq : ∀ H : Matrix (Fin 3) (Fin 3) ℝ,
      (InnerProductSpace.toDual ℝ (Matrix (Fin 3) (Fin 3) ℝ)
        (compressibleNeoHookeanPK1 μ χ F)) H = L H := by
    intro H
    rw [InnerProductSpace.toDual_apply_apply]
    have h1 := hasDerivAt_compressibleNeoHookeanEnergy μ χ hF H
    have hfun :
        (fun s : ℝ ↦ compressibleNeoHookeanEnergy μ χ (F + s • H)) =
          fun s : ℝ ↦ compressibleNeoHookeanEnergy μ χ
            (Matrix.of fun i j ↦ F i j + s * H i j) := by
      funext s
      congr 1
    rw [hfun] at h1
    have hF0' : (Matrix.of fun i j ↦ F i j + (0 : ℝ) * H i j) = F := by
      ext i j
      simp
    have hslope :
        ∀ ε > 0, ∃ δ > 0, ∀ ⦃s : ℝ⦄, s ≠ 0 → |s| < δ →
          |s⁻¹ * (compressibleNeoHookeanEnergy μ χ (Matrix.of fun i j ↦ F i j + s * H i j) -
            compressibleNeoHookeanEnergy μ χ F) -
            ⟪compressibleNeoHookeanPK1 μ χ F, H⟫_ℝ| < ε := by
      simpa only [slope_def_field, zero_add, smul_eq_mul, hF0', Real.dist_eq, sub_zero,
        Set.mem_compl_iff, Set.mem_singleton_iff] using
        Metric.tendsto_nhdsWithin_nhds.mp h1.tendsto_slope_zero
    by_contra hne
    set ε : ℝ := |⟪compressibleNeoHookeanPK1 μ χ F, H⟫_ℝ - L H| / 2
    have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    obtain ⟨δ₁, hδ₁, hs₁⟩ := hslope ε hε
    obtain ⟨δ₂, hδ₂, hs₂⟩ := h_deriv H ε hε
    set s : ℝ := min δ₁ δ₂ / 2
    have hs_pos : 0 < s := div_pos (lt_min hδ₁ hδ₂) (by norm_num)
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_abs1 : |s| < δ₁ := by
      rw [abs_of_pos hs_pos]
      exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left δ₁ δ₂)
    have hs_abs2 : |s| < δ₂ := by
      rw [abs_of_pos hs_pos]
      exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right δ₁ δ₂)
    have h1_lt :
        |⟪compressibleNeoHookeanPK1 μ χ F, H⟫_ℝ -
          s⁻¹ * (compressibleNeoHookeanEnergy μ χ (Matrix.of fun i j ↦ F i j + s * H i j) -
            compressibleNeoHookeanEnergy μ χ F)| < ε := by
      rw [abs_sub_comm]
      exact hs₁ hs_ne hs_abs1
    have h2_lt := hs₂ hs_ne hs_abs2
    have htri := abs_sub_le ⟪compressibleNeoHookeanPK1 μ χ F, H⟫_ℝ
      (s⁻¹ * (compressibleNeoHookeanEnergy μ χ (Matrix.of fun i j ↦ F i j + s * H i j) -
        compressibleNeoHookeanEnergy μ χ F))
      (L H)
    have hε2 : 2 * ε = |⟪compressibleNeoHookeanPK1 μ χ F, H⟫_ℝ - L H| := by
      dsimp only [ε]
      ring
    linarith
  refine (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix (Fin 3) (Fin 3) ℝ)
    Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusInnerProductSpace.toNormedSpace
    ℝ _ _ (compressibleNeoHookeanEnergy μ χ)
    (InnerProductSpace.toDual ℝ (Matrix (Fin 3) (Fin 3) ℝ)
      (compressibleNeoHookeanPK1 μ χ F)) F).mpr ?_
  have hfun_o :
      (fun x' : Matrix (Fin 3) (Fin 3) ℝ ↦
        compressibleNeoHookeanEnergy μ χ x' - compressibleNeoHookeanEnergy μ χ F -
          (InnerProductSpace.toDual ℝ (Matrix (Fin 3) (Fin 3) ℝ)
            (compressibleNeoHookeanPK1 μ χ F)) (x' - F)) =
        fun x' : Matrix (Fin 3) (Fin 3) ℝ ↦
          compressibleNeoHookeanEnergy μ χ x' - compressibleNeoHookeanEnergy μ χ F -
            L (x' - F) := by
    funext x'
    rw [hL_eq (x' - F)]
  rwa [hfun_o]

end FirstVariation

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete uniaxial stretch witness `F = diag(2, 1, 1)` (`F ≠ 1`, `F.det = 2 > 0`) has
strictly positive compressible neo-Hookean stored energy for `0 ≤ μ` and `0 < χ`. -/
theorem diagonal_two_one_one_energy_pos {μ χ : ℝ} (hμ : 0 ≤ μ) (hχ : 0 < χ) :
    0 < compressibleNeoHookeanEnergy μ χ
      (Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  set F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  have hdet : F.det = 2 := by
    simp [F, Matrix.det_diagonal, Fin.prod_univ_three]
  have hdet_pos : 0 < F.det := by linarith
  have htr := three_mul_det_rpow_two_thirds_le_trace_transpose_mul hdet_pos
  have hpow_pos : 0 < F.det ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hdet_pos _
  have hmul := mul_le_mul_of_nonneg_left htr hpow_pos.le
  have hcancel : F.det ^ (-(2 / 3 : ℝ)) * (3 * F.det ^ (2 / 3 : ℝ)) = 3 := by
    calc F.det ^ (-(2 / 3 : ℝ)) * (3 * F.det ^ (2 / 3 : ℝ))
        = 3 * (F.det ^ (-(2 / 3 : ℝ)) * F.det ^ (2 / 3 : ℝ)) := by ring
      _ = 3 * F.det ^ (-(2 / 3 : ℝ) + (2 / 3 : ℝ)) := by rw [← Real.rpow_add hdet_pos]
      _ = 3 := by norm_num
  have hiso : 0 ≤ (μ / 2) * (F.det ^ (-(2 / 3 : ℝ)) * (Fᵀ * F).trace - 3) :=
    mul_nonneg (by linarith) (by linarith)
  have hvol : 0 < (χ / 2) * (F.det - 1) ^ 2 := by
    rw [hdet]
    linarith
  rw [compressibleNeoHookeanEnergy_def]
  linarith

/-- Concrete uniaxial stretch witness `F = diag(2, 1, 1)` has nonzero first Piola–Kirchhoff stress
whenever `0 < χ`. -/
theorem diagonal_two_one_one_pk1_ne_zero (μ : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    compressibleNeoHookeanPK1 μ χ
      (Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := by
  set F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  have hdet : F.det = 2 := by
    simp [F, Matrix.det_diagonal, Fin.prod_univ_three]
  have hU : IsUnit F.det := isUnit_iff_ne_zero.mpr (by linarith)
  intro hzero
  have hpair := frobenius_inner_compressibleNeoHookeanPK1_self μ χ hU
  rw [hzero, inner_zero_left, hdet] at hpair
  linarith

/-- Concrete Fréchet differentiability witness at the non-identity deformation gradient
`F = diag(2, 1, 1)`. -/
theorem diagonal_two_one_one_hasFDerivAt (μ χ : ℝ) :
    HasFDerivAt (compressibleNeoHookeanEnergy μ χ)
      (InnerProductSpace.toDual ℝ (Matrix (Fin 3) (Fin 3) ℝ)
        (compressibleNeoHookeanPK1 μ χ
          (Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ)))
      (Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hdet : (Matrix.diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 2 := by
    simp [Matrix.det_diagonal, Fin.prod_univ_three]
  exact hasFDerivAt_compressibleNeoHookeanEnergy μ χ (by linarith)

/-- Exact evaluation of `compressibleNeoHookeanEnergy` on the volume-preserving simple shear
deformation `shearDeformation t` (`det = 1`, `tr(Fᵀ F) = 3 + t^4`), giving `(μ / 2) * t ^ 4`. -/
theorem shearDeformation_compressibleNeoHookeanEnergy (μ χ t : ℝ) :
    compressibleNeoHookeanEnergy μ χ (shearDeformation t) = (μ / 2) * t ^ 4 := by
  have hvp := shearDeformation_isVolumePreserving t
  rw [compressibleNeoHookeanEnergy_of_isVolumePreserving μ χ hvp,
    neoHookeanEnergy_eq_half_trace_rightCauchyGreen, Matrix.rightCauchyGreen_def]
  have htr : ((shearDeformation t)ᵀ * shearDeformation t).trace = 3 + t ^ 4 := by
    simp [trace, diag_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three,
      shearDeformation_apply]
    ring
  rw [htr]
  ring

/-- **Reflection sharpness witness**: the improper orthogonal reflection `R = diag(-1, 1, 1)`
satisfies `Rᵀ * R = 1` and `R.det = -1`, yet for `μ = 2, χ = 1` we have
`compressibleNeoHookeanEnergy 2 1 R = -5 / 2 < 0` (showing `0 < F.det` cannot be omitted from
`compressibleNeoHookeanEnergy_nonneg`) and
`compressibleNeoHookeanEnergy 0 2 (R * 1) ≠ compressibleNeoHookeanEnergy 0 2 1` (showing
`Q.det = 1` cannot be weakened to `Qᵀ * Q = 1` in
`compressibleNeoHookeanEnergy_orthogonal_invariant`). -/
theorem reflection_orthogonal_witness :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      Rᵀ * R = 1 ∧
      R.det = -1 ∧
      compressibleNeoHookeanEnergy 2 1 R < 0 ∧
      compressibleNeoHookeanEnergy 0 2 (R * 1) ≠ compressibleNeoHookeanEnergy 0 2 1 := by
  refine ⟨Matrix.diagonal ![-1, 1, 1], ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_diagonal, Fin.prod_univ_three]
  · have hdet : (Matrix.diagonal ![-1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = -1 := by
      simp [Matrix.det_diagonal, Fin.prod_univ_three]
    have htr :
        ((Matrix.diagonal ![-1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          Matrix.diagonal ![-1, 1, 1]).trace = 3 := by
      simp [trace, diag_apply, Fin.sum_univ_three]
      norm_num
    have hrpow : (-1 : ℝ) ^ (-(2 / 3 : ℝ)) = -(1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_neg (by norm_num)]
      have hlog : Real.log (-1 : ℝ) = 0 := by simp
      have hcos : Real.cos (-(2 / 3 : ℝ) * Real.pi) = -(1 / 2 : ℝ) := by
        rw [show -(2 / 3 : ℝ) * Real.pi = -(Real.pi - Real.pi / 3) by ring,
          Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [hlog, zero_mul, Real.exp_zero, one_mul, hcos]
    rw [compressibleNeoHookeanEnergy_def, hdet, htr, hrpow]
    norm_num
  · have hdet : (Matrix.diagonal ![-1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = -1 := by
      simp [Matrix.det_diagonal, Fin.prod_univ_three]
    rw [Matrix.mul_one, compressibleNeoHookeanEnergy_one, compressibleNeoHookeanEnergy_def, hdet]
    norm_num

/-- **Singular-boundary non-differentiability witness**: at the singular deformation gradient
`F = diag(0, 1, 1)` (`F.det = 0`), `compressibleNeoHookeanEnergy 2 0` fails to be differentiable
along `H = diag(1, 0, 0)`, showing why `0 < F.det` is essential in
`hasDerivAt_compressibleNeoHookeanEnergy` and `hasFDerivAt_compressibleNeoHookeanEnergy`. -/
theorem singular_diagonal_not_differentiableAt :
    ¬ DifferentiableAt ℝ
      (fun s : ℝ ↦
        compressibleNeoHookeanEnergy 2 0
          ((Matrix.diagonal ![0, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) +
            s • Matrix.diagonal ![1, 0, 0]))
      0 := by
  intro hdiff
  set F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 1]
  set H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
  set f : ℝ → ℝ := fun s ↦ compressibleNeoHookeanEnergy 2 0 (F + s • H)
  have htend_nhds : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
    hdiff.continuousAt.continuousWithinAt
  have hinv_top : Tendsto (fun s : ℝ ↦ s⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hrpow_top :
      Tendsto (fun s : ℝ ↦ (s⁻¹) ^ (2 / 3 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hinv_top
  have hscaled_top :
      Tendsto (fun s : ℝ ↦ 2 * (s⁻¹) ^ (2 / 3 : ℝ) - 3) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [sub_eq_add_neg] using
      ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num) hrpow_top).atTop_add
        (tendsto_const_nhds (x := (-3 : ℝ)))
  have hle : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 * (s⁻¹) ^ (2 / 3 : ℝ) - 3 ≤ f s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := hs
    have hdet : (F + s • H).det = s := by
      simp [F, H, det_fin_three]
    have htr : ((F + s • H)ᵀ * (F + s • H)).trace = s ^ 2 + 2 := by
      simp [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three, F, H]
      ring
    have hrpow_eq : s ^ (-(2 / 3 : ℝ)) = (s⁻¹) ^ (2 / 3 : ℝ) := by
      rw [Real.rpow_neg hs_pos.le, Real.inv_rpow hs_pos.le]
    have hf_eq : f s = (s⁻¹) ^ (2 / 3 : ℝ) * (s ^ 2 + 2) - 3 := by
      dsimp only [f]
      rw [compressibleNeoHookeanEnergy_def, hdet, htr, hrpow_eq]
      ring
    have hpow_nonneg : 0 ≤ (s⁻¹) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (inv_nonneg.mpr hs_pos.le) _
    have h2le : 2 ≤ s ^ 2 + 2 := by linarith [sq_nonneg s]
    have hmul := mul_le_mul_of_nonneg_left h2le hpow_nonneg
    linarith
  have hf_top : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_atTop_mono' (nhdsWithin 0 (Set.Ioi 0)) hle hscaled_top
  exact not_tendsto_nhds_of_tendsto_atTop hf_top (f 0) htend_nhds

end Witnesses

end Elasticity
