module

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.Quantum.Fisher.OperatorMonotone

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Petz Monotone Riemannian Metrics and Quantum Fisher Information

Building on `PaperLib.InformationTheory.Quantum.Fisher.OperatorMonotone`, this module develops the
Morozova--Chentsov superoperators and Petz monotone Riemannian metrics on the cone of
finite-dimensional positive definite matrices over `ℂ` under standard Lean axioms.

## Main declarations

- `PaperLib.QuantumInformation.morozovaChentsovFun`,
  `PaperLib.QuantumInformation.morozovaChentsovFun_comm`,
  `PaperLib.QuantumInformation.morozovaChentsovFun_self`,
  `PaperLib.QuantumInformation.morozovaChentsovFun_le_of_le`:
  the Morozova--Chentsov kernel `c_f(x, y) = 1 / (y * f (x / y))`, symmetry, normalization, and
  antitonicity in `f`.
- `PaperLib.QuantumInformation.leftMulSuperop`, `PaperLib.QuantumInformation.rightMulSuperop`,
  `PaperLib.QuantumInformation.rightMulInvSuperop`, `PaperLib.QuantumInformation.relModularOp`,
  `PaperLib.QuantumInformation.superopMatrix`, `PaperLib.QuantumInformation.superopMatrixEquiv`,
  `PaperLib.QuantumInformation.morozovaChentsovOp`, `PaperLib.QuantumInformation.petzForm`:
  multiplication and relative modular superoperators `L_ρ`, `R_ρ`, `Δ_ρ = L_ρ R_ρ⁻¹`, the
  Morozova--Chentsov superoperator `c_f(ρ) = R_ρ⁻¹ f(Δ_ρ)⁻¹`, and the Petz form
  `K_ρ^f(X, Y) = Re Tr(X^* c_f(ρ)(Y))`.
- `PaperLib.QuantumInformation.morozovaChentsovOp_eigenbasis_apply`,
  `PaperLib.QuantumInformation.petzForm_eigenbasis_eq_sum`,
  `PaperLib.QuantumInformation.petzForm_nonneg`, `PaperLib.QuantumInformation.petzForm_pos`,
  `PaperLib.QuantumInformation.petzForm_smul_self`:
  spectral eigenbasis expansion, strict positivity, and quadratic homogeneity.
- `PaperLib.QuantumInformation.petzForm_map_le_of_kraus`,
  `PaperLib.QuantumInformation.petzForm_map_le_of_completelyPositiveMap`,
  `PaperLib.QuantumInformation.petzForm_map_le_of_linearMap`,
  `PaperLib.QuantumInformation.petzForm_map_le_of_isCPTP`: data-processing monotonicity of Petz
  metrics under completely positive trace-preserving channels and positive scalar multiples.
- `PaperLib.QuantumInformation.petzForm_fSLD_le`, `PaperLib.QuantumInformation.le_petzForm_fRLD`,
  `PaperLib.QuantumInformation.morozovaChentsovOp_fSLD_equation`,
  `PaperLib.QuantumInformation.morozovaChentsovOp_fSLD_unique`,
  `PaperLib.QuantumInformation.petzForm_fSLD_eq_re_trace`,
  `PaperLib.QuantumInformation.petzForm_fSLD_eq_re_trace_mul_sq`,
  `PaperLib.QuantumInformation.morozovaChentsovOp_fRLD_apply`,
  `PaperLib.QuantumInformation.petzForm_fRLD_apply`:
  two-sided SLD/RLD extremality and explicit trace/equation formulas.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace PaperLib.QuantumInformation

/-! ### Private Matrix Functional Calculus and Trace Inner-Product Helpers -/

section Helpers

private lemma isHermitian_diagonal_real {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma cfc_conj_unitary_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {U : Matrix n n ℂ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (f : ℝ → ℝ) :
    cfc f (U * A * Uᴴ) = U * cfc f A * Uᴴ := by
  have hB : (U * A * Uᴴ).IsHermitian := by
    simpa only [conjTranspose_conjTranspose] using isHermitian_conjTranspose_mul_mul Uᴴ hA
  have hinter : (U * A * Uᴴ) * U = U * A := by rw [Matrix.mul_assoc, hU2, Matrix.mul_one]
  rw [← Matrix.mul_one (cfc f (U * A * Uᴴ)), ← hU1, ← Matrix.mul_assoc,
    hB.cfc_mul_eq_mul_cfc hA hinter f]

private lemma cfc_diagonal_real {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i ↦ (d i : ℂ))) = diagonal (fun i ↦ (f (d i) : ℂ)) := by
  classical
  let D : Matrix n n ℂ := diagonal (fun i ↦ (d i : ℂ))
  have hD : D.IsHermitian := isHermitian_diagonal_real d
  have hcfc : ∀ i : n, cfc f D * single i i (1 : ℂ) =
      (f (d i) : ℂ) • single i i (1 : ℂ) := fun i ↦ by
    have h1 : D * single i i (1 : ℂ) = single i i (1 : ℂ) * algebraMap ℝ (Matrix n n ℂ) (d i) := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
      ext a b; by_cases ha : a = i <;> simp [D, ha, Matrix.diagonal_mul, Ne.symm]
    have h1h : (algebraMap ℝ (Matrix n n ℂ) (d i)).IsHermitian := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext a b; by_cases hab : a = b <;> simp [hab, Ne.symm]
    have hinter := hD.cfc_mul_eq_mul_cfc h1h h1 f
    rwa [cfc_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one] at hinter
  ext i j
  have hi := congrArg (fun M : Matrix n n ℂ ↦ M i j) (hcfc j)
  by_cases hij : i = j <;> simpa [D, hij, Ne.symm] using hi

private lemma mem_spectrum_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {x : ℝ} (hx : x ∈ spectrum ℝ A) : 0 < x := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩; exact hA.eigenvalues_pos i

private lemma posDef_cfc_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {f : ℝ → ℝ} (hf : ∀ x > 0, 0 < f x) :
    (cfc f A).PosDef := by
  rw [hA.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Unitary.isUnit_coe.posDef_star_right_conjugate_iff, posDef_diagonal_iff]
  exact fun i ↦ RCLike.ofReal_pos.mpr (hf _ (hA.eigenvalues_pos i))

private lemma cfc_mul_congr_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (f g h : ℝ → ℝ)
    (hfg : ∀ x > 0, f x * g x = h x) :
    cfc f A * cfc g A = cfc h A := by
  rw [← cfc_mul f g A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x hx ↦ hfg x (mem_spectrum_pos_of_posDef hA hx)

private lemma cfc_inv_eq_cfc_inv_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {f : ℝ → ℝ} (hf : ∀ x > 0, 0 < f x) :
    cfc (fun x ↦ (f x)⁻¹) A = (cfc f A)⁻¹ := by
  have hdet : IsUnit (cfc f A).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_cfc_of_pos hA hf).isUnit
  have hmul : cfc f A * cfc (fun x ↦ (f x)⁻¹) A = 1 := by
    rw [cfc_mul_congr_posDef hA f (fun x ↦ (f x)⁻¹) 1 fun x hx ↦ mul_inv_cancel₀ (hf x hx).ne',
      cfc_one ℝ A hA.isHermitian.isSelfAdjoint]
  rw [← Matrix.one_mul (cfc (fun x ↦ (f x)⁻¹) A), ← nonsing_inv_mul _ hdet, Matrix.mul_assoc, hmul,
    Matrix.mul_one]

private lemma cfc_sqrt_mul_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  rw [cfc_mul_congr_posDef hA Real.sqrt Real.sqrt id fun x hx ↦ Real.mul_self_sqrt hx.le,
    cfc_id ℝ A hA.isHermitian.isSelfAdjoint]

private lemma cfc_inv_sqrt_mul_cfc_inv_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc (fun x ↦ (Real.sqrt x)⁻¹) A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A = A⁻¹ := by
  rw [cfc_mul_congr_posDef hA _ _ (fun x ↦ x⁻¹) fun x hx ↦ by
    rw [← mul_inv, Real.mul_self_sqrt hx.le]]
  have hinv := cfc_inv_eq_cfc_inv_matrix hA (f := id) fun _ hx ↦ hx
  rwa [cfc_id ℝ A hA.isHermitian.isSelfAdjoint] at hinv

private lemma cfc_sqrt_mul_inv_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc Real.sqrt A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A = 1 := by
  rw [cfc_mul_congr_posDef hA _ _ 1 fun x hx ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr hx).ne',
    cfc_one ℝ A hA.isHermitian.isSelfAdjoint]

private lemma cfc_inv_sqrt_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc (fun x ↦ (Real.sqrt x)⁻¹) A * cfc Real.sqrt A = 1 := by
  rw [cfc_mul_congr_posDef hA _ _ 1 fun x hx ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne',
    cfc_one ℝ A hA.isHermitian.isSelfAdjoint]

private lemma matrix_eq_sum_single {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) :
    X = ∑ i : m, ∑ j : m, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b] <;> simp +contextual
  · intro i _ hia; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma trace_conjTranspose_mul_eq_sum {m : Type*} [Fintype m] (X Y : Matrix m m ℂ) :
    (Xᴴ * Y).trace = ∑ i : m, ∑ j : m, star (X i j) * Y i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    RCLike.star_def]
  exact Finset.sum_comm

private lemma vec_star_dotProduct_vec {m : Type*} [Fintype m] (X Y : Matrix m m ℂ) :
    star (fun p : m × m ↦ X p.1 p.2) ⬝ᵥ (fun p : m × m ↦ Y p.1 p.2) = (Xᴴ * Y).trace := by
  rw [dotProduct, Fintype.sum_prod_type, trace_conjTranspose_mul_eq_sum]; rfl

end Helpers

/-! ### Section 1: Morozova--Chentsov Functions and Superoperators -/

section MorozovaChentsov

/-- The **Morozova--Chentsov function** associated with `f : ℝ → ℝ`:
`c_f(x, y) = 1 / (y * f (x / y))`. -/
def morozovaChentsovFun (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  1 / (y * f (x / y))

theorem morozovaChentsovFun_def (f : ℝ → ℝ) (x y : ℝ) :
    morozovaChentsovFun f x y = 1 / (y * f (x / y)) := by rfl

@[simp]
theorem morozovaChentsovFun_apply (f : ℝ → ℝ) (x y : ℝ) :
    morozovaChentsovFun f x y = 1 / (y * f (x / y)) := by rfl

/-- Symmetry of `morozovaChentsovFun`: if `f t = t * f t⁻¹` for all `t > 0`, then
`c_f x y = c_f y x` for all `x, y > 0`. -/
theorem morozovaChentsovFun_comm {f : ℝ → ℝ} (hsym : ∀ t > 0, f t = t * f t⁻¹)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    morozovaChentsovFun f x y = morozovaChentsovFun f y x := by
  simp only [morozovaChentsovFun_apply]
  have hsym' := hsym (x / y) (div_pos hx hy)
  rw [inv_div] at hsym'
  congr 1
  calc y * f (x / y) = y * ((x / y) * f (y / x)) := by rw [hsym']
    _ = x * f (y / x) := by field_simp [hy.ne']

/-- Normalization of `morozovaChentsovFun` along the diagonal: if `f 1 = 1` and `x ≠ 0`, then
`c_f x x = x⁻¹`. -/
theorem morozovaChentsovFun_self {f : ℝ → ℝ} (hf1 : f 1 = 1) {x : ℝ} (hx : x ≠ 0) :
    morozovaChentsovFun f x x = x⁻¹ := by
  simp [morozovaChentsovFun_apply, div_self hx, hf1]

/-- Positivity of `morozovaChentsovFun` when `y > 0` and `f (x / y) > 0`. -/
theorem morozovaChentsovFun_pos {f : ℝ → ℝ} {x y : ℝ} (hy : 0 < y) (hf : 0 < f (x / y)) :
    0 < morozovaChentsovFun f x y :=
  one_div_pos.mpr (mul_pos hy hf)

/-- Antitonicity of `morozovaChentsovFun` in the generating function `f`. -/
theorem morozovaChentsovFun_le_of_le {f₁ f₂ : ℝ → ℝ} {x y : ℝ} (hy : 0 < y)
    (hf₁ : 0 < f₁ (x / y)) (hle : f₁ (x / y) ≤ f₂ (x / y)) :
    morozovaChentsovFun f₂ x y ≤ morozovaChentsovFun f₁ x y := by
  simp only [morozovaChentsovFun_apply]
  exact one_div_le_one_div_of_le (mul_pos hy hf₁) (mul_le_mul_of_nonneg_left hle hy.le)

section Superoperators

variable {m : Type*} [Fintype m]

/-- Left multiplication superoperator `L_ρ(X) = ρ * X` on `Matrix m m ℂ`. -/
def leftMulSuperop (ρ : Matrix m m ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := ρ * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

theorem leftMulSuperop_def (ρ : Matrix m m ℂ) :
    ⇑(leftMulSuperop ρ) = fun X ↦ ρ * X := by rfl

@[simp]
theorem leftMulSuperop_apply (ρ X : Matrix m m ℂ) :
    leftMulSuperop ρ X = ρ * X := by rfl

/-- Right multiplication superoperator `R_ρ(X) = X * ρ` on `Matrix m m ℂ`. -/
def rightMulSuperop (ρ : Matrix m m ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := X * ρ
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

theorem rightMulSuperop_def (ρ : Matrix m m ℂ) :
    ⇑(rightMulSuperop ρ) = fun X ↦ X * ρ := by rfl

@[simp]
theorem rightMulSuperop_apply (ρ X : Matrix m m ℂ) :
    rightMulSuperop ρ X = X * ρ := by rfl

/-- Left and right multiplication superoperators commute: `L_ρ ∘ R_σ = R_σ ∘ L_ρ`. -/
theorem leftMulSuperop_comm_rightMulSuperop (ρ σ : Matrix m m ℂ) :
    leftMulSuperop ρ ∘ₗ rightMulSuperop σ = rightMulSuperop σ ∘ₗ leftMulSuperop ρ := by
  ext X i j; simp [Matrix.mul_assoc]

/-- Inverse right multiplication superoperator `R_ρ⁻¹(X) = X * ρ⁻¹`. -/
def rightMulInvSuperop [DecidableEq m] (ρ : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := X * ρ⁻¹
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

theorem rightMulInvSuperop_def [DecidableEq m] (ρ : Matrix m m ℂ) :
    ⇑(rightMulInvSuperop ρ) = fun X ↦ X * ρ⁻¹ := by rfl

@[simp]
theorem rightMulInvSuperop_apply [DecidableEq m] (ρ X : Matrix m m ℂ) :
    rightMulInvSuperop ρ X = X * ρ⁻¹ := by rfl

/-- The **relative modular operator** `Δ_ρ(X) = ρ * X * ρ⁻¹ = (L_ρ ∘ R_ρ⁻¹)(X)`. -/
def relModularOp [DecidableEq m] (ρ : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := ρ * X * ρ⁻¹
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem relModularOp_def [DecidableEq m] (ρ : Matrix m m ℂ) :
    ⇑(relModularOp ρ) = fun X ↦ ρ * X * ρ⁻¹ := by rfl

@[simp]
theorem relModularOp_apply [DecidableEq m] (ρ X : Matrix m m ℂ) :
    relModularOp ρ X = ρ * X * ρ⁻¹ := by rfl

theorem relModularOp_eq_comp [DecidableEq m] (ρ : Matrix m m ℂ) :
    relModularOp ρ = leftMulSuperop ρ ∘ₗ rightMulInvSuperop ρ := by
  ext X i j; simp [Matrix.mul_assoc]

omit [Fintype m] in
/-- Matrix representation of a linear superoperator `T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`
in the standard matrix-unit basis `Matrix.single q.1 q.2 1`. -/
def superopMatrix {n : Type*} [DecidableEq m]
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (n × n) (m × m) ℂ :=
  Matrix.of fun p q ↦ T (Matrix.single q.1 q.2 (1 : ℂ)) p.1 p.2

omit [Fintype m] in
theorem superopMatrix_def {n : Type*} [DecidableEq m]
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superopMatrix T = Matrix.of fun p q ↦ T (Matrix.single q.1 q.2 (1 : ℂ)) p.1 p.2 := by rfl

omit [Fintype m] in
@[simp]
theorem superopMatrix_apply {n : Type*} [DecidableEq m]
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (p : n × n) (q : m × m) :
    superopMatrix T p q = T (Matrix.single q.1 q.2 (1 : ℂ)) p.1 p.2 := by rfl

private lemma mulVec_superopMatrix_eq {n : Type*} [DecidableEq m]
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) (p : n × n) :
    (superopMatrix T *ᵥ (fun q : m × m ↦ X q.1 q.2)) p = T X p.1 p.2 := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    superopMatrix_apply, mul_comm (X _ _)]

/-- Algebra isomorphism between superoperators on `Matrix m m ℂ` and `Matrix (m × m) (m × m) ℂ`
induced by `superopMatrix`. -/
def superopMatrixEquiv [DecidableEq m] :
    (Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) ≃ₐ[ℂ] Matrix (m × m) (m × m) ℂ where
  toFun := superopMatrix
  invFun A :=
    { toFun := fun X ↦ Matrix.of fun i j ↦ ∑ q : m × m, A (i, j) q * X q.1 q.2
      map_add' := fun X Y ↦ by ext i j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        ext i j; simp only [Matrix.smul_apply, smul_eq_mul, of_apply, RingHom.id_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring }
  left_inv T := by
    ext X i j
    change ∑ q : m × m, T (Matrix.single q.1 q.2 1) i j * X q.1 q.2 = T X i j
    simpa [mulVec, dotProduct] using mulVec_superopMatrix_eq T X (i, j)
  right_inv A := by
    ext p q
    simp only [superopMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hr
      have h0 : Matrix.single q.1 q.2 (1 : ℂ) r.1 r.2 = 0 := by
        simp only [Matrix.single_apply, ite_eq_right_iff, one_ne_zero]
        exact fun ⟨h1, h2⟩ ↦ hr (Prod.ext h1.symm h2.symm)
      rw [h0, mul_zero]
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  map_mul' T₁ T₂ := by
    ext p q
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, superopMatrix_apply, Matrix.mul_apply]
    simpa [mulVec, dotProduct] using
      (mulVec_superopMatrix_eq T₁ (T₂ (Matrix.single q.1 q.2 1)) p).symm
  map_add' _ _ := by ext p q; simp
  commutes' c := by
    ext p q
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      superopMatrix_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have h0 : Matrix.single q.1 q.2 (1 : ℂ) p.1 p.2 = 0 := by
        simp only [Matrix.single_apply, ite_eq_right_iff, one_ne_zero]
        exact fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1.symm h2.symm)
      simp [hpq, h0]

@[simp]
theorem superopMatrixEquiv_apply [DecidableEq m] (T : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) :
    superopMatrixEquiv T = superopMatrix T := by rfl

theorem superopMatrixEquiv_symm_apply [DecidableEq m]
    (A : Matrix (m × m) (m × m) ℂ) (X : Matrix m m ℂ) (i j : m) :
    superopMatrixEquiv.symm A X i j = ∑ q : m × m, A (i, j) q * X q.1 q.2 := by rfl

private lemma trace_single_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (p : n × n) (A : Matrix n n ℂ) :
    ((Matrix.single p.1 p.2 (1 : ℂ))ᴴ * A).trace = A p.1 p.2 := by
  rw [trace_conjTranspose_mul_eq_sum, Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2] <;> simp +contextual [Ne.symm]
  · intro i _ hi; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi]
  · intro hp; exact False.elim (hp (Finset.mem_univ _))

private lemma superopMatrix_conjTranspose_iff {n : Type*} [DecidableEq m] [Fintype n]
    [DecidableEq n] (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (T' : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    superopMatrix T' = (superopMatrix T)ᴴ ↔
      ∀ (U : Matrix n n ℂ) (V : Matrix m m ℂ), (Uᴴ * T V).trace = ((T' U)ᴴ * V).trace := by
  constructor
  · intro h U V
    have hmulV : (fun p : n × n ↦ T V p.1 p.2) =
        superopMatrix T *ᵥ (fun q : m × m ↦ V q.1 q.2) :=
      funext fun p ↦ (mulVec_superopMatrix_eq T V p).symm
    rw [← vec_star_dotProduct_vec, hmulV, dotProduct_mulVec]
    have hvec : (star fun p : n × n ↦ U p.1 p.2) ᵥ* superopMatrix T =
        star (fun q : m × m ↦ T' U q.1 q.2) := by
      have h' := congrArg (· *ᵥ fun p : n × n ↦ U p.1 p.2) h.symm
      ext q
      have hmul : ((superopMatrix T)ᴴ *ᵥ fun p : n × n ↦ U p.1 p.2) q =
          star (((star fun p : n × n ↦ U p.1 p.2) ᵥ* superopMatrix T) q) := by
        simp [mulVec, vecMul, dotProduct, mul_comm]
      rw [h', mulVec_superopMatrix_eq T' U q] at hmul
      exact ((congrArg star hmul).trans (star_star _)).symm
    rw [hvec, vec_star_dotProduct_vec]
  · intro hadj
    ext q p
    simp only [conjTranspose_apply, superopMatrix_apply]
    have h := hadj (Matrix.single p.1 p.2 1) (Matrix.single q.1 q.2 1)
    rw [trace_single_conjTranspose_mul] at h
    have hr : ((T' (Matrix.single p.1 p.2 1))ᴴ * Matrix.single q.1 q.2 (1 : ℂ)).trace =
        star (T' (Matrix.single p.1 p.2 1) q.1 q.2) := by
      have h1 := trace_single_conjTranspose_mul q (T' (Matrix.single p.1 p.2 1))
      have h2 := congrArg star (Matrix.trace_conjTranspose ((T' (Matrix.single p.1 p.2 1))ᴴ *
        Matrix.single q.1 q.2 1))
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, star_star] at h2
      rw [h1] at h2; exact h2.symm
    rw [hr] at h
    exact (star_star _).symm.trans (congrArg star h.symm)

private lemma trace_leftMul_selfAdjoint {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian)
    (X Y : Matrix m m ℂ) :
    ((leftMulSuperop ρ X)ᴴ * Y).trace = (Xᴴ * leftMulSuperop ρ Y).trace := by
  simp only [leftMulSuperop_apply, conjTranspose_mul, hρ.eq, Matrix.mul_assoc]

private lemma trace_rightMul_selfAdjoint {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian)
    (X Y : Matrix m m ℂ) :
    ((rightMulSuperop ρ X)ᴴ * Y).trace = (Xᴴ * rightMulSuperop ρ Y).trace := by
  simp only [rightMulSuperop_apply, conjTranspose_mul, hρ.eq]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm ρ, ← Matrix.mul_assoc, Matrix.mul_assoc]

private lemma trace_relModularOp_selfAdjoint [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (X Y : Matrix m m ℂ) :
    ((relModularOp ρ X)ᴴ * Y).trace = (Xᴴ * relModularOp ρ Y).trace := by
  simp only [relModularOp_apply, conjTranspose_mul, hρ.eq, hρ.inv.eq]
  rw [Matrix.mul_assoc ρ⁻¹ (Xᴴ * ρ) Y, Matrix.trace_mul_comm ρ⁻¹, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

private lemma trace_leftMul_pos {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    {X : Matrix m m ℂ} (hX : X ≠ 0) : 0 < (Xᴴ * leftMulSuperop ρ X).trace.re := by
  have heq : (Xᴴ * leftMulSuperop ρ X).trace = ∑ j : m,
      star (fun i ↦ X i j) ⬝ᵥ ρ *ᵥ (fun i ↦ X i j) := by
    simp only [leftMulSuperop_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      conjTranspose_apply, dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : m, (fun i ↦ X i j₀) ≠ 0 := by
    by_contra h; push Not at h; exact hX (Matrix.ext fun i j ↦ congrFun (h j) i)
  rw [heq, Complex.re_sum]
  exact Finset.sum_pos' (fun j _ ↦ (RCLike.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg
    _)).1) ⟨j₀, Finset.mem_univ j₀, (RCLike.pos_iff.mp (hρ.dotProduct_mulVec_pos hj₀)).1⟩

private lemma trace_rightMul_pos {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    {X : Matrix m m ℂ} (hX : X ≠ 0) : 0 < (Xᴴ * rightMulSuperop ρ X).trace.re := by
  have hXt : Xᴴ ≠ 0 := fun h ↦ hX (by simpa using congrArg conjTranspose h)
  have hpos := trace_leftMul_pos hρ hXt
  rw [rightMulSuperop_apply, Matrix.trace_mul_comm Xᴴ (X * ρ), Matrix.mul_assoc]
  simpa [leftMulSuperop_apply, conjTranspose_conjTranspose] using hpos

private lemma trace_relModularOp_pos [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.PosDef) {X : Matrix m m ℂ} (hX : X ≠ 0) :
    0 < (Xᴴ * relModularOp ρ X).trace.re := by
  set S : Matrix m m ℂ := cfc (fun x ↦ (Real.sqrt x)⁻¹) ρ
  have hSh : S.IsHermitian := (cfc_predicate (fun x ↦ (Real.sqrt x)⁻¹) ρ).isHermitian
  have hXS : X * S ≠ 0 := fun h0 ↦ hX <| by
    have := congrArg (· * cfc Real.sqrt ρ) h0
    simpa only [Matrix.zero_mul, Matrix.mul_assoc, S, cfc_inv_sqrt_mul_sqrt hρ,
      Matrix.mul_one] using this
  have hid : (Xᴴ * relModularOp ρ X).trace = ((X * S)ᴴ * leftMulSuperop ρ (X * S)).trace := by
    simp only [relModularOp_apply, leftMulSuperop_apply, conjTranspose_mul, hSh.eq]
    rw [← cfc_inv_sqrt_mul_cfc_inv_sqrt hρ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm (Xᴴ * ρ * X * S) S]
    simp only [Matrix.mul_assoc]
  rw [hid]; exact trace_leftMul_pos hρ hXS

private lemma superopMatrix_posDef_helper [DecidableEq m]
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hadj : ∀ U V : Matrix m m ℂ, ((T U)ᴴ * V).trace = (Uᴴ * T V).trace)
    (hpos : ∀ X : Matrix m m ℂ, X ≠ 0 → 0 < (Xᴴ * T X).trace.re) :
    (superopMatrix T).PosDef := by
  have hH : (superopMatrix T).IsHermitian := by
    rw [Matrix.IsHermitian]
    exact ((superopMatrix_conjTranspose_iff T T).mpr fun U V ↦ (hadj U V).symm).symm
  refine PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  let X : Matrix m m ℂ := Matrix.of fun i j ↦ v (i, j)
  have hX : X ≠ 0 := fun h0 ↦ hv (funext fun p ↦ congrArg (fun M : Matrix m m ℂ ↦ M p.1 p.2) h0)
  have hdot : star v ⬝ᵥ superopMatrix T *ᵥ v = (Xᴴ * T X).trace := by
    have hmul : superopMatrix T *ᵥ v = fun p : m × m ↦ T X p.1 p.2 :=
      funext (mulVec_superopMatrix_eq T X)
    rw [hmul]; exact vec_star_dotProduct_vec X (T X)
  rw [hdot, RCLike.pos_iff]
  exact ⟨hpos X hX, RCLike.conj_eq_iff_im.mp (by
    rw [← RCLike.star_def, ← Matrix.trace_conjTranspose]; simp [hadj X X])⟩

/-- `superopMatrix (leftMulSuperop ρ)` is positive definite whenever `ρ.PosDef`. -/
theorem superopMatrix_leftMulSuperop_posDef [DecidableEq m] {ρ : Matrix m m ℂ} (hρ : ρ.PosDef) :
    (superopMatrix (leftMulSuperop ρ)).PosDef :=
  superopMatrix_posDef_helper (leftMulSuperop ρ)
    (trace_leftMul_selfAdjoint hρ.isHermitian) (fun _ hX ↦ trace_leftMul_pos hρ hX)

/-- `superopMatrix (rightMulSuperop ρ)` is positive definite whenever `ρ.PosDef`. -/
theorem superopMatrix_rightMulSuperop_posDef [DecidableEq m] {ρ : Matrix m m ℂ} (hρ : ρ.PosDef) :
    (superopMatrix (rightMulSuperop ρ)).PosDef :=
  superopMatrix_posDef_helper (rightMulSuperop ρ)
    (trace_rightMul_selfAdjoint hρ.isHermitian) (fun _ hX ↦ trace_rightMul_pos hρ hX)

/-- `superopMatrix (relModularOp ρ)` is positive definite whenever `ρ.PosDef`. -/
theorem superopMatrix_relModularOp_posDef [DecidableEq m] {ρ : Matrix m m ℂ} (hρ : ρ.PosDef) :
    (superopMatrix (relModularOp ρ)).PosDef :=
  superopMatrix_posDef_helper (relModularOp ρ)
    (trace_relModularOp_selfAdjoint hρ.isHermitian) (fun _ hX ↦ trace_relModularOp_pos hρ hX)

/-- The **Morozova--Chentsov superoperator** `c_f(ρ) = R_ρ⁻¹ ∘ f(Δ_ρ)⁻¹` acting via the
Hermitian continuous functional calculus of `Δ_ρ` on `(Matrix m m ℂ, ⟪·, ·⟫_HS)`. -/
def morozovaChentsovOp [DecidableEq m] (f : ℝ → ℝ) (ρ : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
  rightMulInvSuperop ρ ∘ₗ
    superopMatrixEquiv.symm (cfc (fun t ↦ (f t)⁻¹) (superopMatrixEquiv (relModularOp ρ)))

theorem morozovaChentsovOp_def [DecidableEq m] (f : ℝ → ℝ) (ρ : Matrix m m ℂ) :
    morozovaChentsovOp f ρ = rightMulInvSuperop ρ ∘ₗ
      superopMatrixEquiv.symm (cfc (fun t ↦ (f t)⁻¹) (superopMatrixEquiv (relModularOp ρ))) := by
  rfl

/-- For `ρ.PosDef` and `f > 0` on `(0, ∞)`, `c_f(ρ) = R_ρ⁻¹ ∘ (f(Δ_ρ))⁻¹`. -/
theorem morozovaChentsovOp_eq_comp_inv [DecidableEq m] {f : ℝ → ℝ} {ρ : Matrix m m ℂ}
    (hρ : ρ.PosDef) (hf : ∀ x > 0, 0 < f x) :
    morozovaChentsovOp f ρ = rightMulInvSuperop ρ ∘ₗ
      superopMatrixEquiv.symm (cfc f (superopMatrixEquiv (relModularOp ρ)))⁻¹ := by
  rw [morozovaChentsovOp_def, superopMatrixEquiv_apply,
    cfc_inv_eq_cfc_inv_matrix (superopMatrix_relModularOp_posDef hρ) hf]

/-- The **Petz quantum Fisher form** associated with `f` at `ρ`:
`K_ρ^f(X, Y) = Re Tr(X^* c_f(ρ)(Y))`. -/
def petzForm [DecidableEq m] (f : ℝ → ℝ) (ρ X Y : Matrix m m ℂ) : ℝ :=
  (Xᴴ * morozovaChentsovOp f ρ Y).trace.re

theorem petzForm_def [DecidableEq m] (f : ℝ → ℝ) (ρ X Y : Matrix m m ℂ) :
    petzForm f ρ X Y = (Xᴴ * morozovaChentsovOp f ρ Y).trace.re := by rfl

@[simp]
theorem petzForm_apply [DecidableEq m] (f : ℝ → ℝ) (ρ X Y : Matrix m m ℂ) :
    petzForm f ρ X Y = (Xᴴ * morozovaChentsovOp f ρ Y).trace.re := by rfl

open scoped InnerProductSpace Matrix.Norms.Frobenius in
/-- Hilbert--Schmidt inner-product expression for `petzForm`:
`K_ρ^f(X, Y) = Re ⟪X, c_f(ρ)(Y)⟫_HS`. -/
theorem petzForm_eq_re_frobenius_inner [DecidableEq m] (f : ℝ → ℝ) (ρ X Y : Matrix m m ℂ) :
    petzForm f ρ X Y = (⟪X, morozovaChentsovOp f ρ Y⟫_ℂ).re := by
  rw [petzForm_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- Real quadratic scaling `K_ρ^f(a X, a X) = a² K_ρ^f(X, X)` for all `a : ℝ`. -/
theorem petzForm_smul_self [DecidableEq m] (f : ℝ → ℝ) (ρ X : Matrix m m ℂ) (a : ℝ) :
    petzForm f ρ (a • X) (a • X) = a ^ 2 * petzForm f ρ X X := by
  have hsmul : a • X = (a : ℂ) • X := by ext i j; simp [Complex.real_smul]
  rw [petzForm_def, hsmul]
  simp only [conjTranspose_smul, map_smul, smul_mul_assoc, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq, petzForm_def]

/-- `K_ρ^f(X, Y)` is `ℝ`-linear in `Y`. -/
theorem petzForm_add_right [DecidableEq m] (f : ℝ → ℝ) (ρ X Y Z : Matrix m m ℂ) :
    petzForm f ρ X (Y + Z) = petzForm f ρ X Y + petzForm f ρ X Z := by
  simp [map_add, Matrix.mul_add, Matrix.trace_add]

/-- `K_ρ^f(X, Y)` is `ℝ`-linear in `X`. -/
theorem petzForm_add_left [DecidableEq m] (f : ℝ → ℝ) (ρ X Y Z : Matrix m m ℂ) :
    petzForm f ρ (X + Y) Z = petzForm f ρ X Z + petzForm f ρ Y Z := by
  simp [conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

end Superoperators

end MorozovaChentsov

/-! ### Section 2: Spectral Eigenbasis Expansion and Positive Definiteness -/

section Eigenbasis

variable {m : Type*} [Fintype m] [DecidableEq m]

private def unitaryConjSuperop (U : Matrix m m ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := U * X * Uᴴ
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private lemma superopMatrix_unitaryConjSuperop_conjTranspose (U : Matrix m m ℂ) :
    superopMatrix (unitaryConjSuperop Uᴴ) = (superopMatrix (unitaryConjSuperop U))ᴴ := by
  rw [superopMatrix_conjTranspose_iff]
  intro X Y
  simp only [unitaryConjSuperop, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Uᴴ (Xᴴ * (U * Y))]
  simp only [Matrix.mul_assoc]

private lemma superopMatrix_unitaryConjSuperop_mul_conjTranspose {U : Matrix m m ℂ}
    (hU1 : U * Uᴴ = 1) :
    superopMatrix (unitaryConjSuperop U) * (superopMatrix (unitaryConjSuperop U))ᴴ = 1 := by
  rw [← superopMatrix_unitaryConjSuperop_conjTranspose, ← superopMatrixEquiv_apply,
    ← superopMatrixEquiv_apply, ← map_mul]
  have heq : unitaryConjSuperop U * unitaryConjSuperop Uᴴ = 1 := by
    ext X i j
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, unitaryConjSuperop,
      LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc U, hU1, Matrix.one_mul]
  rw [heq, map_one]

private lemma superopMatrix_unitaryConjSuperop_conjTranspose_mul {U : Matrix m m ℂ}
    (hU2 : Uᴴ * U = 1) :
    (superopMatrix (unitaryConjSuperop U))ᴴ * superopMatrix (unitaryConjSuperop U) = 1 := by
  rw [← superopMatrix_unitaryConjSuperop_conjTranspose, ← superopMatrixEquiv_apply,
    ← superopMatrixEquiv_apply, ← map_mul]
  have heq : unitaryConjSuperop Uᴴ * unitaryConjSuperop U = 1 := by
    ext X i j
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, unitaryConjSuperop,
      LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [hU2, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ, hU2, Matrix.one_mul]
  rw [heq, map_one]

private lemma inv_conj_diagonal_pos {U : Matrix m m ℂ} {d : m → ℝ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hd : ∀ i, 0 < d i) :
    (U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ)⁻¹ =
      U * diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
  have hD : diagonal (fun i ↦ (d i : ℂ)) * diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [(hd i).ne']
    · simp [hij]
  refine inv_eq_right_inv ?_
  calc (U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) *
        (U * diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ)) * Uᴴ)
      = U * (diagonal (fun i ↦ (d i : ℂ)) * (Uᴴ * U) *
          diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU2, Matrix.mul_one, hD, Matrix.mul_one, hU1]

private lemma unitaryConjSuperop_diag_relModularOp
    {ρ U : Matrix m m ℂ} {d : m → ℝ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hd : ∀ i, 0 < d i) (hdiag : ρ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) :
    superopMatrixEquiv (relModularOp ρ) =
      superopMatrix (unitaryConjSuperop U) *
        diagonal (fun p : m × m ↦ ((d p.1 / d p.2 : ℝ) : ℂ)) *
        (superopMatrix (unitaryConjSuperop U))ᴴ := by
  have hρinv : ρ⁻¹ = U * diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    rw [hdiag]; exact inv_conj_diagonal_pos hU1 hU2 hd
  have hcomp : superopMatrix (relModularOp ρ) * superopMatrix (unitaryConjSuperop U) =
      superopMatrix (unitaryConjSuperop U) *
        diagonal (fun p : m × m ↦ ((d p.1 / d p.2 : ℝ) : ℂ)) := by
    ext p q
    rw [← superopMatrixEquiv_apply, ← superopMatrixEquiv_apply, ← map_mul]
    simp only [superopMatrixEquiv_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
      superopMatrix_apply, unitaryConjSuperop, LinearMap.coe_mk, AddHom.coe_mk, relModularOp_apply]
    rw [hρinv, hdiag]
    have hconj : (U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) *
          (U * Matrix.single q.1 q.2 (1 : ℂ) * Uᴴ) *
          (U * diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ)) * Uᴴ) =
        U * (diagonal (fun i ↦ (d i : ℂ)) * Matrix.single q.1 q.2 1 *
          diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU2,
        Matrix.one_mul]
    have hmid : diagonal (fun i ↦ (d i : ℂ)) * Matrix.single q.1 q.2 (1 : ℂ) *
          diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ)) =
        ((d q.1 / d q.2 : ℝ) : ℂ) • Matrix.single q.1 q.2 (1 : ℂ) := by
      ext a b; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases ha : a = q.1
      · subst ha; by_cases hb : b = q.2
        · subst hb; simp [div_eq_mul_inv, Complex.ofReal_mul]
        · simp [Ne.symm hb]
      · simp [Ne.symm ha]
    rw [hconj, hmid, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, mul_comm]
    rfl
  rw [superopMatrixEquiv_apply, ← Matrix.mul_one (superopMatrix (relModularOp ρ)),
    ← superopMatrix_unitaryConjSuperop_mul_conjTranspose hU1, ← Matrix.mul_assoc, hcomp]

private lemma superopMatrixEquiv_symm_diagonal (w : m × m → ℂ) (X : Matrix m m ℂ) (i j : m) :
    superopMatrixEquiv.symm (diagonal w) X i j = w (i, j) * X i j := by
  rw [superopMatrixEquiv_symm_apply, Finset.sum_eq_single (i, j)]
  · simp
  · intro q _ hq; simp [diagonal_apply_ne _ hq.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Eigenbasis action of `c_f(ρ)`**: if `ρ = U diag(d) Uᴴ` with `U` unitary and `d i > 0`,
then `(Uᴴ * c_f(ρ)(X) * U) i j = c_f(d i, d j) * (Uᴴ * X * U) i j`. -/
theorem morozovaChentsovOp_eigenbasis_apply (f : ℝ → ℝ)
    {ρ U : Matrix m m ℂ} {d : m → ℝ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hd : ∀ i, 0 < d i)
    (hdiag : ρ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) (X : Matrix m m ℂ) (i j : m) :
    (Uᴴ * morozovaChentsovOp f ρ X * U) i j =
      (morozovaChentsovFun f (d i) (d j) : ℂ) * (Uᴴ * X * U) i j := by
  have hD : (diagonal (fun p : m × m ↦ ((d p.1 / d p.2 : ℝ) : ℂ))).IsHermitian :=
    isHermitian_diagonal_real _
  have hcfc : cfc (fun t ↦ (f t)⁻¹) (superopMatrixEquiv (relModularOp ρ)) =
      superopMatrix (unitaryConjSuperop U) *
        diagonal (fun p : m × m ↦ (((f (d p.1 / d p.2))⁻¹ : ℝ) : ℂ)) *
        (superopMatrix (unitaryConjSuperop U))ᴴ := by
    rw [unitaryConjSuperop_diag_relModularOp hU1 hU2 hd hdiag, cfc_conj_unitary_mul hD
      (superopMatrix_unitaryConjSuperop_mul_conjTranspose hU1)
      (superopMatrix_unitaryConjSuperop_conjTranspose_mul hU2) (fun t ↦ (f t)⁻¹),
      cfc_diagonal_real]
  have hsymm : superopMatrixEquiv.symm (cfc (fun t ↦ (f t)⁻¹)
      (superopMatrixEquiv (relModularOp ρ))) X =
      U * (Matrix.of fun a b ↦ (((f (d a / d b))⁻¹ : ℝ) : ℂ) * (Uᴴ * X * U) a b) * Uᴴ := by
    have hV_eq : superopMatrix (unitaryConjSuperop U) =
        superopMatrixEquiv (unitaryConjSuperop U) := rfl
    have hVH_eq : (superopMatrix (unitaryConjSuperop U))ᴴ =
        superopMatrixEquiv (unitaryConjSuperop Uᴴ) :=
      (superopMatrix_unitaryConjSuperop_conjTranspose U).symm
    rw [hcfc, map_mul, map_mul, hVH_eq, hV_eq,
      superopMatrixEquiv.symm_apply_apply, superopMatrixEquiv.symm_apply_apply]
    change unitaryConjSuperop U (superopMatrixEquiv.symm
      (diagonal (fun p : m × m ↦ (((f (d p.1 / d p.2))⁻¹ : ℝ) : ℂ)))
      (unitaryConjSuperop Uᴴ X)) = _
    simp only [unitaryConjSuperop, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_conjTranspose]
    congr 2; ext a b; rw [Matrix.of_apply, superopMatrixEquiv_symm_diagonal]
  have hρinv : ρ⁻¹ = U * diagonal (fun k ↦ (((d k)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    rw [hdiag]; exact inv_conj_diagonal_pos hU1 hU2 hd
  have hconj : Uᴴ * morozovaChentsovOp f ρ X * U =
      (Matrix.of fun a b ↦ (((f (d a / d b))⁻¹ : ℝ) : ℂ) * (Uᴴ * X * U) a b) *
        diagonal (fun k ↦ (((d k)⁻¹ : ℝ) : ℂ)) := by
    rw [morozovaChentsovOp_def, LinearMap.comp_apply, rightMulInvSuperop_apply, hsymm, hρinv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  rw [hconj, Matrix.mul_diagonal, Matrix.of_apply, morozovaChentsovFun_apply, one_div, mul_inv]
  push_cast; ring

private lemma trace_conjTranspose_conj_unitary {U X Y : Matrix m m ℂ} (hU1 : U * Uᴴ = 1) :
    ((Uᴴ * X * U)ᴴ * (Uᴴ * Y * U)).trace = (Xᴴ * Y).trace := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U, hU1, Matrix.one_mul, Matrix.trace_mul_comm Uᴴ (Xᴴ * (Y * U)),
    Matrix.mul_assoc Xᴴ, Matrix.mul_assoc Y U Uᴴ, hU1, Matrix.mul_one]

/-- **Eigenbasis expansion of `petzForm`**: if `ρ = U diag(d) Uᴴ` with `U` unitary and `d i > 0`,
then `K_ρ^f(X, X) = ∑ i, ∑ j, c_f(d i, d j) * ‖(Uᴴ * X * U) i j‖ ^ 2`. -/
theorem petzForm_eigenbasis_eq_sum (f : ℝ → ℝ) {ρ U : Matrix m m ℂ} {d : m → ℝ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hd : ∀ i, 0 < d i)
    (hdiag : ρ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) (X : Matrix m m ℂ) :
    petzForm f ρ X X = ∑ i : m, ∑ j : m,
      morozovaChentsovFun f (d i) (d j) * ‖(Uᴴ * X * U) i j‖ ^ 2 := by
  rw [petzForm_def, ← trace_conjTranspose_conj_unitary (Y := morozovaChentsovOp f ρ X) hU1,
    trace_conjTranspose_mul_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [morozovaChentsovOp_eigenbasis_apply f hU1 hU2 hd hdiag X i j]
  have hmul : star ((Uᴴ * X * U) i j) *
      ((morozovaChentsovFun f (d i) (d j) : ℂ) * (Uᴴ * X * U) i j) =
      ((morozovaChentsovFun f (d i) (d j) * ‖(Uᴴ * X * U) i j‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : star ((Uᴴ * X * U) i j) * (Uᴴ * X * U) i j =
        ((‖(Uᴴ * X * U) i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [mul_left_comm, hnorm, Complex.ofReal_mul]
  rw [hmul, Complex.ofReal_re]

private lemma spectral_unitary_mul {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    (hρ.eigenvectorUnitary : Matrix m m ℂ) * (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hρ.eigenvectorUnitary

private lemma spectral_conj_mul {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ * (hρ.eigenvectorUnitary : Matrix m m ℂ) = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hρ.eigenvectorUnitary

private lemma spectral_diag_eq {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    ρ = (hρ.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (fun i ↦ (hρ.eigenvalues i : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def,
    star_eq_conjTranspose] using hρ.spectral_theorem

private lemma eq_of_conj_unitary_eq {U A B : Matrix m m ℂ} (hU1 : U * Uᴴ = 1)
    (h : Uᴴ * A * U = Uᴴ * B * U) : A = B := by
  calc A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Uᴴ * B * U) * Uᴴ := by rw [h]
    _ = (U * Uᴴ) * B * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

/-- **Spectral-theorem eigenbasis expansion of `petzForm`** for `ρ.PosDef`. -/
theorem petzForm_eq_sum_eigenvalues (f : ℝ → ℝ) {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    (X : Matrix m m ℂ) :
    let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
    petzForm f ρ X X = ∑ i : m, ∑ j : m,
      morozovaChentsovFun f (hρ.isHermitian.eigenvalues i) (hρ.isHermitian.eigenvalues j) *
        ‖(Uᴴ * X * U) i j‖ ^ 2 :=
  petzForm_eigenbasis_eq_sum f (spectral_unitary_mul hρ.isHermitian)
    (spectral_conj_mul hρ.isHermitian) hρ.eigenvalues_pos (spectral_diag_eq hρ.isHermitian) X

/-- Symmetry of the Petz bilinear form `K_ρ^f(X, Y) = K_ρ^f(Y, X)` for all `ρ.PosDef`
and `f : ℝ → ℝ`. -/
theorem petzForm_comm (f : ℝ → ℝ) {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    (X Y : Matrix m m ℂ) :
    petzForm f ρ X Y = petzForm f ρ Y X := by
  let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  have hexp : ∀ A B : Matrix m m ℂ,
      petzForm f ρ A B = ∑ i : m, ∑ j : m,
        morozovaChentsovFun f (hρ.isHermitian.eigenvalues i) (hρ.isHermitian.eigenvalues j) *
          (star ((Uᴴ * A * U) i j) * (Uᴴ * B * U) i j).re := fun A B ↦ by
    rw [petzForm_def, ← trace_conjTranspose_conj_unitary (Y := morozovaChentsovOp f ρ B)
      (spectral_unitary_mul hρ.isHermitian), trace_conjTranspose_mul_eq_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [morozovaChentsovOp_eigenbasis_apply f (spectral_unitary_mul hρ.isHermitian)
      (spectral_conj_mul hρ.isHermitian) hρ.eigenvalues_pos (spectral_diag_eq hρ.isHermitian)
      B i j, mul_left_comm, Complex.re_ofReal_mul]
  rw [hexp X Y, hexp Y X]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [← Complex.conj_re, ← Complex.star_def]; simp [mul_comm]

/-- Real homogeneity in the right argument: `K_ρ^f(X, a Y) = a * K_ρ^f(X, Y)`. -/
theorem petzForm_smul_right (f : ℝ → ℝ) (ρ X Y : Matrix m m ℂ) (a : ℝ) :
    petzForm f ρ X (a • Y) = a * petzForm f ρ X Y := by
  have hsmul : a • Y = (a : ℂ) • Y := by ext i j; simp [Complex.real_smul]
  rw [petzForm_def, hsmul]
  simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, petzForm_def]

/-- Real homogeneity in the left argument: `K_ρ^f(a X, Y) = a * K_ρ^f(X, Y)`. -/
theorem petzForm_smul_left (f : ℝ → ℝ) (ρ X Y : Matrix m m ℂ) (a : ℝ) :
    petzForm f ρ (a • X) Y = a * petzForm f ρ X Y := by
  have hsmul : a • X = (a : ℂ) • X := by ext i j; simp [Complex.real_smul]
  rw [petzForm_def, hsmul]
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, petzForm_def]

/-- Nonnegativity of `petzForm`: if `ρ.PosDef` and `0 ≤ f x` on `(0, ∞)`, then
`0 ≤ K_ρ^f(X, X)`. -/
theorem petzForm_nonneg {f : ℝ → ℝ} (hf : ∀ x > 0, 0 ≤ f x) {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    (X : Matrix m m ℂ) :
    0 ≤ petzForm f ρ X X := by
  rw [petzForm_eq_sum_eigenvalues f hρ X]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _)
  rw [morozovaChentsovFun_apply, one_div]
  exact inv_nonneg.mpr (mul_nonneg (hρ.eigenvalues_pos j).le
    (hf _ (div_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j))))

/-- Strict positivity of `petzForm`: if `ρ.PosDef`, `0 < f x` on `(0, ∞)`, and `X ≠ 0`, then
`0 < K_ρ^f(X, X)`. -/
theorem petzForm_pos {f : ℝ → ℝ} (hf : ∀ x > 0, 0 < f x) {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    {X : Matrix m m ℂ} (hX : X ≠ 0) :
    0 < petzForm f ρ X X := by
  let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  have hUXU : Uᴴ * X * U ≠ 0 := fun h0 ↦ hX <| eq_of_conj_unitary_eq
    (spectral_unitary_mul hρ.isHermitian)
    (by simpa only [Matrix.mul_zero, Matrix.zero_mul] using h0)
  have hex : ∃ i j : m, (Uᴴ * X * U) i j ≠ 0 := by
    by_contra h; push Not at h; exact hUXU (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hterm : ∀ i j : m, 0 ≤ morozovaChentsovFun f (hρ.isHermitian.eigenvalues i)
      (hρ.isHermitian.eigenvalues j) * ‖(Uᴴ * X * U) i j‖ ^ 2 := fun i j ↦
    mul_nonneg (morozovaChentsovFun_pos (hρ.eigenvalues_pos j)
      (hf _ (div_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j)))).le (sq_nonneg _)
  rw [petzForm_eq_sum_eigenvalues f hρ X]
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ hterm i₀ j) ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
  exact mul_pos (morozovaChentsovFun_pos (hρ.eigenvalues_pos j₀)
    (hf _ (div_pos (hρ.eigenvalues_pos i₀) (hρ.eigenvalues_pos j₀))))
    (sq_pos_of_pos (norm_pos_iff.mpr hij₀))

/-- Positive scalar rescalings of `petzForm` remain strictly positive definite. -/
theorem petzForm_pos_of_pos_smul {f : ℝ → ℝ} (hf : ∀ x > 0, 0 < f x) {ρ : Matrix m m ℂ}
    (hρ : ρ.PosDef) {a : ℝ} (ha : 0 < a) {X : Matrix m m ℂ} (hX : X ≠ 0) :
    0 < a * petzForm f ρ X X :=
  mul_pos ha (petzForm_pos hf hρ hX)

end Eigenbasis

/-! ### Section 3: Data-Processing Monotonicity under CPTP Maps -/

section DataProcessing

private def krausChan {m n ι : Type*} [Fintype n] [Fintype ι]
    (L : ι → Matrix m n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun A := ∑ s : ι, L s * A * (L s)ᴴ
  map_add' _ _ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

private def krausAdj {m n ι : Type*} [Fintype m] [Fintype ι]
    (L : ι → Matrix m n ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := ∑ s : ι, (L s)ᴴ * Y * L s
  map_add' _ _ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

private lemma krausAdj_conjTranspose {m n ι : Type*} [Fintype m] [Fintype ι]
    (L : ι → Matrix m n ℂ) (Y : Matrix m m ℂ) :
    krausAdj L (Yᴴ) = (krausAdj L Y)ᴴ := by
  simp only [krausAdj, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma trace_mul_krausChan {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (L : ι → Matrix m n ℂ) (Y : Matrix m m ℂ) (A : Matrix n n ℂ) :
    (Y * krausChan L A).trace = (krausAdj L Y * A).trace := by
  simp only [krausChan, krausAdj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Matrix.mul_assoc Y (L s * A), Matrix.trace_mul_comm (Y * (L s * A)) (L s)ᴴ]
  simp only [Matrix.mul_assoc]

private lemma krausAdj_kadison_schwarz {m n ι : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype ι] {L : ι → Matrix m n ℂ} (hL : ∑ s : ι, (L s)ᴴ * L s = 1) (Z : Matrix m m ℂ) :
    (krausAdj L (Zᴴ * Z) - (krausAdj L Z)ᴴ * krausAdj L Z).PosSemidef := by
  let W := krausAdj L Z
  have hsum : krausAdj L (Zᴴ * Z) - Wᴴ * W =
      ∑ s : ι, (Z * L s - L s * W)ᴴ * (Z * L s - L s * W) := by
    have hterm : ∀ s : ι, (Z * L s - L s * W)ᴴ * (Z * L s - L s * W) =
        (L s)ᴴ * (Zᴴ * Z) * L s - Wᴴ * ((L s)ᴴ * Z * L s) -
          ((L s)ᴴ * Zᴴ * L s) * W + Wᴴ * ((L s)ᴴ * L s) * W := fun s ↦ by
      simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ s : ι, (L s)ᴴ * (Zᴴ * Z) * L s = krausAdj L (Zᴴ * Z) := rfl
    have h2 : ∑ s : ι, Wᴴ * ((L s)ᴴ * Z * L s) = Wᴴ * W := by rw [← Matrix.mul_sum]; rfl
    have h3 : ∑ s : ι, ((L s)ᴴ * Zᴴ * L s) * W = Wᴴ * W := by
      rw [← Matrix.sum_mul]; congr 1; exact krausAdj_conjTranspose L Z
    have h4 : ∑ s : ι, Wᴴ * ((L s)ᴴ * L s) * W = Wᴴ * W := by
      have h4' : ∀ s : ι, Wᴴ * ((L s)ᴴ * L s) * W = Wᴴ * ((L s)ᴴ * L s * W) := fun _ ↦
        Matrix.mul_assoc _ _ _
      simp_rw [h4', ← Matrix.mul_sum, ← Matrix.sum_mul, hL, Matrix.one_mul]
    rw [h1, h2, h3, h4]
    abel
  rw [hsum]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun s _ ↦ posSemidef_conjTranspose_mul_self _

private lemma posSemidef_trace_mul_nonneg {p : Type*} [Fintype p]
    {A D : Matrix p p ℂ} (hA : A.PosDef) (hD : D.PosSemidef) :
    0 ≤ (A * D).trace.re := by
  classical
  let S := cfc Real.sqrt A
  have hSh : S.IsHermitian := (cfc_predicate Real.sqrt A).isHermitian
  have htr : (A * D).trace = (Sᴴ * D * S).trace := by
    rw [← cfc_sqrt_mul_cfc_sqrt hA, Matrix.mul_assoc S S D, Matrix.trace_mul_comm S (S * D)]
    nth_rw 1 [← hSh.eq]
  have hSD : (Sᴴ * D * S).PosSemidef := hD.conjTranspose_mul_mul_same S
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hdiag : (Sᴴ * D * S) i i =
      star (Pi.single i (1 : ℂ)) ⬝ᵥ (Sᴴ * D * S) *ᵥ Pi.single i (1 : ℂ) := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [hdiag]
  exact (RCLike.nonneg_iff.mp (hSD.dotProduct_mulVec_nonneg (Pi.single i 1))).1

private lemma isHermitian_dotProduct_mulVec_im_zero {p : Type*} [Fintype p]
    {A : Matrix p p ℂ} (hA : A.IsHermitian) (v : p → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  refine (RCLike.conj_eq_iff_im (K := ℂ)).mp ?_
  calc star (star v ⬝ᵥ A *ᵥ v)
      = ∑ i, star ((A *ᵥ v) i) * v i := by simp [dotProduct, star_sum, mul_comm]
    _ = ∑ i, ∑ j, star (v j) * A j i * v i := Finset.sum_congr rfl fun i _ ↦ by
        simp only [mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← hA.apply j i]; ring
    _ = star v ⬝ᵥ A *ᵥ v := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma petzForm_eq_dotProduct_cfc {m : Type*} [Fintype m] [DecidableEq m]
    (f : ℝ → ℝ) {σ : Matrix m m ℂ} (hσ : σ.PosDef) (Z : Matrix m m ℂ) :
    let S := cfc (fun x ↦ (Real.sqrt x)⁻¹) σ
    let w : m × m → ℂ := fun p ↦ (Z * S) p.1 p.2
    petzForm f σ Z Z =
      (star w ⬝ᵥ cfc (fun x ↦ (f x)⁻¹) (superopMatrix (relModularOp σ)) *ᵥ w).re := by
  intro S w
  have hSh : S.IsHermitian := (cfc_predicate (fun x ↦ (Real.sqrt x)⁻¹) σ).isHermitian
  have hS_comm : S * σ⁻¹ = σ⁻¹ * S := by
    rw [← cfc_inv_sqrt_mul_cfc_inv_sqrt hσ, ← Matrix.mul_assoc]
  have hrel_comm : superopMatrix (relModularOp σ) * superopMatrix (rightMulSuperop S) =
      superopMatrix (rightMulSuperop S) * superopMatrix (relModularOp σ) := by
    rw [← superopMatrixEquiv_apply, ← superopMatrixEquiv_apply, ← map_mul, ← map_mul]
    congr 1; ext M i j
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, relModularOp_apply,
      rightMulSuperop_apply, Matrix.mul_assoc, hS_comm]
  have hrelH : (superopMatrix (relModularOp σ)).IsHermitian :=
    (superopMatrix_relModularOp_posDef hσ).isHermitian
  have hcfc_comm := hrelH.cfc_mul_eq_mul_cfc hrelH hrel_comm (fun x ↦ (f x)⁻¹)
  let T : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
    superopMatrixEquiv.symm (cfc (fun x ↦ (f x)⁻¹) (superopMatrix (relModularOp σ)))
  have hT_comm : T (Z * S) = T Z * S := by
    change T (rightMulSuperop S Z) = rightMulSuperop S (T Z)
    have hcomp : T ∘ₗ rightMulSuperop S = rightMulSuperop S ∘ₗ T := by
      apply superopMatrixEquiv.injective
      change superopMatrixEquiv (T * rightMulSuperop S) = superopMatrixEquiv (rightMulSuperop S * T)
      rw [map_mul, map_mul, show superopMatrixEquiv T =
        cfc (fun x ↦ (f x)⁻¹) (superopMatrix (relModularOp σ)) from
        superopMatrixEquiv.apply_symm_apply _]
      exact hcfc_comm
    exact LinearMap.congr_fun hcomp Z
  have hvec : cfc (fun x ↦ (f x)⁻¹) (superopMatrix (relModularOp σ)) *ᵥ w =
      fun p : m × m ↦ (T Z * S) p.1 p.2 := by
    have hT_eq : cfc (fun x ↦ (f x)⁻¹) (superopMatrix (relModularOp σ)) = superopMatrix T :=
      (superopMatrixEquiv.apply_symm_apply _).symm
    ext p; rw [hT_eq, mulVec_superopMatrix_eq T (Z * S) p, hT_comm]
  rw [hvec, vec_star_dotProduct_vec]
  have htr : ((Z * S)ᴴ * (T Z * S)).trace = (Zᴴ * morozovaChentsovOp f σ Z).trace := by
    rw [conjTranspose_mul, hSh.eq, Matrix.mul_assoc S Zᴴ (T Z * S),
      Matrix.trace_mul_comm S (Zᴴ * (T Z * S)), Matrix.mul_assoc Zᴴ (T Z * S) S,
      Matrix.mul_assoc (T Z) S S, show S * S = σ⁻¹ from cfc_inv_sqrt_mul_cfc_inv_sqrt hσ]
    rfl
  rw [htr, petzForm_def]

private lemma inv_sqrt_mul_self_mul_inv_sqrt {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℂ} (hA : A.PosDef) :
    cfc (fun x ↦ (Real.sqrt x)⁻¹) A * A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A = 1 := by
  calc cfc (fun x ↦ (Real.sqrt x)⁻¹) A * A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A
      = (cfc (fun x ↦ (Real.sqrt x)⁻¹) A * cfc Real.sqrt A) *
          (cfc Real.sqrt A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A) := by
          nth_rw 2 [← cfc_sqrt_mul_cfc_sqrt hA]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [cfc_inv_sqrt_mul_sqrt hA, cfc_sqrt_mul_inv_sqrt hA, Matrix.mul_one]

private lemma sqrt_mul_inv_mul_sqrt {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℂ} (hA : A.PosDef) :
    cfc Real.sqrt A * A⁻¹ * cfc Real.sqrt A = 1 := by
  calc cfc Real.sqrt A * A⁻¹ * cfc Real.sqrt A
      = (cfc Real.sqrt A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A) *
          (cfc (fun x ↦ (Real.sqrt x)⁻¹) A * cfc Real.sqrt A) := by
          rw [← cfc_inv_sqrt_mul_cfc_inv_sqrt hA]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [cfc_sqrt_mul_inv_sqrt hA, cfc_inv_sqrt_mul_sqrt hA, Matrix.mul_one]

/-- **Data-processing monotonicity (Kraus form)**: for any operator monotone `f > 0` on `(0, ∞)`
and any trace-preserving finite Kraus channel `Φ(A) = ∑ s, L s * A * (L s)ᴴ` between matrix
algebras, `K_{Φ(ρ)}^f(Φ(X), Φ(X)) ≤ K_ρ^f(X, X)` whenever `ρ > 0` and `Φ(ρ) > 0`. -/
theorem petzForm_map_le_of_kraus {n m ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] {f : ℝ → ℝ} (hf : OperatorMonotone f)
    (hfpos : ∀ x > 0, 0 < f x) (L : ι → Matrix m n ℂ) (hL : ∑ s : ι, (L s)ᴴ * L s = 1)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (hΦρ : (∑ s : ι, L s * ρ * (L s)ᴴ).PosDef)
    (X : Matrix n n ℂ) :
    petzForm f (∑ s : ι, L s * ρ * (L s)ᴴ) (∑ s : ι, L s * X * (L s)ᴴ)
        (∑ s : ι, L s * X * (L s)ᴴ) ≤
      petzForm f ρ X X := by
  let Φρ : Matrix m m ℂ := krausChan L ρ
  let Sρ : Matrix n n ℂ := cfc Real.sqrt ρ
  let SρInv : Matrix n n ℂ := cfc (fun x ↦ (Real.sqrt x)⁻¹) ρ
  let SΦInv : Matrix m m ℂ := cfc (fun x ↦ (Real.sqrt x)⁻¹) Φρ
  have hSρH : Sρ.IsHermitian := (cfc_predicate Real.sqrt ρ).isHermitian
  have hSΦInvH : SΦInv.IsHermitian := (cfc_predicate (fun x ↦ (Real.sqrt x)⁻¹) Φρ).isHermitian
  have hΦρ' : Φρ.PosDef := hΦρ
  let K0 : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun η ↦ krausAdj L (η * SΦInv) * Sρ
      map_add' := fun _ _ ↦ by simp only [Matrix.add_mul, map_add]
      map_smul' := fun _ _ ↦ by simp only [Matrix.smul_mul, map_smul, RingHom.id_apply] }
  let K0adj : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun ξ ↦ krausChan L (ξ * Sρ) * SΦInv
      map_add' := fun _ _ ↦ by simp only [Matrix.add_mul, map_add]
      map_smul' := fun _ _ ↦ by simp only [Matrix.smul_mul, map_smul, RingHom.id_apply] }
  let K : Matrix (n × n) (m × m) ℂ := superopMatrix K0
  have hKadj : superopMatrix K0adj = Kᴴ := by
    rw [superopMatrix_conjTranspose_iff K0 K0adj]
    intro U V
    change (Uᴴ * (krausAdj L (V * SΦInv) * Sρ)).trace = ((krausChan L (U * Sρ) * SΦInv)ᴴ * V).trace
    have hc : (krausChan L (U * Sρ))ᴴ = krausChan L ((U * Sρ)ᴴ) := by
      simp only [krausChan, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sum, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc (Uᴴ * (krausAdj L (V * SΦInv) * Sρ)).trace
        = ((U * Sρ)ᴴ * krausAdj L (V * SΦInv)).trace := by
            rw [← Matrix.mul_assoc Uᴴ, Matrix.trace_mul_comm (Uᴴ * _) Sρ,
              conjTranspose_mul, hSρH.eq, Matrix.mul_assoc Sρ Uᴴ]
      _ = (krausChan L ((U * Sρ)ᴴ) * (V * SΦInv)).trace := by
            rw [Matrix.trace_mul_comm _ (krausAdj L _), ← trace_mul_krausChan,
              Matrix.trace_mul_comm]
      _ = ((krausChan L (U * Sρ) * SΦInv)ᴴ * V).trace := by
            rw [← hc, Matrix.trace_mul_comm (krausChan L (U * Sρ))ᴴ, Matrix.mul_assoc V,
              Matrix.trace_mul_comm V, conjTranspose_mul, hSΦInvH.eq, Matrix.mul_assoc]
  let A : Matrix (m × m) (m × m) ℂ := superopMatrix (relModularOp Φρ)
  let B : Matrix (n × n) (n × n) ℂ := superopMatrix (relModularOp ρ)
  have hA : A.PosDef := superopMatrix_relModularOp_posDef hΦρ'
  have hB : B.PosDef := superopMatrix_relModularOp_posDef hρ
  have hK1 : (1 - Kᴴ * K).PosSemidef := by
    have hH : (1 - Kᴴ * K).IsHermitian :=
      isHermitian_one.sub (posSemidef_conjTranspose_mul_self K).isHermitian
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    let η : Matrix m m ℂ := Matrix.of fun i j ↦ v (i, j)
    let Y : Matrix m m ℂ := η * SΦInv
    have hKv : K *ᵥ v = fun p : n × n ↦ K0 η p.1 p.2 := funext (mulVec_superopMatrix_eq K0 η)
    have h1 : star v ⬝ᵥ (1 - Kᴴ * K) *ᵥ v = (ηᴴ * η).trace - ((K0 η)ᴴ * K0 η).trace := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub, ← vec_star_dotProduct_vec η η]
      congr 1; rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star, hKv,
        vec_star_dotProduct_vec]
    have hK0norm : ((K0 η)ᴴ * K0 η).trace = (ρ * ((krausAdj L Y)ᴴ * krausAdj L Y)).trace := by
      change ((krausAdj L Y * Sρ)ᴴ * (krausAdj L Y * Sρ)).trace = _
      rw [conjTranspose_mul, hSρH.eq, Matrix.mul_assoc Sρ, Matrix.trace_mul_comm Sρ]
      simp only [Matrix.mul_assoc]
      rw [show Sρ * Sρ = ρ from cfc_sqrt_mul_cfc_sqrt hρ, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm _ ρ]
    have hηnorm : (ηᴴ * η).trace = (ρ * krausAdj L (Yᴴ * Y)).trace := by
      have hid : SΦInv * Φρ * SΦInv = 1 := inv_sqrt_mul_self_mul_inv_sqrt hΦρ'
      have hmid : (Φρ * (Yᴴ * Y)).trace = (ηᴴ * η).trace := by
        calc (Φρ * (Yᴴ * Y)).trace
            = (Φρ * (SΦInv * (ηᴴ * η)) * SΦInv).trace := by
                simp only [Y, conjTranspose_mul, hSΦInvH.eq, Matrix.mul_assoc]
          _ = ((SΦInv * Φρ * SΦInv) * (ηᴴ * η)).trace := by
                rw [Matrix.trace_mul_comm (Φρ * _) SΦInv, ← Matrix.mul_assoc SΦInv Φρ,
                  ← Matrix.mul_assoc (SΦInv * Φρ) SΦInv]
          _ = (ηᴴ * η).trace := by rw [hid, Matrix.one_mul]
      rw [← hmid, Matrix.trace_mul_comm ρ, ← trace_mul_krausChan L (Yᴴ * Y) ρ,
        Matrix.trace_mul_comm _ Φρ]
    refine RCLike.nonneg_iff.mpr ⟨?_, isHermitian_dotProduct_mulVec_im_zero hH v⟩
    rw [h1, hηnorm, hK0norm, ← Matrix.trace_sub, ← Matrix.mul_sub]
    exact posSemidef_trace_mul_nonneg hρ (krausAdj_kadison_schwarz hL Y)
  have hK2 : (A - Kᴴ * B * K).PosSemidef := by
    have hH : (A - Kᴴ * B * K).IsHermitian :=
      hA.isHermitian.sub (by simpa only [Matrix.mul_assoc] using
        isHermitian_conjTranspose_mul_mul K hB.isHermitian)
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    let η : Matrix m m ℂ := Matrix.of fun i j ↦ v (i, j)
    let Y : Matrix m m ℂ := η * SΦInv
    have hAv : A *ᵥ v = fun q : m × m ↦ relModularOp Φρ η q.1 q.2 :=
      funext (mulVec_superopMatrix_eq (relModularOp Φρ) η)
    have hKv : K *ᵥ v = fun p : n × n ↦ K0 η p.1 p.2 := funext (mulVec_superopMatrix_eq K0 η)
    have hBKv : B *ᵥ (K *ᵥ v) = fun p : n × n ↦ relModularOp ρ (K0 η) p.1 p.2 :=
      funext fun p ↦ by rw [hKv]; exact mulVec_superopMatrix_eq (relModularOp ρ) (K0 η) p
    have hdot2 : star v ⬝ᵥ (A - Kᴴ * B * K) *ᵥ v =
        (ηᴴ * relModularOp Φρ η).trace - ((K0 η)ᴴ * relModularOp ρ (K0 η)).trace := by
      rw [sub_mulVec, dotProduct_sub, hAv]
      congr 1
      · exact vec_star_dotProduct_vec η _
      · simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        rw [dotProduct_mulVec, vecMul_conjTranspose, star_star, hBKv, hKv, vec_star_dotProduct_vec]
    have hlhs : (ηᴴ * relModularOp Φρ η).trace = (ρ * krausAdj L ((Yᴴ)ᴴ * Yᴴ)).trace := by
      rw [conjTranspose_conjTranspose, Matrix.trace_mul_comm ρ, ← trace_mul_krausChan L (Y * Yᴴ) ρ,
        Matrix.trace_mul_comm (Y * Yᴴ) Φρ]
      simp only [Y, conjTranspose_mul, hSΦInvH.eq, relModularOp_apply, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc SΦInv SΦInv ηᴴ,
        show SΦInv * SΦInv = Φρ⁻¹ from cfc_inv_sqrt_mul_cfc_inv_sqrt hΦρ', Matrix.trace_mul_comm ηᴴ]
      simp only [Matrix.mul_assoc]
    have hrhs : ((K0 η)ᴴ * relModularOp ρ (K0 η)).trace =
        (ρ * ((krausAdj L (Yᴴ))ᴴ * krausAdj L (Yᴴ))).trace := by
      have hidS : Sρ * (ρ⁻¹ * Sρ) = 1 := by
        simpa only [Matrix.mul_assoc] using sqrt_mul_inv_mul_sqrt hρ
      have hc : krausAdj L Y = (krausAdj L (Yᴴ))ᴴ := by
        rw [← krausAdj_conjTranspose, conjTranspose_conjTranspose]
      change ((krausAdj L Y * Sρ)ᴴ * relModularOp ρ (krausAdj L Y * Sρ)).trace = _
      simp only [relModularOp_apply, conjTranspose_mul, hSρH.eq]
      rw [Matrix.mul_assoc Sρ (krausAdj L Y)ᴴ, Matrix.trace_mul_comm Sρ]
      simp only [Matrix.mul_assoc]
      rw [hidS, Matrix.mul_one, Matrix.trace_mul_comm (krausAdj L Y)ᴴ, Matrix.mul_assoc ρ,
        ← krausAdj_conjTranspose L Y, hc]
    refine RCLike.nonneg_iff.mpr ⟨?_, isHermitian_dotProduct_mulVec_im_zero hH v⟩
    rw [hdot2, hlhs, hrhs, ← Matrix.trace_sub, ← Matrix.mul_sub]
    exact posSemidef_trace_mul_nonneg hρ (krausAdj_kadison_schwarz hL (Yᴴ))
  have hcfc := hf.cfc_inv_conj_le hA hB hK1 hK2 hfpos
  let w : n × n → ℂ := fun p ↦ (X * SρInv) p.1 p.2
  have hnonneg := (RCLike.nonneg_iff.mp (hcfc.dotProduct_mulVec_nonneg w)).1
  rw [RCLike.re_to_complex, sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at hnonneg
  have hu : Kᴴ *ᵥ w = fun q : m × m ↦ (krausChan L X * SΦInv) q.1 q.2 := by
    ext q; rw [← hKadj, mulVec_superopMatrix_eq K0adj (X * SρInv) q]
    change (krausChan L (X * SρInv * Sρ) * SΦInv) q.1 q.2 = _
    rw [Matrix.mul_assoc X SρInv Sρ, show SρInv * Sρ = 1 from cfc_inv_sqrt_mul_sqrt hρ,
      Matrix.mul_one]
  have hleft : star w ⬝ᵥ (K * cfc (fun x ↦ (f x)⁻¹) A * Kᴴ) *ᵥ w =
      star (Kᴴ *ᵥ w) ⬝ᵥ cfc (fun x ↦ (f x)⁻¹) A *ᵥ (Kᴴ *ᵥ w) := by
    rw [Matrix.mul_assoc K, ← mulVec_mulVec (M := K), dotProduct_mulVec]
    nth_rw 1 [← conjTranspose_conjTranspose K]
    rw [vecMul_conjTranspose, star_star, ← mulVec_mulVec (M := cfc (fun x ↦ (f x)⁻¹) A)]
  have h1 := petzForm_eq_dotProduct_cfc f hΦρ' (krausChan L X)
  have h2 := petzForm_eq_dotProduct_cfc f hρ X
  dsimp only at h1 h2; rw [hleft, hu] at hnonneg
  change petzForm f Φρ (krausChan L X) (krausChan L X) ≤ petzForm f ρ X X
  rwa [h1, h2]

/-- Positive scalar rescalings preserve Kraus-channel data-processing monotonicity. -/
theorem smul_petzForm_map_le_of_kraus {n m ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ι] {f : ℝ → ℝ} (hf : OperatorMonotone f)
    (hfpos : ∀ x > 0, 0 < f x) (L : ι → Matrix m n ℂ) (hL : ∑ s : ι, (L s)ᴴ * L s = 1)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (hΦρ : (∑ s : ι, L s * ρ * (L s)ᴴ).PosDef)
    {a : ℝ} (ha : 0 ≤ a) (X : Matrix n n ℂ) :
    a * petzForm f (∑ s : ι, L s * ρ * (L s)ᴴ) (∑ s : ι, L s * X * (L s)ᴴ)
        (∑ s : ι, L s * X * (L s)ᴴ) ≤
      a * petzForm f ρ X X :=
  mul_le_mul_of_nonneg_left (petzForm_map_le_of_kraus hf hfpos L hL hρ hΦρ X) ha

/-- **Data-processing monotonicity (`CompletelyPositiveMap` form)**: for any trace-preserving
`φ : CompletelyPositiveMap (CStarMatrix n n ℂ) (CStarMatrix m m ℂ)`,
`K_{Φ(ρ)}^f(Φ(X), Φ(X)) ≤ K_ρ^f(X, X)`. -/
theorem petzForm_map_le_of_completelyPositiveMap {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {f : ℝ → ℝ} (hf : OperatorMonotone f) (hfpos : ∀ x > 0, 0 < f x)
    (φ : CompletelyPositiveMap (CStarMatrix n n ℂ) (CStarMatrix m m ℂ))
    (htp : ∀ A : Matrix n n ℂ,
      (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix A))).trace = A.trace)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (hΦρ : (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix ρ))).PosDef) (X : Matrix n n ℂ) :
    let Φ := fun A : Matrix n n ℂ ↦ CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix A))
    petzForm f (Φ ρ) (Φ X) (Φ X) ≤ petzForm f ρ X X := by
  intro Φ
  obtain ⟨K, hK⟩ := CompletelyPositiveMap.exists_kraus φ
  let L : n × m → Matrix m n ℂ := fun s ↦ (CStarMatrix.ofMatrix.symm (K s))ᴴ
  have hΦeq : ∀ A : Matrix n n ℂ, Φ A = ∑ s : n × m, L s * A * (L s)ᴴ := fun A ↦ by
    have hA := congrArg CStarMatrix.ofMatrix.symm (hK (CStarMatrix.ofMatrix A))
    change Φ A = CStarMatrix.ofMatrix.symm (∑ s : n × m, (K s).conjTranspose *
      CStarMatrix.ofMatrix A * K s) at hA
    rw [hA]; ext i j
    simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (∑ a : n, (∑ b : n, star (K s b i) * A b a) * K s a j) = (L s * A * (L s)ᴴ) i j
    simp only [L, Matrix.mul_apply, conjTranspose_apply, conjTranspose_conjTranspose,
      CStarMatrix.ofMatrix_symm_apply]
  have hL : ∑ s : n × m, (L s)ᴴ * L s = 1 := by
    let M : Matrix n n ℂ := ∑ s : n × m, (L s)ᴴ * L s - 1
    have hM0 : (Mᴴ * M).trace = 0 := by
      have h1 : ((∑ s : n × m, (L s)ᴴ * L s) * Mᴴ).trace = Mᴴ.trace := by
        rw [Matrix.sum_mul, Matrix.trace_sum]
        have h2 : ∑ s : n × m, (L s * Mᴴ * (L s)ᴴ).trace = Mᴴ.trace := by
          simpa only [← Matrix.trace_sum, ← hΦeq Mᴴ] using htp Mᴴ
        rw [← h2]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm (L s)ᴴ (L s * Mᴴ)]
      rw [Matrix.trace_mul_comm Mᴴ M, Matrix.sub_mul, Matrix.trace_sub, h1, Matrix.one_mul,
        sub_self]
    have hre : (∑ i : n, ∑ j : n, ‖M i j‖ ^ 2) = 0 := by
      have h0 := congrArg Complex.re hM0
      rw [trace_conjTranspose_mul_eq_sum, Complex.re_sum] at h0
      simpa only [Complex.re_sum, Complex.zero_re, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re] using h0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      at hre
    exact sub_eq_zero.mp (Matrix.ext fun i j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (hre i (Finset.mem_univ i)) j (Finset.mem_univ j))))
  rw [hΦeq ρ, hΦeq X]
  exact petzForm_map_le_of_kraus hf hfpos L hL hρ (by rwa [← hΦeq ρ]) X

/-- **Data-processing monotonicity (linear-map form)** for rectangular CPTP linear maps
`Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ`. -/
theorem petzForm_map_le_of_linearMap {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {f : ℝ → ℝ} (hf : OperatorMonotone f) (hfpos : ∀ x > 0, 0 < f x)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hcp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)),
      0 ≤ M → 0 ≤ M.map ((CStarMatrix.ofMatrixₗ.toLinearMap).comp
        (Φ.comp CStarMatrix.ofMatrixₗ.symm.toLinearMap)))
    (htp : ∀ A : Matrix n n ℂ, (Φ A).trace = A.trace)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (hΦρ : (Φ ρ).PosDef) (X : Matrix n n ℂ) :
    petzForm f (Φ ρ) (Φ X) (Φ X) ≤ petzForm f ρ X X :=
  petzForm_map_le_of_completelyPositiveMap hf hfpos
    ⟨(CStarMatrix.ofMatrixₗ.toLinearMap).comp (Φ.comp CStarMatrix.ofMatrixₗ.symm.toLinearMap), hcp⟩
    htp hρ hΦρ X

/-- **Data-processing monotonicity (`Matrix.IsCPTP` form)** for CPTP endomorphisms on
`Matrix n n ℂ`. -/
theorem petzForm_map_le_of_isCPTP {n : Type*} [Fintype n] [DecidableEq n] {f : ℝ → ℝ}
    (hf : OperatorMonotone f) (hfpos : ∀ x > 0, 0 < f x)
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : IsCPTP Φ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (hΦρ : (Φ ρ).PosDef) (X : Matrix n n ℂ) :
    petzForm f (Φ ρ) (Φ X) (Φ X) ≤ petzForm f ρ X X :=
  petzForm_map_le_of_linearMap hf hfpos Φ hΦ.1 hΦ.2 hρ hΦρ X

/-- Positive scalar rescalings preserve CPTP contractivity of `petzForm`. -/
theorem smul_petzForm_map_le_of_isCPTP {n : Type*} [Fintype n] [DecidableEq n] {f : ℝ → ℝ}
    (hf : OperatorMonotone f) (hfpos : ∀ x > 0, 0 < f x)
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : IsCPTP Φ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (hΦρ : (Φ ρ).PosDef) {a : ℝ} (ha : 0 ≤ a)
    (X : Matrix n n ℂ) :
    a * petzForm f (Φ ρ) (Φ X) (Φ X) ≤ a * petzForm f ρ X X :=
  mul_le_mul_of_nonneg_left (petzForm_map_le_of_isCPTP hf hfpos hΦ hρ hΦρ X) ha

end DataProcessing

/-! ### Section 4: SLD and RLD Extremality and Explicit Trace Formulas -/

section SLDAndRLD

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma spectral_conj_mul_left {U ρ : Matrix m m ℂ} {d : m → ℝ}
    (hU2 : Uᴴ * U = 1) (hdiag : ρ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ)
    (M : Matrix m m ℂ) :
    Uᴴ * (M * ρ) * U = (Uᴴ * M * U) * diagonal (fun k ↦ (d k : ℂ)) := by
  calc Uᴴ * (M * ρ) * U
      = (Uᴴ * M * U) * diagonal (fun k ↦ (d k : ℂ)) * (Uᴴ * U) := by
          rw [hdiag]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU2, Matrix.mul_one]

private lemma spectral_conj_mul_right {U ρ : Matrix m m ℂ} {d : m → ℝ}
    (hU2 : Uᴴ * U = 1) (hdiag : ρ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ)
    (M : Matrix m m ℂ) :
    Uᴴ * (ρ * M) * U = diagonal (fun k ↦ (d k : ℂ)) * (Uᴴ * M * U) := by
  calc Uᴴ * (ρ * M) * U
      = (Uᴴ * U) * diagonal (fun k ↦ (d k : ℂ)) * (Uᴴ * M * U) := by
          rw [hdiag]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU2, Matrix.one_mul]

/-- Pointwise order `f₁ ≤ f₂` on `(0, ∞)` reverses the order on Petz forms:
`K_ρ^{f₂}(X, X) ≤ K_ρ^{f₁}(X, X)`. -/
theorem petzForm_le_of_le {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ x > 0, 0 < f₁ x)
    (hle : ∀ x > 0, f₁ x ≤ f₂ x) {ρ : Matrix m m ℂ} (hρ : ρ.PosDef) (X : Matrix m m ℂ) :
    petzForm f₂ ρ X X ≤ petzForm f₁ ρ X X := by
  rw [petzForm_eq_sum_eigenvalues f₂ hρ X, petzForm_eq_sum_eigenvalues f₁ hρ X]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hratio : 0 < hρ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j :=
    div_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j)
  exact mul_le_mul_of_nonneg_right (morozovaChentsovFun_le_of_le (hρ.eigenvalues_pos j)
    (hf₁ _ hratio) (hle _ hratio)) (sq_nonneg _)

/-- **Minimality of the SLD Petz metric**: for every symmetric normalized positive operator
monotone function `f`, `K_ρ^{fSLD}(X, X) ≤ K_ρ^f(X, X)`. -/
theorem petzForm_fSLD_le {f : ℝ → ℝ} (hf : OperatorMonotone f) (hfpos : ∀ x > 0, 0 < f x)
    (hf1 : f 1 = 1) (hfsym : ∀ t > 0, f t = t * f t⁻¹) {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    (X : Matrix m m ℂ) :
    petzForm fSLD ρ X X ≤ petzForm f ρ X X :=
  petzForm_le_of_le hfpos (fun _ ht ↦ (operatorMonotone_sandwich hf hfpos hf1 hfsym ht).2) hρ X

/-- **Maximality of the RLD Petz metric**: for every symmetric normalized positive operator
monotone function `f`, `K_ρ^f(X, X) ≤ K_ρ^{fRLD}(X, X)`. -/
theorem le_petzForm_fRLD {f : ℝ → ℝ} (hf : OperatorMonotone f) (hfpos : ∀ x > 0, 0 < f x)
    (hf1 : f 1 = 1) (hfsym : ∀ t > 0, f t = t * f t⁻¹) {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    (X : Matrix m m ℂ) :
    petzForm f ρ X X ≤ petzForm fRLD ρ X X :=
  petzForm_le_of_le (fun t ht ↦ by simp only [fRLD_apply]; positivity)
    (fun _ ht ↦ (operatorMonotone_sandwich hf hfpos hf1 hfsym ht).1) hρ X

/-- Explicit formula `c_{fSLD}(x, y) = 2 / (x + y)` for `y ≠ 0`. -/
theorem morozovaChentsovFun_fSLD {x y : ℝ} (hy : y ≠ 0) :
    morozovaChentsovFun fSLD x y = 2 / (x + y) := by
  simp only [morozovaChentsovFun_apply, fSLD_apply]
  have hyx : y * ((1 + x / y) / 2) = (x + y) / 2 := by field_simp [hy]; ring
  rw [hyx]; exact one_div_div (x + y) 2

/-- **SLD equation**: `L = c_{fSLD}(ρ)(X)` solves `(1 / 2) • (L * ρ + ρ * L) = X`. -/
theorem morozovaChentsovOp_fSLD_equation {ρ : Matrix m m ℂ} (hρ : ρ.PosDef) (X : Matrix m m ℂ) :
    (1 / 2 : ℂ) • (morozovaChentsovOp fSLD ρ X * ρ + ρ * morozovaChentsovOp fSLD ρ X) = X := by
  let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let d : m → ℝ := hρ.isHermitian.eigenvalues
  have hU1 : U * Uᴴ = 1 := spectral_unitary_mul hρ.isHermitian
  have hU2 : Uᴴ * U = 1 := spectral_conj_mul hρ.isHermitian
  have hdiag : ρ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := spectral_diag_eq hρ.isHermitian
  refine eq_of_conj_unitary_eq hU1 ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    spectral_conj_mul_left (d := d) hU2 hdiag _, spectral_conj_mul_right (d := d) hU2 hdiag _]
  ext i j
  have hLij := morozovaChentsovOp_eigenbasis_apply fSLD hU1 hU2 hρ.eigenvalues_pos hdiag X i j
  rw [morozovaChentsovFun_fSLD (hρ.eigenvalues_pos j).ne'] at hLij
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul, hLij, d]
  have hsum : (hρ.isHermitian.eigenvalues i : ℂ) + (hρ.isHermitian.eigenvalues j : ℂ) ≠ 0 :=
    Complex.ofReal_add _ _ ▸
      Complex.ofReal_ne_zero.mpr (add_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j)).ne'
  push_cast; field_simp [hsum]; ring

/-- **Uniqueness of the SLD solution**: if `ρ.PosDef` and `(1 / 2) • (L * ρ + ρ * L) = X`, then
`L = c_{fSLD}(ρ)(X)`. -/
theorem morozovaChentsovOp_fSLD_unique {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    {X L : Matrix m m ℂ} (hL : (1 / 2 : ℂ) • (L * ρ + ρ * L) = X) :
    L = morozovaChentsovOp fSLD ρ X := by
  let D : Matrix m m ℂ := L - morozovaChentsovOp fSLD ρ X
  have hD : D * ρ + ρ * D = 0 := by
    have h2 : (1 / 2 : ℂ) • (D * ρ + ρ * D) = 0 := by
      rw [show D * ρ + ρ * D = (L * ρ + ρ * L) -
          (morozovaChentsovOp fSLD ρ X * ρ + ρ * morozovaChentsovOp fSLD ρ X) by
        simp only [D, Matrix.sub_mul, Matrix.mul_sub]; abel]
      rw [smul_sub, hL, morozovaChentsovOp_fSLD_equation hρ X, sub_self]
    simpa only [smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul, smul_zero]
      using congrArg ((2 : ℂ) • ·) h2
  let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let d : m → ℝ := hρ.isHermitian.eigenvalues
  have hU1 : U * Uᴴ = 1 := spectral_unitary_mul hρ.isHermitian
  have hU2 : Uᴴ * U = 1 := spectral_conj_mul hρ.isHermitian
  have hdiag : ρ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := spectral_diag_eq hρ.isHermitian
  have hUDU : Uᴴ * D * U = 0 := by
    have h1 : Uᴴ * (D * ρ + ρ * D) * U = 0 := by rw [hD, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, spectral_conj_mul_left (d := d) hU2 hdiag D,
      spectral_conj_mul_right (d := d) hU2 hdiag D] at h1
    ext i j
    have h0 := congrArg (fun M : Matrix m m ℂ ↦ M i j) h1
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply] at h0
    have hfac : ((d i : ℂ) + (d j : ℂ)) * (Uᴴ * D * U) i j = 0 := by
      simpa only [← add_mul, mul_comm ((Uᴴ * D * U) i j), add_comm (d j : ℂ)] using h0
    have hsum : (d i : ℂ) + (d j : ℂ) ≠ 0 := Complex.ofReal_add (d i) (d j) ▸
      Complex.ofReal_ne_zero.mpr (add_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j)).ne'
    exact (mul_eq_zero.mp hfac).resolve_left hsum
  exact sub_eq_zero.mp (eq_of_conj_unitary_eq hU1 (by simpa [Matrix.mul_zero, Matrix.zero_mul]
    using hUDU))

/-- When `X` is Hermitian and `ρ.PosDef`, the SLD `c_{fSLD}(ρ)(X)` is Hermitian. -/
theorem isHermitian_morozovaChentsovOp_fSLD {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    (morozovaChentsovOp fSLD ρ X).IsHermitian := by
  have hL := congrArg conjTranspose (morozovaChentsovOp_fSLD_equation hρ X)
  simp only [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, hρ.isHermitian.eq, hX.eq,
    Complex.star_def, map_div₀, map_one, map_ofNat] at hL
  rw [add_comm] at hL
  exact morozovaChentsovOp_fSLD_unique hρ hL

/-- Trace identity `K_ρ^{fSLD}(X, X) = Re Tr(X^* c_{fSLD}(ρ)(X))`. -/
theorem petzForm_fSLD_eq_re_trace (ρ X : Matrix m m ℂ) :
    petzForm fSLD ρ X X = (Xᴴ * morozovaChentsovOp fSLD ρ X).trace.re := by rfl

/-- General trace identity `K_ρ^{fSLD}(X, X) = (1 / 2) * Re Tr(ρ (Lᴴ L + L Lᴴ))`. -/
theorem petzForm_fSLD_eq_re_trace_symm {ρ : Matrix m m ℂ} (hρ : ρ.PosDef) (X : Matrix m m ℂ) :
    let L := morozovaChentsovOp fSLD ρ X
    petzForm fSLD ρ X X = (1 / 2 : ℝ) * (ρ * (Lᴴ * L + L * Lᴴ)).trace.re := by
  intro L
  have hXH : Xᴴ = (1 / 2 : ℂ) • (ρ * Lᴴ + Lᴴ * ρ) := by
    have h := congrArg conjTranspose (morozovaChentsovOp_fSLD_equation hρ X).symm
    simpa only [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, hρ.isHermitian.eq,
      Complex.star_def, map_div₀, map_one, map_ofNat] using h
  have htr : (Xᴴ * L).trace = ((1 / 2 : ℝ) : ℂ) * (ρ * (Lᴴ * L + L * Lᴴ)).trace := by
    rw [hXH, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.trace_add,
      Matrix.mul_add, Matrix.trace_add]
    push_cast; congr 1
    rw [Matrix.mul_assoc ρ Lᴴ L, Matrix.mul_assoc Lᴴ ρ L, Matrix.trace_mul_comm Lᴴ (ρ * L),
      Matrix.mul_assoc ρ L Lᴴ, add_comm]
  rw [petzForm_def, htr, Complex.re_ofReal_mul]

/-- Hermitian SLD trace formula: if `X` is Hermitian, then
`K_ρ^{fSLD}(X, X) = Re Tr(ρ L²) = Re Tr(ρ Lᴴ L)` for `L = c_{fSLD}(ρ)(X)`. -/
theorem petzForm_fSLD_eq_re_trace_mul_sq {ρ : Matrix m m ℂ} (hρ : ρ.PosDef)
    {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    let L := morozovaChentsovOp fSLD ρ X
    petzForm fSLD ρ X X = (ρ * (L * L)).trace.re ∧
      petzForm fSLD ρ X X = (ρ * (Lᴴ * L)).trace.re := by
  intro L
  have hLH : Lᴴ = L := isHermitian_morozovaChentsovOp_fSLD hρ hX
  have hsym := petzForm_fSLD_eq_re_trace_symm hρ X
  dsimp only at hsym
  rw [hLH, ← two_smul ℂ (L * L), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul] at hsym
  have heq : petzForm fSLD ρ X X = (ρ * (L * L)).trace.re := by linarith
  exact ⟨heq, by rwa [hLH]⟩

/-- Explicit formula `c_{fRLD}(x, y) = (1 / 2) * (x⁻¹ + y⁻¹)` for `x ≠ 0, y ≠ 0`. -/
theorem morozovaChentsovFun_fRLD {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    morozovaChentsovFun fRLD x y = (1 / 2 : ℝ) * (x⁻¹ + y⁻¹) := by
  simp only [morozovaChentsovFun_apply, fRLD_apply]
  by_cases hxy : x + y = 0
  · have hxeq : x = -y := eq_neg_of_add_eq_zero_left hxy
    simp [hxeq, neg_div, div_self hy]
  · field_simp [hx, hy, hxy]

/-- Explicit action of the RLD superoperator: `c_{fRLD}(ρ)(X) = (1 / 2) • (ρ⁻¹ X + X ρ⁻¹)`. -/
theorem morozovaChentsovOp_fRLD_apply {ρ : Matrix m m ℂ} (hρ : ρ.PosDef) (X : Matrix m m ℂ) :
    morozovaChentsovOp fRLD ρ X = (1 / 2 : ℂ) • (ρ⁻¹ * X + X * ρ⁻¹) := by
  let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let dinv : m → ℝ := fun k ↦ (hρ.isHermitian.eigenvalues k)⁻¹
  have hU1 : U * Uᴴ = 1 := spectral_unitary_mul hρ.isHermitian
  have hU2 : Uᴴ * U = 1 := spectral_conj_mul hρ.isHermitian
  have hdiag := spectral_diag_eq hρ.isHermitian
  have hρinv : ρ⁻¹ = U * diagonal (fun k ↦ (dinv k : ℂ)) * Uᴴ := by
    rw [hdiag]; exact inv_conj_diagonal_pos hU1 hU2 hρ.eigenvalues_pos
  have hrhs : Uᴴ * ((1 / 2 : ℂ) • (ρ⁻¹ * X + X * ρ⁻¹)) * U =
      (1 / 2 : ℂ) • (diagonal (fun k ↦ (dinv k : ℂ)) * (Uᴴ * X * U) +
        (Uᴴ * X * U) * diagonal (fun k ↦ (dinv k : ℂ))) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      spectral_conj_mul_right (d := dinv) hU2 hρinv X,
      spectral_conj_mul_left (d := dinv) hU2 hρinv X]
  refine eq_of_conj_unitary_eq hU1 ?_
  rw [hrhs]; ext i j
  rw [morozovaChentsovOp_eigenbasis_apply fRLD hU1 hU2 hρ.eigenvalues_pos hdiag X i j,
    morozovaChentsovFun_fRLD (hρ.eigenvalues_pos i).ne' (hρ.eigenvalues_pos j).ne']
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, dinv]
  push_cast; ring

/-- Explicit trace formula for the RLD Petz form:
`K_ρ^{fRLD}(X, X) = (1 / 2) * Re Tr(X^* (ρ⁻¹ X + X ρ⁻¹))`. -/
theorem petzForm_fRLD_apply {ρ : Matrix m m ℂ} (hρ : ρ.PosDef) (X : Matrix m m ℂ) :
    petzForm fRLD ρ X X = (1 / 2 : ℝ) * (Xᴴ * (ρ⁻¹ * X + X * ρ⁻¹)).trace.re := by
  rw [petzForm_def, morozovaChentsovOp_fRLD_apply hρ X, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]

end SLDAndRLD

end PaperLib.QuantumInformation

end
