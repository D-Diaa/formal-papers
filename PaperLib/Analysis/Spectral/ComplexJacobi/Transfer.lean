module

public import PaperLib.Analysis.Spectral.ComplexJacobi.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Complex-Hopping Jacobi Cocycles, Transfer Matrices, Wronskians, and Restricted Formal Solutions

Transfer-matrix, Dirichlet-determinant, Wronskian, and restricted formal-solution machinery for
complex-hopping whole-line Jacobi operators
$(\tau_{a,b} \psi)_j = \overline{a_{j-1}} \psi_{j-1} + a_j \psi_{j+1} + b_j \psi_j$ on
$\mathbb{C}^{\mathbb{Z}}$, including singular hoppings where $a_j$ may vanish at arbitrary sites.

## Main declarations

- `ComplexJacobi.jacobiCocycle`, `ComplexJacobi.det_jacobiCocycle`,
  `ComplexJacobi.isUnit_jacobiCocycle`, `ComplexJacobi.norm_jacobiCocycle_sq_le`,
  `ComplexJacobi.norm_jacobiCocycle_le`, `ComplexJacobi.jacobiCocycleProd`,
  `ComplexJacobi.jacobiCocycleProd_add`, `ComplexJacobi.det_jacobiCocycleProd`,
  `ComplexJacobi.jacobiTransfer`, `ComplexJacobi.det_jacobiTransfer`,
  `ComplexJacobi.isUnit_jacobiTransfer`, `ComplexJacobi.jacobiTransferProd`,
  `ComplexJacobi.jacobiTransferProd_add`,
  `ComplexJacobi.jacobiTransferProd_eq_smul_jacobiCocycleProd`,
  `ComplexJacobi.det_jacobiTransferProd`, `ComplexJacobi.norm_det_jacobiTransferProd`,
  `ComplexJacobi.isUnit_jacobiTransferProd`, `ComplexJacobi.jacobiTransferBackProd`,
  `ComplexJacobi.jacobiTransferProd_mul_backProd`, `ComplexJacobi.jacobiTransferBackProd_mul_prod`,
  `ComplexJacobi.jacobiTransferBackProd_add`,
  `ComplexJacobi.complexFormalDiff_eq_iff_jacobiCocycle`,
  `ComplexJacobi.complexFormalDiff_eq_iff_jacobiTransfer`, `ComplexJacobi.jacobiCocycleProd_mulVec`,
  `ComplexJacobi.jacobiTransferProd_mulVec`, `ComplexJacobi.jacobiTransferBackProd_mulVec`.
- `ComplexJacobi.complexDirichletPoly_succ_succ_left`,
  `ComplexJacobi.jacobiCocycleProd_apply_zero_zero`,
  `ComplexJacobi.jacobiCocycleProd_apply_zero_one`,
  `ComplexJacobi.jacobiCocycleProd_apply_one_zero`,
  `ComplexJacobi.jacobiCocycleProd_apply_one_one`,
  `ComplexJacobi.jacobiCocycleProd_eq_dirichlet_succ_succ`,
  `ComplexJacobi.jacobiCocycleProd_eq_zero_of_zero_hoppings_of_poly_zero`.
- `ComplexJacobi.complexWronskian`, `ComplexJacobi.complexWronskian_eq_mul_det`,
  `ComplexJacobi.complexWronskian_step`,
  `ComplexJacobi.norm_complexWronskian_eq_of_formalDiff_eq_Icc`,
  `ComplexJacobi.norm_complexWronskian_eq_of_formalDiff_eq`.
- `ComplexJacobi.IsRightHalfSol`, `ComplexJacobi.IsLeftHalfSol`,
  `ComplexJacobi.IsFiniteIntervalSol`, `ComplexJacobi.isRightHalfSol_of_formalDiff_eq`,
  `ComplexJacobi.isLeftHalfSol_of_formalDiff_eq`,
  `ComplexJacobi.isFiniteIntervalSol_of_formalDiff_eq`,
  `ComplexJacobi.formalDiff_eq_of_isRightHalfSol_of_zero`,
  `ComplexJacobi.formalDiff_eq_of_isLeftHalfSol_of_zero`,
  `ComplexJacobi.formalDiff_eq_of_isFiniteIntervalSol_of_zero`,
  `ComplexJacobi.IsRightHalfSol.jacobiTransferProd_mulVec`,
  `ComplexJacobi.IsRightHalfSol.eq_on_gt_of_eq_succ`, `ComplexJacobi.IsRightHalfSol.eq_smul_on_gt`,
  `ComplexJacobi.exists_isRightHalfSol`,
  `ComplexJacobi.IsLeftHalfSol.jacobiTransferBackProd_mulVec`,
  `ComplexJacobi.IsLeftHalfSol.eq_on_le_of_eq`, `ComplexJacobi.IsLeftHalfSol.eq_smul_on_le`,
  `ComplexJacobi.exists_isLeftHalfSol`, `ComplexJacobi.eq_of_formalDiff_eq_of_eq_pair`,
  `ComplexJacobi.exists_formalDiff_eq_of_init`,
  `ComplexJacobi.isFiniteIntervalSol_iff_dirichletMatrix_mulVec`,
  `ComplexJacobi.complexDirichletPoly_eq_zero_of_isFiniteIntervalSol`.
- `ComplexJacobi.jacobiCocycle_imaginary_witness`,
  `ComplexJacobi.complexWronskian_imaginary_phase_flip`,
  `ComplexJacobi.isRightHalfSol_imaginary_witness`,
  `ComplexJacobi.isLeftHalfSol_imaginary_witness`,
  `ComplexJacobi.isFiniteIntervalSol_imaginary_witness`,
  `ComplexJacobi.jacobiCocycle_zero_degeneracy_witness`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

namespace ComplexJacobi

/-! ### Jacobi Cocycle and Transfer Matrices -/

section Cocycle

variable (a : ℤ → ℂ) (b : ℤ → ℝ) (E : ℂ)

/-- The one-step complex-hopping Jacobi cocycle matrix
$B^E(j) = \begin{pmatrix} E - b_j & -\overline{a_{j-1}} \\ a_j & 0 \end{pmatrix}$. -/
def jacobiCocycle (j : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![E - (b j : ℂ), -star (a (j - 1))], ![a j, 0]]

lemma jacobiCocycle_def (j : ℤ) : jacobiCocycle a b E j =
    Matrix.of ![![E - (b j : ℂ), -star (a (j - 1))], ![a j, 0]] := by rfl

@[simp, grind =] lemma jacobiCocycle_apply_zero_zero (j : ℤ) :
    jacobiCocycle a b E j 0 0 = E - (b j : ℂ) := by rfl

@[simp, grind =] lemma jacobiCocycle_apply_zero_one (j : ℤ) :
    jacobiCocycle a b E j 0 1 = -star (a (j - 1)) := by rfl

@[simp, grind =] lemma jacobiCocycle_apply_one_zero (j : ℤ) :
    jacobiCocycle a b E j 1 0 = a j := by rfl

@[simp, grind =] lemma jacobiCocycle_apply_one_one (j : ℤ) :
    jacobiCocycle a b E j 1 1 = 0 := by rfl

/-- Determinant of the one-step Jacobi cocycle matrix: $\det B^E(j) = a_j \overline{a_{j-1}}$. -/
@[simp] theorem det_jacobiCocycle (j : ℤ) :
    (jacobiCocycle a b E j).det = a j * star (a (j - 1)) := by
  rw [Matrix.det_fin_two]
  simp only [jacobiCocycle_apply_zero_zero, jacobiCocycle_apply_zero_one,
    jacobiCocycle_apply_one_zero, jacobiCocycle_apply_one_one]
  ring

/-- `jacobiCocycle a b E j` is invertible whenever $a_{j-1} \ne 0$ and $a_j \ne 0$. -/
theorem isUnit_jacobiCocycle {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {j : ℤ}
    (ha0 : a (j - 1) ≠ 0) (ha1 : a j ≠ 0) : IsUnit (jacobiCocycle a b E j) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_jacobiCocycle, isUnit_iff_ne_zero]
  exact mul_ne_zero ha1 (star_ne_zero.mpr ha0)

/-- Squared Euclidean operator-norm Frobenius bound:
$\|B^E(j)\|^2 \le |E - b_j|^2 + |a_{j-1}|^2 + |a_j|^2$. -/
theorem norm_jacobiCocycle_sq_le (j : ℤ) :
    ‖jacobiCocycle a b E j‖ ^ 2 ≤ ‖E - (b j : ℂ)‖ ^ 2 + ‖a (j - 1)‖ ^ 2 + ‖a j‖ ^ 2 := by
  let M := jacobiCocycle a b E j
  let C := Real.sqrt (‖E - (b j : ℂ)‖ ^ 2 + ‖a (j - 1)‖ ^ 2 + ‖a j‖ ^ 2)
  have hC_sq : C ^ 2 = ‖E - (b j : ℂ)‖ ^ 2 + ‖a (j - 1)‖ ^ 2 + ‖a j‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hle : ‖M‖ ≤ C := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
    rw [mul_pow, hC_sq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      Fin.sum_univ_two, Matrix.ofLp_toEuclideanCLM]
    have h0 : (M *ᵥ x.ofLp) 0 = (E - (b j : ℂ)) * x.ofLp 0 - star (a (j - 1)) * x.ofLp 1 := by
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    have h1 : (M *ᵥ x.ofLp) 1 = a j * x.ofLp 0 := by
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
    have htri : ‖(E - (b j : ℂ)) * x.ofLp 0 - star (a (j - 1)) * x.ofLp 1‖ ^ 2 ≤
        (‖E - (b j : ℂ)‖ * ‖x.ofLp 0‖ + ‖a (j - 1)‖ * ‖x.ofLp 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul, norm_star])) 2
    have h0_sq : ‖(E - (b j : ℂ)) * x.ofLp 0 - star (a (j - 1)) * x.ofLp 1‖ ^ 2 ≤
        (‖E - (b j : ℂ)‖ ^ 2 + ‖a (j - 1)‖ ^ 2) * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖E - (b j : ℂ)‖ * ‖x.ofLp 1‖ - ‖a (j - 1)‖ * ‖x.ofLp 0‖)]
    have h1_sq : ‖a j * x.ofLp 0‖ ^ 2 ≤ ‖a j‖ ^ 2 * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2) := by
      rw [norm_mul, mul_pow]; nlinarith [sq_nonneg ‖a j‖, sq_nonneg ‖x.ofLp 1‖]
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg M) hle 2).trans_eq hC_sq

/-- Euclidean operator-norm bound: $\|B^E(j)\| \le |E - b_j| + |a_{j-1}| + |a_j|$. -/
theorem norm_jacobiCocycle_le (j : ℤ) :
    ‖jacobiCocycle a b E j‖ ≤ ‖E - (b j : ℂ)‖ + ‖a (j - 1)‖ + ‖a j‖ := by
  have h := norm_jacobiCocycle_sq_le a b E j
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  nlinarith [norm_nonneg (E - (b j : ℂ)), norm_nonneg (a (j - 1)), norm_nonneg (a j)]

/-- The $n$-step forward Jacobi cocycle product $B^E_n(j)$, with $B^E_0(j) = I_2$ and
$B^E_{n+1}(j) = B^E(j + n) B^E_n(j)$. -/
def jacobiCocycleProd : ℕ → ℤ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n + 1, j => jacobiCocycle a b E (j + n) * jacobiCocycleProd n j

lemma jacobiCocycleProd_def (n : ℕ) (j : ℤ) : jacobiCocycleProd a b E n j =
    Nat.rec (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun k acc m ↦ jacobiCocycle a b E (m + k) * acc m) n j := by
  induction n with | zero => rfl | succ k ih => simp [jacobiCocycleProd, ih]

@[simp, grind =] lemma jacobiCocycleProd_zero (j : ℤ) : jacobiCocycleProd a b E 0 j = 1 := by rfl

@[grind =] lemma jacobiCocycleProd_one (j : ℤ) :
    jacobiCocycleProd a b E 1 j = jacobiCocycle a b E j := by simp [jacobiCocycleProd]

@[simp, grind =] lemma jacobiCocycleProd_succ (n : ℕ) (j : ℤ) : jacobiCocycleProd a b E (n + 1) j =
    jacobiCocycle a b E (j + n) * jacobiCocycleProd a b E n j := by rfl

/-- Cocycle additivity: $B^E_{m+n}(j) = B^E_n(j + m) B^E_m(j)$. -/
theorem jacobiCocycleProd_add (m n : ℕ) (j : ℤ) : jacobiCocycleProd a b E (m + n) j =
    jacobiCocycleProd a b E n (j + m) * jacobiCocycleProd a b E m j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, jacobiCocycleProd_succ, jacobiCocycleProd_succ, ih, Matrix.mul_assoc]
    congr 2; push_cast; ring

lemma jacobiCocycleProd_succ_right (n : ℕ) (j : ℤ) : jacobiCocycleProd a b E (n + 1) j =
    jacobiCocycleProd a b E n (j + 1) * jacobiCocycle a b E j := by
  simpa [Nat.add_comm] using jacobiCocycleProd_add a b E 1 n j

/-- Determinant of the $n$-step cocycle product:
$\det B^E_n(j) = \prod_{k=0}^{n-1} a_{j+k} \overline{a_{j+k-1}}$. -/
theorem det_jacobiCocycleProd (n : ℕ) (j : ℤ) : (jacobiCocycleProd a b E n j).det =
    ∏ k ∈ Finset.range n, a (j + k) * star (a (j + k - 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [jacobiCocycleProd_succ, Matrix.det_mul, det_jacobiCocycle, ih, Finset.prod_range_succ,
      mul_comm]

/-- The one-step normalized Jacobi transfer matrix $A^E(j) = a_j^{-1} B^E(j)$. -/
def jacobiTransfer (j : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a j)⁻¹ • jacobiCocycle a b E j

lemma jacobiTransfer_def (j : ℤ) :
    jacobiTransfer a b E j = (a j)⁻¹ • jacobiCocycle a b E j := by rfl

@[simp, grind =] lemma jacobiTransfer_apply_zero_zero (j : ℤ) :
    jacobiTransfer a b E j 0 0 = (a j)⁻¹ * (E - (b j : ℂ)) := by rfl

@[simp, grind =] lemma jacobiTransfer_apply_zero_one (j : ℤ) :
    jacobiTransfer a b E j 0 1 = -((a j)⁻¹ * star (a (j - 1))) := by simp [jacobiTransfer_def]

@[simp, grind =] lemma jacobiTransfer_apply_one_zero (j : ℤ) :
    jacobiTransfer a b E j 1 0 = (a j)⁻¹ * a j := by rfl

@[simp, grind =] lemma jacobiTransfer_apply_one_one (j : ℤ) :
    jacobiTransfer a b E j 1 1 = 0 := by simp [jacobiTransfer_def]

lemma jacobiTransfer_apply_one_zero_of_ne_zero {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {j : ℤ}
    (ha : a j ≠ 0) : jacobiTransfer a b E j 1 0 = 1 := by
  rw [jacobiTransfer_apply_one_zero, inv_mul_cancel₀ ha]

lemma smul_jacobiTransfer {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {j : ℤ} (ha : a j ≠ 0) :
    a j • jacobiTransfer a b E j = jacobiCocycle a b E j := by
  rw [jacobiTransfer_def, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- Determinant of the one-step transfer matrix when $a_j \ne 0$:
$\det A^E(j) = \overline{a_{j-1}} / a_j$. -/
theorem det_jacobiTransfer {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {j : ℤ} (ha : a j ≠ 0) :
    (jacobiTransfer a b E j).det = star (a (j - 1)) / a j := by
  rw [jacobiTransfer_def, Matrix.det_smul, Fintype.card_fin, det_jacobiCocycle]; field_simp [ha]

/-- `jacobiTransfer a b E j` is invertible whenever $a_{j-1} \ne 0$ and $a_j \ne 0$. -/
theorem isUnit_jacobiTransfer {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {j : ℤ}
    (ha0 : a (j - 1) ≠ 0) (ha1 : a j ≠ 0) : IsUnit (jacobiTransfer a b E j) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_jacobiTransfer b E ha1, isUnit_iff_ne_zero]
  exact div_ne_zero (star_ne_zero.mpr ha0) ha1

/-- The $n$-step forward Jacobi transfer matrix product $A^E_n(j)$, with $A^E_0(j) = I_2$ and
$A^E_{n+1}(j) = A^E(j + n) A^E_n(j)$. -/
def jacobiTransferProd : ℕ → ℤ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n + 1, j => jacobiTransfer a b E (j + n) * jacobiTransferProd n j

lemma jacobiTransferProd_def (n : ℕ) (j : ℤ) : jacobiTransferProd a b E n j =
    Nat.rec (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun k acc m ↦ jacobiTransfer a b E (m + k) * acc m) n j := by
  induction n with | zero => rfl | succ k ih => simp [jacobiTransferProd, ih]

@[simp, grind =] lemma jacobiTransferProd_zero (j : ℤ) : jacobiTransferProd a b E 0 j = 1 := by rfl

@[grind =] lemma jacobiTransferProd_one (j : ℤ) :
    jacobiTransferProd a b E 1 j = jacobiTransfer a b E j := by simp [jacobiTransferProd]

@[simp, grind =] lemma jacobiTransferProd_succ (n : ℕ) (j : ℤ) :
    jacobiTransferProd a b E (n + 1) j =
      jacobiTransfer a b E (j + n) * jacobiTransferProd a b E n j := by rfl

/-- Transfer-product additivity: $A^E_{m+n}(j) = A^E_n(j + m) A^E_m(j)$. -/
theorem jacobiTransferProd_add (m n : ℕ) (j : ℤ) : jacobiTransferProd a b E (m + n) j =
    jacobiTransferProd a b E n (j + m) * jacobiTransferProd a b E m j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, jacobiTransferProd_succ, jacobiTransferProd_succ, ih, Matrix.mul_assoc]
    congr 2; push_cast; ring

lemma jacobiTransferProd_succ_right (n : ℕ) (j : ℤ) : jacobiTransferProd a b E (n + 1) j =
    jacobiTransferProd a b E n (j + 1) * jacobiTransfer a b E j := by
  simpa [Nat.add_comm] using jacobiTransferProd_add a b E 1 n j

/-- Scalar relation: $A^E_n(j) = \bigl(\prod_{k=0}^{n-1} a_{j+k}\bigr)^{-1} B^E_n(j)$. -/
theorem jacobiTransferProd_eq_smul_jacobiCocycleProd (n : ℕ) (j : ℤ) :
    jacobiTransferProd a b E n j =
      (∏ k ∈ Finset.range n, a (j + k))⁻¹ • jacobiCocycleProd a b E n j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [jacobiTransferProd_succ, jacobiCocycleProd_succ, ih, jacobiTransfer_def,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.prod_range_succ, mul_inv_rev]

/-- Determinant of the $n$-step transfer product when $a_{j+k} \ne 0$ for all $k < n$. -/
theorem det_jacobiTransferProd {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {n : ℕ} {j : ℤ}
    (ha : ∀ k < n, a (j + k) ≠ 0) : (jacobiTransferProd a b E n j).det =
      ∏ k ∈ Finset.range n, star (a (j + k - 1)) / a (j + k) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [jacobiTransferProd_succ, Matrix.det_mul,
      det_jacobiTransfer b E (ha k (Nat.lt_succ_self k)),
      ih fun i hi ↦ ha i (Nat.lt_succ_of_lt hi), Finset.prod_range_succ, mul_comm]

/-- Telescoping determinant modulus: $|\det A^E_{n+1}(j)| = |a_{j-1}| / |a_{j+n}|$ whenever
$a_{j+k} \ne 0$ for all $k \le n$. -/
theorem norm_det_jacobiTransferProd {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {n : ℕ} {j : ℤ}
    (ha : ∀ k < n + 1, a (j + k) ≠ 0) :
    ‖(jacobiTransferProd a b E (n + 1) j).det‖ = ‖a (j - 1)‖ / ‖a (j + n)‖ := by
  induction n with
  | zero =>
    rw [jacobiTransferProd_one, det_jacobiTransfer b E (by simpa using ha 0 zero_lt_one)]; simp
  | succ k ih =>
    rw [jacobiTransferProd_succ, Matrix.det_mul, norm_mul,
      det_jacobiTransfer b E (ha (k + 1) (Nat.lt_succ_self _)), norm_div, norm_star,
      ih fun i hi ↦ ha i (Nat.lt_succ_of_lt hi),
      show j + ((k + 1 : ℕ) : ℤ) - 1 = j + (k : ℤ) by push_cast; ring]
    have hak : ‖a (j + k)‖ ≠ 0 := norm_ne_zero_iff.mpr (ha k (by omega))
    field_simp [hak]

/-- Invertibility of `jacobiTransferProd a b E n j` when $a_{j+k-1}, a_{j+k} \ne 0$ for $k < n$.
-/
theorem isUnit_jacobiTransferProd {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {n : ℕ} {j : ℤ}
    (ha : ∀ k < n, a (j + k - 1) ≠ 0 ∧ a (j + k) ≠ 0) :
    IsUnit (jacobiTransferProd a b E n j) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_jacobiTransferProd b E fun k hk ↦ (ha k hk).2,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k hk
  exact div_ne_zero (star_ne_zero.mpr (ha k (Finset.mem_range.mp hk)).1)
    (ha k (Finset.mem_range.mp hk)).2

/-- The $n$-step backward Jacobi transfer matrix product $A^E_{-n}(j) := (A^E_n(j - n))^{-1}$. -/
def jacobiTransferBackProd (n : ℕ) (j : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (jacobiTransferProd a b E n (j - n))⁻¹

lemma jacobiTransferBackProd_def (n : ℕ) (j : ℤ) :
    jacobiTransferBackProd a b E n j = (jacobiTransferProd a b E n (j - n))⁻¹ := by rfl

@[simp, grind =] lemma jacobiTransferBackProd_zero (j : ℤ) :
    jacobiTransferBackProd a b E 0 j = 1 := by simp [jacobiTransferBackProd_def]

@[simp, grind =] lemma jacobiTransferBackProd_one (j : ℤ) :
    jacobiTransferBackProd a b E 1 j = (jacobiTransfer a b E (j - 1))⁻¹ := by
  simp [jacobiTransferBackProd_def]

/-- Right inverse identity $A^E_n(j - n) A^E_{-n}(j) = I_2$ under nonvanishing hoppings. -/
theorem jacobiTransferProd_mul_backProd {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {n : ℕ} {j : ℤ}
    (ha : ∀ k < n, a (j - n + k - 1) ≠ 0 ∧ a (j - n + k) ≠ 0) :
    jacobiTransferProd a b E n (j - n) * jacobiTransferBackProd a b E n j = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_jacobiTransferProd b E ha))

/-- Left inverse identity $A^E_{-n}(j) A^E_n(j - n) = I_2$ under nonvanishing hoppings. -/
theorem jacobiTransferBackProd_mul_prod {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {n : ℕ} {j : ℤ}
    (ha : ∀ k < n, a (j - n + k - 1) ≠ 0 ∧ a (j - n + k) ≠ 0) :
    jacobiTransferBackProd a b E n j * jacobiTransferProd a b E n (j - n) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_jacobiTransferProd b E ha))

/-- Backward transfer-product additivity $A^E_{-(m+n)}(j) = A^E_{-n}(j - m) A^E_{-m}(j)$. -/
theorem jacobiTransferBackProd_add {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {m n : ℕ} {j : ℤ}
    (ha : ∀ k < m + n, a (j - (m + n : ℕ) + k - 1) ≠ 0 ∧ a (j - (m + n : ℕ) + k) ≠ 0) :
    jacobiTransferBackProd a b E (m + n) j =
      jacobiTransferBackProd a b E n (j - m) * jacobiTransferBackProd a b E m j := by
  have hm : ∀ k < m, a (j - m + k - 1) ≠ 0 ∧ a (j - m + k) ≠ 0 := fun k hk ↦ by
    have h := ha (n + k) (by omega)
    rwa [show j - (m + n : ℕ) + ((n + k : ℕ) : ℤ) - 1 = j - m + k - 1 by push_cast; ring,
      show j - (m + n : ℕ) + ((n + k : ℕ) : ℤ) = j - m + k by push_cast; ring] at h
  have hn : ∀ k < n, a (j - m - n + k - 1) ≠ 0 ∧ a (j - m - n + k) ≠ 0 := fun k hk ↦ by
    have h := ha k (by omega)
    rwa [show j - (m + n : ℕ) + k - 1 = j - m - n + k - 1 by push_cast; ring,
      show j - (m + n : ℕ) + k = j - m - n + k by push_cast; ring] at h
  have hprod : jacobiTransferProd a b E (m + n) (j - (m + n : ℕ)) =
      jacobiTransferProd a b E m (j - m) * jacobiTransferProd a b E n (j - m - n) := by
    rw [Nat.add_comm m n, jacobiTransferProd_add,
      show j - ((n + m : ℕ) : ℤ) + n = j - m by push_cast; ring,
      show j - ((n + m : ℕ) : ℤ) = j - m - n by push_cast; ring]
  rw [jacobiTransferBackProd_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [hprod, Matrix.mul_assoc, ← Matrix.mul_assoc (jacobiTransferProd a b E n (j - m - n)),
    jacobiTransferProd_mul_backProd b E hn, Matrix.one_mul, jacobiTransferProd_mul_backProd b E hm]

/-- Equivalence between $(\tau_{a,b} \psi)_j = E \psi_j$ and
$B^E(j) \binom{\psi_j}{\psi_{j-1}} = a_j \binom{\psi_{j+1}}{\psi_j}$. -/
theorem complexFormalDiff_eq_iff_jacobiCocycle (ψ : ℤ → ℂ) (j : ℤ) :
    complexFormalDiff a b ψ j = E * ψ j ↔
      jacobiCocycle a b E j *ᵥ ![ψ j, ψ (j - 1)] = a j • ![ψ (j + 1), ψ j] := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [complexFormalDiff_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    jacobiCocycle_apply_zero_zero, jacobiCocycle_apply_zero_one, jacobiCocycle_apply_one_zero,
    jacobiCocycle_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    smul_eq_mul, zero_mul, add_zero, and_true]
  constructor <;> intro h <;> linear_combination -h

/-- Equivalence between $(\tau_{a,b} \psi)_j = E \psi_j$ and
$A^E(j) \binom{\psi_j}{\psi_{j-1}} = \binom{\psi_{j+1}}{\psi_j}$ when $a_j \ne 0$. -/
theorem complexFormalDiff_eq_iff_jacobiTransfer {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) (ψ : ℤ → ℂ)
    {j : ℤ} (ha : a j ≠ 0) : complexFormalDiff a b ψ j = E * ψ j ↔
      jacobiTransfer a b E j *ᵥ ![ψ j, ψ (j - 1)] = ![ψ (j + 1), ψ j] := by
  rw [complexFormalDiff_eq_iff_jacobiCocycle, ← smul_jacobiTransfer b E ha, Matrix.smul_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg ((a j)⁻¹ • ·) h
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, one_smul] at h'

/-- Multi-step forward cocycle propagation for formal solutions on $[j, j + n)$. -/
theorem jacobiCocycleProd_mulVec {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {ψ : ℤ → ℂ} {j : ℤ} {n : ℕ}
    (hψ : ∀ k < n, complexFormalDiff a b ψ (j + k) = E * ψ (j + k)) :
    jacobiCocycleProd a b E n j *ᵥ ![ψ j, ψ (j - 1)] =
      (∏ k ∈ Finset.range n, a (j + k)) • ![ψ (j + n), ψ (j + n - 1)] := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [jacobiCocycleProd_succ, ← Matrix.mulVec_mulVec,
      ih fun i hi ↦ hψ i (Nat.lt_succ_of_lt hi), Matrix.mulVec_smul,
      (complexFormalDiff_eq_iff_jacobiCocycle a b E ψ (j + k)).mp (hψ k (Nat.lt_succ_self k)),
      smul_smul, Finset.prod_range_succ, mul_comm (∏ x ∈ Finset.range k, a (j + x)),
      show j + (k : ℤ) + 1 = j + ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      ← show j + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring]

/-- Multi-step forward transfer propagation for formal solutions on $[j, j + n)$. -/
theorem jacobiTransferProd_mulVec {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {ψ : ℤ → ℂ} {j : ℤ} {n : ℕ}
    (ha : ∀ k < n, a (j + k) ≠ 0)
    (hψ : ∀ k < n, complexFormalDiff a b ψ (j + k) = E * ψ (j + k)) :
    jacobiTransferProd a b E n j *ᵥ ![ψ j, ψ (j - 1)] = ![ψ (j + n), ψ (j + n - 1)] := by
  rw [jacobiTransferProd_eq_smul_jacobiCocycleProd, Matrix.smul_mulVec,
    jacobiCocycleProd_mulVec hψ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ ha k (Finset.mem_range.mp hk)

/-- Multi-step backward transfer propagation for formal solutions on $[j - n, j)$. -/
theorem jacobiTransferBackProd_mulVec {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {ψ : ℤ → ℂ} {j : ℤ}
    {n : ℕ} (ha : ∀ k < n, a (j - n + k - 1) ≠ 0 ∧ a (j - n + k) ≠ 0)
    (hψ : ∀ k < n, complexFormalDiff a b ψ (j - n + k) = E * ψ (j - n + k)) :
    jacobiTransferBackProd a b E n j *ᵥ ![ψ j, ψ (j - 1)] = ![ψ (j - n), ψ (j - n - 1)] := by
  have hfwd := jacobiTransferProd_mulVec (j := j - n) (n := n) (fun k hk ↦ (ha k hk).2) hψ
  rw [show j - (n : ℤ) + n = j by ring] at hfwd
  rw [← hfwd, Matrix.mulVec_mulVec, jacobiTransferBackProd_mul_prod b E ha, Matrix.one_mulVec]

end Cocycle

/-! ### Left-Row Dirichlet Recurrence and Determinant Representation of $B^E_N(j)$ -/

private lemma submatrix_dirichlet_succ (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (m : ℕ) (E : ℂ) :
    (E • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
        complexDirichletMatrix a b j (m + 1)).submatrix Fin.succ Fin.succ =
      E • (1 : Matrix (Fin m) (Fin m) ℂ) - complexDirichletMatrix a b (j + 1) m := by
  ext i k
  have hi : j + ((i : ℕ) + 1 : ℤ) = j + 1 + (i : ℕ) := by ring
  have hk : j + ((k : ℕ) + 1 : ℤ) = j + 1 + (k : ℕ) := by ring
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    complexDirichletMatrix_apply, Fin.succ_inj, Fin.val_succ, Nat.add_right_cancel_iff,
    Nat.cast_add, Nat.cast_one]
  by_cases h1 : (i : ℕ) = (k : ℕ)
  · have hik : i = k := Fin.ext h1; simp [hik, hk]
  · have hik : i ≠ k := fun h ↦ h1 (congrArg Fin.val h)
    by_cases h2 : (i : ℕ) + 1 = (k : ℕ)
    · simp [h1, hik, h2, hi]
    · by_cases h3 : (k : ℕ) + 1 = (i : ℕ)
      · simp [h1, hik, h2, h3, hk]
      · simp [h1, hik, h2, h3]

private lemma dirichlet_sub_off_zero (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) {N : ℕ} (E : ℂ)
    {i k : Fin N} (h1 : (i : ℕ) ≠ (k : ℕ)) (h2 : (i : ℕ) + 1 ≠ (k : ℕ))
    (h3 : (k : ℕ) + 1 ≠ (i : ℕ)) :
    (E • (1 : Matrix (Fin N) (Fin N) ℂ) - complexDirichletMatrix a b j N) i k = 0 := by
  have hik : i ≠ k := fun h ↦ h1 (congrArg Fin.val h)
  simp [hik, complexDirichletMatrix_apply, h1, h2, h3]

/-- Left-row three-term recurrence for the finite-volume Dirichlet characteristic polynomials:
$p_{n+2}(j, E) = (E - b_j) p_{n+1}(j + 1, E) - \|a_j\|^2 p_n(j + 2, E)$. -/
theorem complexDirichletPoly_succ_succ_left (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (n : ℕ) (E : ℂ) :
    complexDirichletPoly a b j (n + 2) E =
      (E - (b j : ℂ)) * complexDirichletPoly a b (j + 1) (n + 1) E -
        (‖a j‖ ^ 2 : ℝ) * complexDirichletPoly a b (j + 2) n E := by
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := E • 1 - complexDirichletMatrix a b j (n + 2)
  have hsub0 : M.submatrix Fin.succ Fin.succ =
      E • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
        complexDirichletMatrix a b (j + 1) (n + 1) :=
    submatrix_dirichlet_succ a b j (n + 1) E
  let c1 : Fin (n + 2) := (0 : Fin (n + 1)).succ
  let B := M.submatrix Fin.succ c1.succAbove
  have hB_det : B.det = -star (a j) *
      (E • (1 : Matrix (Fin n) (Fin n) ℂ) - complexDirichletMatrix a b (j + 2) n).det := by
    have hsucc0 : c1.succAbove 0 = 0 := by ext; simp [c1, Fin.succAbove]
    have hB00 : B 0 0 = -star (a j) := by
      have hne : (0 : Fin (n + 1)).succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
      simp only [B, M, Matrix.submatrix_apply, hsucc0, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, hne, ↓reduceIte, smul_zero, zero_sub, complexDirichletMatrix_apply,
        Fin.val_succ, Fin.val_zero, zero_add]; norm_num
    have hB_zero : ∀ i : Fin n, B i.succ 0 = 0 := fun i ↦ by
      simpa only [B, Matrix.submatrix_apply, hsucc0] using
        dirichlet_sub_off_zero a b j E (i := i.succ.succ) (k := 0) (by simp) (by simp) (by simp)
    have hB_minor : B.submatrix Fin.succ Fin.succ =
        E • (1 : Matrix (Fin n) (Fin n) ℂ) - complexDirichletMatrix a b (j + 2) n := by
      have hcomp : B.submatrix Fin.succ Fin.succ =
          (M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
        ext i k; simp [B, show c1.succAbove k.succ = k.succ.succ by ext; simp [c1, Fin.succAbove]]
      rw [hcomp, hsub0, submatrix_dirichlet_succ, show j + 1 + 1 = j + 2 by ring]
    rw [Matrix.det_succ_column B 0, Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero, hB00, hB_minor,
      hB_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [complexDirichletPoly_def]
  change M.det = _
  rw [Matrix.det_succ_row M 0, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hM00 : M 0 0 = E - (b j : ℂ) := by simp [M, complexDirichletMatrix_apply]
  have hM01 : M 0 c1 = -a j := by
    have hne : (0 : Fin (n + 2)) ≠ c1 := (Fin.succ_ne_zero _).symm
    simp only [M, c1, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte,
      smul_zero, zero_sub, complexDirichletMatrix_apply, Fin.val_zero, Fin.val_succ, zero_add]
    norm_num
  have hM_rest : ∀ k : Fin n, M 0 k.succ.succ = 0 := fun k ↦
    dirichlet_sub_off_zero a b j E (i := 0) (k := k.succ.succ) (by simp) (by simp) (by simp)
  simp only [Fin.val_zero, zero_add, pow_zero, one_mul, Fin.succAbove_zero, hsub0, hM00,
    hM_rest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  change (E - (b j : ℂ)) * (E • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
        complexDirichletMatrix a b (j + 1) (n + 1)).det +
      (-1 : ℂ) ^ (c1 : ℕ) * M 0 c1 * B.det = _
  rw [hM01, hB_det, show (c1 : ℕ) = 1 from rfl, pow_one, complexDirichletPoly_def,
    complexDirichletPoly_def,
    ← show a j * star (a j) = ((‖a j‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]]
  ring

private theorem jacobiCocycleProd_succ_eq_dirichlet (a : ℤ → ℂ) (b : ℤ → ℝ) (E : ℂ) (m : ℕ)
    (j : ℤ) : jacobiCocycleProd a b E (m + 1) j = Matrix.of
      ![![complexDirichletPoly a b j (m + 1) E,
          -star (a (j - 1)) * complexDirichletPoly a b (j + 1) m E],
        ![a (j + m) * complexDirichletPoly a b j m E,
          if 1 ≤ m then
            -star (a (j - 1)) * a (j + m) * complexDirichletPoly a b (j + 1) (m - 1) E
          else 0]] := by
  induction m with
  | zero => ext i k; fin_cases i <;> fin_cases k <;> simp
  | succ m ih =>
    rw [jacobiCocycleProd_succ, ih]
    refine Matrix.ext fun i k ↦ ?_
    revert i k
    rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, jacobiCocycle_apply_zero_zero, jacobiCocycle_apply_zero_one]
      have hnormSq : star (a (j + (m : ℤ))) * a (j + (m : ℤ)) =
          ((‖a (j + (m : ℤ))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [show j + ((m + 1 : ℕ) : ℤ) - 1 = j + (m : ℤ) by push_cast; ring,
        complexDirichletPoly_succ_succ a b j m E, ← hnormSq]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, jacobiCocycle_apply_zero_zero, jacobiCocycle_apply_zero_one]
      cases m with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_one, show ¬ (1 ≤ 0) by decide, ↓reduceIte,
          complexDirichletPoly_zero, complexDirichletPoly_one, mul_one, mul_zero, add_zero]; ring
      | succ k =>
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        have hnormSq : star (a (j + 1 + (k : ℤ))) * a (j + 1 + (k : ℤ)) =
            ((‖a (j + 1 + (k : ℤ))‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        rw [show j + ((k + 1 + 1 : ℕ) : ℤ) = j + 1 + ((k + 1 : ℕ) : ℤ) by push_cast; ring,
          show j + 1 + ((k + 1 : ℕ) : ℤ) - 1 = j + 1 + (k : ℤ) by push_cast; ring,
          show j + ((k + 1 : ℕ) : ℤ) = j + 1 + (k : ℤ) by push_cast; ring,
          complexDirichletPoly_succ_succ a b (j + 1) k E, ← hnormSq]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, jacobiCocycle_apply_one_zero, jacobiCocycle_apply_one_one,
        Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, zero_mul, add_zero]; ring

/-- Top-left entry `(0, 0)` of $B^E_N(j)$ equals $p_N(j, E)$ for every $N \in \mathbb{N}$. -/
theorem jacobiCocycleProd_apply_zero_zero (a : ℤ → ℂ) (b : ℤ → ℝ) (E : ℂ) (N : ℕ) (j : ℤ) :
    jacobiCocycleProd a b E N j 0 0 = complexDirichletPoly a b j N E := by
  cases N with | zero => simp | succ m => rw [jacobiCocycleProd_succ_eq_dirichlet]; rfl

/-- Top-right entry `(0, 1)` of $B^E_N(j)$ for $N \ge 1$:
$B^E_N(j)_{0,1} = -\overline{a_{j-1}} p_{N-1}(j + 1, E)$. -/
theorem jacobiCocycleProd_apply_zero_one (a : ℤ → ℂ) (b : ℤ → ℝ) (E : ℂ) {N : ℕ} (hN : 1 ≤ N)
    (j : ℤ) : jacobiCocycleProd a b E N j 0 1 =
      -star (a (j - 1)) * complexDirichletPoly a b (j + 1) (N - 1) E := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [jacobiCocycleProd_succ_eq_dirichlet]; simp

/-- Bottom-left entry `(1, 0)` of $B^E_N(j)$ for $N \ge 1$:
$B^E_N(j)_{1,0} = a_{j+N-1} p_{N-1}(j, E)$. -/
theorem jacobiCocycleProd_apply_one_zero (a : ℤ → ℂ) (b : ℤ → ℝ) (E : ℂ) {N : ℕ} (hN : 1 ≤ N)
    (j : ℤ) : jacobiCocycleProd a b E N j 1 0 =
      a (j + (N : ℤ) - 1) * complexDirichletPoly a b j (N - 1) E := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [show j + ((m + 1 : ℕ) : ℤ) - 1 = j + m by push_cast; ring,
    jacobiCocycleProd_succ_eq_dirichlet]; simp

/-- Bottom-right entry `(1, 1)` of $B^E_N(j)$ for $N \ge 1$, using $0$ for $p_{-1}$ when $N = 1$.
-/
theorem jacobiCocycleProd_apply_one_one (a : ℤ → ℂ) (b : ℤ → ℝ) (E : ℂ) {N : ℕ} (hN : 1 ≤ N)
    (j : ℤ) : jacobiCocycleProd a b E N j 1 1 =
      if 2 ≤ N then
        -star (a (j - 1)) * a (j + (N : ℤ) - 1) * complexDirichletPoly a b (j + 1) (N - 2) E
      else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [jacobiCocycleProd_succ_eq_dirichlet]
  cases m with
  | zero => simp
  | succ k =>
    rw [show j + ((k + 1 + 1 : ℕ) : ℤ) - 1 = j + ((k + 1 : ℕ) : ℤ) by push_cast; ring]; simp

/-- Exact Dirichlet determinant matrix representation of $B^E_{n+2}(j)$. -/
theorem jacobiCocycleProd_eq_dirichlet_succ_succ (a : ℤ → ℂ) (b : ℤ → ℝ) (E : ℂ) (n : ℕ)
    (j : ℤ) : jacobiCocycleProd a b E (n + 2) j = Matrix.of
      ![![complexDirichletPoly a b j (n + 2) E,
          -star (a (j - 1)) * complexDirichletPoly a b (j + 1) (n + 1) E],
        ![a (j + n + 1) * complexDirichletPoly a b j (n + 1) E,
          -star (a (j - 1)) * a (j + n + 1) * complexDirichletPoly a b (j + 1) n E]] := by
  have h := jacobiCocycleProd_succ_eq_dirichlet a b E (n + 1) j
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at h
  rwa [show j + ((n + 1 : ℕ) : ℤ) = j + n + 1 by push_cast; ring] at h

/-- If $N \ge 1$, $a_{j-1} = 0$, $a_{j+N-1} = 0$, and $p_N(j, E) = 0$, then $B^E_N(j) = 0$. -/
theorem jacobiCocycleProd_eq_zero_of_zero_hoppings_of_poly_zero {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ}
    {N : ℕ} (hN : 1 ≤ N) {j : ℤ} (hleft : a (j - 1) = 0) (hright : a (j + (N : ℤ) - 1) = 0)
    (hpoly : complexDirichletPoly a b j N E = 0) : jacobiCocycleProd a b E N j = 0 := by
  ext i k; fin_cases i <;> fin_cases k
  · simp [jacobiCocycleProd_apply_zero_zero, hpoly]
  · simp [jacobiCocycleProd_apply_zero_one a b E hN j, hleft]
  · simp [jacobiCocycleProd_apply_one_zero a b E hN j, hright]
  · simp [jacobiCocycleProd_apply_one_one a b E hN j, hleft, hright]

/-! ### Complex Wronskian and Modulus Constancy -/

/-- The complex Jacobi Wronskian $W_a(u, w)_m := a_m (u_{m+1} w_m - u_m w_{m+1})$. -/
def complexWronskian (a u w : ℤ → ℂ) (m : ℤ) : ℂ :=
  a m * (u (m + 1) * w m - u m * w (m + 1))

lemma complexWronskian_def (a u w : ℤ → ℂ) (m : ℤ) :
    complexWronskian a u w m = a m * (u (m + 1) * w m - u m * w (m + 1)) := by rfl

@[simp, grind =] lemma complexWronskian_apply (a u w : ℤ → ℂ) (m : ℤ) :
    complexWronskian a u w m = a m * (u (m + 1) * w m - u m * w (m + 1)) := by rfl

/-- Determinant expression:
$W_a(u, w)_m = a_m \det \begin{pmatrix} u_{m+1} & w_{m+1} \\ u_m & w_m \end{pmatrix}$. -/
theorem complexWronskian_eq_mul_det (a u w : ℤ → ℂ) (m : ℤ) :
    complexWronskian a u w m = a m * (Matrix.of ![![u (m + 1), w (m + 1)], ![u m, w m]]).det := by
  rw [complexWronskian_apply, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- One-step complex Wronskian identity:
$W_a(u, w)_m = \overline{a_{m-1}} (u_m w_{m-1} - u_{m-1} w_m)$ along formal solutions at $m$. -/
theorem complexWronskian_step {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {u w : ℤ → ℂ} {m : ℤ}
    (hu : complexFormalDiff a b u m = E * u m) (hw : complexFormalDiff a b w m = E * w m) :
    complexWronskian a u w m = star (a (m - 1)) * (u m * w (m - 1) - u (m - 1) * w m) := by
  simp only [complexFormalDiff_apply] at hu hw
  rw [complexWronskian_apply]
  linear_combination w m * hu - u m * hw

/-- **Modulus constancy of the complex Wronskian on intervals**: if $m_1 \le m_2$ and $u, w$
satisfy $\tau_{a,b} u = E u$ and $\tau_{a,b} w = E w$ on $(m_1, m_2]$, then
$|W_a(u, w)_{m_2}| = |W_a(u, w)_{m_1}|$. -/
theorem norm_complexWronskian_eq_of_formalDiff_eq_Icc {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ}
    {u w : ℤ → ℂ} {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂)
    (hu : ∀ k, m₁ < k → k ≤ m₂ → complexFormalDiff a b u k = E * u k)
    (hw : ∀ k, m₁ < k → k ≤ m₂ → complexFormalDiff a b w k = E * w k) :
    ‖complexWronskian a u w m₂‖ = ‖complexWronskian a u w m₁‖ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m₂ = m₁ + n := ⟨(m₂ - m₁).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := complexWronskian_step (hu (m₁ + (k + 1 : ℕ)) (by omega) (le_refl _))
      (hw (m₁ + (k + 1 : ℕ)) (by omega) (le_refl _))
    have hnorm : ‖complexWronskian a u w (m₁ + (k + 1 : ℕ))‖ =
        ‖complexWronskian a u w (m₁ + k)‖ := by
      rw [hstep, show m₁ + ((k + 1 : ℕ) : ℤ) - 1 = m₁ + k by push_cast; ring, norm_mul, norm_star,
        complexWronskian_apply, norm_mul,
        show m₁ + (k : ℤ) + 1 = m₁ + ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [hnorm]
    exact ih (by omega) (fun j hj1 hj2 ↦ hu j hj1 (by omega)) (fun j hj1 hj2 ↦ hw j hj1 (by omega))

/-- Whole-line modulus constancy of the complex Wronskian for global formal solutions. -/
theorem norm_complexWronskian_eq_of_formalDiff_eq {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ}
    {u w : ℤ → ℂ} (hu : ∀ k : ℤ, complexFormalDiff a b u k = E * u k)
    (hw : ∀ k : ℤ, complexFormalDiff a b w k = E * w k) (m₁ m₂ : ℤ) :
    ‖complexWronskian a u w m₂‖ = ‖complexWronskian a u w m₁‖ := by
  rcases le_total m₁ m₂ with h | h
  · exact norm_complexWronskian_eq_of_formalDiff_eq_Icc h (fun k _ _ ↦ hu k) (fun k _ _ ↦ hw k)
  · exact (norm_complexWronskian_eq_of_formalDiff_eq_Icc h (fun k _ _ ↦ hu k)
      (fun k _ _ ↦ hw k)).symm

/-! ### Restricted Formal Solutions and Zero-Hopping Decoupling -/

section Restricted

variable (a : ℤ → ℂ) (b : ℤ → ℝ) (E : ℂ)

/-- Formal Dirichlet eigenvalue equation $J_{(j_0, +)} \phi = E \phi$ on $(j_0, +\infty)$. -/
def IsRightHalfSol (j₀ : ℤ) (ϕ : ℤ → ℂ) : Prop :=
  (∀ j > j₀ + 1, complexFormalDiff a b ϕ j = E * ϕ j) ∧
    a (j₀ + 1) * ϕ (j₀ + 2) + (b (j₀ + 1) : ℂ) * ϕ (j₀ + 1) = E * ϕ (j₀ + 1)

lemma isRightHalfSol_def (j₀ : ℤ) (ϕ : ℤ → ℂ) : IsRightHalfSol a b E j₀ ϕ =
    ((∀ j > j₀ + 1, complexFormalDiff a b ϕ j = E * ϕ j) ∧
      a (j₀ + 1) * ϕ (j₀ + 2) + (b (j₀ + 1) : ℂ) * ϕ (j₀ + 1) = E * ϕ (j₀ + 1)) := by rfl

@[simp, grind =] lemma isRightHalfSol_iff (j₀ : ℤ) (ϕ : ℤ → ℂ) : IsRightHalfSol a b E j₀ ϕ ↔
    (∀ j > j₀ + 1, complexFormalDiff a b ϕ j = E * ϕ j) ∧
      a (j₀ + 1) * ϕ (j₀ + 2) + (b (j₀ + 1) : ℂ) * ϕ (j₀ + 1) = E * ϕ (j₀ + 1) := by rfl

/-- Formal Dirichlet eigenvalue equation $J_{(-, j_0]} \phi = E \phi$ on $(-\infty, j_0]$. -/
def IsLeftHalfSol (j₀ : ℤ) (ϕ : ℤ → ℂ) : Prop :=
  (∀ j < j₀, complexFormalDiff a b ϕ j = E * ϕ j) ∧
    star (a (j₀ - 1)) * ϕ (j₀ - 1) + (b j₀ : ℂ) * ϕ j₀ = E * ϕ j₀

lemma isLeftHalfSol_def (j₀ : ℤ) (ϕ : ℤ → ℂ) : IsLeftHalfSol a b E j₀ ϕ =
    ((∀ j < j₀, complexFormalDiff a b ϕ j = E * ϕ j) ∧
      star (a (j₀ - 1)) * ϕ (j₀ - 1) + (b j₀ : ℂ) * ϕ j₀ = E * ϕ j₀) := by rfl

@[simp, grind =] lemma isLeftHalfSol_iff (j₀ : ℤ) (ϕ : ℤ → ℂ) : IsLeftHalfSol a b E j₀ ϕ ↔
    (∀ j < j₀, complexFormalDiff a b ϕ j = E * ϕ j) ∧
      star (a (j₀ - 1)) * ϕ (j₀ - 1) + (b j₀ : ℂ) * ϕ j₀ = E * ϕ j₀ := by rfl

/-- Formal Dirichlet eigenvalue equation $J_{(j_1, j_2]} \phi = E \phi$ on $(j_1, j_2]$. -/
def IsFiniteIntervalSol (j₁ j₂ : ℤ) (ϕ : ℤ → ℂ) : Prop :=
  ∀ j, j₁ < j → j ≤ j₂ →
    (if j = j₁ + 1 then 0 else star (a (j - 1)) * ϕ (j - 1)) +
      (if j = j₂ then 0 else a j * ϕ (j + 1)) + (b j : ℂ) * ϕ j = E * ϕ j

lemma isFiniteIntervalSol_def (j₁ j₂ : ℤ) (ϕ : ℤ → ℂ) : IsFiniteIntervalSol a b E j₁ j₂ ϕ =
    (∀ j, j₁ < j → j ≤ j₂ →
      (if j = j₁ + 1 then 0 else star (a (j - 1)) * ϕ (j - 1)) +
        (if j = j₂ then 0 else a j * ϕ (j + 1)) + (b j : ℂ) * ϕ j = E * ϕ j) := by rfl

@[simp, grind =] lemma isFiniteIntervalSol_iff (j₁ j₂ : ℤ) (ϕ : ℤ → ℂ) :
    IsFiniteIntervalSol a b E j₁ j₂ ϕ ↔
      ∀ j, j₁ < j → j ≤ j₂ →
        (if j = j₁ + 1 then 0 else star (a (j - 1)) * ϕ (j - 1)) +
          (if j = j₂ then 0 else a j * ϕ (j + 1)) + (b j : ℂ) * ϕ j = E * ϕ j := by rfl

end Restricted

lemma IsRightHalfSol.congr {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ} {ϕ ψ : ℤ → ℂ}
    (hϕ : IsRightHalfSol a b E j₀ ϕ) (heq : ∀ j > j₀, ϕ j = ψ j) : IsRightHalfSol a b E j₀ ψ := by
  rw [isRightHalfSol_iff] at hϕ ⊢
  refine ⟨fun j hj ↦ ?_, by simpa [heq (j₀ + 2) (by omega), heq (j₀ + 1) (by omega)] using hϕ.2⟩
  have h := hϕ.1 j hj; simp only [complexFormalDiff_apply] at h ⊢
  rwa [heq (j - 1) (by omega), heq (j + 1) (by omega), heq j (by omega)] at h

lemma IsRightHalfSol.smul {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ} {ϕ : ℤ → ℂ}
    (hϕ : IsRightHalfSol a b E j₀ ϕ) (c : ℂ) : IsRightHalfSol a b E j₀ (fun j ↦ c * ϕ j) := by
  rw [isRightHalfSol_iff] at hϕ ⊢
  refine ⟨fun j hj ↦ ?_, by linear_combination c * hϕ.2⟩
  have h := hϕ.1 j hj; simp only [complexFormalDiff_apply] at h ⊢; linear_combination c * h

lemma IsLeftHalfSol.congr {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ} {ϕ ψ : ℤ → ℂ}
    (hϕ : IsLeftHalfSol a b E j₀ ϕ) (heq : ∀ j ≤ j₀, ϕ j = ψ j) : IsLeftHalfSol a b E j₀ ψ := by
  rw [isLeftHalfSol_iff] at hϕ ⊢
  refine ⟨fun j hj ↦ ?_, by simpa [heq (j₀ - 1) (by omega), heq j₀ (le_refl _)] using hϕ.2⟩
  have h := hϕ.1 j hj; simp only [complexFormalDiff_apply] at h ⊢
  rwa [heq (j - 1) (by omega), heq (j + 1) (by omega), heq j (by omega)] at h

lemma IsLeftHalfSol.smul {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ} {ϕ : ℤ → ℂ}
    (hϕ : IsLeftHalfSol a b E j₀ ϕ) (c : ℂ) : IsLeftHalfSol a b E j₀ (fun j ↦ c * ϕ j) := by
  rw [isLeftHalfSol_iff] at hϕ ⊢
  refine ⟨fun j hj ↦ ?_, by linear_combination c * hϕ.2⟩
  have h := hϕ.1 j hj; simp only [complexFormalDiff_apply] at h ⊢; linear_combination c * h

lemma IsFiniteIntervalSol.congr {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₁ j₂ : ℤ} {ϕ ψ : ℤ → ℂ}
    (hϕ : IsFiniteIntervalSol a b E j₁ j₂ ϕ) (heq : ∀ j, j₁ < j → j ≤ j₂ → ϕ j = ψ j) :
    IsFiniteIntervalSol a b E j₁ j₂ ψ := by
  rw [isFiniteIntervalSol_iff] at hϕ ⊢
  intro j hj1 hj2
  have h := hϕ j hj1 hj2; rw [heq j hj1 hj2] at h
  have hL : (if j = j₁ + 1 then 0 else star (a (j - 1)) * ϕ (j - 1)) =
      if j = j₁ + 1 then 0 else star (a (j - 1)) * ψ (j - 1) := by
    split_ifs with h1; · rfl
    · rw [heq (j - 1) (by omega) (by omega)]
  have hR : (if j = j₂ then 0 else a j * ϕ (j + 1)) =
      if j = j₂ then 0 else a j * ψ (j + 1) := by
    split_ifs with h2; · rfl
    · rw [heq (j + 1) (by omega) (by omega)]
  rwa [hL, hR] at h

/-- **Zero-hopping decoupling (right half-line)**: if $a_{j_0} = 0$, every formal solution on
$(j_0, +\infty)$ satisfies `IsRightHalfSol a b E j₀`. -/
theorem isRightHalfSol_of_formalDiff_eq {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ} {ψ : ℤ → ℂ}
    (ha : a j₀ = 0) (hψ : ∀ j > j₀, complexFormalDiff a b ψ j = E * ψ j) :
    IsRightHalfSol a b E j₀ ψ := by
  rw [isRightHalfSol_iff]
  refine ⟨fun j hj ↦ hψ j (by omega), ?_⟩
  have h1 := hψ (j₀ + 1) (by omega)
  simp only [complexFormalDiff_apply, add_sub_cancel_right, ha, star_zero, zero_mul, zero_add] at h1
  simpa [show j₀ + 1 + 1 = j₀ + 2 by ring] using h1

/-- **Zero-hopping decoupling (left half-line)**: if $a_{j_0} = 0$, every formal solution on
$(-\infty, j_0]$ satisfies `IsLeftHalfSol a b E j₀`. -/
theorem isLeftHalfSol_of_formalDiff_eq {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ} {ψ : ℤ → ℂ}
    (ha : a j₀ = 0) (hψ : ∀ j ≤ j₀, complexFormalDiff a b ψ j = E * ψ j) :
    IsLeftHalfSol a b E j₀ ψ := by
  rw [isLeftHalfSol_iff]
  exact ⟨fun j hj ↦ hψ j (le_of_lt hj),
    by simpa [complexFormalDiff_apply, ha] using hψ j₀ (le_refl _)⟩

/-- **Zero-hopping decoupling (finite interval)**: if $a_{j_1} = a_{j_2} = 0$, every formal
solution on $(j_1, j_2]$ satisfies `IsFiniteIntervalSol a b E j₁ j₂`. -/
theorem isFiniteIntervalSol_of_formalDiff_eq {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₁ j₂ : ℤ}
    {ψ : ℤ → ℂ} (ha₁ : a j₁ = 0) (ha₂ : a j₂ = 0)
    (hψ : ∀ j, j₁ < j → j ≤ j₂ → complexFormalDiff a b ψ j = E * ψ j) :
    IsFiniteIntervalSol a b E j₁ j₂ ψ := by
  rw [isFiniteIntervalSol_iff]
  intro j hj1 hj2
  have hj := hψ j hj1 hj2; simp only [complexFormalDiff_apply] at hj
  by_cases h1 : j = j₁ + 1 <;> by_cases h2 : j = j₂
  · subst h1; subst h2; simp only [↓reduceIte, zero_add]; simpa [ha₁, ha₂] using hj
  · subst h1; simp only [↓reduceIte, h2, zero_add]; simpa [ha₁] using hj
  · subst h2; simp only [h1, ↓reduceIte, add_zero]; simpa [ha₂] using hj
  · simpa [h1, h2] using hj

/-- Zero-extension gluing (right half-line): if $a_{j_0} = 0$ and $\phi$ solves
`IsRightHalfSol a b E j₀` while vanishing on $(-\infty, j_0]$, then $\tau_{a,b} \phi = E \phi$. -/
theorem formalDiff_eq_of_isRightHalfSol_of_zero {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ}
    {ϕ : ℤ → ℂ} (ha : a j₀ = 0) (hϕ : IsRightHalfSol a b E j₀ ϕ)
    (hsupp : ∀ j ≤ j₀, ϕ j = 0) (j : ℤ) : complexFormalDiff a b ϕ j = E * ϕ j := by
  rw [isRightHalfSol_iff] at hϕ
  by_cases hj : j₀ + 1 < j
  · exact hϕ.1 j hj
  · by_cases hj1 : j = j₀ + 1
    · subst hj1
      simp only [complexFormalDiff_apply, add_sub_cancel_right, ha, star_zero, zero_mul, zero_add,
        show j₀ + 1 + 1 = j₀ + 2 by ring]
      exact hϕ.2
    · by_cases hj0 : j = j₀
      · subst hj0; simp [complexFormalDiff_apply, ha, hsupp j (le_refl _), hsupp (j - 1) (by omega)]
      · simp [complexFormalDiff_apply, hsupp (j - 1) (by omega), hsupp j (by omega),
          hsupp (j + 1) (by omega)]

/-- Zero-extension gluing (left half-line): if $a_{j_0} = 0$ and $\phi$ solves
`IsLeftHalfSol a b E j₀` while vanishing on $(j_0, +\infty)$, then $\tau_{a,b} \phi = E \phi$. -/
theorem formalDiff_eq_of_isLeftHalfSol_of_zero {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ}
    {ϕ : ℤ → ℂ} (ha : a j₀ = 0) (hϕ : IsLeftHalfSol a b E j₀ ϕ)
    (hsupp : ∀ j > j₀, ϕ j = 0) (j : ℤ) : complexFormalDiff a b ϕ j = E * ϕ j := by
  rw [isLeftHalfSol_iff] at hϕ
  by_cases hj : j < j₀
  · exact hϕ.1 j hj
  · by_cases hj0 : j = j₀
    · subst hj0; simp only [complexFormalDiff_apply, ha, zero_mul, add_zero]; exact hϕ.2
    · by_cases hj1 : j = j₀ + 1
      · subst hj1
        simp [complexFormalDiff_apply, ha, hsupp (j₀ + 1) (by omega), hsupp (j₀ + 2) (by omega),
          show j₀ + 1 + 1 = j₀ + 2 by ring]
      · simp [complexFormalDiff_apply, hsupp (j - 1) (by omega), hsupp j (by omega),
          hsupp (j + 1) (by omega)]

/-- Zero-extension gluing (finite interval): if $a_{j_1} = a_{j_2} = 0$ and $\phi$ solves
`IsFiniteIntervalSol a b E j₁ j₂` while vanishing outside $(j_1, j_2]$, then
$\tau_{a,b} \phi = E \phi$. -/
theorem formalDiff_eq_of_isFiniteIntervalSol_of_zero {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₁ j₂ : ℤ}
    {ϕ : ℤ → ℂ} (ha₁ : a j₁ = 0) (ha₂ : a j₂ = 0) (hϕ : IsFiniteIntervalSol a b E j₁ j₂ ϕ)
    (hsupp : ∀ j, j ≤ j₁ ∨ j₂ < j → ϕ j = 0) (j : ℤ) : complexFormalDiff a b ϕ j = E * ϕ j := by
  rw [isFiniteIntervalSol_iff] at hϕ
  by_cases hin : j₁ < j ∧ j ≤ j₂
  · have h := hϕ j hin.1 hin.2; simp only [complexFormalDiff_apply]
    by_cases h1 : j = j₁ + 1 <;> by_cases h2 : j = j₂
    · subst h1; subst h2; simpa [ha₁, ha₂] using h
    · subst h1; simpa [h2, ha₁] using h
    · subst h2; simpa [h1, ha₂] using h
    · simpa [h1, h2] using h
  · have hL : star (a (j - 1)) * ϕ (j - 1) = 0 := by
      by_cases hprev : j - 1 = j₂
      · rw [hprev, ha₂, star_zero, zero_mul]
      · rw [hsupp (j - 1) (by omega), mul_zero]
    have hR : a j * ϕ (j + 1) = 0 := by
      by_cases hnext : j = j₁
      · rw [hnext, ha₁, zero_mul]
      · rw [hsupp (j + 1) (by omega), mul_zero]
    rw [complexFormalDiff_apply, hsupp j (by omega), hL, hR]; ring

private lemma jacobiTransfer_mulVec_one {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {j : ℤ} (ha : a j ≠ 0)
    (w : Fin 2 → ℂ) : (jacobiTransfer a b E j *ᵥ w) 1 = w 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobiTransfer_apply_one_zero,
    jacobiTransfer_apply_one_one, zero_mul, add_zero, inv_mul_cancel₀ ha, one_mul]

private lemma jacobiTransfer_mulVec_backProd_succ {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {j₀ : ℤ}
    (ha : ∀ j < j₀, a j ≠ 0) (n : ℕ) (w : Fin 2 → ℂ) :
    jacobiTransfer a b E (j₀ - n - 1) *ᵥ (jacobiTransferBackProd a b E (n + 1) j₀ *ᵥ w) =
      jacobiTransferBackProd a b E n j₀ *ᵥ w := by
  have hadd := jacobiTransferBackProd_add b E (m := n) (n := 1) (j := j₀)
    (fun k hk ↦ ⟨ha _ (by omega), ha _ (by omega)⟩)
  rw [hadd, jacobiTransferBackProd_one, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  have hunit : IsUnit (jacobiTransfer a b E (j₀ - n - 1)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_jacobiTransfer b E (ha (j₀ - n - 1 - 1) (by omega)) (ha (j₀ - n - 1) (by omega)))
  rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]

private lemma formalDiff_fwdOrbit {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {j₀ : ℤ}
    (ha : ∀ j ≥ j₀, a j ≠ 0) (v₀ v₁ : ℂ) {ϕ : ℤ → ℂ}
    (hϕ : ∀ n : ℕ, ϕ (j₀ + n) = (jacobiTransferProd a b E n j₀ *ᵥ ![v₀, v₁]) 0) :
    ϕ j₀ = v₀ ∧ ∀ n : ℕ, complexFormalDiff a b ϕ (j₀ + (n + 1 : ℕ)) =
      E * ϕ (j₀ + (n + 1 : ℕ)) := by
  let wf : ℕ → Fin 2 → ℂ := fun n ↦ jacobiTransferProd a b E n j₀ *ᵥ ![v₀, v₁]
  have hsnd : ∀ n : ℕ, wf (n + 1) 1 = wf n 0 := fun n ↦ by
    change (jacobiTransferProd a b E (n + 1) j₀ *ᵥ ![v₀, v₁]) 1 = wf n 0
    rw [jacobiTransferProd_succ, ← Matrix.mulVec_mulVec]
    exact jacobiTransfer_mulVec_one b E (ha (j₀ + n) (by omega)) (wf n)
  have hpair : ∀ n : ℕ, wf (n + 1) = ![ϕ (j₀ + (n + 1 : ℕ)), ϕ (j₀ + n)] := fun n ↦ by
    rw [funext_iff, Fin.forall_fin_two]
    exact ⟨(hϕ (n + 1)).symm, (hsnd n).trans (hϕ n).symm⟩
  refine ⟨by simpa [wf] using hϕ 0, fun n ↦ ?_⟩
  rw [complexFormalDiff_eq_iff_jacobiTransfer b E ϕ (ha _ (by omega)),
    show j₀ + ((n + 1 : ℕ) : ℤ) - 1 = j₀ + n by push_cast; ring, ← hpair n,
    show j₀ + ((n + 1 : ℕ) : ℤ) + 1 = j₀ + ((n + 2 : ℕ) : ℤ) by push_cast; ring,
    ← hpair (n + 1)]
  change jacobiTransfer a b E (j₀ + ((n + 1 : ℕ) : ℤ)) *ᵥ wf (n + 1) =
    jacobiTransferProd a b E (n + 1 + 1) j₀ *ᵥ ![v₀, v₁]
  rw [jacobiTransferProd_succ, ← Matrix.mulVec_mulVec]

private lemma formalDiff_backOrbit {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) {j₀ : ℤ}
    (ha : ∀ j < j₀, a j ≠ 0) (v₀ v₁ : ℂ) {ϕ : ℤ → ℂ}
    (hϕ : ∀ n : ℕ, ϕ (j₀ - n) = (jacobiTransferBackProd a b E n j₀ *ᵥ ![v₀, v₁]) 0) :
    ϕ j₀ = v₀ ∧ ϕ (j₀ - 1) = v₁ ∧ ∀ j < j₀, complexFormalDiff a b ϕ j = E * ϕ j := by
  let wb : ℕ → Fin 2 → ℂ := fun n ↦ jacobiTransferBackProd a b E n j₀ *ᵥ ![v₀, v₁]
  have hstep : ∀ n : ℕ, jacobiTransfer a b E (j₀ - n - 1) *ᵥ wb (n + 1) = wb n := fun n ↦
    jacobiTransfer_mulVec_backProd_succ b E ha n ![v₀, v₁]
  have hsnd : ∀ n : ℕ, wb n 1 = wb (n + 1) 0 := fun n ↦ by
    have h := congrFun (hstep n) 1
    rw [jacobiTransfer_mulVec_one b E (ha (j₀ - n - 1) (by omega)) (wb (n + 1))] at h
    exact h.symm
  have hpair : ∀ n : ℕ, wb n = ![ϕ (j₀ - n), ϕ (j₀ - n - 1)] := fun n ↦ by
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨(hϕ n).symm, ?_⟩
    have h := hϕ (n + 1)
    rw [show j₀ - ((n + 1 : ℕ) : ℤ) = j₀ - n - 1 by push_cast; ring] at h
    exact (hsnd n).trans h.symm
  refine ⟨by simpa [wb] using hϕ 0, by simpa [wb] using (congrFun (hpair 0) 1).symm, fun j hj ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = j₀ - n - 1 := ⟨(j₀ - 1 - j).toNat, by omega⟩
  rw [complexFormalDiff_eq_iff_jacobiTransfer b E ϕ (ha (j₀ - n - 1) (by omega))]
  have h1 : j₀ - (n : ℤ) - 1 = j₀ - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [show j₀ - (n : ℤ) - 1 + 1 = j₀ - n by ring, ← hpair n, h1, ← hpair (n + 1), ← h1]
  exact hstep n

/-- Transfer-matrix propagation for `IsRightHalfSol a b E j₀ ϕ` when $a_j \ne 0$ for $j > j_0$. -/
theorem IsRightHalfSol.jacobiTransferProd_mulVec {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ}
    {ϕ : ℤ → ℂ} (hϕ : IsRightHalfSol a b E j₀ ϕ) (ha : ∀ j > j₀, a j ≠ 0) (k : ℕ) :
    jacobiTransferProd a b E (k + 1) (j₀ + 1) *ᵥ ![ϕ (j₀ + 1), 0] =
      ![ϕ (j₀ + 2 + k), ϕ (j₀ + 1 + k)] := by
  rw [isRightHalfSol_iff] at hϕ
  have hstep1 : jacobiTransfer a b E (j₀ + 1) *ᵥ ![ϕ (j₀ + 1), 0] = ![ϕ (j₀ + 2), ϕ (j₀ + 1)] := by
    have ha1 : a (j₀ + 1) ≠ 0 := ha (j₀ + 1) (by omega)
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, by simpa using jacobiTransfer_mulVec_one b E ha1 ![ϕ (j₀ + 1), 0]⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobiTransfer_apply_zero_zero,
      jacobiTransfer_apply_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    field_simp [ha1]; linear_combination -hϕ.2
  rw [jacobiTransferProd_succ_right, ← Matrix.mulVec_mulVec, hstep1,
    show j₀ + 1 + 1 = j₀ + 2 by ring]
  have hfwd := ComplexJacobi.jacobiTransferProd_mulVec (a := a) (b := b) (E := E) (ψ := ϕ)
    (j := j₀ + 2) (n := k) (fun i _ ↦ ha (j₀ + 2 + i) (by omega))
    (fun i _ ↦ hϕ.1 (j₀ + 2 + i) (by omega))
  simpa [show j₀ + 2 - 1 = j₀ + 1 by ring, show j₀ + 2 + (k : ℤ) - 1 = j₀ + 1 + k by ring]
    using hfwd

/-- Uniqueness on $(j_0, +\infty)$ for `IsRightHalfSol`: when $a_j \ne 0$ for all $j > j_0$, two
right half-line solutions agreeing at $j_0 + 1$ coincide for all $j > j_0$. -/
theorem IsRightHalfSol.eq_on_gt_of_eq_succ {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ}
    {ϕ ψ : ℤ → ℂ} (hϕ : IsRightHalfSol a b E j₀ ϕ) (hψ : IsRightHalfSol a b E j₀ ψ)
    (ha : ∀ j > j₀, a j ≠ 0) (hinit : ϕ (j₀ + 1) = ψ (j₀ + 1)) {j : ℤ} (hj : j₀ < j) :
    ϕ j = ψ j := by
  by_cases hj1 : j = j₀ + 1
  · rwa [hj1]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = j₀ + 2 + k := ⟨(j - (j₀ + 2)).toNat, by omega⟩
    have h1 := hϕ.jacobiTransferProd_mulVec ha k
    have h2 := hψ.jacobiTransferProd_mulVec ha k
    rw [hinit] at h1; simpa using congrFun (h1.symm.trans h2) 0

/-- One-dimensionality on $(j_0, +\infty)$ for `IsRightHalfSol`: when $a_j \ne 0$ for all
$j > j_0$ and $\psi(j_0 + 1) \ne 0$, every solution $\phi$ is a scalar multiple of $\psi$ on
$\{j \in \mathbb{Z} \mid j > j_0\}$. -/
theorem IsRightHalfSol.eq_smul_on_gt {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ}
    {ϕ ψ : ℤ → ℂ} (hϕ : IsRightHalfSol a b E j₀ ϕ) (hψ : IsRightHalfSol a b E j₀ ψ)
    (ha : ∀ j > j₀, a j ≠ 0) (hψ1 : ψ (j₀ + 1) ≠ 0) {j : ℤ} (hj : j₀ < j) :
    ϕ j = (ϕ (j₀ + 1) / ψ (j₀ + 1)) * ψ j :=
  hϕ.eq_on_gt_of_eq_succ (hψ.smul (ϕ (j₀ + 1) / ψ (j₀ + 1))) ha
    (by rw [div_mul_cancel₀ _ hψ1]) hj

/-- Existence and uniqueness on $(j_0, +\infty)$ for `IsRightHalfSol`: when $a_j \ne 0$ for all
$j > j_0$, every initial value $c \in \mathbb{C}$ at $j_0 + 1$ generates a right half-line
solution, unique on $\{j \in \mathbb{Z} \mid j > j_0\}$. -/
theorem exists_isRightHalfSol {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) (j₀ : ℤ)
    (ha : ∀ j > j₀, a j ≠ 0) (c : ℂ) :
    ∃ ϕ : ℤ → ℂ, IsRightHalfSol a b E j₀ ϕ ∧ ϕ (j₀ + 1) = c ∧
      ∀ ψ : ℤ → ℂ, IsRightHalfSol a b E j₀ ψ → ψ (j₀ + 1) = c → ∀ j > j₀, ψ j = ϕ j := by
  let ϕ : ℤ → ℂ := fun j ↦
    if j₀ < j then (jacobiTransferProd a b E (j - j₀ - 1).toNat (j₀ + 1) *ᵥ ![c, 0]) 0 else 0
  have hϕ_val : ∀ k : ℕ, ϕ (j₀ + 1 + k) = (jacobiTransferProd a b E k (j₀ + 1) *ᵥ ![c, 0]) 0 := by
    intro k
    have hgt : j₀ < j₀ + 1 + (k : ℤ) := by omega
    have hto : (j₀ + 1 + (k : ℤ) - j₀ - 1).toNat = k := by omega
    simp only [ϕ, hgt, ↓reduceIte, hto]
  obtain ⟨hinit, hinterior⟩ := formalDiff_fwdOrbit b E (j₀ := j₀ + 1) (fun j hj ↦ ha j (by omega))
    c 0 hϕ_val
  have hsol : IsRightHalfSol a b E j₀ ϕ := by
    rw [isRightHalfSol_iff]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = j₀ + 1 + (k + 1 : ℕ) := ⟨(j - (j₀ + 2)).toNat, by omega⟩
      exact hinterior k
    · have ha1 : a (j₀ + 1) ≠ 0 := ha (j₀ + 1) (by omega)
      have hϕ2 : ϕ (j₀ + 2) = (a (j₀ + 1))⁻¹ * (E - (b (j₀ + 1) : ℂ)) * c := by
        have h2 := hϕ_val 1
        rw [show j₀ + 1 + ((1 : ℕ) : ℤ) = j₀ + 2 by ring] at h2
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc] using h2
      rw [hinit, hϕ2, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha1, one_mul]; ring
  exact ⟨ϕ, hsol, hinit, fun ψ hψ hψc j hj ↦
    hψ.eq_on_gt_of_eq_succ hsol ha (hψc.trans hinit.symm) hj⟩

/-- Backward transfer-matrix propagation for `IsLeftHalfSol a b E j₀ ϕ` when $a_j \ne 0$ for
$j < j_0$. -/
theorem IsLeftHalfSol.jacobiTransferBackProd_mulVec {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ}
    {ϕ : ℤ → ℂ} (hϕ : IsLeftHalfSol a b E j₀ ϕ) (ha : ∀ j < j₀, a j ≠ 0) (n : ℕ) :
    jacobiTransferBackProd a b E n j₀ *ᵥ ![ϕ j₀, ϕ (j₀ - 1)] = ![ϕ (j₀ - n), ϕ (j₀ - n - 1)] := by
  rw [isLeftHalfSol_iff] at hϕ
  exact ComplexJacobi.jacobiTransferBackProd_mulVec
    (fun k hk ↦ ⟨ha (j₀ - n + k - 1) (by omega), ha (j₀ - n + k) (by omega)⟩)
    (fun k hk ↦ hϕ.1 (j₀ - n + k) (by omega))

/-- Uniqueness on $(-\infty, j_0]$ for `IsLeftHalfSol`: when $a_j \ne 0$ for all $j < j_0$, two
left half-line solutions agreeing at $j_0$ coincide for all $j \le j_0$. -/
theorem IsLeftHalfSol.eq_on_le_of_eq {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ}
    {ϕ ψ : ℤ → ℂ} (hϕ : IsLeftHalfSol a b E j₀ ϕ) (hψ : IsLeftHalfSol a b E j₀ ψ)
    (ha : ∀ j < j₀, a j ≠ 0) (hinit : ϕ j₀ = ψ j₀) {j : ℤ} (hj : j ≤ j₀) :
    ϕ j = ψ j := by
  have hprev : ϕ (j₀ - 1) = ψ (j₀ - 1) := by
    rw [isLeftHalfSol_iff] at hϕ hψ
    have hstar : star (a (j₀ - 1)) ≠ 0 := star_ne_zero.mpr (ha (j₀ - 1) (by omega))
    have hdiff : star (a (j₀ - 1)) * (ϕ (j₀ - 1) - ψ (j₀ - 1)) = 0 := by
      have h1 := hϕ.2; have h2 := hψ.2; rw [hinit] at h1; linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hstar)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = j₀ - n := ⟨(j₀ - j).toNat, by omega⟩
  have h1 := hϕ.jacobiTransferBackProd_mulVec ha n
  have h2 := hψ.jacobiTransferBackProd_mulVec ha n
  rw [hinit, hprev] at h1; simpa using congrFun (h1.symm.trans h2) 0

/-- One-dimensionality on $(-\infty, j_0]$ for `IsLeftHalfSol`: when $a_j \ne 0$ for all
$j < j_0$ and $\psi(j_0) \ne 0$, every solution $\phi$ is a scalar multiple of $\psi$ on
$\{j \in \mathbb{Z} \mid j \le j_0\}$. -/
theorem IsLeftHalfSol.eq_smul_on_le {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {j₀ : ℤ}
    {ϕ ψ : ℤ → ℂ} (hϕ : IsLeftHalfSol a b E j₀ ϕ) (hψ : IsLeftHalfSol a b E j₀ ψ)
    (ha : ∀ j < j₀, a j ≠ 0) (hψ0 : ψ j₀ ≠ 0) {j : ℤ} (hj : j ≤ j₀) :
    ϕ j = (ϕ j₀ / ψ j₀) * ψ j :=
  hϕ.eq_on_le_of_eq (hψ.smul (ϕ j₀ / ψ j₀)) ha (by rw [div_mul_cancel₀ _ hψ0]) hj

/-- Existence and uniqueness on $(-\infty, j_0]$ for `IsLeftHalfSol`: when $a_j \ne 0$ for all
$j < j_0$, every initial value $c \in \mathbb{C}$ at $j_0$ generates a left half-line solution,
unique on $\{j \in \mathbb{Z} \mid j \le j_0\}$. -/
theorem exists_isLeftHalfSol {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) (j₀ : ℤ)
    (ha : ∀ j < j₀, a j ≠ 0) (c : ℂ) :
    ∃ ϕ : ℤ → ℂ, IsLeftHalfSol a b E j₀ ϕ ∧ ϕ j₀ = c ∧
      ∀ ψ : ℤ → ℂ, IsLeftHalfSol a b E j₀ ψ → ψ j₀ = c → ∀ j ≤ j₀, ψ j = ϕ j := by
  let c₁ : ℂ := (star (a (j₀ - 1)))⁻¹ * ((E - (b j₀ : ℂ)) * c)
  let ϕ : ℤ → ℂ := fun j ↦
    if j ≤ j₀ then (jacobiTransferBackProd a b E (j₀ - j).toNat j₀ *ᵥ ![c, c₁]) 0 else 0
  have hϕ_val : ∀ n : ℕ,
      ϕ (j₀ - n) = (jacobiTransferBackProd a b E n j₀ *ᵥ ![c, c₁]) 0 := fun n ↦ by
    have hle : j₀ - (n : ℤ) ≤ j₀ := by omega
    have hto : (j₀ - (j₀ - (n : ℤ))).toNat = n := by omega
    simp only [ϕ, hle, ↓reduceIte, hto]
  obtain ⟨hinit, hprev, hinterior⟩ := formalDiff_backOrbit b E ha c c₁ hϕ_val
  have hsol : IsLeftHalfSol a b E j₀ ϕ := by
    rw [isLeftHalfSol_iff]
    refine ⟨hinterior, ?_⟩
    have hstar : star (a (j₀ - 1)) ≠ 0 := star_ne_zero.mpr (ha (j₀ - 1) (by omega))
    rw [hinit, hprev]; dsimp only [c₁]; rw [← mul_assoc, mul_inv_cancel₀ hstar, one_mul]; ring
  exact ⟨ϕ, hsol, hinit, fun ψ hψ hψc j hj ↦
    hψ.eq_on_le_of_eq hsol ha (hψc.trans hinit.symm) hj⟩

/-- Uniqueness for whole-line formal solutions: when $a_j \ne 0$ for all $j \in \mathbb{Z}$, two
whole-line solutions agreeing at $j_0$ and $j_0 - 1$ coincide everywhere on $\mathbb{Z}$. -/
theorem eq_of_formalDiff_eq_of_eq_pair {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} {ϕ ψ : ℤ → ℂ} {j₀ : ℤ}
    (ha : ∀ j : ℤ, a j ≠ 0)
    (hϕ : ∀ j : ℤ, complexFormalDiff a b ϕ j = E * ϕ j)
    (hψ : ∀ j : ℤ, complexFormalDiff a b ψ j = E * ψ j)
    (h0 : ϕ j₀ = ψ j₀) (h1 : ϕ (j₀ - 1) = ψ (j₀ - 1)) : ϕ = ψ := by
  funext j
  rcases le_or_gt j₀ j with hge | hlt
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = j₀ + n := ⟨(j - j₀).toNat, by omega⟩
    have hf1 := jacobiTransferProd_mulVec (j := j₀) (n := n) (fun k _ ↦ ha _) (fun k _ ↦ hϕ _)
    have hf2 := jacobiTransferProd_mulVec (j := j₀) (n := n) (fun k _ ↦ ha _) (fun k _ ↦ hψ _)
    rw [h0, h1] at hf1; simpa using congrFun (hf1.symm.trans hf2) 0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = j₀ - n := ⟨(j₀ - j).toNat, by omega⟩
    have hb1 := jacobiTransferBackProd_mulVec (j := j₀) (n := n)
      (fun k _ ↦ ⟨ha _, ha _⟩) (fun k _ ↦ hϕ _)
    have hb2 := jacobiTransferBackProd_mulVec (j := j₀) (n := n)
      (fun k _ ↦ ⟨ha _, ha _⟩) (fun k _ ↦ hψ _)
    rw [h0, h1] at hb1; simpa using congrFun (hb1.symm.trans hb2) 0

/-- Existence and uniqueness for whole-line formal solutions: when $a_j \ne 0$ for all
$j \in \mathbb{Z}$, every initial pair $(v_0, v_1)$ at $(j_0, j_0 - 1)$ generates a unique global
formal solution $\psi$ of $\tau_{a,b} \psi = E \psi$. -/
theorem exists_formalDiff_eq_of_init {a : ℤ → ℂ} (b : ℤ → ℝ) (E : ℂ) (j₀ : ℤ)
    (ha : ∀ j : ℤ, a j ≠ 0) (v₀ v₁ : ℂ) :
    ∃! ψ : ℤ → ℂ, (∀ j : ℤ, complexFormalDiff a b ψ j = E * ψ j) ∧
      ψ j₀ = v₀ ∧ ψ (j₀ - 1) = v₁ := by
  let ψ : ℤ → ℂ := fun j ↦
    if j₀ ≤ j then (jacobiTransferProd a b E (j - j₀).toNat j₀ *ᵥ ![v₀, v₁]) 0
    else (jacobiTransferBackProd a b E (j₀ - j).toNat j₀ *ᵥ ![v₀, v₁]) 0
  have hψ_f : ∀ n : ℕ, ψ (j₀ + n) = (jacobiTransferProd a b E n j₀ *ᵥ ![v₀, v₁]) 0 := fun n ↦ by
    have hle : j₀ ≤ j₀ + (n : ℤ) := by omega
    have hto : (j₀ + (n : ℤ) - j₀).toNat = n := by omega
    simp only [ψ, hle, ↓reduceIte, hto]
  have hψ_b : ∀ n : ℕ, ψ (j₀ - n) = (jacobiTransferBackProd a b E n j₀ *ᵥ ![v₀, v₁]) 0 := fun n ↦ by
    cases n with
    | zero => simp [ψ]
    | succ k =>
      have hlt : ¬ j₀ ≤ j₀ - ((k + 1 : ℕ) : ℤ) := by omega
      have hto : (j₀ - (j₀ - ((k + 1 : ℕ) : ℤ))).toNat = k + 1 := by omega
      simp only [ψ, hlt, ↓reduceIte, hto]
  obtain ⟨_, hright⟩ := formalDiff_fwdOrbit b E (fun j _ ↦ ha j) v₀ v₁ hψ_f
  obtain ⟨h0, h1, hleft⟩ := formalDiff_backOrbit b E (fun j _ ↦ ha j) v₀ v₁ hψ_b
  have hsol : ∀ j : ℤ, complexFormalDiff a b ψ j = E * ψ j := fun j ↦ by
    rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · exact hleft j hlt
    · rw [complexFormalDiff_eq_iff_jacobiTransfer b E ψ (ha j), h0, h1]
      have hnext := hψ_f 1
      rw [show j + ((1 : ℕ) : ℤ) = j + 1 by ring, jacobiTransferProd_one] at hnext
      rw [funext_iff, Fin.forall_fin_two]
      exact ⟨hnext.symm, by simpa using jacobiTransfer_mulVec_one b E (ha j) ![v₀, v₁]⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = j₀ + (n + 1 : ℕ) := ⟨(j - (j₀ + 1)).toNat, by omega⟩
      exact hright n
  exact ⟨ψ, ⟨hsol, h0, h1⟩, fun φ ⟨hφ, hφ0, hφ1⟩ ↦
    eq_of_formalDiff_eq_of_eq_pair ha hφ hsol (hφ0.trans h0.symm) (hφ1.trans h1.symm)⟩

/-- Equivalence between `IsFiniteIntervalSol a b E j₁ j₂ ϕ` (for $j_1 < j_2$,
$N = (j_2 - j_1).\mathrm{toNat}$) and $(J_{[j_1+1, j_2]} - E I_N) u = 0$ for
$u_k = \phi(j_1 + 1 + k)$. -/
theorem isFiniteIntervalSol_iff_dirichletMatrix_mulVec (a : ℤ → ℂ) (b : ℤ → ℝ) (E : ℂ)
    {j₁ j₂ : ℤ} (hj : j₁ < j₂) (ϕ : ℤ → ℂ) :
    IsFiniteIntervalSol a b E j₁ j₂ ϕ ↔
      (complexDirichletMatrix a b (j₁ + 1) (j₂ - j₁).toNat - E • 1) *ᵥ
        (fun k : Fin (j₂ - j₁).toNat ↦ ϕ (j₁ + 1 + (k : ℕ))) = 0 := by
  let N : ℕ := (j₂ - j₁).toNat
  have hN : (N : ℤ) = j₂ - j₁ := Int.toNat_of_nonneg (by omega)
  let u : Fin N → ℂ := fun k ↦ ϕ (j₁ + 1 + (k : ℕ))
  rw [isFiniteIntervalSol_iff, funext_iff]
  have hcoord : ∀ k : Fin N,
      ((complexDirichletMatrix a b (j₁ + 1) N - E • 1) *ᵥ u) k = 0 ↔
        (if j₁ + 1 + (k : ℕ) = j₁ + 1 then 0
          else star (a (j₁ + 1 + (k : ℕ) - 1)) * ϕ (j₁ + 1 + (k : ℕ) - 1)) +
        (if j₁ + 1 + (k : ℕ) = j₂ then 0
          else a (j₁ + 1 + (k : ℕ)) * ϕ (j₁ + 1 + (k : ℕ) + 1)) +
        (b (j₁ + 1 + (k : ℕ)) : ℂ) * ϕ (j₁ + 1 + (k : ℕ)) = E * ϕ (j₁ + 1 + (k : ℕ)) := by
    intro k
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sub_eq_zero, complexDirichletMatrix_mulVec]
    have hL : (if 0 < (k : ℕ) then
          star (a (j₁ + 1 + (k : ℕ) - 1)) * u ⟨(k : ℕ) - 1, by omega⟩ else 0) =
        if j₁ + 1 + (k : ℕ) = j₁ + 1 then 0
          else star (a (j₁ + 1 + (k : ℕ) - 1)) * ϕ (j₁ + 1 + (k : ℕ) - 1) := by
      by_cases hk : 0 < (k : ℕ)
      · have hne : j₁ + 1 + (k : ℕ) ≠ j₁ + 1 := by omega
        have hidx : j₁ + 1 + (((k : ℕ) - 1 : ℕ) : ℤ) = j₁ + 1 + (k : ℕ) - 1 := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one]; ring
        simp only [hk, hne, ↓reduceIte, u]; rw [hidx]
      · simp [hk, show j₁ + 1 + (k : ℕ) = j₁ + 1 by omega]
    have hR : (if hk : (k : ℕ) + 1 < N then
          a (j₁ + 1 + (k : ℕ)) * u ⟨(k : ℕ) + 1, hk⟩ else 0) =
        if j₁ + 1 + (k : ℕ) = j₂ then 0
          else a (j₁ + 1 + (k : ℕ)) * ϕ (j₁ + 1 + (k : ℕ) + 1) := by
      by_cases hk : (k : ℕ) + 1 < N
      · have hne : j₁ + 1 + (k : ℕ) ≠ j₂ := by omega
        have hidx : j₁ + 1 + (((k : ℕ) + 1 : ℕ) : ℤ) = j₁ + 1 + (k : ℕ) + 1 := by push_cast; ring
        simp only [hk, hne, ↓reduceIte, ↓reduceDIte, u]; rw [hidx]
      · simp [hk, show j₁ + 1 + (k : ℕ) = j₂ by omega]
    rw [hL, hR]; dsimp only [u]
    constructor <;> intro h <;> linear_combination h
  refine ⟨fun hϕ k ↦ (hcoord k).mpr (hϕ (j₁ + 1 + (k : ℕ)) (by omega) (by omega)),
    fun hmul j hj1 hj2 ↦ ?_⟩
  let k : Fin N := ⟨(j - (j₁ + 1)).toNat, by omega⟩
  rw [show j = j₁ + 1 + (k : ℕ) by dsimp [k]; omega]
  exact (hcoord k).mp (hmul k)

/-- If $j_1 < j_2$ and a solution $\phi$ of `IsFiniteIntervalSol a b E j₁ j₂` is nonzero on
$(j_1, j_2]$, then $p_{(j_2 - j_1).\mathrm{toNat}}(j_1 + 1, E) = 0$. -/
theorem complexDirichletPoly_eq_zero_of_isFiniteIntervalSol {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ}
    {j₁ j₂ : ℤ} (hj : j₁ < j₂) {ϕ : ℤ → ℂ} (hϕ : IsFiniteIntervalSol a b E j₁ j₂ ϕ)
    (hne : ∃ j, j₁ < j ∧ j ≤ j₂ ∧ ϕ j ≠ 0) :
    complexDirichletPoly a b (j₁ + 1) (j₂ - j₁).toNat E = 0 := by
  let N : ℕ := (j₂ - j₁).toNat
  have hN : (N : ℤ) = j₂ - j₁ := Int.toNat_of_nonneg (by omega)
  let M : Matrix (Fin N) (Fin N) ℂ := E • 1 - complexDirichletMatrix a b (j₁ + 1) N
  let u : Fin N → ℂ := fun k ↦ ϕ (j₁ + 1 + (k : ℕ))
  have hmul : M *ᵥ u = 0 := by
    have h0 := (isFiniteIntervalSol_iff_dirichletMatrix_mulVec a b E hj ϕ).mp hϕ
    rw [show M = -(complexDirichletMatrix a b (j₁ + 1) N - E • 1) by dsimp [M]; abel,
      Matrix.neg_mulVec, h0, neg_zero]
  obtain ⟨j, hj1, hj2, hϕj⟩ := hne
  let k₀ : Fin N := ⟨(j - (j₁ + 1)).toNat, by omega⟩
  have hu_ne : u k₀ ≠ 0 := by
    simpa [u, show j₁ + 1 + (k₀ : ℕ) = j by dsimp [k₀]; omega] using hϕj
  rw [complexDirichletPoly_def]; change M.det = 0
  by_contra hdet
  have hu0 : u = 0 := by
    calc u = (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (M⁻¹ * M) *ᵥ u := by rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)]
      _ = M⁻¹ *ᵥ (M *ᵥ u) := (Matrix.mulVec_mulVec u M⁻¹ M).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hu_ne (congrFun hu0 k₀)

/-! ### Non-Vacuity and Sharpness Witnesses -/

private lemma imaginaryHopping_parity_formalDiff (c₀ c₁ : ℂ) (j : ℤ) :
    complexFormalDiff imaginaryHopping 0 (fun k ↦ if Even k then c₀ else c₁) j =
      0 * (if Even j then c₀ else c₁) := by
  have heven : Even (j - 1) ↔ Even (j + 1) :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩⟩
  simp only [complexFormalDiff_apply, imaginaryHopping_apply, Pi.zero_apply, Complex.ofReal_zero,
    zero_mul, add_zero, heven]
  split_ifs <;> simp

/-- Active non-real hopping cocycle witness: for `imaginaryHopping` ($a_n = i$), $b = 0$, $E = 0$,
`jacobiCocycle` has determinant $1$, is a unit (as is `jacobiTransfer`), satisfies
$\|B^0(j)\| \le 2$, and obeys $B^0_2(j) = -I_2$ matching $p_2(j, 0) = -1$. -/
theorem jacobiCocycle_imaginary_witness (j : ℤ) :
    (jacobiCocycle imaginaryHopping 0 0 j).det = 1 ∧
      IsUnit (jacobiTransfer imaginaryHopping 0 0 j) ∧
      ‖jacobiCocycle imaginaryHopping 0 0 j‖ ≤ 2 ∧
      jacobiCocycleProd imaginaryHopping 0 0 2 j = -1 ∧
      complexDirichletPoly imaginaryHopping 0 j 2 0 = -1 := by
  have ha : ∀ k : ℤ, imaginaryHopping k ≠ 0 := fun k ↦ by simp
  refine ⟨by simp, isUnit_jacobiTransfer 0 0 (ha (j - 1)) (ha j), ?_, ?_, ?_⟩
  · calc ‖jacobiCocycle imaginaryHopping 0 0 j‖
        ≤ ‖(0 : ℂ) - ((0 : ℤ → ℝ) j : ℂ)‖ + ‖imaginaryHopping (j - 1)‖ +
            ‖imaginaryHopping j‖ := norm_jacobiCocycle_le _ _ _ _
      _ = 2 := by simp; norm_num
  · rw [jacobiCocycleProd_eq_dirichlet_succ_succ]
    have hp2 : complexDirichletPoly imaginaryHopping 0 j 2 0 = -1 := by
      rw [complexDirichletPoly_succ_succ]; simp
    ext i k; fin_cases i <;> fin_cases k <;> simp [hp2]
  · rw [complexDirichletPoly_succ_succ]; simp

/-- Sharpness witness for complex Wronskian modulus constancy: for `imaginaryHopping` ($a_n = i$),
$b = 0$, $E = 0$, the parity indicator solutions $u_j = \mathbf{1}_{2\mid j}$ and
$w_j = \mathbf{1}_{2\nmid j}$ satisfy $W_a(u, w)_1 = i \ne -i = W_a(u, w)_0$, while
$|W_a(u, w)_m| = 1$ for all $m \in \mathbb{Z}$. -/
theorem complexWronskian_imaginary_phase_flip :
    let u : ℤ → ℂ := fun j ↦ if Even j then 1 else 0
    let w : ℤ → ℂ := fun j ↦ if Even j then 0 else 1
    (∀ j : ℤ, complexFormalDiff imaginaryHopping 0 u j = 0 * u j) ∧
      (∀ j : ℤ, complexFormalDiff imaginaryHopping 0 w j = 0 * w j) ∧
      complexWronskian imaginaryHopping u w 0 = -Complex.I ∧
      complexWronskian imaginaryHopping u w 1 = Complex.I ∧
      complexWronskian imaginaryHopping u w 1 ≠ complexWronskian imaginaryHopping u w 0 ∧
      ∀ m : ℤ, ‖complexWronskian imaginaryHopping u w m‖ = 1 := by
  intro u w
  have hu := imaginaryHopping_parity_formalDiff 1 0
  have hw := imaginaryHopping_parity_formalDiff 0 1
  have hw0 : complexWronskian imaginaryHopping u w 0 = -Complex.I := by
    simp [complexWronskian_apply, u, w]
  have hw1 : complexWronskian imaginaryHopping u w 1 = Complex.I := by
    have h2 : Even (2 : ℤ) := ⟨1, rfl⟩
    have h1 : ¬ Even (1 : ℤ) := by rintro ⟨k, hk⟩; omega
    simp [complexWronskian_apply, u, w, h1, h2]
  have hne : complexWronskian imaginaryHopping u w 1 ≠ complexWronskian imaginaryHopping u w 0 := by
    rw [hw0, hw1]; intro h; have him := congrArg Complex.im h; norm_num at him
  refine ⟨hu, hw, hw0, hw1, hne, fun m ↦ ?_⟩
  rw [norm_complexWronskian_eq_of_formalDiff_eq hu hw 0 m, hw0]; simp

/-- Positive and negative witnesses for `IsRightHalfSol` on `imaginaryHopping`, $b = 0$, $E = 0$,
$j_0 = 0$. -/
theorem isRightHalfSol_imaginary_witness :
    (∃ ϕ : ℤ → ℂ, IsRightHalfSol imaginaryHopping 0 0 0 ϕ ∧ ϕ 1 = 1) ∧
      ∃ ψ : ℤ → ℂ, ¬ IsRightHalfSol imaginaryHopping 0 0 0 ψ := by
  have h1 : ¬ Even (1 : ℤ) := by rintro ⟨k, hk⟩; omega
  have h2 : Even (2 : ℤ) := ⟨1, rfl⟩
  refine ⟨⟨fun j ↦ if Even j then 0 else 1, ?_, by simp [h1]⟩,
    ⟨fun _ ↦ 1, fun h ↦ by rw [isRightHalfSol_iff] at h; simpa using h.2⟩⟩
  rw [isRightHalfSol_iff]
  exact ⟨fun j _ ↦ imaginaryHopping_parity_formalDiff 0 1 j, by simp [h2]⟩

/-- Positive and negative witnesses for `IsLeftHalfSol` on `imaginaryHopping`, $b = 0$, $E = 0$,
$j_0 = 0$. -/
theorem isLeftHalfSol_imaginary_witness :
    (∃ ϕ : ℤ → ℂ, IsLeftHalfSol imaginaryHopping 0 0 0 ϕ ∧ ϕ 0 = 1) ∧
      ∃ ψ : ℤ → ℂ, ¬ IsLeftHalfSol imaginaryHopping 0 0 0 ψ := by
  have hm1 : ¬ Even (-1 : ℤ) := by rintro ⟨k, hk⟩; omega
  refine ⟨⟨fun j ↦ if Even j then 1 else 0, ?_, by simp⟩,
    ⟨fun _ ↦ 1, fun h ↦ by rw [isLeftHalfSol_iff] at h; simpa using h.2⟩⟩
  rw [isLeftHalfSol_iff]
  exact ⟨fun j _ ↦ imaginaryHopping_parity_formalDiff 1 0 j, by simp [hm1]⟩

/-- Positive and negative witnesses for `IsFiniteIntervalSol` on `imaginaryHopping`, $b = 0$,
$E = 0$ over $(0, 3]$, together with $p_3(1, 0) = 0$. -/
theorem isFiniteIntervalSol_imaginary_witness :
    (∃ ϕ : ℤ → ℂ, IsFiniteIntervalSol imaginaryHopping 0 0 0 3 ϕ ∧ ϕ 1 = 1) ∧
      (∃ ψ : ℤ → ℂ, ¬ IsFiniteIntervalSol imaginaryHopping 0 0 0 3 ψ) ∧
      complexDirichletPoly imaginaryHopping 0 1 3 0 = 0 := by
  let ϕ : ℤ → ℂ := fun j ↦ if j = 1 ∨ j = 3 then 1 else 0
  have hϕ : IsFiniteIntervalSol imaginaryHopping 0 0 0 3 ϕ := by
    rw [isFiniteIntervalSol_iff]
    intro j hj1 hj2
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [ϕ]
  have hpoly : complexDirichletPoly imaginaryHopping 0 1 3 0 = 0 := by
    simpa using complexDirichletPoly_eq_zero_of_isFiniteIntervalSol (by norm_num : (0 : ℤ) < 3) hϕ
      ⟨1, by omega, by omega, by simp [ϕ]⟩
  refine ⟨⟨ϕ, hϕ, by simp [ϕ]⟩, ⟨fun _ ↦ 1, fun h ↦ ?_⟩, hpoly⟩
  rw [isFiniteIntervalSol_iff] at h
  have h1 := h 1 (by omega) (by omega); simp at h1

/-- Degeneracy and hypothesis-sharpness witness at $a = 0$, $b = 0$: the cocycle matrix is
singular, $B^0_{n+1}(j) = 0$, and right half-line uniqueness fails when $a_j = 0$ is permitted. -/
theorem jacobiCocycle_zero_degeneracy_witness (E : ℂ) (j : ℤ) (n : ℕ) :
    (jacobiCocycle 0 0 E j).det = 0 ∧
      ¬ IsUnit (jacobiCocycle 0 0 E j) ∧
      jacobiCocycleProd 0 0 0 (n + 1) j = 0 ∧
      ∃ ϕ ψ : ℤ → ℂ, IsRightHalfSol 0 0 0 0 ϕ ∧ IsRightHalfSol 0 0 0 0 ψ ∧
        ϕ 1 = ψ 1 ∧ ϕ 2 ≠ ψ 2 := by
  refine ⟨by simp, by rw [Matrix.isUnit_iff_isUnit_det]; simp, ?_,
    0, fun k ↦ if k = 2 then 1 else 0, by rw [isRightHalfSol_iff]; simp,
    by rw [isRightHalfSol_iff]; simp, by simp, by simp⟩
  refine jacobiCocycleProd_eq_zero_of_zero_hoppings_of_poly_zero (Nat.succ_pos n) rfl rfl ?_
  rw [complexDirichletPoly_zero_zero, zero_pow (Nat.succ_ne_zero n)]

end ComplexJacobi
