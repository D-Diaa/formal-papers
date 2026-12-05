module

public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Lorentz Jordan Algebra, Scaling Operators, Log-Barrier Duality, and Step-to-Boundary

This module develops the coordinate Euclidean Jordan algebra, arrow-head matrices, HKM and
Nesterov–Todd (NT) primal–dual scaling operators, logarithmic barrier duality, and exact quadratic
step-to-boundary characterization on `ProperCone.lorentzCone n ⊆ (Fin (n + 1) → ℝ)`:

1. **Lorentz signature & bilinear form**: `ProperCone.socTail`, `Matrix.lorentzSignature`,
   `ProperCone.lorentzBilinear`, `ProperCone.lorentzQuadForm`, `ProperCone.lorentzGamma`.
2. **Coordinate Lorentz cone & Hilbert bridge**: `ProperCone.socCoordEquiv`,
   `ProperCone.lorentzCone`, `ProperCone.lorentzConeInterior`, self-duality, reverse
   Cauchy–Schwarz, and strict positivity.
3. **Euclidean Jordan algebra & arrow matrix**: `ProperCone.socJordanMul`,
   `ProperCone.socJordanOne`, `ProperCone.socJordanInv`, `Matrix.socArrow`, `Matrix.socArrowInv`.
4. **HKM & Nesterov–Todd scaling operators**: `Matrix.socScaling`, `Matrix.socScalingInv`,
   `ProperCone.socNtOmega`, `ProperCone.socNtXi`, `ProperCone.socNtT`, scaling equations, and
   explicit HKM/NT Newton operators.
5. **SOCP logarithmic barrier & variational duality**: `ProperCone.socLogBarrier`,
   `ProperCone.socDualLogBarrier`, weak duality, exact attainment, and unboundedness.
6. **Quadratic step-to-boundary & concrete witnesses**: `ProperCone.socStepPoly`,
   `ProperCone.socStepRootQuad`, `ProperCone.socStepRootLin`, all four ray cases, and concrete
   `Fin 2`/`Fin 3` witnesses.

## Main declarations

- `ProperCone.socTail`, `Matrix.lorentzSignature`, `ProperCone.lorentzBilinear`,
  `ProperCone.lorentzQuadForm`, `ProperCone.lorentzGamma`.
- `ProperCone.socCoordEquiv`, `ProperCone.lorentzCone`, `ProperCone.lorentzConeInterior`,
  `ProperCone.interior_lorentzCone_eq`, `ProperCone.lorentzCone_dual_eq`,
  `ProperCone.lorentzGamma_mul_le_dotProduct`, `ProperCone.lorentzGamma_mul_le_lorentzBilinear`.
- `ProperCone.socJordanMul`, `ProperCone.socJordanOne`, `ProperCone.socJordanInv`,
  `Matrix.socArrow`, `Matrix.socArrowInv`, `Matrix.socArrow_mul_socArrowInv`,
  `Matrix.socArrowInv_mul_socArrow`.
- `Matrix.socScaling`, `Matrix.socScalingInv`, `Matrix.socScaling_mul_socScalingInv`,
  `Matrix.socScalingInv_mul_self`, `ProperCone.socNtOmega`, `ProperCone.socNtXi`,
  `ProperCone.socNtT`, `ProperCone.socScalingInv_socNt_mulVec`.
- `ProperCone.socLogBarrier`, `ProperCone.socDualLogBarrier`,
  `ProperCone.socDualLogBarrier_le_dotProduct_add_socLogBarrier`,
  `ProperCone.dotProduct_add_socLogBarrier_smul_socJordanInv`,
  `ProperCone.unbounded_dotProduct_sub_socLogBarrier`.
- `ProperCone.socStepPoly`, `ProperCone.socStepRootQuad`, `ProperCone.socStepRootLin`,
  `ProperCone.socStepRootQuad_of_neg`, `ProperCone.socStepRootLin_of_zero_neg`,
  `ProperCone.socStepRootQuad_of_pos_neg_nonneg`,
  `ProperCone.add_smul_mem_lorentzConeInterior_of_no_pos_root`.
-/

@[expose] public section

open Matrix

/-! ### 1. Lorentz signature, bilinear form, and quadratic form -/

namespace ProperCone

section Tail
variable {n : ℕ}

/-- Spatial tail `x̄ = (x₁, ..., xₙ)` of a coordinate vector `x : Fin (n + 1) → ℝ`. -/
def socTail (x : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i ↦ x i.succ

lemma socTail_def : (socTail (n := n)) = fun x i ↦ x i.succ := rfl

@[simp, grind =] lemma socTail_apply (x : Fin (n + 1) → ℝ) (i : Fin n) : socTail x i = x i.succ :=
  rfl

@[simp] lemma socTail_zero : socTail (0 : Fin (n + 1) → ℝ) = 0 := rfl

@[simp] lemma socTail_add (x y : Fin (n + 1) → ℝ) : socTail (x + y) = socTail x + socTail y := rfl

@[simp] lemma socTail_neg (x : Fin (n + 1) → ℝ) : socTail (-x) = -socTail x := rfl

@[simp] lemma socTail_smul (c : ℝ) (x : Fin (n + 1) → ℝ) : socTail (c • x) = c • socTail x := rfl

/-- Splitting the Euclidean dot product on `Fin (n + 1) → ℝ` into head and tail parts. -/
theorem dotProduct_eq_head_add_socTail (x y : Fin (n + 1) → ℝ) :
    x ⬝ᵥ y = x 0 * y 0 + socTail x ⬝ᵥ socTail y := by
  simp only [dotProduct, Fin.sum_univ_succ, socTail_apply]

/-- The squared Euclidean `L²` norm of `socTail x` equals `socTail x ⬝ᵥ socTail x`. -/
theorem norm_toLp_socTail_sq (x : Fin (n + 1) → ℝ) :
    ‖WithLp.toLp 2 (socTail x)‖ ^ 2 = socTail x ⬝ᵥ socTail x := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]

end Tail
end ProperCone

namespace Matrix

/-- The Lorentz signature matrix `J = diag(1, -1, ..., -1)` on `Fin (n + 1)`. -/
def lorentzSignature (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.cases 1 fun _ ↦ -1)

lemma lorentzSignature_def (n : ℕ) :
    lorentzSignature n = Matrix.diagonal (Fin.cases 1 fun _ ↦ -1) := rfl

@[simp] lemma lorentzSignature_apply_zero_zero (n : ℕ) : lorentzSignature n 0 0 = 1 := by
  simp [lorentzSignature_def]

@[simp] lemma lorentzSignature_apply_succ_succ (n : ℕ) (i : Fin n) :
    lorentzSignature n i.succ i.succ = -1 := by simp [lorentzSignature_def]

@[simp] lemma lorentzSignature_apply_zero_succ (n : ℕ) (j : Fin n) :
    lorentzSignature n 0 j.succ = 0 := Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm

@[simp] lemma lorentzSignature_apply_succ_zero (n : ℕ) (i : Fin n) :
    lorentzSignature n i.succ 0 = 0 := Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i)

@[simp] lemma lorentzSignature_mulVec_zero {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (lorentzSignature n *ᵥ x) 0 = x 0 := by simp [lorentzSignature_def, Matrix.mulVec_diagonal]

@[simp] lemma lorentzSignature_mulVec_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    (lorentzSignature n *ᵥ x) i.succ = -x i.succ := by
  simp [lorentzSignature_def, Matrix.mulVec_diagonal]

/-- `Matrix.lorentzSignature n` is symmetric. -/
@[simp] theorem lorentzSignature_transpose (n : ℕ) :
    (lorentzSignature n)ᵀ = lorentzSignature n := by simp [lorentzSignature_def]

/-- `Matrix.lorentzSignature n` is an involution: `J * J = 1`. -/
@[simp] theorem lorentzSignature_mul_self (n : ℕ) :
    lorentzSignature n * lorentzSignature n = 1 := by
  rw [lorentzSignature_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp

lemma lorentzSignature_mulVec_mulVec {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lorentzSignature n *ᵥ (lorentzSignature n *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, lorentzSignature_mul_self, Matrix.one_mulVec]

/-- `Matrix.lorentzSignature n` is a unit in `Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ`. -/
theorem isUnit_lorentzSignature (n : ℕ) : IsUnit (lorentzSignature n) :=
  ⟨⟨lorentzSignature n, lorentzSignature n,
    lorentzSignature_mul_self n, lorentzSignature_mul_self n⟩, rfl⟩

/-- `Matrix.lorentzSignature n` is its own matrix inverse. -/
@[simp] theorem lorentzSignature_inv (n : ℕ) : (lorentzSignature n)⁻¹ = lorentzSignature n :=
  Matrix.inv_eq_right_inv (lorentzSignature_mul_self n)

/-- Rank-one identity `-J = I - 2 e₀ e₀ᵀ`. -/
theorem neg_lorentzSignature_eq (n : ℕ) :
    -lorentzSignature n = 1 - (2 : ℝ) • Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.vecMulVec_apply]; norm_num
  · simp [Matrix.vecMulVec_apply, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
  · simp [Matrix.vecMulVec_apply, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
  · by_cases hij : i' = j'
    · subst hij; simp [Matrix.vecMulVec_apply]
    · simp [lorentzSignature_def, Matrix.vecMulVec_apply, hij,
        Matrix.one_apply_ne (Fin.succ_injective _ |>.ne hij)]

end Matrix

namespace ProperCone

section Forms
variable {n : ℕ}

@[simp] lemma socTail_lorentzSignature_mulVec (x : Fin (n + 1) → ℝ) :
    socTail (Matrix.lorentzSignature n *ᵥ x) = -socTail x := by ext i; simp

/-- The Lorentz symmetric bilinear form `xᵀ J y = x₀ y₀ - x̄ · ȳ`. -/
def lorentzBilinear (x y : Fin (n + 1) → ℝ) : ℝ := x ⬝ᵥ (Matrix.lorentzSignature n *ᵥ y)

lemma lorentzBilinear_def (x y : Fin (n + 1) → ℝ) :
    lorentzBilinear x y = x ⬝ᵥ (Matrix.lorentzSignature n *ᵥ y) := rfl

/-- The Lorentz quadratic form `xᵀ J x = x₀² - ‖x̄‖²`. -/
def lorentzQuadForm (x : Fin (n + 1) → ℝ) : ℝ := lorentzBilinear x x

lemma lorentzQuadForm_def (x : Fin (n + 1) → ℝ) : lorentzQuadForm x = lorentzBilinear x x := rfl

/-- The Lorentz determinant root `γ(x) = √(xᵀ J x)`. -/
noncomputable def lorentzGamma (x : Fin (n + 1) → ℝ) : ℝ := Real.sqrt (lorentzQuadForm x)

lemma lorentzGamma_def (x : Fin (n + 1) → ℝ) : lorentzGamma x = Real.sqrt (lorentzQuadForm x) := rfl

/-- Coordinate expansion `lorentzBilinear x y = x 0 * y 0 - socTail x ⬝ᵥ socTail y`. -/
theorem lorentzBilinear_eq (x y : Fin (n + 1) → ℝ) :
    lorentzBilinear x y = x 0 * y 0 - socTail x ⬝ᵥ socTail y := by
  rw [lorentzBilinear_def, dotProduct_eq_head_add_socTail, Matrix.lorentzSignature_mulVec_zero,
    socTail_lorentzSignature_mulVec, dotProduct_neg, sub_eq_add_neg]

/-- Coordinate expansion `lorentzQuadForm x = x 0 ^ 2 - socTail x ⬝ᵥ socTail x`. -/
theorem lorentzQuadForm_eq (x : Fin (n + 1) → ℝ) :
    lorentzQuadForm x = x 0 ^ 2 - socTail x ⬝ᵥ socTail x := by
  rw [lorentzQuadForm_def, lorentzBilinear_eq, sq]

/-- Euclidean norm expansion `lorentzQuadForm x = x 0 ^ 2 - ‖WithLp.toLp 2 (socTail x)‖ ^ 2`. -/
theorem lorentzQuadForm_eq_head_sq_sub_norm_sq (x : Fin (n + 1) → ℝ) :
    lorentzQuadForm x = x 0 ^ 2 - ‖WithLp.toLp 2 (socTail x)‖ ^ 2 := by
  rw [lorentzQuadForm_eq, norm_toLp_socTail_sq]

/-- Symmetry of `ProperCone.lorentzBilinear`. -/
theorem lorentzBilinear_comm (x y : Fin (n + 1) → ℝ) :
    lorentzBilinear x y = lorentzBilinear y x := by
  rw [lorentzBilinear_eq, lorentzBilinear_eq, mul_comm, dotProduct_comm]

@[simp] lemma lorentzBilinear_add_left (x y z : Fin (n + 1) → ℝ) :
    lorentzBilinear (x + y) z = lorentzBilinear x z + lorentzBilinear y z := by
  simp only [lorentzBilinear_def, add_dotProduct]

@[simp] lemma lorentzBilinear_add_right (x y z : Fin (n + 1) → ℝ) :
    lorentzBilinear x (y + z) = lorentzBilinear x y + lorentzBilinear x z := by
  simp only [lorentzBilinear_def, Matrix.mulVec_add, dotProduct_add]

@[simp] lemma lorentzBilinear_smul_left (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    lorentzBilinear (c • x) y = c * lorentzBilinear x y := by
  simp only [lorentzBilinear_def, smul_dotProduct, smul_eq_mul]

@[simp] lemma lorentzBilinear_smul_right (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    lorentzBilinear x (c • y) = c * lorentzBilinear x y := by
  simp only [lorentzBilinear_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

@[simp] lemma lorentzQuadForm_smul (c : ℝ) (x : Fin (n + 1) → ℝ) :
    lorentzQuadForm (c • x) = c ^ 2 * lorentzQuadForm x := by
  rw [lorentzQuadForm_def, lorentzBilinear_smul_left, lorentzBilinear_smul_right,
    ← lorentzQuadForm_def]; ring

@[simp] lemma lorentzGamma_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : Fin (n + 1) → ℝ) :
    lorentzGamma (c • x) = c * lorentzGamma x := by
  rw [lorentzGamma_def, lorentzQuadForm_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc, ← lorentzGamma_def]

@[simp] lemma lorentzBilinear_mulVec_lorentzSignature_right (x y : Fin (n + 1) → ℝ) :
    lorentzBilinear x (Matrix.lorentzSignature n *ᵥ y) = x ⬝ᵥ y := by
  rw [lorentzBilinear_def, Matrix.lorentzSignature_mulVec_mulVec]

@[simp] lemma lorentzBilinear_mulVec_lorentzSignature_left (x y : Fin (n + 1) → ℝ) :
    lorentzBilinear (Matrix.lorentzSignature n *ᵥ x) y = x ⬝ᵥ y := by
  rw [lorentzBilinear_comm, lorentzBilinear_mulVec_lorentzSignature_right, dotProduct_comm]

/-- `Matrix.lorentzSignature n` preserves `ProperCone.lorentzBilinear`. -/
theorem lorentzBilinear_mulVec_lorentzSignature (x y : Fin (n + 1) → ℝ) :
    lorentzBilinear (Matrix.lorentzSignature n *ᵥ x) (Matrix.lorentzSignature n *ᵥ y) =
      lorentzBilinear x y := by
  rw [lorentzBilinear_mulVec_lorentzSignature_right, dotProduct_comm,
    ← lorentzBilinear_def, lorentzBilinear_comm]

/-- `Matrix.lorentzSignature n` preserves `ProperCone.lorentzQuadForm`. -/
@[simp] theorem lorentzQuadForm_mulVec_lorentzSignature (x : Fin (n + 1) → ℝ) :
    lorentzQuadForm (Matrix.lorentzSignature n *ᵥ x) = lorentzQuadForm x :=
  lorentzBilinear_mulVec_lorentzSignature x x

/-- `Matrix.lorentzSignature n` preserves `ProperCone.lorentzGamma`. -/
@[simp] theorem lorentzGamma_mulVec_lorentzSignature (x : Fin (n + 1) → ℝ) :
    lorentzGamma (Matrix.lorentzSignature n *ᵥ x) = lorentzGamma x := by
  rw [lorentzGamma_def, lorentzQuadForm_mulVec_lorentzSignature, ← lorentzGamma_def]

end Forms

/-! ### 2. Coordinate Lorentz cone and bridge to `ProperCone.secondOrderCone` -/

/-- Explicit linear isometric equivalence sending `(x₀, x̄)` in
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))` to `Fin.cons x₀ x̄ ∈ EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def socCoordEquiv (n : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun z := WithLp.toLp 2 (Fin.cons z.fst (WithLp.ofLp z.snd))
  invFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (socTail (WithLp.ofLp x)))
  left_inv z := (WithLp.equiv 2 _).injective <|
    Prod.ext rfl ((WithLp.equiv 2 (Fin n → ℝ)).injective (by ext i; simp))
  right_inv x := (WithLp.equiv 2 _).injective (by ext i; refine Fin.cases ?_ ?_ i <;> simp)
  map_add' z₁ z₂ := (WithLp.equiv 2 _).injective (by ext i; refine Fin.cases ?_ ?_ i <;> simp)
  map_smul' c z := (WithLp.equiv 2 _).injective (by ext i; refine Fin.cases ?_ ?_ i <;> simp)
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]; simp

lemma socCoordEquiv_def (n : ℕ) (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    socCoordEquiv n z = WithLp.toLp 2 (Fin.cons z.fst (WithLp.ofLp z.snd)) := rfl

lemma socCoordEquiv_symm_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (socCoordEquiv n).symm x = WithLp.toLp 2 (x 0, WithLp.toLp 2 (socTail (WithLp.ofLp x))) := rfl

@[simp, grind =] lemma socCoordEquiv_apply_zero (n : ℕ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : socCoordEquiv n z 0 = z.fst := rfl

@[simp, grind =] lemma socCoordEquiv_apply_succ (n : ℕ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    socCoordEquiv n z i.succ = z.snd i := rfl

@[simp, grind =] lemma socCoordEquiv_symm_fst (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ((socCoordEquiv n).symm x).fst = x 0 := rfl

@[simp, grind =] lemma socCoordEquiv_symm_snd (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ((socCoordEquiv n).symm x).snd = WithLp.toLp 2 (socTail (WithLp.ofLp x)) := rfl

/-- The coordinate Lorentz second-order cone `{x : Fin (n + 1) → ℝ | ‖x̄‖₂ ≤ x₀}`. -/
def lorentzCone (n : ℕ) : Set (Fin (n + 1) → ℝ) := {x | ‖WithLp.toLp 2 (socTail x)‖ ≤ x 0}

lemma lorentzCone_def (n : ℕ) : lorentzCone n = {x | ‖WithLp.toLp 2 (socTail x)‖ ≤ x 0} := rfl

/-- The open coordinate Lorentz cone `{x : Fin (n + 1) → ℝ | ‖x̄‖₂ < x₀}`. -/
def lorentzConeInterior (n : ℕ) : Set (Fin (n + 1) → ℝ) := {x | ‖WithLp.toLp 2 (socTail x)‖ < x 0}

lemma lorentzConeInterior_def (n : ℕ) :
    lorentzConeInterior n = {x | ‖WithLp.toLp 2 (socTail x)‖ < x 0} := rfl

section ConeGeometry
variable {n : ℕ}

@[simp, grind =] lemma mem_lorentzCone_iff {x : Fin (n + 1) → ℝ} :
    x ∈ lorentzCone n ↔ ‖WithLp.toLp 2 (socTail x)‖ ≤ x 0 := .rfl

@[simp, grind =] lemma mem_lorentzConeInterior_iff {x : Fin (n + 1) → ℝ} :
    x ∈ lorentzConeInterior n ↔ ‖WithLp.toLp 2 (socTail x)‖ < x 0 := .rfl

/-- Every vector in `ProperCone.lorentzConeInterior n` belongs to `ProperCone.lorentzCone n`. -/
theorem lorentzConeInterior_subset_lorentzCone : lorentzConeInterior n ⊆ lorentzCone n :=
  fun _ hx ↦ mem_lorentzCone_iff.mpr (le_of_lt (mem_lorentzConeInterior_iff.mp hx))

/-- Quadratic-form characterization of membership in `ProperCone.lorentzCone n`. -/
theorem mem_lorentzCone_iff_lorentzQuadForm {x : Fin (n + 1) → ℝ} :
    x ∈ lorentzCone n ↔ 0 ≤ x 0 ∧ 0 ≤ lorentzQuadForm x := by
  rw [mem_lorentzCone_iff, lorentzQuadForm_eq_head_sq_sub_norm_sq, sub_nonneg]
  exact ⟨fun h ↦ ⟨(norm_nonneg _).trans h, pow_le_pow_left₀ (norm_nonneg _) h 2⟩,
    fun ⟨hx0, hsq⟩ ↦ (sq_le_sq₀ (norm_nonneg _) hx0).mp hsq⟩

/-- Quadratic-form characterization of membership in `ProperCone.lorentzConeInterior n`. -/
theorem mem_lorentzConeInterior_iff_lorentzQuadForm {x : Fin (n + 1) → ℝ} :
    x ∈ lorentzConeInterior n ↔ 0 < x 0 ∧ 0 < lorentzQuadForm x := by
  rw [mem_lorentzConeInterior_iff, lorentzQuadForm_eq_head_sq_sub_norm_sq, sub_pos]
  exact ⟨fun h ↦ ⟨(norm_nonneg _).trans_lt h, pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero⟩,
    fun ⟨hx0, hsq⟩ ↦ (sq_lt_sq₀ (norm_nonneg _) hx0.le).mp hsq⟩

/-- Bridge between `ProperCone.lorentzCone n` and `ProperCone.secondOrderCone`. -/
theorem mem_lorentzCone_iff_mem_secondOrderCone {x : Fin (n + 1) → ℝ} :
    x ∈ lorentzCone n ↔
      (socCoordEquiv n).symm (WithLp.toLp 2 x) ∈ secondOrderCone (EuclideanSpace ℝ (Fin n)) := by
  rw [mem_lorentzCone_iff, mem_secondOrderCone_iff, socCoordEquiv_symm_fst, socCoordEquiv_symm_snd]

/-- The topological interior of `ProperCone.lorentzCone n` equals
`ProperCone.lorentzConeInterior n`. -/
theorem interior_lorentzCone_eq (n : ℕ) : interior (lorentzCone n) = lorentzConeInterior n := by
  let eToLp : (Fin (n + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toEquiv := (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
      continuous_toFun := PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)
      continuous_invFun := PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) ↦ ℝ) }
  let e := eToLp.trans (socCoordEquiv n).symm.toHomeomorph
  have hpre : lorentzCone n = e ⁻¹' (secondOrderCone (EuclideanSpace ℝ (Fin n)) : Set _) := by
    ext x; exact mem_lorentzCone_iff_mem_secondOrderCone
  rw [hpre, ← e.preimage_interior]; ext x
  simp only [Set.mem_preimage, mem_interior_secondOrderCone_iff, mem_lorentzConeInterior_iff]; rfl

private lemma inner_toLp_eq_dotProduct (x y : Fin (n + 1) → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = x ⬝ᵥ y := by
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]

/-- Self-duality of `ProperCone.lorentzCone n` under the Euclidean dot product. -/
theorem lorentzCone_dual_eq (n : ℕ) :
    {z : Fin (n + 1) → ℝ | ∀ x ∈ lorentzCone n, 0 ≤ x ⬝ᵥ z} = lorentzCone n := by
  ext z
  rw [Set.mem_ofPred_eq, mem_lorentzCone_iff_mem_secondOrderCone, ← innerDual_secondOrderCone,
    mem_innerDual]
  refine ⟨fun h u hu ↦ ?_, fun h x hx ↦ ?_⟩
  · have hi := h (WithLp.ofLp (socCoordEquiv n u))
      (mem_lorentzCone_iff_mem_secondOrderCone.mpr (by simpa using hu))
    rw [← inner_toLp_eq_dotProduct, ← (socCoordEquiv n).symm.inner_map_map] at hi; simpa using hi
  · have hi := h (mem_lorentzCone_iff_mem_secondOrderCone.mp hx)
    rwa [(socCoordEquiv n).symm.inner_map_map, inner_toLp_eq_dotProduct] at hi

/-- `lorentzGamma x ^ 2 = lorentzQuadForm x` whenever `0 ≤ lorentzQuadForm x`. -/
theorem lorentzGamma_sq {x : Fin (n + 1) → ℝ} (hx : 0 ≤ lorentzQuadForm x) :
    lorentzGamma x ^ 2 = lorentzQuadForm x := Real.sq_sqrt hx

/-- `ProperCone.lorentzGamma` is always nonnegative. -/
theorem lorentzGamma_nonneg (x : Fin (n + 1) → ℝ) : 0 ≤ lorentzGamma x := Real.sqrt_nonneg _

/-- `ProperCone.lorentzGamma` is strictly positive on `ProperCone.lorentzConeInterior n`. -/
theorem lorentzGamma_pos_of_mem_lorentzConeInterior {x : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) : 0 < lorentzGamma x :=
  Real.sqrt_pos.mpr (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).2

/-- `Matrix.lorentzSignature n` preserves membership in `ProperCone.lorentzCone n`. -/
theorem lorentzSignature_mulVec_mem_lorentzCone_iff {x : Fin (n + 1) → ℝ} :
    Matrix.lorentzSignature n *ᵥ x ∈ lorentzCone n ↔ x ∈ lorentzCone n := by
  simp [mem_lorentzCone_iff]

/-- `Matrix.lorentzSignature n` preserves membership in `ProperCone.lorentzConeInterior n`. -/
theorem lorentzSignature_mulVec_mem_lorentzConeInterior_iff {x : Fin (n + 1) → ℝ} :
    Matrix.lorentzSignature n *ᵥ x ∈ lorentzConeInterior n ↔ x ∈ lorentzConeInterior n := by
  simp [mem_lorentzConeInterior_iff]

/-- Reverse Cauchy–Schwarz inequality on `ProperCone.lorentzCone n`: `γ(x) γ(y) ≤ x · y`. -/
theorem lorentzGamma_mul_le_dotProduct {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzCone n) (hy : y ∈ lorentzCone n) :
    lorentzGamma x * lorentzGamma y ≤ x ⬝ᵥ y := by
  have hx' := mem_lorentzCone_iff.mp hx; have hy' := mem_lorentzCone_iff.mp hy
  have hqx : 0 ≤ lorentzQuadForm x := (mem_lorentzCone_iff_lorentzQuadForm.mp hx).2
  have hcs : -(‖WithLp.toLp 2 (socTail x)‖ * ‖WithLp.toLp 2 (socTail y)‖) ≤
      socTail x ⬝ᵥ socTail y := by
    have h1 := (abs_le.mp (abs_real_inner_le_norm (WithLp.toLp 2 (socTail x))
      (WithLp.toLp 2 (socTail y)))).1
    rw [PiLp.inner_apply] at h1; simpa [dotProduct, mul_comm] using h1
  have hdiff : 0 ≤ x 0 * y 0 - ‖WithLp.toLp 2 (socTail x)‖ * ‖WithLp.toLp 2 (socTail y)‖ :=
    sub_nonneg.mpr (mul_le_mul hx' hy' (norm_nonneg _) ((norm_nonneg _).trans hx'))
  have hsq : lorentzQuadForm x * lorentzQuadForm y ≤
      (x 0 * y 0 - ‖WithLp.toLp 2 (socTail x)‖ * ‖WithLp.toLp 2 (socTail y)‖) ^ 2 := by
    rw [lorentzQuadForm_eq_head_sq_sub_norm_sq, lorentzQuadForm_eq_head_sq_sub_norm_sq]
    nlinarith [sq_nonneg (x 0 * ‖WithLp.toLp 2 (socTail y)‖ - ‖WithLp.toLp 2 (socTail x)‖ * y 0)]
  have hsqrt : lorentzGamma x * lorentzGamma y ≤
      x 0 * y 0 - ‖WithLp.toLp 2 (socTail x)‖ * ‖WithLp.toLp 2 (socTail y)‖ := by
    rw [lorentzGamma_def, lorentzGamma_def, ← Real.sqrt_mul hqx]
    exact Real.sqrt_le_iff.mpr ⟨hdiff, hsq⟩
  rw [dotProduct_eq_head_add_socTail]; linarith

/-- Reverse Cauchy–Schwarz for `ProperCone.lorentzBilinear`: `γ(x) γ(y) ≤ xᵀ J y`. -/
theorem lorentzGamma_mul_le_lorentzBilinear {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzCone n) (hy : y ∈ lorentzCone n) :
    lorentzGamma x * lorentzGamma y ≤ lorentzBilinear x y := by
  have h := lorentzGamma_mul_le_dotProduct hx (lorentzSignature_mulVec_mem_lorentzCone_iff.mpr hy)
  rwa [lorentzGamma_mulVec_lorentzSignature] at h

/-- Nonnegativity of the dot product on `ProperCone.lorentzCone n`. -/
theorem dotProduct_nonneg_of_mem_lorentzCone {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzCone n) (hy : y ∈ lorentzCone n) : 0 ≤ x ⬝ᵥ y :=
  (mul_nonneg (lorentzGamma_nonneg x) (lorentzGamma_nonneg y)).trans
    (lorentzGamma_mul_le_dotProduct hx hy)

/-- Strict positivity of the dot product on `ProperCone.lorentzConeInterior n`. -/
theorem dotProduct_pos_of_mem_lorentzConeInterior {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hy : y ∈ lorentzConeInterior n) : 0 < x ⬝ᵥ y :=
  (mul_pos (lorentzGamma_pos_of_mem_lorentzConeInterior hx)
    (lorentzGamma_pos_of_mem_lorentzConeInterior hy)).trans_le
    (lorentzGamma_mul_le_dotProduct (lorentzConeInterior_subset_lorentzCone hx)
      (lorentzConeInterior_subset_lorentzCone hy))

/-- Nonnegativity of `ProperCone.lorentzBilinear` on `ProperCone.lorentzCone n`. -/
theorem lorentzBilinear_nonneg_of_mem_lorentzCone {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzCone n) (hy : y ∈ lorentzCone n) : 0 ≤ lorentzBilinear x y :=
  (mul_nonneg (lorentzGamma_nonneg x) (lorentzGamma_nonneg y)).trans
    (lorentzGamma_mul_le_lorentzBilinear hx hy)

/-- Strict positivity of `ProperCone.lorentzBilinear` on `ProperCone.lorentzConeInterior n`. -/
theorem lorentzBilinear_pos_of_mem_lorentzConeInterior {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hy : y ∈ lorentzConeInterior n) : 0 < lorentzBilinear x y :=
  (mul_pos (lorentzGamma_pos_of_mem_lorentzConeInterior hx)
    (lorentzGamma_pos_of_mem_lorentzConeInterior hy)).trans_le
    (lorentzGamma_mul_le_lorentzBilinear (lorentzConeInterior_subset_lorentzCone hx)
      (lorentzConeInterior_subset_lorentzCone hy))

end ConeGeometry

/-! ### 3. Euclidean Jordan algebra and arrow-head matrices -/

section JordanAlgebra
variable {n : ℕ}

/-- The Lorentz Euclidean Jordan product `(x ∘ z)₀ = x · z`, `(x ∘ z)ᵢ = x₀ zᵢ + z₀ xᵢ`. -/
def socJordanMul (x z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases (x ⬝ᵥ z) fun i ↦ x 0 * z i.succ + z 0 * x i.succ

lemma socJordanMul_def (x z : Fin (n + 1) → ℝ) :
    socJordanMul x z = Fin.cases (x ⬝ᵥ z) fun i ↦ x 0 * z i.succ + z 0 * x i.succ := rfl

@[simp, grind =] lemma socJordanMul_zero (x z : Fin (n + 1) → ℝ) : socJordanMul x z 0 = x ⬝ᵥ z :=
  rfl

@[simp, grind =] lemma socJordanMul_succ (x z : Fin (n + 1) → ℝ) (i : Fin n) :
    socJordanMul x z i.succ = x 0 * z i.succ + z 0 * x i.succ := rfl

/-- The identity element `e = (1, 0, ..., 0)` of the Lorentz Jordan algebra. -/
def socJordanOne (n : ℕ) : Fin (n + 1) → ℝ := Pi.single 0 1

lemma socJordanOne_def (n : ℕ) : socJordanOne n = Pi.single 0 1 := rfl

@[simp, grind =] lemma socJordanOne_zero (n : ℕ) : socJordanOne n 0 = 1 := by
  simp [socJordanOne_def]

@[simp, grind =] lemma socJordanOne_succ (n : ℕ) (i : Fin n) : socJordanOne n i.succ = 0 := by
  simp [socJordanOne_def, Fin.succ_ne_zero]

@[simp] lemma socTail_socJordanOne (n : ℕ) : socTail (socJordanOne n) = 0 := by ext i; simp

@[simp] lemma lorentzQuadForm_socJordanOne (n : ℕ) : lorentzQuadForm (socJordanOne n) = 1 := by
  simp [lorentzQuadForm_eq]

@[simp] lemma lorentzGamma_socJordanOne (n : ℕ) : lorentzGamma (socJordanOne n) = 1 := by
  simp [lorentzGamma_def]

@[simp] lemma dotProduct_socJordanOne (x : Fin (n + 1) → ℝ) : x ⬝ᵥ socJordanOne n = x 0 := by
  simp [dotProduct_eq_head_add_socTail]

@[simp] lemma socJordanOne_dotProduct (x : Fin (n + 1) → ℝ) : socJordanOne n ⬝ᵥ x = x 0 := by
  rw [dotProduct_comm, dotProduct_socJordanOne]

/-- `ProperCone.socJordanOne n` lies in `ProperCone.lorentzConeInterior n`. -/
theorem socJordanOne_mem_lorentzConeInterior (n : ℕ) : socJordanOne n ∈ lorentzConeInterior n := by
  rw [mem_lorentzConeInterior_iff_lorentzQuadForm]; simp

/-- The Jordan inverse `z⁻ʲ = (zᵀ J z)⁻¹ (J z)` in the Lorentz Jordan algebra. -/
noncomputable def socJordanInv (z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (lorentzQuadForm z)⁻¹ • (Matrix.lorentzSignature n *ᵥ z)

lemma socJordanInv_def (z : Fin (n + 1) → ℝ) :
    socJordanInv z = (lorentzQuadForm z)⁻¹ • (Matrix.lorentzSignature n *ᵥ z) := rfl

/-- Commutativity of `ProperCone.socJordanMul`. -/
theorem socJordanMul_comm (x z : Fin (n + 1) → ℝ) : socJordanMul x z = socJordanMul z x := by
  ext i; refine Fin.cases (by simp [dotProduct_comm]) (fun _ ↦ by simp [add_comm]) i

/-- Right unit law for `ProperCone.socJordanMul`. -/
@[simp] theorem socJordanMul_one (x : Fin (n + 1) → ℝ) : socJordanMul x (socJordanOne n) = x := by
  ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp

/-- Left unit law for `ProperCone.socJordanMul`. -/
@[simp] theorem one_socJordanMul (x : Fin (n + 1) → ℝ) : socJordanMul (socJordanOne n) x = x := by
  rw [socJordanMul_comm, socJordanMul_one]

/-- Expression for `ProperCone.socJordanInv` in terms of `ProperCone.lorentzGamma`. -/
theorem socJordanInv_eq_inv_lorentzGamma_sq {z : Fin (n + 1) → ℝ} (hz : 0 ≤ lorentzQuadForm z) :
    socJordanInv z = (lorentzGamma z ^ 2)⁻¹ • (Matrix.lorentzSignature n *ᵥ z) := by
  rw [socJordanInv_def, lorentzGamma_sq hz]

/-- Jordan inversion identity `z ∘ z⁻ʲ = e` whenever `zᵀ J z ≠ 0`. -/
theorem socJordanMul_socJordanInv {z : Fin (n + 1) → ℝ} (hz : lorentzQuadForm z ≠ 0) :
    socJordanMul z (socJordanInv z) = socJordanOne n := by
  ext i; refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp only [socJordanMul_zero, socJordanInv_def, dotProduct_smul, smul_eq_mul,
      ← lorentzBilinear_def, ← lorentzQuadForm_def, socJordanOne_zero]
    exact inv_mul_cancel₀ hz
  · simp only [socJordanMul_succ, socJordanInv_def, Pi.smul_apply, smul_eq_mul,
      Matrix.lorentzSignature_mulVec_succ, Matrix.lorentzSignature_mulVec_zero, socJordanOne_succ]
    ring

/-- Bilinear pairing with the Jordan inverse: `xᵀ J z⁻ʲ = (zᵀ J z)⁻¹ (x · z)`. -/
theorem lorentzBilinear_socJordanInv (x z : Fin (n + 1) → ℝ) :
    lorentzBilinear x (socJordanInv z) = (lorentzQuadForm z)⁻¹ * (x ⬝ᵥ z) := by
  rw [socJordanInv_def, lorentzBilinear_smul_right, lorentzBilinear_mulVec_lorentzSignature_right]

/-- Quadratic form of the Jordan inverse equals `(lorentzQuadForm z)⁻¹`. -/
theorem lorentzQuadForm_socJordanInv (z : Fin (n + 1) → ℝ) :
    lorentzQuadForm (socJordanInv z) = (lorentzQuadForm z)⁻¹ := by
  rw [socJordanInv_def, lorentzQuadForm_smul, lorentzQuadForm_mulVec_lorentzSignature]
  by_cases h : lorentzQuadForm z = 0 <;> [simp [h]; field_simp [h]]

/-- `ProperCone.lorentzGamma` of the Jordan inverse equals `(lorentzGamma z)⁻¹`. -/
theorem lorentzGamma_socJordanInv (z : Fin (n + 1) → ℝ) :
    lorentzGamma (socJordanInv z) = (lorentzGamma z)⁻¹ := by
  rw [lorentzGamma_def, lorentzQuadForm_socJordanInv, Real.sqrt_inv, ← lorentzGamma_def]

/-- The Jordan inverse maps `ProperCone.lorentzConeInterior n` into itself. -/
theorem socJordanInv_mem_lorentzConeInterior {z : Fin (n + 1) → ℝ}
    (hz : z ∈ lorentzConeInterior n) : socJordanInv z ∈ lorentzConeInterior n := by
  obtain ⟨hz0, hqz⟩ := mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz
  rw [mem_lorentzConeInterior_iff_lorentzQuadForm, lorentzQuadForm_socJordanInv]
  refine ⟨?_, inv_pos.mpr hqz⟩
  simp only [socJordanInv_def, Pi.smul_apply, smul_eq_mul, Matrix.lorentzSignature_mulVec_zero]
  positivity

end JordanAlgebra
end ProperCone

namespace Matrix

section ArrowAndScaling
variable {n : ℕ}

private lemma vecMulVec_mulVec_real (u v x : Fin (n + 1) → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

/-- The arrow-head matrix `Arw(f) = -f₀ J + f eᵀ + e fᵀ` representing left Jordan
multiplication `z ↦ f ∘ z`. -/
def socArrow (f : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  -f 0 • lorentzSignature n + Matrix.vecMulVec f (ProperCone.socJordanOne n) +
    Matrix.vecMulVec (ProperCone.socJordanOne n) f

lemma socArrow_def (f : Fin (n + 1) → ℝ) :
    socArrow f = -f 0 • lorentzSignature n + Matrix.vecMulVec f (ProperCone.socJordanOne n) +
      Matrix.vecMulVec (ProperCone.socJordanOne n) f := rfl

/-- The explicit inverse arrow-head matrix
`Arw(f)⁻¹ = f₀⁻¹ (I - e eᵀ) + (fᵀ J f · f₀)⁻¹ (J f)(J f)ᵀ` for `f₀ ≠ 0` and `fᵀ J f ≠ 0`. -/
noncomputable def socArrowInv (f : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (f 0)⁻¹ • (1 - Matrix.vecMulVec (ProperCone.socJordanOne n) (ProperCone.socJordanOne n)) +
    (ProperCone.lorentzQuadForm f * f 0)⁻¹ •
      Matrix.vecMulVec (lorentzSignature n *ᵥ f) (lorentzSignature n *ᵥ f)

lemma socArrowInv_def (f : Fin (n + 1) → ℝ) :
    socArrowInv f =
      (f 0)⁻¹ • (1 - Matrix.vecMulVec (ProperCone.socJordanOne n) (ProperCone.socJordanOne n)) +
      (ProperCone.lorentzQuadForm f * f 0)⁻¹ •
        Matrix.vecMulVec (lorentzSignature n *ᵥ f) (lorentzSignature n *ᵥ f) := rfl

/-- `Matrix.socArrow f` implements the Lorentz Jordan product `ProperCone.socJordanMul f`. -/
theorem socArrow_mulVec (f z : Fin (n + 1) → ℝ) :
    socArrow f *ᵥ z = ProperCone.socJordanMul f z := by
  ext i
  simp only [socArrow_def, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real,
    ProperCone.socJordanOne_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Fin.cases (by simp; ring) (fun _ ↦ by simp) i

/-- `Matrix.socArrow f` is symmetric. -/
@[simp] theorem socArrow_transpose (f : Fin (n + 1) → ℝ) : (socArrow f)ᵀ = socArrow f := by
  simp only [socArrow_def, Matrix.transpose_add, Matrix.transpose_smul, lorentzSignature_transpose,
    Matrix.transpose_vecMulVec]; abel

/-- `Matrix.socArrowInv f` is symmetric. -/
@[simp] theorem socArrowInv_transpose (f : Fin (n + 1) → ℝ) : (socArrowInv f)ᵀ = socArrowInv f := by
  simp only [socArrowInv_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_vecMulVec]

/-- `Matrix.socArrow` at the Jordan unit `ProperCone.socJordanOne n` is the identity matrix. -/
@[simp] theorem socArrow_socJordanOne (n : ℕ) : socArrow (ProperCone.socJordanOne n) = 1 := by
  rw [socArrow_def, ProperCone.socJordanOne_zero, neg_one_smul, neg_lorentzSignature_eq,
    ← ProperCone.socJordanOne_def, two_smul]; abel

/-- Right inverse identity `Arw(f) * Arw(f)⁻¹ = 1` whenever `f₀ ≠ 0` and `fᵀ J f ≠ 0`. -/
theorem socArrow_mul_socArrowInv {f : Fin (n + 1) → ℝ}
    (hf0 : f 0 ≠ 0) (hq : ProperCone.lorentzQuadForm f ≠ 0) :
    socArrow f * socArrowInv f = 1 := by
  have hAe : socArrow f *ᵥ ProperCone.socJordanOne n = f := by
    rw [socArrow_mulVec, ProperCone.socJordanMul_one]
  have hAJf : socArrow f *ᵥ (lorentzSignature n *ᵥ f) =
      ProperCone.lorentzQuadForm f • ProperCone.socJordanOne n := by
    ext i; rw [socArrow_mulVec]
    refine Fin.cases (by simp [ProperCone.lorentzQuadForm_def, ProperCone.lorentzBilinear_def])
      (fun _ ↦ by simp) i
  have hsum : f + lorentzSignature n *ᵥ f = (2 * f 0) • ProperCone.socJordanOne n := by
    ext i; refine Fin.cases (by simp; ring) (fun _ ↦ by simp) i
  rw [socArrowInv_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hAe, hAJf, Matrix.smul_vecMulVec,
    smul_smul, show (ProperCone.lorentzQuadForm f * f 0)⁻¹ * ProperCone.lorentzQuadForm f =
      (f 0)⁻¹ by field_simp [hf0, hq],
    socArrow_def, add_sub_right_comm, add_sub_cancel_right, smul_add, smul_smul,
    show (f 0)⁻¹ * -f 0 = -1 by field_simp [hf0], neg_one_smul, add_assoc, ← smul_add,
    ← Matrix.vecMulVec_add, hsum, Matrix.vecMulVec_smul, smul_smul,
    show (f 0)⁻¹ * (2 * f 0) = 2 by field_simp [hf0],
    neg_lorentzSignature_eq, ProperCone.socJordanOne_def, sub_add_cancel]

/-- Left inverse identity `Arw(f)⁻¹ * Arw(f) = 1` whenever `f₀ ≠ 0` and `fᵀ J f ≠ 0`. -/
theorem socArrowInv_mul_socArrow {f : Fin (n + 1) → ℝ}
    (hf0 : f 0 ≠ 0) (hq : ProperCone.lorentzQuadForm f ≠ 0) :
    socArrowInv f * socArrow f = 1 := by
  have h := congrArg Matrix.transpose (socArrow_mul_socArrowInv hf0 hq)
  rwa [Matrix.transpose_mul, socArrow_transpose, socArrowInv_transpose, Matrix.transpose_one] at h

/-- `Arw(f)⁻¹ *ᵥ e = f⁻ʲ` whenever `f₀ ≠ 0`. -/
theorem socArrowInv_mulVec_socJordanOne {f : Fin (n + 1) → ℝ} (hf0 : f 0 ≠ 0) :
    socArrowInv f *ᵥ ProperCone.socJordanOne n = ProperCone.socJordanInv f := by
  rw [socArrowInv_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_real, ProperCone.socJordanOne_dotProduct,
    ProperCone.socJordanOne_zero, one_smul, sub_self, smul_zero, zero_add,
    vecMulVec_mulVec_real, ProperCone.dotProduct_socJordanOne, lorentzSignature_mulVec_zero,
    smul_smul, show (ProperCone.lorentzQuadForm f * f 0)⁻¹ * f 0 =
      (ProperCone.lorentzQuadForm f)⁻¹ by field_simp [hf0], ProperCone.socJordanInv_def]

/-! ### 4. Lorentz HKM and Nesterov–Todd scaling matrices and explicit `H` operators -/

/-- The Lorentz scaling matrix `G(ω, t) = ω (-J + (1 + t₀)⁻¹ (t + e)(t + e)ᵀ)`, whose block
entries equal `ω [t₀, t̄ᵀ; t̄, I + (1 + t₀)⁻¹ t̄ t̄ᵀ]` whenever `1 + t₀ ≠ 0`. -/
noncomputable def socScaling (ω : ℝ) (t : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  ω • (-lorentzSignature n + (1 + t 0)⁻¹ • Matrix.vecMulVec
    (t + ProperCone.socJordanOne n) (t + ProperCone.socJordanOne n))

lemma socScaling_def (ω : ℝ) (t : Fin (n + 1) → ℝ) :
    socScaling ω t = ω • (-lorentzSignature n + (1 + t 0)⁻¹ • Matrix.vecMulVec
      (t + ProperCone.socJordanOne n) (t + ProperCone.socJordanOne n)) := rfl

/-- The inverse Lorentz scaling matrix `G(ω, t)⁻¹ = G(ω⁻¹, J t)`. -/
noncomputable def socScalingInv (ω : ℝ) (t : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  socScaling ω⁻¹ (lorentzSignature n *ᵥ t)

lemma socScalingInv_def (ω : ℝ) (t : Fin (n + 1) → ℝ) :
    socScalingInv ω t = socScaling ω⁻¹ (lorentzSignature n *ᵥ t) := rfl

/-- `Matrix.socScaling ω t` is symmetric. -/
@[simp] theorem socScaling_transpose (ω : ℝ) (t : Fin (n + 1) → ℝ) :
    (socScaling ω t)ᵀ = socScaling ω t := by simp [socScaling_def]

/-- `Matrix.socScalingInv ω t` is symmetric. -/
@[simp] theorem socScalingInv_transpose (ω : ℝ) (t : Fin (n + 1) → ℝ) :
    (socScalingInv ω t)ᵀ = socScalingInv ω t := by rw [socScalingInv_def, socScaling_transpose]

/-- `G(ω, t)⁻¹ = G(ω⁻¹, J t)`. -/
theorem socScalingInv_eq_socScaling_lorentzSignature (ω : ℝ) (t : Fin (n + 1) → ℝ) :
    socScalingInv ω t = socScaling ω⁻¹ (lorentzSignature n *ᵥ t) := rfl

/-- Block `(0, 0)` entry of `Matrix.socScaling ω t`: `G(ω, t)₀₀ = ω t₀` when `1 + t₀ ≠ 0`. -/
theorem socScaling_apply_zero_zero (ω : ℝ) {t : Fin (n + 1) → ℝ} (ht0 : 1 + t 0 ≠ 0) :
    socScaling ω t 0 0 = ω * t 0 := by
  simp only [socScaling_def, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
    lorentzSignature_apply_zero_zero, Matrix.vecMulVec_apply, Pi.add_apply,
    ProperCone.socJordanOne_zero, smul_eq_mul]
  congr 1; field_simp [ht0]; ring

/-- Block `(0, j+1)` entry of `Matrix.socScaling ω t`: `G(ω, t)₀,ⱼ₊₁ = ω tⱼ₊₁` when `1 + t₀ ≠ 0`.
-/
theorem socScaling_apply_zero_succ (ω : ℝ) {t : Fin (n + 1) → ℝ} (ht0 : 1 + t 0 ≠ 0) (j : Fin n) :
    socScaling ω t 0 j.succ = ω * t j.succ := by
  simp only [socScaling_def, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
    lorentzSignature_apply_zero_succ, Matrix.vecMulVec_apply, Pi.add_apply,
    ProperCone.socJordanOne_zero, ProperCone.socJordanOne_succ, smul_eq_mul, neg_zero, zero_add,
    add_zero]
  congr 1; field_simp [ht0]; ring

/-- Block `(i+1, j+1)` entry of `Matrix.socScaling ω t`. -/
theorem socScaling_apply_succ_succ (ω : ℝ) (t : Fin (n + 1) → ℝ) (i j : Fin n) :
    socScaling ω t i.succ j.succ =
      ω * ((if i = j then (1 : ℝ) else 0) + (1 + t 0)⁻¹ * (t i.succ * t j.succ)) := by
  by_cases hij : i = j
  · subst hij; simp [socScaling_def, Matrix.vecMulVec_apply]
  · simp [socScaling_def, lorentzSignature_def, Matrix.vecMulVec_apply, hij]

/-- Signature conjugation identity `G(ω, t)⁻¹ = ω⁻² J G(ω, t) J` (for `ω ≠ 0`). -/
theorem socScalingInv_eq_lorentzSignature_conj {ω : ℝ} (hω : ω ≠ 0) (t : Fin (n + 1) → ℝ) :
    socScalingInv ω t =
      (ω ^ 2)⁻¹ • (lorentzSignature n * socScaling ω t * lorentzSignature n) := by
  have hJu : lorentzSignature n *ᵥ (t + ProperCone.socJordanOne n) =
      lorentzSignature n *ᵥ t + ProperCone.socJordanOne n := by
    ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  have hvecMul : (t + ProperCone.socJordanOne n) ᵥ* lorentzSignature n =
      lorentzSignature n *ᵥ t + ProperCone.socJordanOne n := by
    rw [← Matrix.mulVec_transpose, lorentzSignature_transpose, hJu]
  rw [socScalingInv_def, socScaling_def, socScaling_def, lorentzSignature_mulVec_zero,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, show (ω ^ 2)⁻¹ * ω = ω⁻¹ by field_simp [hω]]
  congr 1
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, lorentzSignature_mul_self,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    hJu, hvecMul]

/-- `G(ω, t) *ᵥ e = ω • t` whenever `1 + t₀ ≠ 0`. -/
theorem socScaling_mulVec_socJordanOne (ω : ℝ) {t : Fin (n + 1) → ℝ} (ht0 : 1 + t 0 ≠ 0) :
    socScaling ω t *ᵥ ProperCone.socJordanOne n = ω • t := by
  have hJe : lorentzSignature n *ᵥ ProperCone.socJordanOne n = ProperCone.socJordanOne n := by
    ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  rw [socScaling_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, hJe,
    Matrix.smul_mulVec, vecMulVec_mulVec_real, ProperCone.dotProduct_socJordanOne, Pi.add_apply,
    ProperCone.socJordanOne_zero, smul_smul,
    show (1 + t 0)⁻¹ * (t 0 + 1) = 1 by field_simp [ht0]; ring, one_smul]
  congr 1; abel

/-- `G(ω, t)⁻¹ *ᵥ e = ω⁻¹ • (J *ᵥ t)` whenever `1 + t₀ ≠ 0`. -/
theorem socScalingInv_mulVec_socJordanOne (ω : ℝ) {t : Fin (n + 1) → ℝ} (ht0 : 1 + t 0 ≠ 0) :
    socScalingInv ω t *ᵥ ProperCone.socJordanOne n = ω⁻¹ • (lorentzSignature n *ᵥ t) := by
  rw [socScalingInv_def, socScaling_mulVec_socJordanOne ω⁻¹ (by simpa using ht0)]

/-- Right inversion identity `G(ω, t) * G(ω, t)⁻¹ = 1` when `ω ≠ 0`, `1 + t₀ ≠ 0`, and
`tᵀ J t = 1`. -/
theorem socScaling_mul_socScalingInv {ω : ℝ} {t : Fin (n + 1) → ℝ}
    (hω : ω ≠ 0) (ht0 : 1 + t 0 ≠ 0) (ht : ProperCone.lorentzQuadForm t = 1) :
    socScaling ω t * socScalingInv ω t = 1 := by
  set u := t + ProperCone.socJordanOne n; set c := (1 + t 0)⁻¹
  have hJu : lorentzSignature n *ᵥ u = lorentzSignature n *ᵥ t + ProperCone.socJordanOne n := by
    ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [u]
  have huJ : u ᵥ* lorentzSignature n = lorentzSignature n *ᵥ u := by
    rw [← Matrix.mulVec_transpose, lorentzSignature_transpose]
  have huJu : u ⬝ᵥ (lorentzSignature n *ᵥ u) = 2 * (1 + t 0) := by
    change ProperCone.lorentzQuadForm (t + ProperCone.socJordanOne n) = 2 * (1 + t 0)
    rw [ProperCone.lorentzQuadForm_def, ProperCone.lorentzBilinear_add_left,
      ProperCone.lorentzBilinear_add_right, ProperCone.lorentzBilinear_add_right,
      ProperCone.lorentzBilinear_comm (ProperCone.socJordanOne n) t,
      ← ProperCone.lorentzQuadForm_def, ← ProperCone.lorentzQuadForm_def, ht,
      ProperCone.lorentzQuadForm_socJordanOne, ProperCone.lorentzBilinear_eq]
    simp; ring
  have hG : socScaling ω t = ω • (-lorentzSignature n + c • Matrix.vecMulVec u u) := rfl
  have hGinv : socScalingInv ω t = ω⁻¹ • (-lorentzSignature n +
      c • Matrix.vecMulVec (lorentzSignature n *ᵥ u) (lorentzSignature n *ᵥ u)) := by
    rw [socScalingInv_def, socScaling_def, lorentzSignature_mulVec_zero, hJu]
  rw [hG, hGinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hω, one_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, lorentzSignature_mul_self, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_real, Matrix.vecMulVec_mul, huJ, lorentzSignature_mulVec_mulVec, huJu,
    Matrix.neg_vecMulVec, Matrix.smul_vecMulVec, smul_smul, smul_neg]
  rw [show c * (c * (2 * (1 + t 0))) = c + c by dsimp [c]; field_simp [ht0]; ring, add_smul]
  abel

/-- Left inversion identity `G(ω, t)⁻¹ * G(ω, t) = 1` when `ω ≠ 0`, `1 + t₀ ≠ 0`, and
`tᵀ J t = 1`. -/
theorem socScalingInv_mul_socScaling {ω : ℝ} {t : Fin (n + 1) → ℝ}
    (hω : ω ≠ 0) (ht0 : 1 + t 0 ≠ 0) (ht : ProperCone.lorentzQuadForm t = 1) :
    socScalingInv ω t * socScaling ω t = 1 := by
  have h := congrArg Matrix.transpose (socScaling_mul_socScalingInv hω ht0 ht)
  rwa [Matrix.transpose_mul, socScaling_transpose, socScalingInv_transpose,
    Matrix.transpose_one] at h

/-- Quadratic identity `G(ω, t) * G(ω, t) = ω² • (-J + 2 • t tᵀ)` when `1 + t₀ ≠ 0` and
`tᵀ J t = 1`. -/
theorem socScaling_mul_self (ω : ℝ) {t : Fin (n + 1) → ℝ}
    (ht0 : 1 + t 0 ≠ 0) (ht : ProperCone.lorentzQuadForm t = 1) :
    socScaling ω t * socScaling ω t =
      (ω ^ 2) • (-lorentzSignature n + (2 : ℝ) • Matrix.vecMulVec t t) := by
  set e := ProperCone.socJordanOne n; set u := t + e; set c := (1 + t 0)⁻¹
  have huu : u ⬝ᵥ u = 2 * t 0 * (1 + t 0) := by
    have htail : ProperCone.socTail t ⬝ᵥ ProperCone.socTail t = t 0 ^ 2 - 1 := by
      linarith [ProperCone.lorentzQuadForm_eq t]
    rw [ProperCone.dotProduct_eq_head_add_socTail]
    simp only [u, e, Pi.add_apply, ProperCone.socJordanOne_zero, ProperCone.socTail_add,
      ProperCone.socTail_socJordanOne, add_zero]
    rw [htail]; ring
  have hJu : lorentzSignature n *ᵥ u = (2 * (1 + t 0)) • e - u := by
    ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [u, e]; ring
  have huJ : u ᵥ* lorentzSignature n = (2 * (1 + t 0)) • e - u := by
    rw [← Matrix.mulVec_transpose, lorentzSignature_transpose, hJu]
  rw [socScaling_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; congr 1
  change (-lorentzSignature n + c • Matrix.vecMulVec u u) *
      (-lorentzSignature n + c • Matrix.vecMulVec u u) = _
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, lorentzSignature_mul_self, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_real, Matrix.vecMulVec_mul, hJu, huJ, huu, Matrix.neg_vecMulVec,
    Matrix.smul_vecMulVec, smul_smul, smul_neg, sub_eq_add_neg, Matrix.add_vecMulVec,
    Matrix.vecMulVec_add, Matrix.vecMulVec_smul, Matrix.vecMulVec_neg, smul_add, neg_add]
  rw [show c * (2 * (1 + t 0)) = 2 by dsimp [c]; field_simp [ht0],
    show c * (c * (2 * t 0 * (1 + t 0))) = 2 * t 0 * c by dsimp [c]; field_simp [ht0]]
  have hcoeff : c • Matrix.vecMulVec u u + c • Matrix.vecMulVec u u +
      (2 * t 0 * c) • Matrix.vecMulVec u u = (2 : ℝ) • Matrix.vecMulVec u u := by
    rw [← add_smul, ← add_smul]; congr 1; dsimp [c]; field_simp [ht0]; ring
  have hcomb : 1 + (-((2 : ℝ) • Matrix.vecMulVec e u) + c • Matrix.vecMulVec u u) +
      (-((2 : ℝ) • Matrix.vecMulVec u e) + c • Matrix.vecMulVec u u +
        (2 * t 0 * c) • Matrix.vecMulVec u u) =
      1 - (2 : ℝ) • Matrix.vecMulVec e u - (2 : ℝ) • Matrix.vecMulVec u e +
        (2 : ℝ) • Matrix.vecMulVec u u := by rw [← hcoeff]; abel
  rw [hcomb, show Matrix.vecMulVec u u = Matrix.vecMulVec t t + Matrix.vecMulVec t e +
      Matrix.vecMulVec e t + Matrix.vecMulVec e e by
      simp only [u, Matrix.add_vecMulVec, Matrix.vecMulVec_add]; abel,
    show Matrix.vecMulVec e u = Matrix.vecMulVec e t + Matrix.vecMulVec e e by
      simp only [u, Matrix.vecMulVec_add],
    show Matrix.vecMulVec u e = Matrix.vecMulVec t e + Matrix.vecMulVec e e by
      simp only [u, Matrix.add_vecMulVec],
    neg_lorentzSignature_eq, ← ProperCone.socJordanOne_def]
  simp only [smul_add]; abel

/-- Quadratic inverse identity `G(ω, t)⁻¹ * G(ω, t)⁻¹ = ω⁻² • (-J + 2 • (J t)(J t)ᵀ)` when
`1 + t₀ ≠ 0` and `tᵀ J t = 1`. -/
theorem socScalingInv_mul_self (ω : ℝ) {t : Fin (n + 1) → ℝ}
    (ht0 : 1 + t 0 ≠ 0) (ht : ProperCone.lorentzQuadForm t = 1) :
    socScalingInv ω t * socScalingInv ω t = (ω ^ 2)⁻¹ • (-lorentzSignature n +
      (2 : ℝ) • Matrix.vecMulVec (lorentzSignature n *ᵥ t) (lorentzSignature n *ᵥ t)) := by
  rw [socScalingInv_def, socScaling_mul_self ω⁻¹ (by simpa using ht0) (by simpa using ht), inv_pow]

/-- Signature preservation identity `G(ω, t)⁻¹ * J * G(ω, t)⁻¹ = ω⁻² • J`. -/
theorem socScalingInv_mul_lorentzSignature_mul_socScalingInv {ω : ℝ} {t : Fin (n + 1) → ℝ}
    (hω : ω ≠ 0) (ht0 : 1 + t 0 ≠ 0) (ht : ProperCone.lorentzQuadForm t = 1) :
    socScalingInv ω t * lorentzSignature n * socScalingInv ω t =
      (ω ^ 2)⁻¹ • lorentzSignature n := by
  nth_rw 1 [socScalingInv_eq_lorentzSignature_conj hω t]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (lorentzSignature n) (lorentzSignature n), lorentzSignature_mul_self,
    Matrix.one_mul, socScaling_mul_socScalingInv hω ht0 ht, Matrix.mul_one]

/-- Dual signature preservation identity `G(ω, t) * J * G(ω, t) = ω² • J`. -/
theorem socScaling_mul_lorentzSignature_mul_socScaling {ω : ℝ} {t : Fin (n + 1) → ℝ}
    (hω : ω ≠ 0) (ht0 : 1 + t 0 ≠ 0) (ht : ProperCone.lorentzQuadForm t = 1) :
    socScaling ω t * lorentzSignature n * socScaling ω t = (ω ^ 2) • lorentzSignature n := by
  have h := socScalingInv_mul_lorentzSignature_mul_socScalingInv (inv_ne_zero hω)
    (t := lorentzSignature n *ᵥ t) (by simpa using ht0) (by simpa using ht)
  rwa [socScalingInv_def, inv_inv, lorentzSignature_mulVec_mulVec, inv_pow, inv_inv] at h

end ArrowAndScaling
end Matrix

namespace ProperCone

section HKMAndNT
variable {n : ℕ}

/-- HKM scaling maps the Jordan unit `e` to `z`:
`G(γ(z), γ(z)⁻¹ • z) *ᵥ e = z` for `z ∈ lorentzConeInterior n`. -/
theorem socScaling_hkm_mulVec_one {z : Fin (n + 1) → ℝ} (hz : z ∈ lorentzConeInterior n) :
    Matrix.socScaling (lorentzGamma z) ((lorentzGamma z)⁻¹ • z) *ᵥ socJordanOne n = z := by
  have hγ : 0 < lorentzGamma z := lorentzGamma_pos_of_mem_lorentzConeInterior hz
  have hz0 : 0 < z 0 := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz).1
  have ht0 : 1 + ((lorentzGamma z)⁻¹ • z) 0 ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul]; positivity
  rw [Matrix.socScaling_mulVec_socJordanOne _ ht0, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]

/-- Inverse HKM scaling maps `z` to the Jordan unit `e`:
`G(γ(z), γ(z)⁻¹ • z)⁻¹ *ᵥ z = e` for `z ∈ lorentzConeInterior n`. -/
theorem socScalingInv_hkm_mulVec {z : Fin (n + 1) → ℝ} (hz : z ∈ lorentzConeInterior n) :
    Matrix.socScalingInv (lorentzGamma z) ((lorentzGamma z)⁻¹ • z) *ᵥ z = socJordanOne n := by
  have hγ : 0 < lorentzGamma z := lorentzGamma_pos_of_mem_lorentzConeInterior hz
  have hz0 : 0 < z 0 := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz).1
  have hqz : 0 < lorentzQuadForm z := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz).2
  have ht0 : 1 + ((lorentzGamma z)⁻¹ • z) 0 ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul]; positivity
  have ht : lorentzQuadForm ((lorentzGamma z)⁻¹ • z) = 1 := by
    rw [lorentzQuadForm_smul, inv_pow, lorentzGamma_sq hqz.le, inv_mul_cancel₀ hqz.ne']
  calc Matrix.socScalingInv (lorentzGamma z) ((lorentzGamma z)⁻¹ • z) *ᵥ z
      = Matrix.socScalingInv (lorentzGamma z) ((lorentzGamma z)⁻¹ • z) *ᵥ
          (Matrix.socScaling (lorentzGamma z) ((lorentzGamma z)⁻¹ • z) *ᵥ socJordanOne n) := by
        rw [socScaling_hkm_mulVec_one hz]
    _ = socJordanOne n := by
        rw [Matrix.mulVec_mulVec, Matrix.socScalingInv_mul_socScaling hγ.ne' ht0 ht,
          Matrix.one_mulVec]

/-- Explicit HKM Newton operator identity:
`G⁻¹ Arw(G x) G⁻¹ = -(xᵀ J z⁻ʲ) J + x (z⁻ʲ)ᵀ + z⁻ʲ xᵀ` for `z ∈ lorentzConeInterior n`. -/
theorem socScalingInv_hkm_mul_socArrow_mul_socScalingInv {z : Fin (n + 1) → ℝ}
    (hz : z ∈ lorentzConeInterior n) (x : Fin (n + 1) → ℝ) :
    let ω := lorentzGamma z; let t := (lorentzGamma z)⁻¹ • z
    Matrix.socScalingInv ω t * Matrix.socArrow (Matrix.socScaling ω t *ᵥ x) *
        Matrix.socScalingInv ω t =
      -(lorentzBilinear x (socJordanInv z)) • Matrix.lorentzSignature n +
        Matrix.vecMulVec x (socJordanInv z) + Matrix.vecMulVec (socJordanInv z) x := by
  intro ω t
  have hγ : 0 < ω := lorentzGamma_pos_of_mem_lorentzConeInterior hz
  have hz0 : 0 < z 0 := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz).1
  have hqz : 0 < lorentzQuadForm z := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz).2
  have ht0 : 1 + t 0 ≠ 0 := by simp only [t, Pi.smul_apply, smul_eq_mul]; positivity
  have ht : lorentzQuadForm t = 1 := by
    rw [lorentzQuadForm_smul, inv_pow, lorentzGamma_sq hqz.le, inv_mul_cancel₀ hqz.ne']
  have hGinv_e : Matrix.socScalingInv ω t *ᵥ socJordanOne n = socJordanInv z := by
    rw [Matrix.socScalingInv_mulVec_socJordanOne _ ht0, socJordanInv_eq_inv_lorentzGamma_sq hqz.le]
    simp only [ω, t, Matrix.mulVec_smul, smul_smul, sq, mul_inv]
  have hGx0 : (Matrix.socScaling ω t *ᵥ x) 0 = x ⬝ᵥ z := by
    rw [← socJordanOne_dotProduct (Matrix.socScaling ω t *ᵥ x), Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.socScaling_transpose, socScaling_hkm_mulVec_one hz,
      dotProduct_comm]
  rw [Matrix.socArrow_def, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul,
    Matrix.socScalingInv_mul_lorentzSignature_mul_socScalingInv hγ.ne' ht0 ht,
    Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, Matrix.socScalingInv_transpose,
    Matrix.mulVec_mulVec, Matrix.socScalingInv_mul_socScaling hγ.ne' ht0 ht, Matrix.one_mulVec,
    hGinv_e, smul_smul, hGx0, lorentzBilinear_socJordanInv,
    show ω ^ 2 = lorentzQuadForm z from lorentzGamma_sq hqz.le,
    show -(x ⬝ᵥ z) * (lorentzQuadForm z)⁻¹ = -((lorentzQuadForm z)⁻¹ * (x ⬝ᵥ z)) by ring]

/-- Nesterov–Todd scaling factor `ω = √(γ(z) / γ(x))`. -/
noncomputable def socNtOmega (x z : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt (lorentzGamma z / lorentzGamma x)

lemma socNtOmega_def (x z : Fin (n + 1) → ℝ) :
    socNtOmega x z = Real.sqrt (lorentzGamma z / lorentzGamma x) := rfl

/-- Auxiliary Nesterov–Todd scaling vector `ξ = ω⁻¹ z + ω J x`. -/
noncomputable def socNtXi (x z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (socNtOmega x z)⁻¹ • z + socNtOmega x z • (Matrix.lorentzSignature n *ᵥ x)

lemma socNtXi_def (x z : Fin (n + 1) → ℝ) :
    socNtXi x z = (socNtOmega x z)⁻¹ • z + socNtOmega x z • (Matrix.lorentzSignature n *ᵥ x) := rfl

/-- Normalized Nesterov–Todd scaling vector `t = γ(ξ)⁻¹ ξ`. -/
noncomputable def socNtT (x z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (lorentzGamma (socNtXi x z))⁻¹ • socNtXi x z

lemma socNtT_def (x z : Fin (n + 1) → ℝ) :
    socNtT x z = (lorentzGamma (socNtXi x z))⁻¹ • socNtXi x z := rfl

/-- Positivity of `ProperCone.socNtOmega` on `ProperCone.lorentzConeInterior n`. -/
theorem socNtOmega_pos {x z : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hz : z ∈ lorentzConeInterior n) : 0 < socNtOmega x z :=
  Real.sqrt_pos.mpr (div_pos (lorentzGamma_pos_of_mem_lorentzConeInterior hz)
    (lorentzGamma_pos_of_mem_lorentzConeInterior hx))

/-- Quadratic form of `ProperCone.socNtXi`: `ξᵀ J ξ = 2 γ(x) γ(z) + 2 (x · z)`. -/
theorem lorentzQuadForm_socNtXi {x z : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hz : z ∈ lorentzConeInterior n) :
    lorentzQuadForm (socNtXi x z) = 2 * lorentzGamma x * lorentzGamma z + 2 * (x ⬝ᵥ z) := by
  have hγx : 0 < lorentzGamma x := lorentzGamma_pos_of_mem_lorentzConeInterior hx
  have hγz : 0 < lorentzGamma z := lorentzGamma_pos_of_mem_lorentzConeInterior hz
  have hω_sq : socNtOmega x z ^ 2 = lorentzGamma z / lorentzGamma x :=
    Real.sq_sqrt (div_nonneg hγz.le hγx.le)
  have hω_ne : socNtOmega x z ≠ 0 := (socNtOmega_pos hx hz).ne'
  rw [socNtXi_def, lorentzQuadForm_def, lorentzBilinear_add_left, lorentzBilinear_add_right,
    lorentzBilinear_add_right]
  simp only [lorentzBilinear_smul_left, lorentzBilinear_smul_right,
    lorentzBilinear_mulVec_lorentzSignature_right, lorentzBilinear_mulVec_lorentzSignature_left,
    ← lorentzQuadForm_def, lorentzQuadForm_smul, lorentzQuadForm_mulVec_lorentzSignature,
    smul_dotProduct, smul_eq_mul]
  rw [← lorentzGamma_sq (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).2.le,
    ← lorentzGamma_sq (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz).2.le]
  have h1 : (socNtOmega x z)⁻¹ ^ 2 * lorentzGamma z ^ 2 = lorentzGamma x * lorentzGamma z := by
    rw [inv_pow, hω_sq]; field_simp [hγx.ne', hγz.ne']
  have h2 : socNtOmega x z ^ 2 * lorentzGamma x ^ 2 = lorentzGamma x * lorentzGamma z := by
    rw [hω_sq]; field_simp [hγx.ne']
  have h3 : socNtOmega x z * ((socNtOmega x z)⁻¹ * (z ⬝ᵥ x)) = x ⬝ᵥ z := by
    rw [← mul_assoc, mul_inv_cancel₀ hω_ne, one_mul, dotProduct_comm]
  have h4 : (socNtOmega x z)⁻¹ * (socNtOmega x z * (x ⬝ᵥ z)) = x ⬝ᵥ z := by
    rw [← mul_assoc, inv_mul_cancel₀ hω_ne, one_mul]
  linarith

/-- `ProperCone.socNtXi x z` belongs to `ProperCone.lorentzConeInterior n`. -/
theorem socNtXi_mem_lorentzConeInterior {x z : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hz : z ∈ lorentzConeInterior n) :
    socNtXi x z ∈ lorentzConeInterior n := by
  have hω := socNtOmega_pos hx hz
  have hx0 := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).1
  have hz0 := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz).1
  have hγx := lorentzGamma_pos_of_mem_lorentzConeInterior hx
  have hγz := lorentzGamma_pos_of_mem_lorentzConeInterior hz
  have hxz := dotProduct_pos_of_mem_lorentzConeInterior hx hz
  rw [mem_lorentzConeInterior_iff_lorentzQuadForm, lorentzQuadForm_socNtXi hx hz]
  refine ⟨?_, by positivity⟩
  simp only [socNtXi_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.lorentzSignature_mulVec_zero]; positivity

/-- Unit Lorentz normalization `tᵀ J t = 1` for `ProperCone.socNtT x z`. -/
theorem lorentzQuadForm_socNtT {x z : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hz : z ∈ lorentzConeInterior n) :
    lorentzQuadForm (socNtT x z) = 1 := by
  have hqξ : 0 < lorentzQuadForm (socNtXi x z) :=
    (mem_lorentzConeInterior_iff_lorentzQuadForm.mp (socNtXi_mem_lorentzConeInterior hx hz)).2
  rw [socNtT_def, lorentzQuadForm_smul, inv_pow, lorentzGamma_sq hqξ.le, inv_mul_cancel₀ hqξ.ne']

/-- Strictly positive head coordinate `0 < socNtT x z 0` on `ProperCone.lorentzConeInterior n`. -/
theorem socNtT_zero_pos {x z : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hz : z ∈ lorentzConeInterior n) : 0 < socNtT x z 0 := by
  have hξ := socNtXi_mem_lorentzConeInterior hx hz
  have hγξ := lorentzGamma_pos_of_mem_lorentzConeInterior hξ
  have hξ0 := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hξ).1
  simp only [socNtT_def, Pi.smul_apply, smul_eq_mul]; positivity

/-- Nesterov–Todd scaling equation `G(ω, t)⁻¹ *ᵥ z = G(ω, t) *ᵥ x` for
`x, z ∈ lorentzConeInterior n`. -/
theorem socScalingInv_socNt_mulVec {x z : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hz : z ∈ lorentzConeInterior n) :
    Matrix.socScalingInv (socNtOmega x z) (socNtT x z) *ᵥ z =
      Matrix.socScaling (socNtOmega x z) (socNtT x z) *ᵥ x := by
  set ω := socNtOmega x z; set ξ := socNtXi x z; set t := socNtT x z
  have hω := socNtOmega_pos hx hz
  have hξ := socNtXi_mem_lorentzConeInterior hx hz
  have hγξ := lorentzGamma_pos_of_mem_lorentzConeInterior hξ
  have hqξ := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hξ).2
  have ht0 : 1 + t 0 ≠ 0 := by linarith [socNtT_zero_pos hx hz]
  have ht : lorentzQuadForm t = 1 := lorentzQuadForm_socNtT hx hz
  have hω_sq : ω ^ 2 = lorentzGamma z / lorentzGamma x :=
    Real.sq_sqrt (div_nonneg (lorentzGamma_pos_of_mem_lorentzConeInterior hz).le
      (lorentzGamma_pos_of_mem_lorentzConeInterior hx).le)
  have htx : 2 * (ω ^ 2 * (t ⬝ᵥ x)) = ω * lorentzGamma ξ := by
    have hdot : ξ ⬝ᵥ x = ω⁻¹ * (x ⬝ᵥ z) + ω * lorentzGamma x ^ 2 := by
      change (ω⁻¹ • z + ω • (Matrix.lorentzSignature n *ᵥ x)) ⬝ᵥ x = _
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm z x, dotProduct_comm _ x, ← lorentzBilinear_def, ← lorentzQuadForm_def,
        lorentzGamma_sq (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).2.le]
    have htx_eq : t ⬝ᵥ x = (lorentzGamma ξ)⁻¹ * (ξ ⬝ᵥ x) := by
      change ((lorentzGamma ξ)⁻¹ • ξ) ⬝ᵥ x = _; simp [smul_dotProduct]
    have hqξ_eq : lorentzGamma ξ ^ 2 = 2 * lorentzGamma x * lorentzGamma z + 2 * (x ⬝ᵥ z) := by
      rw [lorentzGamma_sq hqξ.le, lorentzQuadForm_socNtXi hx hz]
    have hγx_ne : lorentzGamma x ≠ 0 := (lorentzGamma_pos_of_mem_lorentzConeInterior hx).ne'
    have hmul : ω ^ 2 * (ω⁻¹ * (x ⬝ᵥ z) + ω * lorentzGamma x ^ 2) =
        ω * (x ⬝ᵥ z + lorentzGamma x * lorentzGamma z) := by
      have h1 : ω ^ 2 * (ω * lorentzGamma x ^ 2) = ω * (lorentzGamma x * lorentzGamma z) := by
        rw [hω_sq]; field_simp [hγx_ne]
      have h2 : ω ^ 2 * (ω⁻¹ * (x ⬝ᵥ z)) = ω * (x ⬝ᵥ z) := by field_simp [hω.ne']
      linarith
    have hγξ_ne : lorentzGamma ξ ≠ 0 := hγξ.ne'
    rw [htx_eq, hdot, mul_left_comm (ω ^ 2), hmul]; field_simp [hγξ_ne]; nlinarith [hqξ_eq]
  have hGsq : (Matrix.socScaling ω t * Matrix.socScaling ω t) *ᵥ x = z := by
    rw [Matrix.socScaling_mul_self ω ht0 ht, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    have hti : t i = (lorentzGamma ξ)⁻¹ * ξ i := rfl
    have hξi : ξ i = ω⁻¹ * z i + ω * (Matrix.lorentzSignature n *ᵥ x) i := rfl
    have hγξ_ne : lorentzGamma ξ ≠ 0 := hγξ.ne'
    calc ω ^ 2 * (-(Matrix.lorentzSignature n *ᵥ x) i + 2 * ((t ⬝ᵥ x) * t i))
        = -(ω ^ 2) * (Matrix.lorentzSignature n *ᵥ x) i + (2 * (ω ^ 2 * (t ⬝ᵥ x))) * t i := by
          ring
      _ = -(ω ^ 2) * (Matrix.lorentzSignature n *ᵥ x) i +
            (ω * lorentzGamma ξ) * ((lorentzGamma ξ)⁻¹ * ξ i) := by rw [htx, hti]
      _ = -(ω ^ 2) * (Matrix.lorentzSignature n *ᵥ x) i + ω * ξ i := by
            rw [mul_assoc, mul_inv_cancel_left₀ hγξ_ne]
      _ = z i := by rw [hξi, mul_add, ← mul_assoc, mul_inv_cancel₀ hω.ne', one_mul]; ring
  rw [← hGsq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.socScalingInv_mul_socScaling hω.ne' ht0 ht, Matrix.one_mul]

/-- Explicit Nesterov–Todd Newton operator identity:
`G⁻¹ Arw(G⁻¹ z)⁻¹ Arw(G x) G⁻¹ = ω⁻² (-J + 2 (J t)(J t)ᵀ)` for `x, z ∈ lorentzConeInterior n`. -/
theorem socScalingInv_nt_H {x z : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hz : z ∈ lorentzConeInterior n) :
    let ω := socNtOmega x z; let t := socNtT x z
    Matrix.socScalingInv ω t * Matrix.socArrowInv (Matrix.socScalingInv ω t *ᵥ z) *
        Matrix.socArrow (Matrix.socScaling ω t *ᵥ x) * Matrix.socScalingInv ω t =
      (ω ^ 2)⁻¹ • (-Matrix.lorentzSignature n +
        (2 : ℝ) • Matrix.vecMulVec (Matrix.lorentzSignature n *ᵥ t)
          (Matrix.lorentzSignature n *ᵥ t)) := by
  intro ω t
  have hω := socNtOmega_pos hx hz
  have ht0 : 1 + t 0 ≠ 0 := by linarith [socNtT_zero_pos hx hz]
  have ht := lorentzQuadForm_socNtT hx hz
  have hGx_head : 0 < (Matrix.socScaling ω t *ᵥ x) 0 := by
    rw [← socJordanOne_dotProduct (Matrix.socScaling ω t *ᵥ x), Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.socScaling_transpose,
      Matrix.socScaling_mulVec_socJordanOne _ ht0, smul_dotProduct, smul_eq_mul]
    exact mul_pos hω (dotProduct_pos_of_mem_lorentzConeInterior
      (mem_lorentzConeInterior_iff_lorentzQuadForm.mpr ⟨socNtT_zero_pos hx hz, ht ▸ zero_lt_one⟩)
      hx)
  have hGx_quad : lorentzQuadForm (Matrix.socScaling ω t *ᵥ x) ≠ 0 := by
    have hq : lorentzQuadForm (Matrix.socScaling ω t *ᵥ x) = ω ^ 2 * lorentzQuadForm x := by
      rw [lorentzQuadForm_def, lorentzBilinear_def, Matrix.mulVec_mulVec, dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.socScaling_transpose,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.socScaling_mul_lorentzSignature_mul_socScaling hω.ne' ht0 ht,
        Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm, ← lorentzBilinear_def,
        ← lorentzQuadForm_def]
    rw [hq]
    exact mul_ne_zero (pow_ne_zero 2 hω.ne')
      (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).2.ne'
  rw [socScalingInv_socNt_mulVec hx hz, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.socArrowInv _),
    Matrix.socArrowInv_mul_socArrow hGx_head.ne' hGx_quad, Matrix.one_mul,
    Matrix.socScalingInv_mul_self ω ht0 ht]

end HKMAndNT

/-! ### 5. SOCP logarithmic barrier and variational duality -/

section LogBarrier
variable {n : ℕ}

/-- The SOCP logarithmic barrier `φ(x; ν) = -ν log γ(x)`. -/
noncomputable def socLogBarrier (ν : ℝ) (x : Fin (n + 1) → ℝ) : ℝ := -ν * Real.log (lorentzGamma x)

lemma socLogBarrier_def (ν : ℝ) (x : Fin (n + 1) → ℝ) :
    socLogBarrier ν x = -ν * Real.log (lorentzGamma x) := rfl

/-- The dual SOCP logarithmic barrier `φ*(z; ν) = ν log γ(z) + ν (1 - log ν)`. -/
noncomputable def socDualLogBarrier (ν : ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  ν * Real.log (lorentzGamma z) + ν * (1 - Real.log ν)

lemma socDualLogBarrier_def (ν : ℝ) (z : Fin (n + 1) → ℝ) :
    socDualLogBarrier ν z = ν * Real.log (lorentzGamma z) + ν * (1 - Real.log ν) := rfl

/-- Weak variational duality: `φ*(z; ν) ≤ x · z + φ(x; ν)` for `x, z ∈ lorentzConeInterior n`
and `ν > 0`. -/
theorem socDualLogBarrier_le_dotProduct_add_socLogBarrier {ν : ℝ} {x z : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (hz : z ∈ lorentzConeInterior n) (hν : 0 < ν) :
    socDualLogBarrier ν z ≤ x ⬝ᵥ z + socLogBarrier ν x := by
  have hγx := lorentzGamma_pos_of_mem_lorentzConeInterior hx
  have hγz := lorentzGamma_pos_of_mem_lorentzConeInterior hz
  have hrcs := lorentzGamma_mul_le_dotProduct (lorentzConeInterior_subset_lorentzCone hx)
    (lorentzConeInterior_subset_lorentzCone hz)
  have hmul : ν * Real.log (lorentzGamma x * lorentzGamma z / ν) ≤
      lorentzGamma x * lorentzGamma z - ν := by
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos hγx hγz) hν)) hν.le
    have h2 : ν * (lorentzGamma x * lorentzGamma z / ν - 1) =
        lorentzGamma x * lorentzGamma z - ν := by field_simp [hν.ne']
    linarith
  rw [Real.log_div (mul_pos hγx hγz).ne' hν.ne', Real.log_mul hγx.ne' hγz.ne'] at hmul
  rw [socDualLogBarrier_def, socLogBarrier_def]; linarith

/-- Exact variational attainment at `x = ν • z⁻ʲ`:
`(ν • z⁻ʲ) · z + φ(ν • z⁻ʲ; ν) = φ*(z; ν)` for `z ∈ lorentzConeInterior n` and `ν > 0`. -/
theorem dotProduct_add_socLogBarrier_smul_socJordanInv {ν : ℝ} {z : Fin (n + 1) → ℝ}
    (hz : z ∈ lorentzConeInterior n) (hν : 0 < ν) :
    (ν • socJordanInv z) ⬝ᵥ z + socLogBarrier ν (ν • socJordanInv z) = socDualLogBarrier ν z := by
  have hγz := lorentzGamma_pos_of_mem_lorentzConeInterior hz
  have hqz := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz).2
  have hdot : (ν • socJordanInv z) ⬝ᵥ z = ν := by
    rw [smul_dotProduct, smul_eq_mul, socJordanInv_def, smul_dotProduct, smul_eq_mul,
      dotProduct_comm, ← lorentzBilinear_def, ← lorentzQuadForm_def,
      inv_mul_cancel₀ hqz.ne', mul_one]
  rw [hdot, socLogBarrier_def, socDualLogBarrier_def, lorentzGamma_smul_of_nonneg hν.le,
    lorentzGamma_socJordanInv, Real.log_mul hν.ne' (inv_ne_zero hγz.ne'), Real.log_inv]; ring

/-- Unboundedness above of `z · x - φ(x; ν)` over `x ∈ lorentzConeInterior n` for
`z ∈ lorentzConeInterior n` and `ν > 0`. -/
theorem unbounded_dotProduct_sub_socLogBarrier {ν : ℝ} {z : Fin (n + 1) → ℝ}
    (hz : z ∈ lorentzConeInterior n) (hν : 0 < ν) (M : ℝ) :
    ∃ x ∈ lorentzConeInterior n, M < z ⬝ᵥ x - socLogBarrier ν x := by
  have hz0 := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hz).1
  let t : ℝ := max 1 ((|M| + 1) / z 0)
  have ht1 : 1 ≤ t := le_max_left _ _; have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  refine ⟨t • socJordanOne n, ?_, ?_⟩
  · rw [mem_lorentzConeInterior_iff_lorentzQuadForm, lorentzQuadForm_smul,
      lorentzQuadForm_socJordanOne, mul_one]
    exact ⟨by simp [ht_pos], sq_pos_of_pos ht_pos⟩
  · have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
    have htz : |M| + 1 ≤ t * z 0 :=
      (div_mul_cancel₀ _ hz0.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hz0.le)
    rw [dotProduct_smul, smul_eq_mul, dotProduct_socJordanOne, socLogBarrier_def,
      lorentzGamma_smul_of_nonneg ht_pos.le, lorentzGamma_socJordanOne, mul_one]
    nlinarith [le_abs_self M]

end LogBarrier

/-! ### 6. Quadratic step-to-boundary characterization on `ProperCone.lorentzCone` -/

section StepToBoundary
variable {n : ℕ}

/-- The Lorentz quadratic form along a ray `α ↦ (x + α dx)ᵀ J (x + α dx)`. -/
def socStepPoly (x dx : Fin (n + 1) → ℝ) (α : ℝ) : ℝ := lorentzQuadForm (x + α • dx)

lemma socStepPoly_def (x dx : Fin (n + 1) → ℝ) (α : ℝ) :
    socStepPoly x dx α = lorentzQuadForm (x + α • dx) := rfl

/-- Quadratic coefficient `a = dxᵀ J dx` of `ProperCone.socStepPoly`. -/
def socStepA (dx : Fin (n + 1) → ℝ) : ℝ := lorentzQuadForm dx

lemma socStepA_def (dx : Fin (n + 1) → ℝ) : socStepA dx = lorentzQuadForm dx := rfl

/-- Linear half-coefficient `b = xᵀ J dx` of `ProperCone.socStepPoly`. -/
def socStepB (x dx : Fin (n + 1) → ℝ) : ℝ := lorentzBilinear x dx

lemma socStepB_def (x dx : Fin (n + 1) → ℝ) : socStepB x dx = lorentzBilinear x dx := rfl

/-- Constant term `c = xᵀ J x` of `ProperCone.socStepPoly`. -/
def socStepC (x : Fin (n + 1) → ℝ) : ℝ := lorentzQuadForm x

lemma socStepC_def (x : Fin (n + 1) → ℝ) : socStepC x = lorentzQuadForm x := rfl

/-- Reduced discriminant `d = b² - a c` of `ProperCone.socStepPoly`. -/
def socStepDisc (x dx : Fin (n + 1) → ℝ) : ℝ := socStepB x dx ^ 2 - socStepA dx * socStepC x

lemma socStepDisc_def (x dx : Fin (n + 1) → ℝ) :
    socStepDisc x dx = socStepB x dx ^ 2 - socStepA dx * socStepC x := rfl

/-- Quadratic step-to-boundary root `(-b - √d) / a`. -/
noncomputable def socStepRootQuad (x dx : Fin (n + 1) → ℝ) : ℝ :=
  (-socStepB x dx - Real.sqrt (socStepDisc x dx)) / socStepA dx

lemma socStepRootQuad_def (x dx : Fin (n + 1) → ℝ) :
    socStepRootQuad x dx = (-socStepB x dx - Real.sqrt (socStepDisc x dx)) / socStepA dx := rfl

/-- Linear step-to-boundary root `-c / (2 b)` (when `a = 0` and `b < 0`). -/
noncomputable def socStepRootLin (x dx : Fin (n + 1) → ℝ) : ℝ :=
  -socStepC x / (2 * socStepB x dx)

lemma socStepRootLin_def (x dx : Fin (n + 1) → ℝ) :
    socStepRootLin x dx = -socStepC x / (2 * socStepB x dx) := rfl

/-- Quadratic expansion `socStepPoly x dx α = a α² + 2 b α + c`. -/
theorem socStepPoly_eq (x dx : Fin (n + 1) → ℝ) (α : ℝ) :
    socStepPoly x dx α = socStepA dx * α ^ 2 + 2 * socStepB x dx * α + socStepC x := by
  rw [socStepPoly_def, lorentzQuadForm_def, lorentzBilinear_add_left, lorentzBilinear_add_right,
    lorentzBilinear_add_right, lorentzBilinear_smul_left, lorentzBilinear_smul_right,
    lorentzBilinear_smul_left, lorentzBilinear_smul_right, lorentzBilinear_comm dx x,
    socStepA_def, socStepB_def, socStepC_def, lorentzQuadForm_def, lorentzQuadForm_def]; ring

/-- At the head-zero crossing `α = -x₀ / dx₀`, the Lorentz quadratic form is nonpositive. -/
theorem socStepPoly_neg_div_le_zero (x dx : Fin (n + 1) → ℝ) (hdx0 : dx 0 ≠ 0) :
    socStepPoly x dx (-x 0 / dx 0) ≤ 0 := by
  rw [socStepPoly_def, lorentzQuadForm_eq_head_sq_sub_norm_sq]
  have hhead : (x + (-x 0 / dx 0) • dx) 0 = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [div_mul_cancel₀ _ hdx0]; ring
  rw [hhead, zero_pow two_ne_zero, zero_sub, neg_nonpos]; exact sq_nonneg _

private lemma head_pos_of_stepPoly_pos_lt {x dx : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) {α : ℝ}
    (hpos : ∀ s, 0 ≤ s → s < α → 0 < socStepPoly x dx s) :
    (∀ τ, 0 ≤ τ → τ ≤ α → 0 ≤ (x + τ • dx) 0) ∧
    (∀ τ, 0 ≤ τ → τ < α → 0 < (x + τ • dx) 0) := by
  have hx0 := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).1
  by_cases hdx0 : 0 ≤ dx 0
  · refine ⟨fun τ hτ _ ↦ ?_, fun τ hτ _ ↦ ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  · push Not at hdx0
    have ht0_pos : 0 < -x 0 / dx 0 := div_pos_of_neg_of_neg (by linarith) hdx0
    have hα_le : α ≤ -x 0 / dx 0 := by
      by_contra hlt; push Not at hlt
      linarith [hpos (-x 0 / dx 0) ht0_pos.le hlt, socStepPoly_neg_div_le_zero x dx hdx0.ne]
    refine ⟨fun τ _ hτα ↦ ?_, fun τ _ hτα ↦ ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · have h2 := mul_le_mul_of_nonpos_right (hτα.trans hα_le) hdx0.le
      rw [div_mul_cancel₀ _ hdx0.ne] at h2; linarith
    · have h2 := mul_lt_mul_of_neg_right (hτα.trans_le hα_le) hdx0
      rw [div_mul_cancel₀ _ hdx0.ne] at h2; linarith

private lemma step_cone_of_poly {x dx : Fin (n + 1) → ℝ} {α : ℝ}
    (hx : x ∈ lorentzConeInterior n) (hzero : socStepPoly x dx α = 0)
    (hpos : ∀ s, 0 ≤ s → s < α → 0 < socStepPoly x dx s) :
    (∀ τ, 0 ≤ τ → τ ≤ α → x + τ • dx ∈ lorentzCone n) ∧
    (∀ τ, 0 ≤ τ → τ < α → x + τ • dx ∈ lorentzConeInterior n) := by
  obtain ⟨hhead_le, hhead_lt⟩ := head_pos_of_stepPoly_pos_lt hx hpos
  refine ⟨fun τ hτ hτα ↦ mem_lorentzCone_iff_lorentzQuadForm.mpr ⟨hhead_le τ hτ hτα, ?_⟩,
    fun τ hτ hτα ↦ mem_lorentzConeInterior_iff_lorentzQuadForm.mpr
      ⟨hhead_lt τ hτ hτα, hpos τ hτ hτα⟩⟩
  rcases eq_or_lt_of_le hτα with rfl | hlt
  · exact hzero.ge
  · exact (hpos τ hτ hlt).le

private lemma socStepPoly_factor {x dx : Fin (n + 1) → ℝ}
    (ha : socStepA dx ≠ 0) (hd : 0 ≤ socStepDisc x dx) (s : ℝ) :
    socStepPoly x dx s = socStepA dx * (s - socStepRootQuad x dx) *
      (s - (-socStepB x dx + Real.sqrt (socStepDisc x dx)) / socStepA dx) := by
  rw [socStepPoly_eq, socStepRootQuad_def]
  have hsq : Real.sqrt (socStepDisc x dx) ^ 2 = socStepB x dx ^ 2 - socStepA dx * socStepC x :=
    Real.sq_sqrt hd
  field_simp [ha]; nlinarith [hsq]

/-- Finite step-to-boundary characterization (case `a < 0`): `α* = (-b - √d) / a`. -/
theorem socStepRootQuad_of_neg {x dx : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (ha : socStepA dx < 0) :
    let α := socStepRootQuad x dx
    0 < α ∧ socStepPoly x dx α = 0 ∧ (∀ s, 0 ≤ s → s < α → 0 < socStepPoly x dx s) ∧
      (∀ τ, 0 ≤ τ → τ ≤ α → x + τ • dx ∈ lorentzCone n) ∧
      (∀ τ, 0 ≤ τ → τ < α → x + τ • dx ∈ lorentzConeInterior n) ∧
      (∀ τ, α < τ → x + τ • dx ∉ lorentzCone n) := by
  intro α; set b := socStepB x dx; set d := socStepDisc x dx
  have hc : 0 < socStepC x := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).2
  have hd_gt : b ^ 2 < d := by change b ^ 2 < b ^ 2 - socStepA dx * socStepC x; nlinarith
  have hd_nn : 0 ≤ d := (sq_nonneg b).trans hd_gt.le
  have hrt_gt : |b| < Real.sqrt d := by
    rw [← sq_lt_sq₀ (abs_nonneg b) (Real.sqrt_nonneg d), sq_abs, Real.sq_sqrt hd_nn]; exact hd_gt
  have hr2 : (-b + Real.sqrt d) / socStepA dx < 0 :=
    div_neg_of_pos_of_neg (by linarith [le_abs_self b]) ha
  have hzero : socStepPoly x dx α = 0 := by
    rw [socStepPoly_factor ha.ne hd_nn, sub_self, mul_zero, zero_mul]
  have hpos : ∀ s, 0 ≤ s → s < α → 0 < socStepPoly x dx s := fun s hs hlt ↦ by
    rw [socStepPoly_factor ha.ne hd_nn]
    exact mul_pos (mul_pos_of_neg_of_neg ha (sub_neg.mpr hlt))
      (show 0 < s - (-b + Real.sqrt d) / socStepA dx by linarith)
  obtain ⟨hcone, hint⟩ := step_cone_of_poly hx hzero hpos
  have hα : 0 < α := div_pos_of_neg_of_neg (by linarith [neg_le_abs b]) ha
  refine ⟨hα, hzero, hpos, hcone, hint, fun τ hτα hmem ↦ ?_⟩
  have hq : 0 ≤ socStepPoly x dx τ := (mem_lorentzCone_iff_lorentzQuadForm.mp hmem).2
  rw [socStepPoly_factor ha.ne hd_nn] at hq
  linarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha (sub_pos.mpr hτα))
    (show 0 < τ - (-b + Real.sqrt d) / socStepA dx by linarith)]

/-- Finite step-to-boundary characterization (case `a = 0 ∧ b < 0`): `α* = -c / (2 b)`. -/
theorem socStepRootLin_of_zero_neg {x dx : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (ha : socStepA dx = 0) (hb : socStepB x dx < 0) :
    let α := socStepRootLin x dx
    0 < α ∧ socStepPoly x dx α = 0 ∧ (∀ s, 0 ≤ s → s < α → 0 < socStepPoly x dx s) ∧
      (∀ τ, 0 ≤ τ → τ ≤ α → x + τ • dx ∈ lorentzCone n) ∧
      (∀ τ, 0 ≤ τ → τ < α → x + τ • dx ∈ lorentzConeInterior n) ∧
      (∀ τ, α < τ → x + τ • dx ∉ lorentzCone n) := by
  intro α
  have hc : 0 < socStepC x := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).2
  have hlin : ∀ s : ℝ, socStepPoly x dx s = 2 * socStepB x dx * (s - α) := fun s ↦ by
    rw [socStepPoly_eq, ha, zero_mul, zero_add]
    change 2 * socStepB x dx * s + socStepC x =
      2 * socStepB x dx * (s - -socStepC x / (2 * socStepB x dx))
    field_simp [hb.ne]; ring
  have hzero : socStepPoly x dx α = 0 := by rw [hlin, sub_self, mul_zero]
  have hpos : ∀ s, 0 ≤ s → s < α → 0 < socStepPoly x dx s := fun s _ hlt ↦ by
    rw [hlin]; exact mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hlt)
  obtain ⟨hcone, hint⟩ := step_cone_of_poly hx hzero hpos
  refine ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), hzero, hpos, hcone, hint,
    fun τ hτα hmem ↦ ?_⟩
  have hq : 0 ≤ socStepPoly x dx τ := (mem_lorentzCone_iff_lorentzQuadForm.mp hmem).2
  rw [hlin] at hq
  linarith [mul_neg_of_neg_of_pos (show 2 * socStepB x dx < 0 by linarith) (sub_pos.mpr hτα)]

/-- Finite step-to-boundary characterization (case `a > 0 ∧ b < 0 ∧ d ≥ 0`):
`α* = (-b - √d) / a`. -/
theorem socStepRootQuad_of_pos_neg_nonneg {x dx : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n) (ha : 0 < socStepA dx)
    (hb : socStepB x dx < 0) (hd : 0 ≤ socStepDisc x dx) :
    let α := socStepRootQuad x dx
    0 < α ∧ socStepPoly x dx α = 0 ∧ (∀ s, 0 ≤ s → s < α → 0 < socStepPoly x dx s) ∧
      (∀ τ, 0 ≤ τ → τ ≤ α → x + τ • dx ∈ lorentzCone n) ∧
      (∀ τ, 0 ≤ τ → τ < α → x + τ • dx ∈ lorentzConeInterior n) ∧
      (∀ τ, α < τ → x + τ • dx ∉ lorentzCone n) := by
  intro α; set a := socStepA dx; set b := socStepB x dx; set d := socStepDisc x dx
  set α₂ : ℝ := (-b + Real.sqrt d) / a
  have hc : 0 < socStepC x := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).2
  have hrt_lt : Real.sqrt d < -b := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg d) (by linarith), Real.sq_sqrt hd]
    change b ^ 2 - a * socStepC x < (-b) ^ 2; nlinarith
  have hα_le_α₂ : α ≤ α₂ := div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg d]) ha.le
  have hzero : socStepPoly x dx α = 0 := by
    rw [socStepPoly_factor ha.ne' hd, sub_self, mul_zero, zero_mul]
  have hpos : ∀ s, 0 ≤ s → s < α → 0 < socStepPoly x dx s := fun s _ hlt ↦ by
    rw [socStepPoly_factor ha.ne' hd]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha (sub_neg.mpr hlt))
      (show s - α₂ < 0 by linarith)
  obtain ⟨hcone, hint⟩ := step_cone_of_poly hx hzero hpos
  have hdx0_neg : dx 0 < 0 := by
    by_contra hge; push Not at hge
    have hdx_pos : 0 < dx 0 := (lt_of_le_of_ne hge) fun h0 ↦ by
      have hq : socStepA dx ≤ 0 := by
        rw [socStepA_def, lorentzQuadForm_eq_head_sq_sub_norm_sq, ← h0]
        nlinarith [sq_nonneg ‖WithLp.toLp 2 (socTail dx)‖]
      linarith
    have hb_pos : 0 < b := lorentzBilinear_pos_of_mem_lorentzConeInterior hx
      (mem_lorentzConeInterior_iff_lorentzQuadForm.mpr ⟨hdx_pos, ha⟩)
    linarith
  have ht0_le_α₂ : -x 0 / dx 0 ≤ α₂ := by
    by_contra hgt; push Not at hgt
    have hval := socStepPoly_neg_div_le_zero x dx hdx0_neg.ne
    rw [socStepPoly_factor ha.ne' hd] at hval
    linarith [mul_pos (mul_pos ha (show 0 < -x 0 / dx 0 - α by linarith)) (sub_pos.mpr hgt)]
  refine ⟨div_pos (by linarith) ha, hzero, hpos, hcone, hint, fun τ hτα hmem ↦ ?_⟩
  obtain ⟨hhead, hq⟩ := mem_lorentzCone_iff_lorentzQuadForm.mp hmem
  change 0 ≤ socStepPoly x dx τ at hq
  by_cases hlt₂ : τ < α₂
  · rw [socStepPoly_factor ha.ne' hd] at hq
    linarith [mul_neg_of_pos_of_neg (mul_pos ha (sub_pos.mpr hτα)) (sub_neg.mpr hlt₂)]
  · push Not at hlt₂
    have hτ_le_t0 : τ ≤ -x 0 / dx 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hhead
      rw [le_div_iff_of_neg hdx0_neg]; linarith
    have ht0_eq : -x 0 / dx 0 = α₂ := le_antisymm ht0_le_α₂ (hlt₂.trans hτ_le_t0)
    have hτ_eq : τ = -x 0 / dx 0 := le_antisymm hτ_le_t0 (ht0_eq.symm ▸ hlt₂)
    have hhead0 : (x + (-x 0 / dx 0) • dx) 0 = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [div_mul_cancel₀ _ hdx0_neg.ne]; ring
    have hq0 : lorentzQuadForm (x + (-x 0 / dx 0) • dx) = 0 := by
      change socStepPoly x dx (-x 0 / dx 0) = 0
      rw [socStepPoly_factor ha.ne' hd, ht0_eq, sub_self, mul_zero]
    rw [lorentzQuadForm_eq_head_sq_sub_norm_sq, hhead0, zero_pow two_ne_zero, zero_sub,
      neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hq0
    have hsum0 : x + (-x 0 / dx 0) • dx = 0 := by
      ext i; refine Fin.cases hhead0 (fun i' ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i')
        hq0) i
    have hdx_smul : dx = (dx 0 / x 0) • x := by
      have hx0_ne := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).1.ne'
      have h2 := congrArg (fun v : Fin (n + 1) → ℝ ↦ (-dx 0 / x 0) • v)
        (eq_neg_of_add_eq_zero_right hsum0)
      simp only [smul_smul, smul_neg] at h2
      rw [show (-dx 0 / x 0) * (-x 0 / dx 0) = 1 by field_simp [hx0_ne, hdx0_neg.ne],
        one_smul] at h2
      simpa [neg_div, neg_smul, neg_neg] using h2
    have hd0 : d = 0 := by
      change socStepB x dx ^ 2 - socStepA dx * socStepC x = 0
      rw [socStepB_def, socStepA_def, socStepC_def, hdx_smul, lorentzBilinear_smul_right,
        lorentzQuadForm_smul, ← lorentzQuadForm_def]; ring
    have hα_eq : α = α₂ := by
      change (-b - Real.sqrt d) / a = (-b + Real.sqrt d) / a
      rw [hd0, Real.sqrt_zero, sub_zero, add_zero]
    linarith

/-- Unbounded step-to-boundary characterization: when none of the three finite-root conditions
hold, the entire ray `x + α • dx` (`α ≥ 0`) remains in `ProperCone.lorentzConeInterior n`. -/
theorem add_smul_mem_lorentzConeInterior_of_no_pos_root {x dx : Fin (n + 1) → ℝ}
    (hx : x ∈ lorentzConeInterior n)
    (h1 : ¬ socStepA dx < 0)
    (h2 : ¬ (socStepA dx = 0 ∧ socStepB x dx < 0))
    (h3 : ¬ (0 < socStepA dx ∧ socStepB x dx < 0 ∧ 0 ≤ socStepDisc x dx)) :
    ∀ α : ℝ, 0 ≤ α → x + α • dx ∈ lorentzConeInterior n := by
  have hc : 0 < socStepC x := (mem_lorentzConeInterior_iff_lorentzQuadForm.mp hx).2
  have hpoly_pos : ∀ s : ℝ, 0 ≤ s → 0 < socStepPoly x dx s := fun s hs ↦ by
    rw [socStepPoly_eq]
    rcases eq_or_lt_of_le (not_lt.mp h1) with ha0 | ha_pos
    · have hb_nn : 0 ≤ socStepB x dx := by by_contra hb; exact h2 ⟨ha0.symm, not_le.mp hb⟩
      rw [← ha0]; nlinarith
    · by_cases hb : 0 ≤ socStepB x dx
      · nlinarith [sq_nonneg s]
      · push Not at hb
        have hd_neg : socStepDisc x dx < 0 := by
          by_contra hd; exact h3 ⟨ha_pos, hb, not_lt.mp hd⟩
        have hcomp : socStepA dx * (socStepA dx * s ^ 2 + 2 * socStepB x dx * s + socStepC x) =
            (socStepA dx * s + socStepB x dx) ^ 2 - socStepDisc x dx := by
          rw [socStepDisc_def]; ring
        exact pos_of_mul_pos_right
          (by rw [hcomp]; nlinarith [sq_nonneg (socStepA dx * s + socStepB x dx)]) ha_pos.le
  intro α hα
  obtain ⟨_, hhead_lt⟩ := head_pos_of_stepPoly_pos_lt hx (α := α + 1) (fun s hs _ ↦ hpoly_pos s hs)
  exact mem_lorentzConeInterior_iff_lorentzQuadForm.mpr
    ⟨hhead_lt α hα (by linarith), hpoly_pos α hα⟩

end StepToBoundary

/-! ### 7. Nontrivial concrete witnesses on `Fin 2` and `Fin 3` -/

/-- Nontrivial interior witness in `ProperCone.lorentzConeInterior 1` on `Fin 2 → ℝ`. -/
theorem exists_mem_lorentzConeInterior_fin_two : ∃ x : Fin 2 → ℝ, x ∈ lorentzConeInterior 1 := by
  refine ⟨![2, 1], ?_⟩
  rw [mem_lorentzConeInterior_iff_lorentzQuadForm, lorentzQuadForm_eq]; simp [dotProduct]

/-- Nontrivial boundary witness in `ProperCone.lorentzCone 1 \ ProperCone.lorentzConeInterior 1`
on `Fin 2 → ℝ`. -/
theorem exists_mem_lorentzCone_not_interior_fin_two :
    ∃ x : Fin 2 → ℝ, x ∈ lorentzCone 1 ∧ x ∉ lorentzConeInterior 1 := by
  refine ⟨![1, 1], ?_, ?_⟩
  · rw [mem_lorentzCone_iff_lorentzQuadForm, lorentzQuadForm_eq]; simp [dotProduct]
  · rw [mem_lorentzConeInterior_iff_lorentzQuadForm, lorentzQuadForm_eq]; simp [dotProduct]

/-- Nontrivial exterior witness outside `ProperCone.lorentzCone 1` on `Fin 2 → ℝ`. -/
theorem exists_not_mem_lorentzCone_fin_two : ∃ x : Fin 2 → ℝ, x ∉ lorentzCone 1 := by
  refine ⟨![1, 2], ?_⟩
  rw [mem_lorentzCone_iff_lorentzQuadForm, lorentzQuadForm_eq]; simp [dotProduct]; norm_num

/-- Nontrivial interior witness in `ProperCone.lorentzConeInterior 2` on `Fin 3 → ℝ`. -/
theorem exists_mem_lorentzConeInterior_fin_three : ∃ x : Fin 3 → ℝ, x ∈ lorentzConeInterior 2 := by
  refine ⟨![5, 3, 2], ?_⟩
  rw [mem_lorentzConeInterior_iff_lorentzQuadForm, lorentzQuadForm_eq]
  simp [dotProduct, Fin.sum_univ_two]; norm_num

/-- Nontrivial exterior witness outside `ProperCone.lorentzCone 2` on `Fin 3 → ℝ`. -/
theorem exists_not_mem_lorentzCone_fin_three : ∃ x : Fin 3 → ℝ, x ∉ lorentzCone 2 := by
  refine ⟨![2, 3, 4], ?_⟩
  rw [mem_lorentzCone_iff_lorentzQuadForm, lorentzQuadForm_eq]
  simp [dotProduct, Fin.sum_univ_two]; norm_num

end ProperCone
