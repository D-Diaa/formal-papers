module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.ModelReduction.Dmd
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Dynamic Mode Decomposition: Snapshot Ensembles, SVD-Reduced Modes, and Sub-Frame Compression

Reusable model-order reduction infrastructure extending
`PaperLib.NumericalAnalysis.ModelReduction.Dmd` under standard Lean axioms over `𝕜 ∈ {ℝ, ℂ}`
(`[RCLike 𝕜]`):
1. **Coordinate snapshot matrices & equilibrium subtraction**:
   `PaperLib.ReducedOrder.dmdLeftSnapshots`, `PaperLib.ReducedOrder.dmdRightSnapshots`,
   `PaperLib.ReducedOrder.dmdRightSnapshots_eq_mul_dmdLeftSnapshots_iff`, and
   `PaperLib.ReducedOrder.dmdEquilibriumSub`.
2. **Minimum-norm uniqueness for `dmdBestFitOperator`**: Pythagorean splitting
   `‖B‖_F^2 = ‖dmdBestFitOperator Y X‖_F^2 + ‖B - dmdBestFitOperator Y X‖_F^2` and
   `PaperLib.ReducedOrder.existsUnique_dmdBestFitOperator_frobenius_min_norm`.
3. **SVD-reduced operator, Tu–Rowley exact vs. Schmid projected modes, and sub-frame compression**:
   `PaperLib.Matrix.truncDmdOperator`, `PaperLib.Matrix.exactDmdMode`,
   `PaperLib.Matrix.projectedDmdMode`, `PaperLib.Matrix.reducedDmdOperator`, bridges to
   `PaperLib.ReducedOrder.dmdLowRankOperator` / `PaperLib.ReducedOrder.exactDmdMode` /
   `PaperLib.ReducedOrder.dmdProjectedOperator`, compact-SVD Moore–Penrose pseudoinverse
   `PaperLib.Matrix.pinv_mul_diagonal_mul_conjTranspose`, sub-frame compression ($k \le r$),
   Tu–Rowley eigenpair & orthogonal projection theorems, and the `Fin 3 × Fin 2` complex
   separation witness `PaperLib.Matrix.exists_exactDmdMode_ne_projectedDmdMode_fin_three_two`.

## Main declarations

- `PaperLib.ReducedOrder.dmdLeftSnapshots`, `PaperLib.ReducedOrder.dmdRightSnapshots`,
  `PaperLib.ReducedOrder.dmdRightSnapshots_eq_mul_dmdLeftSnapshots_iff`,
  `PaperLib.ReducedOrder.dmdEquilibriumSub`,
  `PaperLib.ReducedOrder.dmdEquilibriumSub_self_eq_zero`,
  `PaperLib.ReducedOrder.mul_eq_dmdBestFitOperator_and_frobenius_norm_le_iff`,
  `PaperLib.ReducedOrder.existsUnique_dmdBestFitOperator_frobenius_min_norm`.
- `PaperLib.Matrix.truncDmdOperator`, `PaperLib.Matrix.exactDmdMode`,
  `PaperLib.Matrix.projectedDmdMode`, `PaperLib.Matrix.reducedDmdOperator`,
  `PaperLib.Matrix.pinv_mul_diagonal_mul_conjTranspose`,
  `PaperLib.Matrix.dmdBestFitOperator_mul_diagonal_mul_conjTranspose`,
  `PaperLib.Matrix.conjTranspose_submatrix_castLE_mul_self`,
  `PaperLib.Matrix.pinv_mul_diagonal_mul_conjTranspose_mul_submatrix`,
  `PaperLib.Matrix.conjTranspose_submatrix_mul_dmdBestFitOperator_mul_submatrix`,
  `PaperLib.Matrix.conjTranspose_mulVec_exactDmdMode`, `PaperLib.Matrix.exactDmdMode_ne_zero`,
  `PaperLib.Matrix.exactDmdMode_mem_range_mulVecLin`,
  `PaperLib.Matrix.truncDmdOperator_mulVec_exactDmdMode`,
  `PaperLib.Matrix.dmdBestFitOperator_mulVec_exactDmdMode`,
  `PaperLib.Matrix.mul_conjTranspose_mulVec_exactDmdMode`,
  `PaperLib.Matrix.projectedDmdMode_mem_range_mulVecLin`,
  `PaperLib.Matrix.exactDmdMode_eq_projectedDmdMode_iff_mem_range`,
  `PaperLib.Matrix.mul_reducedDmdOperator_mul_conjTranspose_mulVec_projectedDmdMode`,
  `PaperLib.Matrix.proj_truncDmdOperator_mulVec_projectedDmdMode`,
  `PaperLib.Matrix.exists_exactDmdMode_ne_projectedDmdMode_fin_three_two`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

/-! ### 1. Shifted Snapshot Ensembles, Equilibrium Subtraction, and Uniqueness -/

namespace PaperLib.ReducedOrder

section ShiftedSnapshots

variable {ι 𝕜 : Type*} {m : ℕ}

/-- Left-shifted DMD snapshot matrix `X ∈ M_{ι × m}(𝕜)` of an ordered sequence
`a : Fin (m + 1) → ι → 𝕜`, whose `j`-th column is `a j.castSucc`. -/
def dmdLeftSnapshots (a : Fin (m + 1) → ι → 𝕜) : Matrix ι (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ a j.castSucc i

theorem dmdLeftSnapshots_def (a : Fin (m + 1) → ι → 𝕜) :
    dmdLeftSnapshots a = Matrix.of fun i j ↦ a j.castSucc i := by rfl

@[simp, grind =] theorem dmdLeftSnapshots_apply (a : Fin (m + 1) → ι → 𝕜) (i : ι) (j : Fin m) :
    dmdLeftSnapshots a i j = a j.castSucc i := by rfl

/-- Column `j` of `dmdLeftSnapshots a` equals `a j.castSucc`. -/
@[simp, grind =] theorem col_dmdLeftSnapshots (a : Fin (m + 1) → ι → 𝕜) (j : Fin m) :
    (dmdLeftSnapshots a).col j = a j.castSucc := by rfl

/-- Right-shifted DMD snapshot matrix `Xhat ∈ M_{ι × m}(𝕜)` of an ordered sequence
`a : Fin (m + 1) → ι → 𝕜`, whose `j`-th column is `a j.succ`. -/
def dmdRightSnapshots (a : Fin (m + 1) → ι → 𝕜) : Matrix ι (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ a j.succ i

theorem dmdRightSnapshots_def (a : Fin (m + 1) → ι → 𝕜) :
    dmdRightSnapshots a = Matrix.of fun i j ↦ a j.succ i := by rfl

@[simp, grind =] theorem dmdRightSnapshots_apply (a : Fin (m + 1) → ι → 𝕜) (i : ι) (j : Fin m) :
    dmdRightSnapshots a i j = a j.succ i := by rfl

/-- Column `j` of `dmdRightSnapshots a` equals `a j.succ`. -/
@[simp, grind =] theorem col_dmdRightSnapshots (a : Fin (m + 1) → ι → 𝕜) (j : Fin m) :
    (dmdRightSnapshots a).col j = a j.succ := by rfl

@[simp, grind =] theorem dmdLeftSnapshots_zero [Zero 𝕜] :
    dmdLeftSnapshots (0 : Fin (m + 1) → ι → 𝕜) = 0 := by ext; rfl

@[simp, grind =] theorem dmdRightSnapshots_zero [Zero 𝕜] :
    dmdRightSnapshots (0 : Fin (m + 1) → ι → 𝕜) = 0 := by ext; rfl

@[simp, grind =] theorem dmdLeftSnapshots_add [Add 𝕜] (a b : Fin (m + 1) → ι → 𝕜) :
    dmdLeftSnapshots (a + b) = dmdLeftSnapshots a + dmdLeftSnapshots b := by ext; rfl

@[simp, grind =] theorem dmdRightSnapshots_add [Add 𝕜] (a b : Fin (m + 1) → ι → 𝕜) :
    dmdRightSnapshots (a + b) = dmdRightSnapshots a + dmdRightSnapshots b := by ext; rfl

@[simp, grind =] theorem dmdLeftSnapshots_sub [Sub 𝕜] (a b : Fin (m + 1) → ι → 𝕜) :
    dmdLeftSnapshots (a - b) = dmdLeftSnapshots a - dmdLeftSnapshots b := by ext; rfl

@[simp, grind =] theorem dmdRightSnapshots_sub [Sub 𝕜] (a b : Fin (m + 1) → ι → 𝕜) :
    dmdRightSnapshots (a - b) = dmdRightSnapshots a - dmdRightSnapshots b := by ext; rfl

@[simp, grind =] theorem dmdLeftSnapshots_smul {R : Type*} [SMul R 𝕜] (c : R)
    (a : Fin (m + 1) → ι → 𝕜) : dmdLeftSnapshots (c • a) = c • dmdLeftSnapshots a := by ext; rfl

@[simp, grind =] theorem dmdRightSnapshots_smul {R : Type*} [SMul R 𝕜] (c : R)
    (a : Fin (m + 1) → ι → 𝕜) : dmdRightSnapshots (c • a) = c • dmdRightSnapshots a := by ext; rfl

/-- Action of `dmdLeftSnapshots a` on standard basis vector `Pi.single j 1`. -/
@[grind =] theorem dmdLeftSnapshots_mulVec_single [NonAssocSemiring 𝕜]
    (a : Fin (m + 1) → ι → 𝕜) (j : Fin m) :
    (dmdLeftSnapshots a).mulVec (Pi.single j 1) = a j.castSucc := by ext; simp

/-- Action of `dmdRightSnapshots a` on standard basis vector `Pi.single j 1`. -/
@[grind =] theorem dmdRightSnapshots_mulVec_single [NonAssocSemiring 𝕜]
    (a : Fin (m + 1) → ι → 𝕜) (j : Fin m) :
    (dmdRightSnapshots a).mulVec (Pi.single j 1) = a j.succ := by ext; simp

/-- The shifted snapshot matrices satisfy `dmdRightSnapshots a = B * dmdLeftSnapshots a` if and
only if every consecutive snapshot pair obeys `a j.succ = B.mulVec (a j.castSucc)`. -/
theorem dmdRightSnapshots_eq_mul_dmdLeftSnapshots_iff [NonAssocSemiring 𝕜] [Fintype ι]
    (a : Fin (m + 1) → ι → 𝕜) (B : Matrix ι ι 𝕜) :
    dmdRightSnapshots a = B * dmdLeftSnapshots a ↔
      ∀ j : Fin m, a j.succ = B.mulVec (a j.castSucc) := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · ext i; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h i) j
  · ext i j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (h j) i

end ShiftedSnapshots

section EquilibriumSub

variable {τ ι 𝕜 : Type*}

/-- Equilibrium-subtracted (base-state-centered) trajectory `t ↦ a t - a_b`. -/
def dmdEquilibriumSub [Sub 𝕜] (a : τ → ι → 𝕜) (a_b : ι → 𝕜) (t : τ) : ι → 𝕜 := a t - a_b

theorem dmdEquilibriumSub_def [Sub 𝕜] (a : τ → ι → 𝕜) (a_b : ι → 𝕜) (t : τ) :
    dmdEquilibriumSub a a_b t = a t - a_b := by rfl

@[simp, grind =] theorem dmdEquilibriumSub_apply [Sub 𝕜] (a : τ → ι → 𝕜) (a_b : ι → 𝕜) (t : τ)
    (i : ι) : dmdEquilibriumSub a a_b t i = a t i - a_b i := by rfl

/-- Subtracting a trajectory's own value `a t₀` at `t₀` vanishes identically at `t₀`. -/
@[simp, grind =] theorem dmdEquilibriumSub_self_eq_zero [AddGroup 𝕜] (a : τ → ι → 𝕜) (t₀ : τ) :
    dmdEquilibriumSub a (a t₀) t₀ = 0 := by exact sub_self (a t₀)

@[simp, grind =] theorem dmdEquilibriumSub_zero [AddGroup 𝕜] (a : τ → ι → 𝕜) (t : τ) :
    dmdEquilibriumSub a 0 t = a t := by exact sub_zero (a t)

@[simp, grind =] theorem add_dmdEquilibriumSub [AddCommGroup 𝕜] (a : τ → ι → 𝕜) (a_b : ι → 𝕜)
    (t : τ) : a_b + dmdEquilibriumSub a a_b t = a t := by exact add_sub_cancel a_b (a t)

end EquilibriumSub

section BestFitUniqueness

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype k] [Fintype m] [Fintype n]

/-- `B : Matrix m n 𝕜` attains the minimum Frobenius residual `‖Y - dmdBestFitOperator Y X * X‖`
if and only if `B * X = dmdBestFitOperator Y X * X`. -/
theorem frobenius_norm_sub_mul_eq_dmdBestFitOperator_iff (Y : Matrix m k 𝕜) (X : Matrix n k 𝕜)
    (B : Matrix m n 𝕜) :
    ‖Y - B * X‖ = ‖Y - dmdBestFitOperator Y X * X‖ ↔ B * X = dmdBestFitOperator Y X * X := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := frobenius_norm_sub_mul_sq_eq Y X B
  rw [h] at hsq
  have hzero : ‖(dmdBestFitOperator Y X - B) * X‖ = 0 :=
    norm_eq_zero.mpr <| norm_eq_zero.mp <| sq_eq_zero_iff.mp (by linarith)
  rw [Matrix.sub_mul, norm_eq_zero, sub_eq_zero] at hzero
  exact hzero.symm

/-- `B : Matrix m n 𝕜` minimizes `‖Y - C * X‖` over all `C : Matrix m n 𝕜` if and only if
`B * X = dmdBestFitOperator Y X * X`. -/
theorem forall_frobenius_norm_sub_mul_le_dmdBestFitOperator_iff (Y : Matrix m k 𝕜)
    (X : Matrix n k 𝕜) (B : Matrix m n 𝕜) :
    (∀ C : Matrix m n 𝕜, ‖Y - B * X‖ ≤ ‖Y - C * X‖) ↔ B * X = dmdBestFitOperator Y X * X :=
  ⟨fun h ↦ (frobenius_norm_sub_mul_eq_dmdBestFitOperator_iff Y X B).mp
    (le_antisymm (h (dmdBestFitOperator Y X)) (frobenius_norm_dmdBestFitOperator_sub_mul_le Y X B)),
    fun h C ↦ h ▸ frobenius_norm_dmdBestFitOperator_sub_mul_le Y X C⟩

/-- If `B * X = dmdBestFitOperator Y X * X`, then `dmdBestFitOperator Y X` is
Frobenius-orthogonal to `B - dmdBestFitOperator Y X`. -/
theorem frobenius_inner_dmdBestFitOperator_sub_of_mul_eq {Y : Matrix m k 𝕜} {X : Matrix n k 𝕜}
    {B : Matrix m n 𝕜} (hBX : B * X = dmdBestFitOperator Y X * X) :
    ⟪dmdBestFitOperator Y X, B - dmdBestFitOperator Y X⟫_𝕜 = 0 := by
  set A := dmdBestFitOperator Y X
  have hAX : A * (X * X.pinv) = A := by
    calc A * (X * X.pinv)
        = Y * (X.pinv * X * X.pinv) := by
            simp only [A, dmdBestFitOperator_def, Matrix.mul_assoc]
      _ = A := by rw [Matrix.pinv_mul_self_mul_pinv, ← dmdBestFitOperator_def]
  have hAh : Aᴴ = X * X.pinv * Aᴴ := by
    calc Aᴴ = (A * (X * X.pinv))ᴴ := congrArg Matrix.conjTranspose hAX.symm
      _ = (X * X.pinv)ᴴ * Aᴴ := Matrix.conjTranspose_mul A (X * X.pinv)
      _ = X * X.pinv * Aᴴ := by rw [(Matrix.isHermitian_mul_pinv X).eq]
  have hEX : (B - A) * X = 0 := by rw [Matrix.sub_mul, hBX, sub_self]
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hAh]
  calc (X * X.pinv * Aᴴ * (B - A)).trace
      = (X * (X.pinv * Aᴴ * (B - A))).trace := by simp only [Matrix.mul_assoc]
    _ = (X.pinv * Aᴴ * (B - A) * X).trace := Matrix.trace_mul_comm X _
    _ = (X.pinv * Aᴴ * ((B - A) * X)).trace := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hEX, Matrix.mul_zero, Matrix.trace_zero]

/-- **Pythagorean minimum-Frobenius-norm decomposition**: every Frobenius least-squares minimizer
`B` (`B * X = dmdBestFitOperator Y X * X`) satisfies
`‖B‖ ^ 2 = ‖dmdBestFitOperator Y X‖ ^ 2 + ‖B - dmdBestFitOperator Y X‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_dmdBestFitOperator_add_sub_sq {Y : Matrix m k 𝕜} {X : Matrix n k 𝕜}
    {B : Matrix m n 𝕜} (hBX : B * X = dmdBestFitOperator Y X * X) :
    ‖B‖ ^ 2 = ‖dmdBestFitOperator Y X‖ ^ 2 + ‖B - dmdBestFitOperator Y X‖ ^ 2 := by
  conv_lhs => rw [(add_sub_cancel (dmdBestFitOperator Y X) B).symm]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _
    (frobenius_inner_dmdBestFitOperator_sub_of_mul_eq hBX), ← sq, ← sq]

/-- **Minimum-Frobenius-norm uniqueness characterization of `dmdBestFitOperator`**:
`(B * X = dmdBestFitOperator Y X * X ∧ ‖B‖ ≤ ‖dmdBestFitOperator Y X‖) ↔
B = dmdBestFitOperator Y X`. -/
theorem mul_eq_dmdBestFitOperator_and_frobenius_norm_le_iff (Y : Matrix m k 𝕜) (X : Matrix n k 𝕜)
    (B : Matrix m n 𝕜) :
    (B * X = dmdBestFitOperator Y X * X ∧ ‖B‖ ≤ ‖dmdBestFitOperator Y X‖) ↔
      B = dmdBestFitOperator Y X := by
  refine ⟨fun ⟨hBX, hle⟩ ↦ ?_, fun h ↦ ⟨h ▸ rfl, h ▸ le_rfl⟩⟩
  have hsq := frobenius_norm_sq_eq_dmdBestFitOperator_add_sub_sq hBX
  have hle_sq : ‖B‖ ^ 2 ≤ ‖dmdBestFitOperator Y X‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsub0 : ‖B - dmdBestFitOperator Y X‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))

/-- `PaperLib.ReducedOrder.dmdBestFitOperator Y X` is the unique Frobenius least-squares minimizer
of minimum Frobenius norm. -/
theorem existsUnique_dmdBestFitOperator_frobenius_min_norm (Y : Matrix m k 𝕜) (X : Matrix n k 𝕜) :
    ∃! A : Matrix m n 𝕜,
      (∀ C : Matrix m n 𝕜, ‖Y - A * X‖ ≤ ‖Y - C * X‖) ∧
        ∀ B : Matrix m n 𝕜, (∀ C : Matrix m n 𝕜, ‖Y - B * X‖ ≤ ‖Y - C * X‖) → ‖A‖ ≤ ‖B‖ := by
  refine ⟨dmdBestFitOperator Y X,
    ⟨frobenius_norm_dmdBestFitOperator_sub_mul_le Y X, fun B hB ↦
      (frobenius_norm_dmdBestFitOperator_le_of_eq Y X
        (le_antisymm (hB (dmdBestFitOperator Y X))
          (frobenius_norm_dmdBestFitOperator_sub_mul_le Y X B))).2⟩,
    fun B ⟨hBmin, hBnorm⟩ ↦ ?_⟩
  exact (mul_eq_dmdBestFitOperator_and_frobenius_norm_le_iff Y X B).mp
    ⟨(forall_frobenius_norm_sub_mul_le_dmdBestFitOperator_iff Y X B).mp hBmin,
      hBnorm (dmdBestFitOperator Y X) (frobenius_norm_dmdBestFitOperator_sub_mul_le Y X)⟩

end BestFitUniqueness

end PaperLib.ReducedOrder

/-! ### 2. SVD-Reduced DMD Operator, Tu–Rowley Exact vs. Projected Modes, and Sub-Frames -/

namespace PaperLib.Matrix

open _root_.Matrix

section TruncAndExactMode

variable {𝕜 ι μ κ : Type*} [RCLike 𝕜] [Fintype μ] [Fintype κ] [DecidableEq κ]

/-- The truncated (compact-SVD) full-state DMD operator
`Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Uᴴ : Matrix ι ι 𝕜`. -/
noncomputable def truncDmdOperator (U : Matrix ι κ 𝕜) (V : Matrix μ κ 𝕜) (σ : κ → 𝕜)
    (Xhat : Matrix ι μ 𝕜) : Matrix ι ι 𝕜 :=
  Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Uᴴ

theorem truncDmdOperator_def (U : Matrix ι κ 𝕜) (V : Matrix μ κ 𝕜) (σ : κ → 𝕜)
    (Xhat : Matrix ι μ 𝕜) :
    truncDmdOperator U V σ Xhat = Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Uᴴ := by rfl

theorem truncDmdOperator_eq_dmdLowRankOperator (U : Matrix ι κ 𝕜) (V : Matrix μ κ 𝕜) (σ : κ → 𝕜)
    (Xhat : Matrix ι μ 𝕜) :
    truncDmdOperator U V σ Xhat =
      PaperLib.ReducedOrder.dmdLowRankOperator Xhat V (Matrix.diagonal fun i ↦ (σ i)⁻¹) U := by
  rw [truncDmdOperator_def, PaperLib.ReducedOrder.dmdLowRankOperator_def]

@[simp, grind =] theorem truncDmdOperator_zero_Xhat (U : Matrix ι κ 𝕜) (V : Matrix μ κ 𝕜)
    (σ : κ → 𝕜) : truncDmdOperator U V σ (0 : Matrix ι μ 𝕜) = 0 := by simp [truncDmdOperator_def]

/-- The Tu–Rowley exact DMD mode
`lam⁻¹ • (Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹)).mulVec w : ι → 𝕜`. -/
noncomputable def exactDmdMode (V : Matrix μ κ 𝕜) (σ : κ → 𝕜) (Xhat : Matrix ι μ 𝕜)
    (lam : 𝕜) (w : κ → 𝕜) : ι → 𝕜 :=
  lam⁻¹ • (Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹)).mulVec w

theorem exactDmdMode_def (V : Matrix μ κ 𝕜) (σ : κ → 𝕜) (Xhat : Matrix ι μ 𝕜)
    (lam : 𝕜) (w : κ → 𝕜) :
    exactDmdMode V σ Xhat lam w =
      lam⁻¹ • (Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹)).mulVec w := by rfl

theorem exactDmdMode_eq_reducedOrder_exactDmdMode (V : Matrix μ κ 𝕜) (σ : κ → 𝕜)
    (Xhat : Matrix ι μ 𝕜) (lam : 𝕜) (w : κ → 𝕜) :
    exactDmdMode V σ Xhat lam w =
      PaperLib.ReducedOrder.exactDmdMode Xhat V (Matrix.diagonal fun i ↦ (σ i)⁻¹) lam w := by
  rw [exactDmdMode_def, PaperLib.ReducedOrder.exactDmdMode_def]

@[simp, grind =] theorem exactDmdMode_zero_lam (V : Matrix μ κ 𝕜) (σ : κ → 𝕜)
    (Xhat : Matrix ι μ 𝕜) (w : κ → 𝕜) : exactDmdMode V σ Xhat 0 w = 0 := by simp [exactDmdMode_def]

@[simp, grind =] theorem exactDmdMode_zero_vec (V : Matrix μ κ 𝕜) (σ : κ → 𝕜)
    (Xhat : Matrix ι μ 𝕜) (lam : 𝕜) : exactDmdMode V σ Xhat lam 0 = 0 := by simp [exactDmdMode_def]

/-- Every exact DMD mode `exactDmdMode V σ Xhat lam w` lies in the column space of `Xhat`. -/
theorem exactDmdMode_mem_range_mulVecLin (V : Matrix μ κ 𝕜) (σ : κ → 𝕜) (Xhat : Matrix ι μ 𝕜)
    (lam : 𝕜) (w : κ → 𝕜) :
    exactDmdMode V σ Xhat lam w ∈ LinearMap.range Xhat.mulVecLin := by
  refine ⟨lam⁻¹ • (V * Matrix.diagonal (fun i ↦ (σ i)⁻¹)).mulVec w, ?_⟩
  rw [mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    exactDmdMode_def]

end TruncAndExactMode

section ProjectedMode

variable {𝕜 ι κ : Type*} [Fintype κ]

/-- The Schmid projected DMD mode `U.mulVec w : ι → 𝕜`. -/
def projectedDmdMode [NonAssocSemiring 𝕜] (U : Matrix ι κ 𝕜) (w : κ → 𝕜) : ι → 𝕜 := U.mulVec w

theorem projectedDmdMode_def [NonAssocSemiring 𝕜] (U : Matrix ι κ 𝕜) (w : κ → 𝕜) :
    projectedDmdMode U w = U.mulVec w := by rfl

@[simp, grind =] theorem projectedDmdMode_apply [NonAssocSemiring 𝕜] (U : Matrix ι κ 𝕜)
    (w : κ → 𝕜) (i : ι) : projectedDmdMode U w i = ∑ j : κ, U i j * w j := by rfl

@[simp, grind =] theorem projectedDmdMode_zero [NonAssocSemiring 𝕜] (U : Matrix ι κ 𝕜) :
    projectedDmdMode U 0 = 0 := by exact Matrix.mulVec_zero U

/-- Additivity of `PaperLib.Matrix.projectedDmdMode` in the reduced vector `w`. -/
theorem projectedDmdMode_add [NonAssocSemiring 𝕜] (U : Matrix ι κ 𝕜) (w₁ w₂ : κ → 𝕜) :
    projectedDmdMode U (w₁ + w₂) = projectedDmdMode U w₁ + projectedDmdMode U w₂ := by
  exact Matrix.mulVec_add U w₁ w₂

/-- Scalar-multiplication homogeneity of `PaperLib.Matrix.projectedDmdMode` in `w`. -/
theorem projectedDmdMode_smul [CommSemiring 𝕜] (U : Matrix ι κ 𝕜) (c : 𝕜) (w : κ → 𝕜) :
    projectedDmdMode U (c • w) = c • projectedDmdMode U w := by exact Matrix.mulVec_smul U c w

/-- Every projected DMD mode `projectedDmdMode U w` lies in the column space of `U`. -/
theorem projectedDmdMode_mem_range_mulVecLin [CommRing 𝕜] (U : Matrix ι κ 𝕜) (w : κ → 𝕜) :
    projectedDmdMode U w ∈ LinearMap.range U.mulVecLin := by exact ⟨w, rfl⟩

end ProjectedMode

section SvdDmd

variable {𝕜 ι μ κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype μ] [Fintype κ] [DecidableEq κ]

/-- The SVD-reduced DMD operator
`Uᴴ * Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) : Matrix κ κ 𝕜`. -/
noncomputable def reducedDmdOperator (U : Matrix ι κ 𝕜) (V : Matrix μ κ 𝕜) (σ : κ → 𝕜)
    (Xhat : Matrix ι μ 𝕜) : Matrix κ κ 𝕜 := Uᴴ * Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹)

theorem reducedDmdOperator_def (U : Matrix ι κ 𝕜) (V : Matrix μ κ 𝕜) (σ : κ → 𝕜)
    (Xhat : Matrix ι μ 𝕜) :
    reducedDmdOperator U V σ Xhat = Uᴴ * Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) := by rfl

theorem reducedDmdOperator_eq_dmdProjectedOperator (U : Matrix ι κ 𝕜) (V : Matrix μ κ 𝕜)
    (σ : κ → 𝕜) (Xhat : Matrix ι μ 𝕜) :
    reducedDmdOperator U V σ Xhat =
      PaperLib.ReducedOrder.dmdProjectedOperator U Xhat V (Matrix.diagonal fun i ↦ (σ i)⁻¹) := by
  rw [reducedDmdOperator_def, PaperLib.ReducedOrder.dmdProjectedOperator_def]

@[simp, grind =] theorem reducedDmdOperator_zero_Xhat (U : Matrix ι κ 𝕜) (V : Matrix μ κ 𝕜)
    (σ : κ → 𝕜) : reducedDmdOperator U V σ (0 : Matrix ι μ 𝕜) = 0 := by
  simp [reducedDmdOperator_def]

/-- **Compact-SVD Moore–Penrose pseudoinverse formula**: when `U` and `V` have orthonormal columns
(`Uᴴ * U = 1`, `Vᴴ * V = 1`) and `σ` has nonzero entries, the Moore–Penrose pseudoinverse of
`U * Matrix.diagonal σ * Vᴴ` is `V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Uᴴ`. -/
theorem pinv_mul_diagonal_mul_conjTranspose {U : Matrix ι κ 𝕜} {V : Matrix μ κ 𝕜} {σ : κ → 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i : κ, σ i ≠ 0) :
    (U * Matrix.diagonal σ * Vᴴ).pinv = V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Uᴴ := by
  symm
  refine eq_pinv_iff_isMoorePenroseInverse.mpr ?_
  set D := Matrix.diagonal σ
  set Dinv := Matrix.diagonal (fun i : κ ↦ (σ i)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hσ i))
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hσ i))
  have hXG : (U * D * Vᴴ) * (V * Dinv * Uᴴ) = U * Uᴴ := by
    calc (U * D * Vᴴ) * (V * Dinv * Uᴴ)
        = U * D * (Vᴴ * V) * Dinv * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * Dinv) * Uᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hDDinv, Matrix.mul_one]
  have hGX : (V * Dinv * Uᴴ) * (U * D * Vᴴ) = V * Vᴴ := by
    calc (V * Dinv * Uᴴ) * (U * D * Vᴴ)
        = V * Dinv * (Uᴴ * U) * D * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Dinv * D) * Vᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hDinvD, Matrix.mul_one]
  refine ⟨?_, ?_, hXG ▸ isHermitian_mul_conjTranspose_self U,
    hGX ▸ isHermitian_mul_conjTranspose_self V⟩
  · calc (U * D * Vᴴ) * (V * Dinv * Uᴴ) * (U * D * Vᴴ)
        = U * (Uᴴ * U) * D * Vᴴ := by rw [hXG]; simp only [Matrix.mul_assoc]
      _ = U * D * Vᴴ := by rw [hU, Matrix.mul_one]
  · calc (V * Dinv * Uᴴ) * (U * D * Vᴴ) * (V * Dinv * Uᴴ)
        = V * (Vᴴ * V) * Dinv * Uᴴ := by rw [hGX]; simp only [Matrix.mul_assoc]
      _ = V * Dinv * Uᴴ := by rw [hV, Matrix.mul_one]

/-- Under the compact-SVD hypotheses `Uᴴ * U = 1`, `Vᴴ * V = 1`, and `∀ i, σ i ≠ 0`,
`PaperLib.ReducedOrder.dmdBestFitOperator Xhat (U * Matrix.diagonal σ * Vᴴ)` equals
`truncDmdOperator U V σ Xhat`. -/
theorem dmdBestFitOperator_mul_diagonal_mul_conjTranspose {U : Matrix ι κ 𝕜} {V : Matrix μ κ 𝕜}
    {σ : κ → 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i : κ, σ i ≠ 0)
    (Xhat : Matrix ι μ 𝕜) :
    PaperLib.ReducedOrder.dmdBestFitOperator Xhat (U * Matrix.diagonal σ * Vᴴ) =
      truncDmdOperator U V σ Xhat := by
  rw [PaperLib.ReducedOrder.dmdBestFitOperator_def,
    pinv_mul_diagonal_mul_conjTranspose hU hV hσ, truncDmdOperator_def]
  simp only [Matrix.mul_assoc]

/-- **Tu–Rowley reduced-coordinate recovery**: if `(lam, w)` is an eigenpair of
`reducedDmdOperator U V σ Xhat` with `lam ≠ 0`, then `Uᴴ *ᵥ exactDmdMode V σ Xhat lam w = w`. -/
theorem conjTranspose_mulVec_exactDmdMode {U : Matrix ι κ 𝕜} {V : Matrix μ κ 𝕜} {σ : κ → 𝕜}
    {Xhat : Matrix ι μ 𝕜} {lam : 𝕜} {w : κ → 𝕜}
    (heig : (reducedDmdOperator U V σ Xhat).mulVec w = lam • w) (hlam : lam ≠ 0) :
    Uᴴ.mulVec (exactDmdMode V σ Xhat lam w) = w := by
  rw [exactDmdMode_eq_reducedOrder_exactDmdMode]
  rw [reducedDmdOperator_eq_dmdProjectedOperator] at heig
  exact (PaperLib.ReducedOrder.dmdLowRankOperator_mulVec_exactDmdMode U Xhat V
    (Matrix.diagonal fun i ↦ (σ i)⁻¹) hlam heig).2

/-- Every exact DMD mode associated with `w ≠ 0` and `lam ≠ 0` is nonzero. -/
theorem exactDmdMode_ne_zero {U : Matrix ι κ 𝕜} {V : Matrix μ κ 𝕜} {σ : κ → 𝕜}
    {Xhat : Matrix ι μ 𝕜} {lam : 𝕜} {w : κ → 𝕜}
    (heig : (reducedDmdOperator U V σ Xhat).mulVec w = lam • w) (hlam : lam ≠ 0) (hw : w ≠ 0) :
    exactDmdMode V σ Xhat lam w ≠ 0 := fun hzero ↦
  hw (by rw [← conjTranspose_mulVec_exactDmdMode heig hlam, hzero, Matrix.mulVec_zero])

/-- When `Uᴴ * U = 1`, `Uᴴ` recovers `w` from `projectedDmdMode U w`. -/
theorem conjTranspose_mulVec_projectedDmdMode {U : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) (w : κ → 𝕜) :
    Uᴴ.mulVec (projectedDmdMode U w) = w := by
  rw [projectedDmdMode_def, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- When `Uᴴ * U = 1` and `w ≠ 0`, `projectedDmdMode U w ≠ 0`. -/
theorem projectedDmdMode_ne_zero {U : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) {w : κ → 𝕜} (hw : w ≠ 0) :
    projectedDmdMode U w ≠ 0 := fun hzero ↦
  hw (by rw [← conjTranspose_mulVec_projectedDmdMode hU w, hzero, Matrix.mulVec_zero])

/-- **Tu–Rowley Exact DMD Eigenpair Theorem**: if `(reducedDmdOperator U V σ Xhat).mulVec w =
lam • w` with `lam ≠ 0`, then `exactDmdMode V σ Xhat lam w` is an exact eigenvector of
`truncDmdOperator U V σ Xhat` with eigenvalue `lam`. -/
theorem truncDmdOperator_mulVec_exactDmdMode {U : Matrix ι κ 𝕜} {V : Matrix μ κ 𝕜} {σ : κ → 𝕜}
    {Xhat : Matrix ι μ 𝕜} {lam : 𝕜} {w : κ → 𝕜}
    (heig : (reducedDmdOperator U V σ Xhat).mulVec w = lam • w) (hlam : lam ≠ 0) :
    (truncDmdOperator U V σ Xhat).mulVec (exactDmdMode V σ Xhat lam w) =
      lam • exactDmdMode V σ Xhat lam w := by
  rw [truncDmdOperator_eq_dmdLowRankOperator, exactDmdMode_eq_reducedOrder_exactDmdMode]
  rw [reducedDmdOperator_eq_dmdProjectedOperator] at heig
  exact (PaperLib.ReducedOrder.dmdLowRankOperator_mulVec_exactDmdMode U Xhat V
    (Matrix.diagonal fun i ↦ (σ i)⁻¹) hlam heig).1

/-- **Exact DMD Eigenpair Theorem for `PaperLib.ReducedOrder.dmdBestFitOperator`**: when
`X = U * diagonal σ * Vᴴ` is a compact SVD with nonzero singular values and `(lam, w)` (`lam ≠ 0`)
is an eigenpair of `reducedDmdOperator U V σ Xhat`, `exactDmdMode V σ Xhat lam w` is an exact
eigenvector of `PaperLib.ReducedOrder.dmdBestFitOperator Xhat X` with eigenvalue `lam`. -/
theorem dmdBestFitOperator_mulVec_exactDmdMode {U : Matrix ι κ 𝕜} {V : Matrix μ κ 𝕜} {σ : κ → 𝕜}
    {Xhat : Matrix ι μ 𝕜} {lam : 𝕜} {w : κ → 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i : κ, σ i ≠ 0)
    (heig : (reducedDmdOperator U V σ Xhat).mulVec w = lam • w) (hlam : lam ≠ 0) :
    (PaperLib.ReducedOrder.dmdBestFitOperator Xhat (U * Matrix.diagonal σ * Vᴴ)).mulVec
        (exactDmdMode V σ Xhat lam w) =
      lam • exactDmdMode V σ Xhat lam w := by
  rw [dmdBestFitOperator_mul_diagonal_mul_conjTranspose hU hV hσ Xhat]
  exact truncDmdOperator_mulVec_exactDmdMode heig hlam

/-- **Tu–Rowley orthogonal projection bridge**: for any eigenpair `(lam, w)` of
`reducedDmdOperator U V σ Xhat` with `lam ≠ 0`, `(U * Uᴴ) *ᵥ exactDmdMode = projectedDmdMode`. -/
theorem mul_conjTranspose_mulVec_exactDmdMode {U : Matrix ι κ 𝕜} {V : Matrix μ κ 𝕜} {σ : κ → 𝕜}
    {Xhat : Matrix ι μ 𝕜} {lam : 𝕜} {w : κ → 𝕜}
    (heig : (reducedDmdOperator U V σ Xhat).mulVec w = lam • w) (hlam : lam ≠ 0) :
    (U * Uᴴ).mulVec (exactDmdMode V σ Xhat lam w) = projectedDmdMode U w := by
  rw [← Matrix.mulVec_mulVec, conjTranspose_mulVec_exactDmdMode heig hlam, projectedDmdMode_def]

/-- When `Uᴴ * U = 1` and `(lam, w)` (`lam ≠ 0`) is an eigenpair of
`reducedDmdOperator U V σ Xhat`, `exactDmdMode = projectedDmdMode` if and only if `exactDmdMode`
lies in the column space of `U`. -/
theorem exactDmdMode_eq_projectedDmdMode_iff_mem_range {U : Matrix ι κ 𝕜} {V : Matrix μ κ 𝕜}
    {σ : κ → 𝕜} {Xhat : Matrix ι μ 𝕜} {lam : 𝕜} {w : κ → 𝕜}
    (hU : Uᴴ * U = 1) (heig : (reducedDmdOperator U V σ Xhat).mulVec w = lam • w)
    (hlam : lam ≠ 0) :
    exactDmdMode V σ Xhat lam w = projectedDmdMode U w ↔
      exactDmdMode V σ Xhat lam w ∈ LinearMap.range U.mulVecLin := by
  refine ⟨fun h ↦ h ▸ projectedDmdMode_mem_range_mulVecLin U w, ?_⟩
  rintro ⟨z, hz⟩
  rw [mulVecLin_apply] at hz
  calc exactDmdMode V σ Xhat lam w
      = U.mulVec ((Uᴴ * U).mulVec z) := by rw [hU, Matrix.one_mulVec, hz]
    _ = (U * Uᴴ).mulVec (exactDmdMode V σ Xhat lam w) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hz]
    _ = projectedDmdMode U w := mul_conjTranspose_mulVec_exactDmdMode heig hlam

/-- Two-sided projection of `truncDmdOperator U V σ Xhat` by `U * Uᴴ` equals
`U * reducedDmdOperator U V σ Xhat * Uᴴ` whenever `Uᴴ * U = 1`. -/
theorem mul_conjTranspose_mul_truncDmdOperator_mul_mul_conjTranspose {U : Matrix ι κ 𝕜}
    (hU : Uᴴ * U = 1) (V : Matrix μ κ 𝕜) (σ : κ → 𝕜) (Xhat : Matrix ι μ 𝕜) :
    U * Uᴴ * truncDmdOperator U V σ Xhat * U * Uᴴ =
      U * reducedDmdOperator U V σ Xhat * Uᴴ := by
  calc U * Uᴴ * truncDmdOperator U V σ Xhat * U * Uᴴ
      = U * (Uᴴ * Xhat * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) * (Uᴴ * U) * Uᴴ := by
          simp only [truncDmdOperator_def, Matrix.mul_assoc]
    _ = U * reducedDmdOperator U V σ Xhat * Uᴴ := by
          rw [hU, Matrix.mul_one, reducedDmdOperator_def]

/-- **Schmid Projected DMD Eigenpair Theorem (lifted form)**: when `Uᴴ * U = 1` and
`(reducedDmdOperator U V σ Xhat).mulVec w = lam • w`, `projectedDmdMode U w` is an eigenvector of
`U * reducedDmdOperator U V σ Xhat * Uᴴ` with eigenvalue `lam`. -/
theorem mul_reducedDmdOperator_mul_conjTranspose_mulVec_projectedDmdMode {U : Matrix ι κ 𝕜}
    {V : Matrix μ κ 𝕜} {σ : κ → 𝕜} {Xhat : Matrix ι μ 𝕜} {lam : 𝕜} {w : κ → 𝕜}
    (hU : Uᴴ * U = 1) (heig : (reducedDmdOperator U V σ Xhat).mulVec w = lam • w) :
    (U * reducedDmdOperator U V σ Xhat * Uᴴ).mulVec (projectedDmdMode U w) =
      lam • projectedDmdMode U w := by
  rw [← Matrix.mulVec_mulVec, conjTranspose_mulVec_projectedDmdMode hU w,
    ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, projectedDmdMode_def]

/-- **Schmid Projected DMD Eigenpair Theorem (projected full-operator form)**: when `Uᴴ * U = 1`
and `(reducedDmdOperator U V σ Xhat).mulVec w = lam • w`, `projectedDmdMode U w` is an eigenvector
of `U * Uᴴ * truncDmdOperator U V σ Xhat * U * Uᴴ` with eigenvalue `lam`. -/
theorem proj_truncDmdOperator_mulVec_projectedDmdMode {U : Matrix ι κ 𝕜} {V : Matrix μ κ 𝕜}
    {σ : κ → 𝕜} {Xhat : Matrix ι μ 𝕜} {lam : 𝕜} {w : κ → 𝕜}
    (hU : Uᴴ * U = 1) (heig : (reducedDmdOperator U V σ Xhat).mulVec w = lam • w) :
    (U * Uᴴ * truncDmdOperator U V σ Xhat * U * Uᴴ).mulVec (projectedDmdMode U w) =
      lam • projectedDmdMode U w := by
  rw [mul_conjTranspose_mul_truncDmdOperator_mul_mul_conjTranspose hU V σ Xhat]
  exact mul_reducedDmdOperator_mul_conjTranspose_mulVec_projectedDmdMode hU heig

end SvdDmd

section SubframeCompression

variable {𝕜 ι μ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype μ] {r k : ℕ}

/-- Extracting the leading `k ≤ r` columns via `Fin.castLE` preserves column orthonormality
`U_kᴴ * U_k = 1`. -/
theorem conjTranspose_submatrix_castLE_mul_self {U : Matrix ι (Fin r) 𝕜} (hU : Uᴴ * U = 1)
    (hk : k ≤ r) :
    (U.submatrix id (Fin.castLE hk))ᴴ * (U.submatrix id (Fin.castLE hk)) = 1 := by
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hk a)) (Fin.castLE hk b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hk).eq_iff] using hab

/-- **Sub-frame pseudoinverse action**: for a rank-`r` compact SVD `U * diagonal σ * Vᴴ` and any
`k ≤ r`, multiplying `(U * diagonal σ * Vᴴ).pinv` on the right by the leading `k`-column sub-frame
`U_k = U.submatrix id (Fin.castLE hk)` yields `V_k * diagonal (σ_k⁻¹)`. -/
theorem pinv_mul_diagonal_mul_conjTranspose_mul_submatrix {U : Matrix ι (Fin r) 𝕜}
    {V : Matrix μ (Fin r) 𝕜} {σ : Fin r → 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i : Fin r, σ i ≠ 0) (hk : k ≤ r) :
    (U * Matrix.diagonal σ * Vᴴ).pinv * U.submatrix id (Fin.castLE hk) =
      V.submatrix id (Fin.castLE hk) * Matrix.diagonal (fun i ↦ ((σ ∘ Fin.castLE hk) i)⁻¹) := by
  have hUUk : Uᴴ * U.submatrix id (Fin.castLE hk) =
      Matrix.of (fun (a : Fin r) (b : Fin k) ↦ if a = Fin.castLE hk b then (1 : 𝕜) else 0) := by
    ext a b
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      Matrix.of_apply] using congrFun (congrFun hU a) (Fin.castLE hk b)
  rw [pinv_mul_diagonal_mul_conjTranspose hU hV hσ, Matrix.mul_assoc, hUUk]
  ext j b
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hk b)]
  · simp [Matrix.mul_diagonal]
  · intro a _ ha; simp [Matrix.mul_diagonal, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Sub-frame DMD compression bridge**: compressing
`PaperLib.ReducedOrder.dmdBestFitOperator Xhat (U * diagonal σ * Vᴴ)` onto the leading `k ≤ r` left
singular vectors `U_k` yields `reducedDmdOperator U_k V_k σ_k Xhat`. -/
theorem conjTranspose_submatrix_mul_dmdBestFitOperator_mul_submatrix {U : Matrix ι (Fin r) 𝕜}
    {V : Matrix μ (Fin r) 𝕜} {σ : Fin r → 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i : Fin r, σ i ≠ 0)
    (Xhat : Matrix ι μ 𝕜) (hk : k ≤ r) :
    (U.submatrix id (Fin.castLE hk))ᴴ *
        PaperLib.ReducedOrder.dmdBestFitOperator Xhat (U * Matrix.diagonal σ * Vᴴ) *
        U.submatrix id (Fin.castLE hk) =
      reducedDmdOperator (U.submatrix id (Fin.castLE hk)) (V.submatrix id (Fin.castLE hk))
        (σ ∘ Fin.castLE hk) Xhat := by
  rw [PaperLib.ReducedOrder.dmdBestFitOperator_def]
  calc (U.submatrix id (Fin.castLE hk))ᴴ * (Xhat * (U * Matrix.diagonal σ * Vᴴ).pinv) *
          U.submatrix id (Fin.castLE hk)
      = (U.submatrix id (Fin.castLE hk))ᴴ * Xhat *
          ((U * Matrix.diagonal σ * Vᴴ).pinv * U.submatrix id (Fin.castLE hk)) := by
          simp only [Matrix.mul_assoc]
    _ = reducedDmdOperator (U.submatrix id (Fin.castLE hk)) (V.submatrix id (Fin.castLE hk))
          (σ ∘ Fin.castLE hk) Xhat := by
          rw [pinv_mul_diagonal_mul_conjTranspose_mul_submatrix hU hV hσ hk,
            reducedDmdOperator_def]
          simp only [Matrix.mul_assoc]

end SubframeCompression

section SeparationWitness

private def witnessU : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, 1], ![0, 0]]

private noncomputable def witnessXhat : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I, 0], ![0, 2], ![Complex.I, 0]]

/-- Explicit rank-`2` complex snapshot pair `(X, Xhat) : Matrix (Fin 3) (Fin 2) ℂ` with compact
SVD `X = U * diagonal σ * Vᴴ`, non-real eigenvalue `lam = Complex.I ≠ 0`, and eigenvector
`w = ![1, 0]` where `exactDmdMode ≠ projectedDmdMode`, `(U * Uᴴ).mulVec exactDmdMode =
projectedDmdMode`, and `exactDmdMode` is a true eigenvector of `truncDmdOperator` and
`PaperLib.ReducedOrder.dmdBestFitOperator Xhat X` while `projectedDmdMode` is not. -/
theorem exists_exactDmdMode_ne_projectedDmdMode_fin_three_two :
    ∃ (X Xhat U : Matrix (Fin 3) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
      (σ w : Fin 2 → ℂ) (lam : ℂ),
      X = U * Matrix.diagonal σ * Vᴴ ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      (∀ i : Fin 2, σ i ≠ 0) ∧
      (reducedDmdOperator U V σ Xhat).mulVec w = lam • w ∧ lam ≠ 0 ∧ w ≠ 0 ∧
      exactDmdMode V σ Xhat lam w ≠ projectedDmdMode U w ∧
      (U * Uᴴ).mulVec (exactDmdMode V σ Xhat lam w) = projectedDmdMode U w ∧
      (truncDmdOperator U V σ Xhat).mulVec (exactDmdMode V σ Xhat lam w) =
        lam • exactDmdMode V σ Xhat lam w ∧
      (PaperLib.ReducedOrder.dmdBestFitOperator Xhat X).mulVec (exactDmdMode V σ Xhat lam w) =
        lam • exactDmdMode V σ Xhat lam w ∧
      (PaperLib.ReducedOrder.dmdBestFitOperator Xhat X).mulVec (projectedDmdMode U w) ≠
        lam • projectedDmdMode U w := by
  let U := witnessU
  let V : Matrix (Fin 2) (Fin 2) ℂ := 1
  let σ : Fin 2 → ℂ := fun _ ↦ 1
  let X := U * Matrix.diagonal σ * Vᴴ
  let Xhat := witnessXhat
  let w : Fin 2 → ℂ := ![(1 : ℂ), 0]
  let lam : ℂ := Complex.I
  have hU : Uᴴ * U = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [U, witnessU, Matrix.mul_apply, Fin.sum_univ_three]
  have hV : Vᴴ * V = 1 := by simp [V]
  have hσ : ∀ i : Fin 2, σ i ≠ 0 := fun _ ↦ one_ne_zero
  have hDinv : Matrix.diagonal (fun i : Fin 2 ↦ (σ i)⁻¹) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [σ]
  have heig : (reducedDmdOperator U V σ Xhat).mulVec w = lam • w := by
    rw [reducedDmdOperator_def, hDinv]; ext a
    fin_cases a <;>
      simp [U, V, Xhat, w, lam, witnessU, witnessXhat, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  have hlam : lam ≠ 0 := Complex.I_ne_zero
  have hw : w ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hne : exactDmdMode V σ Xhat lam w ≠ projectedDmdMode U w := by
    intro heq
    have h2 := congrFun heq 2
    rw [exactDmdMode_def, hDinv] at h2
    simp [U, V, Xhat, w, lam, witnessU, witnessXhat, Fin.sum_univ_two] at h2
  have hproj_not_eig :
      (PaperLib.ReducedOrder.dmdBestFitOperator Xhat X).mulVec (projectedDmdMode U w) ≠
        lam • projectedDmdMode U w := by
    rw [show X = U * Matrix.diagonal σ * Vᴴ from rfl,
      dmdBestFitOperator_mul_diagonal_mul_conjTranspose hU hV hσ Xhat,
      truncDmdOperator_def, ← Matrix.mulVec_mulVec, conjTranspose_mulVec_projectedDmdMode hU w,
      hDinv]
    intro heq
    have h2 := congrFun heq 2
    simp [U, V, Xhat, w, lam, witnessU, witnessXhat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Complex.I_ne_zero] at h2
  exact ⟨X, Xhat, U, V, σ, w, lam, rfl, hU, hV, hσ, heig, hlam, hw, hne,
    mul_conjTranspose_mulVec_exactDmdMode heig hlam,
    truncDmdOperator_mulVec_exactDmdMode heig hlam,
    dmdBestFitOperator_mulVec_exactDmdMode hU hV hσ heig hlam,
    hproj_not_eig⟩

end SeparationWitness

end PaperLib.Matrix
