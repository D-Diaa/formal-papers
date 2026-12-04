module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import TauCeti.Analysis.Normed.Ring.StableSequence

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Induced (1 -> 2)-Norm, Loewner Operator-Norm Monotonicity, and PSD Condition Numbers

Defines the induced `(1 → 2)`-matrix norm `Matrix.inducedOneTwoNorm` over `[RCLike 𝕜]` as the
maximum Euclidean column norm, proves its variational characterization as `sup_{‖x‖₁ = 1} ‖A x‖₂`,
establishes nonnegativity, submatrix monotonicity, and entrywise bounds, records Loewner
monotonicity of the Euclidean operator norm for positive semidefinite matrices, and bridges the
spectral ratio `λ_max / λ_min` with `TauCeti.conditionNumber`.

## Main declarations

- `Matrix.inducedOneTwoNorm`: maximum Euclidean column norm `sup_j ‖A_{·, j}‖₂`.
- `Matrix.inducedOneTwoNorm_eq_sup_col_norm`, `Matrix.inducedOneTwoNorm_eq_sSup_l2_mulVec`:
  column-norm formula and variational characterization `sup_{‖x‖₁ = 1} ‖A x‖₂`.
- `Matrix.inducedOneTwoNorm_nonneg`, `Matrix.inducedOneTwoNorm_submatrix_le`,
  `Matrix.inducedOneTwoNorm_le_of_entry_le`: nonnegativity, submatrix monotonicity, and entrywise
  bound.
- `Matrix.PosSemidef.opNorm_le_of_sub_posSemidef`: Loewner monotonicity
  `0 ≤ A ≤ B → ‖A‖₂ ≤ ‖B‖₂`.
- `Matrix.PosSemidef.conditionNumber_eq_maxEigenvalue_div_minEigenvalue`: spectral ratio formula
  for `TauCeti.conditionNumber` on invertible positive semidefinite matrices.
- `Matrix.inducedOneTwoNorm_fin_two_witness`: explicit `Fin 2` witness.
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

section InducedOneTwoNorm

variable {𝕜 m n m' n' : Type*} [RCLike 𝕜] [Fintype m] [Fintype m']

/-- The induced `(1 → 2)`-norm of a matrix `A : Matrix m n 𝕜`, defined as the supremum of the
Euclidean norms of its columns `j ↦ ‖A_{·, j}‖₂`. -/
noncomputable def inducedOneTwoNorm (A : Matrix m n 𝕜) : ℝ :=
  sSup (Set.range fun j : n ↦ ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖)

theorem inducedOneTwoNorm_def (A : Matrix m n 𝕜) :
    inducedOneTwoNorm A = sSup (Set.range fun j : n ↦ ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖) := by
  unfold inducedOneTwoNorm
  rfl

@[simp]
theorem inducedOneTwoNorm_nonneg [Finite n] (A : Matrix m n 𝕜) : 0 ≤ inducedOneTwoNorm A := by
  by_cases hn : Nonempty n
  · obtain ⟨j₀⟩ := hn
    exact le_trans (norm_nonneg _)
      (le_csSup (Set.finite_range _).bddAbove ⟨j₀, rfl⟩)
  · rw [not_nonempty_iff] at hn
    rw [inducedOneTwoNorm_def, Set.range_eq_empty, Real.sSup_empty]

/-- Column-norm formula for `Matrix.inducedOneTwoNorm`. -/
theorem inducedOneTwoNorm_eq_sup_col_norm (A : Matrix m n 𝕜) :
    inducedOneTwoNorm A =
      sSup (Set.range fun j : n ↦ ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖) := by
  unfold inducedOneTwoNorm
  rfl

/-- Every column of `A` has Euclidean norm at most `inducedOneTwoNorm A`. -/
theorem inducedOneTwoNorm_col_le [Finite n] (A : Matrix m n 𝕜) (j : n) :
    ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ≤ inducedOneTwoNorm A :=
  le_csSup (Set.finite_range _).bddAbove ⟨j, rfl⟩

/-- Pointwise `ℓ¹ → ℓ²` operator bound `‖A x‖₂ ≤ inducedOneTwoNorm A * ‖x‖₁`. -/
theorem norm_toLp_mulVec_le_inducedOneTwoNorm_mul_l1 [Fintype n] (A : Matrix m n 𝕜) (x : n → 𝕜) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ inducedOneTwoNorm A * (∑ j : n, ‖x j‖) := by
  have hexp : WithLp.toLp 2 (A *ᵥ x) =
      ∑ j : n, x j • WithLp.toLp 2 (fun i : m ↦ A i j) := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  rw [hexp]
  calc ‖∑ j : n, x j • WithLp.toLp 2 (fun i : m ↦ A i j)‖
      ≤ ∑ j : n, ‖x j • WithLp.toLp 2 (fun i : m ↦ A i j)‖ := norm_sum_le _ _
    _ = ∑ j : n, ‖x j‖ * ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
    _ ≤ ∑ j : n, ‖x j‖ * inducedOneTwoNorm A := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (inducedOneTwoNorm_col_le A j) (norm_nonneg _)
    _ = inducedOneTwoNorm A * (∑ j : n, ‖x j‖) := by
        rw [← Finset.sum_mul, mul_comm]

/-- Variational characterization: on nonempty column index types, `Matrix.inducedOneTwoNorm A`
equals `sSup {‖A x‖₂ | ∑ j, ‖x j‖ = 1}`. -/
theorem inducedOneTwoNorm_eq_sSup_l2_mulVec [Fintype n] [Nonempty n] (A : Matrix m n 𝕜) :
    inducedOneTwoNorm A =
      sSup {r : ℝ | ∃ x : n → 𝕜, (∑ j : n, ‖x j‖) = 1 ∧ ‖WithLp.toLp 2 (A *ᵥ x)‖ = r} := by
  classical
  set S : Set ℝ := {r : ℝ | ∃ x : n → 𝕜, (∑ j : n, ‖x j‖) = 1 ∧ ‖WithLp.toLp 2 (A *ᵥ x)‖ = r}
  have hsingle_l1 : ∀ j : n, (∑ k : n, ‖(Pi.single j (1 : 𝕜) : n → 𝕜) k‖) = 1 := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hne : S.Nonempty := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    exact ⟨‖WithLp.toLp 2 (A *ᵥ Pi.single j₀ (1 : 𝕜))‖, Pi.single j₀ (1 : 𝕜), hsingle_l1 j₀, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨inducedOneTwoNorm A, ?_⟩
    rintro _ ⟨x, hx1, rfl⟩
    calc ‖WithLp.toLp 2 (A *ᵥ x)‖
        ≤ inducedOneTwoNorm A * (∑ j : n, ‖x j‖) := norm_toLp_mulVec_le_inducedOneTwoNorm_mul_l1 A x
      _ = inducedOneTwoNorm A := by rw [hx1, mul_one]
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [inducedOneTwoNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨j, rfl⟩
    have hj_mem : ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ∈ S := by
      refine ⟨Pi.single j (1 : 𝕜), hsingle_l1 j, ?_⟩
      congr 1
      ext i
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    exact le_csSup hbdd hj_mem
  · rintro _ ⟨x, hx1, rfl⟩
    calc ‖WithLp.toLp 2 (A *ᵥ x)‖
        ≤ inducedOneTwoNorm A * (∑ j : n, ‖x j‖) := norm_toLp_mulVec_le_inducedOneTwoNorm_mul_l1 A x
      _ = inducedOneTwoNorm A := by rw [hx1, mul_one]

/-- Extracting a submatrix with injective row map does not increase `Matrix.inducedOneTwoNorm`. -/
theorem inducedOneTwoNorm_submatrix_le [Finite n] (A : Matrix m n 𝕜) {f : m' → m}
    (hf : Function.Injective f) (g : n' → n) :
    inducedOneTwoNorm (A.submatrix f g) ≤ inducedOneTwoNorm A := by
  classical
  by_cases hn' : Nonempty n'
  · rw [inducedOneTwoNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨j', rfl⟩
    have hcol : ‖WithLp.toLp 2 (fun i' : m' ↦ A (f i') (g j'))‖ ≤
        ‖WithLp.toLp 2 (fun i : m ↦ A i (g j'))‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      calc ∑ i' : m', ‖A (f i') (g j')‖ ^ 2
          = ∑ i ∈ Finset.univ.image f, ‖A i (g j')‖ ^ 2 := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
        _ ≤ ∑ i : m, ‖A i (g j')‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ sq_nonneg _)
    exact hcol.trans (inducedOneTwoNorm_col_le A (g j'))
  · rw [not_nonempty_iff] at hn'
    rw [inducedOneTwoNorm_def, Set.range_eq_empty, Real.sSup_empty]
    exact inducedOneTwoNorm_nonneg A

/-- Entrywise bound `‖A_{i,j}‖ ≤ c` (`0 ≤ c`) implies `inducedOneTwoNorm A ≤ √|m| * c`. -/
theorem inducedOneTwoNorm_le_of_entry_le (A : Matrix m n 𝕜) {c : ℝ} (hc0 : 0 ≤ c)
    (hentry : ∀ i j, ‖A i j‖ ≤ c) :
    inducedOneTwoNorm A ≤ √(Fintype.card m : ℝ) * c := by
  by_cases hn : Nonempty n
  · rw [inducedOneTwoNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨j, rfl⟩
    have hsq : ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 ≤ (√(Fintype.card m : ℝ) * c) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ i : m, ‖A i j‖ ^ 2
          ≤ ∑ _i : m, c ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
        _ = (Fintype.card m : ℝ) * c ^ 2 := by simp
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hc0)
  · rw [not_nonempty_iff] at hn
    simp only [inducedOneTwoNorm_def, Set.range_eq_empty, Real.sSup_empty]
    exact mul_nonneg (Real.sqrt_nonneg _) hc0

end InducedOneTwoNorm

section LoewnerAndCondition

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Loewner monotonicity of the Euclidean operator norm**: if `A` and `B - A` are positive
semidefinite, then `‖A‖₂ ≤ ‖B‖₂`. -/
theorem PosSemidef.opNorm_le_of_sub_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  have hB : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add hBA
  change ‖toEuclideanCLM (𝕜 := 𝕜) A‖ ≤ ‖toEuclideanCLM (𝕜 := 𝕜) B‖
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM]
  by_cases hn : Nonempty n
  · rw [hA.l2_opNorm_eq_maxEigenvalue, hB.l2_opNorm_eq_maxEigenvalue]
    have hsum : -B + (B - A) = -A := by abel
    have hadd := IsHermitian.le_minEigenvalue_add hB.isHermitian.neg hBA.isHermitian
    have hcongr : (hB.isHermitian.neg.add hBA.isHermitian).minEigenvalue =
        hA.isHermitian.neg.minEigenvalue := by
      rw [IsHermitian.minEigenvalue_def, IsHermitian.minEigenvalue_def,
        IsHermitian.eigenvaluesInc_congr hsum]
    rw [hcongr, hB.isHermitian.minEigenvalue_neg, hA.isHermitian.minEigenvalue_neg] at hadd
    have hba_nn : 0 ≤ hBA.isHermitian.minEigenvalue := by
      rw [IsHermitian.minEigenvalue_def]
      exact hBA.eigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩
    linarith
  · rw [not_nonempty_iff] at hn
    have hA0 : A = 0 := Subsingleton.elim A 0
    have hB0 : B = 0 := Subsingleton.elim B 0
    simp [hA0, hB0]

/-- Spectral ratio formula for `TauCeti.conditionNumber` of the Euclidean operator induced by an
invertible positive semidefinite matrix:
`TauCeti.conditionNumber A.toEuclideanLin.toContinuousLinearMap = λ_max(A) / λ_min(A)`. -/
theorem PosSemidef.conditionNumber_eq_maxEigenvalue_div_minEigenvalue [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hA_unit : IsUnit A) :
    TauCeti.conditionNumber A.toEuclideanLin.toContinuousLinearMap =
      hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  have hpd : A.PosDef := hA.posDef_iff_isUnit.mpr hA_unit
  have hdetA := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  let u : (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n)ˣ :=
    { val := A.toEuclideanLin.toContinuousLinearMap
      inv := A⁻¹.toEuclideanLin.toContinuousLinearMap
      val_inv := by
        ext x i
        simp [toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA]
      inv_val := by
        ext x i
        simp [toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA] }
  rw [TauCeti.conditionNumber_def, Ring.inverse_unit u]
  change ‖toEuclideanCLM (𝕜 := 𝕜) A‖ * ‖toEuclideanCLM (𝕜 := 𝕜) A⁻¹‖ = _
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM]
  exact hpd.l2_opNorm_mul_l2_opNorm_inv

end LoewnerAndCondition

section Witnesses

/-- Non-vacuity witness on `Fin 2`: `inducedOneTwoNorm` of `diag ![3, 4]` equals `4`. -/
theorem inducedOneTwoNorm_fin_two_witness :
    inducedOneTwoNorm (diagonal (![3, 4] : Fin 2 → ℝ)) = 4 := by
  rw [inducedOneTwoNorm_def]
  have h0 : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ diagonal (![3, 4] : Fin 2 → ℝ) i 0)‖ = 3 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have h1 : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ diagonal (![3, 4] : Fin 2 → ℝ) i 1)‖ = 4 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (le_csSup (Set.finite_range _).bddAbove ⟨1, h1⟩)
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · change ‖WithLp.toLp 2 (fun i : Fin 2 ↦ diagonal (![3, 4] : Fin 2 → ℝ) i 0)‖ ≤ 4
    rw [h0]; norm_num
  · change ‖WithLp.toLp 2 (fun i : Fin 2 ↦ diagonal (![3, 4] : Fin 2 → ℝ) i 1)‖ ≤ 4
    rw [h1]

end Witnesses

end Matrix
