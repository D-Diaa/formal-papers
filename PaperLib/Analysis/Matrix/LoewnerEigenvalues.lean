module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.AscendingWeyl
import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Loewner Eigenvalue Monotonicity, Square-Root Order, and Rank-One Perturbations

For finite Hermitian and positive semidefinite matrices, this module develops eigenvalue and
operator inequalities induced by the Loewner partial order `A ≤ B`:

1. **Loewner monotonicity of eigenvalues**: for real symmetric matrices `A ≤ B`, every
   ascending eigenvalue `λⱼ(A) ≤ λⱼ(B)` (`IsHermitian.eigenvaluesInc_le_of_le`) and every
   decreasing eigenvalue `λᵢ(A) ≤ λᵢ(B)` (`IsHermitian.eigenvalues₀_le_of_le`).
2. **Loewner monotonicity of the matrix square root**: over any `RCLike` field `𝕜` (`ℝ` or `ℂ`),
   `0 ≤ A ≤ B` implies `CFC.sqrt A ≤ CFC.sqrt B` (`PosSemidef.cfcSqrt_le_cfcSqrt_of_le`).
3. **Quadratic-form square bound and congruence eigenvalue ratios**: for real positive
   semidefinite `A`, `⟪v, (A * A) v⟫ ≤ λ₀(A) ⟪v, A v⟫`
   (`PosSemidef.inner_mul_self_le_eigenvalues₀_zero_mul_inner`), and for positive definite `M`,
   the relative eigenvalues of `Aᵀ M A` are controlled by the squared singular-value ratios of `A`
   times the spectral condition number `λ₀(M) / λ_{n-1}(M)`
   (`PosSemidef.eigenvalues₀_conjTranspose_mul_mul_div_le`).
4. **Rank-one positive semidefinite updates**: adding `u uᵀ` satisfies
   `λ₀(A) ≤ λ₀(A + u uᵀ)` (`PosSemidef.eigenvalues₀_zero_le_add_vecMulVec`) and the rank-one
   interlacing upper bound `λₖ(A + u uᵀ) ≤ λ_{k-1}(A)` for `1 ≤ k`
   (`PosSemidef.eigenvalues₀_add_vecMulVec_le`).
5. **Concrete `Fin 2` and `Fin 3` witnesses**: non-commuting `Fin 2` square-root monotonicity vs.
   square non-monotonicity, quadratic-form strictness, congruence ratio attainment, and a `Fin 3`
   rank-one update strictly increasing `λ₁`.

## Main declarations

- `IsHermitian.eigenvaluesInc_le_of_le`, `IsHermitian.eigenvalues₀_le_of_le`: Loewner
  monotonicity of ascending and decreasing eigenvalues of real symmetric matrices.
- `PosSemidef.cfcSqrt_le_cfcSqrt_of_le`: Loewner monotonicity of `CFC.sqrt` over `[RCLike 𝕜]`.
- `PosSemidef.inner_mul_self_le_eigenvalues₀_zero_mul_inner`: quadratic-form square inequality
  `⟪v, (A * A).toEuclideanLin v⟫_ℝ ≤ λ₀(A) * ⟪v, A.toEuclideanLin v⟫_ℝ`.
- `eigenvalues₀_conjTranspose_mul_self`,
  `PosSemidef.eigenvalues₀_conjTranspose_mul_mul_div_le`: Gram eigenvalue identification with
  squared singular values and relative congruence eigenvalue ratio bound.
- `PosSemidef.eigenvalues₀_add_vecMulVec_le`,
  `PosSemidef.eigenvalues₀_zero_le_add_vecMulVec`: rank-one positive semidefinite perturbation
  eigenvalue bounds.
- `exists_loewner_eigenvalues_and_sqrt_fin_two`, `exists_inner_mul_self_strict_lt_fin_two`,
  `exists_conjTranspose_mul_mul_div_witness_fin_two`,
  `exists_rankOne_update_eigenvalues₀_one_lt_fin_three`: concrete `Fin 2` and `Fin 3`
  non-vacuity, attainment, and sharpness witnesses.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Loewner Monotonicity of Eigenvalues and Matrix Square Root -/

section LoewnerMonotonicity

variable {n : Type*} [Fintype n]

/-- **Loewner monotonicity of ascending eigenvalues (Weyl monotonicity theorem)**: if `A` and `B`
are real symmetric matrices satisfying `A ≤ B` in the Loewner order, then `λⱼ(A) ≤ λⱼ(B)` for
every index `j` in the nondecreasing eigenvalue enumeration. -/
theorem IsHermitian.eigenvaluesInc_le_of_le [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hab : A ≤ B) (j : Fin (Fintype.card n)) :
    hA.eigenvaluesInc j ≤ hB.eigenvaluesInc j := by
  rw [hA.eigenvaluesInc_eq_minMaxFunctional j, hB.eigenvaluesInc_eq_minMaxFunctional j,
    ← minMaxSubspaceFunctional_top, ← minMaxSubspaceFunctional_top]
  refine minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _)
    (by simpa only [finrank_top, Module.finrank_pi] using Nat.succ_le_of_lt j.2)
    (fun x _ _ ↦ ?_) (hA.bddBelow_rayleighQuotient ⊤) (hB.bddAbove_rayleighQuotient ⊤)
  rw [rayleighQuotient_def, rayleighQuotient_def]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
  have hquad : 0 ≤ x ⬝ᵥ (B - A) *ᵥ x := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hab).dotProduct_mulVec_nonneg x
  rw [sub_mulVec, dotProduct_sub] at hquad
  linarith

/-- **Loewner monotonicity of decreasing eigenvalues (Weyl monotonicity theorem)**: if `A` and `B`
are real symmetric matrices satisfying `A ≤ B` in the Loewner order, then `λᵢ(A) ≤ λᵢ(B)` for
every index `i` in the nonincreasing eigenvalue enumeration. -/
private theorem IsHermitian.eigenvalues₀_le_of_le [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hab : A ≤ B) (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  rw [← hA.eigenvaluesInc_rev_eq_eigenvalues₀ i, ← hB.eigenvaluesInc_rev_eq_eigenvalues₀ i]
  exact hA.eigenvaluesInc_le_of_le hB hab i.rev

/-- **Loewner monotonicity of the matrix square root**: for positive semidefinite matrices `A`
and `B` over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), `A ≤ B` implies
`CFC.sqrt A ≤ CFC.sqrt B`. -/
theorem PosSemidef.cfcSqrt_le_cfcSqrt_of_le {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hab : A ≤ B) :
    let : DecidableEq n := Classical.decEq n
    CFC.sqrt A ≤ CFC.sqrt B := by
  classical
  set RA : Matrix n n 𝕜 := CFC.sqrt A
  set RB : Matrix n n 𝕜 := CFC.sqrt B
  have hRA : RA.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (hA.nonneg.trans hab)
  have hRB : RB.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hC : (RB - RA).IsHermitian := hRB.isHermitian.sub hRA.isHermitian
  rw [Matrix.le_iff, hC.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra! hlt
  set μ : ℝ := hC.eigenvalues i
  set v : EuclideanSpace 𝕜 n := hC.eigenvectorBasis i
  set x : n → 𝕜 := ⇑v
  have hv_norm : ‖v‖ = 1 := hC.eigenvectorBasis.orthonormal.1 i
  have hx_norm : star x ⬝ᵥ x = (1 : 𝕜) := by
    have h1 : ⟪v, v⟫_𝕜 = (1 : 𝕜) := by
      simp only [inner_self_eq_norm_sq_to_K, hv_norm, one_pow, map_one]
    simpa only [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h1
  have hRAx : RA *ᵥ x = RB *ᵥ x - (μ : 𝕜) • x := by
    have heig : (RB - RA) *ᵥ x = (μ : 𝕜) • x := by
      simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hC.mulVec_eigenvectorBasis i
    rw [sub_mulVec] at heig
    rw [← heig]
    abel
  have hquad_A : star x ⬝ᵥ A *ᵥ x = star (RA *ᵥ x) ⬝ᵥ (RA *ᵥ x) := by
    calc star x ⬝ᵥ A *ᵥ x
        = star x ⬝ᵥ (RA * RA) *ᵥ x := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
      _ = (star x ᵥ* RA) ⬝ᵥ (RA *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_mulVec]
      _ = star (RA *ᵥ x) ⬝ᵥ (RA *ᵥ x) := by
          rw [star_mulVec, hRA.isHermitian.eq]
  have hquad_B : star x ⬝ᵥ B *ᵥ x = star (RB *ᵥ x) ⬝ᵥ (RB *ᵥ x) := by
    calc star x ⬝ᵥ B *ᵥ x
        = star x ⬝ᵥ (RB * RB) *ᵥ x := by rw [CFC.sqrt_mul_sqrt_self B hB.nonneg]
      _ = (star x ᵥ* RB) ⬝ᵥ (RB *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_mulVec]
      _ = star (RB *ᵥ x) ⬝ᵥ (RB *ᵥ x) := by
          rw [star_mulVec, hRB.isHermitian.eq]
  have hcross1 : star (RB *ᵥ x) ⬝ᵥ ((μ : 𝕜) • x) = (μ : 𝕜) * (star x ⬝ᵥ RB *ᵥ x) := by
    rw [dotProduct_smul, smul_eq_mul, star_mulVec, hRB.isHermitian.eq, dotProduct_mulVec]
  have hcross2 : star ((μ : 𝕜) • x) ⬝ᵥ (RB *ᵥ x) = (μ : 𝕜) * (star x ⬝ᵥ RB *ᵥ x) := by
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal, smul_dotProduct, smul_eq_mul]
  have hsq_term : star ((μ : 𝕜) • x) ⬝ᵥ ((μ : 𝕜) • x) = ((μ * μ : ℝ) : 𝕜) := by
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal, smul_dotProduct, dotProduct_smul,
      hx_norm, smul_eq_mul, smul_eq_mul, mul_one, RCLike.ofReal_mul]
  have hdiff_eq : star x ⬝ᵥ (B - A) *ᵥ x =
      (2 : 𝕜) * ((μ : 𝕜) * (star x ⬝ᵥ RB *ᵥ x)) - ((μ * μ : ℝ) : 𝕜) := by
    rw [sub_mulVec, dotProduct_sub, hquad_B, hquad_A, hRAx, star_sub, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, hcross1, hcross2, hsq_term]
    ring
  have hre_nonneg : 0 ≤ RCLike.re (star x ⬝ᵥ (B - A) *ᵥ x) :=
    (Matrix.le_iff.mp hab).re_dotProduct_nonneg x
  have hre_eq : RCLike.re (star x ⬝ᵥ (B - A) *ᵥ x) =
      μ * (2 * RCLike.re (star x ⬝ᵥ RB *ᵥ x) - μ) := by
    rw [hdiff_eq, map_sub, RCLike.ofReal_re]
    have h2 : RCLike.re ((2 : 𝕜) * ((μ : 𝕜) * (star x ⬝ᵥ RB *ᵥ x))) =
        2 * (μ * RCLike.re (star x ⬝ᵥ RB *ᵥ x)) := by
      rw [show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
    rw [h2]
    ring
  have hRB_nonneg : 0 ≤ RCLike.re (star x ⬝ᵥ RB *ᵥ x) := hRB.re_dotProduct_nonneg x
  have hpos_fac : 0 < 2 * RCLike.re (star x ⬝ᵥ RB *ᵥ x) - μ :=
    sub_pos.mpr (lt_of_lt_of_le hlt (mul_nonneg zero_le_two hRB_nonneg))
  have hneg_prod : μ * (2 * RCLike.re (star x ⬝ᵥ RB *ᵥ x) - μ) < 0 :=
    mul_neg_of_neg_of_pos hlt hpos_fac
  exact hneg_prod.not_ge (hre_eq ▸ hre_nonneg)

end LoewnerMonotonicity

/-! ### 2. Quadratic-Form Square Inequality and Gram Congruence Ratio Bound -/

section QuadraticAndCongruence

/-- **Quadratic-form square inequality for PSD matrices**: for a positive semidefinite real matrix
`A` on a nonempty finite index type `n` and any `v : EuclideanSpace ℝ n`,
`⟪v, (A * A) v⟫ ≤ λ₀(A) ⟪v, A v⟫`. -/
theorem PosSemidef.inner_mul_self_le_eigenvalues₀_zero_mul_inner
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (v : EuclideanSpace ℝ n) :
    ⟪v, (A * A).toEuclideanLin v⟫_ℝ ≤
      hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ⟪v, A.toEuclideanLin v⟫_ℝ := by
  set S : Matrix n n ℝ := CFC.sqrt A
  have hS : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hS_sym : Sᴴ = S := hS.isHermitian.eq
  set w : EuclideanSpace ℝ n := S.toEuclideanLin v
  have h_inner_A : ⟪v, A.toEuclideanLin v⟫_ℝ = ‖w‖ ^ 2 := by
    calc ⟪v, A.toEuclideanLin v⟫_ℝ
        = ⟪v, (Sᴴ * S).toEuclideanLin v⟫_ℝ := by rw [hS_sym, hSS]
      _ = ⟪v, LinearMap.adjoint S.toEuclideanLin w⟫_ℝ := by
          rw [← toEuclideanLin_conjTranspose_eq_adjoint]
          simp only [w, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      _ = ⟪w, w⟫_ℝ := LinearMap.adjoint_inner_right _ _ _
      _ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hAA_eq : A * A = Sᴴ * A * S := by
    rw [hS_sym, ← hSS]
    simp only [Matrix.mul_assoc]
  have h_inner_AA : ⟪v, (A * A).toEuclideanLin v⟫_ℝ = ⟪w, A.toEuclideanLin w⟫_ℝ := by
    rw [hAA_eq, inner_toEuclideanLin_toEuclideanLin]
  calc ⟪v, (A * A).toEuclideanLin v⟫_ℝ
      = ⟪w, A.toEuclideanLin w⟫_ℝ := h_inner_AA
    _ ≤ ‖w‖ * ‖A.toEuclideanLin w‖ := real_inner_le_norm w _
    _ ≤ ‖w‖ * (‖A‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec w) (norm_nonneg w)
    _ = ‖A‖ * ‖w‖ ^ 2 := by ring
    _ = hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ⟪v, A.toEuclideanLin v⟫_ℝ := by
        rw [hA.l2_opNorm_eq_eigenvalues₀_zero, h_inner_A]

/-- The decreasingly ordered eigenvalues of the Gram matrix `Aᴴ * A` equal the squares of the
singular values of `A.toEuclideanLin`. -/
theorem eigenvalues₀_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (j : Fin (Fintype.card n)) :
    (isHermitian_conjTranspose_mul_self A).eigenvalues₀ j =
      (toEuclideanLin A).singularValues j ^ 2 := by
  let : DecidableEq m := Classical.decEq m
  have hadj : LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A =
      toEuclideanLin (Aᴴ * A) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [toEuclideanLin, toLpLin_mul_same]
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hadj
    (toEuclideanLin A).isSymmetric_adjoint_comp_self
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self A))
    finrank_euclideanSpace
  rw [(toEuclideanLin A).sq_singularValues_fin finrank_euclideanSpace j]
  exact (congrFun hcongr j).symm

/-- **Relative eigenvalue ratio bound under PSD congruence**: for `n > 0`, a real matrix `A`, and
a positive definite real matrix `M` (`0 < λ_{n-1}(M)`), if `0 < σ₀(A)`, then for every `k : Fin n`,
`λₖ(Aᵀ M A) / λ₀(Aᵀ M A) ≤ (σₖ(A) / σ₀(A)) ^ 2 * (λ₀(M) / λ_{n-1}(M))`. -/
theorem PosSemidef.eigenvalues₀_conjTranspose_mul_mul_div_le {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (hM_min : 0 < hM.isHermitian.eigenvalues₀
      ⟨n - 1, (Fintype.card_fin n).symm ▸ Nat.sub_lt hn Nat.one_pos⟩)
    (hA_max : 0 < (toEuclideanLin A).singularValues 0) (k : Fin n) :
    (isHermitian_conjTranspose_mul_mul A hM.isHermitian).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm k) /
      (isHermitian_conjTranspose_mul_mul A hM.isHermitian).eigenvalues₀
        ⟨0, (Fintype.card_fin n).symm ▸ hn⟩ ≤
      ((toEuclideanLin A).singularValues k / (toEuclideanLin A).singularValues 0) ^ 2 *
        (hM.isHermitian.eigenvalues₀ ⟨0, (Fintype.card_fin n).symm ▸ hn⟩ /
          hM.isHermitian.eigenvalues₀
            ⟨n - 1, (Fintype.card_fin n).symm ▸ Nat.sub_lt hn Nat.one_pos⟩) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set idxMin : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, (Fintype.card_fin n).symm ▸ Nat.sub_lt hn Nat.one_pos⟩
  set idx0 : Fin (Fintype.card (Fin n)) := ⟨0, (Fintype.card_fin n).symm ▸ hn⟩
  set mMin : ℝ := hM.isHermitian.eigenvalues₀ idxMin
  set mMax : ℝ := hM.isHermitian.eigenvalues₀ idx0
  have hmMax_ge : mMin ≤ mMax :=
    hM.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  have hmMax_pos : 0 < mMax := hM_min.trans_le hmMax_ge
  have hmMin_eq : mMin =
      hM.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    congrArg hM.isHermitian.eigenvalues₀ (Fin.ext (by simp [idxMin]))
  have hmMax_eq : mMax = hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    congrArg hM.isHermitian.eigenvalues₀ (Fin.ext rfl)
  have h_lower_one : mMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M := by
    have hHerm : (M - mMin • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
      hM.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all mMin))
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    set xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hquad : star x ⬝ᵥ (M - mMin • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x =
        ⟪xe, M.toEuclideanLin xe⟫_ℝ - mMin * ‖xe‖ ^ 2 := by
      have h1 : x ⬝ᵥ M *ᵥ x = ⟪xe, M.toEuclideanLin xe⟫_ℝ := by
        simp only [xe, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial,
          dotProduct, mul_comm]
      have h2 : x ⬝ᵥ x = ‖xe‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [xe, dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
      rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, h1, h2]
    rw [hquad, hmMin_eq]
    linarith [(hM.isHermitian.rayleigh_sandwich_toEuclideanLin xe).1]
  have h_upper_one : M ≤ mMax • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hHerm : (mMax • (1 : Matrix (Fin n) (Fin n) ℝ) - M).IsHermitian :=
      (isHermitian_one.smul (IsSelfAdjoint.all mMax)).sub hM.isHermitian
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    set xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hquad : star x ⬝ᵥ (mMax • (1 : Matrix (Fin n) (Fin n) ℝ) - M) *ᵥ x =
        mMax * ‖xe‖ ^ 2 - ⟪xe, M.toEuclideanLin xe⟫_ℝ := by
      have h1 : x ⬝ᵥ M *ᵥ x = ⟪xe, M.toEuclideanLin xe⟫_ℝ := by
        simp only [xe, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial,
          dotProduct, mul_comm]
      have h2 : x ⬝ᵥ x = ‖xe‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [xe, dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
      rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, h1, h2]
    rw [hquad, hmMax_eq]
    linarith [(hM.isHermitian.rayleigh_sandwich_toEuclideanLin xe).2]
  have h_lower_gram : mMin • (Aᴴ * A) ≤ Aᴴ * M * A := by
    rw [Matrix.le_iff]
    have heq : Aᴴ * M * A - mMin • (Aᴴ * A) =
        Aᴴ * (M - mMin • (1 : Matrix (Fin n) (Fin n) ℝ)) * A := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq]
    exact (Matrix.le_iff.mp h_lower_one).conjTranspose_mul_mul_same A
  have h_upper_gram : Aᴴ * M * A ≤ mMax • (Aᴴ * A) := by
    rw [Matrix.le_iff]
    have heq : mMax • (Aᴴ * A) - Aᴴ * M * A =
        Aᴴ * (mMax • (1 : Matrix (Fin n) (Fin n) ℝ) - M) * A := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq]
    exact (Matrix.le_iff.mp h_upper_one).conjTranspose_mul_mul_same A
  have hGram : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have hAMA : (Aᴴ * M * A).IsHermitian := isHermitian_conjTranspose_mul_mul A hM.isHermitian
  have hMinGram : (mMin • (Aᴴ * A)).IsHermitian := hGram.smul (IsSelfAdjoint.all mMin)
  have hMaxGram : (mMax • (Aᴴ * A)).IsHermitian := hGram.smul (IsSelfAdjoint.all mMax)
  let castCard : Fin n → Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm
  have hsmul_eig : ∀ {c : ℝ} (hc : 0 ≤ c) (hcG : (c • (Aᴴ * A)).IsHermitian)
      (j : Fin (Fintype.card (Fin n))),
      hcG.eigenvalues₀ j = c * hGram.eigenvalues₀ j := fun {c} hc hcG j ↦ by
    rw [← hcG.eigenvaluesInc_rev_eq_eigenvalues₀ j, ← hGram.eigenvaluesInc_rev_eq_eigenvalues₀ j,
      hGram.eigenvaluesInc_smul_real_of_nonneg hc hcG j.rev]
  have hk_le : hAMA.eigenvalues₀ (castCard k) ≤
      mMax * (toEuclideanLin A).singularValues k ^ 2 := by
    calc hAMA.eigenvalues₀ (castCard k)
        ≤ hMaxGram.eigenvalues₀ (castCard k) :=
          hAMA.eigenvalues₀_le_of_le hMaxGram h_upper_gram (castCard k)
      _ = mMax * hGram.eigenvalues₀ (castCard k) := hsmul_eig hmMax_pos.le hMaxGram (castCard k)
      _ = mMax * (toEuclideanLin A).singularValues k ^ 2 := by
          rw [eigenvalues₀_conjTranspose_mul_self]
          rfl
  have h0_ge : mMin * (toEuclideanLin A).singularValues 0 ^ 2 ≤
      hAMA.eigenvalues₀ idx0 := by
    calc mMin * (toEuclideanLin A).singularValues 0 ^ 2
        = mMin * hGram.eigenvalues₀ idx0 := by
          rw [eigenvalues₀_conjTranspose_mul_self]
      _ = hMinGram.eigenvalues₀ idx0 := (hsmul_eig hM_min.le hMinGram idx0).symm
      _ ≤ hAMA.eigenvalues₀ idx0 :=
          hMinGram.eigenvalues₀_le_of_le hAMA h_lower_gram idx0
  have hden_pos : 0 < mMin * (toEuclideanLin A).singularValues 0 ^ 2 :=
    mul_pos hM_min (sq_pos_of_pos hA_max)
  have hg0_pos : 0 < hAMA.eigenvalues₀ idx0 := hden_pos.trans_le h0_ge
  calc hAMA.eigenvalues₀ (castCard k) / hAMA.eigenvalues₀ idx0
      ≤ (mMax * (toEuclideanLin A).singularValues k ^ 2) / hAMA.eigenvalues₀ idx0 :=
        div_le_div_of_nonneg_right hk_le hg0_pos.le
    _ ≤ (mMax * (toEuclideanLin A).singularValues k ^ 2) /
          (mMin * (toEuclideanLin A).singularValues 0 ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hmMax_pos.le (sq_nonneg _)) hden_pos h0_ge
    _ = ((toEuclideanLin A).singularValues k / (toEuclideanLin A).singularValues 0) ^ 2 *
          (mMax / mMin) := by ring

end QuadraticAndCongruence

/-! ### 3. Rank-One Positive Semidefinite Updates (`A + u uᵀ`) -/

section RankOneUpdate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Rank-one PSD interlacing upper bound**: adding a rank-one positive semidefinite outer
product `u uᵀ` to a real positive semidefinite matrix `A` satisfies
`λₖ(A + u uᵀ) ≤ λ_{k-1}(A)` for every index `k` with `1 ≤ k`. -/
theorem PosSemidef.eigenvalues₀_add_vecMulVec_le {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (u : n → ℝ) (k : Fin (Fintype.card n)) (hk : 1 ≤ (k : ℕ)) :
    (hA.add (posSemidef_vecMulVec_self_star u)).isHermitian.eigenvalues₀ k ≤
      hA.isHermitian.eigenvalues₀ ⟨k.1 - 1, by omega⟩ := by
  have hrank : ((A + vecMulVec u (star u)) - A).rank ≤ 1 := by
    rw [add_sub_cancel_left]
    exact rank_vecMulVec_le u (star u)
  exact (hA.add (posSemidef_vecMulVec_self_star u)).isHermitian.eigenvalues₀_le_of_rank_sub_le
    hA.isHermitian hrank (by simp only; omega)

/-- **Rank-one PSD largest-eigenvalue monotonicity**: adding a rank-one positive semidefinite
outer product `u uᵀ` to a real positive semidefinite matrix `A` on a nonempty index type `n`
cannot decrease its largest eigenvalue `λ₀`. -/
theorem PosSemidef.eigenvalues₀_zero_le_add_vecMulVec [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (u : n → ℝ) :
    hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      (hA.add (posSemidef_vecMulVec_self_star u)).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  have hle : A ≤ A + vecMulVec u (star u) := by
    rw [Matrix.le_iff, add_sub_cancel_left]
    exact posSemidef_vecMulVec_self_star u
  exact hA.isHermitian.eigenvalues₀_le_of_le
    (hA.add (posSemidef_vecMulVec_self_star u)).isHermitian hle ⟨0, Fintype.card_pos⟩

end RankOneUpdate

/-! ### 4. Concrete `Fin 2` and `Fin 3` Non-Vacuity, Attainment, and Sharpness Witnesses -/

section Witnesses

private lemma posDef_fin_two_cholesky {𝕜 : Type*} [RCLike 𝕜] (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ((Matrix.of ![![(a : 𝕜), (b : 𝕜)], ![0, (c : 𝕜)]])ᴴ *
      Matrix.of ![![(a : 𝕜), (b : 𝕜)], ![0, (c : 𝕜)]]).PosDef := by
  let L : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(a : 𝕜), (b : 𝕜)], ![0, (c : 𝕜)]]
  have hunit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, show L.det = (a : 𝕜) * (c : 𝕜) by simp [L, det_fin_two],
      IsUnit.mul_iff]
    exact ⟨(RCLike.ofReal_ne_zero.mpr ha.ne').isUnit, (RCLike.ofReal_ne_zero.mpr hc.ne').isUnit⟩
  exact Matrix.PosDef.conjTranspose_mul_self L (Matrix.mulVec_injective_of_isUnit hunit)

/-- **Non-commuting `Fin 2` Loewner witness**: for `A = [[1, 1], [1, 2]]` and
`B = [[2, 1], [1, 2]]`, both are positive definite, `A * B ≠ B * A`, `A ≤ B`,
`CFC.sqrt A ≤ CFC.sqrt B` (for `p = 1/2`), whereas `¬ (A ^ (2 : ℝ) ≤ B ^ (2 : ℝ))`
(for `p = 2`), and over `ℝ` every eigenvalue satisfies `λᵢ(A) ≤ λᵢ(B)` with strict trace
increase `A.trace < B.trace`. -/
theorem exists_loewner_eigenvalues_and_sqrt_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      A ≤ B ∧ A * B ≠ B * A ∧
      CFC.sqrt A ≤ CFC.sqrt B ∧
      ¬ (A ^ (2 : ℝ) ≤ B ^ (2 : ℝ)) ∧
      (∀ i : Fin 2, hA.isHermitian.eigenvalues₀ i ≤ hB.isHermitian.eigenvalues₀ i) ∧
      A.trace < B.trace := by
  intro A B
  have hA : A.PosDef := by
    convert posDef_fin_two_cholesky (𝕜 := ℝ) 1 1 1 zero_lt_one zero_lt_one using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hle : A ≤ B := by
    rw [Matrix.le_iff]
    have hsub : B - A = Matrix.vecMulVec ![1, 0] (star ![1, (0 : ℝ)]) := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [A, B, Matrix.vecMulVec_apply]; norm_num
      all_goals simp [A, B, Matrix.vecMulVec_apply]
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hle)
  have hnc : A * B ≠ B * A := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hsqrt : CFC.sqrt A ≤ CFC.sqrt B := PosSemidef.cfcSqrt_le_cfcSqrt_of_le hA.posSemidef hle
  have hnot2 : ¬ (A ^ (2 : ℝ) ≤ B ^ (2 : ℝ)) := (not_sq_le_sq_fin_two (𝕜 := ℝ)).2.2.2.2
  have heig : ∀ i : Fin 2, hA.isHermitian.eigenvalues₀ i ≤ hB.isHermitian.eigenvalues₀ i :=
    fun i ↦ hA.isHermitian.eigenvalues₀_le_of_le hB.isHermitian hle i
  have htr : A.trace < B.trace := by
    simp [A, B]
  exact ⟨hA, hB, hle, hnc, hsqrt, hnot2, heig, htr⟩

/-- **Strict quadratic-form square witness on `Fin 2`**: for `A = diagonal ![2, 5]` and
`v = (1, 1)`, `⟪v, (A * A) v⟫ = 29 < 35 = λ₀(A) ⟪v, A v⟫`. -/
theorem exists_inner_mul_self_strict_lt_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ∃ hA : A.PosSemidef,
      ⟪v, (A * A).toEuclideanLin v⟫_ℝ <
        hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ⟪v, A.toEuclideanLin v⟫_ℝ := by
  intro A v
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hd : Monotone (![2, 5] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hlam0 : hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 5 := by
    rw [← hA.isHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨0, Fintype.card_pos⟩]
    have hrev : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨1, by simp⟩ :=
      Fin.ext (by simp)
    rw [hrev, hA.isHermitian.eigenvaluesInc_diagonal hd ⟨1, by simp⟩]
    rfl
  have hAA : ⟪v, (A * A).toEuclideanLin v⟫_ℝ = 29 := by
    simp [A, v, PiLp.inner_apply, toLpLin_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    norm_num
  have hAv : ⟪v, A.toEuclideanLin v⟫_ℝ = 7 := by
    simp [A, v, PiLp.inner_apply, toLpLin_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    norm_num
  exact ⟨hA, by rw [hlam0, hAA, hAv]; norm_num⟩

/-- **Congruence eigenvalue ratio attainment witness on `Fin 2`**: for `A = diagonal ![2, 1]` and
`M = diagonal ![1, 4]`, `Aᵀ M A = diagonal ![4, 4]`, attaining equality `1 = 1` in the relative
congruence eigenvalue ratio bound at index `k = 1`. -/
theorem exists_conjTranspose_mul_mul_div_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    ∃ hM : M.PosSemidef,
      0 < hM.isHermitian.eigenvalues₀ ⟨2 - 1, Nat.sub_lt two_pos Nat.one_pos⟩ ∧
      0 < (toEuclideanLin A).singularValues 0 ∧
      (isHermitian_conjTranspose_mul_mul A hM.isHermitian).eigenvalues₀ ⟨1, by decide⟩ /
          (isHermitian_conjTranspose_mul_mul A hM.isHermitian).eigenvalues₀ ⟨0, two_pos⟩ = 1 ∧
      ((toEuclideanLin A).singularValues 1 / (toEuclideanLin A).singularValues 0) ^ 2 *
        (hM.isHermitian.eigenvalues₀ ⟨0, two_pos⟩ /
          hM.isHermitian.eigenvalues₀ ⟨2 - 1, Nat.sub_lt two_pos Nat.one_pos⟩) = 1 := by
  intro A M
  have hM : M.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdM : Monotone (![1, 4] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hM0 : hM.isHermitian.eigenvalues₀ ⟨0, two_pos⟩ = 4 := by
    rw [← hM.isHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨0, two_pos⟩]
    have hrev : (⟨0, two_pos⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨1, by simp⟩ :=
      Fin.ext (by simp)
    rw [hrev, hM.isHermitian.eigenvaluesInc_diagonal hdM ⟨1, by simp⟩]
    rfl
  have hM1 : hM.isHermitian.eigenvalues₀ ⟨2 - 1, Nat.sub_lt two_pos Nat.one_pos⟩ = 1 := by
    rw [← hM.isHermitian.eigenvaluesInc_rev_eq_eigenvalues₀
      ⟨2 - 1, Nat.sub_lt two_pos Nat.one_pos⟩]
    have hrev : (⟨2 - 1, Nat.sub_lt two_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin 2))).rev = ⟨0, by simp⟩ :=
      Fin.ext (by simp)
    rw [hrev, hM.isHermitian.eigenvaluesInc_diagonal hdM ⟨0, by simp⟩]
    rfl
  have hAA_eq : Aᴴ * A = diagonal ![4, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hAA : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have hs0 : (toEuclideanLin A).singularValues 0 = 2 := by
    have hsq : (toEuclideanLin A).singularValues 0 ^ 2 = 4 := by
      have h0 := eigenvalues₀_conjTranspose_mul_self A ⟨0, two_pos⟩
      have hdiag : (diagonal (![4, 1] : Fin 2 → ℝ)).IsHermitian := isHermitian_diagonal _
      have hcongr_eig : hAA.eigenvalues₀ ⟨0, two_pos⟩ = hdiag.eigenvalues₀ ⟨0, two_pos⟩ :=
        congrFun (LinearMap.IsSymmetric.eigenvalues_congr (by rw [hAA_eq])
          (isSymmetric_toEuclideanLin_iff.mpr hAA) (isSymmetric_toEuclideanLin_iff.mpr hdiag)
          finrank_euclideanSpace) ⟨0, two_pos⟩
      have hreidx :=
        (hdiag.eigenvaluesInc_reindex (Equiv.swap 0 1) (⟨1, by decide⟩ : Fin 2)).symm
      have hcongr : (diagonal (![4, 1] : Fin 2 → ℝ)).reindex (Equiv.swap 0 1) (Equiv.swap 0 1) =
          diagonal ![1, 4] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hdiag14 := isHermitian_diagonal (![1, 4] : Fin 2 → ℝ)
      have hd14_1 := hdiag14.eigenvaluesInc_diagonal hdM ⟨1, by simp⟩
      have hcongr_inc := congrFun (IsHermitian.eigenvaluesInc_congr hcongr
        (hdiag.reindex (Equiv.swap 0 1)) hdiag14) ⟨1, by simp⟩
      have hval4 : hdiag.eigenvalues₀ ⟨0, two_pos⟩ = 4 := by
        rw [← hdiag.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨0, two_pos⟩]
        have hrev : (⟨0, two_pos⟩ : Fin (Fintype.card (Fin 2))).rev =
            Fin.cast (Fintype.card_fin 2) ⟨1, by simp⟩ := Fin.ext (by simp)
        rw [hrev]
        exact hreidx.trans (hcongr_inc.trans hd14_1)
      change (toEuclideanLin A).singularValues 0 ^ 2 = 4
      linarith [h0, hcongr_eig, hval4]
    nlinarith [(toEuclideanLin A).singularValues_nonneg 0]
  have hs1 : (toEuclideanLin A).singularValues 1 = 1 := by
    have hsq : (toEuclideanLin A).singularValues 1 ^ 2 = 1 := by
      have h1 := eigenvalues₀_conjTranspose_mul_self A ⟨1, by decide⟩
      have hdiag : (diagonal (![4, 1] : Fin 2 → ℝ)).IsHermitian := isHermitian_diagonal _
      have hcongr_eig : hAA.eigenvalues₀ ⟨1, by decide⟩ = hdiag.eigenvalues₀ ⟨1, by decide⟩ :=
        congrFun (LinearMap.IsSymmetric.eigenvalues_congr (by rw [hAA_eq])
          (isSymmetric_toEuclideanLin_iff.mpr hAA) (isSymmetric_toEuclideanLin_iff.mpr hdiag)
          finrank_euclideanSpace) ⟨1, by decide⟩
      have hreidx := (hdiag.eigenvaluesInc_reindex (Equiv.swap 0 1) (⟨0, two_pos⟩ : Fin 2)).symm
      have hcongr : (diagonal (![4, 1] : Fin 2 → ℝ)).reindex (Equiv.swap 0 1) (Equiv.swap 0 1) =
          diagonal ![1, 4] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hdiag14 := isHermitian_diagonal (![1, 4] : Fin 2 → ℝ)
      have hd14_0 := hdiag14.eigenvaluesInc_diagonal hdM ⟨0, by simp⟩
      have hcongr_inc := congrFun (IsHermitian.eigenvaluesInc_congr hcongr
        (hdiag.reindex (Equiv.swap 0 1)) hdiag14) ⟨0, by simp⟩
      have hval1 : hdiag.eigenvalues₀ ⟨1, by decide⟩ = 1 := by
        rw [← hdiag.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨1, by decide⟩]
        have hrev : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2))).rev =
            Fin.cast (Fintype.card_fin 2) ⟨0, by simp⟩ := Fin.ext (by simp)
        rw [hrev]
        exact hreidx.trans (hcongr_inc.trans hd14_0)
      change (toEuclideanLin A).singularValues 1 ^ 2 = 1
      linarith [h1, hcongr_eig, hval1]
    nlinarith [(toEuclideanLin A).singularValues_nonneg 1]
  have hAMA_eq : Aᴴ * M * A = diagonal ![4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, M, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hAMA : (Aᴴ * M * A).IsHermitian := isHermitian_conjTranspose_mul_mul A hM.isHermitian
  have hdiag44 : (diagonal (![4, 4] : Fin 2 → ℝ)).IsHermitian := isHermitian_diagonal _
  have hd44 : Monotone (![4, 4] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hAMA_eig : ∀ i : Fin (Fintype.card (Fin 2)), hAMA.eigenvalues₀ i = 4 := fun i ↦ by
    have hcongr_eig : hAMA.eigenvalues₀ i = hdiag44.eigenvalues₀ i :=
      congrFun (LinearMap.IsSymmetric.eigenvalues_congr (by rw [hAMA_eq])
        (isSymmetric_toEuclideanLin_iff.mpr hAMA) (isSymmetric_toEuclideanLin_iff.mpr hdiag44)
        finrank_euclideanSpace) i
    have h44 : hdiag44.eigenvalues₀ i = 4 := by
      rw [← hdiag44.eigenvaluesInc_rev_eq_eigenvalues₀ i, hdiag44.eigenvaluesInc_diagonal hd44]
      fin_cases i <;> rfl
    exact hcongr_eig.trans h44
  refine ⟨hM, by rw [hM1]; norm_num, by rw [hs0]; norm_num, ?_, ?_⟩
  · rw [hAMA_eig _, hAMA_eig _]
    norm_num
  · rw [hs1, hs0, hM0, hM1]
    norm_num

/-- **Rank-one positive update witness on `Fin 3` strictly increasing `λ₁`**: for
`A = diagonal ![1, 4, 8]` and `u = ![2, 1, 0]`, `A` is positive definite with `λ₁(A) = 4`,
whereas `A + u uᵀ` has `λ₁(A + u uᵀ) = 7 > 4 = λ₁(A)` (while satisfying `λ₁(A + u uᵀ) ≤ λ₀(A) = 8`).
-/
theorem exists_rankOne_update_eigenvalues₀_one_lt_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 4, 8]
    let u : Fin 3 → ℝ := ![2, 1, 0]
    ∃ hA : A.PosSemidef,
      A.PosDef ∧
      hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 4 ∧
      (hA.add (posSemidef_vecMulVec_self_star u)).isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 7 ∧
      hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ <
        (hA.add (posSemidef_vecMulVec_self_star u)).isHermitian.eigenvalues₀ ⟨1, by decide⟩ := by
  intro A u
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_pd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hd : Monotone (![1, 4, 8] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hA1 : hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 4 := by
    rw [← hA.isHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨1, by decide⟩]
    have hrev : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3))).rev = ⟨1, by simp⟩ :=
      Fin.ext (by simp)
    rw [hrev, hA.isHermitian.eigenvaluesInc_diagonal hd ⟨1, by simp⟩]
    rfl
  set B : Matrix (Fin 3) (Fin 3) ℝ := A + vecMulVec u (star u)
  have hB : B.PosSemidef := hA.add (posSemidef_vecMulVec_self_star u)
  have hB_quad : ∀ y : Fin 3 → ℝ,
      y ⬝ᵥ B *ᵥ y = y 0 ^ 2 + 4 * y 1 ^ 2 + 8 * y 2 ^ 2 + (2 * y 0 + y 1) ^ 2 := fun y ↦ by
    have hB_mat : B = Matrix.of ![![5, 2, 0], ![2, 5, 0], ![0, 0, 8]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, u] <;> norm_num
    rw [hB_mat]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    have h20 : ![![(5 : ℝ), 2, 0], ![2, 5, 0], ![0, 0, 8]] 2 0 = 0 := rfl
    have h21 : ![![(5 : ℝ), 2, 0], ![2, 5, 0], ![0, 0, 8]] 2 1 = 0 := rfl
    have h22 : ![![(5 : ℝ), 2, 0], ![2, 5, 0], ![0, 0, 8]] 2 2 = 8 := rfl
    have h02 : ![(5 : ℝ), 2, 0] 2 = 0 := rfl
    have h12 : ![(2 : ℝ), 5, 0] 2 = 0 := rfl
    rw [h20, h21, h22, h02, h12]
    ring
  have hB1_ge : 7 ≤ hB.isHermitian.eigenvalues₀ ⟨1, by decide⟩ := by
    set v₀ : EuclideanSpace ℝ (Fin 3) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    set v₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    set v : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![v₀, v₁]
    have hv_ortho : Pairwise fun i j : Fin 2 ↦ ⟪v i, v j⟫_ℝ = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [v, v₀, v₁, EuclideanSpace.single, PiLp.inner_apply]
    have hv_ne : ∀ i : Fin 2, v i ≠ 0 := by
      intro i hi
      fin_cases i
      · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hi
        simp [v, v₀, EuclideanSpace.single] at h0
      · have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hi
        simp [v, v₁, EuclideanSpace.single] at h2
    have hv_li : LinearIndependent ℝ v :=
      linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_ortho
    set V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (Set.range v)
    have hV_dim : Module.finrank ℝ V = (⟨1, by decide⟩ : Fin 3).1 + 1 := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    obtain ⟨x, hxV, hx_norm, hx_le⟩ :=
      (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian).exists_unit_vector_re_inner_le_eigenvalue
        finrank_euclideanSpace ⟨1, by decide⟩ V hV_dim
    have hV_eq : V = Submodule.span ℝ ({v₀, v₁} : Set (EuclideanSpace ℝ (Fin 3))) := by
      simp [V, v, Matrix.range_cons, Set.pair_comm]
    rw [hV_eq] at hxV
    rcases Submodule.mem_span_insert.mp hxV with ⟨c₀, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c₁, rfl⟩
    have h0 : (c₀ • v₀ + c₁ • v₁) 0 = c₀ := by simp [v₀, v₁, EuclideanSpace.single]
    have h1 : (c₀ • v₀ + c₁ • v₁) 1 = c₀ := by simp [v₀, v₁, EuclideanSpace.single]
    have h2 : (c₀ • v₀ + c₁ • v₁) 2 = c₁ := by simp [v₀, v₁, EuclideanSpace.single]
    have hnorm_eq : c₀ ^ 2 + c₀ ^ 2 + c₁ ^ 2 = 1 := by
      have hsq : ‖c₀ • v₀ + c₁ • v₁‖ ^ 2 = 1 := by rw [hx_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simp only [Fin.sum_univ_three] at hsq
      rw [h0, h1, h2] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hquad_eq : RCLike.re ⟪B.toEuclideanLin (c₀ • v₀ + c₁ • v₁), c₀ • v₀ + c₁ • v₁⟫_ℝ =
        14 * c₀ ^ 2 + 8 * c₁ ^ 2 := by
      have hinner : RCLike.re ⟪B.toEuclideanLin (c₀ • v₀ + c₁ • v₁), c₀ • v₀ + c₁ • v₁⟫_ℝ =
          (c₀ • v₀ + c₁ • v₁).ofLp ⬝ᵥ B *ᵥ (c₀ • v₀ + c₁ • v₁).ofLp := by
        simp only [RCLike.re_to_real, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply,
          conj_trivial, dotProduct]
      rw [hinner, hB_quad, h0, h1, h2]
      ring
    change RCLike.re ⟪B.toEuclideanLin (c₀ • v₀ + c₁ • v₁), c₀ • v₀ + c₁ • v₁⟫_ℝ ≤
      hB.isHermitian.eigenvalues₀ ⟨1, by decide⟩ at hx_le
    rw [hquad_eq] at hx_le
    nlinarith [sq_nonneg c₁]
  have hB1_le : hB.isHermitian.eigenvalues₀ ⟨1, by decide⟩ ≤ 7 := by
    set w₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    set w₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    set w : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![w₀, w₁]
    have hw_ortho : Pairwise fun i j : Fin 2 ↦ ⟪w i, w j⟫_ℝ = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [w, w₀, w₁, EuclideanSpace.single, PiLp.inner_apply]
    have hw_ne : ∀ i : Fin 2, w i ≠ 0 := by
      intro i hi
      fin_cases i
      · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hi
        simp [w, w₀, EuclideanSpace.single] at h0
      · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hi
        simp [w, w₁, EuclideanSpace.single] at h1
    have hw_li : LinearIndependent ℝ w :=
      linearIndependent_of_ne_zero_of_inner_eq_zero hw_ne hw_ortho
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (Set.range w)
    have hW_dim : Module.finrank ℝ W = (⟨1, by decide⟩ : Fin 3).1 + 1 := by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin]
    have hTneg := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian.neg
    obtain ⟨x, hxW, hx_norm, hx_le⟩ :=
      hTneg.exists_unit_vector_re_inner_le_eigenvalue
        finrank_euclideanSpace ⟨1, by decide⟩ W hW_dim
    have hW_eq : W = Submodule.span ℝ ({w₀, w₁} : Set (EuclideanSpace ℝ (Fin 3))) := by
      simp [W, w, Matrix.range_cons, Set.pair_comm]
    rw [hW_eq] at hxW
    rcases Submodule.mem_span_insert.mp hxW with ⟨c₀, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c₁, rfl⟩
    have h0 : (c₀ • w₀ + c₁ • w₁) 0 = c₀ := by simp [w₀, w₁, EuclideanSpace.single]
    have h1 : (c₀ • w₀ + c₁ • w₁) 1 = c₁ := by simp [w₀, w₁, EuclideanSpace.single]
    have h2 : (c₀ • w₀ + c₁ • w₁) 2 = 0 := by simp [w₀, w₁, EuclideanSpace.single]
    have hnorm_eq : c₀ ^ 2 + c₁ ^ 2 = 1 := by
      have hsq : ‖c₀ • w₀ + c₁ • w₁‖ ^ 2 = 1 := by rw [hx_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simp only [Fin.sum_univ_three] at hsq
      rw [h0, h1, h2] at hsq
      simpa only [Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] using hsq
    have hquad_eq : RCLike.re ⟪(-B).toEuclideanLin (c₀ • w₀ + c₁ • w₁),
        c₀ • w₀ + c₁ • w₁⟫_ℝ = -(5 * c₀ ^ 2 + 4 * c₀ * c₁ + 5 * c₁ ^ 2) := by
      have hinner : RCLike.re ⟪(-B).toEuclideanLin (c₀ • w₀ + c₁ • w₁), c₀ • w₀ + c₁ • w₁⟫_ℝ =
          -((c₀ • w₀ + c₁ • w₁).ofLp ⬝ᵥ B *ᵥ (c₀ • w₀ + c₁ • w₁).ofLp) := by
        simp only [RCLike.re_to_real, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply,
          conj_trivial, Matrix.neg_mulVec, Pi.neg_apply, dotProduct, mul_neg,
          Finset.sum_neg_distrib]
      rw [hinner, hB_quad, h0, h1, h2]
      ring
    have heig_neg : hB.isHermitian.neg.eigenvalues₀ ⟨1, by decide⟩ =
        -hB.isHermitian.eigenvalues₀ ⟨1, by decide⟩ := by
      have hrev : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3))).rev = ⟨1, by decide⟩ :=
        Fin.ext (by decide)
      rw [← hB.isHermitian.neg.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨1, by decide⟩,
        hB.isHermitian.eigenvaluesInc_neg, hrev,
        hB.isHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨1, by decide⟩]
    change RCLike.re ⟪(-B).toEuclideanLin (c₀ • w₀ + c₁ • w₁), c₀ • w₀ + c₁ • w₁⟫_ℝ ≤
      hB.isHermitian.neg.eigenvalues₀ ⟨1, by decide⟩ at hx_le
    rw [hquad_eq, heig_neg] at hx_le
    nlinarith [sq_nonneg (c₀ - c₁)]
  have hB1 : hB.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 7 := le_antisymm hB1_le hB1_ge
  exact ⟨hA, hA_pd, hA1, hB1, by rw [hA1, hB1]; norm_num⟩

end Witnesses

end Matrix
