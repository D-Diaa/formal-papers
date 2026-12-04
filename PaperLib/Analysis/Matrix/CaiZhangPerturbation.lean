module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

/-!
# Cai–Zhang One-Sided Singular Subspace Perturbation

One-sided (unilateral) left singular subspace perturbation theory of Cai and Zhang (2018) for
rectangular finite real matrices, extending
`PaperLib.Analysis.Matrix.SingularSubspacePerturbation` inside `namespace Matrix`.

## Main declarations

* `Matrix.caiZhang_leftSingularSubspace_bound`: Cai–Zhang (2018) one-sided left singular subspace
  perturbation theorem separating the row-space and column-space perturbation norms `z₂₁` and `z₁₂`.
* `Matrix.caiZhang_rank_r_leftSingularSubspace_bound`: rank-`r` spectral-gap corollary bounding
  `spectralNorm (Utilde * Utildeᵀ - Uhat * Uhatᵀ)` by
  `4 * spectralNorm (E * Vtilde) / σ_{r-1}(A) + 8 * spectralNorm E ^ 2 / σ_{r-1}(A) ^ 2`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Matrix

section CaiZhang

variable {m n s₁ s₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [DecidableEq s₂]

private theorem mul_toEuclideanLin_eq {l k p : Type*} [Fintype k] [DecidableEq k] [Fintype p]
    [DecidableEq p] (A : Matrix l k ℝ) (B : Matrix k p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply {k : Type*} [Fintype k] [DecidableEq k]
    (x : EuclideanSpace ℝ k) : (1 : Matrix k k ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem inner_toEuclideanLin_transpose {k p : Type*} [Fintype k] [DecidableEq k]
    [Fintype p] [DecidableEq p] (A : Matrix k p ℝ)
    (x : EuclideanSpace ℝ p) (y : EuclideanSpace ℝ k) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem spectralNorm_sq_le_add_of_compl {r : ℕ} {q : Type*} [Fintype q] [DecidableEq q]
    {U : Matrix m (Fin r) ℝ} {U_perp : Matrix m s₁ ℝ}
    (hU : U.IsOrthonormalCols) (hUp : U_perp.IsOrthonormalCols)
    (horth : Uᵀ * U_perp = 0) (hsum : U * Uᵀ + U_perp * U_perpᵀ = 1) (W : Matrix m q ℝ) :
    spectralNorm W ^ 2 ≤ spectralNorm (Uᵀ * W) ^ 2 + spectralNorm (U_perpᵀ * W) ^ 2 := by
  have hle : spectralNorm W ≤
      Real.sqrt (spectralNorm (Uᵀ * W) ^ 2 + spectralNorm (U_perpᵀ * W) ^ 2) :=
    (spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun v ↦ by
      have hsq : ‖W.toEuclideanLin v‖ ^ 2 ≤
          (Real.sqrt (spectralNorm (Uᵀ * W) ^ 2 + spectralNorm (U_perpᵀ * W) ^ 2) *
            ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hdecomp : W.toEuclideanLin v =
            U.toEuclideanLin ((Uᵀ * W).toEuclideanLin v) +
              U_perp.toEuclideanLin ((U_perpᵀ * W).toEuclideanLin v) := by
          rw [← mul_toEuclideanLin_eq, ← mul_toEuclideanLin_eq, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, ← LinearMap.add_apply, ← map_add, ← Matrix.add_mul, hsum,
            Matrix.one_mul]
        have h0 : ⟪U.toEuclideanLin ((Uᵀ * W).toEuclideanLin v),
            U_perp.toEuclideanLin ((U_perpᵀ * W).toEuclideanLin v)⟫_ℝ = 0 := by
          rw [inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq, horth, map_zero,
            LinearMap.zero_apply, inner_zero_right]
        rw [hdecomp, norm_add_sq_real, h0, mul_zero, add_zero, hU.norm_toEuclideanLin,
          hUp.norm_toEuclideanLin, add_mul]
        gcongr <;>
          (rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_toEuclideanLin_le_spectralNorm _ v) 2)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact (pow_le_pow_left₀ (spectralNorm_nonneg _) hle 2).trans_eq (Real.sq_sqrt (by positivity))

/-- **Cai–Zhang (2018) one-sided left singular subspace perturbation theorem**: for `Ahat`,
orthonormal `U : Matrix m (Fin r) ℝ`, `V : Matrix n (Fin r) ℝ` with complements `U_perp`,
`V_perp`, and top-`r` left singular basis `Uhat` of `Ahat`, put `α = σ_{r-1}(Uᵀ Ahat V)`,
`β = ‖U_perpᵀ Ahat V_perp‖`, `z21 = ‖U_perpᵀ Ahat V‖`, `z12 = ‖Uᵀ Ahat V_perp‖`. If
`β ^ 2 + min (z21 ^ 2) (z12 ^ 2) < α ^ 2`, then
`spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤ (α * z21 + β * z12) /
(α ^ 2 - β ^ 2 - min (z21 ^ 2) (z12 ^ 2))`. -/
theorem caiZhang_leftSingularSubspace_bound {r : ℕ} (hr : 1 ≤ r) (Ahat : Matrix m n ℝ)
    {U Uhat : Matrix m (Fin r) ℝ} {U_perp : Matrix m s₁ ℝ}
    {V : Matrix n (Fin r) ℝ} {V_perp : Matrix n s₂ ℝ}
    (hU : U.IsOrthonormalCols) (hUp : U_perp.IsOrthonormalCols)
    (hUorth : Uᵀ * U_perp = 0) (hUsum : U * Uᵀ + U_perp * U_perpᵀ = 1)
    (hV : V.IsOrthonormalCols) (hVp : V_perp.IsOrthonormalCols)
    (hVorth : Vᵀ * V_perp = 0) (hVsum : V * Vᵀ + V_perp * V_perpᵀ = 1)
    (hUhat : IsTopLeftSingularBasis Ahat r Uhat)
    (hgap : spectralNorm (U_perpᵀ * Ahat * V_perp) ^ 2 +
        min (spectralNorm (U_perpᵀ * Ahat * V) ^ 2) (spectralNorm (Uᵀ * Ahat * V_perp) ^ 2) <
      (Uᵀ * Ahat * V).singularValue (r - 1) ^ 2) :
    spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
      ((Uᵀ * Ahat * V).singularValue (r - 1) * spectralNorm (U_perpᵀ * Ahat * V) +
        spectralNorm (U_perpᵀ * Ahat * V_perp) * spectralNorm (Uᵀ * Ahat * V_perp)) /
      ((Uᵀ * Ahat * V).singularValue (r - 1) ^ 2 -
        spectralNorm (U_perpᵀ * Ahat * V_perp) ^ 2 -
        min (spectralNorm (U_perpᵀ * Ahat * V) ^ 2)
          (spectralNorm (Uᵀ * Ahat * V_perp) ^ 2)) := by
  set M₁₁ := Uᵀ * Ahat * V; set M₁₂ := Uᵀ * Ahat * V_perp
  set M₂₁ := U_perpᵀ * Ahat * V; set M₂₂ := U_perpᵀ * Ahat * V_perp
  set α := M₁₁.singularValue (r - 1); set β := spectralNorm M₂₂
  set z21 := spectralNorm M₂₁; set z12 := spectralNorm M₁₂; set γ := Ahat.singularValue r
  have hα_nonneg : 0 ≤ α := M₁₁.singularValue_nonneg (r - 1)
  have hα_pos : 0 < α := by
    have : 0 < α ^ 2 := lt_of_le_of_lt
      (add_nonneg (sq_nonneg β) (le_min (sq_nonneg z21) (sq_nonneg z12))) hgap
    nlinarith
  have hden_pos : 0 < α ^ 2 - β ^ 2 - min (z21 ^ 2) (z12 ^ 2) := by linarith
  -- Step 1: Bound `γ ^ 2 ≤ β ^ 2 + min (z21 ^ 2) (z12 ^ 2)`.
  have hγ_le_12 : γ ^ 2 ≤ β ^ 2 + z12 ^ 2 := by
    have hrk : (Ahat * (V * Vᵀ)).rank ≤ r := (Matrix.rank_mul_le_right _ _).trans <|
      (Matrix.rank_mul_le_left _ _).trans_eq (by rw [hV.rank_eq_card, Fintype.card_fin])
    have hsub : Ahat - Ahat * (V * Vᵀ) = (Ahat * V_perp) * V_perpᵀ := by
      calc Ahat - Ahat * (V * Vᵀ) = Ahat * (1 - V * Vᵀ) := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = Ahat * (V_perp * V_perpᵀ) := by rw [eq_sub_of_add_eq' hVsum]
        _ = (Ahat * V_perp) * V_perpᵀ := (Matrix.mul_assoc _ _ _).symm
    have hγ_le : γ ≤ spectralNorm (Ahat * V_perp) := by
      have hw := abs_singularValue_sub_le Ahat (Ahat * (V * Vᵀ)) r
      rwa [singularValue_eq_zero_of_rank_le hrk, sub_zero,
        abs_of_nonneg (Ahat.singularValue_nonneg r), hsub,
        hVp.spectralNorm_mul_transpose_right] at hw
    have hpyth := spectralNorm_sq_le_add_of_compl hU hUp hUorth hUsum (Ahat * V_perp)
    rw [show Uᵀ * (Ahat * V_perp) = M₁₂ by simp only [M₁₂, Matrix.mul_assoc],
      show U_perpᵀ * (Ahat * V_perp) = M₂₂ by simp only [M₂₂, Matrix.mul_assoc]] at hpyth
    exact (pow_le_pow_left₀ (Ahat.singularValue_nonneg r) hγ_le 2).trans
      (hpyth.trans_eq (add_comm _ _))
  have hγ_le_21 : γ ^ 2 ≤ β ^ 2 + z21 ^ 2 := by
    have hrk : ((U * Uᵀ) * Ahat).rank ≤ r := (Matrix.rank_mul_le_left _ _).trans <|
      (Matrix.rank_mul_le_left _ _).trans_eq (by rw [hU.rank_eq_card, Fintype.card_fin])
    have hsub : Ahat - (U * Uᵀ) * Ahat = U_perp * (U_perpᵀ * Ahat) := by
      calc Ahat - (U * Uᵀ) * Ahat = (1 - U * Uᵀ) * Ahat := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = (U_perp * U_perpᵀ) * Ahat := by rw [eq_sub_of_add_eq' hUsum]
        _ = U_perp * (U_perpᵀ * Ahat) := Matrix.mul_assoc _ _ _
    have hγ_le : γ ≤ spectralNorm (Ahatᵀ * U_perp) := by
      have hw := abs_singularValue_sub_le Ahat ((U * Uᵀ) * Ahat) r
      rwa [singularValue_eq_zero_of_rank_le hrk, sub_zero,
        abs_of_nonneg (Ahat.singularValue_nonneg r), hsub, hUp.spectralNorm_mul_left,
        ← spectralNorm_transpose, transpose_mul, transpose_transpose] at hw
    have hpyth := spectralNorm_sq_le_add_of_compl hV hVp hVorth hVsum (Ahatᵀ * U_perp)
    have h1 : spectralNorm (Vᵀ * (Ahatᵀ * U_perp)) = z21 := by
      rw [← spectralNorm_transpose, transpose_mul, transpose_mul, transpose_transpose,
        transpose_transpose]
    have h2 : spectralNorm (V_perpᵀ * (Ahatᵀ * U_perp)) = β := by
      rw [← spectralNorm_transpose, transpose_mul, transpose_mul, transpose_transpose,
        transpose_transpose]
    rw [h1, h2] at hpyth
    exact (pow_le_pow_left₀ (Ahat.singularValue_nonneg r) hγ_le 2).trans
      (hpyth.trans_eq (add_comm _ _))
  have hγ_sq : γ ^ 2 ≤ β ^ 2 + min (z21 ^ 2) (z12 ^ 2) := by
    rw [add_min]; exact le_min hγ_le_21 hγ_le_12
  -- Step 2: Orthogonal complement `Uhat_perp` and spectral diagonalization of `S`.
  obtain ⟨Uhat_perp, hUhp, hUhorth, hUhsum⟩ := exists_isOrthonormalCols_compl_of_fintype hUhat.1
  rw [spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hU hUhat.1 hUhp hUhsum]
  set X := Uhat_perpᵀ * U
  set S : Matrix (Fin r) (Fin r) ℝ := M₁₁ * M₁₁ᵀ + M₁₂ * M₁₂ᵀ
  set T := Uhat_perpᵀ * Ahat * Ahatᵀ * Uhat_perp
  have hS_inner : ∀ x : EuclideanSpace ℝ (Fin r), ⟪x, S.toEuclideanLin x⟫_ℝ =
      ‖M₁₁ᵀ.toEuclideanLin x‖ ^ 2 + ‖M₁₂ᵀ.toEuclideanLin x‖ ^ 2 := fun x ↦ by
    simp only [S, map_add, LinearMap.add_apply, inner_add_right]
    congr 1 <;>
      rw [mul_toEuclideanLin_eq, real_inner_comm, inner_toEuclideanLin_transpose,
        real_inner_self_eq_norm_sq]
  have hS_quad : ∀ x : EuclideanSpace ℝ (Fin r),
      α ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ := fun x ↦ by
    rw [hS_inner x]
    have hlow : α * ‖x‖ ≤ ‖M₁₁ᵀ.toEuclideanLin x‖ := by
      simpa only [α, singularValue_transpose] using
        singularValue_min_mul_norm_le_norm_apply hr M₁₁ᵀ x
    calc α ^ 2 * ‖x‖ ^ 2 = (α * ‖x‖) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ ‖M₁₁ᵀ.toEuclideanLin x‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hα_nonneg (norm_nonneg _)) hlow 2
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨S_sqrt, S_inv_sqrt, S_inv, hS_sqrt_symm, hS_inv_sqrt_symm, hS_mul_inv_sqrt,
    hS_inv_mul_sqrt, _, _, hS_inv_sqrt_S, hS_inv_sqrt_norm, hS_inv_norm, hS_sqrt_low⟩ :=
    exists_sqrt_inv_of_quad_ge hα_pos (by simp [S, transpose_add, transpose_mul]) hS_quad
  -- Step 3: Norm bounds on `M₁₁ᵀ * S_inv_sqrt`, `M₁₂ᵀ * S_inv_sqrt`, and `T`.
  have hM11_S : spectralNorm (M₁₁ᵀ * S_inv_sqrt) ≤ 1 :=
    (spectralNorm_le_iff zero_le_one).mpr fun v ↦ by
      rw [one_mul]
      have hsum_sq : ‖M₁₁ᵀ.toEuclideanLin (S_inv_sqrt.toEuclideanLin v)‖ ^ 2 +
          ‖M₁₂ᵀ.toEuclideanLin (S_inv_sqrt.toEuclideanLin v)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← hS_inner (S_inv_sqrt.toEuclideanLin v), inner_toEuclideanLin_transpose,
          ← mul_toEuclideanLin_eq S S_inv_sqrt v, ← mul_toEuclideanLin_eq S_inv_sqrtᵀ _ v,
          ← Matrix.mul_assoc S_inv_sqrtᵀ S S_inv_sqrt, hS_inv_sqrt_S,
          one_toEuclideanLin_apply, real_inner_self_eq_norm_sq]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [mul_toEuclideanLin_eq]
        nlinarith [sq_nonneg ‖M₁₂ᵀ.toEuclideanLin (S_inv_sqrt.toEuclideanLin v)‖]
  have hM12_S : spectralNorm (M₁₂ᵀ * S_inv_sqrt) ≤ z12 * α⁻¹ :=
    (spectralNorm_mul_le _ _).trans <| by
      rw [spectralNorm_transpose]; exact mul_le_mul_of_nonneg_left hS_inv_sqrt_norm (norm_nonneg _)
  have hT_norm : spectralNorm T ≤ γ ^ 2 := by
    rw [show T = (Ahatᵀ * Uhat_perp)ᵀ * (Ahatᵀ * Uhat_perp) by
      simp only [T, transpose_mul, transpose_transpose, Matrix.mul_assoc],
      spectralNorm_transpose_mul_self]
    refine pow_le_pow_left₀ (spectralNorm_nonneg _)
      ((spectralNorm_le_iff (Ahat.singularValue_nonneg r)).mpr fun w ↦ ?_) 2
    rw [mul_toEuclideanLin_eq]
    exact (hUhat.2.2.2 _ fun _ ⟨y, hy⟩ ↦ by
      rw [← hy, inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq, hUhorth, map_zero,
        LinearMap.zero_apply, inner_zero_right]).trans_eq (by rw [hUhp.norm_toEuclideanLin])
  -- Step 4: Sylvester identity `(X - T * X * S_inv) * S_sqrt = -(Uhat_perpᵀ * U_perp) * (...)`.
  have hUhp_inv : Uhat_perpᵀ * Ahat * Ahatᵀ * Uhat = 0 := by
    apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro y
    obtain ⟨z, hz⟩ := hUhat.2.1 _ ⟨y, rfl⟩
    rw [show Uhat_perpᵀ * Ahat * Ahatᵀ * Uhat = Uhat_perpᵀ * ((Ahat * Ahatᵀ) * Uhat) by
      simp only [Matrix.mul_assoc], mul_toEuclideanLin_eq, mul_toEuclideanLin_eq, ← hz,
      ← mul_toEuclideanLin_eq, show Uhat_perpᵀ * Uhat = 0 by
        simpa only [transpose_mul, transpose_transpose, transpose_zero] using
          congrArg transpose hUhorth]; simp
  have hTX_eq : T * X = Uhat_perpᵀ * Ahat * Ahatᵀ * U := by
    calc T * X = Uhat_perpᵀ * Ahat * Ahatᵀ * (Uhat_perp * Uhat_perpᵀ) * U := by
          simp only [T, X, Matrix.mul_assoc]
      _ = Uhat_perpᵀ * Ahat * Ahatᵀ * (Uhat * Uhatᵀ + Uhat_perp * Uhat_perpᵀ) * U := by
          rw [Matrix.mul_add, Matrix.add_mul,
            show Uhat_perpᵀ * Ahat * Ahatᵀ * (Uhat * Uhatᵀ) * U = 0 by
              rw [← Matrix.mul_assoc (Uhat_perpᵀ * Ahat * Ahatᵀ), hUhp_inv, Matrix.zero_mul,
                Matrix.zero_mul], zero_add]
      _ = Uhat_perpᵀ * Ahat * Ahatᵀ * U := by rw [hUhsum, Matrix.mul_one]
  have hXS_eq : Uhat_perpᵀ * Ahat * Ahatᵀ * U =
      X * S + (Uhat_perpᵀ * U_perp) * (M₂₁ * M₁₁ᵀ + M₂₂ * M₁₂ᵀ) := by
    rw [show Uhat_perpᵀ * Ahat * Ahatᵀ * U = Uhat_perpᵀ * (U * Uᵀ + U_perp * U_perpᵀ) * Ahat *
        (V * Vᵀ + V_perp * V_perpᵀ) * Ahatᵀ * U by
      rw [hUsum, hVsum, Matrix.mul_one, Matrix.mul_one]]
    simp only [X, S, M₁₁, M₁₂, M₂₁, M₂₂, transpose_mul, transpose_transpose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  have hsylv : (X - T * X * S_inv) * S_sqrt = -((Uhat_perpᵀ * U_perp) *
      (M₂₁ * (M₁₁ᵀ * S_inv_sqrt) + M₂₂ * (M₁₂ᵀ * S_inv_sqrt))) := by
    have hmul := congrArg (· * S_inv_sqrt) (show X * S - T * X =
        -((Uhat_perpᵀ * U_perp) * (M₂₁ * M₁₁ᵀ + M₂₂ * M₁₂ᵀ)) by rw [hTX_eq, hXS_eq]; abel)
    rw [Matrix.sub_mul, Matrix.mul_assoc X S S_inv_sqrt, hS_mul_inv_sqrt, Matrix.neg_mul,
      Matrix.mul_assoc (Uhat_perpᵀ * U_perp), Matrix.add_mul, Matrix.mul_assoc M₂₁,
      Matrix.mul_assoc M₂₂] at hmul
    rwa [Matrix.sub_mul, Matrix.mul_assoc (T * X) S_inv S_sqrt, hS_inv_mul_sqrt]
  -- Step 5: Lower-bound LHS and upper-bound RHS in spectral norm.
  have hLHS : ((α ^ 2 - γ ^ 2) / α) * spectralNorm X ≤
      spectralNorm ((X - T * X * S_inv) * S_sqrt) := by
    set Y := X - T * X * S_inv
    have hYS : α * spectralNorm Y ≤ spectralNorm (Y * S_sqrt) := by
      rw [← le_div_iff₀' hα_pos, ← spectralNorm_transpose Y]
      refine (spectralNorm_le_iff (div_nonneg (spectralNorm_nonneg _) hα_pos.le)).mpr fun v ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀' hα_pos]
      calc α * ‖Yᵀ.toEuclideanLin v‖
          ≤ ‖S_sqrt.toEuclideanLin (Yᵀ.toEuclideanLin v)‖ := hS_sqrt_low _
        _ = ‖(Y * S_sqrt)ᵀ.toEuclideanLin v‖ := by
            rw [transpose_mul, hS_sqrt_symm, mul_toEuclideanLin_eq S_sqrt Yᵀ v]
        _ ≤ spectralNorm (Y * S_sqrt)ᵀ * ‖v‖ := norm_toEuclideanLin_le_spectralNorm _ v
        _ = spectralNorm (Y * S_sqrt) * ‖v‖ := by rw [spectralNorm_transpose]
    have hY_low : (1 - γ ^ 2 * α⁻¹ ^ 2) * spectralNorm X ≤ spectralNorm Y := by
      have htri : spectralNorm X ≤ spectralNorm Y + spectralNorm (T * X * S_inv) := by
        simpa only [Y, sub_add_cancel] using spectralNorm_add_le Y (T * X * S_inv)
      have hTXS : spectralNorm (T * X * S_inv) ≤ γ ^ 2 * α⁻¹ ^ 2 * spectralNorm X := by
        calc spectralNorm (T * X * S_inv) ≤ spectralNorm (T * X) * spectralNorm S_inv :=
              spectralNorm_mul_le _ _
          _ ≤ (spectralNorm T * spectralNorm X) * spectralNorm S_inv :=
              mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
          _ ≤ (γ ^ 2 * spectralNorm X) * α⁻¹ ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hT_norm (spectralNorm_nonneg _)) hS_inv_norm
                (spectralNorm_nonneg _) (mul_nonneg (sq_nonneg _) (spectralNorm_nonneg _))
          _ = γ ^ 2 * α⁻¹ ^ 2 * spectralNorm X := by ring
      linarith
    calc ((α ^ 2 - γ ^ 2) / α) * spectralNorm X
        = α * ((1 - γ ^ 2 * α⁻¹ ^ 2) * spectralNorm X) := by field_simp
      _ ≤ α * spectralNorm Y := mul_le_mul_of_nonneg_left hY_low hα_pos.le
      _ ≤ spectralNorm (Y * S_sqrt) := hYS
  have hRHS : spectralNorm ((X - T * X * S_inv) * S_sqrt) ≤ (α * z21 + β * z12) / α := by
    rw [hsylv, spectralNorm_neg]
    have hUU : spectralNorm (Uhat_perpᵀ * U_perp) ≤ 1 := (spectralNorm_mul_le _ _).trans <| by
      rw [spectralNorm_transpose]
      exact (mul_le_mul hUhp.spectralNorm_le_one hUp.spectralNorm_le_one
        (spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    calc spectralNorm ((Uhat_perpᵀ * U_perp) *
            (M₂₁ * (M₁₁ᵀ * S_inv_sqrt) + M₂₂ * (M₁₂ᵀ * S_inv_sqrt)))
        ≤ spectralNorm (Uhat_perpᵀ * U_perp) * spectralNorm
            (M₂₁ * (M₁₁ᵀ * S_inv_sqrt) + M₂₂ * (M₁₂ᵀ * S_inv_sqrt)) := spectralNorm_mul_le _ _
      _ ≤ 1 * (spectralNorm (M₂₁ * (M₁₁ᵀ * S_inv_sqrt)) +
            spectralNorm (M₂₂ * (M₁₂ᵀ * S_inv_sqrt))) :=
          mul_le_mul hUU (spectralNorm_add_le _ _) (spectralNorm_nonneg _) zero_le_one
      _ ≤ z21 * 1 + β * (z12 * α⁻¹) := by
          rw [one_mul]; exact add_le_add
            ((spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hM11_S (norm_nonneg _)))
            ((spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hM12_S (norm_nonneg _)))
      _ = (α * z21 + β * z12) / α := by field_simp
  have hprod : (α ^ 2 - γ ^ 2) * spectralNorm X ≤ α * z21 + β * z12 := by
    have hmul := mul_le_mul_of_nonneg_left (hLHS.trans hRHS) hα_pos.le
    rwa [show α * ((α ^ 2 - γ ^ 2) / α * spectralNorm X) = (α ^ 2 - γ ^ 2) * spectralNorm X by
        field_simp, show α * ((α * z21 + β * z12) / α) = α * z21 + β * z12 by field_simp] at hmul
  rw [le_div_iff₀' hden_pos]
  exact (mul_le_mul_of_nonneg_right (by linarith) (spectralNorm_nonneg _)).trans hprod

/-- **Rank-`r` Cai–Zhang spectral-gap corollary**: if `A` has rank `r ≥ 1`, `Utilde` and
`Vtilde` have orthonormal columns with `Utilde * Utildeᵀ * A = A` and `A * Vtilde * Vtildeᵀ = A`,
`Uhat` is a top-`r` left singular basis of `A + E`, and `4 * spectralNorm E ≤ σ_{r-1}(A)`, then
`spectralNorm (Utilde * Utildeᵀ - Uhat * Uhatᵀ) ≤ 4 * spectralNorm (E * Vtilde) / σ_{r-1}(A)
+ 8 * spectralNorm E ^ 2 / σ_{r-1}(A) ^ 2`. -/
theorem caiZhang_rank_r_leftSingularSubspace_bound {r : ℕ} (hr : 1 ≤ r)
    {A E : Matrix m n ℝ} (hArank : A.rank = r)
    {Utilde : Matrix m (Fin r) ℝ} {Vtilde : Matrix n (Fin r) ℝ} {Uhat : Matrix m (Fin r) ℝ}
    (hU : Utilde.IsOrthonormalCols) (hUA : Utilde * Utildeᵀ * A = A)
    (hV : Vtilde.IsOrthonormalCols) (hAV : A * Vtilde * Vtildeᵀ = A)
    (hUhat : IsTopLeftSingularBasis (A + E) r Uhat)
    (hgap : 4 * spectralNorm E ≤ A.singularValue (r - 1)) :
    spectralNorm (Utilde * Utildeᵀ - Uhat * Uhatᵀ) ≤
      4 * spectralNorm (E * Vtilde) / A.singularValue (r - 1) +
        8 * spectralNorm E ^ 2 / A.singularValue (r - 1) ^ 2 := by
  obtain ⟨U_perp, hUp, hUorth, hUsum⟩ := exists_isOrthonormalCols_compl_of_fintype hU
  obtain ⟨V_perp, hVp, hVorth, hVsum⟩ := exists_isOrthonormalCols_compl_of_fintype hV
  set σ := A.singularValue (r - 1); set e := spectralNorm E; set ev := spectralNorm (E * Vtilde)
  set α := (Utildeᵀ * (A + E) * Vtilde).singularValue (r - 1)
  set β := spectralNorm (U_perpᵀ * (A + E) * V_perp)
  set z21 := spectralNorm (U_perpᵀ * (A + E) * Vtilde)
  set z12 := spectralNorm (Utildeᵀ * (A + E) * V_perp)
  have hσ_pos : 0 < σ := singularValue_pos_of_lt_rank (by omega)
  have he_nonneg : 0 ≤ e := spectralNorm_nonneg E
  have hev_nonneg : 0 ≤ ev := spectralNorm_nonneg (E * Vtilde)
  have hUpA : U_perpᵀ * A = 0 := by
    rw [← hUA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show U_perpᵀ * Utilde = 0 by
      simpa only [transpose_mul, transpose_transpose, transpose_zero] using
        congrArg transpose hUorth, Matrix.zero_mul, Matrix.zero_mul]
  have hAVp : A * V_perp = 0 := by
    rw [← hAV, Matrix.mul_assoc, Matrix.mul_assoc, hVorth, Matrix.mul_zero, Matrix.mul_zero]
  have hUAV_sv : (Utildeᵀ * A * Vtilde).singularValue (r - 1) = σ := by
    have hA_eq : A = Utilde * (Utildeᵀ * A * Vtilde) * Vtildeᵀ := by
      calc A = Utilde * Utildeᵀ * A * Vtilde * Vtildeᵀ := by rw [hUA, hAV]
        _ = Utilde * (Utildeᵀ * A * Vtilde) * Vtildeᵀ := by simp only [Matrix.mul_assoc]
    conv_rhs => rw [show σ = A.singularValue (r - 1) from rfl, hA_eq]
    rw [hV.singularValue_mul_transpose_right, hU.singularValue_mul_left]
  have hα_bounds : σ - e ≤ α ∧ α ≤ σ + e := by
    have hw := abs_singularValue_sub_le (Utildeᵀ * (A + E) * Vtilde) (Utildeᵀ * A * Vtilde) (r - 1)
    rw [show Utildeᵀ * (A + E) * Vtilde - Utildeᵀ * A * Vtilde = Utildeᵀ * E * Vtilde by
      rw [Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left], hUAV_sv] at hw
    have habs := abs_sub_le_iff.mp (hw.trans (spectralNorm_transpose_mul_mul_le hU hV E))
    exact ⟨by linarith, by linarith⟩
  have hβ_le : β ≤ e := by
    change spectralNorm (U_perpᵀ * (A + E) * V_perp) ≤ e
    rw [Matrix.mul_add, hUpA, zero_add]; exact spectralNorm_transpose_mul_mul_le hUp hVp E
  have hz21_le : z21 ≤ ev := by
    change spectralNorm (U_perpᵀ * (A + E) * Vtilde) ≤ ev
    rw [Matrix.mul_add, hUpA, zero_add, Matrix.mul_assoc]
    exact (spectralNorm_mul_le _ _).trans <| by
      rw [spectralNorm_transpose]
      exact (mul_le_mul_of_nonneg_right hUp.spectralNorm_le_one hev_nonneg).trans_eq (one_mul _)
  have hz12_le : z12 ≤ e := by
    change spectralNorm (Utildeᵀ * (A + E) * V_perp) ≤ e
    rw [Matrix.mul_assoc, Matrix.add_mul, hAVp, zero_add, ← Matrix.mul_assoc]
    exact spectralNorm_transpose_mul_mul_le hU hVp E
  have hβ_sq : β ^ 2 ≤ (1 / 4 * σ) ^ 2 :=
    pow_le_pow_left₀ (spectralNorm_nonneg _) (hβ_le.trans (by linarith)) 2
  have hmin_sq : min (z21 ^ 2) (z12 ^ 2) ≤ (1 / 4 * σ) ^ 2 :=
    (min_le_right _ _).trans (pow_le_pow_left₀ (spectralNorm_nonneg _)
      (hz12_le.trans (by linarith)) 2)
  have hα_sq : (3 / 4 * σ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hden_ge : 7 / 16 * σ ^ 2 ≤ α ^ 2 - β ^ 2 - min (z21 ^ 2) (z12 ^ 2) := by nlinarith
  have hcz_gap : β ^ 2 + min (z21 ^ 2) (z12 ^ 2) < α ^ 2 := by
    linarith [show (0 : ℝ) < 7 / 16 * σ ^ 2 by positivity]
  refine (caiZhang_leftSingularSubspace_bound hr (A + E)
    hU hUp hUorth hUsum hV hVp hVorth hVsum hUhat hcz_gap).trans ?_
  have hnum_le : α * z21 + β * z12 ≤ (5 / 4 * σ) * ev + e ^ 2 := by
    have h1 := mul_le_mul (by linarith : α ≤ 5 / 4 * σ) hz21_le
      (spectralNorm_nonneg _) (by positivity)
    have h2 : β * z12 ≤ e ^ 2 := by
      rw [sq]; exact mul_le_mul hβ_le hz12_le (spectralNorm_nonneg _) he_nonneg
    linarith
  calc (α * z21 + β * z12) / (α ^ 2 - β ^ 2 - min (z21 ^ 2) (z12 ^ 2))
      ≤ ((5 / 4 * σ) * ev + e ^ 2) / (7 / 16 * σ ^ 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 20 / 7 * (ev / σ) + 16 / 7 * (e ^ 2 / σ ^ 2) := by field_simp; ring
    _ ≤ 4 * ev / σ + 8 * e ^ 2 / σ ^ 2 := by
        rw [mul_div_assoc, mul_div_assoc]
        nlinarith [div_nonneg hev_nonneg hσ_pos.le, div_nonneg (sq_nonneg e) (sq_nonneg σ)]

end CaiZhang
end Matrix
