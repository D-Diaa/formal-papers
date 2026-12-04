module

public import PaperLib.Analysis.Matrix.SubGaussianGram

/-!
# Deterministic Unilateral Gram-Based Cai–Zhang Perturbation Bound

Deterministic unilateral $\sin \Theta$ left singular subspace perturbation bound for a rank-$r$
matrix $A$ perturbed by an arbitrary matrix $E$, controlled solely by the projected noise
$\|E V\|$ and the centered sample-Gram deviation $\|E E^\top - c I\|$ (Cai and Zhang 2018).

## Main declarations

* `Matrix.caiZhang_leftSingularSubspace_gram_bound`,
  `Matrix.caiZhang_leftSingularSubspace_gram_zero_noise`,
  `Matrix.caiZhang_leftSingularSubspace_gram_fin_two_witness`.
-/

public section

open Real
open scoped InnerProductSpace Matrix

namespace Matrix

section PrivateHelpers

private theorem toEuclideanLin_coord' {a b : Type*} [Fintype b] [DecidableEq b]
    (A : Matrix a b ℝ) (x : EuclideanSpace ℝ b) (i : a) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private theorem mul_toEuclideanLin_eq' {a b c : Type*} [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) (x : EuclideanSpace ℝ c) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply' {a : Type*} [Fintype a] [DecidableEq a]
    (x : EuclideanSpace ℝ a) : (1 : Matrix a a ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem inner_toEuclideanLin_transpose' {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : Matrix a b ℝ)
    (x : EuclideanSpace ℝ b) (y : EuclideanSpace ℝ a) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem exists_unit_norm_apply_eq_singularValue_min {a b : Type*} [Fintype a]
    [Fintype b] [DecidableEq b] {r : ℕ} (hr : 1 ≤ r) (hrb : Fintype.card b = r)
    (B : Matrix a b ℝ) :
    ∃ x : EuclideanSpace ℝ b, ‖x‖ = 1 ∧ ‖B.toEuclideanLin x‖ = B.singularValue (r - 1) := by
  classical
  let e := B.toEuclideanLin.rightSingularBasis
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ b) = r := by rw [finrank_euclideanSpace, hrb]
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ b)) := ⟨r - 1, by rw [hdim]; omega⟩
  refine ⟨e idx, e.orthonormal.1 idx, ?_⟩
  simpa only [idx, singularValue_def] using B.toEuclideanLin.norm_apply_rightSingularBasis idx

end PrivateHelpers

/-! ### Deterministic Unilateral Gram Perturbation Bound -/

section DeterministicGram

/-- **Deterministic unilateral Gram perturbation bound (Cai–Zhang)**: for `A` of rank `r ≥ 1` with
orthonormal singular bases `U, V` (`U * Uᵀ * A = A`, `A * V * Vᵀ = A`), top-`r` left singular basis
`Uhat` of `A + E`, and centering parameter `c ≥ 0`, if `spectralNorm (E * V) ≤ σ_{r-1}(A) / 8` and
`spectralNorm (E * Eᵀ - c • 1) ≤ σ_{r-1}(A) ^ 2 / 8`, then
`sinThetaSpectralNorm U Uhat ≤ 4 * ((σ_{r-1}(A) + √c) * spectralNorm (E * V) / σ_{r-1}(A)^2 +
spectralNorm (E * Eᵀ - c • 1) / σ_{r-1}(A)^2)`. -/
theorem caiZhang_leftSingularSubspace_gram_bound {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {r : ℕ} (hr : 1 ≤ r) {A E : Matrix m n ℝ} (hArank : A.rank = r)
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {Uhat : Matrix m (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUA : U * Uᵀ * A = A)
    (hV : V.IsOrthonormalCols) (hAV : A * V * Vᵀ = A)
    (hUhat : IsTopLeftSingularBasis (A + E) r Uhat)
    {c : ℝ} (hc : 0 ≤ c)
    (heV : spectralNorm (E * V) ≤ A.singularValue (r - 1) / 8)
    (hg : spectralNorm (E * Eᵀ - c • (1 : Matrix m m ℝ)) ≤ A.singularValue (r - 1) ^ 2 / 8) :
    sinThetaSpectralNorm U Uhat ≤
      4 * ((A.singularValue (r - 1) + Real.sqrt c) * spectralNorm (E * V) /
          A.singularValue (r - 1) ^ 2 +
        spectralNorm (E * Eᵀ - c • (1 : Matrix m m ℝ)) / A.singularValue (r - 1) ^ 2) := by
  set σ := A.singularValue (r - 1)
  set eV := spectralNorm (E * V)
  set g := spectralNorm (E * Eᵀ - c • (1 : Matrix m m ℝ))
  set Ahat := A + E
  set M₁ := Uᵀ * Ahat
  have hσ_pos : 0 < σ := singularValue_pos_of_lt_rank (by omega)
  have heV_nn : 0 ≤ eV := spectralNorm_nonneg _
  have hg_nn : 0 ≤ g := spectralNorm_nonneg _
  have hrn : r ≤ Fintype.card n := by simpa using hV.card_le
  obtain ⟨U_perp, hUp, hUorth, hUsum⟩ := exists_isOrthonormalCols_compl_of_fintype hU
  obtain ⟨V_perp, hVp, hVorth, hVsum⟩ := exists_isOrthonormalCols_compl_of_fintype hV
  have hUpA : U_perpᵀ * A = 0 := by
    rw [← hUA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show U_perpᵀ * U = 0 by
      simpa only [transpose_mul, transpose_transpose, transpose_zero] using
        congrArg transpose hUorth, Matrix.zero_mul, Matrix.zero_mul]
  have hAVp : A * V_perp = 0 := by
    rw [← hAV, Matrix.mul_assoc, Matrix.mul_assoc, hVorth, Matrix.mul_zero, Matrix.mul_zero]
  have hUAV_sv : (Uᵀ * A * V).singularValue (r - 1) = σ := by
    have hA_eq : A = U * (Uᵀ * A * V) * Vᵀ := by
      calc A = U * Uᵀ * A * V * Vᵀ := by rw [hUA, hAV]
        _ = U * (Uᵀ * A * V) * Vᵀ := by simp only [Matrix.mul_assoc]
    conv_rhs => rw [show σ = A.singularValue (r - 1) from rfl, hA_eq]
    rw [hV.singularValue_mul_transpose_right, hU.singularValue_mul_left]
  have hUA_sv : (Uᵀ * A).singularValue (r - 1) = σ := by
    have hA_eq : A = U * (Uᵀ * A) := by rw [← Matrix.mul_assoc, hUA]
    calc (Uᵀ * A).singularValue (r - 1)
        = (U * (Uᵀ * A)).singularValue (r - 1) := (hU.singularValue_mul_left (Uᵀ * A) (r - 1)).symm
      _ = A.singularValue (r - 1) := by rw [← hA_eq]
  have hS₁_quad : ∀ x : EuclideanSpace ℝ (Fin r),
      (c + 39 / 64 * σ ^ 2) * ‖x‖ ^ 2 ≤ ‖M₁ᵀ.toEuclideanLin x‖ ^ 2 := fun x ↦ by
    set u := U.toEuclideanLin x
    have hu_norm : ‖u‖ = ‖x‖ := hU.norm_toEuclideanLin x
    have hM₁_u : M₁ᵀ.toEuclideanLin x = Ahatᵀ.toEuclideanLin u := by
      rw [show M₁ᵀ = Ahatᵀ * U by simp [M₁, transpose_mul], mul_toEuclideanLin_eq']
    have hpyth_v : ‖Ahatᵀ.toEuclideanLin u‖ ^ 2 =
        ‖Vᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)‖ ^ 2 +
          ‖V_perpᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)‖ ^ 2 := by
      have hsplit : Ahatᵀ.toEuclideanLin u =
          V.toEuclideanLin (Vᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)) +
            V_perp.toEuclideanLin (V_perpᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)) := by
        calc Ahatᵀ.toEuclideanLin u
            = (1 : Matrix n n ℝ).toEuclideanLin (Ahatᵀ.toEuclideanLin u) :=
              (one_toEuclideanLin_apply' _).symm
          _ = (V * Vᵀ + V_perp * V_perpᵀ).toEuclideanLin (Ahatᵀ.toEuclideanLin u) := by rw [hVsum]
          _ = V.toEuclideanLin (Vᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)) +
                V_perp.toEuclideanLin (V_perpᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)) := by
              simp only [map_add, LinearMap.add_apply, mul_toEuclideanLin_eq']
      have h0 : ⟪V.toEuclideanLin (Vᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)),
          V_perp.toEuclideanLin (V_perpᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u))⟫_ℝ = 0 := by
        rw [inner_toEuclideanLin_transpose', ← mul_toEuclideanLin_eq' Vᵀ V_perp, hVorth, map_zero,
          LinearMap.zero_apply, inner_zero_right]
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, h0, mul_zero, add_zero, hV.norm_toEuclideanLin, hVp.norm_toEuclideanLin]
    have hV_low : σ * ‖x‖ ≤ ‖Vᵀ.toEuclideanLin (Aᵀ.toEuclideanLin u)‖ := by
      rw [← mul_toEuclideanLin_eq' Vᵀ Aᵀ, show (Vᵀ * Aᵀ).toEuclideanLin u =
          (Uᵀ * A * V)ᵀ.toEuclideanLin x by
        simp only [u, ← mul_toEuclideanLin_eq', transpose_mul, transpose_transpose,
          Matrix.mul_assoc]]
      simpa only [hUAV_sv, singularValue_transpose] using
        singularValue_min_mul_norm_le_norm_apply hr (Uᵀ * A * V)ᵀ x
    have hEV_up : ‖Vᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)‖ ≤ eV * ‖x‖ := by
      rw [← mul_toEuclideanLin_eq' Vᵀ Eᵀ, ← transpose_mul, ← hu_norm]
      simpa only [eV, spectralNorm_transpose] using norm_toEuclideanLin_le_spectralNorm (E * V)ᵀ u
    have h1_low : (σ - eV) * ‖x‖ ≤ ‖Vᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)‖ := by
      have hadd : Vᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u) =
          Vᵀ.toEuclideanLin (Aᵀ.toEuclideanLin u) + Vᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u) := by
        simp [Ahat, transpose_add, map_add]
      rw [hadd]
      have htri := norm_sub_le (Vᵀ.toEuclideanLin (Aᵀ.toEuclideanLin u) +
        Vᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)) (Vᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u))
      simp only [add_sub_cancel_right] at htri
      linarith only [htri, hV_low, hEV_up]
    have h1_sq : (σ ^ 2 - 2 * σ * eV) * ‖x‖ ^ 2 ≤
        ‖Vᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)‖ ^ 2 := by
      have hnn : 0 ≤ (σ - eV) * ‖x‖ := mul_nonneg (by linarith only [heV, hσ_pos]) (norm_nonneg _)
      have hsq := pow_le_pow_left₀ hnn h1_low 2
      have h2 : (σ ^ 2 - 2 * σ * eV) * ‖x‖ ^ 2 ≤ ((σ - eV) * ‖x‖) ^ 2 := by
        nlinarith only [sq_nonneg (eV * ‖x‖)]
      exact h2.trans hsq
    have hVp_eq : V_perpᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u) =
        V_perpᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u) := by
      rw [show Ahatᵀ = Aᵀ + Eᵀ by simp [Ahat, transpose_add], map_add, LinearMap.add_apply,
        map_add, ← mul_toEuclideanLin_eq' V_perpᵀ Aᵀ, ← transpose_mul, hAVp, transpose_zero,
        map_zero, LinearMap.zero_apply, zero_add]
    have hpyth_e : ‖Eᵀ.toEuclideanLin u‖ ^ 2 =
        ‖Vᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)‖ ^ 2 +
          ‖V_perpᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)‖ ^ 2 := by
      have hsplit : Eᵀ.toEuclideanLin u =
          V.toEuclideanLin (Vᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)) +
            V_perp.toEuclideanLin (V_perpᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)) := by
        calc Eᵀ.toEuclideanLin u
            = (1 : Matrix n n ℝ).toEuclideanLin (Eᵀ.toEuclideanLin u) :=
              (one_toEuclideanLin_apply' _).symm
          _ = (V * Vᵀ + V_perp * V_perpᵀ).toEuclideanLin (Eᵀ.toEuclideanLin u) := by rw [hVsum]
          _ = V.toEuclideanLin (Vᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)) +
                V_perp.toEuclideanLin (V_perpᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)) := by
              simp only [map_add, LinearMap.add_apply, mul_toEuclideanLin_eq']
      have h0 : ⟪V.toEuclideanLin (Vᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)),
          V_perp.toEuclideanLin (V_perpᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u))⟫_ℝ = 0 := by
        rw [inner_toEuclideanLin_transpose', ← mul_toEuclideanLin_eq' Vᵀ V_perp, hVorth, map_zero,
          LinearMap.zero_apply, inner_zero_right]
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, h0, mul_zero, add_zero, hV.norm_toEuclideanLin, hVp.norm_toEuclideanLin]
    have hEE_low : (c - g) * ‖x‖ ^ 2 ≤ ‖Eᵀ.toEuclideanLin u‖ ^ 2 := by
      have h1 : ‖Eᵀ.toEuclideanLin u‖ ^ 2 = ⟪u, (E * Eᵀ).toEuclideanLin u⟫_ℝ := by
        rw [mul_toEuclideanLin_eq', real_inner_comm, inner_toEuclideanLin_transpose',
          real_inner_self_eq_norm_sq]
      have h2 : ⟪u, (E * Eᵀ - c • (1 : Matrix m m ℝ)).toEuclideanLin u⟫_ℝ =
          ⟪u, (E * Eᵀ).toEuclideanLin u⟫_ℝ - c * ‖x‖ ^ 2 := by
        rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_smul, LinearMap.smul_apply,
          one_toEuclideanLin_apply', inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
      have h3 : |⟪u, (E * Eᵀ - c • (1 : Matrix m m ℝ)).toEuclideanLin u⟫_ℝ| ≤ g * ‖x‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hu_norm]
        exact (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm _ u)
          (norm_nonneg _)).trans_eq (by rw [hu_norm]; ring)
      have h4 := (abs_le.mp h3).1
      linarith only [h1, h2, h4]
    have h2_sq : (c - g - eV ^ 2) * ‖x‖ ^ 2 ≤
        ‖V_perpᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)‖ ^ 2 := by
      rw [hVp_eq]
      have hev_sq : ‖Vᵀ.toEuclideanLin (Eᵀ.toEuclideanLin u)‖ ^ 2 ≤ eV ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hEV_up 2
      linarith only [hpyth_e, hEE_low, hev_sq]
    rw [hM₁_u, hpyth_v]
    have hcomb : (c + σ ^ 2 - 2 * σ * eV - eV ^ 2 - g) * ‖x‖ ^ 2 ≤
        ‖Vᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)‖ ^ 2 +
          ‖V_perpᵀ.toEuclideanLin (Ahatᵀ.toEuclideanLin u)‖ ^ 2 := by
      linarith only [h1_sq, h2_sq]
    have hcoeff : c + 39 / 64 * σ ^ 2 ≤ c + σ ^ 2 - 2 * σ * eV - eV ^ 2 - g := by
      nlinarith only [heV, heV_nn, hg, hσ_pos]
    exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hcomb
  set α := M₁.singularValue (r - 1)
  have hα_sq_ge : c + 39 / 64 * σ ^ 2 ≤ α ^ 2 := by
    obtain ⟨x, hx_norm, hx_eq⟩ := exists_unit_norm_apply_eq_singularValue_min hr
      (Fintype.card_fin r) M₁ᵀ
    have h := hS₁_quad x
    rw [hx_norm, one_pow, mul_one, hx_eq, singularValue_transpose] at h
    exact h
  have hα_ge : (3 / 4 : ℝ) * σ ≤ α := by
    have hsq : ((3 / 4 : ℝ) * σ) ^ 2 ≤ α ^ 2 := by nlinarith only [hα_sq_ge, hc, sq_nonneg σ]
    exact (sq_le_sq₀ (by positivity) (singularValue_nonneg _ _)).mp hsq
  have hα_pos : 0 < α := by linarith only [hα_ge, hσ_pos]
  have hM₁_rank' : M₁ᵀ.rank = r := by
    have hle : M₁ᵀ.rank ≤ r := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin
    have hge : r ≤ M₁ᵀ.rank := by
      have hlt : r - 1 < M₁ᵀ.rank := (singularValue_pos_iff M₁ᵀ (r - 1)).mp (by
        rw [singularValue_transpose]; exact hα_pos)
      omega
    exact le_antisymm hle hge
  obtain ⟨Vtilde, hVt_top⟩ := exists_isTopLeftSingularBasis M₁ᵀ hrn
  obtain ⟨hVt_orth, hVt_proj⟩ :=
    (isTopLeftSingularBasis_iff_of_rank_eq hM₁_rank' Vtilde).mp hVt_top
  obtain ⟨Vtilde_perp, hVtp, hVt_orthp, hVt_sum⟩ :=
    exists_isOrthonormalCols_compl_of_fintype hVt_orth
  have hz₁₂ : spectralNorm (Uᵀ * Ahat * Vtilde_perp) = 0 := by
    have h0 : M₁ * Vtilde_perp = 0 := by
      have h1 : M₁ * Vtilde * Vtildeᵀ = M₁ := by
        simpa [transpose_mul, transpose_transpose, Matrix.mul_assoc] using
          congrArg transpose hVt_proj
      rw [← h1, Matrix.mul_assoc, hVt_orthp, Matrix.mul_zero]
    change spectralNorm (M₁ * Vtilde_perp) = 0
    rw [h0, spectralNorm_zero]
  have hM₁Vt_sv : (Uᵀ * Ahat * Vtilde).singularValue (r - 1) = α := by
    have h1 : M₁ * Vtilde * Vtildeᵀ = M₁ := by
      simpa [transpose_mul, transpose_transpose, Matrix.mul_assoc] using
        congrArg transpose hVt_proj
    change (M₁ * Vtilde).singularValue (r - 1) = α
    conv_rhs => rw [show α = M₁.singularValue (r - 1) from rfl, ← h1]
    rw [hVt_orth.singularValue_mul_transpose_right]
  have hEEU_norm : spectralNorm (Eᵀ * U) ≤ Real.sqrt (c + g) := by
    refine (sq_le_sq₀ (spectralNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    have hgram : (Eᵀ * U)ᵀ * (Eᵀ * U) = Uᵀ * (E * Eᵀ) * U := by
      simp [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← spectralNorm_transpose_mul_self (Eᵀ * U), hgram]
    have hdecomp : Uᵀ * (E * Eᵀ) * U =
        c • (1 : Matrix (Fin r) (Fin r) ℝ) + Uᵀ * (E * Eᵀ - c • (1 : Matrix m m ℝ)) * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        isOrthonormalCols_iff.mp hU, add_sub_cancel]
    rw [hdecomp]
    refine (spectralNorm_add_le _ _).trans ?_
    have hc_norm : spectralNorm (c • (1 : Matrix (Fin r) (Fin r) ℝ)) ≤ c := by
      refine (spectralNorm_le_iff hc).mpr fun x ↦ ?_
      rw [map_smul, LinearMap.smul_apply, one_toEuclideanLin_apply', norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hc]
    exact add_le_add hc_norm (spectralNorm_transpose_mul_mul_le hU hU _)
  have hα_upper : α ≤ (3 / 2 : ℝ) * (σ + Real.sqrt c) := by
    obtain ⟨x₀, hx₀_norm, hx₀_eq⟩ := exists_unit_norm_apply_eq_singularValue_min hr
      (Fintype.card_fin r) (Uᵀ * A)ᵀ
    have hx₀_sv : ‖(Uᵀ * A)ᵀ.toEuclideanLin x₀‖ = σ := by
      rw [hx₀_eq, singularValue_transpose, hUA_sv]
    have hlow : α ≤ ‖M₁ᵀ.toEuclideanLin x₀‖ := by
      simpa only [α, hx₀_norm, mul_one, singularValue_transpose] using
        singularValue_min_mul_norm_le_norm_apply hr M₁ᵀ x₀
    have htri : ‖M₁ᵀ.toEuclideanLin x₀‖ ≤
        ‖(Uᵀ * A)ᵀ.toEuclideanLin x₀‖ + ‖(Uᵀ * E)ᵀ.toEuclideanLin x₀‖ := by
      rw [show M₁ᵀ = (Uᵀ * A)ᵀ + (Uᵀ * E)ᵀ by simp [M₁, Ahat, Matrix.mul_add, transpose_add],
        map_add, LinearMap.add_apply]
      exact norm_add_le _ _
    have hE_up : ‖(Uᵀ * E)ᵀ.toEuclideanLin x₀‖ ≤ Real.sqrt (c + g) := by
      rw [transpose_mul, transpose_transpose]
      simpa only [hx₀_norm, mul_one] using
        (norm_toEuclideanLin_le_spectralNorm (Eᵀ * U) x₀).trans
          (mul_le_mul_of_nonneg_right hEEU_norm (norm_nonneg _))
    have hsqrt_cg : Real.sqrt (c + g) ≤ Real.sqrt c + Real.sqrt g := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt hc, Real.sq_sqrt hg_nn]
      nlinarith only [Real.sqrt_nonneg c, Real.sqrt_nonneg g]
    have hsqrt_g : Real.sqrt g ≤ (3 / 8 : ℝ) * σ := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt hg_nn]; nlinarith only [hg, sq_nonneg σ]
    linarith only [hlow, htri, hx₀_sv, hE_up, hsqrt_cg, hsqrt_g, Real.sqrt_nonneg c, hσ_pos]
  set β := spectralNorm (U_perpᵀ * Ahat * Vtilde_perp)
  have hβ_sq_le : β ^ 2 ≤ c + g := by
    have hβ_eq : U_perpᵀ * Ahat * Vtilde_perp = U_perpᵀ * E * Vtilde_perp := by
      rw [show Ahat = A + E from rfl, Matrix.mul_add, Matrix.add_mul, hUpA, Matrix.zero_mul,
        zero_add]
    have hβ_le : β ≤ spectralNorm (U_perpᵀ * E) := by
      dsimp only [β]; rw [hβ_eq]
      exact (spectralNorm_mul_le _ _).trans
        (mul_le_of_le_one_right (spectralNorm_nonneg _) hVtp.spectralNorm_le_one)
    have hsq_le : spectralNorm (U_perpᵀ * E) ^ 2 ≤ c + g := by
      have hgram : (Eᵀ * U_perp)ᵀ * (Eᵀ * U_perp) = U_perpᵀ * (E * Eᵀ) * U_perp := by
        simp [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [← spectralNorm_transpose (U_perpᵀ * E), transpose_mul, transpose_transpose,
        ← spectralNorm_transpose_mul_self, hgram]
      have hdecomp : U_perpᵀ * (E * Eᵀ) * U_perp =
          c • (1 : Matrix (Fin (Fintype.card m - Fintype.card (Fin r)))
            (Fin (Fintype.card m - Fintype.card (Fin r))) ℝ) +
          U_perpᵀ * (E * Eᵀ - c • (1 : Matrix m m ℝ)) * U_perp := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          isOrthonormalCols_iff.mp hUp, add_sub_cancel]
      rw [hdecomp]
      refine (spectralNorm_add_le _ _).trans ?_
      have hc_norm : spectralNorm (c • (1 : Matrix (Fin (Fintype.card m - Fintype.card (Fin r)))
          (Fin (Fintype.card m - Fintype.card (Fin r))) ℝ)) ≤ c := by
        refine (spectralNorm_le_iff hc).mpr fun x ↦ ?_
        rw [map_smul, LinearMap.smul_apply, one_toEuclideanLin_apply', norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hc]
      exact add_le_add hc_norm (spectralNorm_transpose_mul_mul_le hUp hUp _)
    exact (pow_le_pow_left₀ (spectralNorm_nonneg _) hβ_le 2).trans hsq_le
  have hden_ge : 31 / 64 * σ ^ 2 ≤ α ^ 2 - β ^ 2 := by linarith only [hα_sq_ge, hβ_sq_le, hg]
  have hgap : spectralNorm (U_perpᵀ * Ahat * Vtilde_perp) ^ 2 +
      min (spectralNorm (U_perpᵀ * Ahat * Vtilde) ^ 2)
        (spectralNorm (Uᵀ * Ahat * Vtilde_perp) ^ 2) <
      (Uᵀ * Ahat * Vtilde).singularValue (r - 1) ^ 2 := by
    rw [hz₁₂, zero_pow two_ne_zero, min_eq_right (sq_nonneg _), add_zero, hM₁Vt_sv]
    nlinarith only [hden_ge, sq_pos_of_pos hσ_pos]
  let S₁ : Matrix (Fin r) (Fin r) ℝ := M₁ * M₁ᵀ
  have hS₁_symm : S₁ᵀ = S₁ := by dsimp [S₁]; simp [transpose_mul]
  have hS₁_inner : ∀ x : EuclideanSpace ℝ (Fin r),
      α ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S₁.toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hS₁_eq : S₁ = (M₁ᵀ)ᵀ * M₁ᵀ := by dsimp [S₁]; rw [transpose_transpose]
    have h1 : ⟪x, S₁.toEuclideanLin x⟫_ℝ = ‖M₁ᵀ.toEuclideanLin x‖ ^ 2 := by
      rw [hS₁_eq, mul_toEuclideanLin_eq', real_inner_comm,
        inner_toEuclideanLin_transpose' (M₁ᵀ)ᵀ (M₁ᵀ.toEuclideanLin x) x,
        transpose_transpose, real_inner_self_eq_norm_sq]
    rw [h1, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      simpa only [α, singularValue_transpose] using
        singularValue_min_mul_norm_le_norm_apply hr M₁ᵀ x) 2
  obtain ⟨S_sqrt, S_inv_sqrt, _, _, _, _, _, _, hS_inv_mul_sqrt, hS_inv_S, hS_inv_norm, _, _⟩ :=
    exists_sqrt_inv_of_quad_ge hα_pos hS₁_symm hS₁_inner
  let W : Matrix n (Fin r) ℝ := M₁ᵀ * S_inv_sqrt
  have hW_orth : W.IsOrthonormalCols := isOrthonormalCols_iff.mpr <| by
    simpa only [W, S₁, transpose_mul, transpose_transpose, Matrix.mul_assoc] using hS_inv_S
  have hW_proj : Vtilde * Vtildeᵀ = W * Wᵀ := by
    have hclm : LinearMap.toContinuousLinearMap (Vtilde * Vtildeᵀ).toEuclideanLin =
        LinearMap.toContinuousLinearMap (W * Wᵀ).toEuclideanLin := by
      rw [hVt_orth.toEuclideanLin_mul_transpose_eq_starProjection,
        hW_orth.toEuclideanLin_mul_transpose_eq_starProjection]
      congr 1
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · have h_m_le_v :
            LinearMap.range M₁ᵀ.toEuclideanLin ≤ LinearMap.range Vtilde.toEuclideanLin := by
          rintro _ ⟨y, rfl⟩
          exact ⟨(Vtildeᵀ * M₁ᵀ).toEuclideanLin y, by
            rw [← mul_toEuclideanLin_eq', ← Matrix.mul_assoc, hVt_proj]⟩
        have h_eq_m : LinearMap.range Vtilde.toEuclideanLin =
            LinearMap.range M₁ᵀ.toEuclideanLin :=
          (Submodule.eq_of_le_of_finrank_eq h_m_le_v
            ((Matrix.rank_eq_finrank_range_toEuclideanLin (𝕜 := ℝ) M₁ᵀ).symm.trans
              (hM₁_rank'.trans ((Fintype.card_fin r).symm.trans
                (hVt_orth.rank_eq_card.symm.trans
                  (Matrix.rank_eq_finrank_range_toEuclideanLin (𝕜 := ℝ) Vtilde)))))).symm
        rw [h_eq_m]
        rintro _ ⟨y, rfl⟩
        exact ⟨S_sqrt.toEuclideanLin y, by
          rw [← mul_toEuclideanLin_eq', show W * S_sqrt = M₁ᵀ by
            rw [Matrix.mul_assoc, hS_inv_mul_sqrt, Matrix.mul_one]]⟩
      · exact (Matrix.rank_eq_finrank_range_toEuclideanLin (𝕜 := ℝ) Vtilde).symm.trans
          (hVt_orth.rank_eq_card.trans (hW_orth.rank_eq_card.symm.trans
            (Matrix.rank_eq_finrank_range_toEuclideanLin (𝕜 := ℝ) W)))
    exact Matrix.toEuclideanLin.injective (congrArg ContinuousLinearMap.toLinearMap hclm)
  have hz₂₁_le : spectralNorm (U_perpᵀ * Ahat * Vtilde) ≤ 7 / 6 * eV + g * α⁻¹ := by
    have h1 : U_perpᵀ * Ahat * Vtilde = U_perpᵀ * E * Vtilde := by
      rw [show Ahat = A + E from rfl, Matrix.mul_add, Matrix.add_mul, hUpA, Matrix.zero_mul,
        zero_add]
    have h2 : spectralNorm (U_perpᵀ * E * Vtilde) = spectralNorm (U_perpᵀ * E * W) := by
      calc spectralNorm (U_perpᵀ * E * Vtilde)
          = spectralNorm (U_perpᵀ * E * (Vtilde * Vtildeᵀ)) := by
            rw [← Matrix.mul_assoc, hVt_orth.spectralNorm_mul_transpose_right]
        _ = spectralNorm (U_perpᵀ * E * (W * Wᵀ)) := by rw [hW_proj]
        _ = spectralNorm (U_perpᵀ * E * W) := by
            rw [← Matrix.mul_assoc, hW_orth.spectralNorm_mul_transpose_right]
    have hW_split : U_perpᵀ * E * W =
        (U_perpᵀ * E * V) * (Vᵀ * Aᵀ * U * S_inv_sqrt) +
          (U_perpᵀ * (E * Eᵀ - c • (1 : Matrix m m ℝ)) * U) * S_inv_sqrt := by
      have hUorth' : U_perpᵀ * U = 0 := by
        simpa only [transpose_mul, transpose_transpose, transpose_zero] using
          congrArg transpose hUorth
      have hV_id : E * (Aᵀ * U) = (E * V) * (Vᵀ * Aᵀ * U) := by
        have hAVt : V * Vᵀ * Aᵀ = Aᵀ := by
          simpa [transpose_mul, transpose_transpose, Matrix.mul_assoc] using
            congrArg transpose hAV
        conv_lhs => rw [← hAVt]
        simp only [Matrix.mul_assoc]
      have hc0 : U_perpᵀ * (c • (1 : Matrix m m ℝ)) * U = 0 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUorth', smul_zero]
      calc U_perpᵀ * E * W
          = U_perpᵀ * E * ((Aᵀ * U + Eᵀ * U) * S_inv_sqrt) := by
            simp [W, M₁, Ahat, Matrix.mul_add, transpose_add, Matrix.mul_assoc]
        _ = U_perpᵀ * (E * (Aᵀ * U)) * S_inv_sqrt +
              U_perpᵀ * (E * Eᵀ) * U * S_inv_sqrt := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = (U_perpᵀ * E * V) * (Vᵀ * Aᵀ * U * S_inv_sqrt) +
              (U_perpᵀ * (E * Eᵀ - c • (1 : Matrix m m ℝ)) * U) * S_inv_sqrt := by
            rw [hV_id, Matrix.mul_sub, Matrix.sub_mul, hc0, sub_zero]
            simp only [Matrix.mul_assoc]
    have hVAt_norm : spectralNorm (Vᵀ * Aᵀ * U * S_inv_sqrt) ≤ 7 / 6 := by
      have hsum_V : Vᵀ * Aᵀ * U * S_inv_sqrt =
          Vᵀ * M₁ᵀ * S_inv_sqrt - Vᵀ * Eᵀ * U * S_inv_sqrt := by
        have hM₁_split : M₁ᵀ = Aᵀ * U + Eᵀ * U := by
          simp [M₁, Ahat, Matrix.mul_add, transpose_add]
        rw [hM₁_split]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_sub_cancel_right]
      have hVM_le : spectralNorm (Vᵀ * M₁ᵀ * S_inv_sqrt) ≤ 1 := by
        have hVt_le : spectralNorm Vᵀ ≤ 1 := by
          simpa only [spectralNorm_transpose] using hV.spectralNorm_le_one
        refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
        rw [one_mul, Matrix.mul_assoc, mul_toEuclideanLin_eq']
        have h3 : ‖Vᵀ.toEuclideanLin ((M₁ᵀ * S_inv_sqrt).toEuclideanLin x)‖ ^ 2 ≤
            ‖(M₁ᵀ * S_inv_sqrt).toEuclideanLin x‖ ^ 2 := by
          have h4 := (spectralNorm_le_iff zero_le_one).mp hVt_le
            ((M₁ᵀ * S_inv_sqrt).toEuclideanLin x)
          rw [one_mul] at h4
          exact pow_le_pow_left₀ (norm_nonneg _) h4 2
        have h5 : ‖(M₁ᵀ * S_inv_sqrt).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
          calc ‖(M₁ᵀ * S_inv_sqrt).toEuclideanLin x‖ ^ 2
              = ⟪(M₁ᵀ * S_inv_sqrt).toEuclideanLin x,
                  (M₁ᵀ * S_inv_sqrt).toEuclideanLin x⟫_ℝ :=
                (real_inner_self_eq_norm_sq _).symm
            _ = ⟪x, (S_inv_sqrtᵀ * S₁ * S_inv_sqrt).toEuclideanLin x⟫_ℝ := by
                rw [mul_toEuclideanLin_eq' M₁ᵀ S_inv_sqrt, inner_toEuclideanLin_transpose' M₁ᵀ,
                  inner_toEuclideanLin_transpose' S_inv_sqrt, ← mul_toEuclideanLin_eq' (M₁ᵀ)ᵀ M₁ᵀ,
                  ← mul_toEuclideanLin_eq' S_inv_sqrtᵀ ((M₁ᵀ)ᵀ * M₁ᵀ),
                  ← mul_toEuclideanLin_eq' (S_inv_sqrtᵀ * ((M₁ᵀ)ᵀ * M₁ᵀ)) S_inv_sqrt,
                  show S_inv_sqrtᵀ * ((M₁ᵀ)ᵀ * M₁ᵀ) * S_inv_sqrt =
                      S_inv_sqrtᵀ * S₁ * S_inv_sqrt by
                    dsimp [S₁]; rw [transpose_transpose, Matrix.mul_assoc]]
            _ = ‖x‖ ^ 2 := by
                rw [hS_inv_S, one_toEuclideanLin_apply', real_inner_self_eq_norm_sq]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h3.trans_eq h5)
      have hVE_le : spectralNorm (Vᵀ * Eᵀ * U * S_inv_sqrt) ≤ eV * α⁻¹ := by
        have hUt_le : spectralNorm Uᵀ ≤ 1 := by
          simpa only [spectralNorm_transpose] using hU.spectralNorm_le_one
        have hVE : spectralNorm (Vᵀ * Eᵀ * U) ≤ eV := by
          rw [← spectralNorm_transpose, transpose_mul, transpose_mul, transpose_transpose,
            transpose_transpose]
          exact (spectralNorm_mul_le _ _).trans
            (mul_le_of_le_one_left (spectralNorm_nonneg _) hUt_le)
        exact (spectralNorm_mul_le _ _).trans (mul_le_mul hVE hS_inv_norm
          (spectralNorm_nonneg _) (spectralNorm_nonneg _))
      have hdiv_le : eV * α⁻¹ ≤ 1 / 6 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hα_pos]
        linarith only [heV, hα_ge, hσ_pos]
      have hsub := spectralNorm_sub_le (Vᵀ * M₁ᵀ * S_inv_sqrt) (Vᵀ * Eᵀ * U * S_inv_sqrt)
      rw [← hsum_V] at hsub
      linarith only [hsub, hVM_le, hVE_le, hdiv_le]
    rw [h1, h2, hW_split]
    refine (spectralNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hUEV : spectralNorm (U_perpᵀ * E * V) ≤ eV := by
        rw [Matrix.mul_assoc]
        exact (spectralNorm_mul_le _ _).trans <| by
          rw [spectralNorm_transpose]
          exact mul_le_of_le_one_left (spectralNorm_nonneg _) hUp.spectralNorm_le_one
      exact (spectralNorm_mul_le _ _).trans
        ((mul_le_mul hUEV hVAt_norm (spectralNorm_nonneg _) heV_nn).trans (mul_comm _ _).le)
    · exact (spectralNorm_mul_le _ _).trans (mul_le_mul
        (spectralNorm_transpose_mul_mul_le hUp hU _) hS_inv_norm (spectralNorm_nonneg _) hg_nn)
  have hcz := caiZhang_leftSingularSubspace_bound hr Ahat hU hUp hUorth hUsum hVt_orth hVtp
    hVt_orthp hVt_sum hUhat hgap
  rw [sinThetaSpectralNorm_def]
  refine hcz.trans ?_
  rw [hz₁₂, zero_pow two_ne_zero, mul_zero, add_zero, min_eq_right (sq_nonneg _), sub_zero,
    hM₁Vt_sv]
  have hnum : α * spectralNorm (U_perpᵀ * Ahat * Vtilde) ≤
      7 / 4 * (σ + Real.sqrt c) * eV + g := by
    have h1 := mul_le_mul_of_nonneg_left hz₂₁_le hα_pos.le
    rw [mul_add, ← mul_assoc α g α⁻¹, mul_comm α g, mul_assoc g α α⁻¹, mul_inv_cancel₀ hα_pos.ne',
      mul_one] at h1
    have h2 : α * (7 / 6 * eV) ≤ 7 / 4 * (σ + Real.sqrt c) * eV := by
      have hmul := mul_le_mul_of_nonneg_right hα_upper
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 6) heV_nn)
      linarith only [hmul]
    linarith only [h1, h2]
  have hden_pos : 0 < 31 / 64 * σ ^ 2 := by positivity
  have hterm1 : 0 ≤ (σ + Real.sqrt c) * eV / σ ^ 2 :=
    div_nonneg (mul_nonneg (by positivity) heV_nn) (sq_nonneg σ)
  have hterm2 : 0 ≤ g / σ ^ 2 := div_nonneg hg_nn (sq_nonneg σ)
  calc α * spectralNorm (U_perpᵀ * Ahat * Vtilde) / (α ^ 2 - β ^ 2)
      ≤ (7 / 4 * (σ + Real.sqrt c) * eV + g) / (31 / 64 * σ ^ 2) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_ge
    _ = (112 / 31) * ((σ + Real.sqrt c) * eV / σ ^ 2) + (64 / 31) * (g / σ ^ 2) := by ring
    _ ≤ 4 * ((σ + Real.sqrt c) * eV / σ ^ 2 + g / σ ^ 2) := by
        linarith only [hterm1, hterm2]

/-- **Zero-noise recovery for the Cai–Zhang Gram bound**: when `E = 0` and `c = 0`, any top-`r`
left singular basis `Uhat` of a rank-`r` matrix `A` has zero spectral `sin Θ` distance from `U`. -/
theorem caiZhang_leftSingularSubspace_gram_zero_noise {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {r : ℕ} (hr : 1 ≤ r) {A : Matrix m n ℝ} (hArank : A.rank = r)
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {Uhat : Matrix m (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUA : U * Uᵀ * A = A)
    (hV : V.IsOrthonormalCols) (hAV : A * V * Vᵀ = A)
    (hUhat : IsTopLeftSingularBasis A r Uhat) :
    sinThetaSpectralNorm U Uhat = 0 := by
  have h0V : spectralNorm ((0 : Matrix m n ℝ) * V) = 0 := by
    rw [Matrix.zero_mul, spectralNorm_zero]
  have h0G : spectralNorm ((0 : Matrix m n ℝ) * (0 : Matrix m n ℝ)ᵀ -
      (0 : ℝ) • (1 : Matrix m m ℝ)) = 0 := by
    simp [spectralNorm_zero]
  have hle := caiZhang_leftSingularSubspace_gram_bound hr hArank hU hUA hV hAV
    (E := 0) (c := 0) (by simpa only [add_zero] using hUhat) le_rfl
    (by rw [h0V]; exact div_nonneg (singularValue_nonneg _ _) (by norm_num))
    (by rw [h0G]; exact div_nonneg (sq_nonneg _) (by norm_num))
  rw [h0V, h0G, mul_zero, zero_div, add_zero, mul_zero] at hle
  exact le_antisymm hle (sinThetaSpectralNorm_nonneg U Uhat)

/-- **Small-perturbation `Fin 2` witness**: a rank-`1` signal `A = diag(144, 0)` perturbed by
`E = [[0, 0], [17, 0]]` has exact top-`1` left singular vector `(144/145, 17/145)` achieving
`sinThetaSpectralNorm U Uhat = 17 / 145` within the deterministic Cai–Zhang Gram bound. -/
theorem caiZhang_leftSingularSubspace_gram_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![144, 0], ![0, 0]]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![17, 0]]
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let Uhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![144 / 145], ![17 / 145]]
    A.rank = 1 ∧ IsTopLeftSingularBasis (A + E) 1 Uhat ∧
      sinThetaSpectralNorm U Uhat = 17 / 145 ∧
      sinThetaSpectralNorm U Uhat ≤
        4 * ((A.singularValue 0 + Real.sqrt 0) * spectralNorm (E * V) / A.singularValue 0 ^ 2 +
          spectralNorm (E * Eᵀ - (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) /
            A.singularValue 0 ^ 2) := by
  intro A E U V Uhat
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hV : V.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hUhat_orth : Uhat.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Uhat, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hUA : U * Uᵀ * A = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U, A, Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_one,
        Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one] <;> norm_num
  have hAV : A * V * Vᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [V, A, Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_one,
        Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one] <;> norm_num
  have hUhat_proj : Uhat * Uhatᵀ * (A + E) = A + E := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Uhat, A, E, Matrix.add_apply, Matrix.mul_apply, transpose_apply, of_apply,
        Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one] <;> norm_num
  let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₂, Fin.sum_univ_two]
  have hA_sv : A.singularValue 0 = 144 := by
    rw [singularValue_zero_eq_spectralNorm]
    refine le_antisymm ((spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Fin.isValue, toEuclideanLin_coord', A, Matrix.mulVec,
        dotProduct, of_apply, cons_val_zero, cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 1)]
    · have he₀ := norm_toEuclideanLin_le_spectralNorm A e₂
      have h2 : ‖A.toEuclideanLin e₂‖ = 144 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
        simp only [e₂, Fin.sum_univ_two, Fin.isValue, toEuclideanLin_coord', A,
          Matrix.mulVec, dotProduct, of_apply, cons_val_zero, cons_val_one,
          Real.norm_eq_abs, sq_abs]
        norm_num
      rw [he₂_norm, mul_one, h2] at he₀
      exact he₀
  have hArank : A.rank = 1 := by
    have hpos : 0 < A.rank := (singularValue_pos_iff A 0).mp (by rw [hA_sv]; norm_num)
    have hle : A.rank ≤ 1 := by
      have hA_eq : A = U * (Uᵀ * A) := by rw [← Matrix.mul_assoc, hUA]
      rw [hA_eq, hU.rank_mul_left, Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    omega
  have hAErank : (A + E).rank = 1 := by
    have hpos : 0 < (A + E).rank := by
      refine (singularValue_pos_iff (A + E) 0).mp ?_
      rw [singularValue_zero_eq_spectralNorm]
      have he₀ := norm_toEuclideanLin_le_spectralNorm (A + E) e₂
      rw [he₂_norm, mul_one] at he₀
      have hpos_norm : 0 < ‖(A + E).toEuclideanLin e₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [e₂, Fin.sum_univ_two, Fin.isValue, toEuclideanLin_coord', A, E,
          Matrix.add_apply, Matrix.mulVec, dotProduct, of_apply, cons_val_zero, cons_val_one,
          Real.norm_eq_abs, sq_abs]
        norm_num
      have hpos' : 0 < ‖(A + E).toEuclideanLin e₂‖ := by
        nlinarith [norm_nonneg ((A + E).toEuclideanLin e₂)]
      exact hpos'.trans_le he₀
    have hle : (A + E).rank ≤ 1 := by
      have hAE_eq : A + E = Uhat * (Uhatᵀ * (A + E)) := by rw [← Matrix.mul_assoc, hUhat_proj]
      rw [hAE_eq, hUhat_orth.rank_mul_left, Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    omega
  have hUhat : IsTopLeftSingularBasis (A + E) 1 Uhat :=
    (isTopLeftSingularBasis_iff_of_rank_eq hAErank Uhat).mpr ⟨hUhat_orth, hUhat_proj⟩
  have heV : spectralNorm (E * V) ≤ A.singularValue 0 / 8 := by
    rw [hA_sv]
    refine ((spectralNorm_le_iff (by norm_num : (0 : ℝ) ≤ 17)).mpr fun x ↦ ?_).trans (by norm_num)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, toEuclideanLin_coord', E, V,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, of_apply, cons_val_zero, cons_val_one,
      Real.norm_eq_abs, sq_abs]
    ring_nf; rfl
  have hg : spectralNorm (E * Eᵀ - (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤
      A.singularValue 0 ^ 2 / 8 := by
    rw [hA_sv, zero_smul, sub_zero]
    refine ((spectralNorm_le_iff (by norm_num : (0 : ℝ) ≤ 289)).mpr fun x ↦ ?_).trans (by norm_num)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, toEuclideanLin_coord', E, Matrix.mul_apply,
      transpose_apply, Matrix.mulVec, dotProduct, of_apply, cons_val_zero, cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0)]
  have hsv_cross : (Uᵀ * Uhat).singularValue 0 = 144 / 145 := by
    rw [singularValue_zero_eq_spectralNorm]
    refine le_antisymm ((spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, toEuclideanLin_coord', U, Uhat,
        Matrix.mul_apply, transpose_apply, Matrix.mulVec, dotProduct, of_apply, cons_val_zero,
        cons_val_one, Real.norm_eq_abs, sq_abs]
      ring_nf; rfl
    · let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      have he₀ := norm_toEuclideanLin_le_spectralNorm (Uᵀ * Uhat) e₁
      have h1 : ‖e₁‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
        simp [e₁]
      have h2 : ‖(Uᵀ * Uhat).toEuclideanLin e₁‖ = 144 / 145 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
        simp only [e₁, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, toEuclideanLin_coord', U,
          Uhat, Matrix.mul_apply, transpose_apply, Matrix.mulVec, dotProduct, of_apply,
          cons_val_zero, cons_val_one, Real.norm_eq_abs, sq_abs]
        norm_num
      rw [h1, mul_one, h2] at he₀
      exact he₀
  have hsin : sinThetaSpectralNorm U Uhat = 17 / 145 := by
    have hpyth := sinThetaSpectralNorm_sq_add_singularValue_sq_eq_one (r := 1) le_rfl hU hUhat_orth
    rw [hsv_cross] at hpyth
    have hsq : sinThetaSpectralNorm U Uhat ^ 2 = (17 / 145 : ℝ) ^ 2 := by linarith
    exact (sq_eq_sq₀ (sinThetaSpectralNorm_nonneg _ _) (by norm_num)).mp hsq
  exact ⟨hArank, hUhat, hsin,
    caiZhang_leftSingularSubspace_gram_bound (r := 1) le_rfl hArank hU hUA hV hAV hUhat le_rfl
      heV hg⟩

end DeterministicGram

end Matrix
