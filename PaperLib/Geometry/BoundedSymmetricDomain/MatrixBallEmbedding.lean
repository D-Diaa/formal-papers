module

public import PaperLib.Geometry.BoundedSymmetricDomain.MatrixBall
public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Singular-Value Tripotent Frames and Mok's Nonstandard Matrix Ball Embedding

Singular-value minimal-tripotent decomposition and rank-`2` bound on `Complex.matrixTwoBall`,
together with Mok's explicit degree-`2` nonstandard holomorphic isometric embedding of the unit
disk `Metric.ball (0 : ℂ) 1` into `Complex.matrixTwoBall` ($D^{\mathrm{I}}_{2,2}$).

## Main declarations

* `Complex.exists_matrixTwoBall_svd_tripotents`, `Complex.matrixTwo_tripotent_rank_le_two`.
* `Complex.mokNonstandardDiskToMatrixTwo`,
  `Complex.matrixTwoGenericNorm_mokNonstandardDiskToMatrixTwo`,
  `Complex.mokNonstandardDiskToMatrixTwo_mem_matrixTwoBall`,
  `Complex.leviForm_matrixTwoPotential_mokNonstandardDiskToMatrixTwo`,
  `Complex.fderiv_fderiv_mokNonstandardDiskToMatrixTwo_zero_ne_zero`.
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate ContDiff Matrix Topology

namespace Complex

section MatrixTwoEmbedding

open Matrix (conjTranspose_mul conjTranspose_conjTranspose conjTranspose_sub conjTranspose_one
  conjTranspose_sum mul_nonsing_inv det_fin_two det_mul det_one det_diagonal trace_mul_comm
  trace_sub trace_one trace_sum isHermitian_conjTranspose_mul_self star_mulVec dotProduct_mulVec
  toLpLin_apply cons_val_zero cons_val_one)
local notation "Mat2" => EuclideanSpace ℂ (Fin 2 × Fin 2)
local notation "Vec2" => EuclideanSpace ℂ (Fin 2)
local notation "SqMat2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "m2" => toMatrixTwo
local notation "m2s" => toMatrixTwo.symm
local notation "m2_inv_r" => toMatrixTwo_toMatrixTwo_symm
local notation "tr_m2" => inner_eq_trace_conjTranspose_mul_toMatrixTwo
local notation "φ2" => matrixTwoPotential

private lemma tr_conj_mul_self (Z : Mat2) : ((m2 Z)ᴴ * m2 Z).trace = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← tr_m2, inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma tr_mul_conj_self (Z : Mat2) : (m2 Z * (m2 Z)ᴴ).trace = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_mul_comm, tr_conj_mul_self]

/-! ### Part B.5: `2 × 2` SVD Spectral Tripotent Frame and Rank Bound -/

private noncomputable def perpVecTwo (u : Vec2) : Vec2 := WithLp.toLp 2 ![-conj (u.ofLp 1), conj
    (u.ofLp 0)]

private lemma perpVecTwo_orthonormal {u : Vec2} (hu : ‖u‖ = 1) : ‖perpVecTwo u‖ = 1 ∧ inner ℂ u
    (perpVecTwo u) = 0 := by
  have hu2 : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, Fin.sum_univ_two] at h; linarith
  have hsq : ‖perpVecTwo u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [perpVecTwo, cons_val_zero, cons_val_one, norm_neg, norm_conj]; linarith
  refine ⟨by nlinarith [norm_nonneg (perpVecTwo u)], ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [perpVecTwo, cons_val_zero, cons_val_one, RCLike.inner_apply]; ring

private lemma orthonormal_pair_of_orth (w₀ w₁ : Vec2) (horth : inner ℂ w₀ w₁ = 0) : ∃ u₀ u₁ : Vec2,
    ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ inner ℂ u₀ u₁ = 0 ∧ w₀ = (‖w₀‖ : ℂ) • u₀ ∧ w₁ = (‖w₁‖ : ℂ) • u₁ := by
  have hunit {w : Vec2} (hw : w ≠ 0) : ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1 ∧ w = (‖w‖ : ℂ) • (((‖w‖⁻¹ : ℝ) :
    ℂ) • w) := by
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine ⟨by rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne'], ?_⟩
    rw [smul_smul, ← ofReal_mul, mul_inv_cancel₀ hn.ne', ofReal_one, one_smul]
  by_cases h0 : w₀ = 0 <;> by_cases h1 : w₁ = 0
  · let e₀ : Vec2 := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have h : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
      nlinarith [norm_nonneg e₀]
    obtain ⟨hp, ho⟩ := perpVecTwo_orthonormal he₀
    exact ⟨e₀, perpVecTwo e₀, he₀, hp, ho, by simp [h0], by simp [h1]⟩
  · obtain ⟨hu₁, hw₁⟩ := hunit h1; obtain ⟨hp, ho⟩ := perpVecTwo_orthonormal hu₁
    exact ⟨perpVecTwo _, _, hp, hu₁, by rw [← inner_conj_symm, ho, map_zero], by simp [h0], hw₁⟩
  · obtain ⟨hu₀, hw₀⟩ := hunit h0; obtain ⟨hp, ho⟩ := perpVecTwo_orthonormal hu₀
    exact ⟨_, perpVecTwo _, hu₀, hp, ho, hw₀, by simp [h1]⟩
  · obtain ⟨hu₀, hw₀⟩ := hunit h0; obtain ⟨hu₁, hw₁⟩ := hunit h1
    exact ⟨_, _, hu₀, hu₁, by rw [inner_smul_left, inner_smul_right, horth]; simp, hw₀, hw₁⟩

/-- Spectral SVD tripotent decomposition on `matrixTwoBall`. -/
theorem exists_matrixTwoBall_svd_tripotents {Z : Mat2} (hZ : Z ∈ matrixTwoBall) : ∃ (E₁ E₂ : Mat2)
    (ζ₁ ζ₂ : ℂ), ‖ζ₁‖ < 1 ∧ ‖ζ₂‖ < 1 ∧ Z = ζ₁ • E₁ + ζ₂ • E₂ ∧ ‖E₁‖ = 1 ∧ ‖E₂‖ = 1 ∧ toMatrixTwo E₁
    * (toMatrixTwo E₁)ᴴ * toMatrixTwo E₁ = toMatrixTwo E₁ ∧ toMatrixTwo E₂ * (toMatrixTwo E₂)ᴴ *
    toMatrixTwo E₂ = toMatrixTwo E₂ ∧ toMatrixTwo E₁ * (toMatrixTwo E₁)ᴴ * toMatrixTwo E₂ +
    toMatrixTwo E₂ * (toMatrixTwo E₁)ᴴ * toMatrixTwo E₁ = 0 ∧ toMatrixTwo E₂ * (toMatrixTwo E₂)ᴴ *
    toMatrixTwo E₁ + toMatrixTwo E₁ * (toMatrixTwo E₂)ᴴ * toMatrixTwo E₂ = 0 ∧ ∀ c₁ c₂ : ℂ,
    matrixTwoGenericNorm (c₁ • E₁ + c₂ • E₂) (c₁ • E₁ + c₂ • E₂) = (1 - (‖c₁‖ ^ 2 : ℂ)) * (1 - (‖c₂‖
    ^ 2 : ℂ)) := by
  set M := m2 Z; have hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  let b := hH.eigenvectorBasis; let Vmat : SqMat2 := hH.eigenvectorUnitary
  have hVH_V : Vmatᴴ * Vmat = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hV_VH : Vmat * Vmatᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let w₀ : Vec2 := M.toEuclideanLin (b 0); let w₁ : Vec2 := M.toEuclideanLin (b 1)
  have hw₀_lt := mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one.mp hZ (b 0) (b.orthonormal.1 0)
  have hw₁_lt := mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one.mp hZ (b 1) (b.orthonormal.1 1)
  have hw_orth : inner ℂ w₀ w₁ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      show star w₀.ofLp ⬝ᵥ w₁.ofLp = star (b 0).ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ (b 1).ofLp) by
        simp [w₀, w₁, toLpLin_apply, star_mulVec, dotProduct_mulVec],
      hH.mulVec_eigenvectorBasis 1, dotProduct_smul, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct,
      b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1), smul_zero]
  obtain ⟨u₀, u₁, hu₀, hu₁, hu_orth, hw₀_eq, hw₁_eq⟩ := orthonormal_pair_of_orth w₀ w₁ hw_orth
  let Umat : SqMat2 := Matrix.of fun i j ↦ if j = 0 then u₀.ofLp i else u₁.ofLp i
  have hUH_U : Umatᴴ * Umat = 1 := by
    have hdot (x y : Vec2) : conj (x.ofLp 0) * y.ofLp 0 + conj (x.ofLp 1) * y.ofLp 1 = inner ℂ x y
      := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
    have hu_orth' : inner ℂ u₁ u₀ = 0 := by rw [← inner_conj_symm, hu_orth, map_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Umat, Matrix.mul_apply, Fin.sum_univ_two, hdot,
      inner_self_eq_norm_sq_to_K, hu₀, hu₁, hu_orth, hu_orth']
  have hU_u : IsUnit Umat.det :=
    isUnit_iff_exists_inv'.mpr ⟨Umatᴴ.det, by rw [← det_mul, hUH_U, det_one]⟩
  have hU_UH : Umat * Umatᴴ = 1 := by
    calc Umat * Umatᴴ = Umat * (Umatᴴ * Umat) * Umat⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hU_u, mul_one]
      _ = 1 := by rw [hUH_U, mul_one, mul_nonsing_inv _ hU_u]
  set Δ₀ : SqMat2 := Matrix.diagonal ![1, 0]; set Δ₁ : SqMat2 := Matrix.diagonal ![0, 1]
  have hΔ₀_H : Δ₀ᴴ = Δ₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Δ₀]
  have hΔ₁_H : Δ₁ᴴ = Δ₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Δ₁]
  have hΔ₀_sq : Δ₀ * Δ₀ = Δ₀ := (by simp [Δ₀]); have hΔ₁_sq : Δ₁ * Δ₁ = Δ₁ := by simp [Δ₁]
  have hΔ₀₁ : Δ₀ * Δ₁ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Δ₀, Δ₁]
  have hΔ₁₀ : Δ₁ * Δ₀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Δ₀, Δ₁]
  let E₁ : Mat2 := m2s (Umat * Δ₀ * Vmatᴴ); let E₂ : Mat2 := m2s (Umat * Δ₁ * Vmatᴴ)
  let ζ₁ : ℂ := (‖w₀‖ : ℂ); let ζ₂ : ℂ := (‖w₁‖ : ℂ)
  have hZ_eq : Z = ζ₁ • E₁ + ζ₂ • E₂ := by
    apply toMatrixTwo.injective
    have hMV : M * Vmat = Umat * Matrix.diagonal ![ζ₁, ζ₂] := by
      ext i j
      rw [show (M * Vmat) i j = (M.toEuclideanLin (b j)).ofLp i by
        simp [Matrix.mul_apply, toLpLin_apply, Matrix.mulVec, dotProduct, Vmat, b,
          Matrix.IsHermitian.eigenvectorUnitary_apply]]
      fin_cases j
      · simpa [w₀, Umat, ζ₁, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using
          congrArg (·.ofLp i) hw₀_eq
      · simpa [w₁, Umat, ζ₂, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using
          congrArg (·.ofLp i) hw₁_eq
    have hlin : ζ₁ • Δ₀ + ζ₂ • Δ₁ = Matrix.diagonal ![ζ₁, ζ₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Δ₀, Δ₁]
    calc M = (M * Vmat) * Vmatᴴ := by rw [Matrix.mul_assoc, hV_VH, mul_one]
      _ = m2 (ζ₁ • E₁ + ζ₂ • E₂) := by rw [hMV, ← hlin]; simp [E₁, E₂, mul_add, add_mul]
  have hnorm_E (Δ : SqMat2) (hHΔ : Δᴴ = Δ) (hsqΔ : Δ * Δ = Δ) (htrΔ : Δ.trace = 1) : ‖m2s (Umat * Δ
    * Vmatᴴ)‖ = 1 := by
    have h := tr_conj_mul_self (m2s (Umat * Δ * Vmatᴴ))
    have hp : (Umat * Δ * Vmatᴴ)ᴴ * (Umat * Δ * Vmatᴴ) = Vmat * Δ * Vmatᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hHΔ, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Umatᴴ Umat, hUH_U, one_mul, ← Matrix.mul_assoc Δ Δ, hsqΔ]
    rw [m2_inv_r, hp, trace_mul_comm, ← Matrix.mul_assoc, hVH_V, one_mul, htrΔ] at h
    have hsq1 : ‖m2s (Umat * Δ * Vmatᴴ)‖ ^ 2 = 1 := ofReal_injective
      (by simpa [ofReal_pow] using h.symm)
    nlinarith [norm_nonneg (m2s (Umat * Δ * Vmatᴴ))]
  have htrip_Δ (Δ : SqMat2) (hHΔ : Δᴴ = Δ) (hsqΔ : Δ * Δ = Δ) : (Umat * Δ * Vmatᴴ) * (Umat * Δ *
    Vmatᴴ)ᴴ * (Umat * Δ * Vmatᴴ) = Umat * Δ * Vmatᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hHΔ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vmatᴴ Vmat, hVH_V, one_mul, ← Matrix.mul_assoc Umatᴴ Umat, hUH_U,
      one_mul, ← Matrix.mul_assoc Δ Δ, hsqΔ, ← Matrix.mul_assoc Δ Δ, hsqΔ]
  have horth_Δ (AΔ BΔ : SqMat2) (hHA : AΔᴴ = AΔ) (hAB : AΔ * BΔ = 0) (hBA : BΔ * AΔ = 0) : (Umat *
    AΔ * Vmatᴴ) * (Umat * AΔ * Vmatᴴ)ᴴ * (Umat * BΔ * Vmatᴴ) + (Umat * BΔ * Vmatᴴ) * (Umat * AΔ *
    Vmatᴴ)ᴴ * (Umat * AΔ * Vmatᴴ) = 0 := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hHA, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Vmatᴴ Vmat, hVH_V, one_mul, ← Matrix.mul_assoc Umatᴴ Umat, hUH_U,
      ← Matrix.mul_assoc AΔ BΔ, hAB, ← Matrix.mul_assoc BΔ AΔ, hBA, zero_mul, mul_zero, add_zero]
  refine ⟨E₁, E₂, ζ₁, ζ₂,
    by simpa [ζ₁, norm_real, Real.norm_of_nonneg (norm_nonneg w₀)] using hw₀_lt,
    by simpa [ζ₂, norm_real, Real.norm_of_nonneg (norm_nonneg w₁)] using hw₁_lt, hZ_eq,
    hnorm_E Δ₀ hΔ₀_H hΔ₀_sq (by simp [Δ₀]), hnorm_E Δ₁ hΔ₁_H hΔ₁_sq (by simp [Δ₁]),
    by simpa [E₁] using htrip_Δ Δ₀ hΔ₀_H hΔ₀_sq, by simpa [E₂] using htrip_Δ Δ₁ hΔ₁_H hΔ₁_sq,
    by simpa [E₁, E₂] using horth_Δ Δ₀ Δ₁ hΔ₀_H hΔ₀₁ hΔ₁₀,
    by simpa [E₁, E₂] using horth_Δ Δ₁ Δ₀ hΔ₁_H hΔ₁₀ hΔ₀₁, fun c₁ c₂ ↦ ?_⟩
  let D := Matrix.diagonal ![c₁, c₂]
  let D' := Matrix.diagonal ![1 - (‖c₁‖ ^ 2 : ℂ), 1 - (‖c₂‖ ^ 2 : ℂ)]
  have hC : m2 (c₁ • E₁ + c₂ • E₂) = Umat * D * Vmatᴴ := by
    rw [show D = c₁ • Δ₀ + c₂ • Δ₁ by ext i j; fin_cases i <;> fin_cases j <;> simp [D, Δ₀, Δ₁]]
    simp [E₁, E₂, mul_add, add_mul]
  have hCC : 1 - (Umat * D * Vmatᴴ) * (Umat * D * Vmatᴴ)ᴴ = Umat * D' * Umatᴴ := by
    have hm : (1 : SqMat2) - D * Dᴴ = D' := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, D', mul_conj, normSq_eq_norm_sq]
    calc 1 - (Umat * D * Vmatᴴ) * (Umat * D * Vmatᴴ)ᴴ
        = Umat * Umatᴴ - Umat * (D * (Vmatᴴ * Vmat) * Dᴴ) * Umatᴴ := by
            rw [hU_UH]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Umat * D' * Umatᴴ := by rw [hVH_V, mul_one, ← hm]; simp only [mul_sub, sub_mul, mul_one]
  have hUdet : Umat.det * Umatᴴ.det = 1 := by rw [← det_mul, hU_UH, det_one]
  rw [matrixTwoGenericNorm_def, hC, hCC, det_mul, det_mul, mul_right_comm Umat.det, hUdet, one_mul,
    det_diagonal, Fin.prod_univ_two]; rfl

/-- Rank bound `m ≤ 2` for pairwise Peirce-orthogonal unit tripotents in `Mat2`. -/
theorem matrixTwo_tripotent_rank_le_two {m : ℕ} (E : Fin m → Mat2) (hnorm : ∀ i, ‖E i‖ = 1) (htrip :
    ∀ i, toMatrixTwo (E i) * (toMatrixTwo (E i))ᴴ * toMatrixTwo (E i) = toMatrixTwo (E i)) (horth :
    ∀ i j, i ≠ j → toMatrixTwo (E i) * (toMatrixTwo (E i))ᴴ * toMatrixTwo (E j) + toMatrixTwo (E j)
    * (toMatrixTwo (E i))ᴴ * toMatrixTwo (E i) = 0) : m ≤ 2 := by
  let A : Fin m → SqMat2 := fun i ↦ m2 (E i)
  let P : Fin m → SqMat2 := fun i ↦ A i * (A i)ᴴ; let Q : Fin m → SqMat2 := fun i ↦ (A i)ᴴ * A i
  have hP_sq (i : Fin m) : P i * P i = P i := by dsimp only [P, A]; rw [← Matrix.mul_assoc, htrip i]
  have hQ_sq (i : Fin m) : Q i * Q i = Q i := by
    have h := congrArg Matrix.conjTranspose (htrip i)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h
    change (A i)ᴴ * (A i * (A i)ᴴ) = (A i)ᴴ at h
    dsimp only [Q]; rw [← Matrix.mul_assoc, Matrix.mul_assoc (A i)ᴴ, h]
  have hP_orth {i j : Fin m} (hij : i ≠ j) : P i * P j = 0 := by
    have h1 : P i * (P i * A j + A j * Q i) = 0 := by
      rw [show P i * A j + A j * Q i = 0 by
        dsimp only [P, Q, A]; rw [← Matrix.mul_assoc (m2 (E j)), horth i j hij], mul_zero]
    rw [mul_add, ← Matrix.mul_assoc (P i) (P i), hP_sq i, ← Matrix.mul_assoc (P i) (A j)] at h1
    have h2 : (P i * A j) * (1 + Q i) = 0 := by rw [mul_add, mul_one, h1]
    have hQinv : (1 + Q i) * (1 - (2⁻¹ : ℂ) • Q i) = 1 := by
      rw [add_mul, one_mul, mul_sub, mul_one, Matrix.mul_smul, hQ_sq i]; ext r s; simp; ring
    have hPA0 : P i * A j = 0 := by
      rw [← mul_one (P i * A j), ← hQinv, ← Matrix.mul_assoc (P i * A j), h2, zero_mul]
    dsimp only [P]; rw [← Matrix.mul_assoc, hPA0, zero_mul]
  let S : SqMat2 := ∑ i, P i; have hS_H : Sᴴ = S := by simp [S, P, conjTranspose_sum]
  have hS_sq : S * S = S := by
    dsimp only [S]; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ hP_orth hji.symm) (by simp), hP_sq i]
  have h1S : (1 - S)ᴴ * (1 - S) = 1 - S := by
    rw [conjTranspose_sub, conjTranspose_one, hS_H, sub_mul, one_mul, mul_sub, mul_one, hS_sq]; abel
  have htr_P (i : Fin m) : (P i).trace = 1 := by
    dsimp only [P, A]; rw [tr_mul_conj_self, hnorm i]; simp
  have hnonneg : 0 ≤ ((1 - S).trace).re := by
    have h := tr_conj_mul_self (m2s (1 - S)); rw [m2_inv_r, h1S] at h; rw [h, ofReal_re]; positivity
  rw [trace_sub, trace_one, Fintype.card_fin, trace_sum] at hnonneg
  simpa [htr_P] using hnonneg

/-! ### Part C: Mok's Explicit Nonstandard Rank-1-to-Rank-2 Embedding -/
/-- Mok's explicit nonstandard holomorphic isometric embedding of `Metric.ball (0 : ℂ) 1` into
`matrixTwoBall`, sending `z` to `![![z / √2, z ^ 2 / 2], ![0, z / √2]]`. -/
noncomputable def mokNonstandardDiskToMatrixTwo (z : ℂ) : Mat2 := toMatrixTwo.symm (Matrix.of ![![z
    / (Real.sqrt 2 : ℂ), z ^ 2 / 2], ![0, z / (Real.sqrt 2 : ℂ)]])

/-- Unfolding equation for `mokNonstandardDiskToMatrixTwo`. -/
theorem mokNonstandardDiskToMatrixTwo_def (z : ℂ) : mokNonstandardDiskToMatrixTwo z =
    toMatrixTwo.symm
        (Matrix.of ![![z / (Real.sqrt 2 : ℂ), z ^ 2 / 2], ![0, z / (Real.sqrt 2 : ℂ)]]) := by rfl
local notation "mokF" => mokNonstandardDiskToMatrixTwo
@[simp] theorem toMatrixTwo_mokNonstandardDiskToMatrixTwo (z : ℂ) : toMatrixTwo
    (mokNonstandardDiskToMatrixTwo z) = Matrix.of ![![z / (Real.sqrt 2 : ℂ), z ^ 2 / 2], ![0, z /
    (Real.sqrt 2 : ℂ)]] := by
  simp [mokNonstandardDiskToMatrixTwo_def]

@[simp] theorem mokNonstandardDiskToMatrixTwo_zero : mokNonstandardDiskToMatrixTwo 0 = 0 := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [mokNonstandardDiskToMatrixTwo_def]

/-- `mokNonstandardDiskToMatrixTwo` is `C^n` over `ℂ`. -/
theorem contDiff_mokNonstandardDiskToMatrixTwo {n : WithTop ℕ∞} : ContDiff ℂ n
    mokNonstandardDiskToMatrixTwo := by
  let e (p : Fin 2 × Fin 2) : Mat2 := WithLp.toLp 2 (Pi.single p 1)
  rw [show mokF = fun z : ℂ ↦ (z / (Real.sqrt 2 : ℂ)) • e (0, 0) +
      (z ^ 2 / 2) • e (0, 1) + (z / (Real.sqrt 2 : ℂ)) • e (1, 1) by
    ext z ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [mokNonstandardDiskToMatrixTwo_def, e]]
  have hl : ContDiff ℂ n (fun z : ℂ ↦ z / (Real.sqrt 2 : ℂ)) := contDiff_id.div_const _
  exact ((hl.smul contDiff_const).add (((contDiff_id.pow 2).div_const _).smul contDiff_const)).add
    (hl.smul contDiff_const)

/-- `mokNonstandardDiskToMatrixTwo` is complex differentiable on `ℂ`. -/
theorem differentiable_mokNonstandardDiskToMatrixTwo : Differentiable ℂ
    mokNonstandardDiskToMatrixTwo := (contDiff_mokNonstandardDiskToMatrixTwo (n :=
    1)).differentiable one_ne_zero

private lemma mok_nsq_det (z : ℂ) : ‖mokF z‖ ^ 2 = ‖z‖ ^ 2 + ‖z‖ ^ 4 / 4 ∧ (m2 (mokF z)).det = z ^ 2
    / 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdet : (m2 (mokF z)).det = z ^ 2 / 2 := by
    rw [toMatrixTwo_mokNonstandardDiskToMatrixTwo, det_fin_two]
    simp only [Matrix.of_apply, cons_val_zero, cons_val_one, mul_zero, sub_zero]
    rw [show (z / (Real.sqrt 2 : ℂ)) * (z / (Real.sqrt 2 : ℂ)) =
      z ^ 2 / ((Real.sqrt 2 : ℂ) ^ 2) by ring, ← ofReal_pow, hsq2, ofReal_ofNat]
  refine ⟨?_, hdet⟩; rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, mokNonstandardDiskToMatrixTwo_def, ofLp_toMatrixTwo_symm,
    Matrix.of_apply, cons_val_zero, cons_val_one, norm_div, norm_pow, norm_zero, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), Complex.norm_ofNat, div_pow, hsq2]; ring

/-- Exact generic-norm pullback identity `matrixTwoGenericNorm (F z) (F z) = 1 - ‖z‖ ^ 2`. -/
@[simp] theorem matrixTwoGenericNorm_mokNonstandardDiskToMatrixTwo (z : ℂ) : matrixTwoGenericNorm
    (mokNonstandardDiskToMatrixTwo z) (mokNonstandardDiskToMatrixTwo z) = 1 - (‖z‖ ^ 2 : ℂ) := by
  obtain ⟨hnorm, hdet⟩ := mok_nsq_det z
  have hdn : ‖(m2 (mokF z)).det‖ ^ 2 = ‖z‖ ^ 4 / 4 := by
    rw [hdet, norm_div, norm_pow, Complex.norm_ofNat, div_pow]; ring
  rw [matrixTwoGenericNorm_self, hnorm, hdn]; push_cast; ring

/-- Mok's nonstandard embedding maps `Metric.ball (0 : ℂ) 1` into `matrixTwoBall`. -/
theorem mokNonstandardDiskToMatrixTwo_mem_matrixTwoBall {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mokNonstandardDiskToMatrixTwo z ∈ matrixTwoBall := by
  rw [mem_ball_zero_iff] at hz; obtain ⟨hnorm, hdet⟩ := mok_nsq_det z
  have hdn : ‖(m2 (mokF z)).det‖ ^ 2 = ‖z‖ ^ 4 / 4 := by
    rw [hdet, norm_div, norm_pow, Complex.norm_ofNat, div_pow]; ring
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hz4 : ‖z‖ ^ 4 < 1 := by nlinarith [sq_nonneg (‖z‖ ^ 2)]
  rw [mem_matrixTwoBall_iff, hnorm, hdn]; exact ⟨by linarith, by linarith⟩

/-- Kähler metric pullback equality for Mok's nonstandard embedding on `Metric.ball (0 : ℂ) 1`. -/
theorem leviForm_matrixTwoPotential_mokNonstandardDiskToMatrixTwo {z : ℂ} (hz : z ∈ Metric.ball (0 :
    ℂ) 1) (u v : ℂ) : TauCeti.leviForm matrixTwoPotential (mokNonstandardDiskToMatrixTwo z) (fderiv
    ℂ mokNonstandardDiskToMatrixTwo z u) (fderiv ℂ mokNonstandardDiskToMatrixTwo z v) =
    TauCeti.leviForm unitBallPotential z u v := by
  have hpot_cd : ContDiffAt ℝ 2 φ2 (mokF z) := (contDiffOn_matrixTwoPotential.contDiffAt
    (isOpen_matrixTwoBall.mem_nhds (mokNonstandardDiskToMatrixTwo_mem_matrixTwoBall hz))).of_le
    (by simp)
  rw [← TauCeti.leviForm_comp_apply hpot_cd contDiff_mokNonstandardDiskToMatrixTwo.contDiffAt u v,
    show φ2 ∘ mokF = unitBallPotential by
      ext w; simp [Function.comp_apply, matrixTwoPotential_def, unitBallPotential_def,
        matrixTwoGenericNorm_mokNonstandardDiskToMatrixTwo, ← ofReal_pow]]

/-- Mok's nonstandard embedding has nonzero second derivative `D²F(0)(1, 1) ≠ 0` at the origin. -/
theorem fderiv_fderiv_mokNonstandardDiskToMatrixTwo_zero_ne_zero : fderiv ℂ (fderiv ℂ
    mokNonstandardDiskToMatrixTwo) 0 1 1 ≠ 0 := by
  let L : Mat2 →L[ℂ] ℂ := PiLp.proj 2 (fun _ ↦ ℂ) (0, 1)
  have hL_comp : L ∘ mokF = fun z : ℂ ↦ z ^ 2 / 2 := by
    ext z; simp [L, mokNonstandardDiskToMatrixTwo_def]
  have h2 := TauCeti.fderiv_fderiv_comp_apply (𝕜 := ℂ) (f := L) (φ := mokF) (b := 0)
    L.contDiff.contDiffAt (contDiff_mokNonstandardDiskToMatrixTwo (n := 2)).contDiffAt 1 1
  rw [show fderiv ℂ (fderiv ℂ L) (mokF 0) = 0 by
    rw [show fderiv ℂ L = fun _ ↦ L from funext fun _ ↦ L.fderiv]; simp, L.fderiv] at h2
  simp only [zero_apply, zero_add] at h2
  have hquad2 : fderiv ℂ (fderiv ℂ (fun z : ℂ ↦ z ^ 2 / 2)) 0 1 1 = 1 := by
    rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, one_mul, one_smul,
      iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun z : ℂ ↦ z ^ 2 / 2) = id by
        ext z; simp [mul_div_cancel_left₀]]
    simp
  intro hzero; rw [hL_comp, hquad2, hzero, map_zero] at h2; exact one_ne_zero h2
end MatrixTwoEmbedding
end Complex
end
