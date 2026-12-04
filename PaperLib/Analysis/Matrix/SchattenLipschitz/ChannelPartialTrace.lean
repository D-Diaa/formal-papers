module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.Matrix.SchattenLipschitz.ProductBounds
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Schatten `p`-Norm Lipschitz Bounds for Partial Trace and Quantum Channels

Rastegin's quantitative Schatten `p`-norm (`1 ≤ p ≤ ∞`) Lipschitz bounds for partial trace and
completely positive trace-preserving maps (quantum channels) over `ℂ`, proved under standard Lean
axioms:

1. **Partial trace Lipschitz bound**:
   `‖partialTraceRight Q‖_p ≤ (card n)^((p - 1) / p) * ‖Q‖_p` for `1 ≤ p < ∞`, and
   `‖partialTraceRight Q‖ ≤ (card n) * ‖Q‖` in spectral operator norm (`p = ∞`), together with the
   `p = 1` contractivity `‖partialTraceRight Q‖₁ ≤ ‖Q‖₁` and `p = 2` Hilbert–Schmidt bound
   `‖partialTraceRight Q‖₂ ≤ √(card n) * ‖Q‖₂`.
2. **Quantum channel Lipschitz bound (Kraus and Choi-rank forms)**:
   for any trace-preserving Kraus family `{K_e}_{e ∈ E}` (`∑ e, (K e)ᴴ * K e = 1`),
   `‖∑ e, K e * X * (K e)ᴴ‖_p ≤ (card E)^((p - 1) / p) * ‖X‖_p`, and for any completely
   positive trace-preserving linear map `Φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ`,
   `‖Φ X‖_p ≤ (rank C_Φ)^((p - 1) / p) * ‖X‖_p`.

## Main declarations

- `Matrix.trace_partialTraceRight_mul`: trace duality `(partialTraceRight Q * Z).trace =
  (Q * (Z ⊗ₖ 1)).trace`.
- `Matrix.l2_opNorm_partialTraceRight_le`, `Matrix.schattenNorm_partialTraceRight_le`,
  `Matrix.schattenNorm_one_partialTraceRight_le`, `Matrix.schattenNorm_two_partialTraceRight_le`:
  Rastegin's partial-trace Lipschitz bounds in Schatten `p`-norm and operator norm.
- `Matrix.schattenNorm_krausSum_le`, `Matrix.l2_opNorm_krausSum_le`,
  `Matrix.schattenNorm_cpMap_le_rank_choi`, `Matrix.l2_opNorm_cpMap_le_rank_choi`:
  Rastegin's quantum-channel Lipschitz bounds in Kraus and Choi-rank forms.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra BigOperators Kronecker Matrix.Norms.L2Operator InnerProductSpace
open scoped ComplexOrder MatrixOrder

namespace Matrix

section PartialTrace

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
/-- Trace duality between `Matrix.partialTraceRight` and Kronecker tensoring with `1`:
`(partialTraceRight Q * Z).trace = (Q * (Z ⊗ₖ 1)).trace`. -/
theorem trace_partialTraceRight_mul (Q : Matrix (m × n) (m × n) 𝕜) (Z : Matrix m m 𝕜) :
    (partialTraceRight Q * Z).trace = (Q * (Z ⊗ₖ (1 : Matrix n n 𝕜))).trace := by
  rw [← partialTraceRight_mul_kronecker_one, trace_partialTraceRight]

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self {a b : Type*} [Fintype a]
    [Fintype b] [DecidableEq b] {W : Matrix a b 𝕜} (hW : Wᴴ * W = 1) : ‖W‖ ≤ 1 := by
  have hsq : ‖W‖ ^ 2 ≤ 1 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self W, hW]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg W]

private lemma l2_opNorm_kronecker_one (Z : Matrix m m 𝕜) :
    ‖Z ⊗ₖ (1 : Matrix n n 𝕜)‖ ≤ ‖Z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Z) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow]
  let col : n → EuclideanSpace 𝕜 m := fun j ↦ WithLp.toLp 2 fun i ↦ x (i, j)
  have hnorm_x : ‖x‖ ^ 2 = ∑ j : n, ‖col j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  have hnorm_zx :
      ‖toEuclideanCLM (n := m × n) (𝕜 := 𝕜) (Z ⊗ₖ (1 : Matrix n n 𝕜)) x‖ ^ 2 =
        ∑ j : n, ‖toEuclideanCLM (n := m) (𝕜 := 𝕜) Z (col j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, col]
    congr 1
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
  have hle :
      ‖toEuclideanCLM (n := m × n) (𝕜 := 𝕜) (Z ⊗ₖ (1 : Matrix n n 𝕜)) x‖ ^ 2 ≤
        ‖Z‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [hnorm_zx, hnorm_x, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [mul_pow, l2_opNorm_toEuclideanCLM] using
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
          ((toEuclideanCLM (n := m) (𝕜 := 𝕜) Z).le_opNorm (col j))
  exact hle

/-- Spectral operator-norm Lipschitz bound for `Matrix.partialTraceRight`:
`‖partialTraceRight Q‖ ≤ (card n) * ‖Q‖`. -/
theorem l2_opNorm_partialTraceRight_le (Q : Matrix (m × n) (m × n) 𝕜) :
    ‖partialTraceRight Q‖ ≤ (Fintype.card n : ℝ) * ‖Q‖ := by
  let E : n → Matrix (m × n) m 𝕜 := fun k ↦ of fun p i ↦ if p.1 = i ∧ p.2 = k then 1 else 0
  have hE_iso (k : n) : (E k)ᴴ * E k = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, E, of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · by_cases hij : i = j <;> simp [hij]
      · intro b _ hbk; simp [hbk]
    · intro a _ hai; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [hai]
  have hE_norm (k : n) : ‖E k‖ ≤ 1 :=
    l2_opNorm_le_one_of_conjTranspose_mul_self (hE_iso k)
  have hsum : partialTraceRight Q = ∑ k : n, (E k)ᴴ * Q * E k := by
    ext i j
    simp only [partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, E,
      of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
          · simp
          · intro b _ hbk; simp [hbk]
        · intro a _ hai; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [hai]
      · intro b _ hbk; simp [hbk]
    · intro a _ haj; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [haj]
  rw [hsum]
  calc ‖∑ k : n, (E k)ᴴ * Q * E k‖
      ≤ ∑ k : n, ‖(E k)ᴴ * Q * E k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, ‖Q‖ := Finset.sum_le_sum fun k _ ↦ by
        calc ‖(E k)ᴴ * Q * E k‖
            ≤ ‖(E k)ᴴ * Q‖ * ‖E k‖ := l2_opNorm_mul _ _
          _ ≤ (‖(E k)ᴴ‖ * ‖Q‖) * ‖E k‖ :=
              mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (1 * ‖Q‖) * 1 := by
              rw [l2_opNorm_conjTranspose]
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right (hE_norm k) (norm_nonneg Q))
                (hE_norm k) (norm_nonneg _) (by positivity)
          _ = ‖Q‖ := by ring
    _ = (Fintype.card n : ℝ) * ‖Q‖ := by simp

omit [DecidableEq m] in
private lemma conjTranspose_mul_self_of_orthonormalBasis {d : Type*} [Fintype d] [DecidableEq d]
    (v : OrthonormalBasis d 𝕜 (EuclideanSpace 𝕜 m)) :
    (of (fun a i ↦ v i a) : Matrix m d 𝕜)ᴴ * of (fun a i ↦ v i a) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
  have hinner : ∑ a : m, star (v i a) * v j a = ⟪v i, v j⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hinner, orthonormal_iff_ite.mp v.orthonormal i j]

private lemma trace_conj_diagonal_rpow {d : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix m d 𝕜) (hW : Wᴴ * W = 1) (μ : d → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {r : ℝ} (hr : 0 < r) :
    schattenNorm r (W * (diagonal (RCLike.ofReal ∘ μ) : Matrix d d 𝕜) * Wᴴ) =
      (∑ i : d, μ i ^ r) ^ (1 / r) := by
  let D : Matrix d d 𝕜 := diagonal (RCLike.ofReal ∘ μ)
  let A : Matrix m m 𝕜 := W * D * Wᴴ
  have hD_psd : D.PosSemidef := PosSemidef.diagonal fun i ↦ by simp [hμ i]
  have hA_psd : A.PosSemidef := hD_psd.mul_mul_conjTranspose_same W
  change schattenNorm r A = _
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hA_psd]
  have hpow : A ^ r = W * (diagonal (RCLike.ofReal ∘ fun i ↦ μ i ^ r) : Matrix d d 𝕜) * Wᴴ := by
    have hDr : D ^ r = (diagonal (RCLike.ofReal ∘ fun i ↦ μ i ^ r) : Matrix d d 𝕜) := by
      rw [CFC.rpow_eq_cfc_real hD_psd.nonneg, cfc_diagonal_ofReal]
    rw [CFC.rpow_eq_cfc_real hA_psd.nonneg, ← hDr, CFC.rpow_eq_cfc_real hD_psd.nonneg]
    have hAW : A * W = W * D := by
      dsimp only [A, D]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one]
    have hcfcW : cfc (fun x : ℝ ↦ x ^ r) A * W = W * cfc (fun x : ℝ ↦ x ^ r) D :=
      hA_psd.isHermitian.cfc_mul_eq_mul_cfc hD_psd.isHermitian hAW _
    let P : Matrix m m 𝕜 := 1 - W * Wᴴ
    have hAP : A * P = P * (0 : Matrix m m 𝕜) := by
      dsimp only [A, P]
      rw [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc (W * D) Wᴴ (W * Wᴴ), ← Matrix.mul_assoc Wᴴ W Wᴴ, hW,
        Matrix.one_mul, sub_self]
    have hcfcP : cfc (fun x : ℝ ↦ x ^ r) A * P = 0 := by
      have h0 := hA_psd.isHermitian.cfc_mul_eq_mul_cfc isHermitian_zero hAP (fun x : ℝ ↦ x ^ r)
      rw [cfc_apply_zero (R := ℝ), Algebra.algebraMap_eq_smul_one, Real.zero_rpow hr.ne',
        zero_smul, Matrix.mul_zero] at h0
      exact h0
    have hproj : cfc (fun x : ℝ ↦ x ^ r) A = cfc (fun x : ℝ ↦ x ^ r) A * (W * Wᴴ) := by
      simpa only [P, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] using hcfcP
    rw [hproj, ← Matrix.mul_assoc, hcfcW]
  rw [hpow, trace_mul_cycle, hW, Matrix.one_mul, trace_diagonal, map_sum]
  simp only [Function.comp_apply, RCLike.ofReal_re]

/-- **Rastegin partial-trace Lipschitz inequality:** for `1 ≤ p` and any bipartite matrix
`Q : Matrix (m × n) (m × n) 𝕜`,
`‖partialTraceRight Q‖_p ≤ (card n)^((p - 1) / p) * ‖Q‖_p`. -/
theorem schattenNorm_partialTraceRight_le {p : ℝ} (hp : 1 ≤ p)
    (Q : Matrix (m × n) (m × n) 𝕜) :
    schattenNorm p (partialTraceRight Q) ≤
      (Fintype.card n : ℝ) ^ ((p - 1) / p) * schattenNorm p Q := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases isEmpty_or_nonempty m with hm | hm
  · rw [Subsingleton.elim (partialTraceRight Q) 0, schattenNorm_zero hp0]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (schattenNorm_nonneg p Q)
  rcases isEmpty_or_nonempty n with hn | hn
  · have hQ0 : Q = 0 := by ext ⟨_, b⟩; exact (IsEmpty.false b).elim
    simp [hQ0, hp0]
  let M : Matrix m m 𝕜 := partialTraceRight Q
  let T := M.toEuclideanLin
  let d := Module.finrank 𝕜 (EuclideanSpace 𝕜 m)
  let v := T.rightSingularBasis
  obtain ⟨w, hw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let s : Fin d → ℝ := fun i ↦ T.singularValues i
  let U : Matrix m (Fin d) 𝕜 := of fun a i ↦ v i a
  let W : Matrix m (Fin d) 𝕜 := of fun a i ↦ w i a
  let D : Matrix (Fin d) (Fin d) 𝕜 := diagonal fun i ↦ ((s i ^ (p - 1) : ℝ) : 𝕜)
  let Z : Matrix m m 𝕜 := U * D * Wᴴ
  have hUU : Uᴴ * U = 1 := conjTranspose_mul_self_of_orthonormalBasis v
  have hWW : Wᴴ * W = 1 := conjTranspose_mul_self_of_orthonormalBasis w
  have hMU : M * U = W * (diagonal (fun i ↦ (s i : 𝕜)) : Matrix (Fin d) (Fin d) 𝕜) := by
    ext a i
    have hTv : T (v i) = ((s i : ℝ) : 𝕜) • w i := by
      rw [T.apply_rightSingularBasis i]
      rcases eq_or_ne (s i) 0 with hσ | hσ
      · simp [s, hσ]
      · rw [hw i i rfl hσ]
    have ha := congrArg (fun x : EuclideanSpace 𝕜 m ↦ x a) hTv
    simp only [PiLp.smul_apply, smul_eq_mul, mul_comm ((s i : ℝ) : 𝕜)] at ha
    rw [mul_diagonal]
    simp only [Matrix.mul_apply, U, W, of_apply]
    simpa [T, toLpLin_apply, mulVec, dotProduct, mul_comm] using ha
  have htr : (M * Z).trace = ((schattenNorm p M ^ p : ℝ) : 𝕜) := by
    have hMZ : M * Z =
        W * ((diagonal (fun i ↦ (s i : 𝕜)) : Matrix (Fin d) (Fin d) 𝕜) * D) * Wᴴ := by
      dsimp only [Z]
      calc M * (U * D * Wᴴ)
          = (M * U) * D * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * ((diagonal (fun i ↦ (s i : 𝕜)) : Matrix (Fin d) (Fin d) 𝕜) * D) * Wᴴ := by
            rw [hMU]; simp only [Matrix.mul_assoc]
    rw [hMZ, trace_mul_cycle, hWW, Matrix.one_mul]
    have hdiag : (diagonal (fun i ↦ (s i : 𝕜)) : Matrix (Fin d) (Fin d) 𝕜) * D =
        diagonal (fun i ↦ ((s i ^ p : ℝ) : 𝕜)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      rw [← RCLike.ofReal_mul]
      congr 1
      rcases eq_or_lt_of_le (T.singularValues_nonneg i) with hs0 | hspos
      · have hs0' : s i = 0 := hs0.symm
        rw [hs0', zero_mul, Real.zero_rpow hp0.ne']
      · dsimp only [s]
        rw [← Real.rpow_one_add' hspos.le (by linarith : 1 + (p - 1) ≠ 0)]
        ring_nf
    rw [hdiag, trace_diagonal, ← RCLike.ofReal_sum]
    congr 1
    have hidx : ∑ i : Fin d, s i ^ p =
        ∑ i : Fin (Fintype.card m), (M.toEuclideanLin.singularValues i) ^ p :=
      Fintype.sum_equiv (finCongr (finrank_euclideanSpace (𝕜 := 𝕜) (ι := m)))
        (fun i ↦ s i ^ p) (fun i ↦ (M.toEuclideanLin.singularValues i) ^ p) fun _ ↦ rfl
    rw [hidx, schattenNorm_def p M]
    have hS0 : 0 ≤ ∑ i : Fin (Fintype.card m), (M.toEuclideanLin.singularValues i) ^ p :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (T.singularValues_nonneg i) p
    rw [← Real.rpow_mul hS0, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have htr_re : schattenNorm p M ^ p = RCLike.re (Q * (Z ⊗ₖ (1 : Matrix n n 𝕜))).trace := by
    have h1 := congrArg RCLike.re htr
    rw [RCLike.ofReal_re, trace_partialTraceRight_mul] at h1
    exact h1.symm
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hD1 : D = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [D, Matrix.one_apply, hij]
    have hZ_norm : ‖Z‖ ≤ 1 := by
      have hZ1 : Z = U * Wᴴ := by simp [Z, hD1]
      rw [hZ1]
      calc ‖U * Wᴴ‖ ≤ ‖U‖ * ‖Wᴴ‖ := l2_opNorm_mul U Wᴴ
        _ ≤ 1 * 1 := by
            rw [l2_opNorm_conjTranspose]
            exact mul_le_mul (l2_opNorm_le_one_of_conjTranspose_mul_self hUU)
              (l2_opNorm_le_one_of_conjTranspose_mul_self hWW) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hZ1_norm : ‖Z ⊗ₖ (1 : Matrix n n 𝕜)‖ ≤ 1 :=
      (l2_opNorm_kronecker_one Z).trans hZ_norm
    calc schattenNorm 1 M
        = schattenNorm 1 M ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = RCLike.re (Q * (Z ⊗ₖ (1 : Matrix n n 𝕜))).trace := htr_re
      _ ≤ |RCLike.re (Q * (Z ⊗ₖ (1 : Matrix n n 𝕜))).trace| := le_abs_self _
      _ ≤ ‖(Q * (Z ⊗ₖ (1 : Matrix n n 𝕜))).trace‖ := RCLike.abs_re_le_norm _
      _ ≤ schattenNorm 1 (Q * (Z ⊗ₖ (1 : Matrix n n 𝕜))) :=
          norm_trace_le_schattenNorm_one _
      _ ≤ schattenNorm 1 Q * ‖Z ⊗ₖ (1 : Matrix n n 𝕜)‖ :=
          schattenNorm_mul_le_mul_l2_opNorm zero_lt_one Q _
      _ ≤ schattenNorm 1 Q * 1 :=
          mul_le_mul_of_nonneg_left hZ1_norm (schattenNorm_nonneg 1 Q)
      _ = (Fintype.card n : ℝ) ^ ((1 - 1 : ℝ) / 1) * schattenNorm 1 Q := by
          simp
  · let q : ℝ := p / (p - 1)
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hq1 : 1 ≤ q := (one_le_div hp_sub).mpr (by linarith)
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    have hpq : 1 / p + 1 / q = 1 := by
      dsimp only [q]
      field_simp [hp0.ne', hp_sub.ne']
      ring
    have hq_inv : 1 / q = (p - 1) / p := by
      dsimp only [q]
      rw [one_div_div]
    have hZ_norm : schattenNorm q Z = schattenNorm p M ^ (p - 1) := by
      have hq2 : 0 < q / 2 := div_pos hq0 two_pos
      have hZZ :
          Zᴴ * Z = W * (diagonal (RCLike.ofReal ∘ fun i ↦ (s i ^ (p - 1)) ^ 2) :
            Matrix (Fin d) (Fin d) 𝕜) * Wᴴ := by
        have hD_herm : Dᴴ = D := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [D]
          · simp [D, hij, Ne.symm hij]
        dsimp only [Z]
        calc (U * D * Wᴴ)ᴴ * (U * D * Wᴴ)
            = W * Dᴴ * (Uᴴ * U) * D * Wᴴ := by
                simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = W * (D * D) * Wᴴ := by
                rw [hD_herm, hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = W * (diagonal (RCLike.ofReal ∘ fun i ↦ (s i ^ (p - 1)) ^ 2) :
                Matrix (Fin d) (Fin d) 𝕜) * Wᴴ := by
                congr 1; congr 1
                rw [diagonal_mul_diagonal]
                ext i j
                by_cases hij : i = j
                · subst hij
                  simp [sq, RCLike.ofReal_mul]
                · simp [hij]
      have hsq : schattenNorm q Z ^ 2 = schattenNorm (q / 2) (Zᴴ * Z) := by
        have h2 : 2 * (q / 2) = q := by ring
        have h := schattenNorm_two_mul_sq_eq_conjTranspose_mul hq2 Z
        rwa [h2] at h
      rw [hZZ, trace_conj_diagonal_rpow W hWW _ (fun i ↦ sq_nonneg _) hq2] at hsq
      have hsum_eq :
          (∑ i : Fin d, ((s i ^ (p - 1)) ^ 2) ^ (q / 2)) ^ (1 / (q / 2)) =
            (schattenNorm p M ^ (p - 1)) ^ 2 := by
        have hterm : ∑ i : Fin d, ((s i ^ (p - 1)) ^ 2) ^ (q / 2) =
            ∑ i : Fin d, s i ^ p := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Real.rpow_natCast (s i ^ (p - 1)), Nat.cast_ofNat,
            ← Real.rpow_mul (Real.rpow_nonneg (T.singularValues_nonneg i) (p - 1)),
            ← Real.rpow_mul (T.singularValues_nonneg i)]
          congr 1
          dsimp only [q]
          field_simp [hp_sub.ne']
        have hidx : ∑ i : Fin d, s i ^ p =
            ∑ i : Fin (Fintype.card m), (M.toEuclideanLin.singularValues i) ^ p :=
          Fintype.sum_equiv (finCongr (finrank_euclideanSpace (𝕜 := 𝕜) (ι := m)))
            (fun i ↦ s i ^ p) (fun i ↦ (M.toEuclideanLin.singularValues i) ^ p) fun _ ↦ rfl
        rw [hterm, hidx, schattenNorm_def p M]
        set S := ∑ i : Fin (Fintype.card m), (M.toEuclideanLin.singularValues i) ^ p
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
          Real.rpow_nonneg (T.singularValues_nonneg i) p
        rw [← Real.rpow_natCast ((S ^ (1 / p)) ^ (p - 1)), Nat.cast_ofNat,
          ← Real.rpow_mul (Real.rpow_nonneg hS0 (1 / p)), ← Real.rpow_mul hS0]
        congr 1
        dsimp only [q]
        field_simp [hp0.ne', hp_sub.ne']
      rw [hsum_eq] at hsq
      exact (sq_eq_sq₀ (schattenNorm_nonneg q Z)
        (Real.rpow_nonneg (schattenNorm_nonneg p M) (p - 1))).mp hsq
    have hmain : schattenNorm p M ^ p ≤
        (Fintype.card n : ℝ) ^ ((p - 1) / p) * schattenNorm p Q * schattenNorm p M ^ (p - 1) := by
      calc schattenNorm p M ^ p
          = RCLike.re (Q * (Z ⊗ₖ (1 : Matrix n n 𝕜))).trace := htr_re
        _ ≤ |RCLike.re (Q * (Z ⊗ₖ (1 : Matrix n n 𝕜))).trace| := le_abs_self _
        _ ≤ schattenNorm p Q * schattenNorm q (Z ⊗ₖ (1 : Matrix n n 𝕜)) :=
            abs_re_trace_mul_le_schattenNorm hp hq1 hpq Q _
        _ = schattenNorm p Q * ((Fintype.card n : ℝ) ^ (1 / q) * schattenNorm q Z) := by
            rw [schattenNorm_kronecker_one hq0 Z]
        _ = (Fintype.card n : ℝ) ^ ((p - 1) / p) * schattenNorm p Q *
              schattenNorm p M ^ (p - 1) := by
            rw [hq_inv, hZ_norm]; ring
    rcases eq_or_lt_of_le (schattenNorm_nonneg p M) with hM0 | hMpos
    · rw [← hM0]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (schattenNorm_nonneg p Q)
    · have hMp1_pos : 0 < schattenNorm p M ^ (p - 1) := Real.rpow_pos_of_pos hMpos (p - 1)
      have hMp_eq : schattenNorm p M ^ p = schattenNorm p M * schattenNorm p M ^ (p - 1) := by
        rw [← Real.rpow_one_add' hMpos.le (by linarith : 1 + (p - 1) ≠ 0)]
        ring_nf
      rw [hMp_eq] at hmain
      exact le_of_mul_le_mul_right hmain hMp1_pos

/-- Nuclear (`p = 1`) partial-trace contractivity: `‖partialTraceRight Q‖₁ ≤ ‖Q‖₁`. -/
theorem schattenNorm_one_partialTraceRight_le (Q : Matrix (m × n) (m × n) 𝕜) :
    schattenNorm 1 (partialTraceRight Q) ≤ schattenNorm 1 Q := by
  simpa using schattenNorm_partialTraceRight_le (p := 1) le_rfl Q

/-- Hilbert–Schmidt (`p = 2`) partial-trace Lipschitz bound:
`‖partialTraceRight Q‖₂ ≤ √(card n) * ‖Q‖₂`. -/
theorem schattenNorm_two_partialTraceRight_le (Q : Matrix (m × n) (m × n) 𝕜) :
    schattenNorm 2 (partialTraceRight Q) ≤ √(Fintype.card n) * schattenNorm 2 Q := by
  have h := schattenNorm_partialTraceRight_le (p := 2) one_le_two Q
  have hexp : ((2 : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  rwa [hexp, ← Real.sqrt_eq_rpow] at h

end PartialTrace

section QuantumChannels

variable {m n E : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype E]

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
private lemma krausSum_eq_partialTraceRight (K : E → Matrix n m ℂ) (X : Matrix m m ℂ) :
    let W : Matrix (n × E) m ℂ := of fun p a ↦ K p.2 p.1 a
    (∑ e : E, K e * X * (K e)ᴴ) = partialTraceRight (W * X * Wᴴ) := by
  intro W
  ext b₁ b₂
  simp only [Matrix.sum_apply, partialTraceRight_apply, Matrix.mul_apply, conjTranspose_apply, W,
    of_apply]

omit [Fintype m] [DecidableEq n] in
private lemma conjTranspose_mul_self_stacked_kraus (K : E → Matrix n m ℂ)
    (hK : ∑ e : E, (K e)ᴴ * K e = 1) :
    let W : Matrix (n × E) m ℂ := of fun p a ↦ K p.2 p.1 a
    Wᴴ * W = 1 := by
  intro W
  ext a₁ a₂
  have h1 := congr_fun₂ hK a₁ a₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, W, of_apply,
    Fintype.sum_prod_type] at h1 ⊢
  rwa [Finset.sum_comm]

/-- **Rastegin channel Lipschitz inequality (Kraus form):** for any trace-preserving Kraus
family `K : E → Matrix n m ℂ` (`∑ e, (K e)ᴴ * K e = 1`) and `1 ≤ p`,
`‖∑ e, K e * X * (K e)ᴴ‖_p ≤ (card E)^((p - 1) / p) * ‖X‖_p`. -/
theorem schattenNorm_krausSum_le {p : ℝ} (hp : 1 ≤ p) (K : E → Matrix n m ℂ)
    (hK : ∑ e : E, (K e)ᴴ * K e = 1) (X : Matrix m m ℂ) :
    schattenNorm p (∑ e : E, K e * X * (K e)ᴴ) ≤
      (Fintype.card E : ℝ) ^ ((p - 1) / p) * schattenNorm p X := by
  classical
  let W : Matrix (n × E) m ℂ := of fun p a ↦ K p.2 p.1 a
  have hW_iso : Wᴴ * W = 1 := conjTranspose_mul_self_stacked_kraus K hK
  have hW_norm : ‖W‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self hW_iso
  rw [krausSum_eq_partialTraceRight K X]
  calc schattenNorm p (partialTraceRight (W * X * Wᴴ))
      ≤ (Fintype.card E : ℝ) ^ ((p - 1) / p) * schattenNorm p (W * X * Wᴴ) :=
        schattenNorm_partialTraceRight_le hp (W * X * Wᴴ)
    _ ≤ (Fintype.card E : ℝ) ^ ((p - 1) / p) * (schattenNorm p X * ‖W‖ ^ 2) := by
        gcongr
        exact (schattenNorm_mul_conjTranspose_le_min hp W X).trans (min_le_right _ _)
    _ ≤ (Fintype.card E : ℝ) ^ ((p - 1) / p) * (schattenNorm p X * 1 ^ 2) := by
        gcongr
        exact schattenNorm_nonneg p X
    _ = (Fintype.card E : ℝ) ^ ((p - 1) / p) * schattenNorm p X := by ring

/-- Spectral operator-norm Lipschitz bound for a trace-preserving Kraus channel:
`‖∑ e, K e * X * (K e)ᴴ‖ ≤ (card E) * ‖X‖`. -/
theorem l2_opNorm_krausSum_le (K : E → Matrix n m ℂ) (hK : ∑ e : E, (K e)ᴴ * K e = 1)
    (X : Matrix m m ℂ) :
    ‖∑ e : E, K e * X * (K e)ᴴ‖ ≤ (Fintype.card E : ℝ) * ‖X‖ := by
  classical
  let W : Matrix (n × E) m ℂ := of fun p a ↦ K p.2 p.1 a
  have hW_iso : Wᴴ * W = 1 := conjTranspose_mul_self_stacked_kraus K hK
  have hW_norm : ‖W‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self hW_iso
  rw [krausSum_eq_partialTraceRight K X]
  calc ‖partialTraceRight (W * X * Wᴴ)‖
      ≤ (Fintype.card E : ℝ) * ‖W * X * Wᴴ‖ := l2_opNorm_partialTraceRight_le (W * X * Wᴴ)
    _ ≤ (Fintype.card E : ℝ) * (‖W * X‖ * ‖Wᴴ‖) := by
        gcongr; exact l2_opNorm_mul _ _
    _ ≤ (Fintype.card E : ℝ) * ((‖W‖ * ‖X‖) * ‖W‖) := by
        rw [l2_opNorm_conjTranspose]; gcongr; exact l2_opNorm_mul _ _
    _ ≤ (Fintype.card E : ℝ) * ((1 * ‖X‖) * 1) := by gcongr
    _ = (Fintype.card E : ℝ) * ‖X‖ := by ring

omit [DecidableEq n] in
private lemma exists_kraus_card_eq_rank_choi
    (Φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ)
    (hTP : ∀ X : CStarMatrix m m ℂ,
      (CStarMatrix.ofMatrix.symm (Φ X)).trace = (CStarMatrix.ofMatrix.symm X).trace) :
    let C : Matrix (m × n) (m × n) ℂ :=
      CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix Φ.toLinearMap))
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (K : ι → Matrix n m ℂ),
      Fintype.card ι = C.rank ∧
      (∑ e : ι, (K e)ᴴ * K e = 1) ∧
      ∀ X : Matrix m m ℂ,
        CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X)) = ∑ e : ι, K e * X * (K e)ᴴ := by
  classical
  intro C
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr Φ.choiMatrix_nonneg)
  have hC_eq : C = (CStarMatrix.ofMatrix.symm R)ᴴ * CStarMatrix.ofMatrix.symm R := by
    ext a b
    have h1 := congrArg (fun Z : CStarMatrix (m × n) (m × n) ℂ ↦ Z a b) hR
    simpa [C, CStarMatrix.mul_apply, CStarMatrix.star_apply, Matrix.mul_apply,
      conjTranspose_apply] using h1
  have hC_psd : C.PosSemidef := hC_eq ▸ posSemidef_conjTranspose_mul_self _
  let U : Matrix (m × n) (m × n) ℂ := (hC_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let d : m × n → ℝ := hC_psd.isHermitian.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hC_psd.isHermitian.eigenvectorUnitary
  have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC_psd.isHermitian.eigenvectorUnitary
  have hspec : C = U * diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
    have hst := hC_psd.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hst
    exact hst
  let Supp := { s : m × n // 0 < d s }
  have hrank : Fintype.card Supp = C.rank := by
    have hu1 : IsUnit U.det := isUnit_det_of_left_inverse hU_unit
    have hu2 : IsUnit Uᴴ.det := isUnit_det_of_left_inverse (by simpa using hUU)
    rw [hspec, rank_mul_eq_left_of_isUnit_det _ _ hu2,
      rank_mul_eq_right_of_isUnit_det _ _ hu1, rank_diagonal]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun s ↦ ?_)
    simp only [Function.comp_apply]
    exact ⟨fun hs ↦ Complex.ofReal_ne_zero.mpr hs.ne',
      fun hs ↦ lt_of_le_of_ne (hC_psd.eigenvalues_nonneg s)
        (Ne.symm (Complex.ofReal_ne_zero.mp hs))⟩
  let eSupp : Fin C.rank ≃ Supp := (finCongr hrank.symm).trans (Fintype.equivFin Supp).symm
  let K : Fin C.rank → Matrix n m ℂ := fun k ↦
    of fun j i ↦ (Real.sqrt (d (eSupp k).1) : ℂ) * U (i, j) (eSupp k).1
  have hPhi : ∀ X : Matrix m m ℂ,
      CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X)) =
        ∑ k : Fin C.rank, K k * X * (K k)ᴴ := by
    intro X
    ext j₁ j₂
    have happly := congrArg (fun Z : CStarMatrix n n ℂ ↦ Z j₁ j₂)
      (CStarMatrix.apply_eq_sum_choiMatrix Φ.toLinearMap (CStarMatrix.ofMatrix X))
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      CStarMatrix.ofMatrix_apply, CStarMatrix.choiMatrix_apply] at happly
    change (Φ.toLinearMap (CStarMatrix.ofMatrix X)) j₁ j₂ =
      (∑ k : Fin C.rank, K k * X * (K k)ᴴ) j₁ j₂
    rw [happly]
    have hsum_supp :
        (∑ k : Fin C.rank, K k * X * (K k)ᴴ) j₁ j₂ =
          ∑ s : Supp, ∑ a : m, (∑ x : m, (Real.sqrt (d s.1) : ℂ) * U (x, j₁) s.1 * X x a) *
            star ((Real.sqrt (d s.1) : ℂ) * U (a, j₂) s.1) := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K, of_apply]
      exact Fintype.sum_equiv eSupp _ _ fun _ ↦ rfl
    rw [hsum_supp]
    have hswap : (∑ s : Supp, ∑ a : m, (∑ x : m, (Real.sqrt (d s.1) : ℂ) * U (x, j₁) s.1 * X x a) *
        star ((Real.sqrt (d s.1) : ℂ) * U (a, j₂) s.1)) =
        ∑ i₁ : m, ∑ i₂ : m, X i₁ i₂ *
          ∑ s : Supp, U (i₁, j₁) s.1 * (d s.1 : ℂ) * star (U (i₂, j₂) s.1) := by
      rw [Finset.sum_comm]
      have hmid : ∀ i₂ : m,
          (∑ x : Supp, (∑ x_1 : m, (Real.sqrt (d x.1) : ℂ) * U (x_1, j₁) x.1 * X x_1 i₂) *
            star ((Real.sqrt (d x.1) : ℂ) * U (i₂, j₂) x.1)) =
          ∑ i₁ : m, ∑ s : Supp, ((Real.sqrt (d s.1) : ℂ) * U (i₁, j₁) s.1 * X i₁ i₂) *
            star ((Real.sqrt (d s.1) : ℂ) * U (i₂, j₂) s.1) := by
        intro i₂
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      simp_rw [hmid]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsq : (Real.sqrt (d s.1) : ℂ) * star (Real.sqrt (d s.1) : ℂ) = (d s.1 : ℂ) := by
        rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt s.2.le]
      calc ((Real.sqrt (d s.1) : ℂ) * U (i₁, j₁) s.1 * X i₁ i₂) *
            star ((Real.sqrt (d s.1) : ℂ) * U (i₂, j₂) s.1)
          = X i₁ i₂ * (U (i₁, j₁) s.1 *
              ((Real.sqrt (d s.1) : ℂ) * star (Real.sqrt (d s.1) : ℂ)) *
              star (U (i₂, j₂) s.1)) := by
              rw [star_mul]; ring
        _ = X i₁ i₂ * (U (i₁, j₁) s.1 * (d s.1 : ℂ) * star (U (i₂, j₂) s.1)) := by rw [hsq]
    rw [hswap]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    congr 1
    have hC_entry : (Φ.toLinearMap (CStarMatrix.stdBasis i₁ i₂)) j₁ j₂ =
        ∑ s : m × n, U (i₁, j₁) s * (d s : ℂ) * star (U (i₂, j₂) s) := by
      have h1 : (Φ.toLinearMap (CStarMatrix.stdBasis i₁ i₂)) j₁ j₂ = C (i₁, j₁) (i₂, j₂) := by
        simp [C]
      rw [h1, hspec]
      simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, conjTranspose_apply, Function.comp_apply]
      rfl
    have hsub : (∑ s : Supp, U (i₁, j₁) s.1 * (d s.1 : ℂ) * star (U (i₂, j₂) s.1)) =
        ∑ s : m × n, if 0 < d s then U (i₁, j₁) s * (d s : ℂ) * star (U (i₂, j₂) s) else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter fun s : m × n ↦ 0 < d s)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun s ↦ by simp) _ _ fun _ ↦ rfl
    rw [hC_entry, hsub]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hs
    · rfl
    · have hd0 : d s = 0 := le_antisymm (not_lt.mp hs) (hC_psd.eigenvalues_nonneg s)
      simp [hd0]
  have hK_tp : ∑ k : Fin C.rank, (K k)ᴴ * K k = 1 := by
    ext i₁ i₂
    have hunit : CStarMatrix.ofMatrix.symm
        (Φ (CStarMatrix.ofMatrix (single i₂ i₁ (1 : ℂ)))) =
        ∑ k : Fin C.rank, K k * single i₂ i₁ (1 : ℂ) * (K k)ᴴ := hPhi _
    have htr_eq := congrArg Matrix.trace hunit
    rw [hTP, Equiv.symm_apply_apply] at htr_eq
    have hlhs : (single i₂ i₁ (1 : ℂ)).trace = (1 : Matrix m m ℂ) i₁ i₂ := by
      rw [trace, Finset.sum_eq_single i₂]
      · simp [single_apply, Matrix.one_apply]
      · intro x _ hx; simp [hx.symm]
      · intro hi₂; exact (hi₂ (Finset.mem_univ i₂)).elim
    have hrhs : (∑ k : Fin C.rank, K k * single i₂ i₁ (1 : ℂ) * (K k)ᴴ).trace =
        (∑ k : Fin C.rank, (K k)ᴴ * K k) i₁ i₂ := by
      rw [trace_sum]
      simp only [trace, diag_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i₁]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single i₂]
        · simp [mul_comm]
        · intro j _ hj; simp [hj.symm]
        · intro hi₂; exact (hi₂ (Finset.mem_univ i₂)).elim
      · intro y _ hy
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have h0 : ∑ j : m, K k b j * single i₂ i₁ (1 : ℂ) j y = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hy.symm]
        rw [h0, zero_mul]
      · intro hi₁; exact (hi₁ (Finset.mem_univ i₁)).elim
    exact hrhs.symm.trans (htr_eq.symm.trans hlhs)
  exact ⟨Fin C.rank, inferInstance, inferInstance, K, Fintype.card_fin C.rank, hK_tp, hPhi⟩

/-- **Rastegin channel Lipschitz inequality (Choi-rank form):** for any completely positive
trace-preserving map `Φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ` and `1 ≤ p`,
`‖Φ X‖_p ≤ (rank C_Φ)^((p - 1) / p) * ‖X‖_p`. -/
theorem schattenNorm_cpMap_le_rank_choi {p : ℝ} (hp : 1 ≤ p)
    (Φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ)
    (hTP : ∀ X : CStarMatrix m m ℂ,
      (CStarMatrix.ofMatrix.symm (Φ X)).trace = (CStarMatrix.ofMatrix.symm X).trace)
    (X : CStarMatrix m m ℂ) :
    let C : Matrix (m × n) (m × n) ℂ :=
      CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix Φ.toLinearMap))
    schattenNorm p (CStarMatrix.ofMatrix.symm (Φ X)) ≤
      (C.rank : ℝ) ^ ((p - 1) / p) * schattenNorm p (CStarMatrix.ofMatrix.symm X) := by
  intro C
  obtain ⟨ι, _, _, K, hcard, hK, hPhi⟩ := exists_kraus_card_eq_rank_choi Φ hTP
  have hX : Φ X = Φ (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm X)) := by simp
  rw [hX, hPhi, ← hcard]
  exact schattenNorm_krausSum_le hp K hK (CStarMatrix.ofMatrix.symm X)

/-- Spectral operator-norm Lipschitz bound for a completely positive trace-preserving map:
`‖Φ X‖ ≤ (rank C_Φ) * ‖X‖`. -/
theorem l2_opNorm_cpMap_le_rank_choi
    (Φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ)
    (hTP : ∀ X : CStarMatrix m m ℂ,
      (CStarMatrix.ofMatrix.symm (Φ X)).trace = (CStarMatrix.ofMatrix.symm X).trace)
    (X : CStarMatrix m m ℂ) :
    let C : Matrix (m × n) (m × n) ℂ :=
      CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix Φ.toLinearMap))
    ‖CStarMatrix.ofMatrix.symm (Φ X)‖ ≤
      (C.rank : ℝ) * ‖CStarMatrix.ofMatrix.symm X‖ := by
  intro C
  obtain ⟨ι, _, _, K, hcard, hK, hPhi⟩ := exists_kraus_card_eq_rank_choi Φ hTP
  have hX : Φ X = Φ (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm X)) := by simp
  rw [hX, hPhi, ← hcard]
  exact l2_opNorm_krausSum_le K hK (CStarMatrix.ofMatrix.symm X)

end QuantumChannels

end Matrix
