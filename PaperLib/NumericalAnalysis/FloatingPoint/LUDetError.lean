module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant
public import PaperLib.NumericalAnalysis.FloatingPoint.HighamGamma
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import PaperLib.NumericalAnalysis.FloatingPoint.TriangularSolve
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Determinant Perturbations and Pivoted LU Error Analysis

This module complements `PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant`,
`PaperLib.NumericalAnalysis.FloatingPoint.HighamGamma`, and
`PaperLib.NumericalAnalysis.FloatingPoint.TriangularSolve` with signed integer-power
product bounds in Higham's $\gamma_n(u) = n u / (1 - n u)$ calculus, componentwise backward and
forward error bounds for inner products and matrix-vector products, the Ipsen–Rehman Euclidean
operator-norm determinant perturbation bound, and backward/forward error bounds for floating-point
Gaussian elimination with partial pivoting (GEPP) and LU determinant evaluation (N. J. Higham,
*Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, Chapters 3, 9, and 14;
I. C. F. Ipsen and R. Rehman, *Perturbation bounds for determinants and characteristic polynomials*,
SIAM J. Matrix Anal. Appl. 30 (2008), no. 2, 762–776).

## Main declarations

- **Supplementary $\gamma_n$ calculus**: `FloatingPoint.le_gammaConst`,
  `FloatingPoint.exists_theta_prod_one_add_zpow`.
- **Inner-product and matrix-vector $\gamma_n$ backward/forward bounds**:
  `FloatingPoint.exists_backward_flDot`, `FloatingPoint.exists_backward_flMatVec`,
  `FloatingPoint.abs_mulVec_sub_flMatVec_le_gammaConst`.
- **Ipsen–Rehman Euclidean determinant perturbation bounds**:
  `Matrix.abs_det_add_sub_det_le_l2OpNorm`, `Matrix.abs_det_add_sub_det_le_mul_l2OpNorm`,
  `Matrix.exists_ipsenRehman_equality_fin_two`, `Matrix.exists_strict_ipsenRehman_fin_two`.
- **Pivoted floating-point LU factorization and determinant error bounds**:
  `FloatingPoint.LURoundSchedule`, `FloatingPoint.flProd`, `FloatingPoint.flLUPivot`,
  `FloatingPoint.flDetLU`, `FloatingPoint.flLUPivot_isUnitLowerTriangular`,
  `FloatingPoint.flLUPivot_isUpperTriangular`, `FloatingPoint.flLUPivot_backward_le`,
  `FloatingPoint.luGrowthConst`, `FloatingPoint.flLUPivot_l2OpNorm_entryAbs_mul_le`,
  `FloatingPoint.exists_theta_flDetLU`, `FloatingPoint.flDetLU_zero`,
  `FloatingPoint.luDetSmallnessConst`, `FloatingPoint.luDetConst`,
  `FloatingPoint.abs_flDetLU_sub_det_le`, `FloatingPoint.exists_flDetLU_bound_fin_two`.
-/

public section

namespace FloatingPoint

private lemma abs_one_add_le {δ u : ℝ} (hδ : |δ| ≤ u) : |1 + δ| ≤ 1 + u := by
  have := abs_add_le 1 δ; simp only [abs_one] at this; linarith

private lemma abs_mul_one_add_sub_one_le {a b x u : ℝ} (hx : 0 ≤ x) (ha : |a| ≤ x)
    (hb : |b| ≤ u) : |(1 + a) * (1 + b) - 1| ≤ x * (1 + u) + u := by
  calc |(1 + a) * (1 + b) - 1| = |a * (1 + b) + b| := by ring_nf
    _ ≤ |a| * |1 + b| + |b| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ x * (1 + u) + u := add_le_add (mul_le_mul ha (abs_one_add_le hb) (abs_nonneg _) hx) hb

private lemma abs_mul_one_add_pow_le {a b u : ℝ} (k : ℕ) (hu : 0 ≤ u)
    (ha : |a| ≤ (1 + u) ^ k - 1) (hb : |b| ≤ u) :
    |(1 + a) * (1 + b) - 1| ≤ (1 + u) ^ (k + 1) - 1 := by
  refine (abs_mul_one_add_sub_one_le (sub_nonneg.mpr (one_le_pow₀ (by linarith))) ha hb).trans_eq ?_
  rw [pow_succ]; ring

/-! ### 1. Supplementary Higham `γ_n` lemmas -/

section GammaExtras

/-- `u ≤ gammaConst n u` whenever `1 ≤ n`, `0 ≤ u`, and `(n : ℝ) * u < 1`. -/
theorem le_gammaConst {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    u ≤ gammaConst n u := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact le_trans (by simpa using mul_le_mul_of_nonneg_right hn1 hu) (mul_le_gammaConst n hu hnu)

private lemma gammaConst_add_div_one_sub_le_succ (m : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hmu : ((m + 1 : ℕ) : ℝ) * u < 1) :
    (gammaConst m u + u) / (1 - u) ≤ gammaConst (m + 1) u := by
  have hm_lt : (m : ℝ) * u < 1 := lt_of_le_of_lt (by push_cast; linarith) hmu
  have hu_lt : u < 1 := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  rw [gammaConst_def, gammaConst_def]
  have h1m : 0 < 1 - (m : ℝ) * u := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hrew : ((m : ℝ) * u / (1 - (m : ℝ) * u) + u) / (1 - u) =
      (((m + 1 : ℕ) : ℝ) * u - (m : ℝ) * u ^ 2) / ((1 - (m : ℝ) * u) * (1 - u)) := by
    field_simp; push_cast; ring
  rw [hrew, div_le_div_iff₀ (mul_pos h1m h1u) (by linarith)]
  have hid : ((m + 1 : ℕ) : ℝ) * u * ((1 - (m : ℝ) * u) * (1 - u)) -
      (((m + 1 : ℕ) : ℝ) * u - (m : ℝ) * u ^ 2) * (1 - ((m + 1 : ℕ) : ℝ) * u) =
      (m : ℝ) * u ^ 2 := by push_cast; ring
  linarith [show 0 ≤ (m : ℝ) * u ^ 2 by positivity]

/-- Signed relative-perturbation product bound: for `|δ i| ≤ u`, `ρ i ∈ {1, -1}`, and `n * u < 1`,
`∏ i, (1 + δ i)^(ρ i) = 1 + θ` for some `|θ| ≤ gammaConst n u`. -/
theorem exists_theta_prod_one_add_zpow {n : ℕ} (δ : Fin n → ℝ) (ρ : Fin n → ℤ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u) (hρ : ∀ i, ρ i = 1 ∨ ρ i = -1)
    (hnu : (n : ℝ) * u < 1) :
    ∃ θ : ℝ, |θ| ≤ gammaConst n u ∧ ∏ i : Fin n, (1 + δ i) ^ (ρ i) = 1 + θ := by
  obtain ⟨θ, hθ, hprod⟩ := exists_theta_prod_one_add_signed_le_gammaConst Finset.univ δ
    (fun i ↦ decide (ρ i = 1)) hu (by simpa using hnu) (fun i _ ↦ hδ i)
  refine ⟨θ, by simpa using hθ, ?_⟩
  rw [← hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases hρ i with h1 | hm1
  · simp [h1]
  · simp [hm1]

end GammaExtras

/-! ### 2. Inner-product and matrix-vector backward and forward error bounds -/

section BackwardMatVec

open scoped Matrix
open PaperLib.FloatingPoint (flMatVec flMatVec_apply)

private theorem exists_backward_flSum {n : ℕ} (x η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hη : ∀ i, |η i| ≤ u) :
    ∃ factor : Fin n → ℝ,
      (∀ i, |factor i - 1| ≤ (1 + u) ^ (n - 1) - 1) ∧
        flSum x η = ∑ i : Fin n, x i * factor i := by
  induction n with
  | zero => exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | succ m ih =>
    cases m with
    | zero => exact ⟨fun _ ↦ 1, fun _ ↦ by simp, by simp⟩
    | succ k =>
      obtain ⟨f₀, hf₀_le, hf₀_eq⟩ := ih (Fin.init x) (Fin.init η) (fun i ↦ hη i.castSucc)
      set e : ℝ := η (Fin.last (k + 1))
      have he : |e| ≤ u := hη (Fin.last (k + 1))
      let factor : Fin (k + 1 + 1) → ℝ := Fin.snoc (fun i ↦ f₀ i * (1 + e)) (1 + e)
      refine ⟨factor, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [factor, Fin.snoc_last, add_sub_cancel_left]
          have hrem := binomQuadRem_nonneg (k + 1) hu
          rw [binomQuadRem_def] at hrem
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          change |e| ≤ (1 + u) ^ (k + 1) - 1; nlinarith
        · simp only [factor, Fin.snoc_castSucc]
          simpa only [Nat.add_sub_cancel, add_sub_cancel] using
            abs_mul_one_add_pow_le k hu (hf₀_le j) he
      · rw [flSum_succ_succ, hf₀_eq, Fin.sum_univ_castSucc (n := k + 1)]
        simp only [factor, Fin.snoc_castSucc, Fin.snoc_last, Fin.init, add_mul, Finset.sum_mul]
        exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Componentwise backward error bound for left-to-right floating-point inner products:
`flDot a b δ η = ∑ i, (a i + Δa i) * b i` with `|Δa i| ≤ gammaConst n u * |a i|`. -/
theorem exists_backward_flDot {n : ℕ} (a b δ η : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) (hnu : (n : ℝ) * u < 1) :
    ∃ Δa : Fin n → ℝ, (∀ i, |Δa i| ≤ gammaConst n u * |a i|) ∧
      flDot a b δ η = ∑ i : Fin n, (a i + Δa i) * b i := by
  cases n with
  | zero => exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | succ m =>
    rw [flDot_def]
    obtain ⟨factor, hfac_le, hfac_eq⟩ :=
      exists_backward_flSum (fun i ↦ a i * b i * (1 + δ i)) η hu hη
    refine ⟨fun i ↦ a i * ((1 + δ i) * factor i - 1), fun i ↦ ?_, ?_⟩
    · have hprod : |(1 + δ i) * factor i - 1| ≤ gammaConst (m + 1) u := by
        rw [show (1 + δ i) * factor i - 1 = (1 + (factor i - 1)) * (1 + δ i) - 1 by ring]
        exact (abs_mul_one_add_pow_le m hu (hfac_le i) (hδ i)).trans
          (one_add_pow_sub_one_le_gammaConst (m + 1) hu hnu)
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hprod (abs_nonneg (a i))
    · rw [hfac_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Componentwise backward error bound for floating-point matrix-vector multiplication:
`flMatVec A b δ η = (A + ΔA) *ᵥ b` with `|ΔA i j| ≤ gammaConst n u * |A i j|`. -/
theorem exists_backward_flMatVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin n → ℝ)
    (δ η : Fin m → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u) (hnu : (n : ℝ) * u < 1) :
    ∃ ΔA : Matrix (Fin m) (Fin n) ℝ, (∀ i j, |ΔA i j| ≤ gammaConst n u * |A i j|) ∧
      flMatVec A b δ η = (A + ΔA) *ᵥ b := by
  choose Δrow hΔ_le hΔ_eq using fun i : Fin m ↦
    exists_backward_flDot (A i) b (δ i) (η i) hu (hδ i) (hη i) hnu
  refine ⟨Matrix.of Δrow, fun i j ↦ hΔ_le i j, ?_⟩
  ext i; simp only [flMatVec_apply, hΔ_eq i, Matrix.mulVec, dotProduct, Matrix.add_apply,
    Matrix.of_apply]

/-- Componentwise forward error bound for `flMatVec` in terms of `gammaConst n u`. -/
theorem abs_mulVec_sub_flMatVec_le_gammaConst {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin n → ℝ) (δ η : Fin m → Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j, |δ i j| ≤ u) (hη : ∀ i j, |η i j| ≤ u)
    (hnu : (n : ℝ) * u < 1) (i : Fin m) :
    |(A *ᵥ b) i - flMatVec A b δ η i| ≤ gammaConst n u * ∑ j : Fin n, |A i j| * |b j| := by
  simp only [Matrix.mulVec, dotProduct, flMatVec_apply]
  exact (abs_dot_sub_flDot_le_mul (A i) b (δ i) (η i) hu (hδ i) (hη i)).trans
    (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gammaConst n hu hnu)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))

end BackwardMatVec

end FloatingPoint

/-! ### 3. Ipsen–Rehman Euclidean determinant perturbation bound -/

namespace Matrix

section IpsenRehman

open scoped Matrix.Norms.L2Operator
open Polynomial

private lemma l2OpNorm_map_ofReal_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M.map Complex.ofRealHom‖ ≤ ‖M‖ := by
  set MC : Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofRealHom
  set T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) MC
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine T.opNorm_le_bound (norm_nonneg M) fun z ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg z))).mp ?_
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (z.ofLp i).re)
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (z.ofLp i).im)
  have hcoord (i : Fin n) : ‖(T z).ofLp i‖ ^ 2 =
      ((M *ᵥ x.ofLp) i) ^ 2 + ((M *ᵥ y.ofLp) i) ^ 2 := by
    have hTz : (T z).ofLp i = (MC *ᵥ z.ofLp) i := rfl
    have hre : ((MC *ᵥ z.ofLp) i).re = (M *ᵥ x.ofLp) i := by
      simp [MC, Matrix.mulVec, dotProduct, Complex.re_sum, x]
    have him : ((MC *ᵥ z.ofLp) i).im = (M *ᵥ y.ofLp) i := by
      simp [MC, Matrix.mulVec, dotProduct, Complex.im_sum, y]
    rw [hTz, Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hMv (v : EuclideanSpace ℝ (Fin n)) :
      ∑ i : Fin n, ((M *ᵥ v.ofLp) i) ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg v))).mpr
      (Matrix.l2_opNorm_mulVec M v)
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [x, y, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
  calc ‖T z‖ ^ 2 = ∑ i : Fin n, ‖(T z).ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq (T z)
    _ = (∑ i : Fin n, ((M *ᵥ x.ofLp) i) ^ 2) + ∑ i : Fin n, ((M *ᵥ y.ofLp) i) ^ 2 := by
        simp_rw [hcoord, Finset.sum_add_distrib]
    _ ≤ (‖M‖ * ‖x‖) ^ 2 + (‖M‖ * ‖y‖) ^ 2 := add_le_add (hMv x) (hMv y)
    _ = (‖M‖ * ‖z‖) ^ 2 := by linear_combination ‖M‖ ^ 2 * hxy

private lemma norm_root_charpoly_le_l2OpNorm {n : ℕ} (MC : Matrix (Fin n) (Fin n) ℂ)
    {μ : ℂ} (hμ : μ ∈ MC.charpoly.roots) : ‖μ‖ ≤ ‖MC‖ := by
  have heval : MC.charpoly.eval μ = 0 := (Polynomial.mem_roots MC.charpoly_monic.ne_zero).mp hμ
  rw [Matrix.eval_charpoly] at heval
  by_contra! hlt
  have hμ_pos : 0 < ‖μ‖ := lt_of_le_of_lt (norm_nonneg MC) hlt
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
  have hu1 : IsUnit (1 - μ⁻¹ • MC) := isUnit_one_sub_of_norm_lt_one <| by
    rw [norm_smul, norm_inv]; exact (inv_mul_lt_iff₀ hμ_pos).mpr (by simpa using hlt)
  have hus : IsUnit (Matrix.scalar (Fin n) μ) :=
    ⟨⟨Matrix.scalar (Fin n) μ, Matrix.scalar (Fin n) μ⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hμ_ne, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hμ_ne, map_one]⟩, rfl⟩
  have hprod_eq : Matrix.scalar (Fin n) μ * (1 - μ⁻¹ • MC) = Matrix.scalar (Fin n) μ - MC := by
    ext i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hμ_ne, one_mul]
    by_cases hij : i = j <;> simp [hij]
  exact ((Matrix.scalar (Fin n) μ - MC).isUnit_iff_isUnit_det.mp
    (hprod_eq ▸ hus.mul hu1)).ne_zero heval

private lemma norm_multiset_prod_one_add_sub_one_le (R : Multiset ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hR : ∀ z ∈ R, ‖z‖ ≤ r) : ‖(R.map (1 + ·)).prod - 1‖ ≤ (r + 1) ^ R.card - 1 := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have ha : ‖a‖ ≤ r := hR a (Multiset.mem_cons_self a S)
    have ihS := ih fun z hz ↦ hR z (Multiset.mem_cons_of_mem hz)
    have h1a : ‖1 + a‖ ≤ 1 + r := by
      have := norm_add_le (1 : ℂ) a; simp only [norm_one] at this; linarith
    calc ‖(1 + a) * (S.map (1 + ·)).prod - 1‖
        = ‖(1 + a) * ((S.map (1 + ·)).prod - 1) + a‖ := by ring_nf
      _ ≤ ‖1 + a‖ * ‖(S.map (1 + ·)).prod - 1‖ + ‖a‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ (1 + r) * ((r + 1) ^ S.card - 1) + r :=
          add_le_add (mul_le_mul h1a ihS (norm_nonneg _) (by linarith)) ha
      _ = (r + 1) ^ (S.card + 1) - 1 := by rw [pow_succ]; ring

private lemma abs_det_one_add_sub_one_le_l2OpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |(1 + M).det - 1| ≤ (‖M‖ + 1) ^ n - 1 := by
  set MC : Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofRealHom
  have hdet_cast : (((1 + M).det : ℝ) : ℂ) = (1 + MC).det := by
    change Complex.ofRealHom (1 + M).det = (1 + MC).det
    rw [RingHom.map_det, map_add, map_one, RingHom.mapMatrix_apply]
  let R : Multiset ℂ := MC.charpoly.roots
  have hcard : R.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have heval1 : MC.charpoly.eval (-1) = (-1 : ℂ) ^ n * (1 + MC).det := by
    rw [Matrix.eval_charpoly]
    have hneg : Matrix.scalar (Fin n) (-1 : ℂ) - MC = -(1 + MC) := by
      ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
    rw [hneg, Matrix.det_neg, Fintype.card_fin]
  have heval2 : MC.charpoly.eval (-1) = (-1 : ℂ) ^ n * (R.map (1 + ·)).prod := by
    rw [(IsAlgClosed.splits MC.charpoly).eval_eq_prod_roots_of_monic MC.charpoly_monic (-1)]
    rw [show R.map (-1 - ·) = R.map (fun z : ℂ ↦ (-1 : ℂ) * (1 + z)) from
      Multiset.map_congr rfl fun z _ ↦ by ring, Multiset.prod_map_mul]
    simp only [Multiset.map_const', Multiset.prod_replicate, hcard]
  have hdet_prod : (1 + MC).det = (R.map (1 + ·)).prod :=
    mul_left_cancel₀ (pow_ne_zero n (by norm_num)) (heval1.symm.trans heval2)
  have hnorm_eq : |(1 + M).det - 1| = ‖(R.map (1 + ·)).prod - 1‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_one,
      hdet_cast, hdet_prod]
  rw [hnorm_eq]
  simpa only [hcard] using norm_multiset_prod_one_add_sub_one_le R (norm_nonneg M) fun z hz ↦
    (norm_root_charpoly_le_l2OpNorm MC hz).trans (l2OpNorm_map_ofReal_le M)

/-- Ipsen–Rehman Euclidean operator-norm determinant perturbation bound: for nonsingular
`A : Matrix (Fin n) (Fin n) ℝ` and any perturbation `E`,
`|(A + E).det - A.det| ≤ ((‖A⁻¹‖ * ‖E‖ + 1) ^ n - 1) * |A.det|`. -/
theorem abs_det_add_sub_det_le_l2OpNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    |(A + E).det - A.det| ≤ ((‖A⁻¹‖ * ‖E‖ + 1) ^ n - 1) * |A.det| := by
  set M : Matrix (Fin n) (Fin n) ℝ := A⁻¹ * E
  have hfac : A * (1 + M) = A + E := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mul]
  rw [show (A + E).det - A.det = ((1 + M).det - 1) * A.det by rw [← hfac, Matrix.det_mul]; ring,
    abs_mul]
  refine mul_le_mul_of_nonneg_right ((abs_det_one_add_sub_one_le_l2OpNorm M).trans ?_)
    (abs_nonneg A.det)
  exact sub_le_sub_right (pow_le_pow_left₀ (add_nonneg (norm_nonneg M) zero_le_one)
    (by linarith [Matrix.l2_opNorm_mul A⁻¹ E]) n) 1

/-- Linearized Ipsen–Rehman determinant perturbation bound when `n * (‖A⁻¹‖ * ‖E‖) ≤ 1 / 2`. -/
theorem abs_det_add_sub_det_le_mul_l2OpNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (E : Matrix (Fin n) (Fin n) ℝ)
    (hsmall : (n : ℝ) * (‖A⁻¹‖ * ‖E‖) ≤ 1 / 2) :
    |(A + E).det - A.det| ≤ 2 * (n : ℝ) * ‖A⁻¹‖ * ‖E‖ * |A.det| := by
  set x : ℝ := ‖A⁻¹‖ * ‖E‖
  have hx_nn : 0 ≤ x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpow : (x + 1) ^ n - 1 ≤ 2 * (n : ℝ) * x := by
    rw [add_comm x 1]
    exact ((FloatingPoint.one_add_pow_sub_one_le_gammaConst n hx_nn (by linarith)).trans
      (FloatingPoint.gammaConst_le_two_mul n hx_nn hsmall)).trans_eq (by ring)
  exact (abs_det_add_sub_det_le_l2OpNorm hA E).trans
    ((mul_le_mul_of_nonneg_right hpow (abs_nonneg A.det)).trans_eq (by simp [x, mul_assoc]))

private lemma l2OpNorm_one_fin_two : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp

/-- Sharpness witness on `Fin 2`: a nonsingular matrix `A` and nonzero perturbation `E` attaining
exact equality in `Matrix.abs_det_add_sub_det_le_l2OpNorm`. -/
theorem exists_ipsenRehman_equality_fin_two :
    ∃ A E : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A ∧ E ≠ 0 ∧
      |(A + E).det - A.det| = ((‖A⁻¹‖ * ‖E‖ + 1) ^ 2 - 1) * |A.det| := by
  refine ⟨1, (1 / 4 : ℝ) • 1, isUnit_one, fun h0 ↦ ?_, ?_⟩
  · have h00 : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = 0 := by rw [h0]; rfl
    norm_num at h00
  · have hE_norm : ‖(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 / 4 := by
      rw [norm_smul, l2OpNorm_one_fin_two, Real.norm_eq_abs]; norm_num
    have hAE : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 4 : ℝ) • 1 = (5 / 4 : ℝ) • 1 := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [inv_one, l2OpNorm_one_fin_two, hE_norm, hAE, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin]
    norm_num

/-- Strictness witness on `Fin 2`: a nonsingular matrix `A` and nonzero strictly upper-triangular
perturbation `E` for which `Matrix.abs_det_add_sub_det_le_l2OpNorm` is strict. -/
theorem exists_strict_ipsenRehman_fin_two :
    ∃ A E : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A ∧ E ≠ 0 ∧
      |(A + E).det - A.det| < ((‖A⁻¹‖ * ‖E‖ + 1) ^ 2 - 1) * |A.det| := by
  let E : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 4 : ℝ) else 0
  refine ⟨1, E, isUnit_one, fun h0 ↦ ?_, ?_⟩
  · have h01 : E 0 1 = 0 := by rw [h0]; rfl
    simp [E] at h01
  · have hE_pos : (1 / 4 : ℝ) ≤ ‖E‖ := by
      have hle := Matrix.norm_apply_le_l2_opNorm E 0 1
      simp only [E, Matrix.of_apply, and_self, ↓reduceIte, Real.norm_eq_abs] at hle
      norm_num at hle; exact hle
    have hdetAE : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + E).det = 1 := by
      rw [Matrix.det_fin_two]; simp [E]
    rw [hdetAE, Matrix.det_one, sub_self, abs_zero, inv_one, l2OpNorm_one_fin_two, one_mul,
      abs_one, mul_one]
    nlinarith

end IpsenRehman

end Matrix

/-! ### 4. Floating-point GEPP LU factorization and determinant error bound -/

namespace FloatingPoint

section GEPPLUDet

open scoped Matrix.Norms.L2Operator
open PaperLib.FloatingPoint (flDiv flDiv_def)

/-- Recursive rounding-error schedule for `n × n` Gaussian elimination with partial pivoting. -/
inductive LURoundSchedule : ℕ → Type
  /-- Empty rounding schedule on dimension `0`. -/
  | nil : LURoundSchedule 0
  /-- Elimination stage of order `n + 1` with multiplier division, Schur multiplication, and Schur
  subtraction rounding errors followed by recursive schedule `rest`. -/
  | step {n : ℕ} (div : Fin n → ℝ) (mul sub : Fin n → Fin n → ℝ)
      (rest : LURoundSchedule n) : LURoundSchedule (n + 1)

namespace LURoundSchedule

/-- Zero rounding schedule (exact arithmetic) of order `n`. -/
def zero : ∀ n : ℕ, LURoundSchedule n
  | 0 => .nil
  | n + 1 => .step 0 0 0 (zero n)

/-- Canonical `Zero` instance on `LURoundSchedule n`. -/
instance instZero (n : ℕ) : Zero (LURoundSchedule n) := ⟨zero n⟩

@[simp] theorem zero_nil : (0 : LURoundSchedule 0) = .nil := by rfl

@[simp] theorem zero_step (n : ℕ) : (0 : LURoundSchedule (n + 1)) = .step 0 0 0 0 := by rfl

/-- Uniform rounding schedule assigning perturbation `δ` to every operation. -/
def uniform (δ : ℝ) : ∀ n : ℕ, LURoundSchedule n
  | 0 => .nil
  | n + 1 => .step (fun _ ↦ δ) (fun _ _ ↦ δ) (fun _ _ ↦ δ) (uniform δ n)

/-- Predicate stating that every rounding perturbation in `sched` has magnitude at most `u`. -/
def BoundedBy : ∀ {n : ℕ}, LURoundSchedule n → ℝ → Prop
  | 0, .nil, _ => True
  | _, .step d m s rest, u =>
      (∀ i, |d i| ≤ u) ∧ (∀ i j, |m i j| ≤ u) ∧ (∀ i j, |s i j| ≤ u) ∧ rest.BoundedBy u

@[simp, grind =] theorem boundedBy_nil (u : ℝ) : (.nil : LURoundSchedule 0).BoundedBy u ↔ True := by
  rfl

theorem boundedBy_step {n : ℕ} (d : Fin n → ℝ) (m s : Fin n → Fin n → ℝ)
    (rest : LURoundSchedule n) (u : ℝ) :
    (step d m s rest).BoundedBy u ↔
      (∀ i, |d i| ≤ u) ∧ (∀ i j, |m i j| ≤ u) ∧ (∀ i j, |s i j| ≤ u) ∧ rest.BoundedBy u := by
  rfl

/-- The zero schedule satisfies `BoundedBy u` whenever `0 ≤ u`. -/
theorem boundedBy_zero {n : ℕ} {u : ℝ} (hu : 0 ≤ u) : (0 : LURoundSchedule n).BoundedBy u := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ⟨fun _ ↦ by simpa using hu, fun _ _ ↦ by simpa using hu,
      fun _ _ ↦ by simpa using hu, ih⟩

/-- `uniform δ n` satisfies `BoundedBy u` whenever `|δ| ≤ u`. -/
theorem boundedBy_uniform {n : ℕ} {δ u : ℝ} (hδ : |δ| ≤ u) : (uniform δ n).BoundedBy u := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ⟨fun _ ↦ hδ, fun _ _ ↦ hδ, fun _ _ ↦ hδ, ih⟩

end LURoundSchedule

/-- Left-to-right floating-point product of `x : Fin n → ℝ` with multiplication rounding errors
`δ : Fin n → ℝ` (for `n ≤ 1`, no floating-point multiplications are performed). -/
def flProd : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 1
  | 1, x, _ => x 0
  | _ + 2, x, δ => flMul (flProd (Fin.init x) (Fin.init δ)) (x (Fin.last _)) (δ (Fin.last _))

@[simp, grind =] theorem flProd_zero (x δ : Fin 0 → ℝ) : flProd x δ = 1 := by rfl

@[simp, grind =] theorem flProd_one (x δ : Fin 1 → ℝ) : flProd x δ = x 0 := by rfl

@[simp, grind =] theorem flProd_succ_succ {n : ℕ} (x δ : Fin (n + 2) → ℝ) :
    flProd x δ = flMul (flProd (Fin.init x) (Fin.init δ)) (x (Fin.last _)) (δ (Fin.last _)) := by
  rfl

@[simp, grind =] theorem flProd_zero_pert : ∀ {n : ℕ} (x : Fin n → ℝ), flProd x 0 = ∏ i : Fin n, x i
  | 0, _ => by simp
  | 1, x => by simp
  | n + 2, x => by
    rw [flProd_succ_succ, flMul_def, Fin.prod_univ_castSucc]
    have hinit : Fin.init (0 : Fin (n + 2) → ℝ) = 0 := by ext i; rfl
    rw [hinit, flProd_zero_pert (Fin.init x)]; simp [Fin.init]

/-- Relative perturbation bound for `flProd`: when `0 ≤ u`, `n * u < 1`, and `|δ i| ≤ u`,
`flProd x δ = (∏ i, x i) * (1 + θ)` for some `|θ| ≤ gammaConst n u`. -/
theorem exists_theta_flProd {n : ℕ} (x δ : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u) (hnu : (n : ℝ) * u < 1) :
    ∃ θ : ℝ, |θ| ≤ gammaConst n u ∧ flProd x δ = (∏ i : Fin n, x i) * (1 + θ) := by
  suffices hpow : ∃ θ : ℝ, |θ| ≤ (1 + u) ^ (n - 1) - 1 ∧
      flProd x δ = (∏ i : Fin n, x i) * (1 + θ) by
    obtain ⟨θ, hθ, heq⟩ := hpow
    have hmn : ((n - 1 : ℕ) : ℝ) * u < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hu) hnu
    exact ⟨θ, hθ.trans ((one_add_pow_sub_one_le_gammaConst (n - 1) hu hmn).trans
      (gammaConst_mono_left (Nat.sub_le n 1) hu hnu)), heq⟩
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    cases m with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ k =>
      have hk_lt : ((k + 1 : ℕ) : ℝ) * u < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hu) hnu
      obtain ⟨θ', hθ', heq'⟩ := ih (Fin.init x) (Fin.init δ) (fun i ↦ hδ i.castSucc) hk_lt
      refine ⟨(1 + θ') * (1 + δ (Fin.last (k + 1))) - 1,
        abs_mul_one_add_pow_le k hu hθ' (hδ (Fin.last (k + 1))), ?_⟩
      rw [flProd_succ_succ, flMul_def, heq', Fin.prod_univ_castSucc (n := k + 1)]
      simp only [Fin.init]; ring

private noncomputable def maxPivotRow : ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → Fin (n + 1)
  | 0, _ => 0
  | _ + 1, v =>
      let r' := maxPivotRow (fun i ↦ v i.succ)
      if |v r'.succ| ≤ |v 0| then 0 else r'.succ

private lemma abs_le_maxPivotRow : ∀ {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
    |v i| ≤ |v (maxPivotRow v)|
  | 0, v, i => by rw [Fin.eq_zero i]; exact le_rfl
  | m + 1, v, i => by
      simp only [maxPivotRow]; split_ifs with h0
      · exact Fin.cases le_rfl
          (fun j ↦ (abs_le_maxPivotRow (fun k : Fin (m + 1) ↦ v k.succ) j).trans h0) i
      · exact Fin.cases (le_of_not_ge h0)
          (fun j ↦ abs_le_maxPivotRow (fun k : Fin (m + 1) ↦ v k.succ) j) i

private def liftPermZero {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv i := by cases i using Fin.cases with | zero => rfl | succ i => simp
  right_inv i := by cases i using Fin.cases with | zero => rfl | succ i => simp

@[simp] private lemma liftPermZero_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : liftPermZero σ 0 = 0 :=
  rfl

@[simp] private lemma liftPermZero_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPermZero σ i.succ = (σ i).succ := rfl

private def borderUnitL {n : ℕ} (c : Fin n → ℝ) (L' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases (c i') (fun j' ↦ L' i' j') j) i

@[simp] private lemma borderUnitL_zero_zero {n : ℕ} (c : Fin n → ℝ)
    (L' : Matrix (Fin n) (Fin n) ℝ) : borderUnitL c L' 0 0 = 1 := rfl

@[simp] private lemma borderUnitL_zero_succ {n : ℕ} (c : Fin n → ℝ)
    (L' : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : borderUnitL c L' 0 j.succ = 0 := rfl

@[simp] private lemma borderUnitL_succ_zero {n : ℕ} (c : Fin n → ℝ)
    (L' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : borderUnitL c L' i.succ 0 = c i := rfl

@[simp] private lemma borderUnitL_succ_succ {n : ℕ} (c : Fin n → ℝ)
    (L' : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : borderUnitL c L' i.succ j.succ = L' i j := rfl

private def borderUpperU {n : ℕ} (r : Fin (n + 1) → ℝ) (U' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (r j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U' i' j') j) i

@[simp] private lemma borderUpperU_zero {n : ℕ} (r : Fin (n + 1) → ℝ)
    (U' : Matrix (Fin n) (Fin n) ℝ) (j : Fin (n + 1)) : borderUpperU r U' 0 j = r j := rfl

@[simp] private lemma borderUpperU_succ_zero {n : ℕ} (r : Fin (n + 1) → ℝ)
    (U' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : borderUpperU r U' i.succ 0 = 0 := rfl

@[simp] private lemma borderUpperU_succ_succ {n : ℕ} (r : Fin (n + 1) → ℝ)
    (U' : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : borderUpperU r U' i.succ j.succ = U' i j := rfl

private lemma isUnitLowerTriangular_borderUnitL {n : ℕ} (c : Fin n → ℝ)
    {L' : Matrix (Fin n) (Fin n) ℝ} (hL' : L'.IsUnitLowerTriangular) :
    (borderUnitL c L').IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def] at hL' ⊢
  refine ⟨fun i j hij ↦ ?_, fun i ↦ Fin.cases rfl (fun i' ↦ hL'.2 i') i⟩
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with | zero => exact (lt_irrefl _ hij).elim | succ _ => rfl
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j' => exact hL'.1 (Fin.succ_lt_succ_iff.mp hij)

private lemma isUpperTriangular_borderUpperU {n : ℕ} (r : Fin (n + 1) → ℝ)
    {U' : Matrix (Fin n) (Fin n) ℝ} (hU' : U'.IsUpperTriangular) :
    (borderUpperU r U').IsUpperTriangular := fun i j hij ↦ by
  cases i using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hij).elim
  | succ i' =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j' => exact hU' (Fin.succ_lt_succ_iff.mp hij)

/-- Floating-point Gaussian elimination with partial pivoting (GEPP), returning `(σ, Lhat, Uhat)`
with `Lhat` unit lower triangular, `Uhat` upper triangular, and row-permuted factor
`Lhat.submatrix σ.symm id * Uhat ≈ A`. -/
noncomputable def flLUPivot : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → LURoundSchedule n →
    Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ
  | 0, _, .nil => (1, 1, 0)
  | _ + 1, A, .step d_div d_mul d_sub rest =>
      let r := maxPivotRow (fun i ↦ A i 0)
      let τ : Equiv.Perm (Fin (_ + 1)) := Equiv.swap 0 r
      let A₁ := A.submatrix τ id
      let m_vec : Fin _ → ℝ :=
        if A₁ 0 0 = 0 then 0 else fun i' ↦ flDiv (A₁ i'.succ 0) (A₁ 0 0) (d_div i')
      let S : Matrix (Fin _) (Fin _) ℝ :=
        if A₁ 0 0 = 0 then A₁.submatrix Fin.succ Fin.succ
        else Matrix.of fun i' j' ↦
          flSub (A₁ i'.succ j'.succ) (flMul (m_vec i') (A₁ 0 j'.succ) (d_mul i' j'))
            (d_sub i' j')
      let res := flLUPivot S rest
      (τ * liftPermZero res.1, borderUnitL (fun i' ↦ m_vec (res.1 i')) res.2.1,
        borderUpperU (A₁ 0) res.2.2)

/-- Floating-point determinant evaluation via GEPP LU factorization: `sign(σ)` times the
floating-point product of the diagonal entries of `Uhat`. -/
noncomputable def flDetLU {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (sched : LURoundSchedule n)
    (δ_det : Fin n → ℝ) : ℝ :=
  let res := flLUPivot A sched
  (Equiv.Perm.sign res.1 : ℝ) * flProd (fun i ↦ res.2.2 i i) δ_det

/-- Definitional expansion of `FloatingPoint.flDetLU`. -/
theorem flDetLU_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (sched : LURoundSchedule n)
    (δ_det : Fin n → ℝ) :
    flDetLU A sched δ_det =
      (Equiv.Perm.sign (flLUPivot A sched).1 : ℝ) *
        flProd (fun i ↦ (flLUPivot A sched).2.2 i i) δ_det := by rfl

/-- The factor `Lhat` produced by `flLUPivot` is unit lower triangular. -/
theorem flLUPivot_isUnitLowerTriangular :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (sched : LURoundSchedule n),
      (flLUPivot A sched).2.1.IsUnitLowerTriangular
  | 0, _, .nil => Matrix.isUnitLowerTriangular_one
  | _ + 1, _, .step _ _ _ rest =>
      isUnitLowerTriangular_borderUnitL _ (flLUPivot_isUnitLowerTriangular _ rest)

/-- The factor `Uhat` produced by `flLUPivot` is upper triangular. -/
theorem flLUPivot_isUpperTriangular :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (sched : LURoundSchedule n),
      (flLUPivot A sched).2.2.IsUpperTriangular
  | 0, _, .nil => Matrix.blockTriangular_zero
  | _ + 1, _, .step _ _ _ rest =>
      isUpperTriangular_borderUpperU _ (flLUPivot_isUpperTriangular _ rest)

/-- Exact determinant formula `(Ltilde * Uhat).det = sign(σ) * Uhat.det` for `flLUPivot`. -/
theorem flLUPivot_det_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (sched : LURoundSchedule n) :
    let res := flLUPivot A sched
    (res.2.1.submatrix res.1.symm id * res.2.2).det =
      (Equiv.Perm.sign res.1 : ℝ) * res.2.2.det := by
  dsimp only
  rw [Matrix.det_mul, Matrix.det_permute,
    Matrix.det_of_isUnitLowerTriangular (flLUPivot_isUnitLowerTriangular A sched), mul_one]
  have hsign : Equiv.Perm.sign (flLUPivot A sched).1.symm =
      Equiv.Perm.sign (flLUPivot A sched).1 := by
    change Equiv.Perm.sign (flLUPivot A sched).1⁻¹ = _; rw [map_inv, Int.units_inv_eq_self]
  rw [hsign]

private lemma entryAbs_mul_entryAbs_nonneg {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : 0 ≤ (Matrix.entryAbs L * Matrix.entryAbs U) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Matrix.entryAbs_nonneg _ _ _) (Matrix.entryAbs_nonneg _ _ _)

private lemma pivot_div_abs_le {x y m_val δ u : ℝ} {m : ℕ} (hm_pos : 1 ≤ m) (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u < 1) (hδ : |δ| ≤ u) (hm_eq : m_val * y = x * (1 + δ)) :
    |x - m_val * y| ≤ gammaConst m u * (|m_val| * |y|) := by
  have hu_lt : u < 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    nlinarith
  have h1d : 0 < 1 + δ := by linarith [neg_abs_le δ]
  have hid : x - m_val * y = -(m_val * y * δ) / (1 + δ) := by
    have : 1 + δ ≠ 0 := h1d.ne'; rw [hm_eq]; field_simp; ring
  rw [hid, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos h1d]
  have h1 : (|m_val| * |y| * |δ|) / (1 + δ) ≤ gammaConst 1 u * (|m_val| * |y|) := by
    rw [gammaConst_def]; simp only [Nat.cast_one, one_mul]
    have hdiv : (|m_val| * |y| * |δ|) / (1 + δ) ≤ (|m_val| * |y| * u) / (1 - u) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hδ (by positivity))
        (by linarith) (by linarith [neg_abs_le δ])
    exact hdiv.trans_eq (by ring)
  exact h1.trans (mul_le_mul_of_nonneg_right (gammaConst_mono_left hm_pos hu hmu) (by positivity))

private lemma schur_step_abs_le {a b c C δ₁ δ₂ E' u : ℝ} {m : ℕ} (hm_pos : 1 ≤ m) (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u < 1) (hc : |c| ≤ C) (hE' : |E'| ≤ gammaConst (m - 1) u * C)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hS : (a - b * (1 + δ₁)) * (1 + δ₂) - c = E') :
    |a - (b + c)| ≤ gammaConst m u * (|b| + C) := by
  have hu_lt : u < 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    nlinarith
  have h1δ₂ : 0 < 1 + δ₂ := by linarith [neg_abs_le δ₂]
  have hid : a - (b + c) = b * δ₁ + (-c * δ₂ + E') / (1 + δ₂) := by
    have : 1 + δ₂ ≠ 0 := h1δ₂.ne'; rw [← hS]; field_simp; ring
  have hC_nn : 0 ≤ C := (abs_nonneg c).trans hc
  have hgm1_nn : 0 ≤ gammaConst (m - 1) u := gammaConst_nonneg (m - 1) hu
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) hu) hmu)
  have ht1 : |b * δ₁| ≤ gammaConst m u * |b| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hδ₁.trans (le_gammaConst hm_pos hu hmu)) le_rfl (abs_nonneg b)
      (gammaConst_nonneg m hu hmu)
  have hnum : |-c * δ₂ + E'| ≤ (gammaConst (m - 1) u + u) * C := by
    have hcδ : |-c * δ₂| ≤ u * C := by
      rw [abs_mul, abs_neg, mul_comm]; exact mul_le_mul hδ₂ hc (abs_nonneg c) hu
    linarith [abs_add_le (-c * δ₂) E']
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  have hsucc := hm_sub ▸ gammaConst_add_div_one_sub_le_succ (m - 1) hu (hm_sub.symm ▸ hmu)
  have ht2 : |(-c * δ₂ + E') / (1 + δ₂)| ≤ gammaConst m u * C := by
    rw [abs_div, abs_of_pos h1δ₂]
    have hdiv : |-c * δ₂ + E'| / (1 + δ₂) ≤ ((gammaConst (m - 1) u + u) / (1 - u)) * C := by
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) hnum (by linarith) (by linarith [neg_abs_le δ₂])
    exact hdiv.trans (mul_le_mul_of_nonneg_right hsucc hC_nn)
  rw [hid]
  exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

private theorem flLUPivot_submatrix_backward_pred :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (sched : LURoundSchedule n) {u : ℝ},
      0 ≤ u → (n : ℝ) * u < 1 → sched.BoundedBy u →
      let res := flLUPivot A sched
      ∀ i j : Fin n,
        |(A.submatrix res.1 id - res.2.1 * res.2.2) i j| ≤
          gammaConst (n - 1) u * (Matrix.entryAbs res.2.1 * Matrix.entryAbs res.2.2) i j
  | 0, _, .nil, _, _, _, _, i, _ => i.elim0
  | m + 1, A, .step d_div d_mul d_sub rest, u, hu, hnu, hsched, i, j => by
      rcases hsched with ⟨hd, hm, hs, hrest⟩
      simp only [flLUPivot, Nat.add_sub_cancel]
      set τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 (maxPivotRow (fun k ↦ A k 0))
      set A₁ := A.submatrix τ id
      set m_vec : Fin m → ℝ :=
        if A₁ 0 0 = 0 then 0 else fun i' ↦ flDiv (A₁ i'.succ 0) (A₁ 0 0) (d_div i')
      set S : Matrix (Fin m) (Fin m) ℝ :=
        if A₁ 0 0 = 0 then A₁.submatrix Fin.succ Fin.succ
        else Matrix.of fun i' j' ↦
          flSub (A₁ i'.succ j'.succ) (flMul (m_vec i') (A₁ 0 j'.succ) (d_mul i' j'))
            (d_sub i' j')
      set res' := flLUPivot S rest
      have hmu : (m : ℝ) * u < 1 := lt_of_le_of_lt (by push_cast; linarith) hnu
      cases i using Fin.cases with
      | zero =>
          have h0 : (A.submatrix (τ * liftPermZero res'.1) id -
              borderUnitL (fun i' ↦ m_vec (res'.1 i')) res'.2.1 *
                borderUpperU (A₁ 0) res'.2.2) 0 j = 0 := by
            simp [Matrix.mul_apply, Fin.sum_univ_succ, A₁]
          rw [h0, abs_zero]
          exact mul_nonneg (gammaConst_nonneg m hu hmu) (entryAbs_mul_entryAbs_nonneg _ _ 0 j)
      | succ i' =>
          set p : Fin m := res'.1 i'
          cases j using Fin.cases with
          | zero =>
              have hsub : (A.submatrix (τ * liftPermZero res'.1) id -
                  borderUnitL (fun k ↦ m_vec (res'.1 k)) res'.2.1 *
                    borderUpperU (A₁ 0) res'.2.2) i'.succ 0 = A₁ p.succ 0 - m_vec p * A₁ 0 0 := by
                simp [Matrix.mul_apply, Fin.sum_univ_succ, A₁, p]
              have habs : (Matrix.entryAbs (borderUnitL (fun k ↦ m_vec (res'.1 k)) res'.2.1) *
                  Matrix.entryAbs (borderUpperU (A₁ 0) res'.2.2)) i'.succ 0 =
                  |m_vec p| * |A₁ 0 0| := by
                simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.entryAbs_apply, p]
              rw [hsub, habs]
              by_cases hpiv : A₁ 0 0 = 0
              · have hmax := abs_le_maxPivotRow (fun k ↦ A k 0) (τ p.succ)
                have hr_eq : A (maxPivotRow (fun k ↦ A k 0)) 0 = A₁ 0 0 := by simp [A₁, τ]
                rw [hr_eq, hpiv, abs_zero] at hmax
                have hcol0 : A₁ p.succ 0 = 0 := abs_nonpos_iff.mp hmax
                simp [m_vec, hpiv, hcol0]
              · exact pivot_div_abs_le i'.pos hu hmu (hd p)
                  (by simp only [m_vec, hpiv, ↓reduceIte, flDiv_def]; field_simp)
          | succ j' =>
              have hsub : (A.submatrix (τ * liftPermZero res'.1) id -
                  borderUnitL (fun k ↦ m_vec (res'.1 k)) res'.2.1 *
                    borderUpperU (A₁ 0) res'.2.2) i'.succ j'.succ =
                  A₁ p.succ j'.succ - (m_vec p * A₁ 0 j'.succ + (res'.2.1 * res'.2.2) i' j') := by
                simp [Matrix.mul_apply, Fin.sum_univ_succ, A₁, p]
              have habs : (Matrix.entryAbs (borderUnitL (fun k ↦ m_vec (res'.1 k)) res'.2.1) *
                  Matrix.entryAbs (borderUpperU (A₁ 0) res'.2.2)) i'.succ j'.succ =
                  |m_vec p| * |A₁ 0 j'.succ| +
                    (Matrix.entryAbs res'.2.1 * Matrix.entryAbs res'.2.2) i' j' := by
                simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.entryAbs_apply, p]
              rw [hsub, habs]
              have ih_ij := flLUPivot_submatrix_backward_pred S rest hu hmu hrest i' j'
              change |S p j' - (res'.2.1 * res'.2.2) i' j'| ≤ _ at ih_ij
              have hc : |(res'.2.1 * res'.2.2) i' j'| ≤
                  (Matrix.entryAbs res'.2.1 * Matrix.entryAbs res'.2.2) i' j' := by
                simpa only [Matrix.entryAbs_apply] using
                  Matrix.entryAbs_mul_le res'.2.1 res'.2.2 i' j'
              by_cases hpiv : A₁ 0 0 = 0
              · have hm0 : m_vec p = 0 := by simp [m_vec, hpiv]
                have hS0 : S p j' = A₁ p.succ j'.succ := by simp [S, hpiv]
                rw [hm0, zero_mul, zero_add, abs_zero, zero_mul, zero_add, ← hS0]
                exact ih_ij.trans (mul_le_mul_of_nonneg_right
                  (gammaConst_mono_left (Nat.sub_le m 1) hu hmu)
                  (entryAbs_mul_entryAbs_nonneg _ _ i' j'))
              · have hS_eq : (A₁ p.succ j'.succ -
                    m_vec p * A₁ 0 j'.succ * (1 + d_mul p j')) * (1 + d_sub p j') -
                    (res'.2.1 * res'.2.2) i' j' = S p j' - (res'.2.1 * res'.2.2) i' j' := by
                  simp [S, hpiv, flSub_def, flMul_def, mul_assoc]
                simpa only [abs_mul] using schur_step_abs_le i'.pos hu hmu hc ih_ij (hm p j')
                  (hs p j') hS_eq

/-- Componentwise backward error and determinant identity for floating-point GEPP LU:
when `0 ≤ u`, `n * u < 1`, and `sched.BoundedBy u`, letting `(σ, Lhat, Uhat) := flLUPivot A sched`
and `Ltilde := Lhat.submatrix σ.symm id`, every entry satisfies
`|(A - Ltilde * Uhat) i j| ≤ gammaConst n u * (|Ltilde| * |Uhat|) i j` and
`(Ltilde * Uhat).det = sign(σ) * Uhat.det`. -/
theorem flLUPivot_backward_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (sched : LURoundSchedule n) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hsched : sched.BoundedBy u) :
    let res := flLUPivot A sched
    let Ltilde := res.2.1.submatrix res.1.symm id
    (∀ i j : Fin n,
      |(A - Ltilde * res.2.2) i j| ≤
        gammaConst n u * (Matrix.entryAbs Ltilde * Matrix.entryAbs res.2.2) i j) ∧
      (Ltilde * res.2.2).det = (Equiv.Perm.sign res.1 : ℝ) * res.2.2.det := by
  refine ⟨fun i j ↦ ?_, flLUPivot_det_mul A sched⟩
  set res := flLUPivot A sched
  set Ltilde := res.2.1.submatrix res.1.symm id
  have hlhs : (A - Ltilde * res.2.2) i j =
      (A.submatrix res.1 id - res.2.1 * res.2.2) (res.1.symm i) j := by
    simp [Ltilde, Matrix.mul_apply]
  have hrhs : (Matrix.entryAbs Ltilde * Matrix.entryAbs res.2.2) i j =
      (Matrix.entryAbs res.2.1 * Matrix.entryAbs res.2.2) (res.1.symm i) j := by
    simp [Ltilde, Matrix.mul_apply, Matrix.entryAbs_apply]
  rw [hlhs, hrhs]
  exact (flLUPivot_submatrix_backward_pred A sched hu hnu hsched (res.1.symm i) j).trans
    (mul_le_mul_of_nonneg_right (gammaConst_mono_left (Nat.sub_le n 1) hu hnu)
      (entryAbs_mul_entryAbs_nonneg _ _ _ j))

/-- Explicit dimension-dependent upper growth factor `2 * n^2 * 5^n + 1` for GEPP LU. -/
def luGrowthConst (n : ℕ) : ℝ := 2 * (n : ℝ) ^ 2 * 5 ^ n + 1

/-- Definitional expansion of `FloatingPoint.luGrowthConst`. -/
theorem luGrowthConst_def (n : ℕ) : luGrowthConst n = 2 * (n : ℝ) ^ 2 * 5 ^ n + 1 := by rfl

/-- `1 ≤ luGrowthConst n` for every dimension `n`. -/
theorem one_le_luGrowthConst (n : ℕ) : 1 ≤ luGrowthConst n := by
  rw [luGrowthConst_def]; linarith [show 0 ≤ 2 * (n : ℝ) ^ 2 * 5 ^ n by positivity]

/-- `0 < luGrowthConst n` for every dimension `n`. -/
theorem luGrowthConst_pos (n : ℕ) : 0 < luGrowthConst n :=
  zero_lt_one.trans_le (one_le_luGrowthConst n)

private lemma abs_flDiv_pivot_le {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {δ u : ℝ} (hu_half : u ≤ 1 / 2) (hδ : |δ| ≤ u)
    (hpiv : A (Equiv.swap 0 (maxPivotRow (fun k ↦ A k 0)) 0) 0 ≠ 0) (p : Fin m) :
    |flDiv (A (Equiv.swap 0 (maxPivotRow (fun k ↦ A k 0)) p.succ) 0)
      (A (Equiv.swap 0 (maxPivotRow (fun k ↦ A k 0)) 0) 0) δ| ≤ 3 / 2 := by
  rw [flDiv_def, abs_mul, abs_div]
  set r := maxPivotRow (fun k ↦ A k 0)
  have hdiv1 : |A (Equiv.swap 0 r p.succ) 0| / |A (Equiv.swap 0 r 0) 0| ≤ 1 :=
    (div_le_one (abs_pos.mpr hpiv)).mpr
      (by rw [Equiv.swap_apply_left 0 r]; exact abs_le_maxPivotRow (fun k ↦ A k 0) _)
  have h1d : |1 + δ| ≤ 3 / 2 := (abs_one_add_le hδ).trans (by linarith)
  exact (mul_le_mul hdiv1 h1d (abs_nonneg _) zero_le_one).trans (by norm_num)

private lemma flLUPivot_abs_L_le :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (sched : LURoundSchedule n) {u : ℝ},
      0 ≤ u → u ≤ 1 / 2 → sched.BoundedBy u →
      ∀ i j : Fin n, |(flLUPivot A sched).2.1 i j| ≤ 3 / 2
  | 0, _, .nil, _, _, _, _, i, _ => i.elim0
  | _ + 1, A, .step d_div _ _ rest, u, hu, hu_half, hsched, i, j => by
      rcases hsched with ⟨hd, _, _, hrest⟩
      simp only [flLUPivot]
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => simp only [borderUnitL_zero_zero, abs_one]; norm_num
          | succ _ => simp only [borderUnitL_zero_succ, abs_zero]; norm_num
      | succ i' =>
          cases j using Fin.cases with
          | zero =>
              simp only [borderUnitL_succ_zero]; split_ifs with hpiv
              · simp only [Pi.zero_apply, abs_zero]; norm_num
              · exact abs_flDiv_pivot_le A hu_half (hd _) hpiv _
          | succ j' => simpa using flLUPivot_abs_L_le _ rest hu hu_half hrest i' j'

private lemma schur_growth_abs_le {a m_val b d_m d_s u M : ℝ} (hM : 0 ≤ M) (hu_half : u ≤ 1 / 2)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hm_le : |m_val| ≤ 3 / 2) (hdm : |d_m| ≤ u) (hds : |d_s| ≤ u) :
    |flSub a (flMul m_val b d_m) d_s| ≤ 5 * M := by
  rw [flSub_def, flMul_def, abs_mul]
  have h1m : |1 + d_m| ≤ 3 / 2 := (abs_one_add_le hdm).trans (by linarith)
  have h1s : |1 + d_s| ≤ 3 / 2 := (abs_one_add_le hds).trans (by linarith)
  have hprod : |m_val * b * (1 + d_m)| ≤ 9 / 4 * M := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hm_le hb (abs_nonneg _) (by norm_num)) h1m (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hsub : |a - m_val * b * (1 + d_m)| ≤ 13 / 4 * M := by
    linarith [abs_sub a (m_val * b * (1 + d_m))]
  exact (mul_le_mul hsub h1s (abs_nonneg _) (by positivity)).trans (by linarith)

private lemma flLUPivot_abs_U_le :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (sched : LURoundSchedule n) {u M : ℝ},
      0 ≤ u → u ≤ 1 / 2 → sched.BoundedBy u → 0 ≤ M → (∀ i j, |A i j| ≤ M) →
      ∀ i j : Fin n, |(flLUPivot A sched).2.2 i j| ≤ 5 ^ n * M
  | 0, _, .nil, _, _, _, _, _, _, _, i, _ => i.elim0
  | m + 1, A, .step d_div d_mul d_sub rest, u, M, hu, hu_half, hsched, hM, hA, i, j => by
      rcases hsched with ⟨hd, hm, hs, hrest⟩
      simp only [flLUPivot]
      set τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 (maxPivotRow (fun k ↦ A k 0))
      set A₁ := A.submatrix τ id
      cases i using Fin.cases with
      | zero =>
          simp only [borderUpperU_zero]
          exact (show |A₁ 0 j| ≤ 1 * M by simpa [A₁] using hA (τ 0) j).trans
            (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)) hM)
      | succ i' =>
          cases j using Fin.cases with
          | zero => simp only [borderUpperU_succ_zero, abs_zero]; positivity
          | succ j' =>
              simp only [borderUpperU_succ_succ]
              set m_vec : Fin m → ℝ :=
                if A₁ 0 0 = 0 then 0 else fun k ↦ flDiv (A₁ k.succ 0) (A₁ 0 0) (d_div k)
              have hS (p q : Fin m) :
                  |(if A₁ 0 0 = 0 then A₁.submatrix Fin.succ Fin.succ
                    else Matrix.of fun p q ↦ flSub (A₁ p.succ q.succ)
                      (flMul (m_vec p) (A₁ 0 q.succ) (d_mul p q)) (d_sub p q)) p q| ≤ 5 * M := by
                by_cases hpiv : A₁ 0 0 = 0
                · simp only [hpiv, ↓reduceIte, Matrix.submatrix_apply, A₁, id_eq]
                  linarith [hA (τ p.succ) q.succ]
                · simp only [hpiv, ↓reduceIte, Matrix.of_apply, m_vec]
                  exact schur_growth_abs_le hM hu_half (hA (τ p.succ) _) (hA (τ 0) _)
                    (abs_flDiv_pivot_le A hu_half (hd p) hpiv p) (hm p q) (hs p q)
              refine (flLUPivot_abs_U_le _ rest hu hu_half hrest (by positivity) hS
                i' j').trans_eq ?_
              rw [pow_succ]; ring

private lemma l2OpNorm_le_card_mul_of_abs_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ i j, |B i j| ≤ C) : ‖B‖ ≤ (n : ℝ) * C := by
  set T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine T.opNorm_le_bound (by positivity) fun x ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hrow (i : Fin n) : ‖(T x).ofLp i‖ ^ 2 ≤ (n : ℝ) * C ^ 2 * ‖x‖ ^ 2 := by
    change ‖∑ j : Fin n, B i j * x.ofLp j‖ ^ 2 ≤ _; rw [Real.norm_eq_abs]
    have habs : |∑ j, B i j * x.ofLp j| ≤ ∑ j, |B i j| * |x.ofLp j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (|B i ·|) (|x.ofLp ·|)
    have hB2 : ∑ j : Fin n, |B i j| ^ 2 ≤ (n : ℝ) * C ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2).trans_eq (by simp)
    have hx2 : ∑ j : Fin n, |x.ofLp j| ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs]
    rw [hx2] at hcs
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right hB2 (sq_nonneg ‖x‖)))
  exact (EuclideanSpace.norm_sq_eq (T x)).trans_le
    ((Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))

private lemma l2OpNorm_le_of_abs_le {n : ℕ} {E M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, |E i j| ≤ M i j) : ‖E‖ ≤ ‖M‖ := by
  set TE := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) E
  set TM := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine TE.opNorm_le_bound (norm_nonneg M) fun x ↦ ?_
  let xabs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ |x.ofLp j|)
  have hnx : ‖xabs‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [xabs, Real.norm_eq_abs]
  have hcoord (i : Fin n) : ‖(TE x).ofLp i‖ ^ 2 ≤ ‖(TM xabs).ofLp i‖ ^ 2 := by
    have h1 : |(TE x).ofLp i| ≤ (TM xabs).ofLp i := by
      change |∑ j : Fin n, E i j * x.ofLp j| ≤ ∑ j : Fin n, M i j * |x.ofLp j|
      exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (le_abs_self _)) 2
  have hsq : ‖TE x‖ ^ 2 ≤ ‖TM xabs‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans
    (hnx ▸ Matrix.l2_opNorm_mulVec M xabs)

/-- Euclidean operator-norm growth bound for floating-point GEPP LU when `0 ≤ u ≤ 1 / 2`:
`‖|Ltilde| * |Uhat|‖ ≤ luGrowthConst n * ‖A‖`. -/
theorem flLUPivot_l2OpNorm_entryAbs_mul_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (sched : LURoundSchedule n) {u : ℝ} (hu : 0 ≤ u) (hu_half : u ≤ 1 / 2)
    (hsched : sched.BoundedBy u) :
    let res := flLUPivot A sched
    let Ltilde := res.2.1.submatrix res.1.symm id
    ‖Matrix.entryAbs Ltilde * Matrix.entryAbs res.2.2‖ ≤ luGrowthConst n * ‖A‖ := by
  dsimp only
  set res := flLUPivot A sched
  set Ltilde := res.2.1.submatrix res.1.symm id
  have hA_ent (i j : Fin n) : |A i j| ≤ ‖A‖ := by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j
  have hU := flLUPivot_abs_U_le A sched hu hu_half hsched (norm_nonneg A) hA_ent
  have hent (i j : Fin n) :
      |(Matrix.entryAbs Ltilde * Matrix.entryAbs res.2.2) i j| ≤
        (n : ℝ) * (3 / 2) * 5 ^ n * ‖A‖ := by
    rw [abs_of_nonneg (entryAbs_mul_entryAbs_nonneg _ _ i j), Matrix.mul_apply]
    simp only [Matrix.entryAbs_apply]
    refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul
      (flLUPivot_abs_L_le A sched hu hu_half hsched (res.1.symm i) k) (hU k j)
      (abs_nonneg _) (by norm_num)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hA_nn : 0 ≤ ‖A‖ := norm_nonneg A
  refine (l2OpNorm_le_card_mul_of_abs_le (by positivity) hent).trans ?_
  rw [luGrowthConst_def]; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * 5 ^ n by positivity]

/-- Relative factor representation for `flDetLU`: when `0 ≤ u`, `n * u < 1`, and `|δ_det i| ≤ u`,
`flDetLU A sched δ_det = (Ltilde * Uhat).det * (1 + θ)` for some `|θ| ≤ gammaConst n u`. -/
theorem exists_theta_flDetLU {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (sched : LURoundSchedule n) (δ_det : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) (hδ : ∀ i, |δ_det i| ≤ u) :
    let res := flLUPivot A sched
    let Ltilde := res.2.1.submatrix res.1.symm id
    ∃ θ : ℝ, |θ| ≤ gammaConst n u ∧
      flDetLU A sched δ_det = (Ltilde * res.2.2).det * (1 + θ) := by
  dsimp only
  obtain ⟨θ, hθ, hprod⟩ := exists_theta_flProd (fun i ↦ (flLUPivot A sched).2.2 i i) δ_det hu hδ hnu
  refine ⟨θ, hθ, ?_⟩
  rw [flDetLU_def, hprod, flLUPivot_det_mul,
    Matrix.det_of_isUpperTriangular (flLUPivot_isUpperTriangular A sched)]
  ring

/-- In exact arithmetic (`sched = 0` and `δ_det = 0`), `flDetLU A 0 0` equals `A.det`. -/
@[simp, grind =] theorem flDetLU_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    flDetLU A 0 0 = A.det := by
  have hback := (flLUPivot_backward_le A 0 le_rfl (by simp)
    (LURoundSchedule.boundedBy_zero le_rfl)).1
  have hA_eq : A = (flLUPivot A 0).2.1.submatrix (flLUPivot A 0).1.symm id * (flLUPivot A 0).2.2 :=
    Matrix.ext fun i j ↦ sub_eq_zero.mp <| abs_nonpos_iff.mp <| by
      simpa only [gammaConst_zero_right, zero_mul, Matrix.sub_apply] using hback i j
  obtain ⟨θ, hθ, heq⟩ := exists_theta_flDetLU A 0 0 (u := 0) le_rfl (by simp) (by simp)
  have hθ0 : θ = 0 := abs_nonpos_iff.mp (by simpa using hθ)
  rw [heq, hθ0, add_zero, mul_one, ← hA_eq]

/-- Explicit smallness constant `2 * n^2 * luGrowthConst n + 1` for the forward LU determinant
bound. -/
def luDetSmallnessConst (n : ℕ) : ℝ := 2 * (n : ℝ) ^ 2 * luGrowthConst n + 1

/-- Definitional expansion of `FloatingPoint.luDetSmallnessConst`. -/
theorem luDetSmallnessConst_def (n : ℕ) :
    luDetSmallnessConst n = 2 * (n : ℝ) ^ 2 * luGrowthConst n + 1 := by rfl

/-- `1 ≤ luDetSmallnessConst n` for every dimension `n`. -/
theorem one_le_luDetSmallnessConst (n : ℕ) : 1 ≤ luDetSmallnessConst n := by
  rw [luDetSmallnessConst_def]; have := luGrowthConst_pos n
  linarith [show 0 ≤ 2 * (n : ℝ) ^ 2 * luGrowthConst n by positivity]

/-- Explicit error constant `4 * n^2 * luGrowthConst n + 4 * n + 1` for `flDetLU`. -/
def luDetConst (n : ℕ) : ℝ := 4 * (n : ℝ) ^ 2 * luGrowthConst n + 4 * (n : ℝ) + 1

/-- Definitional expansion of `FloatingPoint.luDetConst`. -/
theorem luDetConst_def (n : ℕ) :
    luDetConst n = 4 * (n : ℝ) ^ 2 * luGrowthConst n + 4 * (n : ℝ) + 1 := by rfl

/-- `1 ≤ luDetConst n` for every dimension `n`. -/
theorem one_le_luDetConst (n : ℕ) : 1 ≤ luDetConst n := by
  rw [luDetConst_def]; have := luGrowthConst_pos n
  linarith [show 0 ≤ 4 * (n : ℝ) ^ 2 * luGrowthConst n + 4 * (n : ℝ) by positivity]

/-- Forward Euclidean condition-number error bound for floating-point GEPP LU determinant
evaluation: if `A` is nonsingular and `luDetSmallnessConst n * A.l2CondNumber * u ≤ 1 / 2`, then
`|flDetLU A sched δ_det - A.det| ≤ luDetConst n * u * A.l2CondNumber * |A.det|`. -/
theorem abs_flDetLU_sub_det_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (sched : LURoundSchedule n) (δ_det : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hsched : sched.BoundedBy u) (hδ : ∀ i, |δ_det i| ≤ u)
    (hsmall : luDetSmallnessConst n * A.l2CondNumber * u ≤ 1 / 2) :
    |flDetLU A sched δ_det - A.det| ≤ luDetConst n * u * A.l2CondNumber * |A.det| := by
  by_cases hn0 : n = 0
  · subst hn0; cases sched with | nil =>
      rw [show flDetLU A .nil δ_det = 1 by simp [flDetLU_def, flLUPivot], Matrix.det_fin_zero,
        sub_self, abs_zero]
      have := one_le_luDetConst 0; have := A.l2CondNumber_nonneg; positivity
  · have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hcond1 : 1 ≤ A.l2CondNumber := Matrix.one_le_l2CondNumber hA
    have hcg1 : 1 ≤ luGrowthConst n := one_le_luGrowthConst n
    have hn_le_sm : (n : ℝ) ≤ luDetSmallnessConst n := by
      rw [luDetSmallnessConst_def]; nlinarith [show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith]
    have hnu_half : (n : ℝ) * u ≤ 1 / 2 := by
      have h1 : (n : ℝ) * 1 ≤ luDetSmallnessConst n * A.l2CondNumber :=
        mul_le_mul hn_le_sm hcond1 zero_le_one (by linarith)
      exact le_trans (by simpa [mul_one, mul_assoc] using mul_le_mul_of_nonneg_right h1 hu) hsmall
    have hu_half : u ≤ 1 / 2 := by nlinarith
    have hnu_lt : (n : ℝ) * u < 1 := by linarith
    set res := flLUPivot A sched
    set Ltilde := res.2.1.submatrix res.1.symm id
    set E : Matrix (Fin n) (Fin n) ℝ := Ltilde * res.2.2 - A
    have hback := (flLUPivot_backward_le A sched hu hnu_lt hsched).1
    have hgm_nn : 0 ≤ gammaConst n u := gammaConst_nonneg n hu hnu_lt
    have hgm_le : gammaConst n u ≤ 2 * (n : ℝ) * u :=
      (gammaConst_le_two_mul n hu hnu_half).trans_eq (by ring)
    have hE_ent (i j : Fin n) :
        |E i j| ≤ (gammaConst n u • (Matrix.entryAbs Ltilde * Matrix.entryAbs res.2.2)) i j := by
      rw [show E i j = -((A - Ltilde * res.2.2) i j) by simp [E], abs_neg]
      simpa [Matrix.smul_apply, smul_eq_mul] using hback i j
    have hE_norm : ‖E‖ ≤ 2 * (n : ℝ) * luGrowthConst n * u * ‖A‖ := by
      refine (l2OpNorm_le_of_abs_le hE_ent).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgm_nn]
      exact (mul_le_mul hgm_le (flLUPivot_l2OpNorm_entryAbs_mul_le A sched hu hu_half hsched)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hAinvE : ‖A⁻¹‖ * ‖E‖ ≤ 2 * (n : ℝ) * luGrowthConst n * A.l2CondNumber * u :=
      (mul_le_mul_of_nonneg_left hE_norm (norm_nonneg _)).trans_eq
        (by rw [Matrix.l2CondNumber_def]; ring)
    have hnAinvE_half : (n : ℝ) * (‖A⁻¹‖ * ‖E‖) ≤ 1 / 2 := by
      have hcoef : 2 * (n : ℝ) ^ 2 * luGrowthConst n ≤ luDetSmallnessConst n := by
        rw [luDetSmallnessConst_def]; linarith
      have hmul : (n : ℝ) * (‖A⁻¹‖ * ‖E‖) ≤
          2 * (n : ℝ) ^ 2 * luGrowthConst n * A.l2CondNumber * u :=
        (mul_le_mul_of_nonneg_left hAinvE (Nat.cast_nonneg n)).trans_eq (by ring)
      exact hmul.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef A.l2CondNumber_nonneg) hu).trans hsmall)
    have hdet_diff := add_sub_cancel A (Ltilde * res.2.2) ▸
      Matrix.abs_det_add_sub_det_le_mul_l2OpNorm hA E hnAinvE_half
    have hdet_cond : |(Ltilde * res.2.2).det - A.det| ≤
        4 * (n : ℝ) ^ 2 * luGrowthConst n * u * A.l2CondNumber * |A.det| := by
      have h2n : 2 * (n : ℝ) * ‖A⁻¹‖ * ‖E‖ ≤
          4 * (n : ℝ) ^ 2 * luGrowthConst n * u * A.l2CondNumber := by
        linarith [mul_le_mul_of_nonneg_left hAinvE (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)]
      exact hdet_diff.trans (mul_le_mul_of_nonneg_right h2n (abs_nonneg A.det))
    have hdet_le_two : |(Ltilde * res.2.2).det| ≤ 2 * |A.det| := by
      have h1 : 2 * (n : ℝ) * ‖A⁻¹‖ * ‖E‖ ≤ 1 := by linarith
      have hdiff1 : |(Ltilde * res.2.2).det - A.det| ≤ |A.det| :=
        hdet_diff.trans (by simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg A.det))
      linarith [abs_sub_abs_le_abs_sub (Ltilde * res.2.2).det A.det]
    obtain ⟨θ, hθ, hfl⟩ := exists_theta_flDetLU A sched δ_det hu hnu_lt hδ
    have hprod_err : |flDetLU A sched δ_det - (Ltilde * res.2.2).det| ≤
        4 * (n : ℝ) * u * A.l2CondNumber * |A.det| := by
      rw [show flDetLU A sched δ_det - (Ltilde * res.2.2).det = (Ltilde * res.2.2).det * θ by
        rw [hfl]; ring, abs_mul]
      have hbase : |(Ltilde * res.2.2).det| * |θ| ≤ 4 * (n : ℝ) * u * |A.det| :=
        (mul_le_mul hdet_le_two (hθ.trans hgm_le) (abs_nonneg θ) (by positivity)).trans_eq (by ring)
      have hcond_mul : 4 * (n : ℝ) * u * |A.det| ≤ 4 * (n : ℝ) * u * |A.det| * A.l2CondNumber := by
        simpa using mul_le_mul_of_nonneg_left hcond1
          (show 0 ≤ 4 * (n : ℝ) * u * |A.det| by positivity)
      exact (hbase.trans hcond_mul).trans_eq (by ring)
    calc |flDetLU A sched δ_det - A.det|
        ≤ |flDetLU A sched δ_det - (Ltilde * res.2.2).det| +
            |(Ltilde * res.2.2).det - A.det| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (flDetLU A sched δ_det - (Ltilde * res.2.2).det)
              ((Ltilde * res.2.2).det - A.det)
      _ ≤ luDetConst n * u * A.l2CondNumber * |A.det| := by
          rw [luDetConst_def]
          have := mul_nonneg (mul_nonneg hu A.l2CondNumber_nonneg) (abs_nonneg A.det)
          linarith [add_le_add hprod_err hdet_cond]

/-- Joint non-vacuity witness on `Fin 2`: a nonsingular matrix, positive unit roundoff `u > 0`,
and nonzero schedules satisfying every hypothesis of `abs_flDetLU_sub_det_le`. -/
theorem exists_flDetLU_bound_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) (sched : LURoundSchedule 2) (δ_det : Fin 2 → ℝ),
      IsUnit A ∧ 0 < u ∧ sched ≠ 0 ∧ δ_det ≠ 0 ∧
        sched.BoundedBy u ∧ (∀ i, |δ_det i| ≤ u) ∧
        luDetSmallnessConst 2 * A.l2CondNumber * u ≤ 1 / 2 ∧
        |flDetLU A sched δ_det - A.det| ≤ luDetConst 2 * u * A.l2CondNumber * |A.det| := by
  let u : ℝ := (4 * luDetSmallnessConst 2)⁻¹
  have hsm_pos : 0 < luDetSmallnessConst 2 := zero_lt_one.trans_le (one_le_luDetSmallnessConst 2)
  have hu_pos : 0 < u := by positivity
  have hsmall :
      luDetSmallnessConst 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ).l2CondNumber * u ≤ 1 / 2 := by
    rw [Matrix.l2CondNumber_one, mul_one]
    linarith [show luDetSmallnessConst 2 * u = 1 / 4 by simp only [u]; field_simp]
  refine ⟨1, u, LURoundSchedule.uniform u 2, fun _ ↦ u, isUnit_one, hu_pos, fun h0 ↦ ?_,
    fun h0 ↦ ?_, LURoundSchedule.boundedBy_uniform (abs_of_pos hu_pos).le,
    fun _ ↦ (abs_of_pos hu_pos).le, hsmall,
    abs_flDetLU_sub_det_le isUnit_one (LURoundSchedule.uniform u 2) (fun _ ↦ u) hu_pos.le
      (LURoundSchedule.boundedBy_uniform (abs_of_pos hu_pos).le)
      (fun _ ↦ (abs_of_pos hu_pos).le) hsmall⟩
  · linarith [(h0 ▸ LURoundSchedule.boundedBy_zero (n := 2) le_rfl).1 0, le_abs_self u]
  · have : (fun _ : Fin 2 ↦ u) 0 = 0 := by rw [h0]; rfl
    linarith

end GEPPLUDet

end FloatingPoint
