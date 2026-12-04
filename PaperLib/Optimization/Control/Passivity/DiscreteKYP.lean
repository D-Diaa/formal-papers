module

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.GStability
public import PaperLib.Optimization.Control.Controllability.OutputFeedback
public import PaperLib.Optimization.MonotoneOperator.KroneckerProduct
public import Mathlib.LinearAlgebra.Matrix.RowCol

import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Discrete-Time Positive-Real KYP Lemma and Kronecker Hilbert-Space Circle Criterion

Discrete-time Kalman–Yakubovich–Popov (KYP) positive-real storage theory for minimal Schur-stable
single-input single-output (SISO) realizations $(A, b, c)$ and the lifted discrete-time circle
criterion on arbitrary real Hilbert spaces `H` via Kronecker actions `A ⊗ Id_H`.

## Main declarations

- `PaperLib.Matrix.isCoprime_sisoNumerPoly_sisoDenomPoly`: coprimality of transfer numerator and
  denominator for controllable and observable real SISO triples.
- `PaperLib.Dynamics.discreteKYPStorage_le`: Kronecker quadratic storage dissipation inequality on
  arbitrary real inner product spaces `H`.
- `PaperLib.Dynamics.discretePositiveRealKYP_matrix`, `PaperLib.Dynamics.discretePositiveRealKYP`,
  `PaperLib.Dynamics.discretePositiveRealKYP_strict`: discrete-time positive-real KYP lemma
  (matrix equations, exact Kronecker dissipation identity, and strict Nyquist slack form).
- `PaperLib.Dynamics.discreteCircleCriterion_kronecker`: $H$-uniform $\ell^2$ summability,
  Lyapunov energy bound, and $w_k \to 0$ convergence for $[0, 1]$-sector feedback across all
  `n : ℕ`.
-/

public section

open Polynomial Complex
open scoped Matrix InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-- For a controllable and observable real SISO triple `(A, b, c)`, the transfer numerator
`Matrix.sisoNumerPoly A b c` and denominator `Matrix.sisoDenomPoly A` are coprime in `ℝ[X]`. -/
theorem isCoprime_sisoNumerPoly_sisoDenomPoly {n : Type*} [Fintype n] [DecidableEq n]
    {A : _root_.Matrix n n ℝ} {b c : n → ℝ}
    (hctrl : IsControllable A (replicateCol (Fin 1) b))
    (hobs : IsObservable A (replicateRow (Fin 1) c)) :
    IsCoprime (sisoNumerPoly A b c) (sisoDenomPoly A) := by
  rw [sisoDenomPoly_def]
  exact (isCoprime_charpoly_sisoNumerPoly_real hctrl hobs).symm

end PaperLib.Matrix

namespace PaperLib.Dynamics

/-! ### 1. Kronecker quadratic storage identity and dissipation inequality -/

section KroneckerStorage

private lemma kroneckerQuadForm_vecMulVec_eq_norm_sq {n H : Type*} [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : n → ℝ) (ξ : n → H) :
    MonotoneOperator.kroneckerQuadForm (Matrix.vecMulVec L L) ξ = ‖∑ i : n, L i • ξ i‖ ^ 2 := by
  rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.vecMulVec_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm (ξ j)]
  ring

private lemma kroneckerQuadForm_symm_dissipation_eq {n H : Type*} [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : Matrix n n ℝ} {b c : n → ℝ} {δ : ℝ} {P : Matrix n n ℝ} {L : n → ℝ} {W : ℝ}
    (hPsym : Pᵀ = P) (h1 : Aᵀ * P * A - P = -(Matrix.vecMulVec L L))
    (h2 : (Aᵀ * P) *ᵥ b = -c - W • L) (h3 : dotProduct b (P *ᵥ b) = 2 - 2 * δ - W ^ 2)
    (ξ : n → H) (w : H) :
    MonotoneOperator.kroneckerQuadForm P (MonotoneOperator.kroneckerAct A ξ + fun i ↦ b i • w) -
      MonotoneOperator.kroneckerQuadForm P ξ =
      -‖∑ i : n, L i • ξ i + W • w‖ ^ 2 + 2 * inner ℝ w (w - ∑ j : n, c j • ξ j) -
        2 * δ * ‖w‖ ^ 2 := by
  let bw : n → H := fun i ↦ b i • w
  rw [MonotoneOperator.kroneckerQuadForm_add_of_symm hPsym]
  have hterm1 : MonotoneOperator.kroneckerQuadForm P (MonotoneOperator.kroneckerAct A ξ) -
      MonotoneOperator.kroneckerQuadForm P ξ = -‖∑ i : n, L i • ξ i‖ ^ 2 := by
    rw [← MonotoneOperator.kroneckerQuadForm_transpose_mul_mul P A ξ,
      ← MonotoneOperator.kroneckerQuadForm_sub_matrix, h1,
      MonotoneOperator.kroneckerQuadForm_neg_matrix, kroneckerQuadForm_vecMulVec_eq_norm_sq]
  have hterm2 : ∑ i : n,
      inner ℝ (MonotoneOperator.kroneckerAct P (MonotoneOperator.kroneckerAct A ξ) i) (bw i) =
      -inner ℝ w (∑ j : n, c j • ξ j) - W * inner ℝ w (∑ j : n, L j • ξ j) := by
    rw [← MonotoneOperator.kroneckerAct_mul, MonotoneOperator.sum_inner_kroneckerAct_left,
      Matrix.transpose_mul, hPsym, inner_sum, inner_sum]
    have hstep : ∑ j : n, inner ℝ (ξ j) (MonotoneOperator.kroneckerAct (Aᵀ * P) bw j) =
        ∑ j : n, ((Aᵀ * P) *ᵥ b) j * inner ℝ w (ξ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MonotoneOperator.kroneckerAct_apply, inner_sum]
      simp only [bw, inner_smul_right, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (ξ j) w]
    rw [hstep]
    have hsub : ∑ j : n, ((Aᵀ * P) *ᵥ b) j * inner ℝ w (ξ j) =
        ∑ j : n, (-c j - W * L j) * inner ℝ w (ξ j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hj := congrFun h2 j
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj
        rw [hj]
    rw [hsub, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_right, real_inner_smul_right]; ring
  have hterm3 : MonotoneOperator.kroneckerQuadForm P bw = (2 - 2 * δ - W ^ 2) * ‖w‖ ^ 2 := by
    rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, ← h3]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum,
      bw, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq : ‖∑ i : n, L i • ξ i + W • w‖ ^ 2 =
      ‖∑ i : n, L i • ξ i‖ ^ 2 + 2 * W * inner ℝ w (∑ i : n, L i • ξ i) + W ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      real_inner_comm (∑ i : n, L i • ξ i) w, mul_pow, sq_abs]; ring
  rw [hterm3, hsq, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [hterm1, hterm2]

/-- Sufficiency of the discrete-time KYP matrix equations for the Kronecker quadratic storage
dissipation inequality on any real inner product space `H`. -/
theorem discreteKYPStorage_le {n H : Type*} [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : Matrix n n ℝ} {b c : n → ℝ} {δ : ℝ} {P : Matrix n n ℝ} {L : n → ℝ} {W : ℝ}
    (hPsym : Pᵀ = P) (h1 : Aᵀ * P * A - P = -(Matrix.vecMulVec L L))
    (h2 : (Aᵀ * P) *ᵥ b = -c - W • L) (h3 : dotProduct b (P *ᵥ b) = 2 - 2 * δ - W ^ 2)
    (ξ : n → H) (w : H) :
    MonotoneOperator.kroneckerQuadForm P (MonotoneOperator.kroneckerAct A ξ + fun i ↦ b i • w) -
      MonotoneOperator.kroneckerQuadForm P ξ ≤
      2 * inner ℝ w (w - ∑ j : n, c j • ξ j) - 2 * δ * ‖w‖ ^ 2 := by
  rw [kroneckerQuadForm_symm_dissipation_eq hPsym h1 h2 h3 ξ w]
  linarith [sq_nonneg ‖∑ i : n, L i • ξ i + W • w‖]

end KroneckerStorage

/-! ### 2. Frequency-domain Nyquist margin and positive-real KYP theorem -/

section DiscreteKYP

private lemma aeval_revPoly_eq_pow_mul (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) {z : ℂ}
    (hz : z ≠ 0) : aeval z (revPoly k P) = z ^ k * aeval z⁻¹ P := by
  have hrev_sum : revPoly k P = ∑ j ∈ Finset.range (k + 1), C (P.coeff j) * X ^ (k - j) := by
    ext m; rw [finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow]
    by_cases hm : m ≤ k
    · rw [coeff_revPoly_le k P hm, Finset.sum_eq_single (k - m)]
      · simp [show k - (k - m) = m by omega]
      · intro j hj _
        have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [show m ≠ k - j by omega]
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    · rw [coeff_revPoly_gt k P (by omega)]
      exact (Finset.sum_eq_zero fun j _ ↦ by simp [show m ≠ k - j by omega]).symm
  rw [hrev_sum, map_sum]
  have hPsum : P = ∑ j ∈ Finset.range (k + 1), C (P.coeff j) * X ^ j := by
    simpa [C_mul_X_pow_eq_monomial] using as_sum_range' P (k + 1) (Nat.lt_succ_of_le hP)
  conv_rhs => rw [hPsum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
    map_pow, aeval_X, inv_pow]
  rw [show z ^ k * ((P.coeff j : ℂ) * (z ^ j)⁻¹) = (P.coeff j : ℂ) * (z ^ k * (z ^ j)⁻¹) by ring,
    ← pow_sub₀ _ hz hjk]

private lemma aeval_real_conj (P : ℝ[X]) (z : ℂ) : aeval (star z) P = star (aeval z P) := by
  simp only [Complex.star_def, aeval_def, eval₂_eq_sum_range, map_sum, map_mul, map_pow,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Complex.conj_ofReal]

private lemma aeval_ofReal_eq (P : ℝ[X]) (r : ℝ) : aeval (r : ℂ) P = ((P.eval r : ℝ) : ℂ) := by
  simp [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range]

private lemma aeval_sisoDenomPoly_ne_zero_of_schur {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hSchur : A.IsSchurStable) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    aeval z (Matrix.sisoDenomPoly A) ≠ 0 := fun h0 ↦ by
  rw [Matrix.sisoDenomPoly_def] at h0
  linarith [(Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk.mp hSchur) z h0]

private lemma sisoTransferFun_complex_eq_aeval_div {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) {z : ℂ} (hz : aeval z (Matrix.sisoDenomPoly A) ≠ 0) :
    Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ ∘ b) (algebraMap ℝ ℂ ∘ c) z =
      aeval z (Matrix.sisoNumerPoly A b c) / aeval z (Matrix.sisoDenomPoly A) := by
  have hden_ne : (Matrix.sisoDenomPoly (A.map (algebraMap ℝ ℂ))).eval z ≠ 0 := by
    rwa [Matrix.sisoDenomPoly_map, Polynomial.eval_map_algebraMap]
  rw [Matrix.sisoTransferFun_eq_div _ _ _ hden_ne, Matrix.sisoNumerPoly_map,
    Matrix.sisoDenomPoly_map, Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap]

private lemma sphere_re_eq_zero_of_circleAverage_eq_zero {F : ℂ → ℂ}
    (hcont : ContinuousOn F (Metric.sphere (0 : ℂ) 1))
    (hnn : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ (F z).re)
    (havg : Real.circleAverage (fun z ↦ (F z).re) 0 1 = 0) :
    ∀ z ∈ Metric.sphere (0 : ℂ) 1, (F z).re = 0 := by
  intro z hz; refine le_antisymm ?_ (hnn z hz); by_contra hlt; push Not at hlt
  let θ₀ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [θ₀]; split_ifs with harg
    · exact ⟨harg, z.arg_le_pi.trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [z.neg_pi_lt_arg], by linarith⟩
  have hθ₀_map : circleMap 0 1 θ₀ = z := by
    have hz_norm : ‖z‖ = 1 := by simpa using hz
    have hbase : Complex.exp (z.arg * Complex.I) = z := by
      simpa [hz_norm] using Complex.norm_mul_exp_arg_mul_I z
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul]; dsimp [θ₀]; split_ifs
    · exact hbase
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, hbase]
  let g : ℝ → ℝ := fun θ ↦ (F (circleMap 0 1 θ)).re
  have hg_cont : Continuous g := Complex.continuous_re.comp <|
    hcont.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by simp [abs_one]
  have hlt_int : (∫ θ in (0 : ℝ)..2 * Real.pi, (0 : ℝ)) < ∫ θ in (0 : ℝ)..2 * Real.pi, g θ :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
      continuousOn_const hg_cont.continuousOn
      (fun θ _ ↦ hnn (circleMap 0 1 θ) (by simp [abs_one]))
      ⟨θ₀, hθ₀_mem, by simpa [g, hθ₀_map] using hlt⟩
  rw [intervalIntegral.integral_zero] at hlt_int
  have havg_eq : Real.circleAverage (fun z ↦ (F z).re) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by
    rw [Real.circleAverage_def, smul_eq_mul]
  linarith [mul_pos (inv_pos.mpr Real.two_pi_pos) hlt_int]

private lemma lt_one_of_nyquist_le {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ} {δ : ℝ} (hSchur : A.IsSchurStable)
    (hCtrl : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hObs : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hNyq : ∀ θ : ℝ, (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ))
      (algebraMap ℝ ℂ ∘ b) (algebraMap ℝ ℂ ∘ c) (Complex.exp (θ * Complex.I))).re ≤ 1 - δ) :
    δ < 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let D := Matrix.sisoDenomPoly A; let N := Matrix.sisoNumerPoly A b c
  let P : ℝ[X] := C (1 - δ) * D - N
  have hD_deg : D.natDegree = n := by simpa using Matrix.sisoDenomPoly_natDegree A
  have hN_deg : N.natDegree < n := by simpa using Matrix.natDegree_sisoNumerPoly_lt_card A b c
  have hP_deg : P.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hD_deg.le) hN_deg.le)
  have hD_coeff_n : D.coeff n = 1 := hD_deg ▸ (Matrix.sisoDenomPoly_monic A).leadingCoeff
  have hN_coeff_n : N.coeff n = 0 := Matrix.coeff_sisoNumerPoly_eq_zero_of_card_le A b c (by simp)
  have hP_coeff_n : P.coeff n = 1 - δ := by
    simp only [P, coeff_sub, coeff_C_mul, hD_coeff_n, hN_coeff_n, mul_one, sub_zero]
  let Phat := revPoly n P; let Dhat := revPoly n D
  let F : ℂ → ℂ := fun w ↦ aeval w Phat / aeval w Dhat
  have hDhat_nz : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, aeval w Dhat ≠ 0 := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw; by_cases hw0 : w = 0
    · subst hw0; have hc : (Dhat.coeff 0 : ℂ) ≠ 0 := by
        simp [Dhat, coeff_revPoly_le n D (Nat.zero_le n), hD_coeff_n]
      simpa [aeval_def, eval₂_at_zero] using hc
    · rw [aeval_revPoly_eq_pow_mul n D hD_deg.le hw0]
      exact mul_ne_zero (pow_ne_zero n hw0) (aeval_sisoDenomPoly_ne_zero_of_schur hSchur
        (by rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw))
  have hF_diff : DifferentiableOn ℂ F (Metric.closedBall (0 : ℂ) 1) := by
    refine DifferentiableOn.div ?_ ?_ hDhat_nz <;>
      · simp only [aeval_def, eval₂_eq_sum_range]; fun_prop
  have hF_dc : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]; rw [← closure_ball (0 : ℂ) one_ne_zero] at hF_diff; exact hF_diff.diffContOnCl
  have hF0 : F 0 = ((1 - δ : ℝ) : ℂ) := by
    simp [F, Phat, Dhat, aeval_def, eval₂_at_zero, coeff_revPoly_le, hP_coeff_n, hD_coeff_n]
  have hF_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ (F z).re := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_exp : Complex.exp (z.arg * Complex.I) = z := by
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    have hzne : z ≠ 0 := by rw [← hz_exp]; exact Complex.exp_ne_zero _
    have hz_star : z⁻¹ = star z := by
      rw [← hz_exp, Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_neg]
    have hDnz : aeval z D ≠ 0 := aeval_sisoDenomPoly_ne_zero_of_schur hSchur hz.ge
    have hFz : F z = star ((1 - δ : ℂ) - aeval z N / aeval z D) := by
      dsimp [F, Phat, Dhat]
      rw [aeval_revPoly_eq_pow_mul n P hP_deg hzne, aeval_revPoly_eq_pow_mul n D hD_deg.le hzne,
        mul_div_mul_left _ _ (pow_ne_zero n hzne), hz_star, aeval_real_conj, aeval_real_conj,
        Complex.star_def, ← map_div₀ (starRingEnd ℂ)]
      congr 1; simp only [P, map_sub, map_mul, aeval_C, Complex.coe_algebraMap,
        Complex.ofReal_one, sub_div, mul_div_cancel_right₀ _ hDnz]
    rw [hFz, Complex.star_def, Complex.conj_re, Complex.sub_re,
      show (1 - δ : ℂ).re = 1 - δ by simp, ← sisoTransferFun_complex_eq_aeval_div A b c hDnz,
      ← hz_exp]
    linarith [hNyq z.arg]
  have hcont_F_sphere := hF_diff.continuousOn.mono Metric.sphere_subset_closedBall
  have hint_F : CircleIntegrable F 0 1 := hcont_F_sphere.circleIntegrable (by norm_num)
  have hint_re : CircleIntegrable (fun z ↦ (F z).re) 0 1 :=
    (Complex.reCLM.continuous.comp_continuousOn hcont_F_sphere).circleIntegrable (by norm_num)
  have havg0 : Real.circleAverage (fun z ↦ (F z).re) 0 1 = 1 - δ := by
    change Real.circleAverage (Complex.reCLM ∘ F) 0 1 = _
    rw [Complex.reCLM.circleAverage_comp_comm hint_F, hF_dc.circleAverage, hF0]; simp
  have havg_nn : 0 ≤ 1 - δ := by
    rw [← havg0, ← Real.circleAverage_const (0 : ℝ) 0 1]
    exact Real.circleAverage_mono (circleIntegrable_const 0 0 1) hint_re fun z hz ↦
      hF_sphere z (by simpa [abs_one] using hz)
  rcases lt_or_eq_of_le havg_nn with hpos | hzero
  · linarith
  · exfalso
    have hzero_sph := sphere_re_eq_zero_of_circleAverage_eq_zero hcont_F_sphere hF_sphere
      (havg0.trans hzero.symm)
    refine Matrix.sisoNumerPoly_ne_zero_of_minimal hCtrl hObs
      (Polynomial.eq_of_infinite_eval_eq N 0 ((Set.Ioi_infinite (1 : ℝ)).mono fun x hx ↦ ?_))
    have hx_gt : 1 < x := hx
    let r : ℝ := x⁻¹; have hr_pos : 0 < r := inv_pos.mpr (by linarith)
    have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by
      rw [abs_one, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]; exact inv_lt_one_of_one_lt₀ hx_gt
    have hr_nsph : (r : ℂ) ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := fun hm ↦ by
      rw [abs_one, Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos] at hm
      linarith [inv_lt_one_of_one_lt₀ hx_gt]
    have hint_pk : CircleIntegrable (poissonKernel 0 (r : ℂ) • F) 0 1 := by
      refine hint_F.continuousOn_smul ?_; rw [poissonKernel_eq_re_herglotzRieszKernel]
      exact Complex.reCLM.continuous.comp_continuousOn
        (continuousOn_herglotzRieszKernel_sphere hr_nsph)
    have hre_r : (F (r : ℂ)).re = 0 := by
      have h2 : Real.circleAverage (Complex.reCLM ∘ (poissonKernel 0 (r : ℂ) • F)) 0 1 =
          (F (r : ℂ)).re := by
        rw [Complex.reCLM.circleAverage_comp_comm hint_pk]
        simpa [abs_one] using congr_arg Complex.re (hF_dc.circleAverage_poissonKernel_smul hr_ball)
      have h3 : Real.circleAverage (Complex.reCLM ∘ (poissonKernel 0 (r : ℂ) • F)) 0 1 = 0 := by
        rw [← Real.circleAverage_const (0 : ℝ) 0 1]
        exact Real.circleAverage_congr_sphere fun z hz ↦ by
          simp [Complex.real_smul, hzero_sph z (by simpa [abs_one] using hz)]
      linarith
    have him_r : (F (r : ℂ)).im = 0 := by
      dsimp [F]; rw [aeval_ofReal_eq, aeval_ofReal_eq, ← Complex.ofReal_div, Complex.ofReal_im]
    have hPr0 : aeval (r : ℂ) Phat = 0 :=
      (div_eq_zero_iff.mp (Complex.ext hre_r him_r)).resolve_right
        (hDhat_nz (r : ℂ) (Metric.ball_subset_closedBall (by simpa [abs_one] using hr_ball)))
    have hPhat_eq : Phat = C (-1 : ℝ) * revPoly n N := by
      have h1δ : 1 - δ = 0 := hzero.symm
      dsimp [Phat]; rw [show P = C (-1 : ℝ) * N by simp [P, h1δ], revPoly_smul]
    rw [hPhat_eq, map_mul, aeval_C, Complex.coe_algebraMap,
      aeval_revPoly_eq_pow_mul n N hN_deg.le (Complex.ofReal_ne_zero.mpr hr_pos.ne')] at hPr0
    have hNinv : aeval (r : ℂ)⁻¹ N = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hPr0).resolve_left (by norm_num))).resolve_left
        (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
    simpa [Set.mem_ofPred_eq] using Complex.ofReal_injective
      (by simpa [r, aeval_ofReal_eq] using hNinv)

private lemma charpoly_coeff_fin_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.charpoly.coeff n = 1 :=
  (congrArg A.charpoly.coeff (A.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n)).symm).trans
    A.charpoly_monic.leadingCoeff

private noncomputable def controllerCanonMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ r ∈ Finset.range (n - (j : ℕ)), A.charpoly.coeff ((j : ℕ) + 1 + r) * (A ^ r *ᵥ b) i

private lemma controllerCanonMatrix_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hCtrl : A.IsControllable (Matrix.replicateCol (Fin 1) b)) :
    IsUnit (controllerCanonMatrix A b) := by
  let Cmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i (r : Fin n) ↦ (A ^ (r : ℕ) *ᵥ b) i
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun (r j : Fin n) ↦
    if (r : ℕ) < n - (j : ℕ) then A.charpoly.coeff ((j : ℕ) + 1 + (r : ℕ)) else 0
  have hfac : controllerCanonMatrix A b = Cmat * U := by
    ext i j; simp only [controllerCanonMatrix, Matrix.of_apply, Matrix.mul_apply, Cmat, U]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (A ^ r *ᵥ b) i *
      if r < n - (j : ℕ) then A.charpoly.coeff ((j : ℕ) + 1 + r) else 0),
      ← Finset.sum_subset (Finset.range_mono (Nat.sub_le n j))]
    · exact (Finset.sum_congr rfl fun r hr ↦ by
        simp [Finset.mem_range.mp hr, mul_comm]).symm
    · intro r _ hnot
      have hge : ¬ r < n - (j : ℕ) := by simpa [Finset.mem_range] using hnot
      simp [hge]
  have hCmat_surj : Function.Surjective Cmat.mulVec := fun x ↦ by
    have htop : LinearMap.range (Matrix.controllabilityVectorMatrix A b).mulVecLin = ⊤ := by
      rw [← Matrix.controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix,
        Matrix.controllabilitySubspace_eq_reachableSubmodule, ← Matrix.isControllable_iff]
      exact hCtrl
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top : x ∈ _)
    refine ⟨fun r : Fin n ↦ u (Fin.cast (Fintype.card_fin n).symm r), ?_⟩
    ext i; rw [← hu]
    change (Cmat *ᵥ fun r ↦ u (Fin.cast (Fintype.card_fin n).symm r)) i =
      (Matrix.controllabilityVectorMatrix A b *ᵥ u) i
    simp only [Matrix.mulVec, dotProduct, Cmat, Matrix.of_apply,
      Matrix.controllabilityVectorMatrix_apply]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun r ↦ by
      simp [finCongr_apply]
  choose Rcol hRcol using fun j : Fin n ↦ hCmat_surj (Pi.single j 1)
  have hCR : Cmat * (Matrix.of fun i j ↦ Rcol j i) = 1 := by
    ext i j; have hj := congrFun (hRcol j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hj
  have hCdet : IsUnit Cmat.det := isUnit_iff_exists_inv.mpr
    ⟨(Matrix.of fun i j ↦ Rcol j i).det, by rw [← Matrix.det_mul, hCR, Matrix.det_one]⟩
  have hU_inj : Function.Injective U.mulVec := by
    change Function.Injective U.mulVecLin
    rw [injective_iff_map_eq_zero]
    intro x hx
    change U *ᵥ x = 0 at hx
    have hx_coord : ∀ j : ℕ, (hj : j < n) → x ⟨j, hj⟩ = 0 := fun j ↦ by
      induction j using Nat.strong_induction_on with | ind j ih =>
      intro hj; let r : Fin n := ⟨n - 1 - j, by omega⟩
      have hrow := congrFun hx r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      have hterm : ∑ k : Fin n, U r k * x k = x ⟨j, hj⟩ := by
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · have hlead : A.charpoly.coeff n = 1 := charpoly_coeff_fin_eq_one A
          simp [U, r, show n - 1 - j < n - j by omega, show j + 1 + (n - 1 - j) = n by omega,
            hlead]
        · intro k _ hne; rcases lt_trichotomy (k : ℕ) j with hlt | heq | hgt
          · rw [ih (k : ℕ) hlt k.isLt, mul_zero]
          · exact False.elim (hne (Fin.ext heq))
          · simp [U, r, show ¬ n - 1 - j < n - (k : ℕ) by omega]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      linarith
    ext j; exact hx_coord (j : ℕ) j.isLt
  rw [hfac]
  exact ((Matrix.isUnit_iff_isUnit_det Cmat).mpr hCdet).mul
    (Matrix.mulVec_injective_iff_isUnit.mp hU_inj)

private lemma controllerCanonMatrix_step {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (v : Fin (n + 1) → ℝ) :
    controllerCanonMatrix A b *ᵥ (fun j : Fin n ↦ v j.succ) =
      A *ᵥ (controllerCanonMatrix A b *ᵥ (fun j : Fin n ↦ v j.castSucc)) +
        (∑ m : Fin (n + 1), (Matrix.sisoDenomPoly A).coeff (m : ℕ) * v m) • b := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  let T := controllerCanonMatrix A b
  have hD_lead : (Matrix.sisoDenomPoly A).coeff (m + 1) = 1 := by
    rw [Matrix.sisoDenomPoly_def]; exact charpoly_coeff_fin_eq_one A
  have hAT_entry (i j : Fin (m + 1)) : (A * T) i j =
      ∑ r ∈ Finset.range (m + 1 - (j : ℕ)),
        A.charpoly.coeff ((j : ℕ) + 1 + r) * (A ^ (r + 1) *ᵥ b) i := by
    rw [Matrix.mul_apply]; simp only [T, controllerCanonMatrix, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdot : ∑ x : Fin (m + 1), A i x * (A.charpoly.coeff ((j : ℕ) + 1 + r) * (A ^ r *ᵥ b) x) =
        A.charpoly.coeff ((j : ℕ) + 1 + r) * (A *ᵥ (A ^ r *ᵥ b)) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_left_comm]
    rwa [Matrix.mulVec_mulVec, ← pow_succ'] at hdot
  have hzero_col (i : Fin (m + 1)) : (A * T) i 0 + A.charpoly.coeff 0 * b i = 0 := by
    rw [hAT_entry i 0]
    have hch := Matrix.aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at hch
    have hch_vec := congrFun (congrArg (· *ᵥ b) hch) i
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec, Pi.zero_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hch_vec
    rw [Finset.sum_range_succ'] at hch_vec
    simpa [pow_zero, Matrix.one_mulVec, Fin.val_zero, Nat.sub_zero, zero_add, add_comm] using
      hch_vec
  have hshift_col (i : Fin (m + 1)) (k : Fin m) :
      (A * T) i k.succ + A.charpoly.coeff ((k : ℕ) + 1) * b i = T i k.castSucc := by
    rw [hAT_entry i k.succ]; dsimp [T, controllerCanonMatrix]
    have hk := k.isLt
    rw [show m + 1 - (k : ℕ) = (m + 1 - ((k : ℕ) + 1)) + 1 by omega, Finset.sum_range_succ']
    simp only [add_zero, pow_zero, Matrix.one_mulVec]
    refine congrArg (· + A.charpoly.coeff ((k : ℕ) + 1) * b i) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [show (k : ℕ) + 1 + 1 + r = (k : ℕ) + 1 + (r + 1) by omega]
  have hlast_col (i : Fin (m + 1)) : T i (Fin.last m) = b i := by
    have hch_lead : A.charpoly.coeff (m + 1) = 1 := charpoly_coeff_fin_eq_one A
    simp [T, controllerCanonMatrix, hch_lead]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, dotProduct]
  have hrhs : (∑ j : Fin (m + 1), (A * T) i j * v j.castSucc) +
      ((∑ j : Fin (m + 1), A.charpoly.coeff (j : ℕ) * v j.castSucc) +
        v (Fin.last (m + 1))) * b i =
      (∑ j : Fin (m + 1), ((A * T) i j + A.charpoly.coeff (j : ℕ) * b i) * v j.castSucc) +
        b i * v (Fin.last (m + 1)) := by
    rw [add_mul, Finset.sum_mul, ← add_assoc, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
  rw [Fin.sum_univ_castSucc (n := m + 1), Fin.val_last, hD_lead, one_mul, Matrix.sisoDenomPoly_def]
  simp only [Fin.val_castSucc]; rw [hrhs]
  have hsum_cast : (∑ j : Fin (m + 1), ((A * T) i j + A.charpoly.coeff (j : ℕ) * b i) *
      v j.castSucc) = ∑ k : Fin m, T i k.castSucc * v k.succ.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, hzero_col i, zero_mul, zero_add, Fin.val_succ]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hsk := hshift_col i k; dsimp only [T] at hsk; rw [hsk]
  have hlhs : ∑ j : Fin (m + 1), T i j * v j.succ =
      (∑ k : Fin m, T i k.castSucc * v k.succ.castSucc) + b i * v (Fin.last (m + 1)) := by
    rw [Fin.sum_univ_castSucc, hlast_col i, show (Fin.last m).succ = Fin.last (m + 1) from
      Fin.ext (by simp)]
    refine congrArg (· + b i * v (Fin.last (m + 1))) (Finset.sum_congr rfl fun k _ ↦ ?_)
    exact congrArg (T i k.castSucc * v ·) (Fin.ext (by simp))
  rw [hsum_cast, hlhs]

private lemma controllerCanonMatrix_transpose_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) (j : Fin n) :
    ((controllerCanonMatrix A b)ᵀ *ᵥ c) j = (Matrix.sisoNumerPoly A b c).coeff (j : ℕ) := by
  let k : ℕ := n - 1 - (j : ℕ)
  have hFL := Matrix.coeff_sisoNumerPoly_card_sub_one_sub A b c (show k < Fintype.card (Fin n) by
    simp [k]; omega)
  rw [Fintype.card_fin, show n - 1 - k = (j : ℕ) by dsimp [k]; omega] at hFL; rw [hFL]
  have hD_lead : A.charpoly.coeff n = 1 := charpoly_coeff_fin_eq_one A
  change ∑ i : Fin n, (∑ r ∈ Finset.range (n - (j : ℕ)),
      A.charpoly.coeff ((j : ℕ) + 1 + r) * (A ^ r *ᵥ b) i) * c i = _
  rw [show (∑ i : Fin n, (∑ r ∈ Finset.range (n - (j : ℕ)),
      A.charpoly.coeff ((j : ℕ) + 1 + r) * (A ^ r *ᵥ b) i) * c i) =
      ∑ r ∈ Finset.range (n - (j : ℕ)),
        A.charpoly.coeff ((j : ℕ) + 1 + r) * Matrix.markovParam A b c r by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.markovParam_def, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [show n - (j : ℕ) = k + 1 by dsimp [k]; omega, Finset.sum_range_succ,
    show (j : ℕ) + 1 + k = n by dsimp [k]; omega, hD_lead, one_mul, add_comm,
    ← Matrix.sisoDenomPoly_def]
  exact congrArg (Matrix.markovParam A b c k + ·) (Finset.sum_congr rfl fun r _ ↦ by
    rw [show n - k + r = (j : ℕ) + 1 + r by dsimp [k]; omega])

private lemma dotProduct_transpose_mul_mul {k m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (x : Fin k → ℝ) :
    dotProduct x ((Bᵀ * M * B) *ᵥ x) = dotProduct (B *ᵥ x) (M *ᵥ (B *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec]

private lemma gNormSq_real_eq_dotProduct {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    LinearMultistep.gNormSq G u = dotProduct u (G *ᵥ u) := by
  simp only [LinearMultistep.gNormSq_def, RCLike.inner_apply, conj_trivial, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma kyp_matrix_eqs_of_quad_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} {δ : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {L : Fin n → ℝ} {W : ℝ}
    (hPsym : Pᵀ = P)
    (hquad : ∀ (ξ : Fin n → ℝ) (w : ℝ),
      dotProduct (A *ᵥ ξ + w • b) (P *ᵥ (A *ᵥ ξ + w • b)) - dotProduct ξ (P *ᵥ ξ) =
        -(dotProduct L ξ + W * w) ^ 2 + 2 * w * (w - dotProduct c ξ) - 2 * δ * w ^ 2) :
    Aᵀ * P * A - P = -(Matrix.vecMulVec L L) ∧
      (Aᵀ * P) *ᵥ b = -c - W • L ∧ dotProduct b (P *ᵥ b) = 2 - 2 * δ - W ^ 2 := by
  have h3 : dotProduct b (P *ᵥ b) = 2 - 2 * δ - W ^ 2 := by
    have h0 := hquad 0 1
    simp only [Matrix.mulVec_zero, zero_add, one_smul, dotProduct_zero, sub_zero, mul_one,
      one_pow] at h0; linarith
  have h1 : Aᵀ * P * A - P = -(Matrix.vecMulVec L L) := by
    let M : Matrix (Fin n) (Fin n) ℝ := Aᵀ * P * A - P + Matrix.vecMulVec L L
    have hMsym : Mᵀ = M := by
      simp only [M, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPsym, Matrix.transpose_vecMulVec, Matrix.mul_assoc]
    have hM0 : ∀ ξ : Fin n → ℝ, dotProduct ξ (M *ᵥ ξ) = 0 := fun ξ ↦ by
      have h0 := hquad ξ 0
      simp only [zero_smul, add_zero, mul_zero, sub_zero, zero_mul, zero_pow two_ne_zero] at h0
      have hAx := dotProduct_transpose_mul_mul P A ξ
      have hLL : dotProduct ξ (Matrix.vecMulVec L L *ᵥ ξ) = (dotProduct L ξ) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [M, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub, hAx,
        hLL]; linarith
    have hM_eq0 : M = 0 := by
      ext i j; let ei : Fin n → ℝ := Pi.single i 1; let ej : Fin n → ℝ := Pi.single j 1
      have hsym : dotProduct ej (M *ᵥ ei) = dotProduct ei (M *ᵥ ej) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym, dotProduct_comm]
      have hpol : dotProduct (ei + ej) (M *ᵥ (ei + ej)) -
          dotProduct (ei - ej) (M *ᵥ (ei - ej)) = 4 * dotProduct ei (M *ᵥ ej) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
          add_dotProduct, sub_dotProduct]
        rw [hsym]; ring
      rw [hM0 (ei + ej), hM0 (ei - ej), sub_zero, show dotProduct ei (M *ᵥ ej) = M i j by
        simp [ei, ej, Matrix.mulVec_single]] at hpol
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero (by norm_num : (4 : ℝ) ≠ 0) hpol.symm
    exact eq_neg_iff_add_eq_zero.mpr hM_eq0
  have h2 : (Aᵀ * P) *ᵥ b = -c - W • L := by
    have hlin : ∀ ξ : Fin n → ℝ,
        dotProduct ξ ((Aᵀ * P) *ᵥ b) = dotProduct ξ (-c - W • L) := fun ξ ↦ by
      have h10 := hquad ξ 1; have h00 := hquad ξ 0
      simp only [one_smul, zero_smul, add_zero, mul_zero, sub_zero, zero_mul,
        zero_pow two_ne_zero, one_pow, mul_one] at h10 h00
      have hsym : dotProduct b (P *ᵥ (A *ᵥ ξ)) = dotProduct (A *ᵥ ξ) (P *ᵥ b) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsym, dotProduct_comm]
      have hdot : dotProduct (A *ᵥ ξ) (P *ᵥ b) = dotProduct ξ ((Aᵀ * P) *ᵥ b) := by
        rw [dotProduct_comm (A *ᵥ ξ), Matrix.dotProduct_mulVec, dotProduct_comm _ ξ,
          ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      have hcross : dotProduct (A *ᵥ ξ + b) (P *ᵥ (A *ᵥ ξ + b)) -
          dotProduct (A *ᵥ ξ) (P *ᵥ (A *ᵥ ξ)) =
          2 * dotProduct ξ ((Aᵀ * P) *ᵥ b) + dotProduct b (P *ᵥ b) := by
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        rw [hsym, hdot]; ring
      have hsq : (dotProduct L ξ + W) ^ 2 - (dotProduct L ξ) ^ 2 =
          2 * dotProduct ξ (W • L) + W ^ 2 := by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm L ξ]; ring
      linarith [hcross, hsq, h3, show dotProduct c ξ = dotProduct ξ c from dotProduct_comm c ξ,
        show dotProduct ξ (-c - W • L) = -dotProduct ξ c - dotProduct ξ (W • L) by
          simp [dotProduct_sub, dotProduct_neg]]
    ext i; simpa [dotProduct_single] using hlin (Pi.single i 1)
  exact ⟨h1, h2, h3⟩

/-- Matrix form of the discrete-time positive-real Kalman–Yakubovich–Popov (KYP) lemma:
under Schur stability, minimality, and the Nyquist bound `Re G(e^{iθ}) ≤ 1 - δ`, one has
`δ < 1` and there exist `P.PosDef`, `L : Fin n → ℝ`, and `W : ℝ` satisfying the discrete-time
KYP algebraic equations. -/
theorem discretePositiveRealKYP_matrix {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ} {δ : ℝ}
    (hSchur : A.IsSchurStable)
    (hCtrl : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hObs : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hNyq : ∀ θ : ℝ, (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ))
      (algebraMap ℝ ℂ ∘ b) (algebraMap ℝ ℂ ∘ c)
      (Complex.exp (θ * Complex.I))).re ≤ 1 - δ) :
    δ < 1 ∧ ∃ (P : Matrix (Fin n) (Fin n) ℝ) (L : Fin n → ℝ) (W : ℝ),
      P.PosDef ∧
      Aᵀ * P * A - P = -(Matrix.vecMulVec L L) ∧
      (Aᵀ * P) *ᵥ b = -c - W • L ∧
      dotProduct b (P *ᵥ b) = 2 - 2 * δ - W ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlt1 : δ < 1 := lt_one_of_nyquist_le hn hSchur hCtrl hObs hNyq
  refine ⟨hlt1, ?_⟩
  let D := Matrix.sisoDenomPoly A; let N := Matrix.sisoNumerPoly A b c
  let α : ℝ[X] := C (1 - δ) * D - N
  have hD_deg : D.natDegree = n := by simpa using Matrix.sisoDenomPoly_natDegree A
  have hN_deg : N.natDegree < n := by simpa using Matrix.natDegree_sisoNumerPoly_lt_card A b c
  have hα_deg : α.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hD_deg.le) hN_deg.le)
  have hcop_αD : IsCoprime α D := by
    obtain ⟨u, v, huv⟩ := PaperLib.Matrix.isCoprime_sisoNumerPoly_sisoDenomPoly hCtrl hObs
    refine ⟨-u, v + u * C (1 - δ), ?_⟩; dsimp [α]; linear_combination huv
  have hD_lead : D.coeff n = 1 := hD_deg ▸ (Matrix.sisoDenomPoly_monic A).leadingCoeff
  have hN_coeff_n : N.coeff n = 0 := Matrix.coeff_sisoNumerPoly_eq_zero_of_card_le A b c (by simp)
  have hlead : 0 < α.coeff D.natDegree / D.leadingCoeff := by
    rw [hD_deg, (Matrix.sisoDenomPoly_monic A).leadingCoeff, div_one]
    simp only [α, coeff_sub, coeff_C_mul, hD_lead, hN_coeff_n, mul_one, sub_zero]; linarith
  have hD_nz : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → aeval ζ D ≠ 0 := fun ζ hζ ↦
    aeval_sisoDenomPoly_ne_zero_of_schur hSchur hζ
  have hcirc : ∀ θ : ℝ, 0 ≤
      (aeval (Complex.exp (θ * Complex.I)) α * star (aeval (Complex.exp (θ * Complex.I)) D)).re :=
    fun θ ↦ by
      let z := Complex.exp (θ * Complex.I)
      have hDnz : aeval z D ≠ 0 := hD_nz z (by simp [z, Complex.norm_exp_ofReal_mul_I])
      have hid : aeval z α * star (aeval z D) =
          ((1 - δ : ℂ) - aeval z N / aeval z D) * ((‖aeval z D‖ ^ 2 : ℝ) : ℂ) := by
        simp only [α, map_sub, map_mul, aeval_C, Complex.coe_algebraMap]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
        field_simp [hDnz]; push_cast; ring
      rw [hid, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.sub_re, show (1 - δ : ℂ).re = 1 - δ by simp,
        ← sisoTransferFun_complex_eq_aeval_div A b c hDnz]
      exact mul_nonneg (by linarith [hNyq θ]) (sq_nonneg _)
  have hpos := Polynomial.re_div_pos_of_unitCircle_nonneg (hα_deg.trans hD_deg.ge)
    (Matrix.sisoDenomPoly_monic A).ne_zero hlead hD_nz hcirc
  obtain ⟨G, dvec, hG_pd, hid_dahl⟩ := LinearMultistep.dahlquist_g_stability.{0} hα_deg hD_deg.le
    (Or.inr hD_deg) hcop_αD hpos
  let T := controllerCanonMatrix A b
  have hT_det_unit : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp
    (controllerCanonMatrix_isUnit hCtrl)
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det_unit
  have hTinv_inj : Function.Injective T⁻¹.mulVec := fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec, hTTinv] using congrArg T.mulVec hxy
  let P : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • ((T⁻¹)ᵀ * G * T⁻¹)
  have hP_pd : P.PosDef := by
    have hconj : ((T⁻¹)ᴴ * G * T⁻¹).PosDef := hG_pd.conjTranspose_mul_mul_same hTinv_inj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hconj; exact hconj.smul zero_lt_two
  have hP_symm : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP_pd.isHermitian.eq
  let L₀ : Fin n → ℝ :=
    (T⁻¹)ᵀ *ᵥ fun j : Fin n ↦ dvec j.castSucc - dvec (Fin.last n) * D.coeff (j : ℕ)
  let W₀ : ℝ := dvec (Fin.last n); let L : Fin n → ℝ := Real.sqrt 2 • L₀
  let W : ℝ := Real.sqrt 2 * W₀
  have hquad_real : ∀ (ξ : Fin n → ℝ) (w : ℝ),
      dotProduct (A *ᵥ ξ + w • b) (P *ᵥ (A *ᵥ ξ + w • b)) - dotProduct ξ (P *ᵥ ξ) =
        -(dotProduct L ξ + W * w) ^ 2 + 2 * w * (w - dotProduct c ξ) - 2 * δ * w ^ 2 := by
    intro ξ w; let v₀ : Fin n → ℝ := T⁻¹ *ᵥ ξ
    let v : Fin (n + 1) → ℝ := Fin.lastCases (w - ∑ j : Fin n, D.coeff (j : ℕ) * v₀ j) v₀
    have hv_cast : ∀ j : Fin n, v j.castSucc = v₀ j := fun j ↦ by simp [v]
    have hTv₀ : T *ᵥ v₀ = ξ := by simp [v₀, Matrix.mulVec_mulVec, hTTinv]
    have hD_sum : ∑ j : Fin (n + 1), D.coeff (j : ℕ) * v j = w := by
      rw [Fin.sum_univ_castSucc]; simp [v, hD_lead]
    have hN_sum : ∑ j : Fin (n + 1), N.coeff (j : ℕ) * v j = dotProduct c ξ := by
      rw [Fin.sum_univ_castSucc, Fin.val_last, hN_coeff_n, zero_mul, add_zero]
      simp only [Fin.val_castSucc]
      have hhv : ∑ j : Fin n, N.coeff (j : ℕ) * v j.castSucc =
          ∑ j : Fin n, (Tᵀ *ᵥ c) j * v₀ j := Finset.sum_congr rfl fun j _ ↦ by
        rw [hv_cast j, controllerCanonMatrix_transpose_mulVec]
      have hdot : ∑ j : Fin n, (Tᵀ *ᵥ c) j * v₀ j = dotProduct (Tᵀ *ᵥ c) v₀ := rfl
      rw [hhv, hdot, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hTv₀, dotProduct_comm]
    have hα_sum : ∑ j : Fin (n + 1), α.coeff (j : ℕ) * v j = (1 - δ) * w - dotProduct c ξ := by
      have hrew : ∑ j : Fin (n + 1), α.coeff (j : ℕ) * v j =
          (1 - δ) * (∑ j : Fin (n + 1), D.coeff (j : ℕ) * v j) -
            ∑ j : Fin (n + 1), N.coeff (j : ℕ) * v j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [α, coeff_sub, coeff_C_mul]; ring
      rw [hrew, hD_sum, hN_sum]
    have hT_succ : T *ᵥ (fun j : Fin n ↦ v j.succ) = A *ᵥ ξ + w • b := by
      have hs := controllerCanonMatrix_step hn A b v
      rwa [show (fun j : Fin n ↦ v j.castSucc) = v₀ from funext hv_cast, hTv₀, hD_sum] at hs
    have hv_succ_eq : (fun j : Fin n ↦ v j.succ) = T⁻¹ *ᵥ (A *ᵥ ξ + w • b) := by
      rw [← hT_succ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hT_det_unit, Matrix.one_mulVec]
    have hP_ξ : dotProduct ξ (P *ᵥ ξ) =
        2 * LinearMultistep.gNormSq G (fun i : Fin n ↦ v i.castSucc) := by
      rw [show (fun i : Fin n ↦ v i.castSucc) = v₀ from funext hv_cast, gNormSq_real_eq_dotProduct]
      simp only [P, v₀, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_transpose_mul_mul G T⁻¹ ξ]
    have hP_ξ' : dotProduct (A *ᵥ ξ + w • b) (P *ᵥ (A *ᵥ ξ + w • b)) =
        2 * LinearMultistep.gNormSq G (fun i : Fin n ↦ v i.succ) := by
      rw [hv_succ_eq, gNormSq_real_eq_dotProduct]
      simp only [P, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_transpose_mul_mul G T⁻¹ (A *ᵥ ξ + w • b)]
    have hd_sum : ∑ i : Fin (n + 1), dvec i * v i = dotProduct L₀ ξ + W₀ * w := by
      rw [Fin.sum_univ_castSucc]; simp only [v, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hdot : dotProduct L₀ ξ =
          ∑ j : Fin n, (dvec j.castSucc - dvec (Fin.last n) * D.coeff (j : ℕ)) * v₀ j := by
        dsimp [L₀, v₀]; rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]; rfl
      rw [hdot, mul_sub, Finset.mul_sum]
      calc (∑ x : Fin n, dvec x.castSucc * v₀ x) +
            (dvec (Fin.last n) * w -
              ∑ i : Fin n, dvec (Fin.last n) * (D.coeff (i : ℕ) * v₀ i))
          = ((∑ x : Fin n, dvec x.castSucc * v₀ x) -
              ∑ i : Fin n, dvec (Fin.last n) * (D.coeff (i : ℕ) * v₀ i)) +
              dvec (Fin.last n) * w := by ring
        _ = (∑ j : Fin n, (dvec j.castSucc - dvec (Fin.last n) * D.coeff (j : ℕ)) * v₀ j) +
              W₀ * w := by
            rw [← Finset.sum_sub_distrib]
            exact congrArg (· + W₀ * w) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hdahl := hid_dahl v
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hdahl
    rw [hα_sum, hD_sum, hd_sum] at hdahl
    have hL_sq : (dotProduct L ξ + W * w) ^ 2 = 2 * (dotProduct L₀ ξ + W₀ * w) ^ 2 := by
      have hLw : dotProduct L ξ + W * w = Real.sqrt 2 * (dotProduct L₀ ξ + W₀ * w) := by
        simp only [L, W, smul_dotProduct, smul_eq_mul]; ring
      rw [hLw, mul_pow, Real.sq_sqrt zero_le_two]
    rw [hP_ξ', hP_ξ, hL_sq]; linarith
  obtain ⟨h1, h2, h3⟩ := kyp_matrix_eqs_of_quad_real hP_symm hquad_real
  exact ⟨P, L, W, hP_pd, h1, h2, h3⟩

/-- **Discrete-time positive-real Kalman–Yakubovich–Popov (KYP) lemma**: under Schur stability,
minimality, and the Nyquist bound `Re G(e^{iθ}) ≤ 1 - δ` for `n > 0`, one has `δ < 1` and there
exist `P.PosDef`, `L : Fin n → ℝ`, and `W : ℝ` satisfying both the discrete-time KYP matrix
equations and the exact Kronecker quadratic dissipation identity on every real inner product
space `H`. -/
theorem discretePositiveRealKYP {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ} {δ : ℝ}
    (hSchur : A.IsSchurStable)
    (hCtrl : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hObs : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hNyq : ∀ θ : ℝ, (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ))
      (algebraMap ℝ ℂ ∘ b) (algebraMap ℝ ℂ ∘ c)
      (Complex.exp (θ * Complex.I))).re ≤ 1 - δ) :
    δ < 1 ∧ ∃ (P : Matrix (Fin n) (Fin n) ℝ) (L : Fin n → ℝ) (W : ℝ),
      P.PosDef ∧
      Aᵀ * P * A - P = -(Matrix.vecMulVec L L) ∧
      (Aᵀ * P) *ᵥ b = -c - W • L ∧
      dotProduct b (P *ᵥ b) = 2 - 2 * δ - W ^ 2 ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ξ : Fin n → H) (w : H),
        let ξ' := MonotoneOperator.kroneckerAct A ξ + fun i ↦ b i • w
        let y := ∑ j : Fin n, c j • ξ j
        MonotoneOperator.kroneckerQuadForm P ξ' - MonotoneOperator.kroneckerQuadForm P ξ =
          -‖∑ i : Fin n, L i • ξ i + W • w‖ ^ 2 + 2 * inner ℝ w (w - y) - 2 * δ * ‖w‖ ^ 2 := by
  obtain ⟨hlt1, P, L, W, hP_pd, h1, h2, h3⟩ :=
    discretePositiveRealKYP_matrix hn hSchur hCtrl hObs hNyq
  have hPsym : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP_pd.isHermitian.eq
  exact ⟨hlt1, P, L, W, hP_pd, h1, h2, h3, fun ξ w ↦
    kroneckerQuadForm_symm_dissipation_eq hPsym h1 h2 h3 ξ w⟩

private lemma exists_max_nyquist_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {δ : ℝ} (hSchur : A.IsSchurStable)
    (hNyq : ∀ θ : ℝ, (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ))
      (algebraMap ℝ ℂ ∘ b) (algebraMap ℝ ℂ ∘ c) (Complex.exp (θ * Complex.I))).re < 1 - δ) :
    ∃ M < 1 - δ, ∀ θ : ℝ, (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ))
      (algebraMap ℝ ℂ ∘ b) (algebraMap ℝ ℂ ∘ c) (Complex.exp (θ * Complex.I))).re ≤ M := by
  let D := Matrix.sisoDenomPoly A; let N := Matrix.sisoNumerPoly A b c
  let f : ℝ → ℝ := fun θ ↦ (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ))
    (algebraMap ℝ ℂ ∘ b) (algebraMap ℝ ℂ ∘ c) (Complex.exp (θ * Complex.I))).re
  have hf_cont : Continuous f := by
    have hfun : f = fun θ : ℝ ↦ ((N.map (algebraMap ℝ ℂ)).eval (Complex.exp (θ * Complex.I)) /
        (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (θ * Complex.I))).re := by
      ext θ; rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap]
      exact congrArg Complex.re (sisoTransferFun_complex_eq_aeval_div A b c
        (aeval_sisoDenomPoly_ne_zero_of_schur hSchur (by simp [Complex.norm_exp_ofReal_mul_I])))
    rw [hfun]; refine Complex.continuous_re.comp (Continuous.div
      ((N.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop))
      ((D.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop)) fun θ ↦ ?_)
    rw [Polynomial.eval_map_algebraMap]
    exact aeval_sisoDenomPoly_ne_zero_of_schur hSchur (by simp [Complex.norm_exp_ofReal_mul_I])
  obtain ⟨θ₀, _, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr Real.two_pi_pos.le) hf_cont.continuousOn
  refine ⟨f θ₀, hNyq θ₀, fun θ ↦ ?_⟩
  let φ : ℝ := Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi)
  have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨mul_nonneg (Int.fract_nonneg _)
    Real.two_pi_pos.le, (mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le
      Real.two_pi_pos.le).trans_eq (one_mul _)⟩
  have hθ_eq : (θ : ℂ) * Complex.I = (φ : ℂ) * Complex.I +
      ((⌊θ / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hr : θ = φ + (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
      dsimp [φ]; rw [Int.fract, sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne']; ring
    conv_lhs => rw [hr]
    push_cast; ring
  have hexp_eq : Complex.exp (θ * Complex.I) = Complex.exp (φ * Complex.I) := by
    rw [hθ_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simpa [f, hexp_eq] using hθ₀_max hφ_mem

private lemma steinSeries_dissipation_le {n H : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : Matrix n n ℝ} (hSchur : A.IsSchurStable) (b : n → ℝ) (ξ : n → H) (w : H) :
    let Q := Matrix.steinSeries A 1
    let q := (Aᵀ * Q) *ᵥ b
    let MQ := 2 * (∑ i : n, q i ^ 2) + |dotProduct b (Q *ᵥ b)| + 1
    MonotoneOperator.kroneckerQuadForm Q (MonotoneOperator.kroneckerAct A ξ + fun i ↦ b i • w) -
      MonotoneOperator.kroneckerQuadForm Q ξ ≤
      -(1 / 2 : ℝ) * (∑ i : n, ‖ξ i‖ ^ 2) + MQ * ‖w‖ ^ 2 := by
  intro Q q MQ
  have hQ_pd : Q.PosDef := hSchur.posDef_steinSeries Matrix.PosDef.one
  have hQ_sym : Qᵀ = Q := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ_pd.isHermitian.eq
  have hQ_stein : Aᵀ * Q * A - Q = -1 := by
    have hs := hSchur.steinLinearMap_steinSeries 1; rw [Matrix.steinLinearMap_apply] at hs
    exact neg_eq_iff_eq_neg.mp (by rw [← hs]; abel)
  rw [MonotoneOperator.kroneckerQuadForm_add_of_symm hQ_sym]
  have ht1 : MonotoneOperator.kroneckerQuadForm Q (MonotoneOperator.kroneckerAct A ξ) -
      MonotoneOperator.kroneckerQuadForm Q ξ = -(∑ i : n, ‖ξ i‖ ^ 2) := by
    rw [← MonotoneOperator.kroneckerQuadForm_transpose_mul_mul Q A ξ,
      ← MonotoneOperator.kroneckerQuadForm_sub_matrix, hQ_stein,
      MonotoneOperator.kroneckerQuadForm_neg_matrix, MonotoneOperator.kroneckerQuadForm_one]
  have ht2 : ∑ i : n,
      inner ℝ (MonotoneOperator.kroneckerAct Q (MonotoneOperator.kroneckerAct A ξ) i) (b i • w) =
      ∑ i : n, q i * inner ℝ (ξ i) w := by
    rw [← MonotoneOperator.kroneckerAct_mul, MonotoneOperator.sum_inner_kroneckerAct_left,
      Matrix.transpose_mul, hQ_sym]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [MonotoneOperator.kroneckerAct_apply, inner_sum]
      simp only [q, Matrix.mulVec, dotProduct, inner_smul_right, Finset.sum_mul, mul_assoc]
  have ht3 : MonotoneOperator.kroneckerQuadForm Q (fun i ↦ b i • w) =
      dotProduct b (Q *ᵥ b) * ‖w‖ ^ 2 := by
    rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcross : 2 * ∑ i : n, q i * inner ℝ (ξ i) w ≤
      (1 / 2 : ℝ) * (∑ i : n, ‖ξ i‖ ^ 2) + (2 * ∑ i : n, q i ^ 2) * ‖w‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs : q i * inner ℝ (ξ i) w ≤ |q i| * (‖ξ i‖ * ‖w‖) := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (ξ i) w) (abs_nonneg _)
    nlinarith [sq_nonneg (‖ξ i‖ - 2 * |q i| * ‖w‖), sq_abs (q i), hcs]
  have hbb : dotProduct b (Q *ᵥ b) * ‖w‖ ^ 2 ≤ |dotProduct b (Q *ᵥ b)| * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have ht2' : (∑ i : n, inner ℝ (∑ j : n, Q i j • ∑ j_1 : n, A j j_1 • ξ j_1) (b i • w)) =
      ∑ i : n, q i * inner ℝ (ξ i) w := ht2
  dsimp [MQ]; linarith [ht1, ht2', ht3, hcross, hbb, sq_nonneg ‖w‖]

/-- **Strict discrete-time positive-real KYP lemma**: under Schur stability, minimality, and the
strict Nyquist inequality `Re G(e^{iθ}) < 1 - δ` for all `θ : ℝ` (`n > 0`), one has `δ < 1` and
there exist `P.PosDef` and a uniform slack `η > 0` certifying strict quadratic dissipation in both
state and input on every real inner product space `H`. -/
theorem discretePositiveRealKYP_strict {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ} {δ : ℝ}
    (hSchur : A.IsSchurStable)
    (hCtrl : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hObs : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hNyq : ∀ θ : ℝ, (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ))
      (algebraMap ℝ ℂ ∘ b) (algebraMap ℝ ℂ ∘ c)
      (Complex.exp (θ * Complex.I))).re < 1 - δ) :
    δ < 1 ∧ ∃ (P : Matrix (Fin n) (Fin n) ℝ) (η : ℝ), P.PosDef ∧ 0 < η ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ξ : Fin n → H) (w : H),
        let ξ' := MonotoneOperator.kroneckerAct A ξ + fun i ↦ b i • w
        let y := ∑ j : Fin n, c j • ξ j
        MonotoneOperator.kroneckerQuadForm P ξ' - MonotoneOperator.kroneckerQuadForm P ξ ≤
          2 * inner ℝ w (w - y) - 2 * δ * ‖w‖ ^ 2 - η * (∑ i : Fin n, ‖ξ i‖ ^ 2 + ‖w‖ ^ 2) := by
  obtain ⟨M, hM_lt, hM_le⟩ := exists_max_nyquist_lt hSchur hNyq
  let ε : ℝ := (1 - δ - M) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨hlt1, P₀, L₀, W₀, hP₀_pd, h1, h2, h3⟩ :=
    discretePositiveRealKYP_matrix (δ := δ + ε) hn hSchur hCtrl hObs fun θ ↦
      (hM_le θ).trans (by dsimp [ε]; linarith)
  have hP₀_sym : P₀ᵀ = P₀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP₀_pd.isHermitian.eq
  let Q := Matrix.steinSeries A 1
  have hQ_pd : Q.PosDef := hSchur.posDef_steinSeries Matrix.PosDef.one
  let q := (Aᵀ * Q) *ᵥ b
  let MQ := 2 * (∑ i : Fin n, q i ^ 2) + |dotProduct b (Q *ᵥ b)| + 1
  have hMQ : 0 < MQ := by positivity
  let ε₁ := min (ε / MQ) 1; have hε₁_pos : 0 < ε₁ := lt_min (div_pos hε hMQ) zero_lt_one
  have hε₁_MQ : ε₁ * MQ ≤ ε := (mul_le_mul_of_nonneg_right (min_le_left _ _) hMQ.le).trans_eq
    (div_mul_cancel₀ ε hMQ.ne')
  let P := P₀ + ε₁ • Q
  have hP_pd : P.PosDef := hP₀_pd.add_posSemidef (hQ_pd.posSemidef.smul hε₁_pos.le)
  let η := min (ε₁ / 2) ε
  refine ⟨by linarith, P, η, hP_pd, lt_min (half_pos hε₁_pos) hε, fun {H} _ _ ξ w ↦ ?_⟩
  let ξ' := MonotoneOperator.kroneckerAct A ξ + fun i ↦ b i • w
  have hP₀_le := discreteKYPStorage_le hP₀_sym h1 h2 h3 ξ w
  have hQ_le := steinSeries_dissipation_le hSchur b ξ w
  have hP_split : MonotoneOperator.kroneckerQuadForm P ξ' - MonotoneOperator.kroneckerQuadForm P ξ =
      (MonotoneOperator.kroneckerQuadForm P₀ ξ' - MonotoneOperator.kroneckerQuadForm P₀ ξ) +
        ε₁ * (MonotoneOperator.kroneckerQuadForm Q ξ' -
          MonotoneOperator.kroneckerQuadForm Q ξ) := by
    simp only [P, MonotoneOperator.kroneckerQuadForm_add_matrix,
      MonotoneOperator.kroneckerQuadForm_smul_matrix]; ring
  have hsum_nn : 0 ≤ ∑ i : Fin n, ‖ξ i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hη1 : η * ∑ i : Fin n, ‖ξ i‖ ^ 2 ≤ (ε₁ / 2) * ∑ i : Fin n, ‖ξ i‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hsum_nn
  have hη2 : η * ‖w‖ ^ 2 ≤ ε * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hε₁_le : ε₁ * (MonotoneOperator.kroneckerQuadForm Q ξ' -
      MonotoneOperator.kroneckerQuadForm Q ξ) ≤
      -(ε₁ / 2) * (∑ i : Fin n, ‖ξ i‖ ^ 2) + ε * ‖w‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hQ_le hε₁_pos.le
    have hbound : ε₁ * (-(1 / 2 : ℝ) * ∑ i : Fin n, ‖ξ i‖ ^ 2 + MQ * ‖w‖ ^ 2) ≤
        -(ε₁ / 2) * ∑ i : Fin n, ‖ξ i‖ ^ 2 + ε * ‖w‖ ^ 2 := by
      have hw : ε₁ * MQ * ‖w‖ ^ 2 ≤ ε * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hε₁_MQ (sq_nonneg _)
      linarith
    exact hmul.trans hbound
  linarith [hP_split, hP₀_le, hε₁_le, hη1, hη2]

end DiscreteKYP

/-! ### 3. Discrete-time Kronecker circle criterion -/

section CircleCriterion

private lemma kroneckerQuadForm_eq_gNormSq {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Fin k → H) :
    MonotoneOperator.kroneckerQuadForm G v = LinearMultistep.gNormSq G v := by
  rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, LinearMultistep.gNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_comm (v j) (v i)]

/-- **Discrete-time Kronecker circle criterion**: for any Schur-stable minimal SISO realization
`(A, b, c)` on `Fin n` (`n : ℕ`, including `n = 0`) satisfying the Nyquist bound
`Re G(e^{iθ}) ≤ 1 - δ` with `δ > 0`, there exists a constant `C₀ > 0` depending only on
`(A, b, c, δ)` such that for every real inner product space `H` and every trajectory
`ξ_{k+1} = (A ⊗ Id_H) ξ_k + b ⊗ w_k` in `[0, 1]`-sector feedback
`⟪w_k, w_k - ∑ j c_j ξ_{k,j}⟫_ℝ ≤ 0`:
1. `∑ k ∈ range N, ‖w_k‖² ≤ C₀ ∑ i, ‖ξ_{0,i}‖²` for every `N : ℕ`;
2. `k ↦ ‖w_k‖²` is summable with `∑' k, ‖w_k‖² ≤ C₀ ∑ i, ‖ξ_{0,i}‖²`;
3. the state energy is uniformly bounded: `∑ i, ‖ξ_{k,i}‖² ≤ C₀ ∑ i, ‖ξ_{0,i}‖²` for all `k`;
4. `w_k → 0` in `H` as `k → ∞`. -/
theorem discreteCircleCriterion_kronecker {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hSchur : A.IsSchurStable)
    (hCtrl : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hObs : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hNyq : ∀ θ : ℝ, (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ))
      (algebraMap ℝ ℂ ∘ b) (algebraMap ℝ ℂ ∘ c)
      (Complex.exp (θ * Complex.I))).re ≤ 1 - δ) :
    ∃ C₀ > 0, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (ξ : ℕ → Fin n → H) (w : ℕ → H),
      (∀ k : ℕ, ξ (k + 1) = MonotoneOperator.kroneckerAct A (ξ k) + fun i ↦ b i • w k) →
      (∀ k : ℕ, inner ℝ (w k) (w k - ∑ j : Fin n, c j • ξ k j) ≤ 0) →
      (∀ N : ℕ, ∑ k ∈ Finset.range N, ‖w k‖ ^ 2 ≤ C₀ * ∑ i : Fin n, ‖ξ 0 i‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ ‖w k‖ ^ 2) ∧
      (∑' k : ℕ, ‖w k‖ ^ 2 ≤ C₀ * ∑ i : Fin n, ‖ξ 0 i‖ ^ 2) ∧
      (∀ k : ℕ, ∑ i : Fin n, ‖ξ k i‖ ^ 2 ≤ C₀ * ∑ i : Fin n, ‖ξ 0 i‖ ^ 2) ∧
      Filter.Tendsto w Filter.atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun {H} _ _ ξ w _ hSector ↦ ?_⟩
    have hw0 : ∀ k : ℕ, w k = 0 := fun k ↦ by
      have hk := hSector k
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
        real_inner_self_eq_norm_sq] at hk
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [sq_nonneg ‖w k‖]) (norm_nonneg _))
    exact ⟨fun N ↦ by simp [hw0], by simp [hw0], by simp [hw0], fun _ ↦ by simp,
      tendsto_const_nhds.congr fun k ↦ (hw0 k).symm⟩
  · obtain ⟨_, P, L, W, hP_pd, h1, h2, h3⟩ :=
      discretePositiveRealKYP_matrix hn hSchur hCtrl hObs hNyq
    have hPsym : Pᵀ = P := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP_pd.isHermitian.eq
    obtain ⟨c_lo, hc_lo, hc_lo_le⟩ := LinearMultistep.exists_pos_le_gNormSq_of_posDef hP_pd
    obtain ⟨C_hi, hC_hi, hC_hi_le⟩ := LinearMultistep.exists_gNormSq_le_of_posDef hP_pd
    let C₀ : ℝ := max (C_hi / (2 * δ)) (C_hi / c_lo)
    refine ⟨C₀, lt_of_lt_of_le (div_pos hC_hi (by positivity)) (le_max_left _ _),
      fun {H} _ _ ξ w hDyn hSector ↦ ?_⟩
    have hstep (k : ℕ) : 2 * δ * ‖w k‖ ^ 2 ≤
        MonotoneOperator.kroneckerQuadForm P (ξ k) -
          MonotoneOperator.kroneckerQuadForm P (ξ (k + 1)) := by
      have hle := discreteKYPStorage_le (H := H) hPsym h1 h2 h3 (ξ k) (w k)
      rw [← hDyn k] at hle; linarith [hSector k]
    have hanti (N : ℕ) : MonotoneOperator.kroneckerQuadForm P (ξ N) ≤
        MonotoneOperator.kroneckerQuadForm P (ξ 0) := by
      induction N with
      | zero => exact le_rfl
      | succ k ih =>
        have hnn : 0 ≤ 2 * δ * ‖w k‖ ^ 2 := by positivity
        linarith [hstep k]
    have hpart (N : ℕ) : ∑ k ∈ Finset.range N, ‖w k‖ ^ 2 ≤ C₀ * ∑ i : Fin n, ‖ξ 0 i‖ ^ 2 := by
      have hsum : 2 * δ * ∑ k ∈ Finset.range N, ‖w k‖ ^ 2 ≤
          MonotoneOperator.kroneckerQuadForm P (ξ 0) -
            MonotoneOperator.kroneckerQuadForm P (ξ N) := by
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq ?_
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      have hV0_nn : 0 ≤ MonotoneOperator.kroneckerQuadForm P (ξ N) :=
        MonotoneOperator.kroneckerQuadForm_nonneg_of_posSemidef hP_pd.posSemidef (ξ N)
      have h0_le := (kroneckerQuadForm_eq_gNormSq P (ξ 0)).symm ▸ hC_hi_le (ξ 0)
      have hdiv :
          ∑ k ∈ Finset.range N, ‖w k‖ ^ 2 ≤ (C_hi / (2 * δ)) * ∑ i : Fin n, ‖ξ 0 i‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : 0 < 2 * δ)]
        linarith
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hsumm : Summable (fun k : ℕ ↦ ‖w k‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart
    have hstate (k : ℕ) : ∑ i : Fin n, ‖ξ k i‖ ^ 2 ≤ C₀ * ∑ i : Fin n, ‖ξ 0 i‖ ^ 2 := by
      have hlo := (kroneckerQuadForm_eq_gNormSq P (ξ k)).symm ▸ hc_lo_le (ξ k)
      have hhi := (kroneckerQuadForm_eq_gNormSq P (ξ 0)).symm ▸ hC_hi_le (ξ 0)
      have hdiv : ∑ i : Fin n, ‖ξ k i‖ ^ 2 ≤ (C_hi / c_lo) * ∑ i : Fin n, ‖ξ 0 i‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hc_lo]
        exact hlo.trans ((hanti k).trans hhi)
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have htend : Filter.Tendsto w Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| by
        simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
          (Real.continuous_sqrt.tendsto 0).comp hsumm.tendsto_atTop_zero
    exact ⟨hpart, hsumm, Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart, hstate, htend⟩

end CircleCriterion

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma finOne_sisoTransferFun_zero (c0 : ℝ) (z : ℂ) (hz : z ≠ 0) :
    Matrix.sisoTransferFun ((0 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ))
      (algebraMap ℝ ℂ ∘ fun _ : Fin 1 ↦ (1 : ℝ))
      (algebraMap ℝ ℂ ∘ fun _ : Fin 1 ↦ c0) z = (c0 : ℂ) * z⁻¹ := by
  have hinv : (z • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      (0 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ))⁻¹ =
      z⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := Matrix.inv_eq_right_inv <| by
    simp [smul_smul, inv_mul_cancel₀ hz]
  rw [Matrix.sisoTransferFun_def, hinv]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Positive boundary-attaining witness for `PaperLib.Dynamics.discretePositiveRealKYP`,
`PaperLib.Dynamics.discretePositiveRealKYP_strict`, and
`PaperLib.Dynamics.discreteCircleCriterion_kronecker`: for `n = 1`, `A = 0`, `b = 1`, `c = 1 / 4`,
the transfer function is `1 / (4 z)` with `max_θ Re G(e^{iθ}) = 1 / 4`, attaining the Nyquist
bound at `δ = 3 / 4` with explicit solution `P = (1 / 4) I₁`, `L = 1 / 2`, `W = -1 / 2`, and
satisfying the strict KYP theorem for `δ = 1 / 2`. -/
private theorem discretePositiveRealKYP_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let P : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
    let L : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let W : ℝ := -1 / 2
    A.IsSchurStable ∧
      A.IsControllable (Matrix.replicateCol (Fin 1) b) ∧
      A.IsObservable (Matrix.replicateRow (Fin 1) c) ∧
      (∀ θ : ℝ, (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ ∘ b)
        (algebraMap ℝ ℂ ∘ c) (Complex.exp (θ * Complex.I))).re ≤ 1 - (3 / 4 : ℝ)) ∧
      P.PosDef ∧
      Aᵀ * P * A - P = -(Matrix.vecMulVec L L) ∧
      (Aᵀ * P) *ᵥ b = -c - W • L ∧
      dotProduct b (P *ᵥ b) = 2 - 2 * (3 / 4 : ℝ) - W ^ 2 ∧
      (∃ P' η, P'.PosDef ∧ 0 < η ∧
        ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ξ : Fin 1 → H) (w : H),
          MonotoneOperator.kroneckerQuadForm P'
              (MonotoneOperator.kroneckerAct A ξ + fun i ↦ b i • w) -
            MonotoneOperator.kroneckerQuadForm P' ξ ≤
            2 * inner ℝ w (w - ∑ j, c j • ξ j) - 2 * (1 / 2 : ℝ) * ‖w‖ ^ 2 -
              η * (∑ i, ‖ξ i‖ ^ 2 + ‖w‖ ^ 2)) := by
  intro A b c P L W
  have hSchur : A.IsSchurStable := Matrix.isSchurStable_zero
  have hCtrl : A.IsControllable (Matrix.replicateCol (Fin 1) b) := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro x
    have hmul : Matrix.replicateCol (Fin 1) b *ᵥ (fun _ : Fin 1 ↦ x 0) = x := by
      ext i; fin_cases i; simp [b, Matrix.mulVec, dotProduct]
    rw [← hmul]; exact Matrix.mulVec_mem_reachableSubmodule A _ _
  have hObs : A.IsObservable (Matrix.replicateRow (Fin 1) c) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx
    have h0 : (1 / 4 : ℝ) * x 0 = 0 := by
      simpa [c, Matrix.mulVec, dotProduct] using congrFun (hx 0) 0
    have hx0 : x 0 = 0 := by linarith
    ext i; fin_cases i; exact hx0
  have hNyq34 : ∀ θ : ℝ, (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ ∘ b)
      (algebraMap ℝ ℂ ∘ c) (Complex.exp (θ * Complex.I))).re ≤ 1 - (3 / 4 : ℝ) := fun θ ↦ by
    rw [finOne_sisoTransferFun_zero (1 / 4) _ (Complex.exp_ne_zero _), ← Complex.exp_neg,
      show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]; linarith [Real.cos_le_one θ]
  have hP_pd : P.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have h1 : Aᵀ * P * A - P = -(Matrix.vecMulVec L L) := by
    ext i j; fin_cases i; fin_cases j; simp [A, P, L, Matrix.vecMulVec_apply]; norm_num
  have h2 : (Aᵀ * P) *ᵥ b = -c - W • L := by
    ext i; fin_cases i; simp [A, P, b, c, L, W]; norm_num
  have h3 : dotProduct b (P *ᵥ b) = 2 - 2 * (3 / 4 : ℝ) - W ^ 2 := by
    simp [b, P, W, dotProduct, Matrix.mulVec]; norm_num
  obtain ⟨_, P', η, hP'_pd, hη_pos, hstrict⟩ := discretePositiveRealKYP_strict (δ := (1 / 2 : ℝ))
    zero_lt_one hSchur hCtrl hObs fun θ ↦ (hNyq34 θ).trans_lt (by norm_num)
  exact ⟨hSchur, hCtrl, hObs, hNyq34, hP_pd, h1, h2, h3, P', η, hP'_pd, hη_pos,
    fun ξ w ↦ hstrict ξ w⟩

/-- Negative sharpness witnesses for `PaperLib.Dynamics.discretePositiveRealKYP` and
`PaperLib.Dynamics.discretePositiveRealKYP_strict`:
1. Violating the Nyquist condition (`A = 0, b = 1, c = 2, δ = 1 / 2`, where `Re G(1) = 2 > 1 / 2`)
   rules out any matrix `P` satisfying the discrete KYP dissipation inequality.
2. On the Nyquist boundary (`A = 0, b = 1, c = 1 / 4, δ = 3 / 4`, where `Re G(1) = 1 / 4 = 1 - δ`),
   no matrix `P` can satisfy the strict dissipation inequality of `discretePositiveRealKYP_strict`
   with any slack `η > 0`. -/
private theorem discretePositiveRealKYP_neg_witness :
    (let A : Matrix (Fin 1) (Fin 1) ℝ := 0
     let b : Fin 1 → ℝ := fun _ ↦ 1
     let c : Fin 1 → ℝ := fun _ ↦ 2
     let δ : ℝ := 1 / 2
     A.IsSchurStable ∧
       (1 - δ < (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ ∘ b)
         (algebraMap ℝ ℂ ∘ c) (Complex.exp ((0 : ℝ) * Complex.I))).re) ∧
       ¬ ∃ P : Matrix (Fin 1) (Fin 1) ℝ, ∀ (ξ : Fin 1 → ℝ) (w : ℝ),
         MonotoneOperator.kroneckerQuadForm P
             (MonotoneOperator.kroneckerAct A ξ + fun i ↦ b i • w) -
           MonotoneOperator.kroneckerQuadForm P ξ ≤
           2 * inner ℝ w (w - ∑ j, c j • ξ j) - 2 * δ * ‖w‖ ^ 2) ∧
    (let A : Matrix (Fin 1) (Fin 1) ℝ := 0
     let b : Fin 1 → ℝ := fun _ ↦ 1
     let c : Fin 1 → ℝ := fun _ ↦ 1 / 4
     let δ : ℝ := 3 / 4
     (Matrix.sisoTransferFun (A.map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ ∘ b)
         (algebraMap ℝ ℂ ∘ c) (Complex.exp ((0 : ℝ) * Complex.I))).re = 1 - δ ∧
       ¬ ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (η : ℝ), 0 < η ∧ ∀ (ξ : Fin 1 → ℝ) (w : ℝ),
         MonotoneOperator.kroneckerQuadForm P
             (MonotoneOperator.kroneckerAct A ξ + fun i ↦ b i • w) -
           MonotoneOperator.kroneckerQuadForm P ξ ≤
           2 * inner ℝ w (w - ∑ j, c j • ξ j) - 2 * δ * ‖w‖ ^ 2 -
             η * (∑ i, ‖ξ i‖ ^ 2 + ‖w‖ ^ 2)) := by
  refine ⟨⟨Matrix.isSchurStable_zero, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [finOne_sisoTransferFun_zero 2 1 one_ne_zero, inv_one, mul_one]; norm_num
  · rintro ⟨P, hP⟩; have hval := hP (fun _ ↦ 1) 1
    rw [show MonotoneOperator.kroneckerAct (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : ℝ)) +
      (fun _ ↦ (1 : ℝ) • (1 : ℝ)) = fun _ ↦ 1 by ext i; simp, sub_self] at hval
    norm_num at hval
  · simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [finOne_sisoTransferFun_zero (1 / 4) 1 one_ne_zero, inv_one, mul_one]; norm_num
  · rintro ⟨P, η, hη, hP⟩; have hval := hP (fun _ ↦ 1) 1
    rw [show MonotoneOperator.kroneckerAct (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : ℝ)) +
      (fun _ ↦ (1 : ℝ) • (1 : ℝ)) = fun _ ↦ 1 by ext i; simp, sub_self] at hval
    norm_num at hval; linarith

end Witnesses

end PaperLib.Dynamics

end
