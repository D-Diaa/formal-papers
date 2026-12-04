module

public import PaperLib.Probability.MarkovChain.GroupWalkMixing
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous-Time Heat Kernel for Symmetric Finite-Group Random Walks

Spectral and analytic infrastructure for the continuous-time heat kernel
$H_t(x) = \sum_i e^{-t(1 - \lambda_i)} b_i(x) b_i(1)$ of a symmetric right-invariant random walk on
a finite group $G$. Provides trace-power identities, discrete-to-heat-kernel eigenvalue comparison,
Cauchy–Schwarz ball-average estimates, and the heat-kernel Dirichlet dissipation identity used by
`PaperLib.Probability.MarkovChain.ModerateGrowthMixing`.

## Main declarations

- `walkHeatKernel`: spectral heat kernel $H_t(x) = \sum_i e^{-t(1 - \lambda_i)} b_i(x) b_i(1)$.
- `trace_groupWalkMatrix_pow`: spectral trace identity
  $\sum_i \lambda_i^n = |G|\,\nu^{\star n}(1)$.
- `sum_eig_pow_le_two_mul_heat`: lazy binomial comparison
  $\sum_i \lambda_i^{2m} \le 2 \sum_i e^{-m(1 - \lambda_i)}$.
- `heatKernel_identities`: nonnegativity, unit mean, $\ell^2(\pi)$ norm identity, and Dirichlet
  energy dissipation identity for $H_t$.
- `heatKernel_u_deriv_and_anti`: derivative and antitonicity of
  $u(t) = \sum_i e^{-2t(1 - \lambda_i)}$.
- `exists_trivial_eigenvalue_and_gap`: isolation of the unique trivial eigenvalue
  $\lambda_{i_0} = 1$ with spectral gap bound $\lambda_i \le 1 - L / \Delta^2$ for $i \ne i_0$.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Spectral trace, L2-to-TV, and ball-average auxiliaries -/

section HeatKernelAux
variable {G : Type*} [Group G] [Fintype G]

/-- Row-sum invariance for multiplication by `groupWalkMatrix ν`. -/
lemma sum_mulVec_groupWalkMatrix {ν : G → ℝ} (hν : IsProbDist ν) (f : G → ℝ) :
    ∑ x : G, (groupWalkMatrix ν *ᵥ f) x = ∑ x : G, f x := by
  simp_rw [← walkStepOp_eq_mulVec]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, show ∀ s : G, ∑ x : G, f (s * x) = ∑ y : G, f y from
    fun s ↦ Equiv.sum_comp (Equiv.mulLeft s) f, ← Finset.sum_mul, hν.sum_eq_one, one_mul]

/-- Iterated eigenvector equation for powers of `groupWalkMatrix ν`. -/
lemma mulVec_eig_pow [DecidableEq G] {ν : G → ℝ} {e : G → ℝ} {lam : ℝ}
    (heig : groupWalkMatrix ν *ᵥ e = lam • e) (n : ℕ) :
    groupWalkMatrix ν ^ n *ᵥ e = (lam ^ n) • e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ',
      mul_comm]

/-- Cauchy–Schwarz bound from centered $\ell^2(\pi)$ norm to total-variation distance. -/
lemma tvDistVec_le_half_sqrt_l2Sq (μ : G → ℝ) :
    tvDistVec μ (TauCeti.uniformProb G) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ((Fintype.card G : ℝ) * μ x - 1) ^ 2) := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [tvDistVec_apply]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun _ ↦ (1 : ℝ)) (fun x ↦ |μ x - TauCeti.uniformProb G x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have heq : (Fintype.card G : ℝ) * ∑ x : G, (μ x - TauCeti.uniformProb G x) ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ((Fintype.card G : ℝ) * μ x - 1) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [TauCeti.uniformProb_apply]; field_simp [hcard.ne']
  rw [heq] at hcs
  exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm.le.trans
    (Real.sqrt_le_sqrt hcs)

/-- Centered $\ell^2(\pi)$ identity $|G|^{-1} \sum_x (|G|\nu^{\star k}(x) - 1)^2 =
|G|\nu^{\star(2k)}(1) - 1$ for symmetric walks. -/
lemma l2Sq_sub_one_eq_card_mul_two_mul [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (hsym : ∀ s : G, ν s⁻¹ = ν s) (k : ℕ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ((Fintype.card G : ℝ) * TauCeti.groupConvPow ν k x - 1) ^ 2 =
      (Fintype.card G : ℝ) * TauCeti.groupConvPow ν (2 * k) 1 - 1 := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [groupConvPow_two_mul_one hsym k]
  simp_rw [show ∀ x : G, ((Fintype.card G : ℝ) * TauCeti.groupConvPow ν k x - 1) ^ 2 =
    (Fintype.card G : ℝ) ^ 2 * (TauCeti.groupConvPow ν k x) ^ 2 -
      2 * (Fintype.card G : ℝ) * TauCeti.groupConvPow ν k x + 1 from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    (TauCeti.isProbDist_groupConvPow hν k).sum_eq_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  field_simp [hcard.ne']; ring

/-- Even return probabilities $m \mapsto \nu^{\star(2m)}(1)$ are antitone for symmetric walks. -/
theorem groupConvPow_two_mul_one_anti [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (hsym : ∀ s : G, ν s⁻¹ = ν s) : Antitone (fun m ↦ TauCeti.groupConvPow ν (2 * m) 1) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [groupConvPow_two_mul_one hsym (m + 1), groupConvPow_two_mul_one hsym m]
  let f := TauCeti.groupConvPow ν m
  have hpt : ∀ x : G, (TauCeti.groupConvPow ν (m + 1) x) ^ 2 ≤ ∑ s : G, ν s * (f (s * x)) ^ 2 :=
    fun x ↦ by
      rw [show TauCeti.groupConvPow ν (m + 1) x = ∑ s : G, ν s * f (s * x) by
        rw [TauCeti.groupConvPow_succ, TauCeti.groupConv_apply, ← Equiv.sum_comp (Equiv.inv G)]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [f, hsym s]]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
        (fun s ↦ Real.sqrt (ν s)) (fun s ↦ Real.sqrt (ν s) * f (s * x))
      rw [show ∑ s : G, Real.sqrt (ν s) * (Real.sqrt (ν s) * f (s * x)) = ∑ s : G, ν s * f (s * x)
            from Finset.sum_congr rfl fun s _ ↦ by
              rw [← mul_assoc, Real.mul_self_sqrt (hν.nonneg s)],
        show ∑ s : G, (Real.sqrt (ν s)) ^ 2 = 1 by
          simp_rw [Real.sq_sqrt (hν.nonneg _)]; exact hν.sum_eq_one,
        show ∑ s : G, (Real.sqrt (ν s) * f (s * x)) ^ 2 = ∑ s : G, ν s * (f (s * x)) ^ 2 from
          Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hν.nonneg s)],
        one_mul] at hcs
      exact hcs
  refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans_eq ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, show ∀ s : G, ∑ x : G, (f (s * x)) ^ 2 = ∑ z : G, (f z) ^ 2 from
    fun s ↦ Equiv.sum_comp (Equiv.mulLeft s) (fun z ↦ (f z) ^ 2),
    ← Finset.sum_mul, hν.sum_eq_one, one_mul]; rfl

/-- Spectral trace identity $\sum_i \lambda_i^n = |G|\,\nu^{\star n}(1)$ for a Hermitian group
walk matrix. -/
theorem trace_groupWalkMatrix_pow [DecidableEq G] (ν : G → ℝ)
    (hHerm : (groupWalkMatrix ν).IsHermitian) (n : ℕ) :
    ∑ i : G, hHerm.eigenvalues i ^ n = (Fintype.card G : ℝ) * TauCeti.groupConvPow ν n 1 := by
  set U : Matrix G G ℝ := (hHerm.eigenvectorUnitary : Matrix G G ℝ)
  have hU_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
  have hmul_U : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
  have hspec : groupWalkMatrix ν = U * Matrix.diagonal hHerm.eigenvalues * star U := by
    simpa [U, RCLike.ofReal_real_eq_id] using hHerm.spectral_theorem
  have hpow_spec : ∀ k : ℕ, groupWalkMatrix ν ^ k =
      U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i ^ k) * star U := fun k ↦ by
    induction k with
    | zero => simp [pow_zero, hmul_U]
    | succ k ih =>
      calc groupWalkMatrix ν ^ (k + 1) = groupWalkMatrix ν ^ k * groupWalkMatrix ν := pow_succ _ _
        _ = (U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i ^ k) * star U) *
              (U * Matrix.diagonal hHerm.eigenvalues * star U) := by
              rw [ih]; exact congrArg (_ * ·) hspec
        _ = U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i ^ (k + 1)) * star U := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (star U) U, hU_mul, Matrix.one_mul,
                ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
              simp [pow_succ]
  have htr1 : Matrix.trace (groupWalkMatrix ν ^ n) =
      (Fintype.card G : ℝ) * TauCeti.groupConvPow ν n 1 := by
    rw [Matrix.trace]
    simp_rw [show ∀ x : G, Matrix.diag (groupWalkMatrix ν ^ n) x = TauCeti.groupConvPow ν n 1 from
      fun x ↦ by
        rw [Matrix.diag_apply, groupWalkMatrix_pow_eq, groupWalkMatrix_apply, mul_inv_cancel],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← htr1, hpow_spec n, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal]

/-- Binomial lazy-walk comparison $\sum_i \lambda_i^{2m} \le 2 \sum_i e^{-m(1 - \lambda_i)}$
when all eigenvalues satisfy $\lambda_i \ge -1$. -/
theorem sum_eig_pow_le_two_mul_heat [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (hsym : ∀ s : G, ν s⁻¹ = ν s) (hHerm : (groupWalkMatrix ν).IsHermitian)
    (hev_lb : ∀ i : G, -1 ≤ hHerm.eigenvalues i) (m : ℕ) :
    ∑ i : G, hHerm.eigenvalues i ^ (2 * m) ≤
      2 * ∑ i : G, Real.exp (-(m : ℝ) * (1 - hHerm.eigenvalues i)) := by
  let ev := hHerm.eigenvalues
  have hhalf : ∀ i : G, ((1 + ev i) / 2) ^ (2 * m) ≤ Real.exp (-(m : ℝ) * (1 - ev i)) := fun i ↦ by
    calc ((1 + ev i) / 2) ^ (2 * m)
        ≤ (Real.exp (-((1 - ev i) / 2))) ^ (2 * m) :=
          pow_le_pow_left₀ (by linarith [hev_lb i])
            (by linarith [Real.add_one_le_exp (-((1 - ev i) / 2))]) (2 * m)
      _ = Real.exp (-(m : ℝ) * (1 - ev i)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hbinom : ∑ i : G, ((1 + ev i) / 2) ^ (2 * m) =
      (1 / 2 : ℝ) ^ (2 * m) * ∑ j ∈ Finset.range (2 * m + 1),
        ((2 * m).choose j : ℝ) * ((Fintype.card G : ℝ) * TauCeti.groupConvPow ν j 1) := by
    simp_rw [← trace_groupWalkMatrix_pow ν hHerm, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (1 + ev i) / 2 = (1 / 2 : ℝ) * (ev i + 1) by ring, mul_pow, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [ev]; ring
  rcases eq_or_ne m 0 with rfl | hm
  · simp; linarith [show (0 : ℝ) ≤ Fintype.card G from Nat.cast_nonneg _]
  let S := Finset.range (2 * m + 1)
  have heven : 2 * ∑ j ∈ S.filter Even, ((2 * m).choose j : ℝ) = (2 : ℝ) ^ (2 * m) := by
    have hplus : (2 : ℝ) ^ (2 * m) = ∑ j ∈ S, ((2 * m).choose j : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_pow]; simp [S]
    have hminus : (0 : ℝ) = ∑ j ∈ S, ((2 * m).choose j : ℝ) * (-1 : ℝ) ^ j := by
      have h := add_pow (-1 : ℝ) 1 (2 * m)
      rw [show (-1 : ℝ) + 1 = 0 by norm_num, zero_pow (by omega)] at h
      simpa [S, mul_comm] using h
    rw [Finset.mul_sum, Finset.sum_filter, show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m) + 0 by ring,
      hplus]; conv_rhs => rw [hminus]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rcases Nat.even_or_odd j with hj | hj
      · rw [ite_eq_left hj, hj.neg_one_pow]; ring
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hj), hj.neg_one_pow]; ring
  have hge : (∑ j ∈ S.filter Even, ((2 * m).choose j : ℝ)) *
      ((Fintype.card G : ℝ) * TauCeti.groupConvPow ν (2 * m) 1) ≤
      ∑ j ∈ S, ((2 * m).choose j : ℝ) * ((Fintype.card G : ℝ) * TauCeti.groupConvPow ν j 1) := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun j hj ↦ by
      rcases (Finset.mem_filter.mp hj).2 with ⟨r, rfl⟩
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; rw [← two_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (groupConvPow_two_mul_one_anti hν hsym (by omega)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          ((TauCeti.isProbDist_groupConvPow hν j).nonneg 1)))
  have hlazy : ∑ i : G, ev i ^ (2 * m) ≤ 2 * ∑ i : G, ((1 + ev i) / 2) ^ (2 * m) := by
    rw [trace_groupWalkMatrix_pow ν hHerm (2 * m), hbinom]
    calc (Fintype.card G : ℝ) * TauCeti.groupConvPow ν (2 * m) 1
        = ((1 / 2 : ℝ) * 2) ^ (2 * m) * ((Fintype.card G : ℝ) * TauCeti.groupConvPow ν (2 * m) 1) :=
            by norm_num
      _ = 2 * ((1 / 2 : ℝ) ^ (2 * m) * ((∑ j ∈ S.filter Even, ((2 * m).choose j : ℝ)) *
            ((Fintype.card G : ℝ) * TauCeti.groupConvPow ν (2 * m) 1))) := by
            rw [mul_pow, ← heven]; ring
      _ ≤ _ := by gcongr
  exact hlazy.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hhalf i) (by norm_num))

/-- Triangle-inequality step in $\ell^2(\pi)$: if $\|g\|_2^2 \le \frac{1}{4}\|f\|_2^2$, then
$\|f\|_2^2 \le 4\|f - g\|_2^2$. -/
lemma l2Sq_le_four_mul_sub_of_quarter {f g : G → ℝ}
    (hg : (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g x) ^ 2 ≤
      (1 / 4 : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2)) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2 ≤
      4 * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x - g x) ^ 2) := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hnn_d : 0 ≤ ∑ x : G, (f x - g x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn_g : 0 ≤ ∑ x : G, (g x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn_f : 0 ≤ ∑ x : G, (f x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross : ∑ x : G, (f x - g x) * g x ≤
      Real.sqrt (∑ x : G, (f x - g x) ^ 2) * Real.sqrt (∑ x : G, (g x) ^ 2) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans <| by
      simpa [Real.sqrt_mul hnn_d] using Real.sqrt_le_sqrt
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x ↦ f x - g x) g))
  have htri : Real.sqrt (∑ x : G, (f x) ^ 2) ≤
      Real.sqrt (∑ x : G, (f x - g x) ^ 2) + Real.sqrt (∑ x : G, (g x) ^ 2) := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    have hexp : ∑ x : G, (f x) ^ 2 = ∑ x : G, (f x - g x) ^ 2 +
        2 * ∑ x : G, (f x - g x) * g x + ∑ x : G, (g x) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, add_sq, Real.sq_sqrt hnn_d, Real.sq_sqrt hnn_g]; linarith
  have hg' : ∑ x : G, (g x) ^ 2 ≤ (1 / 4 : ℝ) * ∑ x : G, (f x) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hg hcard.le
    rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul] at this
    rwa [show (Fintype.card G : ℝ) * ((1 / 4 : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2)) =
      (1 / 4 : ℝ) * ∑ x : G, (f x) ^ 2 by field_simp [hcard.ne']] at this
  have hgsqrt : Real.sqrt (∑ x : G, (g x) ^ 2) ≤ (1 / 2 : ℝ) * Real.sqrt (∑ x : G, (f x) ^ 2) :=
    (Real.sqrt_le_sqrt hg').trans_eq <| by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (show Real.sqrt (∑ x : G, (f x) ^ 2) ≤ 2 * Real.sqrt (∑ x : G, (f x - g x) ^ 2) by linarith) 2
  rw [Real.sq_sqrt hnn_f, mul_pow, Real.sq_sqrt hnn_d] at hsq
  linarith [mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hcard.le)]

/-- $\ell^2(\pi)$ upper bound for Cayley ball averages of a nonnegative unit-mean function. -/
lemma ballAvg_l2_sq_le [DecidableEq G] {S : Finset G} (h1 : (1 : G) ∈ S) (r : ℕ)
    {f : G → ℝ} (hf_nn : ∀ x : G, 0 ≤ f x) (hf_mean : (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x = 1) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G,
        ((cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r, f (y * x)) ^ 2 ≤
      (Fintype.card G : ℝ) / (cayleyGrowth S r : ℝ) := by
  let fr : G → ℝ := fun x ↦ (cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r, f (y * x)
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hVr : (0 : ℝ) < cayleyGrowth S r :=
    Nat.cast_pos.mpr <| Finset.card_pos.mpr ⟨1, one_mem_cayleyPow h1 r⟩
  have hsum_f : ∑ z : G, f z = (Fintype.card G : ℝ) := by
    have := congrArg ((Fintype.card G : ℝ) * ·) hf_mean
    rwa [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul, mul_one] at this
  have hfr_le : ∀ x : G, fr x ≤ (Fintype.card G : ℝ) / (cayleyGrowth S r : ℝ) := fun x ↦ by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ hf_nn _).trans_eq
        (Equiv.sum_comp (Equiv.mulRight x) f)).trans_eq hsum_f) (inv_nonneg.mpr hVr.le)
  have hfr_sum : (Fintype.card G : ℝ)⁻¹ * ∑ x : G, fr x = 1 := by
    simp_rw [fr, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [show ∀ y : G, ∑ x : G, f (y * x) = ∑ z : G, f z from
      fun y ↦ Equiv.sum_comp (Equiv.mulLeft y) f, Finset.sum_const, nsmul_eq_mul]
    change (Fintype.card G : ℝ)⁻¹ *
      ((cayleyGrowth S r : ℝ)⁻¹ * ((cayleyGrowth S r : ℝ) * ∑ z : G, f z)) = 1
    rw [← mul_assoc (cayleyGrowth S r : ℝ)⁻¹, inv_mul_cancel₀ hVr.ne', one_mul, hf_mean]
  calc (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (fr x) ^ 2
      ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ((Fintype.card G : ℝ) / (cayleyGrowth S r : ℝ)) * fr x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hfr_le x)
            (mul_nonneg (inv_nonneg.mpr hVr.le) (Finset.sum_nonneg fun _ _ ↦ hf_nn _)))
          (inv_nonneg.mpr hcard.le)
    _ = (Fintype.card G : ℝ) / (cayleyGrowth S r : ℝ) := by
        rw [← Finset.mul_sum, mul_left_comm, hfr_sum, mul_one]

/-- Jensen / Cauchy–Schwarz bound for the $\ell^2(\pi)$ distance from $f$ to its Cayley ball
average. -/
lemma ballAvg_sub_sq_le [DecidableEq G] {S : Finset G} (h1 : (1 : G) ∈ S) (r : ℕ)
    (f : G → ℝ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G,
        (f x - (cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r, f (y * x)) ^ 2 ≤
      (cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r,
        ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f (y * x) - f x) ^ 2) := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hVr : (0 : ℝ) < cayleyGrowth S r :=
    Nat.cast_pos.mpr <| Finset.card_pos.mpr ⟨1, one_mem_cayleyPow h1 r⟩
  have hpt : ∀ x : G, (f x - (cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r, f (y * x)) ^ 2 ≤
      (cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r, (f (y * x) - f x) ^ 2 := fun x ↦ by
    have hdiff : f x - (cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r, f (y * x) =
        -(cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r, (f (y * x) - f x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← cayleyGrowth_def]
      field_simp [hVr.ne']; ring
    rw [hdiff, mul_pow, neg_sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (cayleyPow S r)
      (fun _ ↦ (1 : ℝ)) (fun y ↦ f (y * x) - f x)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← cayleyGrowth_def] at hcs
    exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hVr.ne'])
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt x)
    (inv_nonneg.mpr hcard.le)).trans_eq <| by
      rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]; ring

end HeatKernelAux

/-! ### 2. Continuous-time heat kernel and spectral gap isolation -/

section WalkHeatKernel
variable {G : Type*} [Group G] [Fintype G]

/-- Spectral continuous-time heat kernel
$H_t(x) = \sum_{i \in G} e^{-t(1 - \lambda_i)} b_i(x) b_i(1)$ of a symmetric random walk on $G$. -/
noncomputable def walkHeatKernel [DecidableEq G] {ν : G → ℝ}
    (hHerm : (groupWalkMatrix ν).IsHermitian) (t : ℝ) (x : G) : ℝ :=
  ∑ i : G, Real.exp (-t * (1 - hHerm.eigenvalues i)) *
    ((hHerm.eigenvectorBasis i).ofLp x * (hHerm.eigenvectorBasis i).ofLp 1)

lemma walkHeatKernel_def [DecidableEq G] {ν : G → ℝ}
    (hHerm : (groupWalkMatrix ν).IsHermitian) (t : ℝ) (x : G) :
    walkHeatKernel hHerm t x = ∑ i : G, Real.exp (-t * (1 - hHerm.eigenvalues i)) *
      ((hHerm.eigenvectorBasis i).ofLp x * (hHerm.eigenvectorBasis i).ofLp 1) := rfl

private lemma sum_eigBasis_mul [DecidableEq G] {ν : G → ℝ}
    (hHerm : (groupWalkMatrix ν).IsHermitian) (a c : G → ℝ) :
    ∑ x : G, (∑ i : G, a i * (hHerm.eigenvectorBasis i).ofLp x) *
      (∑ j : G, c j * (hHerm.eigenvectorBasis j).ofLp x) = ∑ i : G, a i * c i := by
  let b := hHerm.eigenvectorBasis
  have horth : ∀ i j : G, ∑ x : G, (b i).ofLp x * (b j).ofLp x = if i = j then 1 else 0 :=
    fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]
        have h2 : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i]; norm_num
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
        simpa [Real.norm_eq_abs, sq_abs, sq] using h2
      · rw [ite_eq_right hij]
        have h : ⟪b i, b j⟫ = 0 := b.orthonormal.2 hij
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h; simpa [mul_comm] using h
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  trans ∑ j : G, (a i * c j) * ∑ x : G, (b i).ofLp x * (b j).ofLp x
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp_rw [horth]; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Fundamental identities for `walkHeatKernel`: nonnegativity for $t \ge 0$, unit uniform mean,
$\ell^2(\pi)$ norm $\sum_i e^{-2t(1 - \lambda_i)}$, and Dirichlet dissipation identity. -/
theorem heatKernel_identities [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (hsym : ∀ s : G, ν s⁻¹ = ν s) (hHerm : (groupWalkMatrix ν).IsHermitian) :
    (∀ t ≥ 0, ∀ x : G, 0 ≤ walkHeatKernel hHerm t x) ∧
    (∀ t : ℝ, (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (Fintype.card G : ℝ) * walkHeatKernel hHerm t x =
      1) ∧
    (∀ t : ℝ, ∑ i : G, Real.exp (-2 * t * (1 - hHerm.eigenvalues i)) =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ((Fintype.card G : ℝ) * walkHeatKernel hHerm t x) ^ 2) ∧
    (∀ t : ℝ, ∑ i : G, (1 - hHerm.eigenvalues i) * Real.exp (-2 * t * (1 - hHerm.eigenvalues i)) =
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ∑ s : G, ν s * ((Fintype.card G : ℝ) * walkHeatKernel hHerm t (s * x) -
          (Fintype.card G : ℝ) * walkHeatKernel hHerm t x) ^ 2) := by
  let b := hHerm.eigenvectorBasis; let ev := hHerm.eigenvalues
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_entry : ∀ (n : ℕ) (x : G),
      TauCeti.groupConvPow ν n x = ∑ i : G, ev i ^ n * ((b i).ofLp x * (b i).ofLp 1) := by
    intro n x
    let e1 : EuclideanSpace ℝ G := WithLp.toLp 2 (Pi.single (1 : G) (1 : ℝ))
    have h1i : ∀ i : G, ⟪b i, e1⟫ = (b i).ofLp 1 := fun i ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (1 : G)]
      · simp [e1]
      · intro z _ hz; simp [e1, Pi.single_eq_of_ne hz]
      · intro h; exact absurd (Finset.mem_univ 1) h
    have he1_rep : (Pi.single (1 : G) (1 : ℝ) : G → ℝ) = ∑ i : G, (b i).ofLp 1 • (b i).ofLp := by
      ext z
      have hz := congrArg (fun w : EuclideanSpace ℝ G ↦ w.ofLp z) (b.sum_repr' e1).symm
      change (Pi.single (1 : G) (1 : ℝ) : G → ℝ) z = (∑ i : G, ⟪b i, e1⟫ • b i).ofLp z at hz
      rw [hz, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change (⟪b i, e1⟫ • b i).ofLp z = ((b i).ofLp 1 • (b i).ofLp) z; rw [h1i i]; rfl
    have hmul : (groupWalkMatrix ν ^ n *ᵥ Pi.single (1 : G) (1 : ℝ)) x =
        TauCeti.groupConvPow ν n x := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (1 : G)]
      · simp [groupWalkMatrix_pow_eq, groupWalkMatrix_apply, groupConvPow_symm hsym n x]
      · intro z _ hz; simp [Pi.single_eq_of_ne hz]
      · intro h; exact absurd (Finset.mem_univ 1) h
    rw [← hmul, he1_rep, Matrix.mulVec_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_smul, mulVec_eig_pow (hHerm.mulVec_eigenvectorBasis i) n, smul_smul,
        Pi.smul_apply, smul_eq_mul]; ring
  have hexp_hasSum : ∀ (t : ℝ) (c : G → ℝ), HasSum
      (fun n : ℕ ↦ ∑ i : G, ((t * ev i) ^ n / (n.factorial : ℝ)) * c i)
      (∑ i : G, Real.exp (t * ev i) * c i) := fun t c ↦ by
    refine hasSum_sum fun i _ ↦ ?_
    have h1 : HasSum (fun n : ℕ ↦ (t * ev i) ^ n / (n.factorial : ℝ)) (Real.exp (t * ev i)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (t * ev i)
    exact h1.mul_right (c i)
  have hH_tsum : ∀ (t : ℝ) (x : G), walkHeatKernel hHerm t x =
      Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * TauCeti.groupConvPow ν n x := by
    intro t x
    have hcongr : (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * TauCeti.groupConvPow ν n x) =
        fun n : ℕ ↦ ∑ i : G,
          ((t * ev i) ^ n / (n.factorial : ℝ)) * ((b i).ofLp x * (b i).ofLp 1) := by
      funext n; rw [hpow_entry n x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
    rw [hcongr, (hexp_hasSum t fun i ↦ (b i).ofLp x * (b i).ofLp 1).tsum_eq,
      walkHeatKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [ev, b]
    rw [show Real.exp (-t * (1 - hHerm.eigenvalues i)) =
        Real.exp (-t) * Real.exp (t * hHerm.eigenvalues i) by rw [← Real.exp_add]; congr 1; ring]
    ring
  have hcoeff : ∀ t' : ℝ, (Fintype.card G : ℝ) *
      ∑ i : G, Real.exp (t' * ev i) * ((b i).ofLp 1) ^ 2 =
      ∑ i : G, Real.exp (t' * ev i) := fun t' ↦ by
    have hs1 := (hexp_hasSum t' fun i ↦ ((b i).ofLp 1) ^ 2).mul_left (Fintype.card G : ℝ)
    have hs2 : HasSum (fun n : ℕ ↦ ∑ i : G, (t' * ev i) ^ n / (n.factorial : ℝ))
        (∑ i : G, Real.exp (t' * ev i)) := by simpa using hexp_hasSum t' (fun _ ↦ 1)
    refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
    have h1' : (Fintype.card G : ℝ) * ∑ i : G,
        ((t' * ev i) ^ n / (n.factorial : ℝ)) * ((b i).ofLp 1) ^ 2 =
        (t' ^ n / (n.factorial : ℝ)) * ((Fintype.card G : ℝ) * TauCeti.groupConvPow ν n 1) := by
      rw [hpow_entry n 1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, sq]; ring
    rw [h1', ← trace_groupWalkMatrix_pow ν hHerm n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
  have hH_nn : ∀ t ≥ 0, ∀ x : G, 0 ≤ walkHeatKernel hHerm t x := fun t ht x ↦ by
    rw [hH_tsum]
    exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n ↦ mul_nonneg (by positivity)
      ((TauCeti.isProbDist_groupConvPow hν n).nonneg x))
  have hH_mean : ∀ t : ℝ, (Fintype.card G : ℝ)⁻¹ *
      ∑ x : G, (Fintype.card G : ℝ) * walkHeatKernel hHerm t x = 1 := fun t ↦ by
    rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
    have hsumm : ∀ x : G, Summable (fun n : ℕ ↦
        (t ^ n / (n.factorial : ℝ)) * TauCeti.groupConvPow ν n x) := fun x ↦
      (hexp_hasSum t fun i ↦ (b i).ofLp x * (b i).ofLp 1).summable.congr fun n ↦ by
        rw [hpow_entry n x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
    simp_rw [hH_tsum, ← Finset.mul_sum]
    rw [← Summable.tsum_finsetSum fun x _ ↦ hsumm x]
    simp_rw [show ∀ n : ℕ, ∑ x : G, (t ^ n / (n.factorial : ℝ)) * TauCeti.groupConvPow ν n x =
      t ^ n / (n.factorial : ℝ) from fun n ↦ by
        rw [← Finset.mul_sum, (TauCeti.isProbDist_groupConvPow hν n).sum_eq_one, mul_one]]
    rw [show ∑' n : ℕ, t ^ n / (n.factorial : ℝ) = Real.exp t by
      rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp t).tsum_eq,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsplit : ∀ (t : ℝ) (i : G), Real.exp (-2 * t * (1 - ev i)) =
      Real.exp (-2 * t) * Real.exp ((2 * t) * ev i) := fun t i ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hH_l2 : ∀ t : ℝ, ∑ i : G, Real.exp (-2 * t * (1 - ev i)) =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ((Fintype.card G : ℝ) * walkHeatKernel hHerm t x) ^ 2 :=
    fun t ↦ by
      have h1 : ∑ x : G, (walkHeatKernel hHerm t x) ^ 2 =
          ∑ i : G, Real.exp (-2 * t * (1 - ev i)) * ((b i).ofLp 1) ^ 2 := by
        have hl : ∑ x : G, (walkHeatKernel hHerm t x) ^ 2 =
            ∑ x : G, (∑ i : G, Real.exp (-t * (1 - ev i)) * (b i).ofLp 1 * (b i).ofLp x) *
              (∑ j : G, Real.exp (-t * (1 - ev j)) * (b j).ofLp 1 * (b j).ofLp x) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [sq, walkHeatKernel]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
              dsimp [ev, b]; ring
        rw [hl, sum_eigBasis_mul hHerm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show Real.exp (-t * (1 - ev i)) * (b i).ofLp 1 *
              (Real.exp (-t * (1 - ev i)) * (b i).ofLp 1) =
              (Real.exp (-t * (1 - ev i)) * Real.exp (-t * (1 - ev i))) *
                ((b i).ofLp 1) ^ 2 by ring, ← Real.exp_add]; congr 2; ring
      have hl2 : (Fintype.card G : ℝ)⁻¹ *
          ∑ x : G, ((Fintype.card G : ℝ) * walkHeatKernel hHerm t x) ^ 2 =
          (Fintype.card G : ℝ) * ∑ x : G, (walkHeatKernel hHerm t x) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hcard.ne']
      rw [hl2, h1]
      have hL : (Fintype.card G : ℝ) *
          ∑ i : G, Real.exp (-2 * t * (1 - ev i)) * ((b i).ofLp 1) ^ 2 =
          Real.exp (-2 * t) * ((Fintype.card G : ℝ) *
            ∑ i : G, Real.exp ((2 * t) * ev i) * ((b i).ofLp 1) ^ 2) := by
        simp_rw [hsplit t, show ∀ i : G, Real.exp (-2 * t) * Real.exp (2 * t * ev i) *
          ((b i).ofLp 1) ^ 2 = Real.exp (-2 * t) * (Real.exp (2 * t * ev i) * ((b i).ofLp 1) ^ 2)
          from fun _ ↦ by ring, ← Finset.mul_sum]; ring
      have hR : ∑ i : G, Real.exp (-2 * t * (1 - ev i)) =
          Real.exp (-2 * t) * ∑ i : G, Real.exp ((2 * t) * ev i) := by
        simp_rw [hsplit t, ← Finset.mul_sum]
      rw [hL, hR, hcoeff (2 * t)]
  refine ⟨hH_nn, hH_mean, hH_l2, fun t ↦ ?_⟩
  let f : G → ℝ := fun x ↦ (Fintype.card G : ℝ) * walkHeatKernel hHerm t x
  rw [unifDirichlet_eq_inner_sub hν f]
  have hPf : ∀ x : G, ∑ s : G, ν s * f (s * x) =
      (Fintype.card G : ℝ) * ∑ i : G,
        ev i * Real.exp (-t * (1 - ev i)) * ((b i).ofLp x * (b i).ofLp 1) := fun x ↦ by
    rw [congrFun (walkStepOp_eq_mulVec ν f) x]
    have hf_eq : f = ∑ i : G,
        ((Fintype.card G : ℝ) * Real.exp (-t * (1 - ev i)) * (b i).ofLp 1) • (b i).ofLp := by
      ext z
      simp only [f, walkHeatKernel, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [ev, b]; ring
    rw [hf_eq, Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_smul, hHerm.mulVec_eigenvectorBasis i, smul_smul, Pi.smul_apply,
        smul_eq_mul]; dsimp [ev, b]; ring
  have hinner_eq : (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * (f x - ∑ s : G, ν s * f (s * x)) =
      (Fintype.card G : ℝ) * ∑ i : G, (1 - ev i) * Real.exp (-2 * t * (1 - ev i)) *
        ((b i).ofLp 1) ^ 2 := by
    have hdiff_x : ∀ x : G, f x * (f x - ∑ s : G, ν s * f (s * x)) = (Fintype.card G : ℝ) ^ 2 *
        ((∑ i : G, Real.exp (-t * (1 - ev i)) * (b i).ofLp 1 * (b i).ofLp x) *
          (∑ j : G, (1 - ev j) * Real.exp (-t * (1 - ev j)) * (b j).ofLp 1 * (b j).ofLp x)) :=
      fun x ↦ by
        rw [hPf x]; simp only [f, walkHeatKernel, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [show ∀ (a u v : ℝ), a * u * (a * v) = a ^ 2 * (u * v) from fun _ _ _ ↦ by ring]
        congr 1; congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [ev, b]; ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [ev, b]; ring
    simp_rw [hdiff_x, ← Finset.mul_sum]
    rw [sum_eigBasis_mul hHerm, ← mul_assoc,
      show (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ) ^ 2 = (Fintype.card G : ℝ) by
        field_simp [hcard.ne']]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show Real.exp (-t * (1 - ev i)) * (b i).ofLp 1 *
          ((1 - ev i) * Real.exp (-t * (1 - ev i)) * (b i).ofLp 1) =
          (1 - ev i) * (Real.exp (-t * (1 - ev i)) * Real.exp (-t * (1 - ev i))) *
            ((b i).ofLp 1) ^ 2 by ring, ← Real.exp_add]; congr 3; ring
  rw [hinner_eq]
  have hd1 : HasDerivAt (fun τ ↦ (Fintype.card G : ℝ) *
      ∑ i : G, Real.exp (τ * ev i) * ((b i).ofLp 1) ^ 2)
      ((Fintype.card G : ℝ) * ∑ i : G, ev i * Real.exp ((2 * t) * ev i) * ((b i).ofLp 1) ^ 2)
      (2 * t) :=
    (HasDerivAt.fun_sum fun i _ ↦ by
      simpa [mul_assoc, mul_comm] using
        (((hasDerivAt_id (2 * t)).mul_const (ev i)).exp).mul_const (((b i).ofLp 1) ^ 2)).const_mul _
  have hd2 : HasDerivAt (fun τ ↦ ∑ i : G, Real.exp (τ * ev i))
      (∑ i : G, ev i * Real.exp ((2 * t) * ev i)) (2 * t) :=
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id (2 * t)).mul_const (ev i)).exp
  have hdeq : (Fintype.card G : ℝ) *
      ∑ i : G, ev i * Real.exp ((2 * t) * ev i) * ((b i).ofLp 1) ^ 2 =
      ∑ i : G, ev i * Real.exp ((2 * t) * ev i) := by
    rw [funext hcoeff] at hd1; exact hd1.unique hd2
  have hcoeff' : (Fintype.card G : ℝ) *
      ∑ i : G, (1 - ev i) * Real.exp ((2 * t) * ev i) * ((b i).ofLp 1) ^ 2 =
      ∑ i : G, (1 - ev i) * Real.exp ((2 * t) * ev i) := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub]; rw [hcoeff (2 * t), hdeq]
  have hL' : (Fintype.card G : ℝ) *
      ∑ i : G, (1 - ev i) * Real.exp (-2 * t * (1 - ev i)) * ((b i).ofLp 1) ^ 2 =
      Real.exp (-2 * t) * ((Fintype.card G : ℝ) *
        ∑ i : G, (1 - ev i) * Real.exp ((2 * t) * ev i) * ((b i).ofLp 1) ^ 2) := by
    simp_rw [hsplit t, show ∀ i : G, (1 - ev i) * (Real.exp (-2 * t) * Real.exp (2 * t * ev i)) *
      ((b i).ofLp 1) ^ 2 = Real.exp (-2 * t) *
      ((1 - ev i) * Real.exp (2 * t * ev i) * ((b i).ofLp 1) ^ 2) from fun _ ↦ by ring,
      ← Finset.mul_sum]; ring
  have hR' : ∑ i : G, (1 - ev i) * Real.exp (-2 * t * (1 - ev i)) =
      Real.exp (-2 * t) * ∑ i : G, (1 - ev i) * Real.exp ((2 * t) * ev i) := by
    simp_rw [hsplit t, show ∀ i : G, (1 - ev i) * (Real.exp (-2 * t) * Real.exp (2 * t * ev i)) =
      Real.exp (-2 * t) * ((1 - ev i) * Real.exp (2 * t * ev i)) from fun _ ↦ by ring,
      ← Finset.mul_sum]
  rw [hL', hR', hcoeff']

/-- Derivative and antitonicity of the heat-kernel $\ell^2$ energy
$u(t) = \sum_i e^{-2t(1 - \lambda_i)}$. -/
theorem heatKernel_u_deriv_and_anti [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (hsym : ∀ s : G, ν s⁻¹ = ν s) (hHerm : (groupWalkMatrix ν).IsHermitian) :
    let u : ℝ → ℝ := fun t ↦ ∑ i : G, Real.exp (-2 * t * (1 - hHerm.eigenvalues i))
    (∀ t : ℝ, HasDerivAt u (-2 * ∑ i : G, (1 - hHerm.eigenvalues i) *
        Real.exp (-2 * t * (1 - hHerm.eigenvalues i))) t) ∧ Antitone u := by
  intro u
  have hderiv : ∀ t : ℝ, HasDerivAt u (-2 * ∑ i : G, (1 - hHerm.eigenvalues i) *
      Real.exp (-2 * t * (1 - hHerm.eigenvalues i))) t := fun t ↦ by
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (by simpa [mul_assoc, mul_comm] using
        ((hasDerivAt_id t).const_mul (-2 * (1 - hHerm.eigenvalues i))) :
          HasDerivAt (fun τ : ℝ ↦ -2 * τ * (1 - hHerm.eigenvalues i))
            (-2 * (1 - hHerm.eigenvalues i)) t).exp
    convert hsum using 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hderiv, antitone_of_deriv_nonpos (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_⟩
  rw [(hderiv t).deriv, (heatKernel_identities hν hsym hHerm).2.2.2 t]
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G,
      ν s * ((Fintype.card G : ℝ) * walkHeatKernel hHerm t (s * x) -
        (Fintype.card G : ℝ) * walkHeatKernel hHerm t x) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hν.nonneg _) (sq_nonneg _))
  linarith only [hnn]

/-- Isolation of the unique constant eigenmode $\lambda_{i_0} = 1$ with path-Poincaré upper bound
$\lambda_i \le 1 - L / \Delta^2$ for all $i \ne i_0$. -/
theorem exists_trivial_eigenvalue_and_gap [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (h1 : (1 : G) ∈ walkSupport ν) (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s)
    (hΔ1 : 1 ≤ cayleyDiameter (walkSupport ν))
    (hHerm : (groupWalkMatrix ν).IsHermitian) :
    ∃ i₀ : G, hHerm.eigenvalues i₀ = 1 ∧
      ∀ i : G, i ≠ i₀ →
        hHerm.eigenvalues i ≤ 1 - L / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 := by
  let b := hHerm.eigenvectorBasis; let ev := hHerm.eigenvalues
  have hΔ_pos : (0 : ℝ) < cayleyDiameter (walkSupport ν) := Nat.cast_pos.mpr hΔ1
  have hb_ne : ∀ i : G, (b i).ofLp ≠ 0 := fun i h0 ↦ by
    have hn := b.orthonormal.1 i
    have hzero : b i = 0 := by ext x; exact congrFun h0 x
    rw [hzero, norm_zero] at hn; norm_num at hn
  have hex : ∃ i₀ : G, ∀ x y : G, (b i₀).ofLp x = (b i₀).ofLp y := by
    by_contra hnc; push Not at hnc
    let ones : EuclideanSpace ℝ G := WithLp.toLp 2 (fun _ : G ↦ (1 : ℝ))
    have hsum_pos : 0 < ∑ i : G, ⟪b i, ones⟫ ^ 2 := by
      rw [b.sum_sq_inner_right ones, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simpa [ones, Real.norm_eq_abs] using
        (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card G)
    obtain ⟨i, hi⟩ : ∃ i : G, ⟪b i, ones⟫ ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum_pos
    have h1' : ev i * ∑ x : G, (b i).ofLp x = ∑ x : G, (b i).ofLp x := by
      have hsum := sum_mulVec_groupWalkMatrix hν (b i).ofLp
      rw [hHerm.mulVec_eigenvectorBasis i] at hsum
      simpa [ev, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using hsum
    have hinner : ⟪b i, ones⟫ = ∑ x : G, (b i).ofLp x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [ones]
    rw [← hinner] at h1'
    have hev1 : ev i = 1 := mul_right_cancel₀ hi (by linarith only [h1'])
    have hle := eigenvalue_le_one_sub_div_sq_diameter hν h1 hgen hL hνL
      (hHerm.mulVec_eigenvectorBasis i) (hnc i)
    have hα : 0 < L / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 := by positivity
    linarith only [hle, hev1, hα]
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, ?_, fun i hne ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp (hb_ne i₀)
    have heig := congrFun (hHerm.mulVec_eigenvectorBasis i₀) x₀
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    have hrow : ∑ y : G, groupWalkMatrix ν x₀ y * (b i₀).ofLp y = (b i₀).ofLp x₀ := by
      rw [Finset.sum_congr rfl fun y _ ↦ by rw [hi₀ y x₀], ← Finset.sum_mul,
        sum_groupWalkMatrix_row hν x₀, one_mul]
    rw [hrow] at heig; exact mul_right_cancel₀ hx₀ (by linarith only [heig])
  · refine eigenvalue_le_one_sub_div_sq_diameter hν h1 hgen hL hνL
      (hHerm.mulVec_eigenvectorBasis i) ?_
    by_contra hconst; push Not at hconst
    have horth : ⟪b i, b i₀⟫ = 0 := b.orthonormal.2 hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp (hb_ne i)
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp (hb_ne i₀)
    have hprod : ∑ x : G, (b i₀).ofLp x * star (b i).ofLp x =
        (Fintype.card G : ℝ) * ((b i₀).ofLp y₀ * (b i).ofLp x₀) := by
      rw [Finset.sum_congr rfl fun x _ ↦ by rw [star_trivial, hi₀ x y₀, hconst x x₀],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hprod] at horth
    exact mul_ne_zero (Nat.cast_pos.mpr Fintype.card_pos).ne' (mul_ne_zero hy₀ hx₀) horth

end WalkHeatKernel

end ProbabilityTheory
