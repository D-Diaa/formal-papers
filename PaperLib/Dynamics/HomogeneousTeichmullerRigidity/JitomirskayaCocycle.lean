module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import PaperLib.Analysis.Spectral.JacobiOperator.Transfer
import PaperLib.Analysis.Spectral.TransferCocycle.Lyapunov
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Cocycle, Equidistribution, and Dirichlet Polynomial Estimates for Almost Mathieu

This helper module establishes the core (under standard Lean axioms) cocycle and finite-volume
determinant estimates
for the supercritical Almost Mathieu operator ($\lambda > 1$):

1. **Herman's subharmonicity lower bound**: $L(\alpha, A_{\lambda, E, 0}) \ge \log \lambda$ via
   Jensen's formula applied to the polynomial cocycle $B_n(w)$ on the unit disk.
2. **Weyl uniform equidistribution**: uniform convergence of Birkhoff averages
   $\frac{1}{N} \sum_{r=0}^{N-1} g(t + r\beta) \to \int_0^1 g$ for any irrational $\beta$ and
   continuous $1$-periodic $g : \mathbb{R} \to \mathbb{R}$.
3. **Uniform upper bound**: for every $\eta > 0$, $\|M_m(\theta)\| \le C_\eta e^{(L+\eta)m}$
   and $|P_m(\theta)| \le C_\eta e^{(L+\eta)m}$ uniformly in $m \in \mathbb{N}$ and $\theta$.
4. **Supremum lower bound**: for every $k \ge 2$, some $m \in \{k-2, k-1, k\}$ and $\varphi$
   satisfy $|P_m(\varphi)| \ge \frac{1}{2} e^{m L}$.
5. **Cosine polynomial representation**: $P_m(\theta - \frac{m-1}{2}\alpha) =
   \mathcal{P}_m(\cos(2\pi\theta))$ for a complex polynomial $\mathcal{P}_m$ of degree $\le m$.

## Main declarations

- `Dynamics.log_le_qpLyapunov_almostMathieu`
- `Dynamics.weyl_uniform_equidistribution`
- `Dynamics.exists_uniform_upper_bound_almostMathieu`
- `Dynamics.exists_dirichletPolyP_ge_half_exp`
- `Dynamics.exists_cos_poly_dirichletPolyP`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PaperLib.Dynamics
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator Polynomial

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Herman's Subharmonicity Lower Bound -/

private def hermanStep (lam E : ℝ) (w : ℂ) : Mat2ℂ :=
  Matrix.of ![![(E : ℂ) * w - (lam : ℂ) * w ^ 2 - (lam : ℂ), -w], ![w, 0]]

private def hermanProd (lam α E : ℝ) : ℕ → ℂ → Mat2ℂ
  | 0, _ => 1
  | n + 1, w =>
      hermanStep lam E (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) * w) *
        hermanProd lam α E n w

private lemma hermanStep_exp (lam E θ : ℝ) :
    hermanStep lam E (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) •
        (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0 θ : Mat2ℂ) := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  have hw_cos : (2 * (lam : ℂ)) * Complex.cos (2 * (Real.pi : ℂ) * (θ : ℂ)) * w =
      (lam : ℂ) * w ^ 2 + (lam : ℂ) := by
    rw [Complex.cos]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) = w := by
      dsimp only [w]; congr 1; ring
    have h2 : Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ)) * Complex.I) = w⁻¹ := by
      rw [neg_mul, Complex.exp_neg, h1]
    rw [h1, h2]
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    field_simp [hw_ne]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, hermanStep, TransferCocycle.complexifiedSlice_zero_apply,
      almostMathieuCocycle_def, coe_qpSchrodingerCocycle, almostMathieuPotentialFun_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
    change (E : ℂ) * w - (lam : ℂ) * w ^ 2 - (lam : ℂ) =
      w * ((E : ℂ) - (2 * (lam : ℂ)) * Complex.cos (2 * (Real.pi : ℂ) * (θ : ℂ)))
    linear_combination hw_cos
  · simp [hermanStep, almostMathieuCocycle_def, coe_qpSchrodingerCocycle]
  · simp [hermanStep, almostMathieuCocycle_def, coe_qpSchrodingerCocycle]
  · simp [hermanStep, almostMathieuCocycle_def, coe_qpSchrodingerCocycle]

private lemma hermanProd_exp (lam α E θ : ℝ) (n : ℕ) :
    hermanProd lam α E n (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) =
      (∏ k ∈ Finset.range n,
        Complex.exp (2 * Real.pi * Complex.I * ((θ + (k : ℝ) * α : ℝ) : ℂ))) •
      (TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0)
        (n : ℤ) θ : Mat2ℂ) := by
  induction n with
  | zero => simp [hermanProd]
  | succ n ih =>
    rw [hermanProd, ih, TransferCocycle.qpIterate_succ_natCast,
      Matrix.SpecialLinearGroup.coe_mul, Finset.prod_range_succ]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) *
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((θ + (n : ℝ) * α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, hermanStep_exp lam E (θ + (n : ℝ) * α), smul_mul_smul_comm, mul_comm]

private lemma hermanProd_zero (lam α E : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    hermanProd lam α E n 0 = Matrix.of ![![(-(lam : ℂ)) ^ n, 0], ![0, 0]] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermanProd, hermanStep]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, hermanProd, mul_zero, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermanStep, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, mul_comm]

private lemma differentiable_hermanProd (lam α E : ℝ) (n : ℕ) (i j : Fin 2) :
    Differentiable ℂ (fun w : ℂ ↦ hermanProd lam α E n w i j) := by
  induction n generalizing i j with
  | zero =>
    change Differentiable ℂ (fun _ : ℂ ↦ (1 : Mat2ℂ) i j)
    exact differentiable_const _
  | succ n ih =>
    have hstep : ∀ a b : Fin 2, Differentiable ℂ (fun w : ℂ ↦
        hermanStep lam E (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) * w) a b) := by
      intro a b
      have hw : Differentiable ℂ (fun w : ℂ ↦
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) * w) :=
        (differentiable_const _).mul differentiable_id
      fin_cases a <;> fin_cases b <;> dsimp only [hermanStep, Matrix.of_apply]
      · exact (((differentiable_const _).mul hw).sub
          ((differentiable_const _).mul (hw.pow 2))).sub (differentiable_const _)
      · exact hw.neg
      · exact hw
      · exact differentiable_const _
    have hmul : (fun w : ℂ ↦ hermanProd lam α E (n + 1) w i j) =
        fun w ↦ ∑ k : Fin 2,
          hermanStep lam E (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) * w) i k *
            hermanProd lam α E n w k j := by
      ext w; simp [hermanProd, Matrix.mul_apply]
    rw [hmul]
    exact Differentiable.fun_sum fun k _ ↦ (hstep i k).mul (ih k j)

private lemma isAnalyticCocycle_almostMathieu (lam : ℝ) (E : ℂ) :
    TransferCocycle.IsAnalyticCocycle 1 (almostMathieuCocycle lam E) := by
  rw [almostMathieuCocycle_def]
  exact isAnalyticCocycle_qpSchrodingerCocycle
    (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) E

/-- **Herman's subharmonicity lower bound**: for $\lambda > 0$ and any $\alpha, E \in \mathbb{R}$,
the real-slice Almost Mathieu Lyapunov exponent satisfies
$L(\alpha, A_{\lambda, E, 0}) \ge \log \lambda$. -/
theorem log_le_qpLyapunov_almostMathieu {α lam : ℝ} (hlam : 0 < lam) (E : ℝ) :
    Real.log lam ≤
      TransferCocycle.qpLyapunov α
        (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0) := by
  let A := TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0
  have hA_an := isAnalyticCocycle_almostMathieu lam (E : ℂ)
  have hA_cont : Continuous A := hA_an.continuous_complexifiedSlice (by norm_num)
  rw [TransferCocycle.qpLyapunov_def]
  refine le_csInf (Set.Nonempty.image _ ⟨1, Set.mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn_pos]
  let f : ℂ → ℂ := fun w ↦ hermanProd lam α E n w 0 0
  have hf_diff : Differentiable ℂ f := differentiable_hermanProd lam α E n 0 0
  have hf_an : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |(1 : ℝ)|) :=
    (analyticOnNhd_univ_iff_differentiable.mpr hf_diff).mono (subset_univ _)
  have hf0 : f 0 = (-(lam : ℂ)) ^ n := by
    simp [f, hermanProd_zero lam α E n hn]
  have hf0_ne : f 0 ≠ 0 := by
    rw [hf0]; exact pow_ne_zero n (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlam.ne'))
  have hlog_f0 : Real.log ‖f 0‖ = (n : ℝ) * Real.log lam := by
    rw [hf0, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam.le, Real.log_pow]
  have hjensen := hf_an.circleAverage_log_norm hf0_ne
  have hdiv_nonneg : 0 ≤ ∑ᶠ u : ℂ,
      (MeromorphicOn.divisor f (closedBall (0 : ℂ) |(1 : ℝ)|) u : ℝ) *
        Real.log ((1 : ℝ) * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |(1 : ℝ)|
    · by_cases hu0 : u = 0
      · subst hu0
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_an hu,
          (hf_an 0 hu).analyticOrderAt_eq_zero.mpr hf0_ne]
        simp
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_an u) ?_
        rw [one_mul, zero_sub, norm_neg]
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hu_le : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
        exact Real.log_nonneg (one_le_inv₀ hu_pos |>.mpr hu_le)
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      simp
  have hca_ge : (n : ℝ) * Real.log lam ≤ Real.circleAverage (fun w ↦ Real.log ‖f w‖) 0 1 := by
    linarith [hjensen, hlog_f0, hdiv_nonneg]
  have hcirc_int : CircleIntegrable (fun w ↦ Real.log ‖f w‖) 0 1 :=
    (hf_an.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hca_eq : Real.circleAverage (fun w ↦ Real.log ‖f w‖) 0 1 =
      ∫ θ in (0 : ℝ)..1, Real.log ‖f (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))‖ := by
    rw [Real.circleAverage_def, smul_eq_mul]
    have hcomp := (intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ Real.log ‖f (circleMap 0 1 t)‖) (a := 0) (b := 1)
      (c := 2 * Real.pi)) Real.two_pi_pos.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [← hcomp]
    congr 1; ext θ
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    rw [show ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (θ : ℂ) by push_cast; ring]
  have hf_int : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖f (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))‖) volume 0 1 := by
    have hci : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖f (circleMap 0 1 t)‖)
        volume (2 * Real.pi * 0) (2 * Real.pi * 1) := by
      simpa [CircleIntegrable, mul_zero, mul_one] using hcirc_int
    have hcomp := hci.comp_mul_left (c := 2 * Real.pi)
    rw [mul_zero, zero_div, mul_one, div_self Real.two_pi_pos.ne'] at hcomp
    refine hcomp.congr fun θ _ ↦ ?_
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    rw [show ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (θ : ℂ) by push_cast; ring]
  have hmono : ∀ θ : ℝ,
      Real.log ‖f (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))‖ ≤
        Real.log ‖(TransferCocycle.qpIterate α A (n : ℤ) θ : Mat2ℂ)‖ := by
    intro θ
    have hnorm_prod : ‖∏ k ∈ Finset.range n,
        Complex.exp (2 * Real.pi * Complex.I * ((θ + (k : ℝ) * α : ℝ) : ℂ))‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [show 2 * Real.pi * Complex.I * ((θ + (k : ℝ) * α : ℝ) : ℂ) =
        ((2 * Real.pi * (θ + (k : ℝ) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hf_norm : ‖f (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))‖ ≤
        ‖(TransferCocycle.qpIterate α A (n : ℤ) θ : Mat2ℂ)‖ := by
      dsimp only [f]
      rw [hermanProd_exp lam α E θ n, Matrix.smul_apply, smul_eq_mul, norm_mul, hnorm_prod, one_mul]
      exact Matrix.norm_apply_le_l2_opNorm _ 0 0
    by_cases hfz : f (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) = 0
    · rw [hfz, norm_zero, Real.log_zero]
      exact Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    · exact Real.log_le_log (norm_pos_iff.mpr hfz) hf_norm
  have hlog_int : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖(TransferCocycle.qpIterate α A (n : ℤ) θ : Mat2ℂ)‖) volume 0 1 :=
    (TransferCocycle.continuous_log_norm_qpIterate α hA_cont n).intervalIntegrable 0 1
  calc Real.log lam * (n : ℝ)
      = (n : ℝ) * Real.log lam := mul_comm _ _
    _ ≤ ∫ θ in (0 : ℝ)..1,
          Real.log ‖f (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))‖ := by
        rwa [← hca_eq]
    _ ≤ ∫ θ in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α A (n : ℤ) θ : Mat2ℂ)‖ :=
        intervalIntegral.integral_mono_on zero_le_one hf_int hlog_int fun θ _ ↦ hmono θ

/-! ### 2. Weyl Uniform Equidistribution for Irrational Rotations -/

private lemma exp_two_pi_I_int_mul_ne_one {β : ℝ} (hβ : Irrational β) {k : ℤ} (hk : k ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (β : ℂ)) ≠ 1 := by
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hmul : (k : ℂ) * (β : ℂ) = (m : ℂ) := by
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2piI
    calc 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (β : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (β : ℂ) := by ring
      _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      _ = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by ring
  have hreal : (k : ℝ) * β = (m : ℝ) := by
    have hre := congrArg Complex.re hmul
    simpa using hre
  exact hβ ⟨(m : ℚ) / (k : ℚ), by
    push_cast
    exact (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hk) (by linarith)).symm⟩

private lemma integral_fourier_zero_one (k : ℤ) :
    (∫ s in (0 : ℝ)..1, fourier (T := (1 : ℝ)) k (s : AddCircle (1 : ℝ))) =
      if k = 0 then 1 else 0 := by
  have hfun : (fun s : ℝ ↦ fourier (T := (1 : ℝ)) k (s : AddCircle (1 : ℝ))) =
      fun s : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (s : ℂ)) := by
    ext s
    rw [fourier_coe_apply]
    congr 1; simp
  rw [hfun]
  split_ifs with hk
  · subst hk; simp
  · have hc_ne : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hk]
    have hprim : ∀ s : ℝ, HasDerivAt
        (fun x : ℝ ↦ Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (x : ℂ)) /
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)))
        (Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (s : ℂ))) s := fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (x : ℂ))
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
      have h2 := (h1.cexp).div_const (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
      simpa [mul_div_cancel_right₀ _ hc_ne] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1)]
    have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by ring⟩
    simp [hexp1]

/-- **Weyl uniform equidistribution**: for any irrational $\beta \in \mathbb{R}$ and continuous
$1$-periodic function $g : \mathbb{R} \to \mathbb{R}$, the Birkhoff averages
$\frac{1}{N} \sum_{r=0}^{N-1} g(t + r\beta)$ converge uniformly in $t \in \mathbb{R}$ to
$\int_0^1 g(s)\, ds$. -/
theorem weyl_uniform_equidistribution {β : ℝ} (hβ : Irrational β)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
      |(∑ r ∈ Finset.range N, g (t + (r : ℝ) * β)) / (N : ℝ) -
        ∫ s in (0 : ℝ)..1, g s| < ε := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hgc_per : Function.Periodic (fun x : ℝ ↦ (g x : ℂ)) 1 := fun x ↦ by
    simp [hg_per x]
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hgc_per.lift, (Complex.continuous_ofReal.comp hg_cont).quotient_lift _⟩
  have hG_mem : G ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set _) := by
    change G ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨P, hP_span, hGP_dist⟩ := Metric.mem_closure_iff.mp hG_mem (ε / 3) (by positivity)
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ (by positivity)] at hGP_dist
  have hGP : ∀ x : ℝ, ‖(g x : ℂ) - P (x : AddCircle (1 : ℝ))‖ < ε / 3 := fun x ↦ by
    have h := hGP_dist (x : AddCircle (1 : ℝ))
    have hGx : G (x : AddCircle (1 : ℝ)) = (g x : ℂ) := hgc_per.lift_coe x
    simpa only [ContinuousMap.sub_apply, hGx] using h
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  obtain ⟨c, hcP⟩ := hP_span
  have hP_eval : ∀ x : ℝ, P (x : AddCircle (1 : ℝ)) =
      ∑ k ∈ c.support, c k * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) := fun x ↦ by
    rw [← hcP, Finsupp.sum]
    simp [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  let Csum : ℝ := ∑ k ∈ c.support.erase 0,
    2 * ‖c k‖ / ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (β : ℂ)) - 1‖
  have hCsum_nonneg : 0 ≤ Csum := Finset.sum_nonneg fun k _ ↦ by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (3 * Csum / ε))
  refine ⟨N₀, by
    have h1 : (1 : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₀
    exact_mod_cast h1.le, fun N hN t ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h1 : (1 : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₀
    have hle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hC_bound : Csum / (N : ℝ) < ε / 3 := by
    have hlt : 3 * Csum / ε < (N : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN₀) (by exact_mod_cast hN)
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  -- Step 1: Bound Birkhoff average error of P
  have hP_int : ∫ s in (0 : ℝ)..1, P (s : AddCircle (1 : ℝ)) =
      ∑ k ∈ c.support, c k * (if k = 0 then (1 : ℂ) else 0) := by
    simp_rw [hP_eval]
    have hcont_term : ∀ k : ℤ,
        Continuous (fun s : ℝ ↦ c k * fourier (T := (1 : ℝ)) k (s : AddCircle (1 : ℝ))) :=
      fun k ↦ continuous_const.mul ((fourier (T := (1 : ℝ)) k).continuous.comp
        QuotientAddGroup.continuous_mk)
    have hsum_int : ∀ s : Finset ℤ,
        IntervalIntegrable
          (fun x : ℝ ↦ ∑ k ∈ s, c k * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)))
          volume 0 1 ∧
        (∫ x in (0 : ℝ)..1, ∑ k ∈ s, c k * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ))) =
          ∑ k ∈ s, ∫ x in (0 : ℝ)..1, c k * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        have ha_int : IntervalIntegrable
            (fun x : ℝ ↦ c a * fourier (T := (1 : ℝ)) a (x : AddCircle (1 : ℝ))) volume 0 1 :=
          (hcont_term a).intervalIntegrable 0 1
        exact ⟨ha_int.add ih.1,
          by rw [intervalIntegral.integral_add ha_int ih.1, ih.2]⟩
    rw [(hsum_int c.support).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_fourier_zero_one k]
  have hP_avg : ‖(∑ r ∈ Finset.range N, P ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ) -
      ∫ s in (0 : ℝ)..1, P (s : AddCircle (1 : ℝ))‖ ≤ Csum / (N : ℝ) := by
    have havg_split :
        (∑ r ∈ Finset.range N, P ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ) =
        ∑ k ∈ c.support, c k *
          ((∑ r ∈ Finset.range N,
            fourier (T := (1 : ℝ)) k ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)) := by
      simp_rw [hP_eval]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [havg_split, hP_int, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ k ∈ c.support,
        ‖c k * ((∑ r ∈ Finset.range N,
            fourier (T := (1 : ℝ)) k ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)) -
          c k * (if k = 0 then (1 : ℂ) else 0)‖ ≤
        if k = 0 then 0 else
          (2 * ‖c k‖ / ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (β : ℂ)) - 1‖) /
            (N : ℝ) := by
      intro k _
      by_cases hk : k = 0
      · subst hk
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
          have : (0 : ℝ) < (N : ℝ) := hN_pos; exact_mod_cast this.ne')
        simp [div_self hN_ne]
      · simp only [hk, ↓reduceIte, mul_zero, sub_zero]
        let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (β : ℂ))
        have hz_ne : z ≠ 1 := exp_two_pi_I_int_mul_ne_one hβ hk
        have hsum_geom : (∑ r ∈ Finset.range N,
            fourier (T := (1 : ℝ)) k ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) =
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
              ∑ r ∈ Finset.range N, z ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [fourier_coe_apply, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1; push_cast; simp; ring
        rw [hsum_geom, geom_sum_eq hz_ne]
        have hnorm_t : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
          rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
            ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hnorm_zN : ‖z ^ N‖ = 1 := by
          dsimp only [z]
          rw [norm_pow, show 2 * Real.pi * Complex.I * (k : ℂ) * (β : ℂ) =
            ((2 * Real.pi * (k : ℝ) * β : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_pow]
        have hnum : ‖z ^ N - 1‖ ≤ 2 := by
          calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [hnorm_zN, norm_one]; norm_num
        rw [norm_mul, norm_div, norm_mul, hnorm_t, one_mul, norm_div, Complex.norm_natCast]
        have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
        have hle1 : ‖c k‖ * (‖z ^ N - 1‖ / ‖z - 1‖ / (N : ℝ)) ≤
            ‖c k‖ * (2 / ‖z - 1‖ / (N : ℝ)) := by gcongr
        exact hle1.trans_eq (by ring)
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_div]
    by_cases h0 : (0 : ℤ) ∈ c.support
    · rw [← Finset.add_sum_erase _ _ h0]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      simp only [hk0, ↓reduceIte]
    · rw [Finset.erase_eq_of_notMem h0]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := fun h ↦ h0 (h ▸ hk)
      simp only [hk0, ↓reduceIte]
  -- Step 2: Combine the three ε/3 bounds
  have h1 : ‖(∑ r ∈ Finset.range N, (g (t + (r : ℝ) * β) : ℂ)) / (N : ℂ) -
      (∑ r ∈ Finset.range N, P ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)‖ ≤
      ε / 3 := by
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hN_pos]
    calc ‖∑ r ∈ Finset.range N, ((g (t + (r : ℝ) * β) : ℂ) -
            P ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))‖
        ≤ ∑ r ∈ Finset.range N, ‖(g (t + (r : ℝ) * β) : ℂ) -
            P ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range N, (ε / 3) := Finset.sum_le_sum fun r _ ↦ (hGP _).le
      _ = ε / 3 * (N : ℝ) := by simp [mul_comm]
  have h2 : ‖(∫ s in (0 : ℝ)..1, (g s : ℂ)) -
      ∫ s in (0 : ℝ)..1, P (s : AddCircle (1 : ℝ))‖ ≤ ε / 3 := by
    have hg_int : IntervalIntegrable (fun s : ℝ ↦ (g s : ℂ)) volume 0 1 :=
      (Complex.continuous_ofReal.comp hg_cont).intervalIntegrable 0 1
    have hP_int' : IntervalIntegrable (fun s : ℝ ↦ P (s : AddCircle (1 : ℝ))) volume 0 1 :=
      (P.continuous.comp QuotientAddGroup.continuous_mk).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hg_int hP_int']
    simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := ε / 3) fun s _ ↦ (hGP s).le
  have hreal_norm : |(∑ r ∈ Finset.range N, g (t + (r : ℝ) * β)) / (N : ℝ) -
      ∫ s in (0 : ℝ)..1, g s| =
      ‖((∑ r ∈ Finset.range N, (g (t + (r : ℝ) * β) : ℂ)) / (N : ℂ)) -
        ∫ s in (0 : ℝ)..1, (g s : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
      intervalIntegral.integral_ofReal]
  rw [hreal_norm]
  calc ‖(∑ r ∈ Finset.range N, (g (t + (r : ℝ) * β) : ℂ)) / (N : ℂ) -
          ∫ s in (0 : ℝ)..1, (g s : ℂ)‖
      = ‖((∑ r ∈ Finset.range N, (g (t + (r : ℝ) * β) : ℂ)) / (N : ℂ) -
            (∑ r ∈ Finset.range N, P ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)) +
          ((∑ r ∈ Finset.range N, P ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ) -
            ∫ s in (0 : ℝ)..1, P (s : AddCircle (1 : ℝ))) +
          ((∫ s in (0 : ℝ)..1, P (s : AddCircle (1 : ℝ))) -
            ∫ s in (0 : ℝ)..1, (g s : ℂ))‖ := by congr 1; ring
    _ ≤ ‖(∑ r ∈ Finset.range N, (g (t + (r : ℝ) * β) : ℂ)) / (N : ℂ) -
            (∑ r ∈ Finset.range N, P ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)‖ +
          ‖(∑ r ∈ Finset.range N, P ((t + (r : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ) -
            ∫ s in (0 : ℝ)..1, P (s : AddCircle (1 : ℝ))‖ +
          ‖(∫ s in (0 : ℝ)..1, P (s : AddCircle (1 : ℝ))) -
            ∫ s in (0 : ℝ)..1, (g s : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε / 3 + Csum / (N : ℝ) + ε / 3 := by
        rw [norm_sub_rev (∫ s in (0 : ℝ)..1, P (s : AddCircle (1 : ℝ)))]
        exact add_le_add (add_le_add h1 hP_avg) h2
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### 3. Uniform Upper Bound and Supremum Lower Bound for Almost Mathieu -/

private lemma transferProd_eq_qpIterate_almostMathieu (lam α E θ : ℝ) (m : ℕ) :
    (TransferCocycle.qpIterate α
      (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0)
      (m : ℤ) θ : Mat2ℂ) =
      JacobiOperator.transferProd (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) θ) (E : ℂ) m := by
  rw [almostMathieuCocycle_def]
  simpa using qpIterate_qpSchrodingerCocycle_eq_transferProd
    (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) (E : ℂ) α θ m

private lemma dirichletPolyP_eq_transferProd_zero_zero (lam α E θ : ℝ) (m : ℕ) :
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) θ) (E : ℂ) m =
      (TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0)
        (m : ℤ) θ : Mat2ℂ) 0 0 := by
  rw [transferProd_eq_qpIterate_almostMathieu]
  cases m with
  | zero => simp
  | succ k =>
    have h := JacobiOperator.transferProd_succ_eq_dirichlet
      (a := (1 : ℤ → ℝ)) (b := qpPotential α (almostMathieuPotentialFun lam) θ)
      (fun _ ↦ one_ne_zero) (E : ℂ) k
    have h00 := congrArg (fun M : Mat2ℂ ↦ M 0 0) h
    simpa using h00.symm

/-- Uniform upper bound on Almost Mathieu transfer matrices and Dirichlet determinants:
for any irrational $\alpha$ and $\eta > 0$, there exists $C \ge 1$ such that
$\|M_m(\theta)\| \le C e^{(L + \eta)m}$ and $|P_m(\theta)| \le C e^{(L + \eta)m}$ for all
$m \in \mathbb{N}$ and $\theta \in \mathbb{R}$. -/
theorem exists_uniform_upper_bound_almostMathieu {α lam : ℝ} (hα : Irrational α)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (θ : ℝ),
      ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0)
        (m : ℤ) θ : Mat2ℂ)‖ ≤
        C * Real.exp ((TransferCocycle.qpLyapunov α
          (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0) + η) *
          (m : ℝ)) ∧
      ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) θ) (E : ℂ) m‖ ≤
        C * Real.exp ((TransferCocycle.qpLyapunov α
          (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0) + η) *
          (m : ℝ)) := by
  let A := TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0
  let L := TransferCocycle.qpLyapunov α A
  have hA_an := isAnalyticCocycle_almostMathieu lam (E : ℂ)
  have hA_cont : Continuous A := hA_an.continuous_complexifiedSlice (by norm_num)
  have hA_per : Function.Periodic A 1 := hA_an.periodic_complexifiedSlice (by norm_num)
  -- Pick q ≥ 1 with (1/q) ∫₀¹ log‖M_q‖ < L + η/2
  have htend := TransferCocycle.tendsto_qpLyapunov α hA_cont hA_per
  have hev : ∀ᶠ n : ℕ in atTop,
      (∫ θ in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α A (n : ℤ) θ : Mat2ℂ)‖) /
        (n : ℝ) < L + η / 2 :=
    htend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨q, hq_lt, hq_ge1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
  -- Apply Weyl equidistribution to g(t) = (1/q) log‖M_q(t)‖ with rotation q * α
  let g : ℝ → ℝ := fun t ↦ Real.log ‖(TransferCocycle.qpIterate α A (q : ℤ) t : Mat2ℂ)‖ / (q : ℝ)
  have hg_cont : Continuous g :=
    (TransferCocycle.continuous_log_norm_qpIterate α hA_cont q).div_const _
  have hg_per : Function.Periodic g 1 := fun t ↦ by
    have hper_q : ∀ k : ℕ, Function.Periodic (TransferCocycle.qpIterate α A (k : ℤ)) 1 := by
      intro k; induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [TransferCocycle.qpIterate_succ_natCast, TransferCocycle.qpIterate_succ_natCast,
          ih x, show x + 1 + (k : ℝ) * α = (x + (k : ℝ) * α) + 1 by ring, hA_per]
    simp only [g, hper_q q t]
  have hqα_irr : Irrational ((q : ℝ) * α) := by
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_ge1)
    simpa using hα.ratCast_mul hq_ne
  obtain ⟨N₀, hN₀_ge1, hweyl⟩ := weyl_uniform_equidistribution hqα_irr hg_cont hg_per (half_pos hη)
  -- Uniform bound on single step norm ‖A(θ)‖ ≤ K
  have hA_bdd : ∃ K : ℝ, 1 ≤ K ∧ ∀ θ : ℝ, ‖(A θ : Mat2ℂ)‖ ≤ K := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_subtype_val.comp hA_cont).continuousOn (s := Icc (0 : ℝ) 1))
    refine ⟨max 1 M, le_max_left _ _, fun θ ↦ ?_⟩
    have hper_eq : A θ = A (Int.fract θ) := by
      simpa [Int.fract_add_floor] using hA_per.int_mul ⌊θ⌋ (Int.fract θ)
    rw [hper_eq]
    exact (hM (Int.fract θ) ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩).trans (le_max_right _ _)
  obtain ⟨K, hK_ge1, hK_le⟩ := hA_bdd
  have hstep_le : ∀ (s : ℕ) (θ : ℝ),
      ‖(TransferCocycle.qpIterate α A (s : ℤ) θ : Mat2ℂ)‖ ≤ K ^ s := by
    intro s; induction s with
    | zero => intro θ; simp
    | succ s ih =>
      intro θ
      rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul, pow_succ']
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hK_le _) (ih θ) (norm_nonneg _) (by positivity))
  -- Submultiplicativity for N blocks of length q
  have hblock_le : ∀ (N : ℕ) (θ : ℝ),
      Real.log ‖(TransferCocycle.qpIterate α A ((N * q : ℕ) : ℤ) θ : Mat2ℂ)‖ ≤
        ∑ r ∈ Finset.range N, Real.log
          ‖(TransferCocycle.qpIterate α A (q : ℤ) (θ + (r : ℝ) * ((q : ℝ) * α)) : Mat2ℂ)‖ := by
    intro N; induction N with
    | zero =>
      intro θ
      simp
    | succ N ih =>
      intro θ
      let M₁ : SL2ℂ := TransferCocycle.qpIterate α A (q : ℤ) (θ + ((N * q : ℕ) : ℝ) * α)
      let M₂ : SL2ℂ := TransferCocycle.qpIterate α A ((N * q : ℕ) : ℤ) θ
      have hM₁_pos : 0 < ‖(M₁ : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe M₁)
      have hM₂_pos : 0 < ‖(M₂ : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe M₂)
      have hprod_pos : 0 < ‖((M₁ * M₂ : SL2ℂ) : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe (M₁ * M₂))
      have hsplit : TransferCocycle.qpIterate α A (((N + 1) * q : ℕ) : ℤ) θ = M₁ * M₂ := by
        rw [Nat.succ_mul, Nat.cast_add,
          show ((N * q : ℕ) : ℤ) + (q : ℤ) = (q : ℤ) + ((N * q : ℕ) : ℤ) by omega,
          TransferCocycle.qpIterate_add]
        rfl
      have hlog_mul : Real.log ‖((M₁ * M₂ : SL2ℂ) : Mat2ℂ)‖ ≤
          Real.log ‖(M₁ : Mat2ℂ)‖ + Real.log ‖(M₂ : Mat2ℂ)‖ := by
        rw [← Real.log_mul hM₁_pos.ne' hM₂_pos.ne']
        refine Real.log_le_log hprod_pos ?_
        rw [Matrix.SpecialLinearGroup.coe_mul]
        exact Matrix.l2_opNorm_mul (M₁ : Mat2ℂ) (M₂ : Mat2ℂ)
      rw [hsplit, Finset.sum_range_succ]
      have harg : θ + ((N * q : ℕ) : ℝ) * α = θ + (N : ℝ) * ((q : ℝ) * α) := by push_cast; ring
      have hM₁_eq : (M₁ : Mat2ℂ) =
          (TransferCocycle.qpIterate α A (q : ℤ) (θ + (N : ℝ) * ((q : ℝ) * α)) : Mat2ℂ) := by
        dsimp only [M₁]; rw [harg]
      rw [hM₁_eq] at hlog_mul
      linarith [ih θ]
  refine ⟨K ^ (N₀ * q + q), one_le_pow₀ hK_ge1, fun m θ ↦ ?_⟩
  have hmat_bound : ‖(TransferCocycle.qpIterate α A (m : ℤ) θ : Mat2ℂ)‖ ≤
      K ^ (N₀ * q + q) * Real.exp ((L + η) * (m : ℝ)) := by
    have hL_nonneg : 0 ≤ L := TransferCocycle.qpLyapunov_nonneg α A
    by_cases hm : m < N₀ * q
    · have h1 : K ^ m ≤ K ^ (N₀ * q + q) := pow_le_pow_right₀ hK_ge1 (by omega)
      have h2 : (1 : ℝ) ≤ Real.exp ((L + η) * (m : ℝ)) := Real.one_le_exp (by positivity)
      calc ‖(TransferCocycle.qpIterate α A (m : ℤ) θ : Mat2ℂ)‖
          ≤ K ^ m := hstep_le m θ
        _ ≤ K ^ (N₀ * q + q) * 1 := by linarith
        _ ≤ K ^ (N₀ * q + q) * Real.exp ((L + η) * (m : ℝ)) := by gcongr
    · push Not at hm
      let N := m / q
      let s := m % q
      have hdiv : s + N * q = m := by
        dsimp only [N, s]; rw [mul_comm, Nat.mod_add_div]
      have hN_ge : N₀ ≤ N := by
        dsimp only [N]
        exact (Nat.le_div_iff_mul_le hq_ge1).mpr hm
      have hs_lt : s < q := Nat.mod_lt m hq_ge1
      have hsplit_it : (TransferCocycle.qpIterate α A (m : ℤ) θ : Mat2ℂ) =
          (TransferCocycle.qpIterate α A (s : ℤ) (θ + ((N * q : ℕ) : ℝ) * α) : Mat2ℂ) *
            (TransferCocycle.qpIterate α A ((N * q : ℕ) : ℤ) θ : Mat2ℂ) := by
        rw [← hdiv, Nat.cast_add, TransferCocycle.qpIterate_add,
          Matrix.SpecialLinearGroup.coe_mul, Int.cast_natCast]
      have hweyl_N := hweyl N hN_ge θ
      have hint_g : ∫ x in (0 : ℝ)..1, g x =
          (∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α A (q : ℤ) x : Mat2ℂ)‖) /
            (q : ℝ) := by
        dsimp only [g]
        rw [intervalIntegral.integral_div]
      have havg_lt : (∑ r ∈ Finset.range N, g (θ + (r : ℝ) * ((q : ℝ) * α))) / (N : ℝ) <
          L + η := by
        have hlt := (abs_lt.mp hweyl_N).2
        rw [hint_g] at hlt
        linarith
      have hNq_pos : (0 : ℝ) < ((N * q : ℕ) : ℝ) := by
        have : 1 ≤ N := le_trans hN₀_ge1 hN_ge
        have : 1 ≤ N * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        exact_mod_cast this
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 1 ≤ N := le_trans hN₀_ge1 hN_ge
        exact_mod_cast this
      have hlog_Nq : Real.log ‖(TransferCocycle.qpIterate α A ((N * q : ℕ) : ℤ) θ : Mat2ℂ)‖ ≤
          (L + η) * ((N * q : ℕ) : ℝ) := by
        have hsum_g : (∑ r ∈ Finset.range N, g (θ + (r : ℝ) * ((q : ℝ) * α))) =
            (∑ r ∈ Finset.range N,
              Real.log ‖(TransferCocycle.qpIterate α A (q : ℤ)
                (θ + (r : ℝ) * ((q : ℝ) * α)) : Mat2ℂ)‖) / (q : ℝ) := by
          dsimp only [g]; rw [← Finset.sum_div]
        rw [hsum_g, div_div, mul_comm (q : ℝ) (N : ℝ)] at havg_lt
        have hmul := (div_lt_iff₀ (mul_pos hN_pos hq_pos)).mp havg_lt
        have hcast : ((N * q : ℕ) : ℝ) = (N : ℝ) * (q : ℝ) := Nat.cast_mul N q
        rw [hcast]
        exact (hblock_le N θ).trans hmul.le
      have hNq_norm : ‖(TransferCocycle.qpIterate α A ((N * q : ℕ) : ℤ) θ : Mat2ℂ)‖ ≤
          Real.exp ((L + η) * ((N * q : ℕ) : ℝ)) := by
        have hpos : 0 < ‖(TransferCocycle.qpIterate α A ((N * q : ℕ) : ℤ) θ : Mat2ℂ)‖ :=
          lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr hlog_Nq
      have hexp_mono : Real.exp ((L + η) * ((N * q : ℕ) : ℝ)) ≤ Real.exp ((L + η) * (m : ℝ)) := by
        apply Real.exp_le_exp.mpr
        gcongr
        exact_mod_cast (by omega : N * q ≤ m)
      have hKs : K ^ s ≤ K ^ (N₀ * q + q) := pow_le_pow_right₀ hK_ge1 (by omega)
      calc ‖(TransferCocycle.qpIterate α A (m : ℤ) θ : Mat2ℂ)‖
          ≤ ‖(TransferCocycle.qpIterate α A (s : ℤ) (θ + ((N * q : ℕ) : ℝ) * α) : Mat2ℂ)‖ *
              ‖(TransferCocycle.qpIterate α A ((N * q : ℕ) : ℤ) θ : Mat2ℂ)‖ := by
            rw [hsplit_it]; exact Matrix.l2_opNorm_mul _ _
        _ ≤ K ^ s * Real.exp ((L + η) * ((N * q : ℕ) : ℝ)) :=
            mul_le_mul (hstep_le s _) hNq_norm (norm_nonneg _) (by positivity)
        _ ≤ K ^ (N₀ * q + q) * Real.exp ((L + η) * (m : ℝ)) :=
            mul_le_mul hKs hexp_mono (Real.exp_pos _).le (by positivity)
  refine ⟨hmat_bound, ?_⟩
  rw [dirichletPolyP_eq_transferProd_zero_zero lam α E θ m]
  exact (Matrix.norm_apply_le_l2_opNorm _ 0 0).trans hmat_bound

private lemma l2_opNorm_le_two_mul_of_forall_entry_le (M : Mat2ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j : Fin 2, ‖M i j‖ ≤ B) : ‖M‖ ≤ 2 * B := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  have hrow : ∀ i : Fin 2, ‖(T v).ofLp i‖ ^ 2 ≤ 2 * B ^ 2 * ‖v‖ ^ 2 := by
    intro i
    have hval : (T v).ofLp i = M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1 := by
      simp [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hval]
    have hle : ‖M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1‖ ≤ B * (‖v.ofLp 0‖ + ‖v.ofLp 1‖) := by
      calc ‖M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1‖
          ≤ ‖M i 0 * v.ofLp 0‖ + ‖M i 1 * v.ofLp 1‖ := norm_add_le _ _
        _ = ‖M i 0‖ * ‖v.ofLp 0‖ + ‖M i 1‖ * ‖v.ofLp 1‖ := by rw [norm_mul, norm_mul]
        _ ≤ B * ‖v.ofLp 0‖ + B * ‖v.ofLp 1‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hM i 0) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hM i 1) (norm_nonneg _))
        _ = B * (‖v.ofLp 0‖ + ‖v.ofLp 1‖) := by ring
    have hvsq : ‖v‖ ^ 2 = ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have hsq_in : (‖v.ofLp 0‖ + ‖v.ofLp 1‖) ^ 2 ≤ 2 * (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v.ofLp 0‖ - ‖v.ofLp 1‖)]
    calc ‖M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1‖ ^ 2
        ≤ (B * (‖v.ofLp 0‖ + ‖v.ofLp 1‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = B ^ 2 * (‖v.ofLp 0‖ + ‖v.ofLp 1‖) ^ 2 := by ring
      _ ≤ B ^ 2 * (2 * (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2)) := by gcongr
      _ = 2 * B ^ 2 * ‖v‖ ^ 2 := by rw [hvsq]; ring
  have hsq : ‖T v‖ ^ 2 ≤ (2 * B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two]
    calc ‖(T v).ofLp 0‖ ^ 2 + ‖(T v).ofLp 1‖ ^ 2
        ≤ 2 * B ^ 2 * ‖v‖ ^ 2 + 2 * B ^ 2 * ‖v‖ ^ 2 := add_le_add (hrow 0) (hrow 1)
      _ = (2 * B * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma dirichletPolyQ_almostMathieu_succ (lam α E θ : ℝ) (N : ℕ) :
    JacobiOperator.dirichletPolyQ (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) θ) (E : ℂ) (N + 1) =
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) (θ + α)) (E : ℂ) N := by
  rw [JacobiOperator.dirichletPolyQ_succ, JacobiOperator.dirichletPolyP_def]
  congr 1; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    JacobiOperator.dirichletMatrix_apply]
  congr 1
  split_ifs with h1 h2 h3
  · have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
    rw [qpPotential_apply hv, qpPotential_apply hv]
    congr 3; push_cast; ring
  · rfl
  · rfl
  · rfl

/-- Supremum lower bound on finite-volume Dirichlet determinants: for any $k \ge 2$, some
$m \in \{k - 2, k - 1, k\}$ and $\varphi \in \mathbb{R}$ satisfy
$|P_m(\varphi)| \ge \frac{1}{2} e^{m L}$. -/
theorem exists_dirichletPolyP_ge_half_exp {α lam : ℝ} (E : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ m : ℕ, k - 2 ≤ m ∧ m ≤ k ∧ ∃ φ : ℝ,
      (1 / 2 : ℝ) * Real.exp (TransferCocycle.qpLyapunov α
        (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0) * (m : ℝ)) ≤
        ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
          (qpPotential α (almostMathieuPotentialFun lam) φ) (E : ℂ) m‖ := by
  let A := TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0
  let L := TransferCocycle.qpLyapunov α A
  have hA_an := isAnalyticCocycle_almostMathieu lam (E : ℂ)
  have hA_cont : Continuous A := hA_an.continuous_complexifiedSlice (by norm_num)
  have hL_nonneg : 0 ≤ L := TransferCocycle.qpLyapunov_nonneg α A
  -- Pick θ_* ∈ [0, 1] with log‖M_k(θ_*)‖ ≥ k * L
  have hk_ge1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
  have hL_le_avg : L ≤
      (∫ θ in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ)‖) /
        (k : ℝ) := by
    dsimp only [L]
    rw [TransferCocycle.qpLyapunov_def]
    refine csInf_le ⟨0, ?_⟩ ⟨k, Set.mem_Ici.mpr hk_ge1, rfl⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)) (Nat.cast_nonneg n)
  have hkL_le_int : (k : ℝ) * L ≤
      ∫ θ in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ)‖ := by
    have := (le_div_iff₀ hk_pos).mp hL_le_avg
    linarith
  have hex_theta : ∃ θ : ℝ, Real.exp (L * (k : ℝ)) ≤
      ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ)‖ := by
    by_contra hlt
    push Not at hlt
    have hlog_lt : ∀ θ : ℝ,
        Real.log ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ)‖ < (k : ℝ) * L := fun θ ↦ by
      have hpos : 0 < ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
      have := Real.log_lt_log hpos (hlt θ)
      rw [Real.log_exp] at this; linarith
    obtain ⟨θmax, _, hθmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      (TransferCocycle.continuous_log_norm_qpIterate α hA_cont k).continuousOn
    have hint_le : ∫ θ in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ)‖ ≤
        Real.log ‖(TransferCocycle.qpIterate α A (k : ℤ) θmax : Mat2ℂ)‖ := by
      have hconst : (∫ _θ in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α A (k : ℤ) θmax : Mat2ℂ)‖) =
          Real.log ‖(TransferCocycle.qpIterate α A (k : ℤ) θmax : Mat2ℂ)‖ := by simp
      rw [← hconst]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((TransferCocycle.continuous_log_norm_qpIterate α hA_cont k).intervalIntegrable 0 1)
        intervalIntegrable_const fun θ hθ ↦ hθmax hθ
    linarith [hlog_lt θmax]
  obtain ⟨θ, hθ_ge⟩ := hex_theta
  -- Some entry of M_k(θ) has norm ≥ (1/2) exp(L * k)
  have hex_entry : ∃ i j : Fin 2,
      (1 / 2 : ℝ) * Real.exp (L * (k : ℝ)) ≤
        ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ) i j‖ := by
    by_contra hall
    push Not at hall
    let B := max (max ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ) 0 0‖
        ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ) 0 1‖)
      (max ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ) 1 0‖
        ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ) 1 1‖)
    have hB_lt : B < (1 / 2 : ℝ) * Real.exp (L * (k : ℝ)) := by
      dsimp only [B]
      exact max_lt (max_lt (hall 0 0) (hall 0 1)) (max_lt (hall 1 0) (hall 1 1))
    have hB_nonneg : 0 ≤ B :=
      le_trans (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hnorm_le : ‖(TransferCocycle.qpIterate α A (k : ℤ) θ : Mat2ℂ)‖ ≤ 2 * B :=
      l2_opNorm_le_two_mul_of_forall_entry_le _ hB_nonneg fun i j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only [B]
        · exact (le_max_left _ _).trans (le_max_left _ _)
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
    linarith
  obtain ⟨i, j, hij⟩ := hex_entry
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 2 := ⟨k - 2, by omega⟩
  rw [transferProd_eq_qpIterate_almostMathieu] at hij
  have htr := JacobiOperator.transferProd_succ_eq_dirichlet
    (a := (1 : ℤ → ℝ)) (b := qpPotential α (almostMathieuPotentialFun lam) θ)
    (fun _ ↦ one_ne_zero) (E : ℂ) (r + 1)
  have htr_ij := congrArg (fun M : Mat2ℂ ↦ M i j) htr
  rw [htr_ij] at hij
  have hexp_le : ∀ m : ℕ, m ≤ r + 2 →
      (1 / 2 : ℝ) * Real.exp (L * (m : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (L * ((r + 2 : ℕ) : ℝ)) := by
    intro m hm; gcongr
  fin_cases i <;> fin_cases j
  · refine ⟨r + 2, by omega, le_rfl, θ, ?_⟩
    simpa using hij
  · refine ⟨r + 1, by omega, by omega, θ + α, (hexp_le (r + 1) (by omega)).trans ?_⟩
    simpa [dirichletPolyQ_almostMathieu_succ] using hij
  · refine ⟨r + 1, by omega, by omega, θ, (hexp_le (r + 1) (by omega)).trans ?_⟩
    simpa using hij
  · refine ⟨r, by omega, by omega, θ + α, (hexp_le r (by omega)).trans ?_⟩
    simpa [dirichletPolyQ_almostMathieu_succ] using hij

/-! ### 4. Cosine Polynomial Representation of Dirichlet Determinants -/

private lemma qpPotential_almostMathieu_coe (lam α θ : ℝ) (n : ℤ) :
    ((qpPotential α (almostMathieuPotentialFun lam) θ n : ℝ) : ℂ) =
      2 * (lam : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * ((θ + (n : ℝ) * α : ℝ) : ℂ)) := by
  rw [qpPotential_apply (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam),
    almostMathieuPotentialFun_apply]
  have h : (2 * (lam : ℂ)) * Complex.cos (2 * (Real.pi : ℂ) * ((θ + (n : ℝ) * α : ℝ) : ℂ)) =
      ((2 * lam * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.ofReal_re]

private lemma dirichletPolyP_recurrence (lam α E θ : ℝ) (m : ℕ) :
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) θ) (E : ℂ) (m + 2) =
    ((E : ℂ) - (qpPotential α (almostMathieuPotentialFun lam) θ (m + 1 : ℕ) : ℂ)) *
      JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) θ) (E : ℂ) (m + 1) -
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) θ) (E : ℂ) m := by
  let b : ℤ → ℝ := qpPotential α (almostMathieuPotentialFun lam) θ
  have h2 := JacobiOperator.transferProd_succ_eq_dirichlet (a := (1 : ℤ → ℝ)) (b := b)
    (fun _ ↦ one_ne_zero) (E : ℂ) (m + 1)
  have h1 := JacobiOperator.transferProd_succ_eq_dirichlet (a := (1 : ℤ → ℝ)) (b := b)
    (fun _ ↦ one_ne_zero) (E : ℂ) m
  have hstep := congrArg (fun M : Mat2ℂ ↦ M 0 0)
    (JacobiOperator.transferProd_succ (1 : ℤ → ℝ) b (E : ℂ) (m + 1))
  rw [h2, h1] at hstep
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, JacobiOperator.transferStep_apply_zero_zero,
    JacobiOperator.transferStep_apply_zero_one, Pi.one_apply, Complex.ofReal_one,
    Finset.prod_const_one, div_one, one_mul, neg_mul] at hstep
  simpa [sub_eq_add_neg] using hstep

private lemma dirichletPolyP_trig_poly (lam α E φ₀ : ℝ) :
    ∀ m : ℕ, ∃ c : ℤ → ℂ, ∀ θ : ℝ,
      JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) (θ + φ₀)) (E : ℂ) m =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        c j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      refine ⟨fun _ ↦ 1, fun θ ↦ ?_⟩
      simp
    | 1 =>
      let w0 : ℂ := Complex.exp (2 * Real.pi * Complex.I * (φ₀ : ℂ))
      let c : ℤ → ℂ := fun j ↦
        if j = 0 then (E : ℂ)
        else if j = 1 then -(lam : ℂ) * w0
        else if j = -1 then -(lam : ℂ) * w0⁻¹
        else 0
      refine ⟨c, fun θ ↦ ?_⟩
      rw [JacobiOperator.dirichletPolyP_one]
      have hb0 : ((qpPotential α (almostMathieuPotentialFun lam) (θ + φ₀) 0 : ℝ) : ℂ) =
          (lam : ℂ) * w0 * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) +
          (lam : ℂ) * w0⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) := by
        rw [qpPotential_almostMathieu_coe]
        simp only [Int.cast_zero, zero_mul, add_zero, Complex.cos]
        have hpos : Complex.exp (2 * (Real.pi : ℂ) * ((θ + φ₀ : ℝ) : ℂ) * Complex.I) =
            w0 * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by
          dsimp only [w0]; rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hneg : Complex.exp (-(2 * (Real.pi : ℂ) * ((θ + φ₀ : ℝ) : ℂ)) * Complex.I) =
            w0⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) := by
          dsimp only [w0]; rw [neg_mul, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hpos, hneg]; ring
      rw [hb0]
      have hIcc : (Finset.Icc (-1 : ℤ) 1) = {-1, 0, 1} := by decide
      rw [show -((1 : ℕ) : ℤ) = -1 from rfl, show ((1 : ℕ) : ℤ) = 1 from rfl, hIcc]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hc_m1 : c (-1) = -(lam : ℂ) * w0⁻¹ := by simp [c]
      have hc_0 : c 0 = (E : ℂ) := by simp [c]
      have hc_1 : c 1 = -(lam : ℂ) * w0 := by simp [c]
      rw [hc_m1, hc_0, hc_1]
      have he_m1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) := by congr 1; push_cast; ring
      have he_0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) = 1 := by
        simp
      have he_1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by congr 1; push_cast; ring
      rw [he_m1, he_0, he_1]; ring
    | k + 2 =>
      obtain ⟨c1, hc1⟩ := ih (k + 1) (by omega)
      obtain ⟨c0, hc0⟩ := ih k (by omega)
      let I1 : Finset ℤ := Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
      let I0 : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
      let S : Finset ℤ := Finset.Icc (-((k + 2 : ℕ) : ℤ)) ((k + 2 : ℕ) : ℤ)
      let c1' : ℤ → ℂ := fun j ↦ if j ∈ I1 then c1 j else 0
      let c0' : ℤ → ℂ := fun j ↦ if j ∈ I0 then c0 j else 0
      let w1 : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((φ₀ + ((k + 1 : ℕ) : ℝ) * α : ℝ) : ℂ))
      let c : ℤ → ℂ := fun j ↦
        (E : ℂ) * c1' j - (lam : ℂ) * w1 * c1' (j - 1) - (lam : ℂ) * w1⁻¹ * c1' (j + 1) - c0' j
      refine ⟨c, fun θ ↦ ?_⟩
      rw [dirichletPolyP_recurrence lam α E (θ + φ₀) k, hc1 θ, hc0 θ]
      have hbk : ((qpPotential α (almostMathieuPotentialFun lam) (θ + φ₀) (k + 1 : ℕ) : ℝ) : ℂ) =
          (lam : ℂ) * w1 * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) +
          (lam : ℂ) * w1⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) := by
        rw [qpPotential_almostMathieu_coe, Complex.cos]
        have hpos : Complex.exp (2 * (Real.pi : ℂ) *
            ((θ + φ₀ + (((k + 1 : ℕ) : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I) =
            w1 * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by
          dsimp only [w1]; rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hneg : Complex.exp (-(2 * (Real.pi : ℂ) *
            ((θ + φ₀ + (((k + 1 : ℕ) : ℤ) : ℝ) * α : ℝ) : ℂ)) * Complex.I) =
            w1⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) := by
          dsimp only [w1]; rw [neg_mul, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hpos, hneg]; ring
      rw [hbk]
      let e : ℤ → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ))
      have hI1_sub : I1 ⊆ S := Finset.Icc_subset_Icc (by omega) (by omega)
      have hI0_sub : I0 ⊆ S := Finset.Icc_subset_Icc (by omega) (by omega)
      have hS1 : ∑ j ∈ I1, c1 j * e j = ∑ j ∈ S, c1' j * e j := by
        symm
        rw [← Finset.sum_subset hI1_sub]
        · exact Finset.sum_congr rfl fun j hj ↦ by simp only [c1', hj, ↓reduceIte]
        · intro j _ hj; simp only [c1', hj, ↓reduceIte, zero_mul]
      have hS0 : ∑ j ∈ I0, c0 j * e j = ∑ j ∈ S, c0' j * e j := by
        symm
        rw [← Finset.sum_subset hI0_sub]
        · exact Finset.sum_congr rfl fun j hj ↦ by simp only [c0', hj, ↓reduceIte]
        · intro j _ hj; simp only [c0', hj, ↓reduceIte, zero_mul]
      have hshift_pos : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) *
          (∑ j ∈ I1, c1 j * e j) = ∑ j ∈ S, c1' (j - 1) * e j := by
        rw [Finset.mul_sum]
        have he_shift : ∀ j : ℤ,
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) * (c1 j * e j) = c1 j * e (j + 1) := by
          intro j; dsimp only [e]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
        simp_rw [he_shift]
        symm
        refine Finset.sum_bij_ne_zero (fun j _ _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j _ hne
          by_contra hnot
          exact hne (by simp only [c1', hnot, ↓reduceIte, zero_mul])
        · intro j1 _ _ j2 _ _ h; omega
        · intro j hj hne
          refine ⟨j + 1, ?_, ?_, by omega⟩
          · simp only [I1, S, Finset.mem_Icc] at hj ⊢; omega
          · have hsub : j + 1 - 1 = j := by omega
            simp only [c1', hsub, hj, ↓reduceIte]; exact hne
        · intro j _ hne
          have hmem : j - 1 ∈ I1 := by
            by_contra hnot; exact hne (by simp only [c1', hnot, ↓reduceIte, zero_mul])
          simp only [c1', hmem, ↓reduceIte, sub_add_cancel]
      have hshift_neg : Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) *
          (∑ j ∈ I1, c1 j * e j) = ∑ j ∈ S, c1' (j + 1) * e j := by
        rw [Finset.mul_sum]
        have he_shift : ∀ j : ℤ,
            Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) * (c1 j * e j) =
              c1 j * e (j - 1) := by
          intro j; dsimp only [e]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
        simp_rw [he_shift]
        symm
        refine Finset.sum_bij_ne_zero (fun j _ _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j _ hne
          by_contra hnot
          exact hne (by simp only [c1', hnot, ↓reduceIte, zero_mul])
        · intro j1 _ _ j2 _ _ h; omega
        · intro j hj hne
          refine ⟨j - 1, ?_, ?_, by omega⟩
          · simp only [I1, S, Finset.mem_Icc] at hj ⊢; omega
          · have hadd : j - 1 + 1 = j := by omega
            simp only [c1', hadd, hj, ↓reduceIte]; exact hne
        · intro j _ hne
          have hmem : j + 1 ∈ I1 := by
            by_contra hnot; exact hne (by simp only [c1', hnot, ↓reduceIte, zero_mul])
          simp only [c1', hmem, ↓reduceIte, add_sub_cancel_right]
      change ((E : ℂ) - ((lam : ℂ) * w1 * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) +
          (lam : ℂ) * w1⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))))) *
        (∑ j ∈ I1, c1 j * e j) - (∑ j ∈ I0, c0 j * e j) = ∑ j ∈ S, c j * e j
      have hexpand : ((E : ℂ) - ((lam : ℂ) * w1 * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) +
          (lam : ℂ) * w1⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))))) *
          (∑ j ∈ I1, c1 j * e j) - (∑ j ∈ I0, c0 j * e j) =
          (E : ℂ) * (∑ j ∈ I1, c1 j * e j) -
          (lam : ℂ) * w1 * (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) *
            (∑ j ∈ I1, c1 j * e j)) -
          (lam : ℂ) * w1⁻¹ * (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) *
            (∑ j ∈ I1, c1 j * e j)) -
          (∑ j ∈ I0, c0 j * e j) := by ring
      rw [hexpand, hshift_pos, hshift_neg, hS1, hS0]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]; ring

private lemma dirichletPolyP_even (lam α E : ℝ) (m : ℕ) (θ : ℝ) :
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) (-θ - ((m : ℝ) - 1) / 2 * α)) (E : ℂ) m =
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) (θ - ((m : ℝ) - 1) / 2 * α)) (E : ℂ) m := by
  rw [JacobiOperator.dirichletPolyP_def, JacobiOperator.dirichletPolyP_def]
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 1; ext i j
  simp only [Matrix.submatrix_apply, Fin.revPerm_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, JacobiOperator.dirichletMatrix_apply]
  have hrev_eq : Fin.rev i = Fin.rev j ↔ i = j := Fin.rev_injective.eq_iff
  have hrev_val_eq : (Fin.rev i : ℕ) = (Fin.rev j : ℕ) ↔ (i : ℕ) = (j : ℕ) := by
    simp only [Fin.val_rev]; omega
  have hrev_succ1 : (Fin.rev i : ℕ) + 1 = (Fin.rev j : ℕ) ↔ (j : ℕ) + 1 = (i : ℕ) := by
    simp only [Fin.val_rev]; omega
  have hrev_succ2 : (Fin.rev j : ℕ) + 1 = (Fin.rev i : ℕ) ↔ (i : ℕ) + 1 = (j : ℕ) := by
    simp only [Fin.val_rev]; omega
  simp only [hrev_eq, hrev_val_eq, hrev_succ1, hrev_succ2]
  congr 1
  by_cases h1 : (i : ℕ) = (j : ℕ)
  · have hij : i = j := Fin.ext h1
    subst hij
    simp only [↓reduceIte, Nat.cast_zero, zero_add]
    rw [qpPotential_almostMathieu_coe, qpPotential_almostMathieu_coe]
    have harg : 2 * (Real.pi : ℂ) *
        ((-θ - ((m : ℝ) - 1) / 2 * α + (((Fin.rev i : ℕ) : ℤ) : ℝ) * α : ℝ) : ℂ) =
        -(2 * (Real.pi : ℂ) *
          ((θ - ((m : ℝ) - 1) / 2 * α + (((i : ℕ) : ℤ) : ℝ) * α : ℝ) : ℂ)) := by
      have hi_lt : (i : ℕ) < m := i.isLt
      have hrev_cast : (((Fin.rev i : ℕ) : ℤ) : ℝ) = (m : ℝ) - 1 - (i : ℝ) := by
        rw [Fin.val_rev]; push_cast
        have h1' : (i : ℕ) + 1 ≤ m := hi_lt
        rw [Nat.cast_sub h1', Nat.cast_add, Nat.cast_one]; ring
      rw [hrev_cast]; push_cast; ring
    rw [harg, Complex.cos_neg]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
    · have h3 : ¬ (j : ℕ) + 1 = (i : ℕ) := by omega
      simp [h2, h3]
    · by_cases h3 : (j : ℕ) + 1 = (i : ℕ)
      · simp [h2, h3]
      · simp [h2, h3]

/-- **Cosine polynomial representation**: for every $m \in \mathbb{N}$, there exists a complex
polynomial $\mathcal{P}_m$ of degree at most $m$ such that
$P_m(\theta - \frac{m-1}{2}\alpha) = \mathcal{P}_m(\cos(2\pi\theta))$ for all $\theta$. -/
theorem exists_cos_poly_dirichletPolyP (lam α E : ℝ) (m : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧ ∀ θ : ℝ,
      JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) (θ - ((m : ℝ) - 1) / 2 * α)) (E : ℂ) m =
      P.eval (Real.cos (2 * Real.pi * θ) : ℂ) := by
  obtain ⟨c, hc⟩ := dirichletPolyP_trig_poly lam α E (-(((m : ℝ) - 1) / 2 * α)) m
  let P : Polynomial ℂ :=
    ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), Polynomial.C (c j) * Polynomial.Chebyshev.T ℂ j
  refine ⟨P, ?_, fun θ ↦ ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun j hj ↦ ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T]
    simp only [Finset.mem_Icc] at hj
    omega
  · have hsub (t : ℝ) : t - ((m : ℝ) - 1) / 2 * α = t + -(((m : ℝ) - 1) / 2 * α) :=
      sub_eq_add_neg _ _
    have hpos := hc θ
    have hneg := hc (-θ)
    have hev := dirichletPolyP_even lam α E m θ
    rw [hsub (-θ), hsub θ] at hev
    rw [hsub θ]
    rw [hev] at hneg
    have havg : JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam)
          (θ + -(((m : ℝ) - 1) / 2 * α))) (E : ℂ) m =
        (1 / 2 : ℂ) * (
          (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            c j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ))) +
          (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            c j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((-θ : ℝ) : ℂ)))) := by
      rw [← hpos, ← hneg]; ring
    rw [havg, ← Finset.sum_add_distrib, Finset.mul_sum]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Polynomial.Chebyshev.T_complex_cos]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.cos]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (θ : ℂ)) =
        Complex.exp ((j : ℂ) * (2 * (Real.pi : ℂ) * (θ : ℂ)) * Complex.I) := by congr 1; ring
    have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((-θ : ℝ) : ℂ)) =
        Complex.exp (-((j : ℂ) * (2 * (Real.pi : ℂ) * (θ : ℂ))) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, h2]; ring

end Dynamics
