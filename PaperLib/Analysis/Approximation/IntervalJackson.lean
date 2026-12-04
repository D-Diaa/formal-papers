module

public import PaperLib.Algebra.Polynomial.ConstructiveApproximationCarleman.BernsteinOperator
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.Polynomial.Bernstein
import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Algebraic Jackson Rates and Bernstein Coefficient Stability on `[0, 1]`

Through the cosine map $\phi(\theta) = (1 + \cos \theta) / 2 : \mathbb{R} \to [0, 1]$, this module
transfers periodic Jackson approximation and trigonometric Bernstein derivative bounds on
`AddCircle (2 * Real.pi)` to algebraic polynomials on `[0, 1]`, establishes the sharp
boundary-weighted second-derivative Bernstein–Markov inequality $x(1 - x)|P''(x)| \le 2 d^2 M$, and
proves uniform perturbation and finite-dimensional invertibility of
`PaperLib.Polynomial.bernsteinOperator N` on degree-`≤ d` polynomials whenever $N \ge 4 d^2$.

## Main declarations

- `Polynomial.exists_natDegree_le_abs_sub_le_of_contDiffOn`: algebraic Jackson direct theorem on
  `[0, 1]` at rate $O(d^{-k})$ for $C^k[0, 1]$ functions.
- `Polynomial.exists_natDegree_le_abs_sub_le_of_holderOnWith_iteratedDerivWithin`: algebraic Jackson
  direct theorem on `[0, 1]` at rate $O(d^{-(k + \alpha)})$ for $C^k[0, 1]$ functions with
  $\alpha$-Hölder $k$-th derivative.
- `Polynomial.mul_one_sub_mul_abs_eval_second_derivative_le` and
  `Polynomial.mul_one_sub_mul_abs_eval_second_derivative_chebyshev_two`: sharp boundary-weighted
  second-derivative Bernstein–Markov inequality $x(1 - x)|P''(x)| \le 2 d^2 M$ on `[0, 1]` and its
  quadratic Chebyshev attainment witness.
- `Polynomial.natDegree_bernsteinOperator_eval_le`: degree preservation of `bernsteinOperator N` on
  polynomials.
- `Polynomial.abs_eval_bernsteinOperator_sub_le_of_natDegree_le`: uniform Bernstein operator
  perturbation bound $|(B_N P)(x) - P(x)| \le (2 d^2 / N) M$ on `[0, 1]`.
- `Polynomial.exists_bernsteinPolynomial_coeff_sub_le_of_natDegree_le`: existence of degree-`N`
  Bernstein basis coefficients within $(4 d^2 / N) M$ of grid evaluations for $N \ge 4 d^2$.
-/

public section

open Filter Metric Set
open scoped BigOperators NNReal Polynomial

namespace Polynomial

open PaperLib.Polynomial

local instance instFactTwoPiPosIntervalJackson : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-! ### 1. Cosine Lift and Even Trigonometric-to-Chebyshev Transfer -/

private noncomputable def unitCosMap (θ : ℝ) : ℝ := (1 + Real.cos θ) / 2

private lemma unitCosMap_mem_Icc (θ : ℝ) : unitCosMap θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by dsimp [unitCosMap]; linarith [Real.neg_one_le_cos θ],
    by dsimp [unitCosMap]; linarith [Real.cos_le_one θ]⟩

private lemma unitCosMap_neg (θ : ℝ) : unitCosMap (-θ) = unitCosMap θ := by
  simp [unitCosMap]

private lemma unitCosMap_periodic : Function.Periodic unitCosMap (2 * Real.pi) := fun θ ↦ by
  simp [unitCosMap, Real.cos_periodic θ]

private lemma contDiff_unitCosMap {n : WithTop ℕ∞} : ContDiff ℝ n unitCosMap := by
  unfold unitCosMap; fun_prop

private lemma hasDerivAt_unitCosMap (θ : ℝ) :
    HasDerivAt unitCosMap (-Real.sin θ / 2) θ := by
  unfold unitCosMap
  simpa using ((hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_cos θ)).div_const 2

private lemma lipschitzWith_unitCosMap : LipschitzWith 1 unitCosMap := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun θ ↦ (hasDerivAt_unitCosMap θ).differentiableAt)
    fun θ ↦ ?_
  rw [(hasDerivAt_unitCosMap θ).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_one, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
  have hsin : |Real.sin θ| / 2 ≤ 1 / 2 := by linarith [Real.abs_sin_le_one θ]
  linarith

private lemma unitCosMap_arccos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitCosMap (Real.arccos (2 * x - 1)) = x := by
  have hmem : 2 * x - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  dsimp [unitCosMap]
  rw [Real.cos_arccos hmem.1 hmem.2]
  ring

private lemma fourier_twoPi_coe_re_symm (m : ℤ) (c : ℂ) (θ : ℝ) :
    ((c * fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi))).re +
        (c * fourier (T := 2 * Real.pi) m ((-θ : ℝ) : AddCircle (2 * Real.pi))).re) / 2 =
      c.re * (Chebyshev.T ℝ (m.natAbs : ℕ)).eval (Real.cos θ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg1 : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  have harg2 : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((-θ : ℝ) : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) =
      (((-(m : ℝ) * θ : ℝ)) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [fourier_coe_apply, fourier_coe_apply, harg1, harg2]
  have hexp1 : Complex.exp ((((m : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos ((m : ℝ) * θ) : ℂ) + (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos ((m : ℝ) * θ) : ℂ) - (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -(m : ℝ) * θ = -((m : ℝ) * θ) by ring, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hre : ((c * Complex.exp ((((m : ℝ) * θ : ℝ) : ℂ) * Complex.I)).re +
      (c * Complex.exp (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I)).re) / 2 =
      c.re * Real.cos ((m : ℝ) * θ) := by
    rw [hexp1, hexp2]
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  congr 1
  have hT := Chebyshev.T_real_cos θ (m.natAbs : ℤ)
  rw [Int.cast_natCast] at hT
  have hcos_abs : Real.cos ((m : ℝ) * θ) = Real.cos ((m.natAbs : ℝ) * θ) := by
    rcases le_or_gt 0 m with hm | hm
    · have h1 : (m.natAbs : ℝ) = (m : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hm)
      rw [h1]
    · have h1 : (m.natAbs : ℝ) = -(m : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using
          congrArg (Int.cast : ℤ → ℝ) (Int.ofNat_natAbs_of_nonpos hm.le)
      rw [h1, neg_mul, Real.cos_neg]
  rw [hcos_abs, ← hT]

private lemma exists_natDegree_le_abs_sub_le_bestTrigError (d : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    let F : ℝ → ℂ := fun θ ↦ (f (unitCosMap θ) : ℂ)
    have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ by simp [F, unitCosMap_periodic θ]
    have hcont : Continuous F := Complex.continuous_ofReal.comp
      (hf_cont.comp_continuous (contDiff_unitCosMap (n := 0)).continuous unitCosMap_mem_Icc)
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |f x - P.eval x| ≤
        AddCircle.bestTrigError d (AddCircle.liftPeriodic (T := 2 * Real.pi) F hper hcont) := by
  intro F hper hcont
  set g := AddCircle.liftPeriodic (T := 2 * Real.pi) F hper hcont
  obtain ⟨Q, hQ_mem, hQ_err⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq d g
  set b := AddCircle.trigPolyBasis (T := 2 * Real.pi) d
  set c := b.repr ⟨Q, hQ_mem⟩
  let P : ℝ[X] := ∑ m : Finset.Icc (-(d : ℤ)) d,
    C (c m).re * (Chebyshev.T ℝ (m.1.natAbs : ℤ)).comp (C 2 * X - 1)
  have hlin_deg : (C (2 : ℝ) * X - 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  have hP_deg : P.natDegree ≤ d := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    have hm_mem := Finset.mem_Icc.mp m.2
    have hm_abs : m.1.natAbs ≤ d := by omega
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp.trans_le ?_)
    have hT_deg : (Chebyshev.T ℝ (m.1.natAbs : ℤ)).natDegree ≤ m.1.natAbs := by
      rw [Chebyshev.natDegree_T]
      exact (Int.natAbs_natCast _).le
    nlinarith
  have hQ_eval : ∀ θ : ℝ, Q (θ : AddCircle (2 * Real.pi)) =
      ∑ m : Finset.Icc (-(d : ℤ)) d,
        c m * fourier (T := 2 * Real.pi) m.1 (θ : AddCircle (2 * Real.pi)) := fun θ ↦ by
    have hrepr := congrArg (fun u : AddCircle.trigPolySubspace (2 * Real.pi) d ↦
      (u : C(AddCircle (2 * Real.pi), ℂ)) (θ : AddCircle (2 * Real.pi))) (b.sum_repr ⟨Q, hQ_mem⟩)
    simpa [c, b, smul_eq_mul] using hrepr.symm
  have hP_eval_cos : ∀ θ : ℝ, P.eval (unitCosMap θ) =
      ((Q (θ : AddCircle (2 * Real.pi))).re +
        (Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re) / 2 := fun θ ↦ by
    have hcomp_cos : (C (2 : ℝ) * X - 1).eval (unitCosMap θ) = Real.cos θ := by
      simp [unitCosMap]; ring
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_comp, hcomp_cos]
    rw [hQ_eval θ, hQ_eval (-θ), Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ ↦ (fourier_twoPi_coe_re_symm m.1 (c m) θ).symm
  refine ⟨P, hP_deg, fun x hx ↦ ?_⟩
  set θ := Real.arccos (2 * x - 1)
  have hx_eq : unitCosMap θ = x := unitCosMap_arccos hx
  rw [← hx_eq, hP_eval_cos θ]
  have h1 : |f (unitCosMap θ) - (Q (θ : AddCircle (2 * Real.pi))).re| ≤
      AddCircle.bestTrigError d g := by
    have hpt := (g - Q).norm_coe_le_norm (θ : AddCircle (2 * Real.pi))
    rw [hQ_err] at hpt
    have hre_le := (Complex.abs_re_le_norm ((g - Q) (θ : AddCircle (2 * Real.pi)))).trans hpt
    simpa [g, F] using hre_le
  have h2 : |f (unitCosMap θ) - (Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re| ≤
      AddCircle.bestTrigError d g := by
    have hpt := (g - Q).norm_coe_le_norm ((-θ : ℝ) : AddCircle (2 * Real.pi))
    rw [hQ_err] at hpt
    have hre_le := (Complex.abs_re_le_norm ((g - Q) ((-θ : ℝ) : AddCircle (2 * Real.pi)))).trans hpt
    rw [ContinuousMap.sub_apply, Complex.sub_re] at hre_le
    have hcoe_g : (g ((-θ : ℝ) : AddCircle (2 * Real.pi))).re = f (unitCosMap θ) := by
      dsimp [g]
      rw [← AddCircle.coe_neg, AddCircle.liftPeriodic_coe]
      simp [F, unitCosMap_neg]
    rwa [hcoe_g] at hre_le
  rw [show f (unitCosMap θ) -
      ((Q (θ : AddCircle (2 * Real.pi))).re +
        (Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re) / 2 =
      ((f (unitCosMap θ) - (Q (θ : AddCircle (2 * Real.pi))).re) +
        (f (unitCosMap θ) - (Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re)) / 2 by ring,
    abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [abs_add_le (f (unitCosMap θ) - (Q (θ : AddCircle (2 * Real.pi))).re)
    (f (unitCosMap θ) - (Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re)]

/-! ### 2. Iterated Derivatives of Cosine Lifts and Algebraic Jackson Direct Theorems -/

/-- **Algebraic Jackson direct theorem on `[0, 1]` for $C^k$ functions**: for every `k : ℕ` and
every `f` that is $C^k$ on `[0, 1]`, there exists `C > 0` such that for all `d ≥ 1` there is a
polynomial `P : ℝ[X]` of degree `≤ d` satisfying `|f x - P.eval x| ≤ C * d ^ (-k)` on `[0, 1]`. -/
theorem exists_natDegree_le_abs_sub_le_of_contDiffOn {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (Set.Icc (0 : ℝ) 1)) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d →
      ∃ P : ℝ[X], P.natDegree ≤ d ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - P.eval x| ≤ C * (d : ℝ) ^ (-(k : ℝ)) := by
  let F : ℝ → ℂ := fun θ ↦ (f (unitCosMap θ) : ℂ)
  have hF_real : ContDiff ℝ k (f ∘ unitCosMap) :=
    hf.comp_contDiff contDiff_unitCosMap unitCosMap_mem_Icc
  have hF_cd : ContDiff ℝ k F := Complex.ofRealCLM.contDiff.of_le le_top |>.comp hF_real
  have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ by simp [F, unitCosMap_periodic θ]
  set gk := AddCircle.liftPeriodic (T := 2 * Real.pi) (iteratedDeriv k F)
    (hper.iteratedDeriv k) (hF_cd.continuous_iteratedDeriv k le_rfl)
  let K₀ : ℝ := (2 * (2 + Real.sqrt 2) * (2 * Real.pi)) ^ k * ‖gk‖ + 1
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨K₀, hK₀_pos, fun d hd ↦ ?_⟩
  obtain ⟨P, hP_deg, hP_err⟩ :=
    exists_natDegree_le_abs_sub_le_bestTrigError d hf.continuousOn
  refine ⟨P, hP_deg, fun x hx ↦ (hP_err x hx).trans ?_⟩
  have hjack := AddCircle.bestTrigError_liftPeriodic_le_norm_iteratedDeriv
    (T := 2 * Real.pi) k d hper hF_cd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_le : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hdiv_pow : (2 * (2 + Real.sqrt 2) * (2 * Real.pi) / ((d : ℝ) + 1)) ^ k ≤
      (2 * (2 + Real.sqrt 2) * (2 * Real.pi)) ^ k * (d : ℝ) ^ (-(k : ℝ)) := by
    rw [div_eq_mul_inv, mul_pow, Real.rpow_neg hd_pos.le, Real.rpow_natCast, inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (pow_pos hd_pos k) (pow_le_pow_left₀ hd_pos.le hd_le k)
  have hmul : (2 * (2 + Real.sqrt 2) * (2 * Real.pi) / ((d : ℝ) + 1)) ^ k * ‖gk‖ ≤
      ((2 * (2 + Real.sqrt 2) * (2 * Real.pi)) ^ k * ‖gk‖) * (d : ℝ) ^ (-(k : ℝ)) :=
    (mul_le_mul_of_nonneg_right hdiv_pow (norm_nonneg gk)).trans_eq (by ring)
  have hK₀_le : (2 * (2 + Real.sqrt 2) * (2 * Real.pi)) ^ k * ‖gk‖ ≤ K₀ := by
    dsimp [K₀]; linarith
  exact hjack.trans (hmul.trans (mul_le_mul_of_nonneg_right hK₀_le (by positivity)))

private noncomputable def bellCosWeight : ℕ → ℕ → ℝ → ℝ
  | 0, 0 => fun _ ↦ 1
  | 0, _ + 1 => fun _ ↦ 0
  | m + 1, r => fun θ ↦ deriv (bellCosWeight m r) θ +
      if 1 ≤ r then bellCosWeight m (r - 1) θ * (-Real.sin θ / 2) else 0

private lemma contDiff_bellCosWeight (m r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bellCosWeight m r) := by
  induction m generalizing r with
  | zero =>
    cases r <;> simp only [bellCosWeight] <;> fun_prop
  | succ m ih =>
    unfold bellCosWeight
    refine ((contDiff_infty_iff_deriv.mp (ih r)).2).add ?_
    split_ifs
    · exact (ih (r - 1)).mul (by fun_prop)
    · exact contDiff_const

private lemma periodic_bellCosWeight (m r : ℕ) :
    Function.Periodic (bellCosWeight m r) (2 * Real.pi) := by
  induction m generalizing r with
  | zero =>
    cases r <;> intro θ <;> simp [bellCosWeight]
  | succ m ih =>
    intro θ
    simp only [bellCosWeight, (ih r).deriv θ]
    split_ifs
    · rw [ih (r - 1) θ, Real.sin_periodic θ]
    · rfl

private lemma bellCosWeight_eq_zero_of_gt {m r : ℕ} (hr : m < r) :
    bellCosWeight m r = fun _ ↦ 0 := by
  induction m generalizing r with
  | zero =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rfl
  | succ m ih =>
    ext θ
    have hr1 : m < r := by omega
    have hr2 : m < r - 1 := by omega
    simp [bellCosWeight, ih hr1, ih hr2]

private lemma iteratedDeriv_comp_unitCosMap {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (Set.Icc (0 : ℝ) 1)) {m : ℕ} (hm : m ≤ k) (θ : ℝ) :
    iteratedDeriv m (f ∘ unitCosMap) θ =
      ∑ r ∈ Finset.range (m + 1),
        bellCosWeight m r θ * iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1) (unitCosMap θ) := by
  induction m generalizing θ with
  | zero =>
    simp [bellCosWeight]
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hfun : iteratedDeriv m (f ∘ unitCosMap) = fun ψ ↦
        ∑ r ∈ Finset.range (m + 1),
          bellCosWeight m r ψ * iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1) (unitCosMap ψ) :=
      _root_.funext fun ψ ↦ ih hm_lt.le ψ
    rw [iteratedDeriv_succ, hfun]
    have hd_sum : HasDerivAt
        (fun ψ ↦ ∑ r ∈ Finset.range (m + 1),
          bellCosWeight m r ψ * iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1) (unitCosMap ψ))
        (∑ r ∈ Finset.range (m + 1),
          (deriv (bellCosWeight m r) θ *
              iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1) (unitCosMap θ) +
            bellCosWeight m r θ *
              (iteratedDerivWithin (r + 1) f (Set.Icc (0 : ℝ) 1) (unitCosMap θ) *
                (-Real.sin θ / 2)))) θ := by
      refine HasDerivAt.fun_sum fun r hr ↦ ?_
      have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hr_lt : r < k := lt_of_le_of_lt hr_le hm_lt
      have hg_diff : DifferentiableOn ℝ (iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1))
          (Set.Icc (0 : ℝ) 1) :=
        hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hr_lt) hu
      have hg_dw : HasDerivWithinAt (iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1))
          (iteratedDerivWithin (r + 1) f (Set.Icc (0 : ℝ) 1) (unitCosMap θ))
          (Set.Icc (0 : ℝ) 1) (unitCosMap θ) := by
        rw [iteratedDerivWithin_succ]
        exact (hg_diff (unitCosMap θ) (unitCosMap_mem_Icc θ)).hasDerivWithinAt
      have hg_comp : HasDerivAt
          (fun ψ ↦ iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1) (unitCosMap ψ))
          (iteratedDerivWithin (r + 1) f (Set.Icc (0 : ℝ) 1) (unitCosMap θ) *
            (-Real.sin θ / 2)) θ :=
        hg_dw.comp_hasDerivAt θ (hasDerivAt_unitCosMap θ)
          (Filter.Eventually.of_forall unitCosMap_mem_Icc)
      have hb_d : HasDerivAt (bellCosWeight m r) (deriv (bellCosWeight m r) θ) θ :=
        ((contDiff_bellCosWeight m r).differentiable (by simp) θ).hasDerivAt
      exact hb_d.mul hg_comp
    rw [hd_sum.deriv, Finset.sum_add_distrib]
    have hs1 : ∑ r ∈ Finset.range (m + 1),
          deriv (bellCosWeight m r) θ *
            iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1) (unitCosMap θ) =
        ∑ r ∈ Finset.range (m + 2),
          deriv (bellCosWeight m r) θ *
            iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1) (unitCosMap θ) := by
      rw [Finset.sum_range_succ (n := m + 1), bellCosWeight_eq_zero_of_gt (Nat.lt_succ_self m),
        deriv_const, zero_mul, add_zero]
    have hs2 : ∑ r ∈ Finset.range (m + 1),
          bellCosWeight m r θ *
            (iteratedDerivWithin (r + 1) f (Set.Icc (0 : ℝ) 1) (unitCosMap θ) *
              (-Real.sin θ / 2)) =
        ∑ r ∈ Finset.range (m + 2),
          (if 1 ≤ r then bellCosWeight m (r - 1) θ * (-Real.sin θ / 2) else 0) *
            iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1) (unitCosMap θ) := by
      symm
      rw [Finset.sum_range_succ' _ (m + 1)]
      have h0 : (if 1 ≤ 0 then bellCosWeight m (0 - 1) θ * (-Real.sin θ / 2) else 0) *
          iteratedDerivWithin 0 f (Set.Icc (0 : ℝ) 1) (unitCosMap θ) = 0 := by simp
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [show 1 ≤ r + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      ring
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [bellCosWeight]; ring

private lemma iteratedDeriv_ofReal_comp {g : ℝ → ℝ} {k : ℕ} (hg : ContDiff ℝ k g) (θ : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (g t : ℂ)) θ = Complex.ofReal (iteratedDeriv k g θ) := by
  induction k generalizing g θ with
  | zero => simp
  | succ m ih =>
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))
    have hgd : ContDiff ℝ m (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have hfun : deriv (fun t : ℝ ↦ (g t : ℂ)) = fun t ↦ Complex.ofReal (deriv g t) :=
      _root_.funext fun t ↦ (((hg1.differentiable one_ne_zero t).hasDerivAt).ofReal_comp).deriv
    rw [iteratedDeriv_succ', hfun, ih hgd θ, ← iteratedDeriv_succ']

private lemma exists_bound_and_lipschitz_bellCosWeight (m r : ℕ) :
    ∃ B L : ℝ≥0, (∀ θ : ℝ, |bellCosWeight m r θ| ≤ B) ∧ LipschitzWith L (bellCosWeight m r) := by
  have hcd := contDiff_bellCosWeight m r
  have hper := periodic_bellCosWeight m r
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨θ₀, -, hθ₀⟩ := isCompact_Icc.exists_isMaxOn hne hcd.continuous.nnNorm.continuousOn
  obtain ⟨θ₁, -, hθ₁⟩ := isCompact_Icc.exists_isMaxOn hne
    ((contDiff_infty_iff_deriv.mp hcd).2).continuous.nnNorm.continuousOn
  let B : ℝ≥0 := ‖bellCosWeight m r θ₀‖₊
  let L : ℝ≥0 := ‖deriv (bellCosWeight m r) θ₁‖₊
  have hmem_mod : ∀ θ : ℝ, ∃ ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      bellCosWeight m r θ = bellCosWeight m r ψ ∧
      deriv (bellCosWeight m r) θ = deriv (bellCosWeight m r) ψ := fun θ ↦ by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let q : ℤ := ⌊θ / (2 * Real.pi)⌋
    let ψ : ℝ := θ - q * (2 * Real.pi)
    have hψ0 : 0 ≤ ψ := by
      dsimp [ψ, q]
      have := Int.floor_le (θ / (2 * Real.pi))
      exact sub_nonneg.mpr ((le_div_iff₀ h2pi).mp this)
    have hψ1 : ψ ≤ 2 * Real.pi := by
      dsimp [ψ, q]
      have := (Int.lt_floor_add_one (θ / (2 * Real.pi))).le
      have hmul := (div_le_iff₀ h2pi).mp this
      linarith
    refine ⟨ψ, ⟨hψ0, hψ1⟩, ?_, ?_⟩
    · exact (hper.sub_int_mul_eq q).symm
    · exact (hper.deriv.sub_int_mul_eq q).symm
  refine ⟨B, L, fun θ ↦ ?_, ?_⟩
  · obtain ⟨ψ, hψ_mem, h1, -⟩ := hmem_mod θ
    rw [h1, ← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe]
    exact hθ₀ hψ_mem
  · refine lipschitzWith_of_nnNorm_deriv_le (hcd.differentiable (by simp)) fun θ ↦ ?_
    obtain ⟨ψ, hψ_mem, -, h2⟩ := hmem_mod θ
    rw [h2]
    exact hθ₁ hψ_mem

private lemma holderOnWith_iteratedDerivWithin_of_lt {f : ℝ → ℝ} {k r : ℕ} {α : ℝ≥0}
    (hf : ContDiffOn ℝ k f (Set.Icc (0 : ℝ) 1)) (hr : r < k) (hα1 : α ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1))
      (Set.Icc (0 : ℝ) 1) := by
  let s := Set.Icc (0 : ℝ) 1
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hg_diff : DifferentiableOn ℝ (iteratedDerivWithin r f s) s :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hr) hu
  have hd_cont : ContinuousOn (derivWithin (iteratedDerivWithin r f s) s) s := by
    rw [← iteratedDerivWithin_succ]
    exact hf.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.succ_le_of_lt hr) hu
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hd_cont.nnNorm
  have hlip : LipschitzOnWith ‖derivWithin (iteratedDerivWithin r f s) s x₀‖₊
      (iteratedDerivWithin r f s) s :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_derivWithin_le hg_diff fun x hx ↦ hx₀ hx
  refine ⟨_, (hlip.holderOnWith.of_le (D := (1 : ℝ≥0)) (fun x hx y hy ↦ ?_) hα1)⟩
  rw [edist_dist, Real.dist_eq]
  have habs : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  simpa using ENNReal.ofReal_le_ofReal habs

/-- **Algebraic Jackson direct theorem on `[0, 1]` for Hölder-differentiable functions**: if `f` is
$C^k$ on `[0, 1]` and `iteratedDerivWithin k f [0, 1]` satisfies `HolderOnWith K α` on `[0, 1]` with
`0 < α ≤ 1`, then there exists `C > 0` such that for all `d ≥ 1` there is `P : ℝ[X]` of degree `≤ d`
satisfying `|f x - P.eval x| ≤ C * d ^ (-(k + α))` on `[0, 1]`. -/
theorem exists_natDegree_le_abs_sub_le_of_holderOnWith_iteratedDerivWithin
    {f : ℝ → ℝ} {k : ℕ} {K α : ℝ≥0}
    (hf : ContDiffOn ℝ k f (Set.Icc (0 : ℝ) 1))
    (hα0 : 0 < (α : ℝ)) (hα1 : α ≤ 1)
    (hholder : HolderOnWith K α (iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1))
      (Set.Icc (0 : ℝ) 1)) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d →
      ∃ P : ℝ[X], P.natDegree ≤ d ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - P.eval x| ≤ C * (d : ℝ) ^ (-((k : ℝ) + (α : ℝ))) := by
  let s := Set.Icc (0 : ℝ) 1
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hall_holder : ∀ r ≤ k, ∃ Cr Mr : ℝ, 0 ≤ Cr ∧ 0 ≤ Mr ∧
      (∀ x ∈ s, |iteratedDerivWithin r f s x| ≤ Mr) ∧
      (∀ x ∈ s, ∀ y ∈ s,
        |iteratedDerivWithin r f s x - iteratedDerivWithin r f s y| ≤
          Cr * |x - y| ^ (α : ℝ)) := by
    intro r hr
    have hr_cont : ContinuousOn (iteratedDerivWithin r f s) s :=
      hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hr) hu
    obtain ⟨x₀, -, hx₀⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hr_cont.abs
    have hMr : ∀ x ∈ s, |iteratedDerivWithin r f s x| ≤ |iteratedDerivWithin r f s x₀| :=
      fun x hx ↦ hx₀ hx
    have hhold_r : ∃ C : ℝ≥0, HolderOnWith C α (iteratedDerivWithin r f s) s := by
      rcases eq_or_lt_of_le hr with rfl | hr_lt
      · exact ⟨K, hholder⟩
      · exact holderOnWith_iteratedDerivWithin_of_lt hf hr_lt hα1
    obtain ⟨Cr, hCr⟩ := hhold_r
    refine ⟨(Cr : ℝ), |iteratedDerivWithin r f s x₀|, Cr.coe_nonneg, abs_nonneg _, hMr,
      fun x hx y hy ↦ ?_⟩
    simpa [Real.dist_eq] using hCr.dist_le hx hy
  choose Cr Mr hCr0 hMr0 hMr_bnd hCr_hold using hall_holder
  choose Br Lr hBr_bnd hLr_lip using fun r : ℕ ↦ exists_bound_and_lipschitz_bellCosWeight k r
  let termConst : ℕ → ℝ := fun r ↦
    if hr : r ≤ k then
      (Br r : ℝ) * Cr r hr + Mr r hr * (Lr r : ℝ) * Real.pi ^ (1 - (α : ℝ))
    else 0
  let L_tot : ℝ := ∑ r ∈ Finset.range (k + 1), termConst r
  have hL_tot_nonneg : 0 ≤ L_tot := Finset.sum_nonneg fun r _ ↦ by
    dsimp [termConst]
    split_ifs with hr
    · have h1 := hCr0 r hr
      have h2 := hMr0 r hr
      positivity
    · exact le_rfl
  have hiter_hold : ∀ θ₁ θ₂ : ℝ, |θ₁ - θ₂| ≤ Real.pi →
      |iteratedDeriv k (f ∘ unitCosMap) θ₁ - iteratedDeriv k (f ∘ unitCosMap) θ₂| ≤
        L_tot * |θ₁ - θ₂| ^ (α : ℝ) := by
    intro θ₁ θ₂ hθ_pi
    rw [iteratedDeriv_comp_unitCosMap hf le_rfl θ₁, iteratedDeriv_comp_unitCosMap hf le_rfl θ₂,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr_mem ↦ ?_
    have hr : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    have hsplit : bellCosWeight k r θ₁ * iteratedDerivWithin r f s (unitCosMap θ₁) -
        bellCosWeight k r θ₂ * iteratedDerivWithin r f s (unitCosMap θ₂) =
        bellCosWeight k r θ₁ *
          (iteratedDerivWithin r f s (unitCosMap θ₁) -
            iteratedDerivWithin r f s (unitCosMap θ₂)) +
        iteratedDerivWithin r f s (unitCosMap θ₂) *
          (bellCosWeight k r θ₁ - bellCosWeight k r θ₂) := by ring
    have hφ_le : |unitCosMap θ₁ - unitCosMap θ₂| ≤ |θ₁ - θ₂| := by
      simpa [Real.dist_eq] using lipschitzWith_unitCosMap.dist_le_mul θ₁ θ₂
    have h1 : |iteratedDerivWithin r f s (unitCosMap θ₁) -
        iteratedDerivWithin r f s (unitCosMap θ₂)| ≤ Cr r hr * |θ₁ - θ₂| ^ (α : ℝ) :=
      (hCr_hold r hr _ (unitCosMap_mem_Icc θ₁) _ (unitCosMap_mem_Icc θ₂)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hφ_le hα0.le) (hCr0 r hr))
    have h2 : |bellCosWeight k r θ₁ - bellCosWeight k r θ₂| ≤
        (Lr r : ℝ) * Real.pi ^ (1 - (α : ℝ)) * |θ₁ - θ₂| ^ (α : ℝ) := by
      have hlip_b : |bellCosWeight k r θ₁ - bellCosWeight k r θ₂| ≤ (Lr r : ℝ) * |θ₁ - θ₂| := by
        simpa [Real.dist_eq] using (hLr_lip r).dist_le_mul θ₁ θ₂
      rcases eq_or_lt_of_le (abs_nonneg (θ₁ - θ₂)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα0.ne', mul_zero]
        rw [← h0, mul_zero] at hlip_b
        exact hlip_b
      · have hexp : |θ₁ - θ₂| = |θ₁ - θ₂| ^ (1 - (α : ℝ)) * |θ₁ - θ₂| ^ (α : ℝ) := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        have h1α : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hα1)
        have hpi_pow : |θ₁ - θ₂| ^ (1 - (α : ℝ)) ≤ Real.pi ^ (1 - (α : ℝ)) :=
          Real.rpow_le_rpow hpos.le hθ_pi h1α
        refine hlip_b.trans ?_
        calc
          (Lr r : ℝ) * |θ₁ - θ₂|
            = (Lr r : ℝ) * (|θ₁ - θ₂| ^ (1 - (α : ℝ)) * |θ₁ - θ₂| ^ (α : ℝ)) := by
              rw [← hexp]
          _ ≤ (Lr r : ℝ) * (Real.pi ^ (1 - (α : ℝ)) * |θ₁ - θ₂| ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpi_pow (by positivity)) (Lr r).coe_nonneg
          _ = (Lr r : ℝ) * Real.pi ^ (1 - (α : ℝ)) * |θ₁ - θ₂| ^ (α : ℝ) := by ring
    have hterm_eq : termConst r =
        (Br r : ℝ) * Cr r hr + Mr r hr * (Lr r : ℝ) * Real.pi ^ (1 - (α : ℝ)) := by
      simp [termConst, hr]
    rw [hsplit, hterm_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hb1 := mul_le_mul (hBr_bnd r θ₁) h1 (abs_nonneg _) (Br r).coe_nonneg
    have hb2 := mul_le_mul (hMr_bnd r hr _ (unitCosMap_mem_Icc θ₂)) h2 (abs_nonneg _) (hMr0 r hr)
    linarith
  let F : ℝ → ℂ := fun θ ↦ (f (unitCosMap θ) : ℂ)
  have hF_real : ContDiff ℝ k (f ∘ unitCosMap) :=
    hf.comp_contDiff contDiff_unitCosMap unitCosMap_mem_Icc
  have hF_cd : ContDiff ℝ k F := Complex.ofRealCLM.contDiff.of_le le_top |>.comp hF_real
  have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ by simp [F, unitCosMap_periodic θ]
  set gk := AddCircle.liftPeriodic (T := 2 * Real.pi) (iteratedDeriv k F)
    (hper.iteratedDeriv k) (hF_cd.continuous_iteratedDeriv k le_rfl)
  have hgk_hold : ∀ u v : AddCircle (2 * Real.pi),
      ‖gk u - gk v‖ ≤ L_tot * (dist u v) ^ (α : ℝ) := by
    intro u v
    obtain ⟨v₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    set vbar : AddCircle (2 * Real.pi) := (v₀ : AddCircle (2 * Real.pi))
    set z := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (u - vbar)
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hz_coe : ((z : ℝ) : AddCircle (2 * Real.pi)) = u - vbar :=
      AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := -Real.pi)
    have hz_abs : |(z : ℝ)| ≤ |2 * Real.pi| / 2 := by
      rw [abs_of_pos h2pi_pos, abs_le]
      exact ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
    have hdist_eq : dist u vbar = |(z : ℝ)| := by
      rw [dist_eq_norm, ← hz_coe,
        (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2pi_pos.ne').mpr hz_abs]
    have hu_eq : u = ((v₀ + (z : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, hz_coe]; change u = vbar + (u - vbar); abel
    have hz_pi : |(z : ℝ)| ≤ Real.pi := by
      rw [abs_of_pos h2pi_pos] at hz_abs; linarith
    have hF_deriv : ∀ θ : ℝ,
        iteratedDeriv k F θ = Complex.ofReal (iteratedDeriv k (f ∘ unitCosMap) θ) :=
      fun θ ↦ iteratedDeriv_ofReal_comp hF_real θ
    change ‖gk u - gk vbar‖ ≤ L_tot * (dist u vbar) ^ (α : ℝ)
    rw [hdist_eq, hu_eq]
    dsimp only [gk, vbar]
    rw [AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe, hF_deriv, hF_deriv,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa [add_sub_cancel_left] using hiter_hold (v₀ + (z : ℝ)) v₀ (by simpa using hz_pi)
  let c1 : ℝ := 2 * (2 + Real.sqrt 2) * (2 * Real.pi)
  let c2 : ℝ := (1 + 1 / Real.sqrt 2) * L_tot * (4 * Real.pi) ^ (α : ℝ)
  let K₀ : ℝ := c1 ^ k * c2 + 1
  have hK₀_pos : 0 < K₀ := by
    have : 0 ≤ c1 ^ k * c2 := by dsimp [c1, c2]; positivity
    dsimp [K₀]; linarith
  refine ⟨K₀, hK₀_pos, fun d hd ↦ ?_⟩
  obtain ⟨P, hP_deg, hP_err⟩ :=
    exists_natDegree_le_abs_sub_le_bestTrigError d hf.continuousOn
  refine ⟨P, hP_deg, fun x hx ↦ (hP_err x hx).trans ?_⟩
  have hjack_k := AddCircle.bestTrigError_liftPeriodic_le_iteratedDeriv
    (T := 2 * Real.pi) k d hper hF_cd
  have hjack_0 := AddCircle.bestTrigError_le_supModulus d gk
  have hδ_pos : 0 ≤ 2 * (2 * Real.pi) / ((d : ℝ) + 1) := by positivity
  have hmod := AddCircle.supModulus_le_of_norm_sub_le_mul_dist_rpow hα0.le hL_tot_nonneg hgk_hold
    hδ_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hgk_err : AddCircle.bestTrigError d gk ≤ c2 * ((d : ℝ) + 1) ^ (-(α : ℝ)) := by
    refine hjack_0.trans ((mul_le_mul_of_nonneg_left hmod (by positivity)).trans_eq ?_)
    rw [show 2 * (2 * Real.pi) / ((d : ℝ) + 1) = (4 * Real.pi) * ((d : ℝ) + 1)⁻¹ by ring,
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hd1_pos.le, ← Real.rpow_neg hd1_pos.le]
    dsimp [c2]; ring
  have hpow_k : (c1 / ((d : ℝ) + 1)) ^ k = c1 ^ k * ((d : ℝ) + 1) ^ (-(k : ℝ)) := by
    rw [div_eq_mul_inv, mul_pow, Real.rpow_neg hd1_pos.le, Real.rpow_natCast, inv_pow]
  have htot_d1 : AddCircle.bestTrigError d (AddCircle.liftPeriodic (T := 2 * Real.pi) F
      hper hF_cd.continuous) ≤ (c1 ^ k * c2) * ((d : ℝ) + 1) ^ (-((k : ℝ) + (α : ℝ))) := by
    refine hjack_k.trans ?_
    change (c1 / ((d : ℝ) + 1)) ^ k * AddCircle.bestTrigError d gk ≤ _
    refine (mul_le_mul_of_nonneg_left hgk_err (by dsimp [c1]; positivity)).trans_eq ?_
    rw [hpow_k, show -((k : ℝ) + (α : ℝ)) = -(k : ℝ) + -(α : ℝ) by ring,
      Real.rpow_add hd1_pos]
    ring
  have hrpow_mono : ((d : ℝ) + 1) ^ (-((k : ℝ) + (α : ℝ))) ≤ (d : ℝ) ^ (-((k : ℝ) + (α : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos hd_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hc12_nn : 0 ≤ c1 ^ k * c2 := by dsimp [c1, c2]; positivity
  exact htot_d1.trans ((mul_le_mul_of_nonneg_left hrpow_mono hc12_nn).trans
    (mul_le_mul_of_nonneg_right (by dsimp [K₀]; linarith) (by positivity)))

/-! ### 3. Sharp Boundary-Weighted Second-Derivative Bernstein–Markov Inequality -/

private lemma phiTrigPoly_mem_trigPolySubspace :
    (((1 / 2 : ℝ) : ℂ) • ((1 : C(AddCircle (2 * Real.pi), ℂ)) +
      AddCircle.trigCosine (2 * Real.pi) 1)) ∈ AddCircle.trigPolySubspace (2 * Real.pi) 1 :=
  Submodule.smul_mem _ _ (Submodule.add_mem _
    (AddCircle.trigPolySubspace_mono (Nat.zero_le 1)
      (AddCircle.one_mem_trigPolySubspace (2 * Real.pi) 0))
    (AddCircle.trigCosine_mem_trigPolySubspace 1))

private lemma pow_mem_trigPolySubspace {u : C(AddCircle (2 * Real.pi), ℂ)}
    (hu : u ∈ AddCircle.trigPolySubspace (2 * Real.pi) 1) (r : ℕ) :
    u ^ r ∈ AddCircle.trigPolySubspace (2 * Real.pi) r := by
  induction r with
  | zero => exact AddCircle.one_mem_trigPolySubspace (2 * Real.pi) 0
  | succ r ih =>
    rw [pow_succ]
    exact AddCircle.mul_mem_trigPolySubspace ih hu

/-- **Boundary-weighted second-derivative Bernstein–Markov inequality on `[0, 1]`**: if `P : ℝ[X]`
has `P.natDegree ≤ d` and `|P.eval y| ≤ M` for all `y ∈ [0, 1]`, then
`x * (1 - x) * |P.derivative.derivative.eval x| ≤ 2 * d ^ 2 * M` for all `x ∈ [0, 1]`. -/
theorem mul_one_sub_mul_abs_eval_second_derivative_le {P : ℝ[X]} {d : ℕ} {M : ℝ}
    (hd : P.natDegree ≤ d) (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |P.eval y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * (1 - x) * |P.derivative.derivative.eval x| ≤ 2 * (d : ℝ) ^ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [zero_mul, zero_mul]; positivity
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [sub_self, mul_zero, zero_mul]; positivity
  have hmarkov_first : |P.derivative.eval x| ≤ 2 * (d : ℝ) ^ 2 * M := by
    let q : ℝ[X] := P.comp (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X)
    have hq_deg : ∀ j > d, q.coeff j = 0 := by
      intro j hj
      refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hj)
      have hlin : (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
      exact natDegree_comp.trans_le (by nlinarith)
    have hq_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |q.eval u| ≤ M := fun u hu ↦ by
      simp only [q, eval_comp, eval_add, eval_C, eval_mul, eval_X]
      exact hM _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu_mem : 2 * x - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hqd := abs_eval_derivative_le_sq_mul hq_deg hq_bnd hu_mem
    have hqd_eq : q.derivative.eval (2 * x - 1) = (1 / 2 : ℝ) * P.derivative.eval x := by
      simp only [q, derivative_comp, derivative_add, derivative_C, derivative_mul, derivative_X,
        zero_add, mul_one, zero_mul, eval_mul, eval_comp, eval_add, eval_C, eval_X]
      rw [show (1 / 2 : ℝ) + 1 / 2 * (2 * x - 1) = x by ring]
    rw [hqd_eq, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at hqd
    linarith
  set θ := Real.arccos (2 * x - 1)
  have hcos_θ : Real.cos θ = 2 * x - 1 :=
    Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])
  have hφ_θ : unitCosMap θ = x := unitCosMap_arccos hx
  have hsin_sq : (-Real.sin θ / 2) ^ 2 = x * (1 - x) := by
    have h := Real.sin_sq_add_cos_sq θ
    rw [hcos_θ] at h
    nlinarith
  let g : ℝ → ℝ := fun ψ ↦ P.eval (unitCosMap ψ)
  have hg_d1 : ∀ ψ : ℝ, HasDerivAt g (P.derivative.eval (unitCosMap ψ) * (-Real.sin ψ / 2)) ψ :=
    fun ψ ↦ (P.hasDerivAt (unitCosMap ψ)).comp ψ (hasDerivAt_unitCosMap ψ)
  have hg_d2 : HasDerivAt (deriv g)
      (x * (1 - x) * P.derivative.derivative.eval x -
        (Real.cos θ / 2) * P.derivative.eval x) θ := by
    have hfun : deriv g = fun ψ ↦ P.derivative.eval (unitCosMap ψ) * (-Real.sin ψ / 2) :=
      _root_.funext fun ψ ↦ (hg_d1 ψ).deriv
    rw [hfun]
    have hd_left : HasDerivAt (fun ψ ↦ P.derivative.eval (unitCosMap ψ))
        (P.derivative.derivative.eval x * (-Real.sin θ / 2)) θ := by
      rw [← hφ_θ]
      exact (P.derivative.hasDerivAt (unitCosMap θ)).comp θ (hasDerivAt_unitCosMap θ)
    have hd_right : HasDerivAt (fun ψ ↦ -Real.sin ψ / 2) (-Real.cos θ / 2) θ :=
      (Real.hasDerivAt_sin θ).neg.div_const 2
    convert hd_left.mul hd_right using 1
    rw [← hsin_sq, hφ_θ]
    ring
  let phiC : C(AddCircle (2 * Real.pi), ℂ) :=
    ((1 / 2 : ℝ) : ℂ) • (1 + AddCircle.trigCosine (2 * Real.pi) 1)
  have hphiC_coe : ∀ ψ : ℝ, phiC (ψ : AddCircle (2 * Real.pi)) = (unitCosMap ψ : ℂ) := fun ψ ↦ by
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    simp only [phiC, ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
      AddCircle.trigCosine_coe, Nat.cast_one, mul_one, unitCosMap, smul_eq_mul]
    rw [show 2 * Real.pi * ψ / (2 * Real.pi) = ψ by field_simp [hpi]]
    push_cast; ring
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ∑ r ∈ Finset.range (d + 1), (P.coeff r : ℂ) • phiC ^ r
  have hG_mem : G ∈ AddCircle.trigPolySubspace (2 * Real.pi) d :=
    Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _
      (AddCircle.trigPolySubspace_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
        (pow_mem_trigPolySubspace phiTrigPoly_mem_trigPolySubspace r))
  have hG_coe : ∀ ψ : ℝ, G (ψ : AddCircle (2 * Real.pi)) = (g ψ : ℂ) := fun ψ ↦ by
    simp only [G, ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.coe_pow,
      Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, hphiC_coe, smul_eq_mul, g]
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    push_cast; rfl
  have hG_norm : ‖G‖ ≤ M := by
    rw [ContinuousMap.norm_le _ hM0]
    intro u
    obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change ‖G (ψ : AddCircle (2 * Real.pi))‖ ≤ M
    rw [hG_coe ψ, Complex.norm_real, Real.norm_eq_abs]
    exact hM _ (unitCosMap_mem_Icc ψ)
  let Gsub : AddCircle.trigPolySubspace (2 * Real.pi) d := ⟨G, hG_mem⟩
  have hdG1 : deriv (fun ψ : ℝ ↦ (Gsub : C(AddCircle (2 * Real.pi), ℂ))
      (ψ : AddCircle (2 * Real.pi))) = fun ψ : ℝ ↦
        ((AddCircle.trigPolyDeriv (T := 2 * Real.pi) d Gsub :
          C(AddCircle (2 * Real.pi), ℂ)) (ψ : AddCircle (2 * Real.pi))) :=
    _root_.funext (AddCircle.deriv_coe_trigPoly Gsub)
  have hdG2 : deriv (deriv (fun ψ : ℝ ↦ (Gsub : C(AddCircle (2 * Real.pi), ℂ))
      (ψ : AddCircle (2 * Real.pi)))) θ =
      (((AddCircle.trigPolyDeriv (T := 2 * Real.pi) d)^[2] Gsub :
        C(AddCircle (2 * Real.pi), ℂ)) (θ : AddCircle (2 * Real.pi))) := by
    rw [hdG1, Function.iterate_succ_apply', Function.iterate_one]
    exact AddCircle.deriv_coe_trigPoly _ θ
  have hdG_real : deriv (deriv (fun ψ : ℝ ↦ (Gsub : C(AddCircle (2 * Real.pi), ℂ))
      (ψ : AddCircle (2 * Real.pi)))) θ = Complex.ofReal (deriv (deriv g) θ) := by
    have h1 : (fun ψ : ℝ ↦ (Gsub : C(AddCircle (2 * Real.pi), ℂ))
        (ψ : AddCircle (2 * Real.pi))) = fun ψ ↦ (g ψ : ℂ) := _root_.funext hG_coe
    have h2 : deriv (fun ψ : ℝ ↦ (g ψ : ℂ)) = fun ψ ↦ Complex.ofReal (deriv g ψ) :=
      _root_.funext fun ψ ↦
        (((hg_d1 ψ).ofReal_comp).deriv).trans (congrArg Complex.ofReal (hg_d1 ψ).deriv.symm)
    rw [h1, h2, (hg_d2.ofReal_comp).deriv, hg_d2.deriv]
  have hbern := AddCircle.norm_iterate_trigPolyDeriv_le (T := 2 * Real.pi) d 2 Gsub
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [show 2 * Real.pi * (d : ℝ) / (2 * Real.pi) = (d : ℝ) by field_simp [hpi]] at hbern
  have hg_d2_le : |deriv (deriv g) θ| ≤ (d : ℝ) ^ 2 * M := by
    have hpt := (((AddCircle.trigPolyDeriv (T := 2 * Real.pi) d)^[2] Gsub :
      C(AddCircle (2 * Real.pi), ℂ))).norm_coe_le_norm (θ : AddCircle (2 * Real.pi))
    rw [← hdG2, hdG_real, Complex.norm_real, Real.norm_eq_abs] at hpt
    exact hpt.trans (hbern.trans (mul_le_mul_of_nonneg_left hG_norm (sq_nonneg _)))
  rw [hg_d2.deriv] at hg_d2_le
  have hcos_term : |(Real.cos θ / 2) * P.derivative.eval x| ≤ (d : ℝ) ^ 2 * M := by
    rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hc : |Real.cos θ| / 2 ≤ 1 / 2 := by linarith [Real.abs_cos_le_one θ]
    have := mul_le_mul hc hmarkov_first (abs_nonneg _) (by positivity)
    linarith
  have habs_tri : |x * (1 - x) * P.derivative.derivative.eval x| ≤
      |x * (1 - x) * P.derivative.derivative.eval x -
          (Real.cos θ / 2) * P.derivative.eval x| +
        |(Real.cos θ / 2) * P.derivative.eval x| := by
    simpa using abs_add_le
      (x * (1 - x) * P.derivative.derivative.eval x - (Real.cos θ / 2) * P.derivative.eval x)
      ((Real.cos θ / 2) * P.derivative.eval x)
  have hx_pos : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
  rw [abs_mul, abs_of_pos hx_pos] at habs_tri
  linarith

/-- **Sharpness at $d = 2$ for `mul_one_sub_mul_abs_eval_second_derivative_le`**: the shifted
quadratic Chebyshev polynomial `8 * X ^ 2 - 8 * X + 1` has degree `2`, maps `[0, 1]` into
`[-1, 1]`, and attains `x * (1 - x) * |P''(x)| = 4 = 2 ^ 2 * 1` at `x = 1 / 2` (matching the
`d ^ 2 * M` scaling within a factor of `2`). -/
theorem mul_one_sub_mul_abs_eval_second_derivative_chebyshev_two :
    let P : ℝ[X] := C 8 * X ^ 2 - C 8 * X + 1
    P.natDegree = 2 ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, |P.eval y| ≤ 1) ∧
      (1 / 2 : ℝ) * (1 - 1 / 2) * |P.derivative.derivative.eval (1 / 2)| =
        (2 : ℝ) ^ 2 * 1 := by
  dsimp only
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) (by simp [coeff_one]),
    fun y hy ↦ ?_, ?_⟩
  · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (2 * y - 1)], by nlinarith [hy.1, hy.2]⟩
  · simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
      derivative_X, derivative_one, Nat.cast_ofNat, zero_mul, zero_add, add_zero, mul_one,
      eval_sub, eval_mul, eval_C]
    norm_num

/-! ### 4. Bernstein Operator Degree Preservation, Perturbation, and Coefficient Stability -/

private noncomputable def bernsteinSeqPoly (m : ℕ) (u : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (u k) * bernsteinPolynomial ℝ m k

private lemma derivative_bernsteinSeqPoly_succ (m : ℕ) (u : ℕ → ℝ) :
    (bernsteinSeqPoly (m + 1) u).derivative =
      ((m : ℝ[X]) + 1) * bernsteinSeqPoly m (fun k ↦ u (k + 1) - u k) := by
  unfold bernsteinSeqPoly
  rw [derivative_sum]
  have hterm : ∀ k : ℕ,
      (C (u k) * bernsteinPolynomial ℝ (m + 1) k).derivative =
        ((m : ℝ[X]) + 1) *
          (C (u k) * bernsteinInt ℝ m ((k : ℤ) - 1) -
            C (u k) * bernsteinInt ℝ m (k : ℤ)) := fun k ↦ by
    rw [derivative_C_mul, ← bernsteinInt_natCast ℝ (m + 1) k, derivative_bernsteinInt]
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  have h1 : ∑ k ∈ Finset.range (m + 2), C (u k) * bernsteinInt ℝ m ((k : ℤ) - 1) =
      ∑ k ∈ Finset.range (m + 1), C (u (k + 1)) * bernsteinPolynomial ℝ m k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_sub, bernsteinInt_of_neg ℝ m (by omega : (-1 : ℤ) < 0),
      mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [add_sub_cancel_right]
  have h2 : ∑ k ∈ Finset.range (m + 2), C (u k) * bernsteinInt ℝ m (k : ℤ) =
      ∑ k ∈ Finset.range (m + 1), C (u k) * bernsteinPolynomial ℝ m k := by
    rw [Finset.sum_range_succ, bernsteinInt_of_gt ℝ (by omega : (m : ℤ) < ((m + 1 : ℕ) : ℤ)),
      mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [bernsteinInt_natCast]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, C_sub]

private lemma natDegree_comp_X_add_C_sub_le {Q : ℝ[X]} {r : ℕ} (hQ : Q.natDegree ≤ r + 1)
    (h : ℝ) : (Q.comp (X + C h) - Q).natDegree ≤ r := by
  have hQ_eq : Q = ∑ j ∈ Finset.range (r + 2), C (Q.coeff j) * X ^ j := by
    have hsum := Q.as_sum_range' (r + 2) (Nat.lt_succ_of_le hQ)
    conv_lhs => rw [hsum]
    exact Finset.sum_congr rfl fun j _ ↦ (C_mul_X_pow_eq_monomial).symm
  conv_lhs => rw [hQ_eq]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, ← Finset.sum_sub_distrib]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← mul_sub]
  refine (natDegree_C_mul_le _ _).trans ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have hj_le : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (X + C h) ^ j - X ^ j =
        ∑ i ∈ Finset.range j, X ^ i * C h ^ (j - i) * (j.choose i : ℝ[X]) := by
      rw [add_pow, Finset.sum_range_succ]
      simp [add_sub_cancel_right]
    rw [hpow]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
    have hi_lt : i < j := Finset.mem_range.mp hi
    have hdeg_term : (X ^ i * C h ^ (j - i) * (j.choose i : ℝ[X])).natDegree ≤ i := by
      compute_degree!
    exact hdeg_term.trans (by omega)

private lemma natDegree_bernsteinSeqPoly_affine_le (r : ℕ) :
    ∀ {Q : ℝ[X]}, Q.natDegree ≤ r → ∀ (m : ℕ) (a h : ℝ),
      (bernsteinSeqPoly m (fun k ↦ Q.eval (a + h * (k : ℝ)))).natDegree ≤ r := by
  induction r with
  | zero =>
    intro Q hQ m a h
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)]
    unfold bernsteinSeqPoly
    simp only [eval_C, ← Finset.mul_sum, bernsteinPolynomial.sum, mul_one, natDegree_C, le_rfl]
  | succ r ih =>
    intro Q hQ m a h
    rcases m with _ | m'
    · unfold bernsteinSeqPoly
      simp [bernsteinPolynomial]
    · let R : ℝ[X] := Q.comp (X + C h) - Q
      have hR_deg : R.natDegree ≤ r := natDegree_comp_X_add_C_sub_le hQ h
      have hdiff_eq : (fun k : ℕ ↦ Q.eval (a + h * ((k + 1 : ℕ) : ℝ)) - Q.eval (a + h * (k : ℝ))) =
          fun k : ℕ ↦ R.eval (a + h * (k : ℝ)) := by
        ext k
        simp only [R, eval_sub, eval_comp, eval_add, eval_X, eval_C]
        congr 2; push_cast; ring
      have hd_deg : (bernsteinSeqPoly (m' + 1)
          (fun k ↦ Q.eval (a + h * (k : ℝ)))).derivative.natDegree ≤ r := by
        rw [derivative_bernsteinSeqPoly_succ, hdiff_eq, ← C_eq_natCast, ← C_1, ← C_add]
        exact (natDegree_C_mul_le _ _).trans (ih hR_deg m' a h)
      rw [natDegree_derivative] at hd_deg
      omega

/-- **Degree preservation of `PaperLib.Polynomial.bernsteinOperator`**: for every `N : ℕ` and
`P : ℝ[X]`, `(bernsteinOperator N (fun x ↦ P.eval x)).natDegree ≤ P.natDegree`. -/
theorem natDegree_bernsteinOperator_eval_le (N : ℕ) (P : ℝ[X]) :
    (bernsteinOperator N (fun x ↦ P.eval x)).natDegree ≤ P.natDegree := by
  have heq : bernsteinOperator N (fun x ↦ P.eval x) =
      bernsteinSeqPoly N (fun k ↦ P.eval (0 + (N : ℝ)⁻¹ * (k : ℝ))) := by
    rw [bernsteinOperator_apply, bernsteinSeqPoly,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ C (P.eval ((k : ℝ) / N)) * bernsteinPolynomial ℝ N k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zero_add, div_eq_inv_mul]
  rw [heq]
  exact natDegree_bernsteinSeqPoly_affine_le P.natDegree le_rfl N 0 (N : ℝ)⁻¹

private lemma div_mul_one_sub_le_of_mem_uIoo {x t c : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Ioo (min x t) (max x t)) :
    |t - c| / (c * (1 - c)) ≤ |t - x| / (x * (1 - x)) := by
  have hc0 : 0 < c := lt_of_le_of_lt (le_min hx.1.le ht.1) hc.1
  have hc1 : c < 1 := lt_of_lt_of_le hc.2 (max_le hx.2.le ht.2)
  have hc1_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hpart_c : |t - c| / (c * (1 - c)) = |t - c| / c + |t - c| / (1 - c) := by
    field_simp [hc0.ne', hc1_pos.ne']; ring
  have hpart_x : |t - x| / (x * (1 - x)) = |t - x| / x + |t - x| / (1 - x) := by
    field_simp [hx.1.ne', hx1_pos.ne']; ring
  rw [hpart_c, hpart_x]
  rcases lt_or_gt_of_ne (show x ≠ t from fun hxt ↦ by simp [hxt] at hc) with hxt | htx
  · rw [min_eq_left hxt.le, max_eq_right hxt.le] at hc
    rw [abs_of_pos (sub_pos.mpr hc.2), abs_of_pos (sub_pos.mpr hxt)]
    refine add_le_add ?_ ?_
    · rw [div_le_div_iff₀ hc0 hx.1]; nlinarith [hc.1, ht.1]
    · rw [div_le_div_iff₀ hc1_pos hx1_pos]; nlinarith [hc.1, ht.2]
  · rw [min_eq_right htx.le, max_eq_left htx.le] at hc
    rw [abs_of_neg (sub_neg.mpr hc.1), abs_of_neg (sub_neg.mpr htx), neg_sub, neg_sub]
    refine add_le_add ?_ ?_
    · rw [div_le_div_iff₀ hc0 hx.1]; nlinarith [hc.2, ht.1]
    · rw [div_le_div_iff₀ hc1_pos hx1_pos]; nlinarith [hc.2, ht.2]

private lemma abs_taylor_quad_weighted_le {P : ℝ[X]} {d : ℕ} {M : ℝ}
    (hd : P.natDegree ≤ d) (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |P.eval y| ≤ M)
    {x t : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |P.eval t - P.eval x - P.derivative.eval x * (t - x)| ≤
      2 * (d : ℝ) ^ 2 * M / (x * (1 - x)) * (t - x) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  rcases eq_or_ne t x with rfl | htx
  · simp
  · let Φ : ℝ → ℝ := fun u ↦ P.eval t - P.eval u - P.derivative.eval u * (t - u)
    have hΦ_deriv : ∀ u : ℝ, HasDerivAt Φ (-(t - u) * P.derivative.derivative.eval u) u := by
      intro u
      have h1 := P.hasDerivAt u
      have h2 := (P.derivative.hasDerivAt u).mul ((hasDerivAt_const u t).sub (hasDerivAt_id u))
      have hsub := ((hasDerivAt_const u (P.eval t)).sub h1).sub h2
      have hfn : Φ =
          ((fun _ ↦ P.eval t) - fun u ↦ P.eval u) -
            (fun u ↦ P.derivative.eval u) * ((fun _ ↦ t) - id) :=
        _root_.funext fun v ↦ rfl
      rw [hfn]
      convert hsub using 1
      simp only [Pi.sub_apply, id_eq]
      ring
    have hab : min x t < max x t := min_lt_max.mpr htx.symm
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Φ (fun u ↦ -(t - u) *
      P.derivative.derivative.eval u) hab
      (fun u _ ↦ (hΦ_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hΦ_deriv u)
    have hslope_abs : |Φ x| = |t - x| * (|t - c| * |P.derivative.derivative.eval c|) := by
      have hdiff_len : max x t - min x t = |t - x| := by
        rcases lt_or_gt_of_ne htx with hlt | hgt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le, abs_of_neg (sub_neg.mpr hlt), neg_sub]
        · rw [min_eq_left hgt.le, max_eq_right hgt.le, abs_of_pos (sub_pos.mpr hgt)]
      have hΦt : Φ t = 0 := by simp [Φ]
      have hΦ_diff : |Φ (max x t) - Φ (min x t)| = |Φ x| := by
        rcases lt_or_gt_of_ne htx with hlt | hgt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le, hΦt, sub_zero]
        · rw [min_eq_left hgt.le, max_eq_right hgt.le, hΦt, zero_sub, abs_neg]
      have hmul := (eq_div_iff (sub_pos.mpr hab).ne').mp hc_eq
      have habs := congrArg abs hmul
      rw [abs_mul, abs_mul, abs_neg, hdiff_len, abs_abs, hΦ_diff] at habs
      exact habs.symm.trans (by ring)
    have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_min hx.1.le ht.1).trans hc_mem.1.le, hc_mem.2.le.trans (max_le hx.2.le ht.2)⟩
    have hc_pos : 0 < c * (1 - c) := mul_pos
      (lt_of_le_of_lt (le_min hx.1.le ht.1) hc_mem.1)
      (sub_pos.mpr (lt_of_lt_of_le hc_mem.2 (max_le hx.2.le ht.2)))
    have hbern_c := mul_one_sub_mul_abs_eval_second_derivative_le hd hM hc_Icc
    have hc_bound : |P.derivative.derivative.eval c| ≤ 2 * (d : ℝ) ^ 2 * M / (c * (1 - c)) :=
      (le_div_iff₀ hc_pos).mpr (by linarith)
    have hstep1 : |t - c| * |P.derivative.derivative.eval c| ≤
        2 * (d : ℝ) ^ 2 * M * (|t - c| / (c * (1 - c))) :=
      (mul_le_mul_of_nonneg_left hc_bound (abs_nonneg _)).trans_eq (by ring)
    have hstep2 : |t - c| * |P.derivative.derivative.eval c| ≤
        2 * (d : ℝ) ^ 2 * M * (|t - x| / (x * (1 - x))) :=
      hstep1.trans (mul_le_mul_of_nonneg_left (div_mul_one_sub_le_of_mem_uIoo hx ht hc_mem)
        (by positivity))
    change |Φ x| ≤ _
    rw [hslope_abs]
    refine (mul_le_mul_of_nonneg_left hstep2 (abs_nonneg _)).trans_eq ?_
    have : |t - x| * |t - x| = (t - x) ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
    calc
      |t - x| * (2 * (d : ℝ) ^ 2 * M * (|t - x| / (x * (1 - x))))
        = 2 * (d : ℝ) ^ 2 * M / (x * (1 - x)) * (|t - x| * |t - x|) := by ring
      _ = 2 * (d : ℝ) ^ 2 * M / (x * (1 - x)) * (t - x) ^ 2 := by rw [this]

/-- **Uniform Bernstein operator perturbation bound on `[0, 1]`**: for `N ≥ 1`, `P.natDegree ≤ d`,
and `|P.eval y| ≤ M` on `[0, 1]`,
`|(bernsteinOperator N (fun t ↦ P.eval t)).eval x - P.eval x| ≤ (2 * d ^ 2 / N) * M`
for all `x ∈ [0, 1]`. -/
theorem abs_eval_bernsteinOperator_sub_le_of_natDegree_le {P : ℝ[X]} {d N : ℕ} {M : ℝ}
    (hd : P.natDegree ≤ d) (hN : 1 ≤ N) (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |P.eval y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinOperator N (fun t ↦ P.eval t)).eval x - P.eval x| ≤
      2 * (d : ℝ) ^ 2 / (N : ℝ) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [eval_zero_bernsteinOperator, sub_self, abs_zero]; positivity
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [eval_one_bernsteinOperator hN0, sub_self, abs_zero]; positivity
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hx_prod_pos : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
  let L : ℝ → ℝ := fun t ↦ P.eval x + P.derivative.eval x * (t - x)
  let R : ℝ → ℝ := fun t ↦ P.eval t - L t
  have hL_eq : (bernsteinOperator N L).eval x = P.eval x := by
    have hL_aff : L = fun t ↦ P.derivative.eval x * t + (P.eval x - P.derivative.eval x * x) := by
      ext t; dsimp [L]; ring
    rw [hL_aff, bernsteinOperator_affine hN0]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring
  have hsplit : (bernsteinOperator N (fun t ↦ P.eval t)).eval x - P.eval x =
      (bernsteinOperator N R).eval x := by
    have hPR : (fun t ↦ P.eval t) = R + L := by ext t; simp [R]
    rw [hPR, map_add, eval_add, hL_eq, add_sub_cancel_right]
  have hvar : (bernsteinOperator N (fun t ↦ (t - x) ^ 2)).eval x = x * (1 - x) / (N : ℝ) := by
    have hsq : (fun t : ℝ ↦ (t - x) ^ 2) =
        (fun t ↦ t ^ 2) + fun t ↦ (-2 * x) * t + x ^ 2 := by ext t; dsimp; ring
    rw [hsq, map_add, bernsteinOperator_sq hN0, bernsteinOperator_affine hN0]
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
    field_simp [hN_pos.ne']; ring
  rw [hsplit, eval_bernsteinOperator]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_le : ∀ k : Fin (N + 1),
      |R ((k : ℝ) / N) * (bernsteinPolynomial ℝ N k).eval x| ≤
        (2 * (d : ℝ) ^ 2 * M / (x * (1 - x))) *
          ((((k : ℝ) / N - x) ^ 2) * (bernsteinPolynomial ℝ N k).eval x) := by
    intro k
    have hbp_nn : 0 ≤ (bernsteinPolynomial ℝ N k).eval x :=
      bernsteinPolynomial_eval_nonneg hx.1 hx.2
    have hkn_mem : ((k : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le,
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ k.2))⟩
    rw [abs_mul, abs_of_nonneg hbp_nn]
    have hR_eq : R ((k : ℝ) / N) =
        P.eval ((k : ℝ) / N) - P.eval x - P.derivative.eval x * ((k : ℝ) / N - x) := by
      dsimp only [R, L]; ring
    rw [hR_eq]
    have hR := abs_taylor_quad_weighted_le hd hM hx_oo hkn_mem
    exact (mul_le_mul_of_nonneg_right hR hbp_nn).trans_eq (mul_assoc _ _ _)
  refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans ?_
  rw [← Finset.mul_sum, ← eval_bernsteinOperator N (fun t ↦ (t - x) ^ 2) x, hvar]
  exact le_of_eq (by field_simp [hx_prod_pos.ne', hN_pos.ne'])

private lemma mem_degreeLT_succ_iff_natDegree_le {Q : ℝ[X]} {d : ℕ} :
    Q ∈ degreeLT ℝ (d + 1) ↔ Q.natDegree ≤ d := by
  rw [mem_degreeLT]
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [degree_eq_natDegree hQ, Nat.cast_lt]
    omega

/-- **Quantitative degree-`N` Bernstein coefficient stability above `4 * d ^ 2`**: if `1 ≤ N`,
`4 * d ^ 2 ≤ N`, `P.natDegree ≤ d`, and `|P.eval y| ≤ M` on `[0, 1]`, then there exists `c : ℕ → ℝ`
such that `∑ k ∈ range (N + 1), c k * (bernsteinPolynomial ℝ N k).eval x = P.eval x` for all `x : ℝ`
and `|c k - P.eval (k / N)| ≤ (4 * d ^ 2 / N) * M` for all `k ≤ N`. -/
theorem exists_bernsteinPolynomial_coeff_sub_le_of_natDegree_le {P : ℝ[X]} {d N : ℕ} {M : ℝ}
    (hd : P.natDegree ≤ d) (hN1 : 1 ≤ N) (hN : 4 * d ^ 2 ≤ N)
    (hM : ∀ y ∈ Set.Icc (0 : ℝ) 1, |P.eval y| ≤ M) :
    ∃ c : ℕ → ℝ,
      (∀ x : ℝ, ∑ k ∈ Finset.range (N + 1), c k * (bernsteinPolynomial ℝ N k).eval x = P.eval x) ∧
      (∀ k ≤ N, |c k - P.eval ((k : ℝ) / (N : ℝ))| ≤ 4 * (d : ℝ) ^ 2 / (N : ℝ) * M) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hratio_half : 2 * (d : ℝ) ^ 2 / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN_pos zero_lt_two]
    have h4 : (4 : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let T : degreeLT ℝ (d + 1) →ₗ[ℝ] degreeLT ℝ (d + 1) :=
    { toFun := fun Q ↦ ⟨bernsteinOperator N (fun t ↦ Q.1.eval t),
        mem_degreeLT_succ_iff_natDegree_le.mpr
          ((natDegree_bernsteinOperator_eval_le N Q.1).trans
            (mem_degreeLT_succ_iff_natDegree_le.mp Q.2))⟩
      map_add' := fun Q₁ Q₂ ↦ by
        ext : 1
        have hfun : (fun t ↦ (Q₁ + Q₂).1.eval t) =
            (fun t ↦ Q₁.1.eval t) + (fun t ↦ Q₂.1.eval t) :=
          _root_.funext fun t ↦ by simp
        exact (congrArg (bernsteinOperator N) hfun).trans
          (map_add (bernsteinOperator N) (fun t ↦ Q₁.1.eval t) (fun t ↦ Q₂.1.eval t))
      map_smul' := fun r Q ↦ by
        ext : 1
        have hfun : (fun t ↦ (r • Q).1.eval t) = r • (fun t ↦ Q.1.eval t) :=
          _root_.funext fun t ↦ by simp [smul_eq_mul]
        exact (congrArg (bernsteinOperator N) hfun).trans
          (map_smul (bernsteinOperator N) r (fun t ↦ Q.1.eval t)) }
  let supIcc : ℝ[X] → ℝ := fun q ↦ sSup ((fun x : ℝ ↦ |q.eval x|) '' Set.Icc (0 : ℝ) 1)
  have hsup_nn : ∀ q : ℝ[X], 0 ≤ supIcc q := fun q ↦
    (abs_nonneg (q.eval 0)).trans
      (le_csSup (isCompact_Icc.image q.continuous.abs).bddAbove ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hle_sup : ∀ (q : ℝ[X]) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → |q.eval x| ≤ supIcc q :=
    fun q x hx ↦ le_csSup (isCompact_Icc.image q.continuous.abs).bddAbove ⟨x, hx, rfl⟩
  have hsup_le_two : ∀ Q : degreeLT ℝ (d + 1), supIcc Q.1 ≤ 2 * supIcc (T Q).1 := by
    intro Q
    have hQ_deg : Q.1.natDegree ≤ d := mem_degreeLT_succ_iff_natDegree_le.mp Q.2
    have hcsup : supIcc Q.1 ≤ supIcc (T Q).1 + (1 / 2) * supIcc Q.1 := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) fun y hy ↦ ?_
      rcases hy with ⟨x, hx, rfl⟩
      have hpert := abs_eval_bernsteinOperator_sub_le_of_natDegree_le hQ_deg hN1
        (fun y hy ↦ hle_sup Q.1 hy) hx
      have hpert_half : |(T Q).1.eval x - Q.1.eval x| ≤ (1 / 2) * supIcc Q.1 :=
        hpert.trans (mul_le_mul_of_nonneg_right hratio_half (hsup_nn Q.1))
      have htri : |Q.1.eval x| ≤ |(T Q).1.eval x| + |(T Q).1.eval x - Q.1.eval x| := by
        have h := abs_sub_le (Q.1.eval x) ((T Q).1.eval x) 0
        simp only [sub_zero] at h
        rw [abs_sub_comm (Q.1.eval x)] at h
        linarith
      linarith [hle_sup (T Q).1 hx]
    linarith
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro Q hQ0
    rw [LinearMap.mem_ker] at hQ0
    have hTQ0 : supIcc (T Q).1 = 0 := by
      rw [hQ0]
      exact le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩)
        fun _ ⟨_, _, heq⟩ ↦ by simp [← heq]) (hsup_nn _)
    have hQ_le0 : supIcc Q.1 ≤ 0 := by linarith [hsup_le_two Q, hTQ0]
    ext : 1
    refine eq_zero_of_infinite_isRoot Q.1 ((Set.Icc_infinite zero_lt_one).mono fun x hx ↦ ?_)
    exact abs_nonpos_iff.mp ((hle_sup Q.1 hx).trans hQ_le0)
  have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
  obtain ⟨Q, hTQ⟩ := hT_surj ⟨P, mem_degreeLT_succ_iff_natDegree_le.mpr hd⟩
  have hBQ_eq : bernsteinOperator N (fun t ↦ Q.1.eval t) = P := congrArg Subtype.val hTQ
  have hsupP_le : supIcc P ≤ M :=
    csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) fun _ ⟨x, hx, heq⟩ ↦
      heq ▸ hM x hx
  have hQ_bnd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |Q.1.eval y| ≤ 2 * M := fun y hy ↦ by
    have h1 := hle_sup Q.1 hy
    have h2 := hsup_le_two Q
    rw [show (T Q).1 = P from hBQ_eq] at h2
    linarith
  refine ⟨fun k ↦ Q.1.eval ((k : ℝ) / (N : ℝ)), fun x ↦ ?_, fun k hk ↦ ?_⟩
  · have heval := eval_bernsteinOperator N (fun t ↦ Q.1.eval t) x
    rw [hBQ_eq, Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ Q.1.eval ((k : ℝ) / N) * (bernsteinPolynomial ℝ N k).eval x)] at heval
    exact heval.symm
  · have hkn : ((k : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩
    have hQ_deg : Q.1.natDegree ≤ d := mem_degreeLT_succ_iff_natDegree_le.mp Q.2
    have hpert := abs_eval_bernsteinOperator_sub_le_of_natDegree_le hQ_deg hN1 hQ_bnd hkn
    rw [hBQ_eq, abs_sub_comm] at hpert
    exact hpert.trans_eq (by ring)

end Polynomial
