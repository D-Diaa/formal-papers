/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Gagliardo–Nirenberg Oscillation Necessary Condition

Testing a multiplicative Gagliardo–Nirenberg interpolation inequality
$$\|D^k u\|_{L^p(\mathbb{R}^N)} \le C \|u\|_{L^q(\mathbb{R}^N)}^\theta
  \|D^m u\|_{L^r(\mathbb{R}^N)}^{1-\theta}$$
on high-frequency modulated test functions
$u_{\lambda,\psi}(x) = \sin(\lambda x_1 + \psi)\,\varphi(x)$
with $\varphi \in C_c^\infty(\mathbb{R}^N)$ and $\lambda \to \infty$ forces the oscillation
exponent constraint $\theta \le 1 - k / m$ (equivalently $1 - \theta \ge k / m$), independently of
the integrability exponents $q, r \in [0, \infty]$ and for all $p \in (0, \infty]$, proved under
standard Lean axioms.

## Main results

* `PaperLib.Analysis.Sobolev.le_one_sub_div_of_gagliardoNirenberg`: if `0 < N`, `k < m`, `p ≠ 0`,
  `θ ≤ 1`, and a multiplicative Gagliardo–Nirenberg inequality holds on all
  $u \in C_c^\infty(\mathbb{R}^N)$, then `θ ≤ 1 - (k : ℝ) / (m : ℝ)`.
* `PaperLib.Analysis.Sobolev.exists_gagliardoNirenberg_interp_zero`: endpoint sharpness at
  `k = 0`, `θ = 1`, `q = p`, and `C = 1`, satisfying the interpolation hypothesis of
  `PaperLib.Analysis.Sobolev.le_one_sub_div_of_gagliardoNirenberg`.

## References

* Giovanni Leoni, *A First Course in Sobolev Spaces* (2nd ed.), Graduate Studies in Mathematics
  **181**, American Mathematical Society, 2017, doi:10.1090/gsm/181.
* Vladimir Maz'ya, *Sobolev Spaces* (2nd ed.), Springer, 2011,
  doi:10.1007/978-3-642-15564-2.
* Haïm Brezis, Jean Van Schaftingen, and Po-Lam Yung, *Going to Lorentz when fractional Sobolev,
  Gagliardo and Nirenberg estimates fail*, Calc. Var. Partial Differential Equations **60** (2021),
  doi:10.1007/s00526-021-02001-w.
* Carlo Morosi and Livio Pizzocchero, *On the constants for some fractional Gagliardo–Nirenberg and
  Sobolev inequalities*, Expo. Math. **36** (2018), 32–77, doi:10.1016/j.exmath.2017.08.007.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open MeasureTheory Set
open scoped ContDiff ENNReal

private lemma enorm_toReal_of_nonneg {c : ℝ} (hc : 0 ≤ c) : ‖c‖ₑ.toReal = c := by
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c), Real.norm_of_nonneg hc]

private lemma oscillation_bump_exists (N : ℕ) :
    ∃ φ : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ x ∈ Metric.ball (0 : Fin N → ℝ) 2, φ x = 1 := by
  let B : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let φ : (Fin N → ℝ) → ℝ := fun x ↦ ∏ i : Fin N, B (x i)
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact contDiff_prod fun i _ ↦
      B.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin N → ℝ) 3) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr fun i ↦ ?_
    by_contra hni
    push Not at hni
    have hBi : B (x i) = 0 := B.zero_of_le_dist (by simpa [dist_zero_right] using hni.le)
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hBi)
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    refine Finset.prod_eq_one fun i _ ↦ B.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_pi_norm x i).trans hx.le

private lemma iteratedDeriv_sin_add (j : ℕ) (ψ t : ℝ) :
    iteratedDeriv j (fun s ↦ Real.sin (s + ψ)) t = Real.sin (t + ψ + j * (Real.pi / 2)) := by
  induction j generalizing ψ t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun s ↦ Real.sin (s + ψ)) =
        fun s ↦ Real.sin (s + (ψ + j * (Real.pi / 2))) := by
      ext s; rw [ih]; ring_nf
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ Real.sin (s + (ψ + j * (Real.pi / 2))))
        (Real.cos (t + (ψ + j * (Real.pi / 2))) * 1) t :=
      (Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).add_const _)
    rw [hd.deriv, mul_one, ← Real.sin_add_pi_div_two]
    congr 1; push_cast; ring

private lemma oscillation_wave_deriv_bounds {N : ℕ} (hN : 0 < N) (lam ψ : ℝ) :
    let L : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, hN⟩
    let w : (Fin N → ℝ) → ℝ := (fun t ↦ Real.sin (t + ψ)) ∘ ⇑(lam • L)
    ContDiff ℝ ∞ w ∧
      (∀ (m j : ℕ), 1 ≤ lam → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j w x‖ ≤ lam ^ m) ∧
      (∀ (k : ℕ), 0 ≤ lam → ∀ x,
        lam ^ k * |Real.sin (lam * L x + ψ + k * (Real.pi / 2))| ≤
          ‖iteratedFDeriv ℝ k w x‖) := by
  intro L w
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ : Fin N → ℝ := Pi.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp only [Pi.norm_single, norm_one, e₀]
  have hL_apply : L e₀ = 1 := by
    simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same, L, e₀, i₀]
  have hL_norm : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x ↦ by
      simpa [L] using norm_le_pi_norm x i₀
  have hg_diff : ContDiff ℝ ∞ (fun t ↦ Real.sin (t + ψ)) :=
    Real.contDiff_sin.comp (contDiff_id.add contDiff_const)
  refine ⟨hg_diff.comp (lam • L).contDiff, ?_, ?_⟩
  · intro m j hlam hjm x
    dsimp only [w]
    rw [(lam • L).iteratedFDeriv_comp_right hg_diff x (i := j)
      (WithTop.coe_le_coe.mpr le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ‖iteratedFDeriv ℝ j (fun t ↦ Real.sin (t + ψ)) ((lam • L) x)‖ ≤ 1 := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_sin_add]
      exact Real.abs_sin_le_one _
    have h2 : ∏ _i : Fin j, ‖lam • L‖ ≤ lam ^ j := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine pow_le_pow_left₀ (by positivity) ?_ j
      simp only [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ lam)]
      exact mul_le_of_le_one_right (by linarith) hL_norm
    calc
      ‖iteratedFDeriv ℝ j (fun t ↦ Real.sin (t + ψ)) ((lam • L) x)‖ * ∏ _i : Fin j, ‖lam • L‖
          ≤ 1 * lam ^ j := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = lam ^ j := one_mul _
      _ ≤ lam ^ m := pow_le_pow_right₀ hlam hjm
  · intro k hlam x
    have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ k w x) (fun _ ↦ e₀)
    rw [Finset.prod_const, he₀_norm, one_pow, mul_one] at hle
    refine le_trans ?_ hle
    dsimp only [w]
    rw [(lam • L).iteratedFDeriv_comp_right hg_diff x (i := k)
      (WithTop.coe_le_coe.mpr le_top)]
    change lam ^ k * |Real.sin (lam * L x + ψ + k * (Real.pi / 2))| ≤
      ‖iteratedFDeriv ℝ k (fun t ↦ Real.sin (t + ψ)) ((lam • L) x) (fun _ ↦ (lam • L) e₀)‖
    have heq : (fun _ : Fin k ↦ (lam • L) e₀) = fun _ : Fin k ↦ lam • (1 : ℝ) := by
      ext _; simp only [smul_apply, hL_apply, smul_eq_mul, mul_one]
    rw [heq, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_sin_add]
    simp only [smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hlam k)]
    rfl

private lemma oscillation_leibniz_upper_bound {N : ℕ} (hN : 0 < N) {m : ℕ} {q r : ℝ≥0∞}
    {φ : (Fin N → ℝ) → ℝ} (hφ_diff : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    let L : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, hN⟩
    let u : ℝ → ℝ → (Fin N → ℝ) → ℝ :=
      fun lam ψ x ↦ Real.sin ((lam • L) x + ψ) * φ x
    ∃ Mq Mr : ℝ, 0 ≤ Mq ∧ 0 ≤ Mr ∧
      ∀ lam ψ : ℝ, 1 ≤ lam →
        (eLpNorm (u lam ψ) q volume).toReal ≤ Mq ∧
        (eLpNorm (iteratedFDeriv ℝ m (u lam ψ)) r volume).toReal ≤ lam ^ m * Mr := by
  intro L u
  have hφ_memLp_q : MemLp φ q volume := hφ_diff.continuous.memLp_of_hasCompactSupport hφ_supp
  let Φm : (Fin N → ℝ) → ℝ := fun x ↦
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ‖iteratedFDeriv ℝ (m - j) φ x‖
  have hΦm_nonneg (x : Fin N → ℝ) : 0 ≤ Φm x := Finset.sum_nonneg fun j _ ↦ by positivity
  have hΦm_cont : Continuous Φm := by
    have hterm (j : ℕ) : Continuous fun x ↦
        (m.choose j : ℝ) * ‖iteratedFDeriv ℝ (m - j) φ x‖ :=
      continuous_const.mul
        (hφ_diff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    fun_prop
  have hΦm_supp : HasCompactSupport Φm := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_nmem
    have hzero (j : ℕ) : iteratedFDeriv ℝ j φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx_nmem (tsupport_iteratedFDeriv_subset j h)
    exact hx (Finset.sum_eq_zero fun j _ ↦ by simp only [hzero, norm_zero, mul_zero])
  have hΦm_memLp_r : MemLp Φm r volume := hΦm_cont.memLp_of_hasCompactSupport hΦm_supp
  refine ⟨(eLpNorm φ q volume).toReal, (eLpNorm Φm r volume).toReal,
    ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, fun lam ψ hlam ↦ ?_⟩
  obtain ⟨hw_diff, hw_norm_le, _⟩ := oscillation_wave_deriv_bounds hN lam ψ
  have hu_diff : ContDiff ℝ ∞ (u lam ψ) := hw_diff.mul hφ_diff
  refine ⟨?_, ?_⟩
  · refine ENNReal.toReal_mono hφ_memLp_q.eLpNorm_lt_top.ne
      (eLpNorm_mono hu_diff.continuous.aestronglyMeasurable fun x ↦ ?_)
    simp only [u, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  · have hu_Dm_le (x : Fin N → ℝ) : ‖iteratedFDeriv ℝ m (u lam ψ) x‖ ≤ ‖(lam ^ m • Φm) x‖ := by
      have hpos : 0 ≤ lam ^ m * Φm x := mul_nonneg (by positivity) (hΦm_nonneg x)
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg hpos]
      dsimp only [Φm]
      rw [Finset.mul_sum]
      refine (norm_iteratedFDeriv_mul_le hw_diff hφ_diff x
        (WithTop.coe_le_coe.mpr le_top)).trans ?_
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hbound := hw_norm_le m j hlam (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x
      calc
        (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j ((fun t ↦ Real.sin (t + ψ)) ∘ ⇑(lam • L)) x‖ *
              ‖iteratedFDeriv ℝ (m - j) φ x‖
            ≤ (m.choose j : ℝ) * lam ^ m * ‖iteratedFDeriv ℝ (m - j) φ x‖ := by gcongr
        _ = lam ^ m * ((m.choose j : ℝ) * ‖iteratedFDeriv ℝ (m - j) φ x‖) := by ring
    have hlt : eLpNorm (lam ^ m • Φm) r volume < ⊤ :=
      (hΦm_memLp_r.const_smul (lam ^ m)).eLpNorm_lt_top
    have hm_meas : AEStronglyMeasurable (iteratedFDeriv ℝ m (u lam ψ)) volume :=
      (hu_diff.continuous_iteratedFDeriv
        (WithTop.coe_le_coe.mpr le_top)).aestronglyMeasurable
    refine (ENNReal.toReal_mono hlt.ne (eLpNorm_mono hm_meas hu_Dm_le)).trans ?_
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, enorm_toReal_of_nonneg (by positivity)]

private lemma gagliardoNirenberg_oscillation_asymptotic
    {N : ℕ} (hN : 0 < N) {k m : ℕ} {p q r : ℝ≥0∞} (hp : p ≠ 0)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {C : ℝ}
    (hC : ∀ u : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (iteratedFDeriv ℝ k u) p volume).toReal ≤
        C * ((eLpNorm u q volume).toReal ^ θ) *
          ((eLpNorm (iteratedFDeriv ℝ m u) r volume).toReal ^ (1 - θ))) :
    ∃ c0 K : ℝ, 0 < c0 ∧ 0 ≤ K ∧
      ∀ lam : ℝ, 1 ≤ lam → c0 * lam ^ k ≤ 2 * K * lam ^ ((m : ℝ) * (1 - θ)) := by
  -- Step 1: Fix a smooth bump function `φ` equal to `1` on `B(0, 2)` and uniform Leibniz bounds.
  obtain ⟨φ, hφ_diff, hφ_supp, hφ_one⟩ := oscillation_bump_exists N
  obtain ⟨Mq, Mr, hMq, hMr, hupper⟩ := oscillation_leibniz_upper_bound hN (m := m) (q := q) (r := r)
    hφ_diff hφ_supp
  let L : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, hN⟩
  let u : ℝ → ℝ → (Fin N → ℝ) → ℝ := fun lam ψ x ↦ Real.sin ((lam • L) x + ψ) * φ x
  -- Step 2: Establish positive `L^p` norm of the indicator of `S = B(0, 1)`.
  let S : Set (Fin N → ℝ) := Metric.ball 0 1
  let indS : (Fin N → ℝ) → ℝ := S.indicator fun _ ↦ 1
  have hS_pos : 0 < volume S := Metric.measure_ball_pos volume 0 zero_lt_one
  have hS_lt_top : volume S < ⊤ := measure_ball_lt_top
  have hindS_eq : eLpNorm indS p volume = volume S ^ (1 / p.toReal) := by
    have hrestrict_ne : (volume.restrict S : Measure (Fin N → ℝ)) ≠ 0 := by
      intro h0
      have h0S : (volume.restrict S) univ = 0 := by rw [h0]; simp
      rw [Measure.restrict_apply_univ] at h0S
      exact hS_pos.ne' h0S
    rw [eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      eLpNorm_const (1 : ℝ) hp hrestrict_ne, Measure.restrict_apply_univ]
    simp only [eNorm_one, one_div, one_mul]
  have hindS_pos : 0 < (eLpNorm indS p volume).toReal := by
    rw [hindS_eq]
    exact ENNReal.toReal_pos
      (ENNReal.rpow_pos_of_nonneg hS_pos (by positivity)).ne'
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_lt_top.ne).ne
  let Cp : ℝ := (ENNReal.LpAddConst p).toReal
  have hCp_nonneg : 0 ≤ Cp := ENNReal.toReal_nonneg
  let K₀ : ℝ := max C 0 * (Mq ^ θ) * (Mr ^ (1 - θ))
  refine ⟨(eLpNorm indS p volume).toReal, Cp * K₀, hindS_pos,
    mul_nonneg hCp_nonneg (by positivity), fun lam hlam ↦ ?_⟩
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hu_diff (ψ : ℝ) : ContDiff ℝ ∞ (u lam ψ) :=
    (oscillation_wave_deriv_bounds hN lam ψ).1.mul hφ_diff
  have hu_supp (ψ : ℝ) : HasCompactSupport (u lam ψ) := hφ_supp.mul_left
  -- Step 3: Bound `‖D^k u_{λ,ψ}‖_{L^p}` from above via the interpolation hypothesis.
  have hu_bound (ψ : ℝ) :
      (eLpNorm (iteratedFDeriv ℝ k (u lam ψ)) p volume).toReal ≤
        K₀ * lam ^ ((m : ℝ) * (1 - θ)) := by
    obtain ⟨hq_le, hr_le⟩ := hupper lam ψ hlam
    have hr_eq : (lam ^ m * Mr) ^ (1 - θ) = lam ^ ((m : ℝ) * (1 - θ)) * (Mr ^ (1 - θ)) := by
      rw [Real.mul_rpow (by positivity) hMr, ← Real.rpow_natCast, ← Real.rpow_mul hlam0]
    calc
      (eLpNorm (iteratedFDeriv ℝ k (u lam ψ)) p volume).toReal
          ≤ C * ((eLpNorm (u lam ψ) q volume).toReal ^ θ) *
              ((eLpNorm (iteratedFDeriv ℝ m (u lam ψ)) r volume).toReal ^ (1 - θ)) :=
            hC (u lam ψ) (hu_diff ψ) (hu_supp ψ)
      _ ≤ max C 0 * (Mq ^ θ) * ((lam ^ m * Mr) ^ (1 - θ)) := by
            gcongr
            exact le_max_left C 0
      _ = K₀ * lam ^ ((m : ℝ) * (1 - θ)) := by rw [hr_eq]; simp only [K₀]; ring
  -- Step 4: Bound `λ^k 1_S` pointwise from below by `‖D^k u_{λ,0}‖ + ‖D^k u_{λ,π/2}‖`.
  have hsum_ge (x : Fin N → ℝ) :
      ‖(lam ^ k • indS) x‖ ≤
        ‖(fun y ↦ ‖iteratedFDeriv ℝ k (u lam 0) y‖ +
          ‖iteratedFDeriv ℝ k (u lam (Real.pi / 2)) y‖) x‖ := by
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg
      (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases hx : x ∈ S
    · simp only [indS, indicator_of_mem hx, mul_one, Real.norm_of_nonneg (pow_nonneg hlam0 k)]
      have hball (ψ : ℝ) : lam ^ k * |Real.sin (lam * L x + ψ + k * (Real.pi / 2))| ≤
          ‖iteratedFDeriv ℝ k (u lam ψ) x‖ := by
        have heq : u lam ψ =ᶠ[nhds x] (fun t ↦ Real.sin (t + ψ)) ∘ ⇑(lam • L) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hx)] with y hy
          simp only [hφ_one y hy, mul_one, Function.comp_apply, u]
        rw [(heq.iteratedFDeriv ℝ k).self_of_nhds]
        exact (oscillation_wave_deriv_bounds hN lam ψ).2.2 k hlam0 x
      have h0 := hball 0
      have h1 := hball (Real.pi / 2)
      set α := lam * L x + k * (Real.pi / 2)
      rw [show lam * L x + 0 + k * (Real.pi / 2) = α by ring] at h0
      rw [show lam * L x + Real.pi / 2 + k * (Real.pi / 2) = α + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two] at h1
      have hsin : Real.sin α ^ 2 ≤ |Real.sin α| := by
        rw [← sq_abs]
        exact pow_le_of_le_one (abs_nonneg _) (Real.abs_sin_le_one α) (by norm_num)
      have hcos : Real.cos α ^ 2 ≤ |Real.cos α| := by
        rw [← sq_abs]
        exact pow_le_of_le_one (abs_nonneg _) (Real.abs_cos_le_one α) (by norm_num)
      have hsc : 1 ≤ |Real.sin α| + |Real.cos α| := by linarith [Real.sin_sq_add_cos_sq α]
      calc
        lam ^ k = lam ^ k * 1 := (mul_one _).symm
        _ ≤ lam ^ k * (|Real.sin α| + |Real.cos α|) :=
            mul_le_mul_of_nonneg_left hsc (pow_nonneg hlam0 k)
        _ = lam ^ k * |Real.sin α| + lam ^ k * |Real.cos α| := mul_add _ _ _
        _ ≤ ‖iteratedFDeriv ℝ k (u lam 0) x‖ + ‖iteratedFDeriv ℝ k (u lam (Real.pi / 2)) x‖ :=
            add_le_add h0 h1
    · simp only [indicator_of_notMem hx, mul_zero, norm_zero, indS]; positivity
  have hDk_mem (ψ : ℝ) : MemLp (iteratedFDeriv ℝ k (u lam ψ)) p volume :=
    ((hu_diff ψ).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr le_top)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hu_supp ψ).isCompact
        fun x hx ↦ tsupport_iteratedFDeriv_subset k (subset_tsupport _ hx))
  have hadd : eLpNorm (lam ^ k • indS) p volume ≤
      ENNReal.LpAddConst p * (eLpNorm (iteratedFDeriv ℝ k (u lam 0)) p volume +
        eLpNorm (iteratedFDeriv ℝ k (u lam (Real.pi / 2))) p volume) := by
    have hindS_meas : AEStronglyMeasurable (lam ^ k • indS) volume :=
      (aestronglyMeasurable_const.indicator Metric.isOpen_ball.measurableSet).const_smul _
    refine (eLpNorm_mono hindS_meas hsum_ge).trans ?_
    refine (eLpNorm_add_le' (f := fun y ↦ ‖iteratedFDeriv ℝ k (u lam 0) y‖)
      (g := fun y ↦ ‖iteratedFDeriv ℝ k (u lam (Real.pi / 2)) y‖) p).trans ?_
    rw [eLpNorm_norm _ (hDk_mem 0).aestronglyMeasurable,
      eLpNorm_norm _ (hDk_mem (Real.pi / 2)).aestronglyMeasurable]
  have hsum_ne : eLpNorm (iteratedFDeriv ℝ k (u lam 0)) p volume +
      eLpNorm (iteratedFDeriv ℝ k (u lam (Real.pi / 2))) p volume ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr
      ⟨(hDk_mem 0).eLpNorm_lt_top, (hDk_mem (Real.pi / 2)).eLpNorm_lt_top⟩).ne
  have hfin : ENNReal.LpAddConst p * (eLpNorm (iteratedFDeriv ℝ k (u lam 0)) p volume +
      eLpNorm (iteratedFDeriv ℝ k (u lam (Real.pi / 2))) p volume) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top p).ne hsum_ne
  have htoReal := ENNReal.toReal_mono hfin hadd
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, enorm_toReal_of_nonneg (pow_nonneg hlam0 k),
    ENNReal.toReal_mul, ENNReal.toReal_add (hDk_mem 0).eLpNorm_lt_top.ne
      (hDk_mem (Real.pi / 2)).eLpNorm_lt_top.ne] at htoReal
  calc
    (eLpNorm indS p volume).toReal * lam ^ k = lam ^ k * (eLpNorm indS p volume).toReal :=
      mul_comm _ _
    _ ≤ Cp * ((eLpNorm (iteratedFDeriv ℝ k (u lam 0)) p volume).toReal +
          (eLpNorm (iteratedFDeriv ℝ k (u lam (Real.pi / 2))) p volume).toReal) := htoReal
    _ ≤ Cp * (K₀ * lam ^ ((m : ℝ) * (1 - θ)) + K₀ * lam ^ ((m : ℝ) * (1 - θ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (hu_bound 0) (hu_bound (Real.pi / 2))) hCp_nonneg
    _ = 2 * (Cp * K₀) * lam ^ ((m : ℝ) * (1 - θ)) := by ring

/-- **Gagliardo–Nirenberg oscillation necessary condition.**
If `0 < N`, `k < m`, `p ∈ (0, ∞]`, `q, r ∈ [0, ∞]`, `θ ≤ 1`, and there exists `C : ℝ` such that
the multiplicative interpolation inequality
$$\|D^k u\|_{L^p} \le C \|u\|_{L^q}^\theta \|D^m u\|_{L^r}^{1-\theta}$$
holds for all $u \in C_c^\infty(\mathbb{R}^N)$, then $\theta \le 1 - k / m$. -/
theorem le_one_sub_div_of_gagliardoNirenberg
    {N : ℕ} (hN : 0 < N) {k m : ℕ} (hkm : k < m)
    {p q r : ℝ≥0∞} (hp : p ≠ 0) {θ : ℝ} (hθ : θ ≤ 1)
    (h_interp : ∃ C : ℝ, ∀ u : (Fin N → ℝ) → ℝ,
      ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (iteratedFDeriv ℝ k u) p volume).toReal ≤
        C * ((eLpNorm u q volume).toReal ^ θ) *
          ((eLpNorm (iteratedFDeriv ℝ m u) r volume).toReal ^ (1 - θ))) :
    θ ≤ 1 - (k : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le k).trans_lt hkm
  by_cases hθ0 : θ ≤ 0
  · have hdiv : (k : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hkm)
    linarith
  rcases h_interp with ⟨C, hC⟩
  obtain ⟨c0, K, hc0_pos, hK_nonneg, hmain_ineq⟩ :=
    gagliardoNirenberg_oscillation_asymptotic hN hp (not_le.mp hθ0).le hθ hC
  by_contra hcontra
  push Not at hcontra
  set δ : ℝ := (k : ℝ) - (m : ℝ) * (1 - θ)
  have hδ_pos : 0 < δ := by
    have h1 : (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) = (m : ℝ) - (k : ℝ) := by
      field_simp [hm_pos.ne']
    nlinarith [mul_lt_mul_of_pos_left hcontra hm_pos]
  let M : ℝ := max 1 (2 * K / c0) + 1
  have hM_ge_one : 1 ≤ M := by linarith [le_max_left (1 : ℝ) (2 * K / c0)]
  let lam : ℝ := M ^ (1 / δ)
  have hlam_ge_one : 1 ≤ lam := Real.one_le_rpow hM_ge_one (by positivity)
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge_one
  have hineq := hmain_ineq lam hlam_ge_one
  have hpow_split : lam ^ k = M * lam ^ ((m : ℝ) * (1 - θ)) := by
    rw [← Real.rpow_natCast,
      show (k : ℝ) = δ + (m : ℝ) * (1 - θ) by simp only [sub_add_cancel, δ],
      Real.rpow_add hlam_pos, ← Real.rpow_mul (zero_lt_one.trans_le hM_ge_one).le,
      one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
  rw [hpow_split] at hineq
  have hc0M : c0 * M ≤ 2 * K :=
    le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hlam_pos _)
  have hM_le : M ≤ 2 * K / c0 := (le_div_iff₀ hc0_pos).mpr (by linarith)
  linarith [le_max_right (1 : ℝ) (2 * K / c0), hK_nonneg]

/-- **Endpoint sharpness at `k = 0`.** At `k = 0`, `θ = 1`, `q = p`, and any `m : ℕ`,
`r : ℝ≥0∞`, the Gagliardo–Nirenberg interpolation hypothesis of
`PaperLib.Analysis.Sobolev.le_one_sub_div_of_gagliardoNirenberg` holds with constant `C = 1`,
attaining the bound `θ = 1 = 1 - 0 / m`. -/
theorem exists_gagliardoNirenberg_interp_zero (N m : ℕ) (p r : ℝ≥0∞) :
    ∃ C : ℝ, ∀ u : (Fin N → ℝ) → ℝ,
      ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (iteratedFDeriv ℝ 0 u) p volume).toReal ≤
        C * ((eLpNorm u p volume).toReal ^ (1 : ℝ)) *
          ((eLpNorm (iteratedFDeriv ℝ m u) r volume).toReal ^ (1 - (1 : ℝ))) := by
  refine ⟨1, fun u hu _ ↦ ?_⟩
  have h0_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 0 u) volume :=
    (hu.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).aestronglyMeasurable
  have heq : eLpNorm (iteratedFDeriv ℝ 0 u) p volume = eLpNorm u p volume :=
    eLpNorm_congr_norm_ae h0_meas hu.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ norm_iteratedFDeriv_zero)
  simp [heq]

end PaperLib.Analysis.Sobolev
