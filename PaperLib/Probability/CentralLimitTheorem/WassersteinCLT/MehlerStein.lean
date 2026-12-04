/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.CentralLimitTheorem.WassersteinCLT.SteinTransport

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Mehler--Ornstein--Uhlenbeck Stein Kernel on Gaussian Space

Proves under standard Lean axioms the explicit Mehler--Ornstein--Uhlenbeck Stein kernel
representation on Euclidean Gaussian space (I. Nourdin and G. Peccati, *Normal Approximations
with Malliavin Calculus*, Cambridge University Press, 2012; M. Ledoux, I. Nourdin, and G. Peccati,
*Geom. Funct. Anal.* **25** (2015), 256–306): for any centered $C^2$ map
$F \colon \mathbb{R}^n \to \mathbb{R}^\iota$ with polynomial growth of $F, \mathrm{D}F,
\mathrm{D}^2 F$, the Mehler kernel
$$\tau_F(w)_{ij} = \int_0^\infty e^{-t} \int_{\mathbb{R}^n}
  \sum_{r=0}^{n-1} \partial_r F_i\bigl(e^{-t} w + \sqrt{1 - e^{-2t}}\,w'\bigr)\,
  \partial_r F_j(w)\,\mathrm{d}\gamma_n(w')\,\mathrm{d}t$$
is a Borel measurable Stein kernel for $F$ under $\gamma_n = \mathcal{N}(0, I_n)$ whose
expectation equals $\mathrm{Cov}(F_\# \gamma_n)$.

## Main definitions

- `PaperLib.Probability.mehlerKernel`
- `PaperLib.Probability.mehlerSteinKernel`

## Main results

- `PaperLib.Probability.measurable_mehlerSteinKernel`
- `PaperLib.Probability.integral_mul_eq_integral_mehlerSteinKernel`
- `PaperLib.Probability.hasSteinKernel_mehler_gaussian`
- `PaperLib.Probability.integral_mehlerSteinKernel_eq_covMatrix`

## References

- M. Ledoux, I. Nourdin, and G. Peccati, *Stein's method, logarithmic Sobolev and transport
  inequalities*, Geom. Funct. Anal. **25** (2015), no. 1, 256–306, DOI:10.1007/s00039-015-0312-0.
- I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics **192**, Cambridge University Press, 2012,
  DOI:10.1017/CBO9781139084659.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

namespace PaperLib.Probability

section Helpers

private lemma vec_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    v = ∑ i : ι, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma clm_apply_eq_sum_single {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ ι →L[ℝ] F) (v : EuclideanSpace ℝ ι) :
    L v = ∑ i : ι, v.ofLp i • L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [vec_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]

private lemma integrable_one_add_norm_pow_stdGaussian {n : ℕ} (m : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖w‖) ^ m)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hm : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖w‖) ^ m) γ := by
    fun_prop
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hq0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hq_top : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
    have hid : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (m : ℝ≥0∞) γ :=
      IsGaussian.memLp_id γ (m : ℝ≥0∞) hq_top
    have hrpow := (memLp_norm_rpow_iff (p := (m : ℝ≥0∞)) (q := (m : ℝ≥0∞))
      (f := (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) (μ := γ)
      aestronglyMeasurable_id hq0 hq_top).mpr hid
    rw [ENNReal.div_self hq0 hq_top, ENNReal.toReal_natCast, memLp_one_iff_integrable] at hrpow
    have hpow : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ m) γ := by
      simpa only [id_eq, Real.rpow_natCast] using hrpow
    refine (((integrable_const (1 : ℝ)).add hpow).const_mul ((2 : ℝ) ^ m)).mono' hm
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_total 1 ‖w‖ with h1 | h1
    · have hle : (1 + ‖w‖) ^ m ≤ (2 * ‖w‖) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      rw [mul_pow] at hle
      dsimp only [Pi.add_apply]
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
    · have hle : (1 + ‖w‖) ^ m ≤ (2 : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      dsimp only [Pi.add_apply]
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m, pow_nonneg (norm_nonneg w) m]


end Helpers

section MehlerStein

/-- Instantaneous Mehler--Ornstein--Uhlenbeck Stein kernel integrand
$A_F(w, v)_{ij} = \sum_{r : \mathrm{Fin}\,n} \partial_r F_i(v)\,\partial_r F_j(w)$. -/
noncomputable def mehlerKernel {n : ℕ} {ι : Type*}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (w v : EuclideanSpace ℝ (Fin n)) : Matrix ι ι ℝ :=
  fun i j ↦ ∑ r : Fin n,
    (fderiv ℝ F v (EuclideanSpace.single r 1)).ofLp i *
    (fderiv ℝ F w (EuclideanSpace.single r 1)).ofLp j

/-- Entrywise unfolding formula for `mehlerKernel`. -/
theorem mehlerKernel_apply {n : ℕ} {ι : Type*}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (w v : EuclideanSpace ℝ (Fin n)) (i j : ι) :
    mehlerKernel F w v i j = ∑ r : Fin n,
      (fderiv ℝ F v (EuclideanSpace.single r 1)).ofLp i *
      (fderiv ℝ F w (EuclideanSpace.single r 1)).ofLp j := by
  rfl

/-- Explicit Mehler--Ornstein--Uhlenbeck Stein kernel on Euclidean Gaussian space:
$\tau_F(w)_{ij} = \int_0^\infty e^{-t} \int_{\mathbb{R}^n}
  A_F(w, e^{-t} w + \sqrt{1 - e^{-2t}} w')_{ij} \,\mathrm{d}\gamma_n(w') \,\mathrm{d}t$. -/
noncomputable def mehlerSteinKernel {n : ℕ} {ι : Type*}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin n)) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
    ∫ w', mehlerKernel F w
      (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j
      ∂stdGaussian (EuclideanSpace ℝ (Fin n))

/-- Entrywise unfolding formula for `mehlerSteinKernel`. -/
theorem mehlerSteinKernel_apply {n : ℕ} {ι : Type*}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin n)) (i j : ι) :
    mehlerSteinKernel F w i j = ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
      ∫ w', mehlerKernel F w
        (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rfl

private lemma norm_mehler_interp_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (w w' : EuclideanSpace ℝ (Fin n)) :
    1 + ‖Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w'‖ ≤
      (1 + ‖w‖) * (1 + ‖w'‖) := by
  have ha1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb1 : Real.sqrt (1 - Real.exp (-2 * t)) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith [Real.exp_pos (-2 * t)])
  have h1 : ‖Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w'‖ ≤ ‖w‖ + ‖w'‖ := by
    calc
      ‖Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w'‖
        ≤ ‖Real.exp (-t) • w‖ + ‖Real.sqrt (1 - Real.exp (-2 * t)) • w'‖ := norm_add_le _ _
      _ = Real.exp (-t) * ‖w‖ + Real.sqrt (1 - Real.exp (-2 * t)) * ‖w'‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * ‖w‖ + 1 * ‖w'‖ := by gcongr
      _ = ‖w‖ + ‖w'‖ := by ring
  nlinarith [norm_nonneg w, norm_nonneg w']

/-- The Mehler--Ornstein--Uhlenbeck Stein kernel `mehlerSteinKernel F` is Borel measurable for
every $C^2$ map $F \colon \mathbb{R}^n \to \mathbb{R}^\iota$. -/
theorem measurable_mehlerSteinKernel {n : ℕ} {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} (hF2 : ContDiff ℝ 2 F) :
    Measurable (mehlerSteinKernel F) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  have hDF : Continuous (fderiv ℝ F) := hF2.continuous_fderiv (by norm_num)
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hjoint : Continuous (fun q : (E × ℝ) × E ↦
      Real.exp (-q.1.2) *
        mehlerKernel F q.1.1
          (Real.exp (-q.1.2) • q.1.1 + Real.sqrt (1 - Real.exp (-2 * q.1.2)) • q.2) i j) := by
    have hwt : Continuous (fun q : (E × ℝ) × E ↦
        Real.exp (-q.1.2) • q.1.1 + Real.sqrt (1 - Real.exp (-2 * q.1.2)) • q.2) := by
      fun_prop
    refine (Real.continuous_exp.comp continuous_fst.snd.neg).mul ?_
    have h1 (r : Fin n) : Continuous (fun q : (E × ℝ) × E ↦
        (fderiv ℝ F (Real.exp (-q.1.2) • q.1.1 + Real.sqrt (1 - Real.exp (-2 * q.1.2)) • q.2)
          (EuclideanSpace.single r 1)).ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hDF.comp hwt).clm_apply continuous_const)
    have h2 (r : Fin n) : Continuous (fun q : (E × ℝ) × E ↦
        (fderiv ℝ F q.1.1 (EuclideanSpace.single r 1)).ofLp j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        ((hDF.comp (continuous_fst.comp continuous_fst)).clm_apply continuous_const)
    change Continuous (fun q : (E × ℝ) × E ↦ ∑ r : Fin n,
      (fderiv ℝ F (Real.exp (-q.1.2) • q.1.1 +
        Real.sqrt (1 - Real.exp (-2 * q.1.2)) • q.2) (EuclideanSpace.single r 1)).ofLp i *
      (fderiv ℝ F q.1.1 (EuclideanSpace.single r 1)).ofLp j)
    fun_prop
  have hinner : StronglyMeasurable (fun q : E × ℝ ↦
      ∫ w' : E, Real.exp (-q.2) *
        mehlerKernel F q.1
          (Real.exp (-q.2) • q.1 + Real.sqrt (1 - Real.exp (-2 * q.2)) • w') i j ∂γ) :=
    hjoint.stronglyMeasurable.integral_prod_right'
  have houter : StronglyMeasurable (fun w : E ↦
      ∫ t in Ioi (0 : ℝ), ∫ w' : E, Real.exp (-t) *
        mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j ∂γ) :=
    hinner.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have heq : (fun w : E ↦ mehlerSteinKernel F w i j) = fun w : E ↦
      ∫ t in Ioi (0 : ℝ), ∫ w' : E, Real.exp (-t) *
        mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j ∂γ := by
    funext w
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [integral_const_mul]
  rw [heq]
  exact houter.measurable

private lemma mehler_deriv_slice {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} (hF2 : ContDiff ℝ 2 F)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hF_poly : ∀ w : EuclideanSpace ℝ (Fin n),
      ‖F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (1 + ‖w‖) ^ m)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiff ℝ 1 h)
    {Ch : ℝ} {p : ℕ} (hCh : 0 ≤ Ch)
    (hh_poly : ∀ x : EuclideanSpace ℝ ι,
      ‖h x‖ ≤ Ch * (1 + ‖x‖) ^ p ∧ ‖fderiv ℝ h x‖ ≤ Ch * (1 + ‖x‖) ^ p)
    (i : ι) {t : ℝ} (ht : 0 < t) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let a := Real.exp (-t)
    let b := Real.sqrt (1 - Real.exp (-2 * t))
    let wt : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) := fun q ↦ a • q.1 + b • q.2
    HasDerivAt
      (fun s : ℝ ↦ ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (F (Real.exp (-s) • q.1 + Real.sqrt (1 - Real.exp (-2 * s)) • q.2)).ofLp i *
          h (F q.1) ∂(γ.prod γ))
      (-a * ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ∑ j : ι, mehlerKernel F q.1 (wt q) i j *
          fderiv ℝ h (F q.1) (EuclideanSpace.single j 1) ∂(γ.prod γ)) t := by
  intro γ a b wt
  let E := EuclideanSpace ℝ (Fin n)
  have hF1 : ContDiff ℝ 1 F := hF2.of_le one_le_two
  have hDF_cont : Continuous (fderiv ℝ F) := hF2.continuous_fderiv (by norm_num)
  have hD2F_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hDh_cont : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have h1_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha_sq : Real.exp (-2 * t) = a * a := by rw [← Real.exp_add]; ring_nf
  -- Polynomial bound on `h (F w)` and `fderiv ℝ h (F w)` in terms of `(1 + ‖w‖)^(m * p)`.
  set Kh : ℝ := Ch * (1 + C) ^ p
  have hKh : 0 ≤ Kh := by positivity
  have hhF_bd (w : E) : ‖h (F w)‖ ≤ Kh * (1 + ‖w‖) ^ (m * p) := by
    have h1 : 1 + ‖F w‖ ≤ (1 + C) * (1 + ‖w‖) ^ m := by
      have hge1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg w])
      nlinarith [(hF_poly w).1]
    calc
      ‖h (F w)‖ ≤ Ch * (1 + ‖F w‖) ^ p := (hh_poly (F w)).1
      _ ≤ Ch * ((1 + C) * (1 + ‖w‖) ^ m) ^ p :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 p) hCh
      _ = Kh * (1 + ‖w‖) ^ (m * p) := by rw [mul_pow, ← pow_mul]; ring
  have hDhF_bd (w : E) : ‖fderiv ℝ h (F w)‖ ≤ Kh * (1 + ‖w‖) ^ (m * p) := by
    have h1 : 1 + ‖F w‖ ≤ (1 + C) * (1 + ‖w‖) ^ m := by
      have hge1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg w])
      nlinarith [(hF_poly w).1]
    calc
      ‖fderiv ℝ h (F w)‖ ≤ Ch * (1 + ‖F w‖) ^ p := (hh_poly (F w)).2
      _ ≤ Ch * ((1 + C) * (1 + ‖w‖) ^ m) ^ p :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 p) hCh
      _ = Kh * (1 + ‖w‖) ^ (m * p) := by rw [mul_pow, ← pow_mul]; ring
  -- Step 1: Differentiate under the integral sign at `t > 0`.
  let G : ℝ → E × E → ℝ := fun s q ↦
    (F (Real.exp (-s) • q.1 + Real.sqrt (1 - Real.exp (-2 * s)) • q.2)).ofLp i * h (F q.1)
  let G' : ℝ → E × E → ℝ := fun s q ↦
    (fderiv ℝ F (Real.exp (-s) • q.1 + Real.sqrt (1 - Real.exp (-2 * s)) • q.2)
      ((-Real.exp (-s)) • q.1 +
        (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) • q.2)).ofLp i * h (F q.1)
  have hderiv_pt : ∀ (q : E × E) (s : ℝ), s ∈ Ioo (t / 2) (t + 1) →
      HasDerivAt (G · q) (G' s q) s := by
    intro q s ⟨hs0, _⟩
    have hs_pos : 0 < s := by linarith
    have h1s : 0 < 1 - Real.exp (-2 * s) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * s < 0)]
    have ha_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have hb_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * u)))
        (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) s := by
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * s)) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) s := by
          simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
        simpa [mul_comm] using hlin.exp
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-2 * u)) (2 * Real.exp (-2 * s)) s := by
        have h := (hasDerivAt_const s (1 : ℝ)).sub he
        convert h using 1; ring
      exact ((Real.hasDerivAt_sqrt h1s.ne').comp s hsub).congr_deriv (by field_simp)
    have hwt_d : HasDerivAt
        (fun u : ℝ ↦ Real.exp (-u) • q.1 + Real.sqrt (1 - Real.exp (-2 * u)) • q.2)
        ((-Real.exp (-s)) • q.1 +
          (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) • q.2) s := by
      have h := (ha_d.smul_const q.1).add (hb_d.smul_const q.2)
      convert h using 1
    have hF_d := ((hF1.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hwt_d
    have hFi_d := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hF_d
    simpa [G, G'] using hFi_d.mul_const (h (F q.1))
  set b₀ : ℝ := Real.sqrt (1 - Real.exp (-t))
  have hb₀_pos : 0 < b₀ :=
    Real.sqrt_pos.mpr (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)])
  set B : ℝ := C * Kh * (1 + b₀⁻¹)
  have hG'_bd : ∀ q : E × E, ∀ s ∈ Ioo (t / 2) (t + 1),
      ‖G' s q‖ ≤ B * ((1 + ‖q.1‖) ^ (m + m * p + 1) * (1 + ‖q.2‖) ^ (m + 1)) := by
    intro q s ⟨hs0, _⟩
    have hs_pos : 0 < s := by linarith
    have has1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have ha2s1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hbs_ge : b₀ ≤ Real.sqrt (1 - Real.exp (-2 * s)) :=
      Real.sqrt_le_sqrt (by linarith [Real.exp_le_exp.mpr (by linarith : -2 * s ≤ -t)])
    have hv_bd : ‖(-Real.exp (-s)) • q.1 +
        (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) • q.2‖ ≤
        (1 + b₀⁻¹) * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) := by
      have h1 : ‖(-Real.exp (-s)) • q.1‖ ≤ ‖q.1‖ := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) has1
      have h2 : ‖(Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) • q.2‖ ≤
          b₀⁻¹ * ‖q.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_eq_mul_inv]
        exact (mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) ha2s1).trans
          (inv_anti₀ hb₀_pos hbs_ge)
      have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
      have hq1 : ‖q.1‖ ≤ (1 + ‖q.1‖) * (1 + ‖q.2‖) := by
        nlinarith [norm_nonneg q.1, norm_nonneg q.2]
      have hq2 : ‖q.2‖ ≤ (1 + ‖q.1‖) * (1 + ‖q.2‖) := by
        nlinarith [norm_nonneg q.1, norm_nonneg q.2]
      nlinarith [inv_pos.mpr hb₀_pos]
    have hwt_bd := norm_mehler_interp_le hs_pos.le q.1 q.2
    have hDF_bd : ‖fderiv ℝ F (Real.exp (-s) • q.1 + Real.sqrt (1 - Real.exp (-2 * s)) • q.2)‖ ≤
        C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by
      calc
        ‖fderiv ℝ F _‖ ≤ C * (1 + ‖_‖) ^ m := (hF_poly _).2.1
        _ ≤ C * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hwt_bd m) hC
        _ = C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by rw [mul_pow]
    calc
      ‖G' s q‖
        = ‖(fderiv ℝ F _ _).ofLp i‖ * ‖h (F q.1)‖ := norm_mul _ _
      _ ≤ ‖fderiv ℝ F _ _‖ * ‖h (F q.1)‖ :=
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ i) (norm_nonneg _)
      _ ≤ (‖fderiv ℝ F _‖ * ‖(-Real.exp (-s)) • q.1 +
            (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) • q.2‖) * ‖h (F q.1)‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ F _).le_opNorm _) (norm_nonneg _)
      _ ≤ (C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) *
            ((1 + b₀⁻¹) * ((1 + ‖q.1‖) * (1 + ‖q.2‖)))) *
            (Kh * (1 + ‖q.1‖) ^ (m * p)) := by
            refine mul_le_mul (mul_le_mul hDF_bd hv_bd (norm_nonneg _) (by positivity))
              (hhF_bd q.1) (norm_nonneg _) (by positivity)
      _ = B * ((1 + ‖q.1‖) ^ (m + m * p + 1) * (1 + ‖q.2‖) ^ (m + 1)) := by
            simp only [B, pow_add, pow_one]; ring
  have hbound_int : Integrable (fun q : E × E ↦
      B * ((1 + ‖q.1‖) ^ (m + m * p + 1) * (1 + ‖q.2‖) ^ (m + 1))) (γ.prod γ) :=
    ((integrable_one_add_norm_pow_stdGaussian (m + m * p + 1)).mul_prod
      (integrable_one_add_norm_pow_stdGaussian (m + 1))).const_mul B
  have hG_int : Integrable (G t) (γ.prod γ) := by
    have hm : AEStronglyMeasurable (G t) (γ.prod γ) := by
      have hcont : Continuous (G t) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hF1.continuous.comp (by fun_prop))).mul
          (hh.continuous.comp (hF1.continuous.comp continuous_fst))
      exact hcont.aestronglyMeasurable
    refine (((integrable_one_add_norm_pow_stdGaussian (m + m * p)).mul_prod
      (integrable_one_add_norm_pow_stdGaussian m)).const_mul (C * Kh)).mono' hm
      (.of_forall fun q ↦ ?_)
    have hFwt : ‖F (wt q)‖ ≤ C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by
      calc
        ‖F (wt q)‖ ≤ C * (1 + ‖wt q‖) ^ m := (hF_poly (wt q)).1
        _ ≤ C * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (norm_mehler_interp_le ht.le q.1 q.2) m) hC
        _ = C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by rw [mul_pow]
    calc
      ‖G t q‖ = ‖(F (wt q)).ofLp i‖ * ‖h (F q.1)‖ := norm_mul _ _
      _ ≤ ‖F (wt q)‖ * ‖h (F q.1)‖ :=
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ i) (norm_nonneg _)
      _ ≤ (C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m)) * (Kh * (1 + ‖q.1‖) ^ (m * p)) :=
            mul_le_mul hFwt (hhF_bd q.1) (norm_nonneg _) (by positivity)
      _ = C * Kh * ((1 + ‖q.1‖) ^ (m + m * p) * (1 + ‖q.2‖) ^ m) := by
            rw [pow_add]; ring
  have hG_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (G s) (γ.prod γ) :=
    .of_forall fun s ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hF1.continuous.comp (by fun_prop))).mul
        (hh.continuous.comp (hF1.continuous.comp continuous_fst))).aestronglyMeasurable
  have hG'_meas : AEStronglyMeasurable (G' t) (γ.prod γ) := by
    have hcont : Continuous (G' t) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hDF_cont.comp (by fun_prop)).clm_apply (by fun_prop))).mul
        (hh.continuous.comp (hF1.continuous.comp continuous_fst))
    exact hcont.aestronglyMeasurable
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith)) hG_meas hG_int hG'_meas
    (.of_forall hG'_bd) hbound_int (.of_forall hderiv_pt)).2
  -- Step 2: Evaluate `∫ G' t` via Gaussian IBP in `q.1` and `q.2`.
  suffices heval : ∫ q, G' t q ∂(γ.prod γ) =
      -a * ∫ q, ∑ j : ι, mehlerKernel F q.1 (wt q) i j *
        fderiv ℝ h (F q.1) (EuclideanSpace.single j 1) ∂(γ.prod γ) by
    rwa [heval] at hdiff
  -- Split `G' t q` into coordinate sums over `r : Fin n`.
  let e_r (r : Fin n) : E := EuclideanSpace.single r 1
  have he_r (r : Fin n) : ‖e_r r‖ = 1 := by
    have h := PiLp.norm_single (p := 2) (β := fun _ : Fin n ↦ ℝ) r (1 : ℝ)
    rw [norm_one] at h
    exact h
  let T1 (r : Fin n) (q : E × E) : ℝ :=
    q.1.ofLp r * ((fderiv ℝ F (wt q) (e_r r)).ofLp i * h (F q.1))
  let T2 (r : Fin n) (q : E × E) : ℝ :=
    q.2.ofLp r * ((fderiv ℝ F (wt q) (e_r r)).ofLp i * h (F q.1))
  let D2 (r : Fin n) (q : E × E) : ℝ :=
    (fderiv ℝ (fderiv ℝ F) (wt q) (e_r r) (e_r r)).ofLp i * h (F q.1)
  let M1 (r : Fin n) (q : E × E) : ℝ :=
    (fderiv ℝ F (wt q) (e_r r)).ofLp i *
      ∑ j : ι, (fderiv ℝ F q.1 (e_r r)).ofLp j * fderiv ℝ h (F q.1) (EuclideanSpace.single j 1)
  have hG'_split (q : E × E) :
      G' t q = ∑ r : Fin n, ((-a) * T1 r q + (a * a / b) * T2 r q) := by
    have hstep : G' t q =
        ((fderiv ℝ F (wt q)) ((-a) • q.1 + (a * a / b) • q.2)).ofLp i * h (F q.1) := by
      simp only [G', wt, a, b, ha_sq]
    rw [hstep, clm_apply_eq_sum_single (fderiv ℝ F (wt q))]
    have hsum_i : (∑ r : Fin n, ((-a) • q.1 + (a * a / b) • q.2).ofLp r •
        fderiv ℝ F (wt q) (e_r r)).ofLp i =
        ∑ r : Fin n, ((-a) • q.1 + (a * a / b) • q.2).ofLp r *
          (fderiv ℝ F (wt q) (e_r r)).ofLp i :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) _ Finset.univ
    rw [hsum_i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcoord : ((-a) • q.1 + (a * a / b) • q.2).ofLp r =
        (-a) * q.1.ofLp r + (a * a / b) * q.2.ofLp r := by
      change (EuclideanSpace.proj (𝕜 := ℝ) r) ((-a) • q.1 + (a * a / b) • q.2) = _
      simp only [map_add, map_smul, smul_eq_mul, EuclideanSpace.coe_proj]
    rw [hcoord]
    simp only [T1, T2]
    ring
  have hT1_int (r : Fin n) : Integrable (T1 r) (γ.prod γ) := by
    have hm : AEStronglyMeasurable (T1 r) (γ.prod γ) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp continuous_fst).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((hDF_cont.comp (by fun_prop)).clm_apply continuous_const)).mul
          (hh.continuous.comp (hF1.continuous.comp continuous_fst)))).aestronglyMeasurable
    refine (((integrable_one_add_norm_pow_stdGaussian (m + m * p + 1)).mul_prod
      (integrable_one_add_norm_pow_stdGaussian m)).const_mul (C * Kh)).mono' hm
      (.of_forall fun q ↦ ?_)
    have hDF : ‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ ≤ C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by
      calc
        ‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ ≤ ‖fderiv ℝ F (wt q) (e_r r)‖ :=
            PiLp.norm_apply_le _ i
        _ ≤ ‖fderiv ℝ F (wt q)‖ * ‖e_r r‖ := (fderiv ℝ F (wt q)).le_opNorm _
        _ = ‖fderiv ℝ F (wt q)‖ := by simp [he_r]
        _ ≤ C * (1 + ‖wt q‖) ^ m := (hF_poly (wt q)).2.1
        _ ≤ C * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (norm_mehler_interp_le ht.le q.1 q.2) m) hC
        _ = C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by rw [mul_pow]
    have hq1 : ‖q.1.ofLp r‖ ≤ 1 + ‖q.1‖ := (PiLp.norm_apply_le q.1 r).trans (by linarith)
    calc
      ‖T1 r q‖ = ‖q.1.ofLp r‖ * (‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ * ‖h (F q.1)‖) := by
          simp [T1, norm_mul]
      _ ≤ (1 + ‖q.1‖) * (C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) *
            (Kh * (1 + ‖q.1‖) ^ (m * p))) :=
            mul_le_mul hq1 (mul_le_mul hDF (hhF_bd q.1) (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
      _ = C * Kh * ((1 + ‖q.1‖) ^ (m + m * p + 1) * (1 + ‖q.2‖) ^ m) := by
            simp only [pow_add, pow_one]; ring
  have hT2_int (r : Fin n) : Integrable (T2 r) (γ.prod γ) := by
    have hm : AEStronglyMeasurable (T2 r) (γ.prod γ) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp continuous_snd).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((hDF_cont.comp (by fun_prop)).clm_apply continuous_const)).mul
          (hh.continuous.comp (hF1.continuous.comp continuous_fst)))).aestronglyMeasurable
    refine (((integrable_one_add_norm_pow_stdGaussian (m + m * p)).mul_prod
      (integrable_one_add_norm_pow_stdGaussian (m + 1))).const_mul (C * Kh)).mono' hm
      (.of_forall fun q ↦ ?_)
    have hDF : ‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ ≤ C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by
      calc
        ‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ ≤ ‖fderiv ℝ F (wt q) (e_r r)‖ :=
            PiLp.norm_apply_le _ i
        _ ≤ ‖fderiv ℝ F (wt q)‖ * ‖e_r r‖ := (fderiv ℝ F (wt q)).le_opNorm _
        _ = ‖fderiv ℝ F (wt q)‖ := by simp [he_r]
        _ ≤ C * (1 + ‖wt q‖) ^ m := (hF_poly (wt q)).2.1
        _ ≤ C * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (norm_mehler_interp_le ht.le q.1 q.2) m) hC
        _ = C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by rw [mul_pow]
    have hq2 : ‖q.2.ofLp r‖ ≤ 1 + ‖q.2‖ := (PiLp.norm_apply_le q.2 r).trans (by linarith)
    calc
      ‖T2 r q‖ = ‖q.2.ofLp r‖ * (‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ * ‖h (F q.1)‖) := by
          simp [T2, norm_mul]
      _ ≤ (1 + ‖q.2‖) * (C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) *
            (Kh * (1 + ‖q.1‖) ^ (m * p))) :=
            mul_le_mul hq2 (mul_le_mul hDF (hhF_bd q.1) (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
      _ = C * Kh * ((1 + ‖q.1‖) ^ (m + m * p) * (1 + ‖q.2‖) ^ (m + 1)) := by
            simp only [pow_add, pow_one]; ring
  have hD2_int (r : Fin n) : Integrable (D2 r) (γ.prod γ) := by
    have hm : AEStronglyMeasurable (D2 r) (γ.prod γ) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (((hD2F_cont.comp (by fun_prop)).clm_apply continuous_const).clm_apply
          continuous_const)).mul
        (hh.continuous.comp (hF1.continuous.comp continuous_fst))).aestronglyMeasurable
    refine (((integrable_one_add_norm_pow_stdGaussian (m + m * p)).mul_prod
      (integrable_one_add_norm_pow_stdGaussian m)).const_mul (C * Kh)).mono' hm
      (.of_forall fun q ↦ ?_)
    have hD2 : ‖(fderiv ℝ (fderiv ℝ F) (wt q) (e_r r) (e_r r)).ofLp i‖ ≤
        C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by
      calc
        ‖(fderiv ℝ (fderiv ℝ F) (wt q) (e_r r) (e_r r)).ofLp i‖
          ≤ ‖fderiv ℝ (fderiv ℝ F) (wt q) (e_r r) (e_r r)‖ := PiLp.norm_apply_le _ i
        _ ≤ ‖fderiv ℝ (fderiv ℝ F) (wt q) (e_r r)‖ * ‖e_r r‖ :=
              (fderiv ℝ (fderiv ℝ F) (wt q) (e_r r)).le_opNorm _
        _ ≤ (‖fderiv ℝ (fderiv ℝ F) (wt q)‖ * ‖e_r r‖) * ‖e_r r‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ F) (wt q)).le_opNorm _)
                (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ F) (wt q)‖ := by
              simp [he_r]
        _ ≤ C * (1 + ‖wt q‖) ^ m := (hF_poly (wt q)).2.2
        _ ≤ C * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (norm_mehler_interp_le ht.le q.1 q.2) m) hC
        _ = C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by rw [mul_pow]
    calc
      ‖D2 r q‖ = ‖(fderiv ℝ (fderiv ℝ F) (wt q) (e_r r) (e_r r)).ofLp i‖ * ‖h (F q.1)‖ :=
          norm_mul _ _
      _ ≤ (C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m)) * (Kh * (1 + ‖q.1‖) ^ (m * p)) :=
            mul_le_mul hD2 (hhF_bd q.1) (norm_nonneg _) (by positivity)
      _ = C * Kh * ((1 + ‖q.1‖) ^ (m + m * p) * (1 + ‖q.2‖) ^ m) := by rw [pow_add]; ring
  have hM1_int (r : Fin n) : Integrable (M1 r) (γ.prod γ) := by
    have hM1_eq : M1 r = fun q : E × E ↦
        (fderiv ℝ F (wt q) (e_r r)).ofLp i *
          fderiv ℝ h (F q.1) (fderiv ℝ F q.1 (e_r r)) := funext fun q ↦ by
      simp only [M1]
      congr 1
      rw [clm_apply_eq_sum_single (fderiv ℝ h (F q.1))]
      simp [smul_eq_mul]
    rw [hM1_eq]
    have hm : AEStronglyMeasurable (fun q : E × E ↦
        (fderiv ℝ F (wt q) (e_r r)).ofLp i *
          fderiv ℝ h (F q.1) (fderiv ℝ F q.1 (e_r r))) (γ.prod γ) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hDF_cont.comp (by fun_prop)).clm_apply continuous_const)).mul
        ((hDh_cont.comp (hF1.continuous.comp continuous_fst)).clm_apply
          ((hDF_cont.comp continuous_fst).clm_apply continuous_const))).aestronglyMeasurable
    refine (((integrable_one_add_norm_pow_stdGaussian (m + m + m * p)).mul_prod
      (integrable_one_add_norm_pow_stdGaussian m)).const_mul (C * C * Kh)).mono' hm
      (.of_forall fun q ↦ ?_)
    have hDF1 : ‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ ≤ C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by
      calc
        ‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ ≤ ‖fderiv ℝ F (wt q) (e_r r)‖ :=
            PiLp.norm_apply_le _ i
        _ ≤ ‖fderiv ℝ F (wt q)‖ * ‖e_r r‖ := (fderiv ℝ F (wt q)).le_opNorm _
        _ = ‖fderiv ℝ F (wt q)‖ := by simp [he_r]
        _ ≤ C * (1 + ‖wt q‖) ^ m := (hF_poly (wt q)).2.1
        _ ≤ C * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (norm_mehler_interp_le ht.le q.1 q.2) m) hC
        _ = C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by rw [mul_pow]
    have hDF2 : ‖fderiv ℝ F q.1 (e_r r)‖ ≤ C * (1 + ‖q.1‖) ^ m := by
      calc
        ‖fderiv ℝ F q.1 (e_r r)‖ ≤ ‖fderiv ℝ F q.1‖ * ‖e_r r‖ := (fderiv ℝ F q.1).le_opNorm _
        _ = ‖fderiv ℝ F q.1‖ := by simp [he_r]
        _ ≤ C * (1 + ‖q.1‖) ^ m := (hF_poly q.1).2.1
    calc
      ‖(fderiv ℝ F (wt q) (e_r r)).ofLp i * fderiv ℝ h (F q.1) (fderiv ℝ F q.1 (e_r r))‖
        = ‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ * ‖fderiv ℝ h (F q.1) (fderiv ℝ F q.1 (e_r r))‖ :=
            norm_mul _ _
      _ ≤ ‖(fderiv ℝ F (wt q) (e_r r)).ofLp i‖ *
            (‖fderiv ℝ h (F q.1)‖ * ‖fderiv ℝ F q.1 (e_r r)‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ h (F q.1)).le_opNorm _) (norm_nonneg _)
      _ ≤ (C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m)) *
            ((Kh * (1 + ‖q.1‖) ^ (m * p)) * (C * (1 + ‖q.1‖) ^ m)) :=
            mul_le_mul hDF1 (mul_le_mul (hDhF_bd q.1) hDF2 (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
      _ = C * C * Kh * ((1 + ‖q.1‖) ^ (m + m + m * p) * (1 + ‖q.2‖) ^ m) := by
            simp only [pow_add]; ring
  -- Gaussian IBP for `T1 r` (in `q.1`) and `T2 r` (in `q.2`).
  have hIBP1 (r : Fin n) : ∫ q, T1 r q ∂(γ.prod γ) =
      a * ∫ q, D2 r q ∂(γ.prod γ) + ∫ q, M1 r q ∂(γ.prod γ) := by
    have hadd_int : Integrable (fun q : E × E ↦ a * D2 r q + M1 r q) (γ.prod γ) :=
      ((hD2_int r).const_mul a).add (hM1_int r)
    rw [integral_prod_symm _ (hT1_int r), ← integral_const_mul,
      ← integral_add ((hD2_int r).const_mul a) (hM1_int r),
      integral_prod_symm _ hadd_int]
    refine integral_congr_ae ?_
    filter_upwards [(hT1_int r).prod_left_ae, hadd_int.prod_left_ae] with w' h1int h2int
    let ψ : E → ℝ := fun w ↦ (fderiv ℝ F (a • w + b • w') (e_r r)).ofLp i * h (F w)
    have hψ_c1 : ContDiff ℝ 1 ψ := by
      have h1 : ContDiff ℝ 1 (fun w : E ↦ (fderiv ℝ F (a • w + b • w') (e_r r)).ofLp i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
          (((hF2.fderiv_right (m := 1) (by norm_num)).comp
            (((contDiff_const (c := a)).smul contDiff_id).add contDiff_const)).clm_apply
              contDiff_const)
      exact h1.mul (hh.comp hF1)
    have hψ_fderiv (w : E) :
        fderiv ℝ ψ w (e_r r) = a * D2 r (w, w') + M1 r (w, w') := by
      have haff : HasFDerivAt (fun u : E ↦ a • u + b • w')
          (a • ContinuousLinearMap.id ℝ E) w := by
        simpa using ((hasFDerivAt_id w).const_smul a).add_const (b • w')
      have hDF_d : HasFDerivAt (fun u : E ↦ fderiv ℝ F (a • u + b • w'))
          ((fderiv ℝ (fderiv ℝ F) (a • w + b • w')).comp (a • ContinuousLinearMap.id ℝ E)) w :=
        (((hF2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt).comp
          w haff
      have hpart1 : HasFDerivAt (fun u : E ↦ (fderiv ℝ F (a • u + b • w') (e_r r)).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (e_r r)).comp
              ((fderiv ℝ (fderiv ℝ F) (a • w + b • w')).comp (a • ContinuousLinearMap.id ℝ E))))
          w :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (e_r r)).hasFDerivAt.comp w hDF_d)
      have hpart2 : HasFDerivAt (fun u : E ↦ h (F u))
          ((fderiv ℝ h (F w)).comp (fderiv ℝ F w)) w :=
        ((hh.differentiable one_ne_zero _).hasFDerivAt).comp w
          ((hF1.differentiable one_ne_zero _).hasFDerivAt)
      have hmul : HasFDerivAt ψ
          (((fderiv ℝ F (a • w + b • w') (e_r r)).ofLp i) •
            ((fderiv ℝ h (F w)).comp (fderiv ℝ F w)) +
            h (F w) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
              ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (e_r r)).comp
                ((fderiv ℝ (fderiv ℝ F) (a • w + b • w')).comp
                  (a • ContinuousLinearMap.id ℝ E))))) w :=
        hpart1.mul hpart2
      rw [hmul.fderiv]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, map_smul,
        EuclideanSpace.coe_proj]
      rw [clm_apply_eq_sum_single (fderiv ℝ h (F w))]
      simp only [D2, M1, wt, smul_eq_mul]
      ring
    have hdf_int : Integrable (fun w : E ↦ fderiv ℝ ψ w (e_r r)) γ :=
      h2int.congr (.of_forall fun w ↦ (hψ_fderiv w).symm)
    rw [integral_coord_mul_eq_integral_fderiv_stdGaussian r hψ_c1 h1int hdf_int]
    exact integral_congr_ae (.of_forall hψ_fderiv)
  have hIBP2 (r : Fin n) : ∫ q, T2 r q ∂(γ.prod γ) = b * ∫ q, D2 r q ∂(γ.prod γ) := by
    rw [integral_prod _ (hT2_int r), ← integral_const_mul,
      integral_prod _ ((hD2_int r).const_mul b)]
    refine integral_congr_ae ?_
    filter_upwards [(hT2_int r).prod_right_ae,
      ((hD2_int r).const_mul b).prod_right_ae] with w h1int h2int
    let ψ : E → ℝ := fun w' ↦ (fderiv ℝ F (a • w + b • w') (e_r r)).ofLp i * h (F w)
    have hψ_c1 : ContDiff ℝ 1 ψ := by
      have h1 : ContDiff ℝ 1 (fun w' : E ↦ (fderiv ℝ F (a • w + b • w') (e_r r)).ofLp i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
          (((hF2.fderiv_right (m := 1) (by norm_num)).comp
            (contDiff_const.add ((contDiff_const (c := b)).smul contDiff_id))).clm_apply
              contDiff_const)
      exact h1.mul contDiff_const
    have hψ_fderiv (w' : E) : fderiv ℝ ψ w' (e_r r) = b * D2 r (w, w') := by
      have haff : HasFDerivAt (fun u : E ↦ a • w + b • u)
          (b • ContinuousLinearMap.id ℝ E) w' := by
        simpa using ((hasFDerivAt_id w').const_smul b).const_add (a • w)
      have hDF_d : HasFDerivAt (fun u : E ↦ fderiv ℝ F (a • w + b • u))
          ((fderiv ℝ (fderiv ℝ F) (a • w + b • w')).comp (b • ContinuousLinearMap.id ℝ E)) w' :=
        (((hF2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt).comp
          w' haff
      have hpart1 : HasFDerivAt (fun u : E ↦ (fderiv ℝ F (a • w + b • u) (e_r r)).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (e_r r)).comp
              ((fderiv ℝ (fderiv ℝ F) (a • w + b • w')).comp (b • ContinuousLinearMap.id ℝ E))))
          w' :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w'
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (e_r r)).hasFDerivAt.comp w' hDF_d)
      have hmul := hpart1.mul_const (h (F w))
      rw [hmul.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, EuclideanSpace.coe_proj, D2, wt]
      ring
    have hdf_int : Integrable (fun w' : E ↦ fderiv ℝ ψ w' (e_r r)) γ :=
      h2int.congr (.of_forall fun w' ↦ (hψ_fderiv w').symm)
    rw [integral_coord_mul_eq_integral_fderiv_stdGaussian r hψ_c1 h1int hdf_int]
    exact integral_congr_ae (.of_forall hψ_fderiv)
  -- Combine: the `D2 r` terms cancel identically!
  have hsum_eq : ∫ q, G' t q ∂(γ.prod γ) = -a * ∑ r : Fin n, ∫ q, M1 r q ∂(γ.prod γ) := by
    simp_rw [hG'_split]
    have hcomb_int (r : Fin n) :
        Integrable (fun q : E × E ↦ -a * T1 r q + a * a / b * T2 r q) (γ.prod γ) :=
      ((hT1_int r).const_mul (-a)).add ((hT2_int r).const_mul (a * a / b))
    rw [integral_finsetSum Finset.univ fun r _ ↦ hcomb_int r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_add ((hT1_int r).const_mul (-a)) ((hT2_int r).const_mul (a * a / b)),
      integral_const_mul, integral_const_mul, hIBP1 r, hIBP2 r]
    have hb_ne : b ≠ 0 := hb_pos.ne'
    field_simp
    ring
  rw [hsum_eq, ← integral_finsetSum _ fun r _ ↦ hM1_int r]
  congr 1
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [M1, mehlerKernel, e_r, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Master Mehler--Ornstein--Uhlenbeck Integration-by-Parts Identity**:
for a centered $C^2$ map $F \colon \mathbb{R}^n \to \mathbb{R}^\iota$ with polynomial growth of
$F, \mathrm{D}F, \mathrm{D}^2 F$, and any $C^1$ test function $h \colon \mathbb{R}^\iota \to
\mathbb{R}$ with polynomial growth of $h, \mathrm{D}h$,
$$\int_{\mathbb{R}^n} F(w)_i\, h(F(w)) \,\mathrm{d}\gamma_n(w)
  = \int_{\mathbb{R}^n} \sum_{j \in \iota} \tau_F(w)_{ij}\,\partial_j h(F(w))
    \,\mathrm{d}\gamma_n(w).$$ -/
theorem integral_mul_eq_integral_mehlerSteinKernel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} (hF2 : ContDiff ℝ 2 F)
    (hF0 : ∫ w, F w ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0)
    (hF_poly : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n),
      ‖F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (1 + ‖w‖) ^ m)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_poly : ∃ (Ch : ℝ) (p : ℕ), 0 ≤ Ch ∧ ∀ x : EuclideanSpace ℝ ι,
      ‖h x‖ ≤ Ch * (1 + ‖x‖) ^ p ∧ ‖fderiv ℝ h x‖ ≤ Ch * (1 + ‖x‖) ^ p)
    (i : ι) :
    ∫ w, (F w).ofLp i * h (F w) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ w, ∑ j : ι, mehlerSteinKernel F w i j *
        fderiv ℝ h (F w) (EuclideanSpace.single j 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨C, m, hC, hFp⟩ := hF_poly
  obtain ⟨Ch, p, hCh, hhp⟩ := hh_poly
  let E := EuclideanSpace ℝ (Fin n)
  set γ : Measure E := stdGaussian E
  have hF1 : ContDiff ℝ 1 F := hF2.of_le one_le_two
  have hDF_cont : Continuous (fderiv ℝ F) := hF2.continuous_fderiv (by norm_num)
  have hDh_cont : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  set Kh : ℝ := Ch * (1 + C) ^ p
  have hKh : 0 ≤ Kh := by positivity
  have hhF_bd (w : E) : ‖h (F w)‖ ≤ Kh * (1 + ‖w‖) ^ (m * p) := by
    have h1 : 1 + ‖F w‖ ≤ (1 + C) * (1 + ‖w‖) ^ m := by
      have hge1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg w])
      nlinarith [(hFp w).1]
    calc
      ‖h (F w)‖ ≤ Ch * (1 + ‖F w‖) ^ p := (hhp (F w)).1
      _ ≤ Ch * ((1 + C) * (1 + ‖w‖) ^ m) ^ p :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 p) hCh
      _ = Kh * (1 + ‖w‖) ^ (m * p) := by rw [mul_pow, ← pow_mul]; ring
  have hDhF_bd (w : E) : ‖fderiv ℝ h (F w)‖ ≤ Kh * (1 + ‖w‖) ^ (m * p) := by
    have h1 : 1 + ‖F w‖ ≤ (1 + C) * (1 + ‖w‖) ^ m := by
      have hge1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg w])
      nlinarith [(hFp w).1]
    calc
      ‖fderiv ℝ h (F w)‖ ≤ Ch * (1 + ‖F w‖) ^ p := (hhp (F w)).2
      _ ≤ Ch * ((1 + C) * (1 + ‖w‖) ^ m) ^ p :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 p) hCh
      _ = Kh * (1 + ‖w‖) ^ (m * p) := by rw [mul_pow, ← pow_mul]; ring
  let Φ : ℝ → ℝ := fun t ↦
    ∫ q : E × E, (F (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)).ofLp i *
      h (F q.1) ∂(γ.prod γ)
  let Φ' : ℝ → ℝ := fun t ↦
    -Real.exp (-t) * ∫ q : E × E,
      ∑ j : ι, mehlerKernel F q.1
        (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2) i j *
        fderiv ℝ h (F q.1) (EuclideanSpace.single j 1) ∂(γ.prod γ)
  have hΦ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Φ (Φ' t) t := fun t ht ↦
    mehler_deriv_slice hF2 hC hFp hh hCh hhp i ht
  -- Uniform domination for `Φ(t)` on `[0, ∞)` gives continuity at `0⁺` and limit `0` at `+∞`.
  have hdom_Φ : Integrable (fun q : E × E ↦
      C * Kh * ((1 + ‖q.1‖) ^ (m + m * p) * (1 + ‖q.2‖) ^ m)) (γ.prod γ) :=
    ((integrable_one_add_norm_pow_stdGaussian (m + m * p)).mul_prod
      (integrable_one_add_norm_pow_stdGaussian m)).const_mul (C * Kh)
  have hΦ_bd : ∀ t ≥ (0 : ℝ), ∀ q : E × E,
      ‖(F (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)).ofLp i * h (F q.1)‖ ≤
        C * Kh * ((1 + ‖q.1‖) ^ (m + m * p) * (1 + ‖q.2‖) ^ m) := fun t ht q ↦ by
    have hFwt : ‖F (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ≤
        C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by
      calc
        ‖F _‖ ≤ C * (1 + ‖_‖) ^ m := (hFp _).1
        _ ≤ C * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (norm_mehler_interp_le ht q.1 q.2) m) hC
        _ = C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by rw [mul_pow]
    calc
      ‖(F _).ofLp i * h (F q.1)‖ = ‖(F _).ofLp i‖ * ‖h (F q.1)‖ := norm_mul _ _
      _ ≤ ‖F _‖ * ‖h (F q.1)‖ :=
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ i) (norm_nonneg _)
      _ ≤ (C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m)) * (Kh * (1 + ‖q.1‖) ^ (m * p)) :=
            mul_le_mul hFwt (hhF_bd q.1) (norm_nonneg _) (by positivity)
      _ = C * Kh * ((1 + ‖q.1‖) ^ (m + m * p) * (1 + ‖q.2‖) ^ m) := by rw [pow_add]; ring
  have hΦ_cont0 : ContinuousWithinAt Φ (Ici (0 : ℝ)) 0 := by
    refine continuousWithinAt_of_dominated (bound := fun q : E × E ↦
        C * Kh * ((1 + ‖q.1‖) ^ (m + m * p) * (1 + ‖q.2‖) ^ m))
      (.of_forall fun t ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hF1.continuous.comp (by fun_prop))).mul
          (hh.continuous.comp (hF1.continuous.comp continuous_fst))).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun t ht ↦ .of_forall (hΦ_bd t ht)) hdom_Φ
      (.of_forall fun q ↦ ?_)
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (hF1.continuous.comp (by fun_prop))).mul continuous_const).continuousWithinAt
  have hΦ_top : Tendsto Φ atTop (𝓝 0) := by
    have hlim_zero : ∫ q : E × E, (F q.2).ofLp i * h (F q.1) ∂(γ.prod γ) = 0 := by
      have hcomm : (fun q : E × E ↦ (F q.2).ofLp i * h (F q.1)) =
          fun q ↦ h (F q.1) * (F q.2).ofLp i := by funext q; ring
      rw [hcomm, integral_prod_mul (f := fun w : E ↦ h (F w)) (g := fun w' : E ↦ (F w').ofLp i)]
      have hFi0 : ∫ w' : E, (F w').ofLp i ∂γ = 0 := by
        have hFint : Integrable F γ :=
          ((integrable_one_add_norm_pow_stdGaussian m).const_mul C).mono'
            hF1.continuous.aestronglyMeasurable (.of_forall fun w ↦ (hFp w).1)
        have hclm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hFint
        simp only [EuclideanSpace.coe_proj, hF0, map_zero] at hclm
        exact hclm
      rw [hFi0, mul_zero]
    rw [← hlim_zero]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun q : E × E ↦ C * Kh * ((1 + ‖q.1‖) ^ (m + m * p) * (1 + ‖q.2‖) ^ m))
      (.of_forall fun t ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hF1.continuous.comp (by fun_prop))).mul
          (hh.continuous.comp (hF1.continuous.comp continuous_fst))).aestronglyMeasurable)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ .of_forall (hΦ_bd t ht)⟩) hdom_Φ
      (.of_forall fun q ↦ ?_)
    have ha_t : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hb_t : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * t))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
      have h12 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h2
      rw [sub_zero] at h12
      have hsq : Tendsto (Real.sqrt ∘ fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (Real.sqrt 1)) :=
        (Real.continuous_sqrt.tendsto 1).comp h12
      rw [Real.sqrt_one] at hsq
      exact hsq
    have hwt_t : Tendsto
        (fun t : ℝ ↦ Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)
        atTop (𝓝 q.2) := by
      simpa using (ha_t.smul_const q.1).add (hb_t.smul_const q.2)
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hF1.continuous).tendsto q.2).comp
      hwt_t).mul_const (h (F q.1))
  -- Joint integrability of `e^{-t} * mehlerKernel * ∂_j h` on `Ioi 0 × (E × E)`.
  set μ_t : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmk_bd (t : ℝ) (ht : 0 ≤ t) (q : E × E) (j : ι) :
      ‖mehlerKernel F q.1
          (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2) i j‖ ≤
        (n : ℝ) * C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) := by
    have hsum : ‖mehlerKernel F q.1
        (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2) i j‖ ≤
        ∑ r : Fin n, ‖(fderiv ℝ F (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)
          (EuclideanSpace.single r 1)).ofLp i *
          (fderiv ℝ F q.1 (EuclideanSpace.single r 1)).ofLp j‖ := norm_sum_le _ _
    refine hsum.trans ?_
    have hterm (r : Fin n) :
        ‖(fderiv ℝ F (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)
          (EuclideanSpace.single r 1)).ofLp i *
          (fderiv ℝ F q.1 (EuclideanSpace.single r 1)).ofLp j‖ ≤
          C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) := by
      have h1 : ‖(fderiv ℝ F (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)
          (EuclideanSpace.single r 1)).ofLp i‖ ≤ C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by
        calc
          ‖_‖ ≤ ‖fderiv ℝ F _ (EuclideanSpace.single r 1)‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖fderiv ℝ F _‖ * ‖EuclideanSpace.single r (1 : ℝ)‖ := (fderiv ℝ F _).le_opNorm _
          _ = ‖fderiv ℝ F _‖ := by simp [EuclideanSpace.single, PiLp.norm_single]
          _ ≤ C * (1 + ‖_‖) ^ m := (hFp _).2.1
          _ ≤ C * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                  (norm_mehler_interp_le ht q.1 q.2) m) hC
          _ = C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by rw [mul_pow]
      have h2 : ‖(fderiv ℝ F q.1 (EuclideanSpace.single r 1)).ofLp j‖ ≤
          C * (1 + ‖q.1‖) ^ m := by
        calc
          ‖_‖ ≤ ‖fderiv ℝ F q.1 (EuclideanSpace.single r 1)‖ := PiLp.norm_apply_le _ j
          _ ≤ ‖fderiv ℝ F q.1‖ * ‖EuclideanSpace.single r (1 : ℝ)‖ := (fderiv ℝ F q.1).le_opNorm _
          _ = ‖fderiv ℝ F q.1‖ := by simp [EuclideanSpace.single, PiLp.norm_single]
          _ ≤ C * (1 + ‖q.1‖) ^ m := (hFp q.1).2.1
      rw [norm_mul]
      calc
        ‖_‖ * ‖_‖ ≤ (C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m)) * (C * (1 + ‖q.1‖) ^ m) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) := by rw [pow_add]; ring
    calc
      ∑ r : Fin n, ‖_‖ ≤ ∑ _r : Fin n, C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (n : ℝ) * C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hjoint_int (j : ι) : Integrable (fun z : ℝ × (E × E) ↦
      Real.exp (-z.1) * mehlerKernel F z.2.1
        (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j *
        fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1)) (μ_t.prod (γ.prod γ)) := by
    have hm : AEStronglyMeasurable (fun z : ℝ × (E × E) ↦
        Real.exp (-z.1) * mehlerKernel F z.2.1
          (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j *
          fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1)) (μ_t.prod (γ.prod γ)) := by
      have hwt : Continuous (fun z : ℝ × (E × E) ↦
          Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) := by fun_prop
      have hmk : Continuous (fun z : ℝ × (E × E) ↦
          mehlerKernel F z.2.1
            (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j) := by
        have h1 (r : Fin n) : Continuous (fun z : ℝ × (E × E) ↦
            (fderiv ℝ F (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2)
              (EuclideanSpace.single r 1)).ofLp i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            ((hDF_cont.comp hwt).clm_apply continuous_const)
        have h2 (r : Fin n) : Continuous (fun z : ℝ × (E × E) ↦
            (fderiv ℝ F z.2.1 (EuclideanSpace.single r 1)).ofLp j) :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
            ((hDF_cont.comp (continuous_fst.comp continuous_snd)).clm_apply continuous_const)
        unfold mehlerKernel
        fun_prop
      have hdh : Continuous (fun z : ℝ × (E × E) ↦
          fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1)) :=
        (hDh_cont.comp (hF1.continuous.comp (continuous_fst.comp continuous_snd))).clm_apply
          continuous_const
      exact (((Real.continuous_exp.comp continuous_fst.neg).mul hmk).mul hdh).aestronglyMeasurable
    have hdom : Integrable (fun z : ℝ × (E × E) ↦
        Real.exp (-z.1) * ((n : ℝ) * C ^ 2 * Kh *
          ((1 + ‖z.2.1‖) ^ (m + m + m * p) * (1 + ‖z.2.2‖) ^ m))) (μ_t.prod (γ.prod γ)) :=
      (integrableOn_exp_neg_Ioi 0).mul_prod
        (((integrable_one_add_norm_pow_stdGaussian (m + m + m * p)).mul_prod
          (integrable_one_add_norm_pow_stdGaussian m)).const_mul ((n : ℝ) * C ^ 2 * Kh))
    refine hdom.mono' hm ?_
    have hpos : ∀ᵐ z : ℝ × (E × E) ∂(μ_t.prod (γ.prod γ)), 0 < z.1 := by
      have h1 : ∀ᵐ t : ℝ ∂μ_t, 0 < t := ae_restrict_mem measurableSet_Ioi
      exact Measure.quasiMeasurePreserving_fst.ae h1
    filter_upwards [hpos] with z hz
    have hdhj : ‖fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1)‖ ≤
        Kh * (1 + ‖z.2.1‖) ^ (m * p) := by
      calc
        ‖_‖ ≤ ‖fderiv ℝ h (F z.2.1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            (fderiv ℝ h (F z.2.1)).le_opNorm _
        _ = ‖fderiv ℝ h (F z.2.1)‖ := by simp [EuclideanSpace.single, PiLp.norm_single]
        _ ≤ Kh * (1 + ‖z.2.1‖) ^ (m * p) := hDhF_bd z.2.1
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (-z.1) * ‖mehlerKernel _ _ _ i j‖ * ‖fderiv ℝ h (F z.2.1) _‖
        ≤ Real.exp (-z.1) * ((n : ℝ) * C ^ 2 * ((1 + ‖z.2.1‖) ^ (m + m) * (1 + ‖z.2.2‖) ^ m)) *
            (Kh * (1 + ‖z.2.1‖) ^ (m * p)) := by
            gcongr
            exact hmk_bd z.1 hz.le z.2 j
      _ = Real.exp (-z.1) * ((n : ℝ) * C ^ 2 * Kh *
            ((1 + ‖z.2.1‖) ^ (m + m + m * p) * (1 + ‖z.2.2‖) ^ m)) := by
            rw [pow_add]; ring
  have hsum_joint : Integrable (fun z : ℝ × (E × E) ↦
      Real.exp (-z.1) * ∑ j : ι, mehlerKernel F z.2.1
        (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j *
        fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1)) (μ_t.prod (γ.prod γ)) := by
    have heq : (fun z : ℝ × (E × E) ↦ Real.exp (-z.1) * ∑ j : ι, mehlerKernel F z.2.1
        (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j *
        fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1)) =
        fun z ↦ ∑ j : ι, Real.exp (-z.1) * mehlerKernel F z.2.1
          (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j *
          fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1) := by
      funext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum _ fun j _ ↦ hjoint_int j
  have hΦ'_int : IntegrableOn Φ' (Ioi (0 : ℝ)) := by
    have h1 : Integrable (fun t : ℝ ↦ ∫ q : E × E,
        Real.exp (-t) * ∑ j : ι, mehlerKernel F q.1
          (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2) i j *
          fderiv ℝ h (F q.1) (EuclideanSpace.single j 1) ∂(γ.prod γ)) μ_t :=
      hsum_joint.integral_prod_left
    refine h1.neg.congr (.of_forall fun t ↦ ?_)
    simp only [Pi.neg_apply, Φ', integral_const_mul, neg_mul]
  -- Apply improper FTC on `(0, ∞)`!
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hΦ_cont0 hΦ_deriv hΦ'_int hΦ_top
  rw [zero_sub] at hftc
  have hΦ0 : Φ 0 = ∫ w : E, (F w).ofLp i * h (F w) ∂γ := by
    simp only [Φ, neg_zero, Real.exp_zero, mul_zero, sub_self, Real.sqrt_zero, one_smul,
      zero_smul, add_zero]
    have hm0 : Continuous (fun q : E × E ↦ (F q.1).ofLp i * h (F q.1)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hF1.continuous.comp continuous_fst)).mul
        (hh.continuous.comp (hF1.continuous.comp continuous_fst))
    have h1 : Integrable (fun q : E × E ↦ (F q.1).ofLp i * h (F q.1)) (γ.prod γ) :=
      hdom_Φ.mono' hm0.aestronglyMeasurable (.of_forall fun q ↦ by
        simpa using hΦ_bd 0 le_rfl q)
    rw [integral_prod _ h1]
    simp only [integral_const, probReal_univ, one_smul]
  have hneg : Φ 0 = ∫ t in Ioi (0 : ℝ),
      Real.exp (-t) * ∫ q : E × E,
        ∑ j : ι, mehlerKernel F q.1
          (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2) i j *
          fderiv ℝ h (F q.1) (EuclideanSpace.single j 1) ∂(γ.prod γ) := by
    have h := congr_arg Neg.neg hftc
    rw [neg_neg, ← integral_neg] at h
    simpa [Φ'] using h.symm
  rw [← hΦ0, hneg]
  -- Swap integrals via Fubini to match `mehlerSteinKernel`.
  have hswap1 : ∫ t in Ioi (0 : ℝ),
      Real.exp (-t) * ∫ q : E × E,
        ∑ j : ι, mehlerKernel F q.1
          (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2) i j *
          fderiv ℝ h (F q.1) (EuclideanSpace.single j 1) ∂(γ.prod γ) =
      ∫ z : ℝ × (E × E),
        Real.exp (-z.1) * ∑ j : ι, mehlerKernel F z.2.1
          (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j *
          fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1) ∂(μ_t.prod (γ.prod γ)) := by
    rw [integral_prod _ hsum_joint]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (integral_const_mul _ _).symm
  rw [hswap1]
  have hsum_out : (fun z : ℝ × (E × E) ↦
      Real.exp (-z.1) * ∑ j : ι, mehlerKernel F z.2.1
        (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j *
        fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1)) =
      fun z ↦ ∑ j : ι, Real.exp (-z.1) * mehlerKernel F z.2.1
        (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j *
        fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1) := by
    funext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_out, integral_finsetSum _ fun j _ ↦ hjoint_int j]
  have hper_j (j : ι) :
      ∫ z : ℝ × (E × E),
        Real.exp (-z.1) * mehlerKernel F z.2.1
          (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j *
          fderiv ℝ h (F z.2.1) (EuclideanSpace.single j 1) ∂(μ_t.prod (γ.prod γ)) =
      ∫ w : E, mehlerSteinKernel F w i j * fderiv ℝ h (F w) (EuclideanSpace.single j 1) ∂γ := by
    -- Reassociate `μ_t × (γ × γ)` to `γ × (μ_t × γ)` via `MeasurableEquiv.prodAssoc`.
    let eA : (ℝ × (E × E)) ≃ᵐ (E × (ℝ × E)) :=
      (MeasurableEquiv.prodAssoc).symm.trans
        ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl E)) |>.trans
        MeasurableEquiv.prodAssoc
    have hmpA : MeasurePreserving eA (μ_t.prod (γ.prod γ)) (γ.prod (μ_t.prod γ)) :=
      (MeasureTheory.measurePreserving_prodAssoc γ μ_t γ).comp
        (((Measure.measurePreserving_swap).prod (MeasurePreserving.id γ)).comp
          (MeasureTheory.measurePreserving_prodAssoc μ_t γ γ).symm)
    have hpull : Integrable (fun u : E × (ℝ × E) ↦
        Real.exp (-u.2.1) * mehlerKernel F u.1
          (Real.exp (-u.2.1) • u.1 + Real.sqrt (1 - Real.exp (-2 * u.2.1)) • u.2.2) i j *
          fderiv ℝ h (F u.1) (EuclideanSpace.single j 1)) (γ.prod (μ_t.prod γ)) := by
      have h := (hmpA.symm.integrable_comp_emb eA.symm.measurableEmbedding).mpr (hjoint_int j)
      exact h.congr (.of_forall fun ⟨w, t, w'⟩ ↦ rfl)
    rw [← hmpA.symm.integral_comp eA.symm.measurableEmbedding]
    change ∫ u : E × (ℝ × E),
        Real.exp (-u.2.1) * mehlerKernel F u.1
          (Real.exp (-u.2.1) • u.1 + Real.sqrt (1 - Real.exp (-2 * u.2.1)) • u.2.2) i j *
          fderiv ℝ h (F u.1) (EuclideanSpace.single j 1) ∂(γ.prod (μ_t.prod γ)) = _
    rw [integral_prod _ hpull]
    refine integral_congr_ae ?_
    filter_upwards [hpull.prod_right_ae] with w hw
    rw [integral_prod _ hw]
    have hmul_out : (∫ t in Ioi (0 : ℝ), ∫ w' : E,
          Real.exp (-t) * mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j *
            fderiv ℝ h (F w) (EuclideanSpace.single j 1) ∂γ) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          ∫ w' : E, mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j ∂γ) *
          fderiv ℝ h (F w) (EuclideanSpace.single j 1) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← integral_const_mul, ← integral_mul_const]
    exact hmul_out
  have hrhs_int (j : ι) : Integrable (fun w : E ↦
      mehlerSteinKernel F w i j * fderiv ℝ h (F w) (EuclideanSpace.single j 1)) γ := by
    let eA : (ℝ × (E × E)) ≃ᵐ (E × (ℝ × E)) :=
      (MeasurableEquiv.prodAssoc).symm.trans
        ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl E)) |>.trans
        MeasurableEquiv.prodAssoc
    have hmpA : MeasurePreserving eA (μ_t.prod (γ.prod γ)) (γ.prod (μ_t.prod γ)) :=
      (MeasureTheory.measurePreserving_prodAssoc γ μ_t γ).comp
        (((Measure.measurePreserving_swap).prod (MeasurePreserving.id γ)).comp
          (MeasureTheory.measurePreserving_prodAssoc μ_t γ γ).symm)
    have hpull : Integrable (fun u : E × (ℝ × E) ↦
        Real.exp (-u.2.1) * mehlerKernel F u.1
          (Real.exp (-u.2.1) • u.1 + Real.sqrt (1 - Real.exp (-2 * u.2.1)) • u.2.2) i j *
          fderiv ℝ h (F u.1) (EuclideanSpace.single j 1)) (γ.prod (μ_t.prod γ)) :=
      ((hmpA.symm.integrable_comp_emb eA.symm.measurableEmbedding).mpr (hjoint_int j)).congr
        (.of_forall fun ⟨w, t, w'⟩ ↦ rfl)
    refine hpull.integral_prod_left.congr ?_
    filter_upwards [hpull.prod_right_ae] with w hw
    rw [integral_prod _ hw, mehlerSteinKernel, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← integral_const_mul, ← integral_mul_const]
  simp_rw [hper_j]
  exact (integral_finsetSum _ fun j _ ↦ hrhs_int j).symm

/-- **Mehler--Ornstein--Uhlenbeck Stein Kernel Theorem**: for a centered $C^2$ map
$F \colon \mathbb{R}^n \to \mathbb{R}^\iota$ with polynomial growth of $F, \mathrm{D}F,
\mathrm{D}^2 F$, `mehlerSteinKernel F` is a Stein kernel for $F$ under
`stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem hasSteinKernel_mehler_gaussian {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} (hF2 : ContDiff ℝ 2 F)
    (hF0 : ∫ w, F w ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0)
    (hF_poly : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n),
      ‖F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (1 + ‖w‖) ^ m) :
    HasSteinKernel (stdGaussian (EuclideanSpace ℝ (Fin n))) F (mehlerSteinKernel F) := by
  rw [hasSteinKernel_iff]
  intro i h hh hhc
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨Mdh, hMdh⟩ := (hh.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hhc.fderiv ℝ)
  refine integral_mul_eq_integral_mehlerSteinKernel hF2 hF0 hF_poly (hh.of_le (by simp))
    ⟨max Mh Mdh, 0, (norm_nonneg (h 0)).trans ((hMh 0).trans (le_max_left _ _)), fun x ↦ ?_⟩ i
  simp only [pow_zero, mul_one]
  exact ⟨(hMh x).trans (le_max_left _ _), (hMdh x).trans (le_max_right _ _)⟩

/-- The expectation of the Mehler Stein kernel `mehlerSteinKernel F` equals the covariance matrix
of `F_\# γ_n`. -/
theorem integral_mehlerSteinKernel_eq_covMatrix {n : ℕ} {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} (hF2 : ContDiff ℝ 2 F)
    (hF0 : ∫ w, F w ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0)
    (hF_poly : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n),
      ‖F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (1 + ‖w‖) ^ m) (i j : ι) :
    ∫ w, mehlerSteinKernel F w i j ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ (Fin n))).map F) i j := by
  classical
  obtain ⟨C, m, hC, hFp⟩ := hF_poly
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hF1 : ContDiff ℝ 1 F := hF2.of_le one_le_two
  let pj : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  have hmaster := integral_mul_eq_integral_mehlerSteinKernel hF2 hF0 ⟨C, m, hC, hFp⟩
    pj.contDiff ⟨1, 1, zero_le_one, fun x ↦ by
      simp only [pow_one, one_mul, pj.fderiv]
      refine ⟨(PiLp.norm_apply_le x j).trans (by linarith), ?_⟩
      have hle : ‖pj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [pj] using PiLp.norm_apply_le v j
      linarith [norm_nonneg x]⟩ i
  have hderiv_pj (w : EuclideanSpace ℝ (Fin n)) (k : ι) :
      fderiv ℝ pj (F w) (EuclideanSpace.single k 1) = if k = j then 1 else 0 := by
    rw [pj.fderiv]
    by_cases hkj : k = j
    · subst hkj; simp [pj, EuclideanSpace.single]
    · simp [pj, EuclideanSpace.single, hkj, Ne.symm hkj]
  simp_rw [hderiv_pj] at hmaster
  have hsum_j (w : EuclideanSpace ℝ (Fin n)) :
      (∑ k : ι, mehlerSteinKernel F w i k * if k = j then 1 else 0) =
        mehlerSteinKernel F w i j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hsum_j] at hmaster
  rw [← hmaster, TauCeti.covMatrix_apply]
  have hFi2 (k : ι) : MemLp (fun w ↦ (F w).ofLp k) 2 γ := by
    have hsq : Integrable (fun w ↦ ‖(F w).ofLp k‖ ^ 2) γ := by
      refine ((integrable_one_add_norm_pow_stdGaussian (m + m)).const_mul (C ^ 2)).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hF1.continuous).norm.pow 2
          |>.aestronglyMeasurable) (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖(F w).ofLp k‖ ≤ C * (1 + ‖w‖) ^ m := (PiLp.norm_apply_le _ k).trans (hFp w).1
      calc
        ‖(F w).ofLp k‖ ^ 2 ≤ (C * (1 + ‖w‖) ^ m) ^ 2 :=
            sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr h1
        _ = C ^ 2 * (1 + ‖w‖) ^ (m + m) := by rw [mul_pow, ← pow_mul, mul_two]
    exact (memLp_two_iff_integrable_sq_norm
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hF1.continuous).aestronglyMeasurable)).mpr
      hsq
  have hFi_mean (k : ι) : ∫ w, (F w).ofLp k ∂γ = 0 := by
    have hFint : Integrable F γ :=
      ((integrable_one_add_norm_pow_stdGaussian m).const_mul C).mono'
        hF1.continuous.aestronglyMeasurable (.of_forall fun w ↦ (hFp w).1)
    have hclm := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hFint
    simp only [EuclideanSpace.coe_proj, hF0, map_zero] at hclm
    exact hclm
  change (∫ w, (F w).ofLp i * (F w).ofLp j ∂γ) =
    cov[⇑(EuclideanSpace.proj (𝕜 := ℝ) i), ⇑(EuclideanSpace.proj (𝕜 := ℝ) j); γ.map F]
  rw [covariance_map
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable)
    hF1.continuous.measurable.aemeasurable]
  change (∫ w, (F w).ofLp i * (F w).ofLp j ∂γ) =
    cov[fun w ↦ (F w).ofLp i, fun w ↦ (F w).ofLp j; γ]
  rw [covariance_eq_sub (hFi2 i) (hFi2 j), hFi_mean i, hFi_mean j, mul_zero, sub_zero]
  rfl


end MehlerStein

end PaperLib.Probability
