module

public import PaperLib.Probability.StochasticAiry.LocalTimeConvergence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Chen's Gaussian Tail Bound for Unit Brownian Self-Intersection Local Time

Establishes Chen's Gaussian tail decay and exponential-square integrability for the unit-time
Brownian self-intersection local time `unitBrownianSelfInter B` (`P_B`-measurable Brownian motion
`B`):

1. Uniform-in-`n` `k`-th moment bounds for mollified `L²(ℝ)` occupation energies via Gaussian
   Fourier representation, Fubini–Tonelli over Brownian increments, upper-triangular Gaussian
   peel-off, simplex Beta integrals, and Stirling-free factorial bounds.
2. Passage to `n → ∞` at `τ = 1` via almost-sure `L²(ℝ)` convergence and Fatou's lemma for
   `unitBrownianSelfInter B`, plus power-series Tonelli and Markov's inequality for the tail.

## Main declarations

* `ProbabilityTheory.integrable_unrefrMollifiedOcc_normSq_pow`,
  `ProbabilityTheory.integral_unrefrMollifiedOcc_normSq_pow_le`: `L^k` integrability and
  uniform-in-`n` `k`-th moment bound for mollified occupation `L²` energies.
* `ProbabilityTheory.integrable_pow_unitBrownianSelfInter`,
  `ProbabilityTheory.integral_unitBrownianSelfInter_pow_le`: `k`-th moment integrability and
  `(8 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ)` bound for `unitBrownianSelfInter B`.
* `ProbabilityTheory.integrable_exp_sq_unitBrownianSelfInter`,
  `ProbabilityTheory.chen_tail_unitBrownianSelfInter`: `Integrable (exp (c * L₀²)) P_B` and
  `P_B.real {ω | r < unitBrownianSelfInter B ω} ≤ C * Real.exp (-c * r ^ 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Gaussian Fourier Representation and Upper-Triangular Peel-Off -/

private lemma complex_integral_gaussian_fourier {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ((2 * Real.pi : ℂ)⁻¹ * ∫ lam : ℝ,
      Complex.exp (Complex.I * (y : ℂ) * lam) * Complex.exp (-(ε : ℂ) * lam ^ 2)) =
      (brownianHeatKernel (2 * ε) y : ℂ) := by
  have hre : 0 < (ε : ℂ).re := by simpa using hε
  rw [fourierIntegral_gaussian hre (y : ℂ)]
  have hsqrt : ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / ε) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hε.le), Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-(y : ℂ) ^ 2 / (4 * (ε : ℂ))) =
      (Real.exp (-y ^ 2 / (4 * ε)) : ℂ) := by push_cast; rfl
  rw [hsqrt, hexp]
  norm_cast
  have h2ε : 0 < 2 * ε := by positivity
  rw [brownianHeatKernel_eq_of_pos h2ε y, show 2 * (2 * ε) = 4 * ε by ring, ← mul_assoc]
  congr 1
  have hsq : ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε)) ^ 2 =
      ((Real.sqrt (2 * Real.pi * (2 * ε)))⁻¹) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le hε.le), inv_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

private lemma prod_brownianHeatKernel_eq_integral {k : ℕ} {ε : ℝ} (hε : 0 < ε) (y : Fin k → ℝ) :
    ((∏ j : Fin k, brownianHeatKernel (2 * ε) (y j) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ ^ k * ∫ lam : Fin k → ℝ,
        (∏ j : Fin k, Complex.exp (-(ε : ℂ) * (lam j : ℂ) ^ 2)) *
          Complex.exp (Complex.I * ∑ j : Fin k, (lam j : ℂ) * (y j : ℂ)) := by
  rw [Complex.ofReal_prod]
  simp_rw [← complex_integral_gaussian_fourier hε]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← integral_fintype_prod_volume_eq_prod (𝕜 := ℂ)
    (fun (j : Fin k) (lam : ℝ) ↦
      Complex.exp (Complex.I * (y j : ℂ) * lam) * Complex.exp (-(ε : ℂ) * (lam : ℂ) ^ 2))]
  refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
  dsimp only; rw [Finset.prod_mul_distrib, mul_comm]; congr 1
  rw [← Complex.exp_sum, Finset.mul_sum]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma integral_exp_neg_half_mul_sq_shift {d s₀ C : ℝ} (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * (s₀ * x + C) ^ 2 * d) =
      Real.sqrt (2 * Real.pi) * (Real.sqrt d)⁻¹ := by
  have heq : (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (s₀ * x + C) ^ 2 * d)) =
      fun x : ℝ ↦ Real.exp (-(d / 2) * (x + s₀ * C) ^ 2) := by
    ext x; congr 1; rcases hs₀ with rfl | rfl <;> ring
  rw [heq, integral_add_right_eq_self (fun x : ℝ ↦ Real.exp (-(d / 2) * x ^ 2)) (s₀ * C),
    integral_gaussian (d / 2), show Real.pi / (d / 2) = (2 * Real.pi) * d⁻¹ by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_inv]

private lemma lintegral_prod_exp_neg_half_sq_upper :
    ∀ {n : ℕ} (δ s : Fin n → ℝ) (c : (j : Fin n) → (Fin n → ℝ) → ℝ),
      (∀ j, 0 < δ j) → (∀ j, s j = 1 ∨ s j = -1) → (∀ j, Continuous (c j)) →
      (∀ j μ ν, (∀ l, j < l → μ l = ν l) → c j μ = c j ν) →
      (∫⁻ μ : Fin n → ℝ, ENNReal.ofReal
        (∏ j : Fin n, Real.exp (-(1 / 2 : ℝ) * (s j * μ j + c j μ) ^ 2 * δ j))) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ n * ∏ j : Fin n, (Real.sqrt (δ j))⁻¹)
  | 0, _, _, _, _, _, _, _ => by rw [Measure.volume_pi_eq_dirac default, lintegral_dirac]; simp
  | n + 1, δ, s, c, hδ, hs, hc_cont, hc_indep => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have he : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    rw [← he.lintegral_comp_emb e.measurableEmbedding]
    let consFun : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ := fun p ↦ Fin.cons p.1 p.2
    have hprod_eq (p : ℝ × (Fin n → ℝ)) : e p = consFun p := by
      ext i; dsimp [e, consFun]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero]
      cases i using Fin.cases <;> rfl
    simp_rw [hprod_eq]
    have hcons : Continuous consFun :=
      continuous_pi (Fin.cases continuous_fst fun k ↦ (continuous_apply k).comp continuous_snd)
    have hm : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal (∏ j : Fin (n + 1),
        Real.exp (-(1 / 2 : ℝ) * (s j * consFun p j + c j (consFun p)) ^ 2 * δ j))) :=
      Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun j _ ↦
        (Real.continuous_exp.comp (((continuous_const.mul (((continuous_const.mul
          ((continuous_apply j).comp hcons)).add ((hc_cont j).comp hcons)).pow 2)).mul
          continuous_const))).measurable)
    rw [lintegral_prod_symm _ hm.aemeasurable]
    let c' : (i : Fin n) → (Fin n → ℝ) → ℝ := fun i μ' ↦ c i.succ (Fin.cons 0 μ')
    have hc'_cont (i : Fin n) : Continuous (c' i) :=
      (hc_cont i.succ).comp (continuous_pi (Fin.cases continuous_const continuous_apply))
    have hc'_indep (i : Fin n) (μ' ν' : Fin n → ℝ) (h : ∀ l, i < l → μ' l = ν' l) :
        c' i μ' = c' i ν' := hc_indep i.succ _ _
      (Fin.cases (fun hl ↦ absurd hl (not_lt.mpr (Fin.zero_le _)))
        fun m hl ↦ h m (Fin.succ_lt_succ_iff.mp hl))
    have hinner (μ' : Fin n → ℝ) :
        (∫⁻ x : ℝ, ENNReal.ofReal (∏ j : Fin (n + 1), Real.exp
          (-(1 / 2 : ℝ) * (s j * consFun (x, μ') j + c j (consFun (x, μ'))) ^ 2 * δ j))) =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * (Real.sqrt (δ 0))⁻¹) *
          ENNReal.ofReal (∏ i : Fin n,
            Real.exp (-(1 / 2 : ℝ) * (s i.succ * μ' i + c' i μ') ^ 2 * δ i.succ)) := by
      have hci (j : Fin (n + 1)) (x : ℝ) : c j (consFun (x, μ')) = c j (Fin.cons 0 μ') :=
        hc_indep j _ _
          (Fin.cases (fun hl ↦ absurd hl (not_lt.mpr (Fin.zero_le _))) fun _ _ ↦ rfl)
      have hrewrite (x : ℝ) : (∏ j : Fin (n + 1), Real.exp
          (-(1 / 2 : ℝ) * (s j * consFun (x, μ') j + c j (consFun (x, μ'))) ^ 2 * δ j)) =
          Real.exp (-(1 / 2 : ℝ) * (s 0 * x + c 0 (Fin.cons 0 μ')) ^ 2 * δ 0) * ∏ i : Fin n,
            Real.exp (-(1 / 2 : ℝ) * (s i.succ * μ' i + c' i μ') ^ 2 * δ i.succ) := by
        rw [Fin.prod_univ_succ]; congr 1
        · rw [show consFun (x, μ') 0 = x from rfl, hci 0 x]
        · exact Finset.prod_congr rfl fun i _ ↦ by
            rw [show consFun (x, μ') i.succ = μ' i from rfl, hci i.succ x]
      simp_rw [hrewrite, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; congr 1
      have hint_x : Integrable (fun x : ℝ ↦
          Real.exp (-(1 / 2 : ℝ) * (s 0 * x + c 0 (Fin.cons 0 μ')) ^ 2 * δ 0)) := by
        rw [show (fun x : ℝ ↦ Real.exp
            (-(1 / 2 : ℝ) * (s 0 * x + c 0 (Fin.cons 0 μ')) ^ 2 * δ 0)) = fun x ↦
            Real.exp (-(δ 0 / 2) * (x + s 0 * c 0 (Fin.cons 0 μ')) ^ 2) by
          ext x; congr 1; rcases hs 0 with h | h <;> rw [h] <;> ring]
        exact (integrable_exp_neg_mul_sq (half_pos (hδ 0))).comp_add_right _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
        integral_exp_neg_half_mul_sq_shift (hs 0)]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod_exp_neg_half_sq_upper (fun i ↦ δ i.succ) (fun i ↦ s i.succ) c'
        (fun i ↦ hδ i.succ) (fun i ↦ hs i.succ) hc'_cont hc'_indep,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [pow_succ', Fin.prod_univ_succ]; ring

/-! ### 2. Simplex Beta-Integral Reduction -/

private def orderedSimplex (m : ℕ) (u : ℝ) : Set (Fin m → ℝ) :=
  {t : Fin m → ℝ | (∀ i, 0 < t i) ∧ StrictMono t ∧ (∀ i, t i < u)}

private lemma measurableSet_orderedSimplex (m : ℕ) (u : ℝ) :
    MeasurableSet (orderedSimplex m u) := by
  rw [show orderedSimplex m u = (⋂ i, {t : Fin m → ℝ | 0 < t i}) ∩
      ((⋂ i, ⋂ j, {t : Fin m → ℝ | i < j → t i < t j}) ∩
        (⋂ i, {t : Fin m → ℝ | t i < u})) by ext t; simp [orderedSimplex, StrictMono]]
  refine (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
    (measurable_pi_apply i)).inter ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter
      fun j ↦ ?_).inter (MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_pi_apply i) measurable_const))
  by_cases hij : i < j
  · simpa [hij] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [hij]

private def simplexIntegrand (m : ℕ) (S : Finset ℕ) (β u : ℝ) (t : Fin (m + 1) → ℝ) : ℝ :=
  (u - t (Fin.last m)) ^ (β - 1) *
    ∏ j : Fin m, if j.1 + 1 ∈ S then (Real.sqrt (t j.succ - t j.castSucc))⁻¹ else 1

private lemma measurable_simplexIntegrand (m : ℕ) (S : Finset ℕ) (β u : ℝ) :
    Measurable (simplexIntegrand m S β u) := by
  refine ((measurable_const.sub (measurable_pi_apply (Fin.last m))).pow_const _).mul
    (Finset.measurable_prod Finset.univ fun j _ ↦ ?_)
  by_cases hj : j.1 + 1 ∈ S
  · simp only [hj, ↓reduceIte]
    exact ((measurable_pi_apply j.succ).sub (measurable_pi_apply j.castSucc)).sqrt.inv
  · simp [hj]

private lemma lintegral_Ioo_rpow_mul_sub_rpow {s β u : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (hu : 0 < u) :
    (∫⁻ x in Set.Ioo 0 u, ENNReal.ofReal (x ^ (s - 1) * (u - x) ^ (β - 1))) =
      ENNReal.ofReal (u ^ (s + β - 1) * (Real.Gamma s * Real.Gamma β / Real.Gamma (s + β))) := by
  have hs_re : 0 < (s : ℂ).re := by simpa using hs
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ
  let gC : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((s : ℂ) - 1) * ((u : ℂ) - x) ^ ((β : ℂ) - 1)
  have hg_scaled : IntervalIntegrable (fun x : ℝ ↦
      ((u⁻¹ * x : ℝ) : ℂ) ^ ((s : ℂ) - 1) * (1 - ((u⁻¹ * x : ℝ) : ℂ)) ^ ((β : ℂ) - 1))
      volume 0 u := by
    simpa [zero_div, one_div, inv_inv] using
      (Complex.betaIntegral_convergent hs_re hβ_re).comp_mul_left (c := u⁻¹)
  have hg_int_Ioo : IntegrableOn gC (Set.Ioo 0 u) volume := by
    have hIoo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).mp hg_scaled
    refine IntegrableOn.congr_fun
      (hIoo.const_mul ((u : ℂ) ^ ((s : ℂ) - 1) * (u : ℂ) ^ ((β : ℂ) - 1)))
      (fun x hx ↦ ?_) measurableSet_Ioo
    have h1 : (u : ℂ) ^ ((s : ℂ) - 1) * ((u⁻¹ * x : ℝ) : ℂ) ^ ((s : ℂ) - 1) =
        (x : ℂ) ^ ((s : ℂ) - 1) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hu.le (mul_nonneg (inv_nonneg.mpr hu.le) hx.1.le)]
      congr 1; norm_cast; field_simp [hu.ne']
    have h2 : (u : ℂ) ^ ((β : ℂ) - 1) * (1 - ((u⁻¹ * x : ℝ) : ℂ)) ^ ((β : ℂ) - 1) =
        ((u : ℂ) - x) ^ ((β : ℂ) - 1) := by
      have hnn : 0 ≤ 1 - u⁻¹ * x :=
        sub_nonneg.mpr (by rw [← div_eq_inv_mul, div_le_one hu]; exact hx.2.le)
      rw [show (1 - ((u⁻¹ * x : ℝ) : ℂ)) = ((1 - u⁻¹ * x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.mul_cpow_ofReal_nonneg hu.le hnn]
      congr 1; push_cast; field_simp [hu.ne']
    dsimp [gC]; rw [← h1, ← h2]; ring
  have hreal_on : Set.EqOn (fun x ↦ (gC x).re) (fun x ↦ x ^ (s - 1) * (u - x) ^ (β - 1))
      (Set.Ioo 0 u) := fun x hx ↦ by
    have hxs : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
      rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hx.1.le]
    have hxβ : ((u : ℂ) - x) ^ ((β : ℂ) - 1) = (((u - x) ^ (β - 1) : ℝ) : ℂ) := by
      rw [show (u : ℂ) - x = ((u - x : ℝ) : ℂ) by push_cast; rfl,
        show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    dsimp [gC]; rw [hxs, hxβ, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_real : IntegrableOn (fun x ↦ x ^ (s - 1) * (u - x) ^ (β - 1)) (Set.Ioo 0 u) volume :=
    IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hg_int_Ioo)
      (fun x hx ↦ by rw [Complex.reCLM_apply]; exact hreal_on hx) measurableSet_Ioo
  have hint_eq : (∫ x in Set.Ioo 0 u, x ^ (s - 1) * (u - x) ^ (β - 1)) =
      u ^ (s + β - 1) * (Real.Gamma s * Real.Gamma β / Real.Gamma (s + β)) := by
    have hbeta := Complex.betaIntegral_scaled (s : ℂ) (β : ℂ) hu
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hs_re hβ_re] at hbeta
    have hcomm : (∫ x in Set.Ioo 0 u, (gC x).re) = (∫ x in Set.Ioo 0 u, gC x).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hg_int_Ioo
    rw [← setIntegral_congr_fun measurableSet_Ioo hreal_on, hcomm,
      show (∫ x in Set.Ioo 0 u, gC x) = ∫ x in (0 : ℝ)..u, gC x by
        rw [intervalIntegral.integral_of_le hu.le]; exact setIntegral_congr_set Ioo_ae_eq_Ioc,
      hbeta, show (u : ℂ) ^ ((s : ℂ) + (β : ℂ) - 1) = ((u ^ (s + β - 1) : ℝ) : ℂ) by
        rw [show (s : ℂ) + (β : ℂ) - 1 = ((s + β - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_cpow hu.le],
      Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      show (s : ℂ) + (β : ℂ) = ((s + β : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    norm_cast
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 u)), 0 ≤ x ^ (s - 1) * (u - x) ^ (β - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_real hnn, hint_eq]

private lemma activeCount_le (S : Finset ℕ) (m : ℕ) :
    (S.filter (fun j ↦ 1 ≤ j ∧ j ≤ m)).card ≤ m :=
  (Finset.card_le_card fun _ hj ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2).trans
    (by simp)

private lemma activeCount_succ (S : Finset ℕ) (m : ℕ) :
    (S.filter (fun j ↦ 1 ≤ j ∧ j ≤ m + 1)).card =
      (S.filter (fun j ↦ 1 ≤ j ∧ j ≤ m)).card + if m + 1 ∈ S then 1 else 0 := by
  by_cases hm : m + 1 ∈ S <;> simp only [hm, ↓reduceIte]
  · rw [← Finset.card_insert_of_notMem (by simp : m + 1 ∉ S.filter _)]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
    · intro ⟨h1, h2, h3⟩; by_cases hj : j = m + 1
      · exact Or.inl hj
      · exact Or.inr ⟨h1, h2, by omega⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨hm, Nat.succ_pos m, le_rfl⟩
      · exact ⟨h1, h2, by omega⟩
  · rw [add_zero]; congr 1; ext j; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by have : j ≠ m + 1 := fun h ↦ hm (h ▸ h1); omega⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩

private lemma lintegral_orderedSimplex_integrand (S : Finset ℕ) :
    ∀ (m : ℕ) {β u : ℝ}, 0 < β → 0 < u →
      (∫⁻ t in orderedSimplex (m + 1) u, ENNReal.ofReal (simplexIntegrand m S β u t)) =
        ENNReal.ofReal
          (Real.pi ^ (((S.filter (fun j ↦ 1 ≤ j ∧ j ≤ m)).card : ℝ) / 2) * Real.Gamma β /
            Real.Gamma ((m : ℝ) + 1 + β -
              ((S.filter (fun j ↦ 1 ≤ j ∧ j ≤ m)).card : ℝ) / 2) *
            u ^ ((m : ℝ) + β - ((S.filter (fun j ↦ 1 ≤ j ∧ j ≤ m)).card : ℝ) / 2))
  | 0, β, u, hβ, hu => by
    let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have he : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
    have he_map (x : ℝ) : e x = fun _ : Fin 1 ↦ x := funext fun _ ↦ rfl
    rw [← lintegral_indicator (measurableSet_orderedSimplex 1 u),
      ← he.lintegral_comp_emb e.measurableEmbedding]
    have hpre : (fun x : ℝ ↦ (orderedSimplex 1 u).indicator
        (fun t ↦ ENNReal.ofReal (simplexIntegrand 0 S β u t)) (e x)) =
        (Set.Ioo 0 u).indicator (fun x : ℝ ↦
          ENNReal.ofReal (x ^ ((1 : ℝ) - 1) * (u - x) ^ (β - 1))) := by
      ext x
      have hmem : e x ∈ orderedSimplex 1 u ↔ x ∈ Set.Ioo 0 u := by
        simp only [orderedSimplex, Set.mem_ofPred_eq, he_map, Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨h.1 0, h.2.2 0⟩,
          fun h ↦ ⟨fun _ ↦ h.1, fun _ _ hab ↦ absurd hab (by omega), fun _ ↦ h.2⟩⟩
      by_cases hx : x ∈ Set.Ioo 0 u
      · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, simplexIntegrand,
          he_map, Finset.univ_eq_empty, Finset.prod_empty, mul_one, sub_self, Real.rpow_zero,
          one_mul]
      · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
    rw [hpre, lintegral_indicator measurableSet_Ioo,
      lintegral_Ioo_rpow_mul_sub_rpow one_pos hβ hu, show S.filter (fun j ↦ 1 ≤ j ∧ j ≤ 0) = ∅ by
        ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; omega]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul,
      Real.Gamma_one, zero_add, sub_zero, add_sub_cancel_left]; congr 1; ring_nf
  | m + 1, β, u, hβ, hu => by
    let k := (S.filter (fun j ↦ 1 ≤ j ∧ j ≤ m)).card
    let k' := (S.filter (fun j ↦ 1 ≤ j ∧ j ≤ m + 1)).card
    let β' : ℝ := if m + 1 ∈ S then 1 / 2 else 1
    have hβ' : 0 < β' := by dsimp [β']; split_ifs <;> norm_num
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).symm
    have he : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).symm
    let F : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞ := (orderedSimplex (m + 1 + 1) u).indicator
      (fun t ↦ ENNReal.ofReal (simplexIntegrand (m + 1) S β u t))
    rw [← lintegral_indicator (measurableSet_orderedSimplex (m + 1 + 1) u),
      ← he.lintegral_comp_emb e.measurableEmbedding]
    have he_last (x : ℝ) (t' : Fin (m + 1) → ℝ) : e (x, t') (Fin.last (m + 1)) = x := by
      dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same]
    have he_cast (x : ℝ) (t' : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
        e (x, t') i.castSucc = t' i := by
      dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        ← Fin.succAbove_last_apply i, Fin.insertNth_apply_succAbove]
    have hmem_iff (x : ℝ) (t' : Fin (m + 1) → ℝ) :
        e (x, t') ∈ orderedSimplex (m + 2) u ↔
          x ∈ Set.Ioo 0 u ∧ t' ∈ orderedSimplex (m + 1) x := by
      simp only [orderedSimplex, Set.mem_ofPred_eq, Set.mem_Ioo]
      refine ⟨fun ⟨hpos, hmono, hlt⟩ ↦ ⟨⟨he_last x t' ▸ hpos _, he_last x t' ▸ hlt _⟩,
          fun i ↦ he_cast x t' i ▸ hpos _, fun i j hij ↦ by
            simpa only [he_cast] using hmono (Fin.castSucc_lt_castSucc_iff.mpr hij),
          fun i ↦ by have h := hmono (Fin.castSucc_lt_last i); rwa [he_cast, he_last] at h⟩,
        fun ⟨⟨hx0, hxu⟩, hpos', hmono', hltx⟩ ↦ ⟨Fin.lastCases (by simpa [he_last] using hx0)
            (fun i ↦ by simpa [he_cast] using hpos' i), fun a b hab ↦ ?_,
          Fin.lastCases (by simpa [he_last] using hxu)
            (fun i ↦ by simpa [he_cast] using (hltx i).trans hxu)⟩⟩
      cases a using Fin.lastCases with
      | last => exact absurd hab (not_lt.mpr (Fin.le_last _))
      | cast i => cases b using Fin.lastCases with
        | last => rw [he_cast, he_last]; exact hltx i
        | cast j => rw [he_cast, he_cast]; exact hmono' (Fin.castSucc_lt_castSucc_iff.mp hab)
    have hint_eq (x : ℝ) (t' : Fin (m + 1) → ℝ) (ht' : t' ∈ orderedSimplex (m + 1) x) :
        simplexIntegrand (m + 1) S β u (e (x, t')) =
          (u - x) ^ (β - 1) * simplexIntegrand m S β' x t' := by
      unfold simplexIntegrand; rw [he_last, Fin.prod_univ_castSucc]
      have hprod_eq : (∏ j : Fin m, if (j.castSucc : Fin (m + 1)).1 + 1 ∈ S then
          (Real.sqrt (e (x, t') j.castSucc.succ - e (x, t') j.castSucc.castSucc))⁻¹ else 1) =
          ∏ j : Fin m, if j.1 + 1 ∈ S then (Real.sqrt (t' j.succ - t' j.castSucc))⁻¹ else 1 :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [show e (x, t') j.castSucc.succ = t' j.succ from he_cast x t' j.succ,
            he_cast x t' j.castSucc]; rfl
      have hlast_eq : (if (Fin.last m : Fin (m + 1)).1 + 1 ∈ S then
          (Real.sqrt (e (x, t') (Fin.last m).succ - e (x, t') (Fin.last m).castSucc))⁻¹ else 1) =
          (x - t' (Fin.last m)) ^ (β' - 1) := by
        rw [show e (x, t') (Fin.last m).succ = x from he_last x t',
          he_cast x t' (Fin.last m), Fin.val_last]
        have hd : 0 < x - t' (Fin.last m) := sub_pos.mpr (ht'.2.2 (Fin.last m))
        dsimp [β']; split_ifs
        · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hd.le,
            Real.sqrt_eq_rpow]
        · rw [sub_self, Real.rpow_zero]
      rw [hprod_eq, hlast_eq]; ring
    have hmF : Measurable F :=
      (measurable_simplexIntegrand (m + 1) S β u).ennreal_ofReal.indicator
        (measurableSet_orderedSimplex (m + 1 + 1) u)
    rw [lintegral_prod (fun p ↦ F (e p)) (hmF.comp e.measurable).aemeasurable]
    have hinner (x : ℝ) : (∫⁻ t' : Fin (m + 1) → ℝ, F (e (x, t'))) =
        if x ∈ Set.Ioo 0 u then ENNReal.ofReal ((u - x) ^ (β - 1)) *
          ∫⁻ t' in orderedSimplex (m + 1) x, ENNReal.ofReal (simplexIntegrand m S β' x t')
        else 0 := by
      by_cases hx : x ∈ Set.Ioo 0 u <;> simp only [hx, ↓reduceIte]
      · have hfun : (fun t' ↦ F (e (x, t'))) = (orderedSimplex (m + 1) x).indicator
            (fun t' ↦ ENNReal.ofReal ((u - x) ^ (β - 1)) *
              ENNReal.ofReal (simplexIntegrand m S β' x t')) := funext fun t' ↦ by
          dsimp only [F]
          by_cases ht' : t' ∈ orderedSimplex (m + 1) x
          · rw [Set.indicator_of_mem ((hmem_iff x t').mpr ⟨hx, ht'⟩), Set.indicator_of_mem ht',
              hint_eq x t' ht', ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)]
          · rw [Set.indicator_of_notMem (mt (hmem_iff x t').mp (not_and.mpr fun _ ↦ ht')),
              Set.indicator_of_notMem ht']
        rw [hfun, lintegral_indicator (measurableSet_orderedSimplex (m + 1) x),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      · rw [show (fun t' ↦ F (e (x, t'))) = fun _ ↦ 0 from funext fun t' ↦ by
          dsimp only [F]; exact Set.indicator_of_notMem
            (mt (hmem_iff x t').mp (not_and.mpr fun h ↦ absurd h hx)) _, lintegral_zero]
    simp_rw [hinner]
    have hk' : k' = k + (if m + 1 ∈ S then 1 else 0) := activeCount_succ S m
    let s : ℝ := (m : ℝ) + 1 + β' - (k : ℝ) / 2
    have hs_pos : 0 < s := by
      have hkm : (k : ℝ) ≤ m := Nat.cast_le.mpr (activeCount_le S m); dsimp [s]; linarith
    have houter : (fun x : ℝ ↦ if x ∈ Set.Ioo 0 u then ENNReal.ofReal ((u - x) ^ (β - 1)) *
          ∫⁻ t' in orderedSimplex (m + 1) x, ENNReal.ofReal (simplexIntegrand m S β' x t')
        else 0) = (Set.Ioo 0 u).indicator (fun x : ℝ ↦
          ENNReal.ofReal (Real.pi ^ ((k' : ℝ) / 2) / Real.Gamma s) *
          ENNReal.ofReal (x ^ (s - 1) * (u - x) ^ (β - 1))) := by
      ext x; by_cases hx : x ∈ Set.Ioo 0 u <;> simp only [hx, ↓reduceIte]
      · rw [Set.indicator_of_mem hx, lintegral_orderedSimplex_integrand S m hβ' hx.1]
        have hconst : Real.pi ^ ((k : ℝ) / 2) * Real.Gamma β' = Real.pi ^ ((k' : ℝ) / 2) := by
          rw [hk']; dsimp [β']; split_ifs
          · rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add Real.pi_pos,
              Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
          · rw [Nat.cast_add, Nat.cast_zero, add_zero, Real.Gamma_one, mul_one]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _),
          ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
            (Real.Gamma_pos_of_pos hs_pos).le)]
        congr 1; dsimp [s]
        rw [show (m : ℝ) + β' - (k : ℝ) / 2 = ((m : ℝ) + 1 + β' - (k : ℝ) / 2) - 1 by ring,
          ← hconst]; ring
      · rw [Set.indicator_of_notMem hx]
    rw [houter, lintegral_indicator measurableSet_Ioo,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_rpow_mul_sub_rpow hs_pos hβ hu,
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
        (Real.Gamma_pos_of_pos hs_pos).le)]
    have hs_eq : s = (m + 1 : ℝ) + 1 - (k' : ℝ) / 2 := by
      dsimp [s, β']; rw [hk']; split_ifs <;> push_cast <;> ring
    congr 1; have hgamma_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
    calc (Real.pi ^ ((k' : ℝ) / 2) / Real.Gamma s) *
          (u ^ (s + β - 1) * (Real.Gamma s * Real.Gamma β / Real.Gamma (s + β)))
        = Real.pi ^ ((k' : ℝ) / 2) * Real.Gamma β / Real.Gamma (s + β) * u ^ (s + β - 1) := by
          field_simp [hgamma_ne]
      _ = _ := by
          change _ = Real.pi ^ ((k' : ℝ) / 2) * Real.Gamma β /
            Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 + β - (k' : ℝ) / 2) *
            u ^ (((m + 1 : ℕ) : ℝ) + β - (k' : ℝ) / 2)
          rw [hs_eq]; push_cast; ring_nf

/-! ### 3. Permutational Simplex Decomposition and `k`-th Moment Bound -/

private def pairLeft (k : ℕ) (j : Fin k) : Fin (2 * k) := ⟨2 * j.1, by omega⟩

private def pairRight (k : ℕ) (j : Fin k) : Fin (2 * k) := ⟨2 * j.1 + 1, by omega⟩

private def evenOddEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun := Sum.elim (pairLeft k) (pairRight k)
  invFun i := if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv s := by
    rcases s with j | j
    · simp [pairLeft, show (2 * j.1) % 2 = 0 by omega]
    · simp only [Sum.elim_inr, pairRight, show (2 * j.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv i := by
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceIte, Sum.elim_inl, pairLeft]; exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceIte, Sum.elim_inr, pairRight]; exact Fin.ext (by dsimp; omega)

private lemma pair_ne {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) (j : Fin k) :
    σ⁻¹ (pairLeft k j) ≠ σ⁻¹ (pairRight k j) := fun h ↦ by
  have hval := congrArg Fin.val (σ⁻¹.injective h); simp [pairLeft, pairRight] at hval

private lemma pair_max_injective {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) :
    Function.Injective (fun j : Fin k ↦ max (σ⁻¹ (pairLeft k j)) (σ⁻¹ (pairRight k j))) :=
  fun j₁ j₂ hmj ↦ by
    dsimp only at hmj
    have hdiv (j : Fin k) :
        (σ (max (σ⁻¹ (pairLeft k j)) (σ⁻¹ (pairRight k j)))).1 / 2 = j.1 := by
      rcases le_total (σ⁻¹ (pairLeft k j)) (σ⁻¹ (pairRight k j)) with h | h
      · rw [max_eq_right h]; simp [pairRight]; omega
      · rw [max_eq_left h]; simp [pairLeft]
    exact Fin.ext ((hdiv j₁).symm.trans (by rw [hmj, hdiv j₂]))

private lemma prod_brownianHeatKernel_norm_le {k : ℕ} {ε : ℝ} (hε : 0 < ε) (v : Fin k → ℝ) :
    ‖∏ j : Fin k, brownianHeatKernel (2 * ε) (v j)‖ ≤
      (Real.sqrt (2 * Real.pi * (2 * ε)))⁻¹ ^ k := by
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ brownianHeatKernel_nonneg _ _)]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ brownianHeatKernel_nonneg _ _) fun j _ ↦
    brownianHeatKernel_le_of_pos (by positivity) (v j)).trans_eq (by simp)

private lemma unrefrMollifiedOcc_normSq_eq_pi {Y : ℝ≥0 → ℝ} (hY : Measurable Y)
    {τ : ℝ} (k n : ℕ) :
    (∫ b : ℝ, unrefrMollifiedOcc Y τ n b ^ 2) ^ k =
      ∫ x : Fin (2 * k) → ℝ in Set.univ.pi (fun _ ↦ Set.Ioc 0 τ),
        ∏ j : Fin k, brownianHeatKernel (2 * localTimeScale n)
          (Y (x (pairLeft k j)).toNNReal - Y (x (pairRight k j)).toNNReal) := by
  let ε := localTimeScale n
  have hε : 0 < ε := localTimeScale_pos n
  let μτ : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  have _ : IsFiniteMeasure μτ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  have hsq : ∫ b : ℝ, unrefrMollifiedOcc Y τ n b ^ 2 =
      ∫ p : ℝ × ℝ,
        brownianHeatKernel (2 * ε) (Y p.1.toNNReal - Y p.2.toNNReal) ∂(μτ.prod μτ) := by
    have hm_ker : Measurable (fun p : ℝ × ℝ ↦
        brownianHeatKernel (2 * ε) (Y p.1.toNNReal - Y p.2.toNNReal)) :=
      measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
        ((hY.comp (measurable_real_toNNReal.comp measurable_fst)).sub
          (hY.comp (measurable_real_toNNReal.comp measurable_snd))))
    have hint_prod := Integrable.of_bound (μ := μτ.prod μτ) hm_ker.aestronglyMeasurable
      (Real.sqrt (2 * Real.pi * (2 * ε)))⁻¹ (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
        exact brownianHeatKernel_le_of_pos (by positivity) _)
    rw [show (fun b : ℝ ↦ unrefrMollifiedOcc Y τ n b ^ 2) = fun b ↦
        unrefrMollifiedOcc Y τ n b * unrefrMollifiedOcc Y τ n b from funext fun _ ↦ sq _,
      integral_unrefrMollifiedOcc_mul_eq hY τ n n,
      show localTimeScale n + localTimeScale n = 2 * ε by dsimp [ε]; ring,
      integral_prod _ hint_prod]
  rw [hsq, ← Fintype.card_fin k, ← integral_fintype_prod_eq_pow (μ := μτ.prod μτ),
    Fintype.card_fin]
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * k) ↦ ℝ) (evenOddEquiv k)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k ↦ ℝ)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)).symm)
  have he : MeasurePreserving e (Measure.pi fun _ ↦ μτ) (Measure.pi fun _ ↦ μτ.prod μτ) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k) (fun _ ↦ μτ) (fun _ ↦ μτ)).symm.comp
      ((measurePreserving_sumPiEquivProdPi (fun _ ↦ μτ)).comp
        (measurePreserving_piCongrLeft (fun _ ↦ μτ) (evenOddEquiv k)).symm)
  rw [← he.integral_comp', show (Measure.pi fun _ : Fin (2 * k) ↦ μτ) =
      (volume : Measure (Fin (2 * k) → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 τ) by
    rw [MeasureTheory.volume_pi, ← Measure.restrict_pi_pi]]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
  have hej : e x j = (x (pairLeft k j), x (pairRight k j)) := by
    dsimp [e]; simp only [MeasurableEquiv.coe_trans, Function.comp_apply]
    change (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ ℝ) (fun _ ↦ ℝ)).symm
      ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k ↦ ℝ))
        ((Equiv.piCongrLeft (fun _ : Fin (2 * k) ↦ ℝ) (evenOddEquiv k)).symm x)) j = _
    rw [Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.sumPiEquivProdPi_apply]; dsimp only
    rw [Equiv.piCongrLeft_symm_apply, Equiv.piCongrLeft_symm_apply]; rfl
  rw [hej]

private lemma unrefrMollifiedOcc_normSq_measurable_and_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {B : ℝ≥0 → Ω_B → ℝ}
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    Measurable (fun ω ↦
        ∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b ^ 2) ∧
      ∀ ω, 0 ≤ (∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b ^ 2) ∧
        (∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b ^ 2) ≤
          τ ^ 2 * (Real.sqrt (4 * Real.pi * localTimeScale n))⁻¹ := by
  let B' := reflectedContMod B; let ε := localTimeScale n
  have hε : 0 < ε := localTimeScale_pos n
  let μτ : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  have _ : IsFiniteMeasure μτ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  have hm_B' : Measurable (Function.uncurry B') := measurable_uncurry_reflectedContMod hB_meas
  have hjoint : Measurable (fun q : (Ω_B × ℝ) × ℝ ↦
      brownianHeatKernel (2 * ε) (B' q.1.2.toNNReal q.1.1 - B' q.2.toNNReal q.1.1)) :=
    measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
      ((hm_B'.comp ((measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_fst))).sub
        (hm_B'.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
          (measurable_fst.comp measurable_fst)))))
  have heq (ω : Ω_B) : (∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ B' s ω) τ n b ^ 2) =
      ∫ s in Set.Ioc 0 τ, ∫ u in Set.Ioc 0 τ,
        brownianHeatKernel (2 * ε) (B' s.toNNReal ω - B' u.toNNReal ω) := by
    rw [show (fun b ↦ unrefrMollifiedOcc (fun s ↦ B' s ω) τ n b ^ 2) = fun b ↦
        unrefrMollifiedOcc (fun s ↦ B' s ω) τ n b * unrefrMollifiedOcc (fun s ↦ B' s ω) τ n b
        from funext fun _ ↦ sq _,
      integral_unrefrMollifiedOcc_mul_eq (continuous_reflectedContMod B ω).measurable τ n n,
      show localTimeScale n + localTimeScale n = 2 * ε by dsimp [ε]; ring]
  refine ⟨by rw [show (fun ω ↦ ∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ B' s ω) τ n b ^ 2) = _
      from funext heq]; exact (((hjoint.stronglyMeasurable.integral_prod_right'
      (ν := μτ)).measurable.stronglyMeasurable).integral_prod_right' (ν := μτ)).measurable,
    fun ω ↦ ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩⟩
  rw [heq ω]
  have hjoint_ω : Measurable (fun p : ℝ × ℝ ↦
      brownianHeatKernel (2 * ε) (B' p.1.toNNReal ω - B' p.2.toNNReal ω)) :=
    hjoint.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hker_bd (x : ℝ) : brownianHeatKernel (2 * ε) x ≤ (Real.sqrt (4 * Real.pi * ε))⁻¹ := by
    rw [show 4 * Real.pi * ε = 2 * Real.pi * (2 * ε) by ring]
    exact brownianHeatKernel_le_of_pos (by positivity) _
  have hvol : volume.real (Set.Ioc 0 τ) = τ := by
    rw [Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hτ.le]
  have hinner_bd (s : ℝ) :
      (∫ u in Set.Ioc 0 τ, brownianHeatKernel (2 * ε) (B' s.toNNReal ω - B' u.toNNReal ω)) ≤
        τ * (Real.sqrt (4 * Real.pi * ε))⁻¹ :=
    (integral_mono (Integrable.of_bound (hjoint_ω.comp (measurable_const.prodMk
        measurable_id)).aestronglyMeasurable (Real.sqrt (4 * Real.pi * ε))⁻¹
      (Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]; exact hker_bd _))
      (integrable_const _) fun _ ↦ hker_bd _).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, hvol])
  refine (integral_mono (Integrable.of_bound ((hjoint_ω.stronglyMeasurable.integral_prod_right'
      (ν := μτ)).measurable.aestronglyMeasurable) (τ * (Real.sqrt (4 * Real.pi * ε))⁻¹)
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ brownianHeatKernel_nonneg _ _)]
      exact hinner_bd s)) (integrable_const _) hinner_bd).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, hvol]; ring

private def permSimplex (N : ℕ) (τ : ℝ) (σ : Equiv.Perm (Fin N)) : Set (Fin N → ℝ) :=
  {x : Fin N → ℝ | (∀ i, x i ∈ Set.Ioo 0 τ) ∧ StrictMono (x ∘ ⇑σ)}

private lemma measurableSet_permSimplex (N : ℕ) (τ : ℝ) (σ : Equiv.Perm (Fin N)) :
    MeasurableSet (permSimplex N τ σ) := by
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ).symm
  have heq : permSimplex N τ σ = e ⁻¹' orderedSimplex N τ := by
    ext x; have hcomp : e x = x ∘ ⇑σ := funext fun i ↦ Equiv.piCongrLeft_symm_apply _ σ x i
    simp only [permSimplex, orderedSimplex, Set.mem_preimage, Set.mem_ofPred_eq, hcomp]
    have hinv (i : Fin N) : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
    refine ⟨fun ⟨hm, hs⟩ ↦ ⟨fun i ↦ (hm (σ i)).1, hs, fun i ↦ (hm (σ i)).2⟩,
      fun ⟨hp, hs, hl⟩ ↦ ⟨fun i ↦ ?_, hs⟩⟩
    have hp' := hp (σ⁻¹ i); have hl' := hl (σ⁻¹ i)
    dsimp only [Function.comp_apply] at hp' hl'; rw [hinv] at hp' hl'; exact ⟨hp', hl'⟩
  rw [heq]; exact (measurableSet_orderedSimplex N τ).preimage e.measurable

private lemma permSimplex_pairwiseDisjoint (N : ℕ) (τ : ℝ) :
    (Set.univ : Set (Equiv.Perm (Fin N))).PairwiseDisjoint (permSimplex N τ) := by
  intro σ₁ _ σ₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]
  intro x hx₁ hx₂; apply hne
  have hx_inj : Function.Injective x := fun a b hab ↦ by
    obtain ⟨a', rfl⟩ := σ₁.surjective a; obtain ⟨b', rfl⟩ := σ₁.surjective b
    exact congrArg σ₁ (hx₁.2.injective hab)
  exact Equiv.ext fun i ↦
    hx_inj (congrFun (Tuple.unique_monotone hx₁.2.monotone hx₂.2.monotone) i)

private lemma volume_box_sdiff_permSimplex_eq_zero (N : ℕ) (τ : ℝ) :
    (volume : Measure (Fin N → ℝ))
      (Set.univ.pi (fun _ ↦ Set.Ioc 0 τ) \
        ⋃ σ : Equiv.Perm (Fin N), permSimplex N τ σ) = 0 := by
  let badEq : Set (Fin N → ℝ) :=
    ⋃ p : Fin N, ⋃ q : Fin N, ⋃ (_ : p ≠ q), {x : Fin N → ℝ | x p = x q}
  let badTop : Set (Fin N → ℝ) := ⋃ i : Fin N, Function.eval i ⁻¹' {τ}
  have hsub : Set.univ.pi (fun _ ↦ Set.Ioc 0 τ) \
      ⋃ σ : Equiv.Perm (Fin N), permSimplex N τ σ ⊆ badTop ∪ badEq := by
    intro x ⟨hx_box, hx_not⟩
    by_cases htop : x ∈ badTop
    · exact Or.inl htop
    · right; by_contra hnot_eq; apply hx_not
      refine Set.mem_iUnion.mpr ⟨Tuple.sort x, fun i ↦ ⟨(hx_box i trivial).1,
          lt_of_le_of_ne (hx_box i trivial).2 fun heq ↦ htop (Set.mem_iUnion.mpr ⟨i, heq⟩)⟩,
        (Tuple.monotone_sort x).strictMono_of_injective ((show Function.Injective x from
          fun p q hpq ↦ by_contra fun hne ↦ hnot_eq (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
            ⟨q, Set.mem_iUnion.mpr ⟨hne, hpq⟩⟩⟩)).comp (Tuple.sort x).injective)⟩
  have hbadTop : (volume : Measure (Fin N → ℝ)) badTop = 0 := measure_iUnion_null fun _ ↦
    Measure.pi_eval_preimage_null (fun _ ↦ volume) Real.volume_singleton
  have hbadEq : (volume : Measure (Fin N → ℝ)) badEq = 0 := by
    refine measure_iUnion_null fun p ↦ measure_iUnion_null fun q ↦
      measure_iUnion_null fun hpq ↦ ?_
    let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x p - x q, map_add' := fun _ _ ↦ by dsimp; ring,
        map_smul' := fun _ _ ↦ by dsimp; ring }
    have hker_ne : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
      have hmem : Pi.single p (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem; dsimp [L] at hmem
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm, sub_zero] at hmem
      exact one_ne_zero hmem
    rw [show {x : Fin N → ℝ | x p = x q} = (LinearMap.ker L : Set (Fin N → ℝ)) by
      ext x; simp [L, sub_eq_zero]]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne
  exact measure_mono_null hsub (measure_union_null hbadTop hbadEq)

private lemma telescoping_brownian_increments {Ω_B : Type*}
    {B : ℝ≥0 → Ω_B → ℝ} (hB0 : ∀ ω, B 0 ω = 0) {N : ℕ}
    (s : Fin (N + 1) → ℝ≥0) (hs0 : s 0 = 0) (u : Fin N) (ω : Ω_B) :
    (∑ m : Fin N, if m ≤ u then B (s m.succ) ω - B (s m.castSucc) ω else 0) =
      B (s u.succ) ω := by
  let f : ℕ → ℝ := fun i ↦ if hi : i ≤ N then B (s ⟨i, Nat.lt_succ_of_le hi⟩) ω else 0
  have hf (m : Fin N) : (if m ≤ u then B (s m.succ) ω - B (s m.castSucc) ω else 0) =
      if m.1 ≤ u.1 then f (m.1 + 1) - f m.1 else 0 := by
    simp only [f, Fin.le_def, Nat.succ_le_of_lt m.isLt, ↓reduceDIte, Nat.le_of_lt m.isLt]; rfl
  rw [Finset.sum_congr rfl fun m _ ↦ hf m,
    Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ u.1 then f (i + 1) - f i else 0),
    ← Finset.sum_filter, show (Finset.range N).filter (· ≤ u.1) = Finset.range (u.1 + 1) by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; have := u.isLt; omega,
    Finset.sum_range_sub]
  have h0 : f 0 = 0 := by
    simp [f, show (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 from rfl, hs0, hB0]
  have hu : f (u.1 + 1) = B (s u.succ) ω := by simp [f, u.isLt]; rfl
  rw [h0, hu, sub_zero]

private lemma expectation_prod_heatKernel_at_ordered
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {k : ℕ} (hk : 0 < k) {ε τ : ℝ} (hε : 0 < ε)
    (σ : Equiv.Perm (Fin (2 * k))) {t : Fin (2 * k) → ℝ}
    (ht : t ∈ orderedSimplex (2 * k) τ) :
    let B' := reflectedContMod B
    let p : Fin k → Fin (2 * k) := fun j ↦ σ⁻¹ (pairLeft k j)
    let q : Fin k → Fin (2 * k) := fun j ↦ σ⁻¹ (pairRight k j)
    let S : Finset ℕ := Finset.univ.image (fun j : Fin k ↦ (max (p j) (q j)).1)
    (∫ ω, ∏ j : Fin k, brownianHeatKernel (2 * ε)
        (B' (t (p j)).toNNReal ω - B' (t (q j)).toNNReal ω) ∂P_B) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ ^ k *
        simplexIntegrand (2 * k - 1) S 1 τ
          (fun i : Fin (2 * k - 1 + 1) ↦ t ⟨i.1, by omega⟩) := by
  intro B' p q S
  have hB' : IsBrownianReal B' P_B := hB.reflectedContMod
  have _ : IsProbabilityMeasure P_B :=
    (hB'.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hpq_ne : ∀ j, p j ≠ q j := pair_ne σ
  let a : Fin k → Fin (2 * k) := fun j ↦ min (p j) (q j)
  let b : Fin k → Fin (2 * k) := fun j ↦ max (p j) (q j)
  let sgn : Fin k → ℝ := fun j ↦ if q j < p j then 1 else -1
  have hab (j : Fin k) : a j < b j := min_lt_max.mpr (hpq_ne j)
  have hsgn (j : Fin k) : sgn j = 1 ∨ sgn j = -1 := by
    dsimp [sgn]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  let τp : Equiv.Perm (Fin k) := Tuple.sort b
  let r : Fin k → Fin (2 * k) := b ∘ ⇑τp
  have hr_strict : StrictMono r :=
    (Tuple.monotone_sort b).strictMono_of_injective ((pair_max_injective σ).comp τp.injective)
  have hr_pos (j : Fin k) : 0 < (r j).1 := lt_of_le_of_lt (Nat.zero_le _) (hab (τp j))
  let s : Fin (2 * k + 1) → ℝ≥0 := Fin.cons 0 (fun m : Fin (2 * k) ↦ (t m).toNNReal)
  have hs_mono : Monotone s := fun i j hij ↦ by
    cases i using Fin.cases with
    | zero => exact bot_le
    | succ _ =>
      cases j using Fin.cases with
      | zero => exact absurd hij (not_le.mpr (Fin.succ_pos _))
      | succ _ => exact Real.toNNReal_le_toNNReal (ht.2.1.monotone (Fin.succ_le_succ_iff.mp hij))
  have hs_diff (m : Fin (2 * k)) : 0 ≤ (s m.succ : ℝ) - (s m.castSucc : ℝ) :=
    sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hs_mono m.castSucc_le_succ))
  let Δ : Fin (2 * k) → Ω_B → ℝ := fun m ω ↦ B' (s m.succ) ω - B' (s m.castSucc) ω
  have hΔ_indep : iIndepFun Δ P_B := hB'.toIsPreBrownianReal.hasIndepIncrements (2 * k) s hs_mono
  let α : (Fin k → ℝ) → Fin (2 * k) → ℝ := fun lam m ↦
    ∑ j : Fin k, (if a j < m ∧ m ≤ b j then sgn j else 0) * lam j
  have hsum_ω (lam : Fin k → ℝ) (ω : Ω_B) :
      (∑ j : Fin k, (lam j : ℂ) *
        ((B' (t (p j)).toNNReal ω - B' (t (q j)).toNNReal ω : ℝ) : ℂ)) =
        ∑ m : Fin (2 * k), (α lam m : ℂ) * (Δ m ω : ℂ) := by
    have hpart (u v : Fin (2 * k)) (huv : u < v) :
        B' (t v).toNNReal ω - B' (t u).toNNReal ω =
          ∑ m : Fin (2 * k), if u < m ∧ m ≤ v then Δ m ω else 0 := by
      have hu := telescoping_brownian_increments (reflectedContMod_zero B) s rfl u ω
      have hv := telescoping_brownian_increments (reflectedContMod_zero B) s rfl v ω
      change _ = B' (t u).toNNReal ω at hu; change _ = B' (t v).toNNReal ω at hv
      rw [← hv, ← hu, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [B', Δ]
      by_cases h1 : m ≤ u
      · simp [h1, h1.trans huv.le, not_lt.mpr h1]
      · by_cases h2 : m ≤ v <;> simp [h1, h2, lt_of_not_ge h1]
    have hdiff_j (j : Fin k) : B' (t (p j)).toNNReal ω - B' (t (q j)).toNNReal ω =
        sgn j * ∑ m : Fin (2 * k), if a j < m ∧ m ≤ b j then Δ m ω else 0 := by
      rcases lt_or_gt_of_ne (hpq_ne j) with hlt | hgt
      · simp only [sgn, not_lt.mpr hlt.le, ↓reduceIte, a, b, min_eq_left hlt.le,
          max_eq_right hlt.le, ← hpart _ _ hlt]; ring
      · simp only [sgn, hgt, ↓reduceIte, a, b, min_eq_right hgt.le,
          max_eq_left hgt.le, ← hpart _ _ hgt, one_mul]
    norm_cast; simp_rw [hdiff_j]
    rw [show (∑ j : Fin k, lam j * (sgn j *
        ∑ m : Fin (2 * k), if a j < m ∧ m ≤ b j then Δ m ω else 0)) =
        ∑ j : Fin k, ∑ m : Fin (2 * k),
          ((if a j < m ∧ m ≤ b j then sgn j else 0) * lam j) * Δ m ω from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp [α]; rw [Finset.sum_mul]
  let y_fn : Ω_B → Fin k → ℝ := fun ω j ↦ B' (t (p j)).toNNReal ω - B' (t (q j)).toNNReal ω
  let F_re : Ω_B → ℝ := fun ω ↦ ∏ j : Fin k, brownianHeatKernel (2 * ε) (y_fn ω j)
  have hF_int : Integrable F_re P_B := Integrable.of_bound (Measurable.aestronglyMeasurable
    (Finset.measurable_prod Finset.univ fun j _ ↦ measurable_uncurry_brownianHeatKernel.comp
      (measurable_const.prodMk ((measurable_reflectedContMod hB_meas _).sub
        (measurable_reflectedContMod hB_meas _)))))
    ((Real.sqrt (2 * Real.pi * (2 * ε)))⁻¹ ^ k)
    (Eventually.of_forall fun ω ↦ prod_brownianHeatKernel_norm_le hε (y_fn ω))
  let G : Ω_B → (Fin k → ℝ) → ℂ := fun ω lam ↦
    (∏ j : Fin k, Complex.exp (-(ε : ℂ) * (lam j : ℂ) ^ 2)) *
      Complex.exp (Complex.I * ∑ j : Fin k, (lam j : ℂ) * (y_fn ω j : ℂ))
  have hlam_int : Integrable (fun lam : Fin k → ℝ ↦ ∏ j : Fin k, Real.exp (-ε * lam j ^ 2))
      volume := Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hε
  have hG_int : Integrable (Function.uncurry G) (P_B.prod volume) := by
    have hm_G : Measurable (Function.uncurry G) :=
      (Finset.measurable_prod Finset.univ fun j _ ↦ Complex.measurable_exp.comp
        (measurable_const.mul ((Complex.measurable_ofReal.comp
          ((measurable_pi_apply j).comp measurable_snd)).pow_const 2))).mul
        (Complex.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          (Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd)).mul
            (Complex.measurable_ofReal.comp (((measurable_reflectedContMod hB_meas _).sub
              (measurable_reflectedContMod hB_meas _)).comp measurable_fst)))))
    refine (hlam_int.comp_snd P_B).mono' hm_G.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    dsimp [Function.uncurry, G]
    have hnorm1 :
        ‖Complex.exp (Complex.I * ∑ j : Fin k, (q.2 j : ℂ) * (y_fn q.1 j : ℂ))‖ = 1 := by
      rw [show Complex.I * ∑ j : Fin k, (q.2 j : ℂ) * (y_fn q.1 j : ℂ) =
          ((∑ j : Fin k, q.2 j * y_fn q.1 j : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm1, mul_one, Complex.norm_prod]; simp_rw [Complex.norm_exp]
    exact le_of_eq (Finset.prod_congr rfl fun j _ ↦ congrArg Real.exp (by norm_cast))
  let H : (Fin k → ℝ) → ℝ := fun lam ↦
    (∏ j : Fin k, Real.exp (-ε * lam j ^ 2)) * ∏ m : Fin (2 * k),
      Real.exp (-(1 / 2 : ℝ) * (α lam m) ^ 2 * ((s m.succ : ℝ) - (s m.castSucc : ℝ)))
  have hH_int : Integrable H volume := by
    have hm_H : Measurable H :=
      (Finset.measurable_prod Finset.univ fun j _ ↦ (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_apply j).pow 2))).measurable).mul
        (Finset.measurable_prod Finset.univ fun m _ ↦
          (Real.continuous_exp.comp ((continuous_const.mul ((show Continuous
            (fun lam : Fin k → ℝ ↦ α lam m) by dsimp [α]; fun_prop).pow 2)).mul
            continuous_const)).measurable)
    refine hlam_int.mono' hm_H.aestronglyMeasurable (Eventually.of_forall fun lam ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun m _ ↦
        Real.exp_le_one_iff.mpr (by have := hs_diff m; nlinarith [sq_nonneg (α lam m)]))
  have hF_eq_H : (∫ ω, F_re ω ∂P_B) = (2 * Real.pi)⁻¹ ^ k * ∫ lam : Fin k → ℝ, H lam := by
    have hpi_law : HasLaw (fun ω m ↦ Δ m ω)
        (Measure.pi fun m ↦ gaussianReal 0 (nndist (s m.succ : ℝ) (s m.castSucc : ℝ))) P_B :=
      hΔ_indep.hasLaw_pi fun m ↦ hB'.toIsPreBrownianReal.hasLaw_sub (s m.succ) (s m.castSucc)
    have hc_eq : ((∫ ω, F_re ω ∂P_B : ℝ) : ℂ) =
        ((2 * Real.pi : ℂ)⁻¹ ^ k) * ∫ lam : Fin k → ℝ, (H lam : ℂ) := by
      calc ((∫ ω, F_re ω ∂P_B : ℝ) : ℂ)
          = ∫ ω, (F_re ω : ℂ) ∂P_B := (Complex.ofRealCLM.integral_comp_comm hF_int).symm
        _ = ∫ ω, (2 * Real.pi : ℂ)⁻¹ ^ k * (∫ lam : Fin k → ℝ, G ω lam) ∂P_B :=
            integral_congr_ae (Eventually.of_forall fun ω ↦
              prod_brownianHeatKernel_eq_integral hε (y_fn ω))
        _ = (2 * Real.pi : ℂ)⁻¹ ^ k * ∫ lam : Fin k → ℝ, ∫ ω, G ω lam ∂P_B := by
            rw [integral_const_mul, integral_integral_swap hG_int]
        _ = (2 * Real.pi : ℂ)⁻¹ ^ k * ∫ lam : Fin k → ℝ, (H lam : ℂ) := by
            congr 1; refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
            simp_rw [show ∀ ω, G ω lam =
                (∏ j : Fin k, Complex.exp (-(ε : ℂ) * (lam j : ℂ) ^ 2)) *
                  ∏ m : Fin (2 * k), Complex.exp (Complex.I * (α lam m : ℂ) * (Δ m ω : ℂ)) from
                fun ω ↦ by
                  dsimp [G]; congr 1; rw [hsum_ω lam ω, Finset.mul_sum, Complex.exp_sum]
                  exact Finset.prod_congr rfl fun m _ ↦ congrArg Complex.exp (by ring)]
            have hm_z : AEStronglyMeasurable (fun z : Fin (2 * k) → ℝ ↦
                ∏ m : Fin (2 * k), Complex.exp (Complex.I * (α lam m : ℂ) * (z m : ℂ)))
                (Measure.pi fun m ↦
                  gaussianReal 0 (nndist (s m.succ : ℝ) (s m.castSucc : ℝ))) :=
              (Finset.measurable_prod Finset.univ fun m _ ↦ Complex.measurable_exp.comp
                (measurable_const.mul
                  (Complex.measurable_ofReal.comp (measurable_pi_apply m)))).aestronglyMeasurable
            have hpi_eq := hpi_law.integral_comp hm_z
            dsimp only [Function.comp_def] at hpi_eq
            rw [integral_const_mul, hpi_eq, integral_fintype_prod_eq_prod (𝕜 := ℂ)
              (fun m (x : ℝ) ↦ Complex.exp (Complex.I * (α lam m : ℂ) * (x : ℂ)))]
            have hchar (m : Fin (2 * k)) :
                (∫ x : ℝ, Complex.exp (Complex.I * (α lam m : ℂ) * (x : ℂ))
                  ∂gaussianReal 0 (nndist (s m.succ : ℝ) (s m.castSucc : ℝ))) =
                  (Real.exp (-(1 / 2 : ℝ) * (α lam m) ^ 2 *
                    ((s m.succ : ℝ) - (s m.castSucc : ℝ))) : ℂ) := by
              have hch : (∫ x : ℝ, Complex.exp (Complex.I * (α lam m : ℂ) * (x : ℂ))
                  ∂gaussianReal 0 (nndist (s m.succ : ℝ) (s m.castSucc : ℝ))) =
                  charFun (gaussianReal 0 (nndist (s m.succ : ℝ) (s m.castSucc : ℝ)))
                    (α lam m) := by
                rw [charFun_apply_real]
                exact integral_congr_ae
                  (Eventually.of_forall fun x ↦ congrArg Complex.exp (by ring))
              rw [hch, charFun_gaussianReal, show (nndist (s m.succ : ℝ) (s m.castSucc : ℝ) : ℝ) =
                  (s m.succ : ℝ) - (s m.castSucc : ℝ) by
                  rw [_root_.coe_nndist, Real.dist_eq, abs_of_nonneg (hs_diff m)]]
              push_cast; congr 1; ring
            simp_rw [hchar, ← Complex.ofReal_prod]
            rw [show (∏ j : Fin k, Complex.exp (-(ε : ℂ) * (lam j : ℂ) ^ 2)) =
                ((∏ j : Fin k, Real.exp (-ε * lam j ^ 2) : ℝ) : ℂ) by
              rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl,
              ← Complex.ofReal_mul]
    have hre := congrArg Complex.re hc_eq
    have hcomm : (∫ lam : Fin k → ℝ, (H lam : ℂ)) = ↑(∫ lam : Fin k → ℝ, H lam) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hH_int
    rw [Complex.ofReal_re, show ((2 * Real.pi : ℂ)⁻¹ ^ k) = (((2 * Real.pi)⁻¹ ^ k : ℝ) : ℂ) by
        push_cast; rfl, Complex.re_ofReal_mul, hcomm, Complex.ofReal_re] at hre
    exact hre
  rw [hF_eq_H]
  have hH_nn : ∀ᵐ lam ∂volume, 0 ≤ H lam := Eventually.of_forall fun lam ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  rw [show ∫ lam : Fin k → ℝ, H lam = (∫⁻ lam : Fin k → ℝ, ENNReal.ofReal (H lam)).toReal by
    rw [← ofReal_integral_eq_lintegral_ofReal hH_int hH_nn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hH_nn)]]
  let δ' : Fin k → ℝ := fun j ↦ (s (r j).succ : ℝ) - (s (r j).castSucc : ℝ)
  let s' : Fin k → ℝ := fun j ↦ sgn (τp j)
  let c' : (j : Fin k) → (Fin k → ℝ) → ℝ := fun j μ ↦
    ∑ l : Fin k, (if j < l ∧ a (τp l) < r j ∧ r j ≤ b (τp l) then sgn (τp l) else 0) * μ l
  have hδ_eq (j : Fin k) : δ' j = t (r j) - t ⟨(r j).1 - 1, by omega⟩ := by
    let rprev : Fin (2 * k) := ⟨(r j).1 - 1, by omega⟩
    have hidx : (r j).castSucc = rprev.succ := Fin.ext (by simp [rprev]; have := hr_pos j; omega)
    dsimp [δ']; rw [show s (r j).succ = (t (r j)).toNNReal from rfl, hidx,
      show s rprev.succ = (t rprev).toNNReal from rfl,
      Real.coe_toNNReal _ (ht.1 (r j)).le, Real.coe_toNNReal _ (ht.1 rprev).le]
  have hδ'_pos (j : Fin k) : 0 < δ' j := by
    rw [hδ_eq j]
    exact sub_pos.mpr (ht.2.1 (Fin.mk_lt_mk.mpr (Nat.sub_lt (hr_pos j) zero_lt_one)))
  have hc'_cont (j : Fin k) : Continuous (c' j) := by dsimp [c']; fun_prop
  have hc'_indep (j : Fin k) (μ ν : Fin k → ℝ) (h : ∀ l, j < l → μ l = ν l) :
      c' j μ = c' j ν := Finset.sum_congr rfl fun l _ ↦ by split_ifs with hl <;> simp [hl, h]
  let e_τp := (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) τp).symm
  have he_τp : MeasurePreserving e_τp volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) τp).symm
  have hlint_le : (∫⁻ lam : Fin k → ℝ, ENNReal.ofReal (H lam)) ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ k * ∏ j : Fin k, (Real.sqrt (δ' j))⁻¹) := by
    calc (∫⁻ lam : Fin k → ℝ, ENNReal.ofReal (H lam))
        ≤ ∫⁻ lam : Fin k → ℝ, ENNReal.ofReal
            (∏ j : Fin k, Real.exp (-(1 / 2 : ℝ) * (α lam (r j)) ^ 2 * δ' j)) := by
          refine lintegral_mono fun lam ↦ ENNReal.ofReal_le_ofReal ?_
          have hgauss_le : ∏ j : Fin k, Real.exp (-ε * lam j ^ 2) ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (lam j), hε])
          have hsub_prod : (∏ m : Fin (2 * k), Real.exp
              (-(1 / 2 : ℝ) * (α lam m) ^ 2 * ((s m.succ : ℝ) - (s m.castSucc : ℝ)))) ≤
              ∏ j : Fin k, Real.exp (-(1 / 2 : ℝ) * (α lam (r j)) ^ 2 * δ' j) := by
            rw [← Finset.prod_image (f := fun m ↦ Real.exp
              (-(1 / 2 : ℝ) * (α lam m) ^ 2 * ((s m.succ : ℝ) - (s m.castSucc : ℝ))))
              (fun _ _ _ _ h ↦ hr_strict.injective h),
              ← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image r))]
            exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              (Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun m _ ↦
                Real.exp_le_one_iff.mpr (by have := hs_diff m; nlinarith [sq_nonneg (α lam m)]))
          exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
            hgauss_le).trans hsub_prod
      _ = ∫⁻ μ : Fin k → ℝ, ENNReal.ofReal
            (∏ j : Fin k, Real.exp (-(1 / 2 : ℝ) * (s' j * μ j + c' j μ) ^ 2 * δ' j)) := by
          conv_rhs => rw [← he_τp.lintegral_comp_emb e_τp.measurableEmbedding]
          refine lintegral_congr fun lam ↦
            congrArg ENNReal.ofReal (Finset.prod_congr rfl fun j _ ↦ ?_)
          have hα_eq : α lam (r j) = s' j * (e_τp lam) j + c' j (e_τp lam) := by
            have he_app (l : Fin k) : e_τp lam l = lam (τp l) :=
              Equiv.piCongrLeft_symm_apply _ τp lam l
            dsimp [α, s', c']
            rw [← Equiv.sum_comp τp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            have hself : a (τp j) < r j ∧ r j ≤ b (τp j) := ⟨hab (τp j), le_rfl⟩
            simp only [hself, he_app j]; congr 1
            conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hne : l ≠ j := Finset.ne_of_mem_erase hl
            rw [he_app l]; by_cases hjl : j < l
            · simp [hjl]
            · have hnot : ¬ (r j ≤ b (τp l)) :=
                not_le.mpr (hr_strict (lt_of_le_of_ne (not_lt.mp hjl) hne))
              simp [hjl, hnot]
          rw [hα_eq]
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ k * ∏ j : Fin k, (Real.sqrt (δ' j))⁻¹) :=
          lintegral_prod_exp_neg_half_sq_upper δ' s' c' hδ'_pos (fun j ↦ hsgn (τp j))
            hc'_cont hc'_indep
  have hreal_le : (∫⁻ lam : Fin k → ℝ, ENNReal.ofReal (H lam)).toReal ≤
      (Real.sqrt (2 * Real.pi)) ^ k * ∏ j : Fin k, (Real.sqrt (δ' j))⁻¹ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hconst_prod : (2 * Real.pi)⁻¹ ^ k * (Real.sqrt (2 * Real.pi)) ^ k =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ k := by
    rw [← mul_pow]; congr 1
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    rw [mul_pow, inv_pow, inv_pow, hsq]; field_simp
  have hsimp_prod : (∏ j : Fin k, (Real.sqrt (δ' j))⁻¹) =
      simplexIntegrand (2 * k - 1) S 1 τ (fun i : Fin (2 * k - 1 + 1) ↦ t ⟨i.1, by omega⟩) := by
    unfold simplexIntegrand; rw [sub_self, Real.rpow_zero, one_mul, ← Finset.prod_filter]
    simp_rw [hδ_eq]
    refine Finset.prod_bij (fun j _ ↦ (⟨(r j).1 - 1, by have := hr_pos j; omega⟩ :
        Fin (2 * k - 1))) ?_ ?_ ?_ ?_
    · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      refine Finset.mem_image.mpr ⟨τp j, Finset.mem_univ _, ?_⟩
      have hrj := hr_pos j; change (r j).1 = (r j).1 - 1 + 1; omega
    · intro j₁ _ j₂ _ h
      have hv := congrArg Fin.val h; dsimp only at hv
      have := hr_pos j₁; have := hr_pos j₂; exact hr_strict.injective (Fin.ext (by omega))
    · intro m hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).2
      refine ⟨τp⁻¹ j, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only; rw [show r (τp⁻¹ j) = b j from congrArg b (τp.apply_symm_apply j)]
      dsimp only [b]; rw [hj]; simp
    · intro j _
      rw [show (⟨(⟨(r j).1 - 1, by have := hr_pos j; omega⟩ : Fin (2 * k - 1)).succ.1,
          by omega⟩ : Fin (2 * k)) = r j from Fin.ext (by simp; have := hr_pos j; omega),
        show (⟨(⟨(r j).1 - 1, by have := hr_pos j; omega⟩ : Fin (2 * k - 1)).castSucc.1,
          by omega⟩ : Fin (2 * k)) = ⟨(r j).1 - 1, by omega⟩ from Fin.ext (by simp)]
  refine (mul_le_mul_of_nonneg_left hreal_le (by positivity)).trans_eq ?_
  rw [← mul_assoc, hconst_prod, hsimp_prod]

private lemma integral_unrefrMollifiedOcc_normSq_pow_gamma_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∫ ω, (∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b ^ 2) ^ k ∂P_B ≤
      (Real.sqrt 2)⁻¹ ^ k * τ ^ (3 * (k : ℝ) / 2) * ((2 * k).factorial : ℝ) /
        Real.Gamma ((3 : ℝ) * k / 2 + 1) := by
  let B' := reflectedContMod B
  have _ : IsProbabilityMeasure P_B :=
    (hB.reflectedContMod.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let ε := localTimeScale n
  have hε : 0 < ε := localTimeScale_pos n
  let Φ : (Fin (2 * k) → ℝ) → Ω_B → ℝ := fun x ω ↦
    ∏ j : Fin k, brownianHeatKernel (2 * ε)
      (B' (x (pairLeft k j)).toNNReal ω - B' (x (pairRight k j)).toNNReal ω)
  have hm_Φ : Measurable (Function.uncurry Φ) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
        (((measurable_uncurry_reflectedContMod hB_meas).comp
          ((measurable_real_toNNReal.comp ((measurable_pi_apply (pairLeft k j)).comp
            measurable_fst)).prodMk measurable_snd)).sub
          ((measurable_uncurry_reflectedContMod hB_meas).comp
            ((measurable_real_toNNReal.comp ((measurable_pi_apply (pairRight k j)).comp
              measurable_fst)).prodMk measurable_snd))))
  let box := Set.univ.pi (fun _ : Fin (2 * k) ↦ Set.Ioc 0 τ)
  let Yk : Ω_B → ℝ := fun ω ↦ (∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ B' s ω) τ n b ^ 2) ^ k
  obtain ⟨hm_Y, hbd_Y⟩ := unrefrMollifiedOcc_normSq_measurable_and_le hB_meas hτ n
  have hint_Yk : Integrable Yk P_B :=
    Integrable.of_bound (hm_Y.pow_const k).aestronglyMeasurable
      ((τ ^ 2 * (Real.sqrt (4 * Real.pi * ε))⁻¹) ^ k) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hbd_Y ω).1 _)]
        exact pow_le_pow_left₀ (hbd_Y ω).1 (hbd_Y ω).2 k)
  have hYk_nn : ∀ᵐ ω ∂P_B, 0 ≤ Yk ω := Eventually.of_forall fun ω ↦ pow_nonneg (hbd_Y ω).1 _
  have htonelli : (∫ ω, Yk ω ∂P_B) =
      (∫⁻ x in box, ∫⁻ ω, ENNReal.ofReal (Φ x ω) ∂P_B).toReal := by
    have heq_lint : ∫⁻ ω, ENNReal.ofReal (Yk ω) ∂P_B =
        ∫⁻ x in box, ∫⁻ ω, ENNReal.ofReal (Φ x ω) ∂P_B := by
      have h1 (ω : Ω_B) : ENNReal.ofReal (Yk ω) = ∫⁻ x in box, ENNReal.ofReal (Φ x ω) := by
        rw [show Yk ω = ∫ x in box, Φ x ω from
          unrefrMollifiedOcc_normSq_eq_pi (continuous_reflectedContMod B ω).measurable k n]
        have _ : IsFiniteMeasure (volume.restrict box) := ⟨by
          rw [Measure.restrict_apply_univ, MeasureTheory.volume_pi, Measure.pi_pi,
            Real.volume_Ioc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
        exact ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
          ((hm_Φ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          ((Real.sqrt (2 * Real.pi * (2 * ε)))⁻¹ ^ k)
          (Eventually.of_forall fun x ↦ prod_brownianHeatKernel_norm_le hε _))
          (Eventually.of_forall fun _ ↦
            Finset.prod_nonneg fun _ _ ↦ brownianHeatKernel_nonneg _ _)
      simp_rw [h1]
      exact lintegral_lintegral_swap
        ((hm_Φ.comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal.aemeasurable)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Yk hYk_nn] at heq_lint
    rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae hYk_nn), heq_lint]
  let U : Set (Fin (2 * k) → ℝ) := ⋃ σ : Equiv.Perm (Fin (2 * k)), permSimplex (2 * k) τ σ
  have hbox_eq : (volume : Measure (Fin (2 * k) → ℝ)).restrict box = volume.restrict U := by
    have hsub : U ⊆ box := Set.iUnion_subset fun σ x hx ↦
      Set.mem_univ_pi.mpr fun i ↦ ⟨(hx.1 i).1, (hx.1 i).2.le⟩
    refine Measure.restrict_congr_set
      (ae_eq_set.mpr ⟨volume_box_sdiff_permSimplex_eq_zero (2 * k) τ, ?_⟩)
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  have hperm_bound (σ : Equiv.Perm (Fin (2 * k))) :
      (∫⁻ x in permSimplex (2 * k) τ σ, ∫⁻ ω, ENNReal.ofReal (Φ x ω) ∂P_B) ≤
        ENNReal.ofReal ((Real.sqrt 2)⁻¹ ^ k * τ ^ (3 * (k : ℝ) / 2) /
          Real.Gamma ((3 : ℝ) * k / 2 + 1)) := by
    let e_σ := (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * k) ↦ ℝ) σ.symm).symm
    have he_σ : MeasurePreserving e_σ volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * k) ↦ ℝ) σ.symm).symm
    have he_σ_app (t : Fin (2 * k) → ℝ) (i : Fin (2 * k)) : e_σ t i = t (σ⁻¹ i) :=
      Equiv.piCongrLeft_symm_apply _ σ.symm t i
    have hpre_σ : e_σ ⁻¹' permSimplex (2 * k) τ σ = orderedSimplex (2 * k) τ := by
      ext t; simp only [Set.mem_preimage, permSimplex, orderedSimplex, Set.mem_ofPred_eq,
        show (e_σ t) ∘ ⇑σ = t from funext fun i ↦ by simp [he_σ_app]]
      exact ⟨fun ⟨hm, hs⟩ ↦ ⟨fun i ↦ by simpa [he_σ_app] using (hm (σ i)).1, hs,
          fun i ↦ by simpa [he_σ_app] using (hm (σ i)).2⟩,
        fun ⟨h1, hs, h3⟩ ↦ ⟨fun i ↦ by rw [he_σ_app]; exact ⟨h1 (σ⁻¹ i), h3 (σ⁻¹ i)⟩, hs⟩⟩
    rw [← lintegral_indicator (measurableSet_permSimplex (2 * k) τ σ),
      ← he_σ.lintegral_comp_emb e_σ.measurableEmbedding,
      show (fun t ↦ (permSimplex (2 * k) τ σ).indicator
          (fun x ↦ ∫⁻ ω, ENNReal.ofReal (Φ x ω) ∂P_B) (e_σ t)) =
          (orderedSimplex (2 * k) τ).indicator
            (fun t ↦ ∫⁻ ω, ENNReal.ofReal (Φ (e_σ t) ω) ∂P_B) from funext fun t ↦ by
        by_cases ht : t ∈ orderedSimplex (2 * k) τ
        · rw [Set.indicator_of_mem (Set.mem_preimage.mp (hpre_σ.symm.subset ht)),
            Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem (by rwa [← hpre_σ] at ht), Set.indicator_of_notMem ht],
      lintegral_indicator (measurableSet_orderedSimplex (2 * k) τ)]
    let p : Fin k → Fin (2 * k) := fun j ↦ σ⁻¹ (pairLeft k j)
    let q : Fin k → Fin (2 * k) := fun j ↦ σ⁻¹ (pairRight k j)
    let S : Finset ℕ := Finset.univ.image (fun j : Fin k ↦ (max (p j) (q j)).1)
    have hpt (t : Fin (2 * k) → ℝ) (ht : t ∈ orderedSimplex (2 * k) τ) :
        (∫⁻ ω, ENNReal.ofReal (Φ (e_σ t) ω) ∂P_B) ≤
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ k *
            simplexIntegrand (2 * k - 1) S 1 τ
              (fun i : Fin (2 * k - 1 + 1) ↦ t ⟨i.1, by omega⟩)) := by
      have hint_ω : Integrable (fun ω ↦ Φ (e_σ t) ω) P_B := Integrable.of_bound
        ((hm_Φ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        ((Real.sqrt (2 * Real.pi * (2 * ε)))⁻¹ ^ k)
        (Eventually.of_forall fun ω ↦ prod_brownianHeatKernel_norm_le hε _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ω
        (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ brownianHeatKernel_nonneg _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [show ∀ ω, Φ (e_σ t) ω = ∏ j : Fin k, brownianHeatKernel (2 * ε)
          (B' (t (p j)).toNNReal ω - B' (t (q j)).toNNReal ω) from fun ω ↦
        Finset.prod_congr rfl fun j _ ↦ by simp only [he_σ_app, p, q]]
      exact expectation_prod_heatKernel_at_ordered hB hB_meas hk hε σ ht
    have hdim : 2 * k - 1 + 1 = 2 * k := by omega
    let e_dim := MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * k) ↦ ℝ) (finCongr hdim)
    have he_dim : MeasurePreserving e_dim volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * k) ↦ ℝ) (finCongr hdim)
    have he_dim_app (u : Fin (2 * k - 1 + 1) → ℝ) (i : Fin (2 * k - 1 + 1)) :
        e_dim u ⟨i.1, by omega⟩ = u i :=
      Equiv.piCongrLeft_apply_apply (fun _ : Fin (2 * k) ↦ ℝ) (finCongr hdim) u i
    have hpre_dim : e_dim ⁻¹' orderedSimplex (2 * k) τ = orderedSimplex (2 * k - 1 + 1) τ := by
      ext u; simp only [Set.mem_preimage, orderedSimplex, Set.mem_ofPred_eq]
      have hback (j : Fin (2 * k)) : e_dim u j = u ⟨j.1, by omega⟩ :=
        he_dim_app u ⟨j.1, by omega⟩
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ by simpa [he_dim_app] using h1 ⟨i.1, by omega⟩,
          fun a b hab ↦ by
            rw [← he_dim_app u a, ← he_dim_app u b]; exact h2 (Fin.mk_lt_mk.mpr hab),
          fun i ↦ by simpa [he_dim_app] using h3 ⟨i.1, by omega⟩⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨fun j ↦ by rw [hback]; exact h1 _,
          fun a b hab ↦ by rw [hback a, hback b]; exact h2 (Fin.mk_lt_mk.mpr hab),
          fun j ↦ by rw [hback]; exact h3 _⟩⟩
    calc (∫⁻ t in orderedSimplex (2 * k) τ, ∫⁻ ω, ENNReal.ofReal (Φ (e_σ t) ω) ∂P_B)
        ≤ ∫⁻ t in orderedSimplex (2 * k) τ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ k *
            simplexIntegrand (2 * k - 1) S 1 τ
              (fun i : Fin (2 * k - 1 + 1) ↦ t ⟨i.1, by omega⟩)) :=
          setLIntegral_mono_ae' (measurableSet_orderedSimplex (2 * k) τ)
            (Eventually.of_forall hpt)
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ k) *
            ∫⁻ u in orderedSimplex (2 * k - 1 + 1) τ,
              ENNReal.ofReal (simplexIntegrand (2 * k - 1) S 1 τ u) := by
          simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ k)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
          rw [← lintegral_indicator (measurableSet_orderedSimplex (2 * k) τ),
            ← he_dim.lintegral_comp_emb e_dim.measurableEmbedding,
            ← lintegral_indicator (measurableSet_orderedSimplex (2 * k - 1 + 1) τ)]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ orderedSimplex (2 * k - 1 + 1) τ
          · rw [Set.indicator_of_mem (Set.mem_preimage.mp (hpre_dim.symm.subset hu)),
              Set.indicator_of_mem hu]; simp_rw [he_dim_app]
          · rw [Set.indicator_of_notMem (by rwa [← hpre_dim] at hu), Set.indicator_of_notMem hu]
      _ = ENNReal.ofReal ((Real.sqrt 2)⁻¹ ^ k * τ ^ (3 * (k : ℝ) / 2) /
            Real.Gamma ((3 : ℝ) * k / 2 + 1)) := by
          rw [lintegral_orderedSimplex_integrand S (2 * k - 1) one_pos hτ,
            ← ENNReal.ofReal_mul (by positivity)]
          have hmax_inj : Function.Injective (fun j : Fin k ↦ (max (p j) (q j)).1) :=
            fun _ _ hmj ↦ pair_max_injective σ (Fin.ext hmj)
          have hS_filt : S.filter (fun j ↦ 1 ≤ j ∧ j ≤ 2 * k - 1) = S := by
            refine Finset.filter_eq_self.mpr fun m hm ↦ ?_
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
            have hlt : min (p j) (q j) < max (p j) (q j) := min_lt_max.mpr (pair_ne σ j)
            exact ⟨lt_of_le_of_lt (Nat.zero_le _) hlt, Nat.le_pred_of_lt (max (p j) (q j)).isLt⟩
          have hS_card : (S.filter (fun j ↦ 1 ≤ j ∧ j ≤ 2 * k - 1)).card = k := by
            rw [hS_filt, Finset.card_image_of_injective _ hmax_inj, Finset.card_fin]
          have hdim_cast : ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hdim
          rw [hS_card, Real.Gamma_one, mul_one,
            show ((2 * k - 1 : ℕ) : ℝ) + 1 + 1 - (k : ℝ) / 2 = (3 : ℝ) * k / 2 + 1 by
              linarith [hdim_cast],
            show ((2 * k - 1 : ℕ) : ℝ) + 1 - (k : ℝ) / 2 = 3 * (k : ℝ) / 2 by
              linarith [hdim_cast]]
          have hpi_cancel : (Real.sqrt (2 * Real.pi))⁻¹ ^ k * Real.pi ^ ((k : ℝ) / 2) =
              (Real.sqrt 2)⁻¹ ^ k := by
            rw [show Real.pi ^ ((k : ℝ) / 2) = (Real.sqrt Real.pi) ^ k by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
                congr 1; ring,
              ← mul_pow, Real.sqrt_mul (by norm_num), mul_inv, mul_assoc,
              inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', mul_one]
          congr 1; rw [← hpi_cancel]; ring
  have hlint_box : (∫⁻ x in box, ∫⁻ ω, ENNReal.ofReal (Φ x ω) ∂P_B) ≤
      ENNReal.ofReal ((Real.sqrt 2)⁻¹ ^ k * τ ^ (3 * (k : ℝ) / 2) * ((2 * k).factorial : ℝ) /
        Real.Gamma ((3 : ℝ) * k / 2 + 1)) := by
    rw [hbox_eq, lintegral_iUnion (fun σ ↦ measurableSet_permSimplex (2 * k) τ σ)
      (fun _ _ h ↦ permSimplex_pairwiseDisjoint (2 * k) τ trivial trivial h)]
    refine (tsum_le_tsum hperm_bound).trans_eq ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [htonelli]
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_box
  rwa [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg
    (inv_nonneg.mpr (Real.sqrt_nonneg 2)) k) (Real.rpow_nonneg hτ.le _)) (Nat.cast_nonneg _))
    (Real.Gamma_pos_of_pos (by positivity)).le)] at hmono

/-! ### 4. Stirling-Free Moment Bounds, Limiting Moments, and Chen's Tail Bound -/

private lemma descFactorial_bound (n : ℕ) :
    ∀ d : ℕ, (((n + d).factorial : ℕ) : ℝ) ≤ ((n : ℝ) + d) ^ d * (n.factorial : ℝ)
  | 0 => by simp
  | d + 1 => by
    rw [show n + (d + 1) = (n + d) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]; push_cast
    refine (mul_le_mul_of_nonneg_left (descFactorial_bound n d) (by positivity)).trans ?_
    calc ((n : ℝ) + d + 1) * (((n : ℝ) + d) ^ d * (n.factorial : ℝ))
        ≤ ((n : ℝ) + d + 1) * (((n : ℝ) + d + 1) ^ d * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) d)
            (Nat.cast_nonneg _)) (by positivity)
      _ = ((n : ℝ) + (d + 1)) ^ (d + 1) * (n.factorial : ℝ) := by rw [pow_succ']; ring

private lemma two_mul_le_four_pow {k : ℕ} (hk : 0 < k) : 2 * (k : ℝ) ≤ (4 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h4m : (2 : ℝ) ≤ (4 : ℝ) ^ m :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hm)
    push_cast; rw [pow_succ']; nlinarith

private lemma pow_half_le_two_pow_mul_sqrt_factorial (k : ℕ) :
    (k : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ) := by
  have hk_pow : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) :=
    (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mp
      (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [show -(1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num, Real.exp_neg] at h
    simpa only [inv_inv] using inv_le_of_inv_le₀ (by norm_num) h
  calc (k : ℝ) ^ ((k : ℝ) / 2)
      = Real.sqrt ((k : ℝ) ^ k) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]; ring_nf
    _ ≤ Real.sqrt (Real.exp (k : ℝ) * (k.factorial : ℝ)) := Real.sqrt_le_sqrt hk_pow
    _ = Real.exp (1 / 2 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ) := by
        rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow, ← Real.exp_mul,
          show (k : ℝ) * (1 / 2 : ℝ) = (k : ℕ) * (1 / 2 : ℝ) by rfl, Real.exp_nat_mul]
    _ ≤ (2 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ) := by gcongr

private lemma gamma_three_halves_mul_add_one_ge (k : ℕ) :
    (Real.sqrt Real.pi / 2) * ((3 * k / 2).factorial : ℝ) ≤ Real.Gamma ((3 : ℝ) * k / 2 + 1) := by
  have hhalf (n : ℕ) :
      (Real.sqrt Real.pi / 2) * (n.factorial : ℝ) ≤ Real.Gamma ((n : ℝ) + 3 / 2) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring_nf; rfl
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, show ((n + 1 : ℕ) : ℝ) + 3 / 2 =
          ((n : ℝ) + 3 / 2) + 1 by push_cast; ring, Real.Gamma_add_one (by positivity)]
      calc (Real.sqrt Real.pi / 2) * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))
          = ((n : ℝ) + 1) * ((Real.sqrt Real.pi / 2) * (n.factorial : ℝ)) := by push_cast; ring
        _ ≤ _ := mul_le_mul (by linarith) ih (by positivity) (by positivity)
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show 3 * (m + m) / 2 = 3 * m by omega,
      show (3 : ℝ) * (m + m : ℕ) / 2 + 1 = ((3 * m : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
    refine mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one (by norm_num)).mpr ?_)
    exact (Real.sqrt_le_sqrt Real.pi_lt_four.le).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  · rw [show 3 * (2 * m + 1) / 2 = 3 * m + 1 by omega,
      show (3 : ℝ) * (2 * m + 1 : ℕ) / 2 + 1 = ((3 * m + 1 : ℕ) : ℝ) + 3 / 2 by push_cast; ring]
    exact hhalf (3 * m + 1)

private lemma coeff_two_mul_div_gamma_le {k : ℕ} (hk : 0 < k) :
    (Real.sqrt 2)⁻¹ ^ k * ((2 * k).factorial : ℝ) / Real.Gamma ((3 : ℝ) * k / 2 + 1) ≤
      (8 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ) := by
  let n := 3 * k / 2
  have hn_d : n + ((k + 1) / 2) = 2 * k := by dsimp [n]; omega
  have hdesc := descFactorial_bound n ((k + 1) / 2)
  rw [hn_d, show (n : ℝ) + ((k + 1) / 2 : ℕ) = 2 * (k : ℝ) by exact_mod_cast hn_d] at hdesc
  have hfact_div : ((2 * k).factorial : ℝ) / Real.Gamma ((3 : ℝ) * k / 2 + 1) ≤
      (2 / Real.sqrt Real.pi) * (2 * (k : ℝ)) ^ ((k + 1) / 2) := by
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (gamma_three_halves_mul_add_one_ge k)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine hdesc.trans_eq ?_; dsimp [n]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hsqrt2_inv : (Real.sqrt 2)⁻¹ ^ k * (2 : ℝ) ^ ((k + 1) / 2) ≤ Real.sqrt 2 := by
    refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg 2)).mp ?_
    have h2m : 2 * ((k + 1) / 2) ≤ k + 1 := Nat.mul_div_le (k + 1) 2
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num),
      ← pow_mul, mul_comm ((k + 1) / 2) 2]
    calc (2⁻¹) ^ k * (2 : ℝ) ^ (2 * ((k + 1) / 2))
        ≤ (2⁻¹) ^ k * (2 : ℝ) ^ (k + 1) := by gcongr; norm_num
      _ = 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num)]; norm_num
  have hpi_two : Real.sqrt 2 * (2 / Real.sqrt Real.pi) ≤ 2 := by
    have h1 : Real.sqrt 2 / Real.sqrt Real.pi ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr Real.pi_pos)).mpr (Real.sqrt_le_sqrt Real.two_le_pi)
    linarith [show Real.sqrt 2 * (2 / Real.sqrt Real.pi) =
      2 * (Real.sqrt 2 / Real.sqrt Real.pi) by ring]
  have hk_pow_le : (k : ℝ) ^ ((k + 1) / 2) ≤ (k : ℝ) * (k : ℝ) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast (k : ℝ) ((k + 1) / 2),
      show (k : ℝ) * (k : ℝ) ^ ((k : ℝ) / 2) = (k : ℝ) ^ ((k : ℝ) / 2 + 1) by
        rw [Real.rpow_add (by exact_mod_cast hk), Real.rpow_one]; ring]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) ?_
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m + 1) / 2 = m by omega]; push_cast; linarith
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]; push_cast; linarith
  calc (Real.sqrt 2)⁻¹ ^ k * ((2 * k).factorial : ℝ) / Real.Gamma ((3 : ℝ) * k / 2 + 1)
      = (Real.sqrt 2)⁻¹ ^ k * (((2 * k).factorial : ℝ) / Real.Gamma ((3 : ℝ) * k / 2 + 1)) := by
        ring
    _ ≤ ((Real.sqrt 2)⁻¹ ^ k * (2 : ℝ) ^ ((k + 1) / 2)) * (2 / Real.sqrt Real.pi) *
          (k : ℝ) ^ ((k + 1) / 2) :=
        (mul_le_mul_of_nonneg_left hfact_div (by positivity)).trans_eq (by rw [mul_pow]; ring)
    _ ≤ (Real.sqrt 2 * (2 / Real.sqrt Real.pi)) * ((k : ℝ) * (k : ℝ) ^ ((k : ℝ) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsqrt2_inv (by positivity)) hk_pow_le
          (by positivity) (by positivity)
    _ ≤ (2 * (k : ℝ)) * ((2 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hpi_two (by positivity))
          (pow_half_le_two_pow_mul_sqrt_factorial k) (by positivity) (by positivity)
    _ ≤ (4 : ℝ) ^ k * ((2 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (two_mul_le_four_pow hk) (by positivity)
    _ = (8 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ) := by
        rw [← mul_assoc, ← mul_pow, show (4 : ℝ) * 2 = 8 by norm_num]

private lemma norm_toLp_sq_volume {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ b : ℝ, f b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with b hb; rw [RCLike.inner_apply, conj_trivial, hb, sq]

/-- `L^k` integrability of the squared `L²(ℝ)` norm of the unreflected mollified occupation
density `unrefrMollifiedOcc (reflectedContMod B · ω) τ n` for any `τ > 0` and `k, n : ℕ`. -/
theorem integrable_unrefrMollifiedOcc_normSq_pow
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {τ : ℝ} (hτ : 0 < τ) (k n : ℕ) :
    Integrable (fun ω ↦
      (∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b ^ 2) ^ k) P_B := by
  have _ : IsProbabilityMeasure P_B :=
    (hB.reflectedContMod.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hm, hbd⟩ := unrefrMollifiedOcc_normSq_measurable_and_le hB_meas hτ n
  refine Integrable.of_bound (hm.pow_const k).aestronglyMeasurable
    ((τ ^ 2 * (Real.sqrt (4 * Real.pi * localTimeScale n))⁻¹) ^ k)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (hbd ω).1 k)]
  exact pow_le_pow_left₀ (hbd ω).1 (hbd ω).2 k

/-- Uniform-in-`n` `k`-th moment bound for the squared `L²(ℝ)` norm of the unreflected mollified
occupation density `unrefrMollifiedOcc (reflectedContMod B · ω) τ n`. -/
theorem integral_unrefrMollifiedOcc_normSq_pow_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {τ : ℝ} (hτ : 0 < τ) (k n : ℕ) :
    ∫ ω, (∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b ^ 2) ^ k ∂P_B ≤
      (8 * τ ^ (3 / 2 : ℝ)) ^ k * Real.sqrt (k.factorial : ℝ) := by
  have _ : IsProbabilityMeasure P_B :=
    (hB.reflectedContMod.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · calc ∫ ω, (∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b ^ 2) ^ k ∂P_B
        ≤ ((Real.sqrt 2)⁻¹ ^ k * ((2 * k).factorial : ℝ) /
            Real.Gamma ((3 : ℝ) * k / 2 + 1)) * τ ^ (3 * (k : ℝ) / 2) :=
          (integral_unrefrMollifiedOcc_normSq_pow_gamma_le hB hB_meas hτ hk n).trans_eq (by ring)
      _ ≤ ((8 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ)) * τ ^ (3 * (k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (coeff_two_mul_div_gamma_le hk) (Real.rpow_nonneg hτ.le _)
      _ = (8 * τ ^ (3 / 2 : ℝ)) ^ k * Real.sqrt (k.factorial : ℝ) := by
          have hpow : (τ ^ (3 / 2 : ℝ)) ^ k = τ ^ (3 * (k : ℝ) / 2) := by
            rw [← Real.rpow_natCast (τ ^ (3 / 2 : ℝ)), ← Real.rpow_mul hτ.le]; congr 1; ring
          rw [mul_pow, hpow]; ring

private lemma lintegral_pow_unitBrownianSelfInter_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (unitBrownianSelfInter B ω ^ k) ∂P_B ≤
      ENNReal.ofReal ((8 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ)) := by
  let Y : ℕ → Ω_B → ℝ := fun n ω ↦
    ∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) 1 n b ^ 2
  have hae : ∀ᵐ ω ∂P_B, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (unitBrownianSelfInter B ω)) := by
    filter_upwards [tendsto_unrefrMollifiedOcc_L2_ae hB hB_meas one_pos] with ω hω
    have hnorm := (hω.norm).pow 2
    rw [norm_toLp_sq_volume, ← unitBrownianSelfInter_def B ω] at hnorm
    exact hnorm.congr' (Eventually.of_forall fun n ↦ norm_toLp_sq_volume _)
  calc ∫⁻ ω, ENNReal.ofReal (unitBrownianSelfInter B ω ^ k) ∂P_B
      = ∫⁻ ω, Filter.liminf (fun n ↦ ENNReal.ofReal (Y n ω ^ k)) atTop ∂P_B := by
        refine lintegral_congr_ae ?_; filter_upwards [hae] with ω hω
        exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.pow k)).liminf_eq).symm
    _ ≤ Filter.liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (Y n ω ^ k) ∂P_B) atTop :=
        lintegral_liminf_le fun n ↦
          ((unrefrMollifiedOcc_normSq_measurable_and_le hB_meas one_pos n).1.pow_const
            k).ennreal_ofReal
    _ ≤ ENNReal.ofReal ((8 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ)) := by
        refine Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_unrefrMollifiedOcc_normSq_pow hB hB_meas one_pos k n)
          (Eventually.of_forall fun ω ↦ pow_nonneg
            ((unrefrMollifiedOcc_normSq_measurable_and_le hB_meas one_pos n).2 ω).1 k)]
        exact ENNReal.ofReal_le_ofReal (by
          simpa using integral_unrefrMollifiedOcc_normSq_pow_le hB hB_meas one_pos k n)

/-- `L^k` integrability of the unit-time Brownian self-intersection local time
`unitBrownianSelfInter B` for every `k : ℕ`. -/
theorem integrable_pow_unitBrownianSelfInter
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) (k : ℕ) :
    Integrable (fun ω ↦ unitBrownianSelfInter B ω ^ k) P_B :=
  (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_unitBrownianSelfInter hB_meas).pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ pow_nonneg (unitBrownianSelfInter_nonneg B ω) k)).mp
    ((lintegral_pow_unitBrownianSelfInter_le hB hB_meas k).trans_lt ENNReal.ofReal_lt_top).ne

/-- Sub-Gaussian growth of the moments of `unitBrownianSelfInter B`:
`∫ ω, unitBrownianSelfInter B ω ^ k ∂P_B ≤ (8 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ)`. -/
theorem integral_unitBrownianSelfInter_pow_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) (k : ℕ) :
    ∫ ω, unitBrownianSelfInter B ω ^ k ∂P_B ≤ (8 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ) := by
  have hnn : ∀ᵐ ω ∂P_B, 0 ≤ unitBrownianSelfInter B ω ^ k :=
    Eventually.of_forall fun ω ↦ pow_nonneg (unitBrownianSelfInter_nonneg B ω) k
  have hlint := lintegral_pow_unitBrownianSelfInter_le hB hB_meas k
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pow_unitBrownianSelfInter hB hB_meas k)
    hnn] at hlint
  simpa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ENNReal.toReal_ofReal (by positivity :
    0 ≤ (8 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint

private lemma lintegral_exp_sq_unitBrownianSelfInter_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((256 : ℝ)⁻¹ * unitBrownianSelfInter B ω ^ 2)) ∂P_B ≤
      ENNReal.ofReal 2 := by
  let c : ℝ := (256 : ℝ)⁻¹
  let term : ℕ → Ω_B → ℝ≥0∞ := fun m ω ↦
    ENNReal.ofReal ((c * unitBrownianSelfInter B ω ^ 2) ^ m / (m.factorial : ℝ))
  have hexp_eq (ω : Ω_B) :
      ENNReal.ofReal (Real.exp (c * unitBrownianSelfInter B ω ^ 2)) = ∑' m : ℕ, term m ω := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (Real.summable_pow_div_factorial _)
  have hm_term (m : ℕ) : AEMeasurable (term m) P_B :=
    ((((measurable_unitBrownianSelfInter hB_meas).pow_const 2 |>.const_mul c).pow_const
      m).div_const (m.factorial : ℝ)).ennreal_ofReal.aemeasurable
  have hterm_bound (m : ℕ) : (∫⁻ ω, term m ω ∂P_B) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    simp_rw [show ∀ ω, term m ω = ENNReal.ofReal (c ^ m / (m.factorial : ℝ)) *
        ENNReal.ofReal (unitBrownianSelfInter B ω ^ (2 * m)) from fun ω ↦ by
      dsimp [term]; rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← pow_mul]; ring_nf]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hchoose : ((2 * m).factorial : ℝ) / (m.factorial : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
      have hch := congrArg (Nat.cast (R := ℝ))
        (Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega))
      rw [show 2 * m - m = m by omega] at hch; push_cast at hch
      have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      rw [show ((2 * m).factorial : ℝ) / (m.factorial : ℝ) ^ 2 = (Nat.choose (2 * m) m : ℝ) by
        rw [← hch]; field_simp [hmf]]
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega)) :
        Nat.choose (2 * m) m ≤ ∑ i ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) i).trans_eq
        (by rw [Nat.sum_range_choose, pow_mul]; norm_num)
    have hsqrt_div : Real.sqrt ((2 * m).factorial : ℝ) / (m.factorial : ℝ) ≤ (2 : ℝ) ^ m := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg m.factorial), ← Real.sqrt_div (Nat.cast_nonneg _)]
      refine (Real.sqrt_le_sqrt hchoose).trans_eq ?_
      rw [show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        Real.sqrt_sq (by positivity)]
    calc ENNReal.ofReal (c ^ m / (m.factorial : ℝ)) *
          ∫⁻ ω, ENNReal.ofReal (unitBrownianSelfInter B ω ^ (2 * m)) ∂P_B
        ≤ ENNReal.ofReal (c ^ m / (m.factorial : ℝ)) *
            ENNReal.ofReal ((8 : ℝ) ^ (2 * m) * Real.sqrt ((2 * m).factorial : ℝ)) := by
          gcongr; exact lintegral_pow_unitBrownianSelfInter_le hB hB_meas (2 * m)
      _ = ENNReal.ofReal ((c * 64) ^ m *
            (Real.sqrt ((2 * m).factorial : ℝ) / (m.factorial : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [pow_mul, show (8 : ℝ) ^ 2 = 64 by norm_num, mul_pow]; ring
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ m * (2 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal (by
          rw [show c * 64 = (1 / 4 : ℝ) by dsimp [c]; norm_num]
          exact mul_le_mul_of_nonneg_left hsqrt_div (by positivity))
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by congr 1; rw [← mul_pow]; norm_num
  change ∫⁻ ω, ENNReal.ofReal (Real.exp (c * unitBrownianSelfInter B ω ^ 2)) ∂P_B ≤ _
  simp_rw [hexp_eq]; rw [lintegral_tsum hm_term]
  calc (∑' m : ℕ, ∫⁻ ω, term m ω ∂P_B)
      ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := tsum_le_tsum hterm_bound
    _ = ENNReal.ofReal (∑' m : ℕ, (1 / 2 : ℝ) ^ m) := (ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ by positivity) (summable_geometric_of_lt_one (by positivity) (by norm_num))).symm
    _ = ENNReal.ofReal 2 := by rw [tsum_geometric_two]

/-- Exponential-square integrability of the unit-time Brownian self-intersection local time:
there exists `c > 0` such that `exp (c * unitBrownianSelfInter B ω ^ 2)` is `P_B`-integrable. -/
theorem integrable_exp_sq_unitBrownianSelfInter
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) :
    ∃ c > 0, Integrable (fun ω ↦ Real.exp (c * unitBrownianSelfInter B ω ^ 2)) P_B :=
  ⟨(256 : ℝ)⁻¹, by norm_num, (lintegral_ofReal_ne_top_iff_integrable
    ((((measurable_unitBrownianSelfInter hB_meas).pow_const
      2).const_mul _).exp.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
    ((lintegral_exp_sq_unitBrownianSelfInter_le hB hB_meas).trans_lt ENNReal.ofReal_lt_top).ne⟩

/-- **Chen's Gaussian tail bound** for unit-time Brownian self-intersection local time:
for any standard real Brownian motion `B` with measurable coordinates under `P_B`, there exist
constants `C > 0` and `c > 0` such that for every `r ≥ 0`,
`P_B.real {ω | r < unitBrownianSelfInter B ω} ≤ C * Real.exp (-c * r ^ 2)`. -/
theorem chen_tail_unitBrownianSelfInter
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) :
    ∃ C > 0, ∃ c > 0, ∀ r ≥ 0,
      P_B.real {ω | r < unitBrownianSelfInter B ω} ≤ C * Real.exp (-c * r ^ 2) := by
  have _ : IsProbabilityMeasure P_B := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let c : ℝ := (256 : ℝ)⁻¹
  refine ⟨2, by norm_num, c, by norm_num, fun r hr ↦ ?_⟩
  have hlint := lintegral_exp_sq_unitBrownianSelfInter_le hB hB_meas
  have hnn : 0 ≤ᵐ[P_B] fun ω ↦ Real.exp (c * unitBrownianSelfInter B ω ^ 2) :=
    Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have hint : Integrable (fun ω ↦ Real.exp (c * unitBrownianSelfInter B ω ^ 2)) P_B :=
    (lintegral_ofReal_ne_top_iff_integrable ((((measurable_unitBrownianSelfInter
      hB_meas).pow_const 2).const_mul c).exp.aestronglyMeasurable) hnn).mp
      (hlint.trans_lt ENNReal.ofReal_lt_top).ne
  have hint_le : (∫ ω, Real.exp (c * unitBrownianSelfInter B ω ^ 2) ∂P_B) ≤ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hlint
    simpa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  have hsub : {ω | r < unitBrownianSelfInter B ω} ⊆
      {ω | Real.exp (c * r ^ 2) ≤ Real.exp (c * unitBrownianSelfInter B ω ^ 2)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr (Set.mem_ofPred_eq.mp hω).le 2) (by positivity))
  calc P_B.real {ω | r < unitBrownianSelfInter B ω}
      ≤ P_B.real {ω | Real.exp (c * r ^ 2) ≤ Real.exp (c * unitBrownianSelfInter B ω ^ 2)} :=
        measureReal_mono hsub (measure_ne_top P_B _)
    _ ≤ (∫ ω, Real.exp (c * unitBrownianSelfInter B ω ^ 2) ∂P_B) / Real.exp (c * r ^ 2) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr
          (mul_meas_ge_le_integral_of_nonneg hnn hint (Real.exp (c * r ^ 2)))
    _ ≤ 2 / Real.exp (c * r ^ 2) := div_le_div_of_nonneg_right hint_le (Real.exp_pos _).le
    _ = 2 * Real.exp (-c * r ^ 2) := by rw [div_eq_mul_inv, ← Real.exp_neg]; ring_nf

end ProbabilityTheory
