module

public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Renewal.Basic

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Logarithmic Spacings and Harmonic Moments of Poisson Arrival Times

Let $T_0, T_1, \dots$ be i.i.d. unit-rate exponential waiting times with partial-sum arrival times
$\tau_k = \text{arrival } T\; k = \sum_{i < k} T_i$. By Sukhatme's Beta–Gamma independence theorem,
the ratio vector $(\tau_1 / \tau_2, \dots, \tau_n / \tau_{n+1})$ is independent of $\tau_{n+1}$,
with mutually independent $\text{Beta}(i + 1, 1)$ coordinates and
$\tau_{n+1} \sim \Gamma(n + 1, 1)$. Passing through $u \mapsto -\log u$, the logarithmic arrival
spacings $\log \tau_{k+2} - \log \tau_{k+1}$ are mutually independent $\text{Exp}(k + 1)$ random
variables, and $\log \tau_{k+1}$ is independent of
$(\log \tau_{i+2} - \log \tau_{i+1})_{i < k}$. Combining this
top-down independence with the telescoping identity
$\log \tau_1 = \log \tau_{k+1} - \sum_{i < k} (\log \tau_{i+2} - \log \tau_{i+1})$ yields the
exact harmonic expectation $-\gamma + H_k$ and trigamma variance $\pi^2 / 6 - H_{k, 2}$, as well
as almost-sure convergence and boundedness of $|\log \tau_{k+1} - \log(k + 1)|$ via the
Khinchin–Kolmogorov one-series theorem and the renewal strong law.

## Main declarations

* `PaperLib.ProbabilityTheory.map_neg_log_betaMeasure_one`,
  `PaperLib.ProbabilityTheory.hasLaw_neg_log_betaMeasure_one`: pushforward of `betaMeasure k 1`
  along `u ↦ -Real.log u` equals `expMeasure k`.
* `PaperLib.ProbabilityTheory.hasLaw_arrival_div_succ_prod`: Sukhatme Beta–Gamma product law of
  `((τ_1/τ_2, …, τ_n/τ_{n+1}), τ_{n+1})`.
* `PaperLib.ProbabilityTheory.ae_pos_arrival_succ`: simultaneous almost-sure positivity of all
  `τ_{k+1}`.
* `PaperLib.ProbabilityTheory.hasLaw_log_arrival_sub_and_log_arrival_prod`,
  `PaperLib.ProbabilityTheory.hasLaw_log_arrival_sub_log_arrival`,
  `PaperLib.ProbabilityTheory.iIndepFun_log_arrival_sub_log_arrival`,
  `PaperLib.ProbabilityTheory.indepFun_sum_log_arrival_sub_log_arrival_succ`: exponential marginal
  laws and mutual independence of logarithmic arrival spacings `log τ_{k+2} - log τ_{k+1}`, plus
  independence of the cumulative spacing sum from `log τ_{k+1}`.
* `PaperLib.ProbabilityTheory.memLp_log_arrival_succ`,
  `PaperLib.ProbabilityTheory.integral_log_arrival_succ`,
  `PaperLib.ProbabilityTheory.variance_log_arrival_succ`: `L²` integrability, exact harmonic mean
  `-Real.eulerMascheroniConstant + harmonic k`, and exact trigamma variance
  `Real.pi ^ 2 / 6 - Harmonic.genHarmonic k 2`.
* `PaperLib.ProbabilityTheory.ae_exists_tendsto_log_arrival_sub_harmonic`,
  `PaperLib.ProbabilityTheory.ae_exists_tendsto_log_arrival_sub_log`,
  `PaperLib.ProbabilityTheory.ae_tendsto_log_arrival_sub_log_zero`,
  `PaperLib.ProbabilityTheory.ae_bddAbove_abs_log_arrival_sub_log`: almost-sure series
  convergence and boundedness of `|log τ_{k+1} - log (k + 1)|`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Beta(k, 1) Negated-Logarithm Law and Sukhatme Beta–Gamma Independence -/

/-- Pushing `betaMeasure k 1` (`0 < k`) forward along `u ↦ -Real.log u` yields `expMeasure k`. -/
theorem map_neg_log_betaMeasure_one {k : ℝ} (hk : 0 < k) :
    (betaMeasure k 1).map (fun u ↦ -Real.log u) = expMeasure k := by
  let _ := isProbabilityMeasureBeta hk one_pos
  let _ := isProbabilityMeasure_expMeasure hk
  have hmeas : Measurable (fun u : ℝ ↦ -Real.log u) := by fun_prop
  let _ : IsProbabilityMeasure ((betaMeasure k 1).map (fun u ↦ -Real.log u)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [Measure.cdf_map _ _ hmeas.aemeasurable, cdf_expMeasure_eq hk x]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    let a : ℝ := Real.exp (-x)
    have hae : (fun u : ℝ ↦ -Real.log u) ⁻¹' Iic x =ᵐ[betaMeasure k 1] Ici a := by
      filter_upwards [ae_mem_Ioo_betaMeasure k 1] with u hu
      simp only [mem_preimage, mem_Iic, mem_Ici]
      constructor
      · intro hlog
        exact (Real.le_log_iff_exp_le hu.1).mp (by linarith)
      · intro hexp
        have hle : -x ≤ Real.log u := (Real.le_log_iff_exp_le hu.1).mpr hexp
        linarith
    rw [measureReal_congr hae, ← integral_indicator_one measurableSet_Ici,
      TauCeti.Probability.integral_betaMeasure_eq hk one_pos]
    simp only [smul_eq_mul]
    have ha_pos : 0 < a := Real.exp_pos (-x)
    have ha_le : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hvol :
        (fun u : ℝ ↦ betaPDFReal k 1 u * (Ici a).indicator (1 : ℝ → ℝ) u) =ᵐ[volume]
          (Ioc a 1).indicator (fun u ↦ k * u ^ (k - 1)) := by
      filter_upwards [(volume : Measure ℝ).ae_ne a, (volume : Measure ℝ).ae_ne 1] with u hua hu1
      by_cases hu_mem : u ∈ Ioc a 1
      · have hu0 : 0 < u := lt_of_lt_of_le ha_pos hu_mem.1.le
        have hu_lt : u < 1 := lt_of_le_of_ne hu_mem.2 hu1
        rw [indicator_of_mem hu_mem, indicator_of_mem (show u ∈ Ici a from hu_mem.1.le),
          Pi.one_apply, mul_one, betaPDFReal, ite_eq_left ⟨hu0, hu_lt⟩, beta_one_right hk,
          one_div_one_div, sub_self, Real.rpow_zero, mul_one]
      · rw [indicator_of_notMem hu_mem]
        by_cases hu_ici : u ∈ Ici a
        · rw [indicator_of_mem hu_ici, Pi.one_apply, mul_one, betaPDFReal, ite_eq_right]
          rintro ⟨_, hu_lt⟩
          exact hu_mem ⟨lt_of_le_of_ne hu_ici hua.symm, hu_lt.le⟩
        · rw [indicator_of_notMem hu_ici, mul_zero]
    rw [integral_congr_ae hvol, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le ha_le]
    have hderiv : ∀ u ∈ Set.uIcc a 1, HasDerivAt (fun t : ℝ ↦ t ^ k) (k * u ^ (k - 1)) u := by
      intro u hu
      rw [Set.uIcc_of_le ha_le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
      simpa only [one_mul, mul_comm (1 : ℝ) k] using
        (hasDerivAt_id' u).rpow_const (Or.inl hu_pos.ne')
    have hint : IntervalIntegrable (fun u : ℝ ↦ k * u ^ (k - 1)) volume a 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ha_le]
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id ?_)
      intro u hu
      exact Or.inl (lt_of_lt_of_le ha_pos hu.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.one_rpow]
    have hak : a ^ k = Real.exp (-k * x) := by
      dsimp [a]
      rw [Real.rpow_def_of_pos (Real.exp_pos (-x)), Real.log_exp]
      ring_nf
    rw [hak]; ring_nf
  · rw [ite_eq_right hx]
    have hemp : (fun u : ℝ ↦ -Real.log u) ⁻¹' Iic x =ᵐ[betaMeasure k 1] (∅ : Set ℝ) := by
      filter_upwards [ae_mem_Ioo_betaMeasure k 1] with u hu
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have hneg : Real.log u < 0 := Real.log_neg hu.1 hu.2
      linarith
    rw [measureReal_congr hemp, measureReal_empty]

/-- Random-variable form of `map_neg_log_betaMeasure_one`: if `X ~ betaMeasure k 1` (`0 < k`),
then `-Real.log (X ω) ~ expMeasure k`. -/
theorem hasLaw_neg_log_betaMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k : ℝ} (hk : 0 < k) (hX : HasLaw X (betaMeasure k 1) P) :
    HasLaw (fun ω ↦ -Real.log (X ω)) (expMeasure k) P := by
  rw [← map_neg_log_betaMeasure_one hk]
  exact (hasLaw_map (P := betaMeasure k 1) (measurable_log.neg).aemeasurable).fun_comp hX

private lemma aemeasurable_of_hasLaw_coe_nnreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : Ω → ℝ≥0} (hX : HasLaw (fun ω ↦ (X ω : ℝ)) μ P) :
    AEMeasurable X P := by
  have hcomp : X = fun ω ↦ Real.toNNReal (X ω : ℝ) := funext fun ω ↦ (Real.toNNReal_coe).symm
  rw [hcomp]
  exact measurable_real_toNNReal.comp_aemeasurable hX.aemeasurable

private lemma map_snoc_pi_beta_gamma_step (n : ℕ) :
    (((Measure.pi fun i : Fin n ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1).prod
        (gammaMeasure ((n + 1 : ℕ) : ℝ) 1)).prod (gammaMeasure 1 1)).map
      (fun z : ((Fin n → ℝ) × ℝ) × ℝ ↦
        (Fin.snoc z.1.1 (z.1.2 / (z.1.2 + z.2)), z.1.2 + z.2)) =
      (Measure.pi fun i : Fin (n + 1) ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1).prod
        (gammaMeasure ((n + 2 : ℕ) : ℝ) 1) := by
  let βn : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1
  let βn1 : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun i : Fin (n + 1) ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1
  let p : ℝ := ((n + 1 : ℕ) : ℝ)
  have hp : 0 < p := by positivity
  let _ (i : Fin n) : IsProbabilityMeasure (betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasureBeta (by positivity) one_pos
  let _ (i : Fin (n + 1)) : IsProbabilityMeasure (betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasureBeta (by positivity) one_pos
  let _ : IsProbabilityMeasure (gammaMeasure p 1) := isProbabilityMeasure_gammaMeasure hp one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (p + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (add_pos hp one_pos) one_pos
  let _ : IsProbabilityMeasure (betaMeasure p 1) := isProbabilityMeasureBeta hp one_pos
  let f₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (q.1 / (q.1 + q.2), q.1 + q.2)
  have hf₁ : Measurable f₁ := by fun_prop
  have hgb : ((gammaMeasure p 1).prod (gammaMeasure 1 1)).map f₁ =
      (betaMeasure p 1).prod (gammaMeasure (p + 1) 1) :=
    TauCeti.Probability.map_div_add_prod_gammaMeasure hp one_pos one_pos
  let eLast := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have hpi_succ :
      βn1.map eLast = (betaMeasure p 1).prod βn := by
    have hmp := measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1) (Fin.last n)
    have hrhs : (Measure.pi fun j : Fin n ↦
        betaMeasure (((Fin.last n).succAbove j).1 + 1 : ℕ) 1) = βn := by
      congr 1
      funext j
      simp [Fin.succAbove_last]
    have hmap := hmp.map_eq
    rw [hrhs] at hmap
    exact hmap
  have hsnoc_meas : Measurable (fun q : (Fin n → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) := by
    have heq : (fun q : (Fin n → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) =
        ⇑eLast.symm ∘ Prod.swap := by
      funext ⟨r, u⟩
      ext i
      induction i using Fin.lastCases with
      | last => simp [eLast, MeasurableEquiv.piFinSuccAbove_symm_apply]
      | cast i => simp [eLast, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [heq]
    exact eLast.symm.measurable.comp measurable_swap
  have hsnoc_pi : (βn.prod (betaMeasure p 1)).map (fun q : (Fin n → ℝ) × ℝ ↦ Fin.snoc q.1 q.2) =
      βn1 := by
    have hsymm : ((betaMeasure p 1).prod βn).map eLast.symm = βn1 := by
      rw [← hpi_succ, Measure.map_map eLast.symm.measurable eLast.measurable]
      simp
    have hswap : (βn.prod (betaMeasure p 1)).map Prod.swap = (betaMeasure p 1).prod βn :=
      Measure.prod_swap
    have heq : (fun q : (Fin n → ℝ) × ℝ ↦ Fin.snoc q.1 q.2) =
        ⇑eLast.symm ∘ Prod.swap := by
      funext ⟨r, u⟩
      ext i
      induction i using Fin.lastCases with
      | last => simp [eLast, MeasurableEquiv.piFinSuccAbove_symm_apply]
      | cast i => simp [eLast, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [heq, ← Measure.map_map eLast.symm.measurable measurable_swap, hswap, hsymm]
  let assoc := MeasurableEquiv.prodAssoc (α := Fin n → ℝ) (β := ℝ) (γ := ℝ)
  have hstep1 :
      ((βn.prod (gammaMeasure p 1)).prod (gammaMeasure 1 1)).map
          (Prod.map id f₁ ∘ assoc) =
        βn.prod ((betaMeasure p 1).prod (gammaMeasure (p + 1) 1)) := by
    have hassoc1 : ((βn.prod (gammaMeasure p 1)).prod (gammaMeasure 1 1)).map assoc =
        βn.prod ((gammaMeasure p 1).prod (gammaMeasure 1 1)) :=
      Measure.prodAssoc_prod
    rw [← Measure.map_map (measurable_id.prodMap hf₁) assoc.measurable,
      hassoc1, ← Measure.map_prod_map βn _ measurable_id hf₁,
      Measure.map_id, hgb]
  have hstep2 :
      (βn.prod ((betaMeasure p 1).prod (gammaMeasure (p + 1) 1))).map
          (Prod.map (fun q : (Fin n → ℝ) × ℝ ↦ Fin.snoc q.1 q.2) id ∘ assoc.symm) =
        βn1.prod (gammaMeasure (p + 1) 1) := by
    have hassoc :
        (βn.prod ((betaMeasure p 1).prod (gammaMeasure (p + 1) 1))).map assoc.symm =
          (βn.prod (betaMeasure p 1)).prod (gammaMeasure (p + 1) 1) := by
      rw [← Measure.prodAssoc_prod, Measure.map_map assoc.symm.measurable assoc.measurable]
      simp [assoc]
    rw [← Measure.map_map (hsnoc_meas.prodMap measurable_id) assoc.symm.measurable,
      hassoc, ← Measure.map_prod_map _ _ hsnoc_meas measurable_id, hsnoc_pi, Measure.map_id]
  have hcomp :
      (fun z : ((Fin n → ℝ) × ℝ) × ℝ ↦
          (Fin.snoc z.1.1 (z.1.2 / (z.1.2 + z.2)), z.1.2 + z.2)) =
        (Prod.map (fun q : (Fin n → ℝ) × ℝ ↦ Fin.snoc q.1 q.2) id ∘ assoc.symm) ∘
          (Prod.map id f₁ ∘ assoc) := by
    funext ⟨⟨r, s⟩, t⟩
    rfl
  have hp2 : p + 1 = ((n + 2 : ℕ) : ℝ) := by
    dsimp [p]
    push_cast
    ring
  rw [hcomp, ← Measure.map_map ((hsnoc_meas.prodMap measurable_id).comp assoc.symm.measurable)
    ((measurable_id.prodMap hf₁).comp assoc.measurable), hstep1, hstep2, hp2]

/-- **Sukhatme Beta–Gamma independence theorem** for unit-rate exponential arrival times
`arrival T`: for every `n : ℕ`, the joint vector
`((arrival T 1 / arrival T 2, …, arrival T n / arrival T (n + 1)), arrival T (n + 1))`
has law `(Measure.pi fun i : Fin n ↦ betaMeasure (i + 1) 1).prod (gammaMeasure (n + 1) 1)`. -/
theorem hasLaw_arrival_div_succ_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) (n : ℕ) :
    HasLaw
      (fun ω ↦ (fun i : Fin n ↦
          (arrival T (i.1 + 1) ω : ℝ) / (arrival T (i.1 + 2) ω : ℝ),
        (arrival T (n + 1) ω : ℝ)))
      ((Measure.pi fun i : Fin n ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1).prod
        (gammaMeasure ((n + 1 : ℕ) : ℝ) 1))
      P := by
  induction n with
  | zero =>
    have h0 : HasLaw (fun _ : Ω ↦ (Fin.elim0 : Fin 0 → ℝ))
        (Measure.pi fun i : Fin 0 ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1) P := by
      rw [Measure.pi_of_empty (x := (Fin.elim0 : Fin 0 → ℝ))]
      exact ⟨measurable_const.aemeasurable, by simp⟩
    have h1 : HasLaw (fun ω ↦ (arrival T 1 ω : ℝ)) (gammaMeasure ((0 + 1 : ℕ) : ℝ) 1) P := by
      have heq : (fun ω ↦ (arrival T 1 ω : ℝ)) = fun ω ↦ (T 0 ω : ℝ) := by
        funext ω
        simp [arrival_succ]
      rw [heq, show ((0 + 1 : ℕ) : ℝ) = 1 by simp, show gammaMeasure 1 1 = expMeasure 1 from rfl]
      exact hlaw 0
    have hind0 : IndepFun (fun _ : Ω ↦ (Fin.elim0 : Fin 0 → ℝ))
        (fun ω ↦ (arrival T 1 ω : ℝ)) P := indepFun_const_left _ _
    refine (hind0.hasLaw_prod h0 h1).congr (ae_of_all _ fun ω ↦ ?_)
    exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih =>
    have hT_aem : ∀ j, AEMeasurable (T j) P := fun j ↦ aemeasurable_of_hasLaw_coe_nnreal (hlaw j)
    let Rn : Ω → Fin n → ℝ :=
      fun ω i ↦ (arrival T (i.1 + 1) ω : ℝ) / (arrival T (i.1 + 2) ω : ℝ)
    let Sn : Ω → ℝ := fun ω ↦ (arrival T (n + 1) ω : ℝ)
    let val : (Finset.range (n + 1) → ℝ≥0) → ℕ → ℝ := fun x j ↦
      if h : j < n + 1 then (x ⟨j, Finset.mem_range.mpr h⟩ : ℝ) else 0
    let prefixMap : (Finset.range (n + 1) → ℝ≥0) → (Fin n → ℝ) × ℝ := fun x ↦
      (fun i : Fin n ↦
        (∑ j ∈ Finset.range (i.1 + 1), val x j) / (∑ j ∈ Finset.range (i.1 + 2), val x j),
        ∑ j ∈ Finset.range (n + 1), val x j)
    have hval_meas (j : ℕ) : Measurable (fun x : Finset.range (n + 1) → ℝ≥0 ↦ val x j) := by
      dsimp only [val]; split_ifs
      · exact measurable_coe_nnreal_real.comp (measurable_pi_apply _)
      · exact measurable_const
    have hprefix_meas : Measurable prefixMap :=
      Measurable.prodMk (measurable_pi_iff.mpr fun _ ↦
        (Finset.measurable_sum _ fun j _ ↦ hval_meas j).div
          (Finset.measurable_sum _ fun j _ ↦ hval_meas j))
        (Finset.measurable_sum _ fun j _ ↦ hval_meas j)
    have hind_pre : IndepFun (fun ω ↦ (Rn ω, Sn ω)) (fun ω ↦ (T (n + 1) ω : ℝ)) P := by
      have hfin := hindep.indepFun_finset₀ (Finset.range (n + 1)) {n + 1}
        (Finset.disjoint_singleton_right.mpr (by simp)) hT_aem
      have hcomp := hfin.comp hprefix_meas (measurable_coe_nnreal_real.comp
        (measurable_pi_apply ⟨n + 1, Finset.mem_singleton_self (n + 1)⟩))
      have hval_eq (ω : Ω) {m : ℕ} (hm : m ≤ n + 1) :
          (∑ j ∈ Finset.range m, val (fun i : Finset.range (n + 1) ↦ T i.1 ω) j) =
            (arrival T m ω : ℝ) := by
        rw [arrival_def, NNReal.coe_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [val]
          split_ifs with h
          · rfl
          · exact absurd (lt_of_lt_of_le (Finset.mem_range.mp hj) hm) h
      have hL : (fun ω ↦ (Rn ω, Sn ω)) =
          prefixMap ∘ fun ω (i : (Finset.range (n + 1) : Finset ℕ)) ↦ T i.1 ω := by
        funext ω
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · simp only [Function.comp_apply, prefixMap, Rn]
          rw [hval_eq ω (by have := i.isLt; omega), hval_eq ω (by have := i.isLt; omega)]
        · simp only [Function.comp_apply, prefixMap, Sn]
          rw [hval_eq ω le_rfl]
      have hR : (fun ω ↦ (T (n + 1) ω : ℝ)) =
          (NNReal.toReal ∘ fun f : ({n + 1} : Finset ℕ) → ℝ≥0 ↦
              f ⟨n + 1, Finset.mem_singleton_self (n + 1)⟩) ∘
            fun ω (i : ({n + 1} : Finset ℕ)) ↦ T i.1 ω := rfl
      rw [hL, hR]
      exact hcomp
    have hTn1 : HasLaw (fun ω ↦ (T (n + 1) ω : ℝ)) (gammaMeasure 1 1) P := by
      simpa only [show gammaMeasure 1 1 = expMeasure 1 from rfl] using hlaw (n + 1)
    have hpair := hind_pre.hasLaw_prod ih hTn1
    let stepMap : ((Fin n → ℝ) × ℝ) × ℝ → (Fin (n + 1) → ℝ) × ℝ :=
      fun z ↦ (Fin.snoc z.1.1 (z.1.2 / (z.1.2 + z.2)), z.1.2 + z.2)
    have hstep_meas : Measurable stepMap := by
      refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_) (by fun_prop)
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        fun_prop
      | cast j =>
        simp only [Fin.snoc_castSucc]
        fun_prop
    have hstep_law : HasLaw (stepMap ∘ fun ω ↦ ((Rn ω, Sn ω), (T (n + 1) ω : ℝ)))
        ((Measure.pi fun i : Fin (n + 1) ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1).prod
          (gammaMeasure ((n + 2 : ℕ) : ℝ) 1)) P := by
      have hm := (hasLaw_map hstep_meas.aemeasurable).fun_comp hpair
      rwa [map_snoc_pi_beta_gamma_step n] at hm
    refine hstep_law.congr (ae_of_all _ fun ω ↦ ?_)
    refine Prod.ext ?_ ?_
    · ext i
      induction i using Fin.lastCases with
      | last =>
        simp only [Function.comp_apply, stepMap, Fin.snoc_last, Fin.val_last, Rn, Sn,
          arrival_succ, NNReal.coe_add]
      | cast j =>
        simp only [Function.comp_apply, stepMap, Fin.snoc_castSucc, Fin.val_castSucc, Rn]
    · simp only [Function.comp_apply, stepMap, Sn, arrival_succ, NNReal.coe_add]

/-! ### 2. Independence, Exponential Laws, and Exact Harmonic Moments of Log-Spacings -/

/-- Almost surely all positive-index arrival times `arrival T (k + 1) ω` are strictly positive. -/
theorem ae_pos_arrival_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} (hlaw0 : HasLaw (fun ω ↦ (T 0 ω : ℝ)) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < (arrival T (k + 1) ω : ℝ) := by
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw0] with ω hω k
  have hle : (T 0 ω : ℝ) ≤ (arrival T (k + 1) ω : ℝ) := by
    rw [arrival_def, NNReal.coe_sum]
    exact Finset.single_le_sum (fun i _ ↦ (T i ω).coe_nonneg)
      (Finset.mem_range.mpr (Nat.succ_pos k))
  exact lt_of_lt_of_le hω hle

/-- Joint law of the first `n` logarithmic arrival spacings and `Real.log (arrival T (n + 1))`. -/
theorem hasLaw_log_arrival_sub_and_log_arrival_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) (n : ℕ) :
    HasLaw
      (fun ω ↦ (fun i : Fin n ↦
          Real.log (arrival T (i.1 + 2) ω : ℝ) - Real.log (arrival T (i.1 + 1) ω : ℝ),
        Real.log (arrival T (n + 1) ω : ℝ)))
      ((Measure.pi fun i : Fin n ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ)).prod
        ((gammaMeasure ((n + 1 : ℕ) : ℝ) 1).map Real.log))
      P := by
  let _ (i : Fin n) : IsProbabilityMeasure (betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasureBeta (by positivity) one_pos
  let _ (i : Fin n) : IsProbabilityMeasure (expMeasure ((i.1 + 1 : ℕ) : ℝ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure (gammaMeasure ((n + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let _ (i : Fin n) : IsProbabilityMeasure
      ((betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1).map (fun u : ℝ ↦ -Real.log u)) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let ψ : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun q ↦ (fun i ↦ -Real.log (q.1 i), Real.log q.2)
  have hψ : Measurable ψ := by fun_prop
  have hmap :
      ((Measure.pi fun i : Fin n ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1).prod
          (gammaMeasure ((n + 1 : ℕ) : ℝ) 1)).map ψ =
        (Measure.pi fun i : Fin n ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ)).prod
          ((gammaMeasure ((n + 1 : ℕ) : ℝ) 1).map Real.log) := by
    have hpi : (Measure.pi fun i : Fin n ↦ betaMeasure ((i.1 + 1 : ℕ) : ℝ) 1).map
        (fun r i ↦ -Real.log (r i)) =
        Measure.pi fun i : Fin n ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ) := by
      rw [Measure.pi_map_pi (f := fun (_ : Fin n) (u : ℝ) ↦ -Real.log u) (fun _ ↦ by fun_prop)]
      congr 1
      funext i
      exact map_neg_log_betaMeasure_one (by positivity)
    rw [show ψ = Prod.map (fun r : Fin n → ℝ ↦ fun i ↦ -Real.log (r i)) Real.log from rfl,
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_log, hpi]
  have hpush := (hasLaw_map hψ.aemeasurable).fun_comp (hasLaw_arrival_div_succ_prod hindep hlaw n)
  rw [hmap] at hpush
  refine hpush.congr ?_
  filter_upwards [ae_pos_arrival_succ (hlaw 0)] with ω hω
  refine Prod.ext (funext fun i ↦ ?_) rfl
  simp only [ψ]
  rw [Real.log_div (hω i.1).ne' (hω (i.1 + 1)).ne']
  ring

/-- Marginal exponential law of `Real.log (arrival T (k + 2)) - Real.log (arrival T (k + 1))`:
`expMeasure (k + 1)`. -/
theorem hasLaw_log_arrival_sub_log_arrival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) (k : ℕ) :
    HasLaw (fun ω ↦ Real.log (arrival T (k + 2) ω : ℝ) - Real.log (arrival T (k + 1) ω : ℝ))
      (expMeasure ((k + 1 : ℕ) : ℝ)) P := by
  let _ (i : Fin (k + 1)) : IsProbabilityMeasure (expMeasure ((i.1 + 1 : ℕ) : ℝ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure (gammaMeasure ((k + 2 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let _ : IsProbabilityMeasure ((gammaMeasure ((k + 2 : ℕ) : ℝ) 1).map Real.log) :=
    ⟨by rw [Measure.map_apply measurable_log MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hproj : HasLaw (fun q : (Fin (k + 1) → ℝ) × ℝ ↦ q.1 (Fin.last k))
      (expMeasure ((k + 1 : ℕ) : ℝ))
      ((Measure.pi fun i : Fin (k + 1) ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ)).prod
        ((gammaMeasure ((k + 2 : ℕ) : ℝ) 1).map Real.log)) := by
    have hmp := (measurePreserving_eval (fun i : Fin (k + 1) ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ))
      (Fin.last k)).comp (measurePreserving_fst
        (μ := Measure.pi fun i : Fin (k + 1) ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ))
        (ν := (gammaMeasure ((k + 2 : ℕ) : ℝ) 1).map Real.log))
    exact hmp.hasLaw
  simpa using hproj.fun_comp (hasLaw_log_arrival_sub_and_log_arrival_prod hindep hlaw (k + 1))

/-- Mutual independence of the logarithmic arrival spacings
`k ↦ Real.log (arrival T (k + 2) ω) - Real.log (arrival T (k + 1) ω)`. -/
theorem iIndepFun_log_arrival_sub_log_arrival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) :
    iIndepFun (fun k ω ↦
      Real.log (arrival T (k + 2) ω : ℝ) - Real.log (arrival T (k + 1) ω : ℝ)) P := by
  classical
  let D : ℕ → Ω → ℝ := fun k ω ↦
    Real.log (arrival T (k + 2) ω : ℝ) - Real.log (arrival T (k + 1) ω : ℝ)
  have hT_aem : ∀ j, AEMeasurable (T j) P := fun j ↦ aemeasurable_of_hasLaw_coe_nnreal (hlaw j)
  have hD_aem : ∀ k, AEMeasurable (D k) P := fun k ↦
    ((measurable_coe_nnreal_real.comp_aemeasurable (aemeasurable_arrival hT_aem _)).log).sub
      ((measurable_coe_nnreal_real.comp_aemeasurable (aemeasurable_arrival hT_aem _)).log)
  rw [iIndepFun_iff_finset]
  intro s
  let m : ℕ := s.sup id + 1
  have hm : ∀ k ∈ s, k < m := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  let _ (i : Fin m) : IsProbabilityMeasure (expMeasure ((i.1 + 1 : ℕ) : ℝ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure (gammaMeasure ((m + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let _ : IsProbabilityMeasure ((gammaMeasure ((m + 1 : ℕ) : ℝ) 1).map Real.log) :=
    ⟨by rw [Measure.map_apply measurable_log MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hfst := (measurePreserving_fst (μ := Measure.pi fun i : Fin m ↦
    expMeasure ((i.1 + 1 : ℕ) : ℝ))
    (ν := (gammaMeasure ((m + 1 : ℕ) : ℝ) 1).map Real.log)).hasLaw.fun_comp
    (hasLaw_log_arrival_sub_and_log_arrival_prod hindep hlaw m)
  have hmap_pi : P.map (fun ω (i : Fin m) ↦ D i.1 ω) =
      Measure.pi fun i : Fin m ↦ P.map (D i.1) := by
    rw [hfst.map_eq]
    congr 1
    funext i
    exact (hasLaw_log_arrival_sub_log_arrival hindep hlaw i.1).map_eq.symm
  have hind_m : iIndepFun (fun (i : Fin m) ω ↦ D i.1 ω) P :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin m ↦ hD_aem i.1)).mpr hmap_pi
  exact hind_m.precomp (g := fun i : s ↦ (⟨i.1, hm i.1 i.2⟩ : Fin m))
    (fun a b h ↦ Subtype.ext (by simpa using congrArg Fin.val h))

/-- Independence between the cumulative log-spacing sum
`∑ i ∈ Finset.range k, (log τ_{i+2} - log τ_{i+1})` and `log τ_{k+1}`. -/
theorem indepFun_sum_log_arrival_sub_log_arrival_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) (k : ℕ) :
    IndepFun
      (fun ω ↦ ∑ i ∈ Finset.range k,
        (Real.log (arrival T (i + 2) ω : ℝ) - Real.log (arrival T (i + 1) ω : ℝ)))
      (fun ω ↦ Real.log (arrival T (k + 1) ω : ℝ)) P := by
  let _ (i : Fin k) : IsProbabilityMeasure (expMeasure ((i.1 + 1 : ℕ) : ℝ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure (gammaMeasure ((k + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let _ : IsProbabilityMeasure ((gammaMeasure ((k + 1 : ℕ) : ℝ) 1).map Real.log) :=
    ⟨by rw [Measure.map_apply measurable_log MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hjoint := hasLaw_log_arrival_sub_and_log_arrival_prod hindep hlaw k
  have hsum_law : HasLaw
      (fun ω ↦ ∑ i ∈ Finset.range k,
        (Real.log (arrival T (i + 2) ω : ℝ) - Real.log (arrival T (i + 1) ω : ℝ)))
      ((Measure.pi fun i : Fin k ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ)).map
        (fun v : Fin k → ℝ ↦ ∑ i : Fin k, v i)) P := by
    have hcomp := (hasLaw_map (P := (Measure.pi fun i : Fin k ↦
      expMeasure ((i.1 + 1 : ℕ) : ℝ)).prod ((gammaMeasure ((k + 1 : ℕ) : ℝ) 1).map Real.log))
      (X := fun q : (Fin k → ℝ) × ℝ ↦ ∑ i : Fin k, q.1 i) (by fun_prop)).fun_comp hjoint
    have hmap_eq : ((Measure.pi fun i : Fin k ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ)).prod
        ((gammaMeasure ((k + 1 : ℕ) : ℝ) 1).map Real.log)).map
        (fun q : (Fin k → ℝ) × ℝ ↦ ∑ i : Fin k, q.1 i) =
        (Measure.pi fun i : Fin k ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ)).map
          (fun v : Fin k → ℝ ↦ ∑ i : Fin k, v i) := by
      rw [show (fun q : (Fin k → ℝ) × ℝ ↦ ∑ i : Fin k, q.1 i) =
        (fun v : Fin k → ℝ ↦ ∑ i : Fin k, v i) ∘ Prod.fst from rfl,
        ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul]
    rw [hmap_eq] at hcomp
    refine hcomp.congr (ae_of_all _ fun ω ↦ ?_)
    exact (Fin.sum_univ_eq_sum_range (fun i ↦
      Real.log (arrival T (i + 2) ω : ℝ) - Real.log (arrival T (i + 1) ω : ℝ)) k).symm
  have hlog_law : HasLaw (fun ω ↦ Real.log (arrival T (k + 1) ω : ℝ))
      ((gammaMeasure ((k + 1 : ℕ) : ℝ) 1).map Real.log) P :=
    measurePreserving_snd.hasLaw.fun_comp hjoint
  rw [indepFun_iff_hasLaw_prodMk_prod hsum_law hlog_law]
  have hmap_pair : (fun ω ↦
      (∑ i ∈ Finset.range k,
          (Real.log (arrival T (i + 2) ω : ℝ) - Real.log (arrival T (i + 1) ω : ℝ)),
        Real.log (arrival T (k + 1) ω : ℝ))) =
      Prod.map (fun v : Fin k → ℝ ↦ ∑ i : Fin k, v i) id ∘
        (fun ω ↦ (fun i : Fin k ↦
          Real.log (arrival T (i.1 + 2) ω : ℝ) - Real.log (arrival T (i.1 + 1) ω : ℝ),
        Real.log (arrival T (k + 1) ω : ℝ))) := by
    funext ω
    refine Prod.ext ?_ rfl
    exact (Fin.sum_univ_eq_sum_range (fun i ↦
      Real.log (arrival T (i + 2) ω : ℝ) - Real.log (arrival T (i + 1) ω : ℝ)) k).symm
  have hprod_eq :
      ((Measure.pi fun i : Fin k ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ)).map
          (fun v : Fin k → ℝ ↦ ∑ i : Fin k, v i)).prod
        ((gammaMeasure ((k + 1 : ℕ) : ℝ) 1).map Real.log) =
      ((Measure.pi fun i : Fin k ↦ expMeasure ((i.1 + 1 : ℕ) : ℝ)).prod
          ((gammaMeasure ((k + 1 : ℕ) : ℝ) 1).map Real.log)).map
        (Prod.map (fun v : Fin k → ℝ ↦ ∑ i : Fin k, v i) id) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  rw [hmap_pair, hprod_eq]
  exact (hasLaw_map (by fun_prop)).fun_comp hjoint

private lemma memLp_comp_hasLaw {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup F] {P : Measure Ω} {μ : Measure E} {X : Ω → E} {f : E → F}
    {p : ℝ≥0∞} (hX : HasLaw X μ P) (hf : MemLp f p μ) :
    MemLp (f ∘ X) p P := by
  have hf' : MemLp f p (P.map X) := hX.map_eq.symm ▸ hf
  exact (memLp_map_measure_iff hf'.aestronglyMeasurable hX.aemeasurable).mp hf'

/-- `Real.log (arrival T (k + 1))` belongs to `L²` for every `k : ℕ`. -/
theorem memLp_log_arrival_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) (k : ℕ) :
    MemLp (fun ω ↦ Real.log (arrival T (k + 1) ω : ℝ)) 2 P := by
  let D : ℕ → Ω → ℝ := fun j ω ↦
    Real.log (arrival T (j + 2) ω : ℝ) - Real.log (arrival T (j + 1) ω : ℝ)
  have h1 : MemLp (fun ω ↦ Real.log (arrival T 1 ω : ℝ)) 2 P := by
    have heq : (fun ω ↦ Real.log (arrival T 1 ω : ℝ)) = Real.log ∘ fun ω ↦ (T 0 ω : ℝ) := by
      funext ω
      simp [arrival_succ]
    rw [heq]
    exact memLp_comp_hasLaw (hlaw 0) (TauCeti.Probability.memLp_log_expMeasure one_pos 2)
  have hD : ∀ j, MemLp (D j) 2 P := fun j ↦ by
    simpa [D] using memLp_comp_hasLaw (hasLaw_log_arrival_sub_log_arrival hindep hlaw j)
      (TauCeti.Probability.memLp_id_expMeasure (r := ((j + 1 : ℕ) : ℝ)) (by positivity))
  have hS : MemLp (fun ω ↦ ∑ j ∈ Finset.range k, D j ω) 2 P := by
    rw [show (fun ω ↦ ∑ j ∈ Finset.range k, D j ω) = ∑ j ∈ Finset.range k, D j by ext; simp]
    exact memLp_finsetSum' _ fun j _ ↦ hD j
  refine MemLp.ae_eq ?_ (h1.add hS)
  filter_upwards with ω
  simp only [Pi.add_apply, D, Finset.sum_range_sub (fun j ↦ Real.log (arrival T (j + 1) ω : ℝ)) k,
    zero_add]
  ring

/-- Exact expectation of `Real.log (arrival T (k + 1))`:
`∫ ω, Real.log (arrival T (k + 1) ω : ℝ) ∂P = -Real.eulerMascheroniConstant + (harmonic k : ℝ)`. -/
theorem integral_log_arrival_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) (k : ℕ) :
    ∫ ω, Real.log (arrival T (k + 1) ω : ℝ) ∂P =
      -Real.eulerMascheroniConstant + (harmonic k : ℝ) := by
  let D : ℕ → Ω → ℝ := fun j ω ↦
    Real.log (arrival T (j + 2) ω : ℝ) - Real.log (arrival T (j + 1) ω : ℝ)
  have h1_int : Integrable (fun ω ↦ Real.log (arrival T 1 ω : ℝ)) P := by
    have heq : (fun ω ↦ Real.log (arrival T 1 ω : ℝ)) = Real.log ∘ fun ω ↦ (T 0 ω : ℝ) := by
      funext ω; simp [arrival_succ]
    rw [heq]
    exact (hlaw 0).integrable_comp (TauCeti.Probability.integrable_log_expMeasure one_pos)
  have hD_int : ∀ j, Integrable (D j) P := fun j ↦
    ((memLp_comp_hasLaw (hasLaw_log_arrival_sub_log_arrival hindep hlaw j)
      (TauCeti.Probability.memLp_id_expMeasure (r := ((j + 1 : ℕ) : ℝ)) (by positivity))).integrable
      one_le_two)
  have hsum_eq : (fun ω ↦ Real.log (arrival T (k + 1) ω : ℝ)) =
      fun ω ↦ Real.log (arrival T 1 ω : ℝ) + ∑ j ∈ Finset.range k, D j ω := by
    funext ω
    simp only [D, Finset.sum_range_sub (fun j ↦ Real.log (arrival T (j + 1) ω : ℝ)) k, zero_add]
    ring
  rw [hsum_eq, integral_add h1_int (MeasureTheory.integrable_finsetSum _ fun j _ ↦ hD_int j),
    integral_finsetSum _ fun j _ ↦ hD_int j]
  have h1_val : ∫ ω, Real.log (arrival T 1 ω : ℝ) ∂P = -Real.eulerMascheroniConstant := by
    have heq : (fun ω ↦ Real.log (arrival T 1 ω : ℝ)) = Real.log ∘ fun ω ↦ (T 0 ω : ℝ) := by
      funext ω; simp [arrival_succ]
    rw [heq, (hlaw 0).integral_comp measurable_log.aestronglyMeasurable,
      TauCeti.Probability.integral_log_expMeasure one_pos, Real.log_one, sub_zero]
  have hD_val (j : ℕ) : ∫ ω, D j ω ∂P = (((j + 1 : ℕ) : ℝ))⁻¹ := by
    have hlawD := hasLaw_log_arrival_sub_log_arrival hindep hlaw j
    simpa [D] using (hlawD.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans
      (TauCeti.Probability.integral_id_expMeasure (r := ((j + 1 : ℕ) : ℝ)) (by positivity))
  simp_rw [h1_val, hD_val, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- Exact trigamma variance of `Real.log (arrival T (k + 1))`:
`Var[fun ω ↦ Real.log (arrival T (k + 1) ω : ℝ); P] =`
`Real.pi ^ 2 / 6 - Harmonic.genHarmonic k 2`. -/
theorem variance_log_arrival_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) (k : ℕ) :
    Var[fun ω ↦ Real.log (arrival T (k + 1) ω : ℝ); P] =
      Real.pi ^ 2 / 6 - Harmonic.genHarmonic k 2 := by
  let D : ℕ → Ω → ℝ := fun j ω ↦
    Real.log (arrival T (j + 2) ω : ℝ) - Real.log (arrival T (j + 1) ω : ℝ)
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, D j ω
  let L : Ω → ℝ := fun ω ↦ Real.log (arrival T (k + 1) ω : ℝ)
  have hL_Lp : MemLp L 2 P := memLp_log_arrival_succ hindep hlaw k
  have hD_Lp : ∀ j, MemLp (D j) 2 P := fun j ↦
    memLp_comp_hasLaw (hasLaw_log_arrival_sub_log_arrival hindep hlaw j)
      (TauCeti.Probability.memLp_id_expMeasure (r := ((j + 1 : ℕ) : ℝ)) (by positivity))
  have hS_Lp : MemLp S 2 P := by
    rw [show S = ∑ j ∈ Finset.range k, D j by ext; simp [S]]
    exact memLp_finsetSum' _ fun j _ ↦ hD_Lp j
  have hL_ind : IndepFun L (-S) P :=
    (indepFun_sum_log_arrival_sub_log_arrival_succ hindep hlaw k).symm.neg_right
  have hsum_eq : (fun ω ↦ Real.log (T 0 ω : ℝ)) = L + (-S) := by
    funext ω
    have ht : S ω = Real.log (arrival T (k + 1) ω : ℝ) - Real.log (arrival T 1 ω : ℝ) := by
      simpa [S, D] using Finset.sum_range_sub (fun j ↦ Real.log (arrival T (j + 1) ω : ℝ)) k
    simp only [Pi.add_apply, Pi.neg_apply, L, ht, arrival_succ, arrival_zero, zero_add]
    ring
  have hvar1 : Var[fun ω ↦ Real.log (T 0 ω : ℝ); P] = Real.pi ^ 2 / 6 := by
    change Var[Real.log ∘ fun ω ↦ (T 0 ω : ℝ); P] = Real.pi ^ 2 / 6
    rw [← variance_map measurable_log.aemeasurable (hlaw 0).aemeasurable, (hlaw 0).map_eq,
      variance_log_expMeasure_one]
  have hvarD (j : ℕ) : Var[D j; P] = ((((j + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    have hlawD := hasLaw_log_arrival_sub_log_arrival hindep hlaw j
    change Var[id ∘ D j; P] = _
    rw [← variance_map measurable_id.aemeasurable hlawD.aemeasurable, hlawD.map_eq,
      TauCeti.Probability.variance_id_expMeasure (r := ((j + 1 : ℕ) : ℝ)) (by positivity)]
  have hvarS : Var[S; P] = Harmonic.genHarmonic k 2 := by
    have hind_D := iIndepFun_log_arrival_sub_log_arrival hindep hlaw
    have hvs : Var[S; P] = ∑ j ∈ Finset.range k, Var[D j; P] := by
      rw [show S = ∑ j ∈ Finset.range k, D j by ext; simp [S]]
      exact IndepFun.variance_sum (fun j _ ↦ hD_Lp j) fun i _ j _ hij ↦ hind_D.indepFun hij
    rw [hvs, Harmonic.genHarmonic_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hvarD j, Real.rpow_neg (by positivity), Real.rpow_two, Nat.cast_add, Nat.cast_one]
  have hadd := hL_ind.variance_add hL_Lp hS_Lp.neg
  rw [← hsum_eq, hvar1, show (-S : Ω → ℝ) = fun ω ↦ -S ω from rfl, variance_fun_neg, hvarS] at hadd
  linarith

/-! ### 3. Almost-Sure Series Convergence and Logarithmic Stability -/

/-- By the Khinchin–Kolmogorov one-series theorem, `Real.log (arrival T (k + 1) ω) - harmonic k`
converges almost surely to a finite limit as `k → ∞`. -/
theorem ae_exists_tendsto_log_arrival_sub_harmonic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k : ℕ ↦ Real.log (arrival T (k + 1) ω : ℝ) - (harmonic k : ℝ))
        atTop (𝓝 L) := by
  let D : ℕ → Ω → ℝ := fun j ω ↦
    Real.log (arrival T (j + 2) ω : ℝ) - Real.log (arrival T (j + 1) ω : ℝ)
  let c : ℕ → ℝ := fun j ↦ (((j + 1 : ℕ) : ℝ))⁻¹
  let e : (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let L0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    e.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun j ω ↦ e fun _ ↦ D j ω - c j
  have hindD := iIndepFun_log_arrival_sub_log_arrival hindep hlaw
  have hindX : iIndepFun X P :=
    hindD.comp (fun j (t : ℝ) ↦ e fun _ ↦ t - c j) (fun j ↦
      e.continuous.measurable.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id.sub_const _))
  have hD_Lp (j : ℕ) : MemLp (D j) 2 P :=
    memLp_comp_hasLaw (hasLaw_log_arrival_sub_log_arrival hindep hlaw j)
      (TauCeti.Probability.memLp_id_expMeasure (r := ((j + 1 : ℕ) : ℝ)) (by positivity))
  have hX_Lp (j : ℕ) : MemLp (X j) 2 P :=
    L0.comp_memLp' ((hD_Lp j).sub (memLp_const (c j)))
  have hD_int (j : ℕ) : ∫ ω, D j ω ∂P = c j := by
    have hlawD := hasLaw_log_arrival_sub_log_arrival hindep hlaw j
    simpa [D, c] using (hlawD.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans
      (TauCeti.Probability.integral_id_expMeasure (r := ((j + 1 : ℕ) : ℝ)) (by positivity))
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂P = 0 := by
    have hsub_int : Integrable (fun ω ↦ D j ω - c j) P :=
      ((hD_Lp j).sub (memLp_const (c j))).integrable one_le_two
    have hcomp := L0.integral_comp_comm hsub_int
    rw [show (fun ω ↦ X j ω) = fun ω ↦ L0 (D j ω - c j) from rfl, hcomp,
      integral_sub ((hD_Lp j).integrable one_le_two) (integrable_const (c j)), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hD_int j, sub_self, map_zero]
  have hX_norm (j : ℕ) (ω : Ω) : ‖X j ω‖ ^ 2 = (D j ω - c j) ^ 2 := by
    have hn : ‖X j ω‖ = |D j ω - c j| := by
      simp [X, e, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [hn, sq_abs]
  have hX_var (j : ℕ) : ∫ ω, ‖X j ω‖ ^ 2 ∂P = ((((j + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    simp_rw [hX_norm j]
    have hlawD := hasLaw_log_arrival_sub_log_arrival hindep hlaw j
    have hv := variance_eq_integral (hD_Lp j).aemeasurable (μ := P)
    rw [hD_int j] at hv
    rw [← hv]
    change Var[id ∘ D j; P] = _
    rw [← variance_map measurable_id.aemeasurable hlawD.aemeasurable, hlawD.map_eq,
      TauCeti.Probability.variance_id_expMeasure (r := ((j + 1 : ℕ) : ℝ)) (by positivity)]
  have hsum : Summable (fun j : ℕ ↦ ∫ ω, ‖X j ω‖ ^ 2 ∂P) := by
    simp_rw [hX_var]
    have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  filter_upwards [ae_exists_tendsto_sum_range_of_summable_norm_sq hindX hX_Lp hX_mean hsum]
    with ω ⟨S, hS⟩
  have hcoord : Tendsto (fun k ↦ (∑ j ∈ Finset.range k, X j ω) 0) atTop (𝓝 (S 0)) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto S |>.comp hS
  refine ⟨Real.log (arrival T 1 ω : ℝ) + S 0, ?_⟩
  have hconst := tendsto_const_nhds (x := Real.log (arrival T 1 ω : ℝ)) |>.add hcoord
  refine hconst.congr fun k ↦ ?_
  have hsum0 : (∑ j ∈ Finset.range k, X j ω) 0 =
      ∑ j ∈ Finset.range k, (D j ω - c j) := by
    simp [X, e]
  rw [hsum0, Finset.sum_sub_distrib, show ∑ j ∈ Finset.range k, c j = (harmonic k : ℝ) by
    simp [c, harmonic],
    show ∑ j ∈ Finset.range k, D j ω =
      Real.log (arrival T (k + 1) ω : ℝ) - Real.log (arrival T 1 ω : ℝ) by
    simpa [D] using Finset.sum_range_sub (fun j ↦ Real.log (arrival T (j + 1) ω : ℝ)) k]
  ring

/-- Almost surely `Real.log (arrival T (k + 1) ω) - Real.log (k + 1)` converges to a finite
limit as `k → ∞`. -/
theorem ae_exists_tendsto_log_arrival_sub_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k : ℕ ↦ Real.log (arrival T (k + 1) ω : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 L) := by
  filter_upwards [ae_exists_tendsto_log_arrival_sub_harmonic hindep hlaw] with ω ⟨L, hL⟩
  refine ⟨L + Real.eulerMascheroniConstant, ?_⟩
  have hharm : Tendsto (fun k : ℕ ↦ (harmonic k : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.tendsto_harmonic_sub_log_add_one
  exact (hL.add hharm).congr fun k ↦ by ring

/-- Almost surely `Real.log (arrival T (k + 1) ω) - Real.log (k + 1) → 0` as `k → ∞`. -/
theorem ae_tendsto_log_arrival_sub_log_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ Real.log (arrival T (k + 1) ω : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hmean : (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal = 1 := by
    have hm := (hlaw 0).integral_eq.trans (TauCeti.Probability.integral_id_expMeasure one_pos)
    have hnn : 0 ≤ᵐ[P] fun ω ↦ (T 0 ω : ℝ) := ae_of_all _ fun ω ↦ (T 0 ω).coe_nonneg
    have hlt := integral_eq_lintegral_of_nonneg_ae hnn (hlaw 0).aemeasurable.aestronglyMeasurable
    simp only [ENNReal.ofReal_coe_nnreal] at hlt
    rw [hm, inv_one] at hlt
    rw [ENNReal.toReal_inv, ← hlt, inv_one]
  have hslln := TauCeti.Probability.ae_tendsto_natCast_div_arrival
    (fun i j hij ↦ hindep.indepFun hij)
    (fun n ↦ (hlaw n).identDistrib_nnreal (hlaw 0))
  rw [hmean] at hslln
  filter_upwards [hslln, ae_pos_arrival_succ (hlaw 0)] with ω hω hpos
  have hshift : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (arrival T (k + 1) ω : ℝ))
      atTop (𝓝 1) :=
    hω.comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun k : ℕ ↦ -Real.log (((k + 1 : ℕ) : ℝ) / (arrival T (k + 1) ω : ℝ)))
      atTop (𝓝 (-Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hshift |>.neg
  rw [Real.log_one, neg_zero] at hlog
  refine hlog.congr fun k ↦ ?_
  rw [Real.log_div (Nat.cast_pos.mpr (Nat.succ_pos k)).ne' (hpos k).ne']
  ring

/-- Almost surely the sequence `|Real.log (arrival T (k + 1) ω) - Real.log (k + 1)|` is bounded
above on `ℕ`. -/
theorem ae_bddAbove_abs_log_arrival_sub_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (fun ω ↦ (T j ω : ℝ)) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, BddAbove
      (Set.range fun k : ℕ ↦
        |Real.log (arrival T (k + 1) ω : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)|) := by
  filter_upwards [ae_exists_tendsto_log_arrival_sub_log hindep hlaw] with ω ⟨L, hL⟩
  exact ((hL.norm).bddAbove_range)

end PaperLib.ProbabilityTheory
