module

public import PaperLib.Probability.Distributions.PoissonDirichlet.Defs
public import PaperLib.Probability.Distributions.PoissonDirichlet.LevyTail
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.PointProcess.EpigraphExploration
import PaperLib.Probability.RandomMeasure.CompletelyRandom
import PaperLib.Probability.SpinGlassConformalKPZ.ParetoIntegral
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Poisson–Kingman Distributions, Exponential-Renewal PRMs, and Ferguson's Gamma Representation

Series representations of Poisson–Kingman mass partitions from unit-rate exponential arrival
epochs, Poisson random measure (PRM) representations via Lévy tail inverses and independent
marks, and Ferguson's Gamma-process representation establishing
$\mathrm{PK}(L_{\mathrm{ga}, \theta}) = \mathrm{PD}(0, \theta)$:

1. **Exponential arrival epochs and Poisson–Kingman distributions**: cumulative exponential
   arrivals `expArrival e n = ∑ k ∈ Finset.range (n + 1), max (e k) 0`, normalized weights
   `poissonKingmanWeight L e`, and the Poisson–Kingman distribution `poissonKingmanLaw L`,
   together with almost-sure simplex support and strict antitonicity.
2. **Exponential-renewal and marked PRMs**: `isPoissonRandomMeasure_expArrival`, pushforward
   `isPoissonRandomMeasure_levyTailInv_expArrival` to `levyTailMeasure L`, and independent i.i.d.
   marking `isPoissonRandomMeasure_marked_levyTailInv_expArrival` with intensity
   `H.prod (levyTailMeasure L)`.
3. **Ferguson's Gamma-process representation**: exact Laplace functional
   `(1 + lam) ^ (-(θ * H.real A))` via the Frullani integral
   `lintegral_one_sub_exp_gammaLevyTail`, Gamma marginals, disjoint-set independence,
   `IsDirichletProcess` for the normalized weights, and
   `poissonKingmanLaw (gammaLevyTail θ) = poissonDirichletLaw 0 θ`.

## Main declarations

- `PaperLib.ProbabilityTheory.expArrival`, `PaperLib.ProbabilityTheory.expArrival_def`,
  `PaperLib.ProbabilityTheory.hasLaw_expArrival_gammaMeasure`,
  `PaperLib.ProbabilityTheory.ae_tendsto_expArrival_atTop`,
  `PaperLib.ProbabilityTheory.ae_strictMono_expArrival`,
  `PaperLib.ProbabilityTheory.ae_tendsto_expArrival_div_atTop`
- `PaperLib.ProbabilityTheory.poissonKingmanWeight`,
  `PaperLib.ProbabilityTheory.poissonKingmanWeight_def`,
  `PaperLib.ProbabilityTheory.poissonKingmanLaw`,
  `PaperLib.ProbabilityTheory.poissonKingmanLaw_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_poissonKingmanLaw`,
  `PaperLib.ProbabilityTheory.ae_mem_infiniteSimplex_poissonKingmanLaw`,
  `PaperLib.ProbabilityTheory.ae_strictAnti_poissonKingmanLaw`
- `PaperLib.ProbabilityTheory.isPoissonRandomMeasure_expArrival`,
  `PaperLib.ProbabilityTheory.isPoissonRandomMeasure_levyTailInv_expArrival`,
  `PaperLib.ProbabilityTheory.isPoissonRandomMeasure_marked_levyTailInv_expArrival`
- `PaperLib.ProbabilityTheory.lintegral_one_sub_exp_gammaLevyTail`,
  `PaperLib.ProbabilityTheory.integral_one_sub_exp_gammaLevyTail`,
  `PaperLib.ProbabilityTheory.poissonKingmanGammaProcess`,
  `PaperLib.ProbabilityTheory.laplaceFunctional_poissonKingmanGammaProcess_indicator`,
  `PaperLib.ProbabilityTheory.hasLaw_poissonKingmanGammaProcess_real_apply`,
  `PaperLib.ProbabilityTheory.iIndepFun_poissonKingmanGammaProcess_real_apply`,
  `PaperLib.ProbabilityTheory.isDirichletProcess_poissonKingmanWeight_gammaLevyTail`,
  `PaperLib.ProbabilityTheory.poissonKingmanLaw_gammaLevyTail`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Exponential arrival epochs and Poisson–Kingman distributions -/

section ExpArrivalAndPoissonKingman

/-- Cumulative exponential arrival epoch $\Gamma_{n+1}(e) = \sum_{k=0}^n \max(e_k, 0)$ for a
sequence `e : ℕ → ℝ` of nonnegative waiting times. -/
def expArrival (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), max (e k) 0

/-- Defining equation for `PaperLib.ProbabilityTheory.expArrival`. -/
theorem expArrival_def (e : ℕ → ℝ) (n : ℕ) :
    expArrival e n = ∑ k ∈ Finset.range (n + 1), max (e k) 0 := by rfl

@[simp, grind =]
theorem expArrival_zero (e : ℕ → ℝ) : expArrival e 0 = max (e 0) 0 := by
  simp [expArrival_def]

@[simp, grind =]
theorem expArrival_succ (e : ℕ → ℝ) (n : ℕ) :
    expArrival e (n + 1) = expArrival e n + max (e (n + 1)) 0 := by
  simp [expArrival_def, Finset.sum_range_succ]

/-- Every exponential arrival epoch is nonnegative. -/
theorem expArrival_nonneg (e : ℕ → ℝ) (n : ℕ) : 0 ≤ expArrival e n :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- `expArrival e` is monotone in the arrival index `n : ℕ`. -/
theorem monotone_expArrival (e : ℕ → ℝ) : Monotone (expArrival e) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [expArrival_succ]; exact le_add_of_nonneg_right (le_max_right _ _)

/-- On strictly positive increments `∀ k, 0 < e k`, `expArrival e` is strictly increasing. -/
theorem strictMono_expArrival {e : ℕ → ℝ} (he : ∀ k, 0 < e k) : StrictMono (expArrival e) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [expArrival_succ, max_eq_left (he (n + 1)).le]
    exact lt_add_of_pos_right _ (he (n + 1))

/-- On strictly positive increments `∀ k, 0 < e k`, every arrival epoch `expArrival e n` is
strictly positive. -/
theorem expArrival_pos {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (n : ℕ) : 0 < expArrival e n :=
  (by simpa [max_eq_left (he 0).le] using he 0 : 0 < expArrival e 0).trans_le
    (monotone_expArrival e (Nat.zero_le n))

/-- Borel measurability of `e ↦ expArrival e n` on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_expArrival (n : ℕ) : Measurable fun e : ℕ → ℝ ↦ expArrival e n :=
  Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
    (measurable_pi_apply k).sup measurable_const

/-- Joint product Borel measurability of `expArrival : (ℕ → ℝ) → (ℕ → ℝ)`. -/
@[fun_prop]
theorem measurable_expArrival_pi : Measurable expArrival :=
  measurable_pi_iff.mpr measurable_expArrival

private def expNNRealIncrement (k : ℕ) (e : ℕ → ℝ) : ℝ≥0 :=
  Real.toNNReal (e k)

private lemma measurable_expNNRealIncrement (k : ℕ) : Measurable (expNNRealIncrement k) :=
  measurable_real_toNNReal.comp (measurable_pi_apply k)

private lemma isProbabilityMeasure_expOne : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_gammaMeasure one_pos one_pos

private lemma iIndepFun_expNNRealIncrement :
    _root_.ProbabilityTheory.iIndepFun expNNRealIncrement
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  exact (iIndepFun_eval_infinitePi fun _ : ℕ ↦ expMeasure 1).comp
    (fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)

private lemma hasLaw_expNNRealIncrement (k : ℕ) :
    HasLaw (fun e : ℕ → ℝ ↦ (expNNRealIncrement k e : ℝ)) (expMeasure (1 : ℝ≥0))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  have heval : HasLaw (fun e : ℕ → ℝ ↦ e k) (expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).hasLaw
  have hpos : ∀ᵐ e ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1), 0 < e k :=
    ae_pos_of_hasLaw_expMeasure heval
  simpa using heval.congr (hpos.mono fun e he ↦ by
    simp [expNNRealIncrement, Real.coe_toNNReal _ he.le])

private lemma expArrival_eq_coe_arrival (e : ℕ → ℝ) (n : ℕ) :
    expArrival e n = (arrival expNNRealIncrement (n + 1) e : ℝ) := by
  rw [expArrival_def, arrival_def, NNReal.coe_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (Real.coe_toNNReal' (e k)).symm

/-- Under i.i.d. unit-rate exponential increments, the `(n + 1)`-st arrival `expArrival e n` has
the Erlang/Gamma distribution `gammaMeasure ((n : ℝ) + 1) 1`. -/
theorem hasLaw_expArrival_gammaMeasure (n : ℕ) :
    HasLaw (fun e : ℕ → ℝ ↦ expArrival e n) (gammaMeasure ((n : ℝ) + 1) 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
  have h := hasLaw_arrival_gammaMeasure iIndepFun_expNNRealIncrement hasLaw_expNNRealIncrement
    (Nat.succ_ne_zero n)
  simpa only [expArrival_eq_coe_arrival, Nat.cast_succ, NNReal.coe_one] using h

/-- Almost surely under `Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`, `expArrival e n → +∞`. -/
theorem ae_tendsto_expArrival_atTop :
    ∀ᵐ e ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1), Tendsto (expArrival e) atTop atTop := by
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_expNNRealIncrement
    hasLaw_expNNRealIncrement] with e he
  exact (NNReal.tendsto_coe_atTop.mpr (he.comp (tendsto_add_atTop_nat 1))).congr fun n ↦
    (expArrival_eq_coe_arrival e n).symm

/-- Almost surely under `Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`, every coordinate `e k` is
strictly positive. -/
theorem ae_pos_expArrival :
    ∀ᵐ e ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1), ∀ k : ℕ, 0 < e k := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  exact ae_all_iff.mpr fun k ↦ ae_pos_of_hasLaw_expMeasure
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).hasLaw

/-- Almost surely under `Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`, `expArrival e` is strictly
increasing. -/
theorem ae_strictMono_expArrival :
    ∀ᵐ e ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1), StrictMono (expArrival e) :=
  ae_pos_expArrival.mono fun _ ↦ strictMono_expArrival

/-- **Strong law of large numbers for exponential arrival epochs.** Almost surely under
`Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`, `expArrival e n / (n + 1) → 1` as `n → ∞`. -/
theorem ae_tendsto_expArrival_div_atTop :
    ∀ᵐ e ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1),
      Tendsto (fun n : ℕ ↦ expArrival e n / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  have hslln := ae_tendsto_renewalCountNat_div_of_expMeasure
    (fun _ _ hij ↦ iIndepFun_expNNRealIncrement.indepFun hij) hasLaw_expNNRealIncrement
  have harr := ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_expNNRealIncrement
    hasLaw_expNNRealIncrement
  filter_upwards [hslln, harr] with e he_slln he_arr
  rw [NNReal.coe_one] at he_slln
  have he_succ : Tendsto (fun n : ℕ ↦ arrival expNNRealIncrement (n + 1) e) atTop atTop :=
    he_arr.comp (tendsto_add_atTop_nat 1)
  have hrecip : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / expArrival e n) atTop (𝓝 1) := by
    let u : ℕ → ℝ≥0 := fun n ↦ arrival expNNRealIncrement (n + 1) e - 1
    have hu_top : Tendsto u atTop atTop := Filter.tendsto_atTop.mpr fun b ↦
      (he_succ.eventually_ge_atTop (b + 1)).mono fun n hn ↦
        le_tsub_of_add_le_right (by simpa [add_comm] using hn)
    have hlow : Tendsto (fun n : ℕ ↦
        ((renewalCountNat expNNRealIncrement (u n) e : ℝ) / (u n : ℝ)) *
          ((u n : ℝ) / (arrival expNNRealIncrement (n + 1) e : ℝ))) atTop (𝓝 1) := by
      have hinv0 : Tendsto (fun n : ℕ ↦ (arrival expNNRealIncrement (n + 1) e : ℝ)⁻¹)
          atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr he_succ)
      have h2 : Tendsto (fun n : ℕ ↦
          (u n : ℝ) / (arrival expNNRealIncrement (n + 1) e : ℝ)) atTop (𝓝 1) := by
        refine (by simpa using tendsto_const_nhds.sub hinv0 :
          Tendsto (fun n : ℕ ↦ 1 - (arrival expNNRealIncrement (n + 1) e : ℝ)⁻¹)
            atTop (𝓝 1)).congr' ?_
        filter_upwards [he_succ.eventually_ge_atTop 1] with n hn
        have ht : (0 : ℝ) < (arrival expNNRealIncrement (n + 1) e : ℝ) := by
          exact_mod_cast (zero_lt_one.trans_le hn)
        dsimp only [u]; rw [NNReal.coe_sub hn, NNReal.coe_one, sub_div, div_self ht.ne', one_div]
      simpa only [Function.comp_apply, mul_one] using (he_slln.comp hu_top).mul h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (he_slln.comp he_succ) ?_ ?_
    · filter_upwards [he_succ.eventually_gt_atTop 1] with n hn
      have ht : (0 : ℝ) < (arrival expNNRealIncrement (n + 1) e : ℝ) := by
        exact_mod_cast (zero_lt_one.trans hn)
      have hlt : renewalCountNat expNNRealIncrement (u n) e < n + 1 := by
        by_contra! hge
        exact (tsub_lt_self (zero_lt_one.trans hn) zero_lt_one).not_ge
          ((le_renewalCountNat_iff he_arr).mp hge)
      have hle : (renewalCountNat expNNRealIncrement (u n) e : ℝ) ≤ (n : ℝ) + 1 := by
        have hle_n : (renewalCountNat expNNRealIncrement (u n) e : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp hlt
        linarith
      rw [expArrival_eq_coe_arrival]
      rcases eq_or_ne (u n) 0 with hu0 | hune
      · rw [hu0]; simp only [NNReal.coe_zero, zero_div, mul_zero]; positivity
      · have hur : (0 : ℝ) < (u n : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hune)
        rw [div_mul_div_cancel₀ hur.ne']; exact div_le_div_of_nonneg_right hle ht.le
    · filter_upwards [he_succ.eventually_gt_atTop 0] with n hn
      have ht : (0 : ℝ) < (arrival expNNRealIncrement (n + 1) e : ℝ) := by exact_mod_cast hn
      have hge : (n : ℝ) + 1 ≤
          (renewalCountNat expNNRealIncrement (arrival expNNRealIncrement (n + 1) e) e : ℝ) := by
        exact_mod_cast (le_renewalCountNat_iff he_arr).mpr le_rfl
      rw [expArrival_eq_coe_arrival]; exact div_le_div_of_nonneg_right hge ht.le
  refine (by simpa using hrecip.inv₀ one_ne_zero :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / expArrival e n)⁻¹) atTop (𝓝 1)).congr' ?_
  filter_upwards [he_succ.eventually_gt_atTop 0] with _ _; rw [inv_div]

private lemma measurable_tsum_nonneg {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n x, 0 ≤ f n x) :
    Measurable fun x ↦ ∑' n, f n x := by
  have heq : (fun x ↦ ∑' n, f n x) = fun x ↦ (∑' n : ℕ, ENNReal.ofReal (f n x)).toReal := by
    ext x
    by_cases hs : Summable fun n ↦ f n x
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf0 n x) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ hf0 n x)]
    · rw [tsum_eq_zero_of_not_summable hs]
      have htop : (∑' n : ℕ, ENNReal.ofReal (f n x)) = ∞ := by
        by_contra hnt
        have hst := ENNReal.summable_toReal hnt
        simp only [ENNReal.toReal_ofReal (hf0 _ _)] at hst; exact hs hst
      simp [htop]
  rw [heq]
  exact ENNReal.measurable_toReal.comp <| Measurable.tsum fun n ↦
    ENNReal.measurable_ofReal.comp (hf n)

/-- Normalized Poisson–Kingman jump weights `L⁻¹(Γ_{m+1}(e)) / ∑_{k ≥ 0} L⁻¹(Γ_{k+1}(e))`
associated to a Lévy tail `L : ℝ → ℝ` and arrival sequence `e : ℕ → ℝ`. -/
def poissonKingmanWeight (L : ℝ → ℝ) (e : ℕ → ℝ) (m : ℕ) : ℝ :=
  levyTailInv L (expArrival e m) / ∑' k, levyTailInv L (expArrival e k)

/-- Defining equation for `PaperLib.ProbabilityTheory.poissonKingmanWeight`. -/
theorem poissonKingmanWeight_def (L : ℝ → ℝ) (e : ℕ → ℝ) (m : ℕ) :
    poissonKingmanWeight L e m =
      levyTailInv L (expArrival e m) / ∑' k, levyTailInv L (expArrival e k) := by rfl

/-- Nonnegativity of `poissonKingmanWeight L e m` for any Lévy tail `L`. -/
theorem poissonKingmanWeight_nonneg {L : ℝ → ℝ} (hL : IsLevyTail L) (e : ℕ → ℝ) (m : ℕ) :
    0 ≤ poissonKingmanWeight L e m :=
  div_nonneg (hL.levyTailInv_nonneg _) (tsum_nonneg fun _ ↦ hL.levyTailInv_nonneg _)

/-- Coordinate Borel measurability of `e ↦ poissonKingmanWeight L e m` for a Lévy tail `L`. -/
@[fun_prop]
theorem measurable_poissonKingmanWeight {L : ℝ → ℝ} (hL : IsLevyTail L) (m : ℕ) :
    Measurable fun e : ℕ → ℝ ↦ poissonKingmanWeight L e m :=
  (hL.measurable_levyTailInv.comp (measurable_expArrival m)).div
    (measurable_tsum_nonneg (fun k ↦ hL.measurable_levyTailInv.comp (measurable_expArrival k))
      fun _ _ ↦ hL.levyTailInv_nonneg _)

/-- Joint product Borel measurability of `poissonKingmanWeight L : (ℕ → ℝ) → (ℕ → ℝ)`. -/
@[fun_prop]
theorem measurable_poissonKingmanWeight_pi {L : ℝ → ℝ} (hL : IsLevyTail L) :
    Measurable (poissonKingmanWeight L) :=
  measurable_pi_iff.mpr (measurable_poissonKingmanWeight hL)

/-- On positive increments `∀ k, 0 < e k` with summable jumps `∑ L⁻¹(Γ_{k+1}(e)) < ∞`,
`poissonKingmanWeight L e` lies in `infiniteSimplex`. -/
theorem poissonKingmanWeight_mem_infiniteSimplex {L : ℝ → ℝ} (hL : IsLevyTail L) {e : ℕ → ℝ}
    (he : ∀ k, 0 < e k) (hsum : Summable fun k : ℕ ↦ levyTailInv L (expArrival e k)) :
    poissonKingmanWeight L e ∈ infiniteSimplex := by
  let S : ℝ := ∑' k, levyTailInv L (expArrival e k)
  have hS_pos : 0 < S :=
    hsum.tsum_pos (fun k ↦ hL.levyTailInv_nonneg _) 0 (hL.levyTailInv_pos (expArrival_pos he 0))
  rw [mem_infiniteSimplex_iff]
  refine ⟨poissonKingmanWeight_nonneg hL e, ?_⟩
  have hhas : HasSum (fun m ↦ levyTailInv L (expArrival e m) / S) (S / S) :=
    hsum.hasSum.div_const S
  rwa [div_self hS_pos.ne'] at hhas

/-- On positive increments `∀ k, 0 < e k` with summable jumps `∑ L⁻¹(Γ_{k+1}(e)) < ∞`,
`poissonKingmanWeight L e` is strictly decreasing in `m : ℕ`. -/
theorem strictAnti_poissonKingmanWeight {L : ℝ → ℝ} (hL : IsLevyTail L) {e : ℕ → ℝ}
    (he : ∀ k, 0 < e k) (hsum : Summable fun k : ℕ ↦ levyTailInv L (expArrival e k)) :
    StrictAnti (poissonKingmanWeight L e) := by
  let S : ℝ := ∑' k, levyTailInv L (expArrival e k)
  have hS_pos : 0 < S :=
    hsum.tsum_pos (fun k ↦ hL.levyTailInv_nonneg _) 0 (hL.levyTailInv_pos (expArrival_pos he 0))
  intro m n hmn
  exact div_lt_div_of_pos_right
    (hL.strictAntiOn_levyTailInv (expArrival_pos he m) (expArrival_pos he n)
      (strictMono_expArrival he hmn)) hS_pos

/-- **Poisson–Kingman distribution** $\mathrm{PK}(L)$ on `ℕ → ℝ`, defined as the law of
`poissonKingmanWeight L` under i.i.d. unit-rate exponential waiting times. -/
def poissonKingmanLaw (L : ℝ → ℝ) : Measure (ℕ → ℝ) :=
  (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (poissonKingmanWeight L)

/-- Defining equation for `PaperLib.ProbabilityTheory.poissonKingmanLaw`. -/
theorem poissonKingmanLaw_def (L : ℝ → ℝ) :
    poissonKingmanLaw L =
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (poissonKingmanWeight L) := by rfl

/-- For any Lévy tail `L`, `poissonKingmanLaw L` is a probability measure. -/
theorem isProbabilityMeasure_poissonKingmanLaw {L : ℝ → ℝ} (hL : IsLevyTail L) :
    IsProbabilityMeasure (poissonKingmanLaw L) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    fun _ ↦ isProbabilityMeasure_expOne
  exact ⟨by
    rw [poissonKingmanLaw_def,
      Measure.map_apply (measurable_poissonKingmanWeight_pi hL) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

private lemma ae_summable_levyTailInv_expArrival {L : ℝ → ℝ} (hL : IsLevyTail L)
    (hsum : Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1)) :
    ∀ᵐ e ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1),
      Summable fun k : ℕ ↦ levyTailInv L (expArrival e k) := by
  filter_upwards [ae_tendsto_expArrival_div_atTop] with e he
  simpa only [div_one] using hL.summable_levyTailInv_div_of_summable_nat hsum zero_lt_one he

/-- **Almost-sure simplex support of `poissonKingmanLaw L`.** Whenever `IsLevyTail L` and
`∑_{n ≥ 0} L⁻¹(n + 1) < ∞`, `poissonKingmanLaw L` is supported on `infiniteSimplex`. -/
theorem ae_mem_infiniteSimplex_poissonKingmanLaw {L : ℝ → ℝ} (hL : IsLevyTail L)
    (hsum : Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1)) :
    ∀ᵐ w ∂poissonKingmanLaw L, w ∈ infiniteSimplex := by
  rw [poissonKingmanLaw_def]
  refine (ae_map_iff (measurable_poissonKingmanWeight_pi hL).aemeasurable
    measurableSet_infiniteSimplex).mpr ?_
  filter_upwards [ae_pos_expArrival, ae_summable_levyTailInv_expArrival hL hsum] with e he hs
  exact poissonKingmanWeight_mem_infiniteSimplex hL he hs

private lemma measurableSet_strictAnti : MeasurableSet {w : ℕ → ℝ | StrictAnti w} := by
  have heq : {w : ℕ → ℝ | StrictAnti w} =
      ⋂ (m : ℕ) (n : ℕ) (_ : m < n), {w : ℕ → ℝ | w n < w m} := by
    ext w; simp [StrictAnti]
  rw [heq]
  exact .iInter fun m ↦ .iInter fun n ↦ .iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply n) (measurable_pi_apply m)

/-- **Almost-sure strict ordering under `poissonKingmanLaw L`.** Whenever `IsLevyTail L` and
`∑_{n ≥ 0} L⁻¹(n + 1) < ∞`, `poissonKingmanLaw L`-almost every weight sequence is strictly
decreasing. -/
theorem ae_strictAnti_poissonKingmanLaw {L : ℝ → ℝ} (hL : IsLevyTail L)
    (hsum : Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1)) :
    ∀ᵐ w ∂poissonKingmanLaw L, StrictAnti w := by
  rw [poissonKingmanLaw_def]
  refine (ae_map_iff (measurable_poissonKingmanWeight_pi hL).aemeasurable
    measurableSet_strictAnti).mpr ?_
  filter_upwards [ae_pos_expArrival, ae_summable_levyTailInv_expArrival hL hsum] with e he hs
  exact strictAnti_poissonKingmanWeight hL he hs

end ExpArrivalAndPoissonKingman

/-! ### Section 2: Exponential-renewal and marked Poisson random measures -/

section PRMRepresentations

/-- **Unit-rate exponential renewal point process on `(0, ∞)`.** Under i.i.d. unit-rate
exponential inter-arrival times, `e ↦ ∑_{n ≥ 0} δ_{expArrival e n}` is a Poisson random measure
on `ℝ` with intensity `volume.restrict (Ioi 0)`. -/
theorem isPoissonRandomMeasure_expArrival :
    IsPoissonRandomMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (fun e : ℕ → ℝ ↦ Measure.sum fun n : ℕ ↦ Measure.dirac (expArrival e n))
      (volume.restrict (Ioi 0)) := by
  have hmap := (isPoissonRandomMeasure_renewalArrivalMeasure zero_lt_one
    measurable_expNNRealIncrement iIndepFun_expNNRealIncrement hasLaw_expNNRealIncrement).map
    (f := NNReal.toReal) (by fun_prop)
  have hmeas_eq : (fun e : ℕ → ℝ ↦ (renewalArrivalMeasure expNNRealIncrement e).map NNReal.toReal) =
      fun e : ℕ → ℝ ↦ Measure.sum fun n : ℕ ↦ Measure.dirac (expArrival e n) := by
    ext e s hs
    rw [Measure.map_apply (by fun_prop) hs, renewalArrivalMeasure_def,
      Measure.sum_apply _ ((by fun_prop : Measurable NNReal.toReal) hs), Measure.sum_apply _ hs]
    exact tsum_congr fun n ↦ by
      rw [Measure.dirac_apply' _ ((by fun_prop : Measurable NNReal.toReal) hs),
        Measure.dirac_apply' _ hs, expArrival_eq_coe_arrival]; rfl
  have hint_eq : (ENNReal.ofReal 1 • nnvolume).map NNReal.toReal = volume.restrict (Ioi 0) := by
    rw [ENNReal.ofReal_one, one_smul, map_coe_nnvolume]
    exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  rwa [hmeas_eq, hint_eq] at hmap

/-- **Lévy tail-inverse Poisson random measure.** For any Lévy tail `L`, mapping the unit-rate
exponential arrival epochs through `levyTailInv L` yields a Poisson random measure on `ℝ` with
intensity `levyTailMeasure L`. -/
theorem isPoissonRandomMeasure_levyTailInv_expArrival {L : ℝ → ℝ} (hL : IsLevyTail L) :
    IsPoissonRandomMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (fun e : ℕ → ℝ ↦ Measure.sum fun n : ℕ ↦ Measure.dirac (levyTailInv L (expArrival e n)))
      (levyTailMeasure L) := by
  have hmap := isPoissonRandomMeasure_expArrival.map hL.measurable_levyTailInv
  have hmeas_eq :
      (fun e : ℕ → ℝ ↦ (Measure.sum fun n : ℕ ↦ Measure.dirac (expArrival e n)).map
        (levyTailInv L)) =
      fun e : ℕ → ℝ ↦ Measure.sum fun n : ℕ ↦ Measure.dirac (levyTailInv L (expArrival e n)) := by
    ext e s hs
    rw [Measure.map_apply hL.measurable_levyTailInv hs,
      Measure.sum_apply _ (hL.measurable_levyTailInv hs), Measure.sum_apply _ hs]
    exact tsum_congr fun n ↦ by
      rw [Measure.dirac_apply' _ (hL.measurable_levyTailInv hs), Measure.dirac_apply' _ hs]; rfl
  rwa [hmeas_eq, ← levyTailMeasure_def] at hmap

/-- **Marked Lévy tail-inverse Poisson random measure.** Pairing the jump sizes
`levyTailInv L (expArrival e n)` with an independent i.i.d. sequence `ζ : ℕ → E` of
`H`-distributed marks (`[IsProbabilityMeasure H]`) produces a Poisson random measure on `E × ℝ`
with intensity `H.prod (levyTailMeasure L)`. -/
theorem isPoissonRandomMeasure_marked_levyTailInv_expArrival {E : Type*} [MeasurableSpace E]
    (H : Measure E) [IsProbabilityMeasure H] {L : ℝ → ℝ} (hL : IsLevyTail L) :
    IsPoissonRandomMeasure
      ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ H))
      (fun p : (ℕ → ℝ) × (ℕ → E) ↦
        Measure.sum fun n : ℕ ↦ Measure.dirac (p.2 n, levyTailInv L (expArrival p.1 n)))
      (H.prod (levyTailMeasure L)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let P_U := Measure.infinitePi fun _ : ℕ ↦ H
  let P := P_E.prod P_U
  let E' : ℕ → (ℕ → ℝ) × (ℕ → E) → ℝ≥0 := fun n p ↦ expNNRealIncrement n p.1
  let U' : ℕ → (ℕ → ℝ) × (ℕ → E) → E := fun n p ↦ p.2 n
  have hE' : ∀ n, Measurable (E' n) := fun n ↦
    (measurable_expNNRealIncrement n).comp measurable_fst
  have hU' : ∀ n, Measurable (U' n) := fun n ↦ (measurable_pi_apply n).comp measurable_snd
  have hE'_indep : _root_.ProbabilityTheory.iIndepFun E' P := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map hE').mpr ?_
    have hcomp : (fun p : (ℕ → ℝ) × (ℕ → E) ↦ fun n ↦ E' n p) =
        (fun e : ℕ → ℝ ↦ fun n ↦ expNNRealIncrement n e) ∘ Prod.fst := rfl
    rw [hcomp,
      ← Measure.map_map (measurable_pi_iff.mpr measurable_expNNRealIncrement) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul,
      (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_expNNRealIncrement).mp
        iIndepFun_expNNRealIncrement]
    congr 1; ext n
    rw [show E' n = expNNRealIncrement n ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_expNNRealIncrement n) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hE'_law : ∀ n, HasLaw (fun p ↦ (E' n p : ℝ)) (expMeasure 1) P := fun n ↦
    (hasLaw_expNNRealIncrement n).fun_comp MeasureTheory.measurePreserving_fst.hasLaw
  have hU'_indep : _root_.ProbabilityTheory.iIndepFun U' P := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map hU').mpr ?_
    have hcomp : (fun p : (ℕ → ℝ) × (ℕ → E) ↦ fun n ↦ U' n p) = Prod.snd := rfl
    dsimp only [P, P_U]
    rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]
    congr 1; ext n
    rw [show U' n = (fun u : ℕ → E ↦ u n) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply n) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ H) n).map_eq]
  have hU'_law : ∀ n, HasLaw (U' n) H P := fun n ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ H) n).hasLaw.fun_comp
      MeasureTheory.measurePreserving_snd.hasLaw
  have hfst_snd : (Prod.fst : (ℕ → ℝ) × (ℕ → E) → ℕ → ℝ) ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P])
  have hEU' : IndepFun (fun p n ↦ E' n p) (fun p n ↦ U' n p) P :=
    hfst_snd.comp (measurable_pi_iff.mpr measurable_expNNRealIncrement) measurable_id
  have hmk := isPoissonRandomMeasure_markedRenewalArrival hE' hE'_indep hE'_law
    hU' hU'_indep hU'_law hEU'
  let ψ : ℝ≥0 × E → E × ℝ := fun q ↦ (q.2, levyTailInv L (q.1 : ℝ))
  have hψ : Measurable ψ :=
    measurable_snd.prodMk
      (hL.measurable_levyTailInv.comp (measurable_coe_nnreal_real.comp measurable_fst))
  have hmap := hmk.map hψ
  have hmeas_eq : (fun p ↦ (markedRenewalArrivalMeasure E' U' p).map ψ) =
      fun p : (ℕ → ℝ) × (ℕ → E) ↦
        Measure.sum fun n : ℕ ↦ Measure.dirac (p.2 n, levyTailInv L (expArrival p.1 n)) := by
    ext p s hs
    rw [Measure.map_apply hψ hs, markedRenewalArrivalMeasure_def,
      Measure.sum_apply _ (hψ hs), Measure.sum_apply _ hs]
    exact tsum_congr fun n ↦ by
      rw [Measure.dirac_apply' _ (hψ hs), Measure.dirac_apply' _ hs]
      have harg : ψ (arrival E' (n + 1) p, U' n p) =
          (p.2 n, levyTailInv L (expArrival p.1 n)) := by
        simp [ψ, E', U', expArrival_eq_coe_arrival, arrival_def]
      rw [← harg]
      by_cases hmem : ψ (arrival E' (n + 1) p, U' n p) ∈ s <;> simp [hmem]
  have hint_eq : (nnvolume.prod H).map ψ = H.prod (levyTailMeasure L) := by
    have hm_inv : Measurable (fun t : ℝ≥0 ↦ levyTailInv L (t : ℝ)) :=
      hL.measurable_levyTailInv.comp measurable_coe_nnreal_real
    have h3 : (nnvolume.map fun t : ℝ≥0 ↦ levyTailInv L (t : ℝ)) = levyTailMeasure L := by
      change (nnvolume.map (levyTailInv L ∘ NNReal.toReal)) = _
      rw [← Measure.map_map hL.measurable_levyTailInv measurable_coe_nnreal_real,
        map_coe_nnvolume, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, ← levyTailMeasure_def]
    calc (nnvolume.prod H).map ψ
        = ((nnvolume.prod H).map Prod.swap).map
            (Prod.map id fun t : ℝ≥0 ↦ levyTailInv L (t : ℝ)) := by
          rw [Measure.map_map (measurable_id.prodMap hm_inv) measurable_swap]; rfl
      _ = H.prod (levyTailMeasure L) := by
          rw [Measure.prod_swap, ← Measure.map_prod_map H nnvolume measurable_id hm_inv,
            Measure.map_id, h3]
  rwa [hmeas_eq, hint_eq] at hmap

end PRMRepresentations

/-! ### Section 3: Ferguson's Gamma-process representation and
$\mathrm{PK}(L_{\mathrm{ga}, \theta}) = \mathrm{PD}(0, \theta)$ -/

section FergusonGamma

/-- **Exact `lintegral` Laplace exponent** of the Gamma Lévy measure: for `0 < θ` and `0 ≤ lam`,
`∫⁻ u, ENNReal.ofReal (1 - exp (-lam * u)) d(levyTailMeasure (gammaLevyTail θ)) =
ENNReal.ofReal (θ * log (1 + lam))`. -/
theorem lintegral_one_sub_exp_gammaLevyTail {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 ≤ lam) :
    ∫⁻ u, ENNReal.ofReal (1 - Real.exp (-lam * u)) ∂levyTailMeasure (gammaLevyTail θ) =
      ENNReal.ofReal (θ * Real.log (1 + lam)) := by
  let g : ℝ → ℝ := fun u ↦ if 0 < u then θ * (u⁻¹ * Real.exp (-u)) else 0
  have hg_meas : Measurable g := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  rw [levyTailMeasure_gammaLevyTail hθ,
    lintegral_withDensity_eq_lintegral_mul _ hg_meas.ennreal_ofReal (by fun_prop)]
  simp only [Pi.mul_apply]
  have hsplit : ∫⁻ u : ℝ, ENNReal.ofReal (g u) * ENNReal.ofReal (1 - Real.exp (-lam * u)) =
      ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (θ * ((Real.exp (-u * 1) - Real.exp (-u * (1 + lam))) / u)) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u ↦ ?_
    rcases le_or_gt u 0 with hu | hu
    · simp [g, not_lt_of_ge hu]
    · have hsub_nn : 0 ≤ 1 - Real.exp (-lam * u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le]))
      rw [indicator_of_mem (mem_Ioi.mpr hu), mul_comm (ENNReal.ofReal (g u)),
        ← ENNReal.ofReal_mul hsub_nn]
      congr 1; dsimp only [g]; rw [ite_eq_left hu]
      have hre : Real.exp (-u) * Real.exp (-lam * u) = Real.exp (-u * (1 + lam)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 - Real.exp (-lam * u)) * (θ * (u⁻¹ * Real.exp (-u)))
          = θ * ((Real.exp (-u) - Real.exp (-u) * Real.exp (-lam * u)) / u) := by
              field_simp [hu.ne']
        _ = θ * ((Real.exp (-u * 1) - Real.exp (-u * (1 + lam))) / u) := by rw [hre, mul_one]
  rw [hsplit]
  have hint : IntegrableOn
      (fun u : ℝ ↦ θ * ((Real.exp (-u * 1) - Real.exp (-u * (1 + lam))) / u)) (Ioi 0) :=
    (frullani_integrableOn (a := 1 + lam) (b := 1) (by linarith) zero_lt_one).const_mul θ
  have hnn : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ θ * ((Real.exp (-u * 1) - Real.exp (-u * (1 + lam))) / u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg hθ.le (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) hu.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    frullani_integral_exp (a := 1 + lam) (b := 1) (by linarith) zero_lt_one, div_one]

/-- **Exact Bochner Laplace exponent** of the Gamma Lévy measure: for `0 < θ` and `0 ≤ lam`,
`∫ u, (1 - exp (-lam * u)) d(levyTailMeasure (gammaLevyTail θ)) = θ * log (1 + lam)`. -/
theorem integral_one_sub_exp_gammaLevyTail {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 ≤ lam) :
    ∫ u, (1 - Real.exp (-lam * u)) ∂levyTailMeasure (gammaLevyTail θ) =
      θ * Real.log (1 + lam) := by
  let μ := levyTailMeasure (gammaLevyTail θ)
  have hnn : 0 ≤ᵐ[μ] fun u : ℝ ↦ 1 - Real.exp (-lam * u) := by
    have hcompl : μ (Ioi (0 : ℝ))ᶜ = 0 := by
      rw [compl_Ioi]; exact (isLevyTail_gammaLevyTail hθ).levyTailMeasure_Iic_zero
    filter_upwards [mem_ae_iff.mpr hcompl] with u (hu : 0 < u)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le]))
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop),
    lintegral_one_sub_exp_gammaLevyTail hθ hlam,
    ENNReal.toReal_ofReal (mul_nonneg hθ.le (Real.log_nonneg (by linarith)))]

/-- **Ferguson's Gamma process** on `E`, constructed from unit-rate exponential arrival epochs
`e : ℕ → ℝ` and i.i.d. atom locations `ζ : ℕ → E` via the inverse Gamma Lévy tail
`levyTailInv (gammaLevyTail θ)`. -/
def poissonKingmanGammaProcess {E : Type*} [MeasurableSpace E] (θ : ℝ)
    (p : (ℕ → ℝ) × (ℕ → E)) : Measure E :=
  discreteSimplexMeasure (fun n ↦ levyTailInv (gammaLevyTail θ) (expArrival p.1 n)) p.2

/-- Defining equation for `PaperLib.ProbabilityTheory.poissonKingmanGammaProcess`. -/
theorem poissonKingmanGammaProcess_def {E : Type*} [MeasurableSpace E] (θ : ℝ)
    (p : (ℕ → ℝ) × (ℕ → E)) :
    poissonKingmanGammaProcess θ p =
      discreteSimplexMeasure (fun n ↦ levyTailInv (gammaLevyTail θ) (expArrival p.1 n)) p.2 := by
  rfl

@[simp, grind =]
theorem poissonKingmanGammaProcess_apply {E : Type*} [MeasurableSpace E] (θ : ℝ)
    (p : (ℕ → ℝ) × (ℕ → E)) {A : Set E} (hA : MeasurableSet A) :
    poissonKingmanGammaProcess θ p A =
      ∑' n, ENNReal.ofReal (levyTailInv (gammaLevyTail θ) (expArrival p.1 n)) *
        A.indicator 1 (p.2 n) :=
  discreteSimplexMeasure_apply _ _ hA

/-- Giry measurability of `poissonKingmanGammaProcess θ` for `0 < θ`. -/
@[fun_prop]
theorem measurable_poissonKingmanGammaProcess {E : Type*} [MeasurableSpace E] {θ : ℝ} (hθ : 0 < θ) :
    Measurable (poissonKingmanGammaProcess (E := E) θ) := by
  have hm_w : Measurable fun e : ℕ → ℝ ↦ fun n ↦
      levyTailInv (gammaLevyTail θ) (expArrival e n) :=
    measurable_pi_iff.mpr fun n ↦
      (isLevyTail_gammaLevyTail hθ).measurable_levyTailInv.comp (measurable_expArrival n)
  exact measurable_discreteSimplexMeasure.comp (hm_w.prodMap measurable_id)

private def markedGammaPRM {E : Type*} [MeasurableSpace E] (θ : ℝ) (p : (ℕ → ℝ) × (ℕ → E)) :
    Measure (E × ℝ≥0) :=
  Measure.sum fun n ↦
    Measure.dirac (p.2 n, Real.toNNReal (levyTailInv (gammaLevyTail θ) (expArrival p.1 n)))

private lemma poissonKingmanGammaProcess_eq_levyItoJumpMeasure {E : Type*} [MeasurableSpace E]
    (θ : ℝ) (p : (ℕ → ℝ) × (ℕ → E)) :
    poissonKingmanGammaProcess θ p =
      Measure.levyItoJumpMeasure (0 : Measure E) (markedGammaPRM θ p) := by
  ext A hA
  rw [poissonKingmanGammaProcess_apply θ p hA,
    Measure.levyItoJumpMeasure_apply (0 : Measure E) _ hA]
  simp only [FunLike.coe_zero, Pi.zero_apply, zero_add]
  have hm_snd : Measurable fun q : E × ℝ≥0 ↦ (q.2 : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp measurable_snd
  rw [← lintegral_indicator (hA.prod MeasurableSet.univ), markedGammaPRM, lintegral_sum_measure]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_dirac' _ (hm_snd.indicator (hA.prod MeasurableSet.univ)), ENNReal.ofReal]
  by_cases hxn : p.2 n ∈ A <;> simp [hxn, Set.mem_prod]

private lemma isPoissonRandomMeasure_markedGammaPRM {E : Type*} [MeasurableSpace E]
    (H : Measure E) [IsProbabilityMeasure H] {θ : ℝ} (hθ : 0 < θ) :
    IsPoissonRandomMeasure
      ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ H))
      (markedGammaPRM (E := E) θ)
      (H.prod ((levyTailMeasure (gammaLevyTail θ)).map Real.toNNReal)) := by
  have : SFinite (levyTailMeasure (gammaLevyTail θ)) := by
    have := (isLevyTail_gammaLevyTail hθ).sigmaFinite_levyTailMeasure; infer_instance
  let φ : E × ℝ → E × ℝ≥0 := Prod.map id Real.toNNReal
  have hφ : Measurable φ := measurable_id.prodMap measurable_real_toNNReal
  have hmap := (isPoissonRandomMeasure_marked_levyTailInv_expArrival H
    (isLevyTail_gammaLevyTail hθ)).map hφ
  have hmeas_eq : (fun p : (ℕ → ℝ) × (ℕ → E) ↦
        (Measure.sum fun n : ℕ ↦
          Measure.dirac (p.2 n, levyTailInv (gammaLevyTail θ) (expArrival p.1 n))).map φ) =
      markedGammaPRM θ := by
    ext p s hs
    rw [Measure.map_apply hφ hs, Measure.sum_apply _ (hφ hs), markedGammaPRM,
      Measure.sum_apply _ hs]
    exact tsum_congr fun n ↦ by
      rw [Measure.dirac_apply' _ (hφ hs), Measure.dirac_apply' _ hs]; rfl
  have hint_eq : (H.prod (levyTailMeasure (gammaLevyTail θ))).map φ =
      H.prod ((levyTailMeasure (gammaLevyTail θ)).map Real.toNNReal) := by
    rw [← Measure.map_prod_map H _ measurable_id measurable_real_toNNReal, Measure.map_id]
  rwa [hmeas_eq, hint_eq] at hmap

/-- **Laplace functional of Ferguson's Gamma process on indicators.** For `0 < θ`,
`[IsProbabilityMeasure H]`, measurable `A : Set E`, and `0 ≤ lam`,
`P.laplaceFunctional (poissonKingmanGammaProcess θ) (fun x ↦ ENNReal.ofReal lam * A.indicator 1 x) =
ENNReal.ofReal ((1 + lam) ^ (-(θ * H.real A)))`. -/
theorem laplaceFunctional_poissonKingmanGammaProcess_indicator {E : Type*} [MeasurableSpace E]
    (H : Measure E) [IsProbabilityMeasure H] {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 ≤ lam)
    {A : Set E} (hA : MeasurableSet A) :
    ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod
        (Measure.infinitePi fun _ : ℕ ↦ H)).laplaceFunctional
        (poissonKingmanGammaProcess θ) (fun x ↦ ENNReal.ofReal lam * A.indicator 1 x) =
      ENNReal.ofReal ((1 + lam) ^ (-(θ * H.real A))) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  let ν := levyTailMeasure (gammaLevyTail θ)
  let hPRM := isPoissonRandomMeasure_markedGammaPRM H hθ
  have hf_meas : Measurable fun x : E ↦ ENNReal.ofReal lam * A.indicator 1 x :=
    measurable_const.mul (measurable_const.indicator hA)
  have heq_jumpm : poissonKingmanGammaProcess θ =
      fun p ↦ Measure.levyItoJumpMeasure (0 : Measure E) (markedGammaPRM θ p) :=
    funext (poissonKingmanGammaProcess_eq_levyItoJumpMeasure θ)
  rw [heq_jumpm, hPRM.laplaceFunctional_levyItoJumpMeasure (0 : Measure E) hf_meas,
    lintegral_zero_measure, zero_add]
  have hSFin : SFinite (ν.map Real.toNNReal) := by
    have hσ : SigmaFinite ν := (isLevyTail_gammaLevyTail hθ).sigmaFinite_levyTailMeasure
    have hsum : ν.map Real.toNNReal =
        Measure.sum fun n : ℕ ↦
          (ν.restrict (disjointed (spanningSets ν) n)).map Real.toNNReal := by
      conv_lhs => rw [← sum_restrict_disjointed_spanningSets ν ν]
      exact Measure.map_sum measurable_real_toNNReal.aemeasurable
    have _ (n : ℕ) :
        IsFiniteMeasure ((ν.restrict (disjointed (spanningSets ν) n)).map Real.toNNReal) :=
      ⟨by
        rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ]
        exact (measure_mono (disjointed_subset (spanningSets ν) n)).trans_lt
          (measure_spanningSets_lt_top ν n)⟩
    rw [hsum]
    exact MeasureTheory.sfinite_sum_of_countable
      (fun n : ℕ ↦ (ν.restrict (disjointed (spanningSets ν) n)).map Real.toNNReal)
  have hprod_int :
      ∫⁻ q : E × ℝ≥0,
        (1 - (ENNReal.expNeg ((q.2 : ℝ≥0∞) * (ENNReal.ofReal lam * A.indicator 1 q.1)) : ℝ≥0∞))
        ∂(H.prod (ν.map Real.toNNReal)) =
      ENNReal.ofReal (θ * H.real A * Real.log (1 + lam)) := by
    have h_meas : Measurable fun q : E × ℝ≥0 ↦
        (1 : ℝ≥0∞) -
          (ENNReal.expNeg ((q.2 : ℝ≥0∞) * (ENNReal.ofReal lam * A.indicator 1 q.1)) : ℝ≥0∞) :=
      measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul (hf_meas.comp measurable_fst))))
    rw [lintegral_prod _ h_meas.aemeasurable]
    have hinner (x : E) :
        ∫⁻ r : ℝ≥0,
          (1 - (ENNReal.expNeg ((r : ℝ≥0∞) * (ENNReal.ofReal lam * A.indicator 1 x)) : ℝ≥0∞))
          ∂(ν.map Real.toNNReal) =
        A.indicator (fun _ ↦ ENNReal.ofReal (θ * Real.log (1 + lam))) x := by
      by_cases hx : x ∈ A
      · simp only [hx, indicator_of_mem, Pi.one_apply, mul_one]
        have hm_r : Measurable fun r : ℝ≥0 ↦
            (1 : ℝ≥0∞) - (ENNReal.expNeg ((r : ℝ≥0∞) * ENNReal.ofReal lam) : ℝ≥0∞) :=
          measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
            ((measurable_coe_nnreal_ennreal.comp measurable_id).mul measurable_const)))
        rw [lintegral_map hm_r measurable_real_toNNReal]
        have hae_u :
            (fun u : ℝ ↦ (1 : ℝ≥0∞) -
              (ENNReal.expNeg ((Real.toNNReal u : ℝ≥0∞) * ENNReal.ofReal lam) : ℝ≥0∞)) =ᵐ[ν]
            fun u : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-lam * u)) := by
          have hcompl : ν (Ioi (0 : ℝ))ᶜ = 0 := by
            rw [compl_Ioi]; exact (isLevyTail_gammaLevyTail hθ).levyTailMeasure_Iic_zero
          filter_upwards [mem_ae_iff.mpr hcompl] with u (hu : 0 < u)
          have hsub_nn : 0 ≤ 1 - Real.exp (-lam * u) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le]))
          rw [show (Real.toNNReal u : ℝ≥0∞) * ENNReal.ofReal lam =
              ((Real.toNNReal u * Real.toNNReal lam : ℝ≥0) : ℝ≥0∞) by
                rw [ENNReal.coe_mul, ENNReal.ofReal],
            ENNReal.expNeg_coe, ENNReal.ofReal, ← ENNReal.coe_one, ← ENNReal.coe_sub,
            ENNReal.coe_inj]
          ext
          rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (NNReal.coe_nonneg _)))), NNReal.coe_one,
            Real.coe_toNNReal _ (Real.exp_nonneg _), Real.coe_toNNReal _ hsub_nn]
          congr 2
          simp [Real.coe_toNNReal _ hu.le, Real.coe_toNNReal _ hlam, mul_comm]
        rw [lintegral_congr_ae hae_u, lintegral_one_sub_exp_gammaLevyTail hθ hlam]
      · simp [hx]
    simp_rw [hinner]
    rw [lintegral_indicator_const hA, measureReal_def,
      ← ENNReal.ofReal_toReal (measure_ne_top H A),
      ← ENNReal.ofReal_mul (mul_nonneg hθ.le (Real.log_nonneg (by linarith))),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1; ring
  rw [hprod_int]
  have hlog_nn : 0 ≤ θ * H.real A * Real.log (1 + lam) :=
    mul_nonneg (mul_nonneg hθ.le ENNReal.toReal_nonneg) (Real.log_nonneg (by linarith))
  rw [ENNReal.ofReal, ENNReal.expNeg_coe, ENNReal.ofReal]
  congr 1; ext
  simp only [Real.coe_toNNReal _ (Real.exp_nonneg _), Real.coe_toNNReal _ hlog_nn,
    Real.rpow_def_of_pos (by linarith : 0 < 1 + lam)]
  congr 1; ring

private lemma ae_poissonKingmanGammaProcess_univ_lt_top {E : Type*} [MeasurableSpace E]
    (H : Measure E) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ p ∂((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ H)),
      poissonKingmanGammaProcess θ p univ < ∞ := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  have hae := ae_summable_levyTailInv_expArrival (isLevyTail_gammaLevyTail hθ)
    (summable_levyTailInv_gammaLevyTail hθ)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with p hp
  rw [poissonKingmanGammaProcess_apply θ p MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]; exact hp.tsum_ofReal_lt_top

/-- **Gamma marginal law of Ferguson's Gamma process.** For `0 < θ`, `[IsProbabilityMeasure H]`,
measurable `A : Set E`, and `0 < H.real A`, `(poissonKingmanGammaProcess θ p).real A` has law
`gammaMeasure (θ * H.real A) 1`. -/
theorem hasLaw_poissonKingmanGammaProcess_real_apply {E : Type*} [MeasurableSpace E]
    (H : Measure E) [IsProbabilityMeasure H] {θ : ℝ} (hθ : 0 < θ)
    {A : Set E} (hA : MeasurableSet A) (hHA : 0 < H.real A) :
    HasLaw (fun p : (ℕ → ℝ) × (ℕ → E) ↦ (poissonKingmanGammaProcess θ p).real A)
      (gammaMeasure (θ * H.real A) 1)
      ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ H)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  let P := (Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)).prod
    (Measure.infinitePi fun _ : ℕ ↦ H)
  let X : (ℕ → ℝ) × (ℕ → E) → ℝ := fun p ↦ (poissonKingmanGammaProcess θ p).real A
  have hX_meas : Measurable X :=
    ((Measure.measurable_coe hA).comp
      (measurable_poissonKingmanGammaProcess hθ)).ennreal_toReal
  let γ := gammaMeasure (θ * H.real A) 1
  have hγ_prob : IsProbabilityMeasure γ :=
    isProbabilityMeasure_gammaMeasure (mul_pos hθ hHA) one_pos
  let μ₁ : Measure ℝ≥0 := P.map (Real.toNNReal ∘ X)
  let μ₂ : Measure ℝ≥0 := γ.map Real.toNNReal
  let _ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply (measurable_real_toNNReal.comp hX_meas) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hlap (lam : ℝ) (hlam : 0 ≤ lam) :
      ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂μ₁ = ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂μ₂ := by
    have h1 : ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂μ₁ = ∫ p, Real.exp (-lam * X p) ∂P := by
      rw [integral_map (measurable_real_toNNReal.comp hX_meas).aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by
        dsimp only [Function.comp_apply]; rw [Real.coe_toNNReal (X p) ENNReal.toReal_nonneg])
    have hint : Integrable (fun p ↦ Real.exp (-lam * X p)) P :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
        have hX_nn : 0 ≤ X p := ENNReal.toReal_nonneg
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        nlinarith [hX_nn])
    have hof : ENNReal.ofReal (∫ p, Real.exp (-lam * X p) ∂P) =
        ENNReal.ofReal ((1 + lam) ^ (-(θ * H.real A))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
        ← laplaceFunctional_poissonKingmanGammaProcess_indicator H hθ hlam hA,
        Measure.laplaceFunctional_def]
      refine lintegral_congr_ae
        ((ae_poissonKingmanGammaProcess_univ_lt_top H hθ).mono fun p hp_univ ↦ ?_)
      have hpA : poissonKingmanGammaProcess θ p A < ∞ :=
        (measure_mono (subset_univ A)).trans_lt hp_univ
      dsimp only [X]
      have h_ind : (fun x : E ↦ ENNReal.ofReal lam * A.indicator 1 x) =
          A.indicator (fun _ ↦ ENNReal.ofReal lam) := by
        ext x; by_cases hx : x ∈ A <;> simp [hx]
      rw [h_ind, lintegral_indicator_const hA, ← ENNReal.ofReal_toReal hpA.ne,
        ← ENNReal.ofReal_mul hlam,
        ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _),
        ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hlam ENNReal.toReal_nonneg), ENNReal.expNeg_coe]
      congr 1; ext
      simp [measureReal_def, Real.coe_toNNReal _ (Real.exp_nonneg _), neg_mul]
    have h2 : ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂μ₂ = (1 + lam) ^ (-(θ * H.real A)) := by
      rw [integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
        integral_congr_ae ((ae_pos_gammaMeasure (θ * H.real A) 1).mono fun y hy ↦ by
          rw [Real.coe_toNNReal _ hy.le])]
      have hmgf := mgf_id_gammaMeasure (mul_pos hθ hHA) one_pos (t := -lam) (by linarith)
      simpa [mgf, div_one, sub_neg_eq_add] using hmgf
    rw [h1, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
      (Real.rpow_nonneg (by linarith) _)).mp hof, h2]
  have hμ_eq : μ₁ = μ₂ := TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq hlap
  refine ⟨hX_meas.aemeasurable, ?_⟩
  have hm_real : Measurable (NNReal.toReal : ℝ≥0 → ℝ) := by fun_prop
  have hmap_eq := congrArg (Measure.map NNReal.toReal) hμ_eq
  rw [Measure.map_map hm_real (measurable_real_toNNReal.comp hX_meas),
    Measure.map_map hm_real measurable_real_toNNReal] at hmap_eq
  have hleft : P.map (NNReal.toReal ∘ Real.toNNReal ∘ X) = P.map X :=
    Measure.map_congr (ae_of_all _ fun p ↦ Real.coe_toNNReal _ ENNReal.toReal_nonneg)
  have hright : γ.map (NNReal.toReal ∘ Real.toNNReal) = γ :=
    (Measure.map_congr ((ae_pos_gammaMeasure (θ * H.real A) 1).mono fun y hy ↦
      Real.coe_toNNReal _ hy.le)).trans Measure.map_id
  rwa [hleft, hright] at hmap_eq

/-- **Disjoint-set independence of Ferguson's Gamma process.** For `0 < θ`,
`[IsProbabilityMeasure H]`, and any finite pairwise disjoint measurable family `A : Fin k → Set E`,
the real-valued evaluations `p ↦ (poissonKingmanGammaProcess θ p).real (A i)` are mutually
independent. -/
theorem iIndepFun_poissonKingmanGammaProcess_real_apply {E : Type*} [MeasurableSpace E]
    (H : Measure E) [IsProbabilityMeasure H] {θ : ℝ} (hθ : 0 < θ) {k : ℕ}
    {A : Fin k → Set E} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    _root_.ProbabilityTheory.iIndepFun
      (fun i (p : (ℕ → ℝ) × (ℕ → E)) ↦ (poissonKingmanGammaProcess θ p).real (A i))
      ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ H)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  let hPRM := isPoissonRandomMeasure_markedGammaPRM (E := E) H hθ
  have hCRM : IsCompletelyRandomMeasure
      ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ H))
      (poissonKingmanGammaProcess (E := E) θ) := by
    have h := hPRM.isCompletelyRandomMeasure_levyItoJumpMeasure (0 : Measure E)
    have heq : (fun ω ↦ Measure.levyItoJumpMeasure (0 : Measure E) (markedGammaPRM θ ω)) =
        poissonKingmanGammaProcess θ :=
      (funext (poissonKingmanGammaProcess_eq_levyItoJumpMeasure θ)).symm
    rwa [heq] at h
  exact (hCRM.iIndepFun hA hd).comp (fun _ x ↦ x.toReal) fun _ ↦ ENNReal.measurable_toReal

/-- **Normalized Gamma process is a Dirichlet process.** For `0 < θ` and `[IsProbabilityMeasure H]`,
the normalized random discrete measure
`discreteSimplexMeasure (poissonKingmanWeight (gammaLevyTail θ) e) ζ`
is a Ferguson Dirichlet process with base measure `ENNReal.ofReal θ • H`. -/
theorem isDirichletProcess_poissonKingmanWeight_gammaLevyTail {E : Type*} [MeasurableSpace E]
    (H : Measure E) [IsProbabilityMeasure H] {θ : ℝ} (hθ : 0 < θ) :
    IsDirichletProcess
      ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ H))
      (fun p : (ℕ → ℝ) × (ℕ → E) ↦
        discreteSimplexMeasure (poissonKingmanWeight (gammaLevyTail θ) p.1) p.2)
      (ENNReal.ofReal θ • H) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  let P := (Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)).prod
    (Measure.infinitePi fun _ : ℕ ↦ H)
  let D : (ℕ → ℝ) × (ℕ → E) → Measure E := fun p ↦
    discreteSimplexMeasure (poissonKingmanWeight (gammaLevyTail θ) p.1) p.2
  have hD_meas : Measurable D :=
    measurable_discreteSimplexMeasure.comp
      ((measurable_poissonKingmanWeight_pi (isLevyTail_gammaLevyTail hθ)).prodMap measurable_id)
  have hL := isLevyTail_gammaLevyTail hθ
  have hae_good : ∀ᵐ p ∂P,
      (∀ k, 0 < p.1 k) ∧ Summable fun k : ℕ ↦ levyTailInv (gammaLevyTail θ) (expArrival p.1 k) :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_pos_expArrival.and
        (ae_summable_levyTailInv_expArrival hL (summable_levyTailInv_gammaLevyTail hθ)))
  refine isDirichletProcess_iff.mpr ⟨inferInstance, hD_meas, by simp [hθ], ?_, ?_, ?_⟩
  · filter_upwards [hae_good] with p ⟨he, hs⟩
    exact isProbabilityMeasure_discreteSimplexMeasure
      (poissonKingmanWeight_mem_infiniteSimplex hL he hs) p.2
  · intro B hB hαB
    have hHB : H B = 0 := by
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hαB
      exact hαB.resolve_left (ENNReal.ofReal_pos.mpr hθ).ne'
    have hae_notMem : ∀ᵐ p ∂P, ∀ n : ℕ, p.2 n ∉ B := by
      refine ae_all_iff.mpr fun n ↦ ?_
      have heval : HasLaw (fun p : (ℕ → ℝ) × (ℕ → E) ↦ p.2 n) H P :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ H) n).hasLaw.fun_comp
          MeasureTheory.measurePreserving_snd.hasLaw
      rw [ae_iff, show {p : (ℕ → ℝ) × (ℕ → E) | ¬ p.2 n ∉ B} =
          (fun p : (ℕ → ℝ) × (ℕ → E) ↦ p.2 n) ⁻¹' B by ext; simp,
        ← Measure.map_apply (f := fun p : (ℕ → ℝ) × (ℕ → E) ↦ p.2 n)
          ((measurable_pi_apply n).comp measurable_snd) hB, heval.map_eq, hHB]
    filter_upwards [hae_notMem] with p hp
    rw [discreteSimplexMeasure_apply _ _ hB, tsum_eq_zero_iff]
    exact fun n ↦ by simp [hp n]
  · intro k _ A hA hd hu hpos
    have hHA_pos (i : Fin k) : 0 < H.real (A i) := by
      have hi := hpos i
      rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hθ.le] at hi
      exact pos_of_mul_pos_right hi hθ.le
    have hdir := hasLaw_dirichletNormalize_gammaMeasure_of_iIndepFun
      (a := fun i ↦ θ * H.real (A i)) (r := 1) (fun i ↦ mul_pos hθ (hHA_pos i)) one_pos
      (iIndepFun_poissonKingmanGammaProcess_real_apply H hθ hA hd)
      (fun i ↦ hasLaw_poissonKingmanGammaProcess_real_apply H hθ (hA i) (hHA_pos i))
    have hparam_eq : (fun i : Fin k ↦ θ * H.real (A i)) =
        fun i : Fin k ↦ (ENNReal.ofReal θ • H).real (A i) := by
      ext i; simp [measureReal_def, ENNReal.toReal_ofReal hθ.le]
    rw [hparam_eq] at hdir
    refine hdir.congr (hae_good.mono fun p ⟨he, hs⟩ ↦ ?_)
    let S : ℝ := ∑' n, levyTailInv (gammaLevyTail θ) (expArrival p.1 n)
    have hS_pos : 0 < S :=
      hs.tsum_pos (fun n ↦ hL.levyTailInv_nonneg _) 0 (hL.levyTailInv_pos (expArrival_pos he 0))
    have huniv_eq : (poissonKingmanGammaProcess θ p) univ = ENNReal.ofReal S := by
      rw [poissonKingmanGammaProcess_apply θ p MeasurableSet.univ]
      simp only [indicator_univ, Pi.one_apply, mul_one]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hL.levyTailInv_nonneg _) hs).symm
    have hpart : (poissonKingmanGammaProcess θ p) univ =
        ∑ j : Fin k, (poissonKingmanGammaProcess θ p) (A j) := by
      rw [← hu, measure_iUnion hd hA, tsum_fintype]
    have hfin (j : Fin k) : (poissonKingmanGammaProcess θ p) (A j) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (huniv_eq ▸ measure_mono (subset_univ (A j)))
    have hsum_gam : ∑ j : Fin k, (poissonKingmanGammaProcess θ p).real (A j) = S := by
      rw [← ENNReal.toReal_ofReal hS_pos.le, ← huniv_eq, hpart,
        ENNReal.toReal_sum (fun j _ ↦ hfin j)]; rfl
    ext i
    rw [dirichletNormalize_apply, hsum_gam]
    simp only [PiLp.continuousLinearEquiv_symm_apply]
    rw [measureReal_def, measureReal_def,
      discreteSimplexMeasure_apply _ _ (hA i), poissonKingmanGammaProcess_apply θ p (hA i)]
    have hterm (n : ℕ) :
        ENNReal.ofReal (poissonKingmanWeight (gammaLevyTail θ) p.1 n) * (A i).indicator 1 (p.2 n) =
        ENNReal.ofReal S⁻¹ *
          (ENNReal.ofReal (levyTailInv (gammaLevyTail θ) (expArrival p.1 n)) *
            (A i).indicator 1 (p.2 n)) := by
      rw [poissonKingmanWeight_def, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr hS_pos.le), mul_assoc]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hS_pos.le), div_eq_inv_mul]

private lemma ae_injective_infinitePi_of_nullSingletonClass {E : Type*} [MeasurableSpace E]
    [MeasurableEq E] (H : Measure E) [IsProbabilityMeasure H]
    [NullSingletonClass H] :
    ∀ᵐ ζ ∂Measure.infinitePi (fun _ : ℕ ↦ H), Function.Injective ζ := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ H
  have hpair (i j : ℕ) (hij : i ≠ j) : ∀ᵐ ζ ∂Q, ζ i ≠ ζ j := by
    have hlaw : HasLaw (fun ζ : ℕ → E ↦ (ζ i, ζ j)) (H.prod H) Q :=
      ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable,
        Measure.infinitePi_map_eval_prod hij⟩
    have hdiag : (H.prod H) {q : E × E | q.1 = q.2} = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      change ∫⁻ x, H (Prod.mk x ⁻¹' {q : E × E | q.1 = q.2}) ∂H = 0
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
      have hsec : Prod.mk x ⁻¹' {q : E × E | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
      dsimp only; rw [hsec]; exact measure_singleton x
    rw [ae_iff, show {ζ : ℕ → E | ¬ ζ i ≠ ζ j} =
        (fun ζ : ℕ → E ↦ (ζ i, ζ j)) ⁻¹' {q : E × E | q.1 = q.2} by ext; simp,
      ← Measure.map_apply (f := fun ζ : ℕ → E ↦ (ζ i, ζ j))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
        (measurableSet_eq_fun measurable_fst measurable_snd), hlaw.map_eq, hdiag]
  exact ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    (em (i = j)).elim (fun heq ↦ ae_of_all _ fun _ _ ↦ heq)
      (fun hne ↦ (hpair i j hne).mono fun _ ha h_eq ↦ absurd h_eq ha)

private def dyadicCellMass (m : ℕ) (μ : Measure ℝ) (j : Fin (2 ^ m)) : ℝ :=
  μ.real (Ioc ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m))

private lemma measurable_dyadicRearrangement (m : ℕ) :
    Measurable fun μ : Measure ℝ ↦ TauCeti.decreasingRearrangement (dyadicCellMass m μ) :=
  measurable_decreasingRearrangement_pi.comp
    (measurable_pi_iff.mpr fun _ ↦ (Measure.measurable_coe measurableSet_Ioc).ennreal_toReal)

private lemma tendsto_dyadicRearrangement_discreteSimplexMeasure {w : ℕ → ℝ}
    (hw : w ∈ infiniteSimplex) (hanti : Antitone w) {ζ : ℕ → ℝ}
    (hζ_mem : ∀ n, ζ n ∈ Ioc (0 : ℝ) 1) (hζ_inj : Function.Injective ζ) (n : ℕ) :
    Tendsto (fun m : ℕ ↦
        TauCeti.decreasingRearrangement (dyadicCellMass m (discreteSimplexMeasure w ζ)) n)
      atTop (𝓝 (w n)) := by
  rw [mem_infiniteSimplex_iff] at hw
  let cell (m : ℕ) (j : Fin (2 ^ m)) : Set ℝ :=
    Ioc ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m)
  have hcell_idx (m : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
      ∃! j : Fin (2 ^ m), x ∈ cell m j := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let k : ℕ := ⌈x * (2 : ℝ) ^ m⌉₊ - 1
    have hk_ceil : 1 ≤ ⌈x * (2 : ℝ) ^ m⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hx.1 hp)).ne'
    have hk_lt : k < 2 ^ m := by
      have hceil_le : ⌈x * (2 : ℝ) ^ m⌉₊ ≤ 2 ^ m :=
        Nat.ceil_le.mpr (by exact_mod_cast mul_le_of_le_one_left hp.le hx.2)
      omega
    refine ⟨⟨k, hk_lt⟩, ⟨(div_lt_iff₀ hp).mpr ?_, (le_div_iff₀ hp).mpr ?_⟩, ?_⟩
    · by_contra! hle
      have hcl : ⌈x * (2 : ℝ) ^ m⌉₊ ≤ k := Nat.ceil_le.mpr hle
      omega
    · have hsucc : (k : ℝ) + 1 = (⌈x * (2 : ℝ) ^ m⌉₊ : ℝ) := by
        dsimp [k]; rw [Nat.cast_sub hk_ceil, Nat.cast_one]; ring
      rw [hsucc]; exact Nat.le_ceil _
    · rintro ⟨j, hj⟩ ⟨hj1, hj2⟩; ext; dsimp only
      rw [div_lt_iff₀ hp] at hj1; rw [le_div_iff₀ hp] at hj2
      have h1 : ⌈x * (2 : ℝ) ^ m⌉₊ ≤ j + 1 := Nat.ceil_le.mpr (by push_cast; linarith)
      have h2 : j < ⌈x * (2 : ℝ) ^ m⌉₊ := by
        by_contra! hle
        have : x * (2 : ℝ) ^ m ≤ (j : ℝ) := (Nat.ceil_le.mp hle).trans (by exact_mod_cast le_rfl)
        linarith
      omega
  have hcell_mass (m : ℕ) (j : Fin (2 ^ m)) :
      dyadicCellMass m (discreteSimplexMeasure w ζ) j =
        ∑' k : ℕ, ((ζ ⁻¹' cell m j).indicator w) k := by
    rw [dyadicCellMass, measureReal_def, discreteSimplexMeasure_apply _ _ measurableSet_Ioc]
    have h_tsum : (∑' k : ℕ, ENNReal.ofReal (w k) * (cell m j).indicator 1 (ζ k)) =
        ∑' k : ℕ, ENNReal.ofReal (((ζ ⁻¹' cell m j).indicator w) k) :=
      tsum_congr fun k ↦ by by_cases hk : ζ k ∈ cell m j <;> simp [hk]
    have h_ofReal : (∑' k : ℕ, ENNReal.ofReal (((ζ ⁻¹' cell m j).indicator w) k)) =
        ENNReal.ofReal (∑' k : ℕ, ((ζ ⁻¹' cell m j).indicator w) k) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ hw.1 k) _)
        (hw.2.summable.indicator (ζ ⁻¹' cell m j))).symm
    rw [h_tsum, h_ofReal]
    exact ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ Set.indicator_nonneg (fun _ _ ↦ hw.1 k) _)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    ((hasSum_iff_tendsto_nat_of_nonneg hw.1 1).mp hw.2) (ε / 2) (half_pos hε)
  let N : ℕ := max (n + 1) N₀
  have htail : ∑' k : ℕ, w (k + N) < ε / 2 := by
    have htot : (∑ k ∈ Finset.range N, w k) + (∑' k : ℕ, w (k + N)) = 1 :=
      (Summable.sum_add_tsum_nat_add N hw.2.summable).trans hw.2.tsum_eq
    have hdist := hN₀ N (le_max_right _ _)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      ((hw.2.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ hw.1 _).trans_eq hw.2.tsum_eq))]
      at hdist
    linarith
  have hsep : ∃ M : ℕ, ∀ m ≥ M, ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, a ≠ b →
      ∀ j : Fin (2 ^ m), ¬ (ζ a ∈ cell m j ∧ ζ b ∈ cell m j) := by
    rcases (Finset.offDiag (Finset.range N)).eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, fun m _ a ha b hb hab _ _ ↦ ?_⟩
      have hmem : (a, b) ∈ Finset.offDiag (Finset.range N) := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
      rw [hemp] at hmem; simp at hmem
    · let δ : ℝ := (Finset.offDiag (Finset.range N)).inf' hne fun p ↦ |ζ p.1 - ζ p.2|
      have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p hp ↦
        abs_pos.mpr (sub_ne_zero.mpr (hζ_inj.ne (Finset.mem_offDiag.mp hp).2.2))
      obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt δ⁻¹ one_lt_two
      refine ⟨M, fun m hm a ha b hb hab j ⟨hja, hjb⟩ ↦ ?_⟩
      have hlen : ((2 : ℝ) ^ m)⁻¹ < δ := by
        rw [inv_lt_comm₀ (by positivity) hδ]
        exact hM.trans_le (pow_le_pow_right₀ one_le_two hm)
      have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hdiff : |ζ a - ζ b| ≤ ((2 : ℝ) ^ m)⁻¹ := by
        rw [abs_sub_le_iff]
        have hstep : (((j : ℝ) + 1) / (2 : ℝ) ^ m) - ((j : ℝ) / (2 : ℝ) ^ m) = ((2 : ℝ) ^ m)⁻¹ := by
          field_simp [hp.ne']; ring
        constructor <;> linarith [hja.1, hja.2, hjb.1, hjb.2]
      linarith [Finset.inf'_le (fun p : ℕ × ℕ ↦ |ζ p.1 - ζ p.2|)
        ((Finset.mem_offDiag (x := (a, b))).mpr ⟨ha, hb, hab⟩)]
  obtain ⟨M, hM⟩ := hsep
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  let idx (k : ℕ) : Fin (2 ^ m) := (hcell_idx m (hζ_mem k)).choose
  have hidx_mem (k : ℕ) : ζ k ∈ cell m (idx k) := (hcell_idx m (hζ_mem k)).choose_spec.1
  have hidx_uniq (k : ℕ) (j : Fin (2 ^ m)) (hj : ζ k ∈ cell m j) : idx k = j :=
    ((hcell_idx m (hζ_mem k)).choose_spec.2 j hj).symm
  have hidx_inj : Set.InjOn idx (Finset.range N) := fun a ha b hb hab ↦ by
    by_contra hne; exact hM m hm a ha b hb hne (idx a) ⟨hidx_mem a, hab ▸ hidx_mem b⟩
  constructor
  · have hs_card : ((Finset.range (n + 1)).image idx).card = n + 1 := by
      rw [Finset.card_image_of_injOn (hidx_inj.mono (Finset.range_mono (by omega))),
        Finset.card_range]
    have hlow : w n ≤ TauCeti.decreasingRearrangement
        (dyadicCellMass m (discreteSimplexMeasure w ζ)) n := by
      refine TauCeti.le_decreasingRearrangement (Set.toFinite _).bddAbove hs_card fun j hj ↦ ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      rw [hcell_mass]
      refine (hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans ?_
      rw [← Set.indicator_of_mem (show k ∈ ζ ⁻¹' cell m (idx k) from hidx_mem k) w]
      exact Summable.le_tsum (hw.2.summable.indicator (ζ ⁻¹' cell m (idx k))) k
        fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hw.1 _) _
    linarith
  · have hupp_cell (j : Fin (2 ^ m)) :
        dyadicCellMass m (discreteSimplexMeasure w ζ) j ≤
          (∑ k ∈ Finset.range N, ((ζ ⁻¹' cell m j).indicator w) k) + ∑' k : ℕ, w (k + N) := by
      have hsj : Summable ((ζ ⁻¹' cell m j).indicator w) := hw.2.summable.indicator _
      have htsum_le : ∑' k : ℕ, ((ζ ⁻¹' cell m j).indicator w) (k + N) ≤ ∑' k : ℕ, w (k + N) :=
        Summable.tsum_le_tsum (fun k ↦ Set.indicator_le_self' (fun _ _ ↦ hw.1 _) (k + N))
          ((summable_nat_add_iff N).mpr hsj) ((summable_nat_add_iff N).mpr hw.2.summable)
      rw [hcell_mass, ← Summable.sum_add_tsum_nat_add N hsj]
      exact add_le_add_right htsum_le _
    have hhigh : TauCeti.decreasingRearrangement
        (dyadicCellMass m (discreteSimplexMeasure w ζ)) n ≤ w n + ε / 2 := by
      refine TauCeti.decreasingRearrangement_le_of_card_le (by linarith [hw.1 n])
        (Finset.card_image_le.trans (by simp) : ((Finset.range n).image idx).card ≤ n) fun j hj ↦ ?_
      have hhead_le : ∑ k ∈ Finset.range N, ((ζ ⁻¹' cell m j).indicator w) k ≤ w n := by
        by_cases hex : ∃ k ∈ Finset.range N, ζ k ∈ cell m j
        · obtain ⟨k₀, hk₀, hmem₀⟩ := hex
          have hk₀_ge : n ≤ k₀ := not_lt.mp fun hlt ↦
            hj (Finset.mem_image.mpr ⟨k₀, Finset.mem_range.mpr hlt, hidx_uniq k₀ j hmem₀⟩)
          rw [Finset.sum_eq_single k₀ (fun k hk hne ↦ Set.indicator_of_notMem (s := ζ ⁻¹' cell m j)
              (fun hmem ↦ hM m hm k hk k₀ hk₀ hne j ⟨hmem, hmem₀⟩) w) (fun h ↦ (h hk₀).elim),
            Set.indicator_of_mem (show k₀ ∈ ζ ⁻¹' cell m j from hmem₀)]
          exact hanti hk₀_ge
        · push Not at hex
          rw [Finset.sum_eq_zero fun k hk ↦
            Set.indicator_of_notMem (s := ζ ⁻¹' cell m j) (hex k hk) w]
          exact hw.1 n
      linarith [hupp_cell j]
    linarith

private lemma measure_pi_eq_of_forall_integral_exp_neg_sum_eq
    {μ ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nn : ∀ᵐ w ∂μ, ∀ n, 0 ≤ w n) (hν_nn : ∀ᵐ w ∂ν, ∀ n, 0 ≤ w n)
    (hlap : ∀ (K : ℕ) (c : Fin K → ℕ),
      ∫ w, Real.exp (-∑ i : Fin K, (c i : ℝ) * w i.1) ∂μ =
        ∫ w, Real.exp (-∑ i : Fin K, (c i : ℝ) * w i.1) ∂ν) :
    μ = ν := by
  have hfin_eq (K : ℕ) :
      μ.map (fun w : ℕ → ℝ ↦ fun i : Fin K ↦ w i.1) =
        ν.map (fun w : ℕ → ℝ ↦ fun i : Fin K ↦ w i.1) := by
    let proj : (ℕ → ℝ) → (Fin K → ℝ) := fun w i ↦ w i.1
    have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let toE : (Fin K → ℝ) → (Fin K → ℝ≥0∞) := fun x i ↦ ENNReal.ofReal (x i)
    have htoE : Measurable toE :=
      measurable_pi_iff.mpr fun i ↦ ENNReal.measurable_ofReal.comp (measurable_pi_apply i)
    let _ : IsProbabilityMeasure ((μ.map proj).map toE) :=
      ⟨by rw [Measure.map_apply htoE MeasurableSet.univ, preimage_univ,
        Measure.map_apply hproj MeasurableSet.univ, preimage_univ, measure_univ]⟩
    let _ : IsProbabilityMeasure ((ν.map proj).map toE) :=
      ⟨by rw [Measure.map_apply htoE MeasurableSet.univ, preimage_univ,
        Measure.map_apply hproj MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hE_eq : (μ.map proj).map toE = (ν.map proj).map toE := by
      refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun c ↦ ?_
      have hside (ρ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ρ]
          (hρ_nn : ∀ᵐ w ∂ρ, ∀ n, 0 ≤ w n) :
          ∫⁻ y, (∏ i : Fin K, EReal.exp (-(y i : EReal)) ^ c i) ∂((ρ.map proj).map toE) =
            ENNReal.ofReal (∫ w, Real.exp (-∑ i : Fin K, (c i : ℝ) * w i.1) ∂ρ) := by
        rw [Measure.map_map htoE hproj, lintegral_map (by fun_prop) (htoE.comp hproj)]
        have hcont : Continuous fun w : ℕ → ℝ ↦ Real.exp (-∑ i : Fin K, (c i : ℝ) * w i.1) := by
          fun_prop
        have hint : Integrable (fun w : ℕ → ℝ ↦ Real.exp (-∑ i : Fin K, (c i : ℝ) * w i.1)) ρ :=
          Integrable.of_bound hcont.aestronglyMeasurable 1 (hρ_nn.mono fun w hw ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
            exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw i.1))
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
        refine lintegral_congr_ae (hρ_nn.mono fun w hw ↦ ?_)
        have hprod : ∏ i : Fin K, EReal.exp (-(ENNReal.ofReal (w i.1) : EReal)) ^ c i =
            ENNReal.ofReal (∏ i : Fin K, Real.exp (-((c i : ℝ) * w i.1))) := by
          rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have h1 : EReal.exp (-(ENNReal.ofReal (w i.1) : EReal)) =
              ENNReal.ofReal (Real.exp (-w i.1)) := by
            have h2 : (ENNReal.ofReal (w i.1) : EReal) = (w i.1 : EReal) := by
              rw [EReal.coe_ennreal_ofReal, max_eq_left (hw i.1)]
            rw [h2, ← EReal.coe_neg, EReal.exp_coe]
          rw [h1, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
          congr 2; ring
        dsimp only [Function.comp_apply, toE, proj]
        rw [hprod, ← Real.exp_sum, Finset.sum_neg_distrib]
      rw [hside μ hμ_nn, hside ν hν_nn, hlap K c]
    have hback (ρ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ρ]
        (hρ_nn : ∀ᵐ w ∂ρ, ∀ n, 0 ≤ w n) :
        ((ρ.map proj).map toE).map (fun y (i : Fin K) ↦ (y i).toReal) = ρ.map proj := by
      have hm_back : Measurable fun y : Fin K → ℝ≥0∞ ↦ fun i : Fin K ↦ (y i).toReal :=
        measurable_pi_iff.mpr fun i ↦ ENNReal.measurable_toReal.comp (measurable_pi_apply i)
      rw [Measure.map_map hm_back htoE, Measure.map_map (hm_back.comp htoE) hproj]
      refine Measure.map_congr (hρ_nn.mono fun w hw ↦ ?_)
      ext i; simp [toE, proj, ENNReal.toReal_ofReal (hw i.1)]
    rw [← hback μ hμ_nn, ← hback ν hν_nn, hE_eq]
  let C : Set (Set (ℕ → ℝ)) :=
    {E | ∃ (K : ℕ) (s : ℕ → Set ℝ), (∀ i < K, MeasurableSet (s i)) ∧
      E = Set.pi (Finset.range K) s}
  have hpi : IsPiSystem C := by
    rintro _ ⟨K₁, s₁, hs₁, rfl⟩ _ ⟨K₂, s₂, hs₂, rfl⟩ -
    let s' : ℕ → Set ℝ := fun i ↦ (if i < K₁ then s₁ i else univ) ∩ (if i < K₂ then s₂ i else univ)
    refine ⟨max K₁ K₂, s', fun i _ ↦ ?_, ?_⟩
    · dsimp [s']; split_ifs <;> simp_all [MeasurableSet.inter]
    · ext w; simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range, s']
      refine ⟨fun ⟨h1, h2⟩ i _ ↦ ⟨?_, ?_⟩, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
      · split_ifs with h; exacts [h1 i h, trivial]
      · split_ifs with h; exacts [h2 i h, trivial]
      · have hi' := (h i (lt_of_lt_of_le hi (le_max_left _ _))).1
        rwa [ite_eq_left hi] at hi'
      · have hi' := (h i (lt_of_lt_of_le hi (le_max_right _ _))).2
        rwa [ite_eq_left hi] at hi'
  have hgen : (inferInstance : MeasurableSpace (ℕ → ℝ)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, B, hB, rfl⟩
      refine MeasurableSpace.GenerateMeasurable.basic _ ⟨n + 1, fun i ↦ if i = n then B else univ,
        fun i _ ↦ by dsimp only; split_ifs <;> simp [hB], ?_⟩
      ext w; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      exact ⟨fun hB' i _ ↦ by split_ifs with hi; exacts [hi ▸ hB', trivial],
        fun h ↦ by simpa using h n (Nat.lt_succ_self n)⟩
    · rintro _ ⟨K, s, hs, rfl⟩
      exact MeasurableSet.pi (Finset.countable_toSet _) fun i hi ↦ hs i (Finset.mem_range.mp hi)
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ ↦ univ) hgen hpi
    (iUnion_const univ) (fun _ ↦ ⟨0, fun _ ↦ univ, by simp, by simp⟩)
    (fun _ ↦ measure_ne_top μ _) fun E hE ↦ ?_
  obtain ⟨K, s, hs, rfl⟩ := hE
  let rect : Set (Fin K → ℝ) := Set.univ.pi fun i : Fin K ↦ s i.1
  have hrect : MeasurableSet rect := MeasurableSet.univ_pi fun i ↦ hs i.1 i.2
  have hpre : (fun w : ℕ → ℝ ↦ fun i : Fin K ↦ w i.1) ⁻¹' rect = Set.pi (Finset.range K) s := by
    ext w; simp only [rect, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩
  have hm_proj : Measurable fun w : ℕ → ℝ ↦ fun i : Fin K ↦ w i.1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [← hpre, ← Measure.map_apply hm_proj hrect, ← Measure.map_apply hm_proj hrect, hfin_eq K]

/-- **Ferguson's Poisson–Kingman identity $\mathrm{PK}(L_{\mathrm{ga}, \theta}) = \mathrm{PD}(0,
\theta)$.** For every `θ > 0`, normalizing the ranked jumps of a Gamma Lévy process yields the
one-parameter Poisson–Dirichlet distribution `poissonDirichletLaw 0 θ`. -/
theorem poissonKingmanLaw_gammaLevyTail {θ : ℝ} (hθ : 0 < θ) :
    poissonKingmanLaw (gammaLevyTail θ) = poissonDirichletLaw 0 θ := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expOne
  let H : Measure ℝ := volume.restrict (Icc 0 1)
  have hH_prob : IsProbabilityMeasure H :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hH_null : NullSingletonClass H := ⟨fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left Real.volume_singleton⟩
  have hH_Ioc : H (Ioc (0 : ℝ) 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Icc_self, Real.volume_Ioc]; norm_num
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let P_U := Measure.infinitePi fun _ : ℕ ↦ H
  let P := P_E.prod P_U
  let D : (ℕ → ℝ) × (ℕ → ℝ) → Measure ℝ := fun p ↦
    discreteSimplexMeasure (poissonKingmanWeight (gammaLevyTail θ) p.1) p.2
  have hD_meas : Measurable D :=
    measurable_discreteSimplexMeasure.comp
      ((measurable_poissonKingmanWeight_pi (isLevyTail_gammaLevyTail hθ)).prodMap measurable_id)
  have hPY := (isPitmanYorProcess_zero_iff_isDirichletProcess hθ).mpr
    (isDirichletProcess_poissonKingmanWeight_gammaLevyTail H hθ)
  have hPD : HasLaw D (poissonDirichletProcessLaw 0 θ H) P :=
    (isPitmanYorProcess_iff_hasLaw_poissonDirichletProcessLaw.mp hPY).2.2.2.2.2.2
  have hae_ζ : ∀ᵐ ζ ∂P_U, (∀ n, ζ n ∈ Ioc (0 : ℝ) 1) ∧ Function.Injective ζ := by
    refine (ae_all_iff.mpr fun n ↦ ?_).and (ae_injective_infinitePi_of_nullSingletonClass H)
    have heval : HasLaw (fun ζ : ℕ → ℝ ↦ ζ n) H P_U :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ H) n).hasLaw
    rw [ae_iff, show {ζ : ℕ → ℝ | ¬ ζ n ∈ Ioc (0 : ℝ) 1} =
        (fun ζ : ℕ → ℝ ↦ ζ n) ⁻¹' (Ioc (0 : ℝ) 1)ᶜ by ext; simp,
      ← Measure.map_apply (f := fun ζ : ℕ → ℝ ↦ ζ n) (measurable_pi_apply n)
        measurableSet_Ioc.compl, heval.map_eq, prob_compl_eq_zero_iff measurableSet_Ioc]
    exact hH_Ioc
  have hL := isLevyTail_gammaLevyTail hθ
  have hsum_nat := summable_levyTailInv_gammaLevyTail hθ
  have hlhs_lim : ∀ᵐ p ∂P, ∀ n : ℕ,
      Tendsto (fun m : ℕ ↦ TauCeti.decreasingRearrangement (dyadicCellMass m (D p)) n)
        atTop (𝓝 (poissonKingmanWeight (gammaLevyTail θ) p.1 n)) := by
    have hae_w := (Measure.quasiMeasurePreserving_fst (μ := P_E) (ν := P_U)).ae
      (ae_pos_expArrival.and (ae_summable_levyTailInv_expArrival hL hsum_nat))
    filter_upwards [hae_w, Measure.quasiMeasurePreserving_snd.ae hae_ζ] with
      p ⟨he, hs⟩ ⟨hmem, hinj⟩ n
    exact tendsto_dyadicRearrangement_discreteSimplexMeasure
      (poissonKingmanWeight_mem_infiniteSimplex hL he hs)
      (strictAnti_poissonKingmanWeight hL he hs).antitone hmem hinj n
  have hrhs_lim : ∀ᵐ q ∂((poissonDirichletLaw 0 θ).prod P_U), ∀ n : ℕ,
      Tendsto (fun m : ℕ ↦
          TauCeti.decreasingRearrangement (dyadicCellMass m (discreteSimplexMeasure q.1 q.2)) n)
        atTop (𝓝 (q.1 n)) := by
    have h1 : ∀ᵐ w ∂poissonDirichletLaw 0 θ, w ∈ infiniteSimplex :=
      ae_mem_infiniteSimplex_poissonDirichletLaw (α := 0) (θ := θ) le_rfl zero_lt_one (by linarith)
    have h2 : ∀ᵐ w ∂poissonDirichletLaw 0 θ, Antitone w :=
      ae_antitone_poissonDirichletLaw (α := 0) (θ := θ) le_rfl zero_lt_one (by linarith)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h1.and h2),
      Measure.quasiMeasurePreserving_snd.ae hae_ζ] with q ⟨hw, hanti⟩ ⟨hmem, hinj⟩ n
    exact tendsto_dyadicRearrangement_discreteSimplexMeasure hw hanti hmem hinj n
  have hPK_prob := isProbabilityMeasure_poissonKingmanLaw hL
  have hPD_prob := isProbabilityMeasure_poissonDirichletLaw (α := 0) (θ := θ)
    le_rfl zero_lt_one (by linarith)
  have hPD_simp : ∀ᵐ w ∂poissonDirichletLaw 0 θ, ∀ n, 0 ≤ w n :=
    (ae_mem_infiniteSimplex_poissonDirichletLaw (α := 0) (θ := θ) le_rfl zero_lt_one
      (by linarith)).mono fun _ hw ↦ nonneg_of_mem_infiniteSimplex hw
  refine measure_pi_eq_of_forall_integral_exp_neg_sum_eq
    ((ae_mem_infiniteSimplex_poissonKingmanLaw hL hsum_nat).mono
      fun _ hw ↦ nonneg_of_mem_infiniteSimplex hw)
    hPD_simp fun K c ↦ ?_
  let φ : (ℕ → ℝ) → ℝ := fun w ↦ Real.exp (-∑ i : Fin K, (c i : ℝ) * w i.1)
  have hφ_cont : Continuous φ :=
    Real.continuous_exp.comp
      (by fun_prop : Continuous fun w : ℕ → ℝ ↦ -∑ i : Fin K, (c i : ℝ) * w i.1)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hφ_bound (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) : ‖φ w‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw0 i.1)
  have hcell_nn (m : ℕ) (μ : Measure ℝ) (n : ℕ) :
      0 ≤ TauCeti.decreasingRearrangement (dyadicCellMass m μ) n :=
    TauCeti.decreasingRearrangement_nonneg n
  have hstep (m : ℕ) :
      ∫ p, φ (TauCeti.decreasingRearrangement (dyadicCellMass m (D p))) ∂P =
        ∫ q, φ (TauCeti.decreasingRearrangement
          (dyadicCellMass m (discreteSimplexMeasure q.1 q.2)))
          ∂((poissonDirichletLaw 0 θ).prod P_U) := by
    let R := fun μ : Measure ℝ ↦ TauCeti.decreasingRearrangement (dyadicCellMass m μ)
    have hm1 : Measurable (R ∘ D) := (measurable_dyadicRearrangement m).comp hD_meas
    have hm2 : Measurable (R ∘ fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ discreteSimplexMeasure q.1 q.2) :=
      (measurable_dyadicRearrangement m).comp measurable_discreteSimplexMeasure
    change ∫ p, φ ((R ∘ D) p) ∂P =
      ∫ q, φ ((R ∘ fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ discreteSimplexMeasure q.1 q.2) q)
        ∂((poissonDirichletLaw 0 θ).prod P_U)
    rw [← integral_map (φ := R ∘ D) hm1.aemeasurable hφ_meas.aestronglyMeasurable,
      ← integral_map (φ := R ∘ fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ discreteSimplexMeasure q.1 q.2)
        hm2.aemeasurable hφ_meas.aestronglyMeasurable,
      ← Measure.map_map (measurable_dyadicRearrangement m) hD_meas,
      ← Measure.map_map (measurable_dyadicRearrangement m) measurable_discreteSimplexMeasure,
      hPD.map_eq, poissonDirichletProcessLaw_def]
  have hlim1 :
      Tendsto (fun m ↦ ∫ p, φ (TauCeti.decreasingRearrangement (dyadicCellMass m (D p))) ∂P)
        atTop (𝓝 (∫ w, φ w ∂poissonKingmanLaw (gammaLevyTail θ))) := by
    have h1 := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦
        (hφ_meas.comp ((measurable_dyadicRearrangement m).comp hD_meas)).aestronglyMeasurable)
      (integrable_const 1)
      (fun m ↦ ae_of_all _ fun p ↦ hφ_bound _ (hcell_nn m (D p)))
      (hlhs_lim.mono fun p hp ↦ hφ_cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hp))
    have h2 : ∫ p, φ (poissonKingmanWeight (gammaLevyTail θ) p.1) ∂P =
        ∫ w, φ w ∂poissonKingmanLaw (gammaLevyTail θ) := by
      rw [poissonKingmanLaw_def,
        integral_map (φ := poissonKingmanWeight (gammaLevyTail θ))
          (measurable_poissonKingmanWeight_pi hL).aemeasurable hφ_meas.aestronglyMeasurable]
      change ∫ p : (ℕ → ℝ) × (ℕ → ℝ),
        (φ ∘ poissonKingmanWeight (gammaLevyTail θ)) (Prod.fst p) ∂P = _
      rw [← integral_map measurable_fst.aemeasurable
          (hφ_meas.comp (measurable_poissonKingmanWeight_pi hL)).aestronglyMeasurable,
        Measure.map_fst_prod, measure_univ, one_smul]
      rfl
    rwa [h2] at h1
  have hlim2 :
      Tendsto (fun m ↦ ∫ q, φ (TauCeti.decreasingRearrangement
          (dyadicCellMass m (discreteSimplexMeasure q.1 q.2)))
          ∂((poissonDirichletLaw 0 θ).prod P_U))
        atTop (𝓝 (∫ w, φ w ∂poissonDirichletLaw 0 θ)) := by
    have h1 := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hφ_meas.comp ((measurable_dyadicRearrangement m).comp
        measurable_discreteSimplexMeasure)).aestronglyMeasurable)
      (integrable_const 1)
      (fun m ↦ ae_of_all _ fun q ↦ hφ_bound _ (hcell_nn m _))
      (hrhs_lim.mono fun q hq ↦ hφ_cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hq))
    have h2 : ∫ q : (ℕ → ℝ) × (ℕ → ℝ), φ q.1 ∂((poissonDirichletLaw 0 θ).prod P_U) =
        ∫ w, φ w ∂poissonDirichletLaw 0 θ := by
      rw [← integral_map (φ := (Prod.fst : (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ))
          measurable_fst.aemeasurable hφ_meas.aestronglyMeasurable,
        Measure.map_fst_prod, measure_univ, one_smul]
    rwa [h2] at h1
  simp_rw [hstep] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

end FergusonGamma

end PaperLib.ProbabilityTheory
