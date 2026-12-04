module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Statistics.Dependence.OrderStatisticMarginals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Uniform Order-Statistic Marginal and Spacing Distributions

Exact binomial tail formulas and multiplicative Chernoff concentration bounds for order statistics
and spacings of independent standard uniform random variables on `(0, 1]`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Beta and Polynomial Simplex Integrals**:
   - `PaperLib.ProbabilityTheory.integral_beta_density_Icc_eq_sum_binomial`: exact survival
     function of the `Beta(k + 1, n - k)` distribution as a cumulative binomial tail sum via
     telescoping derivatives and the fundamental theorem of calculus.
2. **Exact Binomial Laws for Marginal Order Statistics and Uniform Spacings**:
   - `PaperLib.ProbabilityTheory.uniform_orderStat_le_eq_binomial` and
     `PaperLib.ProbabilityTheory.uniform_orderStat_ge_eq_binomial`: exact binomial tail
     characterizations of the `k`-th order statistic `U_{(k)}` via Bernoulli indicator sums.
   - `PaperLib.ProbabilityTheory.uniform_orderStat_diff_ge_eq_binomial`: exact distribution of the
     spacing `U_{(j)} - U_{(i)}` (`i < j < n`), showing
     `P(U_{(j)} - U_{(i)} ≥ δ) = Bin(n, δ){m ≤ j - i - 1}` by integrating the bivariate pair
     density from `PaperLib.Statistics.Dependence.OrderStatisticMarginals`.
3. **Exponential Concentration and Exact Two-Sample Evaluation**:
   - `PaperLib.ProbabilityTheory.uniform_orderStat_diff_ge_le_exp`: sub-exponential upper tail
     bound `P(U_{(j)} - U_{(i)} ≥ C (j - i) / n) ≤ exp (-((C - 1)^2 / (2 C)) (j - i))` for `C ≥ 1`.
   - `PaperLib.ProbabilityTheory.uniform_orderStat_diff_ge_finTwo_eq`: concrete two-sample
     evaluation on `Fin 2 → ℝ` showing `P(U_{(1)} - U_{(0)} ≥ 1 / 2) = 1 / 4`.

## Main results

- `PaperLib.ProbabilityTheory.integral_beta_density_Icc_eq_sum_binomial`: beta survival integral to
  binomial cumulative sum identity.
- `PaperLib.ProbabilityTheory.uniform_orderStat_le_eq_binomial`,
  `PaperLib.ProbabilityTheory.uniform_orderStat_ge_eq_binomial`: exact binomial tail formulas for
  single uniform order statistics.
- `PaperLib.ProbabilityTheory.uniform_orderStat_diff_ge_eq_binomial`: exact binomial tail formula
  for uniform order-statistic spacings.
- `PaperLib.ProbabilityTheory.uniform_orderStat_diff_ge_le_exp`: multiplicative Chernoff tail bound
  for uniform order-statistic spacings.
- `PaperLib.ProbabilityTheory.uniform_orderStat_diff_ge_finTwo_eq`: exact `n = 2` uniform spacing
  probability evaluation.

## References

* Ronald Pyke, *Spacings*, J. Roy. Statist. Soc. Ser. B **27** (1965), 395–449,
  `doi:10.1111/j.2517-6161.1965.tb00602.x`.
* H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., Wiley, 2003,
  `doi:10.1002/0471722162`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A Nonasymptotic
  Theory of Independence*, Oxford University Press, 2013,
  `doi:10.1093/acprof:oso/9780199535255.001.0001`, ISBN `978-0-19-953525-5`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Beta polynomial integral and binomial tail identity -/

section BetaIntegrals

private lemma hasDerivAt_neg_sub_pow_div (c : ℝ) (b : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(c - t) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) ((c - x) ^ b) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ c - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub c
  have hpow : HasDerivAt (fun t : ℝ ↦ (c - t) ^ (b + 1))
      (((b + 1 : ℕ) : ℝ) * (c - x) ^ b * (-1)) x :=
    (hasDerivAt_pow (b + 1) (c - x)).comp x hsub
  have hdiv := hpow.neg.div_const ((b + 1 : ℕ) : ℝ)
  have hne : ((b + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
  have hval : -(((b + 1 : ℕ) : ℝ) * (c - x) ^ b * (-1)) / ((b + 1 : ℕ) : ℝ) = (c - x) ^ b := by
    field_simp [hne]
  rwa [hval] at hdiv

/-- Closed-form polynomial beta integral on `[0, c]`:
`∫ u in 0..c, u^i * (c - u)^b = (i! * b!) / (i + b + 1)! * c^(i + b + 1)` for `c : ℝ`. -/
private theorem integral_pow_mul_sub_pow (i b : ℕ) {c : ℝ} :
    ∫ u in (0 : ℝ)..c, u ^ i * (c - u) ^ b =
      ((i.factorial * b.factorial : ℕ) : ℝ) / (((i + b + 1).factorial : ℕ) : ℝ) *
        c ^ (i + b + 1) := by
  induction i generalizing b with
  | zero =>
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_neg_sub_pow_div c b x)
      (Continuous.intervalIntegrable (by fun_prop) 0 c)
    simp only [pow_zero, one_mul]
    rw [hftc]
    have hne : ((b + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    have hfac : (b + 1).factorial = (b + 1) * b.factorial := Nat.factorial_succ b
    have hbfac : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), neg_zero, zero_div, sub_zero,
      zero_sub, Nat.factorial_zero, one_mul, zero_add]
    rw [neg_div, neg_neg, hfac]
    push_cast
    field_simp [hne, hbfac]
  | succ i ih =>
    let uFn : ℝ → ℝ := fun t ↦ t ^ (i + 1)
    let uDeriv : ℝ → ℝ := fun t ↦ ((i + 1 : ℕ) : ℝ) * t ^ i
    let vFn : ℝ → ℝ := fun t ↦ -(c - t) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)
    let vDeriv : ℝ → ℝ := fun t ↦ (c - t) ^ b
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) c, HasDerivAt uFn (uDeriv x) x := fun x _ ↦ by
      simpa [uFn, uDeriv, Nat.add_sub_cancel] using hasDerivAt_pow (i + 1) x
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) c, HasDerivAt vFn (vDeriv x) x :=
      fun x _ ↦ hasDerivAt_neg_sub_pow_div c b x
    have hu' : IntervalIntegrable uDeriv volume 0 c :=
      Continuous.intervalIntegrable (by fun_prop) 0 c
    have hv' : IntervalIntegrable vDeriv volume 0 c :=
      Continuous.intervalIntegrable (by fun_prop) 0 c
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    change ∫ x in (0 : ℝ)..c, x ^ (i + 1) * (c - x) ^ b = _
    have hbc : uFn c * vFn c - uFn 0 * vFn 0 = 0 := by
      simp [uFn, vFn, sub_self, zero_pow (Nat.succ_ne_zero b),
        zero_pow (Nat.succ_ne_zero i)]
    have hrew : ∫ x in (0 : ℝ)..c, uDeriv x * vFn x =
        -(((i + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) *
          ∫ x in (0 : ℝ)..c, x ^ i * (c - x) ^ (b + 1) := by
      have hfun : (fun x ↦ uDeriv x * vFn x) =
          fun x ↦ (-(((i + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ))) * (x ^ i * (c - x) ^ (b + 1)) := by
        ext x
        dsimp only [uDeriv, vFn]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [show (fun x ↦ x ^ (i + 1) * (c - x) ^ b) = fun x ↦ uFn x * vDeriv x from rfl,
      hibp, hbc, hrew, ih (b + 1)]
    have hfac1 : (i + 1).factorial = (i + 1) * i.factorial := Nat.factorial_succ i
    have hfac2 : (b + 1).factorial = (b + 1) * b.factorial := Nat.factorial_succ b
    have hexp : i + (b + 1) + 1 = i + 1 + b + 1 := by omega
    have hne_b : ((b + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    have hne_den : (((i + 1 + b + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hexp, hfac1, hfac2]
    push_cast
    field_simp [hne_b, hne_den]
    ring

private lemma choose_mul_sub_mul_factorial_eq {n k : ℕ} (hk : k < n) :
    n.factorial / (k.factorial * (n - k - 1).factorial) = n.choose k * (n - k) := by
  have hdvd : k.factorial * (n - k - 1).factorial ∣ n.factorial := by
    have h1 := Nat.factorial_mul_factorial_dvd_factorial_add k (n - k - 1)
    have h2 : (k + (n - k - 1)).factorial ∣ n.factorial :=
      Nat.factorial_dvd_factorial (by omega)
    exact dvd_trans h1 h2
  have hpos : 0 < k.factorial * (n - k - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)
  refine (Nat.div_eq_iff_eq_mul_left hpos hdvd).mpr ?_
  have hch := Nat.choose_mul_factorial_mul_factorial hk.le
  have hsub : (n - k).factorial = (n - k) * (n - k - 1).factorial := by
    have hpos_nk : 0 < n - k := Nat.sub_pos_of_lt hk
    have h := Nat.factorial_succ (n - k - 1)
    rwa [Nat.sub_add_cancel hpos_nk] at h
  calc
    n.factorial = n.choose k * k.factorial * (n - k).factorial := hch.symm
    _ = n.choose k * k.factorial * ((n - k) * (n - k - 1).factorial) := by rw [hsub]
    _ = n.choose k * (n - k) * (k.factorial * (n - k - 1).factorial) := by ring

private lemma hasDerivAt_binom_term {n m : ℕ} (hm : m < n) (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Nat.choose n m : ℝ) * t ^ m * (1 - t) ^ (n - m))
      ((if m = 0 then (0 : ℝ) else
          ((Nat.choose n (m - 1) * (n - (m - 1)) : ℕ) : ℝ) *
            w ^ (m - 1) * (1 - w) ^ (n - (m - 1) - 1)) -
        ((Nat.choose n m * (n - m) : ℕ) : ℝ) * w ^ m * (1 - w) ^ (n - m - 1)) w := by
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub 1
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n - m))
      (-((n - m : ℕ) : ℝ) * (1 - w) ^ (n - m - 1)) w := by
    have h := (hasDerivAt_pow (n - m) (1 - w)).comp w hd_sub
    have hval : ((n - m : ℕ) : ℝ) * (1 - w) ^ (n - m - 1) * (-1) =
        -((n - m : ℕ) : ℝ) * (1 - w) ^ (n - m - 1) := by ring
    rwa [hval] at h
  cases m with
  | zero =>
    rw [Nat.sub_zero] at hd2
    simp only [pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul, ↓reduceIte,
      Nat.sub_zero, zero_sub]
    simpa only [neg_mul] using hd2
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (m' + 1)) (((m' + 1 : ℕ) : ℝ) * w ^ m') w :=
      hasDerivAt_pow (m' + 1) w
    have hprod :
        HasDerivAt (fun t : ℝ ↦ (Nat.choose n (m' + 1) : ℝ) * t ^ (m' + 1) *
            (1 - t) ^ (n - (m' + 1)))
          ((Nat.choose n (m' + 1) : ℝ) *
            (((m' + 1 : ℕ) : ℝ) * w ^ m' * (1 - w) ^ (n - (m' + 1)) +
              w ^ (m' + 1) * (-((n - (m' + 1) : ℕ) : ℝ) * (1 - w) ^ (n - (m' + 1) - 1)))) w :=
      ((hd1.mul hd2).const_mul (Nat.choose n (m' + 1) : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by dsimp; ring)
    have hch : n.choose (m' + 1) * (m' + 1) = n.choose m' * (n - m') :=
      Nat.choose_succ_right_eq n m'
    have hsub_eq : n - (m' + 1) = n - m' - 1 := by omega
    have hchR : (Nat.choose n (m' + 1) : ℝ) * ((m' + 1 : ℕ) : ℝ) =
        (Nat.choose n m' : ℝ) * ((n - m' : ℕ) : ℝ) := by exact_mod_cast hch
    have hval : (Nat.choose n (m' + 1) : ℝ) *
          (((m' + 1 : ℕ) : ℝ) * w ^ m' * (1 - w) ^ (n - (m' + 1)) +
            w ^ (m' + 1) * (-((n - (m' + 1) : ℕ) : ℝ) * (1 - w) ^ (n - (m' + 1) - 1))) =
        ((Nat.choose n m' * (n - m') : ℕ) : ℝ) * w ^ m' * (1 - w) ^ (n - m' - 1) -
          ((Nat.choose n (m' + 1) * (n - (m' + 1)) : ℕ) : ℝ) * w ^ (m' + 1) *
            (1 - w) ^ (n - (m' + 1) - 1) := by
      rw [hsub_eq]
      push_cast at hchR ⊢
      linear_combination w ^ m' * (1 - w) ^ (n - m' - 1) * hchR
    rwa [hval] at hprod

/-- Exact survival-function formula for the `Beta(k + 1, n - k)` density:
`∫ w in δ..1, (n! / (k! * (n - k - 1)!)) * w^k * (1 - w)^(n - k - 1) =
  ∑ m ∈ Finset.range (k + 1), (n.choose m) * δ^m * (1 - δ)^(n - m)`
for `k < n` and `δ : ℝ`. -/
theorem integral_beta_density_Icc_eq_sum_binomial {n k : ℕ} (hk : k < n) (δ : ℝ) :
    ∫ w in δ..1, ((n.factorial / (k.factorial * (n - k - 1).factorial) : ℕ) : ℝ) *
        w ^ k * (1 - w) ^ (n - k - 1) =
      ∑ m ∈ Finset.range (k + 1), (Nat.choose n m : ℝ) * δ ^ m * (1 - δ) ^ (n - m) := by
  let C : ℕ → ℝ → ℝ := fun m w ↦
    if m = 0 then 0 else ((Nat.choose n (m - 1) * (n - (m - 1)) : ℕ) : ℝ) *
      w ^ (m - 1) * (1 - w) ^ (n - (m - 1) - 1)
  let G : ℝ → ℝ := fun w ↦
    -∑ m ∈ Finset.range (k + 1), (Nat.choose n m : ℝ) * w ^ m * (1 - w) ^ (n - m)
  have hderiv : ∀ w : ℝ, HasDerivAt G
      (((n.factorial / (k.factorial * (n - k - 1).factorial) : ℕ) : ℝ) *
        w ^ k * (1 - w) ^ (n - k - 1)) w := by
    intro w
    have hterm : ∀ m ∈ Finset.range (k + 1),
        HasDerivAt (fun t : ℝ ↦ (Nat.choose n m : ℝ) * t ^ m * (1 - t) ^ (n - m))
          (C m w - C (m + 1) w) w := fun m hm ↦ by
      have hm_lt : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hk
      have hdm := hasDerivAt_binom_term hm_lt w
      simpa only [C, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hdm
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ m ∈ Finset.range (k + 1), (Nat.choose n m : ℝ) * t ^ m * (1 - t) ^ (n - m))
        (∑ m ∈ Finset.range (k + 1), (C m w - C (m + 1) w)) w :=
      (HasDerivAt.sum hterm).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp only [Finset.sum_apply])
    have htele : ∑ m ∈ Finset.range (k + 1), (C m w - C (m + 1) w) = C 0 w - C (k + 1) w :=
      Finset.sum_range_sub' (fun m ↦ C m w) (k + 1)
    have hneg := hsum.neg
    rw [htele] at hneg
    have hC0 : C 0 w = 0 := rfl
    have hCk : C (k + 1) w =
        ((n.factorial / (k.factorial * (n - k - 1).factorial) : ℕ) : ℝ) *
          w ^ k * (1 - w) ^ (n - k - 1) := by
      simp only [C, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        choose_mul_sub_mul_factorial_eq hk]
    rw [hC0, hCk, zero_sub, neg_neg] at hneg
    exact hneg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ ↦ hderiv w) (Continuous.intervalIntegrable (by fun_prop) δ 1)
  have hG1 : G 1 = 0 := by
    dsimp only [G]
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hnm : n - m ≠ 0 := by
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      omega
    simp [sub_self, zero_pow hnm]
  rw [hftc, hG1, zero_sub]
  dsimp only [G]
  rw [neg_neg]

end BetaIntegrals

/-! ### Exact binomial formulas for uniform order statistics -/

section MarginalBinomial

private lemma hasLaw_indicator_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hμs : (TauCeti.Probability.uniformMeasure 0 1).real s = δ) :
    HasLaw (fun ω ↦ if U ω ∈ s then (1 : ℕ) else 0) Ber((1 : ℕ), 0, ⟨δ, hδ0, hδ1⟩) P := by
  let p : unitInterval := ⟨δ, ⟨hδ0, hδ1⟩⟩
  let g : ℝ → ℕ := fun t ↦ if t ∈ s then 1 else 0
  have hg : Measurable g := Measurable.ite hs measurable_const measurable_const
  refine ⟨hg.aemeasurable.comp_aemeasurable hU.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ if U ω ∈ s then (1 : ℕ) else 0) = g ∘ U := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hU.aemeasurable, hU.map_eq]
  have : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [map_measureReal_apply hg (measurableSet_singleton k)]
  match k with
  | 0 =>
    have hpre : g ⁻¹' {0} = sᶜ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, g]
      split_ifs with ht <;> simp [ht]
    have hcompl := probReal_compl_eq_one_sub (μ := TauCeti.Probability.uniformMeasure 0 1) hs
    rw [hpre, hcompl, hμs]
    change 1 - δ = Ber((1 : ℕ), 0, p).real ({0} : Set ℕ)
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl]
  | 1 =>
    have hpre : g ⁻¹' {1} = s := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g]
      split_ifs with ht <;> simp [ht]
    rw [hpre, hμs]
    change δ = Ber((1 : ℕ), 0, p).real ({1} : Set ℕ)
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)]
  | k + 2 =>
    have hpre : g ⁻¹' {k + 2} = ∅ := by
      ext t
      by_cases ht : t ∈ s <;> simp [g, ht]
    rw [hpre, measureReal_empty]
    change 0 = Ber((1 : ℕ), 0, p).real ({k + 2} : Set ℕ)
    rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton (k + 2))
      (by simp) (by simp)]

private lemma hasLaw_indicator_le_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    HasLaw (fun ω ↦ if U ω ≤ δ then (1 : ℕ) else 0) Ber((1 : ℕ), 0, ⟨δ, hδ0, hδ1⟩) P := by
  have hIic : (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic δ) = δ := by
    have hcdf := TauCeti.Probability.cdf_uniformMeasure zero_lt_one δ
    rw [cdf_eq_real] at hcdf
    rw [hcdf]
    split_ifs with h0 h1
    · exact le_antisymm hδ0 h0
    · exact le_antisymm h1 hδ1
    · simp
  simpa [Set.mem_Iic] using
    hasLaw_indicator_uniform hU measurableSet_Iic hδ0 hδ1 hIic

private lemma hasLaw_indicator_lt_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    HasLaw (fun ω ↦ if U ω < δ then (1 : ℕ) else 0) Ber((1 : ℕ), 0, ⟨δ, hδ0, hδ1⟩) P := by
  have hIio : (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iio δ) = δ := by
    rw [measureReal_def, TauCeti.Probability.uniformMeasure_Iio zero_lt_one hδ1,
      sub_zero, sub_zero, div_one, ENNReal.toReal_ofReal hδ0]
  simpa [Set.mem_Iio] using
    hasLaw_indicator_uniform hU measurableSet_Iio hδ0 hδ1 hIio

/-- Lower-tail probability of a single uniform order statistic as a binomial upper tail:
`P(U_{(k)} ≤ δ) = Bin(n, δ) {m | k + 1 ≤ m}`. -/
theorem uniform_orderStat_le_eq_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hk : k < n) {U : Fin n → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ m, HasLaw (U m) (TauCeti.Probability.uniformMeasure 0 1) P)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | TauCeti.orderStatistic ⟨k, hk⟩ (fun m ↦ U m ω) ≤ δ} =
      Bin(n, ⟨δ, hδ0, hδ1⟩).real {m : ℕ | k + 1 ≤ m} := by
  let B : Fin n → Ω → ℕ := fun m ω ↦ if U m ω ≤ δ then 1 else 0
  have hindepB : iIndepFun B P := by
    have hmeas : ∀ _ : Fin n, Measurable (fun t : ℝ ↦ if t ≤ δ then (1 : ℕ) else 0) :=
      fun _ ↦ Measurable.ite measurableSet_Iic measurable_const measurable_const
    simpa [B, Function.comp_def] using hindep.comp (fun _ t ↦ if t ≤ δ then (1 : ℕ) else 0) hmeas
  have hlawB : ∀ m, HasLaw (B m) Ber((1 : ℕ), 0, ⟨δ, hδ0, hδ1⟩) P :=
    fun m ↦ hasLaw_indicator_le_uniform (hlaw m) hδ0 hδ1
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindepB hlawB
  rw [Fintype.card_fin] at hsum
  have hset : {ω | TauCeti.orderStatistic ⟨k, hk⟩ (fun m ↦ U m ω) ≤ δ} =
      {ω | k + 1 ≤ ∑ m : Fin n, B m ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le, B,
      Finset.sum_boole, Nat.cast_id]
  rw [hset]
  exact hsum.measureReal_eq (p := fun m : ℕ ↦ k + 1 ≤ m) .of_discrete

/-- Upper-tail probability of a single uniform order statistic as a binomial lower tail:
`P(δ ≤ U_{(k)}) = Bin(n, δ) {m | m ≤ k}`. -/
theorem uniform_orderStat_ge_eq_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hk : k < n) {U : Fin n → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ m, HasLaw (U m) (TauCeti.Probability.uniformMeasure 0 1) P)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ ≤ TauCeti.orderStatistic ⟨k, hk⟩ (fun m ↦ U m ω)} =
      Bin(n, ⟨δ, hδ0, hδ1⟩).real {m : ℕ | m ≤ k} := by
  let B : Fin n → Ω → ℕ := fun m ω ↦ if U m ω < δ then 1 else 0
  have hindepB : iIndepFun B P := by
    have hmeas : ∀ _ : Fin n, Measurable (fun t : ℝ ↦ if t < δ then (1 : ℕ) else 0) :=
      fun _ ↦ Measurable.ite measurableSet_Iio measurable_const measurable_const
    simpa [B, Function.comp_def] using hindep.comp (fun _ t ↦ if t < δ then (1 : ℕ) else 0) hmeas
  have hlawB : ∀ m, HasLaw (B m) Ber((1 : ℕ), 0, ⟨δ, hδ0, hδ1⟩) P :=
    fun m ↦ hasLaw_indicator_lt_uniform (hlaw m) hδ0 hδ1
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindepB hlawB
  rw [Fintype.card_fin] at hsum
  have hset : {ω | δ ≤ TauCeti.orderStatistic ⟨k, hk⟩ (fun m ↦ U m ω)} =
      {ω | ∑ m : Fin n, B m ω ≤ k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, B, Finset.sum_boole, Nat.cast_id]
    rw [← not_lt, TauCeti.orderStatistic_lt_iff, not_lt]
  rw [hset]
  exact hsum.measureReal_eq (p := fun m : ℕ ↦ m ≤ k) .of_discrete

end MarginalBinomial

/-! ### Exact binomial law and Chernoff bound for uniform order-statistic spacings -/

section SpacingBinomialAndChernoff

private lemma uniformMeasure_zero_one_eq_withDensity_real :
    TauCeti.Probability.uniformMeasure 0 1 =
      volume.withDensity fun t ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 t) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  congr 1 with t
  exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal t

private lemma uniformPDFReal_zero_one_nonneg (t : ℝ) :
    0 ≤ TauCeti.Probability.uniformPDFReal 0 1 t := by
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · rw [TauCeti.Probability.uniformPDFReal_of_mem ht]; norm_num
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem ht]

private lemma pair_coeff_mul_beta_coeff_eq {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    ((n.factorial / (i.factorial * (j - i - 1).factorial * (n - j - 1).factorial) : ℕ) : ℝ) *
      (((i.factorial * (n - j - 1).factorial : ℕ) : ℝ) /
        (((i + (n - j - 1) + 1).factorial : ℕ) : ℝ)) =
      ((n.factorial /
        ((j - i - 1).factorial * (n - (j - i - 1) - 1).factorial) : ℕ) : ℝ) := by
  let k := j - i - 1
  have hkn : k < n := by dsimp [k]; omega
  have hexp : i + (n - j - 1) + 1 = n - k - 1 := by dsimp [k]; omega
  have hdvd1 : i.factorial * k.factorial * (n - j - 1).factorial ∣ n.factorial := by
    have h1 := Nat.factorial_mul_factorial_dvd_factorial_add i k
    have h2 := Nat.factorial_mul_factorial_dvd_factorial_add (i + k) (n - j - 1)
    have h3 : (i + k + (n - j - 1)).factorial ∣ n.factorial :=
      Nat.factorial_dvd_factorial (by dsimp [k]; omega)
    exact dvd_trans (Nat.mul_dvd_mul_right h1 (n - j - 1).factorial) (dvd_trans h2 h3)
  have hdvd2 : k.factorial * (n - k - 1).factorial ∣ n.factorial := by
    have h1 := Nat.factorial_mul_factorial_dvd_factorial_add k (n - k - 1)
    have h2 : (k + (n - k - 1)).factorial ∣ n.factorial :=
      Nat.factorial_dvd_factorial (by omega)
    exact dvd_trans h1 h2
  have hnat1 : (n.factorial / (i.factorial * k.factorial * (n - j - 1).factorial)) *
      (i.factorial * (n - j - 1).factorial) * k.factorial = n.factorial := by
    have h := Nat.div_mul_cancel hdvd1
    linarith [mul_assoc (n.factorial / (i.factorial * k.factorial * (n - j - 1).factorial))
      (i.factorial * (n - j - 1).factorial) k.factorial]
  have hnat2 : (n.factorial / (k.factorial * (n - k - 1).factorial)) *
      (k.factorial * (n - k - 1).factorial) = n.factorial := Nat.div_mul_cancel hdvd2
  rw [hexp]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change ((n.factorial / (i.factorial * k.factorial * (n - j - 1).factorial) : ℕ) : ℝ) *
      (((i.factorial * (n - j - 1).factorial : ℕ) : ℝ) / ((n - k - 1).factorial : ℝ)) =
    ((n.factorial / (k.factorial * (n - k - 1).factorial) : ℕ) : ℝ)
  have h1R : ((n.factorial / (i.factorial * k.factorial * (n - j - 1).factorial) : ℕ) : ℝ) *
      ((i.factorial * (n - j - 1).factorial : ℕ) : ℝ) * (k.factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hnat1
  have h2R : ((n.factorial / (k.factorial * (n - k - 1).factorial) : ℕ) : ℝ) *
      ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) =
      (n.factorial : ℝ) := by exact_mod_cast hnat2
  have hmul : ((n.factorial / (i.factorial * k.factorial * (n - j - 1).factorial) : ℕ) : ℝ) *
      (((i.factorial * (n - j - 1).factorial : ℕ) : ℝ) / ((n - k - 1).factorial : ℝ)) *
        ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) = (n.factorial : ℝ) := by
    calc
      _ = ((n.factorial / (i.factorial * k.factorial * (n - j - 1).factorial) : ℕ) : ℝ) *
            ((i.factorial * (n - j - 1).factorial : ℕ) : ℝ) * (k.factorial : ℝ) := by
          field_simp [hnk0]
      _ = (n.factorial : ℝ) := h1R
  exact mul_right_cancel₀ (mul_ne_zero hk0 hnk0) (hmul.trans h2R.symm)

private lemma orderStatPairDensity_uniform_eq_zero_of_notMem {n i j : ℕ} (u v : ℝ)
    (hor : u ∉ Set.Ioc (0 : ℝ) 1 ∨ v ∉ Set.Ioc (0 : ℝ) 1) :
    orderStatPairDensity n i j (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformPDFReal 0 1) u v = 0 := by
  by_cases hbounds : i < j ∧ j < n
  · by_cases huv : u ≤ v
    · rw [orderStatPairDensity_of_le hbounds.1 hbounds.2 huv]
      rcases hor with hnu | hnv
      · simp [TauCeti.Probability.uniformPDFReal_of_notMem hnu]
      · simp [TauCeti.Probability.uniformPDFReal_of_notMem hnv]
    · exact orderStatPairDensity_of_gt (not_le.mp huv)
  · exact orderStatPairDensity_of_not_bounds hbounds _ _ _ _

private lemma orderStatPairDensity_uniform_shift_eq {n i j : ℕ} (hij : i < j) (hjn : j < n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (u w : ℝ) :
    ({p : ℝ × ℝ | δ ≤ p.2 - p.1}).indicator
        (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (orderStatPairDensity n i j
            (TauCeti.Probability.uniformMeasure 0 1)
            (TauCeti.Probability.uniformPDFReal 0 1) p.1 p.2))
        (u, u + w) =
      if w ∈ Set.Icc δ 1 then
        (Set.Ioc (0 : ℝ) (1 - w)).indicator
          (fun u ↦ ENNReal.ofReal
            (((n.factorial / (i.factorial * (j - i - 1).factorial * (n - j - 1).factorial) : ℕ) :
                ℝ) * w ^ (j - i - 1) * (u ^ i * (1 - w - u) ^ (n - j - 1)))) u
      else 0 := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let C : ℝ :=
    ((n.factorial / (i.factorial * (j - i - 1).factorial * (n - j - 1).factorial) : ℕ) : ℝ)
  have hcdf_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, cdf μ t = t := fun t ht ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one t]
    split_ifs with h0 h1
    · exact absurd ht.1 (not_lt.mpr h0)
    · rw [le_antisymm ht.2 h1]
    · simp
  by_cases hw : w ∈ Set.Icc δ 1
  · simp only [hw, ↓reduceIte]
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) (1 - w)
    · have hu01 : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 (by linarith [hw.1])⟩
      have huw01 : u + w ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨by linarith [hu.1, hw.1], by linarith [hu.2]⟩
      have huv : u ≤ u + w := by linarith [hw.1]
      have hS : (u, u + w) ∈ {p : ℝ × ℝ | δ ≤ p.2 - p.1} := by
        simp only [Set.mem_ofPred_eq, add_sub_cancel_left]
        exact hw.1
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hu,
        orderStatPairDensity_of_le hij hjn huv,
        hcdf_eq u hu01, hcdf_eq (u + w) huw01]
      have hsurv : survivalFun μ (u + w) = 1 - w - u := by
        rw [survivalFun_def, hcdf_eq (u + w) huw01]
        ring
      have hfu : TauCeti.Probability.uniformPDFReal 0 1 u = 1 := by
        rw [TauCeti.Probability.uniformPDFReal_of_mem hu01]
        norm_num
      have hfuw : TauCeti.Probability.uniformPDFReal 0 1 (u + w) = 1 := by
        rw [TauCeti.Probability.uniformPDFReal_of_mem huw01]
        norm_num
      rw [hsurv, hfu, hfuw]
      congr 1
      change C * u ^ i * (u + w - u) ^ (j - i - 1) * (1 - w - u) ^ (n - j - 1) * 1 * 1 =
        C * w ^ (j - i - 1) * (u ^ i * (1 - w - u) ^ (n - j - 1))
      ring_nf
    · rw [Set.indicator_of_notMem hu]
      by_cases hS : (u, u + w) ∈ {p : ℝ × ℝ | δ ≤ p.2 - p.1}
      · rw [Set.indicator_of_mem hS]
        have hor : u ∉ Set.Ioc (0 : ℝ) 1 ∨ u + w ∉ Set.Ioc (0 : ℝ) 1 := by
          by_contra hnot
          rw [not_or, not_not, not_not] at hnot
          exact hu ⟨hnot.1.1, by linarith [hnot.2.2]⟩
        rw [orderStatPairDensity_uniform_eq_zero_of_notMem u (u + w) hor, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hS]
  · simp only [hw, ↓reduceIte]
    by_cases hS : (u, u + w) ∈ {p : ℝ × ℝ | δ ≤ p.2 - p.1}
    · rw [Set.indicator_of_mem hS]
      have hdw : δ ≤ w := by simpa [Set.mem_ofPred_eq] using hS
      have hwgt : 1 < w := by
        by_contra hle
        exact hw ⟨hdw, not_lt.mp hle⟩
      have hor : u ∉ Set.Ioc (0 : ℝ) 1 ∨ u + w ∉ Set.Ioc (0 : ℝ) 1 := by
        by_cases hu0 : 0 < u
        · right; intro hmem; linarith [hmem.2]
        · left; intro hmem; exact hu0 hmem.1
      rw [orderStatPairDensity_uniform_eq_zero_of_notMem u (u + w) hor, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hS]

/-- Exact binomial tail distribution for a uniform order-statistic spacing:
for `i < j < n` and `δ ∈ [0, 1]`,
`P(δ ≤ U_{(j)} - U_{(i)}) = Bin(n, δ) {m | m ≤ j - i - 1}`. -/
theorem uniform_orderStat_diff_ge_eq_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n i j : ℕ} (hij : i < j) (hjn : j < n) {U : Fin n → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ ≤ TauCeti.orderStatistic ⟨j, hjn⟩ (fun k ↦ U k ω) -
        TauCeti.orderStatistic ⟨i, lt_trans hij hjn⟩ (fun k ↦ U k ω)} =
      Bin(n, ⟨δ, hδ0, hδ1⟩).real {m : ℕ | m ≤ j - i - 1} := by
  -- Step 1: Express `P(δ ≤ U_{(j)} - U_{(i)})` via the pair density and shift `v = u + w`.
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let f := TauCeti.Probability.uniformPDFReal 0 1
  let pair : Ω → ℝ × ℝ := fun ω ↦
    (TauCeti.orderStatistic ⟨i, lt_trans hij hjn⟩ (fun k ↦ U k ω),
      TauCeti.orderStatistic ⟨j, hjn⟩ (fun k ↦ U k ω))
  have hU_ae : AEMeasurable (fun ω k ↦ U k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  have hpair_ae : AEMeasurable pair P :=
    ((TauCeti.measurable_orderStatistic ⟨i, lt_trans hij hjn⟩).comp_aemeasurable hU_ae).prodMk
      ((TauCeti.measurable_orderStatistic ⟨j, hjn⟩).comp_aemeasurable hU_ae)
  have hmap := map_orderStatVec_pair_eq_withDensity hij hjn
    TauCeti.Probability.measurable_uniformPDFReal uniformPDFReal_zero_one_nonneg
    uniformMeasure_zero_one_eq_withDensity_real hindep hlaw
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | δ ≤ p.2 - p.1}
  have hSm : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_snd.sub measurable_fst)
  have hP_eq_map : P.real {ω | δ ≤ TauCeti.orderStatistic ⟨j, hjn⟩ (fun k ↦ U k ω) -
      TauCeti.orderStatistic ⟨i, lt_trans hij hjn⟩ (fun k ↦ U k ω)} =
      ((P.map pair) S).toReal := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hpair_ae hSm]
    rfl
  let G : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p : ℝ × ℝ ↦
    ENNReal.ofReal (orderStatPairDensity n i j μ f p.1 p.2)
  have hGm : Measurable G :=
    ((measurable_orderStatPairDensity μ
      TauCeti.Probability.measurable_uniformPDFReal).ennreal_ofReal).indicator hSm
  have hGshift_m : Measurable fun q : ℝ × ℝ ↦ G (q.1, q.1 + q.2) :=
    hGm.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hmapS : (P.map pair) S =
      ∫⁻ w : ℝ, ∫⁻ u : ℝ, G (u, u + w) := by
    rw [hmap, withDensity_apply _ hSm, ← lintegral_indicator hSm]
    change ∫⁻ p : ℝ × ℝ, G p ∂(volume.prod volume) = _
    rw [lintegral_prod _ hGm.aemeasurable]
    have hshift : ∫⁻ u : ℝ, (∫⁻ v : ℝ, G (u, v)) =
        ∫⁻ u : ℝ, (∫⁻ w : ℝ, G (u, u + w)) := by
      refine lintegral_congr fun u ↦ ?_
      exact (lintegral_add_left_eq_self (fun v ↦ G (u, v)) u).symm
    rw [hshift, ← lintegral_prod (fun q : ℝ × ℝ ↦ G (q.1, q.1 + q.2)) hGshift_m.aemeasurable,
      lintegral_prod_symm _ hGshift_m.aemeasurable]
  -- Step 2: Evaluate the inner `u`-integral via the closed-form beta simplex integral.
  let k := j - i - 1
  have hkn : k < n := by dsimp [k]; omega
  let C : ℝ :=
    ((n.factorial / (i.factorial * k.factorial * (n - j - 1).factorial) : ℕ) : ℝ)
  let B : ℝ :=
    ((n.factorial / (k.factorial * (n - k - 1).factorial) : ℕ) : ℝ)
  have hinner : ∀ w : ℝ, ∫⁻ u : ℝ, G (u, u + w) =
      (Set.Icc δ 1).indicator
        (fun w ↦ ENNReal.ofReal (B * w ^ k * (1 - w) ^ (n - k - 1))) w := by
    intro w
    have hfun : (fun u : ℝ ↦ G (u, u + w)) =
        fun u ↦ if w ∈ Set.Icc δ 1 then
          (Set.Ioc (0 : ℝ) (1 - w)).indicator
            (fun u ↦ ENNReal.ofReal (C * w ^ k * (u ^ i * (1 - w - u) ^ (n - j - 1)))) u
        else 0 := by
      ext u
      exact orderStatPairDensity_uniform_shift_eq hij hjn hδ0 u w
    rw [hfun]
    by_cases hw : w ∈ Set.Icc δ 1
    · simp only [hw, ↓reduceIte]
      rw [Set.indicator_of_mem hw, lintegral_indicator measurableSet_Ioc]
      have hw0 : 0 ≤ w := le_trans hδ0 hw.1
      have hcw : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
      have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 - w))),
          0 ≤ C * w ^ k * (u ^ i * (1 - w - u) ^ (n - j - 1)) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
        have hu0 : 0 ≤ u := hu.1.le
        have h1wu : 0 ≤ 1 - w - u := sub_nonneg.mpr hu.2
        positivity
      have hint : IntegrableOn
          (fun u : ℝ ↦ C * w ^ k * (u ^ i * (1 - w - u) ^ (n - j - 1)))
          (Set.Ioc (0 : ℝ) (1 - w)) :=
        Continuous.integrableOn_Ioc (by fun_prop)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← intervalIntegral.integral_of_le hcw, intervalIntegral.integral_const_mul,
        integral_pow_mul_sub_pow i (n - j - 1)]
      have hexp : i + (n - j - 1) + 1 = n - k - 1 := by dsimp [k]; omega
      have hcoeff := pair_coeff_mul_beta_coeff_eq hij hjn
      congr 1
      calc
        C * w ^ k *
            ((((i.factorial * (n - j - 1).factorial : ℕ) : ℝ) /
                (((i + (n - j - 1) + 1).factorial : ℕ) : ℝ)) *
              (1 - w) ^ (i + (n - j - 1) + 1))
          = (C * (((i.factorial * (n - j - 1).factorial : ℕ) : ℝ) /
                (((i + (n - j - 1) + 1).factorial : ℕ) : ℝ))) *
              w ^ k * (1 - w) ^ (i + (n - j - 1) + 1) := by ring
        _ = B * w ^ k * (1 - w) ^ (n - k - 1) := by rw [hcoeff, hexp]
    · simp only [hw, ↓reduceIte]
      rw [Set.indicator_of_notMem hw, lintegral_zero]
  -- Step 3: Evaluate the outer `w`-integral via the beta survival to binomial sum identity.
  have houter : (P.map pair) S =
      ENNReal.ofReal (Bin(n, ⟨δ, hδ0, hδ1⟩).real {m : ℕ | m ≤ k}) := by
    rw [hmapS]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc.symm]
    have hnn : ∀ᵐ w ∂(volume.restrict (Set.Ioc δ 1)),
        0 ≤ B * w ^ k * (1 - w) ^ (n - k - 1) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ ?_
      have hw0 : 0 ≤ w := le_trans hδ0 hw.1.le
      have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
      positivity
    have hint : IntegrableOn (fun w : ℝ ↦ B * w ^ k * (1 - w) ^ (n - k - 1)) (Set.Ioc δ 1) :=
      Continuous.integrableOn_Ioc (by fun_prop)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hδ1,
      integral_beta_density_Icc_eq_sum_binomial hkn δ,
      ← binomial_real_Iic_eq_sum n k ⟨δ, hδ0, hδ1⟩]
    rfl
  rw [hP_eq_map, houter, ENNReal.toReal_ofReal measureReal_nonneg]

/-- Multiplicative Chernoff bound for uniform order-statistic spacings:
for `i < j < n` and `C ≥ 1`,
`P(U_{(j)} - U_{(i)} ≥ C * (j - i) / n) ≤ exp (-((C - 1)^2 / (2 * C)) * (j - i))`. -/
theorem uniform_orderStat_diff_ge_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n i j : ℕ} (hij : i < j) (hjn : j < n) {U : Fin n → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    {C : ℝ} (hC : 1 ≤ C) :
    P.real {ω | C * ((j - i : ℕ) : ℝ) / (n : ℝ) ≤
        TauCeti.orderStatistic ⟨j, hjn⟩ (fun k ↦ U k ω) -
          TauCeti.orderStatistic ⟨i, lt_trans hij hjn⟩ (fun k ↦ U k ω)} ≤
      Real.exp (-((C - 1) ^ 2 / (2 * C)) * ((j - i : ℕ) : ℝ)) := by
  let δ : ℝ := C * ((j - i : ℕ) : ℝ) / (n : ℝ)
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hjn)
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  by_cases hδ1 : δ ≤ 1
  · rw [uniform_orderStat_diff_ge_eq_binomial hij hjn hindep hlaw hδ0 hδ1]
    have hsub : {m : ℕ | m ≤ j - i - 1} ⊆
        {m : ℕ | (m : ℝ) ≤ (1 - (1 - 1 / C)) * (((⟨δ, hδ0, hδ1⟩ : unitInterval) : ℝ) * n)} := by
      intro m hm
      simp only [Set.mem_ofPred_eq] at hm ⊢
      have hm_le : (m : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast le_trans hm (Nat.sub_le _ _)
      have hcalc : (1 - (1 - 1 / C)) * (δ * (n : ℝ)) = ((j - i : ℕ) : ℝ) := by
        dsimp [δ]
        field_simp [hC0.ne', hn0.ne']
        ring
      linarith
    have hmono : Bin(n, ⟨δ, hδ0, hδ1⟩).real {m : ℕ | m ≤ j - i - 1} ≤
        Bin(n, ⟨δ, hδ0, hδ1⟩).real
          {m : ℕ | (m : ℝ) ≤ (1 - (1 - 1 / C)) *
            (((⟨δ, hδ0, hδ1⟩ : unitInterval) : ℝ) * n)} :=
      measureReal_mono hsub
    have hchernoff := binomial_real_le_one_sub_mul_le_exp n ⟨δ, hδ0, hδ1⟩
      (show (0 : ℝ) ≤ 1 - 1 / C by rw [sub_nonneg, div_le_one hC0]; exact hC)
    refine (hmono.trans hchernoff).trans_eq ?_
    congr 1
    dsimp [δ]
    field_simp [hC0.ne', hn0.ne']
  · have hae : ∀ᵐ ω ∂P, ∀ k : Fin n, U k ω ∈ Set.Ioc (0 : ℝ) 1 := by
      refine ae_all_iff.mpr fun k ↦ ?_
      have hmeas : Measurable (fun x : ℝ ↦ x ∈ Set.Ioc (0 : ℝ) 1) :=
        measurableSet_setOfPred.mp measurableSet_Ioc
      rw [(hlaw k).ae_iff hmeas]
      exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hnull : P {ω | δ ≤ TauCeti.orderStatistic ⟨j, hjn⟩ (fun k ↦ U k ω) -
        TauCeti.orderStatistic ⟨i, lt_trans hij hjn⟩ (fun k ↦ U k ω)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hmem
      have hi_mem : U (Tuple.sort (fun k ↦ U k ω) ⟨i, lt_trans hij hjn⟩) ω ∈ Set.Ioc (0 : ℝ) 1 :=
        hmem _
      have hj_mem : U (Tuple.sort (fun k ↦ U k ω) ⟨j, hjn⟩) ω ∈ Set.Ioc (0 : ℝ) 1 :=
        hmem _
      have hdiff_le : TauCeti.orderStatistic ⟨j, hjn⟩ (fun k ↦ U k ω) -
          TauCeti.orderStatistic ⟨i, lt_trans hij hjn⟩ (fun k ↦ U k ω) ≤ 1 := by
        rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
        linarith [hi_mem.1, hj_mem.2]
      linarith [not_le.mp hδ1]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

/-- Exact two-sample uniform spacing evaluation: for two independent `Uniform(0, 1]` coordinates
on `Fin 2 → ℝ`, `P(U_{(1)} - U_{(0)} ≥ 1 / 2) = 1 / 4`. -/
theorem uniform_orderStat_diff_ge_finTwo_eq :
    (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {x : Fin 2 → ℝ | (1 / 2 : ℝ) ≤
        TauCeti.orderStatistic ⟨1, by decide⟩ x -
          TauCeti.orderStatistic ⟨0, by decide⟩ x} = 1 / 4 := by
  let P : Measure (Fin 2 → ℝ) :=
    Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1
  let U : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k x ↦ x k
  have hindep : iIndepFun U P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ k : Fin 2, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun k ↦
      (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) k).hasLaw
  have hbin := uniform_orderStat_diff_ge_eq_binomial (n := 2) (i := 0) (j := 1)
    Nat.zero_lt_one (by decide) hindep hlaw (δ := 1 / 2) (by norm_num) (by norm_num)
  have hset : ({m : ℕ | m ≤ 1 - 0 - 1} : Set ℕ) = {0} := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
  change P.real {x : Fin 2 → ℝ | (1 / 2 : ℝ) ≤
    TauCeti.orderStatistic ⟨1, by decide⟩ (fun k ↦ U k x) -
      TauCeti.orderStatistic ⟨0, by decide⟩ (fun k ↦ U k x)} = 1 / 4
  rw [hbin, hset, binomial_real_zero]
  norm_num

end SpacingBinomialAndChernoff

end PaperLib.ProbabilityTheory
