module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Pelekis–Ramon–Wang Binomial-Factor Concentration Inequalities

This module establishes the Pelekis–Ramon–Wang binomial-factor upper- and lower-tail concentration
inequalities for finite sums of mutually independent `[0, 1]`-valued random variables with common
mean, together with the underlying Hoeffding binomial convex-order comparison and binomial
hinge-moment inequality:

1. **Hoeffding's convex comparison for independent `[0, 1]` sums against `Bin(ℝ, n, p)`**:
   - `ProbabilityTheory.binomExpect` (`binomExpect_def`, `binomExpect_zero`, `binomExpect_succ`):
     expectation functional of a real-valued function against `Bin(ℝ, n, p)` and its Pascal
     one-step recurrence.
   - `ProbabilityTheory.iIndepFun.integral_convexOn_sum_le_binomial`: for mutually independent,
     a.e. measurable random variables `(X i)_{i ∈ s}` taking values in `[0, 1]` a.e. with common
     mean `p ∈ [0, 1]`, and every convex function `f : ℝ → ℝ`,
     `∫ ω, f (∑ i ∈ s, X i ω) ∂μ ≤ ∫ x, f x ∂Bin(ℝ, s.card, p)`.
2. **Binomial hinge-moment bound**:
   - `ProbabilityTheory.binomial_hinge_expectation_le`: for `0 < p < 1` and `n * p < t ≤ n`,
     `∑ k ∈ Finset.Icc t n, ((k : ℝ) - t + 1) * P(Bin(n, p) = k)` is bounded above by
     `((t : ℝ) - t * p) / ((t : ℝ) - n * p) * Bin(n, p).real {k | t ≤ k}`.
3. **Pelekis–Ramon–Wang upper-tail and lower-tail inequalities**:
   - `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_pelekisRamonWang`: upper-tail bound
     `μ.real {ω | (t : ℝ) ≤ ∑ i ∈ s, X i ω}` is bounded above by
     `((t : ℝ) - t * p) / ((t : ℝ) - s.card * p) * Bin(s.card, p).real {k | t ≤ k}`
     for `(s.card : ℝ) * p < t ≤ s.card`.
   - `ProbabilityTheory.iIndepFun.measureReal_sum_ge_card_le` and
     `ProbabilityTheory.pelekisRamonWang_bound_self`: specialization to `t = s.card`, recovering
     `μ.real {ω | (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} ≤ p ^ s.card`.
   - `ProbabilityTheory.iIndepFun.measureReal_sum_le_le_pelekisRamonWang`: lower-tail dual
     `μ.real {ω | ∑ i ∈ s, L i ω ≤ (k : ℝ)}` is bounded above by
     `(R * ((s.card : ℝ) - k)) / ((s.card : ℝ) * R - k) * Bin(s.card, R).real {j | j ≤ k}`
     for `(k : ℝ) < (s.card : ℝ) * R`.
4. **Non-vacuity and strict-improvement witnesses**:
   - `ProbabilityTheory.exists_nontrivial_pelekisRamonWang_witness`: active `[Nontrivial]`
     witness on the four-dimensional i.i.d. standard uniform product space
     `(Fin 4 → ℝ, (uniformMeasure 0 1)^⊗4)` at `p = 1 / 2`, `t = 3`, and `k = 1`.
   - `ProbabilityTheory.pelekisRamonWang_strict_improvement_witness`: at `n = 4`, `p = 1 / 4`,
     `t = 2`, the Pelekis–Ramon–Wang bound evaluates to `201 / 512`, strictly improving on both
     Markov's bound `1 / 2` and Bentkus's bound `Real.exp 1 * (67 / 256)`.

## Main declarations

- `ProbabilityTheory.binomExpect`, `ProbabilityTheory.binomExpect_def`,
  `ProbabilityTheory.binomExpect_zero`, `ProbabilityTheory.binomExpect_succ`
- `ProbabilityTheory.iIndepFun.integral_convexOn_sum_le_binomial`
- `ProbabilityTheory.binomial_hinge_expectation_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_pelekisRamonWang`,
  `ProbabilityTheory.pelekisRamonWang_bound_self`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_card_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_le_le_pelekisRamonWang`
- `ProbabilityTheory.exists_nontrivial_pelekisRamonWang_witness`,
  `ProbabilityTheory.pelekisRamonWang_strict_improvement_witness`

## Source correspondence

- C. Pelekis, J. Ramon, and Y. Wang (2015), *A note on Hoeffding's inequality* (arXiv:1505.05378).
- W. Hoeffding (1963), *Probability inequalities for sums of bounded random variables*,
  J. Amer. Statist. Assoc. 58(301), 13–30.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Binomial Expectation Recurrence and Hoeffding's Convex Comparison -/

section HoeffdingConvexComparison

/-- Expectation of a real-valued function `f : ℝ → ℝ` with respect to the cast binomial law
`Bin(ℝ, n, p)`. -/
def binomExpect (n : ℕ) (p : unitInterval) (f : ℝ → ℝ) : ℝ :=
  ∫ x, f x ∂Bin(ℝ, n, p)

/-- Definitional unfolding of `binomExpect`. -/
theorem binomExpect_def (n : ℕ) (p : unitInterval) (f : ℝ → ℝ) :
    binomExpect n p f = ∫ x, f x ∂Bin(ℝ, n, p) :=
  rfl

/-- At `n = 0`, `Bin(ℝ, 0, p)` is the Dirac mass at `0`, so `binomExpect 0 p f = f 0`. -/
@[simp]
theorem binomExpect_zero (p : unitInterval) (f : ℝ → ℝ) :
    binomExpect 0 p f = f 0 := by
  rw [binomExpect_def, map_cast_binomial_zero, integral_dirac]

/-- One-step Pascal recurrence for `binomExpect`: conditioning on the last Bernoulli trial splits
`binomExpect (n + 1) p f` into `(1 - p) * binomExpect n p f + p * binomExpect n p (f (· + 1))`. -/
theorem binomExpect_succ (n : ℕ) (p : unitInterval) (f : ℝ → ℝ) :
    binomExpect (n + 1) p f =
      (1 - (p : ℝ)) * binomExpect n p f +
        (p : ℝ) * binomExpect n p (fun x ↦ f (x + 1)) := by
  simp only [binomExpect_def, integral_map_cast_binomial, smul_eq_mul,
    ← Nat.range_succ_eq_Iic]
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
          ((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ ((n + 1) - (k + 1)) * f ((k + 1 : ℕ) : ℝ) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - k) *
            f ((k : ℝ) + 1)) +
        ∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - k) *
            f ((k + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ n k]
    push_cast
    ring
  rw [hsplit]
  have h1 :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - k) *
            f ((k : ℝ) + 1) =
        (p : ℝ) * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * f ((k : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h0_term :
      ((n + 1).choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (n + 1 - 0) * f ((0 : ℕ) : ℝ) =
        (1 - (p : ℝ)) *
          ((n.choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (n - 0) * f ((0 : ℕ) : ℝ)) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, Nat.cast_zero]
    ring
  have h0_tail :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - k) *
            f ((k + 1 : ℕ) : ℝ) =
        (1 - (p : ℝ)) * ∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ (n - (k + 1)) * f ((k + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases hk_le.eq_or_lt with rfl | hk_lt
    · simp
    · have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
  have h0_sum :
      (∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ (n - (k + 1)) * f ((k + 1 : ℕ) : ℝ)) +
        ((n.choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (n - 0) * f ((0 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * f (k : ℝ) := by
    have hsucc :
        (∑ k ∈ Finset.range (n + 1),
            (n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
              (1 - (p : ℝ)) ^ (n - (k + 1)) * f ((k + 1 : ℕ) : ℝ)) +
          ((n.choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (n - 0) * f ((0 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (n + 2),
            (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * f (k : ℝ) := by
      simpa using (Finset.sum_range_succ'
        (fun k ↦ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * f (k : ℝ))
        (n + 1)).symm
    rw [hsucc, Finset.sum_range_succ]
    simp
  rw [h1, h0_term, h0_tail]
  calc
    (p : ℝ) * (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * f ((k : ℝ) + 1)) +
        (1 - (p : ℝ)) * (∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ (n - (k + 1)) * f ((k + 1 : ℕ) : ℝ)) +
        (1 - (p : ℝ)) *
          ((n.choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (n - 0) * f ((0 : ℕ) : ℝ))
        = (1 - (p : ℝ)) * ((∑ k ∈ Finset.range (n + 1),
            (n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
              (1 - (p : ℝ)) ^ (n - (k + 1)) * f ((k + 1 : ℕ) : ℝ)) +
            ((n.choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (n - 0) *
              f ((0 : ℕ) : ℝ))) +
          (p : ℝ) * ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
              f ((k : ℝ) + 1) := by ring
    _ = (1 - (p : ℝ)) * (∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * f (k : ℝ)) +
          (p : ℝ) * ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
              f ((k : ℝ) + 1) := by rw [h0_sum]

private theorem integral_convexOn_sum_le_binomial_aux {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : κ → Ω → ℝ} (hIndep : iIndepFun Y μ)
    (hMeas : ∀ i, AEMeasurable (Y i) μ)
    (hBdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (p : unitInterval) (hMean : ∀ i, ∫ ω, Y i ω ∂μ = (p : ℝ))
    (t : Finset κ) :
    ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
      ∫ ω, f (∑ i ∈ t, Y i ω) ∂μ ≤ binomExpect t.card p f := by
  classical
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  induction t using Finset.induction_on with
  | empty =>
    intro f _
    simp only [Finset.sum_empty, Finset.card_empty, binomExpect_zero]
    simp [measureReal_def]
  | @insert a t ha ih =>
    intro f hf
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ t, Y i ω
    have hS_meas : AEMeasurable S μ := Finset.aemeasurable_fun_sum t fun i _ ↦ hMeas i
    have hIndep_aS : IndepFun (Y a) S μ := by
      convert (hIndep.indepFun_finsetSum_of_notMem₀ hMeas ha).symm
      ext ω
      simp [S]
    have hS_bdd : ∀ᵐ ω ∂μ, S ω ∈ Set.Icc (0 : ℝ) (t.card : ℝ) := by
      have hall : ∀ᵐ ω ∂μ, ∀ i ∈ t, Y i ω ∈ Set.Icc (0 : ℝ) 1 :=
        t.eventually_all.mpr fun i _ ↦ hBdd i
      filter_upwards [hall] with ω hω
      refine ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1, ?_⟩
      calc
        ∑ i ∈ t, Y i ω ≤ ∑ _i ∈ t, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ (hω i hi).2
        _ = (t.card : ℝ) := by simp
    have hf_cont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    let F₀ : ℝ × ℝ → ℝ := fun z ↦
      f ((Set.projIcc (0 : ℝ) 1 zero_le_one z.1 : ℝ) +
        (Set.projIcc (0 : ℝ) (t.card : ℝ) (Nat.cast_nonneg t.card) z.2 : ℝ))
    have hF₀_cont : Continuous F₀ :=
      hf_cont.comp ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst |>.add
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd))
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z : ℝ × ℝ, ‖F₀ z‖ ≤ C := by
      obtain ⟨C, hC'⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := 1 + (t.card : ℝ))).exists_bound_of_continuousOn
          hf_cont.continuousOn
      refine ⟨C, fun z ↦ hC' _ ⟨?_, ?_⟩⟩
      · exact add_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one z.1).2.1
          (Set.projIcc (0 : ℝ) (t.card : ℝ) (Nat.cast_nonneg t.card) z.2).2.1
      · exact add_le_add (Set.projIcc (0 : ℝ) 1 zero_le_one z.1).2.2
          (Set.projIcc (0 : ℝ) (t.card : ℝ) (Nat.cast_nonneg t.card) z.2).2.2
    have hF₀_int_prod : Integrable F₀ ((μ.map (Y a)).prod (μ.map S)) :=
      Integrable.of_bound hF₀_cont.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
    have hS_map_bdd : ∀ᵐ z ∂(μ.map S), z ∈ Set.Icc (0 : ℝ) (t.card : ℝ) :=
      (ae_map_iff hS_meas measurableSet_Icc).mpr hS_bdd
    let g : ℝ → ℝ := fun y ↦ ∫ z, F₀ (y, z) ∂(μ.map S)
    have hg_int : ∀ y : ℝ, Integrable (fun z ↦ F₀ (y, z)) (μ.map S) := fun y ↦
      Integrable.of_bound
        (hF₀_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        C (Filter.Eventually.of_forall fun z ↦ hC (y, z))
    have hg_eq : ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 →
        g y = ∫ ω', f (y + S ω') ∂μ := by
      intro y hy
      dsimp only [g]
      have hcongr : (fun z ↦ F₀ (y, z)) =ᵐ[μ.map S] fun z ↦ f (y + z) := by
        filter_upwards [hS_map_bdd] with z hz
        simp only [F₀, Set.projIcc_of_mem zero_le_one hy,
          Set.projIcc_of_mem (Nat.cast_nonneg t.card) hz]
      have hf_add : Continuous (fun z ↦ f (y + z)) := by fun_prop
      rw [integral_congr_ae hcongr]
      exact integral_map hS_meas hf_add.aestronglyMeasurable
    have hg_int_omega : ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 →
        Integrable (fun ω' ↦ f (y + S ω')) μ := by
      intro y hy
      have hf_add : Continuous (fun z ↦ f (y + z)) := by fun_prop
      refine (integrable_map_measure hf_add.aestronglyMeasurable hS_meas).mp ?_
      refine (hg_int y).congr ?_
      filter_upwards [hS_map_bdd] with z hz
      simp only [F₀, Set.projIcc_of_mem zero_le_one hy,
        Set.projIcc_of_mem (Nat.cast_nonneg t.card) hz]
    have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
      refine ⟨convex_Icc 0 1, fun y₁ hy₁ y₂ hy₂ u v hu hv huv ↦ ?_⟩
      have hyuv : u * y₁ + v * y₂ ∈ Set.Icc (0 : ℝ) 1 :=
        (convex_Icc (0 : ℝ) 1) hy₁ hy₂ hu hv huv
      simp only [smul_eq_mul, g]
      rw [← integral_const_mul u, ← integral_const_mul v,
        ← integral_add ((hg_int y₁).const_mul u) ((hg_int y₂).const_mul v)]
      refine integral_mono_ae (hg_int (u * y₁ + v * y₂))
        (((hg_int y₁).const_mul u).add ((hg_int y₂).const_mul v)) ?_
      filter_upwards [hS_map_bdd] with z hz
      simp only [F₀, Set.projIcc_of_mem zero_le_one hyuv,
        Set.projIcc_of_mem zero_le_one hy₁, Set.projIcc_of_mem zero_le_one hy₂,
        Set.projIcc_of_mem (Nat.cast_nonneg t.card) hz]
      have hlin : (u * y₁ + v * y₂) + z = u * (y₁ + z) + v * (y₂ + z) := by
        linear_combination -z * huv
      rw [hlin]
      exact hf.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
    have hYa_int : Integrable (Y a) μ :=
      Integrable.of_bound (hMeas a).aestronglyMeasurable 1
        ((hBdd a).mono fun ω hω ↦ abs_le.2 ⟨by linarith [hω.1], hω.2⟩)
    have hgYa_int : Integrable (fun ω ↦ g (Y a ω)) μ :=
      (integrable_map_measure hF₀_int_prod.integral_prod_left.aestronglyMeasurable
        (hMeas a)).mp hF₀_int_prod.integral_prod_left
    have hrhs_int : Integrable (fun ω ↦ (1 - Y a ω) * g 0 + Y a ω * g 1) μ :=
      ((integrable_const 1).sub hYa_int).mul_const (g 0) |>.add (hYa_int.mul_const (g 1))
    have hstep1 :
        ∫ ω, f (∑ i ∈ insert a t, Y i ω) ∂μ = ∫ ω, g (Y a ω) ∂μ := by
      have hcongr : (fun ω ↦ f (∑ i ∈ insert a t, Y i ω)) =ᵐ[μ]
          fun ω ↦ F₀ (Y a ω, S ω) := by
        filter_upwards [hBdd a, hS_bdd] with ω hωa hωS
        rw [Finset.sum_insert ha]
        simp only [F₀, S, Set.projIcc_of_mem zero_le_one hωa,
          Set.projIcc_of_mem (Nat.cast_nonneg t.card) hωS]
      rw [integral_congr_ae hcongr,
        ← integral_map ((hMeas a).prodMk hS_meas) hF₀_cont.aestronglyMeasurable,
        hIndep_aS.map_prod_eq_prod_map_map (hMeas a) hS_meas,
        integral_prod F₀ hF₀_int_prod,
        ← integral_map (hMeas a) hF₀_int_prod.integral_prod_left.aestronglyMeasurable]
    have hstep2 :
        ∫ ω, g (Y a ω) ∂μ ≤ (1 - (p : ℝ)) * g 0 + (p : ℝ) * g 1 := by
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hmono : ∫ ω, g (Y a ω) ∂μ ≤
          ∫ ω, ((1 - Y a ω) * g 0 + Y a ω * g 1) ∂μ := by
        refine integral_mono_ae hgYa_int hrhs_int ?_
        filter_upwards [hBdd a] with ω hω
        have hconv := hg_conv.2 h0_mem h1_mem
          (sub_nonneg.mpr hω.2) hω.1 (sub_add_cancel 1 (Y a ω))
        simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv
        exact hconv
      refine hmono.trans_eq ?_
      have hsub_int : Integrable (fun ω ↦ (1 : ℝ) - Y a ω) μ :=
        (integrable_const (1 : ℝ)).sub hYa_int
      rw [integral_add (hsub_int.mul_const (g 0)) (hYa_int.mul_const (g 1)),
        integral_mul_const, integral_mul_const,
        integral_sub (integrable_const (1 : ℝ)) hYa_int, hMean a]
      simp [measureReal_def]
    let h : ℝ → ℝ := fun z ↦ (1 - (p : ℝ)) * f z + (p : ℝ) * f (z + 1)
    have hh_conv : ConvexOn ℝ Set.univ h := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ u v hu hv huv ↦ ?_⟩
      simp only [smul_eq_mul, h]
      have h1 : f (u * z₁ + v * z₂) ≤ u * f z₁ + v * f z₂ :=
        hf.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
      have hlin : (u * z₁ + v * z₂) + 1 = u * (z₁ + 1) + v * (z₂ + 1) := by
        linear_combination -huv
      have h2 : f ((u * z₁ + v * z₂) + 1) ≤ u * f (z₁ + 1) + v * f (z₂ + 1) := by
        rw [hlin]
        exact hf.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      calc
        (1 - (p : ℝ)) * f (u * z₁ + v * z₂) + (p : ℝ) * f ((u * z₁ + v * z₂) + 1)
            ≤ (1 - (p : ℝ)) * (u * f z₁ + v * f z₂) +
              (p : ℝ) * (u * f (z₁ + 1) + v * f (z₂ + 1)) := by gcongr
        _ = u * ((1 - (p : ℝ)) * f z₁ + (p : ℝ) * f (z₁ + 1)) +
              v * ((1 - (p : ℝ)) * f z₂ + (p : ℝ) * f (z₂ + 1)) := by ring
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hg0_eq : g 0 = ∫ ω', f (S ω') ∂μ := by
      rw [hg_eq h0_mem]
      simp [S]
    have hg1_eq : g 1 = ∫ ω', f (S ω' + 1) ∂μ := by
      rw [hg_eq h1_mem]
      simp_rw [add_comm (1 : ℝ) (S _)]
    have hfS0_int : Integrable (fun ω' ↦ f (S ω')) μ := by
      simpa using hg_int_omega h0_mem
    have hfS1_int : Integrable (fun ω' ↦ f (S ω' + 1)) μ := by
      simpa [add_comm] using hg_int_omega h1_mem
    have hstep3 :
        (1 - (p : ℝ)) * g 0 + (p : ℝ) * g 1 = ∫ ω', h (S ω') ∂μ := by
      rw [hg0_eq, hg1_eq, ← integral_const_mul (1 - (p : ℝ)), ← integral_const_mul (p : ℝ),
        ← integral_add (hfS0_int.const_mul (1 - (p : ℝ))) (hfS1_int.const_mul (p : ℝ))]
    have hstep4 :
        binomExpect t.card p h = binomExpect (insert a t).card p f := by
      rw [Finset.card_insert_of_notMem ha, binomExpect_succ, binomExpect_def,
        binomExpect_def, binomExpect_def]
      have hint0 : Integrable f Bin(ℝ, t.card, p) := integrable_map_cast_binomial f
      have hint1 : Integrable (fun x ↦ f (x + 1)) Bin(ℝ, t.card, p) :=
        integrable_map_cast_binomial (fun x ↦ f (x + 1))
      rw [integral_add (hint0.const_mul (1 - (p : ℝ))) (hint1.const_mul (p : ℝ)),
        integral_const_mul, integral_const_mul]
    exact le_of_eq_of_le hstep1
      (hstep2.trans (le_of_eq_of_le hstep3 ((ih h hh_conv).trans_eq hstep4)))

/-- **Hoeffding's convex comparison against the binomial law**: if `(X i)_{i ∈ s}` is a finite
family of mutually independent, a.e. measurable random variables taking values in `[0, 1]` a.e.
with common expectation `(p : ℝ)`, then for every convex function `f : ℝ → ℝ`,
`∫ ω, f (∑ i ∈ s, X i ω) ∂μ ≤ ∫ x, f x ∂Bin(ℝ, s.card, p)`. -/
theorem iIndepFun.integral_convexOn_sum_le_binomial {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hIndep : iIndepFun X μ) (s : Finset ι)
    (p : unitInterval) (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = (p : ℝ))
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∫ ω, f (∑ i ∈ s, X i ω) ∂μ ≤ ∫ x, f x ∂Bin(ℝ, s.card, p) := by
  have hle := integral_convexOn_sum_le_binomial_aux (hIndep.restrict s)
    (fun i ↦ hMeas i.1 i.2) (fun i ↦ hBdd i.1 i.2) p (fun i ↦ hMean i.1 i.2)
    Finset.univ f hf
  have hsum : ∀ ω, ∑ i : s, s.restrict X i ω = ∑ i ∈ s, X i ω :=
    fun ω ↦ Finset.sum_attach s (fun i ↦ X i ω)
  simp_rw [hsum] at hle
  simpa [binomExpect_def] using hle

end HoeffdingConvexComparison

/-! ### 2. Pelekis–Ramon–Wang Binomial Hinge-Moment Bound -/

section BinomialHingeBound

/-- **Pelekis–Ramon–Wang binomial hinge-moment inequality**: for `n t : ℕ` and `p ∈ (0, 1)` with
`n * p < t ≤ n`,
`∑ k ∈ Finset.Icc t n, ((k : ℝ) - t + 1) * P(Bin(n, p) = k)` is bounded above by
`((t : ℝ) - t * p) / ((t : ℝ) - n * p) * Bin(n, p).real {k | t ≤ k}`. -/
theorem binomial_hinge_expectation_le (n t : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hnp : (n : ℝ) * p < t) (htn : t ≤ n) :
    ∑ k ∈ Finset.Icc t n,
        ((k : ℝ) - t + 1) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) ≤
      ((t : ℝ) - t * p) / ((t : ℝ) - n * p) *
        ∑ k ∈ Finset.Icc t n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  let q : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hq_nn : ∀ k : ℕ, 0 ≤ q k := fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le k))
      (pow_nonneg h1p.le (n - k))
  let S₀ : ℝ := ∑ k ∈ Finset.Icc t n, q k
  let S₁ : ℝ := ∑ k ∈ Finset.Icc t n, ((k : ℝ) - t + 1) * q k
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun k _ ↦ hq_nn k
  have hS₁_nn : 0 ≤ S₁ := by
    refine Finset.sum_nonneg fun k hk ↦ mul_nonneg ?_ (hq_nn k)
    have htk : (t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
    linarith
  have hstep : ∀ j ∈ Finset.Ico t n,
      ((t : ℝ) + 1) * (1 - p) * (((j : ℝ) - t + 1) * q (j + 1)) ≤
        ((n : ℝ) - t) * p * (((j : ℝ) - t + 1) * q j) := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨htj, hjn⟩
    have hid :
        ((j : ℝ) + 1) * (1 - p) * q (j + 1) = ((n : ℝ) - j) * p * q j := by
      dsimp only [q]
      have hchooseNat : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) :=
        Nat.choose_succ_right_eq n j
      have hchoose :
          (n.choose (j + 1) * (j + 1) : ℝ) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
        exact_mod_cast hchooseNat
      have hsub_pow : (1 - p) ^ (n - j) = (1 - p) * (1 - p) ^ (n - (j + 1)) := by
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ']
      have hcast_sub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn.le
      calc
        ((j : ℝ) + 1) * (1 - p) *
            ((n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)))
            = (n.choose (j + 1) * (j + 1) : ℝ) * p ^ (j + 1) *
                ((1 - p) * (1 - p) ^ (n - (j + 1))) := by ring
        _ = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) := by
            rw [hchoose, hsub_pow]
        _ = ((n : ℝ) - j) * p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
            rw [hcast_sub, pow_succ']
            ring
    have hwt_nn : 0 ≤ (j : ℝ) - t + 1 := by
      have htj' : (t : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr htj
      linarith
    have htj' : (t : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr htj
    calc
      ((t : ℝ) + 1) * (1 - p) * (((j : ℝ) - t + 1) * q (j + 1))
          = ((j : ℝ) - t + 1) * (((t : ℝ) + 1) * (1 - p) * q (j + 1)) := by ring
      _ ≤ ((j : ℝ) - t + 1) * (((j : ℝ) + 1) * (1 - p) * q (j + 1)) := by
          gcongr
      _ = ((j : ℝ) - t + 1) * (((n : ℝ) - j) * p * q j) := by rw [hid]
      _ ≤ ((j : ℝ) - t + 1) * (((n : ℝ) - t) * p * q j) := by
          gcongr
      _ = ((n : ℝ) - t) * p * (((j : ℝ) - t + 1) * q j) := by ring
  have hsum_lhs :
      ∑ j ∈ Finset.Ico t n, ((j : ℝ) - t + 1) * q (j + 1) = S₁ - S₀ := by
    have hS_sub : S₁ - S₀ = ∑ k ∈ Finset.Icc t n, ((k : ℝ) - t) * q k := by
      simp only [S₁, S₀, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hIcc_eq : Finset.Icc t n = insert t (Finset.Icc (t + 1) n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hS_sub, hIcc_eq, Finset.sum_insert (by simp)]
    simp only [sub_self, zero_mul, zero_add]
    symm
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_Ico.mpr
        ⟨Nat.le_sub_of_add_le (Finset.mem_Icc.mp hk).1,
          (Nat.sub_lt ((Nat.zero_lt_succ t).trans_le (Finset.mem_Icc.mp hk).1)
            zero_lt_one).trans_le (Finset.mem_Icc.mp hk).2⟩)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 : 1 ≤ k₁ := (Nat.zero_lt_succ t).trans_le (Finset.mem_Icc.mp hk₁).1
        have h2 : 1 ≤ k₂ := (Nat.zero_lt_succ t).trans_le (Finset.mem_Icc.mp hk₂).1
        omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr
        ⟨Nat.succ_le_succ (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2⟩,
        Nat.add_sub_cancel j 1⟩)
      (fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Nat.zero_lt_succ t).trans_le (Finset.mem_Icc.mp hk).1
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hcast, Nat.sub_add_cancel hk1]
    ring
  have hsum_rhs :
      ∑ j ∈ Finset.Ico t n, ((j : ℝ) - t + 1) * q j ≤ S₁ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩)
      fun k hk _ ↦ mul_nonneg ?_ (hq_nn k)
    have htk : (t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
    linarith
  have hsum_ineq :
      ((t : ℝ) + 1) * (1 - p) * (S₁ - S₀) ≤ ((n : ℝ) - t) * p * S₁ := by
    have hnt_nn : 0 ≤ ((n : ℝ) - t) * p :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr htn)) hp0.le
    calc
      ((t : ℝ) + 1) * (1 - p) * (S₁ - S₀)
          = ∑ j ∈ Finset.Ico t n,
              ((t : ℝ) + 1) * (1 - p) * (((j : ℝ) - t + 1) * q (j + 1)) := by
            rw [← hsum_lhs, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.Ico t n,
              ((n : ℝ) - t) * p * (((j : ℝ) - t + 1) * q j) :=
            Finset.sum_le_sum hstep
      _ = ((n : ℝ) - t) * p * ∑ j ∈ Finset.Ico t n, ((j : ℝ) - t + 1) * q j := by
            rw [← Finset.mul_sum]
      _ ≤ ((n : ℝ) - t) * p * S₁ := mul_le_mul_of_nonneg_left hsum_rhs hnt_nn
  let A : ℝ := ((t : ℝ) + 1) * (1 - p)
  let B : ℝ := ((n : ℝ) - t) * p
  have hAB : 0 < A - B := by
    have hdiff : A - B = ((t : ℝ) - n * p) + (1 - p) := by
      dsimp only [A, B]
      ring
    linarith
  have hrearr : (A - B) * S₁ ≤ A * S₀ := by
    change A * (S₁ - S₀) ≤ B * S₁ at hsum_ineq
    linarith
  have htnp : 0 < (t : ℝ) - n * p := sub_pos.mpr hnp
  have hcmp : ((t : ℝ) - n * p) * A ≤ ((t : ℝ) - t * p) * (A - B) := by
    have hdiff : ((t : ℝ) - t * p) * (A - B) - ((t : ℝ) - n * p) * A =
        (1 - p) * ((n : ℝ) - t) * p := by
      dsimp only [A, B]
      ring
    have hnonneg : 0 ≤ (1 - p) * ((n : ℝ) - t) * p :=
      mul_nonneg (mul_nonneg h1p.le (sub_nonneg.mpr (Nat.cast_le.mpr htn))) hp0.le
    linarith
  have hmul_AB :
      (A - B) * (((t : ℝ) - n * p) * S₁) ≤ (A - B) * (((t : ℝ) - t * p) * S₀) := by
    calc
      (A - B) * (((t : ℝ) - n * p) * S₁)
          = ((t : ℝ) - n * p) * ((A - B) * S₁) := by ring
      _ ≤ ((t : ℝ) - n * p) * (A * S₀) := mul_le_mul_of_nonneg_left hrearr htnp.le
      _ = (((t : ℝ) - n * p) * A) * S₀ := by ring
      _ ≤ (((t : ℝ) - t * p) * (A - B)) * S₀ := mul_le_mul_of_nonneg_right hcmp hS₀_nn
      _ = (A - B) * (((t : ℝ) - t * p) * S₀) := by ring
  have hcleared : ((t : ℝ) - n * p) * S₁ ≤ ((t : ℝ) - t * p) * S₀ :=
    le_of_mul_le_mul_left hmul_AB hAB
  change S₁ ≤ ((t : ℝ) - t * p) / ((t : ℝ) - n * p) * S₀
  rw [div_mul_eq_mul_div, le_div_iff₀' htnp]
  exact hcleared

end BinomialHingeBound

/-! ### 3. Pelekis–Ramon–Wang Upper-Tail and Lower-Tail Inequalities -/

section PelekisRamonWangTail

private lemma binomial_real_ge_eq_sum (n t : ℕ) (p : unitInterval) :
    Bin(n, p).real {k | t ≤ k} =
      ∑ k ∈ Finset.Icc t n, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  have hae : ∀ᵐ k ∂Bin(n, p), k ≤ n :=
    ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))
  have hcongr : ({k : ℕ | t ≤ k} : Set ℕ) =ᵐ[Bin(n, p)] (Finset.Icc t n : Set ℕ) := by
    filter_upwards [hae] with k hk
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨fun htk ↦ ⟨htk, hk⟩, fun h ↦ h.1⟩
  rw [measureReal_congr hcongr, ← MeasureTheory.sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact binomial_real_singleton n k p

/-- **Pelekis–Ramon–Wang upper-tail inequality**: if `(X i)_{i ∈ s}` is a finite family of
mutually independent, a.e. measurable `[0, 1]`-valued random variables with common mean
`p ∈ (0, 1)`, and `(s.card : ℝ) * p < t ≤ s.card`, then
`μ.real {ω | (t : ℝ) ≤ ∑ i ∈ s, X i ω}` is bounded above by
`((t : ℝ) - t * p) / ((t : ℝ) - s.card * p) * Bin(s.card, p).real {k | t ≤ k}`. -/
theorem iIndepFun.measureReal_sum_ge_le_pelekisRamonWang {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hIndep : iIndepFun X μ) (s : Finset ι)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = p)
    (t : ℕ) (hnp : (s.card : ℝ) * p < t) (htn : t ≤ s.card) :
    μ.real {ω | (t : ℝ) ≤ ∑ i ∈ s, X i ω} ≤
      ((t : ℝ) - t * p) / ((t : ℝ) - s.card * p) *
        Bin(s.card, ⟨p, hp0.le, hp1.le⟩).real {k | t ≤ k} := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
  let f : ℝ → ℝ := fun x ↦ max 0 (x - ((t : ℝ) - 1))
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, f]
    refine max_le (by positivity) ?_
    have hlin : a * x + b * y - ((t : ℝ) - 1) =
        a * (x - ((t : ℝ) - 1)) + b * (y - ((t : ℝ) - 1)) := by
      linear_combination ((t : ℝ) - 1) * hab
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb)
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
  have hS_meas : AEMeasurable S μ := Finset.aemeasurable_fun_sum s hMeas
  have hS_bdd : ∀ᵐ ω ∂μ, S ω ∈ Set.Icc (0 : ℝ) (s.card : ℝ) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      s.eventually_all.mpr hBdd
    filter_upwards [hall] with ω hω
    refine ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1, ?_⟩
    calc
      ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ (hω i hi).2
      _ = (s.card : ℝ) := by simp
  have hfS_int : Integrable (fun ω ↦ f (S ω)) μ := by
    have hf_cont : Continuous f := continuous_const.max (continuous_id.sub continuous_const)
    refine Integrable.of_bound (hf_cont.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable
      ((s.card : ℝ) + 1) ?_
    filter_upwards [hS_bdd] with ω hω
    have h0 : 0 ≤ f (S ω) := le_max_left 0 _
    have h1 : f (S ω) ≤ (s.card : ℝ) + 1 := by
      refine max_le (by positivity) ?_
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith [hω.2]
    exact abs_le.2 ⟨by linarith, h1⟩
  let A' : Set Ω := (hS_meas.mk S) ⁻¹' Set.Ici (t : ℝ)
  have hA'_meas : MeasurableSet A' := hS_meas.measurable_mk measurableSet_Ici
  have hA_ae : ({ω | (t : ℝ) ≤ S ω} : Set Ω) =ᵐ[μ] A' := by
    filter_upwards [hS_meas.ae_eq_mk] with ω hω
    simp only [A', Set.mem_preimage, Set.mem_Ici, hω]
  have hmarkov : μ.real {ω | (t : ℝ) ≤ S ω} ≤ ∫ ω, f (S ω) ∂μ := by
    rw [measureReal_congr hA_ae, ← integral_indicator_one hA'_meas]
    refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hA'_meas) hfS_int ?_
    filter_upwards [hS_meas.ae_eq_mk] with ω hω
    by_cases hmem : ω ∈ A'
    · have hle : (t : ℝ) ≤ S ω := by
        rw [hω]
        exact hmem
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact le_trans (by linarith) (le_max_right 0 (S ω - ((t : ℝ) - 1)))
    · rw [Set.indicator_of_notMem hmem]
      exact le_max_left 0 _
  have hconv_cmp := hIndep.integral_convexOn_sum_le_binomial s pI hMeas hBdd hMean hf_conv
  have hbinom_eq :
      ∫ x, f x ∂Bin(ℝ, s.card, pI) =
        ∑ k ∈ Finset.Icc t s.card,
          ((k : ℝ) - t + 1) * ((s.card.choose k : ℝ) * p ^ k * (1 - p) ^ (s.card - k)) := by
    rw [integral_map_cast_binomial]
    have hsub : Finset.Icc t s.card ⊆ Finset.Iic s.card :=
      fun k hk ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have htk : (t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
      have hmax : f (k : ℝ) = (k : ℝ) - t + 1 := by
        dsimp only [f]
        rw [max_eq_right (by linarith)]
        ring
      simp only [smul_eq_mul, pI, hmax]
      ring
    · intro k hk hkn
      have hlt : k < t := by
        by_contra hge
        exact hkn (Finset.mem_Icc.mpr ⟨not_lt.mp hge, Finset.mem_Iic.mp hk⟩)
      have hk_le : (k : ℝ) ≤ (t : ℝ) - 1 := by
        have hsucc : k + 1 ≤ t := hlt
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hsucc
        push_cast at hcast
        linarith
      have hmax : f (k : ℝ) = 0 := max_eq_left (by linarith)
      simp [smul_eq_mul, hmax]
  have hhinge := binomial_hinge_expectation_le s.card t p hp0 hp1 hnp htn
  calc
    μ.real {ω | (t : ℝ) ≤ ∑ i ∈ s, X i ω}
        ≤ ∫ ω, f (S ω) ∂μ := hmarkov
    _ ≤ ∫ x, f x ∂Bin(ℝ, s.card, pI) := hconv_cmp
    _ = ∑ k ∈ Finset.Icc t s.card,
          ((k : ℝ) - t + 1) * ((s.card.choose k : ℝ) * p ^ k * (1 - p) ^ (s.card - k)) :=
        hbinom_eq
    _ ≤ ((t : ℝ) - t * p) / ((t : ℝ) - s.card * p) *
          ∑ k ∈ Finset.Icc t s.card,
            (s.card.choose k : ℝ) * p ^ k * (1 - p) ^ (s.card - k) := hhinge
    _ = ((t : ℝ) - t * p) / ((t : ℝ) - s.card * p) * Bin(s.card, pI).real {k | t ≤ k} := by
        rw [← binomial_real_ge_eq_sum s.card t pI]

/-- At the extreme threshold `t = s.card`, the Pelekis–Ramon–Wang upper-tail factor reduces to
`1` and the binomial tail reduces to `p ^ n`. -/
theorem pelekisRamonWang_bound_self (n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ((n : ℝ) - n * p) / ((n : ℝ) - n * p) *
        Bin(n, ⟨p, hp0.le, hp1.le⟩).real {k | n ≤ k} =
      p ^ n := by
  let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : (n : ℝ) - n * p ≠ 0 := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hmul : 0 < (n : ℝ) * (1 - p) := mul_pos hn_pos h1p
    linarith
  have hdiv : ((n : ℝ) - n * p) / ((n : ℝ) - n * p) = 1 := div_self hden
  have htail : Bin(n, pI).real {k | n ≤ k} = p ^ n := by
    rw [binomial_real_ge_eq_sum n n pI, Finset.Icc_self, Finset.sum_singleton]
    simp [pI]
  rw [hdiv, one_mul, htail]

/-- **Pelekis–Ramon–Wang extreme-threshold specialization (`t = s.card`)**: for `0 < s.card` and
`0 < p < 1`, `μ.real {ω | (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} ≤ p ^ s.card`. -/
theorem iIndepFun.measureReal_sum_ge_card_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hIndep : iIndepFun X μ) (s : Finset ι)
    (hs : 0 < s.card) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = p) :
    μ.real {ω | (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} ≤ p ^ s.card := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs
  have hnp : (s.card : ℝ) * p < (s.card : ℝ) := by
    nlinarith
  have hprw := hIndep.measureReal_sum_ge_le_pelekisRamonWang s p hp0 hp1 hMeas hBdd hMean
    s.card hnp le_rfl
  exact hprw.trans_eq (pelekisRamonWang_bound_self s.card hs p hp0 hp1)

/-- **Pelekis–Ramon–Wang lower-tail inequality**: if `(L i)_{i ∈ s}` is a finite family of
mutually independent, a.e. measurable `[0, 1]`-valued random variables with common mean
`R ∈ (0, 1)`, and `(k : ℝ) < (s.card : ℝ) * R`, then
`μ.real {ω | ∑ i ∈ s, L i ω ≤ (k : ℝ)}` is bounded above by
`(R * ((s.card : ℝ) - k)) / ((s.card : ℝ) * R - k) * Bin(s.card, R).real {j | j ≤ k}`. -/
theorem iIndepFun.measureReal_sum_le_le_pelekisRamonWang {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ι → Ω → ℝ} (hIndep : iIndepFun L μ) (s : Finset ι)
    (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1)
    (hMeas : ∀ i ∈ s, AEMeasurable (L i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, L i ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ i ∈ s, ∫ ω, L i ω ∂μ = R)
    (k : ℕ) (hkR : (k : ℝ) < (s.card : ℝ) * R) :
    μ.real {ω | ∑ i ∈ s, L i ω ≤ (k : ℝ)} ≤
      (R * ((s.card : ℝ) - k)) / ((s.card : ℝ) * R - k) *
        Bin(s.card, ⟨R, hR0.le, hR1.le⟩).real {j | j ≤ k} := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hk_lt : k < s.card := by
    have hk_card : (k : ℝ) < (s.card : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg s.card
      nlinarith
    exact Nat.cast_lt.mp hk_card
  have hk_le : k ≤ s.card := hk_lt.le
  let X : ι → Ω → ℝ := fun i ω ↦ 1 - L i ω
  have hIndep_X : iIndepFun X μ :=
    hIndep.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hp0 : 0 < 1 - R := sub_pos.mpr hR1
  have hp1 : 1 - R < 1 := sub_lt_self 1 hR0
  have hMeas_X : ∀ i ∈ s, AEMeasurable (X i) μ :=
    fun i hi ↦ (measurable_const.sub measurable_id).comp_aemeasurable (hMeas i hi)
  have hBdd_X : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    filter_upwards [hBdd i hi] with ω hω
    exact ⟨sub_nonneg.mpr hω.2, sub_le_self 1 hω.1⟩
  have hMean_X : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 1 - R := by
    intro i hi
    have hLi_int : Integrable (L i) μ :=
      Integrable.of_bound (hMeas i hi).aestronglyMeasurable 1
        ((hBdd i hi).mono fun ω hω ↦ abs_le.2 ⟨by linarith [hω.1], hω.2⟩)
    rw [integral_sub (integrable_const 1) hLi_int, hMean i hi]
    simp [measureReal_def]
  have hcast_sub : ((s.card - k : ℕ) : ℝ) = (s.card : ℝ) - (k : ℝ) :=
    Nat.cast_sub hk_le
  have hnp_X : (s.card : ℝ) * (1 - R) < ((s.card - k : ℕ) : ℝ) := by
    rw [hcast_sub]
    linarith
  have hprw := hIndep_X.measureReal_sum_ge_le_pelekisRamonWang s (1 - R) hp0 hp1
    hMeas_X hBdd_X hMean_X (s.card - k) hnp_X (Nat.sub_le s.card k)
  have hevent :
      {ω | ∑ i ∈ s, L i ω ≤ (k : ℝ)} =
        {ω | ((s.card - k : ℕ) : ℝ) ≤ ∑ i ∈ s, X i ω} := by
    ext ω
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcast_sub, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hpref :
      (((s.card - k : ℕ) : ℝ) - ((s.card - k : ℕ) : ℝ) * (1 - R)) /
          (((s.card - k : ℕ) : ℝ) - (s.card : ℝ) * (1 - R)) =
        (R * ((s.card : ℝ) - k)) / ((s.card : ℝ) * R - k) := by
    rw [hcast_sub]
    congr 1 <;> ring
  let RI : unitInterval := ⟨R, hR0.le, hR1.le⟩
  have hpI_eq : (⟨1 - R, hp0.le, hp1.le⟩ : unitInterval) = unitInterval.symm RI :=
    Subtype.ext rfl
  have hbinom_dual :
      Bin(s.card, ⟨1 - R, hp0.le, hp1.le⟩).real {m | s.card - k ≤ m} =
        Bin(s.card, RI).real {j | j ≤ k} := by
    rw [hpI_eq, ← TauCeti.Probability.map_sub_binomial s.card RI,
      map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hae : ∀ᵐ j ∂Bin(s.card, RI), j ≤ s.card :=
      ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(s.card, RI)))
    have hcongr :
        ((fun j ↦ s.card - j) ⁻¹' {m : ℕ | s.card - k ≤ m} : Set ℕ) =ᵐ[Bin(s.card, RI)]
          ({j : ℕ | j ≤ k} : Set ℕ) := by
      filter_upwards [hae] with j hj
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      omega
    exact measureReal_congr hcongr
  rw [hevent]
  exact hprw.trans_eq (by rw [hpref, hbinom_dual])

end PelekisRamonWangTail

/-! ### 4. Non-Vacuity and Strict-Improvement Witnesses -/

section PelekisRamonWangWitnesses

/-- **Active non-vacuity witness**: on the nontrivial four-dimensional product space `Fin 4 → ℝ`
equipped with the fourfold product of the standard uniform distribution on `(0, 1]`, the
coordinate projections are mutually independent `[0, 1]`-valued random variables with common mean
`1 / 2`, and both the upper-tail (`t = 3`) and lower-tail (`k = 1`) Pelekis–Ramon–Wang inequalities
yield nontrivial bounds `0 < μ.real A ≤ 15 / 32 < 1`. -/
theorem exists_nontrivial_pelekisRamonWang_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (X : Fin 4 → Ω → ℝ),
      iIndepFun X μ ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 4)), AEMeasurable (X i) μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 4)), ∫ ω, X i ω ∂μ = (1 / 2 : ℝ)) ∧
        0 < μ.real {ω | (3 : ℝ) ≤ ∑ i : Fin 4, X i ω} ∧
        μ.real {ω | (3 : ℝ) ≤ ∑ i : Fin 4, X i ω} ≤ 15 / 32 ∧
        0 < μ.real {ω | ∑ i : Fin 4, X i ω ≤ (1 : ℝ)} ∧
        μ.real {ω | ∑ i : Fin 4, X i ω ≤ (1 : ℝ)} ≤ 15 / 32 := by
  let u : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ : Measure (Fin 4 → ℝ) := Measure.pi (fun _ : Fin 4 ↦ u)
  let X : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i ω ↦ ω i
  have hIndep : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin 4 ↦ u) (fun _ ↦ aemeasurable_id)
  have hMeas : ∀ i ∈ (Finset.univ : Finset (Fin 4)), AEMeasurable (X i) μ :=
    fun i _ ↦ (measurable_pi_apply i).aemeasurable
  have hBdd : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i _
    have hmp := measurePreserving_eval (fun _ : Fin 4 ↦ u) i
    have hae_u : ∀ᵐ x ∂μ.map (Function.eval i), x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hmp.map_eq]
      exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono
        fun _ hx ↦ Set.Ioc_subset_Icc_self hx
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hae_u
  have hMean : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      ∫ ω, X i ω ∂μ = (1 / 2 : ℝ) := by
    intro i _
    have hmp := measurePreserving_eval (fun _ : Fin 4 ↦ u) i
    have himg : ∫ y : ℝ, y ∂(μ.map (Function.eval i)) = ∫ ω, X i ω ∂μ :=
      integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
    rw [← himg, hmp.map_eq, TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]
    norm_num
  let pI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hbin_up : Bin(4, pI).real {k | 3 ≤ k} = 5 / 16 := by
    rw [binomial_real_ge_eq_sum 4 3 pI]
    have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num [pI]
  have hbin_low : Bin(4, pI).real {j | j ≤ 1} = 5 / 16 := by
    have hae : ∀ᵐ j ∂Bin(4, pI), j ≤ 4 :=
      ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(4, pI)))
    have hcongr :
        ({j : ℕ | j ≤ 1} : Set ℕ) =ᵐ[Bin(4, pI)] (({0, 1} : Finset ℕ) : Set ℕ) := by
      filter_upwards [hae] with j _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      omega
    rw [measureReal_congr hcongr, ← MeasureTheory.sum_measureReal_singleton,
      Finset.sum_pair (by decide)]
    simp only [binomial_real_singleton]
    norm_num [pI]
  have hup_le : μ.real {ω | (3 : ℝ) ≤ ∑ i : Fin 4, X i ω} ≤ 15 / 32 := by
    have h := hIndep.measureReal_sum_ge_le_pelekisRamonWang Finset.univ (1 / 2)
      (by norm_num) (by norm_num) hMeas hBdd hMean 3 (by norm_num) (by norm_num)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [hbin_up] at h
    linarith
  have hlow_le : μ.real {ω | ∑ i : Fin 4, X i ω ≤ (1 : ℝ)} ≤ 15 / 32 := by
    have h := hIndep.measureReal_sum_le_le_pelekisRamonWang Finset.univ (1 / 2)
      (by norm_num) (by norm_num) hMeas hBdd hMean 1 (by norm_num)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [hbin_low] at h
    linarith
  have hup_pos : 0 < μ.real {ω | (3 : ℝ) ≤ ∑ i : Fin 4, X i ω} := by
    let box : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ : Fin 4 ↦ Set.Ici (3 / 4 : ℝ))
    have hsub : box ⊆ {ω | (3 : ℝ) ≤ ∑ i : Fin 4, X i ω} := by
      intro ω hω
      simp only [box, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left] at hω
      have hsum : (3 : ℝ) = ∑ _i : Fin 4, (3 / 4 : ℝ) := by norm_num
      rw [hsum]
      exact Finset.sum_le_sum fun i _ ↦ hω i
    have hbox_meas : μ box = (4 : ℝ≥0∞)⁻¹ ^ 4 := by
      have hu_box : u (Set.Ici (3 / 4 : ℝ)) = (4 : ℝ≥0∞)⁻¹ := by
        rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by norm_num),
          show ((1 : ℝ) - 3 / 4) / (1 - 0) = (4 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hu_box]
    have hbox_pos : 0 < μ.real box := by
      rw [measureReal_def, hbox_meas]
      norm_num
    exact hbox_pos.trans_le (measureReal_mono hsub)
  have hlow_pos : 0 < μ.real {ω | ∑ i : Fin 4, X i ω ≤ (1 : ℝ)} := by
    let box : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ : Fin 4 ↦ Set.Iio (1 / 4 : ℝ))
    have hsub : box ⊆ {ω | ∑ i : Fin 4, X i ω ≤ (1 : ℝ)} := by
      intro ω hω
      simp only [box, Set.mem_pi, Set.mem_univ, Set.mem_Iio, forall_true_left] at hω
      have hsum : (1 : ℝ) = ∑ _i : Fin 4, (1 / 4 : ℝ) := by norm_num
      rw [hsum]
      exact Finset.sum_le_sum fun i _ ↦ (hω i).le
    have hbox_meas : μ box = (4 : ℝ≥0∞)⁻¹ ^ 4 := by
      have hu_box : u (Set.Iio (1 / 4 : ℝ)) = (4 : ℝ≥0∞)⁻¹ := by
        rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one (by norm_num),
          show ((1 : ℝ) / 4 - 0) / (1 - 0) = (4 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hu_box]
    have hbox_pos : 0 < μ.real box := by
      rw [measureReal_def, hbox_meas]
      norm_num
    exact hbox_pos.trans_le (measureReal_mono hsub)
  exact ⟨Fin 4 → ℝ, inferInstance, inferInstance, μ, X,
    hIndep, hMeas, hBdd, hMean, hup_pos, hup_le, hlow_pos, hlow_le⟩

/-- **Strict improvement witness**: for `n = 4`, `p = 1 / 4`, and `t = 2`, the Pelekis–Ramon–Wang
upper-tail bound evaluates to `201 / 512`, strictly improving on both Markov's bound `1 / 2` and
Bentkus's bound `Real.exp 1 * (67 / 256)`. -/
theorem pelekisRamonWang_strict_improvement_witness :
    ((2 : ℝ) - 2 * (1 / 4)) / ((2 : ℝ) - 4 * (1 / 4)) *
        Bin(4, ⟨1 / 4, by norm_num, by norm_num⟩).real {k | 2 ≤ k} =
      201 / 512 ∧
      ((2 : ℝ) - 2 * (1 / 4)) / ((2 : ℝ) - 4 * (1 / 4)) *
        Bin(4, ⟨1 / 4, by norm_num, by norm_num⟩).real {k | 2 ≤ k} < 1 / 2 ∧
      ((2 : ℝ) - 2 * (1 / 4)) / ((2 : ℝ) - 4 * (1 / 4)) *
        Bin(4, ⟨1 / 4, by norm_num, by norm_num⟩).real {k | 2 ≤ k} <
        Real.exp 1 * (67 / 256) := by
  let pI : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hbin : Bin(4, pI).real {k | 2 ≤ k} = 67 / 256 := by
    rw [binomial_real_ge_eq_sum 4 2 pI]
    have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
    have h42 : Nat.choose 4 2 = 6 := by decide
    have h43 : Nat.choose 4 3 = 4 := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), h42, h43]
    norm_num [pI]
  have hprw : ((2 : ℝ) - 2 * (1 / 4)) / ((2 : ℝ) - 4 * (1 / 4)) *
      Bin(4, pI).real {k | 2 ≤ k} = 201 / 512 := by
    rw [hbin]
    norm_num
  have hmarkov : (201 / 512 : ℝ) < 1 / 2 := by norm_num
  have hbentkus : (201 / 512 : ℝ) < Real.exp 1 * (67 / 256) := by
    have hexp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith
  exact ⟨hprw, hprw ▸ hmarkov, hprw ▸ hbentkus⟩

end PelekisRamonWangWitnesses

end ProbabilityTheory
