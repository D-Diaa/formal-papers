module

public import PaperLib.Probability.MarkovChain.DriftAnalysis.GeometricTail
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.MarkovChain.DriftAnalysis.SymWalkSurvival
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# Symmetric Jump-Walk Hitting-Time Lower Bounds

This module proves the `16 / 25` hitting-time lower bound for discrete-time adapted nonnegative jump
walks with bounded upward and large-jump probabilities, together with Markov-chain wrappers and
concrete `[Nontrivial]` witnesses, building on the survival concavity and hyperbolic cosine barrier
estimates in `PaperLib.Probability.MarkovChain.DriftAnalysis.SymWalkSurvival`:

1. **Hitting-time lower bounds**:
   - `PaperLib.ProbabilityTheory.measureReal_hittingAfter_ge_of_jumpWalk`: under `Z 0 =ᵐ[μ] 0`,
     `4 * log 10 ≤ d`, `0 < p`, `0 ≤ q < 1`, `q + 2 * p ≤ 1`, and the conditional step bounds for
     `s < d`, `(16 / 25 : ℝ) ≤ μ.real {ω | Nat.ceil (jumpWalkThreshold d p q) ≤ hittingAfter ...}`.
   - `PaperLib.ProbabilityTheory.measureReal_hittingAfter_ge_of_jumpWalk_nat` and
     `PaperLib.ProbabilityTheory.measureReal_hittingAfter_ge_of_jumpWalk_or_top`: natural cutoff
     and disjunction (`= ⊤ ∨ ∃ k ≥ threshold`) corollaries.
   - `PaperLib.ProbabilityTheory.markovChainLaw_real_hittingAfter_ge_of_jumpWalk` and
     `PaperLib.ProbabilityTheory.HasLaw.measureReal_hittingAfter_ge_of_jumpWalk`: homogeneous
     Markov-kernel and `HasLaw` process wrappers.
2. **Non-vacuity witnesses**:
   `PaperLib.ProbabilityTheory.witnessJumpKernel` and
   `PaperLib.ProbabilityTheory.isMarkovKernel_witnessJumpKernel` constructing explicit lazy
   jump-walk Markov kernels on `ℕ` for both `q > 0` (with active jump transitions of size `10`) and
   `q = 0`.

## Main declarations

- `PaperLib.ProbabilityTheory.measureReal_hittingAfter_ge_of_jumpWalk`
- `PaperLib.ProbabilityTheory.measureReal_hittingAfter_ge_of_jumpWalk_nat`
- `PaperLib.ProbabilityTheory.measureReal_hittingAfter_ge_of_jumpWalk_or_top`
- `PaperLib.ProbabilityTheory.markovChainLaw_real_hittingAfter_ge_of_jumpWalk`
- `PaperLib.ProbabilityTheory.HasLaw.measureReal_hittingAfter_ge_of_jumpWalk`
- `PaperLib.ProbabilityTheory.witnessJumpKernel`
- `PaperLib.ProbabilityTheory.witnessJumpKernel_def`
- `PaperLib.ProbabilityTheory.isMarkovKernel_witnessJumpKernel`

## References

- B. Doerr, *Probabilistic Tools for the Analysis of Randomized Optimization Heuristics*, in
  *Theory of Evolutionary Computation*, Springer, 2020, §1.10.
- C. Witt, *Tight Bounds on the Optimization Time of a Randomized Search Heuristic on Linear
  Functions*, Combinatorics, Probability and Computing 22 (2013), 294–318.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

private lemma log_ten_lt_twelve_div_five : Real.log 10 < 12 / 5 := by
  have hexp : (10 : ℝ) ^ 5 < Real.exp 12 := by
    have hpow : (27 / 10 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := by
      refine pow_lt_pow_left₀ ?_ (by norm_num) (by norm_num)
      exact lt_trans (by norm_num) Real.exp_one_gt_d9
    have hnum : (10 : ℝ) ^ 5 < (27 / 10 : ℝ) ^ 12 := by norm_num
    rw [← Real.exp_nat_mul, mul_one] at hpow
    exact hnum.trans hpow
  have hlog : Real.log ((10 : ℝ) ^ 5) < 12 := (Real.log_lt_iff_lt_exp (by norm_num)).2 hexp
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

private lemma ten_le_of_four_mul_log_ten_le {d : ℕ} (hd : 4 * Real.log 10 ≤ (d : ℝ)) : 10 ≤ d := by
  have hlt : (9 : ℝ) < 4 * Real.log 10 := by
    have hexp : Real.exp 9 < (10 : ℝ) ^ 4 := by
      have hpow : (Real.exp 1) ^ 9 < (272 / 100 : ℝ) ^ 9 := by
        refine pow_lt_pow_left₀ ?_ (Real.exp_pos 1).le (by norm_num)
        exact Real.exp_one_lt_d9.trans (by norm_num)
      have hnum : (272 / 100 : ℝ) ^ 9 < (10 : ℝ) ^ 4 := by norm_num
      rw [← Real.exp_nat_mul, mul_one] at hpow
      exact hpow.trans hnum
    have hlog : (9 : ℝ) < Real.log ((10 : ℝ) ^ 4) := (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp
    rwa [Real.log_pow] at hlog
  exact_mod_cast (show (9 : ℕ) < d by exact_mod_cast hlt.trans_le hd)

/-! ### 1. Adapted Jump-Walk Hitting-Time Lower Bounds -/

section JumpWalkTheorems

private lemma measurableSet_forall_le_lt {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℕ} (hZ : Adapted ℱ Z) (d t : ℕ) :
    MeasurableSet[ℱ t] {ω | ∀ k ≤ t, Z k ω < d} := by
  have heq : {ω | ∀ k ≤ t, Z k ω < d} = ⋂ k ∈ Finset.range (t + 1), {ω | Z k ω < d} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [heq]
  refine Finset.measurableSet_biInter (Finset.range (t + 1)) fun k hk ↦ ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact ((hZ k).mono (ℱ.mono hkt) le_rfl) (MeasurableSet.of_discrete (s := {n : ℕ | n < d}))

private lemma measurableSet_jump_gt {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℕ} (hZ : Adapted ℱ Z) (t : ℕ) :
    MeasurableSet {ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)} :=
  measurableSet_lt measurable_const
    ((Measurable.of_discrete (α := ℕ × ℕ) (β := ℕ)
      (f := fun z ↦ Int.natAbs ((z.1 : ℤ) - (z.2 : ℤ)))).comp
      (hZ.measurable.prodMk hZ.measurable))

private lemma integrable_symWalkSurv {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℕ}
    (hZ : Adapted ℱ Z) {d : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1) (k t : ℕ) :
    Integrable (fun ω ↦ symWalkSurv d r k (Z t ω : ℤ)) μ :=
  Integrable.of_bound
    ((Measurable.of_discrete (α := ℕ) (β := ℝ)
      (f := fun n ↦ symWalkSurv d r k (n : ℤ))).comp hZ.measurable).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (symWalkSurv_nonneg hr0 hr1 k _)]
      exact symWalkSurv_le_one hr0 hr1 k _)

private lemma indicator_condExp_le_jumpWalk_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℕ}
    (hZ : Adapted ℱ Z) {d : ℕ} (hd : 2 ≤ d) {p q : ℝ} (hq1 : q < 1)
    (h1 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | Z (t + 1) ω = s + 1}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ p))
    (h3 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ q))
    (r : ℝ) (hr_eq : r = p / (1 - q)) (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    (t k : ℕ) :
    {ω | Z t ω = 0}.indicator
        (fun _ ↦ (1 - q) * symWalkSurv d r (k + 1) 0) ≤ᵐ[μ]
      {ω | Z t ω = 0}.indicator
        (μ[fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ) | ℱ t]) := by
  let E0 : Set Ω := {ω | Z t ω = 0}
  let Ep : Set Ω := {ω | Z (t + 1) ω = 1}
  let Ej : Set Ω := {ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}
  have hE0_m : MeasurableSet[ℱ t] E0 := (hZ t) (MeasurableSet.of_discrete (s := {0}))
  have hEp_m : MeasurableSet Ep := hZ.measurable (MeasurableSet.of_discrete (s := {1}))
  have hEj_m : MeasurableSet Ej := measurableSet_jump_gt hZ t
  have hf_int : Integrable (fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ)) μ :=
    integrable_symWalkSurv hZ hr0 hr1 k (t + 1)
  set f0 : ℝ := symWalkSurv d r k 0
  set f1 : ℝ := symWalkSurv d r k 1
  have hf0_nn : 0 ≤ f0 := symWalkSurv_nonneg hr0 hr1 k 0
  have hf_mono : f1 ≤ f0 := by simpa [f0, f1] using symWalkSurv_antitone_nat hd hr0 hr1 k 0
  let g : Ω → ℝ :=
    fun ω ↦ f1 * Ep.indicator (1 : Ω → ℝ) ω +
      f0 * (1 - Ep.indicator (1 : Ω → ℝ) ω - Ej.indicator (1 : Ω → ℝ) ω)
  have hg_int : Integrable g μ :=
    (((integrable_const (1 : ℝ)).indicator hEp_m).const_mul f1).add
      ((((integrable_const (1 : ℝ)).sub ((integrable_const (1 : ℝ)).indicator hEp_m)).sub
        ((integrable_const (1 : ℝ)).indicator hEj_m)).const_mul f0)
  have hpt : E0.indicator g ≤ E0.indicator (fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ)) := by
    intro ω
    by_cases hω0 : ω ∈ E0
    · rw [Set.indicator_of_mem hω0, Set.indicator_of_mem hω0]
      have hZ0 : Z t ω = 0 := hω0
      by_cases h1ω : Z (t + 1) ω = 1
      · have hEp_ω : ω ∈ Ep := h1ω
        have hEj_ω : ω ∉ Ej := by simp [Ej, hZ0, h1ω]
        simp only [g, Set.indicator_of_mem hEp_ω, Set.indicator_of_notMem hEj_ω, Pi.one_apply]
        norm_num
        simp [f1, h1ω]
      · by_cases h0ω : Z (t + 1) ω = 0
        · have hEp_ω : ω ∉ Ep := by simp [Ep, h0ω]
          have hEj_ω : ω ∉ Ej := by simp [Ej, hZ0, h0ω]
          simp only [g, Set.indicator_of_notMem hEp_ω, Set.indicator_of_notMem hEj_ω]
          norm_num
          simp [f0, h0ω]
        · have hEp_ω : ω ∉ Ep := h1ω
          have hEj_ω : ω ∈ Ej := by
            simp only [Ej, Set.mem_ofPred_eq, hZ0, Nat.cast_zero, sub_zero]
            omega
          simp only [g, Set.indicator_of_notMem hEp_ω, Set.indicator_of_mem hEj_ω, Pi.one_apply]
          norm_num
          exact symWalkSurv_nonneg hr0 hr1 k _
    · rw [Set.indicator_of_notMem hω0, Set.indicator_of_notMem hω0]
  have hce_mono := condExp_mono (m := ℱ t) (hg_int.indicator (ℱ.le t _ hE0_m))
    (hf_int.indicator (ℱ.le t _ hE0_m)) (Eventually.of_forall hpt)
  have hpull_g := condExp_indicator hg_int hE0_m
  have hpull_f := condExp_indicator hf_int hE0_m
  have hc_const : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    Eventually.of_forall fun _ ↦ by rw [condExp_const (ℱ.le t) (1 : ℝ)]
  have hlin : μ[g | ℱ t] =ᵐ[μ]
      fun ω ↦ f1 * μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω +
        f0 * (1 - μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω - μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) := by
    have hintEp : Integrable (Ep.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hEp_m
    have hintEj : Integrable (Ej.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hEj_m
    have h1_int : Integrable (1 : Ω → ℝ) μ := integrable_const 1
    have hg_eq : g = (f1 • Ep.indicator (1 : Ω → ℝ)) +
        (f0 • ((1 : Ω → ℝ) - Ep.indicator 1 - Ej.indicator 1)) := by ext ω; simp [g]
    rw [hg_eq]
    filter_upwards [condExp_add (hintEp.smul f1)
        (((h1_int.sub hintEp).sub hintEj).smul f0) (ℱ t),
      condExp_smul f1 (Ep.indicator (1 : Ω → ℝ)) (ℱ t),
      condExp_smul f0 ((1 : Ω → ℝ) - Ep.indicator 1 - Ej.indicator 1) (ℱ t),
      condExp_sub (h1_int.sub hintEp) hintEj (ℱ t),
      condExp_sub h1_int hintEp (ℱ t), hc_const] with ω ha hm1 hm2 hs1 hs2 hc
    rw [ha, Pi.add_apply, hm1, hm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hs1, Pi.sub_apply, hs2, Pi.sub_apply]
    change f1 * μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω +
        f0 * (μ[(fun _ ↦ (1 : ℝ)) | ℱ t] ω - μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω -
          μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) = _
    rw [hc]
  have h1_zero : E0.indicator (μ[Ep.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ] E0.indicator (fun _ ↦ p) :=
    by simpa [E0, Ep] using h1 t 0 (by omega)
  have h3_zero : E0.indicator (μ[Ej.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ] E0.indicator (fun _ ↦ q) :=
    by simpa [E0, Ej] using h3 t 0 (by omega)
  have h1_nn : ∀ᵐ ω ∂μ, 0 ≤ μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  filter_upwards [hce_mono, hpull_g, hpull_f, hlin, h1_zero, h3_zero, h1_nn] with ω hle hpg hpf
    hlinω h1ω h3ω _
  by_cases hω0 : ω ∈ E0
  · have h1ω' : μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω ≤ p := by
      simpa [Set.indicator_of_mem hω0] using h1ω
    have h3ω' : μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω ≤ q := by
      simpa [Set.indicator_of_mem hω0] using h3ω
    have hpg' : μ[E0.indicator g | ℱ t] ω = μ[g | ℱ t] ω := by rw [hpg, Set.indicator_of_mem hω0]
    have hpf' : μ[E0.indicator (fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ)) | ℱ t] ω =
        μ[fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ) | ℱ t] ω := by
      rw [hpf, Set.indicator_of_mem hω0]
    have _hstep1 : μ[g | ℱ t] ω ≤ μ[fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ) | ℱ t] ω := by
      linarith
    have hcomb : (1 - q) * symWalkSurv d r (k + 1) 0 ≤
        f1 * μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω +
          f0 * (1 - μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω - μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) := by
      have hsurv0 : symWalkSurv d r (k + 1) 0 = (1 - 2 * r) * f0 + 2 * r * f1 := by
        dsimp only [f0, f1]
        rw [symWalkSurv_succ_time, ite_eq_left (by omega : Int.natAbs (0 : ℤ) < d),
          show (0 : ℤ) - 1 = -(1 : ℤ) by ring, zero_add, symWalkSurv_neg k (1 : ℤ)]
        ring
      have hrew_q : (1 - q) * ((1 - 2 * r) * f0 + 2 * r * f1) =
          (1 - q) * f0 - 2 * p * (f0 - f1) := by
        have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
        rw [hr_eq]; field_simp [h1q]; ring
      have hrew_p : f1 * μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω +
            f0 * (1 - μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω - μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) =
          (1 - μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) * f0 -
            μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω * (f0 - f1) := by ring
      rw [hsurv0, hrew_q, hrew_p]
      have hterm1 : (1 - q) * f0 ≤ (1 - μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) * f0 :=
        mul_le_mul_of_nonneg_right (by linarith) hf0_nn
      have hterm2 : μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω * (f0 - f1) ≤ 2 * p * (f0 - f1) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hf_mono)
      linarith
    rw [Set.indicator_of_mem hω0, Set.indicator_of_mem hω0]
    linarith
  · rw [Set.indicator_of_notMem hω0, Set.indicator_of_notMem hω0]

private lemma indicator_condExp_le_jumpWalk_pos {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℕ}
    (hZ : Adapted ℱ Z) {d : ℕ} (hd : 2 ≤ d) {p q : ℝ} (hq1 : q < 1)
    (h1 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | Z (t + 1) ω = s + 1}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ p))
    (h2 : ∀ t s : ℕ, 1 ≤ s → s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | Z (t + 1) ω = s + 1}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (μ[{ω | Z (t + 1) ω = s - 1}.indicator (1 : Ω → ℝ) | ℱ t]))
    (h3 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ q))
    (r : ℝ) (hr_eq : r = p / (1 - q)) (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    (t k s : ℕ) (hs1 : 1 ≤ s) (hsd : s < d) :
    {ω | Z t ω = s}.indicator
        (fun _ ↦ (1 - q) * symWalkSurv d r (k + 1) (s : ℤ)) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator
        (μ[fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ) | ℱ t]) := by
  let Es : Set Ω := {ω | Z t ω = s}
  let Ep : Set Ω := {ω | Z (t + 1) ω = s + 1}
  let Em : Set Ω := {ω | Z (t + 1) ω = s - 1}
  let Ej : Set Ω := {ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}
  have hEs_m : MeasurableSet[ℱ t] Es := (hZ t) (MeasurableSet.of_discrete (s := {s}))
  have hEp_m : MeasurableSet Ep := hZ.measurable (MeasurableSet.of_discrete (s := {s + 1}))
  have hEm_m : MeasurableSet Em := hZ.measurable (MeasurableSet.of_discrete (s := {s - 1}))
  have hEj_m : MeasurableSet Ej := measurableSet_jump_gt hZ t
  have hf_int : Integrable (fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ)) μ :=
    integrable_symWalkSurv hZ hr0 hr1 k (t + 1)
  set fp : ℝ := symWalkSurv d r k ((s + 1 : ℕ) : ℤ)
  set fm : ℝ := symWalkSurv d r k ((s - 1 : ℕ) : ℤ)
  set f0 : ℝ := symWalkSurv d r k (s : ℤ)
  have hf0_nn : 0 ≤ f0 := symWalkSurv_nonneg hr0 hr1 k (s : ℤ)
  have hf_mono : f0 ≤ fm := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hs1
    simpa [f0, fm, Nat.add_sub_cancel] using symWalkSurv_antitone_nat hd hr0 hr1 k u
  have hlap : fp - 2 * f0 + fm ≤ 0 := by
    have h := discLap_symWalkSurv_nonpos hd hr0 hr1 k (s : ℤ) (by simpa using hsd)
    rw [discLap_def] at h
    have hsp : (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) := by omega
    have hsm : (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) := by
      rw [← Nat.cast_one, ← Nat.cast_sub hs1]
    rwa [hsp, hsm] at h
  let g : Ω → ℝ := fun ω ↦ fp * Ep.indicator (1 : Ω → ℝ) ω + fm * Em.indicator (1 : Ω → ℝ) ω +
    f0 * (1 - Ep.indicator (1 : Ω → ℝ) ω - Em.indicator (1 : Ω → ℝ) ω -
      Ej.indicator (1 : Ω → ℝ) ω)
  have hg_int : Integrable g μ :=
    ((((integrable_const (1 : ℝ)).indicator hEp_m).const_mul fp).add
      (((integrable_const (1 : ℝ)).indicator hEm_m).const_mul fm)).add
      (((((integrable_const (1 : ℝ)).sub ((integrable_const (1 : ℝ)).indicator hEp_m)).sub
        ((integrable_const (1 : ℝ)).indicator hEm_m)).sub
        ((integrable_const (1 : ℝ)).indicator hEj_m)).const_mul f0)
  have hpt : Es.indicator g ≤ Es.indicator (fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ)) := by
    intro ω
    by_cases hωs : ω ∈ Es
    · rw [Set.indicator_of_mem hωs, Set.indicator_of_mem hωs]
      have hZs : Z t ω = s := hωs
      by_cases hpω : Z (t + 1) ω = s + 1
      · have hEp_ω : ω ∈ Ep := hpω
        have hEm_ω : ω ∉ Em := by simp only [Em, Set.mem_ofPred_eq, hpω]; omega
        have hEj_ω : ω ∉ Ej := by simp [Ej, hZs, hpω]
        simp only [g, Set.indicator_of_mem hEp_ω, Set.indicator_of_notMem hEm_ω,
          Set.indicator_of_notMem hEj_ω, Pi.one_apply]
        norm_num
        simp [fp, hpω]
      · by_cases hmω : Z (t + 1) ω = s - 1
        · have hEp_ω : ω ∉ Ep := hpω
          have hEm_ω : ω ∈ Em := hmω
          have hEj_ω : ω ∉ Ej := by
            simp only [Ej, Set.mem_ofPred_eq, hZs, hmω]
            omega
          simp only [g, Set.indicator_of_notMem hEp_ω, Set.indicator_of_mem hEm_ω,
            Set.indicator_of_notMem hEj_ω, Pi.one_apply]
          norm_num
          simp [fm, hmω]
        · by_cases h0ω : Z (t + 1) ω = s
          · have hEp_ω : ω ∉ Ep := hpω
            have hEm_ω : ω ∉ Em := hmω
            have hEj_ω : ω ∉ Ej := by simp [Ej, hZs, h0ω]
            simp only [g, Set.indicator_of_notMem hEp_ω, Set.indicator_of_notMem hEm_ω,
              Set.indicator_of_notMem hEj_ω]
            norm_num
            simp [f0, h0ω]
          · have hEp_ω : ω ∉ Ep := hpω
            have hEm_ω : ω ∉ Em := hmω
            have hEj_ω : ω ∈ Ej := by
              simp only [Ej, Set.mem_ofPred_eq, hZs]
              omega
            simp only [g, Set.indicator_of_notMem hEp_ω, Set.indicator_of_notMem hEm_ω,
              Set.indicator_of_mem hEj_ω, Pi.one_apply]
            norm_num
            exact symWalkSurv_nonneg hr0 hr1 k _
    · rw [Set.indicator_of_notMem hωs, Set.indicator_of_notMem hωs]
  have hce_mono := condExp_mono (m := ℱ t) (hg_int.indicator (ℱ.le t _ hEs_m))
    (hf_int.indicator (ℱ.le t _ hEs_m)) (Eventually.of_forall hpt)
  have hpull_g := condExp_indicator hg_int hEs_m
  have hpull_f := condExp_indicator hf_int hEs_m
  have hc_const : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    Eventually.of_forall fun _ ↦ by rw [condExp_const (ℱ.le t) (1 : ℝ)]
  have hlin : μ[g | ℱ t] =ᵐ[μ]
      fun ω ↦ fp * μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω + fm * μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω +
        f0 * (1 - μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω - μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω -
          μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) := by
    have hintEp : Integrable (Ep.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hEp_m
    have hintEm : Integrable (Em.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hEm_m
    have hintEj : Integrable (Ej.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hEj_m
    have h1_int : Integrable (1 : Ω → ℝ) μ := integrable_const 1
    have hg_eq : g = (fp • Ep.indicator (1 : Ω → ℝ) + fm • Em.indicator (1 : Ω → ℝ)) +
        f0 • ((1 : Ω → ℝ) - Ep.indicator 1 - Em.indicator 1 - Ej.indicator 1) := by
      ext ω; simp [g]
    rw [hg_eq]
    filter_upwards [condExp_add ((hintEp.smul fp).add (hintEm.smul fm))
        ((((h1_int.sub hintEp).sub hintEm).sub hintEj).smul f0) (ℱ t),
      condExp_add (hintEp.smul fp) (hintEm.smul fm) (ℱ t),
      condExp_smul fp (Ep.indicator (1 : Ω → ℝ)) (ℱ t),
      condExp_smul fm (Em.indicator (1 : Ω → ℝ)) (ℱ t),
      condExp_smul f0 ((1 : Ω → ℝ) - Ep.indicator 1 - Em.indicator 1 - Ej.indicator 1) (ℱ t),
      condExp_sub ((h1_int.sub hintEp).sub hintEm) hintEj (ℱ t),
      condExp_sub (h1_int.sub hintEp) hintEm (ℱ t),
      condExp_sub h1_int hintEp (ℱ t),
      hc_const] with ω ha1 ha2 hmp hmm hm0 hs1' hs2' hs3' hc
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hmp, hmm, hm0, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hs1', Pi.sub_apply, hs2',
      Pi.sub_apply, hs3', Pi.sub_apply]
    change fp * μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω +
        fm * μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω +
        f0 * (μ[(fun _ ↦ (1 : ℝ)) | ℱ t] ω - μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω -
          μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω - μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) = _
    rw [hc]
  have h1_s : Es.indicator (μ[Ep.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ] Es.indicator (fun _ ↦ p) := by
    simpa [Es, Ep] using h1 t s hsd
  have h2_s : Es.indicator (μ[Ep.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      Es.indicator (μ[Em.indicator (1 : Ω → ℝ) | ℱ t]) := by
    simpa [Es, Ep, Em] using h2 t s hs1 hsd
  have h3_s : Es.indicator (μ[Ej.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ] Es.indicator (fun _ ↦ q) := by
    simpa [Es, Ej] using h3 t s hsd
  filter_upwards [hce_mono, hpull_g, hpull_f, hlin, h1_s, h2_s, h3_s] with ω hle hpg hpf hlinω
    h1ω h2ω h3ω
  by_cases hωs : ω ∈ Es
  · have h1ω' : μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω ≤ p := by
      simpa [Set.indicator_of_mem hωs] using h1ω
    have h2ω' : μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω ≤ μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω := by
      simpa [Set.indicator_of_mem hωs] using h2ω
    have h3ω' : μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω ≤ q := by
      simpa [Set.indicator_of_mem hωs] using h3ω
    have hpg' : μ[Es.indicator g | ℱ t] ω = μ[g | ℱ t] ω := by rw [hpg, Set.indicator_of_mem hωs]
    have hpf' : μ[Es.indicator (fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ)) | ℱ t] ω =
        μ[fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ) | ℱ t] ω := by
      rw [hpf, Set.indicator_of_mem hωs]
    have _hstep1 : μ[g | ℱ t] ω ≤ μ[fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ) | ℱ t] ω := by
      linarith
    have hcomb : (1 - q) * symWalkSurv d r (k + 1) (s : ℤ) ≤
        fp * μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω + fm * μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω +
          f0 * (1 - μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω - μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω -
            μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) := by
      have hsurvs : symWalkSurv d r (k + 1) (s : ℤ) = r * fm + (1 - 2 * r) * f0 + r * fp := by
        dsimp only [fp, fm, f0]
        rw [symWalkSurv_succ_time, ite_eq_left (by simpa using hsd),
          show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by omega,
          show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) by rw [← Nat.cast_one, ← Nat.cast_sub hs1]]
      have hrew_q : (1 - q) * (r * fm + (1 - 2 * r) * f0 + r * fp) =
          (1 - q) * f0 + p * (fp - 2 * f0 + fm) := by
        have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
        rw [hr_eq]; field_simp [h1q]; ring
      have hrew_p : fp * μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω +
            fm * μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω +
            f0 * (1 - μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω - μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω -
              μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) =
          (1 - μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) * f0 +
            μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω * (fp - 2 * f0 + fm) +
            (μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω - μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω) *
              (fm - f0) := by ring
      rw [hsurvs, hrew_q, hrew_p]
      have hterm1 : (1 - q) * f0 ≤ (1 - μ[Ej.indicator (1 : Ω → ℝ) | ℱ t] ω) * f0 :=
        mul_le_mul_of_nonneg_right (by linarith) hf0_nn
      have hterm2 : 0 ≤ (μ[Em.indicator (1 : Ω → ℝ) | ℱ t] ω -
          μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω) * (fm - f0) :=
        mul_nonneg (sub_nonneg.mpr h2ω') (sub_nonneg.mpr hf_mono)
      have hterm3 : p * (fp - 2 * f0 + fm) ≤
          μ[Ep.indicator (1 : Ω → ℝ) | ℱ t] ω * (fp - 2 * f0 + fm) :=
        mul_le_mul_of_nonpos_right h1ω' hlap
      linarith
    rw [Set.indicator_of_mem hωs, Set.indicator_of_mem hωs]
    linarith
  · rw [Set.indicator_of_notMem hωs, Set.indicator_of_notMem hωs]

private lemma one_sub_pow_ge_four_div_five {d : ℕ} {p q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {m : ℕ} (hm : (m : ℝ) < jumpWalkThreshold d p q) :
    (4 / 5 : ℝ) ≤ (1 - q) ^ m := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp; norm_num
  · have hbern : 1 + (m : ℝ) * (-q) ≤ (1 + (-q)) ^ m :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -q) m
    have hthr : jumpWalkThreshold d p q ≤ 1 / (5 * q) := by
      rw [jumpWalkThreshold_ne_zero d p hq_pos.ne']
      exact min_le_left _ _
    have hmq : (m : ℝ) * q ≤ 1 / 5 := by
      have hle : (m : ℝ) * q ≤ 1 / (5 * q) * q :=
        mul_le_mul_of_nonneg_right (hm.le.trans hthr) hq_pos.le
      rwa [show 1 / (5 * q) * q = 1 / 5 by field_simp [hq_pos.ne']] at hle
    have hrew : (1 + (-q)) ^ m = (1 - q) ^ m := by ring_nf
    linarith [hrew]

/-- **Symmetric jump-walk hitting-time lower bound**: for an adapted process `Z : ℕ → Ω → ℕ` with
`Z 0 =ᵐ[μ] 0`, `4 * log 10 ≤ d` (`10 ≤ d`), parameters `0 < p`, `0 ≤ q < 1`, `q + 2 * p ≤ 1`,
and one-step conditional bounds for `s < d`, the first hitting time of `{s | d ≤ s}` is at least
`Nat.ceil (jumpWalkThreshold d p q)` with probability at least `16 / 25`. -/
theorem measureReal_hittingAfter_ge_of_jumpWalk {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℕ}
    (hZ : Adapted ℱ Z) (hZ0 : Z 0 =ᵐ[μ] 0) {d : ℕ} (hd : 4 * Real.log 10 ≤ (d : ℝ))
    {p q : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q) (hq1 : q < 1) (hpq : q + 2 * p ≤ 1)
    (h1 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | Z (t + 1) ω = s + 1}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ p))
    (h2 : ∀ t s : ℕ, 1 ≤ s → s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | Z (t + 1) ω = s + 1}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (μ[{ω | Z (t + 1) ω = s - 1}.indicator (1 : Ω → ℝ) | ℱ t]))
    (h3 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ q)) :
    (16 / 25 : ℝ) ≤
      μ.real {ω | (Nat.ceil (jumpWalkThreshold d p q) : WithTop ℕ) ≤
        hittingAfter Z {s : ℕ | d ≤ s} 0 ω} := by
  have hd10 : 10 ≤ d := ten_le_of_four_mul_log_ten_le hd
  have hd2 : 2 ≤ d := by omega
  set tau : ℝ := jumpWalkThreshold d p q
  have htau_pos : 0 < tau := jumpWalkThreshold_pos hd hp hq0 hq1
  set M : ℕ := Nat.ceil tau
  have hM1 : 1 ≤ M := Nat.ceil_pos.mpr htau_pos
  set m : ℕ := M - 1
  have hm_add : m + 1 = M := Nat.sub_add_cancel hM1
  have hm_lt : (m : ℝ) < tau := by
    have h1 := Nat.ceil_lt_add_one htau_pos.le
    have hcast : (M : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm_add.symm
    linarith
  have hset_eq :
      {ω | (M : WithTop ℕ) ≤ hittingAfter Z {s : ℕ | d ≤ s} 0 ω} =
        {ω | ∀ k ≤ m, Z k ω < d} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← not_lt]
    have hm_coe : (((m + 1 : ℕ) : WithTop ℕ)) = (M : WithTop ℕ) := by exact_mod_cast hm_add
    have hlt_iff : hittingAfter Z {s : ℕ | d ≤ s} 0 ω < (M : WithTop ℕ) ↔
        ∃ k ≤ m, d ≤ Z k ω := by
      have h1 := hittingAfter_lt_iff (u := Z) (s := {s : ℕ | d ≤ s}) (n := 0)
        (i := m + 1) (ω := ω)
      rw [← hm_coe]
      simpa [Set.mem_Ico, zero_le, true_and, Set.mem_ofPred_eq, Nat.lt_succ_iff] using h1
    rw [hlt_iff]
    push Not
    rfl
  rw [hset_eq]
  set r : ℝ := p / (1 - q)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hr0 : 0 ≤ r := div_nonneg hp.le h1q.le
  have hr1 : 2 * r ≤ 1 := by
    dsimp only [r]
    rw [show 2 * (p / (1 - q)) = (2 * p) / (1 - q) by ring, div_le_one h1q]
    linarith
  let A : ℕ → Set Ω := fun t ↦ {ω | ∀ k ≤ t, Z k ω < d}
  let Φ : ℕ → ℝ := fun t ↦ ∫ ω in A t, symWalkSurv d r (m - t) (Z t ω : ℤ) ∂μ
  have hstep : ∀ t < m, (1 - q) * Φ t ≤ Φ (t + 1) := fun t ht ↦ by
    have hsub : m - t = (m - (t + 1)) + 1 := by omega
    let k : ℕ := m - (t + 1)
    have hAt_m : MeasurableSet[ℱ t] (A t) := measurableSet_forall_le_lt hZ d t
    have hAt_m0 : MeasurableSet (A t) := ℱ.le t _ hAt_m
    have hf_int : Integrable (fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ)) μ :=
      integrable_symWalkSurv hZ hr0 hr1 k (t + 1)
    have hPhi_succ : Φ (t + 1) =
        ∫ ω in A t, symWalkSurv d r k (Z (t + 1) ω : ℤ) ∂μ := by
      dsimp only [Φ]
      rw [show m - (t + 1) = k from rfl]
      have hAm1 : MeasurableSet (A (t + 1)) :=
        ℱ.le (t + 1) _ (measurableSet_forall_le_lt hZ d (t + 1))
      rw [← integral_indicator hAm1, ← integral_indicator hAt_m0]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hωAt : ω ∈ A t
      · by_cases hlt : Z (t + 1) ω < d
        · have hωA1 : ω ∈ A (t + 1) := fun j hj ↦
            (Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj)).elim
              (fun hjt ↦ hωAt j (Nat.lt_succ_iff.mp hjt)) (fun hjeq ↦ hjeq ▸ hlt)
          rw [Set.indicator_of_mem hωA1, Set.indicator_of_mem hωAt]
        · have hωA1 : ω ∉ A (t + 1) := fun h ↦ hlt (h (t + 1) le_rfl)
          rw [Set.indicator_of_notMem hωA1, Set.indicator_of_mem hωAt,
            symWalkSurv_eq_zero_of_ge k (Z (t + 1) ω : ℤ) (by exact_mod_cast Nat.not_lt.mp hlt)]
      · have hωA1 : ω ∉ A (t + 1) := fun h ↦ hωAt fun j hj ↦ h j (hj.trans (Nat.le_succ t))
        rw [Set.indicator_of_notMem hωA1, Set.indicator_of_notMem hωAt]
    have hcond_s : ∀ s ∈ Finset.range d,
        {ω | Z t ω = s}.indicator (fun _ ↦ (1 - q) * symWalkSurv d r (k + 1) (s : ℤ)) ≤ᵐ[μ]
          {ω | Z t ω = s}.indicator (μ[fun ω ↦ symWalkSurv d r k (Z (t + 1) ω : ℤ) | ℱ t]) := by
      intro s hs
      have hsd : s < d := Finset.mem_range.mp hs
      rcases Nat.eq_zero_or_pos s with rfl | hs1
      · exact indicator_condExp_le_jumpWalk_zero hZ hd2 hq1 h1 h3 r rfl hr0 hr1 t k
      · exact indicator_condExp_le_jumpWalk_pos hZ hd2 hq1 h1 h2 h3 r rfl hr0 hr1 t k s hs1 hsd
    have hcond_all : ∀ᵐ ω ∂μ, ∀ s ∈ Finset.range d,
        {ω' | Z t ω' = s}.indicator
            (fun _ ↦ (1 - q) * symWalkSurv d r (k + 1) (s : ℤ)) ω ≤
          {ω' | Z t ω' = s}.indicator
            (μ[fun ω' ↦ symWalkSurv d r k (Z (t + 1) ω' : ℤ) | ℱ t]) ω :=
      (Filter.eventually_all_finset (Finset.range d)).2 hcond_s
    have hae_on_At : ∀ᵐ ω ∂(μ.restrict (A t)),
        (1 - q) * symWalkSurv d r (m - t) (Z t ω : ℤ) ≤
          μ[fun ω' ↦ symWalkSurv d r k (Z (t + 1) ω' : ℤ) | ℱ t] ω := by
      rw [ae_restrict_iff' hAt_m0]
      filter_upwards [hcond_all] with ω hω hωA
      have hZtd : Z t ω < d := hωA t le_rfl
      have hs_mem : Z t ω ∈ Finset.range d := Finset.mem_range.mpr hZtd
      have hω_ind := hω (Z t ω) hs_mem
      simp only [Set.indicator_of_mem (show ω ∈ {ω' | Z t ω' = Z t ω} from rfl)] at hω_ind
      rwa [hsub]
    have hLHS_int : Integrable (fun ω ↦ (1 - q) * symWalkSurv d r (m - t) (Z t ω : ℤ))
        (μ.restrict (A t)) := by
      refine Integrable.of_bound
        (((Measurable.of_discrete (α := ℕ) (β := ℝ)
            (f := fun n ↦ symWalkSurv d r (m - t) (n : ℤ))).comp hZ.measurable).const_mul
          (1 - q)).aestronglyMeasurable (1 - q) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1q.le,
        abs_of_nonneg (symWalkSurv_nonneg hr0 hr1 (m - t) _)]
      exact mul_le_of_le_one_right h1q.le (symWalkSurv_le_one hr0 hr1 (m - t) _)
    have hRHS_int : Integrable (μ[fun ω' ↦ symWalkSurv d r k (Z (t + 1) ω' : ℤ) | ℱ t])
        (μ.restrict (A t)) := integrable_condExp.integrableOn
    have hint_mono := integral_mono_ae hLHS_int hRHS_int hae_on_At
    rw [integral_const_mul] at hint_mono
    have hcond_eq := setIntegral_condExp (ℱ.le t) hf_int hAt_m
    calc
      (1 - q) * Φ t = (1 - q) * ∫ ω in A t, symWalkSurv d r (m - t) (Z t ω : ℤ) ∂μ := rfl
      _ ≤ ∫ ω in A t, μ[fun ω' ↦ symWalkSurv d r k (Z (t + 1) ω' : ℤ) | ℱ t] ω ∂μ := hint_mono
      _ = ∫ ω in A t, symWalkSurv d r k (Z (t + 1) ω : ℤ) ∂μ := hcond_eq
      _ = Φ (t + 1) := hPhi_succ.symm
  have hind : ∀ t ≤ m, (1 - q) ^ t * Φ 0 ≤ Φ t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < m := ht
      have h1 := mul_le_mul_of_nonneg_left (ih ht_lt.le) h1q.le
      have h2 := hstep t ht_lt
      calc
        (1 - q) ^ (t + 1) * Φ 0 = (1 - q) * ((1 - q) ^ t * Φ 0) := by rw [pow_succ']; ring
        _ ≤ (1 - q) * Φ t := h1
        _ ≤ Φ (t + 1) := h2
  have hPhi_0 : Φ 0 = symWalkSurv d r m 0 := by
    dsimp only [Φ]
    have hA0 : A 0 =ᵐ[μ] Set.univ := by
      filter_upwards [hZ0] with ω hω0
      have hω0' : Z 0 ω = 0 := hω0
      refine ⟨fun _ ↦ Set.mem_univ ω, fun _ k hk ↦ ?_⟩
      rw [Nat.le_zero.mp hk, hω0']
      exact lt_of_lt_of_le (by norm_num) hd10
    have hcongr_fn : (fun ω ↦ symWalkSurv d r (m - 0) (Z 0 ω : ℤ)) =ᵐ[μ]
        fun _ ↦ symWalkSurv d r m 0 := by
      filter_upwards [hZ0] with ω hω0
      have hω0' : Z 0 ω = 0 := hω0
      simp [hω0']
    rw [setIntegral_congr_set hA0, setIntegral_univ, integral_congr_ae hcongr_fn,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hPhi_m : Φ m = μ.real (A m) := by
    dsimp only [Φ]
    have hAm : MeasurableSet (A m) := ℱ.le m _ (measurableSet_forall_le_lt hZ d m)
    have hcongr : Set.EqOn (fun ω ↦ symWalkSurv d r (m - m) (Z m ω : ℤ)) (fun _ ↦ (1 : ℝ)) (A m) :=
      fun ω hω ↦ by
        dsimp only
        rw [Nat.sub_self, symWalkSurv_zero_time, ite_eq_left (by simpa using hω m le_rfl)]
    rw [setIntegral_congr_fun hAm hcongr, setIntegral_const, smul_eq_mul, mul_one]
  have hm_prod_bound : 2 * r * (m : ℝ) ≤ (d : ℝ) ^ 2 / (2 * Real.log 10) := by
    have hm_le2 : (m : ℝ) ≤ (d : ℝ) ^ 2 * (1 - q) / (4 * Real.log 10 * p) :=
      hm_lt.le.trans (jumpWalkThreshold_le_second d p)
    have hmul := mul_le_mul_of_nonneg_left hm_le2 (by positivity : 0 ≤ 2 * r)
    have hrew : 2 * r * ((d : ℝ) ^ 2 * (1 - q) / (4 * Real.log 10 * p)) =
        (d : ℝ) ^ 2 / (2 * Real.log 10) := by
      dsimp only [r]
      field_simp [h1q.ne', hp.ne']
      ring
    rwa [hrew] at hmul
  have hsurv_bound : (4 / 5 : ℝ) ≤ symWalkSurv d r m 0 :=
    symWalkSurv_lower_bound hd hr0 hr1 hm_prod_bound
  have hpow_bound : (4 / 5 : ℝ) ≤ (1 - q) ^ m := one_sub_pow_ge_four_div_five hq0 hq1 hm_lt
  have hPhi_bound := hind m le_rfl
  rw [hPhi_0, hPhi_m] at hPhi_bound
  calc
    (16 / 25 : ℝ) = (4 / 5 : ℝ) * (4 / 5 : ℝ) := by norm_num
    _ ≤ (1 - q) ^ m * symWalkSurv d r m 0 :=
        mul_le_mul hpow_bound hsurv_bound (by norm_num) (pow_nonneg h1q.le m)
    _ ≤ μ.real (A m) := hPhi_bound

/-- Natural-number cutoff form of `measureReal_hittingAfter_ge_of_jumpWalk`: for every `m : ℕ` with
`(m : ℝ) ≤ jumpWalkThreshold d p q`, `16 / 25 ≤ μ.real {ω | (m : WithTop ℕ) ≤ hittingAfter ...}`. -/
theorem measureReal_hittingAfter_ge_of_jumpWalk_nat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℕ}
    (hZ : Adapted ℱ Z) (hZ0 : Z 0 =ᵐ[μ] 0) {d : ℕ} (hd : 4 * Real.log 10 ≤ (d : ℝ))
    {p q : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q) (hq1 : q < 1) (hpq : q + 2 * p ≤ 1)
    (h1 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | Z (t + 1) ω = s + 1}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ p))
    (h2 : ∀ t s : ℕ, 1 ≤ s → s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | Z (t + 1) ω = s + 1}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (μ[{ω | Z (t + 1) ω = s - 1}.indicator (1 : Ω → ℝ) | ℱ t]))
    (h3 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ q))
    {m : ℕ} (hm : (m : ℝ) ≤ jumpWalkThreshold d p q) :
    (16 / 25 : ℝ) ≤
      μ.real {ω | (m : WithTop ℕ) ≤ hittingAfter Z {s : ℕ | d ≤ s} 0 ω} := by
  have hceil : m ≤ Nat.ceil (jumpWalkThreshold d p q) := by
    exact_mod_cast hm.trans (Nat.le_ceil _)
  refine (measureReal_hittingAfter_ge_of_jumpWalk hZ hZ0 hd hp hq0 hq1 hpq h1 h2 h3).trans ?_
  refine measureReal_mono fun ω hω ↦ ?_
  exact le_trans (WithTop.coe_le_coe.mpr hceil) hω

/-- Real-valued hitting-time disjunction form of `measureReal_hittingAfter_ge_of_jumpWalk`,
equivalent to `Nat.ceil (jumpWalkThreshold d p q) ≤ hittingAfter Z {s | d ≤ s} 0 ω`. -/
theorem measureReal_hittingAfter_ge_of_jumpWalk_or_top {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℕ}
    (hZ : Adapted ℱ Z) (hZ0 : Z 0 =ᵐ[μ] 0) {d : ℕ} (hd : 4 * Real.log 10 ≤ (d : ℝ))
    {p q : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q) (hq1 : q < 1) (hpq : q + 2 * p ≤ 1)
    (h1 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | Z (t + 1) ω = s + 1}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ p))
    (h2 : ∀ t s : ℕ, 1 ≤ s → s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | Z (t + 1) ω = s + 1}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (μ[{ω | Z (t + 1) ω = s - 1}.indicator (1 : Ω → ℝ) | ℱ t]))
    (h3 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (μ[{ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
      {ω | Z t ω = s}.indicator (fun _ ↦ q)) :
    (16 / 25 : ℝ) ≤
      μ.real {ω | hittingAfter Z {s : ℕ | d ≤ s} 0 ω = ⊤ ∨
        ∃ k : ℕ, hittingAfter Z {s : ℕ | d ≤ s} 0 ω = (k : WithTop ℕ) ∧
          jumpWalkThreshold d p q ≤ (k : ℝ)} := by
  have hset :
      {ω | (Nat.ceil (jumpWalkThreshold d p q) : WithTop ℕ) ≤
          hittingAfter Z {s : ℕ | d ≤ s} 0 ω} =
        {ω | hittingAfter Z {s : ℕ | d ≤ s} 0 ω = ⊤ ∨
          ∃ k : ℕ, hittingAfter Z {s : ℕ | d ≤ s} 0 ω = (k : WithTop ℕ) ∧
            jumpWalkThreshold d p q ≤ (k : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    cases hT : hittingAfter Z {s : ℕ | d ≤ s} 0 ω with
    | top => simp
    | coe k =>
      simp only [WithTop.coe_ne_top, false_or]
      constructor
      · intro hk
        refine ⟨k, rfl, Nat.ceil_le.mp (WithTop.coe_le_coe.mp hk)⟩
      · rintro ⟨k', hk', hle⟩
        have hkk : k = k' := WithTop.coe_eq_coe.mp hk'
        subst hkk
        exact WithTop.coe_le_coe.mpr (Nat.ceil_le.mpr hle)
  rw [← hset]
  exact measureReal_hittingAfter_ge_of_jumpWalk hZ hZ0 hd hp hq0 hq1 hpq h1 h2 h3

/-- **Markov-chain wrapper for the symmetric jump-walk hitting-time lower bound**: for a
homogeneous Markov kernel `κ` on `S`, an observable `φ : S → ℕ` with `φ x₀ = 0`, and pointwise
transition bounds on `κ x`, the first hitting time of `{s | d ≤ s}` by `t ↦ φ (ω t)` under
`markovChainLaw (Measure.dirac x₀) κ` exceeds `jumpWalkThreshold d p q` with probability at least
`16 / 25`. -/
theorem markovChainLaw_real_hittingAfter_ge_of_jumpWalk {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {x₀ : S} {φ : S → ℕ} (hφ : Measurable φ)
    (hφ₀ : φ x₀ = 0) {d : ℕ} (hd : 4 * Real.log 10 ≤ (d : ℝ)) {p q : ℝ} (hp : 0 < p)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hpq : q + 2 * p ≤ 1)
    (h1 : ∀ x : S, φ x < d → (κ x).real {y | φ y = φ x + 1} ≤ p)
    (h2 : ∀ x : S, 1 ≤ φ x → φ x < d →
      (κ x).real {y | φ y = φ x + 1} ≤ (κ x).real {y | φ y = φ x - 1})
    (h3 : ∀ x : S, φ x < d →
      (κ x).real {y | 1 < Int.natAbs ((φ y : ℤ) - φ x)} ≤ q) :
    (16 / 25 : ℝ) ≤
      (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ).real
        {ω | (Nat.ceil (jumpWalkThreshold d p q) : WithTop ℕ) ≤
          hittingAfter (fun t (ω : ℕ → S) ↦ φ (ω t)) {s : ℕ | d ≤ s} 0 ω} := by
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ S)
  let Z : ℕ → (ℕ → S) → ℕ := fun t ω ↦ φ (ω t)
  have hmc := TauCeti.Probability.isMarkovChain_markovChainLaw (Measure.dirac x₀) κ
  have hZ_adapt : Adapted ℱ Z := fun t ↦ hφ.comp (Filtration.adapted_piLE t)
  have hZ0 : Z 0 =ᵐ[P] 0 := by
    have hlaw0 : HasLaw (Z 0) (Measure.dirac (0 : ℕ)) P := by
      have hcoord : HasLaw (fun ω : ℕ → S ↦ ω 0) (Measure.dirac x₀) P :=
        ⟨(measurable_pi_apply 0).aemeasurable,
          TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac x₀) κ⟩
      have hmap : HasLaw φ (Measure.dirac (0 : ℕ)) (Measure.dirac x₀) :=
        ⟨hφ.aemeasurable, by rw [Measure.map_dirac' hφ, hφ₀]⟩
      exact hmap.fun_comp hcoord
    exact hlaw0.ae_eq_of_dirac
  have hcond_eq : ∀ (t : ℕ) (B : Set S), MeasurableSet B →
      P[((fun ω : ℕ → S ↦ ω (t + 1)) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
        fun ω ↦ (κ (ω t)).real B := fun t B hB ↦ by
    simpa [Nat.add_comm] using hmc.condExp_indicator_add t 1 hB
  have hcond1 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (P[{ω | Z (t + 1) ω = s + 1}.indicator (1 : (ℕ → S) → ℝ) | ℱ t]) ≤ᵐ[P]
      {ω | Z t ω = s}.indicator (fun _ ↦ p) := fun t s hsd ↦ by
    filter_upwards [hcond_eq t (φ ⁻¹' {s + 1}) (hφ (MeasurableSet.singleton (s + 1)))] with ω hω
    by_cases hωs : Z t ω = s
    · rw [Set.indicator_of_mem hωs, Set.indicator_of_mem hωs]
      have hφeq : φ (ω t) = s := hωs
      rw [show P[{ω' | Z (t + 1) ω' = s + 1}.indicator (1 : (ℕ → S) → ℝ) | ℱ t] ω =
          (κ (ω t)).real {y | φ y = s + 1} from hω, ← hφeq]
      exact h1 (ω t) (hφeq.symm ▸ hsd)
    · rw [Set.indicator_of_notMem hωs, Set.indicator_of_notMem hωs]
  have hcond2 : ∀ t s : ℕ, 1 ≤ s → s < d → {ω | Z t ω = s}.indicator
      (P[{ω | Z (t + 1) ω = s + 1}.indicator (1 : (ℕ → S) → ℝ) | ℱ t]) ≤ᵐ[P]
      {ω | Z t ω = s}.indicator
        (P[{ω | Z (t + 1) ω = s - 1}.indicator (1 : (ℕ → S) → ℝ) | ℱ t]) :=
    fun t s hs1 hsd ↦ by
      filter_upwards [hcond_eq t (φ ⁻¹' {s + 1}) (hφ (MeasurableSet.singleton (s + 1))),
        hcond_eq t (φ ⁻¹' {s - 1}) (hφ (MeasurableSet.singleton (s - 1)))] with ω hωp hωm
      by_cases hωs : Z t ω = s
      · rw [Set.indicator_of_mem hωs, Set.indicator_of_mem hωs]
        have hφeq : φ (ω t) = s := hωs
        rw [show P[{ω' | Z (t + 1) ω' = s + 1}.indicator (1 : (ℕ → S) → ℝ) | ℱ t] ω =
            (κ (ω t)).real {y | φ y = s + 1} from hωp,
          show P[{ω' | Z (t + 1) ω' = s - 1}.indicator (1 : (ℕ → S) → ℝ) | ℱ t] ω =
            (κ (ω t)).real {y | φ y = s - 1} from hωm, ← hφeq]
        exact h2 (ω t) (hφeq.symm ▸ hs1) (hφeq.symm ▸ hsd)
      · rw [Set.indicator_of_notMem hωs, Set.indicator_of_notMem hωs]
  have hcond3 : ∀ t s : ℕ, s < d → {ω | Z t ω = s}.indicator
      (P[{ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : (ℕ → S) → ℝ) | ℱ t])
        ≤ᵐ[P]
      {ω | Z t ω = s}.indicator (fun _ ↦ q) := fun t s hsd ↦ by
    let Es : Set (ℕ → S) := {ω | Z t ω = s}
    have hEs_m : MeasurableSet[ℱ t] Es :=
      (hZ_adapt t) (MeasurableSet.of_discrete (s := {s}))
    let B : Set S := {y | 1 < Int.natAbs ((φ y : ℤ) - s)}
    have hB : MeasurableSet B :=
      measurableSet_lt measurable_const
        ((Measurable.of_discrete (α := ℕ) (β := ℕ)
          (f := fun k ↦ Int.natAbs ((k : ℤ) - (s : ℤ)))).comp hφ)
    have hfn_eq : Es.indicator
          ({ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : (ℕ → S) → ℝ)) =
        Es.indicator (((fun ω : ℕ → S ↦ ω (t + 1)) ⁻¹' B).indicator (1 : (ℕ → S) → ℝ)) := by
      ext ω
      by_cases hωs : ω ∈ Es
      · have hZs : Z t ω = s := hωs
        rw [Set.indicator_of_mem hωs, Set.indicator_of_mem hωs]
        by_cases hmem : 1 < Int.natAbs ((φ (ω (t + 1)) : ℤ) - s)
        · rw [Set.indicator_of_mem (by simpa [Z, hZs] using hmem),
            Set.indicator_of_mem (by simpa [B] using hmem)]
        · rw [Set.indicator_of_notMem (by simpa [Z, hZs] using hmem),
            Set.indicator_of_notMem (by simpa [B] using hmem)]
      · simp [Set.indicator_of_notMem hωs]
    have hint1 : Integrable
        ({ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : (ℕ → S) → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_jump_gt hZ_adapt t)
    have hint2 : Integrable (((fun ω : ℕ → S ↦ ω (t + 1)) ⁻¹' B).indicator (1 : (ℕ → S) → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hB.preimage (measurable_pi_apply (t + 1)))
    have hpull1 := condExp_indicator hint1 hEs_m
    have hpull2 := condExp_indicator hint2 hEs_m
    have hcongr : P[Es.indicator
          ({ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : (ℕ → S) → ℝ)) |
          ℱ t] =
        P[Es.indicator (((fun ω : ℕ → S ↦ ω (t + 1)) ⁻¹' B).indicator (1 : (ℕ → S) → ℝ)) |
          ℱ t] := by
      rw [hfn_eq]
    filter_upwards [hpull1, hpull2, hcond_eq t B hB] with ω hp1 hp2 hBω
    by_cases hωs : ω ∈ Es
    · rw [Set.indicator_of_mem hωs, Set.indicator_of_mem hωs]
      have hp1' : P[Es.indicator
            ({ω | 1 < Int.natAbs ((Z (t + 1) ω : ℤ) - Z t ω)}.indicator (1 : (ℕ → S) → ℝ)) |
            ℱ t] ω =
          P[{ω' | 1 < Int.natAbs ((Z (t + 1) ω' : ℤ) - Z t ω')}.indicator
            (1 : (ℕ → S) → ℝ) | ℱ t] ω := by rw [hp1, Set.indicator_of_mem hωs]
      have hp2' : P[Es.indicator
            (((fun ω : ℕ → S ↦ ω (t + 1)) ⁻¹' B).indicator (1 : (ℕ → S) → ℝ)) | ℱ t] ω =
          P[((fun ω' : ℕ → S ↦ ω' (t + 1)) ⁻¹' B).indicator (1 : (ℕ → S) → ℝ) | ℱ t] ω := by
        rw [hp2, Set.indicator_of_mem hωs]
      have hce_eq :
          P[{ω' | 1 < Int.natAbs ((Z (t + 1) ω' : ℤ) - Z t ω')}.indicator
              (1 : (ℕ → S) → ℝ) | ℱ t] ω = (κ (ω t)).real B := by
        rw [← hp1', hcongr, hp2']; exact hBω
      have hZs : φ (ω t) = s := hωs
      rw [hce_eq]; simpa [B, hZs] using h3 (ω t) (hZs.symm ▸ hsd)
    · rw [Set.indicator_of_notMem hωs, Set.indicator_of_notMem hωs]
  exact measureReal_hittingAfter_ge_of_jumpWalk hZ_adapt hZ0 hd hp hq0 hq1 hpq hcond1 hcond2 hcond3

/-- Process realization wrapper for `markovChainLaw_real_hittingAfter_ge_of_jumpWalk`: if the path
of `X : ℕ → Ω → S` has law `markovChainLaw (Measure.dirac x₀) κ` under `μ`, then the hitting time
of `{s | d ≤ s}` by `t ↦ φ (X t ω)` exceeds `jumpWalkThreshold d p q` with probability at least
`16 / 25`. -/
theorem HasLaw.measureReal_hittingAfter_ge_of_jumpWalk {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} {κ : Kernel S S} [IsMarkovKernel κ] {x₀ : S}
    {X : ℕ → Ω → S} (hX : HasLaw (fun ω t ↦ X t ω) (TauCeti.Probability.markovChainLaw
      (Measure.dirac x₀) κ) μ)
    {φ : S → ℕ} (hφ : Measurable φ) (hφ₀ : φ x₀ = 0) {d : ℕ} (hd : 4 * Real.log 10 ≤ (d : ℝ))
    {p q : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q) (hq1 : q < 1) (hpq : q + 2 * p ≤ 1)
    (h1 : ∀ x : S, φ x < d → (κ x).real {y | φ y = φ x + 1} ≤ p)
    (h2 : ∀ x : S, 1 ≤ φ x → φ x < d →
      (κ x).real {y | φ y = φ x + 1} ≤ (κ x).real {y | φ y = φ x - 1})
    (h3 : ∀ x : S, φ x < d →
      (κ x).real {y | 1 < Int.natAbs ((φ y : ℤ) - φ x)} ≤ q) :
    (16 / 25 : ℝ) ≤
      μ.real {ω | (Nat.ceil (jumpWalkThreshold d p q) : WithTop ℕ) ≤
        hittingAfter (fun t ω ↦ φ (X t ω)) {s : ℕ | d ≤ s} 0 ω} := by
  let M : ℕ := Nat.ceil (jumpWalkThreshold d p q)
  have hmeas : MeasurableSet
      {η : ℕ → S | (M : WithTop ℕ) ≤ hittingAfter (fun t η' ↦ φ (η' t)) {s : ℕ | d ≤ s} 0 η} := by
    have hadapt : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ S))
        (fun t (η : ℕ → S) ↦ φ (η t)) := fun t ↦ hφ.comp (Filtration.adapted_piLE t)
    have hstop : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S))
        (hittingAfter (fun t (η : ℕ → S) ↦ φ (η t)) {s : ℕ | d ≤ s} 0) :=
      MeasureTheory.Adapted.isStoppingTime_hittingAfter hadapt
        (MeasurableSet.of_discrete (s := {s : ℕ | d ≤ s}))
    exact (Filtration.piLE (X := fun _ : ℕ ↦ S)).le M _ (hstop.measurableSet_ge_of_countable M)
  have hev_eq :
      {ω | (M : WithTop ℕ) ≤ hittingAfter (fun t ω' ↦ φ (X t ω')) {s : ℕ | d ≤ s} 0 ω} =
        {ω | (M : WithTop ℕ) ≤
          hittingAfter (fun t (η' : ℕ → S) ↦ φ (η' t)) {s : ℕ | d ≤ s} 0 (fun t ↦ X t ω)} := rfl
  rw [hev_eq, _root_.ProbabilityTheory.HasLaw.measureReal_eq hX
      (p := fun η : ℕ → S ↦ (M : WithTop ℕ) ≤
        hittingAfter (fun t η' ↦ φ (η' t)) {s : ℕ | d ≤ s} 0 η) hmeas]
  exact markovChainLaw_real_hittingAfter_ge_of_jumpWalk κ hφ hφ₀ hd hp hq0 hq1 hpq h1 h2 h3

end JumpWalkTheorems

/-! ### 2. Non-vacuity Witnesses for Jump-Walk Hitting Bounds -/

section Witness

/-- Canonical lazy symmetric-plus-jump witness Markov kernel on `ℕ` stepping to `s ± 1` with
probability `1 / 4` (to `1` at `s = 0`) and jumping upward by `10` with probability `q`
(totalized when `q ∉ [0, 1 / 2]`). -/
noncomputable def witnessJumpKernel (q : ℝ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun s ↦
    if s = 0 then
      ENNReal.ofReal (1 / 4) • Measure.dirac 1 +
        ENNReal.ofReal q • Measure.dirac 10 +
        ENNReal.ofReal (3 / 4 - q) • Measure.dirac 0
    else
      ENNReal.ofReal (1 / 4) • Measure.dirac (s + 1) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (s - 1) +
        ENNReal.ofReal q • Measure.dirac (s + 10) +
        ENNReal.ofReal (1 / 2 - q) • Measure.dirac s

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.witnessJumpKernel`. -/
theorem witnessJumpKernel_def (q : ℝ) :
    witnessJumpKernel q =
      Kernel.ofFunOfCountable fun s ↦
        if s = 0 then
          ENNReal.ofReal (1 / 4) • Measure.dirac 1 +
            ENNReal.ofReal q • Measure.dirac 10 +
            ENNReal.ofReal (3 / 4 - q) • Measure.dirac 0
        else
          ENNReal.ofReal (1 / 4) • Measure.dirac (s + 1) +
            ENNReal.ofReal (1 / 4) • Measure.dirac (s - 1) +
            ENNReal.ofReal q • Measure.dirac (s + 10) +
            ENNReal.ofReal (1 / 2 - q) • Measure.dirac s := (rfl)

/-- `witnessJumpKernel q` is a Markov kernel on `ℕ` whenever `0 ≤ q ≤ 1 / 2`. -/
theorem isMarkovKernel_witnessJumpKernel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    IsMarkovKernel (witnessJumpKernel q) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  change (witnessJumpKernel q).toFun s Set.univ = 1
  rw [witnessJumpKernel_def]
  dsimp only [Kernel.ofFunOfCountable]
  split_ifs with hs
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem]
    change ENNReal.ofReal (1 / 4) * 1 + ENNReal.ofReal q * 1 +
        ENNReal.ofReal (3 / 4 - q) * 1 = 1
    simp only [mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) hq0,
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show (1 / 4 : ℝ) + q + (3 / 4 - q) = 1 by ring, ENNReal.ofReal_one]
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem]
    change ENNReal.ofReal (1 / 4) * 1 + ENNReal.ofReal (1 / 4) * 1 + ENNReal.ofReal q * 1 +
        ENNReal.ofReal (1 / 2 - q) * 1 = 1
    simp only [mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) hq0,
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show (1 / 4 : ℝ) + 1 / 4 + q + (1 / 2 - q) = 1 by ring, ENNReal.ofReal_one]

private lemma witnessJumpKernel_apply (q : ℝ) (s : ℕ) :
    witnessJumpKernel q s =
      if s = 0 then
        ENNReal.ofReal (1 / 4) • Measure.dirac 1 +
          ENNReal.ofReal q • Measure.dirac 10 +
          ENNReal.ofReal (3 / 4 - q) • Measure.dirac 0
      else
        ENNReal.ofReal (1 / 4) • Measure.dirac (s + 1) +
          ENNReal.ofReal (1 / 4) • Measure.dirac (s - 1) +
          ENNReal.ofReal q • Measure.dirac (s + 10) +
          ENNReal.ofReal (1 / 2 - q) • Measure.dirac s := by
  rw [witnessJumpKernel_def]; rfl

private lemma witnessJumpKernel_real_set {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (s : ℕ) (B : Set ℕ) :
    (witnessJumpKernel q s).real B =
      (by classical
       exact if s = 0 then
         (if (1 : ℕ) ∈ B then 1 / 4 else 0) +
           (if (10 : ℕ) ∈ B then q else 0) +
           (if (0 : ℕ) ∈ B then 3 / 4 - q else 0)
       else
         (if s + 1 ∈ B then 1 / 4 else 0) +
           (if s - 1 ∈ B then 1 / 4 else 0) +
           (if s + 10 ∈ B then q else 0) +
           (if s ∈ B then 1 / 2 - q else 0)) := by
  classical
  have hterm_ne : ∀ (c : ℝ) (a : ℕ), ENNReal.ofReal c * B.indicator 1 a ≠ ⊤ := fun c a ↦ by
    by_cases ha : a ∈ B <;> simp [ha]
  have hterm_val : ∀ (c : ℝ) (_hc : 0 ≤ c) (a : ℕ),
      (ENNReal.ofReal c * B.indicator 1 a).toReal = if a ∈ B then c else 0 := fun c hc a ↦ by
    by_cases ha : a ∈ B
    · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one, ENNReal.toReal_ofReal hc, ite_eq_left ha]
    · rw [Set.indicator_of_notMem ha, mul_zero, ENNReal.toReal_zero, ite_eq_right ha]
  rw [measureReal_def, witnessJumpKernel_apply]
  by_cases hs : s = 0
  · rw [ite_eq_left hs, ite_eq_left hs]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hterm_ne _ _, hterm_ne _ _⟩) (hterm_ne _ _),
      ENNReal.toReal_add (hterm_ne _ _) (hterm_ne _ _),
      hterm_val (1 / 4) (by norm_num) 1, hterm_val q hq0 10, hterm_val (3 / 4 - q) (by linarith) 0]
  · rw [ite_eq_right hs, ite_eq_right hs]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [ENNReal.toReal_add
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hterm_ne _ _, hterm_ne _ _⟩,
          hterm_ne _ _⟩) (hterm_ne _ _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hterm_ne _ _, hterm_ne _ _⟩) (hterm_ne _ _),
      ENNReal.toReal_add (hterm_ne _ _) (hterm_ne _ _),
      hterm_val (1 / 4) (by norm_num) (s + 1), hterm_val (1 / 4) (by norm_num) (s - 1),
      hterm_val q hq0 (s + 10), hterm_val (1 / 2 - q) (by linarith) s]

/-- **Non-vacuity witness for the symmetric jump-walk hitting-time lower bound**: on
`[Nontrivial ℕ]` and `[Nontrivial (ℕ → ℕ)]` with `d = 10` (`4 * log 10 ≤ 10`) and `p = 1 / 4`,
the explicit lazy jump Markov kernels `witnessJumpKernel q` at `q = 1 / 100` (with active jump
transitions of size `10`) and `q = 0` satisfy all jump-walk kernel hypotheses (`h1`, `h2`, `h3`)
and attain hitting probability at least `16 / 25` past `Nat.ceil (jumpWalkThreshold 10 (1/4) q)`. -/
private theorem exists_nontrivial_jumpWalk_witness :
    Nontrivial ℕ ∧ Nontrivial (ℕ → ℕ) ∧
    (4 * Real.log 10 ≤ ((10 : ℕ) : ℝ)) ∧
    (∀ q ∈ ({(1 / 100 : ℝ), (0 : ℝ)} : Set ℝ),
      ∃ (_ : IsMarkovKernel (witnessJumpKernel q)),
        (∀ x : ℕ, x < 10 → (witnessJumpKernel q x).real {y | y = x + 1} ≤ 1 / 4) ∧
        (∀ x : ℕ, 1 ≤ x → x < 10 →
          (witnessJumpKernel q x).real {y | y = x + 1} ≤
            (witnessJumpKernel q x).real {y | y = x - 1}) ∧
        (∀ x : ℕ, x < 10 →
          (witnessJumpKernel q x).real {y | 1 < Int.natAbs ((y : ℤ) - x)} ≤ q) ∧
        (16 / 25 : ℝ) ≤
          (TauCeti.Probability.markovChainLaw (Measure.dirac 0) (witnessJumpKernel q)).real
            {ω | (Nat.ceil (jumpWalkThreshold 10 (1 / 4) q) : WithTop ℕ) ≤
              hittingAfter (fun t ω ↦ ω t) {s : ℕ | 10 ≤ s} 0 ω}) := by
  have hd : 4 * Real.log 10 ≤ ((10 : ℕ) : ℝ) := by
    have := log_ten_lt_twelve_div_five
    norm_num at *
    linarith
  refine ⟨inferInstance, inferInstance, hd, fun q hq ↦ ?_⟩
  have hq_range : 0 ≤ q ∧ q ≤ 1 / 2 := by
    rcases hq with rfl | rfl <;> constructor <;> norm_num
  have hq0 : 0 ≤ q := hq_range.1
  have hq1 : q ≤ 1 / 2 := hq_range.2
  have inst : IsMarkovKernel (witnessJumpKernel q) := isMarkovKernel_witnessJumpKernel hq0 hq1
  have h1 : ∀ x : ℕ, x < 10 → (witnessJumpKernel q x).real {y | y = x + 1} ≤ 1 / 4 := by
    intro x _
    rw [witnessJumpKernel_real_set hq0 hq1]
    by_cases hx0 : x = 0
    · rw [ite_eq_left hx0, ite_eq_left (show (1 : ℕ) ∈ {y : ℕ | y = x + 1} by simp [hx0]),
        ite_eq_right (show (10 : ℕ) ∉ {y : ℕ | y = x + 1} by simp [hx0]),
        ite_eq_right (show (0 : ℕ) ∉ {y : ℕ | y = x + 1} by simp)]
      norm_num
    · rw [ite_eq_right hx0, ite_eq_left (show x + 1 ∈ {y : ℕ | y = x + 1} from rfl),
        ite_eq_right (show x - 1 ∉ {y : ℕ | y = x + 1} by simp),
        ite_eq_right (show x + 10 ∉ {y : ℕ | y = x + 1} by simp),
        ite_eq_right (show x ∉ {y : ℕ | y = x + 1} by simp)]
      norm_num
  have h2 : ∀ x : ℕ, 1 ≤ x → x < 10 →
      (witnessJumpKernel q x).real {y | y = x + 1} ≤
        (witnessJumpKernel q x).real {y | y = x - 1} := by
    intro x hx1 _
    have hx0 : x ≠ 0 := by omega
    rw [witnessJumpKernel_real_set hq0 hq1, witnessJumpKernel_real_set hq0 hq1,
      ite_eq_right hx0, ite_eq_right hx0]
    have hx_eq : x ≠ x - 1 := by omega
    rw [ite_eq_left (show x + 1 ∈ {y : ℕ | y = x + 1} from rfl),
      ite_eq_right (show x - 1 ∉ {y : ℕ | y = x + 1} by simp),
      ite_eq_right (show x + 10 ∉ {y : ℕ | y = x + 1} by simp),
      ite_eq_right (show x ∉ {y : ℕ | y = x + 1} by simp),
      ite_eq_right (show x + 1 ∉ {y : ℕ | y = x - 1} by simp; omega),
      ite_eq_left (show x - 1 ∈ {y : ℕ | y = x - 1} from rfl),
      ite_eq_right (show x + 10 ∉ {y : ℕ | y = x - 1} by simp; omega),
      ite_eq_right (show x ∉ {y : ℕ | y = x - 1} by simp [hx_eq])]
    norm_num
  have h3 : ∀ x : ℕ, x < 10 →
      (witnessJumpKernel q x).real {y | 1 < Int.natAbs ((y : ℤ) - x)} ≤ q := by
    intro x _
    rw [witnessJumpKernel_real_set hq0 hq1]
    simp only [Set.mem_ofPred_eq, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero]
    by_cases hx0 : x = 0
    · rw [ite_eq_left hx0,
        ite_eq_right (show ¬ 1 < Int.natAbs ((1 : ℤ) - x) by simp [hx0]),
        ite_eq_left (show 1 < Int.natAbs ((10 : ℤ) - x) by simp [hx0]),
        ite_eq_right (show ¬ 1 < Int.natAbs ((0 : ℤ) - x) by simp [hx0])]
      linarith
    · rw [ite_eq_right hx0,
        ite_eq_right (show ¬ 1 < Int.natAbs (((x + 1 : ℕ) : ℤ) - x) by simp),
        ite_eq_right (show ¬ 1 < Int.natAbs (((x - 1 : ℕ) : ℤ) - x) by simp; omega),
        ite_eq_left (show 1 < Int.natAbs (((x + 10 : ℕ) : ℤ) - x) by simp),
        ite_eq_right (show ¬ 1 < Int.natAbs ((x : ℤ) - x) by simp)]
      linarith
  exact ⟨inst, h1, h2, h3, markovChainLaw_real_hittingAfter_ge_of_jumpWalk (witnessJumpKernel q)
    measurable_id rfl hd (p := 1 / 4) (q := q) (by norm_num) hq0 (by linarith)
    (by linarith) h1 h2 h3⟩

end Witness

end PaperLib.ProbabilityTheory
