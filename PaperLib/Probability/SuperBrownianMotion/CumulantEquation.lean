module

public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import PaperLib.Probability.SuperBrownianMotion.BranchingMechanism

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Cumulant Equations: Mild Well-Posedness, A Priori Bounds, and Comparison

This module develops the mild Duhamel theory of nonlinear log-Laplace cumulant evolution equations
for a Markov continuous-path law family $P = (P_x)_{x \in S}$ on a Borel state space $S$ and a
Lévy–Khintchine branching mechanism $\psi$:
$$v(t, x) = \int g(\omega(t))\,\mathrm{d}P_x(\omega)
  + \int_0^t \left(\int \varphi(\omega(s))\,\mathrm{d}P_x(\omega)\right)\mathrm{d}s
  - \int_0^t \left(\int \psi\bigl(v(t - s, \omega(s))\bigr)\,\mathrm{d}P_x(\omega)\right)
    \mathrm{d}s.$$

## Main declarations

* `ProbabilityTheory.cumulantDuhamelOp`, `ProbabilityTheory.cumulantDuhamelOp_zero`,
  `ProbabilityTheory.measurable_cumulantDuhamelOp`, `ProbabilityTheory.IsMildCumulantSolution`,
  `ProbabilityTheory.cumulantSolution`.
* `ProbabilityTheory.IsMildCumulantSolution.eq_of_isMildCumulantSolution`,
  `ProbabilityTheory.existsUnique_isMildCumulantSolution`,
  `ProbabilityTheory.isMildCumulantSolution_cumulantSolution`,
  `ProbabilityTheory.eq_cumulantSolution_of_isMildCumulantSolution`,
  `ProbabilityTheory.measurable_cumulantSolution`, `ProbabilityTheory.cumulantSolution_zero`,
  `ProbabilityTheory.cumulantSolution_zero_data`.
* `ProbabilityTheory.cumulantSolution_nonneg`, `ProbabilityTheory.cumulantSolution_le_exp_mul`,
  `ProbabilityTheory.cumulantSolution_le_of_forall_nonneg_le_branchingMechanism`,
  `ProbabilityTheory.cumulantSolution_le_add_sq_div_four_mul`,
  `ProbabilityTheory.cumulantSolution_le_of_branchingMechanism_and_data_le`,
  `ProbabilityTheory.cumulantSolution_mono_data`.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Mild cumulant Duhamel operator, solution predicate, and canonical selector -/

section CumulantDuhamelOperator

variable {S : Type*} [TopologicalSpace S]

/-- Mild cumulant Duhamel operator associated with $(P, \psi, g, \varphi)$:
$$(t, x) \mapsto \int g(\omega(t))\,\mathrm{d}P_x(\omega)
  + \int_0^t \left(\int \varphi(\omega(s))\,\mathrm{d}P_x(\omega)\right)\mathrm{d}s
  - \int_0^t \left(\int \psi\bigl(v(t - s, \omega(s))\bigr)\,\mathrm{d}P_x(\omega)\right)
    \mathrm{d}s.$$ -/
noncomputable def cumulantDuhamelOp (P : S → Measure C(ℝ≥0, S)) (ψ : ℝ → ℝ)
    (g φ : S → ℝ) (v : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) : ℝ :=
  (∫ ω, g (ω t) ∂P x) +
    (∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, φ (ω (Real.toNNReal s)) ∂P x) -
    (∫ s in (0 : ℝ)..(t : ℝ),
      ∫ ω, ψ (v (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x)

/-- Function-level unfolding identity for `ProbabilityTheory.cumulantDuhamelOp`. -/
theorem cumulantDuhamelOp_def (P : S → Measure C(ℝ≥0, S)) (ψ : ℝ → ℝ)
    (g φ : S → ℝ) (v : ℝ≥0 → S → ℝ) :
    cumulantDuhamelOp P ψ g φ v = fun t x ↦
      (∫ ω, g (ω t) ∂P x) +
        (∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, φ (ω (Real.toNNReal s)) ∂P x) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          ∫ ω, ψ (v (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) := rfl

@[simp, grind =]
theorem cumulantDuhamelOp_apply (P : S → Measure C(ℝ≥0, S)) (ψ : ℝ → ℝ)
    (g φ : S → ℝ) (v : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) :
    cumulantDuhamelOp P ψ g φ v t x =
      (∫ ω, g (ω t) ∂P x) +
        (∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, φ (ω (Real.toNNReal s)) ∂P x) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          ∫ ω, ψ (v (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) := rfl

end CumulantDuhamelOperator

section CumulantSolutionPredicates

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- Evaluating `cumulantDuhamelOp` at $t = 0$ recovers $g(x)$ under a Markov path law family. -/
theorem cumulantDuhamelOp_zero {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (ψ : ℝ → ℝ) (g φ : S → ℝ) (v : ℝ≥0 → S → ℝ) (x : S) :
    cumulantDuhamelOp P ψ g φ v 0 x = g x := by
  have := hP.isProbabilityMeasure x
  rw [cumulantDuhamelOp_apply]
  have hae : (fun ω : C(ℝ≥0, S) ↦ g (ω 0)) =ᵐ[P x] fun _ ↦ g x :=
    (hP.ae_eval_zero_eq x).mono fun ω hω ↦ by simp [hω]
  simp [integral_congr_ae hae]

/-- A function $v : \mathbb{R}_{\ge 0} \to S \to \mathbb{R}$ is a **mild cumulant solution** for
$(P, \psi, g, \varphi)$ if it is jointly measurable on $\mathbb{R}_{\ge 0} \times S$, nonnegative,
bounded on $[0, T] \times S$ for each $T \ge 0$, and fixes `cumulantDuhamelOp P ψ g φ`. -/
def IsMildCumulantSolution (P : S → Measure C(ℝ≥0, S)) (ψ : ℝ → ℝ)
    (g φ : S → ℝ) (v : ℝ≥0 → S → ℝ) : Prop :=
  Measurable (Function.uncurry v) ∧ (∀ t x, 0 ≤ v t x) ∧
    (∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ x : S, v t x ≤ M) ∧
    ∀ t x, v t x = cumulantDuhamelOp P ψ g φ v t x

/-- Function-level unfolding identity for `ProbabilityTheory.IsMildCumulantSolution`. -/
theorem isMildCumulantSolution_def (P : S → Measure C(ℝ≥0, S)) (ψ : ℝ → ℝ) (g φ : S → ℝ) :
    IsMildCumulantSolution P ψ g φ = fun v ↦
      Measurable (Function.uncurry v) ∧ (∀ t x, 0 ≤ v t x) ∧
        (∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ x : S, v t x ≤ M) ∧
        ∀ t x, v t x = cumulantDuhamelOp P ψ g φ v t x := rfl

@[simp, grind =]
theorem isMildCumulantSolution_iff (P : S → Measure C(ℝ≥0, S)) (ψ : ℝ → ℝ)
    (g φ : S → ℝ) (v : ℝ≥0 → S → ℝ) :
    IsMildCumulantSolution P ψ g φ v ↔
      Measurable (Function.uncurry v) ∧ (∀ t x, 0 ≤ v t x) ∧
        (∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ x : S, v t x ≤ M) ∧
        ∀ t x, v t x = cumulantDuhamelOp P ψ g φ v t x := Iff.rfl

/-- Constructor for `ProbabilityTheory.IsMildCumulantSolution`. -/
theorem IsMildCumulantSolution.mk {P : S → Measure C(ℝ≥0, S)} {ψ : ℝ → ℝ}
    {g φ : S → ℝ} {v : ℝ≥0 → S → ℝ}
    (hv_meas : Measurable (Function.uncurry v)) (hv_nonneg : ∀ t x, 0 ≤ v t x)
    (hv_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ x : S, v t x ≤ M)
    (hv_fix : ∀ t x, v t x = cumulantDuhamelOp P ψ g φ v t x) :
    IsMildCumulantSolution P ψ g φ v := ⟨hv_meas, hv_nonneg, hv_bdd, hv_fix⟩

/-- Joint measurability of a mild cumulant solution. -/
theorem IsMildCumulantSolution.measurable {P : S → Measure C(ℝ≥0, S)} {ψ : ℝ → ℝ}
    {g φ : S → ℝ} {v : ℝ≥0 → S → ℝ} (hv : IsMildCumulantSolution P ψ g φ v) :
    Measurable (Function.uncurry v) := hv.1

/-- Pointwise nonnegativity of a mild cumulant solution. -/
theorem IsMildCumulantSolution.nonneg {P : S → Measure C(ℝ≥0, S)} {ψ : ℝ → ℝ}
    {g φ : S → ℝ} {v : ℝ≥0 → S → ℝ} (hv : IsMildCumulantSolution P ψ g φ v)
    (t : ℝ≥0) (x : S) : 0 ≤ v t x := hv.2.1 t x

/-- Uniform boundedness of a mild cumulant solution on $[0, T] \times S$. -/
theorem IsMildCumulantSolution.bdd_on_Iic {P : S → Measure C(ℝ≥0, S)} {ψ : ℝ → ℝ}
    {g φ : S → ℝ} {v : ℝ≥0 → S → ℝ} (hv : IsMildCumulantSolution P ψ g φ v)
    (T : ℝ≥0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ x : S, v t x ≤ M := hv.2.2.1 T

/-- Fixed-point identity of a mild cumulant solution. -/
theorem IsMildCumulantSolution.fixed_eq {P : S → Measure C(ℝ≥0, S)} {ψ : ℝ → ℝ}
    {g φ : S → ℝ} {v : ℝ≥0 → S → ℝ} (hv : IsMildCumulantSolution P ψ g φ v)
    (t : ℝ≥0) (x : S) : v t x = cumulantDuhamelOp P ψ g φ v t x := hv.2.2.2 t x

/-- Initial-value identity $v(0, x) = g(x)$ for a mild cumulant solution. -/
theorem IsMildCumulantSolution.zero_apply {P : S → Measure C(ℝ≥0, S)} {ψ : ℝ → ℝ}
    {g φ : S → ℝ} {v : ℝ≥0 → S → ℝ} (hv : IsMildCumulantSolution P ψ g φ v)
    (hP : IsMarkovPathLawFamily P) (x : S) : v 0 x = g x := by
  rw [hv.fixed_eq 0 x, cumulantDuhamelOp_zero hP]

/-- Canonical mild cumulant solution selector for $(P, \beta, \alpha, n, g, \varphi)$, chosen via
`Classical.choose` when a mild solution exists and defaulting to $0$ otherwise. -/
noncomputable def cumulantSolution (P : S → Measure C(ℝ≥0, S)) (β α : ℝ) (n : Measure ℝ)
    (g φ : S → ℝ) (t : ℝ≥0) (x : S) : ℝ := by
  classical exact
    if h : ∃ v : ℝ≥0 → S → ℝ, IsMildCumulantSolution P (branchingMechanism β α n) g φ v then
      Classical.choose h t x
    else 0

/-- Defining equation for `ProbabilityTheory.cumulantSolution`. -/
theorem cumulantSolution_def (P : S → Measure C(ℝ≥0, S)) (β α : ℝ) (n : Measure ℝ)
    (g φ : S → ℝ) (t : ℝ≥0) (x : S) :
    cumulantSolution P β α n g φ t x = (by
      classical exact
        if h : ∃ v : ℝ≥0 → S → ℝ, IsMildCumulantSolution P (branchingMechanism β α n) g φ v then
          Classical.choose h t x
        else 0) := rfl

/-- Pointwise nonnegativity of `ProbabilityTheory.cumulantSolution`. -/
theorem cumulantSolution_nonneg (P : S → Measure C(ℝ≥0, S)) (β α : ℝ) (n : Measure ℝ)
    (g φ : S → ℝ) (t : ℝ≥0) (x : S) :
    0 ≤ cumulantSolution P β α n g φ t x := by
  classical rw [cumulantSolution_def]; split_ifs with h
  · exact (Classical.choose_spec h).nonneg t x
  · exact le_rfl

/-- Joint Borel measurability of `ProbabilityTheory.cumulantSolution`. -/
theorem measurable_cumulantSolution (P : S → Measure C(ℝ≥0, S)) (β α : ℝ) (n : Measure ℝ)
    (g φ : S → ℝ) :
    Measurable (Function.uncurry (cumulantSolution P β α n g φ)) := by
  classical
  by_cases h : ∃ v : ℝ≥0 → S → ℝ, IsMildCumulantSolution P (branchingMechanism β α n) g φ v
  · have heq : Function.uncurry (cumulantSolution P β α n g φ) =
        Function.uncurry (Classical.choose h) := by
      ext ⟨t, x⟩; dsimp only [Function.uncurry]
      rw [cumulantSolution_def, dite_eq_left_of_eq_true (eq_true h)]
    rw [heq]; exact (Classical.choose_spec h).measurable
  · have heq : Function.uncurry (cumulantSolution P β α n g φ) = fun _ ↦ 0 := by
      ext ⟨t, x⟩; dsimp only [Function.uncurry]
      rw [cumulantSolution_def, dite_eq_right_of_eq_false (eq_false h)]
    rw [heq]; exact measurable_const

end CumulantSolutionPredicates

/-! ### Measurability, calculus, and Markov Fubini helpers -/

section Helpers

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

private lemma abs_integral_eval_le {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {f : S → ℝ} {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B) (t : ℝ≥0) (x : S) :
    |∫ ω, f (ω t) ∂P x| ≤ B := by
  have := hP.isProbabilityMeasure x; rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω ↦ hf_bdd (ω t))).trans_eq
    (by simp)

private lemma abs_interval_pathLaw_le {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {F : ℝ≥0 → S → ℝ} {r : ℝ≥0} {B : ℝ} (hF_bdd : ∀ τ ≤ r, ∀ y, |F τ y| ≤ B) (x : S) :
    |∫ τ in (0 : ℝ)..(r : ℝ), ∫ ω, F (r - Real.toNNReal τ) (ω (Real.toNNReal τ)) ∂P x| ≤
      B * (r : ℝ) := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := (0 : ℝ))
    (b := (r : ℝ)) fun τ _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_eval_le (f := F (r - Real.toNNReal τ)) hP
        (hF_bdd (r - Real.toNNReal τ) tsub_le_self) (Real.toNNReal τ) x
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg r)] at hle

variable [BorelSpace S]

private lemma integrable_eval {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {f : S → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) (t : ℝ≥0) (x : S) :
    Integrable (fun ω : C(ℝ≥0, S) ↦ f (ω t)) (P x) := by
  have := hP.isProbabilityMeasure x
  exact Integrable.mono' (integrable_const B)
    (hf.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ hb (ω t))

private lemma measurable_pathLaw_single {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {f : S → ℝ} (hf : Measurable f) : Measurable (fun p : ℝ≥0 × S ↦ ∫ ω, f (ω p.1) ∂P p.2) :=
  measurable_integral_pathLaw (F := fun q : ℝ≥0 × S × C(ℝ≥0, S) ↦ f (q.2.2 q.1)) hP
    (hf.comp ((continuous_eval.comp continuous_swap).measurable.comp
      (measurable_fst.prodMk measurable_snd.snd)))

private lemma measurable_pathLaw_shifted {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {F : ℝ≥0 → S → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun q : (ℝ≥0 × ℝ≥0) × S ↦ ∫ ω, F q.1.1 (ω q.1.2) ∂P q.2) :=
  measurable_integral_pathLaw hP (hF.comp (measurable_fst.fst.prodMk
    ((continuous_eval.comp continuous_swap).measurable.comp
      (measurable_fst.snd.prodMk measurable_snd.snd))))

private lemma measurable_exp_duhamel {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (Λ : ℝ) {F : ℝ≥0 → S → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : ℝ≥0 × S ↦ ∫ s in (0 : ℝ)..(p.1 : ℝ), Real.exp (-Λ * s) *
      ∫ ω, F (p.1 - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P p.2) :=
  measurable_intervalIntegral_zero (g := fun p : ℝ≥0 × S ↦ (p.1 : ℝ))
    (NNReal.continuous_coe.measurable.comp measurable_fst) (fun p ↦ NNReal.coe_nonneg p.1)
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
      ((measurable_pathLaw_shifted hP hF).comp
        (((measurable_fst.fst.sub (measurable_real_toNNReal.comp measurable_snd)).prodMk
          (measurable_real_toNNReal.comp measurable_snd)).prodMk measurable_fst.snd)))

/-- Joint Borel measurability of `cumulantDuhamelOp P ψ g φ v` on $\mathbb{R}_{\ge 0} \times S$. -/
theorem measurable_cumulantDuhamelOp {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {g φ : S → ℝ} (hg : Measurable g) (hφ : Measurable φ)
    {v : ℝ≥0 → S → ℝ} (hv : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (cumulantDuhamelOp P ψ g φ v)) :=
  ((measurable_pathLaw_single hP hg).add
    (by simpa using measurable_exp_duhamel hP 0 (F := fun _ y ↦ φ y) (hφ.comp measurable_snd))).sub
    (by simpa using measurable_exp_duhamel hP 0 (F := fun r y ↦ ψ (v r y)) (hψ.comp hv))

private lemma integral_exp_sub {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (a * (t - s)) = (Real.exp (a * t) - 1) / a := by
  have hd : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun s : ℝ ↦ -(Real.exp (a * (t - s)) / a)) (Real.exp (a * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ ↦ a * (t - s)) (a * (0 - 1)) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul a
    exact (h1.exp.div_const a).neg.congr_deriv (by field_simp [ha]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp; ring

private lemma integral_mul_exp_neg (Λ t : ℝ) :
    ∫ s in (0 : ℝ)..t, Λ * Real.exp (-Λ * s) = 1 - Real.exp (-Λ * t) := by
  have hd : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-Λ * s)) (Λ * Real.exp (-Λ * s)) s := fun s _ ↦
    ((hasDerivAt_id' s).const_mul (-Λ)).exp.neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp; ring

private lemma integral_envelope_deriv (Λ βpos Mg Mφ t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-Λ * s) * (Mφ * Real.exp (βpos * (t - s)) +
      (Λ + βpos) * (Mg + Mφ * (t - s)) * Real.exp (βpos * (t - s)))) =
      (Mg + Mφ * t) * Real.exp (βpos * t) - Mg * Real.exp (-Λ * t) := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt
      (fun s : ℝ ↦ -(Mg + Mφ * (t - s)) * Real.exp (-Λ * s + βpos * (t - s)))
      (Real.exp (-Λ * s) * (Mφ * Real.exp (βpos * (t - s)) +
        (Λ + βpos) * (Mg + Mφ * (t - s)) * Real.exp (βpos * (t - s)))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(Mg + Mφ * (t - s))) Mφ s :=
      ((hasDerivAt_const s Mg).add
        (((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul Mφ)).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ -Λ * s + βpos * (t - s)) (-(Λ + βpos)) s :=
      (((hasDerivAt_id' s).const_mul (-Λ)).add
        (((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul βpos)).congr_deriv (by ring)
    exact (h1.mul h2.exp).congr_deriv (by rw [Real.exp_add]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp; ring

private lemma triangle_intervalIntegral_exp (Λ : ℝ) {t B : ℝ} (ht : 0 ≤ t) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_bdd : ∀ σ ∈ Ioc 0 t, |q σ| ≤ B) :
    (∫ s in (0 : ℝ)..t, Λ * Real.exp (-Λ * s) * ∫ σ in s..t, q σ) =
      ∫ σ in (0 : ℝ)..t, (1 - Real.exp (-Λ * σ)) * q σ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t); have : IsFiniteMeasure μ := inferInstance
  let K : ℝ → ℝ → ℝ := fun s σ ↦ if s < σ then Λ * Real.exp (-Λ * s) * q σ else 0
  have hK_m : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_fst))).mul (hq_meas.comp measurable_snd)) measurable_const
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine Integrable.mono' (integrable_const (|Λ| * Real.exp (|Λ| * t) * max B 0))
      hK_m.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hK_m.norm measurable_const)]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      (ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ ?_
    dsimp only [Function.uncurry, K]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (neg_le_abs Λ) hs.1.le).trans
          (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg Λ)))) (abs_nonneg Λ))
        ((hq_bdd σ hσ).trans (le_max_left B 0)) (abs_nonneg _) (by positivity)
    · rw [norm_zero]; positivity
  have hlhs : (∫ s, (∫ σ, K s σ ∂μ) ∂μ) =
      ∫ s in (0 : ℝ)..t, Λ * Real.exp (-Λ * s) * ∫ σ in s..t, q σ := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show (fun σ ↦ K s σ) = (Ioi s).indicator (fun σ ↦ Λ * Real.exp (-Λ * s) * q σ) from by
        ext σ; by_cases h : s < σ <;> simp [K, h],
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Ioi s ∩ Ioc 0 t = Ioc s t from by
        ext σ; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs.1.trans h1, h2⟩⟩,
      integral_const_mul, ← intervalIntegral.integral_of_le hs.2]
  have hrhs : (∫ σ, (∫ s, K s σ ∂μ) ∂μ) = ∫ σ in (0 : ℝ)..t, (1 - Real.exp (-Λ * σ)) * q σ := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
    rw [show (fun s ↦ K s σ) = (Iio σ).indicator (fun s ↦ Λ * Real.exp (-Λ * s) * q σ) from by
        ext s; by_cases h : s < σ <;> simp [K, h],
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio σ ∩ Ioc 0 t = Ioo 0 σ from by
        ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hσ.2⟩⟩,
      setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le hσ.1.le, integral_mul_exp_neg]
  rw [← hlhs, ← hrhs, integral_integral_swap hK_int]

private lemma intervalIntegrable_exp_pathLaw {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (c Λ : ℝ) {F : ℝ≥0 → S → ℝ} {t : ℝ≥0} {B : ℝ}
    (hF_meas : Measurable (Function.uncurry F)) (hF_bdd : ∀ r ≤ t, ∀ y, |F r y| ≤ B) (x : S) :
    IntervalIntegrable (fun s : ℝ ↦ c * Real.exp (-Λ * s) *
      ∫ ω, F (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) volume 0 (t : ℝ) := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable (Integrable.mono'
    (integrableOn_const (C := |c| * Real.exp (|Λ| * (t : ℝ)) * max B 0) (hs := by simp)) ?_ ?_)
  · exact ((show Measurable (fun s : ℝ ↦ c * Real.exp (-Λ * s)) by fun_prop).mul
      ((measurable_pathLaw_shifted hP hF_meas).comp
        (((measurable_const.sub measurable_real_toNNReal).prodMk measurable_real_toNNReal).prodMk
          measurable_const))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_uIcc]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t), mem_Icc] at hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (neg_le_abs Λ) hs.1).trans
        (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg Λ)))) (abs_nonneg c))
      (abs_integral_eval_le hP
        (fun y ↦ (hF_bdd (t - Real.toNNReal s) tsub_le_self y).trans (le_max_left B 0))
        (Real.toNNReal s) x) (abs_nonneg _) (by positivity)

private lemma intervalIntegral_exp_sub_pathLaw {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (Λ : ℝ) {F₁ F₂ : ℝ≥0 → S → ℝ} {t : ℝ≥0} {B₁ B₂ : ℝ}
    (hF₁ : Measurable (Function.uncurry F₁)) (hF₂ : Measurable (Function.uncurry F₂))
    (hb₁ : ∀ r ≤ t, ∀ y, |F₁ r y| ≤ B₁) (hb₂ : ∀ r ≤ t, ∀ y, |F₂ r y| ≤ B₂) (x : S) :
    (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) *
        ∫ ω, F₁ (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) -
      (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) *
        ∫ ω, F₂ (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) *
        ∫ ω, (F₁ (t - Real.toNNReal s) (ω (Real.toNNReal s)) -
          F₂ (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x := by
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-Λ * s) *
      ∫ ω, F₁ (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) volume 0 (t : ℝ) := by
    simpa only [one_mul] using intervalIntegrable_exp_pathLaw hP 1 Λ hF₁ hb₁ x
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-Λ * s) *
      ∫ ω, F₂ (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) volume 0 (t : ℝ) := by
    simpa only [one_mul] using intervalIntegrable_exp_pathLaw hP 1 Λ hF₂ hb₂ x
  rw [← intervalIntegral.integral_sub hi1 hi2]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
  rw [← mul_sub, ← integral_sub
    (integrable_eval (f := F₁ (t - Real.toNNReal s)) hP
      (hF₁.comp (measurable_prodMk_left (m := inferInstance)))
      (hb₁ (t - Real.toNNReal s) tsub_le_self) (Real.toNNReal s) x)
    (integrable_eval (f := F₂ (t - Real.toNNReal s)) hP
      (hF₂.comp (measurable_prodMk_left (m := inferInstance)))
      (hb₂ (t - Real.toNNReal s) tsub_le_self) (Real.toNNReal s) x)]

private lemma bielecki_integral_bound {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {Λ μ C D : ℝ} (hΛ : 0 ≤ Λ) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hdiv : C / μ ≤ 2 / 3) {G : ℝ≥0 → S → ℝ} {t : ℝ≥0} {B : ℝ}
    (hG_meas : Measurable (Function.uncurry G)) (hG_bdd : ∀ r ≤ t, ∀ y, |G r y| ≤ B)
    (hG_exp : ∀ r ≤ t, ∀ y, |G r y| ≤ C * (Real.exp (μ * (r : ℝ)) * D)) (x : S) :
    Real.exp (-μ * (t : ℝ)) * |∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) *
        ∫ ω, G (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x| ≤ (2 / 3 : ℝ) * D := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-Λ * s) *
      ∫ ω, G (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) volume 0 (t : ℝ) := by
    simpa only [one_mul] using intervalIntegrable_exp_pathLaw hP 1 Λ hG_meas hG_bdd x
  have hint_le : |∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) *
        ∫ ω, G (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x| ≤
      (C * D) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (μ * ((t : ℝ) - s)) := by
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_nonneg t)).trans ?_
    refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) hi.norm
      (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)) fun s ⟨hs0, hst⟩ ↦ ?_
    have hcoe : ((t - Real.toNNReal s : ℝ≥0) : ℝ) = (t : ℝ) - s := by
      rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hst), Real.coe_toNNReal s hs0]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-Λ * s) * _ ≤ 1 * (C * (Real.exp (μ * ((t : ℝ) - s)) * D)) :=
          mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
            (abs_integral_eval_le hP (fun y ↦ by
              simpa only [hcoe] using hG_exp (t - Real.toNNReal s) tsub_le_self y)
              (Real.toNNReal s) x) (abs_nonneg _) zero_le_one
      _ = C * D * Real.exp (μ * ((t : ℝ) - s)) := by ring
  rw [integral_exp_sub hμ.ne' (t : ℝ)] at hint_le
  have he : Real.exp (-μ * (t : ℝ)) * ((Real.exp (μ * (t : ℝ)) - 1) / μ) ≤ 1 / μ := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hμ, mul_sub, ← Real.exp_add, mul_one,
      neg_mul, neg_add_cancel, Real.exp_zero]; linarith [Real.exp_pos (-(μ * (t : ℝ)))]
  calc Real.exp (-μ * (t : ℝ)) * _
      ≤ (C * D) * (Real.exp (-μ * (t : ℝ)) * ((Real.exp (μ * (t : ℝ)) - 1) / μ)) := by
        nlinarith [Real.exp_nonneg (-μ * (t : ℝ))]
    _ ≤ (C * D) * (1 / μ) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (C / μ) * D := by ring
    _ ≤ (2 / 3 : ℝ) * D := mul_le_mul_of_nonneg_right hdiv hD

private lemma markov_chapman_kolmogorov {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (s r : ℝ≥0) (x : S) {f : S → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    ∫ ω, (∫ ω', f (ω' r) ∂P (ω s)) ∂P x = ∫ ω, f (ω (r + s)) ∂P x := by
  simpa only [one_mul, pathShift_apply] using (hP.markov_integral s x (G := fun _ ↦ (1 : ℝ))
    (H := fun ω' ↦ f (ω' r)) (M₁ := 1) (M₂ := M) measurable_const
    (hf_meas.comp (ContinuousMap.measurable_eval r)) (fun _ ↦ by norm_num)
    (fun ω' ↦ hf_bdd (ω' r))).symm

private lemma markov_shift_intervalIntegral {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (s r : ℝ≥0) (x : S) {F : ℝ≥0 → S → ℝ} {M : ℝ}
    (hF_meas : Measurable (Function.uncurry F)) (hF_bdd : ∀ τ ≤ r, ∀ y, |F τ y| ≤ M) :
    (∫ ω, (∫ τ in (0 : ℝ)..(r : ℝ),
        ∫ ω', F (r - Real.toNNReal τ) (ω' (Real.toNNReal τ)) ∂P (ω s)) ∂P x) =
      ∫ σ in (s : ℝ)..((r + s : ℝ≥0) : ℝ),
        ∫ ω, F (r + s - Real.toNNReal σ) (ω (Real.toNNReal σ)) ∂P x := by
  have := hP.isProbabilityMeasure x
  let μr : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (r : ℝ))
  have : IsFiniteMeasure μr := inferInstance
  let J : C(ℝ≥0, S) → ℝ → ℝ := fun ω τ ↦
    ∫ ω', F (r - Real.toNNReal τ) (ω' (Real.toNNReal τ)) ∂P (ω s)
  have hJ_m : Measurable (Function.uncurry J) := (measurable_pathLaw_shifted hP hF_meas).comp
    (((measurable_const.sub (measurable_real_toNNReal.comp measurable_snd)).prodMk
      (measurable_real_toNNReal.comp measurable_snd)).prodMk
      ((ContinuousMap.measurable_eval s).comp measurable_fst))
  have hJ_int : Integrable (Function.uncurry J) ((P x).prod μr) := by
    refine Integrable.mono' (integrable_const (max M 0)) hJ_m.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hJ_m.norm measurable_const)]
    refine Eventually.of_forall fun ω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun τ _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_integral_eval_le hP
      (fun y ↦ (hF_bdd (r - Real.toNNReal τ) tsub_le_self y).trans (le_max_left M 0))
      (Real.toNNReal τ) (ω s)
  have h1 : (∫ ω, (∫ τ in (0 : ℝ)..(r : ℝ), J ω τ) ∂P x) = ∫ τ in (0 : ℝ)..(r : ℝ),
      ∫ ω, F (r - Real.toNNReal τ) (ω (Real.toNNReal τ + s)) ∂P x := by
    simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg r)]
    rw [integral_integral_swap hJ_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ markov_chapman_kolmogorov hP s
      (Real.toNNReal τ) x (hF_meas.comp (measurable_prodMk_left (m := inferInstance)))
      (hF_bdd (r - Real.toNNReal τ) tsub_le_self)
  change (∫ ω, (∫ τ in (0 : ℝ)..(r : ℝ), J ω τ) ∂P x) = _
  rw [h1, show (s : ℝ) = 0 + (s : ℝ) from (zero_add _).symm,
    show ((r + s : ℝ≥0) : ℝ) = (r : ℝ) + (s : ℝ) from NNReal.coe_add r s,
    ← intervalIntegral.integral_comp_add_right
      (fun σ ↦ ∫ ω, F (r + s - Real.toNNReal σ) (ω (Real.toNNReal σ)) ∂P x) (s : ℝ)]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
  rw [uIoc_of_le (NNReal.coe_nonneg r), mem_Ioc] at hτ
  have htoNN : Real.toNNReal (τ + (s : ℝ)) = Real.toNNReal τ + s := by
    rw [Real.toNNReal_add hτ.1.le (NNReal.coe_nonneg s), Real.toNNReal_coe]
  rw [htoNN, add_tsub_add_eq_tsub_right]

private lemma tendsto_apply_lp {α : Type*} {wseq : ℕ → lp (fun _ : α ↦ ℝ) ∞}
    {wlim : lp (fun _ : α ↦ ℝ) ∞} (h : Tendsto wseq atTop (𝓝 wlim)) (p : α) :
    Tendsto (fun k ↦ (wseq k : α → ℝ) p) atTop (𝓝 ((wlim : α → ℝ) p)) := by
  rw [Metric.tendsto_atTop] at h ⊢; intro ε hε; obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun k hk ↦ lt_of_le_of_lt ?_ (hN k hk)⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (wseq k - wlim) p

end Helpers

/-! ### Local Lipschitz, screening, and global well-posedness -/

section LipHelpers

private noncomputable def branchingLipConst (β α : ℝ) (n : Measure ℝ) (M : ℝ) : ℝ :=
  |β| + 2 * |α| * M + max M 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n

private lemma branchingLipConst_nonneg (β α : ℝ) (n : Measure ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ branchingLipConst β α n M :=
  add_nonneg (add_nonneg (abs_nonneg β) (by positivity)) (mul_nonneg
    (zero_le_one.trans (le_max_right M 1))
    (setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ le_min (sq_nonneg y) hy.le))

private lemma branchingLipConst_mono (β α : ℝ) (n : Measure ℝ) {M₁ M₂ : ℝ} (h : M₁ ≤ M₂) :
    branchingLipConst β α n M₁ ≤ branchingLipConst β α n M₂ := by
  have hmin : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n :=
    setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ le_min (sq_nonneg y) hy.le
  unfold branchingLipConst
  have h1 : 2 * |α| * M₁ ≤ 2 * |α| * M₂ :=
    mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (abs_nonneg α))
  have h2 : max M₁ 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n ≤
      max M₂ 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n :=
    mul_le_mul_of_nonneg_right (max_le_max_right 1 h) hmin
  linarith

private lemma abs_branchingMechanism_le (β α : ℝ) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) {M u : ℝ} (hM : 0 ≤ M) (hu : u ∈ Icc 0 M) :
    |branchingMechanism β α n u| ≤ branchingLipConst β α n M * M := by
  have hlip := abs_branchingMechanism_sub_le_of_mem_Icc β α hn hu ⟨le_rfl, hM⟩
  rw [branchingMechanism_zero, sub_zero, sub_zero, abs_of_nonneg hu.1] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left hu.2 (branchingLipConst_nonneg β α n hM))

private lemma screened_reaction_mono (β α : ℝ) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {M Λ u₁ u₂ : ℝ} (hΛ : branchingLipConst β α n M ≤ Λ)
    (hu₁ : u₁ ∈ Icc 0 M) (hu₂ : u₂ ∈ Icc 0 M) (hle : u₁ ≤ u₂) :
    Λ * u₁ - branchingMechanism β α n u₁ ≤ Λ * u₂ - branchingMechanism β α n u₂ := by
  have hlip := abs_branchingMechanism_sub_le_of_mem_Icc β α hn hu₂ hu₁
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
  have h1 : branchingMechanism β α n u₂ - branchingMechanism β α n u₁ ≤
      branchingLipConst β α n M * (u₂ - u₁) := (le_abs_self _).trans hlip
  have h2 := mul_le_mul_of_nonneg_right hΛ (sub_nonneg.mpr hle)
  linarith

end LipHelpers

section WellPosednessAndBounds

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma eq_on_Iic_of_cumulantDuhamelOp {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β α : ℝ) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {v₁ v₂ : ℝ≥0 → S → ℝ} {T : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hv₁_m : Measurable (Function.uncurry v₁)) (hv₂_m : Measurable (Function.uncurry v₂))
    (hv₁_mem : ∀ t ≤ T, ∀ x, v₁ t x ∈ Icc 0 M) (hv₂_mem : ∀ t ≤ T, ∀ x, v₂ t x ∈ Icc 0 M)
    (hv₁_fix : ∀ t ≤ T, ∀ x, v₁ t x = cumulantDuhamelOp P (branchingMechanism β α n) g φ v₁ t x)
    (hv₂_fix : ∀ t ≤ T, ∀ x, v₂ t x = cumulantDuhamelOp P (branchingMechanism β α n) g φ v₂ t x) :
    ∀ t ≤ T, ∀ x : S, v₁ t x = v₂ t x := by
  intro t₀ ht₀ x₀
  let ψ := branchingMechanism β α n; have hψ_m := measurable_branchingMechanism β α hn
  let LM : ℝ := branchingLipConst β α n M; have hLM : 0 ≤ LM := branchingLipConst_nonneg β α n hM
  let μ : ℝ := 3 * LM + 1; have hμ_pos : 0 < μ := by positivity
  let Sset : Set ℝ :=
    Set.range (fun p : Set.Iic T × S ↦ Real.exp (-μ * (p.1.1 : ℝ)) * |v₁ p.1.1 p.2 - v₂ p.1.1 p.2|)
  have hS_ne : Sset.Nonempty := ⟨_, ⟨(⟨t₀, ht₀⟩, x₀), rfl⟩⟩
  have hS_bdd : BddAbove Sset := ⟨2 * M, by
    rintro _ ⟨⟨⟨t, ht⟩, x⟩, rfl⟩
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t]))).trans
      (abs_le.mpr ⟨by linarith [(hv₁_mem t ht x).1, (hv₂_mem t ht x).2],
        by linarith [(hv₁_mem t ht x).2, (hv₂_mem t ht x).1]⟩)⟩
  let D : ℝ := sSup Sset
  have hD_nn : 0 ≤ D := (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)).trans
    (le_csSup hS_bdd ⟨(⟨t₀, ht₀⟩, x₀), rfl⟩)
  have hdiff_D : ∀ r ≤ T, ∀ y : S, |v₁ r y - v₂ r y| ≤ Real.exp (μ * (r : ℝ)) * D := fun r hr y ↦ by
    calc |v₁ r y - v₂ r y|
        = Real.exp (μ * (r : ℝ)) * (Real.exp (-μ * (r : ℝ)) * |v₁ r y - v₂ r y|) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (μ * (r : ℝ)) * D :=
          mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨(⟨r, hr⟩, y), rfl⟩) (Real.exp_nonneg _)
  have hD_contr : D ≤ (2 / 3 : ℝ) * D := by
    refine csSup_le hS_ne ?_; rintro _ ⟨⟨⟨t, ht⟩, x⟩, rfl⟩
    let G : ℝ≥0 → S → ℝ := fun r y ↦ ψ (v₂ r y) - ψ (v₁ r y)
    have hsub := intervalIntegral_exp_sub_pathLaw hP 0 (F₁ := fun r y ↦ ψ (v₂ r y))
      (F₂ := fun r y ↦ ψ (v₁ r y)) (t := t) (hψ_m.comp hv₂_m) (hψ_m.comp hv₁_m)
      (fun r hr y ↦ abs_branchingMechanism_le β α hn hM (hv₂_mem r (hr.trans ht) y))
      (fun r hr y ↦ abs_branchingMechanism_le β α hn hM (hv₁_mem r (hr.trans ht) y)) x
    have hv_diff : v₁ t x - v₂ t x = ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-(0 : ℝ) * s) *
        ∫ ω, G (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x := by
      rw [← hsub]; have h1 := hv₁_fix t ht x; have h2 := hv₂_fix t ht x
      rw [cumulantDuhamelOp_apply] at h1 h2
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hsub ⊢
      dsimp only [ψ] at h1 h2 ⊢; linarith
    dsimp only; rw [hv_diff]
    exact bielecki_integral_bound (G := G) hP le_rfl hμ_pos hLM hD_nn
      (by rw [div_le_div_iff₀ hμ_pos (by norm_num)]; dsimp only [μ]; linarith)
      ((hψ_m.comp hv₂_m).sub (hψ_m.comp hv₁_m)) (B := 2 * (LM * M))
      (fun r hr y ↦ (abs_sub _ _).trans (by
        have := abs_branchingMechanism_le β α hn hM (hv₂_mem r (hr.trans ht) y)
        have := abs_branchingMechanism_le β α hn hM (hv₁_mem r (hr.trans ht) y); linarith))
      (fun r hr y ↦ (abs_branchingMechanism_sub_le_of_mem_Icc β α hn
        (hv₂_mem r (hr.trans ht) y) (hv₁_mem r (hr.trans ht) y)).trans (by
          rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (hdiff_D r (hr.trans ht) y) hLM)) x
  have hD0 : D = 0 := by linarith
  have h0 := hdiff_D t₀ ht₀ x₀; rw [hD0, mul_zero] at h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- **Global uniqueness of mild cumulant solutions**: under a Markov continuous-path law family
$P$ and an admissible branching Lévy measure $n$, any two mild cumulant solutions for
$(P, \mathrm{branchingMechanism}(\beta, \alpha, n), g, \varphi)$ are equal. -/
theorem IsMildCumulantSolution.eq_of_isMildCumulantSolution
    {P : S → Measure C(ℝ≥0, S)} {β α : ℝ} {n : Measure ℝ} {g φ : S → ℝ}
    {v₁ v₂ : ℝ≥0 → S → ℝ}
    (hv₁ : IsMildCumulantSolution P (branchingMechanism β α n) g φ v₁)
    (hv₂ : IsMildCumulantSolution P (branchingMechanism β α n) g φ v₂)
    (hP : IsMarkovPathLawFamily P) (hn : IsBranchingLevyMeasure n) : v₁ = v₂ := by
  ext t x; obtain ⟨M₁, hM₁, hb₁⟩ := hv₁.bdd_on_Iic t; obtain ⟨M₂, _, hb₂⟩ := hv₂.bdd_on_Iic t
  exact eq_on_Iic_of_cumulantDuhamelOp hP β α hn (le_trans hM₁ (le_max_left M₁ M₂))
    hv₁.measurable hv₂.measurable
    (fun r hr y ↦ ⟨hv₁.nonneg r y, (hb₁ r hr y).trans (le_max_left M₁ M₂)⟩)
    (fun r hr y ↦ ⟨hv₂.nonneg r y, (hb₂ r hr y).trans (le_max_right M₁ M₂)⟩)
    (fun r _ y ↦ hv₁.fixed_eq r y) (fun r _ y ↦ hv₂.fixed_eq r y) t le_rfl x

private noncomputable def screenedOp
    (P : S → Measure C(ℝ≥0, S)) (ψ : ℝ → ℝ) (Λ : ℝ)
    (g φ : S → ℝ) (v : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) : ℝ :=
  Real.exp (-Λ * (t : ℝ)) * (∫ ω, g (ω t) ∂P x) +
    ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) *
      ∫ ω, (φ (ω (Real.toNNReal s)) + Λ * v (t - Real.toNNReal s) (ω (Real.toNNReal s)) -
        ψ (v (t - Real.toNNReal s) (ω (Real.toNNReal s)))) ∂P x

/-- Combined source-and-branching interval-integral representation of `cumulantDuhamelOp`. -/
theorem cumulantDuhamelOp_eq_add_sub {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β α : ℝ) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    (g : S → ℝ) {φ : S → ℝ} {Mφ : ℝ} (hφ_m : Measurable φ) (hφ_b : ∀ y, |φ y| ≤ Mφ)
    {u : ℝ≥0 → S → ℝ} {T : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable (Function.uncurry u)) (hu_mem : ∀ τ ≤ T, ∀ y, u τ y ∈ Icc 0 M)
    {r : ℝ≥0} (hr : r ≤ T) (y : S) :
    cumulantDuhamelOp P (branchingMechanism β α n) g φ u r y =
      (∫ ω, g (ω r) ∂P y) + ∫ τ in (0 : ℝ)..(r : ℝ), ∫ ω, (φ (ω (Real.toNNReal τ)) -
        branchingMechanism β α n (u (r - Real.toNNReal τ) (ω (Real.toNNReal τ)))) ∂P y := by
  have hsub := intervalIntegral_exp_sub_pathLaw hP 0 (F₁ := fun _ z ↦ φ z)
    (F₂ := fun τ z ↦ branchingMechanism β α n (u τ z)) (t := r)
    (hφ_m.comp measurable_snd) ((measurable_branchingMechanism β α hn).comp hu_m)
    (fun _ _ z ↦ hφ_b z)
    (fun τ hτ z ↦ abs_branchingMechanism_le β α hn hM (hu_mem τ (hτ.trans hr) z)) y
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hsub
  rw [cumulantDuhamelOp_apply, ← hsub]; ring

/-- Markov-shifted expectation of `cumulantDuhamelOp P (branchingMechanism β α n) g φ u r (ω s)`
under `P x`. -/
theorem integral_cumulantDuhamelOp_eval {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β α : ℝ) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hg_m : Measurable g) (hφ_m : Measurable φ)
    (hg_b : ∀ y, |g y| ≤ Mg) (hφ_b : ∀ y, |φ y| ≤ Mφ)
    {u : ℝ≥0 → S → ℝ} {T : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable (Function.uncurry u)) (hu_mem : ∀ τ ≤ T, ∀ y, u τ y ∈ Icc 0 M)
    (s : ℝ≥0) {r : ℝ≥0} (hr : r ≤ T) (x : S) :
    ∫ ω, cumulantDuhamelOp P (branchingMechanism β α n) g φ u r (ω s) ∂P x =
      (∫ ω, g (ω (r + s)) ∂P x) + ∫ σ in (s : ℝ)..((r + s : ℝ≥0) : ℝ),
        ∫ ω, (φ (ω (Real.toNNReal σ)) -
          branchingMechanism β α n (u (r + s - Real.toNNReal σ) (ω (Real.toNNReal σ)))) ∂P x := by
  let F : ℝ≥0 → S → ℝ := fun τ z ↦ φ z - branchingMechanism β α n (u τ z)
  have hF_m : Measurable (Function.uncurry F) :=
    (hφ_m.comp measurable_snd).sub ((measurable_branchingMechanism β α hn).comp hu_m)
  have hF_b : ∀ τ ≤ r, ∀ z, |F τ z| ≤ max Mφ 0 + branchingLipConst β α n M * M := fun τ hτ z ↦
    (abs_sub _ _).trans (add_le_add ((hφ_b z).trans (le_max_left Mφ 0))
      (abs_branchingMechanism_le β α hn hM (hu_mem τ (hτ.trans hr) z)))
  have hfun : (fun ω : C(ℝ≥0, S) ↦ cumulantDuhamelOp P (branchingMechanism β α n) g φ u r (ω s)) =
      fun ω ↦ (∫ ω', g (ω' r) ∂P (ω s)) + ∫ τ in (0 : ℝ)..(r : ℝ),
        ∫ ω', F (r - Real.toNNReal τ) (ω' (Real.toNNReal τ)) ∂P (ω s) := by
    ext ω; exact cumulantDuhamelOp_eq_add_sub hP β α hn g hφ_m hφ_b hM hu_m hu_mem hr (ω s)
  have hmF : Measurable (fun y : S ↦ ∫ τ in (0 : ℝ)..(r : ℝ),
      ∫ ω', F (r - Real.toNNReal τ) (ω' (Real.toNNReal τ)) ∂P y) := by
    have h0 := (measurable_exp_duhamel hP 0 hF_m).comp
      (show Measurable (fun y : S ↦ (r, y)) from measurable_const.prodMk measurable_id)
    simpa only [Function.comp_def, neg_zero, zero_mul, Real.exp_zero, one_mul] using h0
  have hint_add : (∫ ω, ((∫ ω', g (ω' r) ∂P (ω s)) + ∫ τ in (0 : ℝ)..(r : ℝ),
        ∫ ω', F (r - Real.toNNReal τ) (ω' (Real.toNNReal τ)) ∂P (ω s)) ∂P x) =
      (∫ ω, (∫ ω', g (ω' r) ∂P (ω s)) ∂P x) +
        ∫ ω, (∫ τ in (0 : ℝ)..(r : ℝ),
          ∫ ω', F (r - Real.toNNReal τ) (ω' (Real.toNNReal τ)) ∂P (ω s)) ∂P x :=
    integral_add
      (integrable_eval (f := fun y : S ↦ ∫ ω', g (ω' r) ∂P y) hP
        ((measurable_pathLaw_single hP hg_m).comp (measurable_prodMk_left (m := inferInstance)))
        (fun y ↦ abs_integral_eval_le hP hg_b r y) s x)
      (integrable_eval (f := (fun y : S ↦ ∫ τ in (0 : ℝ)..(r : ℝ),
        ∫ ω', F (r - Real.toNNReal τ) (ω' (Real.toNNReal τ)) ∂P y)) hP hmF
        (fun y ↦ abs_interval_pathLaw_le hP hF_b y) s x)
  rw [hfun, hint_add, markov_chapman_kolmogorov hP s r x hg_m hg_b,
    markov_shift_intervalIntegral hP s r x hF_m hF_b]

private lemma fixed_duhamel_of_fixed_screened {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β α : ℝ) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {Λ : ℝ} (hΛ : 0 < Λ) {g φ : S → ℝ} {Mg Mφ : ℝ} (hg_m : Measurable g) (hφ_m : Measurable φ)
    (hg_b : ∀ x, |g x| ≤ Mg) (hφ_b : ∀ x, |φ x| ≤ Mφ)
    {v : ℝ≥0 → S → ℝ} {T : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hv_m : Measurable (Function.uncurry v)) (hv_mem : ∀ t ≤ T, ∀ x, v t x ∈ Icc 0 M)
    (hv_scr : ∀ t ≤ T, ∀ x, v t x = screenedOp P (branchingMechanism β α n) Λ g φ v t x) :
    ∀ t ≤ T, ∀ x : S, v t x = cumulantDuhamelOp P (branchingMechanism β α n) g φ v t x := by
  intro t₀ ht₀ x₀
  let ψ := branchingMechanism β α n; have hψ_m := measurable_branchingMechanism β α hn
  let F : ℝ≥0 → S → ℝ := fun r y ↦ φ y - ψ (v r y)
  have hF_m : Measurable (Function.uncurry F) := (hφ_m.comp measurable_snd).sub (hψ_m.comp hv_m)
  let Bψ : ℝ := branchingLipConst β α n M * M; let BF : ℝ := max Mφ 0 + Bψ
  have hBF_nn : 0 ≤ BF := add_nonneg (le_max_right Mφ 0)
    (mul_nonneg (branchingLipConst_nonneg β α n hM) hM)
  have hF_b : ∀ r ≤ T, ∀ y, |F r y| ≤ BF := fun r hr y ↦
    (abs_sub _ _).trans (add_le_add ((hφ_b y).trans (le_max_left Mφ 0))
      (abs_branchingMechanism_le β α hn hM (hv_mem r hr y)))
  let w := cumulantDuhamelOp P ψ g φ v
  have hw_m := measurable_cumulantDuhamelOp hP hψ_m hg_m hφ_m hv_m
  let Bw : ℝ := max Mg 0 + BF * (T : ℝ); have hBw_nn : 0 ≤ Bw := by positivity
  have hw_b : ∀ r ≤ T, ∀ y, |w r y| ≤ Bw := fun r hr y ↦ by
    rw [show w r y = _ from cumulantDuhamelOp_eq_add_sub hP β α hn g hφ_m hφ_b hM hv_m hv_mem hr y]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_integral_eval_le hP (fun z ↦ (hg_b z).trans (le_max_left Mg 0)) r y)
      ((abs_interval_pathLaw_le hP (F := F) (fun τ hτ z ↦ hF_b τ (hτ.trans hr) z) y).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr) hBF_nn)))
  let δ : ℝ≥0 → S → ℝ := fun r y ↦ w r y - v r y
  have hδ_m : Measurable (Function.uncurry δ) := hw_m.sub hv_m
  have hδ_b : ∀ r ≤ T, ∀ y, |δ r y| ≤ Bw + M := fun r hr y ↦
    (abs_sub _ _).trans (add_le_add (hw_b r hr y)
      (abs_le.mpr ⟨by linarith [(hv_mem r hr y).1], (hv_mem r hr y).2⟩))
  let Sset : Set ℝ := Set.range (fun p : Set.Iic T × S ↦ |δ p.1.1 p.2|)
  have hS_ne : Sset.Nonempty := ⟨_, ⟨(⟨t₀, ht₀⟩, x₀), rfl⟩⟩
  have hS_bdd : BddAbove Sset := ⟨Bw + M, by rintro _ ⟨⟨⟨r, hr⟩, y⟩, rfl⟩; exact hδ_b r hr y⟩
  let D : ℝ := sSup Sset
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans (le_csSup hS_bdd ⟨(⟨t₀, ht₀⟩, x₀), rfl⟩)
  have hδ_D : ∀ r ≤ T, ∀ y, |δ r y| ≤ D := fun r hr y ↦ le_csSup hS_bdd ⟨(⟨r, hr⟩, y), rfl⟩
  have hD_le : D ≤ (1 - Real.exp (-Λ * (T : ℝ))) * D := by
    refine csSup_le hS_ne ?_; rintro _ ⟨⟨⟨t, ht⟩, x⟩, rfl⟩
    let q : ℝ → ℝ := fun σ ↦ ∫ ω, F (t - Real.toNNReal σ) (ω (Real.toNNReal σ)) ∂P x
    have hq_m : Measurable q := (measurable_pathLaw_shifted hP hF_m).comp
      (((measurable_const.sub measurable_real_toNNReal).prodMk measurable_real_toNNReal).prodMk
        measurable_const)
    have hcongr : ∀ s ∈ uIoc (0 : ℝ) (t : ℝ),
        Λ * Real.exp (-Λ * s) * (∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) =
          (Λ * Real.exp (-Λ * s) * ∫ ω, g (ω t) ∂P x) +
            (Λ * Real.exp (-Λ * s) * ∫ σ in s..(t : ℝ), q σ) := fun s hs ↦ by
      rw [uIoc_of_le (NNReal.coe_nonneg t), mem_Ioc] at hs
      have hev := integral_cumulantDuhamelOp_eval hP β α hn hg_m hφ_m hg_b hφ_b hM hv_m hv_mem
        (Real.toNNReal s) (r := t - Real.toNNReal s) (tsub_le_self.trans ht) x
      simp only [tsub_add_cancel_of_le (Real.toNNReal_le_iff_le_coe.mpr hs.2),
        Real.coe_toNNReal s hs.1.le] at hev
      rw [show ∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x = _ from hev, mul_add]
    have hi_Λw := intervalIntegrable_exp_pathLaw hP Λ Λ hw_m (fun r hr y ↦ hw_b r (hr.trans ht) y) x
    have hi_g_s : IntervalIntegrable
        (fun s : ℝ ↦ Λ * Real.exp (-Λ * s) * ∫ ω, g (ω t) ∂P x) volume 0 (t : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)
    have hi_qexp : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-Λ * s) * q s) volume 0 (t : ℝ) := by
      simpa only [one_mul] using intervalIntegrable_exp_pathLaw hP 1 Λ hF_m
        (fun r hr y ↦ hF_b r (hr.trans ht) y) x
    have hi_q1 : IntervalIntegrable q volume 0 (t : ℝ) := by
      simpa using intervalIntegrable_exp_pathLaw hP 1 0 hF_m (fun r hr y ↦ hF_b r (hr.trans ht) y) x
    have hΛw_id : (∫ s in (0 : ℝ)..(t : ℝ), Λ * Real.exp (-Λ * s) *
          ∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) =
        (1 - Real.exp (-Λ * (t : ℝ))) * (∫ ω, g (ω t) ∂P x) +
          (∫ s in (0 : ℝ)..(t : ℝ), q s) - ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) * q s := by
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
        intervalIntegral.integral_add hi_g_s
          (((hi_Λw.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono hcongr)).sub hi_g_s).congr_ae
            (Eventually.of_forall fun _ ↦ add_sub_cancel_left _ _)),
        intervalIntegral.integral_mul_const, integral_mul_exp_neg,
        triangle_intervalIntegral_exp Λ (NNReal.coe_nonneg t) hq_m
          (fun σ _ ↦ abs_integral_eval_le hP (hF_b _ (tsub_le_self.trans ht)) (Real.toNNReal σ) x),
        show (fun s : ℝ ↦ (1 - Real.exp (-Λ * s)) * q s) = fun s ↦ q s - Real.exp (-Λ * s) * q s
          from by ext s; ring, intervalIntegral.integral_sub hi_q1 hi_qexp, add_sub_assoc]
    have hscr_v := hv_scr t ht x; dsimp only [screenedOp] at hscr_v
    have hscr_split : (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) *
          ∫ ω, (φ (ω (Real.toNNReal s)) + Λ * v (t - Real.toNNReal s) (ω (Real.toNNReal s)) -
            ψ (v (t - Real.toNNReal s) (ω (Real.toNNReal s)))) ∂P x) =
        (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) * q s) +
          ∫ s in (0 : ℝ)..(t : ℝ), Λ * Real.exp (-Λ * s) *
            ∫ ω, v (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x := by
      have hi_Λv := intervalIntegrable_exp_pathLaw hP Λ Λ hv_m
        (fun r hr y ↦ abs_le.mpr ⟨by linarith [(hv_mem r (hr.trans ht) y).1],
          (hv_mem r (hr.trans ht) y).2⟩) x
      rw [← intervalIntegral.integral_add hi_qexp hi_Λv]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
      let r' := t - Real.toNNReal s
      have h1 := integrable_eval (f := F r') hP
        (hF_m.comp (measurable_prodMk_left (m := inferInstance)))
        (hF_b r' (tsub_le_self.trans ht)) (Real.toNNReal s) x
      have h2 := (integrable_eval (f := v r') hP
        (hv_m.comp (measurable_prodMk_left (m := inferInstance)))
        (fun y ↦ abs_le.mpr ⟨by linarith [(hv_mem r' (tsub_le_self.trans ht) y).1],
          (hv_mem r' (tsub_le_self.trans ht) y).2⟩) (Real.toNNReal s) x).const_mul Λ
      have hlin : (∫ ω, F r' (ω (Real.toNNReal s)) ∂P x) +
          Λ * (∫ ω, v r' (ω (Real.toNNReal s)) ∂P x) =
          ∫ ω, (φ (ω (Real.toNNReal s)) + Λ * v r' (ω (Real.toNNReal s)) -
            ψ (v r' (ω (Real.toNNReal s)))) ∂P x := by
        rw [← integral_const_mul, ← integral_add h1 h2]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only [F]; ring)
      change _ = Real.exp (-Λ * s) * (∫ ω, F r' (ω (Real.toNNReal s)) ∂P x) +
          Λ * Real.exp (-Λ * s) * (∫ ω, v r' (ω (Real.toNNReal s)) ∂P x)
      rw [← hlin]; ring
    have hw_t := cumulantDuhamelOp_eq_add_sub hP β α hn g hφ_m hφ_b hM hv_m hv_mem ht x
    have hδ_eq : δ t x = ∫ s in (0 : ℝ)..(t : ℝ), Λ * Real.exp (-Λ * s) *
        ∫ ω, δ (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x := by
      have hsub := intervalIntegral_exp_sub_pathLaw hP Λ (F₁ := fun r y ↦ Λ * w r y)
        (F₂ := fun r y ↦ Λ * v r y) (t := t) (measurable_const.mul hw_m) (measurable_const.mul hv_m)
        (fun r hr y ↦ by rw [abs_mul, abs_of_pos hΛ]
                         exact mul_le_mul_of_nonneg_left (hw_b r (hr.trans ht) y) hΛ.le)
        (fun r hr y ↦ by rw [abs_mul, abs_of_pos hΛ, abs_of_nonneg (hv_mem r (hr.trans ht) y).1]
                         exact mul_le_mul_of_nonneg_left (hv_mem r (hr.trans ht) y).2 hΛ.le) x
      have hrewrite : (∫ s in (0 : ℝ)..(t : ℝ), Λ * Real.exp (-Λ * s) *
            ∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) -
          (∫ s in (0 : ℝ)..(t : ℝ), Λ * Real.exp (-Λ * s) *
            ∫ ω, v (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) =
          ∫ s in (0 : ℝ)..(t : ℝ), Λ * Real.exp (-Λ * s) *
            ∫ ω, δ (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x := by
        have h1 : ∀ f : ℝ≥0 → S → ℝ, (fun s : ℝ ↦ Λ * Real.exp (-Λ * s) *
            ∫ ω, f (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) =
            fun s ↦ Real.exp (-Λ * s) *
              ∫ ω, Λ * f (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x := fun f ↦ by
          ext s; rw [integral_const_mul]; ring
        rw [h1 w, h1 v, hsub, h1 δ]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
        congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only [δ]; ring)
      dsimp only [δ, w, q, F, ψ] at hΛw_id hscr_v hscr_split hw_t hrewrite ⊢; linarith
    have hi_δ := intervalIntegrable_exp_pathLaw hP Λ Λ hδ_m (fun r hr y ↦ hδ_b r (hr.trans ht) y) x
    dsimp only; rw [hδ_eq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_nonneg t)).trans ?_
    refine (intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) hi_δ.norm
      ((show Continuous (fun s : ℝ ↦ Real.exp (-Λ * s) * (Λ * D)) by fun_prop).intervalIntegrable
        0 (t : ℝ)) fun s _ ↦ ?_).trans ?_
    · calc ‖Λ * Real.exp (-Λ * s) *
          ∫ ω, δ (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x‖
        _ = Real.exp (-Λ * s) *
            (Λ * |∫ ω, δ (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x|) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hΛ, abs_of_pos (Real.exp_pos _)]; ring
        _ ≤ Real.exp (-Λ * s) * (Λ * D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (abs_integral_eval_le hP (hδ_D _ (tsub_le_self.trans ht)) (Real.toNNReal s) x) hΛ.le)
            (Real.exp_nonneg _)
    · have hcomm : (fun s : ℝ ↦ Real.exp (-Λ * s) * (Λ * D)) =
          fun s ↦ (Λ * Real.exp (-Λ * s)) * D := funext fun s ↦ by ring
      rw [hcomm, intervalIntegral.integral_mul_const, integral_mul_exp_neg]
      exact mul_le_mul_of_nonneg_right (by
        linarith [Real.exp_le_exp.mpr (show -Λ * (T : ℝ) ≤ -Λ * (t : ℝ) by
          nlinarith [NNReal.coe_le_coe.mpr ht])]) hD_nn
  have hexp_pos : 0 < Real.exp (-Λ * (T : ℝ)) := Real.exp_pos _
  have hD0 : D = 0 := by nlinarith
  have h0 := hδ_D t₀ ht₀ x₀; rw [hD0] at h0
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h0)).symm

private noncomputable def picardIter
    (P : S → Measure C(ℝ≥0, S)) (ψ : ℝ → ℝ) (Λ : ℝ)
    (T : ℝ≥0) (g φ : S → ℝ) : ℕ → ℝ≥0 → S → ℝ :=
  fun k ↦ match k with
  | 0 => fun _ _ ↦ 0
  | k + 1 => fun t x ↦ if t ≤ T then screenedOp P ψ Λ g φ (picardIter P ψ Λ T g φ k) t x else 0

private lemma exists_horizon_solution_and_picard {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_m : Measurable g) (hφ_m : Measurable φ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_b : ∀ x, g x ≤ Mg)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_b : ∀ x, φ x ≤ Mφ)
    (T : ℝ≥0) {Λ : ℝ} (hΛ_pos : 0 < Λ)
    (hΛ_lip : branchingLipConst β α n ((Mg + Mφ * (T : ℝ)) * Real.exp (max β 0 * (T : ℝ))) ≤ Λ) :
    ∃ vT : ℝ≥0 → S → ℝ, Measurable (Function.uncurry vT) ∧
      (∀ t ≤ T, ∀ x, 0 ≤ vT t x ∧ vT t x ≤ (Mg + Mφ * (t : ℝ)) * Real.exp (max β 0 * (t : ℝ))) ∧
      (∀ t ≤ T, ∀ x, vT t x = cumulantDuhamelOp P (branchingMechanism β α n) g φ vT t x) ∧
      (∀ k : ℕ, Measurable (Function.uncurry (picardIter P (branchingMechanism β α n) Λ T g φ k))) ∧
      (∀ k : ℕ, ∀ t ≤ T, ∀ x, 0 ≤ picardIter P (branchingMechanism β α n) Λ T g φ k t x ∧
        picardIter P (branchingMechanism β α n) Λ T g φ k t x ≤
          (Mg + Mφ * (t : ℝ)) * Real.exp (max β 0 * (t : ℝ))) ∧
      ∀ t ≤ T, ∀ x, Tendsto
        (fun k ↦ picardIter P (branchingMechanism β α n) Λ T g φ k t x) atTop (𝓝 (vT t x)) := by
  classical
  let ψ := branchingMechanism β α n; have hψ_m := measurable_branchingMechanism β α hn
  let βpos : ℝ := max β 0; have hβpos : 0 ≤ βpos := le_max_right β 0
  let B : ℝ≥0 → ℝ := fun t ↦ (Mg + Mφ * (t : ℝ)) * Real.exp (βpos * (t : ℝ))
  have hB_nn : ∀ t, 0 ≤ B t := fun t ↦ by positivity
  have hB_mono : ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ t₂ → B t₁ ≤ B t₂ := fun hle ↦
    mul_le_mul (by nlinarith [NNReal.coe_le_coe.mpr hle])
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hle) hβpos))
      (Real.exp_nonneg _) (by positivity)
  let MT : ℝ := B T; have hMT : 0 ≤ MT := hB_nn T
  let LT : ℝ := branchingLipConst β α n MT; have hLT : 0 ≤ LT := branchingLipConst_nonneg β α n hMT
  let μ : ℝ := 3 * (Λ + LT) + 1; have hμ_pos : 0 < μ := by positivity
  have hg_abs : ∀ y, |g y| ≤ Mg := fun y ↦ abs_le.mpr ⟨by linarith [hg_nn y], hg_b y⟩
  have hφ_abs : ∀ y, |φ y| ≤ Mφ := fun y ↦ abs_le.mpr ⟨by linarith [hφ_nn y], hφ_b y⟩
  let env : ℝ≥0 → ℝ := fun t ↦ if t ≤ T then Real.exp (-μ * (t : ℝ)) * B t else 0
  have henv_nn : ∀ t, 0 ≤ env t := fun t ↦ by dsimp only [env]; split_ifs <;> positivity
  have henv_le : ∀ t, env t ≤ MT := fun t ↦ by
    dsimp only [env]; split_ifs with ht
    · exact (mul_le_of_le_one_left (hB_nn t)
        (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t]))).trans (hB_mono ht)
    · exact hMT
  let E := lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞
  let Cset : Set E := {w : E | Measurable (fun p : ℝ≥0 × S ↦ (w : ℝ≥0 × S → ℝ) p) ∧
    ∀ p : ℝ≥0 × S, 0 ≤ (w : ℝ≥0 × S → ℝ) p ∧ (w : ℝ≥0 × S → ℝ) p ≤ env p.1}
  let unw (w : E) (t : ℝ≥0) (x : S) : ℝ := Real.exp (μ * (t : ℝ)) * (w : ℝ≥0 × S → ℝ) (t, x)
  have hunw_m {w : E} (hw : w ∈ Cset) : Measurable (Function.uncurry (unw w)) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))).mul hw.1
  have hunw_b {w : E} (hw : w ∈ Cset) {t : ℝ≥0} (ht : t ≤ T) (x : S) :
      0 ≤ unw w t x ∧ unw w t x ≤ B t := by
    rcases hw.2 (t, x) with ⟨h0, h1⟩; simp only [env, ht, ↓reduceIte] at h1
    refine ⟨mul_nonneg (Real.exp_nonneg _) h0,
      (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans_eq (by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul])⟩
  have hscr_b {u : ℝ≥0 → S → ℝ} (hu_m : Measurable (Function.uncurry u))
      (hu_B : ∀ r ≤ T, ∀ y, 0 ≤ u r y ∧ u r y ≤ B r) {t : ℝ≥0} (ht : t ≤ T) (x : S) :
      0 ≤ screenedOp P ψ Λ g φ u t x ∧ screenedOp P ψ Λ g φ u t x ≤ B t := by
    have := hP.isProbabilityMeasure x
    have ht1_le : Real.exp (-Λ * (t : ℝ)) * ∫ ω, g (ω t) ∂P x ≤ Real.exp (-Λ * (t : ℝ)) * Mg := by
      have hle := integral_mono (integrable_eval hP hg_m hg_abs t x)
        (integrable_const Mg) fun ω ↦ hg_b (ω t)
      rw [integral_const, probReal_univ, one_smul] at hle
      exact mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    let H : ℝ≥0 → S → ℝ := fun r y ↦ φ y + Λ * u r y - ψ (u r y)
    have hH_m : Measurable (Function.uncurry H) :=
      ((hφ_m.comp measurable_snd).add (measurable_const.mul hu_m)).sub (hψ_m.comp hu_m)
    have hH_b : ∀ r ≤ T, ∀ y, 0 ≤ H r y ∧ H r y ≤ Mφ + (Λ + βpos) * B r := fun r hr y ↦ by
      rcases hu_B r hr y with ⟨hu0, huB⟩
      have hnn := screened_reaction_mono β α hn hΛ_lip
        ⟨le_rfl, hMT⟩ ⟨hu0, huB.trans (hB_mono hr)⟩ hu0
      rw [mul_zero, branchingMechanism_zero, sub_zero] at hnn
      have hlow := neg_mul_le_branchingMechanism β hα hn hu0
      have hb := mul_le_mul_of_nonneg_right (le_max_left β 0) hu0
      have hB_le := mul_le_mul_of_nonneg_left huB (show 0 ≤ Λ + βpos by positivity)
      dsimp only [H]; exact ⟨by linarith [hφ_nn y], by linarith [hφ_b y]⟩
    have hH_abs : ∀ r ≤ t, ∀ y, |H r y| ≤ Mφ + (Λ + βpos) * MT := fun r hr y ↦ by
      rcases hH_b r (hr.trans ht) y with ⟨h0, h1⟩; rw [abs_of_nonneg h0]
      linarith [mul_le_mul_of_nonneg_left (hB_mono (hr.trans ht)) (show 0 ≤ Λ + βpos by positivity)]
    have hi_H : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-Λ * s) *
        ∫ ω, H (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) volume 0 (t : ℝ) := by
      simpa only [one_mul] using intervalIntegrable_exp_pathLaw hP 1 Λ hH_m hH_abs x
    have ht2_le : (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) *
          ∫ ω, H (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) ≤
        B t - Mg * Real.exp (-Λ * (t : ℝ)) := by
      rw [← integral_envelope_deriv Λ βpos Mg Mφ (t : ℝ)]
      refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) hi_H
        (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)) fun s ⟨hs0, hst⟩ ↦ ?_
      let r' := t - Real.toNNReal s
      have hcoe : (r' : ℝ) = (t : ℝ) - s := by
        dsimp only [r']; rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hst),
          Real.coe_toNNReal s hs0]
      have hint_le : (∫ ω, H r' (ω (Real.toNNReal s)) ∂P x) ≤ Mφ + (Λ + βpos) * B r' := by
        have hle := integral_mono (integrable_eval (f := H r') hP
          (hH_m.comp (measurable_prodMk_left (m := inferInstance)))
          (hH_abs r' tsub_le_self) (Real.toNNReal s) x)
          (integrable_const (Mφ + (Λ + βpos) * B r'))
          fun ω ↦ (hH_b r' (tsub_le_self.trans ht) (ω (Real.toNNReal s))).2
        rwa [integral_const, probReal_univ, one_smul] at hle
      have hexp1 : 1 ≤ Real.exp (βpos * ((t : ℝ) - s)) :=
        Real.one_le_exp (mul_nonneg hβpos (sub_nonneg.mpr hst))
      have hBr' : B r' = (Mg + Mφ * ((t : ℝ) - s)) * Real.exp (βpos * ((t : ℝ) - s)) := by
        dsimp only [B]; rw [hcoe]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _); rw [hBr'] at hint_le; nlinarith
    dsimp only [screenedOp, H] at ht2_le ⊢
    exact ⟨add_nonneg (mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun ω ↦ hg_nn (ω t)))
      (intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun s _ ↦
        mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun ω ↦
          (hH_b _ (tsub_le_self.trans ht) (ω (Real.toNNReal s))).1)), by linarith⟩
  have h0_mem : (0 : E) ∈ Cset := ⟨measurable_const, fun p ↦ ⟨le_rfl, henv_nn p.1⟩⟩
  have hC_closed : IsClosed Cset := IsSeqClosed.isClosed fun wseq wlim hw_m hw_t ↦
    ⟨measurable_of_tendsto_metrizable (fun k ↦ (hw_m k).1)
        (tendsto_pi_nhds.mpr (tendsto_apply_lp hw_t)),
      fun p ↦ ⟨ge_of_tendsto (tendsto_apply_lp hw_t p)
        (Eventually.of_forall fun k ↦ ((hw_m k).2 p).1),
        le_of_tendsto (tendsto_apply_lp hw_t p)
        (Eventually.of_forall fun k ↦ ((hw_m k).2 p).2)⟩⟩
  have hΦ_lp {w : E} (hw : w ∈ Cset) : Memℓp (fun p : ℝ≥0 × S ↦
      if p.1 ≤ T then Real.exp (-μ * (p.1 : ℝ)) * screenedOp P ψ Λ g φ (unw w) p.1 p.2
      else 0) ∞ := by
    refine memℓp_infty ⟨MT, ?_⟩; rintro _ ⟨⟨t, x⟩, rfl⟩; dsimp only; split_ifs with ht
    · rcases hscr_b (hunw_m hw) (fun r hr y ↦ hunw_b hw hr y) ht x with ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) h0)]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans
        (by simpa only [env, ht, ↓reduceIte] using henv_le t)
    · rw [norm_zero]; exact hMT
  let ΦB (w : E) : E := if hw : w ∈ Cset then
    ⟨fun p ↦ if p.1 ≤ T then Real.exp (-μ * (p.1 : ℝ)) *
      screenedOp P ψ Λ g φ (unw w) p.1 p.2 else 0, hΦ_lp hw⟩ else 0
  have hMaps : MapsTo ΦB Cset Cset := fun w hw ↦ by
    have hΦ_eq : (ΦB w : ℝ≥0 × S → ℝ) = fun p ↦ if p.1 ≤ T then
        Real.exp (-μ * (p.1 : ℝ)) * screenedOp P ψ Λ g φ (unw w) p.1 p.2 else 0 := by simp [ΦB, hw]
    rw [mem_ofPred_eq, hΦ_eq]
    have hm_exp : Measurable (fun p : ℝ≥0 × S ↦ Real.exp (-μ * (p.1 : ℝ))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))
    have hm_op : Measurable (Function.uncurry (screenedOp P ψ Λ g φ (unw w))) :=
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
        (measurable_pathLaw_single hP hg_m)).add (measurable_exp_duhamel hP Λ
          (F := fun r y ↦ φ y + Λ * unw w r y - ψ (unw w r y))
          (((hφ_m.comp measurable_snd).add (measurable_const.mul (hunw_m hw))).sub
            (hψ_m.comp (hunw_m hw))))
    refine ⟨Measurable.ite ((measurableSet_Iic (a := T)).preimage measurable_fst)
      (hm_exp.mul hm_op) measurable_const, fun ⟨t, x⟩ ↦ ?_⟩
    dsimp only [env]; split_ifs with ht
    · rcases hscr_b (hunw_m hw) (fun r hr y ↦ hunw_b hw hr y) ht x with ⟨h0, h1⟩
      exact ⟨mul_nonneg (Real.exp_nonneg _) h0, mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)⟩
    · exact ⟨le_rfl, le_rfl⟩
  have hContract : ContractingWith (2 / 3 : ℝ≥0) (hMaps.restrict ΦB Cset Cset) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm]
    let D : ℝ := ‖w₁.1 - w₂.1‖
    refine lp.norm_le_of_forall_le (by positivity) fun ⟨t, x⟩ ↦ ?_
    have happly : (ΦB w₁.1 - ΦB w₂.1 : E) (t, x) = if t ≤ T then Real.exp (-μ * (t : ℝ)) *
        (screenedOp P ψ Λ g φ (unw w₁.1) t x - screenedOp P ψ Λ g φ (unw w₂.1) t x) else 0 := by
      rw [lp.coeFn_sub, Pi.sub_apply]; simp only [ΦB, w₁.2, w₂.2, ↓reduceDIte]; split_ifs <;> ring
    rw [happly]; split_ifs with ht
    · let u₁ := unw w₁.1; let u₂ := unw w₂.1
      let H1 : ℝ≥0 → S → ℝ := fun r y ↦ φ y + Λ * u₁ r y - ψ (u₁ r y)
      let H2 : ℝ≥0 → S → ℝ := fun r y ↦ φ y + Λ * u₂ r y - ψ (u₂ r y)
      have hH1_m : Measurable (Function.uncurry H1) :=
        ((hφ_m.comp measurable_snd).add (measurable_const.mul (hunw_m w₁.2))).sub
          (hψ_m.comp (hunw_m w₁.2))
      have hH2_m : Measurable (Function.uncurry H2) :=
        ((hφ_m.comp measurable_snd).add (measurable_const.mul (hunw_m w₂.2))).sub
          (hψ_m.comp (hunw_m w₂.2))
      have hH_bd : ∀ (w : E) (hw : w ∈ Cset) (r : ℝ≥0), r ≤ t → ∀ y,
          |φ y + Λ * unw w r y - ψ (unw w r y)| ≤ Mφ + Λ * MT + LT * MT := fun w hw r hr y ↦ by
        have hm : unw w r y ∈ Icc 0 MT :=
          ⟨(hunw_b hw (hr.trans ht) y).1,
            (hunw_b hw (hr.trans ht) y).2.trans (hB_mono (hr.trans ht))⟩
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hφ_abs y)
          (by rw [abs_mul, abs_of_pos hΛ_pos, abs_of_nonneg hm.1]
              exact mul_le_mul_of_nonneg_left hm.2 hΛ_pos.le)))
          (abs_branchingMechanism_le β α hn hMT hm))
      have hsub := intervalIntegral_exp_sub_pathLaw hP Λ (F₁ := H1) (F₂ := H2) (t := t)
        hH1_m hH2_m (hH_bd w₁.1 w₁.2) (hH_bd w₂.1 w₂.2) x
      have hdiff_scr : screenedOp P ψ Λ g φ u₁ t x - screenedOp P ψ Λ g φ u₂ t x =
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Λ * s) *
            ∫ ω, (H1 (t - Real.toNNReal s) (ω (Real.toNNReal s)) -
              H2 (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x := by
        dsimp only [screenedOp]; rw [add_sub_add_left_eq_sub]; exact hsub
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hdiff_scr]
      have hbd := bielecki_integral_bound (C := Λ + LT) (D := D) (G := fun r y ↦ H1 r y - H2 r y)
        hP hΛ_pos.le hμ_pos (by positivity) (norm_nonneg _)
        (by rw [div_le_div_iff₀ hμ_pos (by norm_num)]; dsimp only [μ]; linarith)
        (hH1_m.sub hH2_m) (B := 2 * (Mφ + Λ * MT + LT * MT))
        (fun r hr y ↦ (abs_sub _ _).trans (by
          have := hH_bd w₁.1 w₁.2 r hr y; have := hH_bd w₂.1 w₂.2 r hr y; linarith))
        (fun r hr y ↦ by
          have hu_d : |u₁ r y - u₂ r y| ≤ Real.exp (μ * (r : ℝ)) * D := by
            dsimp only [u₁, u₂, unw]; rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left
              (lp.norm_apply_le_norm ENNReal.top_ne_zero (w₁.1 - w₂.1) (r, y)) (Real.exp_nonneg _)
          have hψ_d := abs_branchingMechanism_sub_le_of_mem_Icc β α hn
            ⟨(hunw_b w₁.2 (hr.trans ht) y).1, (hunw_b w₁.2 (hr.trans ht) y).2.trans
              (hB_mono (hr.trans ht))⟩
            ⟨(hunw_b w₂.2 (hr.trans ht) y).1, (hunw_b w₂.2 (hr.trans ht) y).2.trans
              (hB_mono (hr.trans ht))⟩
          rw [show H1 r y - H2 r y = Λ * (u₁ r y - u₂ r y) - (ψ (u₁ r y) - ψ (u₂ r y)) by
            dsimp only [H1, H2]; ring]
          have habs := abs_sub (Λ * (u₁ r y - u₂ r y)) (ψ (u₁ r y) - ψ (u₂ r y))
          rw [abs_mul, abs_of_pos hΛ_pos] at habs
          have hsum : Λ * |u₁ r y - u₂ r y| + |ψ (u₁ r y) - ψ (u₂ r y)| ≤
              (Λ + LT) * |u₁ r y - u₂ r y| := by
            calc Λ * |u₁ r y - u₂ r y| + |ψ (u₁ r y) - ψ (u₂ r y)|
              _ ≤ Λ * |u₁ r y - u₂ r y| + LT * |u₁ r y - u₂ r y| :=
                  add_le_add le_rfl (by dsimp only [ψ, LT, MT] at hψ_d ⊢; exact hψ_d)
              _ = (Λ + LT) * |u₁ r y - u₂ r y| := by ring
          exact (habs.trans hsum).trans (mul_le_mul_of_nonneg_left hu_d (by positivity))) x
      simpa only [NNReal.coe_div, NNReal.coe_ofNat] using hbd
    · rw [norm_zero]; positivity
  obtain ⟨wStar, hwStar_mem, hwStar_fix, hwStar_tend, -⟩ :=
    hContract.exists_fixedPoint' hC_closed.isComplete hMaps h0_mem (edist_ne_top (0 : E) (ΦB 0))
  have hiter_mem : ∀ k : ℕ, ΦB^[k] 0 ∈ Cset := fun k ↦ by
    induction k with
    | zero => exact h0_mem
    | succ k ih => rw [Function.iterate_succ_apply']; exact hMaps ih
  have hiter_unw : ∀ k : ℕ, unw (ΦB^[k] 0) = picardIter P ψ Λ T g φ k := fun k ↦ by
    induction k with
    | zero => ext t x; simp [unw, picardIter]
    | succ k ih =>
      ext t x; rw [Function.iterate_succ_apply']; have hkm := hiter_mem k
      dsimp only [unw, picardIter]; simp only [ΦB, hkm, ↓reduceDIte]; split_ifs with ht
      · rw [← ih, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      · rw [mul_zero]
  have hv_scr : ∀ t ≤ T, ∀ x, unw wStar t x = screenedOp P ψ Λ g φ (unw wStar) t x :=
    fun t ht x ↦ by
    have hfix := congr_fun (congrArg (fun w : E ↦ (w : ℝ≥0 × S → ℝ)) hwStar_fix) (t, x)
    simp only [ΦB, hwStar_mem, ↓reduceDIte, ht, ↓reduceIte] at hfix; dsimp only [unw]
    rw [← hfix, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨unw wStar, hunw_m hwStar_mem, fun t ht x ↦ hunw_b hwStar_mem ht x,
    fixed_duhamel_of_fixed_screened hP β α hn hΛ_pos hg_m hφ_m hg_abs hφ_abs hMT
      (hunw_m hwStar_mem)
      (fun t ht x ↦ ⟨(hunw_b hwStar_mem ht x).1, (hunw_b hwStar_mem ht x).2.trans (hB_mono ht)⟩)
      hv_scr,
    fun k ↦ by rw [← hiter_unw k]; exact hunw_m (hiter_mem k),
    fun k t ht x ↦ by rw [← hiter_unw k]; exact hunw_b (hiter_mem k) ht x, fun t _ x ↦ ?_⟩
  have h1 := (tendsto_apply_lp hwStar_tend (t, x)).const_mul (Real.exp (μ * (t : ℝ)))
  rwa [show (fun k ↦ Real.exp (μ * (t : ℝ)) * (ΦB^[k] 0 : ℝ≥0 × S → ℝ) (t, x)) =
      fun k ↦ picardIter P ψ Λ T g φ k t x from by
    ext k; exact congr_fun (congr_fun (hiter_unw k) t) x] at h1

/-- **Global existence and uniqueness of mild cumulant solutions** for $(P, \beta, \alpha, n, g,
\varphi)$ under bounded nonnegative Borel measurable data. -/
theorem existsUnique_isMildCumulantSolution
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ) :
    ∃! v : ℝ≥0 → S → ℝ, IsMildCumulantSolution P (branchingMechanism β α n) g φ v := by
  let B : ℝ≥0 → ℝ := fun t ↦ (Mg + Mφ * (t : ℝ)) * Real.exp (max β 0 * (t : ℝ))
  have hex : ∀ k : ℕ, ∃ v : ℝ≥0 → S → ℝ, Measurable (Function.uncurry v) ∧
      (∀ t ≤ (k : ℝ≥0), ∀ x, 0 ≤ v t x ∧ v t x ≤ B t) ∧
      (∀ t ≤ (k : ℝ≥0), ∀ x, v t x = cumulantDuhamelOp P (branchingMechanism β α n) g φ v t x) := by
    intro k
    obtain ⟨vT, h1, h2, h3, -⟩ := exists_horizon_solution_and_picard hP β hα hn hMg hMφ
      hg_meas hφ_meas hg_nonneg hg_bdd hφ_nonneg hφ_bdd (k : ℝ≥0)
      (Λ := branchingLipConst β α n (B (k : ℝ≥0)) + 1)
      (add_pos_of_nonneg_of_pos (branchingLipConst_nonneg β α n (by positivity)) zero_lt_one)
      (by linarith)
    exact ⟨vT, h1, h2, h3⟩
  choose v_seq hv_m hv_b hv_f using hex
  have hB_mono : ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ t₂ → B t₁ ≤ B t₂ := fun hle ↦
    mul_le_mul (by nlinarith [NNReal.coe_le_coe.mpr hle])
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hle) (le_max_right β 0)))
      (Real.exp_nonneg _) (by positivity)
  have hcompat : ∀ {k m : ℕ}, k ≤ m → ∀ t ≤ (k : ℝ≥0), ∀ x, v_seq k t x = v_seq m t x := fun hkm ↦
    eq_on_Iic_of_cumulantDuhamelOp hP β α hn (show 0 ≤ B _ by positivity) (hv_m _) (hv_m _)
      (fun t ht x ↦ ⟨(hv_b _ t ht x).1, (hv_b _ t ht x).2.trans (hB_mono ht)⟩)
      (fun t ht x ↦ ⟨(hv_b _ t (ht.trans (Nat.cast_le.mpr hkm)) x).1,
        (hv_b _ t (ht.trans (Nat.cast_le.mpr hkm)) x).2.trans (hB_mono ht)⟩)
      (hv_f _) (fun t ht x ↦ hv_f _ t (ht.trans (Nat.cast_le.mpr hkm)) x)
  let idx (t : ℝ≥0) : ℕ := ⌊(t : ℝ)⌋₊ + 1
  have hle_idx : ∀ t : ℝ≥0, t ≤ (idx t : ℝ≥0) := fun t ↦ by
    dsimp only [idx]
    rw [← NNReal.coe_le_coe, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one]
    exact (Nat.lt_floor_add_one (t : ℝ)).le
  let v (t : ℝ≥0) (x : S) : ℝ := v_seq (idx t) t x
  have hv_eq : ∀ {k : ℕ} {t : ℝ≥0}, t ≤ (k : ℝ≥0) → ∀ x, v t x = v_seq k t x := fun ht x ↦ by
    rcases le_total (idx _) _ with h | h
    · exact hcompat h _ (hle_idx _) x
    · exact (hcompat h _ ht x).symm
  have hv_m_all : Measurable (Function.uncurry v) :=
    (measurable_from_prod_countable_left (f := fun q : (ℝ≥0 × S) × ℕ ↦ v_seq q.2 q.1.1 q.1.2)
      hv_m).comp (measurable_id.prodMk
        (((NNReal.continuous_coe.measurable.comp measurable_fst).nat_floor).add measurable_const))
  have hv_sol : IsMildCumulantSolution P (branchingMechanism β α n) g φ v := by
    refine IsMildCumulantSolution.mk hv_m_all (fun t x ↦ (hv_b (idx t) t (hle_idx t) x).1)
      (fun T ↦ ⟨B T, by positivity,
        fun t ht x ↦ (hv_b (idx t) t (hle_idx t) x).2.trans (hB_mono ht)⟩)
      (fun t x ↦ ?_)
    have hfix := hv_f (idx t) t (hle_idx t) x; dsimp only [v]
    rw [hfix, cumulantDuhamelOp_apply, cumulantDuhamelOp_apply]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
    exact congrArg (branchingMechanism β α n)
      (hv_eq (k := idx t) (tsub_le_self.trans (hle_idx t)) (ω (Real.toNNReal s))).symm
  exact ⟨v, hv_sol, fun v' hv' ↦ hv'.eq_of_isMildCumulantSolution hv_sol hP hn⟩

/-- Under the standing well-posedness hypotheses, `ProbabilityTheory.cumulantSolution` is a
`ProbabilityTheory.IsMildCumulantSolution`. -/
theorem isMildCumulantSolution_cumulantSolution
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ) :
    IsMildCumulantSolution P (branchingMechanism β α n) g φ (cumulantSolution P β α n g φ) := by
  classical
  have hex : ∃ v : ℝ≥0 → S → ℝ, IsMildCumulantSolution P (branchingMechanism β α n) g φ v :=
    (existsUnique_isMildCumulantSolution hP β hα hn hMg hMφ hg_meas hφ_meas
      hg_nonneg hg_bdd hφ_nonneg hφ_bdd).exists
  have heq : cumulantSolution P β α n g φ = Classical.choose hex := by
    ext t x; rw [cumulantSolution_def, dite_eq_left_of_eq_true (eq_true hex)]
  rw [heq]; exact Classical.choose_spec hex

/-- Every mild cumulant solution equals `ProbabilityTheory.cumulantSolution`. -/
theorem eq_cumulantSolution_of_isMildCumulantSolution
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {β α : ℝ} {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {v : ℝ≥0 → S → ℝ}
    (hv : IsMildCumulantSolution P (branchingMechanism β α n) g φ v) :
    v = cumulantSolution P β α n g φ := by
  classical
  have hex : ∃ w : ℝ≥0 → S → ℝ, IsMildCumulantSolution P (branchingMechanism β α n) g φ w := ⟨v, hv⟩
  have heq : cumulantSolution P β α n g φ = Classical.choose hex := by
    ext t x; rw [cumulantSolution_def, dite_eq_left_of_eq_true (eq_true hex)]
  rw [heq]; exact hv.eq_of_isMildCumulantSolution (Classical.choose_spec hex) hP hn

/-- Initial-value evaluation of `ProbabilityTheory.cumulantSolution` at $t = 0$. -/
theorem cumulantSolution_zero
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ) (x : S) :
    cumulantSolution P β α n g φ 0 x = g x :=
  (isMildCumulantSolution_cumulantSolution hP β hα hn hMg hMφ hg_meas hφ_meas
    hg_nonneg hg_bdd hφ_nonneg hφ_bdd).zero_apply hP x

/-- Vanishing of `ProbabilityTheory.cumulantSolution` for zero initial datum and zero source. -/
theorem cumulantSolution_zero_data
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β α : ℝ) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n) (t : ℝ≥0) (x : S) :
    cumulantSolution P β α n 0 0 t x = 0 := by
  have h0 : IsMildCumulantSolution P (branchingMechanism β α n) 0 0 (fun _ _ ↦ 0) :=
    IsMildCumulantSolution.mk measurable_const (fun _ _ ↦ le_rfl)
      (fun _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ le_rfl⟩)
      (fun r y ↦ by simp [cumulantDuhamelOp_apply, branchingMechanism_zero])
  exact (congr_fun (congr_fun (eq_cumulantSolution_of_isMildCumulantSolution hP hn h0) t) x).symm

/-! ### Explicit a priori bounds -/

/-- Exponential a priori upper bound on `ProbabilityTheory.cumulantSolution`. -/
theorem cumulantSolution_le_exp_mul
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ) (t : ℝ≥0) (x : S) :
    cumulantSolution P β α n g φ t x ≤ (Mg + Mφ * (t : ℝ)) * Real.exp (max β 0 * (t : ℝ)) := by
  let B : ℝ≥0 → ℝ := fun r ↦ (Mg + Mφ * (r : ℝ)) * Real.exp (max β 0 * (r : ℝ))
  obtain ⟨vT, hvT_m, hvT_b, hvT_f, -⟩ := exists_horizon_solution_and_picard hP β hα hn hMg hMφ
    hg_meas hφ_meas hg_nonneg hg_bdd hφ_nonneg hφ_bdd t (Λ := branchingLipConst β α n (B t) + 1)
    (add_pos_of_nonneg_of_pos (branchingLipConst_nonneg β α n (by positivity)) zero_lt_one)
    (by linarith)
  have hv := isMildCumulantSolution_cumulantSolution hP β hα hn hMg hMφ hg_meas hφ_meas
    hg_nonneg hg_bdd hφ_nonneg hφ_bdd
  obtain ⟨M, hM, hv_M⟩ := hv.bdd_on_Iic t
  have hB_m : ∀ {r : ℝ≥0}, r ≤ t → B r ≤ B t := fun hr ↦
    mul_le_mul (by nlinarith [NNReal.coe_le_coe.mpr hr])
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr) (le_max_right β 0)))
      (Real.exp_nonneg _) (by positivity)
  rw [eq_on_Iic_of_cumulantDuhamelOp hP β α hn (le_trans hM (le_max_left M (B t)))
    hv.measurable hvT_m (fun r hr y ↦ ⟨hv.nonneg r y, (hv_M r hr y).trans (le_max_left M (B t))⟩)
    (fun r hr y ↦ ⟨(hvT_b r hr y).1,
      ((hvT_b r hr y).2.trans (hB_m hr)).trans (le_max_right M (B t))⟩)
    (fun r _ y ↦ hv.fixed_eq r y) hvT_f t le_rfl x]
  exact (hvT_b t le_rfl x).2

/-- Linear-in-time a priori upper bound from a uniform lower bound $m \le \psi(u)$ on
$u \in [0, \infty)$. -/
theorem cumulantSolution_le_of_forall_nonneg_le_branchingMechanism
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ m : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ)
    (hm : ∀ u ≥ 0, m ≤ branchingMechanism β α n u) (t : ℝ≥0) (x : S) :
    cumulantSolution P β α n g φ t x ≤ Mg + Mφ * (t : ℝ) - m * (t : ℝ) := by
  have := hP.isProbabilityMeasure x
  let v := cumulantSolution P β α n g φ
  have hv := isMildCumulantSolution_cumulantSolution hP β hα hn hMg hMφ hg_meas hφ_meas
    hg_nonneg hg_bdd hφ_nonneg hφ_bdd
  obtain ⟨M, hM, hv_M⟩ := hv.bdd_on_Iic t
  have hg_abs : ∀ y, |g y| ≤ Mg := fun y ↦ abs_le.mpr ⟨by linarith [hg_nonneg y], hg_bdd y⟩
  have hφ_abs : ∀ y, |φ y| ≤ Mφ := fun y ↦ abs_le.mpr ⟨by linarith [hφ_nonneg y], hφ_bdd y⟩
  have h1 : ∫ ω, g (ω t) ∂P x ≤ Mg := by
    have hle := integral_mono (integrable_eval hP hg_meas hg_abs t x)
      (integrable_const Mg) fun ω ↦ hg_bdd (ω t)
    rwa [integral_const, probReal_univ, one_smul] at hle
  have h2 : (∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, φ (ω (Real.toNNReal s)) ∂P x) ≤ Mφ * (t : ℝ) := by
    have hi_φ : IntervalIntegrable
        (fun s : ℝ ↦ ∫ ω, φ (ω (Real.toNNReal s)) ∂P x) volume 0 (t : ℝ) := by
      simpa using intervalIntegrable_exp_pathLaw hP 1 0 (F := fun _ y ↦ φ y)
        (Measurable.comp hφ_meas measurable_snd) (fun _ _ y ↦ hφ_abs y) x
    have hle := intervalIntegral.integral_mono_on (NNReal.coe_nonneg t)
      hi_φ (intervalIntegrable_const (c := Mφ)) fun s _ ↦ by
        have hi := integral_mono (integrable_eval hP hφ_meas hφ_abs (Real.toNNReal s) x)
          (integrable_const Mφ) fun ω ↦ hφ_bdd (ω (Real.toNNReal s))
        rwa [integral_const, probReal_univ, one_smul] at hi
    simpa [mul_comm] using hle
  have h3 : m * (t : ℝ) ≤ ∫ s in (0 : ℝ)..(t : ℝ),
      ∫ ω, branchingMechanism β α n (v (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x := by
    let Ψv : ℝ≥0 → S → ℝ := fun r y ↦ branchingMechanism β α n (v r y)
    have hψv_m : Measurable (Function.uncurry Ψv) :=
      (measurable_branchingMechanism β α hn).comp hv.measurable
    have hψv_b : ∀ r ≤ t, ∀ y, |Ψv r y| ≤ branchingLipConst β α n M * M := fun r hr y ↦
      abs_branchingMechanism_le β α hn hM ⟨hv.nonneg r y, hv_M r hr y⟩
    have hi_ψ : IntervalIntegrable
        (fun s : ℝ ↦ ∫ ω, Ψv (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x)
        volume 0 (t : ℝ) := by
      simpa using intervalIntegrable_exp_pathLaw hP 1 0 hψv_m hψv_b x
    have hle := intervalIntegral.integral_mono_on (NNReal.coe_nonneg t)
      (intervalIntegrable_const (c := m)) hi_ψ fun s _ ↦ by
        have hi := integral_mono (integrable_const m)
          (integrable_eval (f := Ψv (t - Real.toNNReal s)) hP
            (hψv_m.comp (measurable_prodMk_left (m := inferInstance)))
            (hψv_b (t - Real.toNNReal s) tsub_le_self) (Real.toNNReal s) x)
          fun ω ↦ hm (v (t - Real.toNNReal s) (ω (Real.toNNReal s)))
            (hv.nonneg (t - Real.toNNReal s) (ω (Real.toNNReal s)))
        rwa [integral_const, probReal_univ, one_smul] at hi
    simpa [mul_comm] using hle
  have hfix := hv.fixed_eq t x; rw [cumulantDuhamelOp_apply] at hfix
  dsimp only [v] at hfix h3 ⊢; linarith

/-- Linear-in-time a priori upper bound for positive quadratic branching $\alpha > 0$. -/
theorem cumulantSolution_le_add_sq_div_four_mul
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 < α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ) (t : ℝ≥0) (x : S) :
    cumulantSolution P β α n g φ t x ≤ Mg + Mφ * (t : ℝ) + β ^ 2 / (4 * α) * (t : ℝ) := by
  linarith [cumulantSolution_le_of_forall_nonneg_le_branchingMechanism hP β hα.le hn hMg hMφ
    hg_meas hφ_meas hg_nonneg hg_bdd hφ_nonneg hφ_bdd (m := -(β ^ 2 / (4 * α)))
    (fun u hu ↦ neg_sq_div_four_mul_le_branchingMechanism β hα hn hu) t x]

/-! ### Monotonicity, Markov time-shift, branching comparison, and linear specialization -/

/-- Joint monotonicity and branching-mechanism comparison for
`ProbabilityTheory.cumulantSolution`: if
$\psi_{\beta_2,\alpha_2,n_2} \le \psi_{\beta_1,\alpha_1,n_1}$ on $[0, \infty)$, $g_1 \le g_2$, and
$\varphi_1 \le \varphi_2$, then
`cumulantSolution P β₁ α₁ n₁ g₁ φ₁ t x ≤ cumulantSolution P β₂ α₂ n₂ g₂ φ₂ t x`. -/
theorem cumulantSolution_le_of_branchingMechanism_and_data_le
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {β₁ α₁ β₂ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {n₁ n₂ : Measure ℝ} (hn₁ : IsBranchingLevyMeasure n₁) (hn₂ : IsBranchingLevyMeasure n₂)
    (hψ : ∀ u ≥ 0, branchingMechanism β₂ α₂ n₂ u ≤ branchingMechanism β₁ α₁ n₁ u)
    {g₁ g₂ φ₁ φ₂ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg₁_m : Measurable g₁) (hg₂_m : Measurable g₂)
    (hφ₁_m : Measurable φ₁) (hφ₂_m : Measurable φ₂)
    (hg₁_nn : ∀ x, 0 ≤ g₁ x) (hg_le : ∀ x, g₁ x ≤ g₂ x) (hg₂_b : ∀ x, g₂ x ≤ Mg)
    (hφ₁_nn : ∀ x, 0 ≤ φ₁ x) (hφ_le : ∀ x, φ₁ x ≤ φ₂ x) (hφ₂_b : ∀ x, φ₂ x ≤ Mφ)
    (t : ℝ≥0) (x : S) :
    cumulantSolution P β₁ α₁ n₁ g₁ φ₁ t x ≤ cumulantSolution P β₂ α₂ n₂ g₂ φ₂ t x := by
  let B₁ : ℝ≥0 → ℝ := fun r ↦ (Mg + Mφ * (r : ℝ)) * Real.exp (max β₁ 0 * (r : ℝ))
  let B₂ : ℝ≥0 → ℝ := fun r ↦ (Mg + Mφ * (r : ℝ)) * Real.exp (max β₂ 0 * (r : ℝ))
  let M : ℝ := max (B₁ t) (B₂ t); have hM : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  let Λ : ℝ := max (branchingLipConst β₁ α₁ n₁ M) (branchingLipConst β₂ α₂ n₂ M) + 1
  have hΛ_pos : 0 < Λ := add_pos_of_nonneg_of_pos
    ((branchingLipConst_nonneg β₁ α₁ n₁ hM).trans (le_max_left _ _)) zero_lt_one
  have hΛ₂M : branchingLipConst β₂ α₂ n₂ M ≤ Λ :=
    (le_max_right _ _).trans (by dsimp only [Λ]; linarith)
  obtain ⟨v₁, hv₁_m, hv₁_b, hv₁_f, hp₁_m, hp₁_b, hp₁_t⟩ :=
    exists_horizon_solution_and_picard hP β₁ hα₁ hn₁ hMg hMφ hg₁_m hφ₁_m
      hg₁_nn (fun y ↦ (hg_le y).trans (hg₂_b y)) hφ₁_nn (fun y ↦ (hφ_le y).trans (hφ₂_b y)) t hΛ_pos
      (((branchingLipConst_mono β₁ α₁ n₁ (le_max_left _ _)).trans (le_max_left _ _)).trans
        (by dsimp only [Λ]; linarith))
  obtain ⟨v₂, hv₂_m, hv₂_b, hv₂_f, hp₂_m, hp₂_b, hp₂_t⟩ :=
    exists_horizon_solution_and_picard hP β₂ hα₂ hn₂ hMg hMφ hg₂_m hφ₂_m
      (fun y ↦ (hg₁_nn y).trans (hg_le y)) hg₂_b (fun y ↦ (hφ₁_nn y).trans (hφ_le y)) hφ₂_b t hΛ_pos
      ((branchingLipConst_mono β₂ α₂ n₂ (le_max_right _ _)).trans hΛ₂M)
  have hB₁_m : ∀ {r : ℝ≥0}, r ≤ t → B₁ r ≤ M := fun hr ↦
    (mul_le_mul (by nlinarith [NNReal.coe_le_coe.mpr hr])
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr)
        (le_max_right β₁ 0))) (Real.exp_nonneg _) (by positivity)).trans (le_max_left _ _)
  have hB₂_m : ∀ {r : ℝ≥0}, r ≤ t → B₂ r ≤ M := fun hr ↦
    (mul_le_mul (by nlinarith [NNReal.coe_le_coe.mpr hr])
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr)
        (le_max_right β₂ 0))) (Real.exp_nonneg _) (by positivity)).trans (le_max_right _ _)
  have hp_le : ∀ k : ℕ, ∀ r ≤ t, ∀ y : S,
      picardIter P (branchingMechanism β₁ α₁ n₁) Λ t g₁ φ₁ k r y ≤
        picardIter P (branchingMechanism β₂ α₂ n₂) Λ t g₂ φ₂ k r y := by
    intro k; induction k with
    | zero => intro r _ y; exact le_rfl
    | succ k ih =>
      intro r hr y; dsimp only [picardIter]; simp only [hr, ↓reduceIte, screenedOp]
      have ht1 := mul_le_mul_of_nonneg_left (integral_mono
        (integrable_eval hP hg₁_m (fun z ↦ abs_le.mpr ⟨by linarith [hg₁_nn z],
          (hg_le z).trans (hg₂_b z)⟩) r y)
        (integrable_eval hP hg₂_m (fun z ↦ abs_le.mpr ⟨by linarith [hg₁_nn z, hg_le z], hg₂_b z⟩)
          r y) fun ω ↦ hg_le (ω r)) (Real.exp_nonneg (-Λ * (r : ℝ)))
      let p₁ := picardIter P (branchingMechanism β₁ α₁ n₁) Λ t g₁ φ₁ k
      let p₂ := picardIter P (branchingMechanism β₂ α₂ n₂) Λ t g₂ φ₂ k
      let H₁ : ℝ≥0 → S → ℝ := fun τ z ↦ φ₁ z + Λ * p₁ τ z - branchingMechanism β₁ α₁ n₁ (p₁ τ z)
      let H₂ : ℝ≥0 → S → ℝ := fun τ z ↦ φ₂ z + Λ * p₂ τ z - branchingMechanism β₂ α₂ n₂ (p₂ τ z)
      have hH₁_m : Measurable (Function.uncurry H₁) :=
        ((hφ₁_m.comp measurable_snd).add (measurable_const.mul (hp₁_m k))).sub
          ((measurable_branchingMechanism β₁ α₁ hn₁).comp (hp₁_m k))
      have hH₂_m : Measurable (Function.uncurry H₂) :=
        ((hφ₂_m.comp measurable_snd).add (measurable_const.mul (hp₂_m k))).sub
          ((measurable_branchingMechanism β₂ α₂ hn₂).comp (hp₂_m k))
      have hH₁_b : ∀ τ ≤ r, ∀ z, |H₁ τ z| ≤ Mφ + Λ * M + branchingLipConst β₁ α₁ n₁ M * M :=
        fun τ hτ z ↦ by
          have hm : p₁ τ z ∈ Icc 0 M :=
            ⟨(hp₁_b k τ (hτ.trans hr) z).1,
             (hp₁_b k τ (hτ.trans hr) z).2.trans (hB₁_m (hτ.trans hr))⟩
          exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            (abs_le.mpr ⟨by linarith [hφ₁_nn z], (hφ_le z).trans (hφ₂_b z)⟩)
            (by rw [abs_mul, abs_of_pos hΛ_pos, abs_of_nonneg hm.1]
                exact mul_le_mul_of_nonneg_left hm.2 hΛ_pos.le)))
            (abs_branchingMechanism_le β₁ α₁ hn₁ hM hm))
      have hH₂_b : ∀ τ ≤ r, ∀ z, |H₂ τ z| ≤ Mφ + Λ * M + branchingLipConst β₂ α₂ n₂ M * M :=
        fun τ hτ z ↦ by
          have hm : p₂ τ z ∈ Icc 0 M :=
            ⟨(hp₂_b k τ (hτ.trans hr) z).1,
             (hp₂_b k τ (hτ.trans hr) z).2.trans (hB₂_m (hτ.trans hr))⟩
          exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            (abs_le.mpr ⟨by linarith [hφ₁_nn z, hφ_le z], hφ₂_b z⟩)
            (by rw [abs_mul, abs_of_pos hΛ_pos, abs_of_nonneg hm.1]
                exact mul_le_mul_of_nonneg_left hm.2 hΛ_pos.le)))
            (abs_branchingMechanism_le β₂ α₂ hn₂ hM hm))
      refine add_le_add ht1 (intervalIntegral.integral_mono_on (NNReal.coe_nonneg r)
        (by simpa only [one_mul] using intervalIntegrable_exp_pathLaw hP 1 Λ hH₁_m hH₁_b y)
        (by simpa only [one_mul] using intervalIntegrable_exp_pathLaw hP 1 Λ hH₂_m hH₂_b y)
        fun s _ ↦ mul_le_mul_of_nonneg_left (integral_mono
          (integrable_eval (f := H₁ (r - Real.toNNReal s)) hP
            (hH₁_m.comp (measurable_prodMk_left (m := inferInstance)))
            (hH₁_b (r - Real.toNNReal s) tsub_le_self) (Real.toNNReal s) y)
          (integrable_eval (f := H₂ (r - Real.toNNReal s)) hP
            (hH₂_m.comp (measurable_prodMk_left (m := inferInstance)))
            (hH₂_b (r - Real.toNNReal s) tsub_le_self) (Real.toNNReal s) y) fun ω ↦ by
            let r' := r - Real.toNNReal s; let z := ω (Real.toNNReal s)
            have hr' : r' ≤ t := tsub_le_self.trans hr
            have hm1 : p₁ r' z ∈ Icc 0 M :=
              ⟨(hp₁_b k r' hr' z).1, (hp₁_b k r' hr' z).2.trans (hB₁_m hr')⟩
            have hm2 : p₂ r' z ∈ Icc 0 M :=
              ⟨(hp₂_b k r' hr' z).1, (hp₂_b k r' hr' z).2.trans (hB₂_m hr')⟩
            have hmono := screened_reaction_mono β₂ α₂ hn₂ hΛ₂M hm1 hm2 (ih r' hr' z)
            have hψ_le := hψ (p₁ r' z) hm1.1; dsimp only [H₁, H₂]; linarith [hφ_le z])
          (Real.exp_nonneg _))
  have hv₁_s := isMildCumulantSolution_cumulantSolution hP β₁ hα₁ hn₁ hMg hMφ hg₁_m hφ₁_m
    hg₁_nn (fun y ↦ (hg_le y).trans (hg₂_b y)) hφ₁_nn (fun y ↦ (hφ_le y).trans (hφ₂_b y))
  have hv₂_s := isMildCumulantSolution_cumulantSolution hP β₂ hα₂ hn₂ hMg hMφ hg₂_m hφ₂_m
    (fun y ↦ (hg₁_nn y).trans (hg_le y)) hg₂_b (fun y ↦ (hφ₁_nn y).trans (hφ_le y)) hφ₂_b
  obtain ⟨M₁, hM₁, hb₁⟩ := hv₁_s.bdd_on_Iic t; obtain ⟨M₂, hM₂, hb₂⟩ := hv₂_s.bdd_on_Iic t
  rw [eq_on_Iic_of_cumulantDuhamelOp hP β₁ α₁ hn₁ (le_trans hM₁ (le_max_left M₁ M))
      hv₁_s.measurable hv₁_m
      (fun r hr y ↦ ⟨hv₁_s.nonneg r y, (hb₁ r hr y).trans (le_max_left _ _)⟩)
      (fun r hr y ↦ ⟨(hv₁_b r hr y).1,
        ((hv₁_b r hr y).2.trans (hB₁_m hr)).trans (le_max_right _ _)⟩)
      (fun r _ y ↦ hv₁_s.fixed_eq r y) hv₁_f t le_rfl x,
    eq_on_Iic_of_cumulantDuhamelOp hP β₂ α₂ hn₂ (le_trans hM₂ (le_max_left M₂ M))
      hv₂_s.measurable hv₂_m
      (fun r hr y ↦ ⟨hv₂_s.nonneg r y, (hb₂ r hr y).trans (le_max_left _ _)⟩)
      (fun r hr y ↦ ⟨(hv₂_b r hr y).1,
        ((hv₂_b r hr y).2.trans (hB₂_m hr)).trans (le_max_right _ _)⟩)
      (fun r _ y ↦ hv₂_s.fixed_eq r y) hv₂_f t le_rfl x]
  exact le_of_tendsto_of_tendsto (hp₁_t t le_rfl x) (hp₂_t t le_rfl x)
    (Eventually.of_forall fun k ↦ hp_le k t le_rfl x)

/-- Monotonicity of `ProbabilityTheory.cumulantSolution` in the data $(g, \varphi)$. -/
theorem cumulantSolution_mono_data
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g₁ g₂ φ₁ φ₂ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    (hg₁_nonneg : ∀ x, 0 ≤ g₁ x) (hg_le : ∀ x, g₁ x ≤ g₂ x) (hg₂_bdd : ∀ x, g₂ x ≤ Mg)
    (hφ₁_nonneg : ∀ x, 0 ≤ φ₁ x) (hφ_le : ∀ x, φ₁ x ≤ φ₂ x) (hφ₂_bdd : ∀ x, φ₂ x ≤ Mφ)
    (t : ℝ≥0) (x : S) :
    cumulantSolution P β α n g₁ φ₁ t x ≤ cumulantSolution P β α n g₂ φ₂ t x :=
  cumulantSolution_le_of_branchingMechanism_and_data_le hP hα hα hn hn (fun _ _ ↦ le_rfl) hMg hMφ
    hg₁_meas hg₂_meas hφ₁_meas hφ₂_meas hg₁_nonneg hg_le hg₂_bdd hφ₁_nonneg hφ_le hφ₂_bdd t x

end WellPosednessAndBounds

end ProbabilityTheory
