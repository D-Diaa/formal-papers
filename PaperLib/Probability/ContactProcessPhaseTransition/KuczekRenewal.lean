module

public import PaperLib.Probability.ContactProcessPhaseTransition.InfectionRay
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Probability.ConditionalProbability

import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Probability.StrongLaw

/-!
# Kuczek Space-Time Renewal Decomposition and Linear-Drift Infection Rays

This module under standard Lean axioms develops the space-time renewal calculus of Kuczek (1989)
for the
one-dimensional contact process on `SimpleGraph.intLineGraph` and proves all unconditional
probabilistic consequences of a Kuczek space-time renewal sequence:

1. **Renewal specification (`ProbabilityTheory.IsKuczekRenewal`)**: canonical predicate
   characterizing a sequence of renewal epochs $\sigma_n$, right-edge positions $r_{\sigma_n}$, and
   excursion radii $M_n$ whose increments `ProbabilityTheory.kuczekStepVec` are i.i.d. under the
   conditional global-survival measure $\mathbb{P}(\cdot \mid S_{\mathrm{global}})$, satisfy
   exponential tails for $\max(\sigma_1, M_0)$, and track the positive asymptotic edge speed
   $\alpha > 0$. Includes non-tautology (`ProbabilityTheory.exists_not_isKuczekRenewal`) and a (Lean
   with standard axioms) subcritical sharpness counterexample for $\lambda < 1/2$
   (`ProbabilityTheory.not_isKuczekRenewal_of_lt_half`).
2. **Exponential-moment to sub-gamma bridge**: any real random variable $X$ with finite exponential
   moment $\mathbb{E}[e^{\alpha |X|}] < \infty$ ($\alpha > 0$) has centered two-sided sub-gamma MGF
   `ProbabilityTheory.HasTwoSidedSubGammaMGF` (reusing
   `PaperLib.Probability.Concentration.SubGamma`).
3. **Unconditional renewal consequences**: conditional probability normalization, almost-sure step
   growth $\sigma_n \ge n$ and $|r_{\sigma_{n+1}} - r_{\sigma_n}| \le M_n$, exponential tail for
   $\max(\sigma_1, M_1)$, finite exponential moments for all three increment coordinates at scale
   $\bar c / 2$, strong law of large numbers with positive spatial drift $b = \alpha a > 0$, joint
   sub-gamma Cramér–Chernoff large-deviation bounds across all $n \in \mathbb{N}$, and
   high-probability continuous-time linear-drift `ProbabilityTheory.IsInfectionRay` existence.

## Main declarations

* `ProbabilityTheory.kuczekStepVec`, `ProbabilityTheory.IsKuczekRenewal`,
  `ProbabilityTheory.isKuczekRenewal_iff`, `ProbabilityTheory.exists_not_isKuczekRenewal`,
  `ProbabilityTheory.not_isKuczekRenewal_of_lt_half`.
* `ProbabilityTheory.IsKuczekRenewal.isProbabilityMeasure_cond`,
  `ProbabilityTheory.IsKuczekRenewal.ae_natCast_le_sigma_and_abs_edgePos_sub_le`,
  `ProbabilityTheory.IsKuczekRenewal.tail_max_sigma_one_excursion_one`,
  `ProbabilityTheory.IsKuczekRenewal.integrable_exp_mul_abs_step_coords`.
* `ProbabilityTheory.IsKuczekRenewal.exists_slln_pos_drift`,
  `ProbabilityTheory.IsKuczekRenewal.exists_joint_renewal_deviation_bound`,
  `ProbabilityTheory.IsKuczekRenewal.exists_linear_drift_infection_ray`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Kuczek space-time renewal specification -/

section Specification

/-- Space-time renewal increment vector $(\sigma_{n+1} - \sigma_n,\, r_{n+1} - r_n,\, M_n)$ at
step $n \in \mathbb{N}$ on `ContactGraphicalSample ℤ`. -/
def kuczekStepVec (σ : ℕ → ContactGraphicalSample ℤ → ℝ)
    (r : ℕ → ContactGraphicalSample ℤ → ℤ) (M : ℕ → ContactGraphicalSample ℤ → ℕ)
    (n : ℕ) (ω : ContactGraphicalSample ℤ) : ℝ × ℤ × ℕ :=
  (σ (n + 1) ω - σ n ω, r (n + 1) ω - r n ω, M n ω)

/-- Pointwise evaluation of `kuczekStepVec` at step $n$ and sample $\omega$. -/
@[simp, grind =]
theorem kuczekStepVec_apply (σ : ℕ → ContactGraphicalSample ℤ → ℝ)
    (r : ℕ → ContactGraphicalSample ℤ → ℤ) (M : ℕ → ContactGraphicalSample ℤ → ℕ)
    (n : ℕ) (ω : ContactGraphicalSample ℤ) :
    kuczekStepVec σ r M n ω = (σ (n + 1) ω - σ n ω, r (n + 1) ω - r n ω, M n ω) := rfl

/-- Definitional expansion of `kuczekStepVec`. -/
theorem kuczekStepVec_def (σ : ℕ → ContactGraphicalSample ℤ → ℝ)
    (r : ℕ → ContactGraphicalSample ℤ → ℤ) (M : ℕ → ContactGraphicalSample ℤ → ℕ)
    (n : ℕ) (ω : ContactGraphicalSample ℤ) :
    kuczekStepVec σ r M n ω = (σ (n + 1) ω - σ n ω, r (n + 1) ω - r n ω, M n ω) := rfl

/-- Canonical predicate specifying Kuczek's space-time renewal decomposition `(σ, r, M)` at
infection rate `rate` on `SimpleGraph.intLineGraph` with joint increment law `ν`, exponential tail
parameters `(tailPrefactor, tailRate)`, and positive asymptotic edge speed `edgeSpeed`. -/
def IsKuczekRenewal (rate : ℝ) (σ : ℕ → ContactGraphicalSample ℤ → ℝ)
    (r : ℕ → ContactGraphicalSample ℤ → ℤ) (M : ℕ → ContactGraphicalSample ℤ → ℕ)
    (ν : Measure (ℝ × ℤ × ℕ)) (tailPrefactor tailRate edgeSpeed : ℝ) : Prop :=
  let S_glob := globalSurvivalEvent intLineGraph rate {0}
  let P_cond := (contactGraphicalMeasure ℤ)[|S_glob]
  0 < (contactGraphicalMeasure ℤ).real S_glob ∧
  1 ≤ tailPrefactor ∧
  0 < tailRate ∧
  0 < edgeSpeed ∧
  (∀ n : ℕ, Measurable (σ n)) ∧
  (∀ n : ℕ, Measurable (r n)) ∧
  (∀ n : ℕ, Measurable (M n)) ∧
  (∀ᵐ ω ∂P_cond,
    σ 0 ω = 0 ∧
    r 0 ω = 0 ∧
    (∀ n : ℕ, σ n ω + 1 ≤ σ (n + 1) ω) ∧
    (∀ n : ℕ, r n ω = contactRightEdge rate (σ n ω) ω) ∧
    (∀ n : ℕ,
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
        (σ n ω) (r n ω) (σ (n + 1) ω) (r (n + 1) ω)) ∧
    (∀ n : ℕ, ∀ w : ℤ,
      ¬ (canonicalHarrisEnv rate ω).HasActiveArrow intLineGraph rate (r n ω) w (σ n ω)) ∧
    (∀ n : ℕ, ∀ t ∈ Set.Icc (σ n ω) (σ (n + 1) ω), ∀ x : ℤ,
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (σ n ω) (r n ω) t x →
      (x - r n ω).natAbs ≤ M n ω) ∧
    (∀ n : ℕ, ∃ t ∈ Set.Icc (σ n ω) (σ (n + 1) ω), ∃ x : ℤ,
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (σ n ω) (r n ω) t x ∧
      (x - r n ω).natAbs = M n ω)) ∧
  IsIIDSample (kuczekStepVec σ r M) ν P_cond ∧
  (∀ m : ℝ, 0 < m →
    P_cond.real {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} ≤
      tailPrefactor * Real.exp (-tailRate * m)) ∧
  (∀ᵐ ω ∂P_cond,
    Tendsto (fun t : ℝ ↦ (contactRightEdge rate t ω : ℝ) / t) atTop (𝓝 edgeSpeed))

/-- Definitional characterization of `IsKuczekRenewal`. -/
@[simp, grind =]
theorem isKuczekRenewal_iff {rate : ℝ} {σ : ℕ → ContactGraphicalSample ℤ → ℝ}
    {r : ℕ → ContactGraphicalSample ℤ → ℤ} {M : ℕ → ContactGraphicalSample ℤ → ℕ}
    {ν : Measure (ℝ × ℤ × ℕ)} {tailPrefactor tailRate edgeSpeed : ℝ} :
    IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed ↔
      let S_glob := globalSurvivalEvent intLineGraph rate {0}
      let P_cond := (contactGraphicalMeasure ℤ)[|S_glob]
      0 < (contactGraphicalMeasure ℤ).real S_glob ∧
      1 ≤ tailPrefactor ∧
      0 < tailRate ∧
      0 < edgeSpeed ∧
      (∀ n : ℕ, Measurable (σ n)) ∧
      (∀ n : ℕ, Measurable (r n)) ∧
      (∀ n : ℕ, Measurable (M n)) ∧
      (∀ᵐ ω ∂P_cond,
        σ 0 ω = 0 ∧
        r 0 ω = 0 ∧
        (∀ n : ℕ, σ n ω + 1 ≤ σ (n + 1) ω) ∧
        (∀ n : ℕ, r n ω = contactRightEdge rate (σ n ω) ω) ∧
        (∀ n : ℕ,
          (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
            (σ n ω) (r n ω) (σ (n + 1) ω) (r (n + 1) ω)) ∧
        (∀ n : ℕ, ∀ w : ℤ,
          ¬ (canonicalHarrisEnv rate ω).HasActiveArrow intLineGraph rate (r n ω) w (σ n ω)) ∧
        (∀ n : ℕ, ∀ t ∈ Set.Icc (σ n ω) (σ (n + 1) ω), ∀ x : ℤ,
          (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (σ n ω) (r n ω) t x →
          (x - r n ω).natAbs ≤ M n ω) ∧
        (∀ n : ℕ, ∃ t ∈ Set.Icc (σ n ω) (σ (n + 1) ω), ∃ x : ℤ,
          (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (σ n ω) (r n ω) t x ∧
          (x - r n ω).natAbs = M n ω)) ∧
      IsIIDSample (kuczekStepVec σ r M) ν P_cond ∧
      (∀ m : ℝ, 0 < m →
        P_cond.real {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} ≤
          tailPrefactor * Real.exp (-tailRate * m)) ∧
      (∀ᵐ ω ∂P_cond,
        Tendsto (fun t : ℝ ↦ (contactRightEdge rate t ω : ℝ) / t) atTop (𝓝 edgeSpeed)) :=
  Iff.rfl

/-- Negative non-tautology witness for `IsKuczekRenewal` at every infection rate. -/
theorem exists_not_isKuczekRenewal (rate : ℝ) :
    ∃ (σ : ℕ → ContactGraphicalSample ℤ → ℝ) (r : ℕ → ContactGraphicalSample ℤ → ℤ)
      (M : ℕ → ContactGraphicalSample ℤ → ℕ) (ν : Measure (ℝ × ℤ × ℕ))
      (tailPrefactor tailRate edgeSpeed : ℝ),
      ¬ IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, 0, 0, 0, 0, fun h ↦ lt_irrefl (0 : ℝ) h.2.2.1⟩

/-- Sharpness (under standard Lean axioms) counterexample for supercriticality: for every
  subcritical
infection rate
$\lambda < 1/2$, global survival has probability $0$, so no Kuczek renewal decomposition exists. -/
theorem not_isKuczekRenewal_of_lt_half {rate : ℝ} (hrate : rate < 1 / 2)
    (σ : ℕ → ContactGraphicalSample ℤ → ℝ) (r : ℕ → ContactGraphicalSample ℤ → ℤ)
    (M : ℕ → ContactGraphicalSample ℤ → ℕ) (ν : Measure (ℝ × ℤ × ℕ))
    (tailPrefactor tailRate edgeSpeed : ℝ) :
    ¬ IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed := by
  intro h
  have hpos := h.1
  have hlt : ENNReal.ofReal (max rate 0) < contactCritRate intLineGraph 0 := by
    have h1 : ENNReal.ofReal (max rate 0) < ENNReal.ofReal (1 / 2 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (max_lt hrate (by norm_num))
    have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact h1.trans_le (h2 ▸ half_le_contactCritRate_intLineGraph 0)
  rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq,
    contactThetaVert_eq_zero_of_lt_contactCritRate intLineGraph hlt] at hpos
  exact lt_irrefl 0 hpos

end Specification

/-! ### Exponential-moment to two-sided sub-gamma bridge -/

section SubGammaBridge

private theorem exp_sub_one_sub_le_sq_div_two_mul_exp_abs (u : ℝ) :
    Real.exp u - 1 - u ≤ u ^ 2 / 2 * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2 * Real.exp x - (Real.exp x - 1 - x)
    let f' : ℝ → ℝ := fun x ↦ (x + x ^ 2 / 2 - 1) * Real.exp x + 1
    have hf' (x : ℝ) : HasDerivAt f (f' x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
        (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * Real.exp t)
          (x * Real.exp x + x ^ 2 / 2 * Real.exp x) x :=
        hsq.mul (Real.hasDerivAt_exp x)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1 - t) (Real.exp x - 1) x :=
        ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
      exact (h1.sub h2).congr_deriv (by dsimp [f']; ring)
    have hf'_nonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f' x := by
      intro x hx
      have hx0 : 0 ≤ x := hx
      have hf'' (t : ℝ) : HasDerivAt f' ((2 * t + t ^ 2 / 2) * Real.exp t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
          (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
        have h1 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2 - 1) (1 + t) t :=
          ((hasDerivAt_id t).add hsq).sub_const 1
        exact ((h1.mul (Real.hasDerivAt_exp t)).add_const 1).congr_deriv (by ring)
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t _ ↦ (hf'' t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hf'' t).hasDerivWithinAt)
        (fun t ht ↦ by have ht0 : 0 ≤ t := interior_subset ht; positivity)
        (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0
      have hf'0 : f' 0 = 0 := by simp [f']
      linarith
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf' t).hasDerivWithinAt)
      (fun t ht ↦ hf'_nonneg t (interior_subset ht))
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
    have hf0 : f 0 = 0 := by simp [f]
    dsimp [f] at hmono hf0; linarith
  · let x : ℝ := -u
    have hx : 0 ≤ x := neg_nonneg.mpr hu
    let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
    have hg' (t : ℝ) : HasDerivAt g (t + Real.exp (-t) - 1) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
        (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
      have hexp_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - 1 + s) (-Real.exp (-t) + 1) t :=
        (hexp_neg.sub_const 1).add (hasDerivAt_id t)
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg' t).hasDerivWithinAt)
      (fun t _ ↦ by linarith [Real.add_one_le_exp (-t)])
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
    have hg0 : g 0 = 0 := by simp [g]
    have h1 : Real.exp (-x) - 1 + x ≤ x ^ 2 / 2 := by dsimp [g] at hmono hg0; linarith
    have h2 : x ^ 2 / 2 ≤ x ^ 2 / 2 * Real.exp x :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp hx)
    have hux : -x = u := neg_neg u
    have habs : |u| = x := abs_of_nonpos hu
    rw [habs, show u ^ 2 = x ^ 2 by dsimp [x]; ring, ← hux]
    linarith [h1.trans h2]

private theorem sq_div_two_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem hasTwoSidedSubGammaMGF_sub_of_integrable_exp_mul_abs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {α : ℝ} (hα : 0 < α)
    (hexp : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) :
    let m := ∫ ω, X ω ∂μ
    let M := Real.exp (α * |m|) * ∫ ω, Real.exp (α * |X ω|) ∂μ
    HasTwoSidedSubGammaMGF (fun ω ↦ X ω - m)
      (Real.toNNReal (8 * M / α ^ 2)) (Real.toNNReal (2 / α)) μ := by
  intro m M
  let Y : Ω → ℝ := fun ω ↦ X ω - m
  have hY_meas : Measurable Y := hX.sub measurable_const
  have hY_exp_le (ω : Ω) : Real.exp (α * |Y ω|) ≤ Real.exp (α * |m|) * Real.exp (α * |X ω|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : |Y ω| ≤ |X ω| + |m| := by
      simpa [Y, sub_eq_add_neg, abs_neg] using abs_add_le (X ω) (-m)
    nlinarith
  have hY_exp_int : Integrable (fun ω ↦ Real.exp (α * |Y ω|)) μ :=
    (hexp.const_mul (Real.exp (α * |m|))).mono'
      ((hY_meas.norm.const_mul α).exp.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hY_exp_le ω)
  have hY_int : Integrable Y μ := by
    refine (hY_exp_int.div_const α).mono' hY_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, le_div_iff₀ hα]
    have h1 : α * |Y ω| ≤ Real.exp (α * |Y ω|) := by linarith [Real.add_one_le_exp (α * |Y ω|)]
    linarith
  have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
    have hX_int : Integrable X μ :=
      (hY_int.add (integrable_const m)).congr (.of_forall fun ω ↦ by simp [Y])
    simp [Y, integral_sub hX_int (integrable_const m), integral_const, m]
  have hM_ge : ∫ ω, Real.exp (α * |Y ω|) ∂μ ≤ M := by
    dsimp [M]
    rw [← integral_const_mul]
    exact integral_mono hY_exp_int (hexp.const_mul _) hY_exp_le
  have hM_nn : 0 ≤ M := mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ ↦ Real.exp_nonneg _)
  have hc_coe : ((Real.toNNReal (2 / α) : ℝ≥0) : ℝ) = 2 / α :=
    Real.coe_toNNReal _ (by positivity)
  have hv_coe : ((Real.toNNReal (8 * M / α ^ 2) : ℝ≥0) : ℝ) = 8 * M / α ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have h_abs_le {t : ℝ} (ht : ((Real.toNNReal (2 / α) : ℝ≥0) : ℝ) * |t| < 1) :
      |t| ≤ α / 2 := by
    rw [hc_coe] at ht
    have h1 : 2 * |t| / α < 1 := by simpa [div_mul_eq_mul_div] using ht
    have h2 : 2 * |t| < α := (div_lt_one hα).mp h1
    linarith
  have hint_t (t : ℝ) (ht : ((Real.toNNReal (2 / α) : ℝ≥0) : ℝ) * |t| < 1) :
      Integrable (fun ω ↦ Real.exp (t * Y ω)) μ := by
    have ht_le : |t| ≤ α / 2 := h_abs_le ht
    refine hY_exp_int.mono' ((hY_meas.const_mul t).exp.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ?_
    have h1 : t * Y ω ≤ |t| * |Y ω| := (le_abs_self _).trans_eq (abs_mul t (Y ω))
    nlinarith [abs_nonneg (Y ω)]
  refine ⟨hint_t, fun t ht ↦ ?_⟩
  have ht_le : |t| ≤ α / 2 := h_abs_le ht
  have h1_sub : 0 < 1 - ((Real.toNNReal (2 / α) : ℝ≥0) : ℝ) * |t| := sub_pos.mpr ht
  have h1_sub_le : 1 - ((Real.toNNReal (2 / α) : ℝ≥0) : ℝ) * |t| ≤ 1 := by
    have : 0 ≤ ((Real.toNNReal (2 / α) : ℝ≥0) : ℝ) * |t| := by positivity
    linarith
  have hpw (ω : Ω) :
      Real.exp (t * Y ω) - 1 - t * Y ω ≤
        (4 * t ^ 2 / α ^ 2) * Real.exp (α * |Y ω|) := by
    have h1 := exp_sub_one_sub_le_sq_div_two_mul_exp_abs (t * Y ω)
    have h2 : (t * Y ω) ^ 2 / 2 * Real.exp |t * Y ω| ≤
        (4 * t ^ 2 / α ^ 2) * Real.exp (α * |Y ω|) := by
      have hsq : ((α / 2) * |Y ω|) ^ 2 / 2 ≤ Real.exp ((α / 2) * |Y ω|) :=
        sq_div_two_le_exp_of_nonneg (by positivity)
      have hYsq : Y ω ^ 2 / 2 ≤ (4 / α ^ 2) * Real.exp ((α / 2) * |Y ω|) := by
        have hid : Y ω ^ 2 / 2 = (4 / α ^ 2) * (((α / 2) * |Y ω|) ^ 2 / 2) := by
          rw [mul_pow, sq_abs]; field_simp [hα.ne']; ring
        rw [hid]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have hexp_t : Real.exp |t * Y ω| ≤ Real.exp ((α / 2) * |Y ω|) := by
        rw [abs_mul]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_le (abs_nonneg _))
      calc (t * Y ω) ^ 2 / 2 * Real.exp |t * Y ω|
          = t ^ 2 * (Y ω ^ 2 / 2 * Real.exp |t * Y ω|) := by ring
        _ ≤ t ^ 2 * ((4 / α ^ 2) * Real.exp ((α / 2) * |Y ω|) * Real.exp ((α / 2) * |Y ω|)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
            exact mul_le_mul hYsq hexp_t (Real.exp_nonneg _) (by positivity)
        _ = (4 * t ^ 2 / α ^ 2) * Real.exp (α * |Y ω|) := by
            rw [mul_assoc, ← Real.exp_add]
            have hhalf : α / 2 * |Y ω| + α / 2 * |Y ω| = α * |Y ω| := by ring
            rw [hhalf]; ring
    exact h1.trans h2
  have hmgf_le_add : mgf Y μ t ≤ 1 + (4 * M / α ^ 2) * t ^ 2 := by
    have hsub_int : Integrable (fun ω ↦ Real.exp (t * Y ω) - 1 - t * Y ω) μ :=
      ((hint_t t ht).sub (integrable_const 1)).sub (hY_int.const_mul t)
    have hmono := integral_mono hsub_int (hY_exp_int.const_mul (4 * t ^ 2 / α ^ 2)) hpw
    have hlhs_eq : ∫ ω, (Real.exp (t * Y ω) - 1 - t * Y ω) ∂μ =
        ∫ ω, Real.exp (t * Y ω) ∂μ - 1 := by
      have h1 := integral_sub (μ := μ) (f := fun ω ↦ Real.exp (t * Y ω) - 1)
        (g := fun ω ↦ t * Y ω) ((hint_t t ht).sub (integrable_const 1)) (hY_int.const_mul t)
      have h2 := integral_sub (μ := μ) (f := fun ω ↦ Real.exp (t * Y ω))
        (g := fun _ ↦ (1 : ℝ)) (hint_t t ht) (integrable_const 1)
      rw [h1, h2, integral_const_mul, hY_mean, mul_zero, sub_zero, integral_const,
        probReal_univ, one_smul]
    rw [hlhs_eq, integral_const_mul] at hmono
    have hmul_M : (4 * t ^ 2 / α ^ 2) * ∫ ω, Real.exp (α * |Y ω|) ∂μ ≤
        (4 * M / α ^ 2) * t ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hM_ge (show 0 ≤ 4 * t ^ 2 / α ^ 2 by positivity)
      exact h1.trans_eq (by ring)
    rw [mgf]
    linarith
  have hexp_add : 1 + (4 * M / α ^ 2) * t ^ 2 ≤ Real.exp ((4 * M / α ^ 2) * t ^ 2) := by
    linarith [Real.add_one_le_exp ((4 * M / α ^ 2) * t ^ 2)]
  refine (hmgf_le_add.trans hexp_add).trans (Real.exp_le_exp.mpr ?_)
  rw [hv_coe]
  have hid : (8 * M / α ^ 2) * t ^ 2 / (2 * (1 - ((Real.toNNReal (2 / α) : ℝ≥0) : ℝ) * |t|)) =
      ((4 * M / α ^ 2) * t ^ 2) / (1 - ((Real.toNNReal (2 / α) : ℝ≥0) : ℝ) * |t|) := by
    field_simp [h1_sub.ne']; ring
  rw [hid, le_div_iff₀ h1_sub]
  nlinarith [show 0 ≤ (4 * M / α ^ 2) * t ^ 2 by positivity]

private theorem integrable_exp_mul_abs_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (htail : ∀ m : ℝ, 0 < m → μ.real {ω | m ≤ |X ω|} ≤ K * Real.exp (-c * m)) :
    Integrable (fun ω ↦ Real.exp ((c / 2) * |X ω|)) μ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨(hX.norm.const_mul (c / 2)).exp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
  let S : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) ≤ |X ω| ∧ |X ω| < (n : ℝ) + 1}
  have hmS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le measurable_const hX.norm).inter (measurableSet_lt hX.norm measurable_const)
  let term : ℕ → Ω → ℝ≥0∞ := fun n ↦
    (S n).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (c / 2 * ((n : ℝ) + 1))))
  have hle_sum (ω : Ω) : ENNReal.ofReal (Real.exp (c / 2 * |X ω|)) ≤ ∑' n : ℕ, term n ω := by
    let n₀ : ℕ := ⌊|X ω|⌋₊
    have hn₀ : ω ∈ S n₀ := ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
    calc ENNReal.ofReal (Real.exp (c / 2 * |X ω|))
        ≤ ENNReal.ofReal (Real.exp (c / 2 * ((n₀ : ℝ) + 1))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hn₀.2.le (by positivity)))
      _ = term n₀ ω :=
          (Set.indicator_of_mem hn₀
            (f := fun _ ↦ ENNReal.ofReal (Real.exp (c / 2 * ((n₀ : ℝ) + 1))))).symm
      _ ≤ ∑' n : ℕ, term n ω := le_tsum (fun n ↦ term n ω) n₀
  refine lt_of_le_of_lt (lintegral_mono hle_sum) ?_
  rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hmS n)).aemeasurable]
  have hterm (n : ℕ) :
      (∫⁻ ω, term n ω ∂μ) ≤ ENNReal.ofReal (K * Real.exp (c / 2) * (Real.exp (-c / 2)) ^ n) := by
    dsimp [term]
    rw [lintegral_indicator_const (hmS n)]
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_add, mul_one, pow_zero]
      calc ENNReal.ofReal (Real.exp (c / 2)) * μ (S 0)
          ≤ ENNReal.ofReal (Real.exp (c / 2)) * 1 := mul_le_mul_right prob_le_one _
        _ ≤ ENNReal.ofReal (K * Real.exp (c / 2)) := by
            rw [mul_one]
            exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Real.exp_nonneg _) hK)
    · have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hμ_le : μ (S (k + 1)) ≤ ENNReal.ofReal (K * Real.exp (-c * ((k + 1 : ℕ) : ℝ))) := by
        have hsub : S (k + 1) ⊆ {ω | ((k + 1 : ℕ) : ℝ) ≤ |X ω|} := fun _ h ↦ h.1
        calc μ (S (k + 1)) ≤ μ {ω | ((k + 1 : ℕ) : ℝ) ≤ |X ω|} := measure_mono hsub
          _ = ENNReal.ofReal (μ.real {ω | ((k + 1 : ℕ) : ℝ) ≤ |X ω|}) :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal (K * Real.exp (-c * ((k + 1 : ℕ) : ℝ))) :=
              ENNReal.ofReal_le_ofReal (htail _ hk_pos)
      calc ENNReal.ofReal (Real.exp (c / 2 * (((k + 1 : ℕ) : ℝ) + 1))) * μ (S (k + 1))
          ≤ ENNReal.ofReal (Real.exp (c / 2 * (((k + 1 : ℕ) : ℝ) + 1))) *
              ENNReal.ofReal (K * Real.exp (-c * ((k + 1 : ℕ) : ℝ))) :=
            mul_le_mul_right hμ_le _
        _ = ENNReal.ofReal (K * Real.exp (c / 2) * (Real.exp (-c / 2)) ^ (k + 1)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            congr 1
            rw [← Real.exp_nat_mul]
            have hexp_eq : Real.exp (c / 2 * (((k + 1 : ℕ) : ℝ) + 1)) *
                Real.exp (-c * ((k + 1 : ℕ) : ℝ)) =
                Real.exp (c / 2) * Real.exp (((k + 1 : ℕ) : ℝ) * (-c / 2)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
            calc Real.exp (c / 2 * (((k + 1 : ℕ) : ℝ) + 1)) *
                (K * Real.exp (-c * ((k + 1 : ℕ) : ℝ)))
                = K * (Real.exp (c / 2 * (((k + 1 : ℕ) : ℝ) + 1)) *
                    Real.exp (-c * ((k + 1 : ℕ) : ℝ))) := by ring
              _ = K * Real.exp (c / 2) * Real.exp (((k + 1 : ℕ) : ℝ) * (-c / 2)) := by
                  rw [hexp_eq]; ring
  refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
  have hsum : Summable (fun n : ℕ ↦ K * Real.exp (c / 2) * (Real.exp (-c / 2)) ^ n) :=
    Summable.mul_left _ (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

end SubGammaBridge

/-! ### Unconditional renewal consequences: SLLN, concentration, and linear-drift rays -/

section Consequences

variable {rate : ℝ} {σ : ℕ → ContactGraphicalSample ℤ → ℝ}
  {r : ℕ → ContactGraphicalSample ℤ → ℤ} {M : ℕ → ContactGraphicalSample ℤ → ℕ}
  {ν : Measure (ℝ × ℤ × ℕ)} {tailPrefactor tailRate edgeSpeed : ℝ}

/-- Conditional global-survival probability measure is a probability measure whenever
`IsKuczekRenewal` holds. -/
theorem IsKuczekRenewal.isProbabilityMeasure_cond
    (hK : IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed) :
    IsProbabilityMeasure
      ((contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]) := by
  refine cond_isProbabilityMeasure fun h0 ↦ ?_
  have hr := hK.1
  rw [Measure.real_def, h0, ENNReal.toReal_zero] at hr
  exact lt_irrefl 0 hr

/-- Almost surely under $\mathbb{P}(\cdot \mid S_{\mathrm{global}})$, $\sigma_n \ge n$ and
$|r_{n+1} - r_n| \le M_n$ for every $n \in \mathbb{N}$. -/
theorem IsKuczekRenewal.ae_natCast_le_sigma_and_abs_edgePos_sub_le
    (hK : IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed) :
    ∀ᵐ ω ∂((contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]),
      ∀ n : ℕ, (n : ℝ) ≤ σ n ω ∧ |(r (n + 1) ω : ℝ) - (r n ω : ℝ)| ≤ (M n ω : ℝ) := by
  filter_upwards [hK.2.2.2.2.2.2.2.1] with ω ⟨hσ0, _, hσ_step, _, hp, _, hexc, _⟩
  have hge (n : ℕ) : (n : ℝ) ≤ σ n ω := by
    induction n with
    | zero => simp [hσ0]
    | succ k ih => push_cast; linarith [hσ_step k]
  refine fun n ↦ ⟨hge n, ?_⟩
  have hle : σ n ω ≤ σ (n + 1) ω := by linarith [hσ_step n]
  have hnat := hexc n (σ (n + 1) ω) ⟨hle, le_rfl⟩ (r (n + 1) ω) (hp n)
  have hint : |(r (n + 1) ω - r n ω : ℤ)| ≤ (M n ω : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hnat
  exact_mod_cast hint

/-- Exponential tail bound for $\max(\sigma_1, M_1)$ deduced unconditionally from identical
distribution of $M_1$ and $M_0$ and the $(\sigma_1, M_0)$ tail bound. -/
theorem IsKuczekRenewal.tail_max_sigma_one_excursion_one
    (hK : IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed)
    {m : ℝ} (hm : 0 < m) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    P_cond.real {ω | m ≤ max (σ 1 ω) (M 1 ω : ℝ)} ≤
      2 * tailPrefactor * Real.exp (-tailRate * m) := by
  let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
  have : IsProbabilityMeasure P_cond := hK.isProbabilityMeasure_cond
  have hiid := hK.2.2.2.2.2.2.2.2.1
  have htail := hK.2.2.2.2.2.2.2.2.2.1
  have hid_M : IdentDistrib (fun ω ↦ (M 1 ω : ℝ)) (fun ω ↦ (M 0 ω : ℝ)) P_cond P_cond := by
    have hg : Measurable (fun p : ℝ × ℤ × ℕ ↦ (p.2.2 : ℝ)) :=
      (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (measurable_snd.comp measurable_snd)
    exact (hiid.identDistrib 1 0).comp hg
  have hsub : {ω : ContactGraphicalSample ℤ | m ≤ max (σ 1 ω) (M 1 ω : ℝ)} ⊆
      {ω | m ≤ σ 1 ω} ∪ {ω | m ≤ (M 1 ω : ℝ)} :=
    fun _ (hω : m ≤ max _ _) ↦ le_max_iff.mp hω
  have h1 : P_cond.real {ω | m ≤ σ 1 ω} ≤ tailPrefactor * Real.exp (-tailRate * m) :=
    (measureReal_mono (show {ω : ContactGraphicalSample ℤ | m ≤ σ 1 ω} ⊆
      {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} from
      fun _ hω ↦ Set.mem_ofPred_eq.mpr (le_max_of_le_left hω))).trans (htail m hm)
  have h2_0 : P_cond.real {ω | m ≤ (M 0 ω : ℝ)} ≤ tailPrefactor * Real.exp (-tailRate * m) :=
    (measureReal_mono (show {ω : ContactGraphicalSample ℤ | m ≤ (M 0 ω : ℝ)} ⊆
      {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} from
      fun _ hω ↦ Set.mem_ofPred_eq.mpr (le_max_of_le_right hω))).trans (htail m hm)
  have h2_eq : P_cond.real {ω | m ≤ (M 1 ω : ℝ)} = P_cond.real {ω | m ≤ (M 0 ω : ℝ)} := by
    rw [Measure.real_def, Measure.real_def]; congr 1
    exact hid_M.measure_mem_eq measurableSet_Ici
  calc P_cond.real {ω | m ≤ max (σ 1 ω) (M 1 ω : ℝ)}
      ≤ P_cond.real ({ω | m ≤ σ 1 ω} ∪ {ω | m ≤ (M 1 ω : ℝ)}) := measureReal_mono hsub
    _ ≤ P_cond.real {ω | m ≤ σ 1 ω} + P_cond.real {ω | m ≤ (M 1 ω : ℝ)} :=
        measureReal_union_le _ _
    _ ≤ tailPrefactor * Real.exp (-tailRate * m) + tailPrefactor * Real.exp (-tailRate * m) := by
        rw [h2_eq]; exact add_le_add h1 h2_0
    _ = 2 * tailPrefactor * Real.exp (-tailRate * m) := by ring

/-- All three coordinates $(\sigma_1 - \sigma_0,\, r_1 - r_0,\, M_0)$ of the Kuczek renewal
increment have finite exponential moments at scale `tailRate / 2` under the conditional
global-survival probability measure. -/
theorem IsKuczekRenewal.integrable_exp_mul_abs_step_coords
    (hK : IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    Integrable (fun ω ↦ Real.exp ((tailRate / 2) * |σ 1 ω - σ 0 ω|)) P_cond ∧
    Integrable (fun ω ↦ Real.exp ((tailRate / 2) * |(r 1 ω : ℝ) - (r 0 ω : ℝ)|)) P_cond ∧
    Integrable (fun ω ↦ Real.exp ((tailRate / 2) * |(M 0 ω : ℝ)|)) P_cond := by
  let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
  have : IsProbabilityMeasure P_cond := hK.isProbabilityMeasure_cond
  have hC : 1 ≤ tailPrefactor := hK.2.1
  have hc : 0 < tailRate := hK.2.2.1
  have hmσ := hK.2.2.2.2.1
  have hmr := hK.2.2.2.2.2.1
  have hmM := hK.2.2.2.2.2.2.1
  have hae := hK.2.2.2.2.2.2.2.1
  have htail := hK.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · refine integrable_exp_mul_abs_of_exp_tail ((hmσ 1).sub (hmσ 0)) hC hc fun m hm ↦ ?_
    have hae_sub : ({ω | m ≤ |σ 1 ω - σ 0 ω|} : Set (ContactGraphicalSample ℤ)) ≤ᵐ[P_cond]
        {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} := by
      filter_upwards [hae] with ω ⟨hs0, _, hstep, _⟩ hm_le
      have hs1 : 1 ≤ σ 1 ω := by linarith [hstep 0]
      have habs : |σ 1 ω - σ 0 ω| = σ 1 ω := by rw [hs0, sub_zero, abs_of_nonneg (by linarith)]
      rw [habs] at hm_le
      exact le_max_of_le_left hm_le
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)).trans (htail m hm)
  · have hm_rsub : Measurable (fun ω ↦ (r 1 ω : ℝ) - (r 0 ω : ℝ)) :=
      ((measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (hmr 1)).sub
        ((measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (hmr 0))
    refine integrable_exp_mul_abs_of_exp_tail hm_rsub hC hc fun m hm ↦ ?_
    have hae_sub : ({ω | m ≤ |(r 1 ω : ℝ) - (r 0 ω : ℝ)|} : Set (ContactGraphicalSample ℤ))
        ≤ᵐ[P_cond] {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} := by
      filter_upwards [hK.ae_natCast_le_sigma_and_abs_edgePos_sub_le] with ω hω hm_le
      exact le_max_of_le_right (hm_le.trans (hω 0).2)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)).trans (htail m hm)
  · have hm_M0 : Measurable (fun ω ↦ (M 0 ω : ℝ)) :=
      (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (hmM 0)
    refine integrable_exp_mul_abs_of_exp_tail hm_M0 hC hc fun m hm ↦ ?_
    have hsub : {ω : ContactGraphicalSample ℤ | m ≤ |(M 0 ω : ℝ)|} ⊆
        {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} := fun ω (hm_le : m ≤ _) ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)] at hm_le
      exact le_max_of_le_right hm_le
    exact (measureReal_mono hsub).trans (htail m hm)

/-- Conditional strong law of large numbers and positive spatial drift: setting
$a = \mathbb{E}[\sigma_1 - \sigma_0 \mid S_{\mathrm{global}}]$ and
$b = \mathbb{E}[r_1 - r_0 \mid S_{\mathrm{global}}]$, we have $a \ge 1$, $b = \alpha a > 0$, and
almost surely under $\mathbb{P}(\cdot \mid S_{\mathrm{global}})$ both $\sigma_n / n \to a$ and
$r_n / n \to b$. -/
theorem IsKuczekRenewal.exists_slln_pos_drift
    (hK : IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b = edgeSpeed * a ∧
      ∫ ω, (σ 1 ω - σ 0 ω) ∂P_cond = a ∧
      ∫ ω, ((r 1 ω : ℝ) - (r 0 ω : ℝ)) ∂P_cond = b ∧
      ∀ᵐ ω ∂P_cond,
        Tendsto (fun n : ℕ ↦ σ n ω / (n : ℝ)) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ ↦ (r n ω : ℝ) / (n : ℝ)) atTop (𝓝 b) := by
  let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
  have : IsProbabilityMeasure P_cond := hK.isProbabilityMeasure_cond
  obtain ⟨hexp₁, hexp₂, _⟩ := hK.integrable_exp_mul_abs_step_coords
  have hα : 0 < tailRate / 2 := half_pos hK.2.2.1
  have hiid := hK.2.2.2.2.2.2.2.2.1
  let g₁ : ℝ × ℤ × ℕ → ℝ := fun p ↦ p.1
  let g₂ : ℝ × ℤ × ℕ → ℝ := fun p ↦ (p.2.1 : ℝ)
  have hg₁ : Measurable g₁ := measurable_fst
  have hg₂ : Measurable g₂ :=
    (measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (measurable_fst.comp measurable_snd)
  have hiid₁ := hiid.comp_measurable hg₁
  have hiid₂ := hiid.comp_measurable hg₂
  let X₁ : ℕ → ContactGraphicalSample ℤ → ℝ := fun k ↦ g₁ ∘ kuczekStepVec σ r M k
  let X₂ : ℕ → ContactGraphicalSample ℤ → ℝ := fun k ↦ g₂ ∘ kuczekStepVec σ r M k
  have hint₁ : Integrable (X₁ 0) P_cond := by
    refine (hexp₁.div_const (tailRate / 2)).mono' (hiid₁.measurable 0).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, le_div_iff₀ hα]
    have h1 := Real.add_one_le_exp ((tailRate / 2) * |σ 1 ω - σ 0 ω|)
    dsimp [X₁, g₁, kuczekStepVec]; linarith
  have hint₂ : Integrable (X₂ 0) P_cond := by
    refine (hexp₂.div_const (tailRate / 2)).mono' (hiid₂.measurable 0).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, le_div_iff₀ hα]
    have h1 := Real.add_one_le_exp ((tailRate / 2) * |(r 1 ω : ℝ) - (r 0 ω : ℝ)|)
    dsimp [X₂, g₂, kuczekStepVec]; push_cast; linarith
  let a : ℝ := ∫ ω, X₁ 0 ω ∂P_cond
  let b : ℝ := ∫ ω, X₂ 0 ω ∂P_cond
  have ha_ge : 1 ≤ a := by
    have h1 : ∫ _ : ContactGraphicalSample ℤ, (1 : ℝ) ∂P_cond ≤ ∫ ω, X₁ 0 ω ∂P_cond := by
      refine integral_mono_ae (integrable_const 1) hint₁ ?_
      filter_upwards [hK.2.2.2.2.2.2.2.1] with ω ⟨_, _, hstep, _⟩
      dsimp [X₁, g₁, kuczekStepVec]; linarith [hstep 0]
    simpa [a] using h1
  have hslln₁ := strong_law_ae_real X₁ hint₁
    (fun _ _ hij ↦ hiid₁.iIndepFun.indepFun hij) (fun i ↦ hiid₁.identDistrib i 0)
  have hslln₂ := strong_law_ae_real X₂ hint₂
    (fun _ _ hij ↦ hiid₂.iIndepFun.indepFun hij) (fun i ↦ hiid₂.identDistrib i 0)
  have hae_lim : ∀ᵐ ω ∂P_cond,
      Tendsto (fun n : ℕ ↦ σ n ω / (n : ℝ)) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ ↦ (r n ω : ℝ) / (n : ℝ)) atTop (𝓝 b) := by
    filter_upwards [hK.2.2.2.2.2.2.2.1, hslln₁, hslln₂] with ω ⟨hs0, he0, _⟩ h1 h2
    have htel₁ (n : ℕ) : ∑ i ∈ range n, X₁ i ω = σ n ω := by
      induction n with
      | zero => simp [hs0]
      | succ k ih => rw [sum_range_succ, ih]; dsimp [X₁, g₁, kuczekStepVec]; ring
    have htel₂ (n : ℕ) : ∑ i ∈ range n, X₂ i ω = (r n ω : ℝ) := by
      induction n with
      | zero => simp [he0]
      | succ k ih => rw [sum_range_succ, ih]; dsimp [X₂, g₂, kuczekStepVec]; push_cast; ring
    exact ⟨by simpa [htel₁] using h1, by simpa [htel₂] using h2⟩
  have hae_all : ∀ᵐ ω ∂P_cond,
      (∀ n : ℕ, (n : ℝ) ≤ σ n ω) ∧
      (∀ n : ℕ, r n ω = contactRightEdge rate (σ n ω) ω) ∧
      Tendsto (fun n : ℕ ↦ σ n ω / (n : ℝ)) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ ↦ (r n ω : ℝ) / (n : ℝ)) atTop (𝓝 b) ∧
      Tendsto (fun t : ℝ ↦ (contactRightEdge rate t ω : ℝ) / t) atTop (𝓝 edgeSpeed) := by
    filter_upwards [hK.ae_natCast_le_sigma_and_abs_edgePos_sub_le, hK.2.2.2.2.2.2.2.1,
      hae_lim, hK.2.2.2.2.2.2.2.2.2.2] with ω hge ⟨_, _, _, hedge, _⟩ hlim hsp
      using ⟨fun n ↦ (hge n).1, hedge, hlim.1, hlim.2, hsp⟩
  obtain ⟨ω₀, hσ_ge, hedge, hσ_lim, hr_lim, hspeed⟩ := hae_all.exists
  have hσ_atTop : Tendsto (fun n : ℕ ↦ σ n ω₀) atTop atTop :=
    tendsto_atTop_mono hσ_ge (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcomp_speed : Tendsto (fun n : ℕ ↦ (r n ω₀ : ℝ) / σ n ω₀) atTop (𝓝 edgeSpeed) :=
    (hspeed.comp hσ_atTop).congr fun n ↦ by dsimp; rw [← hedge n]
  have hprod_lim : Tendsto (fun n : ℕ ↦ ((r n ω₀ : ℝ) / σ n ω₀) * (σ n ω₀ / (n : ℝ)))
      atTop (𝓝 (edgeSpeed * a)) := hcomp_speed.mul hσ_lim
  have hev_eq : (fun n : ℕ ↦ ((r n ω₀ : ℝ) / σ n ω₀) * (σ n ω₀ / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ ↦ (r n ω₀ : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hσ_pos : 0 < σ n ω₀ := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith [hσ_ge n]
    field_simp [hσ_pos.ne']
  have hb_eq : b = edgeSpeed * a := tendsto_nhds_unique hr_lim (hprod_lim.congr' hev_eq)
  have hb_pos : 0 < b := hb_eq ▸ mul_pos hK.2.2.2.1 (zero_lt_one.trans_le ha_ge)
  refine ⟨a, b, ha_ge, hb_pos, hb_eq, rfl, ?_, hae_lim⟩
  dsimp [b, X₂, g₂, kuczekStepVec]
  congr 1; ext ω; push_cast; rfl

private theorem subGamma_linear_rate_le {u w v c : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (hw : 0 < w) (hv : 0 ≤ v) (hc : 0 < c) (hn : 1 ≤ n) :
    (w / (2 * (v + c * w))) * u + (w ^ 2 / (2 * (v + c * w))) * (n : ℝ) ≤
      (u + w * (n : ℝ)) ^ 2 / (2 * ((n : ℝ) * v + c * (u + w * (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden1 : 0 < 2 * (v + c * w) := by positivity
  have hden2 : 0 < 2 * ((n : ℝ) * v + c * (u + w * (n : ℝ))) := by positivity
  have hlhs : (w / (2 * (v + c * w))) * u + (w ^ 2 / (2 * (v + c * w))) * (n : ℝ) =
      (w * (u + w * (n : ℝ))) / (2 * (v + c * w)) := by ring
  rw [hlhs, div_le_div_iff₀ hden1 hden2]
  have hdiff : 0 ≤ 2 * u * v * (u + w * (n : ℝ)) := by positivity
  nlinarith

private theorem hasTwoSidedSubGammaMGF_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y₀ Y₁ : Ω → ℝ} {v sc : ℝ≥0}
    (h0 : HasTwoSidedSubGammaMGF Y₀ v sc μ) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hid : IdentDistrib Y₁ Y₀ μ μ) : HasTwoSidedSubGammaMGF Y₁ v sc μ := by
  have hmap : Measure.map Y₁ μ = Measure.map Y₀ μ := hid.map_eq
  rw [hasTwoSidedSubGammaMGF_iff_abs] at h0 ⊢
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1' : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (Measure.map Y₀ μ) :=
      (integrable_map_measure (by fun_prop) hY₀.aemeasurable).mpr (h0.1 t ht)
    rw [← hmap] at h1'
    exact (integrable_map_measure (by fun_prop) hY₁.aemeasurable).mp h1'
  · have heq : mgf Y₁ μ t = mgf Y₀ μ t :=
      (hid.comp (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (t * x))).integral_eq
    rw [heq]; exact h0.2 t ht

private theorem measureReal_abs_sum_ge_le_exp_linear {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {v sc : ℝ≥0}
    (hind : iIndepFun Y μ) (hsg : ∀ i, HasTwoSidedSubGammaMGF (Y i) v sc μ)
    (hsc : (0 : ℝ) < (sc : ℝ)) {u w c_z z γ : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (hw : 0 < w) (hn : 1 ≤ n)
    (hcz : c_z * z ≤ (w / (2 * ((v : ℝ) + (sc : ℝ) * w))) * u)
    (hγ : γ ≤ w ^ 2 / (2 * ((v : ℝ) + (sc : ℝ) * w))) :
    μ.real {ω | u + w * (n : ℝ) ≤ |∑ i ∈ range n, Y i ω|} ≤
      2 * Real.exp (-c_z * z) * (Real.exp (-γ)) ^ n := by
  have hsg_sum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind (s := range n)
    (v := fun _ ↦ v) (c := fun _ ↦ sc) fun i _ ↦ hsg i
  have hsup_eq : (range n).sup (fun _ ↦ sc) = sc :=
    le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
      (Finset.le_sup (f := fun _ ↦ sc) (mem_range.mpr hn))
  have hsum_v : (∑ _ ∈ range n, v) = n • v := by rw [sum_const, card_range]
  rw [hsup_eq, hsum_v] at hsg_sum
  have htail := hsg_sum.measureReal_abs_ge_le (t := u + w * (n : ℝ)) (by positivity)
  have hrate := subGamma_linear_rate_le hu hw (NNReal.coe_nonneg v) hsc hn
  refine htail.trans ?_
  have hpow : 2 * Real.exp (-c_z * z) * (Real.exp (-γ)) ^ n =
      2 * Real.exp (-c_z * z + (n : ℝ) * (-γ)) := by
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  rw [hpow]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hcoe_v : ((n • v : ℝ≥0) : ℝ) = (n : ℝ) * (v : ℝ) := by simp [nsmul_eq_mul]
  have hγ_le := mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg n)
  rw [hcoe_v, neg_div]
  linarith

private theorem measureReal_le_of_ae_iUnion_geom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Fail : Set Ω} {B : ℕ → Set Ω} {K q : ℝ}
    (hK : 0 ≤ K) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcov : Fail ≤ᵐ[μ] ⋃ n : ℕ, B n) (hB : ∀ n : ℕ, μ.real (B n) ≤ K * q ^ n) :
    μ.real Fail ≤ K * (1 - q)⁻¹ := by
  have hterm (n : ℕ) : μ (B n) ≤ ENNReal.ofReal (K * q ^ n) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hsum : Summable (fun n : ℕ ↦ K * q ^ n) :=
    Summable.mul_left _ (summable_geometric_of_lt_one hq0 hq1)
  have htsum : (∑' n : ℕ, K * q ^ n) = K * (1 - q)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hmeas : μ Fail ≤ ENNReal.ofReal (K * (1 - q)⁻¹) :=
    calc μ Fail ≤ μ (⋃ n : ℕ, B n) := measure_mono_ae hcov
      _ ≤ ∑' n : ℕ, μ (B n) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (K * q ^ n) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (K * (1 - q)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, htsum]
  have hS : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hq1.le)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hK hS))

private theorem exists_subGamma_centered_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {ν : Measure ℝ} {α m : ℝ}
    (hiid : IsIIDSample X ν μ) (hα : 0 < α)
    (hexp : Integrable (fun ω ↦ Real.exp (α * |X 0 ω|)) μ) (hmean : ∫ ω, X 0 ω ∂μ = m) :
    ∃ v : ℝ≥0, ∀ i, HasTwoSidedSubGammaMGF (fun ω ↦ X i ω - m) v (Real.toNNReal (2 / α)) μ := by
  have hsg0 := hasTwoSidedSubGammaMGF_sub_of_integrable_exp_mul_abs (hiid.measurable 0) hα hexp
  refine ⟨_, fun i ↦ hasTwoSidedSubGammaMGF_of_identDistrib
    (hsg0.congr (.of_forall fun ω ↦ by rw [hmean]; rfl))
    ((hiid.measurable 0).sub measurable_const) ((hiid.measurable i).sub measurable_const)
    ((hiid.identDistrib i 0).comp (measurable_id.sub measurable_const))⟩

private theorem sum_succ_sub_sub_const_eq (f : ℕ → ℝ) (h0 : f 0 = 0) (m : ℕ) (c : ℝ) :
    ∑ i ∈ range m, (f (i + 1) - f i - c) = f m - (m : ℝ) * c := by
  induction m with
  | zero => simp [h0]
  | succ j ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem exists_half_rate_exp_bound {F : ℝ → ℝ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hmain : ∀ z > 0, F z ≤ C * Real.exp (-c * z)) :
    ∃ z₀ > 0, ∀ z ≥ z₀, F z ≤ Real.exp (-(c / 2) * z) := by
  refine ⟨max 1 (2 * Real.log (C + 1) / c), lt_max_of_lt_left zero_lt_one, fun z hz ↦ ?_⟩
  refine (hmain z ((lt_max_of_lt_left zero_lt_one).trans_le hz)).trans ?_
  have hmul : Real.log (C + 1) ≤ (c / 2) * z := by
    have := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hz); linarith
  have hC_le : C ≤ Real.exp ((c / 2) * z) := by
    have := Real.exp_le_exp.mpr hmul; rw [Real.exp_log (by positivity)] at this; linarith
  calc C * Real.exp (-c * z)
      ≤ Real.exp ((c / 2) * z) * Real.exp (-c * z) :=
        mul_le_mul_of_nonneg_right hC_le (Real.exp_nonneg _)
    _ = Real.exp (-(c / 2) * z) := by rw [← Real.exp_add]; congr 1; ring

private theorem measureReal_bad_excursion_le
    {rate tailPrefactor tailRate edgeSpeed b z c_z γ : ℝ}
    {σ : ℕ → ContactGraphicalSample ℤ → ℝ}
    {r : ℕ → ContactGraphicalSample ℤ → ℤ}
    {M : ℕ → ContactGraphicalSample ℤ → ℕ} {ν : Measure (ℝ × ℤ × ℕ)}
    (hK : IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed)
    (hb : 0 < b) (hz : 0 < z) (hc : c_z ≤ tailRate / 3) (hγ : γ ≤ tailRate * b / 4) (n : ℕ) :
    ((contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]).real
      {ω | b * (n : ℝ) / 4 + z / 3 < (M n ω : ℝ)} ≤
      tailPrefactor * Real.exp (-c_z * z) * (Real.exp (-γ)) ^ n := by
  let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
  let m_thr : ℝ := b * (n : ℝ) / 4 + z / 3
  have hC_pos0 : 0 < tailPrefactor := zero_lt_one.trans_le hK.2.1
  have hid_M : IdentDistrib (fun ω ↦ (M n ω : ℝ)) (fun ω ↦ (M 0 ω : ℝ)) P_cond P_cond :=
    (hK.2.2.2.2.2.2.2.2.1.identDistrib n 0).comp
      ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (measurable_snd.comp measurable_snd))
  have heq_n : P_cond.real {ω | m_thr < (M n ω : ℝ)} = P_cond.real {ω | m_thr < (M 0 ω : ℝ)} := by
    rw [Measure.real_def, Measure.real_def]; congr 1
    exact hid_M.measure_mem_eq measurableSet_Ioi
  rw [heq_n]
  refine ((measureReal_mono (show {ω : ContactGraphicalSample ℤ | m_thr < (M 0 ω : ℝ)} ⊆
      {ω | m_thr ≤ max (σ 1 ω) (M 0 ω : ℝ)} from
      fun _ h ↦ Set.mem_ofPred_eq.mpr (le_max_of_le_right (Set.mem_ofPred_eq.mp h).le))).trans
    (hK.2.2.2.2.2.2.2.2.2.1 m_thr (by dsimp [m_thr]; positivity))).trans ?_
  rw [show tailPrefactor * Real.exp (-c_z * z) * (Real.exp (-γ)) ^ n =
      tailPrefactor * Real.exp (-c_z * z + (n : ℝ) * (-γ)) by
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos0.le
  have hm1 := mul_le_mul_of_nonneg_right hc hz.le
  have hm2 := mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg n)
  dsimp [m_thr]; linarith

/-- Unconditional sub-gamma Cramér–Chernoff joint large-deviation bound for Kuczek's renewal
random walks across all $n \in \mathbb{N}$ simultaneously. -/
theorem IsKuczekRenewal.exists_joint_renewal_deviation_bound
    (hK : IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    ∃ a b C c : ℝ, 1 ≤ a ∧ 0 < b ∧ 0 < C ∧ 0 < c ∧
      (∀ z > 0,
        P_cond.real {ω | ¬ (∀ n : ℕ,
          b * (n : ℝ) / 2 - z / 3 ≤ (r n ω : ℝ) ∧
          (M n ω : ℝ) ≤ b * (n : ℝ) / 4 + z / 3 ∧
          σ n ω ≤ 2 * a * ((n : ℝ) - 1 + 4 * z / (3 * b)))} ≤
          C * Real.exp (-c * z)) ∧
      (∃ z₀ > 0, ∀ z ≥ z₀,
        P_cond.real {ω | ¬ (∀ n : ℕ,
          b * (n : ℝ) / 2 - z / 3 ≤ (r n ω : ℝ) ∧
          (M n ω : ℝ) ≤ b * (n : ℝ) / 4 + z / 3 ∧
          σ n ω ≤ 2 * a * ((n : ℝ) - 1 + 4 * z / (3 * b)))} ≤
          Real.exp (-(c / 2) * z)) := by
  let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
  have : IsProbabilityMeasure P_cond := hK.isProbabilityMeasure_cond
  obtain ⟨hexp₁, hexp₂, _⟩ := hK.integrable_exp_mul_abs_step_coords
  obtain ⟨a, b, ha_ge, hb_pos, _, ha_mean, hb_mean, _⟩ := hK.exists_slln_pos_drift
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge
  have hC_pos0 : 0 < tailPrefactor := zero_lt_one.trans_le hK.2.1
  have htr : 0 < tailRate := hK.2.2.1
  have hα : 0 < tailRate / 2 := half_pos htr
  have hiid := hK.2.2.2.2.2.2.2.2.1
  let g₁ : ℝ × ℤ × ℕ → ℝ := fun p ↦ p.1
  let g₂ : ℝ × ℤ × ℕ → ℝ := fun p ↦ (p.2.1 : ℝ)
  have hiid₁ := hiid.comp_measurable (measurable_fst : Measurable g₁)
  have hiid₂ := hiid.comp_measurable
    ((measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (measurable_fst.comp measurable_snd))
  let Y₁ : ℕ → ContactGraphicalSample ℤ → ℝ := fun i ω ↦ (g₁ ∘ kuczekStepVec σ r M i) ω - a
  let Y₂ : ℕ → ContactGraphicalSample ℤ → ℝ := fun i ω ↦ (g₂ ∘ kuczekStepVec σ r M i) ω - b
  have hind₁ : iIndepFun Y₁ P_cond :=
    hiid₁.iIndepFun.comp (fun _ x ↦ x - a) fun _ ↦ measurable_id.sub measurable_const
  have hind₂ : iIndepFun Y₂ P_cond :=
    hiid₂.iIndepFun.comp (fun _ x ↦ x - b) fun _ ↦ measurable_id.sub measurable_const
  let sc : ℝ≥0 := Real.toNNReal (2 / (tailRate / 2))
  have hsc_pos : (0 : ℝ) < (sc : ℝ) := lt_max_of_lt_left (by positivity)
  obtain ⟨v₁, hsg₁_i⟩ := exists_subGamma_centered_iid hiid₁ hα hexp₁ ha_mean
  obtain ⟨v₂, hsg₂_i⟩ := exists_subGamma_centered_iid hiid₂ hα
    (by simpa [g₂, kuczekStepVec, Int.cast_sub] using hexp₂)
    (by simpa [g₂, kuczekStepVec, Int.cast_sub] using hb_mean)
  let γ₁ : ℝ := a ^ 2 / (2 * ((v₁ : ℝ) + (sc : ℝ) * a))
  let γ₂ : ℝ := (b / 2) ^ 2 / (2 * ((v₂ : ℝ) + (sc : ℝ) * (b / 2)))
  let γ : ℝ := min γ₁ (min γ₂ (tailRate * b / 4))
  have hγ : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let κ₁ : ℝ := (a / (2 * ((v₁ : ℝ) + (sc : ℝ) * a))) * (2 * a / (3 * b))
  let κ₂ : ℝ := ((b / 2) / (2 * ((v₂ : ℝ) + (sc : ℝ) * (b / 2)))) * (1 / 3)
  let c_z : ℝ := min κ₁ (min κ₂ (tailRate / 3))
  have hc_z : 0 < c_z := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let q_geom : ℝ := Real.exp (-γ)
  have hq_lt1 : q_geom < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  let C_tot : ℝ := max ((4 + tailPrefactor) * (1 - q_geom)⁻¹) (Real.exp (c_z * b))
  have hC_pos : 0 < C_tot := lt_max_of_lt_left (mul_pos (by positivity)
    (inv_pos.mpr (sub_pos.mpr hq_lt1)))
  have hmain (z : ℝ) (hz : 0 < z) :
      P_cond.real {ω | ¬ (∀ n : ℕ,
        b * (n : ℝ) / 2 - z / 3 ≤ (r n ω : ℝ) ∧
        (M n ω : ℝ) ≤ b * (n : ℝ) / 4 + z / 3 ∧
        σ n ω ≤ 2 * a * ((n : ℝ) - 1 + 4 * z / (3 * b)))} ≤
        C_tot * Real.exp (-c_z * z) := by
    by_cases hzb : z < b
    · refine (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)).trans ?_
      have hexp1 : 1 ≤ Real.exp (c_z * b) * Real.exp (-c_z * z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      exact hexp1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
    · push Not at hzb
      let Bad₁ (n : ℕ) := {ω | σ 0 ω = 0 ∧ 2 * a * ((n : ℝ) - 1 + 4 * z / (3 * b)) < σ n ω}
      let Bad₂ (n : ℕ) := {ω | r 0 ω = 0 ∧ (r n ω : ℝ) < b * (n : ℝ) / 2 - z / 3}
      let Bad₃ (n : ℕ) := {ω | b * (n : ℝ) / 4 + z / 3 < (M n ω : ℝ)}
      have hae_cov : {ω | ¬ (∀ n : ℕ, b * (n : ℝ) / 2 - z / 3 ≤ (r n ω : ℝ) ∧
          (M n ω : ℝ) ≤ b * (n : ℝ) / 4 + z / 3 ∧
          σ n ω ≤ 2 * a * ((n : ℝ) - 1 + 4 * z / (3 * b)))} ≤ᵐ[P_cond]
          ⋃ n : ℕ, (Bad₁ n ∪ Bad₂ n ∪ Bad₃ n) := by
        filter_upwards [hK.2.2.2.2.2.2.2.1] with ω ⟨hs0, he0, _⟩ (hfail : ¬ ∀ n : ℕ, _)
        push Not at hfail; rcases hfail with ⟨n, hn⟩
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        by_cases h1 : b * (n : ℝ) / 2 - z / 3 ≤ (r n ω : ℝ)
        · by_cases h2 : (M n ω : ℝ) ≤ b * (n : ℝ) / 4 + z / 3
          · exact Or.inl (Or.inl ⟨hs0, hn h1 h2⟩)
          · exact Or.inr (lt_of_not_ge h2)
        · exact Or.inl (Or.inr ⟨he0, lt_of_not_ge h1⟩)
      have hB₁ (n : ℕ) : P_cond.real (Bad₁ n) ≤ 2 * Real.exp (-c_z * z) * q_geom ^ n := by
        rcases n with _ | k
        · have hemp : Bad₁ 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hs0, hω⟩ ↦ by
            rw [hs0, Nat.cast_zero, zero_sub] at hω
            have : 1 ≤ 4 * z / (3 * b) := by rw [le_div_iff₀ (by positivity)]; linarith
            nlinarith
          rw [hemp, measureReal_empty]; positivity
        · have hsub : Bad₁ (k + 1) ⊆
              {ω | (2 * a / (3 * b)) * z + a * ((k + 1 : ℕ) : ℝ) ≤
                |∑ i ∈ range (k + 1), Y₁ i ω|} := by
            intro ω ⟨hs0, hω⟩
            have hsum_eq : ∑ i ∈ range (k + 1), Y₁ i ω = σ (k + 1) ω - ((k + 1 : ℕ) : ℝ) * a :=
              sum_succ_sub_sub_const_eq (fun i ↦ σ i ω) hs0 (k + 1) a
            rw [Set.mem_ofPred_eq, hsum_eq]
            have h4 : z / (3 * b) ≤ 4 * z / (3 * b) - 1 := by
              have hdiv : 1 ≤ z / b := (one_le_div hb_pos).mpr hzb
              have hid : 4 * z / (3 * b) - z / (3 * b) = z / b := by field_simp [hb_pos.ne']; ring
              linarith
            have hmul_a := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 * a by positivity)
            have hmul_eq : (2 * a / (3 * b)) * z = 2 * a * (z / (3 * b)) := by ring
            exact (show (2 * a / (3 * b)) * z + a * ((k + 1 : ℕ) : ℝ) ≤
              σ (k + 1) ω - ((k + 1 : ℕ) : ℝ) * a by linarith).trans (le_abs_self _)
          refine (measureReal_mono hsub).trans (measureReal_abs_sum_ge_le_exp_linear hind₁ hsg₁_i
            hsc_pos (by positivity) ha_pos (Nat.succ_pos k) ?_ (min_le_left _ _))
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _ : c_z ≤ κ₁) hz.le).trans_eq
            (by dsimp [κ₁, sc]; ring)
      have hB₂ (n : ℕ) : P_cond.real (Bad₂ n) ≤ 2 * Real.exp (-c_z * z) * q_geom ^ n := by
        rcases n with _ | k
        · have hemp : Bad₂ 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨he0, hlt⟩ ↦ by
            rw [he0, Int.cast_zero, Nat.cast_zero, mul_zero, zero_div, zero_sub] at hlt; linarith
          rw [hemp, measureReal_empty]; positivity
        · have hsub : Bad₂ (k + 1) ⊆
              {ω | (1 / 3) * z + (b / 2) * ((k + 1 : ℕ) : ℝ) ≤
                |∑ i ∈ range (k + 1), Y₂ i ω|} := by
            intro ω ⟨he0, hlt⟩
            have hsum_eq :
                ∑ i ∈ range (k + 1), Y₂ i ω = (r (k + 1) ω : ℝ) - ((k + 1 : ℕ) : ℝ) * b := by
              simpa [Y₂, g₂, kuczekStepVec, Int.cast_sub] using
                sum_succ_sub_sub_const_eq (fun i ↦ (r i ω : ℝ)) (by exact_mod_cast he0) (k + 1) b
            rw [Set.mem_ofPred_eq, hsum_eq]
            exact (show (1 / 3) * z + (b / 2) * ((k + 1 : ℕ) : ℝ) ≤
              -((r (k + 1) ω : ℝ) - ((k + 1 : ℕ) : ℝ) * b) by linarith).trans (neg_le_abs _)
          refine (measureReal_mono hsub).trans (measureReal_abs_sum_ge_le_exp_linear hind₂ hsg₂_i
            hsc_pos (by positivity) (half_pos hb_pos) (Nat.succ_pos k) ?_
            ((min_le_right _ _).trans (min_le_left _ _)))
          exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
            hz.le).trans_eq (by dsimp [κ₂, sc]; ring)
      have hB₃ (n : ℕ) : P_cond.real (Bad₃ n) ≤ tailPrefactor * Real.exp (-c_z * z) * q_geom ^ n :=
        measureReal_bad_excursion_le hK hb_pos hz ((min_le_right _ _).trans (min_le_right _ _))
          ((min_le_right _ _).trans (min_le_right _ _)) n
      have hreal_le := measureReal_le_of_ae_iUnion_geom
        (K := (4 + tailPrefactor) * Real.exp (-c_z * z)) (by positivity) (Real.exp_nonneg _) hq_lt1
        hae_cov fun n ↦ by
          have hu12 := measureReal_union_le (μ := P_cond) (Bad₁ n) (Bad₂ n)
          have hu123 := measureReal_union_le (μ := P_cond) (Bad₁ n ∪ Bad₂ n) (Bad₃ n)
          linarith [hB₁ n, hB₂ n, hB₃ n]
      exact hreal_le.trans (by
        rw [show (4 + tailPrefactor) * Real.exp (-c_z * z) * (1 - q_geom)⁻¹ =
            ((4 + tailPrefactor) * (1 - q_geom)⁻¹) * Real.exp (-c_z * z) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  exact ⟨a, b, C_tot, c_z, ha_ge, hb_pos, hC_pos, hc_z, hmain,
    exists_half_rate_exp_bound hC_pos hc_z hmain⟩

/-- High-probability continuous-time linear-drift `IsInfectionRay` conditioned on global survival:
there exist $c > 0$ and $z_0 > 0$ such that for every $z \ge z_0$, with conditional probability
strictly exceeding $1 - e^{-c z}$, there is an infection ray $\gamma : \mathbb{R} \to \mathbb{Z}$
with $\gamma(0) = 0$ and $\gamma(t) \ge c t - z$ for all $t \ge 0$. -/
theorem IsKuczekRenewal.exists_linear_drift_infection_ray
    (hK : IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    ∃ c > 0, ∃ z₀ > 0, ∀ z ≥ z₀,
      1 - Real.exp (-c * z) <
        P_cond.real {ω | ∃ γ : ℝ → ℤ,
          IsInfectionRay intLineGraph rate (canonicalHarrisEnv rate ω) γ ∧
          γ 0 = 0 ∧ ∀ t ≥ (0 : ℝ), c * t - z ≤ (γ t : ℝ)} := by
  let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
  have : IsProbabilityMeasure P_cond := hK.isProbabilityMeasure_cond
  obtain ⟨a, b, _, c_dev, ha_ge, hb_pos, _, hc_dev, _, z₀, hz₀_pos, hdev⟩ :=
    hK.exists_joint_renewal_deviation_bound
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge
  let c : ℝ := min (c_dev / 4) (b / (8 * a))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hae_ns : ∀ᵐ ω ∂P_cond,
      ∀ (t : ℝ) (u₁ v₁ u₂ v₂ : ℤ),
        (canonicalHarrisEnv rate ω).HasActiveArrow intLineGraph rate u₁ v₁ t →
        (canonicalHarrisEnv rate ω).HasActiveArrow intLineGraph rate u₂ v₂ t →
        u₁ = u₂ ∧ v₁ = v₂ :=
    cond_absolutelyContinuous
      ((ae_noSimultaneousArrows_canonicalHarrisEnv intLineGraph rate).mono fun _ h ↦ h.2)
  let Good : Set (ContactGraphicalSample ℤ) :=
    {ω |
      (∀ (t : ℝ) (u₁ v₁ u₂ v₂ : ℤ),
        (canonicalHarrisEnv rate ω).HasActiveArrow intLineGraph rate u₁ v₁ t →
        (canonicalHarrisEnv rate ω).HasActiveArrow intLineGraph rate u₂ v₂ t →
        u₁ = u₂ ∧ v₁ = v₂) ∧
      σ 0 ω = 0 ∧
      r 0 ω = 0 ∧
      (∀ n : ℕ, σ n ω + 1 ≤ σ (n + 1) ω) ∧
      (∀ n : ℕ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
          (σ n ω) (r n ω) (σ (n + 1) ω) (r (n + 1) ω)) ∧
      (∀ n : ℕ, ∀ w : ℤ,
        ¬ (canonicalHarrisEnv rate ω).HasActiveArrow intLineGraph rate (r n ω) w (σ n ω)) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (σ n ω) (σ (n + 1) ω), ∀ x : ℤ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (σ n ω) (r n ω) t x →
        (x - r n ω).natAbs ≤ M n ω)}
  have hae_Good : ∀ᵐ ω ∂P_cond, ω ∈ Good := by
    filter_upwards [hae_ns, hK.2.2.2.2.2.2.2.1] with ω hns
      ⟨hs0, he0, hstep, _, hp, hno, hexc, _⟩
    exact ⟨hns, hs0, he0, hstep, hp, hno, hexc⟩
  refine ⟨c, hc_pos, z₀, hz₀_pos, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := hz₀_pos.trans_le hz
  let WalkOk : Set (ContactGraphicalSample ℤ) :=
    {ω | ∀ n : ℕ,
      b * (n : ℝ) / 2 - z / 3 ≤ (r n ω : ℝ) ∧
      (M n ω : ℝ) ≤ b * (n : ℝ) / 4 + z / 3 ∧
      σ n ω ≤ 2 * a * ((n : ℝ) - 1 + 4 * z / (3 * b))}
  have hm_WalkOk : MeasurableSet WalkOk := by
    have hW_eq : WalkOk = ⋂ n : ℕ, {ω |
        b * (n : ℝ) / 2 - z / 3 ≤ (r n ω : ℝ) ∧
        (M n ω : ℝ) ≤ b * (n : ℝ) / 4 + z / 3 ∧
        σ n ω ≤ 2 * a * ((n : ℝ) - 1 + 4 * z / (3 * b))} := by ext ω; simp [WalkOk]
    rw [hW_eq]
    refine MeasurableSet.iInter fun n ↦ ?_
    have hm1 : MeasurableSet {ω | b * (n : ℝ) / 2 - z / 3 ≤ (r n ω : ℝ)} :=
      measurableSet_le measurable_const
        ((measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp (hK.2.2.2.2.2.1 n))
    have hm2 : MeasurableSet {ω | (M n ω : ℝ) ≤ b * (n : ℝ) / 4 + z / 3} :=
      measurableSet_le
        ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (hK.2.2.2.2.2.2.1 n))
        measurable_const
    have hm3 : MeasurableSet {ω | σ n ω ≤ 2 * a * ((n : ℝ) - 1 + 4 * z / (3 * b))} :=
      measurableSet_le (hK.2.2.2.2.1 n) measurable_const
    exact hm1.inter (hm2.inter hm3)
  have hcompl_prob : 1 - Real.exp (-c * z) < P_cond.real WalkOk := by
    have hfail : P_cond.real WalkOkᶜ ≤ Real.exp (-(c_dev / 2) * z) := hdev z hz
    have hcompl_eq : P_cond.real WalkOk = 1 - P_cond.real WalkOkᶜ := by
      have h := probReal_compl_eq_one_sub (μ := P_cond) hm_WalkOk; linarith
    have hexp_lt : Real.exp (-(c_dev / 2) * z) < Real.exp (-c * z) := by
      refine Real.exp_lt_exp.mpr ?_
      have hc_lt : c < c_dev / 2 := (min_le_left _ _).trans_lt (by linarith)
      nlinarith
    linarith
  have hae_eq : P_cond (Good ∩ WalkOk) = P_cond WalkOk := by
    refine measure_congr ?_
    filter_upwards [hae_Good] with ω hG
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hG, h⟩⟩
  have hsub : Good ∩ WalkOk ⊆ {ω | ∃ γ : ℝ → ℤ,
      IsInfectionRay intLineGraph rate (canonicalHarrisEnv rate ω) γ ∧
      γ 0 = 0 ∧ ∀ t ≥ (0 : ℝ), c * t - z ≤ (γ t : ℝ)} := by
    rintro ω ⟨⟨hns, hs0, he0, hstep, hp, hno, hexc⟩, hwalk⟩
    obtain ⟨γ, hray, hγ_σ, hγ_pre⟩ :=
      exists_isInfectionRay_of_renewal_chain hns hs0 hstep hno hp
    refine ⟨γ, hray, ?_, fun t ht ↦ ?_⟩
    · have h0 := hγ_σ 0; rwa [hs0, he0] at h0
    · classical
      have hσ_ge (k : ℕ) : (k : ℝ) ≤ σ k ω := by
        induction k with
        | zero => simp [hs0]
        | succ m ih => push_cast; linarith [hstep m]
      have hex_k : ∃ k : ℕ, t < σ (k + 1) ω := by
        obtain ⟨k, hk⟩ := exists_nat_gt t
        exact ⟨k, hk.trans_le ((Nat.cast_le.mpr (Nat.le_succ k)).trans (hσ_ge (k + 1)))⟩
      let N : ℕ := Nat.find hex_k
      have ht_lt : t < σ (N + 1) ω := Nat.find_spec hex_k
      have ht_ge : σ N ω ≤ t := by
        rcases eq_or_ne N 0 with hN0 | hNne
        · rw [hN0, hs0]; exact ht
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hNne
          have hmin := Nat.find_min hex_k (show m < N by omega)
          rw [hm]; exact not_lt.mp hmin
      have hnat_le := hexc N t ⟨ht_ge, ht_lt.le⟩ (γ t) (hγ_pre N t ⟨ht_ge, ht_lt.le⟩)
      have habs_le : |(γ t : ℝ) - (r N ω : ℝ)| ≤ (M N ω : ℝ) := by
        have hint : |(γ t - r N ω : ℤ)| ≤ (M N ω : ℤ) := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hnat_le
        exact_mod_cast hint
      have hγ_ge_edge : (r N ω : ℝ) - (M N ω : ℝ) ≤ (γ t : ℝ) := by
        linarith [(abs_le.mp habs_le).1]
      obtain ⟨hw_r, hw_M, _⟩ := hwalk N
      have hσ_N1 := (hwalk (N + 1)).2.2
      have hN_lb : t / (2 * a) - 4 * z / (3 * b) ≤ (N : ℝ) := by
        have h1 : t < 2 * a * ((N : ℝ) + 4 * z / (3 * b)) :=
          ht_lt.trans_le (hσ_N1.trans_eq (by push_cast; ring))
        have h2 : t / (2 * a) < (N : ℝ) + 4 * z / (3 * b) :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith)
        linarith
      have hmul_b := mul_le_mul_of_nonneg_left hN_lb (show (0 : ℝ) ≤ b / 4 by positivity)
      have halg : (b / 4) * (t / (2 * a) - 4 * z / (3 * b)) - 2 * z / 3 =
          (b / (8 * a)) * t - z := by field_simp [ha_pos.ne', hb_pos.ne']; ring
      have hc_le : c * t ≤ (b / (8 * a)) * t :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) ht
      linarith
  have hle_real : P_cond.real WalkOk ≤ P_cond.real {ω | ∃ γ : ℝ → ℤ,
      IsInfectionRay intLineGraph rate (canonicalHarrisEnv rate ω) γ ∧
      γ 0 = 0 ∧ ∀ t ≥ (0 : ℝ), c * t - z ≤ (γ t : ℝ)} := by
    rw [Measure.real_def, ← hae_eq]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  exact hcompl_prob.trans_le hle_real

end Consequences

end ProbabilityTheory
