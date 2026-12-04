module

public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kolmogorov Semigroup Differentiation and Bakry–Émery Local Poincaré Inequalities

Building on `PaperLib.Probability.MarkovProcess.PoissonSemigroup` and
`PaperLib.Probability.MarkovProcess.CarreDuChamp`, this module establishes Kolmogorov forward
and backward time-differentiation of the rate-$1$ Poisson-continuized Markov semigroup, joint
time-and-space differentiation along time-indexed families of bounded measurable observables, the
semigroup variance-interpolation and second-order Bakry–Émery $\Gamma_2$ commutation derivative
identities, and the non-autonomous and constant-curvature Bakry–Émery gradient, local Poincaré,
and stationary ergodic Poincaré inequalities, illustrated on the symmetric two-state flip chain on
`Bool`:

1. **Kolmogorov and joint semigroup differentiation**
   (`ProbabilityTheory.markovDiffGenerator_comm_poissonSemigroup`,
   `ProbabilityTheory.hasDerivAt_poissonSemigroup`,
   `ProbabilityTheory.hasDerivAt_poissonSemigroup_comm`,
   `ProbabilityTheory.hasDerivAt_poissonSemigroup_time_dependent`): generator-semigroup
   commutation $\mathcal{L}_\kappa(\mathcal{P}_t f) = \mathcal{P}_t(\mathcal{L}_\kappa f)$,
   autonomous time derivatives of $s \mapsto (\mathcal{P}_s f)(x)$ and
   $s \mapsto (\mathcal{P}_{T-s} f)(x)$, time continuity, and joint differentiation
   $\frac{\mathrm{d}}{\mathrm{d}t}(\mathcal{P}_t(F_t))(x)\big|_{t=t_0} =
   (\mathcal{P}_{t_0}(\mathcal{L}_\kappa(F_{t_0}) + F'_{t_0}))(x)$.
2. **Variance interpolation and Bakry–Émery commutation derivatives**
   (`ProbabilityTheory.poissonVarInterp`, `ProbabilityTheory.hasDerivAt_poissonVarInterp`,
   `ProbabilityTheory.hasDerivAt_poissonSemigroup_markovCarreDuChamp`): first-order derivative
   $\partial_t \Lambda_\kappa(T, f, t, x) = 2\,\mathcal{P}_t(\Gamma_\kappa(\mathcal{P}_{T-t} f,
   \mathcal{P}_{T-t} f))(x)$ of $\Lambda_\kappa(T, f, t, x) =
   (\mathcal{P}_t((\mathcal{P}_{T-t} f)^2))(x)$ and second-order derivative
   $\partial_t (\mathcal{P}_t(\Gamma_\kappa(\mathcal{P}_{T-t} f, \mathcal{P}_{T-t} f)))(x) =
   2\,\mathcal{P}_t(\Gamma_{2,\kappa}(\mathcal{P}_{T-t} f, \mathcal{P}_{T-t} f))(x)$.
3. **Gradient bounds, local Poincaré inequalities, ergodic passage, and two-state witness**
   (`ProbabilityTheory.markovCarreDuChamp_poissonSemigroup_le_of_iter_bound`,
   `ProbabilityTheory.poissonSemigroup_sq_sub_sq_eq_integral`,
   `ProbabilityTheory.poissonSemigroup_sq_sub_sq_le_of_iter_bound`,
   `ProbabilityTheory.poissonSemigroup_sq_sub_sq_le_of_const_iter_bound`,
   `ProbabilityTheory.stationary_poincare_of_ergodic`,
   `ProbabilityTheory.poissonSemigroup_boolFlipKernel_local_poincare`): non-autonomous and
   constant-curvature Bakry–Émery gradient contraction and local variance bounds, passage to
   stationary variance bounds along ergodic filters, and the sharp rate-$4p$ local Poincaré
   inequality for `ProbabilityTheory.boolFlipKernel`.

## Main declarations

* `ProbabilityTheory.markovDiffGenerator_comm_poissonSemigroup`,
  `ProbabilityTheory.hasDerivAt_poissonSemigroup`,
  `ProbabilityTheory.hasDerivAt_poissonSemigroup_comm`,
  `ProbabilityTheory.hasDerivAt_poissonSemigroup_time_dependent`: Kolmogorov forward/backward
  differentiation of $\mathcal{P}_t f$ and joint differentiation of $\mathcal{P}_t(F_t)$.
* `ProbabilityTheory.poissonVarInterp`, `ProbabilityTheory.hasDerivAt_poissonVarInterp`,
  `ProbabilityTheory.hasDerivAt_poissonSemigroup_markovCarreDuChamp`: variance-interpolation
  functional $\Lambda_\kappa(T, f, t, x)$ and first- and second-order Bakry–Émery commutation
  derivative identities.
* `ProbabilityTheory.hasDerivAt_exp_integral_mul_poissonSemigroup_carreDuChamp`,
  `ProbabilityTheory.markovCarreDuChamp_poissonSemigroup_le_of_iter_bound`: integrating-factor
  derivative and non-autonomous Bakry–Émery semigroup gradient bound.
* `ProbabilityTheory.poissonSemigroup_sq_sub_sq_eq_integral`,
  `ProbabilityTheory.poissonSemigroup_sq_sub_sq_le_of_iter_bound`,
  `ProbabilityTheory.poissonSemigroup_sq_sub_sq_le_of_const_iter_bound`: exact variance integral
  identity and non-autonomous / constant-curvature local Poincaré inequalities.
* `ProbabilityTheory.stationary_poincare_of_ergodic`,
  `ProbabilityTheory.poissonSemigroup_boolFlipKernel_local_poincare`: ergodic passage to a
  stationary Poincaré inequality and sharp local Poincaré witness on `Bool`.
-/

@[expose] public section

section KolmogorovAndJointDifferentiation

open MeasureTheory Filter Set
open scoped Topology ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

private lemma abs_pow_div_factorial_mul_le {s R M b : ℝ} (hM0 : 0 ≤ M) (hb : |b| ≤ M)
    (hsR : |s| ≤ R) (k : ℕ) :
    |(s ^ k / (k.factorial : ℝ)) * b| ≤ M * (R ^ k / (k.factorial : ℝ)) := by
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_comm]
  exact mul_le_mul hb
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hsR k) (Nat.cast_nonneg _))
    (div_nonneg (pow_nonneg (abs_nonneg s) k) (Nat.cast_nonneg _)) hM0

private lemma hasDerivAt_integral_kernel_pow (κ : Kernel E E) [IsMarkovKernel κ]
    {F F' : ℝ → E → ℝ} {t₀ ε M₁ : ℝ}
    (hF_bm : ∀ t, |t - t₀| < ε → IsBoundedMeasurable (F t))
    (hF'_bm : ∀ t, |t - t₀| < ε → IsBoundedMeasurable (F' t))
    (hF_deriv : ∀ t, |t - t₀| < ε → ∀ y, HasDerivAt (fun s ↦ F s y) (F' t y) t)
    (hF'_bdd : ∀ t, |t - t₀| < ε → ∀ y, |F' t y| ≤ M₁)
    (n : ℕ) {s : ℝ} (hs : s ∈ Metric.ball t₀ ε) (x : E) :
    HasDerivAt (fun r ↦ ∫ y, F r y ∂((κ ^ n) x)) (∫ y, F' s y ∂((κ ^ n) x)) s := by
  have hmem : ∀ r : ℝ, r ∈ Metric.ball t₀ ε ↔ |r - t₀| < ε := fun r ↦ by
    rw [Metric.mem_ball, Real.dist_eq]
  have hU : Metric.ball t₀ ε ∈ 𝓝 s := Metric.isOpen_ball.mem_nhds hs
  have hFm : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) ((κ ^ n) x) := by
    filter_upwards [hU] with r hr
    exact (hF_bm r ((hmem r).mp hr)).measurable.aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hFm
    (hF_bm s ((hmem s).mp hs)).integrable_finite
    (hF'_bm s ((hmem s).mp hs)).measurable.aestronglyMeasurable
    (ae_of_all _ fun y r hr ↦ (Real.norm_eq_abs _).trans_le (hF'_bdd r ((hmem r).mp hr) y))
    (integrable_const M₁)
    (ae_of_all _ fun y r hr ↦ hF_deriv r ((hmem r).mp hr) y)).2

/-- Joint time-and-space differentiation of $(\mathcal{P}_t(F_t))(x)$ for a time-indexed family
$F : \mathbb{R} \to E \to \mathbb{R}$ of bounded measurable observables whose time derivatives
are measurable and uniformly bounded on a neighborhood of $t_0$. -/
theorem hasDerivAt_poissonSemigroup_time_dependent (κ : Kernel E E) [IsMarkovKernel κ]
    {F F' : ℝ → E → ℝ} {t₀ ε M₀ M₁ : ℝ} (hε : 0 < ε)
    (hF_bm : ∀ t, |t - t₀| < ε → IsBoundedMeasurable (F t))
    (hF'_bm : ∀ t, |t - t₀| < ε → IsBoundedMeasurable (F' t))
    (hF_bdd : ∀ t, |t - t₀| < ε → ∀ y, |F t y| ≤ M₀)
    (hF_deriv : ∀ t, |t - t₀| < ε → ∀ y, HasDerivAt (fun s ↦ F s y) (F' t y) t)
    (hF'_bdd : ∀ t, |t - t₀| < ε → ∀ y, |F' t y| ≤ M₁) (x : E) :
    HasDerivAt (fun t ↦ poissonSemigroup κ t (F t) x)
      (poissonSemigroup κ t₀ (fun y ↦ markovDiffGenerator κ (F t₀) y + F' t₀ y) x) t₀ := by
  let U : Set ℝ := Metric.ball t₀ ε
  have ht₀_mem : t₀ ∈ U := Metric.mem_ball_self hε
  have hmem : ∀ s : ℝ, s ∈ U ↔ |s - t₀| < ε := fun s ↦ by rw [Metric.mem_ball, Real.dist_eq]
  have ht₀_lt : |t₀ - t₀| < ε := by simpa using hε
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (F t₀ x)).trans (hF_bdd t₀ ht₀_lt x)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (F' t₀ x)).trans (hF'_bdd t₀ ht₀_lt x)
  let R : ℝ := |t₀| + ε
  have hsR : ∀ s ∈ U, |s| ≤ R := fun s hs ↦ by
    have hlt := (hmem s).mp hs
    have htr : |s| ≤ |s - t₀| + |t₀| := by simpa using abs_add_le (s - t₀) t₀
    dsimp only [R]; linarith
  let g : ℕ → ℝ → ℝ := fun n s ↦ (s ^ n / (n.factorial : ℝ)) * ∫ y, F s y ∂((κ ^ n) x)
  let g' : ℕ → ℝ → ℝ := fun n s ↦
    (if n = 0 then 0 else (s ^ (n - 1) / ((n - 1).factorial : ℝ)) * ∫ y, F s y ∂((κ ^ n) x)) +
      (s ^ n / (n.factorial : ℝ)) * ∫ y, F' s y ∂((κ ^ n) x)
  let u1 : ℕ → ℝ := fun n ↦ if n = 0 then 0 else M₀ * (R ^ (n - 1) / ((n - 1).factorial : ℝ))
  let u : ℕ → ℝ := fun n ↦ u1 n + M₁ * (R ^ n / (n.factorial : ℝ))
  have hu1 : Summable u1 := by
    rw [← _root_.summable_nat_add_iff 1]
    simpa [u1] using (Real.summable_pow_div_factorial R).mul_left M₀
  have hu : Summable u := hu1.add ((Real.summable_pow_div_factorial R).mul_left M₁)
  have hg_deriv : ∀ n : ℕ, ∀ s ∈ U, HasDerivAt (g n) (g' n s) s := by
    intro n s hs
    have ha_s := hasDerivAt_integral_kernel_pow κ hF_bm hF'_bm hF_deriv hF'_bdd n hs x
    cases n with
    | zero =>
      dsimp only [g, g', ↓reduceIte]
      simpa [g] using ha_s
    | succ k =>
      have hg'k : g' (k + 1) s =
          (s ^ k / (k.factorial : ℝ)) * (∫ y, F s y ∂((κ ^ (k + 1)) x)) +
            (s ^ (k + 1) / ((k + 1).factorial : ℝ)) * (∫ y, F' s y ∂((κ ^ (k + 1)) x)) := by
        simp [g']
      rw [hg'k]
      have hd_pow : HasDerivAt (fun r : ℝ ↦ r ^ (k + 1) / ((k + 1).factorial : ℝ))
          (s ^ k / (k.factorial : ℝ)) s :=
        ((hasDerivAt_pow (k + 1) s).div_const _).congr_deriv <| by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          field_simp [Nat.factorial_ne_zero]
      exact hd_pow.mul ha_s
  have hg_bdd : ∀ n : ℕ, ∀ s ∈ U, ‖g' n s‖ ≤ u n := by
    intro n s hs
    have hs_lt := (hmem s).mp hs
    have hbF := abs_markovStepOp_le (κ ^ n) (hF_bdd s hs_lt) x
    have hb2 := abs_pow_div_factorial_mul_le hM₁_nn
      (abs_markovStepOp_le (κ ^ n) (hF'_bdd s hs_lt) x) (hsR s hs) n
    cases n with
    | zero => simpa [g', u, u1, Real.norm_eq_abs] using hb2
    | succ k =>
      have hb1 := abs_pow_div_factorial_mul_le hM₀_nn hbF (hsR s hs) k
      simpa [g', u, u1, Real.norm_eq_abs] using (abs_add_le _ _).trans (add_le_add hb1 hb2)
  have hg_sum0 : Summable (fun n ↦ g n t₀) :=
    summable_poissonSemigroup_series κ t₀ (hF_bdd t₀ ht₀_lt) x
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball t₀ ε).isPreconnected hg_deriv hg_bdd ht₀_mem hg_sum0 ht₀_mem
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t₀)) t₀ := by
    simpa using (hasDerivAt_neg t₀).exp
  have hd_prod := hd_exp.mul hd_tsum
  have hsum1 : Summable (fun n : ℕ ↦
      if n = 0 then 0 else
        (t₀ ^ (n - 1) / ((n - 1).factorial : ℝ)) * ∫ y, F t₀ y ∂((κ ^ n) x)) := by
    refine Summable.of_norm_bounded hu1 fun n ↦ ?_
    cases n with
    | zero => simp [u1]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Real.norm_eq_abs, u1]
      exact abs_pow_div_factorial_mul_le hM₀_nn
        (abs_markovStepOp_le (κ ^ (k + 1)) (hF_bdd t₀ ht₀_lt) x) (hsR t₀ ht₀_mem) k
  have hsum2 : Summable (fun n : ℕ ↦ (t₀ ^ n / (n.factorial : ℝ)) * ∫ y, F' t₀ y ∂((κ ^ n) x)) :=
    summable_poissonSemigroup_series κ t₀ (hF'_bdd t₀ ht₀_lt) x
  have hsplit_g' : (∑' n : ℕ, g' n t₀) =
      (∑' k : ℕ, (t₀ ^ k / (k.factorial : ℝ)) * ∫ y, F t₀ y ∂((κ ^ (k + 1)) x)) +
        ∑' n : ℕ, (t₀ ^ n / (n.factorial : ℝ)) * ∫ y, F' t₀ y ∂((κ ^ n) x) := by
    dsimp only [g']; rw [hsum1.tsum_add hsum2, ← hsum1.sum_add_tsum_nat_add 1]; simp
  have hstepF : ∀ n : ℕ, ∫ y, F t₀ y ∂((κ ^ (n + 1)) x) =
      ∫ y, markovStepOp κ (F t₀) y ∂((κ ^ n) x) := fun n ↦ by
    rw [add_comm n 1, Kernel.pow_add κ 1 n, pow_one]
    exact markovStepOp_comp κ (κ ^ n) (hF_bm t₀ ht₀_lt) x
  have hsum_F1 : Summable (fun n : ℕ ↦
      (t₀ ^ n / (n.factorial : ℝ)) * ∫ y, F t₀ y ∂((κ ^ (n + 1)) x)) :=
    summable_pow_div_factorial_mul_of_abs_le
      (fun n ↦ abs_markovStepOp_le (κ ^ (n + 1)) (hF_bdd t₀ ht₀_lt) x) t₀
  have hval : (-Real.exp (-t₀)) * (∑' n : ℕ, g n t₀) + Real.exp (-t₀) * (∑' n : ℕ, g' n t₀) =
      poissonSemigroup κ t₀ (markovDiffGenerator κ (F t₀) + F' t₀) x := by
    rw [hsplit_g']
    have hL : (∑' n : ℕ, (t₀ ^ n / (n.factorial : ℝ)) * ∫ y, F t₀ y ∂((κ ^ (n + 1)) x)) -
        (∑' n : ℕ, g n t₀) =
        ∑' n : ℕ, (t₀ ^ n / (n.factorial : ℝ)) *
          ∫ y, markovDiffGenerator κ (F t₀) y ∂((κ ^ n) x) := by
      dsimp only [g]; rw [← hsum_F1.tsum_sub hg_sum0]
      refine tsum_congr fun n ↦ ?_
      rw [← mul_sub, hstepF n]; congr 1
      have hFt₀ := hF_bm t₀ ht₀_lt
      rw [← integral_sub (isBoundedMeasurable_markovStepOp κ hFt₀).integrable_finite
        hFt₀.integrable_finite]
      simp_rw [markovDiffGenerator_apply]
    have hlhs : (-Real.exp (-t₀)) * (∑' n : ℕ, g n t₀) +
        Real.exp (-t₀) *
          ((∑' k : ℕ, (t₀ ^ k / (k.factorial : ℝ)) * ∫ y, F t₀ y ∂((κ ^ (k + 1)) x)) +
            ∑' n : ℕ, (t₀ ^ n / (n.factorial : ℝ)) * ∫ y, F' t₀ y ∂((κ ^ n) x)) =
        Real.exp (-t₀) *
          (((∑' k : ℕ, (t₀ ^ k / (k.factorial : ℝ)) * ∫ y, F t₀ y ∂((κ ^ (k + 1)) x)) -
            ∑' n : ℕ, g n t₀) +
            ∑' n : ℕ, (t₀ ^ n / (n.factorial : ℝ)) * ∫ y, F' t₀ y ∂((κ ^ n) x)) := by ring
    rw [hlhs, hL,
      poissonSemigroup_add_fun κ t₀ (isBoundedMeasurable_markovDiffGenerator κ (hF_bm t₀ ht₀_lt))
        (hF'_bm t₀ ht₀_lt) x,
      poissonSemigroup_apply, poissonSemigroup_apply, mul_add]
  have hfn : ((fun s : ℝ ↦ Real.exp (-s)) * fun s : ℝ ↦ ∑' n : ℕ, g n s) =
      fun t ↦ poissonSemigroup κ t (F t) x := by ext s; rw [Pi.mul_apply, poissonSemigroup_apply]
  rw [hfn] at hd_prod
  exact hd_prod.congr_deriv hval

/-- Commutation of the discrete-time difference generator with the rate-$1$ Poisson-continuized
semigroup on bounded measurable observables:
$\mathcal{L}_\kappa(\mathcal{P}_t f)(x) = \mathcal{P}_t(\mathcal{L}_\kappa f)(x)$. -/
lemma markovDiffGenerator_comm_poissonSemigroup (κ : Kernel E E) [IsMarkovKernel κ] (t : ℝ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    markovDiffGenerator κ (poissonSemigroup κ t f) x =
      poissonSemigroup κ t (markovDiffGenerator κ f) x := by
  have hstep : markovStepOp κ (poissonSemigroup κ t f) x =
      poissonSemigroup κ t (markovStepOp κ f) x := by
    rw [markovStepOp_apply, integral_poissonSemigroup κ t hf, poissonSemigroup_apply]
    congr 1; refine tsum_congr fun n ↦ ?_; congr 1
    have h1 : ∫ y, (∫ z, f z ∂((κ ^ n) y)) ∂(κ x) = markovStepOp ((κ ^ n) ∘ₖ κ) f x :=
      (markovStepOp_comp (κ ^ n) κ hf x).symm
    have h2 : ∫ y, markovStepOp κ f y ∂((κ ^ n) x) = markovStepOp (κ ∘ₖ (κ ^ n)) f x :=
      (markovStepOp_comp κ (κ ^ n) hf x).symm
    have hpow : (κ ^ n) ∘ₖ κ = κ ∘ₖ (κ ^ n) := by
      calc
        (κ ^ n) ∘ₖ κ = (κ ^ n) ∘ₖ (κ ^ 1) := by rw [pow_one]
        _ = κ ^ (n + 1) := (Kernel.pow_add κ n 1).symm
        _ = κ ^ (1 + n) := by rw [add_comm n 1]
        _ = (κ ^ 1) ∘ₖ (κ ^ n) := Kernel.pow_add κ 1 n
        _ = κ ∘ₖ (κ ^ n) := by rw [pow_one]
    rw [h1, h2, hpow]
  have hsub_eq : markovStepOp κ f - f = markovDiffGenerator κ f :=
    funext fun y ↦ (markovDiffGenerator_apply κ f y).symm
  rw [markovDiffGenerator_apply, hstep,
    ← poissonSemigroup_sub_fun κ t (isBoundedMeasurable_markovStepOp κ hf) hf x, hsub_eq]

/-- Kolmogorov forward differentiation of the rate-$1$ Poisson-continuized semigroup:
for any Markov transition kernel $\kappa$, bounded measurable $f : E \to \mathbb{R}$,
$t \in \mathbb{R}$, and $x \in E$,
$\frac{\mathrm{d}}{\mathrm{d}s}(\mathcal{P}_s f)(x)\big|_{s=t} =
(\mathcal{P}_t(\mathcal{L}_\kappa f))(x)$. -/
theorem hasDerivAt_poissonSemigroup (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ poissonSemigroup κ s f x)
      (poissonSemigroup κ t (markovDiffGenerator κ f) x) t := by
  obtain ⟨M, hM⟩ := hf.exists_abs_le
  have hd := hasDerivAt_poissonSemigroup_time_dependent κ (F := fun _ ↦ f) (F' := fun _ ↦ 0)
    (t₀ := t) (ε := 1) (M₀ := M) (M₁ := 0) zero_lt_one
    (fun _ _ ↦ hf) (fun _ _ ↦ isBoundedMeasurable_zero) (fun _ _ ↦ hM)
    (fun s _ y ↦ hasDerivAt_const s (f y)) (fun _ _ _ ↦ by simp) x
  simpa only [Pi.zero_apply, add_zero] using hd

/-- Kolmogorov backward differentiation of the rate-$1$ Poisson-continuized semigroup:
$\frac{\mathrm{d}}{\mathrm{d}s}(\mathcal{P}_s f)(x)\big|_{s=t} =
(\mathcal{L}_\kappa(\mathcal{P}_t f))(x)$. -/
lemma hasDerivAt_poissonSemigroup_comm (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ poissonSemigroup κ s f x)
      (markovDiffGenerator κ (poissonSemigroup κ t f) x) t := by
  rw [markovDiffGenerator_comm_poissonSemigroup κ t hf x]
  exact hasDerivAt_poissonSemigroup κ hf t x

/-- Chain-rule time derivative of $s \mapsto (\mathcal{P}_{T-s} f)(x)$ at $s = t$. -/
lemma hasDerivAt_poissonSemigroup_sub (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (T t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ poissonSemigroup κ (T - s) f x)
      (-markovDiffGenerator κ (poissonSemigroup κ (T - t) f) x) t :=
  ((hasDerivAt_poissonSemigroup_comm κ hf (T - t) x).comp t
    ((hasDerivAt_id t).const_sub T)).congr_deriv (by ring)

/-- Continuity of $s \mapsto (\mathcal{P}_s f)(x)$ on $\mathbb{R}$ for bounded measurable $f$. -/
lemma continuous_poissonSemigroup_time (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    Continuous (fun s : ℝ ↦ poissonSemigroup κ s f x) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_poissonSemigroup κ hf t x).continuousAt

end ProbabilityTheory

end KolmogorovAndJointDifferentiation

section VarianceInterpolationAndCommutation

open MeasureTheory Filter Set
open scoped Topology ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- For a transition kernel $\kappa$, a terminal horizon $T \in \mathbb{R}$, an observable
$f : E \to \mathbb{R}$, and $t \in \mathbb{R}$, the semigroup variance-interpolation functional at
$x \in E$ is $\Lambda_\kappa(T, f, t, x) = (\mathcal{P}_t((\mathcal{P}_{T-t} f)^2))(x)$. -/
noncomputable def poissonVarInterp (κ : Kernel E E) (T : ℝ) (f : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  poissonSemigroup κ t (fun y ↦ (poissonSemigroup κ (T - t) f y) ^ 2) x

/-- Definitional equality for `ProbabilityTheory.poissonVarInterp`. -/
lemma poissonVarInterp_def (κ : Kernel E E) (T : ℝ) (f : E → ℝ) (t : ℝ) :
    poissonVarInterp κ T f t =
      fun x ↦ poissonSemigroup κ t (fun y ↦ (poissonSemigroup κ (T - t) f y) ^ 2) x :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.poissonVarInterp`. -/
@[simp, grind =]
lemma poissonVarInterp_apply (κ : Kernel E E) (T : ℝ) (f : E → ℝ) (t : ℝ) (x : E) :
    poissonVarInterp κ T f t x =
      poissonSemigroup κ t (fun y ↦ (poissonSemigroup κ (T - t) f y) ^ 2) x :=
  rfl

/-- Evaluating `ProbabilityTheory.poissonVarInterp` on the zero observable yields $0$. -/
lemma poissonVarInterp_zero_fun (κ : Kernel E E) (T t : ℝ) (x : E) :
    poissonVarInterp κ T 0 t x = 0 := by
  have h0 : (fun y : E ↦ (poissonSemigroup κ (T - t) 0 y) ^ 2) = 0 := by
    ext y; rw [poissonSemigroup_zero_fun, Pi.zero_apply, sq, mul_zero]
  rw [poissonVarInterp_apply, h0, poissonSemigroup_zero_fun]

/-- For a Markov kernel $\kappa$, `ProbabilityTheory.poissonVarInterp` maps a constant observable
$c$ to $c^2$. -/
lemma poissonVarInterp_const (κ : Kernel E E) [IsMarkovKernel κ] (T c t : ℝ) (x : E) :
    poissonVarInterp κ T (fun _ ↦ c) t x = c ^ 2 := by
  have hc : (fun y : E ↦ (poissonSemigroup κ (T - t) (fun _ ↦ c) y) ^ 2) = fun _ ↦ c ^ 2 := by
    ext y; rw [poissonSemigroup_const]
  rw [poissonVarInterp_apply, hc, poissonSemigroup_const]

/-- `ProbabilityTheory.poissonVarInterp` is quadratic in scalar multiples of the observable. -/
lemma poissonVarInterp_smul (κ : Kernel E E) (T c : ℝ) (f : E → ℝ) (t : ℝ) (x : E) :
    poissonVarInterp κ T (c • f) t x = c ^ 2 * poissonVarInterp κ T f t x := by
  have hsmul : (fun y : E ↦ (poissonSemigroup κ (T - t) (c • f) y) ^ 2) =
      fun y ↦ c ^ 2 * (poissonSemigroup κ (T - t) f y) ^ 2 := by
    ext y; rw [poissonSemigroup_smul]; ring
  rw [poissonVarInterp_apply, hsmul, poissonSemigroup_const_mul, ← poissonVarInterp_apply]

/-- `ProbabilityTheory.poissonVarInterp` is invariant under negation of the observable. -/
lemma poissonVarInterp_neg (κ : Kernel E E) (T : ℝ) (f : E → ℝ) (t : ℝ) (x : E) :
    poissonVarInterp κ T (-f) t x = poissonVarInterp κ T f t x := by
  simpa [neg_one_smul] using poissonVarInterp_smul κ T (-1) f t x

/-- For $t \ge 0$, `ProbabilityTheory.poissonVarInterp` is pointwise nonnegative. -/
lemma poissonVarInterp_nonneg (κ : Kernel E E) {T t : ℝ} (ht : 0 ≤ t) (f : E → ℝ) (x : E) :
    0 ≤ poissonVarInterp κ T f t x :=
  poissonSemigroup_nonneg κ ht (fun _ ↦ sq_nonneg _) x

/-- At $t = 0$, for a Markov kernel $\kappa$ and bounded measurable $f$,
`ProbabilityTheory.poissonVarInterp` evaluates to $(\mathcal{P}_T f(x))^2$. -/
lemma poissonVarInterp_zero_time (κ : Kernel E E) [IsMarkovKernel κ] (T : ℝ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    poissonVarInterp κ T f 0 x = (poissonSemigroup κ T f x) ^ 2 := by
  rw [poissonVarInterp_apply, sub_zero,
    poissonSemigroup_zero_time κ
      ((isBoundedMeasurable_poissonSemigroup κ T hf).measurable.pow_const 2) x]

/-- At $t = T$, for a measurable observable $f$, `ProbabilityTheory.poissonVarInterp` evaluates to
$\mathcal{P}_T(f^2)(x)$. -/
lemma poissonVarInterp_self_time (κ : Kernel E E) (T : ℝ)
    {f : E → ℝ} (hf : Measurable f) (x : E) :
    poissonVarInterp κ T f T x = poissonSemigroup κ T (fun y ↦ (f y) ^ 2) x := by
  have h0 : (fun y : E ↦ (poissonSemigroup κ (T - T) f y) ^ 2) = fun y ↦ (f y) ^ 2 := by
    ext y; rw [sub_self, poissonSemigroup_zero_time κ hf y]
  rw [poissonVarInterp_apply, h0]

private lemma abs_neg_two_mul_mul_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ 2 * B) :
    |-2 * a * b| ≤ 4 * B ^ 2 := by
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg two_pos.le]
  nlinarith [abs_nonneg a, abs_nonneg b]

private lemma exists_local_bound_poissonSemigroup_sub (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (T t₀ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ t : ℝ, |t - t₀| < 1 → ∀ y : E, |poissonSemigroup κ (T - t) f y| ≤ B) ∧
      (∀ t : ℝ, |t - t₀| < 1 → ∀ y : E,
        |markovDiffGenerator κ (poissonSemigroup κ (T - t) f) y| ≤ 2 * B) := by
  obtain ⟨M, hM⟩ := hf.exists_abs_le
  let M' : ℝ := max M 0
  have hM0 : 0 ≤ M' := le_max_right M 0
  have hfM : ∀ y, |f y| ≤ M' := fun y ↦ (hM y).trans (le_max_left M 0)
  let B : ℝ := M' * Real.exp (2 * (|T - t₀| + 1))
  have hB_nn : 0 ≤ B := by positivity
  have hu_bdd : ∀ t : ℝ, |t - t₀| < 1 → ∀ y : E, |poissonSemigroup κ (T - t) f y| ≤ B := by
    intro t ht y
    have h1 : |T - t| ≤ |T - t₀| + 1 := by
      have hsub : |T - t| ≤ |T - t₀| + |t - t₀| := by simpa using abs_sub (T - t₀) (t - t₀)
      linarith
    have hexp : Real.exp (|T - t| - (T - t)) ≤ Real.exp (2 * (|T - t₀| + 1)) :=
      Real.exp_le_exp.mpr (by linarith [neg_le_abs (T - t)])
    exact (abs_poissonSemigroup_le_exp κ (T - t) hfM y).trans
      (mul_le_mul_of_nonneg_left hexp hM0)
  refine ⟨B, hB_nn, hu_bdd, fun t ht y ↦ ?_⟩
  rw [markovDiffGenerator_apply]
  exact (abs_sub _ _).trans
    (by linarith [abs_markovStepOp_le κ (hu_bdd t ht) y, hu_bdd t ht y])

/-- Semigroup variance-interpolation derivative identity: for any Markov transition kernel $\kappa$,
bounded measurable $f : E \to \mathbb{R}$, $T, t_0 \in \mathbb{R}$, and $x \in E$,
$\frac{\mathrm{d}}{\mathrm{d}t}\Lambda_\kappa(T, f, t, x)\big|_{t=t_0} =
2 (\mathcal{P}_{t_0}(\Gamma_\kappa(\mathcal{P}_{T-t_0} f, \mathcal{P}_{T-t_0} f)))(x)$. -/
theorem hasDerivAt_poissonVarInterp (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (T t₀ : ℝ) (x : E) :
    HasDerivAt (fun t ↦ poissonVarInterp κ T f t x)
      (2 * poissonSemigroup κ t₀
        (markovCarreDuChamp κ (poissonSemigroup κ (T - t₀) f)
          (poissonSemigroup κ (T - t₀) f)) x) t₀ := by
  obtain ⟨B, _, hu_bdd, hLu_bdd⟩ := exists_local_bound_poissonSemigroup_sub κ hf T t₀
  let F : ℝ → E → ℝ := fun t y ↦ (poissonSemigroup κ (T - t) f y) ^ 2
  let F' : ℝ → E → ℝ := fun t y ↦
    -2 * poissonSemigroup κ (T - t) f y * markovDiffGenerator κ (poissonSemigroup κ (T - t) f) y
  have hF_bm : ∀ t, |t - t₀| < 1 → IsBoundedMeasurable (F t) :=
    fun t _ ↦ (isBoundedMeasurable_poissonSemigroup κ (T - t) hf).pow 2
  have hF'_bm : ∀ t, |t - t₀| < 1 → IsBoundedMeasurable (F' t) := by
    intro t _
    have hu := isBoundedMeasurable_poissonSemigroup κ (T - t) hf
    have hmul := (hu.mul (isBoundedMeasurable_markovDiffGenerator κ hu)).const_mul (-2)
    have heq : (fun y ↦ (-2 : ℝ) * ((poissonSemigroup κ (T - t) f *
        markovDiffGenerator κ (poissonSemigroup κ (T - t) f)) y)) = F' t := by
      ext y; dsimp only [F']; rw [Pi.mul_apply]; ring
    rwa [heq] at hmul
  have hF_bdd : ∀ t, |t - t₀| < 1 → ∀ y, |F t y| ≤ B ^ 2 := fun t ht y ↦ by
    dsimp only [F]; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd t ht y) 2
  have hF_deriv : ∀ t, |t - t₀| < 1 → ∀ y, HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    intro t _ y
    have hdu := hasDerivAt_poissonSemigroup_sub κ hf T t y
    have hprod := hdu.mul hdu
    have hsq : ((fun s ↦ poissonSemigroup κ (T - s) f y) *
        fun s ↦ poissonSemigroup κ (T - s) f y) = fun s ↦ F s y := by
      ext s; dsimp only [F]; rw [Pi.mul_apply, sq]
    rw [hsq] at hprod
    exact hprod.congr_deriv (by dsimp only [F']; ring)
  have hF'_bdd : ∀ t, |t - t₀| < 1 → ∀ y, |F' t y| ≤ 4 * B ^ 2 :=
    fun t ht y ↦ abs_neg_two_mul_mul_le (hu_bdd t ht y) (hLu_bdd t ht y)
  have hd := hasDerivAt_poissonSemigroup_time_dependent κ zero_lt_one hF_bm hF'_bm hF_bdd
    hF_deriv hF'_bdd x
  have hgen_eq : (fun y ↦ markovDiffGenerator κ (F t₀) y + F' t₀ y) =
      fun y ↦ 2 * markovCarreDuChamp κ (poissonSemigroup κ (T - t₀) f)
        (poissonSemigroup κ (T - t₀) f) y := by
    ext y; rw [markovCarreDuChamp_self_eq]; dsimp only [F, F']
    change _ = 2 * ((1 / 2 : ℝ) *
      (markovDiffGenerator κ (fun z ↦ (poissonSemigroup κ (T - t₀) f z) ^ 2) y - _))
    ring
  rw [hgen_eq, poissonSemigroup_const_mul] at hd
  have hfn : (fun t ↦ poissonSemigroup κ t (F t) x) = fun t ↦ poissonVarInterp κ T f t x := by
    ext t; rw [poissonVarInterp_apply]
  rwa [hfn] at hd

private lemma abs_markovCarreDuChamp_self_le_two_mul_sq (κ : Kernel E E) [IsMarkovKernel κ]
    {g : E → ℝ} {B : ℝ} (hB : 0 ≤ B) (hg : ∀ y, |g y| ≤ B) (y : E) :
    |markovCarreDuChamp κ g g y| ≤ 2 * B ^ 2 := by
  have hstep := two_mul_markovCarreDuChamp_self_eq_step κ g y
  have h1 : |markovStepOp κ (g ^ 2) y| ≤ B ^ 2 :=
    abs_markovStepOp_le κ (fun z ↦ by
      rw [Pi.pow_apply, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg z) 2) y
  have h2 : |g y * markovStepOp κ g y| ≤ B ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul (hg y) (abs_markovStepOp_le κ hg y) (abs_nonneg _) hB
  have h3 : |(g y) ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg y) 2
  have habs2 : |2 * markovCarreDuChamp κ g g y| ≤ 4 * B ^ 2 := by
    rw [hstep]
    have htri1 := abs_add_le (markovStepOp κ (g ^ 2) y - 2 * g y * markovStepOp κ g y) ((g y) ^ 2)
    have htri2 := abs_sub (markovStepOp κ (g ^ 2) y) (2 * g y * markovStepOp κ g y)
    have hm2 : |2 * g y * markovStepOp κ g y| = 2 * |g y * markovStepOp κ g y| := by
      rw [mul_assoc, abs_mul]; norm_num
    linarith
  have habs2' : 2 * |markovCarreDuChamp κ g g y| ≤ 4 * B ^ 2 := by
    rwa [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at habs2
  linarith

private lemma abs_two_mul_markovCarreDuChamp_gen_le (κ : Kernel E E) [IsMarkovKernel κ]
    {g : E → ℝ} (hg_bm : IsBoundedMeasurable g) {B : ℝ}
    (hg : ∀ y, |g y| ≤ B) (hLg : ∀ y, |markovDiffGenerator κ g y| ≤ 2 * B) (y : E) :
    |-2 * markovCarreDuChamp κ g (markovDiffGenerator κ g) y| ≤ 12 * B ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg y)
  have hLg_bm := isBoundedMeasurable_markovDiffGenerator κ hg_bm
  have h2Γ := two_mul_markovCarreDuChamp_eq_integral κ (x := y) hg_bm.integrable_finite
    hLg_bm.integrable_finite (hg_bm.mul hLg_bm).integrable_finite
  have hpt_bdd : ∀ z : E,
      |(g z - g y) * (markovDiffGenerator κ g z - markovDiffGenerator κ g y)| ≤ 8 * B ^ 2 := by
    intro z; rw [abs_mul]
    have hd1 : |g z - g y| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hg z, hg y])
    have hd2 : |markovDiffGenerator κ g z - markovDiffGenerator κ g y| ≤ 4 * B :=
      (abs_sub _ _).trans (by linarith [hLg z, hLg y])
    exact (mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hint_eq : |-2 * markovCarreDuChamp κ g (markovDiffGenerator κ g) y| =
      |markovStepOp κ (fun z ↦ (g z - g y) *
        (markovDiffGenerator κ g z - markovDiffGenerator κ g y)) y| := by
    rw [markovStepOp_apply, ← h2Γ,
      show -2 * markovCarreDuChamp κ g (markovDiffGenerator κ g) y =
        -(2 * markovCarreDuChamp κ g (markovDiffGenerator κ g) y) by ring, abs_neg]
  rw [hint_eq]
  exact (abs_markovStepOp_le κ hpt_bdd y).trans (by nlinarith)

private lemma hasDerivAt_markovCarreDuChamp_semigroup_sub (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) {T t₀ B : ℝ}
    (hu_bdd : ∀ s, |s - t₀| < 1 → ∀ z, |poissonSemigroup κ (T - s) f z| ≤ B)
    (hLu_bdd : ∀ s, |s - t₀| < 1 → ∀ z,
      |markovDiffGenerator κ (poissonSemigroup κ (T - s) f) z| ≤ 2 * B)
    {t : ℝ} (ht : |t - t₀| < 1) (y : E) :
    HasDerivAt
      (fun s ↦ markovCarreDuChamp κ (poissonSemigroup κ (T - s) f)
        (poissonSemigroup κ (T - s) f) y)
      (-2 * markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
        (markovDiffGenerator κ (poissonSemigroup κ (T - t) f)) y) t := by
  let u : ℝ → E → ℝ := fun s ↦ poissonSemigroup κ (T - s) f
  have hu_bm : ∀ s, IsBoundedMeasurable (u s) :=
    fun s ↦ isBoundedMeasurable_poissonSemigroup κ (T - s) hf
  let V : Set ℝ := Metric.ball t₀ 1
  have hV_nhds : V ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, Real.dist_eq])
  have hV_iff : ∀ s : ℝ, s ∈ V ↔ |s - t₀| < 1 := fun s ↦ by rw [Metric.mem_ball, Real.dist_eq]
  have hd_Pu : HasDerivAt (fun s ↦ markovStepOp κ (u s) y)
      (markovStepOp κ (fun z ↦ -markovDiffGenerator κ (u t) z) y) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV_nhds
      (Eventually.of_forall fun s ↦ (hu_bm s).measurable.aestronglyMeasurable)
      (hu_bm t).integrable_finite
      (isBoundedMeasurable_markovDiffGenerator κ (hu_bm t)).measurable.neg.aestronglyMeasurable
      (ae_of_all _ fun z s hs ↦ by
        rw [Real.norm_eq_abs, abs_neg]; exact hLu_bdd s ((hV_iff s).mp hs) z)
      (integrable_const (2 * B))
      (ae_of_all _ fun z s _ ↦ hasDerivAt_poissonSemigroup_sub κ hf T s z)).2
  have hd_u2 : ∀ s z, HasDerivAt (fun r ↦ (u r z) ^ 2)
      (-2 * u s z * markovDiffGenerator κ (u s) z) s := by
    intro s z
    have hdu := hasDerivAt_poissonSemigroup_sub κ hf T s z
    have hprod := hdu.mul hdu
    rw [show ((fun r ↦ u r z) * fun r ↦ u r z) = fun r ↦ (u r z) ^ 2 by
      ext r; rw [Pi.mul_apply, sq]] at hprod
    exact hprod.congr_deriv (by ring)
  have hd_Pu2 : HasDerivAt (fun s ↦ markovStepOp κ ((u s) ^ 2) y)
      (markovStepOp κ (fun z ↦ -2 * u t z * markovDiffGenerator κ (u t) z) y) t := by
    have hmeas' : AEStronglyMeasurable
        (fun z ↦ -2 * u t z * markovDiffGenerator κ (u t) z) (κ y) := by
      have hm := ((hu_bm t).mul (isBoundedMeasurable_markovDiffGenerator κ (hu_bm t))).const_mul
        (-2)
      have heq : (fun z ↦ (-2 : ℝ) * ((u t * markovDiffGenerator κ (u t)) z)) =
          fun z ↦ -2 * u t z * markovDiffGenerator κ (u t) z := by
        ext z; rw [Pi.mul_apply]; ring
      rw [heq] at hm
      exact hm.measurable.aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV_nhds
      (Eventually.of_forall fun s ↦ ((hu_bm s).measurable.pow_const 2).aestronglyMeasurable)
      ((hu_bm t).pow 2).integrable_finite hmeas'
      (ae_of_all _ fun z s hs ↦ by
        rw [Real.norm_eq_abs]
        exact abs_neg_two_mul_mul_le (hu_bdd s ((hV_iff s).mp hs) z)
          (hLu_bdd s ((hV_iff s).mp hs) z))
      (integrable_const (4 * B ^ 2))
      (ae_of_all _ fun z s _ ↦ hd_u2 s z)).2
  have hd_prod : HasDerivAt (fun s ↦ 2 * u s y * markovStepOp κ (u s) y)
      (2 * (-markovDiffGenerator κ (u t) y) * markovStepOp κ (u t) y +
        2 * u t y * markovStepOp κ (fun z ↦ -markovDiffGenerator κ (u t) z) y) t :=
    ((hasDerivAt_poissonSemigroup_sub κ hf T t y).const_mul 2).mul hd_Pu
  have hd_comb : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) *
        (markovStepOp κ ((u s) ^ 2) y - 2 * u s y * markovStepOp κ (u s) y + (u s y) ^ 2))
      ((1 / 2 : ℝ) *
        (markovStepOp κ (fun z ↦ -2 * u t z * markovDiffGenerator κ (u t) z) y -
          (2 * (-markovDiffGenerator κ (u t) y) * markovStepOp κ (u t) y +
            2 * u t y * markovStepOp κ (fun z ↦ -markovDiffGenerator κ (u t) z) y) +
          (-2 * u t y * markovDiffGenerator κ (u t) y))) t :=
    ((hd_Pu2.sub hd_prod).add (hd_u2 t y)).const_mul (1 / 2 : ℝ)
  have hfn_eq : (fun s ↦ (1 / 2 : ℝ) *
      (markovStepOp κ ((u s) ^ 2) y - 2 * u s y * markovStepOp κ (u s) y + (u s y) ^ 2)) =
      fun s ↦ markovCarreDuChamp κ (u s) (u s) y := by
    ext s; linarith [two_mul_markovCarreDuChamp_self_eq_step κ (u s) y]
  rw [hfn_eq] at hd_comb
  refine hd_comb.congr_deriv ?_
  have hp1 : markovStepOp κ (fun z ↦ -2 * u t z * markovDiffGenerator κ (u t) z) y =
      -2 * markovStepOp κ (u t * markovDiffGenerator κ (u t)) y := by
    rw [show (fun z ↦ -2 * u t z * markovDiffGenerator κ (u t) z) =
        fun z ↦ (-2 : ℝ) * (u t * markovDiffGenerator κ (u t)) z by ext z; rw [Pi.mul_apply]; ring,
      markovStepOp_const_mul]
  have hp2 : markovStepOp κ (fun z ↦ -markovDiffGenerator κ (u t) z) y =
      -markovStepOp κ (markovDiffGenerator κ (u t)) y :=
    markovStepOp_neg κ (markovDiffGenerator κ (u t)) y
  rw [hp1, hp2, markovCarreDuChamp_apply,
    markovDiffGenerator_apply, markovDiffGenerator_apply, markovDiffGenerator_apply, Pi.mul_apply]
  ring

/-- Second-order Bakry–Émery semigroup commutation derivative identity: for any Markov transition
kernel $\kappa$, bounded measurable $f : E \to \mathbb{R}$, $T, t_0 \in \mathbb{R}$, and $x \in E$,
$\frac{\mathrm{d}}{\mathrm{d}t}(\mathcal{P}_t(\Gamma_\kappa(\mathcal{P}_{T-t} f,
\mathcal{P}_{T-t} f)))(x)\big|_{t=t_0} =
2 (\mathcal{P}_{t_0}(\Gamma_{2,\kappa}(\mathcal{P}_{T-t_0} f, \mathcal{P}_{T-t_0} f)))(x)$. -/
theorem hasDerivAt_poissonSemigroup_markovCarreDuChamp (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (T t₀ : ℝ) (x : E) :
    HasDerivAt
      (fun t ↦ poissonSemigroup κ t
        (markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
          (poissonSemigroup κ (T - t) f)) x)
      (2 * poissonSemigroup κ t₀
        (markovCarreDuChampIter κ (poissonSemigroup κ (T - t₀) f)
          (poissonSemigroup κ (T - t₀) f)) x) t₀ := by
  obtain ⟨B, hB_nn, hu_bdd, hLu_bdd⟩ := exists_local_bound_poissonSemigroup_sub κ hf T t₀
  let u : ℝ → E → ℝ := fun t ↦ poissonSemigroup κ (T - t) f
  have hu_bm : ∀ t, IsBoundedMeasurable (u t) :=
    fun t ↦ isBoundedMeasurable_poissonSemigroup κ (T - t) hf
  let F : ℝ → E → ℝ := fun t ↦ markovCarreDuChamp κ (u t) (u t)
  let F' : ℝ → E → ℝ := fun t y ↦ -2 * markovCarreDuChamp κ (u t) (markovDiffGenerator κ (u t)) y
  have hF_bm : ∀ t, |t - t₀| < 1 → IsBoundedMeasurable (F t) :=
    fun t _ ↦ isBoundedMeasurable_markovCarreDuChamp κ (hu_bm t) (hu_bm t)
  have hF'_bm : ∀ t, |t - t₀| < 1 → IsBoundedMeasurable (F' t) := fun t _ ↦
    (isBoundedMeasurable_markovCarreDuChamp κ (hu_bm t)
      (isBoundedMeasurable_markovDiffGenerator κ (hu_bm t))).const_mul (-2)
  have hd := hasDerivAt_poissonSemigroup_time_dependent κ zero_lt_one hF_bm hF'_bm
    (fun t ht y ↦ abs_markovCarreDuChamp_self_le_two_mul_sq κ hB_nn (hu_bdd t ht) y)
    (fun t ht y ↦ hasDerivAt_markovCarreDuChamp_semigroup_sub κ hf hu_bdd hLu_bdd ht y)
    (fun t ht y ↦ abs_two_mul_markovCarreDuChamp_gen_le κ (hu_bm t) (hu_bdd t ht)
      (hLu_bdd t ht) y) x
  have hgen_eq : (fun y ↦ markovDiffGenerator κ (F t₀) y + F' t₀ y) =
      fun y ↦ 2 * markovCarreDuChampIter κ (u t₀) (u t₀) y := by
    ext y; rw [markovCarreDuChampIter_self_eq]; dsimp only [F, F']; ring
  rwa [hgen_eq, poissonSemigroup_const_mul] at hd

end ProbabilityTheory

end VarianceInterpolationAndCommutation

section LocalAndStationaryPoincare

open MeasureTheory Filter Set
open scoped Topology ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

private lemma continuousOn_exp_neg_two_integral {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun s ↦ Real.exp (-2 * ∫ u in (0 : ℝ)..s, g u)) (Icc 0 T) := by
  have hp := intervalIntegral.continuousOn_primitive_interval'
    (hg.intervalIntegrable_of_Icc (μ := volume) hT) left_mem_uIcc
  rw [uIcc_of_le hT] at hp
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hp)

/-- Exponential integrating-factor derivative identity along the reverse curvature profile
$s \mapsto \exp\bigl(-2 \int_0^s \rho(T - u)\,\mathrm{d}u\bigr)\,
(\mathcal{P}_s(\Gamma_\kappa(\mathcal{P}_{T-s} f, \mathcal{P}_{T-s} f)))(x)$. -/
theorem hasDerivAt_exp_integral_mul_poissonSemigroup_carreDuChamp (κ : Kernel E E)
    [IsMarkovKernel κ] {f : E → ℝ} (hf : IsBoundedMeasurable f) {ρ : ℝ → ℝ} {T t : ℝ}
    (hρ : ContinuousOn ρ (Icc 0 T)) (ht : t ∈ Ioo 0 T) (x : E) :
    HasDerivAt
      (fun s ↦ Real.exp (-2 * ∫ u in (0 : ℝ)..s, ρ (T - u)) *
        poissonSemigroup κ s
          (markovCarreDuChamp κ (poissonSemigroup κ (T - s) f)
            (poissonSemigroup κ (T - s) f)) x)
      (2 * Real.exp (-2 * ∫ u in (0 : ℝ)..t, ρ (T - u)) *
        (poissonSemigroup κ t
          (markovCarreDuChampIter κ (poissonSemigroup κ (T - t) f)
            (poissonSemigroup κ (T - t) f)) x -
          ρ (T - t) * poissonSemigroup κ t
            (markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
              (poissonSemigroup κ (T - t) f)) x)) t := by
  have hρ_sub : ContinuousOn (fun u ↦ ρ (T - u)) (Icc 0 T) :=
    hρ.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦
      ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1⟩
  have hmem : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hd_int : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, ρ (T - u)) (ρ (T - t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hρ_sub.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ⟨Icc 0 T, hmem, hρ_sub.aestronglyMeasurable measurableSet_Icc⟩
      (hρ_sub.continuousAt hmem)
  exact (((hd_int.const_mul (-2)).exp).mul
    (hasDerivAt_poissonSemigroup_markovCarreDuChamp κ hf T t x)).congr_deriv (by ring)

/-- Pointwise semigroup gradient bound under a non-autonomous Bakry–Émery curvature profile
$\rho : \mathbb{R} \to \mathbb{R}$: if
$\Gamma_{2,\kappa}(\mathcal{P}_{T-t} f, \mathcal{P}_{T-t} f) \ge
\rho(T - t)\,\Gamma_\kappa(\mathcal{P}_{T-t} f, \mathcal{P}_{T-t} f)$ for all $t \in (0, T)$, then
$\Gamma_\kappa(\mathcal{P}_T f, \mathcal{P}_T f)(x) \le
\exp\bigl(-2 \int_0^T \rho(s)\,\mathrm{d}s\bigr)\,(\mathcal{P}_T(\Gamma_\kappa(f, f)))(x)$. -/
theorem markovCarreDuChamp_poissonSemigroup_le_of_iter_bound (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : ContinuousOn ρ (Icc 0 T))
    (hBE : ∀ t ∈ Ioo 0 T, ∀ y : E,
      ρ (T - t) *
          markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
            (poissonSemigroup κ (T - t) f) y ≤
        markovCarreDuChampIter κ (poissonSemigroup κ (T - t) f)
          (poissonSemigroup κ (T - t) f) y)
    (x : E) :
    markovCarreDuChamp κ (poissonSemigroup κ T f) (poissonSemigroup κ T f) x ≤
      Real.exp (-2 * ∫ s in (0 : ℝ)..T, ρ s) *
        poissonSemigroup κ T (markovCarreDuChamp κ f f) x := by
  let Φ : ℝ → ℝ := fun s ↦
    Real.exp (-2 * ∫ u in (0 : ℝ)..s, ρ (T - u)) *
      poissonSemigroup κ s
        (markovCarreDuChamp κ (poissonSemigroup κ (T - s) f)
          (poissonSemigroup κ (T - s) f)) x
  have hρ_sub : ContinuousOn (fun u ↦ ρ (T - u)) (Icc 0 T) :=
    hρ.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦
      ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1⟩
  have hsem_cont : Continuous (fun s ↦
      poissonSemigroup κ s
        (markovCarreDuChamp κ (poissonSemigroup κ (T - s) f)
          (poissonSemigroup κ (T - s) f)) x) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_poissonSemigroup_markovCarreDuChamp κ hf T s x).continuousAt
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    (continuousOn_exp_neg_two_integral hT hρ_sub).mul hsem_cont.continuousOn
  have hΦ_diff : ∀ t ∈ interior (Icc 0 T), DifferentiableAt ℝ Φ t := by
    rw [interior_Icc]
    exact fun t ht ↦
      (hasDerivAt_exp_integral_mul_poissonSemigroup_carreDuChamp κ hf hρ ht x).differentiableAt
  have hΦ_deriv_nn : ∀ t ∈ interior (Icc 0 T), 0 ≤ deriv Φ t := by
    rw [interior_Icc]; intro t ht
    rw [(hasDerivAt_exp_integral_mul_poissonSemigroup_carreDuChamp κ hf hρ ht x).deriv]
    have hu_bm := isBoundedMeasurable_poissonSemigroup κ (T - t) hf
    have hΓ_bm := isBoundedMeasurable_markovCarreDuChamp κ hu_bm hu_bm
    have hmono : ρ (T - t) *
        poissonSemigroup κ t
          (markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
            (poissonSemigroup κ (T - t) f)) x ≤
        poissonSemigroup κ t
          (markovCarreDuChampIter κ (poissonSemigroup κ (T - t) f)
            (poissonSemigroup κ (T - t) f)) x := by
      rw [← poissonSemigroup_const_mul]
      exact poissonSemigroup_mono κ ht.1.le (hΓ_bm.const_mul (ρ (T - t)))
        (isBoundedMeasurable_markovCarreDuChampIter κ hu_bm hu_bm) (hBE t ht) x
    exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)) (sub_nonneg.mpr hmono)
  have h0T : Φ 0 ≤ Φ T :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hΦ_cont
      (fun t ht ↦ (hΦ_diff t ht).differentiableWithinAt) hΦ_deriv_nn ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hΦ0 : Φ 0 =
      markovCarreDuChamp κ (poissonSemigroup κ T f) (poissonSemigroup κ T f) x := by
    dsimp only [Φ]
    have hu := isBoundedMeasurable_poissonSemigroup κ T hf
    rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_mul, sub_zero,
      poissonSemigroup_zero_time κ (isBoundedMeasurable_markovCarreDuChamp κ hu hu).measurable x]
  have hΦT : Φ T = Real.exp (-2 * ∫ s in (0 : ℝ)..T, ρ s) *
      poissonSemigroup κ T (markovCarreDuChamp κ f f) x := by
    dsimp only [Φ]
    have h0_eq : poissonSemigroup κ 0 f = f :=
      funext fun y ↦ poissonSemigroup_zero_time κ hf.measurable y
    rw [intervalIntegral.integral_comp_sub_left ρ T, sub_self, sub_zero, h0_eq]
  rwa [hΦ0, hΦT] at h0T

/-- Exact variance-interpolation integral representation: for any Markov transition kernel $\kappa$,
bounded measurable $f : E \to \mathbb{R}$, $T \in \mathbb{R}$, and $x \in E$,
$(\mathcal{P}_T(f^2))(x) - ((\mathcal{P}_T f)(x))^2 =
2 \int_0^T (\mathcal{P}_t(\Gamma_\kappa(\mathcal{P}_{T-t} f,
\mathcal{P}_{T-t} f)))(x)\,\mathrm{d}t$.
-/
theorem poissonSemigroup_sq_sub_sq_eq_integral (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (T : ℝ) (x : E) :
    poissonSemigroup κ T (fun y ↦ (f y) ^ 2) x - (poissonSemigroup κ T f x) ^ 2 =
      ∫ t in (0 : ℝ)..T,
        2 * poissonSemigroup κ t
          (markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
            (poissonSemigroup κ (T - t) f)) x := by
  let g : ℝ → ℝ := fun t ↦
    2 * poissonSemigroup κ t
      (markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
        (poissonSemigroup κ (T - t) f)) x
  have hg_cont : Continuous g :=
    continuous_const.mul <| continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_poissonSemigroup_markovCarreDuChamp κ hf T t x).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ poissonVarInterp κ T f t x)
    (fun t _ ↦ hasDerivAt_poissonVarInterp κ hf T t x) (hg_cont.intervalIntegrable 0 T),
    poissonVarInterp_self_time κ T hf.measurable x, poissonVarInterp_zero_time κ T hf x]

/-- Non-autonomous Bakry–Émery local Poincaré inequality for the Poisson-continuized semigroup:
if $\Gamma_{2,\kappa}(\mathcal{P}_s f, \mathcal{P}_s f) \ge
\rho(s)\,\Gamma_\kappa(\mathcal{P}_s f, \mathcal{P}_s f)$ for all $s \in (0, T]$, then
$(\mathcal{P}_T(f^2))(x) - ((\mathcal{P}_T f)(x))^2 \le
\bigl(2 \int_0^T \exp\bigl(-2 \int_0^s \rho(u)\,\mathrm{d}u\bigr)\,\mathrm{d}s\bigr)
(\mathcal{P}_T(\Gamma_\kappa(f, f)))(x)$. -/
theorem poissonSemigroup_sq_sub_sq_le_of_iter_bound (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : ContinuousOn ρ (Icc 0 T))
    (hBE : ∀ s ∈ Ioc 0 T, ∀ y : E,
      ρ s * markovCarreDuChamp κ (poissonSemigroup κ s f) (poissonSemigroup κ s f) y ≤
        markovCarreDuChampIter κ (poissonSemigroup κ s f) (poissonSemigroup κ s f) y)
    (x : E) :
    poissonSemigroup κ T (fun y ↦ (f y) ^ 2) x - (poissonSemigroup κ T f x) ^ 2 ≤
      (2 * ∫ s in (0 : ℝ)..T, Real.exp (-2 * ∫ u in (0 : ℝ)..s, ρ u)) *
        poissonSemigroup κ T (markovCarreDuChamp κ f f) x := by
  have hpt : ∀ t ∈ Icc 0 T,
      2 * poissonSemigroup κ t
        (markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
           (poissonSemigroup κ (T - t) f)) x ≤
        (2 * Real.exp (-2 * ∫ u in (0 : ℝ)..(T - t), ρ u)) *
          poissonSemigroup κ T (markovCarreDuChamp κ f f) x := by
    intro t ht
    have hgrad_all : ∀ y : E,
        markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
          (poissonSemigroup κ (T - t) f) y ≤
          Real.exp (-2 * ∫ u in (0 : ℝ)..(T - t), ρ u) *
            poissonSemigroup κ (T - t) (markovCarreDuChamp κ f f) y :=
      fun y ↦ markovCarreDuChamp_poissonSemigroup_le_of_iter_bound κ hf (sub_nonneg.mpr ht.2)
        (hρ.mono (Icc_subset_Icc_right (sub_le_self T ht.1)))
        (fun r hr z ↦ hBE (T - t - r) ⟨sub_pos.mpr hr.2,
          (sub_le_self (T - t) hr.1.le).trans (sub_le_self T ht.1)⟩ z) y
    have hΓf_bm := isBoundedMeasurable_markovCarreDuChamp κ hf hf
    have hu_bm := isBoundedMeasurable_poissonSemigroup κ (T - t) hf
    have hmono := poissonSemigroup_mono κ ht.1
      (isBoundedMeasurable_markovCarreDuChamp κ hu_bm hu_bm)
      ((isBoundedMeasurable_poissonSemigroup κ (T - t) hΓf_bm).const_mul _) hgrad_all x
    rw [poissonSemigroup_const_mul, ← poissonSemigroup_add κ t (T - t) hΓf_bm x,
      add_sub_cancel] at hmono
    linarith
  have hlhs_cont : Continuous (fun t ↦
      2 * poissonSemigroup κ t
        (markovCarreDuChamp κ (poissonSemigroup κ (T - t) f)
          (poissonSemigroup κ (T - t) f)) x) :=
    continuous_const.mul <| continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_poissonSemigroup_markovCarreDuChamp κ hf T t x).continuousAt
  have hexp_sub_cont : ContinuousOn
      (fun t ↦ Real.exp (-2 * ∫ u in (0 : ℝ)..(T - t), ρ u)) (Icc 0 T) :=
    (continuousOn_exp_neg_two_integral hT hρ).comp
      (continuous_const.sub continuous_id).continuousOn fun t ht ↦
        ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hrhs_cont : ContinuousOn
      (fun t ↦ (2 * Real.exp (-2 * ∫ u in (0 : ℝ)..(T - t), ρ u)) *
        poissonSemigroup κ T (markovCarreDuChamp κ f f) x) (Icc 0 T) :=
    (continuousOn_const.mul hexp_sub_cont).mul continuousOn_const
  rw [poissonSemigroup_sq_sub_sq_eq_integral κ hf T x]
  refine (intervalIntegral.integral_mono_on hT (hlhs_cont.intervalIntegrable 0 T)
    (hrhs_cont.intervalIntegrable_of_Icc hT) hpt).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left
      (fun s ↦ Real.exp (-2 * ∫ u in (0 : ℝ)..s, ρ u)) T,
    sub_self, sub_zero]

/-- Constant-curvature specialization of the local Poincaré inequality: if $\rho > 0$ and
$\Gamma_{2,\kappa}(\mathcal{P}_s f, \mathcal{P}_s f) \ge
\rho\,\Gamma_\kappa(\mathcal{P}_s f, \mathcal{P}_s f)$ for all $s \in (0, T]$, then
$(\mathcal{P}_T(f^2))(x) - ((\mathcal{P}_T f)(x))^2 \le
\frac{1 - e^{-2\rho T}}{\rho}\,(\mathcal{P}_T(\Gamma_\kappa(f, f)))(x)$. -/
theorem poissonSemigroup_sq_sub_sq_le_of_const_iter_bound (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hBE : ∀ s ∈ Ioc 0 T, ∀ y : E,
      ρ * markovCarreDuChamp κ (poissonSemigroup κ s f) (poissonSemigroup κ s f) y ≤
        markovCarreDuChampIter κ (poissonSemigroup κ s f) (poissonSemigroup κ s f) y)
    (x : E) :
    poissonSemigroup κ T (fun y ↦ (f y) ^ 2) x - (poissonSemigroup κ T f x) ^ 2 ≤
      ((1 - Real.exp (-2 * ρ * T)) / ρ) *
        poissonSemigroup κ T (markovCarreDuChamp κ f f) x := by
  have hloc := poissonSemigroup_sq_sub_sq_le_of_iter_bound κ hf hT
    (continuousOn_const : ContinuousOn (fun _ ↦ ρ) (Icc 0 T)) hBE x
  have hint : 2 * (∫ s in (0 : ℝ)..T, Real.exp (-2 * ∫ _ in (0 : ℝ)..s, ρ ∂volume)) =
      (1 - Real.exp (-2 * ρ * T)) / ρ := by
    have h1 : (fun s : ℝ ↦ Real.exp (-2 * ∫ _ in (0 : ℝ)..s, ρ ∂volume)) =
        fun s : ℝ ↦ Real.exp (-2 * ρ * s) := by
      ext s; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring_nf
    rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ -Real.exp (-2 * ρ * s) / (2 * ρ))
      (f' := fun s : ℝ ↦ Real.exp (-2 * ρ * s))
      (fun s _ ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ -2 * ρ * r) (-2 * ρ) s := by
          simpa using (hasDerivAt_id s).const_mul (-2 * ρ)
        exact ((hd.exp.neg).div_const (2 * ρ)).congr_deriv (by
          have hne : 2 * ρ ≠ 0 := by positivity
          field_simp [hne]))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
    have hne : ρ ≠ 0 := hρ.ne'
    simp only [mul_zero, Real.exp_zero]; field_simp [hne]; ring
  rwa [hint] at hloc

/-- Stationary ergodic limit from the local Poincaré inequality: if along a nontrivial filter $l$
on $\iota$, $(\mathcal{P}_{T_i}(f^2))(x) - ((\mathcal{P}_{T_i} f)(x))^2 \le
c_i\,(\mathcal{P}_{T_i}(\Gamma_\kappa(f, f)))(x)$ eventually while $c_i \to C$,
$(\mathcal{P}_{T_i}(f^2))(x) \to \int_E f^2\,\mathrm{d}\mu$,
$(\mathcal{P}_{T_i} f)(x) \to \int_E f\,\mathrm{d}\mu$, and
$(\mathcal{P}_{T_i}(\Gamma_\kappa(f, f)))(x) \to \int_E \Gamma_\kappa(f, f)\,\mathrm{d}\mu$ for a
measure $\mu$ on $E$, then
$\int_E f(y)^2\,\mathrm{d}\mu(y) - \bigl(\int_E f(y)\,\mathrm{d}\mu(y)\bigr)^2 \le
C \int_E \Gamma_\kappa(f, f)(y)\,\mathrm{d}\mu(y)$. -/
theorem stationary_poincare_of_ergodic {ι : Type*} {l : Filter ι} [l.NeBot]
    (κ : Kernel E E) (μ : Measure E) {f : E → ℝ} {T : ι → ℝ} {c : ι → ℝ} {C : ℝ} {x : E}
    (hloc : ∀ᶠ i in l,
      poissonSemigroup κ (T i) (fun y ↦ (f y) ^ 2) x - (poissonSemigroup κ (T i) f x) ^ 2 ≤
        c i * poissonSemigroup κ (T i) (markovCarreDuChamp κ f f) x)
    (hc : Tendsto c l (𝓝 C))
    (hf2_lim : Tendsto (fun i ↦ poissonSemigroup κ (T i) (fun y ↦ (f y) ^ 2) x) l
      (𝓝 (∫ y, (f y) ^ 2 ∂μ)))
    (hf_lim : Tendsto (fun i ↦ poissonSemigroup κ (T i) f x) l (𝓝 (∫ y, f y ∂μ)))
    (hΓ_lim : Tendsto (fun i ↦ poissonSemigroup κ (T i) (markovCarreDuChamp κ f f) x) l
      (𝓝 (∫ y, markovCarreDuChamp κ f f y ∂μ))) :
    (∫ y, (f y) ^ 2 ∂μ) - (∫ y, f y ∂μ) ^ 2 ≤
      C * ∫ y, markovCarreDuChamp κ f f y ∂μ :=
  le_of_tendsto_of_tendsto (hf2_lim.sub (hf_lim.pow 2)) (hc.mul hΓ_lim) hloc

end ProbabilityTheory

end LocalAndStationaryPoincare

section CanonicalSymmetricBoolFlipLocalPoincare

open MeasureTheory Set
open scoped ProbabilityTheory

namespace ProbabilityTheory

/-- Concrete non-vacuity witness for the constant-curvature Bakry–Émery local Poincaré inequality
on `Bool`: for any $p \in (0, 1]$ and $T \ge 0$, the Poisson continuization of
`ProbabilityTheory.boolFlipKernel` $p$ satisfies the local Poincaré inequality with sharp
exponential rate $4 p$. -/
theorem poissonSemigroup_boolFlipKernel_local_poincare {p T : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hT : 0 ≤ T) (f : Bool → ℝ) (b : Bool) :
    poissonSemigroup (boolFlipKernel p) T (fun y ↦ (f y) ^ 2) b -
        (poissonSemigroup (boolFlipKernel p) T f b) ^ 2 ≤
      ((1 - Real.exp (-4 * p * T)) / (2 * p)) *
        poissonSemigroup (boolFlipKernel p) T
          (markovCarreDuChamp (boolFlipKernel p) f f) b := by
  have : IsMarkovKernel (boolFlipKernel p) := isMarkovKernel_boolFlipKernel hp0.le hp1
  have hbm : IsBoundedMeasurable f := isBoundedMeasurable_of_bool f
  have hloc := poissonSemigroup_sq_sub_sq_le_of_const_iter_bound (boolFlipKernel p) hbm
    (ρ := 2 * p) (T := T) (by positivity) hT
    (fun s _ y ↦ (markovCarreDuChampIter_boolFlipKernel_eq hp0.le hp1
      (poissonSemigroup (boolFlipKernel p) s f) y).ge) b
  rwa [show -2 * (2 * p) * T = -4 * p * T by ring] at hloc

end ProbabilityTheory

end CanonicalSymmetricBoolFlipLocalPoincare
