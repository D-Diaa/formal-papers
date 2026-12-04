/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.Diffusion.ReflectedLangevin.SynchronousCoupling

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic Contractive Semigroups, Weyl Chambers, and Wasserstein Bounds

Under standard Lean axioms, this module develops closed type-$A_{d-1}$ Weyl chambers, the
deterministic exponential-contractive transition semigroup
$P^{\mathrm{det},\rho}_t(x, \cdot) = \delta_{e^{-\rho t} x}$, its
`ProbabilityTheory.IsMarkovSemigroup`, Dirac stationarity, and Weyl-chamber invariance properties,
unconditional $L^p$ Kantorovich–Wasserstein contraction for $\rho \ge 0$, and an explicit
$W_2$-expansive counterexample demonstrating necessity of $\rho \ge 0$:

1. **Closed Weyl chamber and nonnegative cone invariance**
   (`PaperLib.ProbabilityTheory.closedWeylChamber`,
   `PaperLib.ProbabilityTheory.smul_mem_closedWeylChamber`): non-increasing coordinate cone
   `{x ∈ ℝ^d | ∀ i j, i ≤ j → x j ≤ x i}` preserved under nonnegative scalar multiplication.
2. **Deterministic contractive transition semigroup**
   (`PaperLib.ProbabilityTheory.detContractiveSemigroup`,
   `PaperLib.ProbabilityTheory.isMarkovSemigroup_detContractiveSemigroup`): kernel family
   `P^{det, ρ}_t = Kernel.deterministic (x ↦ exp (-ρ * t) • x)` for `t ≥ 0` and `Kernel.id` for
   `t < 0`, realizing `ProbabilityTheory.IsMarkovSemigroup`, leaving `Measure.dirac 0` stationary,
   and preserving `closedWeylChamber d`.
3. **Unconditional $W_p$ contraction and negative-curvature counterexample**
   (`PaperLib.ProbabilityTheory.euclideanWassersteinDist_detContractiveSemigroup_le`,
   `PaperLib.ProbabilityTheory.exists_expansive_wasserstein_of_neg_strongConvex`): $e^{-\rho t}$
   contraction in `euclideanWassersteinDist p` (`ρ ≥ 0`, `p ≥ 1`, `t ≥ 0`) via
   `euclideanWassersteinDist_comp_le_of_synchronousCoupling` with quadratic potential
   `U(x) = (ρ / 2) * ‖x‖ ^ 2` on `Set.univ`, together with strict $W_2$ expansion on
   `EuclideanSpace ℝ (Fin 1)` when $\rho = -1 < 0$.

## Main definitions

- `PaperLib.ProbabilityTheory.closedWeylChamber`.
- `PaperLib.ProbabilityTheory.detContractiveSemigroup`.

## Main results

- `PaperLib.ProbabilityTheory.mem_closedWeylChamber_iff`,
  `PaperLib.ProbabilityTheory.smul_mem_closedWeylChamber`.
- `PaperLib.ProbabilityTheory.detContractiveSemigroup_zero`,
  `PaperLib.ProbabilityTheory.detContractiveSemigroup_of_neg`,
  `PaperLib.ProbabilityTheory.detContractiveSemigroup_apply_of_nonneg`.
- `PaperLib.ProbabilityTheory.isMarkovSemigroup_detContractiveSemigroup`.
- `PaperLib.ProbabilityTheory.euclideanWassersteinDist_detContractiveSemigroup_le`.
- `PaperLib.ProbabilityTheory.exists_expansive_wasserstein_of_neg_strongConvex`.

## References

- H. Tanaka, *Stochastic differential equations with reflecting boundary condition in convex
  regions*, Hiroshima Math. J. **9** (1979), 163–177, DOI `10.32917/hmj/1206135203`.
- P.-L. Lions and A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*, Comm. Pure Appl. Math. **37** (1984), 511–537, DOI `10.1002/cpa.3160370408`.
- C. Villani, *Optimal Transport: Old and New*, Springer, 2009,
  DOI `10.1007/978-3-540-71050-9`.
-/

public section

noncomputable section

open Filter MeasureTheory Optimization ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

section WeylChamberAndDetSemigroup

/-- Closed Weyl chamber `{x ∈ ℝ^d | ∀ i j, i ≤ j → x j ≤ x i}` in `EuclideanSpace ℝ (Fin d)`. -/
def closedWeylChamber (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i j : Fin d, i ≤ j → x j ≤ x i}

/-- Membership characterization of `PaperLib.ProbabilityTheory.closedWeylChamber`. -/
theorem mem_closedWeylChamber_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedWeylChamber d ↔ ∀ i j : Fin d, i ≤ j → x j ≤ x i := Iff.rfl

/-- Nonnegative scalar multiplication preserves `closedWeylChamber d`. -/
theorem smul_mem_closedWeylChamber {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedWeylChamber d) {c : ℝ} (hc : 0 ≤ c) :
    c • x ∈ closedWeylChamber d := fun i j hij ↦ by
  simpa [PiLp.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hx i j hij) hc

/-- Deterministic contractive transition kernel family
`P^{det, ρ}_t = Kernel.deterministic (x ↦ exp (-ρ * t) • x)` for `t ≥ 0` and `Kernel.id` for
`t < 0`. -/
def detContractiveSemigroup (d : ℕ) (ρ t : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  if 0 ≤ t then
    Kernel.deterministic (fun x ↦ Real.exp (-ρ * t) • x) (by fun_prop)
  else
    Kernel.id

private lemma detContractiveSemigroup_def (d : ℕ) (ρ t : ℝ) :
    detContractiveSemigroup d ρ t =
      if 0 ≤ t then
        Kernel.deterministic (fun x ↦ Real.exp (-ρ * t) • x) (by fun_prop)
      else
        Kernel.id := by rfl

/-- Evaluation of `detContractiveSemigroup` at `t = 0`. -/
@[simp]
theorem detContractiveSemigroup_zero (d : ℕ) (ρ : ℝ) :
    detContractiveSemigroup d ρ 0 = Kernel.id := by
  rw [detContractiveSemigroup_def, ite_eq_left le_rfl]
  ext x : 1
  simp [Kernel.deterministic_apply, Kernel.id_apply]

/-- Evaluation of `detContractiveSemigroup` for negative `t`. -/
@[simp]
theorem detContractiveSemigroup_of_neg {d : ℕ} (ρ : ℝ) {t : ℝ} (ht : t < 0) :
    detContractiveSemigroup d ρ t = Kernel.id := by
  rw [detContractiveSemigroup_def, ite_eq_right (not_le_of_gt ht)]

/-- Pointwise evaluation of `detContractiveSemigroup` for `0 ≤ t`. -/
@[simp]
theorem detContractiveSemigroup_apply_of_nonneg {d : ℕ} (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    detContractiveSemigroup d ρ t x = Measure.dirac (Real.exp (-ρ * t) • x) := by
  rw [detContractiveSemigroup_def, ite_eq_left ht, Kernel.deterministic_apply]

/-- **Markov semigroup structure of `detContractiveSemigroup`**:
`detContractiveSemigroup d ρ` satisfies `ProbabilityTheory.IsMarkovSemigroup`, leaves `δ_0`
stationary, and maps `closedWeylChamber d` into itself. -/
theorem isMarkovSemigroup_detContractiveSemigroup (d : ℕ) (ρ : ℝ) :
    IsMarkovSemigroup (detContractiveSemigroup d ρ) ∧
      (∀ t ≥ 0, detContractiveSemigroup d ρ t ∘ₘ Measure.dirac 0 = Measure.dirac 0) ∧
      (∀ t ≥ 0, ∀ x ∈ closedWeylChamber d,
        detContractiveSemigroup d ρ t x (closedWeylChamber d)ᶜ = 0) := by
  refine ⟨⟨fun t ht ↦ ?_, ?_, fun s hs t ht ↦ ?_⟩, fun t ht ↦ ?_, fun t ht x hx ↦ ?_⟩
  · rw [detContractiveSemigroup_def, ite_eq_left ht]; infer_instance
  · rw [detContractiveSemigroup_def, ite_eq_left le_rfl]
    ext x : 1
    simp [Kernel.deterministic_apply, Kernel.id_apply]
  · rw [detContractiveSemigroup_def, ite_eq_left (add_nonneg hs ht),
      detContractiveSemigroup_def, ite_eq_left ht,
      detContractiveSemigroup_def, ite_eq_left hs]
    ext x : 1
    rw [Kernel.comp_apply, Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.dirac_bind (Kernel.measurable _),
      Kernel.deterministic_apply, smul_smul, ← Real.exp_add]
    congr 1
    exact congrArg (fun c : ℝ ↦ c • x) (by congr 1; ring)
  · rw [Measure.dirac_bind (Kernel.measurable _), detContractiveSemigroup_apply_of_nonneg ρ ht,
      smul_zero]
  · have hclosed : IsClosed (closedWeylChamber d) := by
      change IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i j : Fin d, i ≤ j → x j ≤ x i}
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (PiLp.continuous_apply 2 _ j) (PiLp.continuous_apply 2 _ i)
    rw [detContractiveSemigroup_apply_of_nonneg ρ ht,
      Measure.dirac_apply' _ hclosed.measurableSet.compl]
    simp [smul_mem_closedWeylChamber hx (Real.exp_pos _).le]

private lemma strongConvexOn_half_mul_norm_sq (d : ℕ) (ρ : ℝ) :
    StrongConvexOn Set.univ ρ (fun x : EuclideanSpace ℝ (Fin d) ↦ (ρ / 2) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  convert convexOn_const (0 : ℝ) convex_univ using 1
  ext x; ring

/-- **Unconditional $W_p$ contraction of `detContractiveSemigroup`** (`ρ ≥ 0`, `p ≥ 1`, `t ≥ 0`),
instantiating `euclideanWassersteinDist_comp_le_of_synchronousCoupling` with the quadratic
potential `U(x) = (ρ / 2) ‖x‖^2` on `Set.univ`. -/
theorem euclideanWassersteinDist_detContractiveSemigroup_le {d : ℕ} {ρ p t : ℝ}
    (hρ : 0 ≤ ρ) (hp : 1 ≤ p) (ht : 0 ≤ t)
    (ν₀ ν₁ : Measure (EuclideanSpace ℝ (Fin d))) :
    euclideanWassersteinDist p
        (detContractiveSemigroup d ρ t ∘ₘ ν₀)
        (detContractiveSemigroup d ρ t ∘ₘ ν₁) ≤
      ENNReal.ofReal (Real.exp (-ρ * t)) * euclideanWassersteinDist p ν₀ ν₁ := by
  have hms := (isMarkovSemigroup_detContractiveSemigroup d ρ).1
  refine euclideanWassersteinDist_comp_le_of_synchronousCoupling
    (S := (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) Set.univ_nonempty
    (strongConvexOn_half_mul_norm_sq d ρ) hρ hp ht hms.zero_eq_id
    (fun s _ x ↦ by rw [closure_univ, metricProj_eq_self (Set.mem_univ x)])
    (fun s hs μ₀ μ₁ _ _ π hπ ↦ ?_) ν₀ ν₁
  let flow : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun r x ↦ Real.exp (-ρ * r) • x
  have hflow_meas : ∀ r, Measurable (flow r) := fun r ↦ by dsimp only [flow]; fun_prop
  have hbind_eq : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
      detContractiveSemigroup d ρ s ∘ₘ μ = μ.map (flow s) := fun μ ↦ by
    rw [detContractiveSemigroup_def, ite_eq_left hs.le]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.map_apply (hflow_meas s) hA]
    simp only [Kernel.deterministic_apply, Measure.dirac_apply' _ hA]
    have hcongr : (fun x ↦ A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (flow s x)) =
        (flow s ⁻¹' A).indicator 1 := by
      ext x; by_cases hx : flow s x ∈ A <;> simp [hx, Set.indicator]
    change ∫⁻ a, A.indicator 1 (flow s a) ∂μ = μ (flow s ⁻¹' A)
    rw [hcongr, lintegral_indicator (hflow_meas s hA), Pi.one_def, lintegral_const, one_mul,
      Measure.restrict_apply_univ]
  rw [isEuclideanCoupling_iff] at hπ
  refine ⟨EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), inferInstance, π,
    fun q r ↦ flow r q.1, fun q r ↦ flow r q.2,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, hπ.1,
    by simpa [flow] using measurable_fst,
    by simpa [flow] using measurable_snd,
    (hflow_meas s).comp measurable_fst, (hflow_meas s).comp measurable_snd, ?_, ?_, ?_,
    Eventually.of_forall fun q ↦ ?_⟩
  · rw [show (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (flow 0 q.1, flow 0 q.2)) = id by ext q i <;> simp [flow], Measure.map_id]
  · rw [hbind_eq μ₀, ← hπ.2.1, Measure.map_map (hflow_meas s) measurable_fst]; rfl
  · rw [hbind_eq μ₁, ← hπ.2.2, Measure.map_map (hflow_meas s) measurable_snd]; rfl
  · let U : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (ρ / 2) * ‖x‖ ^ 2
    have hU_diff : ∀ x, DifferentiableAt ℝ U x := fun x ↦
      ((contDiff_const.mul (contDiff_norm_sq ℝ) : ContDiff ℝ ⊤ U).differentiable (by simp)) x
    have hgrad_U : ∀ x, gradient U x = ρ • x := fun x ↦ by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective; ext v
      have hfd : HasFDerivAt U ((ρ / 2) • ((2 : ℝ) • InnerProductSpace.toDual ℝ _ x)) x := by
        have hns : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
            ((2 : ℝ) • InnerProductSpace.toDual ℝ _ x) x := by
          have hinner : HasFDerivAt
              (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, y⟫_ℝ) _ x :=
            (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
          refine (hinner.congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq y).symm)).congr_fderiv ?_
          ext w
          simp [InnerProductSpace.toDual_apply_apply, real_inner_comm x w, two_mul]
        exact hns.const_mul (ρ / 2)
      rw [toDual_gradient, hfd.fderiv, InnerProductSpace.toDual_apply_apply]
      simp only [smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
      ring
    have hcont_q : ∀ x : EuclideanSpace ℝ (Fin d), Continuous (fun r ↦ flow r x) :=
      fun x ↦ by dsimp only [flow]; fun_prop
    have hcont_pair : Continuous (fun r ↦
        ⟪flow r q.1 - flow r q.2, gradient U (flow r q.1) - gradient U (flow r q.2)⟫_ℝ) := by
      simp_rw [hgrad_U]; fun_prop
    rw [isLocalTimeSynchronousCoupling_iff]
    refine ⟨(hcont_q q.1).continuousOn, (hcont_q q.2).continuousOn,
      fun _ _ ↦ ⟨by simp, by simp⟩,
      Eventually.of_forall fun r ↦ ⟨Set.mem_univ _, Set.mem_univ _, hU_diff _, hU_diff _⟩,
      hcont_pair.intervalIntegrable 0 s, by simp, by simp, fun a b _ _ _ ↦ ?_⟩
    have hder : ∀ r, HasDerivAt (fun u ↦ ‖flow u q.1 - flow u q.2‖ ^ 2)
        (-2 * ⟪flow r q.1 - flow r q.2, gradient U (flow r q.1) - gradient U (flow r q.2)⟫_ℝ) r :=
      fun r ↦ by
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-ρ * u)) (-ρ * Real.exp (-ρ * r)) r := by
          simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-ρ)).exp
        have hdiff_flow : HasDerivAt (fun u ↦ flow u q.1 - flow u q.2)
            ((-ρ * Real.exp (-ρ * r)) • (q.1 - q.2)) r := by
          have heq_sub : (fun u ↦ flow u q.1 - flow u q.2) =
              fun u ↦ Real.exp (-ρ * u) • (q.1 - q.2) := funext fun u ↦ (smul_sub _ _ _).symm
          rw [heq_sub]; exact hexp.smul_const (q.1 - q.2)
        have hnorm_eq : (fun u ↦ ‖flow u q.1 - flow u q.2‖ ^ 2) =
            fun u ↦ ⟪flow u q.1 - flow u q.2, flow u q.1 - flow u q.2⟫_ℝ :=
          funext fun u ↦ (real_inner_self_eq_norm_sq _).symm
        rw [hnorm_eq]
        refine (hdiff_flow.inner ℝ hdiff_flow).congr_deriv ?_
        rw [hgrad_U, hgrad_U]
        dsimp only [flow]
        rw [← smul_sub ρ (Real.exp (-ρ * r) • q.1) (Real.exp (-ρ * r) • q.2),
          ← smul_sub (Real.exp (-ρ * r)) q.1 q.2, smul_smul,
          real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right]
        ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hder r) ((continuous_const.mul hcont_pair).intervalIntegrable a b)
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [Measure.restrict_zero, integral_zero_measure, mul_zero, sub_zero]
    linarith

/-- **Sharpness of `0 ≤ ρ` for Wasserstein non-expansiveness**:
for the concave quadratic potential `U(x) = -(1 / 2) ‖x‖^2` on `EuclideanSpace ℝ (Fin 1)`
(`StrongConvexOn Set.univ (-1) U`), the gradient-flow semigroup `detContractiveSemigroup 1 (-1)`
strictly expands `W_2` at `t = 1`. -/
theorem exists_expansive_wasserstein_of_neg_strongConvex :
    let U : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (-1 / 2 : ℝ) * ‖x‖ ^ 2
    StrongConvexOn Set.univ (-1) U ∧
      ∃ x₀ x₁ : EuclideanSpace ℝ (Fin 1),
        euclideanWassersteinDist 2 (Measure.dirac x₀) (Measure.dirac x₁) <
          euclideanWassersteinDist 2
            (detContractiveSemigroup 1 (-1) 1 ∘ₘ Measure.dirac x₀)
            (detContractiveSemigroup 1 (-1) 1 ∘ₘ Measure.dirac x₁) := by
  refine ⟨strongConvexOn_half_mul_norm_sq 1 (-1), 0, EuclideanSpace.single 0 (1 : ℝ), ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hbind : ∀ x : EuclideanSpace ℝ (Fin 1),
      detContractiveSemigroup 1 (-1) 1 ∘ₘ Measure.dirac x =
        Measure.dirac (Real.exp 1 • x) := fun x ↦ by
    rw [Measure.dirac_bind (Kernel.measurable _),
      detContractiveSemigroup_apply_of_nonneg (-1) zero_le_one]
    simp
  rw [hbind 0, hbind e₀, smul_zero,
    euclideanWassersteinDist_dirac zero_lt_two,
    euclideanWassersteinDist_dirac zero_lt_two,
    zero_sub, zero_sub, norm_neg, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos 1).le,
    he₀_norm, mul_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr zero_lt_one)

end WeylChamberAndDetSemigroup

end PaperLib.ProbabilityTheory
