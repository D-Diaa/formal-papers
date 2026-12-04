module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Truncated Damped Boltzmann Collision Operator and Symmetrization

Truncated Boltzmann collision kernels, four-fold symmetric damped gain and loss collision
operators, $L^\infty$ Lipschitz and quadratic-weight bounds, Darrozès–Guiraud four-fold
symmetrization, collisional conservation laws, and exact damped entropy dissipation identities.

## Main declarations

- Truncated kernel: `MeasureTheory.truncBoltzmannKernel`,
  `MeasureTheory.isBoltzmannCollisionKernel_truncBoltzmannKernel`,
  `MeasureTheory.tendsto_truncBoltzmannKernel`,
  `MeasureTheory.tendsto_boltzmannAngularIntegral_trunc`.
- Damped operator & dissipation: `MeasureTheory.dampedCollisionDenom`,
  `MeasureTheory.dampedCollisionGainOp`, `MeasureTheory.dampedCollisionLossFreq`,
  `MeasureTheory.dampedCollisionLossOp`, `MeasureTheory.dampedCollisionOp`,
  `MeasureTheory.dampedEntropyDissipation`, `MeasureTheory.dampedEntropyDissipationIntegrand`,
  `MeasureTheory.dampedKernelConst`, `MeasureTheory.dampedRateConst`,
  `MeasureTheory.abs_dampedCollisionOp_sub_le`,
  `MeasureTheory.integral_dampedCollisionOp_mul_eq`,
  `MeasureTheory.integral_dampedCollisionOp_mul_const`,
  `MeasureTheory.integral_dampedCollisionOp_mul_coord`,
  `MeasureTheory.integral_dampedCollisionOp_mul_galilean`,
  `MeasureTheory.neg_integral_dampedCollisionOp_mul_log_eq`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Truncated Collision Kernel -/

section TruncatedKernel

variable {d : ℕ} {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Truncated Boltzmann collision kernel $B_n(z, \omega) = \mathbf{1}_{\|z\| \le n + 1}
\min(B(z, \omega), n + 1)$. -/
@[expose] noncomputable def truncBoltzmannKernel {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (z ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖z‖ ≤ (n : ℝ) + 1 then min (B z ω) ((n : ℝ) + 1) else 0

/-- Evaluation formula for `truncBoltzmannKernel`. -/
lemma truncBoltzmannKernel_apply (n : ℕ) (z ω : EuclideanSpace ℝ (Fin d)) :
    truncBoltzmannKernel B n z ω =
      if ‖z‖ ≤ (n : ℝ) + 1 then min (B z ω) ((n : ℝ) + 1) else 0 := rfl

/-- Nonnegativity of `truncBoltzmannKernel` for a nonnegative collision kernel. -/
lemma truncBoltzmannKernel_nonneg (hB : ∀ z ω, 0 ≤ B z ω) (n : ℕ)
    (z ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ truncBoltzmannKernel B n z ω := by
  dsimp only [truncBoltzmannKernel]
  split_ifs
  · exact le_min (hB z ω) (by positivity)
  · exact le_rfl

/-- Pointwise upper bound `truncBoltzmannKernel B n z ω ≤ B z ω` for nonnegative `B`. -/
lemma truncBoltzmannKernel_le (hB : ∀ z ω, 0 ≤ B z ω) (n : ℕ)
    (z ω : EuclideanSpace ℝ (Fin d)) : truncBoltzmannKernel B n z ω ≤ B z ω := by
  dsimp only [truncBoltzmannKernel]
  split_ifs
  · exact min_le_left _ _
  · exact hB z ω

/-- Uniform pointwise upper bound `truncBoltzmannKernel B n z ω ≤ n + 1`. -/
lemma truncBoltzmannKernel_le_cast (n : ℕ) (z ω : EuclideanSpace ℝ (Fin d)) :
    truncBoltzmannKernel B n z ω ≤ (n : ℝ) + 1 := by
  dsimp only [truncBoltzmannKernel]
  split_ifs
  · exact min_le_right _ _
  · positivity

/-- Vanishing of `truncBoltzmannKernel` when `n + 1 < ‖z‖`. -/
lemma truncBoltzmannKernel_eq_zero_of_gt {n : ℕ} {z ω : EuclideanSpace ℝ (Fin d)}
    (hz : (n : ℝ) + 1 < ‖z‖) : truncBoltzmannKernel B n z ω = 0 := by
  simp [truncBoltzmannKernel, not_le.mpr hz]

/-- Monotonicity of `truncBoltzmannKernel` in the truncation index `n`. -/
lemma truncBoltzmannKernel_mono (hB : ∀ z ω, 0 ≤ B z ω) {n m : ℕ} (hnm : n ≤ m)
    (z ω : EuclideanSpace ℝ (Fin d)) :
    truncBoltzmannKernel B n z ω ≤ truncBoltzmannKernel B m z ω := by
  have hcast : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  dsimp only [truncBoltzmannKernel]
  split_ifs with hn hm hm
  · exact min_le_min_left _ hcast
  · exact absurd (hn.trans hcast) hm
  · exact le_min (hB z ω) (by positivity)
  · exact le_rfl

/-- Joint measurability of `truncBoltzmannKernel B n`. -/
lemma measurable_truncBoltzmannKernel (hB : Measurable (Function.uncurry B)) (n : ℕ) :
    Measurable (Function.uncurry (truncBoltzmannKernel B n)) :=
  Measurable.ite (measurableSet_le measurable_fst.norm measurable_const)
    (hB.min measurable_const) measurable_const

/-- Composition measurability helper for `truncBoltzmannKernel`. -/
lemma measurable_truncBoltzmannKernel_comp {α : Type*} [MeasurableSpace α]
    (hB : Measurable (Function.uncurry B)) (n : ℕ)
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ truncBoltzmannKernel B n (f x) (g x)) :=
  Measurable.ite (measurableSet_le hf.norm measurable_const)
    ((hB.comp (hf.prodMk hg)).min measurable_const) measurable_const

private lemma integrable_truncKernel_sphere (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (truncBoltzmannKernel B n z) (sphereSurfaceMeasure d) :=
  (integrable_const ((n : ℝ) + 1)).mono'
    (measurable_truncBoltzmannKernel_comp hB.measurable n
      measurable_const measurable_id).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n z ω)]
      exact truncBoltzmannKernel_le_cast n z ω)

/-- Truncating a Boltzmann collision kernel preserves `IsBoltzmannCollisionKernel`. -/
theorem isBoltzmannCollisionKernel_truncBoltzmannKernel
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ) :
    IsBoltzmannCollisionKernel (truncBoltzmannKernel B n) := by
  have hm := measurable_truncBoltzmannKernel hB.measurable n
  have hnn := truncBoltzmannKernel_nonneg hB.nonneg n
  have hA_meas : Measurable (boltzmannAngularIntegral (truncBoltzmannKernel B n)) := by
    have hEq : boltzmannAngularIntegral (truncBoltzmannKernel B n) =
        fun z ↦ ∫ ω, truncBoltzmannKernel B n z ω ∂sphereSurfaceMeasure d := by
      ext z; exact boltzmannAngularIntegral_apply _ z
    rw [hEq]
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hA_bdd : ∀ z, ‖boltzmannAngularIntegral (truncBoltzmannKernel B n) z‖ ≤
      ((n : ℝ) + 1) * (sphereSurfaceMeasure d).real Set.univ := fun z ↦ by
    rw [boltzmannAngularIntegral_apply,
      Real.norm_of_nonneg (integral_nonneg fun ω ↦ hnn z ω)]
    calc (∫ ω, truncBoltzmannKernel B n z ω ∂sphereSurfaceMeasure d)
        ≤ ∫ _ω, ((n : ℝ) + 1) ∂sphereSurfaceMeasure d :=
          integral_mono (integrable_truncKernel_sphere hB n z) (integrable_const _)
            (truncBoltzmannKernel_le_cast n z)
      _ = ((n : ℝ) + 1) * (sphereSurfaceMeasure d).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  refine ⟨hm, hnn, ?_, Eventually.of_forall (integrable_truncKernel_sphere hB n), ?_, ?_⟩
  · intro z₁ z₂ ω₁ ω₂ hω₁ hω₂ hz hinner
    simp only [truncBoltzmannKernel, hz, hB.apply_eq_of_norm_eq z₁ z₂ ω₁ ω₂ hω₁ hω₂ hz hinner]
  · intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    exact (integrableOn_const (measure_closedBall_lt_top (x := x) (r := 1)).ne).mono'
      hA_meas.aestronglyMeasurable (Eventually.of_forall hA_bdd)
  · intro R _hR
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (eventually_gt_atTop ((n : ℝ) + 1 + R))] with z hz
    have hzero : ∀ w ∈ Metric.closedBall z R,
        boltzmannAngularIntegral (truncBoltzmannKernel B n) w = 0 := by
      intro w hw
      have hdist : ‖z - w‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
      have hw_gt : (n : ℝ) + 1 < ‖w‖ := by
        have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
        linarith
      rw [boltzmannAngularIntegral_apply]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦
        truncBoltzmannKernel_eq_zero_of_gt hw_gt)
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]

/-- Pointwise convergence of `truncBoltzmannKernel B n` to `B` as `n → ∞`. -/
theorem tendsto_truncBoltzmannKernel (z ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ truncBoltzmannKernel B n z ω) atTop (𝓝 (B z ω)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max ‖z‖ (B z ω))
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hcast : max ‖z‖ (B z ω) ≤ (n : ℝ) + 1 :=
    hN.trans (by linarith [Nat.cast_le (α := ℝ).mpr hn])
  simp [truncBoltzmannKernel, (le_max_left _ _).trans hcast,
    min_eq_left ((le_max_right _ _).trans hcast)]

/-- Almost-everywhere convergence of angular integrals of `truncBoltzmannKernel B n` to `B`. -/
theorem tendsto_boltzmannAngularIntegral_trunc (hB : IsBoltzmannCollisionKernel B) :
    ∀ᵐ z ∂volume, Tendsto (fun n ↦ boltzmannAngularIntegral (truncBoltzmannKernel B n) z)
      atTop (𝓝 (boltzmannAngularIntegral B z)) := by
  filter_upwards [hB.ae_integrable] with z hz
  simp_rw [boltzmannAngularIntegral_apply]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ B z ω)
    (fun n ↦ (measurable_truncBoltzmannKernel_comp hB.measurable n
      measurable_const measurable_id).aestronglyMeasurable)
    hz (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ tendsto_truncBoltzmannKernel z ω)
  rw [Real.norm_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n z ω)]
  exact truncBoltzmannKernel_le hB.nonneg n z ω

end TruncatedKernel

/-! ### Section 2: Symmetric Damped Collision Operator and Symmetrization -/

section DampedOperator

variable {d : ℕ}

/-- Four-fold symmetric damping denominator
$D_n(a_1, a_2, b_1, b_2) = 1 + (n + 1)^{-1} (a_1 + a_2 + b_1 + b_2 + a_1 a_2 + b_1 b_2)$. -/
@[expose] noncomputable def dampedCollisionDenom (n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  1 + ((n : ℝ) + 1)⁻¹ * (a₁ + a₂ + b₁ + b₂ + a₁ * a₂ + b₁ * b₂)

/-- Evaluation formula for `dampedCollisionDenom`. -/
lemma dampedCollisionDenom_apply (n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    dampedCollisionDenom n a₁ a₂ b₁ b₂ =
      1 + ((n : ℝ) + 1)⁻¹ * (a₁ + a₂ + b₁ + b₂ + a₁ * a₂ + b₁ * b₂) := rfl

/-- Symmetry of `dampedCollisionDenom` under exchanging pre- and post-collisional pairs. -/
lemma dampedCollisionDenom_swap_pairs (n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    dampedCollisionDenom n b₁ b₂ a₁ a₂ = dampedCollisionDenom n a₁ a₂ b₁ b₂ := by
  dsimp only [dampedCollisionDenom]; ring

/-- Symmetry of `dampedCollisionDenom` in its first two arguments. -/
lemma dampedCollisionDenom_swap_first (n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    dampedCollisionDenom n a₂ a₁ b₁ b₂ = dampedCollisionDenom n a₁ a₂ b₁ b₂ := by
  dsimp only [dampedCollisionDenom]; ring

/-- Symmetry of `dampedCollisionDenom` in its last two arguments. -/
lemma dampedCollisionDenom_swap_second (n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    dampedCollisionDenom n a₁ a₂ b₂ b₁ = dampedCollisionDenom n a₁ a₂ b₁ b₂ := by
  dsimp only [dampedCollisionDenom]; ring

/-- Lower bound `1 ≤ dampedCollisionDenom` on nonnegative inputs. -/
lemma one_le_dampedCollisionDenom (n : ℕ) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    1 ≤ dampedCollisionDenom n a₁ a₂ b₁ b₂ := by
  dsimp only [dampedCollisionDenom]
  have hr : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hsum : 0 ≤ a₁ + a₂ + b₁ + b₂ + a₁ * a₂ + b₁ * b₂ := by positivity
  nlinarith

/-- Strict positivity of `dampedCollisionDenom` on nonnegative inputs. -/
lemma dampedCollisionDenom_pos (n : ℕ) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    0 < dampedCollisionDenom n a₁ a₂ b₁ b₂ :=
  lt_of_lt_of_le zero_lt_one (one_le_dampedCollisionDenom n ha₁ ha₂ hb₁ hb₂)

/-- Upper bound `t / dampedCollisionDenom ≤ n + 1` when `t` is bounded by the damping sum. -/
lemma div_dampedCollisionDenom_le_of_le (n : ℕ) {a₁ a₂ b₁ b₂ t : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (ht : t ≤ a₁ + a₂ + b₁ + b₂ + a₁ * a₂ + b₁ * b₂) :
    t / dampedCollisionDenom n a₁ a₂ b₁ b₂ ≤ (n : ℝ) + 1 := by
  have hD := dampedCollisionDenom_pos n ha₁ ha₂ hb₁ hb₂
  have hR : 0 < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hD]
  have hmul : ((n : ℝ) + 1) * dampedCollisionDenom n a₁ a₂ b₁ b₂ =
      ((n : ℝ) + 1) + (a₁ + a₂ + b₁ + b₂ + a₁ * a₂ + b₁ * b₂) := by
    dsimp only [dampedCollisionDenom]; field_simp [hR.ne']
  linarith

/-- Upper bound `a₁ * a₂ / dampedCollisionDenom ≤ n + 1` on nonnegative inputs. -/
lemma prod_div_dampedCollisionDenom_le (n : ℕ) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    a₁ * a₂ / dampedCollisionDenom n a₁ a₂ b₁ b₂ ≤ (n : ℝ) + 1 :=
  div_dampedCollisionDenom_le_of_le n ha₁ ha₂ hb₁ hb₂ (by nlinarith)

/-- Upper bound `b₂ / dampedCollisionDenom ≤ n + 1` on nonnegative inputs. -/
lemma single_div_dampedCollisionDenom_le (n : ℕ) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    b₂ / dampedCollisionDenom n a₁ a₂ b₁ b₂ ≤ (n : ℝ) + 1 :=
  div_dampedCollisionDenom_le_of_le n ha₁ ha₂ hb₁ hb₂ (by nlinarith)

private lemma abs_prod_div_dampedDenom_sub_fst (n : ℕ) {a₁ a₁' a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁' : 0 ≤ a₁') (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    |a₁ * a₂ / dampedCollisionDenom n a₁ a₂ b₁ b₂ -
        a₁' * a₂ / dampedCollisionDenom n a₁' a₂ b₁ b₂| ≤ ((n : ℝ) + 1) * |a₁ - a₁'| := by
  set D := dampedCollisionDenom n a₁ a₂ b₁ b₂
  set D' := dampedCollisionDenom n a₁' a₂ b₁ b₂
  have hD : 0 < D := dampedCollisionDenom_pos n ha₁ ha₂ hb₁ hb₂
  have hD' : 0 < D' := dampedCollisionDenom_pos n ha₁' ha₂ hb₁ hb₂
  set r : ℝ := ((n : ℝ) + 1)⁻¹
  set A : ℝ := 1 + r * (a₂ + b₁ + b₂ + b₁ * b₂)
  have hA_nn : 0 ≤ A := by positivity
  have hA_le : A ≤ D' := by
    have : D' = A + r * (1 + a₂) * a₁' := by dsimp only [D', A, r, dampedCollisionDenom]; ring
    rw [this]; nlinarith [show 0 ≤ r * (1 + a₂) * a₁' by positivity]
  have hdiff : a₁ * a₂ / D - a₁' * a₂ / D' = (a₂ / D) * (A / D') * (a₁ - a₁') := by
    have h1 : D = A + r * (1 + a₂) * a₁ := by dsimp only [D, A, r, dampedCollisionDenom]; ring
    have h2 : D' = A + r * (1 + a₂) * a₁' := by dsimp only [D', A, r, dampedCollisionDenom]; ring
    rw [div_sub_div _ _ hD.ne' hD'.ne', div_mul_div_comm, mul_div_right_comm, h1, h2]; ring
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (div_nonneg ha₂ hD.le),
    abs_of_nonneg (div_nonneg hA_nn hD'.le)]
  have ha₂_le : a₂ / D ≤ (n : ℝ) + 1 :=
    div_dampedCollisionDenom_le_of_le n ha₁ ha₂ hb₁ hb₂ (by nlinarith)
  have hprod : (a₂ / D) * (A / D') ≤ (n : ℝ) + 1 :=
    (mul_le_mul ha₂_le ((div_le_one hD').mpr hA_le)
      (div_nonneg hA_nn hD'.le) (by positivity)).trans_eq (mul_one _)
  exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)

private lemma abs_prod_div_dampedDenom_sub_thd (n : ℕ) {a₁ a₂ b₁ b₁' b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₁' : 0 ≤ b₁') (hb₂ : 0 ≤ b₂) :
    |a₁ * a₂ / dampedCollisionDenom n a₁ a₂ b₁ b₂ -
        a₁ * a₂ / dampedCollisionDenom n a₁ a₂ b₁' b₂| ≤ ((n : ℝ) + 1) * |b₁ - b₁'| := by
  set D := dampedCollisionDenom n a₁ a₂ b₁ b₂
  set D' := dampedCollisionDenom n a₁ a₂ b₁' b₂
  have hD : 0 < D := dampedCollisionDenom_pos n ha₁ ha₂ hb₁ hb₂
  have hD' : 0 < D' := dampedCollisionDenom_pos n ha₁ ha₂ hb₁' hb₂
  set r : ℝ := ((n : ℝ) + 1)⁻¹
  have hr_le : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hdiff : a₁ * a₂ / D - a₁ * a₂ / D' =
      (a₁ * a₂ / D) * (r * (1 + b₂) / D') * (b₁' - b₁) := by
    have hsub : D' - D = r * (1 + b₂) * (b₁' - b₁) := by
      dsimp only [D, D', r, dampedCollisionDenom]; ring
    rw [div_sub_div _ _ hD.ne' hD'.ne', div_mul_div_comm, mul_div_right_comm,
      show a₁ * a₂ * D' - D * (a₁ * a₂) = a₁ * a₂ * (D' - D) by ring, hsub]; ring
  rw [hdiff, abs_mul, abs_mul, abs_sub_comm b₁' b₁,
    abs_of_nonneg (div_nonneg (mul_nonneg ha₁ ha₂) hD.le),
    abs_of_nonneg (div_nonneg (by positivity) hD'.le)]
  have h2 : r * (1 + b₂) / D' ≤ 1 := by
    rw [div_le_one hD']
    have : D' = 1 + r * b₂ + r * (a₁ + a₂ + b₁' + a₁ * a₂ + b₁' * b₂) := by
      dsimp only [D', r, dampedCollisionDenom]; ring
    rw [this]; nlinarith [show 0 ≤ r * (a₁ + a₂ + b₁' + a₁ * a₂ + b₁' * b₂) by positivity]
  have hprod : (a₁ * a₂ / D) * (r * (1 + b₂) / D') ≤ (n : ℝ) + 1 :=
    (mul_le_mul (prod_div_dampedCollisionDenom_le n ha₁ ha₂ hb₁ hb₂) h2
      (by positivity) (by positivity)).trans_eq (mul_one _)
  exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)

/-- Four-coordinate Lipschitz bound for $(a_1, a_2, b_1, b_2) \mapsto a_1 a_2 / D_n$
on $[0, \infty)^4$. -/
lemma abs_prod_div_dampedDenom_sub_le (n : ℕ) {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (ha₁' : 0 ≤ a₁') (ha₂' : 0 ≤ a₂') (hb₁' : 0 ≤ b₁') (hb₂' : 0 ≤ b₂') :
    |a₁ * a₂ / dampedCollisionDenom n a₁ a₂ b₁ b₂ -
        a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁' b₂'| ≤
      ((n : ℝ) + 1) * (|a₁ - a₁'| + |a₂ - a₂'| + |b₁ - b₁'| + |b₂ - b₂'|) := by
  have h1 := abs_prod_div_dampedDenom_sub_fst n ha₁ ha₁' ha₂ hb₁ hb₂
  have h2 : |a₁' * a₂ / dampedCollisionDenom n a₁' a₂ b₁ b₂ -
      a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁ b₂| ≤ ((n : ℝ) + 1) * |a₂ - a₂'| := by
    simpa only [mul_comm a₂ a₁', mul_comm a₂' a₁',
      dampedCollisionDenom_swap_first n a₁' a₂ b₁ b₂,
      dampedCollisionDenom_swap_first n a₁' a₂' b₁ b₂] using
      abs_prod_div_dampedDenom_sub_fst n ha₂ ha₂' ha₁' hb₁ hb₂
  have h3 := abs_prod_div_dampedDenom_sub_thd n ha₁' ha₂' hb₁ hb₁' hb₂
  have h4 : |a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁' b₂ -
      a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁' b₂'| ≤ ((n : ℝ) + 1) * |b₂ - b₂'| := by
    simpa only [dampedCollisionDenom_swap_second n a₁' a₂' b₁' b₂,
      dampedCollisionDenom_swap_second n a₁' a₂' b₁' b₂'] using
      abs_prod_div_dampedDenom_sub_thd n ha₁' ha₂' hb₂ hb₂' hb₁'
  linarith [abs_sub_le (a₁ * a₂ / dampedCollisionDenom n a₁ a₂ b₁ b₂)
      (a₁' * a₂ / dampedCollisionDenom n a₁' a₂ b₁ b₂)
      (a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁' b₂'),
    abs_sub_le (a₁' * a₂ / dampedCollisionDenom n a₁' a₂ b₁ b₂)
      (a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁ b₂)
      (a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁' b₂'),
    abs_sub_le (a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁ b₂)
      (a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁' b₂)
      (a₁' * a₂' / dampedCollisionDenom n a₁' a₂' b₁' b₂')]

/-- Symmetric damped gain collision operator. -/
@[expose] noncomputable def dampedCollisionGainOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar, ∫ ω, truncBoltzmannKernel B n (v - vStar) ω *
      (g (elasticPostVel v vStar ω) * g (elasticPostVelStar v vStar ω)) /
      dampedCollisionDenom n (g (elasticPostVel v vStar ω)) (g (elasticPostVelStar v vStar ω))
        (g v) (g vStar)
    ∂sphereSurfaceMeasure d

/-- Definitional unfolding of `dampedCollisionGainOp`. -/
theorem dampedCollisionGainOp_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    dampedCollisionGainOp B n g v =
      ∫ vStar, ∫ ω, truncBoltzmannKernel B n (v - vStar) ω *
          (g (elasticPostVel v vStar ω) * g (elasticPostVelStar v vStar ω)) /
          dampedCollisionDenom n (g (elasticPostVel v vStar ω))
            (g (elasticPostVelStar v vStar ω)) (g v) (g vStar)
        ∂sphereSurfaceMeasure d := rfl

/-- Symmetric damped loss frequency. -/
@[expose] noncomputable def dampedCollisionLossFreq {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar, ∫ ω, truncBoltzmannKernel B n (v - vStar) ω * g vStar /
      dampedCollisionDenom n (g (elasticPostVel v vStar ω)) (g (elasticPostVelStar v vStar ω))
        (g v) (g vStar)
    ∂sphereSurfaceMeasure d

/-- Definitional unfolding of `dampedCollisionLossFreq`. -/
theorem dampedCollisionLossFreq_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    dampedCollisionLossFreq B n g v =
      ∫ vStar, ∫ ω, truncBoltzmannKernel B n (v - vStar) ω * g vStar /
          dampedCollisionDenom n (g (elasticPostVel v vStar ω))
            (g (elasticPostVelStar v vStar ω)) (g v) (g vStar)
        ∂sphereSurfaceMeasure d := rfl

/-- Symmetric damped loss collision operator. -/
@[expose] noncomputable def dampedCollisionLossOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g v * dampedCollisionLossFreq B n g v

/-- Evaluation formula for `dampedCollisionLossOp` as `g v * dampedCollisionLossFreq`. -/
lemma dampedCollisionLossOp_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    dampedCollisionLossOp B n g v = g v * dampedCollisionLossFreq B n g v := rfl

/-- Full symmetric damped Boltzmann collision operator. -/
@[expose] noncomputable def dampedCollisionOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dampedCollisionGainOp B n g v - dampedCollisionLossOp B n g v

/-- Evaluation formula for `dampedCollisionOp` as gain minus loss. -/
lemma dampedCollisionOp_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    dampedCollisionOp B n g v = dampedCollisionGainOp B n g v - dampedCollisionLossOp B n g v :=
  rfl

/-- Inner integrand of the damped velocity-space Boltzmann entropy dissipation. -/
@[expose] noncomputable def dampedEntropyDissipationIntegrand {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 /
      dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
        (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2)) *
    (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
      g q.1.1 * g q.1.2) *
    Real.log ((g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)) /
      (g q.1.1 * g q.1.2))

/-- Definitional unfolding of `dampedEntropyDissipationIntegrand`. -/
theorem dampedEntropyDissipationIntegrand_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    dampedEntropyDissipationIntegrand B n g q =
      (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 /
          dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
            (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2)) *
        (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
          g q.1.1 * g q.1.2) *
        Real.log ((g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)) /
          (g q.1.1 * g q.1.2)) := rfl

/-- Velocity-space damped Boltzmann entropy dissipation functional. -/
@[expose] noncomputable def dampedEntropyDissipation {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    ∫ ω, (truncBoltzmannKernel B n (p.1 - p.2) ω /
        dampedCollisionDenom n (g (elasticPostVel p.1 p.2 ω)) (g (elasticPostVelStar p.1 p.2 ω))
          (g p.1) (g p.2)) *
      (g (elasticPostVel p.1 p.2 ω) * g (elasticPostVelStar p.1 p.2 ω) - g p.1 * g p.2) *
      Real.log ((g (elasticPostVel p.1 p.2 ω) * g (elasticPostVelStar p.1 p.2 ω)) /
        (g p.1 * g p.2))
    ∂sphereSurfaceMeasure d

/-- Definitional unfolding of `dampedEntropyDissipation`. -/
theorem dampedEntropyDissipation_def
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    dampedEntropyDissipation B n g =
      (1 / 4 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∫ ω, dampedEntropyDissipationIntegrand B n g (p, ω) ∂sphereSurfaceMeasure d := rfl

/-- Kernel-volume constant $C_n = (n + 1) \cdot \omega(\mathbb{S}^{d-1}) \cdot
\mathrm{vol}(\overline{B}(0, n + 1))$. -/
@[expose] noncomputable def dampedKernelConst (d n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (sphereSurfaceMeasure d).real Set.univ *
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1))

/-- Definitional unfolding of `dampedKernelConst`. -/
theorem dampedKernelConst_def (d n : ℕ) :
    dampedKernelConst d n =
      ((n : ℝ) + 1) * (sphereSurfaceMeasure d).real Set.univ *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)) := rfl

/-- Damping rate constant $\lambda_n = (n + 1) C_n$. -/
@[expose] noncomputable def dampedRateConst (d n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * dampedKernelConst d n

/-- Definitional unfolding of `dampedRateConst`. -/
theorem dampedRateConst_def (d n : ℕ) :
    dampedRateConst d n = ((n : ℝ) + 1) * dampedKernelConst d n := rfl

/-- Nonnegativity of `dampedKernelConst`. -/
lemma dampedKernelConst_nonneg (d n : ℕ) : 0 ≤ dampedKernelConst d n := by
  dsimp only [dampedKernelConst]; positivity

/-- Nonnegativity of `dampedRateConst`. -/
lemma dampedRateConst_nonneg (d n : ℕ) : 0 ≤ dampedRateConst d n :=
  mul_nonneg (by positivity) (dampedKernelConst_nonneg d n)

private lemma volume_real_closedBall_eq_zero (v : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    volume.real (Metric.closedBall v R) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  have hpre : Metric.closedBall v R =
      (fun w ↦ w + (-v)) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    ext w; simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  simp only [Measure.real, hpre, measure_preimage_add_right]

private lemma integrable_indicator_closedBall_const (v : EuclideanSpace ℝ (Fin d)) (R c : ℝ) :
    Integrable ((Metric.closedBall v R).indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ c))
      volume :=
  (integrableOn_const (measure_closedBall_lt_top (x := v) (r := R)).ne).integrable_indicator
    Metric.isClosed_closedBall.measurableSet

/-- Product integrability and `dampedKernelConst` integral bound for `truncBoltzmannKernel`. -/
lemma integrable_truncKernel_prod
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2) (volume.prod (sphereSurfaceMeasure d)) ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      truncBoltzmannKernel B n (v - p.1) p.2 ∂(volume.prod (sphereSurfaceMeasure d))) ≤
      dampedKernelConst d n := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2) :=
    measurable_truncBoltzmannKernel_comp hB.measurable n
      (measurable_const.sub measurable_fst) measurable_snd
  set R : ℝ := (n : ℝ) + 1
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (Metric.closedBall v R).indicator (fun _ ↦ R) p.1 * (1 : ℝ))
      (volume.prod (sphereSurfaceMeasure d)) :=
    (integrable_indicator_closedBall_const v R R).mul_prod (integrable_const 1)
  have hle : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      truncBoltzmannKernel B n (v - p.1) p.2 ≤
        (Metric.closedBall v R).indicator (fun _ ↦ R) p.1 * 1 := fun p ↦ by
    rw [mul_one]
    by_cases hmem : p.1 ∈ Metric.closedBall v R
    · rw [indicator_of_mem hmem]; exact truncBoltzmannKernel_le_cast n _ _
    · rw [indicator_of_notMem hmem]
      have hgt : R < ‖v - p.1‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hmem
      rw [truncBoltzmannKernel_eq_zero_of_gt hgt]
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2) (volume.prod (sphereSurfaceMeasure d)) :=
    hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _)]; exact hle p)
  refine ⟨hint, ?_⟩
  calc (∫ p, truncBoltzmannKernel B n (v - p.1) p.2 ∂(volume.prod (sphereSurfaceMeasure d)))
      ≤ ∫ p, (Metric.closedBall v R).indicator (fun _ ↦ R) p.1 * (1 : ℝ)
          ∂(volume.prod (sphereSurfaceMeasure d)) := integral_mono hint hdom hle
    _ = (∫ w, (Metric.closedBall v R).indicator (fun _ ↦ R) w) *
          (∫ _ω, (1 : ℝ) ∂sphereSurfaceMeasure d) :=
        integral_prod_mul (fun w ↦ (Metric.closedBall v R).indicator (fun _ ↦ R) w)
          (fun _ ↦ (1 : ℝ))
    _ = dampedKernelConst d n := by
        rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
          integral_const, smul_eq_mul, smul_eq_mul, mul_one, volume_real_closedBall_eq_zero]
        dsimp only [dampedKernelConst, R]; ring

private lemma measurable_elasticPostVel_pair :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2)) := by
  refine Measurable.prod ?_ measurable_snd
  have hc1 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hc2 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  exact hc1.measurable.prodMk hc2.measurable

private lemma measurable_dampedSlice_aux
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Measurable (Function.uncurry B)) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2 *
        (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2)) /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1)) ∧
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2 * g p.1 /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1)) := by
  have hmK : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2) :=
    measurable_truncBoltzmannKernel_comp hB n (measurable_const.sub measurable_fst) measurable_snd
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel v p.1 p.2) := by simp only [elasticPostVel_apply]; fun_prop
  have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar v p.1 p.2) := by simp only [elasticPostVelStar_apply]; fun_prop
  have hm1 := hg.comp hc1.measurable
  have hm2 := hg.comp hc2.measurable
  have hmg1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1) :=
    hg.comp measurable_fst
  have hmD : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
        (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1)) := by
    dsimp only [dampedCollisionDenom]
    exact measurable_const.add (measurable_const.mul
      (((((hm1.add hm2).add measurable_const).add hmg1).add (hm1.mul hm2)).add
        (measurable_const.mul hmg1)))
  exact ⟨(hmK.mul (hm1.mul hm2)).div hmD, (hmK.mul hmg1).div hmD⟩

private lemma integrable_dampedGainAndLoss_inner
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2 *
        (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2)) /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1))
      (volume.prod (sphereSurfaceMeasure d)) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2 * g p.1 /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1))
      (volume.prod (sphereSurfaceMeasure d)) := by
  have hK := (integrable_truncKernel_prod hB n v).1.const_mul ((n : ℝ) + 1)
  obtain ⟨hm1, hm2⟩ := measurable_dampedSlice_aux hB.measurable n hg v
  refine ⟨hK.mono' hm1.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_),
    hK.mono' hm2.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)⟩
  · have hD : 0 < dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
        (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) :=
      dampedCollisionDenom_pos n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _)
        (mul_nonneg (hg_nn _) (hg_nn _))) hD.le), mul_div_assoc, mul_comm ((n : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left
      (prod_div_dampedCollisionDenom_le n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _))
      (truncBoltzmannKernel_nonneg hB.nonneg n _ _)
  · have hD : 0 < dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
        (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) :=
      dampedCollisionDenom_pos n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _)
        (hg_nn _)) hD.le), mul_div_assoc, mul_comm ((n : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left
      (single_div_dampedCollisionDenom_le n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _))
      (truncBoltzmannKernel_nonneg hB.nonneg n _ _)

/-- Nonnegativity of `dampedCollisionGainOp` on nonnegative functions. -/
lemma dampedCollisionGainOp_nonneg
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ z ω, 0 ≤ B z ω) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ v, 0 ≤ g v) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dampedCollisionGainOp B n g v :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    div_nonneg (mul_nonneg (truncBoltzmannKernel_nonneg hB n _ _)
      (mul_nonneg (hg_nn _) (hg_nn _)))
      (dampedCollisionDenom_pos n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)).le

/-- Nonnegativity of `dampedCollisionLossFreq` on nonnegative functions. -/
lemma dampedCollisionLossFreq_nonneg
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ z ω, 0 ≤ B z ω) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ v, 0 ≤ g v) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dampedCollisionLossFreq B n g v :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    div_nonneg (mul_nonneg (truncBoltzmannKernel_nonneg hB n _ _) (hg_nn _))
      (dampedCollisionDenom_pos n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)).le

private lemma integral_le_dampedRateConst
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ) (v : EuclideanSpace ℝ (Fin d))
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Integrable F (volume.prod (sphereSurfaceMeasure d)))
    (hle : ∀ p, F p ≤ ((n : ℝ) + 1) * truncBoltzmannKernel B n (v - p.1) p.2) :
    (∫ vStar, ∫ ω, F (vStar, ω) ∂sphereSurfaceMeasure d) ≤ dampedRateConst d n := by
  have hK := integrable_truncKernel_prod hB n v
  rw [← integral_prod _ hF, dampedRateConst_def]
  calc (∫ p, F p ∂(volume.prod (sphereSurfaceMeasure d)))
      ≤ ∫ p, ((n : ℝ) + 1) * truncBoltzmannKernel B n (v - p.1) p.2
          ∂(volume.prod (sphereSurfaceMeasure d)) := integral_mono hF (hK.1.const_mul _) hle
    _ = ((n : ℝ) + 1) * ∫ p, truncBoltzmannKernel B n (v - p.1) p.2
          ∂(volume.prod (sphereSurfaceMeasure d)) := integral_const_mul _ _
    _ ≤ ((n : ℝ) + 1) * dampedKernelConst d n := mul_le_mul_of_nonneg_left hK.2 (by positivity)

/-- Uniform upper bound `dampedCollisionGainOp ≤ dampedRateConst` on nonnegative functions. -/
lemma dampedCollisionGainOp_le
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (v : EuclideanSpace ℝ (Fin d)) :
    dampedCollisionGainOp B n g v ≤ dampedRateConst d n :=
  integral_le_dampedRateConst hB n v (integrable_dampedGainAndLoss_inner hB n hg hg_nn v).1
    fun p ↦ by
      rw [mul_div_assoc, mul_comm ((n : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left
        (prod_div_dampedCollisionDenom_le n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _))
        (truncBoltzmannKernel_nonneg hB.nonneg n _ _)

/-- Uniform upper bound `dampedCollisionLossFreq ≤ dampedRateConst` on nonnegative functions. -/
lemma dampedCollisionLossFreq_le
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (v : EuclideanSpace ℝ (Fin d)) :
    dampedCollisionLossFreq B n g v ≤ dampedRateConst d n :=
  integral_le_dampedRateConst hB n v (integrable_dampedGainAndLoss_inner hB n hg hg_nn v).2
    fun p ↦ by
      rw [mul_div_assoc, mul_comm ((n : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left
        (single_div_dampedCollisionDenom_le n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _))
        (truncBoltzmannKernel_nonneg hB.nonneg n _ _)

/-- Iterated-integral representation of `dampedCollisionLossOp`. -/
lemma dampedCollisionLossOp_eq_integral
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    dampedCollisionLossOp B n g v =
      ∫ vStar, ∫ ω, truncBoltzmannKernel B n (v - vStar) ω * (g v * g vStar) /
        dampedCollisionDenom n (g (elasticPostVel v vStar ω)) (g (elasticPostVelStar v vStar ω))
          (g v) (g vStar)
      ∂sphereSurfaceMeasure d := by
  simp only [dampedCollisionLossOp, dampedCollisionLossFreq, ← integral_const_mul]
  congr 1; ext vStar; congr 1; ext ω; ring

/-- Uniform upper bound `dampedCollisionLossOp ≤ dampedRateConst` on nonnegative functions. -/
lemma dampedCollisionLossOp_le
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (v : EuclideanSpace ℝ (Fin d)) :
    dampedCollisionLossOp B n g v ≤ dampedRateConst d n := by
  rw [dampedCollisionLossOp_eq_integral]
  have hL : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2 * (g v * g p.1) /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1))
      (volume.prod (sphereSurfaceMeasure d)) :=
    ((integrable_dampedGainAndLoss_inner hB n hg hg_nn v).2.const_mul (g v)).congr
      (Eventually.of_forall fun p ↦ by ring)
  refine integral_le_dampedRateConst hB n v hL fun p ↦ ?_
  rw [mul_div_assoc, mul_comm ((n : ℝ) + 1)]
  have hle := prod_div_dampedCollisionDenom_le n (hg_nn v) (hg_nn p.1)
    (hg_nn (elasticPostVel v p.1 p.2)) (hg_nn (elasticPostVelStar v p.1 p.2))
  rw [dampedCollisionDenom_swap_pairs] at hle
  exact mul_le_mul_of_nonneg_left hle (truncBoltzmannKernel_nonneg hB.nonneg n _ _)

/-- Uniform $L^\infty$ bound `|dampedCollisionOp| ≤ dampedRateConst` on nonnegative functions. -/
lemma abs_dampedCollisionOp_le
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (v : EuclideanSpace ℝ (Fin d)) :
    |dampedCollisionOp B n g v| ≤ dampedRateConst d n := by
  rw [dampedCollisionOp_apply, abs_le]
  have h3 : 0 ≤ dampedCollisionLossOp B n g v :=
    mul_nonneg (hg_nn v) (dampedCollisionLossFreq_nonneg hB.nonneg n hg_nn v)
  exact ⟨by linarith [dampedCollisionGainOp_nonneg hB.nonneg n hg_nn v,
      dampedCollisionLossOp_le hB n hg hg_nn v],
    by linarith [dampedCollisionGainOp_le hB n hg hg_nn v]⟩

private lemma dampedCollisionOp_eq_prod_integral
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2 *
        (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2) /
          dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
            (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) -
        g v * g p.1 /
          dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
            (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1)))
      (volume.prod (sphereSurfaceMeasure d)) ∧
    dampedCollisionOp B n g v =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        truncBoltzmannKernel B n (v - p.1) p.2 *
          (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2) /
            dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
              (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) -
          g v * g p.1 /
            dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
              (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1))
        ∂(volume.prod (sphereSurfaceMeasure d)) := by
  obtain ⟨hG, hLf⟩ := integrable_dampedGainAndLoss_inner hB n hg hg_nn v
  have hL : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2 * (g v * g p.1) /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1))
      (volume.prod (sphereSurfaceMeasure d)) :=
    (hLf.const_mul (g v)).congr (Eventually.of_forall fun p ↦ by ring)
  have hEq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      truncBoltzmannKernel B n (v - p.1) p.2 *
        (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2)) /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) -
      truncBoltzmannKernel B n (v - p.1) p.2 * (g v * g p.1) /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) =
      truncBoltzmannKernel B n (v - p.1) p.2 *
        (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2) /
          dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
            (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) -
        g v * g p.1 /
          dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
            (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1)) := fun _ ↦ by ring
  refine ⟨(hG.sub hL).congr (Eventually.of_forall hEq), ?_⟩
  rw [dampedCollisionOp_apply, dampedCollisionGainOp_apply, dampedCollisionLossOp_eq_integral,
    ← integral_prod _ hG, ← integral_prod _ hL, ← integral_sub hG hL]
  exact integral_congr_ae (Eventually.of_forall hEq)

/-- Global $L^\infty$ Lipschitz bound for `dampedCollisionOp` on nonnegative functions. -/
theorem abs_dampedCollisionOp_sub_le
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : Measurable g₁) (hg₁_nn : ∀ v, 0 ≤ g₁ v)
    (hg₂ : Measurable g₂) (hg₂_nn : ∀ v, 0 ≤ g₂ v)
    {M : ℝ} (hM : ∀ v, |g₁ v - g₂ v| ≤ M) (v : EuclideanSpace ℝ (Fin d)) :
    |dampedCollisionOp B n g₁ v - dampedCollisionOp B n g₂ v| ≤
      8 * dampedRateConst d n * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM v)
  have hK := integrable_truncKernel_prod hB n v
  obtain ⟨hI1, hEq1⟩ := dampedCollisionOp_eq_prod_integral hB n hg₁ hg₁_nn v
  obtain ⟨hI2, hEq2⟩ := dampedCollisionOp_eq_prod_integral hB n hg₂ hg₂_nn v
  rw [hEq1, hEq2, ← integral_sub hI1 hI2]
  calc |∫ p, _ ∂(volume.prod (sphereSurfaceMeasure d))|
      ≤ ∫ p, |_ - _| ∂(volume.prod (sphereSurfaceMeasure d)) := abs_integral_le_integral_abs
    _ ≤ ∫ p, 8 * ((n : ℝ) + 1) * M * truncBoltzmannKernel B n (v - p.1) p.2
          ∂(volume.prod (sphereSurfaceMeasure d)) := by
        refine integral_mono (hI1.sub hI2).abs (hK.1.const_mul _) fun p ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _)]
        have hlip1 := abs_prod_div_dampedDenom_sub_le n (hg₁_nn (elasticPostVel v p.1 p.2))
          (hg₁_nn (elasticPostVelStar v p.1 p.2)) (hg₁_nn v) (hg₁_nn p.1)
          (hg₂_nn (elasticPostVel v p.1 p.2)) (hg₂_nn (elasticPostVelStar v p.1 p.2))
          (hg₂_nn v) (hg₂_nn p.1)
        have hlip2 := abs_prod_div_dampedDenom_sub_le n (hg₁_nn v) (hg₁_nn p.1)
          (hg₁_nn (elasticPostVel v p.1 p.2)) (hg₁_nn (elasticPostVelStar v p.1 p.2))
          (hg₂_nn v) (hg₂_nn p.1)
          (hg₂_nn (elasticPostVel v p.1 p.2)) (hg₂_nn (elasticPostVelStar v p.1 p.2))
        rw [dampedCollisionDenom_swap_pairs n (g₁ (elasticPostVel v p.1 p.2))
            (g₁ (elasticPostVelStar v p.1 p.2)) (g₁ v) (g₁ p.1),
          dampedCollisionDenom_swap_pairs n (g₂ (elasticPostVel v p.1 p.2))
            (g₂ (elasticPostVelStar v p.1 p.2)) (g₂ v) (g₂ p.1)] at hlip2
        have hsum_le : |g₁ (elasticPostVel v p.1 p.2) - g₂ (elasticPostVel v p.1 p.2)| +
            |g₁ (elasticPostVelStar v p.1 p.2) - g₂ (elasticPostVelStar v p.1 p.2)| +
            |g₁ v - g₂ v| + |g₁ p.1 - g₂ p.1| ≤ 4 * M := by
          linarith [hM (elasticPostVel v p.1 p.2), hM (elasticPostVelStar v p.1 p.2),
            hM v, hM p.1]
        set A₁ := g₁ (elasticPostVel v p.1 p.2) * g₁ (elasticPostVelStar v p.1 p.2) /
            dampedCollisionDenom n (g₁ (elasticPostVel v p.1 p.2))
              (g₁ (elasticPostVelStar v p.1 p.2)) (g₁ v) (g₁ p.1)
        set B₁ := g₁ v * g₁ p.1 /
            dampedCollisionDenom n (g₁ (elasticPostVel v p.1 p.2))
              (g₁ (elasticPostVelStar v p.1 p.2)) (g₁ v) (g₁ p.1)
        set A₂ := g₂ (elasticPostVel v p.1 p.2) * g₂ (elasticPostVelStar v p.1 p.2) /
            dampedCollisionDenom n (g₂ (elasticPostVel v p.1 p.2))
              (g₂ (elasticPostVelStar v p.1 p.2)) (g₂ v) (g₂ p.1)
        set B₂ := g₂ v * g₂ p.1 /
            dampedCollisionDenom n (g₂ (elasticPostVel v p.1 p.2))
              (g₂ (elasticPostVelStar v p.1 p.2)) (g₂ v) (g₂ p.1)
        have hdiff_le : |(A₁ - B₁) - (A₂ - B₂)| ≤ 8 * ((n : ℝ) + 1) * M := by
          have htri : |(A₁ - B₁) - (A₂ - B₂)| ≤ |A₁ - A₂| + |B₁ - B₂| := by
            rw [show (A₁ - B₁) - (A₂ - B₂) = (A₁ - A₂) - (B₁ - B₂) by ring]; exact abs_sub _ _
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
        calc truncBoltzmannKernel B n (v - p.1) p.2 * |(A₁ - B₁) - (A₂ - B₂)|
            ≤ truncBoltzmannKernel B n (v - p.1) p.2 * (8 * ((n : ℝ) + 1) * M) :=
              mul_le_mul_of_nonneg_left hdiff_le (truncBoltzmannKernel_nonneg hB.nonneg n _ _)
          _ = 8 * ((n : ℝ) + 1) * M * truncBoltzmannKernel B n (v - p.1) p.2 := by ring
    _ = 8 * ((n : ℝ) + 1) * M * ∫ p, truncBoltzmannKernel B n (v - p.1) p.2
          ∂(volume.prod (sphereSurfaceMeasure d)) := integral_const_mul _ _
    _ ≤ 8 * ((n : ℝ) + 1) * M * dampedKernelConst d n :=
        mul_le_mul_of_nonneg_left hK.2 (by positivity)
    _ = 8 * dampedRateConst d n * M := by rw [dampedRateConst_def]; ring

/-! #### Damped Four-Fold Symmetrization and Conservation Identities -/

/-- Two-particle damped gain collision integrand on $(\mathbb{R}^d \times \mathbb{R}^d) \times
\mathbb{S}^{d-1}$. -/
@[expose] noncomputable def dampedGainIntegrand
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
    (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)) /
    dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
      (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) * φ q.1.1

/-- Definitional unfolding of `dampedGainIntegrand`. -/
theorem dampedGainIntegrand_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    dampedGainIntegrand B n g φ q =
      truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
        (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)) /
        dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
          (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) * φ q.1.1 := rfl

/-- Two-particle damped loss collision integrand on $(\mathbb{R}^d \times \mathbb{R}^d) \times
\mathbb{S}^{d-1}$. -/
@[expose] noncomputable def dampedLossIntegrand
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * (g q.1.1 * g q.1.2) /
    dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
      (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) * φ q.1.1

/-- Definitional unfolding of `dampedLossIntegrand`. -/
theorem dampedLossIntegrand_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    dampedLossIntegrand B n g φ q =
      truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * (g q.1.1 * g q.1.2) /
        dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
          (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) * φ q.1.1 := rfl

/-- Post-collisional velocity displacement bound `‖v - v'‖ ≤ ‖v - v_*‖` for unit `ω`. -/
lemma norm_sub_elasticPostVel_le (v vStar : EuclideanSpace ℝ (Fin d))
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    ‖v - elasticPostVel v vStar ω‖ ≤ ‖v - vStar‖ := by
  rw [elasticPostVel_apply, sub_sub_cancel, norm_smul, Real.norm_eq_abs, hω, mul_one]
  simpa [hω] using abs_real_inner_le_norm (v - vStar) ω

private lemma integrable_swap_damped
    {K : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    Integrable (fun q ↦ K (q.1.swap, q.2)) ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
  (((⟨measurable_swap, Measure.prod_swap⟩ :
    MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume)).prod
      (MeasurePreserving.id (sphereSurfaceMeasure d))).integrable_comp_emb
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).measurableEmbedding)).mpr hK

private lemma integral_swap_damped
    {K : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ} :
    (∫ q, K (q.1.swap, q.2) ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, K q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
  ((⟨measurable_swap, Measure.prod_swap⟩ :
    MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume)).prod
      (MeasurePreserving.id (sphereSurfaceMeasure d))).integral_comp
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).measurableEmbedding) K

private lemma integrable_elasticPost_damped
    {K : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable K)
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    Integrable
      (fun q ↦ K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have hm : Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2)) :=
    hK_meas.comp measurable_elasticPostVel_pair
  have hK' := (integrable_prod_iff' hK_meas.aestronglyMeasurable).mp hK
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨?_, hK'.2.congr ?_⟩
  · filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d), hK'.1] with ω hω hω_int
    exact ((measurePreserving_elasticCollisionEquiv ω hω).integrable_comp_emb
      (elasticCollisionEquiv ω hω).toHomeomorph.measurableEmbedding).mpr hω_int
  · filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
    exact (integral_elasticPostVel_eq hω (fun u uStar ↦ ‖K ((u, uStar), ω)‖)).symm

private lemma integral_elasticPost_damped
    {K : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable K)
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ q, K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, K q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  rw [integral_prod_symm _ (integrable_elasticPost_damped hK_meas hK), integral_prod_symm _ hK]
  refine integral_congr_ae ?_
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
  exact integral_elasticPostVel_eq hω (fun u uStar ↦ K ((u, uStar), ω))

private lemma measurable_dampedGainAndLoss
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Measurable (Function.uncurry B)) (n : ℕ)
    {g φ : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hφ : Measurable φ) :
    Measurable (dampedGainIntegrand B n g φ) ∧ Measurable (dampedLossIntegrand B n g φ) := by
  have hmK : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2) :=
    measurable_truncBoltzmannKernel_comp hB n
      (measurable_fst.fst.sub measurable_fst.snd) measurable_snd
  have hm1 := hg.comp measurable_elasticPostVel_pair.fst.fst
  have hm2 := hg.comp measurable_elasticPostVel_pair.fst.snd
  have hmg1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ g q.1.1) := hg.comp measurable_fst.fst
  have hmg2 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ g q.1.2) := hg.comp measurable_fst.snd
  have hmD : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
        (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2)) := by
    dsimp only [dampedCollisionDenom]
    exact measurable_const.add (measurable_const.mul
      (((((hm1.add hm2).add hmg1).add hmg2).add (hm1.mul hm2)).add (hmg1.mul hmg2)))
  exact ⟨((hmK.mul (hm1.mul hm2)).div hmD).mul (hφ.comp measurable_fst.fst),
    ((hmK.mul (hmg1.mul hmg2)).div hmD).mul (hφ.comp measurable_fst.fst)⟩

/-- Four-fold Darrozès–Guiraud symmetrization identity for the symmetric damped collision
operator. -/
theorem integral_dampedCollisionOp_mul_eq
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g φ : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hφ : Measurable φ)
    (hGain : Integrable (dampedGainIntegrand B n g φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (dampedLossIntegrand B n g φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 /
          dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
            (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2)) *
        (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
          g q.1.1 * g q.1.2) *
        (φ q.1.1 + φ q.1.2 - φ (elasticPostVel q.1.1 q.1.2 q.2) -
          φ (elasticPostVelStar q.1.1 q.1.2 q.2)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ v, dampedCollisionOp B n g v * φ v) =
      (1 / 4 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∫ ω, (truncBoltzmannKernel B n (p.1 - p.2) ω /
            dampedCollisionDenom n (g (elasticPostVel p.1 p.2 ω))
              (g (elasticPostVelStar p.1 p.2 ω)) (g p.1) (g p.2)) *
          (g (elasticPostVel p.1 p.2 ω) * g (elasticPostVelStar p.1 p.2 ω) - g p.1 * g p.2) *
          (φ p.1 + φ p.2 - φ (elasticPostVel p.1 p.2 ω) - φ (elasticPostVelStar p.1 p.2 ω))
          ∂sphereSurfaceMeasure d := by
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  have hBn := isBoltzmannCollisionKernel_truncBoltzmannKernel hB n
  obtain ⟨hGm, hLm⟩ := measurable_dampedGainAndLoss hB.measurable n hg hφ
  let four : ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ) → _ := fun K q ↦
    (K q + K (q.1.swap, q.2)) +
      (K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2) +
        K ((elasticPostVel q.1.2 q.1.1 q.2, elasticPostVelStar q.1.2 q.1.1 q.2), q.2))
  have hfour_int : ∀ {K}, Measurable K → Integrable K μ → Integrable (four K) μ :=
    fun hKm hKi ↦ by
      have h2 := integrable_elasticPost_damped hKm hKi
      exact (hKi.add (integrable_swap_damped hKi)).add (h2.add (integrable_swap_damped h2))
  have hfour_eq : ∀ {K}, Measurable K → Integrable K μ →
      (∫ q, four K q ∂μ) = 4 * ∫ q, K q ∂μ := fun {K} hKm hKi ↦ by
    have h1 := integrable_swap_damped hKi
    have h2 := integrable_elasticPost_damped hKm hKi
    have h3 := integrable_swap_damped h2
    have h3_eq := integral_swap_damped
      (K := fun q ↦ K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2))
    dsimp only [Prod.fst_swap, Prod.snd_swap] at h3 h3_eq
    have h12 : Integrable (fun q ↦ K q + K (q.1.swap, q.2)) μ := hKi.add h1
    have h34 : Integrable
        (fun q ↦ K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2) +
          K ((elasticPostVel q.1.2 q.1.1 q.2, elasticPostVelStar q.1.2 q.1.1 q.2), q.2)) μ :=
      h2.add h3
    dsimp only [four]
    rw [integral_add h12 h34, integral_add hKi h1, integral_add h2 h3,
      integral_swap_damped (K := K), h3_eq, integral_elasticPost_damped hKm hKi]; ring
  have hG4 := hfour_int hGm hGain
  have hL4 := hfour_int hLm hLoss
  have hae_eq : (fun q ↦ four (dampedGainIntegrand B n g φ) q -
        four (dampedLossIntegrand B n g φ) q) =ᵐ[μ]
      fun q ↦ (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 /
          dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
            (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2)) *
        (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
          g q.1.1 * g q.1.2) *
        (φ q.1.1 + φ q.1.2 - φ (elasticPostVel q.1.1 q.1.2 q.2) -
          φ (elasticPostVelStar q.1.1 q.1.2 q.2)) := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q hω
    have hB_swap : truncBoltzmannKernel B n (q.1.2 - q.1.1) q.2 =
        truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 := by
      rw [show q.1.2 - q.1.1 = -(q.1.1 - q.1.2) by abel, hBn.neg_left _ hω]
    dsimp only [four, dampedGainIntegrand, dampedLossIntegrand, Prod.fst_swap, Prod.snd_swap]
    rw [hBn.elasticPostVel_sub q.1.1 q.1.2 hω,
      (hBn.elasticPostVel_sub q.1.2 q.1.1 hω).trans hB_swap, hB_swap,
      elasticPostVel_involutive q.1.1 q.1.2 hω, elasticPostVelStar_involutive q.1.1 q.1.2 hω,
      elasticPostVel_involutive q.1.2 q.1.1 hω, elasticPostVelStar_involutive q.1.2 q.1.1 hω,
      elasticPostVel_swap q.1.1 q.1.2 q.2, elasticPostVelStar_swap q.1.1 q.1.2 q.2]
    have hD1 : dampedCollisionDenom n (g (elasticPostVelStar q.1.1 q.1.2 q.2))
        (g (elasticPostVel q.1.1 q.1.2 q.2)) (g q.1.2) (g q.1.1) =
        dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
          (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) := by
      dsimp only [dampedCollisionDenom]; ring
    have hD2 : dampedCollisionDenom n (g q.1.1) (g q.1.2) (g (elasticPostVel q.1.1 q.1.2 q.2))
        (g (elasticPostVelStar q.1.1 q.1.2 q.2)) =
        dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
          (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) := by
      dsimp only [dampedCollisionDenom]; ring
    have hD3 : dampedCollisionDenom n (g q.1.2) (g q.1.1) (g (elasticPostVelStar q.1.1 q.1.2 q.2))
        (g (elasticPostVel q.1.1 q.1.2 q.2)) =
        dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
          (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) := by
      dsimp only [dampedCollisionDenom]; ring
    rw [hD1, hD2, hD3]; ring
  have hSym_int := (hG4.sub hL4).congr hae_eq
  refine ⟨hSym_int, ?_⟩
  have hSym_val : (∫ q, (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 /
          dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
            (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2)) *
        (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
          g q.1.1 * g q.1.2) *
        (φ q.1.1 + φ q.1.2 - φ (elasticPostVel q.1.1 q.1.2 q.2) -
          φ (elasticPostVelStar q.1.1 q.1.2 q.2)) ∂μ) =
      4 * ((∫ q, dampedGainIntegrand B n g φ q ∂μ) -
        ∫ q, dampedLossIntegrand B n g φ q ∂μ) := by
    rw [← integral_congr_ae hae_eq, integral_sub hG4 hL4, hfour_eq hGm hGain, hfour_eq hLm hLoss]
    ring
  have hGain_pt : ∀ v, (∫ vStar, ∫ ω, dampedGainIntegrand B n g φ ((v, vStar), ω)
      ∂sphereSurfaceMeasure d) = dampedCollisionGainOp B n g v * φ v := fun v ↦ by
    dsimp only [dampedCollisionGainOp, dampedGainIntegrand]; rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ integral_mul_const (φ v) _)
  have hLoss_pt : ∀ v, (∫ vStar, ∫ ω, dampedLossIntegrand B n g φ ((v, vStar), ω)
      ∂sphereSurfaceMeasure d) = dampedCollisionLossOp B n g v * φ v := fun v ↦ by
    rw [dampedCollisionLossOp_eq_integral]; dsimp only [dampedLossIntegrand]
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ integral_mul_const (φ v) _)
  have hGain_iter : (∫ q, dampedGainIntegrand B n g φ q ∂μ) =
      ∫ v, dampedCollisionGainOp B n g v * φ v := by
    rw [integral_prod _ hGain, integral_prod _ hGain.integral_prod_left]; simp_rw [hGain_pt]
  have hLoss_iter : (∫ q, dampedLossIntegrand B n g φ q ∂μ) =
      ∫ v, dampedCollisionLossOp B n g v * φ v := by
    rw [integral_prod _ hLoss, integral_prod _ hLoss.integral_prod_left]; simp_rw [hLoss_pt]
  have hLHS : (∫ v, dampedCollisionOp B n g v * φ v) =
      (∫ v, dampedCollisionGainOp B n g v * φ v) - ∫ v, dampedCollisionLossOp B n g v * φ v := by
    simp_rw [dampedCollisionOp_apply, sub_mul]
    exact integral_sub
      (hGain.integral_prod_left.integral_prod_left.congr (Eventually.of_forall hGain_pt))
      (hLoss.integral_prod_left.integral_prod_left.congr (Eventually.of_forall hLoss_pt))
  have hRHS := (integral_prod _ hSym_int).symm
  dsimp only at hRHS
  rw [hLHS, ← hGain_iter, ← hLoss_iter, Measure.volume_eq_prod, hRHS, hSym_val]; ring

/-- Nonnegativity of `dampedEntropyDissipation` for strictly positive velocity distributions. -/
theorem dampedEntropyDissipation_nonneg
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ z ω, 0 ≤ B z ω) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_pos : ∀ v, 0 < g v) :
    0 ≤ dampedEntropyDissipation B n g := by
  dsimp only [dampedEntropyDissipation]
  refine mul_nonneg (by positivity) (integral_nonneg fun p ↦ integral_nonneg fun ω ↦ ?_)
  rw [mul_assoc]
  have hD : 0 < dampedCollisionDenom n (g (elasticPostVel p.1 p.2 ω))
      (g (elasticPostVelStar p.1 p.2 ω)) (g p.1) (g p.2) :=
    dampedCollisionDenom_pos n (hg_pos _).le (hg_pos _).le (hg_pos _).le (hg_pos _).le
  refine mul_nonneg (div_nonneg (truncBoltzmannKernel_nonneg hB n _ _) hD.le) ?_
  have ha : 0 < g (elasticPostVel p.1 p.2 ω) * g (elasticPostVelStar p.1 p.2 ω) :=
    mul_pos (hg_pos _) (hg_pos _)
  have hb : 0 < g p.1 * g p.2 := mul_pos (hg_pos _) (hg_pos _)
  rcases lt_trichotomy (g (elasticPostVel p.1 p.2 ω) * g (elasticPostVelStar p.1 p.2 ω))
      (g p.1 * g p.2) with hlt | heq | hgt
  · have := Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hlt); nlinarith
  · rw [heq]; simp
  · have := Real.log_pos ((one_lt_div hb).mpr hgt); nlinarith

/-- Sufficient quadratic-weight integrability criterion for `dampedGainIntegrand` and
`dampedLossIntegrand`. -/
lemma integrable_dampedGainAndLoss_of_quad_bound
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g φ : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hφ : Measurable φ)
    (hg_quad : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * g v) volume)
    {A : ℝ} (hA : 0 ≤ A) (hφ_le : ∀ v, |φ v| ≤ A * (1 + ‖v‖ ^ 2)) :
    Integrable (dampedGainIntegrand B n g φ)
        ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
      Integrable (dampedLossIntegrand B n g φ)
        ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  have hBn := isBoltzmannCollisionKernel_truncBoltzmannKernel hB n
  obtain ⟨hGm, hLm⟩ := measurable_dampedGainAndLoss hB.measurable n hg hφ
  set R : ℝ := (n : ℝ) + 1
  have hKbase_meas : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * ((1 + ‖q.1.1‖ ^ 2) * g q.1.1)) :=
    (measurable_truncBoltzmannKernel_comp hB.measurable n
      (measurable_fst.fst.sub measurable_fst.snd) measurable_snd).mul
      (((measurable_const.add (continuous_norm.pow 2).measurable).mul hg).comp measurable_fst.fst)
  have hKbase_int : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * ((1 + ‖q.1.1‖ ^ 2) * g q.1.1)) μ := by
    have hnn : ∀ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
        0 ≤ truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * ((1 + ‖q.1.1‖ ^ 2) * g q.1.1) :=
      fun q ↦ mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _)
        (mul_nonneg (by positivity) (hg_nn _))
    refine ⟨hKbase_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ ‖truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
            ((1 + ‖q.1.1‖ ^ 2) * g q.1.1)‖ₑ) =
        fun q ↦ ENNReal.ofReal (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
          ((1 + ‖q.1.1‖ ^ 2) * g q.1.1)) := by
      ext q; rw [Real.eNorm_eq_ofReal (hnn q)]
    rw [hcongr, lintegral_prod _ hKbase_meas.ennreal_ofReal.aemeasurable,
      lintegral_prod _ (hKbase_meas.ennreal_ofReal.lintegral_prod_right').aemeasurable]
    have hinner : ∀ v : EuclideanSpace ℝ (Fin d),
        (∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal (truncBoltzmannKernel B n (v - vStar) ω *
            ((1 + ‖v‖ ^ 2) * g v)) ∂sphereSurfaceMeasure d) ≤
          ENNReal.ofReal (dampedKernelConst d n * ((1 + ‖v‖ ^ 2) * g v)) := fun v ↦ by
      have hK := integrable_truncKernel_prod hB n v
      have hmK_v : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          truncBoltzmannKernel B n (v - p.1) p.2) :=
        measurable_truncBoltzmannKernel_comp hB.measurable n
          (measurable_const.sub measurable_fst) measurable_snd
      have hstep : (∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal (truncBoltzmannKernel B n (v - vStar) ω *
            ((1 + ‖v‖ ^ 2) * g v)) ∂sphereSurfaceMeasure d) =
          (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (truncBoltzmannKernel B n (v - p.1) p.2)
            ∂(volume.prod (sphereSurfaceMeasure d))) * ENNReal.ofReal ((1 + ‖v‖ ^ 2) * g v) := by
        rw [lintegral_prod _ hmK_v.ennreal_ofReal.aemeasurable,
          ← lintegral_mul_const _ hmK_v.ennreal_ofReal.lintegral_prod_right']
        refine lintegral_congr fun vStar ↦ ?_
        have hmv : Measurable (fun ω : EuclideanSpace ℝ (Fin d) ↦
            truncBoltzmannKernel B n (v - vStar) ω) :=
          measurable_truncBoltzmannKernel_comp hB.measurable n measurable_const measurable_id
        dsimp only
        rw [← lintegral_mul_const _ hmv.ennreal_ofReal]
        exact lintegral_congr fun ω ↦
          ENNReal.ofReal_mul (truncBoltzmannKernel_nonneg hB.nonneg n _ _)
      rw [hstep, ENNReal.ofReal_mul (dampedKernelConst_nonneg d n),
        ← ofReal_integral_eq_lintegral_ofReal hK.1
          (Eventually.of_forall fun _ ↦ truncBoltzmannKernel_nonneg hB.nonneg n _ _)]
      gcongr
      exact hK.2
    calc _ ≤ ∫⁻ v, ENNReal.ofReal (dampedKernelConst d n * ((1 + ‖v‖ ^ 2) * g v)) :=
          lintegral_mono hinner
      _ < ∞ := by
          have hfin := (hg_quad.const_mul (dampedKernelConst d n)).2
          rw [HasFiniteIntegral] at hfin
          exact lt_of_le_of_lt (lintegral_mono fun v ↦ by
            rw [Real.eNorm_eq_ofReal (mul_nonneg (dampedKernelConst_nonneg d n)
              (mul_nonneg (by positivity) (hg_nn v)))]) hfin
  constructor
  · set Cg : ℝ := R * A * (2 + 2 * R ^ 2)
    refine ((integrable_elasticPost_damped hKbase_meas hKbase_int).const_mul Cg).mono'
      hGm.aestronglyMeasurable ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q hω
    dsimp only [dampedGainIntegrand]
    have hD : 0 < dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
        (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) :=
      dampedCollisionDenom_pos n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
      abs_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _),
      abs_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _)), abs_of_nonneg hD.le,
      hBn.elasticPostVel_sub q.1.1 q.1.2 hω]
    by_cases hR : ‖q.1.1 - q.1.2‖ ≤ R
    · have hdist : ‖q.1.1 - elasticPostVel q.1.1 q.1.2 q.2‖ ≤ R :=
        (norm_sub_elasticPostVel_le q.1.1 q.1.2 hω).trans hR
      have hsq : 1 + ‖q.1.1‖ ^ 2 ≤
          (2 + 2 * R ^ 2) * (1 + ‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2) := by
        have htri : ‖q.1.1‖ ≤ ‖elasticPostVel q.1.1 q.1.2 q.2‖ + R := by
          have := norm_add_le (elasticPostVel q.1.1 q.1.2 q.2)
            (q.1.1 - elasticPostVel q.1.1 q.1.2 q.2)
          rw [add_sub_cancel] at this; linarith
        nlinarith [sq_nonneg (‖elasticPostVel q.1.1 q.1.2 q.2‖ - R),
          norm_nonneg q.1.1, norm_nonneg (elasticPostVel q.1.1 q.1.2 q.2), sq_nonneg R]
      have hfrac : g (elasticPostVelStar q.1.1 q.1.2 q.2) /
          dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
            (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) ≤ R :=
        div_dampedCollisionDenom_le_of_le n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
          (by nlinarith [hg_nn (elasticPostVel q.1.1 q.1.2 q.2),
            hg_nn (elasticPostVelStar q.1.1 q.1.2 q.2), hg_nn q.1.1, hg_nn q.1.2])
      have hφb : |φ q.1.1| ≤ A * (2 + 2 * R ^ 2) * (1 + ‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2) :=
        (hφ_le q.1.1).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hA)
      have hstep1 : truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
            (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)) /
            dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
              (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) ≤
            R * (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
              g (elasticPostVel q.1.1 q.1.2 q.2)) := by
        rw [show truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
              (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)) /
              dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
                (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) =
            (g (elasticPostVelStar q.1.1 q.1.2 q.2) /
              dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
                (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2)) *
            (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
              g (elasticPostVel q.1.1 q.1.2 q.2)) by ring]
        exact mul_le_mul_of_nonneg_right hfrac
          (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _) (hg_nn _))
      calc _ ≤ (R * (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
              g (elasticPostVel q.1.1 q.1.2 q.2))) *
            (A * (2 + 2 * R ^ 2) * (1 + ‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2)) :=
            mul_le_mul hstep1 hφb (abs_nonneg _)
              (mul_nonneg (by positivity)
                (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _) (hg_nn _)))
        _ = Cg * (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
            ((1 + ‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2) *
              g (elasticPostVel q.1.1 q.1.2 q.2))) := by dsimp only [Cg]; ring
    · rw [truncBoltzmannKernel_eq_zero_of_gt (not_le.mp hR), zero_mul, zero_div, zero_mul,
        zero_mul, mul_zero]
  · refine (hKbase_int.const_mul (R * A)).mono' hLm.aestronglyMeasurable (Eventually.of_forall
      fun q ↦ ?_)
    dsimp only [dampedLossIntegrand]
    have hD : 0 < dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
        (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) :=
      dampedCollisionDenom_pos n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
      abs_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _),
      abs_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _)), abs_of_nonneg hD.le]
    have hfrac := single_div_dampedCollisionDenom_le n (hg_nn (elasticPostVel q.1.1 q.1.2 q.2))
      (hg_nn (elasticPostVelStar q.1.1 q.1.2 q.2)) (hg_nn q.1.1) (hg_nn q.1.2)
    have hstep1 : truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * (g q.1.1 * g q.1.2) /
          dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
            (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) ≤
          R * (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * g q.1.1) := by
      rw [show truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * (g q.1.1 * g q.1.2) /
            dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
              (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2) =
          (g q.1.2 / dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
            (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2)) *
          (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * g q.1.1) by ring]
      exact mul_le_mul_of_nonneg_right hfrac
        (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _) (hg_nn _))
    calc _ ≤ (R * (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 * g q.1.1)) *
            (A * (1 + ‖q.1.1‖ ^ 2)) :=
          mul_le_mul hstep1 (hφ_le q.1.1) (abs_nonneg _)
            (mul_nonneg (by positivity)
              (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _) (hg_nn _)))
      _ = R * A * (truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 *
            ((1 + ‖q.1.1‖ ^ 2) * g q.1.1)) := by ring

/-- Collisional mass conservation for the symmetric damped collision operator. -/
theorem integral_dampedCollisionOp_mul_const
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_quad : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * g v) volume) (c : ℝ) :
    (∫ v, dampedCollisionOp B n g v * c) = 0 := by
  obtain ⟨hG, hL⟩ := integrable_dampedGainAndLoss_of_quad_bound hB n hg hg_nn measurable_const
    hg_quad (abs_nonneg c) (fun v ↦ by nlinarith [abs_nonneg c, sq_nonneg ‖v‖])
  rw [(integral_dampedCollisionOp_mul_eq hB n hg measurable_const hG hL).2]; simp [sub_self]

/-- Collisional momentum conservation for the symmetric damped collision operator. -/
theorem integral_dampedCollisionOp_mul_coord
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_quad : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * g v) volume) (i : Fin d) :
    (∫ v, dampedCollisionOp B n g v * v i) = 0 := by
  have hφ : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by fun_prop
  obtain ⟨hG, hL⟩ := integrable_dampedGainAndLoss_of_quad_bound hB n hg hg_nn hφ hg_quad
    zero_le_one (fun v ↦ by
      have h1 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      nlinarith [sq_nonneg (‖v‖ - 1)])
  rw [(integral_dampedCollisionOp_mul_eq hB n hg hφ hG hL).2]
  have hzero : ∀ (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (ω : EuclideanSpace ℝ (Fin d)),
      p.1 i + p.2 i - elasticPostVel p.1 p.2 ω i - elasticPostVelStar p.1 p.2 ω i = 0 :=
    fun p ω ↦ by
      have hsum := congr_arg (· i) (elasticPostVel_add_elasticPostVelStar p.1 p.2 ω)
      simp only [PiLp.add_apply] at hsum; linarith
  simp_rw [hzero, mul_zero, integral_zero, mul_zero]

/-- Collisional conservation of the Galilean energy weight $\lVert x - s v \rVert^2 + \lVert v
\rVert^2$ for the symmetric damped collision operator. -/
theorem integral_dampedCollisionOp_mul_galilean
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_quad : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * g v) volume)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ v, dampedCollisionOp B n g v * (‖x - s • v‖ ^ 2 + ‖v‖ ^ 2)) = 0 := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ‖x - s • v‖ ^ 2 + ‖v‖ ^ 2
  have hφ : Measurable φ := by
    have hc : Continuous φ := by dsimp only [φ]; fun_prop
    exact hc.measurable
  let A : ℝ := 2 * ‖x‖ ^ 2 + 2 * s ^ 2 + 1
  have hA : 0 ≤ A := by positivity
  obtain ⟨hG, hL⟩ := integrable_dampedGainAndLoss_of_quad_bound hB n hg hg_nn hφ hg_quad hA
    (fun v ↦ by
      have hnn : 0 ≤ φ v := by dsimp only [φ]; positivity
      rw [abs_of_nonneg hnn]
      have htri : ‖x - s • v‖ ≤ ‖x‖ + |s| * ‖v‖ := by
        calc ‖x - s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_sub_le x (s • v)
          _ = ‖x‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hsq : ‖x - s • v‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * s ^ 2 * ‖v‖ ^ 2 := by
        have h1 : ‖x - s • v‖ ^ 2 ≤ (‖x‖ + |s| * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : (|s| * ‖v‖) ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg (‖x‖ - |s| * ‖v‖)]
      dsimp only [φ, A]
      nlinarith [sq_nonneg ‖x‖, sq_nonneg s, sq_nonneg ‖v‖])
  rw [(integral_dampedCollisionOp_mul_eq hB n hg hφ hG hL).2]
  have hinner : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (∫ ω, (truncBoltzmannKernel B n (p.1 - p.2) ω /
          dampedCollisionDenom n (g (elasticPostVel p.1 p.2 ω))
            (g (elasticPostVelStar p.1 p.2 ω)) (g p.1) (g p.2)) *
        (g (elasticPostVel p.1 p.2 ω) * g (elasticPostVelStar p.1 p.2 ω) - g p.1 * g p.2) *
        (φ p.1 + φ p.2 - φ (elasticPostVel p.1 p.2 ω) - φ (elasticPostVelStar p.1 p.2 ω))
        ∂sphereSurfaceMeasure d) = 0 := fun p ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
    have hexp : ∀ v : EuclideanSpace ℝ (Fin d),
        φ v = ‖x‖ ^ 2 - 2 * s * ⟪x, v⟫ + (s ^ 2 + 1) * ‖v‖ ^ 2 := fun v ↦ by
      dsimp only [φ]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
    have hlin : ⟪x, p.1⟫ + ⟪x, p.2⟫ - ⟪x, elasticPostVel p.1 p.2 ω⟫ -
        ⟪x, elasticPostVelStar p.1 p.2 ω⟫ = 0 := by
      have h1 : ⟪x, p.1 + p.2⟫ = ⟪x, elasticPostVel p.1 p.2 ω + elasticPostVelStar p.1 p.2 ω⟫ := by
        rw [elasticPostVel_add_elasticPostVelStar]
      rw [inner_add_right, inner_add_right] at h1; linarith
    have hsq := norm_sq_elasticPostVel_add_norm_sq p.1 p.2 hω
    have hzero : φ p.1 + φ p.2 - φ (elasticPostVel p.1 p.2 ω) -
        φ (elasticPostVelStar p.1 p.2 ω) = 0 := by
      rw [hexp p.1, hexp p.2, hexp (elasticPostVel p.1 p.2 ω),
        hexp (elasticPostVelStar p.1 p.2 ω)]
      calc _ = -2 * s * (⟪x, p.1⟫ + ⟪x, p.2⟫ - ⟪x, elasticPostVel p.1 p.2 ω⟫ -
              ⟪x, elasticPostVelStar p.1 p.2 ω⟫) +
            (s ^ 2 + 1) * ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) -
              (‖elasticPostVel p.1 p.2 ω‖ ^ 2 + ‖elasticPostVelStar p.1 p.2 ω‖ ^ 2)) := by ring
        _ = 0 := by rw [hlin, hsq]; ring
    rw [hzero, mul_zero]; rfl
  simp_rw [hinner, integral_zero, mul_zero]

/-- Exact damped collisional entropy dissipation identity:
$-\int_{\mathbb{R}^d} Q_n(g, g)(v) \log g(v) \, dv = D_n(g)$, together with integrability of the
dissipation integrand. -/
theorem neg_integral_dampedCollisionOp_mul_log_eq
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_pos : ∀ v, 0 < g v)
    (hg_quad : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * g v) volume)
    {A : ℝ} (hA : 0 ≤ A) (hlog_le : ∀ v, |Real.log (g v)| ≤ A * (1 + ‖v‖ ^ 2)) :
    Integrable (dampedEntropyDissipationIntegrand B n g)
        ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
      -(∫ v, dampedCollisionOp B n g v * Real.log (g v)) = dampedEntropyDissipation B n g := by
  obtain ⟨hGain, hLoss⟩ := integrable_dampedGainAndLoss_of_quad_bound hB n hg
    (fun v ↦ (hg_pos v).le) hg.log hg_quad hA hlog_le
  obtain ⟨hSym_int, hSym_eq⟩ := integral_dampedCollisionOp_mul_eq hB n hg hg.log hGain hLoss
  have hneg_eq : (fun q ↦ -((truncBoltzmannKernel B n (q.1.1 - q.1.2) q.2 /
          dampedCollisionDenom n (g (elasticPostVel q.1.1 q.1.2 q.2))
            (g (elasticPostVelStar q.1.1 q.1.2 q.2)) (g q.1.1) (g q.1.2)) *
        (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
          g q.1.1 * g q.1.2) *
        (Real.log (g q.1.1) + Real.log (g q.1.2) -
          Real.log (g (elasticPostVel q.1.1 q.1.2 q.2)) -
          Real.log (g (elasticPostVelStar q.1.1 q.1.2 q.2))))) =
      dampedEntropyDissipationIntegrand B n g := by
    ext q; dsimp only [dampedEntropyDissipationIntegrand]
    rw [Real.log_div (mul_pos (hg_pos _) (hg_pos _)).ne' (mul_pos (hg_pos _) (hg_pos _)).ne',
      Real.log_mul (hg_pos _).ne' (hg_pos _).ne', Real.log_mul (hg_pos _).ne' (hg_pos _).ne']
    ring
  refine ⟨by rw [← hneg_eq]; exact hSym_int.neg, ?_⟩
  rw [hSym_eq]; dsimp only [dampedEntropyDissipation]
  rw [← mul_neg, ← integral_neg]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hneg_eq (p, ω))

end DampedOperator

end MeasureTheory
