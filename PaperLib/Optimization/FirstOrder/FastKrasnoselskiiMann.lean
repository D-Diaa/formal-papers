module

public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import PaperLib.Optimization.QuasiFejer.Averaged
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint

import PaperLib.Optimization.QuasiFejer.QuasiFejer
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Fast Krasnosel'ski\u{\i}--Mann Iterations and Weighted $M$-Metric Convergence Rates

Non-ergodic $o(1/k^2)$ and $o(1/k)$ convergence-rate theory for inertial and standard
Krasnosel'ski\u{\i}--Mann fixed-point iterations in real inner product and Hilbert spaces,
with weighted $M$-metric transfers for `IsMetricOperator M lMin lMax`:

1. **Weighted metric space**: `Optimization.MetricPoint`, `Optimization.MetricPoint.toEquiv`,
   `Optimization.IsMetricAveragedIoc` (and $M$-cocoercivity characterization), lifting to
   `MonotoneOperator.IsAveragedIoc` on `MetricPoint hM`.
2. **Fast Krasnosel'ski\u{\i}--Mann (`Optimization.fastKM`)**: Bo\c{t}--Nguyen (2023) Theorem 3.3
   (weak/finite-dimensional convergence and $o(1/k^2)$ step-size and residual rates for
   $\alpha > 2$, $\beta > 0$, $1 < \rho < \alpha - 1$), relaxed `krasnoselskiiAvg` extensions, and
   $M$-metric transfers.
3. **Standard KM & sharpness witnesses**: non-ergodic $o(1/k)$ decay for `krasnoselskiiMann`
   (including Picard iterates), $M$-metric transfers, `fastKM` on $x \mapsto -x$, sharpness of
   $1 < \rho$ at $\rho = 1$, and an explicit $M$-metric witness.

## Main declarations

- `Optimization.MetricPoint`, `Optimization.MetricPoint.toEquiv`,
  `Optimization.IsMetricAveragedIoc`, `Optimization.isMetricAveragedIoc_iff_isCocoercive_id_sub`,
  `Optimization.isAveragedOn_univ_iff_isAveragedIoc`.
- `Optimization.fastKM`, `Optimization.fastKM_tendsto_weak_and_o_inv_sq`,
  `Optimization.fastKM_krasnoselskiiAvg_tendsto_weak_and_o_inv_sq`, $M$-metric transfers.
- `Optimization.isLittleO_norm_sq_krasnoselskiiMann_of_isAveragedOn`,
  `Optimization.fastKM_neg_id_tendsto_zero_and_o_inv_sq`,
  `Optimization.not_isLittleO_fastKM_neg_id_rho_one`,
  `Optimization.exists_nontrivial_isMetricAveragedIoc_fastKM_witness`.
-/

@[expose] public section

open Asymptotics Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Weighted Inner Product Space and Extended Metric Averagedness -/

section MetricPoint

/-- Element of the real inner product space weighted by `M : H →L[ℝ] H`
(`IsMetricOperator M lMin lMax`), with `⟪x, y⟫_ℝ = ⟪x.toInner, M y.toInner⟫_ℝ` and
`‖x‖ = metricNorm M x.toInner`. -/
@[ext]
structure MetricPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax) where
  /-- Underlying point in the ambient real inner product space `H`. -/
  toInner : H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ} {hM : IsMetricOperator M lMin lMax}

@[simp]
theorem MetricPoint.toInner_mk (x : H) : (MetricPoint.mk (hM := hM) x).toInner = x := rfl

@[simp]
theorem MetricPoint.mk_toInner (x : MetricPoint hM) :
    MetricPoint.mk (hM := hM) x.toInner = x := rfl

instance instAddCommGroupMetricPoint : AddCommGroup (MetricPoint hM) where
  add x y := ⟨x.toInner + y.toInner⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toInner⟩
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  neg x := ⟨-x.toInner⟩
  sub x y := ⟨x.toInner - y.toInner⟩
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.toInner⟩
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.toInner
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.toInner
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance instModuleRealMetricPoint : Module ℝ (MetricPoint hM) where
  smul c x := ⟨c • x.toInner⟩
  one_smul _ := by ext; exact one_smul _ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul _ _

@[simp, grind =]
theorem MetricPoint.zero_toInner : (0 : MetricPoint hM).toInner = 0 := rfl

@[simp, grind =]
theorem MetricPoint.add_toInner (x y : MetricPoint hM) :
    (x + y).toInner = x.toInner + y.toInner := rfl

@[simp, grind =]
theorem MetricPoint.sub_toInner (x y : MetricPoint hM) :
    (x - y).toInner = x.toInner - y.toInner := rfl

@[simp, grind =]
theorem MetricPoint.neg_toInner (x : MetricPoint hM) : (-x).toInner = -x.toInner := rfl

@[simp, grind =]
theorem MetricPoint.smul_toInner (c : ℝ) (x : MetricPoint hM) :
    (c • x).toInner = c • x.toInner := rfl

/-- Core inner-product structure on `MetricPoint hM`: `⟪x.toInner, M y.toInner⟫_ℝ`. -/
@[instance_reducible]
noncomputable def MetricPoint.core (hM : IsMetricOperator M lMin lMax) :
    InnerProductSpace.Core ℝ (MetricPoint hM) where
  inner x y := ⟪x.toInner, M y.toInner⟫_ℝ
  conj_inner_symm _ _ := by simp [hM.inner_comm]
  re_inner_nonneg x := by simpa using hM.inner_nonneg x.toInner
  add_left _ _ _ := by simp [inner_add_left]
  smul_left _ _ _ := by simp [real_inner_smul_left]
  definite x hx := by
    ext; exact (metricNorm_eq_zero_iff hM).mp (by rw [metricNorm_def, hx, Real.sqrt_zero])

noncomputable instance instNormedAddCommGroupMetricPoint : NormedAddCommGroup (MetricPoint hM) :=
  (MetricPoint.core hM).toNormedAddCommGroup

noncomputable instance instInnerProductSpaceMetricPoint :
    InnerProductSpace ℝ (MetricPoint hM) :=
  InnerProductSpace.ofCore (MetricPoint.core hM).toCore

/-- Definitional formula for the norm on `MetricPoint hM`: `‖x‖ = metricNorm M x.toInner`. -/
theorem MetricPoint.norm_def (x : MetricPoint hM) : ‖x‖ = metricNorm M x.toInner := rfl

/-- Definitional formula for the distance on `MetricPoint hM`:
`dist x y = metricNorm M (x.toInner - y.toInner)`. -/
theorem MetricPoint.dist_def (x y : MetricPoint hM) :
    dist x y = metricNorm M (x.toInner - y.toInner) := by
  rw [dist_eq_norm, MetricPoint.norm_def, MetricPoint.sub_toInner]

/-- Definitional formula for the inner product on `MetricPoint hM`:
`⟪x, y⟫_ℝ = ⟪x.toInner, M y.toInner⟫_ℝ`. -/
theorem MetricPoint.inner_def (x y : MetricPoint hM) :
    ⟪x, y⟫_ℝ = ⟪x.toInner, M y.toInner⟫_ℝ := rfl

/-- Canonical continuous linear equivalence `MetricPoint hM ≃L[ℝ] H` sending
`x ↦ x.toInner`. -/
noncomputable def MetricPoint.toEquiv (hM : IsMetricOperator M lMin lMax) :
    MetricPoint hM ≃L[ℝ] H where
  toFun := MetricPoint.toInner
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    refine AddMonoidHomClass.continuous_of_bound
      (AddMonoidHom.mk' MetricPoint.toInner fun _ _ ↦ rfl) (1 / Real.sqrt lMin) fun x ↦ ?_
    have hsq : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
    rw [MetricPoint.norm_def, one_div, inv_mul_eq_div, le_div_iff₀' hsq]
    exact sqrt_lower_mul_norm_le_metricNorm hM x.toInner
  continuous_invFun := by
    by_cases hsub : ∀ v : H, v = 0
    · have : Subsingleton H := ⟨fun a b ↦ by rw [hsub a, hsub b]⟩
      exact continuous_of_discreteTopology
    · push Not at hsub
      obtain ⟨v, hv⟩ := hsub
      have hpos : 0 < lMax := pos_of_mul_pos_left
        ((mul_pos hM.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
          ((hM.lower_le v).trans (hM.le_upper v))) (sq_nonneg _)
      refine AddMonoidHomClass.continuous_of_bound
        (AddMonoidHom.mk' (fun x : H ↦ (⟨x⟩ : MetricPoint hM)) fun _ _ ↦ rfl)
        (Real.sqrt lMax) fun x ↦ ?_
      simpa [MetricPoint.norm_def] using metricNorm_le_sqrt_upper_mul_norm hM x

@[simp, grind =]
theorem MetricPoint.toEquiv_apply (x : MetricPoint hM) : MetricPoint.toEquiv hM x = x.toInner :=
  rfl

@[simp, grind =]
theorem MetricPoint.toEquiv_symm_apply (x : H) : (MetricPoint.toEquiv hM).symm x = ⟨x⟩ := rfl

noncomputable instance instCompleteSpaceMetricPoint [CompleteSpace H] :
    CompleteSpace (MetricPoint hM) :=
  ({ toEquiv := (MetricPoint.toEquiv hM).toEquiv
     uniformContinuous_toFun :=
       (MetricPoint.toEquiv hM).toContinuousLinearMap.lipschitzWith.uniformContinuous
     uniformContinuous_invFun :=
       (MetricPoint.toEquiv hM).symm.toContinuousLinearMap.lipschitzWith.uniformContinuous } :
    MetricPoint hM ≃ᵤ H).completeSpace_iff.mpr inferInstance

instance instFiniteDimensionalMetricPoint [FiniteDimensional ℝ H] :
    FiniteDimensional ℝ (MetricPoint hM) :=
  (MetricPoint.toEquiv hM).toLinearEquiv.symm.finiteDimensional

/-- Convergence in `MetricPoint hM` is equivalent to convergence of `toInner` in `H`. -/
theorem MetricPoint.tendsto_iff {α : Type*} {l : Filter α} {x : α → MetricPoint hM}
    {xStar : MetricPoint hM} :
    Tendsto x l (𝓝 xStar) ↔ Tendsto (fun a ↦ (x a).toInner) l (𝓝 xStar.toInner) :=
  ⟨fun hx ↦ ((MetricPoint.toEquiv hM).continuous.tendsto xStar).comp hx,
   fun hx ↦ ((MetricPoint.toEquiv hM).symm.continuous.tendsto xStar.toInner).comp hx⟩

/-- Weak convergence in `MetricPoint hM` is equivalent to weak convergence of `toInner`. -/
theorem MetricPoint.tendsto_toWeakSpace_iff {α : Type*} {l : Filter α}
    {x : α → MetricPoint hM} {xStar : MetricPoint hM} :
    Tendsto (fun a ↦ toWeakSpace ℝ (MetricPoint hM) (x a)) l
        (𝓝 (toWeakSpace ℝ (MetricPoint hM) xStar)) ↔
      Tendsto (fun a ↦ toWeakSpace ℝ H (x a).toInner) l
        (𝓝 (toWeakSpace ℝ H xStar.toInner)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun h f ↦ ?_, fun h g ↦ ?_⟩
  · simpa using h (f.comp (MetricPoint.toEquiv hM).toContinuousLinearMap)
  · simpa using h (g.comp (MetricPoint.toEquiv hM).symm.toContinuousLinearMap)

/-- An operator $T : H \to H$ is *extended $\theta$-averaged with respect to $M$*
(`IsMetricAveragedIoc M θ T`) if $\theta \in (0, 1]$ and there exists an $M$-nonexpansive map
$R : H \to H$ such that $T(x) = (1 - \theta) x + \theta R(x)$ for all $x \in H$. -/
def IsMetricAveragedIoc (M : H →L[ℝ] H) (θ : ℝ) (T : H → H) : Prop :=
  θ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∃ R : H → H, (∀ x y : H, metricNorm M (R x - R y) ≤ metricNorm M (x - y)) ∧
      ∀ x : H, T x = (1 - θ) • x + θ • R x

/-- Definitional equality for `Optimization.IsMetricAveragedIoc`. -/
theorem isMetricAveragedIoc_def (M : H →L[ℝ] H) (θ : ℝ) (T : H → H) :
    IsMetricAveragedIoc M θ T =
      (θ ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∃ R : H → H, (∀ x y : H, metricNorm M (R x - R y) ≤ metricNorm M (x - y)) ∧
          ∀ x : H, T x = (1 - θ) • x + θ • R x) := rfl

/-- Characterization of `Optimization.IsMetricAveragedIoc`. -/
theorem isMetricAveragedIoc_iff {M : H →L[ℝ] H} {θ : ℝ} {T : H → H} :
    IsMetricAveragedIoc M θ T ↔
      θ ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∃ R : H → H, (∀ x y : H, metricNorm M (R x - R y) ≤ metricNorm M (x - y)) ∧
          ∀ x : H, T x = (1 - θ) • x + θ • R x := Iff.rfl

/-- Lifting an $M$-averaged operator `T : H → H` to `MetricPoint hM` yields `IsAveragedIoc`. -/
theorem IsMetricAveragedIoc.isAveragedIoc_metricPoint (hM : IsMetricOperator M lMin lMax)
    {θ : ℝ} {T : H → H} (hT : IsMetricAveragedIoc M θ T) :
    IsAveragedIoc θ (fun x : MetricPoint hM ↦ ⟨T x.toInner⟩) :=
  let ⟨hθ, R, hR, hTR⟩ := hT
  ⟨hθ, fun x ↦ ⟨R x.toInner⟩,
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [MetricPoint.dist_def] using hR x.toInner y.toInner,
    fun x ↦ by ext; exact hTR x.toInner⟩

/-- Characterization of `IsMetricAveragedIoc` via $M$-cocoercivity of $\mathrm{Id} - T$. -/
theorem isMetricAveragedIoc_iff_isCocoercive_id_sub (hM : IsMetricOperator M lMin lMax)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {T : H → H} :
    IsMetricAveragedIoc M θ T ↔
      ∀ x y : H,
        (1 / (2 * θ)) * metricNorm M ((x - T x) - (y - T y)) ^ 2 ≤
          ⟪(x - T x) - (y - T y), M (x - y)⟫_ℝ := by
  let T' : MetricPoint hM → MetricPoint hM := fun x ↦ ⟨T x.toInner⟩
  have heq : IsAveragedIoc θ T' ↔ IsMetricAveragedIoc M θ T :=
    ⟨fun ⟨hθ, R', hR', hTR'⟩ ↦ ⟨hθ, fun x ↦ (R' ⟨x⟩).toInner,
        fun x y ↦ by simpa [MetricPoint.dist_def] using hR'.dist_le_mul ⟨x⟩ ⟨y⟩,
        fun x ↦ congrArg MetricPoint.toInner (hTR' ⟨x⟩)⟩,
      fun h ↦ h.isAveragedIoc_metricPoint hM⟩
  rw [← heq, MonotoneOperator.isAveragedIoc_iff_isCocoercive_id_sub hθ0 hθ1, isCocoercive_iff]
  exact ⟨fun h x y ↦ by
      simpa [T', MetricPoint.norm_def, MetricPoint.inner_def] using h ⟨x⟩ ⟨y⟩,
    fun h x y ↦ by
      simpa [T', MetricPoint.norm_def, MetricPoint.inner_def] using h x.toInner y.toInner⟩

/-- On `Set.univ`, `Optimization.IsAveragedOn θ Set.univ T` coincides with
`MonotoneOperator.IsAveragedIoc θ T`. -/
theorem isAveragedOn_univ_iff_isAveragedIoc {θ : ℝ} {T : H → H} :
    IsAveragedOn θ Set.univ T ↔ IsAveragedIoc θ T := by
  rw [isAveragedOn_iff, isAveragedIoc_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨R, hR, hTR⟩ ↦ ⟨R, ?_, fun x ↦ hTR (mem_univ x)⟩,
     fun ⟨R, hR, hTR⟩ ↦ ⟨R, fun x _ y _ ↦ ?_, fun x _ ↦ hTR x⟩⟩
  · exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm] using hR (mem_univ x) (mem_univ y)
  · simpa [dist_eq_norm] using hR.dist_le_mul x y

end MetricPoint

/-! ### Elementary Asymptotic and Summability Lemmas -/

section AsymptoticHelpers

private lemma tendsto_of_tendsto_toWeakSpace_of_finiteDim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : ℕ → E} {xStar : E}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xStar))) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : E) C)
    (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr (hC (x k) (mem_range_self k))) hx

private lemma tendsto_zero_of_summable_div_add {a : ℕ → ℝ} {L c : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_lim : Tendsto a atTop (𝓝 L)) (hc : 0 < c)
    (hsum : Summable (fun k ↦ a k / ((k : ℝ) + c))) : L = 0 := by
  have hL_nn : 0 ≤ L := ge_of_tendsto' ha_lim ha_nn
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_lim (L / 2) (half_pos hL_pos)
  have hdiv_sum : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + c)) := by
    have hmul : Summable (fun k : ℕ ↦ (L / 2) * (1 / ((↑(k + N) : ℝ) + c))) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ by
          have h1 := hN (k + N) (Nat.le_add_left N k); rw [Real.dist_eq, abs_lt] at h1
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity))
        ((summable_nat_add_iff N).mpr hsum)
    exact (summable_nat_add_iff N).mp <| (hmul.mul_left (L / 2)⁻¹).congr fun k ↦ by
      field_simp [(half_pos hL_pos).ne']
  obtain ⟨M, hM⟩ := exists_nat_gt c
  have hcmp : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + M)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ one_div_le_one_div_of_le (by positivity) (by linarith)) hdiv_sum
  exact Real.not_summable_one_div_natCast <| (summable_nat_add_iff M).mp <| by
    simpa [Nat.cast_add] using hcmp

private lemma isLittleO_inv_pow_of_tendsto_mul_pow {a : ℕ → ℝ} (p : ℕ)
    (ha : ∀ k, 0 ≤ a k)
    (hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ p * a k) atTop (𝓝 0)) :
    a =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ p := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) c hc
  refine eventually_atTop.mpr ⟨max N 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hk)
  have hdist := hN k (le_trans (le_max_left N 1) hk)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg hk_pos.le _) (ha k))] at hdist
  rw [Real.norm_of_nonneg (ha k), Real.norm_of_nonneg (by positivity), mul_one_div,
    le_div_iff₀ (pow_pos hk_pos p), mul_comm (a k)]
  exact hdist.le

private lemma isLittleO_inv_of_antitone_summable {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hanti : Antitone a) (hsum : Summable a) :
    a =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) := by
  have htail : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Ico (n / 2) n, a k) atTop (𝓝 0) := by
    have hS := hsum.hasSum.tendsto_sum_nat
    have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    have hdiff := hS.sub (hS.comp hhalf); rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_; dsimp only [Function.comp_def]
    rw [← Finset.sum_range_add_sum_Ico a (Nat.div_le_self n 2), add_sub_cancel_left]
  have hmul_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 1 * a n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 1) (ha n))
      (fun n ↦ ?_) (by simpa using htail.const_mul 2)
    have hcard : ((n - n / 2 : ℕ) : ℝ) * a n ≤ ∑ k ∈ Finset.Ico (n / 2) n, a k := by
      simpa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using
        Finset.sum_le_sum fun k hk ↦ hanti (Finset.mem_Ico.mp hk).2.le
    have hn_le : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
    calc (n : ℝ) ^ 1 * a n = (n : ℝ) * a n := by rw [pow_one]
      _ ≤ 2 * (((n - n / 2 : ℕ) : ℝ) * a n) := by nlinarith [ha n]
      _ ≤ 2 * ∑ k ∈ Finset.Ico (n / 2) n, a k := by gcongr
  simpa using isLittleO_inv_pow_of_tendsto_mul_pow 1 ha hmul_lim

end AsymptoticHelpers

/-! ### Fast Krasnosel'ski\u{\i}--Mann Iteration and Bo\c{t}--Nguyen Theorem 3.3 -/

section FastKM

section Defs
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The **fast Krasnosel'ski\u{\i}--Mann** iteration `z_k` (`Bo\c{t}--Nguyen 2023`) for
`S : H → H` with parameters `α β ρ : ℝ` and initial points `x₀ x₁ : H`: `z_0 = x₀`,
`z_1 = x₁`, and for `k ≥ 0` (`n = k + 1`),
`z_{k+2} = z_{k+1} + ((n + β - α)/(n + β)) • (S(z_{k+1}) - S(z_k)) +
  (ρ/(n + β)) • (S(z_{k+1}) - z_{k+1})`. -/
noncomputable def fastKM (S : H → H) (α β ρ : ℝ) (x₀ x₁ : H) : ℕ → H
  | 0 => x₀
  | 1 => x₁
  | k + 2 =>
      let n : ℝ := ((k + 1 : ℕ) : ℝ)
      let prev := fastKM S α β ρ x₀ x₁ k
      let curr := fastKM S α β ρ x₀ x₁ (k + 1)
      curr + ((n + β - α) / (n + β)) • (S curr - S prev) +
        (ρ / (n + β)) • (S curr - curr)

/-- Definitional unfolding of `Optimization.fastKM`. -/
theorem fastKM_def (S : H → H) (α β ρ : ℝ) (x₀ x₁ : H) :
    fastKM S α β ρ x₀ x₁ = fun k ↦ match k with
      | 0 => x₀ | 1 => x₁
      | m + 2 =>
          fastKM S α β ρ x₀ x₁ (m + 1) +
            ((((m + 1 : ℕ) : ℝ) + β - α) / (((m + 1 : ℕ) : ℝ) + β)) •
              (S (fastKM S α β ρ x₀ x₁ (m + 1)) - S (fastKM S α β ρ x₀ x₁ m)) +
            (ρ / (((m + 1 : ℕ) : ℝ) + β)) •
              (S (fastKM S α β ρ x₀ x₁ (m + 1)) -
                fastKM S α β ρ x₀ x₁ (m + 1)) := by
  funext k; cases k with | zero => rfl | succ m => cases m <;> rfl

/-- Base value `fastKM S α β ρ x₀ x₁ 0 = x₀`. -/
@[simp, grind =]
theorem fastKM_zero (S : H → H) (α β ρ : ℝ) (x₀ x₁ : H) :
    fastKM S α β ρ x₀ x₁ 0 = x₀ := rfl

/-- Base value `fastKM S α β ρ x₀ x₁ 1 = x₁`. -/
@[simp, grind =]
theorem fastKM_one (S : H → H) (α β ρ : ℝ) (x₀ x₁ : H) :
    fastKM S α β ρ x₀ x₁ 1 = x₁ := rfl

/-- Recurrence step for `fastKM` at index `k + 2`. -/
@[simp, grind =]
theorem fastKM_succ_succ (S : H → H) (α β ρ : ℝ) (x₀ x₁ : H) (k : ℕ) :
    fastKM S α β ρ x₀ x₁ (k + 2) =
      fastKM S α β ρ x₀ x₁ (k + 1)
        + ((((k + 1 : ℕ) : ℝ) + β - α) / (((k + 1 : ℕ) : ℝ) + β)) •
            (S (fastKM S α β ρ x₀ x₁ (k + 1)) - S (fastKM S α β ρ x₀ x₁ k))
        + (ρ / (((k + 1 : ℕ) : ℝ) + β)) •
            (S (fastKM S α β ρ x₀ x₁ (k + 1)) - fastKM S α β ρ x₀ x₁ (k + 1)) := rfl

/-- Recurrence step for `fastKM` at any positive index `m ≥ 1`. -/
theorem fastKM_succ_of_pos (S : H → H) (α β ρ : ℝ) (x₀ x₁ : H) {m : ℕ}
    (hm : 1 ≤ m) :
    fastKM S α β ρ x₀ x₁ (m + 1) =
      fastKM S α β ρ x₀ x₁ m
        + (((m : ℝ) + β - α) / ((m : ℝ) + β)) •
            (S (fastKM S α β ρ x₀ x₁ m) - S (fastKM S α β ρ x₀ x₁ (m - 1)))
        + (ρ / ((m : ℝ) + β)) •
            (S (fastKM S α β ρ x₀ x₁ m) - fastKM S α β ρ x₀ x₁ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp

end Defs

section MetricLift
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ} {hM : IsMetricOperator M lMin lMax}

/-- Lifting `fastKM` to `MetricPoint hM` commutes with the canonical wrapper `⟨·⟩`. -/
theorem fastKM_metricPoint (S : H → H) (α β ρ : ℝ) (x₀ x₁ : H) (k : ℕ) :
    fastKM (fun x : MetricPoint hM ↦ ⟨S x.toInner⟩) α β ρ ⟨x₀⟩ ⟨x₁⟩ k =
      ⟨fastKM S α β ρ x₀ x₁ k⟩ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp only [fastKM_succ_succ, ih k (by omega), ih (k + 1) (by omega),
        MetricPoint.toInner_mk]
      ext; simp only [MetricPoint.add_toInner, MetricPoint.smul_toInner, MetricPoint.sub_toInner]

end MetricLift

section ConvergenceProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def fkmY (S : H → H) (α β ρ : ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  let z := fastKM S α β ρ x₀ x₁
  (((k - 1 : ℕ) : ℝ) + β - α + 1) • ((z k - z (k - 1)) + (z (k - 1) - S (z (k - 1))))

private noncomputable def fkmL (S : H → H) (α β ρ : ℝ) (x₀ x₁ zStar : H) (lam κ : ℝ)
    (k : ℕ) : ℝ :=
  let z := fastKM S α β ρ x₀ x₁
  (1 / 2 : ℝ) * ‖lam • (z k - zStar) + fkmY S α β ρ x₀ x₁ k‖ ^ 2 +
    (lam * (α - 1 - lam) / 2) * ‖z k - zStar‖ ^ 2 +
    (κ / 2) * (((k - 1 : ℕ) : ℝ) + β - α + 1) ^ 2 * ‖z k - z (k - 1)‖ ^ 2

private noncomputable def fkmQ (S : H → H) (α β ρ : ℝ) (x₀ x₁ : H) (κ : ℝ)
    (k : ℕ) : ℝ :=
  let z := fastKM S α β ρ x₀ x₁
  (1 / 2 : ℝ) * ‖fkmY S α β ρ x₀ x₁ k‖ ^ 2 +
    (κ / 2) * (((k - 1 : ℕ) : ℝ) + β - α + 1) ^ 2 * ‖z k - z (k - 1)‖ ^ 2

private lemma fastKM_lyapunov_identity {S : H → H} {α β ρ : ℝ} (hβ : 0 < β)
    (x₀ x₁ zStar : H) (lam : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    let z := fastKM S α β ρ x₀ x₁
    let g := fun k ↦ z k - S (z k)
    let w := fun k ↦ z k - zStar
    let d := fun k ↦ z k - z (k - 1)
    let v := fun k ↦ lam • w k + fkmY S α β ρ x₀ x₁ k
    v (m + 1) - v m = (lam - α + 1) • d (m + 1) - (ρ - 1) • g m := by
  intro z g w d v
  have hm_pos : (0 : ℝ) < (m : ℝ) + β := by positivity
  have hstep : ((m : ℝ) + β) • d (m + 1) =
      ((m : ℝ) + β - α) • (d m - (g m - g (m - 1))) - ρ • g m := by
    have hrec := fastKM_succ_of_pos S α β ρ x₀ x₁ hm
    have hsub : d (m + 1) = (((m : ℝ) + β - α) / ((m : ℝ) + β)) •
        (d m - (g m - g (m - 1))) + (ρ / ((m : ℝ) + β)) • (-g m) := by
      dsimp only [d]; rw [Nat.add_sub_cancel]; dsimp only [z, g]; rw [hrec]; abel_nf
    rw [hsub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hm_pos.ne',
      mul_div_cancel₀ _ hm_pos.ne', smul_neg, ← sub_eq_add_neg]
  have hs_prev : (((m - 1 : ℕ) : ℝ) + β - α + 1) = (m : ℝ) + β - α := by
    rw [show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by simpa using Nat.cast_sub (R := ℝ) hm]
    ring
  have hsub_y : fkmY S α β ρ x₀ x₁ (m + 1) - fkmY S α β ρ x₀ x₁ m =
      -((α - 1) • d (m + 1)) - (ρ - 1) • g m := by
    dsimp only [fkmY]; rw [Nat.add_sub_cancel, hs_prev]
    have h1 : ((m : ℝ) + β - α + 1) • ((z (m + 1) - z m) + (z m - S (z m))) =
        (1 - α) • d (m + 1) + ((m : ℝ) + β) • d (m + 1) +
          ((m : ℝ) + β - α + 1) • g m := by
      have hd1 : z (m + 1) - z m = d (m + 1) := by dsimp only [d]; rw [Nat.add_sub_cancel]
      rw [hd1, show z m - S (z m) = g m from rfl, smul_add, add_smul, sub_smul, one_smul]
      module
    rw [h1, show z m - z (m - 1) + (z (m - 1) - S (z (m - 1))) = d m + g (m - 1) from rfl,
      hstep]; module
  have hsub_w : w (m + 1) - w m = d (m + 1) := by
    dsimp only [w, d]; rw [Nat.add_sub_cancel]; abel
  calc v (m + 1) - v m
      = lam • (w (m + 1) - w m) +
          (fkmY S α β ρ x₀ x₁ (m + 1) - fkmY S α β ρ x₀ x₁ m) := by
          dsimp only [v, w]; module
    _ = (lam - α + 1) • d (m + 1) - (ρ - 1) • g m := by rw [hsub_w, hsub_y]; module

private lemma quadForm_pos_of_disc_neg {A B C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hdisc : B ^ 2 - 4 * A * C < 0) :
    ∃ c₀ > 0, ∀ u v : H,
      c₀ * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
        A * ‖u‖ ^ 2 + B * ⟪u, v⟫_ℝ + C * ‖v‖ ^ 2 := by
  set Δ : ℝ := 4 * A * C - B ^ 2
  have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
  set c₀ : ℝ := Δ / (4 * (A + C + 1))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hA' : 0 < A - c₀ := by
    have : c₀ < A := by
      dsimp only [c₀, Δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg B]
    linarith
  have hC' : 0 < C - c₀ := by
    have : c₀ < C := by
      dsimp only [c₀, Δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg B]
    linarith
  have hdisc' : B ^ 2 ≤ 4 * (A - c₀) * (C - c₀) := by
    have hc₀_le : 4 * c₀ * (A + C) ≤ Δ := by
      rw [show 4 * c₀ * (A + C) = Δ * ((A + C) / (A + C + 1)) by
        dsimp only [c₀]; field_simp]
      exact mul_le_of_le_one_right hΔ.le ((div_le_one (by positivity)).mpr (by linarith))
    dsimp only [Δ] at hc₀_le; nlinarith [sq_nonneg c₀]
  refine ⟨c₀, hc₀, fun u v ↦ ?_⟩
  have hsq : 0 ≤ (1 / (A - c₀)) * ‖(A - c₀) • u + (B / 2) • v‖ ^ 2 +
      ((4 * (A - c₀) * (C - c₀) - B ^ 2) / (4 * (A - c₀))) * ‖v‖ ^ 2 := by positivity
  have hexp : (1 / (A - c₀)) * ‖(A - c₀) • u + (B / 2) • v‖ ^ 2 +
      ((4 * (A - c₀) * (C - c₀) - B ^ 2) / (4 * (A - c₀))) * ‖v‖ ^ 2 =
      (A - c₀) * ‖u‖ ^ 2 + B * ⟪u, v⟫_ℝ + (C - c₀) * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
    field_simp [hA'.ne']; ring
  rw [hexp] at hsq; linarith

private lemma fastKM_lyapunov_step {S : H → H} (hS : LipschitzWith 1 S) {α β ρ : ℝ}
    (hβ : 0 < β) (hρ₁ : 1 ≤ ρ) {zStar : H} (hzStar : zStar ∈ Function.fixedPoints S)
    {lam κ : ℝ} (hlam : 0 ≤ lam) (hκ : 0 ≤ κ) (x₀ x₁ : H) {m : ℕ} (hm : 1 ≤ m) :
    let z := fastKM S α β ρ x₀ x₁
    let g := fun k ↦ z k - S (z k)
    let d := fun k ↦ z k - z (k - 1)
    let t : ℝ := (m : ℝ) + β
    let A : ℝ := (α - 1 - lam) + κ * (α - 1)
    let B : ℝ := (α - 1 - lam + ρ - 1) + κ * ρ
    let C : ℝ := ρ - 1
    let K₁ : ℝ := (α - 1) * (α - 1 - lam) -
      (lam * (α - 1 - lam) + (α - 1 - lam) ^ 2) / 2 + κ * (α - 1) ^ 2 / 2
    let K₂ : ℝ :=
      (α - 1) * (ρ - 1) - (ρ - 1) ^ 2 / 2 - lam * (ρ - 1) / 2 - κ * ρ ^ 2 / 2
    let K₃ : ℝ :=
      (α - 1) * (α - 1 - lam + ρ - 1) - (α - 1 - lam) * (ρ - 1) - lam * (ρ - 1)
    fkmL S α β ρ x₀ x₁ zStar lam κ (m + 1) - fkmL S α β ρ x₀ x₁ zStar lam κ m ≤
      -t * (A * ‖d (m + 1)‖ ^ 2 + B * ⟪d (m + 1), g m⟫_ℝ + C * ‖g m‖ ^ 2) +
        (K₁ * ‖d (m + 1)‖ ^ 2 + K₃ * ⟪d (m + 1), g m⟫_ℝ + K₂ * ‖g m‖ ^ 2) := by
  intro z g d t A B C K₁ K₂ K₃
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) + β - α + 1
  let w : ℕ → H := fun k ↦ z k - zStar
  have hcoc_z : (1 / 2 : ℝ) * ‖g m‖ ^ 2 ≤ ⟪w m, g m⟫_ℝ := by
    simpa [g, w, sub_eq_zero.mpr (Function.mem_fixedPoints_iff.mp hzStar).symm,
      real_inner_comm] using (isAveragedIoc_one_iff.mpr hS).isCocoercive_id_sub (z m) zStar
  have hm_pos : (0 : ℝ) < t := by dsimp only [t]; positivity
  have hS_lip : ‖S (z m) - S (z (m - 1))‖ ^ 2 ≤ ‖d m‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [dist_eq_norm] using hS.dist_le_mul (z m) (z (m - 1))) 2
  have hs_prev : (((m - 1 : ℕ) : ℝ) + β - α + 1) = t - α := by
    rw [show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by simpa using Nat.cast_sub (R := ℝ) hm]
    dsimp only [t]; ring
  have hstep : t • d (m + 1) + ρ • g m = s (m - 1) • (S (z m) - S (z (m - 1))) := by
    have hrec := fastKM_succ_of_pos S α β ρ x₀ x₁ hm
    rw [show s (m - 1) = t - α from hs_prev]
    have hsub : d (m + 1) =
        ((t - α) / t) • (S (z m) - S (z (m - 1))) + (ρ / t) • (S (z m) - z m) := by
      dsimp only [d]; rw [Nat.add_sub_cancel]; dsimp only [z, t]; rw [hrec]; abel
    rw [hsub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hm_pos.ne',
      mul_div_cancel₀ _ hm_pos.ne', show S (z m) - z m = -g m by dsimp only [g]; abel,
      smul_neg]; abel
  have hnorm_step : t ^ 2 * ‖d (m + 1)‖ ^ 2 + 2 * ρ * t * ⟪d (m + 1), g m⟫_ℝ +
      ρ ^ 2 * ‖g m‖ ^ 2 ≤ s (m - 1) ^ 2 * ‖d m‖ ^ 2 := by
    have hsq : ‖t • d (m + 1) + ρ • g m‖ ^ 2 =
        ‖s (m - 1) • (S (z m) - S (z (m - 1)))‖ ^ 2 := by rw [hstep]
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs] at hsq
    linarith [mul_le_mul_of_nonneg_left hS_lip (sq_nonneg (s (m - 1)))]
  have hsub_s : s m ^ 2 * ‖d (m + 1)‖ ^ 2 - s (m - 1) ^ 2 * ‖d m‖ ^ 2 ≤
      -2 * t * ((α - 1) * ‖d (m + 1)‖ ^ 2 + ρ * ⟪d (m + 1), g m⟫_ℝ) +
        (α - 1) ^ 2 * ‖d (m + 1)‖ ^ 2 - ρ ^ 2 * ‖g m‖ ^ 2 := by
    rw [show s m ^ 2 = t ^ 2 - 2 * t * (α - 1) + (α - 1) ^ 2 by
      rw [show s m = t - (α - 1) by dsimp only [s, t]; ring]; ring]; linarith
  have hv_diff :=
    fastKM_lyapunov_identity (S := S) (α := α) (ρ := ρ) hβ x₀ x₁ zStar lam hm
  have hv_sq : (1 / 2 : ℝ) * ‖lam • w (m + 1) + fkmY S α β ρ x₀ x₁ (m + 1)‖ ^ 2 -
      (1 / 2 : ℝ) * ‖lam • w m + fkmY S α β ρ x₀ x₁ m‖ ^ 2 =
      ⟪lam • w (m + 1) + fkmY S α β ρ x₀ x₁ (m + 1),
          (lam - α + 1) • d (m + 1) - (ρ - 1) • g m⟫_ℝ -
        (1 / 2 : ℝ) * ‖(lam - α + 1) • d (m + 1) - (ρ - 1) • g m‖ ^ 2 := by
    set u₁ := lam • w (m + 1) + fkmY S α β ρ x₀ x₁ (m + 1)
    set u₀ := lam • w m + fkmY S α β ρ x₀ x₁ m
    have h2 : ‖u₀‖ ^ 2 =
        ‖u₁‖ ^ 2 - 2 * ⟪u₁, u₁ - u₀⟫_ℝ + ‖u₁ - u₀‖ ^ 2 := by
      nth_rw 1 [show u₀ = u₁ - (u₁ - u₀) by abel]
      exact norm_sub_sq_real u₁ (u₁ - u₀)
    dsimp only at hv_diff; rw [← hv_diff]; linarith
  have hw1 : w (m + 1) = w m + d (m + 1) := by
    dsimp only [w, d]; rw [Nat.add_sub_cancel]; abel
  have hw_sq : (lam * (α - 1 - lam) / 2) * ‖w (m + 1)‖ ^ 2 -
      (lam * (α - 1 - lam) / 2) * ‖w m‖ ^ 2 =
      lam * (α - 1 - lam) * ⟪w m, d (m + 1)⟫_ℝ +
        (lam * (α - 1 - lam) / 2) * ‖d (m + 1)‖ ^ 2 := by
    rw [hw1, norm_add_sq_real]; ring
  have hy_curr : fkmY S α β ρ x₀ x₁ (m + 1) = (t - (α - 1)) • (d (m + 1) + g m) := by
    dsimp only [fkmY, t, d, g]; rw [Nat.add_sub_cancel]; congr 1; ring
  have hinner_v : ⟪lam • w (m + 1) + fkmY S α β ρ x₀ x₁ (m + 1),
        (lam - α + 1) • d (m + 1) - (ρ - 1) • g m⟫_ℝ =
      -lam * (α - 1 - lam) * ⟪w m, d (m + 1)⟫_ℝ - lam * (ρ - 1) * ⟪w m, g m⟫_ℝ -
        lam * (α - 1 - lam) * ‖d (m + 1)‖ ^ 2 - lam * (ρ - 1) * ⟪d (m + 1), g m⟫_ℝ -
        (t - (α - 1)) * ((α - 1 - lam) * ‖d (m + 1)‖ ^ 2 +
          (α - 1 - lam + ρ - 1) * ⟪d (m + 1), g m⟫_ℝ + (ρ - 1) * ‖g m‖ ^ 2) := by
    rw [hw1, hy_curr, smul_add]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (g m) (d (m + 1))]; ring
  have hnorm_diff : ‖(lam - α + 1) • d (m + 1) - (ρ - 1) • g m‖ ^ 2 =
      (α - 1 - lam) ^ 2 * ‖d (m + 1)‖ ^ 2 +
        2 * (α - 1 - lam) * (ρ - 1) * ⟪d (m + 1), g m⟫_ℝ +
        (ρ - 1) ^ 2 * ‖g m‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have hκ_term : (κ / 2) * s m ^ 2 * ‖d (m + 1)‖ ^ 2 -
      (κ / 2) * s (m - 1) ^ 2 * ‖d m‖ ^ 2 ≤
      -t * (κ * (α - 1) * ‖d (m + 1)‖ ^ 2 + κ * ρ * ⟪d (m + 1), g m⟫_ℝ) +
        (κ * (α - 1) ^ 2 / 2) * ‖d (m + 1)‖ ^ 2 - (κ * ρ ^ 2 / 2) * ‖g m‖ ^ 2 := by
    rw [show (κ / 2) * s m ^ 2 * ‖d (m + 1)‖ ^ 2 -
        (κ / 2) * s (m - 1) ^ 2 * ‖d m‖ ^ 2 =
        (κ / 2) * (s m ^ 2 * ‖d (m + 1)‖ ^ 2 - s (m - 1) ^ 2 * ‖d m‖ ^ 2) by ring]
    linarith [mul_le_mul_of_nonneg_left hsub_s (by positivity : 0 ≤ κ / 2)]
  have hw_g_bound :
      -lam * (ρ - 1) * ⟪w m, g m⟫_ℝ ≤ -(lam * (ρ - 1) / 2) * ‖g m‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hcoc_z (mul_nonneg hlam (sub_nonneg.mpr hρ₁))]
  have hL_diff :
      fkmL S α β ρ x₀ x₁ zStar lam κ (m + 1) - fkmL S α β ρ x₀ x₁ zStar lam κ m =
        ((1 / 2 : ℝ) * ‖lam • w (m + 1) + fkmY S α β ρ x₀ x₁ (m + 1)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖lam • w m + fkmY S α β ρ x₀ x₁ m‖ ^ 2) +
        ((lam * (α - 1 - lam) / 2) * ‖w (m + 1)‖ ^ 2 -
          (lam * (α - 1 - lam) / 2) * ‖w m‖ ^ 2) +
        ((κ / 2) * s m ^ 2 * ‖d (m + 1)‖ ^ 2 -
          (κ / 2) * s (m - 1) ^ 2 * ‖d m‖ ^ 2) := by
    dsimp only [fkmL, w, d, s]; rw [Nat.add_sub_cancel]; ring
  rw [hL_diff, hv_sq, hinner_v, hnorm_diff, hw_sq]; dsimp only [A, B, C, K₁, K₂, K₃]
  linarith

private lemma fastKM_eventually_lyapunov_descent {S : H → H} (hS : LipschitzWith 1 S)
    {α β ρ : ℝ} (hβ : 0 < β) (hρ₁ : 1 < ρ) {zStar : H}
    (hzStar : zStar ∈ Function.fixedPoints S) {lam κ : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < α - 1) (hκ : 0 < κ)
    (hdisc : ((α - 1 - lam + ρ - 1) + κ * ρ) ^ 2 -
      4 * ((α - 1 - lam) + κ * (α - 1)) * (ρ - 1) < 0) (x₀ x₁ : H) :
    (∃ cL : ℝ, Tendsto (fkmL S α β ρ x₀ x₁ zStar lam κ) atTop (𝓝 cL)) ∧
    Summable (fun m : ℕ ↦ ((m : ℝ) + β) *
      (‖fastKM S α β ρ x₀ x₁ (m + 1) - fastKM S α β ρ x₀ x₁ m‖ ^ 2 +
        ‖fastKM S α β ρ x₀ x₁ m - S (fastKM S α β ρ x₀ x₁ m)‖ ^ 2)) := by
  let z := fastKM S α β ρ x₀ x₁
  let g : ℕ → H := fun k ↦ z k - S (z k)
  let d : ℕ → H := fun k ↦ z k - z (k - 1)
  have hA_pos : 0 < (α - 1 - lam) + κ * (α - 1) := by
    have h1 := sub_pos.mpr hlam1; have h2 : 0 < α - 1 := by linarith
    positivity
  obtain ⟨c₁, hc₁, hquad⟩ :=
    quadForm_pos_of_disc_neg (H := H) hA_pos (sub_pos.mpr hρ₁) hdisc
  set K₁ : ℝ := (α - 1) * (α - 1 - lam) -
    (lam * (α - 1 - lam) + (α - 1 - lam) ^ 2) / 2 + κ * (α - 1) ^ 2 / 2
  set K₂ : ℝ :=
    (α - 1) * (ρ - 1) - (ρ - 1) ^ 2 / 2 - lam * (ρ - 1) / 2 - κ * ρ ^ 2 / 2
  set K₃ : ℝ :=
    (α - 1) * (α - 1 - lam + ρ - 1) - (α - 1 - lam) * (ρ - 1) - lam * (ρ - 1)
  set Kmax : ℝ := |K₁| + |K₂| + |K₃|
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * Kmax / c₁ + 1)
  set N₀ : ℕ := max M₀ 1
  have hL_nn : ∀ k, 0 ≤ fkmL S α β ρ x₀ x₁ zStar lam κ k := fun k ↦ by
    have : 0 ≤ lam * (α - 1 - lam) / 2 :=
      div_nonneg (mul_nonneg hlam0.le (sub_pos.mpr hlam1).le) (by norm_num)
    dsimp only [fkmL]; positivity
  have hdesc_core : ∀ m ≥ N₀, fkmL S α β ρ x₀ x₁ zStar lam κ (m + 1) -
      fkmL S α β ρ x₀ x₁ zStar lam κ m ≤
      -(c₁ / 2) * ((m : ℝ) + β) * (‖d (m + 1)‖ ^ 2 + ‖g m‖ ^ 2) := fun m hm ↦ by
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hstep :=
      fastKM_lyapunov_step (α := α) hS hβ hρ₁.le hzStar hlam0.le hκ.le x₀ x₁ hm1
    have hq := hquad (d (m + 1)) (g m)
    have hm_ge : (M₀ : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_left _ _) hm
    have hKmax_le : Kmax ≤ (c₁ / 2) * ((m : ℝ) + β) := by
      have : 2 * Kmax / c₁ ≤ (m : ℝ) + β := by linarith
      rw [div_le_iff₀ hc₁] at this; linarith
    have hcs : |⟪d (m + 1), g m⟫_ℝ| ≤ (‖d (m + 1)‖ ^ 2 + ‖g m‖ ^ 2) / 2 := by
      have := abs_real_inner_le_norm (d (m + 1)) (g m)
      nlinarith [sq_nonneg (‖d (m + 1)‖ - ‖g m‖)]
    have hK_bound :
        K₁ * ‖d (m + 1)‖ ^ 2 + K₃ * ⟪d (m + 1), g m⟫_ℝ + K₂ * ‖g m‖ ^ 2 ≤
          Kmax * (‖d (m + 1)‖ ^ 2 + ‖g m‖ ^ 2) := by
      have h1 : K₁ * ‖d (m + 1)‖ ^ 2 ≤ |K₁| * (‖d (m + 1)‖ ^ 2 + ‖g m‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _))
      have h2 : K₂ * ‖g m‖ ^ 2 ≤ |K₂| * (‖d (m + 1)‖ ^ 2 + ‖g m‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _))
      have h3 :
          K₃ * ⟪d (m + 1), g m⟫_ℝ ≤ |K₃| * (‖d (m + 1)‖ ^ 2 + ‖g m‖ ^ 2) :=
        (le_abs_self _).trans <| by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (half_le_self (by positivity)) (abs_nonneg _))
      dsimp only [Kmax]; linarith
    have hK_final := hK_bound.trans (mul_le_mul_of_nonneg_right hKmax_le (by positivity))
    have hqt : c₁ * ((m : ℝ) + β) * (‖d (m + 1)‖ ^ 2 + ‖g m‖ ^ 2) ≤
        ((m : ℝ) + β) * (((α - 1 - lam) + κ * (α - 1)) * ‖d (m + 1)‖ ^ 2 +
          ((α - 1 - lam + ρ - 1) + κ * ρ) * ⟪d (m + 1), g m⟫_ℝ +
          (ρ - 1) * ‖g m‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (m : ℝ) + β)).trans_eq' (by ring)
    dsimp only at hstep; rw [neg_mul] at hstep
    dsimp only [d, g, z] at hstep hqt hK_final ⊢
    exact (hstep.trans (add_le_add (neg_le_neg hqt) hK_final)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · have hshift_anti : Antitone (fun k ↦ fkmL S α β ρ x₀ x₁ zStar lam κ (k + N₀)) :=
      antitone_nat_of_succ_le fun k ↦ by
        have hnn : 0 ≤ (c₁ / 2) * ((↑(k + N₀) : ℝ) + β) *
            (‖d (k + N₀ + 1)‖ ^ 2 + ‖g (k + N₀)‖ ^ 2) := by positivity
        rw [Nat.add_right_comm]; linarith [hdesc_core (k + N₀) (Nat.le_add_left N₀ k)]
    exact ⟨⨅ k, fkmL S α β ρ x₀ x₁ zStar lam κ (k + N₀),
      (tendsto_add_atTop_iff_nat N₀).mp <| tendsto_atTop_ciInf hshift_anti
        ⟨0, by rintro _ ⟨k, rfl⟩; exact hL_nn _⟩⟩
  · have hsum_shift : Summable (fun k ↦ (c₁ / 2) * ((↑(k + N₀) : ℝ) + β) *
        (‖d (k + N₀ + 1)‖ ^ 2 + ‖g (k + N₀)‖ ^ 2)) :=
      summable_of_sum_range_le (fun _ ↦ by positivity)
        (c := fkmL S α β ρ x₀ x₁ zStar lam κ N₀) fun N ↦ by
        have htel := Finset.sum_range_sub'
          (fun k ↦ fkmL S α β ρ x₀ x₁ zStar lam κ (k + N₀)) N
        simp only [Nat.zero_add, Nat.add_right_comm _ 1 N₀] at htel
        exact (Finset.sum_le_sum fun k _ ↦ by
          linarith [hdesc_core (k + N₀) (Nat.le_add_left N₀ k)]).trans
            (htel ▸ sub_le_self _ (hL_nn _))
    exact (summable_nat_add_iff N₀).mp <|
      (hsum_shift.mul_left (c₁ / 2)⁻¹).congr fun k ↦ by
        dsimp only [d, g, z]; rw [Nat.add_sub_cancel]; field_simp [(half_pos hc₁).ne']

/-- **Bo\c{t}--Nguyen (2023) Theorem 3.3 (Fast Krasnosel'ski\u{\i}--Mann theorem)**:
On a real Hilbert space $H$, let $S : H \to H$ be $1$-Lipschitz with nonempty fixed-point set,
and assume $\alpha > 2$, $\beta > 0$, and $1 < \rho < \alpha - 1$. Then for any $x_0, x_1 \in H$:
1. $(z_k)$ converges weakly to a fixed point $x^* \in \mathrm{Fix}(S)$;
2. $\|z_{k+1} - z_k\|^2 = o(1/k^2)$;
3. $\|z_k - S(z_k)\|^2 = o(1/k^2)$. -/
theorem fastKM_tendsto_weak_and_o_inv_sq [CompleteSpace H] {S : H → H}
    (hS : LipschitzWith 1 S) (hfix : (Function.fixedPoints S).Nonempty)
    {α β ρ : ℝ} (hα : 2 < α) (hβ : 0 < β) (hρ₁ : 1 < ρ) (hρ₂ : ρ < α - 1)
    (x₀ x₁ : H) :
    (∃ xStar ∈ Function.fixedPoints S,
      Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM S α β ρ x₀ x₁ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
    ((fun k ↦ ‖fastKM S α β ρ x₀ x₁ (k + 1) - fastKM S α β ρ x₀ x₁ k‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k ↦ ‖fastKM S α β ρ x₀ x₁ k - S (fastKM S α β ρ x₀ x₁ k)‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  let z := fastKM S α β ρ x₀ x₁
  let g : ℕ → H := fun k ↦ z k - S (z k)
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) + β - α + 1
  let d : ℕ → H := fun k ↦ z k - z (k - 1)
  let y : ℕ → H := fkmY S α β ρ x₀ x₁
  set κ : ℝ := 2 * (ρ - 1) * (α - 1 - ρ) / ρ ^ 2
  have hκ : 0 < κ := by
    have := sub_pos.mpr hρ₁; have := sub_pos.mpr hρ₂; dsimp only [κ]; positivity
  set lam₁ : ℝ := α - ρ
  have hlam₁0 : 0 < lam₁ := by linarith
  have hlam₁1 : lam₁ < α - 1 := by dsimp only [lam₁]; linarith
  set disc : ℝ → ℝ := fun lam ↦
    ((α - 1 - lam + ρ - 1) + κ * ρ) ^ 2 - 4 * ((α - 1 - lam) + κ * (α - 1)) * (ρ - 1)
  have hdisc₁ : disc lam₁ < 0 := by
    have hval : disc lam₁ = -4 * (ρ - 1) ^ 2 * (α - 1 - ρ) ^ 2 / ρ ^ 2 := by
      dsimp only [disc, lam₁, κ]; field_simp [show ρ ≠ 0 by linarith]; ring
    rw [hval]
    have := sq_pos_of_pos (sub_pos.mpr hρ₁); have := sq_pos_of_pos (sub_pos.mpr hρ₂)
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos (by linarith))
  have hcont : Continuous disc := by fun_prop
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (-disc lam₁ / 2) (by linarith)
  set η : ℝ := min (δ / 2) ((α - 1 - lam₁) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hlam₁1))
  set lam₂ : ℝ := lam₁ + η
  have hlam₂0 : 0 < lam₂ := by linarith
  have hlam₂1 : lam₂ < α - 1 := by linarith [min_le_right (δ / 2) ((α - 1 - lam₁) / 2)]
  have hdisc₂ : disc lam₂ < 0 := by
    have hdist : dist lam₂ lam₁ < δ := by
      rw [Real.dist_eq, show lam₂ - lam₁ = η by dsimp only [lam₂]; ring,
        abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hball := hδ_ball hdist; rw [Real.dist_eq, abs_lt] at hball; linarith
  obtain ⟨z₀, hz₀⟩ := hfix
  obtain ⟨⟨cL₁, hcL₁⟩, hsum⟩ := fastKM_eventually_lyapunov_descent
    hS hβ hρ₁ hz₀ hlam₁0 hlam₁1 hκ hdisc₁ x₀ x₁
  obtain ⟨⟨cL₂, hcL₂⟩, _⟩ := fastKM_eventually_lyapunov_descent
    hS hβ hρ₁ hz₀ hlam₂0 hlam₂1 hκ hdisc₂ x₀ x₁
  let P : ℕ → ℝ :=
    fun k ↦ ((α - 1) / 2) * ‖z k - z₀‖ ^ 2 + ⟪z k - z₀, y k⟫_ℝ
  let Q : ℕ → ℝ := fkmQ S α β ρ x₀ x₁ κ
  have hL_split : ∀ (lam : ℝ) (k : ℕ),
      fkmL S α β ρ x₀ x₁ z₀ lam κ k = lam * P k + Q k := fun lam k ↦ by
    dsimp only [fkmL, fkmQ, P, Q, y, z]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left]; ring
  have hP_lim : Tendsto P atTop (𝓝 ((cL₂ - cL₁) / η)) := by
    have hdiff : Tendsto (fun k ↦ η * P k) atTop (𝓝 (cL₂ - cL₁)) :=
      (hcL₂.sub hcL₁).congr fun k ↦ by
        rw [hL_split, hL_split]; dsimp only [lam₂]; ring
    have hmul := hdiff.const_mul η⁻¹
    rw [inv_mul_eq_div] at hmul
    exact hmul.congr fun k ↦ by field_simp [hη_pos.ne']
  have hQ_lim : Tendsto Q atTop (𝓝 (cL₁ - lam₁ * ((cL₂ - cL₁) / η))) :=
    (hcL₁.sub (hP_lim.const_mul lam₁)).congr fun k ↦ by rw [hL_split]; ring
  have hQ_zero : cL₁ - lam₁ * ((cL₂ - cL₁) / η) = 0 := by
    have hQ_nn : ∀ k, 0 ≤ Q k := fun k ↦ by dsimp only [Q, fkmQ]; positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge α
    have hQ_sum : Summable (fun k : ℕ ↦ Q (k + 1) / ((k : ℝ) + (β + 1))) := by
      have hle : ∀ k ≥ N₁, Q (k + 1) / ((k : ℝ) + (β + 1)) ≤
          (1 + κ / 2) * (((k : ℝ) + β) * (‖z (k + 1) - z k‖ ^ 2 + ‖g k‖ ^ 2)) :=
        fun k hk ↦ by
          have hsk_nn : 0 ≤ s k := by
            have : α ≤ (k : ℝ) := hN₁.trans (by exact_mod_cast hk)
            dsimp only [s]; linarith
          have h1 : ‖y (k + 1)‖ ^ 2 = s k ^ 2 * ‖(z (k + 1) - z k) + g k‖ ^ 2 := by
            dsimp only [y, fkmY, s, z, g]
            rw [Nat.add_sub_cancel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have h2 : ‖(z (k + 1) - z k) + g k‖ ^ 2 ≤
              2 * (‖z (k + 1) - z k‖ ^ 2 + ‖g k‖ ^ 2) := by
            have := pow_le_pow_left₀ (norm_nonneg _)
              (norm_add_le (z (k + 1) - z k) (g k)) 2
            nlinarith [sq_nonneg (‖z (k + 1) - z k‖ - ‖g k‖)]
          have hQ_le : Q (k + 1) ≤
              (1 + κ / 2) * s k ^ 2 * (‖z (k + 1) - z k‖ ^ 2 + ‖g k‖ ^ 2) := by
            dsimp only [Q, fkmQ]; rw [Nat.add_sub_cancel, h1]
            have hle1 : (1 / 2 : ℝ) * (s k ^ 2 * ‖(z (k + 1) - z k) + g k‖ ^ 2) ≤
                s k ^ 2 * (‖z (k + 1) - z k‖ ^ 2 + ‖g k‖ ^ 2) := by
              linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (s k))]
            have hle2 : (κ / 2) * s k ^ 2 * ‖z (k + 1) - z k‖ ^ 2 ≤
                (κ / 2) * s k ^ 2 * (‖z (k + 1) - z k‖ ^ 2 + ‖g k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
            dsimp only [s] at hle1 hle2 ⊢; linarith
          have hnum_le : s k ^ 2 ≤ ((k : ℝ) + (β + 1)) * ((k : ℝ) + β) := by
            nlinarith [show s k ≤ (k : ℝ) + β by dsimp only [s]; linarith]
          rw [div_le_iff₀ (by positivity)]
          exact hQ_le.trans <| (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum_le (by positivity))
            (by positivity)).trans_eq (by ring)
      exact (summable_nat_add_iff N₁).mp <|
        (Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (hQ_nn _) (by positivity))
          (fun k ↦ hle (k + N₁) (Nat.le_add_left N₁ k))
          (((summable_nat_add_iff N₁).mpr hsum).mul_left (1 + κ / 2))).congr fun k ↦ by
            rw [Nat.add_right_comm k N₁ 1]
    exact tendsto_zero_of_summable_div_add (fun k ↦ hQ_nn (k + 1))
      (hQ_lim.comp (tendsto_add_atTop_nat 1)) (by positivity) hQ_sum
  rw [hQ_zero] at hQ_lim
  have hy_lim : Tendsto (fun k ↦ ‖y k‖) atTop (𝓝 0) := by
    have hy_sq : Tendsto (fun k ↦ ‖y k‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hQ_lim.const_mul 2)
      have : (1 / 2 : ℝ) * ‖y k‖ ^ 2 ≤ Q k := le_add_of_nonneg_right (by positivity)
      linarith
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hy_sq).congr
      (fun _ ↦ Real.sqrt_sq (norm_nonneg _))
  have hsd_lim : Tendsto (fun k ↦ |s (k - 1)| * ‖d k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ (|s (k - 1)| * ‖d k‖) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hQ_lim.const_mul (2 / κ))
      rw [mul_pow, sq_abs]
      have hle : (κ / 2) * s (k - 1) ^ 2 * ‖d k‖ ^ 2 ≤ Q k :=
        le_add_of_nonneg_left (by positivity)
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq' (by
        field_simp [hκ.ne'])
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
      (fun _ ↦ Real.sqrt_sq (by positivity))
  have hsg_lim : Tendsto (fun k ↦ |s k| * ‖g k‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k ↦ |s k| * ‖d (k + 1)‖) atTop (𝓝 0) :=
      (hsd_lim.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [Nat.add_sub_cancel]
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      (by simpa using (hy_lim.comp (tendsto_add_atTop_nat 1)).add h2)
    have heq : s k • g k = y (k + 1) - s k • d (k + 1) := by
      dsimp only [y, fkmY, s, d, g, z]; rw [Nat.add_sub_cancel, smul_add]; abel
    simpa only [norm_smul, Real.norm_eq_abs] using (heq ▸ norm_sub_le _ _ :
      ‖s k • g k‖ ≤ ‖y (k + 1)‖ + ‖s k • d (k + 1)‖)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (2 * |β - α + 1| + 1)
  have hs_lower : ∀ k ≥ max N₂ 1, (k : ℝ) ≤ 2 * |s k| := fun k hk ↦ by
    have : (N₂ : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hk
    have hle : (k : ℝ) - |β - α + 1| ≤ s k := by
      dsimp only [s]; linarith [neg_abs_le (β - α + 1)]
    linarith [hle.trans (le_abs_self _)]
  have hd_mul_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖d (k + 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_atTop.mpr ⟨max N₂ 1, fun k hk ↦ ?_⟩)
      (by simpa [Nat.add_sub_cancel] using
        (hsd_lim.comp (tendsto_add_atTop_nat 1)).const_mul 2)
    linarith [mul_le_mul_of_nonneg_right (hs_lower k hk) (norm_nonneg (d (k + 1)))]
  have hg_mul_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖g k‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_atTop.mpr ⟨max N₂ 1, fun k hk ↦ ?_⟩)
      (by simpa using hsg_lim.const_mul 2)
    linarith [mul_le_mul_of_nonneg_right (hs_lower k hk) (norm_nonneg (g k))]
  have hd_rate :
      (fun k ↦ ‖z (k + 1) - z k‖ ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2 :=
    isLittleO_inv_pow_of_tendsto_mul_pow 2 (fun _ ↦ sq_nonneg _) (by
      simpa using (hd_mul_lim.pow 2).congr fun k ↦ by
        dsimp only [d]; rw [Nat.add_sub_cancel]; ring)
  have hg_rate :
      (fun k ↦ ‖z k - S (z k)‖ ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2 :=
    isLittleO_inv_pow_of_tendsto_mul_pow 2 (fun _ ↦ sq_nonneg _) (by
      simpa using (hg_mul_lim.pow 2).congr fun k ↦ by dsimp only [g]; ring)
  have hg_norm_zero : Tendsto (fun k ↦ ‖g k‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun k hk ↦
        le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hk)⟩) hg_mul_lim
  have hweak : ∃ xStar ∈ Function.fixedPoints S,
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    have hlim_norm : ∀ zStar ∈ Function.fixedPoints S,
        ∃ l : ℝ, Tendsto (fun k ↦ ‖z k - zStar‖) atTop (𝓝 l) := by
      intro zStar hzStar
      obtain ⟨⟨cLz, hcLz⟩, _⟩ := fastKM_eventually_lyapunov_descent
        hS hβ hρ₁ hzStar hlam₁0 hlam₁1 hκ hdisc₁ x₀ x₁
      have hLz_split : ∀ k, fkmL S α β ρ x₀ x₁ zStar lam₁ κ k =
          lam₁ * (((α - 1) / 2) * ‖z k - zStar‖ ^ 2 + ⟪z k - zStar, y k⟫_ℝ) + Q k :=
        fun k ↦ by
          dsimp only [fkmL, fkmQ, Q, y, z]
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_left]; ring
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hcLz.cauchySeq.isBounded_range
      have hcoef_pos : 0 < lam₁ * (α - 1 - lam₁) / 2 :=
        div_pos (mul_pos hlam₁0 (sub_pos.mpr hlam₁1)) (by norm_num)
      have hMz : ∀ k, ‖z k - zStar‖ ≤
          Real.sqrt (max B 0 / (lam₁ * (α - 1 - lam₁) / 2)) := fun k ↦ by
        have hle1 : (lam₁ * (α - 1 - lam₁) / 2) * ‖z k - zStar‖ ^ 2 ≤
            fkmL S α β ρ x₀ x₁ zStar lam₁ κ k := by
          have hnn1 :
              0 ≤ (1 / 2 : ℝ) * ‖lam₁ • (z k - zStar) + y k‖ ^ 2 := by positivity
          have hnn2 : 0 ≤ (κ / 2) * (((k - 1 : ℕ) : ℝ) + β - α + 1) ^ 2 *
              ‖z k - z (k - 1)‖ ^ 2 := by positivity
          dsimp only [fkmL, z]; linarith
        have hsq : ‖z k - zStar‖ ^ 2 ≤ max B 0 / (lam₁ * (α - 1 - lam₁) / 2) := by
          rw [le_div_iff₀' hcoef_pos]
          exact hle1.trans ((le_abs_self _).trans
            ((hB _ (mem_range_self k)).trans (le_max_left B 0)))
        simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
      have hinner_zero : Tendsto (fun k ↦ ⟪z k - zStar, y k⟫_ℝ) atTop (𝓝 0) := by
        set Mz := max (Real.sqrt (max B 0 / (lam₁ * (α - 1 - lam₁) / 2))) 0
        have hMz_lim : Tendsto (fun k ↦ Mz * ‖y k‖) atTop (𝓝 0) := by
          simpa using hy_lim.const_mul Mz
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hMz_lim
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hMz k).trans (le_max_left _ _)) (norm_nonneg _))
      have hP_lim_z :
          Tendsto (fun k ↦ ((α - 1) / 2) * ‖z k - zStar‖ ^ 2 + ⟪z k - zStar, y k⟫_ℝ)
            atTop (𝓝 (cLz / lam₁)) := by
        have hsub := (hcLz.sub hQ_lim).const_mul lam₁⁻¹
        rw [sub_zero, inv_mul_eq_div] at hsub
        exact hsub.congr fun k ↦ by rw [hLz_split k]; field_simp [hlam₁0.ne']; ring
      have hsq_lim : Tendsto (fun k ↦ ‖z k - zStar‖ ^ 2) atTop
          (𝓝 ((cLz / lam₁) / ((α - 1) / 2))) := by
        have h1 := (hP_lim_z.sub hinner_zero).const_mul ((α - 1) / 2)⁻¹
        rw [sub_zero, inv_mul_eq_div] at h1
        exact h1.congr fun k ↦ by field_simp [show α - 1 ≠ 0 by linarith]; ring
      exact ⟨Real.sqrt ((cLz / lam₁) / ((α - 1) / 2)), by
        simpa using ((Real.continuous_sqrt.tendsto _).comp hsq_lim).congr
          (fun k ↦ Real.sqrt_sq (norm_nonneg _))⟩
    have hcl_sub : weakSeqClusterSet z ⊆ Function.fixedPoints S :=
      fun w ⟨φ, hφ, hlim_w⟩ ↦
        hS.isWeaklyDemiclosedAtZero (fun k ↦ z (φ k)) w hlim_w
          ((tendsto_zero_iff_norm_tendsto_zero.mpr hg_norm_zero).comp hφ.tendsto_atTop)
    obtain ⟨xStar, hxStar, -⟩ :=
      Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub
        ⟨z₀, hz₀⟩ hlim_norm hcl_sub
    exact ⟨xStar, hxStar⟩
  exact ⟨hweak, hd_rate, hg_rate⟩

/-- Strong convergence and $o(1/k^2)$ rates for `fastKM` in finite-dimensional spaces. -/
theorem fastKM_tendsto_of_finiteDimensional [FiniteDimensional ℝ H] {S : H → H}
    (hS : LipschitzWith 1 S) (hfix : (Function.fixedPoints S).Nonempty)
    {α β ρ : ℝ} (hα : 2 < α) (hβ : 0 < β) (hρ₁ : 1 < ρ) (hρ₂ : ρ < α - 1)
    (x₀ x₁ : H) :
    (∃ xStar ∈ Function.fixedPoints S,
      Tendsto (fastKM S α β ρ x₀ x₁) atTop (𝓝 xStar)) ∧
    ((fun k ↦ ‖fastKM S α β ρ x₀ x₁ (k + 1) - fastKM S α β ρ x₀ x₁ k‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k ↦ ‖fastKM S α β ρ x₀ x₁ k - S (fastKM S α β ρ x₀ x₁ k)‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  obtain ⟨⟨xStar, hxStar, hweak⟩, hd, hg⟩ :=
    fastKM_tendsto_weak_and_o_inv_sq hS hfix hα hβ hρ₁ hρ₂ x₀ x₁
  exact ⟨⟨xStar, hxStar, tendsto_of_tendsto_toWeakSpace_of_finiteDim hweak⟩, hd, hg⟩

private lemma krasnoselskiiAvg_lipschitzWith_one_of_isAveragedIoc {θ s : ℝ} {T : H → H}
    (hT : IsAveragedIoc θ T) (hs : s ∈ Set.Ioc (0 : ℝ) (1 / θ)) :
    LipschitzWith 1 (krasnoselskiiAvg s T) :=
  let ⟨⟨hθ0, _⟩, R, hR, hTR⟩ := hT
  IsAveragedIoc.lipschitzWith_one
    ⟨⟨mul_pos hs.1 hθ0,
        (mul_le_mul_of_nonneg_right hs.2 hθ0.le).trans_eq (one_div_mul_cancel hθ0.ne')⟩,
      R, hR, fun x ↦ by rw [krasnoselskiiAvg_apply, hTR x]; module⟩

/-- Relaxed fast Krasnosel'ski\u{\i}--Mann theorem for `IsAveragedIoc θ T` and
`s ∈ (0, 1 / θ]`. -/
theorem fastKM_krasnoselskiiAvg_tendsto_weak_and_o_inv_sq [CompleteSpace H] {θ s : ℝ}
    {T : H → H} (hT : IsAveragedIoc θ T) (hs : s ∈ Set.Ioc (0 : ℝ) (1 / θ))
    (hfix : (Function.fixedPoints T).Nonempty)
    {α β ρ : ℝ} (hα : 2 < α) (hβ : 0 < β) (hρ₁ : 1 < ρ) (hρ₂ : ρ < α - 1)
    (x₀ x₁ : H) :
    (∃ xStar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
    ((fun k ↦ ‖fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ (k + 1) -
        fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k ↦ ‖fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k -
        T (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k)‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  have hS := krasnoselskiiAvg_lipschitzWith_one_of_isAveragedIoc hT hs
  have hfixS : (Function.fixedPoints (krasnoselskiiAvg s T)).Nonempty := by
    rwa [fixedPoints_krasnoselskiiAvg hs.1.ne']
  obtain ⟨⟨xStar, hxStar, hweak⟩, hd, hg⟩ :=
    fastKM_tendsto_weak_and_o_inv_sq hS hfixS hα hβ hρ₁ hρ₂ x₀ x₁
  rw [fixedPoints_krasnoselskiiAvg hs.1.ne'] at hxStar
  refine ⟨⟨xStar, hxStar, hweak⟩, hd,
    (hg.const_mul_left (s⁻¹ ^ 2)).congr_left fun k ↦ ?_⟩
  have hsub : fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k -
      T (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k) =
      s⁻¹ • (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k -
        krasnoselskiiAvg s T (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k)) := by
    rw [krasnoselskiiAvg_apply, ← inv_smul_smul₀ hs.1.ne' (_ - T _)]; congr 1; module
  rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Strong convergence and $o(1/k^2)$ rates for relaxed `fastKM` in finite-dimensional
spaces. -/
theorem fastKM_krasnoselskiiAvg_tendsto_of_finiteDimensional [FiniteDimensional ℝ H]
    {θ s : ℝ} {T : H → H} (hT : IsAveragedIoc θ T) (hs : s ∈ Set.Ioc (0 : ℝ) (1 / θ))
    (hfix : (Function.fixedPoints T).Nonempty)
    {α β ρ : ℝ} (hα : 2 < α) (hβ : 0 < β) (hρ₁ : 1 < ρ) (hρ₂ : ρ < α - 1)
    (x₀ x₁ : H) :
    (∃ xStar ∈ Function.fixedPoints T,
      Tendsto (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁) atTop (𝓝 xStar)) ∧
    ((fun k ↦ ‖fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ (k + 1) -
        fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k ↦ ‖fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k -
        T (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k)‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
  let ⟨⟨xStar, hxStar, hweak⟩, hd, hg⟩ :=
    fastKM_krasnoselskiiAvg_tendsto_weak_and_o_inv_sq hT hs hfix hα hβ hρ₁ hρ₂ x₀ x₁
  ⟨⟨xStar, hxStar, tendsto_of_tendsto_toWeakSpace_of_finiteDim hweak⟩, hd, hg⟩

end ConvergenceProof

section MetricTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- $M$-metric Bo\c{t}--Nguyen Theorem 3.3 for an $M$-nonexpansive operator $S : H \to H$. -/
theorem fastKM_metric_tendsto_weak_and_o_inv_sq [CompleteSpace H]
    (hM : IsMetricOperator M lMin lMax) {S : H → H}
    (hS : ∀ x y : H, metricNorm M (S x - S y) ≤ metricNorm M (x - y))
    (hfix : (Function.fixedPoints S).Nonempty)
    {α β ρ : ℝ} (hα : 2 < α) (hβ : 0 < β) (hρ₁ : 1 < ρ) (hρ₂ : ρ < α - 1)
    (x₀ x₁ : H) :
    (∃ xStar ∈ Function.fixedPoints S,
      Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM S α β ρ x₀ x₁ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
    ((fun k ↦ metricNorm M (fastKM S α β ρ x₀ x₁ (k + 1) -
        fastKM S α β ρ x₀ x₁ k) ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k ↦ metricNorm M (fastKM S α β ρ x₀ x₁ k -
        S (fastKM S α β ρ x₀ x₁ k)) ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  let S' : MetricPoint hM → MetricPoint hM := fun x ↦ ⟨S x.toInner⟩
  have hS' : LipschitzWith 1 S' := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [S', MetricPoint.dist_def] using hS x.toInner y.toInner
  have hfix' : (Function.fixedPoints S').Nonempty :=
    let ⟨z, hz⟩ := hfix; ⟨⟨z⟩, by ext; exact hz⟩
  obtain ⟨⟨xStar', hxStar', hweak'⟩, hd', hg'⟩ :=
    fastKM_tendsto_weak_and_o_inv_sq hS' hfix' hα hβ hρ₁ hρ₂ ⟨x₀⟩ ⟨x₁⟩
  refine ⟨⟨xStar'.toInner, congrArg MetricPoint.toInner hxStar',
    (MetricPoint.tendsto_toWeakSpace_iff.mp hweak').congr fun k ↦ by
      simp [S', fastKM_metricPoint]⟩,
    hd'.congr_left fun k ↦ by
      simp [S', fastKM_metricPoint, MetricPoint.norm_def, MetricPoint.sub_toInner],
    hg'.congr_left fun k ↦ by
      simp [S', fastKM_metricPoint, MetricPoint.norm_def, MetricPoint.sub_toInner]⟩

/-- Finite-dimensional strong convergence and $o(1/k^2)$ $M$-metric rates for `fastKM`. -/
theorem fastKM_metric_tendsto_of_finiteDimensional [FiniteDimensional ℝ H]
    (hM : IsMetricOperator M lMin lMax) {S : H → H}
    (hS : ∀ x y : H, metricNorm M (S x - S y) ≤ metricNorm M (x - y))
    (hfix : (Function.fixedPoints S).Nonempty)
    {α β ρ : ℝ} (hα : 2 < α) (hβ : 0 < β) (hρ₁ : 1 < ρ) (hρ₂ : ρ < α - 1)
    (x₀ x₁ : H) :
    (∃ xStar ∈ Function.fixedPoints S,
      Tendsto (fastKM S α β ρ x₀ x₁) atTop (𝓝 xStar)) ∧
    ((fun k ↦ metricNorm M (fastKM S α β ρ x₀ x₁ (k + 1) -
        fastKM S α β ρ x₀ x₁ k) ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k ↦ metricNorm M (fastKM S α β ρ x₀ x₁ k -
        S (fastKM S α β ρ x₀ x₁ k)) ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
  let ⟨⟨xStar, hxStar, hweak⟩, hd, hg⟩ :=
    fastKM_metric_tendsto_weak_and_o_inv_sq hM hS hfix hα hβ hρ₁ hρ₂ x₀ x₁
  ⟨⟨xStar, hxStar, tendsto_of_tendsto_toWeakSpace_of_finiteDim hweak⟩, hd, hg⟩

/-- Relaxed $M$-metric Bo\c{t}--Nguyen theorem for `IsMetricAveragedIoc M θ T` and
`s ∈ (0, 1 / θ]`. -/
theorem fastKM_krasnoselskiiAvg_metric_tendsto_weak_and_o_inv_sq [CompleteSpace H]
    (hM : IsMetricOperator M lMin lMax) {θ s : ℝ} {T : H → H}
    (hT : IsMetricAveragedIoc M θ T) (hs : s ∈ Set.Ioc (0 : ℝ) (1 / θ))
    (hfix : (Function.fixedPoints T).Nonempty)
    {α β ρ : ℝ} (hα : 2 < α) (hβ : 0 < β) (hρ₁ : 1 < ρ) (hρ₂ : ρ < α - 1)
    (x₀ x₁ : H) :
    (∃ xStar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
    ((fun k ↦ metricNorm M (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ (k + 1) -
        fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k) ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k ↦ metricNorm M (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k -
        T (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k)) ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  let T' : MetricPoint hM → MetricPoint hM := fun x ↦ ⟨T x.toInner⟩
  have hfix' : (Function.fixedPoints T').Nonempty :=
    let ⟨z, hz⟩ := hfix; ⟨⟨z⟩, by ext; exact hz⟩
  have havg_fn : krasnoselskiiAvg s T' = fun x ↦ ⟨krasnoselskiiAvg s T x.toInner⟩ := by
    funext x; ext; simp [T', krasnoselskiiAvg_apply]
  have hkm_eq : ∀ k, fastKM (krasnoselskiiAvg s T') α β ρ ⟨x₀⟩ ⟨x₁⟩ k =
      ⟨fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k⟩ := fun k ↦ by
    rw [havg_fn, fastKM_metricPoint]
  obtain ⟨⟨xStar', hxStar', hweak'⟩, hd', hg'⟩ :=
    fastKM_krasnoselskiiAvg_tendsto_weak_and_o_inv_sq
      (hT.isAveragedIoc_metricPoint hM) hs hfix' hα hβ hρ₁ hρ₂ ⟨x₀⟩ ⟨x₁⟩
  dsimp only [T'] at hkm_eq
  refine ⟨⟨xStar'.toInner, congrArg MetricPoint.toInner hxStar',
    (MetricPoint.tendsto_toWeakSpace_iff.mp hweak').congr fun k ↦ by simp [hkm_eq]⟩,
    hd'.congr_left fun k ↦ by simp [hkm_eq, MetricPoint.norm_def, MetricPoint.sub_toInner],
    hg'.congr_left fun k ↦ by simp [hkm_eq, MetricPoint.norm_def, MetricPoint.sub_toInner]⟩

/-- Finite-dimensional strong convergence and $o(1/k^2)$ $M$-metric rates for relaxed
`fastKM`. -/
theorem fastKM_krasnoselskiiAvg_metric_tendsto_of_finiteDimensional [FiniteDimensional ℝ H]
    (hM : IsMetricOperator M lMin lMax) {θ s : ℝ} {T : H → H}
    (hT : IsMetricAveragedIoc M θ T) (hs : s ∈ Set.Ioc (0 : ℝ) (1 / θ))
    (hfix : (Function.fixedPoints T).Nonempty)
    {α β ρ : ℝ} (hα : 2 < α) (hβ : 0 < β) (hρ₁ : 1 < ρ) (hρ₂ : ρ < α - 1)
    (x₀ x₁ : H) :
    (∃ xStar ∈ Function.fixedPoints T,
      Tendsto (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁) atTop (𝓝 xStar)) ∧
    ((fun k ↦ metricNorm M (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ (k + 1) -
        fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k) ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k ↦ metricNorm M (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k -
        T (fastKM (krasnoselskiiAvg s T) α β ρ x₀ x₁ k)) ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
  let ⟨⟨xStar, hxStar, hweak⟩, hd, hg⟩ :=
    fastKM_krasnoselskiiAvg_metric_tendsto_weak_and_o_inv_sq
      hM hT hs hfix hα hβ hρ₁ hρ₂ x₀ x₁
  ⟨⟨xStar, hxStar, tendsto_of_tendsto_toWeakSpace_of_finiteDim hweak⟩, hd, hg⟩

end MetricTransfer

end FastKM

/-! ### Standard Krasnosel'ski\u{\i}--Mann Non-Ergodic `o(1/k)` Rate -/

section StandardKM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Non-ergodic $o(1/k)$ residual and step-size decay for standard Krasnosel'ski\u{\i}--Mann
iterations `krasnoselskiiMann T lam x₀` of `IsAveragedOn α Set.univ T` with
`c ≤ lam k ≤ 1 / α - c` (`c > 0`). -/
theorem isLittleO_norm_sq_krasnoselskiiMann_of_isAveragedOn {α c : ℝ} {T : H → H}
    (hT : IsAveragedOn α Set.univ T) (hfix : (Function.fixedPoints T).Nonempty)
    {lam : ℕ → ℝ} (hc : 0 < c) (hlam0 : ∀ k, c ≤ lam k)
    (hlam1 : ∀ k, lam k ≤ 1 / α - c) (x₀ : H) :
    ((fun k ↦ ‖krasnoselskiiMann T lam x₀ (k + 1) - krasnoselskiiMann T lam x₀ k‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ)) ∧
    ((fun k ↦ ‖krasnoselskiiMann T lam x₀ k - T (krasnoselskiiMann T lam x₀ k)‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ)) := by
  let x := krasnoselskiiMann T lam x₀
  let a : ℕ → ℝ := fun k ↦ ‖x k - T (x k)‖ ^ 2
  have hα0 : 0 < α := hT.pos
  have hlam_ge0 : ∀ k, 0 ≤ lam k := fun k ↦ hc.le.trans (hlam0 k)
  have hlam_le : ∀ k, lam k ≤ 1 / α := fun k ↦ (hlam1 k).trans (by linarith)
  have ha_nn : ∀ k, 0 ≤ a k := fun _ ↦ sq_nonneg _
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
    have hstep := hT.norm_sub_krasnoselskiiAvg_le (hlam_ge0 k) (hlam_le k) (x k)
    dsimp only [a, x] at hstep ⊢
    rw [krasnoselskiiAvg_apply, ← krasnoselskiiMann_succ T lam x₀ k,
      norm_sub_rev (T (krasnoselskiiMann T lam x₀ (k + 1))),
      norm_sub_rev (T (krasnoselskiiMann T lam x₀ k))] at hstep
    exact pow_le_pow_left₀ (norm_nonneg _) hstep 2
  obtain ⟨z₀, hz₀⟩ := hfix
  have ha_sum : Summable a := by
    have hdesc : ∀ k : ℕ,
        c ^ 2 * a k ≤ ‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2 := fun k ↦ by
      have hsq := hT.norm_krasnoselskiiAvg_sub_sq_le (hlam_ge0 k) (x k) hz₀
      dsimp only [x] at hsq ⊢
      rw [krasnoselskiiAvg_apply, ← krasnoselskiiMann_succ T lam x₀ k] at hsq
      have hmul := mul_le_mul_of_nonneg_right
        (show c ^ 2 ≤ lam k * (1 / α - lam k) by have := hlam0 k; have := hlam1 k; nlinarith)
        (ha_nn k)
      dsimp only [a] at hmul ⊢; linarith
    exact ((summable_of_sum_range_le (fun k ↦ mul_nonneg (sq_nonneg c) (ha_nn k))
      (c := ‖x 0 - z₀‖ ^ 2) fun N ↦ (Finset.sum_le_sum fun k _ ↦ hdesc k).trans <| by
        rw [Finset.sum_range_sub' (fun k ↦ ‖x k - z₀‖ ^ 2) N]
        exact sub_le_self _ (sq_nonneg _)).mul_left (c ^ 2)⁻¹).congr fun k ↦ by
          field_simp [(sq_pos_of_pos hc).ne']
  have ha_rate := isLittleO_inv_of_antitone_summable ha_nn ha_anti ha_sum
  have hstep_bigO : (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) =O[atTop] a :=
    IsBigO.of_bound ((1 / α) ^ 2) (Eventually.of_forall fun k ↦ by
      have hsucc : x (k + 1) - x k = lam k • (T (x k) - x k) := by
        dsimp only [x]; rw [krasnoselskiiMann_succ]; module
      rw [hsucc, norm_smul, norm_sub_rev (T (x k)), Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (ha_nn k), Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlam_ge0 k) (hlam_le k) 2) (ha_nn k))
  exact ⟨hstep_bigO.trans_isLittleO ha_rate, ha_rate⟩

/-- Non-ergodic $o(1/k)$ step-size and residual decay for Picard iterates `T^[k] x₀`
of an `α`-averaged operator `IsAveragedOn α Set.univ T` with `α < 1`. -/
theorem isLittleO_norm_sq_krasnoselskiiMann_sub_of_isAveragedOn {α : ℝ} {T : H → H}
    (hT : IsAveragedOn α Set.univ T) (hα1 : α < 1) (hfix : (Function.fixedPoints T).Nonempty)
    (x₀ : H) :
    ((fun k ↦ ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ 2) =o[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ)) ∧
    ((fun k ↦ ‖T^[k] x₀ - T (T^[k] x₀)‖ ^ 2) =o[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ)) := by
  have hα0 : 0 < α := hT.pos
  set c : ℝ := min (1 / 2 : ℝ) ((1 / α - 1) / 2)
  have hc : 0 < c := lt_min (by norm_num) (half_pos (sub_pos.mpr ((one_lt_div hα0).mpr hα1)))
  have hlam0 : ∀ _ : ℕ, c ≤ (1 : ℝ) := fun _ ↦ (min_le_left _ _).trans (by norm_num)
  have hlam1 : ∀ _ : ℕ, (1 : ℝ) ≤ 1 / α - c := fun _ ↦ by
    linarith [min_le_right (1 / 2) ((1 / α - 1) / 2)]
  have hkm : ∀ k : ℕ, krasnoselskiiMann T (fun _ ↦ 1) x₀ k = T^[k] x₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [krasnoselskiiMann_succ, ih, Function.iterate_succ_apply']; module
  have hres := isLittleO_norm_sq_krasnoselskiiMann_of_isAveragedOn hT hfix hc hlam0 hlam1 x₀
  simpa only [hkm, Function.iterate_succ_apply'] using hres

/-- Finite-dimensional strong convergence and $o(1/k)$ rates for `krasnoselskiiMann`. -/
theorem krasnoselskiiMann_tendsto_of_finiteDimensional_of_isAveragedOn [FiniteDimensional ℝ H]
    {α c : ℝ} {T : H → H} (hT : IsAveragedOn α Set.univ T)
    (hfix : (Function.fixedPoints T).Nonempty) {lam : ℕ → ℝ} (hc : 0 < c)
    (hlam0 : ∀ k, c ≤ lam k) (hlam1 : ∀ k, lam k ≤ 1 / α - c) (x₀ : H) :
    (∃ xStar ∈ Function.fixedPoints T,
      Tendsto (krasnoselskiiMann T lam x₀) atTop (𝓝 xStar)) ∧
    ((fun k ↦ ‖krasnoselskiiMann T lam x₀ (k + 1) - krasnoselskiiMann T lam x₀ k‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ)) ∧
    ((fun k ↦ ‖krasnoselskiiMann T lam x₀ k - T (krasnoselskiiMann T lam x₀ k)‖ ^ 2)
      =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ)) := by
  have hα0 : 0 < α := hT.pos
  have hnot : ¬ Summable (fun k ↦ lam k * (1 - α * lam k)) := fun hsum ↦ by
    have hlb : ∀ k, α * c ^ 2 ≤ lam k * (1 - α * lam k) := fun k ↦ by
      have := mul_le_mul_of_nonneg_left (hlam1 k) hα0.le
      rw [mul_sub, mul_one_div_cancel hα0.ne'] at this
      exact (mul_le_mul (hlam0 k) (by linarith : α * c ≤ 1 - α * lam k)
        (by positivity) (hc.le.trans (hlam0 k))).trans_eq' (by ring)
    exact absurd (tendsto_const_nhds_iff.mp
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlb hsum).tendsto_atTop_zero)
      (by positivity)
  obtain ⟨xStar, ⟨hxStar, hweak⟩, -⟩ :=
    hT.existsUnique_mem_and_tendsto_toWeakSpace_krasnoselskiiMann hfix
      (fun k ↦ hc.le.trans (hlam0 k)) (fun k ↦ (hlam1 k).trans (by linarith)) hnot x₀
  exact ⟨⟨xStar, hxStar, tendsto_of_tendsto_toWeakSpace_of_finiteDim hweak⟩,
    isLittleO_norm_sq_krasnoselskiiMann_of_isAveragedOn hT hfix hc hlam0 hlam1 x₀⟩

private lemma krasnoselskiiMann_metricPoint {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (T : H → H) (lam : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    krasnoselskiiMann (fun x : MetricPoint hM ↦ ⟨T x.toInner⟩) lam ⟨x₀⟩ k =
      ⟨krasnoselskiiMann T lam x₀ k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext; simp only [krasnoselskiiMann_succ, ih, MetricPoint.add_toInner,
      MetricPoint.smul_toInner, MetricPoint.toInner_mk]

/-- $M$-metric non-ergodic $o(1/k)$ residual and step-size decay for `krasnoselskiiMann`. -/
theorem isLittleO_metricNorm_sq_krasnoselskiiMann_of_isMetricAveragedIoc
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax) {θ c : ℝ}
    {T : H → H} (hT : IsMetricAveragedIoc M θ T) (hfix : (Function.fixedPoints T).Nonempty)
    {lam : ℕ → ℝ} (hc : 0 < c) (hlam0 : ∀ k, c ≤ lam k)
    (hlam1 : ∀ k, lam k ≤ 1 / θ - c) (x₀ : H) :
    ((fun k ↦ metricNorm M (krasnoselskiiMann T lam x₀ (k + 1) -
        krasnoselskiiMann T lam x₀ k) ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ)) ∧
    ((fun k ↦ metricNorm M (krasnoselskiiMann T lam x₀ k -
        T (krasnoselskiiMann T lam x₀ k)) ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ)) :=
  let hfix' : (Function.fixedPoints (fun x : MetricPoint hM ↦ ⟨T x.toInner⟩)).Nonempty :=
    let ⟨z, hz⟩ := hfix; ⟨⟨z⟩, by ext; exact hz⟩
  let ⟨hd', hg'⟩ := isLittleO_norm_sq_krasnoselskiiMann_of_isAveragedOn
    (isAveragedOn_univ_iff_isAveragedIoc.mpr (hT.isAveragedIoc_metricPoint hM))
    hfix' hc hlam0 hlam1 ⟨x₀⟩
  ⟨hd'.congr_left fun k ↦ by
      simp [krasnoselskiiMann_metricPoint, MetricPoint.norm_def, MetricPoint.sub_toInner],
    hg'.congr_left fun k ↦ by
      simp [krasnoselskiiMann_metricPoint, MetricPoint.norm_def, MetricPoint.sub_toInner]⟩

/-- Finite-dimensional strong convergence and $o(1/k)$ $M$-metric rates for
`krasnoselskiiMann`. -/
theorem krasnoselskiiMann_metric_tendsto_of_finiteDimensional_of_isMetricAveragedIoc
    [FiniteDimensional ℝ H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {θ c : ℝ} {T : H → H}
    (hT : IsMetricAveragedIoc M θ T) (hfix : (Function.fixedPoints T).Nonempty)
    {lam : ℕ → ℝ} (hc : 0 < c) (hlam0 : ∀ k, c ≤ lam k)
    (hlam1 : ∀ k, lam k ≤ 1 / θ - c) (x₀ : H) :
    (∃ xStar ∈ Function.fixedPoints T,
      Tendsto (krasnoselskiiMann T lam x₀) atTop (𝓝 xStar)) ∧
    ((fun k ↦ metricNorm M (krasnoselskiiMann T lam x₀ (k + 1) -
        krasnoselskiiMann T lam x₀ k) ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ)) ∧
    ((fun k ↦ metricNorm M (krasnoselskiiMann T lam x₀ k -
        T (krasnoselskiiMann T lam x₀ k)) ^ 2) =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ)) :=
  let hfix' : (Function.fixedPoints (fun x : MetricPoint hM ↦ ⟨T x.toInner⟩)).Nonempty :=
    let ⟨z, hz⟩ := hfix; ⟨⟨z⟩, by ext; exact hz⟩
  let ⟨⟨xStar', hxStar', hlim'⟩, hd', hg'⟩ :=
    krasnoselskiiMann_tendsto_of_finiteDimensional_of_isAveragedOn
      (isAveragedOn_univ_iff_isAveragedIoc.mpr (hT.isAveragedIoc_metricPoint hM))
      hfix' hc hlam0 hlam1 ⟨x₀⟩
  ⟨⟨xStar'.toInner, congrArg MetricPoint.toInner hxStar', by
      simpa [krasnoselskiiMann_metricPoint] using MetricPoint.tendsto_iff.mp hlim'⟩,
    hd'.congr_left fun k ↦ by
      simp [krasnoselskiiMann_metricPoint, MetricPoint.norm_def, MetricPoint.sub_toInner],
    hg'.congr_left fun k ↦ by
      simp [krasnoselskiiMann_metricPoint, MetricPoint.norm_def, MetricPoint.sub_toInner]⟩

end StandardKM

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- On any real Hilbert space `H`, `fastKM (fun x ↦ -x) α β ρ x₀ x₁` converges weakly to
`0` with `o(1/k^2)` step-size and residual rates for `α > 2`, `β > 0`, `1 < ρ < α - 1`. -/
theorem fastKM_neg_id_tendsto_zero_and_o_inv_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α β ρ : ℝ}
    (hα : 2 < α) (hβ : 0 < β) (hρ₁ : 1 < ρ) (hρ₂ : ρ < α - 1) (x₀ x₁ : H) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM (fun x : H ↦ -x) α β ρ x₀ x₁ k))
      atTop (𝓝 (toWeakSpace ℝ H (0 : H))) ∧
    ((fun k ↦ ‖fastKM (fun x : H ↦ -x) α β ρ x₀ x₁ (k + 1) -
        fastKM (fun x : H ↦ -x) α β ρ x₀ x₁ k‖ ^ 2) =o[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k ↦ ‖(2 : ℝ) • fastKM (fun x : H ↦ -x) α β ρ x₀ x₁ k‖ ^ 2) =o[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  obtain ⟨⟨xStar, hxStar, hweak⟩, hd, hg⟩ :=
    fastKM_tendsto_weak_and_o_inv_sq
      (LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [dist_neg_neg] :
        LipschitzWith 1 (fun x : H ↦ -x)) ⟨0, neg_zero⟩ hα hβ hρ₁ hρ₂ x₀ x₁
  have hx0 : xStar = 0 := by
    have hneg : -xStar = xStar := Function.mem_fixedPoints_iff.mp hxStar
    calc xStar = (1 / 2 : ℝ) • (xStar + -xStar) := by rw [hneg]; module
      _ = 0 := by simp
  rw [hx0] at hweak
  exact ⟨hweak, hd, hg.congr_left fun k ↦ by congr 2; rw [sub_neg_eq_add]; module⟩

private noncomputable def negIdCoeff (α β : ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => 1
  | k + 2 =>
      let n : ℝ := ((k + 1 : ℕ) : ℝ)
      ((α - 2) / (n + β)) * negIdCoeff α β (k + 1) +
        ((n + β - α) / (n + β)) * negIdCoeff α β k

private lemma tendsto_abs_add_mul_zero {c : ℕ → ℝ}
    (hc : Tendsto (fun k : ℕ ↦ (k : ℝ) * |c k|) atTop (𝓝 0)) (r : ℝ) :
    Tendsto (fun k : ℕ ↦ |(k : ℝ) + r| * |c k|) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    (by simpa using hc.const_mul (1 + |r|))
  have hn1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : |(k : ℝ) + r| ≤ (k : ℝ) + |r| :=
    (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg k)])
  have hbd : |(k : ℝ) + r| ≤ (1 + |r|) * (k : ℝ) := by
    linarith [le_mul_of_one_le_right (abs_nonneg r) hn1]
  exact (mul_le_mul_of_nonneg_right hbd (abs_nonneg _)).trans_eq (by ring)

/-- Sharpness of `1 < ρ`: at `ρ = 1`, for every `α > 2`, `β > 0`, and nonzero `v : H`,
`‖z k - (-z k)‖ ^ 2` fails to be `o(1/k^2)` for `z := fastKM (fun x ↦ -x) α β 1 0 v`. -/
theorem not_isLittleO_fastKM_neg_id_rho_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α β : ℝ} (hβ : 0 < β) {v : H} (hv : v ≠ 0) :
    ¬ ((fun k ↦ ‖fastKM (fun x : H ↦ -x) α β 1 0 v k -
        (-fastKM (fun x : H ↦ -x) α β 1 0 v k)‖ ^ 2) =o[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  let c := negIdCoeff α β
  have hz : ∀ k : ℕ, fastKM (fun x : H ↦ -x) α β 1 0 v k = c k • v := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simp [c, negIdCoeff]
      · simp [c, negIdCoeff]
      · have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + β := by positivity
        rw [fastKM_succ_succ, ih k (by omega), ih (k + 1) (by omega)]
        change _ = c (k + 2) • v; simp only [c, negIdCoeff]
        rw [← neg_smul, ← neg_smul, ← sub_smul, ← sub_smul, smul_smul, smul_smul,
          ← add_smul, ← add_smul]
        congr 1; field_simp [hn_pos.ne']; ring
  have hinv : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) + β - 1) * c (k + 1) +
      (((k + 1 : ℕ) : ℝ) + β - α) * c k = β := fun k ↦ by
    induction k with
    | zero => simp [c, negIdCoeff]
    | succ k ih =>
      have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + β := by positivity
      have hrec : c (k + 2) = ((α - 2) / (((k + 1 : ℕ) : ℝ) + β)) * c (k + 1) +
          ((((k + 1 : ℕ) : ℝ) + β - α) / (((k + 1 : ℕ) : ℝ) + β)) * c k := rfl
      rw [hrec]
      calc (((k + 2 : ℕ) : ℝ) + β - 1) *
              (((α - 2) / (((k + 1 : ℕ) : ℝ) + β)) * c (k + 1) +
                ((((k + 1 : ℕ) : ℝ) + β - α) / (((k + 1 : ℕ) : ℝ) + β)) * c k) +
            (((k + 2 : ℕ) : ℝ) + β - α) * c (k + 1)
          = (((k + 1 : ℕ) : ℝ) + β - 1) * c (k + 1) +
              (((k + 1 : ℕ) : ℝ) + β - α) * c k := by
            field_simp [hn_pos.ne']; push_cast; ring
        _ = β := ih
  intro ho
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hk_c_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * |c k|) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ ((k : ℝ) * |c k|) ^ 2) atTop (𝓝 0) := by
      have h1 := ho.tendsto_div_nhds_zero.const_mul (4 * ‖v‖ ^ 2)⁻¹
      rw [mul_zero] at h1; refine h1.congr fun k ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0; simp [c, negIdCoeff, hz]
      · have hz2 : fastKM (fun x : H ↦ -x) α β 1 0 v k -
            (-fastKM (fun x : H ↦ -x) α β 1 0 v k) = (2 * c k) • v := by
          rw [hz k, sub_neg_eq_add]; module
        rw [hz2, norm_smul, Real.norm_eq_abs, mul_pow, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        field_simp [hv_pos.ne', Nat.cast_ne_zero.mpr hk0]; ring
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hdiv).congr
      fun _ ↦ Real.sqrt_sq (by positivity)
  have h1_lim :
      Tendsto (fun k : ℕ ↦ |(((k + 1 : ℕ) : ℝ) + β - 1)| * |c (k + 1)|) atTop (𝓝 0) :=
    ((tendsto_abs_add_mul_zero hk_c_lim (β - 1)).comp (tendsto_add_atTop_nat 1)).congr
      fun k ↦ by dsimp only [Function.comp_def]; congr 2; ring
  have h2_lim :
      Tendsto (fun k : ℕ ↦ |(((k + 1 : ℕ) : ℝ) + β - α)| * |c k|) atTop (𝓝 0) :=
    (tendsto_abs_add_mul_zero hk_c_lim (1 + β - α)).congr fun k ↦ by
      congr 2; push_cast; ring
  have hle0 : β ≤ 0 := ge_of_tendsto (by simpa only [add_zero] using h1_lim.add h2_lim) <|
    Eventually.of_forall fun k ↦ by
      have htri := abs_add_le ((((k + 1 : ℕ) : ℝ) + β - 1) * c (k + 1))
        ((((k + 1 : ℕ) : ℝ) + β - α) * c k)
      rw [hinv k, abs_of_pos hβ, abs_mul, abs_mul] at htri; exact htri
  linarith

/-- Explicit nontrivial $M$-metric witness for `fastKM_krasnoselskiiAvg_metric`:
on `ℝ` with `M x = 2 * x`, `T x = (1 / 2) * x` is `(1 / 2)`-averaged with respect to `M`, and
`fastKM (krasnoselskiiAvg 2 T) 4 1 2 x₀ x₁` converges to `0` with $o(1/k^2)$ rates. -/
theorem exists_nontrivial_isMetricAveragedIoc_fastKM_witness :
    ∃ (M : ℝ →L[ℝ] ℝ) (_hM : IsMetricOperator M 2 2) (T : ℝ → ℝ),
      IsMetricAveragedIoc M (1 / 2) T ∧ (0 : ℝ) ∈ Function.fixedPoints T ∧
      ∀ x₀ x₁ : ℝ,
        (∃ xStar ∈ Function.fixedPoints T,
          Tendsto (fastKM (krasnoselskiiAvg 2 T) 4 1 2 x₀ x₁) atTop (𝓝 xStar)) ∧
        ((fun k ↦ metricNorm M (fastKM (krasnoselskiiAvg 2 T) 4 1 2 x₀ x₁ (k + 1) -
            fastKM (krasnoselskiiAvg 2 T) 4 1 2 x₀ x₁ k) ^ 2) =o[atTop]
          fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
  let M : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let hM : IsMetricOperator M 2 2 :=
    { isSymmetric := fun x y ↦ by simp [M]; ring, pos_lower := by norm_num,
      lower_le := fun x ↦ by simp [M, sq]; linarith,
      le_upper := fun x ↦ by simp [M, sq]; linarith }
  let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let hT : IsMetricAveragedIoc M (1 / 2) T :=
    ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ 0, fun _ _ ↦ by simp [metricNorm_def],
      fun x ↦ by dsimp only [T]; rw [smul_zero, add_zero, smul_eq_mul]; ring⟩
  let hfix : (0 : ℝ) ∈ Function.fixedPoints T := by simp [T, Function.IsFixedPt]
  ⟨M, hM, T, hT, hfix, fun x₀ x₁ ↦
    let ⟨hconv, hd, _⟩ := fastKM_krasnoselskiiAvg_metric_tendsto_of_finiteDimensional
      (s := 2) (α := 4) (β := 1) (ρ := 2) hM hT ⟨by norm_num, by norm_num⟩ ⟨0, hfix⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) x₀ x₁
    ⟨hconv, hd⟩⟩

end Witnesses

end Optimization

