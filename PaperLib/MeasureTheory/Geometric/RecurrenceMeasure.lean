module

public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Quantitative Recurrence Rates and Hausdorff Measure Bounds

This module develops quantitative Poincaré recurrence rates and Hausdorff measure lower bounds
following Pawelec's recurrence method:

1. **Quantitative recurrence rate and Hausdorff upper density ratio**:
   `MeasureTheory.recRateLower T β x := liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * edist (T^[n] x) x ^ β)
   atTop` and `MeasureTheory.hausdorffUpperDensityRatio μ β x :=
   limsup (fun r : ℝ ↦ μH[β] (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0)`.
2. **Unconditional global Hausdorff measure lower bounds**:
   for any measure-preserving map `T` of a finite Borel measure `μ` on a metric space `X` (either
   under `[SecondCountableTopology X]` with zero continuity assumptions, or under `Continuous T`
   or compact forward-invariance without `[SecondCountableTopology X]`), the measurable
   exhaustion sets `MeasureTheory.nonReturnLevel T β c k₀ m` satisfy a Kac anti-collision
   disjoint-preimage bound on small sets and sum over countable Hausdorff covers to yield
   `c * μ (E ∩ A) ≤ μ Set.univ * μH[β] A` whenever `c ≤ recRateLower T β x` on `E`, together
   with probability-measure, Krylov--Bogolyubov, and periodic-point-free countable-exception
   corollaries.
3. **Pointwise density inequality (Pawelec's Theorem)**:
   for any Vitali family with concentric closed-ball convergence (instantiated both under
   `[HasBesicovitchCovering X]` and under `[IsUnifLocDoublingMeasure μ]`, as well as on every
   additive circle `AddCircle p` via `MeasureTheory.hasBesicovitchCovering_addCircle` and
   `MeasureTheory.ae_recRateLower_le_hausdorffUpperDensityRatio_addCircle`),
   open-ball Lebesgue density implies `recRateLower T β x ≤ hausdorffUpperDensityRatio μ β x`
   `μ`-almost everywhere for any probability-preserving map `T`.
4. **Non-vacuity and sharpness witnesses**:
   exact `UnitAddCircle` calculations for `T = id` (`0 < 1` strict inequality), golden-ratio
   rotation (`ENNReal.ofReal (√5)⁻¹ ≤ μH[1] Set.univ = 1`), and `β = 0` sharpness on `Unit`.

## Main declarations

- `MeasureTheory.recRateLower`, `MeasureTheory.recRateLower_def`,
  `MeasureTheory.recRateLower_eq_ofReal_dist`, `MeasureTheory.recRateLower_id`,
  `MeasureTheory.recRateLower_eq_zero_of_isPeriodicPt`, `MeasureTheory.measurable_recRateLower`
- `MeasureTheory.hausdorffUpperDensityRatio`, `MeasureTheory.hausdorffUpperDensityRatio_def`,
  `MeasureTheory.hausdorffUpperDensityRatio_anti_measure`,
  `MeasureTheory.hausdorffUpperDensityRatio_smul`
- `MeasureTheory.nonReturnLevel`, `MeasureTheory.nonReturnLevel_def`,
  `MeasureTheory.mem_nonReturnLevel_iff`, `MeasureTheory.nonReturnLevel_mono_m`,
  `MeasureTheory.measurableSet_nonReturnLevel`,
  `MeasureTheory.isClosed_nonReturnLevel_of_continuous`,
  `MeasureTheory.isCompact_inter_nonReturnLevel`
- `MeasureTheory.mul_measure_inter_nonReturnLevel_inter_le_of_ediam_lt`,
  `MeasureTheory.mul_measure_inter_nonReturnLevel_inter_le_hausdorffMeasure`,
  `MeasureTheory.mul_measure_le_measure_univ_mul_hausdorffMeasure_of_forall_le_recRateLower`,
  `MeasureTheory.le_hausdorffMeasure_of_ae_le_recRateLower`,
  `MeasureTheory.measure_singleton_eq_zero_of_no_periodicPt`,
  `MeasureTheory.le_hausdorffMeasure_of_isCompact_mapsTo_of_forall_le_recRateLower`,
  `MeasureTheory.le_hausdorffMeasure_of_isCompact_mapsTo_of_countable_diff`
- `MeasureTheory.hasBesicovitchCovering_addCircle`,
  `MeasureTheory.ae_recRateLower_le_hausdorffUpperDensityRatio_of_vitaliFamily`,
  `MeasureTheory.ae_recRateLower_le_hausdorffUpperDensityRatio`,
  `MeasureTheory.ae_recRateLower_le_hausdorffUpperDensityRatio_addCircle`,
  `MeasureTheory.ae_recRateLower_le_hausdorffUpperDensityRatio_of_isUnifLocDoubling`
- Witnesses: `MeasureTheory.hausdorffUpperDensityRatio_unitAddCircle_volume`,
  `MeasureTheory.hausdorffMeasure_one_unitAddCircle_univ`,
  `MeasureTheory.recRateLower_id_unitAddCircle_lt_hausdorffUpperDensityRatio`,
  `MeasureTheory.le_recRateLower_goldenRotation`,
  `MeasureTheory.hausdorffMeasure_one_unitAddCircle_univ_ge_via_goldenRotation`,
  `MeasureTheory.not_le_hausdorffMeasure_at_zero_unit`
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### Quantitative Recurrence Rate and Hausdorff Upper Density Ratio -/

section Definitions

/-- Lower $\beta$-dimensional quantitative recurrence rate of a self-map $T : X \to X$ at $x \in X$:
$\liminf_{n \to \infty} n \cdot d(T^n x, x)^\beta \in [0, \infty]$. -/
noncomputable def recRateLower {X : Type*} [EDist X] (T : X → X) (β : ℝ) (x : X) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * edist (T^[n] x) x ^ β) atTop

/-- Definitional unfolding of `MeasureTheory.recRateLower`. -/
theorem recRateLower_def {X : Type*} [EDist X] (T : X → X) (β : ℝ) (x : X) :
    recRateLower T β x =
      liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * edist (T^[n] x) x ^ β) atTop := rfl

/-- Pointwise conversion between `(n : ℝ≥0∞) * edist (T^[n] x) x ^ β` and
`ENNReal.ofReal ((n : ℝ) * dist (T^[n] x) x ^ β)` for `0 ≤ β`. -/
theorem mul_edist_rpow_eq_ofReal_dist {X : Type*} [PseudoMetricSpace X] (T : X → X) {β : ℝ}
    (hβ : 0 ≤ β) (x : X) (n : ℕ) :
    (n : ℝ≥0∞) * edist (T^[n] x) x ^ β =
      ENNReal.ofReal ((n : ℝ) * dist (T^[n] x) x ^ β) := by
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]

/-- Bridge expressing `MeasureTheory.recRateLower` via `ENNReal.ofReal` and `dist` for `0 < β`. -/
theorem recRateLower_eq_ofReal_dist {X : Type*} [PseudoMetricSpace X] (T : X → X) {β : ℝ}
    (hβ : 0 < β) (x : X) :
    recRateLower T β x =
      liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * dist (T^[n] x) x ^ β)) atTop := by
  simp_rw [recRateLower_def, mul_edist_rpow_eq_ofReal_dist T hβ.le x]

/-- For `0 < β`, the identity map has `recRateLower id β x = 0` at every point `x`. -/
@[simp]
theorem recRateLower_id {X : Type*} [PseudoEMetricSpace X] {β : ℝ} (hβ : 0 < β) (x : X) :
    recRateLower id β x = 0 := by
  simp [recRateLower_def, edist_self, ENNReal.zero_rpow_of_pos hβ]

/-- Any periodic point of positive period has `recRateLower T β x = 0` for `0 < β`. -/
theorem recRateLower_eq_zero_of_isPeriodicPt {X : Type*} [PseudoEMetricSpace X] {T : X → X}
    {β : ℝ} (hβ : 0 < β) {x : X} {k : ℕ} (hk : 0 < k) (hper : T^[k] x = x) :
    recRateLower T β x = 0 := by
  rw [recRateLower_def]
  refine le_antisymm ?_ bot_le
  refine liminf_le_of_frequently_le' (frequently_atTop.2 fun N ↦ ⟨N * k, ?_, ?_⟩)
  · exact Nat.le_mul_of_pos_right N hk
  · have hper' : ∀ m : ℕ, T^[m * k] x = x := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
    rw [hper' N, edist_self, ENNReal.zero_rpow_of_pos hβ, mul_zero]

/-- Borel measurability of `MeasureTheory.recRateLower T β` on a second-countable pseudometric
space for any measurable map `T`. -/
theorem measurable_recRateLower {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {T : X → X} (hT : Measurable T) (β : ℝ) :
    Measurable (recRateLower T β) := by
  have heq : recRateLower T β = fun x ↦
      ⨆ k : ℕ, ⨅ n : {n : ℕ // k ≤ n}, (n.1 : ℝ≥0∞) * edist (T^[n.1] x) x ^ β := by
    ext x
    rw [recRateLower_def, atTop_basis.liminf_eq_iSup_iInf]
    refine iSup_congr fun k ↦ ?_
    simp only [iSup_pos trivial, iInf_subtype', mem_Ici]
  rw [heq]
  refine Measurable.iSup fun _ ↦ Measurable.iInf fun n ↦ ?_
  exact ((Measurable.edist (hT.iterate n.1) measurable_id).pow_const β).const_mul (n.1 : ℝ≥0∞)

/-- Upper $\beta$-dimensional Hausdorff-to-$\mu$ ball density ratio at $x$:
$\limsup_{r \to 0^+} \mu_{\mathrm{H}}^\beta(B(x, r)) / \mu(B(x, r)) \in [0, \infty]$. -/
noncomputable def hausdorffUpperDensityRatio {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (β : ℝ) (x : X) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ μH[β] (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.hausdorffUpperDensityRatio`. -/
theorem hausdorffUpperDensityRatio_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (β : ℝ) (x : X) :
    hausdorffUpperDensityRatio μ β x =
      limsup (fun r : ℝ ↦ μH[β] (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0) := rfl

/-- Antitonicity of `MeasureTheory.hausdorffUpperDensityRatio` in the measure $\mu$. -/
theorem hausdorffUpperDensityRatio_anti_measure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ ν : Measure X} (hμν : μ ≤ ν) (β : ℝ) (x : X) :
    hausdorffUpperDensityRatio ν β x ≤ hausdorffUpperDensityRatio μ β x :=
  limsup_le_limsup (Eventually.of_forall fun r ↦ ENNReal.div_le_div_left (hμν _) _)

/-- Scaling the measure by `c ∈ (0, ∞)` scales `hausdorffUpperDensityRatio` by `c⁻¹`. -/
theorem hausdorffUpperDensityRatio_smul {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) (β : ℝ) (x : X) :
    hausdorffUpperDensityRatio (c • μ) β x = c⁻¹ * hausdorffUpperDensityRatio μ β x := by
  have heq : (fun r : ℝ ↦ μH[β] (Metric.ball x r) / (c • μ) (Metric.ball x r)) =
      fun r : ℝ ↦ c⁻¹ * (μH[β] (Metric.ball x r) / μ (Metric.ball x r)) := by
    ext r
    rw [smul_apply, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hc0) (Or.inl hc)]
    ring
  rw [hausdorffUpperDensityRatio_def, heq, hausdorffUpperDensityRatio_def]
  exact ENNReal.limsup_const_mul_of_ne_top (ENNReal.inv_ne_top.mpr hc0)

end Definitions

/-! ### Non-Return Level Sets and Kac Anti-Collision Bounds -/

section NonReturnLevel

/-- The $(c, k_0, m)$-non-return level set for a self-map $T : X \to X$ at exponent $\beta$:
all points $x \in X$ satisfying $c \le n \cdot \mathrm{edist}(T^n x, x)^\beta$ for $n \ge k_0$ and
$(m + 1)^{-1} \le \mathrm{edist}(T^j x, x)$ for $1 \le j < k_0$. -/
def nonReturnLevel {X : Type*} [EDist X] (T : X → X) (β : ℝ) (c : ℝ≥0) (k₀ m : ℕ) : Set X :=
  {x : X | (∀ n : ℕ, k₀ ≤ n → (c : ℝ≥0∞) ≤ (n : ℝ≥0∞) * edist (T^[n] x) x ^ β) ∧
    (∀ j : ℕ, 1 ≤ j → j < k₀ → (((m : ℝ≥0∞) + 1)⁻¹) ≤ edist (T^[j] x) x)}

/-- Definitional unfolding of `MeasureTheory.nonReturnLevel`. -/
theorem nonReturnLevel_def {X : Type*} [EDist X] (T : X → X) (β : ℝ) (c : ℝ≥0) (k₀ m : ℕ) :
    nonReturnLevel T β c k₀ m =
      {x : X | (∀ n : ℕ, k₀ ≤ n → (c : ℝ≥0∞) ≤ (n : ℝ≥0∞) * edist (T^[n] x) x ^ β) ∧
        (∀ j : ℕ, 1 ≤ j → j < k₀ → (((m : ℝ≥0∞) + 1)⁻¹) ≤ edist (T^[j] x) x)} := rfl

/-- Membership characterization for `MeasureTheory.nonReturnLevel`. -/
@[simp, grind =]
theorem mem_nonReturnLevel_iff {X : Type*} [EDist X] {T : X → X} {β : ℝ} {c : ℝ≥0} {k₀ m : ℕ}
    {x : X} :
    x ∈ nonReturnLevel T β c k₀ m ↔
      (∀ n : ℕ, k₀ ≤ n → (c : ℝ≥0∞) ≤ (n : ℝ≥0∞) * edist (T^[n] x) x ^ β) ∧
      (∀ j : ℕ, 1 ≤ j → j < k₀ → (((m : ℝ≥0∞) + 1)⁻¹) ≤ edist (T^[j] x) x) := Iff.rfl

/-- Monotonicity of `MeasureTheory.nonReturnLevel` in the separation index $m$. -/
theorem nonReturnLevel_mono_m {X : Type*} [EDist X] (T : X → X) (β : ℝ) (c : ℝ≥0) (k₀ : ℕ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    nonReturnLevel T β c k₀ m₁ ⊆ nonReturnLevel T β c k₀ m₂ := fun _ hx ↦
  ⟨hx.1, fun j hj1 hj2 ↦
    (ENNReal.inv_le_inv.mpr (by gcongr)).trans (hx.2 j hj1 hj2)⟩

private lemma nonReturnLevel_eq_iInter {X : Type*} [EDist X] (T : X → X) (β : ℝ) (c : ℝ≥0)
    (k₀ m : ℕ) :
    nonReturnLevel T β c k₀ m =
      (⋂ n : {n : ℕ // k₀ ≤ n},
        (fun x ↦ (n.1 : ℝ≥0∞) * edist (T^[n.1] x) x ^ β) ⁻¹' Set.Ici (c : ℝ≥0∞)) ∩
      (⋂ j : {j : ℕ // 1 ≤ j ∧ j < k₀},
        (fun x ↦ edist (T^[j.1] x) x) ⁻¹' Set.Ici (((m : ℝ≥0∞) + 1)⁻¹)) := by
  ext x; simp [mem_nonReturnLevel_iff]

/-- Borel measurability of `MeasureTheory.nonReturnLevel` for any measurable map `T` on a
second-countable space. -/
theorem measurableSet_nonReturnLevel {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {T : X → X} (hT : Measurable T) (β : ℝ)
    (c : ℝ≥0) (k₀ m : ℕ) : MeasurableSet (nonReturnLevel T β c k₀ m) := by
  rw [nonReturnLevel_eq_iInter]
  refine MeasurableSet.inter (MeasurableSet.iInter fun n ↦ ?_) (MeasurableSet.iInter fun j ↦ ?_)
  · exact measurableSet_Ici.preimage
      (((Measurable.edist (hT.iterate n.1) measurable_id).pow_const β).const_mul (n.1 : ℝ≥0∞))
  · exact measurableSet_Ici.preimage (Measurable.edist (hT.iterate j.1) measurable_id)

/-- Closedness of `MeasureTheory.nonReturnLevel` for any continuous map `T`, without assuming
second-countability. -/
theorem isClosed_nonReturnLevel_of_continuous {X : Type*} [PseudoEMetricSpace X] {T : X → X}
    (hT : Continuous T) (β : ℝ) (c : ℝ≥0) (k₀ m : ℕ) :
    IsClosed (nonReturnLevel T β c k₀ m) := by
  rw [nonReturnLevel_eq_iInter]
  refine IsClosed.inter (isClosed_iInter fun n ↦ ?_) (isClosed_iInter fun j ↦ ?_)
  · have hcont : Continuous (fun x ↦ (n.1 : ℝ≥0∞) * edist (T^[n.1] x) x ^ β) :=
      (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top n.1)).comp
        (ENNReal.continuous_rpow_const.comp ((hT.iterate n.1).edist continuous_id))
    exact isClosed_Ici.preimage hcont
  · exact isClosed_Ici.preimage ((hT.iterate j.1).edist continuous_id)

/-- Borel measurability of `MeasureTheory.nonReturnLevel` for any continuous map `T`, without
assuming second-countability. -/
theorem measurableSet_nonReturnLevel_of_continuous {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {T : X → X} (hT : Continuous T) (β : ℝ)
    (c : ℝ≥0) (k₀ m : ℕ) : MeasurableSet (nonReturnLevel T β c k₀ m) :=
  (isClosed_nonReturnLevel_of_continuous hT β c k₀ m).measurableSet

/-- Compactness of `K ∩ nonReturnLevel T β c k₀ m` for a compact forward-invariant set `K` on
which `T` is continuous, without ambient second-countability or global continuity. -/
theorem isCompact_inter_nonReturnLevel {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {T : X → X} (hTcont : ContinuousOn T K) (hTinv : MapsTo T K K) (β : ℝ)
    (c : ℝ≥0) (k₀ m : ℕ) : IsCompact (K ∩ nonReturnLevel T β c k₀ m) := by
  have hTn : ∀ n : ℕ, ContinuousOn T^[n] K := fun n ↦ by
    induction n with
    | zero => exact continuousOn_id
    | succ n ih => rw [Function.iterate_succ']; exact hTcont.comp ih (hTinv.iterate n)
  have hsub_closed : IsClosed {x : K | x.1 ∈ nonReturnLevel T β c k₀ m} := by
    have heq : {x : K | x.1 ∈ nonReturnLevel T β c k₀ m} =
        (⋂ n : {n : ℕ // k₀ ≤ n},
          (fun x : K ↦ (n.1 : ℝ≥0∞) * edist (T^[n.1] x.1) x.1 ^ β) ⁻¹' Set.Ici (c : ℝ≥0∞)) ∩
        (⋂ j : {j : ℕ // 1 ≤ j ∧ j < k₀},
          (fun x : K ↦ edist (T^[j.1] x.1) x.1) ⁻¹' Set.Ici (((m : ℝ≥0∞) + 1)⁻¹)) := by
      ext x; simp [mem_nonReturnLevel_iff]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun n ↦ ?_) (isClosed_iInter fun j ↦ ?_)
    · have hcont : Continuous fun x : K ↦ (n.1 : ℝ≥0∞) * edist (T^[n.1] x.1) x.1 ^ β :=
        (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top n.1)).comp
          (ENNReal.continuous_rpow_const.comp
            ((continuousOn_iff_continuous_domRestrict.mp (hTn n.1)).edist continuous_subtype_val))
      exact isClosed_Ici.preimage hcont
    · exact isClosed_Ici.preimage
        ((continuousOn_iff_continuous_domRestrict.mp (hTn j.1)).edist continuous_subtype_val)
  have hcomp_K : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have himg : Subtype.val '' {x : K | x.1 ∈ nonReturnLevel T β c k₀ m} =
      K ∩ nonReturnLevel T β c k₀ m := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      mem_inter_iff, mem_nonReturnLevel_iff]
    tauto
  rw [← himg]
  exact hsub_closed.isCompact.image continuous_subtype_val

/-- **Kac anti-collision bound on a small measurable set**: if `S ⊆ nonReturnLevel T β c k₀ m` is
null-measurable and `U` is a measurable set with `ediam U < ((m : ℝ≥0∞) + 1)⁻¹`, then
`c * μ (S ∩ U) ≤ μ Set.univ * ediam U ^ β`. -/
theorem mul_measure_inter_nonReturnLevel_inter_le_of_ediam_lt {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) {c : ℝ≥0} (hc : 0 < c)
    (k₀ m : ℕ) {S U : Set X} (hS_meas : NullMeasurableSet S μ)
    (hS_sub : S ⊆ nonReturnLevel T β c k₀ m) (hU_meas : MeasurableSet U)
    (hU_diam : Metric.ediam U < ((m : ℝ≥0∞) + 1)⁻¹) :
    (c : ℝ≥0∞) * μ (S ∩ U) ≤ μ Set.univ * Metric.ediam U ^ β := by
  classical
  set B : Set X := S ∩ U
  have hB_meas : NullMeasurableSet B μ := hS_meas.inter hU_meas.nullMeasurableSet
  have hreturn : ∀ y ∈ B, ∀ j : ℕ, 1 ≤ j → T^[j] y ∈ B →
      (c : ℝ≥0∞) ≤ (j : ℝ≥0∞) * Metric.ediam U ^ β := by
    intro y hy j hj1 hyj
    have hyS : y ∈ nonReturnLevel T β c k₀ m := hS_sub hy.1
    have hdiam_le : edist (T^[j] y) y ≤ Metric.ediam U :=
      Metric.edist_le_ediam_of_mem hyj.2 hy.2
    have hjk₀ : k₀ ≤ j := by
      by_contra hlt
      push Not at hlt
      have hbad : (((m : ℝ≥0∞) + 1)⁻¹) ≤ Metric.ediam U := (hyS.2 j hj1 hlt).trans hdiam_le
      exact (lt_irrefl _ (hbad.trans_lt hU_diam)).elim
    exact (hyS.1 j hjk₀).trans (mul_le_mul_of_nonneg_left
      (ENNReal.rpow_le_rpow hdiam_le hβ.le) zero_le)
  have hvol_le : ∀ N : ℕ, (∀ j : ℕ, 1 ≤ j → j < N →
      (j : ℝ≥0∞) * Metric.ediam U ^ β < (c : ℝ≥0∞)) → (N : ℝ≥0∞) * μ B ≤ μ Set.univ := by
    intro N hN
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hy, j, hj, hyj⟩ :=
      hT.exists_mem_iterate_mem_of_measure_univ_lt_mul_measure hB_meas hlt
    have hle := hreturn y hy j hj.1 hyj
    exact (hle.trans_lt (hN j hj.1 hj.2)).false
  set u : ℝ≥0∞ := Metric.ediam U ^ β
  rcases eq_or_ne u 0 with hu0 | hu0
  · have hB0 : μ B = 0 := by
      by_contra hBne
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hBne (measure_ne_top μ Set.univ)
      have hle := hvol_le N fun j _ _ ↦ by
        rw [hu0, mul_zero]; exact ENNReal.coe_pos.mpr hc
      exact (lt_irrefl _ (hle.trans_lt hN)).elim
    rw [hB0, mul_zero]; exact bot_le
  · have hex : ∃ N : ℕ, (c : ℝ≥0∞) ≤ (N : ℝ≥0∞) * u := by
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hu0 ENNReal.coe_ne_top
      exact ⟨N, hN.le⟩
    let N : ℕ := Nat.find hex
    have hN_spec : (c : ℝ≥0∞) ≤ (N : ℝ≥0∞) * u := Nat.find_spec hex
    have hN_vol : (N : ℝ≥0∞) * μ B ≤ μ Set.univ := hvol_le N fun j _ hjN ↦ by
      have hmin := Nat.find_min hex hjN
      push Not at hmin
      exact hmin
    calc (c : ℝ≥0∞) * μ B
        ≤ ((N : ℝ≥0∞) * u) * μ B := by gcongr
      _ = u * ((N : ℝ≥0∞) * μ B) := by ring
      _ ≤ u * μ Set.univ := by gcongr
      _ = μ Set.univ * u := mul_comm _ _

/-- **Hausdorff cover bound on a non-return level**: for any null-measurable set
`S ⊆ nonReturnLevel T β c k₀ m` and any (not necessarily measurable) set `A : Set X`,
`c * μ (S ∩ A) ≤ μ Set.univ * μH[β] A`. -/
theorem mul_measure_inter_nonReturnLevel_inter_le_hausdorffMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) {c : ℝ≥0} (hc : 0 < c)
    (k₀ m : ℕ) {S : Set X} (hS_meas : NullMeasurableSet S μ)
    (hS_sub : S ⊆ nonReturnLevel T β c k₀ m) (A : Set X) :
    (c : ℝ≥0∞) * μ (S ∩ A) ≤ μ Set.univ * μH[β] A := by
  rcases eq_or_ne (μ Set.univ) 0 with hμ0 | hμ0
  · have hSA0 : μ (S ∩ A) = 0 := le_antisymm ((measure_mono (subset_univ _)).trans_eq hμ0) bot_le
    rw [hSA0, mul_zero]; exact bot_le
  set r₀ : ℝ≥0∞ := ((m : ℝ≥0∞) + 1)⁻¹ / 2
  have hm_pos : (0 : ℝ≥0∞) < ((m : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.mpr (by simp)
  have hm_ne_top : ((m : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  have hr₀_pos : 0 < r₀ := ENNReal.half_pos hm_pos.ne'
  have hr₀_lt : r₀ < ((m : ℝ≥0∞) + 1)⁻¹ := ENNReal.half_lt_self hm_pos.ne' hm_ne_top
  have hcover : ∀ (t : ℕ → Set X), A ⊆ ⋃ n, t n → (∀ n, Metric.ediam (t n) ≤ r₀) →
      (c : ℝ≥0∞) * μ (S ∩ A) ≤
        μ Set.univ * ∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ β := by
    intro t htA htdiam
    have hsub : S ∩ A ⊆ ⋃ n : ℕ, S ∩ closure (t n) := fun x ⟨hxS, hxA⟩ ↦ by
      obtain ⟨n, htn⟩ := mem_iUnion.1 (htA hxA)
      exact mem_iUnion.2 ⟨n, hxS, subset_closure htn⟩
    have hterm : ∀ n : ℕ, (c : ℝ≥0∞) * μ (S ∩ closure (t n)) ≤
        μ Set.univ * ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ β := by
      intro n
      rcases (t n).eq_empty_or_nonempty with hte | htn
      · simp [hte]
      · simp only [htn, ciSup_pos]
        have hdiam_cl : Metric.ediam (closure (t n)) < ((m : ℝ≥0∞) + 1)⁻¹ := by
          rw [Metric.ediam_closure]
          exact (htdiam n).trans_lt hr₀_lt
        have hbound := mul_measure_inter_nonReturnLevel_inter_le_of_ediam_lt hT hβ hc k₀ m
          hS_meas hS_sub isClosed_closure.measurableSet hdiam_cl
        rwa [Metric.ediam_closure] at hbound
    calc (c : ℝ≥0∞) * μ (S ∩ A)
        ≤ (c : ℝ≥0∞) * μ (⋃ n : ℕ, S ∩ closure (t n)) :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le
      _ ≤ (c : ℝ≥0∞) * ∑' n : ℕ, μ (S ∩ closure (t n)) :=
          mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le
      _ = ∑' n : ℕ, (c : ℝ≥0∞) * μ (S ∩ closure (t n)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' n : ℕ, μ Set.univ * ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ β :=
          tsum_le_tsum hterm
      _ = μ Set.univ * ∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ β :=
          ENNReal.tsum_mul_left
  have hinf : (c : ℝ≥0∞) * μ (S ∩ A) ≤
      μ Set.univ * ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r₀),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ β := by
    rw [ENNReal.mul_iInf_of_ne hμ0 (measure_ne_top μ Set.univ)]
    refine le_iInf fun t ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hμ0 (measure_ne_top μ Set.univ)]
    refine le_iInf fun htA ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hμ0 (measure_ne_top μ Set.univ)]
    exact le_iInf fun htdiam ↦ hcover t htA htdiam
  refine hinf.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  rw [Measure.hausdorffMeasure_apply]
  exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n)
    (_ : ∀ n, Metric.ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ β)
    r₀ hr₀_pos

end NonReturnLevel

/-! ### Global Hausdorff Measure Lower Bounds from Recurrence Rates -/

section GlobalBounds

private lemma ennreal_mul_le_of_forall_nnreal_pos_lt {c a b : ℝ≥0∞}
    (h : ∀ c' : ℝ≥0, 0 < c' → (c' : ℝ≥0∞) < c → (c' : ℝ≥0∞) * a ≤ b) :
    c * a ≤ b := by
  by_contra! hlt
  have hc0 : 0 < c := pos_iff_ne_zero.2 fun hc ↦ by simp [hc] at hlt
  have ha0 : a ≠ 0 := fun ha ↦ by simp [ha] at hlt
  rcases eq_or_ne a ⊤ with rfl | hatop
  · obtain ⟨c', hc'0, hc'c⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc0
    have hpos : 0 < c' := ENNReal.coe_pos.mp hc'0
    have hle := h c' hpos hc'c
    rw [ENNReal.mul_top (ENNReal.coe_pos.mpr hpos).ne'] at hle
    rw [ENNReal.mul_top hc0.ne'] at hlt
    exact (hlt.trans_le hle).false
  · have hdiv : b / a < c := (ENNReal.div_lt_iff (Or.inl ha0) (Or.inl hatop)).mpr hlt
    obtain ⟨c', hc'l, hc'r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdiv
    have hpos : 0 < c' := ENNReal.coe_pos.mp (zero_le.trans_lt hc'l)
    have hle := h c' hpos hc'r
    have hlt' : b < (c' : ℝ≥0∞) * a :=
      (ENNReal.div_lt_iff (Or.inl ha0) (Or.inl hatop)).mp hc'l
    exact (hlt'.trans_le hle).false

private lemma subset_iUnion_nonReturnLevel_of_lt_recRateLower {X : Type*} [PseudoEMetricSpace X]
    {T : X → X} {β : ℝ} (hβ : 0 < β) {c' : ℝ≥0} {x : X}
    (hx : (c' : ℝ≥0∞) < recRateLower T β x) :
    ∃ k₀ : ℕ, (∀ n : ℕ, k₀ ≤ n → (c' : ℝ≥0∞) ≤ (n : ℝ≥0∞) * edist (T^[n] x) x ^ β) ∧
      (∀ j : ℕ, 1 ≤ j → T^[j] x ≠ x) := by
  have hnonper : ∀ j : ℕ, 1 ≤ j → T^[j] x ≠ x := fun j hj hper ↦ by
    have h0 := recRateLower_eq_zero_of_isPeriodicPt hβ hj hper
    rw [h0] at hx
    exact not_lt_zero hx
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hx)
  exact ⟨k₀, fun n hn ↦ (hk₀ n hn).le, hnonper⟩

private lemma exists_m_mem_nonReturnLevel_of_nonper {X : Type*} [EMetricSpace X]
    {T : X → X} {β : ℝ} {c' : ℝ≥0} {k₀ : ℕ} {x : X}
    (h1 : ∀ n : ℕ, k₀ ≤ n → (c' : ℝ≥0∞) ≤ (n : ℝ≥0∞) * edist (T^[n] x) x ^ β)
    (h2 : ∀ j : ℕ, 1 ≤ j → T^[j] x ≠ x) :
    ∃ m : ℕ, x ∈ nonReturnLevel T β c' k₀ m := by
  have hpos : ∀ j ∈ Finset.Ico 1 k₀, 0 < edist (T^[j] x) x := fun j hj ↦
    edist_pos.mpr (h2 j (Finset.mem_Ico.1 hj).1)
  have hex_m : ∀ j ∈ Finset.Ico 1 k₀, ∃ m : ℕ, (((m : ℝ≥0∞) + 1)⁻¹) ≤ edist (T^[j] x) x := by
    intro j hj
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (hpos j hj).ne'
    exact ⟨m, (ENNReal.inv_le_inv.mpr le_self_add).trans hm.le⟩
  choose g hg using hex_m
  let m : ℕ := (Finset.Ico 1 k₀).attach.sup fun j ↦ g j.1 j.2
  refine ⟨m, h1, fun j hj1 hj2 ↦ ?_⟩
  have hjmem : j ∈ Finset.Ico 1 k₀ := Finset.mem_Ico.2 ⟨hj1, hj2⟩
  have hgm : g j hjmem ≤ m :=
    Finset.le_sup (f := fun p : {j // j ∈ Finset.Ico 1 k₀} ↦ g p.1 p.2)
      (Finset.mem_attach _ ⟨j, hjmem⟩)
  exact (ENNReal.inv_le_inv.mpr (by gcongr)).trans (hg j hjmem)

private lemma mul_measure_inter_le_of_exhaustive_nonReturnLevel {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) {c : ℝ≥0∞} {E A : Set X}
    (hE : ∀ x ∈ E, c ≤ recRateLower T β x)
    (hmeas : ∀ (c' : ℝ≥0) (k₀ m : ℕ), 0 < c' → (c' : ℝ≥0∞) < c →
      ∃ S : Set X, NullMeasurableSet S μ ∧ S ⊆ nonReturnLevel T β c' k₀ m ∧
        E ∩ nonReturnLevel T β c' k₀ m ⊆ S) :
    c * μ (E ∩ A) ≤ μ Set.univ * μH[β] A := by
  refine ennreal_mul_le_of_forall_nnreal_pos_lt fun c' hc'0 hc'c ↦ ?_
  let U : ℕ → Set X := fun k₀ ↦
    {x ∈ E | (∀ n : ℕ, k₀ ≤ n → (c' : ℝ≥0∞) ≤ (n : ℝ≥0∞) * edist (T^[n] x) x ^ β) ∧
      (∀ j : ℕ, 1 ≤ j → T^[j] x ≠ x)}
  have hU_mono : Monotone fun k₀ ↦ U k₀ ∩ A := fun k₁ k₂ hk x ⟨⟨hxE, h1, h2⟩, hxA⟩ ↦
    ⟨⟨hxE, fun n hn ↦ h1 n (hk.trans hn), h2⟩, hxA⟩
  have hE_sub : E ⊆ ⋃ k₀ : ℕ, U k₀ := fun x hxE ↦ by
    obtain ⟨k₀, h1, h2⟩ :=
      subset_iUnion_nonReturnLevel_of_lt_recRateLower hβ (hc'c.trans_le (hE x hxE))
    exact mem_iUnion.2 ⟨k₀, hxE, h1, h2⟩
  have hU_bound : ∀ k₀ : ℕ, (c' : ℝ≥0∞) * μ (U k₀ ∩ A) ≤ μ Set.univ * μH[β] A := by
    intro k₀
    let Sfun : ℕ → Set X := fun m ↦ (hmeas c' k₀ m hc'0 hc'c).choose
    have hSfun_meas : ∀ m, NullMeasurableSet (Sfun m) μ := fun m ↦
      (hmeas c' k₀ m hc'0 hc'c).choose_spec.1
    have hSfun_sub : ∀ m, Sfun m ⊆ nonReturnLevel T β c' k₀ m := fun m ↦
      (hmeas c' k₀ m hc'0 hc'c).choose_spec.2.1
    have hSfun_sup : ∀ m, E ∩ nonReturnLevel T β c' k₀ m ⊆ Sfun m := fun m ↦
      (hmeas c' k₀ m hc'0 hc'c).choose_spec.2.2
    let Tfun : ℕ → Set X := fun m ↦ E ∩ nonReturnLevel T β c' k₀ m ∩ A
    have hT_mono : Monotone Tfun := fun m₁ m₂ hm ↦
      inter_subset_inter_left A (inter_subset_inter_right E (nonReturnLevel_mono_m T β c' k₀ hm))
    have hU_sub_T : U k₀ ∩ A ⊆ ⋃ m : ℕ, Tfun m := fun x ⟨⟨hxE, h1, h2⟩, hxA⟩ ↦ by
      obtain ⟨m, hm⟩ := exists_m_mem_nonReturnLevel_of_nonper h1 h2
      exact mem_iUnion.2 ⟨m, ⟨hxE, hm⟩, hxA⟩
    have hT_bound : ∀ m : ℕ, (c' : ℝ≥0∞) * μ (Tfun m) ≤ μ Set.univ * μH[β] A := fun m ↦ by
      have hsub : Tfun m ⊆ Sfun m ∩ A := inter_subset_inter_left A (hSfun_sup m)
      exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
        (mul_measure_inter_nonReturnLevel_inter_le_hausdorffMeasure hT hβ hc'0 k₀ m
          (hSfun_meas m) (hSfun_sub m) A)
    calc (c' : ℝ≥0∞) * μ (U k₀ ∩ A)
        ≤ (c' : ℝ≥0∞) * μ (⋃ m : ℕ, Tfun m) :=
          mul_le_mul_of_nonneg_left (measure_mono hU_sub_T) zero_le
      _ = (c' : ℝ≥0∞) * ⨆ m : ℕ, μ (Tfun m) := by rw [hT_mono.measure_iUnion]
      _ = ⨆ m : ℕ, (c' : ℝ≥0∞) * μ (Tfun m) := ENNReal.mul_iSup _ _
      _ ≤ μ Set.univ * μH[β] A := iSup_le hT_bound
  calc (c' : ℝ≥0∞) * μ (E ∩ A)
      ≤ (c' : ℝ≥0∞) * μ (⋃ k₀ : ℕ, U k₀ ∩ A) := by
        refine mul_le_mul_of_nonneg_left (measure_mono fun x ⟨hxE, hxA⟩ ↦ ?_) zero_le
        obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 (hE_sub hxE)
        exact mem_iUnion.2 ⟨k₀, hk₀, hxA⟩
    _ = (c' : ℝ≥0∞) * ⨆ k₀ : ℕ, μ (U k₀ ∩ A) := by rw [hU_mono.measure_iUnion]
    _ = ⨆ k₀ : ℕ, (c' : ℝ≥0∞) * μ (U k₀ ∩ A) := ENNReal.mul_iSup _ _
    _ ≤ μ Set.univ * μH[β] A := iSup_le hU_bound

/-- **Unconditional global Hausdorff measure lower bound from quantitative recurrence** (general
measurable dynamics on a second-countable metric space, zero continuity or Besicovitch
assumptions): if `T` preserves a finite Borel measure `μ`, `0 < β`, and `c ≤ recRateLower T β x`
for all `x ∈ E`, then `c * μ (E ∩ A) ≤ μ Set.univ * μH[β] A` for every `A : Set X`. -/
theorem mul_measure_le_measure_univ_mul_hausdorffMeasure_of_forall_le_recRateLower {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {β : ℝ}
    (hβ : 0 < β) {c : ℝ≥0∞} {E A : Set X} (hE : ∀ x ∈ E, c ≤ recRateLower T β x) :
    c * μ (E ∩ A) ≤ μ Set.univ * μH[β] A :=
  mul_measure_inter_le_of_exhaustive_nonReturnLevel hT hβ hE fun c' k₀ m _ _ ↦
    ⟨nonReturnLevel T β c' k₀ m,
      (measurableSet_nonReturnLevel hT.measurable β c' k₀ m).nullMeasurableSet,
      Subset.rfl, inter_subset_right⟩

/-- **Global Hausdorff measure lower bound for continuous measure-preserving maps** on an arbitrary
metric space (no second-countability assumption). -/
theorem mul_measure_le_measure_univ_mul_hausdorffMeasure_of_continuous_of_forall_le_recRateLower
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) (hTcont : Continuous T)
    {β : ℝ} (hβ : 0 < β) {c : ℝ≥0∞} {E A : Set X} (hE : ∀ x ∈ E, c ≤ recRateLower T β x) :
    c * μ (E ∩ A) ≤ μ Set.univ * μH[β] A :=
  mul_measure_inter_le_of_exhaustive_nonReturnLevel hT hβ hE fun c' k₀ m _ _ ↦
    ⟨nonReturnLevel T β c' k₀ m,
      (measurableSet_nonReturnLevel_of_continuous hTcont β c' k₀ m).nullMeasurableSet,
      Subset.rfl, inter_subset_right⟩

/-- **Probability-measure Hausdorff lower bound (`Set.univ`)**: if `T` preserves a Borel
probability measure `μ` on a second-countable metric space and `c ≤ recRateLower T β x`
`μ`-almost everywhere (`0 < β`), then `c ≤ μH[β] Set.univ`. -/
theorem le_hausdorffMeasure_of_ae_le_recRateLower {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) {c : ℝ≥0∞}
    (hrec : ∀ᵐ x ∂μ, c ≤ recRateLower T β x) : c ≤ μH[β] (Set.univ : Set X) := by
  let E : Set X := {x : X | c ≤ recRateLower T β x}
  have hEm : MeasurableSet E :=
    measurableSet_Ici.preimage (measurable_recRateLower hT.measurable β)
  have hEc : μ Eᶜ = 0 := ae_iff.mp hrec
  have hE1 : μ (E ∩ Set.univ) = 1 := by
    rw [inter_univ]
    have hsum := measure_add_measure_compl hEm (μ := μ)
    rwa [hEc, add_zero, measure_univ] at hsum
  have hbound := mul_measure_le_measure_univ_mul_hausdorffMeasure_of_forall_le_recRateLower hT hβ
    (E := E) (A := Set.univ) fun _ hx ↦ hx
  simpa only [hE1, measure_univ, mul_one, one_mul] using hbound

/-- **Probability-measure Hausdorff lower bound on a full-measure set**: if `μ s = 1` and
`c ≤ recRateLower T β x` for `μ`-a.e. `x ∈ s`, then `c ≤ μH[β] s`. -/
theorem le_hausdorffMeasure_of_measure_eq_one_of_ae_le_recRateLower {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β)
    {c : ℝ≥0∞} {s : Set X} (hs : μ s = 1) (hrec : ∀ᵐ x ∂μ, x ∈ s → c ≤ recRateLower T β x) :
    c ≤ μH[β] s := by
  let E : Set X := {x : X | c ≤ recRateLower T β x}
  have hcompl : μ (s \ E) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hrec] with x hx ⟨hxs, hxE⟩
    exact hxE (hx hxs)
  have hE_inter : μ (E ∩ s) = 1 := by
    refine le_antisymm ((measure_mono inter_subset_right).trans_eq hs) ?_
    have hsub : s ⊆ (E ∩ s) ∪ (s \ E) := fun x hx ↦ by
      by_cases hxE : x ∈ E
      · exact Or.inl ⟨hxE, hx⟩
      · exact Or.inr ⟨hx, hxE⟩
    calc (1 : ℝ≥0∞) = μ s := hs.symm
      _ ≤ μ ((E ∩ s) ∪ (s \ E)) := measure_mono hsub
      _ ≤ μ (E ∩ s) + μ (s \ E) := measure_union_le _ _
      _ = μ (E ∩ s) := by rw [hcompl, add_zero]
  have hbound := mul_measure_le_measure_univ_mul_hausdorffMeasure_of_forall_le_recRateLower hT hβ
    (E := E) (A := s) fun _ hx ↦ hx
  simpa only [hE_inter, measure_univ, mul_one, one_mul] using hbound

/-- **Poincaré non-atomicity criterion**: if `T` preserves a finite measure `μ` and `x` is not a
periodic point of `T` (`∀ n ≥ 1, T^[n] x ≠ x`), then `μ {x} = 0`. -/
theorem measure_singleton_eq_zero_of_no_periodicPt {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {x : X} (hx : ∀ n : ℕ, 1 ≤ n → T^[n] x ≠ x) :
    μ {x} = 0 := by
  by_contra h0
  obtain ⟨y, hy, m, hm0, hmy⟩ :=
    hT.exists_mem_iterate_mem (measurableSet_singleton x).nullMeasurableSet h0
  rw [mem_singleton_iff] at hy hmy
  subst hy
  exact hx m (Nat.pos_of_ne_zero hm0) hmy

/-- Any countable set containing no periodic points of a finite-measure-preserving map `T` has
`μ`-measure zero. -/
theorem measure_eq_zero_of_countable_of_no_periodicPt {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {C : Set X} (hC : C.Countable)
    (hper : ∀ x ∈ C, ∀ n : ℕ, 1 ≤ n → T^[n] x ≠ x) : μ C = 0 :=
  (measure_biUnion_null_iff hC).2
      (fun x hx ↦ measure_singleton_eq_zero_of_no_periodicPt hT (hper x hx))
    |> fun h ↦ by simpa only [biUnion_of_singleton] using h

private lemma measure_eq_one_of_regular_support_subset {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.Regular] {K : Set X} (hK : IsClosed K) (hsupp : μ.support ⊆ K) : μ K = 1 := by
  have hKc : μ Kᶜ = 0 := le_antisymm
    ((measure_mono (compl_subset_compl.2 hsupp)).trans_eq Measure.measure_compl_support_of_regular)
    bot_le
  have hsum := measure_add_measure_compl (μ := μ) hK.measurableSet
  rwa [hKc, add_zero, measure_univ] at hsum

/-- **Krylov--Bogolyubov Hausdorff measure lower bound** on a compact forward-invariant set `K`
(works in any metric space without ambient second-countability): if `K` is compact and nonempty,
`T` is continuous on `K`, `MapsTo T K K`, `Measurable T`, `0 < β`, and
`∀ x ∈ K, c ≤ recRateLower T β x`, then `c ≤ μH[β] K`. -/
theorem le_hausdorffMeasure_of_isCompact_mapsTo_of_forall_le_recRateLower {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K)
    (hK_ne : K.Nonempty) {T : X → X} (hTcont : ContinuousOn T K) (hTinv : MapsTo T K K)
    (hTmeas : Measurable T) {β : ℝ} (hβ : 0 < β) {c : ℝ≥0∞}
    (hrec : ∀ x ∈ K, c ≤ recRateLower T β x) : c ≤ μH[β] K := by
  obtain ⟨μ, hT, _, _, hsupp⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
      hK hK_ne hTcont hTinv hTmeas
  have hK1 : μ K = 1 := measure_eq_one_of_regular_support_subset hK.isClosed hsupp
  have hbound := mul_measure_inter_le_of_exhaustive_nonReturnLevel (A := K) hT hβ hrec
    fun c' k₀ m _ _ ↦ ⟨K ∩ nonReturnLevel T β c' k₀ m,
      (isCompact_inter_nonReturnLevel hK hTcont hTinv β c' k₀ m).isClosed.measurableSet
        |>.nullMeasurableSet,
      inter_subset_right, Subset.rfl⟩
  simpa only [inter_self, hK1, measure_univ, mul_one, one_mul] using hbound

/-- **Krylov--Bogolyubov Hausdorff measure lower bound allowing countable exceptions**: if `K` is
compact and nonempty, `T` is continuous on `K`, `MapsTo T K K`, `Measurable T`, `0 < β`, `C` is
countable with no periodic points of `T` in `C ∩ K`, and `c ≤ recRateLower T β x` on `K \ C`, then
`c ≤ μH[β] K`. -/
theorem le_hausdorffMeasure_of_isCompact_mapsTo_of_countable_diff {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {T : X → X} (hTcont : ContinuousOn T K) (hTinv : MapsTo T K K) (hTmeas : Measurable T)
    {β : ℝ} (hβ : 0 < β) {c : ℝ≥0∞} {C : Set X} (hC : C.Countable)
    (hper : ∀ x ∈ C ∩ K, ∀ n : ℕ, 1 ≤ n → T^[n] x ≠ x)
    (hrec : ∀ x ∈ K \ C, c ≤ recRateLower T β x) : c ≤ μH[β] K := by
  obtain ⟨μ, hT, _, _, hsupp⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
      hK hK_ne hTcont hTinv hTmeas
  have hK1 : μ K = 1 := measure_eq_one_of_regular_support_subset hK.isClosed hsupp
  have hCK0 : μ (C ∩ K) = 0 :=
    measure_eq_zero_of_countable_of_no_periodicPt hT (hC.mono inter_subset_left) hper
  have hKC1 : μ (K \ C) = 1 := by
    refine le_antisymm ((measure_mono sdiff_subset).trans_eq hK1) ?_
    calc (1 : ℝ≥0∞) = μ K := hK1.symm
      _ ≤ μ ((K \ C) ∪ (C ∩ K)) := measure_mono fun x hx ↦ by
          by_cases hxC : x ∈ C
          · exact Or.inr ⟨hxC, hx⟩
          · exact Or.inl ⟨hx, hxC⟩
      _ ≤ μ (K \ C) + μ (C ∩ K) := measure_union_le _ _
      _ = μ (K \ C) := by rw [hCK0, add_zero]
  have hbound := mul_measure_inter_le_of_exhaustive_nonReturnLevel (A := K) hT hβ hrec
    fun c' k₀ m _ _ ↦ ⟨K ∩ nonReturnLevel T β c' k₀ m,
      (isCompact_inter_nonReturnLevel hK hTcont hTinv β c' k₀ m).isClosed.measurableSet
        |>.nullMeasurableSet,
      inter_subset_right, inter_subset_inter_left _ sdiff_subset⟩
  simpa only [inter_eq_left.2 sdiff_subset, hKC1, measure_univ, mul_one, one_mul] using hbound

end GlobalBounds

/-! ### Besicovitch Covering on `AddCircle p` and Pointwise Density Inequality -/

section PointwiseDensity

private lemma isometry_addCircle_zero : Isometry ((↑) : ℝ → AddCircle (0 : ℝ)) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq_of_zero, Real.dist_eq]

private lemma addCircle_equivIco_half_abs_eq_norm {p : ℝ} [hp : Fact (0 < p)] {u : AddCircle p}
    (hu : ‖u‖ < p / 2) :
    |(AddCircle.equivIco p (-(p / 2)) u : ℝ)| = ‖u‖ ∧
      ((AddCircle.equivIco p (-(p / 2)) u : ℝ) : AddCircle p) = u := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  let s : ℝ := t - round (p⁻¹ * t) * p
  have hs_coe : (s : AddCircle p) = (t : AddCircle p) := by
    dsimp only [s]
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  have hs_abs : |s| = ‖(t : AddCircle p)‖ := (AddCircle.norm_eq p).symm
  have hs_mem : s ∈ Set.Ico (-(p / 2)) (-(p / 2) + p) := by
    have hlt : |s| < p / 2 := hs_abs ▸ hu
    rw [abs_lt] at hlt
    exact ⟨hlt.1.le, by linarith [hlt.2]⟩
  have heq : (AddCircle.equivIco p (-(p / 2)) (t : AddCircle p) : ℝ) = s := by
    rw [← hs_coe, AddCircle.equivIco_coe_eq hs_mem]
  exact ⟨heq ▸ hs_abs, heq ▸ hs_coe⟩

private lemma addCircle_local_isometry {p : ℝ} [hp : Fact (0 < p)] {x₀ u v : AddCircle p}
    (hu : dist u x₀ < p / 5) (hv : dist v x₀ < p / 5) :
    dist ((AddCircle.equivIco p (-(p / 2)) (u - x₀) : ℝ))
        ((AddCircle.equivIco p (-(p / 2)) (v - x₀) : ℝ)) = dist u v := by
  have hu' : ‖u - x₀‖ < p / 2 := by rw [← dist_eq_norm]; linarith [hp.out]
  have hv' : ‖v - x₀‖ < p / 2 := by rw [← dist_eq_norm]; linarith [hp.out]
  obtain ⟨hu_abs, hu_coe⟩ := addCircle_equivIco_half_abs_eq_norm hu'
  obtain ⟨hv_abs, hv_coe⟩ := addCircle_equivIco_half_abs_eq_norm hv'
  set x : ℝ := (AddCircle.equivIco p (-(p / 2)) (u - x₀) : ℝ)
  set y : ℝ := (AddCircle.equivIco p (-(p / 2)) (v - x₀) : ℝ)
  have hxy_lt : |x - y| < p / 2 := by
    calc |x - y| ≤ |x| + |y| := abs_sub x y
      _ = dist u x₀ + dist v x₀ := by rw [hu_abs, hv_abs, dist_eq_norm, dist_eq_norm]
      _ < p / 5 + p / 5 := add_lt_add hu hv
      _ < p / 2 := by linarith [hp.out]
  have hxy_abs : |x - y| ≤ |p| / 2 := by rw [abs_of_pos hp.out]; exact hxy_lt.le
  have hcoe : ((x - y : ℝ) : AddCircle p) = u - v := by
    rw [AddCircle.coe_sub, hu_coe, hv_coe]; abel
  rw [Real.dist_eq, ← (AddCircle.norm_coe_eq_abs_iff p hp.out.ne').mpr hxy_abs, hcoe, dist_eq_norm]

private lemma card_separated_addCircle_le {p : ℝ} [hp : Fact (0 < p)] {m : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (c : Fin m → AddCircle p)
    (hc : Pairwise fun i j ↦ p / (k : ℝ) ≤ dist (c i) (c j)) : m ≤ k := by
  classical
  let t : Fin m → ℝ := fun i ↦ (AddCircle.equivIco p 0 (c i) : ℝ)
  have ht_mem : ∀ i, t i ∈ Set.Ico 0 p := fun i ↦ by
    simpa only [zero_add] using (AddCircle.equivIco p 0 (c i)).2
  let b : Fin m → Fin k := fun i ↦
    ⟨Nat.floor ((k : ℝ) * t i / p), by
      have hnonneg : 0 ≤ (k : ℝ) * t i / p := by
        have := (ht_mem i).1; have := hp.out; positivity
      have hlt : (k : ℝ) * t i / p < (k : ℝ) := by
        have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        rw [div_lt_iff₀ hp.out]
        exact mul_lt_mul_of_pos_left (ht_mem i).2 hk0
      exact Nat.floor_lt hnonneg |>.2 hlt⟩
  have hb_inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    have hfloor : Nat.floor ((k : ℝ) * t i / p) = Nat.floor ((k : ℝ) * t j / p) :=
      congrArg Fin.val hij
    have hp0 := hp.out
    have hnn_i : 0 ≤ (k : ℝ) * t i / p := by have := (ht_mem i).1; positivity
    have hnn_j : 0 ≤ (k : ℝ) * t j / p := by have := (ht_mem j).1; positivity
    have hdiff_lt : |(k : ℝ) * t i / p - (k : ℝ) * t j / p| < 1 := by
      have hi1 := Nat.floor_le hnn_i
      have hi2 := Nat.lt_floor_add_one ((k : ℝ) * t i / p)
      have hj1 := Nat.floor_le hnn_j
      have hj2 := Nat.lt_floor_add_one ((k : ℝ) * t j / p)
      rw [hfloor] at hi1 hi2
      rw [abs_lt]; constructor <;> linarith
    have htdiff : |t i - t j| < p / (k : ℝ) := by
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hfactor : |(k : ℝ) * t i / p - (k : ℝ) * t j / p| = ((k : ℝ) / p) * |t i - t j| := by
        rw [show (k : ℝ) * t i / p - (k : ℝ) * t j / p = ((k : ℝ) / p) * (t i - t j) by ring,
          abs_mul, abs_of_pos (div_pos hk0 hp0)]
      rw [hfactor] at hdiff_lt
      calc |t i - t j| = (p / (k : ℝ)) * (((k : ℝ) / p) * |t i - t j|) := by
            field_simp [hp0.ne', hk0.ne']
        _ < (p / (k : ℝ)) * 1 := mul_lt_mul_of_pos_left hdiff_lt (div_pos hp0 hk0)
        _ = p / (k : ℝ) := mul_one _
    have hdist_le : dist (c i) (c j) ≤ |t i - t j| := by
      have hci : (t i : AddCircle p) = c i := AddCircle.coe_equivIco
      have hcj : (t j : AddCircle p) = c j := AddCircle.coe_equivIco
      rw [← hci, ← hcj, dist_eq_norm, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs _)
    exact (lt_irrefl _ (lt_of_le_of_lt (le_trans (hc hne) hdist_le) htdiff)).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective b hb_inj

private lemma addCircle_satellite_empty_of_pos {p : ℝ} (hp : 0 < p) :
    IsEmpty (Besicovitch.SatelliteConfig (AddCircle p) (max 14 (10 + Besicovitch.multiplicity ℝ))
      (Besicovitch.goodτ ℝ)) := by
  classical
  have : Fact (0 < p) := ⟨hp⟩
  set N : ℕ := max 14 (10 + Besicovitch.multiplicity ℝ)
  set τ : ℝ := Besicovitch.goodτ ℝ
  have hτ_gt : 1 < τ := Besicovitch.one_lt_goodτ ℝ
  have hτ_lt : τ < 5 / 4 := by
    change 1 + Besicovitch.goodδ ℝ / 4 < 5 / 4
    linarith [Besicovitch.goodδ_lt_one ℝ]
  refine ⟨fun a ↦ ?_⟩
  rcases le_or_gt (p / 10) (a.r (Fin.last N)) with hbig | hsmall
  · have hsep : Pairwise fun i j : Fin N ↦
        p / ((13 : ℕ) : ℝ) ≤ dist (a.c i.castSucc) (a.c j.castSucc) := by
      intro i j hij
      have h13 : p / ((13 : ℕ) : ℝ) ≤ p / (10 * τ) := by
        norm_num; gcongr; linarith
      have hr_ge : ∀ l : Fin N, p / (10 * τ) ≤ a.r l.castSucc := fun l ↦ by
        have hl := (a.hlast l.castSucc l.isLt).2
        rw [div_le_iff₀ (mul_pos (by norm_num) (zero_lt_one.trans hτ_gt))]
        linarith
      rcases a.h (Fin.castSucc_injective N |>.ne hij) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h13.trans ((hr_ge i).trans h)
      · rw [dist_comm]; exact h13.trans ((hr_ge j).trans h)
    have hle := card_separated_addCircle_le 13 (by norm_num) (fun i : Fin N ↦ a.c i.castSucc) hsep
    have hN14 : 14 ≤ N := le_max_left _ _
    omega
  · let bigFin : Finset (Fin N) := Finset.univ.filter fun i ↦ p / 10 ≤ a.r i.castSucc
    let smallFin : Finset (Fin N) := Finset.univ.filter fun i ↦ a.r i.castSucc < p / 10
    have hbig_le : bigFin.card ≤ 10 := by
      let e := bigFin.equivFin
      have hsep : Pairwise fun i j : Fin bigFin.card ↦
          p / ((10 : ℕ) : ℝ) ≤ dist (a.c (e.symm i).1.castSucc) (a.c (e.symm j).1.castSucc) := by
        intro i j hij
        have hne : (e.symm i).1 ≠ (e.symm j).1 := Subtype.coe_ne_coe.mpr (e.symm.injective.ne hij)
        have hi : p / ((10 : ℕ) : ℝ) ≤ a.r (e.symm i).1.castSucc := by
          simpa using (Finset.mem_filter.mp (e.symm i).2).2
        have hj : p / ((10 : ℕ) : ℝ) ≤ a.r (e.symm j).1.castSucc := by
          simpa using (Finset.mem_filter.mp (e.symm j).2).2
        rcases a.h (Fin.castSucc_injective N |>.ne hne) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hi.trans h
        · rw [dist_comm]; exact hj.trans h
      exact card_separated_addCircle_le 10 (by norm_num) _ hsep
    have hsum_card : bigFin.card + smallFin.card = N := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le.mpr h2 h1)]
      have huniv : bigFin ∪ smallFin = Finset.univ := by
        ext i; simp [bigFin, smallFin, le_or_gt]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hsub_le : Besicovitch.multiplicity ℝ ≤ smallFin.card := by
      have hN_ge : 10 + Besicovitch.multiplicity ℝ ≤ N := le_max_right _ _
      omega
    let e := smallFin.equivFin
    let idx : Fin (Besicovitch.multiplicity ℝ).succ → Fin N.succ :=
      Fin.lastCases (Fin.last N) fun i ↦ (e.symm (Fin.castLE hsub_le i)).1.castSucc
    have hidx_inj : Function.Injective idx := by
      intro i j hij
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [idx, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact False.elim ((Fin.castSucc_lt_last _).ne hij.symm)
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          simp only [idx, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact False.elim ((Fin.castSucc_lt_last _).ne hij)
        | cast j =>
          simp only [idx, Fin.lastCases_castSucc] at hij
          have heq := Fin.castSucc_injective N hij
          have heq' : e.symm (Fin.castLE hsub_le i) = e.symm (Fin.castLE hsub_le j) :=
            Subtype.ext heq
          have := e.symm.injective heq'
          exact congrArg Fin.castSucc (Fin.castLE_injective hsub_le this)
    have hidx_dist : ∀ i : Fin (Besicovitch.multiplicity ℝ).succ,
        dist (a.c (idx i)) (a.c (Fin.last N)) < p / 5 := by
      intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [idx, Fin.lastCases_last, dist_self]
        positivity
      | cast i =>
        simp only [idx, Fin.lastCases_castSucc]
        set k := (e.symm (Fin.castLE hsub_le i)).1
        have hk_small : a.r k.castSucc < p / 10 := (Finset.mem_filter.mp (e.symm _).2).2
        calc dist (a.c k.castSucc) (a.c (Fin.last N))
            ≤ a.r k.castSucc + a.r (Fin.last N) := a.inter k.castSucc k.isLt
          _ < p / 10 + p / 10 := add_lt_add hk_small hsmall
          _ = p / 5 := by ring
    let lift : Fin (Besicovitch.multiplicity ℝ).succ → ℝ :=
      fun i ↦ (AddCircle.equivIco p (-(p / 2)) (a.c (idx i) - a.c (Fin.last N)) : ℝ)
    have hlift_dist : ∀ i j, dist (lift i) (lift j) = dist (a.c (idx i)) (a.c (idx j)) :=
      fun i j ↦ addCircle_local_isometry (hidx_dist i) (hidx_dist j)
    let sc : Besicovitch.SatelliteConfig ℝ (Besicovitch.multiplicity ℝ) τ :=
      { c := lift
        r := fun i ↦ a.r (idx i)
        rpos := fun i ↦ a.rpos (idx i)
        h := fun i j hij ↦ by
          simpa only [hlift_dist] using a.h (hidx_inj.ne hij)
        hlast := fun i hi ↦ by
          have hi' : i ≠ Fin.last (Besicovitch.multiplicity ℝ) := hi.ne
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi'
          simpa only [idx, Fin.lastCases_last, Fin.lastCases_castSucc, hlift_dist] using
            a.hlast (e.symm (Fin.castLE hsub_le j)).1.castSucc
              (e.symm (Fin.castLE hsub_le j)).1.isLt
        inter := fun i hi ↦ by
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
          simpa only [idx, Fin.lastCases_castSucc, Fin.lastCases_last, hlift_dist] using
            a.inter (e.symm (Fin.castLE hsub_le j)).1.castSucc
              (e.symm (Fin.castLE hsub_le j)).1.isLt }
    exact (Besicovitch.isEmpty_satelliteConfig_multiplicity ℝ).false sc

private lemma hasBesicovitchCovering_of_isometry {α β : Type*} [MetricSpace α] [MetricSpace β]
    [HasBesicovitchCovering β] {f : α → β} (hf : Isometry f) : HasBesicovitchCovering α := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := β)
  refine ⟨N, τ, hτ, ⟨fun a ↦ hN.false
    { c := f ∘ a.c
      r := a.r
      rpos := a.rpos
      h := fun i j hij ↦ by simpa only [Function.comp_apply, hf.dist_eq] using a.h hij
      hlast := fun i hi ↦ by simpa only [Function.comp_apply, hf.dist_eq] using a.hlast i hi
      inter := fun i hi ↦ by simpa only [Function.comp_apply, hf.dist_eq] using a.inter i hi }⟩⟩

/-- Every additive circle `AddCircle p` (`p : ℝ`), including `UnitAddCircle`, satisfies
`HasBesicovitchCovering`. -/
theorem hasBesicovitchCovering_addCircle (p : ℝ) : HasBesicovitchCovering (AddCircle p) := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have hpos : 0 < -p := neg_pos.mpr hp
    have : HasBesicovitchCovering (AddCircle (-p)) :=
      ⟨max 14 (10 + Besicovitch.multiplicity ℝ), Besicovitch.goodτ ℝ,
        Besicovitch.one_lt_goodτ ℝ, addCircle_satellite_empty_of_pos hpos⟩
    refine hasBesicovitchCovering_of_isometry (f := AddCircle.equivAddCircle p (-p) hp.ne hpos.ne')
      (Isometry.of_dist_eq fun x y ↦ ?_)
    obtain ⟨tx, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨ty, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hmul : p⁻¹ * (-p) = -1 := by field_simp [hp.ne]
    simp only [dist_eq_norm, AddCircle.equivAddCircle_apply_mk, hmul, mul_neg_one,
      ← AddCircle.coe_sub]
    rw [show -tx - -ty = -(tx - ty) by ring, AddCircle.coe_neg, norm_neg,
      AddCircle.norm_neg_period]
  · let g : AddCircle (0 : ℝ) → ℝ := fun x ↦ (QuotientAddGroup.mk_surjective x).choose
    refine hasBesicovitchCovering_of_isometry (f := g) (Isometry.of_dist_eq fun x y ↦ ?_)
    have hx : (g x : AddCircle (0 : ℝ)) = x := (QuotientAddGroup.mk_surjective x).choose_spec
    have hy : (g y : AddCircle (0 : ℝ)) = y := (QuotientAddGroup.mk_surjective y).choose_spec
    rw [← hx, ← hy, isometry_addCircle_zero.dist_eq, hx, hy]
  · exact ⟨max 14 (10 + Besicovitch.multiplicity ℝ), Besicovitch.goodτ ℝ,
      Besicovitch.one_lt_goodτ ℝ, addCircle_satellite_empty_of_pos hp⟩

/-- **Open-ball Lebesgue density from closed-ball Lebesgue density** at a point `x`, without
assuming concentric spheres are null. -/
theorem tendsto_measure_inter_ball_div_one_of_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {s : Set X} {x : X}
    (h : Tendsto (fun r : ℝ ↦ μ (s ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r : ℝ ↦ μ (s ∩ Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨a', haa', ha'1⟩ := exists_between ha
    have hpos_ev : ∀ᶠ u : ℝ in 𝓝[>] 0,
        a' < μ (s ∩ Metric.closedBall x u) / μ (Metric.closedBall x u) :=
      (tendsto_order.1 h).1 a' ha'1
    have hnz_ev : ∀ᶠ u : ℝ in 𝓝[>] 0,
        0 < μ (Metric.closedBall x u) ∧ μ (Metric.closedBall x u) < ⊤ := by
      filter_upwards [((tendsto_order.1 h).1 0 zero_lt_one)] with u hu
      refine ⟨pos_iff_ne_zero.2 fun h0 ↦ ?_, lt_top_iff_ne_top.2 fun htop ↦ ?_⟩
      · rw [measure_mono_null inter_subset_right h0, ENNReal.zero_div] at hu
        exact (lt_irrefl _ hu).elim
      · rw [htop, ENNReal.div_top] at hu
        exact (lt_irrefl _ hu).elim
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      (nhdsGT_basis_of_exists_gt ⟨1, zero_lt_one⟩).eventually_iff.mp (hpos_ev.and hnz_ev)
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r hr
    let rad : ℕ → ℝ := fun n ↦ r * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have hrad_mem : ∀ n : ℕ, rad n ∈ Set.Ioo 0 δ := fun n ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := (div_lt_one hn2).2 (by linarith)
      have hrpos : 0 < r := hr.1
      refine ⟨by dsimp [rad]; positivity, ?_⟩
      dsimp [rad]
      rw [mul_div_assoc]
      exact (mul_lt_of_lt_one_right hr.1 hlt1).trans hr.2
    have hrad_mono : Monotone rad := fun m n hmn ↦ by
      dsimp [rad]
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hr.1.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      nlinarith
    have hrad_tend : Tendsto rad atTop (𝓝 r) := by
      have hfrac : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h1 : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
            fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := by ext n; field_simp; ring
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        rw [h1]
        simpa only [one_div, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      simpa [rad, mul_div_assoc] using tendsto_const_nhds.mul hfrac
    have hunion_ball : (⋃ n : ℕ, Metric.closedBall x (rad n)) = Metric.ball x r := by
      ext y; simp only [mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
      constructor
      · rintro ⟨n, hn⟩
        have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
          (div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 (by linarith)
        have hrad_lt : rad n < r := by
          dsimp [rad]; rw [mul_div_assoc]; exact mul_lt_of_lt_one_right hr.1 hlt1
        exact hn.trans_lt hrad_lt
      · intro hy
        obtain ⟨n, hn⟩ := (hrad_tend.eventually (lt_mem_nhds hy)).exists
        exact ⟨n, hn.le⟩
    have hunion_inter : (⋃ n : ℕ, s ∩ Metric.closedBall x (rad n)) = s ∩ Metric.ball x r := by
      rw [← inter_iUnion, hunion_ball]
    have htend_ball : Tendsto (fun n ↦ μ (Metric.closedBall x (rad n))) atTop
        (𝓝 (μ (Metric.ball x r))) := by
      rw [← hunion_ball]
      exact tendsto_measure_iUnion_atTop
        fun _ _ hmn ↦ Metric.closedBall_subset_closedBall (hrad_mono hmn)
    have htend_inter : Tendsto (fun n ↦ μ (s ∩ Metric.closedBall x (rad n))) atTop
        (𝓝 (μ (s ∩ Metric.ball x r))) := by
      rw [← hunion_inter]
      exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦
        inter_subset_inter_right s (Metric.closedBall_subset_closedBall (hrad_mono hmn))
    have hmul_le : a' * μ (Metric.ball x r) ≤ μ (s ∩ Metric.ball x r) := by
      refine le_of_tendsto_of_tendsto'
        (ENNReal.Tendsto.const_mul htend_ball (Or.inr (ha'1.trans_le le_top).ne)) htend_inter
        fun n ↦ ?_
      have hn := hδ (hrad_mem n)
      exact (ENNReal.le_div_iff_mul_le (Or.inl hn.2.1.ne') (Or.inl hn.2.2.ne)).mp hn.1.le
    have hball_pos : 0 < μ (Metric.ball x r) := by
      have h0 := (hδ (hrad_mem 0)).2.1
      have hrad0 : rad 0 < r := by dsimp [rad]; linarith [hr.1]
      exact h0.trans_le (measure_mono (Metric.closedBall_subset_ball hrad0))
    have hball_lt_top : μ (Metric.ball x r) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt (hδ hr).2.2
    have ha'_le : a' ≤ μ (s ∩ Metric.ball x r) / μ (Metric.ball x r) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hball_pos.ne') (Or.inl hball_lt_top.ne)).mpr hmul_le
    exact haa'.trans_le ha'_le
  · refine Eventually.of_forall fun r ↦ lt_of_le_of_lt ?_ hb
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)

private lemma ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_ae_density
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {β : ℝ}
    (hβ : 0 < β)
    (hdens : ∀ {s : Set X}, MeasurableSet s →
      ∀ᵐ x ∂μ, Tendsto (fun r : ℝ ↦ μ (s ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 (s.indicator 1 x))) :
    ∀ᵐ x ∂μ, recRateLower T β x ≤ μ Set.univ * hausdorffUpperDensityRatio μ β x := by
  have hrat : ∀ q : {q : ℚ // 0 < q}, ∀ᵐ x ∂μ,
      (ENNReal.ofReal (q.1 : ℝ) ≤ recRateLower T β x →
        ENNReal.ofReal (q.1 : ℝ) ≤ μ Set.univ * hausdorffUpperDensityRatio μ β x) := by
    intro q
    let E : Set X := {x : X | ENNReal.ofReal (q.1 : ℝ) ≤ recRateLower T β x}
    have hE_meas : MeasurableSet E :=
      measurableSet_Ici.preimage (measurable_recRateLower hT.measurable β)
    filter_upwards [hdens hE_meas] with x hx hxE
    have hmem : x ∈ E := hxE
    rw [indicator_of_mem hmem, Pi.one_apply] at hx
    have hball_tend : Tendsto (fun r : ℝ ↦ μ (E ∩ Metric.ball x r) / μ (Metric.ball x r))
        (𝓝[>] 0) (𝓝 1) := tendsto_measure_inter_ball_div_one_of_closedBall hx
    have hconst_tend :
        Tendsto (fun r : ℝ ↦
            ENNReal.ofReal (q.1 : ℝ) * (μ (E ∩ Metric.ball x r) / μ (Metric.ball x r)))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (q.1 : ℝ))) := by
      simpa only [mul_one] using ENNReal.Tendsto.const_mul hball_tend (Or.inr ENNReal.ofReal_ne_top)
    have hpw : ∀ r : ℝ,
        ENNReal.ofReal (q.1 : ℝ) * (μ (E ∩ Metric.ball x r) / μ (Metric.ball x r)) ≤
          μ Set.univ * (μH[β] (Metric.ball x r) / μ (Metric.ball x r)) := fun r ↦ by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact ENNReal.div_le_div_right
        (mul_measure_le_measure_univ_mul_hausdorffMeasure_of_forall_le_recRateLower
          hT hβ (E := E) (A := Metric.ball x r) fun _ hy ↦ hy) _
    calc ENNReal.ofReal (q.1 : ℝ)
        = limsup (fun r : ℝ ↦ ENNReal.ofReal (q.1 : ℝ) *
            (μ (E ∩ Metric.ball x r) / μ (Metric.ball x r))) (𝓝[>] 0) := hconst_tend.limsup_eq.symm
      _ ≤ limsup (fun r : ℝ ↦
            μ Set.univ * (μH[β] (Metric.ball x r) / μ (Metric.ball x r))) (𝓝[>] 0) :=
          limsup_le_limsup (Eventually.of_forall hpw)
      _ = μ Set.univ * hausdorffUpperDensityRatio μ β x := by
          rw [hausdorffUpperDensityRatio_def]
          exact ENNReal.limsup_const_mul_of_ne_top (measure_ne_top μ Set.univ)
  filter_upwards [ae_all_iff.2 hrat] with x hx
  by_contra! hlt
  obtain ⟨r₁, hr₁l, hr₁r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨r₂, hr₂l, hr₂r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr₁r
  obtain ⟨q, hqr₁, hqr₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hr₂l))
  have hqpos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt r₁.coe_nonneg hqr₁)
  have hq_ge : ENNReal.ofReal (q : ℝ) ≤ recRateLower T β x :=
    (ENNReal.ofReal_le_ofReal hqr₂.le).trans
      (by simpa only [ENNReal.ofReal_coe_nnreal] using hr₂r.le)
  have hq_lt : μ Set.univ * hausdorffUpperDensityRatio μ β x < ENNReal.ofReal (q : ℝ) := by
    refine hr₁l.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.mpr hqpos)).mpr hqr₁
  exact (hq_lt.trans_le (hx ⟨q, hqpos⟩ hq_ge)).false

/-- **Pointwise density inequality via any Vitali family** (`[IsFiniteMeasure μ]` form): if `v` is
a Vitali family for `μ` whose filter at every `x` is coarser than concentric closed balls
`closedBall x r` as `r → 0⁺`, `T` preserves `μ`, and `0 < β`, then `μ`-almost everywhere
`recRateLower T β x ≤ μ Set.univ * hausdorffUpperDensityRatio μ β x`. -/
theorem ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_vitaliFamily
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] (v : VitaliFamily μ)
    (hv : ∀ x : X, Tendsto (fun r : ℝ ↦ Metric.closedBall x r) (𝓝[>] 0) (v.filterAt x))
    {T : X → X} (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ x ∂μ, recRateLower T β x ≤ μ Set.univ * hausdorffUpperDensityRatio μ β x :=
  ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_ae_density hT hβ
    fun hs ↦ (v.ae_tendsto_measure_inter_div_of_measurableSet hs).mono fun x hx ↦ hx.comp (hv x)

/-- **Pointwise density inequality via any Vitali family** (`[IsProbabilityMeasure μ]` form):
`recRateLower T β x ≤ hausdorffUpperDensityRatio μ β x` `μ`-almost everywhere. -/
theorem ae_recRateLower_le_hausdorffUpperDensityRatio_of_vitaliFamily
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] (v : VitaliFamily μ)
    (hv : ∀ x : X, Tendsto (fun r : ℝ ↦ Metric.closedBall x r) (𝓝[>] 0) (v.filterAt x))
    {T : X → X} (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ x ∂μ, recRateLower T β x ≤ hausdorffUpperDensityRatio μ β x := by
  simpa only [measure_univ, one_mul] using
    ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_vitaliFamily v hv hT hβ

/-- **Pawelec's pointwise recurrence--density inequality (`IsFiniteMeasure` Besicovitch form)**:
under `[HasBesicovitchCovering X]` and `[IsFiniteMeasure μ]`, for any `T` preserving `μ` and
`0 < β`, `recRateLower T β x ≤ μ Set.univ * hausdorffUpperDensityRatio μ β x` `μ`-a.e. -/
theorem ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_besicovitch
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [HasBesicovitchCovering X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ x ∂μ, recRateLower T β x ≤ μ Set.univ * hausdorffUpperDensityRatio μ β x :=
  ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_vitaliFamily
    (Besicovitch.vitaliFamily μ) (Besicovitch.tendsto_filterAt μ) hT hβ

/-- **Pawelec's pointwise recurrence--density inequality (Besicovitch probability form)**:
for a Borel probability measure `μ` on a second-countable metric space with
`[HasBesicovitchCovering X]`, any measure-preserving map `T`, and `0 < β`,
`recRateLower T β x ≤ hausdorffUpperDensityRatio μ β x` `μ`-almost everywhere. -/
theorem ae_recRateLower_le_hausdorffUpperDensityRatio
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [HasBesicovitchCovering X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ x ∂μ, recRateLower T β x ≤ hausdorffUpperDensityRatio μ β x := by
  simpa only [measure_univ, one_mul] using
    ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_besicovitch hT hβ

/-- **Pawelec's pointwise recurrence--density inequality (uniformly locally doubling finite-measure
form)**. -/
theorem ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_isUnifLocDoubling
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] [IsUnifLocDoublingMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ x ∂μ, recRateLower T β x ≤ μ Set.univ * hausdorffUpperDensityRatio μ β x :=
  ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_vitaliFamily
    (IsUnifLocDoublingMeasure.vitaliFamily μ 1)
    (fun x ↦ IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (fun _ ↦ x) id tendsto_id
      (eventually_mem_nhdsWithin.mono fun _ hr ↦
        mem_closedBall_self (by simpa using (le_of_lt hr))))
    hT hβ

/-- **Pawelec's pointwise recurrence--density inequality (uniformly locally doubling probability
form)**. -/
theorem ae_recRateLower_le_hausdorffUpperDensityRatio_of_isUnifLocDoubling
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsUnifLocDoublingMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ x ∂μ, recRateLower T β x ≤ hausdorffUpperDensityRatio μ β x := by
  simpa only [measure_univ, one_mul] using
    ae_recRateLower_le_measure_univ_mul_hausdorffUpperDensityRatio_of_isUnifLocDoubling hT hβ

/-- **Pawelec's pointwise recurrence--density inequality on additive circles** (`AddCircle p`,
including `UnitAddCircle`). -/
theorem ae_recRateLower_le_hausdorffUpperDensityRatio_addCircle {p : ℝ}
    {μ : Measure (AddCircle p)} [IsProbabilityMeasure μ] {T : AddCircle p → AddCircle p}
    (hT : MeasurePreserving T μ μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ x ∂μ, recRateLower T β x ≤ hausdorffUpperDensityRatio μ β x := by
  let : HasBesicovitchCovering (AddCircle p) := hasBesicovitchCovering_addCircle p
  exact ae_recRateLower_le_hausdorffUpperDensityRatio hT hβ

end PointwiseDensity

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- One-dimensional Hausdorff measure of any small open ball `Metric.ball x r` (`0 ≤ r ≤ 1/4`) on
`UnitAddCircle` equals `ENNReal.ofReal (2 * r)`. -/
theorem hausdorffMeasure_one_unitAddCircle_ball (x : UnitAddCircle) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1 / 4) : μH[1] (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp
  let f : ↥(Metric.ball (0 : ℝ) r) → UnitAddCircle := fun t ↦ x + (t.1 : UnitAddCircle)
  have hf_iso : Isometry f := Isometry.of_dist_eq fun a b ↦ by
    have ha := abs_lt.mp (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using a.2)
    have hb := abs_lt.mp (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using b.2)
    have hab : |a.1 - b.1| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]; constructor <;> linarith
    have hcoe : f a - f b = ((a.1 - b.1 : ℝ) : UnitAddCircle) := by
      dsimp only [f]; rw [AddCircle.coe_sub]; abel
    rw [dist_eq_norm, hcoe, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hab,
      Subtype.dist_eq, Real.dist_eq]
  have himg : f '' Set.univ = Metric.ball x r := by
    ext y
    simp only [f, image_univ, mem_range, Subtype.exists, Metric.mem_ball, Real.dist_eq, sub_zero]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have htab : |t| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one]; linarith [(abs_lt.1 ht).1, (abs_lt.1 ht).2]
      rw [dist_eq_norm, add_sub_cancel_left,
        (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr htab]
      exact ht
    · intro hy
      have hy' : ‖y - x‖ < 1 / 2 := by rw [← dist_eq_norm]; linarith
      obtain ⟨t_abs, t_coe⟩ := addCircle_equivIco_half_abs_eq_norm hy'
      set t : ℝ := (AddCircle.equivIco 1 (-(1 / 2)) (y - x) : ℝ)
      refine ⟨t, ?_, ?_⟩
      · rwa [t_abs, ← dist_eq_norm]
      · rw [t_coe]; abel
  have hval_iso : Isometry (Subtype.val : ↥(Metric.ball (0 : ℝ) r) → ℝ) := isometry_subtype_coe
  calc μH[1] (Metric.ball x r)
      = μH[1] (f '' Set.univ) := by rw [himg]
    _ = μH[1] (Set.univ : Set ↥(Metric.ball (0 : ℝ) r)) :=
        hf_iso.hausdorffMeasure_image (Or.inl zero_le_one) Set.univ
    _ = μH[1] ((Subtype.val : ↥(Metric.ball (0 : ℝ) r) → ℝ) '' Set.univ) :=
        (hval_iso.hausdorffMeasure_image (Or.inl zero_le_one) Set.univ).symm
    _ = volume (Metric.ball (0 : ℝ) r) := by
        rw [Subtype.coe_image_univ, hausdorffMeasure_real]
    _ = ENNReal.ofReal (2 * r) := by
        rw [Real.ball_eq_Ioo, Real.volume_Ioo]; ring_nf

/-- On `UnitAddCircle` equipped with normalized Haar/Lebesgue probability measure `volume`, the
$1$-dimensional `hausdorffUpperDensityRatio` equals `1` everywhere. -/
theorem hausdorffUpperDensityRatio_unitAddCircle_volume (x : UnitAddCircle) :
    hausdorffUpperDensityRatio (volume : Measure UnitAddCircle) 1 x = 1 := by
  rw [hausdorffUpperDensityRatio_def]
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
  rw [hausdorffMeasure_one_unitAddCircle_ball x hr.1.le hr.2.le]
  have hvol : (volume : Measure UnitAddCircle) (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
      min_eq_right (by linarith [hr.2])]
  rw [hvol, ENNReal.div_self
    (ENNReal.ofReal_pos.mpr (by linarith [hr.1])).ne' ENNReal.ofReal_ne_top]

/-- Exact $1$-dimensional Hausdorff measure of the full unit circle:
`μH[1] (Set.univ : Set UnitAddCircle) = 1`. -/
theorem hausdorffMeasure_one_unitAddCircle_univ :
    μH[1] (Set.univ : Set UnitAddCircle) = 1 := by
  let x₁ : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  let x₂ : UnitAddCircle := ((3 / 4 : ℝ) : UnitAddCircle)
  have hdisj : Disjoint (Metric.ball x₁ (1 / 4)) (Metric.ball x₂ (1 / 4)) := by
    apply Metric.ball_disjoint_ball
    have hnorm : ‖((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
      rw [AddCircle.coe_neg, norm_neg]
      simpa only [abs_one] using (AddCircle.norm_half_period_eq (1 : ℝ))
    rw [dist_eq_norm, ← AddCircle.coe_sub, show (1 / 4 : ℝ) - 3 / 4 = -(1 / 2) by norm_num, hnorm]
    norm_num
  have huniv : (Set.univ : Set UnitAddCircle) =
      Metric.ball x₁ (1 / 4) ∪ Metric.ball x₂ (1 / 4) ∪ {0, ((1 / 2 : ℝ) : UnitAddCircle)} := by
    ext z
    simp only [mem_univ, true_iff, mem_union, mem_insert_iff, mem_singleton_iff, Metric.mem_ball]
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico z
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Or.inr (Or.inl rfl)
    rcases lt_trichotomy t (1 / 2) with ht_lt | rfl | ht_gt
    · left; left
      have hdiff : |t - 1 / 4| ≤ |(1 : ℝ)| / 2 := by rw [abs_one, abs_le]; constructor <;> linarith
      rw [dist_eq_norm, ← AddCircle.coe_sub,
        (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hdiff, abs_lt]
      constructor <;> linarith
    · exact Or.inr (Or.inr rfl)
    · left; right
      have hdiff : |t - 3 / 4| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one, abs_le]; constructor <;> linarith [ht.1, ht.2]
      rw [dist_eq_norm, ← AddCircle.coe_sub,
        (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hdiff, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  have hnull : μH[1] ({0, ((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) = 0 := by
    have := Measure.nullSingletonClass_hausdorff UnitAddCircle zero_lt_one
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hb₁ : μH[1] (Metric.ball x₁ (1 / 4)) = 1 / 2 := by
    rw [hausdorffMeasure_one_unitAddCircle_ball x₁ (by norm_num) le_rfl]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hb₂ : μH[1] (Metric.ball x₂ (1 / 4)) = 1 / 2 := by
    rw [hausdorffMeasure_one_unitAddCircle_ball x₂ (by norm_num) le_rfl]
    norm_num [ENNReal.ofReal_div_of_pos]
  calc μH[1] (Set.univ : Set UnitAddCircle)
      = μH[1] (Metric.ball x₁ (1 / 4) ∪ Metric.ball x₂ (1 / 4) ∪
          {0, ((1 / 2 : ℝ) : UnitAddCircle)}) := by rw [huniv]
    _ = μH[1] (Metric.ball x₁ (1 / 4) ∪ Metric.ball x₂ (1 / 4)) :=
        le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
          (measure_mono subset_union_left)
    _ = μH[1] (Metric.ball x₁ (1 / 4)) + μH[1] (Metric.ball x₂ (1 / 4)) :=
        measure_union hdisj Metric.isOpen_ball.measurableSet
    _ = 1 / 2 + 1 / 2 := by rw [hb₁, hb₂]
    _ = 1 := ENNReal.add_halves 1

/-- **Witness 1 (strict inequality for the identity map on `UnitAddCircle`)**:
`recRateLower id 1 x = 0 < 1 = hausdorffUpperDensityRatio volume 1 x` on `UnitAddCircle`. -/
theorem recRateLower_id_unitAddCircle_lt_hausdorffUpperDensityRatio (x : UnitAddCircle) :
    recRateLower (id : UnitAddCircle → UnitAddCircle) 1 x <
      hausdorffUpperDensityRatio (volume : Measure UnitAddCircle) 1 x := by
  rw [recRateLower_id zero_lt_one x, hausdorffUpperDensityRatio_unitAddCircle_volume x]
  exact zero_lt_one

/-- Rotation of `UnitAddCircle` by `Real.goldenRatio - 1 = (√5 - 1) / 2`. -/
noncomputable def goldenRotation (x : UnitAddCircle) : UnitAddCircle :=
  x + ((Real.goldenRatio - 1 : ℝ) : UnitAddCircle)

/-- Continuity of `MeasureTheory.goldenRotation`. -/
theorem continuous_goldenRotation : Continuous goldenRotation :=
  continuous_id.add continuous_const

/-- `MeasureTheory.goldenRotation` preserves normalized Haar/Lebesgue measure on `UnitAddCircle`. -/
theorem measurePreserving_goldenRotation :
    MeasurePreserving goldenRotation (volume : Measure UnitAddCircle) volume :=
  measurePreserving_add_right volume ((Real.goldenRatio - 1 : ℝ) : UnitAddCircle)

private lemma goldenRotation_iterate (n : ℕ) (x : UnitAddCircle) :
    goldenRotation^[n] x = x + (((n : ℝ) * (Real.goldenRatio - 1)) : UnitAddCircle) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, goldenRotation, add_assoc, ← AddCircle.coe_add,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- `MeasureTheory.goldenRotation` has no periodic points of positive period. -/
theorem goldenRotation_no_periodicPt (x : UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    goldenRotation^[n] x ≠ x := by
  rw [goldenRotation_iterate, ne_eq, add_eq_left, AddCircle.coe_eq_zero_iff]
  rintro ⟨m, hm⟩
  rw [zsmul_eq_mul, mul_one] at hm
  have hirr : Irrational (Real.goldenRatio - 1) := by
    simpa using Real.goldenRatio_irrational.sub_ratCast 1
  have hrat : (Real.goldenRatio - 1 : ℝ) = ((m : ℚ) / (n : ℚ) : ℚ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    push_cast
    rw [eq_div_iff hn0, mul_comm, hm]
  exact hirr.ne_rat ((m : ℚ) / (n : ℚ)) hrat

private lemma nat_mul_dist_goldenRotation_ge (x : UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℝ)) / (2 * (n : ℝ) * √5 + 1) ≤ (n : ℝ) * dist (goldenRotation^[n] x) x := by
  rw [goldenRotation_iterate, dist_eq_norm, add_sub_cancel_left]
  change (2 * (n : ℝ)) / (2 * (n : ℝ) * √5 + 1) ≤
    (n : ℝ) * ‖(((n : ℝ) * (Real.goldenRatio - 1) : ℝ) : UnitAddCircle)‖
  rw [UnitAddCircle.norm_eq]
  set p : ℤ := round ((n : ℝ) * (Real.goldenRatio - 1))
  set α : ℝ := Real.goldenRatio - 1
  have hα : 2 * α = √5 - 1 := by dsimp [α, Real.goldenRatio]; ring
  set k : ℤ := (n : ℤ) + 2 * p
  have hdiff : 2 * ((n : ℝ) * α - (p : ℝ)) = (n : ℝ) * √5 - (k : ℝ) := by
    calc 2 * ((n : ℝ) * α - (p : ℝ)) = (n : ℝ) * (2 * α) - 2 * (p : ℝ) := by ring
      _ = (n : ℝ) * √5 - (k : ℝ) := by rw [hα]; dsimp [k]; push_cast; ring
  have hsq : ((n : ℝ) * √5 - (k : ℝ)) * ((n : ℝ) * √5 + (k : ℝ)) =
      4 * (((n : ℤ) ^ 2 - (n : ℤ) * p - p ^ 2 : ℤ) : ℝ) := by
    have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc ((n : ℝ) * √5 - (k : ℝ)) * ((n : ℝ) * √5 + (k : ℝ))
        = (n : ℝ) ^ 2 * (√5 : ℝ) ^ 2 - (k : ℝ) ^ 2 := by ring
      _ = 4 * (((n : ℤ) ^ 2 - (n : ℤ) * p - p ^ 2 : ℤ) : ℝ) := by
          rw [h5]; dsimp [k]; push_cast; ring
  have hint_ne : ((n : ℤ) ^ 2 - (n : ℤ) * p - p ^ 2 : ℤ) ≠ 0 := by
    intro h0
    have hsq0 : ((n : ℝ) * √5 - (k : ℝ)) * ((n : ℝ) * √5 + (k : ℝ)) = 0 := by
      rw [hsq, h0, Int.cast_zero, mul_zero]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hirr5 : Irrational √5 := Nat.Prime.irrational_sqrt (by norm_num)
    rcases mul_eq_zero.1 hsq0 with h | h
    · exact hirr5.ne_rat ((k : ℚ) / (n : ℚ))
        (by push_cast; rw [eq_div_iff hn0, mul_comm, sub_eq_zero.1 h])
    · exact hirr5.ne_rat (-(k : ℚ) / (n : ℚ))
        (by push_cast; rw [eq_div_iff hn0, mul_comm, eq_neg_of_add_eq_zero_left h])
  have hint_ge : (1 : ℝ) ≤ |(((n : ℤ) ^ 2 - (n : ℤ) * p - p ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hint_ne
  have hprod_ge : 2 ≤ |(n : ℝ) * α - (p : ℝ)| * |(n : ℝ) * √5 + (k : ℝ)| := by
    have h2prod : 4 ≤ 2 * (|(n : ℝ) * α - (p : ℝ)| * |(n : ℝ) * √5 + (k : ℝ)|) := by
      calc (4 : ℝ) ≤ 4 * |(((n : ℤ) ^ 2 - (n : ℤ) * p - p ^ 2 : ℤ) : ℝ)| := by linarith
        _ = |4 * (((n : ℤ) ^ 2 - (n : ℤ) * p - p ^ 2 : ℤ) : ℝ)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |2 * ((n : ℝ) * α - (p : ℝ))| * |(n : ℝ) * √5 + (k : ℝ)| := by
            rw [← hsq, abs_mul, ← hdiff]
        _ = 2 * (|(n : ℝ) * α - (p : ℝ)| * |(n : ℝ) * √5 + (k : ℝ)|) := by
            rw [abs_mul, abs_of_pos zero_lt_two, mul_assoc]
    linarith
  have hsum_le : |(n : ℝ) * √5 + (k : ℝ)| ≤ 2 * (n : ℝ) * √5 + 1 := by
    have hround_half : |(n : ℝ) * α - (p : ℝ)| ≤ 1 / 2 := abs_sub_round _
    rw [show (n : ℝ) * √5 + (k : ℝ) = 2 * (n : ℝ) * √5 - ((n : ℝ) * √5 - (k : ℝ)) by ring]
    calc |2 * (n : ℝ) * √5 - ((n : ℝ) * √5 - (k : ℝ))|
        ≤ |2 * (n : ℝ) * √5| + |2 * ((n : ℝ) * α - (p : ℝ))| := by rw [← hdiff]; exact abs_sub _ _
      _ = 2 * (n : ℝ) * √5 + 2 * |(n : ℝ) * α - (p : ℝ)| := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * (n : ℝ) * √5 + 1 := by linarith
  have hdist_ge : 2 / (2 * (n : ℝ) * √5 + 1) ≤ |(n : ℝ) * α - (p : ℝ)| := by
    rw [div_le_iff₀ (by positivity)]
    exact hprod_ge.trans (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _))
  calc (2 * (n : ℝ)) / (2 * (n : ℝ) * √5 + 1)
      = (n : ℝ) * (2 / (2 * (n : ℝ) * √5 + 1)) := by ring
    _ ≤ (n : ℝ) * |(n : ℝ) * α - (p : ℝ)| := by gcongr

/-- **Witness 2 (non-vacuous positive recurrence rate everywhere)**:
`goldenRotation` has `ENNReal.ofReal (√5)⁻¹ ≤ recRateLower goldenRotation 1 x` for every
`x : UnitAddCircle`. -/
theorem le_recRateLower_goldenRotation (x : UnitAddCircle) :
    ENNReal.ofReal (√5)⁻¹ ≤ recRateLower goldenRotation 1 x := by
  rw [recRateLower_eq_ofReal_dist goldenRotation zero_lt_one x]
  let a : ℕ → ℝ := fun n ↦ (2 * (n : ℝ)) / (2 * (n : ℝ) * √5 + 1)
  have htend_real : Tendsto a atTop (𝓝 (√5)⁻¹) := by
    have hsqrt5 : (√5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h_eq : ∀ᶠ n : ℕ in atTop,
        a n = 2 / (2 * √5 + 1 / (n : ℝ)) := by
      refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      dsimp only [a]
      field_simp [hn0]
    refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
    have ht : Tendsto (fun n : ℕ ↦ 2 / (2 * √5 + 1 / (n : ℝ))) atTop (𝓝 (2 / (2 * √5 + 0))) :=
      tendsto_const_nhds.div
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
        (by positivity)
    have hlim : (2 : ℝ) / (2 * √5 + 0) = (√5)⁻¹ := by rw [add_zero]; field_simp [hsqrt5]
    simpa only [hlim] using ht
  have htend : Tendsto (fun n ↦ ENNReal.ofReal (a n)) atTop (𝓝 (ENNReal.ofReal (√5)⁻¹)) :=
    ENNReal.continuous_ofReal.tendsto _ |>.comp htend_real
  rw [← htend.liminf_eq]
  refine liminf_le_liminf ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn ↦ ENNReal.ofReal_le_ofReal ?_⟩
  simpa only [Real.rpow_one] using nat_mul_dist_goldenRotation_ge x hn

/-- **Witness 2 (global Hausdorff lower bound via golden-ratio rotation)**:
combining `le_recRateLower_goldenRotation` with `le_hausdorffMeasure_of_ae_le_recRateLower` (or
with Krylov--Bogolyubov `le_hausdorffMeasure_of_isCompact_mapsTo_of_forall_le_recRateLower`)
yields `ENNReal.ofReal (√5)⁻¹ ≤ μH[1] (Set.univ : Set UnitAddCircle) = 1`. -/
theorem hausdorffMeasure_one_unitAddCircle_univ_ge_via_goldenRotation :
    ENNReal.ofReal (√5)⁻¹ ≤ μH[1] (Set.univ : Set UnitAddCircle) ∧
      μH[1] (Set.univ : Set UnitAddCircle) = 1 := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp [AddCircle.measure_univ]⟩
  have hlow : ENNReal.ofReal (√5)⁻¹ ≤ μH[1] (Set.univ : Set UnitAddCircle) :=
    le_hausdorffMeasure_of_ae_le_recRateLower measurePreserving_goldenRotation zero_lt_one
      (Eventually.of_forall le_recRateLower_goldenRotation)
  exact ⟨hlow, hausdorffMeasure_one_unitAddCircle_univ⟩

/-- **Witness 3 (sharpness of `0 < β`)**: on `Unit` with `μ = Measure.dirac ()` and `T = id` (which
satisfies `HasBesicovitchCovering Unit`), at the endpoint `β = 0` one has
`recRateLower id 0 () = ⊤`, whereas `μH[0] Set.univ = 1` and
`hausdorffUpperDensityRatio (Measure.dirac ()) 0 () = 1`. Hence `0 < β` cannot be relaxed to
`0 ≤ β` in either the global or pointwise inequality. -/
theorem not_le_hausdorffMeasure_at_zero_unit :
    HasBesicovitchCovering Unit ∧
    recRateLower (id : Unit → Unit) 0 () = ⊤ ∧
    μH[0] (Set.univ : Set Unit) = 1 ∧
    hausdorffUpperDensityRatio (Measure.dirac () : Measure Unit) 0 () = 1 ∧
    ¬ recRateLower (id : Unit → Unit) 0 () ≤ μH[0] (Set.univ : Set Unit) ∧
    ¬ recRateLower (id : Unit → Unit) 0 () ≤
        hausdorffUpperDensityRatio (Measure.dirac () : Measure Unit) 0 () := by
  have hbes : HasBesicovitchCovering Unit := by
    refine ⟨1, 2, one_lt_two, ⟨fun a ↦ ?_⟩⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rcases a.h h01 with ⟨h, _⟩ | ⟨h, _⟩ <;>
      simpa [Subsingleton.elim (a.c 0) (a.c 1)] using (a.rpos _).trans_le h
  have hrec : recRateLower (id : Unit → Unit) 0 () = ⊤ := by
    rw [recRateLower_def]
    simp only [Function.iterate_id, id_eq, edist_self, ENNReal.rpow_zero, mul_one]
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
    exact le_liminf_of_le (by isBoundedDefault)
      (eventually_atTop.2 ⟨n, fun m hm ↦ hn.le.trans (Nat.cast_le.mpr hm)⟩)
  have hhaus : μH[0] (Set.univ : Set Unit) = 1 := by
    rw [Set.univ_unique, Measure.hausdorffMeasure_zero_singleton]
  have hdens : hausdorffUpperDensityRatio (Measure.dirac () : Measure Unit) 0 () = 1 := by
    rw [hausdorffUpperDensityRatio_def]
    refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hball : Metric.ball () r = ({()} : Set Unit) := by
      ext u; simp [hr]
    rw [hball, Measure.hausdorffMeasure_zero_singleton,
      Measure.dirac_apply' () (measurableSet_singleton ()),
      Set.indicator_of_mem (Set.mem_singleton ()), Pi.one_apply,
      ENNReal.div_self one_ne_zero ENNReal.one_ne_top]
  refine ⟨hbes, hrec, hhaus, hdens, ?_, ?_⟩
  · simp [hrec, hhaus]
  · simp [hrec, hdens]

end Witnesses

end MeasureTheory
