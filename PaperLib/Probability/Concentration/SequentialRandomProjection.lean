module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Kernel.CondExpKernel
import PaperLib.Statistics.Sequential.ConfidenceSequence

/-!
# Sequential Random Projections for Adapted Processes

This module formalizes time-uniform Johnson–Lindenstrauss norm-preservation bounds for adapted,
conditionally sub-Gaussian unit-norm vector sequences weighted by predictable scalar processes.
All results are proved under standard Lean axioms:

1. **Process definitions**: `ProbabilityTheory.IsAdaptedProcess`,
   `ProbabilityTheory.IsSquareBoundedProcess`, and
   `ProbabilityTheory.IsCondSubgaussianVecProcess`, together with `@[simp]` characterization
   lemmas.
2. **Predictable scalar conditional MGF step**:
   `ProbabilityTheory.ae_condExp_exp_mul_inner_le` lifts a conditional sub-Gaussian vector bound
   against deterministic directions to predictable scalar multipliers via `condExpKernel`.
3. **Sequential random projection under step-wise square bounds**:
   `ProbabilityTheory.sequentialRandomProjection` proves that for $\varepsilon \in (0, 1)$,
   initial vector $z_0$ satisfying $|\|z_0\|_2^2 - 1| \le \varepsilon / 2$ almost surely,
   conditionally $\sqrt{c_0 / M}$-sub-Gaussian unit-norm increments $z_1, \dots, z_T$, and
   predictable $c_x$-square-bounded scalars $x_1, \dots, x_T$ with initial $x_0 \ne 0$, whenever
   $$
     M \ge \frac{16 c_0 (1 + \varepsilon)}{\varepsilon^2}
       \left(\log\!\left(\frac{4}{\delta}\right)
         + \log\!\left(1 + \frac{c_x T}{x_0^2}\right)\right),
   $$
   with probability at least $1 - \delta$ every partial sum $t \in \{0, \dots, T\}$ satisfies
   $$
     (1 - \varepsilon) \sum_{i=0}^t x_i^2
     \le \left\|\sum_{i=0}^t x_i z_i\right\|_2^2
     \le (1 + \varepsilon) \sum_{i=0}^t x_i^2.
   $$
4. **Sharp unit-initial sequential random projection under cumulative variance bounds**:
   `ProbabilityTheory.sequentialRandomProjection_of_unit_zero` proves that when $\|z_0\|_2 = 1$
   almost surely and $\sum_{i=0}^T x_i^2 \le V_{\max}$ almost surely ($x_0^2 \le V_{\max}$),
   geometric peeling with base $r = 5 / 4$ yields uniform $1 \pm \varepsilon$ norm preservation
   whenever
   $$
     M \ge \frac{10 c_0 (1 + \varepsilon)}{\varepsilon^2}
       \log\!\left(\frac{10 (V_{\max} / x_0^2)}{\delta}\right).
   $$

## Main declarations

- `ProbabilityTheory.IsAdaptedProcess`, `ProbabilityTheory.isAdaptedProcess_def`,
  `ProbabilityTheory.isAdaptedProcess_iff`
- `ProbabilityTheory.IsSquareBoundedProcess`, `ProbabilityTheory.isSquareBoundedProcess_def`,
  `ProbabilityTheory.isSquareBoundedProcess_iff`
- `ProbabilityTheory.IsCondSubgaussianVecProcess`,
  `ProbabilityTheory.isCondSubgaussianVecProcess_def`,
  `ProbabilityTheory.isCondSubgaussianVecProcess_iff`
- `ProbabilityTheory.ae_condExp_exp_mul_inner_le`
- `ProbabilityTheory.sequentialRandomProjection`
- `ProbabilityTheory.sequentialRandomProjection_of_unit_zero`
- `ProbabilityTheory.sequentialRandomProjection_zero_horizon_witness`
- `ProbabilityTheory.sequentialRandomProjection_norm_sharpness_witness`
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Adapted, square-bounded, and conditionally sub-Gaussian vector processes -/

/-- A stochastic process $(X_t)_{t \ge t_0}$ is adapted to a filtration $(\mathcal{F}_t)_{t \ge 0}$
if $X_t$ is $\mathcal{F}_t$-strongly measurable for every $t \ge t_0$. -/
@[expose] def IsAdaptedProcess {Ω α : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace α]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → α) (t₀ : ℕ := 0) : Prop :=
  ∀ t : ℕ, t₀ ≤ t → StronglyMeasurable[ℱ t] (X t)

/-- Definitional unfolding of `ProbabilityTheory.IsAdaptedProcess`. -/
theorem isAdaptedProcess_def {Ω α : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace α]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → α) (t₀ : ℕ := 0) :
    IsAdaptedProcess ℱ X t₀ = (∀ t : ℕ, t₀ ≤ t → StronglyMeasurable[ℱ t] (X t)) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsAdaptedProcess`. -/
@[simp, grind =]
theorem isAdaptedProcess_iff {Ω α : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace α]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → α) (t₀ : ℕ := 0) :
    IsAdaptedProcess ℱ X t₀ ↔ ∀ t : ℕ, t₀ ≤ t → StronglyMeasurable[ℱ t] (X t) :=
  Iff.rfl

/-- A real-valued stochastic process $(X_t)_{t \ge t_0}$ is $c$-square-bounded under $P$ if
$X_t^2 \le c$ holds $P$-almost surely for every $t \ge t_0$. -/
@[expose] def IsSquareBoundedProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) (t₀ : ℕ := 0) : Prop :=
  ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂P, (X t ω) ^ 2 ≤ c

/-- Definitional unfolding of `ProbabilityTheory.IsSquareBoundedProcess`. -/
theorem isSquareBoundedProcess_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) (t₀ : ℕ := 0) :
    IsSquareBoundedProcess P X c t₀ = (∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂P, (X t ω) ^ 2 ≤ c) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsSquareBoundedProcess`. -/
@[simp, grind =]
theorem isSquareBoundedProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) (t₀ : ℕ := 0) :
    IsSquareBoundedProcess P X c t₀ ↔ ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂P, (X t ω) ^ 2 ≤ c :=
  Iff.rfl

/-- A Euclidean vector process $(z_t)_{t \ge 1}$ is conditionally $\sqrt{c_0}$-sub-Gaussian with
respect to a filtration $(\mathcal{F}_t)_{t \ge 0}$ if for every step $k \ge 0$ and every
deterministic vector $v$, the scalar projection $\langle v, z_{k+1}\rangle$ satisfies
`HasCondSubgaussianMGF (ℱ k) (ℱ.le k) _ (⟨‖v‖ ^ 2, sq_nonneg _⟩ * c₀) P`. -/
@[expose] def IsCondSubgaussianVecProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {M : ℕ} (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (c₀ : ℝ≥0) : Prop :=
  ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin M)),
    HasCondSubgaussianMGF (ℱ k) (ℱ.le k)
      (fun ω ↦ ⟪v, z (k + 1) ω⟫) (⟨‖v‖ ^ 2, sq_nonneg _⟩ * c₀) P

/-- Definitional unfolding of `ProbabilityTheory.IsCondSubgaussianVecProcess`. -/
theorem isCondSubgaussianVecProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {M : ℕ} (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (c₀ : ℝ≥0) :
    IsCondSubgaussianVecProcess ℱ P z c₀ =
      (∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin M)),
        HasCondSubgaussianMGF (ℱ k) (ℱ.le k)
          (fun ω ↦ ⟪v, z (k + 1) ω⟫) (⟨‖v‖ ^ 2, sq_nonneg _⟩ * c₀) P) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsCondSubgaussianVecProcess`. -/
@[simp, grind =]
theorem isCondSubgaussianVecProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {M : ℕ} (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (c₀ : ℝ≥0) :
    IsCondSubgaussianVecProcess ℱ P z c₀ ↔
      ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin M)),
        HasCondSubgaussianMGF (ℱ k) (ℱ.le k)
          (fun ω ↦ ⟪v, z (k + 1) ω⟫) (⟨‖v‖ ^ 2, sq_nonneg _⟩ * c₀) P :=
  Iff.rfl

/-! ### 2. Conditional MGF bound with predictable scalar weights -/

/-- Lifting a conditional sub-Gaussian vector MGF bound to a bounded $\mathcal{F}_k$-measurable
scalar multiplier `u : Ω → ℝ`. -/
theorem ae_condExp_exp_mul_inner_le {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {M : ℕ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {c₀ : ℝ≥0}
    (hz : IsCondSubgaussianVecProcess ℱ P z c₀) {k : ℕ}
    (hz_meas : StronglyMeasurable[ℱ (k + 1)] (z (k + 1)))
    {u : Ω → ℝ} (hu_meas : StronglyMeasurable[ℱ k] u) {B : ℝ}
    (hu_bd : ∀ᵐ ω ∂P, |u ω| ≤ B) (v : EuclideanSpace ℝ (Fin M)) :
    Integrable (fun ω ↦ Real.exp (u ω * ⟪v, z (k + 1) ω⟫)) P ∧
      P[fun ω ↦ Real.exp (u ω * ⟪v, z (k + 1) ω⟫) | ℱ k] ≤ᵐ[P]
        fun ω ↦ Real.exp ((c₀ : ℝ) * ‖v‖ ^ 2 * (u ω) ^ 2 / 2) := by
  let Y : Ω → ℝ := fun ω ↦ ⟪v, z (k + 1) ω⟫
  have hY_cond : HasCondSubgaussianMGF (ℱ k) (ℱ.le k) Y (⟨‖v‖ ^ 2, sq_nonneg _⟩ * c₀) P :=
    hz k v
  have hY_meas : Measurable[mΩ] Y :=
    (continuous_const.inner continuous_id).measurable.comp
      ((hz_meas.mono (ℱ.le (k + 1))).measurable)
  have hu_measΩ : Measurable[mΩ] u := (hu_meas.mono (ℱ.le k)).measurable
  have hint_pos : Integrable (fun ω ↦ Real.exp (B * Y ω)) P := hY_cond.integrable_exp_mul B
  have hint_neg : Integrable (fun ω ↦ Real.exp ((-B) * Y ω)) P := hY_cond.integrable_exp_mul (-B)
  have hint_sum : Integrable (fun ω ↦ Real.exp (B * Y ω) + Real.exp ((-B) * Y ω)) P :=
    hint_pos.add hint_neg
  have hint_uY : Integrable (fun ω ↦ Real.exp (u ω * Y ω)) P := by
    refine hint_sum.mono'
      ((Real.continuous_exp.measurable.comp (hu_measΩ.mul hY_meas)).aestronglyMeasurable) ?_
    filter_upwards [hu_bd] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 (Y ω) with hY0 | hY0
    · have hle1 : u ω * Y ω ≤ B * Y ω :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hω) hY0
      exact (Real.exp_le_exp.mpr hle1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hle2 : u ω * Y ω ≤ (-B) * Y ω := by
        have hu_low : -B ≤ u ω := neg_le.mp ((neg_le_abs _).trans hω)
        exact mul_le_mul_of_nonpos_right hu_low hY0
      exact (Real.exp_le_exp.mpr hle2).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  refine ⟨hint_uY, ?_⟩
  have h_ce := condExp_ae_eq_integral_condExpKernel (ℱ.le k) hint_uY
  have hu_memLp : MemLp u 2 P :=
    MemLp.of_bound (hu_meas.mono (ℱ.le k)).aestronglyMeasurable B
      (hu_bd.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
  have hu_const := ae_ae_eq_const_condExpKernel (ℱ.le k) hu_memLp hu_meas.aestronglyMeasurable
  have hmgf_ae : ∀ᵐ ω' ∂P, ∀ t : ℝ,
      mgf Y (condExpKernel P (ℱ k) ω') t ≤
        Real.exp (((⟨‖v‖ ^ 2, sq_nonneg _⟩ * c₀ : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
    ae_of_ae_trim (ℱ.le k) hY_cond.mgf_le
  have hint_ker : ∀ᵐ ω' ∂P, ∀ t : ℝ,
      Integrable (fun y ↦ Real.exp (t * Y y)) (condExpKernel P (ℱ k) ω') :=
    ae_of_ae_trim (ℱ.le k) hY_cond.ae_forall_integrable_exp_mul
  filter_upwards [h_ce, hu_const, hmgf_ae, hint_ker] with ω' hce hconst hmgf _hker
  rw [hce]
  have hcongr : (fun y ↦ Real.exp (u y * Y y)) =ᵐ[condExpKernel P (ℱ k) ω']
      fun y ↦ Real.exp (u ω' * Y y) := by
    filter_upwards [hconst] with y hy
    rw [hy]
  rw [integral_congr_ae hcongr]
  have hmgf_u := hmgf (u ω')
  rw [mgf] at hmgf_u
  refine hmgf_u.trans_eq ?_
  congr 1
  change (‖v‖ ^ 2 * (c₀ : ℝ)) * (u ω') ^ 2 / 2 = (c₀ : ℝ) * ‖v‖ ^ 2 * (u ω') ^ 2 / 2
  ring

/-! ### 3. Geometric peeling core and sequential random projection theorems -/

private lemma ae_condExp_exp_mul_inner_vec_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {M : ℕ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {c₀ : ℝ≥0}
    (hz : IsCondSubgaussianVecProcess ℱ P z c₀) {k : ℕ}
    (hz_meas : StronglyMeasurable[ℱ (k + 1)] (z (k + 1)))
    (hz_norm : ∀ᵐ ω ∂P, ‖z (k + 1) ω‖ = 1)
    {u : Ω → ℝ} (hu_meas : StronglyMeasurable[ℱ k] u) {Bu : ℝ} (hBu : 0 ≤ Bu)
    (hu_bd : ∀ᵐ ω ∂P, |u ω| ≤ Bu)
    {v : Ω → EuclideanSpace ℝ (Fin M)} (hv_meas : StronglyMeasurable[ℱ k] v)
    {Bv : ℝ} (hBv : 0 ≤ Bv) (hv_bd : ∀ᵐ ω ∂P, ‖v ω‖ ≤ Bv) :
    Integrable (fun ω ↦ Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫)) P ∧
      P[fun ω ↦ Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫) | ℱ k] ≤ᵐ[P]
        fun ω ↦ Real.exp ((c₀ : ℝ) * ‖v ω‖ ^ 2 * (u ω) ^ 2 / 2) := by
  have hint_uv : Integrable (fun ω ↦ Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫)) P := by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp_stronglyMeasurable
        ((hu_meas.mono (ℱ.le k)).mul
          ((hv_meas.mono (ℱ.le k)).inner
            (hz_meas.mono (ℱ.le (k + 1)))))).aestronglyMeasurable)
      (Real.exp (Bu * Bv)) ?_
    filter_upwards [hu_bd, hv_bd, hz_norm] with ω hu hv hzn
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hinner : |⟪v ω, z (k + 1) ω⟫| ≤ Bv := by
      calc |⟪v ω, z (k + 1) ω⟫| ≤ ‖v ω‖ * ‖z (k + 1) ω‖ := abs_real_inner_le_norm _ _
        _ ≤ Bv * 1 := mul_le_mul hv hzn.le (norm_nonneg _) hBv
        _ = Bv := mul_one _
    calc u ω * ⟪v ω, z (k + 1) ω⟫ ≤ |u ω * ⟪v ω, z (k + 1) ω⟫| := le_abs_self _
      _ = |u ω| * |⟪v ω, z (k + 1) ω⟫| := abs_mul _ _
      _ ≤ Bu * Bv := mul_le_mul hu hinner (abs_nonneg _) hBu
  refine ⟨hint_uv, ?_⟩
  have h_ce := condExp_ae_eq_integral_condExpKernel (ℱ.le k) hint_uv
  have hu_memLp : MemLp u 2 P :=
    MemLp.of_bound (hu_meas.mono (ℱ.le k)).aestronglyMeasurable Bu
      (hu_bd.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
  have hv_memLp : MemLp v 2 P :=
    MemLp.of_bound (hv_meas.mono (ℱ.le k)).aestronglyMeasurable Bv hv_bd
  have hu_const := ae_ae_eq_const_condExpKernel (ℱ.le k) hu_memLp hu_meas.aestronglyMeasurable
  have hv_const := ae_ae_eq_const_condExpKernel (ℱ.le k) hv_memLp hv_meas.aestronglyMeasurable
  let E_unit : Set Ω := {y | ‖z (k + 1) y‖ = 1}
  have hE_meas : MeasurableSet[mΩ] E_unit :=
    isClosed_singleton.measurableSet.preimage ((hz_meas.mono (ℱ.le (k + 1))).norm.measurable)
  have hE_ae : (1 : Ω → ℝ) =ᵐ[P] E_unit.indicator (1 : Ω → ℝ) := by
    filter_upwards [hz_norm] with ω hω
    simp [E_unit, hω]
  have hE_ce : P[E_unit.indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[P] fun _ ↦ 1 :=
    (condExp_congr_ae hE_ae.symm).trans (EventuallyEq.of_eq (condExp_const (ℱ.le k) (1 : ℝ)))
  have hE_ker_ce := condExp_ae_eq_integral_condExpKernel (ℱ.le k)
    ((integrable_const (μ := P) (1 : ℝ)).indicator hE_meas)
  let D : ℕ → EuclideanSpace ℝ (Fin M) := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin M))
  have hD_mgf : ∀ᵐ ω' ∂P, ∀ (n : ℕ) (t : ℝ),
      mgf (fun y ↦ ⟪D n, z (k + 1) y⟫) (condExpKernel P (ℱ k) ω') t ≤
        Real.exp (((⟨‖D n‖ ^ 2, sq_nonneg _⟩ * c₀ : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
    ae_all_iff.mpr fun n ↦ ae_of_ae_trim (ℱ.le k) (hz k (D n)).mgf_le
  filter_upwards [h_ce, hu_const, hv_const, hE_ce, hE_ker_ce, hD_mgf] with
    ω' hce huc hvc hEc hEkc hmgf
  rw [hce]
  have hcongr : (fun y ↦ Real.exp (u y * ⟪v y, z (k + 1) y⟫)) =ᵐ[condExpKernel P (ℱ k) ω']
      fun y ↦ Real.exp (u ω' * ⟪v ω', z (k + 1) y⟫) := by
    filter_upwards [huc, hvc] with y hyu hyv
    rw [hyu, hyv]
  rw [integral_congr_ae hcongr]
  have hker_unit : ∀ᵐ y ∂(condExpKernel P (ℱ k) ω'), ‖z (k + 1) y‖ = 1 := by
    have h1 : ∫ y, (1 - E_unit.indicator (fun _ ↦ (1 : ℝ)) y)
        ∂(condExpKernel P (ℱ k) ω') = 0 := by
      have hE_int :
          ∫ y, E_unit.indicator (fun _ ↦ (1 : ℝ)) y ∂(condExpKernel P (ℱ k) ω') = 1 :=
        hEkc.symm.trans hEc
      rw [integral_sub (integrable_const 1) ((integrable_const (1 : ℝ)).indicator hE_meas),
        integral_const, probReal_univ, one_smul, hE_int, sub_self]
    have hnn : 0 ≤ᵐ[condExpKernel P (ℱ k) ω']
        fun y ↦ 1 - E_unit.indicator (fun _ ↦ (1 : ℝ)) y := by
      filter_upwards with y
      by_cases hy : y ∈ E_unit <;> simp [hy]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
      ((integrable_const 1).sub ((integrable_const (1 : ℝ)).indicator hE_meas))).1 h1
    filter_upwards [hae0] with y hy
    by_contra hne
    have hy' : y ∉ E_unit := hne
    simp [hy'] at hy
  obtain ⟨uSeq, huSeq_mem, huSeq_lim⟩ :=
    mem_closure_iff_seq_limit.mp
      (TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin M)) (v ω'))
  choose φ hφ_eq using huSeq_mem
  have hφ_lim : Tendsto (fun m ↦ D (φ m)) atTop (nhds (v ω')) := by
    rw [show (fun m ↦ D (φ m)) = uSeq from funext hφ_eq]
    exact huSeq_lim
  have hφ_bd : ∀ᶠ m in atTop, ‖D (φ m)‖ ≤ ‖v ω'‖ + 1 := by
    filter_upwards [hφ_lim.eventually (Metric.ball_mem_nhds (v ω') zero_lt_one)] with m hm
    rw [dist_eq_norm] at hm
    calc ‖D (φ m)‖ = ‖(D (φ m) - v ω') + v ω'‖ := by abel_nf
      _ ≤ ‖D (φ m) - v ω'‖ + ‖v ω'‖ := norm_add_le _ _
      _ ≤ 1 + ‖v ω'‖ := add_le_add hm.le le_rfl
      _ = ‖v ω'‖ + 1 := add_comm _ _
  have hlim_lhs : Tendsto
      (fun m ↦ ∫ y, Real.exp (u ω' * ⟪D (φ m), z (k + 1) y⟫) ∂(condExpKernel P (ℱ k) ω'))
      atTop (nhds (∫ y, Real.exp (u ω' * ⟪v ω', z (k + 1) y⟫) ∂(condExpKernel P (ℱ k) ω'))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.exp (|u ω'| * (‖v ω'‖ + 1))) ?_ ?_ (integrable_const _) ?_
    · refine Filter.Eventually.of_forall fun m ↦ ?_
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((continuous_const.inner continuous_id).measurable.comp
          ((hz_meas.mono (ℱ.le (k + 1))).measurable)))).aestronglyMeasurable
    · filter_upwards [hφ_bd] with m hm
      filter_upwards [hker_unit] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc u ω' * ⟪D (φ m), z (k + 1) y⟫ ≤ |u ω' * ⟪D (φ m), z (k + 1) y⟫| := le_abs_self _
        _ = |u ω'| * |⟪D (φ m), z (k + 1) y⟫| := abs_mul _ _
        _ ≤ |u ω'| * (‖D (φ m)‖ * ‖z (k + 1) y‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ = |u ω'| * ‖D (φ m)‖ := by rw [hy, mul_one]
        _ ≤ |u ω'| * (‖v ω'‖ + 1) := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    · filter_upwards with y
      have hcont : Continuous
          (fun w : EuclideanSpace ℝ (Fin M) ↦ Real.exp (u ω' * ⟪w, z (k + 1) y⟫)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_id.inner continuous_const))
      exact (hcont.tendsto (v ω')).comp hφ_lim
  have hlim_rhs : Tendsto (fun m ↦ Real.exp ((c₀ : ℝ) * ‖D (φ m)‖ ^ 2 * (u ω') ^ 2 / 2))
      atTop (nhds (Real.exp ((c₀ : ℝ) * ‖v ω'‖ ^ 2 * (u ω') ^ 2 / 2))) := by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin M) ↦
        Real.exp ((c₀ : ℝ) * ‖w‖ ^ 2 * (u ω') ^ 2 / 2)) :=
      Real.continuous_exp.comp
        (((continuous_const.mul (continuous_norm.pow 2)).mul continuous_const).div_const 2)
    exact (hcont.tendsto (v ω')).comp hφ_lim
  refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun m ↦ ?_
  have hmgf_m := hmgf (φ m) (u ω')
  rw [mgf] at hmgf_m
  refine hmgf_m.trans_eq ?_
  congr 1
  change (‖D (φ m)‖ ^ 2 * (c₀ : ℝ)) * (u ω') ^ 2 / 2 =
    (c₀ : ℝ) * ‖D (φ m)‖ ^ 2 * (u ω') ^ 2 / 2
  ring

/-- Shared geometric peeling bound for adapted sequential random projections with shell base
`r > 1`: given `J ≥ 1` shells `[x₀^2 r^j, x₀^2 r^{j+1}]` covering `∑_{i=0}^T x_i^2 ≤ x₀^2 r^J`
almost surely and `2 J / δ ≤ exp(ε^2 M / (8 r c₀ (1 + ε)))`, stopped exponential e-processes and
Ville's maximal inequality yield uniform `1 ± ε` norm preservation across `t ≤ T`. -/
private lemma sequentialRandomProjection_peeling_core {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M T J : ℕ} (hM : 1 ≤ M) (hJ : 1 ≤ J) {ε c₀ x₀ r δ : ℝ}
    (hε0 : 0 < ε) (hc₀ : 0 < c₀) (hx₀ : x₀ ≠ 0) (hr : 1 < r) (hδ0 : 0 < δ)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0))
    (hz0_norm : ∀ᵐ ω ∂P, |‖z 0 ω‖ ^ 2 - 1| ≤ ε / 2)
    (hz_adapt : IsAdaptedProcess ℱ z 1)
    (hz_norm : ∀ t : ℕ, 1 ≤ t → ∀ᵐ ω ∂P, ‖z t ω‖ = 1)
    (hz_subG : IsCondSubgaussianVecProcess ℱ P z ⟨c₀ / M, by positivity⟩)
    {x : ℕ → Ω → ℝ} (hx0 : x 0 = fun _ ↦ x₀)
    (hx_pred : ∀ k : ℕ, StronglyMeasurable[ℱ k] (x (k + 1)))
    (hVT_le : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range (T + 1), (x i ω) ^ 2 ≤ x₀ ^ 2 * r ^ J)
    (hthresh : 2 * (J : ℝ) / δ ≤ Real.exp (ε ^ 2 * (M : ℝ) / (8 * r * c₀ * (1 + ε)))) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T,
      (1 - ε) * (∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2) ≤
        ‖∑ i ∈ Finset.range (t + 1), x i ω • z i ω‖ ^ 2 ∧
      ‖∑ i ∈ Finset.range (t + 1), x i ω • z i ω‖ ^ 2 ≤
        (1 + ε) * (∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2)} := by
  classical
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hx₀_sq_pos : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
  have hr_pos : 0 < r := by linarith
  have hJ_real_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin M) :=
    fun t ω ↦ ∑ i ∈ Finset.range (t + 1), x i ω • z i ω
  let V : ℕ → Ω → ℝ :=
    fun t ω ↦ ∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2
  have hW_adapt : StronglyAdapted ℱ W := fun t ↦ by
    induction t with
    | zero =>
      have h0 : W 0 = fun ω ↦ x₀ • z 0 ω := by
        ext ω; simp [W, hx0]
      rw [h0]
      exact hz0_meas.const_smul x₀
    | succ k ih =>
      have hstep : W (k + 1) = fun ω ↦ W k ω + x (k + 1) ω • z (k + 1) ω := by
        ext ω; simp [W, Finset.sum_range_succ]
      rw [hstep]
      exact (ih.mono (ℱ.mono k.le_succ)).add
        (((hx_pred k).mono (ℱ.mono k.le_succ)).smul (hz_adapt (k + 1) (by omega)))
  have hV_pred : ∀ k : ℕ, StronglyMeasurable[ℱ k] (V (k + 1)) := fun k ↦ by
    induction k with
    | zero =>
      have heq : V 1 = fun ω ↦ x₀ ^ 2 + (x 1 ω) ^ 2 := by
        ext ω; simp [V, Finset.sum_range_succ, hx0]
      rw [heq]
      exact stronglyMeasurable_const.add ((hx_pred 0).pow 2)
    | succ k ih =>
      have heq : V (k + 2) = fun ω ↦ V (k + 1) ω + (x (k + 2) ω) ^ 2 := by
        ext ω; simp [V, Finset.sum_range_succ]
      rw [heq]
      exact (ih.mono (ℱ.mono k.le_succ)).add ((hx_pred (k + 1)).pow 2)
  have hV_mono : ∀ {a b : ℕ}, a ≤ b → ∀ ω, V a ω ≤ V b ω := by
    intro a b hab ω
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
      fun _ _ _ ↦ sq_nonneg _
  have hV_ge_x0 : ∀ t ω, x₀ ^ 2 ≤ V t ω := fun t ω ↦ by
    have h0 : (x 0 ω) ^ 2 ≤ V t ω :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i ω))
        (Finset.mem_range.mpr (Nat.zero_lt_succ t))
    simpa [hx0] using h0
  have hV_step_le : ∀ k ω, (x (k + 1) ω) ^ 2 ≤ V (k + 1) ω := fun k ω ↦
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i ω))
      (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
  have hnorm_succ_ae : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ‖W (k + 1) ω‖ ^ 2 = ‖W k ω‖ ^ 2 + (x (k + 1) ω) ^ 2 +
        2 * x (k + 1) ω * ⟪W k ω, z (k + 1) ω⟫ := fun k ↦ by
    filter_upwards [hz_norm (k + 1) (by omega)] with ω hzk
    have hsum : W (k + 1) ω = W k ω + x (k + 1) ω • z (k + 1) ω := by
      simp [W, Finset.sum_range_succ]
    rw [hsum, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hzk, mul_one, sq_abs,
      inner_smul_right]
    ring
  have h0_half : ∀ᵐ ω ∂P,
      (1 - ε / 2) * V 0 ω ≤ ‖W 0 ω‖ ^ 2 ∧ ‖W 0 ω‖ ^ 2 ≤ (1 + ε / 2) * V 0 ω := by
    filter_upwards [hz0_norm] with ω hz0
    rw [abs_le] at hz0
    have hW0 : ‖W 0 ω‖ ^ 2 = x₀ ^ 2 * ‖z 0 ω‖ ^ 2 := by
      simp [W, hx0, norm_smul, mul_pow, sq_abs]
    have hV0 : V 0 ω = x₀ ^ 2 := by simp [V, hx0]
    rw [hW0, hV0]
    constructor <;> nlinarith
  have h_shell_bound : ∀ j ∈ Finset.range J,
      let B : ℝ := x₀ ^ 2 * r ^ (j + 1)
      let eta : ℝ := ε * (M : ℝ) / (4 * c₀ * (1 + ε) * B)
      let G : ℕ → Set Ω := fun k ↦
        {ω | k < T ∧ V (k + 1) ω ≤ B ∧ ‖W k ω‖ ^ 2 ≤ (1 + ε) * B}
      let XU : ℕ → Ω → ℝ := fun k ω ↦
        if ω ∈ G k then
          Real.exp (eta * (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 - (1 + ε / 2) * (x (k + 1) ω) ^ 2))
        else 1
      let XL : ℕ → Ω → ℝ := fun k ω ↦
        if ω ∈ G k then
          Real.exp (-eta * (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 - (1 - ε / 2) * (x (k + 1) ω) ^ 2))
        else 1
      P.real {ω | ∃ n : ℕ,
        Real.exp (eta * (ε / (2 * r)) * B) ≤ bettingWealthProcess XU (fun _ _ ↦ 1) 1 n ω} ≤
          δ / (2 * (J : ℝ)) ∧
      P.real {ω | ∃ n : ℕ,
        Real.exp (eta * (ε / (2 * r)) * B) ≤ bettingWealthProcess XL (fun _ _ ↦ 1) 1 n ω} ≤
          δ / (2 * (J : ℝ)) := by
    intro j _ B eta G XU XL
    have hB_pos : 0 < B := by positivity
    have heta_pos : 0 < eta := by positivity
    have hG_meas : ∀ k : ℕ, MeasurableSet[ℱ k] (G k) := fun k ↦ by
      have hm1 : MeasurableSet[ℱ k] {ω : Ω | k < T} := MeasurableSet.const _
      have hm2 : MeasurableSet[ℱ k] {ω : Ω | V (k + 1) ω ≤ B} :=
        measurableSet_le (hV_pred k).measurable measurable_const
      have hm3 : MeasurableSet[ℱ k] {ω : Ω | ‖W k ω‖ ^ 2 ≤ (1 + ε) * B} :=
        measurableSet_le ((hW_adapt k).norm.pow 2).measurable measurable_const
      exact hm1.inter (hm2.inter hm3)
    have hthresh_ge : 2 * (J : ℝ) / δ ≤ Real.exp (eta * (ε / (2 * r)) * B) := by
      have hexp_eq : eta * (ε / (2 * r)) * B = ε ^ 2 * (M : ℝ) / (8 * r * c₀ * (1 + ε)) := by
        dsimp [eta]
        field_simp [hc₀.ne', hr_pos.ne', hB_pos.ne', (show 1 + ε ≠ 0 by linarith)]
        ring
      exact hexp_eq ▸ hthresh
    have h_eproc : ∀ (sgn : ℝ), |sgn| = 1 →
        let X : ℕ → Ω → ℝ := fun k ω ↦
          if ω ∈ G k then
            Real.exp (sgn * eta * (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 -
              (1 + sgn * (ε / 2)) * (x (k + 1) ω) ^ 2))
          else 1
        IsEProcess (bettingWealthProcess X (fun _ _ ↦ 1) 1) ℱ P := by
      intro sgn hsgn X
      have h_step_mgf : ∀ k : ℕ,
          let u : Ω → ℝ := fun ω ↦ if ω ∈ G k then 2 * sgn * eta * x (k + 1) ω else 0
          let v : Ω → EuclideanSpace ℝ (Fin M) :=
            fun ω ↦ if ‖W k ω‖ ^ 2 ≤ (1 + ε) * B then W k ω else 0
          Integrable (fun ω ↦ Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫)) P ∧
            P[fun ω ↦ Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫) | ℱ k] ≤ᵐ[P]
              fun ω ↦ Real.exp ((c₀ / M : ℝ) * ‖v ω‖ ^ 2 * (u ω) ^ 2 / 2) := fun k ↦ by
        intro u v
        have hu_meas : StronglyMeasurable[ℱ k] u :=
          ((hx_pred k).const_mul _).ite (hG_meas k) stronglyMeasurable_const
        have hv_meas : StronglyMeasurable[ℱ k] v :=
          (hW_adapt k).ite
            (measurableSet_le ((hW_adapt k).norm.pow 2).measurable measurable_const)
            stronglyMeasurable_const
        have hu_bd : ∀ᵐ ω ∂P, |u ω| ≤ 2 * eta * Real.sqrt B := by
          refine Filter.Eventually.of_forall fun ω ↦ ?_
          dsimp only [u]
          split_ifs with hG
          · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
              hsgn, mul_one, abs_of_pos heta_pos]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsq : |x (k + 1) ω| ^ 2 ≤ (Real.sqrt B) ^ 2 := by
              rw [sq_abs, Real.sq_sqrt hB_pos.le]
              exact (hV_step_le k ω).trans hG.2.1
            nlinarith [abs_nonneg (x (k + 1) ω), Real.sqrt_nonneg B]
          · rw [abs_zero]
            positivity
        have hv_bd : ∀ᵐ ω ∂P, ‖v ω‖ ≤ Real.sqrt ((1 + ε) * B) := by
          refine Filter.Eventually.of_forall fun ω ↦ ?_
          dsimp only [v]
          split_ifs with hW
          · have hsq : ‖W k ω‖ ^ 2 ≤ (Real.sqrt ((1 + ε) * B)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]; exact hW
            nlinarith [norm_nonneg (W k ω), Real.sqrt_nonneg ((1 + ε) * B)]
          · simp
        exact ae_condExp_exp_mul_inner_vec_le hz_subG
          (hz_adapt (k + 1) (by omega)) (hz_norm (k + 1) (by omega))
          hu_meas (by positivity) hu_bd hv_meas (by positivity) hv_bd
      refine isEProcess_bettingWealthProcess
        (hX_meas := fun k ↦ ?_)
        (hX_int := fun k ↦ ?_)
        (hlam_meas := fun _ ↦ stronglyMeasurable_const)
        (hfac_nn := fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
        (hlam_nn := fun _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_le_one)
        (hcond := fun k ↦ ?_)
      · have hbody : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
            Real.exp (sgn * eta * (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 -
              (1 + sgn * (ε / 2)) * (x (k + 1) ω) ^ 2))) :=
          Real.continuous_exp.comp_stronglyMeasurable
            (((((hW_adapt (k + 1)).norm.pow 2).sub
              (((hW_adapt k).mono (ℱ.mono k.le_succ)).norm.pow 2)).sub
              (((hx_pred k).mono (ℱ.mono k.le_succ)).pow 2 |>.const_mul _)).const_mul _)
        exact hbody.ite ((ℱ.mono k.le_succ) _ (hG_meas k)) stronglyMeasurable_const
      · let u : Ω → ℝ := fun ω ↦ if ω ∈ G k then 2 * sgn * eta * x (k + 1) ω else 0
        let v : Ω → EuclideanSpace ℝ (Fin M) :=
          fun ω ↦ if ‖W k ω‖ ^ 2 ≤ (1 + ε) * B then W k ω else 0
        obtain ⟨hint_mgf, _⟩ := h_step_mgf k
        have hstep_ae : X k =ᵐ[P] fun ω ↦
            if ω ∈ G k then
              Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫ - eta * (ε / 2) * (x (k + 1) ω) ^ 2)
            else 1 := by
          filter_upwards [hnorm_succ_ae k] with ω hn
          dsimp only [X, u, v]
          by_cases hG : ω ∈ G k
          · simp only [hG, hG.2.2, ↓reduceIte]
            congr 1
            rw [hn]
            have hsgn2 : sgn * sgn = 1 := by
              rcases abs_eq zero_le_one |>.mp hsgn with rfl | rfl <;> ring
            calc sgn * eta * (‖W k ω‖ ^ 2 + (x (k + 1) ω) ^ 2 +
                  2 * x (k + 1) ω * ⟪W k ω, z (k + 1) ω⟫ - ‖W k ω‖ ^ 2 -
                  (1 + sgn * (ε / 2)) * (x (k + 1) ω) ^ 2)
                = 2 * sgn * eta * x (k + 1) ω * ⟪W k ω, z (k + 1) ω⟫ -
                    (sgn * sgn) * eta * (ε / 2) * (x (k + 1) ω) ^ 2 := by ring
              _ = (2 * sgn * eta * x (k + 1) ω) * ⟪W k ω, z (k + 1) ω⟫ -
                    eta * (ε / 2) * (x (k + 1) ω) ^ 2 := by rw [hsgn2]; ring
          · simp [hG]
        refine (hint_mgf.add (integrable_const 1)).mono' ?_ ?_
        · exact (Real.continuous_exp.measurable.comp
            ((((hW_adapt (k + 1)).mono (ℱ.le (k + 1))).norm.pow 2 |>.sub
              (((hW_adapt k).mono (ℱ.le k)).norm.pow 2)).sub
              (((hx_pred k).mono (ℱ.le k)).pow 2 |>.const_mul _) |>.const_mul _).measurable).ite
            ((ℱ.le k) _ (hG_meas k)) measurable_const |>.aestronglyMeasurable
        · filter_upwards [hstep_ae] with ω hst
          rw [hst, Real.norm_eq_abs]
          by_cases hG : ω ∈ G k
          · simp only [hG, ↓reduceIte, abs_of_pos (Real.exp_pos _)]
            rw [Real.exp_sub, div_eq_mul_inv]
            have hle1 : Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫) *
                (Real.exp (eta * (ε / 2) * (x (k + 1) ω) ^ 2))⁻¹ ≤
                Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫) :=
              mul_le_of_le_one_right (Real.exp_pos _).le
                (inv_le_one_iff₀.mpr (Or.inr (Real.one_le_exp (by positivity))))
            exact hle1.trans (le_add_of_nonneg_right zero_le_one)
          · simp only [hG, ↓reduceIte, abs_one]
            exact le_add_of_nonneg_left (Real.exp_pos _).le
      · change 0 ≤ 1 + 1 * (X k ω - 1)
        have hX_pos : 0 < X k ω := by
          change 0 < if ω ∈ G k then _ else 1
          split_ifs <;> positivity
        linarith
      · let u : Ω → ℝ := fun ω ↦ if ω ∈ G k then 2 * sgn * eta * x (k + 1) ω else 0
        let v : Ω → EuclideanSpace ℝ (Fin M) :=
          fun ω ↦ if ‖W k ω‖ ^ 2 ≤ (1 + ε) * B then W k ω else 0
        let g : Ω → ℝ :=
          fun ω ↦ if ω ∈ G k then Real.exp (-eta * (ε / 2) * (x (k + 1) ω) ^ 2) else 1
        have hg_meas : StronglyMeasurable[ℱ k] g :=
          (Real.continuous_exp.comp_stronglyMeasurable
            (((hx_pred k).pow 2).const_mul _)).ite (hG_meas k) stronglyMeasurable_const
        obtain ⟨hint_mgf, hce_mgf⟩ := h_step_mgf k
        have hX_ae : X k =ᵐ[P] g * fun ω ↦ Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫) := by
          filter_upwards [hnorm_succ_ae k] with ω hn
          simp only [Pi.mul_apply]
          dsimp only [X, g, u, v]
          by_cases hG : ω ∈ G k
          · simp only [hG, hG.2.2, ↓reduceIte]
            rw [hn, ← Real.exp_add]
            congr 1
            have hsgn2 : sgn * sgn = 1 := by
              rcases abs_eq zero_le_one |>.mp hsgn with rfl | rfl <;> ring
            calc sgn * eta * (‖W k ω‖ ^ 2 + (x (k + 1) ω) ^ 2 +
                  2 * x (k + 1) ω * ⟪W k ω, z (k + 1) ω⟫ - ‖W k ω‖ ^ 2 -
                  (1 + sgn * (ε / 2)) * (x (k + 1) ω) ^ 2)
                = 2 * sgn * eta * x (k + 1) ω * ⟪W k ω, z (k + 1) ω⟫ -
                    (sgn * sgn) * eta * (ε / 2) * (x (k + 1) ω) ^ 2 := by ring
              _ = -eta * (ε / 2) * (x (k + 1) ω) ^ 2 +
                    (2 * sgn * eta * x (k + 1) ω) * ⟪W k ω, z (k + 1) ω⟫ := by
                  rw [hsgn2]; ring
          · simp [hG]
        have hprod_int : Integrable (g * fun ω ↦ Real.exp (u ω * ⟪v ω, z (k + 1) ω⟫)) P := by
          refine hint_mgf.mono' (hg_meas.mono (ℱ.le k) |>.aestronglyMeasurable.mul
            hint_mgf.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
          simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
          dsimp only [g]
          split_ifs with hG
          · rw [abs_of_pos (Real.exp_pos _)]
            refine Real.exp_le_one_iff.mpr ?_
            rw [neg_mul, neg_mul]
            exact neg_nonpos.mpr (by positivity)
          · norm_num
        have hce_rew := condExp_congr_ae (m := ℱ k) hX_ae
        have hce_mul := condExp_mul_of_stronglyMeasurable_left hg_meas hprod_int hint_mgf
        filter_upwards [hce_rew, hce_mul, hce_mgf] with ω h1 h2 h3
        rw [h1, h2, Pi.mul_apply]
        by_cases hG : ω ∈ G k
        · have hg_pos : 0 ≤ g ω := by dsimp [g]; simp only [hG, ↓reduceIte]; positivity
          refine (mul_le_mul_of_nonneg_left h3 hg_pos).trans ?_
          dsimp only [g, u, v]
          simp only [hG, hG.2.2, ↓reduceIte]
          rw [← Real.exp_add, Real.exp_le_one_iff]
          have hsgn2 : sgn ^ 2 = 1 := by
            rcases abs_eq zero_le_one |>.mp hsgn with rfl | rfl <;> ring
          have hexp_simpl : -eta * (ε / 2) * (x (k + 1) ω) ^ 2 +
              (c₀ / M) * ‖W k ω‖ ^ 2 * (2 * sgn * eta * x (k + 1) ω) ^ 2 / 2 =
              eta * (x (k + 1) ω) ^ 2 * (2 * (c₀ / M) * ‖W k ω‖ ^ 2 * eta - ε / 2) := by
            calc _ = eta * (x (k + 1) ω) ^ 2 *
                  (2 * (c₀ / M) * ‖W k ω‖ ^ 2 * eta * sgn ^ 2 - ε / 2) := by ring
              _ = _ := by rw [hsgn2]; ring
          rw [hexp_simpl]
          refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg heta_pos.le (sq_nonneg _)) ?_
          have hW_bd : 2 * (c₀ / M) * ‖W k ω‖ ^ 2 * eta ≤ ε / 2 := by
            calc 2 * (c₀ / M) * ‖W k ω‖ ^ 2 * eta
                ≤ 2 * (c₀ / M) * ((1 + ε) * B) * eta := by
                  gcongr
                  exact hG.2.2
              _ = ε / 2 := by
                  dsimp [eta]
                  field_simp [hM_pos.ne', hc₀.ne', hB_pos.ne', (show 1 + ε ≠ 0 by linarith)]
                  ring
          linarith
        · simp only [g, u, hG, ↓reduceIte] at h3 ⊢
          simpa [zero_mul, Real.exp_zero] using h3
    have hEU : IsEProcess (bettingWealthProcess XU (fun _ _ ↦ 1) 1) ℱ P := by
      simpa [XU] using h_eproc 1 abs_one
    have hEL_eq : XL = fun k ω ↦
        if ω ∈ G k then
          Real.exp ((-1) * eta * (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 -
            (1 + (-1) * (ε / 2)) * (x (k + 1) ω) ^ 2))
        else 1 := by
      ext k ω
      dsimp only [XL]
      split_ifs
      · congr 1; ring
      · rfl
    have hEL : IsEProcess (bettingWealthProcess XL (fun _ _ ↦ 1) 1) ℱ P := by
      rw [hEL_eq]
      exact h_eproc (-1) (by norm_num)
    have hrec_le : 1 / Real.exp (eta * (ε / (2 * r)) * B) ≤ δ / (2 * (J : ℝ)) := by
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      calc 2 * (J : ℝ) = (2 * (J : ℝ) / δ) * δ := by field_simp [hδ0.ne']
        _ ≤ Real.exp (eta * (ε / (2 * r)) * B) * δ :=
            mul_le_mul_of_nonneg_right hthresh_ge hδ0.le
        _ = δ * Real.exp (eta * (ε / (2 * r)) * B) := mul_comm _ _
    exact ⟨(hEU.measureReal_exists_ge_le (Real.exp_pos _)).trans hrec_le,
      (hEL.measureReal_exists_ge_le (Real.exp_pos _)).trans hrec_le⟩
  have h0_good : ∀ᵐ ω ∂P,
      (1 - ε) * V 0 ω ≤ ‖W 0 ω‖ ^ 2 ∧ ‖W 0 ω‖ ^ 2 ≤ (1 + ε) * V 0 ω := by
    filter_upwards [hz0_norm] with ω hz0
    rw [abs_le] at hz0
    have hW0 : ‖W 0 ω‖ ^ 2 = x₀ ^ 2 * ‖z 0 ω‖ ^ 2 := by
      simp [W, hx0, norm_smul, mul_pow, sq_abs]
    have hV0 : V 0 ω = x₀ ^ 2 := by simp [V, hx0]
    rw [hW0, hV0]
    constructor <;> nlinarith
  rcases Nat.eq_zero_or_pos T with rfl | _hT_pos
  · have hsub : {ω | ∀ t ≤ 0,
        (1 - ε) * V t ω ≤ ‖W t ω‖ ^ 2 ∧ ‖W t ω‖ ^ 2 ≤ (1 + ε) * V t ω} =
        {ω | (1 - ε) * V 0 ω ≤ ‖W 0 ω‖ ^ 2 ∧ ‖W 0 ω‖ ^ 2 ≤ (1 + ε) * V 0 ω} := by
      ext ω; simp
    have hWm0 : Measurable (fun ω ↦ ‖W 0 ω‖ ^ 2) :=
      (((hW_adapt 0).mono (ℱ.le 0)).norm.pow 2).measurable
    have hVm0 : Measurable (fun ω ↦ V 0 ω) := by
      simp [V, hx0]
    have hm0 : MeasurableSet {ω | (1 - ε) * V 0 ω ≤ ‖W 0 ω‖ ^ 2 ∧
        ‖W 0 ω‖ ^ 2 ≤ (1 + ε) * V 0 ω} :=
      (measurableSet_le (measurable_const.mul hVm0) hWm0).inter
        (measurableSet_le hWm0 (measurable_const.mul hVm0))
    have hP1 : P {ω | (1 - ε) * V 0 ω ≤ ‖W 0 ω‖ ^ 2 ∧ ‖W 0 ω‖ ^ 2 ≤ (1 + ε) * V 0 ω} = 1 :=
      (mem_ae_iff_prob_eq_one hm0).mp h0_good
    have hprob1 :
        P.real {ω | (1 - ε) * V 0 ω ≤ ‖W 0 ω‖ ^ 2 ∧ ‖W 0 ω‖ ^ 2 ≤ (1 + ε) * V 0 ω} = 1 := by
      simp [Measure.real, hP1]
    rw [hsub, hprob1]
    linarith
  · have h_upper_lower : P.real {ω | ∃ t ≤ T,
        ‖W t ω‖ ^ 2 < (1 - ε) * V t ω ∨ (1 + ε) * V t ω < ‖W t ω‖ ^ 2} ≤ δ := by
      let EU : ℕ → Set Ω := fun j ↦
        let B : ℝ := x₀ ^ 2 * r ^ (j + 1)
        let eta : ℝ := ε * (M : ℝ) / (4 * c₀ * (1 + ε) * B)
        let G : ℕ → Set Ω := fun k ↦
          {ω | k < T ∧ V (k + 1) ω ≤ B ∧ ‖W k ω‖ ^ 2 ≤ (1 + ε) * B}
        let XU : ℕ → Ω → ℝ := fun k ω ↦
          if ω ∈ G k then
            Real.exp (eta * (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 - (1 + ε / 2) * (x (k + 1) ω) ^ 2))
          else 1
        {ω | ∃ n : ℕ,
          Real.exp (eta * (ε / (2 * r)) * B) ≤ bettingWealthProcess XU (fun _ _ ↦ 1) 1 n ω}
      let EL : ℕ → Set Ω := fun j ↦
        let B : ℝ := x₀ ^ 2 * r ^ (j + 1)
        let eta : ℝ := ε * (M : ℝ) / (4 * c₀ * (1 + ε) * B)
        let G : ℕ → Set Ω := fun k ↦
          {ω | k < T ∧ V (k + 1) ω ≤ B ∧ ‖W k ω‖ ^ 2 ≤ (1 + ε) * B}
        let XL : ℕ → Ω → ℝ := fun k ω ↦
          if ω ∈ G k then
            Real.exp (-eta * (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 - (1 - ε / 2) * (x (k + 1) ω) ^ 2))
          else 1
        {ω | ∃ n : ℕ,
          Real.exp (eta * (ε / (2 * r)) * B) ≤ bettingWealthProcess XL (fun _ _ ↦ 1) 1 n ω}
      have hae_cover : ∀ᵐ ω ∂P,
          (∃ t ≤ T, ‖W t ω‖ ^ 2 < (1 - ε) * V t ω ∨ (1 + ε) * V t ω < ‖W t ω‖ ^ 2) →
            ω ∈ (⋃ j ∈ Finset.range J, EU j) ∪ (⋃ j ∈ Finset.range J, EL j) := by
        filter_upwards [h0_good, h0_half, hVT_le] with ω h0g h0h hVT hex
        let Pbad : ℕ → Prop := fun t ↦
          t ≤ T ∧ (‖W t ω‖ ^ 2 < (1 - ε) * V t ω ∨ (1 + ε) * V t ω < ‖W t ω‖ ^ 2)
        have hex_nat : ∃ t, Pbad t := by
          obtain ⟨t, htT, hbad⟩ := hex; exact ⟨t, htT, hbad⟩
        let tstar : ℕ := Nat.find hex_nat
        have htstar_spec : Pbad tstar := Nat.find_spec hex_nat
        have htstar_min : ∀ k < tstar, ¬ Pbad k := fun k hk ↦ Nat.find_min hex_nat hk
        have htstar_pos : 1 ≤ tstar := by
          by_contra h0
          have ht0 : tstar = 0 := by omega
          rcases htstar_spec.2 with hlow | hhigh
          · rw [ht0] at hlow; linarith [h0g.1]
          · rw [ht0] at hhigh; linarith [h0g.2]
        have hV_tstar_le : V tstar ω ≤ x₀ ^ 2 * r ^ J :=
          (hV_mono htstar_spec.1 ω).trans hVT
        let S : Finset ℕ := (Finset.range J).filter fun j ↦ x₀ ^ 2 * r ^ j ≤ V tstar ω
        have hS_ne : S.Nonempty := by
          refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
          simpa using hV_ge_x0 tstar ω
        let j : ℕ := S.max' hS_ne
        have hj_mem : j ∈ S := Finset.max'_mem S hS_ne
        have hj_range : j ∈ Finset.range J := (Finset.mem_filter.mp hj_mem).1
        have hj_low : x₀ ^ 2 * r ^ j ≤ V tstar ω := (Finset.mem_filter.mp hj_mem).2
        have hj_high : V tstar ω ≤ x₀ ^ 2 * r ^ (j + 1) := by
          by_cases hj1 : j + 1 < J
          · by_contra hgt
            push Not at hgt
            have hmem1 : j + 1 ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, hgt.le⟩
            have hle1 := Finset.le_max' S (j + 1) hmem1
            omega
          · have hJeq : J = j + 1 := by
              have hjlt := Finset.mem_range.mp hj_range
              omega
            simpa [hJeq] using hV_tstar_le
        let B : ℝ := x₀ ^ 2 * r ^ (j + 1)
        let eta : ℝ := ε * (M : ℝ) / (4 * c₀ * (1 + ε) * B)
        have hB_pos : 0 < B := by positivity
        have heta_pos : 0 < eta := by positivity
        have hB_div_r : B / r ≤ V tstar ω := by
          have heq : B / r = x₀ ^ 2 * r ^ j := by
            calc B / r = (x₀ ^ 2 * r ^ j) * r / r := by dsimp [B]; rw [pow_succ]; ring
              _ = x₀ ^ 2 * r ^ j := mul_div_cancel_right₀ _ hr_pos.ne'
          linarith
        have hhalf_ge : (ε / (2 * r)) * B ≤ (ε / 2) * V tstar ω := by
          calc (ε / (2 * r)) * B = (ε / 2) * (B / r) := by ring
            _ ≤ (ε / 2) * V tstar ω := mul_le_mul_of_nonneg_left hB_div_r (by positivity)
        have hG_all : ∀ k ∈ Finset.range tstar,
            k < T ∧ V (k + 1) ω ≤ B ∧ ‖W k ω‖ ^ 2 ≤ (1 + ε) * B := by
          intro k hk
          have hk_lt : k < tstar := Finset.mem_range.mp hk
          have hnot := htstar_min k hk_lt
          have hnot_bad : ¬ (‖W k ω‖ ^ 2 < (1 - ε) * V k ω ∨ (1 + ε) * V k ω < ‖W k ω‖ ^ 2) :=
            fun hb ↦ hnot ⟨by omega, hb⟩
          push Not at hnot_bad
          refine ⟨by omega, (hV_mono (by omega : k + 1 ≤ tstar) ω).trans hj_high, ?_⟩
          calc ‖W k ω‖ ^ 2 ≤ (1 + ε) * V k ω := hnot_bad.2
            _ ≤ (1 + ε) * V tstar ω :=
                mul_le_mul_of_nonneg_left (hV_mono (by omega) ω) (by linarith)
            _ ≤ (1 + ε) * B := mul_le_mul_of_nonneg_left hj_high (by linarith)
        have hprod_sgn (sgn : ℝ) (X : ℕ → Ω → ℝ)
            (hX_eq : ∀ k ∈ Finset.range tstar,
              X k ω = Real.exp (sgn * eta * (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 -
                (1 + sgn * (ε / 2)) * (x (k + 1) ω) ^ 2))) :
            bettingWealthProcess X (fun _ _ ↦ 1) 1 tstar ω =
              Real.exp (sgn * eta * (‖W tstar ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 -
                (1 + sgn * (ε / 2)) * (V tstar ω - V 0 ω))) := by
          rw [bettingWealthProcess_eq_prod]
          have hstep_eq : ∀ k ∈ Finset.range tstar,
              (1 + 1 * (X k ω - 1)) =
              Real.exp (sgn * eta * (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 -
                (1 + sgn * (ε / 2)) * (x (k + 1) ω) ^ 2)) := by
            intro k hk
            rw [hX_eq k hk]
            ring
          rw [Finset.prod_congr rfl hstep_eq, ← Real.exp_sum]
          congr 1
          have hsum_id : ∑ k ∈ Finset.range tstar,
              (‖W (k + 1) ω‖ ^ 2 - ‖W k ω‖ ^ 2 -
                (1 + sgn * (ε / 2)) * (x (k + 1) ω) ^ 2) =
              ‖W tstar ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 -
                (1 + sgn * (ε / 2)) * (V tstar ω - V 0 ω) := by
            induction tstar with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, ih]
              have hVm : V (m + 1) ω = V m ω + (x (m + 1) ω) ^ 2 := by
                simp [V, Finset.sum_range_succ]
              rw [hVm]
              ring
          rw [← mul_sum, hsum_id]
        rcases htstar_spec.2 with hlow | hhigh
        · refine Or.inr (mem_iUnion₂.mpr ⟨j, hj_range, ⟨tstar, ?_⟩⟩)
          dsimp only [EL]
          refine le_trans ?_ (hprod_sgn (-1) _ fun k hk ↦ ?_).ge
          · refine Real.exp_le_exp.mpr ?_
            have hexp_ge : (ε / (2 * r)) * B ≤
                -(‖W tstar ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 - (1 - ε / 2) * (V tstar ω - V 0 ω)) :=
              hhalf_ge.trans (by linarith [h0h.1, hlow])
            calc eta * (ε / (2 * r)) * B = eta * ((ε / (2 * r)) * B) := by ring
              _ ≤ eta * -(‖W tstar ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 -
                    (1 - ε / 2) * (V tstar ω - V 0 ω)) :=
                  mul_le_mul_of_nonneg_left hexp_ge heta_pos.le
              _ = (-1) * eta * (‖W tstar ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 -
                    (1 + (-1) * (ε / 2)) * (V tstar ω - V 0 ω)) := by ring
          · split_ifs with hG
            · congr 1; ring
            · exfalso; exact hG (hG_all k hk)
        · refine Or.inl (mem_iUnion₂.mpr ⟨j, hj_range, ⟨tstar, ?_⟩⟩)
          dsimp only [EU]
          refine le_trans ?_ (hprod_sgn 1 _ fun k hk ↦ ?_).ge
          · refine Real.exp_le_exp.mpr ?_
            have hexp_ge : (ε / (2 * r)) * B ≤
                ‖W tstar ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 - (1 + ε / 2) * (V tstar ω - V 0 ω) :=
              hhalf_ge.trans (by linarith [h0h.2, hhigh])
            calc eta * (ε / (2 * r)) * B = eta * ((ε / (2 * r)) * B) := by ring
              _ ≤ eta * (‖W tstar ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 -
                    (1 + ε / 2) * (V tstar ω - V 0 ω)) :=
                  mul_le_mul_of_nonneg_left hexp_ge heta_pos.le
              _ = 1 * eta * (‖W tstar ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 -
                    (1 + 1 * (ε / 2)) * (V tstar ω - V 0 ω)) := by ring
          · split_ifs with hG
            · congr 1; ring
            · exfalso; exact hG (hG_all k hk)
      have hmeas_bad_ae : P.real {ω | ∃ t ≤ T,
          ‖W t ω‖ ^ 2 < (1 - ε) * V t ω ∨ (1 + ε) * V t ω < ‖W t ω‖ ^ 2} ≤
          P.real ((⋃ j ∈ Finset.range J, EU j) ∪ (⋃ j ∈ Finset.range J, EL j)) :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_cover)
      have hunion_le : P.real ((⋃ j ∈ Finset.range J, EU j) ∪ (⋃ j ∈ Finset.range J, EL j)) ≤
          (∑ j ∈ Finset.range J, P.real (EU j)) + (∑ j ∈ Finset.range J, P.real (EL j)) := by
        refine (measureReal_union_le _ _).trans ?_
        exact add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
      have hsumU : ∑ j ∈ Finset.range J, P.real (EU j) ≤ δ / 2 := by
        calc ∑ j ∈ Finset.range J, P.real (EU j)
            ≤ ∑ _j ∈ Finset.range J, (δ / (2 * (J : ℝ))) :=
              Finset.sum_le_sum fun j hj ↦ (h_shell_bound j hj).1
          _ = (J : ℝ) * (δ / (2 * (J : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = δ / 2 := by field_simp [hJ_real_pos.ne']
      have hsumL : ∑ j ∈ Finset.range J, P.real (EL j) ≤ δ / 2 := by
        calc ∑ j ∈ Finset.range J, P.real (EL j)
            ≤ ∑ _j ∈ Finset.range J, (δ / (2 * (J : ℝ))) :=
              Finset.sum_le_sum fun j hj ↦ (h_shell_bound j hj).2
          _ = (J : ℝ) * (δ / (2 * (J : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = δ / 2 := by field_simp [hJ_real_pos.ne']
      linarith
    have hcomp : {ω | ∀ t ≤ T,
        (1 - ε) * V t ω ≤ ‖W t ω‖ ^ 2 ∧ ‖W t ω‖ ^ 2 ≤ (1 + ε) * V t ω} =
        {ω | ∃ t ≤ T,
          ‖W t ω‖ ^ 2 < (1 - ε) * V t ω ∨ (1 + ε) * V t ω < ‖W t ω‖ ^ 2}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_compl_iff]
      push Not
      exact forall₂_congr fun _ _ ↦ Iff.rfl
    have hmeas_bad : MeasurableSet {ω | ∃ t ≤ T,
        ‖W t ω‖ ^ 2 < (1 - ε) * V t ω ∨ (1 + ε) * V t ω < ‖W t ω‖ ^ 2} := by
      have heq : {ω | ∃ t ≤ T,
          ‖W t ω‖ ^ 2 < (1 - ε) * V t ω ∨ (1 + ε) * V t ω < ‖W t ω‖ ^ 2} =
          ⋃ t ∈ Finset.range (T + 1),
            ({ω | ‖W t ω‖ ^ 2 < (1 - ε) * V t ω} ∪ {ω | (1 + ε) * V t ω < ‖W t ω‖ ^ 2}) := by
        ext ω; simp
      rw [heq]
      refine Finset.measurableSet_biUnion _ fun t _ ↦ ?_
      have hWm : Measurable (fun ω ↦ ‖W t ω‖ ^ 2) :=
        (((hW_adapt t).mono (ℱ.le t)).norm.pow 2).measurable
      have hVm : Measurable (fun ω ↦ V t ω) := by
        refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
        rcases i with _ | k
        · simp [hx0]
        · exact (((hx_pred k).mono (ℱ.le k)).pow 2).measurable
      exact (measurableSet_lt hWm (measurable_const.mul hVm)).union
        (measurableSet_lt (measurable_const.mul hVm) hWm)
    rw [hcomp, probReal_compl_eq_one_sub hmeas_bad]
    linarith

/-- **Sequential random projection theorem for adapted processes**:
Let $\varepsilon \in (0, 1)$, let $(\mathcal{F}_t)_{t \ge 0}$ be a filtration on a standard Borel
probability space $(\Omega, \mathcal{F}, P)$, let $z_0$ be $\mathcal{F}_0$-measurable with
$|\|z_0\|_2^2 - 1| \le \varepsilon / 2$ almost surely, let $(z_t)_{t \ge 1}$ be an adapted
sequence of almost-surely unit-norm random vectors in $\mathbb{R}^M$ that is conditionally
$\sqrt{c_0 / M}$-sub-Gaussian, and let $(x_t)_{t \ge 1}$ be an $\mathcal{F}_{t-1}$-predictable
$c_x$-square-bounded real process with deterministic initial weight $x_0 \ne 0$. Whenever
$$
  M \ge \frac{16 c_0 (1 + \varepsilon)}{\varepsilon^2}
    \left(\log\!\left(\frac{4}{\delta}\right) + \log\!\left(1 + \frac{c_x T}{x_0^2}\right)\right),
$$
the cumulative random projection preserves all partial squared norms $t \in \{0, \dots, T\}$
within $1 \pm \varepsilon$ with probability at least $1 - \delta$. -/
theorem sequentialRandomProjection {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M T : ℕ} (hM : 1 ≤ M) {ε c₀ cx x₀ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc₀ : 0 < c₀) (hcx : 0 ≤ cx) (hx₀ : x₀ ≠ 0)
    (hδ0 : 0 < δ)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0))
    (hz0_norm : ∀ᵐ ω ∂P, |‖z 0 ω‖ ^ 2 - 1| ≤ ε / 2)
    (hz_adapt : IsAdaptedProcess ℱ z 1)
    (hz_norm : ∀ t : ℕ, 1 ≤ t → ∀ᵐ ω ∂P, ‖z t ω‖ = 1)
    (hz_subG : IsCondSubgaussianVecProcess ℱ P z (⟨c₀ / M, by positivity⟩))
    {x : ℕ → Ω → ℝ} (hx0 : x 0 = fun _ ↦ x₀)
    (hx_pred : ∀ k : ℕ, StronglyMeasurable[ℱ k] (x (k + 1)))
    (hx_bd : IsSquareBoundedProcess P x cx 1)
    (hM_bound : (16 * c₀ * (1 + ε) / ε ^ 2) *
      (Real.log (4 / δ) + Real.log (1 + cx * (T : ℝ) / x₀ ^ 2)) ≤ (M : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T,
      (1 - ε) * (∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2) ≤
        ‖∑ i ∈ Finset.range (t + 1), x i ω • z i ω‖ ^ 2 ∧
      ‖∑ i ∈ Finset.range (t + 1), x i ω • z i ω‖ ^ 2 ≤
        (1 + ε) * (∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2)} := by
  have hx₀_sq_pos : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
  have hV_le_ae : ∀ t : ℕ, ∀ᵐ ω ∂P,
      ∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2 ≤ x₀ ^ 2 + cx * (t : ℝ) := fun t ↦ by
    induction t with
    | zero =>
      filter_upwards with ω
      simp [hx0]
    | succ k ih =>
      filter_upwards [ih, hx_bd (k + 1) (by omega)] with ω hk hstep
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  let R : ℝ := 1 + cx * (T : ℝ) / x₀ ^ 2
  have hR_ge1 : 1 ≤ R := by
    have : 0 ≤ cx * (T : ℝ) / x₀ ^ 2 := by positivity
    linarith
  let J : ℕ := Nat.clog 2 (Nat.ceil R) + 1
  have hJ_pos : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
  have hJ_real_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hR_le_powJ : R ≤ (2 : ℝ) ^ J := by
    have h1 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h2 : (Nat.ceil R : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil R)) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil R)
    have h3 : (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil R)) ≤ (2 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    linarith
  have hJ_le_2R : (J : ℝ) ≤ 2 * R := by
    rcases le_or_gt (Nat.ceil R) 1 with hceil1 | hceil2
    · rcases eq_or_ne (Nat.ceil R) 0 with h0 | h1
      · have hJ1 : (J : ℝ) = 1 := by simp [J, h0]
        linarith
      · have h1' : Nat.ceil R = 1 := by omega
        have hJ1 : (J : ℝ) = 1 := by simp [J, h1']
        linarith
    · have hpred_lt : 2 ^ (Nat.clog 2 (Nat.ceil R) - 1) < Nat.ceil R :=
        Nat.pow_pred_clog_lt_self 2 hceil2
      have hclog_pos : 1 ≤ Nat.clog 2 (Nat.ceil R) :=
        Nat.clog_pos (by decide : 1 < 2) hceil2
      have hclog_le_pow : Nat.clog 2 (Nat.ceil R) ≤ 2 ^ (Nat.clog 2 (Nat.ceil R) - 1) := by
        have hlt := Nat.lt_two_pow_self (n := Nat.clog 2 (Nat.ceil R) - 1)
        omega
      have hJ_le_ceil : J ≤ Nat.ceil R := by omega
      have hceil_lt : (Nat.ceil R : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
      have hJ_cast : (J : ℝ) ≤ (Nat.ceil R : ℝ) := by exact_mod_cast hJ_le_ceil
      linarith
  have hVT_le : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range (T + 1), (x i ω) ^ 2 ≤ x₀ ^ 2 * (2 : ℝ) ^ J := by
    filter_upwards [hV_le_ae T] with ω hVT
    calc ∑ i ∈ Finset.range (T + 1), (x i ω) ^ 2
        ≤ x₀ ^ 2 + cx * (T : ℝ) := hVT
      _ = x₀ ^ 2 * R := by dsimp [R]; field_simp [hx₀_sq_pos.ne']
      _ ≤ x₀ ^ 2 * (2 : ℝ) ^ J := mul_le_mul_of_nonneg_left hR_le_powJ hx₀_sq_pos.le
  have hthresh : 2 * (J : ℝ) / δ ≤ Real.exp (ε ^ 2 * (M : ℝ) / (8 * (2 : ℝ) * c₀ * (1 + ε))) := by
    have hlog1 : Real.log (2 * (J : ℝ) / δ) ≤ Real.log (4 / δ) + Real.log R := by
      have hle_arg : 2 * (J : ℝ) / δ ≤ (4 / δ) * R := by
        calc 2 * (J : ℝ) / δ ≤ 2 * (2 * R) / δ := by gcongr
          _ = (4 / δ) * R := by ring
      exact (Real.log_le_log (by positivity) hle_arg).trans_eq
        (Real.log_mul (by positivity) (by linarith))
    have hM_scaled : Real.log (4 / δ) + Real.log R ≤
        ε ^ 2 * (M : ℝ) / (8 * (2 : ℝ) * c₀ * (1 + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      have hrew : (Real.log (4 / δ) + Real.log R) * (8 * (2 : ℝ) * c₀ * (1 + ε)) =
          ε ^ 2 * ((16 * c₀ * (1 + ε) / ε ^ 2) * (Real.log (4 / δ) + Real.log R)) := by
        field_simp [hε0.ne']
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hM_bound (by positivity)
    calc 2 * (J : ℝ) / δ = Real.exp (Real.log (2 * (J : ℝ) / δ)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (ε ^ 2 * (M : ℝ) / (8 * (2 : ℝ) * c₀ * (1 + ε))) :=
          Real.exp_le_exp.mpr (hlog1.trans hM_scaled)
  exact sequentialRandomProjection_peeling_core hM hJ_pos hε0 hc₀ hx₀ (by norm_num) hδ0
    hz0_meas hz0_norm hz_adapt hz_norm hz_subG hx0 hx_pred hVT_le hthresh

/-- **Sharp unit-initial sequential random projection under cumulative variance bounds**:
Let $\varepsilon \in (0, 1)$, let $(\mathcal{F}_t)_{t \ge 0}$ be a filtration on a standard Borel
probability space $(\Omega, \mathcal{F}, P)$, let $z_0$ be $\mathcal{F}_0$-measurable with
$\|z_0\|_2 = 1$ almost surely, let $(z_t)_{t \ge 1}$ be an adapted sequence of almost-surely
unit-norm random vectors in $\mathbb{R}^M$ that is conditionally $\sqrt{c_0 / M}$-sub-Gaussian,
and let $(x_t)_{t \ge 1}$ be an $\mathcal{F}_{t-1}$-predictable real process with deterministic
initial weight $x_0 \ne 0$ and cumulative squared norm $\sum_{i=0}^T x_i^2 \le V_{\max}$ almost
surely ($x_0^2 \le V_{\max}$). Whenever
$$
  M \ge \frac{10 c_0 (1 + \varepsilon)}{\varepsilon^2}
    \log\!\left(\frac{10 (V_{\max} / x_0^2)}{\delta}\right),
$$
the cumulative random projection preserves all partial squared norms $t \in \{0, \dots, T\}$
within $1 \pm \varepsilon$ with probability at least $1 - \delta$. -/
theorem sequentialRandomProjection_of_unit_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M T : ℕ} (hM : 1 ≤ M) {ε c₀ x₀ Vmax δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc₀ : 0 < c₀) (hx₀ : x₀ ≠ 0) (hVmax : x₀ ^ 2 ≤ Vmax)
    (hδ0 : 0 < δ)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0))
    (hz0_norm : ∀ᵐ ω ∂P, ‖z 0 ω‖ = 1)
    (hz_adapt : IsAdaptedProcess ℱ z 1)
    (hz_norm : ∀ t : ℕ, 1 ≤ t → ∀ᵐ ω ∂P, ‖z t ω‖ = 1)
    (hz_subG : IsCondSubgaussianVecProcess ℱ P z ⟨c₀ / M, by positivity⟩)
    {x : ℕ → Ω → ℝ} (hx0 : x 0 = fun _ ↦ x₀)
    (hx_pred : ∀ k : ℕ, StronglyMeasurable[ℱ k] (x (k + 1)))
    (hV_upper : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range (T + 1), (x i ω) ^ 2 ≤ Vmax)
    (hM_bound : (10 * c₀ * (1 + ε) / ε ^ 2) *
      Real.log (10 * (Vmax / x₀ ^ 2) / δ) ≤ (M : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T,
      (1 - ε) * (∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2) ≤
        ‖∑ i ∈ Finset.range (t + 1), x i ω • z i ω‖ ^ 2 ∧
      ‖∑ i ∈ Finset.range (t + 1), x i ω • z i ω‖ ^ 2 ≤
        (1 + ε) * (∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2)} := by
  have hx₀_sq_pos : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
  have hz0_half : ∀ᵐ ω ∂P, |‖z 0 ω‖ ^ 2 - 1| ≤ ε / 2 := by
    filter_upwards [hz0_norm] with ω hω
    rw [hω, one_pow, sub_self, abs_zero]
    positivity
  let R : ℝ := Vmax / x₀ ^ 2
  have hR_ge1 : 1 ≤ R := (one_le_div hx₀_sq_pos).mpr hVmax
  have hR_pos : 0 < R := by linarith
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge1
  let J : ℕ := Nat.ceil (5 * Real.log R) + 1
  have hJ_pos : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
  have hJ_real_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hlog_54 : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  have hR_le_powJ : R ≤ (5 / 4 : ℝ) ^ J := by
    have hceil_le : 5 * Real.log R ≤ (J : ℝ) := by
      have h1 : 5 * Real.log R ≤ (Nat.ceil (5 * Real.log R) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (5 * Real.log R) : ℝ) ≤ (J : ℝ) := by
        exact_mod_cast Nat.le_succ (Nat.ceil (5 * Real.log R))
      linarith
    have hlog_le : Real.log R ≤ Real.log ((5 / 4 : ℝ) ^ J) := by
      rw [Real.log_pow]
      nlinarith [hJ_real_pos]
    calc R = Real.exp (Real.log R) := (Real.exp_log hR_pos).symm
      _ ≤ Real.exp (Real.log ((5 / 4 : ℝ) ^ J)) := Real.exp_le_exp.mpr hlog_le
      _ = (5 / 4 : ℝ) ^ J := Real.exp_log (by positivity)
  have hJ_le_5R : (J : ℝ) ≤ 5 * R := by
    have hceil_lt : (Nat.ceil (5 * Real.log R) : ℝ) < 5 * Real.log R + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hJ_cast : (J : ℝ) = (Nat.ceil (5 * Real.log R) : ℝ) + 1 := by simp [J]
    have hlog_sub : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos hR_pos
    linarith
  have hVT_le : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range (T + 1), (x i ω) ^ 2 ≤ x₀ ^ 2 * (5 / 4 : ℝ) ^ J := by
    filter_upwards [hV_upper] with ω hVT
    calc ∑ i ∈ Finset.range (T + 1), (x i ω) ^ 2
        ≤ Vmax := hVT
      _ = x₀ ^ 2 * R := by dsimp [R]; field_simp [hx₀_sq_pos.ne']
      _ ≤ x₀ ^ 2 * (5 / 4 : ℝ) ^ J := mul_le_mul_of_nonneg_left hR_le_powJ hx₀_sq_pos.le
  have hthresh :
      2 * (J : ℝ) / δ ≤ Real.exp (ε ^ 2 * (M : ℝ) / (8 * (5 / 4 : ℝ) * c₀ * (1 + ε))) := by
    have hlog1 : Real.log (2 * (J : ℝ) / δ) ≤ Real.log (10 * (Vmax / x₀ ^ 2) / δ) := by
      refine Real.log_le_log (by positivity) ?_
      have hle_arg : 2 * (J : ℝ) / δ ≤ 10 * R / δ := by
        calc 2 * (J : ℝ) / δ ≤ 2 * (5 * R) / δ := by gcongr
          _ = 10 * R / δ := by ring
      exact hle_arg
    have hM_scaled : Real.log (10 * (Vmax / x₀ ^ 2) / δ) ≤
        ε ^ 2 * (M : ℝ) / (8 * (5 / 4 : ℝ) * c₀ * (1 + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      have hrew : Real.log (10 * (Vmax / x₀ ^ 2) / δ) * (8 * (5 / 4 : ℝ) * c₀ * (1 + ε)) =
          ε ^ 2 * ((10 * c₀ * (1 + ε) / ε ^ 2) * Real.log (10 * (Vmax / x₀ ^ 2) / δ)) := by
        field_simp [hε0.ne']
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hM_bound (by positivity)
    calc 2 * (J : ℝ) / δ = Real.exp (Real.log (2 * (J : ℝ) / δ)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (ε ^ 2 * (M : ℝ) / (8 * (5 / 4 : ℝ) * c₀ * (1 + ε))) :=
          Real.exp_le_exp.mpr (hlog1.trans hM_scaled)
  exact sequentialRandomProjection_peeling_core hM hJ_pos hε0 hc₀ hx₀ (by norm_num) hδ0
    hz0_meas hz0_half hz_adapt hz_norm hz_subG hx0 hx_pred hVT_le hthresh

/-! ### 4. Base-case and sharpness witnesses -/

/-- Horizon $T = 0$ base-case witness for `sequentialRandomProjection`: when $T = 0$, the
initial condition $|\|z_0\|_2^2 - 1| \le \varepsilon / 2$ guarantees $1 \pm \varepsilon$ norm
preservation with probability $1 \ge 1 - \delta$. -/
theorem sequentialRandomProjection_zero_horizon_witness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 1 ≤ M) {ε c₀ cx x₀ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc₀ : 0 < c₀) (hcx : 0 ≤ cx) (hx₀ : x₀ ≠ 0)
    (hδ0 : 0 < δ)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0))
    (hz0_norm : ∀ᵐ ω ∂P, |‖z 0 ω‖ ^ 2 - 1| ≤ ε / 2)
    (hz_adapt : IsAdaptedProcess ℱ z 1)
    (hz_norm : ∀ t : ℕ, 1 ≤ t → ∀ᵐ ω ∂P, ‖z t ω‖ = 1)
    (hz_subG : IsCondSubgaussianVecProcess ℱ P z (⟨c₀ / M, by positivity⟩))
    {x : ℕ → Ω → ℝ} (hx0 : x 0 = fun _ ↦ x₀)
    (hx_pred : ∀ k : ℕ, StronglyMeasurable[ℱ k] (x (k + 1)))
    (hx_bd : IsSquareBoundedProcess P x cx 1)
    (hM_bound : (16 * c₀ * (1 + ε) / ε ^ 2) *
      (Real.log (4 / δ) + Real.log (1 + cx * (0 : ℕ) / x₀ ^ 2)) ≤ (M : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ t ≤ (0 : ℕ),
      (1 - ε) * (∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2) ≤
        ‖∑ i ∈ Finset.range (t + 1), x i ω • z i ω‖ ^ 2 ∧
      ‖∑ i ∈ Finset.range (t + 1), x i ω • z i ω‖ ^ 2 ≤
        (1 + ε) * (∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2)} :=
  sequentialRandomProjection hM hε0 hε1 hc₀ hcx hx₀ hδ0 hz0_meas hz0_norm hz_adapt
    hz_norm hz_subG hx0 hx_pred hx_bd hM_bound

/-- Sharpness witness: dropping the unit-norm hypothesis on $z_t$ (e.g., setting $z_t = 0$ for
$t \ge 1$) violates the lower bound
$(1 - \varepsilon)\sum_{i=0}^t x_i^2 \le \|\sum_{i=0}^t x_i z_i\|_2^2$ even when $M$ is
arbitrarily large. -/
theorem sequentialRandomProjection_norm_sharpness_witness :
    let x : ℕ → Unit → ℝ := fun _ _ ↦ 1
    let z : ℕ → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun t _ ↦ if t = 0 then WithLp.toLp 2 fun _ ↦ 1 else 0
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖∑ i ∈ Finset.range 2, x i () • z i ()‖ ^ 2 = 1 ∧
      (1 - ε) * (∑ i ∈ Finset.range 2, (x i ()) ^ 2) = 2 * (1 - ε) := by
  intro x z ε _ _
  have hsum_z : ∑ i ∈ Finset.range 2, x i () • z i () = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
    simp [x, z]
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hsum_x : ∑ i ∈ Finset.range 2, (x i ()) ^ 2 = 2 := by
    simp [x]
  rw [hsum_z, hnorm, hsum_x]
  exact ⟨rfl, by ring⟩

end ProbabilityTheory
